module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehui Lu, Shaoshuai Mou, "Distributed
   Optimization under Edge Agreement with Application in Battery Network Management",
   arXiv:2409.00936, https://arxiv.org/abs/2409.00936. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Problem Formulation and ADMM Definitions for Edge-Agreement Distributed Optimization

Core definitions, graph-incidence operators, orthogonal edge-agreement projections, standing
assumptions, Lagrangian reformulations, and ADMM iteration predicates for distributed convex
optimization under linear edge agreements on undirected networks.

## Main declarations

- `AgentVec`, `NetworkVec`, `EdgeVec`, `DualVec`, `agentBlockCLM`, `assembleNetworkVec`,
  `edgeBlockCLM`, `assembleEdgeVec`, `dualFstCLM`, `dualSndCLM`, `mkDualVec`.
- `OrientedGraph`, `OrientedGraph.incidenceMatrix`, `OrientedGraph.liftedIncidenceCLM`.
- `EdgeAgreementData`, `EdgeAgreementData.projMatrix`, `EdgeAgreementData.projOffset`,
  `EdgeAgreementData.edgeProjCLM`, `EdgeAgreementData.blockProjCLM`,
  `EdgeAgreementData.stackedOffset`.
- `IsConsistentEdgeAgreement`, `IsWellConfigured`, `EdgeAgreementProblem`,
  `EdgeAgreementProblem.IsFeasible`, `EdgeAgreementProblem.IsOptimal`,
  `EdgeAgreementProblem.HasSolution`.
- `EdgeAgreementProblem.indicatorSum`, `EdgeAgreementProblem.compactC`, `compactD`,
  `EdgeAgreementProblem.compactE`, `EdgeAgreementProblem.residual`,
  `EdgeAgreementProblem.unaugLagrangian`, `EdgeAgreementProblem.compactAugLagrangian`,
  `EdgeAgreementProblem.HasSaddlePoint`, `EdgeAgreementProblem.optimalObjValue`.
- `EdgeAgreementProblem.IsCompactAdmmTraj`, `EdgeAgreementProblem.IsDistributedAdmmStep`.

## Source correspondence

Anchored to `main_new.tex` (`arXiv:2409.00936`):

- `\label{problem_interest}`: `EdgeAgreementProblem`, `EdgeAgreementProblem.totalObj`,
  `EdgeAgreementProblem.SatisfiesLocalSets`, `EdgeAgreementProblem.SatisfiesEdgeAgreements`,
  `EdgeAgreementProblem.IsFeasible`, `EdgeAgreementProblem.IsOptimal`.
- `\label{assum:existence}`: `EdgeAgreementProblem.HasSolution`.
- `\label{assum:consistency}`: `IsConsistentEdgeAgreement`.
- `\label{eq:mat_define}`, `\label{eq:edge_b_define}`:
  `EdgeAgreementData`, `EdgeAgreementData.projMatrix`, `EdgeAgreementData.projOffset`,
  `EdgeAgreementData.blockProjCLM`, `EdgeAgreementData.stackedOffset`.
- `\label{eq:H_bar_define}`: `OrientedGraph`, `OrientedGraph.incidenceMatrix`,
  `OrientedGraph.liftedIncidenceCLM`.
- `\label{assump:well_configured}`, `\label{eq:well_configured}`: `IsWellConfigured`.
- `\label{eq;cvx_set_indicator_define}`, `\label{problem_interest_revised_2}`:
  `EdgeAgreementProblem.indicatorSum`, `EdgeAgreementProblem.splitObjEReal`,
  `EdgeAgreementProblem.splitObjReal`.
- `\label{eq:constraints_compact}`, `\label{eq:constraint_residual}`:
  `EdgeAgreementProblem.compactC`, `compactD`, `EdgeAgreementProblem.compactE`,
  `EdgeAgreementProblem.residual`.
- `\label{eq:augmented_lagrangian_z}`, `\label{assump:saddle_2}`:
  `EdgeAgreementProblem.unaugLagrangian`, `EdgeAgreementProblem.compactAugLagrangian`,
  `EdgeAgreementProblem.HasSaddlePoint`.
- `\label{eq:distributed_update_2}`, `\label{eq:admm_original}`:
  `EdgeAgreementProblem.optimalObjValue`, `EdgeAgreementProblem.IsCompactAdmmTraj`,
  `EdgeAgreementProblem.IsDistributedAdmmStep`.

## Formalization notes

See `Papers/arxiv_2409_00936/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2409_00936/ErrataCounterexamples.lean` for the distinction between the neighbor-wise
distributed Jacobi update `EdgeAgreementProblem.IsDistributedAdmmStep` (`Eq. (13)`) and the
centralized compact ADMM trajectory
`EdgeAgreementProblem.IsCompactAdmmTraj` (`Eq. (15)`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_00936

/-! ### Euclidean block spaces and coordinate projections -/

section Spaces

/-- Local decision vector space `ℝⁿ` for each network agent. -/
abbrev AgentVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Stacked network state space `ℝᵐⁿ` across `m` agents with `n`-dimensional states. -/
abbrev NetworkVec (m n : ℕ) := EuclideanSpace ℝ (Fin m × Fin n)

/-- Stacked edge-space `ℝ^(m̄·n)` across `m̄` oriented edges with `n`-dimensional blocks. -/
abbrev EdgeVec (mbar n : ℕ) := EuclideanSpace ℝ (Fin mbar × Fin n)

/-- Stacked dual multiplier Hilbert space `ℝ^(2mn) ≅ ℝᵐⁿ ⊕₂ ℝᵐⁿ` for `(λ, μ)`. -/
abbrev DualVec (m n : ℕ) := WithLp 2 (NetworkVec m n × NetworkVec m n)

/-- Linear map extracting agent `i`'s block `xᵢ ∈ ℝⁿ` from `x ∈ ℝᵐⁿ`. -/
noncomputable def agentBlockLM (m n : ℕ) (i : Fin m) : NetworkVec m n →ₗ[ℝ] AgentVec n where
  toFun x := WithLp.toLp 2 (fun r : Fin n ↦ x.ofLp (i, r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bounded linear projection extracting agent `i`'s block `xᵢ ∈ ℝⁿ` from `x ∈ ℝᵐⁿ`. -/
noncomputable def agentBlockCLM (m n : ℕ) (i : Fin m) : NetworkVec m n →L[ℝ] AgentVec n :=
  (agentBlockLM m n i).toContinuousLinearMap

@[simp]
theorem agentBlockCLM_apply (m n : ℕ) (i : Fin m) (x : NetworkVec m n) (r : Fin n) :
    (agentBlockCLM m n i x).ofLp r = x.ofLp (i, r) := by
  rfl

/-- Assemble an `m`-tuple of local vectors `xs : Fin m → AgentVec n` into `NetworkVec m n`. -/
noncomputable def assembleNetworkVec (m n : ℕ) (xs : Fin m → AgentVec n) : NetworkVec m n :=
  WithLp.toLp 2 (fun p : Fin m × Fin n ↦ (xs p.1).ofLp p.2)

@[simp]
theorem assembleNetworkVec_apply (m n : ℕ) (xs : Fin m → AgentVec n) (i : Fin m) (r : Fin n) :
    (assembleNetworkVec m n xs).ofLp (i, r) = (xs i).ofLp r := by
  rfl

@[simp]
theorem agentBlockCLM_assembleNetworkVec (m n : ℕ) (xs : Fin m → AgentVec n) (i : Fin m) :
    agentBlockCLM m n i (assembleNetworkVec m n xs) = xs i := by
  ext r
  simp

@[simp]
theorem assembleNetworkVec_agentBlockCLM (m n : ℕ) (x : NetworkVec m n) :
    assembleNetworkVec m n (fun i ↦ agentBlockCLM m n i x) = x := by
  ext p
  rfl

/-- Linear map extracting edge `e`'s block from `EdgeVec mbar n`. -/
noncomputable def edgeBlockLM (mbar n : ℕ) (e : Fin mbar) : EdgeVec mbar n →ₗ[ℝ] AgentVec n where
  toFun z := WithLp.toLp 2 (fun r : Fin n ↦ z.ofLp (e, r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bounded linear projection extracting edge `e`'s block from `EdgeVec mbar n`. -/
noncomputable def edgeBlockCLM (mbar n : ℕ) (e : Fin mbar) : EdgeVec mbar n →L[ℝ] AgentVec n :=
  (edgeBlockLM mbar n e).toContinuousLinearMap

@[simp]
theorem edgeBlockCLM_apply (mbar n : ℕ) (e : Fin mbar) (z : EdgeVec mbar n) (r : Fin n) :
    (edgeBlockCLM mbar n e z).ofLp r = z.ofLp (e, r) := by
  rfl

/-- Assemble an `m̄`-tuple of edge vectors into `EdgeVec mbar n`. -/
noncomputable def assembleEdgeVec (mbar n : ℕ) (zs : Fin mbar → AgentVec n) : EdgeVec mbar n :=
  WithLp.toLp 2 (fun p : Fin mbar × Fin n ↦ (zs p.1).ofLp p.2)

@[simp]
theorem assembleEdgeVec_apply (mbar n : ℕ) (zs : Fin mbar → AgentVec n)
    (e : Fin mbar) (r : Fin n) :
    (assembleEdgeVec mbar n zs).ofLp (e, r) = (zs e).ofLp r := by
  rfl

@[simp]
theorem edgeBlockCLM_assembleEdgeVec (mbar n : ℕ) (zs : Fin mbar → AgentVec n) (e : Fin mbar) :
    edgeBlockCLM mbar n e (assembleEdgeVec mbar n zs) = zs e := by
  ext r
  simp

@[simp]
theorem assembleEdgeVec_edgeBlockCLM (mbar n : ℕ) (z : EdgeVec mbar n) :
    assembleEdgeVec mbar n (fun e ↦ edgeBlockCLM mbar n e z) = z := by
  ext p
  rfl

/-- Construct a dual vector `y = col(λ, μ) ∈ DualVec m n`. -/
noncomputable def mkDualVec {m n : ℕ} (lam mu : NetworkVec m n) : DualVec m n :=
  WithLp.toLp 2 (lam, mu)

/-- Bounded linear projection onto the first dual block `λ`. -/
noncomputable def dualFstCLM (m n : ℕ) : DualVec m n →L[ℝ] NetworkVec m n :=
  (LinearMap.fst ℝ (NetworkVec m n) (NetworkVec m n) |>.comp
    (WithLp.linearEquiv 2 ℝ (NetworkVec m n × NetworkVec m n)).toLinearMap).toContinuousLinearMap

/-- Bounded linear projection onto the second dual block `μ`. -/
noncomputable def dualSndCLM (m n : ℕ) : DualVec m n →L[ℝ] NetworkVec m n :=
  (LinearMap.snd ℝ (NetworkVec m n) (NetworkVec m n) |>.comp
    (WithLp.linearEquiv 2 ℝ (NetworkVec m n × NetworkVec m n)).toLinearMap).toContinuousLinearMap

@[simp]
theorem dualFstCLM_mkDualVec {m n : ℕ} (lam mu : NetworkVec m n) :
    dualFstCLM m n (mkDualVec lam mu) = lam := by
  rfl

@[simp]
theorem dualSndCLM_mkDualVec {m n : ℕ} (lam mu : NetworkVec m n) :
    dualSndCLM m n (mkDualVec lam mu) = mu := by
  rfl

@[simp]
theorem mkDualVec_dualFst_dualSnd {m n : ℕ} (y : DualVec m n) :
    mkDualVec (dualFstCLM m n y) (dualSndCLM m n y) = y := by
  rfl

theorem mkDualVec_inner {m n : ℕ} (a₁ b₁ a₂ b₂ : NetworkVec m n) :
    ⟪mkDualVec a₁ b₁, mkDualVec a₂ b₂⟫_ℝ = ⟪a₁, a₂⟫_ℝ + ⟪b₁, b₂⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  rfl

end Spaces

/-! ### Undirected communication graph and oriented incidence operator -/

section GraphIncidence

/-- An undirected communication graph `G` on `m` agents equipped with an enumeration of `m̄`
oriented edge representatives `(src e, dst e)`. -/
structure OrientedGraph (m mbar : ℕ) where
  /-- Underlying undirected communication graph. -/
  graph : SimpleGraph (Fin m)
  /-- Source (head, `+1` incidence) endpoint of edge `e`. -/
  src : Fin mbar → Fin m
  /-- Target (tail, `-1` incidence) endpoint of edge `e`. -/
  dst : Fin mbar → Fin m
  /-- Every indexed edge connects adjacent vertices in `graph`. -/
  adj : ∀ e : Fin mbar, graph.Adj (src e) (dst e)

/-- An oriented graph `G` bijectively enumerates the undirected edges of `G.graph`
(`m̄ = |ℰ|`). -/
def OrientedGraph.IsEdgeBijection {m mbar : ℕ} (G : OrientedGraph m mbar) : Prop :=
  ∀ u v : Fin m, G.graph.Adj u v →
    ∃! e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

/-- Oriented incidence matrix `H ∈ ℝ^(m̄ × m)` with `H_{e, src e} = 1`, `H_{e, dst e} = -1`,
and `0` elsewhere. -/
noncomputable def OrientedGraph.incidenceMatrix {m mbar : ℕ} (G : OrientedGraph m mbar) :
    Matrix (Fin mbar) (Fin m) ℝ :=
  Matrix.of fun e i ↦ (if i = G.src e then 1 else 0) - (if i = G.dst e then 1 else 0)

/-- Definitional unfolding of `OrientedGraph.incidenceMatrix`. -/
theorem OrientedGraph.incidenceMatrix_def {m mbar : ℕ} (G : OrientedGraph m mbar) :
    G.incidenceMatrix =
      Matrix.of fun e i ↦
        (if i = G.src e then 1 else 0) - (if i = G.dst e then 1 else 0) := by
  rfl

@[simp]
theorem OrientedGraph.incidenceMatrix_apply {m mbar : ℕ} (G : OrientedGraph m mbar)
    (e : Fin mbar) (i : Fin m) :
    G.incidenceMatrix e i =
      (if i = G.src e then 1 else 0) - (if i = G.dst e then 1 else 0) := by
  rfl

/-- Linear map `H̄ = H ⊗ Iₙ` sending `x ∈ ℝᵐⁿ` to `(x_{src e} - x_{dst e})_{e} ∈ ℝ^(m̄·n)`. -/
noncomputable def OrientedGraph.liftedIncidenceLM {m mbar : ℕ} (G : OrientedGraph m mbar)
    (n : ℕ) : NetworkVec m n →ₗ[ℝ] EdgeVec mbar n where
  toFun x :=
    assembleEdgeVec mbar n (fun e ↦ agentBlockCLM m n (G.src e) x - agentBlockCLM m n (G.dst e) x)
  map_add' x y := by
    ext ⟨e, r⟩
    simp only [assembleEdgeVec_apply, PiLp.add_apply, PiLp.sub_apply, agentBlockCLM_apply]
    ring
  map_smul' a x := by
    ext ⟨e, r⟩
    simp only [assembleEdgeVec_apply, PiLp.smul_apply, PiLp.sub_apply, agentBlockCLM_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- Bounded linear operator `H̄ = H ⊗ Iₙ`. -/
noncomputable def OrientedGraph.liftedIncidenceCLM {m mbar : ℕ} (G : OrientedGraph m mbar)
    (n : ℕ) : NetworkVec m n →L[ℝ] EdgeVec mbar n :=
  (G.liftedIncidenceLM n).toContinuousLinearMap

@[simp]
theorem OrientedGraph.edgeBlockCLM_liftedIncidenceCLM {m mbar : ℕ} (G : OrientedGraph m mbar)
    (n : ℕ) (x : NetworkVec m n) (e : Fin mbar) :
    edgeBlockCLM mbar n e (G.liftedIncidenceCLM n x) =
      agentBlockCLM m n (G.src e) x - agentBlockCLM m n (G.dst e) x := by
  ext r
  rfl

end GraphIncidence

/-! ### Edge agreement specifications, orthogonal projections, and consistency -/

section EdgeAgreements

/-- Linear edge-agreement constraints `A_e (x_{src e} - x_{dst e}) = b_e` across `m̄` edges. -/
structure EdgeAgreementData (mbar n : ℕ) where
  /-- Constraint dimension `d_e` for each edge `e`. -/
  dim : Fin mbar → ℕ
  /-- Constraint matrix `A_e ∈ ℝ^(d_e × n)` for edge `e`. -/
  mat : ∀ e : Fin mbar, Matrix (Fin (dim e)) (Fin n) ℝ
  /-- Constraint right-hand side `b_e ∈ ℝ^(d_e)` for edge `e`. -/
  rhs : ∀ e : Fin mbar, EuclideanSpace ℝ (Fin (dim e))
  /-- Full-row-rank condition ensuring `A_e A_eᵀ` is invertible. -/
  gram_invertible : ∀ e : Fin mbar, IsUnit ((mat e * (mat e)ᵀ).det)

/-- Orthogonal projection matrix `P_e = A_eᵀ (A_e A_eᵀ)⁻¹ A_e ∈ ℝ^(n × n)`. -/
noncomputable def EdgeAgreementData.projMatrix {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : Matrix (Fin n) (Fin n) ℝ :=
  (D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹ * D.mat e

/-- Definitional unfolding of `EdgeAgreementData.projMatrix`. -/
theorem EdgeAgreementData.projMatrix_def {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) :
    D.projMatrix e = (D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹ * D.mat e := by
  rfl

/-- Transformed edge offset `b̄_e = A_eᵀ (A_e A_eᵀ)⁻¹ b_e ∈ ℝⁿ`. -/
noncomputable def EdgeAgreementData.projOffset {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : AgentVec n :=
  WithLp.toLp 2 (((D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹) *ᵥ (D.rhs e).ofLp)

/-- Definitional unfolding of `EdgeAgreementData.projOffset`. -/
theorem EdgeAgreementData.projOffset_def {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) :
    D.projOffset e =
      WithLp.toLp 2 (((D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹) *ᵥ (D.rhs e).ofLp) := by
  rfl

/-- Linear map on `ℝⁿ` multiplying by `P_e`. -/
noncomputable def EdgeAgreementData.edgeProjLM {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : AgentVec n →ₗ[ℝ] AgentVec n where
  toFun v := WithLp.toLp 2 ((D.projMatrix e) *ᵥ v.ofLp)
  map_add' u v := by
    ext r
    simp [Matrix.mulVec_add]
  map_smul' a v := by
    ext r
    simp [Matrix.mulVec_smul]

/-- Bounded linear operator on `ℝⁿ` multiplying by `P_e`. -/
noncomputable def EdgeAgreementData.edgeProjCLM {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : AgentVec n →L[ℝ] AgentVec n :=
  (D.edgeProjLM e).toContinuousLinearMap

@[simp]
theorem EdgeAgreementData.edgeProjCLM_apply {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) (v : AgentVec n) :
    D.edgeProjCLM e v = WithLp.toLp 2 ((D.projMatrix e) *ᵥ v.ofLp) := by
  rfl

/-- Block-diagonal projection operator `P̄ = diag(P_1, ..., P_{m̄})`. -/
noncomputable def EdgeAgreementData.blockProjLM {mbar n : ℕ} (D : EdgeAgreementData mbar n) :
    EdgeVec mbar n →ₗ[ℝ] EdgeVec mbar n where
  toFun z := assembleEdgeVec mbar n (fun e ↦ D.edgeProjCLM e (edgeBlockCLM mbar n e z))
  map_add' z₁ z₂ := by
    ext ⟨e, r⟩
    simp [Matrix.mulVec_add]
  map_smul' a z := by
    ext ⟨e, r⟩
    simp

/-- Bounded block-diagonal projection operator `P̄`. -/
noncomputable def EdgeAgreementData.blockProjCLM {mbar n : ℕ} (D : EdgeAgreementData mbar n) :
    EdgeVec mbar n →L[ℝ] EdgeVec mbar n :=
  D.blockProjLM.toContinuousLinearMap

@[simp]
theorem EdgeAgreementData.edgeBlockCLM_blockProjCLM {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (z : EdgeVec mbar n) (e : Fin mbar) :
    edgeBlockCLM mbar n e (D.blockProjCLM z) = D.edgeProjCLM e (edgeBlockCLM mbar n e z) := by
  ext r
  rfl

/-- Stacked transformed edge-offset vector `b̄ = col(b̄_1, ..., b̄_{m̄})`. -/
noncomputable def EdgeAgreementData.stackedOffset {mbar n : ℕ} (D : EdgeAgreementData mbar n) :
    EdgeVec mbar n :=
  assembleEdgeVec mbar n D.projOffset

@[simp]
theorem EdgeAgreementData.edgeBlockCLM_stackedOffset {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) :
    edgeBlockCLM mbar n e D.stackedOffset = D.projOffset e := by
  ext r
  rfl

/-- Consistency assumption: any two opposite-orientation edges
between the same pair of vertices have matching matrices `A_{ij} = A_{ji}` and negated offsets
`b_{ij} = -b_{ji}`. -/
def IsConsistentEdgeAgreement {m mbar n : ℕ} (G : OrientedGraph m mbar)
    (D : EdgeAgreementData mbar n) : Prop :=
  ∀ e₁ e₂ : Fin mbar, G.src e₁ = G.dst e₂ → G.dst e₁ = G.src e₂ →
    ∃ hdim : D.dim e₁ = D.dim e₂,
      (∀ r c, D.mat e₁ r c = D.mat e₂ (hdim ▸ r) c) ∧
      (∀ r, (D.rhs e₁).ofLp r = -(D.rhs e₂).ofLp (hdim ▸ r))

/-- Well-configuredness assumption:
`ker H̄ᵀ ∩ image P̄ = {0}`. -/
def IsWellConfigured {m mbar n : ℕ} (G : OrientedGraph m mbar)
    (D : EdgeAgreementData mbar n) : Prop :=
  LinearMap.ker (G.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
    LinearMap.range D.blockProjCLM.toLinearMap = ⊥

/-- Definitional unfolding of `IsWellConfigured`. -/
theorem IsWellConfigured_def {m mbar n : ℕ} (G : OrientedGraph m mbar)
    (D : EdgeAgreementData mbar n) :
    IsWellConfigured G D ↔
      LinearMap.ker (G.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
        LinearMap.range D.blockProjCLM.toLinearMap = ⊥ :=
  Iff.rfl

/-- Bilateral neighbor-indexed edge-agreement data `(A_{ij}, b_{ij})` for an undirected graph
`G`, where each agent `i` holds
private constraint matrices and offsets for every neighbor `j ∈ 𝒩_i`. -/
structure BilateralEdgeAgreementData {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) where
  /-- Constraint dimension `d_{ij}` for neighboring pair `(i, j)`. -/
  dim : ∀ i j : Fin m, G.Adj i j → ℕ
  /-- Constraint matrix `A_{ij} ∈ ℝ^(d_{ij} × n)` held by agent `i` for neighbor `j`. -/
  mat : ∀ (i j : Fin m) (h : G.Adj i j), Matrix (Fin (dim i j h)) (Fin n) ℝ
  /-- Constraint right-hand side `b_{ij} ∈ ℝ^(d_{ij})` held by agent `i` for neighbor `j`. -/
  rhs : ∀ (i j : Fin m) (h : G.Adj i j), EuclideanSpace ℝ (Fin (dim i j h))
  /-- Full-row-rank condition ensuring `A_{ij} A_{ij}ᵀ` is invertible. -/
  gram_invertible : ∀ (i j : Fin m) (h : G.Adj i j), IsUnit ((mat i j h * (mat i j h)ᵀ).det)

/-- Bilateral consistency assumption: for every neighboring pair
`(i, j) ∈ ℰ`, `A_{ij} = A_{ji}` and `b_{ij} = -b_{ji}`. -/
def BilateralEdgeAgreementData.IsConsistent {m n : ℕ} {G : SimpleGraph (Fin m)}
    (B : BilateralEdgeAgreementData G n) : Prop :=
  ∀ (i j : Fin m) (h : G.Adj i j),
    ∃ hdim : B.dim i j h = B.dim j i h.symm,
      (∀ r c, B.mat i j h r c = B.mat j i h.symm (hdim ▸ r) c) ∧
      (∀ r, (B.rhs i j h).ofLp r = -(B.rhs j i h.symm).ofLp (hdim ▸ r))

/-- Extract oriented `EdgeAgreementData` from bilateral neighbor data along any chosen edge
orientation `G : OrientedGraph m mbar`. -/
noncomputable def BilateralEdgeAgreementData.toOrientedData {m mbar n : ℕ}
    (G : OrientedGraph m mbar) (B : BilateralEdgeAgreementData G.graph n) :
    EdgeAgreementData mbar n where
  dim e := B.dim (G.src e) (G.dst e) (G.adj e)
  mat e := B.mat (G.src e) (G.dst e) (G.adj e)
  rhs e := B.rhs (G.src e) (G.dst e) (G.adj e)
  gram_invertible e := B.gram_invertible (G.src e) (G.dst e) (G.adj e)

end EdgeAgreements

/-! ### Constrained edge-agreement optimization problem and ADMM reformulation -/

section ProblemAndAdmm

/-- Distributed optimization problem with private local convex objectives `fᵢ`, local constraint
sets `𝒳ᵢ`, and linear edge agreements `A_e (x_{src e} - x_{dst e}) = b_e`. -/
structure EdgeAgreementProblem (m mbar n : ℕ) where
  /-- Communication network with oriented edge indexing. -/
  graph : OrientedGraph m mbar
  /-- Linear edge-agreement constraints. -/
  edgeData : EdgeAgreementData mbar n
  /-- Agent `i`'s local objective function `fᵢ : ℝⁿ → ℝ`. -/
  localObj : Fin m → AgentVec n → ℝ
  /-- Agent `i`'s local closed convex constraint set `𝒳ᵢ ⊆ ℝⁿ`. -/
  localSet : Fin m → Set (AgentVec n)

/-- Global sum of local objectives `f(x) = ∑ᵢ fᵢ(xᵢ)`. -/
noncomputable def EdgeAgreementProblem.totalObj {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) : ℝ :=
  ∑ i : Fin m, P.localObj i (agentBlockCLM m n i x)

/-- Definitional unfolding of `EdgeAgreementProblem.totalObj`. -/
theorem EdgeAgreementProblem.totalObj_def {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) :
    P.totalObj x = ∑ i : Fin m, P.localObj i (agentBlockCLM m n i x) := by
  rfl

/-- Local set membership `xᵢ ∈ 𝒳ᵢ` for all agents `i`. -/
def EdgeAgreementProblem.SatisfiesLocalSets {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) : Prop :=
  ∀ i : Fin m, agentBlockCLM m n i x ∈ P.localSet i

/-- Edge agreement satisfaction `A_e (x_{src e} - x_{dst e}) = b_e` for all edges `e`. -/
def EdgeAgreementProblem.SatisfiesEdgeAgreements {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) : Prop :=
  ∀ e : Fin mbar,
    (P.edgeData.mat e) *ᵥ
      (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp =
    (P.edgeData.rhs e).ofLp

/-- Primal feasibility for Problem `\label{problem_interest}`. -/
def EdgeAgreementProblem.IsFeasible {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) : Prop :=
  P.SatisfiesLocalSets x ∧ P.SatisfiesEdgeAgreements x

/-- Global primal optimality for Problem `\label{problem_interest}`. -/
def EdgeAgreementProblem.IsOptimal {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (xStar : NetworkVec m n) : Prop :=
  P.IsFeasible xStar ∧ ∀ x : NetworkVec m n, P.IsFeasible x → P.totalObj xStar ≤ P.totalObj x

/-- Solution existence assumption. -/
def EdgeAgreementProblem.HasSolution {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) : Prop :=
  ∃ xStar : NetworkVec m n, P.IsOptimal xStar

/-- Sum of convex indicator functions `∑ᵢ ℐ_{𝒳ᵢ}(zᵢ)` in `EReal`. -/
noncomputable def EdgeAgreementProblem.indicatorSum {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) : EReal :=
  ∑ i : Fin m, VariationalAnalysis.charIndicator (P.localSet i) (agentBlockCLM m n i z)

/-- Definitional unfolding of `EdgeAgreementProblem.indicatorSum`. -/
theorem EdgeAgreementProblem.indicatorSum_def {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    P.indicatorSum z =
      ∑ i : Fin m,
        VariationalAnalysis.charIndicator (P.localSet i) (agentBlockCLM m n i z) := by
  rfl

/-- Extended-real split objective `ℓ(x, z) = f(x) + ∑ᵢ ℐ_{𝒳ᵢ}(zᵢ)`. -/
noncomputable def EdgeAgreementProblem.splitObjEReal {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) : EReal :=
  (P.totalObj x : EReal) + P.indicatorSum z

/-- Real-valued split objective `ℓ(x, z)` on feasible points. -/
noncomputable def EdgeAgreementProblem.splitObjReal {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) : ℝ :=
  P.totalObj x + (P.indicatorSum z).toReal

/-- Optimal objective value `ℓ*` of Problem `\label{problem_interest_revised_2}`. -/
noncomputable def EdgeAgreementProblem.optimalObjValue {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) : ℝ :=
  sInf { v : ℝ | ∃ x z : NetworkVec m n,
    P.SatisfiesLocalSets z ∧ x = z ∧ P.SatisfiesEdgeAgreements x ∧ v = P.splitObjReal x z }

/-- Bounded linear map into `DualVec m n` from a pair of bounded linear operators. -/
noncomputable def prodToDualCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m n : ℕ}
    (f₁ : E →L[ℝ] NetworkVec m n) (f₂ : E →L[ℝ] NetworkVec m n) :
    E →L[ℝ] DualVec m n :=
  ((WithLp.linearEquiv 2 ℝ (NetworkVec m n × NetworkVec m n)).symm.toLinearMap.comp
    (f₁.toLinearMap.prod f₂.toLinearMap)).toContinuousLinearMap

@[simp]
theorem prodToDualCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m n : ℕ}
    (f₁ : E →L[ℝ] NetworkVec m n) (f₂ : E →L[ℝ] NetworkVec m n) (x : E) :
    prodToDualCLM f₁ f₂ x = mkDualVec (f₁ x) (f₂ x) := by
  rfl

/-- Compact constraint operator `C : ℝᵐⁿ →L[ℝ] DualVec m n` sending `x ↦ (x, H̄ᵀ P̄ H̄ x)`. -/
noncomputable def EdgeAgreementProblem.compactC {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) : NetworkVec m n →L[ℝ] DualVec m n :=
  prodToDualCLM (ContinuousLinearMap.id ℝ (NetworkVec m n))
    ((P.graph.liftedIncidenceCLM n).adjoint.comp
      (P.edgeData.blockProjCLM.comp (P.graph.liftedIncidenceCLM n)))

@[simp]
theorem EdgeAgreementProblem.compactC_apply {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) :
    P.compactC x =
      mkDualVec x ((P.graph.liftedIncidenceCLM n).adjoint
        (P.edgeData.blockProjCLM (P.graph.liftedIncidenceCLM n x))) := by
  rfl

/-- Compact constraint operator `D : ℝᵐⁿ →L[ℝ] DualVec m n` sending `z ↦ (-z, 0)`. -/
noncomputable def compactD (m n : ℕ) : NetworkVec m n →L[ℝ] DualVec m n :=
  prodToDualCLM (-ContinuousLinearMap.id ℝ (NetworkVec m n)) 0

@[simp]
theorem compactD_apply (m n : ℕ) (z : NetworkVec m n) :
    compactD m n z = mkDualVec (-z) 0 := by
  rfl

/-- Compact constraint right-hand side `E = (0, H̄ᵀ P̄ b̄) ∈ DualVec m n`. -/
noncomputable def EdgeAgreementProblem.compactE {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) : DualVec m n :=
  mkDualVec 0
    ((P.graph.liftedIncidenceCLM n).adjoint (P.edgeData.blockProjCLM P.edgeData.stackedOffset))

@[simp]
theorem EdgeAgreementProblem.compactE_def {m mbar n : ℕ} (P : EdgeAgreementProblem m mbar n) :
    P.compactE = mkDualVec 0
      ((P.graph.liftedIncidenceCLM n).adjoint
        (P.edgeData.blockProjCLM P.edgeData.stackedOffset)) := by
  rfl

/-- Constraint residual `r(x, z) = C x + D z - E`. -/
noncomputable def EdgeAgreementProblem.residual {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) : DualVec m n :=
  P.compactC x + compactD m n z - P.compactE

/-- Definitional unfolding of `EdgeAgreementProblem.residual`. -/
theorem EdgeAgreementProblem.residual_def {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) :
    P.residual x z = P.compactC x + compactD m n z - P.compactE := by
  rfl

/-- Unaugmented Lagrangian `L₀(x, z, y)` of the split problem. -/
noncomputable def EdgeAgreementProblem.unaugLagrangian {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) (y : DualVec m n) : EReal :=
  ADMM.admmLagrangian (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
    P.compactC (compactD m n) P.compactE x z y

/-- Compact augmented Lagrangian `L_ρ(x, z, y)` of the split problem. -/
noncomputable def EdgeAgreementProblem.compactAugLagrangian {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (ρ : ℝ) (x z : NetworkVec m n) (y : DualVec m n) :
    EReal :=
  ADMM.admmAugLagrangian (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
    P.compactC (compactD m n) P.compactE ρ x z y

/-- Saddle-point assumption: `f` is convex on `ℝᵐⁿ` and `L₀` admits
a saddle point `(x*, z*, y*)`. -/
def EdgeAgreementProblem.HasSaddlePoint {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) : Prop :=
  ConvexOn ℝ Set.univ P.totalObj ∧
    ∃ (xStar zStar : NetworkVec m n) (yStar : DualVec m n),
      ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
        P.compactC (compactD m n) P.compactE xStar zStar yStar

/-- Centralized compact ADMM trajectory `(x_k, z_k, y_k)`. -/
def EdgeAgreementProblem.IsCompactAdmmTraj {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (ρ : ℝ)
    (x z : ℕ → NetworkVec m n) (y : ℕ → DualVec m n) : Prop :=
  ∀ k : ℕ,
    ADMM.IsAdmmXMin P.totalObj P.compactC (compactD m n) P.compactE ρ (z k) (y k) (x (k + 1)) ∧
    ADMM.IsAdmmZMin P.indicatorSum P.compactC (compactD m n) P.compactE ρ
      (x (k + 1)) (y k) (z (k + 1)) ∧
    y (k + 1) = ADMM.admmDualUpdate P.compactC (compactD m n) P.compactE ρ
      (x (k + 1)) (z (k + 1)) (y k)

/-- Definitional unfolding of `EdgeAgreementProblem.IsCompactAdmmTraj`. -/
theorem EdgeAgreementProblem.IsCompactAdmmTraj_def {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (ρ : ℝ)
    (x z : ℕ → NetworkVec m n) (y : ℕ → DualVec m n) :
    P.IsCompactAdmmTraj ρ x z y ↔
      ∀ k : ℕ,
        ADMM.IsAdmmXMin P.totalObj P.compactC (compactD m n) P.compactE ρ (z k) (y k) (x (k + 1)) ∧
        ADMM.IsAdmmZMin P.indicatorSum P.compactC (compactD m n) P.compactE ρ
          (x (k + 1)) (y k) (z (k + 1)) ∧
        y (k + 1) = ADMM.admmDualUpdate P.compactC (compactD m n) P.compactE ρ
          (x (k + 1)) (z (k + 1)) (y k) :=
  Iff.rfl

/-- Sum over all incident edges `j ∈ 𝒩_i` of the projected edge residual
`P_{ij}(x_i - x_j - b̄_{ij})` for agent `i`, accounting for both outgoing edges (`src e = i`,
offset `b̄_e`) and incoming edges (`dst e = i`, negated offset `-b̄_e` by Assumption 2). -/
noncomputable def EdgeAgreementProblem.edgeNeighborResidualSum {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (i : Fin m)
    (xi : AgentVec n) (xOther : NetworkVec m n) : AgentVec n :=
  (∑ e : Fin mbar with P.graph.src e = i,
    P.edgeData.edgeProjCLM e
      (xi - agentBlockCLM m n (P.graph.dst e) xOther - P.edgeData.projOffset e)) +
  (∑ e : Fin mbar with P.graph.dst e = i,
    P.edgeData.edgeProjCLM e
      (xi - agentBlockCLM m n (P.graph.src e) xOther + P.edgeData.projOffset e))

/-- Sum over all incident edges `j ∈ 𝒩_i` of `‖P_{ij}(x_i - x_j - b̄_{ij})‖²` for agent `i`. -/
noncomputable def EdgeAgreementProblem.edgeNeighborPenaltySqSum {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (i : Fin m)
    (xi : AgentVec n) (xOther : NetworkVec m n) : ℝ :=
  (∑ e : Fin mbar with P.graph.src e = i,
    ‖P.edgeData.edgeProjCLM e
      (xi - agentBlockCLM m n (P.graph.dst e) xOther - P.edgeData.projOffset e)‖ ^ 2) +
  (∑ e : Fin mbar with P.graph.dst e = i,
    ‖P.edgeData.edgeProjCLM e
      (xi - agentBlockCLM m n (P.graph.src e) xOther + P.edgeData.projOffset e)‖ ^ 2)

/-- Neighbor-wise distributed parallel ADMM update step. -/
def EdgeAgreementProblem.IsDistributedAdmmStep {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (ρ : ℝ)
    (xk zk lamk muk xk1 zk1 lamk1 muk1 : NetworkVec m n) : Prop :=
  (∀ i : Fin m, ∀ xi : AgentVec n,
    P.localObj i (agentBlockCLM m n i xk1) +
      ⟪agentBlockCLM m n i lamk, agentBlockCLM m n i xk1⟫_ℝ +
      (ρ / 2) * ‖agentBlockCLM m n i xk1 - agentBlockCLM m n i zk‖ ^ 2 +
      ⟪agentBlockCLM m n i muk,
        P.edgeNeighborResidualSum i (agentBlockCLM m n i xk1) xk⟫_ℝ +
      (ρ / 2) * P.edgeNeighborPenaltySqSum i (agentBlockCLM m n i xk1) xk ≤
    P.localObj i xi +
      ⟪agentBlockCLM m n i lamk, xi⟫_ℝ +
      (ρ / 2) * ‖xi - agentBlockCLM m n i zk‖ ^ 2 +
      ⟪agentBlockCLM m n i muk, P.edgeNeighborResidualSum i xi xk⟫_ℝ +
      (ρ / 2) * P.edgeNeighborPenaltySqSum i xi xk) ∧
  (∀ i : Fin m,
    agentBlockCLM m n i zk1 ∈ P.localSet i ∧
    ∀ zi ∈ P.localSet i,
      ‖agentBlockCLM m n i zk1 -
        (agentBlockCLM m n i xk1 + ρ⁻¹ • agentBlockCLM m n i lamk)‖ ^ 2 ≤
      ‖zi - (agentBlockCLM m n i xk1 + ρ⁻¹ • agentBlockCLM m n i lamk)‖ ^ 2) ∧
  (lamk1 = lamk + (xk1 - zk1)) ∧
  (∀ i : Fin m,
    agentBlockCLM m n i muk1 =
      agentBlockCLM m n i muk +
        P.edgeNeighborResidualSum i (agentBlockCLM m n i xk1) xk1)

end ProblemAndAdmm

end Papers.arxiv_2409_00936
