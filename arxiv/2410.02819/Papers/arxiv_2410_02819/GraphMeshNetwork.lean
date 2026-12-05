module
/- Source paper attribution (adapted work):
   Adapted from Marien Chenaud, Frédéric Magoulès, José Alves
   (https://arxiv.org/abs/2410.02819v1); copyright (c) 2024 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/
public import PaperLib.Analysis.Approximation.BarronRidge
public import TauCeti.Geometry.Neuromanifold.Dense
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
/-!
# Directed Attributed Mesh Graphs, PiGMeN Architecture, and Spatial Invariances

Formalizes the graph-mesh neural network architecture and physical spatial invariance theory of
Marien Chenaud, Frédéric Magoulès, and José Alves, *Physics-Informed Graph-Mesh Networks for PDEs:
A hybrid approach for complex problems* (`arXiv:2410.02819`):

1. **Directed attributed mesh graphs and message-passing blocks**:
   directed edges $E = \{(e_k, r_k, s_k)\}_{k=1:N^e}$ and node attributes $V = \{v_i\}_{i=1:N^v}$,
   per-edge updates $e'_k = \phi^e(e_k, v_{r_k}, v_{s_k})$, sum aggregation
   $\bar{e}'_i = \sum_{r_k = i} e'_k$, per-node updates $v'_i = \phi^v(\bar{e}'_i, v_i)$,
   iterated $L$-block message passing, joint vertex-edge permutation equivariance, and $1$-hop
   incoming locality.
2. **ReLU multilayer perceptrons, residual processors, standardization, and PiGMeN**:
   depth-$L$ and two-layer ReLU specifications on `TauCeti.Neuromanifold.MLPSpec` with `Real.relu`
   activations, continuity of realized networks, residual MLP blocks, pre-encoder feature
   standardization with guarded affine recovery, general Encoder–Processor–Decoder graph evaluators,
   and the concrete PiGMeN hyperparameter specification (`3` residual processor blocks of depth `2`
   and latent/hidden width `64`, non-residual `2`-layer encoders and node decoder).
3. **Relative spatial edge coordinates and Euclidean invariances**:
   mesh connectivity graphs embedded in `EuclideanSpace ℝ (Fin d)`, relative displacements
   $x_i - x_j$, Euclidean edge lengths $d_{ij} = \|x_i - x_j\|$, concatenated edge features
   $[x_i - x_j \mathbin{\Vert} d_{ij}] \in \mathbb{R}^{d+1}$ (`4`-dimensional in 3D), exact
   invariance under translations $x \mapsto x + \delta$ and orthogonal transformation laws under
   Euclidean rigid motions `EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)`, exact
   spatial translation invariance of PiGMeN, a non-constant 3D `table1PiGMeNArch` separation
   witness, and the characterization `(∀ x δ, dense (W, b) (x + δ) = dense (W, b) x) ↔ W = 0`
   together with explicit non-translation-invariant coordinate ReLU MLP witnesses.

## Main declarations

* Graph message passing: `DirectedAttrEdge`, `AttributedMeshGraph`,
  `Papers.arxiv_2410_02819.AttributedMeshGraph.reindex`, `Papers.arxiv_2410_02819.GraphNetBlock`,
  `GraphNetBlock.updatedEdgeAttr`, `GraphNetBlock.incomingEdgeSum`,
  `GraphNetBlock.updatedNodeAttr`, `GraphNetBlock.step`,
  `GraphNetBlock.step_reindex`, `GraphNetBlock.step_nodes_congr_local`,
  `Papers.arxiv_2410_02819.iteratedStep`, `Papers.arxiv_2410_02819.iteratedStep_reindex`.
* ReLU MLPs, standardization, and PiGMeN: `Papers.arxiv_2410_02819.reluMLPSpec`,
  `continuous_reluMLPSpec_realize`, `twoLayerReLUSpec`,
  `Papers.arxiv_2410_02819.mkTwoLayerParams`, `Papers.arxiv_2410_02819.residualMLPRealize`,
  `Papers.arxiv_2410_02819.residualEdgeUpdate`, `Papers.arxiv_2410_02819.residualNodeUpdate`,
  `Papers.arxiv_2410_02819.processorGraphNetBlock`, `Papers.arxiv_2410_02819.standardizeVec`,
  `standardizeVec_scale_add_mean`, `standardizeEquiv`,
  `Papers.arxiv_2410_02819.EncoderProcessorDecoderSpec`, `Papers.arxiv_2410_02819.PiGMeNArch`,
  `Papers.arxiv_2410_02819.pigmenSpatialArch`, `Papers.arxiv_2410_02819.table1PiGMeNArch`,
  `Papers.arxiv_2410_02819.PiGMeNArch.Parameters`, `Papers.arxiv_2410_02819.PiGMeNArch.forward`.
* Spatial coordinates and invariances: `Papers.arxiv_2410_02819.MeshConnectivity`,
  `relDisp`, `edgeDist`, `relativeEdgeCoord`,
  `Papers.arxiv_2410_02819.relDispMeshGraph`, `Papers.arxiv_2410_02819.spatialMeshGraph`,
  `Papers.arxiv_2410_02819.relDisp_translate`, `Papers.arxiv_2410_02819.edgeDist_translate`,
  `relativeEdgeCoord_translate`, `relDisp_affineIsometryEquiv`,
  `edgeDist_affineIsometryEquiv`, `spatialMeshGraph_translate`,
  `Papers.arxiv_2410_02819.pigmenForward_translate_invariant`,
  `Papers.arxiv_2410_02819.table1PiGMeNArch_forward_translate_invariant`,
  `Papers.arxiv_2410_02819.continuous_pigmenSpatialArch_forward`,
  `Papers.arxiv_2410_02819.dense_translate_invariant_iff_eq_zero`,
  `Papers.arxiv_2410_02819.exists_twoLayerReLU_not_translate_invariant`,
  `Papers.arxiv_2410_02819.exists_table1PiGMeNArch_nonconst_translate_invariant`.

## Source correspondence

* Section 1.2 (`subsec:graphDL`, `eq:gn1`, `eq:gn2`, `fig:architecture`):
  `DirectedAttrEdge`, `AttributedMeshGraph`, `GraphNetBlock`, `GraphNetBlock.step`,
  `GraphNetBlock.step_reindex`, `GraphNetBlock.step_nodes_congr_local`, `iteratedStep`,
  `iteratedStep_reindex`, `EncoderProcessorDecoderSpec`.
* Section 2.1 (`fig:connected_bias`, `fig:fullyconnected`, `fig:localbias`):
  `relDisp`, `edgeDist`, `relativeEdgeCoord`, `relDispMeshGraph`, `spatialMeshGraph`,
  `relDisp_translate`, `edgeDist_translate`, `relativeEdgeCoord_translate`,
  `relDisp_affineIsometryEquiv`, `edgeDist_affineIsometryEquiv`, `spatialMeshGraph_translate`,
  `pigmenForward_relDisp_translate_invariant`, `dense_translate_invariant_iff_eq_zero`,
  `exists_twoLayerReLU_not_translate_invariant`,
  `exists_stackedTwoNode_twoLayerReLU_not_translate_invariant`.
* Sections 3.1–3.2 (`sec:model`, `table:architecture`, `subsec:input`):
  `reluMLPSpec`, `twoLayerReLUSpec`, `residualMLPRealize`, `residualEdgeUpdate`,
  `residualNodeUpdate`, `processorGraphNetBlock`, `standardizeVec`,
  `standardizeVec_scale_add_mean`, `PiGMeNArch`, `pigmenSpatialArch`, `table1PiGMeNArch`,
  `PiGMeNArch.Parameters`, `PiGMeNArch.forward`, `pigmenForward_translate_invariant`,
  `table1PiGMeNArch_forward_translate_invariant`, `continuous_pigmenSpatialArch_forward`,
  `exists_table1PiGMeNArch_nonconst_translate_invariant`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02819

open Matrix

/-! ### 1. Directed Attributed Mesh Graphs and Message-Passing Blocks -/

section GraphMessagePassing

/-- A directed attributed edge `(e_k, r_k, s_k)` on `Nv` vertices consisting of its edge attribute
`attr : EAttr`, receiver vertex index `receiver : Fin Nv`, and sender vertex index
`sender : Fin Nv`. -/
@[ext]
structure DirectedAttrEdge (Nv : ℕ) (EAttr : Type*) where
  /-- The edge feature attribute `e_k`. -/
  attr : EAttr
  /-- The index `r_k` of the receiver vertex. -/
  receiver : Fin Nv
  /-- The index `s_k` of the sender vertex. -/
  sender : Fin Nv

namespace DirectedAttrEdge
variable {Nv : ℕ} {EAttr : Type*}

/-- Relabels the receiver and sender endpoints of a directed attributed edge along a vertex
permutation `σv : Fin Nv ≃ Fin Nv`. -/
def reindex (e : DirectedAttrEdge Nv EAttr) (σv : Fin Nv ≃ Fin Nv) :
    DirectedAttrEdge Nv EAttr :=
  ⟨e.attr, σv e.receiver, σv e.sender⟩

theorem reindex_def (e : DirectedAttrEdge Nv EAttr) (σv : Fin Nv ≃ Fin Nv) :
    e.reindex σv = ⟨e.attr, σv e.receiver, σv e.sender⟩ := rfl

@[simp, grind =] theorem reindex_attr (e : DirectedAttrEdge Nv EAttr) (σv : Fin Nv ≃ Fin Nv) :
    (e.reindex σv).attr = e.attr := rfl
@[simp, grind =] theorem reindex_receiver (e : DirectedAttrEdge Nv EAttr) (σv : Fin Nv ≃ Fin Nv) :
    (e.reindex σv).receiver = σv e.receiver := rfl
@[simp, grind =] theorem reindex_sender (e : DirectedAttrEdge Nv EAttr) (σv : Fin Nv ≃ Fin Nv) :
    (e.reindex σv).sender = σv e.sender := rfl
@[simp, grind =] theorem reindex_refl (e : DirectedAttrEdge Nv EAttr) :
    e.reindex (Equiv.refl (Fin Nv)) = e := by ext <;> rfl
@[simp, grind =] theorem reindex_reindex (e : DirectedAttrEdge Nv EAttr)
    (σv τv : Fin Nv ≃ Fin Nv) : (e.reindex σv).reindex τv = e.reindex (σv.trans τv) := by
  ext <;> rfl

end DirectedAttrEdge

/-- A directed attributed mesh graph `G = (V, E)` with `Nv` vertices carrying attributes in `VAttr`
and `Ne` directed edges carrying attributes in `EAttr` along with receiver and sender indices. -/
@[ext]
structure AttributedMeshGraph (Nv Ne : ℕ) (VAttr EAttr : Type*) where
  /-- Vertex attributes `v_i` indexed by `i : Fin Nv`. -/
  nodes : Fin Nv → VAttr
  /-- Directed attributed edges `(e_k, r_k, s_k)` indexed by `k : Fin Ne`. -/
  edges : Fin Ne → DirectedAttrEdge Nv EAttr

namespace AttributedMeshGraph
variable {Nv Ne : ℕ} {VAttr EAttr : Type*}

/-- Permutes vertex indices by `σv : Fin Nv ≃ Fin Nv` and edge indices by `σe : Fin Ne ≃ Fin Ne`,
pushing vertex labels forward along `σv` and edge labels forward along `σe`. -/
def reindex (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    AttributedMeshGraph Nv Ne VAttr EAttr where
  nodes i := G.nodes (σv.symm i)
  edges k := (G.edges (σe.symm k)).reindex σv

theorem reindex_def (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    G.reindex σv σe =
      ⟨fun i ↦ G.nodes (σv.symm i), fun k ↦ (G.edges (σe.symm k)).reindex σv⟩ := rfl

@[simp, grind =] theorem reindex_nodes (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (i : Fin Nv) :
    (G.reindex σv σe).nodes i = G.nodes (σv.symm i) := rfl
@[simp, grind =] theorem reindex_edges (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (k : Fin Ne) :
    (G.reindex σv σe).edges k = (G.edges (σe.symm k)).reindex σv := rfl
@[simp, grind =] theorem reindex_refl (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    G.reindex (Equiv.refl (Fin Nv)) (Equiv.refl (Fin Ne)) = G := by ext <;> simp
@[simp, grind =] theorem reindex_reindex (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv τv : Fin Nv ≃ Fin Nv) (σe τe : Fin Ne ≃ Fin Ne) :
    (G.reindex σv σe).reindex τv τe = G.reindex (σv.trans τv) (σe.trans τe) := by ext <;> simp

end AttributedMeshGraph

/-- A message-passing Graph Network block consisting of an edge update map
`edgeUpdate : EAttr → VAttr → VAttr → EAttr'` (`(e_k, v_{r_k}, v_{s_k}) ↦ e'_k`) and a node update
map `nodeUpdate : EAttr' → VAttr → VAttr'` (`(ē'_i, v_i) ↦ v'_i`) applied after summing updated
attributes over incoming edges. -/
@[ext]
structure GraphNetBlock (VAttr EAttr VAttr' EAttr' : Type*) where
  /-- Per-edge update function `φ^e(e_k, v_{r_k}, v_{s_k})`. -/
  edgeUpdate : EAttr → VAttr → VAttr → EAttr'
  /-- Per-node update function `φ^v(ē'_i, v_i)`. -/
  nodeUpdate : EAttr' → VAttr → VAttr'

namespace GraphNetBlock

section EdgeStep
variable {Nv Ne : ℕ} {VAttr EAttr VAttr' EAttr' : Type*}

/-- Per-edge updated attribute `e'_k = φ^e(e_k, v_{r_k}, v_{s_k})` at edge index `k : Fin Ne`. -/
def updatedEdgeAttr (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) : EAttr' :=
  B.edgeUpdate (G.edges k).attr (G.nodes (G.edges k).receiver) (G.nodes (G.edges k).sender)

theorem updatedEdgeAttr_def (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) :
    B.updatedEdgeAttr G k =
      B.edgeUpdate (G.edges k).attr (G.nodes (G.edges k).receiver)
        (G.nodes (G.edges k).sender) := rfl

@[simp, grind =] theorem updatedEdgeAttr_reindex (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (k : Fin Ne) :
    B.updatedEdgeAttr (G.reindex σv σe) k = B.updatedEdgeAttr G (σe.symm k) := by
  simp [updatedEdgeAttr_def]

end EdgeStep

section NodeAndGraphStep
variable {Nv Ne : ℕ} {VAttr EAttr VAttr' EAttr' : Type*} [AddCommMonoid EAttr']

/-- Sum-aggregated incoming updated edge attribute `ē'_i = ∑_{k : r_k = i} e'_k` at vertex
`i : Fin Nv`. -/
def incomingEdgeSum (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (i : Fin Nv) : EAttr' :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin Ne ↦ (G.edges k).receiver = i), B.updatedEdgeAttr G k

theorem incomingEdgeSum_def (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (i : Fin Nv) :
    B.incomingEdgeSum G i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin Ne ↦ (G.edges k).receiver = i),
        B.updatedEdgeAttr G k := rfl

/-- Updated vertex attribute `v'_i = φ^v(ē'_i, v_i)` at vertex `i : Fin Nv`. -/
def updatedNodeAttr (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (i : Fin Nv) : VAttr' :=
  B.nodeUpdate (B.incomingEdgeSum G i) (G.nodes i)

theorem updatedNodeAttr_def (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (i : Fin Nv) :
    B.updatedNodeAttr G i = B.nodeUpdate (B.incomingEdgeSum G i) (G.nodes i) := rfl

/-- One synchronous message-passing pass `G = (V, E) ↦ G' = (V', E')` through a Graph Network
block, updating edge attributes via `updatedEdgeAttr` while preserving edge endpoints and updating
vertex attributes via `updatedNodeAttr`. -/
def step (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    AttributedMeshGraph Nv Ne VAttr' EAttr' where
  nodes := B.updatedNodeAttr G
  edges k := ⟨B.updatedEdgeAttr G k, (G.edges k).receiver, (G.edges k).sender⟩

theorem step_def (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    B.step G =
      ⟨B.updatedNodeAttr G,
        fun k ↦ ⟨B.updatedEdgeAttr G k, (G.edges k).receiver, (G.edges k).sender⟩⟩ := rfl

@[simp, grind =] theorem step_nodes (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (i : Fin Nv) :
    (B.step G).nodes i = B.updatedNodeAttr G i := rfl
@[simp, grind =] theorem step_edges_attr (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) :
    ((B.step G).edges k).attr = B.updatedEdgeAttr G k := rfl
@[simp, grind =] theorem step_edges_receiver (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) :
    ((B.step G).edges k).receiver = (G.edges k).receiver := rfl
@[simp, grind =] theorem step_edges_sender (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) :
    ((B.step G).edges k).sender = (G.edges k).sender := rfl

@[simp, grind =] theorem incomingEdgeSum_reindex (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (i : Fin Nv) :
    B.incomingEdgeSum (G.reindex σv σe) i = B.incomingEdgeSum G (σv.symm i) := by
  rw [incomingEdgeSum_def, incomingEdgeSum_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv σe.symm _ _ fun k ↦ ?_
  simp [← σv.eq_symm_apply]

@[simp, grind =] theorem updatedNodeAttr_reindex (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (i : Fin Nv) :
    B.updatedNodeAttr (G.reindex σv σe) i = B.updatedNodeAttr G (σv.symm i) := by
  simp [updatedNodeAttr_def]

/-- **Node-and-edge permutation equivariance of a Graph Network block**: relabeling vertices by
`σv` and edges by `σe` commutes with `GraphNetBlock.step`. -/
@[simp, grind =]
theorem step_reindex (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    B.step (G.reindex σv σe) = (B.step G).reindex σv σe := by
  ext i <;> simp

/-- **One-hop incoming locality of a Graph Network block**: the updated vertex attribute at `i`
depends only on `G.nodes i`, the set of incoming edges `k` with `receiver = i`, and the edge and
sender vertex attributes along those incoming edges. -/
theorem step_nodes_congr_local (B : GraphNetBlock VAttr EAttr VAttr' EAttr')
    {G₁ G₂ : AttributedMeshGraph Nv Ne VAttr EAttr} {i : Fin Nv}
    (hnode : G₁.nodes i = G₂.nodes i)
    (hrecv : ∀ k : Fin Ne, (G₁.edges k).receiver = i ↔ (G₂.edges k).receiver = i)
    (hattr : ∀ k : Fin Ne, (G₁.edges k).receiver = i → (G₁.edges k).attr = (G₂.edges k).attr)
    (hsender : ∀ k : Fin Ne, (G₁.edges k).receiver = i →
      G₁.nodes (G₁.edges k).sender = G₂.nodes (G₂.edges k).sender) :
    (B.step G₁).nodes i = (B.step G₂).nodes i := by
  simp only [step_nodes, updatedNodeAttr_def, incomingEdgeSum_def, hnode]
  congr 1
  rw [Finset.filter_congr fun k _ ↦ hrecv k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk₂ : (G₂.edges k).receiver = i := (Finset.mem_filter.mp hk).2
  have hk₁ : (G₁.edges k).receiver = i := (hrecv k).mpr hk₂
  simp only [updatedEdgeAttr_def, hk₁, hk₂, hnode, hattr k hk₁, hsender k hk₁]

end NodeAndGraphStep
end GraphNetBlock

export GraphNetBlock
  (updatedEdgeAttr updatedEdgeAttr_def incomingEdgeSum incomingEdgeSum_def
    updatedNodeAttr updatedNodeAttr_def step_nodes step_edges_attr step_edges_receiver
    step_edges_sender step_reindex step_nodes_congr_local)

section IteratedMessagePassing
variable {Nv Ne L : ℕ} {VAttr EAttr : Type*} [AddCommMonoid EAttr]

/-- Sequential application of `L` homogeneous message-passing Graph Network blocks
`Bs : Fin L → GraphNetBlock VAttr EAttr VAttr EAttr` via `Fin.foldl`. -/
def iteratedStep (Bs : Fin L → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    AttributedMeshGraph Nv Ne VAttr EAttr :=
  Fin.foldl L (fun H l ↦ (Bs l).step H) G

theorem iteratedStep_def (Bs : Fin L → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    iteratedStep Bs G = Fin.foldl L (fun H l ↦ (Bs l).step H) G := rfl

@[simp, grind =] theorem iteratedStep_zero (Bs : Fin 0 → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) : iteratedStep Bs G = G :=
  Fin.foldl_zero _ G

@[simp, grind =] theorem iteratedStep_succ
    (Bs : Fin (L + 1) → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    iteratedStep Bs G = iteratedStep (fun l ↦ Bs l.succ) ((Bs 0).step G) :=
  Fin.foldl_succ _ G

/-- Splitting off the final block of an `(L + 1)`-step Graph Network processor chain. -/
theorem iteratedStep_succ_last (Bs : Fin (L + 1) → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) :
    iteratedStep Bs G =
      (Bs (Fin.last L)).step (iteratedStep (fun l ↦ Bs l.castSucc) G) :=
  Fin.foldl_succ_last _ G

@[simp, grind =] theorem iteratedStep_edges_receiver
    (Bs : Fin L → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) :
    ((iteratedStep Bs G).edges k).receiver = (G.edges k).receiver := by
  induction L generalizing G with
  | zero => rfl
  | succ L ih => rw [iteratedStep_succ, ih, step_edges_receiver]

@[simp, grind =] theorem iteratedStep_edges_sender
    (Bs : Fin L → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr) (k : Fin Ne) :
    ((iteratedStep Bs G).edges k).sender = (G.edges k).sender := by
  induction L generalizing G with
  | zero => rfl
  | succ L ih => rw [iteratedStep_succ, ih, step_edges_sender]

/-- **Node-and-edge permutation equivariance of iterated message passing**: relabeling vertices by
`σv` and edges by `σe` commutes with any `L`-block Graph Network processor chain. -/
@[simp, grind =]
theorem iteratedStep_reindex (Bs : Fin L → GraphNetBlock VAttr EAttr VAttr EAttr)
    (G : AttributedMeshGraph Nv Ne VAttr EAttr)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    iteratedStep Bs (G.reindex σv σe) = (iteratedStep Bs G).reindex σv σe := by
  induction L generalizing G with
  | zero => rfl
  | succ L ih => rw [iteratedStep_succ, step_reindex, ih, ← iteratedStep_succ]

end IteratedMessagePassing
end GraphMessagePassing

/-! ### 2. ReLU MLPs, Residual Processors, Standardization, and PiGMeN Architecture -/

section ReLUAndPiGMeN

/-- Multilayer perceptron specification of depth `L` over `ℝ` with layer widths `widths` and scalar
hidden activation `Real.relu` (`x ↦ max 0 x`). -/
def reluMLPSpec {L : ℕ} (widths : Fin (L + 1) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := widths
  activation _ := Real.relu

theorem reluMLPSpec_def {L : ℕ} (widths : Fin (L + 1) → ℕ) :
    reluMLPSpec widths = ⟨widths, fun _ ↦ Real.relu⟩ := rfl
@[simp, grind =] theorem reluMLPSpec_width {L : ℕ} (widths : Fin (L + 1) → ℕ) :
    (reluMLPSpec widths).width = widths := rfl
@[simp, grind =] theorem reluMLPSpec_activation {L : ℕ} (widths : Fin (L + 1) → ℕ)
    (j : Fin (L - 1)) : (reluMLPSpec widths).activation j = Real.relu := rfl

/-- Each hidden scalar activation of `reluMLPSpec` agrees with the single-coordinate
`TauCeti.Neuromanifold.reluActivation` layer. -/
theorem reluMLPSpec_activation_eq_reluActivation {L : ℕ} (widths : Fin (L + 1) → ℕ)
    (j : Fin (L - 1)) (t : ℝ) :
    (reluMLPSpec widths).activation j t =
      TauCeti.Neuromanifold.reluActivation () (fun _ : Unit ↦ t) () :=
  Real.relu_eq_reluActivation t

private lemma continuous_layerActivation_of_continuous {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hact : ∀ j, Continuous (A.activation j))
    (i : Fin L) : Continuous (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]; exact hact ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id

/-- If every scalar hidden activation of `A : MLPSpec ℝ L` is continuous, then every layer prefix
`x ↦ A.evalPrefix θ x i` is continuous. -/
theorem continuous_evalPrefix_of_continuous_activation {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hact : ∀ j, Continuous (A.activation j))
    (θ : A.Parameters) (i : Fin (L + 1)) :
    Continuous (fun x ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero => simpa only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero] using continuous_id'
  | succ i ih =>
    have hlayer := continuous_layerActivation_of_continuous A hact i
    rw [show (fun x ↦ A.evalPrefix θ x i.succ) =
        fun x j ↦ A.layerActivation i (((θ i).1 *ᵥ A.evalPrefix θ x i.castSucc) j + (θ i).2 j) from
      funext fun x ↦ A.evalPrefix_succ θ x i]
    refine continuous_pi fun j ↦ hlayer.comp ?_
    simp only [mulVec, dotProduct]
    fun_prop

/-- If every scalar hidden activation of `A : MLPSpec ℝ L` is continuous, then its realization map
`A.realize θ` is continuous. -/
theorem continuous_realize_of_continuous_activation {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hact : ∀ j, Continuous (A.activation j))
    (θ : A.Parameters) : Continuous (A.realize θ) := by
  rw [show A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) from funext (A.realize_def θ)]
  exact continuous_evalPrefix_of_continuous_activation A hact θ (Fin.last L)

/-- Every ReLU multilayer perceptron `(reluMLPSpec widths).realize θ` defines a continuous map
`(Fin (widths 0) → ℝ) → (Fin (widths (Fin.last L)) → ℝ)`. -/
@[fun_prop]
theorem continuous_reluMLPSpec_realize {L : ℕ} (widths : Fin (L + 1) → ℕ)
    (θ : (reluMLPSpec widths).Parameters) : Continuous ((reluMLPSpec widths).realize θ) :=
  continuous_realize_of_continuous_activation (reluMLPSpec widths)
    (fun _ ↦ Real.continuous_relu) θ

/-- Two-layer ReLU MLP specification with input width `dIn`, single hidden layer width `dHidden`,
and affine output width `dOut`, realizing `x ↦ W₂ (relu (W₁ x + b₁)) + b₂`. -/
def twoLayerReLUSpec (dIn dHidden dOut : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
  reluMLPSpec ![dIn, dHidden, dOut]

theorem twoLayerReLUSpec_def (dIn dHidden dOut : ℕ) :
    twoLayerReLUSpec dIn dHidden dOut = reluMLPSpec ![dIn, dHidden, dOut] := rfl
@[simp, grind =] theorem twoLayerReLUSpec_width_zero (dIn dHidden dOut : ℕ) :
    (twoLayerReLUSpec dIn dHidden dOut).width 0 = dIn := rfl
@[simp, grind =] theorem twoLayerReLUSpec_width_one (dIn dHidden dOut : ℕ) :
    (twoLayerReLUSpec dIn dHidden dOut).width 1 = dHidden := rfl
@[simp, grind =] theorem twoLayerReLUSpec_width_last (dIn dHidden dOut : ℕ) :
    (twoLayerReLUSpec dIn dHidden dOut).width (Fin.last 2) = dOut := rfl

/-- Bundles affine layer parameters `(W₁, b₁)` and `(W₂, b₂)` into
`(twoLayerReLUSpec dIn dHidden dOut).Parameters`. -/
def mkTwoLayerParams {dIn dHidden dOut : ℕ}
    (W₁ : Matrix (Fin dHidden) (Fin dIn) ℝ) (b₁ : Fin dHidden → ℝ)
    (W₂ : Matrix (Fin dOut) (Fin dHidden) ℝ) (b₂ : Fin dOut → ℝ) :
    (twoLayerReLUSpec dIn dHidden dOut).Parameters :=
  Fin.cons (W₁, b₁) (Fin.cons (W₂, b₂) (fun i ↦ i.elim0))

/-- Explicit two-layer evaluation formula `W₂ (relu (W₁ x + b₁)) + b₂` for `twoLayerReLUSpec`. -/
theorem twoLayerReLUSpec_realize_apply {dIn dHidden dOut : ℕ}
    (θ : (twoLayerReLUSpec dIn dHidden dOut).Parameters) (x : Fin dIn → ℝ) (r : Fin dOut) :
    (twoLayerReLUSpec dIn dHidden dOut).realize θ x r =
      ((θ 1).1 *ᵥ (fun j : Fin dHidden ↦ Real.relu (((θ 0).1 *ᵥ x) j + (θ 0).2 j)) +
        (θ 1).2) r := by
  have h2 := congrFun ((twoLayerReLUSpec dIn dHidden dOut).evalPrefix_succ θ x 1) r
  have h1 : (twoLayerReLUSpec dIn dHidden dOut).evalPrefix θ x 1 =
      fun j : Fin dHidden ↦ Real.relu (((θ 0).1 *ᵥ x) j + (θ 0).2 j) := by
    ext j
    have h0 := congrFun ((twoLayerReLUSpec dIn dHidden dOut).evalPrefix_succ θ x 0) j
    have hact : (twoLayerReLUSpec dIn dHidden dOut).layerActivation 0 = Real.relu :=
      (twoLayerReLUSpec dIn dHidden dOut).layerActivation_castSucc 0
    have hz : (twoLayerReLUSpec dIn dHidden dOut).evalPrefix θ x 0 = x :=
      (twoLayerReLUSpec dIn dHidden dOut).evalPrefix_zero θ x
    simpa [hact, hz] using h0
  have hlast : (twoLayerReLUSpec dIn dHidden dOut).layerActivation 1 = id :=
    (twoLayerReLUSpec dIn dHidden dOut).layerActivation_last
  rw [(twoLayerReLUSpec dIn dHidden dOut).realize_def θ x]
  change (twoLayerReLUSpec dIn dHidden dOut).evalPrefix θ x (1 : Fin 2).succ r = _
  rw [h2, hlast]
  change ((θ 1).1 *ᵥ (twoLayerReLUSpec dIn dHidden dOut).evalPrefix θ x 1) r + (θ 1).2 r = _
  rw [h1]; rfl

@[simp, grind =] theorem twoLayerReLUSpec_realize_mkTwoLayerParams {dIn dHidden dOut : ℕ}
    (W₁ : Matrix (Fin dHidden) (Fin dIn) ℝ) (b₁ : Fin dHidden → ℝ)
    (W₂ : Matrix (Fin dOut) (Fin dHidden) ℝ) (b₂ : Fin dOut → ℝ)
    (x : Fin dIn → ℝ) (r : Fin dOut) :
    (twoLayerReLUSpec dIn dHidden dOut).realize (mkTwoLayerParams W₁ b₁ W₂ b₂) x r =
      (W₂ *ᵥ (fun j : Fin dHidden ↦ Real.relu ((W₁ *ᵥ x) j + b₁ j)) + b₂) r := by
  rw [twoLayerReLUSpec_realize_apply]; rfl

@[simp, grind =] theorem twoLayerReLUSpec_realize_zero_apply {dIn dHidden dOut : ℕ}
    (x : Fin dIn → ℝ) (r : Fin dOut) :
    (twoLayerReLUSpec dIn dHidden dOut).realize 0 x r = 0 := by
  rw [twoLayerReLUSpec_realize_apply]
  change ((0 : Matrix (Fin dOut) (Fin dHidden) ℝ) *ᵥ
    (fun j : Fin dHidden ↦ Real.relu (((0 : Matrix (Fin dHidden) (Fin dIn) ℝ) *ᵥ x) j + 0)) +
      (0 : Fin dOut → ℝ)) r = 0
  simp

theorem twoLayerReLUSpec_realize_zero {dIn dHidden dOut : ℕ}
    (x : Fin ((twoLayerReLUSpec dIn dHidden dOut).width 0) → ℝ) :
    (twoLayerReLUSpec dIn dHidden dOut).realize 0 x = 0 := by
  ext (r : Fin dOut)
  exact twoLayerReLUSpec_realize_zero_apply x r

@[fun_prop] theorem continuous_twoLayerReLUSpec_realize {dIn dHidden dOut : ℕ}
    (θ : (twoLayerReLUSpec dIn dHidden dOut).Parameters) :
    Continuous ((twoLayerReLUSpec dIn dHidden dOut).realize θ) :=
  continuous_reluMLPSpec_realize ![dIn, dHidden, dOut] θ

/-- Residual multilayer perceptron realization `x ↦ x + A.realize θ x` when input and output layer
widths coincide (`hWidth : A.width 0 = A.width (Fin.last L)`). -/
def residualMLPRealize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hWidth : A.width 0 = A.width (Fin.last L)) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) : Fin (A.width 0) → ℝ :=
  x + A.realize θ x ∘ Fin.cast hWidth

theorem residualMLPRealize_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hWidth : A.width 0 = A.width (Fin.last L)) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) :
    residualMLPRealize A hWidth θ x = x + A.realize θ x ∘ Fin.cast hWidth := rfl

@[simp, grind =] theorem residualMLPRealize_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hWidth : A.width 0 = A.width (Fin.last L)) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) (j : Fin (A.width 0)) :
    residualMLPRealize A hWidth θ x j = x j + A.realize θ x (Fin.cast hWidth j) := rfl

/-- If every hidden activation of `A` is continuous, then `residualMLPRealize A hWidth θ` is
continuous. -/
theorem continuous_residualMLPRealize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hact : ∀ j, Continuous (A.activation j))
    (hWidth : A.width 0 = A.width (Fin.last L)) (θ : A.Parameters) :
    Continuous (residualMLPRealize A hWidth θ) := by
  have hreal := continuous_realize_of_continuous_activation A hact θ
  rw [show residualMLPRealize A hWidth θ = fun x j ↦ x j + A.realize θ x (Fin.cast hWidth j) from
    rfl]
  fun_prop

/-- Residual two-layer ReLU edge processor update
`(e_k, v_{r_k}, v_{s_k}) ↦ e_k + MLP(e_k ‖ v_{r_k} ‖ v_{s_k})` on `dLatent`-dimensional latent
features with hidden width `dHidden`. -/
def residualEdgeUpdate {dLatent dHidden : ℕ}
    (θ : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (e vr vs : Fin dLatent → ℝ) : Fin dLatent → ℝ :=
  fun j ↦ e j +
    (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).realize θ
      (Fin.append (Fin.append e vr) vs) j

theorem residualEdgeUpdate_def {dLatent dHidden : ℕ}
    (θ : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (e vr vs : Fin dLatent → ℝ) :
    residualEdgeUpdate θ e vr vs = fun j ↦ e j +
      (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).realize θ
        (Fin.append (Fin.append e vr) vs) j := rfl

@[simp, grind =] theorem residualEdgeUpdate_apply {dLatent dHidden : ℕ}
    (θ : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (e vr vs : Fin dLatent → ℝ) (j : Fin dLatent) :
    residualEdgeUpdate θ e vr vs j = e j +
      (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).realize θ
        (Fin.append (Fin.append e vr) vs) j := rfl

@[simp, grind =] theorem residualEdgeUpdate_zero_params {dLatent dHidden : ℕ}
    (e vr vs : Fin dLatent → ℝ) :
    residualEdgeUpdate (dLatent := dLatent) (dHidden := dHidden) 0 e vr vs = e := by
  ext j; simp

/-- Residual two-layer ReLU node processor update `(ē'_i, v_i) ↦ v_i + MLP(ē'_i ‖ v_i)` on
`dLatent`-dimensional latent features with hidden width `dHidden`. -/
def residualNodeUpdate {dLatent dHidden : ℕ}
    (θ : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters)
    (eBar v : Fin dLatent → ℝ) : Fin dLatent → ℝ :=
  fun j ↦ v j +
    (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).realize θ (Fin.append eBar v) j

theorem residualNodeUpdate_def {dLatent dHidden : ℕ}
    (θ : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters)
    (eBar v : Fin dLatent → ℝ) :
    residualNodeUpdate θ eBar v = fun j ↦ v j +
      (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).realize θ (Fin.append eBar v) j := rfl

@[simp, grind =] theorem residualNodeUpdate_apply {dLatent dHidden : ℕ}
    (θ : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters)
    (eBar v : Fin dLatent → ℝ) (j : Fin dLatent) :
    residualNodeUpdate θ eBar v j = v j +
      (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).realize θ (Fin.append eBar v) j := rfl

@[simp, grind =] theorem residualNodeUpdate_zero_params {dLatent dHidden : ℕ}
    (eBar v : Fin dLatent → ℝ) :
    residualNodeUpdate (dLatent := dLatent) (dHidden := dHidden) 0 eBar v = v := by
  ext j; simp

/-- A single residual Graph Network processor block combining `residualEdgeUpdate` and
`residualNodeUpdate` on `dLatent`-dimensional latent node and edge embeddings. -/
def processorGraphNetBlock {dLatent dHidden : ℕ}
    (θEdge : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (θNode : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters) :
    GraphNetBlock (Fin dLatent → ℝ) (Fin dLatent → ℝ) (Fin dLatent → ℝ) (Fin dLatent → ℝ) where
  edgeUpdate := residualEdgeUpdate θEdge
  nodeUpdate := residualNodeUpdate θNode

theorem processorGraphNetBlock_def {dLatent dHidden : ℕ}
    (θEdge : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (θNode : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters) :
    processorGraphNetBlock θEdge θNode = ⟨residualEdgeUpdate θEdge, residualNodeUpdate θNode⟩ :=
  rfl

@[simp, grind =] theorem processorGraphNetBlock_edgeUpdate {dLatent dHidden : ℕ}
    (θEdge : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (θNode : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters) :
    (processorGraphNetBlock θEdge θNode).edgeUpdate = residualEdgeUpdate θEdge := rfl

@[simp, grind =] theorem processorGraphNetBlock_nodeUpdate {dLatent dHidden : ℕ}
    (θEdge : (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (θNode : (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters) :
    (processorGraphNetBlock θEdge θNode).nodeUpdate = residualNodeUpdate θNode := rfl

@[simp, grind =] theorem processorGraphNetBlock_zero_step {Nv Ne dLatent dHidden : ℕ}
    (G : AttributedMeshGraph Nv Ne (Fin dLatent → ℝ) (Fin dLatent → ℝ)) :
    (processorGraphNetBlock (dLatent := dLatent) (dHidden := dHidden) 0 0).step G = G := by
  ext i
  · simp [updatedNodeAttr_def]
  · simp [updatedEdgeAttr_def]
  · rfl
  · rfl

/-- Coordinatewise feature standardization `(z_j - mean_j) / scale_j` applied prior to the encoder
layer. -/
noncomputable def standardizeVec {m : ℕ} (mean scale z : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ (z j - mean j) / scale j

theorem standardizeVec_def {m : ℕ} (mean scale z : Fin m → ℝ) :
    standardizeVec mean scale z = fun j ↦ (z j - mean j) / scale j := rfl
@[simp, grind =] theorem standardizeVec_apply {m : ℕ} (mean scale z : Fin m → ℝ) (j : Fin m) :
    standardizeVec mean scale z j = (z j - mean j) / scale j := rfl
@[simp, grind =] theorem standardizeVec_self {m : ℕ} (mean scale : Fin m → ℝ) :
    standardizeVec mean scale mean = 0 := by ext j; simp
@[simp, grind =] theorem standardizeVec_zero_one {m : ℕ} (z : Fin m → ℝ) :
    standardizeVec 0 1 z = z := by ext j; simp

@[fun_prop] theorem continuous_standardizeVec {m : ℕ} (mean scale : Fin m → ℝ) :
    Continuous (standardizeVec mean scale) := by
  rw [show standardizeVec mean scale = fun z j ↦ (z j - mean j) / scale j from rfl]; fun_prop

/-- Affine recovery identity for `standardizeVec` under nonvanishing coordinate scales
(`∀ j, scale j ≠ 0`). -/
@[simp] theorem standardizeVec_scale_add_mean {m : ℕ} (mean scale y : Fin m → ℝ)
    (hscale : ∀ j, scale j ≠ 0) :
    standardizeVec mean scale (fun j ↦ scale j * y j + mean j) = y := by
  ext j; simp [hscale j]

/-- Inverse feature standardization `y_j ↦ scale_j * y_j + mean_j`. -/
def unstandardizeVec {m : ℕ} (mean scale y : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ scale j * y j + mean j

theorem unstandardizeVec_def {m : ℕ} (mean scale y : Fin m → ℝ) :
    unstandardizeVec mean scale y = fun j ↦ scale j * y j + mean j := rfl
@[simp, grind =] theorem unstandardizeVec_apply {m : ℕ} (mean scale y : Fin m → ℝ) (j : Fin m) :
    unstandardizeVec mean scale y j = scale j * y j + mean j := rfl

@[simp, grind =] theorem standardizeVec_unstandardizeVec {m : ℕ} (mean scale y : Fin m → ℝ)
    (hscale : ∀ j, scale j ≠ 0) :
    standardizeVec mean scale (unstandardizeVec mean scale y) = y :=
  standardizeVec_scale_add_mean mean scale y hscale

@[simp, grind =] theorem unstandardizeVec_standardizeVec {m : ℕ} (mean scale z : Fin m → ℝ)
    (hscale : ∀ j, scale j ≠ 0) :
    unstandardizeVec mean scale (standardizeVec mean scale z) = z := by
  ext j; simp [mul_div_cancel₀ _ (hscale j)]

/-- Feature standardization bundled as a bijection `(Fin m → ℝ) ≃ (Fin m → ℝ)` when all coordinate
scales are nonzero. -/
noncomputable def standardizeEquiv {m : ℕ} (mean scale : Fin m → ℝ)
    (hscale : ∀ j, scale j ≠ 0) : (Fin m → ℝ) ≃ (Fin m → ℝ) where
  toFun := standardizeVec mean scale
  invFun := unstandardizeVec mean scale
  left_inv z := unstandardizeVec_standardizeVec mean scale z hscale
  right_inv y := standardizeVec_unstandardizeVec mean scale y hscale

@[simp, grind =] theorem standardizeEquiv_apply {m : ℕ} (mean scale : Fin m → ℝ)
    (hscale : ∀ j, scale j ≠ 0) (z : Fin m → ℝ) :
    standardizeEquiv mean scale hscale z = standardizeVec mean scale z := rfl
@[simp, grind =] theorem standardizeEquiv_symm_apply {m : ℕ} (mean scale : Fin m → ℝ)
    (hscale : ∀ j, scale j ≠ 0) (y : Fin m → ℝ) :
    (standardizeEquiv mean scale hscale).symm y = unstandardizeVec mean scale y := rfl

/-- General Encoder–Processor–Decoder graph architecture mapping node and edge physical input
features into a latent space, running `L` message-passing `GraphNetBlock` processors, and decoding
node latent embeddings to predicted node target fields. -/
@[ext]
structure EncoderProcessorDecoderSpec (VIn EIn VLatent ELatent : Type*) (L : ℕ) (VOut : Type*) where
  /-- Node feature encoder `VIn → VLatent`. -/
  nodeEncoder : VIn → VLatent
  /-- Edge feature encoder `EIn → ELatent`. -/
  edgeEncoder : EIn → ELatent
  /-- Sequence of `L` latent message-passing Graph Network blocks. -/
  processors : Fin L → GraphNetBlock VLatent ELatent VLatent ELatent
  /-- Node feature decoder `VLatent → VOut`. -/
  nodeDecoder : VLatent → VOut

namespace EncoderProcessorDecoderSpec
variable {Nv Ne L : ℕ} {VIn EIn VLatent ELatent VOut : Type*}

section Encode
variable (M : EncoderProcessorDecoderSpec VIn EIn VLatent ELatent L VOut)
  (G : AttributedMeshGraph Nv Ne VIn EIn)

/-- Encodes node and edge input features into the latent graph `(v⁰, e⁰)` while preserving all
directed edge endpoints. -/
def encodeGraph : AttributedMeshGraph Nv Ne VLatent ELatent where
  nodes i := M.nodeEncoder (G.nodes i)
  edges k := ⟨M.edgeEncoder (G.edges k).attr, (G.edges k).receiver, (G.edges k).sender⟩

theorem encodeGraph_def : M.encodeGraph G =
    ⟨fun i ↦ M.nodeEncoder (G.nodes i),
      fun k ↦ ⟨M.edgeEncoder (G.edges k).attr, (G.edges k).receiver, (G.edges k).sender⟩⟩ := rfl
@[simp, grind =] theorem encodeGraph_nodes (i : Fin Nv) :
    (M.encodeGraph G).nodes i = M.nodeEncoder (G.nodes i) := rfl
@[simp, grind =] theorem encodeGraph_edges_attr (k : Fin Ne) :
    ((M.encodeGraph G).edges k).attr = M.edgeEncoder (G.edges k).attr := rfl
@[simp, grind =] theorem encodeGraph_edges_receiver (k : Fin Ne) :
    ((M.encodeGraph G).edges k).receiver = (G.edges k).receiver := rfl
@[simp, grind =] theorem encodeGraph_edges_sender (k : Fin Ne) :
    ((M.encodeGraph G).edges k).sender = (G.edges k).sender := rfl
@[simp, grind =] theorem encodeGraph_reindex (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    M.encodeGraph (G.reindex σv σe) = (M.encodeGraph G).reindex σv σe := by ext <;> simp

end Encode

section Eval
variable [AddCommMonoid ELatent]
  (M : EncoderProcessorDecoderSpec VIn EIn VLatent ELatent L VOut)
  (G : AttributedMeshGraph Nv Ne VIn EIn)

/-- Evaluates the full Encoder–Processor–Decoder pipeline on `G`, returning the predicted node
field `hat_u : Fin Nv → VOut`. -/
def eval : Fin Nv → VOut :=
  fun i ↦ M.nodeDecoder ((iteratedStep M.processors (M.encodeGraph G)).nodes i)

theorem eval_def :
    M.eval G = fun i ↦ M.nodeDecoder ((iteratedStep M.processors (M.encodeGraph G)).nodes i) := rfl
@[simp, grind =] theorem eval_apply (i : Fin Nv) :
    M.eval G i = M.nodeDecoder ((iteratedStep M.processors (M.encodeGraph G)).nodes i) := rfl

/-- **Permutation equivariance of Encoder–Processor–Decoder evaluation**: permuting graph vertices
by `σv` and edges by `σe` permutes the predicted node output field by `σv` and is strictly
invariant under edge relabeling `σe`. -/
@[simp, grind =] theorem eval_reindex (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    M.eval (G.reindex σv σe) = M.eval G ∘ σv.symm := by ext i; simp

end Eval
end EncoderProcessorDecoderSpec

/-- Architectural hyperparameters of a Physics-Informed Graph-Mesh Network (PiGMeN): input node and
edge feature dimensions `dNodeIn` and `dEdgeIn`, latent graph embedding dimension `dLatent`, MLP
hidden layer width `dHidden`, number of residual Graph Network processor blocks `numBlocks`, and
output target dimension `dOut`. -/
@[ext]
structure PiGMeNArch where
  /-- Dimension of input physical node features. -/
  dNodeIn : ℕ
  /-- Dimension of input relative spatial edge features. -/
  dEdgeIn : ℕ
  /-- Dimension of encoded latent node and edge embeddings. -/
  dLatent : ℕ
  /-- Hidden width of each two-layer ReLU MLP component. -/
  dHidden : ℕ
  /-- Number `L` of message-passing residual processor blocks. -/
  numBlocks : ℕ
  /-- Dimension of predicted physical target field per node. -/
  dOut : ℕ

/-- PiGMeN architecture specialized to `d`-dimensional spatial meshes whose relative edge feature
vector `[x_i - x_j ‖ d_{ij}]` has dimension `d + 1`. -/
def pigmenSpatialArch (d dNodeIn dLatent dHidden numBlocks dOut : ℕ) : PiGMeNArch :=
  ⟨dNodeIn, d + 1, dLatent, dHidden, numBlocks, dOut⟩

theorem pigmenSpatialArch_def (d dNodeIn dLatent dHidden numBlocks dOut : ℕ) :
    pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut =
      ⟨dNodeIn, d + 1, dLatent, dHidden, numBlocks, dOut⟩ := rfl

/-- Exact 3D PiGMeN architecture hyperparameters reported in the paper's architecture table:
4-dimensional relative edge inputs `[x_i - x_j ‖ d_{ij}]`, latent and hidden width `64`, `3`
residual two-layer ReLU processor blocks, and non-residual two-layer ReLU encoders and node
decoder. -/
def table1PiGMeNArch (dNodeIn dOut : ℕ) : PiGMeNArch := ⟨dNodeIn, 4, 64, 64, 3, dOut⟩

theorem table1PiGMeNArch_def (dNodeIn dOut : ℕ) :
    table1PiGMeNArch dNodeIn dOut = ⟨dNodeIn, 4, 64, 64, 3, dOut⟩ := rfl
theorem table1PiGMeNArch_eq_pigmenSpatialArch (dNodeIn dOut : ℕ) :
    table1PiGMeNArch dNodeIn dOut = pigmenSpatialArch 3 dNodeIn 64 64 3 dOut := rfl
@[simp, grind =] theorem table1PiGMeNArch_dNodeIn (dNodeIn dOut : ℕ) :
    (table1PiGMeNArch dNodeIn dOut).dNodeIn = dNodeIn := rfl
@[simp, grind =] theorem table1PiGMeNArch_dEdgeIn (dNodeIn dOut : ℕ) :
    (table1PiGMeNArch dNodeIn dOut).dEdgeIn = 4 := rfl
@[simp, grind =] theorem table1PiGMeNArch_dLatent (dNodeIn dOut : ℕ) :
    (table1PiGMeNArch dNodeIn dOut).dLatent = 64 := rfl
@[simp, grind =] theorem table1PiGMeNArch_dHidden (dNodeIn dOut : ℕ) :
    (table1PiGMeNArch dNodeIn dOut).dHidden = 64 := rfl
@[simp, grind =] theorem table1PiGMeNArch_numBlocks (dNodeIn dOut : ℕ) :
    (table1PiGMeNArch dNodeIn dOut).numBlocks = 3 := rfl
@[simp, grind =] theorem table1PiGMeNArch_dOut (dNodeIn dOut : ℕ) :
    (table1PiGMeNArch dNodeIn dOut).dOut = dOut := rfl

namespace PiGMeNArch

/-- Complete trainable MLP weights/biases and pre-encoder standardization statistics for an
architecture `arch : PiGMeNArch`: node/edge standardization statistics, non-residual two-layer
ReLU node and edge encoders, `arch.numBlocks` residual two-layer ReLU edge and node processors, and
a non-residual two-layer ReLU node decoder. -/
@[ext]
structure Parameters (arch : PiGMeNArch) where
  /-- Pre-encoder mean vector for input node features. -/
  nodeMean : Fin arch.dNodeIn → ℝ
  /-- Pre-encoder scale vector for input node features. -/
  nodeScale : Fin arch.dNodeIn → ℝ
  /-- Pre-encoder mean vector for input edge features. -/
  edgeMean : Fin arch.dEdgeIn → ℝ
  /-- Pre-encoder scale vector for input edge features. -/
  edgeScale : Fin arch.dEdgeIn → ℝ
  /-- Affine parameters of the two-layer ReLU node encoder (no residual connection). -/
  nodeEncoder : (twoLayerReLUSpec arch.dNodeIn arch.dHidden arch.dLatent).Parameters
  /-- Affine parameters of the two-layer ReLU edge encoder (no residual connection). -/
  edgeEncoder : (twoLayerReLUSpec arch.dEdgeIn arch.dHidden arch.dLatent).Parameters
  /-- Affine parameters of the `arch.numBlocks` residual two-layer ReLU edge processors. -/
  edgeProcessor : Fin arch.numBlocks →
    (twoLayerReLUSpec (arch.dLatent + arch.dLatent + arch.dLatent) arch.dHidden
      arch.dLatent).Parameters
  /-- Affine parameters of the `arch.numBlocks` residual two-layer ReLU node processors. -/
  nodeProcessor : Fin arch.numBlocks →
    (twoLayerReLUSpec (arch.dLatent + arch.dLatent) arch.dHidden arch.dLatent).Parameters
  /-- Affine parameters of the two-layer ReLU node decoder (no residual connection). -/
  nodeDecoder : (twoLayerReLUSpec arch.dLatent arch.dHidden arch.dOut).Parameters

/-- Assembles a `PiGMeNArch` and parameter bundle `θ` into an `EncoderProcessorDecoderSpec` by
pre-composing the two-layer ReLU encoders with `standardizeVec`, instantiating the `numBlocks`
residual processor blocks, and decoding latent node vectors with the two-layer ReLU decoder. -/
noncomputable def toEncoderProcessorDecoder (arch : PiGMeNArch) (θ : arch.Parameters) :
    EncoderProcessorDecoderSpec (Fin arch.dNodeIn → ℝ) (Fin arch.dEdgeIn → ℝ)
      (Fin arch.dLatent → ℝ) (Fin arch.dLatent → ℝ) arch.numBlocks (Fin arch.dOut → ℝ) where
  nodeEncoder v :=
    (twoLayerReLUSpec arch.dNodeIn arch.dHidden arch.dLatent).realize θ.nodeEncoder
      (standardizeVec θ.nodeMean θ.nodeScale v)
  edgeEncoder e :=
    (twoLayerReLUSpec arch.dEdgeIn arch.dHidden arch.dLatent).realize θ.edgeEncoder
      (standardizeVec θ.edgeMean θ.edgeScale e)
  processors l := processorGraphNetBlock (θ.edgeProcessor l) (θ.nodeProcessor l)
  nodeDecoder v :=
    (twoLayerReLUSpec arch.dLatent arch.dHidden arch.dOut).realize θ.nodeDecoder v

/-- Full PiGMeN forward evaluator mapping an attributed mesh graph `G` to the predicted target
physical field `Fin Nv → Fin arch.dOut → ℝ` on mesh vertices. -/
noncomputable def forward {Nv Ne : ℕ} (arch : PiGMeNArch) (θ : arch.Parameters)
    (G : AttributedMeshGraph Nv Ne (Fin arch.dNodeIn → ℝ) (Fin arch.dEdgeIn → ℝ)) :
    Fin Nv → Fin arch.dOut → ℝ :=
  (arch.toEncoderProcessorDecoder θ).eval G

theorem forward_def {Nv Ne : ℕ} (arch : PiGMeNArch) (θ : arch.Parameters)
    (G : AttributedMeshGraph Nv Ne (Fin arch.dNodeIn → ℝ) (Fin arch.dEdgeIn → ℝ)) :
    arch.forward θ G = (arch.toEncoderProcessorDecoder θ).eval G := rfl

/-- **Node-and-edge permutation equivariance of PiGMeN**: permuting mesh vertices by `σv` and mesh
edges by `σe` permutes the PiGMeN node predictions by `σv` and leaves them invariant under `σe`. -/
@[simp, grind =]
theorem forward_reindex {Nv Ne : ℕ} (arch : PiGMeNArch) (θ : arch.Parameters)
    (G : AttributedMeshGraph Nv Ne (Fin arch.dNodeIn → ℝ) (Fin arch.dEdgeIn → ℝ))
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    arch.forward θ (G.reindex σv σe) = arch.forward θ G ∘ σv.symm :=
  (arch.toEncoderProcessorDecoder θ).eval_reindex G σv σe

end PiGMeNArch
end ReLUAndPiGMeN

/-! ### 3. Relative Spatial Edge Coordinates and Physical Euclidean Invariances -/

section SpatialInvariances

/-- Directed mesh connectivity topology `(r_k, s_k)_{k=1:Ne}` on `Nv` vertices with `Ne` directed
edges. -/
@[ext]
structure MeshConnectivity (Nv Ne : ℕ) where
  /-- Receiver vertex index `r_k` for each directed edge `k : Fin Ne`. -/
  receiver : Fin Ne → Fin Nv
  /-- Sender vertex index `s_k` for each directed edge `k : Fin Ne`. -/
  sender : Fin Ne → Fin Nv

namespace MeshConnectivity

/-- Permutes vertex and edge labels of a `MeshConnectivity` structure along `σv` and `σe`. -/
def reindex {Nv Ne : ℕ} (C : MeshConnectivity Nv Ne)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) : MeshConnectivity Nv Ne where
  receiver k := σv (C.receiver (σe.symm k))
  sender k := σv (C.sender (σe.symm k))

@[simp, grind =] theorem reindex_receiver {Nv Ne : ℕ} (C : MeshConnectivity Nv Ne)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (k : Fin Ne) :
    (C.reindex σv σe).receiver k = σv (C.receiver (σe.symm k)) := rfl
@[simp, grind =] theorem reindex_sender {Nv Ne : ℕ} (C : MeshConnectivity Nv Ne)
    (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) (k : Fin Ne) :
    (C.reindex σv σe).sender k = σv (C.sender (σe.symm k)) := rfl

end MeshConnectivity

/-- Relative spatial displacement vector `x i - x j` between mesh vertices `i` and `j` in
`EuclideanSpace ℝ (Fin d)`. -/
def relDisp {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    EuclideanSpace ℝ (Fin d) := x i - x j

theorem relDisp_def {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relDisp x i j = x i - x j := rfl
@[simp, grind =] theorem relDisp_self {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (i : Fin Nv) : relDisp x i i = 0 := sub_self (x i)
theorem relDisp_skew {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relDisp x j i = -relDisp x i j := (neg_sub (x i) (x j)).symm

/-- Euclidean inter-vertex distance `d_{ij} = ‖x i - x j‖` between mesh vertices `i` and `j`. -/
noncomputable def edgeDist {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) : ℝ :=
  ‖x i - x j‖

theorem edgeDist_def {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    edgeDist x i j = ‖x i - x j‖ := rfl
theorem edgeDist_eq_norm_relDisp {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    edgeDist x i j = ‖relDisp x i j‖ := rfl
theorem edgeDist_nonneg {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    0 ≤ edgeDist x i j := norm_nonneg (x i - x j)
@[simp, grind =] theorem edgeDist_self {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (i : Fin Nv) : edgeDist x i i = 0 := by simp [edgeDist_def]
theorem edgeDist_comm {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    edgeDist x i j = edgeDist x j i := norm_sub_rev (x i) (x j)

/-- Relative spatial edge feature vector `[x_i - x_j ‖ d_{ij}] : Fin (d + 1) → ℝ` concatenating
the `d` Cartesian components of `x i - x j` with the Euclidean distance `‖x i - x j‖` (yielding a
`4`-dimensional edge vector in `3`D). -/
noncomputable def relativeEdgeCoord {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (i j : Fin Nv) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun c : Fin d ↦ (x i - x j) c) ‖x i - x j‖

theorem relativeEdgeCoord_def {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relativeEdgeCoord x i j = Fin.snoc (fun c : Fin d ↦ (x i - x j) c) ‖x i - x j‖ := rfl
@[simp, grind =] theorem relativeEdgeCoord_castSucc {Nv d : ℕ}
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) (c : Fin d) :
    relativeEdgeCoord x i j c.castSucc = relDisp x i j c := by
  simp [relativeEdgeCoord_def, relDisp_def]
@[simp, grind =] theorem relativeEdgeCoord_last {Nv d : ℕ}
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relativeEdgeCoord x i j (Fin.last d) = edgeDist x i j := by
  simp [relativeEdgeCoord_def, edgeDist_def]
@[simp, grind =] theorem relativeEdgeCoord_self {Nv d : ℕ}
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i : Fin Nv) : relativeEdgeCoord x i i = 0 := by
  ext k; refine Fin.lastCases ?_ (fun c ↦ ?_) k <;> simp

@[simp, grind =] theorem relativeEdgeCoord_comp_symm {Nv d : ℕ}
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (σv : Fin Nv ≃ Fin Nv) (i j : Fin Nv) :
    relativeEdgeCoord (x ∘ σv.symm) (σv i) (σv j) = relativeEdgeCoord x i j := by
  simp [relativeEdgeCoord_def]

section MeshGraphs
variable {Nv Ne d : ℕ} {VAttr EAttr : Type*} (C : MeshConnectivity Nv Ne)

/-- Attributed mesh graph whose edge attributes `e(x_{r_k} - x_{s_k})` are computed from relative
vertex displacements via an arbitrary feature map `edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr`. -/
def relDispMeshGraph (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) :
    AttributedMeshGraph Nv Ne VAttr EAttr where
  nodes := φ
  edges k := ⟨edgeFeat (relDisp x (C.receiver k) (C.sender k)), C.receiver k, C.sender k⟩

theorem relDispMeshGraph_def (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) :
    relDispMeshGraph C edgeFeat x φ =
      ⟨φ, fun k ↦ ⟨edgeFeat (relDisp x (C.receiver k) (C.sender k)), C.receiver k, C.sender k⟩⟩ :=
  rfl
@[simp, grind =] theorem relDispMeshGraph_nodes (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) :
    (relDispMeshGraph C edgeFeat x φ).nodes = φ := rfl
@[simp, grind =] theorem relDispMeshGraph_edges_attr (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) (k : Fin Ne) :
    ((relDispMeshGraph C edgeFeat x φ).edges k).attr =
      edgeFeat (relDisp x (C.receiver k) (C.sender k)) := rfl
@[simp, grind =] theorem relDispMeshGraph_edges_receiver
    (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) (k : Fin Ne) :
    ((relDispMeshGraph C edgeFeat x φ).edges k).receiver = C.receiver k := rfl
@[simp, grind =] theorem relDispMeshGraph_edges_sender
    (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) (k : Fin Ne) :
    ((relDispMeshGraph C edgeFeat x φ).edges k).sender = C.sender k := rfl

/-- Attributed spatial mesh graph on connectivity `C` with node input field `φ` and relative edge
coordinates `[x_{r_k} - x_{s_k} ‖ d_{r_k, s_k}] : Fin (d + 1) → ℝ`. -/
noncomputable def spatialMeshGraph (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) :
    AttributedMeshGraph Nv Ne VAttr (Fin (d + 1) → ℝ) where
  nodes := φ
  edges k := ⟨relativeEdgeCoord x (C.receiver k) (C.sender k), C.receiver k, C.sender k⟩

theorem spatialMeshGraph_def (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr) :
    spatialMeshGraph C x φ =
      ⟨φ, fun k ↦ ⟨relativeEdgeCoord x (C.receiver k) (C.sender k), C.receiver k, C.sender k⟩⟩ :=
  rfl
theorem spatialMeshGraph_eq_relDispMeshGraph (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → VAttr) :
    spatialMeshGraph C x φ =
      relDispMeshGraph C (fun v ↦ Fin.snoc (fun c : Fin d ↦ v c) ‖v‖) x φ := rfl
@[simp, grind =] theorem spatialMeshGraph_nodes (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → VAttr) : (spatialMeshGraph C x φ).nodes = φ := rfl
@[simp, grind =] theorem spatialMeshGraph_edges_attr (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → VAttr) (k : Fin Ne) :
    ((spatialMeshGraph C x φ).edges k).attr =
      relativeEdgeCoord x (C.receiver k) (C.sender k) := rfl
@[simp, grind =] theorem spatialMeshGraph_edges_receiver (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → VAttr) (k : Fin Ne) :
    ((spatialMeshGraph C x φ).edges k).receiver = C.receiver k := rfl
@[simp, grind =] theorem spatialMeshGraph_edges_sender (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → VAttr) (k : Fin Ne) :
    ((spatialMeshGraph C x φ).edges k).sender = C.sender k := rfl

/-- Compatibility of `spatialMeshGraph` with joint vertex and edge reindexing. -/
@[simp, grind =] theorem spatialMeshGraph_reindex (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → VAttr) (σv : Fin Nv ≃ Fin Nv) (σe : Fin Ne ≃ Fin Ne) :
    (spatialMeshGraph C x φ).reindex σv σe =
      spatialMeshGraph (C.reindex σv σe) (x ∘ σv.symm) (φ ∘ σv.symm) := by ext k <;> simp

end MeshGraphs

/-- **Spatial translation invariance of relative displacements**: shifting all vertex positions by
`δ : EuclideanSpace ℝ (Fin d)` leaves `relDisp` unchanged. -/
@[simp] theorem relDisp_translate {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relDisp (fun k ↦ x k + δ) i j = relDisp x i j :=
  add_sub_add_right_eq_sub (x i) (x j) δ

/-- **Spatial translation invariance of Euclidean edge distances**: shifting all vertex positions by
`δ : EuclideanSpace ℝ (Fin d)` leaves `edgeDist` unchanged. -/
@[simp] theorem edgeDist_translate {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    edgeDist (fun k ↦ x k + δ) i j = edgeDist x i j := by
  rw [edgeDist_eq_norm_relDisp, edgeDist_eq_norm_relDisp, relDisp_translate]

/-- **Spatial translation invariance of `[x_i - x_j ‖ d_{ij}]`**: shifting all vertex positions by
`δ : EuclideanSpace ℝ (Fin d)` leaves `relativeEdgeCoord` unchanged. -/
@[simp] theorem relativeEdgeCoord_translate {Nv d : ℕ} (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relativeEdgeCoord (fun k ↦ x k + δ) i j = relativeEdgeCoord x i j := by
  ext c; refine Fin.lastCases ?_ (fun c' ↦ ?_) c <;> simp

/-- **Orthogonal equivariance of relative displacements under Euclidean rigid motions**: for every
affine isometry equivalence `e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)`,
`relDisp (e ∘ x) i j` equals `e.linearIsometryEquiv (relDisp x i j)`. -/
@[simp, grind =]
theorem relDisp_affineIsometryEquiv {Nv d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relDisp (e ∘ x) i j = e.linearIsometryEquiv (relDisp x i j) :=
  (e.map_vsub (x i) (x j)).symm

/-- **Full Euclidean rigid-motion invariance of edge distances**: for every affine isometry
equivalence `e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)`,
`edgeDist (e ∘ x) i j = edgeDist x i j`. -/
@[simp, grind =]
theorem edgeDist_affineIsometryEquiv {Nv d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    edgeDist (e ∘ x) i j = edgeDist x i j := by
  rw [edgeDist_eq_norm_relDisp, edgeDist_eq_norm_relDisp, relDisp_affineIsometryEquiv,
    LinearIsometryEquiv.norm_map]

/-- Under any Euclidean rigid motion `e`, the displacement components of `relativeEdgeCoord` rotate
equivariantly by `e.linearIsometryEquiv`. -/
@[grind =] theorem relativeEdgeCoord_affineIsometryEquiv_castSucc {Nv d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) (c : Fin d) :
    relativeEdgeCoord (e ∘ x) i j c.castSucc = e.linearIsometryEquiv (relDisp x i j) c := by simp

/-- Under any Euclidean rigid motion `e`, the trailing distance coordinate of `relativeEdgeCoord` is
invariant. -/
@[grind =] theorem relativeEdgeCoord_affineIsometryEquiv_last {Nv d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (i j : Fin Nv) :
    relativeEdgeCoord (e ∘ x) i j (Fin.last d) = edgeDist x i j := by simp

/-- **Spatial translation invariance of relative-displacement mesh graphs**: shifting all vertex
positions by `δ` leaves `relDispMeshGraph C edgeFeat` identically unchanged. -/
@[simp] theorem relDispMeshGraph_translate {Nv Ne d : ℕ} {VAttr EAttr : Type*}
    (C : MeshConnectivity Nv Ne) (edgeFeat : EuclideanSpace ℝ (Fin d) → EAttr)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr)
    (δ : EuclideanSpace ℝ (Fin d)) :
    relDispMeshGraph C edgeFeat (fun i ↦ x i + δ) φ = relDispMeshGraph C edgeFeat x φ := by
  ext k <;> simp

/-- **Spatial translation invariance of `spatialMeshGraph`**: shifting all vertex positions by
`δ : EuclideanSpace ℝ (Fin d)` leaves the attributed spatial mesh graph identically unchanged. -/
@[simp] theorem spatialMeshGraph_translate {Nv Ne d : ℕ} {VAttr : Type*}
    (C : MeshConnectivity Nv Ne) (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → VAttr)
    (δ : EuclideanSpace ℝ (Fin d)) :
    spatialMeshGraph C (fun i ↦ x i + δ) φ = spatialMeshGraph C x φ := by
  rw [spatialMeshGraph_eq_relDispMeshGraph, spatialMeshGraph_eq_relDispMeshGraph,
    relDispMeshGraph_translate]

/-- **Spatial translation invariance of PiGMeN on arbitrary relative-displacement edge features**:
for every `arch : PiGMeNArch`, parameter tuple `θ`, connectivity `C`, relative-displacement feature
map `edgeFeat`, node field `φ`, and shift `δ : EuclideanSpace ℝ (Fin d)`, evaluating `arch.forward`
on `x + δ` yields identically the same node predictions as on `x`. -/
theorem pigmenForward_relDisp_translate_invariant {Nv Ne d : ℕ}
    (arch : PiGMeNArch) (θ : arch.Parameters) (C : MeshConnectivity Nv Ne)
    (edgeFeat : EuclideanSpace ℝ (Fin d) → Fin arch.dEdgeIn → ℝ)
    (x : Fin Nv → EuclideanSpace ℝ (Fin d)) (φ : Fin Nv → Fin arch.dNodeIn → ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) :
    arch.forward θ (relDispMeshGraph C edgeFeat (fun i ↦ x i + δ) φ) =
      arch.forward θ (relDispMeshGraph C edgeFeat x φ) :=
  congrArg (arch.forward θ) (relDispMeshGraph_translate C edgeFeat x φ δ)

/-- **Headline spatial translation invariance of PiGMeN on `[x_i - x_j ‖ d_{ij}]` meshes**: for
every spatial dimension `d`, PiGMeN architecture `pigmenSpatialArch d dNodeIn dLatent dHidden
numBlocks dOut`, parameter tuple `θ`, mesh connectivity `C`, node input field `φ`, and spatial
translation `δ : EuclideanSpace ℝ (Fin d)`, the predicted field on translated vertex coordinates
`fun i ↦ x i + δ` equals the predicted field on `x` identically. -/
theorem pigmenForward_translate_invariant
    {Nv Ne d dNodeIn dLatent dHidden numBlocks dOut : ℕ}
    (θ : (pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut).Parameters)
    (C : MeshConnectivity Nv Ne) (x : Fin Nv → EuclideanSpace ℝ (Fin d))
    (φ : Fin Nv → Fin dNodeIn → ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    (pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut).forward θ
        (spatialMeshGraph C (fun i ↦ x i + δ) φ) =
      (pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut).forward θ
        (spatialMeshGraph C x φ) :=
  congrArg ((pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut).forward θ)
    (spatialMeshGraph_translate C x φ δ)

/-- **Spatial translation invariance of the 3D `table1PiGMeNArch` model**: evaluating the exact 3D
PiGMeN architecture (`dEdgeIn = 4`, `dLatent = 64`, `dHidden = 64`, `numBlocks = 3`) on translated
3D mesh coordinates `fun i ↦ x i + δ` equals its output on `x` identically. -/
theorem table1PiGMeNArch_forward_translate_invariant {Nv Ne dNodeIn dOut : ℕ}
    (θ : (table1PiGMeNArch dNodeIn dOut).Parameters)
    (C : MeshConnectivity Nv Ne) (x : Fin Nv → EuclideanSpace ℝ (Fin 3))
    (φ : Fin Nv → Fin dNodeIn → ℝ) (δ : EuclideanSpace ℝ (Fin 3)) :
    (table1PiGMeNArch dNodeIn dOut).forward θ (spatialMeshGraph C (fun i ↦ x i + δ) φ) =
      (table1PiGMeNArch dNodeIn dOut).forward θ (spatialMeshGraph C x φ) :=
  congrArg ((table1PiGMeNArch dNodeIn dOut).forward θ) (spatialMeshGraph_translate C x φ δ)

private lemma continuous_finAppend {m n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin m → ℝ} {g : X → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ Fin.append (f z) (g z)) := by
  refine continuous_pi fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

private lemma continuous_finSnoc {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin d → ℝ} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (f z) (g z)) := by
  refine continuous_pi fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [Fin.snoc_last]; exact hg
  · simp only [Fin.snoc_castSucc]; fun_prop

private lemma continuous_iteratedProcessor {Nv Ne L dLatent dHidden : ℕ}
    {X : Type*} [TopologicalSpace X]
    (θEdge : Fin L →
      (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).Parameters)
    (θNode : Fin L → (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).Parameters)
    (C : MeshConnectivity Nv Ne)
    {v₀ : X → Fin Nv → Fin dLatent → ℝ} {e₀ : X → Fin Ne → Fin dLatent → ℝ}
    (hv : Continuous v₀) (he : Continuous e₀) :
    let Bs := fun l ↦ processorGraphNetBlock (θEdge l) (θNode l)
    Continuous (fun z ↦ (iteratedStep Bs
      ⟨v₀ z, fun k ↦ ⟨e₀ z k, C.receiver k, C.sender k⟩⟩).nodes) ∧
    Continuous (fun z k ↦ ((iteratedStep Bs
      ⟨v₀ z, fun k ↦ ⟨e₀ z k, C.receiver k, C.sender k⟩⟩).edges k).attr) := by
  induction L generalizing v₀ e₀ with
  | zero => exact ⟨hv, he⟩
  | succ L ih =>
    have hedgMLP := continuous_twoLayerReLUSpec_realize (θEdge 0)
    have hnodMLP := continuous_twoLayerReLUSpec_realize (θNode 0)
    have he₁ : Continuous (fun z k ↦
        (processorGraphNetBlock (θEdge 0) (θNode 0)).updatedEdgeAttr
          ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ k) := by
      refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
      simp only [updatedEdgeAttr_def, processorGraphNetBlock_edgeUpdate, residualEdgeUpdate_apply]
      have happ : Continuous (fun z ↦
          Fin.append (Fin.append (e₀ z k) (v₀ z (C.receiver k))) (v₀ z (C.sender k))) :=
        continuous_finAppend (continuous_finAppend (by fun_prop) (by fun_prop)) (by fun_prop)
      have hmlp : Continuous (fun z ↦
          (twoLayerReLUSpec (dLatent + dLatent + dLatent) dHidden dLatent).realize (θEdge 0)
            (Fin.append (Fin.append (e₀ z k) (v₀ z (C.receiver k))) (v₀ z (C.sender k))) j) :=
        (continuous_apply (A := fun _ ↦ ℝ) j).comp (hedgMLP.comp happ)
      exact (by fun_prop : Continuous fun z ↦ e₀ z k j).add hmlp
    have hv₁ : Continuous (fun z i ↦
        (processorGraphNetBlock (θEdge 0) (θNode 0)).updatedNodeAttr
          ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ i) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [updatedNodeAttr_def, processorGraphNetBlock_nodeUpdate, residualNodeUpdate_apply]
      have hsum : Continuous (fun z ↦
          (processorGraphNetBlock (θEdge 0) (θNode 0)).incomingEdgeSum
            ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ i) := by
        rw [show (fun z ↦ (processorGraphNetBlock (θEdge 0) (θNode 0)).incomingEdgeSum
            ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ i) =
            fun z ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin Ne ↦ C.receiver k = i),
              (processorGraphNetBlock (θEdge 0) (θNode 0)).updatedEdgeAttr
                ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ k from rfl]
        fun_prop
      have happ : Continuous (fun z ↦
          Fin.append ((processorGraphNetBlock (θEdge 0) (θNode 0)).incomingEdgeSum
            ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ i) (v₀ z i)) :=
        continuous_finAppend hsum (by fun_prop)
      have hmlp : Continuous (fun z ↦
          (twoLayerReLUSpec (dLatent + dLatent) dHidden dLatent).realize (θNode 0)
            (Fin.append ((processorGraphNetBlock (θEdge 0) (θNode 0)).incomingEdgeSum
              ⟨v₀ z, fun k' ↦ ⟨e₀ z k', C.receiver k', C.sender k'⟩⟩ i) (v₀ z i)) j) :=
        (continuous_apply (A := fun _ ↦ ℝ) j).comp (hnodMLP.comp happ)
      exact (by fun_prop : Continuous fun z ↦ v₀ z i j).add hmlp
    dsimp only [iteratedStep_succ, GraphNetBlock.step_def]
    exact ih (fun l ↦ θEdge l.succ) (fun l ↦ θNode l.succ) hv₁ he₁

/-- **Joint continuity of spatial PiGMeN forward evaluation**: for every connectivity `C` and
parameter tuple `θ`, the spatial PiGMeN map `(x, φ) ↦ forward θ (spatialMeshGraph C x φ)` is
continuous in the mesh coordinates `x` and physical input field `φ`. -/
theorem continuous_pigmenSpatialArch_forward {Nv Ne d dNodeIn dLatent dHidden numBlocks dOut : ℕ}
    (θ : (pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut).Parameters)
    (C : MeshConnectivity Nv Ne) :
    Continuous (fun p : (Fin Nv → EuclideanSpace ℝ (Fin d)) × (Fin Nv → Fin dNodeIn → ℝ) ↦
      (pigmenSpatialArch d dNodeIn dLatent dHidden numBlocks dOut).forward θ
        (spatialMeshGraph C p.1 p.2)) := by
  have hv₀ : Continuous (fun p : (Fin Nv → EuclideanSpace ℝ (Fin d)) × (Fin Nv → Fin dNodeIn → ℝ) ↦
      fun i ↦ (twoLayerReLUSpec dNodeIn dHidden dLatent).realize θ.nodeEncoder
        (standardizeVec θ.nodeMean θ.nodeScale (p.2 i))) := by fun_prop
  have hrel : ∀ i j : Fin Nv,
      Continuous (fun p : (Fin Nv → EuclideanSpace ℝ (Fin d)) × (Fin Nv → Fin dNodeIn → ℝ) ↦
        relativeEdgeCoord p.1 i j) := fun i j ↦ by
    have hdisp : Continuous
        (fun p : (Fin Nv → EuclideanSpace ℝ (Fin d)) × (Fin Nv → Fin dNodeIn → ℝ) ↦
          p.1 i - p.1 j) := by fun_prop
    refine continuous_finSnoc (continuous_pi fun c ↦ ?_) hdisp.norm
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c).comp hdisp
  have he₀ : Continuous (fun p : (Fin Nv → EuclideanSpace ℝ (Fin d)) × (Fin Nv → Fin dNodeIn → ℝ) ↦
      fun k ↦ (twoLayerReLUSpec (d + 1) dHidden dLatent).realize θ.edgeEncoder
        (standardizeVec θ.edgeMean θ.edgeScale
          (relativeEdgeCoord p.1 (C.receiver k) (C.sender k)))) :=
    continuous_pi fun k ↦ (continuous_twoLayerReLUSpec_realize θ.edgeEncoder).comp
      ((continuous_standardizeVec θ.edgeMean θ.edgeScale).comp (hrel (C.receiver k) (C.sender k)))
  have hproc := (continuous_iteratedProcessor θ.edgeProcessor θ.nodeProcessor C hv₀ he₀).1
  have hdec := continuous_twoLayerReLUSpec_realize θ.nodeDecoder
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : (Fin Nv → EuclideanSpace ℝ (Fin d)) × (Fin Nv → Fin dNodeIn → ℝ) ↦
    (twoLayerReLUSpec dLatent dHidden dOut).realize θ.nodeDecoder
      ((iteratedStep (fun l ↦ processorGraphNetBlock (θ.edgeProcessor l) (θ.nodeProcessor l))
        ⟨fun i' ↦ (twoLayerReLUSpec dNodeIn dHidden dLatent).realize θ.nodeEncoder
          (standardizeVec θ.nodeMean θ.nodeScale (p.2 i')),
         fun k ↦ ⟨(twoLayerReLUSpec (d + 1) dHidden dLatent).realize θ.edgeEncoder
          (standardizeVec θ.edgeMean θ.edgeScale
            (relativeEdgeCoord p.1 (C.receiver k) (C.sender k))),
          C.receiver k, C.sender k⟩⟩).nodes i))
  exact hdec.comp ((continuous_apply i).comp hproc)

/-! ### 4. Failure of Spatial Translation Invariance for Coordinate-Input Dense Networks -/

/-- **Characterization of translation-invariant coordinate dense layers**: a dense affine layer
`TauCeti.Neuromanifold.dense (W, b) : (Fin d → ℝ) → (Fin m → ℝ)` is invariant under spatial
translations `x ↦ x + δ` if and only if its weight matrix vanishes (`W = 0`). -/
theorem dense_translate_invariant_iff_eq_zero {d m : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    (∀ x δ : Fin d → ℝ,
      TauCeti.Neuromanifold.dense (W, b) (x + δ) = TauCeti.Neuromanifold.dense (W, b) x) ↔
      W = 0 := by
  constructor
  · intro h
    ext o j
    simpa [TauCeti.Neuromanifold.dense_apply] using congrFun (h 0 (Pi.single j 1)) o
  · rintro rfl x δ; simp

/-- Any spatially translation-invariant coordinate-input dense layer collapses to the constant bias
map `x ↦ b`. -/
theorem dense_eq_const_of_translate_invariant {d m : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (h : ∀ x δ : Fin d → ℝ,
      TauCeti.Neuromanifold.dense (W, b) (x + δ) = TauCeti.Neuromanifold.dense (W, b) x)
    (x : Fin d → ℝ) : TauCeti.Neuromanifold.dense (W, b) x = b := by
  rw [(dense_translate_invariant_iff_eq_zero W b).mp h]; simp

/-- A direct single-point coordinate model `g : (Fin d → ℝ) → β` is invariant under all spatial
translations `x ↦ x + δ` if and only if `g` is globally constant. -/
theorem coordMap_translate_invariant_iff_const {d : ℕ} {β : Type*} (g : (Fin d → ℝ) → β) :
    (∀ x δ : Fin d → ℝ, g (x + δ) = g x) ↔ ∀ x y : Fin d → ℝ, g x = g y :=
  ⟨fun h x y ↦ by simpa [add_sub_cancel] using (h x (y - x)).symm, fun h x δ ↦ h (x + δ) x⟩

private def singleEntryMatrix (m n : ℕ) (r₀ : Fin m) (c₀ : Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then 1 else 0

private lemma singleEntryMatrix_mulVec {m n : ℕ} (r₀ : Fin m) (c₀ : Fin n) (v : Fin n → ℝ)
    (r : Fin m) :
    (singleEntryMatrix m n r₀ c₀ *ᵥ v) r = if r = r₀ then v c₀ else 0 := by
  rw [singleEntryMatrix, mulVec, dotProduct]
  by_cases hr : r = r₀
  · subst hr; simp
  · simp [hr]

private lemma twoLayerReLUSpec_singleEntry_nonneg {dIn dHidden dOut : ℕ}
    (h₀ : Fin dHidden) (cIn : Fin dIn) (cOut : Fin dOut) (v : Fin dIn → ℝ) (hv : 0 ≤ v cIn)
    (r : Fin dOut) :
    (twoLayerReLUSpec dIn dHidden dOut).realize
      (mkTwoLayerParams (singleEntryMatrix dHidden dIn h₀ cIn) 0
        (singleEntryMatrix dOut dHidden cOut h₀) 0) v r =
      if r = cOut then v cIn else 0 := by
  rw [twoLayerReLUSpec_realize_mkTwoLayerParams]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, singleEntryMatrix_mulVec]
  by_cases hr : r = cOut
  · subst hr; simp [Real.relu_of_nonneg hv]
  · simp [hr]

/-- **Explicit non-translation-invariant coordinate ReLU MLP witness**: for every positive spatial
dimension `0 < d`, there exist parameters `θ` of `twoLayerReLUSpec d 1 1` and vectors
`x, δ : Fin d → ℝ` such that translating the input coordinate `x ↦ x + δ` strictly changes the
network output. -/
theorem exists_twoLayerReLU_not_translate_invariant {d : ℕ} (hd : 0 < d) :
    ∃ (θ : (twoLayerReLUSpec d 1 1).Parameters) (x δ : Fin d → ℝ),
      (twoLayerReLUSpec d 1 1).realize θ (x + δ) ≠ (twoLayerReLUSpec d 1 1).realize θ x := by
  let j₀ : Fin d := ⟨0, hd⟩
  let r₀ : Fin 1 := 0
  let θ := mkTwoLayerParams (singleEntryMatrix 1 d r₀ j₀) 0 (singleEntryMatrix 1 1 r₀ r₀) 0
  refine ⟨θ, 0, fun _ ↦ 1, fun hEq ↦ ?_⟩
  rw [zero_add] at hEq
  have h0 : (twoLayerReLUSpec d 1 1).realize θ (fun _ ↦ 1) r₀ =
      (twoLayerReLUSpec d 1 1).realize θ 0 r₀ := congrFun hEq r₀
  have h1 : (twoLayerReLUSpec d 1 1).realize θ (fun _ : Fin d ↦ 1) r₀ = 1 := by
    simpa [θ] using twoLayerReLUSpec_singleEntry_nonneg r₀ j₀ r₀ (fun _ ↦ 1) zero_le_one r₀
  have h2 : (twoLayerReLUSpec d 1 1).realize θ (0 : Fin d → ℝ) r₀ = 0 := by
    simpa [θ] using twoLayerReLUSpec_singleEntry_nonneg r₀ j₀ r₀ (0 : Fin d → ℝ) le_rfl r₀
  exact one_ne_zero (h1.symm.trans (h0.trans h2))

/-- **Explicit stacked two-node coordinate ReLU MLP non-invariance witness**: for every positive
spatial dimension `0 < d`, there exists a two-layer ReLU MLP taking stacked raw vertex coordinates
`(x₁, x₂) ↦ Fin.append x₁ x₂ : Fin (d + d) → ℝ` whose output strictly changes under a uniform
rigid spatial translation `(x₁, x₂) ↦ (x₁ + δ, x₂ + δ)`. -/
theorem exists_stackedTwoNode_twoLayerReLU_not_translate_invariant {d : ℕ} (hd : 0 < d) :
    ∃ (θ : (twoLayerReLUSpec (d + d) 1 1).Parameters) (x₁ x₂ δ : Fin d → ℝ),
      (twoLayerReLUSpec (d + d) 1 1).realize θ (Fin.append (x₁ + δ) (x₂ + δ)) ≠
        (twoLayerReLUSpec (d + d) 1 1).realize θ (Fin.append x₁ x₂) := by
  let j₀ : Fin (d + d) := Fin.castAdd d ⟨0, hd⟩
  let r₀ : Fin 1 := 0
  let θ := mkTwoLayerParams (singleEntryMatrix 1 (d + d) r₀ j₀) 0
    (singleEntryMatrix 1 1 r₀ r₀) 0
  refine ⟨θ, 0, 0, fun _ ↦ 1, fun hEq ↦ ?_⟩
  rw [zero_add] at hEq
  have h0 : (twoLayerReLUSpec (d + d) 1 1).realize θ (Fin.append (fun _ ↦ 1) (fun _ ↦ 1)) r₀ =
      (twoLayerReLUSpec (d + d) 1 1).realize θ (Fin.append 0 0) r₀ := congrFun hEq r₀
  have h1 : (twoLayerReLUSpec (d + d) 1 1).realize θ
      (Fin.append (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))) r₀ = 1 := by
    simpa only [θ, j₀, ↓reduceIte, Fin.append_left] using twoLayerReLUSpec_singleEntry_nonneg
      r₀ j₀ r₀ (Fin.append (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)))
      (by simp only [j₀, Fin.append_left]; exact zero_le_one) r₀
  have h2 : (twoLayerReLUSpec (d + d) 1 1).realize θ
      (Fin.append (0 : Fin d → ℝ) (0 : Fin d → ℝ)) r₀ = 0 := by
    simpa only [θ, j₀, ↓reduceIte, Fin.append_left, Pi.zero_apply] using
      twoLayerReLUSpec_singleEntry_nonneg r₀ j₀ r₀ (Fin.append (0 : Fin d → ℝ) (0 : Fin d → ℝ))
      (by simp only [j₀, Fin.append_left, Pi.zero_apply]; exact le_rfl) r₀
  exact one_ne_zero (h1.symm.trans (h0.trans h2))

/-! ### 5. Non-Constant 3D `table1PiGMeNArch` Separation and Rigid-Motion Invariance Witness -/

/-- **Intended-domain 3D `table1PiGMeNArch` non-vacuity and separation witness**: for the exact 3D
PiGMeN architecture `table1PiGMeNArch 1 1` (`dEdgeIn = 4`, `dLatent = 64`, `dHidden = 64`,
`numBlocks = 3`), there exist explicit parameters `θ`, a 3-vertex directed triangle mesh `C` in
`EuclideanSpace ℝ (Fin 3)`, non-collinear 3D vertex configurations `x₁, x₂`, and a node input field
`φ` such that:
1. `forward θ` strictly distinguishes `x₁` and `x₂`, proving genuine dependence on the 4D relative
   spatial edge coordinates through the 3-block residual processor pipeline;
2. `forward θ` is identically invariant under every 3D translation `δ` and every 3D Euclidean rigid
   motion `e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_table1PiGMeNArch_nonconst_translate_invariant :
    ∃ (θ : (table1PiGMeNArch 1 1).Parameters) (C : MeshConnectivity 3 3)
      (x₁ x₂ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (φ : Fin 3 → Fin 1 → ℝ),
      (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x₁ φ) ≠
        (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x₂ φ) ∧
      (∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (δ : EuclideanSpace ℝ (Fin 3)),
        (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C (fun i ↦ x i + δ) φ) =
          (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x φ)) ∧
      (∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 3))
          (e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)),
        (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C (e ∘ x) φ) =
          (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x φ)) := by
  let c₀ : Fin 64 := 0
  let r₀ : Fin 1 := 0
  let θEdgeEnc := mkTwoLayerParams (singleEntryMatrix 64 4 c₀ (Fin.last 3)) 0
    (singleEntryMatrix 64 64 c₀ c₀) 0
  let θNodeProc₀ := mkTwoLayerParams (singleEntryMatrix 64 (64 + 64) c₀ (Fin.castAdd 64 c₀)) 0
    (singleEntryMatrix 64 64 c₀ c₀) 0
  let θDec := mkTwoLayerParams (singleEntryMatrix 64 64 c₀ c₀) 0
    (singleEntryMatrix 1 64 r₀ c₀) 0
  let θ : (table1PiGMeNArch 1 1).Parameters :=
    { nodeMean := 0, nodeScale := 1, edgeMean := 0, edgeScale := 1
      nodeEncoder := 0, edgeEncoder := θEdgeEnc, edgeProcessor := fun _ ↦ 0
      nodeProcessor := ![θNodeProc₀, 0, 0], nodeDecoder := θDec }
  let C : MeshConnectivity 3 3 := ⟨![0, 1, 2], ![1, 2, 0]⟩
  let φ : Fin 3 → Fin 1 → ℝ := 0
  have heval : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x φ) i r₀ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ C.receiver k = i),
          edgeDist x (C.receiver k) (C.sender k) := by
    intro x i
    let G₀ : AttributedMeshGraph 3 3 (Fin 64 → ℝ) (Fin 64 → ℝ) :=
      ((table1PiGMeNArch 1 1).toEncoderProcessorDecoder θ).encodeGraph (spatialMeshGraph C x φ)
    have hG₀_nodes : ∀ j : Fin 3, G₀.nodes j = 0 := fun j ↦ by
      change (twoLayerReLUSpec 1 64 64).realize 0 (standardizeVec 0 1 (φ j)) = 0
      exact twoLayerReLUSpec_realize_zero _
    have hG₀_edges : ∀ k : Fin 3, G₀.edges k =
        ⟨fun r : Fin 64 ↦ if r = c₀ then edgeDist x (C.receiver k) (C.sender k) else 0,
          C.receiver k, C.sender k⟩ := fun k ↦ by
      ext r
      · have hstd : standardizeVec 0 1 (relativeEdgeCoord x (C.receiver k) (C.sender k)) =
            relativeEdgeCoord x (C.receiver k) (C.sender k) := standardizeVec_zero_one _
        have henc : (G₀.edges k).attr r =
            (twoLayerReLUSpec 4 64 64).realize θEdgeEnc
              (relativeEdgeCoord x (C.receiver k) (C.sender k)) r :=
          congrArg (fun z ↦ (twoLayerReLUSpec 4 64 64).realize θEdgeEnc z r) hstd
        have hdist := edgeDist_nonneg x (C.receiver k) (C.sender k)
        have hlast := relativeEdgeCoord_last x (C.receiver k) (C.sender k)
        have hmlp := twoLayerReLUSpec_singleEntry_nonneg c₀ (Fin.last 3) c₀
          (relativeEdgeCoord x (C.receiver k) (C.sender k)) (hlast ▸ hdist) r
        rw [henc]
        change (twoLayerReLUSpec 4 64 64).realize θEdgeEnc
          (relativeEdgeCoord x (C.receiver k) (C.sender k)) r =
          if r = c₀ then edgeDist x (C.receiver k) (C.sender k) else 0
        rw [hmlp, hlast]
      · rfl
      · rfl
    let B₀ := processorGraphNetBlock (dLatent := 64) (dHidden := 64) 0 θNodeProc₀
    have hiter : iteratedStep (fun l : Fin 3 ↦
        processorGraphNetBlock (θ.edgeProcessor l) (θ.nodeProcessor l)) G₀ = B₀.step G₀ := by
      rw [iteratedStep_succ, iteratedStep_succ, iteratedStep_succ, iteratedStep_zero]
      change (processorGraphNetBlock (dLatent := 64) (dHidden := 64) 0 0).step
        ((processorGraphNetBlock (dLatent := 64) (dHidden := 64) 0 0).step (B₀.step G₀)) =
          B₀.step G₀
      rw [processorGraphNetBlock_zero_step, processorGraphNetBlock_zero_step]
    have hsum_val : B₀.incomingEdgeSum G₀ i c₀ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ C.receiver k = i),
          edgeDist x (C.receiver k) (C.sender k) := by
      rw [incomingEdgeSum_def]
      have hrec : ∀ k : Fin 3, (G₀.edges k).receiver = C.receiver k := fun _ ↦ rfl
      simp_rw [hrec]; rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [B₀, updatedEdgeAttr_def, hG₀_edges k]
    have hsum_nonneg : 0 ≤ B₀.incomingEdgeSum G₀ i c₀ :=
      hsum_val ▸ Finset.sum_nonneg fun k _ ↦ edgeDist_nonneg x (C.receiver k) (C.sender k)
    have hB₀_node : (B₀.step G₀).nodes i =
        fun r : Fin 64 ↦ if r = c₀ then B₀.incomingEdgeSum G₀ i c₀ else 0 := by
      ext r
      rw [step_nodes, updatedNodeAttr_def, hG₀_nodes i, processorGraphNetBlock_nodeUpdate,
        residualNodeUpdate_apply, Pi.zero_apply, zero_add]
      have happ : Fin.append (B₀.incomingEdgeSum G₀ i) (0 : Fin 64 → ℝ) (Fin.castAdd 64 c₀) =
          B₀.incomingEdgeSum G₀ i c₀ := Fin.append_left _ _ c₀
      simpa [θNodeProc₀, happ] using twoLayerReLUSpec_singleEntry_nonneg c₀ (Fin.castAdd 64 c₀) c₀
        (Fin.append (B₀.incomingEdgeSum G₀ i) 0) (happ ▸ hsum_nonneg) r
    change (twoLayerReLUSpec 64 64 1).realize θDec
      ((iteratedStep (fun l : Fin 3 ↦
        processorGraphNetBlock (θ.edgeProcessor l) (θ.nodeProcessor l)) G₀).nodes i) r₀ = _
    rw [hiter, hB₀_node]
    simpa [θDec, hsum_val] using twoLayerReLUSpec_singleEntry_nonneg c₀ c₀ r₀
      (fun r : Fin 64 ↦ if r = c₀ then B₀.incomingEdgeSum G₀ i c₀ else 0)
      (by simpa using hsum_nonneg) r₀
  let x₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  let x₂ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 0 2, EuclideanSpace.single 1 2]
  refine ⟨θ, C, x₁, x₂, φ, ?_, ?_, ?_⟩
  · intro hEq
    have h0 : (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x₁ φ) 0 r₀ =
        (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x₂ φ) 0 r₀ :=
      congrFun (congrFun hEq 0) r₀
    rw [heval x₁ 0, heval x₂ 0] at h0
    have hfilt : Finset.univ.filter (fun k : Fin 3 ↦ C.receiver k = 0) = {0} := by
      ext k; fin_cases k <;> simp [C]
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h0
    have hd1 : edgeDist x₁ (C.receiver 0) (C.sender 0) = 1 := by simp [C, x₁, edgeDist_def]
    have hd2 : edgeDist x₂ (C.receiver 0) (C.sender 0) = 2 := by
      have hnorm : ‖(EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp
      simp [C, x₂, edgeDist_def, hnorm]
    linarith
  · exact fun x δ ↦ table1PiGMeNArch_forward_translate_invariant θ C x φ δ
  · intro x e
    ext i (r : Fin 1)
    fin_cases r
    change (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C (e ∘ x) φ) i r₀ =
      (table1PiGMeNArch 1 1).forward θ (spatialMeshGraph C x φ) i r₀
    rw [heval (e ∘ x) i, heval x i]
    exact Finset.sum_congr rfl fun k _ ↦ edgeDist_affineIsometryEquiv e x _ _

end SpatialInvariances
end Papers.arxiv_2410_02819
