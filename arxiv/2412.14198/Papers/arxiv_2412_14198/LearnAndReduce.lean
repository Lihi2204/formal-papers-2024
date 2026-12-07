module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v2),
   https://arxiv.org/abs/2412.14198v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2412_14198.DominationReductions

/-!
# GNN Propagation Models and Exactness of Learn-and-Reduce (`arXiv:2412.14198v2`)

Formalization of Sections 4.2, 4.3, and 4.4 of Großmann, Langedal, and Schulz (`arXiv:2412.14198v2`)
under standard Lean axioms: element-wise ReLU and Sigmoid activations, the Graph Convolutional
Network (GCN, Algorithm 1), GraphSAGE (Algorithm 2), and Learn-and-Reduce (LR, Algorithm 3) GNN
message-passing layers with graph-isomorphism equivariance, single-layer detection of Extended
Single Edge (`red:ese`) by the LR architecture, 3-class training dataset labels, queue screening
configurations (`Always`, `Initial`, `Initial-Tight`), and exact MWIS preservation of GNN-screened
multi-step reduction traces (Algorithm 4) regardless of GNN prediction accuracy.

## Main declarations

- **Activations (`42_gnn_training.tex:11`, `43_learn_and_reduce.tex:8, 28`)**:
  `Papers.arxiv_2412_14198.relu`,
  `Papers.arxiv_2412_14198.relu_pos_iff`,
  `Papers.arxiv_2412_14198.sigmoid`,
  `Papers.arxiv_2412_14198.sigmoid_pos`,
  `Papers.arxiv_2412_14198.sigmoid_lt_one`,
  `Papers.arxiv_2412_14198.sigmoid_strictMono`,
  `Papers.arxiv_2412_14198.one_half_lt_sigmoid_iff`.
- **GNN propagation rules (`alg:gcn`, `alg:graphsage`, `alg:lnr`)**:
  `Papers.arxiv_2412_14198.gcnAggregate`,
  `Papers.arxiv_2412_14198.gcnLayer`,
  `Papers.arxiv_2412_14198.gcnLayer_equivariant`,
  `Papers.arxiv_2412_14198.meanNeighborAggregate`,
  `Papers.arxiv_2412_14198.meanNeighborAggregate_equivariant`,
  `Papers.arxiv_2412_14198.graphSageLayer`,
  `Papers.arxiv_2412_14198.graphSageLayer_equivariant`,
  `Papers.arxiv_2412_14198.lnrEdgeLinear`,
  `Papers.arxiv_2412_14198.learnAndReduceLayer`,
  `Papers.arxiv_2412_14198.learnAndReduceLayer_equivariant`.
- **Single-layer Extended Single Edge expressivity (`42_gnn_training.tex:43`)**:
  `Papers.arxiv_2412_14198.degreeWeightFeatures`,
  `Papers.arxiv_2412_14198.eseDetectorWeights`,
  `Papers.arxiv_2412_14198.lnrEdgeLinear_eseDetectorWeights`,
  `Papers.arxiv_2412_14198.learnAndReduceLayer_eseDetector_pos_iff`.
- **Dataset labeling, screening modes & `LearnAndReduce` exactness (`alg:learnAndReduce`)**:
  `Papers.arxiv_2412_14198.ReductionLabel`,
  `Papers.arxiv_2412_14198.ScreeningMode`,
  `Papers.arxiv_2412_14198.passesGnnScreen`,
  `Papers.arxiv_2412_14198.screenQueue`,
  `Papers.arxiv_2412_14198.screenQueue_empty`,
  `Papers.arxiv_2412_14198.screenQueue_always`,
  `Papers.arxiv_2412_14198.requeueVertices`,
  `Papers.arxiv_2412_14198.WeightedGraph`,
  `Papers.arxiv_2412_14198.ReductionStep`,
  `Papers.arxiv_2412_14198.ReductionStep.simplicialVertex`,
  `Papers.arxiv_2412_14198.ReductionStep.simplicialWeightTransfer`,
  `Papers.arxiv_2412_14198.ReductionStep.extendedSingleEdge`,
  `Papers.arxiv_2412_14198.ScreenedReductionTrace`,
  `Papers.arxiv_2412_14198.ScreenedReductionTrace.maxIndepWeight_eq`,
  `Papers.arxiv_2412_14198.ScreenedReductionTrace.isMaxWeightIndepSet_reconstruct`,
  `Papers.arxiv_2412_14198.pawTwoStep_trace_witness`.

## Source correspondence

- `tex_subfiles/42_gnn_training.tex`:
  - Line 11: ReLU and Sigmoid activation definitions.
  - Algorithm `alg:gcn` (lines 18–25): GCN layer propagation with self-edges (`N[u]`).
  - Algorithm `alg:graphsage` (lines 31–39): GraphSAGE layer propagation with `CONCAT`.
  - Algorithm `alg:lnr` (lines 45–52) and line 43: Learn-and-Reduce propagation rule and 1-layer
    detection of Extended Single Edge from `(ω(u), ω(N(u)))` vertex features.
  - Lines 60–66: 3-class vertex truth labeling (`0`, `1`, `2`).
- `tex_subfiles/43_learn_and_reduce.tex`:
  - Lines 8, 25–31, 104–114: `P[v] > 0.5` Sigmoid threshold and `Always`, `Initial`, and
    `Initial-Tight` queue-screening configurations.
  - Algorithm `alg:learnAndReduce` (lines 15–48): multi-step screened reduction procedure.
-/

public section

namespace Papers.arxiv_2412_14198

open SimpleGraph
open scoped Matrix

/-! ### 1. Activation Functions (`ReLU` and `Sigmoid`) -/

section Activations

/-- Rectified Linear Unit $\mathrm{ReLU}(x) = \max(0, x)$ used in internal GNN layers
(`42_gnn_training.tex`, line 11). -/
def relu (x : ℝ) : ℝ :=
  max 0 x

lemma relu_def (x : ℝ) : relu x = max 0 x := by
  rfl

lemma relu_zero : relu 0 = 0 := by
  simp [relu_def]

/-- `relu x` is nonnegative for every real input `x`. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_left 0 x

@[simp]
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_right hx

@[simp]
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

/-- `relu x` is strictly positive if and only if `0 < x`. -/
@[simp]
theorem relu_pos_iff (x : ℝ) : 0 < relu x ↔ 0 < x := by
  rw [relu_def, lt_max_iff]
  simp

/-- `relu x` vanishes if and only if `x ≤ 0`. -/
@[simp]
theorem relu_eq_zero_iff (x : ℝ) : relu x = 0 ↔ x ≤ 0 :=
  max_eq_left_iff

/-- `relu` is monotone on `ℝ`. -/
theorem relu_mono : Monotone relu :=
  fun _ _ h ↦ max_le_max_left 0 h

/-- Logistic Sigmoid $\mathrm{Sigmoid}(x) = 1 / (1 + e^{-x})$ used at the GNN output layer
(`42_gnn_training.tex`, line 11; `43_learn_and_reduce.tex`, line 8). -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

lemma sigmoid_def (x : ℝ) : sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rfl

@[simp]
lemma sigmoid_zero : sigmoid 0 = 1 / 2 := by
  rw [sigmoid_def]
  norm_num

/-- `sigmoid x` is strictly positive for all `x : ℝ`. -/
theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  rw [sigmoid_def]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  positivity

/-- `sigmoid x` is strictly less than `1` for all `x : ℝ`. -/
theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  rw [sigmoid_def, div_lt_one (by linarith [Real.exp_pos (-x)])]
  linarith [Real.exp_pos (-x)]

/-- `sigmoid` is strictly increasing on `ℝ`. -/
theorem sigmoid_strictMono : StrictMono sigmoid := by
  intro x y hxy
  rw [sigmoid_def, sigmoid_def]
  have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  exact one_div_lt_one_div_of_lt (by linarith [Real.exp_pos (-y)]) (by linarith)

/-- Decision-threshold characterization (`43_learn_and_reduce.tex`, lines 8, 28):
`sigmoid x > 1 / 2` holds if and only if the pre-activation logit `x` is strictly positive. -/
theorem one_half_lt_sigmoid_iff (x : ℝ) : (1 / 2 : ℝ) < sigmoid x ↔ 0 < x := by
  rw [← sigmoid_zero]
  exact sigmoid_strictMono.lt_iff_lt

@[simp]
lemma inv_two_lt_sigmoid_iff (x : ℝ) : (2 : ℝ)⁻¹ < sigmoid x ↔ 0 < x := by
  simpa using one_half_lt_sigmoid_iff x

end Activations

/-! ### 2. GNN Layer Propagation Rules (`alg:gcn`, `alg:graphsage`, `alg:lnr`) -/

section GNNLayers

variable {V W : Type*}

/-- Because every vertex lies in its own closed neighborhood `N[v]`, the self-loop degree
`|N[v]|` in GCN normalization has strictly positive square root. -/
theorem closedNeighborFinset_card_sqrt_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) : 0 < Real.sqrt ((G.closedNeighborFinset v).card : ℝ) := by
  refine Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ?_))
  exact ⟨v, G.self_mem_closedNeighborFinset v⟩

/-- Aggregated neighborhood feature vector $T_u = \sum_{v \in N[u]} H_v / \sqrt{|N[v]|}$ of the
GCN propagation rule with added self-edges (`alg:gcn`, `42_gnn_training.tex`, line 22). -/
noncomputable def gcnAggregate [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    (H : V → Fin d → ℝ) (u : V) : Fin d → ℝ :=
  ∑ v ∈ G.closedNeighborFinset u,
    (Real.sqrt ((G.closedNeighborFinset v).card : ℝ))⁻¹ • H v

lemma gcnAggregate_def [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    (H : V → Fin d → ℝ) (u : V) :
    gcnAggregate G H u =
      ∑ v ∈ G.closedNeighborFinset u,
        (Real.sqrt ((G.closedNeighborFinset v).card : ℝ))⁻¹ • H v := by
  rfl

/-- Single-layer GCN propagation rule $H'_u = \sigma(W \cdot T_u + b)$ (`alg:gcn`,
`42_gnn_training.tex`, lines 18–25). -/
noncomputable def gcnLayer [Fintype V] [DecidableEq V] {d d' : ℕ} (G : SimpleGraph V)
    (σ : ℝ → ℝ) (M : Matrix (Fin d') (Fin d) ℝ) (b : Fin d' → ℝ)
    (H : V → Fin d → ℝ) (u : V) (i : Fin d') : ℝ :=
  σ ((M *ᵥ gcnAggregate G H u + b) i)

lemma gcnLayer_def [Fintype V] [DecidableEq V] {d d' : ℕ} (G : SimpleGraph V) (σ : ℝ → ℝ)
    (M : Matrix (Fin d') (Fin d) ℝ) (b : Fin d' → ℝ) (H : V → Fin d → ℝ) (u : V)
    (i : Fin d') :
    gcnLayer G σ M b H u i = σ ((M *ᵥ gcnAggregate G H u + b) i) := by
  rfl

private lemma closedNeighborFinset_map_iso [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (u : V) :
    G'.closedNeighborFinset (e u) = (G.closedNeighborFinset u).map e.toEquiv.toEmbedding := by
  ext w
  rw [mem_closedNeighborFinset, Finset.mem_map]
  refine ⟨fun h ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩, ?_⟩
  · rw [mem_closedNeighborFinset]
    rcases h with rfl | hadj
    · exact Or.inl (e.symm_apply_apply u)
    · exact Or.inr (e.map_adj_iff.mp (by simpa using hadj))
  · rintro ⟨v, hv, rfl⟩
    rcases (G.mem_closedNeighborFinset u v).mp hv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (e.map_adj_iff.mpr hadj)

private lemma externalNeighborFinset_singleton_map_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (u : V) :
    G'.externalNeighborFinset {e u} =
      (G.externalNeighborFinset {u}).map e.toEquiv.toEmbedding := by
  ext w
  rw [mem_externalNeighborFinset_iff, Finset.mem_map]
  refine ⟨fun ⟨hne, _, hx, hadj⟩ ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_externalNeighborFinset_iff]
    exact ⟨Finset.notMem_singleton.mpr fun h ↦ hne (Finset.mem_singleton.mpr (by simp [← h])),
      u, Finset.mem_singleton_self u, e.map_adj_iff.mp (by simpa using hadj)⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv_ne, z, hz, hadj⟩ := G.mem_externalNeighborFinset_iff.mp hv
    rw [Finset.mem_singleton] at hz
    subst hz
    exact ⟨Finset.notMem_singleton.mpr fun h ↦ hv_ne (Finset.mem_singleton.mpr (e.injective h)),
      e z, Finset.mem_singleton_self _, e.map_adj_iff.mpr hadj⟩

/-- Graph-isomorphism equivariance of `gcnLayer`: transporting vertex features along `e : G ≃g G'`
commutes with `gcnLayer`. -/
theorem gcnLayer_equivariant [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {d d' : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (σ : ℝ → ℝ)
    (M : Matrix (Fin d') (Fin d) ℝ) (b : Fin d' → ℝ) (H : V → Fin d → ℝ) (u : V) :
    gcnLayer G' σ M b (H ∘ e.symm) (e u) = gcnLayer G σ M b H u := by
  ext i
  have hagg : gcnAggregate G' (H ∘ e.symm) (e u) = gcnAggregate G H u := by
    rw [gcnAggregate_def, closedNeighborFinset_map_iso e u, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcard : (G'.closedNeighborFinset (e v)).card = (G.closedNeighborFinset v).card := by
      rw [closedNeighborFinset_map_iso e v, Finset.card_map]
    simp [Function.comp_apply, hcard]
  simp [gcnLayer_def, hagg]

/-- Mean open-neighborhood feature aggregation $\frac{1}{|N(u)|} \sum_{v \in N(u)} H_v$. -/
noncomputable def meanNeighborAggregate [Fintype V] {d : ℕ} (G : SimpleGraph V)
    (H : V → Fin d → ℝ) (u : V) : Fin d → ℝ :=
  ((G.externalNeighborFinset {u}).card : ℝ)⁻¹ •
    ∑ v ∈ G.externalNeighborFinset {u}, H v

lemma meanNeighborAggregate_def [Fintype V] {d : ℕ} (G : SimpleGraph V) (H : V → Fin d → ℝ)
    (u : V) :
    meanNeighborAggregate G H u =
      ((G.externalNeighborFinset {u}).card : ℝ)⁻¹ •
        ∑ v ∈ G.externalNeighborFinset {u}, H v := by
  rfl

/-- Single-layer GraphSAGE propagation rule
$H'_u = \sigma(W \cdot \mathrm{CONCAT}(H_u, T_u) + b)$ parameterized by neighborhood aggregator
`agg` (`alg:graphsage`, `42_gnn_training.tex`, lines 31–39). -/
def graphSageLayer {d d_agg d' : ℕ} (σ : ℝ → ℝ) (M : Matrix (Fin d') (Fin (d + d_agg)) ℝ)
    (b : Fin d' → ℝ) (agg : (V → Fin d → ℝ) → V → Fin d_agg → ℝ) (H : V → Fin d → ℝ)
    (u : V) (i : Fin d') : ℝ :=
  σ ((M *ᵥ Fin.append (H u) (agg H u) + b) i)

lemma graphSageLayer_def {d d_agg d' : ℕ} (σ : ℝ → ℝ) (M : Matrix (Fin d') (Fin (d + d_agg)) ℝ)
    (b : Fin d' → ℝ) (agg : (V → Fin d → ℝ) → V → Fin d_agg → ℝ) (H : V → Fin d → ℝ)
    (u : V) (i : Fin d') :
    graphSageLayer σ M b agg H u i = σ ((M *ᵥ Fin.append (H u) (agg H u) + b) i) := by
  rfl

/-- Graph-isomorphism equivariance of `meanNeighborAggregate`. -/
theorem meanNeighborAggregate_equivariant [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (H : V → Fin d → ℝ) (u : V) :
    meanNeighborAggregate G' (H ∘ e.symm) (e u) = meanNeighborAggregate G H u := by
  rw [meanNeighborAggregate_def, meanNeighborAggregate_def,
    externalNeighborFinset_singleton_map_iso e u, Finset.card_map, Finset.sum_map]
  simp [Function.comp_apply]

/-- Graph-isomorphism equivariance of `graphSageLayer` for any equivariant aggregator pair
`(agg, agg')`. -/
theorem graphSageLayer_equivariant {d d_agg d' : ℕ} (e : V ≃ W) (σ : ℝ → ℝ)
    (M : Matrix (Fin d') (Fin (d + d_agg)) ℝ) (b : Fin d' → ℝ)
    (agg : (V → Fin d → ℝ) → V → Fin d_agg → ℝ)
    (agg' : (W → Fin d → ℝ) → W → Fin d_agg → ℝ)
    (hagg : ∀ (H : V → Fin d → ℝ) (u : V), agg' (H ∘ e.symm) (e u) = agg H u)
    (H : V → Fin d → ℝ) (u : V) :
    graphSageLayer σ M b agg' (H ∘ e.symm) (e u) = graphSageLayer σ M b agg H u := by
  ext i
  simp [graphSageLayer_def, hagg H u]

/-- Pre-activation pairwise edge transformation $W \cdot \mathrm{CONCAT}(H_u, H_v) + b$ inside
the Learn-and-Reduce GNN layer (`alg:lnr`, `42_gnn_training.tex`, line 50). -/
def lnrEdgeLinear {d d' : ℕ} (M : Matrix (Fin d') (Fin (d + d)) ℝ) (b : Fin d' → ℝ)
    (hu hv : Fin d → ℝ) : Fin d' → ℝ :=
  M *ᵥ Fin.append hu hv + b

lemma lnrEdgeLinear_def {d d' : ℕ} (M : Matrix (Fin d') (Fin (d + d)) ℝ) (b : Fin d' → ℝ)
    (hu hv : Fin d → ℝ) :
    lnrEdgeLinear M b hu hv = M *ᵥ Fin.append hu hv + b := by
  rfl

/-- Single-layer Learn-and-Reduce (`LR`) propagation rule
$H'_u = \mathrm{MEAN}(\{\sigma(W \cdot \mathrm{CONCAT}(H_u, H_v) + b) \mid v \in N(u)\})$
(`alg:lnr`, `42_gnn_training.tex`, lines 45–52). -/
noncomputable def learnAndReduceLayer [Fintype V] {d d' : ℕ} (G : SimpleGraph V) (σ : ℝ → ℝ)
    (M : Matrix (Fin d') (Fin (d + d)) ℝ) (b : Fin d' → ℝ) (H : V → Fin d → ℝ)
    (u : V) (i : Fin d') : ℝ :=
  ((G.externalNeighborFinset {u}).card : ℝ)⁻¹ *
    ∑ v ∈ G.externalNeighborFinset {u}, σ (lnrEdgeLinear M b (H u) (H v) i)

lemma learnAndReduceLayer_def [Fintype V] {d d' : ℕ} (G : SimpleGraph V) (σ : ℝ → ℝ)
    (M : Matrix (Fin d') (Fin (d + d)) ℝ) (b : Fin d' → ℝ) (H : V → Fin d → ℝ)
    (u : V) (i : Fin d') :
    learnAndReduceLayer G σ M b H u i =
      ((G.externalNeighborFinset {u}).card : ℝ)⁻¹ *
        ∑ v ∈ G.externalNeighborFinset {u}, σ (lnrEdgeLinear M b (H u) (H v) i) := by
  rfl

/-- Graph-isomorphism equivariance of `learnAndReduceLayer`. -/
theorem learnAndReduceLayer_equivariant [Fintype V] [Fintype W] {d d' : ℕ}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (σ : ℝ → ℝ)
    (M : Matrix (Fin d') (Fin (d + d)) ℝ) (b : Fin d' → ℝ) (H : V → Fin d → ℝ) (u : V) :
    learnAndReduceLayer G' σ M b (H ∘ e.symm) (e u) = learnAndReduceLayer G σ M b H u := by
  ext i
  rw [learnAndReduceLayer_def, learnAndReduceLayer_def,
    externalNeighborFinset_singleton_map_iso e u, Finset.card_map, Finset.sum_map]
  simp [Function.comp_apply]

/-! ### 3. Single-Layer Extended Single Edge Expressivity (`42_gnn_training.tex:43`) -/

/-- Two-dimensional vertex input features $H_u = (\omega(u), \omega(N(u)))$ encoding node weight
and open-neighborhood weight (`42_gnn_training.tex`, line 43). -/
noncomputable def degreeWeightFeatures [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u : V) :
    Fin 2 → ℝ :=
  ![ω u, vertexSetWeight ω (G.externalNeighborFinset {u})]

lemma degreeWeightFeatures_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u : V) :
    degreeWeightFeatures G ω u = ![ω u, vertexSetWeight ω (G.externalNeighborFinset {u})] := by
  rfl

@[simp]
lemma degreeWeightFeatures_zero [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u : V) :
    degreeWeightFeatures G ω u 0 = ω u := by
  simp [degreeWeightFeatures_def]

@[simp]
lemma degreeWeightFeatures_one [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u : V) :
    degreeWeightFeatures G ω u 1 = vertexSetWeight ω (G.externalNeighborFinset {u}) := by
  simp [degreeWeightFeatures_def]

/-- Explicit $1 \times 4$ weight matrix $[1, 0, 1, -1]$ computing
$\omega(u) + \omega(v) - \omega(N(v))$ on concatenated features
$(\omega(u), \omega(N(u)), \omega(v), \omega(N(v)))$. -/
def eseDetectorWeights : Matrix (Fin 1) (Fin (2 + 2)) ℝ :=
  Matrix.of fun _ j ↦ (![1, 0, 1, -1] : Fin 4 → ℝ) j

lemma eseDetectorWeights_def :
    eseDetectorWeights = Matrix.of fun _ j ↦ (![1, 0, 1, -1] : Fin 4 → ℝ) j := by
  rfl

/-- Exact pre-activation identity (`42_gnn_training.tex`, line 43): on concatenated
`degreeWeightFeatures` of `u` and `v`, `eseDetectorWeights` computes
`ω v + ω u - ω(N(v))`. -/
theorem lnrEdgeLinear_eseDetectorWeights [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) :
    lnrEdgeLinear eseDetectorWeights 0 (degreeWeightFeatures G ω u)
      (degreeWeightFeatures G ω v) 0 =
      ω v + ω u - vertexSetWeight ω (G.externalNeighborFinset {v}) := by
  rw [lnrEdgeLinear_def, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
  change ∑ j : Fin 4, eseDetectorWeights 0 j *
    Fin.append (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v) j = _
  rw [Fin.sum_univ_four]
  have h0 : Fin.append (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v)
      (0 : Fin (2 + 2)) = ω u := by
    simpa using Fin.append_left (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v) 0
  have h1 : Fin.append (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v)
      (1 : Fin (2 + 2)) = vertexSetWeight ω (G.externalNeighborFinset {u}) := by
    simpa using Fin.append_left (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v) 1
  have h2 : Fin.append (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v)
      (2 : Fin (2 + 2)) = ω v := by
    simpa using Fin.append_right (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v) 0
  have h3 : Fin.append (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v)
      (3 : Fin (2 + 2)) = vertexSetWeight ω (G.externalNeighborFinset {v}) := by
    simpa using Fin.append_right (degreeWeightFeatures G ω u) (degreeWeightFeatures G ω v) 1
  rw [h0, h1, h2, h3]
  simp [eseDetectorWeights_def]
  ring

/-- **Single-layer LR expressivity (`42_gnn_training.tex`, line 43)**:
for any non-isolated vertex `u` (`(G.externalNeighborFinset {u}).Nonempty`), a single
`learnAndReduceLayer` with `relu` activation and `eseDetectorWeights` outputs a strictly positive
score at `u` if and only if `u` has a neighbor `v` satisfying the strict Extended Single Edge
inequality `ω(N(v)) - ω(u) < ω(v)`. -/
theorem learnAndReduceLayer_eseDetector_pos_iff [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    {u : V} (hdeg : (G.externalNeighborFinset {u}).Nonempty) :
    0 < learnAndReduceLayer G relu eseDetectorWeights 0 (degreeWeightFeatures G ω) u 0 ↔
      ∃ v, G.Adj u v ∧ vertexSetWeight ω (G.externalNeighborFinset {v}) - ω u < ω v := by
  rw [learnAndReduceLayer_def]
  have hcard_pos : 0 < ((G.externalNeighborFinset {u}).card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr hdeg.card_pos)
  rw [mul_pos_iff_of_pos_left hcard_pos,
    Finset.sum_pos_iff_of_nonneg fun v _ ↦ relu_nonneg _]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, hpos⟩
    obtain ⟨_, z, hz, hadj⟩ := G.mem_externalNeighborFinset_iff.mp hv
    rw [Finset.mem_singleton] at hz
    subst hz
    rw [relu_pos_iff, lnrEdgeLinear_eseDetectorWeights] at hpos
    exact ⟨v, hadj, by linarith⟩
  · rintro ⟨v, hadj, hlt⟩
    refine ⟨v, G.mem_externalNeighborFinset_iff.mpr
      ⟨Finset.notMem_singleton.mpr (G.ne_of_adj hadj).symm,
        u, Finset.mem_singleton_self u, hadj⟩, ?_⟩
    rw [relu_pos_iff, lnrEdgeLinear_eseDetectorWeights]
    linarith

/-- Whenever the 1-layer LR detector fires at a non-isolated vertex `u` under nonnegative weights,
there exists an incident edge `{u, v}` where Extended Single Edge
(`maxIndepWeight_extendedSingleEdge`) is applicable and preserves `maxIndepWeight`. -/
theorem exists_extendedSingleEdge_of_learnAndReduceLayer_pos [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} (hω : ∀ x, 0 ≤ ω x) {u : V}
    (hdeg : (G.externalNeighborFinset {u}).Nonempty)
    (hpos : 0 < learnAndReduceLayer G relu eseDetectorWeights 0 (degreeWeightFeatures G ω) u 0) :
    ∃ v, G.Adj u v ∧ vertexSetWeight ω (G.externalNeighborFinset {v}) - ω u ≤ ω v ∧
      ∀ [Fintype {x : V // x ∉ G.neighborSet u ∩ G.neighborSet v}],
        G.maxIndepWeight ω =
          (G.induceCompl (G.neighborSet u ∩ G.neighborSet v)).maxIndepWeight
            (ω ∘ Subtype.val) := by
  obtain ⟨v, hadj, hlt⟩ := (learnAndReduceLayer_eseDetector_pos_iff G ω hdeg).mp hpos
  exact ⟨v, hadj, hlt.le, fun [_] ↦ maxIndepWeight_extendedSingleEdge hadj hω hlt.le⟩

end GNNLayers

/-! ### 4. Dataset Labels, Screening Modes, and `LearnAndReduce` Exactness (`alg:learnAndReduce`) -/

section LearnAndReduceProcedure

/-- Three-class supervised-learning vertex label (`42_gnn_training.tex`, lines 60–66). -/
inductive ReductionLabel : Type
  | unsuccessful
  | successful
  | timeout
  deriving DecidableEq, Repr

/-- Integer class code `0, 1, 2` for `ReductionLabel` (`42_gnn_training.tex`, lines 60–66). -/
def ReductionLabel.code : ReductionLabel → ℕ
  | .unsuccessful => 0
  | .successful => 1
  | .timeout => 2

lemma ReductionLabel.code_def (L : ReductionLabel) :
    L.code = match L with | .unsuccessful => 0 | .successful => 1 | .timeout => 2 := by
  rfl

@[simp] lemma ReductionLabel.code_unsuccessful : ReductionLabel.unsuccessful.code = 0 := by rfl
@[simp] lemma ReductionLabel.code_successful : ReductionLabel.successful.code = 1 := by rfl
@[simp] lemma ReductionLabel.code_timeout : ReductionLabel.timeout.code = 2 := by rfl

/-- `ReductionLabel.code` is injective (`0, 1, 2` uniquely identify the three outcomes). -/
theorem ReductionLabel.code_injective : Function.Injective ReductionLabel.code := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- GNN queue-screening configuration (`43_learn_and_reduce.tex`, lines 104–114). -/
inductive ScreeningMode : Type
  | always
  | initial
  | initialTight
  deriving DecidableEq, Repr

/-- Vertex screening predicate $P[v] > 0.5$ (`43_learn_and_reduce.tex`, lines 8, 28). -/
def passesGnnScreen {V : Type*} (P : V → ℝ) (v : V) : Prop :=
  (1 / 2 : ℝ) < P v

lemma passesGnnScreen_def {V : Type*} (P : V → ℝ) (v : V) :
    passesGnnScreen P v = ((1 / 2 : ℝ) < P v) := by
  rfl

@[simp]
lemma passesGnnScreen_iff {V : Type*} (P : V → ℝ) (v : V) :
    passesGnnScreen P v ↔ (1 / 2 : ℝ) < P v := by
  rfl

/-- For Sigmoid-activated logits `P v = sigmoid (z v)`, `passesGnnScreen` holds iff `0 < z v`. -/
theorem passesGnnScreen_sigmoid_iff {V : Type*} (z : V → ℝ) (v : V) :
    passesGnnScreen (fun u ↦ sigmoid (z u)) v ↔ 0 < z v := by
  rw [passesGnnScreen_iff, one_half_lt_sigmoid_iff]

/-- Finset of vertices passing the GNN threshold $P[v] > 0.5$ (`alg:learnAndReduce`, line 28). -/
noncomputable def screenedVertices {V : Type*} [Fintype V] (P : V → ℝ) : Finset V :=
  @Finset.filter V (passesGnnScreen P) (Classical.decPred _) Finset.univ

lemma screenedVertices_def {V : Type*} [Fintype V] (P : V → ℝ) :
    screenedVertices P =
      @Finset.filter V (passesGnnScreen P) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
lemma mem_screenedVertices {V : Type*} [Fintype V] (P : V → ℝ) (v : V) :
    v ∈ screenedVertices P ↔ (1 / 2 : ℝ) < P v := by
  simp [screenedVertices_def]

/-- Queue entry screening step of Algorithm 4 (`43_learn_and_reduce.tex`, lines 25–31, 106–114)
under `mode` and flag `alreadyScreened`. -/
noncomputable def screenQueue {V : Type*} [Fintype V] (mode : ScreeningMode)
    (alreadyScreened : Bool) (P : V → ℝ) (Q : Finset V) : Finset V :=
  if Q.Nonempty then
    match mode with
    | .always => screenedVertices P
    | .initial => if alreadyScreened then Q else screenedVertices P
    | .initialTight => if alreadyScreened then Q else screenedVertices P
  else ∅

lemma screenQueue_def {V : Type*} [Fintype V] (mode : ScreeningMode) (alreadyScreened : Bool)
    (P : V → ℝ) (Q : Finset V) :
    screenQueue mode alreadyScreened P Q =
      if Q.Nonempty then
        match mode with
        | .always => screenedVertices P
        | .initial => if alreadyScreened then Q else screenedVertices P
        | .initialTight => if alreadyScreened then Q else screenedVertices P
      else ∅ := by
  rfl

@[simp]
lemma screenQueue_empty {V : Type*} [Fintype V] (mode : ScreeningMode) (alreadyScreened : Bool)
    (P : V → ℝ) : screenQueue mode alreadyScreened P ∅ = ∅ := by
  simp [screenQueue_def]

@[simp]
lemma screenQueue_always {V : Type*} [Fintype V] (alreadyScreened : Bool) (P : V → ℝ)
    {Q : Finset V} (hQ : Q.Nonempty) :
    screenQueue .always alreadyScreened P Q = screenedVertices P := by
  simp [screenQueue_def, hQ]

/-- Queue re-insertion after a reduction (`43_learn_and_reduce.tex`, lines 39–43, 112–114):
in `initialTight` mode after initial screening, no changed vertices are re-queued. -/
def requeueVertices {V : Type*} [DecidableEq V] (mode : ScreeningMode) (alreadyScreened : Bool)
    (changed Q : Finset V) : Finset V :=
  match mode with
  | .initialTight => if alreadyScreened then Q else Q ∪ changed
  | _ => Q ∪ changed

lemma requeueVertices_def {V : Type*} [DecidableEq V] (mode : ScreeningMode)
    (alreadyScreened : Bool) (changed Q : Finset V) :
    requeueVertices mode alreadyScreened changed Q =
      match mode with
      | .initialTight => if alreadyScreened then Q else Q ∪ changed
      | _ => Q ∪ changed := by
  rfl

/-- Under `initialTight` after initial screening, `requeueVertices` never enlarges the queue
(`43_learn_and_reduce.tex`, line 113). -/
@[simp]
theorem requeueVertices_initialTight_true {V : Type*} [DecidableEq V] (changed Q : Finset V) :
    requeueVertices .initialTight true changed Q = Q := by
  rfl

universe u

/-- A finite vertex-weighted simple graph $G = (V, E, \omega)$ (`20_preliminaries.tex`, line 5;
`43_learn_and_reduce.tex`, Algorithm 4, line 17). -/
structure WeightedGraph : Type (u + 1) where
  /-- Finite vertex carrier $V$. -/
  Vertex : Type u
  /-- Finiteness instance on `Vertex`. -/
  [instFintype : Fintype Vertex]
  /-- Undirected simple graph on `Vertex`. -/
  graph : SimpleGraph Vertex
  /-- Real vertex weights $\omega : V \to \mathbb{R}$. -/
  weight : Vertex → ℝ

instance (I : WeightedGraph.{u}) : Fintype I.Vertex :=
  I.instFintype

/-- Constructs a `WeightedGraph` from `(G, ω)` on a `[Fintype V]` carrier. -/
abbrev WeightedGraph.of {V : Type u} [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) :
    WeightedGraph.{u} :=
  { Vertex := V, graph := G, weight := ω }

/-- A single exact MWIS data reduction step from `I` to `I'` (`41_reduction_rules.tex`,
lines 7–9), recording the additive `offset` and exact solution `reconstruct` map. -/
structure ReductionStep (I I' : WeightedGraph.{u}) : Type u where
  /-- Difference $\alpha_\omega(G) - \alpha_{\omega'}(G')$ accumulated by this step. -/
  offset : ℝ
  /-- Reconstruction map sending an independent finset `S'` of `I'` to a finset `S` of `I`. -/
  reconstruct : Finset I'.Vertex → Finset I.Vertex
  /-- Exact offset identity $\alpha_\omega(G) = \alpha_{\omega'}(G') + \text{offset}$. -/
  maxIndepWeight_eq :
    I.graph.maxIndepWeight I.weight = I'.graph.maxIndepWeight I'.weight + offset
  /-- Every MWIS of `I'` reconstructs to an MWIS of `I`. -/
  isMaxWeightIndepSet_reconstruct :
    ∀ {S' : Finset I'.Vertex},
      I'.graph.IsMaxWeightIndepSet I'.weight S' →
        I.graph.IsMaxWeightIndepSet I.weight (reconstruct S')

/-- Concrete `ReductionStep` packaged from Extended Domination (`red:e_dom`). -/
noncomputable def ReductionStep.extendedDomination {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hωu : 0 < ω u) :
    ReductionStep (WeightedGraph.of G ω)
      (WeightedGraph.of (extendedDominationGraph G u v) (extendedDominationWeight ω u v)) where
  offset := 0
  reconstruct := extendedDominationReconstruct u v
  maxIndepWeight_eq := by
    simpa using maxIndepWeight_extendedDomination hadj hsub hωu
  isMaxWeightIndepSet_reconstruct hI' :=
    (isMaxWeightIndepSet_extendedDominationReconstruct hadj hsub hωu hI').1

@[simp]
lemma ReductionStep.extendedDomination_offset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hωu : 0 < ω u) :
    (ReductionStep.extendedDomination hadj hsub hωu).offset = 0 := by
  rfl

/-- Concrete `ReductionStep` packaged from Neighborhood Removal (`red:neighborhood`). -/
noncomputable def ReductionStep.neighborhoodRemoval {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω v) :
    ReductionStep (WeightedGraph.of G ω)
      (WeightedGraph.of (G.deleteClosedNeighborhood v) (ω ∘ Subtype.val)) where
  offset := ω v
  reconstruct := reconstructIncludeVertex v
  maxIndepWeight_eq := maxIndepWeight_neighborhoodRemoval hω hle
  isMaxWeightIndepSet_reconstruct hI' := isMaxWeightIndepSet_neighborhoodRemoval hω hle hI'

@[simp]
lemma ReductionStep.neighborhoodRemoval_offset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω v) :
    (ReductionStep.neighborhoodRemoval hω hle).offset = ω v := by
  rfl

/-- Concrete `ReductionStep` packaged from Domination (`red:dom`). -/
noncomputable def ReductionStep.domination {V : Type u} [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} [Fintype {x : V // x ≠ v}] (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hw : ω v ≤ ω u) :
    ReductionStep (WeightedGraph.of G ω)
      (WeightedGraph.of (G.deleteVertex v) (ω ∘ Subtype.val)) where
  offset := 0
  reconstruct := liftDeleteVertex
  maxIndepWeight_eq := by
    simpa using maxIndepWeight_domination hadj hsub hw
  isMaxWeightIndepSet_reconstruct hI' := isMaxWeightIndepSet_domination hadj hsub hw hI'

/-- Concrete `ReductionStep` packaged from Simplicial Vertex (`red:clique`). -/
noncomputable def ReductionStep.simplicialVertex {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} [Fintype {x : V // x ∉ G.closedNeighborSet v}]
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hmax : ∀ u, G.Adj v u → ω u ≤ ω v) :
    ReductionStep (WeightedGraph.of G ω)
      (WeightedGraph.of (G.deleteClosedNeighborhood v) (ω ∘ Subtype.val)) where
  offset := ω v
  reconstruct := reconstructIncludeVertex v
  maxIndepWeight_eq := maxIndepWeight_simplicialVertex hv hωv hmax
  isMaxWeightIndepSet_reconstruct hI' :=
    isMaxWeightIndepSet_reconstructIncludeVertex_of_isSimplicial hv hωv hmax hI'

/-- Concrete `ReductionStep` packaged from Simplicial Weight Transfer
(`red:clique_weight_transfer`). -/
noncomputable def ReductionStep.simplicialWeightTransfer {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) :
    ReductionStep (WeightedGraph.of G ω)
      (WeightedGraph.of (G.deleteVertex v) (G.simplicialTransferWeight ω v)) where
  offset := ω v
  reconstruct := G.simplicialTransferReconstruct ω v
  maxIndepWeight_eq := maxIndepWeight_simplicialWeightTransfer hv hωv
  isMaxWeightIndepSet_reconstruct hI' :=
    (isMaxWeightIndepSet_simplicialWeightTransfer hv hωv hI').1

@[simp]
lemma ReductionStep.simplicialWeightTransfer_offset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) :
    (ReductionStep.simplicialWeightTransfer hv hωv).offset = ω v := by
  rfl

/-- Concrete `ReductionStep` packaged from Extended Single Edge (`red:ese`). -/
noncomputable def ReductionStep.extendedSingleEdge {V : Type u} [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} [Fintype {x : V // x ∉ G.neighborSet u ∩ G.neighborSet v}]
    (hadj : G.Adj u v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) - ω u ≤ ω v) :
    ReductionStep (WeightedGraph.of G ω)
      (WeightedGraph.of (G.induceCompl (G.neighborSet u ∩ G.neighborSet v))
        (ω ∘ Subtype.val)) where
  offset := 0
  reconstruct := liftDeleteVertices
  maxIndepWeight_eq := by
    simpa using maxIndepWeight_extendedSingleEdge hadj hω hle
  isMaxWeightIndepSet_reconstruct hI' := isMaxWeightIndepSet_extendedSingleEdge hadj hω hle hI'

/-- Multi-step execution trace of Algorithm 4 (`alg:learnAndReduce`, `43_learn_and_reduce.tex`,
lines 15–48), allowing arbitrary screening modes and arbitrary GNN score functions at each step
while changing or preserving finite vertex carriers across reductions. -/
inductive ScreenedReductionTrace : WeightedGraph.{u} → WeightedGraph.{u} → Type (u + 1)
  | nil (I : WeightedGraph.{u}) : ScreenedReductionTrace I I
  | step {I₀ I₁ I₂ : WeightedGraph.{u}} (mode : ScreeningMode)
      (gnnScore : Option (I₀.Vertex → ℝ)) (pivot : I₀.Vertex)
      (first : ReductionStep I₀ I₁) (rest : ScreenedReductionTrace I₁ I₂) :
      ScreenedReductionTrace I₀ I₂

/-- Cumulative weight offset along a `ScreenedReductionTrace`. -/
def ScreenedReductionTrace.totalOffset {I I' : WeightedGraph.{u}} :
    ScreenedReductionTrace I I' → ℝ
  | .nil _ => 0
  | .step _ _ _ first rest => first.offset + rest.totalOffset

/-- End-to-end solution reconstruction along a `ScreenedReductionTrace`. -/
def ScreenedReductionTrace.reconstruct {I I' : WeightedGraph.{u}} :
    ScreenedReductionTrace I I' → Finset I'.Vertex → Finset I.Vertex
  | .nil _, S' => S'
  | .step _ _ _ first rest, S' => first.reconstruct (rest.reconstruct S')

@[simp]
lemma ScreenedReductionTrace.totalOffset_nil (I : WeightedGraph.{u}) :
    (ScreenedReductionTrace.nil I).totalOffset = 0 := by
  rfl

@[simp]
lemma ScreenedReductionTrace.totalOffset_step {I₀ I₁ I₂ : WeightedGraph.{u}}
    (mode : ScreeningMode) (gnnScore : Option (I₀.Vertex → ℝ)) (pivot : I₀.Vertex)
    (first : ReductionStep I₀ I₁) (rest : ScreenedReductionTrace I₁ I₂) :
    (ScreenedReductionTrace.step mode gnnScore pivot first rest).totalOffset =
      first.offset + rest.totalOffset := by
  rfl

@[simp]
lemma ScreenedReductionTrace.reconstruct_nil (I : WeightedGraph.{u}) (S' : Finset I.Vertex) :
    (ScreenedReductionTrace.nil I).reconstruct S' = S' := by
  rfl

@[simp]
lemma ScreenedReductionTrace.reconstruct_step {I₀ I₁ I₂ : WeightedGraph.{u}}
    (mode : ScreeningMode) (gnnScore : Option (I₀.Vertex → ℝ)) (pivot : I₀.Vertex)
    (first : ReductionStep I₀ I₁) (rest : ScreenedReductionTrace I₁ I₂)
    (S' : Finset I₂.Vertex) :
    (ScreenedReductionTrace.step mode gnnScore pivot first rest).reconstruct S' =
      first.reconstruct (rest.reconstruct S') := by
  rfl

/-- **Exactness of GNN-screened `LearnAndReduce` offset (`alg:learnAndReduce`,
`43_learn_and_reduce.tex`, lines 15–48, 104–114)**:
regardless of the GNN score functions `gnnScore` or screening modes (`always`, `initial`,
`initialTight`), every `ScreenedReductionTrace` satisfies
`I₀.graph.maxIndepWeight I₀.weight = Iₖ.graph.maxIndepWeight Iₖ.weight + trace.totalOffset`. -/
theorem ScreenedReductionTrace.maxIndepWeight_eq {I₀ Iₖ : WeightedGraph.{u}}
    (trace : ScreenedReductionTrace I₀ Iₖ) :
    I₀.graph.maxIndepWeight I₀.weight =
      Iₖ.graph.maxIndepWeight Iₖ.weight + trace.totalOffset := by
  induction trace with
  | nil _ => simp
  | step _ _ _ first _ ih =>
    rw [first.maxIndepWeight_eq, ih, ScreenedReductionTrace.totalOffset_step]
    linarith

/-- **Exactness of GNN-screened `LearnAndReduce` solution reconstruction (`alg:learnAndReduce`,
`43_learn_and_reduce.tex`, lines 15–48)**:
every MWIS `Sₖ` of the terminal reduced instance `Iₖ` reconstructs via `trace.reconstruct` to
an exact MWIS of `I₀` of weight `vertexSetWeight Iₖ.weight Sₖ + trace.totalOffset`. -/
theorem ScreenedReductionTrace.isMaxWeightIndepSet_reconstruct {I₀ Iₖ : WeightedGraph.{u}}
    (trace : ScreenedReductionTrace I₀ Iₖ) {Sₖ : Finset Iₖ.Vertex}
    (hSₖ : Iₖ.graph.IsMaxWeightIndepSet Iₖ.weight Sₖ) :
    I₀.graph.IsMaxWeightIndepSet I₀.weight (trace.reconstruct Sₖ) ∧
      vertexSetWeight I₀.weight (trace.reconstruct Sₖ) =
        vertexSetWeight Iₖ.weight Sₖ + trace.totalOffset := by
  have hrec : I₀.graph.IsMaxWeightIndepSet I₀.weight (trace.reconstruct Sₖ) := by
    induction trace with
    | nil _ =>
      rw [ScreenedReductionTrace.reconstruct_nil]
      exact hSₖ
    | step _ _ _ first _ ih =>
      rw [ScreenedReductionTrace.reconstruct_step]
      exact first.isMaxWeightIndepSet_reconstruct (ih hSₖ)
  refine ⟨hrec, ?_⟩
  rw [hrec.vertexSetWeight_eq_maxIndepWeight, hSₖ.vertexSetWeight_eq_maxIndepWeight,
    trace.maxIndepWeight_eq]

/-! ### 5. Concrete 2-Step Screened Reduction Trace Witness -/

/-- Non-vacuous 2-step `LearnAndReduce` witness on `(pawSimplicialGraph, pawDomWeight)`
(`ω = ![3, 5, 3, 6]`):
1. Step 1 applies Extended Domination (`red:e_dom`) at `(0, 1)`, removing `{s(0, 1)}` and updating
   weights to `![3, 2, 3, 6]` (offset `0`);
2. Step 2 screens vertex `3` with Sigmoid score `sigmoid 2 > 1 / 2` in `initialTight` mode and
   applies Neighborhood Removal (`red:neighborhood`) at `3` (`ω₁(N(3)) = 2 ≤ 6 = ω₁(3)`), deleting
   `N[3] = {1, 3}` (offset `+ 6`), shrinking the carrier from `4` to `2` vertices (`K₂` on
   `{0, 2}` of `maxIndepWeight = 3`) and proving `pawSimplicialGraph.maxIndepWeight pawDomWeight
   = 9`. -/
theorem pawTwoStep_trace_witness :
    ∃ (I₂ : WeightedGraph.{0})
      (trace : ScreenedReductionTrace (WeightedGraph.of pawSimplicialGraph pawDomWeight) I₂),
      Fintype.card I₂.Vertex = 2 ∧
      trace.totalOffset = 6 ∧
      passesGnnScreen (fun _ : Fin 4 ↦ sigmoid 2) 3 ∧
      pawSimplicialGraph.maxIndepWeight pawDomWeight = 9 := by
  classical
  let G₁ := extendedDominationGraph pawSimplicialGraph 0 1
  let ω₁ := extendedDominationWeight pawDomWeight 0 1
  have hadj01 : pawSimplicialGraph.Adj 0 1 := pawDom_reduction_witness.2.1
  have hsub01 := pawDom_reduction_witness.2.2.1
  have hpos0 : 0 < pawDomWeight 0 := by simp [pawDomWeight_def]
  let step1 := ReductionStep.extendedDomination hadj01 hsub01 hpos0
  have hω₁_nonneg : ∀ x : Fin 4, 0 ≤ ω₁ x := fun x ↦
    (hasPositiveWeights_extendedDominationWeight pawDom_reduction_witness.1
      pawDom_reduction_witness.2.2.2.1).nonneg x
  have hN3 : G₁.externalNeighborFinset {3} = ({1} : Finset (Fin 4)) := by
    ext x
    fin_cases x <;> simp [G₁, extendedDominationGraph_adj, pawSimplicialGraph_adj]
  have hle3 : vertexSetWeight ω₁ (G₁.externalNeighborFinset {3}) ≤ ω₁ 3 := by
    rw [hN3]
    simp [ω₁, pawDomWeight_def]
    norm_num
  let step2 := ReductionStep.neighborhoodRemoval (G := G₁) (ω := ω₁) (v := (3 : Fin 4))
    hω₁_nonneg hle3
  let I₂ := WeightedGraph.of (G₁.deleteClosedNeighborhood 3) (ω₁ ∘ Subtype.val)
  let trace : ScreenedReductionTrace (WeightedGraph.of pawSimplicialGraph pawDomWeight) I₂ :=
    .step .always none 0 step1
      (.step .initialTight (some fun _ : Fin 4 ↦ sigmoid 2) 3 step2 (.nil I₂))
  have hoff : trace.totalOffset = 6 := by
    simp [trace, I₂, step1, step2, ω₁, pawDomWeight_def]
  have hscreen : passesGnnScreen (fun _ : Fin 4 ↦ sigmoid 2) 3 := by
    simp
  have hmem3 : ∀ x : Fin 4, x ∉ G₁.closedNeighborSet 3 ↔ x = 0 ∨ x = 2 := by
    intro x
    rw [mem_closedNeighborSet]
    fin_cases x <;> simp [G₁, extendedDominationGraph_adj, pawSimplicialGraph_adj]
  have hcardW : Fintype.card I₂.Vertex = 2 := by
    change Fintype.card {x : Fin 4 // x ∉ G₁.closedNeighborSet 3} = 2
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : Fin 4 ↦ x ∉ G₁.closedNeighborSet 3) = {0, 2} := by
      ext x
      rw [Finset.mem_filter, hmem3]
      simp
    rw [hfilt]
    decide
  have hG₂_max : I₂.graph.maxIndepWeight I₂.weight = 3 := by
    change (G₁.deleteClosedNeighborhood 3).maxIndepWeight (ω₁ ∘ Subtype.val) = 3
    let v0 : {x : Fin 4 // x ∉ G₁.closedNeighborSet 3} := ⟨0, (hmem3 0).mpr (Or.inl rfl)⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨I', hI', hmax⟩ :=
        (G₁.deleteClosedNeighborhood 3).exists_isMaxWeightIndepSet (ω₁ ∘ Subtype.val)
      rw [← hmax]
      by_cases hI'e : I' = ∅
      · subst hI'e
        simp
      · obtain ⟨w, hwI'⟩ := Finset.nonempty_iff_ne_empty.mpr hI'e
        have hsub_w : I' ⊆ {w} := by
          intro a ha
          rw [Finset.mem_singleton]
          by_contra haw
          have ha02 := (hmem3 a.1).mp a.2
          have hw02 := (hmem3 w.1).mp w.2
          have hadj_aw : (G₁.deleteClosedNeighborhood 3).Adj a w := by
            rw [deleteClosedNeighborhood_adj]
            rcases ha02 with ha0 | ha2 <;> rcases hw02 with hw0 | hw2
            · exact (haw (Subtype.ext (ha0.trans hw0.symm))).elim
            · rw [ha0, hw2]
              simp [G₁, extendedDominationGraph_adj, pawSimplicialGraph_adj]
            · rw [ha2, hw0]
              simp [G₁, extendedDominationGraph_adj, pawSimplicialGraph_adj]
            · exact (haw (Subtype.ext (ha2.trans hw2.symm))).elim
          exact hI'.isIndepSet ha hwI' haw hadj_aw
        have hle_w : vertexSetWeight (ω₁ ∘ Subtype.val) I' ≤
            vertexSetWeight (ω₁ ∘ Subtype.val) {w} :=
          vertexSetWeight_mono (ω := ω₁ ∘ Subtype.val) (fun x ↦ hω₁_nonneg x.1) hsub_w
        have hw3 : vertexSetWeight (ω₁ ∘ Subtype.val) {w} = 3 := by
          rcases (hmem3 w.1).mp w.2 with hw0 | hw2
          · simp [ω₁, hw0, pawDomWeight_def]
          · simp [ω₁, hw2, pawDomWeight_def]
        linarith
    · have hind0 : (G₁.deleteClosedNeighborhood 3).IsIndepSet
          (({v0} : Finset {x : Fin 4 // x ∉ G₁.closedNeighborSet 3}) : Set _) := by
        simp [IsIndepSet]
      have hle0 := vertexSetWeight_le_maxIndepWeight (ω := ω₁ ∘ Subtype.val) hind0
      simpa [v0, ω₁, pawDomWeight_def] using hle0
  refine ⟨I₂, trace, hcardW, hoff, hscreen, ?_⟩
  have hmax_eq := trace.maxIndepWeight_eq
  rw [hoff, hG₂_max] at hmax_eq
  linarith

end LearnAndReduceProcedure

end Papers.arxiv_2412_14198
