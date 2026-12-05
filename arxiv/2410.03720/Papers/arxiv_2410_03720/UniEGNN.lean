module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2410_03720.HypergraphRep

/-!
# UniEGNN Architecture and Star-Expansion MPNN Reduction

Formalizes UniGNN and UniEGNN hypergraph spatial convolutions, isolated-vertex invariance, and
exact bipartite Levi star-expansion simulation by graph MPNNs from `arXiv:2410.03720v1`
(`main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».UniGNNLayer`, `Papers.«arxiv-2410.03720».UniEGNNLayer`,
  `Papers.«arxiv-2410.03720».uniEGNNSumMeanLayer`, `Papers.«arxiv-2410.03720».uniEGNNMLPLayer`,
  `Papers.«arxiv-2410.03720».UniEGNNNet`: hypergraph spatial convolution layers and networks.
- `Papers.«arxiv-2410.03720».MPNNLayer`, `Papers.«arxiv-2410.03720».MPNNNet`,
  `Papers.«arxiv-2410.03720».exists_leviGraph_mpnnNet_eq_uniEGNNNet`: graph MPNNs and exact
  simulation of every `UniEGNNNet` on `Hypergraph.leviGraph`.

## Source correspondence

- Section 2.4 (`main.tex:177-187`, Eq. `\ref{eq:UniGNN}`): `vertexNbrMultiset`,
  `edgeNbrMultiset`, `UniGNNLayer`, `UniGNNLayer.eval`, `UniGNNLayer.toUniEGNNLayer`.
- Section 3.2 (`main.tex:242-255, 270`, Eq. `\ref{eq:UniEGNN}`): `UniEGNNLayer`, `multisetMean`,
  `uniEGNNSumMeanLayer`, `UniEGNNNet`, `MPNNLayer`, `MPNNNet`,
  `exists_leviGraph_mpnnNet_eq_uniEGNNNet`.
- Appendix D.3 (`main.tex:985`): `leakyReLU`, `uniEGNNMLPLayer`.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix
open scoped Hypergraph

/-! ### Hypergraph neighborhood multisets, UniGNN, and UniEGNN -/

/-- Multiset of vertex features across `vertexNeighborhood H e`. -/
noncomputable def vertexNbrMultiset {V : Type*} [Fintype V] (H : Hypergraph V) {D : Type*}
    (hV : V → D) (e : Set V) : Multiset D := by
  classical exact (Finset.univ.filter fun u : V ↦ u ∈ vertexNeighborhood H e).val.map hV

theorem vertexNbrMultiset_def {V : Type*} [Fintype V] (H : Hypergraph V) {D : Type*}
    (hV : V → D) (e : Set V) : vertexNbrMultiset H hV e = by
      classical exact (Finset.univ.filter fun u : V ↦ u ∈ vertexNeighborhood H e).val.map hV := by
  unfold vertexNbrMultiset; rfl

/-- Multiset of hyperedge features across `hyperedgeNeighborhood H v`. -/
noncomputable def edgeNbrMultiset {V : Type*} [Fintype V] (H : Hypergraph V) {D : Type*}
    (hE : E(H) → D) (v : V) : Multiset D := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  exact (Finset.univ.filter fun e : E(H) ↦ (e : Set V) ∈ hyperedgeNeighborhood H v).val.map hE

theorem edgeNbrMultiset_def {V : Type*} [Fintype V] (H : Hypergraph V) {D : Type*}
    (hE : E(H) → D) (v : V) : edgeNbrMultiset H hE v = by
      classical
      let _ : Fintype E(H) := Fintype.ofFinite E(H)
      exact (Finset.univ.filter fun e : E(H) ↦
        (e : Set V) ∈ hyperedgeNeighborhood H v).val.map hE := by
  unfold edgeNbrMultiset; rfl

@[simp, grind =] theorem edgeNbrMultiset_eq_zero_of_empty {V : Type*} [Fintype V]
    {H : Hypergraph V} {D : Type*} (hE : E(H) → D) {v : V} (hv : hyperedgeNeighborhood H v = ∅) :
    edgeNbrMultiset H hE v = 0 := by classical rw [edgeNbrMultiset_def]; simp [hv]

/-- Single vertex-only hypergraph spatial convolution layer. -/
structure UniGNNLayer (D : Type*) where
  /-- Permutation-invariant vertex-to-hyperedge aggregation map. -/
  φ₁ : Multiset D → D
  /-- Vertex update map taking prior vertex feature and incident hyperedge multiset. -/
  φ₂ : D → Multiset D → D

/-- Forward evaluation of a `UniGNNLayer` on a finite-vertex hypergraph `H`. -/
noncomputable def UniGNNLayer.eval {V D : Type*} [Fintype V] (L : UniGNNLayer D)
    (H : Hypergraph V) (hV : V → D) : V → D :=
  fun v ↦ L.φ₂ (hV v) (edgeNbrMultiset H (fun e ↦ L.φ₁ (vertexNbrMultiset H hV (e : Set V))) v)

@[simp, grind =] theorem UniGNNLayer.eval_apply {V D : Type*} [Fintype V] (L : UniGNNLayer D)
    (H : Hypergraph V) (hV : V → D) (v : V) : L.eval H hV v = L.φ₂ (hV v)
      (edgeNbrMultiset H (fun e ↦ L.φ₁ (vertexNbrMultiset H hV (e : Set V))) v) := by
  unfold UniGNNLayer.eval; rfl

/-- Joint vertex-and-hyperedge half-convolution layer. -/
structure UniEGNNLayer (D : Type*) where
  /-- Permutation-invariant vertex-to-hyperedge message aggregation map. -/
  ψ_e : Multiset D → D
  /-- Hyperedge feature update map combining prior hyperedge state and aggregated messages. -/
  φ_e : D → D → D
  /-- Permutation-invariant hyperedge-to-vertex message aggregation map. -/
  ψ_v : Multiset D → D
  /-- Vertex feature update map combining prior vertex state and aggregated messages. -/
  φ_v : D → D → D

namespace UniEGNNLayer

/-- One two-stage half-convolution step updating hyperedge features then vertex features. -/
noncomputable def eval {V D : Type*} [Fintype V] (L : UniEGNNLayer D) (H : Hypergraph V)
    (st : (V → D) × (E(H) → D)) : (V → D) × (E(H) → D) :=
  let hE' : E(H) → D := fun e ↦ L.φ_e (st.2 e) (L.ψ_e (vertexNbrMultiset H st.1 (e : Set V)))
  (fun v ↦ L.φ_v (st.1 v) (L.ψ_v (edgeNbrMultiset H hE' v)), hE')

@[simp, grind =] theorem eval_snd {V D : Type*} [Fintype V] (L : UniEGNNLayer D) (H : Hypergraph V)
    (st : (V → D) × (E(H) → D)) (e : E(H)) :
    (L.eval H st).2 e = L.φ_e (st.2 e) (L.ψ_e (vertexNbrMultiset H st.1 (e : Set V))) := by
  unfold eval; rfl

@[simp, grind =] theorem eval_fst {V D : Type*} [Fintype V] (L : UniEGNNLayer D) (H : Hypergraph V)
    (st : (V → D) × (E(H) → D)) (v : V) :
    (L.eval H st).1 v = L.φ_v (st.1 v) (L.ψ_v (edgeNbrMultiset H (L.eval H st).2 v)) := by
  unfold eval; rfl

theorem eval_fst_eq_of_hyperedgeNeighborhood_eq_empty {V₁ V₂ D : Type*} [Fintype V₁] [Fintype V₂]
    (L : UniEGNNLayer D) {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {st₁ : (V₁ → D) × (E(H₁) → D)} {st₂ : (V₂ → D) × (E(H₂) → D)} {v₁ : V₁} {v₂ : V₂}
    (hv₁ : hyperedgeNeighborhood H₁ v₁ = ∅) (hv₂ : hyperedgeNeighborhood H₂ v₂ = ∅)
    (hst : st₁.1 v₁ = st₂.1 v₂) : (L.eval H₁ st₁).1 v₁ = (L.eval H₂ st₂).1 v₂ := by
  simp [hv₁, hv₂, hst]

theorem eval_eq_off_isolated {V D : Type*} [Fintype V] (L : UniEGNNLayer D) {H : Hypergraph V}
    {v₀ : V} (hv₀ : hyperedgeNeighborhood H v₀ = ∅) {st₁ st₂ : (V → D) × (E(H) → D)}
    (hV : ∀ u, u ≠ v₀ → st₁.1 u = st₂.1 u) (hE : st₁.2 = st₂.2) :
    (∀ w, w ≠ v₀ → (L.eval H st₁).1 w = (L.eval H st₂).1 w) ∧
      (L.eval H st₁).2 = (L.eval H st₂).2 := by
  have hE' : (L.eval H st₁).2 = (L.eval H st₂).2 := by
    classical
    ext e; rw [eval_snd, eval_snd, hE]; congr 2
    rw [vertexNbrMultiset_def, vertexNbrMultiset_def]
    refine Multiset.map_congr rfl fun u hu ↦ hV u fun h ↦ ?_
    subst h
    have hm := mem_hyperedgeNeighborhood_iff.mpr
      (mem_vertexNeighborhood_iff.mp (Finset.mem_filter.mp hu).2)
    rw [hv₀] at hm; exact hm
  exact ⟨fun w hw ↦ by rw [eval_fst, eval_fst, hV w hw, hE'], hE'⟩

end UniEGNNLayer

/-- Canonical embedding of any `UniGNNLayer D` as a `UniEGNNLayer (D ⊕ Multiset D)`. -/
def UniGNNLayer.toUniEGNNLayer {D : Type*} (L : UniGNNLayer D) :
    UniEGNNLayer (D ⊕ Multiset D) :=
  ⟨fun ms ↦ Sum.inl (L.φ₁ (ms.filterMap Sum.getLeft?)), fun _ m ↦ m,
    fun ms ↦ Sum.inr (ms.filterMap Sum.getLeft?),
    fun self m ↦ match self, m with | Sum.inl x, Sum.inr s => Sum.inl (L.φ₂ x s) | _, _ => self⟩

theorem UniGNNLayer.eval_toUniEGNNLayer_fst {V D : Type*} [Fintype V] (L : UniGNNLayer D)
    (H : Hypergraph V) (hV : V → D) (hE : E(H) → D ⊕ Multiset D) :
    (L.toUniEGNNLayer.eval H (Sum.inl ∘ hV, hE)).1 = Sum.inl ∘ L.eval H hV := by
  have hvn : ∀ e : Set V,
      (vertexNbrMultiset H (Sum.inl ∘ hV : V → D ⊕ Multiset D) e).filterMap Sum.getLeft? =
        vertexNbrMultiset H hV e := fun e ↦ by
    rw [vertexNbrMultiset_def, vertexNbrMultiset_def, Multiset.filterMap_map]
    exact congrFun (Multiset.filterMap_eq_map hV) _
  have hhE' : (L.toUniEGNNLayer.eval H (Sum.inl ∘ hV, hE)).2 = fun e : E(H) ↦
      (Sum.inl (L.φ₁ (vertexNbrMultiset H hV (e : Set V))) : D ⊕ Multiset D) := by
    ext e; rw [UniEGNNLayer.eval_snd]; dsimp [UniGNNLayer.toUniEGNNLayer]; rw [hvn]
  ext v; rw [UniEGNNLayer.eval_fst, hhE', Function.comp_apply, UniGNNLayer.eval_apply]
  change Sum.inl (L.φ₂ (hV v) ((edgeNbrMultiset H _ v).filterMap Sum.getLeft?)) = _
  congr 2; rw [edgeNbrMultiset_def, edgeNbrMultiset_def, Multiset.filterMap_map]
  exact congrFun (Multiset.filterMap_eq_map _) _

/-! ### `SUM` + `MEAN` specialization, LeakyReLU MLP layers, and multi-layer `UniEGNNNet` -/

/-- Arithmetic mean over a multiset in `ℝ^d`, defaulting to `0` on the empty multiset. -/
noncomputable def multisetMean {d : ℕ} (ms : Multiset (Fin d → ℝ)) : Fin d → ℝ :=
  if ms.card = 0 then 0 else ((ms.card : ℝ)⁻¹) • ms.sum

theorem multisetMean_def {d : ℕ} (ms : Multiset (Fin d → ℝ)) :
    multisetMean ms = if ms.card = 0 then 0 else ((ms.card : ℝ)⁻¹) • ms.sum := by
  unfold multisetMean; rfl

@[simp, grind =] theorem multisetMean_zero {d : ℕ} :
    multisetMean (0 : Multiset (Fin d → ℝ)) = 0 := by simp [multisetMean_def]

theorem card_smul_multisetMean_of_ne_zero {d : ℕ} {ms : Multiset (Fin d → ℝ)} (h : ms.card ≠ 0) :
    (ms.card : ℝ) • multisetMean ms = ms.sum := by
  rw [multisetMean_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h), one_smul]

/-- `UniEGNNLayer` on `ℝ^d` using `Multiset.sum` for hyperedges and `multisetMean` for vertices. -/
noncomputable def uniEGNNSumMeanLayer {d : ℕ}
    (φ_e φ_v : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) : UniEGNNLayer (Fin d → ℝ) :=
  ⟨Multiset.sum, φ_e, multisetMean, φ_v⟩

theorem uniEGNNSumMeanLayer_def {d : ℕ} (φ_e φ_v : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) :
    uniEGNNSumMeanLayer φ_e φ_v = ⟨Multiset.sum, φ_e, multisetMean, φ_v⟩ := by
  unfold uniEGNNSumMeanLayer; rfl

/-- Predicate specifying that a `UniEGNNLayer` uses `SUM` on hyperedges and `MEAN` on vertices. -/
def UniEGNNLayer.IsSumMean {d : ℕ} (L : UniEGNNLayer (Fin d → ℝ)) : Prop :=
  L.ψ_e = Multiset.sum ∧ L.ψ_v = multisetMean

@[simp, grind =] theorem UniEGNNLayer.isSumMean_iff {d : ℕ} {L : UniEGNNLayer (Fin d → ℝ)} :
    L.IsSumMean ↔ L.ψ_e = Multiset.sum ∧ L.ψ_v = multisetMean := Iff.rfl

theorem isSumMean_uniEGNNSumMeanLayer {d : ℕ}
    (φ_e φ_v : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) :
    (uniEGNNSumMeanLayer φ_e φ_v).IsSumMean := by
  rw [UniEGNNLayer.isSumMean_iff, uniEGNNSumMeanLayer_def]; exact ⟨rfl, rfl⟩

/-- Leaky rectified linear unit activation `leakyReLU slope x`. -/
noncomputable def leakyReLU (slope x : ℝ) : ℝ := if 0 ≤ x then x else slope * x

@[simp, grind =] theorem leakyReLU_apply (slope x : ℝ) :
    leakyReLU slope x = if 0 ≤ x then x else slope * x := by unfold leakyReLU; rfl

theorem continuous_leakyReLU (slope : ℝ) : Continuous (leakyReLU slope) := by
  have heq : leakyReLU slope = fun x ↦ max x 0 + slope * min x 0 := by
    ext x; by_cases hx : 0 ≤ x
    · simp [leakyReLU_apply, hx]
    · simp [leakyReLU_apply, hx, max_eq_right (le_of_not_ge hx), min_eq_left (le_of_not_ge hx)]
  rw [heq]
  exact (continuous_id.max continuous_const).add
    (continuous_const.mul (continuous_id.min continuous_const))

/-- Concrete `SUM`+`MEAN` `UniEGNNLayer` realized by `NeuralNetwork.ANN` on `Fin.append` inputs. -/
noncomputable def uniEGNNMLPLayer {d : ℕ} (act : ℝ → ℝ) (mlpE mlpV : NeuralNetwork.ANN)
    (hinE : mlpE.inDim = d + d) (houtE : mlpE.outDim = d)
    (hinV : mlpV.inDim = d + d) (houtV : mlpV.outDim = d) : UniEGNNLayer (Fin d → ℝ) :=
  uniEGNNSumMeanLayer
    (fun x y ↦ mlpE.realizeAt act hinE houtE (Fin.append x y))
    (fun x y ↦ mlpV.realizeAt act hinV houtV (Fin.append x y))

theorem isSumMean_uniEGNNMLPLayer {d : ℕ} (act : ℝ → ℝ) (mlpE mlpV : NeuralNetwork.ANN)
    (hinE : mlpE.inDim = d + d) (houtE : mlpE.outDim = d)
    (hinV : mlpV.inDim = d + d) (houtV : mlpV.outDim = d) :
    (uniEGNNMLPLayer act mlpE mlpV hinE houtE hinV houtV).IsSumMean :=
  isSumMean_uniEGNNSumMeanLayer _ _

/-- Multi-layer `UniEGNN` architecture with vertex/hyperedge encoders, layer list, and decoder. -/
structure UniEGNNNet (dInV dInE d dOut : ℕ) where
  /-- Initial vertex feature encoder into `ℝ^d`. -/
  encV : (Fin dInV → ℝ) → (Fin d → ℝ)
  /-- Initial hyperedge feature encoder into `ℝ^d`. -/
  encE : (Fin dInE → ℝ) → (Fin d → ℝ)
  /-- Finite stack of `UniEGNNLayer` half-convolutions. -/
  layers : List (UniEGNNLayer (Fin d → ℝ))
  /-- Vertex embedding readout decoder into `ℝ^dOut`. -/
  decV : (Fin d → ℝ) → (Fin dOut → ℝ)

namespace UniEGNNNet

/-- Predicate asserting that every layer in `net.layers` uses `SUM` and `MEAN` aggregations. -/
def IsSumMean {dInV dInE d dOut : ℕ} (net : UniEGNNNet dInV dInE d dOut) : Prop :=
  ∀ L ∈ net.layers, L.ψ_e = Multiset.sum ∧ L.ψ_v = multisetMean

@[simp, grind =] theorem isSumMean_iff {dInV dInE d dOut : ℕ} {net : UniEGNNNet dInV dInE d dOut} :
    net.IsSumMean ↔ ∀ L ∈ net.layers, L.ψ_e = Multiset.sum ∧ L.ψ_v = multisetMean := Iff.rfl

/-- End-to-end execution of `UniEGNNNet` on hypergraph `H` with initial features `(xV, xE)`. -/
noncomputable def run {V : Type*} [Fintype V] {dInV dInE d dOut : ℕ}
    (net : UniEGNNNet dInV dInE d dOut) (H : Hypergraph V)
    (xV : V → Fin dInV → ℝ) (xE : E(H) → Fin dInE → ℝ) : V → Fin dOut → ℝ :=
  fun v ↦ net.decV ((net.layers.foldl (fun st L ↦ L.eval H st) (net.encV ∘ xV, net.encE ∘ xE)).1 v)

@[simp, grind =] theorem run_apply {V : Type*} [Fintype V] {dInV dInE d dOut : ℕ}
    (net : UniEGNNNet dInV dInE d dOut) (H : Hypergraph V)
    (xV : V → Fin dInV → ℝ) (xE : E(H) → Fin dInE → ℝ) (v : V) : net.run H xV xE v =
      net.decV ((net.layers.foldl (fun st L ↦ L.eval H st)
        (net.encV ∘ xV, net.encE ∘ xE)).1 v) := by unfold run; rfl

theorem run_eq_of_hyperedgeNeighborhood_eq_empty {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {dInV dInE d dOut : ℕ} (net : UniEGNNNet dInV dInE d dOut)
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {xV₁ : V₁ → Fin dInV → ℝ} {xV₂ : V₂ → Fin dInV → ℝ}
    (xE₁ : E(H₁) → Fin dInE → ℝ) (xE₂ : E(H₂) → Fin dInE → ℝ) {v₁ : V₁} {v₂ : V₂}
    (hv₁ : hyperedgeNeighborhood H₁ v₁ = ∅) (hv₂ : hyperedgeNeighborhood H₂ v₂ = ∅)
    (hx : xV₁ v₁ = xV₂ v₂) : net.run H₁ xV₁ xE₁ v₁ = net.run H₂ xV₂ xE₂ v₂ := by
  have hfold : ∀ (ls : List (UniEGNNLayer (Fin d → ℝ)))
      (st₁ : (V₁ → Fin d → ℝ) × (E(H₁) → Fin d → ℝ))
      (st₂ : (V₂ → Fin d → ℝ) × (E(H₂) → Fin d → ℝ)), st₁.1 v₁ = st₂.1 v₂ →
        (ls.foldl (fun s L ↦ L.eval H₁ s) st₁).1 v₁ =
          (ls.foldl (fun s L ↦ L.eval H₂ s) st₂).1 v₂ := by
    intro ls; induction ls with
    | nil => exact fun _ _ h ↦ h
    | cons L _ ih =>
      exact fun _ _ h ↦ ih _ _ (L.eval_fst_eq_of_hyperedgeNeighborhood_eq_empty hv₁ hv₂ h)
  rw [run_apply, run_apply]
  exact congrArg net.decV (hfold net.layers _ _ (by simp [hx]))

theorem run_eq_of_eq_off_isolated {V : Type*} [Fintype V] {dInV dInE d dOut : ℕ}
    (net : UniEGNNNet dInV dInE d dOut) {H : Hypergraph V} {v₀ : V}
    (hv₀ : hyperedgeNeighborhood H v₀ = ∅) {xV₁ xV₂ : V → Fin dInV → ℝ}
    (hxV : ∀ u, u ≠ v₀ → xV₁ u = xV₂ u) (xE : E(H) → Fin dInE → ℝ) {w : V} (hw : w ≠ v₀) :
    net.run H xV₁ xE w = net.run H xV₂ xE w := by
  have hfold : ∀ (ls : List (UniEGNNLayer (Fin d → ℝ)))
      (st₁ st₂ : (V → Fin d → ℝ) × (E(H) → Fin d → ℝ)),
      (∀ u, u ≠ v₀ → st₁.1 u = st₂.1 u) → st₁.2 = st₂.2 →
        (∀ u, u ≠ v₀ → (ls.foldl (fun s L ↦ L.eval H s) st₁).1 u =
          (ls.foldl (fun s L ↦ L.eval H s) st₂).1 u) ∧
        (ls.foldl (fun s L ↦ L.eval H s) st₁).2 = (ls.foldl (fun s L ↦ L.eval H s) st₂).2 := by
    intro ls; induction ls with
    | nil => exact fun _ _ h1 h2 ↦ ⟨h1, h2⟩
    | cons L _ ih =>
      intro _ _ h1 h2; obtain ⟨h1', h2'⟩ := L.eval_eq_off_isolated hv₀ h1 h2; exact ih _ _ h1' h2'
  rw [run_apply, run_apply]
  exact congrArg net.decV ((hfold net.layers (net.encV ∘ xV₁, net.encE ∘ xE)
    (net.encV ∘ xV₂, net.encE ∘ xE) (fun u hu ↦ congrArg net.encV (hxV u hu)) rfl).1 w hw)

end UniEGNNNet

/-! ### Graph MPNNs and exact simulation of `UniEGNNNet` on `Hypergraph.leviGraph` -/

/-- Standard message-passing neural network layer on a simple graph. -/
structure MPNNLayer (D : Type*) where
  /-- Pairwise directed message function `(self, neighbor) ↦ message`. -/
  msg : D → D → D
  /-- Permutation-invariant neighbor message aggregation map. -/
  agg : Multiset D → D
  /-- Node state update map combining prior state and aggregated neighbor message. -/
  upd : D → D → D

/-- Evaluates one graph message-passing round on `G : SimpleGraph W` (`[Finite W]`). -/
noncomputable def MPNNLayer.eval {W D : Type*} [Finite W] (L : MPNNLayer D) (G : SimpleGraph W)
    (h : W → D) (w : W) : D := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  exact L.upd (h w)
    (L.agg ((Finset.univ.filter fun u ↦ G.Adj w u).val.map fun u ↦ L.msg (h w) (h u)))

@[simp, grind =] theorem MPNNLayer.eval_apply {W D : Type*} [Finite W] (L : MPNNLayer D)
    (G : SimpleGraph W) (h : W → D) (w : W) : L.eval G h w = by
      classical
      let _ : Fintype W := Fintype.ofFinite W
      exact L.upd (h w)
        (L.agg ((Finset.univ.filter fun u ↦ G.Adj w u).val.map fun u ↦ L.msg (h w) (h u))) := by
  unfold MPNNLayer.eval; rfl

/-- Multi-layer graph message-passing neural network with node encoder, layer list, and decoder. -/
structure MPNNNet (dIn d dOut : ℕ) where
  /-- Initial node feature encoder. -/
  enc : (Fin dIn → ℝ) → (Fin d → ℝ)
  /-- Finite stack of `MPNNLayer` message-passing rounds. -/
  layers : List (MPNNLayer (Fin d → ℝ))
  /-- Final node readout decoder. -/
  dec : (Fin d → ℝ) → (Fin dOut → ℝ)

/-- End-to-end execution of `MPNNNet` on `G : SimpleGraph W` with node inputs `x`. -/
noncomputable def MPNNNet.run {W : Type*} [Finite W] {dIn d dOut : ℕ} (net : MPNNNet dIn d dOut)
    (G : SimpleGraph W) (x : W → Fin dIn → ℝ) : W → Fin dOut → ℝ :=
  fun w ↦ net.dec ((net.layers.foldl (fun h L ↦ L.eval G h) (net.enc ∘ x)) w)

@[simp, grind =] theorem MPNNNet.run_apply {W : Type*} [Finite W] {dIn d dOut : ℕ}
    (net : MPNNNet dIn d dOut) (G : SimpleGraph W) (x : W → Fin dIn → ℝ) (w : W) :
    net.run G x w = net.dec ((net.layers.foldl (fun h L ↦ L.eval G h) (net.enc ∘ x)) w) := by
  unfold MPNNNet.run; rfl

/-- Side-tagged initial node features on `H.leviGraph` (`0` tag on `V(H)`, `1` tag on `E(H)`). -/
def leviInitFeat {V : Type*} (H : Hypergraph V) {dInV dInE : ℕ}
    (xV : V → Fin dInV → ℝ) (xE : E(H) → Fin dInE → ℝ) :
    V(H) ⊕ E(H) → Fin (max dInV dInE + 1) → ℝ
  | Sum.inl v => Fin.cons 0 fun i ↦ if h : (i : ℕ) < dInV then xV (v : V) ⟨i, h⟩ else 0
  | Sum.inr e => Fin.cons 1 fun i ↦ if h : (i : ℕ) < dInE then xE e ⟨i, h⟩ else 0

@[simp, grind =] theorem leviInitFeat_inl {V : Type*} (H : Hypergraph V) {dInV dInE : ℕ}
    (xV : V → Fin dInV → ℝ) (xE : E(H) → Fin dInE → ℝ) (v : V(H)) :
    leviInitFeat H xV xE (Sum.inl v) =
      Fin.cons 0 (fun i ↦ if h : (i : ℕ) < dInV then xV (v : V) ⟨i, h⟩ else 0) := by
  unfold leviInitFeat; rfl

@[simp, grind =] theorem leviInitFeat_inr {V : Type*} (H : Hypergraph V) {dInV dInE : ℕ}
    (xV : V → Fin dInV → ℝ) (xE : E(H) → Fin dInE → ℝ) (e : E(H)) :
    leviInitFeat H xV xE (Sum.inr e) =
      Fin.cons 1 (fun i ↦ if h : (i : ℕ) < dInE then xE e ⟨i, h⟩ else 0) := by
  unfold leviInitFeat; rfl

private noncomputable def leviStepE {d : ℕ} (L : UniEGNNLayer (Fin d → ℝ)) :
    MPNNLayer (Fin (d + 1) → ℝ) :=
  ⟨fun _ u ↦ u, fun ms ↦ Fin.cons 0 (L.ψ_e (ms.map Fin.tail)),
    fun self m ↦ if self 0 = 0 then self else Fin.cons 1 (L.φ_e (Fin.tail self) (Fin.tail m))⟩

private noncomputable def leviStepV {d : ℕ} (L : UniEGNNLayer (Fin d → ℝ)) :
    MPNNLayer (Fin (d + 1) → ℝ) :=
  ⟨fun _ u ↦ u, fun ms ↦ Fin.cons 0 (L.ψ_v (ms.map Fin.tail)),
    fun self m ↦ if self 0 = 0 then Fin.cons 0 (L.φ_v (Fin.tail self) (Fin.tail m)) else self⟩

private theorem eval_leviStep_pair {V : Type*} [Fintype V] {d : ℕ} (L : UniEGNNLayer (Fin d → ℝ))
    (H : Hypergraph V) (st : (V → Fin d → ℝ) × (E(H) → Fin d → ℝ))
    {h : V(H) ⊕ E(H) → Fin (d + 1) → ℝ}
    (hV : ∀ v : V(H), h (Sum.inl v) = Fin.cons 0 (st.1 (v : V)))
    (hE : ∀ e : E(H), h (Sum.inr e) = Fin.cons 1 (st.2 e)) :
    (∀ v : V(H),
      (leviStepV L).eval H.leviGraph ((leviStepE L).eval H.leviGraph h) (Sum.inl v) =
        Fin.cons 0 ((L.eval H st).1 (v : V))) ∧
    ∀ e : E(H),
      (leviStepV L).eval H.leviGraph ((leviStepE L).eval H.leviGraph h) (Sum.inr e) =
        Fin.cons 1 ((L.eval H st).2 e) := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype (V(H) ⊕ E(H)) := Fintype.ofFinite (V(H) ⊕ E(H))
  set h₁ := (leviStepE L).eval H.leviGraph h
  have hh₁_inl : ∀ v : V(H), h₁ (Sum.inl v) = Fin.cons 0 (st.1 (v : V)) := fun v ↦ by
    simp [h₁, leviStepE, hV v]
  have hh₁_inr : ∀ e : E(H), h₁ (Sum.inr e) = Fin.cons 1 ((L.eval H st).2 e) := fun e ↦ by
    have hms : ((Finset.univ.filter fun u : V(H) ⊕ E(H) ↦
        H.leviGraph.Adj (Sum.inr e) u).val.map fun x ↦ Fin.tail (h x)) =
          vertexNbrMultiset H st.1 (e : Set V) := by
      rw [vertexNbrMultiset_def, vertexNeighborhood_eq_self e.2]
      let S : Finset V(H) := Finset.univ.filter fun v : V(H) ↦ (v : V) ∈ (e : Set V)
      have hL : (Finset.univ.filter fun w : V(H) ⊕ E(H) ↦ H.leviGraph.Adj (Sum.inr e) w) =
          S.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext w; cases w <;> simp [S]
      have hR : (Finset.univ.filter fun u : V ↦ u ∈ (e : Set V)) =
          S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, S]
        exact ⟨fun hu ↦ ⟨u, H.mem_vertexSet_of_mem_edgeSet e.2 hu, hu, rfl⟩,
          fun ⟨_, _, hu, h⟩ ↦ h ▸ hu⟩
      rw [hL, hR, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun v _ ↦ by simp [hV v]
    change (leviStepE L).eval H.leviGraph h (Sum.inr e) = _; rw [MPNNLayer.eval_apply]
    simp only [leviStepE, hE e, Fin.cons_zero, one_ne_zero, ↓reduceIte, Fin.tail_cons,
      Multiset.map_map, Function.comp_def, UniEGNNLayer.eval_snd, hms]
  refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · have hmsV : ((Finset.univ.filter fun u : V(H) ⊕ E(H) ↦
        H.leviGraph.Adj (Sum.inl v) u).val.map fun x ↦ Fin.tail (h₁ x)) =
          edgeNbrMultiset H (L.eval H st).2 (v : V) := by
      rw [edgeNbrMultiset_def]
      have hf_eq : (Finset.univ.filter fun u : V(H) ⊕ E(H) ↦ H.leviGraph.Adj (Sum.inl v) u) =
          (Finset.univ.filter fun e : E(H) ↦
            (e : Set V) ∈ hyperedgeNeighborhood H (v : V)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext w; cases w <;> simp [mem_hyperedgeNeighborhood_iff]
      rw [hf_eq, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun e _ ↦ by simp [hh₁_inr e]
    change (leviStepV L).eval H.leviGraph h₁ (Sum.inl v) = _; rw [MPNNLayer.eval_apply]
    simp only [leviStepV, hh₁_inl v, Fin.cons_zero, ↓reduceIte, Fin.tail_cons,
      Multiset.map_map, Function.comp_def, UniEGNNLayer.eval_fst, hmsV]
  · rw [MPNNLayer.eval_apply]; simp [leviStepV, hh₁_inr e]

/-- Star-expansion simulation: every `UniEGNNNet` of depth `L` is reproduced identically on vertex
nodes by a standard graph `MPNNNet` of depth `2 * L` on `H.leviGraph`. -/
theorem exists_leviGraph_mpnnNet_eq_uniEGNNNet {dInV dInE d dOut : ℕ}
    (net : UniEGNNNet dInV dInE d dOut) :
    ∃ mpnn : MPNNNet (max dInV dInE + 1) (d + 1) dOut,
      mpnn.layers.length = 2 * net.layers.length ∧
      ∀ {V : Type*} [Fintype V] (H : Hypergraph V)
        (xV : V → Fin dInV → ℝ) (xE : E(H) → Fin dInE → ℝ) (v : V) (hv : v ∈ V(H)),
        mpnn.run H.leviGraph (leviInitFeat H xV xE) (Sum.inl ⟨v, hv⟩) = net.run H xV xE v := by
  let enc : (Fin (max dInV dInE + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun z ↦
    if z 0 = 0 then
      Fin.cons 0 (net.encV fun i ↦ Fin.tail z ⟨i, Nat.lt_of_lt_of_le i.2 (le_max_left _ _)⟩)
    else
      Fin.cons 1 (net.encE fun i ↦ Fin.tail z ⟨i, Nat.lt_of_lt_of_le i.2 (le_max_right _ _)⟩)
  let mkPairs : List (UniEGNNLayer (Fin d → ℝ)) → List (MPNNLayer (Fin (d + 1) → ℝ)) :=
    List.flatMap fun L ↦ [leviStepE L, leviStepV L]
  refine ⟨⟨enc, mkPairs net.layers, fun z ↦ net.decV (Fin.tail z)⟩, ?_, ?_⟩
  · induction net.layers with | nil => rfl | cons _ _ ih => simp [mkPairs] at ih ⊢; omega
  · intro V _ H xV xE v hv; rw [MPNNNet.run_apply, UniEGNNNet.run_apply]
    have hInitV : ∀ u : V(H), (enc ∘ leviInitFeat H xV xE) (Sum.inl u) =
        Fin.cons 0 ((net.encV ∘ xV) (u : V)) := fun u ↦ by
      simp only [Function.comp_apply, leviInitFeat_inl, enc, Fin.cons_zero, ↓reduceIte,
        Fin.tail_cons]
      congr 2; ext i; exact dite_eq_left_of_eq_true (eq_true i.2)
    have hInitE : ∀ e : E(H), (enc ∘ leviInitFeat H xV xE) (Sum.inr e) =
        Fin.cons 1 ((net.encE ∘ xE) e) := fun e ↦ by
      simp only [Function.comp_apply, leviInitFeat_inr, enc, Fin.cons_zero, one_ne_zero,
        ↓reduceIte, Fin.tail_cons]
      congr 2; ext i; exact dite_eq_left_of_eq_true (eq_true i.2)
    suffices ∀ (ls : List (UniEGNNLayer (Fin d → ℝ)))
        (st : (V → Fin d → ℝ) × (E(H) → Fin d → ℝ)) (h : V(H) ⊕ E(H) → Fin (d + 1) → ℝ),
        (∀ u : V(H), h (Sum.inl u) = Fin.cons 0 (st.1 (u : V))) →
        (∀ e : E(H), h (Sum.inr e) = Fin.cons 1 (st.2 e)) →
        (∀ u : V(H), ((mkPairs ls).foldl (fun s M ↦ M.eval H.leviGraph s) h) (Sum.inl u) =
          Fin.cons 0 ((ls.foldl (fun s L ↦ L.eval H s) st).1 (u : V))) ∧
        (∀ e : E(H), ((mkPairs ls).foldl (fun s M ↦ M.eval H.leviGraph s) h) (Sum.inr e) =
          Fin.cons 1 ((ls.foldl (fun s L ↦ L.eval H s) st).2 e)) by
      simp [(this net.layers (net.encV ∘ xV, net.encE ∘ xE) _ hInitV hInitE).1 ⟨v, hv⟩]
    intro ls; induction ls with
    | nil => exact fun _ _ hV hE ↦ ⟨hV, hE⟩
    | cons L _ ih =>
      intro st h hV hE
      simp only [mkPairs, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
      obtain ⟨hV', hE'⟩ := eval_leviStep_pair L H st hV hE; exact ih (L.eval H st) _ hV' hE'

end Papers.arxiv_2410_03720
