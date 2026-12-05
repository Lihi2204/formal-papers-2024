module

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Geometry.Convex.SimplexCovering
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Foundational Definitions for Tree-Directed Topic Models

Core definitions and API lemmas for tree-directed latent variable topic models (`arXiv:2408.14327`):
DRTs (`IsDRT`, `DRT`, `HasGeTwoChildren`), parameters (`IsTopicMap`, `TopicMap`,
`FixedTreeParam`, `ModelParam`), polytopes and probability laws (`componentPolytope`,
`mixingMeasure`, `modelDocPMF`, `modelDocMeasure`, `corpusMeasure`), topic hierarchies and metrics
(`inducedTopicTree`, `IdenticalTopicHierarchy`, `ApproxTopicHierarchy`, `augTreeHausdorff`,
`treeHausdorff`, `unionHausdorff`, `matchedL2Dist`, `statTV`, `statHellinger`), and regularity
assumptions (`AssumpA1`–`AssumpC2`, `HasNonObtuseCorner`, `MinTopicSep`).

## Source correspondence
- `body.tex` and `appendix.tex`: Definitions 2.1–2.2, 3.1, 4.1–4.3, 5.1–5.2; Assumptions
  (A1), (A2), (A1'), (B1), (B2), (C1), (C2); Equations (1)–(2); Sections 6.1, A.1.
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal

/-! ### 1. Directed Rooted Trees and Maximal Paths -/

section DRT
variable {V : Type*}

/-- A digraph `T` is a directed rooted tree (DRT) if it is an out-forest with a unique source. -/
def IsDRT (T : Digraph V) : Prop := T.IsOutForest ∧ ∃! r : V, T.IsSource r
@[simp, grind =] theorem isDRT_iff {T : Digraph V} :
    IsDRT T ↔ T.IsOutForest ∧ ∃! r : V, T.IsSource r := by rfl

/-- A directed rooted tree (DRT) on vertex type `V`. -/
@[ext] structure DRT (V : Type*) where
  /-- The underlying directed graph. -/
  digraph : Digraph V
  /-- Proof that `digraph` is a directed rooted tree. -/
  isDRT : IsDRT digraph
theorem DRT.isOutForest (T : DRT V) : T.digraph.IsOutForest := T.isDRT.1
theorem DRT.existsUnique_root (T : DRT V) : ∃! r : V, T.digraph.IsSource r := T.isDRT.2
theorem DRT.nonempty (T : DRT V) : Nonempty V := ⟨T.existsUnique_root.choose⟩

/-- The unique root vertex of a DRT `T`. -/
noncomputable def DRT.root (T : DRT V) : V := T.existsUnique_root.choose
theorem DRT.root_def (T : DRT V) : T.root = T.existsUnique_root.choose := by rfl
theorem DRT.isSource_root (T : DRT V) : T.digraph.IsSource T.root :=
  T.existsUnique_root.choose_spec.1
theorem DRT.eq_root_of_isSource (T : DRT V) {r : V} (hr : T.digraph.IsSource r) : r = T.root :=
  T.existsUnique_root.choose_spec.2 r hr
@[simp] theorem DRT.isSource_iff_eq_root (T : DRT V) {r : V} :
    T.digraph.IsSource r ↔ r = T.root := ⟨T.eq_root_of_isSource, fun h ↦ h ▸ T.isSource_root⟩

/-- Subtype of leaf (sink) vertices of a DRT `T`. -/
abbrev DRT.Leaf (T : DRT V) : Type _ := {v : V // T.digraph.IsSink v}
/-- Isomorphism of DRTs as an isomorphism of underlying digraphs. -/
abbrev DRT.Iso {W : Type*} (T : DRT V) (T' : DRT W) : Type _ := T.digraph.Iso T'.digraph
theorem DRT.Iso.map_root {W : Type*} {T : DRT V} {T' : DRT W} (φ : T.Iso T') :
    φ T.root = T'.root := T'.eq_root_of_isSource (φ.isSource_iff.mpr T.isSource_root)

/-- Bijection on leaf subtypes induced by a DRT isomorphism. -/
def DRT.Iso.leafEquiv {W : Type*} {T : DRT V} {T' : DRT W} (φ : T.Iso T') : T.Leaf ≃ T'.Leaf where
  toFun l := ⟨φ l.1, φ.isSink_iff.mpr l.2⟩
  invFun l' := ⟨φ.symm l'.1, φ.isSink_iff.mp (by simpa using l'.2)⟩
  left_inv l := Subtype.ext (φ.symm_apply_apply l.1)
  right_inv l' := Subtype.ext (φ.apply_symm_apply l'.1)
@[simp] theorem DRT.Iso.leafEquiv_apply_coe {W : Type*} {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') (l : T.Leaf) : (φ.leafEquiv l : W) = φ l.1 := by rfl
@[simp] theorem DRT.Iso.leafEquiv_symm_apply_coe {W : Type*} {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') (l' : T'.Leaf) : (φ.leafEquiv.symm l' : V) = φ.symm l'.1 := by rfl

/-- Set of leaf vertices of a DRT `T`. -/
def DRT.leafVertices (T : DRT V) : Set V := T.digraph.leafSet
theorem DRT.leafVertices_def (T : DRT V) : T.leafVertices = T.digraph.leafSet := by rfl
@[simp, grind =] theorem DRT.mem_leafVertices_iff (T : DRT V) {v : V} :
    v ∈ T.leafVertices ↔ T.digraph.IsSink v := by rfl

section FiniteDRT
variable [Finite V]
theorem DRT.root_reflTransGen (T : DRT V) (v : V) :
    Relation.ReflTransGen T.digraph.Adj T.root v := by
  obtain ⟨r, ⟨hr, hrv⟩, -⟩ := T.isOutForest.existsUnique_root_reflTransGen v
  rwa [T.eq_root_of_isSource hr] at hrv
theorem DRT.leaf_nonempty (T : DRT V) : Nonempty T.Leaf := by
  obtain ⟨r⟩ := T.nonempty; obtain ⟨l, hl, -⟩ := T.isOutForest.exists_isSink_reflTransGen r
  exact ⟨⟨l, hl⟩⟩

/-- Finite set of all leaf subtypes of a finite DRT `T`. -/
noncomputable def DRT.leafFinset (T : DRT V) : Finset T.Leaf :=
  (Set.toFinite (Set.univ : Set T.Leaf)).toFinset
theorem DRT.leafFinset_def (T : DRT V) :
    T.leafFinset = (Set.toFinite (Set.univ : Set T.Leaf)).toFinset := by rfl
@[simp] theorem DRT.mem_leafFinset (T : DRT V) (l : T.Leaf) : l ∈ T.leafFinset := by
  rw [DRT.leafFinset_def, Set.Finite.mem_toFinset]; exact Set.mem_univ l

/-- Unique directed walk from `T.root` to `v` in a finite DRT `T`. -/
noncomputable def DRT.pathWalk (T : DRT V) (v : V) : TauCeti.ArrowWalk T.digraph.AdjHom T.root v :=
  Classical.choice (Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (T.root_reflTransGen v))
theorem DRT.pathWalk_def (T : DRT V) (v : V) : T.pathWalk v = Classical.choice
    (Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (T.root_reflTransGen v)) := by rfl

/-- Ordered list of vertices on the unique root-to-`v` walk in `T`. -/
noncomputable def DRT.pathVertexList (T : DRT V) (v : V) : List V := (T.pathWalk v).vertices
theorem DRT.pathVertexList_def (T : DRT V) (v : V) :
    T.pathVertexList v = (T.pathWalk v).vertices := by rfl
theorem DRT.self_mem_pathVertexList (T : DRT V) (v : V) : v ∈ T.pathVertexList v :=
  @Quiver.Path.end_mem_vertices V ⟨T.digraph.AdjHom⟩ T.root v (T.pathWalk v)

/-- Finset of vertices on the unique root-to-`v` walk in `T`. -/
noncomputable def DRT.pathVertexFinset (T : DRT V) (v : V) : Finset V :=
  (Set.toFinite {u | u ∈ T.pathVertexList v}).toFinset
theorem DRT.pathVertexFinset_def (T : DRT V) (v : V) :
    T.pathVertexFinset v = (Set.toFinite {u | u ∈ T.pathVertexList v}).toFinset := by rfl
@[simp] theorem DRT.mem_pathVertexFinset_iff (T : DRT V) {v u : V} :
    u ∈ T.pathVertexFinset v ↔ u ∈ T.pathVertexList v := by
  rw [DRT.pathVertexFinset_def, Set.Finite.mem_toFinset]; rfl

/-- Set of all maximal (root-to-leaf) vertex lists of `T`. -/
noncomputable def DRT.paths (T : DRT V) : Set (List V) :=
  Set.range fun l : T.Leaf ↦ T.pathVertexList l.1
theorem DRT.paths_def (T : DRT V) :
    T.paths = Set.range fun l : T.Leaf ↦ T.pathVertexList l.1 := by rfl
@[simp] theorem DRT.mem_paths_iff (T : DRT V) {p : List V} :
    p ∈ T.paths ↔ ∃ l : T.Leaf, T.pathVertexList l.1 = p := by rfl

/-- Number of vertices on the unique root-to-`v` path in `T`. -/
noncomputable def DRT.pathLength (T : DRT V) (v : V) : ℕ := (T.pathVertexList v).length
theorem DRT.pathLength_def (T : DRT V) (v : V) :
    T.pathLength v = (T.pathVertexList v).length := by rfl
theorem DRT.pathLength_pos (T : DRT V) (v : V) : 0 < T.pathLength v :=
  List.length_pos_iff.mpr (List.ne_nil_of_mem (T.self_mem_pathVertexList v))

/-- The `j`-th vertex on the unique root-to-`v` path in `T`. -/
noncomputable def DRT.pathVertex (T : DRT V) (v : V) (j : Fin (T.pathLength v)) : V :=
  (T.pathVertexList v)[j.1]'(T.pathLength_def v ▸ j.isLt)
theorem DRT.pathVertex_def (T : DRT V) (v : V) (j : Fin (T.pathLength v)) :
    T.pathVertex v j = (T.pathVertexList v)[j.1]'(T.pathLength_def v ▸ j.isLt) := by rfl
theorem DRT.pathVertex_mem (T : DRT V) (v : V) (j : Fin (T.pathLength v)) :
    T.pathVertex v j ∈ T.pathVertexList v := List.getElem_mem _
theorem DRT.range_pathVertex (T : DRT V) (v : V) :
    Set.range (T.pathVertex v) = {u | u ∈ T.pathVertexList v} := by
  ext u; refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ T.pathVertex_mem v j, fun hu ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu; exact ⟨⟨i, T.pathLength_def v ▸ hi⟩, rfl⟩

/-- Multiset of maximal path lengths across all leaves of `T`. -/
noncomputable def DRT.depthMultiset (T : DRT V) : Multiset ℕ :=
  T.leafFinset.val.map fun l ↦ T.pathLength l.1
theorem DRT.depthMultiset_def (T : DRT V) :
    T.depthMultiset = T.leafFinset.val.map fun l ↦ T.pathLength l.1 := by rfl

/-- Predicate asserting that every maximal path of `T` has length `J`. -/
def DRT.HasUniformDepth (T : DRT V) (J : ℕ) : Prop := ∀ l : T.Leaf, T.pathLength l.1 = J
@[simp, grind =] theorem DRT.hasUniformDepth_iff {T : DRT V} {J : ℕ} :
    T.HasUniformDepth J ↔ ∀ l : T.Leaf, T.pathLength l.1 = J := by rfl
theorem DRT.HasUniformDepth.eq {T : DRT V} {J : ℕ} (hJ : T.HasUniformDepth J) (l : T.Leaf) :
    T.pathLength l.1 = J := hJ l
end FiniteDRT

/-- Predicate asserting that a finite DRT `T` has size `(I, J, K)`. -/
def DRT.HasSize [Fintype V] (T : DRT V) (I : ℕ) (J : Multiset ℕ) (K : ℕ) : Prop :=
  T.digraph.leafCount = I ∧ T.depthMultiset = J ∧ Fintype.card V = K
@[simp, grind =] theorem DRT.hasSize_iff [Fintype V] {T : DRT V} {I : ℕ} {J : Multiset ℕ}
    {K : ℕ} :
    T.HasSize I J K ↔ T.digraph.leafCount = I ∧ T.depthMultiset = J ∧ Fintype.card V = K := by rfl

/-- Condition from Lemma 2.1: every non-leaf vertex of `T` has at least two children. -/
def HasGeTwoChildren (T : Digraph V) : Prop :=
  ∀ v : V, ¬ T.IsSink v → 2 ≤ (T.outNeighborSet v).ncard
@[simp, grind =] theorem hasGeTwoChildren_iff {T : Digraph V} :
    HasGeTwoChildren T ↔ ∀ v : V, ¬ T.IsSink v → 2 ≤ (T.outNeighborSet v).ncard := by rfl
end DRT

/-! ### 2. Topic Maps and Parameter Spaces -/

section Parameters
/-- Predicate asserting `ρ` embeds `K` nodes injectively into `Metric.euclideanStdSimplex V`. -/
def IsTopicMap {K V : ℕ} (ρ : Fin K → EuclideanSpace ℝ (Fin V)) : Prop :=
  Function.Injective ρ ∧ ∀ k : Fin K, ρ k ∈ Metric.euclideanStdSimplex V
@[simp, grind =] theorem isTopicMap_iff {K V : ℕ} {ρ : Fin K → EuclideanSpace ℝ (Fin V)} :
    IsTopicMap ρ ↔ Function.Injective ρ ∧ ∀ k : Fin K, ρ k ∈ Metric.euclideanStdSimplex V := by rfl

/-- An injective topic map from `Fin K` into the vocabulary probability simplex. -/
@[ext] structure TopicMap (K V : ℕ) where
  /-- Topic distributions indexed by tree vertices. -/
  toFun : Fin K → EuclideanSpace ℝ (Fin V)
  /-- Distinct vertices map to distinct topic distributions. -/
  injective : Function.Injective toFun
  /-- Each topic lies in the vocabulary probability simplex. -/
  mem_simplex : ∀ k : Fin K, toFun k ∈ Metric.euclideanStdSimplex V

/-- Coercion of a `TopicMap` to its underlying function. -/
instance instCoeFunTopicMap (K V : ℕ) :
    CoeFun (TopicMap K V) (fun _ ↦ Fin K → EuclideanSpace ℝ (Fin V)) where coe := TopicMap.toFun
@[simp] theorem TopicMap.coe_mk {K V : ℕ} (f : Fin K → EuclideanSpace ℝ (Fin V))
    (hi : Function.Injective f) (hm : ∀ k, f k ∈ Metric.euclideanStdSimplex V) (k : Fin K) :
    (⟨f, hi, hm⟩ : TopicMap K V) k = f k := by rfl
theorem TopicMap.coe_injective {K V : ℕ} (ρ : TopicMap K V) : Function.Injective (fun k ↦ ρ k) :=
  ρ.injective
theorem TopicMap.coe_mem_simplex {K V : ℕ} (ρ : TopicMap K V) (k : Fin K) :
    ρ k ∈ Metric.euclideanStdSimplex V := ρ.mem_simplex k
theorem TopicMap.ext_apply {K V : ℕ} {ρ₁ ρ₂ : TopicMap K V} (h : ∀ k, ρ₁ k = ρ₂ k) : ρ₁ = ρ₂ :=
  TopicMap.ext (funext h)
theorem TopicMap.isTopicMap {K V : ℕ} (ρ : TopicMap K V) : IsTopicMap (fun k ↦ ρ k) :=
  ⟨ρ.injective, ρ.mem_simplex⟩

/-- Parameter space `Ω(𝒯)` of topic maps and path probabilities on a fixed DRT `T`. -/
@[ext] structure FixedTreeParam {K : ℕ} (T : DRT (Fin K)) (V : ℕ) where
  /-- Topic map embedding the nodes of `T` into the vocabulary simplex. -/
  topicMap : TopicMap K V
  /-- Probability distribution over maximal paths (leaves) of `T`. -/
  pathProb : Convexity.StdSimplex ℝ T.Leaf

/-- Full parameter space `Ω(I)` with variable DRT of `I` leaves and vocabulary size `V`. -/
structure ModelParam (I V : ℕ) where
  /-- Number of nodes `K` in the underlying DRT. -/
  numNodes : ℕ
  /-- Underlying DRT on `Fin numNodes`. -/
  tree : DRT (Fin numNodes)
  /-- Leaf count equals `I`. -/
  leafCount_eq : tree.digraph.leafCount = I
  /-- Topic map on `tree`. -/
  topicMap : TopicMap numNodes V
  /-- Path-probability vector indexed by leaves of `tree`. -/
  pathProb : Convexity.StdSimplex ℝ tree.Leaf

/-- View a `ModelParam I V` as a `FixedTreeParam` on its underlying DRT. -/
def ModelParam.toFixedTreeParam {I V : ℕ} (ω : ModelParam I V) : FixedTreeParam ω.tree V :=
  ⟨ω.topicMap, ω.pathProb⟩
@[simp] theorem ModelParam.toFixedTreeParam_topicMap {I V : ℕ} (ω : ModelParam I V) :
    ω.toFixedTreeParam.topicMap = ω.topicMap := by rfl
@[simp] theorem ModelParam.toFixedTreeParam_pathProb {I V : ℕ} (ω : ModelParam I V) :
    ω.toFixedTreeParam.pathProb = ω.pathProb := by rfl

/-- Embed a `FixedTreeParam T V` into `ModelParam T.digraph.leafCount V`. -/
def FixedTreeParam.toModelParam {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V) :
    ModelParam T.digraph.leafCount V := ⟨K, T, rfl, ω.topicMap, ω.pathProb⟩
theorem FixedTreeParam.toModelParam_def {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V) :
    ω.toModelParam = ⟨K, T, rfl, ω.topicMap, ω.pathProb⟩ := by rfl
end Parameters

/-! ### 3. Component Polytopes, Mixing Measures, and Document Distributions -/

section ModelMeasures
/-- Set of topic vectors along the unique root-to-leaf path ending at `l`. -/
noncomputable def componentVertices {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) : Set (EuclideanSpace ℝ (Fin V)) :=
  Set.range fun j : Fin (T.pathLength l.1) ↦ ρ (T.pathVertex l.1 j)
theorem componentVertices_def {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    componentVertices T ρ l =
      Set.range fun j : Fin (T.pathLength l.1) ↦ ρ (T.pathVertex l.1 j) := by rfl
@[simp] theorem mem_componentVertices_iff {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {θ : EuclideanSpace ℝ (Fin V)} :
    θ ∈ componentVertices T ρ l ↔ ∃ u ∈ T.pathVertexList l.1, ρ u = θ := by
  rw [componentVertices_def]; constructor
  · rintro ⟨j, rfl⟩; exact ⟨T.pathVertex l.1 j, T.pathVertex_mem l.1 j, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hur : u ∈ Set.range (T.pathVertex l.1) := by rwa [T.range_pathVertex]
    obtain ⟨j, rfl⟩ := hur; exact ⟨j, rfl⟩
theorem componentVertices_nonempty {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    (componentVertices T ρ l).Nonempty :=
  have : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
  Set.range_nonempty _
theorem componentVertices_finite {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    (componentVertices T ρ l).Finite := Set.finite_range _
theorem componentVertices_subset_simplex {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) : componentVertices T ρ l ⊆ Metric.euclideanStdSimplex V := by
  rintro _ ⟨j, rfl⟩; exact ρ.mem_simplex _

/-- Component topic polytope `S_l = conv(ρ(φ_l))` associated to leaf `l`. -/
noncomputable def componentPolytope {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) : Set (EuclideanSpace ℝ (Fin V)) := convexHull ℝ (componentVertices T ρ l)
theorem componentPolytope_def {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    componentPolytope T ρ l = convexHull ℝ (componentVertices T ρ l) := by rfl
theorem isPolytope_componentPolytope {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    Convex.IsPolytope (componentPolytope T ρ l) :=
  ⟨(componentVertices_finite T ρ l).toFinset, by simp [componentPolytope_def]⟩
theorem componentPolytope_nonempty {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    (componentPolytope T ρ l).Nonempty := (componentVertices_nonempty T ρ l).convexHull
theorem convex_componentPolytope {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    Convex ℝ (componentPolytope T ρ l) := convex_convexHull ℝ _
theorem isCompact_componentPolytope {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    IsCompact (componentPolytope T ρ l) := (isPolytope_componentPolytope T ρ l).isCompact
theorem componentPolytope_subset_simplex {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) : componentPolytope T ρ l ⊆ Metric.euclideanStdSimplex V :=
  convexHull_min (componentVertices_subset_simplex T ρ l) (Metric.convex_euclideanStdSimplex V)

/-- Union of all component topic polytopes across leaves of `T`. -/
noncomputable def unionTopicPolytopes {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    Set (EuclideanSpace ℝ (Fin V)) := ⋃ l : T.Leaf, componentPolytope T ρ l
theorem unionTopicPolytopes_def {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    unionTopicPolytopes T ρ = ⋃ l : T.Leaf, componentPolytope T ρ l := by rfl
@[simp] theorem mem_unionTopicPolytopes_iff {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    {η : EuclideanSpace ℝ (Fin V)} :
    η ∈ unionTopicPolytopes T ρ ↔ ∃ l : T.Leaf, η ∈ componentPolytope T ρ l := by
  rw [unionTopicPolytopes_def, Set.mem_iUnion]
theorem isCompact_unionTopicPolytopes {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    IsCompact (unionTopicPolytopes T ρ) :=
  isCompact_iUnion fun l ↦ isCompact_componentPolytope T ρ l
theorem unionTopicPolytopes_subset_simplex {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    unionTopicPolytopes T ρ ⊆ Metric.euclideanStdSimplex V := by
  rintro η hη; obtain ⟨l, hl⟩ := (mem_unionTopicPolytopes_iff T ρ).mp hη
  exact componentPolytope_subset_simplex T ρ l hl

/-- Continuous linear map `L_l(β) = ∑ j, β_j • ρ(v_{l,j})` for leaf `l`. -/
noncomputable def componentLinearMap {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) :
    EuclideanSpace ℝ (Fin (T.pathLength l.1)) →L[ℝ] EuclideanSpace ℝ (Fin V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β ↦ ∑ j : Fin (T.pathLength l.1), β j • ρ (T.pathVertex l.1 j)
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
@[simp] theorem componentLinearMap_apply {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) :
    componentLinearMap T ρ l β = ∑ j : Fin (T.pathLength l.1), β j • ρ (T.pathVertex l.1 j) := by
  rfl
theorem componentLinearMap_mem_polytope_of_mem_simplex {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) {β : EuclideanSpace ℝ (Fin (T.pathLength l.1))}
    (hβ : β ∈ Metric.euclideanStdSimplex (T.pathLength l.1)) :
    componentLinearMap T ρ l β ∈ componentPolytope T ρ l := by
  rw [Metric.mem_euclideanStdSimplex_iff] at hβ
  rw [componentLinearMap_apply, componentPolytope_def]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hβ.1 j) hβ.2 fun j _ ↦
    subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Component mixing measure `G_l = (Dir_{J_l}(α))_# L_l` supported on `componentPolytope T ρ l`.
-/
noncomputable def componentMixingMeasure {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (α : ℝ) : Measure (EuclideanSpace ℝ (Fin V)) :=
  (TauCeti.Probability.dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α)).map
    (componentLinearMap T ρ l)
theorem componentMixingMeasure_def {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf)
    (α : ℝ) :
    componentMixingMeasure T ρ l α =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α)).map
        (componentLinearMap T ρ l) := by rfl
theorem isProbabilityMeasure_componentMixingMeasure {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {α : ℝ} (hα : 0 < α) : IsProbabilityMeasure (componentMixingMeasure T ρ l α) := by
  have : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
  have := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (ι := Fin (T.pathLength l.1)) fun _ ↦ hα
  rw [componentMixingMeasure_def]; infer_instance
theorem isFiniteMeasure_componentMixingMeasure {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (α : ℝ) : IsFiniteMeasure (componentMixingMeasure T ρ l α) := by
  by_cases hα : 0 < α
  · have := isProbabilityMeasure_componentMixingMeasure T ρ l hα; infer_instance
  · rw [componentMixingMeasure_def, TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid]
    · rw [Measure.map_zero]; infer_instance
    · rintro ⟨_, hpos⟩; exact hα (hpos ⟨0, T.pathLength_pos l.1⟩)
theorem ae_mem_componentPolytope_componentMixingMeasure {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) (α : ℝ) :
    ∀ᵐ η ∂(componentMixingMeasure T ρ l α), η ∈ componentPolytope T ρ l := by
  rw [componentMixingMeasure_def, ae_map_iff (componentLinearMap T ρ l).continuous.aemeasurable]
  · filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure
      (a := fun _ : Fin (T.pathLength l.1) ↦ α)] with β ⟨p, hp⟩
    exact componentLinearMap_mem_polytope_of_mem_simplex T ρ l
      (Metric.mem_euclideanStdSimplex_iff_exists_stdSimplex.mpr ⟨p, by ext i; exact congrFun hp i⟩)
  · simpa using (isCompact_componentPolytope T ρ l).measurableSet

/-- Latent mixing measure `G(ω, α) = ∑ l, π(l) • G_l` on the vocabulary simplex. -/
noncomputable def mixingMeasure {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) : Measure (EuclideanSpace ℝ (Fin V)) :=
  ∑ l ∈ T.leafFinset,
    ENNReal.ofReal (ω.pathProb.weights l) • componentMixingMeasure T ω.topicMap l (α l)
theorem mixingMeasure_def {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) :
    mixingMeasure ω α = ∑ l ∈ T.leafFinset,
      ENNReal.ofReal (ω.pathProb.weights l) • componentMixingMeasure T ω.topicMap l (α l) := by
  rfl
theorem isFiniteMeasure_mixingMeasure {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) : IsFiniteMeasure (mixingMeasure ω α) := by
  refine ⟨?_⟩; rw [mixingMeasure_def, _root_.sum_apply]
  refine ENNReal.sum_lt_top.mpr fun l _ ↦ ?_
  have := isFiniteMeasure_componentMixingMeasure T ω.topicMap l (α l)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)
theorem isProbabilityMeasure_mixingMeasure {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) : IsProbabilityMeasure (mixingMeasure ω α) := by
  classical
  have : Fintype T.Leaf := Fintype.ofFinite _
  rw [isProbabilityMeasure_iff, mixingMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have hp : ∀ l : T.Leaf, componentMixingMeasure T ω.topicMap l (α l) Set.univ = 1 :=
    fun l ↦ (isProbabilityMeasure_componentMixingMeasure T ω.topicMap l (hα l)).measure_univ
  have hfin : T.leafFinset = Finset.univ := by ext l; simp
  simp_rw [hp, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ ω.pathProb.weights_nonneg l,
    hfin, ω.pathProb.total_of_fintype, ENNReal.ofReal_one]
theorem ae_mem_unionTopicPolytopes_mixingMeasure {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) :
    ∀ᵐ η ∂(mixingMeasure ω α), η ∈ unionTopicPolytopes T ω.topicMap := by
  rw [mixingMeasure_def, ae_iff, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Finset.sum_eq_zero_iff, mul_eq_zero, ENNReal.ofReal_eq_zero]
  intro l _; right
  refine measure_mono_null (s := {η | ¬ η ∈ unionTopicPolytopes T ω.topicMap}) ?_
    (ae_iff.mp (ae_mem_componentPolytope_componentMixingMeasure T ω.topicMap l (α l)))
  exact fun η hη (hc : η ∈ componentPolytope T ω.topicMap l) ↦
    hη ((mem_unionTopicPolytopes_iff T ω.topicMap).mpr ⟨l, hc⟩)
theorem ae_mem_simplex_mixingMeasure {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) : ∀ᵐ η ∂(mixingMeasure ω α), η ∈ Metric.euclideanStdSimplex V :=
  (ae_mem_unionTopicPolytopes_mixingMeasure ω α).mono
    fun _ h ↦ unionTopicPolytopes_subset_simplex T ω.topicMap h

/-- Categorical PMF on `Fin V` induced by `η`. -/
noncomputable def catPMF (V : ℕ) (η : EuclideanSpace ℝ (Fin V)) (v : Fin V) : ℝ := η v
theorem catPMF_def (V : ℕ) (η : EuclideanSpace ℝ (Fin V)) : catPMF V η = fun v ↦ η v := by rfl
@[simp] theorem catPMF_apply (V : ℕ) (η : EuclideanSpace ℝ (Fin V)) (v : Fin V) :
    catPMF V η v = η v := by rfl

/-- Categorical probability measure on `Fin V` induced by `η`. -/
noncomputable def catMeasure (V : ℕ) (η : EuclideanSpace ℝ (Fin V)) : Measure (Fin V) :=
  ∑ v : Fin V, ENNReal.ofReal (η v) • Measure.dirac v
theorem catMeasure_def (V : ℕ) (η : EuclideanSpace ℝ (Fin V)) :
    catMeasure V η = ∑ v : Fin V, ENNReal.ofReal (η v) • Measure.dirac v := by rfl

/-- Word count vector `m_v = #{j | x_j = v}` for a document `x : Fin n → Fin V`. -/
def docWordCounts (n V : ℕ) (x : Fin n → Fin V) (v : Fin V) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j = v).card
theorem docWordCounts_def (n V : ℕ) (x : Fin n → Fin V) (v : Fin V) :
    docWordCounts n V x v = (Finset.univ.filter fun j : Fin n ↦ x j = v).card := by rfl

/-- Empirical word-proportion vector of a document `x : Fin n → Fin V`. -/
noncomputable def docEmpiricalMean (n V : ℕ) (x : Fin n → Fin V) : EuclideanSpace ℝ (Fin V) :=
  (EuclideanSpace.equiv (Fin V) ℝ).symm fun v ↦ (docWordCounts n V x v : ℝ) / n
theorem docEmpiricalMean_def (n V : ℕ) (x : Fin n → Fin V) : docEmpiricalMean n V x =
    (EuclideanSpace.equiv (Fin V) ℝ).symm fun v ↦ (docWordCounts n V x v : ℝ) / n := by rfl
@[simp] theorem docEmpiricalMean_apply (n V : ℕ) (x : Fin n → Fin V) (v : Fin V) :
    docEmpiricalMean n V x v = (docWordCounts n V x v : ℝ) / n := by simp [docEmpiricalMean_def]

/-- Document likelihood `∏ j, η(x_j)` conditional on topic mixture `η`. -/
noncomputable def docLikelihood (n : ℕ) {V : ℕ} (η : EuclideanSpace ℝ (Fin V))
    (x : Fin n → Fin V) : ℝ := ∏ j : Fin n, η (x j)
theorem docLikelihood_def (n : ℕ) {V : ℕ} (η : EuclideanSpace ℝ (Fin V)) (x : Fin n → Fin V) :
    docLikelihood n η x = ∏ j : Fin n, η (x j) := by rfl
theorem docLikelihood_nonneg (n : ℕ) {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) (x : Fin n → Fin V) : 0 ≤ docLikelihood n η x :=
  Finset.prod_nonneg fun j _ ↦ ((Metric.mem_euclideanStdSimplex_iff).mp hη).1 (x j)
theorem docLikelihood_le_one (n : ℕ) {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) (x : Fin n → Fin V) : docLikelihood n η x ≤ 1 := by
  rw [Metric.mem_euclideanStdSimplex_iff] at hη
  refine Finset.prod_le_one₀ (fun j _ ↦ hη.1 (x j)) fun j _ ↦ ?_
  exact (Finset.single_le_sum (fun v _ ↦ hη.1 v) (Finset.mem_univ (x j))).trans_eq hη.2
theorem sum_docLikelihood_eq_one (n : ℕ) {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) : ∑ x : Fin n → Fin V, docLikelihood n η x = 1 := by
  rw [Metric.mem_euclideanStdSimplex_iff] at hη; simp_rw [docLikelihood_def]
  rw [← Fintype.sum_pow (fun v : Fin V ↦ η v) n, hη.2, one_pow]

/-- Component LDA document probability mass function for leaf `l`. -/
noncomputable def componentDocPMF (n : ℕ) {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (α : ℝ) (x : Fin n → Fin V) : ℝ :=
  ∫ η, docLikelihood n η x ∂(componentMixingMeasure T ρ l α)
theorem componentDocPMF_def (n : ℕ) {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf)
    (α : ℝ) (x : Fin n → Fin V) :
    componentDocPMF n T ρ l α x = ∫ η, docLikelihood n η x ∂(componentMixingMeasure T ρ l α) := by
  rfl

/-- Document probability mass function `p_{n,ω,α}(x)` under the tree-directed topic model. -/
noncomputable def modelDocPMF (n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) (x : Fin n → Fin V) : ℝ :=
  ∫ η, docLikelihood n η x ∂(mixingMeasure ω α)
theorem modelDocPMF_def (n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) (x : Fin n → Fin V) :
    modelDocPMF n ω α x = ∫ η, docLikelihood n η x ∂(mixingMeasure ω α) := by rfl

private lemma integrable_docLikelihood_component (n : ℕ) {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) (α : ℝ) (x : Fin n → Fin V) :
    Integrable (fun η ↦ docLikelihood n η x) (componentMixingMeasure T ρ l α) := by
  have := isFiniteMeasure_componentMixingMeasure T ρ l α
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x :=
    continuous_finsetProd _ fun j _ ↦ (EuclideanSpace.proj (x j)).continuous
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_componentPolytope_componentMixingMeasure T ρ l α] with η hη
  have hs := componentPolytope_subset_simplex T ρ l hη
  rw [Real.norm_of_nonneg (docLikelihood_nonneg n hs x)]; exact docLikelihood_le_one n hs x

theorem modelDocPMF_nonneg (n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) (x : Fin n → Fin V) : 0 ≤ modelDocPMF n ω α x := by
  rw [modelDocPMF_def]
  exact integral_nonneg_of_ae
    ((ae_mem_simplex_mixingMeasure ω α).mono fun _ hη ↦ docLikelihood_nonneg n hη x)
theorem sum_modelDocPMF_eq_one (n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) :
    ∑ x : Fin n → Fin V, modelDocPMF n ω α x = 1 := by
  have := isProbabilityMeasure_mixingMeasure ω hα
  have hint (x : Fin n → Fin V) : Integrable (fun η ↦ docLikelihood n η x) (mixingMeasure ω α) := by
    rw [mixingMeasure_def]; refine integrable_finsetSum_measure.mpr fun l _ ↦ ?_
    have := isFiniteMeasure_componentMixingMeasure T ω.topicMap l (α l)
    exact (integrable_docLikelihood_component n T ω.topicMap l (α l) x).smul_measure
      ENNReal.ofReal_lt_top.ne
  simp_rw [modelDocPMF_def]; rw [← integral_finsetSum _ fun x _ ↦ hint x]
  rw [integral_congr_ae ((ae_mem_simplex_mixingMeasure ω α).mono
    fun _ hη ↦ sum_docLikelihood_eq_one n hη), integral_const, smul_eq_mul, mul_one, probReal_univ]

/-- Document distribution `P_{n,ω,α}` on `(Fin n → Fin V)`. -/
noncomputable def modelDocMeasure (n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) : Measure (Fin n → Fin V) :=
  ∑ x : Fin n → Fin V, ENNReal.ofReal (modelDocPMF n ω α x) • Measure.dirac x
theorem modelDocMeasure_def (n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) : modelDocMeasure n ω α =
      ∑ x : Fin n → Fin V, ENNReal.ofReal (modelDocPMF n ω α x) • Measure.dirac x := by rfl
@[simp] theorem modelDocMeasure_singleton (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (x : Fin n → Fin V) :
    modelDocMeasure n ω α {x} = ENNReal.ofReal (modelDocPMF n ω α x) := by
  rw [modelDocMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_singleton]
  rw [Finset.sum_eq_single x (fun _ _ hyx ↦ by simp [hyx.symm])
    (fun hx ↦ absurd (Finset.mem_univ x) hx)]; simp
theorem isProbabilityMeasure_modelDocMeasure (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) :
    IsProbabilityMeasure (modelDocMeasure n ω α) := by
  rw [isProbabilityMeasure_iff, modelDocMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ modelDocPMF_nonneg n ω α x,
    sum_modelDocPMF_eq_one n ω hα, ENNReal.ofReal_one]

/-- Corpus product measure of `m` i.i.d. documents of length `n`. -/
noncomputable def corpusMeasure (m n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) : Measure (Fin m → Fin n → Fin V) :=
  Measure.pi fun _ : Fin m ↦ modelDocMeasure n ω α
theorem corpusMeasure_def (m n : ℕ) {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (α : T.Leaf → ℝ) :
    corpusMeasure m n ω α = Measure.pi fun _ : Fin m ↦ modelDocMeasure n ω α := by rfl
theorem isProbabilityMeasure_corpusMeasure (m n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) :
    IsProbabilityMeasure (corpusMeasure m n ω α) := by
  have := isProbabilityMeasure_modelDocMeasure n ω hα; rw [corpusMeasure_def]; infer_instance
end ModelMeasures

/-! ### 4. Topic Hierarchies and Metrics -/

section HierarchiesAndMetrics
/-- The induced topic tree `ξ(T, ρ)` as a digraph on `Set.range ρ`. -/
def inducedTopicTree {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : Digraph (Set.range ρ) where
  Adj θ₁ θ₂ := ∃ u₁ u₂ : Fin K, ρ u₁ = θ₁.1 ∧ ρ u₂ = θ₂.1 ∧ T.digraph.Adj u₁ u₂
@[simp] theorem inducedTopicTree_adj {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (θ₁ θ₂ : Set.range ρ) : (inducedTopicTree T ρ).Adj θ₁ θ₂ ↔
      ∃ u₁ u₂ : Fin K, ρ u₁ = θ₁.1 ∧ ρ u₂ = θ₂.1 ∧ T.digraph.Adj u₁ u₂ := by rfl

/-- Canonical digraph isomorphism between `T.digraph` and `inducedTopicTree T ρ`. -/
noncomputable def inducedTopicTreeIso {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    T.digraph.Iso (inducedTopicTree T ρ) where
  toEquiv := Equiv.ofInjective (fun k ↦ ρ k) ρ.injective
  map_rel_iff' := by
    intro u₁ u₂; constructor
    · rintro ⟨v₁, v₂, hv₁, hv₂, hadj⟩; rwa [ρ.injective hv₁, ρ.injective hv₂] at hadj
    · intro hadj; exact ⟨u₁, u₂, rfl, rfl, hadj⟩
@[simp] theorem inducedTopicTreeIso_apply_coe {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (u : Fin K) : ((inducedTopicTreeIso T ρ u : Set.range ρ) : EuclideanSpace ℝ (Fin V)) = ρ u :=
  by rfl
theorem isDRT_inducedTopicTree {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    IsDRT (inducedTopicTree T ρ) := by
  have φ := inducedTopicTreeIso T ρ
  refine ⟨φ.isOutForest_iff.mp T.isOutForest, φ T.root, φ.isSource_iff.mpr T.isSource_root, ?_⟩
  intro θ hθ; obtain ⟨u, rfl⟩ := φ.surjective θ
  exact congrArg φ (T.eq_root_of_isSource (φ.isSource_iff.mp hθ))

/-- Definition 4.1: identical topic hierarchies via a unique point-preserving isomorphism. -/
def IdenticalTopicHierarchy {K₁ K₂ V : ℕ} (T₁ : DRT (Fin K₁)) (ρ₁ : TopicMap K₁ V)
    (T₂ : DRT (Fin K₂)) (ρ₂ : TopicMap K₂ V) : Prop :=
  ∃! σ : (inducedTopicTree T₁ ρ₁).Iso (inducedTopicTree T₂ ρ₂), ∀ θ : Set.range ρ₁, (σ θ).1 = θ.1
theorem identicalTopicHierarchy_iff {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)} {ρ₁ : TopicMap K₁ V}
    {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} : IdenticalTopicHierarchy T₁ ρ₁ T₂ ρ₂ ↔
      ∃! σ : (inducedTopicTree T₁ ρ₁).Iso (inducedTopicTree T₂ ρ₂),
        ∀ θ : Set.range ρ₁, (σ θ).1 = θ.1 := by rfl

/-- Definition 4.2: `(T₁, ρ₁)` and `(T₂, ρ₂)` share `ε`-approximate topic hierarchies. -/
def ApproxTopicHierarchy {K₁ K₂ V : ℕ} (ε : ℝ) (T₁ : DRT (Fin K₁)) (ρ₁ : TopicMap K₁ V)
    (T₂ : DRT (Fin K₂)) (ρ₂ : TopicMap K₂ V) : Prop :=
  0 < ε ∧ ∃ (P₁ P₂ : Set (Set (EuclideanSpace ℝ (Fin V)))),
    (∅ ∉ P₁ ∧ P₁.PairwiseDisjoint id ∧ ⋃₀ P₁ = Set.range ρ₁) ∧
    (∅ ∉ P₂ ∧ P₂.PairwiseDisjoint id ∧ ⋃₀ P₂ = Set.range ρ₂) ∧
    ∃ τ : P₁ ≃ P₂,
      (∀ A : P₁, ∀ θ ∈ A.1, ∀ θ' ∈ (τ A).1, ‖θ - θ'‖ < ε) ∧
      (∀ l₁ : T₁.Leaf, ∃ l₂ : T₂.Leaf, ∀ θ' ∈ componentVertices T₂ ρ₂ l₂,
        ∃ A : P₁, (∃ θ ∈ componentVertices T₁ ρ₁ l₁, θ ∈ A.1) ∧ θ' ∈ (τ A).1) ∧
      (∀ l₂ : T₂.Leaf, ∃ l₁ : T₁.Leaf, ∀ θ ∈ componentVertices T₁ ρ₁ l₁,
        ∃ A : P₁, (∃ θ' ∈ componentVertices T₂ ρ₂ l₂, θ' ∈ (τ A).1) ∧ θ ∈ A.1)
theorem approxTopicHierarchy_iff {K₁ K₂ V : ℕ} {ε : ℝ} {T₁ : DRT (Fin K₁)} {ρ₁ : TopicMap K₁ V}
    {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} : ApproxTopicHierarchy ε T₁ ρ₁ T₂ ρ₂ ↔
      0 < ε ∧ ∃ (P₁ P₂ : Set (Set (EuclideanSpace ℝ (Fin V)))),
        (∅ ∉ P₁ ∧ P₁.PairwiseDisjoint id ∧ ⋃₀ P₁ = Set.range ρ₁) ∧
        (∅ ∉ P₂ ∧ P₂.PairwiseDisjoint id ∧ ⋃₀ P₂ = Set.range ρ₂) ∧
        ∃ τ : P₁ ≃ P₂,
          (∀ A : P₁, ∀ θ ∈ A.1, ∀ θ' ∈ (τ A).1, ‖θ - θ'‖ < ε) ∧
          (∀ l₁ : T₁.Leaf, ∃ l₂ : T₂.Leaf, ∀ θ' ∈ componentVertices T₂ ρ₂ l₂,
            ∃ A : P₁, (∃ θ ∈ componentVertices T₁ ρ₁ l₁, θ ∈ A.1) ∧ θ' ∈ (τ A).1) ∧
          (∀ l₂ : T₂.Leaf, ∃ l₁ : T₁.Leaf, ∀ θ ∈ componentVertices T₁ ρ₁ l₁,
            ∃ A : P₁, (∃ θ' ∈ componentVertices T₂ ρ₂ l₂, θ' ∈ (τ A).1) ∧ θ ∈ A.1) := by rfl

/-- Augmented tree-directed Hausdorff distance `d_{ℍ+}(ω, ω')` on `ModelParam I V`. -/
noncomputable def augTreeHausdorff {I V : ℕ} (ω ω' : ModelParam I V) : ℝ :=
  sInf (Set.range fun σ : ω.tree.Leaf ≃ ω'.tree.Leaf ↦ ∑ l ∈ ω.tree.leafFinset,
    (Metric.hausdorffDist (componentPolytope ω.tree ω.topicMap l)
      (componentPolytope ω'.tree ω'.topicMap (σ l)) +
      |ω.pathProb.weights l - ω'.pathProb.weights (σ l)|))
theorem augTreeHausdorff_def {I V : ℕ} (ω ω' : ModelParam I V) : augTreeHausdorff ω ω' =
    sInf (Set.range fun σ : ω.tree.Leaf ≃ ω'.tree.Leaf ↦ ∑ l ∈ ω.tree.leafFinset,
      (Metric.hausdorffDist (componentPolytope ω.tree ω.topicMap l)
        (componentPolytope ω'.tree ω'.topicMap (σ l)) +
        |ω.pathProb.weights l - ω'.pathProb.weights (σ l)|)) := by rfl

/-- Tree-directed Hausdorff distance `d_ℍ(ρ, ρ')` for topic maps on a fixed DRT `T`. -/
noncomputable def treeHausdorff {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) : ℝ :=
  sInf (Set.range fun σ : Equiv.Perm T.Leaf ↦ ∑ l ∈ T.leafFinset,
    Metric.hausdorffDist (componentPolytope T ρ l) (componentPolytope T ρ' (σ l)))
theorem treeHausdorff_def {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    treeHausdorff T ρ ρ' = sInf (Set.range fun σ : Equiv.Perm T.Leaf ↦ ∑ l ∈ T.leafFinset,
      Metric.hausdorffDist (componentPolytope T ρ l) (componentPolytope T ρ' (σ l))) := by rfl

/-- Union Hausdorff distance `d_{𝒰ℋ}(ρ, ρ' | T)` between unions of component polytopes. -/
noncomputable def unionHausdorff {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) : ℝ :=
  Metric.hausdorffDist (unionTopicPolytopes T ρ) (unionTopicPolytopes T ρ')
theorem unionHausdorff_def {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    unionHausdorff T ρ ρ' =
      Metric.hausdorffDist (unionTopicPolytopes T ρ) (unionTopicPolytopes T ρ') := by rfl
@[simp] theorem unionHausdorff_self {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    unionHausdorff T ρ ρ = 0 := Metric.hausdorffDist_self_zero

/-- Matched `L₂` distance `d_{L₂}(ρ, ρ')` on a uniform-depth DRT `T` of depth `J`. -/
noncomputable def matchedL2Dist {K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (ρ ρ' : TopicMap K V) : ℝ :=
  sInf (Set.range fun σ : Equiv.Perm T.Leaf ↦ ∑ l ∈ T.leafFinset,
    sInf (Set.range fun τ : Equiv.Perm (Fin J) ↦ ∑ j : Fin J,
      ‖ρ (T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j)) -
        ρ' (T.pathVertex (σ l).1 (Fin.cast (hJ.eq (σ l)).symm (τ j)))‖))
theorem matchedL2Dist_def {K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (ρ ρ' : TopicMap K V) :
    matchedL2Dist T hJ ρ ρ' = sInf (Set.range fun σ : Equiv.Perm T.Leaf ↦ ∑ l ∈ T.leafFinset,
      sInf (Set.range fun τ : Equiv.Perm (Fin J) ↦ ∑ j : Fin J,
        ‖ρ (T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j)) -
          ρ' (T.pathVertex (σ l).1 (Fin.cast (hJ.eq (σ l)).symm (τ j)))‖)) := by rfl

/-- Statistical total variation distance `d_{TV}(P, Q) = (1/2) * tvDist P Q`. -/
noncomputable def statTV {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist P Q
theorem statTV_def {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    statTV P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P Q := by rfl
@[simp] theorem statTV_self {α : Type*} [MeasurableSpace α] (P : Measure α) : statTV P P = 0 := by
  simp [statTV_def]

/-- Statistical Hellinger distance `h(P, Q) = √(hellingerSq P Q / 2)`. -/
noncomputable def statHellinger {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  Real.sqrt (InformationTheory.hellingerSq P Q / 2)
theorem statHellinger_def {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    statHellinger P Q = Real.sqrt (InformationTheory.hellingerSq P Q / 2) := by rfl
@[simp] theorem statHellinger_self {α : Type*} [MeasurableSpace α] (P : Measure α) :
    statHellinger P P = 0 := by simp [statHellinger_def, InformationTheory.hellingerSq_self]
end HierarchiesAndMetrics

/-! ### 5. Regularity Assumptions -/

section Assumptions
/-- Assumption (A1): every topic along a path is an extreme point of its component polytope. -/
def AssumpA1 {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : Prop :=
  ∀ l : T.Leaf, ∀ u ∈ T.pathVertexList l.1, ρ u ∈ (componentPolytope T ρ l).extremePoints ℝ
@[simp, grind =] theorem assumpA1_iff {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} :
    AssumpA1 T ρ ↔ ∀ l : T.Leaf, ∀ u ∈ T.pathVertexList l.1,
      ρ u ∈ (componentPolytope T ρ l).extremePoints ℝ := by rfl

/-- Assumption (A2): distinct leaves yield distinct component polytopes. -/
def AssumpA2 {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : Prop :=
  Pairwise fun l₁ l₂ : T.Leaf ↦ componentPolytope T ρ l₁ ≠ componentPolytope T ρ l₂
@[simp, grind =] theorem assumpA2_iff {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} :
    AssumpA2 T ρ ↔ ∀ ⦃l₁ l₂ : T.Leaf⦄, l₁ ≠ l₂ →
      componentPolytope T ρ l₁ ≠ componentPolytope T ρ l₂ := by rfl

/-- Assumption (A1'): pairwise intersections of distinct component affine hulls have strictly
smaller dimension than both components. -/
def AssumpA1' {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : Prop :=
  ∀ ⦃l₁ l₂ : T.Leaf⦄, l₁ ≠ l₂ → Module.finrank ℝ (affineSpan ℝ (componentPolytope T ρ l₁) ⊓
    affineSpan ℝ (componentPolytope T ρ l₂)).direction <
    min (Module.finrank ℝ (affineSpan ℝ (componentPolytope T ρ l₁)).direction)
        (Module.finrank ℝ (affineSpan ℝ (componentPolytope T ρ l₂)).direction)
@[simp, grind =] theorem assumpA1'_iff {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} :
    AssumpA1' T ρ ↔ ∀ ⦃l₁ l₂ : T.Leaf⦄, l₁ ≠ l₂ →
      Module.finrank ℝ (affineSpan ℝ (componentPolytope T ρ l₁) ⊓
        affineSpan ℝ (componentPolytope T ρ l₂)).direction <
        min (Module.finrank ℝ (affineSpan ℝ (componentPolytope T ρ l₁)).direction)
            (Module.finrank ℝ (affineSpan ℝ (componentPolytope T ρ l₂)).direction) := by rfl

/-- Assumption (B1): distinct component polytopes of equal affine dimension have distinct affine
hulls. -/
def AssumpB1 {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : Prop :=
  ∀ ⦃l₁ l₂ : T.Leaf⦄, l₁ ≠ l₂ → Convex.affineDim (componentPolytope T ρ l₁) =
    Convex.affineDim (componentPolytope T ρ l₂) →
    affineSpan ℝ (componentPolytope T ρ l₁) ≠ affineSpan ℝ (componentPolytope T ρ l₂)
@[simp, grind =] theorem assumpB1_iff {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} :
    AssumpB1 T ρ ↔ ∀ ⦃l₁ l₂ : T.Leaf⦄, l₁ ≠ l₂ → Convex.affineDim (componentPolytope T ρ l₁) =
      Convex.affineDim (componentPolytope T ρ l₂) →
      affineSpan ℝ (componentPolytope T ρ l₁) ≠ affineSpan ℝ (componentPolytope T ρ l₂) := by rfl

/-- Assumption (B2): every maximal path has strictly positive probability. -/
def AssumpB2 {K : ℕ} {T : DRT (Fin K)} (π : Convexity.StdSimplex ℝ T.Leaf) : Prop :=
  ∀ l : T.Leaf, 0 < π.weights l
@[simp, grind =] theorem assumpB2_iff {K : ℕ} {T : DRT (Fin K)}
    {π : Convexity.StdSimplex ℝ T.Leaf} : AssumpB2 π ↔ ∀ l : T.Leaf, 0 < π.weights l := by rfl

/-- Assumption (C1): all topic coordinates are bounded below by `c₀`. -/
def AssumpC1 {K V : ℕ} (c₀ : ℝ) (ρ : TopicMap K V) : Prop := ∀ (u : Fin K) (v : Fin V), c₀ ≤ ρ u v
@[simp, grind =] theorem assumpC1_iff {K V : ℕ} {c₀ : ℝ} {ρ : TopicMap K V} :
    AssumpC1 c₀ ρ ↔ ∀ (u : Fin K) (v : Fin V), c₀ ≤ ρ u v := by rfl

/-- Assumption (C2): all path probabilities are bounded below by `c₁`. -/
def AssumpC2 {K : ℕ} {T : DRT (Fin K)} (c₁ : ℝ) (π : Convexity.StdSimplex ℝ T.Leaf) : Prop :=
  ∀ l : T.Leaf, c₁ ≤ π.weights l
@[simp, grind =] theorem assumpC2_iff {K : ℕ} {T : DRT (Fin K)} {c₁ : ℝ}
    {π : Convexity.StdSimplex ℝ T.Leaf} : AssumpC2 c₁ π ↔ ∀ l : T.Leaf, c₁ ≤ π.weights l := by rfl

/-- Definition 5.1: non-obtuse corner property with angle parameter `δ ∈ (0, π/2]`. -/
def HasNonObtuseCorner {V : ℕ} (δ : ℝ) (S : Set (EuclideanSpace ℝ (Fin V))) : Prop :=
  0 < δ ∧ δ ≤ Real.pi / 2 ∧ ∀ θ ∈ S.extremePoints ℝ, ∃ u : EuclideanSpace ℝ (Fin V), ‖u‖ = 1 ∧
    (∀ y ∈ S, inner ℝ u (y - θ) ≤ 0) ∧
    ∀ w ∈ S.extremePoints ℝ, w ≠ θ → inner ℝ u (w - θ) ≤ -Real.sin δ * ‖w - θ‖
@[simp, grind =] theorem hasNonObtuseCorner_iff {V : ℕ} {δ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin V))} : HasNonObtuseCorner δ S ↔ 0 < δ ∧ δ ≤ Real.pi / 2 ∧
      ∀ θ ∈ S.extremePoints ℝ, ∃ u : EuclideanSpace ℝ (Fin V), ‖u‖ = 1 ∧
        (∀ y ∈ S, inner ℝ u (y - θ) ≤ 0) ∧
        ∀ w ∈ S.extremePoints ℝ, w ≠ θ → inner ℝ u (w - θ) ≤ -Real.sin δ * ‖w - θ‖ := by rfl

/-- Minimum pairwise Euclidean separation between distinct topics in a topic map. -/
def MinTopicSep {K V : ℕ} (ρ : TopicMap K V) (r₁ : ℝ) : Prop :=
  ∀ ⦃u₁ u₂ : Fin K⦄, u₁ ≠ u₂ → r₁ ≤ ‖ρ u₁ - ρ u₂‖
@[simp, grind =] theorem minTopicSep_iff {K V : ℕ} {ρ : TopicMap K V} {r₁ : ℝ} :
    MinTopicSep ρ r₁ ↔ ∀ ⦃u₁ u₂ : Fin K⦄, u₁ ≠ u₂ → r₁ ≤ ‖ρ u₁ - ρ u₂‖ := by rfl
end Assumptions

end Papers.arxiv_2408_14327
