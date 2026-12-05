module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions and Tilting Identities for Tame Sparse ERGMs

Defines the paper-level objects for `arxiv-2406.17390` (*Tame sparse exponential random graphs*):
1. Triangle vertex count `triangleVertexCount` ($V_T(G)$), maximum vertex-disjoint triangle count
   `disjointTriangleCount` ($\mathrm{DT}_n(G)$), edge count `edgeCount`, and `IsQBasic` graphs.
2. Sparse Erdős–Rényi measure `sparseERMeasure`, exponential edge-tilting transformation
   `tiltedEdgeProb` / `tiltedEdgePhi`, linear-tilted ERGM `linearTiltingMeasure`, and
   functionally-tilted ERGM `functionalTiltingMeasure`.
3. Sequential convergence in probability `TendstoInProb` and the linear-tilting variational
   objective `linearLambda` ($\Lambda(a, \theta, \lambda)$).
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Triangle Vertex Counts, Disjoint Triangles, and q-Basic Graphs -/

section GraphStatistics

/-- Predicate that vertex `v` belongs to at least one triangle in `G`. -/
@[expose] def inTriangle {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

/-- Definitional expansion of `inTriangle`. -/
theorem inTriangle_def {V : Type*} (G : SimpleGraph V) (v : V) :
    inTriangle G v = ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := rfl

/-- `inTriangle G v` holds iff `v` belongs to a 3-clique of `G`. -/
theorem inTriangle_iff_exists_isNClique {V : Type*} (G : SimpleGraph V) (v : V) :
    inTriangle G v ↔ ∃ s : Finset V, G.IsNClique 3 s ∧ v ∈ s := by
  classical
  constructor
  · rintro ⟨a, b, hva, hvb, hab⟩
    refine ⟨{v, a, b}, ?_, by simp⟩
    exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hva, hvb, hab⟩
  · rintro ⟨s, hs, hvs⟩
    rw [SimpleGraph.is3Clique_iff] at hs
    rcases hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
    rcases hvs with rfl | rfl | rfl
    · exact ⟨b, c, hab, hac, hbc⟩
    · exact ⟨a, c, hab.symm, hbc, hac⟩
    · exact ⟨a, b, hac.symm, hbc.symm, hab⟩

/-- `inTriangle` is monotone in the graph under subgraph inclusion. -/
theorem inTriangle_mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {v : V}
    (hv : inTriangle G v) : inTriangle H v := by
  rcases hv with ⟨a, b, hva, hvb, hab⟩
  exact ⟨a, b, hle hva, hle hvb, hle hab⟩

/-- On a finite vertex type, `triangleVertices G` is the set of vertices in triangles. -/
@[expose] noncomputable def triangleVertices {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset V := by
  classical
  exact Finset.univ.filter (inTriangle G)

/-- Membership in `triangleVertices G`. -/
@[simp]
theorem mem_triangleVertices_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ triangleVertices G ↔ inTriangle G v := by
  classical
  simp [triangleVertices]

/-- Monotonicity of `triangleVertices`. -/
theorem triangleVertices_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    triangleVertices G ⊆ triangleVertices H := by
  intro v hv
  rw [mem_triangleVertices_iff] at hv ⊢
  exact inTriangle_mono hle hv

/-- Number of vertices participating in at least one triangle ($V_T(G)$). -/
@[expose] noncomputable def triangleVertexCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ℕ :=
  (triangleVertices G).card

/-- Definitional expansion of `triangleVertexCount`. -/
theorem triangleVertexCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    triangleVertexCount G = (triangleVertices G).card := rfl

/-- `triangleVertexCount G` is bounded by `Fintype.card V`. -/
theorem triangleVertexCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    triangleVertexCount G ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- Monotonicity of `triangleVertexCount`. -/
theorem triangleVertexCount_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    triangleVertexCount G ≤ triangleVertexCount H :=
  Finset.card_le_card (triangleVertices_mono hle)

/-- The empty graph has zero vertices in triangles. -/
@[simp]
theorem triangleVertexCount_bot {V : Type*} [Fintype V] :
    triangleVertexCount (⊥ : SimpleGraph V) = 0 := by
  rw [triangleVertexCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro v hv
  rw [mem_triangleVertices_iff] at hv
  rcases hv with ⟨_, _, hva, _⟩
  exact hva

/-- A family of pairwise vertex-disjoint triangles (3-cliques) in `G`. -/
@[expose] def IsVertexDisjointTriangleFamily {V : Type*} (G : SimpleGraph V)
    (𝒯 : Finset (Finset V)) : Prop :=
  (∀ s ∈ 𝒯, G.IsNClique 3 s) ∧ (𝒯 : Set (Finset V)).PairwiseDisjoint id

/-- Definitional expansion of `IsVertexDisjointTriangleFamily`. -/
theorem isVertexDisjointTriangleFamily_def {V : Type*} (G : SimpleGraph V)
    (𝒯 : Finset (Finset V)) :
    IsVertexDisjointTriangleFamily G 𝒯 =
      ((∀ s ∈ 𝒯, G.IsNClique 3 s) ∧ (𝒯 : Set (Finset V)).PairwiseDisjoint id) := rfl

/-- Characterization of `IsVertexDisjointTriangleFamily`. -/
@[simp]
theorem isVertexDisjointTriangleFamily_iff {V : Type*} (G : SimpleGraph V)
    (𝒯 : Finset (Finset V)) :
    IsVertexDisjointTriangleFamily G 𝒯 ↔
      (∀ s ∈ 𝒯, G.IsNClique 3 s) ∧ (𝒯 : Set (Finset V)).PairwiseDisjoint id := Iff.rfl

/-- Upward monotonicity of `IsVertexDisjointTriangleFamily` under `G ≤ H`. -/
theorem IsVertexDisjointTriangleFamily.mono {V : Type*} {G H : SimpleGraph V}
    (hle : G ≤ H) {𝒯 : Finset (Finset V)} (h𝒯 : IsVertexDisjointTriangleFamily G 𝒯) :
    IsVertexDisjointTriangleFamily H 𝒯 :=
  ⟨fun s hs ↦ (h𝒯.1 s hs).mono hle, h𝒯.2⟩

/-- Every vertex-disjoint triangle family `𝒯` satisfies `3 * 𝒯.card ≤ triangleVertexCount G`. -/
theorem IsVertexDisjointTriangleFamily.three_mul_card_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {𝒯 : Finset (Finset V)} (h𝒯 : IsVertexDisjointTriangleFamily G 𝒯) :
    3 * 𝒯.card ≤ triangleVertexCount G := by
  classical
  have hsub : 𝒯.biUnion id ⊆ triangleVertices G := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨s, hs, hvs⟩
    rw [mem_triangleVertices_iff, inTriangle_iff_exists_isNClique]
    exact ⟨s, h𝒯.1 s hs, hvs⟩
  have hcard : (𝒯.biUnion id).card = 3 * 𝒯.card := by
    rw [Finset.card_biUnion h𝒯.2]
    have h3 : ∀ s ∈ 𝒯, (id s).card = 3 := fun s hs ↦ (h𝒯.1 s hs).card_eq
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Maximum number of pairwise vertex-disjoint triangles in `G` ($\mathrm{DT}_n(G)$). -/
@[expose] noncomputable def disjointTriangleCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset V))).filter
    (IsVertexDisjointTriangleFamily G)).sup Finset.card

/-- Every vertex-disjoint triangle family has cardinality at most `disjointTriangleCount G`. -/
theorem IsVertexDisjointTriangleFamily.card_le_disjointTriangleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsVertexDisjointTriangleFamily G 𝒯) :
    𝒯.card ≤ disjointTriangleCount G := by
  classical
  rw [disjointTriangleCount]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ 𝒯, h𝒯⟩)

/-- There exists a vertex-disjoint triangle family achieving `disjointTriangleCount G`. -/
theorem exists_isVertexDisjointTriangleFamily_card_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ 𝒯 : Finset (Finset V), IsVertexDisjointTriangleFamily G 𝒯 ∧
      𝒯.card = disjointTriangleCount G := by
  classical
  let ℱ := (Finset.univ : Finset (Finset (Finset V))).filter (IsVertexDisjointTriangleFamily G)
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨𝒯, h𝒯, hmax⟩ := Finset.exists_mem_eq_sup ℱ hne Finset.card
  refine ⟨𝒯, (Finset.mem_filter.mp h𝒯).2, ?_⟩
  rw [disjointTriangleCount]
  convert hmax.symm

/-- `3 * disjointTriangleCount G ≤ triangleVertexCount G`. -/
theorem three_mul_disjointTriangleCount_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    3 * disjointTriangleCount G ≤ triangleVertexCount G := by
  classical
  obtain ⟨𝒯, h𝒯, hcard⟩ := exists_isVertexDisjointTriangleFamily_card_eq G
  rw [← hcard]
  exact h𝒯.three_mul_card_le

/-- Monotonicity of `disjointTriangleCount`. -/
theorem disjointTriangleCount_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    disjointTriangleCount G ≤ disjointTriangleCount H := by
  classical
  obtain ⟨𝒯, h𝒯, hcard⟩ := exists_isVertexDisjointTriangleFamily_card_eq G
  rw [← hcard]
  exact (h𝒯.mono hle).card_le_disjointTriangleCount

/-- Number of edges in a finite simple graph `G` ($e(G)$). -/
@[expose] noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

/-- Definitional equivalence between `edgeCount G` and `G.edgeFinset.card`. -/
theorem edgeCount_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := by
  classical
  rw [edgeCount]
  exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

/-- Monotonicity of `edgeCount`. -/
theorem edgeCount_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    edgeCount G ≤ edgeCount H := by
  classical
  rw [edgeCount, edgeCount]
  exact Finset.card_le_card (by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he)

/-- `edgeCount G` is bounded by `choose (Fintype.card V) 2`. -/
theorem edgeCount_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeCount G ≤ (Fintype.card V).choose 2 := by
  classical
  rw [edgeCount]
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono le_top he
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- A finite graph `G` is `$q$-basic` (Definition `def-q-basic`) if $V_T(G) = q$ and removing any
edge strictly decreases the number of vertices in triangles. -/
@[expose] def IsQBasic {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) : Prop :=
  triangleVertexCount G = q ∧ ∀ e ∈ G.edgeSet, triangleVertexCount (G.deleteEdges {e}) < q

/-- Definitional expansion of `IsQBasic`. -/
theorem isQBasic_def {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    IsQBasic G q =
      (triangleVertexCount G = q ∧ ∀ e ∈ G.edgeSet, triangleVertexCount (G.deleteEdges {e}) < q) :=
  rfl

/-- Characterization of `IsQBasic`. -/
@[simp]
theorem isQBasic_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    IsQBasic G q ↔
      triangleVertexCount G = q ∧ ∀ e ∈ G.edgeSet, triangleVertexCount (G.deleteEdges {e}) < q :=
  Iff.rfl

/-- Every graph with $V_T(G) = q$ contains a $q$-basic spanning subgraph `H ≤ G`. -/
theorem exists_isQBasic_le {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (hq : triangleVertexCount G = q) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsQBasic H q := by
  classical
  suffices h : ∀ k : ℕ, ∀ H : SimpleGraph V, H ≤ G → edgeCount H = k →
      triangleVertexCount H = q → ∃ H₀ : SimpleGraph V, H₀ ≤ G ∧ IsQBasic H₀ q from
    h (edgeCount G) G le_rfl rfl hq
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hHG hcard hVT
    by_cases hbas : IsQBasic H q
    · exact ⟨H, hHG, hbas⟩
    · rw [isQBasic_iff] at hbas
      push Not at hbas
      obtain ⟨e, heH, hle⟩ := hbas hVT
      have hdel_le : H.deleteEdges {e} ≤ H := SimpleGraph.deleteEdges_le {e}
      have hVT_del : triangleVertexCount (H.deleteEdges {e}) = q :=
        le_antisymm (hVT ▸ triangleVertexCount_mono hdel_le) hle
      have hcard_lt : edgeCount (H.deleteEdges {e}) < k := by
        rw [← hcard, edgeCount_eq_card_edgeFinset H,
          edgeCount_eq_card_edgeFinset (H.deleteEdges {e})]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e, ?_⟩
          simp [heH]
        · intro x hx
          rw [mem_edgeFinset] at hx ⊢
          exact SimpleGraph.edgeSet_mono hdel_le hx
      exact ih (edgeCount (H.deleteEdges {e})) hcard_lt (H.deleteEdges {e})
        (hdel_le.trans hHG) rfl hVT_del

end GraphStatistics

/-! ### 2. Sparse Erdős–Rényi and Exponential Random Graph Measures -/

section ERGMMeasures

/-- Clamped edge probability $p_n = \lambda / n$ in $[0, 1]$. -/
@[expose] noncomputable def sparseERProb (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lam / n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional expansion of `sparseERProb`. -/
theorem sparseERProb_def (lam : ℝ) (n : ℕ) :
    (sparseERProb lam n : ℝ) = max 0 (min 1 (lam / n)) := rfl

/-- When $0 \le \lambda \le n$, `sparseERProb lam n` equals $\lambda / n$. -/
theorem coe_sparseERProb_of_le {lam : ℝ} {n : ℕ} (hlam : 0 ≤ lam) (hn : lam ≤ n) :
    (sparseERProb lam n : ℝ) = lam / n := by
  rw [sparseERProb_def]
  have h1 : lam / n ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with hn0 | hn0
    · have : lam = 0 := le_antisymm (hn0 ▸ hn) hlam
      simp [this]
    · exact (div_le_one hn0).mpr hn
  have h0 : 0 ≤ lam / n := div_nonneg hlam (Nat.cast_nonneg n)
  rw [min_eq_right h1, max_eq_right h0]

/-- When $0 < \lambda < n$, `sparseERProb lam n` lies strictly in $(0, 1)$. -/
theorem sparseERProb_pos_lt_one {lam : ℝ} {n : ℕ} (hlam : 0 < lam) (hn : lam < n) :
    0 < (sparseERProb lam n : ℝ) ∧ (sparseERProb lam n : ℝ) < 1 := by
  have hn_pos : (0 : ℝ) < n := hlam.trans hn
  rw [coe_sparseERProb_of_le hlam.le hn.le]
  exact ⟨div_pos hlam hn_pos, (div_lt_one hn_pos).mpr hn⟩

/-- Sparse Erdős–Rényi random graph law $G(n, p_n)$ with $p_n = \lambda / n$. -/
@[expose] noncomputable def sparseERMeasure (lam : ℝ) (n : ℕ) :
    Measure (SimpleGraph (Fin n)) :=
  erdosRenyiMeasure (Fin n) (sparseERProb lam n)

/-- Definitional expansion of `sparseERMeasure`. -/
theorem sparseERMeasure_def (lam : ℝ) (n : ℕ) :
    sparseERMeasure lam n = erdosRenyiMeasure (Fin n) (sparseERProb lam n) := rfl

/-- `sparseERMeasure lam n` is a probability measure. -/
instance instIsProbabilityMeasureSparseERMeasure (lam : ℝ) (n : ℕ) :
    IsProbabilityMeasure (sparseERMeasure lam n) := by
  rw [sparseERMeasure_def]
  infer_instance

/-- Edge-tilting normalizing factor $\phi(p, t) = 1 - p + e^t p$. -/
@[expose] noncomputable def tiltedEdgePhi (p : unitInterval) (t : ℝ) : ℝ :=
  1 - (p : ℝ) + Real.exp t * (p : ℝ)

/-- Definitional expansion of `tiltedEdgePhi`. -/
theorem tiltedEdgePhi_def (p : unitInterval) (t : ℝ) :
    tiltedEdgePhi p t = 1 - (p : ℝ) + Real.exp t * (p : ℝ) := rfl

/-- `tiltedEdgePhi p t` is strictly positive for all `p : unitInterval` and `t : ℝ`. -/
theorem tiltedEdgePhi_pos (p : unitInterval) (t : ℝ) : 0 < tiltedEdgePhi p t := by
  rw [tiltedEdgePhi_def]
  by_cases hp : (p : ℝ) = 0
  · simp [hp]
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp)
    linarith [sub_nonneg.mpr p.2.2, mul_pos (Real.exp_pos t) hp_pos]

/-- Tilted edge probability $p(t) = \frac{e^t p}{1 - p + e^t p} \in [0, 1]$. -/
@[expose] noncomputable def tiltedEdgeProb (p : unitInterval) (t : ℝ) : unitInterval :=
  ⟨Real.exp t * (p : ℝ) / tiltedEdgePhi p t,
    div_nonneg (mul_nonneg (Real.exp_pos t).le p.2.1) (tiltedEdgePhi_pos p t).le,
    (div_le_one (tiltedEdgePhi_pos p t)).mpr (by
      rw [tiltedEdgePhi_def]; linarith [sub_nonneg.mpr p.2.2])⟩

/-- Definitional expansion of `tiltedEdgeProb`. -/
theorem tiltedEdgeProb_def (p : unitInterval) (t : ℝ) :
    (tiltedEdgeProb p t : ℝ) = Real.exp t * (p : ℝ) / tiltedEdgePhi p t := rfl

/-- `1 - (tiltedEdgeProb p t : ℝ) = (1 - (p : ℝ)) / tiltedEdgePhi p t`. -/
theorem one_sub_tiltedEdgeProb (p : unitInterval) (t : ℝ) :
    1 - (tiltedEdgeProb p t : ℝ) = (1 - (p : ℝ)) / tiltedEdgePhi p t := by
  rw [tiltedEdgeProb_def, one_sub_div (tiltedEdgePhi_pos p t).ne', tiltedEdgePhi_def]
  ring

/-- When `0 < (p : ℝ) < 1`, `(tiltedEdgeProb p t : ℝ)` is also strictly in `(0, 1)`. -/
theorem tiltedEdgeProb_pos_lt_one {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (t : ℝ) :
    0 < (tiltedEdgeProb p t : ℝ) ∧ (tiltedEdgeProb p t : ℝ) < 1 := by
  rw [tiltedEdgeProb_def]
  refine ⟨div_pos (mul_pos (Real.exp_pos t) hp0) (tiltedEdgePhi_pos p t), ?_⟩
  rw [div_lt_one (tiltedEdgePhi_pos p t), tiltedEdgePhi_def]
  linarith

private lemma discreteMeasurableSpace_simpleGraph (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  ⟨fun s ↦ by
    change MeasurableSpace.MeasurableSet' inferInstance s
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial⟩

/-- Exponential edge-tilting identity for any `erdosRenyiMeasure (Fin n) p` and any `f`:
$$\mathbb{E}_p[e^{t e(G)} f(G)] = \phi(p, t)^{\binom{n}{2}} \mathbb{E}_{p(t)}[f(G)].$$ -/
theorem integral_exp_edgeCount_mul (n : ℕ) (p : unitInterval) (t : ℝ)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, Real.exp (t * (edgeCount G : ℝ)) * f G ∂erdosRenyiMeasure (Fin n) p =
      (tiltedEdgePhi p t) ^ (n.choose 2) *
        ∫ G, f G ∂erdosRenyiMeasure (Fin n) (tiltedEdgeProb p t) := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  let ι := {e : Sym2 (Fin n) // ¬e.IsDiag}
  have hcard_ι : Fintype.card ι = n.choose 2 := by
    simpa [ι] using (Sym2.card_subtype_not_diag (α := Fin n))
  have hmap_int : ∀ (q : unitInterval) (g : SimpleGraph (Fin n) → ℝ),
      ∫ G, g G ∂erdosRenyiMeasure (Fin n) q =
        ∑' ω : ι → Bool,
          (∏ e : ι, if ω e then (q : ℝ) else 1 - (q : ℝ)) * g (edgeBoolEquiv (Fin n) ω) := by
    intro q g
    rw [erdosRenyiMeasure_def]
    change ∫ G, g G ∂(bernoulliHomMeasure ι q).map (edgeBoolMeasurableEquiv (Fin n)) = _
    rw [integral_map (edgeBoolMeasurableEquiv (Fin n)).measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    simpa [bernoulliHomMeasure_def] using
      integral_bernoulliProdMeasure_fintype (fun _ : ι ↦ q) (fun ω ↦ g (edgeBoolEquiv (Fin n) ω))
  rw [hmap_int p, hmap_int (tiltedEdgeProb p t)]
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  let S_true : Finset ι := Finset.univ.filter fun e ↦ ω e = true
  have hcard_edge : edgeCount (edgeBoolEquiv (Fin n) ω) = S_true.card := by
    rw [edgeCount]
    refine Finset.card_bij
      (fun e he ↦ ⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet _ (mem_edgeFinset.mp he)⟩)
      ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (edgeBoolEquiv_mem_edgeSet (Fin n) ω _).mp he⟩
    · intro e₁ _ e₂ _ h
      exact congrArg Subtype.val h
    · intro ⟨e, hnd⟩ he
      simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨e, ?_, rfl⟩
      rw [mem_edgeFinset]
      exact (edgeBoolEquiv_mem_edgeSet (Fin n) ω ⟨e, hnd⟩).mpr he
  have hprod_id : (∏ e : ι, if ω e then (p : ℝ) else 1 - (p : ℝ)) *
        Real.exp (t * (edgeCount (edgeBoolEquiv (Fin n) ω) : ℝ)) =
      (tiltedEdgePhi p t) ^ (n.choose 2) *
        ∏ e : ι, if ω e then (tiltedEdgeProb p t : ℝ) else 1 - (tiltedEdgeProb p t : ℝ) := by
    have hphi_pow : (tiltedEdgePhi p t) ^ (n.choose 2) = ∏ _e : ι, tiltedEdgePhi p t := by
      rw [Finset.prod_const, Finset.card_univ, hcard_ι]
    have hexp_prod : Real.exp (t * (edgeCount (edgeBoolEquiv (Fin n) ω) : ℝ)) =
        ∏ e : ι, if ω e then Real.exp t else 1 := by
      rw [hcard_edge, ← Finset.prod_filter (p := fun e ↦ ω e = true)
        (f := fun _ ↦ Real.exp t), Finset.prod_const, ← Real.exp_nat_mul]
      simp [S_true, mul_comm]
    rw [hphi_pow, hexp_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hne := (tiltedEdgePhi_pos p t).ne'
    cases hωe : ω e
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_sub_tiltedEdgeProb]
      rw [mul_div_cancel₀ _ hne]
    · simp only [↓reduceIte, tiltedEdgeProb_def]
      rw [mul_div_cancel₀ _ hne, mul_comm]
  calc
    (∏ e : ι, if ω e then (p : ℝ) else 1 - (p : ℝ)) *
        (Real.exp (t * (edgeCount (edgeBoolEquiv (Fin n) ω) : ℝ)) * f (edgeBoolEquiv (Fin n) ω))
      = ((∏ e : ι, if ω e then (p : ℝ) else 1 - (p : ℝ)) *
          Real.exp (t * (edgeCount (edgeBoolEquiv (Fin n) ω) : ℝ))) *
            f (edgeBoolEquiv (Fin n) ω) := by ring
    _ = ((tiltedEdgePhi p t) ^ (n.choose 2) *
          ∏ e : ι, if ω e then (tiltedEdgeProb p t : ℝ) else 1 - (tiltedEdgeProb p t : ℝ)) *
            f (edgeBoolEquiv (Fin n) ω) := by rw [hprod_id]
    _ = (tiltedEdgePhi p t) ^ (n.choose 2) *
          ((∏ e : ι, if ω e then (tiltedEdgeProb p t : ℝ) else 1 - (tiltedEdgeProb p t : ℝ)) *
            f (edgeBoolEquiv (Fin n) ω)) := by ring

/-- Critical-window inverse temperature $\beta_n(\theta) = \frac{1}{3} + \frac{\theta}{\log n}$. -/
@[expose] noncomputable def linearTiltingBeta (θ : ℝ) (n : ℕ) : ℝ :=
  1 / 3 + θ / Real.log n

/-- Definitional expansion of `linearTiltingBeta`. -/
theorem linearTiltingBeta_def (θ : ℝ) (n : ℕ) :
    linearTiltingBeta θ n = 1 / 3 + θ / Real.log n := rfl

/-- Linear-tilting Boltzmann weight $\exp(\beta \log n \cdot V_T(G))$. -/
@[expose] noncomputable def linearTiltingWeight (β : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (β * Real.log n * (triangleVertexCount G : ℝ))

/-- Definitional expansion of `linearTiltingWeight`. -/
theorem linearTiltingWeight_def (β : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    linearTiltingWeight β n G = Real.exp (β * Real.log n * (triangleVertexCount G : ℝ)) := rfl

/-- Positivity of `linearTiltingWeight`. -/
theorem linearTiltingWeight_pos (β : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    0 < linearTiltingWeight β n G :=
  Real.exp_pos _

/-- Linear-tilting partition function $Z_n(\beta) = \mathbb{E}[e^{\beta \log n \cdot V_T(G_n)}]$. -/
@[expose] noncomputable def linearTiltingPartition (lam β : ℝ) (n : ℕ) : ℝ :=
  ∫ G, linearTiltingWeight β n G ∂sparseERMeasure lam n

/-- Definitional expansion of `linearTiltingPartition`. -/
theorem linearTiltingPartition_def (lam β : ℝ) (n : ℕ) :
    linearTiltingPartition lam β n = ∫ G, linearTiltingWeight β n G ∂sparseERMeasure lam n := rfl

/-- Sum formula for `linearTiltingPartition` over $q \in \{0, \dots, n\}$. -/
theorem linearTiltingPartition_eq_sum (lam β : ℝ) (n : ℕ) :
    linearTiltingPartition lam β n =
      ∑ q ∈ Finset.range (n + 1),
        Real.exp (β * Real.log n * (q : ℝ)) *
          (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  rw [linearTiltingPartition_def, integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hpart : ∀ q ∈ Finset.range (n + 1),
      Real.exp (β * Real.log n * (q : ℝ)) *
        (sparseERMeasure lam n).real {G | triangleVertexCount G = q} =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
        (sparseERMeasure lam n).real {G} * linearTiltingWeight β n G := by
    intro q _
    have hset : {G : SimpleGraph (Fin n) | triangleVertexCount G = q} =
        ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
          ({G} : Set (SimpleGraph (Fin n))) := by
      ext G; simp
    rw [hset, measureReal_biUnion_finset
      (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G), Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [linearTiltingWeight_def, hG, mul_comm]
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · have huniv : (Finset.range (n + 1)).biUnion
        (fun q ↦ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q)) =
        Finset.univ := by
      ext G
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨triangleVertexCount G, ?_, rfl⟩⟩
      exact Nat.lt_succ_of_le (by simpa using triangleVertexCount_le_card G)
    rw [huniv]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [smul_eq_mul, measureReal_def]
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro G h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- `linearTiltingPartition lam β n` is strictly positive. -/
theorem linearTiltingPartition_pos (lam β : ℝ) (n : ℕ) : 0 < linearTiltingPartition lam β n := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  rw [linearTiltingPartition_def, integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hsum_pos : (0 : ℝ) < ∑ G : SimpleGraph (Fin n), (sparseERMeasure lam n).real {G} := by
    have huni : (Set.univ : Set (SimpleGraph (Fin n))) =
        ⋃ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), {G} := by ext; simp
    have htot : (sparseERMeasure lam n).real Set.univ = 1 := probReal_univ
    rw [huni, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G)] at htot
    linarith
  by_contra hle
  push Not at hle
  have hzero : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      (sparseERMeasure lam n).real {G} * linearTiltingWeight β n G = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun G _ ↦
      smul_nonneg measureReal_nonneg (linearTiltingWeight_pos β n G).le) |>.mp
      (le_antisymm hle (Finset.sum_nonneg fun G _ ↦
        smul_nonneg measureReal_nonneg (linearTiltingWeight_pos β n G).le))
  have hzero' : ∑ G : SimpleGraph (Fin n), (sparseERMeasure lam n).real {G} = 0 :=
    Finset.sum_eq_zero fun G hG ↦ by
      rcases mul_eq_zero.mp (hzero G hG) with h0 | h0
      · exact h0
      · exact absurd h0 (linearTiltingWeight_pos β n G).ne'
  linarith

/-- Linear-tilted exponential random graph probability measure $\mathbb{P}_\beta$. -/
@[expose] noncomputable def linearTiltingMeasure (lam β : ℝ) (n : ℕ) :
    Measure (SimpleGraph (Fin n)) :=
  ENNReal.ofReal ((linearTiltingPartition lam β n)⁻¹) •
    ((sparseERMeasure lam n).withDensity (fun G ↦ ENNReal.ofReal (linearTiltingWeight β n G)))

/-- Definitional expansion of `linearTiltingMeasure`. -/
theorem linearTiltingMeasure_def (lam β : ℝ) (n : ℕ) :
    linearTiltingMeasure lam β n =
      ENNReal.ofReal ((linearTiltingPartition lam β n)⁻¹) •
        ((sparseERMeasure lam n).withDensity
          (fun G ↦ ENNReal.ofReal (linearTiltingWeight β n G))) := rfl

/-- Expectation formula under `linearTiltingMeasure`. -/
theorem integral_linearTiltingMeasure (lam β : ℝ) (n : ℕ) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂linearTiltingMeasure lam β n =
      (linearTiltingPartition lam β n)⁻¹ *
        ∫ G, linearTiltingWeight β n G * f G ∂sparseERMeasure lam n := by
  have := discreteMeasurableSpace_simpleGraph n
  rw [linearTiltingMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (linearTiltingPartition_pos lam β n).le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (Measurable.of_discrete)
      (ae_of_all _ fun G ↦ ENNReal.ofReal_lt_top)]
  congr 2
  ext G
  rw [ENNReal.toReal_ofReal (linearTiltingWeight_pos β n G).le, smul_eq_mul]

/-- `linearTiltingMeasure lam β n` is a probability measure. -/
instance instIsProbabilityMeasureLinearTiltingMeasure (lam β : ℝ) (n : ℕ) :
    IsProbabilityMeasure (linearTiltingMeasure lam β n) := by
  constructor
  have := discreteMeasurableSpace_simpleGraph n
  rw [linearTiltingMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun G ↦ (linearTiltingWeight_pos β n G).le), ← linearTiltingPartition_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (linearTiltingPartition_pos lam β n).le),
    inv_mul_cancel₀ (linearTiltingPartition_pos lam β n).ne', ENNReal.ofReal_one]

/-- Real event probability under `linearTiltingMeasure`. -/
theorem linearTiltingMeasure_real_apply (lam β : ℝ) (n : ℕ) (A : Set (SimpleGraph (Fin n))) :
    (linearTiltingMeasure lam β n).real A =
      (linearTiltingPartition lam β n)⁻¹ *
        ∫ G, linearTiltingWeight β n G * A.indicator (1 : SimpleGraph (Fin n) → ℝ) G
          ∂sparseERMeasure lam n := by
  have := discreteMeasurableSpace_simpleGraph n
  rw [← integral_indicator_one (Set.toFinite A).measurableSet, integral_linearTiltingMeasure]

/-- Functional-tilting Boltzmann weight $\exp(n\log n \cdot g(V_T(G)/n))$. -/
@[expose] noncomputable def functionalTiltingWeight (g : ℝ → ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ℝ :=
  Real.exp ((n : ℝ) * Real.log n * g ((triangleVertexCount G : ℝ) / n))

/-- Definitional expansion of `functionalTiltingWeight`. -/
theorem functionalTiltingWeight_def (g : ℝ → ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    functionalTiltingWeight g n G =
      Real.exp ((n : ℝ) * Real.log n * g ((triangleVertexCount G : ℝ) / n)) := rfl

/-- Positivity of `functionalTiltingWeight`. -/
theorem functionalTiltingWeight_pos (g : ℝ → ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    0 < functionalTiltingWeight g n G :=
  Real.exp_pos _

/-- Functional-tilting partition function $Z_n(g)$. -/
@[expose] noncomputable def functionalTiltingPartition (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ G, functionalTiltingWeight g n G ∂sparseERMeasure lam n

/-- Definitional expansion of `functionalTiltingPartition`. -/
theorem functionalTiltingPartition_def (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    functionalTiltingPartition lam g n =
      ∫ G, functionalTiltingWeight g n G ∂sparseERMeasure lam n := rfl

/-- Sum formula for `functionalTiltingPartition` over $q \in \{0, \dots, n\}$. -/
theorem functionalTiltingPartition_eq_sum (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    functionalTiltingPartition lam g n =
      ∑ q ∈ Finset.range (n + 1),
        Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
          (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  rw [functionalTiltingPartition_def, integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hpart : ∀ q ∈ Finset.range (n + 1),
      Real.exp ((n : ℝ) * Real.log n * g ((q : ℝ) / n)) *
        (sparseERMeasure lam n).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
        (sparseERMeasure lam n).real {G} * functionalTiltingWeight g n G := by
    intro q _
    have hset : {G : SimpleGraph (Fin n) | triangleVertexCount G = q} =
        ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q),
          ({G} : Set (SimpleGraph (Fin n))) := by ext G; simp
    rw [hset, measureReal_biUnion_finset
      (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G), Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [functionalTiltingWeight_def, hG, mul_comm]
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · have huniv : (Finset.range (n + 1)).biUnion
        (fun q ↦ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ triangleVertexCount G = q)) =
        Finset.univ := by
      ext G
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨triangleVertexCount G, ?_, rfl⟩⟩
      exact Nat.lt_succ_of_le (by simpa using triangleVertexCount_le_card G)
    rw [huniv]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [smul_eq_mul, measureReal_def]
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro G h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- `functionalTiltingPartition lam g n` is strictly positive. -/
theorem functionalTiltingPartition_pos (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    0 < functionalTiltingPartition lam g n := by
  classical
  have := discreteMeasurableSpace_simpleGraph n
  rw [functionalTiltingPartition_def, integral_countable Integrable.of_finite]
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hsum_pos : (0 : ℝ) < ∑ G : SimpleGraph (Fin n), (sparseERMeasure lam n).real {G} := by
    have huni : (Set.univ : Set (SimpleGraph (Fin n))) =
        ⋃ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), {G} := by ext; simp
    have htot : (sparseERMeasure lam n).real Set.univ = 1 := probReal_univ
    rw [huni, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G _ ↦ measurableSet_singleton G)] at htot
    linarith
  by_contra hle
  push Not at hle
  have hzero : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      (sparseERMeasure lam n).real {G} * functionalTiltingWeight g n G = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun G _ ↦
      smul_nonneg measureReal_nonneg (functionalTiltingWeight_pos g n G).le) |>.mp
      (le_antisymm hle (Finset.sum_nonneg fun G _ ↦
        smul_nonneg measureReal_nonneg (functionalTiltingWeight_pos g n G).le))
  have hzero' : ∑ G : SimpleGraph (Fin n), (sparseERMeasure lam n).real {G} = 0 :=
    Finset.sum_eq_zero fun G hG ↦ by
      rcases mul_eq_zero.mp (hzero G hG) with h0 | h0
      · exact h0
      · exact absurd h0 (functionalTiltingWeight_pos g n G).ne'
  linarith

/-- Functional-tilting exponential random graph probability measure $\mathbb{P}_g$. -/
@[expose] noncomputable def functionalTiltingMeasure (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    Measure (SimpleGraph (Fin n)) :=
  ENNReal.ofReal ((functionalTiltingPartition lam g n)⁻¹) •
    ((sparseERMeasure lam n).withDensity (fun G ↦ ENNReal.ofReal (functionalTiltingWeight g n G)))

/-- Definitional expansion of `functionalTiltingMeasure`. -/
theorem functionalTiltingMeasure_def (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    functionalTiltingMeasure lam g n =
      ENNReal.ofReal ((functionalTiltingPartition lam g n)⁻¹) •
        ((sparseERMeasure lam n).withDensity
          (fun G ↦ ENNReal.ofReal (functionalTiltingWeight g n G))) := rfl

/-- Expectation formula under `functionalTiltingMeasure`. -/
theorem integral_functionalTiltingMeasure (lam : ℝ) (g : ℝ → ℝ) (n : ℕ)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂functionalTiltingMeasure lam g n =
      (functionalTiltingPartition lam g n)⁻¹ *
        ∫ G, functionalTiltingWeight g n G * f G ∂sparseERMeasure lam n := by
  have := discreteMeasurableSpace_simpleGraph n
  rw [functionalTiltingMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (functionalTiltingPartition_pos lam g n).le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (Measurable.of_discrete)
      (ae_of_all _ fun G ↦ ENNReal.ofReal_lt_top)]
  congr 2
  ext G
  rw [ENNReal.toReal_ofReal (functionalTiltingWeight_pos g n G).le, smul_eq_mul]

/-- `functionalTiltingMeasure lam g n` is a probability measure. -/
instance instIsProbabilityMeasureFunctionalTiltingMeasure (lam : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (functionalTiltingMeasure lam g n) := by
  constructor
  have := discreteMeasurableSpace_simpleGraph n
  rw [functionalTiltingMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun G ↦ (functionalTiltingWeight_pos g n G).le),
    ← functionalTiltingPartition_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (functionalTiltingPartition_pos lam g n).le),
    inv_mul_cancel₀ (functionalTiltingPartition_pos lam g n).ne', ENNReal.ofReal_one]

/-- Real event probability under `functionalTiltingMeasure`. -/
theorem functionalTiltingMeasure_real_apply (lam : ℝ) (g : ℝ → ℝ) (n : ℕ)
    (A : Set (SimpleGraph (Fin n))) :
    (functionalTiltingMeasure lam g n).real A =
      (functionalTiltingPartition lam g n)⁻¹ *
        ∫ G, functionalTiltingWeight g n G * A.indicator (1 : SimpleGraph (Fin n) → ℝ) G
          ∂sparseERMeasure lam n := by
  have := discreteMeasurableSpace_simpleGraph n
  rw [← integral_indicator_one (Set.toFinite A).measurableSet, integral_functionalTiltingMeasure]

end ERGMMeasures

/-! ### 3. Convergence in Probability and the Linear Variational Objective -/

section ConvergenceAndObjective

/-- Sequential convergence in probability of `X n` to deterministic limit `c` under `μ n`. -/
@[expose] def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)

/-- Definitional expansion of `TendstoInProb`. -/
theorem tendstoInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProb μ X c =
      (∀ ε > 0, Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)) := rfl

/-- Characterization of `TendstoInProb`. -/
@[simp]
theorem tendstoInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProb μ X c ↔
      ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) := Iff.rfl

/-- Constant-multiplication preservation for `TendstoInProb`. -/
theorem TendstoInProb.const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb μ X c) (a : ℝ) :
    TendstoInProb μ (fun n ω ↦ a * X n ω) (a * c) := by
  intro ε hε
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, sub_self, abs_zero]
    have hempty : ∀ n, {ω : Ω n | ε ≤ 0} = ∅ := fun _ ↦ by ext; simp [hε.not_ge]
    simp [hempty]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hsub : ∀ n, {ω : Ω n | ε ≤ |a * X n ω - a * c|} =
        {ω : Ω n | ε / |a| ≤ |X n ω - c|} := by
      intro n; ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← mul_sub, abs_mul, ← div_le_iff₀' ha_pos]
    simp_rw [hsub]
    exact hX (ε / |a|) (div_pos hε ha_pos)

/-- Addition preservation for `TendstoInProb`. -/
theorem TendstoInProb.add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {c d : ℝ}
    (hX : TendstoInProb μ X c) (hY : TendstoInProb μ Y d) :
    TendstoInProb μ (fun n ω ↦ X n ω + Y n ω) (c + d) := by
  intro ε hε
  have hsub : ∀ n, {ω : Ω n | ε ≤ |X n ω + Y n ω - (c + d)|} ⊆
      {ω : Ω n | ε / 2 ≤ |X n ω - c|} ∪ {ω : Ω n | ε / 2 ≤ |Y n ω - d|} := by
    intro n ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |X n ω + Y n ω - (c + d)| ≤ |X n ω - c| + |Y n ω - d| := by
      have : X n ω + Y n ω - (c + d) = (X n ω - c) + (Y n ω - d) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hle : ∀ n, (μ n).real {ω | ε ≤ |X n ω + Y n ω - (c + d)|} ≤
      (μ n).real {ω | ε / 2 ≤ |X n ω - c|} + (μ n).real {ω | ε / 2 ≤ |Y n ω - d|} :=
    fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
    (fun _ ↦ measureReal_nonneg) hle

/-- Negation preservation for `TendstoInProb`. -/
theorem TendstoInProb.neg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb μ X c) :
    TendstoInProb μ (fun n ω ↦ -X n ω) (-c) := by
  simpa using hX.const_mul (-1)

/-- Subtraction preservation for `TendstoInProb`. -/
theorem TendstoInProb.sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {c d : ℝ}
    (hX : TendstoInProb μ X c) (hY : TendstoInProb μ Y d) :
    TendstoInProb μ (fun n ω ↦ X n ω - Y n ω) (c - d) := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- Continuous mapping theorem for scalar `TendstoInProb`. -/
theorem TendstoInProb.continuousAt_comp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProb μ X c) {f : ℝ → ℝ} (hf : ContinuousAt f c) :
    TendstoInProb μ (fun n ω ↦ f (X n ω)) (f c) := by
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hsub : ∀ n, {ω : Ω n | ε ≤ |f (X n ω) - f c|} ⊆ {ω : Ω n | δ ≤ |X n ω - c|} := by
    intro n ω hω
    by_contra hnot
    have hlt : |X n ω - c| < δ := not_le.mp hnot
    have hfl : |f (X n ω) - f c| < ε := hmap hlt
    exact not_lt.mpr hω hfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ)
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n))

/-- Joint two-variable continuous mapping theorem for `TendstoInProb`. -/
theorem TendstoInProb.continuousAt_comp₂ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {c d : ℝ}
    (hX : TendstoInProb μ X c) (hY : TendstoInProb μ Y d)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousAt (fun z : ℝ × ℝ ↦ f z.1 z.2) (c, d)) :
    TendstoInProb μ (fun n ω ↦ f (X n ω) (Y n ω)) (f c d) := by
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hsub : ∀ n, {ω : Ω n | ε ≤ |f (X n ω) (Y n ω) - f c d|} ⊆
      {ω : Ω n | δ ≤ |X n ω - c|} ∪ {ω : Ω n | δ ≤ |Y n ω - d|} := by
    intro n ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hdist : dist (X n ω, Y n ω) (c, d) < δ :=
      max_lt (Real.dist_eq _ _ ▸ hnot.1) (Real.dist_eq _ _ ▸ hnot.2)
    have hfl : |f (X n ω) (Y n ω) - f c d| < ε := hmap hdist
    exact not_lt.mpr hω hfl
  have hle : ∀ n, (μ n).real {ω | ε ≤ |f (X n ω) (Y n ω) - f c d|} ≤
      (μ n).real {ω | δ ≤ |X n ω - c|} + (μ n).real {ω | δ ≤ |Y n ω - d|} :=
    fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX δ hδ).add (hY δ hδ)) (fun _ ↦ measureReal_nonneg) hle

/-- Variational objective $\Lambda(a, \theta, \lambda)$ of Theorem `thm-linear-tilting-ERG`. -/
@[expose] noncomputable def linearLambda (a θ lam : ℝ) : ℝ :=
  θ * a - (1 - a) * Real.log (1 - a) - (1 / 3 : ℝ) * a * Real.log ((1 / 3 : ℝ) * a) -
    (2 / 3 : ℝ) * a - (1 / 3 : ℝ) * a * Real.log 6 + a * Real.log lam

/-- Definitional expansion of `linearLambda`. -/
theorem linearLambda_def (a θ lam : ℝ) :
    linearLambda a θ lam =
      θ * a - (1 - a) * Real.log (1 - a) - (1 / 3 : ℝ) * a * Real.log ((1 / 3 : ℝ) * a) -
        (2 / 3 : ℝ) * a - (1 / 3 : ℝ) * a * Real.log 6 + a * Real.log lam := rfl

/-- Maximum value $\max_{a \in [0, 1]} \Lambda(a, \theta, \lambda)$. -/
@[expose] noncomputable def lambdaStarMax (θ lam : ℝ) : ℝ :=
  sSup ((fun a ↦ linearLambda a θ lam) '' Set.Icc 0 1)

/-- Definitional expansion of `lambdaStarMax`. -/
theorem lambdaStarMax_def (θ lam : ℝ) :
    lambdaStarMax θ lam = sSup ((fun a ↦ linearLambda a θ lam) '' Set.Icc 0 1) := rfl

end ConvergenceAndObjective

end Papers.arxiv_2406_17390
