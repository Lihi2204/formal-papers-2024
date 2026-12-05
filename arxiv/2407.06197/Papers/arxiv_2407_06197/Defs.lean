module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Section 2.1–2.2: Communities and Optimal Transportation on Graphs

This module formalizes Subsections 2.1 and 2.2 of Bourni–Maroulas–Rengaswami (`arXiv:2407.06197v1`):

1. **Subsection 2.1 (Definitions)**:
   - Communities as nonempty complete subgraphs (cliques) `IsCommunity G C` and graph partitions
     into communities `CommunityPartition G ι`.
   - Intracommunity edges `IsIntracommunityEdge` and intercommunity edges `IsIntercommunityEdge`,
     together with the finite sets of intercommunity edges `intercommunityEdgesBetween G C₁ C₂`
     ($k_1$), `intercommunityEdgesOutside G C₁ C₂` ($k_2$), and
     `incidentIntercommunityEdges G C₁ C₂` ($k = k_1 + k_2$).
2. **Subsection 2.2 (Optimal Transportation on Graphs)**:
   - Finite probability distributions on vertices (`MeasureTheory.IsWeightVec` and `graphMeasure`),
     discrete transference plans (`MeasureTheory.IsDiscreteCoupling`), and the 1-Wasserstein
     distance `graphWasserstein` (Equation (1), `\label{eqn:was_inf}`).
   - **Proposition 2.1**: On a connected finite graph, the 1-Wasserstein distance defines a metric
     space on the set of probability distributions on $\mathcal{V}$ (`metricSpaceProbDist`).
   - Equivalence of `1`-Lipschitz functions with respect to shortest-path distance and functions
     varying by at most `1` across adjacent vertices (`lipschitz_dist_iff_adj_bound`).
   - **Proposition 2.2**: Kantorovich–Rubinstein duality (Equation (2), `\label{eqn:was_sup}`) and
     existence of an optimal Kantorovich potential (`IsKantorovichPotential`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06197

open MeasureTheory SimpleGraph Set
open scoped BigOperators ENNReal NNReal Sym2

variable {V : Type*}

/-! ### Subsection 2.1: Communities, Intracommunity Edges, and Intercommunity Edges -/

/-- A subset `C : Finset V` of vertices is a **community** of `G` (Subsection 2.1, Definition 1) if
it is nonempty and induces a maximally connected (complete) subgraph of `G`, i.e., every pair of
distinct vertices in `C` is adjacent in `G`. -/
def IsCommunity (G : SimpleGraph V) (C : Finset V) : Prop :=
  C.Nonempty ∧ (C : Set V).Pairwise G.Adj

/-- Definitional unfolding of `IsCommunity`. -/
theorem isCommunity_def (G : SimpleGraph V) (C : Finset V) :
    IsCommunity G C = (C.Nonempty ∧ (C : Set V).Pairwise G.Adj) := rfl

/-- Characterization of `IsCommunity`. -/
@[simp, grind =]
theorem isCommunity_iff (G : SimpleGraph V) (C : Finset V) :
    IsCommunity G C ↔ C.Nonempty ∧ (C : Set V).Pairwise G.Adj := Iff.rfl

/-- Every community is nonempty. -/
theorem IsCommunity.nonempty {G : SimpleGraph V} {C : Finset V} (hC : IsCommunity G C) :
    C.Nonempty := hC.1

/-- Any two distinct vertices in a community are adjacent in `G`. -/
theorem IsCommunity.adj_of_mem {G : SimpleGraph V} {C : Finset V} (hC : IsCommunity G C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : G.Adj u v :=
  hC.2 hu hv hne

/-- Inside a community `C`, every vertex of `C.erase x` is adjacent to `x ∈ C`. -/
theorem IsCommunity.erase_subset_neighborFinset [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {C : Finset V} (hC : IsCommunity G C) {x : V} (hx : x ∈ C) :
    C.erase x ⊆ G.neighborFinset x := fun z hz ↦
  (G.mem_neighborFinset x z).2
    (hC.adj_of_mem hx (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm)

/-- A **community partition** of a finite graph `G` decomposes the vertex set `V` into pairwise
disjoint communities `community i` (`i : ι`). -/
structure CommunityPartition (G : SimpleGraph V) (ι : Type*) [Fintype V] where
  /-- The vertex finset of the `i`-th community. -/
  community : ι → Finset V
  /-- Each `community i` is a community (nonempty clique) of `G`. -/
  isCommunity : ∀ i : ι, IsCommunity G (community i)
  /-- Distinct communities are vertex-disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (community i) (community j)
  /-- Every vertex of `G` belongs to some community. -/
  cover : ∀ v : V, ∃ i : ι, v ∈ community i

namespace CommunityPartition

variable {G : SimpleGraph V} {ι : Type*} [Fintype V] (P : CommunityPartition G ι)

/-- The community index containing a vertex `v` is unique. -/
theorem eq_of_mem_of_mem {i j : ι} {v : V}
    (hi : v ∈ P.community i) (hj : v ∈ P.community j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.1 (P.pairwise_disjoint hne) hi hj

end CommunityPartition

/-- An edge `e ∈ G.edgeSet` is an **intracommunity edge** (Subsection 2.1, Definition 3) if both of
its endpoints lie in the same community `P.community i`. -/
def IsIntracommunityEdge (G : SimpleGraph V) {ι : Type*} [Fintype V]
    (P : CommunityPartition G ι) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ i : ι, ∀ v ∈ e, v ∈ P.community i

/-- An edge `e ∈ G.edgeSet` is an **intercommunity edge** (Subsection 2.1, Definition 2) if its
endpoints lie in two distinct communities `P.community i` and `P.community j` (`i ≠ j`). -/
def IsIntercommunityEdge (G : SimpleGraph V) {ι : Type*} [Fintype V]
    (P : CommunityPartition G ι) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧
    ∃ i j : ι, i ≠ j ∧ ∃ u ∈ P.community i, ∃ v ∈ P.community j, e = s(u, v)

/-- Every edge of `G` is either an intracommunity edge or an intercommunity edge. -/
theorem isIntracommunityEdge_or_isIntercommunityEdge {G : SimpleGraph V} {ι : Type*} [Fintype V]
    (P : CommunityPartition G ι) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsIntracommunityEdge G P e ∨ IsIntercommunityEdge G P e := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨i, hu⟩ := P.cover u
    obtain ⟨j, hv⟩ := P.cover v
    by_cases hij : i = j
    · subst hij
      refine Or.inl ⟨he, i, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
    · exact Or.inr ⟨he, i, j, hij, u, hu, v, hv, rfl⟩

/-- No edge is simultaneously an intracommunity edge and an intercommunity edge. -/
theorem not_isIntracommunityEdge_and_isIntercommunityEdge {G : SimpleGraph V} {ι : Type*}
    [Fintype V] (P : CommunityPartition G ι) (e : Sym2 V) :
    ¬ (IsIntracommunityEdge G P e ∧ IsIntercommunityEdge G P e) := by
  rintro ⟨⟨_, k, hk⟩, ⟨_, i, j, hij, u, hu, v, hv, rfl⟩⟩
  have hik : i = k := P.eq_of_mem_of_mem hu (hk u (Sym2.mem_mk_left u v))
  have hjk : j = k := P.eq_of_mem_of_mem hv (hk v (Sym2.mem_mk_right u v))
  exact hij (hik.trans hjk.symm)

/-- The finite set of intercommunity edges of `G` with one endpoint in `C₁` and the other in `C₂`
(whose cardinality is $k_1$ in Section 4). -/
def intercommunityEdgesBetween [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C₁ C₂ : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ C₁, ∃ v ∈ C₂, e = s(u, v)

/-- Membership in `intercommunityEdgesBetween`. -/
@[simp]
theorem mem_intercommunityEdgesBetween [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C₁ C₂ : Finset V) (e : Sym2 V) :
    e ∈ intercommunityEdgesBetween G C₁ C₂ ↔
      e ∈ G.edgeFinset ∧ ∃ u ∈ C₁, ∃ v ∈ C₂, e = s(u, v) :=
  Finset.mem_filter

/-- The finite set of edges of `G` joining a vertex in `C₁ ∪ C₂` to a vertex outside `C₁ ∪ C₂`
(whose cardinality is $k_2$ in Section 4). -/
def intercommunityEdgesOutside [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C₁ C₂ : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    ∃ u ∈ C₁ ∪ C₂, ∃ v ∈ Finset.univ \ (C₁ ∪ C₂), e = s(u, v)

/-- Membership in `intercommunityEdgesOutside`. -/
@[simp]
theorem mem_intercommunityEdgesOutside [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C₁ C₂ : Finset V) (e : Sym2 V) :
    e ∈ intercommunityEdgesOutside G C₁ C₂ ↔
      e ∈ G.edgeFinset ∧ ∃ u ∈ C₁ ∪ C₂, ∃ v ∈ Finset.univ \ (C₁ ∪ C₂), e = s(u, v) := by
  unfold intercommunityEdgesOutside
  convert Finset.mem_filter

/-- The total set of intercommunity edges either between `C₁` and `C₂` or from any other community
to `C₁` or `C₂` (whose cardinality is $k = k_1 + k_2$ in Theorem 1.1 and Section 4). -/
def incidentIntercommunityEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C₁ C₂ : Finset V) : Finset (Sym2 V) :=
  intercommunityEdgesBetween G C₁ C₂ ∪ intercommunityEdgesOutside G C₁ C₂

/-- Membership in `incidentIntercommunityEdges`. -/
@[simp]
theorem mem_incidentIntercommunityEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C₁ C₂ : Finset V) (e : Sym2 V) :
    e ∈ incidentIntercommunityEdges G C₁ C₂ ↔
      e ∈ intercommunityEdgesBetween G C₁ C₂ ∨ e ∈ intercommunityEdgesOutside G C₁ C₂ :=
  Finset.mem_union

/-- `intercommunityEdgesBetween` and `intercommunityEdgesOutside` are always disjoint. -/
theorem disjoint_intercommunityEdgesBetween_outside [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) :
    Disjoint (intercommunityEdgesBetween G C₁ C₂) (intercommunityEdgesOutside G C₁ C₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨_, u₁, hu₁, v₁, hv₁, rfl⟩ := (mem_intercommunityEdgesBetween G C₁ C₂ e).1 he₁
  obtain ⟨_, u₂, hu₂, v₂, hv₂, heq⟩ := (mem_intercommunityEdgesOutside G C₁ C₂ _).1 he₂
  have hv₂_not : v₂ ∉ C₁ ∪ C₂ := (Finset.mem_sdiff.1 hv₂).2
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv₂_not (Finset.mem_union_right C₁ hv₁)
  · exact hv₂_not (Finset.mem_union_left C₂ hu₁)

/-- Decomposition $k = k_1 + k_2$ of the total count of incident intercommunity edges. -/
theorem card_incidentIntercommunityEdges_eq_add [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C₁ C₂ : Finset V) :
    (incidentIntercommunityEdges G C₁ C₂).card =
      (intercommunityEdgesBetween G C₁ C₂).card + (intercommunityEdgesOutside G C₁ C₂).card :=
  Finset.card_union_of_disjoint (disjoint_intercommunityEdgesBetween_outside G C₁ C₂)

/-- When `C₁` and `C₂` cover all vertices of `G` (the two-community setting of Corollary 1.3),
there are no outside intercommunity edges ($k_2 = 0$). -/
theorem intercommunityEdgesOutside_eq_empty_of_union_eq_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C₁ C₂ : Finset V}
    (hcov : C₁ ∪ C₂ = Finset.univ) :
    intercommunityEdgesOutside G C₁ C₂ = ∅ := by
  ext e
  simp [hcov]

/-- When `C₁ ∪ C₂ = Finset.univ`, `incidentIntercommunityEdges` reduces to
`intercommunityEdgesBetween`. -/
theorem incidentIntercommunityEdges_eq_between_of_union_eq_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C₁ C₂ : Finset V}
    (hcov : C₁ ∪ C₂ = Finset.univ) :
    incidentIntercommunityEdges G C₁ C₂ = intercommunityEdgesBetween G C₁ C₂ := by
  rw [incidentIntercommunityEdges, intercommunityEdgesOutside_eq_empty_of_union_eq_univ G hcov,
    Finset.union_empty]

/-! ### Subsection 2.2: Optimal Transportation on Graphs -/

section OptimalTransport

variable [Fintype V] (G : SimpleGraph V)

/-- The finite probability measure on `G.WithGraphMetric` induced by a weight function
`μ : V → ℝ`. -/
def graphMeasure (μ : V → ℝ) : Measure (G.WithGraphMetric) :=
  MeasureTheory.finiteProbMeasure (G.toGraphMetric) μ

/-- Definitional equation for `graphMeasure`. -/
theorem graphMeasure_def (μ : V → ℝ) :
    graphMeasure G μ = MeasureTheory.finiteProbMeasure (G.toGraphMetric) μ := rfl

/-- For a valid weight vector `μ`, `graphMeasure G μ` is a probability measure. -/
theorem isProbabilityMeasure_graphMeasure {μ : V → ℝ} (hμ : MeasureTheory.IsWeightVec μ) :
    IsProbabilityMeasure (graphMeasure G μ) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure (G.toGraphMetric) hμ

/-- The real-valued 1-Wasserstein distance $W(\mu, \nu) = W_1(\mu, \nu)$ between two probability
weight vectors on `G`. -/
def graphWasserstein (μ ν : V → ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 1 (graphMeasure G μ) (graphMeasure G ν)).toReal

/-- Definitional equation for `graphWasserstein`. -/
theorem graphWasserstein_def (μ ν : V → ℝ) :
    graphWasserstein G μ ν =
      (TauCeti.wassersteinEDist 1 (graphMeasure G μ) (graphMeasure G ν)).toReal := rfl

/-- The transportation cost $\sum_{i,j} \pi_{ij} d(i,j)$ of a discrete transference plan
`W : V → V → ℝ` on `G`. -/
def planCost (W : V → V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ)

/-- Definitional equation for `planCost`. -/
theorem planCost_def (W : V → V → ℝ) :
    planCost G W = ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ) := rfl

/-- Nonnegativity of `planCost` for any nonnegative matrix `W`. -/
theorem planCost_nonneg {W : V → V → ℝ} (hW : ∀ u v, 0 ≤ W u v) :
    0 ≤ planCost G W :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (hW u v) (Nat.cast_nonneg _)

private lemma sum_ofReal_mul_edist_eq_ofReal_planCost {μ ν : V → ℝ} {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling μ ν W)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    (∑ u : V, ∑ v : V,
      ENNReal.ofReal (W u v) * EDist.edist (G.toGraphMetric u) (G.toGraphMetric v)) =
      ENNReal.ofReal (planCost G W) := by
  rw [planCost_def, ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h0 : W u v = 0
  · simp [h0]
  · have hpos : 0 < W u v := lt_of_le_of_ne (hW.nonneg u v) (Ne.symm h0)
    have hμu : 0 < μ u := lt_of_lt_of_le hpos (hW.le_left u v)
    have hνv : 0 < ν v := lt_of_lt_of_le hpos (hW.le_right u v)
    have hr := hreach u v hμu hνv
    rw [edist_withGraphMetric, ofGraphMetric_toGraphMetric, ofGraphMetric_toGraphMetric,
      ← hr.coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.ofReal_mul (hW.nonneg u v),
      ENNReal.ofReal_natCast]

/-- Under pairwise reachability of the supports of `μ` and `ν`, every discrete coupling bounds
`wassersteinEDist 1 (graphMeasure G μ) (graphMeasure G ν)` in `ℝ≥0∞`. -/
theorem wassersteinEDist_graphMeasure_le_ofReal_planCost {μ ν : V → ℝ} {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling μ ν W)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    TauCeti.wassersteinEDist 1 (graphMeasure G μ) (graphMeasure G ν) ≤
      ENNReal.ofReal (planCost G W) := by
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top G.toGraphMetric G.toGraphMetric hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rwa [← graphMeasure_def, ← graphMeasure_def,
    sum_ofReal_mul_edist_eq_ofReal_planCost G hW hreach] at hle

/-- Under pairwise reachability of the supports of `μ` and `ν`, `wassersteinEDist 1` is finite. -/
theorem wassersteinEDist_graphMeasure_ne_top {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    TauCeti.wassersteinEDist 1 (graphMeasure G μ) (graphMeasure G ν) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_graphMeasure_le_ofReal_planCost G
      (MeasureTheory.isDiscreteCoupling_mul hμ hν) hreach)

/-- **Primal upper bound (Equation (1))**: For any transference plan `W` between `μ` and `ν`,
`graphWasserstein G μ ν ≤ planCost G W`. -/
theorem graphWasserstein_le_planCost {μ ν : V → ℝ} {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling μ ν W)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    graphWasserstein G μ ν ≤ planCost G W := by
  rw [graphWasserstein_def, ← ENNReal.toReal_ofReal (planCost_nonneg G hW.nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_graphMeasure_le_ofReal_planCost G hW hreach)

/-- **Primal attainment**: There exists an optimal transference plan `W` attaining
`graphWasserstein G μ ν = planCost G W`. -/
theorem exists_isDiscreteCoupling_planCost_eq_graphWasserstein {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    ∃ W : V → V → ℝ, MeasureTheory.IsDiscreteCoupling μ ν W ∧
      planCost G W = graphWasserstein G μ ν := by
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top G.toGraphMetric G.toGraphMetric hμ hν
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
  rw [← graphMeasure_def, ← graphMeasure_def,
    sum_ofReal_mul_edist_eq_ofReal_planCost G hW hreach] at hWeq
  refine ⟨W, hW, ?_⟩
  rw [graphWasserstein_def, hWeq, ENNReal.toReal_ofReal (planCost_nonneg G hW.nonneg)]

/-- **Equation (1) (`\label{eqn:was_inf}`)**: The 1-Wasserstein distance is the infimum of
$\sum_{i,j} \pi_{ij} d(i,j)$ over all transference plans between $\mu$ and $\nu$. -/
theorem graphWasserstein_eq_sInf_planCost {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    graphWasserstein G μ ν =
      sInf { r : ℝ | ∃ W : V → V → ℝ,
        MeasureTheory.IsDiscreteCoupling μ ν W ∧ r = planCost G W } := by
  obtain ⟨W₀, hW₀, hcost₀⟩ :=
    exists_isDiscreteCoupling_planCost_eq_graphWasserstein G hμ hν hreach
  symm
  refine IsLeast.csInf_eq ⟨⟨W₀, hW₀, hcost₀.symm⟩, ?_⟩
  rintro r ⟨W, hW, rfl⟩
  exact graphWasserstein_le_planCost G hW hreach

omit [Fintype V] in
/-- Equivalence of the two definitions of a `1`-Lipschitz function on a combinatorial graph
(Subsection 2.2, p. 4): $|f(x) - f(y)| \le d(x,y)$ for all reachable pairs $(x,y)$ if and only if
$|f(x) - f(y)| \le 1$ for all adjacent vertices $x \sim y$. -/
theorem lipschitz_dist_iff_adj_bound (f : V → ℝ) :
    (∀ x y : V, G.Reachable x y → |f x - f y| ≤ (G.dist x y : ℝ)) ↔
      (∀ x y : V, G.Adj x y → |f x - f y| ≤ 1) := by
  constructor
  · intro hf x y hxy
    simpa [SimpleGraph.dist_eq_one_iff_adj.2 hxy] using hf x y hxy.reachable
  · intro hf x y hxy
    obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
    rw [← hp]
    exact G.abs_sub_le_walk_length_of_adj_bound hf p

omit [Fintype V] in
/-- On a preconnected graph, $|f(x) - f(y)| \le d(x,y)$ for all $x, y$ is equivalent to
$|f(x) - f(y)| \le 1$ on all edges. -/
theorem lipschitz_dist_iff_adj_bound_of_preconnected (hconn : G.Preconnected) (f : V → ℝ) :
    (∀ x y : V, |f x - f y| ≤ (G.dist x y : ℝ)) ↔
      (∀ x y : V, G.Adj x y → |f x - f y| ≤ 1) := by
  rw [← lipschitz_dist_iff_adj_bound G f]
  exact ⟨fun h x y _ ↦ h x y, fun h x y ↦ h x y (hconn x y)⟩

/-- For any discrete coupling `W` of `μ` and `ν` and any function `f : V → ℝ`,
$\sum_{z} f(z)(\mu(z) - \nu(z)) = \sum_{u,v} W_{uv} (f(u) - f(v))$. -/
theorem sum_mul_sub_eq_sum_coupling {μ ν : V → ℝ} {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling μ ν W) (f : V → ℝ) :
    (∑ z : V, f z * (μ z - ν z)) = ∑ u : V, ∑ v : V, W u v * (f u - f v) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ u : V, f u * μ u) = ∑ u : V, ∑ v : V, W u v * f u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hW.sum_snd u, ← Finset.sum_mul, mul_comm]
  have h2 : (∑ v : V, f v * ν v) = ∑ u : V, ∑ v : V, W u v * f v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hW.sum_fst v, ← Finset.sum_mul, mul_comm]
  rw [h1, h2]

/-- **Weak Kantorovich–Rubinstein duality (Equation (2))**: For every edge-`1`-Lipschitz function
`f : V → ℝ`, $\sum_{z \in G} f(z)(\mu(z) - \nu(z)) \le W(\mu, \nu)$. -/
theorem sum_mul_sub_le_graphWasserstein {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v)
    {f : V → ℝ} (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∑ z : V, f z * (μ z - ν z) ≤ graphWasserstein G μ ν := by
  obtain ⟨W, hW, hWeq⟩ :=
    exists_isDiscreteCoupling_planCost_eq_graphWasserstein G hμ hν hreach
  rw [← hWeq, planCost_def, sum_mul_sub_eq_sum_coupling hW f]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h0 : W u v = 0
  · simp [h0]
  · have hpos : 0 < W u v := lt_of_le_of_ne (hW.nonneg u v) (Ne.symm h0)
    have hμu : 0 < μ u := lt_of_lt_of_le hpos (hW.le_left u v)
    have hνv : 0 < ν v := lt_of_lt_of_le hpos (hW.le_right u v)
    have hdist := (lipschitz_dist_iff_adj_bound G f).2 hf u v (hreach u v hμu hνv)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdist) (hW.nonneg u v)

/-- If a discrete coupling `W` satisfies `(G.dist u v : ℝ) ≤ f u - f v` on its support, then
`planCost G W ≤ ∑ z, f z * (μ z - ν z)`. -/
theorem planCost_le_sum_mul_sub_of_dist_le {μ ν : V → ℝ} {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling μ ν W) {f : V → ℝ}
    (hdist : ∀ u v, W u v ≠ 0 → (G.dist u v : ℝ) ≤ f u - f v) :
    planCost G W ≤ ∑ z : V, f z * (μ z - ν z) := by
  rw [planCost_def, sum_mul_sub_eq_sum_coupling hW f]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h0 : W u v = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (hdist u v h0) (hW.nonneg u v)

private noncomputable def weightVecToPMF {μ : V → ℝ} (hμ : MeasureTheory.IsWeightVec μ) :
    PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (μ v)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hμ.nonneg v), hμ.sum_eq_one,
      ENNReal.ofReal_one]

private lemma weightVecToPMF_toReal {μ : V → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (v : V) :
    (weightVecToPMF hμ v).toReal = μ v :=
  ENNReal.toReal_ofReal (hμ.nonneg v)

/-- A function `f : V → ℝ` is a **Kantorovich potential** between `μ` and `ν` on `G`
(Subsection 2.2, p. 4) if it is `1`-Lipschitz and achieves $\sum_{z \in G} f(z)(\mu(z) - \nu(z)) =
W(\mu, \nu)$. -/
def IsKantorovichPotential (μ ν : V → ℝ) (f : V → ℝ) : Prop :=
  (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
    ∑ z : V, f z * (μ z - ν z) = graphWasserstein G μ ν

/-- **Attainment of Kantorovich potential**: On a connected finite graph, for any two probability
weight vectors `μ, ν`, there exists a Kantorovich potential `f : V → ℝ` achieving `W(μ, ν)`. -/
theorem exists_isKantorovichPotential (hconn : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    ∃ f : V → ℝ, IsKantorovichPotential G μ ν f := by
  classical
  have : Nonempty V := hconn.nonempty
  have hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v := fun u v _ _ ↦ hconn.preconnected u v
  let c : V × V → ℝ := fun p ↦ (G.dist p.1 p.2 : ℝ)
  obtain ⟨A, φ, ψ, hAmin, hfeas, heq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue c (weightVecToPMF hμ) (weightVecToPMF hν)
  have hA_coup : MeasureTheory.IsDiscreteCoupling μ ν (fun u v ↦ A.toRealFun (u, v)) :=
    ⟨fun u v ↦ A.toRealFun_nonneg (u, v),
      fun u ↦ by simpa [weightVecToPMF_toReal] using A.sum_toRealFun_row u,
      fun v ↦ by simpa [weightVecToPMF_toReal] using A.sum_toRealFun_col v⟩
  have hAcost_eq : A.cost c = planCost G (fun u v ↦ A.toRealFun (u, v)) := by
    rw [A.cost_def, planCost_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  have hW_le_A : graphWasserstein G μ ν ≤ A.cost c :=
    hAcost_eq.symm ▸ graphWasserstein_le_planCost G hA_coup hreach
  obtain ⟨Wopt, hWopt, hWopt_eq⟩ :=
    exists_isDiscreteCoupling_planCost_eq_graphWasserstein G hμ hν hreach
  let Aopt : TauCeti.TransportMatrix (weightVecToPMF hμ) (weightVecToPMF hν) :=
    TauCeti.TransportMatrix.ofRealFun (f := fun p ↦ Wopt p.1 p.2)
      ⟨fun p ↦ hWopt.nonneg p.1 p.2,
        fun u ↦ by simpa [weightVecToPMF_toReal] using hWopt.sum_snd u,
        fun v ↦ by simpa [weightVecToPMF_toReal] using hWopt.sum_fst v⟩
  have hA_le_W : A.cost c ≤ graphWasserstein G μ ν := by
    refine (hAmin Aopt).trans ?_
    rw [← hWopt_eq, TauCeti.TransportMatrix.cost_ofRealFun, planCost_def, Fintype.sum_prod_type]
    exact le_of_eq (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _)
  have hcost_eq : A.cost c = graphWasserstein G μ ν := le_antisymm hA_le_W hW_le_A
  have hS : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨u₀⟩ := hconn.nonempty
  let f : V → ℝ := G.graphInfPotential hS u₀ (fun y ↦ ψ y.1)
  have hlip := G.lipschitz_graphInfPotential hS u₀ (fun y ↦ ψ y.1)
  refine ⟨f, hlip, le_antisymm (sum_mul_sub_le_graphWasserstein G hμ hν hreach hlip) ?_⟩
  rw [← hcost_eq, heq, TauCeti.finiteDualValue_def]
  simp only [weightVecToPMF_toReal, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ x : V, μ x * φ x) ≤ ∑ x : V, f x * μ x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_comm (f x) (μ x)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.nonneg x)
    dsimp only [f]
    rw [G.graphInfPotential_of_reachable hS u₀ _ (hconn.preconnected u₀ x)]
    exact Finset.le_inf' _ _ fun y _ ↦ by linarith [hfeas x y.1]
  have h2 : (∑ y : V, ν y * ψ y) ≤ -(∑ y : V, f y * ν y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [mul_comm (f y) (ν y), ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hν.nonneg y)
    dsimp only [f]
    rw [G.graphInfPotential_of_reachable hS u₀ _ (hconn.preconnected u₀ y)]
    have hle := Finset.inf'_le
      (fun z : (Finset.univ : Finset V) ↦ (G.dist y z.1 : ℝ) - ψ z.1)
      (Finset.mem_univ ⟨y, Finset.mem_univ y⟩)
    simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle
    linarith
  linarith

/-- **Proposition 2.2 (`\label{eqn:was_sup}`)**: On a connected finite graph,
$W(\mu, \nu) = \sup_{f \in \mathcal{F}} \sum_{z \in G} f(z)(\mu(z) - \nu(z))$ where $\mathcal{F}$
is the set of `1`-Lipschitz functions on `G`. -/
theorem prop_kantorovich_rubinstein_duality (hconn : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    graphWasserstein G μ ν =
      sSup { r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
        r = ∑ z : V, f z * (μ z - ν z) } := by
  obtain ⟨f, hlip, hf⟩ := exists_isKantorovichPotential G hconn hμ hν
  symm
  refine IsGreatest.csSup_eq ⟨⟨f, hlip, hf.symm⟩, ?_⟩
  rintro r ⟨g, hglip, rfl⟩
  exact sum_mul_sub_le_graphWasserstein G hμ hν (fun u v _ _ ↦ hconn.preconnected u v) hglip

/-! #### Proposition 2.1: The Set of Probability Distributions on $\mathcal{V}$ is a Metric Space -/

variable (V) in
/-- The type of probability distributions (weight vectors) on the vertex set `V`. -/
def ProbDist : Type _ :=
  { μ : V → ℝ // MeasureTheory.IsWeightVec μ }

/-- Symmetry of `graphWasserstein`. -/
theorem graphWasserstein_comm {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hreach : ∀ u v, 0 < μ u → 0 < ν v → G.Reachable u v) :
    graphWasserstein G μ ν = graphWasserstein G ν μ := by
  have hreach' : ∀ u v, 0 < ν u → 0 < μ v → G.Reachable u v :=
    fun u v hνu hμv ↦ (hreach v u hμv hνu).symm
  have hle : ∀ {a b : V → ℝ} (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b)
      (hr : ∀ u v, 0 < a u → 0 < b v → G.Reachable u v)
      (hr' : ∀ u v, 0 < b u → 0 < a v → G.Reachable u v),
      graphWasserstein G b a ≤ graphWasserstein G a b := fun {a b} ha hb hr hr' ↦ by
    obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_planCost_eq_graphWasserstein G ha hb hr
    rw [← hWeq]
    refine (graphWasserstein_le_planCost G (MeasureTheory.isDiscreteCoupling_symm hW) hr').trans_eq
      ?_
    rw [planCost_def, planCost_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [SimpleGraph.dist_comm]
  exact le_antisymm (hle hν hμ hreach' hreach) (hle hμ hν hreach hreach')

/-- Nonnegativity of `graphWasserstein`. -/
theorem graphWasserstein_nonneg (μ ν : V → ℝ) : 0 ≤ graphWasserstein G μ ν :=
  ENNReal.toReal_nonneg

/-- Self-distance vanishes: `W(μ, μ) = 0`. -/
theorem graphWasserstein_self (μ : V → ℝ) :
    graphWasserstein G μ μ = 0 := by
  rw [graphWasserstein_def, TauCeti.wassersteinEDist_self 1 (graphMeasure G μ),
    ENNReal.toReal_zero]

/-- On a connected graph, `W(μ, ν) = 0` iff `μ = ν`. -/
theorem graphWasserstein_eq_zero_iff (hconn : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    graphWasserstein G μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h0
    ext z
    classical
    let f₁ : V → ℝ := fun w ↦ if w = z then 1 else 0
    have hlip₁ : ∀ a b, G.Adj a b → |f₁ a - f₁ b| ≤ 1 := fun a b _ ↦ by
      dsimp only [f₁]; split_ifs <;> norm_num
    have hle₁ := sum_mul_sub_le_graphWasserstein G hμ hν
      (fun u v _ _ ↦ hconn.preconnected u v) hlip₁
    let f₂ : V → ℝ := fun w ↦ if w = z then -1 else 0
    have hlip₂ : ∀ a b, G.Adj a b → |f₂ a - f₂ b| ≤ 1 := fun a b _ ↦ by
      dsimp only [f₂]; split_ifs <;> norm_num
    have hle₂ := sum_mul_sub_le_graphWasserstein G hμ hν
      (fun u v _ _ ↦ hconn.preconnected u v) hlip₂
    simp only [f₁, f₂, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, h0] at hle₁ hle₂
    linarith
  · rintro rfl
    exact graphWasserstein_self G μ

/-- Triangle inequality for `graphWasserstein` on a connected graph. -/
theorem graphWasserstein_triangle (hconn : G.Connected) {μ ν ρ : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hρ : MeasureTheory.IsWeightVec ρ) :
    graphWasserstein G μ ρ ≤ graphWasserstein G μ ν + graphWasserstein G ν ρ := by
  obtain ⟨f, hlip, hf⟩ := exists_isKantorovichPotential G hconn hμ hρ
  rw [← hf]
  have hsplit : (∑ z : V, f z * (μ z - ρ z)) =
      (∑ z : V, f z * (μ z - ν z)) + (∑ z : V, f z * (ν z - ρ z)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hsplit]
  exact add_le_add
    (sum_mul_sub_le_graphWasserstein G hμ hν (fun u v _ _ ↦ hconn.preconnected u v) hlip)
    (sum_mul_sub_le_graphWasserstein G hν hρ (fun u v _ _ ↦ hconn.preconnected u v) hlip)

/-- **Proposition 2.1**: Under the 1-Wasserstein metric $W$, the set of all probability
distributions on $\mathcal{V}$ of a connected finite graph is a metric space. -/
@[instance_reducible]
def metricSpaceProbDist (hconn : G.Connected) : MetricSpace (ProbDist V) where
  dist μ ν := graphWasserstein G μ.1 ν.1
  dist_self μ := graphWasserstein_self G μ.1
  dist_comm μ ν := graphWasserstein_comm G μ.2 ν.2 (fun u v _ _ ↦ hconn.preconnected u v)
  dist_triangle μ ν ρ := graphWasserstein_triangle G hconn μ.2 ν.2 ρ.2
  eq_of_dist_eq_zero {μ ν} h :=
    Subtype.ext ((graphWasserstein_eq_zero_iff G hconn μ.2 ν.2).1 h)

end OptimalTransport

end Papers.arxiv_2407_06197
