module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Approximating OTSP and $k$-TSPP via a Bridge Lemma

Core mathematical definitions and semantic APIs for the Lean 4 formalization of
Martin Böhm, Zachary Friggstad, Tobias Mömke, and Joachim Spoerhase,
*"Approximating Traveling Salesman Problems Using a Bridge Lemma"* (`arXiv:2405.12876`).

## Main definitions

- `IsPseudometric`: nonnegative, symmetric, reflexive cost function satisfying the triangle
  inequality (covering both genuine metrics and colocated-copy expansions).
- `IsRootedSpanningForest`, `forestCost`, `minRootedForestCost`, `drop`, `IsFractionalCover`:
  $T$-rooted spanning forests, minimum cost $c_T$, drop function $\mathrm{drop}_T(S)$, and
  fractional coverings of $V \setminus T$ (Sections 1.4 and 2).
- `IsDirectedRootedSpanningForest`, `inCutSum`, `outCutSum`, `bidirectedCutPolyhedron`,
  `IsPreflow`, `rootConnectivity`, `IsRootedBranching`, `branchingVerts`: directed $T$-rooted
  spanning forests, the bidirected cut polyhedron $\mathcal{P}_T$, $r$-preflows, and
  $r$-branchings (Sections 1.3 and 1.4).
- `pathCost`, `tourCost`, `OTSPInstance`, `IsOTSPTour`, `KTSPPInstance`, `DistinctEndpoints`,
  `IsKTSPPSolution`, `ktsppCost`: Ordered TSP and $k$-Person TSP Path problem definitions
  (Section 1).
- `IsLPFeasible`, `IsLiteralLPFeasible`, `lpObj`, `directCost`: the LP relaxation `(LP-kTSPP)`
  (Section 1.3).
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section Metric

variable {V : Type*}

/-- A pseudometric cost function on `V`: nonnegative, zero on the diagonal, symmetric, and
satisfying the triangle inequality. Every metric space satisfies `IsPseudometric`, and colocated
vertex copies preserve `IsPseudometric`. -/
structure IsPseudometric (c : V → V → ℝ) : Prop where
  /-- Edge costs are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ c u v
  /-- The cost from any vertex to itself is zero. -/
  self_eq_zero : ∀ u, c u u = 0
  /-- Edge costs are symmetric. -/
  symm : ∀ u v, c u v = c v u
  /-- Edge costs satisfy the triangle inequality. -/
  triangle : ∀ u v w, c u w ≤ c u v + c v w

/-- Lift a pseudometric `c : V → V → ℝ` to unordered vertex pairs `Sym2 V`. -/
noncomputable def edgeCostOfMetric (c : V → V → ℝ) (hc : IsPseudometric c) : Sym2 V → ℝ :=
  Sym2.lift ⟨c, hc.symm⟩

@[simp]
theorem edgeCostOfMetric_mk (c : V → V → ℝ) (hc : IsPseudometric c) (u v : V) :
    edgeCostOfMetric c hc s(u, v) = c u v := by
  unfold edgeCostOfMetric
  rfl

theorem edgeCostOfMetric_nonneg (c : V → V → ℝ) (hc : IsPseudometric c) (e : Sym2 V) :
    0 ≤ edgeCostOfMetric c hc e := by
  induction e using Sym2.ind with
  | _ u v => exact hc.nonneg u v

/-- Pull back a pseudometric along any vertex map `π : W → V` (used for colocated copies). -/
theorem IsPseudometric.comp {W : Type*} {c : V → V → ℝ} (hc : IsPseudometric c) (π : W → V) :
    IsPseudometric (fun u v ↦ c (π u) (π v)) where
  nonneg u v := hc.nonneg (π u) (π v)
  self_eq_zero u := hc.self_eq_zero (π u)
  symm u v := hc.symm (π u) (π v)
  triangle u v w := hc.triangle (π u) (π v) (π w)

end Metric

section RootedForests

variable {V : Type*}

/-- A `T`-rooted spanning forest of an undirected graph `G` is an acyclic spanning subgraph
`F ≤ G` such that every connected component of `F` contains a unique terminal in `T`
(Section 1.4, `main.tex:203`). -/
structure IsRootedSpanningForest (G : SimpleGraph V) (T : Finset V) (F : SimpleGraph V) :
    Prop where
  /-- `F` is a subgraph of `G`. -/
  le : F ≤ G
  /-- `F` is acyclic (a forest). -/
  acyclic : F.IsAcyclic
  /-- Every vertex is connected in `F` to a unique terminal in `T`. -/
  existsUnique_terminal : ∀ v : V, ∃! t, t ∈ T ∧ F.Reachable v t

/-- Total edge cost of a subgraph `F` under edge costs `c : Sym2 V → ℝ`. -/
noncomputable def forestCost [Fintype V] (c : Sym2 V → ℝ) (F : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ F.edgeFinset, c e

theorem forestCost_eq_sum [Fintype V] (c : Sym2 V → ℝ) (F : SimpleGraph V) [Fintype F.edgeSet] :
    forestCost c F = ∑ e ∈ F.edgeFinset, c e := by
  classical
  unfold forestCost
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

theorem forestCost_nonneg [Fintype V] {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) (F : SimpleGraph V) :
    0 ≤ forestCost c F := by
  classical
  unfold forestCost
  exact Finset.sum_nonneg fun e _ ↦ hc e

theorem forestCost_mono [Fintype V] {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {F₁ F₂ : SimpleGraph V} (h : F₁ ≤ F₂) : forestCost c F₁ ≤ forestCost c F₂ := by
  classical
  unfold forestCost
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ hc e
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono h he

/-- The set of costs of all `T`-rooted spanning forests of `G`. -/
def rootedForestCosts [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) : Set ℝ :=
  { r : ℝ | ∃ F : SimpleGraph V, IsRootedSpanningForest G T F ∧ forestCost c F = r }

/-- Minimum cost $c_T$ of a `T`-rooted spanning forest of `G` (`main.tex:151`, `main.tex:244`). -/
noncomputable def minRootedForestCost [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (T : Finset V) : ℝ :=
  sInf (rootedForestCosts G c T)

/-- A `T`-rooted spanning forest `F` of `G` has minimum cost if its cost is at most that of every
other `T`-rooted spanning forest of `G`. -/
structure IsMinRootedSpanningForest [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (T : Finset V) (F : SimpleGraph V) : Prop where
  /-- `F` is a `T`-rooted spanning forest of `G`. -/
  isForest : IsRootedSpanningForest G T F
  /-- `F` minimizes total edge cost among all `T`-rooted spanning forests of `G`. -/
  min_cost : ∀ F' : SimpleGraph V, IsRootedSpanningForest G T F' → forestCost c F ≤ forestCost c F'

theorem IsMinRootedSpanningForest.forestCost_eq [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {T : Finset V} {F : SimpleGraph V} (hF : IsMinRootedSpanningForest G c T F) :
    forestCost c F = minRootedForestCost G c T := by
  unfold minRootedForestCost
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨forestCost c F, F, hF.isForest, rfl⟩ ?_
    rintro _ ⟨F', hF', rfl⟩
    exact hF.min_cost F' hF'
  · refine csInf_le ⟨forestCost c F, ?_⟩ ⟨F, hF.isForest, rfl⟩
    rintro _ ⟨F', hF', rfl⟩
    exact hF.min_cost F' hF'

theorem minRootedForestCost_le [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {T : Finset V} {F : SimpleGraph V} (hF : IsRootedSpanningForest G T F)
    (hmin : ∃ F₀, IsMinRootedSpanningForest G c T F₀) :
    minRootedForestCost G c T ≤ forestCost c F := by
  obtain ⟨F₀, hF₀⟩ := hmin
  rw [← hF₀.forestCost_eq]
  exact hF₀.min_cost F hF

/-- The drop $\mathrm{drop}_T(S) := c_T - c_{T \cup S}$ (`main.tex:246`). -/
noncomputable def drop [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (T S : Finset V) : ℝ :=
  minRootedForestCost G c T - minRootedForestCost G c (T ∪ S)

theorem drop_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (T S : Finset V) :
    drop G c T S = minRootedForestCost G c T - minRootedForestCost G c (T ∪ S) := by
  unfold drop; rfl

/-- A fractional covering `z : Finset V → ℝ` of `V \ T` (`main.tex:246`): `z` is nonnegative and
every vertex `v ∉ T` is covered to total weight at least `1`. -/
structure IsFractionalCover [Fintype V] [DecidableEq V] (T : Finset V) (z : Finset V → ℝ) :
    Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ S, 0 ≤ z S
  /-- Every non-terminal vertex is covered to weight at least `1`. -/
  cover : ∀ v : V, v ∉ T → 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (v ∈ ·), z S

end RootedForests

section DirectedGraphs

variable {V : Type*}

/-- A `T`-rooted directed spanning forest of a digraph `D` is a branching `F ≤ D` whose roots
are precisely the terminals in `T`, i.e., no arc enters `T` and every vertex is reachable from `T`
(`main.tex:211`). -/
structure IsDirectedRootedSpanningForest (D : Digraph V) (T : Finset V) (F : Digraph V) :
    Prop where
  /-- `F` is a subdigraph of `D`. -/
  le : F ≤ D
  /-- `F` is a branching (in-degree at most `1` and acyclic). -/
  isBranching : F.IsBranching
  /-- No arc of `F` enters a terminal in `T`. -/
  no_in_terminal : ∀ t ∈ T, ∀ u, ¬ F.Adj u t
  /-- Every vertex is reachable from some terminal in `T`. -/
  reachable : ∀ v : V, ∃ t ∈ T, Relation.ReflTransGen F.Adj t v

/-- Total arc cost of a digraph `F` under arc costs `c : V → V → ℝ`. -/
noncomputable def digraphArcCost [Fintype V] (c : V → V → ℝ) (F : Digraph V) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ F.Adj p.1 p.2), c p.1 p.2

theorem digraphArcCost_eq_sum [Fintype V] (c : V → V → ℝ) (F : Digraph V) [DecidableRel F.Adj] :
    digraphArcCost c F =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ F.Adj p.1 p.2), c p.1 p.2 := by
  classical
  unfold digraphArcCost
  congr 1
  ext p
  simp

theorem digraphArcCost_nonneg [Fintype V] {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (F : Digraph V) : 0 ≤ digraphArcCost c F := by
  classical
  unfold digraphArcCost
  exact Finset.sum_nonneg fun p _ ↦ hc p.1 p.2

/-- Total flow/weight of `x : V × V → ℝ` on arcs of `D` entering `U` (`x(δ^{in}(U))`,
`main.tex:215`). -/
noncomputable def inCutSum [Fintype V] (D : Digraph V) (x : V × V → ℝ) (U : Finset V) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U),
    x p

theorem inCutSum_eq_sum [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (x : V × V → ℝ) (U : Finset V) :
    inCutSum D x U =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U),
        x p := by
  classical
  unfold inCutSum
  congr 1
  ext p
  simp

/-- Total flow/weight of `x : V × V → ℝ` on arcs of `D` leaving `U` (`x(δ^{out}(U))`,
`main.tex:214`). -/
noncomputable def outCutSum [Fintype V] (D : Digraph V) (x : V × V → ℝ) (U : Finset V) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∉ U),
    x p

theorem outCutSum_eq_sum [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (x : V × V → ℝ) (U : Finset V) :
    outCutSum D x U =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∉ U),
        x p := by
  classical
  unfold outCutSum
  congr 1
  ext p
  simp

/-- Total flow/weight on arcs of `D` entering a single vertex `v` (`x(δ^{in}(v))`). -/
noncomputable def inDegSum [Fintype V] (D : Digraph V) (x : V × V → ℝ) (v : V) : ℝ :=
  inCutSum D x {v}

theorem inDegSum_eq [Fintype V] (D : Digraph V) (x : V × V → ℝ) (v : V) :
    inDegSum D x v = inCutSum D x {v} := by
  unfold inDegSum; rfl

/-- Total flow/weight on arcs of `D` leaving a single vertex `v` (`x(δ^{out}(v))`). -/
noncomputable def outDegSum [Fintype V] (D : Digraph V) (x : V × V → ℝ) (v : V) : ℝ :=
  outCutSum D x {v}

theorem outDegSum_eq [Fintype V] (D : Digraph V) (x : V × V → ℝ) (v : V) :
    outDegSum D x v = outCutSum D x {v} := by
  unfold outDegSum; rfl

/-- Total cost `∑_{a ∈ A(D)} c(a) * x(a)` of an arc vector `x`. -/
noncomputable def arcVecCost [Fintype V] (D : Digraph V) (c : V → V → ℝ) (x : V × V → ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2), c p.1 p.2 * x p

theorem arcVecCost_eq_sum [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (c : V → V → ℝ)
    (x : V × V → ℝ) :
    arcVecCost D c x =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2), c p.1 p.2 * x p := by
  classical
  unfold arcVecCost
  congr 1
  ext p
  simp

/-- The bidirected cut polyhedron $\mathcal{P}_T$ for $T$-rooted directed spanning forests
(`main.tex:232`): nonnegative arc vectors `x` supported on `D` with `x(δ^{in}(U)) ≥ 1` for every
nonempty `U ⊆ V \ T`. -/
def bidirectedCutPolyhedron [Fintype V] (D : Digraph V) (T : Finset V) : Set (V × V → ℝ) :=
  { x | (∀ p, 0 ≤ x p) ∧ (∀ p, ¬ D.Adj p.1 p.2 → x p = 0) ∧
    ∀ U : Finset V, U.Nonempty → Disjoint U T → 1 ≤ inCutSum D x U }

theorem mem_bidirectedCutPolyhedron [Fintype V] {D : Digraph V} {T : Finset V} {x : V × V → ℝ} :
    x ∈ bidirectedCutPolyhedron D T ↔
      (∀ p, 0 ≤ x p) ∧ (∀ p, ¬ D.Adj p.1 p.2 → x p = 0) ∧
      ∀ U : Finset V, U.Nonempty → Disjoint U T → 1 ≤ inCutSum D x U := by
  unfold bidirectedCutPolyhedron
  rfl

/-- An `r`-preflow in a digraph `D` (`main.tex:177`): nonnegative arc capacities supported on `D`
with `x(δ^{in}(v)) ≥ x(δ^{out}(v))` for every `v ≠ r`. -/
structure IsPreflow [Fintype V] (D : Digraph V) (r : V) (x : V × V → ℝ) : Prop where
  /-- Capacities are nonnegative. -/
  nonneg : ∀ p, 0 ≤ x p
  /-- Capacities vanish outside `D`. -/
  support : ∀ p, ¬ D.Adj p.1 p.2 → x p = 0
  /-- At every non-root vertex, incoming capacity is at least outgoing capacity. -/
  excess : ∀ v : V, v ≠ r → outDegSum D x v ≤ inDegSum D x v

/-- The `r`-`v` connectivity $z_v := \min_{\{v\} \subseteq S \subseteq V \setminus \{r\}}
x(\delta^{in}(S))$ (`main.tex:180`). For `v = r`, returns `1`. -/
noncomputable def rootConnectivity [Fintype V] [DecidableEq V] (D : Digraph V) (r : V)
    (x : V × V → ℝ) (v : V) : ℝ :=
  if h : v = r then 1
  else
    let cuts := (Finset.univ : Finset (Finset V)).filter (fun S ↦ v ∈ S ∧ r ∉ S)
    have hne : cuts.Nonempty :=
      ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
        by simp [Ne.symm h]⟩⟩
    (cuts.image (inCutSum D x)).min' (hne.image _)

theorem rootConnectivity_le_inCutSum [Fintype V] [DecidableEq V] {D : Digraph V} {r v : V}
    (x : V × V → ℝ) {S : Finset V} (hv : v ∈ S) (hr : r ∉ S) :
    rootConnectivity D r x v ≤ inCutSum D x S := by
  have hvr : v ≠ r := fun h ↦ hr (h ▸ hv)
  unfold rootConnectivity
  simp only [hvr, ↓reduceDIte]
  apply Finset.min'_le
  exact Finset.mem_image.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hr⟩, rfl⟩

theorem le_rootConnectivity_iff [Fintype V] [DecidableEq V] {D : Digraph V} {r v : V}
    (hvr : v ≠ r) (x : V × V → ℝ) (a : ℝ) :
    a ≤ rootConnectivity D r x v ↔ ∀ S : Finset V, v ∈ S → r ∉ S → a ≤ inCutSum D x S := by
  unfold rootConnectivity
  simp only [hvr, ↓reduceDIte, Finset.le_min'_iff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h S hv hr
    exact h (inCutSum D x S) ⟨S, ⟨hv, hr⟩, rfl⟩
  · rintro h _ ⟨S, ⟨hv, hr⟩, rfl⟩
    exact h S hv hr

theorem rootConnectivity_self [Fintype V] [DecidableEq V] (D : Digraph V) (r : V)
    (x : V × V → ℝ) : rootConnectivity D r x r = 1 := by
  unfold rootConnectivity
  simp

theorem exists_min_cut_rootConnectivity [Fintype V] [DecidableEq V] {D : Digraph V} {r v : V}
    (hvr : v ≠ r) (x : V × V → ℝ) :
    ∃ S : Finset V, v ∈ S ∧ r ∉ S ∧ inCutSum D x S = rootConnectivity D r x v := by
  unfold rootConnectivity
  simp only [hvr, ↓reduceDIte]
  have hne : ((Finset.univ : Finset (Finset V)).filter fun S ↦ v ∈ S ∧ r ∉ S).Nonempty :=
    ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
      by simp [Ne.symm hvr]⟩⟩
  have hm := Finset.min'_mem
    (((Finset.univ : Finset (Finset V)).filter fun S ↦ v ∈ S ∧ r ∉ S).image (inCutSum D x))
    (hne.image _)
  obtain ⟨S, hS, hEq⟩ := Finset.mem_image.1 hm
  exact ⟨S, (Finset.mem_filter.1 hS).2.1, (Finset.mem_filter.1 hS).2.2, hEq⟩

/-- An `r`-branching in a digraph `D` (`main.tex:177`): a directed tree oriented away from root `r`
that need not span all vertices of `V`. -/
structure IsRootedBranching (D : Digraph V) (r : V) (B : Digraph V) : Prop where
  /-- `B` is a subdigraph of `D`. -/
  le : B ≤ D
  /-- `B` is a branching (in-degree at most `1` and acyclic). -/
  isBranching : B.IsBranching
  /-- No arc enters the root `r`. -/
  no_in_root : ∀ u, ¬ B.Adj u r
  /-- Every arc leaves a vertex reachable from `r` in `B`. -/
  reachable_tail : ∀ u v, B.Adj u v → Relation.ReflTransGen B.Adj r u

/-- The vertex set $V(B)$ spanned by an `r`-branching `B`, namely all vertices reachable from `r`
in `B` (always including `r`). -/
noncomputable def branchingVerts [Fintype V] (r : V) (B : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ Relation.ReflTransGen B.Adj r v)

theorem mem_branchingVerts [Fintype V] {r : V} {B : Digraph V} {v : V} :
    v ∈ branchingVerts r B ↔ Relation.ReflTransGen B.Adj r v := by
  classical
  simp [branchingVerts]

theorem root_mem_branchingVerts [Fintype V] (r : V) (B : Digraph V) :
    r ∈ branchingVerts r B :=
  mem_branchingVerts.2 Relation.ReflTransGen.refl

theorem isRootedBranching_bot (D : Digraph V) (r : V) :
    IsRootedBranching D r ⊥ where
  le := bot_le
  isBranching := Digraph.isBranching_bot V
  no_in_root _ h := h
  reachable_tail _ _ h := h.elim

end DirectedGraphs

section WalksAndProblems

variable {V : Type*}

/-- Cost of traversing a vertex list `p` as a path (`∑ c(v_i, v_{i+1})`). -/
def pathCost (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => c u v + pathCost c (v :: rest)

@[simp]
theorem pathCost_nil (c : V → V → ℝ) : pathCost c [] = 0 := by
  unfold pathCost; rfl

@[simp]
theorem pathCost_singleton (c : V → V → ℝ) (u : V) : pathCost c [u] = 0 := by
  unfold pathCost; rfl

@[simp]
theorem pathCost_cons_cons (c : V → V → ℝ) (u v : V) (rest : List V) :
    pathCost c (u :: v :: rest) = c u v + pathCost c (v :: rest) := by
  rw [pathCost]

theorem pathCost_nonneg {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) : ∀ p : List V, 0 ≤ pathCost c p
  | [] => by simp
  | [_] => by simp
  | u :: v :: rest => by
    rw [pathCost_cons_cons]
    exact add_nonneg (hc u v) (pathCost_nonneg hc (v :: rest))

theorem pathCost_append (c : V → V → ℝ) :
    ∀ (p₁ p₂ : List V) (x : V),
      pathCost c (p₁ ++ x :: p₂) = pathCost c (p₁ ++ [x]) + pathCost c (x :: p₂)
  | [], _, _ => by simp
  | [u], [], x => by simp
  | [u], y :: rest, x => by simp
  | u :: v :: rest, p₂, x => by
    simp only [List.cons_append, pathCost_cons_cons]
    have ih := pathCost_append c (v :: rest) p₂ x
    simp only [List.cons_append] at ih
    rw [ih, add_assoc]

theorem pathCost_append_singleton (c : V → V → ℝ) (u : V) (m : List V) (z : V) :
    pathCost c ((u :: m) ++ [z]) =
      pathCost c (u :: m) + c ((u :: m).getLast (List.cons_ne_nil u m)) z := by
  induction m generalizing u with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, pathCost_cons_cons,
      List.getLast_cons (List.cons_ne_nil b bs)]
    have h := ih b
    simp only [List.cons_append] at h
    rw [h, add_assoc]

theorem pathCost_reverse {c : V → V → ℝ} (hsymm : ∀ u v, c u v = c v u) :
    ∀ p : List V, pathCost c p.reverse = pathCost c p
  | [] => by simp
  | [_] => by simp
  | u :: v :: rest => by
    have ih := pathCost_reverse hsymm (v :: rest)
    rw [List.reverse_cons] at ih ⊢
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [pathCost_append c rest.reverse [u] v]
    simp only [pathCost_cons_cons, pathCost_singleton, add_zero]
    rw [hsymm v u, add_comm, ← ih]

private theorem triangle_head_getLast {c : V → V → ℝ} (hc : IsPseudometric c) (u : V) :
    ∀ (l : List V) (hl : l ≠ []), c u (l.getLast hl) ≤ pathCost c (u :: l)
  | [], hl => (hl rfl).elim
  | [d], _ => by simp
  | d :: e :: es, _ => by
    simp only [pathCost_cons_cons, List.getLast_cons (List.cons_ne_nil e es)]
    have ih := triangle_head_getLast hc d (e :: es) (List.cons_ne_nil e es)
    rw [pathCost_cons_cons] at ih
    linarith [hc.triangle u d ((e :: es).getLast (List.cons_ne_nil e es))]

private theorem pathCost_cons_le_of_sublist {c : V → V → ℝ} (hc : IsPseudometric c) :
    ∀ {p q : List V} (a : V), p.Sublist q → p ≠ [] → p.getLast? = q.getLast? →
      pathCost c (a :: p) ≤ pathCost c (a :: q) := by
  intro p q a hsub
  induction hsub generalizing a with
  | slnil => intro hne; exact (hne rfl).elim
  | @cons l₁ l₂ x h ih =>
    intro hne hlast
    have hqne : l₂ ≠ [] := by
      intro hq; rw [hq] at h; cases h; exact hne rfl
    have hlast' : l₁.getLast? = l₂.getLast? := by
      simpa [List.getLast?_cons_of_ne_nil hqne] using hlast
    have h1 := ih x hne hlast'
    cases l₁ with
    | nil => exact (hne rfl).elim
    | cons b bs =>
      simp only [pathCost_cons_cons] at h1 ⊢
      linarith [hc.triangle a x b]
  | @cons_cons l₁ l₂ x h ih =>
    intro _ hlast
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact le_rfl
      | cons y ys =>
        have hlast_eq : x = (y :: ys).getLast (List.cons_ne_nil y ys) := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys),
            List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] using hlast
        have htri := triangle_head_getLast hc x (y :: ys) (List.cons_ne_nil y ys)
        rw [← hlast_eq, hc.self_eq_zero, pathCost_cons_cons] at htri
        simp only [pathCost_cons_cons, pathCost_singleton, add_zero]
        linarith
    | cons b bs =>
      cases l₂ with
      | nil => cases h
      | cons y ys =>
        have hlast' : (b :: bs).getLast? = (y :: ys).getLast? := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using hlast
        have h1 := ih x (List.cons_ne_nil b bs) hlast'
        simp only [pathCost_cons_cons] at h1 ⊢
        linarith

theorem pathCost_le_of_sublist_endpoints {c : V → V → ℝ} (hc : IsPseudometric c)
    {p q : List V} (hsub : p.Sublist q) (hhead : p.head? = q.head?)
    (hlast : p.getLast? = q.getLast?) : pathCost c p ≤ pathCost c q := by
  cases hsub with
  | slnil => exact le_rfl
  | @cons _ l₂ x h =>
    cases p with
    | nil => simp at hhead
    | cons a as =>
      cases l₂ with
      | nil => cases h
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hlast' : (a :: as).getLast? = (y :: ys).getLast? := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using hlast
        have h1 := pathCost_cons_le_of_sublist hc a h (List.cons_ne_nil a as) hlast'
        simp only [pathCost_cons_cons, hc.self_eq_zero, zero_add] at h1
        exact h1
  | @cons_cons l₁ l₂ a h =>
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact le_rfl
      | cons y ys =>
        simp only [pathCost_singleton, pathCost_cons_cons]
        exact add_nonneg (hc.nonneg a y) (pathCost_nonneg hc.nonneg (y :: ys))
    | cons b bs =>
      cases l₂ with
      | nil => cases h
      | cons y ys =>
        have hlast' : (b :: bs).getLast? = (y :: ys).getLast? := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using hlast
        exact pathCost_cons_le_of_sublist hc a h (List.cons_ne_nil b bs) hlast'

/-- Cost of a closed tour represented as a list of vertices (`a :: rest` traverses
`a → ... → last → a`). -/
def tourCost (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | a :: rest => pathCost c ((a :: rest) ++ [a])

@[simp]
theorem tourCost_nil (c : V → V → ℝ) : tourCost c [] = 0 := by
  unfold tourCost; rfl

theorem tourCost_cons (c : V → V → ℝ) (a : V) (rest : List V) :
    tourCost c (a :: rest) = pathCost c ((a :: rest) ++ [a]) := by
  unfold tourCost; rfl

theorem tourCost_nonneg {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) : ∀ t : List V, 0 ≤ tourCost c t
  | [] => by simp
  | a :: rest => by rw [tourCost_cons]; exact pathCost_nonneg hc _

theorem tourCost_append_comm (c : V → V → ℝ) :
    ∀ (A B : List V), tourCost c (A ++ B) = tourCost c (B ++ A) := by
  intro A B
  cases A with
  | nil => simp
  | cons a as =>
    cases B with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, tourCost_cons]
      have h1 : a :: (as ++ b :: bs ++ [a]) = (a :: as) ++ b :: (bs ++ [a]) := by simp
      have h2 : b :: (bs ++ a :: as ++ [b]) = (b :: bs) ++ a :: (as ++ [b]) := by simp
      rw [h1, h2, pathCost_append c (a :: as) (bs ++ [a]) b,
        pathCost_append c (b :: bs) (as ++ [b]) a]
      have h3 : b :: (bs ++ [a]) = (b :: bs) ++ [a] := rfl
      have h4 : a :: (as ++ [b]) = (a :: as) ++ [b] := rfl
      rw [h3, h4, add_comm]

theorem tourCost_rotate (c : V → V → ℝ) (t : List V) (n : ℕ) :
    tourCost c (t.rotate n) = tourCost c t := by
  rw [List.rotate_eq_drop_append_take_mod, tourCost_append_comm, List.take_append_drop]

theorem tourCost_reverse {c : V → V → ℝ} (hsymm : ∀ u v, c u v = c v u) :
    ∀ t : List V, tourCost c t.reverse = tourCost c t
  | [] => by simp
  | a :: rest => by
    rw [List.reverse_cons, tourCost_append_comm, List.singleton_append,
      tourCost_cons, tourCost_cons]
    have hrev : ((a :: rest) ++ [a]).reverse = (a :: rest.reverse) ++ [a] := by simp
    rw [← hrev, pathCost_reverse hsymm]

private theorem tourCost_le_cons {c : V → V → ℝ} (hc : IsPseudometric c) (x : V) (l : List V) :
    tourCost c l ≤ tourCost c (x :: l) := by
  cases l with
  | nil => rw [tourCost_nil]; exact tourCost_nonneg hc.nonneg [x]
  | cons a rest =>
    rw [tourCost_cons, tourCost_cons, pathCost_append_singleton]
    have h2 : (x :: a :: rest) ++ [x] = x :: ((a :: rest) ++ [x]) := rfl
    rw [h2]
    change pathCost c (a :: rest) + c ((a :: rest).getLast (List.cons_ne_nil a rest)) a ≤
      pathCost c (x :: a :: (rest ++ [x]))
    rw [pathCost_cons_cons]
    have h3 : pathCost c (a :: (rest ++ [x])) = pathCost c ((a :: rest) ++ [x]) := rfl
    rw [h3, pathCost_append_singleton]
    linarith [hc.triangle ((a :: rest).getLast (List.cons_ne_nil a rest)) x a]

theorem tourCost_le_of_sublist {c : V → V → ℝ} (hc : IsPseudometric c)
    {t₁ t₂ : List V} (hsub : t₁.Sublist t₂) : tourCost c t₁ ≤ tourCost c t₂ := by
  induction hsub with
  | slnil => exact le_rfl
  | cons x _ ih => exact ih.trans (tourCost_le_cons hc x _)
  | @cons_cons l₁ l₂ x h _ =>
    rw [tourCost_cons, tourCost_cons]
    have hlast : ((x :: l₁) ++ [x]).getLast? = ((x :: l₂) ++ [x]).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x []),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])]
    exact pathCost_le_of_sublist_endpoints hc
      (List.Sublist.cons_cons x (h.append (List.Sublist.refl [x]))) rfl hlast

/-- An instance of the Ordered Traveling Salesman Problem (`OTSP`, `main.tex:94`):
a pseudometric cost `c` on finite vertex set `V` and an injective sequence of `k > 0` terminals
`o : Fin k → V`. -/
structure OTSPInstance (V : Type*) [Fintype V] (k : ℕ) where
  /-- Distance / cost function on `V`. -/
  cost : V → V → ℝ
  /-- Pseudometric axioms for `cost`. -/
  isPseudometric : IsPseudometric cost
  /-- Ordered terminals `o_0, ..., o_{k-1}`. -/
  ordered : Fin k → V
  /-- The ordered terminals are distinct. -/
  ordered_injective : Function.Injective ordered
  /-- There is at least one ordered terminal. -/
  hk : 0 < k

/-- A feasible OTSP solution is a Hamiltonian cycle (duplicate-free list covering `V`) such that
some cyclic traversal (forward or reverse) visits `o_0, ..., o_{k-1}` in order
(`main.tex:94`). -/
structure IsOTSPTour {V : Type*} [Fintype V] {k : ℕ} (o : Fin k → V) (tour : List V) : Prop where
  /-- No vertex is repeated. -/
  nodup : tour.Nodup
  /-- Every vertex of `V` is visited. -/
  covers : ∀ v : V, v ∈ tour
  /-- Some cyclic traversal visits `o_0, ..., o_{k-1}` in order. -/
  ordered : ∃ rot : ℕ,
    (List.ofFn o).Sublist (tour.rotate rot) ∨ (List.ofFn o).Sublist (tour.reverse.rotate rot)

/-- An instance of the $k$-Person TSP Path problem (`k-TSPP`, `main.tex:98`):
a pseudometric cost `c` on finite vertex set `V` and `k > 0` source-target pairs `(s_i, t_i)`. -/
structure KTSPPInstance (V : Type*) [Fintype V] (k : ℕ) where
  /-- Distance / cost function on `V`. -/
  cost : V → V → ℝ
  /-- Pseudometric axioms for `cost`. -/
  isPseudometric : IsPseudometric cost
  /-- Start vertices `s_i`. -/
  src : Fin k → V
  /-- Target vertices `t_i`. -/
  dst : Fin k → V
  /-- There is at least one path pair. -/
  hk : 0 < k

/-- All `2k` endpoints `s_i, t_i` are pairwise distinct (`main.tex:100`, `main.tex:161`). -/
structure DistinctEndpoints {V : Type*} {k : ℕ} (s t : Fin k → V) : Prop where
  /-- Sources are pairwise distinct. -/
  src_injective : Function.Injective s
  /-- Targets are pairwise distinct. -/
  dst_injective : Function.Injective t
  /-- Sources and targets are disjoint. -/
  disjoint : ∀ i j, s i ≠ t j

/-- Terminal set $T = \{s_1, t_1, \dots, s_k, t_k\}$ of a `k`-TSPP instance (`main.tex:161`). -/
def terminalSet [DecidableEq V] {k : ℕ} (s t : Fin k → V) : Finset V :=
  (Finset.univ.image s) ∪ (Finset.univ.image t)

theorem mem_terminalSet [DecidableEq V] {k : ℕ} {s t : Fin k → V} {v : V} :
    v ∈ terminalSet s t ↔ (∃ i, s i = v) ∨ (∃ i, t i = v) := by
  simp [terminalSet]

/-- A feasible `k`-TSPP solution assigns to each `i : Fin k` a walk from `s i` to `t i` such that
every vertex of `V` lies on at least one path (`main.tex:98`). -/
structure IsKTSPPSolution {V : Type*} {k : ℕ} (s t : Fin k → V) (paths : Fin k → List V) :
    Prop where
  /-- Path `i` begins at `s i`. -/
  head : ∀ i, (paths i).head? = some (s i)
  /-- Path `i` ends at `t i`. -/
  last : ∀ i, (paths i).getLast? = some (t i)
  /-- Every vertex of `V` lies on at least one path. -/
  covers : ∀ v : V, ∃ i, v ∈ paths i

/-- Total cost $\sum_{i \in [k]} c(P_i)$ of a `k`-TSPP solution. -/
def ktsppCost {k : ℕ} (c : V → V → ℝ) (paths : Fin k → List V) : ℝ :=
  ∑ i : Fin k, pathCost c (paths i)

theorem ktsppCost_eq_sum {k : ℕ} (c : V → V → ℝ) (paths : Fin k → List V) :
    ktsppCost c paths = ∑ i : Fin k, pathCost c (paths i) := by
  unfold ktsppCost; rfl

theorem ktsppCost_nonneg {k : ℕ} {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (paths : Fin k → List V) : 0 ≤ ktsppCost c paths :=
  Finset.sum_nonneg fun i _ ↦ pathCost_nonneg hc (paths i)

/-- Sum of direct endpoint costs $\Delta := \sum_{i \in [k]} c(s_i, t_i)$ (`main.tex:364`). -/
def directCost {k : ℕ} (c : V → V → ℝ) (s t : Fin k → V) : ℝ :=
  ∑ i : Fin k, c (s i) (t i)

theorem directCost_eq_sum {k : ℕ} (c : V → V → ℝ) (s t : Fin k → V) :
    directCost c s t = ∑ i : Fin k, c (s i) (t i) := by
  unfold directCost; rfl

theorem directCost_nonneg {k : ℕ} {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (s t : Fin k → V) :
    0 ≤ directCost c s t :=
  Finset.sum_nonneg fun i _ ↦ hc (s i) (t i)

end WalksAndProblems

section LPRelaxation

/-- The complete loopless bidirected digraph on `V` (`G'` in `main.tex:163`). -/
def bidirectedComplete (V : Type*) : Digraph V where
  Adj u v := u ≠ v

@[simp]
theorem bidirectedComplete_adj {V : Type*} (u v : V) :
    (bidirectedComplete V).Adj u v ↔ u ≠ v := by
  unfold bidirectedComplete; rfl

/-- Objective value $\sum_{i \in [k]} \sum_{a \in A(G')} c(a) \cdot x_{i,a}$ of `(LP-kTSPP)`
(`main.tex:168`). -/
noncomputable def lpObj {V : Type*} [Fintype V] {k : ℕ} (c : V → V → ℝ)
    (x : Fin k → V × V → ℝ) : ℝ :=
  ∑ i : Fin k, arcVecCost (bidirectedComplete V) c (x i)

theorem lpObj_eq_sum {V : Type*} [Fintype V] {k : ℕ} (c : V → V → ℝ)
    (x : Fin k → V × V → ℝ) :
    lpObj c x = ∑ i : Fin k, arcVecCost (bidirectedComplete V) c (x i) := by
  unfold lpObj; rfl

theorem lpObj_nonneg {V : Type*} [Fintype V] {k : ℕ} {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    {x : Fin k → V × V → ℝ} (hx : ∀ i p, 0 ≤ x i p) : 0 ≤ lpObj c x := by
  classical
  unfold lpObj arcVecCost
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hc p.1 p.2) (hx i p)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility of `(x, z)` for the intended `(LP-kTSPP)` relaxation (`main.tex:167-175`), including
flow conservation at all vertices `w ∉ {s_i, t_i}` (so each `x_i` is a unit `s_i`-`t_i` flow and
hence an `s_i`-preflow). -/
structure IsLPFeasible {k : ℕ} (s t : Fin k → V)
    (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ) : Prop where
  /-- Nonnegativity of `x`. -/
  x_nonneg : ∀ i p, 0 ≤ x i p
  /-- No self-loop flow (`x` is supported on `bidirectedComplete V`). -/
  x_loopless : ∀ i v, x i (v, v) = 0
  /-- Nonnegativity of `z`. -/
  z_nonneg : ∀ i v, 0 ≤ z i v
  /-- Unit flow leaves `s i`. -/
  out_src : ∀ i, outDegSum (bidirectedComplete V) (x i) (s i) = 1
  /-- Unit flow enters `t i`. -/
  in_dst : ∀ i, inDegSum (bidirectedComplete V) (x i) (t i) = 1
  /-- No flow enters `s i`. -/
  in_src : ∀ i, inDegSum (bidirectedComplete V) (x i) (s i) = 0
  /-- No flow leaves `t i`. -/
  out_dst : ∀ i, outDegSum (bidirectedComplete V) (x i) (t i) = 0
  /-- Flow conservation at every vertex other than `s i` and `t i`. -/
  conserve : ∀ i v, v ≠ s i → v ≠ t i →
    inDegSum (bidirectedComplete V) (x i) v = outDegSum (bidirectedComplete V) (x i) v
  /-- At non-terminals `v ∈ V \ T`, in-flow equals `z i v`. -/
  in_nonterm : ∀ i v, v ∉ terminalSet s t → inDegSum (bidirectedComplete V) (x i) v = z i v
  /-- Cut-connectivity constraints for non-terminals `v ∈ V \ T`. -/
  cut_nonterm : ∀ i v, v ∉ terminalSet s t →
    ∀ U : Finset V, v ∈ U → s i ∉ U → z i v ≤ inCutSum (bidirectedComplete V) (x i) U
  /-- Every non-terminal is covered to total weight `1`. -/
  cover_nonterm : ∀ v, v ∉ terminalSet s t → ∑ i : Fin k, z i v = 1

/-- The literal displayed `(LP-kTSPP)` constraints (`main.tex:169-174`) without flow conservation at
other terminals `w ∈ T \ {s_i, t_i}`. Used solely to document and witness the counterexample in
`LPRelaxation.lean`. -/
structure IsLiteralLPFeasible {k : ℕ} (s t : Fin k → V)
    (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ) : Prop where
  /-- Nonnegativity of `x`. -/
  x_nonneg : ∀ i p, 0 ≤ x i p
  /-- No self-loop flow. -/
  x_loopless : ∀ i v, x i (v, v) = 0
  /-- Nonnegativity of `z`. -/
  z_nonneg : ∀ i v, 0 ≤ z i v
  /-- Unit flow leaves `s i`. -/
  out_src : ∀ i, outDegSum (bidirectedComplete V) (x i) (s i) = 1
  /-- Unit flow enters `t i`. -/
  in_dst : ∀ i, inDegSum (bidirectedComplete V) (x i) (t i) = 1
  /-- No flow enters `s i`. -/
  in_src : ∀ i, inDegSum (bidirectedComplete V) (x i) (s i) = 0
  /-- No flow leaves `t i`. -/
  out_dst : ∀ i, outDegSum (bidirectedComplete V) (x i) (t i) = 0
  /-- Flow conservation equals `z i v` only at `v ∉ T`. -/
  deg_nonterm : ∀ i v, v ∉ terminalSet s t →
    inDegSum (bidirectedComplete V) (x i) v = z i v ∧
    outDegSum (bidirectedComplete V) (x i) v = z i v
  /-- Cut constraints for `v ∉ T`. -/
  cut_nonterm : ∀ i v, v ∉ terminalSet s t →
    ∀ U : Finset V, v ∈ U → s i ∉ U → z i v ≤ inCutSum (bidirectedComplete V) (x i) U
  /-- Coverage at `v ∉ T`. -/
  cover_nonterm : ∀ v, v ∉ terminalSet s t → ∑ i : Fin k, z i v = 1

end LPRelaxation

end Papers.arxiv_2405_12876
