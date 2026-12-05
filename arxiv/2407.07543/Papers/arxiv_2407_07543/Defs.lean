module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for $k$-Outconnected Directed Steiner Tree ($k$-DST)

This module defines the standing problem instances, cut families, $T$-intersecting families, cores,
strict cores, and Menger's min-cut/max-flow characterizations used throughout the formalization of
Sarel Cohen, Lior Kamma, and Aikaterini Niklanovits, *"A New Approach for Approximating Directed
Rooted Networks"* (`arXiv:2407.07543`).

## Main definitions

* `Papers.arxiv_2407_07543.KDSTInstance`: directed edge-weighted graph $G = (V, E, w)$ with root
  $r \in V$, terminal set $T \subseteq V \setminus \{r\}$, Steiner set $S = V \setminus (\{r\} \cup
  T)$, and non-negative edge weights.
* `Papers.arxiv_2407_07543.KDSTInstance.TerminalsZeroOutDeg`: standing hypothesis that every edge
  $uv \in E$ satisfies $u \notin T$ (terminals have out-degree $0$).
* `Papers.arxiv_2407_07543.enteringEdges`: $\varrho_F(U) = \{xy \in F : x \notin U,\ y \in U\}$.
* `Papers.arxiv_2407_07543.IsFeasibleKDST`, `IsFeasibleAug`, `optKDST`, `optAug`: feasibility
  (via `k` arc-disjoint directed $rt$-paths) and optimal objective values for $k$-DST and
  connectivity augmentation.
* `Papers.arxiv_2407_07543.targetFamily` ($\mathcal{U}$), `tightFamily` ($\mathcal{U}_\ell$),
  `residualTightFamily` ($\mathcal{F}^F$), `IsTIntersecting`, `minimalElements` ($\mathcal{M}$),
  `IsCore` / `coreFamily`, and `IsStrictCore` / `strictCoreFamily`.

## Main results

* `Papers.arxiv_2407_07543.card_enteringEdges_submodular`: submodularity of the cut function
  $|\varrho_F(\cdot)|$.
* `Papers.arxiv_2407_07543.hasEdgeDisjointPaths_iff_forall_cut`,
  `isFeasibleKDST_iff_forall_cut`, `isFeasibleAug_iff_forall_tightCut`: Menger / max-flow min-cut
  characterizations (Section 1.1, `main.tex:236, 248, 367`).
-/

public section

namespace Papers.arxiv_2407_07543

open Cslib.Algorithms.Lean.MaxFlow

section GraphDefs

/-- An instance of the $k$-outconnected directed Steiner tree ($k$-DST) problem: a finite directed
graph $G = (V, E, w)$ with root $r \in V$, terminal set $T \subseteq V \setminus \{r\}$, and
non-negative edge weights $w : V \times V \to \mathbb{R}$. -/
@[ext]
structure KDSTInstance (V : Type*) [DecidableEq V] where
  /-- The designated root vertex $r \in V$. -/
  root : V
  /-- The set of terminals $T \subseteq V \setminus \{r\}$. -/
  terminals : Finset V
  /-- The root does not belong to the terminal set. -/
  root_not_mem_terminals : root ∉ terminals
  /-- The finite set of directed edges $E \subseteq V \times V$. -/
  edges : Finset (V × V)
  /-- Edge weight function $w : V \times V \to \mathbb{R}$. -/
  weight : V × V → ℝ
  /-- All edges in $E$ have non-negative weight. -/
  weight_nonneg : ∀ e ∈ edges, 0 ≤ weight e

variable {V : Type*} [DecidableEq V]

/-- The set of Steiner vertices $S = V \setminus (\{r\} \cup T)$. -/
def KDSTInstance.steinerNodes [Fintype V] (G : KDSTInstance V) : Finset V :=
  Finset.univ \ insert G.root G.terminals

/-- Standing assumption of Theorems 1 and 2 (`main.tex:223-226, 241-243`): every edge $uv \in E$
satisfies $u \notin T$, i.e., every terminal has out-degree $0$. -/
def KDSTInstance.TerminalsZeroOutDeg (G : KDSTInstance V) : Prop :=
  ∀ e ∈ G.edges, e.1 ∉ G.terminals

/-- Total weight $w(F) = \sum_{e \in F} w_e$ of a finite edge set $F$. -/
def edgeWeight (w : V × V → ℝ) (F : Finset (V × V)) : ℝ :=
  ∑ e ∈ F, w e

/-- The digraph induced by a finite edge set $F \subseteq V \times V$. -/
@[expose] def edgeDigraph (F : Finset (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ F

/-- Decidable adjacency on `edgeDigraph F`. -/
instance instDecidableRelEdgeDigraph (F : Finset (V × V)) :
    DecidableRel (edgeDigraph F).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ F))

/-- The set of edges in $F$ entering $U$: $\varrho_F(U) = \{xy \in F : x \notin U,\ y \in U\}$. -/
def enteringEdges (F : Finset (V × V)) (U : Finset V) : Finset (V × V) :=
  F.filter (fun e ↦ e.1 ∉ U ∧ e.2 ∈ U)

/-- An edge set $F$ covers a vertex set $U$ if $\varrho_F(U) \neq \emptyset$. -/
def Covers (F : Finset (V × V)) (U : Finset V) : Prop :=
  (enteringEdges F U).Nonempty

/-- Decidability of `Covers F U`. -/
instance instDecidableCovers (F : Finset (V × V)) (U : Finset V) :
    Decidable (Covers F U) :=
  inferInstanceAs (Decidable (enteringEdges F U).Nonempty)

/-- An edge set $F$ covers a set family $\mathcal{G}$ if $F$ covers every $U \in \mathcal{G}$. -/
def CoversFamily (F : Finset (V × V)) (𝒢 : Finset (Finset V)) : Prop :=
  ∀ U ∈ 𝒢, Covers F U

/-- Decidability of `CoversFamily F 𝒢`. -/
instance instDecidableCoversFamily (F : Finset (V × V)) (𝒢 : Finset (Finset V)) :
    Decidable (CoversFamily F 𝒢) :=
  inferInstanceAs (Decidable (∀ U ∈ 𝒢, Covers F U))

/-- Existence of `k` pairwise edge-disjoint directed $rt$-paths in $(V, F)$. -/
def HasEdgeDisjointPaths (F : Finset (V × V)) (r t : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i, (edgeDigraph F).IsDipath r t (P i)) ∧ Digraph.ArcDisjoint P

/-- Feasibility of $F \subseteq E$ for $k$-DST: for every $t \in T$, $(V, F)$ contains $k$
edge-disjoint $rt$-paths. -/
def KDSTInstance.IsFeasibleKDST (G : KDSTInstance V) (k : ℕ) (F : Finset (V × V)) : Prop :=
  F ⊆ G.edges ∧ ∀ t ∈ G.terminals, HasEdgeDisjointPaths F G.root t k

/-- Feasibility of $F \subseteq E \setminus E_\ell$ for the connectivity augmentation problem on
$(G, E_\ell)$: in $(V, E_\ell \cup F)$ there are $\ell + 1$ edge-disjoint $rt$-paths for every
$t \in T$. -/
def KDSTInstance.IsFeasibleAug (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) : Prop :=
  F ⊆ G.edges \ E_l ∧ ∀ t ∈ G.terminals, HasEdgeDisjointPaths (E_l ∪ F) G.root t (l + 1)

/-- The base edge set $E_\ell \subseteq E$ is $\ell$-outconnected to $T$. -/
def KDSTInstance.IsOutconnected (G : KDSTInstance V) (l : ℕ) (E_l : Finset (V × V)) : Prop :=
  G.IsFeasibleKDST l E_l

/-- The family $\mathcal{U} = \{U \subseteq V \setminus \{r\} : U \cap T \neq \emptyset\}$
(`main.tex:233`). -/
def targetFamily [Fintype V] (G : KDSTInstance V) : Finset (Finset V) :=
  Finset.univ.filter (fun U ↦ G.root ∉ U ∧ (U ∩ G.terminals).Nonempty)

/-- The tight cut family $\mathcal{U}_\ell = \{U \in \mathcal{U} : |\varrho_{E_\ell}(U)| = \ell\}$
(`main.tex:248, 366`). -/
def tightFamily [Fintype V] (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) :
    Finset (Finset V) :=
  (targetFamily G).filter (fun U ↦ (enteringEdges E_l U).card = l)

/-- The residual $F$-tight family $\mathcal{F}^F = \{X \in \mathcal{U}_\ell : \varrho_F(X) =
\emptyset\}$ (`main.tex:388`). -/
def residualTightFamily [Fintype V] (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) : Finset (Finset V) :=
  (tightFamily G E_l l).filter (fun X ↦ enteringEdges F X = ∅)

/-- A set family $\mathcal{G} \subseteq 2^V$ is $T$-intersecting if every $X \in \mathcal{G}$ meets
$T$, and whenever $X, Y \in \mathcal{G}$ satisfy $X \cap Y \cap T \neq \emptyset$, both
$X \cap Y \in \mathcal{G}$ and $X \cup Y \in \mathcal{G}$ (`main.tex:287-290`). -/
structure IsTIntersecting (T : Finset V) (𝒢 : Finset (Finset V)) : Prop where
  /-- Every set in the family meets the terminal set $T$. -/
  nonempty_inter : ∀ X ∈ 𝒢, (X ∩ T).Nonempty
  /-- The family is closed under intersection and union when the intersection meets $T$. -/
  closed : ∀ X ∈ 𝒢, ∀ Y ∈ 𝒢, ((X ∩ Y) ∩ T).Nonempty → X ∩ Y ∈ 𝒢 ∧ X ∪ Y ∈ 𝒢

/-- The family $\mathcal{M}(\mathcal{G})$ of inclusion-minimal elements of $\mathcal{G}$
(`main.tex:401-403`). -/
def minimalElements (𝒢 : Finset (Finset V)) : Finset (Finset V) :=
  𝒢.filter (fun C ↦ ∀ D ∈ 𝒢, D ⊆ C → D = C)

/-- A set $X \in \mathcal{G}$ is a $\mathcal{G}$-core if it contains a unique inclusion-minimal
element of $\mathcal{G}$ (`main.tex:401-403`, Definition `def:core`). -/
structure IsCore (𝒢 : Finset (Finset V)) (X : Finset V) : Prop where
  /-- The core belongs to the ambient family $\mathcal{G}$. -/
  mem : X ∈ 𝒢
  /-- The core contains a unique inclusion-minimal element of $\mathcal{G}$. -/
  existsUnique_minimal : ∃! C, C ∈ minimalElements 𝒢 ∧ C ⊆ X

/-- The finite family of all $\mathcal{G}$-cores. -/
def coreFamily (𝒢 : Finset (Finset V)) : Finset (Finset V) :=
  𝒢.filter (fun X ↦ ((minimalElements 𝒢).filter (fun C ↦ C ⊆ X)).card = 1)

/-- A set $X \in \mathcal{G}$ is a strict $\mathcal{G}$-core (with respect to terminal set $T$) if
there exists $C \in \mathcal{M}(\mathcal{G})$ such that $X \cap T = C \cap T$
(`main.tex:444-446`). -/
structure IsStrictCore (T : Finset V) (𝒢 : Finset (Finset V)) (X : Finset V) : Prop where
  /-- The strict core belongs to the ambient family $\mathcal{G}$. -/
  mem : X ∈ 𝒢
  /-- There exists a minimal element $C \in \mathcal{M}(\mathcal{G})$ with the same terminal
  intersection $X \cap T = C \cap T$. -/
  exists_minimal_inter_eq : ∃ C ∈ minimalElements 𝒢, X ∩ T = C ∩ T

/-- The finite family of all strict $\mathcal{G}$-cores. -/
def strictCoreFamily (T : Finset V) (𝒢 : Finset (Finset V)) : Finset (Finset V) :=
  𝒢.filter (fun X ↦ ∃ C ∈ minimalElements 𝒢, X ∩ T = C ∩ T)

/-- Optimal objective value $\mathrm{opt}(G)$ of $k$-DST on $G$ (defined as the minimum weight over
all feasible solutions, or `0` when infeasible). -/
noncomputable def optKDST (G : KDSTInstance V) (k : ℕ) : ℝ := by
  classical
  let S := (G.edges.powerset.filter (fun F ↦ G.IsFeasibleKDST k F)).image (edgeWeight G.weight)
  exact if h : S.Nonempty then S.min' h else 0

/-- Optimal objective value $\mathrm{opt}_{\mathrm{aug}}(G, E_\ell)$ of connectivity augmentation on
$(G, E_\ell)$ (defined as the minimum weight over all feasible augmentations, or `0` when
infeasible). -/
noncomputable def optAug (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) : ℝ := by
  classical
  let S := ((G.edges \ E_l).powerset.filter (fun F ↦ G.IsFeasibleAug E_l l F)).image
    (edgeWeight G.weight)
  exact if h : S.Nonempty then S.min' h else 0

end GraphDefs

section WeightAPI

variable {V : Type*}

/-- Expression of `edgeWeight w F` as a finite sum over `F`. -/
theorem edgeWeight_eq_sum (w : V × V → ℝ) (F : Finset (V × V)) :
    edgeWeight w F = ∑ e ∈ F, w e := by
  rfl

/-- The total weight of the empty edge set is `0`. -/
theorem edgeWeight_empty (w : V × V → ℝ) : edgeWeight w ∅ = 0 := by
  simp [edgeWeight]

/-- Weight of inserting a fresh edge into a finite edge set. -/
theorem edgeWeight_insert [DecidableEq V] {w : V × V → ℝ} {e : V × V} {F : Finset (V × V)}
    (he : e ∉ F) : edgeWeight w (insert e F) = w e + edgeWeight w F := by
  unfold edgeWeight
  exact Finset.sum_insert he

/-- Weight of a two-element edge set `{e₁, e₂}` with `e₁ ≠ e₂`. -/
theorem edgeWeight_pair [DecidableEq V] {w : V × V → ℝ} {e₁ e₂ : V × V} (hne : e₁ ≠ e₂) :
    edgeWeight w {e₁, e₂} = w e₁ + w e₂ := by
  unfold edgeWeight
  exact Finset.sum_pair hne

/-- Congruence of `edgeWeight` for weight functions agreeing on `F`. -/
theorem edgeWeight_congr {w₁ w₂ : V × V → ℝ} {F : Finset (V × V)}
    (h : ∀ e ∈ F, w₁ e = w₂ e) : edgeWeight w₁ F = edgeWeight w₂ F := by
  unfold edgeWeight
  exact Finset.sum_congr rfl h

/-- Pointwise monotonicity of `edgeWeight` in the weight function. -/
theorem edgeWeight_le_of_pointwise {w₁ w₂ : V × V → ℝ} {F : Finset (V × V)}
    (h : ∀ e ∈ F, w₁ e ≤ w₂ e) : edgeWeight w₁ F ≤ edgeWeight w₂ F := by
  unfold edgeWeight
  exact Finset.sum_le_sum h

/-- Non-negative edge weights sum to a non-negative total weight. -/
theorem edgeWeight_nonneg {w : V × V → ℝ} {F : Finset (V × V)} (hw : ∀ e ∈ F, 0 ≤ w e) :
    0 ≤ edgeWeight w F :=
  Finset.sum_nonneg hw

/-- Monotonicity of `edgeWeight` under set inclusion for non-negative weights. -/
theorem edgeWeight_mono {w : V × V → ℝ} {F₁ F₂ : Finset (V × V)} (hsub : F₁ ⊆ F₂)
    (hw : ∀ e ∈ F₂, 0 ≤ w e) : edgeWeight w F₁ ≤ edgeWeight w F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ ↦ hw e he)

/-- Subadditivity of `edgeWeight` under binary union for non-negative weights. -/
theorem edgeWeight_union_le [DecidableEq V] {w : V × V → ℝ} {F₁ F₂ : Finset (V × V)}
    (hw₁ : ∀ e ∈ F₁, 0 ≤ w e) :
    edgeWeight w (F₁ ∪ F₂) ≤ edgeWeight w F₁ + edgeWeight w F₂ := by
  have h : ∀ e ∈ F₁ ∩ F₂, 0 ≤ w e := fun e he ↦ hw₁ e (Finset.mem_of_mem_inter_left he)
  have hadd := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := w)
  have hinter : 0 ≤ ∑ e ∈ F₁ ∩ F₂, w e := Finset.sum_nonneg h
  unfold edgeWeight
  linarith

/-- Subadditivity of `edgeWeight` under indexed finite union for non-negative weights. -/
theorem edgeWeight_biUnion_le [DecidableEq V] {ι : Type*} {w : V × V → ℝ}
    {s : Finset ι} {f : ι → Finset (V × V)} (hw : ∀ i ∈ s, ∀ e ∈ f i, 0 ≤ w e) :
    edgeWeight w (s.biUnion f) ≤ ∑ i ∈ s, edgeWeight w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [edgeWeight]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hwa : ∀ e ∈ f a, 0 ≤ w e := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, ∀ e ∈ f i, 0 ≤ w e := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    exact (edgeWeight_union_le hwa).trans (add_le_add le_rfl (ih hws))

end WeightAPI

section BasicAPI

variable {V : Type*} [DecidableEq V]

/-- Characterization of membership in `G.steinerNodes`. -/
theorem mem_steinerNodes [Fintype V] {G : KDSTInstance V} {v : V} :
    v ∈ G.steinerNodes ↔ v ≠ G.root ∧ v ∉ G.terminals := by
  simp [KDSTInstance.steinerNodes]

/-- Terminals and Steiner nodes are disjoint. -/
theorem disjoint_terminals_steinerNodes [Fintype V] (G : KDSTInstance V) :
    Disjoint G.terminals G.steinerNodes := by
  rw [Finset.disjoint_left]
  intro v hv hS
  exact (mem_steinerNodes.mp hS).2 hv

/-- The root is not a Steiner node. -/
theorem root_not_mem_steinerNodes [Fintype V] (G : KDSTInstance V) :
    G.root ∉ G.steinerNodes := by
  simp [mem_steinerNodes]

/-- Every vertex is either the root, a terminal, or a Steiner node. -/
theorem mem_or_mem_terminals_or_steinerNodes [Fintype V] (G : KDSTInstance V) (v : V) :
    v = G.root ∨ v ∈ G.terminals ∨ v ∈ G.steinerNodes := by
  by_cases hr : v = G.root
  · exact Or.inl hr
  · by_cases ht : v ∈ G.terminals
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (mem_steinerNodes.mpr ⟨hr, ht⟩))

/-- Membership characterization of `enteringEdges F U`. -/
theorem mem_enteringEdges {F : Finset (V × V)} {U : Finset V} {e : V × V} :
    e ∈ enteringEdges F U ↔ e ∈ F ∧ e.1 ∉ U ∧ e.2 ∈ U := by
  simp [enteringEdges]

/-- No edges from the empty set enter any vertex set. -/
theorem enteringEdges_empty (U : Finset V) : enteringEdges (∅ : Finset (V × V)) U = ∅ := by
  simp [enteringEdges]

/-- Monotonicity of `enteringEdges` in the edge set. -/
theorem enteringEdges_mono_edges {F₁ F₂ : Finset (V × V)} (h : F₁ ⊆ F₂) (U : Finset V) :
    enteringEdges F₁ U ⊆ enteringEdges F₂ U :=
  Finset.filter_subset_filter _ h

/-- `enteringEdges` distributes over union of edge sets. -/
theorem enteringEdges_union (F₁ F₂ : Finset (V × V)) (U : Finset V) :
    enteringEdges (F₁ ∪ F₂) U = enteringEdges F₁ U ∪ enteringEdges F₂ U := by
  ext e
  simp only [mem_enteringEdges, Finset.mem_union]
  tauto

/-- Disjoint edge sets have disjoint entering-edge subsets. -/
theorem enteringEdges_disjoint {F₁ F₂ : Finset (V × V)} (hd : Disjoint F₁ F₂) (U : Finset V) :
    Disjoint (enteringEdges F₁ U) (enteringEdges F₂ U) :=
  hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Cardinality of entering edges is additive on disjoint edge sets. -/
theorem card_enteringEdges_union_of_disjoint {F₁ F₂ : Finset (V × V)} (hd : Disjoint F₁ F₂)
    (U : Finset V) :
    (enteringEdges (F₁ ∪ F₂) U).card =
      (enteringEdges F₁ U).card + (enteringEdges F₂ U).card := by
  rw [enteringEdges_union, Finset.card_union_of_disjoint (enteringEdges_disjoint hd U)]

/-- `enteringEdges` distributes over set difference of edge sets. -/
theorem enteringEdges_sdiff (F₁ F₂ : Finset (V × V)) (U : Finset V) :
    enteringEdges (F₁ \ F₂) U = enteringEdges F₁ U \ enteringEdges F₂ U := by
  ext e
  simp only [mem_enteringEdges, Finset.mem_sdiff]
  tauto

/-- `Covers F U` holds iff `enteringEdges F U` is nonempty. -/
theorem covers_iff_enteringEdges_ne_empty {F : Finset (V × V)} {U : Finset V} :
    Covers F U ↔ enteringEdges F U ≠ ∅ :=
  Finset.nonempty_iff_ne_empty

/-- Existential characterization of `Covers F U`. -/
theorem covers_iff_exists {F : Finset (V × V)} {U : Finset V} :
    Covers F U ↔ ∃ e ∈ F, e.1 ∉ U ∧ e.2 ∈ U := by
  simp [Covers, Finset.Nonempty, mem_enteringEdges]

/-- Characterization of `CoversFamily F 𝒢`. -/
theorem coversFamily_iff {F : Finset (V × V)} {𝒢 : Finset (Finset V)} :
    CoversFamily F 𝒢 ↔ ∀ U ∈ 𝒢, Covers F U :=
  Iff.rfl

/-- Applying `CoversFamily F 𝒢` to a member `U ∈ 𝒢`. -/
theorem CoversFamily.covers {F : Finset (V × V)} {𝒢 : Finset (Finset V)}
    (h : CoversFamily F 𝒢) {U : Finset V} (hU : U ∈ 𝒢) : Covers F U :=
  h U hU

/-- Submodularity of the directed cut function $U \mapsto |\varrho_F(U)|$. -/
theorem card_enteringEdges_submodular (F : Finset (V × V)) (X Y : Finset V) :
    (enteringEdges F (X ∪ Y)).card + (enteringEdges F (X ∩ Y)).card ≤
      (enteringEdges F X).card + (enteringEdges F Y).card := by
  have hcard : ∀ U : Finset V, (enteringEdges F U).card =
      ∑ e ∈ F, if e.1 ∉ U ∧ e.2 ∈ U then 1 else 0 := by
    intro U
    simp [enteringEdges, Finset.card_filter]
  simp only [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hx1 : e.1 ∈ X <;> by_cases hy1 : e.1 ∈ Y <;>
    by_cases hx2 : e.2 ∈ X <;> by_cases hy2 : e.2 ∈ Y <;>
    simp [hx1, hy1, hx2, hy2]

/-- Membership characterization of `targetFamily G`. -/
theorem mem_targetFamily [Fintype V] {G : KDSTInstance V} {U : Finset V} :
    U ∈ targetFamily G ↔ G.root ∉ U ∧ (U ∩ G.terminals).Nonempty := by
  simp [targetFamily]

/-- Membership characterization of `tightFamily G E_l l`. -/
theorem mem_tightFamily [Fintype V] {G : KDSTInstance V} {E_l : Finset (V × V)} {l : ℕ}
    {U : Finset V} :
    U ∈ tightFamily G E_l l ↔ U ∈ targetFamily G ∧ (enteringEdges E_l U).card = l := by
  simp [tightFamily]

/-- Membership characterization of `residualTightFamily G E_l l F`. -/
theorem mem_residualTightFamily [Fintype V] {G : KDSTInstance V} {E_l : Finset (V × V)} {l : ℕ}
    {F : Finset (V × V)} {X : Finset V} :
    X ∈ residualTightFamily G E_l l F ↔ X ∈ tightFamily G E_l l ∧ enteringEdges F X = ∅ := by
  simp [residualTightFamily]

/-- Every $F$-tight set is in `tightFamily G E_l l`. -/
theorem residualTightFamily_subset_tightFamily [Fintype V] (G : KDSTInstance V)
    (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V)) :
    residualTightFamily G E_l l F ⊆ tightFamily G E_l l :=
  Finset.filter_subset _ _

/-- Residual family after adding edges $F'$ filters $\mathcal{F}^F$ by sets uncovered by $F'$. -/
theorem residualTightFamily_union [Fintype V] (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F F' : Finset (V × V)) :
    residualTightFamily G E_l l (F ∪ F') =
      (residualTightFamily G E_l l F).filter (fun X ↦ enteringEdges F' X = ∅) := by
  ext X
  simp only [mem_residualTightFamily, Finset.mem_filter, enteringEdges_union,
    Finset.union_eq_empty]
  tauto

/-- Membership characterization of `minimalElements 𝒢`. -/
theorem mem_minimalElements {𝒢 : Finset (Finset V)} {C : Finset V} :
    C ∈ minimalElements 𝒢 ↔ C ∈ 𝒢 ∧ ∀ D ∈ 𝒢, D ⊆ C → D = C := by
  simp [minimalElements]

/-- Every minimal element belongs to the ambient family. -/
theorem minimalElements_subset (𝒢 : Finset (Finset V)) : minimalElements 𝒢 ⊆ 𝒢 :=
  Finset.filter_subset _ _

/-- Every member of a finite set family contains an inclusion-minimal element of the family. -/
theorem exists_minimal_subset {𝒢 : Finset (Finset V)} {X : Finset V} (hX : X ∈ 𝒢) :
    ∃ C ∈ minimalElements 𝒢, C ⊆ X := by
  have hne : (𝒢.filter (fun D ↦ D ⊆ X)).Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, subset_rfl⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hCmem
  refine ⟨C, mem_minimalElements.mpr ⟨hCmem.1, fun D hD hDC ↦ ?_⟩, hCmem.2⟩
  have hDX : D ∈ 𝒢.filter (fun E ↦ E ⊆ X) :=
    Finset.mem_filter.mpr ⟨hD, hDC.trans hCmem.2⟩
  exact Finset.eq_of_subset_of_card_le hDC (hCmin D hDX)

/-- Characterization of `TerminalsZeroOutDeg`. -/
theorem KDSTInstance.terminalsZeroOutDeg_iff {G : KDSTInstance V} :
    G.TerminalsZeroOutDeg ↔ ∀ e ∈ G.edges, e.1 ∉ G.terminals := by
  rfl

/-- Semantic elimination of `TerminalsZeroOutDeg`: no edge in `G.edges` leaves a terminal. -/
theorem KDSTInstance.TerminalsZeroOutDeg.not_mem {G : KDSTInstance V}
    (hT : G.TerminalsZeroOutDeg) {e : V × V} (he : e ∈ G.edges) : e.1 ∉ G.terminals :=
  hT e he

/-- Characterization of `G.IsOutconnected l E_l` as `G.IsFeasibleKDST l E_l`. -/
theorem KDSTInstance.isOutconnected_iff {G : KDSTInstance V} {l : ℕ} {E_l : Finset (V × V)} :
    G.IsOutconnected l E_l ↔ G.IsFeasibleKDST l E_l :=
  Iff.rfl

/-- An $\ell$-outconnected edge set is a subset of `G.edges`. -/
theorem KDSTInstance.IsOutconnected.subset_edges {G : KDSTInstance V} {l : ℕ}
    {E_l : Finset (V × V)} (h : G.IsOutconnected l E_l) : E_l ⊆ G.edges :=
  h.1

/-- `residualTightFamily G E_l l F` equals the uncovered filter of `tightFamily G E_l l`. -/
theorem residualTightFamily_eq_filter [Fintype V] (G : KDSTInstance V) (E_l : Finset (V × V))
    (l : ℕ) (F : Finset (V × V)) :
    residualTightFamily G E_l l F =
      (tightFamily G E_l l).filter (fun X ↦ enteringEdges F X = ∅) := by
  ext X
  simp [mem_residualTightFamily]

/-- `minimalElements ∅ = ∅`. -/
theorem minimalElements_empty : minimalElements (∅ : Finset (Finset V)) = ∅ := by
  simp [minimalElements]

/-- Cardinality characterization of membership in `coreFamily 𝒢`. -/
theorem mem_coreFamily_iff_card_minimal_eq_one {𝒢 : Finset (Finset V)} {X : Finset V} :
    X ∈ coreFamily 𝒢 ↔
      X ∈ 𝒢 ∧ ((minimalElements 𝒢).filter (fun C ↦ C ⊆ X)).card = 1 := by
  simp [coreFamily]

/-- Membership in `coreFamily 𝒢` is equivalent to `IsCore 𝒢`. -/
theorem mem_coreFamily_iff {𝒢 : Finset (Finset V)} {X : Finset V} :
    X ∈ coreFamily 𝒢 ↔ IsCore 𝒢 X := by
  simp only [coreFamily, Finset.mem_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨hX, C, hC⟩
    refine ⟨hX, C, ?_, ?_⟩
    · have : C ∈ (minimalElements 𝒢).filter (fun D ↦ D ⊆ X) := by simp [hC]
      exact Finset.mem_filter.mp this
    · intro D hD
      have : D ∈ (minimalElements 𝒢).filter (fun E ↦ E ⊆ X) := Finset.mem_filter.mpr hD
      rw [hC] at this
      exact Finset.mem_singleton.mp this
  · rintro ⟨hX, C, hC, huniq⟩
    refine ⟨hX, C, ?_⟩
    ext D
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hD ↦ huniq D hD, fun hD ↦ hD ▸ hC⟩

/-- Membership in `strictCoreFamily T 𝒢` is equivalent to `IsStrictCore T 𝒢`. -/
theorem mem_strictCoreFamily_iff {T : Finset V} {𝒢 : Finset (Finset V)} {X : Finset V} :
    X ∈ strictCoreFamily T 𝒢 ↔ IsStrictCore T 𝒢 X := by
  simp only [strictCoreFamily, Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Any feasible $k$-DST solution has weight at least `optKDST G k`. -/
theorem optKDST_le {G : KDSTInstance V} {k : ℕ} {F : Finset (V × V)}
    (hF : G.IsFeasibleKDST k F) : optKDST G k ≤ edgeWeight G.weight F := by
  classical
  unfold optKDST
  set S := (G.edges.powerset.filter (fun F' ↦ G.IsFeasibleKDST k F')).image
    (edgeWeight G.weight)
  have hmem : edgeWeight G.weight F ∈ S :=
    Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF.1, hF⟩, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le S _ hmem

/-- Whenever a feasible $k$-DST solution exists, the optimum `optKDST G k` is attained. -/
theorem exists_optKDST {G : KDSTInstance V} {k : ℕ} (hfeas : ∃ F, G.IsFeasibleKDST k F) :
    ∃ F, G.IsFeasibleKDST k F ∧ edgeWeight G.weight F = optKDST G k := by
  classical
  unfold optKDST
  set S := (G.edges.powerset.filter (fun F' ↦ G.IsFeasibleKDST k F')).image
    (edgeWeight G.weight)
  obtain ⟨F₀, hF₀⟩ := hfeas
  have hne : S.Nonempty := ⟨edgeWeight G.weight F₀,
    Finset.mem_image.mpr ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF₀.1, hF₀⟩, rfl⟩⟩
  simp only [hne, ↓reduceDIte]
  have hmin : S.min' hne ∈ S := Finset.min'_mem S hne
  rcases Finset.mem_image.mp hmin with ⟨F, hF, hFeq⟩
  exact ⟨F, (Finset.mem_filter.mp hF).2, hFeq⟩

/-- `optKDST G k` is always non-negative. -/
theorem optKDST_nonneg {G : KDSTInstance V} {k : ℕ} : 0 ≤ optKDST G k := by
  classical
  by_cases hfeas : ∃ F, G.IsFeasibleKDST k F
  · obtain ⟨F, hF, heq⟩ := exists_optKDST hfeas
    rw [← heq]
    exact edgeWeight_nonneg (fun e he ↦ G.weight_nonneg e (hF.1 he))
  · unfold optKDST
    set S := (G.edges.powerset.filter (fun F' ↦ G.IsFeasibleKDST k F')).image
      (edgeWeight G.weight)
    have hempty : ¬ S.Nonempty := by
      rintro ⟨_, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨F, hF, _⟩
      exact hfeas ⟨F, (Finset.mem_filter.mp hF).2⟩
    simp only [hempty, ↓reduceDIte, le_refl]

/-- Any feasible connectivity augmentation has weight at least `optAug G E_l l`. -/
theorem optAug_le {G : KDSTInstance V} {E_l : Finset (V × V)} {l : ℕ} {F : Finset (V × V)}
    (hF : G.IsFeasibleAug E_l l F) : optAug G E_l l ≤ edgeWeight G.weight F := by
  classical
  unfold optAug
  set S := ((G.edges \ E_l).powerset.filter (fun F' ↦ G.IsFeasibleAug E_l l F')).image
    (edgeWeight G.weight)
  have hmem : edgeWeight G.weight F ∈ S :=
    Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF.1, hF⟩, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le S _ hmem

/-- Whenever a feasible augmentation exists, the optimum `optAug G E_l l` is attained. -/
theorem exists_optAug {G : KDSTInstance V} {E_l : Finset (V × V)} {l : ℕ}
    (hfeas : ∃ F, G.IsFeasibleAug E_l l F) :
    ∃ F, G.IsFeasibleAug E_l l F ∧ edgeWeight G.weight F = optAug G E_l l := by
  classical
  unfold optAug
  set S := ((G.edges \ E_l).powerset.filter (fun F' ↦ G.IsFeasibleAug E_l l F')).image
    (edgeWeight G.weight)
  obtain ⟨F₀, hF₀⟩ := hfeas
  have hne : S.Nonempty := ⟨edgeWeight G.weight F₀,
    Finset.mem_image.mpr ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF₀.1, hF₀⟩, rfl⟩⟩
  simp only [hne, ↓reduceDIte]
  have hmin : S.min' hne ∈ S := Finset.min'_mem S hne
  rcases Finset.mem_image.mp hmin with ⟨F, hF, hFeq⟩
  exact ⟨F, (Finset.mem_filter.mp hF).2, hFeq⟩

/-- `optAug G E_l l` is always non-negative. -/
theorem optAug_nonneg {G : KDSTInstance V} {E_l : Finset (V × V)} {l : ℕ} :
    0 ≤ optAug G E_l l := by
  classical
  by_cases hfeas : ∃ F, G.IsFeasibleAug E_l l F
  · obtain ⟨F, hF, heq⟩ := exists_optAug hfeas
    rw [← heq]
    exact edgeWeight_nonneg (fun e he ↦ G.weight_nonneg e (Finset.mem_sdiff.mp (hF.1 he)).1)
  · unfold optAug
    set S := ((G.edges \ E_l).powerset.filter (fun F' ↦ G.IsFeasibleAug E_l l F')).image
      (edgeWeight G.weight)
    have hempty : ¬ S.Nonempty := by
      rintro ⟨_, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨F, hF, _⟩
      exact hfeas ⟨F, (Finset.mem_filter.mp hF).2⟩
    simp only [hempty, ↓reduceDIte, le_refl]

end BasicAPI

section MengerBridge

/-- Outgoing arcs of `S` in `edgeDigraph F` coincide with `enteringEdges F (univ \ S)`. -/
theorem outArcs_edgeDigraph_eq_enteringEdges {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (V × V)) (S : Finset V) :
    (edgeDigraph F).outArcs S = enteringEdges F (Finset.univ \ S) := by
  ext ⟨u, v⟩
  rw [Digraph.mem_outArcs]
  simp only [mem_enteringEdges, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, edgeDigraph]
  tauto

/-- **Menger / max-flow min-cut equivalence for a single terminal**: for $r \neq t$, there exist
`k` edge-disjoint directed $rt$-paths in $(V, F)$ if and only if every cut $U \subseteq V \setminus
\{r\}$ containing $t$ has $|\varrho_F(U)| \ge k$. -/
theorem hasEdgeDisjointPaths_iff_forall_cut {V : Type*} [Finite V] [DecidableEq V]
    (F : Finset (V × V)) {r t : V} (hrt : r ≠ t) (k : ℕ) :
    HasEdgeDisjointPaths F r t k ↔
      ∀ U : Finset V, r ∉ U → t ∈ U → k ≤ (enteringEdges F U).card := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨P, hP, hdisj⟩ U hr ht
    let S := Finset.univ \ U
    have hrS : r ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
    have htS : t ∉ S := by simp [S, ht]
    have hcut : (edgeDigraph F).IsArcCut r t ((edgeDigraph F).outArcs S) :=
      Digraph.isArcCut_outArcs (edgeDigraph F) hrS htS
    have hle := Digraph.card_le_card_of_arcDisjoint_of_isArcCut hP hdisj hcut
    have heq : Finset.univ \ S = U := by
      ext v
      simp [S]
    rw [outArcs_edgeDigraph_eq_enteringEdges, heq] at hle
    exact hle
  · intro hcut
    obtain ⟨S, hrS, htS, P, hP, hdisj⟩ :=
      exists_arcDisjoint_eq_outArcs (edgeDigraph F) hrt
    let U := Finset.univ \ S
    have hrU : r ∉ U := by simp [U, hrS]
    have htU : t ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htS⟩
    have hk : k ≤ ((edgeDigraph F).outArcs S).card := by
      rw [outArcs_edgeDigraph_eq_enteringEdges]
      exact hcut U hrU htU
    refine ⟨fun i ↦ P (Fin.castLE hk i), fun i ↦ hP (Fin.castLE hk i), ?_⟩
    intro i j hij
    exact hdisj (fun h ↦ hij (Fin.castLE_injective hk h))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cut characterization of $k$-DST feasibility** (`main.tex:236`): $F \subseteq E$ is feasible
for $k$-DST if and only if $|\varrho_F(U)| \ge k$ for every $U \in \mathcal{U}$. -/
theorem isFeasibleKDST_iff_forall_cut (G : KDSTInstance V) (k : ℕ) (F : Finset (V × V)) :
    G.IsFeasibleKDST k F ↔
      F ⊆ G.edges ∧ ∀ U ∈ targetFamily G, k ≤ (enteringEdges F U).card := by
  constructor
  · rintro ⟨hsub, hpaths⟩
    refine ⟨hsub, fun U hU ↦ ?_⟩
    rw [mem_targetFamily] at hU
    obtain ⟨t, ht⟩ := hU.2
    rw [Finset.mem_inter] at ht
    have hrt : G.root ≠ t := fun h ↦ G.root_not_mem_terminals (h ▸ ht.2)
    exact (hasEdgeDisjointPaths_iff_forall_cut F hrt k).mp (hpaths t ht.2) U hU.1 ht.1
  · rintro ⟨hsub, hcuts⟩
    refine ⟨hsub, fun t ht ↦ ?_⟩
    have hrt : G.root ≠ t := fun h ↦ G.root_not_mem_terminals (h ▸ ht)
    rw [hasEdgeDisjointPaths_iff_forall_cut F hrt k]
    intro U hrU htU
    exact hcuts U (mem_targetFamily.mpr ⟨hrU, ⟨t, Finset.mem_inter.mpr ⟨htU, ht⟩⟩⟩)

/-- **Cut characterization of connectivity augmentation** (`main.tex:248, 367`): assuming $E_\ell$
is $\ell$-outconnected, $F \subseteq E \setminus E_\ell$ is a feasible connectivity augmentation
if and only if $F$ covers every tight set $U \in \mathcal{U}_\ell$. -/
theorem isFeasibleAug_iff_forall_tightCut (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F : Finset (V × V)) :
    G.IsFeasibleAug E_l l F ↔ F ⊆ G.edges \ E_l ∧ CoversFamily F (tightFamily G E_l l) := by
  have hEl_cuts := (isFeasibleKDST_iff_forall_cut G l E_l).mp hEl
  constructor
  · rintro ⟨hsub, hpaths⟩
    have hdisj : Disjoint E_l F := by
      rw [Finset.disjoint_right]
      intro e heF
      exact (Finset.mem_sdiff.mp (hsub heF)).2
    have hunion_cuts : ∀ U ∈ targetFamily G, l + 1 ≤ (enteringEdges (E_l ∪ F) U).card := by
      have hfeas : G.IsFeasibleKDST (l + 1) (E_l ∪ F) := by
        refine ⟨Finset.union_subset hEl.1 (hsub.trans Finset.sdiff_subset), hpaths⟩
      exact ((isFeasibleKDST_iff_forall_cut G (l + 1) (E_l ∪ F)).mp hfeas).2
    refine ⟨hsub, fun U hU ↦ ?_⟩
    rw [mem_tightFamily] at hU
    have hge := hunion_cuts U hU.1
    rw [card_enteringEdges_union_of_disjoint hdisj, hU.2] at hge
    rw [Covers, ← Finset.card_pos]
    omega
  · rintro ⟨hsub, hcov⟩
    have hdisj : Disjoint E_l F := by
      rw [Finset.disjoint_right]
      intro e heF
      exact (Finset.mem_sdiff.mp (hsub heF)).2
    have hcuts : ∀ U ∈ targetFamily G, l + 1 ≤ (enteringEdges (E_l ∪ F) U).card := by
      intro U hU
      rw [card_enteringEdges_union_of_disjoint hdisj]
      have hElU := hEl_cuts.2 U hU
      by_cases heq : (enteringEdges E_l U).card = l
      · have hpos : 0 < (enteringEdges F U).card :=
          Finset.card_pos.mpr (hcov U (mem_tightFamily.mpr ⟨hU, heq⟩))
        omega
      · omega
    have hfeas := (isFeasibleKDST_iff_forall_cut G (l + 1) (E_l ∪ F)).mpr
      ⟨Finset.union_subset hEl.1 (hsub.trans Finset.sdiff_subset), hcuts⟩
    exact ⟨hsub, hfeas.2⟩

/-- Residual-family characterization of connectivity augmentation: $F$ is feasible iff
$\mathcal{F}^F = \emptyset$. -/
theorem isFeasibleAug_iff_residualTightFamily_eq_empty (G : KDSTInstance V)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (F : Finset (V × V)) :
    G.IsFeasibleAug E_l l F ↔
      F ⊆ G.edges \ E_l ∧ residualTightFamily G E_l l F = ∅ := by
  rw [isFeasibleAug_iff_forall_tightCut G hEl F]
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro X hX
    rw [mem_residualTightFamily] at hX
    exact (covers_iff_enteringEdges_ne_empty.mp (hcov X hX.1)) hX.2
  · rintro ⟨hsub, hemp⟩
    refine ⟨hsub, fun U hU ↦ ?_⟩
    rw [covers_iff_enteringEdges_ne_empty]
    intro h0
    have hmem : U ∈ residualTightFamily G E_l l F := mem_residualTightFamily.mpr ⟨hU, h0⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty U hmem

end MengerBridge

section FiniteMenger

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Any feasible $k$-DST solution $F^*$ yields a feasible connectivity augmentation $F^* \setminus
E_\ell$ for every $\ell < k$ (`main.tex:348-352`). -/
theorem isFeasibleAug_sdiff_of_isFeasibleKDST (G : KDSTInstance V) {E_l F_star : Finset (V × V)}
    {l k : ℕ} (hlk : l < k) (hEl : G.IsOutconnected l E_l)
    (hFstar : G.IsFeasibleKDST k F_star) :
    G.IsFeasibleAug E_l l (F_star \ E_l) := by
  have := Fintype.ofFinite V
  rw [isFeasibleAug_iff_forall_tightCut G hEl]
  refine ⟨Finset.sdiff_subset_sdiff hFstar.1 subset_rfl, fun U hU ↦ ?_⟩
  rw [mem_tightFamily] at hU
  have hk := ((isFeasibleKDST_iff_forall_cut G k F_star).mp hFstar).2 U hU.1
  rw [Covers, ← Finset.card_pos, enteringEdges_sdiff]
  have hcard : (enteringEdges F_star U).card - (enteringEdges E_l U).card ≤
      (enteringEdges F_star U \ enteringEdges E_l U).card := Finset.le_card_sdiff _ _
  omega

/-- Therefore $\mathrm{opt}_{\mathrm{aug}}(G, E_\ell) \le \mathrm{opt}(G)$ whenever $\ell < k$
and $G$ has a feasible $k$-DST solution (`main.tex:351`). -/
theorem optAug_le_optKDST (G : KDSTInstance V) {E_l : Finset (V × V)} {l k : ℕ}
    (hlk : l < k) (hEl : G.IsOutconnected l E_l) (hfeas : ∃ F, G.IsFeasibleKDST k F) :
    optAug G E_l l ≤ optKDST G k := by
  obtain ⟨F_star, hFstar, hopt⟩ := exists_optKDST hfeas
  have haug := isFeasibleAug_sdiff_of_isFeasibleKDST G hlk hEl hFstar
  calc optAug G E_l l
      ≤ edgeWeight G.weight (F_star \ E_l) := optAug_le haug
    _ ≤ edgeWeight G.weight F_star :=
        edgeWeight_mono Finset.sdiff_subset (fun e he ↦ G.weight_nonneg e (hFstar.1 he))
    _ = optKDST G k := hopt

end FiniteMenger

end Papers.arxiv_2407_07543
