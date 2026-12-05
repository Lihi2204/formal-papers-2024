module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GeneralHenneberg
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Concentration.UniformSubset

/-!
# Preliminaries for Minimum Degree Conditions for Graph Rigidity

Foundational definitions, sharpness constructions, open conjecture, and preliminary lemmas from
Sections 1 and 2 of Michael Krivelevich, Alan Lew, and Peleg Michaeli, *Minimum degree conditions
for graph rigidity* (`arXiv:2412.14364`), formalized under standard Lean axioms:

1. **$d$-rigidity closure**: `rigidityClosure`, `IsRigidityClosed`, rank/kernel characterizations,
   clique structure of induced rigid subgraphs, $0$-extensions, and overlapping cliques.
2. **Vertex $d$-connectivity, $\mathrm{OK}_{m, n, d}$, and main conjecture**:
   `SimpleGraph.IsVertexConnected`, $\delta(G) \ge (n + d)/2 - 1 \implies d$-connectivity,
   $\mathrm{OK}_{m, m, d}$ sharpness, and `MinDegreeRigidityConjecture`.
3. **Strong $d$-rigid partitions**: `IsVertexColoring`, `coloringOfAssign`, `IsVertexPartition`,
   `pairSubgraph`, `IsStrongRigidPartition`, `AdmitsStrongRigidPartition`, monotonicity, and
   axis-placement proof.
4. **Pseudocomplete colorings and $\psi_s(G)$**: `IsPseudocompleteColoring`,
   `pseudoachromaticNumber`, and $K_{d, n}$ sharpness ($\delta = d$, $\psi_s = d + 1$).
5. **Concentration**: binomial lower-tail Chernoff and swap-Lipschitz Azuma without replacement.

## Main declarations

* `Papers.«arxiv-2412.14364».rigidityClosure`, `Papers.«arxiv-2412.14364».IsRigidityClosed`,
  `Papers.«arxiv-2412.14364».isRigidGraph_induce_insert_of_degreeIn_ge`,
  `Papers.«arxiv-2412.14364».adj_of_isRigidityClosed_common_clique_neighbors`,
  `Papers.«arxiv-2412.14364».isVertexConnected_of_isRigidGraph`,
  `Papers.«arxiv-2412.14364».isVertexConnected_of_minDegree_ge`,
  `Papers.«arxiv-2412.14364».overlappingCliques`,
  `Papers.«arxiv-2412.14364».MinDegreeRigidityConjecture`,
  `Papers.«arxiv-2412.14364».coloringOfAssign`, `Papers.«arxiv-2412.14364».pairSubgraph`,
  `Papers.«arxiv-2412.14364».IsStrongRigidPartition`,
  `Papers.«arxiv-2412.14364».isRigidGraph_of_admitsStrongRigidPartition`,
  `Papers.«arxiv-2412.14364».pseudoachromaticNumber`,
  `Papers.«arxiv-2412.14364».chernoff_binomial_lower_tail`,
  `Papers.«arxiv-2412.14364».azuma_without_replacement`.

## Source correspondence

* Section 1 (`dirac.tex`, lines 473--622): `isVertexConnected_of_isRigidGraph`,
  `isVertexConnected_of_minDegree_ge`, `overlappingCliques`, `isRigidGraph_overlappingCliques`,
  `overlappingCliques_minDegree`, `MinDegreeRigidityConjecture` (`\label{conj:main}`),
  `pseudoachromaticNumber`, `pseudoachromaticNumber_completeBipartiteGraph`.
* Section 2.1 (`\label{sec:closure}`): `rigidityClosure`, `IsRigidityClosed`,
  `adj_of_isRigidityClosed_common_clique_neighbors` (`\label{lem:extension_in_closure}`),
  `isRigidGraph_induce_insert_of_degreeIn_ge` (`\label{lem:extension}`).
* Section 2.2 (`\label{sec:rigid_partition}`): `IsVertexColoring`, `coloringOfAssign`,
  `IsVertexPartition`, `pairSubgraph`, `IsStrongRigidPartition`,
  `isRigidGraph_of_admitsStrongRigidPartition` (`\label{thm:strong_rigid_partition}`).
* Section 2.3: `chernoff_binomial_lower_tail` (`\label{thm:chernoff}`),
  `azuma_without_replacement` (`\label{lem:azuma:worepl}`).
-/

@[expose] public section

open Finset
open scoped EuclideanGeometry InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2412_14364

/-! ### 1. The $d$-rigidity closure and $0$-extensions -/

section RigidityClosure

/-- The $d$-rigidity closure $\mathsf{C}_d(G)$ of a finite simple graph $G$: distinct vertices
$u$ and $v$ are adjacent when adjoining $\{u, v\}$ preserves the generic $d$-rigidity rank. -/
noncomputable def rigidityClosure {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).rigidityRank d = G.rigidityRank d
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem rigidityClosure_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (u v : V) :
    (rigidityClosure G d).Adj u v =
      (u ≠ v ∧ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).rigidityRank d = G.rigidityRank d) := rfl

@[simp, grind =]
theorem rigidityClosure_adj {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (u v : V) :
    (rigidityClosure G d).Adj u v ↔
      u ≠ v ∧ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).rigidityRank d = G.rigidityRank d := Iff.rfl

/-- Every finite simple graph is a spanning subgraph of its $d$-rigidity closure. -/
theorem le_rigidityClosure {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    G ≤ rigidityClosure G d := fun u v huv ↦ by
  refine ⟨G.ne_of_adj huv, ?_⟩
  have hsub : SimpleGraph.fromEdgeSet {s(u, v)} ≤ G := fun a b hab ↦ by
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
    exact hab.1.elim (fun ⟨rfl, rfl⟩ ↦ huv) (fun ⟨rfl, rfl⟩ ↦ huv.symm)
  rw [sup_eq_left.mpr hsub]

/-- Generic rigidity-matrix rank characterization of adjacency in $\mathsf{C}_d(G)$. -/
theorem rigidityClosure_adj_iff_finrank_of_isGenericConfig {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) {u v : V} (huv : u ≠ v) :
    (rigidityClosure G d).Adj u v ↔
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) =
        Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap
          (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p)) := by
  rw [rigidityClosure_adj, and_iff_right huv,
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).rigidityRank_eq_finrank_range_of_isGenericConfig hp,
    G.rigidityRank_eq_finrank_range_of_isGenericConfig hp, eq_comm]

/-- Infinitesimal flex-kernel characterization of adjacency in $\mathsf{C}_d(G)$ at any generic
configuration $p \colon V \to \mathbb{R}^d$. -/
theorem rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) {u v : V} (huv : u ≠ v) :
    (rigidityClosure G d).Adj u v ↔
      ∀ ξ ∈ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p),
        ⟪p u - p v, ξ u - ξ v⟫_ℝ = 0 := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hle : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G' p) ≤
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := fun ξ hξ ↦ by
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hξ ⊢
    exact fun a b hab ↦ hξ a b (Or.inl hab)
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  have hrn2 :=
    LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G' p)
  rw [rigidityClosure_adj_iff_finrank_of_isGenericConfig G hp huv]
  change Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G' p)) ↔ _
  refine ⟨fun hrank ξ hξ ↦ ?_, fun hall ↦ ?_⟩
  · have hker_eq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hξ' : ξ ∈ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G' p) := hker_eq ▸ hξ
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hξ'
    exact hξ' u v (Or.inr ⟨Set.mem_singleton _, huv⟩)
  · have hker_eq : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G' p) =
        LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := by
      refine le_antisymm hle fun ξ hξ ↦ ?_
      have hξG := hξ
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hξ ⊢
      intro a b hab
      rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff] at hab
      rcases hab with hab | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, -⟩
      · exact hξ a b hab
      · rw [ha, hb]; exact hall ξ hξG
      · rw [ha, hb, show p v - p u = -(p u - p v) by abel, show ξ v - ξ u = -(ξ u - ξ v) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
        exact hall ξ hξG
    rw [hker_eq] at hrn2; omega

/-- Monotonicity of the $d$-rigidity closure with respect to spanning subgraph inclusion. -/
theorem rigidityClosure_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) (d : ℕ) :
    rigidityClosure G d ≤ rigidityClosure H d := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  intro u v huv
  have hne : u ≠ v := (rigidityClosure G d).ne_of_adj huv
  rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig G hp hne] at huv
  rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig H hp hne]
  intro ξ hξ
  refine huv ξ ?_
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hξ ⊢
  exact fun a b hab ↦ hξ a b (hle hab)

/-- At any generic configuration $p$, the Asimow--Roth rigidity operators of $\mathsf{C}_d(G)$ and
$G$ have identical kernels. -/
theorem ker_asimowRothRigidityMap_rigidityClosure_of_isGenericConfig {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) :
    LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap (rigidityClosure G d) p) =
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hξ ⊢
    exact fun a b hab ↦ hξ a b (le_rigidityClosure G d hab)
  · rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    exact fun u v huv ↦ (rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig G hp
      ((rigidityClosure G d).ne_of_adj huv)).mp huv ξ hξ

/-- Taking the $d$-rigidity closure preserves the generic $d$-rigidity rank. -/
@[simp]
theorem rigidityRank_rigidityClosure {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (rigidityClosure G d).rigidityRank d = G.rigidityRank d := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  rw [(rigidityClosure G d).rigidityRank_eq_finrank_range_of_isGenericConfig hp,
    G.rigidityRank_eq_finrank_range_of_isGenericConfig hp]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker
    (EuclideanGeometry.asimowRothRigidityMap (rigidityClosure G d) p)
  rw [ker_asimowRothRigidityMap_rigidityClosure_of_isGenericConfig G hp] at hrn2; omega

/-- Idempotence of the $d$-rigidity closure: $\mathsf{C}_d(\mathsf{C}_d(G)) = \mathsf{C}_d(G)$. -/
@[simp]
theorem rigidityClosure_idem {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    rigidityClosure (rigidityClosure G d) d = rigidityClosure G d := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig (rigidityClosure G d) hp huv,
      ker_asimowRothRigidityMap_rigidityClosure_of_isGenericConfig G hp,
      rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig G hp huv]

/-- A finite simple graph $G$ is $d$-closed if it coincides with its $d$-rigidity closure. -/
def IsRigidityClosed {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  rigidityClosure G d = G

theorem isRigidityClosed_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    IsRigidityClosed G d = (rigidityClosure G d = G) := rfl

@[simp, grind =]
theorem isRigidityClosed_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    IsRigidityClosed G d ↔ rigidityClosure G d = G := Iff.rfl

/-- Every $d$-rigidity closure is $d$-closed. -/
theorem isRigidityClosed_rigidityClosure {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    IsRigidityClosed (rigidityClosure G d) d := rigidityClosure_idem G d

/-- The complete graph $K_V$ on any finite vertex set is $d$-closed for all $d \in \mathbb{N}$. -/
theorem isRigidityClosed_top {V : Type*} [Fintype V] (d : ℕ) :
    IsRigidityClosed (⊤ : SimpleGraph V) d :=
  isRigidityClosed_iff.mpr (top_unique (le_rigidityClosure ⊤ d))

/-- A finite simple graph is $d$-rigid if and only if its $d$-rigidity closure is $d$-rigid. -/
@[simp]
theorem isRigidGraph_rigidityClosure_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (rigidityClosure G d).IsRigidGraph d ↔ G.IsRigidGraph d := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  have hker := ker_asimowRothRigidityMap_rigidityClosure_of_isGenericConfig G hp
  refine ⟨fun hcl ↦ ⟨p, ?_⟩, fun hG ↦ ⟨p, ?_⟩⟩
  · have h := SimpleGraph.isRigidGraph_iff_forall_isGenericConfig.mp hcl p hp
    rwa [EuclideanGeometry.isInfinitesimallyRigid_iff, hker,
      ← EuclideanGeometry.isInfinitesimallyRigid_iff] at h
  · have h := SimpleGraph.isRigidGraph_iff_forall_isGenericConfig.mp hG p hp
    rwa [EuclideanGeometry.isInfinitesimallyRigid_iff, ← hker,
      ← EuclideanGeometry.isInfinitesimallyRigid_iff] at h

/-- A finite simple graph is $d$-rigid if and only if its $d$-rigidity closure is complete. -/
theorem isRigidGraph_iff_rigidityClosure_eq_top {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) : G.IsRigidGraph d ↔ rigidityClosure G d = ⊤ := by
  refine ⟨fun hG ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
    have hker := EuclideanGeometry.isInfinitesimallyRigid_iff.mp
      (SimpleGraph.isRigidGraph_iff_forall_isGenericConfig.mp hG p hp)
    ext u v; simp only [SimpleGraph.top_adj]
    refine ⟨SimpleGraph.ne_of_adj _, fun huv ↦ ?_⟩
    rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig G hp huv, hker]
    exact fun ξ hξ ↦ (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := ⊤) (p := p)).mp
      (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ p hξ) u v huv
  · rw [← isRigidGraph_rigidityClosure_iff G d, htop]; exact SimpleGraph.isRigidGraph_top d

/-- In a $d$-closed graph, every vertex subset inducing a $d$-rigid subgraph is a clique. -/
theorem isClique_of_isRigidityClosed_induce_isRigidGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hclosed : IsRigidityClosed G d) {S : Set V}
    (hS : (G.induce S).IsRigidGraph d) : G.IsClique S := by
  intro u hu v hv huv
  rw [← isRigidityClosed_iff.mp hclosed]
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig G hp huv]
  intro ξ hξ
  let pS : S → EuclideanSpace ℝ (Fin d) := p ∘ Subtype.val
  have hrigS := SimpleGraph.isRigidGraph_iff_forall_isGenericConfig.mp hS pS
    (hp.comp_injective Subtype.val_injective)
  have hξS : (ξ ∘ Subtype.val) ∈
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap (G.induce S) pS) :=
    (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := G.induce S) (p := pS)).mpr
      fun a b hab ↦ (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := G) (p := p)).mp
        hξ a.1 b.1 hab
  have htriv : (ξ ∘ Subtype.val) ∈ EuclideanGeometry.trivialFlexSubmodule pS :=
    (EuclideanGeometry.isInfinitesimallyRigid_iff.mp hrigS) ▸ hξS
  exact (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := ⊤) (p := pS)).mp
    (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ pS htriv)
    ⟨u, hu⟩ ⟨v, hv⟩ (fun h ↦ huv (congrArg Subtype.val h))

/-- The $0$-extension property: adjoining a new vertex adjacent to at least $d$ vertices of a
$d$-rigid graph produces a $d$-rigid graph. -/
theorem isRigidGraph_zeroExtension {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsRigidGraph d) {N : Finset V} (hN : d ≤ N.card) :
    (G.zeroExtension (N : Set V)).IsRigidGraph d := by
  let _ := Fintype.ofFinite V
  obtain ⟨N₀, hN₀_sub, hN₀_card⟩ := Finset.exists_subset_card_eq hN
  refine SimpleGraph.IsRigidGraph.mono (G := G.zeroExtension (N₀ : Set V))
    (fun a b hab ↦ by rcases a with _ | u <;> rcases b with _ | v <;>
      first | exact hab | exact hN₀_sub hab) ?_
  have hV : d ≤ Fintype.card V := hN₀_card ▸ N₀.card_le_univ
  have hOpt : d ≤ Fintype.card (Option V) := by rw [Fintype.card_option]; omega
  rw [SimpleGraph.isRigidGraph_iff_rigidityRank hOpt,
    SimpleGraph.rigidityRank_zeroExtension G hN₀_card, Fintype.card_option, mul_add, mul_one]
  have hrk := (SimpleGraph.isRigidGraph_iff_rigidityRank hV).mp hG; omega

/-- Every $d$-dimensional Henneberg $0$-extension step preserves $d$-rigidity. -/
theorem IsZeroExtensionStep.isRigidGraph {V W : Type*} [Finite V] {G : SimpleGraph V}
    {G' : SimpleGraph W} {d : ℕ} (hG : G.IsRigidGraph d)
    (hstep : G.IsZeroExtensionStep d G') : G'.IsRigidGraph d := by
  obtain ⟨N, hN, ⟨e⟩⟩ := SimpleGraph.isZeroExtensionStep_iff.mp hstep
  exact (e.isRigidGraph_iff d).mp (isRigidGraph_zeroExtension hG hN.ge)

/-- Induced-subgraph $0$-extension property: if $A \subseteq V$ induces a $d$-rigid subgraph of $G$
and $x \notin A$ has at least $d$ neighbors in $A$, then $A \cup \{x\}$ induces a $d$-rigid
subgraph of $G$. -/
theorem isRigidGraph_induce_insert_of_degreeIn_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {x : V} {d : ℕ}
    (hA : (G.induce (A : Set V)).IsRigidGraph d) (hx : x ∉ A) (hdeg : d ≤ G.degreeIn A x) :
    (G.induce ((insert x A : Finset V) : Set V)).IsRigidGraph d := by
  let N : Finset ↥(A : Set V) := Finset.univ.filter fun y : ↥(A : Set V) ↦ G.Adj x y.1
  have hNcard : N.card = G.degreeIn A x := by
    rw [SimpleGraph.degreeIn_def]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ SimpleGraph.mem_neighborFinsetIn.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ ?_
    rcases SimpleGraph.mem_neighborFinsetIn.mp hz with ⟨hzA, hadj⟩
    exact ⟨⟨z, hzA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  let e : Option ↥(A : Set V) ≃ ↥((insert x A : Finset V) : Set V) :=
    { toFun := fun
        | none => ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x A)⟩
        | some y => ⟨y.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem y.2)⟩
      invFun := fun z ↦ if hzx : z.1 = x then none else
        some ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hzx⟩
      left_inv := fun | none => by simp | some y => by simp [show y.1 ≠ x from fun h ↦ hx (h ▸ y.2)]
      right_inv := fun z ↦ Subtype.ext <| by by_cases hzx : z.1 = x <;> simp [hzx] }
  let φ : (G.induce (A : Set V)).zeroExtension (N : Set ↥(A : Set V)) ≃g
      G.induce ((insert x A : Finset V) : Set V) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        rcases a with _ | u <;> rcases b with _ | v <;> simp [e, N, G.adj_comm] }
  exact (φ.isRigidGraph_iff d).mp (isRigidGraph_zeroExtension hA (hNcard ▸ hdeg))

private lemma induce_eq_top_of_isClique {V : Type*} (G : SimpleGraph V) {S : Set V}
    (hS : G.IsClique S) : G.induce S = ⊤ := by
  ext a b; simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.top_adj]
  exact ⟨fun h ↦ Subtype.coe_ne_coe.mp (G.ne_of_adj h),
    fun hne ↦ hS a.2 b.2 (Subtype.coe_ne_coe.mpr hne)⟩

/-- General common-clique-neighbor closure property: in a $d$-closed graph $G$, if $U$ is a clique
of size at least $d$ and $v, w \in V \setminus U$ are distinct vertices both adjacent to every
vertex of $U$, then $v$ and $w$ are adjacent in $G$. -/
theorem adj_of_isRigidityClosed_common_clique_neighbors_of_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hclosed : IsRigidityClosed G d) {U : Finset V}
    (hU : G.IsClique (U : Set V)) (hUcard : d ≤ U.card) {v w : V} (hvU : v ∉ U) (hwU : w ∉ U)
    (hvw : v ≠ w) (hv : ∀ u ∈ U, G.Adj v u) (hw : ∀ u ∈ U, G.Adj w u) : G.Adj v w := by
  classical
  have hU_rig : (G.induce (U : Set V)).IsRigidGraph d :=
    induce_eq_top_of_isClique G hU ▸ SimpleGraph.isRigidGraph_top d
  have hv_deg : d ≤ G.degreeIn U v := hUcard.trans <| Finset.card_le_card fun u hu ↦
    SimpleGraph.mem_neighborFinsetIn.mpr ⟨hu, hv u hu⟩
  have hvU_rig := isRigidGraph_induce_insert_of_degreeIn_ge G hU_rig hvU hv_deg
  have hw_deg : d ≤ G.degreeIn (insert v U) w := hUcard.trans <| Finset.card_le_card fun u hu ↦
    SimpleGraph.mem_neighborFinsetIn.mpr ⟨Finset.mem_insert_of_mem hu, hw u hu⟩
  have hvwU_rig := isRigidGraph_induce_insert_of_degreeIn_ge G hvU_rig
    (by simp [hvw.symm, hwU]) hw_deg
  exact isClique_of_isRigidityClosed_induce_isRigidGraph hclosed hvwU_rig
    (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self v U)))
    (Finset.mem_coe.mpr (Finset.mem_insert_self w _)) hvw

/-- Common-clique-neighbor property in $d$-closed graphs: if $G$ is $d$-closed, $U$ is a clique of
size $d$, and $v, w \in V \setminus U$ are distinct vertices both adjacent to all vertices of $U$,
then $v$ and $w$ are adjacent in $G$. -/
theorem adj_of_isRigidityClosed_common_clique_neighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hclosed : IsRigidityClosed G d) {U : Finset V}
    (hU : G.IsClique (U : Set V)) (hUcard : U.card = d) {v w : V} (hvU : v ∉ U) (hwU : w ∉ U)
    (hvw : v ≠ w) (hv : ∀ u ∈ U, G.Adj v u) (hw : ∀ u ∈ U, G.Adj w u) : G.Adj v w :=
  adj_of_isRigidityClosed_common_clique_neighbors_of_le hclosed hU hUcard.ge hvU hwU hvw hv hw

/-- If $K_1$ and $K_2$ are cliques in $G$ intersecting in at least $d$ vertices, then $K_1 \cup K_2$
induces a $d$-rigid subgraph of $G$. -/
theorem isRigidGraph_induce_union_cliques_of_inter_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {K₁ K₂ : Finset V} {d : ℕ} (hK₁ : G.IsClique (K₁ : Set V))
    (hK₂ : G.IsClique (K₂ : Set V)) (hinter : d ≤ (K₁ ∩ K₂).card) :
    (G.induce ((K₁ ∪ K₂ : Finset V) : Set V)).IsRigidGraph d := by
  classical
  suffices ∀ S : Finset V, S ⊆ K₂ \ K₁ →
      (G.induce ((K₁ ∪ S : Finset V) : Set V)).IsRigidGraph d by
    have h := this (K₂ \ K₁) Finset.Subset.rfl
    rwa [Finset.union_sdiff_self_eq_union] at h
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro _; rw [Finset.union_empty]
    exact induce_eq_top_of_isClique G hK₁ ▸ SimpleGraph.isRigidGraph_top d
  | @insert x S hxS ih =>
    intro hsub
    rcases Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self x S)) with ⟨hxK₂, hxK₁⟩
    have hdeg : d ≤ G.degreeIn (K₁ ∪ S) x := hinter.trans <| Finset.card_le_card fun y hy ↦ by
      rcases Finset.mem_inter.mp hy with ⟨hyK₁, hyK₂⟩
      exact SimpleGraph.mem_neighborFinsetIn.mpr
        ⟨Finset.mem_union_left S hyK₁, hK₂ hxK₂ hyK₂ (fun h ↦ hxK₁ (h ▸ hyK₁))⟩
    have hins := isRigidGraph_induce_insert_of_degreeIn_ge G
      (ih ((Finset.subset_insert x S).trans hsub)) (by simp [hxK₁, hxS]) hdeg
    rwa [Finset.union_insert]

end RigidityClosure

/-! ### 2. Vertex $d$-connectivity, overlapping cliques $\mathrm{OK}_{m, n, d}$, and conjecture -/

section ConnectivityAndOverlappingCliques

private lemma isVertexConnected_nat_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) :
    G.IsVertexConnected (d : ℕ∞) ↔ d < Fintype.card V ∧
      ∀ S : Finset V, S.card < d → (G.induce ((Sᶜ : Finset V) : Set V)).Connected := by
  rw [SimpleGraph.isVertexConnected_iff, ENat.card_eq_coe_fintype_card]
  have hcard : (d : ℕ∞) + 1 ≤ (Fintype.card V : ℕ∞) ↔ d < Fintype.card V := by
    rw [show (d : ℕ∞) + 1 = ((d + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le]; omega
  rw [hcard]; refine and_congr_right fun hlt ↦ ⟨fun h S hS ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨u, hu⟩ : (Sᶜ : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl]; omega
    rw [Finset.coe_compl, SimpleGraph.connected_iff]
    exact ⟨h (by rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]),
      ⟨⟨u, Finset.mem_compl.mp hu⟩⟩⟩
  · lift s to Finset V using Set.toFinite s
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
    exact Finset.coe_compl s ▸ (h s hs).preconnected

/-- Every $d$-rigid graph on more than $d$ vertices is $d$-connected. -/
theorem isVertexConnected_of_isRigidGraph {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hdV : d < Fintype.card V) (hG : G.IsRigidGraph d) : G.IsVertexConnected (d : ℕ∞) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (isVertexConnected_nat_iff G 0).mpr ⟨hdV, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
    exact (SimpleGraph.isRigidGraph_iff_forall_isGenericConfig.mp hG p hp).isVertexConnected
      hd hdV hp.inGeneralPosition

/-- Every $n$-vertex graph ($n > d$) with minimum degree $\delta(G) \ge (n + d)/2 - 1$ is
$d$-connected. -/
theorem isVertexConnected_of_minDegree_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n d : ℕ} (hcard : Fintype.card V = n) (hdn : d < n)
    (hmin : ((n : ℝ) + d) / 2 - 1 ≤ (G.minDegree : ℝ)) : G.IsVertexConnected (d : ℕ∞) := by
  classical
  have hmin_nat : n + d ≤ 2 * G.minDegree + 2 := by
    exact_mod_cast (by linarith : (n : ℝ) + d ≤ 2 * (G.minDegree : ℝ) + 2)
  refine (isVertexConnected_nat_iff G d).mpr ⟨by omega, fun S hS ↦ ?_⟩
  have hSc_card : (Sᶜ : Finset V).card = n - S.card := by rw [Finset.card_compl, hcard]
  obtain ⟨u₀, hu₀⟩ : (Sᶜ : Finset V).Nonempty := by rw [← Finset.card_pos, hSc_card]; omega
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨u₀, hu₀⟩⟩⟩
  by_cases huv : u = v
  · subst huv; exact .rfl
  · by_cases hadj : G.Adj u.1 v.1
    · exact SimpleGraph.Adj.reachable hadj
    · have huv_val : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      let Nu := G.neighborFinsetIn Sᶜ u.1
      let Nv := G.neighborFinsetIn Sᶜ v.1
      have hdeg_split : ∀ z : V, G.degree z ≤ S.card + (G.neighborFinsetIn Sᶜ z).card := fun z ↦ by
        have hdisj_compl : Disjoint S Sᶜ := Finset.disjoint_left.mpr fun _ hx hxc ↦
          (Finset.mem_compl.mp hxc) hx
        have hunion := G.degreeIn_union hdisj_compl z
        have hleS := G.degreeIn_le_card S z
        rw [Finset.union_compl, G.degreeIn_univ, G.degreeIn_def Sᶜ] at hunion
        omega
      have hNu_sub : Nu ⊆ (Sᶜ.erase u.1).erase v.1 := fun w hw ↦ by
        rcases SimpleGraph.mem_neighborFinsetIn.mp hw with ⟨hwSc, hadjw⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hadj (h ▸ hadjw),
          Finset.mem_erase.mpr ⟨hadjw.ne', hwSc⟩⟩
      have hNv_sub : Nv ⊆ (Sᶜ.erase u.1).erase v.1 := fun w hw ↦ by
        rcases SimpleGraph.mem_neighborFinsetIn.mp hw with ⟨hwSc, hadjw⟩
        exact Finset.mem_erase.mpr ⟨hadjw.ne',
          Finset.mem_erase.mpr ⟨fun h ↦ hadj (h ▸ hadjw.symm), hwSc⟩⟩
      have herase_card : ((Sᶜ.erase u.1).erase v.1).card = n - S.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_val.symm, v.2⟩),
          Finset.card_erase_of_mem u.2, hSc_card]
        omega
      have hnot_disj : ¬ Disjoint Nu Nv := fun hdisj ↦ by
        have hcard_union : Nu.card + Nv.card ≤ n - S.card - 2 := by
          rw [← Finset.card_union_of_disjoint hdisj, ← herase_card]
          exact Finset.card_le_card (Finset.union_subset hNu_sub hNv_sub)
        have h1 := (G.minDegree_le_degree u.1).trans (hdeg_split u.1)
        have h2 := (G.minDegree_le_degree v.1).trans (hdeg_split v.1)
        have h2le : 2 ≤ n - S.card := by
          have := Finset.card_le_card (show ({u.1, v.1} : Finset V) ⊆ Sᶜ by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact u.2
            · exact (Finset.mem_singleton.mp hz') ▸ v.2)
          rwa [Finset.card_pair huv_val, hSc_card] at this
        dsimp only [Nu, Nv] at hcard_union; omega
      obtain ⟨w, hwNu, hwNv⟩ := Finset.not_disjoint_iff.mp hnot_disj
      rcases SimpleGraph.mem_neighborFinsetIn.mp hwNu with ⟨hwSc, huw⟩
      exact (SimpleGraph.Adj.reachable (G := G.induce ((Sᶜ : Finset V) : Set V))
        (u := u) (v := ⟨w, hwSc⟩) huw).trans
        (SimpleGraph.Adj.reachable (G := G.induce ((Sᶜ : Finset V) : Set V))
          (u := ⟨w, hwSc⟩) (v := v) (SimpleGraph.mem_neighborFinsetIn.mp hwNv).2.symm)

/-- The overlapping-cliques graph $\mathrm{OK}_{m, n, d}$ on $m + n - d$ vertices, formed as the
union of an $m$-clique $\{0, \dots, m - 1\}$ and an $n$-clique $\{m - d, \dots, m + n - d - 1\}$. -/
def overlappingCliques (m n d : ℕ) : SimpleGraph (Fin (m + n - d)) where
  Adj i j := i ≠ j ∧ ((i.val < m ∧ j.val < m) ∨ (m - d ≤ i.val ∧ m - d ≤ j.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem overlappingCliques_def (m n d : ℕ) (i j : Fin (m + n - d)) :
    (overlappingCliques m n d).Adj i j =
      (i ≠ j ∧ ((i.val < m ∧ j.val < m) ∨ (m - d ≤ i.val ∧ m - d ≤ j.val))) := rfl

@[simp, grind =]
theorem overlappingCliques_adj (m n d : ℕ) (i j : Fin (m + n - d)) :
    (overlappingCliques m n d).Adj i j ↔
      i ≠ j ∧ ((i.val < m ∧ j.val < m) ∨ (m - d ≤ i.val ∧ m - d ≤ j.val)) := Iff.rfl

instance instDecidableRelOverlappingCliquesAdj (m n d : ℕ) :
    DecidableRel (overlappingCliques m n d).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ ((i.val < m ∧ j.val < m) ∨ (m - d ≤ i.val ∧ m - d ≤ j.val))))

private lemma card_filter_fin_interval {N a b : ℕ} (_hab : a ≤ b) (hbN : b ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  let g : Fin (b - a) → Fin N := fun k ↦ ⟨a + k.val, by omega⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ Fin.ext <| by
    have hval : a + k₁.val = a + k₂.val := congrArg Fin.val h; omega
  let f : Fin (b - a) ↪ Fin N := ⟨g, hg_inj⟩
  have heq : (Finset.univ.filter fun i : Fin N ↦ a ≤ i.val ∧ i.val < b) = Finset.univ.map f := by
    ext i; simp only [f, g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨k, hk⟩ ↦ by rw [← hk]; change a ≤ a + k.val ∧ a + k.val < b; omega⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Whenever $d \le m$ and $d \le n$, the overlapping-cliques graph $\mathrm{OK}_{m, n, d}$ is
$d$-rigid. -/
theorem isRigidGraph_overlappingCliques {m n d : ℕ} (hdm : d ≤ m) (hdn : d ≤ n) :
    (overlappingCliques m n d).IsRigidGraph d := by
  let G := overlappingCliques m n d
  let K₁ : Finset (Fin (m + n - d)) := Finset.univ.filter fun i ↦ 0 ≤ i.val ∧ i.val < m
  let K₂ : Finset (Fin (m + n - d)) := Finset.univ.filter fun i ↦ m - d ≤ i.val ∧ i.val < m + n - d
  have hK₁ : G.IsClique (K₁ : Set (Fin (m + n - d))) := fun _ hi _ hj hij ↦
    ⟨hij, Or.inl ⟨(Finset.mem_filter.mp hi).2.2, (Finset.mem_filter.mp hj).2.2⟩⟩
  have hK₂ : G.IsClique (K₂ : Set (Fin (m + n - d))) := fun _ hi _ hj hij ↦
    ⟨hij, Or.inr ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hj).2.1⟩⟩
  have hinter_eq : K₁ ∩ K₂ = Finset.univ.filter fun i : Fin (m + n - d) ↦
      m - d ≤ i.val ∧ i.val < m := by
    ext i; simp only [K₁, K₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.zero_le _, h2⟩, ⟨h1, i.2⟩⟩⟩
  have hinter : d ≤ (K₁ ∩ K₂).card := by
    rw [hinter_eq, card_filter_fin_interval (by omega) (by omega)]; omega
  have hunion : K₁ ∪ K₂ = Finset.univ := by
    ext i; simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le, i.2, and_true, iff_true]; omega
  have hrig := isRigidGraph_induce_union_cliques_of_inter_ge G hK₁ hK₂ hinter
  rw [hunion, Finset.coe_univ] at hrig
  let φ : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ (Fin (m + n - d)), map_rel_iff' := Iff.rfl }
  exact (φ.isRigidGraph_iff d).mp hrig

/-- For $1 \le m$ and $d \le m$, the balanced overlapping-cliques graph $\mathrm{OK}_{m, m, d}$ has
minimum degree $m - 1$. -/
theorem overlappingCliques_minDegree {m d : ℕ} (hm : 1 ≤ m) (hdm : d ≤ m) :
    (overlappingCliques m m d).minDegree = m - 1 := by
  let G := overlappingCliques m m d
  have _ : Nonempty (Fin (m + m - d)) := ⟨⟨0, by omega⟩⟩
  let K₁ : Finset (Fin (m + m - d)) := Finset.univ.filter fun i ↦ 0 ≤ i.val ∧ i.val < m
  let K₂ : Finset (Fin (m + m - d)) := Finset.univ.filter fun i ↦ m - d ≤ i.val ∧ i.val < m + m - d
  have hK₁_card : K₁.card = m := by
    simpa [K₁] using card_filter_fin_interval (N := m + m - d) (Nat.zero_le m) (by omega)
  have hK₂_card : K₂.card = m := by
    have h := card_filter_fin_interval (N := m + m - d) (a := m - d) (b := m + m - d)
      (by omega) le_rfl
    dsimp [K₂]; omega
  refine le_antisymm ?_ ?_
  · let v₀ : Fin (m + m - d) := ⟨0, by omega⟩
    refine (G.minDegree_le_degree v₀).trans ?_
    by_cases hdm_eq : d = m
    · subst hdm_eq; have hdeg := G.degree_lt_card_verts v₀; rw [Fintype.card_fin] at hdeg; omega
    · rw [← G.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset v₀ ⊆ K₁.erase v₀ := fun j hj ↦ by
        rw [SimpleGraph.mem_neighborFinset, overlappingCliques_adj] at hj
        refine Finset.mem_erase.mpr ⟨hj.1.symm, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩⟩
        rcases hj.2 with ⟨-, hjm⟩ | ⟨hv0, -⟩
        · exact hjm
        · dsimp [v₀] at hv0; omega
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by dsimp [v₀]; omega⟩),
        hK₁_card] at hcard
  · refine G.le_minDegree_of_forall_le_degree (m - 1) fun i ↦ ?_
    rw [← G.card_neighborFinset_eq_degree]
    by_cases him : i.val < m
    · have hsub : K₁.erase i ⊆ G.neighborFinset i := fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hji, hjK₁⟩
        exact (G.mem_neighborFinset i j).mpr
          ⟨hji.symm, Or.inl ⟨him, (Finset.mem_filter.mp hjK₁).2.2⟩⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, him⟩),
        hK₁_card] at hcard
    · have hge : m - d ≤ i.val := by omega
      have hsub : K₂.erase i ⊆ G.neighborFinset i := fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hji, hjK₂⟩
        exact (G.mem_neighborFinset i j).mpr
          ⟨hji.symm, Or.inr ⟨hge, (Finset.mem_filter.mp hjK₂).2.1⟩⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, i.2⟩),
        hK₂_card] at hcard

/-- Sharpness degree formula for $\mathrm{OK}_{m, m, d}$ when $m = (n + d) / 2$ and $n + d$ is
even: the graph has $n$ vertices and minimum degree $(n + d) / 2 - 1$. -/
theorem overlappingCliques_minDegree_even {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    (heven : Even (n + d)) :
    let m := (n + d) / 2
    m + m - d = n ∧ (overlappingCliques m m d).minDegree = (n + d) / 2 - 1 := by
  intro m; obtain ⟨k, hk⟩ := heven
  exact ⟨by dsimp [m]; omega, overlappingCliques_minDegree (by dsimp [m]; omega)
    (by dsimp [m]; omega)⟩

/-- For $d < m$, $\mathrm{OK}_{m, m, d}$ is $d$-connected. -/
theorem isVertexConnected_overlappingCliques {m d : ℕ} (hdm : d < m) :
    (overlappingCliques m m d).IsVertexConnected (d : ℕ∞) := by
  have hm : 1 ≤ m := by omega
  refine isVertexConnected_of_minDegree_ge (overlappingCliques m m d) (Fintype.card_fin _)
    (by omega) ?_
  rw [overlappingCliques_minDegree hm hdm.le, Nat.cast_sub (by omega), Nat.cast_add,
    Nat.cast_sub hm, Nat.cast_one]
  linarith

/-- Sharpness of the minimum-degree condition for $d$-connectivity: for $d < m$,
$\mathrm{OK}_{m, m, d}$ is not $(d + 1)$-connected. -/
theorem not_isVertexConnected_succ_overlappingCliques {m d : ℕ} (hdm : d < m) :
    ¬ (overlappingCliques m m d).IsVertexConnected ((d + 1 : ℕ) : ℕ∞) := by
  intro hconn_top
  obtain ⟨_, hconn⟩ := (isVertexConnected_nat_iff (overlappingCliques m m d) (d + 1)).mp hconn_top
  let G := overlappingCliques m m d
  let S : Finset (Fin (m + m - d)) := Finset.univ.filter fun i ↦ m - d ≤ i.val ∧ i.val < m
  have hScard : S.card = d := by
    have h := card_filter_fin_interval (N := m + m - d) (a := m - d) (b := m) (by omega) (by omega)
    dsimp [S]; omega
  have hind := hconn S (by omega)
  let u : Fin (m + m - d) := ⟨0, by omega⟩
  let v : Fin (m + m - d) := ⟨m, by omega⟩
  let SubT := ↥((Sᶜ : Finset (Fin (m + m - d))) : Set (Fin (m + m - d)))
  obtain ⟨w⟩ := hind.preconnected (⟨u, by simp [S, u]; omega⟩ : SubT) ⟨v, by simp [S, v]⟩
  have hwalk : ∀ {x y : SubT},
      (G.induce ((Sᶜ : Finset (Fin (m + m - d))) : Set (Fin (m + m - d)))).Walk x y →
        x.1.val < m - d → y.1.val < m - d := by
    intro x y p; induction p with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro ha; refine ih ?_
      have hbSc : ¬ (m - d ≤ b.1.val ∧ b.1.val < m) := by simpa [S] using b.2
      rcases (overlappingCliques_adj m m d a.1 b.1).mp hab |>.2 with ⟨_, hbm⟩ | ⟨ham, _⟩
      · by_contra hge; exact hbSc ⟨Nat.le_of_not_lt hge, hbm⟩
      · omega
  have hlt := hwalk w (by dsimp [u]; omega)
  dsimp [v] at hlt; omega

/-- The minimum-degree rigidity conjecture at fixed vertex count $n$ and dimension $d$: every
$n$-vertex simple graph with $\delta(G) \ge \max\{(n + d)/2 - 1,\, 2d - d(d + 1)/n\}$ is
$d$-rigid. -/
def MinDegreeRigidityConjectureAt (n d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n →
    max (((n : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - (d : ℝ) * (d + 1) / n) ≤ (G.minDegree : ℝ) →
    G.IsRigidGraph d

theorem minDegreeRigidityConjectureAt_def (n d : ℕ) :
    MinDegreeRigidityConjectureAt n d =
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        max (((n : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - (d : ℝ) * (d + 1) / n) ≤ (G.minDegree : ℝ) →
        G.IsRigidGraph d) := rfl

@[simp, grind =]
theorem minDegreeRigidityConjectureAt_iff {n d : ℕ} :
    MinDegreeRigidityConjectureAt n d ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        max (((n : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - (d : ℝ) * (d + 1) / n) ≤ (G.minDegree : ℝ) →
        G.IsRigidGraph d := Iff.rfl

private lemma iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    G.minDegree = H.minDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := φ.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := ⟨φ hV.some⟩
    have hdeg : ∀ v : V, G.degree v = H.degree (φ v) := fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_bij (fun u _ ↦ φ u)
        (fun u hu ↦ (H.mem_neighborFinset _ _).mpr
          (φ.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hu)))
        (fun _ _ _ _ h ↦ φ.injective h) fun w hw ↦ ⟨φ.symm w, (G.mem_neighborFinset _ _).mpr
          (φ.map_rel_iff.mp (by rw [φ.apply_symm_apply]; exact (H.mem_neighborFinset _ _).mp hw)),
          φ.apply_symm_apply w⟩
    refine le_antisymm (H.le_minDegree_of_forall_le_degree _ fun w ↦ ?_)
      (G.le_minDegree_of_forall_le_degree _ fun v ↦ hdeg v ▸ H.minDegree_le_degree (φ v))
    have h := G.minDegree_le_degree (φ.symm w)
    rwa [hdeg (φ.symm w), φ.apply_symm_apply] at h

/-- Universe-polymorphic transfer for `MinDegreeRigidityConjectureAt` onto any finite vertex type
$V$. -/
theorem MinDegreeRigidityConjectureAt.apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n d : ℕ} (hconj : MinDegreeRigidityConjectureAt n d)
    (hcard : Fintype.card V = n)
    (hmin : max (((n : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - (d : ℝ) * (d + 1) / n) ≤
      (G.minDegree : ℝ)) :
    G.IsRigidGraph d := by
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hcard)
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
      loopless := ⟨fun i h ↦ G.loopless.irrefl (e.symm i) h⟩ }
  let _ : DecidableRel G'.Adj := fun i j ↦ inferInstanceAs (Decidable (G.Adj (e.symm i) (e.symm j)))
  let φ : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G'] }
  exact (φ.isRigidGraph_iff d).mpr
    (hconj (Fin n) G' (Fintype.card_fin n) ((iso_minDegree_eq φ).symm ▸ hmin))

/-- The Krivelevich--Lew--Michaeli minimum-degree rigidity conjecture: for all integers
$n > d \ge 1$, every $n$-vertex simple graph with
$\delta(G) \ge \max\{(n + d)/2 - 1,\, 2d - d(d + 1)/n\}$ is $d$-rigid. -/
def MinDegreeRigidityConjecture : Prop :=
  ∀ ⦃n d : ℕ⦄, 1 ≤ d → d < n → MinDegreeRigidityConjectureAt n d

theorem minDegreeRigidityConjecture_def :
    MinDegreeRigidityConjecture =
      (∀ ⦃n d : ℕ⦄, 1 ≤ d → d < n → MinDegreeRigidityConjectureAt n d) := rfl

@[simp, grind =]
theorem minDegreeRigidityConjecture_iff :
    MinDegreeRigidityConjecture ↔
      ∀ ⦃n d : ℕ⦄, 1 ≤ d → d < n → MinDegreeRigidityConjectureAt n d := Iff.rfl

end ConnectivityAndOverlappingCliques

/-! ### 3. Colorings, partitions, pair subgraphs $G[A, B]$, and strong $d$-rigid partitions -/

section RigidPartitions

/-- A family $C \colon \mathrm{Fin}\,m \to \mathrm{Finset}\,V$ is a vertex $m$-coloring of $V$
(not necessarily proper, and allowing empty color classes) if its classes are pairwise disjoint
and cover $V$. -/
def IsVertexColoring {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : Fin m → Finset V) : Prop :=
  (∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j)) ∧ Finset.univ.biUnion C = Finset.univ

theorem isVertexColoring_def {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : Fin m → Finset V) :
    IsVertexColoring C =
      ((∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j)) ∧ Finset.univ.biUnion C = Finset.univ) := rfl

@[simp, grind =]
theorem isVertexColoring_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {C : Fin m → Finset V} :
    IsVertexColoring C ↔
      (∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j)) ∧ Finset.univ.biUnion C = Finset.univ := Iff.rfl

/-- Unique-color characterization of `IsVertexColoring`: every vertex $v \in V$ belongs to a
unique color class $C(i)$. -/
theorem isVertexColoring_iff_forall_existsUnique {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {C : Fin m → Finset V} :
    IsVertexColoring C ↔ ∀ v : V, ∃! i : Fin m, v ∈ C i := by
  refine ⟨fun ⟨hdisj, hunion⟩ v ↦ ?_, fun huniq ↦
    ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ((huniq v).unique hvi hvj), ?_⟩⟩
  · obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ v)
    exact ⟨i, hvi, fun j hvj ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj j i hne) hvj hvi⟩
  · ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨(huniq v).choose, (huniq v).choose_spec.1⟩

/-- Vertex $k$-coloring induced by $\omega \colon V \to \mathrm{Fin}\,k$. -/
def coloringOfAssign {V : Type*} [Fintype V] {k : ℕ} (ω : V → Fin k) : Fin k → Finset V :=
  fun i ↦ Finset.univ.filter (fun v ↦ ω v = i)

theorem coloringOfAssign_def {V : Type*} [Fintype V] {k : ℕ} (ω : V → Fin k) :
    coloringOfAssign ω = fun i ↦ Finset.univ.filter (fun v ↦ ω v = i) := rfl

theorem coloringOfAssign_apply {V : Type*} [Fintype V] {k : ℕ} (ω : V → Fin k) (i : Fin k) :
    coloringOfAssign ω i = Finset.univ.filter (fun v ↦ ω v = i) := rfl

@[simp, grind =]
theorem mem_coloringOfAssign_iff {V : Type*} [Fintype V] {k : ℕ} {ω : V → Fin k} {i : Fin k}
    {v : V} : v ∈ coloringOfAssign ω i ↔ ω v = i := by simp [coloringOfAssign]

/-- Every color assignment $\omega \colon V \to \mathrm{Fin}\,k$ induces a vertex coloring. -/
theorem isVertexColoring_coloringOfAssign {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (ω : V → Fin k) : IsVertexColoring (coloringOfAssign ω) :=
  isVertexColoring_iff_forall_existsUnique.mpr fun v ↦
    ⟨ω v, mem_coloringOfAssign_iff.mpr rfl, fun _ hj ↦ (mem_coloringOfAssign_iff.mp hj).symm⟩

/-- A family $C \colon \mathrm{Fin}\,m \to \mathrm{Finset}\,V$ is a vertex $m$-partition of $V$ if
it is a vertex coloring whose classes are all nonempty. -/
def IsVertexPartition {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (C : Fin m → Finset V) :
    Prop := IsVertexColoring C ∧ ∀ i : Fin m, (C i).Nonempty

theorem isVertexPartition_def {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : Fin m → Finset V) :
    IsVertexPartition C = (IsVertexColoring C ∧ ∀ i : Fin m, (C i).Nonempty) := rfl

@[simp, grind =]
theorem isVertexPartition_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {C : Fin m → Finset V} :
    IsVertexPartition C ↔ IsVertexColoring C ∧ ∀ i : Fin m, (C i).Nonempty := Iff.rfl

/-- Sum of part cardinalities for any vertex coloring equals $|V|$. -/
theorem IsVertexColoring.sum_card_eq {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {C : Fin m → Finset V} (hC : IsVertexColoring C) : ∑ i : Fin m, (C i).card = Fintype.card V :=
  by rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hC.1 i j hij), hC.2, Finset.card_univ]

/-- The pair subgraph $G[A, B]$ on vertex set $A \cup B$, keeping all edges of $G$ with one
endpoint in $A$ and the other in $B$. -/
def pairSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    SimpleGraph ↥(A ∪ B : Finset V) where
  Adj x y := G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h.1⟩

theorem pairSubgraph_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (x y : ↥(A ∪ B : Finset V)) :
    (pairSubgraph G A B).Adj x y =
      (G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A))) := rfl

@[simp, grind =]
theorem pairSubgraph_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (x y : ↥(A ∪ B : Finset V)) :
    (pairSubgraph G A B).Adj x y ↔
      G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A)) := Iff.rfl

/-- Canonical graph isomorphism $G[A, A] \simeq_g G[A]$ identifying `pairSubgraph G A A` with the
induced subgraph `G.induce (A : Set V)`. -/
def pairSubgraph_self_iso_induce {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    SimpleGraph.Iso (W := ↥A) (pairSubgraph G A A) (G.induce (A : Set V)) where
  toEquiv := { toFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
               invFun := fun x ↦ ⟨x.1, by simp⟩
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {x y} ↦ by
    change G.Adj x.1 y.1 ↔ _
    simp [show x.1 ∈ A by simpa using x.2, show y.1 ∈ A by simpa using y.2]

@[simp]
theorem pairSubgraph_self_iso_induce_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (x : ↥(A ∪ A : Finset V)) :
    (pairSubgraph_self_iso_induce G A x).1 = x.1 := rfl

@[simp]
theorem pairSubgraph_self_iso_induce_symm_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (x : ↥A) :
    ((pairSubgraph_self_iso_induce G A).symm x).1 = x.1 := rfl

/-- Canonical symmetry isomorphism $G[A, B] \simeq_g G[B, A]$. -/
def pairSubgraph_symm_iso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    pairSubgraph G A B ≃g pairSubgraph G B A where
  toEquiv := { toFun := fun x ↦ ⟨x.1, Finset.union_comm A B ▸ x.2⟩
               invFun := fun x ↦ ⟨x.1, Finset.union_comm B A ▸ x.2⟩
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {_ _} ↦ and_congr_right fun _ ↦ or_comm

@[simp]
theorem pairSubgraph_symm_iso_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (x : ↥(A ∪ B : Finset V)) :
    (pairSubgraph_symm_iso G A B x).1 = x.1 := rfl

@[simp]
theorem pairSubgraph_symm_iso_symm_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (x : ↥(B ∪ A : Finset V)) :
    ((pairSubgraph_symm_iso G A B).symm x).1 = x.1 := rfl

private def pairSubgraphHomOfSubset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    pairSubgraph G A₁ B₁ →g pairSubgraph G A₂ B₂ where
  toFun x := ⟨x.1, Finset.mem_coe.mpr (Finset.union_subset_union hA hB x.2)⟩
  map_rel' h := ⟨h.1, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hA h1, hB h2⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hB h1, hA h2⟩)⟩

/-- A partition $P \colon \mathrm{Fin}\,d \to \mathrm{Finset}\,V$ is a strong $d$-rigid partition
of $G$ if $G[P_i, P_j]$ is connected for all $i, j \in \mathrm{Fin}\,d$. -/
def IsStrongRigidPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {d : ℕ}
    (P : Fin d → Finset V) : Prop :=
  IsVertexPartition P ∧ ∀ i j : Fin d, (pairSubgraph G (P i) (P j)).Connected

theorem isStrongRigidPartition_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {d : ℕ} (P : Fin d → Finset V) :
    IsStrongRigidPartition G P =
      (IsVertexPartition P ∧ ∀ i j : Fin d, (pairSubgraph G (P i) (P j)).Connected) := rfl

@[simp, grind =]
theorem isStrongRigidPartition_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {P : Fin d → Finset V} :
    IsStrongRigidPartition G P ↔
      IsVertexPartition P ∧ ∀ i j : Fin d, (pairSubgraph G (P i) (P j)).Connected := Iff.rfl

/-- Ordered-index characterization of `IsStrongRigidPartition` ($i \le j$). -/
theorem isStrongRigidPartition_iff_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {d : ℕ} (P : Fin d → Finset V) :
    IsStrongRigidPartition G P ↔
      IsVertexPartition P ∧ ∀ i j : Fin d, i ≤ j → (pairSubgraph G (P i) (P j)).Connected := by
  refine and_congr_right fun _ ↦ ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  exact (le_total i j).elim (h i j) fun hji ↦
    (pairSubgraph_symm_iso G (P j) (P i)).connected_iff.mp (h j i hji)

/-- Existence of a strong $d$-rigid partition of $G$. -/
def AdmitsStrongRigidPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ) : Prop :=
  ∃ P : Fin d → Finset V, IsStrongRigidPartition G P

theorem admitsStrongRigidPartition_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ) :
    AdmitsStrongRigidPartition G d = ∃ P : Fin d → Finset V, IsStrongRigidPartition G P := rfl

@[simp, grind =]
theorem admitsStrongRigidPartition_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} :
    AdmitsStrongRigidPartition G d ↔ ∃ P : Fin d → Finset V, IsStrongRigidPartition G P := Iff.rfl

/-- Downward dimension monotonicity of strong rigid partitions: if $1 \le d \le D$ and $G$ admits
a strong $D$-rigid partition, merging the last $D - d + 1$ parts yields a strong $d$-rigid
partition. -/
theorem AdmitsStrongRigidPartition.of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (hD : AdmitsStrongRigidPartition G D) : AdmitsStrongRigidPartition G d := by
  obtain ⟨P, hP_part, hP_conn⟩ := hD
  let tailIdx : Finset (Fin D) := Finset.univ.filter fun k : Fin D ↦ d - 1 ≤ k.val
  let P' : Fin d → Finset V := fun i ↦
    if _ : i.val < d - 1 then P ⟨i.val, by omega⟩ else tailIdx.biUnion P
  have hP'_lt : ∀ {i : Fin d} (hi : i.val < d - 1), P' i = P ⟨i.val, by omega⟩ := fun {i} hi ↦ by
    simp only [P', hi, ↓reduceDIte]
  have hP'_ge : ∀ {i : Fin d}, ¬ i.val < d - 1 → P' i = tailIdx.biUnion P := fun {i} hi ↦ by
    simp only [P', hi, ↓reduceDIte]
  have huniqP := isVertexColoring_iff_forall_existsUnique.mp hP_part.1
  have hcolP' : IsVertexColoring P' := isVertexColoring_iff_forall_existsUnique.mpr fun v ↦ by
    obtain ⟨k, hvk, hk_uniq⟩ := huniqP v
    by_cases hk : k.val < d - 1
    · refine ⟨⟨k.val, by omega⟩, ?_, fun j hvj ↦ ?_⟩
      · change v ∈ P' ⟨k.val, by omega⟩; rw [hP'_lt hk]; exact hvk
      · change v ∈ P' j at hvj
        by_cases hj : j.val < d - 1
        · rw [hP'_lt hj] at hvj
          have hkeq : j.val = k.val := congrArg Fin.val (hk_uniq ⟨j.val, by omega⟩ hvj)
          exact Fin.ext hkeq
        · rw [hP'_ge hj, Finset.mem_biUnion] at hvj
          obtain ⟨k', hk'ge, hvk'⟩ := hvj
          have := congrArg Fin.val (hk_uniq k' hvk')
          have := (Finset.mem_filter.mp hk'ge).2; omega
    · refine ⟨⟨d - 1, by omega⟩, ?_, fun j hvj ↦ ?_⟩
      · change v ∈ P' ⟨d - 1, by omega⟩
        rw [hP'_ge (show ¬ (⟨d - 1, by omega⟩ : Fin d).val < d - 1 from lt_irrefl _),
          Finset.mem_biUnion]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hvk⟩
      · change v ∈ P' j at hvj
        by_cases hj : j.val < d - 1
        · rw [hP'_lt hj] at hvj
          have hkeq : j.val = k.val := congrArg Fin.val (hk_uniq ⟨j.val, by omega⟩ hvj)
          omega
        · exact Fin.ext (show j.val = d - 1 by omega)
  let k₀ : Fin D := ⟨d - 1, by omega⟩
  have hk₀_mem : k₀ ∈ tailIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hneP' : ∀ i : Fin d, (P' i).Nonempty := fun i ↦ by
    by_cases hi : i.val < d - 1
    · rw [hP'_lt hi]; exact hP_part.2 _
    · rw [hP'_ge hi]; exact (hP_part.2 k₀).mono (Finset.subset_biUnion_of_mem P hk₀_mem)
  refine ⟨P', (isStrongRigidPartition_iff_le G P').mpr ⟨⟨hcolP', hneP'⟩, fun i j hij ↦ ?_⟩⟩
  by_cases hj : j.val < d - 1
  · have hi : i.val < d - 1 := lt_of_le_of_lt hij hj
    rw [hP'_lt hi, hP'_lt hj]; exact hP_conn ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  · by_cases hi : i.val < d - 1
    · rw [hP'_lt hi, hP'_ge hj]
      let i₀ : Fin D := ⟨i.val, by omega⟩
      obtain ⟨u₀, hu₀⟩ := hP_part.2 i₀
      refine (pairSubgraph G (P i₀) (tailIdx.biUnion P)).connected_iff_exists_forall_reachable.mpr
        ⟨⟨u₀, Finset.mem_union_left _ hu₀⟩, fun x ↦ ?_⟩
      rcases Finset.mem_union.mp x.2 with hx_left | hx_right
      · exact ((hP_conn i₀ k₀).preconnected ⟨u₀, Finset.mem_union_left _ hu₀⟩
          ⟨x.1, Finset.mem_union_left _ hx_left⟩).map
          (pairSubgraphHomOfSubset G Finset.Subset.rfl (Finset.subset_biUnion_of_mem P hk₀_mem))
      · obtain ⟨k, hk_tail, hxk⟩ := Finset.mem_biUnion.mp hx_right
        exact ((hP_conn i₀ k).preconnected ⟨u₀, Finset.mem_union_left _ hu₀⟩
          ⟨x.1, Finset.mem_union_right _ hxk⟩).map
          (pairSubgraphHomOfSubset G Finset.Subset.rfl (Finset.subset_biUnion_of_mem P hk_tail))
    · rw [hP'_ge hi, hP'_ge hj]
      obtain ⟨u₀, hu₀⟩ := hP_part.2 k₀
      have hu₀B := Finset.subset_biUnion_of_mem P hk₀_mem hu₀
      refine (pairSubgraph G (tailIdx.biUnion P)
        (tailIdx.biUnion P)).connected_iff_exists_forall_reachable.mpr
          ⟨⟨u₀, Finset.mem_union_left _ hu₀B⟩, fun x ↦ ?_⟩
      obtain ⟨k, hk_tail, hxk⟩ := Finset.mem_biUnion.mp (by simpa using x.2)
      exact ((hP_conn k₀ k).preconnected ⟨u₀, Finset.mem_union_left _ hu₀⟩
        ⟨x.1, Finset.mem_union_right _ hxk⟩).map (pairSubgraphHomOfSubset G
          (Finset.subset_biUnion_of_mem P hk₀_mem) (Finset.subset_biUnion_of_mem P hk_tail))

private lemma euclideanSpace_single_self {d : ℕ} (i : Fin d) (r : ℝ) :
    EuclideanSpace.single i r i = r := by simp [EuclideanSpace.single]

private lemma euclideanSpace_single_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) (r : ℝ) :
    EuclideanSpace.single i r j = 0 := by simp [EuclideanSpace.single, hij.symm]

private lemma inner_single_left_apply {d : ℕ} (i : Fin d) (a : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪a • EuclideanSpace.single i (1 : ℝ), w⟫_ℝ = a * w i := by
  rw [real_inner_smul_left, PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [RCLike.inner_apply, conj_trivial, euclideanSpace_single_self, mul_one]
  · intro k _ hki
    rw [RCLike.inner_apply, conj_trivial, euclideanSpace_single_of_ne hki.symm, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

private lemma walk_const_of_adj_eq {W α : Type*} {H : SimpleGraph W} {f : W → α}
    (hadj : ∀ {x y : W}, H.Adj x y → f x = f y) {x y : W} (p : H.Walk x y) : f x = f y := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

/-- Axis-placement theorem (Lew--Nevo--Peled--Raz): every graph on at least $d + 1$ vertices that
admits a strong $d$-rigid partition is $d$-rigid. -/
theorem isRigidGraph_of_admitsStrongRigidPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} (hcard : d + 1 ≤ Fintype.card V)
    (hpart : AdmitsStrongRigidPartition G d) : G.IsRigidGraph d := by
  obtain ⟨P, hP_part, hP_conn⟩ := hpart
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : (Finset.univ : Finset V) = ∅ := by simpa using hP_part.1.2.symm
    have hcard0 : Fintype.card V = 0 := by rw [← Finset.card_univ, hempty, Finset.card_empty]
    omega
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let t : V → ℝ := fun v ↦ (e v : ℝ) + 1
    have ht_pos : ∀ v : V, 0 < t v := fun v ↦ by dsimp [t]; positivity
    have ht_inj : Function.Injective t := fun u v huv ↦ e.injective <| Fin.ext <|
      Nat.cast_injective (R := ℝ) (by dsimp [t] at huv; linarith)
    have huniq := isVertexColoring_iff_forall_existsUnique.mp hP_part.1
    let c : V → Fin d := fun v ↦ (huniq v).choose
    have hc_mem : ∀ v : V, v ∈ P (c v) := fun v ↦ (huniq v).choose_spec.1
    have hc_eq : ∀ (v : V) (i : Fin d), v ∈ P i ↔ c v = i := fun v i ↦
      ⟨fun hv ↦ ((huniq v).choose_spec.2 i hv).symm, fun h ↦ h ▸ hc_mem v⟩
    let p : V → EuclideanSpace ℝ (Fin d) := fun v ↦ t v • EuclideanSpace.single (c v) (1 : ℝ)
    refine ⟨p, EuclideanGeometry.isInfinitesimallyRigid_iff.mpr <| le_antisymm (fun ξ hξ ↦ ?_)
      (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)⟩
    have hflex : ∀ {u v : V}, G.Adj u v →
        t u * (ξ u (c u) - ξ v (c u)) - t v * (ξ u (c v) - ξ v (c v)) = 0 := fun huv ↦ by
      have h0 := (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := G) (p := p)).mp
        hξ _ _ huv
      dsimp [p] at h0
      rwa [inner_sub_left, inner_single_left_apply, inner_single_left_apply, PiLp.sub_apply,
        PiLp.sub_apply] at h0
    let rep : Fin d → V := fun i ↦ (hP_part.2 i).choose
    have hrep_mem : ∀ i : Fin d, rep i ∈ P i := fun i ↦ (hP_part.2 i).choose_spec
    let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ξ (rep i) i
    have hsame : ∀ (i : Fin d) {u : V}, u ∈ P i → ξ u i = b i := fun i {u} hu ↦ by
      obtain ⟨w⟩ := (hP_conn i i).preconnected
        ⟨u, Finset.mem_union_left _ hu⟩ ⟨rep i, Finset.mem_union_left _ (hrep_mem i)⟩
      exact walk_const_of_adj_eq (f := fun x : ↥(P i ∪ P i : Finset V) ↦ ξ x.1 i)
        (fun {x y} hxy ↦ by
          have heq := hflex hxy.1
          rw [(hc_eq x.1 i).mp (by simpa using x.2), (hc_eq y.1 i).mp (by simpa using y.2),
            ← sub_mul] at heq
          exact sub_eq_zero.mp <| (mul_eq_zero.mp heq).resolve_left <|
            sub_ne_zero.mpr fun ht ↦ hxy.1.ne (ht_inj ht)) w
    let η : V → EuclideanSpace ℝ (Fin d) := fun u ↦ ξ u - b
    have hη_diag : ∀ u : V, η u (c u) = 0 := fun u ↦ by
      change ξ u (c u) - b (c u) = 0; rw [hsame (c u) (hc_mem u), sub_self]
    have hη_edge : ∀ {u v : V}, G.Adj u v → η u (c v) / t u = -(η v (c u) / t v) := by
      intro u v huv; have heq := hflex huv
      have h1 : ξ u (c u) - ξ v (c u) = η u (c u) - η v (c u) := by
        change ξ u (c u) - ξ v (c u) = (ξ u (c u) - b (c u)) - (ξ v (c u) - b (c u)); ring
      have h2 : ξ u (c v) - ξ v (c v) = η u (c v) - η v (c v) := by
        change ξ u (c v) - ξ v (c v) = (ξ u (c v) - b (c v)) - (ξ v (c v) - b (c v)); ring
      rw [h1, h2, hη_diag u, hη_diag v, zero_sub, sub_zero] at heq
      have htu : t u ≠ 0 := (ht_pos u).ne'; have htv : t v ≠ 0 := (ht_pos v).ne'
      rw [div_eq_iff htu]; field_simp [htv]; linarith
    have hpair_const : ∀ {i j : Fin d}, i ≠ j →
        let φ : ↥(P i ∪ P j : Finset V) → ℝ := fun x ↦
          if x.1 ∈ P i then η x.1 j / t x.1 else -(η x.1 i / t x.1)
        ∀ x y : ↥(P i ∪ P j : Finset V), φ x = φ y := by
      intro i j hij φ x y; have hdisj := hP_part.1.1 i j hij
      obtain ⟨w⟩ := (hP_conn i j).preconnected x y
      refine walk_const_of_adj_eq (f := φ) (fun {x' y'} hxy ↦ ?_) w
      let u := x'.1; let v := y'.1
      rcases hxy.2 with ⟨hxPi, hyPj⟩ | ⟨hxPj, hyPi⟩
      · have hy_not : y'.1 ∉ P i := Finset.disjoint_right.mp hdisj hyPj
        have h1 : φ x' = η u j / t u := by simp only [φ, hxPi, ↓reduceIte, u]
        have h2 : φ y' = -(η v i / t v) := by simp only [φ, hy_not, ↓reduceIte, v]
        have hedge := hη_edge (u := u) (v := v) hxy.1
        rw [(hc_eq v j).mp hyPj, (hc_eq u i).mp hxPi] at hedge
        rw [h1, h2]; exact hedge
      · have hx_not : x'.1 ∉ P i := Finset.disjoint_right.mp hdisj hxPj
        have h1 : φ x' = -(η u i / t u) := by simp only [φ, hx_not, ↓reduceIte, u]
        have h2 : φ y' = η v j / t v := by simp only [φ, hyPi, ↓reduceIte, v]
        have hedge := hη_edge (u := v) (v := u) hxy.1.symm
        rw [(hc_eq u j).mp hxPj, (hc_eq v i).mp hyPi] at hedge
        rw [h1, h2]; linarith
    let mEntry : Fin d → Fin d → ℝ := fun j i ↦ if j = i then 0 else η (rep i) j / t (rep i)
    have hm_skew : ∀ i j : Fin d, mEntry j i + mEntry i j = 0 := fun i j ↦ by
      by_cases hij : j = i
      · subst hij; simp [mEntry]
      · have hij' : i ≠ j := Ne.symm hij
        have hc := hpair_const hij' ⟨rep i, Finset.mem_union_left _ (hrep_mem i)⟩
          ⟨rep j, Finset.mem_union_right _ (hrep_mem j)⟩
        have hnot : rep j ∉ P i := Finset.disjoint_right.mp (hP_part.1.1 i j hij') (hrep_mem j)
        dsimp at hc; simp only [hrep_mem i, hnot, ↓reduceIte] at hc
        simp only [mEntry, hij, hij', ↓reduceIte]; linarith
    let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, mEntry j i * x i
        map_add' := fun x y ↦ by
          ext j; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum, mul_left_comm] }
    have hAskew : EuclideanGeometry.IsSkewSymmetricLinearMap A := fun x y ↦ by
      simp only [A, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, LinearMap.coe_mk,
        AddHom.coe_mk]
      have h1 : ∑ j : Fin d, y j * ∑ i : Fin d, mEntry j i * x i =
          ∑ i : Fin d, ∑ j : Fin d, mEntry j i * x i * y j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ i : Fin d, (∑ j : Fin d, mEntry i j * y j) * x i =
          ∑ i : Fin d, ∑ j : Fin d, mEntry i j * x i * y j :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      calc mEntry j i * x i * y j + mEntry i j * x i * y j
          = (mEntry j i + mEntry i j) * x i * y j := by ring
        _ = 0 := by rw [hm_skew i j, zero_mul, zero_mul]
    refine EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr ⟨fun x ↦ A x + b,
      EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const hAskew b,
      funext fun u ↦ ?_⟩
    ext j
    simp only [Function.comp_apply, PiLp.add_apply, A, LinearMap.coe_mk, AddHom.coe_mk, p]
    rw [Finset.sum_eq_single (c u)]
    · rw [PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_self, mul_one]
      by_cases hju : j = c u
      · subst hju; have hdiag : ξ u (c u) - b (c u) = 0 := hη_diag u
        simp only [mEntry, ↓reduceIte, zero_mul, zero_add]; linarith
      · have hc := hpair_const (Ne.symm hju) ⟨u, Finset.mem_union_left _ (hc_mem u)⟩
          ⟨rep (c u), Finset.mem_union_left _ (hrep_mem (c u))⟩
        dsimp at hc; simp only [hc_mem u, hrep_mem (c u), ↓reduceIte] at hc
        have hval : mEntry j (c u) * t u = η u j := by
          simp only [mEntry, hju, ↓reduceIte, ← hc]; exact div_mul_cancel₀ _ (ht_pos u).ne'
        rw [hval]; change (ξ u j - b j) + b j = ξ u j; ring
    · intro i _ hiu
      rw [PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_of_ne (Ne.symm hiu), mul_zero,
        mul_zero]
    · exact fun hm ↦ (hm (Finset.mem_univ (c u))).elim

end RigidPartitions

/-! ### 4. Pseudocomplete colorings, $\psi_s(G)$, and $K_{d, n}$ sharpness -/

section PseudoachromaticNumber

/-- A vertex partition $C \colon \mathrm{Fin}\,k \to \mathrm{Finset}\,V$ is a pseudocomplete
coloring of $G$ if every pair of distinct color classes is joined by at least one edge of $G$. -/
def IsPseudocompleteColoring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (C : Fin k → Finset V) : Prop :=
  IsVertexPartition C ∧ ∀ i j : Fin k, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v

theorem isPseudocompleteColoring_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (C : Fin k → Finset V) :
    IsPseudocompleteColoring G C =
      (IsVertexPartition C ∧ ∀ i j : Fin k, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) := rfl

@[simp, grind =]
theorem isPseudocompleteColoring_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {C : Fin k → Finset V} :
    IsPseudocompleteColoring G C ↔
      IsVertexPartition C ∧ ∀ i j : Fin k, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := Iff.rfl

/-- For $k \ge 2$, any vertex $k$-coloring with an edge between every two distinct color classes
automatically has nonempty color classes, so it is a pseudocomplete coloring. -/
theorem isPseudocompleteColoring_iff_coloring_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (C : Fin k → Finset V) :
    IsPseudocompleteColoring G C ↔
      IsVertexColoring C ∧ ∀ i j : Fin k, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := by
  refine ⟨fun ⟨hpart, hadj⟩ ↦ ⟨hpart.1, hadj⟩, fun ⟨hcol, hadj⟩ ↦ ⟨⟨hcol, fun i ↦ ?_⟩, hadj⟩⟩
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨u, hu, -⟩ := hadj i j (by by_cases hi0 : i.val = 0 <;> simp [j, Fin.ext_iff, hi0])
  exact ⟨u, hu⟩

/-- On a nonempty vertex set, pseudocomplete colorings coincide with vertex colorings having at
least one edge between every pair of distinct color classes. -/
theorem isPseudocompleteColoring_iff_coloring {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (C : Fin k → Finset V) :
    IsPseudocompleteColoring G C ↔
      IsVertexColoring C ∧ ∀ i j : Fin k, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := by
  rcases k with _ | _ | k'
  · refine ⟨fun ⟨hpart, hadj⟩ ↦ ⟨hpart.1, hadj⟩, fun ⟨hcol, _⟩ ↦ ?_⟩
    exact (Finset.univ_nonempty.ne_empty (by simpa using hcol.2.symm)).elim
  · refine ⟨fun ⟨hpart, hadj⟩ ↦ ⟨hpart.1, hadj⟩, fun ⟨hcol, hadj⟩ ↦ ⟨⟨hcol, fun i ↦ ?_⟩, hadj⟩⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact (show C 0 = Finset.univ by simpa using hcol.2) ▸ Finset.univ_nonempty
  · exact isPseudocompleteColoring_iff_coloring_of_two_le G (by omega) C

/-- Every pseudocomplete coloring of $G$ uses at most $|V|$ colors. -/
theorem IsPseudocompleteColoring.le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {C : Fin k → Finset V} (hC : IsPseudocompleteColoring G C) :
    k ≤ Fintype.card V := by
  rw [← hC.1.1.sum_card_eq]
  exact (by simp : k = ∑ _ : Fin k, 1).trans_le (Finset.sum_le_sum fun i _ ↦ (hC.1.2 i).card_pos)

/-- The set of color counts admitting a pseudocomplete coloring of $G$ is bounded above by $|V|$. -/
theorem bddAbove_setOf_isPseudocompleteColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ C : Fin k → Finset V, IsPseudocompleteColoring G C} :=
  ⟨Fintype.card V, fun _ ⟨_, hC⟩ ↦ hC.le_card⟩

/-- The set of color counts admitting a pseudocomplete coloring of $G$ is always nonempty. -/
theorem nonempty_setOf_isPseudocompleteColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    {k : ℕ | ∃ C : Fin k → Finset V, IsPseudocompleteColoring G C}.Nonempty := by
  cases isEmpty_or_nonempty V
  · exact ⟨0, Fin.elim0, ⟨⟨fun i ↦ i.elim0, Finset.ext fun v ↦ (IsEmpty.false v).elim⟩,
      fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  · exact ⟨1, fun _ ↦ Finset.univ, ⟨⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp⟩,
      fun _ ↦ Finset.univ_nonempty⟩, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- The pseudoachromatic number $\psi_s(G)$: the maximum number of colors in a pseudocomplete
coloring of $G$. -/
noncomputable def pseudoachromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ C : Fin k → Finset V, IsPseudocompleteColoring G C}

theorem pseudoachromaticNumber_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    pseudoachromaticNumber G =
      sSup {k : ℕ | ∃ C : Fin k → Finset V, IsPseudocompleteColoring G C} := rfl

/-- Any $k$-color pseudocomplete coloring witnesses $k \le \psi_s(G)$. -/
theorem le_pseudoachromaticNumber_of_isPseudocompleteColoring {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {C : Fin k → Finset V}
    (hC : IsPseudocompleteColoring G C) : k ≤ pseudoachromaticNumber G :=
  le_csSup (bddAbove_setOf_isPseudocompleteColoring G) ⟨C, hC⟩

@[simp]
theorem pseudoachromaticNumber_le_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {m : ℕ} :
    pseudoachromaticNumber G ≤ m ↔
      ∀ k : ℕ, (∃ C : Fin k → Finset V, IsPseudocompleteColoring G C) → k ≤ m :=
  csSup_le_iff (bddAbove_setOf_isPseudocompleteColoring G)
    (nonempty_setOf_isPseudocompleteColoring G)

/-- The pseudoachromatic number never exceeds $|V|$. -/
theorem pseudoachromaticNumber_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : pseudoachromaticNumber G ≤ Fintype.card V :=
  (pseudoachromaticNumber_le_iff G).mpr fun _ ⟨_, hC⟩ ↦ hC.le_card

/-- For $1 \le d \le n$, the complete bipartite graph $K_{d, n}$ has minimum degree $d$. -/
theorem minDegree_completeBipartiteGraph (d n : ℕ) [DecidableRel
    (completeBipartiteGraph (Fin d) (Fin n)).Adj] (hd : 1 ≤ d) (hdn : d ≤ n) :
    (completeBipartiteGraph (Fin d) (Fin n)).minDegree = d := by
  let G := completeBipartiteGraph (Fin d) (Fin n)
  have _ : Nonempty (Fin d ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hdeg_inl : ∀ a : Fin d, G.degree (Sum.inl a) = n := fun a ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by ext (_ | _) <;> simp [G],
      Finset.card_map, Finset.card_fin]
  have hdeg_inr : ∀ b : Fin n, G.degree (Sum.inr b) = d := fun b ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by ext (_ | _) <;> simp [G],
      Finset.card_map, Finset.card_fin]
  refine le_antisymm ?_ ?_
  · have h := G.minDegree_le_degree (Sum.inr ⟨0, by omega⟩)
    rwa [hdeg_inr] at h
  · refine G.le_minDegree_of_forall_le_degree d fun x ↦ ?_
    rcases x with a | b
    · rw [hdeg_inl]; exact hdn
    · rw [hdeg_inr]

/-- Sharpness of the pseudoachromatic bound on complete bipartite graphs: for $1 \le d \le n$,
$\psi_s(K_{d, n}) = d + 1$. -/
theorem pseudoachromaticNumber_completeBipartiteGraph {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    pseudoachromaticNumber (completeBipartiteGraph (Fin d) (Fin n)) = d + 1 := by
  let G := completeBipartiteGraph (Fin d) (Fin n)
  refine le_antisymm ((pseudoachromaticNumber_le_iff G).mpr ?_) ?_
  · rintro k ⟨C, hpart, hadj⟩
    let good : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ a : Fin d, Sum.inl a ∈ C i
    let bad : Finset (Fin k) := Finset.univ.filter fun i ↦ ∀ a : Fin d, Sum.inl a ∉ C i
    have hbad_le : bad.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij; obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
      rcases u with a | _ <;> rcases v with a' | _
      · simp [G] at huv
      · exact (Finset.mem_filter.mp hi).2 a hu
      · exact (Finset.mem_filter.mp hj).2 a' hv
      · simp [G] at huv
    have hgood_le : good.card ≤ d := by
      let f : ↥good → Fin d := fun i ↦ (Finset.mem_filter.mp i.2).2.choose
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        have hi : Sum.inl (f j) ∈ C i.1 := hij ▸ (Finset.mem_filter.mp i.2).2.choose_spec
        have hj : Sum.inl (f j) ∈ C j.1 := (Finset.mem_filter.mp j.2).2.choose_spec
        by_contra hne
        exact Finset.disjoint_left.mp (hpart.1.1 i.1 j.1 (Subtype.coe_ne_coe.mpr hne)) hi hj
      simpa using Fintype.card_le_of_injective f hf_inj
    have htot : good.card + bad.card = k := by
      rw [show bad = goodᶜ by ext; simp [good, bad], Finset.card_add_card_compl, Fintype.card_fin]
    omega
  · let tailR : Finset (Fin d ⊕ Fin n) :=
      (Finset.univ.filter fun b : Fin n ↦ d - 1 ≤ b.val).map ⟨Sum.inr, Sum.inr_injective⟩
    let C : Fin (d + 1) → Finset (Fin d ⊕ Fin n) := fun i ↦
      if _ : i.val < d - 1 then {Sum.inl ⟨i.val, by omega⟩, Sum.inr ⟨i.val, by omega⟩}
      else if i.val = d - 1 then {Sum.inl ⟨d - 1, by omega⟩} else tailR
    have hC_lt : ∀ {i : Fin (d + 1)} (hi : i.val < d - 1),
        C i = {Sum.inl ⟨i.val, by omega⟩, Sum.inr ⟨i.val, by omega⟩} := fun {i} hi ↦ by
      simp only [C, hi, ↓reduceDIte]
    have hC_eq : ∀ {i : Fin (d + 1)}, ¬ i.val < d - 1 → i.val = d - 1 →
        C i = {Sum.inl ⟨d - 1, by omega⟩} := fun {i} _ hi2 ↦ by
      simp only [C, hi2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    have hC_gt : ∀ {i : Fin (d + 1)}, ¬ i.val < d - 1 → i.val ≠ d - 1 →
        C i = tailR := fun {i} hi1 hi2 ↦ by
      simp only [C, hi1, hi2, ↓reduceDIte, ↓reduceIte]
    have hmem_inl : ∀ (a : Fin d) (j : Fin (d + 1)), Sum.inl a ∈ C j ↔ j.val = a.val := by
      intro a j; by_cases hj1 : j.val < d - 1
      · rw [hC_lt hj1]; simp [Fin.ext_iff, eq_comm]
      · by_cases hj2 : j.val = d - 1
        · rw [hC_eq hj1 hj2]; simp only [Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]; omega
        · rw [hC_gt hj1 hj2]; simp only [tailR, Finset.mem_map, reduceCtorEq, and_false,
            exists_false, false_iff]; omega
    have hmem_inr : ∀ (b : Fin n) (j : Fin (d + 1)),
        Sum.inr b ∈ C j ↔ (b.val < d - 1 ∧ j.val = b.val) ∨ (d - 1 ≤ b.val ∧ j.val = d) := by
      intro b j; by_cases hj1 : j.val < d - 1
      · rw [hC_lt hj1]; simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          Sum.inr.injEq, Fin.ext_iff, false_or]; omega
      · by_cases hj2 : j.val = d - 1
        · rw [hC_eq hj1 hj2]; simp only [Finset.mem_singleton, reduceCtorEq, false_iff]; omega
        · rw [hC_gt hj1 hj2]; simp only [tailR, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Sum.inr.injEq,
            exists_eq_right]; omega
    have hcol : IsVertexColoring C := isVertexColoring_iff_forall_existsUnique.mpr fun
      | Sum.inl a => ⟨⟨a.val, by omega⟩, (hmem_inl a _).mpr rfl,
          fun j hj ↦ Fin.ext ((hmem_inl a j).mp hj)⟩
      | Sum.inr b => by
          by_cases hb : b.val < d - 1
          · exact ⟨⟨b.val, by omega⟩, (hmem_inr b _).mpr (Or.inl ⟨hb, rfl⟩),
              fun j hj ↦ Fin.ext <| by rcases (hmem_inr b j).mp hj with ⟨-, h⟩ | ⟨hge, -⟩ <;> omega⟩
          · exact ⟨⟨d, by omega⟩, (hmem_inr b _).mpr (Or.inr ⟨by omega, rfl⟩),
              fun j hj ↦ Fin.ext <| by rcases (hmem_inr b j).mp hj with ⟨hlt, -⟩ | ⟨-, h⟩ <;> omega⟩
    have hpair_lt : ∀ {i j : Fin (d + 1)}, i.val < j.val → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v := by
      intro i j hij
      by_cases hj1 : j.val < d - 1
      · exact ⟨Sum.inl ⟨i.val, by omega⟩, (hmem_inl _ i).mpr rfl, Sum.inr ⟨j.val, by omega⟩,
          (hmem_inr _ j).mpr (Or.inl ⟨hj1, rfl⟩), by simp [G]⟩
      · by_cases hj2 : j.val = d - 1
        · have hi1 : i.val < d - 1 := by omega
          exact ⟨Sum.inr ⟨i.val, by omega⟩, (hmem_inr _ i).mpr (Or.inl ⟨hi1, rfl⟩),
            Sum.inl ⟨d - 1, by omega⟩, (hmem_inl _ j).mpr hj2, by simp [G]⟩
        · exact ⟨Sum.inl ⟨i.val, by omega⟩, (hmem_inl _ i).mpr rfl, Sum.inr ⟨d - 1, by omega⟩,
            (hmem_inr _ j).mpr (Or.inr ⟨le_rfl, by omega⟩), by simp [G]⟩
    refine le_pseudoachromaticNumber_of_isPseudocompleteColoring <|
      (isPseudocompleteColoring_iff_coloring_of_two_le G (by omega) C).mpr ⟨hcol, fun i j hij ↦ ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpair_lt hlt
    · obtain ⟨u, hu, v, hv, huv⟩ := hpair_lt hgt; exact ⟨v, hv, u, hu, huv.symm⟩

end PseudoachromaticNumber

/-! ### 5. Concentration inequalities -/

section Concentration

/-- Lower-tail multiplicative Chernoff bound for binomial random variables: for $n \ge 1$,
$p \in [0, 1]$, $X \sim \mathrm{Bin}(n, p)$, and $\nu > 0$,
$\mathbb{P}(X \le np - \nu) \le \exp(-\nu^2 / (2np))$. -/
theorem chernoff_binomial_lower_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {X : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} {ν : ℝ}
    (hν : 0 < ν) (hX : ProbabilityTheory.HasLaw X Bin(n, p) P) :
    P.real {ω | (X ω : ℝ) ≤ (n : ℝ) * (p : ℝ) - ν} ≤
      Real.exp (-ν ^ 2 / (2 * ((n : ℝ) * (p : ℝ)))) := by
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
  · have hempty : {ω | (X ω : ℝ) ≤ (n : ℝ) * (p : ℝ) - ν} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, ← hp0,
        mul_zero, zero_sub]
      linarith [Nat.cast_nonneg (α := ℝ) (X ω)]
    rw [hempty, MeasureTheory.measureReal_empty]; exact (Real.exp_pos _).le
  · let μ : ℝ := (n : ℝ) * (p : ℝ)
    have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hn) hp_pos
    let δ : ℝ := ν / μ
    have hbound := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX
      (div_nonneg hν.le hμ.le : 0 ≤ δ)
    have hrhs1 : (1 - δ) * ((p : ℝ) * n) = (n : ℝ) * (p : ℝ) - ν := by
      dsimp [δ, μ]
      calc (1 - ν / ((n : ℝ) * (p : ℝ))) * ((p : ℝ) * n)
          = (n : ℝ) * (p : ℝ) - (ν / ((n : ℝ) * (p : ℝ))) * ((n : ℝ) * (p : ℝ)) := by ring
        _ = (n : ℝ) * (p : ℝ) - ν := by rw [div_mul_cancel₀ ν hμ.ne']
    have hrhs2 : -((p : ℝ) * n) * δ ^ 2 / 2 = -ν ^ 2 / (2 * ((n : ℝ) * (p : ℝ))) := by
      dsimp [δ, μ]; field_simp [hμ.ne']
    rwa [hrhs1, hrhs2] at hbound

/-- Direct `Bin(n, p).real` specialization of `chernoff_binomial_lower_tail`. -/
theorem chernoff_binomial_real_lower_tail {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {ν : ℝ}
    (hν : 0 < ν) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (n : ℝ) * (p : ℝ) - ν} ≤
      Real.exp (-ν ^ 2 / (2 * ((n : ℝ) * (p : ℝ)))) :=
  chernoff_binomial_lower_tail hn hν ProbabilityTheory.HasLaw.id

private lemma isSwapLipschitz_of_card_symmDiff_eq_two {V : Type*} [DecidableEq V] (W : Finset V)
    (t : ℕ) (d : ℝ) (f : Finset V → ℝ)
    (hf : ∀ A ∈ W.powersetCard t, ∀ B ∈ W.powersetCard t, (symmDiff A B).card = 2 →
      |f A - f B| ≤ d) :
    ProbabilityTheory.IsSwapLipschitz W t d f := by
  rw [ProbabilityTheory.isSwapLipschitz_iff]
  intro Q hQ u hu v hv
  rcases Finset.mem_powersetCard.mp hQ with ⟨hQW, hQcard⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvQ⟩
  have hvu : v ≠ u := fun h ↦ hvQ (h ▸ hu)
  have hv_erase : v ∉ Q.erase u := fun h ↦ hvQ (Finset.erase_subset u Q h)
  have hQ' : insert v (Q.erase u) ∈ W.powersetCard t :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hvW,
      (Finset.erase_subset u Q).trans hQW⟩, by
        rw [Finset.card_insert_of_notMem hv_erase, Finset.card_erase_of_mem hu, hQcard]
        have := Finset.card_pos.mpr ⟨u, hu⟩; omega⟩
  have hsymm : symmDiff (insert v (Q.erase u)) Q = {v, u} := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; simp [hvQ]
    · by_cases hxu : x = u <;> simp [hxv, hxu, hvu.symm, hu]
  exact hf (insert v (Q.erase u)) hQ' Q hQ (hsymm ▸ Finset.card_pair hvu)

/-- Azuma's concentration inequality without replacement on uniform $t$-subsets of a finite set
$W$: if $|f(A) - f(B)| \le d$ whenever $|A \triangle B| = 2$, then for a uniformly chosen
$U \in \binom{W}{t}$, $\mathbb{P}(|f(U) - \mathbb{E}[f(U)]| \ge \nu) \le 2\exp(-\nu^2 / (2td^2))$.
-/
theorem azuma_without_replacement {V : Type*} [DecidableEq V] (W : Finset V) {t : ℕ} {d ν : ℝ}
    {f : Finset V → ℝ} (hd : 0 < d) (ht : 0 < t) (htW : t ≤ W.card) (hν : 0 ≤ ν)
    (hf : ∀ A ∈ W.powersetCard t, ∀ B ∈ W.powersetCard t, (symmDiff A B).card = 2 →
      |f A - f B| ≤ d) :
    (#((W.powersetCard t).filter (fun U ↦
        ν ≤ |f U - (∑ P ∈ W.powersetCard t, f P) / (#(W.powersetCard t) : ℝ)|)) : ℝ) /
      (#(W.powersetCard t) : ℝ) ≤ 2 * Real.exp (-ν ^ 2 / (2 * (t : ℝ) * d ^ 2)) := by
  refine (ProbabilityTheory.powersetCard_azuma_hoeffding ht htW hd
    (isSwapLipschitz_of_card_symmDiff_eq_two W t d f hf) hν).trans ?_
  have hden : 0 < (t : ℝ) * d ^ 2 := mul_pos (Nat.cast_pos.mpr ht) (sq_pos_of_pos hd)
  have hexp : -2 * ν ^ 2 / ((t : ℝ) * d ^ 2) ≤ -ν ^ 2 / (2 * (t : ℝ) * d ^ 2) := by
    have hdiff : 2 * ν ^ 2 / ((t : ℝ) * d ^ 2) - ν ^ 2 / (2 * ((t : ℝ) * d ^ 2)) =
        3 * ν ^ 2 / (2 * ((t : ℝ) * d ^ 2)) := by field_simp [hden.ne']; ring
    have hle : ν ^ 2 / (2 * ((t : ℝ) * d ^ 2)) ≤ 2 * ν ^ 2 / ((t : ℝ) * d ^ 2) := by
      linarith [show 0 ≤ 3 * ν ^ 2 / (2 * ((t : ℝ) * d ^ 2)) by positivity]
    have h1 : -2 * ν ^ 2 / ((t : ℝ) * d ^ 2) = -(2 * ν ^ 2 / ((t : ℝ) * d ^ 2)) := by ring
    have h2 : -ν ^ 2 / (2 * (t : ℝ) * d ^ 2) = -(ν ^ 2 / (2 * ((t : ℝ) * d ^ 2))) := by ring
    linarith
  gcongr

/-- One-sided lower-tail corollary of `azuma_without_replacement` on `W.powersetCard t`. -/
theorem azuma_without_replacement_lower_tail {V : Type*} [DecidableEq V] (W : Finset V) {t : ℕ}
    {d ν : ℝ} {f : Finset V → ℝ} (hd : 0 < d) (ht : 0 < t) (htW : t ≤ W.card) (hν : 0 ≤ ν)
    (hf : ∀ A ∈ W.powersetCard t, ∀ B ∈ W.powersetCard t, (symmDiff A B).card = 2 →
      |f A - f B| ≤ d) :
    (#((W.powersetCard t).filter (fun U ↦
        f U ≤ (∑ P ∈ W.powersetCard t, f P) / (#(W.powersetCard t) : ℝ) - ν)) : ℝ) /
      (#(W.powersetCard t) : ℝ) ≤ 2 * Real.exp (-ν ^ 2 / (2 * (t : ℝ) * d ^ 2)) := by
  have hsub : (W.powersetCard t).filter (fun U ↦
      f U ≤ (∑ P ∈ W.powersetCard t, f P) / (#(W.powersetCard t) : ℝ) - ν) ⊆
      (W.powersetCard t).filter (fun U ↦
        ν ≤ |f U - (∑ P ∈ W.powersetCard t, f P) / (#(W.powersetCard t) : ℝ)|) := fun U hU ↦ by
    rcases Finset.mem_filter.mp hU with ⟨hUm, hle⟩
    exact Finset.mem_filter.mpr ⟨hUm,
      (by linarith : ν ≤ -(f U - (∑ P ∈ W.powersetCard t, f P) / (#(W.powersetCard t) : ℝ))).trans
        (neg_le_abs _)⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (Nat.cast_nonneg _)).trans (azuma_without_replacement W hd ht htW hν hf)

/-- Specialization of `azuma_without_replacement` to uniform $t$-subsets of a finite vertex type
$V$. -/
theorem azuma_without_replacement_univ {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {d ν : ℝ}
    {f : Finset V → ℝ} (hd : 0 < d) (ht : 0 < t) (htV : t ≤ Fintype.card V) (hν : 0 ≤ ν)
    (hf : ∀ A ∈ (Finset.univ : Finset V).powersetCard t,
      ∀ B ∈ (Finset.univ : Finset V).powersetCard t, (symmDiff A B).card = 2 →
      |f A - f B| ≤ d) :
    (#(((Finset.univ : Finset V).powersetCard t).filter (fun U ↦
        ν ≤ |f U - (∑ P ∈ (Finset.univ : Finset V).powersetCard t, f P) /
          (#((Finset.univ : Finset V).powersetCard t) : ℝ)|)) : ℝ) /
      (#((Finset.univ : Finset V).powersetCard t) : ℝ) ≤
      2 * Real.exp (-ν ^ 2 / (2 * (t : ℝ) * d ^ 2)) :=
  azuma_without_replacement Finset.univ hd ht (by simpa using htV) hν hf

/-- One-sided lower-tail specialization of `azuma_without_replacement` on uniform $t$-subsets of
a finite vertex type $V$. -/
theorem azuma_without_replacement_univ_lower_tail {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    {d ν : ℝ} {f : Finset V → ℝ} (hd : 0 < d) (ht : 0 < t) (htV : t ≤ Fintype.card V)
    (hν : 0 ≤ ν)
    (hf : ∀ A ∈ (Finset.univ : Finset V).powersetCard t,
      ∀ B ∈ (Finset.univ : Finset V).powersetCard t, (symmDiff A B).card = 2 →
      |f A - f B| ≤ d) :
    (#(((Finset.univ : Finset V).powersetCard t).filter (fun U ↦
        f U ≤ (∑ P ∈ (Finset.univ : Finset V).powersetCard t, f P) /
          (#((Finset.univ : Finset V).powersetCard t) : ℝ) - ν)) : ℝ) /
      (#((Finset.univ : Finset V).powersetCard t) : ℝ) ≤
      2 * Real.exp (-ν ^ 2 / (2 * (t : ℝ) * d ^ 2)) :=
  azuma_without_replacement_lower_tail Finset.univ hd ht (by simpa using htV) hν hf

end Concentration

end Papers.arxiv_2412_14364
