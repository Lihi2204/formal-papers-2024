module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v1),
   https://arxiv.org/abs/2412.14198v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SimplicialTransfer
public import Papers.arxiv_2412_14198.Defs

/-!
# Domination, Simplicial, and Single-Edge MWIS Reductions (`arXiv:2412.14198v1`)

Exact maximum-weight independent set (MWIS) data reduction rules from Section 4.1 and Section 4.3
(Table 1) of Großmann, Langedal, and Schulz (`arXiv:2412.14198v1`), formalized on canonical
`SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Simplicial Vertex (`red:clique`) & Simplicial Weight Transfer (`red:clique_weight_transfer`)**:
  `Papers.arxiv_2412_14198.exists_isMaxWeightIndepSet_mem_of_isSimplicial`,
  `Papers.arxiv_2412_14198.maxIndepWeight_simplicialVertex`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_reconstructIncludeVertex_of_isSimplicial`,
  `Papers.arxiv_2412_14198.maxIndepWeight_simplicialWeightTransfer`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_simplicialWeightTransfer`,
  `Papers.arxiv_2412_14198.maxIndepWeight_simplicialWeightTransfer_sub`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_simplicialWeightTransfer_sub`.
- **Domination (`red:dom`)**:
  `Papers.arxiv_2412_14198.exists_isMaxWeightIndepSet_notMem_of_domination`,
  `Papers.arxiv_2412_14198.maxIndepWeight_domination`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_domination`.
- **Extended Domination (`red:e_dom`) & Almost-Twin Pattern Remark**:
  `Papers.arxiv_2412_14198.extendedDominationGraph`,
  `Papers.arxiv_2412_14198.extendedDominationWeight`,
  `Papers.arxiv_2412_14198.extendedDominationReconstruct`,
  `Papers.arxiv_2412_14198.hasPositiveWeights_extendedDominationWeight`,
  `Papers.arxiv_2412_14198.mem_of_isMaxWeightIndepSet_extendedDomination`,
  `Papers.arxiv_2412_14198.maxIndepWeight_extendedDomination`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_extendedDominationReconstruct`,
  `Papers.arxiv_2412_14198.almostTwinPattern_of_extendedDomination`.
- **Extended Domination Reversed (`red:e_dom_rev`)**:
  `Papers.arxiv_2412_14198.extendedDominationRevGraph`,
  `Papers.arxiv_2412_14198.extendedDominationRevWeight`,
  `Papers.arxiv_2412_14198.extendedDominationRevReconstruct`,
  `Papers.arxiv_2412_14198.IsExtendedDominationRevApplicable`,
  `Papers.arxiv_2412_14198.maxIndepWeight_extendedDominationRev`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_extendedDominationRevReconstruct`,
  `Papers.arxiv_2412_14198.extendedDominationGraph_extendedDominationRevGraph`,
  `Papers.arxiv_2412_14198.extendedDominationWeight_extendedDominationRevWeight`.
- **Table 1 Neighborhood & Single-Edge Rules (`red:neighborhood`, `red:bse`, `red:ese`)**:
  `Papers.arxiv_2412_14198.maxIndepWeight_neighborhoodRemoval`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_neighborhoodRemoval`,
  `Papers.arxiv_2412_14198.maxIndepWeight_basicSingleEdge`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_basicSingleEdge`,
  `Papers.arxiv_2412_14198.maxIndepWeight_extendedSingleEdge`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_extendedSingleEdge`.
- **Concrete 4-vertex witness**:
  `Papers.arxiv_2412_14198.pawDomWeight`,
  `Papers.arxiv_2412_14198.pawDom_reduction_witness`.

## Source correspondence

- `tex_subfiles/41_reduction_rules.tex`:
  - Reduction `red:clique` (lines 10–13): Simplicial Vertex inclusion.
  - Reduction `red:dom` (lines 15–18): Domination exclusion.
  - Reduction `red:e_dom` (lines 41–49) and Remark (lines 118–120): Extended Domination edge
    removal, weight subtraction, reconstruction, and resulting almost-twin neighborhood pattern.
  - Reduction `red:e_dom_rev` (lines 51–60): Extended Domination Reversed edge addition, weight
    addition, reconstruction, and round-trip inversion of `red:e_dom`.
- `tex_subfiles/43_learn_and_reduce.tex` (Table 1, lines 56,
  64–73, 84) and `tex_subfiles/42_gnn_training.tex` (line 43):
  Neighborhood Removal (`red:neighborhood`), Simplicial Weight Transfer
  (`red:clique_weight_transfer`), Basic Single Edge (`red:bse`), and Extended Single Edge
  (`red:ese`).
-/

public section

namespace Papers.arxiv_2412_14198

open SimpleGraph

section PrivateHelpers

variable {V : Type*}

private lemma isIndepSet_insert_of_forall_not_adj [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {v : V} (hS : G.IsIndepSet (S : Set V)) (hv : v ∉ S)
    (hadj : ∀ u ∈ S, ¬ G.Adj v u) : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
  rw [Finset.coe_insert]
  exact ((G.isFreeVertex_iff_not_mem_and_not_adj hS v).mpr ⟨hv, hadj⟩).2

private lemma isIndepSet_insert_sdiff_externalNeighbor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (v : V) :
    G.IsIndepSet ((insert v (I \ G.externalNeighborFinset {v}) : Finset V) : Set V) := by
  by_cases hv : v ∈ I \ G.externalNeighborFinset {v}
  · rw [Finset.insert_eq_of_mem hv]
    exact hI.mono fun x hx ↦ (Finset.mem_sdiff.mp hx).1
  · refine isIndepSet_insert_of_forall_not_adj
      (hI.mono fun x hx ↦ (Finset.mem_sdiff.mp hx).1) hv fun u hu hadj ↦ ?_
    exact (Finset.mem_sdiff.mp hu).2 (G.mem_externalNeighborFinset_iff.mpr
      ⟨Finset.notMem_singleton.mpr (G.ne_of_adj hadj).symm, v, Finset.mem_singleton_self v, hadj⟩)

private lemma vertexWeight_eq_sdiff_add_inter [DecidableEq V] (ω : V → ℝ) (I S : Finset V) :
    vertexSetWeight ω I = vertexSetWeight ω (I \ S) + vertexSetWeight ω (I ∩ S) := by
  rw [← vertexSetWeight_union_disjoint ω (Finset.disjoint_sdiff_inter I S),
    Finset.sdiff_union_inter]

end PrivateHelpers

/-! ### 1. Simplicial Vertex Reduction (`red:clique`) -/

section SimplicialVertex

variable {V : Type*}

/-- **Simplicial Vertex existence (`red:clique`, `41_reduction_rules.tex`, lines 10–13)**:
if `v` is simplicial with `0 ≤ ω v` and `ω u ≤ ω v` for every neighbor `u` of `v`, then `G`
admits a maximum-weight independent set containing `v`. -/
theorem exists_isMaxWeightIndepSet_mem_of_isSimplicial [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    (hmax : ∀ u, G.Adj v u → ω u ≤ ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∈ I := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases hvI : v ∈ I
  · exact ⟨I, hI, hvI⟩
  · let N := I.filter fun u ↦ G.Adj v u
    have hNsub : (N : Set V) ⊆ G.neighborSet v := fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hNind : G.IsIndepSet (N : Set V) :=
      hI.isIndepSet.mono fun u hu ↦ (Finset.mem_filter.mp hu).1
    rcases isIndepSet_neighborSet_eq_empty_or_singleton_of_isSimplicial hv hNsub hNind with
        hempty | ⟨u, hadj, hsingle⟩
    · have hind : G.IsIndepSet ((insert v I : Finset V) : Set V) :=
        isIndepSet_insert_of_forall_not_adj hI.isIndepSet hvI fun u hu hadj_vu ↦ by
          have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, hadj_vu⟩
          simp [hempty] at huN
      refine ⟨insert v I, ⟨hind, fun J hJ ↦ ?_⟩, Finset.mem_insert_self v I⟩
      rw [vertexSetWeight_insert ω hvI]
      linarith [hI.maximum J hJ]
    · have huN : u ∈ N := by simp [hsingle]
      have huI : u ∈ I := (Finset.mem_filter.mp huN).1
      have hv_not : v ∉ I.erase u := fun h ↦ hvI (Finset.mem_of_mem_erase h)
      have hind : G.IsIndepSet ((insert v (I.erase u) : Finset V) : Set V) :=
        isIndepSet_insert_of_forall_not_adj
          (hI.isIndepSet.mono fun x hx ↦ Finset.mem_of_mem_erase hx) hv_not fun w hw hadj_vw ↦ by
          rcases Finset.mem_erase.mp hw with ⟨hwu, hwI⟩
          have hwN : w ∈ N := Finset.mem_filter.mpr ⟨hwI, hadj_vw⟩
          simp [hsingle, hwu] at hwN
      refine ⟨insert v (I.erase u), ⟨hind, fun J hJ ↦ ?_⟩, Finset.mem_insert_self v _⟩
      rw [vertexSetWeight_insert ω hv_not, vertexSetWeight_erase ω huI]
      linarith [hI.maximum J hJ, hmax u hadj]

/-- **Simplicial Vertex offset (`red:clique`, `41_reduction_rules.tex`, lines 10–13)**:
deleting `N[v]` at a maximum-weight simplicial vertex `v` reduces `maxIndepWeight` by `ω v`. -/
theorem maxIndepWeight_simplicialVertex [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    (hmax : ∀ u, G.Adj v u → ω u ≤ ω v) :
    G.maxIndepWeight ω =
      (G.deleteClosedNeighborhood v).maxIndepWeight (ω ∘ Subtype.val) + ω v :=
  maxIndepWeight_eq_deleteClosedNeighborhood_add_of_exists_mem
    (exists_isMaxWeightIndepSet_mem_of_isSimplicial hv hωv hmax)

/-- **Simplicial Vertex reconstruction (`red:clique`, `41_reduction_rules.tex`, lines 10–13)**:
every MWIS `I'` of `G - N[v]` reconstructs via `reconstructIncludeVertex v I'` to an MWIS of
`G`. -/
theorem isMaxWeightIndepSet_reconstructIncludeVertex_of_isSimplicial [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    (hmax : ∀ u, G.Adj v u → ω u ≤ ω v) {I' : Finset {x : V // x ∉ G.closedNeighborSet v}}
    (hI' : (G.deleteClosedNeighborhood v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeVertex v I') :=
  isMaxWeightIndepSet_reconstructIncludeVertex_of_exists_mem
    (exists_isMaxWeightIndepSet_mem_of_isSimplicial hv hωv hmax) hI'

/-- **Simplicial Weight Transfer offset (`red:clique_weight_transfer`,
`43_learn_and_reduce.tex`, Table 1, line 66)**:
folding a simplicial vertex `v` with `0 ≤ ω v` into `G - v` with transferred weights
`G.simplicialTransferWeight ω v` (`max 0 (ω u - ω v)` on neighbors of `v`) satisfies
`α_ω(G) = α_{ω'}(G - v) + ω(v)`. In particular, this applies whenever `ω(v) ≤ max_{u ∈ N(v)} ω(u)`.
-/
theorem maxIndepWeight_simplicialWeightTransfer [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) :
    G.maxIndepWeight ω =
      (G.deleteVertex v).maxIndepWeight (G.simplicialTransferWeight ω v) + ω v :=
  maxIndepWeight_eq_deleteVertex_simplicialTransfer_add hv hωv

/-- **Simplicial Weight Transfer reconstruction (`red:clique_weight_transfer`,
`43_learn_and_reduce.tex`, Table 1, line 66)**:
every MWIS `I'` of `(G - v, G.simplicialTransferWeight ω v)` reconstructs via
`G.simplicialTransferReconstruct ω v I'` to an MWIS of `(G, ω)` of weight
`vertexSetWeight (G.simplicialTransferWeight ω v) I' + ω v`. -/
theorem isMaxWeightIndepSet_simplicialWeightTransfer [Finite V] {G : SimpleGraph V} {ω : V → ℝ}
    {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (G.simplicialTransferWeight ω v) I') :
    G.IsMaxWeightIndepSet ω (G.simplicialTransferReconstruct ω v I') ∧
      vertexSetWeight ω (G.simplicialTransferReconstruct ω v I') =
        vertexSetWeight (G.simplicialTransferWeight ω v) I' + ω v :=
  isMaxWeightIndepSet_simplicialTransferReconstruct hv hωv hI'

/-- Specialization of Simplicial Weight Transfer when every neighbor of `v` has weight at least
`ω v`, reducing `G.simplicialTransferWeight` to `G.simplicialSubWeight`. -/
theorem maxIndepWeight_simplicialWeightTransfer_sub [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    (hle : ∀ u, G.Adj v u → ω v ≤ ω u) :
    G.maxIndepWeight ω =
      (G.deleteVertex v).maxIndepWeight (G.simplicialSubWeight ω v) + ω v :=
  maxIndepWeight_eq_deleteVertex_simplicialSub_add hv hωv hle

/-- Reconstruction for the specialization of Simplicial Weight Transfer where every neighbor of `v`
has weight at least `ω v`. -/
theorem isMaxWeightIndepSet_simplicialWeightTransfer_sub [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    (hle : ∀ u, G.Adj v u → ω v ≤ ω u) {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (G.simplicialSubWeight ω v) I') :
    G.IsMaxWeightIndepSet ω (G.simplicialSubReconstruct v I') ∧
      vertexSetWeight ω (G.simplicialSubReconstruct v I') =
        vertexSetWeight (G.simplicialSubWeight ω v) I' + ω v :=
  isMaxWeightIndepSet_simplicialSubReconstruct hv hωv hle hI'

end SimplicialVertex

/-! ### 2. Domination Reduction (`red:dom`) -/

section Domination

variable {V : Type*}

/-- **Domination exclusion existence (`red:dom`, `41_reduction_rules.tex`, lines 15–18)**:
if `G.Adj u v`, `N[u] ⊆ N[v]`, and `ω v ≤ ω u`, then `G` admits an MWIS omitting `v`. -/
theorem exists_isMaxWeightIndepSet_notMem_of_domination [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hw : ω v ≤ ω u) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∉ I := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases hvI : v ∈ I
  · have huv : u ≠ v := G.ne_of_adj hadj
    have hu_erase : u ∉ I.erase v := fun h ↦
      hI.isIndepSet (Finset.mem_of_mem_erase h) hvI huv hadj
    have hind : G.IsIndepSet ((insert u (I.erase v) : Finset V) : Set V) :=
      isIndepSet_insert_of_forall_not_adj
        (hI.isIndepSet.mono fun x hx ↦ Finset.mem_of_mem_erase hx) hu_erase fun w hw hadj_uw ↦ by
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwI⟩
        rcases (G.mem_closedNeighborSet v w).mp
          (hsub ((G.mem_closedNeighborSet u w).mpr (Or.inr hadj_uw))) with rfl | hadj_vw
        · exact hwv rfl
        · exact hI.isIndepSet hvI hwI (Ne.symm hwv) hadj_vw
    refine ⟨insert u (I.erase v), ⟨hind, fun J hJ ↦ ?_⟩, by simp [huv.symm]⟩
    rw [vertexSetWeight_insert ω hu_erase, vertexSetWeight_erase ω hvI]
    linarith [hI.maximum J hJ]
  · exact ⟨I, hI, hvI⟩

/-- **Domination offset (`red:dom`, `41_reduction_rules.tex`, lines 15–18)**:
excluding `v` when `G.Adj u v`, `N[u] ⊆ N[v]`, and `ω v ≤ ω u` preserves `maxIndepWeight`. -/
theorem maxIndepWeight_domination [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    [Fintype {x : V // x ≠ v}] (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hw : ω v ≤ ω u) :
    G.maxIndepWeight ω = (G.deleteVertex v).maxIndepWeight (ω ∘ Subtype.val) :=
  maxIndepWeight_eq_deleteVertex_of_exists_notMem
    (exists_isMaxWeightIndepSet_notMem_of_domination hadj hsub hw)

/-- **Domination reconstruction (`red:dom`, `41_reduction_rules.tex`, lines 15–18)**:
every MWIS `I'` of `G - v` lifts via `liftDeleteVertex I'` to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_domination [Finite V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    (hadj : G.Adj u v) (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hw : ω v ≤ ω u)
    {I' : Finset {x : V // x ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (liftDeleteVertex I') :=
  isMaxWeightIndepSet_liftDeleteVertex_of_exists_notMem
    (exists_isMaxWeightIndepSet_notMem_of_domination hadj hsub hw) hI'

end Domination

/-! ### 3. Extended Domination (`red:e_dom`) and Remark (`41_reduction_rules.tex:118–120`) -/

section ExtendedDomination

variable {V : Type*}

/-- Reduced graph $G' = (V, E \setminus \{\{u, v\}\})$ of Extended Domination (`red:e_dom`,
`41_reduction_rules.tex`, line 43). -/
def extendedDominationGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

lemma extendedDominationGraph_def (G : SimpleGraph V) (u v : V) :
    extendedDominationGraph G u v = G.deleteEdges {s(u, v)} := by
  rfl

@[simp]
lemma extendedDominationGraph_adj (G : SimpleGraph V) (u v x y : V) :
    (extendedDominationGraph G u v).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  rw [extendedDominationGraph_def, deleteEdges_adj, Set.mem_singleton_iff]

lemma not_extendedDominationGraph_adj_self (G : SimpleGraph V) (u v : V) :
    ¬ (extendedDominationGraph G u v).Adj u v := by
  simp

/-- Decidability of adjacency in `extendedDominationGraph G u v`. -/
instance instDecidableRelExtendedDominationGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (extendedDominationGraph G u v).Adj := by
  intro x y
  rw [extendedDominationGraph_adj]
  infer_instance

/-- Reduced weights of Extended Domination (`red:e_dom`, `41_reduction_rules.tex`, line 43),
setting $\omega'(v) = \omega(v) - \omega(u)$ and leaving other weights unchanged. -/
def extendedDominationWeight [DecidableEq V] (ω : V → ℝ) (u v : V) (x : V) : ℝ :=
  if x = v then ω v - ω u else ω x

lemma extendedDominationWeight_def [DecidableEq V] (ω : V → ℝ) (u v x : V) :
    extendedDominationWeight ω u v x = if x = v then ω v - ω u else ω x := by
  rfl

@[simp]
lemma extendedDominationWeight_self [DecidableEq V] (ω : V → ℝ) (u v : V) :
    extendedDominationWeight ω u v v = ω v - ω u := by
  simp [extendedDominationWeight_def]

@[simp]
lemma extendedDominationWeight_of_ne [DecidableEq V] (ω : V → ℝ) (u v : V) {x : V}
    (hx : x ≠ v) : extendedDominationWeight ω u v x = ω x := by
  simp [extendedDominationWeight_def, hx]

/-- Solution reconstruction for Extended Domination (`red:e_dom`, `41_reduction_rules.tex`,
line 43): if `v ∈ I'`, return `I' \ {u}`, otherwise return `I'`. -/
def extendedDominationReconstruct [DecidableEq V] (u v : V) (I' : Finset V) : Finset V :=
  if v ∈ I' then I'.erase u else I'

lemma extendedDominationReconstruct_def [DecidableEq V] (u v : V) (I' : Finset V) :
    extendedDominationReconstruct u v I' = if v ∈ I' then I'.erase u else I' := by
  rfl

@[simp]
lemma extendedDominationReconstruct_of_mem [DecidableEq V] (u v : V) {I' : Finset V}
    (hv : v ∈ I') : extendedDominationReconstruct u v I' = I'.erase u := by
  simp [extendedDominationReconstruct_def, hv]

@[simp]
lemma extendedDominationReconstruct_of_notMem [DecidableEq V] (u v : V) {I' : Finset V}
    (hv : v ∉ I') : extendedDominationReconstruct u v I' = I' := by
  simp [extendedDominationReconstruct_def, hv]

/-- Strict weight inequality `ω u < ω v` preserves `HasPositiveWeights` under
`extendedDominationWeight`. -/
theorem hasPositiveWeights_extendedDominationWeight [DecidableEq V] {ω : V → ℝ} {u v : V}
    (hω : HasPositiveWeights ω) (hlt : ω u < ω v) :
    HasPositiveWeights (extendedDominationWeight ω u v) := by
  rw [hasPositiveWeights_iff] at hω ⊢
  intro x
  by_cases hx : x = v
  · subst hx; simp [sub_pos, hlt]
  · simp [hx, hω x]

private lemma vertexWeight_extendedDominationWeight_of_notMem [DecidableEq V] (ω : V → ℝ)
    (u v : V) {S : Finset V} (hv : v ∉ S) :
    vertexSetWeight (extendedDominationWeight ω u v) S = vertexSetWeight ω S :=
  Finset.sum_congr rfl fun _ hx ↦ extendedDominationWeight_of_ne ω u v fun hxv ↦ hv (hxv ▸ hx)

private lemma vertexWeight_extendedDominationWeight_of_mem [DecidableEq V] (ω : V → ℝ)
    (u v : V) {S : Finset V} (hv : v ∈ S) :
    vertexSetWeight (extendedDominationWeight ω u v) S = vertexSetWeight ω S - ω u := by
  have hsplit := add_vertexSetWeight_erase (extendedDominationWeight ω u v) hv
  rw [extendedDominationWeight_self,
    vertexWeight_extendedDominationWeight_of_notMem ω u v (Finset.notMem_erase v S),
    vertexSetWeight_erase ω hv] at hsplit
  linarith

/-- Reconstructing from any independent set of `extendedDominationGraph G u v` yields an
independent set in `G`. -/
theorem isIndepSet_extendedDominationReconstruct [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {I' : Finset V}
    (hI' : (extendedDominationGraph G u v).IsIndepSet (I' : Set V)) :
    G.IsIndepSet (extendedDominationReconstruct u v I' : Set V) := by
  by_cases hv : v ∈ I'
  · rw [extendedDominationReconstruct_of_mem u v hv]
    intro a ha b hb hab hadj
    rcases Finset.mem_erase.mp ha with ⟨hau, haI⟩
    rcases Finset.mem_erase.mp hb with ⟨hbu, hbI⟩
    exact hI' haI hbI hab ((extendedDominationGraph_adj G u v a b).mpr
      ⟨hadj, fun h ↦ (Sym2.eq_iff.mp h).elim (fun e ↦ hau e.1) (fun e ↦ hbu e.2)⟩)
  · rw [extendedDominationReconstruct_of_notMem u v hv]
    intro a ha b hb hab hadj
    exact hI' ha hb hab ((extendedDominationGraph_adj G u v a b).mpr
      ⟨hadj, fun h ↦ (Sym2.eq_iff.mp h).elim (fun e ↦ hv (e.2 ▸ hb)) (fun e ↦ hv (e.1 ▸ ha))⟩)

/-- **Key maximality step of Extended Domination (`41_reduction_rules.tex`, line 46)**:
if `G.Adj u v`, `N[u] ⊆ N[v]`, and `0 < ω u`, every MWIS `I'` of
`(extendedDominationGraph G u v, extendedDominationWeight ω u v)` containing `v` also contains
`u`. -/
theorem mem_of_isMaxWeightIndepSet_extendedDomination [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} {I' : Finset V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hωu : 0 < ω u)
    (hI' : (extendedDominationGraph G u v).IsMaxWeightIndepSet
      (extendedDominationWeight ω u v) I')
    (hv : v ∈ I') : u ∈ I' := by
  by_contra hu
  have huv : u ≠ v := G.ne_of_adj hadj
  have hind : (extendedDominationGraph G u v).IsIndepSet ((insert u I' : Finset V) : Set V) :=
    isIndepSet_insert_of_forall_not_adj hI'.isIndepSet hu fun x hx hadj' ↦ by
      rcases (extendedDominationGraph_adj G u v u x).mp hadj' with ⟨hadj_ux, hpair⟩
      have hxv : x ≠ v := fun h ↦ hpair (by simp [h])
      rcases (G.mem_closedNeighborSet v x).mp
        (hsub ((G.mem_closedNeighborSet u x).mpr (Or.inr hadj_ux))) with rfl | hadj_vx
      · exact hxv rfl
      · exact hI'.isIndepSet hv hx (Ne.symm hxv) ((extendedDominationGraph_adj G u v v x).mpr
          ⟨hadj_vx, fun h ↦ (Sym2.eq_iff.mp h).elim
            (fun e ↦ huv e.1.symm) (fun e ↦ G.ne_of_adj hadj_ux e.2.symm)⟩)
  have hle := hI'.maximum (insert u I') hind
  rw [vertexSetWeight_insert _ hu, extendedDominationWeight_of_ne ω u v huv] at hle
  linarith

private lemma exists_indep_extendedDominationGraph_eq_weight [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) {J : Finset V}
    (hJ : G.IsIndepSet (J : Set V)) :
    ∃ J' : Finset V, (extendedDominationGraph G u v).IsIndepSet (J' : Set V) ∧
      vertexSetWeight (extendedDominationWeight ω u v) J' = vertexSetWeight ω J := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hJ' : (extendedDominationGraph G u v).IsIndepSet (J : Set V) :=
    fun a ha b hb hab hadj' ↦ hJ ha hb hab ((extendedDominationGraph_adj G u v a b).mp hadj').1
  by_cases hv : v ∈ J
  · have hu : u ∉ J := fun huJ ↦ hJ huJ hv huv hadj
    refine ⟨insert u J, isIndepSet_insert_of_forall_not_adj hJ' hu fun x hx hadj' ↦ ?_, ?_⟩
    · rcases (extendedDominationGraph_adj G u v u x).mp hadj' with ⟨hadj_ux, hpair⟩
      have hxv : x ≠ v := fun h ↦ hpair (by simp [h])
      rcases (G.mem_closedNeighborSet v x).mp
        (hsub ((G.mem_closedNeighborSet u x).mpr (Or.inr hadj_ux))) with rfl | hadj_vx
      · exact hxv rfl
      · exact hJ hv hx (Ne.symm hxv) hadj_vx
    · rw [vertexSetWeight_insert _ hu, extendedDominationWeight_of_ne ω u v huv,
        vertexWeight_extendedDominationWeight_of_mem ω u v hv]
      ring
  · exact ⟨J, hJ', vertexWeight_extendedDominationWeight_of_notMem ω u v hv⟩

/-- **Extended Domination reconstruction (`red:e_dom`, `41_reduction_rules.tex`, lines 41–49)**:
under `G.Adj u v`, `N[u] ⊆ N[v]`, and `0 < ω u`, every MWIS `I'` of
`(extendedDominationGraph G u v, extendedDominationWeight ω u v)` reconstructs via
`extendedDominationReconstruct u v I'` to an MWIS of `(G, ω)` of identical weight. -/
theorem isMaxWeightIndepSet_extendedDominationReconstruct [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} {I' : Finset V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hωu : 0 < ω u)
    (hI' : (extendedDominationGraph G u v).IsMaxWeightIndepSet
      (extendedDominationWeight ω u v) I') :
    G.IsMaxWeightIndepSet ω (extendedDominationReconstruct u v I') ∧
      vertexSetWeight ω (extendedDominationReconstruct u v I') =
        vertexSetWeight (extendedDominationWeight ω u v) I' := by
  have hwt : vertexSetWeight ω (extendedDominationReconstruct u v I') =
      vertexSetWeight (extendedDominationWeight ω u v) I' := by
    by_cases hv : v ∈ I'
    · rw [extendedDominationReconstruct_of_mem u v hv,
        vertexSetWeight_erase ω
          (mem_of_isMaxWeightIndepSet_extendedDomination hadj hsub hωu hI' hv),
        vertexWeight_extendedDominationWeight_of_mem ω u v hv]
    · rw [extendedDominationReconstruct_of_notMem u v hv,
        vertexWeight_extendedDominationWeight_of_notMem ω u v hv]
  refine ⟨⟨isIndepSet_extendedDominationReconstruct hI'.isIndepSet, fun J hJ ↦ ?_⟩, hwt⟩
  obtain ⟨J', hJ'ind, hJ'wt⟩ := exists_indep_extendedDominationGraph_eq_weight hadj hsub hJ
  rw [hwt, ← hJ'wt]
  exact hI'.maximum J' hJ'ind

/-- **Extended Domination offset (`red:e_dom`, `41_reduction_rules.tex`, lines 41–49)**:
under `G.Adj u v`, `N[u] ⊆ N[v]`, and `0 < ω u`, `extendedDominationGraph G u v` with
`extendedDominationWeight ω u v` preserves `maxIndepWeight`. -/
theorem maxIndepWeight_extendedDomination [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) (hωu : 0 < ω u) :
    G.maxIndepWeight ω =
      (extendedDominationGraph G u v).maxIndepWeight (extendedDominationWeight ω u v) := by
  obtain ⟨I', hI', hmax⟩ :=
    (extendedDominationGraph G u v).exists_isMaxWeightIndepSet (extendedDominationWeight ω u v)
  obtain ⟨hrec, hwt⟩ := isMaxWeightIndepSet_extendedDominationReconstruct hadj hsub hωu hI'
  rw [← hrec.vertexSetWeight_eq_maxIndepWeight, hwt, hmax]

/-- Open-neighborhood inclusion preserved after deleting `{s(u, v)}` when `N[u] ⊆ N[v]`. -/
theorem neighborSet_subset_extendedDominationGraph {G : SimpleGraph V} {u v : V}
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) :
    (extendedDominationGraph G u v).neighborSet u ⊆
      (extendedDominationGraph G u v).neighborSet v := by
  intro x hx
  rw [mem_neighborSet, extendedDominationGraph_adj] at hx ⊢
  rcases hx with ⟨hadj_ux, hpair⟩
  have hxv : x ≠ v := fun h ↦ hpair (by simp [h])
  rcases (G.mem_closedNeighborSet v x).mp
    (hsub ((G.mem_closedNeighborSet u x).mpr (Or.inr hadj_ux))) with rfl | hadj_vx
  · exact (hxv rfl).elim
  · exact ⟨hadj_vx, fun h ↦ (Sym2.eq_iff.mp h).elim
      (fun e ↦ hxv e.2) (fun e ↦ G.ne_of_adj hadj_ux e.2.symm)⟩

/-- **Remark (`41_reduction_rules.tex`, lines 118–120)**:
applying Extended Domination (`red:e_dom`) to adjacent vertices `u, v` with `N[u] ⊆ N[v]` yields
distinct non-adjacent vertices satisfying `N_{G'}(u) ⊆ N_{G'}(v)`, matching the structural
pattern of Almost Twin (`red:a_twin`). -/
theorem almostTwinPattern_of_extendedDomination {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v) :
    u ≠ v ∧ ¬ (extendedDominationGraph G u v).Adj u v ∧
      (extendedDominationGraph G u v).neighborSet u ⊆
        (extendedDominationGraph G u v).neighborSet v :=
  ⟨G.ne_of_adj hadj, not_extendedDominationGraph_adj_self G u v,
    neighborSet_subset_extendedDominationGraph hsub⟩

end ExtendedDomination

/-! ### 4. Extended Domination Reversed (`red:e_dom_rev`) -/

section ExtendedDominationRev

variable {V : Type*}

/-- Reduced graph $G' = (V, E \cup \{\{u, v\}\})$ of Extended Domination Reversed (`red:e_dom_rev`,
`41_reduction_rules.tex`, line 55). -/
def extendedDominationRevGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  addEdge G u v

lemma extendedDominationRevGraph_def (G : SimpleGraph V) (u v : V) :
    extendedDominationRevGraph G u v = addEdge G u v := by
  rfl

@[simp]
lemma extendedDominationRevGraph_adj (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (x y : V) :
    (extendedDominationRevGraph G u v).Adj x y ↔
      G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [extendedDominationRevGraph_def, addEdge_adj G huv]

/-- Decidability of adjacency in `extendedDominationRevGraph G u v`. -/
instance instDecidableRelExtendedDominationRevGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (extendedDominationRevGraph G u v).Adj := by
  rw [extendedDominationRevGraph_def]
  infer_instance

/-- Reduced weights of Extended Domination Reversed (`red:e_dom_rev`, `41_reduction_rules.tex`,
line 55), setting $\omega'(v) = \omega(v) + \omega(u)$ and leaving other weights unchanged. -/
def extendedDominationRevWeight [DecidableEq V] (ω : V → ℝ) (u v : V) (x : V) : ℝ :=
  if x = v then ω v + ω u else ω x

lemma extendedDominationRevWeight_def [DecidableEq V] (ω : V → ℝ) (u v x : V) :
    extendedDominationRevWeight ω u v x = if x = v then ω v + ω u else ω x := by
  rfl

@[simp]
lemma extendedDominationRevWeight_self [DecidableEq V] (ω : V → ℝ) (u v : V) :
    extendedDominationRevWeight ω u v v = ω v + ω u := by
  simp [extendedDominationRevWeight_def]

@[simp]
lemma extendedDominationRevWeight_of_ne [DecidableEq V] (ω : V → ℝ) (u v : V) {x : V}
    (hx : x ≠ v) : extendedDominationRevWeight ω u v x = ω x := by
  simp [extendedDominationRevWeight_def, hx]

/-- Solution reconstruction for Extended Domination Reversed (`red:e_dom_rev`,
`41_reduction_rules.tex`, line 55): if `v ∈ I'`, return `I' ∪ {u}`, otherwise return `I'`. -/
def extendedDominationRevReconstruct [DecidableEq V] (u v : V) (I' : Finset V) : Finset V :=
  if v ∈ I' then insert u I' else I'

lemma extendedDominationRevReconstruct_def [DecidableEq V] (u v : V) (I' : Finset V) :
    extendedDominationRevReconstruct u v I' = if v ∈ I' then insert u I' else I' := by
  rfl

@[simp]
lemma extendedDominationRevReconstruct_of_mem [DecidableEq V] (u v : V) {I' : Finset V}
    (hv : v ∈ I') : extendedDominationRevReconstruct u v I' = insert u I' := by
  simp [extendedDominationRevReconstruct_def, hv]

@[simp]
lemma extendedDominationRevReconstruct_of_notMem [DecidableEq V] (u v : V) {I' : Finset V}
    (hv : v ∉ I') : extendedDominationRevReconstruct u v I' = I' := by
  simp [extendedDominationRevReconstruct_def, hv]

/-- Applicability pattern of Extended Domination Reversed (`red:e_dom_rev`,
`41_reduction_rules.tex`, line 54): distinct non-adjacent `u, v` with `N(u) ⊆ N(v)` and
`ω(u) + ω(v) < ω(N(v))`. -/
def IsExtendedDominationRevApplicable [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ G.neighborSet u ⊆ G.neighborSet v ∧
    ω u + ω v < vertexSetWeight ω (G.externalNeighborFinset {v})

lemma isExtendedDominationRevApplicable_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) :
    IsExtendedDominationRevApplicable G ω u v =
      (u ≠ v ∧ ¬ G.Adj u v ∧ G.neighborSet u ⊆ G.neighborSet v ∧
        ω u + ω v < vertexSetWeight ω (G.externalNeighborFinset {v})) := by
  rfl

@[simp, grind =]
lemma isExtendedDominationRevApplicable_iff [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) :
    IsExtendedDominationRevApplicable G ω u v ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ G.neighborSet u ⊆ G.neighborSet v ∧
        ω u + ω v < vertexSetWeight ω (G.externalNeighborFinset {v}) := by
  rfl

/-- `extendedDominationRevWeight` preserves strictly positive vertex weights. -/
theorem hasPositiveWeights_extendedDominationRevWeight [DecidableEq V] {ω : V → ℝ}
    (hω : HasPositiveWeights ω) (u v : V) :
    HasPositiveWeights (extendedDominationRevWeight ω u v) := by
  rw [hasPositiveWeights_iff] at hω ⊢
  intro x
  by_cases hx : x = v
  · subst hx; simp [add_pos (hω x) (hω u)]
  · simp [hx, hω x]

/-- **Graph round-trip cancellation (`41_reduction_rules.tex`, line 51)**:
applying `extendedDominationGraph` after `extendedDominationRevGraph` on non-adjacent vertices
recovers `G`. -/
@[simp]
theorem extendedDominationGraph_extendedDominationRevGraph {G : SimpleGraph V} {u v : V}
    (hnadj : ¬ G.Adj u v) :
    extendedDominationGraph (extendedDominationRevGraph G u v) u v = G :=
  deleteEdges_addEdge_cancel hnadj

/-- Applying `extendedDominationRevGraph` after `extendedDominationGraph` on adjacent vertices
recovers `G`. -/
@[simp]
theorem extendedDominationRevGraph_extendedDominationGraph {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    extendedDominationRevGraph (extendedDominationGraph G u v) u v = G := by
  ext x y
  rw [extendedDominationRevGraph_adj _ (G.ne_of_adj hadj), extendedDominationGraph_adj]
  refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro (⟨hxy, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hxy
    · exact hadj
    · exact hadj.symm
  · by_cases hpair : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hxy, hpair⟩

/-- **Weight round-trip cancellation (`41_reduction_rules.tex`, line 51)**:
for `u ≠ v`, `extendedDominationWeight` and `extendedDominationRevWeight` are mutual inverses. -/
@[simp]
theorem extendedDominationWeight_extendedDominationRevWeight [DecidableEq V] (ω : V → ℝ)
    {u v : V} (huv : u ≠ v) :
    extendedDominationWeight (extendedDominationRevWeight ω u v) u v = ω := by
  ext x
  by_cases hx : x = v
  · subst hx; simp [huv]
  · simp [hx]

@[simp]
theorem extendedDominationRevWeight_extendedDominationWeight [DecidableEq V] (ω : V → ℝ)
    {u v : V} (huv : u ≠ v) :
    extendedDominationRevWeight (extendedDominationWeight ω u v) u v = ω := by
  ext x
  by_cases hx : x = v
  · subst hx; simp [huv]
  · simp [hx]

private lemma vertexWeight_extendedDominationRevWeight_of_notMem [DecidableEq V] (ω : V → ℝ)
    (u v : V) {S : Finset V} (hv : v ∉ S) :
    vertexSetWeight (extendedDominationRevWeight ω u v) S = vertexSetWeight ω S :=
  Finset.sum_congr rfl fun _ hx ↦ extendedDominationRevWeight_of_ne ω u v fun hxv ↦ hv (hxv ▸ hx)

private lemma vertexWeight_extendedDominationRevWeight_of_mem [DecidableEq V] (ω : V → ℝ)
    (u v : V) {S : Finset V} (hv : v ∈ S) :
    vertexSetWeight (extendedDominationRevWeight ω u v) S = vertexSetWeight ω S + ω u := by
  have hsplit := add_vertexSetWeight_erase (extendedDominationRevWeight ω u v) hv
  rw [extendedDominationRevWeight_self,
    vertexWeight_extendedDominationRevWeight_of_notMem ω u v (Finset.notMem_erase v S),
    vertexSetWeight_erase ω hv] at hsplit
  linarith

/-- Reconstructing from an independent set `I'` of `extendedDominationRevGraph G u v` yields an
independent set of `G` with weight equal to
`vertexSetWeight (extendedDominationRevWeight ω u v) I'`. -/
theorem isIndepSet_extendedDominationRevReconstruct [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) {I' : Finset V}
    (hI' : (extendedDominationRevGraph G u v).IsIndepSet (I' : Set V)) :
    G.IsIndepSet (extendedDominationRevReconstruct u v I' : Set V) ∧
      vertexSetWeight ω (extendedDominationRevReconstruct u v I') =
        vertexSetWeight (extendedDominationRevWeight ω u v) I' := by
  have hI'G : G.IsIndepSet (I' : Set V) := fun a ha b hb hab hadj ↦
    hI' ha hb hab ((extendedDominationRevGraph_adj G huv a b).mpr (Or.inl hadj))
  by_cases hv : v ∈ I'
  · have hu : u ∉ I' := fun huI ↦
      hI' huI hv huv ((extendedDominationRevGraph_adj G huv u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [extendedDominationRevReconstruct_of_mem u v hv, vertexSetWeight_insert ω hu,
      vertexWeight_extendedDominationRevWeight_of_mem ω u v hv]
    refine ⟨isIndepSet_insert_of_forall_not_adj hI'G hu fun x hx hadj_ux ↦ ?_, by ring⟩
    by_cases hxv : x = v
    · exact hnadj (hxv ▸ hadj_ux)
    · exact hI' hv hx (Ne.symm hxv)
        ((extendedDominationRevGraph_adj G huv v x).mpr (Or.inl (hsub hadj_ux)))
  · rw [extendedDominationRevReconstruct_of_notMem u v hv,
      vertexWeight_extendedDominationRevWeight_of_notMem ω u v hv]
    exact ⟨hI'G, rfl⟩

/-- **Extended Domination Reversed reconstruction (`red:e_dom_rev`, `41_reduction_rules.tex`,
lines 53–60)**:
for distinct non-adjacent `u, v` with `N(u) ⊆ N(v)` and `0 ≤ ω u`, every MWIS `I'` of
`(extendedDominationRevGraph G u v, extendedDominationRevWeight ω u v)` reconstructs via
`extendedDominationRevReconstruct u v I'` to an MWIS of `(G, ω)` of equal weight. -/
theorem isMaxWeightIndepSet_extendedDominationRevReconstruct [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) (hωu : 0 ≤ ω u) {I' : Finset V}
    (hI' : (extendedDominationRevGraph G u v).IsMaxWeightIndepSet
      (extendedDominationRevWeight ω u v) I') :
    G.IsMaxWeightIndepSet ω (extendedDominationRevReconstruct u v I') ∧
      vertexSetWeight ω (extendedDominationRevReconstruct u v I') =
        vertexSetWeight (extendedDominationRevWeight ω u v) I' := by
  obtain ⟨hind, hwt⟩ := isIndepSet_extendedDominationRevReconstruct (ω := ω) huv hnadj hsub
    hI'.isIndepSet
  refine ⟨⟨hind, fun J hJ ↦ ?_⟩, hwt⟩
  rw [hwt]
  by_cases hv : v ∈ J
  · by_cases hu : u ∈ J
    · have hJerase : (extendedDominationRevGraph G u v).IsIndepSet
          ((J.erase u : Finset V) : Set V) := by
        intro a ha b hb hab hadj'
        rcases Finset.mem_erase.mp ha with ⟨hau, haJ⟩
        rcases Finset.mem_erase.mp hb with ⟨hbu, hbJ⟩
        rcases (extendedDominationRevGraph_adj G huv a b).mp hadj' with
          hadj | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hJ haJ hbJ hab hadj
        · exact hau rfl
        · exact hbu rfl
      have hle := hI'.maximum (J.erase u) hJerase
      rw [vertexWeight_extendedDominationRevWeight_of_mem ω u v
          (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        vertexSetWeight_erase ω hu] at hle
      linarith
    · have hJrev : (extendedDominationRevGraph G u v).IsIndepSet (J : Set V) := by
        intro a ha b hb hab hadj'
        rcases (extendedDominationRevGraph_adj G huv a b).mp hadj' with
          hadj | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hJ ha hb hab hadj
        · exact hu ha
        · exact hu hb
      have hle := hI'.maximum J hJrev
      rw [vertexWeight_extendedDominationRevWeight_of_mem ω u v hv] at hle
      linarith
  · have hJrev : (extendedDominationRevGraph G u v).IsIndepSet (J : Set V) := by
      intro a ha b hb hab hadj'
      rcases (extendedDominationRevGraph_adj G huv a b).mp hadj' with
        hadj | ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hJ ha hb hab hadj
      · exact hv hb
      · exact hv ha
    have hle := hI'.maximum J hJrev
    rwa [vertexWeight_extendedDominationRevWeight_of_notMem ω u v hv] at hle

/-- **Extended Domination Reversed offset (`red:e_dom_rev`, `41_reduction_rules.tex`,
lines 53–60)**:
under `u ≠ v`, `¬ G.Adj u v`, `N(u) ⊆ N(v)`, and `0 ≤ ω u`, adding `{s(u, v)}` and setting
`ω'(v) = ω(v) + ω(u)` preserves `maxIndepWeight`. -/
theorem maxIndepWeight_extendedDominationRev [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) (hωu : 0 ≤ ω u) :
    G.maxIndepWeight ω =
      (extendedDominationRevGraph G u v).maxIndepWeight (extendedDominationRevWeight ω u v) := by
  obtain ⟨I', hI', hmax⟩ :=
    (extendedDominationRevGraph G u v).exists_isMaxWeightIndepSet
      (extendedDominationRevWeight ω u v)
  obtain ⟨hrec, hwt⟩ :=
    isMaxWeightIndepSet_extendedDominationRevReconstruct huv hnadj hsub hωu hI'
  rw [← hrec.vertexSetWeight_eq_maxIndepWeight, hwt, hmax]

/-- Exact offset and reconstruction specialized directly to `IsExtendedDominationRevApplicable`
under `HasPositiveWeights ω`. -/
theorem isMaxWeightIndepSet_extendedDominationRev_of_applicable [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    (happ : IsExtendedDominationRevApplicable G ω u v) (hω : HasPositiveWeights ω)
    {I' : Finset V}
    (hI' : (extendedDominationRevGraph G u v).IsMaxWeightIndepSet
      (extendedDominationRevWeight ω u v) I') :
    G.maxIndepWeight ω =
        (extendedDominationRevGraph G u v).maxIndepWeight (extendedDominationRevWeight ω u v) ∧
      G.IsMaxWeightIndepSet ω (extendedDominationRevReconstruct u v I') :=
  ⟨maxIndepWeight_extendedDominationRev happ.1 happ.2.1 happ.2.2.1 (hω.nonneg u),
    (isMaxWeightIndepSet_extendedDominationRevReconstruct happ.1 happ.2.1 happ.2.2.1
      (hω.nonneg u) hI').1⟩

end ExtendedDominationRev

/-! ### 5. Table 1 Neighborhood Removal and Single-Edge Reductions -/

section TableOneReductions

variable {V : Type*}

/-- **Neighborhood Removal existence (`red:neighborhood`, `43_learn_and_reduce.tex`, line 56)**:
if vertex weights are nonnegative and `ω(N(v)) ≤ ω(v)`, then `G` admits an MWIS containing `v`. -/
theorem exists_isMaxWeightIndepSet_mem_of_neighborhoodRemoval [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∈ I := by
  classical
  obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases hvI : v ∈ I
  · exact ⟨I, hI, hvI⟩
  · let Nv := G.externalNeighborFinset {v}
    have hv_not : v ∉ I \ Nv := fun h ↦ hvI (Finset.mem_sdiff.mp h).1
    refine ⟨insert v (I \ Nv),
      ⟨isIndepSet_insert_sdiff_externalNeighbor hI.isIndepSet v, fun J hJ ↦ ?_⟩,
      Finset.mem_insert_self v _⟩
    rw [vertexSetWeight_insert ω hv_not]
    linarith [hI.maximum J hJ, vertexWeight_eq_sdiff_add_inter ω I Nv,
      vertexSetWeight_mono hω (Finset.inter_subset_right (s₁ := I) (s₂ := Nv))]

/-- **Neighborhood Removal offset (`red:neighborhood`, `43_learn_and_reduce.tex`, line 56)**:
when `ω(N(v)) ≤ ω(v)` under nonnegative weights, `α_ω(G) = α_ω(G - N[v]) + ω(v)`. -/
theorem maxIndepWeight_neighborhoodRemoval [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω v) :
    G.maxIndepWeight ω =
      (G.deleteClosedNeighborhood v).maxIndepWeight (ω ∘ Subtype.val) + ω v :=
  maxIndepWeight_eq_deleteClosedNeighborhood_add_of_exists_mem
    (exists_isMaxWeightIndepSet_mem_of_neighborhoodRemoval hω hle)

/-- **Neighborhood Removal reconstruction (`red:neighborhood`, `43_learn_and_reduce.tex`,
line 56)**:
every MWIS `I'` of `G - N[v]` reconstructs via `reconstructIncludeVertex v I'` to an MWIS of
`G`. -/
theorem isMaxWeightIndepSet_neighborhoodRemoval [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) ≤ ω v)
    {I' : Finset {x : V // x ∉ G.closedNeighborSet v}}
    (hI' : (G.deleteClosedNeighborhood v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeVertex v I') :=
  isMaxWeightIndepSet_reconstructIncludeVertex_of_exists_mem
    (exists_isMaxWeightIndepSet_mem_of_neighborhoodRemoval hω hle) hI'

/-- **Basic Single Edge existence (`red:bse`, `43_learn_and_reduce.tex`, line 70)**:
if `G.Adj u v`, weights are nonnegative, and `ω(N(u) \ N(v)) ≤ ω(u)`, then `G` admits an MWIS
omitting `v`. -/
theorem exists_isMaxWeightIndepSet_notMem_of_basicSingleEdge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hadj : G.Adj u v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {u} \ G.externalNeighborFinset {v}) ≤ ω u) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∉ I := by
  obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases hvI : v ∈ I
  · let Nu := G.externalNeighborFinset {u}
    let Nv := G.externalNeighborFinset {v}
    have huv : u ≠ v := G.ne_of_adj hadj
    have hu_not : u ∉ I \ Nu := fun h ↦
      hI.isIndepSet (Finset.mem_sdiff.mp h).1 hvI huv hadj
    have hv_not : v ∉ insert u (I \ Nu) := by
      simp [Nu, huv.symm, hadj]
    have hinter_sub : I ∩ Nu ⊆ Nu \ Nv := fun w hw ↦ by
      rcases Finset.mem_inter.mp hw with ⟨hwI, hwNu⟩
      refine Finset.mem_sdiff.mpr ⟨hwNu, fun hwNv ↦ ?_⟩
      obtain ⟨_, z, hz, hadj_zw⟩ := G.mem_externalNeighborFinset_iff.mp hwNv
      rw [Finset.mem_singleton] at hz
      exact hI.isIndepSet hvI hwI (G.ne_of_adj (hz ▸ hadj_zw)) (hz ▸ hadj_zw)
    refine ⟨insert u (I \ Nu),
      ⟨isIndepSet_insert_sdiff_externalNeighbor hI.isIndepSet u, fun J hJ ↦ ?_⟩, hv_not⟩
    rw [vertexSetWeight_insert ω hu_not]
    linarith [hI.maximum J hJ, vertexWeight_eq_sdiff_add_inter ω I Nu,
      vertexSetWeight_mono hω hinter_sub]
  · exact ⟨I, hI, hvI⟩

/-- **Basic Single Edge offset (`red:bse`, `43_learn_and_reduce.tex`, line 70)**:
excluding `v` when `G.Adj u v` and `ω(N(u) \ N(v)) ≤ ω(u)` preserves `maxIndepWeight`. -/
theorem maxIndepWeight_basicSingleEdge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} [Fintype {x : V // x ≠ v}] (hadj : G.Adj u v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {u} \ G.externalNeighborFinset {v}) ≤ ω u) :
    G.maxIndepWeight ω = (G.deleteVertex v).maxIndepWeight (ω ∘ Subtype.val) :=
  maxIndepWeight_eq_deleteVertex_of_exists_notMem
    (exists_isMaxWeightIndepSet_notMem_of_basicSingleEdge hadj hω hle)

/-- **Basic Single Edge reconstruction (`red:bse`, `43_learn_and_reduce.tex`, line 70)**:
every MWIS `I'` of `G - v` lifts via `liftDeleteVertex I'` to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_basicSingleEdge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hadj : G.Adj u v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {u} \ G.externalNeighborFinset {v}) ≤ ω u)
    {I' : Finset {x : V // x ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (liftDeleteVertex I') :=
  isMaxWeightIndepSet_liftDeleteVertex_of_exists_notMem
    (exists_isMaxWeightIndepSet_notMem_of_basicSingleEdge hadj hω hle) hI'

/-- **Extended Single Edge existence (`red:ese`, `43_learn_and_reduce.tex`, line 72;
`42_gnn_training.tex`, line 43)**:
if `G.Adj u v`, weights are nonnegative, and `ω(N(v)) - ω(u) ≤ ω(v)`, then `G` admits an MWIS
disjoint from `N(u) ∩ N(v)`. -/
theorem exists_isMaxWeightIndepSet_disjoint_of_extendedSingleEdge [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hadj : G.Adj u v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) - ω u ≤ ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧
      ∀ w ∈ I, w ∉ G.neighborSet u ∩ G.neighborSet v := by
  classical
  obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases hdisj : ∀ w ∈ I, w ∉ G.neighborSet u ∩ G.neighborSet v
  · exact ⟨I, hI, hdisj⟩
  · push Not at hdisj
    obtain ⟨w₀, hw₀I, hadj_uw₀, hadj_vw₀⟩ := hdisj
    have huI : u ∉ I := fun hu ↦ hI.isIndepSet hu hw₀I (G.ne_of_adj hadj_uw₀) hadj_uw₀
    have hvI : v ∉ I := fun hv ↦ hI.isIndepSet hv hw₀I (G.ne_of_adj hadj_vw₀) hadj_vw₀
    let Nv := G.externalNeighborFinset {v}
    have huNv : u ∈ Nv := by simp [Nv, hadj.symm]
    have hv_not : v ∉ I \ Nv := fun h ↦ hvI (Finset.mem_sdiff.mp h).1
    have hinter_le : vertexSetWeight ω (I ∩ Nv) ≤ vertexSetWeight ω Nv - ω u := by
      have hsub : I ∩ Nv ⊆ Nv.erase u := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxu ↦ huI (hxu ▸ (Finset.mem_inter.mp hx).1),
          (Finset.mem_inter.mp hx).2⟩
      simpa [vertexSetWeight_erase ω huNv] using vertexSetWeight_mono hω hsub
    refine ⟨insert v (I \ Nv),
      ⟨isIndepSet_insert_sdiff_externalNeighbor hI.isIndepSet v, fun J hJ ↦ ?_⟩, ?_⟩
    · rw [vertexSetWeight_insert ω hv_not]
      linarith [hI.maximum J hJ, vertexWeight_eq_sdiff_add_inter ω I Nv]
    · intro x hx hx_inter
      rcases Finset.mem_insert.mp hx with rfl | hx_diff
      · exact G.loopless.irrefl x hx_inter.2
      · have hadj_vx : G.Adj v x := hx_inter.2
        exact (Finset.mem_sdiff.mp hx_diff).2 (G.mem_externalNeighborFinset_iff.mpr
          ⟨Finset.notMem_singleton.mpr (G.ne_of_adj hadj_vx).symm,
            v, Finset.mem_singleton_self v, hadj_vx⟩)

/-- **Extended Single Edge offset (`red:ese`, `43_learn_and_reduce.tex`, line 72)**:
excluding `N(u) ∩ N(v)` when `G.Adj u v` and `ω(N(v)) - ω(u) ≤ ω(v)` preserves
`maxIndepWeight`. -/
theorem maxIndepWeight_extendedSingleEdge [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    [Fintype {x : V // x ∉ G.neighborSet u ∩ G.neighborSet v}] (hadj : G.Adj u v)
    (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) - ω u ≤ ω v) :
    G.maxIndepWeight ω =
      (G.induceCompl (G.neighborSet u ∩ G.neighborSet v)).maxIndepWeight (ω ∘ Subtype.val) :=
  maxIndepWeight_eq_deleteVertices_of_exists_disjoint
    (exists_isMaxWeightIndepSet_disjoint_of_extendedSingleEdge hadj hω hle)

/-- **Extended Single Edge reconstruction (`red:ese`, `43_learn_and_reduce.tex`, line 72)**:
every MWIS `I'` of `G - (N(u) ∩ N(v))` lifts via `liftDeleteVertices I'` to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_extendedSingleEdge [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} (hadj : G.Adj u v) (hω : ∀ x, 0 ≤ ω x)
    (hle : vertexSetWeight ω (G.externalNeighborFinset {v}) - ω u ≤ ω v)
    {I' : Finset {x : V // x ∉ G.neighborSet u ∩ G.neighborSet v}}
    (hI' : (G.induceCompl (G.neighborSet u ∩ G.neighborSet v)).IsMaxWeightIndepSet
      (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (liftDeleteVertices I') :=
  isMaxWeightIndepSet_liftDeleteVertices_of_exists_disjoint
    (exists_isMaxWeightIndepSet_disjoint_of_extendedSingleEdge hadj hω hle) hI'

end TableOneReductions

/-! ### 6. Concrete Non-Degenerate 4-Vertex Witness -/

section Witness

/-- Strictly positive vertex weights `![3, 5, 3, 6]` on the 4-vertex paw graph
`SimpleGraph.pawSimplicialGraph`, jointly witnessing Extended Domination (`red:e_dom`), Extended
Domination Reversed (`red:e_dom_rev`), and Extended Single Edge (`red:ese`). -/
def pawDomWeight : Fin 4 → ℝ :=
  ![3, 5, 3, 6]

lemma pawDomWeight_def : pawDomWeight = ![3, 5, 3, 6] := by
  rfl

/-- Joint non-vacuity witness on `(pawSimplicialGraph, pawDomWeight)` verifying
`HasPositiveWeights`, `extendedDomination` at `(0, 1)`, `IsExtendedDominationRevApplicable` on the
reduced instance at `(0, 1)`, and `extendedSingleEdge` at `(1, 0)` with non-empty excluded common
neighborhood `{2}`. -/
theorem pawDom_reduction_witness :
    HasPositiveWeights pawDomWeight ∧
      pawSimplicialGraph.Adj 0 1 ∧
      pawSimplicialGraph.closedNeighborSet 0 ⊆ pawSimplicialGraph.closedNeighborSet 1 ∧
      pawDomWeight 0 < pawDomWeight 1 ∧
      IsExtendedDominationRevApplicable (extendedDominationGraph pawSimplicialGraph 0 1)
        (extendedDominationWeight pawDomWeight 0 1) 0 1 ∧
      ((2 : Fin 4) ∈ pawSimplicialGraph.neighborSet 1 ∩ pawSimplicialGraph.neighborSet 0) ∧
      vertexSetWeight pawDomWeight (pawSimplicialGraph.externalNeighborFinset {0}) -
          pawDomWeight 1 ≤ pawDomWeight 0 := by
  have hpos : HasPositiveWeights pawDomWeight := by
    rw [hasPositiveWeights_iff]
    intro i; fin_cases i <;> simp [pawDomWeight_def]
  have hadj01 : pawSimplicialGraph.Adj 0 1 := by decide
  have hsub01 : pawSimplicialGraph.closedNeighborSet 0 ⊆
      pawSimplicialGraph.closedNeighborSet 1 := by
    intro x hx
    rw [mem_closedNeighborSet] at hx ⊢
    fin_cases x <;> simp_all [pawSimplicialGraph_adj]
  have hlt01 : pawDomWeight 0 < pawDomWeight 1 := by
    simp [pawDomWeight_def]; norm_num
  have happ_rev : IsExtendedDominationRevApplicable
      (extendedDominationGraph pawSimplicialGraph 0 1)
      (extendedDominationWeight pawDomWeight 0 1) 0 1 := by
    rw [isExtendedDominationRevApplicable_iff]
    refine ⟨by decide, by simp, neighborSet_subset_extendedDominationGraph hsub01, ?_⟩
    have hN1 : (extendedDominationGraph pawSimplicialGraph 0 1).externalNeighborFinset {1} =
        ({2, 3} : Finset (Fin 4)) := by
      ext x; fin_cases x <;> simp [extendedDominationGraph_adj, pawSimplicialGraph_adj]
    rw [hN1]
    simp [vertexSetWeight_def, extendedDominationWeight_def, pawDomWeight_def]
    norm_num
  have hmem2 : (2 : Fin 4) ∈
      pawSimplicialGraph.neighborSet 1 ∩ pawSimplicialGraph.neighborSet 0 := by
    simp [mem_neighborSet, pawSimplicialGraph_adj]
  have hese : vertexSetWeight pawDomWeight (pawSimplicialGraph.externalNeighborFinset {0}) -
      pawDomWeight 1 ≤ pawDomWeight 0 := by
    have hN0 : pawSimplicialGraph.externalNeighborFinset {0} = ({1, 2} : Finset (Fin 4)) := by
      ext x; fin_cases x <;> simp [pawSimplicialGraph_adj]
    rw [hN0]
    simp [vertexSetWeight_def, pawDomWeight_def]
  exact ⟨hpos, hadj01, hsub01, hlt01, happ_rev, hmem2, hese⟩

end Witness

end Papers.arxiv_2412_14198
