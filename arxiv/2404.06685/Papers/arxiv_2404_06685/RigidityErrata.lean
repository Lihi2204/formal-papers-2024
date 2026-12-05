module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Fan, Xiaofeng Gu, Huiqiu Lin,
   "Spectral expansion properties of pseudorandom bipartite graphs", arXiv:2404.06685 (v1),
   https://arxiv.org/abs/2404.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06685.Defs
public import PaperLib.Combinatorics.Rigidity.PlanarRigidPacking

/-!
# Formalization Notes and Repair for Lemma 3.1 of `arXiv:2404.06685v1`

This module formalizes the literal partition criterion claimed as Lemma 3.1 in Fan--Gu--Lin
(`arXiv:2404.06685v1`), proves that it is false even for
$k = 1$ via a $12$-vertex connected cyclic clique ring of four $K_4$ cliques sharing four hub
vertices, and records the repaired Lovász--Yemini / Nash--Williams covering criterion used
downstream.

## Main declarations

- **Literal Lemma 3.1 partition criterion**:
  `Papers.arxiv_2404_06685.trivialParts`, `Papers.arxiv_2404_06685.nontrivialParts`,
  `Papers.arxiv_2404_06685.deletedCrossingEdges`,
  `Papers.arxiv_2404_06685.trivialNeighborCount`,
  `Papers.arxiv_2404_06685.GuRigidPackingCondition`, with `_def`, `@[simp]` lemmas, and
  `deletedCrossingEdges_card_eq_induce`.
- **12-vertex counterexample**:
  `Papers.arxiv_2404_06685.ceClique`, `Papers.arxiv_2404_06685.counterexampleGraph12`,
  `Papers.arxiv_2404_06685.counterexampleGraph12_connected`,
  `Papers.arxiv_2404_06685.not_counterexampleGraph12_hasSpanningRigidPacking_one`,
  `Papers.arxiv_2404_06685.counterexampleGraph12_satisfies_gu_condition`.
- **Formal refutation and sharp repair**:
  `Papers.arxiv_2404_06685.lemma_three_one_false`,
  `Papers.arxiv_2404_06685.card_edgeFinset_sdiff_biUnion_edgeFinsetOn`,
  `Papers.arxiv_2404_06685.repaired_covering_packing_criterion`.

## Source correspondence

- `main.tex`, Lemma 3.1 (`\label{lem::3.1}`, lines 402--406):
  formalized literally as `GuRigidPackingCondition` and refuted by `lemma_three_one_false`.
- Sharp replacement for Section 2.4 / Section 3.4: `repaired_covering_packing_criterion`
  (via `SimpleGraph.hasSpanningRigidPacking_of_forall_covering`).

## Formalization Notes

Lemma 3.1 (`\label{lem::3.1}`, citing Gu 2018) asserts that a graph $G$ contains $k$
edge-disjoint spanning $2$-rigid subgraphs whenever every $Z \subseteq V(G)$ and every
partition $\pi$ of $V(G - Z)$ with $n_0$ trivial parts and $n_0'$ nontrivial parts satisfies
$e_{G - Z}(\pi) \ge k(3 - |Z|)n_0' + 2 k n_0 - 3 k - n_Z(\pi)$. The $12$-vertex connected ring
of four $K_4$ cliques (`counterexampleGraph12`) satisfies this inequality for all $Z \subseteq V$
and all partitions $\pi$ of $V \setminus Z$ at $k = 1$, yet has generic $2$-rigidity rank at
most $20 < 21 = 2 \cdot 12 - 3$ and therefore is not generically $2$-rigid.
-/

public section

namespace Papers.arxiv_2404_06685

open SimpleGraph Finset

section GuCondition

/-- The trivial (singleton) parts of a finite set partition `π`. -/
def trivialParts {V : Type*} [DecidableEq V] {S : Finset V} (π : Finpartition S) :
    Finset (Finset V) := π.parts.filter fun P ↦ P.card = 1

/-- Definitional expansion of `trivialParts`. -/
theorem trivialParts_def {V : Type*} [DecidableEq V] {S : Finset V} (π : Finpartition S) :
    trivialParts π = π.parts.filter fun P ↦ P.card = 1 := by unfold trivialParts; rfl

@[simp]
theorem mem_trivialParts_iff {V : Type*} [DecidableEq V] {S : Finset V}
    {π : Finpartition S} {P : Finset V} : P ∈ trivialParts π ↔ P ∈ π.parts ∧ P.card = 1 := by
  simp only [trivialParts_def, Finset.mem_filter]

/-- The nontrivial parts (of size at least $2$) of a finite set partition `π`. -/
def nontrivialParts {V : Type*} [DecidableEq V] {S : Finset V} (π : Finpartition S) :
    Finset (Finset V) := π.parts.filter fun P ↦ 2 ≤ P.card

/-- Definitional expansion of `nontrivialParts`. -/
theorem nontrivialParts_def {V : Type*} [DecidableEq V] {S : Finset V} (π : Finpartition S) :
    nontrivialParts π = π.parts.filter fun P ↦ 2 ≤ P.card := by unfold nontrivialParts; rfl

@[simp]
theorem mem_nontrivialParts_iff {V : Type*} [DecidableEq V] {S : Finset V}
    {π : Finpartition S} {P : Finset V} : P ∈ nontrivialParts π ↔ P ∈ π.parts ∧ 2 ≤ P.card := by
  simp only [nontrivialParts_def, Finset.mem_filter]

/-- The finset of edges of `G - Z` whose endpoints lie in distinct parts of `π`. -/
def deletedCrossingEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Finset V) (π : Finpartition (Finset.univ \ Z)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (∀ v ∈ e, v ∉ Z) ∧ ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P

/-- Definitional expansion of `deletedCrossingEdges`. -/
theorem deletedCrossingEdges_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Finset V) (π : Finpartition (Finset.univ \ Z)) :
    deletedCrossingEdges G Z π =
      G.edgeFinset.filter fun e ↦ (∀ v ∈ e, v ∉ Z) ∧ ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P := by
  unfold deletedCrossingEdges; rfl

@[simp]
theorem mem_deletedCrossingEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Z : Finset V}
    {π : Finpartition (Finset.univ \ Z)} {e : Sym2 V} :
    e ∈ deletedCrossingEdges G Z π ↔
      e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∉ Z) ∧ ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P := by
  simp only [deletedCrossingEdges_def, Finset.mem_filter, mem_edgeFinset]

/-- Displayed-pair membership characterization for `deletedCrossingEdges`. -/
theorem sym2_mem_deletedCrossingEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Z : Finset V}
    {π : Finpartition (Finset.univ \ Z)} {u v : V} :
    s(u, v) ∈ deletedCrossingEdges G Z π ↔
      G.Adj u v ∧ u ∉ Z ∧ v ∉ Z ∧ ∀ P ∈ π.parts, ¬ (u ∈ P ∧ v ∈ P) := by
  rw [mem_deletedCrossingEdges_iff, mem_edgeSet]
  refine and_congr Iff.rfl ⟨fun ⟨hZ, hP⟩ ↦ ?_, fun ⟨huZ, hvZ, hP⟩ ↦ ?_⟩
  · exact ⟨hZ u (Sym2.mem_mk_left u v), hZ v (Sym2.mem_mk_right u v), fun P hPm ⟨hu, hv⟩ ↦
      hP P hPm fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ hu) (· ▸ hv)⟩
  · exact ⟨fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ huZ) (· ▸ hvZ), fun P hPm hsub ↦
      hP P hPm ⟨hsub u (Sym2.mem_mk_left u v), hsub v (Sym2.mem_mk_right u v)⟩⟩

/-- The cardinality of `deletedCrossingEdges G Z π` equals the number of crossing edges of `π`
inside the induced subgraph `G[V \ Z]`. -/
theorem deletedCrossingEdges_card_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V)
    (π : Finpartition (Finset.univ \ Z)) :
    (deletedCrossingEdges G Z π).card =
      ((G.induce ((Finset.univ \ Z : Finset V) : Set V)).edgeFinset.filter fun e ↦
        ∀ P ∈ π.parts, ¬ ∀ v : ↥((Finset.univ \ Z : Finset V) : Set V),
          v ∈ e → (v : V) ∈ P).card := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_
  · intro e he; induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, induce_adj] at he
      rw [Sym2.map_mk, sym2_mem_deletedCrossingEdges_iff]
      exact ⟨he.1, (Finset.mem_sdiff.mp x.2).2, (Finset.mem_sdiff.mp y.2).2,
        fun P hP ⟨hxP, hyP⟩ ↦ he.2 P hP fun v hv ↦
          (Sym2.mem_iff.mp hv).elim (· ▸ hxP) (· ▸ hyP)⟩
  · intro e he; induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, huZ, hvZ, hP⟩ := sym2_mem_deletedCrossingEdges_iff.mp he
      let S : Set V := ((Finset.univ \ Z : Finset V) : Set V)
      have hu : u ∈ S := Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huZ⟩)
      have hv : v ∈ S := Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvZ⟩)
      refine ⟨s((⟨u, hu⟩ : S), ⟨v, hv⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, induce_adj]
      exact ⟨huv, fun P hPm hsub ↦ hP P hPm
        ⟨hsub ⟨u, hu⟩ (Sym2.mem_mk_left _ _), hsub ⟨v, hv⟩ (Sym2.mem_mk_right _ _)⟩⟩

/-- The total number of edges $n_Z(\pi)$ between trivial parts of `π` and vertices of `Z`. -/
def trivialNeighborCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Finset V) (π : Finpartition (Finset.univ \ Z)) : ℕ :=
  ∑ P ∈ trivialParts π, ∑ v ∈ P, (Z.filter (G.Adj v ·)).card

/-- Definitional expansion of `trivialNeighborCount`. -/
theorem trivialNeighborCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Finset V) (π : Finpartition (Finset.univ \ Z)) :
    trivialNeighborCount G Z π =
      ∑ P ∈ π.parts.filter (fun P ↦ P.card = 1), ∑ v ∈ P, (Z.filter (G.Adj v ·)).card := by
  unfold trivialNeighborCount trivialParts; rfl

/-- Gu's partition inequality for a finite simple graph `G` and parameter `k`:
for every subset $Z \subseteq V(G)$ and every partition $\pi$ of $V(G - Z)$,
$e_{G - Z}(\pi) \ge k(3 - |Z|)n_0' + 2 k n_0 - 3 k - n_Z(\pi)$. -/
def GuRigidPackingCondition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ (Z : Finset V) (π : Finpartition (Finset.univ \ Z)),
    (k : ℤ) * (3 - (Z.card : ℤ)) * ((nontrivialParts π).card : ℤ) +
        2 * (k : ℤ) * ((trivialParts π).card : ℤ) - 3 * (k : ℤ) -
        (trivialNeighborCount G Z π : ℤ) ≤ ((deletedCrossingEdges G Z π).card : ℤ)

/-- Definitional expansion of `GuRigidPackingCondition`. -/
theorem guRigidPackingCondition_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    GuRigidPackingCondition G k = ∀ (Z : Finset V) (π : Finpartition (Finset.univ \ Z)),
      (k : ℤ) * (3 - (Z.card : ℤ)) * ((nontrivialParts π).card : ℤ) +
          2 * (k : ℤ) * ((trivialParts π).card : ℤ) - 3 * (k : ℤ) -
          (trivialNeighborCount G Z π : ℤ) ≤ ((deletedCrossingEdges G Z π).card : ℤ) := by
  unfold GuRigidPackingCondition; rfl

/-- Characterization of `GuRigidPackingCondition`. -/
@[simp]
theorem guRigidPackingCondition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    GuRigidPackingCondition G k ↔ ∀ (Z : Finset V) (π : Finpartition (Finset.univ \ Z)),
      (k : ℤ) * (3 - (Z.card : ℤ)) * ((nontrivialParts π).card : ℤ) +
          2 * (k : ℤ) * ((trivialParts π).card : ℤ) - 3 * (k : ℤ) -
          (trivialNeighborCount G Z π : ℤ) ≤ ((deletedCrossingEdges G Z π).card : ℤ) := by
  rw [guRigidPackingCondition_def]

end GuCondition

section CounterexampleGraph

/-- The $i$-th $K_4$ clique ($i \in \mathrm{Fin}\ 4$) in the $12$-vertex cyclic clique ring:
`0 ↦ {0, 1, 4, 5}`, `1 ↦ {1, 2, 6, 7}`, `2 ↦ {2, 3, 8, 9}`, `3 ↦ {3, 0, 10, 11}`. -/
def ceClique : Fin 4 → Finset (Fin 12)
  | 0 => {0, 1, 4, 5} | 1 => {1, 2, 6, 7} | 2 => {2, 3, 8, 9} | 3 => {3, 0, 10, 11}

/-- The $12$-vertex counterexample graph consisting of four $K_4$ cliques arranged in a $C_4$
ring around the hub vertices `{0, 1, 2, 3}` with disjoint non-hub pairs `{4, 5}`, `{6, 7}`,
`{8, 9}`, `{10, 11}`. -/
def counterexampleGraph12 : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 4, u ∈ ceClique i ∧ v ∈ ceClique i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `counterexampleGraph12`. -/
instance instDecidableRelCounterexampleGraph12Adj : DecidableRel counterexampleGraph12.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ∃ i : Fin 4, u ∈ ceClique i ∧ v ∈ ceClique i)
    (by unfold counterexampleGraph12; rfl)

/-- Adjacency characterization for `counterexampleGraph12`. -/
theorem counterexampleGraph12_adj_iff (u v : Fin 12) :
    counterexampleGraph12.Adj u v ↔ u ≠ v ∧ ∃ i : Fin 4, u ∈ ceClique i ∧ v ∈ ceClique i := by
  unfold counterexampleGraph12; rfl

private lemma ceClique_card (i : Fin 4) : (ceClique i).card = 4 := by revert i; decide
private lemma ceClique_injective : Function.Injective ceClique := by decide
private lemma ceClique_inter_card_le_one {i j : Fin 4} (hij : i ≠ j) :
    (ceClique i ∩ ceClique j).card ≤ 1 := by revert i j hij; decide
private lemma degree_counterexampleGraph12 (v : Fin 12) :
    counterexampleGraph12.degree v = if v.val < 4 then 6 else 3 := by revert v; decide

/-- The $12$-vertex ring of four $K_4$ cliques is connected. -/
theorem counterexampleGraph12_connected : counterexampleGraph12.Connected := by
  have hstep : ∀ v : Fin 12, v = 0 ∨ counterexampleGraph12.Adj 0 v ∨
      (counterexampleGraph12.Adj 0 1 ∧ counterexampleGraph12.Adj 1 v) ∨
      (counterexampleGraph12.Adj 0 3 ∧ counterexampleGraph12.Adj 3 v) := by decide
  have h0 : ∀ v : Fin 12, counterexampleGraph12.Reachable 0 v := fun v ↦ by
    rcases hstep v with rfl | h0v | ⟨h01, h1v⟩ | ⟨h03, h3v⟩
    · exact Reachable.refl 0
    · exact h0v.reachable
    · exact h01.reachable.trans h1v.reachable
    · exact h03.reachable.trans h3v.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The four $K_4$ cliques form a planar rigid covering of `Fin 12` whose covering bound yields
generic $2$-rigidity rank at most $20 < 21$, so `counterexampleGraph12` has no spanning
$2$-rigid $1$-packing. -/
theorem not_counterexampleGraph12_hasSpanningRigidPacking_one :
    ¬ counterexampleGraph12.HasSpanningRigidPacking 1 := by
  intro hpack
  have hrk_eq := (SimpleGraph.isRigidGraph_iff_rigidityRank
    (by decide : 2 ≤ Fintype.card (Fin 12))).mp
    (SimpleGraph.hasSpanningRigidPacking_one_iff.mp hpack)
  let 𝒞 : Finset (Finset (Fin 12)) := Finset.univ.image ceClique
  have h𝒞_card : ∀ S ∈ 𝒞, 2 ≤ S.card := fun S hS ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS; rw [ceClique_card i]; decide
  have hcov := SimpleGraph.rigidityRank_two_le_sum_covering
    counterexampleGraph12 (Set.Subset.refl _) h𝒞_card
  have hsum_eq : ∑ S ∈ 𝒞, (2 * S.card - 3) = 20 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ ceClique_injective h)]
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 2 * (ceClique i).card - 3 = 5 :=
      fun i _ ↦ by rw [ceClique_card i]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; decide
  have hempty :
      counterexampleGraph12.edgeSet \ ⋃ S ∈ 𝒞, {e : Sym2 (Fin 12) | ∀ v ∈ e, v ∈ S} = ∅ := by
    ext e; simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro he; induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeSet, counterexampleGraph12_adj_iff] at he; obtain ⟨i, hu, hv⟩ := he.2
      exact ⟨ceClique i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
        fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ hu) (· ▸ hv)⟩
  rw [hsum_eq, hempty, Set.ncard_empty] at hcov
  rw [← SimpleGraph.rigidityMatroid_ground counterexampleGraph12 2, Matroid.rk_ground,
    ← SimpleGraph.rigidityRank_def] at hcov
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [Fintype.card_fin, hch] at hrk_eq; omega

end CounterexampleGraph

section GuConditionProof

private def ceHubs : Finset (Fin 12) := Finset.univ.filter fun v : Fin 12 ↦ v.val < 4
private def ceLeaves : Finset (Fin 12) := Finset.univ.filter fun v : Fin 12 ↦ 4 ≤ v.val
private def ceHubA (i : Fin 4) : Fin 12 := i.castAdd 8
private def ceHubB (i : Fin 4) : Fin 12 := (i + 1).castAdd 8
private def ceLeafA (i : Fin 4) : Fin 12 := ⟨2 * i.val + 4, by omega⟩
private def ceLeafB (i : Fin 4) : Fin 12 := ⟨2 * i.val + 5, by omega⟩

private lemma ceHubs_disjoint_ceLeaves : Disjoint ceHubs ceLeaves := by decide
private lemma ceHubs_union_ceLeaves : ceHubs ∪ ceLeaves = Finset.univ := by decide
private lemma ceHubs_eq_set : ceHubs = {0, 1, 2, 3} := by decide
private lemma ceClique_props (i : Fin 4) :
    ceClique i ∩ ceHubs = {ceHubA i, ceHubB i} ∧
      ceClique i ∩ ceLeaves = {ceLeafA i, ceLeafB i} ∧
      ceHubA i ≠ ceHubB i ∧ ceLeafA i ≠ ceLeafB i ∧
      ceHubA (i + 1) = ceHubB i ∧ ceHubB (i - 1) = ceHubA i := by revert i; decide
private lemma ceLeaf_partition (v : Fin 12) (hv : v ∈ ceLeaves) :
    ∃ i : Fin 4, v = ceLeafA i ∨ v = ceLeafB i := by revert v hv; decide
private lemma ceHub_mem_or (v : Fin 12) (hv : v ∈ ceHubs) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by revert v hv; decide
private lemma ceClique_count_vertex (v : Fin 12) :
    (Finset.univ.filter fun i : Fin 4 ↦ v ∈ ceClique i).card =
      if v.val < 4 then 2 else 1 := by revert v; decide

private lemma sum_ceClique_inter_card (S : Finset (Fin 12)) :
    ∑ i : Fin 4, (ceClique i ∩ S).card = ∑ v ∈ S, (if v.val < 4 then 2 else 1) := by
  have h1 : ∀ i : Fin 4, (ceClique i ∩ S).card = ∑ v ∈ S, if v ∈ ceClique i then 1 else 0 :=
    fun i ↦ by rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun i _ ↦ h1 i), Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.card_filter, ceClique_count_vertex v]

private lemma sum_ceClique_hubs (A : Finset (Fin 12)) :
    ∑ i : Fin 4, (ceClique i ∩ (A ∩ ceHubs)).card = 2 * (A ∩ ceHubs).card := by
  rw [sum_ceClique_inter_card]
  have ht : ∀ v ∈ A ∩ ceHubs, (if v.val < 4 then 2 else 1) = 2 := fun v hv ↦ by
    simp [(Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2]
  rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_ceClique_leaves (A : Finset (Fin 12)) :
    ∑ i : Fin 4, (ceClique i ∩ (A ∩ ceLeaves)).card = (A ∩ ceLeaves).card := by
  rw [sum_ceClique_inter_card]
  have ht : ∀ v ∈ A ∩ ceLeaves, (if v.val < 4 then 2 else 1) = 1 := fun v hv ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    simp [show ¬ v.val < 4 by omega]
  rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_one]

private lemma card_inter_ceHubs_add_ceLeaves (A : Finset (Fin 12)) :
    (A ∩ ceHubs).card + (A ∩ ceLeaves).card = A.card := by
  rw [← Finset.card_union_of_disjoint
      (ceHubs_disjoint_ceLeaves.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, ceHubs_union_ceLeaves, Finset.inter_univ]

private lemma card_ceClique_inter_split (i : Fin 4) (S : Finset (Fin 12)) :
    (ceClique i ∩ (S ∩ ceHubs)).card + (ceClique i ∩ (S ∩ ceLeaves)).card =
      (ceClique i ∩ S).card := by
  have hd : Disjoint (ceClique i ∩ (S ∩ ceHubs)) (ceClique i ∩ (S ∩ ceLeaves)) :=
    (ceHubs_disjoint_ceLeaves.mono Finset.inter_subset_right Finset.inter_subset_right).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hu : (ceClique i ∩ (S ∩ ceHubs)) ∪ (ceClique i ∩ (S ∩ ceLeaves)) = ceClique i ∩ S := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter]
    rcases Finset.mem_union.mp (ceHubs_union_ceLeaves ▸ Finset.mem_univ v) with h1 | h2 <;> tauto
  rw [← hu, Finset.card_union_of_disjoint hd]

private lemma ceClique_triple_sum {A B C : Finset (Fin 12)} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hun : A ∪ B ∪ C = Finset.univ) (i : Fin 4) :
    (ceClique i ∩ A).card + (ceClique i ∩ B).card + (ceClique i ∩ C).card = 4 := by
  have hd1 : Disjoint (ceClique i ∩ A) (ceClique i ∩ B) :=
    hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint (ceClique i ∩ A ∪ ceClique i ∩ B) (ceClique i ∩ C) :=
    Finset.disjoint_union_left.mpr ⟨hAC.mono Finset.inter_subset_right Finset.inter_subset_right,
      hBC.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hu : (ceClique i ∩ A) ∪ (ceClique i ∩ B) ∪ (ceClique i ∩ C) = ceClique i := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hun,
      Finset.inter_univ]
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
    ceClique_card i]

private lemma ce_bipartiteEdgeCount_eq {A B : Finset (Fin 12)} (hdisj : Disjoint A B) :
    counterexampleGraph12.bipartiteEdgeCount A B =
      ∑ i : Fin 4, (ceClique i ∩ A).card * (ceClique i ∩ B).card := by
  rw [SimpleGraph.bipartiteEdgeCount_def]
  let S : Fin 4 → Finset (Fin 12 × Fin 12) := fun i ↦ (ceClique i ∩ A) ×ˢ (ceClique i ∩ B)
  have hpw : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ by
      simp only [S, Finset.mem_product, Finset.mem_inter] at hpi hpj
      have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hpi.1.2 (heq ▸ hpi.2.2)
      have hsub : ({p.1, p.2} : Finset (Fin 12)) ⊆ ceClique i ∩ ceClique j := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨hpi.1.1, hpj.1.1⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hpi.2.1, hpj.2.1⟩
      have h2 : 2 ≤ (ceClique i ∩ ceClique j).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      have := ceClique_inter_card_le_one hij; omega
  have hunion : (Finset.univ : Finset (Fin 4)).biUnion S =
      (A ×ˢ B).filter fun p ↦ counterexampleGraph12.Adj p.1 p.2 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_product,
      Finset.mem_inter, Finset.mem_filter, counterexampleGraph12_adj_iff]
    exact ⟨fun ⟨i, ⟨hi1, hA⟩, ⟨hi2, hB⟩⟩ ↦
        ⟨⟨hA, hB⟩, fun heq ↦ Finset.disjoint_left.mp hdisj hA (heq ▸ hB), i, hi1, hi2⟩,
      fun ⟨⟨hA, hB⟩, _, i, hi1, hi2⟩ ↦ ⟨i, ⟨hi1, hA⟩, ⟨hi2, hB⟩⟩⟩
  rw [← hunion, Finset.card_biUnion hpw]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_product _ _

private lemma ce_card_edgeFinsetOn_eq (T : Finset (Fin 12)) :
    (counterexampleGraph12.edgeFinsetOn T).card =
      ∑ i : Fin 4, (ceClique i ∩ T).card.choose 2 := by
  let E : Fin 4 → Finset (Sym2 (Fin 12)) :=
    fun i ↦ counterexampleGraph12.edgeFinsetOn (ceClique i ∩ T)
  have hpw : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint E := by
    intro i _ j _ hij; apply SimpleGraph.disjoint_edgeFinsetOn_of_card_inter_le_one
    exact (Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2.1⟩).trans
      (ceClique_inter_card_le_one hij)
  have hunion :
      (Finset.univ : Finset (Fin 4)).biUnion E = counterexampleGraph12.edgeFinsetOn T := by
    ext e; induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E, edgeFinsetOn_mk_mem,
        Finset.mem_inter, counterexampleGraph12_adj_iff]
      exact ⟨fun ⟨i, ⟨hne, _⟩, ⟨_, huT⟩, ⟨_, hvT⟩⟩ ↦ ⟨⟨hne, i, ‹_›, ‹_›⟩, huT, hvT⟩,
        fun ⟨⟨hne, i, hui, hvi⟩, huT, hvT⟩ ↦ ⟨i, ⟨hne, i, hui, hvi⟩, ⟨hui, huT⟩, ⟨hvi, hvT⟩⟩⟩
  rw [← hunion, Finset.card_biUnion hpw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.card_edgeFinsetOn_eq_natCard_induce]
  have hind :
      counterexampleGraph12.induce ((ceClique i ∩ T : Finset (Fin 12)) : Set (Fin 12)) = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq, counterexampleGraph12_adj_iff]
    exact ⟨fun h ↦ h.1, fun hne ↦
      ⟨hne, i, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1⟩⟩
  rw [hind, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma trivialParts_disjoint_nontrivialParts {V : Type*} [DecidableEq V] {S : Finset V}
    (π : Finpartition S) : Disjoint (trivialParts π) (nontrivialParts π) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_trivialParts_iff] at h1; rw [mem_nontrivialParts_iff] at h2; omega

private lemma trivialParts_union_nontrivialParts {V : Type*} [DecidableEq V] {S : Finset V}
    (π : Finpartition S) : trivialParts π ∪ nontrivialParts π = π.parts := by
  ext P; simp only [Finset.mem_union, mem_trivialParts_iff, mem_nontrivialParts_iff]
  refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hP ↦ ?_⟩
  have h1 : 1 ≤ P.card :=
    Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hP))
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · exact Or.inl ⟨hP, h.symm⟩
  · exact Or.inr ⟨hP, h⟩

private lemma trivialParts_biUnion_card {V : Type*} [DecidableEq V] {S : Finset V}
    (π : Finpartition S) : ((trivialParts π).biUnion id).card = (trivialParts π).card := by
  have hpw : (trivialParts π : Set (Finset V)).PairwiseDisjoint id :=
    π.supIndep.pairwiseDisjoint.subset (by rw [trivialParts_def]; exact Finset.filter_subset _ _)
  rw [Finset.card_biUnion hpw]; simp only [id_eq]
  rw [Finset.sum_congr rfl (fun P hP ↦ (mem_trivialParts_iff.mp hP).2), Finset.sum_const,
    smul_eq_mul, mul_one]

private lemma card_bipartite_le_sdiff {Z : Finset (Fin 12)} (π : Finpartition (Finset.univ \ Z))
    {A B : Finset (Fin 12)} (hdisj : Disjoint A B) (hA : A ⊆ Finset.univ \ Z)
    (hB : B ⊆ Finset.univ \ Z) (hsep : ∀ P ∈ π.parts, ∀ a ∈ A, ∀ b ∈ B, ¬ (a ∈ P ∧ b ∈ P))
    (E : Finset (Sym2 (Fin 12))) (hE : ∀ a ∈ A, ∀ b ∈ B, s(a, b) ∉ E) :
    counterexampleGraph12.bipartiteEdgeCount A B ≤
      (deletedCrossingEdges counterexampleGraph12 Z π \ E).card := by
  rw [SimpleGraph.bipartiteEdgeCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_sdiff, sym2_mem_deletedCrossingEdges_iff]
    exact ⟨⟨hp.2, (Finset.mem_sdiff.mp (hA hp.1.1)).2, (Finset.mem_sdiff.mp (hB hp.1.2)).2,
      fun P hP ↦ hsep P hP p.1 hp.1.1 p.2 hp.1.2⟩, hE p.1 hp.1.1 p.2 hp.1.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1.1 (h1 ▸ hp₂.1.2))

private lemma trivial_part_choose_bound_fin (h l : Fin 3) :
    2 * l.val + h.val ≤ (h.val + l.val).choose 2 + (h.val + l.val) * (4 - (h.val + l.val)) := by
  revert h l; decide

private lemma global_trivial_bound (Z : Finset (Fin 12)) (π : Finpartition (Finset.univ \ Z)) :
    2 * (trivialParts π).card ≤
      (deletedCrossingEdges counterexampleGraph12 Z π).card +
        trivialNeighborCount counterexampleGraph12 Z π := by
  let V' : Finset (Fin 12) := Finset.univ \ Z
  let T : Finset (Fin 12) := (trivialParts π).biUnion id
  let R : Finset (Fin 12) := V' \ T
  have hT_sub : T ⊆ V' := fun v hv ↦ by
    obtain ⟨P, hP, hvP⟩ := Finset.mem_biUnion.mp hv; exact π.le (mem_trivialParts_iff.mp hP).1 hvP
  have hdisj_TR : Disjoint T R := Finset.disjoint_sdiff
  have hdisj_TZ : Disjoint T Z := Finset.disjoint_sdiff.symm.mono_left hT_sub
  have hdisj_RZ : Disjoint R Z := Finset.disjoint_sdiff.symm.mono_left Finset.sdiff_subset
  have hpart_T : ∀ {u : Fin 12}, u ∈ T → ∃ P ∈ π.parts, P.card = 1 ∧ u ∈ P := fun {u} hu ↦ by
    obtain ⟨P, hP, huP⟩ := Finset.mem_biUnion.mp hu
    exact ⟨P, (mem_trivialParts_iff.mp hP).1, (mem_trivialParts_iff.mp hP).2, huP⟩
  have hedgeT :
      counterexampleGraph12.edgeFinsetOn T ⊆ deletedCrossingEdges counterexampleGraph12 Z π := by
    intro e he; induction e using Sym2.inductionOn with
    | _ u v =>
      rw [edgeFinsetOn_mk_mem] at he; rw [sym2_mem_deletedCrossingEdges_iff]
      refine ⟨he.1, (Finset.mem_sdiff.mp (hT_sub he.2.1)).2,
        (Finset.mem_sdiff.mp (hT_sub he.2.2)).2, fun P hP ⟨huP, hvP⟩ ↦ ?_⟩
      obtain ⟨Q, hQ, hQ1, huQ⟩ := hpart_T he.2.1
      exact he.1.ne (Finset.card_le_one.mp (π.eq_of_mem_parts hP hQ huP huQ ▸ hQ1.le) u huP v hvP)
  have hcross := card_bipartite_le_sdiff π hdisj_TR hT_sub Finset.sdiff_subset
    (fun P hP u hu w hw ⟨huP, hwP⟩ ↦ by
      obtain ⟨Q, hQ, hQ1, huQ⟩ := hpart_T hu
      exact (Finset.mem_sdiff.mp hw).2
        (Finset.card_le_one.mp (π.eq_of_mem_parts hP hQ huP huQ ▸ hQ1.le) u huP w hwP ▸ hu))
    (counterexampleGraph12.edgeFinsetOn T)
    (fun _ _ _ hw hmem ↦ (Finset.mem_sdiff.mp hw).2 (edgeFinsetOn_mk_mem.mp hmem).2.2)
  have he_bound : (counterexampleGraph12.edgeFinsetOn T).card +
      counterexampleGraph12.bipartiteEdgeCount T R ≤
      (deletedCrossingEdges counterexampleGraph12 Z π).card := by
    have := Finset.card_sdiff_add_card_eq_card hedgeT; omega
  have hnz_eq : trivialNeighborCount counterexampleGraph12 Z π =
      counterexampleGraph12.bipartiteEdgeCount T Z := by
    rw [trivialNeighborCount, SimpleGraph.bipartiteEdgeCount_eq_sum_left]
    exact (Finset.sum_biUnion (π.supIndep.pairwiseDisjoint.subset
      (by rw [trivialParts_def]; exact Finset.filter_subset _ _))).symm
  have huniv_TRZ : T ∪ R ∪ Z = Finset.univ := by
    rw [Finset.union_sdiff_of_subset hT_sub]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ Z)
  have hsum_T : 2 * (trivialParts π).card = ∑ i : Fin 4,
      (2 * (ceClique i ∩ (T ∩ ceLeaves)).card + (ceClique i ∩ (T ∩ ceHubs)).card) := by
    have hTcard : T.card = (trivialParts π).card := trivialParts_biUnion_card π
    rw [← hTcard, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ceClique_leaves,
      sum_ceClique_hubs]
    have := card_inter_ceHubs_add_ceLeaves T; omega
  have hbound_sum :
      ∑ i : Fin 4, (2 * (ceClique i ∩ (T ∩ ceLeaves)).card + (ceClique i ∩ (T ∩ ceHubs)).card) ≤
        ∑ i : Fin 4, ((ceClique i ∩ T).card.choose 2 +
          (ceClique i ∩ T).card * (ceClique i ∩ R).card +
          (ceClique i ∩ T).card * (ceClique i ∩ Z).card) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let h := (ceClique i ∩ (T ∩ ceHubs)).card
    let l := (ceClique i ∩ (T ∩ ceLeaves)).card
    have hh_le : h ≤ 2 := (Finset.card_le_card (Finset.inter_subset_inter_left
      Finset.inter_subset_right)).trans (by rw [(ceClique_props i).1]; exact Finset.card_le_two)
    have hl_le : l ≤ 2 := (Finset.card_le_card (Finset.inter_subset_inter_left
      Finset.inter_subset_right)).trans (by rw [(ceClique_props i).2.1]; exact Finset.card_le_two)
    have hti : (ceClique i ∩ T).card = h + l := (card_ceClique_inter_split i T).symm
    have h4 := ceClique_triple_sum hdisj_TR hdisj_TZ hdisj_RZ huniv_TRZ i
    have hrz : (ceClique i ∩ R).card + (ceClique i ∩ Z).card = 4 - (ceClique i ∩ T).card := by
      omega
    rw [show (ceClique i ∩ T).card.choose 2 + (ceClique i ∩ T).card * (ceClique i ∩ R).card +
        (ceClique i ∩ T).card * (ceClique i ∩ Z).card =
        (h + l).choose 2 + (h + l) * (4 - (h + l)) by rw [← hti, ← hrz, Nat.mul_add, add_assoc]]
    exact trivial_part_choose_bound_fin ⟨h, by omega⟩ ⟨l, by omega⟩
  have hsum_split :
      ∑ i : Fin 4, ((ceClique i ∩ T).card.choose 2 +
          (ceClique i ∩ T).card * (ceClique i ∩ R).card +
          (ceClique i ∩ T).card * (ceClique i ∩ Z).card) =
        (counterexampleGraph12.edgeFinsetOn T).card +
          counterexampleGraph12.bipartiteEdgeCount T R +
          counterexampleGraph12.bipartiteEdgeCount T Z := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ce_card_edgeFinsetOn_eq,
      ce_bipartiteEdgeCount_eq hdisj_TR, ce_bipartiteEdgeCount_eq hdisj_TZ]
  omega

private lemma complement_le_two_case (Z : Finset (Fin 12)) (π : Finpartition (Finset.univ \ Z))
    (hn1 : 2 ≤ (nontrivialParts π).card)
    (hcomp : ∃ P ∈ nontrivialParts π, ((Finset.univ \ Z) \ P).card ≤ 2) :
    (3 - (Z.card : ℤ)) * ((nontrivialParts π).card : ℤ) + 2 * ((trivialParts π).card : ℤ) - 3 -
        (trivialNeighborCount counterexampleGraph12 Z π : ℤ) ≤
      ((deletedCrossingEdges counterexampleGraph12 Z π).card : ℤ) := by
  let V' : Finset (Fin 12) := Finset.univ \ Z
  obtain ⟨P, hP_nt, hQ_le⟩ := hcomp
  have hP_mem : P ∈ π.parts := (mem_nontrivialParts_iff.mp hP_nt).1
  have hP_sub : P ⊆ V' := π.le hP_mem
  let Q : Finset (Fin 12) := V' \ P
  have hQ_le' : Q.card ≤ 2 := hQ_le
  have hother : ∃ P' ∈ nontrivialParts π, P' ≠ P := by
    by_contra hno; push Not at hno
    have := (Finset.card_le_card fun X hX ↦ Finset.mem_singleton.mpr (hno X hX)).trans
      (Finset.card_singleton P).le
    omega
  obtain ⟨P', hP'_nt, hP'ne⟩ := hother
  have hP'_mem : P' ∈ π.parts := (mem_nontrivialParts_iff.mp hP'_nt).1
  have hP'_card : 2 ≤ P'.card := (mem_nontrivialParts_iff.mp hP'_nt).2
  have hP'_eq_Q : P' = Q := Finset.eq_of_subset_of_card_le
    (Finset.subset_sdiff.mpr ⟨π.le hP'_mem, (π.disjoint hP_mem hP'_mem hP'ne.symm).symm⟩)
    (by omega)
  have hQ_card : Q.card = 2 := by have : 2 ≤ Q.card := hP'_eq_Q ▸ hP'_card; omega
  have hparts_eq : π.parts = {P, Q} := by
    ext R; refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
    · by_cases hRP : R = P
      · simp [hRP]
      · have hRQ : R ⊆ Q := Finset.subset_sdiff.mpr ⟨π.le hR, π.disjoint hR hP_mem hRP⟩
        obtain ⟨x, hxR⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hR)
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          ((π.eq_of_mem_parts hR hP'_mem hxR (hP'_eq_Q ▸ hRQ hxR)).trans hP'_eq_Q))
    · rcases Finset.mem_insert.mp hR with rfl | hRQ
      · exact hP_mem
      · rw [Finset.mem_singleton.mp hRQ, ← hP'_eq_Q]; exact hP'_mem
  have hn0 : (trivialParts π).card = 0 := by
    rw [trivialParts_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro R hR hR1; rw [hparts_eq, Finset.mem_insert, Finset.mem_singleton] at hR
    have hP_card := (mem_nontrivialParts_iff.mp hP_nt).2
    rcases hR with rfl | rfl <;> omega
  have hnz : trivialNeighborCount counterexampleGraph12 Z π = 0 := by
    rw [trivialNeighborCount, Finset.card_eq_zero.mp hn0, Finset.sum_empty]
  have hn1_eq : (nontrivialParts π).card = 2 := by
    have htot : π.parts.card = 2 := by rw [hparts_eq, Finset.card_pair (hP'_eq_Q ▸ hP'ne).symm]
    rw [← trivialParts_union_nontrivialParts π,
      Finset.card_union_of_disjoint (trivialParts_disjoint_nontrivialParts π)] at htot
    omega
  have hdisj_QP : Disjoint Q P := Finset.sdiff_disjoint
  have hedge_ge : counterexampleGraph12.bipartiteEdgeCount Q P ≤
      (deletedCrossingEdges counterexampleGraph12 Z π).card := by
    have hle := card_bipartite_le_sdiff π hdisj_QP Finset.sdiff_subset hP_sub
      (fun R hR q hq p hp ⟨hqR, hpR⟩ ↦ by
        rw [hparts_eq, Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_QP hq hqR
        · exact Finset.disjoint_left.mp hdisj_QP hpR hp)
      ∅ (fun _ _ _ _ ↦ Finset.notMem_empty _)
    simpa only [Finset.sdiff_empty] using hle
  have hdeg_split : ∀ v ∈ Q,
      2 ≤ (P.filter fun u ↦ counterexampleGraph12.Adj v u).card + Z.card := by
    intro v hvQ
    have hdeg3 : 3 ≤ counterexampleGraph12.degree v := by
      rw [degree_counterexampleGraph12 v]; split_ifs <;> omega
    have hnb_sub : counterexampleGraph12.neighborFinset v ⊆
        (P.filter fun u ↦ counterexampleGraph12.Adj v u) ∪ (Q.erase v) ∪ Z := by
      intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
      by_cases huZ : u ∈ Z
      · exact Finset.mem_union_right _ huZ
      · by_cases huP : u ∈ P
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huP, hu⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨hu.ne.symm, Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huZ⟩, huP⟩⟩))
    have hle := (Finset.card_le_card hnb_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hQerase : (Q.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvQ, hQ_card]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  have hsum_QP : 4 ≤ counterexampleGraph12.bipartiteEdgeCount Q P + 2 * Z.card := by
    rw [SimpleGraph.bipartiteEdgeCount_eq_sum_left]
    have hsum1 : ∑ _ ∈ Q, 2 ≤ ∑ v ∈ Q,
        ((P.filter fun u ↦ counterexampleGraph12.Adj v u).card + Z.card) :=
      Finset.sum_le_sum fun v hv ↦ hdeg_split v hv
    rw [Finset.sum_const, hQ_card, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
      hQ_card, smul_eq_mul] at hsum1
    exact hsum1
  rw [hn0, hnz, hn1_eq]; omega

private def countVal (val a b : Fin 3) : ℤ :=
  (if a = val then 1 else 0) + (if b = val then 1 else 0)

private def cliqueScore (a b c d : Fin 3) : ℤ :=
  let hP := countVal 0 a b; let lP := countVal 0 c d
  2 * (hP + lP) * (countVal 1 a b + countVal 1 c d) +
    2 * lP - hP + 2 * countVal 2 a b + 4 * countVal 2 c d

private def hubMinOverD (a b c : Fin 3) : ℤ :=
  min (cliqueScore a b c 0) (min (cliqueScore a b c 1) (cliqueScore a b c 2))

private def hubMin (a b : Fin 3) : ℤ :=
  min (hubMinOverD a b 0) (min (hubMinOverD a b 1) (hubMinOverD a b 2))

private def hubCount (val h₀ h₁ h₂ h₃ : Fin 3) : ℕ :=
  (if h₀ = val then 1 else 0) + (if h₁ = val then 1 else 0) +
    (if h₂ = val then 1 else 0) + (if h₃ = val then 1 else 0)

private lemma hubMin_le_cliqueScore (a b c d : Fin 3) : hubMin a b ≤ cliqueScore a b c d := by
  revert a b c d; decide
private lemma zero_le_cliqueScore (a b c d : Fin 3) : 0 ≤ cliqueScore a b c d := by
  revert a b c d; decide
private lemma hubMin_add_four_le_of_hubs_zero (c d : Fin 3) (h : c = 1 ∨ d = 1) :
    hubMin 0 0 + 4 ≤ cliqueScore 0 0 c d := by revert c d h; decide
private lemma hubMin_add_four_le_of_leaf_zero (a b c d : Fin 3)
    (hab : a = 1 ∨ b = 1) (hcd : c = 0 ∨ d = 0) : hubMin a b + 4 ≤ cliqueScore a b c d := by
  revert a b c d hab hcd; decide
private lemma eight_le_cliqueScore_of_hubs_ne_zero (a b c d : Fin 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hcd : c = 0 ∨ d = 0) : 8 ≤ cliqueScore a b c d := by
  revert a b c d ha hb hcd; decide
private lemma cliqueScore_leaves_both_zero (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    12 ≤ cliqueScore a b 0 0 + (if b = 2 then 2 else 0) + (if a = 2 then 2 else 0) := by
  revert a b ha hb; decide
private lemma two_le_hubMin_of_two (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : a = 2 ∨ b = 2) : 2 ≤ hubMin a b := by revert a b ha hb h2; decide
private lemma hubMin_zero_sum : hubMin 0 0 + hubMin 0 0 + hubMin 0 0 + hubMin 0 0 = 8 := by decide
private lemma single_zero_hub_props (h₀ h₁ h₂ h₃ : Fin 3)
    (h0 : hubCount 0 h₀ h₁ h₂ h₃ = 1) (h1 : hubCount 1 h₀ h₁ h₂ h₃ = 3) :
    (h₀ = 1 ∨ h₁ = 1) ∧ (h₁ = 1 ∨ h₂ = 1) ∧ (h₂ = 1 ∨ h₃ = 1) ∧ (h₃ = 1 ∨ h₀ = 1) ∧
      hubMin h₀ h₁ + hubMin h₁ h₂ + hubMin h₂ h₃ + hubMin h₃ h₀ = 10 := by
  revert h₀ h₁ h₂ h₃ h0 h1; decide

private def hubMinCycleOk (h₀ h₁ h₂ h₃ : Fin 3) : Bool :=
  (h₀ == 0 && h₁ == 0 && h₂ == 0 && h₃ == 0) ||
    (hubCount 0 h₀ h₁ h₂ h₃ == 1 && hubCount 1 h₀ h₁ h₂ h₃ == 3) ||
    (h₀ != 0 && h₁ != 0 && h₂ != 0 && h₃ != 0) ||
    decide (12 ≤ hubMin h₀ h₁ + hubMin h₁ h₂ + hubMin h₂ h₃ + hubMin h₃ h₀)

private lemma hubMin_cycle_ge_twelve (h₀ h₁ h₂ h₃ : Fin 3) :
    (h₀ = 0 ∧ h₁ = 0 ∧ h₂ = 0 ∧ h₃ = 0) ∨
      (hubCount 0 h₀ h₁ h₂ h₃ = 1 ∧ hubCount 1 h₀ h₁ h₂ h₃ = 3) ∨
      (h₀ ≠ 0 ∧ h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₃ ≠ 0) ∨
      12 ≤ hubMin h₀ h₁ + hubMin h₁ h₂ + hubMin h₂ h₃ + hubMin h₃ h₀ := by
  have h : hubMinCycleOk h₀ h₁ h₂ h₃ = true := by revert h₀ h₁ h₂ h₃; decide
  simpa only [hubMinCycleOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, or_assoc, and_assoc] using h

private def partState (P Q : Finset (Fin 12)) (v : Fin 12) : Fin 3 :=
  if v ∈ P then 0 else if v ∈ Q then 1 else 2

private lemma partState_zero_iff {P Q : Finset (Fin 12)} (v : Fin 12) :
    partState P Q v = 0 ↔ v ∈ P := by simp only [partState]; split_ifs with h1 <;> simp [h1]

private lemma partState_one_iff {P Q : Finset (Fin 12)} (hPQ : Disjoint P Q) (v : Fin 12) :
    partState P Q v = 1 ↔ v ∈ Q := by
  simp only [partState]; split_ifs with h1 h2
  · exact ⟨fun h ↦ by contradiction, fun hQ ↦ False.elim (Finset.disjoint_left.mp hPQ h1 hQ)⟩
  · simp [h2]
  · exact ⟨fun h ↦ by contradiction, fun hQ ↦ (h2 hQ).elim⟩

private lemma sum_fin4_two_ge {f : Fin 4 → ℤ} (hf : ∀ k, 0 ≤ f k) {i j : Fin 4}
    (hij : i ≠ j) : f i + f j ≤ ∑ k : Fin 4, f k := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) f (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := f) (fun k _ ↦ hf k)
    (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
  omega

private lemma sum_fin4_three_ge {f : Fin 4 → ℤ} (hf : ∀ k, 0 ≤ f k) :
    ∀ i : Fin 4, f i + f (i + 1) + f (i - 1) ≤ ∑ k : Fin 4, f k
  | 0 => by rw [Fin.sum_univ_four]; have := hf 2; change f 0 + f 1 + f 3 ≤ _; omega
  | 1 => by rw [Fin.sum_univ_four]; have := hf 3; change f 1 + f 2 + f 0 ≤ _; omega
  | 2 => by rw [Fin.sum_univ_four]; have := hf 0; change f 2 + f 3 + f 1 ≤ _; omega
  | 3 => by rw [Fin.sum_univ_four]; have := hf 1; change f 3 + f 0 + f 2 ≤ _; omega

private lemma score_sum_ge_twelve {P Q : Finset (Fin 12)}
    (hPQ : Disjoint P Q) (hP2 : 2 ≤ P.card) (hQ3 : 3 ≤ Q.card) :
    12 ≤ ∑ i : Fin 4, cliqueScore (partState P Q (ceHubA i)) (partState P Q (ceHubB i))
      (partState P Q (ceLeafA i)) (partState P Q (ceLeafB i)) := by
  let s := partState P Q
  let sc : Fin 4 → ℤ := fun i ↦
    cliqueScore (s (ceHubA i)) (s (ceHubB i)) (s (ceLeafA i)) (s (ceLeafB i))
  let hm : Fin 4 → ℤ := fun i ↦ hubMin (s (ceHubA i)) (s (ceHubB i))
  change 12 ≤ ∑ i : Fin 4, sc i
  have hs0 : ∀ v, s v = 0 ↔ v ∈ P := partState_zero_iff
  have hs1 : ∀ v, s v = 1 ↔ v ∈ Q := partState_one_iff hPQ
  have hle_hm : ∀ i : Fin 4, hm i ≤ sc i := fun i ↦
    hubMin_le_cliqueScore (s (ceHubA i)) (s (ceHubB i)) (s (ceLeafA i)) (s (ceLeafB i))
  have hsc_nn : ∀ i : Fin 4, 0 ≤ sc i := fun i ↦
    zero_le_cliqueScore (s (ceHubA i)) (s (ceHubB i)) (s (ceLeafA i)) (s (ceLeafB i))
  have hhm_eq : ∑ i : Fin 4, hm i =
      hubMin (s 0) (s 1) + hubMin (s 1) (s 2) + hubMin (s 2) (s 3) + hubMin (s 3) (s 0) := by
    rw [Fin.sum_univ_four]; rfl
  have hboost : ∀ i : Fin 4, ∀ d : ℤ, hm i + d ≤ sc i →
      (∑ j : Fin 4, hm j) + d ≤ ∑ j : Fin 4, sc j := fun i d hi ↦ by
    have hrest : ∑ j ∈ Finset.univ.erase i, hm j ≤ ∑ j ∈ Finset.univ.erase i, sc j :=
      Finset.sum_le_sum fun j _ ↦ hle_hm j
    have hsl := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) hm (Finset.mem_univ i)
    have hsr := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) sc (Finset.mem_univ i)
    omega
  rcases hubMin_cycle_ge_twelve (s 0) (s 1) (s 2) (s 3) with
    ⟨h0, h1, h2, h3⟩ | ⟨hc0, hc1⟩ | ⟨h0, h1, h2, h3⟩ | hge
  · obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have hv_not_hub : v ∉ ceHubs := fun hvh ↦ by
      have := (hs1 v).mpr hvQ; rcases ceHub_mem_or v hvh with rfl | rfl | rfl | rfl <;> omega
    obtain ⟨i, hv_ab⟩ := ceLeaf_partition v
      ((Finset.mem_union.mp (ceHubs_union_ceLeaves ▸ Finset.mem_univ v)).resolve_left hv_not_hub)
    have hhub0 : s (ceHubA i) = 0 ∧ s (ceHubB i) = 0 := by fin_cases i <;> exact ⟨‹_›, ‹_›⟩
    have hleaf1 : s (ceLeafA i) = 1 ∨ s (ceLeafB i) = 1 :=
      hv_ab.elim (fun h ↦ Or.inl ((hs1 _).mpr (h ▸ hvQ))) (fun h ↦ Or.inr ((hs1 _).mpr (h ▸ hvQ)))
    have hb := hboost i 4 (by
      dsimp only [hm, sc]; rw [hhub0.1, hhub0.2]
      exact hubMin_add_four_le_of_hubs_zero (s (ceLeafA i)) (s (ceLeafB i)) hleaf1)
    rw [hhm_eq, h0, h1, h2, h3, hubMin_zero_sum] at hb; omega
  · have hP_hub_card : (P ∩ ceHubs).card = hubCount 0 (s 0) (s 1) (s 2) (s 3) := by
      rw [ceHubs_eq_set, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      have hm0 : ∀ v, (if v ∈ P then 1 else 0) = (if s v = 0 then 1 else 0) :=
        fun v ↦ by simp only [hs0]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [hm0, hubCount, add_assoc]
    have hPL_pos : 1 ≤ (P ∩ ceLeaves).card := by
      have := card_inter_ceHubs_add_ceLeaves P; omega
    obtain ⟨v, hvPL⟩ := Finset.card_pos.mp hPL_pos
    obtain ⟨i, hv_ab⟩ := ceLeaf_partition v (Finset.mem_inter.mp hvPL).2
    have hcd : s (ceLeafA i) = 0 ∨ s (ceLeafB i) = 0 :=
      hv_ab.elim (fun h ↦ Or.inl ((hs0 _).mpr (h ▸ (Finset.mem_inter.mp hvPL).1)))
        (fun h ↦ Or.inr ((hs0 _).mpr (h ▸ (Finset.mem_inter.mp hvPL).1)))
    obtain ⟨h01, h12, h23, h30, hsum10⟩ := single_zero_hub_props (s 0) (s 1) (s 2) (s 3) hc0 hc1
    have hab1 : s (ceHubA i) = 1 ∨ s (ceHubB i) = 1 := by fin_cases i <;> assumption
    have hb := hboost i 4 (hubMin_add_four_le_of_leaf_zero
      (s (ceHubA i)) (s (ceHubB i)) (s (ceLeafA i)) (s (ceLeafB i)) hab1 hcd)
    rw [hhm_eq, hsum10] at hb; omega
  · have hhub_ne : ∀ j : Fin 4, s (ceHubA j) ≠ 0 ∧ s (ceHubB j) ≠ 0 :=
      fun j ↦ by fin_cases j <;> exact ⟨‹_›, ‹_›⟩
    have hPhub0 : (P ∩ ceHubs).card = 0 := by
      rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty.symm, Finset.disjoint_left]
      intro x hxP hxh; have := (hs0 x).mpr hxP
      rcases ceHub_mem_or x hxh with rfl | rfl | rfl | rfl <;> omega
    have hPL_ge2 : 2 ≤ (P ∩ ceLeaves).card := by
      have := card_inter_ceHubs_add_ceLeaves P; omega
    obtain ⟨u, huPL⟩ := Finset.card_pos.mp (by omega : 0 < (P ∩ ceLeaves).card)
    obtain ⟨v, hv_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem huPL]; omega : 0 < ((P ∩ ceLeaves).erase u).card)
    obtain ⟨huv, hvPL⟩ := Finset.mem_erase.mp hv_er
    obtain ⟨i, hi_leaf⟩ := ceLeaf_partition u (Finset.mem_inter.mp huPL).2
    obtain ⟨j, hj_leaf⟩ := ceLeaf_partition v (Finset.mem_inter.mp hvPL).2
    have hsu0 : s u = 0 := (hs0 u).mpr (Finset.mem_inter.mp huPL).1
    have hsv0 : s v = 0 := (hs0 v).mpr (Finset.mem_inter.mp hvPL).1
    by_cases hij : i = j
    · subst hij
      have ⟨hci, hdi⟩ : s (ceLeafA i) = 0 ∧ s (ceLeafB i) = 0 := by
        rcases hi_leaf with rfl | rfl <;> rcases hj_leaf with rfl | rfl
        · exact False.elim (huv rfl)
        · exact ⟨hsu0, hsv0⟩
        · exact ⟨hsv0, hsu0⟩
        · exact False.elim (huv rfl)
      obtain ⟨_, _, _, _, hnextA, hprevB⟩ := ceClique_props i
      have h12 := cliqueScore_leaves_both_zero (s (ceHubA i)) (s (ceHubB i))
        (hhub_ne i).1 (hhub_ne i).2
      have hsci : sc i = cliqueScore (s (ceHubA i)) (s (ceHubB i)) 0 0 := by
        dsimp only [sc]; rw [hci, hdi]
      have hnext : (if s (ceHubB i) = 2 then (2 : ℤ) else 0) ≤ sc (i + 1) := by
        split_ifs with hb2
        · exact (two_le_hubMin_of_two _ _ (hhub_ne (i + 1)).1 (hhub_ne (i + 1)).2
            (Or.inl (by rw [hnextA, hb2]))).trans (hle_hm (i + 1))
        · exact hsc_nn (i + 1)
      have hprev : (if s (ceHubA i) = 2 then (2 : ℤ) else 0) ≤ sc (i - 1) := by
        split_ifs with ha2
        · exact (two_le_hubMin_of_two _ _ (hhub_ne (i - 1)).1 (hhub_ne (i - 1)).2
            (Or.inr (by rw [hprevB, ha2]))).trans (hle_hm (i - 1))
        · exact hsc_nn (i - 1)
      have hsum := sum_fin4_three_ge hsc_nn i; omega
    · have hcd_i : s (ceLeafA i) = 0 ∨ s (ceLeafB i) = 0 :=
        hi_leaf.elim (fun h ↦ Or.inl (h ▸ hsu0)) (fun h ↦ Or.inr (h ▸ hsu0))
      have hcd_j : s (ceLeafA j) = 0 ∨ s (ceLeafB j) = 0 :=
        hj_leaf.elim (fun h ↦ Or.inl (h ▸ hsv0)) (fun h ↦ Or.inr (h ▸ hsv0))
      have h8i : 8 ≤ sc i := eight_le_cliqueScore_of_hubs_ne_zero (s (ceHubA i)) (s (ceHubB i))
        (s (ceLeafA i)) (s (ceLeafB i)) (hhub_ne i).1 (hhub_ne i).2 hcd_i
      have h8j : 8 ≤ sc j := eight_le_cliqueScore_of_hubs_ne_zero (s (ceHubA j)) (s (ceHubB j))
        (s (ceLeafA j)) (s (ceLeafB j)) (hhub_ne j).1 (hhub_ne j).2 hcd_j
      have hsum := sum_fin4_two_ge hsc_nn hij; omega
  · exact hge.trans (by rw [← hhm_eq]; exact Finset.sum_le_sum fun i _ ↦ hle_hm i)

private def ceWeight (v : Fin 12) : ℤ := if v.val < 4 then 1 else -1

private lemma sum_ceWeight_univ : ∑ v : Fin 12, ceWeight v = -4 := by decide
private lemma ceWeight_eq_ind (v : Fin 12) :
    ceWeight v = (if v ∈ ceHubs then 1 else 0) - (if v ∈ ceLeaves then 1 else 0) := by
  revert v; decide

private lemma sum_ceWeight_eq_int (A : Finset (Fin 12)) :
    2 * ∑ v ∈ A, ceWeight v = ∑ i : Fin 4, (((ceClique i ∩ (A ∩ ceHubs)).card : ℤ) -
      2 * ((ceClique i ∩ (A ∩ ceLeaves)).card : ℤ)) := by
  have hw : ∑ v ∈ A, ceWeight v = ((A ∩ ceHubs).card : ℤ) - ((A ∩ ceLeaves).card : ℤ) := by
    simp_rw [ceWeight_eq_ind, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.filter_mem_eq_inter]
  rw [hw, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hh : (∑ i : Fin 4, ((ceClique i ∩ (A ∩ ceHubs)).card : ℤ)) =
      2 * ((A ∩ ceHubs).card : ℤ) := by exact_mod_cast sum_ceClique_hubs A
  have hl : (∑ i : Fin 4, ((ceClique i ∩ (A ∩ ceLeaves)).card : ℤ)) =
      ((A ∩ ceLeaves).card : ℤ) := by exact_mod_cast sum_ceClique_leaves A
  rw [hh, hl]; omega

private lemma countVal_pair_eq {x y : Fin 12} (hxy : x ≠ y) {S : Finset (Fin 12)}
    {val : Fin 3} {f : Fin 12 → Fin 3} (hf : ∀ v, f v = val ↔ v ∈ S) :
    countVal val (f x) (f y) = (({x, y} ∩ S : Finset (Fin 12)).card : ℤ) := by
  have hnat : (({x, y} : Finset (Fin 12)) ∩ S).card =
      (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.sum_pair hxy]
  rw [countVal, hnat]; push_cast; simp only [hf]

private lemma nontrivial_part_cut_ge (Z P : Finset (Fin 12)) (hPZ : Disjoint P Z)
    (hP_sub : P ⊆ Finset.univ \ Z) (hP2 : 2 ≤ P.card)
    (hQ3 : 3 ≤ ((Finset.univ \ Z) \ P).card) :
    (∑ v ∈ P, ceWeight v) ≤
      (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) -
        2 * (3 - (Z.card : ℤ)) := by
  let Q : Finset (Fin 12) := (Finset.univ \ Z) \ P
  have hPQ : Disjoint P Q := Finset.disjoint_sdiff
  have hQZ : Disjoint Q Z := Finset.disjoint_sdiff.symm.mono_left Finset.sdiff_subset
  have hun : P ∪ Q ∪ Z = Finset.univ := by
    rw [Finset.union_sdiff_of_subset hP_sub, Finset.sdiff_union_of_subset (Finset.subset_univ Z)]
  have hs0 : ∀ v, partState P Q v = 0 ↔ v ∈ P := partState_zero_iff
  have hs1 : ∀ v, partState P Q v = 1 ↔ v ∈ Q := partState_one_iff hPQ
  have hs2 : ∀ v, partState P Q v = 2 ↔ v ∈ Z := fun v ↦ by
    simp only [partState]; split_ifs with h1 h2
    · exact ⟨fun h ↦ by contradiction, fun hZ ↦ False.elim (Finset.disjoint_left.mp hPZ h1 hZ)⟩
    · exact ⟨fun h ↦ by contradiction, fun hZ ↦ False.elim (Finset.disjoint_left.mp hQZ h2 hZ)⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ v) with hvPQ | hvZ
      · exact ((Finset.mem_union.mp hvPQ).elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim))
      · exact hvZ
  have hscore_ge := score_sum_ge_twelve hPQ hP2 hQ3
  have hterm : ∀ i : Fin 4,
      cliqueScore (partState P Q (ceHubA i)) (partState P Q (ceHubB i))
          (partState P Q (ceLeafA i)) (partState P Q (ceLeafB i)) =
        2 * ((ceClique i ∩ P).card * (ceClique i ∩ Q).card : ℤ) +
          (2 * ((ceClique i ∩ (P ∩ ceLeaves)).card : ℤ) -
            ((ceClique i ∩ (P ∩ ceHubs)).card : ℤ)) +
          (2 * ((ceClique i ∩ (Z ∩ ceHubs)).card : ℤ) +
            4 * ((ceClique i ∩ (Z ∩ ceLeaves)).card : ℤ)) := fun i ↦ by
    have hih : ∀ S : Finset (Fin 12), {ceHubA i, ceHubB i} ∩ S = ceClique i ∩ (S ∩ ceHubs) :=
      fun S ↦ by rw [← (ceClique_props i).1]; ext v; simp only [Finset.mem_inter]; tauto
    have hil : ∀ S : Finset (Fin 12), {ceLeafA i, ceLeafB i} ∩ S = ceClique i ∩ (S ∩ ceLeaves) :=
      fun S ↦ by rw [← (ceClique_props i).2.1]; ext v; simp only [Finset.mem_inter]; tauto
    obtain ⟨_, _, hneH, hneL, _⟩ := ceClique_props i
    dsimp only [cliqueScore]
    rw [countVal_pair_eq hneH hs0, hih, countVal_pair_eq hneL hs0, hil,
      countVal_pair_eq hneH hs1, hih, countVal_pair_eq hneL hs1, hil,
      countVal_pair_eq hneH hs2, hih, countVal_pair_eq hneL hs2, hil]
    have hp : ((ceClique i ∩ (P ∩ ceHubs)).card : ℤ) + ((ceClique i ∩ (P ∩ ceLeaves)).card : ℤ) =
        ((ceClique i ∩ P).card : ℤ) := by exact_mod_cast card_ceClique_inter_split i P
    have hq : ((ceClique i ∩ (Q ∩ ceHubs)).card : ℤ) + ((ceClique i ∩ (Q ∩ ceLeaves)).card : ℤ) =
        ((ceClique i ∩ Q).card : ℤ) := by exact_mod_cast card_ceClique_inter_split i Q
    rw [hp, hq, mul_assoc]; omega
  have he_sum : 2 * (counterexampleGraph12.bipartiteEdgeCount P Q : ℤ) =
      ∑ i : Fin 4, 2 * ((ceClique i ∩ P).card * (ceClique i ∩ Q).card : ℤ) := by
    have : (counterexampleGraph12.bipartiteEdgeCount P Q : ℤ) =
        ∑ i : Fin 4, ((ceClique i ∩ P).card * (ceClique i ∩ Q).card : ℤ) := by
      exact_mod_cast ce_bipartiteEdgeCount_eq hPQ
    rw [this, Finset.mul_sum]
  have hz_sum : 4 * (Z.card : ℤ) = ∑ i : Fin 4, (2 * ((ceClique i ∩ (Z ∩ ceHubs)).card : ℤ) +
      4 * ((ceClique i ∩ (Z ∩ ceLeaves)).card : ℤ)) := by
    have := card_inter_ceHubs_add_ceLeaves Z
    have hh : (∑ i : Fin 4, ((ceClique i ∩ (Z ∩ ceHubs)).card : ℤ)) =
        2 * ((Z ∩ ceHubs).card : ℤ) := by exact_mod_cast sum_ceClique_hubs Z
    have hl : (∑ i : Fin 4, ((ceClique i ∩ (Z ∩ ceLeaves)).card : ℤ)) =
        ((Z ∩ ceLeaves).card : ℤ) := by exact_mod_cast sum_ceClique_leaves Z
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hh, hl]; omega
  have hw_sum := sum_ceWeight_eq_int P
  have hsum_all :
      ∑ i : Fin 4, cliqueScore (partState P Q (ceHubA i)) (partState P Q (ceHubB i))
          (partState P Q (ceLeafA i)) (partState P Q (ceLeafB i)) =
        2 * (counterexampleGraph12.bipartiteEdgeCount P Q : ℤ) -
          2 * ∑ v ∈ P, ceWeight v + 4 * (Z.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← he_sum, ← hz_sum,
      show (∑ i : Fin 4, (2 * ((ceClique i ∩ (P ∩ ceLeaves)).card : ℤ) -
          ((ceClique i ∩ (P ∩ ceHubs)).card : ℤ))) = -(2 * ∑ v ∈ P, ceWeight v) by
        rw [hw_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; omega]
    omega
  change (∑ v ∈ P, ceWeight v) ≤
    (counterexampleGraph12.bipartiteEdgeCount P Q : ℤ) - 2 * (3 - (Z.card : ℤ))
  omega

private lemma trivial_part_cut_ge (Z : Finset (Fin 12)) (v : Fin 12) :
    ceWeight v ≤ (counterexampleGraph12.bipartiteEdgeCount {v} ((Finset.univ \ Z) \ {v}) : ℤ) +
      2 * ((Z.filter (counterexampleGraph12.Adj v ·)).card : ℤ) - 4 := by
  have h1 : counterexampleGraph12.bipartiteEdgeCount {v} ((Finset.univ \ Z) \ {v}) =
      ((Finset.univ \ Z).filter (counterexampleGraph12.Adj v ·)).card := by
    rw [SimpleGraph.bipartiteEdgeCount_eq_sum_left, Finset.sum_singleton]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hu, _⟩, hadj⟩ ↦ ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ ↦ ⟨⟨hu, hadj.ne.symm⟩, hadj⟩⟩
  have hdeg : counterexampleGraph12.degree v =
      ((Finset.univ \ Z).filter (counterexampleGraph12.Adj v ·)).card +
        (Z.filter (counterexampleGraph12.Adj v ·)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun u hu1 hu2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu1).1).2 (Finset.mem_filter.mp hu2).1)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]; tauto
  have hdeg_ge : ceWeight v + 4 ≤ (counterexampleGraph12.degree v : ℤ) := by
    rw [degree_counterexampleGraph12 v]; simp only [ceWeight]; split_ifs <;> omega
  have hcut_eq : (counterexampleGraph12.bipartiteEdgeCount {v} ((Finset.univ \ Z) \ {v}) : ℤ) +
      ((Z.filter (counterexampleGraph12.Adj v ·)).card : ℤ) =
      (counterexampleGraph12.degree v : ℤ) := by exact_mod_cast (h1 ▸ hdeg).symm
  omega

private lemma two_mul_card_deletedCrossingEdges_eq_sum (Z : Finset (Fin 12))
    (π : Finpartition (Finset.univ \ Z)) :
    2 * (deletedCrossingEdges counterexampleGraph12 Z π).card =
      ∑ P ∈ π.parts, counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) := by
  let V' : Finset (Fin 12) := Finset.univ \ Z
  let B : Finset (Fin 12) → Finset (Fin 12 × Fin 12) :=
    fun P ↦ (P ×ˢ (V' \ P)).filter fun p ↦ counterexampleGraph12.Adj p.1 p.2
  let pairs : Finset (Fin 12 × Fin 12) := π.parts.biUnion B
  have hpw : (π.parts : Set (Finset (Fin 12))).PairwiseDisjoint B :=
    fun P₁ h₁ P₂ h₂ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact hne (π.eq_of_mem_parts h₁ h₂ hp₁.1.1 hp₂.1.1)
  have hpairs_eq : pairs.card =
      ∑ P ∈ π.parts, counterexampleGraph12.bipartiteEdgeCount P (V' \ P) := by
    rw [Finset.card_biUnion hpw]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [SimpleGraph.bipartiteEdgeCount_def]
  have hmaps : ∀ p ∈ pairs, s(p.1, p.2) ∈ deletedCrossingEdges counterexampleGraph12 Z π :=
    fun p hp ↦ by
      obtain ⟨P, hP, hpB⟩ := Finset.mem_biUnion.mp hp
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hpB
      rw [sym2_mem_deletedCrossingEdges_iff]
      exact ⟨hpB.2, (Finset.mem_sdiff.mp (π.le hP hpB.1.1)).2, (Finset.mem_sdiff.mp hpB.1.2.1).2,
        fun Q hQ ⟨hp1Q, hp2Q⟩ ↦ hpB.1.2.2 (π.eq_of_mem_parts hP hQ hpB.1.1 hp1Q ▸ hp2Q)⟩
  have hfib2 : ∀ e ∈ deletedCrossingEdges counterexampleGraph12 Z π,
      (pairs.filter fun p ↦ s(p.1, p.2) = e).card = 2 := fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, huZ, hvZ, hP⟩ := sym2_mem_deletedCrossingEdges_iff.mp he
      have huV' : u ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huZ⟩
      have hvV' : v ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvZ⟩
      have hset : pairs.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext h1 h2))
          (fun ⟨h1, h2⟩ ↦ Or.inr (Prod.ext h1 h2)), fun h ↦ h.elim ?_ ?_⟩
        · rintro rfl
          refine ⟨Finset.mem_biUnion.mpr ⟨π.part u, π.part_mem.mpr huV', ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
          simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
          exact ⟨⟨π.mem_part_self.mpr huV', hvV', fun hvPu ↦
            hP _ (π.part_mem.mpr huV') ⟨π.mem_part_self.mpr huV', hvPu⟩⟩, huv⟩
        · rintro rfl
          refine ⟨Finset.mem_biUnion.mpr ⟨π.part v, π.part_mem.mpr hvV', ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
          simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
          exact ⟨⟨π.mem_part_self.mpr hvV', huV', fun huPv ↦
            hP _ (π.part_mem.mpr hvV') ⟨huPv, π.mem_part_self.mpr hvV'⟩⟩, huv.symm⟩
      rw [hset, Finset.card_pair fun heq ↦ huv.ne (congrArg Prod.fst heq)]
  rw [← hpairs_eq, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib2,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The $12$-vertex cyclic clique ring `counterexampleGraph12` satisfies Gu's partition
inequality (`GuRigidPackingCondition`) for $k = 1$ across all $Z \subseteq V$ and all
partitions $\pi$ of $V \setminus Z$. -/
theorem counterexampleGraph12_satisfies_gu_condition :
    GuRigidPackingCondition counterexampleGraph12 1 := by
  rw [guRigidPackingCondition_iff]
  intro Z π; simp only [Nat.cast_one, one_mul, mul_one]
  by_cases hZ3 : 3 ≤ Z.card
  · have hA := global_trivial_bound Z π
    have hZ_le : (3 - (Z.card : ℤ)) * ((nontrivialParts π).card : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (Nat.cast_nonneg _)
    omega
  · have hZ2 : Z.card ≤ 2 := by omega
    by_cases hn1 : 2 ≤ (nontrivialParts π).card
    · by_cases hcomp : ∃ P ∈ nontrivialParts π, ((Finset.univ \ Z) \ P).card ≤ 2
      · exact complement_le_two_case Z π hn1 hcomp
      · push Not at hcomp
        have hnt_bound : ∀ P ∈ nontrivialParts π, (∑ v ∈ P, ceWeight v) ≤
            (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) -
              2 * (3 - (Z.card : ℤ)) := fun P hP ↦ by
          have hP_sub : P ⊆ Finset.univ \ Z := π.le (mem_nontrivialParts_iff.mp hP).1
          exact nontrivial_part_cut_ge Z P (Finset.disjoint_sdiff.symm.mono_left hP_sub)
            hP_sub (mem_nontrivialParts_iff.mp hP).2 (by have := hcomp P hP; omega)
        have htriv_bound : ∀ P ∈ trivialParts π, (∑ v ∈ P, ceWeight v) ≤
            (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) +
              2 * (∑ v ∈ P, ((Z.filter (counterexampleGraph12.Adj v ·)).card : ℤ)) - 4 :=
          fun P hP ↦ by
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (mem_trivialParts_iff.mp hP).2
            simpa only [Finset.sum_singleton] using trivial_part_cut_ge Z v
        have hsum_nt := Finset.sum_le_sum hnt_bound
        have hsum_tr := Finset.sum_le_sum htriv_bound
        have hsum_V' :
            ∑ P ∈ π.parts, ∑ v ∈ P, ceWeight v = ∑ v ∈ Finset.univ \ Z, ceWeight v := by
          change (∑ P ∈ π.parts, ∑ v ∈ id P, ceWeight v) = _
          rw [← Finset.sum_biUnion π.supIndep.pairwiseDisjoint, π.biUnion_parts]
        have hV'_ge : -6 ≤ ∑ v ∈ Finset.univ \ Z, ceWeight v := by
          have hsplit := Finset.sum_sdiff (Finset.subset_univ Z) (f := ceWeight)
          rw [sum_ceWeight_univ] at hsplit
          have hZ_le : ∑ v ∈ Z, ceWeight v ≤ (Z.card : ℤ) := calc
            ∑ v ∈ Z, ceWeight v ≤ ∑ _ ∈ Z, (1 : ℤ) := Finset.sum_le_sum fun v _ ↦ by
              simp only [ceWeight]; split_ifs <;> omega
            _ = (Z.card : ℤ) := by simp
          omega
        have hparts_split := Finset.sum_union (trivialParts_disjoint_nontrivialParts π)
          (f := fun P ↦ ∑ v ∈ P, ceWeight v)
        rw [trivialParts_union_nontrivialParts π, hsum_V'] at hparts_split
        have hcut_split :
            ∑ P ∈ π.parts,
                (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) =
              ∑ P ∈ trivialParts π,
                  (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) +
                ∑ P ∈ nontrivialParts π,
                  (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) := by
          rw [← Finset.sum_union (trivialParts_disjoint_nontrivialParts π),
            trivialParts_union_nontrivialParts π]
        have h2e : 2 * ((deletedCrossingEdges counterexampleGraph12 Z π).card : ℤ) =
            ∑ P ∈ π.parts,
              (counterexampleGraph12.bipartiteEdgeCount P ((Finset.univ \ Z) \ P) : ℤ) := by
          exact_mod_cast two_mul_card_deletedCrossingEdges_eq_sum Z π
        have hnz : (trivialNeighborCount counterexampleGraph12 Z π : ℤ) =
            ∑ P ∈ trivialParts π,
              ∑ v ∈ P, ((Z.filter (counterexampleGraph12.Adj v ·)).card : ℤ) := by
          rw [trivialNeighborCount]; push_cast; rfl
        have hmul_comm : ((nontrivialParts π).card : ℤ) * (2 * (3 - (Z.card : ℤ))) =
            2 * ((3 - (Z.card : ℤ)) * ((nontrivialParts π).card : ℤ)) := by
          rw [mul_left_comm, mul_comm ((nontrivialParts π).card : ℤ)]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum] at hsum_nt hsum_tr
        omega
    · have hn1_le : (nontrivialParts π).card ≤ 1 := by omega
      have hA := global_trivial_bound Z π
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1_le with hn0' | hn1'
      · rw [hn0']; omega
      · rw [hn1']; omega

end GuConditionProof

section ErrataAndRepair

/-- Formal refutation of Gu's partition criterion (`GuRigidPackingCondition`):
satisfying `GuRigidPackingCondition G k` does not imply `G.HasSpanningRigidPacking k`. -/
theorem lemma_three_one_false :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ), GuRigidPackingCondition G k → G.HasSpanningRigidPacking k) := by
  intro h
  exact not_counterexampleGraph12_hasSpanningRigidPacking_one
    (h (Fin 12) counterexampleGraph12 1 counterexampleGraph12_satisfies_gu_condition)

/-- For any planar rigid covering $\mathcal{C}$ of $V$, the induced edge sets $E_G(S)$
($S \in \mathcal{C}$) are pairwise disjoint subsets of $E(G)$, so the uncovered edge count plus
$\sum_{S \in \mathcal{C}} |E_G(S)|$ equals $|E(G)|$. -/
theorem card_edgeFinset_sdiff_biUnion_edgeFinsetOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {𝒞 : Finset (Finset V)}
    (h𝒞 : SimpleGraph.IsRigidCovering 𝒞) :
    (G.edgeFinset \ 𝒞.biUnion G.edgeFinsetOn).card + ∑ S ∈ 𝒞, (G.edgeFinsetOn S).card =
      G.edgeFinset.card := by
  have hpw : (𝒞 : Set (Finset V)).PairwiseDisjoint G.edgeFinsetOn := fun S₁ h₁ S₂ h₂ hne ↦
    G.disjoint_edgeFinsetOn_of_card_inter_le_one
      ((SimpleGraph.isRigidCovering_iff.mp h𝒞).2 h₁ h₂ hne)
  have hsub : 𝒞.biUnion G.edgeFinsetOn ⊆ G.edgeFinset :=
    Finset.biUnion_subset.mpr fun S _ ↦ G.edgeFinsetOn_subset_edgeFinset S
  rw [← Finset.card_biUnion hpw, Finset.card_sdiff_add_card_eq_card hsub]

/-- **Repaired Lovász--Yemini--Gu covering criterion** for spanning $2$-rigid $k$-packings:
for $|V| \ge 2$, a finite simple graph $G$ contains $k$ pairwise edge-disjoint spanning
$2$-rigid subgraphs if every planar rigid covering $\mathcal{C}$ of $V$ satisfies
$k(2|V| - 3) \le |E(G) \setminus \bigcup_{S \in \mathcal{C}} E_G(S)| +
k \sum_{S \in \mathcal{C}} (2|S| - 3)$. -/
theorem repaired_covering_packing_criterion {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcov : ∀ 𝒞 : Finset (Finset V),
      (∀ S ∈ 𝒞, 3 ≤ S.card) →
      ((𝒞 : Set (Finset V)).Pairwise fun S₁ S₂ ↦ (S₁ ∩ S₂).card ≤ 1) →
      k * (2 * Fintype.card V - 3) ≤
        (G.edgeFinset \ 𝒞.biUnion G.edgeFinsetOn).card + k * ∑ S ∈ 𝒞, (2 * S.card - 3)) :
    G.HasSpanningRigidPacking k := by
  refine SimpleGraph.hasSpanningRigidPacking_of_forall_covering hV fun 𝒞 h𝒞 ↦ ?_
  have h𝒞' := SimpleGraph.isRigidCovering_iff.mp h𝒞
  have h1 := hcov 𝒞 h𝒞'.1 h𝒞'.2
  have h2 := card_edgeFinset_sdiff_biUnion_edgeFinsetOn G h𝒞
  omega

end ErrataAndRepair

end Papers.arxiv_2404_06685
