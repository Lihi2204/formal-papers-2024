module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Profinite Completions, Cylinders, and Subtree Equivalences

Formalizes the vertex-chain space $\mathcal{T}$, basic cylinders $\mathcal{T}(v)$, strict
ancestor finsets $\mathbf{a}(v)$, profinite topology, cylinder $\sigma$-algebra $\mathcal{H}$,
and canonical subtree homeomorphisms from Section 2 of C. D. Sinclair,
"Electrostatics on branching processes" (`arXiv:2407.06433`).

## Main declarations

- `Papers.arxiv_2407_06433.DescendantChain`: infinite root-starting descendant chains.
- `Papers.arxiv_2407_06433.sectorCylinder`: basic clopen cylinder sets $\mathcal{T}(v)$.
- `Papers.arxiv_2407_06433.strictAncestorFinset`: strict ancestor finset $\mathbf{a}(v)$.
- `Papers.arxiv_2407_06433.subtreeChainEquiv`: homeomorphism from the profinite completion
  of the rooted subtree at `v` onto $\mathcal{T}(v)$.

## Source correspondence

Corresponds to `randomtree.tex`, Section 2 (lines 72–95).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set SimpleGraph Topology

namespace Papers.arxiv_2407_06433

/-! ### 1. Descendant chains, cylinders, and strict ancestors -/

section DescendantChains

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)

/-- An infinite descendant chain $\mathbf{v} = (v_n)_{n \ge 0}$ in a rooted tree `(G, o)`
starting at the root `o` with each $v_{n+1}$ a child of $v_n$. -/
@[ext]
structure DescendantChain where
  /-- Sequence of vertices along the ray. -/
  vert : ℕ → V
  /-- Every descendant chain begins at the root `o`. -/
  vert_zero : vert 0 = o
  /-- Each vertex along the ray is a child of its predecessor. -/
  isChild_succ : ∀ n : ℕ, hG.IsChild o (vert n) (vert (n + 1))

/-- Predicate stating that vertex `v` appears on the descendant chain `c` ($\mathbf{v} \mid v$). -/
@[expose]
def DescendantChain.AppearsIn {hG : G.IsTree} {o : V} (c : DescendantChain hG o) (v : V) : Prop :=
  ∃ n : ℕ, c.vert n = v

theorem DescendantChain.appearsIn_def {hG : G.IsTree} {o : V} (c : DescendantChain hG o)
    (v : V) : c.AppearsIn v ↔ ∃ n : ℕ, c.vert n = v := Iff.rfl

@[simp]
theorem DescendantChain.vertexLength_vert {hG : G.IsTree} {o : V} (c : DescendantChain hG o)
    (n : ℕ) : G.vertexLength o (c.vert n) = n := by
  induction n with
  | zero => rw [c.vert_zero, vertexLength_self]
  | succ n ih => rw [(c.isChild_succ n).vertexLength_eq, ih]

theorem DescendantChain.isAncestor_vert_of_le {hG : G.IsTree} {o : V} (c : DescendantChain hG o)
    {m n : ℕ} (hmn : m ≤ n) : hG.IsAncestor o (c.vert m) (c.vert n) := by
  induction hmn with
  | refl => exact hG.isAncestor_refl o _
  | @step k _ ih => exact hG.isAncestor_trans ih (c.isChild_succ k).isAncestor

theorem DescendantChain.vert_eq_of_isAncestor {hG : G.IsTree} {o : V} (c : DescendantChain hG o)
    {v : V} {n : ℕ} (hv : hG.IsAncestor o v (c.vert n)) :
    G.vertexLength o v ≤ n ∧ c.vert (G.vertexLength o v) = v := by
  induction n generalizing v with
  | zero =>
    rw [c.vert_zero, hG.isAncestor_root_iff] at hv
    subst hv
    simp [c.vert_zero]
  | succ n ih =>
    have hne : c.vert (n + 1) ≠ o := (c.isChild_succ n).ne_root
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hv with rfl | hpar
    · exact ⟨by simp, by simp⟩
    · have hpeq : hG.treeParent o (c.vert (n + 1)) = c.vert n :=
        hG.isAncestor_treeParent_of_isChild (c.isChild_succ n)
      rw [hpeq] at hpar
      obtain ⟨hle, heq⟩ := ih hpar
      exact ⟨hle.trans (Nat.le_succ n), heq⟩

theorem DescendantChain.appearsIn_iff_vert_vertexLength {hG : G.IsTree} {o : V}
    (c : DescendantChain hG o) (v : V) :
    c.AppearsIn v ↔ c.vert (G.vertexLength o v) = v := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [c.vertexLength_vert]
  · intro h
    exact ⟨G.vertexLength o v, h⟩

/-- The cylinder set $\mathcal{T}(v) = \{\mathbf{v} \in \mathcal{T} : \mathbf{v} \mid v\}$
of descendant chains passing through `v`. -/
@[expose]
def sectorCylinder (v : V) : Set (DescendantChain hG o) :=
  {c | c.AppearsIn v}

theorem sectorCylinder_def (v : V) : sectorCylinder hG o v = {c | c.AppearsIn v} := rfl

@[simp]
theorem mem_sectorCylinder_iff {v : V} {c : DescendantChain hG o} :
    c ∈ sectorCylinder hG o v ↔ c.AppearsIn v := Iff.rfl

theorem mem_sectorCylinder_iff_vert {v : V} {c : DescendantChain hG o} :
    c ∈ sectorCylinder hG o v ↔ c.vert (G.vertexLength o v) = v :=
  c.appearsIn_iff_vert_vertexLength v

@[simp]
theorem sectorCylinder_root : sectorCylinder hG o o = Set.univ := by
  ext c
  rw [mem_sectorCylinder_iff_vert, vertexLength_self, c.vert_zero]
  simp

theorem sectorCylinder_subset_of_isAncestor {u v : V} (huv : hG.IsAncestor o u v) :
    sectorCylinder hG o v ⊆ sectorCylinder hG o u := by
  intro c hc
  rw [mem_sectorCylinder_iff_vert] at hc ⊢
  have hv_anc : hG.IsAncestor o u (c.vert (G.vertexLength o v)) := by rwa [hc]
  exact (c.vert_eq_of_isAncestor hv_anc).2

theorem isAncestor_of_mem_sectorCylinder {c : DescendantChain hG o} {u v : V}
    (hu : c ∈ sectorCylinder hG o u) (hv : c ∈ sectorCylinder hG o v)
    (hlen : G.vertexLength o u ≤ G.vertexLength o v) : hG.IsAncestor o u v := by
  rw [mem_sectorCylinder_iff_vert] at hu hv
  rw [← hu, ← hv]
  exact c.isAncestor_vert_of_le hlen

theorem sectorCylinder_inter_subset_or_disjoint (u v : V) :
    sectorCylinder hG o u ⊆ sectorCylinder hG o v ∨
      sectorCylinder hG o v ⊆ sectorCylinder hG o u ∨
      Disjoint (sectorCylinder hG o u) (sectorCylinder hG o v) := by
  by_cases hne : (sectorCylinder hG o u ∩ sectorCylinder hG o v).Nonempty
  · obtain ⟨c, hcu, hcv⟩ := hne
    rcases le_total (G.vertexLength o u) (G.vertexLength o v) with hle | hle
    · exact Or.inr (Or.inl (sectorCylinder_subset_of_isAncestor hG o
        (isAncestor_of_mem_sectorCylinder hG o hcu hcv hle)))
    · exact Or.inl (sectorCylinder_subset_of_isAncestor hG o
        (isAncestor_of_mem_sectorCylinder hG o hcv hcu hle))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Or.inr (Or.inr (Set.disjoint_iff_inter_eq_empty.mpr hne))

theorem disjoint_sectorCylinder_of_isChild_ne {u w₁ w₂ : V}
    (h₁ : hG.IsChild o u w₁) (h₂ : hG.IsChild o u w₂) (hne : w₁ ≠ w₂) :
    Disjoint (sectorCylinder hG o w₁) (sectorCylinder hG o w₂) := by
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_sectorCylinder_iff_vert, h₁.vertexLength_eq] at hc₁
  rw [mem_sectorCylinder_iff_vert, h₂.vertexLength_eq] at hc₂
  exact hne (hc₁.symm.trans hc₂)

theorem sectorCylinder_eq_biUnion_children (v : V) :
    sectorCylinder hG o v = ⋃ w ∈ hG.children o v, sectorCylinder hG o w := by
  ext c
  simp only [mem_sectorCylinder_iff_vert, Set.mem_iUnion, IsTree.mem_children_iff, exists_prop]
  constructor
  · intro hv
    refine ⟨c.vert (G.vertexLength o v + 1), ?_, ?_⟩
    · simpa [hv] using c.isChild_succ (G.vertexLength o v)
    · rw [c.vertexLength_vert]
  · rintro ⟨w, hw, hw_mem⟩
    have hanc : hG.IsAncestor o v w := hw.isAncestor
    rw [← hw_mem] at hanc
    exact (c.vert_eq_of_isAncestor hanc).2

/-- The finite set of strict ancestors $\mathbf{a}(v)$ of `v` in `(G, o)`. -/
@[expose]
def strictAncestorFinset [DecidableEq V] (v : V) : Finset V :=
  (hG.ancestorFinset o v).erase v

theorem strictAncestorFinset_def [DecidableEq V] (v : V) :
    strictAncestorFinset hG o v = (hG.ancestorFinset o v).erase v := rfl

@[simp]
theorem mem_strictAncestorFinset_iff [DecidableEq V] {u v : V} :
    u ∈ strictAncestorFinset hG o v ↔ hG.IsAncestor o u v ∧ u ≠ v := by
  simp [strictAncestorFinset_def, and_comm]

@[simp]
theorem strictAncestorFinset_root [DecidableEq V] :
    strictAncestorFinset hG o o = ∅ := by
  simp [strictAncestorFinset_def]

theorem strictAncestorFinset_of_isChild [DecidableEq V] {u v : V} (h : hG.IsChild o u v) :
    strictAncestorFinset hG o v = insert u (strictAncestorFinset hG o u) := by
  ext a
  simp only [mem_strictAncestorFinset_iff, Finset.mem_insert]
  constructor
  · rintro ⟨ha, hne⟩
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent h.ne_root).mp ha with rfl | hpar
    · exact (hne rfl).elim
    · rw [hG.isAncestor_treeParent_of_isChild h] at hpar
      by_cases hau : a = u
      · exact Or.inl hau
      · exact Or.inr ⟨hpar, hau⟩
  · rintro (rfl | ⟨ha, hau⟩)
    · exact ⟨h.isAncestor, h.ne⟩
    · refine ⟨hG.isAncestor_trans ha h.isAncestor, ?_⟩
      rintro rfl
      exact h.ne (hG.isAncestor_antisymm h.isAncestor ha)

theorem card_strictAncestorFinset [DecidableEq V] (v : V) :
    (strictAncestorFinset hG o v).card = G.vertexLength o v := by
  rw [strictAncestorFinset_def, Finset.card_erase_of_mem (by simp), hG.card_ancestorFinset]
  omega

end DescendantChains

/-! ### 2. Profinite topology and cylinder $\sigma$-algebra -/

section TopologyAndBorel

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)

/-- Profinite topology on `DescendantChain hG o` generated by cylinder sets
$\{\mathcal{T}(v) : v \in V\}$. -/
instance instTopologicalSpaceDescendantChain : TopologicalSpace (DescendantChain hG o) :=
  TopologicalSpace.generateFrom (Set.range (sectorCylinder hG o))

/-- Cylinder $\sigma$-algebra $\mathcal{H}$ on `DescendantChain hG o` generated by
$\{\mathcal{T}(v) : v \in V\}$. -/
instance instMeasurableSpaceDescendantChain : MeasurableSpace (DescendantChain hG o) :=
  MeasurableSpace.generateFrom (Set.range (sectorCylinder hG o))

theorem isOpen_sectorCylinder (v : V) : IsOpen (sectorCylinder hG o v) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, rfl⟩

theorem measurableSet_sectorCylinder (v : V) : MeasurableSet (sectorCylinder hG o v) :=
  MeasurableSpace.measurableSet_generateFrom ⟨v, rfl⟩

private def ballIdxEquiv [G.LocallyFinite] (n : ℕ) :
    ↥(hG.ballFinset o n) ≃ Fin (hG.ballFinset o n).card :=
  (hG.ballFinset o n).equivFin

private def chainEmbed [G.LocallyFinite] (c : DescendantChain hG o) :
    Π n : ℕ, Fin (hG.ballFinset o n).card :=
  fun n ↦ ballIdxEquiv hG o n ⟨c.vert n, (hG.mem_ballFinset_iff).mpr (by simp)⟩

private def ballVert [G.LocallyFinite] (n : ℕ) (i : Fin (hG.ballFinset o n).card) : V :=
  ((ballIdxEquiv hG o n).symm i).1

private lemma ballVert_chainEmbed [G.LocallyFinite] (c : DescendantChain hG o) (n : ℕ) :
    ballVert hG o n (chainEmbed hG o c n) = c.vert n := by
  simp [ballVert, chainEmbed]

private lemma chainEmbed_injective [G.LocallyFinite] : Function.Injective (chainEmbed hG o) := by
  intro c₁ c₂ h
  ext n
  have := congrArg (ballVert hG o n) (congr_fun h n)
  simpa [ballVert_chainEmbed] using this

private lemma preimage_proj_singleton [G.LocallyFinite] (n : ℕ)
    (i : Fin (hG.ballFinset o n).card) :
    (fun c : DescendantChain hG o ↦ chainEmbed hG o c n) ⁻¹' {i} =
      if G.vertexLength o (ballVert hG o n i) = n then
        sectorCylinder hG o (ballVert hG o n i)
      else ∅ := by
  ext c
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  split_ifs with hlen
  · rw [mem_sectorCylinder_iff_vert, hlen]
    constructor
    · intro h
      have := congrArg (ballVert hG o n) h
      simpa [ballVert_chainEmbed] using this
    · intro h
      have h1 : (⟨c.vert n, (hG.mem_ballFinset_iff).mpr (by simp)⟩ : ↥(hG.ballFinset o n)) =
          (ballIdxEquiv hG o n).symm i := Subtype.ext h
      simpa [chainEmbed] using congrArg (ballIdxEquiv hG o n) h1
  · simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    have hv := congrArg (ballVert hG o n) h
    rw [ballVert_chainEmbed] at hv
    apply hlen
    rw [← hv, c.vertexLength_vert]

private lemma continuous_chainEmbed [G.LocallyFinite] : Continuous (chainEmbed hG o) := by
  refine continuous_pi fun n ↦ ?_
  rw [continuous_discrete_rng]
  intro i
  rw [preimage_proj_singleton]
  split_ifs
  · exact isOpen_sectorCylinder hG o _
  · exact isOpen_empty

private lemma topology_eq_induced_chainEmbed [G.LocallyFinite] :
    instTopologicalSpaceDescendantChain hG o =
      TopologicalSpace.induced (chainEmbed hG o) Pi.topologicalSpace := by
  refine le_antisymm ?_ ?_
  · exact continuous_iff_le_induced.mp (continuous_chainEmbed hG o)
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro s ⟨v, rfl⟩
    let n := G.vertexLength o v
    let iv : Fin (hG.ballFinset o n).card :=
      ballIdxEquiv hG o n ⟨v, (hG.mem_ballFinset_iff).mpr le_rfl⟩
    refine ⟨(fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y n) ⁻¹' {iv}, ?_, ?_⟩
    · exact (isOpen_discrete _).preimage (continuous_apply n)
    · ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_sectorCylinder_iff_vert]
      constructor
      · intro h
        have hv := congrArg (ballVert hG o n) h
        rw [ballVert_chainEmbed] at hv
        have hiv : ballVert hG o n iv = v := by simp [ballVert, iv]
        exact hv.trans hiv
      · intro h
        have h1 : (⟨c.vert n, (hG.mem_ballFinset_iff).mpr (by simp)⟩ : ↥(hG.ballFinset o n)) =
            ⟨v, (hG.mem_ballFinset_iff).mpr le_rfl⟩ := Subtype.ext h
        simpa [chainEmbed, iv] using congrArg (ballIdxEquiv hG o n) h1

private lemma range_chainEmbed_eq [G.LocallyFinite] :
    Set.range (chainEmbed hG o) =
      ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y 0) ⁻¹'
        {i | ballVert hG o 0 i = o}) ∩
      ⋂ n : ℕ, (fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
        {p | hG.IsChild o (ballVert hG o n p.1) (ballVert hG o (n + 1) p.2)} := by
  ext y
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨by simp [ballVert_chainEmbed, c.vert_zero], fun n ↦ by
      simp [ballVert_chainEmbed, c.isChild_succ]⟩
  · rintro ⟨h0, hsucc⟩
    refine ⟨⟨fun n ↦ ballVert hG o n (y n), h0, hsucc⟩, ?_⟩
    ext n
    simp [chainEmbed, ballVert]

private lemma isClosed_range_chainEmbed [G.LocallyFinite] :
    IsClosed (Set.range (chainEmbed hG o)) := by
  rw [range_chainEmbed_eq]
  refine IsClosed.inter ((isClosed_discrete _).preimage (continuous_apply 0))
    (isClosed_iInter fun n ↦ (isClosed_discrete _).preimage ?_)
  exact (continuous_apply n).prodMk (continuous_apply (n + 1))

private lemma isClosedEmbedding_chainEmbed [G.LocallyFinite] :
    IsClosedEmbedding (chainEmbed hG o) :=
  { toIsEmbedding :=
      { eq_induced := topology_eq_induced_chainEmbed hG o
        injective := chainEmbed_injective hG o }
    isClosed_range := isClosed_range_chainEmbed hG o }

theorem t2Space_descendantChain [G.LocallyFinite] : T2Space (DescendantChain hG o) :=
  (isClosedEmbedding_chainEmbed hG o).isEmbedding.t2Space

theorem compactSpace_descendantChain [G.LocallyFinite] : CompactSpace (DescendantChain hG o) :=
  (isClosedEmbedding_chainEmbed hG o).compactSpace

theorem totallyDisconnectedSpace_descendantChain [G.LocallyFinite] :
    TotallyDisconnectedSpace (DescendantChain hG o) :=
  (totallyDisconnectedSpace_iff _).mpr
    ((isClosedEmbedding_chainEmbed hG o).isEmbedding.isTotallyDisconnected_image.mp
      fun _ _ ht ↦ TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) ht)

theorem secondCountableTopology_descendantChain [G.LocallyFinite] :
    SecondCountableTopology (DescendantChain hG o) :=
  (isClosedEmbedding_chainEmbed hG o).isEmbedding.secondCountableTopology

/-- When `G` is locally finite, `DescendantChain hG o` is Hausdorff (`T2Space`). -/
instance instT2SpaceDescendantChain [G.LocallyFinite] : T2Space (DescendantChain hG o) :=
  t2Space_descendantChain hG o

/-- When `G` is locally finite, `DescendantChain hG o` is compact (`CompactSpace`). -/
instance instCompactSpaceDescendantChain [G.LocallyFinite] :
    CompactSpace (DescendantChain hG o) :=
  compactSpace_descendantChain hG o

/-- When `G` is locally finite, `DescendantChain hG o` is totally disconnected. -/
instance instTotallyDisconnectedSpaceDescendantChain [G.LocallyFinite] :
    TotallyDisconnectedSpace (DescendantChain hG o) :=
  totallyDisconnectedSpace_descendantChain hG o

/-- When `G` is locally finite, `DescendantChain hG o` is second-countable. -/
instance instSecondCountableTopologyDescendantChain [G.LocallyFinite] :
    SecondCountableTopology (DescendantChain hG o) :=
  secondCountableTopology_descendantChain hG o

/-- The cylinder $\sigma$-algebra $\mathcal{H}$ coincides with the Borel $\sigma$-algebra
on `DescendantChain hG o`. -/
instance instBorelSpaceDescendantChain [G.LocallyFinite] :
    BorelSpace (DescendantChain hG o) :=
  ⟨(borel_eq_generateFrom_of_subbasis (s := Set.range (sectorCylinder hG o)) rfl).symm⟩

theorem isClosed_sectorCylinder [G.LocallyFinite] (v : V) : IsClosed (sectorCylinder hG o v) := by
  let n := G.vertexLength o v
  let iv : Fin (hG.ballFinset o n).card :=
    ballIdxEquiv hG o n ⟨v, (hG.mem_ballFinset_iff).mpr le_rfl⟩
  have heq : sectorCylinder hG o v =
      (fun c : DescendantChain hG o ↦ chainEmbed hG o c n) ⁻¹' {iv} := by
    rw [preimage_proj_singleton]
    have hball : ballVert hG o n iv = v := by simp [ballVert, iv]
    simp [hball, n]
  rw [heq]
  exact (isClosed_discrete {iv}).preimage ((continuous_apply n).comp (continuous_chainEmbed hG o))

theorem isClopen_sectorCylinder [G.LocallyFinite] (v : V) : IsClopen (sectorCylinder hG o v) :=
  ⟨isClosed_sectorCylinder hG o v, isOpen_sectorCylinder hG o v⟩

end TopologyAndBorel

/-! ### 3. Nonemptiness and canonical descendant chain -/

section CanonicalChain

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)

private noncomputable def defaultChainStep (hne : ∀ v : V, (hG.children o v).Nonempty)
    (v : V) : V :=
  Classical.choose (hne v)

private noncomputable def defaultChainSeq (hne : ∀ v : V, (hG.children o v).Nonempty) : ℕ → V
  | 0 => o
  | n + 1 => defaultChainStep hG o hne (defaultChainSeq hne n)

/-- Canonical inhabitant of `DescendantChain hG o` when no vertex is terminal. -/
def canonicalDescendantChain (hne : ∀ v : V, (hG.children o v).Nonempty) :
    DescendantChain hG o where
  vert := defaultChainSeq hG o hne
  vert_zero := rfl
  isChild_succ n := Classical.choose_spec (hne (defaultChainSeq hG o hne n))

/-- When no vertex is terminal, `DescendantChain hG o` is nonempty. -/
theorem nonempty_descendantChain (hne : ∀ v : V, (hG.children o v).Nonempty) :
    Nonempty (DescendantChain hG o) :=
  ⟨canonicalDescendantChain hG o hne⟩

end CanonicalChain

/-! ### 4. Rooted subtrees and homeomorphism onto $\mathcal{T}(v)$ -/

section Subtrees

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o v : V)

/-- Induced subtree graph on the sector `hG.sector o v` below `v`. -/
@[expose]
def subtreeGraph : SimpleGraph (hG.sector o v) :=
  G.induce (hG.sector o v)

/-- The root vertex `v` viewed in `hG.sector o v`. -/
@[expose]
def subtreeRoot : hG.sector o v :=
  ⟨v, hG.self_mem_sector o v⟩

private lemma mem_sector_of_mem_uniquePath_sector {x z : V} (hx : x ∈ hG.sector o v)
    (hz : z ∈ (hG.uniquePath v x).support) : z ∈ hG.sector o v := by
  have h1 : G.dist o v + G.dist v x = G.dist o x :=
    hG.isAncestor_iff_dist_add_dist_eq.mp hx
  have h2 : G.dist v z + G.dist z x = G.dist v x :=
    hG.dist_add_dist_eq_of_mem_uniquePath_support hz
  have ht1 : G.dist o x ≤ G.dist o z + G.dist z x := hG.connected.dist_triangle
  have ht2 : G.dist o z ≤ G.dist o v + G.dist v z := hG.connected.dist_triangle
  exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

/-- The induced graph on `hG.sector o v` is a tree. -/
theorem isTree_subtreeGraph : (subtreeGraph hG o v).IsTree := by
  have : Nonempty (hG.sector o v) := ⟨subtreeRoot hG o v⟩
  refine ⟨⟨fun x y ↦ ?_⟩, hG.isAcyclic.induce (hG.sector o v)⟩
  have hwalk : ∀ w : hG.sector o v, (subtreeGraph hG o v).Reachable (subtreeRoot hG o v) w := by
    intro w
    refine ⟨(hG.uniquePath v w.1).induce (hG.sector o v) fun z hz ↦
      mem_sector_of_mem_uniquePath_sector hG o v w.2 hz⟩
  exact (hwalk x).symm.trans (hwalk y)

instance instLocallyFiniteSubtreeGraph [G.LocallyFinite] :
    (subtreeGraph hG o v).LocallyFinite := by
  intro x
  have hfin : ((subtreeGraph hG o v).neighborSet x).Finite := by
    refine ((Set.toFinite (G.neighborSet x.1)).preimage Subtype.val_injective.injOn).subset ?_
    intro y hy
    exact hy
  exact hfin.fintype

private lemma dist_subtreeRoot (x : hG.sector o v) :
    (subtreeGraph hG o v).dist (subtreeRoot hG o v) x = G.dist v x.1 := by
  refine le_antisymm ?_ ?_
  · let w := (hG.uniquePath v x.1).induce (hG.sector o v) fun z hz ↦
      mem_sector_of_mem_uniquePath_sector hG o v x.2 hz
    have hlen : w.length = G.dist v x.1 := by
      have hm := (Walk.length_map (Embedding.induce (hG.sector o v)).toHom w).symm.trans
        (congrArg Walk.length (Walk.map_induce (hG.uniquePath v x.1) fun z hz ↦
          mem_sector_of_mem_uniquePath_sector hG o v x.2 hz))
      exact hm.trans (hG.uniquePath_length_eq_dist v x.1)
    exact hlen ▸ SimpleGraph.dist_le w
  · let hom : subtreeGraph hG o v →g G := ⟨Subtype.val, fun h ↦ h⟩
    exact SimpleGraph.Hom.dist_le hom
      ((isTree_subtreeGraph hG o v).connected (subtreeRoot hG o v) x)

theorem subtreeIsChild_iff {x y : hG.sector o v} :
    (isTree_subtreeGraph hG o v).IsChild (subtreeRoot hG o v) x y ↔ hG.IsChild o x.1 y.1 := by
  rw [(isTree_subtreeGraph hG o v).isChild_iff_adj_and_dist_eq,
    hG.isChild_iff_adj_and_dist_eq, dist_subtreeRoot, dist_subtreeRoot]
  have hx : G.dist o v + G.dist v x.1 = G.dist o x.1 :=
    hG.isAncestor_iff_dist_add_dist_eq.mp x.2
  have hy : G.dist o v + G.dist v y.1 = G.dist o y.1 :=
    hG.isAncestor_iff_dist_add_dist_eq.mp y.2
  refine ⟨fun ⟨hadj, hdist⟩ ↦ ⟨hadj, by omega⟩, fun ⟨hadj, hdist⟩ ↦ ⟨hadj, by omega⟩⟩

theorem subtreeChildren_nonempty (hne : ∀ u : V, (hG.children o u).Nonempty)
    (x : hG.sector o v) :
    ((isTree_subtreeGraph hG o v).children (subtreeRoot hG o v) x).Nonempty := by
  obtain ⟨w, hw⟩ := hne x.1
  have hw_sec : w ∈ hG.sector o v := hG.isAncestor_trans x.2 hw.isAncestor
  exact ⟨⟨w, hw_sec⟩, (subtreeIsChild_iff hG o v).mpr hw⟩

theorem subtreeChildrenFinset_card [G.LocallyFinite] (x : hG.sector o v) :
    ((isTree_subtreeGraph hG o v).childrenFinset (subtreeRoot hG o v) x).card =
      (hG.childrenFinset o x.1).card := by
  classical
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun a _ b _ h ↦ Subtype.ext h) ?_
  · intro y hy
    rw [IsTree.mem_childrenFinset_iff] at hy ⊢
    exact (subtreeIsChild_iff hG o v).mp hy
  · intro w hw
    rw [IsTree.mem_childrenFinset_iff] at hw
    have hw_sec : w ∈ hG.sector o v := hG.isAncestor_trans x.2 hw.isAncestor
    exact ⟨⟨w, hw_sec⟩,
      ((isTree_subtreeGraph hG o v).mem_childrenFinset_iff).mpr
        ((subtreeIsChild_iff hG o v).mpr hw), rfl⟩

private lemma walk_getVert_dist_eq (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (k : ℕ) (hk : k ≤ p.length) :
    G.dist a (p.getVert k) = k := by
  have hwalk_le : ∀ {u w : V} (q : G.Walk u w) (j : ℕ), j ≤ q.length →
      G.dist u (q.getVert j) ≤ j ∧ G.dist (q.getVert j) w ≤ q.length - j := by
    intro u w q
    induction q with
    | nil =>
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp
    | @cons x y z hxy tail ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [Walk.getVert_zero, dist_self, Nat.zero_le, Walk.length_cons, Nat.sub_zero,
          true_and]
        exact SimpleGraph.dist_le (Walk.cons hxy tail)
      | succ j =>
        have hj' : j ≤ tail.length := by simp at hj; omega
        obtain ⟨ih1, ih2⟩ := ih j hj'
        refine ⟨?_, ?_⟩
        · have htri : G.dist x (tail.getVert j) ≤ G.dist x y + G.dist y (tail.getVert j) :=
            hG.connected.dist_triangle
          have h1 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
          rw [Walk.getVert_cons_succ]
          omega
        · simpa [Walk.getVert_cons_succ, Walk.length_cons] using ih2
  obtain ⟨h1, h2⟩ := hwalk_le p k hk
  have htri : G.dist a b ≤ G.dist a (p.getVert k) + G.dist (p.getVert k) b :=
    hG.connected.dist_triangle
  omega

/-- Canonical continuous injection of the subtree's descendant chains into
`DescendantChain hG o`. -/
def subtreeChainEmb (c : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)) :
    DescendantChain hG o where
  vert n :=
    if n ≤ G.vertexLength o v then (hG.uniquePath o v).getVert n
    else (c.vert (n - G.vertexLength o v)).1
  vert_zero := by simp
  isChild_succ n := by
    by_cases h1 : n + 1 ≤ G.vertexLength o v
    · have hn : n ≤ G.vertexLength o v := Nat.le_of_succ_le h1
      simp only [hn, h1, ↓reduceIte]
      have hlen : (hG.uniquePath o v).length = G.vertexLength o v :=
        hG.uniquePath_length_eq_dist o v
      have hadj : G.Adj ((hG.uniquePath o v).getVert n) ((hG.uniquePath o v).getVert (n + 1)) :=
        (hG.uniquePath o v).adj_getVert_succ (by omega)
      have hd1 := walk_getVert_dist_eq hG (hG.uniquePath o v) hlen n (by omega)
      have hd2 := walk_getVert_dist_eq hG (hG.uniquePath o v) hlen (n + 1) (by omega)
      exact hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by omega⟩
    · have hn : G.vertexLength o v ≤ n := by omega
      by_cases h2 : n ≤ G.vertexLength o v
      · have hne : n = G.vertexLength o v := le_antisymm h2 hn
        simp only [h2, h1, ↓reduceIte]
        have hlen : (hG.uniquePath o v).length = G.vertexLength o v :=
          hG.uniquePath_length_eq_dist o v
        have hv_eq : (hG.uniquePath o v).getVert n = v := by
          rw [hne, ← hlen, Walk.getVert_length]
        have hsub : n + 1 - G.vertexLength o v = 1 := by omega
        have hstep := (subtreeIsChild_iff hG o v).mp (c.isChild_succ 0)
        have hc0 : (c.vert 0).1 = v := by rw [c.vert_zero]; rfl
        rw [hv_eq, hsub]
        simpa [hc0] using hstep
      · simp only [h2, h1, ↓reduceIte]
        have hsub : n + 1 - G.vertexLength o v = (n - G.vertexLength o v) + 1 := by omega
        rw [hsub]
        exact (subtreeIsChild_iff hG o v).mp (c.isChild_succ (n - G.vertexLength o v))

theorem range_subtreeChainEmb :
    Set.range (subtreeChainEmb hG o v) = sectorCylinder hG o v := by
  ext c
  simp only [Set.mem_range, mem_sectorCylinder_iff_vert]
  constructor
  · rintro ⟨c', rfl⟩
    simp only [subtreeChainEmb, le_rfl, ↓reduceIte]
    rw [vertexLength_def, ← hG.uniquePath_length_eq_dist o v, Walk.getVert_length]
  · intro hcv
    let c' : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) :=
      { vert := fun n ↦
          ⟨c.vert (G.vertexLength o v + n), by
            have hanc : hG.IsAncestor o (c.vert (G.vertexLength o v))
                (c.vert (G.vertexLength o v + n)) :=
              c.isAncestor_vert_of_le (Nat.le_add_right _ _)
            rwa [hcv] at hanc⟩
        vert_zero := Subtype.ext (by simpa [subtreeRoot] using hcv)
        isChild_succ := fun n ↦ (subtreeIsChild_iff hG o v).mpr (c.isChild_succ _) }
    refine ⟨c', ?_⟩
    ext n
    dsimp only [subtreeChainEmb, c']
    split_ifs with hn
    · have hlen : (hG.uniquePath o v).length = G.vertexLength o v :=
        hG.uniquePath_length_eq_dist o v
      have hd := walk_getVert_dist_eq hG (hG.uniquePath o v) hlen n (by omega)
      have hanc_v : hG.IsAncestor o ((hG.uniquePath o v).getVert n) v := by
        rw [hG.isAncestor_def]
        exact (hG.uniquePath o v).getVert_mem_support n
      have hanc_c : hG.IsAncestor o ((hG.uniquePath o v).getVert n)
          (c.vert (G.vertexLength o v)) := by rwa [hcv]
      have hveq := (c.vert_eq_of_isAncestor hanc_c).2
      have hlen_vert : G.vertexLength o ((hG.uniquePath o v).getVert n) = n := hd
      rw [hlen_vert] at hveq
      exact hveq.symm
    · have hadd : G.vertexLength o v + (n - G.vertexLength o v) = n := by omega
      rw [hadd]

theorem subtreeChainEmb_injective : Function.Injective (subtreeChainEmb hG o v) := by
  intro c₁ c₂ h
  ext n
  have := congrArg (fun c : DescendantChain hG o ↦ c.vert (G.vertexLength o v + n + 1)) h
  have hnot : ¬ G.vertexLength o v + n + 1 ≤ G.vertexLength o v := by omega
  dsimp only [subtreeChainEmb] at this
  simp only [hnot, ↓reduceIte] at this
  have hsub : G.vertexLength o v + n + 1 - G.vertexLength o v = n + 1 := by omega
  rw [hsub] at this
  have h1 := c₁.isChild_succ n
  have h2 := c₂.isChild_succ n
  have hp := (subtreeIsChild_iff hG o v).mp h1
  have hp' := (subtreeIsChild_iff hG o v).mp h2
  have heq1 := hG.isAncestor_treeParent_of_isChild hp
  have heq2 := hG.isAncestor_treeParent_of_isChild hp'
  rw [this] at heq1
  exact heq1.symm.trans heq2

theorem subtreeChainEmb_vert_of_le
    (c : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v))
    {n : ℕ} (hn : n ≤ G.vertexLength o v) :
    (subtreeChainEmb hG o v c).vert n = (hG.uniquePath o v).getVert n := by
  unfold subtreeChainEmb
  simp [hn]

theorem subtreeChainEmb_vert_of_gt
    (c : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v))
    {n : ℕ} (hn : G.vertexLength o v < n) :
    (subtreeChainEmb hG o v c).vert n = (c.vert (n - G.vertexLength o v)).1 := by
  unfold subtreeChainEmb
  have hnot : ¬ n ≤ G.vertexLength o v := by omega
  simp [hnot]

theorem subtreeChainEmb_preimage_sectorCylinder_of_mem_sector {w : V} (hwv : w ∈ hG.sector o v) :
    subtreeChainEmb hG o v ⁻¹' sectorCylinder hG o w =
      sectorCylinder (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) ⟨w, hwv⟩ := by
  ext c
  simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert]
  have hlen : G.vertexLength o w =
      G.vertexLength o v +
        (subtreeGraph hG o v).vertexLength (subtreeRoot hG o v) ⟨w, hwv⟩ := by
    simp only [vertexLength_def, dist_subtreeRoot]
    exact (hG.isAncestor_iff_dist_add_dist_eq.mp hwv).symm
  rw [hlen]
  by_cases hz : (subtreeGraph hG o v).vertexLength (subtreeRoot hG o v) ⟨w, hwv⟩ = 0
  · have hw_eq : (⟨w, hwv⟩ : hG.sector o v) = subtreeRoot hG o v :=
      (isTree_subtreeGraph hG o v).vertexLength_eq_zero_iff.mp hz
    have hwv_eq : w = v := congrArg Subtype.val hw_eq
    subst hwv_eq
    rw [hz, Nat.add_zero, subtreeChainEmb_vert_of_le hG o w c le_rfl]
    have hc0 : c.vert 0 = ⟨w, hwv⟩ := by rw [c.vert_zero]; rfl
    rw [hc0]
    exact iff_of_true
      (by rw [vertexLength_def, ← hG.uniquePath_length_eq_dist o w, Walk.getVert_length]) rfl
  · have hlt : G.vertexLength o v <
        G.vertexLength o v +
          (subtreeGraph hG o v).vertexLength (subtreeRoot hG o v) ⟨w, hwv⟩ := by omega
    rw [subtreeChainEmb_vert_of_gt hG o v c hlt, Nat.add_sub_cancel_left]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

theorem subtreeChainEmb_preimage_sectorCylinder_of_isAncestor {w : V}
    (hw_anc : hG.IsAncestor o w v) :
    subtreeChainEmb hG o v ⁻¹' sectorCylinder hG o w = Set.univ := by
  ext c
  simp only [Set.mem_preimage, Set.mem_univ, iff_true]
  refine sectorCylinder_subset_of_isAncestor hG o hw_anc ?_
  rw [← range_subtreeChainEmb hG o v]
  exact ⟨c, rfl⟩

theorem subtreeChainEmb_preimage_sectorCylinder_of_not_mem {w : V}
    (hwv : w ∉ hG.sector o v) (hw_anc : ¬ hG.IsAncestor o w v) :
    subtreeChainEmb hG o v ⁻¹' sectorCylinder hG o w = ∅ := by
  ext c
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hmem_v : subtreeChainEmb hG o v c ∈ sectorCylinder hG o v := by
    rw [← range_subtreeChainEmb hG o v]
    exact ⟨c, rfl⟩
  rcases le_total (G.vertexLength o w) (G.vertexLength o v) with hle | hle
  · exact hw_anc (isAncestor_of_mem_sectorCylinder hG o hmem hmem_v hle)
  · exact hwv (isAncestor_of_mem_sectorCylinder hG o hmem_v hmem hle)

private lemma continuous_subtreeChainToSub :
    Continuous (fun c : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) ↦
      (⟨subtreeChainEmb hG o v c, range_subtreeChainEmb hG o v ▸ ⟨c, rfl⟩⟩ :
        sectorCylinder hG o v)) := by
  refine Continuous.subtype_mk (continuous_generateFrom_iff.mpr ?_) _
  rintro s ⟨w, rfl⟩
  show IsOpen (subtreeChainEmb hG o v ⁻¹' sectorCylinder hG o w)
  by_cases hwv : w ∈ hG.sector o v
  · rw [subtreeChainEmb_preimage_sectorCylinder_of_mem_sector hG o v hwv]
    exact isOpen_sectorCylinder _ _ _
  · by_cases hw_anc : hG.IsAncestor o w v
    · rw [subtreeChainEmb_preimage_sectorCylinder_of_isAncestor hG o v hw_anc]
      exact isOpen_univ
    · rw [subtreeChainEmb_preimage_sectorCylinder_of_not_mem hG o v hwv hw_anc]
      exact isOpen_empty

private lemma bijective_subtreeChainToSub :
    Function.Bijective
      (fun c : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) ↦
        (⟨subtreeChainEmb hG o v c, range_subtreeChainEmb hG o v ▸ ⟨c, rfl⟩⟩ :
          sectorCylinder hG o v)) := by
  refine ⟨fun c₁ c₂ h ↦ subtreeChainEmb_injective hG o v (congrArg Subtype.val h), ?_⟩
  rintro ⟨c, hc⟩
  rw [← range_subtreeChainEmb hG o v] at hc
  obtain ⟨c', rfl⟩ := hc
  exact ⟨c', rfl⟩

/-- Canonical homeomorphism from the profinite completion of the subtree at `v` onto
the cylinder $\mathcal{T}(v)$. -/
def subtreeChainEquiv [G.LocallyFinite] :
    DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) ≃ₜ sectorCylinder hG o v :=
  (continuous_subtreeChainToSub hG o v).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_subtreeChainToSub hG o v))

@[simp]
theorem subtreeChainEquiv_apply [G.LocallyFinite]
    (c : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)) :
    (subtreeChainEquiv hG o v c : DescendantChain hG o) = subtreeChainEmb hG o v c := by
  unfold subtreeChainEquiv
  rfl

private lemma dist_subtree_le_of_isAncestor {x y : hG.sector o v}
    (hxy : hG.IsAncestor o x.1 y.1) :
    (subtreeGraph hG o v).dist x y ≤ G.dist x.1 y.1 := by
  have hin : ∀ z ∈ (hG.uniquePath x.1 y.1).support, z ∈ hG.sector o v := by
    intro z hz
    have hox : G.dist o v + G.dist v x.1 = G.dist o x.1 :=
      hG.isAncestor_iff_dist_add_dist_eq.mp x.2
    have hxy_d : G.dist o x.1 + G.dist x.1 y.1 = G.dist o y.1 :=
      hG.isAncestor_iff_dist_add_dist_eq.mp hxy
    have hzx : G.dist x.1 z + G.dist z y.1 = G.dist x.1 y.1 :=
      hG.dist_add_dist_eq_of_mem_uniquePath_support hz
    have ht1 : G.dist o y.1 ≤ G.dist o z + G.dist z y.1 := hG.connected.dist_triangle
    have ht2 : G.dist o z ≤ G.dist o v + G.dist v z := hG.connected.dist_triangle
    have ht3 : G.dist v z ≤ G.dist v x.1 + G.dist x.1 z := hG.connected.dist_triangle
    exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  let w := (hG.uniquePath x.1 y.1).induce (hG.sector o v) hin
  have hlen : w.length = G.dist x.1 y.1 := by
    have hm := (Walk.length_map (Embedding.induce (hG.sector o v)).toHom w).symm.trans
      (congrArg Walk.length (Walk.map_induce (hG.uniquePath x.1 y.1) hin))
    exact hm.trans (hG.uniquePath_length_eq_dist x.1 y.1)
  exact hlen ▸ SimpleGraph.dist_le w

private lemma dist_coe_le_dist_subtree (x y : hG.sector o v) :
    G.dist x.1 y.1 ≤ (subtreeGraph hG o v).dist x y :=
  SimpleGraph.Hom.dist_le ⟨Subtype.val, fun h ↦ h⟩ ((isTree_subtreeGraph hG o v).connected x y)

theorem subtreeIsAncestor_iff {x y : hG.sector o v} :
    (isTree_subtreeGraph hG o v).IsAncestor (subtreeRoot hG o v) x y ↔ hG.IsAncestor o x.1 y.1 := by
  rw [(isTree_subtreeGraph hG o v).isAncestor_iff_dist_add_dist_eq,
    hG.isAncestor_iff_dist_add_dist_eq, dist_subtreeRoot, dist_subtreeRoot]
  have hx : G.dist o v + G.dist v x.1 = G.dist o x.1 :=
    hG.isAncestor_iff_dist_add_dist_eq.mp x.2
  have hy : G.dist o v + G.dist v y.1 = G.dist o y.1 :=
    hG.isAncestor_iff_dist_add_dist_eq.mp y.2
  constructor
  · intro h
    have h1 := dist_coe_le_dist_subtree hG o v x y
    have h2 : G.dist v y.1 ≤ G.dist v x.1 + G.dist x.1 y.1 := hG.connected.dist_triangle
    omega
  · intro h
    have hanc : hG.IsAncestor o x.1 y.1 := hG.isAncestor_iff_dist_add_dist_eq.mpr h
    have hle := dist_subtree_le_of_isAncestor hG o v hanc
    have hge := dist_coe_le_dist_subtree hG o v x y
    have heq : (subtreeGraph hG o v).dist x y = G.dist x.1 y.1 := le_antisymm hle hge
    omega

theorem strictAncestorFinset_eq_union_subtree [DecidableEq V] (w : hG.sector o v) :
    strictAncestorFinset hG o w.1 =
      strictAncestorFinset hG o v ∪
        (strictAncestorFinset (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) w).image
          Subtype.val := by
  classical
  ext a
  simp only [mem_strictAncestorFinset_iff, Finset.mem_union, Finset.mem_image, Subtype.exists]
  constructor
  · rintro ⟨haw, hne⟩
    by_cases hav : a ∈ hG.sector o v
    · refine Or.inr ⟨a, hav, ⟨?_, fun h ↦ hne (congrArg Subtype.val h)⟩, rfl⟩
      exact (subtreeIsAncestor_iff hG o v).mpr haw
    · refine Or.inl ⟨?_, ?_⟩
      · rcases le_total (G.vertexLength o a) (G.vertexLength o v) with hle | hle
        · have ha_on : a ∈ (hG.uniquePath o w.1).support := haw
          rw [← hG.uniquePath_append_of_mem_support w.2] at ha_on
          rcases (Walk.mem_support_append_iff _ _).mp ha_on with ha_ov | ha_vw
          · exact ha_ov
          · exfalso
            exact hav (mem_sector_of_mem_uniquePath_sector hG o v w.2 ha_vw)
        · have ha_on : a ∈ (hG.uniquePath o w.1).support := haw
          rw [← hG.uniquePath_append_of_mem_support w.2] at ha_on
          rcases (Walk.mem_support_append_iff _ _).mp ha_on with ha_ov | ha_vw
          · have h1 := hG.vertexLength_le_of_isAncestor (v := v) ha_ov
            have h2 : G.vertexLength o a = G.vertexLength o v := le_antisymm h1 hle
            exfalso
            apply hav
            have hveq : a = v := by
              have hd := hG.isAncestor_iff_dist_add_dist_eq.mp ha_ov
              have : G.dist a v = 0 := by
                rw [vertexLength_def, vertexLength_def] at h2
                omega
              exact hG.connected.dist_eq_zero_iff.mp this
            simp [hveq]
          · exact (hav (mem_sector_of_mem_uniquePath_sector hG o v w.2 ha_vw)).elim
      · intro hav_eq
        subst hav_eq
        exact hav (hG.self_mem_sector o a)
  · rintro (⟨hav, hne⟩ | ⟨a', ha', ⟨haw, hne⟩, rfl⟩)
    · refine ⟨hG.isAncestor_trans hav w.2, ?_⟩
      rintro rfl
      exact hne (hG.isAncestor_antisymm hav w.2)
    · exact ⟨(subtreeIsAncestor_iff hG o v).mp haw, fun h ↦ hne (Subtype.ext h)⟩

theorem disjoint_strictAncestorFinset_subtree [DecidableEq V] (w : hG.sector o v) :
    Disjoint (strictAncestorFinset hG o v)
      ((strictAncestorFinset (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) w).image
        Subtype.val) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  simp only [mem_strictAncestorFinset_iff, Finset.mem_image, Subtype.exists] at ha1 ha2
  obtain ⟨a', ha', -, rfl⟩ := ha2
  exact ha1.2 (hG.isAncestor_antisymm ha1.1 ha')

end Subtrees

end Papers.arxiv_2407_06433
