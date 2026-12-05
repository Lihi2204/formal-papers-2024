module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asish Mukhopadhyay, Daniel John, Lucas
   Sarweh, "On generating $k$-factorable graphic sequences with connected (resp.no connected)
   $k$-factors", arXiv:2410.18999 (v1), https://arxiv.org/abs/2410.18999. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2410_18999.Defs

/-!
# Component-Merging Switches and Bridged End-Blocks (`arXiv:2410.18999v1`)

This module provides the structural primitives needed for the Rao–Rao (1972) two-component
domination theorem (Theorem 4) and connected $k$-factor characterization (Equation 2):

1. **Definitions**: `IsBicoherentOn` (2-edge-connectivity / bridgelessness on a vertex set using
   `SimpleGraph.IsBridge`), `ComponentDominates` ($C_1 \to C_2$), and `IsTwoComponentKFactor`.
2. **Component-merging edge switches**:
   - `natCard_connectedComponent_edgeSwitch_lt`: replacing a non-bridge edge `{u₁, v₁}` and an edge
     `{u₂, v₂}` from a distinct component by `{u₁, u₂}` and `{v₁, v₂}` strictly decreases
     `Nat.card F.ConnectedComponent`.
   - `isKFactor_and_natCard_lt_threeSwitch`: a 3-cycle edge replacement across three distinct
     components merges them and strictly decreases `Nat.card F.ConnectedComponent`.
3. **Bridged end-block obstruction**:
   - `exists_nonbipartite_bridgeless_block_of_bridge`: any connected component of a $k$-regular
     graph ($k \ge 2$) containing a bridge contains a connected, bicoherent, non-bipartite block.
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Bicoherence, Domination, and Component Helpers -/

/-- A subset `C` of vertices is **bicoherent** (2-edge-connected / bridgeless) in `F` if no edge
of `F` with both endpoints in `C` is a bridge of `F` (`arXiv:2410.18999v1`, Theorem 4,
lines 358–361). -/
def IsBicoherentOn {n : ℕ} (F : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, F.Adj u v → ¬ F.IsBridge s(u, v)

theorem isBicoherentOn_def {n : ℕ} (F : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    IsBicoherentOn F C = ∀ u ∈ C, ∀ v ∈ C, F.Adj u v → ¬ F.IsBridge s(u, v) := rfl

@[simp, grind =]
theorem isBicoherentOn_iff {n : ℕ} {F : SimpleGraph (Fin n)} {C : Finset (Fin n)} :
    IsBicoherentOn F C ↔ ∀ u ∈ C, ∀ v ∈ C, F.Adj u v → ¬ F.IsBridge s(u, v) := Iff.rfl

/-- **Two-component domination $C_1 \to C_2$ (`arXiv:2410.18999v1`, Section 3.1, lines 351–354)**:
A vertex subset `C₁` dominates `C₂` in `G` if `C₁` admits a partition into disjoint nonempty
subsets `A₁` and `A₂` of equal cardinality such that `A₁` is independent in `G` with no edges to
`C₂`, while `A₂` is a clique in `G` completely joined to `C₂`. -/
def ComponentDominates {n : ℕ} (G : SimpleGraph (Fin n)) (C₁ C₂ : Finset (Fin n)) : Prop :=
  ∃ A₁ A₂ : Finset (Fin n),
    A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧ C₁ = A₁ ∪ A₂ ∧ #A₁ = #A₂ ∧
    (∀ u ∈ A₁, ∀ v ∈ A₁, ¬ G.Adj u v) ∧
    (∀ u ∈ A₁, ∀ v ∈ C₂, ¬ G.Adj u v) ∧
    (∀ u ∈ A₂, ∀ v ∈ A₂, u ≠ v → G.Adj u v) ∧
    (∀ u ∈ A₂, ∀ v ∈ C₂, G.Adj u v)

/-- A $k$-factor `F` of `G` consists of two connected components `C₁` and `C₂` partitioning
`Fin n`. -/
def IsTwoComponentKFactor {n : ℕ} (G F : SimpleGraph (Fin n)) (k : ℕ)
    (C₁ C₂ : Finset (Fin n)) : Prop :=
  G.IsKFactor F k ∧ C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = univ ∧
    (∀ u ∈ C₁, ∀ v ∈ C₂, ¬ F.Adj u v) ∧
    (∀ u ∈ C₁, ∀ v ∈ C₁, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ C₁) ∧
    (∀ u ∈ C₂, ∀ v ∈ C₂, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ C₂)

/-- The finite vertex set of a connected component `c` of `F : SimpleGraph (Fin n)`. -/
noncomputable def compFinset {n : ℕ} (F : SimpleGraph (Fin n)) (c : F.ConnectedComponent) :
    Finset (Fin n) :=
  let _ := Classical.decEq F.ConnectedComponent
  univ.filter (fun v ↦ F.connectedComponentMk v = c)

theorem mem_compFinset {n : ℕ} {F : SimpleGraph (Fin n)} {c : F.ConnectedComponent}
    {v : Fin n} : v ∈ compFinset F c ↔ F.connectedComponentMk v = c := by
  classical
  simp [compFinset]

theorem compFinset_nonempty {n : ℕ} (F : SimpleGraph (Fin n)) (c : F.ConnectedComponent) :
    (compFinset F c).Nonempty := by
  obtain ⟨v, hv⟩ := c.exists_rep
  exact ⟨v, mem_compFinset.mpr hv⟩

theorem adj_mem_compFinset {n : ℕ} {F : SimpleGraph (Fin n)} {c : F.ConnectedComponent}
    {u v : Fin n} (hu : u ∈ compFinset F c) (huv : F.Adj u v) : v ∈ compFinset F c := by
  rw [mem_compFinset] at hu ⊢
  rw [← hu]
  exact ConnectedComponent.eq.mpr huv.symm.reachable

theorem exists_walk_in_compFinset {n : ℕ} {F : SimpleGraph (Fin n)} {c : F.ConnectedComponent}
    {u v : Fin n} (hu : u ∈ compFinset F c) (hv : v ∈ compFinset F c) :
    ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ compFinset F c := by
  rw [mem_compFinset] at hu hv
  obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hv.symm)
  refine ⟨p, fun z hz ↦ ?_⟩
  have hrz : F.Reachable u z := ⟨p.takeUntil z hz⟩
  rw [mem_compFinset, ← hu]
  exact ConnectedComponent.eq.mpr hrz.symm

/-! ### 2. Component-Merging Edge Switches -/

/-- Monotonicity of reachability together with merging two distinct components implies strictly
fewer connected components (`Nat.card F'.ConnectedComponent < Nat.card F.ConnectedComponent`). -/
private lemma natCard_connectedComponent_lt_of_merge {n : ℕ}
    {F F' : SimpleGraph (Fin n)} {u₁ u₂ : Fin n}
    (hmono : ∀ ⦃a b : Fin n⦄, F.Reachable a b → F'.Reachable a b)
    (hsep : ¬ F.Reachable u₁ u₂) (hmerge : F'.Reachable u₁ u₂) :
    Nat.card F'.ConnectedComponent < Nat.card F.ConnectedComponent := by
  classical
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype F'.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : F.ConnectedComponent → F'.ConnectedComponent :=
    Quot.lift F'.connectedComponentMk fun _ _ hab ↦ ConnectedComponent.eq.mpr (hmono hab)
  have hfu : f (F.connectedComponentMk u₂) = f (F.connectedComponentMk u₁) :=
    ConnectedComponent.eq.mpr hmerge.symm
  have hne : F.connectedComponentMk u₂ ≠ F.connectedComponentMk u₁ := fun h ↦
    hsep (ConnectedComponent.exact h).symm
  have hsub : (univ : Finset F'.ConnectedComponent) ⊆
      (univ.erase (F.connectedComponentMk u₁)).image f := by
    intro c _
    obtain ⟨w, hw⟩ := c.exists_rep
    have hc : c = F'.connectedComponentMk w := hw.symm
    rw [hc, mem_image]
    by_cases hwu : F.connectedComponentMk w = F.connectedComponentMk u₁
    · refine ⟨F.connectedComponentMk u₂, mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩
      rw [hfu, ← hwu]; rfl
    · exact ⟨F.connectedComponentMk w, mem_erase.mpr ⟨hwu, mem_univ _⟩, rfl⟩
  calc
    Fintype.card F'.ConnectedComponent = #(univ : Finset F'.ConnectedComponent) := card_univ.symm
    _ ≤ #((univ.erase (F.connectedComponentMk u₁)).image f) := card_le_card hsub
    _ ≤ #(univ.erase (F.connectedComponentMk u₁)) := card_image_le
    _ < #(univ : Finset F.ConnectedComponent) := card_erase_lt_of_mem (mem_univ _)
    _ = Fintype.card F.ConnectedComponent := card_univ

/-- Replacing edges `{u₁, v₁}` (a non-bridge of `F`) and `{u₂, v₂}` (in a distinct component of
`F`) by `{u₁, u₂}` and `{v₁, v₂}` strictly decreases `Nat.card F.ConnectedComponent`. -/
theorem natCard_connectedComponent_edgeSwitch_lt {n : ℕ}
    (F : SimpleGraph (Fin n)) {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : F.Adj u₁ v₁) (h2 : F.Adj u₂ v₂)
    (hnb : ¬ F.IsBridge s(u₁, v₁)) (hsep : ¬ F.Reachable u₁ u₂) :
    Nat.card (F.edgeSwitch u₁ v₁ u₂ v₂).ConnectedComponent <
      Nat.card F.ConnectedComponent := by
  have hu1u2 : u₁ ≠ u₂ := fun h ↦ hsep (h ▸ Reachable.refl u₁)
  have hv1v2 : v₁ ≠ v₂ := fun h ↦ hsep (h1.reachable.trans (h ▸ h2.symm.reachable))
  let F' := F.edgeSwitch u₁ v₁ u₂ v₂
  have hreach1 : F'.Reachable u₁ v₁ := by
    obtain ⟨p, hp⟩ :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp
        (SimpleGraph.isBridge_iff.not_left.mp hnb)
    refine ⟨p.transfer F' fun e he ↦ ?_⟩
    have heF : e ∈ F.edgeSet := p.edges_subset_edgeSet he
    have he1 : e ≠ s(u₁, v₁) := fun h ↦ hp (h ▸ he)
    have he2 : e ≠ s(u₂, v₂) := by
      rintro rfl
      exact hsep ⟨p.takeUntil u₂ (p.fst_mem_support_of_mem_edges he)⟩
    induction e with
    | h a b =>
      rw [mem_edgeSet] at heF ⊢
      exact (F.edgeSwitch_adj hu1u2 hv1v2).mpr (Or.inl ⟨heF, he1, he2⟩)
  have h12 : F'.Reachable u₁ u₂ :=
    Adj.reachable ((F.edgeSwitch_adj hu1u2 hv1v2).mpr (Or.inr (Or.inl rfl)))
  have hv12 : F'.Reachable v₁ v₂ :=
    Adj.reachable ((F.edgeSwitch_adj hu1u2 hv1v2).mpr (Or.inr (Or.inr rfl)))
  have hreach2 : F'.Reachable u₂ v₂ := h12.symm.trans (hreach1.trans hv12)
  have hmono : ∀ ⦃a b : Fin n⦄, F.Reachable a b → F'.Reachable a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a c b hac _ ih =>
      have hac' : F'.Reachable a c := by
        by_cases hA : s(a, c) = s(u₁, v₁)
        · rcases Sym2.eq_iff.mp hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach1
          · exact hreach1.symm
        · by_cases hB : s(a, c) = s(u₂, v₂)
          · rcases Sym2.eq_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach2
            · exact hreach2.symm
          · exact Adj.reachable ((F.edgeSwitch_adj hu1u2 hv1v2).mpr (Or.inl ⟨hac, hA, hB⟩))
      exact hac'.trans ih
  exact natCard_connectedComponent_lt_of_merge hmono hsep h12

/-- A 3-cycle edge replacement in `F`: deleting `{s(u₁, v₁), s(u₂, v₂), s(u₃, v₃)}` and adding
`{s(v₁, u₂), s(v₂, u₃), s(v₃, u₁)}`. -/
def threeSwitch {n : ℕ} (F : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ u₃ v₃ : Fin n) :
    SimpleGraph (Fin n) :=
  (F \ SimpleGraph.fromEdgeSet {s(u₁, v₁), s(u₂, v₂), s(u₃, v₃)}) ⊔
    SimpleGraph.fromEdgeSet {s(v₁, u₂), s(v₂, u₃), s(v₃, u₁)}

theorem threeSwitch_adj {n : ℕ} (F : SimpleGraph (Fin n)) {u₁ v₁ u₂ v₂ u₃ v₃ a b : Fin n}
    (hv1u2 : v₁ ≠ u₂) (hv2u3 : v₂ ≠ u₃) (hv3u1 : v₃ ≠ u₁) :
    (threeSwitch F u₁ v₁ u₂ v₂ u₃ v₃).Adj a b ↔
      (F.Adj a b ∧ s(a, b) ≠ s(u₁, v₁) ∧ s(a, b) ≠ s(u₂, v₂) ∧ s(a, b) ≠ s(u₃, v₃)) ∨
        s(a, b) = s(v₁, u₂) ∨ s(a, b) = s(v₂, u₃) ∨ s(a, b) = s(v₃, u₁) := by
  simp only [threeSwitch, sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hF, hnot⟩ | ⟨hmem, _⟩)
    · refine Or.inl ⟨hF, ?_, ?_, ?_⟩
      · intro h; exact hnot ⟨Or.inl h, hF.ne⟩
      · intro h; exact hnot ⟨Or.inr (Or.inl h), hF.ne⟩
      · intro h; exact hnot ⟨Or.inr (Or.inr h), hF.ne⟩
    · exact Or.inr hmem
  · rintro (⟨hF, h1, h2, h3⟩ | hmem)
    · refine Or.inl ⟨hF, fun ⟨h, _⟩ ↦ ?_⟩
      rcases h with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · refine Or.inr ⟨hmem, fun hab ↦ ?_⟩
      subst hab
      rcases hmem with h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hv1u2 rfl | exact hv2u3 rfl | exact hv3u1 rfl

private lemma degree_eq_of_replace_neighbor {n : ℕ}
    (F F' : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel F'.Adj]
    {x y z : Fin n} (hxy : F.Adj x y) (hnxz : ¬ F.Adj x z)
    (hset : F'.neighborFinset x = insert z ((F.neighborFinset x).erase y)) :
    F'.degree x = F.degree x := by
  have hy_mem : y ∈ F.neighborFinset x := (F.mem_neighborFinset x y).mpr hxy
  have hz_nmem : z ∉ (F.neighborFinset x).erase y := fun h ↦
    hnxz ((F.mem_neighborFinset x z).mp (mem_erase.mp h).2)
  rw [← F'.card_neighborFinset_eq_degree, hset, card_insert_of_notMem hz_nmem,
    card_erase_add_one hy_mem, F.card_neighborFinset_eq_degree]

/-- When `u₁ v₁`, `u₂ v₂`, `u₃ v₃` are non-bridge edges in three pairwise distinct components of a
$k$-factor `F` of `G` and `v₁ u₂, v₂ u₃, v₃ u₁` are edges of `G`, `threeSwitch F u₁ v₁ u₂ v₂ u₃ v₃`
is a $k$-factor of `G` with strictly fewer connected components. -/
theorem isKFactor_and_natCard_lt_threeSwitch {n k : ℕ}
    {G F : SimpleGraph (Fin n)} (hFk : G.IsKFactor F k)
    {u₁ v₁ u₂ v₂ u₃ v₃ : Fin n}
    (h1 : F.Adj u₁ v₁) (h2 : F.Adj u₂ v₂) (h3 : F.Adj u₃ v₃)
    (hnb1 : ¬ F.IsBridge s(u₁, v₁)) (hnb2 : ¬ F.IsBridge s(u₂, v₂))
    (hnb3 : ¬ F.IsBridge s(u₃, v₃))
    (hsep12 : ¬ F.Reachable u₁ u₂) (hsep23 : ¬ F.Reachable u₂ u₃)
    (hsep31 : ¬ F.Reachable u₃ u₁)
    (hg12 : G.Adj v₁ u₂) (hg23 : G.Adj v₂ u₃) (hg31 : G.Adj v₃ u₁) :
    G.IsKFactor (threeSwitch F u₁ v₁ u₂ v₂ u₃ v₃) k ∧
      Nat.card (threeSwitch F u₁ v₁ u₂ v₂ u₃ v₃).ConnectedComponent <
        Nat.card F.ConnectedComponent := by
  classical
  have hsep13 : ¬ F.Reachable u₁ u₃ := fun h ↦ hsep31 h.symm
  have h12 : ∀ a b, F.Reachable u₁ a → F.Reachable u₂ b → a ≠ b :=
    fun _ _ ha hb heq ↦ hsep12 (ha.trans (heq ▸ hb.symm))
  have h23 : ∀ a b, F.Reachable u₂ a → F.Reachable u₃ b → a ≠ b :=
    fun _ _ ha hb heq ↦ hsep23 (ha.trans (heq ▸ hb.symm))
  have h13 : ∀ a b, F.Reachable u₁ a → F.Reachable u₃ b → a ≠ b :=
    fun _ _ ha hb heq ↦ hsep13 (ha.trans (heq ▸ hb.symm))
  have hv1u2 : v₁ ≠ u₂ := h12 v₁ u₂ h1.reachable (Reachable.refl u₂)
  have hv2u3 : v₂ ≠ u₃ := h23 v₂ u₃ h2.reachable (Reachable.refl u₃)
  have hv3u1 : v₃ ≠ u₁ := (h13 u₁ v₃ (Reachable.refl u₁) h3.reachable).symm
  have hu1u2 : u₁ ≠ u₂ := h12 u₁ u₂ (Reachable.refl _) (Reachable.refl _)
  have hu1v2 : u₁ ≠ v₂ := h12 u₁ v₂ (Reachable.refl _) h2.reachable
  have hu1u3 : u₁ ≠ u₃ := h13 u₁ u₃ (Reachable.refl _) (Reachable.refl _)
  have hv1v2 : v₁ ≠ v₂ := h12 v₁ v₂ h1.reachable h2.reachable
  have hv1u3 : v₁ ≠ u₃ := h13 v₁ u₃ h1.reachable (Reachable.refl _)
  have hv1v3 : v₁ ≠ v₃ := h13 v₁ v₃ h1.reachable h3.reachable
  have hu2u3 : u₂ ≠ u₃ := h23 u₂ u₃ (Reachable.refl _) (Reachable.refl _)
  have hu2v3 : u₂ ≠ v₃ := h23 u₂ v₃ (Reachable.refl _) h3.reachable
  have hv2v3 : v₂ ≠ v₃ := h23 v₂ v₃ h2.reachable h3.reachable
  have hnf12 : ¬ F.Adj v₁ u₂ := fun h ↦ hsep12 (h1.reachable.trans h.reachable)
  have hnf23 : ¬ F.Adj v₂ u₃ := fun h ↦ hsep23 (h2.reachable.trans h.reachable)
  have hnf31 : ¬ F.Adj v₃ u₁ := fun h ↦ hsep31 (h3.reachable.trans h.reachable)
  let F' := threeSwitch F u₁ v₁ u₂ v₂ u₃ v₃
  obtain ⟨hFG, hFreg⟩ := isKFactor_iff_isRegularOfDegree.mp hFk
  have hF'leG : F' ≤ G := by
    intro a b hab
    rw [threeSwitch_adj F hv1u2 hv2u3 hv3u1] at hab
    rcases hab with ⟨hFab, _, _, _⟩ | h | h | h
    · exact hFG hFab
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg12
      · exact hg12.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg23
      · exact hg23.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg31
      · exact hg31.symm
  have hF'reg : F'.IsRegularOfDegree k := by
    intro x
    rw [← hFreg x]
    rcases eq_or_ne x u₁ with rfl | hx1
    · refine degree_eq_of_replace_neighbor F F' h1 (fun h ↦ hnf31 h.symm) ?_
      ext w
      simp only [F', mem_neighborFinset, mem_insert, mem_erase,
        threeSwitch_adj F hv1u2 hv2u3 hv3u1, Sym2.eq_iff]
      grind
    · rcases eq_or_ne x v₁ with rfl | hx2
      · refine degree_eq_of_replace_neighbor F F' h1.symm hnf12 ?_
        ext w
        simp only [F', mem_neighborFinset, mem_insert, mem_erase,
          threeSwitch_adj F hv1u2 hv2u3 hv3u1, Sym2.eq_iff]
        grind
      · rcases eq_or_ne x u₂ with rfl | hx3
        · refine degree_eq_of_replace_neighbor F F' h2 (fun h ↦ hnf12 h.symm) ?_
          ext w
          simp only [F', mem_neighborFinset, mem_insert, mem_erase,
            threeSwitch_adj F hv1u2 hv2u3 hv3u1, Sym2.eq_iff]
          grind
        · rcases eq_or_ne x v₂ with rfl | hx4
          · refine degree_eq_of_replace_neighbor F F' h2.symm hnf23 ?_
            ext w
            simp only [F', mem_neighborFinset, mem_insert, mem_erase,
              threeSwitch_adj F hv1u2 hv2u3 hv3u1, Sym2.eq_iff]
            grind
          · rcases eq_or_ne x u₃ with rfl | hx5
            · refine degree_eq_of_replace_neighbor F F' h3 (fun h ↦ hnf23 h.symm) ?_
              ext w
              simp only [F', mem_neighborFinset, mem_insert, mem_erase,
                threeSwitch_adj F hv1u2 hv2u3 hv3u1, Sym2.eq_iff]
              grind
            · rcases eq_or_ne x v₃ with rfl | hx6
              · refine degree_eq_of_replace_neighbor F F' h3.symm hnf31 ?_
                ext w
                simp only [F', mem_neighborFinset, mem_insert, mem_erase,
                  threeSwitch_adj F hv1u2 hv2u3 hv3u1, Sym2.eq_iff]
                grind
              · have hset : F'.neighborFinset x = F.neighborFinset x := by
                  ext w
                  simp only [F', mem_neighborFinset, threeSwitch_adj F hv1u2 hv2u3 hv3u1,
                    Sym2.eq_iff]
                  grind
                rw [← F'.card_neighborFinset_eq_degree, hset, F.card_neighborFinset_eq_degree]
  have hbypass : ∀ a b : Fin n, ¬ F.IsBridge s(a, b) →
      (∀ c d, (s(c, d) = s(u₁, v₁) ∨ s(c, d) = s(u₂, v₂) ∨ s(c, d) = s(u₃, v₃)) →
        s(c, d) ≠ s(a, b) → ¬ F.Reachable a c) → F'.Reachable a b := by
    intro a b hnb hdisj
    obtain ⟨p, hp⟩ :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp
        (SimpleGraph.isBridge_iff.not_left.mp hnb)
    refine ⟨p.transfer F' fun e he ↦ ?_⟩
    have heF : e ∈ F.edgeSet := p.edges_subset_edgeSet he
    have heab : e ≠ s(a, b) := fun h ↦ hp (h ▸ he)
    have hnot_del : e ≠ s(u₁, v₁) ∧ e ≠ s(u₂, v₂) ∧ e ≠ s(u₃, v₃) := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact hdisj u₁ v₁ (Or.inl rfl) (h ▸ heab)
          ⟨p.takeUntil u₁ (p.fst_mem_support_of_mem_edges (h ▸ he))⟩
      · exact hdisj u₂ v₂ (Or.inr (Or.inl rfl)) (h ▸ heab)
          ⟨p.takeUntil u₂ (p.fst_mem_support_of_mem_edges (h ▸ he))⟩
      · exact hdisj u₃ v₃ (Or.inr (Or.inr rfl)) (h ▸ heab)
          ⟨p.takeUntil u₃ (p.fst_mem_support_of_mem_edges (h ▸ he))⟩
    induction e with
    | h x y =>
      rw [mem_edgeSet] at heF ⊢
      exact (threeSwitch_adj F hv1u2 hv2u3 hv3u1).mpr
        (Or.inl ⟨heF, hnot_del.1, hnot_del.2.1, hnot_del.2.2⟩)
  have hreach1 : F'.Reachable u₁ v₁ := by
    refine hbypass u₁ v₁ hnb1 fun c d hor hne hr ↦ ?_
    rcases hor with h | h | h
    · exact hne h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep12 hr
      · exact hsep12 (hr.trans h2.symm.reachable)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep13 hr
      · exact hsep13 (hr.trans h3.symm.reachable)
  have hreach2 : F'.Reachable u₂ v₂ := by
    refine hbypass u₂ v₂ hnb2 fun c d hor hne hr ↦ ?_
    rcases hor with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep12 hr.symm
      · exact hsep12 (h1.reachable.trans hr.symm)
    · exact hne h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep23 hr
      · exact hsep23 (hr.trans h3.symm.reachable)
  have hreach3 : F'.Reachable u₃ v₃ := by
    refine hbypass u₃ v₃ hnb3 fun c d hor hne hr ↦ ?_
    rcases hor with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep31 hr
      · exact hsep31 (hr.trans h1.symm.reachable)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep23 hr.symm
      · exact hsep23 (h2.reachable.trans hr.symm)
    · exact hne h
  have hmono : ∀ ⦃a b : Fin n⦄, F.Reachable a b → F'.Reachable a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a c b hac _ ih =>
      have hac' : F'.Reachable a c := by
        by_cases hA : s(a, c) = s(u₁, v₁)
        · rcases Sym2.eq_iff.mp hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach1
          · exact hreach1.symm
        · by_cases hB : s(a, c) = s(u₂, v₂)
          · rcases Sym2.eq_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach2
            · exact hreach2.symm
          · by_cases hC : s(a, c) = s(u₃, v₃)
            · rcases Sym2.eq_iff.mp hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hreach3
              · exact hreach3.symm
            · exact Adj.reachable
                ((threeSwitch_adj F hv1u2 hv2u3 hv3u1).mpr (Or.inl ⟨hac, hA, hB, hC⟩))
      exact hac'.trans ih
  have hmerge12 : F'.Reachable u₁ u₂ :=
    hreach1.trans (Adj.reachable ((threeSwitch_adj F hv1u2 hv2u3 hv3u1).mpr (Or.inr (Or.inl rfl))))
  exact ⟨isKFactor_iff_isRegularOfDegree.mpr ⟨hF'leG, hF'reg⟩,
    natCard_connectedComponent_lt_of_merge hmono hsep12 hmerge12⟩

/-! ### 3. Bridged End-Block Obstruction for $k$-Regular Graphs ($k \ge 2$) -/

/-- If a connected component `c` of a $k$-regular graph `F` ($k \ge 2$) contains a bridge, then it
contains a connected bridgeless induced block `B ⊆ compFinset F c` that has at least one edge and
is **not bipartite**. -/
theorem exists_nonbipartite_bridgeless_block_of_bridge {n k : ℕ}
    {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] (hk : 2 ≤ k) (hreg : F.IsRegularOfDegree k)
    (c : F.ConnectedComponent)
    (hbr : ∃ x ∈ compFinset F c, ∃ y ∈ compFinset F c, F.Adj x y ∧ F.IsBridge s(x, y)) :
    ∃ B : Finset (Fin n), B ⊆ compFinset F c ∧ B.Nonempty ∧
      IsBicoherentOn F B ∧
      (∀ u ∈ B, ∀ v ∈ B, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ B) ∧
      (∃ u ∈ B, ∃ v ∈ B, F.Adj u v) ∧
      ¬ ∃ P Q : Finset (Fin n), Disjoint P Q ∧ P ∪ Q = B ∧
        (∀ u ∈ P, ∀ v ∈ P, ¬ F.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ F.Adj u v) := by
  classical
  let reachSet : Fin n × Fin n → Finset (Fin n) := fun p ↦
    univ.filter (fun w ↦ (F.deleteEdges {s(p.1, p.2)}).Reachable p.1 w)
  let bridges : Finset (Fin n × Fin n) :=
    univ.filter (fun p ↦ p.1 ∈ compFinset F c ∧ p.2 ∈ compFinset F c ∧
      F.Adj p.1 p.2 ∧ F.IsBridge s(p.1, p.2))
  have hbr_ne : bridges.Nonempty := by
    rcases hbr with ⟨x, hx, y, hy, hadj, his⟩
    exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hx, hy, hadj, his⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ :=
    Finset.exists_min_image bridges (fun p ↦ #(reachSet p)) hbr_ne
  obtain ⟨hxC, hyC, hxy_adj, hxy_br⟩ := (mem_filter.mp hxy_mem).2
  let B : Finset (Fin n) := reachSet (x, y)
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, Reachable.refl x⟩
  have hyB : y ∉ B := fun h ↦ (SimpleGraph.isBridge_iff.mp hxy_br) (mem_filter.mp h).2
  have hB_sub : B ⊆ compFinset F c := by
    intro w hw
    have hrF : F.Reachable x w := (mem_filter.mp hw).2.mono (F.deleteEdges_le {s(x, y)})
    rw [mem_compFinset] at hxC ⊢
    rw [← hxC]
    exact ConnectedComponent.eq.mpr hrF.symm
  have hB_conn : ∀ u ∈ B, ∀ v ∈ B, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ B := by
    intro u hu v hv
    have hru : (F.deleteEdges {s(x, y)}).Reachable x u := (mem_filter.mp hu).2
    have hrv : (F.deleteEdges {s(x, y)}).Reachable x v := (mem_filter.mp hv).2
    obtain ⟨p⟩ := hru.symm.trans hrv
    refine ⟨p.map (SimpleGraph.Hom.ofLE (F.deleteEdges_le {s(x, y)})), fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨z', hz', rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hru.trans ⟨p.takeUntil z' hz'⟩⟩
  have hB_bico : IsBicoherentOn F B := by
    intro a ha b hb hab hbr_ab
    have hnot_both : ¬ ((F.deleteEdges {s(a, b)}).Reachable a x ∧
        (F.deleteEdges {s(a, b)}).Reachable b x) := fun ⟨h1, h2⟩ ↦
      (SimpleGraph.isBridge_iff.mp hbr_ab) (h1.trans h2.symm)
    have hpick : ∃ a' b' : Fin n, a' ∈ B ∧ b' ∈ B ∧ F.Adj a' b' ∧ F.IsBridge s(a', b') ∧
        ¬ (F.deleteEdges {s(a', b')}).Reachable a' x := by
      by_cases hax : (F.deleteEdges {s(a, b)}).Reachable a x
      · exact ⟨b, a, hb, ha, hab.symm, by simpa [Sym2.eq_swap] using hbr_ab, fun hbx ↦
          hnot_both ⟨hax, by simpa [Sym2.eq_swap] using hbx⟩⟩
      · exact ⟨a, b, ha, hb, hab, hbr_ab, hax⟩
    rcases hpick with ⟨a', b', ha'B, hb'B, ha'b', hbr', hna'x⟩
    have hsub_lt : reachSet (a', b') ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw ↦ ?_, fun heq ↦ hna'x (mem_filter.mp (heq ▸ hxB)).2⟩
      obtain ⟨p, hp⟩ := SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp (mem_filter.mp hw).2
      have hxy_not : s(x, y) ∉ p.edges := fun hmem ↦
        hna'x (SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨p.takeUntil x (p.fst_mem_support_of_mem_edges hmem), fun h2 ↦
            hp (SimpleGraph.Walk.edges_takeUntil_subset_edges p _ h2)⟩)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha'B).2.trans
        (SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hxy_not⟩)⟩
    have hmem_br : (a', b') ∈ bridges :=
      mem_filter.mpr ⟨mem_univ _, hB_sub ha'B, hB_sub hb'B, ha'b', hbr'⟩
    have hle := hxy_min (a', b') hmem_br
    have hlt : #(reachSet (a', b')) < #B := Finset.card_lt_card hsub_lt
    exact Nat.not_le_of_lt hlt hle
  have hdeg_other : ∀ v ∈ B, v ≠ x → #(F.neighborFinset v ∩ B) = k := by
    intro v hv hvx
    have hsub : F.neighborFinset v ⊆ B := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hne : s(v, w) ≠ s(x, y) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvx rfl
        · exact hyB hv
      have hadj' : (F.deleteEdges {s(x, y)}).Adj v w :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hw, by simpa using hne⟩
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans hadj'.reachable⟩
    rw [inter_eq_left.mpr hsub, F.card_neighborFinset_eq_degree, hreg v]
  have hdeg_x : #(F.neighborFinset x ∩ B) = k - 1 := by
    have heq : F.neighborFinset x ∩ B = (F.neighborFinset x).erase y := by
      ext w
      simp only [mem_inter, mem_neighborFinset, mem_erase]
      constructor
      · exact fun ⟨hxw, hwB⟩ ↦ ⟨fun h ↦ hyB (h ▸ hwB), hxw⟩
      · rintro ⟨hwy, hxw⟩
        have hne : s(x, w) ≠ s(x, y) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hwy rfl
          · exact hxw.ne rfl
        exact ⟨hxw, mem_filter.mpr ⟨mem_univ _,
          Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hxw, by simpa using hne⟩)⟩⟩
    rw [heq, card_erase_of_mem ((F.mem_neighborFinset x y).mpr hxy_adj),
      F.card_neighborFinset_eq_degree, hreg x]
  have hedge : ∃ u ∈ B, ∃ v ∈ B, F.Adj u v := by
    have hpos : 0 < #(F.neighborFinset x ∩ B) := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [mem_inter, mem_neighborFinset] at hv
    exact ⟨x, hxB, v, hv.2, hv.1⟩
  have hnot_bip : ¬ ∃ P Q : Finset (Fin n), Disjoint P Q ∧ P ∪ Q = B ∧
      (∀ u ∈ P, ∀ v ∈ P, ¬ F.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ F.Adj u v) := by
    rintro ⟨P, Q, hdisj, hunion, hPind, hQind⟩
    have hcount : ∀ X Y : Finset (Fin n), X ∪ Y = B → Disjoint X Y →
        (∀ u ∈ X, ∀ v ∈ X, ¬ F.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ F.Adj u v) →
        ∑ u ∈ X, #(F.neighborFinset u ∩ B) = ∑ v ∈ Y, #(F.neighborFinset v ∩ B) := by
      intro X Y hXY _ hXi hYi
      have hXeq : ∀ u ∈ X, F.neighborFinset u ∩ B = F.neighborFinset u ∩ Y := fun u hu ↦ by
        ext w; rw [← hXY]; simp only [mem_inter, mem_union, mem_neighborFinset]
        exact ⟨fun ⟨huw, h⟩ ↦ ⟨huw, h.resolve_left fun hwX ↦ hXi u hu w hwX huw⟩,
          fun ⟨huw, hwY⟩ ↦ ⟨huw, Or.inr hwY⟩⟩
      have hYeq : ∀ v ∈ Y, F.neighborFinset v ∩ B = F.neighborFinset v ∩ X := fun v hv ↦ by
        ext w; rw [← hXY]; simp only [mem_inter, mem_union, mem_neighborFinset]
        exact ⟨fun ⟨hvw, h⟩ ↦ ⟨hvw, h.resolve_right fun hwY ↦ hYi v hv w hwY hvw⟩,
          fun ⟨hvw, hwX⟩ ↦ ⟨hvw, Or.inl hwX⟩⟩
      rw [sum_congr rfl (fun u hu ↦ congrArg Finset.card (hXeq u hu)),
        sum_congr rfl (fun v hv ↦ congrArg Finset.card (hYeq v hv))]
      have hci : ∀ (A S : Finset (Fin n)), #(A ∩ S) = ∑ w ∈ S, if w ∈ A then 1 else 0 := by
        intro A S; rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      simp_rw [hci (F.neighborFinset _)]
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ ?_
      simp [mem_neighborFinset, F.adj_comm]
    have hsum_with_x : ∀ X : Finset (Fin n), X ⊆ B → x ∈ X →
        ∑ u ∈ X, #(F.neighborFinset u ∩ B) + 1 = #X * k := by
      intro X hXB hxX
      rw [← Finset.add_sum_erase _ _ hxX, hdeg_x]
      have hrest : ∑ u ∈ X.erase x, #(F.neighborFinset u ∩ B) = (#X - 1) * k := by
        calc
          ∑ u ∈ X.erase x, #(F.neighborFinset u ∩ B) = ∑ _u ∈ X.erase x, k :=
            sum_congr rfl fun u hu ↦ hdeg_other u (hXB (mem_erase.mp hu).2) (mem_erase.mp hu).1
          _ = #(X.erase x) * k := by rw [sum_const, smul_eq_mul]
          _ = (#X - 1) * k := by rw [card_erase_of_mem hxX]
      rw [hrest]
      have hpos : 1 ≤ #X := Finset.card_pos.mpr ⟨x, hxX⟩
      calc
        k - 1 + (#X - 1) * k + 1 = (#X - 1) * k + k := by omega
        _ = (#X - 1 + 1) * k := by ring
        _ = #X * k := by rw [Nat.sub_add_cancel hpos]
    have hsum_no_x : ∀ Y : Finset (Fin n), Y ⊆ B → x ∉ Y →
        ∑ v ∈ Y, #(F.neighborFinset v ∩ B) = #Y * k := fun Y hYB hnx ↦ by
      calc
        ∑ v ∈ Y, #(F.neighborFinset v ∩ B) = ∑ _v ∈ Y, k :=
          sum_congr rfl fun v hv ↦ hdeg_other v (hYB hv) (fun h ↦ hnx (h ▸ hv))
        _ = #Y * k := by rw [sum_const, smul_eq_mul]
    have hPsub : P ⊆ B := hunion ▸ subset_union_left
    have hQsub : Q ⊆ B := hunion ▸ subset_union_right
    have hcontra : ∀ a b : ℕ, b * k + 1 = a * k → False := fun a b heq ↦ by
      have hdvd : k ∣ 1 := by
        refine ⟨a - b, ?_⟩
        have hlt : b < a := by nlinarith
        rw [Nat.mul_sub_left_distrib]
        nlinarith
      exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.zero_lt_one hdvd) hk
    rcases mem_union.mp (hunion.symm ▸ hxB) with hxP | hxQ
    · have h1 := hsum_with_x P hPsub hxP
      have h2 := hsum_no_x Q hQsub (Finset.disjoint_left.mp hdisj hxP)
      have heq := hcount P Q hunion hdisj hPind hQind
      exact hcontra #P #Q (by omega)
    · have h1 := hsum_with_x Q hQsub hxQ
      have h2 := hsum_no_x P hPsub (Finset.disjoint_right.mp hdisj hxQ)
      have heq := hcount Q P (union_comm P Q ▸ hunion) hdisj.symm hQind hPind
      exact hcontra #Q #P (by omega)
  exact ⟨B, hB_sub, ⟨x, hxB⟩, hB_bico, hB_conn, hedge, hnot_bip⟩

end Papers.arxiv_2410_18999
