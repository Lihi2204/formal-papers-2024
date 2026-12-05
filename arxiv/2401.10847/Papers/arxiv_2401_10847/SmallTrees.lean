module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Card

/-!
# Small Trees and Attachment Constructions

This module introduces the disjoint replication construction `replicateGraph` (denoted $kG$ in the
source paper) and the vertex-attachment construction `attachCopies`
(denoted $(T' \cup kT) + v\mathbf{w}$), and establishes the small-tree lemma for trees on
$1, 2, 3, 4, 5$, or $7$ vertices.

## Main declarations

- `Papers.arxiv_2401_10847.replicateGraph`: disjoint union of $k$ copies of a graph.
- `Papers.arxiv_2401_10847.attachCopies`: attaching $k$ copies of $T$ at $w$ to a vertex
  $v$ of a graph $T'$.
- `Papers.arxiv_2401_10847.exists_coprime_subtree_attachCopies`: for every finite tree
  $T$ with $|T| \in \{1, 2, 3, 4, 5, 7\}$, there exists a subtree $T' \subseteq T$ whose order is
  coprime to $|T|$ such that for every $v \in T'$ and $w \in T$, the graph
  $(T' \cup kT) + v\mathbf{w}$ contains a copy of $T$ hitting $v$ for some $k \in \mathbb{N}$.

## Source correspondence

- `replicateGraph`, `attachCopies`: `main.tex`, Section 3, lines 610–658.
- `exists_coprime_subtree_attachCopies`: `main.tex`, Lemma 3, lines 659–981.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Disjoint replication and vertex attachment -/

section Constructions

/-- The disjoint union `kG` of `k` copies of a simple graph `T` on `W`, with vertex set
`Fin k × W`. -/
def replicateGraph (k : ℕ) {W : Type*} (T : SimpleGraph W) : SimpleGraph (Fin k × W) where
  Adj x y := x.1 = y.1 ∧ T.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x ⟨_, h2⟩ ↦ T.loopless.irrefl x.2 h2⟩

/-- Definitional characterization of adjacency in `replicateGraph`. -/
theorem replicateGraph_def (k : ℕ) {W : Type*} (T : SimpleGraph W) :
    (replicateGraph k T).Adj = fun x y ↦ x.1 = y.1 ∧ T.Adj x.2 y.2 :=
  rfl

@[simp, grind =]
theorem replicateGraph_adj {k : ℕ} {W : Type*} {T : SimpleGraph W} {x y : Fin k × W} :
    (replicateGraph k T).Adj x y ↔ x.1 = y.1 ∧ T.Adj x.2 y.2 :=
  Iff.rfl

/-- Decidability of adjacency in `replicateGraph k T` given decidability of adjacency in `T`. -/
instance instDecidableRelReplicateGraphAdj (k : ℕ) {W : Type*} (T : SimpleGraph W)
    [DecidableRel T.Adj] : DecidableRel (replicateGraph k T).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ T.Adj x.2 y.2))

/-- The canonical embedding of the `i`-th copy of `T` into `replicateGraph k T`. -/
def replicateGraphCopyEmb (k : ℕ) {W : Type*} (T : SimpleGraph W) (i : Fin k) :
    T ↪g replicateGraph k T where
  toFun w := (i, w)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' := Iff.trans (and_iff_right rfl) Iff.rfl

@[simp, grind =]
theorem replicateGraphCopyEmb_apply {k : ℕ} {W : Type*} {T : SimpleGraph W} (i : Fin k) (w : W) :
    replicateGraphCopyEmb k T i w = (i, w) :=
  rfl

/-- The canonical embedding of the `i`-th copy of `T` into `H ⊕g replicateGraph k T`. -/
def sumReplicateCopyEmb {U W : Type*} (H : SimpleGraph U) (T : SimpleGraph W) (k : ℕ)
    (i : Fin k) : T ↪g H ⊕g replicateGraph k T :=
  SimpleGraph.Embedding.sumInr.comp (replicateGraphCopyEmb k T i)

@[simp, grind =]
theorem sumReplicateCopyEmb_apply {U W : Type*} {H : SimpleGraph U} {T : SimpleGraph W} {k : ℕ}
    (i : Fin k) (w : W) :
    sumReplicateCopyEmb H T k i w = Sum.inr (i, w) :=
  rfl

/-- The canonical copy of `T` in `H ⊕g replicateGraph k T` at index `i`. -/
def sumReplicateCopy {U W : Type*} (H : SimpleGraph U) (T : SimpleGraph W) (k : ℕ) (i : Fin k) :
    T.Copy (H ⊕g replicateGraph k T) :=
  (sumReplicateCopyEmb H T k i).toCopy

@[simp, grind =]
theorem sumReplicateCopy_apply {U W : Type*} {H : SimpleGraph U} {T : SimpleGraph W} {k : ℕ}
    (i : Fin k) (w : W) :
    sumReplicateCopy H T k i w = Sum.inr (i, w) :=
  rfl

/-- An isomorphism `T₁ ≃g T₂` induces an isomorphism
`replicateGraph k T₁ ≃g replicateGraph k T₂`. -/
def replicateGraphIso {W₁ W₂ : Type*} {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (k : ℕ) (e : T₁ ≃g T₂) : replicateGraph k T₁ ≃g replicateGraph k T₂ where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin k)) e.toEquiv
  map_rel_iff' := by
    intro ⟨i, u⟩ ⟨j, v⟩
    simp [e.map_rel_iff]

@[simp, grind =]
theorem replicateGraphIso_apply {W₁ W₂ : Type*} {T₁ : SimpleGraph W₁}
    {T₂ : SimpleGraph W₂} (k : ℕ) (e : T₁ ≃g T₂) (i : Fin k) (w : W₁) :
    replicateGraphIso k e (i, w) = (i, e w) :=
  rfl

/-- Bijection between the edge set of `replicateGraph k T` and `Fin k × T.edgeSet`. -/
def edgeSetReplicateGraphEquiv (k : ℕ) {W : Type*} (T : SimpleGraph W) :
    (replicateGraph k T).edgeSet ≃ Fin k × T.edgeSet where
  toFun := fun ⟨e, he⟩ ↦ e.fromRelNdrec (sym := (replicateGraph k T).symm) he
    (fun x y h ↦ (x.1, ⟨s(x.2, y.2), h.2⟩))
    (fun x y h ↦ Prod.ext h.1 (Subtype.ext Sym2.eq_swap))
  invFun := fun ⟨i, ⟨e, he⟩⟩ ↦ e.fromRelNdrec (sym := T.symm) he
    (fun u v h ↦ ⟨s((i, u), (i, v)), ⟨rfl, h⟩⟩)
    (fun _ _ _ ↦ Subtype.ext Sym2.eq_swap)
  left_inv := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    have hij : i = j := he.1; subst hij; rfl
  right_inv := by
    rintro ⟨i, ⟨e, he⟩⟩; induction e using Sym2.ind with | _ u v => rfl

/-- The number of edges of `replicateGraph k T` equals `k * T.edgeSet.ncard`. -/
theorem ncard_edgeSet_replicateGraph (k : ℕ) {W : Type*} (T : SimpleGraph W) :
    (replicateGraph k T).edgeSet.ncard = k * T.edgeSet.ncard := by
  classical
  have h1 : (replicateGraph k T).edgeSet.ncard = Nat.card (replicateGraph k T).edgeSet :=
    (Nat.card_coe_set_eq _).symm
  have h2 : T.edgeSet.ncard = Nat.card T.edgeSet := (Nat.card_coe_set_eq _).symm
  rw [h1, h2, Nat.card_congr (edgeSetReplicateGraphEquiv k T), Nat.card_prod, Nat.card_fin]

/-- Disjoint replication preserves acyclicity. -/
theorem isAcyclic_replicateGraph {k : ℕ} {W : Type*} {T : SimpleGraph W} (hT : T.IsAcyclic) :
    (replicateGraph k T).IsAcyclic := by
  intro x p hp
  have hfst : ∀ y ∈ p.support, y.1 = x.1 := by
    have haux : ∀ {a b : Fin k × W} (q : (replicateGraph k T).Walk a b),
        ∀ y ∈ q.support, y.1 = a.1 := by
      intro a b q; induction q with
      | nil =>
        intro y hy; rw [Walk.support_nil, List.mem_singleton] at hy; exact congrArg Prod.fst hy
      | @cons _ _ _ hadj _ ih =>
        intro y hy; rw [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy <;> [rfl; exact (ih y hy).trans hadj.1.symm]
    exact haux p
  let proj : replicateGraph k T →g T := ⟨Prod.snd, fun h ↦ h.2⟩
  have hinj : Set.InjOn proj {y | y ∈ p.support} := fun a ha b hb hab ↦
    Prod.ext ((hfst a ha).trans (hfst b hb).symm) hab
  have hpcyc : (p.map proj).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, fun hnil ↦ hp.not_nil ((Walk.nil_map_iff _).mp (Walk.eq_nil_iff_nil.mp hnil)), ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_map]
      refine hp.isTrail.edges_nodup.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      have hpair : s(proj a, proj b) = s(proj c, proj d) := heq
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hinj (p.fst_mem_support_of_mem_edges he₁) (p.fst_mem_support_of_mem_edges he₂) h1,
          hinj (p.snd_mem_support_of_mem_edges he₁) (p.snd_mem_support_of_mem_edges he₂) h2]
      · rw [hinj (p.fst_mem_support_of_mem_edges he₁) (p.snd_mem_support_of_mem_edges he₂) h1,
          hinj (p.snd_mem_support_of_mem_edges he₁) (p.fst_mem_support_of_mem_edges he₂) h2,
          Sym2.eq_swap]
    · rw [Walk.support_map]
      cases hsupp : p.support with
      | nil => exact absurd hsupp p.support_ne_nil
      | cons hd tl =>
        simp only [List.map_cons, List.tail_cons]
        have hnodup : tl.Nodup := by have := hp.support_nodup; rwa [hsupp, List.tail_cons] at this
        refine hnodup.map_on fun a ha b hb hab ↦ hinj ?_ ?_ hab
        · rw [Set.mem_ofPred_eq, hsupp]; exact List.mem_cons_of_mem _ ha
        · rw [Set.mem_ofPred_eq, hsupp]; exact List.mem_cons_of_mem _ hb
  exact hT (p.map proj) hpcyc

/-- The graph `(T' ∪ kT) + v\mathbf{w}` obtained from `T' ⊕g replicateGraph k T` by joining
`Sum.inl v` to `Sum.inr (i, w)` for every `i : Fin k`. -/
def attachCopies {U W : Type*} (T' : SimpleGraph U) (T : SimpleGraph W) (v : U) (w : W)
    (k : ℕ) : SimpleGraph (U ⊕ (Fin k × W)) where
  Adj x y := (T' ⊕g replicateGraph k T).Adj x y ∨
    (∃ i : Fin k, (x = Sum.inl v ∧ y = Sum.inr (i, w)) ∨ (x = Sum.inr (i, w) ∧ y = Sum.inl v))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    fun ⟨i, h⟩ ↦ Or.inr ⟨i, h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact (T' ⊕g replicateGraph k T).loopless.irrefl x h
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inr_ne_inl (h1.symm.trans h2)⟩

/-- Definitional characterization of adjacency in `attachCopies`. -/
theorem attachCopies_def {U W : Type*} (T' : SimpleGraph U) (T : SimpleGraph W) (v : U) (w : W)
    (k : ℕ) :
    (attachCopies T' T v w k).Adj = fun x y ↦ (T' ⊕g replicateGraph k T).Adj x y ∨
      (∃ i : Fin k, (x = Sum.inl v ∧ y = Sum.inr (i, w)) ∨
        (x = Sum.inr (i, w) ∧ y = Sum.inl v)) :=
  rfl

@[simp, grind =]
theorem attachCopies_adj {U W : Type*} {T' : SimpleGraph U} {T : SimpleGraph W} {v : U} {w : W}
    {k : ℕ} {x y : U ⊕ (Fin k × W)} :
    (attachCopies T' T v w k).Adj x y ↔ (T' ⊕g replicateGraph k T).Adj x y ∨
      (∃ i : Fin k, (x = Sum.inl v ∧ y = Sum.inr (i, w)) ∨
        (x = Sum.inr (i, w) ∧ y = Sum.inl v)) :=
  Iff.rfl

/-- Decidability of adjacency in `attachCopies`. -/
instance instDecidableRelAttachCopiesAdj {U W : Type*} (T' : SimpleGraph U) (T : SimpleGraph W)
    (v : U) (w : W) (k : ℕ) [DecidableEq U] [DecidableEq W]
    [DecidableRel T'.Adj] [DecidableRel T.Adj] :
    DecidableRel (attachCopies T' T v w k).Adj := fun x y ↦ by
  have : Decidable ((T' ⊕g replicateGraph k T).Adj x y) := by
    cases x <;> cases y <;> simp only [sum_adj] <;> infer_instance
  exact inferInstanceAs (Decidable ((T' ⊕g replicateGraph k T).Adj x y ∨
    (∃ i : Fin k, (x = Sum.inl v ∧ y = Sum.inr (i, w)) ∨
      (x = Sum.inr (i, w) ∧ y = Sum.inl v))))

/-- `T' ⊕g replicateGraph k T` is a spanning subgraph of `attachCopies T' T v w k`. -/
theorem sum_replicateGraph_le_attachCopies {U W : Type*} (T' : SimpleGraph U) (T : SimpleGraph W)
    (v : U) (w : W) (k : ℕ) :
    T' ⊕g replicateGraph k T ≤ attachCopies T' T v w k :=
  fun _ _ h ↦ Or.inl h

/-- Functoriality of `attachCopies` under graph isomorphisms on both factors. -/
def attachCopiesIso {U₁ U₂ W₁ W₂ : Type*}
    {T₁' : SimpleGraph U₁} {T₂' : SimpleGraph U₂}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (e' : T₁' ≃g T₂') (e : T₁ ≃g T₂) (v : U₁) (w : W₁) (k : ℕ) :
    attachCopies T₁' T₁ v w k ≃g attachCopies T₂' T₂ (e' v) (e w) k where
  toEquiv := (e'.sumCongr (replicateGraphIso k e)).toEquiv
  map_rel_iff' := by
    intro x y
    rcases x with u₁ | ⟨i, w₁⟩ <;> rcases y with u₂ | ⟨j, w₂⟩ <;>
      simp [e'.map_rel_iff, e.map_rel_iff]

@[simp, grind =]
theorem attachCopiesIso_apply_inl {U₁ U₂ W₁ W₂ : Type*}
    {T₁' : SimpleGraph U₁} {T₂' : SimpleGraph U₂}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (e' : T₁' ≃g T₂') (e : T₁ ≃g T₂) (v : U₁) (w : W₁) (k : ℕ) (u : U₁) :
    attachCopiesIso e' e v w k (Sum.inl u) = Sum.inl (e' u) :=
  rfl

@[simp, grind =]
theorem attachCopiesIso_apply_inr {U₁ U₂ W₁ W₂ : Type*}
    {T₁' : SimpleGraph U₁} {T₂' : SimpleGraph U₂}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (e' : T₁' ≃g T₂') (e : T₁ ≃g T₂) (v : U₁) (w : W₁) (k : ℕ) (i : Fin k) (u : W₁) :
    attachCopiesIso e' e v w k (Sum.inr (i, u)) = Sum.inr (i, e u) :=
  rfl

end Constructions

/-! ### Branches of a tree and Jordan's centroid theorem -/

section Centroid

/-- Given a graph `T` on `W`, a vertex `c : W`, and `x : W` with `x ≠ c`, the connected component
of `T.induce ({c}ᶜ)` containing `x`. -/
private def branchComp {W : Type*} (T : SimpleGraph W) (c : W) {x : W} (hx : x ≠ c) :
    (T.induce ({c}ᶜ : Set W)).ConnectedComponent :=
  (T.induce ({c}ᶜ : Set W)).connectedComponentMk ⟨x, hx⟩

/-- In a tree `T`, a vertex `u ≠ c` belongs to the component of `x ≠ c` in `T - c` if and only if
the unique path from `u` to `x` in `T` avoids `c`. -/
private lemma mem_branchComp_iff_path_avoids {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c x u : W} (hx : x ≠ c) (hu : u ≠ c) :
    (⟨u, hu⟩ : ({c}ᶜ : Set W)) ∈ (branchComp T c hx).supp ↔
      ∀ (p : T.Walk u x), p.IsPath → c ∉ p.support := by
  classical
  rw [ConnectedComponent.mem_supp_iff, branchComp, ConnectedComponent.eq]
  constructor
  · rintro ⟨q⟩ p hp hc
    have hqp : (q.map (Embedding.induce ({c}ᶜ : Set W)).toHom).toPath.val = p :=
      (hT.existsUnique_path u x).unique
        (q.map (Embedding.induce ({c}ᶜ : Set W)).toHom).toPath.property hp
    rw [← hqp] at hc
    have hsub := Walk.support_toPath_subset_support
      (q.map (Embedding.induce ({c}ᶜ : Set W)).toHom) hc
    rw [Walk.support_map, List.mem_map] at hsub
    rcases hsub with ⟨⟨z, hz⟩, _, hzc⟩; exact hz hzc
  · intro havoid; obtain ⟨p, hp⟩ := hT.connected.exists_isPath u x
    exact ⟨(p.induce ({c}ᶜ : Set W) fun z hz hzc ↦ havoid p hp (hzc ▸ hz)).copy
      (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- In a tree `T`, every component `C` of `T - c` contains a neighbor `r` of `c` in `T`. -/
private lemma exists_adj_in_comp_compl {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (c : W)
    (C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent) :
    ∃ r : ({c}ᶜ : Set W), r ∈ C.supp ∧ T.Adj c r.1 := by
  obtain ⟨⟨u, hu⟩, huC⟩ := C.nonempty_supp
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath c u
  have hnil : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hu)
  have hadj : T.Adj c p.snd := p.adj_snd hnil; have hrc : p.snd ≠ c := hadj.ne.symm
  refine ⟨⟨p.snd, hrc⟩, ?_, hadj⟩
  rw [← huC]
  have hc_not_tail : c ∉ p.tail.support :=
    (Walk.cons_isPath_iff hadj p.tail).mp ((Walk.cons_tail_eq p hnil).symm ▸ hp) |>.2
  exact ConnectedComponent.eq.mpr ⟨(p.tail.induce ({c}ᶜ : Set W)
    fun z hz hzc ↦ hc_not_tail (hzc ▸ hz)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- In a tree `T`, if `r₁, r₂` are neighbors of `c` in the same component of `T - c`, then
`r₁ = r₂`. -/
private lemma eq_of_adj_same_comp_compl {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c r₁ r₂ : W} (h₁ : T.Adj c r₁) (h₂ : T.Adj c r₂)
    (hsame : branchComp T c h₁.ne.symm = branchComp T c h₂.ne.symm) : r₁ = r₂ := by
  by_contra hne
  have hmem : (⟨r₁, h₁.ne.symm⟩ : ({c}ᶜ : Set W)) ∈ (branchComp T c h₂.ne.symm).supp := by
    rw [← hsame]; exact ConnectedComponent.connectedComponentMk_mem
  have havoid := (mem_branchComp_iff_path_avoids hT h₂.ne.symm h₁.ne.symm).mp hmem
  let p : T.Walk r₁ r₂ := Walk.cons h₁.symm (Walk.cons h₂ Walk.nil)
  exact havoid p (by rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]; simp [h₁.ne.symm, h₂.ne, hne])
    (by simp [p])

/-- When moving from `c` to an adjacent vertex `r` in a tree `T`, the component of `c` in `T - r`
consists precisely of `c` together with all vertices outside the component of `r` in `T - c`. -/
private lemma supp_branchComp_compl_adj {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) {c r : W}
    (hadj : T.Adj c r) :
    Subtype.val '' (branchComp T r hadj.ne).supp =
      Set.univ \ (Subtype.val '' (branchComp T c hadj.ne.symm).supp) := by
  ext u
  simp only [Set.mem_image, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff,
    exists_and_right, exists_eq_right, Set.mem_sdiff, Set.mem_univ, true_and, not_exists]
  by_cases huc : u = c
  · subst huc; exact ⟨fun _ hne ↦ (hne rfl).elim,
      fun _ ↦ ⟨hadj.ne, ConnectedComponent.connectedComponentMk_mem⟩⟩
  by_cases hur : u = r
  · subst hur; exact ⟨fun ⟨hne, _⟩ ↦ (hne rfl).elim,
      fun h ↦ (h hadj.ne.symm ConnectedComponent.connectedComponentMk_mem).elim⟩
  simp only [hur, huc, not_false_eq_true, exists_true_left, forall_true_left]
  rw [mem_branchComp_iff_path_avoids hT hadj.ne hur,
    mem_branchComp_iff_path_avoids hT hadj.ne.symm huc]
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u c; obtain ⟨q, hq⟩ := hT.connected.exists_isPath u r
  constructor
  · intro h_uc h_ur
    exact h_ur (p.concat hadj) (hp.concat (h_uc p hp) hadj)
      (p.support_subset_support_concat hadj p.end_mem_support)
  · intro h_not_ur p' hp' hr_in_p'
    have hc_in_q : c ∈ q.support := by
      by_contra hc_not_q
      exact h_not_ur fun q' hq' ↦ by rwa [(hT.existsUnique_path u r).unique hq' hq]
    rw [(hT.existsUnique_path u c).unique hp' hp] at hr_in_p'
    exact hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath hp hq hadj hr_in_p' hc_in_q

/-- Jordan's centroid theorem for finite trees: every finite tree `T` on `W` contains a vertex
`c : W` such that every connected component of `T.induce ({c}ᶜ)` has at most `Fintype.card W / 2`
vertices. -/
private theorem exists_centroid_of_isTree {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) :
    ∃ c : W, ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent,
      C.supp.ncard ≤ Fintype.card W / 2 := by
  classical
  let branchSize : W → W → ℕ := fun c x ↦
    if hx : x ≠ c then (branchComp T c hx).supp.ncard else 0
  let maxComp : W → ℕ := fun c ↦ Finset.sup Finset.univ (branchSize c)
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ maxComp
    (Finset.univ_nonempty_iff.mpr hT.connected.nonempty)
  refine ⟨c, fun C ↦ ?_⟩; by_contra hgt; push Not at hgt
  obtain ⟨⟨r, hrc⟩, hrC, hadj⟩ := exists_adj_in_comp_compl hT c C
  have hC_eq : C = branchComp T c hadj.ne.symm := hrC.symm
  have hCr_card : (Subtype.val '' C.supp).ncard = C.supp.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hcomp_c_in_r : (branchComp T r hadj.ne).supp.ncard = Fintype.card W - C.supp.ncard := by
    have himg := supp_branchComp_compl_adj hT hadj; rw [← hC_eq] at himg
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, hCr_card]
  have h_le_half : (branchComp T r hadj.ne).supp.ncard ≤ Fintype.card W / 2 := by
    rw [hcomp_c_in_r]; omega
  have h_max_r_lt : maxComp r < C.supp.ncard := by
    change Finset.sup Finset.univ (branchSize r) < C.supp.ncard
    rw [Finset.sup_lt_iff (by omega : 0 < C.supp.ncard)]; intro x _
    by_cases hxr : x = r
    · simp only [branchSize, hxr, ne_eq, not_true_eq_false, ↓reduceDIte]; omega
    · simp only [branchSize, hxr, ne_eq, not_false_eq_true, ↓reduceDIte]
      let D := branchComp T r hxr
      by_cases hD : D = branchComp T r hadj.ne
      · change D.supp.ncard < C.supp.ncard; rw [hD]; omega
      · have hdisj_img : Disjoint (Subtype.val '' D.supp)
            (Subtype.val '' (branchComp T r hadj.ne).supp) :=
          Set.disjoint_image_of_injective Subtype.val_injective
            ((T.induce ({r}ᶜ : Set W)).pairwise_disjoint_supp_connectedComponent hD)
        rw [supp_branchComp_compl_adj hT hadj, ← hC_eq] at hdisj_img
        have hsubD : Subtype.val '' D.supp ⊂ Subtype.val '' C.supp := by
          refine lt_of_le_of_ne (fun z hz ↦ by
            by_contra hzC; exact Set.disjoint_left.mp hdisj_img hz ⟨Set.mem_univ z, hzC⟩)
            fun heq ↦ ?_
          have hr_in_C : r ∈ Subtype.val '' C.supp := ⟨⟨r, hrc⟩, hrC, rfl⟩
          rw [← heq] at hr_in_C; rcases hr_in_C with ⟨⟨z, hzr⟩, _, hzr_eq⟩; exact hzr hzr_eq
        have hcard_lt := Set.ncard_lt_ncard hsubD (Set.toFinite _)
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hCr_card] at hcard_lt
  have hle_c : C.supp.ncard ≤ maxComp c := by
    have hbr_eq : branchSize c r = C.supp.ncard := by simp [branchSize, hadj.ne.symm, hC_eq]
    rw [← hbr_eq]; exact Finset.le_sup (f := branchSize c) (Finset.mem_univ r)
  have hmin := hc_min r (Finset.mem_univ r); omega

end Centroid

/-! ### General branch-attachment copy lemmas -/

section BranchEmbedding

/-- In a tree `T`, the connected component of `x ≠ c` in `T - c` contains a neighbor `r` of `c`
whose branch is that component, and no other neighbor of `c` belongs to that component. -/
private lemma existsUnique_adj_in_branchComp {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c x : W} (hx : x ≠ c) :
    ∃ r : W, ∃ hr : T.Adj c r, branchComp T c hx = branchComp T c hr.ne.symm := by
  obtain ⟨⟨r, hrc⟩, hr_mem, hadj⟩ := exists_adj_in_comp_compl hT c (branchComp T c hx)
  exact ⟨r, hadj, hr_mem.symm⟩

/-- General singleton-subtree attachment lemma: if `c : W` is a vertex of a finite tree `T` such
that for every neighbor `r` of `c`, the branch `B(c, r)` of `T - c` containing `r` admits a copy in
`T` mapping `r` to `w`, then `attachCopies (T.induce {v₀}) T ⟨v₀, rfl⟩ w k` (for some `k : ℕ`)
contains a copy of `T` hitting `Sum.inl ⟨v₀, rfl⟩`. -/
private lemma exists_copy_attachCopies_singleton_of_branches {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (v₀ c w : W)
    (hbr : ∀ (r : W) (hr : T.Adj c r),
      ∃ g : (branchComp T c hr.ne.symm).toSimpleGraph.Copy T,
        g ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ = w) :
    ∃ k : ℕ, ∃ f : T.Copy
      (attachCopies (T.induce ({v₀} : Set W)) T ⟨v₀, Set.mem_singleton v₀⟩ w k),
      Sum.inl ⟨v₀, Set.mem_singleton v₀⟩ ∈ Set.range f := by
  classical
  have hbrC : ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent, ∃ g : C.toSimpleGraph.Copy T,
      ∀ (r : W) (hrc : r ≠ c) (hrC : (⟨r, hrc⟩ : ({c}ᶜ : Set W)) ∈ C.supp),
        T.Adj c r → g ⟨⟨r, hrc⟩, hrC⟩ = w := by
    intro C; obtain ⟨⟨r₀, hr₀c⟩, hr₀C, hadj₀⟩ := exists_adj_in_comp_compl hT c C
    obtain ⟨g₀, hg₀⟩ := hbr r₀ hadj₀
    have hC_eq : C = branchComp T c hadj₀.ne.symm := hr₀C.symm; subst hC_eq
    exact ⟨g₀, fun r hrc hrC hadj ↦ by
      have : r = r₀ := eq_of_adj_same_comp_compl hT hadj hadj₀ hrC; subst this; exact hg₀⟩
  choose gC hgC using hbrC
  have h_gC_eq : ∀ (C₁ C₂ : (T.induce ({c}ᶜ : Set W)).ConnectedComponent) (_ : C₁ = C₂)
      (u : ({c}ᶜ : Set W)) (hu₁ : u ∈ C₁.supp) (hu₂ : u ∈ C₂.supp),
      gC C₁ ⟨u, hu₁⟩ = gC C₂ ⟨u, hu₂⟩ := fun _ _ h _ _ _ ↦ by subst h; rfl
  let k := Nat.card (T.induce ({c}ᶜ : Set W)).ConnectedComponent
  let eComp : (T.induce ({c}ᶜ : Set W)).ConnectedComponent ≃ Fin k :=
    Finite.equivFin (T.induce ({c}ᶜ : Set W)).ConnectedComponent
  let toFun : W → (({v₀} : Set W) ⊕ (Fin k × W)) := fun x ↦
    if hx : x = c then Sum.inl ⟨v₀, Set.mem_singleton v₀⟩ else Sum.inr (eComp (branchComp T c hx),
      gC (branchComp T c hx) ⟨⟨x, hx⟩, ConnectedComponent.connectedComponentMk_mem⟩)
  have hinj : Function.Injective toFun := fun x y hxy ↦ by
    by_cases hxc : x = c <;> by_cases hyc : y = c
    · rw [hxc, hyc]
    · simp only [toFun, hxc, hyc, dite_true, dite_false, reduceCtorEq] at hxy
    · simp only [toFun, hxc, hyc, dite_true, dite_false, reduceCtorEq] at hxy
    · simp only [toFun, hxc, hyc, dite_false, Sum.inr.injEq, Prod.mk.injEq] at hxy
      have hcomp_eq : branchComp T c hxc = branchComp T c hyc := eComp.injective hxy.1
      let C := branchComp T c hxc
      have hy_in_C : (⟨y, hyc⟩ : ({c}ᶜ : Set W)) ∈ C.supp := hcomp_eq.symm
      have hval' : gC C ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩ =
          gC C ⟨⟨y, hyc⟩, hy_in_C⟩ := hxy.2.trans (h_gC_eq _ _ hcomp_eq.symm ⟨y, hyc⟩
        ConnectedComponent.connectedComponentMk_mem hy_in_C)
      exact congrArg (fun z ↦ z.1.1) ((gC C).injective hval')
  have hhom : ∀ {x y : W}, T.Adj x y → (attachCopies (T.induce ({v₀} : Set W)) T
      ⟨v₀, Set.mem_singleton v₀⟩ w k).Adj (toFun x) (toFun y) := fun {x y} hxy ↦ by
    rw [attachCopies_adj]
    by_cases hxc : x = c
    · subst hxc; have hyc : y ≠ x := hxy.ne.symm
      have htx : toFun x = Sum.inl ⟨v₀, Set.mem_singleton v₀⟩ := by simp [toFun]
      have hty : toFun y = Sum.inr (eComp (branchComp T x hyc),
          gC (branchComp T x hyc) ⟨⟨y, hyc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
        simp [toFun, hyc]
      rw [htx, hty]; right; refine ⟨eComp (branchComp T x hyc), Or.inl ⟨rfl, ?_⟩⟩
      rw [hgC (branchComp T x hyc) y hyc ConnectedComponent.connectedComponentMk_mem hxy]
    · by_cases hyc : y = c
      · subst hyc
        have htx : toFun x = Sum.inr (eComp (branchComp T y hxc),
            gC (branchComp T y hxc) ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
          simp [toFun, hxc]
        have hty : toFun y = Sum.inl ⟨v₀, Set.mem_singleton v₀⟩ := by simp [toFun]
        rw [htx, hty]; right; refine ⟨eComp (branchComp T y hxc), Or.inr ⟨?_, rfl⟩⟩
        rw [hgC (branchComp T y hxc) x hxc ConnectedComponent.connectedComponentMk_mem hxy.symm]
      · have hcomp_xy : branchComp T c hxc = branchComp T c hyc :=
          ConnectedComponent.connectedComponentMk_eq_of_adj
            (show (T.induce ({c}ᶜ : Set W)).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy)
        have htx : toFun x = Sum.inr (eComp (branchComp T c hxc),
            gC (branchComp T c hxc) ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
          simp [toFun, hxc]
        have hty : toFun y = Sum.inr (eComp (branchComp T c hyc),
            gC (branchComp T c hyc) ⟨⟨y, hyc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
          simp [toFun, hyc]
        rw [htx, hty]; left; rw [SimpleGraph.sum_adj_inr, replicateGraph_adj]
        refine ⟨congrArg eComp hcomp_xy, ?_⟩
        let C := branchComp T c hxc
        have hy_in_C : (⟨y, hyc⟩ : ({c}ᶜ : Set W)) ∈ C.supp := hcomp_xy.symm
        rw [h_gC_eq _ _ hcomp_xy.symm ⟨y, hyc⟩ ConnectedComponent.connectedComponentMk_mem hy_in_C]
        exact (gC C).toHom.map_rel (show C.toSimpleGraph.Adj
          ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩ ⟨⟨y, hyc⟩, hy_in_C⟩ from hxy)
  exact ⟨k, ⟨⟨toFun, @hhom⟩, hinj⟩, ⟨c, by simp [toFun]⟩⟩

/-- Rooted embedding of a branch of size `≤ 2` (`K_1` or `K_2`) into any tree `T` with `|W| ≥ 2`
at any target vertex `w : W`. -/
private lemma exists_rooted_copy_of_card_le_two {U W : Type*} [Finite U] [Finite W]
    {B : SimpleGraph U} {T : SimpleGraph W} (hT : T.IsTree)
    (hcardB : Nat.card U ≤ 2) (hcardW : 2 ≤ Nat.card W) (r : U) (w : W) :
    ∃ g : B.Copy T, g r = w := by
  classical
  have : Fintype U := Fintype.ofFinite U; have : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hcardB hcardW
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w', hw'⟩ := hT.connected.preconnected.exists_adj_of_nontrivial w
  have hsub : Subsingleton {u : U // u ≠ r} := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
    by_contra hab
    have h3 : 3 ≤ ({r, a, b} : Finset U).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab]
      · simp [ha.symm, hb.symm]
    have hle : ({r, a, b} : Finset U).card ≤ Fintype.card U := Finset.card_le_univ _
    omega)⟩
  let toFun : U → W := fun u ↦ if u = r then w else w'
  have hinj : Function.Injective toFun := fun u₁ u₂ heq ↦ by
    by_cases h₁ : u₁ = r <;> by_cases h₂ : u₂ = r
    · rw [h₁, h₂]
    · simp only [toFun, h₁, h₂, ite_true, ite_false] at heq; exact (hw'.ne heq).elim
    · simp only [toFun, h₁, h₂, ite_true, ite_false] at heq; exact (hw'.ne heq.symm).elim
    · exact congrArg Subtype.val (hsub.elim (⟨u₁, h₁⟩ : {u : U // u ≠ r}) ⟨u₂, h₂⟩)
  have hhom : ∀ {u₁ u₂ : U}, B.Adj u₁ u₂ → T.Adj (toFun u₁) (toFun u₂) := fun {u₁ u₂} hadj ↦ by
    by_cases h₁ : u₁ = r <;> by_cases h₂ : u₂ = r
    · subst h₁ h₂; exact (B.loopless.irrefl _ hadj).elim
    · simp only [toFun, h₁, h₂, ite_true, ite_false]; exact hw'
    · simp only [toFun, h₁, h₂, ite_true, ite_false]; exact hw'.symm
    · have : u₁ = u₂ := congrArg Subtype.val
        (hsub.elim (⟨u₁, h₁⟩ : {u : U // u ≠ r}) ⟨u₂, h₂⟩)
      subst this; exact (B.loopless.irrefl _ hadj).elim
  exact ⟨⟨⟨toFun, @hhom⟩, hinj⟩, by simp [toFun]⟩

/-- General subtree attachment lemma: suppose `S : Set W`, `v : S`, `w : W`, `c ∈ S_src ⊆ W`,
and `eS : S_src ↪ S` carries `c` to `v` and preserves `T`-adjacency into `T.induce S`, while
every edge leaving `S_src` in `T` is incident to `c` and every connected component of `T - c`
disjoint from `S_src` admits a copy in `T` mapping its unique neighbor of `c` to `w`.
Then `attachCopies (T.induce S) T v w k` contains a copy of `T` hitting `Sum.inl v`. -/
private lemma exists_copy_attachCopies_of_subtree_cut {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) {S S_src : Set W} (v : S) (c : W) (hc : c ∈ S_src) (w : W)
    (eS : S_src ↪ S) (heS_c : eS ⟨c, hc⟩ = v)
    (heS_adj : ∀ {x y : S_src}, T.Adj x.1 y.1 → (T.induce S).Adj (eS x) (eS y))
    (hbdy : ∀ {x y : W}, x ∈ S_src → y ∉ S_src → T.Adj x y → x = c)
    (hbr : ∀ (r : W) (hr : T.Adj c r), r ∉ S_src →
      ∃ g : (branchComp T c hr.ne.symm).toSimpleGraph.Copy T,
        g ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ = w) :
    ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v w k),
      Sum.inl v ∈ Set.range f := by
  classical
  have hS_closed : ∀ {x y : W}, x ∉ S_src → T.Adj x y → y ≠ c → y ∉ S_src := by
    intro x y _ hxy hyc hyS; exact hyc (hbdy hyS ‹x ∉ S_src› hxy.symm)
  have hcomp_out : ∀ {x y : W} (hxc : x ≠ c) (hyc : y ≠ c),
      x ∉ S_src → branchComp T c hxc = branchComp T c hyc → y ∉ S_src := by
    intro x y hxc hyc hxS hsame
    rcases (ConnectedComponent.exact hsame :
        (T.induce ({c}ᶜ : Set W)).Reachable ⟨x, hxc⟩ ⟨y, hyc⟩) with ⟨q⟩
    have hwalk : ∀ {a b : ({c}ᶜ : Set W)} (p : (T.induce ({c}ᶜ : Set W)).Walk a b),
        a.1 ∉ S_src → b.1 ∉ S_src := by
      intro a b p; induction p with | nil => exact id | @cons _ u₂ _ hadj _ ih =>
        exact fun h ↦ ih (hS_closed h hadj u₂.2)
    exact hwalk q hxS
  have hbrC : ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent,
      (∃ u : ({c}ᶜ : Set W), u ∈ C.supp ∧ u.1 ∉ S_src) → ∃ g : C.toSimpleGraph.Copy T,
        ∀ (r : W) (hrc : r ≠ c) (hrC : (⟨r, hrc⟩ : ({c}ᶜ : Set W)) ∈ C.supp),
          T.Adj c r → g ⟨⟨r, hrc⟩, hrC⟩ = w := by
    intro C ⟨⟨u, huc⟩, huC, huS⟩
    obtain ⟨⟨r₀, hr₀c⟩, hr₀C, hadj₀⟩ := exists_adj_in_comp_compl hT c C
    obtain ⟨g₀, hg₀⟩ := hbr r₀ hadj₀
      (hcomp_out huc hadj₀.ne.symm huS (huC.trans hr₀C.symm))
    have hC_eq : C = branchComp T c hadj₀.ne.symm := hr₀C.symm; subst hC_eq
    exact ⟨g₀, fun r hrc hrC hadj ↦ by
      have : r = r₀ := eq_of_adj_same_comp_compl hT hadj hadj₀ hrC; subst this; exact hg₀⟩
  let OutComp := {C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent //
    ∃ u : ({c}ᶜ : Set W), u ∈ C.supp ∧ u.1 ∉ S_src}
  choose gC hgC using fun (C : OutComp) ↦ hbrC C.1 C.2
  have h_gC_eq : ∀ (C₁ C₂ : OutComp) (_ : C₁ = C₂) (u : ({c}ᶜ : Set W))
      (hu₁ : u ∈ C₁.1.supp) (hu₂ : u ∈ C₂.1.supp),
      gC C₁ ⟨u, hu₁⟩ = gC C₂ ⟨u, hu₂⟩ := fun _ _ h _ _ _ ↦ by subst h; rfl
  let k := Nat.card OutComp; let eComp : OutComp ≃ Fin k := Finite.equivFin OutComp
  let mkOut : ∀ (x : W) (_ : x ∉ S_src), OutComp := fun x hxS ↦
    have hxc : x ≠ c := fun h ↦ hxS (h ▸ hc)
    ⟨branchComp T c hxc, ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem, hxS⟩⟩
  let toFun : W → (S ⊕ (Fin k × W)) := fun x ↦
    if hxS : x ∈ S_src then Sum.inl (eS ⟨x, hxS⟩) else
      have hxc : x ≠ c := fun h ↦ hxS (h ▸ hc)
      Sum.inr (eComp (mkOut x hxS),
        gC (mkOut x hxS) ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩)
  have hinj : Function.Injective toFun := fun x y hxy ↦ by
    by_cases hxS : x ∈ S_src <;> by_cases hyS : y ∈ S_src
    · simp only [toFun, hxS, hyS, dite_true, Sum.inl.injEq] at hxy
      exact congrArg Subtype.val (eS.injective hxy)
    · simp only [toFun, hxS, hyS, dite_true, dite_false, reduceCtorEq] at hxy
    · simp only [toFun, hxS, hyS, dite_true, dite_false, reduceCtorEq] at hxy
    · simp only [toFun, hxS, hyS, dite_false, Sum.inr.injEq, Prod.mk.injEq] at hxy
      have hC_eq : mkOut x hxS = mkOut y hyS := eComp.injective hxy.1
      have hxc : x ≠ c := fun h ↦ hxS (h ▸ hc); have hyc : y ≠ c := fun h ↦ hyS (h ▸ hc)
      have hy_in : (⟨y, hyc⟩ : ({c}ᶜ : Set W)) ∈ (mkOut x hxS).1.supp :=
        (congrArg Subtype.val hC_eq).symm
      have hval' : gC (mkOut x hxS) ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩ =
          gC (mkOut x hxS) ⟨⟨y, hyc⟩, hy_in⟩ := hxy.2.trans (h_gC_eq _ _ hC_eq.symm ⟨y, hyc⟩
        ConnectedComponent.connectedComponentMk_mem hy_in)
      exact congrArg (fun z ↦ z.1.1) ((gC (mkOut x hxS)).injective hval')
  have hhom : ∀ {x y : W}, T.Adj x y →
      (attachCopies (T.induce S) T v w k).Adj (toFun x) (toFun y) := fun {x y} hxy ↦ by
    rw [attachCopies_adj]
    by_cases hxS : x ∈ S_src <;> by_cases hyS : y ∈ S_src
    · have htx : toFun x = Sum.inl (eS ⟨x, hxS⟩) := by simp [toFun, hxS]
      have hty : toFun y = Sum.inl (eS ⟨y, hyS⟩) := by simp [toFun, hyS]
      rw [htx, hty]; exact Or.inl (SimpleGraph.sum_adj_inl.mpr (heS_adj hxy))
    · have hxc : x = c := hbdy hxS hyS hxy; subst hxc
      have hyc : y ≠ x := fun h ↦ hyS (h ▸ hxS)
      have htx : toFun x = Sum.inl v := by simp [toFun, hxS, heS_c]
      have hty : toFun y = Sum.inr (eComp (mkOut y hyS),
          gC (mkOut y hyS) ⟨⟨y, hyc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
        simp [toFun, hyS]
      rw [htx, hty]; right; refine ⟨eComp (mkOut y hyS), Or.inl ⟨rfl, ?_⟩⟩
      rw [hgC (mkOut y hyS) y hyc ConnectedComponent.connectedComponentMk_mem hxy]
    · have hyc : y = c := hbdy hyS hxS hxy.symm; subst hyc
      have hxc : x ≠ y := fun h ↦ hxS (h ▸ hyS)
      have htx : toFun x = Sum.inr (eComp (mkOut x hxS),
          gC (mkOut x hxS) ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
        simp [toFun, hxS]
      have hty : toFun y = Sum.inl v := by simp [toFun, hyS, heS_c]
      rw [htx, hty]; right; refine ⟨eComp (mkOut x hxS), Or.inr ⟨?_, rfl⟩⟩
      rw [hgC (mkOut x hxS) x hxc ConnectedComponent.connectedComponentMk_mem hxy.symm]
    · have hxc : x ≠ c := fun h ↦ hxS (h ▸ hc); have hyc : y ≠ c := fun h ↦ hyS (h ▸ hc)
      have hC_eq : mkOut x hxS = mkOut y hyS := Subtype.ext
        (ConnectedComponent.connectedComponentMk_eq_of_adj
          (show (T.induce ({c}ᶜ : Set W)).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy))
      have htx : toFun x = Sum.inr (eComp (mkOut x hxS),
          gC (mkOut x hxS) ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
        simp [toFun, hxS]
      have hty : toFun y = Sum.inr (eComp (mkOut y hyS),
          gC (mkOut y hyS) ⟨⟨y, hyc⟩, ConnectedComponent.connectedComponentMk_mem⟩) := by
        simp [toFun, hyS]
      rw [htx, hty]; left; rw [SimpleGraph.sum_adj_inr, replicateGraph_adj]
      refine ⟨congrArg eComp hC_eq, ?_⟩
      have hy_in : (⟨y, hyc⟩ : ({c}ᶜ : Set W)) ∈ (mkOut x hxS).1.supp :=
        (congrArg Subtype.val hC_eq).symm
      rw [h_gC_eq _ _ hC_eq.symm ⟨y, hyc⟩ ConnectedComponent.connectedComponentMk_mem hy_in]
      exact (gC (mkOut x hxS)).toHom.map_rel (show (mkOut x hxS).1.toSimpleGraph.Adj
        ⟨⟨x, hxc⟩, ConnectedComponent.connectedComponentMk_mem⟩ ⟨⟨y, hyc⟩, hy_in⟩ from hxy)
  exact ⟨k, ⟨⟨toFun, @hhom⟩, hinj⟩, ⟨c, by simp [toFun, hc, heS_c]⟩⟩

/-- If `|W| ≥ 2` and every branch of `T - c` has at most `2` vertices, then `{c}` satisfies the
attachment copy property. -/
private lemma exists_copy_attachCopies_of_branches_le_two {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (c : W) (hcardW : 2 ≤ Fintype.card W)
    (hbr : ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent, C.supp.ncard ≤ 2) :
    ∀ (v : ({c} : Set W)) (w : W), ∃ k : ℕ,
      ∃ f : T.Copy (attachCopies (T.induce ({c} : Set W)) T v w k),
        Sum.inl v ∈ Set.range f := by
  intro ⟨v, hv⟩ w; rw [Set.mem_singleton_iff] at hv; subst hv
  exact exists_copy_attachCopies_singleton_of_branches hT v v w fun r hr ↦
    exists_rooted_copy_of_card_le_two hT (by rw [← ConnectedComponent.ncard_supp]; exact hbr _)
      (by rw [Nat.card_eq_fintype_card]; exact hcardW) _ w

/-- Every finite tree on `1, 2, 3, 4,` or `5` vertices satisfies the coprime-subtree attachment
property using a singleton subtree `{c}` centered at a centroid `c`. -/
private lemma exists_coprime_subtree_of_card_le_five {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hcard : Fintype.card W ≤ 5) :
    ∃ (S : Set W), (T.induce S).IsTree ∧ Nat.Coprime (Nat.card S) (Fintype.card W) ∧
      ∀ (v : S) (w : W), ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v w k),
        Sum.inl v ∈ Set.range f := by
  obtain ⟨c, hc⟩ := exists_centroid_of_isTree hT
  refine ⟨{c}, .of_subsingleton, by rw [Nat.card_unique]; exact Nat.coprime_one_left _, ?_⟩
  intro ⟨v, hv⟩ w
  by_cases h1 : Fintype.card W ≤ 1
  · rw [Set.mem_singleton_iff] at hv; subst hv
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp h1
    let toFun : W → (({v} : Set W) ⊕ (Fin 0 × W)) := fun _ ↦ Sum.inl ⟨v, Set.mem_singleton v⟩
    exact ⟨0, ⟨⟨toFun, fun {a b} hadj ↦ (hadj.ne (hsub.elim a b)).elim⟩,
      fun a b _ ↦ hsub.elim a b⟩, ⟨v, rfl⟩⟩
  · push Not at h1
    exact exists_copy_attachCopies_of_branches_le_two hT c h1
      (fun C ↦ by have := hc C; omega) ⟨v, hv⟩ w

end BranchEmbedding

/-! ### Seven-vertex tree analysis and main theorem -/

section SevenVertexTrees

/-- Classification of 3-vertex trees with a chosen root `r`: either `r` is adjacent to two distinct
vertices `x ≠ y` (a rooted cherry), or `B` is a path `r - x - y` (an endpoint-rooted `P_3`). -/
private lemma eq_cherry_or_path3_of_isTree_card_three {U : Type*} [Finite U]
    {B : SimpleGraph U} (hB : B.IsTree) (hcard : Nat.card U = 3) (r : U) :
    (∃ x y : U, x ≠ r ∧ y ≠ r ∧ x ≠ y ∧ (∀ u : U, u = r ∨ u = x ∨ u = y) ∧
      B.Adj r x ∧ B.Adj r y ∧ ¬B.Adj x y) ∨
    (∃ x y : U, x ≠ r ∧ y ≠ r ∧ x ≠ y ∧ (∀ u : U, u = r ∨ u = x ∨ u = y) ∧
      B.Adj r x ∧ B.Adj x y ∧ ¬B.Adj r y) := by
  classical
  have : Fintype U := Fintype.ofFinite U; rw [Nat.card_eq_fintype_card] at hcard
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hrx⟩ := hB.connected.preconnected.exists_adj_of_nontrivial r
  have hxr : x ≠ r := hrx.ne.symm
  have hex_y : ∃ y : U, y ≠ r ∧ y ≠ x := by
    by_contra! hall
    have hsub : (Finset.univ : Finset U) ⊆ {r, x} := fun u _ ↦
      (eq_or_ne u r).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [hall u h])
    have hle := Finset.card_le_card hsub
    have hpair : ({r, x} : Finset U).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hle; omega
  obtain ⟨y, hyr, hyx⟩ := hex_y
  have hall : ∀ u : U, u = r ∨ u = x ∨ u = y := fun u ↦ by
    by_contra! hne; rcases hne with ⟨hur, hux, huy⟩
    have h4 : 4 ≤ ({r, x, y, u} : Finset U).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [huy.symm]
      · simp [hyx.symm, hux.symm]
      · simp [hxr.symm, hyr.symm, hur.symm]
    have hle : ({r, x, y, u} : Finset U).card ≤ Fintype.card U := Finset.card_le_univ _; omega
  have hnocy : ¬(B.Adj r y ∧ B.Adj x y) := fun ⟨hry, hxy⟩ ↦
    hB.isAcyclic.cliqueFree_three {r, x, y} ⟨fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hrx
      · exact hry
      · exact hrx.symm
      · exact (hab rfl).elim
      · exact hxy
      · exact hry.symm
      · exact hxy.symm
      · exact (hab rfl).elim, by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyx.symm]
      · simp [hxr.symm, hyr.symm]⟩
  obtain ⟨p, hp⟩ := hB.connected.exists_isPath r y
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hyr.symm; have hrz : B.Adj r p.snd := p.adj_snd hnil
  rcases hall p.snd with hz | hz | hz
  · exact (hrz.ne hz.symm).elim
  · have hrx' : B.Adj r p.snd := hrz; have hznil : ¬p.tail.Nil := Walk.not_nil_of_ne (hz ▸ hyx.symm)
    have hxz₂ : B.Adj p.snd p.tail.snd := p.tail.adj_snd hznil
    rcases hall p.tail.snd with hz₂ | hz₂ | hz₂
    · have hp' : (Walk.cons hrx' p.tail).IsPath := (Walk.cons_tail_eq p hnil).symm ▸ hp
      have hmem : p.tail.snd ∈ p.tail.support :=
        List.mem_of_mem_tail (p.tail.snd_mem_tail_support hznil)
      rw [hz₂] at hmem; exact ((Walk.cons_isPath_iff hrx' p.tail).mp hp' |>.2 hmem).elim
    · exact (hxz₂.ne (hz.trans hz₂.symm)).elim
    · exact Or.inr ⟨x, y, hxr, hyr, hyx.symm, hall, hrx, hz₂ ▸ (hz ▸ hxz₂ : B.Adj x p.tail.snd),
        fun hry ↦ hnocy ⟨hry, hz₂ ▸ (hz ▸ hxz₂ : B.Adj x p.tail.snd)⟩⟩
  · have hry : B.Adj r y := hz ▸ hrz
    exact Or.inl ⟨x, y, hxr, hyr, hyx.symm, hall, hrx, hry, fun hxy ↦ hnocy ⟨hry, hxy⟩⟩

/-- Helper to build a `Copy` from a 3-element graph `{r, x, y}` into `T` given distinct images
preserving the specified edges. -/
private lemma exists_rooted_copy_of_three_verts {U W : Type*} {B : SimpleGraph U}
    {T : SimpleGraph W} {r x y : U} (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
    (hall : ∀ u : U, u = r ∨ u = x ∨ u = y)
    {w w₁ w₂ : W} (hw₁ : w₁ ≠ w) (hw₂ : w₂ ≠ w) (hw₁₂ : w₁ ≠ w₂)
    (he : ∀ {a b : U}, B.Adj a b → (a = r ∧ b = x ∨ a = x ∧ b = r) ∧ T.Adj w w₁ ∨
      (a = r ∧ b = y ∨ a = y ∧ b = r) ∧ T.Adj w w₂ ∨
      (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ T.Adj w₁ w₂) : ∃ g : B.Copy T, g r = w := by
  classical
  let toFun : U → W := fun u ↦ if u = r then w else if u = x then w₁ else w₂
  have htr : toFun r = w := by simp [toFun]
  have htx : toFun x = w₁ := by simp [toFun, hxr]
  have hty : toFun y = w₂ := by simp [toFun, hyr, hxy.symm]
  have hinj : Function.Injective toFun := fun a b hab ↦ by
    rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
    · rfl
    · rw [htr, htx] at hab; exact (hw₁ hab.symm).elim
    · rw [htr, hty] at hab; exact (hw₂ hab.symm).elim
    · rw [htx, htr] at hab; exact (hw₁ hab).elim
    · rfl
    · rw [htx, hty] at hab; exact (hw₁₂ hab).elim
    · rw [hty, htr] at hab; exact (hw₂ hab).elim
    · rw [hty, htx] at hab; exact (hw₁₂ hab.symm).elim
    · rfl
  have hhom : ∀ {a b : U}, B.Adj a b → T.Adj (toFun a) (toFun b) := fun {a b} hab ↦ by
    rcases he hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩ |
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
    · rwa [htr, htx]
    · rw [htx, htr]; exact h.symm
    · rwa [htr, hty]
    · rw [hty, htr]; exact h.symm
    · rwa [htx, hty]
    · rw [hty, htx]; exact h.symm
  exact ⟨⟨⟨toFun, @hhom⟩, hinj⟩, htr⟩

/-- A 3-vertex path `r - x - y` admits a copy mapping `r ↦ w` whenever `w` starts a 2-edge path
`w - w₁ - w₂` in `T`. -/
private lemma exists_rooted_copy_path3 {U W : Type*} {B : SimpleGraph U} {T : SimpleGraph W}
    {r x y : U} (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
    (hall : ∀ u : U, u = r ∨ u = x ∨ u = y) (hnadj : ¬B.Adj r y)
    {w w₁ w₂ : W} (hw₁ : T.Adj w w₁) (hw₂ : T.Adj w₁ w₂) (hw₂_ne : w₂ ≠ w) :
    ∃ g : B.Copy T, g r = w := by
  refine exists_rooted_copy_of_three_verts hxr hyr hxy hall hw₁.ne.symm hw₂_ne hw₂.ne
    fun {a b} hab ↦ ?_
  rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
  · exact (hab.ne rfl).elim
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hw₁⟩
  · exact (hnadj hab).elim
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hw₁⟩
  · exact (hab.ne rfl).elim
  · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hw₂⟩)
  · exact (hnadj hab.symm).elim
  · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hw₂⟩)
  · exact (hab.ne rfl).elim

/-- A 3-vertex cherry `x - r - y` admits a copy mapping `r ↦ w` whenever `w` has two distinct
neighbors `w₁ ≠ w₂` in `T`. -/
private lemma exists_rooted_copy_cherry {U W : Type*} {B : SimpleGraph U} {T : SimpleGraph W}
    {r x y : U} (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
    (hall : ∀ u : U, u = r ∨ u = x ∨ u = y) (hnadj : ¬B.Adj x y)
    {w w₁ w₂ : W} (hw₁ : T.Adj w w₁) (hw₂ : T.Adj w w₂) (hw₁₂ : w₁ ≠ w₂) :
    ∃ g : B.Copy T, g r = w := by
  refine exists_rooted_copy_of_three_verts hxr hyr hxy hall hw₁.ne.symm hw₂.ne.symm hw₁₂
    fun {a b} hab ↦ ?_
  rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
  · exact (hab.ne rfl).elim
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hw₁⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hw₂⟩)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hw₁⟩
  · exact (hab.ne rfl).elim
  · exact (hnadj hab).elim
  · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hw₂⟩)
  · exact (hnadj hab.symm).elim
  · exact (hab.ne rfl).elim

/-- If a connected graph `T` contains an edge `u - v` with `u ≠ w` and `v ≠ w`, then `w` is the
start of a 2-edge path `w - w₁ - w₂` in `T`. -/
private lemma exists_path2_from_of_edge_disjoint {W : Type*} {T : SimpleGraph W}
    (hconn : T.Connected) {u v : W} (huv : T.Adj u v) (w : W) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ w₁ w₂ : W, T.Adj w w₁ ∧ T.Adj w₁ w₂ ∧ w₂ ≠ w := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath w u
  have hnil : ¬p.Nil := Walk.not_nil_of_ne huw.symm
  have hww₁ : T.Adj w p.snd := p.adj_snd hnil
  by_cases hw₁u : p.snd = u
  · exact ⟨u, v, hw₁u ▸ hww₁, huv, hvw⟩
  · have htail_nil : ¬p.tail.Nil := Walk.not_nil_of_ne hw₁u
    have hw₁w₂ : T.Adj p.snd p.tail.snd := p.tail.adj_snd htail_nil
    have hw₂w : p.tail.snd ≠ w := by
      intro heq
      have hp_cons : p = Walk.cons hww₁ p.tail := (Walk.cons_tail_eq p hnil).symm
      have hp' : (Walk.cons hww₁ p.tail).IsPath := hp_cons ▸ hp
      have hw_not : w ∉ p.tail.support := (Walk.cons_isPath_iff hww₁ p.tail).mp hp' |>.2
      have hmem : p.tail.snd ∈ p.tail.support :=
        List.mem_of_mem_tail (p.tail.snd_mem_tail_support htail_nil)
      rw [heq] at hmem; exact hw_not hmem
    exact ⟨p.snd, p.tail.snd, hww₁, hw₁w₂, hw₂w⟩

/-- If a connected graph `T` has a path `p : T.Walk a b` of length `5`, then every vertex `w` is
the start of a path `q` of length `3` (3 edges, 4 distinct vertices). -/
private lemma exists_walk_isPath_length_three_of_length_five {W : Type*} {T : SimpleGraph W}
    (hconn : T.Connected) {a b : W} {p : T.Walk a b} (hp : p.IsPath) (hlen : p.length = 5)
    (w : W) : ∃ z : W, ∃ q : T.Walk w z, q.IsPath ∧ q.length = 3 := by
  classical
  have hmem_take : ∀ {u v : W} (q : T.Walk u v) (n : ℕ) {x : W},
      x ∈ (q.take n).support → x ∈ q.support := fun q n _ hx ↦ by
    rw [Walk.support_take] at hx; exact List.mem_of_mem_take hx
  have hmem_app_l : ∀ {u v z : W} (q₁ : T.Walk u v) (q₂ : T.Walk v z) {x : W},
      x ∈ q₁.support → x ∈ (q₁.append q₂).support := fun q₁ q₂ _ hx ↦
    Walk.support_subset_support_append_left q₁ q₂ hx
  have hmem_app_r : ∀ {u v z : W} (q₁ : T.Walk u v) (q₂ : T.Walk v z) {x : W},
      x ∈ q₂.support → x ∈ (q₁.append q₂).support := fun q₁ q₂ _ hx ↦ by
    rw [Walk.support_append_eq_support_dropLast_append]; exact List.mem_append_right _ hx
  have h_from_supp : ∀ u ∈ p.support, ∃ z : W, ∃ q : T.Walk u z, q.IsPath ∧ q.length = 3 := by
    intro u hup
    obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hup
    have hsum : p₁.length + p₂.length = 5 := by
      have := congrArg Walk.length hp_eq.symm; rwa [Walk.length_append, hlen] at this
    by_cases h2 : 3 ≤ p₂.length
    · refine ⟨p₂.getVert 3, p₂.take 3, hp₂.take 3, ?_⟩
      rw [Walk.take_length, inf_eq_left.mpr h2]
    · have h1 : 3 ≤ p₁.length := by omega
      refine ⟨p₁.reverse.getVert 3, p₁.reverse.take 3, hp₁.reverse.take 3, ?_⟩
      rw [Walk.take_length, Walk.length_reverse, inf_eq_left.mpr h1]
  obtain ⟨r, hr⟩ := hconn.exists_isPath w a
  have h_ind : ∀ {x y : W} (s : T.Walk x y), s.IsPath → y ∈ p.support →
      ∃ z : W, ∃ q : T.Walk x z, q.IsPath ∧ q.length = 3 := by
    intro x y s hs hyp
    induction s with
    | nil => exact h_from_supp _ hyp
    | @cons u₁ u₂ u₃ hadj s ih =>
      by_cases hu₁p : u₁ ∈ p.support
      · exact h_from_supp u₁ hu₁p
      · by_cases hu₂p : u₂ ∈ p.support
        · obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hu₂p
          have hsum : p₁.length + p₂.length = 5 := by
            have := congrArg Walk.length hp_eq.symm; rwa [Walk.length_append, hlen] at this
          by_cases h2 : 2 ≤ p₂.length
          · refine ⟨p₂.getVert 2, Walk.cons hadj (p₂.take 2), (hp₂.take 2).cons
              (fun hm ↦ hu₁p (hp_eq ▸ hmem_app_r p₁ p₂ (hmem_take p₂ 2 hm))), ?_⟩
            rw [Walk.length_cons, Walk.take_length, inf_eq_left.mpr h2]
          · have h1 : 2 ≤ p₁.length := by omega
            refine ⟨p₁.reverse.getVert 2, Walk.cons hadj (p₁.reverse.take 2),
              (hp₁.reverse.take 2).cons (fun hm ↦ ?_), ?_⟩
            · have hm1 := hmem_take p₁.reverse 2 hm
              rw [Walk.support_reverse, List.mem_reverse] at hm1
              exact hu₁p (hp_eq ▸ hmem_app_l p₁ p₂ hm1)
            · rw [Walk.length_cons, Walk.take_length, Walk.length_reverse, inf_eq_left.mpr h1]
        · by_cases hslen : 2 ≤ s.length
          · refine ⟨s.getVert 2, Walk.cons hadj (s.take 2), (hs.of_cons.take 2).cons
              (fun hm ↦ ((Walk.cons_isPath_iff hadj s).mp hs).2 (hmem_take s 2 hm)), ?_⟩
            rw [Walk.length_cons, Walk.take_length, inf_eq_left.mpr hslen]
          · cases s with
            | nil => exact (hu₂p hyp).elim
            | @cons _ v₁ _ hadj₂ s' => cases s' with
              | nil =>
                obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hyp
                have hsum : p₁.length + p₂.length = 5 := by
                  have := congrArg Walk.length hp_eq.symm; rwa [Walk.length_append, hlen] at this
                by_cases h2 : 1 ≤ p₂.length
                · refine ⟨p₂.getVert 1, Walk.cons hadj (Walk.cons hadj₂ (p₂.take 1)),
                    ((hp₂.take 1).cons (fun hm ↦ hu₂p
                      (hp_eq ▸ hmem_app_r p₁ p₂ (hmem_take p₂ 1 hm)))).cons ?_, ?_⟩
                  · simp only [Walk.support_cons, List.mem_cons, not_or]
                    exact ⟨hadj.ne, fun hm ↦ hu₁p (hp_eq ▸ hmem_app_r p₁ p₂ (hmem_take p₂ 1 hm))⟩
                  · rw [Walk.length_cons, Walk.length_cons, Walk.take_length, inf_eq_left.mpr h2]
                · have h1 : 1 ≤ p₁.length := by omega
                  refine ⟨p₁.reverse.getVert 1,
                    Walk.cons hadj (Walk.cons hadj₂ (p₁.reverse.take 1)),
                    ((hp₁.reverse.take 1).cons (fun hm ↦ ?_)).cons ?_, ?_⟩
                  · have hm1 := hmem_take p₁.reverse 1 hm
                    rw [Walk.support_reverse, List.mem_reverse] at hm1
                    exact hu₂p (hp_eq ▸ hmem_app_l p₁ p₂ hm1)
                  · simp only [Walk.support_cons, List.mem_cons, not_or]
                    refine ⟨hadj.ne, fun hm ↦ ?_⟩
                    have hm1 := hmem_take p₁.reverse 1 hm
                    rw [Walk.support_reverse, List.mem_reverse] at hm1
                    exact hu₁p (hp_eq ▸ hmem_app_l p₁ p₂ hm1)
                  · rw [Walk.length_cons, Walk.length_cons, Walk.take_length, Walk.length_reverse,
                      inf_eq_left.mpr h1]
              | cons _ _ => simp only [Walk.length_cons] at hslen; omega
  exact h_ind r hr p.start_mem_support

/-- Build a `B.Copy G` given an injection `ι : U → W` mapping `U` into `{a₀, a₁, a₂, a₃} ⊆ W`
(either a claw `a₀ - a₁ - {a₂, a₃}` or a path `a₀ - a₁ - a₂ - a₃`) and target images
`b₀, b₁, b₂, b₃ : V`. -/
private lemma exists_copy_of_four_verts {U V W : Type*} {B : SimpleGraph U}
    {G : SimpleGraph V} {T : SimpleGraph W} (ι : U → W) (hι : Function.Injective ι)
    (hB : ∀ {p q : U}, B.Adj p q → T.Adj (ι p) (ι q)) (u₀ : U) (a₀ a₁ a₂ a₃ : W)
    (hu₀ : ι u₀ = a₀) (hall : ∀ u : U, ι u = a₀ ∨ ι u = a₁ ∨ ι u = a₂ ∨ ι u = a₃)
    (ha : ([a₀, a₁, a₂, a₃] : List W).Nodup) (hn02 : ¬T.Adj a₀ a₂) (hn03 : ¬T.Adj a₀ a₃)
    (b₀ b₁ b₂ b₃ : V) (hb : ([b₀, b₁, b₂, b₃] : List V).Nodup)
    (h01' : G.Adj b₀ b₁) (h12' : G.Adj b₁ b₂)
    (hlast : (¬T.Adj a₂ a₃ ∧ G.Adj b₁ b₃) ∨ (¬T.Adj a₁ a₃ ∧ G.Adj b₂ b₃)) :
    ∃ g : B.Copy G, g u₀ = b₀ := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at ha hb
  rcases ha with ⟨⟨ha01, ha02, ha03⟩, ⟨ha12, ha13⟩, ha23⟩
  rcases hb with ⟨⟨hb01, hb02, hb03⟩, ⟨hb12, hb13⟩, hb23⟩
  let f : W → V := fun z ↦
    if z = a₀ then b₀ else if z = a₁ then b₁ else if z = a₂ then b₂ else b₃
  have hf0 : f a₀ = b₀ := by simp [f]
  have hf1 : f a₁ = b₁ := by simp [f, Ne.symm ha01]
  have hf2 : f a₂ = b₂ := by simp [f, Ne.symm ha02, Ne.symm ha12]
  have hf3 : f a₃ = b₃ := by simp [f, Ne.symm ha03, Ne.symm ha13, Ne.symm ha23]
  have hinj : Function.Injective (fun u ↦ f (ι u)) := fun x y hxy ↦ by
    rcases hall x with hx | hx | hx | hx <;> rcases hall y with hy | hy | hy | hy <;>
      simp only [hx, hy, hf0, hf1, hf2, hf3] at hxy <;>
      first
      | exact hι (hx.trans hy.symm)
      | exact absurd hxy hb01 | exact absurd hxy hb02 | exact absurd hxy hb03
      | exact absurd hxy.symm hb01 | exact absurd hxy hb12 | exact absurd hxy hb13
      | exact absurd hxy.symm hb02 | exact absurd hxy.symm hb12 | exact absurd hxy hb23
      | exact absurd hxy.symm hb03 | exact absurd hxy.symm hb13 | exact absurd hxy.symm hb23
  have hhom : ∀ {x y : U}, B.Adj x y → G.Adj (f (ι x)) (f (ι y)) := fun {x y} hab ↦ by
    have hT := hB hab
    rcases hall x with hx | hx | hx | hx <;> rcases hall y with hy | hy | hy | hy <;>
      simp only [hx, hy, hf0, hf1, hf2, hf3] at hT ⊢
    all_goals first
      | exact absurd hT (T.loopless.irrefl _) | exact h01' | exact h01'.symm
      | exact h12' | exact h12'.symm | exact absurd hT hn02 | exact absurd hT.symm hn02
      | exact absurd hT hn03 | exact absurd hT.symm hn03
      | (rcases hlast with ⟨_, h13'⟩ | ⟨hn13, _⟩ <;> [exact h13'; exact absurd hT hn13])
      | (rcases hlast with ⟨_, h13'⟩ | ⟨hn13, _⟩ <;> [exact h13'.symm; exact absurd hT.symm hn13])
      | (rcases hlast with ⟨hn23, _⟩ | ⟨_, h23'⟩ <;> [exact absurd hT hn23; exact h23'])
      | (rcases hlast with ⟨hn23, _⟩ | ⟨_, h23'⟩ <;> [exact absurd hT.symm hn23; exact h23'.symm])
  exact ⟨⟨⟨fun u ↦ f (ι u), @hhom⟩, hinj⟩, show f (ι u₀) = b₀ by rw [hu₀, hf0]⟩

/-- In a tree `T`, if a branch `B` of `T - c` containing neighbor `r` of `c` lies inside
`{r, x, y}` and `¬T.Adj x y`, then `r` is the unique neighbor of `x` in `T`. -/
private lemma branch_leaf_adj_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c r x y : W} (hr : T.Adj c r) (hxr : x ≠ r)
    (hx_mem : x ∈ Subtype.val '' (branchComp T c hr.ne.symm).supp)
    (hsub : Subtype.val '' (branchComp T c hr.ne.symm).supp ⊆ {r, x, y})
    (hnxy : ¬T.Adj x y) : ∀ z : W, T.Adj x z → z = r := by
  intro z hxz; obtain ⟨⟨_, hxc⟩, hxB, rfl⟩ := hx_mem
  by_cases hzc : z = c
  · subst hzc; exact absurd (eq_of_adj_same_comp_compl hT hxz.symm hr hxB) hxr
  · have hzB := (branchComp T c hr.ne.symm).mem_supp_of_adj_mem_supp hxB
      (show (T.induce ({c}ᶜ : Set W)).Adj ⟨_, hxc⟩ ⟨z, hzc⟩ from hxz)
    rcases hsub ⟨⟨z, hzc⟩, hzB, rfl⟩ with rfl | rfl | rfl <;>
      first | rfl | exact absurd hxz (T.loopless.irrefl _) | exact absurd hxz hnxy

/-- If `x ≠ r` has `r` as its only neighbor in `T`, then its branch in `T - r` has size `≤ 2`. -/
private lemma branchComp_compl_card_le_two_of_adj_eq {W : Type*} {T : SimpleGraph W}
    {r x : W} (hxr : x ≠ r) (hx_adj : ∀ z : W, T.Adj x z → z = r) :
    (branchComp T r hxr).supp.ncard ≤ 2 :=
  (Set.ncard_le_ncard (fun u hu ↦ by
    obtain ⟨q⟩ := ConnectedComponent.exact hu.symm
    cases q with | nil => rfl | @cons _ v _ hadj _ => exact absurd (hx_adj v.1 hadj) v.2 :
    (branchComp T r hxr).supp ⊆ {⟨x, hxr⟩}) (Set.toFinite _)).trans (by simp)

/-- If a branch `branchComp T c huc` of `T - c` has size `1`, then `T.Adj c u`. -/
private lemma adj_of_branchComp_ncard_eq_one {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {c u : W} (huc : u ≠ c) (h1 : (branchComp T c huc).supp.ncard = 1) : T.Adj c u := by
  obtain ⟨⟨r₀, hr₀c⟩, hr₀C, hadj₀⟩ := exists_adj_in_comp_compl hT c (branchComp T c huc)
  obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp h1
  have hmem : (⟨u, huc⟩ : ({c}ᶜ : Set W)) ∈ (branchComp T c huc).supp :=
    ConnectedComponent.connectedComponentMk_mem
  rw [hw₀, Set.mem_singleton_iff] at hr₀C hmem
  have hru : r₀ = u := congrArg Subtype.val (hr₀C.trans hmem.symm)
  exact hru ▸ hadj₀

/-- If a connected component `B` of `T - c` is covered by `a₀, a₁, a₂`, then its vertex image
in `W` is `{a₀.1.1, a₁.1.1, a₂.1.1}`. -/
private lemma branchComp_image_eq_triple {W : Type*} {T : SimpleGraph W} {c : W}
    {B : (T.induce ({c}ᶜ : Set W)).ConnectedComponent} {a₀ a₁ a₂ : B}
    (hall : ∀ u : B, u = a₀ ∨ u = a₁ ∨ u = a₂) :
    Subtype.val '' B.supp = {a₀.1.1, a₁.1.1, a₂.1.1} := by
  ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨z', hzc⟩, hzB, hz_eq⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hz_eq; rcases hall ⟨⟨z', hzc⟩, hzB⟩ with h | h | h <;>
      [exact Or.inl (congrArg (fun t ↦ t.1.1) h);
       exact Or.inr (Or.inl (congrArg (fun t ↦ t.1.1) h));
       exact Or.inr (Or.inr (congrArg (fun t ↦ t.1.1) h))]
  · rcases h with rfl | rfl | rfl <;>
      [exact ⟨a₀.1, a₀.2, rfl⟩; exact ⟨a₁.1, a₁.2, rfl⟩; exact ⟨a₂.1, a₂.2, rfl⟩]

/-- Case 2a of the 7-vertex tree lemma: `T - c` has a cherry branch `B` of size `3` and another
branch `B' ≠ B` of size `3`. -/
private lemma exists_coprime_subtree_of_card_seven_two_branches {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hcard : Fintype.card W = 7) {c r x y : W}
    (hr : T.Adj c r) (hxc : x ≠ c) (hyc : y ≠ c) (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
    (hrx : T.Adj r x) (hry : T.Adj r y)
    (hB_img : Subtype.val '' (branchComp T c hr.ne.symm).supp = {r, x, y})
    (hx_adj : ∀ z : W, T.Adj x z → z = r) (hy_adj : ∀ z : W, T.Adj y z → z = r)
    (hr_adj : ∀ z : W, T.Adj r z → z = c ∨ z = x ∨ z = y)
    (hB_cher : ∀ {w w₁ w₂ : W}, T.Adj w w₁ → T.Adj w w₂ → w₁ ≠ w₂ →
      ∃ g : (branchComp T c hr.ne.symm).toSimpleGraph.Copy T,
        g ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ = w)
    {B' : (T.induce ({c}ᶜ : Set W)).ConnectedComponent}
    (hB'B : B' ≠ branchComp T c hr.ne.symm) (hB'3 : B'.supp.ncard = 3) :
    ∃ (S : Set W), (T.induce S).IsTree ∧ Nat.Coprime (Nat.card S) (Fintype.card W) ∧
      ∀ (v : S) (w : W), ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v w k),
        Sum.inl v ∈ Set.range f := by
  let B := branchComp T c hr.ne.symm; have hrc : r ≠ c := hr.ne.symm
  obtain ⟨⟨r', hr'c⟩, hr'B', hadj'⟩ := exists_adj_in_comp_compl hT c B'
  have hr'c' : r' ≠ c := hr'c; have hB'_eq : B' = branchComp T c hadj'.ne.symm := hr'B'.symm
  have hBB'_disj : Disjoint (Subtype.val '' B.supp) (Subtype.val '' B'.supp) :=
    Set.disjoint_image_of_injective Subtype.val_injective
      ((T.induce ({c}ᶜ : Set W)).pairwise_disjoint_supp_connectedComponent hB'B.symm)
  have hr'_not_B : r' ∉ ({r, x, y} : Set W) := by
    rw [← hB_img]; exact Set.disjoint_right.mp hBB'_disj ⟨⟨r', hr'c⟩, hr'B', rfl⟩
  have hW_eq : {c} ∪ Subtype.val '' B.supp ∪ Subtype.val '' B'.supp = Set.univ := by
    apply (Set.eq_univ_iff_ncard _).mpr
    have hcB : c ∉ Subtype.val '' B.supp := by rintro ⟨u, _, huc⟩; exact u.2 huc
    have hcB' : c ∉ Subtype.val '' B'.supp := by rintro ⟨u, _, huc⟩; exact u.2 huc
    have h1 : ({c} ∪ Subtype.val '' B.supp).ncard = 4 := by
      rw [Set.singleton_union, Set.ncard_insert_of_notMem hcB, hB_img, Set.ncard_insert_of_notMem
        (show r ∉ ({x, y} : Set W) by simp [hxr.symm, hyr.symm]), Set.ncard_pair hxy]
    have hdisj : Disjoint ({c} ∪ Subtype.val '' B.supp) (Subtype.val '' B'.supp) := by
      rw [Set.disjoint_union_left, Set.disjoint_singleton_left]; exact ⟨hcB', hBB'_disj⟩
    rw [Set.ncard_union_eq hdisj, h1, Set.ncard_image_of_injective _ Subtype.val_injective,
      hB'3, Nat.card_eq_fintype_card, hcard]
  have hBc_supp : Subtype.val '' (branchComp T r hr.ne).supp = ({r, x, y} : Set W)ᶜ := by
    rw [supp_branchComp_compl_adj hT hr, ← hB_img, ← Set.compl_eq_univ_sdiff]
  have hBc_sub : ∀ (v₂ v₃ : B') (_ : ∀ u : B', u = ⟨⟨r', hr'c⟩, hr'B'⟩ ∨ u = v₂ ∨ u = v₃)
      (u : branchComp T r hr.ne), u.1.1 = c ∨ u.1.1 = r' ∨ u.1.1 = v₂.1.1 ∨ u.1.1 = v₃.1.1 := by
    intro v₂ v₃ hallB' u
    have hu_in : u.1.1 ∈ ({r, x, y} : Set W)ᶜ := by rw [← hBc_supp]; exact ⟨u.1, u.2, rfl⟩
    have huW : u.1.1 ∈ ({c} ∪ Subtype.val '' B.supp ∪ Subtype.val '' B'.supp : Set W) := by
      rw [hW_eq]; trivial
    rw [hB_img, branchComp_image_eq_triple hallB'] at huW
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff] at huW
    rcases huW with ((h | h | h | h) | (h | h | h)) <;> simp [h] at hu_in ⊢
  have hleaf_br : ∀ (s : W) (hs : T.Adj r s) (w : W), (∀ z : W, T.Adj s z → z = r) →
      ∃ g : (branchComp T r hs.ne.symm).toSimpleGraph.Copy T,
        g ⟨⟨s, hs.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ = w := fun s hs w h_adj ↦
    exists_rooted_copy_of_card_le_two hT (by
      rw [← ConnectedComponent.ncard_supp]; exact branchComp_compl_card_le_two_of_adj_eq _ h_adj)
      (by rw [Nat.card_eq_fintype_card, hcard]; omega) _ w
  rcases eq_cherry_or_path3_of_isTree_card_three
      ((hT.isAcyclic.induce _).isTree_connectedComponent B')
      (by rw [← ConnectedComponent.ncard_supp, hB'3]) ⟨⟨r', hr'c⟩, hr'B'⟩ with
      ⟨xB', yB', hx'r', hy'r', hx'y', hallB', hr'x', hr'y', hnx'y'⟩ |
      ⟨xB', yB', hx'r', hy'r', hx'y', hallB', hr'x', hx'y'_adj, hnr'y'⟩
  · let x' := xB'.1.1; let y' := yB'.1.1
    have hx'c : x' ≠ c := xB'.1.2; have hy'c : y' ≠ c := yB'.1.2
    have hx'r'_W : x' ≠ r' := fun h ↦ hx'r' (Subtype.ext (Subtype.ext h))
    have hy'r'_W : y' ≠ r' := fun h ↦ hy'r' (Subtype.ext (Subtype.ext h))
    have hx'y'_W : x' ≠ y' := fun h ↦ hx'y' (Subtype.ext (Subtype.ext h))
    have hncx' : ¬T.Adj c x' := fun h ↦ hx'r'_W
      (eq_of_adj_same_comp_compl hT h hadj' (by rw [← hB'_eq]; exact xB'.2))
    have hncy' : ¬T.Adj c y' := fun h ↦ hy'r'_W
      (eq_of_adj_same_comp_compl hT h hadj' (by rw [← hB'_eq]; exact yB'.2))
    have hrr' : r ≠ r' := fun h ↦ hr'_not_B (by simp [h])
    refine ⟨{c}, .of_subsingleton, by rw [Nat.card_unique]; exact Nat.coprime_one_left _, ?_⟩
    intro ⟨v, hv⟩ w
    rw [show (⟨v, hv⟩ : ({c} : Set W)) = ⟨c, Set.mem_singleton c⟩ from Subtype.ext hv]
    by_cases hdeg2 : ∃ w₁ w₂ : W, T.Adj w w₁ ∧ T.Adj w w₂ ∧ w₁ ≠ w₂
    · obtain ⟨w₁, w₂, hw₁, hw₂, hw₁₂⟩ := hdeg2
      refine exists_copy_attachCopies_singleton_of_branches hT c c w fun s hs ↦ ?_
      have hsW : s ∈ ({c} ∪ Subtype.val '' B.supp ∪ Subtype.val '' B'.supp : Set W) := by
        rw [hW_eq]; trivial
      rcases hsW with (hsc | ⟨⟨s', _⟩, hsB, hs_eq⟩) | ⟨⟨s', _⟩, hsB', hs_eq⟩
      · exact absurd (Set.mem_singleton_iff.mp hsc) hs.ne.symm
      · have hs_in : (⟨s, hs.ne.symm⟩ : ({c}ᶜ : Set W)) ∈ B.supp := by subst hs_eq; exact hsB
        have hsr : r = s := (eq_of_adj_same_comp_compl hT hs hr hs_in).symm
        subst hsr; exact hB_cher hw₁ hw₂ hw₁₂
      · have hs_in : (⟨s, hs.ne.symm⟩ : ({c}ᶜ : Set W)) ∈ B'.supp := by subst hs_eq; exact hsB'
        have hsr' : r' = s := (eq_of_adj_same_comp_compl hT hs hadj' (hB'_eq ▸ hs_in)).symm
        subst hsr'; subst B'
        exact exists_rooted_copy_cherry hx'r' hy'r' hx'y' hallB' hnx'y' hw₁ hw₂ hw₁₂
    · push Not at hdeg2
      have hhex : ∃ u u₁ u₂ : W, T.Adj w u ∧ T.Adj u u₁ ∧ T.Adj u u₂ ∧
          u₁ ≠ w ∧ u₂ ≠ w ∧ u₁ ≠ u₂ := by
        have hw_mem : w ∈ ({c} ∪ Subtype.val '' B.supp ∪ Subtype.val '' B'.supp : Set W) := by
          rw [hW_eq]; trivial
        rw [hB_img, branchComp_image_eq_triple hallB'] at hw_mem
        rcases hw_mem with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
        · exact absurd (hdeg2 r r' hr hadj') hrr'
        · exact absurd (hdeg2 x y hrx hry) hxy
        · exact ⟨r, c, y, hrx.symm, hr.symm, hry, hxc.symm, hxy.symm, hyc.symm⟩
        · exact ⟨r, c, x, hry.symm, hr.symm, hrx, hyc.symm, hxy, hxc.symm⟩
        · exact absurd (hdeg2 x' y' hr'x' hr'y') hx'y'_W
        · exact ⟨r', c, y', hr'x'.symm, hadj'.symm, hr'y', hx'c.symm, hx'y'_W.symm, hy'c.symm⟩
        · exact ⟨r', c, x', hr'y'.symm, hadj'.symm, hr'x', hy'c.symm, hx'y'_W, hx'c.symm⟩
      obtain ⟨u, u₁, u₂, hwu, hu₁, hu₂, hu₁w, hu₂w, hu₁₂⟩ := hhex
      refine exists_copy_attachCopies_singleton_of_branches hT c r w fun s hs ↦ ?_
      rcases hr_adj s hs with _ | rfl | rfl
      · subst s; exact exists_copy_of_four_verts (fun z ↦ z.1.1)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun {_ _} h ↦ h)
          ⟨⟨c, hs.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ c r' x' y' rfl
          (hBc_sub xB' yB' hallB')
          (by simp [hr'c'.symm, hx'c.symm, hy'c.symm, hx'r'_W.symm, hy'r'_W.symm, hx'y'_W])
          hncx' hncy' w u u₁ u₂ (by simp [hwu.ne, hu₁w.symm, hu₂w.symm, hu₁.ne, hu₂.ne, hu₁₂])
          hwu hu₁ (Or.inl ⟨hnx'y', hu₂⟩)
      · exact hleaf_br s hs w hx_adj
      · exact hleaf_br s hs w hy_adj
  · let a := xB'.1.1; let b := yB'.1.1
    have hac : a ≠ c := xB'.1.2; have hbc : b ≠ c := yB'.1.2
    have har' : a ≠ r' := fun h ↦ hx'r' (Subtype.ext (Subtype.ext h))
    have hbr' : b ≠ r' := fun h ↦ hy'r' (Subtype.ext (Subtype.ext h))
    have hab_ne : a ≠ b := fun h ↦ hx'y' (Subtype.ext (Subtype.ext h))
    have hnca : ¬T.Adj c a := fun h ↦ har'
      (eq_of_adj_same_comp_compl hT h hadj' (by rw [← hB'_eq]; exact xB'.2))
    have hncb : ¬T.Adj c b := fun h ↦ hbr'
      (eq_of_adj_same_comp_compl hT h hadj' (by rw [← hB'_eq]; exact yB'.2))
    have hdisj_B : ∀ z ∈ ({r', a, b} : Set W), z ∉ ({r, x, y} : Set W) := fun z hz ↦ by
      rw [← hB_img]; exact Set.disjoint_right.mp hBB'_disj
        (by rw [branchComp_image_eq_triple hallB']; exact hz)
    let p : T.Walk x b := Walk.cons hrx.symm (Walk.cons hr.symm (Walk.cons (show T.Adj c r' from
      hadj') (Walk.cons (show T.Adj r' a from hr'x')
        (Walk.cons (show T.Adj a b from hx'y'_adj) .nil))))
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      have hxr' : x ≠ r' := fun h ↦ hdisj_B r' (by simp) (by simp [h])
      have hxa : x ≠ a := fun h ↦ hdisj_B a (by simp) (by simp [h])
      have hxb : x ≠ b := fun h ↦ hdisj_B b (by simp) (by simp [h])
      have hrr' : r ≠ r' := fun h ↦ hdisj_B r' (by simp) (by simp [h])
      have hra' : r ≠ a := fun h ↦ hdisj_B a (by simp) (by simp [h])
      have hrb' : r ≠ b := fun h ↦ hdisj_B b (by simp) (by simp [h])
      simp [p, hxr, hxc, hxr', hxa, hxb, hrc, hrr', hra', hrb',
        hr'c'.symm, hac.symm, hbc.symm, har'.symm, hbr'.symm, hab_ne]
    refine ⟨{r}, .of_subsingleton, by rw [Nat.card_unique]; exact Nat.coprime_one_left _, ?_⟩
    intro ⟨v, hv⟩ w
    rw [show (⟨v, hv⟩ : ({r} : Set W)) = ⟨r, Set.mem_singleton r⟩ from Subtype.ext hv]
    refine exists_copy_attachCopies_singleton_of_branches hT r r w fun s hs ↦ ?_
    rcases hr_adj s hs with _ | rfl | rfl
    · obtain ⟨z, q, hq_path, hq_len⟩ :=
        exists_walk_isPath_length_three_of_length_five hT.connected hp rfl w
      cases q with | nil => simp at hq_len | @cons _ w₁ _ h01 q₁ => cases q₁ with
        | nil => simp at hq_len | @cons _ w₂ _ h12 q₂ => cases q₂ with
          | nil => simp at hq_len | @cons _ _ _ h23 q₃ => cases q₃ with
            | cons _ _ => simp at hq_len | nil =>
              subst s
              exact exists_copy_of_four_verts (fun z ↦ z.1.1)
                (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun {_ _} h ↦ h)
                ⟨⟨c, hs.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ c r' a b rfl
                (hBc_sub xB' yB' hallB')
                (by have h := hp.support_nodup.sublist (List.drop_sublist 2 p.support);
                    simpa [p] using h)
                hnca hncb w w₁ w₂ z (by simpa using hq_path.support_nodup) h01 h12
                (Or.inr ⟨hnr'y', h23⟩)
    · exact hleaf_br s hs w hx_adj
    · exact hleaf_br s hs w hy_adj

/-- Case 2b of the 7-vertex tree lemma: `T - c` has a cherry branch `B` of size `3` and every
other branch of `T - c` has size `≤ 2` (`T_{7,10}` or `T_{7,11}`). -/
private lemma exists_coprime_subtree_of_card_seven_small_rest {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hcard : Fintype.card W = 7) {c r x y : W}
    (hr : T.Adj c r) (hxc : x ≠ c) (hyc : y ≠ c) (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
    (hrx : T.Adj r x) (hry : T.Adj r y) (hnxy : ¬T.Adj x y) (hncx : ¬T.Adj c x) (hncy : ¬T.Adj c y)
    (hB_img : Subtype.val '' (branchComp T c hr.ne.symm).supp = {r, x, y})
    (hx_adj : ∀ z : W, T.Adj x z → z = r) (hy_adj : ∀ z : W, T.Adj y z → z = r)
    (hr_adj : ∀ z : W, T.Adj r z → z = c ∨ z = x ∨ z = y)
    (hsmall : ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent,
      C ≠ branchComp T c hr.ne.symm → C.supp.ncard ≤ 2) :
    ∃ (S : Set W), (T.induce S).IsTree ∧ Nat.Coprime (Nat.card S) (Fintype.card W) ∧
      ∀ (v : S) (w : W), ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v w k),
        Sum.inl v ∈ Set.range f := by
  classical
  let B := branchComp T c hr.ne.symm; let Rset : Set W := ({c} ∪ Subtype.val '' B.supp)ᶜ
  have hrc : r ≠ c := hr.ne.symm
  have hcB : c ∉ Subtype.val '' B.supp := by rintro ⟨u, _, huc⟩; exact u.2 huc
  have hR_card : Rset.ncard = 3 := by
    have h4 : ({c} ∪ Subtype.val '' B.supp : Set W).ncard = 4 := by
      rw [Set.singleton_union, Set.ncard_insert_of_notMem hcB, hB_img,
        Set.ncard_insert_of_notMem (by simp [hxr.symm, hyr.symm]), Set.ncard_pair hxy]
    rw [Set.ncard_compl, h4, Nat.card_eq_fintype_card, hcard]
  have hnotB : ∀ {u : W} (huc : u ≠ c), u ∈ Rset → branchComp T c huc ≠ B := fun {u} huc huR h ↦
    huR (Or.inr ⟨⟨u, huc⟩, by rw [← h]; exact ConnectedComponent.connectedComponentMk_mem, rfl⟩)
  have hsubR : ∀ {D : (T.induce ({c}ᶜ : Set W)).ConnectedComponent},
      D ≠ B → Subtype.val '' D.supp ⊆ Rset := fun {D} hDB v ⟨⟨_, hvc⟩, hvD, hv_eq⟩ hv_or ↦ by
    subst hv_eq; exact hv_or.elim (fun h ↦ hvc h) fun ⟨⟨_, _⟩, hvB, heq⟩ ↦
      hDB (hvD.symm.trans (by subst heq; exact hvB))
  have hex_z : ∃ z ∈ Rset, T.degree z = 1 ∧ ∀ u ∈ Rset \ {z}, T.Adj c u := by
    by_cases h2 : ∃ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent, C ≠ B ∧ C.supp.ncard = 2
    · obtain ⟨C, hCB, hC2⟩ := h2
      obtain ⟨⟨r₂, hr₂c⟩, hr₂C, hadj₂⟩ := exists_adj_in_comp_compl hT c C
      obtain ⟨a, b, hab, hCab⟩ := Set.ncard_eq_two.mp hC2
      obtain ⟨⟨z, hzc⟩, hzC, hzr₂', hC_pair⟩ : ∃ z' : ({c}ᶜ : Set W),
          z' ∈ C.supp ∧ z' ≠ ⟨r₂, hr₂c⟩ ∧ C.supp = {⟨r₂, hr₂c⟩, z'} := by
        rcases (show (⟨r₂, hr₂c⟩ : ({c}ᶜ : Set W)) ∈ ({a, b} : Set _) from hCab ▸ hr₂C) with h | h
        · exact ⟨b, by rw [hCab]; simp, fun h' ↦ hab (h.symm.trans h'.symm), by rw [hCab, h]⟩
        · exact ⟨a, by rw [hCab]; simp, fun h' ↦ hab (h'.trans h), by rw [hCab, h, Set.pair_comm]⟩
      have hzr₂ : z ≠ r₂ := fun h ↦ hzr₂' (Subtype.ext h)
      have hadj_r₂z : T.Adj r₂ z := by
        have hC_tree := (hT.isAcyclic.induce _).isTree_connectedComponent C
        obtain ⟨p, _⟩ := hC_tree.connected.exists_isPath ⟨⟨r₂, hr₂c⟩, hr₂C⟩ ⟨⟨z, hzc⟩, hzC⟩
        have hnil : ¬p.Nil := Walk.not_nil_of_ne (fun h ↦ hzr₂ (congrArg (fun t ↦ t.1.1) h).symm)
        have hp_adj : T.Adj r₂ p.snd.1.1 := p.adj_snd hnil
        have hp_mem : p.snd.1 ∈ C.supp := p.snd.2; rw [hC_pair] at hp_mem
        rcases hp_mem with h | h
        · exact absurd (Subtype.ext h : p.snd = ⟨⟨r₂, hr₂c⟩, hr₂C⟩) (p.adj_snd hnil).ne.symm
        · have hz_eq : p.snd.1.1 = z := congrArg Subtype.val h; exact hz_eq ▸ hp_adj
      have hdeg_z : T.degree z = 1 := by
        rw [degree_eq_one_iff_existsUnique_adj]; refine ⟨r₂, hadj_r₂z.symm, fun u hzu ↦ ?_⟩
        by_cases huc : u = c
        · subst huc
          exact absurd (eq_of_adj_same_comp_compl hT hzu.symm hadj₂ (hzC.trans hr₂C.symm)) hzr₂
        · have huC : (⟨u, huc⟩ : ({c}ᶜ : Set W)) ∈ C.supp := C.mem_supp_of_adj_mem_supp hzC hzu
          rw [hC_pair] at huC; rcases huC with h | h <;>
            [exact congrArg Subtype.val h; exact absurd (congrArg Subtype.val h) hzu.ne.symm]
      refine ⟨z, hsubR hCB ⟨⟨z, hzc⟩, hzC, rfl⟩, hdeg_z, fun u ⟨huR, huz⟩ ↦ ?_⟩
      have huc : u ≠ c := fun h ↦ huR (Or.inl h)
      by_cases hur₂ : u = r₂
      · exact hur₂ ▸ hadj₂
      · have hCuC : branchComp T c huc ≠ C := fun h ↦ by
          have huC : (⟨u, huc⟩ : ({c}ᶜ : Set W)) ∈ C.supp :=
            h ▸ ConnectedComponent.connectedComponentMk_mem
          rw [hC_pair] at huC; rcases huC with h' | h' <;>
            [exact hur₂ (congrArg Subtype.val h'); exact huz (congrArg Subtype.val h')]
        have hCu_sub : Subtype.val '' (branchComp T c huc).supp ⊆ Rset \ Subtype.val '' C.supp :=
          fun v hv ↦ ⟨hsubR (hnotB huc huR) hv, fun hvC ↦ hCuC (by
            rcases hv with ⟨⟨_, _⟩, hv1, rfl⟩; rcases hvC with ⟨⟨_, _⟩, hv2, heq⟩
            subst heq; exact hv1.symm.trans hv2)⟩
        have hle : (branchComp T c huc).supp.ncard ≤ 1 := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          refine (Set.ncard_le_ncard hCu_sub (Set.toFinite _)).trans_eq ?_
          rw [Set.ncard_sdiff (hsubR hCB) (Set.toFinite _), hR_card,
            Set.ncard_image_of_injective _ Subtype.val_injective, hC2]
        have := (Set.ncard_pos (Set.toFinite _)).mpr (branchComp T c huc).nonempty_supp
        exact adj_of_branchComp_ncard_eq_one hT huc (by omega)
    · push Not at h2
      have h1 : ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent, C ≠ B → C.supp.ncard = 1 := by
        intro C hCB; have := hsmall C hCB; have := h2 C hCB
        have := (Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp; omega
      obtain ⟨z, hzR⟩ := (Set.ncard_pos (Set.toFinite Rset)).mp (by omega : 0 < Rset.ncard)
      have hzc : z ≠ c := fun h ↦ hzR (Or.inl h)
      have hCz1 : (branchComp T c hzc).supp.ncard = 1 := h1 _ (hnotB hzc hzR)
      have hcz : T.Adj c z := adj_of_branchComp_ncard_eq_one hT hzc hCz1
      have hCz_sing : {⟨z, hzc⟩} = (branchComp T c hzc).supp := Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr ConnectedComponent.connectedComponentMk_mem)
        (by rw [hCz1, Set.ncard_singleton])
      have hdeg_z : T.degree z = 1 := by
        rw [degree_eq_one_iff_existsUnique_adj]; refine ⟨c, hcz.symm, fun u hzu ↦ ?_⟩
        by_contra huc
        have huCz : (⟨u, huc⟩ : ({c}ᶜ : Set W)) ∈ (branchComp T c hzc).supp :=
          (branchComp T c hzc).mem_supp_of_adj_mem_supp
            ConnectedComponent.connectedComponentMk_mem hzu
        rw [← hCz_sing, Set.mem_singleton_iff] at huCz
        exact hzu.ne (congrArg Subtype.val huCz).symm
      exact ⟨z, hzR, hdeg_z, fun u ⟨huR, _⟩ ↦
        adj_of_branchComp_ncard_eq_one hT (fun h ↦ huR (Or.inl h)) (h1 _ (hnotB _ huR))⟩
  obtain ⟨z, hzR, hdeg_z, hz_adj⟩ := hex_z
  obtain ⟨p, q, hpq, hR_pair⟩ := Set.ncard_eq_two.mp
    (by rw [Set.ncard_sdiff_singleton_of_mem hzR, hR_card] : (Rset \ {z}).ncard = 2)
  have hp_mem : p ∈ Rset \ {z} := by rw [hR_pair]; simp
  have hq_mem : q ∈ Rset \ {z} := by rw [hR_pair]; simp
  have hcp : T.Adj c p := hz_adj p hp_mem; have hcq : T.Adj c q := hz_adj q hq_mem
  let S : Set W := {z}ᶜ
  have hS_card : Nat.card S = 6 := by
    rw [Nat.card_coe_set_eq S, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_eq_fintype_card, hcard]
  refine ⟨S, ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_z, hT.isAcyclic.induce S⟩,
    by rw [hS_card, hcard]; decide, ?_⟩
  have hzc : z ≠ c := fun h ↦ hzR (Or.inl h)
  have hzB : z ∉ ({r, x, y} : Set W) := fun hm ↦ hzR (Or.inr (by rw [hB_img]; exact hm))
  have hcS : c ∈ S := hzc.symm; have hrS : r ∈ S := fun h ↦ hzB (Or.inl h.symm)
  have hxS : x ∈ S := fun h ↦ hzB (Or.inr (Or.inl h.symm))
  have hyS : y ∈ S := fun h ↦ hzB (Or.inr (Or.inr h.symm))
  have hpS : p ∈ S := hp_mem.2; have hqS : q ∈ S := hq_mem.2
  have hpr : p ≠ r := fun h ↦ hp_mem.1 (Or.inr (by rw [hB_img]; simp [h]))
  have hqr : q ≠ r := fun h ↦ hq_mem.1 (Or.inr (by rw [hB_img]; simp [h]))
  let S_src : Set W := {c, r, x, y}
  intro v w
  have hstep : ∀ {v₀ : S} {u u₁ u₂ : W}, u ∈ S → u₁ ∈ S → u₂ ∈ S →
      T.Adj v₀.1 u → T.Adj u u₁ → T.Adj u u₂ → u₁ ≠ v₀.1 → u₂ ≠ v₀.1 → u₁ ≠ u₂ →
      ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v₀ w k), Sum.inl v₀ ∈ Set.range f := by
    intro v₀ u u₁ u₂ huS hu₁S hu₂S hvu hu₁ hu₂ hu₁v hu₂v hu₁₂
    obtain ⟨g, hg⟩ := exists_copy_of_four_verts (B := T.induce S_src) Subtype.val
      Subtype.val_injective (fun {_ _} h ↦ h) ⟨c, by simp [S_src]⟩ c r x y rfl
      (fun ⟨a, ha⟩ ↦ ha) (by simp [hrc.symm, hxc.symm, hyc.symm, hxr.symm, hyr.symm, hxy])
      hncx hncy v₀ ⟨u, huS⟩ ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩
      (by simp [Subtype.ext_iff, hvu.ne, hu₁v.symm, hu₂v.symm, hu₁.ne, hu₂.ne, hu₁₂])
      hvu hu₁ (Or.inl ⟨hnxy, show (T.induce S).Adj ⟨u, huS⟩ ⟨u₂, hu₂S⟩ from hu₂⟩)
    refine exists_copy_attachCopies_of_subtree_cut hT v₀ c (by simp [S_src]) w g.toEmbedding hg
      (fun {a b} hadj ↦ g.toHom.map_rel hadj) ?_ ?_
    · intro a b ha hb hab; by_contra hac
      rcases ha with rfl | rfl | rfl | rfl
      · exact hac rfl
      · rcases hr_adj b hab with rfl | rfl | rfl <;> exact hb (by simp [S_src])
      · exact hb (by rw [hx_adj b hab]; simp [S_src])
      · exact hb (by rw [hy_adj b hab]; simp [S_src])
    · intro s hs hs_not
      refine exists_rooted_copy_of_card_le_two hT ?_
        (by rw [Nat.card_eq_fintype_card, hcard]; omega) _ w
      rw [← ConnectedComponent.ncard_supp]
      refine hsmall (branchComp T c hs.ne.symm) fun heq ↦ hs_not ?_
      have hs_mem : s ∈ Subtype.val '' B.supp := ⟨⟨s, hs.ne.symm⟩, heq, rfl⟩
      rw [hB_img] at hs_mem; rcases hs_mem with rfl | rfl | rfl <;> simp [S_src]
  have hv_cases : v.1 = c ∨ v.1 = r ∨ v.1 = x ∨ v.1 = y ∨ v.1 = p ∨ v.1 = q := by
    by_cases hvc : v.1 = c
    · exact Or.inl hvc
    · by_cases hvB : v.1 ∈ Subtype.val '' B.supp
      · rw [hB_img] at hvB
        rcases (by simpa using hvB : v.1 = r ∨ v.1 = x ∨ v.1 = y) with h | h | h <;> simp [h]
      · have hvR : v.1 ∈ Rset \ {z} := ⟨fun h_or ↦ h_or.elim hvc hvB, v.2⟩
        rw [hR_pair] at hvR
        rcases (by simpa using hvR : v.1 = p ∨ v.1 = q) with h | h <;> simp [h]
  rcases v with ⟨v₁, hvS⟩; dsimp only at hv_cases
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hstep hrS hxS hyS hr hrx hry hxc hyc hxy
  · exact hstep hcS hpS hqS hr.symm hcp hcq hpr hqr hpq
  · exact hstep hrS hcS hyS hrx.symm hr.symm hry hxc.symm hxy.symm hyc.symm
  · exact hstep hrS hcS hxS hry.symm hr.symm hrx hyc.symm hxy hxc.symm
  · exact hstep hcS hrS hqS hcp.symm hr hcq hpr.symm hpq.symm hqr.symm
  · exact hstep hcS hrS hpS hcq.symm hr hcp hqr.symm hpq hpr.symm

/-- Every finite tree on `7` vertices satisfies the coprime-subtree attachment property. -/
private lemma exists_coprime_subtree_of_card_seven {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hcard : Fintype.card W = 7) :
    ∃ (S : Set W), (T.induce S).IsTree ∧ Nat.Coprime (Nat.card S) (Fintype.card W) ∧
      ∀ (v : S) (w : W), ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v w k),
        Sum.inl v ∈ Set.range f := by
  obtain ⟨c, hc⟩ := exists_centroid_of_isTree hT
  have hc3 : ∀ C : (T.induce ({c}ᶜ : Set W)).ConnectedComponent, C.supp.ncard ≤ 3 := fun C ↦ by
    have := hc C; omega
  by_cases hcherry : ∃ (r : W) (hr : T.Adj c r),
      (branchComp T c hr.ne.symm).supp.ncard = 3 ∧
      ∃ x y : branchComp T c hr.ne.symm,
        x ≠ ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ ∧
        y ≠ ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ ∧ x ≠ y ∧
        (∀ u : branchComp T c hr.ne.symm,
          u = ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ ∨ u = x ∨ u = y) ∧
        (branchComp T c hr.ne.symm).toSimpleGraph.Adj
          ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ x ∧
        (branchComp T c hr.ne.symm).toSimpleGraph.Adj
          ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ y ∧
        ¬(branchComp T c hr.ne.symm).toSimpleGraph.Adj x y
  · obtain ⟨r, hr, _, xB, yB, hxBr, hyBr, hxyB, hallB, hrxB, hryB, hnxyB⟩ := hcherry
    let B := branchComp T c hr.ne.symm; let x := xB.1.1; let y := yB.1.1
    have hxr : x ≠ r := fun h ↦ hxBr (Subtype.ext (Subtype.ext h))
    have hyr : y ≠ r := fun h ↦ hyBr (Subtype.ext (Subtype.ext h))
    have hxy : x ≠ y := fun h ↦ hxyB (Subtype.ext (Subtype.ext h))
    have hB_img : Subtype.val '' B.supp = {r, x, y} := branchComp_image_eq_triple hallB
    have hB_img_yx : Subtype.val '' B.supp = {r, y, x} := by rw [hB_img, Set.pair_comm x y]
    have hx_adj : ∀ z : W, T.Adj x z → z = r :=
      branch_leaf_adj_eq hT hr hxr (by rw [hB_img]; simp) hB_img.subset hnxyB
    have hy_adj : ∀ z : W, T.Adj y z → z = r :=
      branch_leaf_adj_eq hT hr hyr (by rw [hB_img]; simp) hB_img_yx.subset (fun h ↦ hnxyB h.symm)
    have hr_adj : ∀ z : W, T.Adj r z → z = c ∨ z = x ∨ z = y := fun z hrz ↦ by
      by_cases hzc : z = c
      · exact Or.inl hzc
      · have hz_mem : z ∈ Subtype.val '' B.supp := ⟨⟨z, hzc⟩,
          B.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem hrz, rfl⟩
        rw [hB_img] at hz_mem; rcases hz_mem with rfl | rfl | rfl <;>
          first | exact absurd hrz (T.loopless.irrefl _) | simp
    by_cases hother : ∃ B' : (T.induce ({c}ᶜ : Set W)).ConnectedComponent,
        B' ≠ B ∧ B'.supp.ncard = 3
    · obtain ⟨B', hB'B, hB'3⟩ := hother
      exact exists_coprime_subtree_of_card_seven_two_branches hT hcard hr xB.1.2 yB.1.2
        hxr hyr hxy hrxB hryB hB_img hx_adj hy_adj hr_adj
        (fun hw₁ hw₂ hw₁₂ ↦ exists_rooted_copy_cherry hxBr hyBr hxyB hallB hnxyB hw₁ hw₂ hw₁₂)
        hB'B hB'3
    · push Not at hother
      have hncx : ¬T.Adj c x := fun h ↦ hxr (eq_of_adj_same_comp_compl hT h hr xB.2)
      have hncy : ¬T.Adj c y := fun h ↦ hyr (eq_of_adj_same_comp_compl hT h hr yB.2)
      refine exists_coprime_subtree_of_card_seven_small_rest hT hcard hr xB.1.2 yB.1.2
        hxr hyr hxy hrxB hryB hnxyB hncx hncy hB_img hx_adj hy_adj hr_adj fun C hCB ↦ ?_
      have := hc3 C; have := hother C hCB; omega
  · push Not at hcherry
    refine ⟨{c}, .of_subsingleton, by rw [Nat.card_unique]; exact Nat.coprime_one_left _, ?_⟩
    intro ⟨v, hv⟩ w
    rw [show (⟨v, hv⟩ : ({c} : Set W)) = ⟨c, Set.mem_singleton c⟩ from Subtype.ext hv]
    refine exists_copy_attachCopies_singleton_of_branches hT c c w fun r hr ↦ ?_
    by_cases hle2 : (branchComp T c hr.ne.symm).supp.ncard ≤ 2
    · exact exists_rooted_copy_of_card_le_two hT
        (by rw [← ConnectedComponent.ncard_supp]; exact hle2)
        (by rw [Nat.card_eq_fintype_card, hcard]; omega) _ w
    · have hB3 : (branchComp T c hr.ne.symm).supp.ncard = 3 := by
        have := hc3 (branchComp T c hr.ne.symm); omega
      rcases eq_cherry_or_path3_of_isTree_card_three
          ((hT.isAcyclic.induce _).isTree_connectedComponent (branchComp T c hr.ne.symm))
          (by rw [← ConnectedComponent.ncard_supp, hB3])
          ⟨⟨r, hr.ne.symm⟩, ConnectedComponent.connectedComponentMk_mem⟩ with hch | hp3
      · obtain ⟨x, y, hxr, hyr, hxy, hall, hrx, hry, hnxy⟩ := hch
        exact absurd (hcherry r hr hB3 x y hxr hyr hxy hall hrx hry) hnxy
      · obtain ⟨x, y, hxr, hyr, hxy, hall, _, hxy_adj, hnry⟩ := hp3
        have hex : ∃ u u' : W, T.Adj u u' ∧ u ≠ w ∧ u' ≠ w := by
          by_cases hwc : w = c
          · subst hwc; exact ⟨x.1.1, y.1.1, hxy_adj, x.1.2, y.1.2⟩
          · by_contra! hstar
            have hall_adj : ∀ z : W, z ≠ w → T.Adj w z := fun z hzw ↦ by
              obtain ⟨p, _⟩ := hT.connected.exists_isPath z w
              exact (hstar z p.snd (p.adj_snd (Walk.not_nil_of_ne hzw)) hzw ▸
                p.adj_snd (Walk.not_nil_of_ne hzw)).symm
            have huniv : (branchComp T c hwc).supp = Set.univ := Set.eq_univ_of_forall fun u ↦ by
              by_cases huw : u.1 = w
              · exact congrArg (T.induce ({c}ᶜ : Set W)).connectedComponentMk (Subtype.ext huw)
              · exact (ConnectedComponent.connectedComponentMk_eq_of_adj
                  (show (T.induce ({c}ᶜ : Set W)).Adj ⟨w, hwc⟩ u from hall_adj u.1 huw)).symm
            have hcard6 : (branchComp T c hwc).supp.ncard = 6 := by
              rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq ({c}ᶜ : Set W), Set.ncard_compl,
                Set.ncard_singleton, Nat.card_eq_fintype_card, hcard]
            have := hc3 (branchComp T c hwc); omega
        obtain ⟨u, u', huu', huw, hu'w⟩ := hex
        obtain ⟨w₁, w₂, hw₁, hw₂, hw₂_ne⟩ :=
          exists_path2_from_of_edge_disjoint hT.connected huu' w huw hu'w
        exact exists_rooted_copy_path3 hxr hyr hxy hall hnry hw₁ hw₂ hw₂_ne

/-- For every finite tree `T` on `W` with `|W| ∈ {1, 2, 3, 4, 5, 7}`, there exists a subtree
`T.induce S` whose order `Nat.card S` is coprime to `Fintype.card W` such that for every
`v : S` and `w : W`, the graph `attachCopies (T.induce S) T v w k` contains a copy of `T` whose
range contains `Sum.inl v` for some `k : ℕ`. -/
theorem exists_coprime_subtree_attachCopies {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree)
    (hcard : Fintype.card W ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ)) :
    ∃ (S : Set W), (T.induce S).IsTree ∧
      Nat.Coprime (Nat.card S) (Fintype.card W) ∧
      ∀ (v : S) (w : W), ∃ k : ℕ, ∃ f : T.Copy (attachCopies (T.induce S) T v w k),
        Sum.inl v ∈ Set.range f := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
  rcases hcard with h | h | h | h | h | h
  · exact exists_coprime_subtree_of_card_le_five hT (by omega)
  · exact exists_coprime_subtree_of_card_le_five hT (by omega)
  · exact exists_coprime_subtree_of_card_le_five hT (by omega)
  · exact exists_coprime_subtree_of_card_le_five hT (by omega)
  · exact exists_coprime_subtree_of_card_le_five hT (by omega)
  · exact exists_coprime_subtree_of_card_seven hT h

end SevenVertexTrees

end Papers.arxiv_2401_10847
