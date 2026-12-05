module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2401_07266.Templates

/-!
# Forbidden Forests, Second Neighborhoods, and Local Neighborhood Edge Bounds

First part of Section 3 (`\label{Section SPEX ALPHA SPEX}`, lines 595–621) of Byrne, Desai, and
Tait, *A general theorem in spectral extremal graph theory* (`arXiv:2401.07266`, `main2.tex`):

1. **Second-neighborhood finset and walk-degree identity**: `secondNeighborFinset` (`N₂(v)`),
   its identification with the metric distance-`2` sphere `{w | G.dist v w = 2}`, and the exact
   neighborhood degree-sum identity `∑_{u ~ v} d(u) = d(v) + 2 e(N₁(v)) + e(N₁(v), N₂(v))`.
2. **Lemma 3.1 (`\label{Forbidden forest}`, lines 599–611)**: for any finite bipartite graph `F`
   and vertex `v₀` such that `F - v₀` is a forest (`IsAcyclic`), there exists `c > 0` such that any
   partition `U₁ ⊔ U₂ = V(G)` satisfying `2 e(U₁) + e(U₁, U₂) > 3 c |U₁| + c |U₂|` admits an
   embedding of `F - v₀` into `G` mapping `N_F(v₀)` into `U₁`.
3. **Equation (1) (`\label{upper bound on edges in N_1, <N_1, N_2>}`, lines 613–620)**: uniform
   local neighborhood edge bound `2 e(N₁(v)) + e(N₁(v), N₂(v)) ≤ 2 c d(v) + c (n - 1) ≤ 3 c n` for
   `ℱ`-free graphs whenever either `ℱ` contains a bipartite graph `F` with `F - v₀` acyclic or
   `ex(n, ℱ) = O(n)`.

## Main declarations

- `Papers.«arxiv-2401.07266».secondNeighborFinset`,
  `Papers.«arxiv-2401.07266».mem_secondNeighborFinset_iff_dist_eq_two`,
  `Papers.«arxiv-2401.07266».sum_degree_neighborFinset_eq`
- `Papers.«arxiv-2401.07266».exists_copy_induce_compl_of_bipartite_isAcyclic` (Lemma 3.1)
- `Papers.«arxiv-2401.07266».exists_local_edge_bound_of_alpha_hyp` (Equation (1))

## Source correspondence

Corresponds to `main2.tex`, Section 3 (`\label{Section SPEX ALPHA
SPEX}`), lines 595–621: `\label{Forbidden forest}` and
`\label{upper bound on edges in N_1, <N_1, N_2>}`.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

/-! ### 1. Second-Neighborhood Finset and Walk-Degree Identity -/

/-- The second neighborhood `N₂(v)` of `v` in a finite simple graph `G`: vertices distinct from `v`
and non-adjacent to `v` that share a common neighbor with `v`. -/
def secondNeighborFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).biUnion (fun u ↦ G.neighborFinset u) \ insert v (G.neighborFinset v)

theorem secondNeighborFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    secondNeighborFinset G v = (G.neighborFinset v).biUnion (fun u ↦ G.neighborFinset u) \
      insert v (G.neighborFinset v) := by rfl

@[simp] theorem mem_secondNeighborFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ secondNeighborFinset G v ↔ w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w := by
  simp only [secondNeighborFinset_def, mem_sdiff, mem_biUnion, SimpleGraph.mem_neighborFinset,
    mem_insert, not_or]; tauto

/-- `secondNeighborFinset G v` coincides with the metric sphere `{w : V | G.dist v w = 2}`. -/
theorem mem_secondNeighborFinset_iff_dist_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ secondNeighborFinset G v ↔ G.dist v w = 2 := by
  rw [mem_secondNeighborFinset_iff]
  refine ⟨fun ⟨hne, hnadj, u, hvu, huw⟩ ↦ ?_, fun hd ↦ ?_⟩
  · let p : G.Walk v w := .cons hvu (.cons huw .nil)
    have hle : G.dist v w ≤ 2 := G.dist_le p
    have hgt : 1 < G.dist v w := p.reachable.one_lt_dist_of_ne_of_not_adj hne.symm hnadj
    omega
  · have hne : w ≠ v := fun h ↦ by subst h; simp at hd
    have hnadj : ¬ G.Adj v w := fun h ↦ by rw [G.dist_eq_one_iff_adj.mpr h] at hd; omega
    obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (by omega : G.dist v w ≠ 0)
    rw [hd] at hp
    match p with | .cons hvu (.cons huw .nil) => exact ⟨hne, hnadj, _, hvu, huw⟩

private lemma card_interedges_self_eq_two_mul {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) [Fintype (G.induce (U : Set V)).edgeSet] :
    (G.interedges U U).card = 2 * (G.induce (U : Set V)).edgeFinset.card := by
  classical
  have hsum : (G.interedges U U).card = ∑ u ∈ U, (U.filter fun w ↦ G.Adj u w).card := by
    rw [interedges_def, card_filter, sum_product]
    exact sum_congr rfl fun u _ ↦ (card_filter _ U).symm
  have hsum_ind : ∑ u : (U : Set V), (G.induce (U : Set V)).degree u =
      ∑ u ∈ U.attach, (U.filter fun w ↦ G.Adj u.1 w).card := by
    have huniv : (Finset.univ : Finset (U : Set V)) = U.attach := by ext ⟨x, _⟩; simp
    change ∑ u ∈ (Finset.univ : Finset (U : Set V)), (G.induce (U : Set V)).degree u = _
    rw [huniv]; refine sum_congr rfl fun u _ ↦ ?_
    let emb : {x : V // x ∈ (U : Set V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← card_neighborFinset_eq_degree, ← card_map emb]; congr 1; ext w
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_map, Subtype.exists, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hxU, hadj, hEq⟩ ↦ hEq ▸ ⟨hxU, hadj⟩, fun ⟨hwU, hadj⟩ ↦ ⟨w, hwU, hadj, rfl⟩⟩
  rw [hsum, ← sum_attach (s := U) (f := fun u ↦ (U.filter fun w ↦ G.Adj u w).card), ← hsum_ind]
  convert (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges

/-- Exact neighborhood degree-sum identity:
`∑ u ∈ N₁(v), d(u) = d(v) + 2 e(N₁(v)) + e(N₁(v), N₂(v))`. -/
theorem sum_degree_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, G.degree u =
      G.degree v + 2 * (G.induce (G.neighborFinset v : Set V)).edgeFinset.card +
        (G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card := by
  set N₁ := G.neighborFinset v; set N₂ := secondNeighborFinset G v
  have hpart : ∀ u ∈ N₁, G.degree u =
      1 + (G.neighborFinset u ∩ N₁).card + (G.neighborFinset u ∩ N₂).card := fun u hu ↦ by
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hdisj12 : Disjoint (G.neighborFinset u ∩ N₁) (G.neighborFinset u ∩ N₂) :=
      disjoint_left.mpr fun w hw1 hw2 ↦ (mem_secondNeighborFinset_iff.mp (mem_inter.mp hw2).2).2.1
        ((SimpleGraph.mem_neighborFinset G v w).mp (mem_inter.mp hw1).2)
    have hv_not : v ∉ (G.neighborFinset u ∩ N₁) ∪ (G.neighborFinset u ∩ N₂) := fun hmem ↦ by
      rcases mem_union.mp hmem with h1 | h2
      · exact G.notMem_neighborFinset_self v (mem_inter.mp h1).2
      · exact (mem_secondNeighborFinset_iff.mp (mem_inter.mp h2).2).1 rfl
    have hunion : G.neighborFinset u =
        insert v ((G.neighborFinset u ∩ N₁) ∪ (G.neighborFinset u ∩ N₂)) := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_union, mem_inter]
      refine ⟨fun huw ↦ ?_, ?_⟩
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · by_cases hvw : w ∈ N₁
          · exact Or.inr (Or.inl ⟨huw, hvw⟩)
          · have hvw' : ¬ G.Adj v w := fun h ↦ hvw ((SimpleGraph.mem_neighborFinset G v w).mpr h)
            exact Or.inr (Or.inr ⟨huw, mem_secondNeighborFinset_iff.mpr ⟨hwv, hvw', u, hvu, huw⟩⟩)
      · rintro (rfl | ⟨huw, _⟩ | ⟨huw, _⟩) <;> [exact hvu.symm; exact huw; exact huw]
    calc G.degree u = (G.neighborFinset u).card := (G.card_neighborFinset_eq_degree u).symm
      _ = (insert v ((G.neighborFinset u ∩ N₁) ∪ (G.neighborFinset u ∩ N₂))).card :=
          congrArg Finset.card hunion
      _ = 1 + (G.neighborFinset u ∩ N₁).card + (G.neighborFinset u ∩ N₂).card := by
          rw [card_insert_of_notMem hv_not, card_union_of_disjoint hdisj12]; omega
  rw [sum_congr rfl hpart, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    G.card_neighborFinset_eq_degree v, ← card_interedges_self_eq_two_mul G N₁]
  have hinter : ∀ T : Finset V,
      ∑ u ∈ N₁, (G.neighborFinset u ∩ T).card = (G.interedges N₁ T).card := fun T ↦ by
    rw [interedges_def, card_filter, sum_product]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← card_filter]; congr 1; ext w; simp [mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hinter N₁, hinter N₂]

/-! ### 2. Lemma 3.1 (`\label{Forbidden forest}`) -/

private def bipCutGraph {V : Type*} (G : SimpleGraph V) (U₁ U₂ : Finset V) : SimpleGraph V where
  Adj u w := (u ∈ U₁ ∧ w ∈ U₂ ∧ G.Adj u w) ∨ (u ∈ U₂ ∧ w ∈ U₁ ∧ G.Adj u w)
  symm.symm _ _ h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [right; left] <;> exact ⟨h2, h1, h3.symm⟩
  loopless.irrefl v h := by rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> exact G.loopless.irrefl v h3

private lemma bipCutGraph_le {V : Type*} (G : SimpleGraph V) (U₁ U₂ : Finset V) :
    bipCutGraph G U₁ U₂ ≤ G := by rintro u w (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h

private lemma card_interedges_le_card_edgeFinset_bipCutGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) [DecidableRel (bipCutGraph G U₁ U₂).Adj] :
    (G.interedges U₁ U₂).card ≤ (bipCutGraph G U₁ U₂).edgeFinset.card := by
  classical
  let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn f (G.interedges U₁ U₂ : Set (V × V)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [mem_coe, mk_mem_interedges_iff] at h1 h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · rfl
    · dsimp only at ha hb; subst ha hb; exact (Finset.disjoint_left.mp hdisj h1.1 h2.2.1).elim
  calc (G.interedges U₁ U₂).card = ((G.interedges U₁ U₂).image f).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (bipCutGraph G U₁ U₂).edgeFinset.card := card_le_card fun e he ↦ by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
        exact (bipCutGraph G U₁ U₂).mem_edgeFinset.mpr (Or.inl (G.mk_mem_interedges_iff.mp hab))

private def doubledBridgeGraph {α : Type*} (F₀ : SimpleGraph α)
    (pickA : F₀.ConnectedComponent → α) : SimpleGraph (Bool × α) where
  Adj p q := (p.1 = q.1 ∧ F₀.Adj p.2 q.2) ∨
    (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ p.2 = pickA (F₀.connectedComponentMk p.2))
  symm.symm _ _ h := by
    rcases h with ⟨hb, hadj⟩ | ⟨hb, hx, hp⟩
    · exact Or.inl ⟨hb.symm, hadj.symm⟩
    · exact Or.inr ⟨hb.symm, hx.symm, hx ▸ hp⟩
  loopless.irrefl p h := by
    rcases h with ⟨_, hadj⟩ | ⟨hb, _, _⟩ <;> [exact F₀.loopless.irrefl p.2 hadj; exact hb rfl]

private lemma doubledBridgeGraph_comp_eq {α : Type*} {F₀ : SimpleGraph α}
    {pickA : F₀.ConnectedComponent → α} {p q : Bool × α}
    (w : (doubledBridgeGraph F₀ pickA).Walk p q) :
    F₀.connectedComponentMk p.2 = F₀.connectedComponentMk q.2 := by
  induction w with
  | nil => rfl
  | @cons u v z hadj _ ih =>
    refine (?_ : F₀.connectedComponentMk u.2 = F₀.connectedComponentMk v.2).trans ih
    rcases hadj with ⟨_, h⟩ | ⟨_, hx, _⟩
    · exact ConnectedComponent.eq.mpr h.reachable
    · exact congrArg F₀.connectedComponentMk hx

private lemma doubledBridgeGraph_walk_parity {α : Type*} [DecidableEq α] {F₀ : SimpleGraph α}
    {pickA : F₀.ConnectedComponent → α} (K : F₀.ConnectedComponent) :
    let e₀ : Sym2 (Bool × α) := s((false, pickA K), (true, pickA K))
    ∀ {p q : Bool × α} (w : (doubledBridgeGraph F₀ pickA).Walk p q),
      F₀.connectedComponentMk p.2 = K → (Even (w.edges.count e₀) ↔ p.1 = q.1) := by
  intro e₀ p q w hK
  induction w with
  | nil => simp
  | @cons u v q hadj rest ih =>
    have hvK : F₀.connectedComponentMk v.2 = K := by
      rcases hadj with ⟨_, h⟩ | ⟨_, hx, _⟩
      · exact (ConnectedComponent.eq.mpr h.symm.reachable).trans hK
      · exact (congrArg F₀.connectedComponentMk hx.symm).trans hK
    have ih' := ih hvK; rw [Walk.edges_cons]
    rcases hadj with ⟨hb, _⟩ | ⟨hb, hx, hp⟩
    · have hne : s(u, v) ≠ e₀ := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          { have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.fst hv
            dsimp only at h1 h2; rw [h1, h2] at hb; exact absurd hb (by decide) }
      rw [List.count_cons_of_ne hne, hb, ih']
    · have hu2 : u.2 = pickA K := hp.trans (congrArg pickA hK)
      have hv2 : v.2 = pickA K := hx.symm.trans hu2
      rcases u with ⟨b₁, x₁⟩; rcases v with ⟨b₂, x₂⟩
      dsimp only at hb hu2 hv2 ih' ⊢; subst hu2 hv2
      have heq : s((b₁, pickA K), (b₂, pickA K)) = e₀ := by
        cases b₁ <;> cases b₂ <;>
          [exact (hb rfl).elim; rfl; exact Sym2.eq_swap; exact (hb rfl).elim]
      rw [heq, List.count_cons_self, Nat.even_add_one, ih']
      cases b₁ <;> cases b₂ <;> cases q.1 <;> simp at hb ⊢

private lemma isAcyclic_doubledBridgeGraph {α : Type*} {F₀ : SimpleGraph α}
    (hF₀ : F₀.IsAcyclic) (pickA : F₀.ConnectedComponent → α) :
    (doubledBridgeGraph F₀ pickA).IsAcyclic := by
  classical
  intro u c hc
  let K := F₀.connectedComponentMk u.2
  let e₀ : Sym2 (Bool × α) := s((false, pickA K), (true, pickA K))
  have heven : Even (c.edges.count e₀) := (doubledBridgeGraph_walk_parity K c rfl).mpr rfl
  have hno_e₀ : e₀ ∉ c.edges := fun hm ↦ by
    have hc1 := hc.edges_nodup.count (a := e₀)
    split_ifs at hc1; rw [hc1] at heven; exact Nat.not_even_one heven
  have hno_bridge : ∀ {x y : Bool × α}, s(x, y) ∈ c.edges → x.1 = y.1 ∧ F₀.Adj x.2 y.2 := by
    intro x y hmem
    rcases c.adj_of_mem_edges hmem with ⟨hb, hf⟩ | ⟨hb, hx, hp⟩
    · exact ⟨hb, hf⟩
    · obtain ⟨w₁, _, _⟩ :=
        Walk.mem_support_iff_exists_append.mp (Walk.fst_mem_support_of_mem_edges c hmem)
      have hxK : F₀.connectedComponentMk x.2 = K := (doubledBridgeGraph_comp_eq w₁).symm
      have hx2 : x.2 = pickA K := hp.trans (congrArg pickA hxK)
      have hy2 : y.2 = pickA K := hx.symm.trans hx2
      rcases x with ⟨b₁, x₁⟩; rcases y with ⟨b₂, x₂⟩
      dsimp only at hb hx2 hy2; subst hx2 hy2
      have heq : s((b₁, pickA K), (b₂, pickA K)) = e₀ := by
        cases b₁ <;> cases b₂ <;>
          [exact (hb rfl).elim; rfl; exact Sym2.eq_swap; exact (hb rfl).elim]
      exact (hno_e₀ (heq ▸ hmem)).elim
  let H : SimpleGraph (Bool × α) :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ F₀.Adj p.2 q.2
      symm.symm := fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
      loopless.irrefl := fun p ⟨_, h2⟩ ↦ F₀.loopless.irrefl p.2 h2 }
  have hH_edges : ∀ e ∈ c.edges, e ∈ H.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ x y => exact hno_bridge he
  let c' : H.Walk u u := c.transfer H hH_edges
  have hc' : c'.IsCycle := hc.transfer hH_edges
  have hconst : ∀ {p q : Bool × α} (w : H.Walk p q) (z : Bool × α),
      z ∈ w.support → z.1 = p.1 := by
    intro p q w; induction w with
    | nil => intro z hz; exact congrArg Prod.fst (by simpa using hz)
    | @cons a b q hadj rest ih =>
      intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz' <;> [rfl; exact (ih z hz').trans hadj.1.symm]
  let proj : H →g F₀ := ⟨Prod.snd, fun h ↦ h.2⟩
  have hmap_ne : c'.map proj ≠ .nil := fun hnil ↦ by
    have hlen : (c'.map proj).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_map] at hlen
    have := hc'.three_le_length; omega
  have hinj_supp : (c'.map proj).support.tail.Nodup := by
    rw [Walk.support_map, ← List.map_tail, List.nodup_map_iff_inj_on hc'.support_nodup]
    exact fun x hx y hy hxy ↦ Prod.ext ((hconst c' x (List.mem_of_mem_tail hx)).trans
      (hconst c' y (List.mem_of_mem_tail hy)).symm) hxy
  have hinj_edges : (c'.map proj).edges.Nodup := by
    rw [Walk.edges_map, List.nodup_map_iff_inj_on hc'.edges_nodup]
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    have hx₁ := hconst c' x₁ (Walk.fst_mem_support_of_mem_edges c' he₁)
    have hy₁ := hconst c' y₁ (Walk.snd_mem_support_of_mem_edges c' he₁)
    have hx₂ := hconst c' x₂ (Walk.fst_mem_support_of_mem_edges c' he₂)
    have hy₂ := hconst c' y₂ (Walk.snd_mem_support_of_mem_edges c' he₂)
    rcases x₁ with ⟨b₁, a₁⟩; rcases y₁ with ⟨b₁', a₁'⟩
    rcases x₂ with ⟨b₂, a₂⟩; rcases y₂ with ⟨b₂', a₂'⟩
    dsimp only at hx₁ hy₁ hx₂ hy₂; subst hx₁ hy₁ hx₂ hy₂
    change s(a₁, a₁') = s(a₂, a₂') at heq; rw [Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  exact hF₀ (c'.map proj)
    ((Walk.isCycle_def _).mpr ⟨(Walk.isTrail_def _).mpr hinj_edges, hmap_ne, hinj_supp⟩)

/-- **Lemma 3.1 (`\label{Forbidden forest}`)** (`main2.tex`, lines 599–611): if `F` is bipartite
and `F - v₀` is a forest, then there exists `c > 0` such that for any finite graph `G` partitioned
into `U₁ ⊔ U₂ = V(G)` with `2 e(U₁) + e(U₁, U₂) > 3 c |U₁| + c |U₂|`, there exists a copy of
`F - v₀` in `G` mapping all `F`-neighbors of `v₀` into `U₁`. -/
theorem exists_copy_induce_compl_of_bipartite_isAcyclic {W : Type*} [Finite W]
    {F : SimpleGraph W} (hBip : F.IsBipartite) (v₀ : W)
    (hFor : (F.induce ({v₀}ᶜ : Set W)).IsAcyclic) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (U₁ U₂ : Finset V),
      Disjoint U₁ U₂ → U₁ ∪ U₂ = Finset.univ →
      3 * c * (U₁.card : ℝ) + c * (U₂.card : ℝ) <
        2 * ((G.induce (U₁ : Set V)).edgeFinset.card : ℝ) +
          ((G.interedges U₁ U₂).card : ℝ) →
      ∃ f : (F.induce ({v₀}ᶜ : Set W)).Copy G,
        ∀ w : ({v₀}ᶜ : Set W), F.Adj v₀ w.1 → f w ∈ U₁ := by
  classical
  cases nonempty_fintype W
  let m : ℕ := Fintype.card W; let c : ℝ := 2 * (m : ℝ) + 2
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun {V} _ _ G _ U₁ U₂ hdisj hcov hgt ↦ ?_⟩
  have hcard_sum : U₁.card + U₂.card = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hcov, card_univ]
  have htot_le : 2 * (G.induce (U₁ : Set V)).edgeFinset.card + (G.interedges U₁ U₂).card ≤
      U₁.card * Fintype.card V := by
    rw [← card_interedges_self_eq_two_mul G U₁,
      ← card_union_of_disjoint (G.interedges_disjoint_right U₁ hdisj),
      ← card_univ (α := V), ← card_product]
    refine card_le_card fun ⟨a, b⟩ hp ↦ ?_
    rcases mem_union.mp hp with h1 | h2
    · exact mem_product.mpr ⟨(G.mk_mem_interedges_iff.mp h1).1, mem_univ b⟩
    · exact mem_product.mpr ⟨(G.mk_mem_interedges_iff.mp h2).1, mem_univ b⟩
  have htot_real : 2 * ((G.induce (U₁ : Set V)).edgeFinset.card : ℝ) +
      ((G.interedges U₁ U₂).card : ℝ) ≤ (U₁.card : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast htot_le
  have hU₁_pos_real : (0 : ℝ) < (U₁.card : ℝ) := by
    by_contra hle; have h0 : (U₁.card : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at htot_real
    linarith [show 0 ≤ 3 * c * (U₁.card : ℝ) + c * (U₂.card : ℝ) by positivity]
  have hU₁_ne : U₁.Nonempty := card_pos.mp (Nat.cast_pos.mp hU₁_pos_real)
  have hV_gt_c : c < (Fintype.card V : ℝ) := by
    have h1 : c * (U₁.card : ℝ) < (U₁.card : ℝ) * (Fintype.card V : ℝ) := by
      linarith [show 0 ≤ c * (U₂.card : ℝ) by positivity]
    nlinarith
  have hm_lt_V : m < Fintype.card V :=
    Nat.cast_lt (α := ℝ) |>.mp (by dsimp only [c] at hV_gt_c; linarith)
  let W' := ({v₀}ᶜ : Set W); let F' : SimpleGraph W' := F.induce W'
  have hW'_le_m : Fintype.card W' ≤ m := Fintype.card_subtype_le _
  by_cases hcase1 : c * (U₁.card : ℝ) < ((G.induce (U₁ : Set V)).edgeFinset.card : ℝ)
  · by_cases hW'2 : 2 ≤ Fintype.card W'
    · have hnot_free : ¬ F'.Free (G.induce (U₁ : Set V)) := fun hfree ↦ by
        have hle := hFor.card_edgeFinset_le_of_free hW'2 hfree
        have hcard_coe : Fintype.card (U₁ : Set V) = U₁.card := Fintype.card_coe U₁
        rw [hcard_coe] at hle
        have hle_r : ((G.induce (U₁ : Set V)).edgeFinset.card : ℝ) ≤
            ((Fintype.card W' - 2 : ℕ) : ℝ) * (U₁.card : ℝ) := by exact_mod_cast hle
        have hsub_le : ((Fintype.card W' - 2 : ℕ) : ℝ) ≤ c := by
          have hr : ((Fintype.card W' - 2 : ℕ) : ℝ) ≤ (m : ℝ) :=
            Nat.cast_le.mpr (by omega : Fintype.card W' - 2 ≤ m)
          dsimp only [c]; linarith
        nlinarith [mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg U₁.card)]
      obtain ⟨fU⟩ := not_not.mp hnot_free
      exact ⟨(Copy.induce G (U₁ : Set V)).comp fU, fun w _ ↦ (fU w).2⟩
    · obtain ⟨u₀, hu₀⟩ := hU₁_ne
      have hsub : Subsingleton W' := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨⟨⟨fun _ ↦ u₀, fun {x y} hxy ↦ (F'.ne_of_adj hxy (Subsingleton.elim x y)).elim⟩,
        fun x y _ ↦ Subsingleton.elim x y⟩, fun _ _ ↦ hu₀⟩
  · have hcase2 : c * (Fintype.card V : ℝ) < ((G.interedges U₁ U₂).card : ℝ) := by
      have hcard_sum_r : (U₁.card : ℝ) + (U₂.card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hcard_sum
      linarith [not_lt.mp hcase1,
        show c * (U₁.card : ℝ) + c * (U₂.card : ℝ) = c * (Fintype.card V : ℝ) by
          rw [← mul_add, hcard_sum_r]]
    obtain ⟨col⟩ := hBip
    let A : Set W' := {w : W' | col w.1 ≠ col v₀}
    let W₀ : Set W' := {w : W' | w ∈ A ∨ ∃ y : W', F'.Adj w y}
    let F₀ : SimpleGraph W₀ := F'.induce W₀
    have hF₀_acyc : F₀.IsAcyclic := hFor.induce W₀
    have hcomp_has_A : ∀ K : F₀.ConnectedComponent, ∃ a : W₀, a ∈ K.supp ∧ a.1 ∈ A := fun K ↦ by
      obtain ⟨x, hxK⟩ := K.nonempty_supp
      rcases x.2 with hxA | ⟨y, hxy⟩
      · exact ⟨x, hxK, hxA⟩
      · by_cases hxA' : x.1 ∈ A
        · exact ⟨x, hxK, hxA'⟩
        · have hyA' : y ∈ A := fun hyv ↦ col.valid hxy ((not_ne_iff.mp hxA').trans hyv.symm)
          let y₀ : W₀ := ⟨y, Or.inl hyA'⟩
          exact ⟨y₀, (ConnectedComponent.eq.mpr
            (show F₀.Adj x y₀ from hxy).symm.reachable).trans hxK, hyA'⟩
    let pickA : F₀.ConnectedComponent → W₀ := fun K ↦ Classical.choose (hcomp_has_A K)
    have hpick_supp : ∀ K, F₀.connectedComponentMk (pickA K) = K :=
      fun K ↦ (Classical.choose_spec (hcomp_has_A K)).1
    have hpick_A : ∀ K, (pickA K).1 ∈ A := fun K ↦ (Classical.choose_spec (hcomp_has_A K)).2
    by_cases hW₀_pos : 1 ≤ Fintype.card W₀
    · let T₀ := doubledBridgeGraph F₀ pickA
      have hT₀_acyc : T₀.IsAcyclic := isAcyclic_doubledBridgeGraph hF₀_acyc pickA
      have hT₀_card : Fintype.card (Bool × W₀) = 2 * Fintype.card W₀ := by
        rw [Fintype.card_prod, Fintype.card_bool]
      have hW₀_le_m : Fintype.card W₀ ≤ m :=
        (Fintype.card_subtype_le (fun x : W' ↦ x ∈ W₀)).trans hW'_le_m
      have hnot_free : ¬ T₀.Free (bipCutGraph G U₁ U₂) := fun hfree ↦ by
        have hle3 : (G.interedges U₁ U₂).card ≤ (2 * m) * Fintype.card V :=
          (card_interedges_le_card_edgeFinset_bipCutGraph G hdisj).trans
            ((hT₀_acyc.card_edgeFinset_le_of_free (by omega) hfree).trans
              (Nat.mul_le_mul_right _ (by omega : Fintype.card (Bool × W₀) - 2 ≤ 2 * m)))
        have hle_r : ((G.interedges U₁ U₂).card : ℝ) ≤ 2 * (m : ℝ) * (Fintype.card V : ℝ) := by
          exact_mod_cast hle3
        dsimp only [c] at hcase2; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
      obtain ⟨g⟩ := not_not.mp hnot_free
      let side : F₀.ConnectedComponent → Bool := fun K ↦
        if g (false, pickA K) ∈ U₁ then false else true
      have hside_U₁ : ∀ K, g (side K, pickA K) ∈ U₁ := fun K ↦ by
        dsimp only [side]; split_ifs with hf
        · exact hf
        · have hbr : T₀.Adj (false, pickA K) (true, pickA K) :=
            Or.inr ⟨Bool.false_ne_true, rfl, (congrArg pickA (hpick_supp K)).symm⟩
          rcases g.toHom.map_adj hbr with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ <;> [exact (hf h1).elim; exact h2]
      have hwalk_alt : ∀ {y x : W₀} (q : F₀.Walk y x) (b : Bool),
          (col y.1.1 = col x.1.1) ↔ (g (b, y) ∈ U₁ ↔ g (b, x) ∈ U₁) := by
        intro y x q b; induction q with
        | nil => simp
        | @cons u v z hadj rest ih =>
          have hcol_ne : col u.1.1 ≠ col v.1.1 := col.valid hadj
          have hcol_alt : col u.1.1 = col z.1.1 ↔ ¬ (col v.1.1 = col z.1.1) := by
            have hu2 := (col u.1.1).isLt; have hv2 := (col v.1.1).isLt; have hz2 := (col z.1.1).isLt
            simp only [Fin.ext_iff] at hcol_ne ⊢; omega
          have hU_alt : g (b, u) ∈ U₁ ↔ ¬ (g (b, v) ∈ U₁) := by
            rcases g.toHom.map_adj (Or.inl ⟨rfl, hadj⟩ : T₀.Adj (b, u) (b, v)) with
              ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
            · exact ⟨fun _ hv1 ↦ Finset.disjoint_left.mp hdisj hv1 h2, fun _ ↦ h1⟩
            · exact ⟨fun hu1 ↦ (Finset.disjoint_left.mp hdisj hu1 h1).elim,
                fun hnv ↦ (hnv h2).elim⟩
          rw [hcol_alt, hU_alt, ih]; tauto
      let f₀ : W₀ → V := fun x ↦ g (side (F₀.connectedComponentMk x), x)
      have hf₀_inj : Function.Injective f₀ := fun _ _ heq ↦ congrArg Prod.snd (g.injective heq)
      have hf₀_adj : ∀ {x₁ x₂ : W₀}, F₀.Adj x₁ x₂ → G.Adj (f₀ x₁) (f₀ x₂) := fun hadj ↦
        bipCutGraph_le G U₁ U₂ (g.toHom.map_adj
          (Or.inl ⟨congrArg side (ConnectedComponent.eq.mpr hadj.reachable), hadj⟩))
      have hf₀_U₁ : ∀ x : W₀, x.1 ∈ A → f₀ x ∈ U₁ := fun x hxA ↦ by
        let K := F₀.connectedComponentMk x
        obtain ⟨q⟩ := ConnectedComponent.exact (hpick_supp K)
        have hcol_eq : col (pickA K).1.1 = col x.1.1 := by
          have hpA : col (pickA K).1.1 ≠ col v₀ := hpick_A K
          have hxA' : col x.1.1 ≠ col v₀ := hxA
          have h1 := (col (pickA K).1.1).isLt; have h2 := (col x.1.1).isLt; have h3 := (col v₀).isLt
          simp only [Fin.ext_iff] at hpA hxA' ⊢; omega
        exact ((hwalk_alt q (side K)).mp hcol_eq).mp (hside_U₁ K)
      let usedV : Finset V := Finset.univ.image f₀; let availV : Finset V := Finset.univ \ usedV
      let IsoW := {x : W' // x ∉ W₀}
      have hIso_le : Fintype.card IsoW ≤ availV.card := by
        have hc : Fintype.card IsoW = Fintype.card W' - Fintype.card W₀ :=
          Fintype.card_subtype_compl (fun x : W' ↦ x ∈ W₀)
        have hle_sub : Fintype.card W₀ ≤ Fintype.card W' :=
          Fintype.card_subtype_le (fun x : W' ↦ x ∈ W₀)
        have h2 : availV.card + usedV.card = Fintype.card V := by
          rw [← card_univ (α := V)]; exact card_sdiff_add_card_eq_card (subset_univ usedV)
        have h3 : usedV.card = Fintype.card W₀ := by
          rw [card_image_of_injective _ hf₀_inj, card_univ]
        omega
      let embIso : IsoW ↪ availV := (Fintype.equivFin IsoW).toEmbedding.trans
        ((Fin.castLEEmb hIso_le).trans availV.equivFin.symm.toEmbedding)
      let ffun : W' → V := fun x ↦ if hx : x ∈ W₀ then f₀ ⟨x, hx⟩ else (embIso ⟨x, hx⟩).1
      have hfinj : Function.Injective ffun := fun x₁ x₂ heq ↦ by
        dsimp only [ffun] at heq
        by_cases h1 : x₁ ∈ W₀ <;> by_cases h2 : x₂ ∈ W₀ <;> simp only [h1, h2, ↓reduceDIte] at heq
        · exact congrArg Subtype.val (hf₀_inj heq)
        · exact ((mem_sdiff.mp (embIso ⟨x₂, h2⟩).2).2
            (heq ▸ mem_image_of_mem f₀ (mem_univ (⟨x₁, h1⟩ : W₀)))).elim
        · exact ((mem_sdiff.mp (embIso ⟨x₁, h1⟩).2).2
            (heq.symm ▸ mem_image_of_mem f₀ (mem_univ (⟨x₂, h2⟩ : W₀)))).elim
        · exact congrArg Subtype.val (embIso.injective (Subtype.ext heq))
      refine ⟨⟨⟨ffun, fun {x₁ x₂} h12 ↦ ?_⟩, hfinj⟩, fun w hadj ↦ ?_⟩
      · have h1 : x₁ ∈ W₀ := Or.inr ⟨x₂, h12⟩; have h2 : x₂ ∈ W₀ := Or.inr ⟨x₁, h12.symm⟩
        have h12' : F₀.Adj ⟨x₁, h1⟩ ⟨x₂, h2⟩ := h12
        simp only [ffun, h1, h2, ↓reduceDIte]; exact hf₀_adj h12'
      · have hwA : w ∈ A := fun hcol ↦ col.valid hadj hcol.symm
        have hw₀ : w ∈ W₀ := Or.inl hwA
        change ffun w ∈ U₁; simp only [ffun, hw₀, ↓reduceDIte]; exact hf₀_U₁ ⟨w, hw₀⟩ hwA
    · have hW₀_empty : IsEmpty W₀ := Fintype.card_eq_zero_iff.mp (by omega)
      let embAll : W' ↪ V := (Fintype.equivFin W').toEmbedding.trans
        ((Fin.castLEEmb (hW'_le_m.trans hm_lt_V.le)).trans (Fintype.equivFin V).symm.toEmbedding)
      exact ⟨⟨⟨embAll, fun {x₁ x₂} h12 ↦ (hW₀_empty.false ⟨x₁, Or.inr ⟨x₂, h12⟩⟩).elim⟩,
        embAll.injective⟩,
        fun w hadj ↦ (hW₀_empty.false ⟨w, Or.inl (fun hc ↦ col.valid hadj hc.symm)⟩).elim⟩

/-! ### 3. Equation (1): Uniform Local Neighborhood Edge Bound -/

private lemma card_interedges_neighborFinset_le_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card ≤ G.edgeFinset.card := by
  classical
  have hdisj : Disjoint (G.neighborFinset v) (secondNeighborFinset G v) :=
    disjoint_left.mpr fun w hw1 hw2 ↦
      (mem_secondNeighborFinset_iff.mp hw2).2.1 ((SimpleGraph.mem_neighborFinset G v w).mp hw1)
  exact (card_interedges_le_card_edgeFinset_bipCutGraph G hdisj).trans
    (card_le_card (edgeFinset_mono (bipCutGraph_le G _ _)))

private lemma two_mul_deg_add_sub_one_le_three_mul {c : ℝ} (hc : 0 < c) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * c * (G.degree v : ℝ) + c * ((Fintype.card V : ℝ) - 1) ≤
      3 * c * (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨v⟩
  have hr : (G.degree v : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast G.degree_lt_card_verts v
  nlinarith

/-- **Equation (1) (`\label{upper bound on edges in N_1, <N_1, N_2>}`)** (`main2.tex`,
lines 613–620): if either `ℱ` contains a bipartite graph `F` with `F - v₀` acyclic or
`ex(n, ℱ) = O(n)`, then there exists `c > 0` such that for every finite `ℱ`-free graph `G` and
every vertex `v`,
`2 e(N₁(v)) + e(N₁(v), N₂(v)) ≤ 2 c d(v) + c (|V| - 1) ≤ 3 c |V|`. -/
theorem exists_local_edge_bound_of_alpha_hyp.{u}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], FamilyFree ℱ G → ∀ v : V,
      2 * ((G.induce (G.neighborFinset v : Set V)).edgeFinset.card : ℝ) +
          ((G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card : ℝ) ≤
        2 * c * (G.degree v : ℝ) + c * ((Fintype.card V : ℝ) - 1) ∧
      2 * c * (G.degree v : ℝ) + c * ((Fintype.card V : ℝ) - 1) ≤
        3 * c * (Fintype.card V : ℝ) := by
  rcases hℱ with ⟨F, hF_mem, hBip, v₀, hFor⟩ | hBigO
  · obtain ⟨c, hc_pos, hlem⟩ :=
      exists_copy_induce_compl_of_bipartite_isAcyclic.{0, u} hBip v₀ hFor
    refine ⟨c, hc_pos, fun {V} _ _ G _ hG v ↦
      ⟨?_, two_mul_deg_add_sub_one_le_three_mul hc_pos G v⟩⟩
    classical
    by_contra! hgt
    let V' := ({v}ᶜ : Set V); let G' : SimpleGraph V' := G.induce V'
    let U₁ : Finset V' := Finset.univ.filter fun u : V' ↦ G.Adj v u.1
    let U₂ : Finset V' := Finset.univ \ U₁
    have hdisj : Disjoint U₁ U₂ := disjoint_sdiff_self_right
    have hcov : U₁ ∪ U₂ = Finset.univ := union_sdiff_of_subset (subset_univ U₁)
    have hU₁_card : U₁.card = G.degree v := by
      let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← G.card_neighborFinset_eq_degree v, ← card_map emb]; congr 1; ext w
      simp only [mem_map, SimpleGraph.mem_neighborFinset, Subtype.exists, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, _, hmem, hEq⟩ ↦ hEq ▸ (mem_filter.mp hmem).2,
        fun hadj ↦ ⟨w, hadj.ne.symm, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩⟩
    have hV'_card : Fintype.card V' + 1 = Fintype.card V := by
      have hc := Fintype.card_subtype_compl (fun x : V ↦ x ∈ ({v} : Set V))
      have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
      change Fintype.card V' = Fintype.card V - Fintype.card ({v} : Set V) at hc
      have : Nonempty V := ⟨v⟩; have := Fintype.card_pos (α := V); omega
    have hU₂_card : (U₂.card : ℝ) = (Fintype.card V : ℝ) - (G.degree v : ℝ) - 1 := by
      have hsum : U₂.card + U₁.card = Fintype.card V' :=
        card_sdiff_add_card_eq_card (subset_univ U₁)
      have hsum_r : (U₂.card : ℝ) + (G.degree v : ℝ) + 1 = (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : U₂.card + G.degree v + 1 = Fintype.card V)
      linarith
    have he1 : (G'.induce (U₁ : Set V')).edgeFinset.card =
        (G.induce (G.neighborFinset v : Set V)).edgeFinset.card := by
      let iso1 : G'.induce (U₁ : Set V') ≃g G.induce (G.neighborFinset v : Set V) :=
        { toFun := fun x ↦ ⟨x.1.1, (SimpleGraph.mem_neighborFinset G v x.1.1).mpr
            (mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨⟨y.1, ((SimpleGraph.mem_neighborFinset G v y.1).mp y.2).ne.symm⟩,
            mem_filter.mpr ⟨mem_univ _, (SimpleGraph.mem_neighborFinset G v y.1).mp y.2⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact iso1.card_edgeFinset_eq
    have he2 : (G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card ≤
        (G'.interedges U₁ U₂).card := by
      let embP : (V' × V') ↪ (V × V) := ⟨fun p ↦ (p.1.1, p.2.1), fun _ _ h ↦
        Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
      rw [← card_map embP]; refine card_le_card fun ⟨a, b⟩ hp ↦ ?_
      rw [G.mk_mem_interedges_iff, SimpleGraph.mem_neighborFinset,
        mem_secondNeighborFinset_iff] at hp
      rcases hp with ⟨hva, ⟨hbv, hnvb, _⟩, hab⟩
      exact mem_map.mpr ⟨(⟨a, hva.ne.symm⟩, ⟨b, hbv⟩),
        G'.mk_mem_interedges_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hva⟩,
          mem_sdiff.mpr ⟨mem_univ _, fun hbU₁ ↦ hnvb (mem_filter.mp hbU₁).2⟩, hab⟩, rfl⟩
    have hgt' : 3 * c * (U₁.card : ℝ) + c * (U₂.card : ℝ) <
        2 * ((G'.induce (U₁ : Set V')).edgeFinset.card : ℝ) + ((G'.interedges U₁ U₂).card : ℝ) := by
      have he1_r : ((G'.induce (U₁ : Set V')).edgeFinset.card : ℝ) =
          ((G.induce (G.neighborFinset v : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast he1
      have he2_r : ((G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card : ℝ) ≤
          ((G'.interedges U₁ U₂).card : ℝ) := by exact_mod_cast he2
      have hU₁_r : (U₁.card : ℝ) = (G.degree v : ℝ) := by exact_mod_cast hU₁_card
      rw [hU₁_r, hU₂_card, he1_r]; linarith
    obtain ⟨f', hf'⟩ := hlem G' U₁ U₂ hdisj hcov hgt'
    let ffull : Fin F.1 → V := fun w ↦ if hw : w = v₀ then v else (f' ⟨w, hw⟩).1
    have hfull_inj : Function.Injective ffull := fun w₁ w₂ heq ↦ by
      dsimp only [ffull] at heq
      by_cases h1 : w₁ = v₀ <;> by_cases h2 : w₂ = v₀ <;> simp only [h1, h2, ↓reduceDIte] at heq
      · exact h1.trans h2.symm
      · exact ((f' ⟨w₂, h2⟩).2 heq.symm).elim
      · exact ((f' ⟨w₁, h1⟩).2 heq).elim
      · exact congrArg Subtype.val (f'.injective (Subtype.ext heq))
    refine hG F hF_mem ⟨⟨⟨ffull, fun {w₁ w₂} h12 ↦ ?_⟩, hfull_inj⟩⟩
    dsimp only [ffull]
    by_cases h1 : w₁ = v₀
    · subst h1; have h2 : w₂ ≠ w₁ := h12.ne.symm
      simp only [↓reduceDIte, h2]; exact (mem_filter.mp (hf' ⟨w₂, h2⟩ h12)).2
    · by_cases h2 : w₂ = v₀
      · subst h2; simp only [h1, ↓reduceDIte]
        exact ((mem_filter.mp (hf' ⟨w₁, h1⟩ h12.symm)).2).symm
      · simp only [h1, h2, ↓reduceDIte]; exact f'.toHom.map_adj h12
  · obtain ⟨C, hC_pos, hC⟩ := (isBigO_exFamily_iff ℱ).mp hBigO
    let c : ℝ := 6 * C
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    refine ⟨c, hc_pos, fun {V} _ _ G _ hG v ↦
      ⟨?_, two_mul_deg_add_sub_one_le_three_mul hc_pos G v⟩⟩
    by_cases hV1 : Fintype.card V ≤ 1
    · have : Nonempty V := ⟨v⟩
      have hcard1 : Fintype.card V = 1 := le_antisymm hV1 Fintype.card_pos
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
      have hN₁ : G.neighborFinset v = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦
        G.loopless.irrefl v (Subsingleton.elim w v ▸ (SimpleGraph.mem_neighborFinset G v w).mp hw)
      have he1 : (G.induce (G.neighborFinset v : Set V)).edgeFinset.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e _; induction e using Sym2.ind with | _ a _ => exact notMem_empty a.1 (hN₁ ▸ a.2)
      have he2 : (G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card = 0 := by
        rw [hN₁, interedges_empty_left, card_empty]
      rw [he1, he2, hcard1]; simp
    · have he_le_G : (G.induce (G.neighborFinset v : Set V)).edgeFinset.card ≤
          G.edgeFinset.card := by
        let embE : Sym2 (G.neighborFinset v : Set V) ↪ Sym2 V :=
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        rw [← card_map embE]; refine card_le_card fun e he ↦ ?_
        obtain ⟨e', he', rfl⟩ := mem_map.mp he
        induction e' using Sym2.ind with | _ a b =>
        exact G.mem_edgeFinset.mpr ((G.induce _).mem_edgeFinset.mp he')
      have hG_ex : (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) :=
        (Nat.cast_le.mpr (card_edgeFinset_le_exFamily_of_fintype hG)).trans (hC (Fintype.card V))
      have h1 : ((G.induce (G.neighborFinset v : Set V)).edgeFinset.card : ℝ) ≤
          (G.edgeFinset.card : ℝ) := by exact_mod_cast he_le_G
      have h2 : ((G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card : ℝ) ≤
          (G.edgeFinset.card : ℝ) := by
        exact_mod_cast card_interedges_neighborFinset_le_card_edgeFinset G v
      have hr : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
      have hC_mul : C * (Fintype.card V : ℝ) ≤ 2 * C * ((Fintype.card V : ℝ) - 1) := by nlinarith
      have hdeg_nn : (0 : ℝ) ≤ 2 * c * (G.degree v : ℝ) := by positivity
      dsimp only [c] at hdeg_nn ⊢; linarith

end Papers.arxiv_2401_07266
