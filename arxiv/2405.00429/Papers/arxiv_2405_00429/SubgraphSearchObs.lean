module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.SubgraphSearch
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Ring

/-!
# Complement Search Observations and Potential Extraction

Formalizes the structural complement observations for `lem:find-kpq-naive` (Subsection 6.3,
`running.tex:187-263`) — including the repaired dichotomy and `Fin 10` counterexamples for
`obs:partite-3-search-plus` (see `README.md#formalization-notes`) — together with the
potential-function
characterizations of Subsection 6.4 (`running.tex:563-582`).
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Finset

/-! ### 5. Structural Complement Observations for `lem:find-kpq-naive` (`running.tex:187-263`) -/

section FindKpqNaiveObservations

variable {V : Type*}

private lemma erase_eq_verts_of_card_succ [DecidableEq V] {G : SimpleGraph V} {p q : ℕ}
    {A : Finset V} (hA : A.card = p * q + 1) {H : G.EquipartiteSubgraph p q}
    (hsub : H.verts ⊆ A) {x : V} (hx : x ∈ A \ H.verts) : A.erase x = H.verts := by
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
    (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hx).1, hA, H.card_verts]; omega)
  rw [Finset.mem_erase] at hw; by_contra hnot
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hA, H.card_verts]; omega : (A \ H.verts).card = 1)
  exact hw.1 ((Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hw.2, hnot⟩)).trans
    (Finset.mem_singleton.mp (hy ▸ hx)).symm)

private lemma card_sub_eq_finset {A s : Finset V} (hs : s ⊆ A) {P : ↥(A : Set V) → Prop}
    (h : ∀ w : (A : Set V), P w ↔ (w : V) ∈ s) : Nat.card {w : (A : Set V) // P w} = s.card := by
  rw [Nat.card_congr (⟨fun w ↦ ⟨w.1.1, (h w.1).mp w.2⟩,
      fun u ↦ ⟨⟨u.1, hs u.2⟩, (h ⟨u.1, hs u.2⟩).mpr u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {w : (A : Set V) // P w} ≃ {u : V // u ∈ s}), Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_nonadj_in_kpq_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : ℕ} (hG : IsBoundedGraph G ((p - 1) * q)) (H : G.EquipartiteSubgraph p q) (x : V) :
    q - 1 ≤ (H.verts.filter fun u ↦ ¬ G.Adj x u).card := by
  classical
  set NK := H.verts.filter fun u ↦ ¬ G.Adj x u
  have hle := Finset.card_le_card (show H.verts \ NK ⊆ G.neighborFinset x from fun u hu ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and_or] at hu
    exact (G.mem_neighborFinset x u).mpr (not_not.mp (hu.2.resolve_left fun h ↦ h hu.1)))
  rw [G.card_neighborFinset_eq_degree] at hle
  have := (isBoundedGraph_iff G ((p - 1) * q)).mp hG x
  have hsp : (H.verts \ NK).card + NK.card = p * q := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), H.card_verts]
  have : p * q = (p - 1) * q + q := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by have := H.two_le; omega)]
  omega

/-- **Observation `obs:cliques-kt-stars` (`running.tex:197-199`)**: if `A` has `t + 2` vertices and
contains a `(t + 1)`-clique `H : G.EquipartiteSubgraph (t + 1) 1` with `x ∈ A \ H.verts`, then
every edge of `(G.induce A)ᶜ` is incident to `x`. -/
theorem obs_cliques_kt_stars [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {A : Finset V}
    (hA : A.card = t + 2) {H : G.EquipartiteSubgraph (t + 1) 1} (hsub : H.verts ⊆ A)
    {x : V} (hx : x ∈ A \ H.verts) {u v : (A : Set V)}
    (hadj : (G.induce (A : Set V))ᶜ.Adj u v) : (u : V) = x ∨ (v : V) = x := by
  have hAer := erase_eq_verts_of_card_succ (by rw [hA, mul_one]) hsub hx
  by_contra hnot; push Not at hnot
  obtain ⟨cu, hcu, hucu⟩ := EquipartiteSubgraph.mem_verts.mp
    (hAer ▸ Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_coe.mp u.2⟩)
  obtain ⟨cv, hcv, hvcv⟩ := EquipartiteSubgraph.mem_verts.mp
    (hAer ▸ Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_coe.mp v.2⟩)
  exact hadj.2 (H.adj_of_ne cu hcu cv hcv (fun h ↦ by
    subst h; obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (H.card_mem cu hcu)
    rw [hw, Finset.mem_singleton] at hucu hvcv
    exact hadj.1 (Subtype.ext (hucu.trans hvcv.symm))) u hucu v hvcv)

/-- **Observation `obs:partite-common-part` (`running.tex:221-223`)**: in a `((p - 1) * q)`-bounded
graph `G`, every edge `s(v₀, v₁) ∈ H.edges` of a `K^p_q` subgraph `H` satisfies
`(p - 2) * q ≤ |Γ(v₀, v₁)| ≤ (p - 2) * q + 2`. -/
theorem obs_partite_common_part [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hG : IsBoundedGraph G ((p - 1) * q))
    {H : G.EquipartiteSubgraph p q} {v₀ v₁ : V} (he : s(v₀, v₁) ∈ H.edges) :
    (p - 2) * q ≤ (edgeGamma G v₀ v₁).card ∧ (edgeGamma G v₀ v₁).card ≤ (p - 2) * q + 2 := by
  obtain ⟨c₀, hc₀, c₁, hc₁, hne, hv₀, hv₁⟩ := EquipartiteSubgraph.mk_mem_edges.mp he
  have hbase_sub : H.verts \ (c₀ ∪ c₁) ⊆ edgeGamma G v₀ v₁ := fun w hw ↦ by
    rw [Finset.mem_sdiff, Finset.mem_union] at hw
    obtain ⟨cw, hcw, hwc⟩ := EquipartiteSubgraph.mem_verts.mp hw.1
    rw [edgeGamma_def, mem_commonNeighbors]
    exact ⟨H.adj_of_ne c₀ hc₀ cw hcw (fun h ↦ hw.2 (Or.inl (h ▸ hwc))) v₀ hv₀ w hwc,
      H.adj_of_ne c₁ hc₁ cw hcw (fun h ↦ hw.2 (Or.inr (h ▸ hwc))) v₁ hv₁ w hwc⟩
  have hbase_card := kpq_sdiff_union_card hc₀ hc₁ hne
  refine ⟨hbase_card ▸ Finset.card_le_card hbase_sub, ?_⟩
  have hextra : edgeGamma G v₀ v₁ \ (H.verts \ (c₀ ∪ c₁)) ⊆
      (G.neighborFinset v₀ \ (H.verts \ c₀)) ∪ (G.neighborFinset v₁ \ (H.verts \ c₁)) := fun w hw ↦
    by
    rw [Finset.mem_sdiff, edgeGamma_def, mem_commonNeighbors] at hw
    exact if hwc1 : w ∈ c₁ then Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset v₁ w).mpr hw.1.2, fun h ↦ (Finset.mem_sdiff.mp h).2 hwc1⟩)
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v₀ w).mpr hw.1.1,
        fun h ↦ hw.2 (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp h).1, by simp [(Finset.mem_sdiff.mp h).2, hwc1]⟩)⟩)
  have := ((Finset.card_le_card hextra).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (kpq_extra_neighbors_card_le_one hG hc₀ hv₀)
      (kpq_extra_neighbors_card_le_one hG hc₁ hv₁))
  have := Finset.card_sdiff_add_card_eq_card hbase_sub; omega

private lemma reachable_in_class_compl [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : ℕ} (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q))
    {A : Finset V} {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A)
    {c : Finset V} (hc : c ∈ H.classes) {u v : (A : Set V)} (hu : (u : V) ∈ c) (hv : (v : V) ∈ c) :
    ∃ p' : (G.induce (A : Set V))ᶜ.Walk u v, ∀ w ∈ p'.support, (w : V) ∈ c := by
  classical
  by_cases huv : u = v
  · subst huv; exact ⟨Walk.nil, by simp [hu]⟩
  · by_cases hadj : G.Adj u.1 v.1
    · obtain ⟨w, hw⟩ : (c \ ({(u : V), (v : V)} : Finset V)).Nonempty := by
        rw [← Finset.card_pos]; have := Finset.le_card_sdiff ({(u : V), (v : V)} : Finset V) c
        rw [Finset.card_pair (fun h ↦ huv (Subtype.ext h)), H.card_mem c hc] at this; omega
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      obtain ⟨hwc, hwu, hwv⟩ := hw
      have hno : ∀ a b : V, a ∈ c → b ∈ c → G.Adj a b → w ≠ b → ¬ G.Adj a w :=
        fun a b ha hb hab hwb haw ↦ (kpq_mem_sdiff_or_of_adj hG hc ha hab haw hwb.symm).elim
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hb) (fun h ↦ (Finset.mem_sdiff.mp h).2 hwc)
      let wA : (A : Set V) := ⟨w, hsub (EquipartiteSubgraph.mem_verts_of_mem hc hwc)⟩
      have h1 : (G.induce (A : Set V))ᶜ.Adj u wA :=
        ⟨fun h ↦ hwu (congrArg Subtype.val h).symm, hno u.1 v.1 hu hv hadj hwv⟩
      have h2 : (G.induce (A : Set V))ᶜ.Adj wA v :=
        ⟨fun h ↦ hwv (congrArg Subtype.val h), fun h ↦ hno v.1 u.1 hv hu hadj.symm hwu h.symm⟩
      refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    · refine ⟨Walk.cons ⟨huv, hadj⟩ Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz; rcases hz with rfl | rfl <;> assumption

/-- Reachability characterization for `obs:partite-3-search` (`running.tex:231-233`): when `3 ≤ q`,
`A.card = p * q`, and `H.verts ⊆ A`, two vertices of `A` lie in the same connected component of
`(G.induce A)ᶜ` iff they belong to the same color class of `H`. -/
theorem obs_partite_3_search_reachable_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : ℕ} (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q)) {A : Finset V}
    (hA : A.card = p * q) {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A) (u v : (A : Set V)) :
    (G.induce (A : Set V))ᶜ.Reachable u v ↔ ∃ c ∈ H.classes, (u : V) ∈ c ∧ (v : V) ∈ c := by
  have hAeq : H.verts = A := Finset.eq_of_subset_of_card_le hsub (by rw [H.card_verts, hA])
  have toH : ∀ a : (A : Set V), (a : V) ∈ H.verts := fun a ↦ hAeq.symm ▸ a.2
  refine ⟨fun ⟨w⟩ ↦ by induction w with
      | @nil a =>
        obtain ⟨c, hc, hac⟩ := EquipartiteSubgraph.mem_verts.mp (toH a); exact ⟨c, hc, hac, hac⟩
      | @cons x y _ hxy p ih =>
        obtain ⟨c, hc, hyc, hzc⟩ := ih ⟨p⟩
        obtain ⟨cx, hcx, hxc⟩ := EquipartiteSubgraph.mem_verts.mp (toH x)
        have hce : cx = c := by
          by_contra hne; exact hxy.2 (H.adj_of_ne cx hcx c hc hne x hxc y hyc)
        exact ⟨c, hc, hce ▸ hxc, hzc⟩,
    fun ⟨c, hc, huc, hvc⟩ ↦ let ⟨w, _⟩ := reachable_in_class_compl hq hG hsub hc huc hvc; ⟨w⟩⟩

/-- **Observation `obs:partite-3-search` (`running.tex:231-233`)**: when `3 ≤ q`,
`IsBoundedGraph G ((p - 1) * q)`, `A.card = p * q`, and `H.verts ⊆ A`, `(G.induce A)ᶜ` has
exactly `p` connected components, namely the `p` color classes of `H` (each of size `q`). -/
theorem obs_partite_3_search [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ}
    (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q))
    {A : Finset V} (hA : A.card = p * q) {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A) :
    let K := (G.induce (A : Set V))ᶜ
    Nat.card K.ConnectedComponent = p ∧
    (∀ C : K.ConnectedComponent, ∃ c ∈ H.classes,
      (∀ u : (A : Set V), K.connectedComponentMk u = C ↔ (u : V) ∈ c) ∧ c.card = q) ∧
    (∀ c ∈ H.classes, ∃ C : K.ConnectedComponent,
      ∀ u : (A : Set V), K.connectedComponentMk u = C ↔ (u : V) ∈ c) := by
  classical
  have hAeq : H.verts = A := Finset.eq_of_subset_of_card_le hsub (by rw [H.card_verts, hA])
  set K := (G.induce (A : Set V))ᶜ
  have hmk : ∀ {c : Finset V} (hc : c ∈ H.classes) {v₀ : (A : Set V)}, (v₀ : V) ∈ c →
      ∀ u : (A : Set V), K.connectedComponentMk u = K.connectedComponentMk v₀ ↔ (u : V) ∈ c :=
    fun {c} hc {v₀} hv₀ u ↦ by
      rw [ConnectedComponent.eq, obs_partite_3_search_reachable_iff hq hG hA hsub]
      exact ⟨fun ⟨c', hc', huc', hv₀c'⟩ ↦ H.eq_of_mem_classes hc' hc hv₀c' hv₀ ▸ huc',
        fun huc ↦ ⟨c, hc, huc, hv₀⟩⟩
  have hclass_of : ∀ C : K.ConnectedComponent, ∃ c ∈ H.classes,
      ∀ u : (A : Set V), K.connectedComponentMk u = C ↔ (u : V) ∈ c := fun C ↦ by
    induction C using ConnectedComponent.ind with
    | _ u₀ => obtain ⟨c, hc, hu₀⟩ := EquipartiteSubgraph.mem_verts.mp (by rw [hAeq]; exact u₀.2)
              exact ⟨c, hc, hmk hc hu₀⟩
  have hcomp_of : ∀ c ∈ H.classes, ∃ C : K.ConnectedComponent,
      ∀ u : (A : Set V), K.connectedComponentMk u = C ↔ (u : V) ∈ c := fun c hc ↦ by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [H.card_mem c hc]; exact H.one_le)
    exact ⟨K.connectedComponentMk ⟨v₀, hsub (EquipartiteSubgraph.mem_verts_of_mem hc hv₀)⟩,
      hmk hc hv₀⟩
  let toClass : K.ConnectedComponent → {c // c ∈ H.classes} :=
    fun C ↦ ⟨(hclass_of C).choose, (hclass_of C).choose_spec.1⟩
  have hbij : Function.Bijective toClass := by
    refine ⟨fun C₁ C₂ heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · induction C₁ using ConnectedComponent.ind with
      | _ u =>
        have hce : (hclass_of (K.connectedComponentMk u)).choose = (hclass_of C₂).choose :=
          congrArg Subtype.val heq
        exact ((hclass_of C₂).choose_spec.2 u).mpr
          (hce ▸ ((hclass_of (K.connectedComponentMk u)).choose_spec.2 u).mp rfl)
    · obtain ⟨C, hC⟩ := hcomp_of c hc
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [H.card_mem c hc]; exact H.one_le)
      exact ⟨C, Subtype.ext (H.eq_of_mem_classes (hclass_of C).choose_spec.1 hc
        (((hclass_of C).choose_spec.2 ⟨v₀, hsub (EquipartiteSubgraph.mem_verts_of_mem hc hv₀)⟩).mp
          ((hC _).mpr hv₀)) hv₀)⟩
  exact ⟨by rw [Nat.card_congr (Equiv.ofBijective toClass hbij), Nat.card_eq_fintype_card,
      Fintype.card_coe, H.card_classes],
    fun C ↦ let ⟨c, hc, hiff⟩ := hclass_of C; ⟨c, hc, hiff, H.card_mem c hc⟩, hcomp_of⟩

/-- **Bipartite complement observation (`running.tex:237-239`)**: for disjoint sets `A₁, A₂` of size
`k + 1` containing the two color classes `V₁, V₂` of a `K_{k,k}` subgraph `H`, every non-edge
`(u, v) ∈ A₁ × A₂` (`¬ G.Adj u v`) satisfies `u = a₁ ∨ v = a₂`. -/
theorem obs_bipartite_complement_two_stars [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {A₁ A₂ : Finset V} (hdisj : Disjoint A₁ A₂) (hA₁ : A₁.card = k + 1) (hA₂ : A₂.card = k + 1)
    {H : G.EquipartiteSubgraph 2 k} {V₁ V₂ : Finset V}
    (hV₁ : V₁ ∈ H.classes) (hV₂ : V₂ ∈ H.classes) (hsub₁ : V₁ ⊆ A₁) (hsub₂ : V₂ ⊆ A₂)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A₁ \ V₁) (ha₂ : a₂ ∈ A₂ \ V₂)
    {u v : V} (hu : u ∈ A₁) (hv : v ∈ A₂) (hnadj : ¬ G.Adj u v) : u = a₁ ∨ v = a₂ := by
  have hmem : ∀ {A W : Finset V} {a z : V}, A.card = k + 1 → W.card = k → W ⊆ A →
      a ∈ A \ W → z ∈ A → z ≠ a → z ∈ W := fun hAc hWc hsub ha hz hza ↦ by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hsub, hAc, hWc]; omega)
    by_contra h; exact hza ((Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hz, h⟩)).trans
      (Finset.mem_singleton.mp (hy ▸ ha)).symm)
  by_contra hnot; push Not at hnot
  have hu1 := hmem hA₁ (H.card_mem V₁ hV₁) hsub₁ ha₁ hu hnot.1
  have hv2 := hmem hA₂ (H.card_mem V₂ hV₂) hsub₂ ha₂ hv hnot.2
  exact hnadj (H.adj_of_ne V₁ hV₁ V₂ hV₂
    (fun e ↦ Finset.disjoint_left.mp hdisj (hsub₁ hu1) (hsub₂ (e ▸ hu1))) u hu1 v hv2)

/-- A vertex `x` of a simple graph `K` is a **nontrivial cut vertex** (`running.tex:188`)
if `x` is a cut vertex and every connected component of `K - x` has at least two vertices. -/
def IsNontrivialCutVertex {W : Type*} (K : SimpleGraph W) (x : W) : Prop :=
  K.IsCutVertex x ∧ ∀ y : {w : W // w ≠ x},
    2 ≤ Nat.card {z : {w : W // w ≠ x} // (K.induce {w | w ≠ x}).Reachable y z}

/-- Definitional unfolding of `IsNontrivialCutVertex`. -/
theorem isNontrivialCutVertex_def {W : Type*} (K : SimpleGraph W) (x : W) :
    IsNontrivialCutVertex K x = (K.IsCutVertex x ∧ ∀ y : {w : W // w ≠ x},
      2 ≤ Nat.card {z : {w : W // w ≠ x} // (K.induce {w | w ≠ x}).Reachable y z}) := rfl

/-- Characterization of `IsNontrivialCutVertex`: `x` is a cut vertex of `K` and every `y ≠ x` is
reachable in `K - x` from some distinct `z ≠ y`. -/
theorem isNontrivialCutVertex_iff {W : Type*} [Finite W] (K : SimpleGraph W) (x : W) :
    IsNontrivialCutVertex K x ↔ K.IsCutVertex x ∧ ∀ y : {w : W // w ≠ x},
      ∃ z : {w : W // w ≠ x}, z ≠ y ∧ (K.induce {w | w ≠ x}).Reachable y z := by
  classical
  let _ := Fintype.ofFinite W
  rw [isNontrivialCutVertex_def]; refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  set S := Finset.univ.filter fun z : {w : W // w ≠ x} ↦ (K.induce {w | w ≠ x}).Reachable y z
  rw [show Nat.card {z : {w : W // w ≠ x} // (K.induce {w | w ≠ x}).Reachable y z} = S.card by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]]
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl y⟩
  refine ⟨fun h2 ↦ ?_, fun ⟨z, hzy, hreach⟩ ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact if hay : a = y then ⟨b, fun h ↦ hab (hay.trans h.symm), (Finset.mem_filter.mp hb).2⟩
      else ⟨a, hay, (Finset.mem_filter.mp ha).2⟩
  · have hle := Finset.card_le_card (Finset.insert_subset hyS
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)))
    rwa [Finset.card_pair hzy.symm] at hle

private lemma obs_partite_3_search_plus_caseA [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q))
    {A : Finset V} {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A) {x : V} (hxA : x ∈ A)
    (hxNotH : x ∉ H.verts) (hAer : A.erase x = H.verts)
    (hreach_del : ∀ u v : {w : (A : Set V) // w ≠ ⟨x, hxA⟩},
      ((G.induce (A : Set V))ᶜ.induce {w | w ≠ ⟨x, hxA⟩}).Reachable u v ↔
        ∃ c ∈ H.classes, (u.1 : V) ∈ c ∧ (v.1 : V) ∈ c)
    (hcomp_del : ∀ y : {w : (A : Set V) // w ≠ ⟨x, hxA⟩},
      Nat.card {z : {w : (A : Set V) // w ≠ ⟨x, hxA⟩} //
        ((G.induce (A : Set V))ᶜ.induce {w | w ≠ ⟨x, hxA⟩}).Reachable y z} = q)
    (hhit2 : 2 ≤ (H.classes.filter
      fun c ↦ (c ∩ H.verts.filter (fun u ↦ ¬ G.Adj x u)).Nonempty).card) :
    let K := (G.induce (A : Set V))ᶜ; let xA : (A : Set V) := ⟨x, hxA⟩
    IsNontrivialCutVertex K xA ∧ ∀ v : (A : Set V), (∀ y : {w : (A : Set V) // w ≠ v},
      Nat.card {z : {w : (A : Set V) // w ≠ v} // (K.induce {w | w ≠ v}).Reachable y z} = q) ↔
      v = xA := by
  classical
  set K := (G.induce (A : Set V))ᶜ; set xA : (A : Set V) := ⟨x, hxA⟩
  set hitClasses := H.classes.filter fun c ↦ (c ∩ H.verts.filter (fun u ↦ ¬ G.Adj x u)).Nonempty
  obtain ⟨c₁, hc₁', c₂, hc₂', hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < hitClasses.card)
  rw [Finset.mem_filter] at hc₁' hc₂'; obtain ⟨u₁, hu₁⟩ := hc₁'.2; obtain ⟨u₂, hu₂⟩ := hc₂'.2
  rw [Finset.mem_inter, Finset.mem_filter] at hu₁ hu₂
  have hneX : ∀ {u : V} (hu : u ∈ H.verts), (⟨u, hsub hu⟩ : (A : Set V)) ≠ xA := fun {u} hu h ↦
    hxNotH ((show u = x from congrArg Subtype.val h) ▸ hu)
  have hcut : K.IsCutVertex xA := isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨⟨u₁, hsub hu₁.2.1⟩, ⟨u₂, hsub hu₂.2.1⟩, hneX hu₁.2.1, hneX hu₂.2.1,
      ⟨Walk.cons ⟨hneX hu₁.2.1, fun h ↦ hu₁.2.2 h.symm⟩
        (Walk.cons ⟨(hneX hu₂.2.1).symm, hu₂.2.2⟩ Walk.nil)⟩, fun w ↦ by
      by_contra hnot
      obtain ⟨c, hc, h1c, h2c⟩ := (hreach_del ⟨⟨u₁, hsub hu₁.2.1⟩, hneX hu₁.2.1⟩
        ⟨⟨u₂, hsub hu₂.2.1⟩, hneX hu₂.2.1⟩).mp
        ⟨w.induce {z | z ≠ xA} fun z hz hzx ↦ hnot (hzx ▸ hz)⟩
      exact hc12 ((H.eq_of_mem_classes hc₁'.1 hc hu₁.1 h1c).trans
        (H.eq_of_mem_classes hc₂'.1 hc hu₂.1 h2c).symm)⟩
  refine ⟨⟨hcut, fun y ↦ by rw [hcomp_del y]; omega⟩,
    fun v ↦ ⟨fun hv_all ↦ ?_, fun hveq ↦ hveq ▸ hcomp_del⟩⟩
  by_contra hv_ne
  obtain ⟨cv, hcv, hvc⟩ := EquipartiteSubgraph.mem_verts.mp
    (hAer ▸ Finset.mem_erase.mpr ⟨fun h ↦ hv_ne (Subtype.ext h), Finset.mem_coe.mp v.2⟩)
  by_cases hcv_hit : cv ∈ hitClasses
  · obtain ⟨c', hc'e⟩ : (hitClasses.erase cv).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hcv_hit]; omega
    have hc'f := Finset.mem_filter.mp (Finset.mem_of_mem_erase hc'e)
    obtain ⟨u₀, hu₀⟩ := hc'f.2; rw [Finset.mem_inter, Finset.mem_filter] at hu₀
    let xV : {w : (A : Set V) // w ≠ v} := ⟨xA, Ne.symm hv_ne⟩
    have hne_v : ∀ {a : (A : Set V)}, (a : V) ∈ c' → a ≠ v := fun ha e ↦
      Finset.ne_of_mem_erase hc'e (H.eq_of_mem_classes hc'f.1 hcv ha (congrArg Subtype.val e ▸ hvc))
    set S := Finset.univ.filter fun z : {w : (A : Set V) // w ≠ v} ↦
      (K.induce {w | w ≠ v}).Reachable xV z
    have hle := (Finset.card_le_card (show insert x c' ⊆ S.image (fun z ↦ (z.1 : V)) from
      fun u hu ↦ by
        rw [Finset.mem_image]; rcases Finset.mem_insert.mp hu with rfl | huc'
        · exact ⟨xV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩, rfl⟩
        · let uA : (A : Set V) := ⟨u, hsub (EquipartiteSubgraph.mem_verts_of_mem hc'f.1 huc')⟩
          obtain ⟨w, hw⟩ := reachable_in_class_compl hq hG hsub hc'f.1
            (u := ⟨u₀, hsub hu₀.2.1⟩) (v := uA) hu₀.1 huc'
          have hstep : (K.induce {w | w ≠ v}).Adj xV ⟨⟨u₀, hsub hu₀.2.1⟩, hne_v hu₀.1⟩ :=
            ⟨fun h ↦ hxNotH ((show x = u₀ from congrArg Subtype.val h) ▸ hu₀.2.1), hu₀.2.2⟩
          exact ⟨⟨uA, hne_v huc'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.reachable.trans
            ⟨w.induce {z | z ≠ v} fun z hz hzv ↦ hne_v (hw z hz) hzv⟩⟩, rfl⟩)).trans
      Finset.card_image_le
    have hqeq : S.card = q := by
      simpa only [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using hv_all xV
    rw [card_insert_of_notMem (fun h ↦ hxNotH (EquipartiteSubgraph.mem_verts_of_mem hc'f.1 h)),
      H.card_mem c' hc'f.1, hqeq] at hle; omega
  · obtain ⟨y0, hy0⟩ : (cv.erase v.1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hvc, H.card_mem cv hcv]; omega
    let yV : {w : (A : Set V) // w ≠ v} :=
      ⟨⟨y0, hsub (EquipartiteSubgraph.mem_verts_of_mem hcv (Finset.mem_of_mem_erase hy0))⟩,
        fun h ↦ Finset.ne_of_mem_erase hy0 (congrArg Subtype.val h)⟩
    have hwalk_cv : ∀ {a b : {w : (A : Set V) // w ≠ v}},
        (K.induce {w | w ≠ v}).Walk a b → (a.1 : V) ∈ cv → (b.1 : V) ∈ cv := fun w ha ↦ by
      induction w with
      | nil => exact ha
      | @cons a b _ hab _ ih =>
        apply ih; by_cases hbx : (b.1 : V) = x
        · exact (hcv_hit (Finset.mem_filter.mpr ⟨hcv, ⟨a.1.1, Finset.mem_inter.mpr
            ⟨ha, Finset.mem_filter.mpr ⟨EquipartiteSubgraph.mem_verts_of_mem hcv ha,
              fun h ↦ hab.2 (hbx.symm ▸ h.symm : G.Adj a.1.1 b.1.1)⟩⟩⟩⟩)).elim
        · obtain ⟨cb, hcb, hbc⟩ := EquipartiteSubgraph.mem_verts.mp
            (hAer ▸ Finset.mem_erase.mpr ⟨hbx, Finset.mem_coe.mp b.1.2⟩)
          by_contra hn
          exact hab.2 (H.adj_of_ne cv hcv cb hcb (fun h ↦ hn (h ▸ hbc)) a.1.1 ha b.1.1 hbc)
    set S := Finset.univ.filter fun z : {w : (A : Set V) // w ≠ v} ↦
      (K.induce {w | w ≠ v}).Reachable yV z
    have hle := Finset.card_le_card (show S.image (fun z ↦ (z.1 : V)) ⊆ cv.erase v.1 from
      fun u hu ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨w⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_erase.mpr ⟨fun h ↦ z.2 (Subtype.ext h),
          hwalk_cv w (Finset.mem_of_mem_erase hy0)⟩)
    have hqeq : S.card = q := by
      simpa only [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using hv_all yV
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h)), hqeq,
      Finset.card_erase_of_mem hvc, H.card_mem cv hcv] at hle; omega

private lemma obs_partite_3_search_plus_caseB [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q))
    {A : Finset V} {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A) {x : V} (hxA : x ∈ A)
    (hxNotH : x ∉ H.verts) (hAer : A.erase x = H.verts) {c₀ : Finset V}
    (hc₀_eq : H.classes.filter (fun c ↦ (c ∩ H.verts.filter (fun u ↦ ¬ G.Adj x u)).Nonempty) =
      {c₀}) :
    let K := (G.induce (A : Set V))ᶜ; let xA : (A : Set V) := ⟨x, hxA⟩
    ¬ K.IsCutVertex xA ∧ (∀ C : K.ConnectedComponent,
      Nat.card {w : (A : Set V) // K.connectedComponentMk w = C} = q + 1 ↔
        C = K.connectedComponentMk xA) ∧
    ∃ H' : G.EquipartiteSubgraph p q, H' ≠ H ∧ H'.verts ⊆ A := by
  classical
  set K := (G.induce (A : Set V))ᶜ; set xA : (A : Set V) := ⟨x, hxA⟩
  have hx_not : ∀ {c}, c ∈ H.classes → x ∉ c := fun hc h ↦
    hxNotH (EquipartiteSubgraph.mem_verts_of_mem hc h)
  have hmemA : ∀ {c u}, c ∈ H.classes → u ∈ c → u ∈ A := fun hc hu ↦
    hsub (EquipartiteSubgraph.mem_verts_of_mem hc hu)
  have hc₀_hit := mem_filter.mp (hc₀_eq ▸ mem_singleton_self c₀)
  have hc₀ := hc₀_hit.1; obtain ⟨u₀, hu₀⟩ := hc₀_hit.2; rw [mem_inter, mem_filter] at hu₀
  let col : ↥(A : Set V) → Finset V := fun w ↦ if hw : (w : V) = x then c₀ else
    (EquipartiteSubgraph.mem_verts.mp
      (hAer ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_coe.mp w.2⟩)).choose
  have hcol_x : col xA = c₀ := by simp [col, xA]
  have hcol_spec : ∀ w : (A : Set V), col w ∈ H.classes ∧ ((w : V) = x ∨ (w : V) ∈ col w) := fun w ↦
    by dsimp only [col]; split_ifs with hw
       · exact ⟨hc₀, Or.inl hw⟩
       · exact ((EquipartiteSubgraph.mem_verts.mp
           (hAer ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_coe.mp w.2⟩)).choose_spec).imp id Or.inr
  have hcol_eq : ∀ {w : (A : Set V)} {c : Finset V}, c ∈ H.classes → (w : V) ∈ c → col w = c :=
    fun hc hwc ↦ (hcol_spec _).2.elim (fun hwx ↦ (hx_not hc (hwx ▸ hwc)).elim)
      (fun hwm ↦ H.eq_of_mem_classes (hcol_spec _).1 hc hwm hwc)
  have hadj_x : ∀ c ∈ H.classes.erase c₀, ∀ w ∈ c, G.Adj x w := fun c hce w hw ↦ by
    by_contra hna; exact Finset.ne_of_mem_erase hce (Finset.mem_singleton.mp (hc₀_eq ▸
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hce, ⟨w, Finset.mem_inter.mpr ⟨hw,
        Finset.mem_filter.mpr
          ⟨EquipartiteSubgraph.mem_verts_of_mem (Finset.mem_of_mem_erase hce) hw, hna⟩⟩⟩⟩))
  have hcol_adj : ∀ a b : (A : Set V), K.Adj a b → col a = col b := fun a b hab ↦ by
    have hmc : ∀ {u : (A : Set V)}, (u : V) ≠ x → ¬ G.Adj x u.1 → col u = c₀ := fun hux hna ↦ by
      by_contra hne; exact hna (hadj_x _ (Finset.mem_erase.mpr ⟨hne, (hcol_spec _).1⟩) _
        ((hcol_spec _).2.resolve_left hux))
    by_cases hax : (a : V) = x
    · rw [show a = xA from Subtype.ext hax, hcol_x,
        hmc (fun h ↦ hab.1 (Subtype.ext (hax.trans h.symm)))
          (fun h ↦ hab.2 (show G.Adj a.1 b.1 from hax.symm ▸ h))]
    · by_cases hbx : (b : V) = x
      · rw [show b = xA from Subtype.ext hbx, hcol_x,
          hmc hax (fun h ↦ hab.2 (show G.Adj a.1 b.1 from hbx.symm ▸ h.symm))]
      · by_contra hne; exact hab.2 (H.adj_of_ne _ (hcol_spec a).1 _ (hcol_spec b).1 hne
          a.1 ((hcol_spec a).2.resolve_left hax) b.1 ((hcol_spec b).2.resolve_left hbx))
  have hreach_iff : ∀ a b : (A : Set V), K.Reachable a b ↔ col a = col b := fun a b ↦ by
    refine ⟨fun ⟨w⟩ ↦ by induction w with
        | nil => rfl
        | cons hab p ih => exact (hcol_adj _ _ hab).trans (ih ⟨p⟩), fun hEq ↦ ?_⟩
    have hrx : ∀ z : (A : Set V), col z = c₀ → K.Reachable xA z := fun z hz ↦
      (hcol_spec z).2.elim (fun hzx ↦ (Subtype.ext hzx.symm : xA = z) ▸ Reachable.refl xA) fun hzc ↦
        (Adj.reachable (show K.Adj xA ⟨u₀, hsub hu₀.2.1⟩ from
          ⟨fun h ↦ hxNotH ((show x = u₀ from congrArg Subtype.val h) ▸ hu₀.2.1), hu₀.2.2⟩)).trans
          (let ⟨w, _⟩ := reachable_in_class_compl hq hG hsub hc₀
            (u := ⟨u₀, hsub hu₀.2.1⟩) (v := z) hu₀.1 (hz ▸ hzc); ⟨w⟩)
    by_cases ha0 : col a = c₀
    · exact (hrx a ha0).symm.trans (hrx b (hEq ▸ ha0))
    · obtain ⟨w, _⟩ := reachable_in_class_compl hq hG hsub (hcol_spec a).1
        ((hcol_spec a).2.resolve_left fun h ↦ ha0 (by rw [show a = xA from Subtype.ext h, hcol_x]))
        (hEq ▸ (hcol_spec b).2.resolve_left
          fun h ↦ ha0 (by rw [hEq, show b = xA from Subtype.ext h, hcol_x]))
      exact ⟨w⟩
  have hnot_cut : ¬ K.IsCutVertex xA := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]; rintro ⟨a, b, hax, hbx, hab, hall⟩
    obtain ⟨w, hw⟩ := reachable_in_class_compl hq hG hsub (hcol_spec a).1
      ((hcol_spec a).2.resolve_left fun h ↦ hax (Subtype.ext h))
      ((hreach_iff a b).mp hab ▸ (hcol_spec b).2.resolve_left fun h ↦ hbx (Subtype.ext h))
    exact hx_not (hcol_spec a).1 (hw xA (hall w))
  have hcomp_card : ∀ C : K.ConnectedComponent,
      Nat.card {w : (A : Set V) // K.connectedComponentMk w = C} = q + 1 ↔
        C = K.connectedComponentMk xA := fun C ↦ by
    induction C using ConnectedComponent.ind with
    | _ w₀ =>
      by_cases h0 : col w₀ = c₀
      · rw [ConnectedComponent.eq.mpr ((hreach_iff w₀ xA).mpr (h0.trans hcol_x.symm)),
          card_sub_eq_finset (Finset.insert_subset hxA fun _ ↦ hmemA hc₀) (fun w ↦ by
            rw [ConnectedComponent.eq, hreach_iff, hcol_x, Finset.mem_insert]
            exact ⟨fun h ↦ (hcol_spec w).2.imp id (fun hm ↦ h ▸ hm), fun h ↦ h.elim
              (fun hx ↦ by rw [show w = xA from Subtype.ext hx, hcol_x]) (hcol_eq hc₀)⟩),
          Finset.card_insert_of_notMem (hx_not hc₀), H.card_mem c₀ hc₀]
        exact iff_of_true rfl rfl
      · have hCne : K.connectedComponentMk w₀ ≠ K.connectedComponentMk xA := fun h ↦
          h0 (((hreach_iff w₀ xA).mp (ConnectedComponent.eq.mp h)).trans hcol_x)
        rw [card_sub_eq_finset (fun _ ↦ hmemA (hcol_spec w₀).1) (fun w ↦ by
            rw [ConnectedComponent.eq, hreach_iff]
            exact ⟨fun h ↦ h ▸ (hcol_spec w).2.resolve_left (fun hwx ↦
              h0 (h.symm.trans (by rw [show w = xA from Subtype.ext hwx, hcol_x]))),
              hcol_eq (hcol_spec w₀).1⟩), H.card_mem _ (hcol_spec w₀).1]
        exact ⟨fun h ↦ by omega, fun h ↦ (hCne h).elim⟩
  let c₀' : Finset V := insert x (c₀.erase u₀)
  let H' : G.EquipartiteSubgraph p q :=
    mkEquipartiteSubgraph (insert c₀' (H.classes.erase c₀)) H.two_le H.one_le
      (by rw [Finset.card_insert_of_notMem (fun hm ↦ hx_not (Finset.mem_of_mem_erase hm)
            (Finset.mem_insert_self x _)), Finset.card_erase_of_mem hc₀, H.card_classes]
          have := H.two_le; omega)
      (fun c hc ↦ (Finset.mem_insert.mp hc).elim (fun h ↦ by
        rw [h, Finset.card_insert_of_notMem (fun h' ↦ hx_not hc₀ (Finset.mem_of_mem_erase h')),
          Finset.card_erase_of_mem hu₀.1, H.card_mem c₀ hc₀]; omega)
        (fun hc' ↦ H.card_mem c (Finset.mem_of_mem_erase hc')))
      (fun c₁ hc₁ c₂ hc₂ h12 a ha b hb ↦ by
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
        · exact (h12 rfl).elim
        · exact (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hadj_x c₂ hc₂' b hb) fun ha' ↦
            H.adj_of_ne c₀ hc₀ c₂ (Finset.mem_of_mem_erase hc₂') (Finset.ne_of_mem_erase hc₂').symm
              a (Finset.mem_of_mem_erase ha') b hb
        · exact (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ (hadj_x c₁ hc₁' a ha).symm) fun hb' ↦
            H.adj_of_ne c₁ (Finset.mem_of_mem_erase hc₁') c₀ hc₀ (Finset.ne_of_mem_erase hc₁')
              a ha b (Finset.mem_of_mem_erase hb')
        · exact H.adj_of_ne c₁ (Finset.mem_of_mem_erase hc₁') c₂ (Finset.mem_of_mem_erase hc₂')
            h12 a ha b hb)
  refine ⟨hnot_cut, hcomp_card, H', fun e ↦ hxNotH (e ▸ EquipartiteSubgraph.mem_verts_of_mem
    (Finset.mem_insert_self c₀' _) (Finset.mem_insert_self x _)), fun w hw ↦ ?_⟩
  obtain ⟨c, hc, hwc⟩ := EquipartiteSubgraph.mem_verts.mp hw
  exact (Finset.mem_insert.mp hc).elim
    (fun h ↦ (Finset.mem_insert.mp (h ▸ hwc : w ∈ c₀')).elim
      (fun h' ↦ h' ▸ hxA) fun h' ↦ hmemA hc₀ (Finset.mem_of_mem_erase h'))
    (fun hc' ↦ hmemA (Finset.mem_of_mem_erase hc') hwc)

/-- **Repaired Observation `obs:partite-3-search-plus` (`running.tex:245-247`)**: for `3 ≤ q`,
`A.card = p * q + 1`, `H.verts ⊆ A`, and `x ∈ A \ H.verts`, `xA := ⟨x, hxA⟩` is never isolated in
`K := (G.induce A)ᶜ`, and either (1) `xA` is a nontrivial cut vertex of `K` and the unique `v : A`
whose removal leaves every component of size `q`, or (2) `xA` is not a cut vertex, its component is
the unique component of size `q + 1`, and some `H' ≠ H` satisfies `H'.verts ⊆ A`. -/
theorem obs_partite_3_search_plus_repaired [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q))
    {A : Finset V} (hA : A.card = p * q + 1) {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A)
    {x : V} (hx : x ∈ A \ H.verts) :
    let K := (G.induce (A : Set V))ᶜ
    let xA : (A : Set V) := ⟨x, (Finset.mem_sdiff.mp hx).1⟩
    ¬ K.IsIsolated xA ∧
    ((IsNontrivialCutVertex K xA ∧ ∀ v : (A : Set V), (∀ y : {w : (A : Set V) // w ≠ v},
        Nat.card {z : {w : (A : Set V) // w ≠ v} // (K.induce {w | w ≠ v}).Reachable y z} = q) ↔
        v = xA) ∨
      (¬ K.IsCutVertex xA ∧ (∀ C : K.ConnectedComponent,
        Nat.card {w : (A : Set V) // K.connectedComponentMk w = C} = q + 1 ↔
          C = K.connectedComponentMk xA) ∧
        ∃ H' : G.EquipartiteSubgraph p q, H' ≠ H ∧ H'.verts ⊆ A)) := by
  classical
  have hxA := (Finset.mem_sdiff.mp hx).1; have hxNotH := (Finset.mem_sdiff.mp hx).2
  have hAer := erase_eq_verts_of_card_succ hA hsub hx
  set K := (G.induce (A : Set V))ᶜ; set xA : (A : Set V) := ⟨x, hxA⟩
  set NK := H.verts.filter fun u ↦ ¬ G.Adj x u
  have hNK_ne : NK.Nonempty := Finset.card_pos.mp (by
    have hge : q - 1 ≤ NK.card := card_nonadj_in_kpq_ge hG H x; omega)
  let iso : K.induce {w | w ≠ xA} ≃g (G.induce (A.erase x : Set V))ᶜ :=
    { toFun := fun u ↦ ⟨u.1.1, Finset.mem_erase.mpr ⟨fun h ↦ u.2 (Subtype.ext h), u.1.2⟩⟩
      invFun := fun u ↦ ⟨⟨u.1, Finset.mem_of_mem_erase u.2⟩,
        fun h ↦ Finset.ne_of_mem_erase u.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ by
        simp only [K, comap_adj, compl_adj, Equiv.coe_fn_mk, Function.Embedding.subtype_apply,
          ne_eq, Subtype.ext_iff] }
  have hreach_del : ∀ u v : {w : (A : Set V) // w ≠ xA},
      (K.induce {w | w ≠ xA}).Reachable u v ↔ ∃ c ∈ H.classes, (u.1 : V) ∈ c ∧ (v.1 : V) ∈ c :=
    fun _ _ ↦ iso.reachable_iff.symm.trans
      (obs_partite_3_search_reachable_iff hq hG (by rw [hAer, H.card_verts]) (by rw [hAer]) _ _)
  have hcomp_del : ∀ y : {w : (A : Set V) // w ≠ xA},
      Nat.card {z : {w : (A : Set V) // w ≠ xA} // (K.induce {w | w ≠ xA}).Reachable y z} = q :=
    fun y ↦ by
    obtain ⟨cy, hcy, hy_cy⟩ := EquipartiteSubgraph.mem_verts.mp
      (hAer ▸ Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), Finset.mem_coe.mp y.1.2⟩)
    let e : {z : {w : (A : Set V) // w ≠ xA} // (K.induce {w | w ≠ xA}).Reachable y z} ≃
        {z : (A.erase x : Set V) // (G.induce (A.erase x : Set V))ᶜ.Reachable (iso y) z} :=
      iso.toEquiv.subtypeEquiv fun _ ↦ iso.reachable_iff.symm
    rw [Nat.card_congr e, card_sub_eq_finset
      (hAer.symm ▸ fun _ h ↦ EquipartiteSubgraph.mem_verts_of_mem hcy h) (fun w ↦ by
        rw [obs_partite_3_search_reachable_iff hq hG (by rw [hAer, H.card_verts]) (by rw [hAer])]
        exact ⟨fun ⟨c, hc, hyc, hwc⟩ ↦ H.eq_of_mem_classes hc hcy hyc hy_cy ▸ hwc,
          fun hwc ↦ ⟨cy, hcy, hy_cy, hwc⟩⟩), H.card_mem cy hcy]
  set hitClasses := H.classes.filter fun c ↦ (c ∩ NK).Nonempty
  have hhit_pos : 1 ≤ hitClasses.card := Finset.one_le_card.mpr (by
    obtain ⟨u, hu⟩ := hNK_ne
    obtain ⟨c, hc, huc⟩ := EquipartiteSubgraph.mem_verts.mp (Finset.mem_filter.mp hu).1
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, ⟨u, Finset.mem_inter.mpr ⟨huc, hu⟩⟩⟩⟩)
  refine ⟨fun hiso ↦ by
    obtain ⟨u, hu⟩ := hNK_ne; rw [Finset.mem_filter] at hu
    exact hiso ⟨u, hsub hu.1⟩ ⟨fun h ↦ hxNotH ((show x = u from congrArg Subtype.val h) ▸ hu.1),
      hu.2⟩, ?_⟩
  by_cases hhit2 : 2 ≤ hitClasses.card
  · exact Or.inl (obs_partite_3_search_plus_caseA hq hG hsub hxA hxNotH hAer
      hreach_del hcomp_del hhit2)
  · obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp (by omega : hitClasses.card = 1)
    exact Or.inr (obs_partite_3_search_plus_caseB hq hG hsub hxA hxNotH hAer hc₀_eq)

/-- **Sharp repair of `obs:partite-3-search-plus` under uniqueness**: when `H` is the unique
`K^p_q` subgraph of `G` contained in `A`, `x ∈ A \ H.verts` is a nontrivial cut vertex of
`(G.induce A)ᶜ` and is the unique `v : A` whose removal leaves every component of size `q`. -/
theorem obs_partite_3_search_plus_of_unique [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p q : ℕ} (hq : 3 ≤ q) (hG : IsBoundedGraph G ((p - 1) * q))
    {A : Finset V} (hA : A.card = p * q + 1) {H : G.EquipartiteSubgraph p q} (hsub : H.verts ⊆ A)
    (huniq : ∀ H' : G.EquipartiteSubgraph p q, H'.verts ⊆ A → H' = H)
    {x : V} (hx : x ∈ A \ H.verts) :
    let K := (G.induce (A : Set V))ᶜ; let xA : (A : Set V) := ⟨x, (Finset.mem_sdiff.mp hx).1⟩
    IsNontrivialCutVertex K xA ∧ ∀ v : (A : Set V), (∀ y : {w : (A : Set V) // w ≠ v},
      Nat.card {z : {w : (A : Set V) // w ≠ v} // (K.induce {w | w ≠ v}).Reachable y z} = q) ↔
      v = xA :=
  (obs_partite_3_search_plus_repaired hq hG hA hsub hx).2.elim id
    fun ⟨_, _, H', hne, hsub'⟩ ↦ (hne (huniq H' hsub')).elim

/-- Counterexample graph on `Fin 10` (`p = 3, q = 3, t = 6`): `K^3_3` on `{0..8}` plus extra vertex
`9` adjacent to `{0..5}`, disproving `obs:partite-3-search-plus` (`running.tex:246`). -/
def counterexampleGraph : SimpleGraph (Fin 10) where
  Adj u v := (u.val < 9 ∧ v.val < 9 ∧ u.val / 3 ≠ v.val / 3) ∨
    (u.val = 9 ∧ v.val < 6) ∨ (v.val = 9 ∧ u.val < 6)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b, c⟩ ↦ Or.inl ⟨b, a, c.symm⟩) fun h ↦ Or.inr h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

/-- Decidable adjacency for `counterexampleGraph`. -/
instance instDecidableRelCounterexampleGraph : DecidableRel counterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 9 ∧ v.val < 9 ∧ u.val / 3 ≠ v.val / 3) ∨
    (u.val = 9 ∧ v.val < 6) ∨ (v.val = 9 ∧ u.val < 6)))

/-- The `K^3_3` subgraph on `{0..8}` inside `counterexampleGraph`. -/
def counterexampleH : counterexampleGraph.EquipartiteSubgraph 3 3 :=
  mkEquipartiteSubgraph {({0, 1, 2} : Finset (Fin 10)), {3, 4, 5}, {6, 7, 8}}
    (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

private lemma counterexampleH_classes :
    counterexampleH.classes = {({0, 1, 2} : Finset (Fin 10)), {3, 4, 5}, {6, 7, 8}} := rfl

private lemma nine_notMem_of_classes {G : SimpleGraph (Fin 10)} {H : G.EquipartiteSubgraph 3 3}
    (h : H.classes = {({0, 1, 2} : Finset (Fin 10)), {3, 4, 5}, {6, 7, 8}}) :
    (9 : Fin 10) ∉ H.verts := by rw [EquipartiteSubgraph.mem_verts, h]; decide

/-- **Counterexample to `obs:partite-3-search-plus` (`running.tex:246`)**: `counterexampleGraph`
on `Fin 10` is `6`-bounded (`p = 3, q = 3`), has every vertex of degree `≥ 1`, contains
`counterexampleH` with `9 ∉ counterexampleH.verts`, yet `⟨9, trivial⟩` is neither isolated nor a
cut vertex of `(counterexampleGraph.induce Set.univ)ᶜ`. -/
theorem obs_partite_3_search_plus_counterexample :
    IsBoundedGraph counterexampleGraph 6 ∧ (∀ v : Fin 10, 1 ≤ counterexampleGraph.degree v) ∧
    counterexampleH.verts ⊆ (Finset.univ : Finset (Fin 10)) ∧ (9 : Fin 10) ∉ counterexampleH.verts ∧
    ¬ (counterexampleGraph.induce (Set.univ : Set (Fin 10)))ᶜ.IsIsolated ⟨9, trivial⟩ ∧
    ¬ (counterexampleGraph.induce (Set.univ : Set (Fin 10)))ᶜ.IsCutVertex ⟨9, trivial⟩ := by
  refine ⟨by rw [isBoundedGraph_iff]; decide, by decide, Finset.subset_univ _,
    nine_notMem_of_classes counterexampleH_classes, fun hiso ↦ hiso ⟨6, trivial⟩ (by decide), ?_⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support]; rintro ⟨u, w, hu9, hw9, ⟨p⟩, hall⟩
  let blk : Fin 10 → Fin 3 := fun z ↦ if z.val < 3 then 0 else if z.val < 6 then 1 else 2
  have hbw : ∀ {a b : (Set.univ : Set (Fin 10))},
      (counterexampleGraph.induce Set.univ)ᶜ.Walk a b → blk a.1 = blk b.1 := fun q ↦ by
    have hs : ∀ a b : Fin 10, a ≠ b → ¬ counterexampleGraph.Adj a b → blk a = blk b := by decide
    induction q with
    | nil => rfl
    | cons hab _ ih => exact (hs _ _ (fun h ↦ hab.1 (Subtype.ext h)) hab.2).trans ih
  by_cases huw : u = w
  · subst huw; have h := hall Walk.nil; simp at h; exact hu9 h.symm
  · have hadj : ∀ a b : Fin 10, a ≠ 9 → b ≠ 9 → a ≠ b → blk a = blk b →
        ¬ counterexampleGraph.Adj a b := by decide
    have h := hall (Walk.cons ⟨huw, hadj u.1 w.1 (fun h ↦ hu9 (Subtype.ext h))
      (fun h ↦ hw9 (Subtype.ext h)) (fun h ↦ huw (Subtype.ext h)) (hbw p)⟩ Walk.nil)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> [exact hu9 h.symm; exact hw9 h.symm]

/-- Second `Fin 10` counterexample (`p = 3, q = 3, t = 6`): `K^3_3` on `{0..8}` plus vertex `9`
adjacent to `{1, 2, 4, 5, 6, 7, 8}` (missing only `0` and `3`). Here `counterexampleUniqueH` is
the unique `K^3_3`, yet both `9` and `0` are nontrivial cut vertices of the complement. -/
def counterexampleUniqueGraph : SimpleGraph (Fin 10) where
  Adj u v := (u.val < 9 ∧ v.val < 9 ∧ u.val / 3 ≠ v.val / 3) ∨
    (u.val = 9 ∧ v.val < 9 ∧ v.val ≠ 0 ∧ v.val ≠ 3) ∨
    (v.val = 9 ∧ u.val < 9 ∧ u.val ≠ 0 ∧ u.val ≠ 3)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b, c⟩ ↦ Or.inl ⟨b, a, c.symm⟩) fun h ↦ Or.inr h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩

/-- Decidable adjacency for `counterexampleUniqueGraph`. -/
instance instDecidableRelCounterexampleUniqueGraph : DecidableRel counterexampleUniqueGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < 9 ∧ v.val < 9 ∧ u.val / 3 ≠ v.val / 3) ∨
    (u.val = 9 ∧ v.val < 9 ∧ v.val ≠ 0 ∧ v.val ≠ 3) ∨
    (v.val = 9 ∧ u.val < 9 ∧ u.val ≠ 0 ∧ u.val ≠ 3)))

/-- The unique `K^3_3` subgraph on `{0..8}` inside `counterexampleUniqueGraph`. -/
def counterexampleUniqueH : counterexampleUniqueGraph.EquipartiteSubgraph 3 3 :=
  mkEquipartiteSubgraph {({0, 1, 2} : Finset (Fin 10)), {3, 4, 5}, {6, 7, 8}}
    (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

private lemma counterexampleUniqueH_classes :
    counterexampleUniqueH.classes = {({0, 1, 2} : Finset (Fin 10)), {3, 4, 5}, {6, 7, 8}} := rfl

/-- Even when `H` is the unique `K^p_q` subgraph in `A`, `x ∈ A \ H.verts` need not be the unique
nontrivial cut vertex of `(G.induce A)ᶜ`: in `counterexampleUniqueGraph`, both `⟨9, trivial⟩` and
`⟨0, trivial⟩` are nontrivial cut vertices. -/
theorem obs_partite_3_search_plus_not_unique_cut_vertex :
    IsBoundedGraph counterexampleUniqueGraph 6 ∧
    (∀ v : Fin 10, 1 ≤ counterexampleUniqueGraph.degree v) ∧
    (∀ H' : counterexampleUniqueGraph.EquipartiteSubgraph 3 3, H' = counterexampleUniqueH) ∧
    (9 : Fin 10) ∉ counterexampleUniqueH.verts ∧
    IsNontrivialCutVertex (counterexampleUniqueGraph.induce (Set.univ : Set (Fin 10)))ᶜ
      ⟨9, trivial⟩ ∧
    IsNontrivialCutVertex (counterexampleUniqueGraph.induce (Set.univ : Set (Fin 10)))ᶜ
      ⟨0, trivial⟩ := by
  have huniq : ∀ H' : counterexampleUniqueGraph.EquipartiteSubgraph 3 3,
      H' = counterexampleUniqueH := fun H' ↦ by
    have hindep : ∀ s : Finset (Fin 10), s.card = 3 → s ⊆ H'.verts →
        (∀ a ∈ s, ∀ b ∈ s, ¬ counterexampleUniqueGraph.Adj a b) → s ∈ H'.classes := fun s hsc hsub
        hind ↦ by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨c, hc, hac⟩ := EquipartiteSubgraph.mem_verts.mp (hsub ha)
      exact (Finset.eq_of_subset_of_card_le (fun b hb ↦ by
        obtain ⟨cb, hcb, hbc⟩ := EquipartiteSubgraph.mem_verts.mp (hsub hb); by_contra hn
        exact hind a ha b hb (H'.adj_of_ne c hc cb hcb (fun h ↦ hn (h ▸ hbc)) a hac b hbc))
        (by rw [H'.card_mem c hc, hsc])) ▸ hc
    have hnot9 : (9 : Fin 10) ∉ H'.verts := fun h9 ↦ by
      obtain ⟨c9, hc9, h9c⟩ := EquipartiteSubgraph.mem_verts.mp h9
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          H'.card_verts] : (Finset.univ \ H'.verts).card = 1)
      have hcontra : ∀ (s : Finset (Fin 10)) (v : Fin 10), z ∉ s →
          (s.card = 3 ∧ (∀ a ∈ s, ∀ b ∈ s, ¬ counterexampleUniqueGraph.Adj a b) ∧
            (9 : Fin 10) ∉ s ∧ v ∈ s ∧ ¬ counterexampleUniqueGraph.Adj 9 v) → False :=
        fun s v hzs ⟨hsc, hind, h9s, hv, hna⟩ ↦ hna (H'.adj_of_ne c9 hc9 s
          (hindep s hsc (fun u hu ↦ by by_contra huN; exact hzs ((Finset.mem_singleton.mp
            (hz ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huN⟩)) ▸ hu)) hind)
          (fun h ↦ h9s (h ▸ h9c)) 9 h9c v hv)
      exact if hz0 : z ∈ ({0, 1, 2} : Finset (Fin 10)) then
        hcontra {3, 4, 5} 3 (Finset.disjoint_left.mp
          (by decide : Disjoint ({0, 1, 2} : Finset (Fin 10)) {3, 4, 5}) hz0) (by decide)
        else hcontra {0, 1, 2} 0 hz0 (by decide)
    have hverts : H'.verts = Finset.univ.erase 9 := Finset.eq_of_subset_of_card_le
      (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnot9 (h ▸ hu), Finset.mem_univ u⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        H'.card_verts])
    exact EquipartiteSubgraph.ext (Finset.eq_of_subset_of_card_le (fun c hc ↦ by
      rw [counterexampleUniqueH_classes] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;>
        exact hindep _ (by decide) (by rw [hverts]; decide) (by decide))
      (by rw [H'.card_classes, counterexampleUniqueH.card_classes])).symm
  let KU := (counterexampleUniqueGraph.induce (Set.univ : Set (Fin 10)))ᶜ
  have hnt : ∀ (cut a b : Fin 10) (trap : Finset (Fin 10)),
      (a ≠ cut ∧ b ≠ cut ∧ a ∈ trap ∧ b ∉ trap ∧ ¬ counterexampleUniqueGraph.Adj a cut ∧
        ¬ counterexampleUniqueGraph.Adj cut b ∧
        (∀ u v : Fin 10, u ∈ trap → u ≠ v → ¬ counterexampleUniqueGraph.Adj u v →
          v = cut ∨ v ∈ trap) ∧
        (∀ u : Fin 10, u ≠ cut → ∃ v : Fin 10, v ≠ cut ∧ v ≠ u ∧
          ¬ counterexampleUniqueGraph.Adj u v)) →
      IsNontrivialCutVertex KU ⟨cut, trivial⟩ :=
    fun cut a b trap ⟨hac, hbc, ha, hb, h1, h2, hstep, hex⟩ ↦ by
    rw [isNontrivialCutVertex_iff]; refine ⟨?_, fun y ↦ ?_⟩
    · rw [isCutVertex_iff_exists_forall_walk_mem_support]
      refine ⟨⟨a, trivial⟩, ⟨b, trivial⟩, fun h ↦ hac (congrArg Subtype.val h),
        fun h ↦ hbc (congrArg Subtype.val h),
        ((show KU.Adj ⟨a, trivial⟩ ⟨cut, trivial⟩ from
            ⟨fun h ↦ hac (congrArg Subtype.val h), h1⟩).reachable).trans
          ((show KU.Adj ⟨cut, trivial⟩ ⟨b, trivial⟩ from
            ⟨fun h ↦ hbc (congrArg Subtype.val h).symm, h2⟩).reachable), fun p ↦ ?_⟩
      suffices ∀ {x y : (Set.univ : Set (Fin 10))} (q : KU.Walk x y), x.1 ∈ trap → y.1 ∉ trap →
          (⟨cut, trivial⟩ : (Set.univ : Set (Fin 10))) ∈ q.support from this p ha hb
      intro x y q hx hy; induction q with
      | nil => exact (hy hx).elim
      | @cons u v z huv q' ih =>
        rw [Walk.support_cons, List.mem_cons]
        exact (hstep u.1 v.1 hx (fun h ↦ huv.1 (Subtype.ext h)) huv.2).elim
          (fun hvc ↦ Or.inr ((Subtype.ext hvc : v = ⟨cut, trivial⟩) ▸ q'.start_mem_support))
          (fun hvt ↦ Or.inr (ih hvt hy))
    · obtain ⟨v, hvc, hvu, hna⟩ := hex y.1.1 (fun h ↦ y.2 (Subtype.ext h))
      exact ⟨⟨⟨v, trivial⟩, fun h ↦ hvc (congrArg Subtype.val h)⟩,
        fun h ↦ hvu (congrArg (fun t ↦ t.1.1) h),
        Adj.reachable ⟨fun h ↦ hvu (congrArg Subtype.val h).symm, hna⟩⟩
  refine ⟨by rw [isBoundedGraph_iff]; decide, by decide, huniq,
    nine_notMem_of_classes counterexampleUniqueH_classes,
    hnt 9 0 3 {0, 1, 2} (by decide), hnt 0 1 9 {1, 2} (by decide)⟩

/-- **Observation for `K^p_2` on `2p` vertices (`running.tex:255-257`)**: if `A.card = 2 * p` and
`H : G.EquipartiteSubgraph p 2` satisfies `H.verts ⊆ A`, then every vertex of `(G.induce A)ᶜ` has
degree at most `1` (the complement of `G[A]` is a possibly empty matching). -/
theorem obs_kpt_complement_matching [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} {A : Finset V} (hA : A.card = 2 * p) {H : G.EquipartiteSubgraph p 2}
    (hsub : H.verts ⊆ A) (u : (A : Set V)) : ((G.induce (A : Set V))ᶜ).degree u ≤ 1 := by
  have hAeq := Finset.eq_of_subset_of_card_le hsub (by rw [H.card_verts, hA, mul_comm])
  obtain ⟨c, hc, huc⟩ := EquipartiteSubgraph.mem_verts.mp (by rw [hAeq]; exact u.2)
  rw [← card_neighborFinset_eq_degree]
  have hle := Finset.card_le_card (show ((G.induce (A : Set V))ᶜ.neighborFinset u).image
      Subtype.val ⊆ c.erase u.1 from fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; rw [mem_neighborFinset] at hv
    obtain ⟨cv, hcv, hvc⟩ := EquipartiteSubgraph.mem_verts.mp (by rw [hAeq]; exact v.2)
    have hce : c = cv := by by_contra hne; exact hv.2 (H.adj_of_ne c hc cv hcv hne u.1 huc v.1 hvc)
    exact Finset.mem_erase.mpr ⟨fun h ↦ hv.1 (Subtype.ext h.symm), hce ▸ hvc⟩)
  rwa [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem huc, H.card_mem c hc] at hle

/-- **Observation for `K^p_2` on `2p + 1` vertices (`running.tex:259-261`)**: for `3 ≤ p`,
`IsBoundedGraph G (2 * p - 2)`, `A.card = 2 * p + 1`, and `H : G.EquipartiteSubgraph p 2` with
`H.verts ⊆ A`, the set `S` of vertices `v ∈ A` for which `(G[A \ {v}])ᶜ` has maximum degree `≤ 1`
contains `x ∈ A \ H.verts` and satisfies `1 ≤ S.card ≤ 3`. -/
theorem obs_kpt_plus_one_matching_card_le_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p) (hG : IsBoundedGraph G (2 * p - 2))
    {A : Finset V} (hA : A.card = 2 * p + 1) {H : G.EquipartiteSubgraph p 2} (hsub : H.verts ⊆ A)
    {x : V} (hx : x ∈ A \ H.verts) :
    let S := A.filter fun v ↦
      ∀ u : (A.erase v : Set V), ((G.induce (A.erase v : Set V))ᶜ).degree u ≤ 1
    x ∈ S ∧ 1 ≤ S.card ∧ S.card ≤ 3 := by
  have hxA := (Finset.mem_sdiff.mp hx).1; have hxNotH := (Finset.mem_sdiff.mp hx).2
  have hAer := erase_eq_verts_of_card_succ (by rw [hA, mul_comm]) hsub hx
  have hG' : IsBoundedGraph G ((p - 1) * 2) := by rwa [show 2 * p - 2 = (p - 1) * 2 by omega] at hG
  set S := A.filter fun v ↦
    ∀ u : (A.erase v : Set V), ((G.induce (A.erase v : Set V))ᶜ).degree u ≤ 1
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxA, fun u ↦
    obs_kpt_complement_matching (by rw [hAer, H.card_verts]; ring) (by rw [hAer]) u⟩
  refine ⟨hxS, Finset.card_pos.mpr ⟨x, hxS⟩, ?_⟩
  have hpath : ∀ a b c : V, a ∈ A → b ∈ A → c ∈ A →
      a ≠ b → b ≠ c → a ≠ c → ¬ G.Adj a b → ¬ G.Adj b c → S.card ≤ 3 :=
    fun a b c ha hb hc hab hbc hac hn1 hn2 ↦
    (Finset.card_le_card (t := ({a, b, c} : Finset V)) fun v hv ↦ by
      by_contra hvn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
      obtain ⟨hva, hvb, hvc⟩ := hvn
      have hdeg := (Finset.mem_filter.mp hv).2 ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hvb, hb⟩⟩
      rw [← card_neighborFinset_eq_degree] at hdeg
      let a' : (A.erase v : Set V) := ⟨a, Finset.mem_erase.mpr ⟨Ne.symm hva, ha⟩⟩
      let c' : (A.erase v : Set V) := ⟨c, Finset.mem_erase.mpr ⟨Ne.symm hvc, hc⟩⟩
      have hle := Finset.card_le_card (Finset.insert_subset
        ((mem_neighborFinset _ _ _).mpr ⟨fun h ↦ hab (congrArg Subtype.val h).symm,
          fun h ↦ hn1 h.symm⟩)
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr
          ⟨fun h ↦ hbc (congrArg Subtype.val h), hn2⟩)) :
        ({a', c'} : Finset _) ⊆ (G.induce (A.erase v : Set V))ᶜ.neighborFinset
          ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hvb, hb⟩⟩)
      rw [Finset.card_pair (fun h ↦ hac (congrArg Subtype.val h))] at hle; omega).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  set NK := H.verts.filter fun u ↦ ¬ G.Adj x u
  have hNK_pos : 1 ≤ NK.card := card_nonadj_in_kpq_ge hG' H x
  by_cases hNK2 : 2 ≤ NK.card
  · obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < NK.card)
    rw [Finset.mem_filter] at hu₁ hu₂
    exact hpath u₁ x u₂ (hsub hu₁.1) hxA (hsub hu₂.1) (fun h ↦ hxNotH (h ▸ hu₁.1))
      (fun h ↦ hxNotH (h ▸ hu₂.1)) hu12 (fun h ↦ hu₁.2 h.symm) hu₂.2
  · obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp (by omega : NK.card = 1)
    have hu₁_mem := Finset.mem_filter.mp (hu₁_eq ▸ Finset.mem_singleton_self u₁)
    obtain ⟨c₁, hc₁, hu₁c⟩ := EquipartiteSubgraph.mem_verts.mp hu₁_mem.1
    obtain ⟨w₁, hw₁⟩ : (c₁.erase u₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu₁c, H.card_mem c₁ hc₁]; omega
    have hw1_H := EquipartiteSubgraph.mem_verts_of_mem hc₁ (Finset.mem_of_mem_erase hw₁)
    have hxw1 : G.Adj x w₁ := by
      by_contra hna; exact Finset.ne_of_mem_erase hw₁
        (Finset.mem_singleton.mp (hu₁_eq ▸ Finset.mem_filter.mpr ⟨hw1_H, hna⟩))
    have hnu : ¬ G.Adj u₁ w₁ := fun hadj ↦ (kpq_mem_sdiff_or_of_adj hG' hc₁
      (Finset.mem_of_mem_erase hw₁) hxw1.symm hadj.symm (fun h ↦ hxNotH (h ▸ hu₁_mem.1))).elim
      (fun h ↦ hxNotH (Finset.mem_sdiff.mp h).1) (fun h ↦ (Finset.mem_sdiff.mp h).2 hu₁c)
    exact hpath x u₁ w₁ hxA (hsub hu₁_mem.1) (hsub hw1_H) (fun h ↦ hxNotH (h ▸ hu₁_mem.1))
      (Finset.ne_of_mem_erase hw₁).symm (fun h ↦ hxNotH (h ▸ hw1_H)) hu₁_mem.2 hnu

end FindKpqNaiveObservations

/-! ### 6. Finding Potential Functions (Subsection 6.4, `running.tex:563-582`) -/

section PotentialFunctions

variable {V : Type*}

/-- **Observation `obs:triangle-potentials` (`running.tex:567-569`)**: for any triangle `{a, b, c}`
in `G` and edge weight `w : Sym2 V → ℝ`, there exists a vertex potential on `{a, b, c}`, and its
values at `a, b, c` are uniquely given by `SimpleGraph.trianglePotential`. -/
theorem obs_triangle_potentials [DecidableEq V] {G : SimpleGraph V} (w : Sym2 V → ℝ) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    (∃ r : V → ℝ, G.IsPotentialOn w {a, b, c} r) ∧
      ∀ r : V → ℝ, G.IsPotentialOn w {a, b, c} r →
        r a = SimpleGraph.trianglePotential w a b c ∧
        r b = SimpleGraph.trianglePotential w b a c ∧
        r c = SimpleGraph.trianglePotential w c a b := by
  have hab_ne := G.ne_of_adj hab; have hbc_ne := G.ne_of_adj hbc; have hac_ne := G.ne_of_adj hac
  refine ⟨?_, fun r hr ↦ ?_⟩
  · let r₀ : V → ℝ := fun v ↦ if v = a then trianglePotential w a b c
      else if v = b then trianglePotential w b a c else trianglePotential w c a b
    have hs1 : s(b, a) = s(a, b) := Sym2.eq_swap
    have hs2 : s(c, a) = s(a, c) := Sym2.eq_swap
    have hs3 : s(c, b) = s(b, c) := Sym2.eq_swap
    refine ⟨r₀, (SimpleGraph.isPotentialOn_iff _ _ _ _).mpr fun u hu v hv huv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (G.loopless.irrefl _ huv).elim
            | (simp only [r₀, ↓reduceIte, hab_ne.symm, hac_ne.symm, hbc_ne.symm,
                trianglePotential_def, hs1, hs2, hs3]; ring)
  · rw [SimpleGraph.isPotentialOn_iff] at hr
    have h1 := hr a (by simp) b (by simp) hab; have h2 := hr b (by simp) c (by simp) hbc
    have h3 := hr a (by simp) c (by simp) hac
    exact ⟨eq_trianglePotential_of_add h1 h2 h3,
      eq_trianglePotential_of_add (by rw [Sym2.eq_swap, h1, add_comm]) h3 h2,
      eq_trianglePotential_of_add (by rw [Sym2.eq_swap, h3, add_comm]) h1
        (by rw [Sym2.eq_swap, h2, add_comm])⟩

/-- **Observation for `K_{t,t}` potentials (`running.tex:571-578`)**: given any potential `r` of
`H : G.EquipartiteSubgraph 2 t` with color classes `{A, B}`, the potentials of `H` are precisely
the functions agreeing on `H.verts` with `SimpleGraph.bipartiteShift A B r δ` for some `δ : ℝ`. -/
theorem obs_ktt_potentials [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    {H : G.EquipartiteSubgraph 2 t} {A B : Finset V} (hAB : A ≠ B)
    (hclasses : H.classes = {A, B}) {w : Sym2 V → ℝ} {r : V → ℝ}
    (hr : H.IsPotential w r) (r' : V → ℝ) :
    H.IsPotential w r' ↔
      ∃ δ : ℝ, ∀ v ∈ H.verts, r' v = SimpleGraph.bipartiteShift A B r δ v :=
  EquipartiteSubgraph.isPotential_bipartiteShift_iff hAB hclasses hr r'

/-- **Multipartite potential uniqueness (`running.tex:581`)**: for `3 ≤ p`, whenever `w` is
vertex-induced on `H : G.EquipartiteSubgraph p q`, `H.extractPotential w` is a potential of `H`
and every potential of `H` agrees with it on `H.verts`. -/
theorem obs_multipartite_potentials {G : SimpleGraph V} {p q : ℕ} (hp : 3 ≤ p)
    {H : G.EquipartiteSubgraph p q} {w : Sym2 V → ℝ} (hw : H.IsVertexInduced w) :
    H.IsPotential w (H.extractPotential w) ∧
      ∀ r : V → ℝ, H.IsPotential w r → ∀ v ∈ H.verts, r v = H.extractPotential w v :=
  ⟨EquipartiteSubgraph.isPotential_extractPotential hw,
    fun _ hr _ hv ↦ hr.eq_of_three_le hp (EquipartiteSubgraph.isPotential_extractPotential hw) hv⟩

end PotentialFunctions

end Papers.arxiv_2405_00429
