module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.EdgePrep
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Linear `≤ 5k` Vertex Kernel for `UCEA` (`arXiv:2404.10023`, §5.2, Theorem `\ref{kernel-UCEA}`)

This module formalizes Reduction Rules `EEA1`–`EEA5`, their safety lemmas, the direct
polynomial-time decider for `k ≤ 1`, and the `≤ 5k` vertex kernel (`uceaKernel`) together with a
certified `IsKernelization` and `HasPolyKernel` proof for Uniform Cluster Edge Addition (`UCEA`).
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Safety of Reduction Rules `EEA1`–`EEA5` -/

/-- Safety of Reduction Rule `EEA1`: if `HasUCEASolutionOfSize G k (d + 1)`, then every vertex has
`G.degree v ≤ d` and `d ≤ G.degree v + k`. -/
theorem eea1_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEASolutionOfSize G k (d + 1)) (v : V) :
    G.degree v ≤ d ∧ d ≤ G.degree v + k := by
  obtain ⟨F, _, hcard, hU⟩ := h
  classical
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
  have hb := degree_sup_fromEdgeSet_bounds G F v
  omega

/-- Safety of Reduction Rule `EEA2`: if `HasUCEASolutionOfSize G k (d + 1)`, then at most `2k`
vertices have degree different from `d`. -/
theorem eea2_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (h : HasUCEASolutionOfSize G k (d + 1)) :
    (Finset.univ.filter fun v : V => G.degree v ≠ d).card ≤ 2 * k := by
  obtain ⟨F, _, hcard, hU⟩ := h
  classical
  have hsub : Finset.univ.filter (fun v : V => G.degree v ≠ d) ⊆ touchedVertices F := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hnt
    have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
    rw [degree_sup_fromEdgeSet_eq_of_notMem_touched G F hnt] at hdeg
    exact hv (by omega)
  exact (Finset.card_le_card hsub).trans ((card_touchedVertices_le F).trans (by omega))

/-- Safety of Reduction Rule `EEA3` (single-step): if `u` and `v` are non-adjacent and connected by
a path in `G`, then every `UCEA` solution must add `s(u, v)` and deleting it from the budget
reduces `k` by `1`. -/
theorem eea3_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k c : ℕ} {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (hreach : G.Reachable u v) :
    HasUCEASolutionOfSize G k c ↔
      1 ≤ k ∧ HasUCEASolutionOfSize (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) (k - 1) c := by
  classical
  have hndiag : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
  constructor
  · rintro ⟨F, hnd, hcard, hU⟩
    have hmem : s(u, v) ∈ F := by
      have hreachH : (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v :=
        hreach.mono le_sup_left
      have hcomp : (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk u =
          (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr hreachH
      have hadjH : (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj u v :=
        (hU.1.connectedComponentMk_eq_iff.mp hcomp).resolve_left huv
      rcases (SimpleGraph.sup_adj _ _ _ _).mp hadjH with hG | hF
      · exact absurd hG hnadj
      · exact (by simpa [SimpleGraph.fromEdgeSet_adj] using hF : s(u, v) ∈ F ∧ u ≠ v).1
    have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨s(u, v), hmem⟩
    refine ⟨hpos.trans hcard, F.erase s(u, v),
      fun e he => hnd e (Finset.mem_of_mem_erase he),
      by rw [Finset.card_erase_of_mem hmem]; omega, ?_⟩
    have heq : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) ⊔
        SimpleGraph.fromEdgeSet ((F.erase s(u, v) : Finset (Sym2 V)) : Set (Sym2 V)) =
        G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) := by
      ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_erase]
      constructor
      · rintro ((hG | ⟨hs, hne⟩) | ⟨⟨_, hF⟩, hne⟩)
        · exact Or.inl hG
        · exact Or.inr ⟨hs ▸ hmem, hne⟩
        · exact Or.inr ⟨hF, hne⟩
      · rintro (hG | ⟨hF, hne⟩)
        · exact Or.inl (Or.inl hG)
        · by_cases hs : s(a, b) = s(u, v)
          · exact Or.inl (Or.inr ⟨hs, hne⟩)
          · exact Or.inr ⟨⟨hs, hF⟩, hne⟩
    rwa [heq]
  · rintro ⟨hk, F', hnd', hcard', hU⟩
    refine ⟨insert s(u, v) F', ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hndiag
      · exact hnd' e he'
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · have heq : G ⊔ SimpleGraph.fromEdgeSet ((insert s(u, v) F' : Finset (Sym2 V)) :
          Set (Sym2 V)) =
        (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) ⊔
          SimpleGraph.fromEdgeSet (F' : Set (Sym2 V)) := by
        ext a b
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert,
          Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff]
        tauto
      rwa [heq]

/-- Safety of Reduction Rule `EEA5` (Case 1, `d ≥ k + 1`): in a cluster graph `G`, if some vertex
has degree `< d` and `k < d`, then no `UCEA` solution of size `≤ k` can achieve target clique size
`d + 1`. -/
theorem eea5_safe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (hcl : IsClusterGraph G) (hd : k < d)
    {v₀ : V} (hv₀ : G.degree v₀ < d) :
    ¬ HasUCEASolutionOfSize G k (d + 1) := by
  classical
  rintro ⟨F, _, hcard, hU⟩
  let C : Finset V := insert v₀ (G.neighborFinset v₀)
  have hCcard : C.card = G.degree v₀ + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hCpos : 1 ≤ C.card := by omega
  have hCle : C.card ≤ d := by omega
  let H := G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  have hHdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v₀
  let Q : Finset V := insert v₀ (H.neighborFinset v₀)
  have hQcard : Q.card = d + 1 := by
    rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v₀),
      SimpleGraph.card_neighborFinset_eq_degree]
    exact hHdeg
  have hCsubQ : C ⊆ Q := by
    intro w hw
    simp only [C, Q, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw ⊢
    rcases hw with rfl | hvw
    · exact Or.inl rfl
    · exact Or.inr ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl hvw))
  -- Every pair (a, b) with a ∈ C and b ∈ Q \ C is adjacent in H and NOT adjacent in G, hence in F!
  have hnoG : ∀ a ∈ C, ∀ b ∈ Q \ C, ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [Finset.mem_sdiff] at hb
    apply hb.2
    simp only [C, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at ha ⊢
    rcases ha with rfl | hv₀a
    · exact Or.inr hab
    · by_cases hbv : b = v₀
      · exact Or.inl hbv
      · exact Or.inr (isClusterGraph_iff_adj_trans.mp hcl v₀ a b (Ne.symm hbv) hv₀a hab)
  have hadjH : ∀ a ∈ C, ∀ b ∈ Q \ C, H.Adj a b := by
    intro a ha b hb
    have haQ := hCsubQ ha
    have hbQ := (Finset.mem_sdiff.mp hb).1
    have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
    have hQcl : H.IsClique (Q : Set V) := by
      intro x hx y hy hxy
      simp only [Q, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        SimpleGraph.mem_neighborFinset] at hx hy
      rcases hx with rfl | hxv <;> rcases hy with rfl | hyv
      · exact absurd rfl hxy
      · exact hyv
      · exact hxv.symm
      · exact isClusterGraph_iff_adj_trans.mp hU.1 x v₀ y hxy hxv.symm hyv
    exact hQcl haQ hbQ hab
  -- Therefore the map (a, b) ↦ s(a, b) embeds C × (Q \ C) into F!
  have hprod_le : (C ×ˢ (Q \ C)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p : V × V => s(p.1, p.2)) ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_product] at hab ⊢
      rcases (SimpleGraph.sup_adj _ _ _ _).mp (hadjH a hab.1 b hab.2) with hG | hF
      · exact absurd hG (hnoG a hab.1 b hab.2)
      · exact (by simpa [SimpleGraph.fromEdgeSet_adj] using hF : s(a, b) ∈ F ∧ a ≠ b).1
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff] at h1 h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h2.1 h1.2.2
  rw [Finset.card_product, Finset.card_sdiff_of_subset hCsubQ, hQcard] at hprod_le
  -- Now C.card * (d + 1 - C.card) ≥ d because 1 ≤ C.card ≤ d!
  have hquad : d ≤ C.card * (d + 1 - C.card) := by
    have h1 : 1 ≤ C.card := hCpos
    have h2 : 1 ≤ d + 1 - C.card := by omega
    have h3 : (C.card - 1) * (d - C.card) ≥ 0 := Nat.zero_le _
    zify [hCpos, hCle, show C.card ≤ d + 1 by omega] at h3 ⊢
    nlinarith
  omega

/-! ### Executable `UCEA` Primitives (`k ≤ 1` Decider & Batch `EEA3` Component Closure) -/

/-- Add a single edge `(u, v)` to `G`. -/
@[expose] def graphAddEdge (G : Graph) (u v : ℕ) : Graph :=
  ⟨G.vertices, (u, v) :: G.edges⟩

/-- Polynomial-time decider for `(G, 1) ∈ UCEA`. -/
@[expose] def uceaDecideLe1 (G : Graph) : Bool :=
  isUniformClusterBool G ||
    G.distinctVertices.any fun u =>
      G.distinctVertices.any fun v =>
        decide (u ≠ v) && !G.adjBool u v && isUniformClusterBool (graphAddEdge G u v)

theorem uceaDecideLe1_eq_true_iff (G : Graph) :
    uceaDecideLe1 G = true ↔ (G, 1) ∈ UCEA := by
  classical
  unfold uceaDecideLe1
  simp only [Bool.or_eq_true, isUniformClusterBool_eq_true_iff, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff,
    Graph.mem_distinctVertices]
  constructor
  · rintro (hU | ⟨u, hu, v, hv, ⟨huv, _⟩, hU'⟩)
    · exact ⟨∅, by simp, by simp, by simpa using hU⟩
    · refine ⟨{s(⟨u, hu⟩, ⟨v, hv⟩)}, ?_, by simp, ?_⟩
      · intro e he
        rw [Finset.mem_singleton.mp he, Sym2.mk_isDiag_iff]
        exact fun h => huv (congrArg Subtype.val h)
      · have heq : G.induced ⊔
            SimpleGraph.fromEdgeSet
              (({s((⟨u, hu⟩ : {x // x ∈ G.vertices}), ⟨v, hv⟩)} : Finset _) : Set _) =
            (graphAddEdge G u v).induced := by
          ext a b
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_singleton,
            Set.mem_singleton_iff, Graph.induced_adj, Graph.toSimpleGraph_adj, graphAddEdge,
            List.mem_cons, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          constructor
          · rintro (⟨hne, hE⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
            · exact ⟨hne, by rcases hE with h | h <;> simp [h]⟩
            · exact ⟨fun h => hne (Subtype.ext h),
                Or.inl (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)⟩
            · exact ⟨fun h => hne (Subtype.ext h),
                Or.inr (Or.inl ⟨congrArg Subtype.val h2, congrArg Subtype.val h1⟩)⟩
          · rintro ⟨hne, (⟨h1, h2⟩ | hE) | (⟨h1, h2⟩ | hE)⟩
            · exact Or.inr ⟨Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩,
                fun h => hne (congrArg Subtype.val h)⟩
            · exact Or.inl ⟨hne, Or.inl hE⟩
            · exact Or.inr ⟨Or.inr ⟨Subtype.ext h2, Subtype.ext h1⟩,
                fun h => hne (congrArg Subtype.val h)⟩
            · exact Or.inl ⟨hne, Or.inr hE⟩
        rwa [heq]
  · rintro ⟨F, hnd, hcard, hU⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · obtain rfl : F = ∅ := Finset.card_eq_zero.mp h0
      exact Or.inl (by simpa using hU)
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro h; subst h; exact hnd s(u, u) (Finset.mem_singleton_self _) (by simp)
        by_cases hadj : G.induced.Adj u v
        · left
          have heq : G.induced ⊔ SimpleGraph.fromEdgeSet (({s(u, v)} : Finset _) : Set _) =
              G.induced := by
            ext a b
            simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_singleton,
              Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            constructor
            · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
              · exact h
              · exact hadj
              · exact hadj.symm
            · exact Or.inl
          rwa [heq] at hU
        · right
          refine ⟨u.1, u.2, v.1, v.2, ⟨fun h => huv (Subtype.ext h), hadj⟩, ?_⟩
          have heq : (graphAddEdge G u.1 v.1).induced =
              G.induced ⊔ SimpleGraph.fromEdgeSet (({s(u, v)} : Finset _) : Set _) := by
            refine SimpleGraph.ext (funext fun a => funext fun b => propext ?_)
            change (graphAddEdge G u.1 v.1).toSimpleGraph.Adj a.1 b.1 ↔
              G.toSimpleGraph.Adj a.1 b.1 ∨
                s((⟨a.1, a.2⟩ : {x // x ∈ G.vertices}), ⟨b.1, b.2⟩) ∈ ({s(u, v)} : Finset _) ∧
                  (⟨a.1, a.2⟩ : {x // x ∈ G.vertices}) ≠ ⟨b.1, b.2⟩
            simp only [Graph.toSimpleGraph_adj, graphAddEdge, List.mem_cons,
              Prod.mk.injEq, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
            constructor
            · rintro ⟨hne, (⟨h1, h2⟩ | hE) | (⟨h1, h2⟩ | hE)⟩
              · exact Or.inr ⟨Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩,
                  fun h => hne (Subtype.mk.inj h)⟩
              · exact Or.inl ⟨hne, Or.inl hE⟩
              · exact Or.inr ⟨Or.inr ⟨Subtype.ext h2, Subtype.ext h1⟩,
                  fun h => hne (Subtype.mk.inj h)⟩
              · exact Or.inl ⟨hne, Or.inr hE⟩
            · rintro (⟨hne, hE⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
              · exact ⟨hne, by rcases hE with h | h <;> simp [h]⟩
              · exact ⟨fun h => hne (Subtype.ext h),
                  Or.inl (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)⟩
              · exact ⟨fun h => hne (Subtype.ext h),
                  Or.inr (Or.inl ⟨congrArg Subtype.val h2, congrArg Subtype.val h1⟩)⟩
          rwa [heq]

/-- Batch `EEA3`: close every connected component of a canonical graph `G` into a clique. -/
@[expose] def closeComponents (G : Graph) : Graph :=
  let n := G.vertices.length
  let es := (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && (reachableList G i).contains j).map fun j => (i, j)
  ⟨G.vertices, es⟩

theorem isCanonicalGraph_closeComponents {G : Graph} (hG : IsCanonicalGraph G) :
    IsCanonicalGraph (closeComponents G) := by
  refine ⟨hG.1, ?_, ?_⟩
  · simp only [closeComponents]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · exact ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2)
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
      intro e he1 he2
      simp only [List.mem_map, List.mem_filter, List.mem_range] at he1 he2
      obtain ⟨_, _, rfl⟩ := he1
      obtain ⟨_, _, heq⟩ := he2
      exact hij (Prod.mk.inj heq).1.symm
  · intro e he
    simp only [closeComponents, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨i, _, j, ⟨hj, hij, _⟩, rfl⟩ := he
    exact ⟨hij, hj⟩

theorem closeComponents_adj_iff {G : Graph} (hG : IsCanonicalGraph G)
    {u v : {x // x ∈ G.vertices}} :
    (closeComponents G).induced.Adj u v ↔ u ≠ v ∧ G.induced.Reachable u v := by
  have hmemV : ∀ i : ℕ, i < G.vertices.length ↔ i ∈ G.vertices := by
    intro i; rw [hG.1, List.mem_range, List.length_range]
  simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, closeComponents, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨a, _, b, ⟨_, _, hreach⟩, ha, hb⟩ | ⟨a, _, b, ⟨_, _, hreach⟩, ha, hb⟩⟩
    · subst ha; subst hb
      obtain ⟨_, hr⟩ := (mem_reachableList_iff G u.2 v.1).mp hreach
      exact ⟨fun h => hne (congrArg Subtype.val h), hr⟩
    · subst ha; subst hb
      obtain ⟨_, hr⟩ := (mem_reachableList_iff G v.2 u.1).mp hreach
      exact ⟨fun h => hne (congrArg Subtype.val h), hr.symm⟩
  · rintro ⟨hne, hr⟩
    have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    refine ⟨hne', ?_⟩
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · left
      refine ⟨u.1, (hmemV u.1).mpr u.2, v.1, ⟨(hmemV v.1).mpr v.2, hlt, ?_⟩, rfl, rfl⟩
      exact (mem_reachableList_iff G u.2 v.1).mpr ⟨v.2, hr⟩
    · right
      refine ⟨v.1, (hmemV v.1).mpr v.2, u.1, ⟨(hmemV u.1).mpr u.2, hgt, ?_⟩, rfl, rfl⟩
      exact (mem_reachableList_iff G v.2 u.1).mpr ⟨u.2, hr.symm⟩

theorem closeComponents_isCluster {G : Graph} (hG : IsCanonicalGraph G) :
    IsClusterGraph (closeComponents G).induced := by
  rw [isClusterGraph_iff_adj_trans]
  intro u v w huw huv hvw
  have h1 := (closeComponents_adj_iff hG (u := u) (v := v)).mp huv
  have h2 := (closeComponents_adj_iff hG (u := v) (v := w)).mp hvw
  exact (closeComponents_adj_iff hG (u := u) (v := w)).mpr ⟨huw, h1.2.trans h2.2⟩

theorem closeComponents_safe {G : Graph} (hG : IsCanonicalGraph G) (k c : ℕ) :
    let Gcl := closeComponents G
    let w := Gcl.edges.length - G.edges.length
    G.edges.length ≤ Gcl.edges.length ∧
    (HasUCEASolutionOfSize G.induced k c ↔
      w ≤ k ∧ HasUCEASolutionOfSize Gcl.induced (k - w) c) := by
  classical
  dsimp only
  let Gcl : Graph := ⟨G.vertices, (closeComponents G).edges⟩
  have hGcl_def : closeComponents G = Gcl := rfl
  change G.edges.length ≤ Gcl.edges.length ∧
    (HasUCEASolutionOfSize G.induced k c ↔
      Gcl.edges.length - G.edges.length ≤ k ∧
        HasUCEASolutionOfSize Gcl.induced (k - (Gcl.edges.length - G.edges.length)) c)
  set w := Gcl.edges.length - G.edges.length
  have hGcl : IsCanonicalGraph Gcl := hGcl_def ▸ isCanonicalGraph_closeComponents hG
  have hleG : G.induced ≤ Gcl.induced := by
    intro u v huv
    exact (closeComponents_adj_iff hG).mpr ⟨G.induced.ne_of_adj huv, huv.reachable⟩
  have hsubE : G.induced.edgeFinset ⊆ Gcl.induced.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      exact hleG he
  have hcardG := isCanonicalGraph_edgeFinset_card hG
  have hcardGcl := isCanonicalGraph_edgeFinset_card hGcl
  have hlen_le : G.edges.length ≤ Gcl.edges.length := by
    rw [← hcardG, ← hcardGcl]; exact Finset.card_le_card hsubE
  let W : Finset (Sym2 {x // x ∈ G.vertices}) :=
    Gcl.induced.edgeFinset \ G.induced.edgeFinset
  have hWcard : W.card = w := by
    rw [Finset.card_sdiff_of_subset hsubE, hcardGcl, hcardG]
  have hGcl_eq : Gcl.induced = G.induced ⊔ SimpleGraph.fromEdgeSet (W : Set _) := by
    refine SimpleGraph.ext (funext fun u => funext fun v => propext ?_)
    change Gcl.induced.Adj u v ↔ G.induced.Adj u v ∨ s(u, v) ∈ W ∧ u ≠ v
    simp only [W, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · intro huv
      by_cases hGuv : G.induced.Adj u v
      · exact Or.inl hGuv
      · exact Or.inr ⟨⟨huv, hGuv⟩, Gcl.induced.ne_of_adj huv⟩
    · rintro (hGuv | ⟨⟨huv, _⟩, _⟩)
      · exact hleG hGuv
      · exact huv
  refine ⟨hlen_le, ?_⟩
  constructor
  · rintro ⟨F, hnd, hcard, hU⟩
    have hWsubF : W ⊆ F := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [W, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have ⟨huv, hr⟩ := (closeComponents_adj_iff hG).mp he.1
        have hreachH : (G.induced ⊔ SimpleGraph.fromEdgeSet (F : Set _)).Reachable u v :=
          hr.mono le_sup_left
        have hcomp : (G.induced ⊔ SimpleGraph.fromEdgeSet (F : Set _)).connectedComponentMk u =
            (G.induced ⊔ SimpleGraph.fromEdgeSet (F : Set _)).connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.eq.mpr hreachH
        have hadjH := (hU.1.connectedComponentMk_eq_iff.mp hcomp).resolve_left huv
        rcases (SimpleGraph.sup_adj _ _ _ _).mp hadjH with hGuv | hF
        · exact absurd hGuv he.2
        · exact (by simpa [SimpleGraph.fromEdgeSet_adj] using hF : s(u, v) ∈ F ∧ u ≠ v).1
    refine ⟨by rw [← hWcard]; exact (Finset.card_le_card hWsubF).trans hcard, F \ W,
      fun e he => hnd e (Finset.mem_sdiff.mp he).1,
      by rw [Finset.card_sdiff_of_subset hWsubF, hWcard]; omega, ?_⟩
    have heq : Gcl.induced ⊔ SimpleGraph.fromEdgeSet ((F \ W : Finset _) : Set _) =
        G.induced ⊔ SimpleGraph.fromEdgeSet (F : Set _) := by
      rw [hGcl_eq]
      refine SimpleGraph.ext (funext fun a => funext fun b => propext ?_)
      simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rintro ((hG1 | ⟨hW, hne⟩) | ⟨⟨hF, _⟩, hne⟩)
        · exact Or.inl hG1
        · exact Or.inr ⟨hWsubF hW, hne⟩
        · exact Or.inr ⟨hF, hne⟩
      · rintro (hG1 | ⟨hF, hne⟩)
        · exact Or.inl (Or.inl hG1)
        · by_cases hW : s(a, b) ∈ W
          · exact Or.inl (Or.inr ⟨hW, hne⟩)
          · exact Or.inr ⟨⟨hF, hW⟩, hne⟩
    rwa [heq]
  · rintro ⟨hwle, F', hnd', hcard', hU⟩
    refine ⟨W ∪ F', ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with hW | hF'
      · induction e using Sym2.ind with
        | _ u v =>
          simp only [W, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hW
          simpa [Sym2.mk_isDiag_iff] using Gcl.induced.ne_of_adj hW.1
      · exact hnd' e hF'
    · exact (Finset.card_union_le W F').trans (by rw [hWcard]; omega)
    · have heq : G.induced ⊔ SimpleGraph.fromEdgeSet ((W ∪ F' : Finset _) : Set _) =
          Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F' : Set _) := by
        rw [hGcl_eq]
        refine SimpleGraph.ext (funext fun a => funext fun b => propext ?_)
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
          Finset.mem_union]
        tauto
      rwa [heq]

/-! ### Executable `UCEA` Kernel (`uceaKernel`) -/

/-- The raw `≤ 5k` vertex kernelization map for `UCEA` (before final `normalizeGraph`). -/
@[expose] def uceaKernelRaw (x : Graph × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph x.1
  let k := x.2
  let n := G₀.vertices.length
  if k == 0 then
    if isUniformClusterBool G₀ then (graphK0, 0) else (graphP3, 0)
  else if k == 1 then
    if uceaDecideLe1 G₀ then (graphK2, 0) else (graphP3, 0)
  else if decide (n ≤ 4 * k) then
    (G₀, k)
  else
    match findMajorityVertex G₀ k with
    | none => (graphP3, 0)
    | some v₀ =>
      let d := degreeNat G₀ v₀
      let Gcl := closeComponents G₀
      let w := Gcl.edges.length - G₀.edges.length
      if decide (k < w) then (graphP3, 0)
      else
        let k₁ := k - w
        if Gcl.vertices.any fun v =>
            decide (d < degreeNat Gcl v) || decide (degreeNat Gcl v + k₁ < d) then
          (graphP3, 0)
        else if decide (2 * k₁ < nonDegCount Gcl d) then
          (graphP3, 0)
        else if decide (k₁ < d) then
          if Gcl.vertices.any fun v => decide (degreeNat Gcl v < d) then (graphP3, 0)
          else (graphK2, 0)
        else
          let reps := Gcl.vertices.filter fun u =>
            decide (degreeNat Gcl u = d) && (neighborsList Gcl u).all fun v => decide (u < v)
          let xcnt := (2 * k₁) / (d + 1) + 1
          let keptReps := reps.take xcnt
          let keptVerts := Gcl.vertices.filter fun v =>
            decide (degreeNat Gcl v ≠ d) ||
              keptReps.any fun r => decide (v = r) || Gcl.adjBool r v
          (inducedSubgraphList Gcl keptVerts, k₁)

theorem uceaKernelRaw_def (x : Graph × ℕ) :
    uceaKernelRaw x =
      (let G₀ := normalizeGraph x.1
       let k := x.2
       let n := G₀.vertices.length
       if k == 0 then
         if isUniformClusterBool G₀ then (graphK0, 0) else (graphP3, 0)
       else if k == 1 then
         if uceaDecideLe1 G₀ then (graphK2, 0) else (graphP3, 0)
       else if decide (n ≤ 4 * k) then
         (G₀, k)
       else
         match findMajorityVertex G₀ k with
         | none => (graphP3, 0)
         | some v₀ =>
           let d := degreeNat G₀ v₀
           let Gcl := closeComponents G₀
           let w := Gcl.edges.length - G₀.edges.length
           if decide (k < w) then (graphP3, 0)
           else
             let k₁ := k - w
             if Gcl.vertices.any fun v =>
                 decide (d < degreeNat Gcl v) || decide (degreeNat Gcl v + k₁ < d) then
               (graphP3, 0)
             else if decide (2 * k₁ < nonDegCount Gcl d) then
               (graphP3, 0)
             else if decide (k₁ < d) then
               if Gcl.vertices.any fun v => decide (degreeNat Gcl v < d) then (graphP3, 0)
               else (graphK2, 0)
             else
               let reps := Gcl.vertices.filter fun u =>
                 decide (degreeNat Gcl u = d) &&
                   (neighborsList Gcl u).all fun v => decide (u < v)
               let xcnt := (2 * k₁) / (d + 1) + 1
               let keptReps := reps.take xcnt
               let keptVerts := Gcl.vertices.filter fun v =>
                 decide (degreeNat Gcl v ≠ d) ||
                   keptReps.any fun r => decide (v = r) || Gcl.adjBool r v
               (inducedSubgraphList Gcl keptVerts, k₁)) := rfl

/-- Certified `≤ 5k` vertex kernelization for `UCEA` (Theorem `\ref{kernel-UCEA}`). -/
@[expose] def uceaKernel (x : Graph × ℕ) : Graph × ℕ :=
  let r := uceaKernelRaw x
  (normalizeGraph r.1, r.2)

/-- Safety of Reduction Rule `EEA4` and `≤ 5k` vertex bound in Case 2 (`d ≤ k₁ ≤ k`, `k ≥ 2`). -/
private theorem eea4_case2_correct_and_bound {Gcl : Graph} {d k₁ k : ℕ}
    (hGcl : IsCanonicalGraph Gcl) (hcl : IsClusterGraph Gcl.induced)
    (hdeg_le : ∀ v : {x // x ∈ Gcl.vertices}, Gcl.induced.degree v ≤ d)
    (hnondeg : (Finset.univ.filter fun v : {x // x ∈ Gcl.vertices} =>
      Gcl.induced.degree v ≠ d).card ≤ 2 * k₁)
    (hn : 4 * k₁ + 1 ≤ Gcl.vertices.length)
    (hk2 : 2 ≤ k) (hk1le : k₁ ≤ k) (hd : d ≤ k₁) :
    let reps := Gcl.vertices.filter fun u =>
      decide (degreeNat Gcl u = d) && (neighborsList Gcl u).all fun v => decide (u < v)
    let xcnt := (2 * k₁) / (d + 1) + 1
    let keptReps := reps.take xcnt
    let keptVerts := Gcl.vertices.filter fun v =>
      decide (degreeNat Gcl v ≠ d) ||
        keptReps.any fun r => decide (v = r) || Gcl.adjBool r v
    let G₂ := inducedSubgraphList Gcl keptVerts
    G₂.distinctVertices.length ≤ 5 * k ∧
    (HasUCEASolution G₂.induced k₁ ↔ HasUCEASolutionOfSize Gcl.induced k₁ (d + 1)) := by
  classical
  intro reps xcnt keptReps keptVerts G₂
  have hdv := isCanonicalGraph_distinctVertices hGcl
  have hVnd : Gcl.vertices.Nodup := by rw [hGcl.1]; exact List.nodup_range
  have hKVnd : keptVerts.Nodup := hVnd.filter _
  -- In a cluster graph, adjacent vertices have identical closed neighborhoods and equal degrees!
  have hiso : ∀ u v : {x // x ∈ Gcl.vertices}, Gcl.induced.Adj u v →
      Gcl.induced.degree v = Gcl.induced.degree u ∧
        insert v (Gcl.induced.neighborFinset v) = insert u (Gcl.induced.neighborFinset u) := by
    intro u v huv
    have hEq : insert v (Gcl.induced.neighborFinset v) =
        insert u (Gcl.induced.neighborFinset u) := by
      ext w
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (rfl | hvw)
        · exact Or.inr huv
        · by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr (isClusterGraph_iff_adj_trans.mp hcl u v w (Ne.symm hwu) huv hvw)
      · rintro (rfl | huw)
        · exact Or.inr huv.symm
        · by_cases hwv : w = v
          · exact Or.inl hwv
          · exact Or.inr (isClusterGraph_iff_adj_trans.mp hcl v u w (Ne.symm hwv) huv.symm huw)
    refine ⟨?_, hEq⟩
    have hc := congrArg Finset.card hEq
    rw [Finset.card_insert_of_notMem (Gcl.induced.notMem_neighborFinset_self v),
      Finset.card_insert_of_notMem (Gcl.induced.notMem_neighborFinset_self u),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
    omega
  -- Vertex count bound ≤ 5 * k
  have hbound : G₂.distinctVertices.length ≤ 5 * k := by
    have hG2len : G₂.distinctVertices.length = keptVerts.length := by
      rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G₂),
        ← List.toFinset_card_of_nodup hKVnd]
      congr 1; ext x; simp [Graph.mem_distinctVertices, G₂, inducedSubgraphList_def]
    rw [hG2len]
    let Snon := Gcl.vertices.filter fun v => decide (degreeNat Gcl v ≠ d)
    let Sdeg := Gcl.vertices.filter fun v =>
      keptReps.any fun r => decide (v = r) || Gcl.adjBool r v
    have hsubU : keptVerts.toFinset ⊆ Snon.toFinset ∪ Sdeg.toFinset := by
      intro v hv
      simp only [keptVerts, Snon, Sdeg, List.mem_toFinset, Finset.mem_union, List.mem_filter,
        Bool.or_eq_true] at hv ⊢
      rcases hv with ⟨hvV, h1 | h2⟩
      · exact Or.inl ⟨hvV, h1⟩
      · exact Or.inr ⟨hvV, h2⟩
    have hSnon : Snon.toFinset.card ≤ 2 * k₁ := by
      rw [List.toFinset_card_of_nodup (hVnd.filter _)]
      have hcnt : Snon.length = nonDegCount Gcl d := by simp_rw [nonDegCount_def]; rw [hdv]
      rw [hcnt, nonDegCount_eq_card_filter]
      exact hnondeg
    have hSdeg : Sdeg.toFinset.card ≤ keptReps.length * (d + 1) := by
      have hsubB : Sdeg.toFinset ⊆ keptReps.toFinset.biUnion fun r =>
          (r :: neighborsList Gcl r).toFinset := by
        intro v hv
        simp only [Sdeg, List.mem_toFinset, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hv
        obtain ⟨hvV, r, hr, hvr⟩ := hv
        rw [Finset.mem_biUnion]
        refine ⟨r, List.mem_toFinset.mpr hr, ?_⟩
        rw [List.mem_toFinset, List.mem_cons]
        rcases hvr with rfl | hrv
        · exact Or.inl rfl
        · exact Or.inr ((mem_neighborsList Gcl r v).mpr ⟨hvV, hrv⟩)
      have hcardB : ∀ r ∈ keptReps.toFinset, (r :: neighborsList Gcl r).toFinset.card ≤ d + 1 := by
        intro r hr
        have hr' : r ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
        have hdr : degreeNat Gcl r = d := by
          simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
          exact hr'.2.1
        exact (List.toFinset_card_le _).trans (by
          simp only [List.length_cons]; simp_rw [degreeNat_def] at hdr; omega)
      calc
        Sdeg.toFinset.card ≤ (keptReps.toFinset.biUnion fun r =>
            (r :: neighborsList Gcl r).toFinset).card := Finset.card_le_card hsubB
        _ ≤ ∑ r ∈ keptReps.toFinset, (r :: neighborsList Gcl r).toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ keptReps.toFinset, (d + 1) := Finset.sum_le_sum hcardB
        _ = keptReps.toFinset.card * (d + 1) := by simp
        _ ≤ keptReps.length * (d + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    have hKRepLen : keptReps.length ≤ xcnt := List.length_take_le xcnt reps
    have h5k : 2 * k₁ + xcnt * (d + 1) ≤ 5 * k := by
      have hdiv : (2 * k₁) / (d + 1) * (d + 1) ≤ 2 * k₁ := Nat.div_mul_le_self (2 * k₁) (d + 1)
      have hmul : xcnt * (d + 1) = (2 * k₁) / (d + 1) * (d + 1) + (d + 1) := by
        simp [xcnt, Nat.add_mul]
      by_cases hsmall : d + 1 ≤ k₁
      · omega
      · have hdeq : d = k₁ := by omega
        subst d
        by_cases hk1_le1 : k₁ ≤ 1
        · interval_cases k₁ <;> simp [xcnt] <;> omega
        · have hdiv1 : (2 * k₁) / (k₁ + 1) = 1 := by
            rw [Nat.div_eq_of_lt_le] <;> omega
          simp only [xcnt, hdiv1]
          omega
    have htot : keptVerts.length ≤ Snon.toFinset.card + Sdeg.toFinset.card := by
      rw [← List.toFinset_card_of_nodup hKVnd]
      exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
    have hmul2 : keptReps.length * (d + 1) ≤ xcnt * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) hKRepLen
    omega
  refine ⟨hbound, ?_⟩
  have hKV_sub_V : ∀ v ∈ keptVerts, v ∈ Gcl.vertices := fun v hv => List.mem_of_mem_filter hv
  have hcomp_closed : ∀ u v : ℕ, u ∈ Gcl.vertices → v ∈ Gcl.vertices → Gcl.toSimpleGraph.Adj u v →
      (u ∈ keptVerts ↔ v ∈ keptVerts) := by
    intro u v hu hv huv
    have hside : ∀ a b : ℕ, a ∈ Gcl.vertices → b ∈ Gcl.vertices → Gcl.toSimpleGraph.Adj a b →
        a ∈ keptVerts → b ∈ keptVerts := by
      intro a b ha hb hab haK
      simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Graph.adjBool_eq_true_iff] at haK ⊢
      refine ⟨hb, ?_⟩
      have ⟨hdegEq, hNbEq⟩ := hiso ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hdaEq : degreeNat Gcl b = degreeNat Gcl a := by
        rw [degreeNat_eq_degree Gcl ⟨b, hb⟩, degreeNat_eq_degree Gcl ⟨a, ha⟩, hdegEq]
      rcases haK.2 with hne | ⟨r, hr, har⟩
      · left; omega
      · right
        refine ⟨r, hr, ?_⟩
        have hrV : r ∈ Gcl.vertices := List.mem_of_mem_filter (List.mem_of_mem_take hr)
        have hrMem : (⟨r, hrV⟩ : {x // x ∈ Gcl.vertices}) ∈
            insert ⟨a, ha⟩ (Gcl.induced.neighborFinset ⟨a, ha⟩) := by
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
          rcases har with rfl | hra
          · exact Or.inl rfl
          · exact Or.inr hra.symm
        rw [← hNbEq] at hrMem
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq] at hrMem
        rcases hrMem with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    exact ⟨hside u v hu hv huv, hside v u hv hu huv.symm⟩
  have hdegG2 : ∀ v : {x // x ∈ G₂.vertices},
      G₂.induced.degree v = Gcl.induced.degree ⟨v.1, hKV_sub_V v.1 v.2⟩ := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => ⟨u.1, hKV_sub_V u.1 u.2⟩) ?_ ?_ ?_
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu ⊢
      exact (inducedSubgraphList_adj_iff Gcl keptVerts v.2 u.2).mp hu
    · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu
      have huK : u.1 ∈ keptVerts := (hcomp_closed v.1 u.1 (hKV_sub_V v.1 v.2) u.2 hu).mp v.2
      refine ⟨⟨u.1, huK⟩, ?_, Subtype.ext rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      exact (inducedSubgraphList_adj_iff Gcl keptVerts v.2 huK).mpr hu
  have hex_rep : ∀ v ∈ Gcl.vertices, degreeNat Gcl v = d →
      ∃ r ∈ reps, v = r ∨ Gcl.toSimpleGraph.Adj r v := by
    intro v hv hdv
    have hdv' : Gcl.induced.degree ⟨v, hv⟩ = d := by
      rw [← degreeNat_eq_degree Gcl ⟨v, hv⟩]; exact hdv
    let Cfin : Finset ℕ := (insert ⟨v, hv⟩ (Gcl.induced.neighborFinset ⟨v, hv⟩)).image Subtype.val
    have hCne : Cfin.Nonempty :=
      ⟨v, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_insert_self _ _, rfl⟩⟩
    let r := Cfin.min' hCne
    have hrMem : r ∈ Cfin := Finset.min'_mem Cfin hCne
    obtain ⟨⟨r', hrV⟩, hrIn, hrEq⟩ := Finset.mem_image.mp hrMem
    have hr_adj : r' = v ∨ Gcl.induced.Adj ⟨v, hv⟩ ⟨r', hrV⟩ := by
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq] at hrIn
      exact hrIn
    have ⟨hdr', hNbEq⟩ : Gcl.induced.degree ⟨r', hrV⟩ = d ∧
        insert ⟨r', hrV⟩ (Gcl.induced.neighborFinset ⟨r', hrV⟩) =
          insert ⟨v, hv⟩ (Gcl.induced.neighborFinset ⟨v, hv⟩) := by
      rcases hr_adj with rfl | hvr
      · exact ⟨hdv', rfl⟩
      · have := hiso ⟨v, hv⟩ ⟨r', hrV⟩ hvr; exact ⟨this.1.trans hdv', this.2⟩
    have hrRep : r' ∈ reps := by
      simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hrV, by rw [degreeNat_eq_degree Gcl ⟨r', hrV⟩]; exact hdr', ?_⟩
      intro w hw
      have hwV := ((mem_neighborsList Gcl r' w).mp hw).1
      have hrw := ((mem_neighborsList Gcl r' w).mp hw).2
      have hwInC : w ∈ Cfin := by
        refine Finset.mem_image.mpr ⟨⟨w, hwV⟩, ?_, rfl⟩
        rw [← hNbEq]
        exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hrw)
      have hle : r ≤ w := Finset.min'_le Cfin w hwInC
      have hne : r' ≠ w := Gcl.toSimpleGraph.ne_of_adj hrw
      change r' = r at hrEq
      omega
    refine ⟨r', hrRep, ?_⟩
    rcases hr_adj with rfl | hvr
    · exact Or.inl rfl
    · exact Or.inr hvr.symm
  -- G₂ has at least 2 * k₁ + 1 vertices of degree d!
  have hmajG2 : 2 * k₁ + 1 ≤
      (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card := by
    by_cases hle : reps.length ≤ xcnt
    · have htake : keptReps = reps := List.take_of_length_le hle
      have hKVeq : keptVerts = Gcl.vertices := by
        refine List.filter_eq_self.mpr fun v hv => ?_
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Graph.adjBool_eq_true_iff]
        by_cases hdv : degreeNat Gcl v = d
        · right; rw [htake]; exact hex_rep v hv hdv
        · left; exact hdv
      have hcardEq :
          (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card =
          (Finset.univ.filter fun v : {x // x ∈ Gcl.vertices} => Gcl.induced.degree v =
            d).card := by
        refine Finset.card_bij (fun v _ => ⟨v.1, hKV_sub_V v.1 v.2⟩) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [← hdegG2 v]; exact hv
        · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hv2 : v.1 ∈ G₂.vertices := by change v.1 ∈ keptVerts; rw [hKVeq]; exact v.2
          refine ⟨⟨v.1, hv2⟩, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hdegG2 ⟨v.1, hv2⟩]; exact hv
      rw [hcardEq]
      have htotV : Fintype.card {x // x ∈ Gcl.vertices} = Gcl.vertices.length := by
        rw [Fintype.card_congr Gcl.vertexEquiv.symm, Fintype.card_fin, hdv]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset {x // x ∈ Gcl.vertices}))
        (p := fun v => Gcl.induced.degree v = d)
      simp only [Finset.card_univ, htotV] at hpart
      simp only [ne_eq] at hnondeg
      omega
    · have hkrLen : keptReps.length = xcnt := List.length_take_of_le (Nat.le_of_not_ge hle)
      have hkrNd : keptReps.Nodup := (hVnd.filter _).take
      have hdisj : ∀ r₁ ∈ keptReps.toFinset, ∀ r₂ ∈ keptReps.toFinset, r₁ ≠ r₂ →
          Disjoint (r₁ :: neighborsList Gcl r₁).toFinset
            (r₂ :: neighborsList Gcl r₂).toFinset := by
        intro r₁ hr₁ r₂ hr₂ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hr₁' : r₁ ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr₁)
        have hr₂' : r₂ ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr₂)
        simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hr₁' hr₂'
        rw [List.mem_toFinset, List.mem_cons] at hw₁ hw₂
        have hwV : w ∈ Gcl.vertices := by
          rcases hw₁ with rfl | h
          · exact hr₁'.1
          · exact ((mem_neighborsList Gcl r₁ w).mp h).1
        have hEq1 : insert ⟨w, hwV⟩ (Gcl.induced.neighborFinset ⟨w, hwV⟩) =
            insert ⟨r₁, hr₁'.1⟩ (Gcl.induced.neighborFinset ⟨r₁, hr₁'.1⟩) := by
          rcases hw₁ with rfl | h
          · rfl
          · exact (hiso ⟨r₁, hr₁'.1⟩ ⟨w, hwV⟩ ((mem_neighborsList Gcl r₁ w).mp h).2).2
        have hEq2 : insert ⟨w, hwV⟩ (Gcl.induced.neighborFinset ⟨w, hwV⟩) =
            insert ⟨r₂, hr₂'.1⟩ (Gcl.induced.neighborFinset ⟨r₂, hr₂'.1⟩) := by
          rcases hw₂ with rfl | h
          · rfl
          · exact (hiso ⟨r₂, hr₂'.1⟩ ⟨w, hwV⟩ ((mem_neighborsList Gcl r₂ w).mp h).2).2
        have h12 : (⟨r₂, hr₂'.1⟩ : {x // x ∈ Gcl.vertices}) ∈
            insert ⟨r₁, hr₁'.1⟩ (Gcl.induced.neighborFinset ⟨r₁, hr₁'.1⟩) := by
          rw [← hEq1, hEq2]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq] at h12
        rcases h12 with h | hadj
        · exact hne h.symm
        · have hlt1 : r₁ < r₂ := hr₁'.2.2 r₂ ((mem_neighborsList Gcl r₁ r₂).mpr ⟨hr₂'.1, hadj⟩)
          have hlt2 : r₂ < r₁ := hr₂'.2.2 r₁ ((mem_neighborsList Gcl r₂ r₁).mpr ⟨hr₁'.1, hadj.symm⟩)
          omega
      let U : Finset ℕ := keptReps.toFinset.biUnion fun r => (r :: neighborsList Gcl r).toFinset
      have hUcard : U.card = xcnt * (d + 1) := by
        rw [Finset.card_biUnion hdisj]
        have hterm : ∀ r ∈ keptReps.toFinset, (r :: neighborsList Gcl r).toFinset.card = d + 1 := by
          intro r hr
          have hr' : r ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
          simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
          have hndR : (r :: neighborsList Gcl r).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, nodup_neighborsList Gcl r⟩
            intro hrr
            exact Gcl.toSimpleGraph.loopless.irrefl r ((mem_neighborsList Gcl r r).mp hrr).2
          rw [List.toFinset_card_of_nodup hndR, List.length_cons]
          have := hr'.2.1; simp_rw [degreeNat_def] at this; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hkrNd, hkrLen]
      have hUinG2 : ∀ v ∈ U, ∃ hv2 : v ∈ G₂.vertices, G₂.induced.degree ⟨v, hv2⟩ = d := by
        intro v hvU
        obtain ⟨r, hr, hvR⟩ := Finset.mem_biUnion.mp hvU
        have hr' : r ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
        simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
        rw [List.mem_toFinset, List.mem_cons] at hvR
        have hvV : v ∈ Gcl.vertices := by
          rcases hvR with hvr | h
          · rw [hvr]; exact hr'.1
          · exact ((mem_neighborsList Gcl r v).mp h).1
        have hv2 : v ∈ G₂.vertices := by
          change v ∈ keptVerts
          simp only [keptVerts, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
            decide_eq_true_eq, Graph.adjBool_eq_true_iff]
          refine ⟨hvV, Or.inr ⟨r, List.mem_toFinset.mp hr, ?_⟩⟩
          rcases hvR with hvr | h
          · exact Or.inl hvr
          · exact Or.inr ((mem_neighborsList Gcl r v).mp h).2
        refine ⟨hv2, ?_⟩
        rw [hdegG2 ⟨v, hv2⟩]
        rcases hvR with hvr | h
        · subst hvr
          rw [← degreeNat_eq_degree Gcl ⟨v, hr'.1⟩]; exact hr'.2.1
        · have h1 := (hiso ⟨r, hr'.1⟩ ⟨v, hvV⟩ ((mem_neighborsList Gcl r v).mp h).2).1
          rw [← degreeNat_eq_degree Gcl ⟨r, hr'.1⟩] at h1
          exact h1.trans hr'.2.1
      have hUle : U.card ≤
          (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card := by
        have hUne : U.Nonempty := Finset.card_pos.mp
          (by rw [hUcard]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos d))
        obtain ⟨u0, hu0⟩ := hUne
        have hu02 : u0 ∈ G₂.vertices := (hUinG2 u0 hu0).1
        refine Finset.card_le_card_of_injOn
          (fun v => if h : v ∈ U then ⟨v, (hUinG2 v h).1⟩ else ⟨u0, hu02⟩) ?_ ?_
        · intro v hv
          simp only [Finset.mem_coe] at hv ⊢
          simp only [hv, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hUinG2 v hv).2
        · intro v₁ hv₁ v₂ hv₂ heq
          simp only [Finset.mem_coe] at hv₁ hv₂
          simp only [hv₁, hv₂, ↓reduceDIte, Subtype.mk.injEq] at heq
          exact heq
      have hgt : 2 * k₁ + 1 ≤ xcnt * (d + 1) := by
        have hlt := Nat.lt_div_mul_add (a := 2 * k₁) (b := d + 1) (Nat.succ_pos d)
        have hmul : xcnt * (d + 1) = (2 * k₁) / (d + 1) * (d + 1) + (d + 1) := by
          simp [xcnt, Nat.add_mul]
        omega
      omega
  -- Equivalence: HasUCEASolution G₂.induced k₁ ↔ HasUCEASolutionOfSize Gcl.induced k₁ (d + 1)
  let liftV : {x // x ∈ G₂.vertices} → {x // x ∈ Gcl.vertices} :=
    fun x => ⟨x.1, hKV_sub_V x.1 x.2⟩
  have hliftInj : Function.Injective liftV := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  constructor
  · intro hsol2
    obtain ⟨F₂, hnd₂, hcard₂, hU₂⟩ := ucea_size_forced hmajG2 hsol2
    let F₁ : Finset (Sym2 {x // x ∈ Gcl.vertices}) := F₂.image (Sym2.map liftV)
    refine ⟨F₁, ?_, (Finset.card_image_le).trans hcard₂, ?_⟩
    · intro e he
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he
      induction e₂ using Sym2.ind with
      | _ a b =>
        change ¬ (s(liftV a, liftV b) : Sym2 _).IsDiag
        rw [Sym2.mk_isDiag_iff]
        intro h; exact hnd₂ s(a, b) he₂ (by simp [hliftInj h])
    · rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hU₂ ⊢
      have hadj_sup : ∀ a b : {x // x ∈ Gcl.vertices},
          (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).Adj a b ↔
            (∃ ha : a.1 ∈ keptVerts, ∃ hb : b.1 ∈ keptVerts,
              (G₂.induced ⊔ SimpleGraph.fromEdgeSet (F₂ : Set _)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
            (a.1 ∉ keptVerts ∧ b.1 ∉ keptVerts ∧ Gcl.induced.Adj a b) := by
        intro a b
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, F₁,
          Finset.mem_image]
        constructor
        · rintro (hab | ⟨⟨e₂, he₂, heq⟩, hne⟩)
          · by_cases ha : a.1 ∈ keptVerts
            · have hb : b.1 ∈ keptVerts := (hcomp_closed a.1 b.1 a.2 b.2 hab).mp ha
              exact Or.inl ⟨ha, hb,
                Or.inl ((inducedSubgraphList_adj_iff Gcl keptVerts ha hb).mpr hab)⟩
            · have hb : b.1 ∉ keptVerts := fun hb' =>
                ha ((hcomp_closed a.1 b.1 a.2 b.2 hab).mpr hb')
              exact Or.inr ⟨ha, hb, hab⟩
          · induction e₂ using Sym2.ind with
            | _ x y =>
              change s(liftV x, liftV y) = s(a, b) at heq
              simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have ha : a.1 ∈ keptVerts := by rw [← congrArg Subtype.val hx]; exact x.2
                have hb : b.1 ∈ keptVerts := by rw [← congrArg Subtype.val hy]; exact y.2
                have hax : (⟨a.1, ha⟩ : {z // z ∈ G₂.vertices}) = x :=
                  Subtype.ext (congrArg Subtype.val hx).symm
                have hby : (⟨b.1, hb⟩ : {z // z ∈ G₂.vertices}) = y :=
                  Subtype.ext (congrArg Subtype.val hy).symm
                left
                refine ⟨ha, hb, Or.inr ⟨?_, fun h => hne (Subtype.ext (Subtype.mk.inj h))⟩⟩
                rwa [hax, hby]
              · have ha : a.1 ∈ keptVerts := by rw [← congrArg Subtype.val hy]; exact y.2
                have hb : b.1 ∈ keptVerts := by rw [← congrArg Subtype.val hx]; exact x.2
                have hay : (⟨a.1, ha⟩ : {z // z ∈ G₂.vertices}) = y :=
                  Subtype.ext (congrArg Subtype.val hy).symm
                have hbx : (⟨b.1, hb⟩ : {z // z ∈ G₂.vertices}) = x :=
                  Subtype.ext (congrArg Subtype.val hx).symm
                left
                refine ⟨ha, hb, Or.inr ⟨?_, fun h => hne (Subtype.ext (Subtype.mk.inj h))⟩⟩
                rw [hay, hbx, Sym2.eq_swap]; exact he₂
        · rintro (⟨ha, hb, hab2 | ⟨hF2, hne2⟩⟩ | ⟨_, _, hab⟩)
          · exact Or.inl ((inducedSubgraphList_adj_iff Gcl keptVerts ha hb).mp hab2)
          · exact Or.inr ⟨⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), hF2, rfl⟩,
              fun h => hne2 (Subtype.ext (Subtype.mk.inj h))⟩
          · exact Or.inl hab
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u v w huw huv hvw
        rw [hadj_sup] at huv hvw ⊢
        rcases huv with ⟨hu, hv, huv2⟩ | ⟨hu, hv, huv1⟩
        · rcases hvw with ⟨_, hw, hvw2⟩ | ⟨hv', _, _⟩
          · exact Or.inl ⟨hu, hw, isClusterGraph_iff_adj_trans.mp hU₂.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
              ⟨w.1, hw⟩ (fun h => huw (Subtype.ext (Subtype.mk.inj h))) huv2 hvw2⟩
          · exact absurd hv hv'
        · rcases hvw with ⟨hv', _, _⟩ | ⟨_, hw, hvw1⟩
          · exact absurd hv' hv
          · exact Or.inr ⟨hu, hw, isClusterGraph_iff_adj_trans.mp hcl u v w huw huv1 hvw1⟩
      · intro v
        by_cases hv : v.1 ∈ keptVerts
        · have hdegEq : (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).degree v =
              (G₂.induced ⊔ SimpleGraph.fromEdgeSet (F₂ : Set _)).degree ⟨v.1, hv⟩ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij
              (fun u hu =>
                have huK : u.1 ∈ keptVerts := by
                  simp only [SimpleGraph.mem_neighborFinset, hadj_sup] at hu
                  rcases hu with ⟨_, hb, _⟩ | ⟨hv', _, _⟩
                  · exact hb
                  · exact absurd hv hv'
                ⟨u.1, huK⟩) ?_ ?_ ?_
            · intro u hu
              simp only [SimpleGraph.mem_neighborFinset, hadj_sup] at hu ⊢
              rcases hu with ⟨_, hb, huv2⟩ | ⟨hv', _, _⟩
              · exact huv2
              · exact absurd hv hv'
            · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro u hu
              simp only [SimpleGraph.mem_neighborFinset] at hu
              refine ⟨⟨u.1, hKV_sub_V u.1 u.2⟩, ?_, Subtype.ext rfl⟩
              simp only [SimpleGraph.mem_neighborFinset, hadj_sup]
              exact Or.inl ⟨hv, u.2, hu⟩
          have h2 : (G₂.induced ⊔ SimpleGraph.fromEdgeSet (F₂ : Set _)).degree ⟨v.1, hv⟩ + 1 =
              d + 1 := by
            convert hU₂.2 ⟨v.1, hv⟩
          exact (congrArg (· + 1) (by convert hdegEq)).trans h2
        · have hdv : Gcl.induced.degree v = d := by
            by_contra hne
            apply hv
            simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨v.2, Or.inl (by rw [degreeNat_eq_degree Gcl v]; exact hne)⟩
          have hdegEq : (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).degree v =
              Gcl.induced.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext u
            simp only [SimpleGraph.mem_neighborFinset, hadj_sup]
            constructor
            · rintro (⟨hv', _, _⟩ | ⟨_, _, huv⟩)
              · exact absurd hv' hv
              · exact huv
            · intro huv
              have hu : u.1 ∉ keptVerts :=
                fun hu' => hv ((hcomp_closed v.1 u.1 v.2 u.2 huv).mpr hu')
              exact Or.inr ⟨hv, hu, huv⟩
          exact congrArg (· + 1) (by convert hdegEq.trans hdv)
  · rintro ⟨F₁, hnd₁, hcard₁, hU₁⟩
    rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hU₁
    let F₁' : Finset (Sym2 {x // x ∈ Gcl.vertices}) :=
      F₁.filter fun e => e ∉ Gcl.induced.edgeSet
    have hF₁'_eq : Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁' : Set _) =
        Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _) := by
      ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, F₁',
        Finset.mem_filter, SimpleGraph.mem_edgeSet]
      tauto
    have hF₁'_inKV : ∀ e ∈ F₁', ∀ v : {x // x ∈ Gcl.vertices}, v ∈ e → v.1 ∈ keptVerts := by
      intro e he v hve
      by_contra hvNot
      have hdv : Gcl.induced.degree v = d := by
        by_contra hne
        apply hvNot
        simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨v.2, Or.inl (by rw [degreeNat_eq_degree Gcl v]; exact hne)⟩
      simp only [F₁', Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro h; subst h; exact hnd₁ s(a, a) he.1 (by simp)
        have hgt : Gcl.induced.degree v <
            (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro w hw
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj] at hw ⊢
            exact Or.inl hw
          · intro heq
            rcases Sym2.mem_iff.mp hve with hva | hvb
            · subst hva
              have hbMem : b ∈
                  (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).neighborFinset v := by
                simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj,
                  SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
                exact Or.inr ⟨he.1, hab⟩
              rw [← heq, SimpleGraph.mem_neighborFinset] at hbMem
              exact he.2 hbMem
            · subst hvb
              have haMem : a ∈
                  (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).neighborFinset v := by
                simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj,
                  SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
                exact Or.inr ⟨by rw [Sym2.eq_swap]; exact he.1, Ne.symm hab⟩
              rw [← heq, SimpleGraph.mem_neighborFinset] at haMem
              exact he.2 haMem.symm
        have hdv' : (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).degree v + 1 = d + 1 := by
          convert hU₁.2 v
        omega
    let F₂ : Finset (Sym2 {x // x ∈ G₂.vertices}) :=
      Finset.univ.filter fun e => Sym2.map liftV e ∈ F₁'
    refine ⟨F₂, ?_, ?_, d + 1, ?_⟩
    · intro e he
      simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have h1 := hnd₁ _ (Finset.mem_filter.mp he).1
      induction e using Sym2.ind with
      | _ a b =>
        change ¬ (s(liftV a, liftV b) : Sym2 _).IsDiag at h1
        rw [Sym2.mk_isDiag_iff] at h1 ⊢
        intro h; subst h; exact h1 rfl
    · have hle : F₂.card ≤ F₁'.card := by
        refine Finset.card_le_card_of_injOn (Sym2.map liftV) ?_ ?_
        · intro e he
          simp only [Finset.mem_coe] at he ⊢
          exact (Finset.mem_filter.mp he).2
        · intro _ _ _ _ h; exact Sym2.map.injective hliftInj h
      exact hle.trans ((Finset.card_filter_le _ _).trans hcard₁)
    · rw [isUniformClusterGraphOfSize_iff_cluster_and_deg]
      have hadj2 : ∀ a b : {x // x ∈ G₂.vertices},
          (G₂.induced ⊔ SimpleGraph.fromEdgeSet (F₂ : Set _)).Adj a b ↔
            (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).Adj (liftV a) (liftV b) := by
        intro a b
        rw [← hF₁'_eq]
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, F₂,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hab | ⟨hF, hne⟩)
          · exact Or.inl ((inducedSubgraphList_adj_iff Gcl keptVerts a.2 b.2).mp hab)
          · exact Or.inr ⟨hF, fun h => hne (hliftInj h)⟩
        · rintro (hab | ⟨hF, hne⟩)
          · exact Or.inl ((inducedSubgraphList_adj_iff Gcl keptVerts a.2 b.2).mpr hab)
          · exact Or.inr ⟨hF, fun h => hne (congrArg liftV h)⟩
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u v w huw huv hvw
        rw [hadj2] at huv hvw ⊢
        exact isClusterGraph_iff_adj_trans.mp hU₁.1 (liftV u) (liftV v) (liftV w)
          (fun h => huw (hliftInj h)) huv hvw
      · intro v
        have hdegEq : (G₂.induced ⊔ SimpleGraph.fromEdgeSet (F₂ : Set _)).degree v =
            (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).degree (liftV v) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun u _ => liftV u) ?_ ?_ ?_
          · intro u hu
            simp only [SimpleGraph.mem_neighborFinset] at hu ⊢
            exact (hadj2 v u).mp hu
          · intro _ _ _ _ h; exact hliftInj h
          · intro u hu
            simp only [SimpleGraph.mem_neighborFinset, ← hF₁'_eq, SimpleGraph.sup_adj,
              SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hu
            have huK : u.1 ∈ keptVerts := by
              rcases hu with huv | ⟨hF, _⟩
              · exact (hcomp_closed v.1 u.1 (hKV_sub_V v.1 v.2) u.2 huv).mp v.2
              · exact hF₁'_inKV s(liftV v, u) hF u (by simp)
            refine ⟨⟨u.1, huK⟩, ?_, Subtype.ext rfl⟩
            simp only [SimpleGraph.mem_neighborFinset]
            rw [hadj2, ← hF₁'_eq]
            exact hu
        have h1 : (Gcl.induced ⊔ SimpleGraph.fromEdgeSet (F₁ : Set _)).degree (liftV v) + 1 =
            d + 1 := by
          convert hU₁.2 (liftV v)
        exact (congrArg (· + 1) (by convert hdegEq)).trans h1

/-- Correctness, parameter bound, and `≤ 5k` vertex bound of `uceaKernelRaw`. -/
theorem uceaKernelRaw_spec (x : Graph × ℕ) :
    (uceaKernelRaw x ∈ UCEA ↔ x ∈ UCEA) ∧
    (uceaKernelRaw x).2 ≤ x.2 ∧
    (1 ≤ x.2 → (uceaKernelRaw x).1.distinctVertices.length ≤ 5 * x.2) ∧
    (uceaKernelRaw x).1.distinctVertices.length ≤ 5 * x.2 + 3 := by
  classical
  rcases x with ⟨G, k⟩
  set G₀ := normalizeGraph G
  have hG₀ : IsCanonicalGraph G₀ := isCanonicalGraph_normalizeGraph G
  have hdv₀ := isCanonicalGraph_distinctVertices hG₀
  have hiso0 : (G₀, k) ∈ UCEA ↔ (G, k) ∈ UCEA :=
    UCEA_iso_invariant G₀ G k ⟨normalizeGraphIso G⟩
  have hP3 : (graphP3, 0) ∉ UCEA := graphP3_notMem_zero_all_problems.2.2.2.2.2
  have hK2 : (graphK2, 0) ∈ UCEA := (graphK2_mem_all_problems 0).2.2.2.2.2
  have hP3len : graphP3.distinctVertices.length = 3 := by decide
  have hK2len : graphK2.distinctVertices.length = 2 := by decide
  unfold uceaKernelRaw
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hU : isUniformClusterBool G₀ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hU)]
      have hU' := (isUniformClusterBool_eq_true_iff G₀).mp hU
      have hmem0 : (G₀, 0) ∈ UCEA := ⟨∅, by simp, by simp, by simpa using hU'⟩
      have hK0 : (graphK0, 0) ∈ UCEA :=
        ⟨∅, by simp, by simp, by simpa using graphK0_isUniformClusterGraph⟩
      refine ⟨by rw [← hiso0]; exact ⟨fun _ => hmem0, fun _ => hK0⟩, le_rfl,
        fun h => by omega, by decide⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hU)]
      have hnot0 : (G₀, 0) ∉ UCEA := by
        rintro ⟨F, _, hFc, hUg⟩
        obtain rfl : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hFc)
        exact hU ((isUniformClusterBool_eq_true_iff G₀).mpr (by simpa using hUg))
      refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hnot0⟩, le_rfl,
        fun h => by omega, by decide⟩
  · have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbeq0]; decide))]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hd1 : uceaDecideLe1 G₀ = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd1)]
        have hyes := (uceaDecideLe1_eq_true_iff G₀).mp hd1
        refine ⟨by rw [← hiso0]; exact ⟨fun _ => hyes, fun _ => hK2⟩, by omega,
          fun _ => by decide, by decide⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd1)]
        have hno : (G₀, 1) ∉ UCEA := fun h => hd1 ((uceaDecideLe1_eq_true_iff G₀).mpr h)
        refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩, by omega,
          fun _ => by decide, by decide⟩
    · have hk2 : 2 ≤ k := by omega
      have hbeq1 : (k == 1) = false := beq_false_of_ne hk1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbeq1]; decide))]
      by_cases hnle : G₀.vertices.length ≤ 4 * k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hnle))]
        refine ⟨hiso0, le_rfl, fun _ => by rw [hdv₀]; omega, by rw [hdv₀]; omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [decide_eq_false hnle]; decide))]
        have hn : 4 * k + 1 ≤ G₀.vertices.length := by omega
        cases hmv : findMajorityVertex G₀ k with
        | none =>
          dsimp only
          have hno : (G₀, k) ∉ UCEA := by
            rintro ⟨F, _, hcard, c, hU⟩
            have hmaj : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                G₀.induced.degree v ≠ c - 1).card ≤ 2 * k := by
              have hsubT : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                  G₀.induced.degree v ≠ c - 1) ⊆ touchedVertices F := by
                intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                by_contra hnt
                have hd := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
                rw [degree_sup_fromEdgeSet_eq_of_notMem_touched G₀.induced F hnt] at hd
                exact hv (by omega)
              exact (Finset.card_le_card hsubT).trans ((card_touchedVertices_le F).trans (by omega))
            have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
              rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
              (p := fun v => G₀.induced.degree v = c - 1)
            simp only [Finset.card_univ, hcardV] at hpart
            simp only [ne_eq] at hmaj
            have hpos : 0 < (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                G₀.induced.degree v = c - 1).card := by omega
            obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hnone := List.find?_eq_none.mp hmv v.1 (Graph.mem_distinctVertices.mpr v.2)
            apply hnone
            rw [decide_eq_true_eq, nonDegCount_eq_card_filter, degreeNat_eq_degree G₀ v, hv]
            simpa only [ne_eq] using hmaj
          refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
            Nat.zero_le k, fun _ => by rw [hP3len]; omega,
            by rw [hP3len]; omega⟩
        | some v₀ =>
          dsimp only
          set d := degreeNat G₀ v₀
          set Gcl := closeComponents G₀
          set w := Gcl.edges.length - G₀.edges.length
          have hv₀_pred := List.find?_some hmv
          rw [decide_eq_true_eq, nonDegCount_eq_card_filter] at hv₀_pred
          have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
            rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
            (p := fun v => G₀.induced.degree v = d)
          simp only [Finset.card_univ, hcardV] at hpart
          have hv₀_pred' : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              ¬ G₀.induced.degree v = d).card ≤ 2 * k := by
            simpa only [ne_eq] using hv₀_pred
          have hmaj₀ : 2 * k + 1 ≤
              (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                G₀.induced.degree v = d).card := by omega
          have hforced₀ : (G₀, k) ∈ UCEA ↔ HasUCEASolutionOfSize G₀.induced k (d + 1) :=
            ⟨ucea_size_forced hmaj₀, fun h => hasUCEASolution_iff_exists_size.mpr ⟨d + 1, h⟩⟩
          have hcl_safe := closeComponents_safe hG₀ k (d + 1)
          have hGcl : IsCanonicalGraph Gcl := isCanonicalGraph_closeComponents hG₀
          have hclGcl : IsClusterGraph Gcl.induced := closeComponents_isCluster hG₀
          by_cases hkw : k < w
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hkw))]
            have hno : (G₀, k) ∉ UCEA := by
              intro h
              have hwle : w ≤ k := (hcl_safe.2.mp (hforced₀.mp h)).1
              omega
            refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
              Nat.zero_le k, fun _ => by dsimp only; rw [hP3len]; omega,
              by dsimp only; rw [hP3len]; omega⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [decide_eq_false hkw]; decide))]
            have hwle : w ≤ k := Nat.le_of_not_lt hkw
            set k₁ := k - w
            have hiff1 : (G₀, k) ∈ UCEA ↔ HasUCEASolutionOfSize Gcl.induced k₁ (d + 1) := by
              rw [hforced₀, hcl_safe.2]; exact ⟨And.right, fun h => ⟨hwle, h⟩⟩
            by_cases heea1 : (Gcl.vertices.any fun v =>
                decide (d < degreeNat Gcl v) || decide (degreeNat Gcl v + k₁ < d)) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true heea1)]
              have hno : (G₀, k) ∉ UCEA := by
                intro h
                have hsol := hiff1.mp h
                simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at heea1
                obtain ⟨v, hv, hbad⟩ := heea1
                have hb := eea1_safe hsol ⟨v, hv⟩
                rw [← degreeNat_eq_degree Gcl ⟨v, hv⟩] at hb
                dsimp only at hb
                omega
              refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
                Nat.zero_le k, fun _ => by dsimp only; rw [hP3len]; omega,
                by dsimp only; rw [hP3len]; omega⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false heea1)]
              have hdeg_le : ∀ v : {x // x ∈ Gcl.vertices}, Gcl.induced.degree v ≤ d := by
                intro v
                rw [← degreeNat_eq_degree Gcl v]
                by_contra hgt
                apply heea1
                rw [List.any_eq_true]
                exact ⟨v.1, v.2, by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega⟩
              by_cases heea2 : 2 * k₁ < nonDegCount Gcl d
              · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true heea2))]
                have hno : (G₀, k) ∉ UCEA := by
                  intro h
                  have hle := eea2_safe (hiff1.mp h)
                  rw [nonDegCount_eq_card_filter] at heea2
                  omega
                refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
                  Nat.zero_le k, fun _ => by dsimp only; rw [hP3len]; omega,
                  by dsimp only; rw [hP3len]; omega⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [decide_eq_false heea2]; decide))]
                have hnondeg : (Finset.univ.filter fun v : {x // x ∈ Gcl.vertices} =>
                    Gcl.induced.degree v ≠ d).card ≤ 2 * k₁ := by
                  rw [← nonDegCount_eq_card_filter]; omega
                by_cases hcase1 : k₁ < d
                · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hcase1))]
                  by_cases heea5 : (Gcl.vertices.any fun v => decide (degreeNat Gcl v < d)) = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true heea5)]
                    have hno : (G₀, k) ∉ UCEA := by
                      intro h
                      simp only [List.any_eq_true, decide_eq_true_eq] at heea5
                      obtain ⟨v, hv, hlt⟩ := heea5
                      rw [degreeNat_eq_degree Gcl ⟨v, hv⟩] at hlt
                      exact eea5_safe hclGcl hcase1 hlt (hiff1.mp h)
                    refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
                      Nat.zero_le k, fun _ => by dsimp only; rw [hP3len]; omega,
                      by dsimp only; rw [hP3len]; omega⟩
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false heea5)]
                    have hall : ∀ v : {x // x ∈ Gcl.vertices}, Gcl.induced.degree v = d := by
                      intro v
                      have hle := hdeg_le v
                      have hge : d ≤ Gcl.induced.degree v := by
                        rw [← degreeNat_eq_degree Gcl v]
                        by_contra hlt
                        apply heea5
                        rw [List.any_eq_true]
                        exact ⟨v.1, v.2, by simp only [decide_eq_true_eq]; omega⟩
                      omega
                    have hUcl : IsUniformClusterGraphOfSize Gcl.induced (d + 1) :=
                      isUniformClusterGraphOfSize_iff_cluster_and_deg.mpr
                        ⟨hclGcl, fun v => by rw [hall v]⟩
                    have hyes : (G₀, k) ∈ UCEA :=
                      hiff1.mpr ⟨∅, by simp, Nat.zero_le _, by simpa using hUcl⟩
                    refine ⟨by rw [← hiso0]; exact ⟨fun _ => hyes, fun _ => hK2⟩,
                      Nat.zero_le k, fun _ => by dsimp only; rw [hK2len]; omega,
                      by dsimp only; rw [hK2len]; omega⟩
                · rw [ite_eq_right_of_eq_false _ _
                    (eq_false (by rw [decide_eq_false hcase1]; decide))]
                  have hd_le : d ≤ k₁ := Nat.le_of_not_lt hcase1
                  have hn₁ : 4 * k₁ + 1 ≤ Gcl.vertices.length := by
                    change 4 * k₁ + 1 ≤ G₀.vertices.length; omega
                  have hcase2 := eea4_case2_correct_and_bound hGcl hclGcl hdeg_le hnondeg hn₁
                    hk2 (Nat.sub_le k w) hd_le
                  refine ⟨?_, Nat.sub_le k w, fun _ => hcase2.1, hcase2.1.trans (by omega)⟩
                  rw [← hiso0, hiff1]
                  exact hcase2.2


end Papers.arxiv_2404_10023
