module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2401_09585.Defs
public import Papers.arxiv_2401_09585.MetricGraphGirth
public import Papers.arxiv_2401_09585.PermCycles
public import Papers.arxiv_2401_09585.RandomExpansion
public import Papers.arxiv_2401_09585.RandomGraph
public import Papers.arxiv_2401_09585.SmallClusters
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Cluster Case and Edge-Disjoint Paths (Section 3.2, Case 2)

This module formalizes Claim 3.12 (`clm:paths`), Section 3.2 Case 2 (large clusters), and the
combined Section 3.2 canonical lower bound of Yu Chen and Zihan Tan, *Lower Bounds on
$0$-Extension with Steiner Nodes* (`arXiv:2401.09585`):

1. **Claim 3.12 (`clm:paths`)**: when the union `V'` of large clusters (`|F| ≥ n^(0.1)`) has size
   `≥ 0.1 n`, Menger's theorem (`Cslib.Algorithms.Lean.MaxFlow.Menger`) on an `s`–`t` augmentation
   of the high-girth graph `G` extracts `k / 4` pairwise edge-disjoint simple paths in `G` from
   distinct terminals to distinct vertices of `V'`.
2. **Section 3.2, Case 2 (`canonical_cost_ge_case2`)**: at most `n^(0.93) ≤ k / 40` terminals lie
   within distance `⌊log₂ n / 100⌋` of the `≤ n^(0.9)` large-cluster centers, so at least `k / 5`
   paths contribute `> log₂ n / 100` to the canonical cost.
3. **Combined Section 3.2 bound (`canonical_cost_ge`)**: merging Case 1 (`SmallClusters.lean`) and
   Case 2 yields `cs.toSteiner.cost ≥ (ε / 600) · n · log₂ (log₂ n)` for every canonical solution
   of size `≤ L`.

## Main results

* `Papers.arxiv_2401_09585.card_permMultiGraph_interedges_le_G_cut`: cut-size comparison between
  the 6-regular permutation multigraph and any subgraph `G ≤ permSimpleGraph σ`.
* `Papers.arxiv_2401_09585.claim_3_12_edgeDisjoint_paths` (Claim 3.12, `clm:paths`): existence
  of `T.card / 4` pairwise edge-disjoint paths in `G` from distinct terminals to distinct vertices
  of `V'`.
* `Papers.arxiv_2401_09585.dist_le_sum_edges_toFinset`: triangle inequality along a simple path
  for any semi-metric.
* `Papers.arxiv_2401_09585.canonical_cost_ge_case2` and
  `Papers.arxiv_2401_09585.canonical_cost_ge`: Section 3.2 Case 2 and combined canonical lower
  bound.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph Equiv
open scoped Nat

/-! ### Claim 3.12 (`clm:paths`) and Section 3.2, Case 2 -/

section Case2LargeClusters

/-- Every multiedge in `(permMultiGraph σ).interedges A Aᶜ` is either a bad multiedge, a deleted
edge in `E(G') \ E(G)`, or a unique simple edge of `G` crossing `(A, Aᶜ)`. -/
theorem card_permMultiGraph_interedges_le_G_cut {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    #((permMultiGraph σ).interedges A Aᶜ) ≤
      #{e ∈ G.edgeFinset | ∃ u ∈ A, ∃ v ∈ Aᶜ, e = s(u, v)} +
      badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card := by
  classical
  let tag : Fin n × (Fin 3 × Bool) → Fin n × Fin 3 := fun p ↦
    if p.2.2 then ((permMultiGraph σ).neighbor p.1 p.2, p.2.1) else (p.1, p.2.1)
  have htag_sym2 : ∀ p : Fin n × (Fin 3 × Bool),
      s((tag p).1, σ (tag p).2 (tag p).1) = s(p.1, (permMultiGraph σ).neighbor p.1 p.2) := by
    intro ⟨u, k, b⟩
    cases b with
    | false =>
      simp [tag, permMultiGraph_neighbor_false]
    | true =>
      have hnb : (permMultiGraph σ).neighbor u (k, true) = (σ k).symm u :=
        permMultiGraph_neighbor_true σ u k
      simp [tag, hnb, Sym2.eq_swap]
  have htag_inj : Set.InjOn tag (((permMultiGraph σ).interedges A Aᶜ) : Set _) := by
    rintro ⟨u₁, k₁, b₁⟩ hp₁ ⟨u₂, k₂, b₂⟩ hp₂ hEq
    have h1 := Cslib.RotationMap.mem_interedges.mp (mem_coe.mp hp₁)
    have h2 := Cslib.RotationMap.mem_interedges.mp (mem_coe.mp hp₂)
    cases b₁ <;> cases b₂
    · simp only [tag, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
      exact Prod.ext hEq.1 (Prod.ext hEq.2 rfl)
    · simp only [tag, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
      exact absurd (hEq.1 ▸ h1.1) (mem_compl.mp h2.2)
    · simp only [tag, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
      exact absurd (hEq.1.symm ▸ h2.1) (mem_compl.mp h1.2)
    · simp only [tag, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨hnb_eq, rfl⟩
      rw [permMultiGraph_neighbor_true, permMultiGraph_neighbor_true] at hnb_eq
      exact Prod.ext ((σ k₁).symm.injective hnb_eq) rfl
  let I := (permMultiGraph σ).interedges A Aᶜ
  let I_bad := I.filter fun p ↦ tag p ∈ badMultiEdgeSet σ
  let I_del := I.filter fun p ↦
    tag p ∉ badMultiEdgeSet σ ∧ s(p.1, (permMultiGraph σ).neighbor p.1 p.2) ∉ G.edgeFinset
  let I_G := I.filter fun p ↦
    tag p ∉ badMultiEdgeSet σ ∧ s(p.1, (permMultiGraph σ).neighbor p.1 p.2) ∈ G.edgeFinset
  have hcov : I ⊆ I_G ∪ I_bad ∪ I_del := by
    intro p hp
    by_cases h1 : tag p ∈ badMultiEdgeSet σ
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : s(p.1, (permMultiGraph σ).neighbor p.1 p.2) ∈ G.edgeFinset
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h1, h2⟩)
  have hbad_le : I_bad.card ≤ badMultiEdgeCount σ := by
    rw [badMultiEdgeCount_eq_card]
    refine Finset.card_le_card_of_injOn tag
      (fun p hp ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp hp)).2)
      (fun p₁ hp₁ p₂ hp₂ h ↦
        htag_inj (mem_coe.mpr (mem_filter.mp (mem_coe.mp hp₁)).1)
          (mem_coe.mpr (mem_filter.mp (mem_coe.mp hp₂)).1) h)
  have hsym_inj : ∀ {S : Finset (Fin n × (Fin 3 × Bool))},
      S ⊆ I → (∀ p ∈ S, tag p ∉ badMultiEdgeSet σ) →
      Set.InjOn (fun p : Fin n × (Fin 3 × Bool) ↦ s(p.1, (permMultiGraph σ).neighbor p.1 p.2))
        (S : Set _) := by
    intro S hSI hnotb p₁ hp₁ p₂ hp₂ hEq
    have h1 : tag p₁ ∉ badMultiEdgeSet σ := hnotb p₁ (mem_coe.mp hp₁)
    have htag_eq : tag p₂ = tag p₁ := eq_of_sym2_eq_of_not_mem_badMultiEdgeSet h1
      ((htag_sym2 p₂).trans (hEq.symm.trans (htag_sym2 p₁).symm))
    exact (htag_inj (mem_coe.mpr (hSI (mem_coe.mp hp₂)))
      (mem_coe.mpr (hSI (mem_coe.mp hp₁))) htag_eq).symm
  have hdel_le : I_del.card ≤ ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, (permMultiGraph σ).neighbor p.1 p.2)) ?_
      (hsym_inj (filter_subset _ _) fun _ hp ↦ (mem_filter.mp hp).2.1)
    intro p hp
    obtain ⟨_, hnotb, hnotG⟩ := mem_filter.mp (mem_coe.mp hp)
    have hadj : s((tag p).1, σ (tag p).2 (tag p).1) ∈ (permSimpleGraph σ).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (adj_of_not_mem_badMultiEdgeSet hnotb)
    rw [htag_sym2 p] at hadj
    exact mem_coe.mpr (mem_sdiff.mpr ⟨hadj, hnotG⟩)
  have hG_le : I_G.card ≤ #{e ∈ G.edgeFinset | ∃ u ∈ A, ∃ v ∈ Aᶜ, e = s(u, v)} := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, (permMultiGraph σ).neighbor p.1 p.2)) ?_
      (hsym_inj (filter_subset _ _) fun _ hp ↦ (mem_filter.mp hp).2.1)
    intro p hp
    obtain ⟨hpI, _, hpG⟩ := mem_filter.mp (mem_coe.mp hp)
    have hmem := Cslib.RotationMap.mem_interedges.mp hpI
    exact mem_coe.mpr (mem_filter.mpr ⟨hpG, p.1, hmem.1, (permMultiGraph σ).neighbor p.1 p.2,
      hmem.2, rfl⟩)
  have h1 := card_le_card hcov
  have h2 := card_union_le (I_G ∪ I_bad) I_del
  have h3 := card_union_le I_G I_bad
  change I.card ≤ _
  omega

/-- Augmented `s`–`t` simple graph `Ĝ` on `Fin n ⊕ Bool` connecting `s = inr false` to every
terminal in `T`, `t = inr true` to every vertex in `V'`, and copying `G` on `inl`
(`main.tex` line 563). -/
private def augGraph {n : ℕ} (G : SimpleGraph (Fin n)) (T V' : Finset (Fin n)) :
    SimpleGraph (Fin n ⊕ Bool) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr false, Sum.inl u => u ∈ T
    | Sum.inl u, Sum.inr false => u ∈ T
    | Sum.inl u, Sum.inr true => u ∈ V'
    | Sum.inr true, Sum.inl u => u ∈ V'
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact G.adj_symm h
      | inr b => cases b <;> exact h
    | inr b =>
      cases y with
      | inl v => cases b <;> exact h
      | inr c => cases b <;> cases c <;> exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr b => cases b <;> exact h⟩

/-- Extract an interior `G`-walk from a path in `augGraph G T V'` connecting `s` to `t`. -/
private theorem extract_G_path_of_augGraph {n : ℕ} {G : SimpleGraph (Fin n)} {T V' : Finset (Fin n)}
    {w : (augGraph G T V').Walk (Sum.inr false) (Sum.inr true)} (hw : w.IsPath) :
    ∃ (u v : Fin n) (p : G.Walk u v),
      u ∈ T ∧ v ∈ V' ∧ p.IsPath ∧
      s(Sum.inr false, Sum.inl u) ∈ w.edges ∧
      s(Sum.inl v, Sum.inr true) ∈ w.edges ∧
      ∀ e ∈ p.edges, e.map Sum.inl ∈ w.edges := by
  have hlift : ∀ {a b : Fin n} (q : (augGraph G T V').Walk (Sum.inl a) (Sum.inl b)),
      (∀ x ∈ q.support, ∃ z : Fin n, x = Sum.inl z) →
      ∃ p : G.Walk a b, p.edges.map (Sym2.map Sum.inl) = q.edges ∧
        p.support.map Sum.inl = q.support := by
    intro a b q hsup
    generalize ha : (Sum.inl a : Fin n ⊕ Bool) = s at q hsup
    generalize hb : (Sum.inl b : Fin n ⊕ Bool) = t at q hsup
    induction q generalizing a b with
    | nil =>
      have hab : a = b := Sum.inl.inj (ha.trans hb.symm)
      subst hab
      exact ⟨Walk.nil, rfl, by simp [ha]⟩
    | @cons x y z hadj rest ih =>
      subst ha
      have hy_mem : y ∈ (Walk.cons hadj rest).support := by simp [Walk.support_cons]
      obtain ⟨y', rfl⟩ := hsup y hy_mem
      have hadjG : G.Adj a y' := hadj
      obtain ⟨p', hpe, hps⟩ :=
        ih rfl hb (fun w hw' ↦ hsup w (by simp [Walk.support_cons, hw']))
      exact ⟨Walk.cons hadjG p', by simp [Walk.edges_cons, hpe], by simp [Walk.support_cons, hps]⟩
  cases hw_eq : w with
  | @cons _ y _ hadj1 q1 =>
    cases y with
    | inr b => cases b <;> exact False.elim hadj1
    | inl u =>
      have huT : u ∈ T := hadj1
      cases hrev : q1.reverse with
      | @cons _ z _ hadj2 q2 =>
        cases z with
        | inr b => cases b <;> exact False.elim hadj2
        | inl v =>
          have hvV : v ∈ V' := hadj2
          have hq1_eq : q1 = q2.reverse.append hadj2.symm.toWalk := by
            have := congrArg Walk.reverse hrev
            simpa [Walk.reverse_cons] using this
          have hq2_nd : (Walk.cons hadj1 q1).support.Nodup := hw_eq ▸ hw.support_nodup
          have hsup_q2 : ∀ x ∈ q2.reverse.support, ∃ m : Fin n, x = Sum.inl m := by
            intro x hx
            cases x with
            | inl m => exact ⟨m, rfl⟩
            | inr b =>
              cases b
              · exfalso
                rw [Walk.support_cons, List.nodup_cons] at hq2_nd
                have hx_q1 : Sum.inr false ∈ q1.support := by
                  rw [hq1_eq, Walk.support_append]
                  exact List.mem_append_left _ hx
                exact hq2_nd.1 hx_q1
              · exfalso
                have hnd_rev : q1.reverse.support.Nodup := by
                  rw [Walk.support_reverse, List.nodup_reverse]
                  rw [Walk.support_cons, List.nodup_cons] at hq2_nd
                  exact hq2_nd.2
                rw [hrev, Walk.support_cons, List.nodup_cons] at hnd_rev
                have hx_q2 : Sum.inr true ∈ q2.support := by
                  rwa [Walk.support_reverse, List.mem_reverse] at hx
                exact hnd_rev.1 hx_q2
          obtain ⟨p, hpe, hps⟩ := hlift q2.reverse hsup_q2
          have hp_path : p.IsPath := by
            refine Walk.IsPath.mk' ?_
            have hq2_sup_nd : q2.reverse.support.Nodup := by
              rw [Walk.support_reverse, List.nodup_reverse]
              have hnd_rev : q1.reverse.support.Nodup := by
                rw [Walk.support_reverse, List.nodup_reverse]
                rw [Walk.support_cons, List.nodup_cons] at hq2_nd
                exact hq2_nd.2
              rw [hrev, Walk.support_cons, List.nodup_cons] at hnd_rev
              exact hnd_rev.2
            rw [← hps] at hq2_sup_nd
            exact List.Nodup.of_map Sum.inl hq2_sup_nd
          refine ⟨u, v, p, huT, hvV, hp_path, ?_, ?_, ?_⟩
          · simp [Walk.edges_cons]
          · rw [Walk.edges_cons, hq1_eq, Walk.edges_append]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))
          · intro e he
            rw [Walk.edges_cons, hq1_eq, Walk.edges_append]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
            rw [← hpe]
            exact List.mem_map_of_mem he

/-- **Claim 3.12 (`clm:paths`, `main.tex` line 559)**: under conductance `≥ 1 / 12`, deletion/bad
multiedge budget `≤ T.card / 12`, `|V'| ≥ 0.1 n`, and `10 * |T| ≤ n`, there exist `T.card / 4`
pairwise edge-disjoint simple paths in `G` connecting distinct terminals in `T` to distinct
vertices in `V'`. -/
theorem claim_3_12_edgeDisjoint_paths {n : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)}
    (hΦ : 1 / 12 ≤ permConductance σ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {T V' : Finset (Fin n)}
    (hdel : badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
      T.card / 12)
    (hV' : (1 / 10 : ℝ) * (n : ℝ) ≤ (V'.card : ℝ))
    (hTn : 10 * T.card ≤ n) :
    ∃ (a b : Fin (T.card / 4) → Fin n) (P : ∀ i, G.Walk (a i) (b i)),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ T) ∧ (∀ i, b i ∈ V') ∧ (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ ∀ e ∈ (P i).edges, e ∉ (P j).edges := by
  classical
  let Gaug := augGraph G T V'
  let s : Fin n ⊕ Bool := Sum.inr false
  let t : Fin n ⊕ Bool := Sum.inr true
  have hreach : Gaug.IsEdgeReachable ((T.card / 4 : ℕ) : ℕ∞) s t := by
    intro C hC_lt
    by_contra hnot
    have hC_fin : C.Finite := Set.toFinite C
    let Cfin : Finset (Sym2 (Fin n ⊕ Bool)) := hC_fin.toFinset
    have hCcard_lt : Cfin.card < T.card / 4 := by
      have h1 : (Cfin.card : ℕ∞) = C.encard := by
        simpa [Cfin] using (Set.encard_coe_eq_coe_finsetCard Cfin).symm
      rw [← h1] at hC_lt
      exact Nat.cast_lt.mp hC_lt
    let A : Finset (Fin n) :=
      Finset.univ.filter fun u ↦ (Gaug.deleteEdges C).Reachable s (Sum.inl u)
    let C_s : Finset (Sym2 (Fin n ⊕ Bool)) := (T \ A).image fun u ↦ s(s, Sum.inl u)
    let C_t : Finset (Sym2 (Fin n ⊕ Bool)) := (V' ∩ A).image fun v ↦ s(Sum.inl v, t)
    let E_A : Finset (Sym2 (Fin n)) :=
      G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ v ∈ Aᶜ, e = s(u, v)
    let C_G : Finset (Sym2 (Fin n ⊕ Bool)) := E_A.image (Sym2.map Sum.inl)
    have hCs_sub : C_s ⊆ Cfin := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := mem_image.mp he
      obtain ⟨huT, huNA⟩ := mem_sdiff.mp hu
      refine hC_fin.mem_toFinset.mpr ?_
      by_contra hnotC
      have hadj : (Gaug.deleteEdges C).Adj s (Sum.inl u) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨huT, hnotC⟩
      exact huNA (mem_filter.mpr ⟨mem_univ _, hadj.reachable⟩)
    have hCt_sub : C_t ⊆ Cfin := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      obtain ⟨hvV, hvA⟩ := mem_inter.mp hv
      refine hC_fin.mem_toFinset.mpr ?_
      by_contra hnotC
      have hadj : (Gaug.deleteEdges C).Adj (Sum.inl v) t :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hvV, hnotC⟩
      exact hnot ((mem_filter.mp hvA).2.trans hadj.reachable)
    have hCG_sub : C_G ⊆ Cfin := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp he
      obtain ⟨heG, u, huA, v, hvAc, rfl⟩ := mem_filter.mp he₀
      refine hC_fin.mem_toFinset.mpr ?_
      by_contra hnotC
      have hadj : (Gaug.deleteEdges C).Adj (Sum.inl u) (Sum.inl v) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp heG, hnotC⟩
      exact (mem_compl.mp hvAc)
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp huA).2.trans hadj.reachable⟩)
    have hdisj_st : Disjoint C_s C_t := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨u, _, rfl⟩ := mem_image.mp he1
      obtain ⟨v, _, hEq⟩ := mem_image.mp he2
      simp [s, t] at hEq
    have hdisj_sG : Disjoint C_s C_G := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨u, _, rfl⟩ := mem_image.mp he1
      obtain ⟨e₀, _, hEq⟩ := mem_image.mp he2
      induction e₀ using Sym2.ind with
      | _ a b => simp [s] at hEq
    have hdisj_tG : Disjoint C_t C_G := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨v, _, rfl⟩ := mem_image.mp he1
      obtain ⟨e₀, _, hEq⟩ := mem_image.mp he2
      induction e₀ using Sym2.ind with
      | _ a b => simp [t] at hEq
    have hCs_card : C_s.card = (T \ A).card :=
      card_image_of_injective _ fun u₁ u₂ hEq ↦ by
        simpa [s] using hEq
    have hCt_card : C_t.card = (V' ∩ A).card :=
      card_image_of_injective _ fun v₁ v₂ hEq ↦ by
        simpa [t] using hEq
    have hCG_card : C_G.card = E_A.card :=
      card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
    have hC_ge : (T \ A).card + (V' ∩ A).card + E_A.card ≤ Cfin.card := by
      have hdisj1 : Disjoint (C_s ∪ C_t) C_G := Finset.disjoint_union_left.mpr ⟨hdisj_sG, hdisj_tG⟩
      have hun_sub : C_s ∪ C_t ∪ C_G ⊆ Cfin :=
        union_subset (union_subset hCs_sub hCt_sub) hCG_sub
      have hc := card_le_card hun_sub
      rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj_st, hCs_card, hCt_card,
        hCG_card] at hc
      exact hc
    rcases le_total (2 * A.card) n with hle | hge
    · have hexp := permConductance_mul_six_le_interedges σ hle
      have hcut : #((permMultiGraph σ).interedges A Aᶜ) ≤
          E_A.card + badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card :=
        card_permMultiGraph_interedges_le_G_cut σ G A
      have hEA_ge : (A.card : ℝ) / 2 ≤ (E_A.card : ℝ) + ((T.card / 12 : ℕ) : ℝ) := by
        have h1 : (A.card : ℝ) / 2 ≤ (#((permMultiGraph σ).interedges A Aᶜ) : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) by positivity]
        have h2 : (#((permMultiGraph σ).interedges A Aᶜ) : ℝ) ≤
            (E_A.card : ℝ) + ((T.card / 12 : ℕ) : ℝ) := by
          have : #((permMultiGraph σ).interedges A Aᶜ) ≤ E_A.card + T.card / 12 := by omega
          exact_mod_cast this
        linarith
      by_cases hA_big : 2 * T.card ≤ 3 * A.card
      · have hEA_nat : T.card / 4 ≤ E_A.card := by
          have hAR : 2 * (T.card : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast hA_big
          have hdiv12 : ((T.card / 12 : ℕ) : ℝ) ≤ (T.card : ℝ) / 12 := by
            have : (T.card / 12) * 12 ≤ T.card := Nat.div_mul_le_self _ _
            have hR : ((T.card / 12 : ℕ) : ℝ) * 12 ≤ (T.card : ℝ) := by exact_mod_cast this
            linarith
          have hdiv4 : ((T.card / 4 : ℕ) : ℝ) ≤ (T.card : ℝ) / 4 := by
            have : (T.card / 4) * 4 ≤ T.card := Nat.div_mul_le_self _ _
            have hR : ((T.card / 4 : ℕ) : ℝ) * 4 ≤ (T.card : ℝ) := by exact_mod_cast this
            linarith
          have hR : ((T.card / 4 : ℕ) : ℝ) ≤ (E_A.card : ℝ) := by linarith
          exact_mod_cast hR
        omega
      · have hTA : T.card ≤ (T \ A).card + A.card := by
          have hsub : T ⊆ (T \ A) ∪ A := fun x hx ↦ by
            by_cases h : x ∈ A
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        omega
    · let Ac : Finset (Fin n) := Aᶜ
      have hAc_le : 2 * Ac.card ≤ n := by rw [card_compl, Fintype.card_fin]; omega
      have hEA_symm : #{e ∈ G.edgeFinset | ∃ u ∈ Ac, ∃ v ∈ Acᶜ, e = s(u, v)} = E_A.card := by
        congr 1; ext e
        simp only [E_A, mem_filter, Ac, compl_compl]
        refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
        · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
        · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
      have hexp := permConductance_mul_six_le_interedges σ hAc_le
      have hcut := card_permMultiGraph_interedges_le_G_cut σ G Ac
      rw [hEA_symm] at hcut
      have hEA_ge : (Ac.card : ℝ) / 2 ≤ (E_A.card : ℝ) + ((T.card / 12 : ℕ) : ℝ) := by
        have h1 : (Ac.card : ℝ) / 2 ≤ (#((permMultiGraph σ).interedges Ac Acᶜ) : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (Ac.card : ℝ) by positivity]
        have h2 : (#((permMultiGraph σ).interedges Ac Acᶜ) : ℝ) ≤
            (E_A.card : ℝ) + ((T.card / 12 : ℕ) : ℝ) := by
          have : #((permMultiGraph σ).interedges Ac Acᶜ) ≤ E_A.card + T.card / 12 := by omega
          exact_mod_cast this
        linarith
      by_cases hAc_big : 2 * T.card ≤ 3 * Ac.card
      · have hEA_nat : T.card / 4 ≤ E_A.card := by
          have hAR : 2 * (T.card : ℝ) ≤ 3 * (Ac.card : ℝ) := by exact_mod_cast hAc_big
          have hdiv12 : ((T.card / 12 : ℕ) : ℝ) ≤ (T.card : ℝ) / 12 := by
            have : (T.card / 12) * 12 ≤ T.card := Nat.div_mul_le_self _ _
            have hR : ((T.card / 12 : ℕ) : ℝ) * 12 ≤ (T.card : ℝ) := by exact_mod_cast this
            linarith
          have hdiv4 : ((T.card / 4 : ℕ) : ℝ) ≤ (T.card : ℝ) / 4 := by
            have : (T.card / 4) * 4 ≤ T.card := Nat.div_mul_le_self _ _
            have hR : ((T.card / 4 : ℕ) : ℝ) * 4 ≤ (T.card : ℝ) := by exact_mod_cast this
            linarith
          have hR : ((T.card / 4 : ℕ) : ℝ) ≤ (E_A.card : ℝ) := by linarith
          exact_mod_cast hR
        omega
      · have hV'_nat : T.card ≤ V'.card := by
          have h1 : (10 : ℝ) * (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
          have h2 : (T.card : ℝ) ≤ (V'.card : ℝ) := by linarith
          exact_mod_cast h2
        have hVA : V'.card ≤ (V' ∩ A).card + Ac.card := by
          have hsub : V' ⊆ (V' ∩ A) ∪ Ac := fun x hx ↦ by
            by_cases h : x ∈ A
            · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
            · exact mem_union_right _ (mem_compl.mpr h)
          exact (card_le_card hsub).trans (card_union_le _ _)
        omega
  obtain ⟨W, hW_path, hW_disj⟩ :=
    (Cslib.Algorithms.Lean.MaxFlow.isEdgeReachable_iff_exists_edgeDisjoint Gaug s t
      (T.card / 4)).mp hreach
  have hex := fun i ↦ extract_G_path_of_augGraph (hW_path i)
  choose a b P haT hbV hP_path hEs hEt hP_edges using hex
  refine ⟨a, b, P, ?_, ?_, haT, hbV, hP_path, ?_⟩
  · intro i j hEq
    by_contra hne
    exact hW_disj hne _ (hEs i) (hEq ▸ hEs j)
  · intro i j hEq
    by_contra hne
    exact hW_disj hne _ (hEt i) (hEq ▸ hEt j)
  · intro i j hne e hei hej
    exact hW_disj hne _ (hP_edges i e hei) (hP_edges j e hej)

/-- Triangle inequality along a path `p : G.Walk u v` for any semi-metric `δ` on `V`. -/
theorem dist_le_sum_edges_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (δ : SemiMetric V) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    δ.dist u v ≤ ∑ e ∈ p.edges.toFinset, Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e := by
  have hlist : δ.dist u v ≤ (p.edges.map (Sym2.lift ⟨δ.dist, δ.dist_comm⟩)).sum := by
    clear hp
    induction p with
    | nil => simp [δ.dist_self]
    | @cons x y z _ q ih =>
      simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
      linarith [δ.dist_triangle x y z]
  have hsum_eq : (p.edges.map (Sym2.lift ⟨δ.dist, δ.dist_comm⟩)).sum =
      ∑ e ∈ p.edges.toFinset, Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e :=
    (List.sum_toFinset _ hp.edges_nodup).symm
  rwa [hsum_eq] at hlist

/-- **Section 3.2, Case 2 (`main.tex` lines 553–596)**: if the large clusters of a canonical
solution `cs` have total size `> 0.1 n`, then under conductance `≥ 1 / 12` and
`n^(93/100) ≤ T.card / 40`, we have `(T.card / 5) · (log₂ n / 100) ≤ cs.toSteiner.cost`. -/
theorem canonical_cost_ge_case2 {n : ℕ} (hn : 4 ≤ n)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hΦ : 1 / 12 ≤ permConductance σ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hGconn : G.Connected)
    (hGle : G ≤ permSimpleGraph σ) {T : Finset (Fin n)}
    (hdel : badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
      T.card / 12)
    (hTn : 10 * T.card ≤ n)
    (hn93 : (n : ℝ) ^ (93 / 100 : ℝ) ≤ (T.card : ℝ) / 40)
    (cs : CanonicalSolution G hGconn T)
    (hlarge : (1 / 10 : ℝ) * (n : ℝ) <
      ∑ F ∈ cs.toSteiner.clusters.filter (fun F ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (F.card : ℝ)),
        (F.card : ℝ)) :
    ((T.card : ℝ) / 5) * (Real.logb 2 (n : ℝ) / 100) ≤ cs.toSteiner.cost := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  let LargeCl : Finset (Finset (Fin n)) :=
    cs.toSteiner.clusters.filter fun F ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (F.card : ℝ)
  let V' : Finset (Fin n) := LargeCl.biUnion id
  have hV'_card : (1 / 10 : ℝ) * (n : ℝ) ≤ (V'.card : ℝ) := by
    have hdisj : (LargeCl : Set (Finset (Fin n))).PairwiseDisjoint id :=
      fun F₁ hF₁ F₂ hF₂ hne ↦
        cs.toSteiner.disjoint_clusters (mem_filter.mp hF₁).1 (mem_filter.mp hF₂).1 hne
    have hc : V'.card = ∑ F ∈ LargeCl, F.card := card_biUnion hdisj
    have hR : (V'.card : ℝ) = ∑ F ∈ LargeCl, (F.card : ℝ) := by exact_mod_cast hc
    linarith
  obtain ⟨a, b, P, ha_inj, _, haT, hbV', hP_path, hP_disj⟩ :=
    claim_3_12_edgeDisjoint_paths hΦ G hdel hV'_card hTn
  let δ := cs.toSteiner.toLpMetricSolution.metric
  have hcost_ge_sum : (∑ i : Fin (T.card / 4), δ.dist (a i) (b i)) ≤ cs.toSteiner.cost := by
    have hpe_sub : ∀ i : Fin (T.card / 4), (P i).edges.toFinset ⊆ G.edgeFinset := by
      intro i e he
      rw [SimpleGraph.mem_edgeFinset]
      exact (P i).edges_subset_edgeSet (List.mem_toFinset.mp he)
    have hpe_disj : ((Finset.univ : Finset (Fin (T.card / 4))) : Set _).PairwiseDisjoint
        (fun i ↦ (P i).edges.toFinset) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e hei hej
      exact hP_disj hij e (List.mem_toFinset.mp hei) (List.mem_toFinset.mp hej)
    rw [SteinerSolution.cost_eq_edgeCost, ZeroExtInstance.ofUnweightedGraph_graph,
      ZeroExtInstance.ofUnweightedGraph_edgeWeight, edgeCost_eq_sum]
    calc ∑ i : Fin (T.card / 4), δ.dist (a i) (b i)
        ≤ ∑ i : Fin (T.card / 4),
            ∑ e ∈ (P i).edges.toFinset, Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e :=
          sum_le_sum fun i _ ↦ dist_le_sum_edges_toFinset δ (hP_path i)
      _ = ∑ e ∈ Finset.univ.biUnion (fun i : Fin (T.card / 4) ↦ (P i).edges.toFinset),
            Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e := (Finset.sum_biUnion hpe_disj).symm
      _ ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e := by
          refine sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun i _ ↦ hpe_sub i) ?_
          intro e _ _
          induction e using Sym2.ind with
          | _ u v => exact δ.dist_nonneg u v
      _ = ∑ e ∈ G.edgeFinset, (1 : ℝ) * Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e := by simp
  have hdist_ge_G' : ∀ i : Fin (T.card / 4),
      ((permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) : ℝ) ≤
        δ.dist (a i) (b i) := by
    intro i
    have ha_center : cs.center (cs.toSteiner.clusterOf (a i)) = a i :=
      cs.center_terminal ⟨a i, haT i⟩ (cs.toSteiner.clusterOf (a i))
        (cs.toSteiner.mem_clusterOf (a i))
    have hδ_eq : δ.dist (a i) (b i) =
        (G.dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) : ℝ) := by
      dsimp only [δ]
      rw [SteinerSolution.toLpMetricSolution_dist, cs.dist_eq, ha_center]
    rw [hδ_eq]
    have hmono : (permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) ≤
        G.dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) := by
      obtain ⟨q, hq⟩ := (hGconn (a i)
        (cs.center (cs.toSteiner.clusterOf (b i)))).exists_walk_length_eq_dist
      rw [← hq]
      simpa using (permSimpleGraph σ).dist_le (q.mapLe hGle)
    exact_mod_cast hmono
  have hLargeCl_card : (LargeCl.card : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
    have hmul : (LargeCl.card : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) := by
      have hdisj : (LargeCl : Set (Finset (Fin n))).PairwiseDisjoint id :=
        fun F₁ hF₁ F₂ hF₂ hne ↦
          cs.toSteiner.disjoint_clusters (mem_filter.mp hF₁).1 (mem_filter.mp hF₂).1 hne
      calc (LargeCl.card : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)
          = ∑ _F ∈ LargeCl, (n : ℝ) ^ (1 / 10 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ F ∈ LargeCl, (F.card : ℝ) := sum_le_sum fun F hF ↦ (mem_filter.mp hF).2
        _ = ((LargeCl.biUnion id).card : ℝ) := by exact_mod_cast (card_biUnion hdisj).symm
        _ ≤ (n : ℝ) := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
    have h10pos : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : (n : ℝ) / (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [div_eq_iff h10pos.ne', ← Real.rpow_add hn_pos]; norm_num
    rw [← hdiv, le_div_iff₀ h10pos]
    exact hmul
  let R : ℕ := Nat.floor (Real.logb 2 (n : ℝ) / 100)
  have h7R_le : (7 ^ R : ℝ) ≤ (n : ℝ) ^ (3 / 100 : ℝ) := by
    have hR_le : (R : ℝ) ≤ Real.logb 2 (n : ℝ) / 100 := Nat.floor_le (by positivity)
    calc (7 ^ R : ℝ) ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
      _ = (2 : ℝ) ^ (3 * R) := (pow_mul 2 3 R).symm
      _ = (2 : ℝ) ^ ((3 * R : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ ((3 / 100 : ℝ) * Real.logb 2 (n : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith
      _ = ((2 : ℝ) ^ (Real.logb 2 (n : ℝ))) ^ (3 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (n : ℝ) ^ (3 / 100 : ℝ) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  let V'' : Finset (Fin n) := LargeCl.attach.image fun F ↦ cs.center ⟨F.1, (mem_filter.mp F.2).1⟩
  have hV''_le : (V''.card : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
    have hnat : V''.card ≤ LargeCl.card :=
      card_image_le.trans_eq (Finset.card_attach (s := LargeCl))
    exact (by exact_mod_cast hnat : (V''.card : ℝ) ≤ (LargeCl.card : ℝ)).trans hLargeCl_card
  have hconn' : (permSimpleGraph σ).Connected := connected_of_permConductance_ge (by omega) hΦ
  let CloseVerts : Finset (Fin n) :=
    V''.biUnion fun v'' ↦ Finset.univ.filter fun u : Fin n ↦ (permSimpleGraph σ).dist v'' u ≤ R
  have hClose_le : (CloseVerts.card : ℝ) ≤ (n : ℝ) ^ (93 / 100 : ℝ) := by
    have hnat : CloseVerts.card ≤ V''.card * 7 ^ R := by
      calc CloseVerts.card
          ≤ ∑ v'' ∈ V'', #{u : Fin n | (permSimpleGraph σ).dist v'' u ≤ R} := card_biUnion_le
        _ ≤ ∑ _v'' ∈ V'', 7 ^ R :=
            sum_le_sum fun v'' _ ↦ card_ball_permSimpleGraph_le σ hconn' v'' R
        _ = V''.card * 7 ^ R := by rw [sum_const, smul_eq_mul]
    calc (CloseVerts.card : ℝ) ≤ (V''.card : ℝ) * (7 ^ R : ℝ) := by exact_mod_cast hnat
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (93 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  let ShortIdx : Finset (Fin (T.card / 4)) :=
    Finset.univ.filter fun i ↦
      (permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) ≤ R
  let LongIdx : Finset (Fin (T.card / 4)) :=
    Finset.univ.filter fun i ↦
      ¬ (permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) ≤ R
  have hShort_le : ShortIdx.card ≤ CloseVerts.card := by
    refine Finset.card_le_card_of_injOn a ?_ (fun _ _ _ _ h ↦ ha_inj h)
    intro i hi
    have hdist_i : (permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) ≤ R :=
      (mem_filter.mp (mem_coe.mp hi)).2
    obtain ⟨F, hFLarge, hbF⟩ := mem_biUnion.mp (hbV' i)
    have hcl_eq : cs.toSteiner.clusterOf (b i) = ⟨F, (mem_filter.mp hFLarge).1⟩ :=
      cs.toSteiner.clusterOf_eq_of_mem hbF
    refine mem_coe.mpr (mem_biUnion.mpr ⟨cs.center (cs.toSteiner.clusterOf (b i)), ?_,
      mem_filter.mpr ⟨mem_univ _, by rwa [SimpleGraph.dist_comm]⟩⟩)
    rw [hcl_eq]
    exact mem_image.mpr ⟨⟨F, hFLarge⟩, mem_attach _ _, rfl⟩
  have hLong_ge : (T.card : ℝ) / 5 ≤ (LongIdx.card : ℝ) := by
    have hsum_idx : ShortIdx.card + LongIdx.card = T.card / 4 := by
      rw [← card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _)]
      have hun : ShortIdx ∪ LongIdx = Finset.univ := by
        ext i; simp only [ShortIdx, LongIdx, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact em _
      rw [hun, card_univ, Fintype.card_fin]
    have hShortR : (ShortIdx.card : ℝ) ≤ (T.card : ℝ) / 40 :=
      (by exact_mod_cast hShort_le : (ShortIdx.card : ℝ) ≤ (CloseVerts.card : ℝ)).trans
        (hClose_le.trans hn93)
    have hdiv4_ge : (T.card : ℝ) / 4 - 1 ≤ ((T.card / 4 : ℕ) : ℝ) := by
      have : T.card < 4 * (T.card / 4 + 1) := by omega
      have hR : (T.card : ℝ) < 4 * (((T.card / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hT_big : (40 : ℝ) ≤ (T.card : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (93 / 100 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      linarith
    have hsumR : (ShortIdx.card : ℝ) + (LongIdx.card : ℝ) = ((T.card / 4 : ℕ) : ℝ) := by
      exact_mod_cast hsum_idx
    linarith
  have hlong_term : ∀ i ∈ LongIdx, Real.logb 2 (n : ℝ) / 100 < δ.dist (a i) (b i) := by
    intro i hi
    have hgt : R < (permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) :=
      not_le.mp (mem_filter.mp hi).2
    have hR1 : ((R : ℝ) + 1) ≤
        ((permSimpleGraph σ).dist (a i) (cs.center (cs.toSteiner.clusterOf (b i))) : ℝ) := by
      exact_mod_cast (by omega : R + 1 ≤ _)
    have hfl_lt : Real.logb 2 (n : ℝ) / 100 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [hdist_ge_G' i]
  calc ((T.card : ℝ) / 5) * (Real.logb 2 (n : ℝ) / 100)
      ≤ (LongIdx.card : ℝ) * (Real.logb 2 (n : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right hLong_ge (by positivity)
    _ = ∑ _i ∈ LongIdx, (Real.logb 2 (n : ℝ) / 100) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ LongIdx, δ.dist (a i) (b i) := sum_le_sum fun i hi ↦ (hlong_term i hi).le
    _ ≤ ∑ i : Fin (T.card / 4), δ.dist (a i) (b i) :=
        sum_le_univ_sum_of_nonneg fun i ↦ δ.dist_nonneg (a i) (b i)
    _ ≤ cs.toSteiner.cost := hcost_ge_sum

/-- **Combined Section 3.2 Canonical Lower Bound**: under the deterministic properties of a good
instance `(σ, G, T)`, every `CanonicalSolution` of size `≤ L` has cost at least
`(ε / 600) · n · log₂ (log₂ n)`. -/
theorem canonical_cost_ge {n L D : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hΦ : 1 / 12 ≤ permConductance σ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hGconn : G.Connected)
    (hGle : G ≤ permSimpleGraph σ) {T : Finset (Fin n)}
    (h7D : 7 ^ Nat.floor (ε * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30) ≤ D)
    (hdel_n : (badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) ≤
      (n : ℝ) / 20)
    (hdel_T : badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
      T.card / 12)
    (hTn : 10 * T.card ≤ n)
    (hT_ge : (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) ≤ (T.card : ℝ))
    (hn93 : (n : ℝ) ^ (93 / 100 : ℝ) ≤ (T.card : ℝ) / 40)
    (hgood37 : ∀ (c : Fin n → Fin L) (R : Fin L → Fin L → Bool),
      ValidColoringPair n L D c R →
        n ≤ 10 * unfriendlyDirectedCount (σ 0) c R ∨
        n ≤ 10 * unfriendlyDirectedCount (σ 2) c R)
    (cs : CanonicalSolution G hGconn T) (hsize : cs.toSteiner.size ≤ L) :
    (ε / 600) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ cs.toSteiner.cost := by
  classical
  have hconn' : (permSimpleGraph σ).Connected := connected_of_permConductance_ge (by omega) hΦ
  by_cases hsmall :
      (∑ F ∈ cs.toSteiner.clusters.filter
          (fun F ↦ (n : ℝ) ^ (1 / 10 : ℝ) ≤ (F.card : ℝ)), (F.card : ℝ)) ≤
        (1 / 10 : ℝ) * (n : ℝ)
  · exact canonical_cost_ge_case1 hn hε0 hconn' hGconn hGle T h7D hdel_n hgood37 cs hsize hsmall
  · push Not at hsmall
    have h2 := canonical_cost_ge_case2 hn hΦ hGconn hGle hdel_T hTn hn93 cs hsmall
    have hlog2_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
      have h2le : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := by
              rw [Real.logb_rpow (by norm_num) (by norm_num)]
          _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
      exact Real.logb_nonneg (by norm_num) (by linarith)
    have hprod : (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
        (T.card : ℝ) * Real.logb 2 (n : ℝ) := (div_le_iff₀ hlog2_pos).mp hT_ge
    have hcmp : (ε / 600) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
        ((T.card : ℝ) / 5) * (Real.logb 2 (n : ℝ) / 100) := by
      have hnn : 0 ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg n) hll_nn
      nlinarith
    exact hcmp.trans h2

end Case2LargeClusters

end Papers.arxiv_2401_09585
