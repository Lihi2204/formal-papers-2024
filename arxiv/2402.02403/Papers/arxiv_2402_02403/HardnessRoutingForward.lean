module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.HardnessRoutingGadget

import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_2402_02403.Reduction

/-!
# Forward Direction of 3SAT-3 to Fixed-Round Routing (Lemma 10)

This module proves the forward direction (`forward_threeSATThree`) of the reduction from
`Cslib.Complexity.ThreeSATThree` to `RoutingDecisionFixed k` for every fixed `k ≥ 3`, along
with the `permToEquiv_gadgetInstance` evaluation lemma used by `HardnessRouting.lean`.
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Cslib.Logic.PL SimpleGraph

/-! ### Path Request Protocols and Disjoint-Path Composition -/

/-- Single-edge matching swapping vertices `0` and `1` on `pathGraph (k + 1)`. -/
private def pathSwap01 (k : ℕ) (hk : 3 ≤ k) : MatchingStep (pathGraph (k + 1)) where
  perm := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  mul_self := by
    ext x
    simp
  adj_of_ne := by
    intro x hne
    by_cases h0 : x = ⟨0, by omega⟩
    · subst h0
      simp [Equiv.swap_apply_left, SimpleGraph.pathGraph_adj]
    · by_cases h1 : x = ⟨1, by omega⟩
      · subst h1
        simp [Equiv.swap_apply_right, SimpleGraph.pathGraph_adj]
      · exact absurd (Equiv.swap_apply_of_ne_of_ne h0 h1) hne

/-- Target permutation on `pathGraph (k + 1)` for a single request: endpoint swap `0 ↔ k` for
odd `k`, and 3-cycle `0 ↦ k ↦ 1 ↦ 0` for even `k ≥ 4`. -/
private def pathReqPerm (k : ℕ) (hk : 3 ≤ k) : Equiv.Perm (Fin (k + 1)) :=
  if k % 2 = 1 then
    Equiv.swap ⟨0, by omega⟩ ⟨k, by omega⟩
  else
    Equiv.swap ⟨1, by omega⟩ ⟨k, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- On `pathGraph (k + 1)` with `k ≥ 3`, there is a routing protocol of length `≤ k` realizing
`pathReqPerm k hk`. -/
private theorem exists_pathGraph_req_protocol {k : ℕ} (hk : 3 ≤ k) :
    ∃ p : RoutingProtocol (pathGraph (k + 1)),
      p.length ≤ k ∧ RoutingProtocol.perm p = pathReqPerm k hk := by
  unfold pathReqPerm
  by_cases hodd : k % 2 = 1
  · have hOdd : Odd k := Nat.odd_iff.mpr hodd
    have hdist := routingDist_pathGraph_swap_endpoints_odd hOdd
    obtain ⟨p, hlen, hperm⟩ := exists_protocol_eq_routingDist_of_connected
      (pathGraph_connected (n := k + 1) (by omega)) (Equiv.swap ⟨0, by omega⟩ ⟨k, by omega⟩)
    refine ⟨p, hlen.trans_le hdist, ?_⟩
    simp only [hodd, ite_true]
    exact hperm
  · have hk4 : 4 ≤ k := by omega
    have hOdd1 : Odd (k - 1) := Nat.odd_iff.mpr (by omega)
    have hdist := routingDist_pathGraph_swap_endpoints_odd hOdd1
    obtain ⟨q₀, hq₀_len, hq₀_perm⟩ := exists_protocol_eq_routingDist_of_connected
      (pathGraph_connected (n := k - 1 + 1) (by omega))
      (Equiv.swap ⟨0, by omega⟩ ⟨k - 1, by omega⟩)
    let ι : pathGraph (k - 1 + 1) →g pathGraph (k + 1) :=
      { toFun := fun i ↦ ⟨i.1 + 1, by omega⟩
        map_rel' := by
          intro a b hab
          simp only [SimpleGraph.pathGraph_adj] at hab ⊢
          omega }
    have hι_inj : Function.Injective ι := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [ι] at this; omega)
    obtain ⟨q, hq_len, _, hq_on, hq_out⟩ := lift_protocol_along_hom ι hι_inj q₀
    have hq_perm : RoutingProtocol.perm q = Equiv.swap ⟨1, by omega⟩ ⟨k, by omega⟩ := by
      ext v
      by_cases hv0 : v = ⟨0, by omega⟩
      · subst hv0
        have hnot : (⟨0, by omega⟩ : Fin (k + 1)) ∉ Set.range ι := by
          rintro ⟨w, hw⟩; have := congrArg Fin.val hw; dsimp [ι] at this; omega
        rw [hq_out _ hnot, Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · have hv_pos : 1 ≤ v.1 := by
          by_contra hlt; exact hv0 (Fin.ext (by dsimp; omega))
        let w : Fin (k - 1 + 1) := ⟨v.1 - 1, by omega⟩
        have hιw : ι w = v := Fin.ext (by dsimp [ι, w]; omega)
        rw [← hιw, hq_on w, hq₀_perm]
        by_cases h1 : v.1 = 1
        · have hw0 : w = ⟨0, by omega⟩ := Fin.ext (by dsimp [w]; omega)
          have hv1 : ι w = ⟨1, by omega⟩ := Fin.ext (by rw [hιw]; exact h1)
          rw [hv1, hw0, Equiv.swap_apply_left, Equiv.swap_apply_left]
          dsimp [ι]; omega
        · by_cases hk' : v.1 = k
          · have hwk : w = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp [w]; omega)
            have hvk : ι w = ⟨k, by omega⟩ := Fin.ext (by rw [hιw]; exact hk')
            rw [hvk, hwk, Equiv.swap_apply_right, Equiv.swap_apply_right]
            dsimp [ι]
          · have hwne0 : w ≠ ⟨0, by omega⟩ := fun h ↦ h1 (by
              have := congrArg Fin.val h; dsimp [w] at this; omega)
            have hwnek : w ≠ ⟨k - 1, by omega⟩ := fun h ↦ hk' (by
              have := congrArg Fin.val h; dsimp [w] at this; omega)
            have hvne1 : ι w ≠ ⟨1, by omega⟩ := fun h ↦ h1 (by
              have := congrArg Fin.val h; rw [hιw] at this; exact this)
            have hvnek : ι w ≠ ⟨k, by omega⟩ := fun h ↦ hk' (by
              have := congrArg Fin.val h; rw [hιw] at this; exact this)
            rw [Equiv.swap_apply_of_ne_of_ne hwne0 hwnek,
              Equiv.swap_apply_of_ne_of_ne hvne1 hvnek]
    refine ⟨pathSwap01 k hk :: q, ?_, ?_⟩
    · simp only [List.length_cons, hq_len, hq₀_len]; omega
    · simp only [hodd, ite_false, RoutingProtocol.perm_cons, hq_perm, pathSwap01]

/-- Merge pairwise vertex-disjoint length-`k` request paths into a single `≤ k`-round protocol. -/
private theorem exists_protocol_of_disjoint_req_paths {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k)
    (segs : List {φ : pathGraph (k + 1) →g G // Function.Injective φ})
    (hdisj : segs.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.1) (Set.range s₂.1)) :
    ∃ p : RoutingProtocol G,
      p.length ≤ k ∧
      (∀ v, (∀ s ∈ segs, v ∉ Set.range s.1) → RoutingProtocol.perm p v = v) ∧
      (∀ s ∈ segs, ∀ i : Fin (k + 1),
        RoutingProtocol.perm p (s.1 i) = s.1 (pathReqPerm k hk i)) := by
  obtain ⟨p₀, hp₀_len, hp₀_perm⟩ := exists_pathGraph_req_protocol hk
  have hseg : ∀ s : {φ : pathGraph (k + 1) →g G // Function.Injective φ},
      ∃ q : RoutingProtocol G,
        q.length ≤ k ∧
        (∀ m ∈ q, m.support ⊆ Set.range s.1) ∧
        (∀ v, v ∉ Set.range s.1 → RoutingProtocol.perm q v = v) ∧
        (∀ i : Fin (k + 1), RoutingProtocol.perm q (s.1 i) = s.1 (pathReqPerm k hk i)) := by
    intro s
    obtain ⟨q, hq_len, hq_fix, hq_on, hq_out⟩ := lift_protocol_along_hom s.1 s.2 p₀
    refine ⟨q, hq_len.trans_le hp₀_len, fun m hm v hv ↦ ?_, hq_out, fun i ↦ ?_⟩
    · by_contra hnot
      exact (MatchingStep.mem_support_iff m).mp hv (hq_fix m hm v hnot)
    · rw [hq_on i, hp₀_perm]
  have hfold : ∀ (L : List {φ : pathGraph (k + 1) →g G // Function.Injective φ}),
      L.Pairwise (fun s₁ s₂ ↦ Disjoint (Set.range s₁.1) (Set.range s₂.1)) →
      ∃ p : RoutingProtocol G,
        p.length ≤ k ∧
        (∀ m ∈ p, m.support ⊆ ⋃ s ∈ L, Set.range s.1) ∧
        (∀ v, (∀ s ∈ L, v ∉ Set.range s.1) → RoutingProtocol.perm p v = v) ∧
        (∀ s ∈ L, ∀ i : Fin (k + 1),
          RoutingProtocol.perm p (s.1 i) = s.1 (pathReqPerm k hk i)) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨[], Nat.zero_le k, (fun _ h ↦ by cases h), (fun _ _ ↦ by simp),
        (fun _ h ↦ by cases h)⟩
    | cons s rest ih =>
      intro hpw
      rcases List.pairwise_cons.mp hpw with ⟨hs_d, hrest_pw⟩
      obtain ⟨p₁, hl₁, hs₁, hf₁, ho₁⟩ := hseg s
      obtain ⟨p₂, hl₂, hs₂, hf₂, ho₂⟩ := ih hrest_pw
      have hdisj_sr : Disjoint (Set.range s.1) (⋃ t ∈ rest, Set.range t.1) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [Set.mem_iUnion] at hx2
        rcases hx2 with ⟨t, ht, hxt⟩
        exact Set.disjoint_left.mp (hs_d t ht) hx1 hxt
      obtain ⟨p, hplen, hpsupp, hpperm⟩ := mergeDisjoint_protocols hdisj_sr p₁ p₂ hs₁ hs₂
      refine ⟨p, by rw [hplen]; exact max_le hl₁ hl₂, ?_, ?_, ?_⟩
      · intro step hstep
        refine (hpsupp step hstep).trans ?_
        intro x hx
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons] at hx ⊢
        rcases hx with h | ⟨t, ht, hxt⟩
        · exact ⟨s, Or.inl rfl, h⟩
        · exact ⟨t, Or.inr ht, hxt⟩
      · intro v hv
        rw [hpperm, Equiv.Perm.mul_apply,
          hf₂ v (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht)),
          hf₁ v (hv s List.mem_cons_self)]
      · intro t ht i
        rcases List.mem_cons.mp ht with rfl | htail
        · have hnot_rest : ∀ u ∈ rest, t.1 i ∉ Set.range u.1 := fun u hu hmem ↦
            Set.disjoint_left.mp (hs_d u hu) ⟨i, rfl⟩ hmem
          rw [hpperm, Equiv.Perm.mul_apply, hf₂ _ hnot_rest, ho₁ i]
        · have hmem_rest : RoutingProtocol.perm p₂ (t.1 i) ∈ Set.range t.1 := by
            rw [ho₂ t htail i]
            exact ⟨_, rfl⟩
          have hnot_s : RoutingProtocol.perm p₂ (t.1 i) ∉ Set.range s.1 :=
            Set.disjoint_right.mp (hs_d t htail) hmem_rest
          rw [hpperm, Equiv.Perm.mul_apply, hf₁ _ hnot_s, ho₂ t htail i]
  obtain ⟨p, hlen, _, hfix, hon⟩ := hfold segs hdisj
  exact ⟨p, hlen, hfix, hon⟩

/-! ### Helper: Exact Permutation Evaluation on `gadgetInstance k ψ` -/

/-- Evaluating `permToEquiv` on `gadgetInstance k ψ` yields `targetPermFun k ψ`. -/
theorem permToEquiv_gadgetInstance {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ)
    (hperm : IsPermOf (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm)
    (v : {v // v ∈ (gadgetInstance k ψ).graph.vertices}) :
    (permToEquiv (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm hperm v : ℕ) =
      targetPermFun k ψ v.1 := by
  let G := (gadgetInstance k ψ).graph
  have hdv : G.distinctVertices = gadgetVerts k ψ := by
    simpa [G, Cslib.Complexity.Graph.distinctVertices, gadgetInstance_graph_vertices] using
      selectDistinct_replicate_of_nodup (nodup_gadgetVerts hk ψ)
  let i := G.vertexEquiv.symm v
  have hi : G.vertexEquiv i = v := G.vertexEquiv.apply_symm_apply v
  have hv_val : v.1 = (gadgetVerts k ψ).getD i.1 0 := by
    rw [← hi, G.vertexEquiv_apply]; simp [hdv]
  have hi_lt : i.1 < (gadgetVerts k ψ).length := by rw [← hdv]; exact i.2
  rw [← hi, permToEquiv_vertexEquiv hperm i]
  change ((gadgetVerts k ψ).map (targetPermFun k ψ)).getD i.1 0 = targetPermFun k ψ _
  rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map, hi, hv_val,
    List.getD_eq_getElem _ _ hi_lt]

/-- Every core or tail vertex belongs to `(gadgetInstance k ψ).graph.vertices`. -/
theorem mem_gadgetVerts_of_coreTail {k : ℕ} {ψ : CNF ℕ} {u : ℕ}
    (hu : u ∈ coreTailVerts k ψ) : u ∈ (gadgetInstance k ψ).graph.vertices :=
  List.mem_cons_of_mem _ (List.mem_append_left _ hu)

private theorem gadget_adj_of_mem_edges_symm {k : ℕ} {ψ : CNF ℕ}
    {u v : {v // v ∈ (gadgetInstance k ψ).graph.vertices}}
    (hne : u.1 ≠ v.1) (he : (u.1, v.1) ∈ gadgetEdges k ψ ∨ (v.1, u.1) ∈ gadgetEdges k ψ) :
    (gadgetInstance k ψ).graph.induced.Adj u v := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  exact ⟨hne, he⟩

/-! ### Forward Direction: `ThreeSATThree → RoutingDecisionFixed k` -/

/-- Path vertices for variable `x` routed through polarity `b` (`b = !σ x`). -/
private def varPathVert (k x : ℕ) (b : Bool) (i : Fin (k + 1)) : ℕ :=
  if i.1 < k - 3 then vVarTail k x (k - 3 - i.1)
  else if i.1 = k - 3 then vVarSrc x
  else if i.1 = k - 2 then vLit x b 0
  else if i.1 = k - 1 then vLit x b 1
  else vVarTgt x

/-- Path vertices for clause `j` routed through witness occurrence `(j, idx)` of `(x, b)`. -/
private def clPathVert (k : ℕ) (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool) (i : Fin (k + 1)) : ℕ :=
  if i.1 < k - 3 then vClTail k j (k - 3 - i.1)
  else if i.1 = k - 3 then vClSrc j
  else if i.1 = k - 2 then
    if isNonPure ψ x && decide (occSlot ψ j idx x b = 0) then vLit x b 0 else vClMid 0 j idx
  else if i.1 = k - 1 then
    if isNonPure ψ x && decide (occSlot ψ j idx x b ≠ 0) then vLit x b 1 else vClMid 1 j idx
  else vClTgt j

private theorem varPathVert_endpoints {k x : ℕ} (hk : 3 ≤ k) (b : Bool) :
    varPathVert k x b ⟨0, by omega⟩ = varTailHead k x ∧
    (4 ≤ k → varPathVert k x b ⟨1, by omega⟩ = varTailSecond k x) ∧
    varPathVert k x b ⟨k, by omega⟩ = vVarTgt x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold varPathVert
    by_cases hk3 : k ≤ 3
    · rw [varTailHead_of_le hk3]
      have hk_eq : k = 3 := by omega
      subst hk_eq; simp
    · rw [varTailHead_of_gt (by omega)]
      have h1 : 0 < k - 3 := by omega
      simp [h1]
  · intro hk4
    unfold varPathVert
    by_cases hk4' : k ≤ 4
    · rw [varTailSecond_of_le hk4']
      have hk_eq : k = 4 := by omega
      subst hk_eq; simp
    · rw [varTailSecond_of_gt (by omega)]
      have h1 : 1 < k - 3 := by omega
      have hsub : k - 3 - 1 = k - 4 := by omega
      simp [h1, hsub]
  · unfold varPathVert
    have h1 : ¬ k < k - 3 := by omega
    have h2 : k ≠ k - 3 := by omega
    have h3 : k ≠ k - 2 := by omega
    have h4 : k ≠ k - 1 := by omega
    simp [h1, h2, h3, h4]

private theorem clPathVert_endpoints {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool) :
    clPathVert k ψ j idx x b ⟨0, by omega⟩ = clTailHead k j ∧
    (4 ≤ k → clPathVert k ψ j idx x b ⟨1, by omega⟩ = clTailSecond k j) ∧
    clPathVert k ψ j idx x b ⟨k, by omega⟩ = vClTgt j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold clPathVert
    by_cases hk3 : k ≤ 3
    · rw [clTailHead_of_le hk3]
      have hk_eq : k = 3 := by omega
      subst hk_eq; simp
    · rw [clTailHead_of_gt (by omega)]
      have h1 : 0 < k - 3 := by omega
      simp [h1]
  · intro hk4
    unfold clPathVert
    by_cases hk4' : k ≤ 4
    · rw [clTailSecond_of_le hk4']
      have hk_eq : k = 4 := by omega
      subst hk_eq; simp
    · rw [clTailSecond_of_gt (by omega)]
      have h1 : 1 < k - 3 := by omega
      have hsub : k - 3 - 1 = k - 4 := by omega
      simp [h1, hsub]
  · unfold clPathVert
    have h1 : ¬ k < k - 3 := by omega
    have h2 : k ≠ k - 3 := by omega
    have h3 : k ≠ k - 2 := by omega
    have h4 : k ≠ k - 1 := by omega
    simp [h1, h2, h3, h4]

/-- Build an injective `pathGraph (k + 1) →g G.induced` from a vertex sequence in `G.vertices`
whose consecutive pairs lie in `gadgetEdges k ψ` (in either orientation). -/
private def mkGadgetPath {k : ℕ} {ψ : CNF ℕ}
    (verts : Fin (k + 1) → ℕ)
    (hmem : ∀ i, verts i ∈ (gadgetInstance k ψ).graph.vertices)
    (hinj : Function.Injective verts)
    (hstep : ∀ i : Fin k,
      (verts ⟨i.1, by omega⟩, verts ⟨i.1 + 1, by omega⟩) ∈ gadgetEdges k ψ ∨
      (verts ⟨i.1 + 1, by omega⟩, verts ⟨i.1, by omega⟩) ∈ gadgetEdges k ψ) :
    {φ : pathGraph (k + 1) →g (gadgetInstance k ψ).graph.induced // Function.Injective φ} :=
  ⟨{ toFun := fun i ↦ ⟨verts i, hmem i⟩
     map_rel' := by
       intro a b hab
       rw [SimpleGraph.pathGraph_adj] at hab
       rcases hab with h | h
       · have hne : verts a ≠ verts b := fun heq ↦ by
           have := congrArg Fin.val (hinj heq); omega
         have he := hstep ⟨a.1, by omega⟩
         have hb : (⟨a.1 + 1, by omega⟩ : Fin (k + 1)) = b := Fin.ext h
         rw [hb] at he
         exact gadget_adj_of_mem_edges_symm hne he
       · have hne : verts b ≠ verts a := fun heq ↦ by
           have := congrArg Fin.val (hinj heq); omega
         have he := hstep ⟨b.1, by omega⟩
         have ha : (⟨b.1 + 1, by omega⟩ : Fin (k + 1)) = a := Fin.ext h
         rw [ha] at he
         exact (gadget_adj_of_mem_edges_symm hne he).symm },
   fun a b h ↦ hinj (congrArg Subtype.val h)⟩

private theorem varPathVert_of_lt {k x : ℕ} (b : Bool) (i : Fin (k + 1)) (hi : i.1 < k - 3) :
    varPathVert k x b i = vVarTail k x (k - 3 - i.1) := by
  unfold varPathVert; rw [ite_eq_left hi]

private theorem varPathVert_of_k3 {k x : ℕ} (b : Bool) (i : Fin (k + 1)) (hi : i.1 = k - 3) :
    varPathVert k x b i = vVarSrc x := by
  unfold varPathVert; rw [ite_eq_right (by omega), ite_eq_left hi]

private theorem varPathVert_of_k2 {k x : ℕ} (hk : 3 ≤ k) (b : Bool) (i : Fin (k + 1))
    (hi : i.1 = k - 2) :
    varPathVert k x b i = vLit x b 0 := by
  unfold varPathVert; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private theorem varPathVert_of_k1 {k x : ℕ} (hk : 3 ≤ k) (b : Bool) (i : Fin (k + 1))
    (hi : i.1 = k - 1) :
    varPathVert k x b i = vLit x b 1 := by
  unfold varPathVert
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private theorem varPathVert_of_k {k x : ℕ} (hk : 3 ≤ k) (b : Bool) (i : Fin (k + 1))
    (hi : i.1 = k) :
    varPathVert k x b i = vVarTgt x := by
  unfold varPathVert
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem clPathVert_of_lt {k : ℕ} (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool)
    (i : Fin (k + 1)) (hi : i.1 < k - 3) :
    clPathVert k ψ j idx x b i = vClTail k j (k - 3 - i.1) := by
  unfold clPathVert; rw [ite_eq_left hi]

private theorem clPathVert_of_k3 {k : ℕ} (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool)
    (i : Fin (k + 1)) (hi : i.1 = k - 3) :
    clPathVert k ψ j idx x b i = vClSrc j := by
  unfold clPathVert; rw [ite_eq_right (by omega), ite_eq_left hi]

private theorem clPathVert_of_k2 {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool)
    (i : Fin (k + 1)) (hi : i.1 = k - 2) :
    clPathVert k ψ j idx x b i =
      if isNonPure ψ x && decide (occSlot ψ j idx x b = 0) then vLit x b 0 else vClMid 0 j idx := by
  unfold clPathVert; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private theorem clPathVert_of_k1 {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool)
    (i : Fin (k + 1)) (hi : i.1 = k - 1) :
    clPathVert k ψ j idx x b i =
      if isNonPure ψ x && decide (occSlot ψ j idx x b ≠ 0) then vLit x b 1 else vClMid 1 j idx := by
  unfold clPathVert
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private theorem clPathVert_of_k {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool)
    (i : Fin (k + 1)) (hi : i.1 = k) :
    clPathVert k ψ j idx x b i = vClTgt j := by
  unfold clPathVert
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem varPathVert_cases {k x : ℕ} (b : Bool) (i : Fin (k + 1)) :
    (∃ s, 1 ≤ s ∧ s < k ∧ varPathVert k x b i = vVarTail k x s) ∨
    varPathVert k x b i = vVarSrc x ∨
    varPathVert k x b i = vLit x b 0 ∨
    varPathVert k x b i = vLit x b 1 ∨
    varPathVert k x b i = vVarTgt x := by
  unfold varPathVert
  split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨k - 3 - i.1, by omega, by omega, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem clPathVert_cases {k : ℕ} (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool) (i : Fin (k + 1)) :
    (∃ s, 1 ≤ s ∧ s < k ∧ clPathVert k ψ j idx x b i = vClTail k j s) ∨
    clPathVert k ψ j idx x b i = vClSrc j ∨
    (isNonPure ψ x = true ∧ occSlot ψ j idx x b = 0 ∧
      clPathVert k ψ j idx x b i = vLit x b 0) ∨
    clPathVert k ψ j idx x b i = vClMid 0 j idx ∨
    (isNonPure ψ x = true ∧ occSlot ψ j idx x b ≠ 0 ∧
      clPathVert k ψ j idx x b i = vLit x b 1) ∨
    clPathVert k ψ j idx x b i = vClMid 1 j idx ∨
    clPathVert k ψ j idx x b i = vClTgt j := by
  unfold clPathVert
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨k - 3 - i.1, by omega, by omega, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · have h := (Bool.and_eq_true _ _).mp h4
    exact Or.inr (Or.inr (Or.inl ⟨h.1, of_decide_eq_true h.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have h := (Bool.and_eq_true _ _).mp h6
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, of_decide_eq_true h.2, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private theorem varPathVert_ne_varPathVert {k x₁ x₂ : ℕ} (b₁ b₂ : Bool)
    (hne : x₁ ≠ x₂) (i₁ i₂ : Fin (k + 1)) :
    varPathVert k x₁ b₁ i₁ ≠ varPathVert k x₂ b₂ i₂ := by
  intro heq
  rcases varPathVert_cases b₁ i₁ with ⟨s₁, _, hs₁, h1⟩ | h1 | h1 | h1 | h1 <;>
    rcases varPathVert_cases b₂ i₂ with ⟨s₂, _, hs₂, h2⟩ | h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at heq
  · exact hne (vVarTail_inj hs₁ hs₂ heq).1
  all_goals
    first
    | exact hne (vVarSrc_inj heq)
    | exact hne (vVarTgt_inj heq)
    | exact hne (vLit_inj (by omega) (by omega) heq).1
    | (have hmod := congrArg (· % 10) heq
       simp only [vVarTail_mod10, vVarSrc_mod10, vLit_mod10, vVarTgt_mod10] at hmod
       omega)

private theorem varPathVert_ne_clPathVert {k : ℕ} {ψ : CNF ℕ} {x j idx y : ℕ} {b₁ b₂ : Bool}
    (hpol : x = y → b₁ ≠ b₂) (i₁ i₂ : Fin (k + 1)) :
    varPathVert k x b₁ i₁ ≠ clPathVert k ψ j idx y b₂ i₂ := by
  intro heq
  rcases varPathVert_cases b₁ i₁ with ⟨s₁, _, _, h1⟩ | h1 | h1 | h1 | h1 <;>
    rcases clPathVert_cases ψ j idx y b₂ i₂ with
      ⟨s₂, _, _, h2⟩ | h2 | ⟨_, _, h2⟩ | h2 | ⟨_, _, h2⟩ | h2 | h2 <;>
    rw [h1, h2] at heq
  all_goals
    first
    | (have hlit := vLit_inj (by omega) (by omega) heq; exact hpol hlit.1 hlit.2.1)
    | (have hmod := congrArg (· % 10) heq
       simp only [vVarTail_mod10, vVarSrc_mod10, vLit_mod10, vVarTgt_mod10, vClTail_mod10,
         vClSrc_mod10, vClMid_mod10, vClTgt_mod10] at hmod
       omega)

private theorem clPathVert_ne_clPathVert {k : ℕ} {ψ : CNF ℕ}
    (hoψ : ∀ v, ψ.vars.count v ≤ 3)
    {j₁ idx₁ x₁ j₂ idx₂ x₂ : ℕ} {b₁ b₂ : Bool}
    (hidx1 : idx₁ < 3) (hidx2 : idx₂ < 3)
    (hocc1 : ((j₁, idx₁), (x₁, b₁)) ∈ allOccs ψ)
    (hocc2 : ((j₂, idx₂), (x₂, b₂)) ∈ allOccs ψ)
    (hne : j₁ ≠ j₂) (i₁ i₂ : Fin (k + 1)) :
    clPathVert k ψ j₁ idx₁ x₁ b₁ i₁ ≠ clPathVert k ψ j₂ idx₂ x₂ b₂ i₂ := by
  intro heq
  rcases clPathVert_cases ψ j₁ idx₁ x₁ b₁ i₁ with
      ⟨s₁, _, hs₁, h1⟩ | h1 | ⟨_, hs01, h1⟩ | h1 | ⟨hnp1, hne01, h1⟩ | h1 | h1 <;>
    rcases clPathVert_cases ψ j₂ idx₂ x₂ b₂ i₂ with
      ⟨s₂, _, hs₂, h2⟩ | h2 | ⟨_, hs02, h2⟩ | h2 | ⟨hnp2, hne02, h2⟩ | h2 | h2 <;>
    rw [h1, h2] at heq
  · exact hne (vClTail_inj hs₁ hs₂ heq).1
  all_goals
    first
    | exact hne (vClSrc_inj heq)
    | exact hne (vClTgt_inj heq)
    | exact hne (vClMid_inj (by omega) (by omega) hidx1 hidx2 heq).2.1
    | (have ⟨hx, hb, hs⟩ := vLit_inj (by omega) (by omega) heq
       first
       | omega
       | (subst hx; subst hb
          first
          | exact hne (occSlot_inj hocc1 hocc2 (hs01.trans hs02.symm)).1
          | (have hlt1 := occSlot_lt_two hoψ hnp1 hocc1
             have hlt2 := occSlot_lt_two hoψ hnp2 hocc2
             exact hne (occSlot_inj hocc1 hocc2 (by omega)).1)))
    | (have hmod := congrArg (· % 10) heq
       simp only [vClTail_mod10, vClSrc_mod10, vLit_mod10, vClMid_mod10, vClTgt_mod10] at hmod
       omega)

private theorem perm_of_req_paths_eq_gadget {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ)
    (hperm : IsPermOf (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm)
    (segs : List {φ : pathGraph (k + 1) →g (gadgetInstance k ψ).graph.induced //
      Function.Injective φ})
    (hdisj : segs.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.1) (Set.range s₂.1))
    (p : RoutingProtocol (gadgetInstance k ψ).graph.induced)
    (hp_fix : ∀ v, (∀ s ∈ segs, v ∉ Set.range s.1) → RoutingProtocol.perm p v = v)
    (hp_on : ∀ s ∈ segs, ∀ i : Fin (k + 1),
      RoutingProtocol.perm p (s.1 i) = s.1 (pathReqPerm k hk i))
    (hseg_to_req : ∀ s ∈ segs,
      ∃ r ∈ gadgetReqs k ψ,
        (s.1 ⟨0, by omega⟩ : ℕ) = r.1 ∧
        (4 ≤ k → (s.1 ⟨1, by omega⟩ : ℕ) = r.2.1) ∧
        (s.1 ⟨k, by omega⟩ : ℕ) = r.2.2)
    (hreq_to_seg : ∀ r ∈ gadgetReqs k ψ,
      ∃ s ∈ segs,
        (s.1 ⟨0, by omega⟩ : ℕ) = r.1 ∧
        (4 ≤ k → (s.1 ⟨1, by omega⟩ : ℕ) = r.2.1) ∧
        (s.1 ⟨k, by omega⟩ : ℕ) = r.2.2) :
    RoutingProtocol.perm p =
      permToEquiv (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm hperm := by
  have huniq_seg : ∀ s₁ ∈ segs, ∀ s₂ ∈ segs, ∀ v,
      v ∈ Set.range s₁.1 → v ∈ Set.range s₂.1 → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ v hv₁ hv₂
    by_contra hne
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hs₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hs₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj i₁ i₂ hi₁ hi₂ hlt) hv₁ hv₂
    · exact Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj i₂ i₁ hi₂ hi₁ hgt) hv₂ hv₁
  refine Equiv.ext fun v ↦ Subtype.ext ?_
  rw [permToEquiv_gadgetInstance hk ψ hperm v]
  by_cases hv : ∃ s ∈ segs, v ∈ Set.range s.1
  · rcases hv with ⟨s, hs, ⟨i, hi⟩⟩
    subst hi
    rw [hp_on s hs i]
    unfold pathReqPerm
    obtain ⟨r, hr, hr0, hr1, hrk⟩ := hseg_to_req s hs
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ite_true]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        rw [Equiv.swap_apply_left, hr0, hrk, targetPermFun_req_fst hk hr]
      · by_cases hik : i = ⟨k, by omega⟩
        · subst hik
          rw [Equiv.swap_apply_right, hrk, hr0, targetPermFun_odd_trd hk hodd hr]
        · rw [Equiv.swap_apply_of_ne_of_ne hi0 hik, targetPermFun_odd_fixed hodd]
          intro r' hr'
          obtain ⟨s', hs', hs'0, _, hs'k⟩ := hreq_to_seg r' hr'
          refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
          · have hsEq := huniq_seg s' hs' s hs (s.1 i)
              ⟨⟨0, by omega⟩, Subtype.ext (hs'0.trans h1)⟩ ⟨i, rfl⟩
            subst hsEq; exact hi0 (s'.2 (Subtype.ext (hs'0.trans h1))).symm
          · have hsEq := huniq_seg s' hs' s hs (s.1 i)
              ⟨⟨k, by omega⟩, Subtype.ext (hs'k.trans h2)⟩ ⟨i, rfl⟩
            subst hsEq; exact hik (s'.2 (Subtype.ext (hs'k.trans h2))).symm
    · have hk4 : 4 ≤ k := by omega
      simp only [hodd, ite_false]
      let e0 : Fin (k + 1) := ⟨0, by omega⟩
      let e1 : Fin (k + 1) := ⟨1, by omega⟩
      let ek : Fin (k + 1) := ⟨k, by omega⟩
      have hr0' : (s.1 e0 : ℕ) = r.1 := hr0
      have hr1' : (s.1 e1 : ℕ) = r.2.1 := hr1 hk4
      have hrk' : (s.1 ek : ℕ) = r.2.2 := hrk
      by_cases hi0 : i = e0
      · subst hi0
        have hact : (Equiv.swap e1 ek * Equiv.swap e0 e1) e0 = ek := by
          simp [Equiv.Perm.mul_apply]
        rw [hact, hr0', hrk', targetPermFun_req_fst hk hr]
      · by_cases hi1 : i = e1
        · subst hi1
          have hact : (Equiv.swap e1 ek * Equiv.swap e0 e1) e1 = e0 := by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
              (Ne.symm hi0) (by intro h; have := congrArg Fin.val h; dsimp [e0, ek] at this; omega)]
          rw [hact, hr1', hr0', targetPermFun_even_snd hk hodd hr]
        · by_cases hik : i = ek
          · subst hik
            have hact : (Equiv.swap e1 ek * Equiv.swap e0 e1) ek = e1 := by
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (a := e0) (b := e1) hi0 hi1,
                Equiv.swap_apply_right]
            rw [hact, hrk', hr1', targetPermFun_even_trd hk hodd hr]
          · have hact : (Equiv.swap e1 ek * Equiv.swap e0 e1) i = i := by
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi0 hi1,
                Equiv.swap_apply_of_ne_of_ne hi1 hik]
            rw [hact, targetPermFun_even_fixed hodd]
            intro r' hr'
            obtain ⟨s', hs', hs'0, hs'1, hs'k⟩ := hreq_to_seg r' hr'
            refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
            · have hsEq := huniq_seg s' hs' s hs (s.1 i)
                ⟨e0, Subtype.ext (hs'0.trans h1)⟩ ⟨i, rfl⟩
              subst hsEq; exact hi0 (s'.2 (Subtype.ext (hs'0.trans h1))).symm
            · have hsEq := huniq_seg s' hs' s hs (s.1 i)
                ⟨e1, Subtype.ext ((hs'1 hk4).trans h2)⟩ ⟨i, rfl⟩
              subst hsEq; exact hi1 (s'.2 (Subtype.ext ((hs'1 hk4).trans h2))).symm
            · have hsEq := huniq_seg s' hs' s hs (s.1 i)
                ⟨ek, Subtype.ext (hs'k.trans h3)⟩ ⟨i, rfl⟩
              subst hsEq; exact hik (s'.2 (Subtype.ext (hs'k.trans h3))).symm
  · push Not at hv
    rw [hp_fix v hv]
    by_cases hodd : k % 2 = 1
    · rw [targetPermFun_odd_fixed hodd]
      intro r' hr'
      obtain ⟨s', hs', hs'0, _, hs'k⟩ := hreq_to_seg r' hr'
      exact ⟨fun h1 ↦ hv s' hs' ⟨⟨0, by omega⟩, Subtype.ext (hs'0.trans h1)⟩,
        fun h2 ↦ hv s' hs' ⟨⟨k, by omega⟩, Subtype.ext (hs'k.trans h2)⟩⟩
    · have hk4 : 4 ≤ k := by omega
      rw [targetPermFun_even_fixed hodd]
      intro r' hr'
      obtain ⟨s', hs', hs'0, hs'1, hs'k⟩ := hreq_to_seg r' hr'
      exact ⟨fun h1 ↦ hv s' hs' ⟨⟨0, by omega⟩, Subtype.ext (hs'0.trans h1)⟩,
        fun h2 ↦ hv s' hs' ⟨⟨1, by omega⟩, Subtype.ext ((hs'1 hk4).trans h2)⟩,
        fun h3 ↦ hv s' hs' ⟨⟨k, by omega⟩, Subtype.ext (hs'k.trans h3)⟩⟩

/-- Forward direction of Lemma 10: satisfiable 3SAT-3 formulas map into `RoutingDecisionFixed k`. -/
theorem forward_threeSATThree {k : ℕ} (hk : 3 ≤ k) {φ : CNF ℕ}
    (hφ : φ ∈ ThreeSATThree) :
    threeSATThreeToRouting k φ ∈ RoutingDecisionFixed k := by
  classical
  have hsyn := threeSATThreeSyntaxCheck_of_mem hφ
  rw [threeSATThreeToRouting_of_syntaxCheck hsyn]
  let ψ := φ.compact
  have hconn := gadgetInstance_connected hk ψ
  have hperm := gadgetInstance_isPermOf hk ψ
  rw [mem_routingDecisionFixed_iff]
  refine ⟨hconn, hperm, ?_⟩
  rcases hφ with ⟨hwφ, hoφ, hsatφ⟩
  have hsatψ : ψ.Satisfiable := (CNF.satisfiable_compact φ).mpr hsatφ
  rcases hsatψ with ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hwψ : ∀ c ∈ ψ, c.length ≤ 3 := by
    intro c hc
    have hmap := CNF.map_length_compact φ
    have hmem : c.length ∈ φ.map List.length := by
      rw [← hmap]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hmem with ⟨c₀, hc₀, hlen⟩
    rw [← hlen]; exact hwφ c₀ hc₀
  have hoψ : ∀ v, ψ.vars.count v ≤ 3 := by
    intro v
    have hinj : Set.InjOn φ.vars.idxOf {w | w ∈ φ.vars} :=
      fun _ ha _ _ h ↦ (List.idxOf_inj ha).1 h
    exact CNF.count_vars_relabel_le_of_injOn φ φ.vars.idxOf hinj hoφ v
  have hvars_lt : ∀ v ∈ ψ.vars, v < ψ.vars.length := by
    intro v hv
    have h1 := CNF.mem_vars_compact_lt φ hv
    simpa [ψ, CNF.compact, CNF.vars_relabel] using h1
  -- For each clause `j < ψ.length`, choose a true literal occurrence `(idx, (x, b))`.
  have hcl_wit : ∀ (j : ℕ) (hj : j < ψ.length),
      ∃ idx : ℕ, ∃ (hidx : idx < ψ[j].length),
        σ (ψ[j][idx]).1 = (ψ[j][idx]).2 := by
    intro j hj
    have hev := hσ ψ[j] (List.getElem_mem hj)
    rw [Clause.eval_eq_true_iff] at hev
    rcases hev with ⟨⟨x, b⟩, hmem, hlit⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨idx, hidx, ?_⟩
    rw [hget]
    simpa [Literal.eval] using hlit
  -- Helper: build variable path for `x ∈ activeVars ψ` through polarity `!σ x`.
  have hvarSeg : ∀ x ∈ activeVars ψ,
      {seg : {φ : pathGraph (k + 1) →g (gadgetInstance k ψ).graph.induced //
          Function.Injective φ} //
        ∀ i, (seg.1 i : ℕ) = varPathVert k x (!σ x) i} := by
    intro x hx
    refine ⟨mkGadgetPath (varPathVert k x (!σ x)) ?_ ?_ ?_, fun _ ↦ rfl⟩
    · intro i
      refine mem_gadgetVerts_of_coreTail ?_
      unfold varPathVert
      split_ifs with h1 h2 h3 h4
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx, List.mem_map.mpr ⟨k - 3 - i.1 - 1, List.mem_range.mpr (by omega),
            congrArg (vVarTail k x) (by omega)⟩⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx, by simp⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx, by cases (!σ x) <;> simp⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx, by cases (!σ x) <;> simp⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx, by simp⟩))
    · intro a b hab
      unfold varPathVert at hab
      split_ifs at hab
      all_goals
        first
        | exact Fin.ext (by omega)
        | (have := (vVarTail_inj (by omega) (by omega) hab).2; exact Fin.ext (by omega))
        | (have := (vLit_inj (by omega) (by omega) hab).2.2; exact Fin.ext (by omega))
        | (have hmod := congrArg (· % 10) hab
           simp only [vVarTail_mod10, vVarSrc_mod10, vLit_mod10, vVarTgt_mod10] at hmod
           omega)
    · intro i
      by_cases h1 : i.1 + 1 < k - 3
      · right
        rw [varPathVert_of_lt _ ⟨i.1, by omega⟩ (by dsimp; omega),
          varPathVert_of_lt _ ⟨i.1 + 1, by omega⟩ h1]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [tailEdges_of_gt (by omega)]
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_of_mem _ ?_⟩)
        exact List.mem_map.mpr ⟨k - 3 - (i.1 + 1) - 1, List.mem_range.mpr (by omega),
          Prod.ext (congrArg (vVarTail k x) (by dsimp only; omega))
            (congrArg (vVarTail k x) (by dsimp only; omega))⟩
      · by_cases h2 : i.1 + 1 = k - 3
        · right
          rw [varPathVert_of_lt _ ⟨i.1, by omega⟩ (by dsimp; omega),
            varPathVert_of_k3 _ ⟨i.1 + 1, by omega⟩ h2]
          have hsub : k - 3 - i.1 = 1 := by omega
          rw [hsub]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rw [tailEdges_of_gt (by omega)]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_self⟩)
        · left
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, ?_⟩)
          by_cases h3 : i.1 = k - 3
          · rw [varPathVert_of_k3 _ ⟨i.1, by omega⟩ h3,
              varPathVert_of_k2 hk _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]
            cases (!σ x) <;> simp
          · by_cases h4 : i.1 = k - 2
            · rw [varPathVert_of_k2 hk _ ⟨i.1, by omega⟩ h4,
                varPathVert_of_k1 hk _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]
              cases (!σ x) <;> simp
            · rw [varPathVert_of_k1 hk _ ⟨i.1, by omega⟩ (by dsimp; omega),
                varPathVert_of_k hk _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]
              cases (!σ x) <;> simp
  -- Helper: build clause path for `j < ψ.length` through its chosen true literal `(idx, (x, b))`.
  let clIdx (j : ℕ) (hj : j < ψ.length) : ℕ := (hcl_wit j hj).choose
  have hclIdx_lt : ∀ j (hj : j < ψ.length), clIdx j hj < ψ[j].length :=
    fun j hj ↦ (hcl_wit j hj).choose_spec.choose
  have hclIdx_sat : ∀ j (hj : j < ψ.length),
      σ (ψ[j][clIdx j hj]'(hclIdx_lt j hj)).1 = (ψ[j][clIdx j hj]'(hclIdx_lt j hj)).2 :=
    fun j hj ↦ (hcl_wit j hj).choose_spec.choose_spec
  let clVar (j : ℕ) (hj : j < ψ.length) : ℕ := (ψ[j][clIdx j hj]'(hclIdx_lt j hj)).1
  let clSign (j : ℕ) (hj : j < ψ.length) : Bool := (ψ[j][clIdx j hj]'(hclIdx_lt j hj)).2
  have hclOcc : ∀ j (hj : j < ψ.length),
      ((j, clIdx j hj), (clVar j hj, clSign j hj)) ∈ allOccs ψ := fun j hj ↦
    mem_allOccs_iff.mpr ⟨hj, hclIdx_lt j hj, Prod.ext rfl rfl⟩
  have hclSeg : ∀ j (hj : j < ψ.length),
      {seg : {φ : pathGraph (k + 1) →g (gadgetInstance k ψ).graph.induced //
          Function.Injective φ} //
        ∀ i, (seg.1 i : ℕ) = clPathVert k ψ j (clIdx j hj) (clVar j hj) (clSign j hj) i} := by
    intro j hj
    let idx := clIdx j hj
    let x := clVar j hj
    let b := clSign j hj
    have hidx3 : idx < 3 := lt_of_lt_of_le (hclIdx_lt j hj) (hwψ ψ[j] (List.getElem_mem hj))
    have hx_act : isNonPure ψ x = true → x ∈ activeVars ψ := by
      intro hnp
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (hvars_lt x ?_), hnp⟩
      rw [← map_var_allOccs ψ]
      exact List.mem_map.mpr ⟨((j, idx), (x, b)), hclOcc j hj, rfl⟩
    refine ⟨mkGadgetPath (clPathVert k ψ j idx x b) ?_ ?_ ?_, fun _ ↦ rfl⟩
    · intro i
      refine mem_gadgetVerts_of_coreTail ?_
      unfold clPathVert
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨k - 3 - i.1 - 1,
            List.mem_range.mpr (by omega), congrArg (vClTail k j) (by omega)⟩⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, by simp⟩))
      · have hnp : isNonPure ψ x = true := ((Bool.and_eq_true _ _).mp h4).1
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx_act hnp, by cases b <;> simp⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, by
            have h012 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
            rcases h012 with h | h | h <;> simp [h]⟩))
      · have hnp : isNonPure ψ x = true := ((Bool.and_eq_true _ _).mp h6).1
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨x, hx_act hnp, by cases b <;> simp⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, by
            have h012 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
            rcases h012 with h | h | h <;> simp [h]⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, by simp⟩))
    · intro a₁ a₂ hab
      unfold clPathVert at hab
      split_ifs at hab
      all_goals
        first
        | exact Fin.ext (by omega)
        | (have := (vClTail_inj (by omega) (by omega) hab).2; exact Fin.ext (by omega))
        | (have := (vLit_inj (by omega) (by omega) hab).2.2; exact Fin.ext (by omega))
        | (have := (vClMid_inj (by omega) (by omega) hidx3 hidx3 hab).1; exact Fin.ext (by omega))
        | (have hmod := congrArg (· % 10) hab
           simp only [vClTail_mod10, vClSrc_mod10, vLit_mod10, vClMid_mod10, vClTgt_mod10] at hmod
           omega)
    · intro i
      by_cases h1 : i.1 + 1 < k - 3
      · right
        rw [clPathVert_of_lt _ _ _ _ _ ⟨i.1, by omega⟩ (by dsimp; omega),
          clPathVert_of_lt _ _ _ _ _ ⟨i.1 + 1, by omega⟩ h1]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [tailEdges_of_gt (by omega)]
        refine List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, List.mem_cons_of_mem _ ?_⟩)
        exact List.mem_map.mpr ⟨k - 3 - (i.1 + 1) - 1, List.mem_range.mpr (by omega),
          Prod.ext (congrArg (vClTail k j) (by dsimp only; omega))
            (congrArg (vClTail k j) (by dsimp only; omega))⟩
      · by_cases h2 : i.1 + 1 = k - 3
        · right
          rw [clPathVert_of_lt _ _ _ _ _ ⟨i.1, by omega⟩ (by dsimp; omega),
            clPathVert_of_k3 _ _ _ _ _ ⟨i.1 + 1, by omega⟩ h2]
          have hsub : k - 3 - i.1 = 1 := by omega
          rw [hsub]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rw [tailEdges_of_gt (by omega)]
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩)
        · left
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          refine List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨((j, idx), (x, b)), hclOcc j hj, ?_⟩)
          by_cases h3 : i.1 = k - 3
          · rw [clPathVert_of_k3 _ _ _ _ _ ⟨i.1, by omega⟩ h3,
              clPathVert_of_k2 hk _ _ _ _ _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]
            cases hnp : isNonPure ψ x <;> by_cases hsl : occSlot ψ j idx x b = 0 <;>
              simp [hnp, hsl]
          · by_cases h4 : i.1 = k - 2
            · rw [clPathVert_of_k2 hk _ _ _ _ _ ⟨i.1, by omega⟩ h4,
                clPathVert_of_k1 hk _ _ _ _ _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]
              cases hnp : isNonPure ψ x <;> by_cases hsl : occSlot ψ j idx x b = 0 <;>
                simp [hnp, hsl]
            · rw [clPathVert_of_k1 hk _ _ _ _ _ ⟨i.1, by omega⟩ (by dsimp; omega),
                clPathVert_of_k hk _ _ _ _ _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]
              cases hnp : isNonPure ψ x <;> by_cases hsl : occSlot ψ j idx x b = 0 <;>
                simp [hnp, hsl]
  -- Assemble all variable and clause path segments and prove pairwise vertex-disjointness.
  let varSegs : List {φ : pathGraph (k + 1) →g (gadgetInstance k ψ).graph.induced //
      Function.Injective φ} :=
    (activeVars ψ).attach.map fun ⟨x, hx⟩ ↦ (hvarSeg x hx).1
  let clSegs : List {φ : pathGraph (k + 1) →g (gadgetInstance k ψ).graph.induced //
      Function.Injective φ} :=
    (List.finRange ψ.length).map fun j ↦ (hclSeg j.1 j.2).1
  let segs := varSegs ++ clSegs
  have hdisj : segs.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.1) (Set.range s₂.1) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [varSegs, List.pairwise_map]
      have hnd_act : (activeVars ψ).Nodup := (List.nodup_range).filter _
      have hnd_att : (activeVars ψ).attach.Nodup :=
        List.nodup_attach.mpr hnd_act
      refine hnd_att.imp fun {a b} hne ↦ ?_
      rw [Set.disjoint_left]
      rintro v ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      have hval := congrArg Subtype.val (hi₁.trans hi₂.symm)
      rw [(hvarSeg a.1 a.2).2 i₁, (hvarSeg b.1 b.2).2 i₂] at hval
      exact varPathVert_ne_varPathVert _ _ (fun h ↦ hne (Subtype.ext h)) i₁ i₂ hval
    · simp only [clSegs, List.pairwise_map]
      refine (List.nodup_finRange ψ.length).imp fun {j₁ j₂} hne ↦ ?_
      rw [Set.disjoint_left]
      rintro v ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      have hval := congrArg Subtype.val (hi₁.trans hi₂.symm)
      rw [(hclSeg j₁.1 j₁.2).2 i₁, (hclSeg j₂.1 j₂.2).2 i₂] at hval
      exact clPathVert_ne_clPathVert hoψ
        (lt_of_lt_of_le (hclIdx_lt j₁.1 j₁.2) (hwψ ψ[j₁.1] (List.getElem_mem j₁.2)))
        (lt_of_lt_of_le (hclIdx_lt j₂.1 j₂.2) (hwψ ψ[j₂.1] (List.getElem_mem j₂.2)))
        (hclOcc j₁.1 j₁.2) (hclOcc j₂.1 j₂.2) (fun h ↦ hne (Fin.ext h)) i₁ i₂ hval
    · intro s₁ hs₁ s₂ hs₂
      rcases List.mem_map.mp hs₁ with ⟨⟨x, hx⟩, _, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨j, _, rfl⟩
      rw [Set.disjoint_left]
      rintro v ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      have hval := congrArg Subtype.val (hi₁.trans hi₂.symm)
      rw [(hvarSeg x hx).2 i₁, (hclSeg j.1 j.2).2 i₂] at hval
      exact varPathVert_ne_clPathVert (fun hEq ↦ by
        rw [hEq, hclIdx_sat j.1 j.2]
        exact Bool.not_ne_self _) i₁ i₂ hval
  obtain ⟨p, hp_len, hp_fix, hp_on⟩ := exists_protocol_of_disjoint_req_paths hk segs hdisj
  -- Correspondence between `segs` and `gadgetReqs k ψ`.
  have hseg_to_req : ∀ s ∈ segs,
      ∃ r ∈ gadgetReqs k ψ,
        (s.1 ⟨0, by omega⟩ : ℕ) = r.1 ∧
        (4 ≤ k → (s.1 ⟨1, by omega⟩ : ℕ) = r.2.1) ∧
        (s.1 ⟨k, by omega⟩ : ℕ) = r.2.2 := by
    intro s hs
    rcases List.mem_append.mp hs with hv | hc
    · rcases List.mem_map.mp hv with ⟨⟨x, hx⟩, _, rfl⟩
      refine ⟨(varTailHead k x, varTailSecond k x, vVarTgt x),
        List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_, ?_, ?_⟩
      · rw [(hvarSeg x hx).2]; exact (varPathVert_endpoints hk (!σ x)).1
      · intro hk4; rw [(hvarSeg x hx).2]; exact (varPathVert_endpoints hk (!σ x)).2.1 hk4
      · rw [(hvarSeg x hx).2]; exact (varPathVert_endpoints hk (!σ x)).2.2
    · rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      refine ⟨(clTailHead k j.1, clTailSecond k j.1, vClTgt j.1),
        List.mem_append_right _ (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩), ?_, ?_, ?_⟩
      · rw [(hclSeg j.1 j.2).2]; exact (clPathVert_endpoints hk ψ _ _ _ _).1
      · intro hk4; rw [(hclSeg j.1 j.2).2]; exact (clPathVert_endpoints hk ψ _ _ _ _).2.1 hk4
      · rw [(hclSeg j.1 j.2).2]; exact (clPathVert_endpoints hk ψ _ _ _ _).2.2
  have hreq_to_seg : ∀ r ∈ gadgetReqs k ψ,
      ∃ s ∈ segs,
        (s.1 ⟨0, by omega⟩ : ℕ) = r.1 ∧
        (4 ≤ k → (s.1 ⟨1, by omega⟩ : ℕ) = r.2.1) ∧
        (s.1 ⟨k, by omega⟩ : ℕ) = r.2.2 := by
    intro r hr
    rcases List.mem_append.mp hr with hv | hc
    · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      refine ⟨(hvarSeg x hx).1,
        List.mem_append_left _ (List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩), ?_, ?_, ?_⟩
      · rw [(hvarSeg x hx).2]; exact (varPathVert_endpoints hk (!σ x)).1
      · intro hk4; rw [(hvarSeg x hx).2]; exact (varPathVert_endpoints hk (!σ x)).2.1 hk4
      · rw [(hvarSeg x hx).2]; exact (varPathVert_endpoints hk (!σ x)).2.2
    · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      refine ⟨(hclSeg j hj).1,
        List.mem_append_right _ (List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩), ?_, ?_, ?_⟩
      · rw [(hclSeg j hj).2]; exact (clPathVert_endpoints hk ψ _ _ _ _).1
      · intro hk4; rw [(hclSeg j hj).2]; exact (clPathVert_endpoints hk ψ _ _ _ _).2.1 hk4
      · rw [(hclSeg j hj).2]; exact (clPathVert_endpoints hk ψ _ _ _ _).2.2
  have hp_eq := perm_of_req_paths_eq_gadget hk ψ hperm segs hdisj p hp_fix hp_on
    hseg_to_req hreq_to_seg
  exact (routingDist_le_of_protocol p hp_eq).trans hp_len

end Papers.arxiv_2402_02403
