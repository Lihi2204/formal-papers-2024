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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2402_02403.RoutingBase

import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SimpleGraph.TreeGluing
import Papers.arxiv_2402_02403.TreeBubble

/-!
# Alon–Chung–Graham (1994) Linear Routing Bound (`rt(G) ≤ 3 * |V|`)

This module formalizes the Alon–Chung–Graham (1994) linear routing bound `rt(G) ≤ 3 * |V|`
(Eq. `eq:rt-n` of arXiv:2402.02403):

1. **Phase 1 (`phase1_routing_exists`)**: Using a centroid `r` and greedy `0`-`1` tree-bubbling on
   each branch (`TreeBubble`), pebbles destined for other branches are routed across `r` in at most
   `3 * (|V| - 1) / 2` matching rounds, using the global potential
   `Ψ = 2 * ∑ φ_u + 3 * ∑ k_u - rootBonus`.
2. **Phase 2 (`routingDist_isTree_le`, `routingNumber_isTree_le`)**: Each branch of size `≤ |V| / 2`
   is routed internally in parallel via strong induction on `|V|`, giving `rt(T) ≤ 3 * |V|`.
3. **General connected graphs (`routingNumber_le_three_mul_card`)**: Applying
   `routingNumber_le_of_le` to a spanning tree (`Connected.exists_isTree_le`) yields
   `rt(G) ≤ 3 * |V|`.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

section TreeRoute

private noncomputable def nbrFinset {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ T.Adj r u

private theorem mem_nbrFinset {V : Type*} [Fintype V] {T : SimpleGraph V} {r u : V} :
    u ∈ nbrFinset T r ↔ T.Adj r u := by
  classical
  simp [nbrFinset]

private theorem isChild_root_iff_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} : hT.IsChild r r u ↔ T.Adj r u :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hT.isAncestor_root r u⟩⟩

private theorem disjoint_splitSide_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u₁ u₂ : V} (h₁ : T.Adj r u₁) (h₂ : T.Adj r u₂) (hne : u₁ ≠ u₂) :
    Disjoint (hT.splitSide u₁ r) (hT.splitSide u₂ r) :=
  hT.disjoint_sector_of_isChild_ne ((isChild_root_iff_adj hT).mpr h₁)
    ((isChild_root_iff_adj hT).mpr h₂) hne

private theorem mem_splitSide_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} (hx : x ≠ r) :
    ∃! u : V, T.Adj r u ∧ x ∈ hT.splitSide u r := by
  have hmem : x ∈ hT.sector r r ∧ x ≠ r := by rw [hT.sector_root]; exact ⟨trivial, hx⟩
  simpa [IsTree.splitSide_def, isChild_root_iff_adj hT] using
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := x)).mp hmem

private noncomputable def branchRoot {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r x : V) : V := by
  classical
  exact if hx : x = r then r else Classical.choose (mem_splitSide_unique hT hx).exists

private theorem adj_branchRoot {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} (hx : x ≠ r) : T.Adj r (branchRoot hT r x) := by
  classical
  simp only [branchRoot, hx, ↓reduceDIte]
  exact (Classical.choose_spec (mem_splitSide_unique hT hx).exists).1

private theorem mem_splitSide_branchRoot {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} (hx : x ≠ r) : x ∈ hT.splitSide (branchRoot hT r x) r := by
  classical
  simp only [branchRoot, hx, ↓reduceDIte]
  exact (Classical.choose_spec (mem_splitSide_unique hT hx).exists).2

private theorem branchRoot_eq_of_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u x : V} (hru : T.Adj r u) (hx : x ∈ hT.splitSide u r) :
    x ≠ r ∧ branchRoot hT r x = u := by
  have hxr : x ≠ r := fun h ↦ by subst h; exact hT.notMem_splitSide_of_adj hru.symm hx
  refine ⟨hxr, ?_⟩
  by_contra hne
  have hdisj := disjoint_splitSide_of_ne hT (adj_branchRoot hT hxr) hru hne
  exact Set.disjoint_left.mp hdisj (mem_splitSide_branchRoot hT hxr) hx

private theorem sum_sideCard_add_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (∑ u ∈ nbrFinset T r, sideCard hT r u) + 1 = Fintype.card V := by
  classical
  have hdisj : (nbrFinset T r : Set V).PairwiseDisjoint
      (fun u ↦ Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h1 : T.Adj r u₁ := mem_nbrFinset.mp (Finset.mem_coe.mp hu₁)
    have h2 : T.Adj r u₂ := mem_nbrFinset.mp (Finset.mem_coe.mp hu₂)
    exact Set.disjoint_left.mp (disjoint_splitSide_of_ne hT h1 h2 hne) hx₁ hx₂
  have huniv : insert r ((nbrFinset T r).biUnion
      (fun u ↦ Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r)) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, mem_nbrFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hxr : x = r
    · exact Or.inl hxr
    · exact Or.inr ⟨branchRoot hT r x, adj_branchRoot hT hxr, mem_splitSide_branchRoot hT hxr⟩
  have hrnot : r ∉ (nbrFinset T r).biUnion
      (fun u ↦ Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r) := by
    simp only [Finset.mem_biUnion, mem_nbrFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and]
    intro u hru
    exact hT.notMem_splitSide_of_adj hru.symm
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_insert_of_notMem hrnot, Finset.card_biUnion hdisj, Finset.card_univ] at hcard
  have hsum : (∑ u ∈ nbrFinset T r, (Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r).card) =
      ∑ u ∈ nbrFinset T r, sideCard hT r u :=
    Finset.sum_congr rfl fun u _ ↦ (sideCard_eq_filter_card hT r u).symm
  omega

private def mergeListSteps {V : Type*} {G : SimpleGraph V} :
    (ms : List (MatchingStep G)) →
    ms.Pairwise (fun m₁ m₂ ↦ Disjoint m₁.support m₂.support) →
    { step : MatchingStep G // ∀ v, step.perm v ≠ v → ∃ m ∈ ms, m.perm v ≠ v }
  | [], _ => ⟨MatchingStep.id G, fun _ h ↦ absurd MatchingStep.id_perm (by
      intro heq; rw [heq] at h; exact h rfl)⟩
  | m :: ms, h =>
    have htail : ms.Pairwise (fun m₁ m₂ ↦ Disjoint m₁.support m₂.support) :=
      (List.pairwise_cons.mp h).2
    let rest := mergeListSteps ms htail
    have hdisj : Disjoint m.support rest.1.support := by
      rw [Set.disjoint_left]
      intro v hvm hvr
      obtain ⟨m', hm', hm'v⟩ := rest.2 v ((MatchingStep.mem_support_iff rest.1).mp hvr)
      exact Set.disjoint_left.mp ((List.pairwise_cons.mp h).1 m' hm') hvm
        ((MatchingStep.mem_support_iff m').mpr hm'v)
    ⟨m.merge rest.1 hdisj, fun v hv ↦ by
      by_cases hmv : m.perm v = v
      · have hrv : rest.1.perm v ≠ v := by
          intro hr
          apply hv
          simp [MatchingStep.merge_perm, Equiv.Perm.mul_apply, hr, hmv]
        obtain ⟨m', hm', hm'v⟩ := rest.2 v hrv
        exact ⟨m', List.mem_cons_of_mem _ hm', hm'v⟩
      · exact ⟨m, List.mem_cons_self, hmv⟩⟩

private theorem mergeListSteps_perm_of_mem {V : Type*} {G : SimpleGraph V}
    {ms : List (MatchingStep G)}
    (h : ms.Pairwise (fun m₁ m₂ ↦ Disjoint m₁.support m₂.support))
    {m : MatchingStep G} (hm : m ∈ ms) {v : V} (hv : m.perm v ≠ v) :
    (mergeListSteps ms h).1.perm v = m.perm v := by
  induction ms with
  | nil => exact nomatch hm
  | cons m₀ ms ih =>
    have hhead := (List.pairwise_cons.mp h).1
    have htail := (List.pairwise_cons.mp h).2
    rcases List.mem_cons.mp hm with rfl | hm_tail
    · have hr : (mergeListSteps ms htail).1.perm v = v := by
        by_contra hne
        obtain ⟨m', hm', hm'v⟩ := (mergeListSteps ms htail).2 v hne
        exact Set.disjoint_left.mp (hhead m' hm') ((MatchingStep.mem_support_iff m).mpr hv)
          ((MatchingStep.mem_support_iff m').mpr hm'v)
      simp [mergeListSteps, MatchingStep.merge_perm, Equiv.Perm.mul_apply, hr]
    · have ihv := ih htail hm_tail
      have hmv_supp : m.perm v ∈ m.support := by
        rw [MatchingStep.mem_support_iff, m.perm_perm]
        exact Ne.symm hv
      have hm₀ : m₀.perm (m.perm v) = m.perm v := by
        by_contra hne
        exact Set.disjoint_left.mp (hhead m hm_tail)
          ((MatchingStep.mem_support_iff m₀).mpr hne) hmv_supp
      simp [mergeListSteps, MatchingStep.merge_perm, Equiv.Perm.mul_apply, ihv, hm₀]

private theorem mergeListSteps_perm_of_forall_eq {V : Type*} {G : SimpleGraph V}
    {ms : List (MatchingStep G)}
    (h : ms.Pairwise (fun m₁ m₂ ↦ Disjoint m₁.support m₂.support))
    {v : V} (hv : ∀ m ∈ ms, m.perm v = v) :
    (mergeListSteps ms h).1.perm v = v := by
  by_contra hne
  obtain ⟨m, hm, hmv⟩ := (mergeListSteps ms h).2 v hne
  exact hmv (hv m hm)

private theorem perm_mem_of_support_subset {V : Type*} {G : SimpleGraph V} {S : Set V}
    {p : RoutingProtocol G} (hp : ∀ m ∈ p, m.support ⊆ S) {v : V} (hv : v ∈ S) :
    RoutingProtocol.perm p v ∈ S := by
  induction p generalizing v with
  | nil => simpa [RoutingProtocol.perm_nil] using hv
  | cons m ms ih =>
    simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply]
    refine ih (fun m' hm' ↦ hp m' (List.mem_cons_of_mem _ hm')) ?_
    by_cases hmv : m.perm v = v
    · rwa [hmv]
    · have h2 : m.perm v ∈ m.support := by
        rw [MatchingStep.mem_support_iff, m.perm_perm]
        exact Ne.symm hmv
      exact hp m List.mem_cons_self h2

private theorem perm_eq_of_support_subset_notMem {V : Type*} {G : SimpleGraph V} {S : Set V}
    {p : RoutingProtocol G} (hp : ∀ m ∈ p, m.support ⊆ S) {v : V} (hv : v ∉ S) :
    RoutingProtocol.perm p v = v := by
  induction p with
  | nil => simp [RoutingProtocol.perm_nil]
  | cons m ms ih =>
    have hmv : m.perm v = v := by
      by_contra hne
      exact hv (hp m List.mem_cons_self ((MatchingStep.mem_support_iff m).mpr hne))
    simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply, hmv]
    exact ih (fun m' hm' ↦ hp m' (List.mem_cons_of_mem _ hm'))

private def mergeListProtocols {V : Type*} {G : SimpleGraph V} :
    (ps : List (Set V × RoutingProtocol G)) →
    ps.Pairwise (fun a b ↦ Disjoint a.1 b.1) →
    (∀ a ∈ ps, ∀ m ∈ a.2, m.support ⊆ a.1) →
    { p : RoutingProtocol G //
      (∀ m ∈ p, m.support ⊆ ⋃ a ∈ ps, a.1) ∧
      (∀ d, (∀ a ∈ ps, a.2.length ≤ d) → p.length ≤ d) ∧
      (∀ a ∈ ps, ∀ v ∈ a.1, RoutingProtocol.perm p v = RoutingProtocol.perm a.2 v) ∧
      (∀ v, (∀ a ∈ ps, v ∉ a.1) → RoutingProtocol.perm p v = v) }
  | [], _, _ =>
    ⟨[], ⟨fun _ hm ↦ (nomatch hm), fun _ _ ↦ Nat.zero_le _,
      fun _ ha ↦ (nomatch ha), fun _ _ ↦ by rw [RoutingProtocol.perm_nil]; rfl⟩⟩
  | a :: ps, hdisj, hsupp =>
    have hhead := (List.pairwise_cons.mp hdisj).1
    have htail := (List.pairwise_cons.mp hdisj).2
    let rest := mergeListProtocols ps htail (fun b hb ↦ hsupp b (List.mem_cons_of_mem _ hb))
    have hdisj_sets : Disjoint a.1 (⋃ b ∈ ps, b.1) := by
      rw [Set.disjoint_left]
      intro v hva hvr
      simp only [Set.mem_iUnion, exists_prop] at hvr
      obtain ⟨b, hb, hvb⟩ := hvr
      exact Set.disjoint_left.mp (hhead b hb) hva hvb
    let merged := RoutingProtocol.mergeDisjoint hdisj_sets a.2 rest.1
      (hsupp a List.mem_cons_self) rest.2.1
    ⟨merged, by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        have hsub := RoutingProtocol.support_mergeDisjoint hdisj_sets a.2 rest.1
          (hsupp a List.mem_cons_self) rest.2.1 m hm
        refine hsub.trans ?_
        intro x hx
        rcases hx with hxa | hxr
        · simp only [Set.mem_iUnion, exists_prop]
          exact ⟨a, List.mem_cons_self, hxa⟩
        · simp only [Set.mem_iUnion, exists_prop] at hxr ⊢
          obtain ⟨b, hb, hxb⟩ := hxr
          exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
      · intro d hd
        rw [RoutingProtocol.length_mergeDisjoint]
        exact max_le (hd a List.mem_cons_self)
          (rest.2.2.1 d fun b hb ↦ hd b (List.mem_cons_of_mem _ hb))
      · intro b hb v hv
        rw [RoutingProtocol.perm_mergeDisjoint, Equiv.Perm.mul_apply]
        rcases List.mem_cons.mp hb with rfl | hb_tail
        · have hv_not : v ∉ ⋃ c ∈ ps, c.1 := Set.disjoint_left.mp hdisj_sets hv
          have hv_each : ∀ c ∈ ps, v ∉ c.1 := fun c hc hvc ↦ by
            apply hv_not
            simp only [Set.mem_iUnion, exists_prop]
            exact ⟨c, hc, hvc⟩
          rw [rest.2.2.2.2 v hv_each]
        · have hperm_rest := rest.2.2.2.1 b hb_tail v hv
          have hmem_rest : RoutingProtocol.perm rest.1 v ∈ b.1 := by
            rw [hperm_rest]
            exact perm_mem_of_support_subset (hsupp b hb) hv
          have hnot_a : RoutingProtocol.perm rest.1 v ∉ a.1 :=
            Set.disjoint_left.mp (hhead b hb_tail).symm hmem_rest
          rw [perm_eq_of_support_subset_notMem (hsupp a List.mem_cons_self) hnot_a, hperm_rest]
      · intro v hv
        rw [RoutingProtocol.perm_mergeDisjoint, Equiv.Perm.mul_apply]
        rw [rest.2.2.2.2 v fun b hb ↦ hv b (List.mem_cons_of_mem _ hb)]
        exact perm_eq_of_support_subset_notMem (hsupp a List.mem_cons_self)
          (hv a List.mem_cons_self)⟩

private noncomputable def valOf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (dest : Equiv.Perm V) (u : V) (x : hT.splitSide u r) : Bool := by
  classical
  exact decide (dest x.1 ∉ hT.splitSide u r)

private noncomputable def phiAt {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (dest : Equiv.Perm V) (cool : V → Bool) (u : V) : ℕ := by
  classical
  exact if hru : T.Adj r u then
    phi (isTree_induce_splitSide hT hru) ⟨u, hT.self_mem_splitSide u r⟩
      (valOf hT r dest u) (cool u)
  else 0

private noncomputable def branchK {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (dest : Equiv.Perm V) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : hT.splitSide u r ↦ valOf hT r dest u x = true).card

private noncomputable def totalK {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (dest : Equiv.Perm V) : ℕ :=
  ∑ u ∈ nbrFinset T r, branchK hT r dest u

private noncomputable def totalPhi {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (dest : Equiv.Perm V) (cool : V → Bool) : ℕ :=
  ∑ u ∈ nbrFinset T r, phiAt hT r dest cool u

private noncomputable def rootBonus {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) : ℕ := by
  classical
  exact if dest r = r then 0
  else if branchRoot hT r (dest r) = branchRoot hT r (dest.symm r) then 1 else 2

private noncomputable def phase1Potential {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) (cool : V → Bool) : ℕ :=
  2 * totalPhi hT r dest cool + 3 * totalK hT r dest - rootBonus hT r dest

private def CoolInv {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (dest : Equiv.Perm V) (cool : V → Bool) : Prop :=
  ∀ u, T.Adj r u → cool u = true → dest r ∉ hT.splitSide u r ∧ ∀ v, v ≠ u → cool v = false

private theorem exists_valOf_true_of_outside_maps_to {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (dest : Equiv.Perm V)
    {z : V} (hz_not : z ∉ hT.splitSide u r) (hdz : dest z ∈ hT.splitSide u r) :
    ∃ x : hT.splitSide u r, valOf hT r dest u x = true := by
  classical
  by_contra hnone
  push Not at hnone
  have hmap : ∀ x : hT.splitSide u r, dest x.1 ∈ hT.splitSide u r := by
    intro x
    have hx := hnone x
    simp only [valOf, Bool.not_eq_true, decide_eq_false_iff_not, not_not] at hx
    exact hx
  let f : hT.splitSide u r → hT.splitSide u r := fun x ↦ ⟨dest x.1, hmap x⟩
  have hinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (dest.injective (congrArg Subtype.val hxy))
  have hsurj := (Finite.injective_iff_bijective.mp hinj).2
  obtain ⟨x, hx⟩ := hsurj ⟨dest z, hdz⟩
  have hxz : x.1 = z := dest.injective (congrArg Subtype.val hx)
  exact hz_not (hxz ▸ x.2)

private theorem branchK_pos_of_exists {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (dest : Equiv.Perm V)
    (hex : ∃ x : hT.splitSide u r, valOf hT r dest u x = true) :
    1 ≤ branchK hT r dest u := by
  classical
  obtain ⟨x, hx⟩ := hex
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

private theorem branchK_add_phiAt_le_sideCard {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) (u : V) :
    branchK hT r dest u + phiAt hT r dest (fun _ ↦ false) u ≤ sideCard hT r u := by
  classical
  have hside : Fintype.card (hT.splitSide u r) = sideCard hT r u :=
    (sideCard_eq_card_subtype hT r u).symm
  by_cases hru : T.Adj r u
  · have hle := phi_le_card_false (isTree_induce_splitSide hT hru)
      ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u)
    have hsum : (Finset.univ.filter fun x : hT.splitSide u r ↦
        valOf hT r dest u x = true).card +
        (Finset.univ.filter fun x : hT.splitSide u r ↦
        valOf hT r dest u x = false).card = Fintype.card (hT.splitSide u r) := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun x : hT.splitSide u r ↦ valOf hT r dest u x = true)
      simpa only [Bool.not_eq_true, Finset.card_univ] using this
    unfold branchK phiAt
    simp only [hru, ↓reduceDIte]
    omega
  · unfold branchK phiAt
    simp only [hru, ↓reduceDIte]
    calc (Finset.univ.filter fun x : hT.splitSide u r ↦ valOf hT r dest u x = true).card + 0
        ≤ Fintype.card (hT.splitSide u r) := Finset.card_le_univ _
      _ = sideCard hT r u := hside

private theorem phase1Potential_init_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (π : Equiv.Perm V) :
    phase1Potential hT r π (fun _ ↦ false) ≤ 3 * (Fintype.card V - 1) := by
  have hsum_le : totalK hT r π + totalPhi hT r π (fun _ ↦ false) ≤ Fintype.card V - 1 := by
    unfold totalK totalPhi
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ nbrFinset T r, (branchK hT r π u + phiAt hT r π (fun _ ↦ false) u)
        ≤ ∑ u ∈ nbrFinset T r, sideCard hT r u :=
          Finset.sum_le_sum fun u _ ↦ branchK_add_phiAt_le_sideCard hT r π u
      _ = Fintype.card V - 1 := by have := sum_sideCard_add_one hT r; omega
  unfold phase1Potential
  omega

private theorem two_le_phase1Potential_of_pos {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) (cool : V → Bool)
    (hpos : 0 < totalK hT r dest) :
    2 ≤ phase1Potential hT r dest cool ∧ rootBonus hT r dest ≤ 3 * totalK hT r dest := by
  classical
  by_cases hr : dest r = r
  · have hK_nz : ∃ u ∈ nbrFinset T r,
        ∃ x : hT.splitSide u r, valOf hT r dest u x = true := by
      by_contra hno
      push Not at hno
      have h0 : totalK hT r dest = 0 := by
        unfold totalK
        apply Finset.sum_eq_zero
        intro u hu
        unfold branchK
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        exact hno u hu x
      omega
    obtain ⟨u₁, hu₁, x₁, hx₁⟩ := hK_nz
    have hru₁ : T.Adj r u₁ := mem_nbrFinset.mp hu₁
    have hx₁_ne : x₁.1 ≠ r := (branchRoot_eq_of_mem hT hru₁ x₁.2).1
    have hdx₁_ne : dest x₁.1 ≠ r := fun h ↦ hx₁_ne (dest.injective (h.trans hr.symm))
    let u₂ := branchRoot hT r (dest x₁.1)
    have hru₂ : T.Adj r u₂ := adj_branchRoot hT hdx₁_ne
    have hdx₁_mem : dest x₁.1 ∈ hT.splitSide u₂ r := mem_splitSide_branchRoot hT hdx₁_ne
    have hu₂_ne : u₂ ≠ u₁ := by
      intro h
      rw [h] at hdx₁_mem
      simp only [valOf, decide_eq_true_eq] at hx₁
      exact hx₁ hdx₁_mem
    have hx₁_not : x₁.1 ∉ hT.splitSide u₂ r :=
      Set.disjoint_left.mp (disjoint_splitSide_of_ne hT hru₁ hru₂ hu₂_ne.symm) x₁.2
    obtain ⟨x₂, hx₂⟩ := exists_valOf_true_of_outside_maps_to hT dest hx₁_not hdx₁_mem
    have hb₁ : 1 ≤ branchK hT r dest u₁ := branchK_pos_of_exists hT dest ⟨x₁, hx₁⟩
    have hb₂ : 1 ≤ branchK hT r dest u₂ := branchK_pos_of_exists hT dest ⟨x₂, hx₂⟩
    have hu₂_mem : u₂ ∈ nbrFinset T r := mem_nbrFinset.mpr hru₂
    have hK2 : 2 ≤ totalK hT r dest := by
      unfold totalK
      have hsub : ({u₁, u₂} : Finset V) ⊆ nbrFinset T r := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hu₁
        · rw [Finset.mem_singleton] at hz; subst hz; exact hu₂_mem
      have hsum := Finset.sum_le_sum_of_subset (f := branchK hT r dest) hsub
      rw [Finset.sum_pair hu₂_ne.symm] at hsum
      omega
    have hrb : rootBonus hT r dest = 0 := by simp [rootBonus, hr]
    unfold phase1Potential
    omega
  · have hsr : dest.symm r ≠ r :=
      fun h ↦ hr ((congrArg dest h).symm.trans (dest.apply_symm_apply r))
    let u₁ := branchRoot hT r (dest.symm r)
    let u₂ := branchRoot hT r (dest r)
    have hru₁ : T.Adj r u₁ := adj_branchRoot hT hsr
    have hru₂ : T.Adj r u₂ := adj_branchRoot hT hr
    have hu₁_mem : u₁ ∈ nbrFinset T r := mem_nbrFinset.mpr hru₁
    have hu₂_mem : u₂ ∈ nbrFinset T r := mem_nbrFinset.mpr hru₂
    have hval₁ : valOf hT r dest u₁ ⟨dest.symm r, mem_splitSide_branchRoot hT hsr⟩ = true := by
      simp only [valOf, decide_eq_true_eq, Equiv.apply_symm_apply]
      exact hT.notMem_splitSide_of_adj hru₁.symm
    have hb₁ : 1 ≤ branchK hT r dest u₁ :=
      branchK_pos_of_exists hT dest ⟨⟨dest.symm r, mem_splitSide_branchRoot hT hsr⟩, hval₁⟩
    by_cases heq : u₂ = u₁
    · have hrb : rootBonus hT r dest = 1 := by simp [rootBonus, hr, u₁, u₂, heq]
      have hK1 : 1 ≤ totalK hT r dest := by
        unfold totalK
        exact le_trans hb₁ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu₁_mem)
      unfold phase1Potential
      omega
    · have hr_not : r ∉ hT.splitSide u₂ r := hT.notMem_splitSide_of_adj hru₂.symm
      obtain ⟨x₂, hx₂⟩ := exists_valOf_true_of_outside_maps_to hT dest hr_not
        (mem_splitSide_branchRoot hT hr)
      have hb₂ : 1 ≤ branchK hT r dest u₂ := branchK_pos_of_exists hT dest ⟨x₂, hx₂⟩
      have hK2 : 2 ≤ totalK hT r dest := by
        unfold totalK
        have hsub : ({u₁, u₂} : Finset V) ⊆ nbrFinset T r := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hu₁_mem
          · rw [Finset.mem_singleton] at hz; subst hz; exact hu₂_mem
        have hsum := Finset.sum_le_sum_of_subset (f := branchK hT r dest) hsub
        rw [Finset.sum_pair (Ne.symm heq)] at hsum
        omega
      have hrb : rootBonus hT r dest = 2 := by simp [rootBonus, hr, u₁, u₂, heq]
      unfold phase1Potential
      omega

private theorem branch_bubble_step_disjoint {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (steps : ∀ u, T.Adj r u → MatchingStep (T.induce (hT.splitSide u r))) :
    ((nbrFinset T r).toList.map fun u ↦
        if hru : T.Adj r u then (steps u hru).liftInduce else MatchingStep.id T).Pairwise
      (fun m₁ m₂ ↦ Disjoint m₁.support m₂.support) := by
  have hnd : (nbrFinset T r).toList.Nodup := Finset.nodup_toList _
  rw [List.pairwise_map]
  refine hnd.imp fun {u₁ u₂} hne ↦ ?_
  by_cases h₁ : T.Adj r u₁ <;> by_cases h₂ : T.Adj r u₂
  · simp only [h₁, h₂, ↓reduceDIte]
    exact (disjoint_splitSide_of_ne hT h₁ h₂ hne).mono
      (MatchingStep.liftInduce_support_subset _) (MatchingStep.liftInduce_support_subset _)
  · simp [h₂, Set.disjoint_left, MatchingStep.mem_support_iff]
  · simp [h₁, Set.disjoint_left, MatchingStep.mem_support_iff]
  · simp [h₁, Set.disjoint_left, MatchingStep.mem_support_iff]

private noncomputable def buildBranchStep {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (val : ∀ u, hT.splitSide u r → Bool)
    (allowRoot : V → Bool) :
    MatchingStep T :=
  let ms := (nbrFinset T r).toList.map fun u ↦
    if hru : T.Adj r u then
      (treeBubbleStep (isTree_induce_splitSide hT hru) ⟨u, hT.self_mem_splitSide u r⟩
        (val u) (allowRoot u)).liftInduce
    else MatchingStep.id T
  (mergeListSteps ms (branch_bubble_step_disjoint hT r fun u hru ↦
    treeBubbleStep (isTree_induce_splitSide hT hru) ⟨u, hT.self_mem_splitSide u r⟩
      (val u) (allowRoot u))).1

private theorem buildBranchStep_apply_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (val : ∀ u, hT.splitSide u r → Bool)
    (allowRoot : V → Bool) {u : V} (hru : T.Adj r u) (x : hT.splitSide u r) :
    (buildBranchStep hT r val allowRoot).perm x.1 =
      ((treeBubbleStep (isTree_induce_splitSide hT hru) ⟨u, hT.self_mem_splitSide u r⟩
        (val u) (allowRoot u)).perm x : V) := by
  classical
  let st := treeBubbleStep (isTree_induce_splitSide hT hru)
    ⟨u, hT.self_mem_splitSide u r⟩ (val u) (allowRoot u)
  let m_u := st.liftInduce
  have hm_u_mem : m_u ∈ (nbrFinset T r).toList.map (fun v ↦
      if hrv : T.Adj r v then
        (treeBubbleStep (isTree_induce_splitSide hT hrv) ⟨v, hT.self_mem_splitSide v r⟩
          (val v) (allowRoot v)).liftInduce
      else MatchingStep.id T) := by
    rw [List.mem_map]
    refine ⟨u, Finset.mem_toList.mpr (mem_nbrFinset.mpr hru), ?_⟩
    simp [hru, m_u, st]
  by_cases hx_fix : st.perm x = x
  · have hfix_u : m_u.perm x.1 = x.1 := by
      rw [MatchingStep.liftInduce_apply_mem st x.2, hx_fix]
    have hfix_all : ∀ m' ∈ (nbrFinset T r).toList.map (fun v ↦
        if hrv : T.Adj r v then
          (treeBubbleStep (isTree_induce_splitSide hT hrv) ⟨v, hT.self_mem_splitSide v r⟩
            (val v) (allowRoot v)).liftInduce
        else MatchingStep.id T), m'.perm x.1 = x.1 := by
      intro m' hm'
      rw [List.mem_map] at hm'
      obtain ⟨v, _, rfl⟩ := hm'
      by_cases hrv : T.Adj r v
      · simp only [hrv, ↓reduceDIte]
        by_cases huv : v = u
        · subst huv; exact hfix_u
        · exact MatchingStep.liftInduce_apply_notMem _
            (Set.disjoint_left.mp (disjoint_splitSide_of_ne hT hru hrv (Ne.symm huv)) x.2)
      · simp [hrv]
    unfold buildBranchStep
    rw [mergeListSteps_perm_of_forall_eq _ hfix_all, hx_fix]
  · have hne : m_u.perm x.1 ≠ x.1 := by
      rw [MatchingStep.liftInduce_apply_mem st x.2]
      exact fun h ↦ hx_fix (Subtype.ext h)
    unfold buildBranchStep
    rw [mergeListSteps_perm_of_mem _ hm_u_mem hne, MatchingStep.liftInduce_apply_mem st x.2]

private theorem buildBranchStep_apply_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (val : ∀ u, hT.splitSide u r → Bool)
    (allowRoot : V → Bool) :
    (buildBranchStep hT r val allowRoot).perm r = r := by
  classical
  unfold buildBranchStep
  apply mergeListSteps_perm_of_forall_eq
  intro m' hm'
  rw [List.mem_map] at hm'
  obtain ⟨v, _, rfl⟩ := hm'
  by_cases hrv : T.Adj r v
  · simp only [hrv, ↓reduceDIte]
    exact MatchingStep.liftInduce_apply_notMem _ (hT.notMem_splitSide_of_adj hrv.symm)
  · simp only [hrv, ↓reduceDIte, MatchingStep.id_perm, Equiv.Perm.one_apply]

private noncomputable def mergeBranchSwap {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) {w : V} (hrw : T.Adj r w)
    (val : ∀ u, hT.splitSide u r → Bool) (allowRoot : V → Bool)
    (hw_fix : (buildBranchStep hT r val allowRoot).perm w = w) : MatchingStep T := by
  classical
  let b := buildBranchStep hT r val allowRoot
  let sw := MatchingStep.swap hrw
  have hdisj : Disjoint sw.support b.support := by
    rw [Set.disjoint_left]
    intro v hv_sw hv_b
    rw [MatchingStep.mem_support_iff] at hv_sw hv_b
    have hvw : v = r ∨ v = w := by
      by_contra hnot
      push Not at hnot
      apply hv_sw
      simp [sw, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
    rcases hvw with hvr | hvw
    · rw [hvr] at hv_b
      exact hv_b (buildBranchStep_apply_root hT r val allowRoot)
    · rw [hvw] at hv_b
      exact hv_b hw_fix
  exact sw.merge b hdisj

private theorem totalK_eq_of_extract_false {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) (m : MatchingStep T)
    (allowRoot : V → Bool)
    (hm_mem : ∀ u (hru : T.Adj r u) (x : hT.splitSide u r),
      valOf hT r (dest * m.perm) u x =
        valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
          ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) (allowRoot u)).perm x)) :
    totalK hT r (dest * m.perm) = totalK hT r dest := by
  classical
  unfold totalK
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hru : T.Adj r u := mem_nbrFinset.mp hu
  let step_u := treeBubbleStep (isTree_induce_splitSide hT hru)
    ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) (allowRoot u)
  unfold branchK
  refine Finset.card_bij (fun x _ ↦ step_u.perm x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [← hm_mem u hru x]
  · intro a _ b _ h; exact step_u.perm.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨step_u.perm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h1 := hm_mem u hru (step_u.perm y)
      dsimp only [step_u] at *
      rw [h1, step_u.perm_perm]
      exact hy
    · exact step_u.perm_perm y

private theorem phase1_wait_step {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) (cool : V → Bool)
    {w : V} (hrw : T.Adj r w) (hcool_w : cool w = false)
    (hvw : valOf hT r dest w ⟨w, hT.self_mem_splitSide w r⟩ = false)
    (hxw : ∃ x : hT.splitSide w r, valOf hT r dest w x = true)
    (hKpos : 0 < totalK hT r dest) :
    ∃ (m : MatchingStep T) (cool' : V → Bool),
      CoolInv hT r (dest * m.perm) cool' ∧
      phase1Potential hT r (dest * m.perm) cool' + 2 ≤ phase1Potential hT r dest cool := by
  classical
  have hpot := two_le_phase1Potential_of_pos hT r dest cool hKpos
  let m := buildBranchStep hT r (valOf hT r dest) (fun _ ↦ true)
  refine ⟨m, fun _ ↦ false, fun _ _ h ↦ absurd h Bool.false_ne_true, ?_⟩
  have hm_r : m.perm r = r := buildBranchStep_apply_root hT r _ _
  have hm_mem : ∀ u (hru : T.Adj r u) (x : hT.splitSide u r),
      valOf hT r (dest * m.perm) u x =
        valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
          ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) true).perm x) := by
    intro u hru x
    simp only [valOf, Equiv.Perm.mul_apply, m, buildBranchStep_apply_mem hT r _ _ hru x]
  have hK_eq : totalK hT r (dest * m.perm) = totalK hT r dest :=
    totalK_eq_of_extract_false hT r dest m (fun _ ↦ true) hm_mem
  have hphi_u : ∀ u ∈ nbrFinset T r,
      phiAt hT r (dest * m.perm) (fun _ ↦ false) u ≤ phiAt hT r dest cool u := by
    intro u hu
    have hru : T.Adj r u := mem_nbrFinset.mp hu
    unfold phiAt
    simp only [hru, ↓reduceDIte]
    have hphi := (phi_step_ineq (isTree_induce_splitSide hT hru)
      (root := ⟨u, hT.self_mem_splitSide u r⟩) (val := valOf hT r dest u)
      (allowRoot := true) (extract := false) (cool := cool u)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl) (fun _ ↦ rfl)).1
    have hval_eq : valOf hT r (dest * m.perm) u =
        fun x ↦ if false = true ∧ x = ⟨u, hT.self_mem_splitSide u r⟩ then false
          else valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
            ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) true).perm x) := by
      funext x; simp only [Bool.false_eq_true, false_and, ↓reduceIte]; exact hm_mem u hru x
    rw [hval_eq]
    exact hphi
  have hphi_w : phiAt hT r (dest * m.perm) (fun _ ↦ false) w + 1 ≤
      phiAt hT r dest cool w := by
    unfold phiAt
    simp only [hrw, ↓reduceDIte, hcool_w]
    have hphi := (phi_step_ineq (isTree_induce_splitSide hT hrw)
      (root := ⟨w, hT.self_mem_splitSide w r⟩) (val := valOf hT r dest w)
      (allowRoot := true) (extract := false) (cool := false)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl) (fun h ↦ absurd h (by decide))).2
      rfl rfl hvw hxw
    have hval_eq : valOf hT r (dest * m.perm) w =
        fun x ↦ if false = true ∧ x = ⟨w, hT.self_mem_splitSide w r⟩ then false
          else valOf hT r dest w ((treeBubbleStep (isTree_induce_splitSide hT hrw)
            ⟨w, hT.self_mem_splitSide w r⟩ (valOf hT r dest w) true).perm x) := by
      funext x; simp only [Bool.false_eq_true, false_and, ↓reduceIte]; exact hm_mem w hrw x
    rw [hval_eq]
    exact hphi
  have hw_mem : w ∈ nbrFinset T r := mem_nbrFinset.mpr hrw
  have hPhi_lt : totalPhi hT r (dest * m.perm) (fun _ ↦ false) + 1 ≤
      totalPhi hT r dest cool := by
    unfold totalPhi
    have h1 := Finset.add_sum_erase (nbrFinset T r)
      (fun u ↦ phiAt hT r (dest * m.perm) (fun _ ↦ false) u) hw_mem
    have h2 := Finset.add_sum_erase (nbrFinset T r)
      (fun u ↦ phiAt hT r dest cool u) hw_mem
    have hrest : ∑ u ∈ (nbrFinset T r).erase w,
        phiAt hT r (dest * m.perm) (fun _ ↦ false) u ≤
        ∑ u ∈ (nbrFinset T r).erase w, phiAt hT r dest cool u :=
      Finset.sum_le_sum fun u hu ↦ hphi_u u (Finset.mem_of_mem_erase hu)
    omega
  have hrb_eq : rootBonus hT r (dest * m.perm) = rootBonus hT r dest := by
    by_cases hr : dest r = r
    · have hdest'_r : (dest * m.perm) r = r := by simp [hm_r, hr]
      simp [rootBonus, hr, hdest'_r]
    · have hdest'_r : (dest * m.perm) r = dest r := by rw [Equiv.Perm.mul_apply, hm_r]
      have hsr : dest.symm r ≠ r :=
        fun h ↦ hr ((congrArg dest h).symm.trans (dest.apply_symm_apply r))
      let u_s := branchRoot hT r (dest.symm r)
      have hru_s : T.Adj r u_s := adj_branchRoot hT hsr
      have hmem_s : dest.symm r ∈ hT.splitSide u_s r := mem_splitSide_branchRoot hT hsr
      have hm_symm_mem : (dest * m.perm).symm r ∈ hT.splitSide u_s r := by
        have hinv : (dest * m.perm).symm r = m.perm (dest.symm r) := by
          apply (dest * m.perm).injective
          rw [(dest * m.perm).apply_symm_apply, Equiv.Perm.mul_apply, m.perm_perm,
            Equiv.apply_symm_apply]
        rw [hinv]
        have hstep_mem := buildBranchStep_apply_mem hT r (valOf hT r dest) (fun _ ↦ true) hru_s
          ⟨dest.symm r, hmem_s⟩
        dsimp only [m]
        rw [hstep_mem]
        exact (treeBubbleStep (isTree_induce_splitSide hT hru_s)
          ⟨u_s, hT.self_mem_splitSide u_s r⟩ (valOf hT r dest u_s) true |>.perm
          ⟨dest.symm r, hmem_s⟩).2
      have hbr_s : branchRoot hT r ((dest * m.perm).symm r) = branchRoot hT r (dest.symm r) :=
        (branchRoot_eq_of_mem hT hru_s hm_symm_mem).2
      simp [rootBonus, hr, hdest'_r, hbr_s]
  unfold phase1Potential
  omega

private theorem phase1_step {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (dest : Equiv.Perm V) (cool : V → Bool)
    (hcool : CoolInv hT r dest cool) (hKpos : 0 < totalK hT r dest) :
    ∃ (m : MatchingStep T) (cool' : V → Bool),
      CoolInv hT r (dest * m.perm) cool' ∧
      phase1Potential hT r (dest * m.perm) cool' + 2 ≤ phase1Potential hT r dest cool := by
  classical
  have hpot := two_le_phase1Potential_of_pos hT r dest cool hKpos
  by_cases hr : dest r = r
  · have hK_nz : ∃ u ∈ nbrFinset T r,
        ∃ x : hT.splitSide u r, valOf hT r dest u x = true := by
      by_contra hno
      push Not at hno
      have h0 : totalK hT r dest = 0 := by
        unfold totalK
        apply Finset.sum_eq_zero
        intro u hu
        unfold branchK
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        exact hno u hu x
      omega
    obtain ⟨u₁, hu₁, x₁, hx₁⟩ := hK_nz
    have hru₁ : T.Adj r u₁ := mem_nbrFinset.mp hu₁
    have hx₁_ne : x₁.1 ≠ r := (branchRoot_eq_of_mem hT hru₁ x₁.2).1
    have hdx₁_ne : dest x₁.1 ≠ r := fun h ↦ hx₁_ne (dest.injective (h.trans hr.symm))
    let u₂ := branchRoot hT r (dest x₁.1)
    have hru₂ : T.Adj r u₂ := adj_branchRoot hT hdx₁_ne
    have hdx₁_mem : dest x₁.1 ∈ hT.splitSide u₂ r := mem_splitSide_branchRoot hT hdx₁_ne
    have hu₂_ne : u₂ ≠ u₁ := by
      intro h; rw [h] at hdx₁_mem; simp only [valOf, decide_eq_true_eq] at hx₁; exact hx₁ hdx₁_mem
    have hx₁_not : x₁.1 ∉ hT.splitSide u₂ r :=
      Set.disjoint_left.mp (disjoint_splitSide_of_ne hT hru₁ hru₂ hu₂_ne.symm) x₁.2
    obtain ⟨x₂, hx₂⟩ := exists_valOf_true_of_outside_maps_to hT dest hx₁_not hdx₁_mem
    obtain ⟨w, hrw, hcool_w, xw, hxw⟩ :
        ∃ w, T.Adj r w ∧ cool w = false ∧ ∃ x : hT.splitSide w r, valOf hT r dest w x = true := by
      by_cases hc₁ : cool u₁ = false
      · exact ⟨u₁, hru₁, hc₁, x₁, hx₁⟩
      · simp only [Bool.not_eq_false] at hc₁
        have hc₂ : cool u₂ = false := (hcool u₁ hru₁ hc₁).2 u₂ hu₂_ne
        exact ⟨u₂, hru₂, hc₂, x₂, hx₂⟩
    by_cases hvw : valOf hT r dest w ⟨w, hT.self_mem_splitSide w r⟩ = true
    · have hw_fix : (buildBranchStep hT r (valOf hT r dest) (fun _ ↦ true)).perm w = w := by
        rw [buildBranchStep_apply_mem hT r (valOf hT r dest) (fun _ ↦ true) hrw
          ⟨w, hT.self_mem_splitSide w r⟩, treeBubbleStep_apply_root_true _ hvw]
      let m := mergeBranchSwap hT r hrw (valOf hT r dest) (fun _ ↦ true) hw_fix
      refine ⟨m, fun _ ↦ false, fun _ _ h ↦ absurd h Bool.false_ne_true, ?_⟩
      have hm_r : m.perm r = w := by
        simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
          buildBranchStep_apply_root, MatchingStep.swap_perm, Equiv.swap_apply_left]
      have hm_mem : ∀ u (hru : T.Adj r u) (x : hT.splitSide u r),
          valOf hT r (dest * m.perm) u x =
            valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
              ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) true).perm x) := by
        intro u hru x
        let step_u := treeBubbleStep (isTree_induce_splitSide hT hru)
          ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) true
        have hbx : (buildBranchStep hT r (valOf hT r dest) (fun _ ↦ true)).perm x.1 =
            (step_u.perm x : V) :=
          buildBranchStep_apply_mem hT r _ _ hru x
        by_cases hx_r : (step_u.perm x : V) = r
        · exact absurd hx_r (branchRoot_eq_of_mem hT hru (step_u.perm x).2).1
        · by_cases hx_w : (step_u.perm x : V) = w
          · have huw : u = w := by
              have h1 := (branchRoot_eq_of_mem hT hru (step_u.perm x).2).2
              have h2 := (branchRoot_eq_of_mem hT hrw (hT.self_mem_splitSide w r)).2
              rw [hx_w] at h1
              exact h1.symm.trans h2
            subst huw
            have hx_eq : x = ⟨u, hT.self_mem_splitSide u r⟩ := by
              have hst_fix : step_u.perm ⟨u, hT.self_mem_splitSide u r⟩ =
                  ⟨u, hT.self_mem_splitSide u r⟩ :=
                treeBubbleStep_apply_root_true _ hvw
              apply step_u.perm.injective
              rw [hst_fix]
              exact Subtype.ext hx_w
            subst hx_eq
            have hmx : m.perm u = r := by
              simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
                hw_fix, MatchingStep.swap_perm, Equiv.swap_apply_right]
            simp only [valOf, Equiv.Perm.mul_apply, hmx, hr, hT.notMem_splitSide_of_adj hru.symm,
              not_false_eq_true, decide_true]
            rw [treeBubbleStep_apply_root_true _ hvw]
            exact hvw.symm
          · have hmx : m.perm x.1 = (step_u.perm x : V) := by
              simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
                hbx, MatchingStep.swap_perm, Equiv.swap_apply_of_ne_of_ne hx_r hx_w]
            simp only [valOf, Equiv.Perm.mul_apply, hmx]
            rfl
      have hK_eq : totalK hT r (dest * m.perm) = totalK hT r dest :=
        totalK_eq_of_extract_false hT r dest m (fun _ ↦ true) hm_mem
      have hPhi_le : totalPhi hT r (dest * m.perm) (fun _ ↦ false) ≤ totalPhi hT r dest cool := by
        unfold totalPhi
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hru : T.Adj r u := mem_nbrFinset.mp hu
        unfold phiAt
        simp only [hru, ↓reduceDIte]
        have hphi := (phi_step_ineq (isTree_induce_splitSide hT hru)
          (root := ⟨u, hT.self_mem_splitSide u r⟩) (val := valOf hT r dest u)
          (allowRoot := true) (extract := false) (cool := cool u)
          (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl) (fun _ ↦ rfl)).1
        have hval_eq : valOf hT r (dest * m.perm) u =
            fun x ↦ if false = true ∧ x = ⟨u, hT.self_mem_splitSide u r⟩ then false
              else valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
                ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) true).perm x) := by
          funext x
          simp only [Bool.false_eq_true, false_and, ↓reduceIte]
          exact hm_mem u hru x
        rw [hval_eq]
        exact hphi
      have hrb_before : rootBonus hT r dest = 0 := by simp [rootBonus, hr]
      have hdest'_r : (dest * m.perm) r = dest w := by simp [hm_r]
      have hdw_ne_r : dest w ≠ r := fun h ↦ hrw.ne.symm (dest.injective (h.trans hr.symm))
      have hdw_not_w : dest w ∉ hT.splitSide w r := by simpa [valOf] using hvw
      have hbr_dest' : branchRoot hT r (dest w) ≠ w := by
        intro h
        have hmem := mem_splitSide_branchRoot hT hdw_ne_r
        rw [h] at hmem
        exact hdw_not_w hmem
      have hsymm_r : (dest * m.perm).symm r = w := by
        apply (dest * m.perm).injective
        have hmw : m.perm w = r := by
          simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
            hw_fix, MatchingStep.swap_perm, Equiv.swap_apply_right]
        simp [Equiv.Perm.mul_apply, hmw, hr]
      have hbr_symm' : branchRoot hT r ((dest * m.perm).symm r) = w := by
        rw [hsymm_r]
        exact (branchRoot_eq_of_mem hT hrw (hT.self_mem_splitSide w r)).2
      have hrb_after : rootBonus hT r (dest * m.perm) = 2 := by
        simp [rootBonus, hdest'_r, hdw_ne_r, hbr_symm', hbr_dest']
      unfold phase1Potential
      omega
    · simp only [Bool.not_eq_true] at hvw
      exact phase1_wait_step hT r dest cool hrw hcool_w hvw ⟨xw, hxw⟩ hKpos
  · let w := branchRoot hT r (dest r)
    have hrw : T.Adj r w := adj_branchRoot hT hr
    have hdr_mem : dest r ∈ hT.splitSide w r := mem_splitSide_branchRoot hT hr
    have hcool_w : cool w = false := by
      cases hcw : cool w
      · rfl
      · exact absurd hdr_mem (hcool w hrw hcw).1
    by_cases hvw : valOf hT r dest w ⟨w, hT.self_mem_splitSide w r⟩ = true
    · let allowRoot : V → Bool := fun u ↦ decide (u ≠ w)
      have hw_fix : (buildBranchStep hT r (valOf hT r dest) allowRoot).perm w = w := by
        rw [buildBranchStep_apply_mem hT r (valOf hT r dest) allowRoot hrw
          ⟨w, hT.self_mem_splitSide w r⟩]
        have hal_w : allowRoot w = false := by simp [allowRoot]
        simp only [hal_w]
        exact congrArg Subtype.val (treeBubbleStep_apply_root_false _)
      let m := mergeBranchSwap hT r hrw (valOf hT r dest) allowRoot hw_fix
      let cool' : V → Bool := fun u ↦ decide (u = w)
      refine ⟨m, cool', ?_, ?_⟩
      · intro u hru hcu
        simp only [cool', decide_eq_true_eq] at hcu
        rcases hcu with rfl
        refine ⟨?_, ?_⟩
        · have hmr : m.perm r = w := by
            simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
              buildBranchStep_apply_root, MatchingStep.swap_perm, Equiv.swap_apply_left]
          simp only [Equiv.Perm.mul_apply, hmr]
          simpa [valOf] using hvw
        · intro v hv
          simp [cool', hv]
      · have hm_mem : ∀ u (hru : T.Adj r u) (x : hT.splitSide u r),
            valOf hT r (dest * m.perm) u x =
              if decide (u = w) = true ∧ x = ⟨u, hT.self_mem_splitSide u r⟩ then false
              else valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
                ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) (allowRoot u)).perm x) := by
          intro u hru x
          let step_u := treeBubbleStep (isTree_induce_splitSide hT hru)
            ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) (allowRoot u)
          have hbx : (buildBranchStep hT r (valOf hT r dest) allowRoot).perm x.1 =
              (step_u.perm x : V) :=
            buildBranchStep_apply_mem hT r _ _ hru x
          by_cases huw : u = w
          · rcases huw with rfl
            by_cases hxu : x = ⟨w, hT.self_mem_splitSide w r⟩
            · rcases hxu with rfl
              have hmx : m.perm w = r := by
                simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
                  MatchingStep.swap_perm]
                rw [hw_fix, Equiv.swap_apply_right]
              simp [valOf, hmx, hdr_mem]
            · have hx_val_ne_w : (step_u.perm x : V) ≠ w := by
                intro h
                have hst_fix : step_u.perm ⟨w, hT.self_mem_splitSide w r⟩ =
                    ⟨w, hT.self_mem_splitSide w r⟩ := by
                  have hal_w : allowRoot w = false := by simp [allowRoot]
                  dsimp only [step_u]
                  rw [hal_w]
                  exact treeBubbleStep_apply_root_false _
                apply hxu
                apply step_u.perm.injective
                rw [hst_fix]
                exact Subtype.ext h
              have hx_val_ne_r : (step_u.perm x : V) ≠ r :=
                (branchRoot_eq_of_mem hT hru (step_u.perm x).2).1
              have hmx : m.perm x.1 = (step_u.perm x : V) := by
                simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
                  hbx, MatchingStep.swap_perm]
                exact Equiv.swap_apply_of_ne_of_ne hx_val_ne_r hx_val_ne_w
              simp only [valOf, Equiv.Perm.mul_apply, hmx, decide_true, true_and, hxu, ↓reduceIte]
              rfl
          · have hx_val_ne_r : (step_u.perm x : V) ≠ r :=
              (branchRoot_eq_of_mem hT hru (step_u.perm x).2).1
            have hx_val_ne_w : (step_u.perm x : V) ≠ w := by
              intro h
              have h1 := (branchRoot_eq_of_mem hT hru (step_u.perm x).2).2
              have h2 := (branchRoot_eq_of_mem hT hrw (hT.self_mem_splitSide w r)).2
              rw [h] at h1
              exact huw (h1.symm.trans h2)
            have hmx : m.perm x.1 = (step_u.perm x : V) := by
              simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
                hbx, MatchingStep.swap_perm, Equiv.swap_apply_of_ne_of_ne hx_val_ne_r hx_val_ne_w]
            simp only [valOf, Equiv.Perm.mul_apply, hmx, decide_eq_true_eq, huw, false_and,
              ↓reduceIte]
            rfl
        have hK_u_eq : ∀ u ∈ nbrFinset T r, u ≠ w →
            branchK hT r (dest * m.perm) u = branchK hT r dest u := by
          intro u hu huw
          have hru : T.Adj r u := mem_nbrFinset.mp hu
          let step_u := treeBubbleStep (isTree_induce_splitSide hT hru)
            ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) (allowRoot u)
          unfold branchK
          refine Finset.card_bij (fun x _ ↦ step_u.perm x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hmm := hm_mem u hru x
            simp only [decide_eq_true_eq, huw, false_and, ↓reduceIte] at hmm
            rwa [← hmm]
          · intro a _ b _ h; exact step_u.perm.injective h
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨step_u.perm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hmm := hm_mem u hru (step_u.perm y)
              simp only [decide_eq_true_eq, huw, false_and, ↓reduceIte] at hmm
              dsimp only [step_u] at *
              rw [hmm, step_u.perm_perm]
              exact hy
            · exact step_u.perm_perm y
        have hK_w_eq : branchK hT r (dest * m.perm) w + 1 = branchK hT r dest w := by
          let step_w := treeBubbleStep (isTree_induce_splitSide hT hrw)
            ⟨w, hT.self_mem_splitSide w r⟩ (valOf hT r dest w) (allowRoot w)
          have hst_fix : step_w.perm ⟨w, hT.self_mem_splitSide w r⟩ =
              ⟨w, hT.self_mem_splitSide w r⟩ := by
            have hal_w : allowRoot w = false := by simp [allowRoot]
            simp only [step_w, hal_w]
            exact treeBubbleStep_apply_root_false _
          let S' := Finset.univ.filter fun x : hT.splitSide w r ↦
            valOf hT r (dest * m.perm) w x = true
          let S := Finset.univ.filter fun x : hT.splitSide w r ↦ valOf hT r dest w x = true
          have hroot_not : ⟨w, hT.self_mem_splitSide w r⟩ ∉ S' := by
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
            have hmm := hm_mem w hrw ⟨w, hT.self_mem_splitSide w r⟩
            simpa using hmm
          have hroot_mem : ⟨w, hT.self_mem_splitSide w r⟩ ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          have hcard_bij : S'.card = (S.erase ⟨w, hT.self_mem_splitSide w r⟩).card := by
            refine Finset.card_bij (fun x _ ↦ step_w.perm x) ?_ ?_ ?_
            · intro x hx
              have hx_ne : x ≠ ⟨w, hT.self_mem_splitSide w r⟩ := fun h ↦ hroot_not (h ▸ hx)
              have hmm := hm_mem w hrw x
              simp only [decide_eq_true_eq, true_and, hx_ne, ↓reduceIte] at hmm
              simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rw [hmm] at hx
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
              intro h; apply hx_ne; apply step_w.perm.injective; rw [h, hst_fix]
            · intro a _ b _ h; exact step_w.perm.injective h
            · intro y hy
              rcases Finset.mem_erase.mp hy with ⟨hy_ne, hyS⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
              have hpy_ne : step_w.perm y ≠ ⟨w, hT.self_mem_splitSide w r⟩ := by
                intro h; apply hy_ne; apply step_w.perm.injective; rw [h, hst_fix]
              refine ⟨step_w.perm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have hmm := hm_mem w hrw (step_w.perm y)
                simp only [decide_eq_true_eq, true_and, hpy_ne, ↓reduceIte] at hmm
                dsimp only [step_w] at *
                rw [hmm, step_w.perm_perm]
                exact hyS
              · exact step_w.perm_perm y
          have hcard_S := Finset.card_erase_add_one hroot_mem
          change S'.card + 1 = S.card
          omega
        have hw_mem : w ∈ nbrFinset T r := mem_nbrFinset.mpr hrw
        have hK_lt : totalK hT r (dest * m.perm) + 1 = totalK hT r dest := by
          unfold totalK
          rw [← Finset.add_sum_erase (nbrFinset T r) _ hw_mem,
            ← Finset.add_sum_erase (nbrFinset T r) _ hw_mem]
          have hsum_eq : ∑ u ∈ (nbrFinset T r).erase w, branchK hT r (dest * m.perm) u =
              ∑ u ∈ (nbrFinset T r).erase w, branchK hT r dest u :=
            Finset.sum_congr rfl fun u hu ↦
              hK_u_eq u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
          omega
        have hPhi_le : totalPhi hT r (dest * m.perm) cool' ≤ totalPhi hT r dest cool := by
          unfold totalPhi
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hru : T.Adj r u := mem_nbrFinset.mp hu
          unfold phiAt
          simp only [hru, ↓reduceDIte]
          have hval_eq : valOf hT r (dest * m.perm) u =
              fun x ↦ if decide (u = w) = true ∧ x = ⟨u, hT.self_mem_splitSide u r⟩ then false
                else valOf hT r dest u ((treeBubbleStep (isTree_induce_splitSide hT hru)
                  ⟨u, hT.self_mem_splitSide u r⟩ (valOf hT r dest u) (allowRoot u)).perm x) := by
            funext x; exact hm_mem u hru x
          rw [hval_eq]
          refine (phi_step_ineq (isTree_induce_splitSide hT hru)
            (root := ⟨u, hT.self_mem_splitSide u r⟩) (val := valOf hT r dest u)
            (allowRoot := allowRoot u) (extract := decide (u = w)) (cool := cool u)
            ?_ ?_ ?_).1
          · intro heq
            simp only [decide_eq_true_eq] at heq
            subst heq
            exact ⟨by simp [allowRoot], hvw⟩
          · intro heq
            simp only [decide_eq_false_iff_not] at heq
            simp [allowRoot, heq]
          · intro hc
            by_contra heq
            simp only [Bool.not_eq_false, decide_eq_true_eq] at heq
            subst heq
            exact absurd hc (by simp [hcool_w])
        have hrb_diff : rootBonus hT r dest ≤ rootBonus hT r (dest * m.perm) + 1 := by
          by_cases hdw : dest w = r
          · have hsr : dest.symm r = w := dest.injective (by simpa using hdw.symm)
            have hbr_s : branchRoot hT r (dest.symm r) = w := by
              rw [hsr]
              exact (branchRoot_eq_of_mem hT hrw (hT.self_mem_splitSide w r)).2
            have hrb1 : rootBonus hT r dest = 1 := by simp [rootBonus, hr, w, hbr_s]
            omega
          · have hm_r : (dest * m.perm) r = dest w := by
              have hmw : m.perm r = w := by
                simp only [m, mergeBranchSwap, MatchingStep.merge_perm, Equiv.Perm.mul_apply,
                  buildBranchStep_apply_root, MatchingStep.swap_perm, Equiv.swap_apply_left]
              simp [hmw]
            have hrb'_ge : 1 ≤ rootBonus hT r (dest * m.perm) := by
              unfold rootBonus
              simp only [hm_r, hdw, ↓reduceIte]
              split_ifs <;> omega
            have hrb_le : rootBonus hT r dest ≤ 2 := by
              unfold rootBonus
              split_ifs <;> omega
            omega
        have hrb_after_bound :
            rootBonus hT r (dest * m.perm) ≤ 3 * totalK hT r (dest * m.perm) := by
          by_cases hK0 : totalK hT r (dest * m.perm) = 0
          · by_cases hr' : (dest * m.perm) r = r
            · simp [rootBonus, hr']
            · exfalso
              have hsr' : (dest * m.perm).symm r ≠ r := fun h ↦
                hr' ((congrArg (dest * m.perm) h).symm.trans ((dest * m.perm).apply_symm_apply r))
              let u' := branchRoot hT r ((dest * m.perm).symm r)
              have hru' : T.Adj r u' := adj_branchRoot hT hsr'
              have hval' : valOf hT r (dest * m.perm) u'
                  ⟨(dest * m.perm).symm r, mem_splitSide_branchRoot hT hsr'⟩ = true := by
                simp only [valOf, decide_eq_true_eq, Equiv.apply_symm_apply]
                exact hT.notMem_splitSide_of_adj hru'.symm
              have hb' := branchK_pos_of_exists hT (dest * m.perm)
                ⟨⟨(dest * m.perm).symm r, mem_splitSide_branchRoot hT hsr'⟩, hval'⟩
              have hu'_mem : u' ∈ nbrFinset T r := mem_nbrFinset.mpr hru'
              have hle_tot : branchK hT r (dest * m.perm) u' ≤ totalK hT r (dest * m.perm) :=
                Finset.single_le_sum (f := branchK hT r (dest * m.perm))
                  (fun _ _ ↦ Nat.zero_le _) hu'_mem
              exact Nat.not_succ_le_zero _ (le_trans hb' (hK0 ▸ hle_tot))
          · exact (two_le_phase1Potential_of_pos hT r (dest * m.perm) cool'
              (Nat.pos_of_ne_zero hK0)).2
        unfold phase1Potential at hpot ⊢
        omega
    · simp only [Bool.not_eq_true] at hvw
      have hr_not : r ∉ hT.splitSide w r := hT.notMem_splitSide_of_adj hrw.symm
      obtain ⟨xw, hxw⟩ := exists_valOf_true_of_outside_maps_to hT dest hr_not hdr_mem
      exact phase1_wait_step hT r dest cool hrw hcool_w hvw ⟨xw, hxw⟩ hKpos

private theorem phase1_routing_exists {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (π : Equiv.Perm V) :
    ∃ p : RoutingProtocol T,
      p.length ≤ 3 * (Fintype.card V - 1) / 2 ∧
      (π * (RoutingProtocol.perm p)⁻¹) r = r ∧
      ∀ u, T.Adj r u → ∀ x : hT.splitSide u r,
        (π * (RoutingProtocol.perm p)⁻¹) x.1 ∈ hT.splitSide u r := by
  classical
  suffices h : ∀ (pot : ℕ) (σ : Equiv.Perm V) (cool : V → Bool),
      phase1Potential hT r (π * σ⁻¹) cool ≤ pot →
      CoolInv hT r (π * σ⁻¹) cool →
      ∃ q : RoutingProtocol T,
        q.length ≤ pot / 2 ∧
        (π * (RoutingProtocol.perm q * σ)⁻¹) r = r ∧
        ∀ u, T.Adj r u → ∀ x : hT.splitSide u r,
          (π * (RoutingProtocol.perm q * σ)⁻¹) x.1 ∈ hT.splitSide u r by
    obtain ⟨p, hlen, hspec⟩ := h (3 * (Fintype.card V - 1)) 1 (fun _ ↦ false)
      (by simpa using phase1Potential_init_le hT r π) (fun _ _ hc ↦ absurd hc Bool.false_ne_true)
    refine ⟨p, hlen, ?_⟩
    simpa using hspec
  intro pot
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro σ cool hpot hcool
    by_cases hK0 : totalK hT r (π * σ⁻¹) = 0
    · refine ⟨[], by simp, ?_, ?_⟩
      · simp only [RoutingProtocol.perm_nil, one_mul]
        by_contra hr
        have hsr : (π * σ⁻¹).symm r ≠ r := fun h ↦
          hr ((congrArg (π * σ⁻¹) h).symm.trans ((π * σ⁻¹).apply_symm_apply r))
        let u := branchRoot hT r ((π * σ⁻¹).symm r)
        have hru : T.Adj r u := adj_branchRoot hT hsr
        have hval : valOf hT r (π * σ⁻¹) u
            ⟨(π * σ⁻¹).symm r, mem_splitSide_branchRoot hT hsr⟩ = true := by
          simp only [valOf, decide_eq_true_eq, Equiv.apply_symm_apply]
          exact hT.notMem_splitSide_of_adj hru.symm
        have hb := branchK_pos_of_exists hT (π * σ⁻¹)
          ⟨⟨(π * σ⁻¹).symm r, mem_splitSide_branchRoot hT hsr⟩, hval⟩
        have hu_mem : u ∈ nbrFinset T r := mem_nbrFinset.mpr hru
        have hle_tot : branchK hT r (π * σ⁻¹) u ≤ totalK hT r (π * σ⁻¹) :=
          Finset.single_le_sum (f := branchK hT r (π * σ⁻¹))
            (fun _ _ ↦ Nat.zero_le _) hu_mem
        exact Nat.not_succ_le_zero _ (le_trans hb (hK0 ▸ hle_tot))
      · intro u hru x
        have hu_mem : u ∈ nbrFinset T r := mem_nbrFinset.mpr hru
        have hbu : branchK hT r (π * σ⁻¹) u = 0 := by
          have hle_tot : branchK hT r (π * σ⁻¹) u ≤ totalK hT r (π * σ⁻¹) :=
            Finset.single_le_sum (f := branchK hT r (π * σ⁻¹))
              (fun _ _ ↦ Nat.zero_le _) hu_mem
          omega
        unfold branchK at hbu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hbu
        have hx := hbu (Finset.mem_univ x)
        simp only [valOf, Bool.not_eq_true, decide_eq_false_iff_not, not_not] at hx
        simpa using hx
    · have hKpos : 0 < totalK hT r (π * σ⁻¹) := Nat.pos_of_ne_zero hK0
      have h2_le := (two_le_phase1Potential_of_pos hT r (π * σ⁻¹) cool hKpos).1
      obtain ⟨m, cool', hcool', hdrop⟩ := phase1_step hT r (π * σ⁻¹) cool hcool hKpos
      have heq_dest : (π * σ⁻¹) * m.perm = π * (m.perm * σ)⁻¹ := by
        rw [mul_inv_rev, m.perm_inv, mul_assoc]
      rw [heq_dest] at hcool' hdrop
      have hpot' : phase1Potential hT r (π * (m.perm * σ)⁻¹) cool' ≤ pot - 2 := by omega
      obtain ⟨q, hqlen, hqspec⟩ := ih (pot - 2) (by omega) (m.perm * σ) cool' hpot' hcool'
      refine ⟨m :: q, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simpa [RoutingProtocol.perm_cons, mul_assoc] using hqspec

/-- **Alon–Chung–Graham (1994), tree routing distance bound**: for every finite tree `T` and
permutation `π`, `rt(T, π) ≤ 3 * |V|`. -/
theorem routingDist_isTree_le :
    ∀ (n : ℕ) (V : Type*) [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n → ∀ (π : Equiv.Perm V),
      routingDist T π ≤ 3 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT hcard π
    classical
    by_cases hn2 : 2 ≤ n
    · obtain ⟨r, hr⟩ := exists_centroid_of_isTree hT (hcard ▸ hn2)
      obtain ⟨p₁, hp₁_len, hdest_r, hdest_mem⟩ := phase1_routing_exists hT r π
      let dest : Equiv.Perm V := π * (RoutingProtocol.perm p₁)⁻¹
      have hdest_perm_branch : ∀ u (hru : T.Adj r u),
          ∃ qu : RoutingProtocol (T.induce (hT.splitSide u r)),
            qu.length ≤ 3 * (n / 2) ∧
            ∀ x : hT.splitSide u r, (RoutingProtocol.perm qu x : V) = dest x.1 := by
        intro u hru
        have hmap : ∀ x : hT.splitSide u r, dest x.1 ∈ hT.splitSide u r := hdest_mem u hru
        let f : hT.splitSide u r → hT.splitSide u r := fun x ↦ ⟨dest x.1, hmap x⟩
        have hinj : Function.Injective f := fun x y hxy ↦
          Subtype.ext (dest.injective (congrArg Subtype.val hxy))
        let σu : Equiv.Perm (hT.splitSide u r) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
        have hcard_u : Fintype.card (hT.splitSide u r) ≤ n / 2 := by
          have hs := hr u hru
          rw [sideCard_eq_card_subtype] at hs
          omega
        have hlt : Fintype.card (hT.splitSide u r) < n := by omega
        have hdist := ih (Fintype.card (hT.splitSide u r)) hlt (hT.splitSide u r)
          (isTree_induce_splitSide hT hru) rfl σu
        have hex : ∃ q : RoutingProtocol (T.induce (hT.splitSide u r)),
            RoutingProtocol.perm q = σu := by
          obtain ⟨q, hq, _⟩ := RoutingProtocol.exists_of_connected
            (isTree_induce_splitSide hT hru).connected σu
          exact ⟨q, hq⟩
        obtain ⟨qu, hqu_len, hqu_perm⟩ := exists_protocol_eq_routingDist hex
        refine ⟨qu, by omega, fun x ↦ ?_⟩
        rw [hqu_perm]
        rfl
      let ps : List (Set V × RoutingProtocol T) :=
        (nbrFinset T r).toList.map fun u ↦
          if hru : T.Adj r u then
            (hT.splitSide u r, RoutingProtocol.liftInduce (hdest_perm_branch u hru).choose)
          else (∅, [])
      have hps_disj : ps.Pairwise (fun a b ↦ Disjoint a.1 b.1) := by
        have hnd : (nbrFinset T r).toList.Nodup := Finset.nodup_toList _
        rw [List.pairwise_map]
        refine hnd.imp fun {u₁ u₂} hne ↦ ?_
        by_cases h₁ : T.Adj r u₁ <;> by_cases h₂ : T.Adj r u₂
        · simp only [h₁, h₂, ↓reduceDIte]
          exact disjoint_splitSide_of_ne hT h₁ h₂ hne
        · simp [h₂]
        · simp [h₁]
        · simp [h₁]
      have hps_supp : ∀ a ∈ ps, ∀ m ∈ a.2, m.support ⊆ a.1 := by
        intro a ha m hm
        rw [List.mem_map] at ha
        obtain ⟨u, _, rfl⟩ := ha
        by_cases hru : T.Adj r u
        · simp only [hru, ↓reduceDIte] at hm ⊢
          exact RoutingProtocol.support_liftInduce _ m hm
        · simp [hru] at hm
      obtain ⟨p₂, _, hp₂_len, hp₂_mem, hp₂_not⟩ := mergeListProtocols ps hps_disj hps_supp
      have hp₂_len_le : p₂.length ≤ 3 * (n / 2) := by
        refine hp₂_len (3 * (n / 2)) fun a ha ↦ ?_
        rw [List.mem_map] at ha
        obtain ⟨u, _, rfl⟩ := ha
        by_cases hru : T.Adj r u
        · simp only [hru, ↓reduceDIte, RoutingProtocol.length_liftInduce]
          exact (hdest_perm_branch u hru).choose_spec.1
        · simp [hru]
      have hp₂_perm : RoutingProtocol.perm p₂ = dest := by
        ext v
        by_cases hvr : v = r
        · rw [hvr]
          have hnot : ∀ a ∈ ps, r ∉ a.1 := by
            intro a ha
            rw [List.mem_map] at ha
            obtain ⟨u, _, rfl⟩ := ha
            by_cases hru : T.Adj r u
            · simp only [hru, ↓reduceDIte]
              exact hT.notMem_splitSide_of_adj hru.symm
            · simp only [hru, ↓reduceDIte, Set.mem_empty_iff_false, not_false_eq_true]
          rw [hp₂_not r hnot, hdest_r]
        · let u := branchRoot hT r v
          have hru : T.Adj r u := adj_branchRoot hT hvr
          have hvm : v ∈ hT.splitSide u r := mem_splitSide_branchRoot hT hvr
          have ha_mem : (hT.splitSide u r,
              RoutingProtocol.liftInduce (hdest_perm_branch u hru).choose) ∈ ps := by
            rw [List.mem_map]
            refine ⟨u, Finset.mem_toList.mpr (mem_nbrFinset.mpr hru), ?_⟩
            simp [hru]
          rw [hp₂_mem _ ha_mem v hvm, RoutingProtocol.perm_liftInduce_apply_mem _ hvm]
          exact (hdest_perm_branch u hru).choose_spec.2 ⟨v, hvm⟩
      refine le_trans (routingDist_le_of_protocol (p₁ ++ p₂) ?_) ?_
      · rw [RoutingProtocol.perm_append, hp₂_perm]
        simp [dest]
      · rw [List.length_append]
        omega
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hπ : π = 1 := Subsingleton.elim π 1
      simp [hπ]

/-- **Alon–Chung–Graham (1994), tree routing number bound**: for every finite tree `T`,
`rt(T) ≤ 3 * |V|`. -/
theorem routingNumber_isTree_le {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    routingNumber T ≤ 3 * Fintype.card V :=
  routingNumber_le_iff.mpr fun π ↦ routingDist_isTree_le (Fintype.card V) V hT rfl π

/-- **Alon–Chung–Graham (1994) linear routing bound** (Eq. `eq:rt-n` of arXiv:2402.02403):
for every finite connected graph `G`, `rt(G) ≤ 3 * |V|`. -/
theorem routingNumber_le_three_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    routingNumber G ≤ 3 * Fintype.card V := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (routingNumber_le_of_le hTG hT.connected).trans (routingNumber_isTree_le hT)

end TreeRoute

end Papers.arxiv_2402_02403
