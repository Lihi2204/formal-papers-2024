module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Separation and Disjoint Neighborhoods of Short Cycles Under Local Edge Sparsity

Deterministic short-cycle separation and neighborhood disjointness used in the proof of
Lemma `\label{l: far from cycles}` in Diskin--Krivelevich (`arXiv:2408.04599`): under local
edge sparsity `(P2)`, any two distinct cycles of length at most `⌊1 / (4c)⌋` lie at graph
distance strictly exceeding `⌊1 / (4c)⌋`, so their closed `r`-neighborhoods are pairwise disjoint
whenever `2 * r ≤ ⌊1 / (4c)⌋`.

## Main declarations

- `Papers.arxiv_2408_04599.edgeSetVerts`, `shortCycleEdgeSets`, `cycleBall`: incident vertex
  sets, short cycle edge finsets, and closed `r`-neighborhoods of cycles.
- `Papers.arxiv_2408_04599.card_add_one_le_inducedEdgeCount_of_two_cycles`: edge excess
  `|E(U)| ≥ |U| + 1` on connected subsets containing two distinct cycles.
- `Papers.arxiv_2408_04599.two_short_cycles_edist_gt`, `disjoint_cycleBall_of_ne`: distance
  separation and disjoint `r`-neighborhoods for short cycles.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

section ShortCyclesInBalls

/-- If the induced subgraph on the closed `r`-ball around `u₀` in `H` contains a cycle, then `H`
itself contains a cycle of length at most `2 * r + 1` rooted inside `H.metricBall u₀ r`. -/
lemma exists_isCycle_length_le_of_not_isAcyclic_metricBall {W : Type*}
    (H : SimpleGraph W) (u₀ : W) (r : ℕ)
    (hnot : ¬ (H.induce (H.metricBall u₀ r)).IsAcyclic) :
    ∃ (w : W) (c : H.Walk w w), w ∈ H.metricBall u₀ r ∧ c.IsCycle ∧ c.length ≤ 2 * r + 1 := by
  classical
  by_contra hno
  push Not at hno
  let B : Set W := H.metricBall u₀ r
  have hex : ∀ x : B, ∃ p : H.Walk u₀ x.1, p.IsPath ∧ p.length ≤ r := by
    intro x
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp x.2
    exact ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length.trans hp⟩
  let geo : ∀ x : B, H.Walk u₀ x.1 := fun x ↦ Classical.choose (hex x)
  have geo_isPath : ∀ x : B, (geo x).IsPath := fun x ↦ (Classical.choose_spec (hex x)).1
  have geo_len : ∀ x : B, (geo x).length ≤ r := fun x ↦ (Classical.choose_spec (hex x)).2
  have geo_supp_mem : ∀ (x : B) (w : W), w ∈ (geo x).support → w ∈ H.metricBall u₀ r := by
    intro x w hw
    refine mem_metricBall_iff_exists_walk.mpr ⟨(geo x).takeUntil w hw, ?_⟩
    exact ((geo x).length_takeUntil_le_length hw).trans (geo_len x)
  have geo_eq : ∀ (x : B) (q : H.Walk u₀ x.1), q.IsPath → q.length ≤ r → q = geo x := by
    intro x q hq hqlen
    by_contra hne
    obtain ⟨w, _, hw_geo, c, hc, hclen⟩ := hq.exists_isCycle_length_le_add_of_ne (geo_isPath x) hne
    have hgt := hno w c (geo_supp_mem x w hw_geo) hc
    have hgx := geo_len x
    omega
  have geo_adj : ∀ (x y : B) (hadj : H.Adj x.1 y.1),
      geo y = (geo x).concat hadj ∨ geo x = (geo y).concat hadj.symm := by
    intro x y hadj
    by_cases hy : y.1 ∈ (geo x).support
    · right
      let q := (geo x).takeUntil y.1 hy
      have hq_path : q.IsPath := (geo_isPath x).takeUntil hy
      have hq_lt : q.length < (geo x).length := Walk.length_takeUntil_lt_length hy hadj.ne'
      have hq_eq : q = geo y := geo_eq y q hq_path (by have := geo_len x; omega)
      let rem := (geo x).dropUntil y.1 hy
      have hrem_path : rem.IsPath := (geo_isPath x).dropUntil hy
      have hrem_len : rem.length ≤ r :=
        (Walk.length_dropUntil_le_length _ hy).trans (geo_len x)
      have hspec : q.append rem = geo x := Walk.take_spec (geo x) hy
      have hrem_one : rem.length = 1 := by
        by_contra hne1
        have hrem_ne0 : rem.length ≠ 0 := by
          intro h0
          have hnil : rem.Nil := Walk.length_eq_zero_iff.mp h0
          have hyx : y.1 = x.1 := by
            have h0' : ∀ {a b : W} (p : H.Walk a b), p.Nil → a = b := by
              intro a b p hp; cases hp; rfl
            exact h0' rem hnil
          exact hadj.ne' hyx
        have hrem_ne_walk : rem ≠ hadj.symm.toWalk := fun h ↦ by simp [h] at hne1
        obtain ⟨w, hw_rem, _, c, hc, hclen⟩ :=
          hrem_path.exists_isCycle_length_le_add_of_ne
            (Path.singleton hadj.symm).isPath hrem_ne_walk
        have hw_mem : w ∈ H.metricBall u₀ r :=
          geo_supp_mem x w (hspec ▸ (Walk.mem_support_append_iff q rem).mpr (Or.inr hw_rem))
        have hgt := hno w c hw_mem hc
        simp only [Path.singleton_coe, Walk.length_cons, Walk.length_nil] at hclen
        omega
      have hwalk_len_one : ∀ {a b : W} (p : H.Walk a b) (hab : H.Adj a b),
          p.length = 1 → p = hab.toWalk := by
        intro a b p
        cases p with
        | nil => intro _ h; simp at h
        | cons h1 p' =>
          cases p' with
          | nil => intro _ _; rfl
          | cons _ _ => intro _ h; simp at h
      have hrem_eq : rem = hadj.symm.toWalk := hwalk_len_one rem hadj.symm hrem_one
      rw [← hspec, hq_eq, hrem_eq, Walk.concat_eq_append]
    · left
      let p' := (geo x).concat hadj
      have hp'_path : p'.IsPath := (geo_isPath x).concat hy hadj
      have hp'_len : p'.length ≤ r + 1 := by simp [p']; have := geo_len x; omega
      by_contra hne
      obtain ⟨w, _, hw_geo, c, hc, hclen⟩ :=
        hp'_path.exists_isCycle_length_le_add_of_ne (geo_isPath y) (Ne.symm hne)
      have hgt := hno w c (geo_supp_mem y w hw_geo) hc
      have hgy := geo_len y
      omega
  apply hnot
  intro v₀ c hc
  have hn : 3 ≤ c.length := hc.three_le_length
  have : Nonempty (Fin c.length) := ⟨⟨0, by omega⟩⟩
  let f : Fin c.length → ℕ := fun i ↦ (geo (c.getVert i.1)).length
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  let v_max : B := c.getVert i₀.1
  let c' : (H.induce B).Walk v_max v_max := c.rotate v_max (c.getVert_mem_support i₀.1)
  have hc' : c'.IsCycle := hc.rotate _
  have hmax : ∀ z : B, z ∈ c'.support → (geo z).length ≤ (geo v_max).length := by
    intro z hz
    rw [Walk.mem_support_rotate_iff] at hz
    obtain ⟨k, rfl, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hlt : k < c.length
    · exact hi₀ ⟨k, hlt⟩ (Finset.mem_univ _)
    · have hkeq : k = c.length := by omega
      subst hkeq
      rw [c.getVert_length, ← Walk.getVert_zero c]
      exact hi₀ ⟨0, by omega⟩ (Finset.mem_univ _)
  let v_next : B := c'.snd
  let v_prev : B := c'.penultimate
  have hadj_next : H.Adj v_max.1 v_next.1 := c'.adj_snd hc'.not_nil
  have hadj_prev : H.Adj v_prev.1 v_max.1 := c'.adj_penultimate hc'.not_nil
  have hmem_next : v_next ∈ c'.support := c'.getVert_mem_support 1
  have hmem_prev : v_prev ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
  have hcase_next : geo v_max = (geo v_next).concat hadj_next.symm := by
    rcases geo_adj v_max v_next hadj_next with h1 | h2
    · exfalso
      have hlen1 : (geo v_next).length = (geo v_max).length + 1 := by simp [h1]
      have := hmax v_next hmem_next
      omega
    · exact h2
  have hcase_prev : geo v_max = (geo v_prev).concat hadj_prev := by
    rcases geo_adj v_prev v_max hadj_prev with h1 | h2
    · exact h1
    · exfalso
      have hlen2 : (geo v_prev).length = (geo v_max).length + 1 := by simp [h2]
      have := hmax v_prev hmem_prev
      omega
  have heq_snd := congrArg (fun p : H.Walk u₀ v_max.1 ↦ p.reverse.snd)
    (hcase_next.symm.trans hcase_prev)
  simp only [Walk.reverse_concat, Walk.snd_cons] at heq_snd
  exact hc'.snd_ne_penultimate (Subtype.ext heq_snd)

end ShortCyclesInBalls

section CycleEdgeSetsAndExcess

variable {V : Type*} [Fintype V]

/-- Finite set of incident vertices of an edge finset `E : Finset (Sym2 V)`. -/
noncomputable def edgeSetVerts (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ e ∈ E, u ∈ e

@[simp] lemma mem_edgeSetVerts_iff {E : Finset (Sym2 V)} {u : V} :
    u ∈ edgeSetVerts E ↔ ∃ e ∈ E, u ∈ e := by
  classical simp [edgeSetVerts]

/-- Finite set of edge finsets of simple cycles in `G` of length at most `L`. -/
noncomputable def shortCycleEdgeSets (G : SimpleGraph V) (L : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter fun E ↦
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ L ∧ c.edges.toFinset = E

@[simp] lemma mem_shortCycleEdgeSets_iff [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    {E : Finset (Sym2 V)} :
    E ∈ shortCycleEdgeSets G L ↔
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ L ∧ c.edges.toFinset = E := by
  classical
  simp only [shortCycleEdgeSets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, v, c, hc, hlen, rfl⟩
    exact ⟨v, c, hc, hlen, by congr 1; exact Subsingleton.elim _ _⟩
  · rintro ⟨v, c, hc, hlen, rfl⟩
    refine ⟨fun e he ↦ ?_, v, c, hc, hlen, by congr 1; exact Subsingleton.elim _ _⟩
    rw [List.mem_toFinset] at he
    exact G.mem_edgeFinset.mpr (c.edges_subset_edgeSet he)

lemma edgeSetVerts_edges_toFinset_eq_support [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) :
    edgeSetVerts c.edges.toFinset = c.support.toFinset := by
  ext u
  rw [mem_edgeSetVerts_iff, List.mem_toFinset]
  simp only [List.mem_toFinset]
  constructor
  · rintro ⟨e, he, hue⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges he
      · exact c.snd_mem_support_of_mem_edges he
  · intro hu
    have hnil : ¬ c.Nil := hc.not_nil
    cases c with
    | nil => exact (hnil Walk.Nil.nil).elim
    | @cons _ w _ hadj q =>
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | huq
      · exact ⟨s(u, w), List.Mem.head _, Sym2.mem_mk_left _ _⟩
      · have hq_nil : ¬ q.Nil := by
          intro hq0
          cases hq0
          simp only [Walk.support_nil, List.mem_singleton] at huq
          subst huq
          exact hadj.ne rfl
        have hex : ∀ {a b : V} (p : G.Walk a b),
            ¬ p.Nil → ∀ x ∈ p.support, ∃ e ∈ p.edges, x ∈ e := by
          intro a b p
          induction p with
          | nil => intro hp0; exact (hp0 Walk.Nil.nil).elim
          | @cons x y z hxy r ihr =>
            intro _ u' hu'
            rw [Walk.support_cons, List.mem_cons] at hu'
            rcases hu' with rfl | hur
            · exact ⟨s(u', y), List.Mem.head _, Sym2.mem_mk_left _ _⟩
            · cases r with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hur
                subst hur
                exact ⟨s(x, u'), List.Mem.head _, Sym2.mem_mk_right _ _⟩
              | cons hyw r' =>
                obtain ⟨e, he, hue⟩ := ihr (by simp) u' hur
                exact ⟨e, List.Mem.tail _ he, hue⟩
        obtain ⟨e, he, hue⟩ := hex q hq_nil u huq
        exact ⟨e, List.Mem.tail _ he, hue⟩

lemma card_edgeSetVerts_eq_card_of_isCycle [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) :
    (edgeSetVerts c.edges.toFinset).card = c.edges.toFinset.card ∧
      c.edges.toFinset.card = c.length := by
  have h1 : (edgeSetVerts c.edges.toFinset).card = c.support.toFinset.card := by
    rw [edgeSetVerts_edges_toFinset_eq_support hc]
  have hsupp : c.support = v :: c.support.tail := by
    cases c with
    | nil => exact (hc.not_nil Walk.Nil.nil).elim
    | cons _ _ => rfl
  have hv_tail : v ∈ c.support.tail := by
    cases c with
    | nil => exact (hc.not_nil Walk.Nil.nil).elim
    | cons _ q =>
      rw [Walk.support_cons, List.tail_cons]
      exact q.end_mem_support
  have hfin_eq : c.support.toFinset = c.support.tail.toFinset := by
    conv_lhs => rw [hsupp]
    rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hv_tail)]
  have hcard_supp : c.support.toFinset.card = c.length := by
    rw [hfin_eq, List.toFinset_card_of_nodup hc.support_nodup,
      List.length_tail, Walk.length_support]
    omega
  have hcard_edges : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  exact ⟨by omega, hcard_edges⟩

private lemma connected_two_cycles_card_add_one_le_ncard_edgeSet {W : Type*} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) (hconn : H.Connected)
    {u₁ u₂ : W} {c₁ : H.Walk u₁ u₁} {c₂ : H.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hne : c₁.edges.toFinset ≠ c₂.edges.toFinset) :
    Fintype.card W + 1 ≤ Nat.card H.edgeSet := by
  classical
  have hcard_ge := hconn.card_vert_le_card_edgeSet_add_one
  have he_eq : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, H.coe_edgeFinset]
  rw [Nat.card_eq_fintype_card (α := W), he_eq] at hcard_ge
  by_contra hlt
  rw [he_eq] at hlt
  have heq_card : H.edgeFinset.card = Fintype.card W := by
    by_cases hltW : H.edgeFinset.card < Fintype.card W
    · exfalso
      have htree : H.IsTree := by
        refine H.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
        rw [Nat.card_eq_fintype_card (α := W), he_eq]
        omega
      exact htree.isAcyclic c₁ hc₁
    · omega
  have hdiff :
      ∃ (v₁ v₂ : W) (γ₁ : H.Walk v₁ v₁) (γ₂ : H.Walk v₂ v₂),
        γ₁.IsCycle ∧ γ₂.IsCycle ∧ ∃ e ∈ γ₁.edges, e ∉ γ₂.edges := by
    by_cases hsub : c₁.edges.toFinset ⊆ c₂.edges.toFinset
    · have hssub : c₁.edges.toFinset ⊂ c₂.edges.toFinset := ssubset_of_subset_of_ne hsub hne
      obtain ⟨e, he2, he1⟩ := Finset.exists_of_ssubset hssub
      exact ⟨u₂, u₁, c₂, c₁, hc₂, hc₁, e, List.mem_toFinset.mp he2,
        fun h ↦ he1 (List.mem_toFinset.mpr h)⟩
    · obtain ⟨e, he1, he2⟩ := Finset.not_subset.mp hsub
      exact ⟨u₁, u₂, c₁, c₂, hc₁, hc₂, e, List.mem_toFinset.mp he1,
        fun h ↦ he2 (List.mem_toFinset.mpr h)⟩
  obtain ⟨v₁, v₂, γ₁, γ₂, hγ₁, hγ₂, e, he1, he2⟩ := hdiff
  have heH : e ∈ H.edgeSet := γ₁.edges_subset_edgeSet he1
  have hnot_br : ¬ H.IsBridge e := by
    rw [H.isBridge_iff_forall_cycle_notMem heH, not_forall]
    exact ⟨v₁, by push Not; exact ⟨γ₁, hγ₁, he1⟩⟩
  let H' := H.deleteEdges {e}
  have hconn' : H'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hnot_br
  have hcard' : H'.edgeFinset.card + 1 = H.edgeFinset.card := by
    have hsub_e : H'.edgeFinset = H.edgeFinset.erase e := by
      ext f
      simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
    rw [hsub_e, Finset.card_erase_add_one (H.mem_edgeFinset.mpr heH)]
  have htree' : H'.IsTree := by
    refine H'.isTree_iff_connected_and_card.mpr ⟨hconn', ?_⟩
    have he'_eq : Nat.card H'.edgeSet = H'.edgeFinset.card := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, H'.coe_edgeFinset]
    rw [Nat.card_eq_fintype_card (α := W), he'_eq]
    omega
  have hsub2 : ∀ f ∈ γ₂.edges, f ∈ H'.edgeSet := fun f hf ↦ by
    have hf_mem : f ∈ H.edgeSet \ ({e} : Set (Sym2 W)) :=
      ⟨γ₂.edges_subset_edgeSet hf, fun hfe ↦ he2 ((Set.mem_singleton_iff.mp hfe) ▸ hf)⟩
    simpa only [H', SimpleGraph.edgeSet_deleteEdges] using hf_mem
  exact htree'.isAcyclic (γ₂.transfer H' hsub2) (hγ₂.transfer hsub2)

lemma card_add_one_le_inducedEdgeCount_of_two_cycles {G : SimpleGraph V} [DecidableEq V]
    {U : Finset V} (hconn : (G.induce (U : Set V)).Connected)
    {v₁ v₂ : V} {c₁ : G.Walk v₁ v₁} {c₂ : G.Walk v₂ v₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hc₁U : c₁.support.toFinset ⊆ U) (hc₂U : c₂.support.toFinset ⊆ U)
    (hne : c₁.edges.toFinset ≠ c₂.edges.toFinset) :
    U.card + 1 ≤ inducedEdgeCount G U := by
  classical
  let H := G.induce (U : Set V)
  have h1 : ∀ x ∈ c₁.support, x ∈ (U : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (hc₁U (List.mem_toFinset.mpr hx))
  have h2 : ∀ x ∈ c₂.support, x ∈ (U : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (hc₂U (List.mem_toFinset.mpr hx))
  have hmap_edges : ∀ {v w : V} (c : G.Walk v w) (hc : ∀ x ∈ c.support, x ∈ (U : Set V)),
      (c.induce (U : Set V) hc).edges.map (Sym2.map Subtype.val) = c.edges := by
    intro v w c
    induction c with
    | nil => intro _; rfl
    | cons hadj q ih =>
      intro hc
      simp only [Walk.induce_cons, Walk.edges_cons, List.map_cons]
      rw [ih]
      rfl
  have hmap_supp : ∀ {v w : V} (c : G.Walk v w) (hc : ∀ x ∈ c.support, x ∈ (U : Set V)),
      (c.induce (U : Set V) hc).support.map Subtype.val = c.support := by
    intro v w c
    induction c with
    | nil => intro _; rfl
    | cons hadj q ih =>
      intro hc
      simp only [Walk.induce_cons, Walk.support_cons, List.map_cons]
      rw [ih]
  have hinduce_isCycle : ∀ {v : V} (c : G.Walk v v) (hc_supp : ∀ x ∈ c.support, x ∈ (U : Set V)),
      c.IsCycle → (c.induce (U : Set V) hc_supp).IsCycle := by
    intro v c hc_supp hcyc
    rw [Walk.isCycle_def] at hcyc ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      refine List.Nodup.of_map (Sym2.map Subtype.val) ?_
      rw [hmap_edges]
      exact hcyc.1.edges_nodup
    · intro hnil
      cases c with
      | nil => exact hcyc.2.1 rfl
      | cons _ _ => simp at hnil
    · refine List.Nodup.of_map Subtype.val ?_
      have htail : (c.induce (U : Set V) hc_supp).support.tail.map Subtype.val =
          c.support.tail := by
        cases c with
        | nil => exact (hcyc.2.1 rfl).elim
        | cons _ _ =>
          simp only [Walk.induce_cons, Walk.support_cons, List.tail_cons]
          exact hmap_supp _ _
      rw [htail]
      exact hcyc.2.2
  let γ₁ := c₁.induce (U : Set V) h1
  let γ₂ := c₂.induce (U : Set V) h2
  have hγ₁ : γ₁.IsCycle := hinduce_isCycle c₁ h1 hc₁
  have hγ₂ : γ₂.IsCycle := hinduce_isCycle c₂ h2 hc₂
  have hγ_ne : γ₁.edges.toFinset ≠ γ₂.edges.toFinset := by
    intro heq
    apply hne
    have himg1 : γ₁.edges.toFinset.image (Sym2.map Subtype.val) = c₁.edges.toFinset := by
      ext e
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨f, hf, rfl⟩
        rw [← hmap_edges c₁ h1]
        exact List.mem_map_of_mem hf
      · intro he
        rw [← hmap_edges c₁ h1, List.mem_map] at he
        exact he
    have himg2 : γ₂.edges.toFinset.image (Sym2.map Subtype.val) = c₂.edges.toFinset := by
      ext e
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨f, hf, rfl⟩
        rw [← hmap_edges c₂ h2]
        exact List.mem_map_of_mem hf
      · intro he
        rw [← hmap_edges c₂ h2, List.mem_map] at he
        exact he
    rw [← himg1, ← himg2, heq]
  have hexcess := connected_two_cycles_card_add_one_le_ncard_edgeSet H hconn hγ₁ hγ₂ hγ_ne
  have he_eq : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, H.coe_edgeFinset]
  have hUcard : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  have hcard_H : H.edgeFinset.card ≤ inducedEdgeCount G U := by
    rw [inducedEdgeCount_def]
    have hinj : Function.Injective (Sym2.map (Subtype.val : U → V)) :=
      Sym2.map.injective Subtype.val_injective
    have himg_sub : H.edgeFinset.image (Sym2.map Subtype.val) ⊆
        G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
      induction f using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] at hf
        refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hf, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact x.2
        · exact y.2
    calc H.edgeFinset.card
        = (H.edgeFinset.image (Sym2.map Subtype.val)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U).card := Finset.card_le_card himg_sub
  omega

end CycleEdgeSetsAndExcess

section InduceConnectedHelpers

variable {V : Type*} [DecidableEq V]

lemma card_support_toFinset_sdiff_singleton_le {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) :
    (p.support.toFinset \ {a}).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w z hadj q ih =>
    simp only [Walk.support_cons, List.toFinset_cons, Walk.length_cons]
    have hsub : insert u q.support.toFinset \ {u} ⊆ q.support.toFinset := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.1.resolve_left hx.2
    calc (insert u q.support.toFinset \ {u}).card
        ≤ q.support.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.support.length := List.toFinset_card_le _
      _ = q.length + 1 := Walk.length_support q

lemma connected_induce_cycle {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) :
    (G.induce (c.support.toFinset : Set V)).Connected := by
  have hv₀ : v₀ ∈ (c.support.toFinset : Set V) :=
    Finset.mem_coe.mpr (List.mem_toFinset.mpr c.start_mem_support)
  have : Nonempty (c.support.toFinset : Set V) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  suffices hreach : ∀ z : (c.support.toFinset : Set V),
      (G.induce (c.support.toFinset : Set V)).Reachable ⟨v₀, hv₀⟩ z from
    (hreach x).symm.trans (hreach y)
  intro z
  have hz : z.1 ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp z.2)
  let p := c.takeUntil z.1 hz
  exact ⟨p.induce (c.support.toFinset : Set V) fun u hu ↦
    Finset.mem_coe.mpr (List.mem_toFinset.mpr
      (Walk.take_spec c hz ▸ (Walk.mem_support_append_iff p (c.dropUntil z.1 hz)).mpr (Or.inl hu)))⟩

lemma connected_induce_union_walk {G : SimpleGraph V} {U : Finset V}
    (hU : (G.induce (U : Set V)).Connected) {a b : V} (ha : a ∈ U) (p : G.Walk a b) :
    (G.induce ((U ∪ p.support.toFinset : Finset V) : Set V)).Connected := by
  let W := U ∪ p.support.toFinset
  have haW : a ∈ (W : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ ha)
  have : Nonempty (W : Set V) := ⟨⟨a, haW⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  suffices hreach : ∀ z : (W : Set V), (G.induce (W : Set V)).Reachable ⟨a, haW⟩ z from
    (hreach x).symm.trans (hreach y)
  intro z
  rcases Finset.mem_union.mp (Finset.mem_coe.mp z.2) with hzU | hzp
  · obtain ⟨q⟩ := hU.preconnected ⟨a, Finset.mem_coe.mpr ha⟩ ⟨z.1, Finset.mem_coe.mpr hzU⟩
    let qG := (q.map (SimpleGraph.Embedding.induce (U : Set V)).toHom).copy rfl rfl
    exact ⟨qG.induce (W : Set V) fun u hu ↦ by
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu
      rcases hu with ⟨y, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp y.2))⟩
  · have hz_supp : z.1 ∈ p.support := List.mem_toFinset.mp hzp
    let q := p.takeUntil z.1 hz_supp
    exact ⟨q.induce (W : Set V) fun u hu ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (Walk.take_spec p hz_supp ▸
          (Walk.mem_support_append_iff q (p.dropUntil z.1 hz_supp)).mpr (Or.inl hu))))⟩

lemma connected_induce_union_of_inter_nonempty {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (hU₁ : (G.induce (U₁ : Set V)).Connected) (hU₂ : (G.induce (U₂ : Set V)).Connected)
    {w : V} (hw₁ : w ∈ U₁) (hw₂ : w ∈ U₂) :
    (G.induce ((U₁ ∪ U₂ : Finset V) : Set V)).Connected := by
  let W := U₁ ∪ U₂
  have hwW : w ∈ (W : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ hw₁)
  have : Nonempty (W : Set V) := ⟨⟨w, hwW⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  suffices hreach : ∀ z : (W : Set V), (G.induce (W : Set V)).Reachable ⟨w, hwW⟩ z from
    (hreach x).symm.trans (hreach y)
  intro z
  rcases Finset.mem_union.mp (Finset.mem_coe.mp z.2) with hz₁ | hz₂
  · obtain ⟨q⟩ := hU₁.preconnected ⟨w, Finset.mem_coe.mpr hw₁⟩ ⟨z.1, Finset.mem_coe.mpr hz₁⟩
    let qG := (q.map (SimpleGraph.Embedding.induce (U₁ : Set V)).toHom).copy rfl rfl
    exact ⟨qG.induce (W : Set V) fun u hu ↦ by
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu
      rcases hu with ⟨y, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp y.2))⟩
  · obtain ⟨q⟩ := hU₂.preconnected ⟨w, Finset.mem_coe.mpr hw₂⟩ ⟨z.1, Finset.mem_coe.mpr hz₂⟩
    let qG := (q.map (SimpleGraph.Embedding.induce (U₂ : Set V)).toHom).copy rfl rfl
    exact ⟨qG.induce (W : Set V) fun u hu ↦ by
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu
      rcases hu with ⟨y, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp y.2))⟩

end InduceConnectedHelpers

section CyclePathAndDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_path_in_cycle_edges {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) {u w : V}
    (hu : u ∈ edgeSetVerts c.edges.toFinset) (hw : w ∈ edgeSetVerts c.edges.toFinset)
    (huw : u ≠ w) :
    ∃ r : G.Walk u w, r.IsPath ∧
      (∀ e ∈ r.edges, e ∈ c.edges.toFinset) ∧
      (∀ x ∈ r.support, x ∈ edgeSetVerts c.edges.toFinset) := by
  rw [edgeSetVerts_edges_toFinset_eq_support hc, List.mem_toFinset] at hu hw
  let cr := c.rotate u hu
  have hcr : cr.IsCycle := hc.rotate hu
  have hcr_edges : cr.edges.toFinset = c.edges.toFinset := by
    obtain ⟨n, hn⟩ := c.rotate_edges u hu
    ext e
    rw [← hn, List.mem_toFinset, List.mem_toFinset]
    exact (List.rotate_perm _ _).mem_iff.symm
  have hcr_supp : cr.support.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset, cr, Walk.mem_support_rotate_iff]
  have hw_cr : w ∈ cr.support := by
    rw [← List.mem_toFinset, hcr_supp, List.mem_toFinset]
    exact hw
  cases hcr_eq : cr with
  | nil =>
    rw [hcr_eq] at hcr
    exact (hcr.not_nil Walk.Nil.nil).elim
  | @cons _ z _ hadj q =>
    rw [hcr_eq] at hcr hw_cr hcr_edges hcr_supp
    rw [Walk.cons_isCycle_iff] at hcr
    rw [Walk.support_cons, List.mem_cons] at hw_cr
    have hw_q : w ∈ q.support := hw_cr.resolve_left huw.symm
    let r := Walk.cons hadj (q.takeUntil w hw_q)
    have htake_drop : (q.takeUntil w hw_q).append (q.dropUntil w hw_q) = q :=
      Walk.take_spec q hw_q
    have hq_path : ((q.takeUntil w hw_q).append (q.dropUntil w hw_q)).IsPath := by
      rw [htake_drop]
      exact hcr.1
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨((Walk.isPath_append _ _).mp hq_path).1, fun hu_mem ↦ ?_⟩
      exact hq_path.ne_of_mem_support_of_append huw hu_mem
        (q.dropUntil w hw_q).end_mem_support rfl
    · intro e he
      rw [← hcr_edges, List.mem_toFinset, Walk.edges_cons, List.mem_cons]
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact Or.inl rfl
      · refine Or.inr ?_
        rw [← htake_drop, Walk.edges_append, List.mem_append]
        exact Or.inl heq
    · intro x hx
      rw [edgeSetVerts_edges_toFinset_eq_support hc, ← hcr_supp, List.mem_toFinset,
        Walk.support_cons, List.mem_cons]
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq
      · exact Or.inl rfl
      · refine Or.inr ?_
        rw [← htake_drop]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hxq)

lemma card_cycle_incident_nbrs_eq_two {G : SimpleGraph V} [G.LocallyFinite]
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) {v : V}
    (hv : v ∈ edgeSetVerts c.edges.toFinset) :
    ((G.neighborFinset v).filter fun u ↦ s(v, u) ∈ c.edges.toFinset).card = 2 := by
  rw [edgeSetVerts_edges_toFinset_eq_support hc, List.mem_toFinset] at hv
  let cr := c.rotate v hv
  have hcr : cr.IsCycle := hc.rotate hv
  have hcr_edges : cr.edges.toFinset = c.edges.toFinset := by
    obtain ⟨n, hn⟩ := c.rotate_edges v hv
    ext e
    rw [← hn, List.mem_toFinset, List.mem_toFinset]
    exact (List.rotate_perm _ _).mem_iff.symm
  have hadj1 : G.Adj v cr.snd := cr.adj_snd hcr.not_nil
  have hadj2 : G.Adj v cr.penultimate := (cr.adj_penultimate hcr.not_nil).symm
  have he1 : s(v, cr.snd) ∈ cr.edges := by
    cases hcr_eq : cr with
    | nil =>
      rw [hcr_eq] at hcr
      exact (hcr.not_nil Walk.Nil.nil).elim
    | cons _ _ => simp
  have he2 : s(v, cr.penultimate) ∈ cr.edges := by
    have hrev : s(v, cr.reverse.snd) ∈ cr.reverse.edges := by
      cases h : cr.reverse with
      | nil =>
        have hnil : cr.reverse.Nil := by rw [h]; exact Walk.Nil.nil
        exact (hcr.reverse.not_nil hnil).elim
      | cons _ _ => simp
    rw [Walk.snd_reverse, Walk.edges_reverse, List.mem_reverse] at hrev
    exact hrev
  have hset : ((G.neighborFinset v).filter fun u ↦ s(v, u) ∈ c.edges.toFinset) =
      {cr.snd, cr.penultimate} := by
    ext u
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, ← hcr_edges, List.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, he⟩
      cases hcr_eq : cr with
      | nil =>
        rw [hcr_eq] at hcr
        exact (hcr.not_nil Walk.Nil.nil).elim
      | @cons _ w _ hvw q =>
        rw [hcr_eq] at hcr he
        have hq_not_nil : ¬ q.Nil := by
          intro hq0
          cases hq0
          have := hcr.three_le_length
          simp [Walk.length_cons] at this
        have hpen_cons : (Walk.cons hvw q).penultimate = q.penultimate := by
          cases q with
          | nil => exact (hq_not_nil Walk.Nil.nil).elim
          | cons _ _ => rfl
        simp only [Walk.snd_cons, hpen_cons]
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with heq | hq
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl rfl
          · exact (G.loopless.irrefl _ hadj).elim
        · right
          rw [Walk.cons_isCycle_iff] at hcr
          have hq_rev : s(v, u) ∈ q.reverse.edges := by
            rw [Walk.edges_reverse, List.mem_reverse]; exact hq
          have hrev_path : q.reverse.IsPath := hcr.1.reverse
          cases hqr : q.reverse with
          | nil =>
            rw [hqr] at hq_rev
            simp at hq_rev
          | @cons _ y _ hvy r =>
            have hpen_eq : q.penultimate = y := by
              simpa only [Walk.snd_reverse, Walk.snd_cons] using congrArg Walk.snd hqr
            rw [hpen_eq]
            rw [hqr, Walk.edges_cons, List.mem_cons] at hq_rev
            rcases hq_rev with heq | hr
            · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rfl
              · exact (G.loopless.irrefl _ hadj).elim
            · exfalso
              rw [hqr, Walk.cons_isPath_iff] at hrev_path
              exact hrev_path.2 (r.fst_mem_support_of_mem_edges hr)
    · rintro (rfl | rfl)
      · exact ⟨hadj1, he1⟩
      · exact ⟨hadj2, he2⟩
  rw [hset, Finset.card_pair hcr.snd_ne_penultimate]

end CyclePathAndDegree

section CycleWalkAppend

lemma append_isCycle_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) (hqlen : 1 ≤ q.length)
    {r : G.Walk v u} (hr : r.IsPath)
    (hdisj_e : q.edges.Disjoint r.edges)
    (hinter : ∀ x, x ∈ q.support → x ∈ r.support → x = u ∨ x = v) :
    (q.append r).IsCycle := by
  cases q with
  | nil => simp at hqlen
  | @cons _ w _ hadj q' =>
    rw [Walk.cons_append, Walk.cons_isCycle_iff]
    rw [Walk.cons_isPath_iff] at hq
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_append]
      refine ⟨hq.1, hr.tail, List.disjoint_left.mpr fun x hxq hxr ↦ ?_⟩
      have hxq_all : x ∈ (Walk.cons hadj q').support := by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ hxq
      have hxr_all : x ∈ r.support := List.mem_of_mem_tail hxr
      rcases hinter x hxq_all hxr_all with rfl | rfl
      · exact hq.2 hxq
      · have hnodup := hr.support_nodup
        cases r with
        | nil => simp at hxr
        | cons _ r' =>
          simp only [Walk.support_cons, List.nodup_cons, List.tail_cons] at hnodup hxr
          exact hnodup.1 hxr
    · rw [Walk.edges_append, List.mem_append, not_or]
      refine ⟨?_, ?_⟩
      · have hnodup := (Walk.cons_isPath_iff hadj q' |>.mpr hq).edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      · exact List.disjoint_left.mp hdisj_e (List.Mem.head _)

end CycleWalkAppend

section CycleNeighborhoodDisjointness

variable {V : Type*} [Fintype V]

/-- Closed `r`-neighborhood in `G` of the vertices incident to edge finset `E`. -/
noncomputable def cycleBall (G : SimpleGraph V) (E : Finset (Sym2 V)) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ v ∈ edgeSetVerts E, G.edist v u ≤ r

@[simp] lemma mem_cycleBall_iff {G : SimpleGraph V} {E : Finset (Sym2 V)} {r : ℕ} {u : V} :
    u ∈ cycleBall G E r ↔ ∃ v ∈ edgeSetVerts E, G.edist v u ≤ r := by
  classical simp [cycleBall]

/-- Contradiction between local edge sparsity `(P2)` on a set `U` with `|U| ≤ 3 / (4c)` and
strict tree-edge excess `|E(U)| ≥ |U| + 1`. -/
lemma not_card_add_one_le_inducedEdgeCount_of_le_three_div {G : SimpleGraph V}
    {c C : ℝ} (hc0 : 0 < c) (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C)
    {U : Finset V} (hU_real : (U.card : ℝ) ≤ 3 / (4 * c))
    (hexcess : (U.card : ℝ) + 1 ≤ (inducedEdgeCount G U : ℝ)) : False := by
  have h1 : (inducedEdgeCount G U : ℝ) ≤ (1 + c) * (U.card : ℝ) :=
    hsp U (hU_real.trans hlog)
  have h2 : c * (U.card : ℝ) ≤ 3 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hU_real hc0.le
    have hsimp : c * (3 / (4 * c)) = 3 / 4 := by field_simp
    linarith
  have h3 : (1 + c) * (U.card : ℝ) = (U.card : ℝ) + c * (U.card : ℝ) := by ring
  linarith

lemma two_short_cycles_edist_gt {G : SimpleGraph V}
    {c C : ℝ} (hc0 : 0 < c)
    (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C)
    {E₁ E₂ : Finset (Sym2 V)}
    (hE₁ : E₁ ∈ shortCycleEdgeSets G ⌊1 / (4 * c)⌋₊)
    (hE₂ : E₂ ∈ shortCycleEdgeSets G ⌊1 / (4 * c)⌋₊)
    (hne : E₁ ≠ E₂)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ edgeSetVerts E₁) (hv₂ : v₂ ∈ edgeSetVerts E₂) :
    ¬ G.edist v₁ v₂ ≤ ⌊1 / (4 * c)⌋₊ := by
  classical
  intro hdist
  set L : ℕ := ⌊1 / (4 * c)⌋₊
  obtain ⟨u₁, c₁, hc₁, hlen₁, rfl⟩ := mem_shortCycleEdgeSets_iff.mp hE₁
  obtain ⟨u₂, c₂, hc₂, hlen₂, rfl⟩ := mem_shortCycleEdgeSets_iff.mp hE₂
  obtain ⟨p, hplen⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hdist)
  let U : Finset V := c₁.support.toFinset ∪ c₂.support.toFinset ∪ p.support.toFinset
  have hv₁_c₁ : v₁ ∈ c₁.support.toFinset := by
    rwa [← edgeSetVerts_edges_toFinset_eq_support hc₁]
  have hv₂_c₂ : v₂ ∈ c₂.support.toFinset := by
    rwa [← edgeSetVerts_edges_toFinset_eq_support hc₂]
  have hU_sub : U ⊆ c₁.support.toFinset ∪ (p.support.toFinset \ {v₁}) ∪
      (c₂.support.toFinset \ {v₂}) := by
    intro x hx
    simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hx ⊢
    rcases hx with (hx1 | hx2) | hxp
    · exact Or.inl (Or.inl hx1)
    · by_cases hxv₁ : x = v₁
      · subst hxv₁
        exact Or.inl (Or.inl hv₁_c₁)
      · by_cases hxv₂ : x = v₂
        · subst hxv₂
          exact Or.inl (Or.inr ⟨List.mem_toFinset.mpr p.end_mem_support, hxv₁⟩)
        · exact Or.inr ⟨hx2, hxv₂⟩
    · by_cases hxv₁ : x = v₁
      · subst hxv₁; exact Or.inl (Or.inl hv₁_c₁)
      · exact Or.inl (Or.inr ⟨hxp, hxv₁⟩)
  have hcard₁ : c₁.support.toFinset.card = c₁.length := by
    rw [← edgeSetVerts_edges_toFinset_eq_support hc₁]
    have h := card_edgeSetVerts_eq_card_of_isCycle hc₁
    omega
  have hcard₂ : c₂.support.toFinset.card = c₂.length := by
    rw [← edgeSetVerts_edges_toFinset_eq_support hc₂]
    have h := card_edgeSetVerts_eq_card_of_isCycle hc₂
    omega
  have hU_card : U.card ≤ 3 * L := by
    have h2 : (c₂.support.toFinset \ {v₂}).card ≤ c₂.length :=
      (Finset.card_le_card Finset.sdiff_subset).trans (le_of_eq hcard₂)
    calc U.card
        ≤ (c₁.support.toFinset ∪ (p.support.toFinset \ {v₁}) ∪
            (c₂.support.toFinset \ {v₂})).card := Finset.card_le_card hU_sub
      _ ≤ (c₁.support.toFinset ∪ (p.support.toFinset \ {v₁})).card +
            (c₂.support.toFinset \ {v₂}).card := Finset.card_union_le _ _
      _ ≤ c₁.support.toFinset.card + (p.support.toFinset \ {v₁}).card +
            (c₂.support.toFinset \ {v₂}).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ c₁.length + p.length + c₂.length := by
          have := card_support_toFinset_sdiff_singleton_le p
          omega
      _ ≤ 3 * L := by omega
  have hL_real : (L : ℝ) ≤ 1 / (4 * c) := Nat.floor_le (by positivity)
  have hU_real : (U.card : ℝ) ≤ 3 / (4 * c) := by
    have h1 : (U.card : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast hU_card
    linarith [show 3 * (1 / (4 * c)) = 3 / (4 * c) by ring]
  have hU_conn : (G.induce (U : Set V)).Connected := by
    have h1 :
        (G.induce ((c₁.support.toFinset ∪ p.support.toFinset : Finset V) : Set V)).Connected :=
      connected_induce_union_walk (connected_induce_cycle c₁) hv₁_c₁ p
    have h2 : (G.induce (((c₁.support.toFinset ∪ p.support.toFinset) ∪
        c₂.support.toFinset : Finset V) : Set V)).Connected :=
      connected_induce_union_of_inter_nonempty h1 (connected_induce_cycle c₂)
        (Finset.mem_union_right _ (List.mem_toFinset.mpr p.end_mem_support)) hv₂_c₂
    have heqU : (c₁.support.toFinset ∪ p.support.toFinset) ∪ c₂.support.toFinset = U := by
      simp only [U, Finset.union_right_comm]
    rwa [heqU] at h2
  have hexcess : (U.card : ℝ) + 1 ≤ (inducedEdgeCount G U : ℝ) := by
    exact_mod_cast card_add_one_le_inducedEdgeCount_of_two_cycles hU_conn hc₁ hc₂
      (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hx)) hne
  exact not_card_add_one_le_inducedEdgeCount_of_le_three_div hc0 hsp hlog hU_real hexcess

lemma disjoint_cycleBall_of_ne {G : SimpleGraph V}
    {c C : ℝ} (hc0 : 0 < c)
    (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C)
    {r : ℕ} (hr : 2 * r ≤ ⌊1 / (4 * c)⌋₊)
    {E₁ E₂ : Finset (Sym2 V)}
    (hE₁ : E₁ ∈ shortCycleEdgeSets G ⌊1 / (4 * c)⌋₊)
    (hE₂ : E₂ ∈ shortCycleEdgeSets G ⌊1 / (4 * c)⌋₊)
    (hne : E₁ ≠ E₂) :
    Disjoint (cycleBall G E₁ r) (cycleBall G E₂ r) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨v₁, hv₁, hd₁⟩ := mem_cycleBall_iff.mp hz₁
  obtain ⟨v₂, hv₂, hd₂⟩ := mem_cycleBall_iff.mp hz₂
  have htri : G.edist v₁ v₂ ≤ ⌊1 / (4 * c)⌋₊ := by
    calc G.edist v₁ v₂ ≤ G.edist v₁ z + G.edist z v₂ := G.edist_triangle
      _ = G.edist v₁ z + G.edist v₂ z := by rw [G.edist_comm (u := z) (v := v₂)]
      _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hd₁ hd₂
      _ = ((2 * r : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
      _ ≤ (⌊1 / (4 * c)⌋₊ : ℕ∞) := Nat.cast_le.mpr hr
  exact two_short_cycles_edist_gt hc0 hsp hlog hE₁ hE₂ hne hv₁ hv₂ htri

end CycleNeighborhoodDisjointness

end Papers.arxiv_2408_04599
