module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.TwoSwitchedBalance
public import Papers.arxiv_2401_13359.TwoSwitchedForward
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of 2-Switched RRP on Any Polynomial Family (Theorem 9)

This module proves **Theorem 9** (`thm:2switchedRRP`) of Kutner and Stewart, *Reconfigurable
routing in data center networks* (`arXiv:2401.13359`, `IAIN-SAND-Jan-18.tex`): for every
polynomial family of networks `ℋ = {H_i : i ≥ 0}` and every segregation parameter `σ : WithTop ℕ`,
the restricted 2-switched problem `RRP2Switched H σ dμ Cμ` is `NP`-complete (under standard Lean
axioms).

## Main results

* `Papers.arxiv_2401_13359.theorem_2switchedRRP`: `NP`-completeness of `RRP(Δ_S = 2, σ)`
  restricted to any polynomial family `ℋ` (`thm:2switchedRRP`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

attribute [local irreducible] encMinBisection encGraph encRRPInstance encHybridNetwork
  encDemand encStaticLink encNat encUnary encRat in
private theorem computableInPolyTime_twoSwitchedReduction (H : PolyGraphFamily) :
    ComputableInPolyTime (twoSwitchedReduction H) encMinBisection encRRPInstance := by
  have hdiv2_u : ComputableInPolyTime (fun m : ℕ => m / 2) encUnary encUnary := by
    have hflt : ComputableInPolyTime
        (fun m : ℕ => (List.range m).filter fun i => decide (2 * i + 2 ≤ m))
        encUnary (encList encUnary) :=
      filterWithInput range
        (unary_le' (unary_add' (unary_mul' (const 2) (snd' id')) (const 2)) (fst' id'))
    have hlen := (length_list encUnary).comp' hflt
    have heq : (fun m : ℕ => ((List.range m).filter fun i => decide (2 * i + 2 ≤ m)).length) =
        (fun m : ℕ => m / 2) := funext fun m => by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      have hs : ((List.range m).filter fun i => decide (2 * i + 2 ≤ m)).toFinset =
          Finset.range (m / 2) := by
        ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_range]; omega
      rw [hs, Finset.card_range]
    exact heq ▸ hlen
  have hlist_nodup : ComputableInPolyTime (fun l : List ℕ => decide l.Nodup)
      (encList encNat) encBool := by
    have h1 := length_list encNat
    have h2 : ComputableInPolyTime (fun l : List ℕ => (Graph.mk l []).distinctVertices.length)
        (encList encNat) encUnary :=
      (length_list encNat).comp'
        (Graph.computableInPolyTime_distinctVertices.comp'
          (encGraph_mk_polyTime id' (const ([] : List (ℕ × ℕ)))))
    have hbeq := unary_beq h2 h1
    have hnodup_iff : ∀ l : List ℕ, (l.toFinset.card == l.length) = decide l.Nodup := fun l => by
      have hiff : l.toFinset.card = l.length ↔ l.Nodup := by
        induction l with
        | nil => simp
        | cons a as ih =>
          by_cases ha : a ∈ as
          · have hsub : (a :: as).toFinset = as.toFinset := by
              ext z; simp [ha]
            have hle := List.toFinset_card_le as
            simp only [hsub, List.length_cons, List.nodup_cons, ha, not_true_eq_false, false_and,
              iff_false]; omega
          · rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simp [ha]),
              List.length_cons, List.nodup_cons]
            simp only [ha, not_false_eq_true, true_and, Nat.add_right_cancel_iff]
            exact ih
      cases hd : decide l.Nodup with
      | true => exact beq_iff_eq.mpr (hiff.mpr (of_decide_eq_true hd))
      | false =>
        exact beq_false_of_ne fun hc => absurd (hiff.mp hc) (of_decide_eq_false hd)
    have heq : (fun l : List ℕ => ((Graph.mk l []).distinctVertices.length == l.length)) =
        (fun l : List ℕ => decide l.Nodup) := funext fun l => by
      rw [Graph.length_distinctVertices, ← hnodup_iff l]
    exact heq ▸ hbeq
  have hgraph : ComputableInPolyTime (fun x : MinBisectionInstance => x.graph)
      encMinBisection encGraph := encMinBisection_graph_polyTime id'
  have hbound : ComputableInPolyTime (fun x : MinBisectionInstance => x.bound)
      encMinBisection encNat := encMinBisection_bound_polyTime id'
  have hverts : ComputableInPolyTime (fun x : MinBisectionInstance => x.graph.vertices)
      encMinBisection (encList encNat) := encGraph_vertices_polyTime hgraph
  have hedges : ComputableInPolyTime (fun x : MinBisectionInstance => x.graph.edges)
      encMinBisection (encList (encPair encNat encNat)) := encGraph_edges_polyTime hgraph
  have hV : ComputableInPolyTime (fun x : MinBisectionInstance => x.graph.distinctVertices)
      encMinBisection (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hgraph
  have hn_u : ComputableInPolyTime
      (fun x : MinBisectionInstance => x.graph.distinctVertices.length)
      encMinBisection encUnary := (length_list encNat).comp' hV
  have hn_b : ComputableInPolyTime
      (fun x : MinBisectionInstance => x.graph.distinctVertices.length)
      encMinBisection encNat := unary_to_binary.comp' hn_u
  have hemp : ComputableInPolyTime
      (fun x : MinBisectionInstance => x.graph.vertices.isEmpty && x.graph.edges.isEmpty)
      encMinBisection encBool :=
    bool_and' ((listIsEmpty' encNat).comp' hverts)
      ((listIsEmpty' (encPair encNat encNat)).comp' hedges)
  have hval_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => isValid3RegEven x.graph) encMinBisection encBool := by
    have h1 := hlist_nodup.comp' hverts
    have h2 : ComputableInPolyTime
        (fun x : MinBisectionInstance =>
          x.graph.edges.all fun e => decide (e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices))
        encMinBisection encBool := by
      have ht : ComputableInPolyTime
          (fun p : MinBisectionInstance × (ℕ × ℕ) =>
            decide (p.2.1 ∈ p.1.graph.vertices) && decide (p.2.2 ∈ p.1.graph.vertices))
          (encPair encMinBisection (encPair encNat encNat)) encBool :=
        bool_and'
          (decide_mem (hverts.comp' (fst' id')) (fst' (snd' id')))
          (decide_mem (hverts.comp' (fst' id')) (snd' (snd' id')))
      have heq : (fun p : MinBisectionInstance × (ℕ × ℕ) =>
            decide (p.2.1 ∈ p.1.graph.vertices) && decide (p.2.2 ∈ p.1.graph.vertices)) =
          (fun p : MinBisectionInstance × (ℕ × ℕ) =>
            decide (p.2.1 ∈ p.1.graph.vertices ∧ p.2.2 ∈ p.1.graph.vertices)) :=
        funext fun p => by simp
      exact allWithInput hedges (heq ▸ ht)
    have h3 : ComputableInPolyTime
        (fun x : MinBisectionInstance =>
          x.graph.vertices.all fun v =>
            (x.graph.vertices.filter fun u => x.graph.adjBool v u).length == 3)
        encMinBisection encBool := by
      refine allWithInput hverts ?_
      have hflt : ComputableInPolyTime
          (fun p : MinBisectionInstance × ℕ =>
            p.1.graph.vertices.filter fun u => p.1.graph.adjBool p.2 u)
          (encPair encMinBisection encNat) (encList encNat) :=
        filterWithInput (hverts.comp' (fst' id'))
          (Graph.computableInPolyTime_adjBool.comp'
            (((hgraph.comp' (fst' (fst' id'))).prod (snd' (fst' id'))).prod (snd' id')))
      exact unary_beq ((length_list encNat).comp' hflt) (const 3)
    have h4 := unary_le' (const 2) hn_u
    have h5 : ComputableInPolyTime
        (fun x : MinBisectionInstance => x.graph.distinctVertices.length % 2 == 0)
        encMinBisection encBool := by
      have hbeq := unary_beq (unary_mul' (const 2) (hdiv2_u.comp' hn_u)) hn_u
      have heq : (fun x : MinBisectionInstance =>
            2 * (x.graph.distinctVertices.length / 2) == x.graph.distinctVertices.length) =
          (fun x : MinBisectionInstance => x.graph.distinctVertices.length % 2 == 0) :=
        funext fun x => by
          by_cases h : x.graph.distinctVertices.length % 2 = 0 <;> simp [h] <;> omega
      exact heq ▸ hbeq
    exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5
  have hbig_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => decide (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
      encMinBisection encBool :=
    binary_le' (unary_to_binary.comp' (hdiv2_u.comp' (unary_mul' (const 3) hn_u))) hbound
  have hL_u : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
      encMinBisection encUnary := unary_mul' (unary_mul' (const 3) hn_u) hn_u
  have hhalfL_u : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        3 * x.graph.distinctVertices.length * x.graph.distinctVertices.length / 2)
      encMinBisection encUnary := hdiv2_u.comp' hL_u
  have hreqN_u : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        x.graph.distinctVertices.length +
          6 * x.graph.distinctVertices.length * x.graph.distinctVertices.length + 2)
      encMinBisection encUnary :=
    unary_add' (unary_add' hn_u (unary_mul' (unary_mul' (const 6) hn_u) hn_u)) (const 2)
  have hnet_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        singleSwitchHybrid (H.firstGraphGe (x.graph.distinctVertices.length +
          6 * x.graph.distinctVertices.length * x.graph.distinctVertices.length + 2)) 2)
      encMinBisection encHybridNetwork :=
    (computableInPolyTime_singleSwitchHybrid 2).comp'
      (H.computableInPolyTime_firstGraphGe.comp' hreqN_u)
  have hnq_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => (x.graph.distinctVertices.length : ℚ))
      encMinBisection encRat := rat_natCast.comp' hn_b
  have hkq_pt : ComputableInPolyTime (fun x : MinBisectionInstance => (x.bound : ℚ))
      encMinBisection encRat := rat_natCast.comp' hbound
  have hmu_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => 1 / (6 * (x.graph.distinctVertices.length : ℚ) ^ 2))
      encMinBisection encRat :=
    rat_div' (const 1) (rat_mul' (const 6) (rat_pow' hnq_pt (const 2)))
  have hkap_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        let n : ℚ := (x.graph.distinctVertices.length : ℚ)
        let k : ℚ := (x.bound : ℚ)
        24 * n ^ 6 + (3 * n ^ 4 + n ^ 3 / 2 + n ^ 2) +
          (k / 2 + 1 / 8 - 1 / (4 * n) + k / (3 * n ^ 2)))
      encMinBisection encRat :=
    rat_add'
      (rat_add' (rat_mul' (const 24) (rat_pow' hnq_pt (const 6)))
        (rat_add' (rat_add' (rat_mul' (const 3) (rat_pow' hnq_pt (const 4)))
          (rat_div' (rat_pow' hnq_pt (const 3)) (const 2)))
          (rat_pow' hnq_pt (const 2))))
      (rat_add' (rat_sub' (rat_add' (rat_div' hkq_pt (const 2)) (const (1 / 8)))
        (rat_div' (const 1) (rat_mul' (const 4) hnq_pt)))
        (rat_div' hkq_pt (rat_mul' (const 3) (rat_pow' hnq_pt (const 2)))))
  have hEα_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => twoSwitchedEAlpha x.graph.distinctVertices.length)
      encMinBisection (encList encDemand) := by
    refine flatMapWithInput (range.comp' hhalfL_u) ?_
    have hn1 : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ => p.1.graph.distinctVertices.length)
        (encPair encMinBisection encUnary) encNat := hn_b.comp' (fst' id')
    have hhl1 : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          3 * p.1.graph.distinctVertices.length * p.1.graph.distinctVertices.length / 2)
        (encPair encMinBisection encUnary) encNat :=
      unary_to_binary.comp' (hhalfL_u.comp' (fst' id'))
    have hL1 : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          3 * p.1.graph.distinctVertices.length * p.1.graph.distinctVertices.length)
        (encPair encMinBisection encUnary) encNat :=
      unary_to_binary.comp' (hL_u.comp' (fst' id'))
    have hj1 : ComputableInPolyTime (fun p : MinBisectionInstance × ℕ => p.2)
        (encPair encMinBisection encUnary) encNat := unary_to_binary.comp' (snd' id')
    have hα : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          24 * (p.1.graph.distinctVertices.length : ℚ) ^ 6)
        (encPair encMinBisection encUnary) encRat :=
      rat_mul' (const 24) (rat_pow' (hnq_pt.comp' (fst' id')) (const 6))
    have hX := fun {g : MinBisectionInstance × ℕ → ℕ}
        (f : ComputableInPolyTime g (encPair encMinBisection encUnary) encNat) => binary_add' hn1 f
    have hY := fun {g : MinBisectionInstance × ℕ → ℕ}
        (f : ComputableInPolyTime g (encPair encMinBisection encUnary) encNat) =>
      binary_add' (binary_add' hn1 (binary_add' hL1 (const 1))) f
    have hd1 := encDemand_mk_polyTime (hX (binary_add' hhl1 hj1))
      (hX (binary_add' (binary_add' hhl1 hj1) (const 1))) hα
    have hd2 := encDemand_mk_polyTime (hY (binary_add' hhl1 hj1))
      (hY (binary_add' (binary_add' hhl1 hj1) (const 1))) hα
    have hd3 := encDemand_mk_polyTime (hX (binary_sub' hhl1 hj1))
      (hX (binary_sub' (binary_sub' hhl1 hj1) (const 1))) hα
    have hd4 := encDemand_mk_polyTime (hY (binary_sub' hhl1 hj1))
      (hY (binary_sub' (binary_sub' hhl1 hj1) (const 1))) hα
    exact (cons encDemand).comp' (hd1.prod
      ((cons encDemand).comp' (hd2.prod
        ((cons encDemand).comp' (hd3.prod
          ((cons encDemand).comp' (hd4.prod (const []))))))))
  have hEβ_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => twoSwitchedEBeta x.graph.distinctVertices.length)
      encMinBisection (encList encDemand) := by
    refine flatMapWithInput (range.comp' hn_u) ?_
    have hn1 : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ => p.1.graph.distinctVertices.length)
        (encPair encMinBisection encUnary) encNat := hn_b.comp' (fst' id')
    have hhl1 : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          3 * p.1.graph.distinctVertices.length * p.1.graph.distinctVertices.length / 2)
        (encPair encMinBisection encUnary) encNat :=
      unary_to_binary.comp' (hhalfL_u.comp' (fst' id'))
    have hL1 : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          3 * p.1.graph.distinctVertices.length * p.1.graph.distinctVertices.length)
        (encPair encMinBisection encUnary) encNat :=
      unary_to_binary.comp' (hL_u.comp' (fst' id'))
    have hu1 : ComputableInPolyTime (fun p : MinBisectionInstance × ℕ => p.2)
        (encPair encMinBisection encUnary) encNat := unary_to_binary.comp' (snd' id')
    have hβ : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          6 * (p.1.graph.distinctVertices.length : ℚ) ^ 3)
        (encPair encMinBisection encUnary) encRat :=
      rat_mul' (const 6) (rat_pow' (hnq_pt.comp' (fst' id')) (const 3))
    have hd1 := encDemand_mk_polyTime (binary_add' hn1 hhl1) hu1 hβ
    have hd2 := encDemand_mk_polyTime
      (binary_add' (binary_add' hn1 (binary_add' hL1 (const 1))) hhl1) hu1 hβ
    exact (cons encDemand).comp' (hd1.prod
      ((cons encDemand).comp' (hd2.prod (const []))))
  have hE1_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance => twoSwitchedEOne x.graph)
      encMinBisection (encList encDemand) := by
    refine flatMapWithInput (range.comp' hn_u) ?_
    have hflt : ComputableInPolyTime
        (fun p : MinBisectionInstance × ℕ =>
          (List.range p.1.graph.distinctVertices.length).filter fun v =>
            decide (p.2 < v) &&
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                (p.1.graph.distinctVertices.getD v 0))
        (encPair encMinBisection encUnary) (encList encUnary) := by
      refine filterWithInput (range.comp' (hn_u.comp' (fst' id'))) ?_
      have hu_b : ComputableInPolyTime (fun q : (MinBisectionInstance × ℕ) × ℕ => q.1.2)
          (encPair (encPair encMinBisection encUnary) encUnary) encNat :=
        unary_to_binary.comp' (snd' (fst' id'))
      have hv_b : ComputableInPolyTime (fun q : (MinBisectionInstance × ℕ) × ℕ => q.2)
          (encPair (encPair encMinBisection encUnary) encUnary) encNat :=
        unary_to_binary.comp' (snd' id')
      have hVu : ComputableInPolyTime
          (fun q : (MinBisectionInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.getD q.1.2 0)
          (encPair (encPair encMinBisection encUnary) encUnary) encNat :=
        listGetDWithInput (hV.comp' (fst' (fst' id'))) (snd' (fst' id')) 0
      have hVv : ComputableInPolyTime
          (fun q : (MinBisectionInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.getD q.2 0)
          (encPair (encPair encMinBisection encUnary) encUnary) encNat :=
        listGetDWithInput (hV.comp' (fst' (fst' id'))) (snd' id') 0
      exact bool_and' (binary_lt' hu_b hv_b)
        (Graph.computableInPolyTime_adjBool.comp'
          (((hgraph.comp' (fst' (fst' id'))).prod hVu).prod hVv))
    refine mapWithInput hflt ?_
    exact encDemand_mk_polyTime (unary_to_binary.comp' (snd' (fst' id')))
      (unary_to_binary.comp' (snd' id')) (const (1 : ℚ))
  have hdem_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        twoSwitchedEAlpha x.graph.distinctVertices.length ++
          twoSwitchedEBeta x.graph.distinctVertices.length ++
          twoSwitchedEOne x.graph)
      encMinBisection (encList encDemand) :=
    (listAppend encDemand).comp'
      (((listAppend encDemand).comp' (hEα_pt.prod hEβ_pt)).prod hE1_pt)
  have hmain_pt : ComputableInPolyTime
      (fun x : MinBisectionInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        let reqN := n + 6 * n * n + 2
        let GH := H.firstGraphGe reqN
        let μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
        let k : ℚ := (x.bound : ℚ)
        let κ : ℚ := 24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
          (k / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + k / (3 * (n : ℚ) ^ 2))
        (⟨singleSwitchHybrid GH 2, μ,
          twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph, κ⟩ : RRPInstance))
      encMinBisection encRRPInstance :=
    encRRPInstance_mk_polyTime hnet_pt hmu_pt hdem_pt hkap_pt
  have hite1 := ComputableInPolyTime.ite hbig_pt (const (twoSwitchedYes H)) hmain_pt
  have hite2 := ComputableInPolyTime.ite (bool_not.comp' hval_pt) (const (twoSwitchedNo H)) hite1
  have hite3 := ComputableInPolyTime.ite hemp (const (twoSwitchedYes H)) hite2
  convert hite3 using 1
  funext x; simp only [twoSwitchedReduction_eq]; simp only [decide_eq_true_eq]

private lemma ts_singleSwitch2_weight_one {G0 : Graph} {u v : ℕ} {e : StaticLink}
    (he : e ∈ (singleSwitchHybrid G0 2).staticLinks)
    (hab : (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) :
    ((singleSwitchHybrid G0 2).staticLinkWeight? u v).getD 0 = 1 := by
  simp only [HybridNetwork.staticLinkWeight?_eq]
  have hsome : ((singleSwitchHybrid G0 2).staticLinks.find? fun e =>
      (e.u == u && e.v == v) || (e.u == v && e.v == u)).isSome = true :=
    List.find?_isSome.mpr ⟨e, he, by simp [hab]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  have hst : e'.weight = 1 := by
    obtain ⟨_, _, rfl⟩ :=
      List.mem_map.mp (ts_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he')); rfl
  rw [he', Option.map_some, hst]; rfl

/-- Nonnegativity of flow-path weights on `singleSwitchHybrid G0 2` when `0 ≤ μ`. -/
private theorem ts_weight_nonneg {G0 : Graph} {N : Finset (ℕ × ℕ)} {μ : ℚ} (hμ : 0 ≤ μ)
    {u v : ℕ} {p : List AugmentedStep}
    (hp : FlowPath.IsValid (singleSwitchHybrid G0 2) N u v p) :
    0 ≤ FlowPath.weight (singleSwitchHybrid G0 2) μ u p := by
  induction p generalizing u with
  | nil => simp
  | cons s rs ih =>
    cases hs : s.isDynamic <;>
      simp only [FlowPath.isValid_cons, FlowPath.weight_cons, hs, Bool.false_eq_true,
        ↓reduceIte] at hp ⊢
    · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hp
      rw [ts_singleSwitch2_weight_one he hab]; exact add_nonneg zero_le_one (ih hr)
    · exact add_nonneg hμ (ih hp.2)

/-- Every valid flow-path on `singleSwitchHybrid G0 2` is either all-dynamic or has weight `≥ 1`. -/
private theorem ts_allDyn_or_ge_one {G0 : Graph} {N : Finset (ℕ × ℕ)} {μ : ℚ} (hμ : 0 ≤ μ)
    {u v : ℕ} {p : List AugmentedStep}
    (hp : FlowPath.IsValid (singleSwitchHybrid G0 2) N u v p) :
    (∀ s ∈ p, s.isDynamic = true) ∨ 1 ≤ FlowPath.weight (singleSwitchHybrid G0 2) μ u p := by
  induction p generalizing u with
  | nil => left; intro _ h; cases h
  | cons s rs ih =>
    cases hs : s.isDynamic <;>
      simp only [FlowPath.isValid_cons, FlowPath.weight_cons, hs, Bool.false_eq_true,
        ↓reduceIte] at hp ⊢
    · right; obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hp
      rw [ts_singleSwitch2_weight_one he hab]; have := ts_weight_nonneg hμ hr; linarith
    · rcases ih hp.2 with hall | hge
      · left; intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hs
        · exact hall z hz'
      · right; linarith

/-- Backward soundness of `twoSwitchedReduction H` in the valid non-trivial main case. -/
private theorem twoSwitched_backward {H : PolyGraphFamily} {σ : WithTop ℕ} {dμ Cμ : ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hnot_emp : (x.graph.vertices.isEmpty && x.graph.edges.isEmpty) = false)
    (hnd : x.graph.vertices.Nodup)
    (he : ∀ e ∈ x.graph.edges, e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices)
    (h3reg : ∀ v : {v // v ∈ x.graph.vertices}, x.graph.induced.degree v = 3)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    (hmem : twoSwitchedReduction H x ∈ RRP2Switched H σ dμ Cμ) :
    x ∈ ThreeMinBisection := by
  set V := x.graph.distinctVertices
  set n := V.length
  set L := 3 * n * n
  set halfL := L / 2
  set reqN := n + 6 * n * n + 2
  set GH := H.firstGraphGe reqN
  set G := singleSwitchHybrid GH 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  set κ : ℚ := 24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
    ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))
  have hnot : (!isValid3RegEven x.graph) = false := by simp [hval]
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hred_eq : twoSwitchedReduction H x =
      ⟨G, μ, twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph, κ⟩ := by
    have hbig' : ¬ 3 * x.graph.distinctVertices.length / 2 ≤ x.bound := hbig
    simp [twoSwitchedReduction_eq, hnot_emp, hnot, hbig', n, V, G, μ, κ, GH, reqN]
  rw [hred_eq] at hmem
  obtain ⟨⟨_, N, hN, φ, hφ, hcost⟩, _⟩ := hmem
  obtain ⟨_, hEα_cost⟩ :=
    claim_2switchedRRP1 hval (Nat.lt_of_not_ge hbig) (hred_eq.symm ▸ hφ) (hred_eq.symm ▸ hcost)
  obtain ⟨hβ_dyn, pA, pB, hpA_nd, hpB_nd, hAB_disj, hAB_cov, hpA_vu, hpB_vu, yEnd1, yEnd2,
    hyEnds, hpA_adj, hpB_adj⟩ :=
    claim_2switchedRRP2 hval (Nat.lt_of_not_ge hbig) (hred_eq.symm ▸ hN) (hred_eq.symm ▸ hφ)
      (hred_eq.symm ▸ hcost)
  rw [hred_eq] at hEα_cost hpA_adj hpB_adj
  obtain ⟨hA_card, hβ_lb⟩ :=
    twoSwitched_balance_and_beta_lb hval hbig (hred_eq.symm ▸ hN) (hred_eq.symm ▸ hφ)
      (hred_eq.symm ▸ hcost) hβ_dyn hpA_nd hpB_nd hAB_disj hAB_cov hpA_vu hpB_vu
      hyEnds (hred_eq.symm ▸ hpA_adj) (hred_eq.symm ▸ hpB_adj)
  let Aidx : Finset ℕ := (Finset.range n).filter (· ∈ pA)
  let T : Finset ℕ := Aidx.image fun u => V.getD u 0
  have hV_nd : V.Nodup := Graph.nodup_distinctVertices x.graph
  have hT_sub : ∀ v ∈ T, v ∈ x.graph.vertices := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hu).1))
  have hT_card : 2 * T.card = x.graph.distinctVertices.length := by
    rw [Finset.card_image_of_injOn fun u1 h1 u2 h2 heq => by
      have l1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
      have l2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
      rw [List.getD_eq_getElem V 0 l1, List.getD_eq_getElem V 0 l2] at heq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hV_nd)
        (a₁ := ⟨u1, l1⟩) (a₂ := ⟨u2, l2⟩) heq)]
    exact hA_card
  refine ⟨hnd, he, h3reg, (MinBisection.mem_MinBisection_iff x).mpr ⟨T, hT_sub, hT_card, ?_⟩⟩
  by_contra hcut_gt
  push Not at hcut_gt
  have hcross_E1 : x.bound + 1 ≤
      ((twoSwitchedEOne x.graph).filter fun d =>
        decide (d.u ∈ Aidx) != decide (d.v ∈ Aidx)).length := by
    let eCross :=
      (twoSwitchedEOne x.graph).filter fun d => decide (d.u ∈ Aidx) != decide (d.v ∈ Aidx)
    suffices (x.graph.induced.interedges (T.subtype (· ∈ x.graph.vertices))
        (T.subtype (· ∈ x.graph.vertices))ᶜ).card ≤ eCross.length by
      change x.bound + 1 ≤ eCross.length; omega
    let f (p : {v // v ∈ x.graph.vertices} × {v // v ∈ x.graph.vertices}) : ℕ × ℕ :=
      (min (V.idxOf p.1.1) (V.idxOf p.2.1), max (V.idxOf p.1.1) (V.idxOf p.2.1))
    refine le_trans ?_ ((List.toFinset_card_le (eCross.map fun d => (d.u, d.v))).trans (by simp))
    refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p1 hp1 p2 hp2 hfeq => ?_)
    · have hp' := Finset.mem_coe.mp hp
      rw [SimpleGraph.mem_interedges_iff] at hp'
      obtain ⟨ha, hb, hadj⟩ := hp'
      have hu : V.idxOf p.1.1 < n :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.1.2)
      have hv : V.idxOf p.2.1 < n :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.2.2)
      have hne : V.idxOf p.1.1 ≠ V.idxOf p.2.1 := fun hc =>
        hadj.ne (Subtype.ext ((List.idxOf_inj (Graph.mem_distinctVertices.mpr p.1.2)).mp hc))
      have hget1 : V.getD (V.idxOf p.1.1) 0 = p.1.1 := by
        rw [List.getD_eq_getElem _ _ hu, List.getElem_idxOf hu]
      have hget2 : V.getD (V.idxOf p.2.1) 0 = p.2.1 := by
        rw [List.getD_eq_getElem _ _ hv, List.getElem_idxOf hv]
      have h1A : V.idxOf p.1.1 ∈ Aidx := by
        have hpm := (Finset.mem_subtype (s := T)).mp ha
        obtain ⟨u, hu', hu_eq⟩ := Finset.mem_image.mp hpm
        have lu := Finset.mem_range.mp (Finset.mem_filter.mp hu').1
        have hidx : V.idxOf p.1.1 = u := by
          rw [← hu_eq, List.getD_eq_getElem _ _ lu]; exact List.Nodup.idxOf_getElem hV_nd u lu
        rwa [hidx]
      have h2A : V.idxOf p.2.1 ∉ Aidx := fun hc =>
        (Finset.mem_compl.mp hb) ((Finset.mem_subtype (s := T)).mpr
          (Finset.mem_image.mpr ⟨_, hc, hget2⟩))
      simp only [Finset.mem_coe, f, eCross, List.mem_toFinset, List.mem_map, List.mem_filter,
        twoSwitchedEOne_eq, List.mem_flatMap, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Graph.adjBool_eq_true_iff]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨V.idxOf p.1.1, V.idxOf p.2.1, 1⟩,
          ⟨⟨_, hu, _, ⟨hv, hlt, by rwa [hget1, hget2]⟩, rfl⟩, by simp [h1A, h2A]⟩,
          by simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]⟩
      · exact ⟨⟨V.idxOf p.2.1, V.idxOf p.1.1, 1⟩,
          ⟨⟨_, hv, _, ⟨hu, hgt, (by rw [hget1, hget2]; exact hadj.symm)⟩, rfl⟩,
            by simp [h1A, h2A]⟩,
          by simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]⟩
    · have hp1' := Finset.mem_coe.mp hp1; have hp2' := Finset.mem_coe.mp hp2
      rw [SimpleGraph.mem_interedges_iff] at hp1' hp2'
      obtain ⟨ha1, hb1, _⟩ := hp1'; obtain ⟨ha2, hb2, _⟩ := hp2'
      have hmem1 := Graph.mem_distinctVertices.mpr p1.1.2
      have hmem1' := Graph.mem_distinctVertices.mpr p1.2.2
      have h1A : V.idxOf p1.1.1 ∈ Aidx := by
        obtain ⟨u, hu', hu_eq⟩ := Finset.mem_image.mp ((Finset.mem_subtype (s := T)).mp ha1)
        have lu := Finset.mem_range.mp (Finset.mem_filter.mp hu').1
        rwa [show V.idxOf p1.1.1 = u by
          rw [← hu_eq, List.getD_eq_getElem _ _ lu]; exact List.Nodup.idxOf_getElem hV_nd u lu]
      have h2A : V.idxOf p1.2.1 ∉ Aidx := fun hc =>
        (Finset.mem_compl.mp hb1) ((Finset.mem_subtype (s := T)).mpr
          (Finset.mem_image.mpr ⟨_, hc, by
            have l := List.idxOf_lt_length_of_mem hmem1'
            rw [List.getD_eq_getElem _ _ l, List.getElem_idxOf l]⟩))
      have h1A' : V.idxOf p2.1.1 ∈ Aidx := by
        obtain ⟨u, hu', hu_eq⟩ := Finset.mem_image.mp ((Finset.mem_subtype (s := T)).mp ha2)
        have lu := Finset.mem_range.mp (Finset.mem_filter.mp hu').1
        rwa [show V.idxOf p2.1.1 = u by
          rw [← hu_eq, List.getD_eq_getElem _ _ lu]; exact List.Nodup.idxOf_getElem hV_nd u lu]
      have h2A' : V.idxOf p2.2.1 ∉ Aidx := fun hc =>
        (Finset.mem_compl.mp hb2) ((Finset.mem_subtype (s := T)).mpr
          (Finset.mem_image.mpr ⟨_, hc, by
            have l := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p2.2.2)
            rw [List.getD_eq_getElem _ _ l, List.getElem_idxOf l]⟩))
      have h1 := Prod.mk.inj hfeq
      rcases min_choice (V.idxOf p1.1.1) (V.idxOf p1.2.1) with hm1 | hm1 <;>
        rcases min_choice (V.idxOf p2.1.1) (V.idxOf p2.2.1) with hm2 | hm2
      · have hmax1 : max (V.idxOf p1.1.1) (V.idxOf p1.2.1) = V.idxOf p1.2.1 := by omega
        have hmax2 : max (V.idxOf p2.1.1) (V.idxOf p2.2.1) = V.idxOf p2.2.1 := by omega
        rw [hm1, hm2, hmax1, hmax2] at h1
        exact Prod.ext (Subtype.ext ((List.idxOf_inj hmem1).mp h1.1))
          (Subtype.ext ((List.idxOf_inj hmem1').mp h1.2))
      · have hmax1 : max (V.idxOf p1.1.1) (V.idxOf p1.2.1) = V.idxOf p1.2.1 := by omega
        have hmax2 : max (V.idxOf p2.1.1) (V.idxOf p2.2.1) = V.idxOf p2.1.1 := by omega
        rw [hm1, hm2, hmax1, hmax2] at h1; exact absurd (h1.1 ▸ h1A) h2A'
      · have hmax1 : max (V.idxOf p1.1.1) (V.idxOf p1.2.1) = V.idxOf p1.1.1 := by omega
        have hmax2 : max (V.idxOf p2.1.1) (V.idxOf p2.2.1) = V.idxOf p2.2.1 := by omega
        rw [hm1, hm2, hmax1, hmax2] at h1; exact absurd (h1.1.symm ▸ h1A') h2A
      · have hmax1 : max (V.idxOf p1.1.1) (V.idxOf p1.2.1) = V.idxOf p1.1.1 := by omega
        have hmax2 : max (V.idxOf p2.1.1) (V.idxOf p2.2.1) = V.idxOf p2.1.1 := by omega
        rw [hm1, hm2, hmax1, hmax2] at h1
        exact Prod.ext (Subtype.ext ((List.idxOf_inj hmem1).mp h1.2))
          (Subtype.ext ((List.idxOf_inj hmem1').mp h1.1))
  have hcross_wt : ∀ d ∈ twoSwitchedEOne x.graph,
      (decide (d.u ∈ Aidx) != decide (d.v ∈ Aidx)) = true →
      1 / 2 + 1 / (3 * (n : ℚ) ^ 2) ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) := by
    intro d hd hcr
    have hval_path := (hφ d (List.mem_append_right _ hd)).1
    simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨u, hu, v, ⟨hv, _, _⟩, rfl⟩ := hd
    dsimp only; rw [one_mul]
    rcases ts_allDyn_or_ge_one (by positivity : (0 : ℚ) ≤ μ) hval_path with hall | hge1
    · rw [weight_allDynamic hall]
      have hlen_L2 : L + 2 ≤ (φ u v).length := by
        have huv_ab : (u ∈ pA ∧ v ∈ pB) ∨ (u ∈ pB ∧ v ∈ pA) := by
          by_cases huA : u ∈ Aidx
          · have hvA : v ∉ Aidx := fun hc => by simp [huA, hc] at hcr
            have hvB : v ∈ pB := (hAB_cov v hv).resolve_left fun hc =>
              hvA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hc⟩)
            exact Or.inl ⟨(Finset.mem_filter.mp huA).2, hvB⟩
          · have hvA : v ∈ Aidx := by
              simp only [huA, decide_false, Bool.false_bne, decide_eq_true_eq] at hcr
              exact hcr
            have huB : u ∈ pB := (hAB_cov u hu).resolve_left fun hc =>
              huA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hc⟩)
            exact Or.inr ⟨huB, (Finset.mem_filter.mp hvA).2⟩
        exact twoSwitched_cycle_sep hval hbig (hred_eq.symm ▸ hN) (hred_eq.symm ▸ hφ)
          (hred_eq.symm ▸ hcost) hpA_nd hpB_nd hAB_disj hpA_vu hpB_vu hyEnds
          (hred_eq.symm ▸ hpA_adj) (hred_eq.symm ▸ hpB_adj) huv_ab hval_path hall
      have hlen_q : ((L + 2 : ℕ) : ℚ) ≤ ((φ u v).length : ℚ) := by exact_mod_cast hlen_L2
      have hcalc : ((L + 2 : ℕ) : ℚ) * μ = 1 / 2 + 1 / (3 * (n : ℚ) ^ 2) := by
        dsimp [L, μ]; push_cast; field_simp; ring
      have hμ_nn : (0 : ℚ) ≤ μ := by positivity
      nlinarith only [hlen_q, hcalc, hμ_nn]
    · have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
      have h12 : 1 / (3 * (n : ℚ) ^ 2) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn_ge2]
      linarith only [hge1, h12]
  have hE1_lb : ((x.bound + 1 : ℕ) : ℚ) * (1 / 2 + 1 / (3 * (n : ℚ) ^ 2)) ≤
      ((twoSwitchedEOne x.graph).map fun d =>
        d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    have hsplit : ∀ (Ls : List Demand) (f : Demand → ℚ) (p : Demand → Bool),
        (∀ d ∈ Ls, 0 ≤ f d) → ((Ls.filter p).map f).sum ≤ (Ls.map f).sum := by
      intro Ls f p hnn; induction Ls with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have ha := hnn a List.mem_cons_self
        have ih' := ih fun d hd => hnn d (List.mem_cons_of_mem _ hd)
        cases p a <;> simp <;> linarith
    have hnn_E1 : ∀ d ∈ twoSwitchedEOne x.graph,
        0 ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) := by
      intro d hd
      have hvd := (hφ d (List.mem_append_right _ hd)).1
      have hd1 : d.amount = 1 := by
        simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map] at hd
        obtain ⟨_, _, _, _, rfl⟩ := hd; rfl
      rw [hd1, one_mul]; exact ts_weight_nonneg (by positivity) hvd
    have hsum_const : ∀ (Ls : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ Ls, c ≤ f d) →
        (Ls.length : ℚ) * c ≤ (Ls.map f).sum := by
      intro Ls f c h; induction Ls with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := h a List.mem_cons_self; have := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
        linarith
    have h1 := hsum_const ((twoSwitchedEOne x.graph).filter fun d =>
        decide (d.u ∈ Aidx) != decide (d.v ∈ Aidx))
      (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)) (1 / 2 + 1 / (3 * (n : ℚ) ^ 2))
      (fun d hd => hcross_wt d (List.mem_filter.mp hd).1 (List.mem_filter.mp hd).2)
    have h2 := hsplit (twoSwitchedEOne x.graph)
      (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
      (fun d => decide (d.u ∈ Aidx) != decide (d.v ∈ Aidx)) hnn_E1
    have hlen_q : ((x.bound + 1 : ℕ) : ℚ) ≤
        (((twoSwitchedEOne x.graph).filter fun d =>
          decide (d.u ∈ Aidx) != decide (d.v ∈ Aidx)).length : ℚ) := by
      exact_mod_cast hcross_E1
    have hc_nn : (0 : ℚ) ≤ 1 / 2 + 1 / (3 * (n : ℚ) ^ 2) := by positivity
    nlinarith only [h1, h2, hlen_q, hc_nn]
  simp only [totalWorkloadCost_eq] at hcost
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hEα_cost] at hcost
  have hcontra_κ1 : (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
      (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) <
      ((x.bound + 1 : ℕ) : ℚ) * (1 / 2 + 1 / (3 * (n : ℚ) ^ 2)) := by
    push_cast
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hq1 : (0 : ℚ) < 1 / (4 * (n : ℚ)) := by positivity
    have hq2 : (0 : ℚ) < 1 / (3 * (n : ℚ) ^ 2) := by positivity
    have hexp : ((x.bound : ℚ) + 1) * (1 / 2 + 1 / (3 * (n : ℚ) ^ 2)) =
        (x.bound : ℚ) / 2 + 1 / 2 + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) +
          1 / (3 * (n : ℚ) ^ 2) := by ring
    linarith only [hexp, hq1, hq2]
  change 3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 ≤
    ((twoSwitchedEBeta n).map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum
    at hβ_lb
  dsimp only [κ] at hcost
  linarith only [hcost, hβ_lb, hE1_lb, hcontra_κ1]

attribute [local irreducible] encMinBisection encGraph encRRPInstance encHybridNetwork
  encDemand encStaticLink encNat encUnary encRat in
/-- **Theorem 9** (`thm:2switchedRRP`): For every polynomial family of networks `ℋ` and every
segregation parameter `σ : WithTop ℕ`, there exist explicit polynomial bounds `dμ, Cμ` (depending
only on `ℋ`) such that the restricted 2-switched problem `RRP2Switched H σ dμ Cμ` is
`NP`-complete. -/
theorem theorem_2switchedRRP (H : PolyGraphFamily) (σ : WithTop ℕ) :
    ∃ dμ Cμ : ℕ, 1 ≤ dμ ∧ NPComplete encRRPInstance (RRP2Switched H σ dμ Cμ) := by
  classical
  obtain ⟨pH, hpH⟩ := H.polyBound
  let Cp := (Finset.range (pH.natDegree + 1)).sum (fun j => pH.coeff j) + 1
  let dμ := max 1 pH.natDegree
  let Cμ := max (H.size 0) (Cp * 9 ^ dμ) + 1
  have hpeval : ∀ m, pH.eval m ≤ Cp * (m + 1) ^ dμ := fun m => by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ j ∈ Finset.range (pH.natDegree + 1), pH.coeff j * m ^ j
        ≤ ∑ j ∈ Finset.range (pH.natDegree + 1), pH.coeff j * (m + 1) ^ dμ :=
          Finset.sum_le_sum fun j hj =>
            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (Nat.le_succ m) j)
            (Nat.pow_le_pow_right (by omega)
              (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (le_max_right _ _))))
      _ = (∑ j ∈ Finset.range (pH.natDegree + 1), pH.coeff j) * (m + 1) ^ dμ := by
        rw [Finset.sum_mul]
      _ ≤ Cp * (m + 1) ^ dμ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨dμ, Cμ, le_max_left 1 _, RRP2Switched_mem_NP H σ dμ Cμ, ?_⟩
  -- Step 1: `twoSwitchedReduction H` is computable in polynomial time
  have hred_pt : ComputableInPolyTime (twoSwitchedReduction H) encMinBisection encRRPInstance :=
    computableInPolyTime_twoSwitchedReduction H
  -- Step 2: `twoSwitchedReduction H x ∈ RRP2Switched H σ dμ Cμ ↔ x ∈ ThreeMinBisection`
  have hred_iff : ∀ x : MinBisectionInstance,
      twoSwitchedReduction H x ∈ RRP2Switched H σ dμ Cμ ↔ x ∈ ThreeMinBisection := by
    intro x
    have hisValid_iff : isValid3RegEven x.graph = true ↔
        x.graph.vertices.Nodup ∧ (∀ e ∈ x.graph.edges, e.1 ∈ x.graph.vertices ∧
          e.2 ∈ x.graph.vertices) ∧
        (∀ v : {v // v ∈ x.graph.vertices}, x.graph.induced.degree v = 3) ∧
        2 ≤ x.graph.distinctVertices.length ∧ x.graph.distinctVertices.length % 2 = 0 := by
      simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨⟨hnd, he⟩, hdeg⟩, h2⟩, hev⟩
        refine ⟨hnd, he, fun ⟨v, hv⟩ => ?_, h2, hev⟩
        have hbij : (x.graph.induced.neighborFinset ⟨v, hv⟩).image Subtype.val =
            (x.graph.vertices.filter fun u => x.graph.adjBool v u).toFinset := by
          ext u; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Graph.induced_adj,
            List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
          exact ⟨fun ⟨⟨u', hu'⟩, hadj, heq⟩ => by dsimp only at heq; subst heq; exact ⟨hu', hadj⟩,
            fun ⟨hu, hadj⟩ => ⟨⟨u, hu⟩, hadj, rfl⟩⟩
        rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          List.toFinset_card_of_nodup (hnd.filter _)]
        exact hdeg v hv
      · rintro ⟨hnd, he, hdeg, h2, hev⟩
        refine ⟨⟨⟨⟨hnd, he⟩, fun v hv => ?_⟩, h2⟩, hev⟩
        have hd := hdeg ⟨v, hv⟩
        have hbij : (x.graph.induced.neighborFinset ⟨v, hv⟩).image Subtype.val =
            (x.graph.vertices.filter fun u => x.graph.adjBool v u).toFinset := by
          ext u; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Graph.induced_adj,
            List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
          exact ⟨fun ⟨⟨u', hu'⟩, hadj, heq⟩ => by dsimp only at heq; subst heq; exact ⟨hu', hadj⟩,
            fun ⟨hu, hadj⟩ => ⟨⟨u, hu⟩, hadj, rfl⟩⟩
        rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          List.toFinset_card_of_nodup (hnd.filter _)] at hd
        exact hd
    -- Check `twoSwitchedNo H ∉ RRP2Switched` and `twoSwitchedYes H ∈ RRP2Switched`
    have hno : twoSwitchedNo H ∉ RRP2Switched H σ dμ Cμ := by
      intro hmem; obtain ⟨⟨_, N, _, φ, hφ, hcost⟩, _⟩ := hmem
      have hval := (hφ ⟨0, 1, 1⟩ (by simp [twoSwitchedNo_eq])).1
      set G0 := H.firstGraphGe 2
      set nH0 := G0.vertices.length
      have hnH0 : 2 ≤ nH0 := by
        simp only [nH0, G0, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
        exact (H.firstIndexGe_spec 2).1
      have hμ0 : (0 : ℚ) < 1 / (6 * (nH0 : ℚ) ^ 2) := by positivity
      have hμ1 : 1 / (6 * (nH0 : ℚ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (2 : ℚ) ≤ (nH0 : ℚ) := by exact_mod_cast hnH0
        nlinarith
      have hge0 : 1 / (6 * (nH0 : ℚ) ^ 2) ≤
        FlowPath.weight (singleSwitchHybrid G0 2) (1 / (6 * (nH0 : ℚ) ^ 2)) 0 (φ 0 1) := by
        cases hp : φ 0 1 with
        | nil => rw [hp] at hval; simp at hval
        | cons s0 rs =>
          rw [hp] at hval
          cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs0,
            Bool.false_eq_true, ↓reduceIte] at hval ⊢
          · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hval
            rw [ts_singleSwitch2_weight_one he hab]
            have := ts_weight_nonneg (le_of_lt hμ0) hr; linarith
          · have := ts_weight_nonneg (le_of_lt hμ0) hval.2; linarith
      simp only [totalWorkloadCost_eq, twoSwitchedNo_eq, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, one_mul] at hcost
      linarith
    have hyes : twoSwitchedYes H ∈ RRP2Switched H σ dμ Cμ := by
      set G0 := H.firstGraphGe 2
      set nH0 := G0.vertices.length
      have hnH0 : 2 ≤ nH0 := by
        simp only [nH0, G0, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
        exact (H.firstIndexGe_spec 2).1
      have hfirst_eq : H.firstGraphGe nH0 = G0 := by
        simp only [PolyGraphFamily.firstGraphGe_eq]
        have hsz : nH0 = H.size (H.firstIndexGe 2) := by
          simp [nH0, G0, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq]
        have h1 : H.firstIndexGe nH0 = H.firstIndexGe 2 := by
          have hle1 : H.firstIndexGe nH0 ≤ H.firstIndexGe 2 := by
            by_contra hlt; push Not at hlt; have := (H.firstIndexGe_spec nH0).2 _ hlt; omega
          have hle2 : H.firstIndexGe 2 ≤ H.firstIndexGe nH0 := by
            by_contra hlt; push Not at hlt; have := (H.firstIndexGe_spec 2).2 _ hlt; have :=
              (H.firstIndexGe_spec nH0).1; omega
          omega
        rw [h1]; rfl
      simp only [twoSwitchedYes_eq]
      refine ⟨⟨⟨singleSwitchHybrid_wellFormed G0 hnH0 2 (by omega), by positivity, le_rfl,
        fun v hv => le_of_eq (congrArg (Nat.cast (R := WithTop ℕ))
          (singleSwitchHybrid_extPortDegree G0 2 v hv)), fun _ h => by simp at h,
          List.nodup_nil⟩,
        ∅, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, fun _ _ => [],
        fun _ h => by simp at h, by simp [totalWorkloadCost_eq]⟩,
        congrArg (singleSwitchHybrid · 2) hfirst_eq.symm,
        by simp, fun _ h => by simp at h, le_rfl, ?_,
        by simp only [singleSwitchHybrid_eq]; positivity⟩
      -- Check `μ^dμ * nH0 ≤ Cμ`:
      have hpow_le : (1 / (6 * (nH0 : ℚ) ^ 2)) ^ dμ * (nH0 : ℚ) ≤ 1 := by
        have hd1 : 1 ≤ dμ := le_max_left 1 _
        have hle1 : (1 / (6 * (nH0 : ℚ) ^ 2)) ^ dμ ≤ 1 / (6 * (nH0 : ℚ) ^ 2) := by
          have h01 : (0 : ℚ) ≤ 1 / (6 * (nH0 : ℚ) ^ 2) := by positivity
          have h11 : 1 / (6 * (nH0 : ℚ) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (2 : ℚ) ≤ (nH0 : ℚ) := by exact_mod_cast hnH0
            nlinarith
          exact pow_le_of_le_one h01 h11 (by omega)
        have hmul1 : 1 / (6 * (nH0 : ℚ) ^ 2) * (nH0 : ℚ) ≤ 1 := by
          have : (2 : ℚ) ≤ (nH0 : ℚ) := by exact_mod_cast hnH0
          rw [show 1 / (6 * (nH0 : ℚ) ^ 2) * (nH0 : ℚ) = (nH0 : ℚ) / (6 * (nH0 : ℚ) ^ 2) by ring,
            div_le_one (by positivity)]; nlinarith
        have hnH0_nn : (0 : ℚ) ≤ (nH0 : ℚ) := by positivity
        nlinarith
      have hC1 : (1 : ℚ) ≤ (Cμ : ℚ) := by exact_mod_cast (show 1 ≤ Cμ by dsimp [Cμ]; omega)
      simp only [singleSwitchHybrid_eq]; linarith
    -- Handle the empty graph `n = 0` first, then split on `isValid3RegEven x.graph`
    by_cases hempty : (x.graph.vertices.isEmpty && x.graph.edges.isEmpty) = true
    · simp only [twoSwitchedReduction_eq]; simp only [hempty, ↓reduceIte]
      have hve : x.graph.vertices = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hempty).1
      have hee : x.graph.edges = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hempty).2
      refine ⟨fun _ => ?_, fun _ => hyes⟩
      refine ⟨by simp [hve], by simp [hee], fun ⟨v, hv⟩ => by simp [hve] at hv, ?_⟩
      rw [MinBisection.mem_MinBisection_iff]
      refine ⟨∅, fun v hv => by simp at hv,
        (by rw [Graph.length_distinctVertices, hve]; simp), ?_⟩
      have h0 : (x.graph.induced.interedges ((∅ : Finset ℕ).subtype (· ∈ x.graph.vertices))
          ((∅ : Finset ℕ).subtype (· ∈ x.graph.vertices))ᶜ).card = 0 := by
        rw [Finset.card_eq_zero]; ext ⟨a, b⟩; simp [SimpleGraph.mem_interedges_iff]
      rw [h0]; exact Nat.zero_le _
    · by_cases hval : isValid3RegEven x.graph = true
      · have hnot : (!isValid3RegEven x.graph) = false := by simp [hval]
        have hnot_emp : (x.graph.vertices.isEmpty && x.graph.edges.isEmpty) = false :=
          Bool.eq_false_iff.mpr hempty
        obtain ⟨hnd, he, h3reg, hn2, hnev⟩ := hisValid_iff.mp hval
        set V := x.graph.distinctVertices
        set n := V.length
        -- Every 3-regular graph on `n` vertices has `|E_1| = 3 * n / 2`!
        have hE1_len : (twoSwitchedEOne x.graph).length = 3 * n / 2 := by
          have h2E : 2 * (twoSwitchedEOne x.graph).length = 3 * n := by
            -- Handshaking lemma: `∑_{u < n} deg(u) = 2 * |E_1|`!
            have hV_nd : V.Nodup := Graph.nodup_distinctVertices x.graph
            have hV_eq : V.toFinset = x.graph.vertices.toFinset := by
              ext v; simp [V, Graph.mem_distinctVertices]
            have hdeg_u : ∀ u < n,
              ((List.range n).filter fun v => x.graph.adjBool (V.getD u 0) (V.getD v 0)).length =
                3 := by
              intro u hu
              have hu_v : V.getD u 0 ∈ x.graph.vertices :=
                Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt hu)
              have hd := h3reg ⟨V.getD u 0, hu_v⟩
              rw [SimpleGraph.degree] at hd
              rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              have hbij : ((List.range n).filter fun v =>
                x.graph.adjBool (V.getD u 0) (V.getD v 0)).toFinset.image
                  (fun v => V.getD v 0) =
                    (x.graph.induced.neighborFinset ⟨V.getD u 0, hu_v⟩).image Subtype.val := by
                ext w; simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter,
                  List.mem_range,
                  Graph.adjBool_eq_true_iff, SimpleGraph.mem_neighborFinset, Graph.induced_adj]
                constructor
                · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩
                  exact ⟨⟨V.getD v 0,
                    Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt hv)⟩, hadj, rfl⟩
                · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
                  obtain ⟨v, hv, rfl⟩ :=
                    List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hw')
                  have hgv : V.getD v 0 = V[v]'hv := List.getD_eq_getElem V 0 hv
                  exact ⟨v, ⟨hv, by rwa [hgv]⟩, hgv⟩
              have hinj : Set.InjOn (fun v => V.getD v 0) ↑((List.range n).filter fun v =>
                x.graph.adjBool (V.getD u 0) (V.getD v 0)).toFinset := by
                intro v1 hv1 v2 hv2 heq
                have h1 := List.mem_range.mp (List.mem_filter.mp
                  (List.mem_toFinset.mp (Finset.mem_coe.mp hv1))).1
                have h2 := List.mem_range.mp (List.mem_filter.mp
                  (List.mem_toFinset.mp (Finset.mem_coe.mp hv2))).1
                dsimp only at heq
                rw [List.getD_eq_getElem V 0 h1, List.getD_eq_getElem V 0 h2] at heq
                exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hV_nd)
                  (a₁ := ⟨v1, h1⟩) (a₂ := ⟨v2, h2⟩) heq)
              rw [← Finset.card_image_of_injOn hinj, hbij,
                Finset.card_image_of_injective _ Subtype.val_injective, hd]
            -- Sum over `u < n`: `∑_u deg(u) = |{(u, v) | adj}| = 2 * |{(u, v) | u < v ∧ adj}|`!
            have hsum_deg : ∑ u ∈ Finset.range n,
              ((List.range n).filter fun v => x.graph.adjBool (V.getD u 0) (V.getD v 0)).length =
                3 * n := by
              rw [Finset.sum_congr rfl (fun u hu => hdeg_u u (Finset.mem_range.mp hu)),
                Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
            have hlen_E1 : (twoSwitchedEOne x.graph).length =
                ((Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2 ∧
                  x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0)).card := by
              simp only [twoSwitchedEOne_eq]
              rw [List.length_flatMap, ← sum_range_eq_list_sum, Finset.card_filter,
                Finset.sum_product]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              have hfs : ((List.range n).filter fun v =>
                  decide (u < v) && x.graph.adjBool (V.getD u 0) (V.getD v 0)).toFinset =
                  (Finset.range n).filter fun v =>
                    u < v ∧ x.graph.toSimpleGraph.Adj (V.getD u 0) (V.getD v 0) := by
                ext v; simp [Graph.adjBool_eq_true_iff]
              change ((List.range n).filter fun v =>
                decide (u < v) && x.graph.adjBool (V.getD u 0) (V.getD v 0)).toFinset.card = _
              rw [hfs, Finset.card_filter]
            have h2card : 2 * ((Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2 ∧
              x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0)).card =
                ((Finset.range n ×ˢ Finset.range n).filter fun p =>
                  x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0)).card := by
              let A := (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2 ∧
                x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0)
              let B := (Finset.range n ×ˢ Finset.range n).filter fun p => p.2 < p.1 ∧
                x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0)
              have hdisj : Disjoint A B := by
                rw [Finset.disjoint_left]; intro p hp1 hp2; have :=
                  (Finset.mem_filter.mp hp1).2.1; have := (Finset.mem_filter.mp hp2).2.1; omega
              have hun : A ∪ B =
                (Finset.range n ×ˢ Finset.range n).filter fun p =>
                  x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0) := by
                ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range]
                constructor
                · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
                · rintro ⟨h1, h2⟩
                  have hne : p.1 ≠ p.2 := fun hc => h2.ne (by rw [hc])
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · exact Or.inl ⟨h1, hlt, h2⟩
                  · exact Or.inr ⟨h1, hgt, h2⟩
              have hcardB : B.card = A.card := by
                have hswap : A.image Prod.swap = B := by
                  ext ⟨a, b⟩; simp only [A, B, Finset.mem_image, Finset.mem_filter,
                    Finset.mem_product, Finset.mem_range, Prod.swap]
                  constructor
                  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv, hadj⟩, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact ⟨⟨hv, hu⟩, huv, hadj.symm⟩
                  · rintro ⟨⟨ha, hb⟩, hba, hadj⟩; exact ⟨(b, a), ⟨⟨hb, ha⟩, hba, hadj.symm⟩, rfl⟩
                rw [← hswap, Finset.card_image_of_injective _ Prod.swap_injective]
              rw [← hun, Finset.card_union_of_disjoint hdisj, hcardB]; dsimp only [A]; omega
            have hcard_all : ((Finset.range n ×ˢ Finset.range n).filter fun p =>
              x.graph.toSimpleGraph.Adj (V.getD p.1 0) (V.getD p.2 0)).card = 3 * n := by
              rw [← hsum_deg, Finset.card_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
              have hfs : ((List.range n).filter fun v =>
                  x.graph.adjBool (V.getD u 0) (V.getD v 0)).toFinset =
                  (Finset.range n).filter fun v =>
                    x.graph.toSimpleGraph.Adj (V.getD u 0) (V.getD v 0) := by
                ext v; simp [Graph.adjBool_eq_true_iff]
              rw [hfs, Finset.card_filter]
            omega
          omega
        -- Branch on `3 * n / 2 ≤ x.bound`
        by_cases hbig : 3 * n / 2 ≤ x.bound
        · have hbig' : 3 * x.graph.distinctVertices.length / 2 ≤ x.bound := hbig
          simp only [twoSwitchedReduction_eq, hnot_emp, hnot, Bool.false_eq_true, ↓reduceIte, hbig']
          refine ⟨fun _ => ?_, fun _ => hyes⟩
          -- Any even-size 3-regular graph has bisection width `≤ |E| = 3n/2 ≤ x.bound`!
          refine ⟨hnd, he, h3reg, ?_⟩
          rw [MinBisection.mem_MinBisection_iff]
          let half := (List.range (n / 2)).map fun i => V.getD i 0
          have hV_nd : V.Nodup := Graph.nodup_distinctVertices x.graph
          have hhalf_nd : half.Nodup := List.nodup_range.map_on fun i hi j hj heq => by
            rw [List.mem_range] at hi hj
            rw [List.getD_eq_getElem V 0 (by omega), List.getD_eq_getElem V 0 (by omega)] at heq
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hV_nd)
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
          refine ⟨half.toFinset, fun v hv => ?_,
            (by change 2 * half.toFinset.card = n
                rw [List.toFinset_card_of_nodup hhalf_nd, List.length_map, List.length_range]
                omega), ?_⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
            exact Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt
              (by rw [List.mem_range] at hi; exact lt_of_lt_of_le hi (Nat.div_le_self n 2)))
          · -- `cut(half) ≤ |E_1| = 3n/2 ≤ x.bound`!
            have hcut_le :
                (x.graph.induced.interedges (half.toFinset.subtype (· ∈ x.graph.vertices))
                (half.toFinset.subtype (· ∈ x.graph.vertices))ᶜ).card ≤
                  (twoSwitchedEOne x.graph).length := by
              -- Map each crossing pair `(a, b)` to `(min idx(a) idx(b), max idx(a) idx(b))` in
              -- `twoSwitchedEOne`!
              let eSet : Finset (ℕ × ℕ) :=
                (twoSwitchedEOne x.graph).map (fun d => (d.u, d.v)) |>.toFinset
              have heSet_card : eSet.card ≤ (twoSwitchedEOne x.graph).length :=
                (List.toFinset_card_le _).trans (by simp)
              refine le_trans ?_ heSet_card
              let f (p : {v // v ∈ x.graph.vertices} × {v // v ∈ x.graph.vertices}) : ℕ × ℕ :=
                (min (V.idxOf p.1.1) (V.idxOf p.2.1), max (V.idxOf p.1.1) (V.idxOf p.2.1))
              refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p1 hp1 p2 hp2 hfeq => ?_)
              · have hp' := Finset.mem_coe.mp hp
                rw [SimpleGraph.mem_interedges_iff] at hp'
                obtain ⟨ha, hb, hadj⟩ := hp'
                have hu : V.idxOf p.1.1 < n :=
                  List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.1.2)
                have hv : V.idxOf p.2.1 < n :=
                  List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr p.2.2)
                have hne : V.idxOf p.1.1 ≠ V.idxOf p.2.1 := fun hc =>
                  hadj.ne (Subtype.ext ((List.idxOf_inj (Graph.mem_distinctVertices.mpr p.1.2)).mp
                    hc))
                have hget1 : V.getD (V.idxOf p.1.1) 0 = p.1.1 := by
                  rw [List.getD_eq_getElem _ _ hu, List.getElem_idxOf hu]
                have hget2 : V.getD (V.idxOf p.2.1) 0 = p.2.1 := by
                  rw [List.getD_eq_getElem _ _ hv, List.getElem_idxOf hv]
                simp only [Finset.mem_coe, eSet, f, List.mem_toFinset, List.mem_map,
                  twoSwitchedEOne_eq, List.mem_flatMap, List.mem_filter, List.mem_range,
                  Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact ⟨⟨V.idxOf p.1.1, V.idxOf p.2.1, 1⟩,
                    ⟨_, hu, _, ⟨hv, hlt, by rwa [hget1, hget2]⟩, rfl⟩,
                    by simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]⟩
                · exact ⟨⟨V.idxOf p.2.1, V.idxOf p.1.1, 1⟩,
                    ⟨_, hv, _, ⟨hu, hgt, (by rw [hget1, hget2]; exact hadj.symm)⟩, rfl⟩,
                    by simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]⟩
              · have hp1' := Finset.mem_coe.mp hp1; have hp2' := Finset.mem_coe.mp hp2
                rw [SimpleGraph.mem_interedges_iff] at hp1' hp2'
                obtain ⟨ha1, hb1, hadj1⟩ := hp1'; obtain ⟨ha2, hb2, hadj2⟩ := hp2'
                have h1 := Prod.mk.inj hfeq
                have hmem1 : p1.1.1 ∈ V := Graph.mem_distinctVertices.mpr p1.1.2
                have hmem1' : p1.2.1 ∈ V := Graph.mem_distinctVertices.mpr p1.2.2
                have hmem2 : p2.1.1 ∈ V := Graph.mem_distinctVertices.mpr p2.1.2
                have hmem2' : p2.2.1 ∈ V := Graph.mem_distinctVertices.mpr p2.2.2
                -- Since `p1.1 ∈ half` and `p1.2 ∉ half`, and `p2.1 ∈ half` and `p2.2 ∉ half`:
                have hsub_iff : ∀ p : {v // v ∈ x.graph.vertices},
                  p ∈ half.toFinset.subtype (· ∈ x.graph.vertices) →
                    V.idxOf p.1 < n / 2 := fun p hp => by
                  have hpm := List.mem_toFinset.mp ((Finset.mem_subtype (s := half.toFinset)).mp hp)
                  obtain ⟨i, hi, hi_eq⟩ := List.mem_map.mp hpm
                  rw [List.mem_range] at hi
                  have hget : V[i]'(by omega) = p.1 := by
                    rw [List.getD_eq_getElem V 0 (by omega)] at hi_eq; exact hi_eq
                  have hidx : V.idxOf p.1 = i := by
                    rw [← hget]; exact List.Nodup.idxOf_getElem hV_nd i (by omega)
                  omega
                have hnsub_iff : ∀ p : {v // v ∈ x.graph.vertices},
                  p ∈ (half.toFinset.subtype (· ∈ x.graph.vertices))ᶜ →
                    n / 2 ≤ V.idxOf p.1 := fun p hp => by
                  by_contra hlt; push Not at hlt
                  have hpm : p.1 ∈ half := List.mem_map.mpr ⟨V.idxOf p.1, List.mem_range.mpr hlt, by
                    have hlt_n : V.idxOf p.1 < n := by omega
                    rw [List.getD_eq_getElem _ _ hlt_n, List.getElem_idxOf hlt_n]⟩
                  exact (Finset.mem_compl.mp hp) ((Finset.mem_subtype (s :=
                    half.toFinset)).mpr (List.mem_toFinset.mpr hpm))
                have hi1 := hsub_iff p1.1 ha1; have hj1 := hnsub_iff p1.2 hb1
                have hi2 := hsub_iff p2.1 ha2; have hj2 := hnsub_iff p2.2 hb2
                simp only [min_eq_left (by omega : V.idxOf p1.1.1 ≤ V.idxOf p1.2.1),
                  max_eq_right (by omega : V.idxOf p1.1.1 ≤ V.idxOf p1.2.1),
                  min_eq_left (by omega : V.idxOf p2.1.1 ≤ V.idxOf p2.2.1),
                  max_eq_right (by omega : V.idxOf p2.1.1 ≤ V.idxOf p2.2.1)] at h1
                exact Prod.ext (Subtype.ext ((List.idxOf_inj hmem1).mp h1.1))
                  (Subtype.ext ((List.idxOf_inj hmem1').mp h1.2))
            omega
        · -- Main case: `x.graph` is well-formed 3-regular on even `n ≥ 2` and `x.bound < 3*n/2`!
          set L := 3 * n * n
          set halfL := L / 2
          set reqN := n + 6 * n * n + 2
          set GH := H.firstGraphGe reqN
          set nH := GH.vertices.length
          set G := singleSwitchHybrid GH 2
          set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
          set κ : ℚ := 24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
            ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))
          have hred_eq : twoSwitchedReduction H x =
              ⟨G, μ, twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph, κ⟩ := by
            have hbig' : ¬ 3 * x.graph.distinctVertices.length / 2 ≤ x.bound := hbig
            simp [twoSwitchedReduction_eq, hnot_emp, hnot, hbig', n, V, G, μ, κ, GH, reqN]
          have hnH_ge : reqN ≤ nH := by
            simp only [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
            exact (H.firstIndexGe_spec reqN).1
          have hL_ev : L = 2 * halfL := by
            obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
            dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
              Nat.mul_div_right _ (by omega)]
          constructor
          · exact twoSwitched_backward hval hnot_emp hnd he h3reg hbig
          · -- Forward: `x ∈ ThreeMinBisection → twoSwitchedReduction H x ∈ RRP2Switched`!
            have hμ_hi : μ ^ dμ * (nH : ℚ) ≤ (Cμ : ℚ) := by
              have hnH_ub : nH ≤ (Cμ - 1) * (n ^ 2) ^ dμ := by
                cases h0 : H.firstIndexGe reqN with
                | zero =>
                  have hsz : nH = H.size 0 := by
                    simp [nH, GH, PolyGraphFamily.firstGraphGe_eq, h0, H.vertices_eq]
                  have hpow1 : 1 ≤ (n ^ 2) ^ dμ := Nat.one_le_pow _ _ (by nlinarith)
                  calc nH = H.size 0 := hsz
                    _ ≤ Cμ - 1 := by dsimp [Cμ]; omega
                    _ = (Cμ - 1) * 1 := (mul_one _).symm
                    _ ≤ (Cμ - 1) * (n ^ 2) ^ dμ := Nat.mul_le_mul_left _ hpow1
                | succ k' =>
                  have hsz : nH = H.size (k' + 1) := by
                    simp [nH, GH, PolyGraphFamily.firstGraphGe_eq, h0, H.vertices_eq]
                  have hk'lt : H.size k' < reqN := (H.firstIndexGe_spec reqN).2 k' (by omega)
                  have hreq9 : reqN ≤ 9 * n ^ 2 := by unfold reqN; nlinarith
                  calc nH = H.size (k' + 1) := hsz
                    _ ≤ pH.eval (H.size k') := hpH k'
                    _ ≤ Cp * (H.size k' + 1) ^ dμ := hpeval _
                    _ ≤ Cp * (9 * n ^ 2) ^ dμ :=
                      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) dμ)
                    _ = (Cp * 9 ^ dμ) * (n ^ 2) ^ dμ := by rw [Nat.mul_pow]; ring
                    _ ≤ (Cμ - 1) * (n ^ 2) ^ dμ := Nat.mul_le_mul_right _ (by dsimp [Cμ]; omega)
              have hq : (nH : ℚ) ≤ ((Cμ : ℚ) - 1) * ((n : ℚ) ^ 2) ^ dμ := by
                have h1 : ((Cμ - 1 : ℕ) : ℚ) = (Cμ : ℚ) - 1 := by
                  have : 1 ≤ Cμ := by dsimp [Cμ]; omega
                  exact Nat.cast_sub this
                have := (Nat.cast_le (α := ℚ)).mpr hnH_ub; push_cast [h1] at this; exact this
              have hpow6 : (1 / (6 * (n : ℚ) ^ 2)) ^ dμ ≤ 1 / ((n : ℚ) ^ 2) ^ dμ := by
                rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
                exact pow_le_pow_left₀ (by positivity) (by nlinarith) dμ
              have hmul_le : 1 / ((n : ℚ) ^ 2) ^ dμ * (nH : ℚ) ≤ (Cμ : ℚ) - 1 := by
                rw [show 1 / ((n : ℚ) ^ 2) ^ dμ * (nH : ℚ) = (nH : ℚ) / ((n : ℚ) ^ 2) ^ dμ by ring,
                  div_le_iff₀ (by positivity)]; linarith
              have hnH_nn : (0 : ℚ) ≤ (nH : ℚ) := by positivity
              dsimp [μ]; nlinarith
            exact twoSwitched_forward hval hbig hE1_len hμ_hi
      · -- `isValid3RegEven x.graph = false` and not empty: mapped to `twoSwitchedNo H`!
        have hbool : (!isValid3RegEven x.graph) = true := by simp [hval]
        have hnot_emp : (x.graph.vertices.isEmpty && x.graph.edges.isEmpty) = false :=
          Bool.eq_false_iff.mpr hempty
        simp only [twoSwitchedReduction_eq, hnot_emp, Bool.false_eq_true, hbool, ↓reduceIte]
        refine ⟨fun hm => absurd hm hno, fun hx => ?_⟩
        obtain ⟨hnd, he, h3reg, hmb⟩ := hx
        obtain ⟨A, hA_sub, hA_card, _⟩ := (MinBisection.mem_MinBisection_iff x).mp hmb
        have hne_v : x.graph.vertices ≠ [] := by
          intro hv
          have hee : x.graph.edges = [] := by
            cases he' : x.graph.edges with
            | nil => rfl
            | cons e _ => have := (he e (by simp [he'])).1; simp [hv] at this
          exact hempty (by simp [hv, hee])
        have hlen_pos : 0 < x.graph.distinctVertices.length := by
          cases hv : x.graph.vertices with
          | nil => exact absurd hv hne_v
          | cons v vs =>
            have hmem : v ∈ x.graph.distinctVertices :=
              Graph.mem_distinctVertices.mpr (by simp [hv])
            exact List.length_pos_of_mem hmem
        exfalso
        exact hval (hisValid_iff.mpr ⟨hnd, he, h3reg, by omega, by omega⟩)
  exact fun {_} enc A hA =>
    (ThreeMinBisection_npComplete.2 enc A hA).trans
      ⟨twoSwitchedReduction H, hred_pt, fun x => (hred_iff x).symm⟩

end Papers.arxiv_2401_13359
