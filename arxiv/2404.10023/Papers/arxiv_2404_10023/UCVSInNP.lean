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

public import Papers.arxiv_2404_10023.UCVSKernelMain
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Diamond Separation Witnesses and NP Membership for `UCIVS`/`UCEVS` (`arXiv:2404.10023`, §1.4 & §3)

This module proves:
1. **Section 1.4 (`arXiv_version.tex` lines 532–555)** diamond separation witnesses:
   `(graphDiamond, 2) ∈ UCIVS`, `(graphDiamond, 5) ∉ UCEVS`, and `(graphDiamond, 6) ∈ UCEVS`.
2. **NP Membership**: `UCIVS ∈ NP encGraphParam` and `UCEVS ∈ NP encGraphParam`, via a unified
   polynomial-time verifier over `n^3`-bit clique-incidence certificates.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Section 1: Section 1.4 Diamond Separation Witnesses -/

private theorem graphDiamond_no_isolated :
    ∀ v : {x // x ∈ graphDiamond.vertices}, ∃ w, graphDiamond.induced.Adj v w := by
  intro ⟨v, hv⟩
  simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide⟩, by simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphDiamond_def]⟩
  · exact ⟨⟨0, by decide⟩, by simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphDiamond_def]⟩
  · exact ⟨⟨0, by decide⟩, by simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphDiamond_def]⟩
  · exact ⟨⟨1, by decide⟩, by simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphDiamond_def]⟩

private theorem graphDiamond_card_verts :
    Fintype.card {x // x ∈ graphDiamond.vertices} = 4 := by
  have hnd : graphDiamond.vertices.Nodup := by decide
  rw [Fintype.card_of_subtype (graphDiamond.vertices.toFinset) (by simp),
    List.toFinset_card_of_nodup hnd]
  rfl

private theorem graphDiamond_adj_iff (a b : {x // x ∈ graphDiamond.vertices}) :
    graphDiamond.induced.Adj a b ↔
      a.1 ≠ b.1 ∧ ¬ ((a.1 = 0 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 0)) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphDiamond_def]

/-- Section 1.4 witness: the 4-vertex diamond `K_4 - e` has a 2-split inclusive solution
(`{{0,1,2}, {1,2,3}}`), so `(graphDiamond, 2) ∈ UCIVS`. -/
theorem graphDiamond_mem_UCIVS_two : (graphDiamond, 2) ∈ UCIVS := by
  change HasInclusiveSplitSeqTo graphDiamond.induced 2 IsUniformClusterGraph
  rw [ucivs_iff_sigmaUniformCliqueCover_cost graphDiamond_no_isolated]
  let v0 : {x // x ∈ graphDiamond.vertices} := ⟨0, by decide⟩
  let v1 : {x // x ∈ graphDiamond.vertices} := ⟨1, by decide⟩
  let v2 : {x // x ∈ graphDiamond.vertices} := ⟨2, by decide⟩
  let v3 : {x // x ∈ graphDiamond.vertices} := ⟨3, by decide⟩
  let Q₁ : Finset {x // x ∈ graphDiamond.vertices} := {v0, v1, v2}
  let Q₂ : Finset {x // x ∈ graphDiamond.vertices} := {v1, v2, v3}
  have hQne : Q₁ ≠ Q₂ := by
    intro h
    have : v0 ∈ Q₂ := h ▸ by simp [Q₁]
    simp [Q₂, v0, v1, v2, v3] at this
  refine ⟨3, {Q₁, Q₂}, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rw [graphDiamond_adj_iff]
          simp only [Finset.mem_coe, Q₁, Finset.mem_insert, Finset.mem_singleton] at ha hb
          refine ⟨fun h => hab (Subtype.ext h), ?_⟩
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp [v0, v1, v2]
        · decide
      · refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rw [graphDiamond_adj_iff]
          simp only [Finset.mem_coe, Q₂, Finset.mem_insert, Finset.mem_singleton] at ha hb
          refine ⟨fun h => hab (Subtype.ext h), ?_⟩
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp [v1, v2, v3]
        · decide
    · intro a b hab
      rw [graphDiamond_adj_iff] at hab
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; dsimp only at hab; omega)
        | (refine ⟨Q₁, by simp, ?_, ?_⟩ <;> (simp [Q₁, v0, v1, v2]; done))
        | (refine ⟨Q₂, by simp, ?_, ?_⟩ <;> simp [Q₂, v1, v2, v3])
  · have hwt : cliqueFamilyWeight ({Q₁, Q₂} : Finset (Finset {x // x ∈ graphDiamond.vertices})) =
        6 := by
      have hcard3 : ∀ Q ∈ ({Q₁, Q₂} : Finset (Finset {x // x ∈ graphDiamond.vertices})),
          Q.card = 3 := by
        intro Q hQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl
        · have h01 : v0 ≠ v1 := by decide
          have h02 : v0 ≠ v2 := by decide
          have h12 : v1 ≠ v2 := by decide
          simp [Q₁, h01, h02, h12]
        · have h12 : v1 ≠ v2 := by decide
          have h13 : v1 ≠ v3 := by decide
          have h23 : v2 ≠ v3 := by decide
          simp [Q₂, h12, h13, h23]
      rw [cliqueFamilyWeight_eq_sum_card, Finset.sum_pair hQne,
        hcard3 Q₁ (by simp), hcard3 Q₂ (by simp)]
    have hcov : ∀ v : {x // x ∈ graphDiamond.vertices}, 1 ≤ cliqueFreq {Q₁, Q₂} v := by
      intro ⟨v, hv⟩
      simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.card_pos.mpr ⟨Q₁, by simp [Q₁, v0]⟩
      · exact Finset.card_pos.mpr ⟨Q₁, by simp [Q₁, v1]⟩
      · exact Finset.card_pos.mpr ⟨Q₁, by simp [Q₁, v2]⟩
      · exact Finset.card_pos.mpr ⟨Q₂, by simp [Q₂, v3]⟩
    have hrel := cliqueFamilyCost_add_card_eq_weight hcov
    rw [hwt, graphDiamond_card_verts] at hrel
    omega

/-- Double-counting the number of edges in a `K_d`-edge partition:
`2 * |E(G)| = |P| * d * (d - 1)`. -/
theorem kdEdgePartition_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {P : Finset (Finset V)}
    (hP : IsKdEdgePartition G d P) :
    (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card = P.card * (d * (d - 1)) := by
  have hbi : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2) =
      P.biUnion fun C => (C ×ˢ C).filter fun p => p.1 ≠ p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · intro huv
      obtain ⟨C, hCP, huC, hvC⟩ := hP.covers_edges u v huv
      exact ⟨C, hCP, ⟨huC, hvC⟩, huv.ne⟩
    · rintro ⟨C, hCP, ⟨huC, hvC⟩, hne⟩
      exact (hP.isNClique C hCP).1 huC hvC hne
  rw [hbi, Finset.card_biUnion]
  · calc ∑ C ∈ P, ((C ×ˢ C).filter fun p : V × V => p.1 ≠ p.2).card
        = ∑ _C ∈ P, (d * (d - 1)) := by
          refine Finset.sum_congr rfl fun C hCP => ?_
          have hcard : C.card = d := (hP.isNClique C hCP).2
          have hdiag : ((C ×ˢ C).filter fun p : V × V => p.1 = p.2).card = C.card := by
            have hEq : ((C ×ˢ C).filter fun p : V × V => p.1 = p.2) =
                C.image fun x => (x, x) := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
              · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
            rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          have hsum := Finset.card_filter_add_card_filter_not
            (s := C ×ˢ C) (p := fun p : V × V => p.1 = p.2)
          rw [hdiag, Finset.card_product, hcard] at hsum
          have hmul : d * (d - 1) + d = d * d := by
            cases d with
            | zero => simp
            | succ m => simp [Nat.mul_succ, Nat.add_comm]
          have hne_eq : ((C ×ˢ C).filter fun p : V × V => p.1 ≠ p.2).card =
              ((C ×ˢ C).filter fun p : V × V => ¬ p.1 = p.2).card := rfl
          omega
      _ = P.card * (d * (d - 1)) := by simp
  · intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsub : ({u, v} : Finset V) ⊆ C₁ ∩ C₂ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.1.1, h2.1.1⟩
      · exact Finset.mem_inter.mpr ⟨h1.1.2, h2.1.2⟩
    have h2le : 2 ≤ (C₁ ∩ C₂).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair h1.2).symm
        _ ≤ (C₁ ∩ C₂).card := Finset.card_le_card hsub
    have hle1 := hP.edge_disjoint C₁ hC₁ C₂ hC₂ hne
    omega

/-- Section 1.4 witness: `(graphDiamond, 5) ∉ UCEVS` (and in particular `∉ UCEVS` for `k ≤ 5`),
because `K_4 - e` has 5 edges, forcing any `K_d`-edge partition to use `d = 2` and 5 edges,
which costs `2 * 5 - 4 = 6 > 5` exclusive splits. -/
theorem graphDiamond_notMem_UCEVS_five : (graphDiamond, 5) ∉ UCEVS := by
  change ¬ HasExclusiveSplitSeqTo graphDiamond.induced 5 IsUniformClusterGraph
  rw [ucevs_iff_weightedKdEdgePartition graphDiamond_no_isolated]
  rintro ⟨d, P, hP, hcost⟩
  have hd : 2 ≤ d :=
    have : Nonempty {x // x ∈ graphDiamond.vertices} := ⟨⟨0, by decide⟩⟩
    cliqueSize_ge_two_of_no_isolated graphDiamond_no_isolated hP.toSigmaUniformCliqueCover
  have hedges : (Finset.univ.filter fun p :
      {x // x ∈ graphDiamond.vertices} × {x // x ∈ graphDiamond.vertices} =>
      graphDiamond.induced.Adj p.1 p.2).card = 10 := by
    let e : {x // x ∈ graphDiamond.vertices} ≃ Fin 4 :=
      { toFun := fun ⟨x, hx⟩ =>
          if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else 3
        invFun := fun i =>
          match i with
          | ⟨0, _⟩ => ⟨0, by decide⟩
          | ⟨1, _⟩ => ⟨1, by decide⟩
          | ⟨2, _⟩ => ⟨2, by decide⟩
          | ⟨3, _⟩ => ⟨3, by decide⟩
        left_inv := fun ⟨x, hx⟩ => by
          simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> rfl
        right_inv := fun ⟨i, hi⟩ => by
          interval_cases i <;> rfl }
    have hbij : (Finset.univ.filter fun p :
        {x // x ∈ graphDiamond.vertices} × {x // x ∈ graphDiamond.vertices} =>
        graphDiamond.induced.Adj p.1 p.2).card =
        (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
          p.1 ≠ p.2 ∧ ¬ ((p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 0))).card := by
      refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [graphDiamond_adj_iff] at hp
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp [e] at hp ⊢
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (e.injective h.1) (e.injective h.2)
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        refine ⟨(e.symm i, e.symm j), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphDiamond_adj_iff]
        fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢
    rw [hbij]
    decide
  have hdc := kdEdgePartition_two_mul_edges hP
  rw [hedges] at hdc
  have hd2 : d = 2 := by
    have hdiv : d * (d - 1) ∣ 10 := ⟨P.card, by linarith⟩
    have hle : d * (d - 1) ≤ 10 := Nat.le_of_dvd (by omega) hdiv
    have hd_lt : d ≤ 4 := by
      by_contra h
      push Not at h
      have : 5 * 4 ≤ d * (d - 1) := Nat.mul_le_mul h (by omega)
      omega
    interval_cases d
    · rfl
    · norm_num at hdiv
    · norm_num at hdiv
  subst hd2
  have hP5 : P.card = 5 := by omega
  have hcov : ∀ v : {x // x ∈ graphDiamond.vertices}, 1 ≤ cliqueFreq P v := by
    intro v
    obtain ⟨w, hvw⟩ := graphDiamond_no_isolated v
    obtain ⟨C, hCP, hvC, _⟩ := hP.covers_edges v w hvw
    exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hCP, hvC⟩⟩
  have hwt : cliqueFamilyWeight P = P.card * 2 := by
    rw [cliqueFamilyWeight_eq_sum_card]
    calc ∑ C ∈ P, C.card = ∑ _C ∈ P, 2 :=
          Finset.sum_congr rfl fun C hCP => (hP.isNClique C hCP).2
      _ = P.card * 2 := by simp
  have hrel := cliqueFamilyCost_add_card_eq_weight hcov
  rw [hwt, hP5, graphDiamond_card_verts] at hrel
  omega

/-- Section 1.4 witness: `(graphDiamond, 6) ∈ UCEVS` (5 copies of `K_2`, costing `10 - 4 = 6`
exclusive splits). -/
theorem graphDiamond_mem_UCEVS_six : (graphDiamond, 6) ∈ UCEVS := by
  change HasExclusiveSplitSeqTo graphDiamond.induced 6 IsUniformClusterGraph
  rw [ucevs_iff_weightedKdEdgePartition graphDiamond_no_isolated]
  let v0 : {x // x ∈ graphDiamond.vertices} := ⟨0, by decide⟩
  let v1 : {x // x ∈ graphDiamond.vertices} := ⟨1, by decide⟩
  let v2 : {x // x ∈ graphDiamond.vertices} := ⟨2, by decide⟩
  let v3 : {x // x ∈ graphDiamond.vertices} := ⟨3, by decide⟩
  let e1 : Finset {x // x ∈ graphDiamond.vertices} := {v0, v1}
  let e2 : Finset {x // x ∈ graphDiamond.vertices} := {v0, v2}
  let e3 : Finset {x // x ∈ graphDiamond.vertices} := {v1, v2}
  let e4 : Finset {x // x ∈ graphDiamond.vertices} := {v1, v3}
  let e5 : Finset {x // x ∈ graphDiamond.vertices} := {v2, v3}
  let P : Finset (Finset {x // x ∈ graphDiamond.vertices}) := {e1, e2, e3, e4, e5}
  have hPcard : P.card = 5 := by decide
  have h2 : ∀ C ∈ P, graphDiamond.induced.IsNClique 2 C := by
    intro C hC
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨fun a ha b hb hab => ?_, by decide⟩
      rw [graphDiamond_adj_iff]
      simp only [Finset.mem_coe, e1, e2, e3, e4, e5, Finset.mem_insert,
        Finset.mem_singleton] at ha hb
      refine ⟨fun h => hab (Subtype.ext h), ?_⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [v0, v1, v2, v3]
  refine ⟨2, P, ⟨h2, ?_, ?_⟩, ?_⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
    rcases hC₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases hC₂ with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (dsimp only [e1, e2, e3, e4, e5, v0, v1, v2, v3]; decide)
  · intro a b hab
    rw [graphDiamond_adj_iff] at hab
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; dsimp only at hab; omega)
      | (refine ⟨e1, by simp [P], ?_, ?_⟩ <;> (simp [e1, v0, v1]; done))
      | (refine ⟨e2, by simp [P], ?_, ?_⟩ <;> (simp [e2, v0, v2]; done))
      | (refine ⟨e3, by simp [P], ?_, ?_⟩ <;> (simp [e3, v1, v2]; done))
      | (refine ⟨e4, by simp [P], ?_, ?_⟩ <;> (simp [e4, v1, v3]; done))
      | (refine ⟨e5, by simp [P], ?_, ?_⟩ <;> simp [e5, v2, v3])
  · have hcov : ∀ v : {x // x ∈ graphDiamond.vertices}, 1 ≤ cliqueFreq P v := by
      intro ⟨v, hv⟩
      simp only [graphDiamond_def, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.card_pos.mpr ⟨e1, by simp [P, e1, v0]⟩
      · exact Finset.card_pos.mpr ⟨e1, by simp [P, e1, v1]⟩
      · exact Finset.card_pos.mpr ⟨e2, by simp [P, e2, v2]⟩
      · exact Finset.card_pos.mpr ⟨e4, by simp [P, e4, v3]⟩
    have hwt : cliqueFamilyWeight P = 10 := by
      rw [cliqueFamilyWeight_eq_sum_card]
      calc ∑ C ∈ P, C.card = ∑ _C ∈ P, 2 := Finset.sum_congr rfl fun C hC => (h2 C hC).2
        _ = P.card * 2 := by simp
        _ = 10 := by rw [hPcard]
    have hrel := cliqueFamilyCost_add_card_eq_weight hcov
    rw [hwt, graphDiamond_card_verts] at hrel
    omega

/-- In particular, `(graphDiamond, k) ∉ UCEVS` for all `k ≤ 5` (including `k = 2, 3, 4`). -/
theorem graphDiamond_notMem_UCEVS_of_le_five {k : ℕ} (hk : k ≤ 5) :
    (graphDiamond, k) ∉ UCEVS := fun h =>
  graphDiamond_notMem_UCEVS_five (HasExclusiveSplitSeqTo.mono hk h)

/-! ### Section 2: NP Membership for `UCIVS` and `UCEVS` -/

private theorem bin_eq_np :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool :=
  (ComputableInPolyTime.beq (fst encNat encNat) (snd encNat encNat)).of_enc_eq fun p => by
    by_cases h : p.1 = p.2 <;> simp [h]

private theorem bin_le_np :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encNat encNat) encBool := by
  polytime

private theorem bin_lt_np :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool := by
  polytime

private theorem bin_add_np :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat := by
  polytime

/-- Extract the non-empty clique rows from an `n^3`-bit matrix certificate `w` (up to `n * n`
rows, each over vertices `0, ..., n - 1`). -/
@[expose] def cliqueMatrixRows (n : ℕ) (w : List Bool) : List (List ℕ) :=
  ((List.range (n * n)).map fun i =>
    (List.range n).filter fun v => w.getD (i * n + v) false).filter fun r => !r.isEmpty

/-- Polynomial-time verifier for `UCIVS` (`exclusive = false`) and `UCEVS` (`exclusive = true`). -/
@[expose] def ucvsVerifier (exclusive : Bool) (x : (Graph × ℕ) × List Bool) : Bool :=
  let G := normalizeGraph x.1.1
  let k := x.1.2
  let n := G.vertices.length
  if decide (n = 0) || isEdgelessBool G then
    true
  else if hasIsolatedBool G then
    false
  else
    let rows := cliqueMatrixRows n x.2
    let s := (rows.headD []).length
    !rows.isEmpty &&
    decide (2 ≤ s) &&
    (rows.all fun r => decide (r.length = s)) &&
    (rows.all fun r => r.all fun u => r.all fun v => decide (u = v) || G.adjBool u v) &&
    ((List.range n).all fun u =>
      (List.range n).all fun v =>
        !(decide (u < v) && G.adjBool u v) ||
        if exclusive then
          decide ((rows.filter fun r => r.contains u && r.contains v).length = 1)
        else
          rows.any fun r => r.contains u && r.contains v) &&
    decide (rows.length * s ≤ n + k)

private theorem computableInPolyTime_getD_bool_bin :
    ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encNat) encBool := by
  have hlenU : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encNat) encUnary :=
    (ComputableInPolyTime.length (enc := encBool)).comp (fst _ _)
  have hmapBin : ComputableInPolyTime (List.map (id : ℕ → ℕ)) (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map unary_to_binary
  have hidxU : ComputableInPolyTime
      (fun p : List Bool × ℕ => if decide (p.2 < p.1.length) then p.2 else p.1.length)
      (encPair encBits encNat) encUnary := by
    have hmin : ComputableInPolyTime
        (fun p : List Bool × ℕ => min p.2 p.1.length) (encPair encBits encNat) encUnary := by
      have hrange : ComputableInPolyTime (fun p : List Bool × ℕ => List.range p.1.length)
          (encPair encBits encNat) (encList encNat) :=
        (hmapBin.comp (ComputableInPolyTime.range.comp hlenU)).of_enc_eq fun _ => by simp
      have hfilt : ComputableInPolyTime
          (fun p : List Bool × ℕ => (List.range p.1.length).filter fun j => decide (j < p.2))
          (encPair encBits encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput hrange ?_
        exact bin_lt_np.comp ((snd _ _).prod ((snd _ _).comp (fst _ _)))
      exact ((ComputableInPolyTime.length (enc := encNat)).comp hfilt).of_enc_eq fun p => by
        have hfl : ((List.range p.1.length).filter fun j => decide (j < p.2)).length =
            min p.2 p.1.length := by
          have : (List.range p.1.length).filter (fun j => decide (j < p.2)) =
              List.range (min p.2 p.1.length) := by
            induction p.1.length with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
              by_cases hm : m < p.2
              · have hmin1 : min p.2 (m + 1) = m + 1 := by omega
                have hmin2 : min p.2 m = m := by omega
                rw [hmin1, hmin2, List.range_succ]
                simp [hm]
              · have hmin1 : min p.2 (m + 1) = min p.2 m := by omega
                rw [hmin1]
                simp [hm]
          rw [this, List.length_range]
        rw [← hfl]; rfl
    exact hmin.of_enc_eq fun p => by
      by_cases h : p.2 < p.1.length <;> simp [h] <;> omega
  have hget : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        p.1[if decide (p.2 < p.1.length) then p.2 else p.1.length]?.getD false)
      (encPair encBits encNat) encBool := by
    have hopt : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          p.1[if decide (p.2 < p.1.length) then p.2 else p.1.length]?)
        (encPair encBits encNat) (encOption encBool) :=
      ComputableInPolyTime.getElem? (fst encBits encNat) hidxU
    exact (ComputableInPolyTime.optionGetD encBool).comp (hopt.prod (const false))
  exact hget.of_enc_eq fun p => by
    by_cases h : p.2 < p.1.length
    · simp [h, List.getD_eq_getElem?_getD]
    · simp [h, List.getD_eq_getElem?_getD]

private theorem computableInPolyTime_cliqueMatrixRows :
    ComputableInPolyTime (fun p : ℕ × List Bool => cliqueMatrixRows p.1 p.2)
      (encPair encUnary encBits) (encList (encList encNat)) := by
  unfold cliqueMatrixRows
  let encIn := encPair encUnary encBits
  have hnU : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary := fst _ _
  have hnB : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encNat :=
    unary_to_binary.comp hnU
  have hnnU : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 * p.1) encIn encUnary :=
    unary_mul.comp (hnU.prod hnU)
  have hmapBin : ComputableInPolyTime (List.map (id : ℕ → ℕ)) (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map unary_to_binary
  have hrangeNN : ComputableInPolyTime (fun p : ℕ × List Bool => List.range (p.1 * p.1))
      encIn (encList encNat) :=
    (hmapBin.comp (ComputableInPolyTime.range.comp hnnU)).of_enc_eq fun _ => by simp
  have hrowsAll : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (p.1 * p.1)).map fun i =>
          (List.range p.1).filter fun v => p.2.getD (i * p.1 + v) false)
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hrangeNN ?_
    let encQ := encPair encIn encNat
    have hrangeN : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => List.range q.1.1)
        encQ (encList encNat) :=
      (hmapBin.comp (ComputableInPolyTime.range.comp (hnU.comp (fst _ _)))).of_enc_eq
        fun _ => by simp
    refine ComputableInPolyTime.filterWithInput hrangeN ?_
    let encR := encPair encQ encNat
    have hwR : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.1.2)
        encR encBits := by fun_prop
    have hiR : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.2)
        encR encNat := by fun_prop
    have hvR : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.2)
        encR encNat := by fun_prop
    have hnR : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.1.1)
        encR encNat := hnB.comp ((fst _ _).comp (fst _ _))
    have hidx := bin_add_np.comp ((binary_mul.comp (hiR.prod hnR)).prod hvR)
    exact computableInPolyTime_getD_bool_bin.comp (hwR.prod hidx)
  refine ComputableInPolyTime.filterWithInput hrowsAll ?_
  have hlenR : ComputableInPolyTime (fun q : (ℕ × List Bool) × List ℕ => q.2.length)
      (encPair encIn (encList encNat)) encNat :=
    unary_to_binary.comp ((ComputableInPolyTime.length (enc := encNat)).comp (snd _ _))
  exact (bool_not.comp (bin_eq_np.comp (hlenR.prod (const 0)))).of_enc_eq fun q => by
    cases h : q.2 <;> simp [h]

private abbrev UVIn := (Graph × ℕ) × List Bool
private abbrev encUVIn := encPair encGraphParam encBits

private def uvG (x : UVIn) : Graph := normalizeGraph x.1.1
private def uvN (x : UVIn) : ℕ := (uvG x).vertices.length
private def uvRows (x : UVIn) : List (List ℕ) := cliqueMatrixRows (uvN x) x.2
private def uvS (x : UVIn) : ℕ := ((uvRows x).headD []).length

private theorem cpt_uvG : ComputableInPolyTime uvG encUVIn encGraph :=
  computableInPolyTime_normalizeGraph.comp ((fst _ _).comp (fst _ _))

private theorem cpt_uvN_unary : ComputableInPolyTime uvN encUVIn encUnary := by
  have hV : ComputableInPolyTime (fun x : UVIn => (uvG x).vertices) encUVIn (encList encNat) := by
    have := cpt_uvG
    fun_prop
  exact (ComputableInPolyTime.length (enc := encNat)).comp hV

private theorem cpt_uvN_bin : ComputableInPolyTime uvN encUVIn encNat :=
  unary_to_binary.comp cpt_uvN_unary

private theorem cpt_uvRows : ComputableInPolyTime uvRows encUVIn (encList (encList encNat)) :=
  computableInPolyTime_cliqueMatrixRows.comp (cpt_uvN_unary.prod (snd _ _))

private theorem cpt_uvS : ComputableInPolyTime uvS encUVIn encNat := by
  have hhead : ComputableInPolyTime (fun x : UVIn => (uvRows x).headD []) encUVIn (encList encNat)
    :=
    ((ComputableInPolyTime.optionGetD (encList encNat)).comp
      (((ComputableInPolyTime.head? (enc := encList encNat)).comp cpt_uvRows).prod
        (const []))).of_enc_eq fun x => by cases h : uvRows x <;> simp [h]
  exact unary_to_binary.comp ((ComputableInPolyTime.length (enc := encNat)).comp hhead)

private def uvEdgePred (exclusive : Bool) (s : (UVIn × ℕ) × ℕ) : Bool :=
  !(decide (s.1.2 < s.2) && (uvG s.1.1).adjBool s.1.2 s.2) ||
  if exclusive then
    decide (((uvRows s.1.1).filter fun r => r.contains s.1.2 && r.contains s.2).length = 1)
  else
    (uvRows s.1.1).any fun r => r.contains s.1.2 && r.contains s.2

private theorem cpt_uvEdgePred_rowPred :
    ComputableInPolyTime
      (fun q : ((UVIn × ℕ) × ℕ) × List ℕ => q.2.contains q.1.1.2 && q.2.contains q.1.2)
      (encPair (encPair (encPair encUVIn encNat) encNat) (encList encNat)) encBool := by
  let encS := encPair (encPair encUVIn encNat) encNat
  have hr : ComputableInPolyTime (fun q : ((UVIn × ℕ) × ℕ) × List ℕ => q.2)
      (encPair encS (encList encNat)) (encList encNat) := snd _ _
  have hu : ComputableInPolyTime (fun q : ((UVIn × ℕ) × ℕ) × List ℕ => q.1.1.2)
      (encPair encS (encList encNat)) encNat := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun q : ((UVIn × ℕ) × ℕ) × List ℕ => q.1.2)
      (encPair encS (encList encNat)) encNat := (snd _ _).comp (fst _ _)
  exact bool_and.comp
    ((ComputableInPolyTime.contains hr hu).prod (ComputableInPolyTime.contains hr hv))

private theorem cpt_uvEdgePred_nedge :
    ComputableInPolyTime
      (fun s : (UVIn × ℕ) × ℕ => !(decide (s.1.2 < s.2) && (uvG s.1.1).adjBool s.1.2 s.2))
      (encPair (encPair encUVIn encNat) encNat) encBool := by
  let encS := encPair (encPair encUVIn encNat) encNat
  have hG : ComputableInPolyTime (fun s : (UVIn × ℕ) × ℕ => uvG s.1.1) encS encGraph :=
    cpt_uvG.comp ((fst _ _).comp (fst _ _))
  have hu : ComputableInPolyTime (fun s : (UVIn × ℕ) × ℕ => s.1.2) encS encNat :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun s : (UVIn × ℕ) × ℕ => s.2) encS encNat := snd _ _
  exact bool_not.comp (bool_and.comp
    ((bin_lt_np.comp (hu.prod hv)).prod (Graph.computableInPolyTime_adjBool_comp hG hu hv)))

private theorem cpt_uvEdgePred (exclusive : Bool) :
    ComputableInPolyTime (uvEdgePred exclusive)
      (encPair (encPair encUVIn encNat) encNat) encBool := by
  let encS := encPair (encPair encUVIn encNat) encNat
  have hrows : ComputableInPolyTime (fun s : (UVIn × ℕ) × ℕ => uvRows s.1.1)
      encS (encList (encList encNat)) := cpt_uvRows.comp ((fst _ _).comp (fst _ _))
  cases exclusive
  · have hany : ComputableInPolyTime
        (fun s : (UVIn × ℕ) × ℕ => (uvRows s.1.1).any fun r => r.contains s.1.2 && r.contains s.2)
        encS encBool := ComputableInPolyTime.anyWithInput hrows cpt_uvEdgePred_rowPred
    exact (bool_or.comp (cpt_uvEdgePred_nedge.prod hany)).of_enc_eq fun s => by
      simp only [uvEdgePred, Bool.false_eq_true, ↓reduceIte]; rfl
  · have hfilt : ComputableInPolyTime
        (fun s : (UVIn × ℕ) × ℕ =>
          (uvRows s.1.1).filter fun r => r.contains s.1.2 && r.contains s.2)
        encS (encList (encList encNat)) :=
      ComputableInPolyTime.filterWithInput hrows cpt_uvEdgePred_rowPred
    have hcnt :=
      unary_to_binary.comp ((ComputableInPolyTime.length (enc := encList encNat)).comp hfilt)
    have hrhs := bin_eq_np.comp (hcnt.prod (const (1 : ℕ)))
    exact (bool_or.comp (cpt_uvEdgePred_nedge.prod hrhs)).of_enc_eq fun s => by
      simp only [uvEdgePred, ↓reduceIte]; rfl

private def uvEdgeCheck (exclusive : Bool) (x : UVIn) : Bool :=
  (List.range (uvN x)).all fun u => (List.range (uvN x)).all fun v => uvEdgePred exclusive ((x, u),
    v)

private theorem cpt_uvEdgeCheck (exclusive : Bool) :
    ComputableInPolyTime (uvEdgeCheck exclusive) encUVIn encBool := by
  have hmapBin : ComputableInPolyTime (List.map (id : ℕ → ℕ)) (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map unary_to_binary
  have hrange : ComputableInPolyTime (fun x : UVIn => List.range (uvN x)) encUVIn (encList encNat)
    :=
    (hmapBin.comp (ComputableInPolyTime.range.comp cpt_uvN_unary)).of_enc_eq fun _ => by simp
  refine allWithInput hrange ?_
  refine allWithInput (hrange.comp (fst _ _)) ?_
  exact cpt_uvEdgePred exclusive

private def uvCliqCheck (x : UVIn) : Bool :=
  (uvRows x).all fun r => r.all fun u => r.all fun v => decide (u = v) || (uvG x).adjBool u v

private theorem cpt_uvCliqCheck : ComputableInPolyTime uvCliqCheck encUVIn encBool := by
  refine allWithInput cpt_uvRows ?_
  refine allWithInput (snd encUVIn (encList encNat)) ?_
  refine allWithInput ((snd encUVIn (encList encNat)).comp (fst _ _)) ?_
  let encT := encPair (encPair (encPair encUVIn (encList encNat)) encNat) encNat
  have hGT : ComputableInPolyTime (fun t : ((UVIn × List ℕ) × ℕ) × ℕ => uvG t.1.1.1)
      encT encGraph := cpt_uvG.comp (((fst _ _).comp (fst _ _)).comp (fst _ _))
  have huT : ComputableInPolyTime (fun t : ((UVIn × List ℕ) × ℕ) × ℕ => t.1.2)
      encT encNat := (snd _ _).comp (fst _ _)
  have hvT : ComputableInPolyTime (fun t : ((UVIn × List ℕ) × ℕ) × ℕ => t.2)
      encT encNat := snd _ _
  exact bool_or.comp ((bin_eq_np.comp (huT.prod hvT)).prod
    (Graph.computableInPolyTime_adjBool_comp hGT huT hvT))

private def uvAllLen (x : UVIn) : Bool :=
  (uvRows x).all fun r => decide (r.length = uvS x)

private theorem cpt_uvAllLen : ComputableInPolyTime uvAllLen encUVIn encBool := by
  refine allWithInput cpt_uvRows ?_
  have hrLen := unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encNat)).comp (snd encUVIn (encList encNat)))
  exact bin_eq_np.comp (hrLen.prod (cpt_uvS.comp (fst _ _)))

private def uvCostCheck (x : UVIn) : Bool :=
  decide ((uvRows x).length * uvS x ≤ uvN x + x.1.2)

private theorem cpt_uvCostCheck : ComputableInPolyTime uvCostCheck encUVIn encBool := by
  have hk : ComputableInPolyTime (fun x : UVIn => x.1.2) encUVIn encNat := (snd _ _).comp (fst _ _)
  have hlen : ComputableInPolyTime (fun x : UVIn => (uvRows x).length) encUVIn encNat :=
    unary_to_binary.comp ((ComputableInPolyTime.length (enc := encList encNat)).comp cpt_uvRows)
  exact bin_le_np.comp
    ((binary_mul.comp (hlen.prod cpt_uvS)).prod (bin_add_np.comp (cpt_uvN_bin.prod hk)))

private def uvMetaCheck (x : UVIn) : Bool :=
  !(uvRows x).isEmpty && decide (2 ≤ uvS x) && uvAllLen x && uvCostCheck x

private theorem cpt_uvMetaCheck : ComputableInPolyTime uvMetaCheck encUVIn encBool := by
  have hlen : ComputableInPolyTime (fun x : UVIn => (uvRows x).length) encUVIn encNat :=
    unary_to_binary.comp ((ComputableInPolyTime.length (enc := encList encNat)).comp cpt_uvRows)
  have hne : ComputableInPolyTime (fun x : UVIn => !(uvRows x).isEmpty) encUVIn encBool :=
    (bool_not.comp (bin_eq_np.comp (hlen.prod (const 0)))).of_enc_eq fun x => by
      cases h : uvRows x <;> simp [h]
  have hs2 : ComputableInPolyTime (fun x : UVIn => decide (2 ≤ uvS x)) encUVIn encBool :=
    bin_le_np.comp ((const 2).prod cpt_uvS)
  have h1 : ComputableInPolyTime (fun x : UVIn => !(uvRows x).isEmpty && decide (2 ≤ uvS x))
      encUVIn encBool := bool_and.comp (hne.prod hs2)
  have h2 : ComputableInPolyTime
      (fun x : UVIn => (!(uvRows x).isEmpty && decide (2 ≤ uvS x)) && uvAllLen x)
      encUVIn encBool := bool_and.comp (h1.prod cpt_uvAllLen)
  exact (bool_and.comp (h2.prod cpt_uvCostCheck)).of_enc_eq fun _ => rfl

private theorem bool_perm6 (a b c d e f : Bool) :
    (a && b && c && d && e && f) = ((a && b && c && f) && (d && e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem ucvsVerifier_eq (exclusive : Bool) (x : UVIn) :
    ucvsVerifier exclusive x =
      if decide (uvN x = 0) || isEdgelessBool (uvG x) then true
      else if hasIsolatedBool (uvG x) then false
      else uvMetaCheck x && (uvCliqCheck x && uvEdgeCheck exclusive x) := by
  change (if decide (uvN x = 0) || isEdgelessBool (uvG x) then true
    else if hasIsolatedBool (uvG x) then false
    else !(uvRows x).isEmpty && decide (2 ≤ uvS x) && uvAllLen x &&
      uvCliqCheck x && uvEdgeCheck exclusive x && uvCostCheck x) = _
  by_cases h1 : (decide (uvN x = 0) || isEdgelessBool (uvG x)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : hasIsolatedBool (uvG x) = true
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, uvMetaCheck]
      exact bool_perm6 _ _ _ _ _ _

@[fun_prop]
theorem computableInPolyTime_ucvsVerifier (exclusive : Bool) :
    ComputableInPolyTime (ucvsVerifier exclusive) (encPair encGraphParam encBits) encBool := by
  have hn0 : ComputableInPolyTime (fun x : UVIn => decide (uvN x = 0)) encUVIn encBool :=
    bin_eq_np.comp (cpt_uvN_bin.prod (const 0))
  have hedg : ComputableInPolyTime (fun x : UVIn => isEdgelessBool (uvG x)) encUVIn encBool :=
    computableInPolyTime_isEdgelessBool.comp cpt_uvG
  have hiso : ComputableInPolyTime (fun x : UVIn => hasIsolatedBool (uvG x)) encUVIn encBool :=
    computableInPolyTime_hasIsolatedBool.comp cpt_uvG
  have hcond : ComputableInPolyTime
      (fun x : UVIn => decide (uvN x = 0) || isEdgelessBool (uvG x)) encUVIn encBool :=
    bool_or.comp (hn0.prod hedg)
  have hce : ComputableInPolyTime (fun x : UVIn => uvCliqCheck x && uvEdgeCheck exclusive x)
      encUVIn encBool := bool_and.comp (cpt_uvCliqCheck.prod (cpt_uvEdgeCheck exclusive))
  have hbody : ComputableInPolyTime
      (fun x : UVIn => uvMetaCheck x && (uvCliqCheck x && uvEdgeCheck exclusive x))
      encUVIn encBool := bool_and.comp (cpt_uvMetaCheck.prod hce)
  have hinner : ComputableInPolyTime
      (fun x : UVIn => if hasIsolatedBool (uvG x) then false
        else uvMetaCheck x && (uvCliqCheck x && uvEdgeCheck exclusive x))
      encUVIn encBool := ComputableInPolyTime.ite hiso (const false) hbody
  have hfull : ComputableInPolyTime
      (fun x : UVIn => if decide (uvN x = 0) || isEdgelessBool (uvG x) then true
        else if hasIsolatedBool (uvG x) then false
        else uvMetaCheck x && (uvCliqCheck x && uvEdgeCheck exclusive x))
      encUVIn encBool := ComputableInPolyTime.ite hcond (const true) hinner
  exact hfull.of_enc_eq fun x => congrArg encBool (ucvsVerifier_eq exclusive x)

private theorem normalizeGraph_vertices_le_encGraphParam (x : Graph × ℕ) :
    (normalizeGraph x.1).vertices.length ≤ (encGraphParam x).length := by
  have h1 : (normalizeGraph x.1).vertices.length ≤ x.1.vertices.length := by
    rw [normalizeGraph_vertices, List.length_range, Graph.length_distinctVertices]
    exact List.toFinset_card_le _
  have h2 : x.1.vertices.length ≤ (encGraph x.1).length := by
    have hv := length_le_length_encList encNat x.1.vertices
    have hp := length_le_encPair_left (encList encNat) (encList (encPair encNat encNat))
      (x.1.vertices, x.1.edges)
    rw [encGraph_apply]
    exact hv.trans hp
  have h3 : (encGraph x.1).length ≤ (encGraphParam x).length :=
    length_le_encPair_left encGraph encNat x
  exact h1.trans (h2.trans h3)

/-- Any Sigma `d`-clique cover of a finite graph can be trimmed to an irredundant sub-cover of
at most `|V| * |V|` cliques without increasing `cliqueFamilyCost`. -/
private theorem exists_small_sigmaUniformCliqueCover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} {C : Finset (Finset V)}
    (hC : IsSigmaUniformCliqueCover G d C) :
    ∃ C' : Finset (Finset V), C' ⊆ C ∧ IsSigmaUniformCliqueCover G d C' ∧
      cliqueFamilyCost C' ≤ cliqueFamilyCost C ∧ C'.card ≤ Fintype.card V * Fintype.card V := by
  classical
  have hrec : ∀ m : ℕ, ∀ D : Finset (Finset V), D.card ≤ m →
      IsSigmaUniformCliqueCover G d D →
      ∃ D' : Finset (Finset V), D' ⊆ D ∧ IsSigmaUniformCliqueCover G d D' ∧
        ∀ Q ∈ D', ∃ u v : V, G.Adj u v ∧ u ∈ Q ∧ v ∈ Q ∧
          ∀ Q' ∈ D', Q' ≠ Q → ¬ (u ∈ Q' ∧ v ∈ Q') := by
    intro m
    induction m with
    | zero =>
      intro D hDm hD
      have hDe : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hDm)
      subst hDe
      exact ⟨∅, Finset.Subset.refl _, hD, by simp⟩
    | succ m ih =>
      intro D hDm hD
      by_cases hirr : ∀ Q ∈ D, ∃ u v : V, G.Adj u v ∧ u ∈ Q ∧ v ∈ Q ∧
          ∀ Q' ∈ D, Q' ≠ Q → ¬ (u ∈ Q' ∧ v ∈ Q')
      · exact ⟨D, Finset.Subset.refl _, hD, hirr⟩
      · push Not at hirr
        obtain ⟨Q₀, hQ₀D, hred⟩ := hirr
        have hD' : IsSigmaUniformCliqueCover G d (D.erase Q₀) := by
          refine ⟨fun Q hQ => hD.isNClique Q (Finset.mem_of_mem_erase hQ), fun u v huv => ?_⟩
          obtain ⟨Q, hQD, huQ, hvQ⟩ := hD.covers_edges u v huv
          by_cases hQQ₀ : Q = Q₀
          · subst hQQ₀
            obtain ⟨Q', hQ'D, hQ'ne, huQ', hvQ'⟩ := hred u v huv huQ hvQ
            exact ⟨Q', Finset.mem_erase.mpr ⟨hQ'ne, hQ'D⟩, huQ', hvQ'⟩
          · exact ⟨Q, Finset.mem_erase.mpr ⟨hQQ₀, hQD⟩, huQ, hvQ⟩
        have hcard' : (D.erase Q₀).card ≤ m := by
          rw [Finset.card_erase_of_mem hQ₀D]; omega
        obtain ⟨D', hsub, hcov', hirr'⟩ := ih (D.erase Q₀) hcard' hD'
        exact ⟨D', hsub.trans (Finset.erase_subset Q₀ D), hcov', hirr'⟩
  obtain ⟨C', hsub, hcov', hirr'⟩ := hrec C.card C le_rfl hC
  have hcost : cliqueFamilyCost C' ≤ cliqueFamilyCost C := by
    simp_rw [cliqueFamilyCost_def, cliqueFreq_def]
    refine Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right ?_ 1
    exact Finset.card_le_card fun Q hQ => by
      simp only [Finset.mem_filter] at hQ ⊢
      exact ⟨hsub hQ.1, hQ.2⟩
  have hcard : C'.card ≤ Fintype.card V * Fintype.card V := by
    let f : {Q // Q ∈ C'} → V × V := fun ⟨Q, hQ⟩ =>
      let hu := Classical.choose (hirr' Q hQ)
      let hv := Classical.choose (Classical.choose_spec (hirr' Q hQ))
      (hu, hv)
    have hf_inj : Function.Injective f := by
      intro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hfeq
      have h1 := Classical.choose_spec (Classical.choose_spec (hirr' Q₁ hQ₁))
      have h2 := Classical.choose_spec (Classical.choose_spec (hirr' Q₂ hQ₂))
      by_contra hne
      have hQne : Q₂ ≠ Q₁ := fun h => hne (Subtype.ext h.symm)
      have hpair : f ⟨Q₁, hQ₁⟩ = f ⟨Q₂, hQ₂⟩ := hfeq
      simp only [f, Prod.mk.injEq] at hpair
      exact h1.2.2.2 Q₂ hQ₂ hQne ⟨hpair.1 ▸ h2.2.1, hpair.2 ▸ h2.2.2.1⟩
    have hle := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_coe, Fintype.card_prod] using hle
  exact ⟨C', hsub, hcov', hcost, hcard⟩

/-- Any `K_d`-edge partition with `d ≥ 2` has at most `|V| * |V|` cliques. -/
private theorem kdEdgePartition_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} {P : Finset (Finset V)} (hd : 2 ≤ d)
    (hP : IsKdEdgePartition G d P) :
    P.card ≤ Fintype.card V * Fintype.card V := by
  classical
  have hpair : ∀ Q ∈ P, ∃ u v : V, u ≠ v ∧ u ∈ Q ∧ v ∈ Q := by
    intro Q hQ
    have h2 : 1 < Q.card := by rw [(hP.isNClique Q hQ).2]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    exact ⟨u, v, huv, hu, hv⟩
  let f : {Q // Q ∈ P} → V × V := fun ⟨Q, hQ⟩ =>
    let hu := Classical.choose (hpair Q hQ)
    let hv := Classical.choose (Classical.choose_spec (hpair Q hQ))
    (hu, hv)
  have hf_inj : Function.Injective f := by
    intro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hfeq
    have h1 := Classical.choose_spec (Classical.choose_spec (hpair Q₁ hQ₁))
    have h2 := Classical.choose_spec (Classical.choose_spec (hpair Q₂ hQ₂))
    by_contra hne
    have hQne : Q₁ ≠ Q₂ := fun h => hne (Subtype.ext h)
    simp only [f, Prod.mk.injEq] at hfeq
    have hsub : ({Classical.choose (hpair Q₁ hQ₁),
        Classical.choose (Classical.choose_spec (hpair Q₁ hQ₁))} : Finset V) ⊆ Q₁ ∩ Q₂ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.2.1, hfeq.1 ▸ h2.2.1⟩
      · exact Finset.mem_inter.mpr ⟨h1.2.2, hfeq.2 ▸ h2.2.2⟩
    have h2le : 2 ≤ (Q₁ ∩ Q₂).card := by
      calc 2 = ({Classical.choose (hpair Q₁ hQ₁),
              Classical.choose (Classical.choose_spec (hpair Q₁ hQ₁))} : Finset V).card :=
            (Finset.card_pair h1.1).symm
        _ ≤ (Q₁ ∩ Q₂).card := Finset.card_le_card hsub
    have hle1 := hP.edge_disjoint Q₁ hQ₁ Q₂ hQ₂ hQne
    omega
  have hle := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_coe, Fintype.card_prod] using hle

private theorem cliqueMatrixRows_append_replicate (n : ℕ) (u : List Bool) (t : ℕ)
    (hu : u.length = n * n * n) :
    cliqueMatrixRows n (u ++ List.replicate t false) = cliqueMatrixRows n u := by
  unfold cliqueMatrixRows
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  refine List.filter_congr fun v hv => ?_
  rw [List.mem_range] at hv
  have hlt : i * n + v < u.length := by
    rw [hu]
    calc i * n + v < i * n + n := Nat.add_lt_add_left hv _
      _ = (i + 1) * n := by ring
      _ ≤ (n * n) * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem ucvsVerifier_isVerifier (exclusive : Bool) :
    IsVerifier encGraphParam (Polynomial.X ^ 3) (ucvsVerifier exclusive)
      (if exclusive then UCEVS else UCIVS) := by
  classical
  refine IsVerifier.of_padding ?_ ?_
  · intro x w _ hV
    dsimp only [ucvsVerifier] at hV
    set G := normalizeGraph x.1
    set k := x.2
    set n := G.vertices.length
    have hiso_norm : G.induced ≃g x.1.induced := normalizeGraphIso x.1
    have hverts_eq : G.vertices = List.range n := by
      simp [G, n, normalizeGraph_def]
    have hmem_range : ∀ v : ℕ, v ∈ G.vertices ↔ v < n := by
      intro v; rw [hverts_eq, List.mem_range]
    have hmem_iff : (x ∈ if exclusive then UCEVS else UCIVS) ↔
        if exclusive then HasExclusiveSplitSeqTo G.induced k IsUniformClusterGraph
        else HasInclusiveSplitSeqTo G.induced k IsUniformClusterGraph := by
      cases exclusive
      · exact ⟨fun h => hasInclusiveSplitSeq_of_iso hiso_norm.symm h,
          fun h => hasInclusiveSplitSeq_of_iso hiso_norm h⟩
      · exact ⟨fun h => hasExclusiveSplitSeq_of_iso hiso_norm.symm h,
          fun h => hasExclusiveSplitSeq_of_iso hiso_norm h⟩
    rw [hmem_iff]
    by_cases hbase : decide (n = 0) || isEdgelessBool G
    · rw [hbase] at hV
      have hedg : ∀ a b : {v // v ∈ G.vertices}, ¬ G.induced.Adj a b := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbase
        rcases hbase with hn0 | he
        · intro ⟨a, ha⟩
          rw [hmem_range] at ha; omega
        · exact (isEdgelessBool_eq_true_iff G).mp he
      have hU : IsUniformClusterGraph G.induced := by
        refine ⟨1, ?_, ?_⟩
        · rw [isClusterGraph_iff_adj_trans]
          intro a b c _ hab _; exact absurd hab (hedg a b)
        · intro comp
          obtain ⟨u, rfl⟩ := comp.exists_rep
          have hsupp : (G.induced.connectedComponentMk u).supp = {u} := by
            ext z
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
            constructor
            · intro hr
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hr.symm
              cases p with
              | nil => rfl
              | @cons _ w _ hadj _ => exact absurd hadj (hedg u w)
            · rintro rfl; rfl
          rw [← @Nat.card_eq_fintype_card]
          change Nat.card (G.induced.connectedComponentMk u).supp = 1
          rw [hsupp]; simp
      cases exclusive
      · exact HasInclusiveSplitSeqTo.mono (Nat.zero_le k) hU
      · exact HasExclusiveSplitSeqTo.mono (Nat.zero_le k) hU
    · rw [Bool.not_eq_true] at hbase
      rw [hbase] at hV
      simp only [Bool.false_eq_true, ↓reduceIte] at hV
      by_cases hiso : hasIsolatedBool G
      · rw [hiso] at hV
        simp at hV
      · rw [Bool.not_eq_true] at hiso
        rw [hiso] at hV
        simp only [Bool.false_eq_true, ↓reduceIte] at hV
        have hnoIso : ∀ v : {u // u ∈ G.vertices}, ∃ u, G.induced.Adj v u := by
          have hnot : ¬ (∃ v : {u // u ∈ G.vertices}, ∀ u, ¬ G.induced.Adj v u) := by
            intro h
            have ht := (hasIsolatedBool_eq_true_iff G).mpr h
            rw [hiso] at ht; exact absurd ht (by decide)
          push Not at hnot; exact hnot
        set rows := cliqueMatrixRows n w
        set s := (rows.headD []).length
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
          Bool.or_eq_true] at hV
        obtain ⟨⟨⟨⟨⟨hne, hs2⟩, hlenEq⟩, hcliq⟩, hedges⟩, hcost⟩ := hV
        have hrows_sub : ∀ r ∈ rows, ∀ v ∈ r, v < n := by
          intro r hr v hv
          simp only [rows, cliqueMatrixRows, List.mem_filter, List.mem_map, List.mem_range] at hr
          obtain ⟨⟨i, _, rfl⟩, _⟩ := hr
          exact (List.mem_range.mp (List.mem_filter.mp hv).1)
        have hrows_nodup : ∀ r ∈ rows, r.Nodup := by
          intro r hr
          simp only [rows, cliqueMatrixRows, List.mem_filter, List.mem_map, List.mem_range] at hr
          obtain ⟨⟨i, _, rfl⟩, _⟩ := hr
          exact List.nodup_range.filter _
        let toF : List ℕ → Finset {v // v ∈ G.vertices} := fun r =>
          (r.attach.filterMap fun ⟨v, _⟩ =>
            if hv : v ∈ G.vertices then some ⟨v, hv⟩ else none).toFinset
        have hmem_toF : ∀ r ∈ rows, ∀ v : {u // u ∈ G.vertices}, v ∈ toF r ↔ v.1 ∈ r := by
          intro r hr ⟨v, hv⟩
          simp only [toF, List.mem_toFinset, List.mem_filterMap, List.mem_attach, true_and,
            Subtype.exists]
          constructor
          · rintro ⟨a, ha, hsome⟩
            by_cases hav : a ∈ G.vertices
            · simp only [hav, dite_true, Option.some.injEq, Subtype.mk.injEq] at hsome
              exact hsome ▸ ha
            · simp [hav] at hsome
          · intro hvr
            exact ⟨v, hvr, by simp [hv]⟩
        have hcard_toF : ∀ r ∈ rows, (toF r).card = r.length := by
          intro r hr
          have hsub : ∀ v ∈ r, v ∈ G.vertices :=
            fun v hv => (hmem_range v).mpr (hrows_sub r hr v hv)
          refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_) (fun _ _ _ _ h => Subtype.ext h)
            ?_ |> Eq.trans <| List.toFinset_card_of_nodup (hrows_nodup r hr)
          · rw [List.mem_toFinset]; exact (hmem_toF r hr a).mp ha
          · intro v hv
            rw [List.mem_toFinset] at hv
            exact ⟨⟨v, hsub v hv⟩, (hmem_toF r hr ⟨v, hsub v hv⟩).mpr hv, rfl⟩
        let P : Finset (Finset {v // v ∈ G.vertices}) := (rows.map toF).toFinset
        have hP_card_le : P.card ≤ rows.length := by
          calc P.card ≤ (rows.map toF).length := List.toFinset_card_le _
            _ = rows.length := List.length_map _
        have hP_nclique : ∀ Q ∈ P, G.induced.IsNClique s Q := by
          intro Q hQ
          simp only [P, List.mem_toFinset, List.mem_map] at hQ
          obtain ⟨r, hr, rfl⟩ := hQ
          refine ⟨?_, by rw [hcard_toF r hr, hlenEq r hr]⟩
          intro a ha b hb hab
          have ha' := (hmem_toF r hr a).mp ha
          have hb' := (hmem_toF r hr b).mp hb
          have hrc := hcliq r hr a.1 ha' b.1 hb'
          rcases hrc with heq | hadj
          · exact absurd (Subtype.ext heq) hab
          · exact (Graph.adjBool_eq_true_iff G a.1 b.1).mp hadj
        have hGcard : Fintype.card {v // v ∈ G.vertices} = n := by
          have hnd : G.vertices.Nodup := by rw [hverts_eq]; exact List.nodup_range
          rw [Fintype.card_of_subtype G.vertices.toFinset (by simp),
            List.toFinset_card_of_nodup hnd]
        have hadj_to_lt : ∀ a b : {v // v ∈ G.vertices}, G.induced.Adj a b →
            (a.1 < b.1 ∧ G.adjBool a.1 b.1 = true) ∨
            (b.1 < a.1 ∧ G.adjBool b.1 a.1 = true) := by
          intro a b hab
          have hne_ab : a.1 ≠ b.1 := fun h => hab.ne (Subtype.ext h)
          rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
          · exact Or.inl ⟨hlt, (Graph.adjBool_eq_true_iff G a.1 b.1).mpr hab⟩
          · exact Or.inr ⟨hgt, (Graph.adjBool_eq_true_iff G b.1 a.1).mpr hab.symm⟩
        cases exclusive
        · simp only [Bool.false_eq_true, ↓reduceIte] at hedges ⊢
          rw [ucivs_iff_sigmaUniformCliqueCover_cost hnoIso]
          have hcov : ∀ a b : {v // v ∈ G.vertices}, G.induced.Adj a b →
              ∃ Q ∈ P, a ∈ Q ∧ b ∈ Q := by
            intro a b hab
            rcases hadj_to_lt a b hab with ⟨hlt, hadj⟩ | ⟨hlt, hadj⟩
            · have he := hedges a.1 (List.mem_range.mpr ((hmem_range a.1).mp a.2))
                b.1 (List.mem_range.mpr ((hmem_range b.1).mp b.2))
              simp only [hlt, hadj, decide_true, Bool.and_self, Bool.true_eq_false, false_or,
                List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at he
              obtain ⟨r, hr, ha', hb'⟩ := he
              exact ⟨toF r, List.mem_toFinset.mpr (List.mem_map_of_mem hr),
                (hmem_toF r hr a).mpr ha', (hmem_toF r hr b).mpr hb'⟩
            · have he := hedges b.1 (List.mem_range.mpr ((hmem_range b.1).mp b.2))
                a.1 (List.mem_range.mpr ((hmem_range a.1).mp a.2))
              simp only [hlt, hadj, decide_true, Bool.and_self, Bool.true_eq_false, false_or,
                List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at he
              obtain ⟨r, hr, hb', ha'⟩ := he
              exact ⟨toF r, List.mem_toFinset.mpr (List.mem_map_of_mem hr),
                (hmem_toF r hr a).mpr ha', (hmem_toF r hr b).mpr hb'⟩
          refine ⟨s, P, ⟨hP_nclique, hcov⟩, ?_⟩
          have hfreq1 : ∀ v : {u // u ∈ G.vertices}, 1 ≤ cliqueFreq P v := by
            intro v
            obtain ⟨u, hvu⟩ := hnoIso v
            obtain ⟨Q, hQP, hvQ, _⟩ := hcov v u hvu
            exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQP, hvQ⟩⟩
          have hwt : cliqueFamilyWeight P = P.card * s := by
            rw [cliqueFamilyWeight_eq_sum_card]
            calc ∑ Q ∈ P, Q.card = ∑ _Q ∈ P, s :=
              Finset.sum_congr rfl fun Q hQ => (hP_nclique Q hQ).2
              _ = P.card * s := by simp
          have hrel := cliqueFamilyCost_add_card_eq_weight hfreq1
          rw [hwt, hGcard] at hrel
          have hmul : P.card * s ≤ rows.length * s := Nat.mul_le_mul_right s hP_card_le
          omega
        · simp only [↓reduceIte] at hedges ⊢
          rw [ucevs_iff_weightedKdEdgePartition hnoIso]
          have hcov : ∀ a b : {v // v ∈ G.vertices}, G.induced.Adj a b →
              ∃ Q ∈ P, a ∈ Q ∧ b ∈ Q := by
            intro a b hab
            rcases hadj_to_lt a b hab with ⟨hlt, hadj⟩ | ⟨hlt, hadj⟩
            · have he := hedges a.1 (List.mem_range.mpr ((hmem_range a.1).mp a.2))
                b.1 (List.mem_range.mpr ((hmem_range b.1).mp b.2))
              simp only [hlt, hadj, decide_true, Bool.and_self, Bool.true_eq_false, false_or,
                decide_eq_true_eq] at he
              have hpos : 0 < (rows.filter fun r => r.contains a.1 && r.contains b.1).length := by
                omega
              obtain ⟨r, hr'⟩ := List.exists_mem_of_length_pos hpos
              simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hr'
              exact ⟨toF r, List.mem_toFinset.mpr (List.mem_map_of_mem hr'.1),
                (hmem_toF r hr'.1 a).mpr hr'.2.1, (hmem_toF r hr'.1 b).mpr hr'.2.2⟩
            · have he := hedges b.1 (List.mem_range.mpr ((hmem_range b.1).mp b.2))
                a.1 (List.mem_range.mpr ((hmem_range a.1).mp a.2))
              simp only [hlt, hadj, decide_true, Bool.and_self, Bool.true_eq_false, false_or,
                decide_eq_true_eq] at he
              have hpos : 0 < (rows.filter fun r => r.contains b.1 && r.contains a.1).length := by
                omega
              obtain ⟨r, hr'⟩ := List.exists_mem_of_length_pos hpos
              simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hr'
              exact ⟨toF r, List.mem_toFinset.mpr (List.mem_map_of_mem hr'.1),
                (hmem_toF r hr'.1 a).mpr hr'.2.2, (hmem_toF r hr'.1 b).mpr hr'.2.1⟩
          have hdisj : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1 := by
            intro Q₁ hQ₁ Q₂ hQ₂ hQne
            by_contra hgt
            push Not at hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
            rw [Finset.mem_inter] at ha hb
            have hadj : G.induced.Adj a b := (hP_nclique Q₁ hQ₁).1 ha.1 hb.1 hab
            simp only [P, List.mem_toFinset, List.mem_map] at hQ₁ hQ₂
            obtain ⟨r₁, hr₁, rfl⟩ := hQ₁
            obtain ⟨r₂, hr₂, rfl⟩ := hQ₂
            have hrne : r₁ ≠ r₂ := fun h => hQne (congrArg toF h)
            have ha1 := (hmem_toF r₁ hr₁ a).mp ha.1
            have hb1 := (hmem_toF r₁ hr₁ b).mp hb.1
            have ha2 := (hmem_toF r₂ hr₂ a).mp ha.2
            have hb2 := (hmem_toF r₂ hr₂ b).mp hb.2
            have hcnt2 : ∀ u v : {z // z ∈ G.vertices}, u.1 < v.1 → G.adjBool u.1 v.1 = true →
                u.1 ∈ r₁ → v.1 ∈ r₁ → u.1 ∈ r₂ → v.1 ∈ r₂ → False := by
              intro u v hlt hba hu1 hv1 hu2 hv2
              have he := hedges u.1 (List.mem_range.mpr ((hmem_range u.1).mp u.2))
                v.1 (List.mem_range.mpr ((hmem_range v.1).mp v.2))
              simp only [hlt, hba, decide_true, Bool.and_self, Bool.true_eq_false, false_or] at he
              set fl := rows.filter fun r => r.contains u.1 && r.contains v.1
              have h1 : r₁ ∈ fl := List.mem_filter.mpr ⟨hr₁, by simp [hu1, hv1]⟩
              have h2 : r₂ ∈ fl := List.mem_filter.mpr ⟨hr₂, by simp [hu2, hv2]⟩
              cases hfl : fl with
              | nil => rw [hfl] at h1; simp at h1
              | cons x xs =>
                cases xs with
                | nil =>
                  rw [hfl] at h1 h2
                  simp only [List.mem_singleton] at h1 h2
                  exact hrne (h1.trans h2.symm)
                | cons _ _ =>
                  rw [hfl] at he
                  simp at he
            rcases hadj_to_lt a b hadj with ⟨hlt, hba⟩ | ⟨hlt, hba⟩
            · exact hcnt2 a b hlt hba ha1 hb1 ha2 hb2
            · exact hcnt2 b a hlt hba hb1 ha1 hb2 ha2
          refine ⟨s, P, ⟨hP_nclique, hdisj, hcov⟩, ?_⟩
          have hfreq1 : ∀ v : {u // u ∈ G.vertices}, 1 ≤ cliqueFreq P v := by
            intro v
            obtain ⟨u, hvu⟩ := hnoIso v
            obtain ⟨Q, hQP, hvQ, _⟩ := hcov v u hvu
            exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQP, hvQ⟩⟩
          have hwt : cliqueFamilyWeight P = P.card * s := by
            rw [cliqueFamilyWeight_eq_sum_card]
            calc ∑ Q ∈ P, Q.card = ∑ _Q ∈ P, s :=
              Finset.sum_congr rfl fun Q hQ => (hP_nclique Q hQ).2
              _ = P.card * s := by simp
          have hrel := cliqueFamilyCost_add_card_eq_weight hfreq1
          rw [hwt, hGcard] at hrel
          have hmul : P.card * s ≤ rows.length * s := Nat.mul_le_mul_right s hP_card_le
          omega
  · intro x hx
    set G := normalizeGraph x.1
    set k := x.2
    set n := G.vertices.length
    have hverts_eq : G.vertices = List.range n := by simp [G, n, normalizeGraph_def]
    have hmem_range : ∀ v : ℕ, v ∈ G.vertices ↔ v < n := by
      intro v; rw [hverts_eq, List.mem_range]
    have hGcard : Fintype.card {v // v ∈ G.vertices} = n := by
      have hnd : G.vertices.Nodup := by rw [hverts_eq]; exact List.nodup_range
      rw [Fintype.card_of_subtype G.vertices.toFinset (by simp),
        List.toFinset_card_of_nodup hnd]
    have hlen_bound : n * n * n ≤ (Polynomial.X ^ 3).eval (encGraphParam x).length := by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      have hnL := normalizeGraph_vertices_le_encGraphParam x
      calc n * n * n = n ^ 3 := by ring
        _ ≤ (encGraphParam x).length ^ 3 := Nat.pow_le_pow_left hnL 3
    by_cases hbase : decide (n = 0) || isEdgelessBool G
    · refine ⟨[], by simp, fun t => ?_⟩
      dsimp only [ucvsVerifier]
      change (if decide (n = 0) || isEdgelessBool G then true else _) = true
      rw [hbase]; rfl
    · rw [Bool.not_eq_true] at hbase
      have hn_pos : 0 < n := by
        by_contra h; push Not at h
        have : n = 0 := Nat.le_zero.mp h
        simp [this] at hbase
      have hiso_norm : x.1.induced ≃g G.induced := (normalizeGraphIso x.1).symm
      have hnot_edg : ¬ (∀ a b : {v // v ∈ G.vertices}, ¬ G.induced.Adj a b) := by
        intro h
        have ht := (isEdgelessBool_eq_true_iff G).mpr h
        simp [ht] at hbase
      have hnoIso : ∀ v : {u // u ∈ G.vertices}, ∃ u, G.induced.Adj v u := by
        by_contra h
        push Not at h
        cases exclusive
        · have hx' : HasInclusiveSplitSeqTo G.induced k IsUniformClusterGraph :=
            hasInclusiveSplitSeq_of_iso hiso_norm hx
          exact hnot_edg ((hasInclusiveSplitSeq_isolated_iff h).mp hx')
        · have hx' : HasExclusiveSplitSeqTo G.induced k IsUniformClusterGraph :=
            hasExclusiveSplitSeq_of_iso hiso_norm hx
          exact hnot_edg ((hasExclusiveSplitSeq_isolated_iff h).mp hx')
      have hiso_false : hasIsolatedBool G = false := by
        cases h : hasIsolatedBool G
        · rfl
        · exfalso
          obtain ⟨v, hv⟩ := (hasIsolatedBool_eq_true_iff G).mp h
          obtain ⟨u, hvu⟩ := hnoIso v
          exact hv u hvu
      have : Nonempty {v // v ∈ G.vertices} := ⟨⟨0, (hmem_range 0).mpr hn_pos⟩⟩
      have hexists_fam : ∃ (s : ℕ) (P : Finset (Finset {v // v ∈ G.vertices})),
          2 ≤ s ∧ P.Nonempty ∧ P.card ≤ n * n ∧
          (∀ Q ∈ P, G.induced.IsNClique s Q) ∧
          (∀ a b : {v // v ∈ G.vertices}, G.induced.Adj a b → ∃ Q ∈ P, a ∈ Q ∧ b ∈ Q) ∧
          (exclusive = true → ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1) ∧
          cliqueFamilyCost P ≤ k := by
        cases exclusive
        · have hx' : HasInclusiveSplitSeqTo G.induced k IsUniformClusterGraph :=
            hasInclusiveSplitSeq_of_iso hiso_norm hx
          obtain ⟨s, C, hC, hcost⟩ :=
            (ucivs_iff_sigmaUniformCliqueCover_cost hnoIso).mp hx'
          have hs : 2 ≤ s := cliqueSize_ge_two_of_no_isolated hnoIso hC
          obtain ⟨P, _, hP, hcost', hcard'⟩ := exists_small_sigmaUniformCliqueCover hC
          have hPne : P.Nonempty := by
            obtain ⟨a, b, hab⟩ : ∃ a b, G.induced.Adj a b := by
              by_contra h; push Not at h; exact hnot_edg h
            obtain ⟨Q, hQP, _, _⟩ := hP.covers_edges a b hab
            exact ⟨Q, hQP⟩
          refine ⟨s, P, hs, hPne, ?_, hP.isNClique, hP.covers_edges, by simp,
            hcost'.trans hcost⟩
          rwa [hGcard] at hcard'
        · have hx' : HasExclusiveSplitSeqTo G.induced k IsUniformClusterGraph :=
            hasExclusiveSplitSeq_of_iso hiso_norm hx
          obtain ⟨s, P, hP, hcost⟩ :=
            (ucevs_iff_weightedKdEdgePartition hnoIso).mp hx'
          have hs : 2 ≤ s :=
            cliqueSize_ge_two_of_no_isolated hnoIso hP.toSigmaUniformCliqueCover
          have hPne : P.Nonempty := by
            obtain ⟨a, b, hab⟩ : ∃ a b, G.induced.Adj a b := by
              by_contra h; push Not at h; exact hnot_edg h
            obtain ⟨Q, hQP, _, _⟩ := hP.covers_edges a b hab
            exact ⟨Q, hQP⟩
          have hcard' := kdEdgePartition_card_le hs hP
          rw [hGcard] at hcard'
          exact ⟨s, P, hs, hPne, hcard', hP.isNClique, hP.covers_edges, fun _ => hP.edge_disjoint,
            hcost⟩
      obtain ⟨s, P, hs2, hPne, hPcard, hPncl, hPcov, hPdisj, hPcost⟩ := hexists_fam
      let plist : List (Finset {v // v ∈ G.vertices}) := P.toList
      have hplist_len : plist.length = P.card := Finset.length_toList P
      have hplist_nd : plist.Nodup := Finset.nodup_toList P
      let u : List Bool := (List.range (n * n)).flatMap fun i =>
        (List.range n).map fun v =>
          if hi : i < plist.length then
            if hv : v < n then decide (⟨v, (hmem_range v).mpr hv⟩ ∈ plist[i]'hi) else false
          else false
      have hu_len : u.length = n * n * n := by
        simp only [u, List.length_flatMap, List.length_map, List.length_range, List.map_const',
          List.sum_replicate, smul_eq_mul]
      have hu_getD : ∀ i < n * n, ∀ v (hv : v < n),
          u.getD (i * n + v) false =
            if hi : i < plist.length then
              decide (⟨v, (hmem_range v).mpr hv⟩ ∈ plist[i]'hi)
            else false := by
        intro i hi v hv
        have hlt : i * n + v < u.length := by
          rw [hu_len]
          calc i * n + v < i * n + n := Nat.add_lt_add_left hv _
            _ = (i + 1) * n := by ring
            _ ≤ n * n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hflat : ∀ (m : ℕ) (f : ℕ → List Bool) (hf : ∀ j, (f j).length = n),
            ∀ a (ha : a < m), ∀ b (hb : b < n),
              ((List.range m).flatMap f)[a * n + b]'(by
                rw [List.length_flatMap]
                have : ((List.range m).map fun j => (f j).length).sum = m * n := by
                  have hcon : ((List.range m).map fun j => (f j).length) =
                      List.replicate m n := by
                    apply List.ext_getElem (by simp)
                    intro j hj _; simp [hf j]
                  rw [hcon, List.sum_replicate, smul_eq_mul]
                rw [this]
                calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
                  _ = (a + 1) * n := by ring
                  _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)) =
              (f a)[b]'(by rw [hf a]; exact hb) := by
          intro m f hf
          induction m with
          | zero => intro a ha; omega
          | succ m' ih =>
            intro a ha b hb
            simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            have hlenL : ((List.range m').flatMap f).length = m' * n := by
              rw [List.length_flatMap]
              have hcon : ((List.range m').map fun j => (f j).length) = List.replicate m' n := by
                apply List.ext_getElem (by simp)
                intro j hj _; simp [hf j]
              rw [hcon, List.sum_replicate, smul_eq_mul]
            by_cases ham : a < m'
            · have hltL : a * n + b < ((List.range m').flatMap f).length := by
                rw [hlenL]
                calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
                  _ = (a + 1) * n := by ring
                  _ ≤ m' * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ham)
              rw [List.getElem_append_left hltL]
              exact ih a ham b hb
            · have haeq : a = m' := by omega
              subst haeq
              have hge : ((List.range a).flatMap f).length ≤ a * n + b := by
                rw [hlenL]; omega
              rw [List.getElem_append_right hge]
              simp only [hlenL, Nat.add_sub_cancel_left]
        have hstep := hflat (n * n)
          (fun j => (List.range n).map fun w =>
            if hj : j < plist.length then
              if hw : w < n then decide (⟨w, (hmem_range w).mpr hw⟩ ∈ plist[j]'hj) else false
            else false)
          (fun j => by simp) i hi v hv
        simpa [u, hv] using hstep
      set encRow : Finset {v // v ∈ G.vertices} → List ℕ := fun Q =>
        (List.range n).filter fun v =>
          if hv : v < n then decide (⟨v, (hmem_range v).mpr hv⟩ ∈ Q) else false
      have hrows_eq : cliqueMatrixRows n u = plist.map encRow := by
        unfold cliqueMatrixRows
        have hraw : ((List.range (n * n)).map fun i =>
            (List.range n).filter fun v => u.getD (i * n + v) false) =
            (plist.map encRow) ++ List.replicate (n * n - plist.length) [] := by
          have hle : plist.length ≤ n * n := hplist_len ▸ hPcard
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            rw [List.length_map, List.length_range] at hi1
            rw [List.getElem_map, List.getElem_range]
            by_cases hip : i < plist.length
            · rw [List.getElem_append_left (by simp [hip]), List.getElem_map]
              refine List.filter_congr fun v hv => ?_
              rw [List.mem_range] at hv
              rw [hu_getD i hi1 v hv]
              simp [hip, hv]
            · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
              rw [List.filter_eq_nil_iff]
              intro v hv
              rw [List.mem_range] at hv
              rw [hu_getD i hi1 v hv]
              simp [hip]
        rw [hraw, List.filter_append]
        have hnil : (List.replicate (n * n - plist.length) ([] : List ℕ)).filter
            (fun r => !r.isEmpty) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr
          rw [List.mem_replicate] at hr
          simp [hr.2]
        rw [hnil, List.append_nil, List.filter_eq_self]
        intro r hr
        rw [List.mem_map] at hr
        obtain ⟨Q, hQ, rfl⟩ := hr
        have hQP : Q ∈ P := Finset.mem_toList.mp hQ
        have hQcard : Q.card = s := (hPncl Q hQP).2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        have hmem_f : a.1 ∈ encRow Q := by
          rw [List.mem_filter, List.mem_range]
          have hav : a.1 < n := (hmem_range a.1).mp a.2
          exact ⟨hav, by simp [hav, ha]⟩
        cases hf : encRow Q with
        | nil => rw [hf] at hmem_f; simp at hmem_f
        | cons _ _ => rfl
      refine ⟨u, hu_len ▸ hlen_bound, fun t => ?_⟩
      dsimp only [ucvsVerifier]
      change (if decide (n = 0) || isEdgelessBool G then true
        else if hasIsolatedBool G then false else _) = true
      rw [hbase, hiso_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cliqueMatrixRows_append_replicate n u t hu_len, hrows_eq]
      have hencRow_mem : ∀ Q : Finset {v // v ∈ G.vertices}, ∀ v : ℕ,
          v ∈ encRow Q ↔ ∃ hv : v ∈ G.vertices, ⟨v, hv⟩ ∈ Q := by
        intro Q v
        simp only [encRow, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hv, hdec⟩
          have hv' : v ∈ G.vertices := (hmem_range v).mpr hv
          simp only [hv, ↓reduceDIte, decide_eq_true_eq] at hdec
          exact ⟨hv', hdec⟩
        · rintro ⟨hv, hQ⟩
          have hvn : v < n := (hmem_range v).mp hv
          exact ⟨hvn, by simp [hvn, hQ]⟩
      have hencRow_len : ∀ Q ∈ P, (encRow Q).length = s := by
        intro Q hQP
        have hnd : (encRow Q).Nodup := List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd, ← (hPncl Q hQP).2]
        refine Finset.card_bij (fun v hv => ⟨v, ((hencRow_mem Q v).mp (List.mem_toFinset.mp hv)).1⟩)
          ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · intro v hv
          exact ((hencRow_mem Q v).mp (List.mem_toFinset.mp hv)).2
        · intro ⟨v, hv⟩ hQ
          exact ⟨v, List.mem_toFinset.mpr ((hencRow_mem Q v).mpr ⟨hv, hQ⟩), rfl⟩
      have hplist_ne : plist ≠ [] := by
        intro h
        have : P.card = 0 := by rw [← hplist_len, h]; rfl
        exact hPne.ne_empty (Finset.card_eq_zero.mp this)
      have hhead_len : ((plist.map encRow).headD []).length = s := by
        cases hpl : plist with
        | nil => exact absurd hpl hplist_ne
        | cons Q₀ qs =>
          simp only [List.map_cons, List.headD_cons]
          exact hencRow_len Q₀ (Finset.mem_toList.mp (by
            change Q₀ ∈ plist; rw [hpl]; exact List.mem_cons_self))
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, List.mem_map, hhead_len, List.length_map, hplist_len]
      refine ⟨⟨⟨⟨⟨?_, hs2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases hpl : plist with
        | nil => exact absurd hpl hplist_ne
        | cons _ _ => rfl
      · rintro _ ⟨Q, hQ, rfl⟩
        exact hencRow_len Q (Finset.mem_toList.mp hQ)
      · rintro _ ⟨Q, hQ, rfl⟩ a ha b hb
        obtain ⟨haG, haQ⟩ := (hencRow_mem Q a).mp ha
        obtain ⟨hbG, hbQ⟩ := (hencRow_mem Q b).mp hb
        by_cases hab : a = b
        · exact Or.inl hab
        · refine Or.inr ((Graph.adjBool_eq_true_iff G a b).mpr ?_)
          exact (hPncl Q (Finset.mem_toList.mp hQ)).1 haQ hbQ
            (fun h => hab (congrArg Subtype.val h))
      · intro a ha b hb
        rw [List.mem_range] at ha hb
        by_cases hedge : decide (a < b) && G.adjBool a b
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge
          have hadj : G.induced.Adj ⟨a, (hmem_range a).mpr ha⟩ ⟨b, (hmem_range b).mpr hb⟩ :=
            (Graph.adjBool_eq_true_iff G a b).mp hedge.2
          obtain ⟨Q₀, hQ₀P, ha₀, hb₀⟩ := hPcov _ _ hadj
          right
          cases exclusive
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.any_eq_true]
            refine ⟨encRow Q₀, List.mem_map_of_mem (Finset.mem_toList.mpr hQ₀P), ?_⟩
            simp only [Bool.and_eq_true, List.contains_iff_mem]
            exact ⟨(hencRow_mem Q₀ a).mpr ⟨_, ha₀⟩, (hencRow_mem Q₀ b).mpr ⟨_, hb₀⟩⟩
          · simp only [↓reduceIte]
            have hfilt_eq :
                ((plist.map encRow).filter fun r => r.contains a && r.contains b) =
                  [encRow Q₀] := by
              have hsub : ∀ Q ∈ plist,
                  ((encRow Q).contains a && (encRow Q).contains b) = true ↔ Q = Q₀ := by
                intro Q hQ
                simp only [Bool.and_eq_true, List.contains_iff_mem, hencRow_mem]
                constructor
                · rintro ⟨⟨_, haQ⟩, ⟨_, hbQ⟩⟩
                  by_contra hQne
                  have hdis := hPdisj rfl Q (Finset.mem_toList.mp hQ) Q₀ hQ₀P hQne
                  have hpair_sub : ({⟨a, (hmem_range a).mpr ha⟩,
                      ⟨b, (hmem_range b).mpr hb⟩} : Finset {v // v ∈ G.vertices}) ⊆ Q ∩ Q₀ := by
                    intro z hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact Finset.mem_inter.mpr ⟨haQ, ha₀⟩
                    · exact Finset.mem_inter.mpr ⟨hbQ, hb₀⟩
                  have hne_ab : (⟨a, (hmem_range a).mpr ha⟩ : {v // v ∈ G.vertices}) ≠
                      ⟨b, (hmem_range b).mpr hb⟩ := fun h => by
                    have := congrArg Subtype.val h; dsimp at this; omega
                  have h2 : 2 ≤ (Q ∩ Q₀).card := by
                    calc 2 = ({⟨a, (hmem_range a).mpr ha⟩,
                            ⟨b, (hmem_range b).mpr hb⟩} : Finset {v // v ∈ G.vertices}).card :=
                          (Finset.card_pair hne_ab).symm
                      _ ≤ (Q ∩ Q₀).card := Finset.card_le_card hpair_sub
                  omega
                · rintro rfl; exact ⟨⟨_, ha₀⟩, ⟨_, hb₀⟩⟩
              rw [List.filter_map]
              have hfp : plist.filter (fun Q => (encRow Q).contains a && (encRow Q).contains b) =
                  [Q₀] := by
                have hmem_f : Q₀ ∈ plist.filter
                    (fun Q => (encRow Q).contains a && (encRow Q).contains b) :=
                  List.mem_filter.mpr ⟨Finset.mem_toList.mpr hQ₀P,
                    (hsub Q₀ (Finset.mem_toList.mpr hQ₀P)).mpr rfl⟩
                have hnd_f := hplist_nd.filter
                  (fun Q => (encRow Q).contains a && (encRow Q).contains b)
                cases hf : plist.filter
                    (fun Q => (encRow Q).contains a && (encRow Q).contains b) with
                | nil => rw [hf] at hmem_f; simp at hmem_f
                | cons x xs =>
                  have hx : x = Q₀ := by
                    have hmemx : x ∈ plist.filter
                        (fun Q => (encRow Q).contains a && (encRow Q).contains b) :=
                      hf ▸ List.mem_cons_self
                    exact (hsub x (List.mem_filter.mp hmemx).1).mp (List.mem_filter.mp hmemx).2
                  cases hx
                  cases xs with
                  | nil => rfl
                  | cons y ys =>
                    have hy : y = Q₀ := by
                      have hmemy : y ∈ plist.filter
                          (fun Q => (encRow Q).contains a && (encRow Q).contains b) :=
                        hf ▸ List.mem_cons_of_mem _ List.mem_cons_self
                      exact (hsub y (List.mem_filter.mp hmemy).1).mp (List.mem_filter.mp hmemy).2
                    rw [hf, hy, List.nodup_cons] at hnd_f
                    exact absurd List.mem_cons_self hnd_f.1
              rw [show (fun x => (encRow x).contains a && (encRow x).contains b) =
                  (fun r => r.contains a && r.contains b) ∘ encRow from rfl] at hfp
              rw [hfp]; rfl
            rw [hfilt_eq]; rfl
        · rw [Bool.not_eq_true] at hedge
          exact Or.inl hedge
      · have hfreq1 : ∀ v : {u // u ∈ G.vertices}, 1 ≤ cliqueFreq P v := by
          intro v
          obtain ⟨u, hvu⟩ := hnoIso v
          obtain ⟨Q, hQP, hvQ, _⟩ := hPcov v u hvu
          exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQP, hvQ⟩⟩
        have hwt : cliqueFamilyWeight P = P.card * s := by
          rw [cliqueFamilyWeight_eq_sum_card]
          calc ∑ Q ∈ P, Q.card = ∑ _Q ∈ P, s := Finset.sum_congr rfl fun Q hQ => (hPncl Q hQ).2
            _ = P.card * s := by simp
        have hrel := cliqueFamilyCost_add_card_eq_weight hfreq1
        rw [hwt, hGcard] at hrel
        change P.card * s ≤ n + k
        omega

/-- `UCIVS` belongs to `NP` under the standard binary encoding `encGraphParam`. -/
theorem UCIVS_mem_NP : UCIVS ∈ NP encGraphParam :=
  ⟨Polynomial.X ^ 3, ucvsVerifier false, computableInPolyTime_ucvsVerifier false,
    ucvsVerifier_isVerifier false⟩

/-- `UCEVS` belongs to `NP` under the standard binary encoding `encGraphParam`. -/
theorem UCEVS_mem_NP : UCEVS ∈ NP encGraphParam :=
  ⟨Polynomial.X ^ 3, ucvsVerifier true, computableInPolyTime_ucvsVerifier true,
    ucvsVerifier_isVerifier true⟩

end Papers.arxiv_2404_10023
