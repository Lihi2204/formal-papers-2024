/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Hylasová, Tomáš Kaiser, "Hypertree
   shrinking avoiding low degree vertices", arXiv:2405.02049v2,
   https://arxiv.org/abs/2405.02049v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02049.Shrinking

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Concrete non-degenerate witnesses simultaneously satisfying all hypotheses and tight conclusions
of the paper's main theorems, orientation tools, rainbow spanning tree criterion, and hypertree
matroid from Hylasová and Kaiser, *Hypertree shrinking avoiding low degree vertices*
(`hypertrees.tex`).

## Main declarations

- `Hypergraph.hylasovaKaiser_witness_fin_five`: mixed rank-`3` non-uniform sparse hypertree on
  `Fin 5` jointly satisfying `hylasovaKaiser_shrinking`, `hylasovaKaiser_shrinking_maxRank`, and
  `klimosovaThomasse_shrinking` with tight `T.degree 0 = 1 = max 1 ⌊H.degree 0 / 3⌋`.
- `Hypergraph.hylasovaKaiser_witness_fin_seven`: `3`-uniform sparse hypertree on `Fin 7` with
  `H.degree 0 = 6`, shrinking to a `7`-vertex path with `T.degree 0 = 2 = ⌊6 / 3⌋ > 1`.
- `Hypergraph.hall_orientation_witness_fin_four`: `3`-uniform hypergraph on `Fin 4` with
  non-constant lower bound `f := ![1, 0, 1, 1]` jointly satisfying
  `hall_orientation_le_indegree_int`, `degree_div_orientation_maxRank`, and
  `Orientation.paper_hyperarc_contribution_and_handshaking`.
- `Graph.suzuki_rainbowSpanningTree_witness_fin_three`: non-rainbow connected `K₃` witness for
  `suzuki_rainbowSpanningTree_iff_int_finset` and `suzuki_zero_colors_iff_connected`.
- `Hypergraph.hypertreeMatroid_witness_fin_three`,
  `Hypergraph.hypertreeMatroid_loop_empty_edge_witness`: explicit matroid basis and empty-edge loop
  witnesses for `Hypergraph.hypertreeMatroid` and `isBase_hypertreeMatroid_iff_isSpanningHypertree`.

## Source correspondence

- Exercises every main theorem in `Papers.arxiv_2405_02049.Tools` and
  `Papers.arxiv_2405_02049.Shrinking` (`\label{t:moje}`, `\label{l:KT}`, `\label{L_orientace}`,
  `\label{HST}`, `\label{pomocna_veta}`, and `hypertreeMatroid`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2405_02049

namespace Hypergraph

open _root_.Hypergraph

private lemma int_floor_div_three_eq_zero {d : ℕ} (hd : d ≤ 2) :
    Int.floor ((d : ℝ) / (3 : ℝ)) = 0 := by
  rw [Int.floor_eq_iff, le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  have hdr : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  push_cast
  constructor <;> linarith

section FinFiveShrinkingWitness

/-- **Mixed rank-`3` intended-domain witness (`Fin 5`)**: exhibits a concrete non-uniform
`3`-bounded sparse hypertree `H` of order `5` with `H.maxRank = 3`, `H.degree 0 = 3`, and a
shrinking tree `T : Graph (Fin 5) (Sym2 (Fin 5))` jointly satisfying the hypotheses and conclusions
of `hylasovaKaiser_shrinking`, `hylasovaKaiser_shrinking_maxRank`, and
`klimosovaThomasse_shrinking` with tight degree `T.degree 0 = 1 = max 1 ⌊3 / 3⌋`. -/
theorem hylasovaKaiser_witness_fin_five :
    ∃ (H : Hypergraph (Fin 5)) (T : _root_.Graph (Fin 5) (Sym2 (Fin 5))),
      H.IsSparseHypertree ∧ H.IsBounded 3 ∧ ¬ H.IsUniform 2 ∧ ¬ H.IsUniform 3 ∧
        H.order = 5 ∧ 2 ≤ H.order ∧ H.maxRank = 3 ∧ H.degree 0 = 3 ∧
        T.IsTree ∧ H.ShrinksTo T ∧
        (∀ v ∈ V(H),
          max (1 : ℤ) (Int.floor ((H.degree v : ℝ) / (3 : ℝ))) ≤ (T.degree v : ℤ) ∧
          (H.degree v : ℝ) / (2 * (3 : ℝ)) ≤ (T.degree v : ℝ) ∧
          (H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ)) ∧
        T.degree 0 = 1 := by
  obtain ⟨H, T, hH, hb3, hnot2, hnot3, hord5, hmax3, hdeg0, hT, hs, hbd, hT0⟩ :=
    exists_rankThree_sparseHypertree_shrinking_witness_fin_five
  refine ⟨H, T, hH, hb3, hnot2, hnot3, hord5, by omega, hmax3, hdeg0, hT, hs, fun v hv ↦ ?_, hT0⟩
  obtain ⟨hmax_nat, hreal⟩ := hbd v hv
  have hfl_eq : Int.floor ((H.degree v : ℝ) / (3 : ℝ)) = ((H.degree v / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    refine ⟨by exact_mod_cast Nat.div_mul_le_self (H.degree v) 3, ?_⟩
    have hlt : H.degree v < (H.degree v / 3 + 1) * 3 := by
      have h := Nat.lt_div_mul_add (a := H.degree v) (by decide : 0 < 3)
      linarith
    exact_mod_cast hlt
  have h1z : (1 : ℤ) ≤ (T.degree v : ℤ) := by
    exact_mod_cast (le_max_left 1 (H.degree v / 3)).trans hmax_nat
  have hfl_le : Int.floor ((H.degree v : ℝ) / (3 : ℝ)) ≤ (T.degree v : ℤ) := by
    rw [hfl_eq]
    exact_mod_cast (le_max_right 1 (H.degree v / 3)).trans hmax_nat
  have hkt : (H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ) := by
    have hnn : (0 : ℝ) ≤ (H.degree v : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨max_le h1z hfl_le, by linarith, hkt⟩

end FinFiveShrinkingWitness

section FinSevenUniformWitness

private def finSevenE1 : Set (Fin 7) := ({0, 1, 2} : Finset (Fin 7))
private def finSevenE2 : Set (Fin 7) := ({0, 2, 3} : Finset (Fin 7))
private def finSevenE3 : Set (Fin 7) := ({0, 3, 4} : Finset (Fin 7))
private def finSevenE4 : Set (Fin 7) := ({0, 4, 5} : Finset (Fin 7))
private def finSevenE5 : Set (Fin 7) := ({0, 5, 6} : Finset (Fin 7))
private def finSevenE6 : Set (Fin 7) := ({0, 1, 6} : Finset (Fin 7))

private def finSevenWitness : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def finSevenPerm : Equiv.Perm (Fin 7) where
  toFun := ![1, 0, 6, 5, 4, 3, 2]
  invFun := ![1, 0, 6, 5, 4, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def finSevenP7 : _root_.SimpleGraph (Fin 7) :=
  (_root_.SimpleGraph.pathGraph 7).map finSevenPerm.toEmbedding

private def finSevenP7Iso : _root_.SimpleGraph.pathGraph 7 ≃g finSevenP7 where
  toEquiv := finSevenPerm
  map_rel_iff' {a b} := by
    dsimp only [finSevenP7]
    rw [_root_.SimpleGraph.map_adj]
    simp only [Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ (finSevenPerm.injective hx) ▸ (finSevenPerm.injective hy) ▸
      hxy, fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

private lemma finSevenP7_adj_iff (a b : Fin 7) :
    finSevenP7.Adj a b ↔
      (_root_.SimpleGraph.pathGraph 7).Adj (finSevenPerm.symm a) (finSevenPerm.symm b) := by
  have h := finSevenP7Iso.map_rel_iff (a := finSevenPerm.symm a) (b := finSevenPerm.symm b)
  rwa [show finSevenP7Iso (finSevenPerm.symm a) = a from finSevenPerm.apply_symm_apply a,
    show finSevenP7Iso (finSevenPerm.symm b) = b from finSevenPerm.apply_symm_apply b] at h

private lemma finSevenP7_edgeSet :
    (_root_.Graph.ofSimpleGraph finSevenP7).edgeSet =
      {s(0, 1), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(0, 6)} := by
  have ha01 : finSevenP7.Adj 0 1 := (finSevenP7_adj_iff 0 1).mpr (by decide)
  have ha06 : finSevenP7.Adj 0 6 := (finSevenP7_adj_iff 0 6).mpr (by decide)
  have ha56 : finSevenP7.Adj 5 6 := (finSevenP7_adj_iff 5 6).mpr (by decide)
  have ha45 : finSevenP7.Adj 4 5 := (finSevenP7_adj_iff 4 5).mpr (by decide)
  have ha34 : finSevenP7.Adj 3 4 := (finSevenP7_adj_iff 3 4).mpr (by decide)
  have ha23 : finSevenP7.Adj 2 3 := (finSevenP7_adj_iff 2 3).mpr (by decide)
  ext q
  induction q using Sym2.ind with | _ a b =>
  rw [_root_.Graph.edgeSet_ofSimpleGraph, _root_.SimpleGraph.mem_edgeSet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hab
    rw [finSevenP7_adj_iff] at hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · rintro (hq | hq | hq | hq | hq | hq) <;>
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha01
    · exact ha01.symm
    · exact ha23
    · exact ha23.symm
    · exact ha34
    · exact ha34.symm
    · exact ha45
    · exact ha45.symm
    · exact ha56
    · exact ha56.symm
    · exact ha06
    · exact ha06.symm

private lemma finSevenWitness_shrinksTo :
    finSevenWitness.ShrinksTo (_root_.Graph.ofSimpleGraph finSevenP7) := by
  classical
  have hET := finSevenP7_edgeSet
  let edgeFun : E(finSevenWitness) → (_root_.Graph.ofSimpleGraph finSevenP7).edgeSet := fun e ↦
    if (1 : Fin 7) ∈ (e : Set (Fin 7)) ∧ (2 : Fin 7) ∈ (e : Set (Fin 7)) then
      ⟨s(0, 1), hET ▸ Or.inl rfl⟩
    else if (2 : Fin 7) ∈ (e : Set (Fin 7)) then
      ⟨s(2, 3), hET ▸ Or.inr (Or.inl rfl)⟩
    else if (3 : Fin 7) ∈ (e : Set (Fin 7)) then
      ⟨s(3, 4), hET ▸ Or.inr (Or.inr (Or.inl rfl))⟩
    else if (4 : Fin 7) ∈ (e : Set (Fin 7)) then
      ⟨s(4, 5), hET ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    else if (5 : Fin 7) ∈ (e : Set (Fin 7)) then
      ⟨s(5, 6), hET ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    else
      ⟨s(0, 6), hET ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hedge_bij : Function.Bijective edgeFun := by
    refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq ↦ Subtype.ext ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hval : (edgeFun ⟨e₁, he₁⟩).1 = (edgeFun ⟨e₂, he₂⟩).1 := congrArg Subtype.val hEq
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [edgeFun, finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5,
          finSevenE6] at hval ⊢
    · rw [hET] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨⟨finSevenE1, Or.inl rfl⟩, Subtype.ext ?_⟩
        simp [edgeFun, finSevenE1]
      · refine ⟨⟨finSevenE2, Or.inr (Or.inl rfl)⟩, Subtype.ext ?_⟩
        simp [edgeFun, finSevenE2]
      · refine ⟨⟨finSevenE3, Or.inr (Or.inr (Or.inl rfl))⟩, Subtype.ext ?_⟩
        simp [edgeFun, finSevenE3]
      · refine ⟨⟨finSevenE4, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, Subtype.ext ?_⟩
        simp [edgeFun, finSevenE4]
      · refine ⟨⟨finSevenE5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩, Subtype.ext ?_⟩
        simp [edgeFun, finSevenE5]
      · refine ⟨⟨finSevenE6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩, Subtype.ext ?_⟩
        simp [edgeFun, finSevenE6]
  refine ⟨rfl, Equiv.ofBijective edgeFun hedge_bij, fun ⟨e, he⟩ u v huv ↦ ?_⟩
  rw [Equiv.ofBijective_apply] at huv
  simp only [_root_.Graph.ofSimpleGraph_isLink] at huv
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have hq : s(0, 1) = s(u, v) := by simpa [edgeFun, finSevenE1] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finSevenE1]
  · have hq : s(2, 3) = s(u, v) := by simpa [edgeFun, finSevenE2] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finSevenE2]
  · have hq : s(3, 4) = s(u, v) := by simpa [edgeFun, finSevenE3] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finSevenE3]
  · have hq : s(4, 5) = s(u, v) := by simpa [edgeFun, finSevenE4] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finSevenE4]
  · have hq : s(5, 6) = s(u, v) := by simpa [edgeFun, finSevenE5] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finSevenE5]
  · have hq : s(0, 6) = s(u, v) := by simpa [edgeFun, finSevenE6] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finSevenE6]

private lemma finSevenWitness_size : finSevenWitness.size = 6 := by
  have hs := finSevenWitness_shrinksTo.edgeSet_ncard_eq_size
  rw [finSevenP7_edgeSet] at hs
  have hcard : ({s(0, 1), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(0, 6)} :
      Set (Sym2 (Fin 7))).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  exact (hcard.symm.trans hs).symm

private lemma finSevenWitness_degree_le_two {v : Fin 7} (hv0 : v ≠ 0) :
    finSevenWitness.degree v ≤ 2 := by
  have hex_sub : ∃ A : Finset (Set (Fin 7)), A.card = 2 ∧
      finSevenWitness.incEdges v ⊆ (A : Set (Set (Fin 7))) := by
    fin_cases v
    · exact absurd rfl hv0
    · refine ⟨{finSevenE1, finSevenE6}, by rw [Finset.card_pair (by
          intro h
          have h2 : (2 : Fin 7) ∈ finSevenE6 := h ▸ (by simp [finSevenE1])
          simp [finSevenE6] at h2)], fun e he ↦ ?_⟩
      rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩
      · simp
      · simp [finSevenE2] at hv
      · simp [finSevenE3] at hv
      · simp [finSevenE4] at hv
      · simp [finSevenE5] at hv
      · simp
    · refine ⟨{finSevenE1, finSevenE2}, by rw [Finset.card_pair (by
          intro h
          have h1 : (1 : Fin 7) ∈ finSevenE2 := h ▸ (by simp [finSevenE1])
          simp [finSevenE2] at h1)], fun e he ↦ ?_⟩
      rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
        simp [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6] at hv ⊢
    · refine ⟨{finSevenE2, finSevenE3}, by rw [Finset.card_pair (by
          intro h
          have h2 : (2 : Fin 7) ∈ finSevenE3 := h ▸ (by simp [finSevenE2])
          simp [finSevenE3] at h2)], fun e he ↦ ?_⟩
      rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
        simp [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6] at hv ⊢
    · refine ⟨{finSevenE3, finSevenE4}, by rw [Finset.card_pair (by
          intro h
          have h3 : (3 : Fin 7) ∈ finSevenE4 := h ▸ (by simp [finSevenE3])
          simp [finSevenE4] at h3)], fun e he ↦ ?_⟩
      rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
        simp [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6] at hv ⊢
    · refine ⟨{finSevenE4, finSevenE5}, by rw [Finset.card_pair (by
          intro h
          have h4 : (4 : Fin 7) ∈ finSevenE5 := h ▸ (by simp [finSevenE4])
          simp [finSevenE5] at h4)], fun e he ↦ ?_⟩
      rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
        simp [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6] at hv ⊢
    · refine ⟨{finSevenE5, finSevenE6}, by rw [Finset.card_pair (by
          intro h
          have h5 : (5 : Fin 7) ∈ finSevenE6 := h ▸ (by simp [finSevenE5])
          simp [finSevenE6] at h5)], fun e he ↦ ?_⟩
      rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
        simp [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6] at hv ⊢
  obtain ⟨A, hA_card, hA_sub⟩ := hex_sub
  have hle := Set.ncard_le_ncard hA_sub A.finite_toSet
  rw [← degree_def, Set.ncard_coe_finset, hA_card] at hle
  exact hle

/-- **`3`-uniform intended-domain witness (`Fin 7`)**: a `3`-uniform sparse hypertree of order `7`
where the hub vertex `0` lies in all `6` hyperedges (`H.degree 0 = 6`), shrinking to a `7`-vertex
path `T` where `T.degree 0 = 2 = Int.floor ((H.degree 0 : ℝ) / 3) > 1`, exercising the strictly
above-`1` regime of `hylasovaKaiser_shrinking`. -/
theorem hylasovaKaiser_witness_fin_seven :
    ∃ (H : Hypergraph (Fin 7)) (T : _root_.Graph (Fin 7) (Sym2 (Fin 7))),
      H.IsSparseHypertree ∧ H.IsUniform 3 ∧ H.IsBounded 3 ∧ H.maxRank = 3 ∧
        H.order = 7 ∧ 2 ≤ H.order ∧ H.degree 0 = 6 ∧
        T.IsTree ∧ H.ShrinksTo T ∧ T.degree 0 = 2 ∧
        Int.floor ((H.degree 0 : ℝ) / (3 : ℝ)) = 2 ∧
        (∀ v ∈ V(H),
          max (1 : ℤ) (Int.floor ((H.degree v : ℝ) / (3 : ℝ))) ≤ (T.degree v : ℤ) ∧
          (H.degree v : ℝ) / (2 * (3 : ℝ)) ≤ (T.degree v : ℝ) ∧
          (H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ)) := by
  classical
  let T : _root_.Graph (Fin 7) (Sym2 (Fin 7)) := _root_.Graph.ofSimpleGraph finSevenP7
  have hP7_tree : finSevenP7.IsTree :=
    finSevenP7Iso.isTree_iff.mp (_root_.SimpleGraph.isTree_pathGraph_add_one 6)
  have hT_tree : T.IsTree :=
    (_root_.Graph.isTree_def T).mpr ⟨_root_.Graph.connected_iff_forall_reachable.mpr
      ⟨⟨0, by simp [T]⟩, fun u v _ _ ↦
        (_root_.SimpleGraph.reachable_ofSimpleGraph_iff finSevenP7 u v).mpr
          (hP7_tree.connected u v)⟩,
      _root_.Graph.isForest_ofSimpleGraph_iff.mpr hP7_tree.isAcyclic⟩
  have hs : finSevenWitness.ShrinksTo T := finSevenWitness_shrinksTo
  have hH_tree : finSevenWitness.IsSparseHypertree := .of_shrinksTo Set.finite_univ hs hT_tree
  have hu3 : finSevenWitness.IsUniform 3 := by
    rw [isUniform_def]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      · refine ⟨Set.toFinite _, ?_⟩
        simp only [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6,
          Set.ncard_coe_finset]
        decide
  have hb3 : finSevenWitness.IsBounded 3 := fun e he ↦
    ⟨hu3.finite_of_mem he, (hu3.ncard_eq he).le⟩
  have hmax3 : finSevenWitness.maxRank = 3 := hu3.maxRank_eq ⟨finSevenE1, Or.inl rfl⟩
  have hord7 : finSevenWitness.order = 7 := by simp [order_def, finSevenWitness]
  have hinc0 : finSevenWitness.incEdges 0 = E(finSevenWitness) := by
    ext e
    simp only [mem_incEdges_iff, and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [finSevenE1, finSevenE2, finSevenE3, finSevenE4, finSevenE5, finSevenE6]
  have hdeg0 : finSevenWitness.degree 0 = 6 := by
    rw [degree_def, hinc0, ← size_def]
    exact finSevenWitness_size
  have hincT0 : T.incidenceSet 0 = {s(0, 1), s(0, 6)} := by
    ext q
    simp only [_root_.Graph.mem_incidenceSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw⟩
      have hqE : q ∈ T.edgeSet := hw.edge_mem
      rw [show T.edgeSet = {s(0, 1), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(0, 6)} from
        finSevenP7_edgeSet] at hqE
      rw [_root_.Graph.ofSimpleGraph_isLink] at hw
      have hq_link : q = s(0, w) := hw.1
      rcases hqE with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · have h0 : (0 : Fin 7) ∈ s(2, 3) := by rw [hq_link]; simp
        simp at h0
      · have h0 : (0 : Fin 7) ∈ s(3, 4) := by rw [hq_link]; simp
        simp at h0
      · have h0 : (0 : Fin 7) ∈ s(4, 5) := by rw [hq_link]; simp
        simp at h0
      · have h0 : (0 : Fin 7) ∈ s(5, 6) := by rw [hq_link]; simp
        simp at h0
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨1, ?_⟩
        rw [_root_.Graph.ofSimpleGraph_isLink]
        have hmem : s(0, 1) ∈ T.edgeSet := finSevenP7_edgeSet ▸ Or.inl rfl
        exact ⟨rfl, by simpa [T, _root_.Graph.edgeSet_ofSimpleGraph,
          _root_.SimpleGraph.mem_edgeSet] using hmem⟩
      · refine ⟨6, ?_⟩
        rw [_root_.Graph.ofSimpleGraph_isLink]
        have hmem : s(0, 6) ∈ T.edgeSet :=
          finSevenP7_edgeSet ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        exact ⟨rfl, by simpa [T, _root_.Graph.edgeSet_ofSimpleGraph,
          _root_.SimpleGraph.mem_edgeSet] using hmem⟩
  have hT_deg0 : T.degree 0 = 2 := by
    have _ : T.Loopless := hT_tree.loopless
    rw [_root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def, hincT0,
      Set.ncard_pair (by decide : s((0 : Fin 7), 1) ≠ s(0, 6))]
  have hfl0 : Int.floor ((finSevenWitness.degree 0 : ℝ) / (3 : ℝ)) = 2 := by
    rw [hdeg0]
    norm_num
  have hdeg_pos : ∀ v : Fin 7, 1 ≤ T.degree v := by
    intro v
    have hV_eq : T.vertexSet = V(finSevenWitness) := hs.vertexSet_eq
    have _ : Finite T.vertexSet := Set.finite_univ.to_subtype
    have _ : Finite T.edgeSet := hT_tree.finite_edgeSet.to_subtype
    have hVT_nontriv : T.vertexSet.Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (by rw [hV_eq, ← order_def, hord7]; decide)
    obtain ⟨w, hw, hvw⟩ := hVT_nontriv.exists_ne v
    have hvT : v ∈ T.vertexSet := hV_eq ▸ Set.mem_univ v
    obtain ⟨p, -⟩ := (hT_tree.connected.reachable hvT hw).exists_isPath
    cases p with
    | nil => exact (hvw rfl).elim
    | cons e h _ =>
      have _ : T.Loopless := hT_tree.loopless
      rw [_root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def]
      exact (Set.ncard_pos (T.finite_incidenceSet v)).mpr ⟨e, h.inc_left⟩
  refine ⟨finSevenWitness, T, hH_tree, hu3, hb3, hmax3, hord7, by rw [hord7]; decide, hdeg0,
    hT_tree, hs, hT_deg0, hfl0, fun v _ ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    rw [hfl0, hT_deg0, hdeg0]
    norm_num
  · have hd_le : finSevenWitness.degree v ≤ 2 := finSevenWitness_degree_le_two hv0
    have hfl0_v : Int.floor ((finSevenWitness.degree v : ℝ) / (3 : ℝ)) = 0 :=
      int_floor_div_three_eq_zero hd_le
    have h1z : (1 : ℤ) ≤ (T.degree v : ℤ) := by exact_mod_cast hdeg_pos v
    have h1r : (1 : ℝ) ≤ (T.degree v : ℝ) := by exact_mod_cast hdeg_pos v
    have hdr : (finSevenWitness.degree v : ℝ) ≤ 2 := by exact_mod_cast hd_le
    refine ⟨max_le h1z (by rw [hfl0_v]; linarith), by linarith, by linarith⟩

end FinSevenUniformWitness

section HallOrientationWitness

private def hallFourE1 : Set (Fin 4) := ({0, 1, 2} : Finset (Fin 4))
private def hallFourE2 : Set (Fin 4) := ({0, 1, 3} : Finset (Fin 4))
private def hallFourE3 : Set (Fin 4) := ({0, 2, 3} : Finset (Fin 4))

private def hallFourHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {hallFourE1, hallFourE2, hallFourE3}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma hallFour_ne12 : hallFourE1 ≠ hallFourE2 := fun h ↦ by
  have h2 : (2 : Fin 4) ∈ hallFourE2 := h ▸ (by simp [hallFourE1])
  simp [hallFourE2] at h2

private lemma hallFour_ne13 : hallFourE1 ≠ hallFourE3 := fun h ↦ by
  have h1 : (1 : Fin 4) ∈ hallFourE3 := h ▸ (by simp [hallFourE1])
  simp [hallFourE3] at h1

private lemma hallFour_ne23 : hallFourE2 ≠ hallFourE3 := fun h ↦ by
  have h1 : (1 : Fin 4) ∈ hallFourE3 := h ▸ (by simp [hallFourE2])
  simp [hallFourE3] at h1

/-- **Hall orientation & handshaking intended-domain witness (`Fin 4`)**: on the `3`-uniform
hypergraph `H = ({0,1,2,3}, {{0,1,2}, {0,1,3}, {0,2,3}})` with non-constant bound
`f := ![1, 0, 1, 1]`, all hypotheses of `hall_orientation_le_indegree_int` and
`degree_div_orientation_maxRank` hold simultaneously, and an explicit orientation `o` realizes
`o.indegree = ![1, 0, 1, 1]` and satisfies `o.paper_hyperarc_contribution_and_handshaking`. -/
theorem hall_orientation_witness_fin_four :
    ∃ (H : Hypergraph (Fin 4)) (f : Fin 4 → ℤ) (o : H.Orientation),
      V(H).Finite ∧ H.HasNonemptyEdges ∧ H.IsUniform 3 ∧ H.maxRank = 3 ∧
        (∀ v ∈ V(H), 0 ≤ f v) ∧ f 0 = 1 ∧ f 1 = 0 ∧
        (∀ F ⊆ V(H), (∑ᶠ v ∈ F, f v) ≤ (H.incEdgeCount F : ℤ)) ∧
        (∀ v ∈ V(H), f v ≤ (o.indegree v : ℤ) ∧
          Int.floor ((H.degree v : ℝ) / (3 : ℝ)) ≤ (o.indegree v : ℤ)) ∧
        o.indegree 0 = 1 ∧ o.indegree 1 = 0 ∧ o.indegree 2 = 1 ∧ o.indegree 3 = 1 := by
  classical
  have hV : V(hallFourHypergraph).Finite := Set.finite_univ
  have hu3 : hallFourHypergraph.IsUniform 3 := by
    rw [isUniform_def]
    rintro e (rfl | rfl | rfl) <;>
      · refine ⟨Set.toFinite _, ?_⟩
        simp only [hallFourE1, hallFourE2, hallFourE3, Set.ncard_coe_finset]
        decide
  have hne : hallFourHypergraph.HasNonemptyEdges := hu3.hasNonemptyEdges (by decide)
  have hmax3 : hallFourHypergraph.maxRank = 3 := hu3.maxRank_eq ⟨hallFourE1, Or.inl rfl⟩
  let f : Fin 4 → ℤ := ![1, 0, 1, 1]
  have hf0 : ∀ v ∈ V(hallFourHypergraph), 0 ≤ f v := fun v _ ↦ by
    fin_cases v <;> decide
  have hsize3 : hallFourHypergraph.size = 3 := by
    rw [size_def]
    change ({hallFourE1, hallFourE2, hallFourE3} : Set (Set (Fin 4))).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [hallFour_ne12, hallFour_ne13]),
      Set.ncard_insert_of_notMem (by simp [hallFour_ne23]), Set.ncard_singleton]
  have hE_fin : E(hallFourHypergraph).Finite :=
    hallFourHypergraph.finite_edgeSet_of_finite_vertexSet hV
  let headFn : E(hallFourHypergraph) → Fin 4 := fun e ↦
    if (2 : Fin 4) ∈ (e : Set (Fin 4)) ∧ (1 : Fin 4) ∈ (e : Set (Fin 4)) then 0
    else if (1 : Fin 4) ∈ (e : Set (Fin 4)) then 3
    else 2
  have hhead_mem : ∀ e : E(hallFourHypergraph), headFn e ∈ (e : Set (Fin 4)) := by
    rintro ⟨e, he⟩
    dsimp only [headFn]
    rcases he with rfl | rfl | rfl <;> split_ifs <;> simp_all [hallFourE1, hallFourE2, hallFourE3]
  let o : hallFourHypergraph.Orientation := ⟨headFn, hhead_mem⟩
  have hind0 : o.indegree 0 = 1 := by
    have hset : {e : E(hallFourHypergraph) | o.head e = 0} = {⟨hallFourE1, Or.inl rfl⟩} := by
      ext ⟨e, he⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h0
        change headFn ⟨e, he⟩ = 0 at h0
        dsimp only [headFn] at h0
        rcases he with rfl | rfl | rfl
        · rfl
        · split_ifs at h0 <;> simp_all [hallFourE2]
        · split_ifs at h0 <;> simp_all [hallFourE3]
      · rintro h
        obtain rfl : e = hallFourE1 := congrArg Subtype.val h
        change headFn ⟨hallFourE1, Or.inl rfl⟩ = 0
        dsimp only [headFn]
        split_ifs <;> simp_all [hallFourE1]
    rw [Orientation.indegree_def, hset, Set.ncard_singleton]
  have hind1 : o.indegree 1 = 0 := by
    have hset : {e : E(hallFourHypergraph) | o.head e = 1} = ∅ := by
      ext ⟨e, he⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h1
      change headFn ⟨e, he⟩ = 1 at h1
      dsimp only [headFn] at h1
      rcases he with rfl | rfl | rfl <;> split_ifs at h1 <;> simp at h1
    rw [Orientation.indegree_def, hset, Set.ncard_empty]
  have hind2 : o.indegree 2 = 1 := by
    have hset : {e : E(hallFourHypergraph) | o.head e = 2} =
        {⟨hallFourE3, Or.inr (Or.inr rfl)⟩} := by
      ext ⟨e, he⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h2
        change headFn ⟨e, he⟩ = 2 at h2
        dsimp only [headFn] at h2
        rcases he with rfl | rfl | rfl
        · split_ifs at h2 <;> simp_all [hallFourE1]
        · split_ifs at h2 <;> simp_all [hallFourE2]
        · rfl
      · rintro h
        obtain rfl : e = hallFourE3 := congrArg Subtype.val h
        change headFn ⟨hallFourE3, Or.inr (Or.inr rfl)⟩ = 2
        dsimp only [headFn]
        split_ifs <;> simp_all [hallFourE3]
    rw [Orientation.indegree_def, hset, Set.ncard_singleton]
  have hind3 : o.indegree 3 = 1 := by
    have hset : {e : E(hallFourHypergraph) | o.head e = 3} =
        {⟨hallFourE2, Or.inr (Or.inl rfl)⟩} := by
      ext ⟨e, he⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h3
        change headFn ⟨e, he⟩ = 3 at h3
        dsimp only [headFn] at h3
        rcases he with rfl | rfl | rfl
        · split_ifs at h3 <;> simp_all [hallFourE1]
        · rfl
        · split_ifs at h3 <;> simp_all [hallFourE3]
      · rintro h
        obtain rfl : e = hallFourE2 := congrArg Subtype.val h
        change headFn ⟨hallFourE2, Or.inr (Or.inl rfl)⟩ = 3
        dsimp only [headFn]
        split_ifs <;> simp_all [hallFourE2]
    rw [Orientation.indegree_def, hset, Set.ncard_singleton]
  have hof : ∀ v ∈ V(hallFourHypergraph), f v ≤ (o.indegree v : ℤ) := fun v _ ↦ by
    fin_cases v
    · simp [f, hind0]
    · simp [f, hind1]
    · simp [f, hind2]
    · simp [f, hind3]
  have hHall : ∀ F ⊆ V(hallFourHypergraph),
      (∑ᶠ v ∈ F, f v) ≤ (hallFourHypergraph.incEdgeCount F : ℤ) :=
    (hall_orientation_iff_indegree hV hne f hf0).mp ⟨o, hof⟩
  have hdeg_le : ∀ v : Fin 4, hallFourHypergraph.degree v ≤ 3 := fun v ↦ by
    rw [degree_def, ← hsize3, size_def]
    exact Set.ncard_le_ncard (hallFourHypergraph.incEdges_subset_edgeSet v) hE_fin
  have hdeg0_eq : hallFourHypergraph.degree 0 = 3 := by
    have hinc0 : hallFourHypergraph.incEdges 0 = E(hallFourHypergraph) := by
      ext e
      simp only [mem_incEdges_iff, and_iff_left_iff_imp]
      rintro (rfl | rfl | rfl) <;> simp [hallFourE1, hallFourE2, hallFourE3]
    rw [degree_def, hinc0, ← size_def, hsize3]
  have hdeg_le2 : ∀ v ∈ ({1, 2, 3} : Finset (Fin 4)), hallFourHypergraph.degree v ≤ 2 := by
    intro v hv
    have hnot : ∃ e₀ ∈ E(hallFourHypergraph), v ∉ e₀ := by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨hallFourE3, Or.inr (Or.inr rfl), by simp [hallFourE3]⟩
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact ⟨hallFourE2, Or.inr (Or.inl rfl), by simp [hallFourE2]⟩
        · rw [Finset.mem_singleton.mp hv'']
          exact ⟨hallFourE1, Or.inl rfl, by simp [hallFourE1]⟩
    obtain ⟨e₀, he₀, hv₀⟩ := hnot
    have hsub : hallFourHypergraph.incEdges v ⊆ E(hallFourHypergraph) \ {e₀} :=
      fun e he ↦ ⟨he.1, fun hEq ↦ hv₀ (hEq ▸ he.2)⟩
    have hcard_diff : (E(hallFourHypergraph) \ {e₀}).ncard = 2 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr he₀) (Set.finite_singleton e₀),
        ← size_def, hsize3, Set.ncard_singleton]
    rw [degree_def, ← hcard_diff]
    exact Set.ncard_le_ncard hsub (hE_fin.sdiff)
  refine ⟨hallFourHypergraph, f, o, hV, hne, hu3, hmax3, hf0, rfl, rfl, hHall, fun v hv ↦
    ⟨hof v hv, ?_⟩, hind0, hind1, hind2, hind3⟩
  fin_cases v <;> dsimp
  · rw [hdeg0_eq, hind0]; norm_num
  · rw [int_floor_div_three_eq_zero (hdeg_le2 1 (by decide)), hind1]; norm_num
  · rw [int_floor_div_three_eq_zero (hdeg_le2 2 (by decide)), hind2]; norm_num
  · rw [int_floor_div_three_eq_zero (hdeg_le2 3 (by decide)), hind3]; norm_num

end HallOrientationWitness

section HypertreeMatroidWitness

private lemma isTree_fromEdgeSet_pair_fin3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (_root_.SimpleGraph.fromEdgeSet {s(a, b), s(a, c)}).IsTree := by
  let P : _root_.SimpleGraph (Fin 3) := _root_.SimpleGraph.fromEdgeSet {s(a, b), s(a, c)}
  refine (_root_.SimpleGraph.isTree_iff P).mpr ⟨⟨fun u v ↦ ?_⟩, fun u w hw ↦ ?_⟩
  · have h_to_a : ∀ x : Fin 3, P.Reachable a x := fun x ↦ by
      rcases (show x = a ∨ x = b ∨ x = c by omega) with rfl | rfl | rfl
      · rfl
      · exact _root_.SimpleGraph.Adj.reachable ⟨Or.inl rfl, hab⟩
      · exact _root_.SimpleGraph.Adj.reachable ⟨Or.inr rfl, hac⟩
    exact (h_to_a u).symm.trans (h_to_a v)
  · have hne : w.length ≥ 3 := hw.three_le_length
    have hnd : w.edges.Nodup := hw.edges_nodup
    have hsub : ∀ q ∈ w.edges, q = s(a, b) ∨ q = s(a, c) := fun q hq ↦ by
      induction q using Sym2.ind with | _ x y =>
      have hadj : P.Adj x y := w.adj_of_mem_edges hq
      simp only [P, _root_.SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hadj
      exact hadj.1
    have hle : w.edges.length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup hnd]
      calc
        w.edges.toFinset.card ≤ ({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))).card :=
          Finset.card_le_card fun q hq ↦ by simpa using hsub q (List.mem_toFinset.mp hq)
        _ ≤ 2 := Finset.card_le_two
    have hlen_eq : w.length = w.edges.length := w.length_edges.symm
    omega

private lemma toHypergraph_edgeSet_fromEdgeSet_pair_fin3 {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) :
    E((_root_.SimpleGraph.fromEdgeSet {s(a, b), s(a, c)}).toHypergraph) =
      ({({a, b} : Set (Fin 3)), {a, c}} : Set (Set (Fin 3))) := by
  ext e
  rw [_root_.SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    simp only [_root_.SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hxy
    rcases hxy.1 with hq | hq <;> rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl (Set.pair_comm _ _)
    · exact Or.inr rfl
    · exact Or.inr (Set.pair_comm _ _)
  · rintro (rfl | rfl)
    · exact ⟨a, b, ⟨Or.inl rfl, hab⟩, rfl⟩
    · exact ⟨a, c, ⟨Or.inr rfl, hac⟩, rfl⟩

/-- **Hypertree matroid intended-domain witness (`K₃`)**: on
`H = (⊤ : SimpleGraph (Fin 3)).toHypergraph`, `H.hypertreeMatroid` has ground set `E(H)`, two
distinct bases `B₁ ≠ B₂` realized as spanning hypertrees via
`isBase_hypertreeMatroid_iff_isSpanningHypertree`, while `E(H)` itself is dependent. -/
theorem hypertreeMatroid_witness_fin_three :
    let H : Hypergraph (Fin 3) := (⊤ : _root_.SimpleGraph (Fin 3)).toHypergraph
    have hV : V(H).Finite := Set.finite_univ
    ∃ B₁ B₂ : Set (Set (Fin 3)), B₁ ≠ B₂ ∧
      (hypertreeMatroid H hV).IsBase B₁ ∧ (hypertreeMatroid H hV).IsBase B₂ ∧
      (H.spanningSub B₁).IsSpanningHypertree H ∧ (H.spanningSub B₂).IsSpanningHypertree H ∧
      ¬ (hypertreeMatroid H hV).Indep E(H) := by
  classical
  intro H hV
  let e01 : Set (Fin 3) := {0, 1}
  let e02 : Set (Fin 3) := {0, 2}
  let e12 : Set (Fin 3) := {1, 2}
  have he01 : e01 ∈ E(H) := _root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
  have he02 : e02 ∈ E(H) := _root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
  have he12 : e12 ∈ E(H) := _root_.SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
  let P1 : _root_.SimpleGraph (Fin 3) := _root_.SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2)}
  let P2 : _root_.SimpleGraph (Fin 3) := _root_.SimpleGraph.fromEdgeSet {s(1, 0), s(1, 2)}
  have hP1_tree : P1.IsTree := isTree_fromEdgeSet_pair_fin3 (by decide) (by decide) (by decide)
  have hP2_tree : P2.IsTree := isTree_fromEdgeSet_pair_fin3 (by decide) (by decide) (by decide)
  have hP1_hyper : P1.toHypergraph.IsSparseHypertree :=
    (SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_isTree P1).mpr hP1_tree
  have hP2_hyper : P2.toHypergraph.IsSparseHypertree :=
    (SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_isTree P2).mpr hP2_tree
  have hE_P1 : E(P1.toHypergraph) = {e01, e02} :=
    toHypergraph_edgeSet_fromEdgeSet_pair_fin3 (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have hE_P2 : E(P2.toHypergraph) = {e01, e12} := by
    have h := toHypergraph_edgeSet_fromEdgeSet_pair_fin3 (a := 1) (b := 0) (c := 2)
      (by decide) (by decide)
    simpa [P2, e01, e12, Set.pair_comm] using h
  have hsp1 : P1.toHypergraph.IsSpanningHypertree H := by
    refine (isSpanningHypertree_def _ _).mpr ⟨(isSubhypergraph_iff).mpr ⟨rfl.subset, ?_⟩, rfl,
      hP1_hyper⟩
    rw [hE_P1]
    rintro e (rfl | rfl) <;> assumption
  have hsp2 : P2.toHypergraph.IsSpanningHypertree H := by
    refine (isSpanningHypertree_def _ _).mpr ⟨(isSubhypergraph_iff).mpr ⟨rfl.subset, ?_⟩, rfl,
      hP2_hyper⟩
    rw [hE_P2]
    rintro e (rfl | rfl) <;> assumption
  have hB1 : (hypertreeMatroid H hV).IsBase E(P1.toHypergraph) :=
    IsSpanningHypertree.isBase_hypertreeMatroid hV hsp1
  have hB2 : (hypertreeMatroid H hV).IsBase E(P2.toHypergraph) :=
    IsSpanningHypertree.isBase_hypertreeMatroid hV hsp2
  have hneB : E(P1.toHypergraph) ≠ E(P2.toHypergraph) := by
    intro hEq
    have h02_mem : e02 ∈ E(P2.toHypergraph) := hEq ▸ hE_P1 ▸ Or.inr rfl
    rw [hE_P2] at h02_mem
    rcases h02_mem with h | h
    · have : (2 : Fin 3) ∈ e01 := h ▸ (by simp [e02])
      simp [e01] at this
    · have : (0 : Fin 3) ∈ e12 := h ▸ (by simp [e02])
      simp [e12] at this
  have hsp_sub1 : (H.spanningSub E(P1.toHypergraph)).IsSpanningHypertree H :=
    ((isBase_hypertreeMatroid_iff_isSpanningHypertree hV ⟨_, hsp1⟩).mp hB1).2
  have hsp_sub2 : (H.spanningSub E(P2.toHypergraph)).IsSpanningHypertree H :=
    ((isBase_hypertreeMatroid_iff_isSpanningHypertree hV ⟨_, hsp2⟩).mp hB2).2
  refine ⟨E(P1.toHypergraph), E(P2.toHypergraph), hneB, hB1, hB2, hsp_sub1, hsp_sub2, fun hInd ↦ ?_⟩
  have hsp := ((hypertreeMatroid_indep_iff hV).mp hInd).2.2 V(H) Set.Subset.rfl
    ⟨0, Set.mem_univ 0⟩
  have hsub_ne : e01 ≠ e02 ∧ e01 ≠ e12 ∧ e02 ≠ e12 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have : (1 : Fin 3) ∈ e02 := h ▸ (by simp [e01]); simp [e02] at this
    · have : (0 : Fin 3) ∈ e12 := h ▸ (by simp [e01]); simp [e12] at this
    · have : (0 : Fin 3) ∈ e12 := h ▸ (by simp [e02]); simp [e12] at this
  have hInd_eq : (H.spanningSub E(H)).induce V(H) = H := by
    refine Hypergraph.ext (by simp) ?_
    rw [induce_edgeSet, spanningSub_eq_of_subset Set.Subset.rfl]
    ext e
    exact ⟨fun he ↦ he.1, fun he ↦ ⟨he, H.subset_vertexSet_of_mem_edgeSet he⟩⟩
  rw [hInd_eq] at hsp
  have htri : ({e01, e02, e12} : Set (Set (Fin 3))) ⊆ E(H) := by
    rintro e (rfl | rfl | rfl) <;> assumption
  have htri_card : ({e01, e02, e12} : Set (Set (Fin 3))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hsub_ne.1, hsub_ne.2.1]),
      Set.ncard_insert_of_notMem (by simp [hsub_ne.2.2]), Set.ncard_singleton]
  have hsz_ge3 : 3 ≤ H.size := by
    have hle := Set.ncard_le_ncard htri (H.finite_edgeSet_of_finite_vertexSet hV)
    rw [size_def]
    omega
  have hVcard : V(H).ncard = 3 := by simp [H]
  omega

/-- **Empty-edge loop witness for `Hypergraph.hypertreeMatroid`**: on `H = ({0, 1}, {{0, 1}, ∅})`,
the empty hyperedge `∅` is a loop of `H.hypertreeMatroid hV`, while `{ {0, 1} }` is a base forming
the unique spanning hypertree of `H`. -/
theorem hypertreeMatroid_loop_empty_edge_witness :
    let e01 : Set (Fin 2) := {0, 1}
    let H : Hypergraph (Fin 2) :=
      { vertexSet := Set.univ
        edgeSet := {e01, ∅}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    have hV : V(H).Finite := Set.finite_univ
    ¬ (hypertreeMatroid H hV).Indep {∅} ∧
      (hypertreeMatroid H hV).IsBase {e01} ∧
      (H.spanningSub {e01}).IsSpanningHypertree H := by
  classical
  intro e01 H hV
  have hInd_empty : ¬ (hypertreeMatroid H hV).Indep {∅} := fun hI ↦
    ((hypertreeMatroid_indep_iff hV).mp hI).2.1 ∅ (Set.mem_singleton ∅) |>.ne_empty rfl
  let K2 : _root_.SimpleGraph (Fin 2) := ⊤
  have hK2_tree : K2.IsTree := by
    refine (_root_.SimpleGraph.isTree_iff K2).mpr ⟨⟨fun u v ↦ ?_⟩, fun u w hw ↦ ?_⟩
    · by_cases huv : u = v
      · subst huv; rfl
      · exact _root_.SimpleGraph.Adj.reachable (by simpa [K2] using huv)
    · have hnd : w.edges.Nodup := hw.edges_nodup
      have hsub : w.edges.toFinset.card ≤ 1 := by
        have huniv : w.edges.toFinset ⊆ {s((0 : Fin 2), 1)} := fun q hq ↦ by
          induction q using Sym2.ind with | _ a b =>
          have hab : K2.Adj a b := w.adj_of_mem_edges (List.mem_toFinset.mp hq)
          fin_cases a <;> fin_cases b <;> simp_all [K2]
        exact (Finset.card_le_card huniv).trans (by simp)
      have hne3 : 3 ≤ w.length := hw.three_le_length
      have hnd_le : w.length ≤ w.edges.toFinset.card := by
        rw [← w.length_edges, ← List.toFinset_card_of_nodup hnd]
      omega
  have hE_K2 : E(K2.toHypergraph) = {e01} := by
    ext e
    rw [_root_.SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      fin_cases a <;> fin_cases b <;> simp_all [K2, e01, Set.pair_comm]
    · rintro rfl
      exact ⟨0, 1, by simp [K2], rfl⟩
  have hK2_sp : K2.toHypergraph.IsSpanningHypertree H := by
    refine (isSpanningHypertree_def _ _).mpr
      ⟨(isSubhypergraph_iff).mpr ⟨rfl.subset, ?_⟩, rfl,
        (SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_isTree K2).mpr hK2_tree⟩
    rw [hE_K2]
    intro e he
    rw [Set.mem_singleton_iff.mp he]
    exact Or.inl rfl
  have hB : (hypertreeMatroid H hV).IsBase {e01} := by
    simpa [hE_K2] using IsSpanningHypertree.isBase_hypertreeMatroid hV hK2_sp
  have hsp : (H.spanningSub {e01}).IsSpanningHypertree H :=
    ((isBase_hypertreeMatroid_iff_isSpanningHypertree hV ⟨_, hK2_sp⟩).mp hB).2
  exact ⟨hInd_empty, hB, hsp⟩

end HypertreeMatroidWitness

end Hypergraph

namespace Graph

open _root_.Graph

/-- **Suzuki's criterion intended-domain witness (`K₃`)**: on `K₃` with non-rainbow `Fin 2` coloring
`c` (`c s(1, 2) = 1`, `c s(0, 1) = c s(0, 2) = 0`), `V(K₃).Nonempty`, `K₃.Connected`,
`¬ K₃.IsRainbow c`, Suzuki's `0 ≤ r ≤ n - 2` color-deletion bound holds for all `K`, and
`suzuki_rainbowSpanningTree_iff_int_finset` produces an explicit rainbow spanning tree. -/
theorem suzuki_rainbowSpanningTree_witness_fin_three :
    let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : _root_.SimpleGraph (Fin 3))
    let c : Sym2 (Fin 3) → Fin 2 := fun e ↦ if e = s(1, 2) then 1 else 0
    V(G).Nonempty ∧ G.Connected ∧ ¬ G.IsRainbow c ∧
      (∀ r : ℕ, (r : ℤ) ≤ (V(G).ncard : ℤ) - 2 → ∀ K : Finset (Fin 2), K.card = r →
        (G.deleteEdges (c ⁻¹' (K : Set (Fin 2)))).componentCount ≤ r + 1) ∧
      ∃ T : Graph (Fin 3) (Sym2 (Fin 3)), T.IsRainbowSpanningTree G c := by
  classical
  intro G c
  obtain ⟨hconn, hnotR, hT₁, -, -⟩ := triangleGraph_non_rainbow_has_rainbowSpanningTree
  have hsuz :
      ∀ r : ℕ, (r : ℤ) ≤ (V(G).ncard : ℤ) - 2 → ∀ K : Finset (Fin 2), K.card = r →
        (G.deleteEdges (c ⁻¹' (K : Set (Fin 2)))).componentCount ≤ r + 1 :=
    (suzuki_rainbowSpanningTree_iff_int_finset hconn.nonempty c).mp ⟨_, hT₁⟩
  exact ⟨hconn.nonempty, hconn, hnotR, hsuz, _, hT₁⟩

end Graph

end Papers.arxiv_2405_02049
