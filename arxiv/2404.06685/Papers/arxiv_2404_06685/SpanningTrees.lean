module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Fan, Xiaofeng Gu, Huiqiu Lin,
   "Spectral expansion properties of pseudorandom bipartite graphs", arXiv:2404.06685 (v1),
   https://arxiv.org/abs/2404.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06685.Connectivity
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spanning-Tree Packings of Biregular Bipartite Graphs (`arXiv:2404.06685v1`)

This module formalizes the Nash--Williams--Tutte spanning-tree packing characterization and the
spectral spanning-tree packing theorem for `(a, b)`-biregular bipartite graphs from Section 2.3
and Section 3.1 of Fan--Gu--Lin (`arXiv:2404.06685v1`,
*Spectral expansion properties of pseudorandom bipartite graphs*).

## Main declarations

- **Nash--Williams--Tutte theorem**:
  `Papers.arxiv_2404_06685.nash_williams_tutte_theorem`,
  `Papers.arxiv_2404_06685.nash_williams_tutte_number`.
- **Spectral spanning-tree packing bounds**:
  `Papers.arxiv_2404_06685.spanning_tree_packing_of_biregular`,
  `Papers.arxiv_2404_06685.spanning_tree_packing_number_of_biregular`.

## Source correspondence

Formalizes Theorem `\label{Nash-Williams-Tutte}` (`main.tex`,
lines 314--318) and Theorem `\label{thm:stp}` (`main.tex`,
lines 150--156; proof lines 322--396).

## Formalization Notes

None in this module (the theorem statements hold under the stated hypotheses).
-/

public section

namespace Papers.arxiv_2404_06685

open SimpleGraph Finset

section NashWilliamsTutte

/-- **Nash--Williams--Tutte spanning-tree packing theorem**: a finite connected simple graph `G`
admits `k` pairwise edge-disjoint spanning trees if and only if every vertex partition `π` of
`Finset.univ` has at least `k * (π.parts.card - 1)` crossing edges. -/
theorem nash_williams_tutte_theorem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) :
    G.HasSpanningTreePacking k ↔
      ∀ π : Finpartition (Finset.univ : Finset V),
        k * (π.parts.card - 1) ≤ (G.crossingEdgeFinset π).card :=
  hG.hasSpanningTreePacking_iff_forall_finpartition k

/-- `ℕ∞`-valued formulation of the Nash--Williams--Tutte spanning-tree packing theorem: for a
finite connected simple graph `G`, `k ≤ G.spanningTreePackingNumber` if and only if every vertex
partition `π` of `Finset.univ` has at least `k * (π.parts.card - 1)` crossing edges. -/
theorem nash_williams_tutte_number {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) :
    (k : ℕ∞) ≤ G.spanningTreePackingNumber ↔
      ∀ π : Finpartition (Finset.univ : Finset V),
        k * (π.parts.card - 1) ≤ (G.crossingEdgeFinset π).card :=
  hG.le_spanningTreePackingNumber_iff_forall_finpartition k

end NashWilliamsTutte

section SpanningTreePacking

private lemma ceil_add_one_div_two_pos (n : ℕ) : 1 ≤ Nat.ceil (((n : ℝ) + 1) / 2) := by
  rw [show ((n : ℝ) + 1) / 2 = (((n : ℤ) + 1 : ℤ) : ℝ) / 2 by push_cast; ring]
  exact nat_ceil_div_two_pos (by omega)

private lemma connected_of_biregular_stp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V) (hk : 1 ≤ k)
    (hka : 2 * k ≤ a) (hkb : 2 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (k : ℝ) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ))) :
    G.Connected := by
  have hm₁ : 1 ≤ Nat.ceil (((b : ℝ) + 1) / 2) := ceil_add_one_div_two_pos b
  have hm₂ : 1 ≤ Nat.ceil (((a : ℝ) + 1) / 2) := ceil_add_one_div_two_pos a
  have hm₁R : (0 : ℝ) < (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂R : (0 : ℝ) < (Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) := Nat.cast_pos.mpr hm₂
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm_pos : 0 < (k : ℝ) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
      (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ)) := by positivity
  have hzero : (((1 : ℕ) : ℝ) - 1) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
      (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ)) = 0 := by norm_num
  have hlam1 : G.adjEigenvalues ⟨1, hcard⟩ <
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (((1 : ℕ) : ℝ) - 1) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ)) := by
    rw [hzero, sub_zero]
    linarith
  have hec1 := edge_connectivity_of_biregular_lt_simplified h hcard
    (by omega : 1 ≤ a) (by omega : 1 ≤ b) hlam1
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact hec1.connected one_ne_zero

private lemma two_le_card_small_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V))
    {k : ℕ} (hk : 1 ≤ k)
    (hcross : (G.crossingEdgeFinset π).card < k * (π.parts.card - 1)) :
    2 ≤ (π.parts.filter fun P ↦ (G.edgeBoundaryFinset P).card ≤ 2 * k - 1).card := by
  set P_small := π.parts.filter fun P ↦ (G.edgeBoundaryFinset P).card ≤ 2 * k - 1
  set P_large := π.parts \ P_small
  have hsub_small : P_small ⊆ π.parts := Finset.filter_subset _ _
  have hsub_large : P_large ⊆ π.parts := Finset.sdiff_subset
  have hsplit : P_small.card + P_large.card = π.parts.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub_small
  by_contra hlt
  have hsmall_le : P_small.card ≤ 1 := by omega
  have hpred_le : π.parts.card - 1 ≤ P_large.card := by omega
  have hlarge_ge : ∀ P ∈ P_large, 2 * k ≤ (G.edgeBoundaryFinset P).card := by
    intro P hP
    rw [Finset.mem_sdiff] at hP
    have hnot : ¬ (G.edgeBoundaryFinset P).card ≤ 2 * k - 1 := by
      intro hle
      exact hP.2 (Finset.mem_filter.mpr ⟨hP.1, hle⟩)
    omega
  have hsum_large : 2 * k * P_large.card ≤ ∑ P ∈ P_large, (G.edgeBoundaryFinset P).card := by
    calc
      2 * k * P_large.card = ∑ _P ∈ P_large, 2 * k := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ P_large, (G.edgeBoundaryFinset P).card := Finset.sum_le_sum hlarge_ge
  have hsum_le : ∑ P ∈ P_large, (G.edgeBoundaryFinset P).card ≤
      ∑ P ∈ π.parts, (G.edgeBoundaryFinset P).card :=
    Finset.sum_le_sum_of_subset hsub_large
  have hdouble := G.two_mul_card_crossingEdgeFinset_eq_sum_card_edgeBoundaryFinset π
  have hmul : 2 * (k * (π.parts.card - 1)) ≤ 2 * k * P_large.card := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left (2 * k) hpred_le
  omega

private lemma compl_nonempty_of_mem_sub_parts {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {S : Finset (Finset V)}
    (hsub : S ⊆ π.parts) (hS : 2 ≤ S.card) {P : Finset V} (hP : P ∈ S) :
    Pᶜ.Nonempty := by
  have herase_pos : 0 < (S.erase P).card := by
    rw [Finset.card_erase_of_mem hP]
    omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp herase_pos
  rw [Finset.mem_erase] at hQ
  obtain ⟨v, hvQ⟩ := π.nonempty_of_mem_parts (hsub hQ.2)
  have hdisj : Disjoint Q P := π.disjoint (hsub hQ.2) (hsub hP) hQ.1
  exact ⟨v, Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hvQ)⟩

private lemma card_mul_le_of_sub_parts_inter {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {S : Finset (Finset V)}
    (hsub : S ⊆ π.parts) (U : Finset V) {m : ℕ}
    (hm : ∀ P ∈ S, m ≤ (P ∩ U).card) :
    S.card * m ≤ U.card := by
  have hpw : (S : Set (Finset V)).PairwiseDisjoint (fun P ↦ P ∩ U) := by
    intro P₁ hP₁ P₂ hP₂ hne
    exact (π.disjoint (hsub hP₁) (hsub hP₂) hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hbi_sub : S.biUnion (fun P ↦ P ∩ U) ⊆ U := by
    intro v hv
    obtain ⟨P, -, hvP⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp hvP).2
  calc
    S.card * m = ∑ _P ∈ S, m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ S, (P ∩ U).card := Finset.sum_le_sum hm
    _ = (S.biUnion fun P ↦ P ∩ U).card := (Finset.card_biUnion hpw).symm
    _ ≤ U.card := Finset.card_le_card hbi_sub

private lemma sum_edgeBoundary_small_parts_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V) (hk : 1 ≤ k)
    (hka : 2 * k ≤ a) (hkb : 2 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (k : ℝ) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ)))
    {π : Finpartition (Finset.univ : Finset V)} {S : Finset (Finset V)}
    (hsub : S ⊆ π.parts) (hp2 : 2 ≤ S.card)
    (hcut : ∀ P ∈ S, (G.edgeBoundaryFinset P).card ≤ 2 * k - 1) :
    2 * ((S.card : ℝ) - 1) * (k : ℝ) ≤ ∑ P ∈ S, ((G.edgeBoundaryFinset P).card : ℝ) := by
  let m₁ : ℕ := Nat.ceil (((b : ℝ) + 1) / 2)
  let m₂ : ℕ := Nat.ceil (((a : ℝ) + 1) / 2)
  have hm₁ : 1 ≤ m₁ := ceil_add_one_div_two_pos b
  have hm₂ : 1 ≤ m₂ := ceil_add_one_div_two_pos a
  have hpart : ∀ P ∈ S, m₁ ≤ (P ∩ X).card ∧ m₁ ≤ (X \ (P ∩ X)).card ∧
      m₂ ≤ (P ∩ Y).card ∧ m₂ ≤ (Y \ (P ∩ Y)).card := fun P hP ↦
    biregular_cut_part_bounds h (by omega : 1 ≤ 2 * k) hka hkb
      (π.nonempty_of_mem_parts (hsub hP)) (compl_nonempty_of_mem_sub_parts hsub hp2 hP)
      (hcut P hP)
  have hpx : S.card * m₁ ≤ X.card :=
    card_mul_le_of_sub_parts_inter hsub X fun P hP ↦ (hpart P hP).1
  have hpy : S.card * m₂ ≤ Y.card :=
    card_mul_le_of_sub_parts_inter hsub Y fun P hP ↦ (hpart P hP).2.2.1
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hsq_pos : 0 < Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by positivity
  have hgap_ge : (k : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩ := by
    rw [mul_comm (m₁ : ℝ) (m₂ : ℝ)]
    change (k : ℝ) / Real.sqrt ((m₂ : ℝ) * (m₁ : ℝ)) ≤ _
    linarith
  have hgap : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have hnn : 0 ≤ (k : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by positivity
    linarith
  have hk_le : (k : ℝ) ≤
      (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := (div_le_iff₀ hsq_pos).mp hgap_ge
  have hp_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_nn : (0 : ℝ) ≤ 2 * (((S.card : ℝ) - 1) / (S.card : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
    positivity
  have hterm : ∀ P ∈ S,
      2 * (((S.card : ℝ) - 1) / (S.card : ℝ)) * (k : ℝ) ≤
        ((G.edgeBoundaryFinset P).card : ℝ) := by
    intro P hP
    obtain ⟨h1, h2, h3, h4⟩ := hpart P hP
    have hratio := biregular_cut_ge_ratio h hcard hm₁ hm₂ (by omega : 1 ≤ S.card)
      hpx hpy hgap P h1 h2 h3 h4
    have hmul := mul_le_mul_of_nonneg_left hk_le hp1_nn
    linarith
  have hsum := Finset.sum_le_sum hterm
  have heq_lhs : ∑ _P ∈ S, 2 * (((S.card : ℝ) - 1) / (S.card : ℝ)) * (k : ℝ) =
      2 * ((S.card : ℝ) - 1) * (k : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (S.card : ℝ) * (2 * (((S.card : ℝ) - 1) / (S.card : ℝ)) * (k : ℝ))
        = 2 * ((S.card : ℝ) * (((S.card : ℝ) - 1) / (S.card : ℝ))) * (k : ℝ) := by ring
      _ = 2 * ((S.card : ℝ) - 1) * (k : ℝ) := by rw [mul_div_cancel₀ _ hp_pos.ne']
  linarith

/-- Sufficient spectral gap condition for a `k`-spanning-tree packing in an `(a, b)`-biregular
bipartite graph with `a, b ≥ 2 * k`: if `λ₂ ≤ √(ab) - k / √(⌈(a+1)/2⌉ * ⌈(b+1)/2⌉)`, then `G`
admits `k` pairwise edge-disjoint spanning trees. -/
theorem spanning_tree_packing_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : 2 * k ≤ a) (hkb : 2 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (k : ℝ) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ))) :
    G.HasSpanningTreePacking k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact SimpleGraph.hasSpanningTreePacking_zero G
  have hG : G.Connected := connected_of_biregular_stp h hcard hk hka hkb hlam
  by_contra hnot
  rw [nash_williams_tutte_theorem hG k] at hnot
  push Not at hnot
  obtain ⟨π, hcross⟩ := hnot
  let P_small := π.parts.filter fun P ↦ (G.edgeBoundaryFinset P).card ≤ 2 * k - 1
  let P_large := π.parts \ P_small
  have hsub_small : P_small ⊆ π.parts := Finset.filter_subset _ _
  have hp2 : 2 ≤ P_small.card := two_le_card_small_parts π hk hcross
  have hcut_small : ∀ P ∈ P_small, (G.edgeBoundaryFinset P).card ≤ 2 * k - 1 := fun P hP ↦
    (Finset.mem_filter.mp hP).2
  have hsum_small := sum_edgeBoundary_small_parts_ge h hcard hk hka hkb hlam hsub_small hp2
    hcut_small
  have hsum_large : 2 * (P_large.card : ℝ) * (k : ℝ) ≤
      ∑ P ∈ P_large, ((G.edgeBoundaryFinset P).card : ℝ) := by
    have hlarge_ge : ∀ P ∈ P_large, 2 * (k : ℝ) ≤ ((G.edgeBoundaryFinset P).card : ℝ) := by
      intro P hP
      rw [Finset.mem_sdiff] at hP
      have hnot_le : ¬ (G.edgeBoundaryFinset P).card ≤ 2 * k - 1 := fun hle ↦
        hP.2 (Finset.mem_filter.mpr ⟨hP.1, hle⟩)
      exact_mod_cast (by omega : 2 * k ≤ (G.edgeBoundaryFinset P).card)
    have hsum := Finset.sum_le_sum hlarge_ge
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hsplit_card : P_small.card + P_large.card = π.parts.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub_small
  have hparts_ge2 : 2 ≤ π.parts.card := by omega
  have hsplit_sum :
      (∑ P ∈ P_small, ((G.edgeBoundaryFinset P).card : ℝ)) +
          ∑ P ∈ P_large, ((G.edgeBoundaryFinset P).card : ℝ) =
        ∑ P ∈ π.parts, ((G.edgeBoundaryFinset P).card : ℝ) := by
    have hdisj : Disjoint P_small P_large := Finset.disjoint_sdiff
    rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset hsub_small]
  have hdoubleR : ∑ P ∈ π.parts, ((G.edgeBoundaryFinset P).card : ℝ) =
      2 * ((G.crossingEdgeFinset π).card : ℝ) := by
    exact_mod_cast (G.two_mul_card_crossingEdgeFinset_eq_sum_card_edgeBoundaryFinset π).symm
  have hsplit_cardR : (P_small.card : ℝ) + (P_large.card : ℝ) = (π.parts.card : ℝ) := by
    exact_mod_cast hsplit_card
  have hcrossR : ((G.crossingEdgeFinset π).card : ℝ) <
      (k : ℝ) * ((π.parts.card : ℝ) - 1) := by
    have hlt : ((G.crossingEdgeFinset π).card : ℝ) < ((k * (π.parts.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcross
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ π.parts.card), Nat.cast_one] at hlt
  have hcomb : 2 * ((π.parts.card : ℝ) - 1) * (k : ℝ) =
      2 * ((P_small.card : ℝ) - 1) * (k : ℝ) + 2 * (P_large.card : ℝ) * (k : ℝ) := by
    rw [← hsplit_cardR]
    ring
  linarith

/-- `ℕ∞`-valued spanning-tree packing bound for an `(a, b)`-biregular bipartite graph with
`a, b ≥ 2 * k`: if `λ₂ ≤ √(ab) - k / √(⌈(a+1)/2⌉ * ⌈(b+1)/2⌉)`, then
`(k : ℕ∞) ≤ G.spanningTreePackingNumber`. -/
theorem spanning_tree_packing_number_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : 2 * k ≤ a) (hkb : 2 * k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (k : ℝ) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ))) :
    (k : ℕ∞) ≤ G.spanningTreePackingNumber :=
  (SimpleGraph.hasSpanningTreePacking_iff_le_spanningTreePackingNumber G).mp
    (spanning_tree_packing_of_biregular h hcard hka hkb hlam)

end SpanningTreePacking

end Papers.arxiv_2404_06685
