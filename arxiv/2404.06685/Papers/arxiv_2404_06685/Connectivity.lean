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

public import Papers.arxiv_2404_06685.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edge and Vertex Connectivity of Biregular Bipartite Graphs (`arXiv:2404.06685v1`)

This module formalizes the spectral edge-connectivity and vertex-connectivity theorems for
`(a, b)`-biregular bipartite graphs from Section 2 and Section 3.1 of Fan--Gu--Lin
(`arXiv:2404.06685v1`, *Spectral expansion properties of pseudorandom bipartite graphs*).

## Main declarations

- **Cut part-size lower bounds**:
  `Papers.arxiv_2404_06685.biregular_cut_part_bounds`.
- **Edge connectivity bounds**:
  `Papers.arxiv_2404_06685.edge_connectivity_of_biregular_lt_formula`,
  `Papers.arxiv_2404_06685.edge_connectivity_ge_of_biregular_lt_formula`,
  `Papers.arxiv_2404_06685.edge_connectivity_of_biregular_lt_simplified`,
  `Papers.arxiv_2404_06685.edge_connectivity_ge_of_biregular_lt_simplified`.
- **Vertex connectivity bounds**:
  `Papers.arxiv_2404_06685.vertex_connectivity_of_biregular`,
  `Papers.arxiv_2404_06685.vertex_connectivity_ge_of_biregular`.

## Source correspondence

Formalizes Theorem `\label{thm:edge-conn}` (`\eqref{kappa1}` and `\eqref{kappa2}`,
`main.tex`, lines 111--123; proof lines 212--262) and
Theorem `\label{thm:conn}` (`\eqref{eqn:kcon}`, `main.tex`,
lines 131--137; proof lines 266--310).

## Formalization Notes

None in this module (the theorem statements hold under the stated hypotheses).
-/

public section

namespace Papers.arxiv_2404_06685

open SimpleGraph Finset

section CutPartBounds

private lemma card_inter_add_sdiff_inter {V : Type*} [DecidableEq V] (A U : Finset V) :
    (A ∩ U).card + (U \ (A ∩ U)).card = U.card := by
  rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset Finset.inter_subset_right]

private lemma biregular_cut_left_lower {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hk : 1 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    {A : Finset V} (hA : A.Nonempty)
    (hcut : (G.edgeBoundaryFinset A).card ≤ k - 1) :
    Nat.ceil (((b : ℝ) + 1) / 2) ≤ (A ∩ X).card := by
  set S := A ∩ X
  set T := A ∩ Y
  have hdeg := card_edgeBoundaryFinset_add_two_mul_bipartiteEdgeCount h A
  change (G.edgeBoundaryFinset A).card + 2 * G.bipartiteEdgeCount S T =
    a * S.card + b * T.card at hdeg
  have hrect := bipartiteEdgeCount_le_card_mul G S T
  have hS_ne : S.Nonempty := by
    by_contra hSe
    rw [Finset.not_nonempty_iff_eq_empty] at hSe
    have hT_ne : T.Nonempty := by
      obtain ⟨v, hv⟩ := hA
      rcases Finset.mem_union.mp (h.union_eq_univ ▸ Finset.mem_univ v) with hvX | hvY
      · exact False.elim (Finset.notMem_empty v (hSe ▸ Finset.mem_inter.mpr ⟨hv, hvX⟩))
      · exact ⟨v, Finset.mem_inter.mpr ⟨hv, hvY⟩⟩
    have hS0 : S.card = 0 := Finset.card_eq_zero.mpr hSe
    have h1 : k ≤ b * T.card := le_trans hkb (Nat.le_mul_of_pos_right b hT_ne.card_pos)
    simp only [hS0, mul_zero, zero_mul, zero_add] at hrect hdeg; omega
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hT0 : T.card = 0 := Finset.card_eq_zero.mpr hTe
    have h1 : k ≤ a * S.card := le_trans hka (Nat.le_mul_of_pos_right a hS_ne.card_pos)
    simp only [hT0, mul_zero, add_zero] at hrect hdeg; omega
  by_contra hlt
  rw [ceil_add_one_div_two_le_iff, not_le] at hlt
  have h2S : 2 * S.card ≤ b := by omega
  have h2ST : 2 * (S.card * T.card) ≤ b * T.card := by nlinarith
  have hk_le : k ≤ a * S.card := le_trans hka (Nat.le_mul_of_pos_right a hS_ne.card_pos)
  omega

private lemma compl_inter_eq_sdiff_inter {V : Type*} [Fintype V] [DecidableEq V]
    (A U : Finset V) : Aᶜ ∩ U = U \ (A ∩ U) := by
  ext v; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]; tauto

/-- Lower bounds on all four bipartite cut parts `(A ∩ X)`, `X \ (A ∩ X)`, `(A ∩ Y)`, and
`Y \ (A ∩ Y)` when a nonempty proper subset `A` has edge boundary of size at most `k - 1`
in an `(a, b)`-biregular graph with `1 ≤ k ≤ a, b`. -/
theorem biregular_cut_part_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hk : 1 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    {A : Finset V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hcut : (G.edgeBoundaryFinset A).card ≤ k - 1) :
    Nat.ceil (((b : ℝ) + 1) / 2) ≤ (A ∩ X).card ∧
      Nat.ceil (((b : ℝ) + 1) / 2) ≤ (X \ (A ∩ X)).card ∧
      Nat.ceil (((a : ℝ) + 1) / 2) ≤ (A ∩ Y).card ∧
      Nat.ceil (((a : ℝ) + 1) / 2) ≤ (Y \ (A ∩ Y)).card := by
  have hcutc : (G.edgeBoundaryFinset Aᶜ).card ≤ k - 1 := by rwa [edgeBoundaryFinset_compl]
  refine ⟨biregular_cut_left_lower h hk hka hkb hA hcut, ?_,
    biregular_cut_left_lower h.symm hk hkb hka hA hcut, ?_⟩
  · simpa only [compl_inter_eq_sdiff_inter] using
      biregular_cut_left_lower h hk hka hkb hAc hcutc
  · simpa only [compl_inter_eq_sdiff_inter] using
      biregular_cut_left_lower h.symm hk hkb hka hAc hcutc

private lemma gap_mul_two_rad_le_card_mul_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b m₁ m₂ : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hXpos : 0 < X.card) (hYpos : 0 < Y.card)
    (hgap : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)))
    (A : Finset V) (h1 : m₁ ≤ (A ∩ X).card) (h2 : m₁ ≤ (X \ (A ∩ X)).card)
    (h3 : m₂ ≤ (A ∩ Y).card) (h4 : m₂ ≤ (Y \ (A ∩ Y)).card) :
    (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        (2 * Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
          (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)))) ≤
      ((G.edgeBoundaryFinset A).card : ℝ) * Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) := by
  have hcut := biregular_cut_ge_min h hcard hm₁ hm₂ hgap A h1 h2 h3 h4
  have hrxy_pos : 0 < Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hXpos) (Nat.cast_pos.mpr hYpos))
  have hmul := mul_le_mul_of_nonneg_right hcut hrxy_pos.le
  have hrxy_ne : Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) ≠ 0 := hrxy_pos.ne'
  have heq : 2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) /
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
      Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) * (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ))) *
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) =
      (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        (2 * Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
          (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)))) := by field_simp
  linarith

end CutPartBounds

section EdgeConnectivity

private lemma ceil_add_one_div_two_pos (n : ℕ) : 1 ≤ Nat.ceil (((n : ℝ) + 1) / 2) := by
  rw [show ((n : ℝ) + 1) / 2 = (((n : ℤ) + 1 : ℤ) : ℝ) / 2 by push_cast; ring]
  exact nat_ceil_div_two_pos (by omega)

private lemma cast_le_sub_one {c k : ℕ} (hk : 1 ≤ k) (hc : c ≤ k - 1) :
    (c : ℝ) ≤ (k : ℝ) - 1 := by
  have h : (c : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc
  rwa [Nat.cast_sub hk, Nat.cast_one] at h

private lemma exists_cut_of_not_isEdgeConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hnot : ¬ G.IsEdgeConnected k) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧ (G.edgeBoundaryFinset A).card ≤ k - 1 := by
  rw [SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset] at hnot
  push Not at hnot; obtain ⟨A, hA, hAc, hcut_lt⟩ := hnot
  exact ⟨A, hA, hAc, Nat.le_sub_one_of_lt hcut_lt⟩

/-- Sufficient spectral gap condition for `k`-edge-connectivity of an `(a, b)`-biregular
bipartite graph (sharp bipartition-size form). -/
theorem edge_connectivity_of_biregular_lt_formula {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : k ≤ a) (hkb : k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ <
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (((k : ℝ) - 1) * Real.sqrt ((X.card : ℝ) * (Y.card : ℝ))) /
          (2 * Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ) *
            ((X.card : ℝ) - (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ)) *
            ((Y.card : ℝ) - (Nat.ceil (((a : ℝ) + 1) / 2) : ℝ))))) :
    G.IsEdgeConnected k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact SimpleGraph.IsEdgeConnected.zero
  by_contra hnot
  obtain ⟨A, hA, hAc, hcut⟩ := exists_cut_of_not_isEdgeConnected hnot
  obtain ⟨h1, h2, h3, h4⟩ := biregular_cut_part_bounds h hk hka hkb hA hAc hcut
  set m₁ : ℕ := Nat.ceil (((b : ℝ) + 1) / 2)
  set m₂ : ℕ := Nat.ceil (((a : ℝ) + 1) / 2)
  have hm₁ : 1 ≤ m₁ := ceil_add_one_div_two_pos b
  have hm₂ : 1 ≤ m₂ := ceil_add_one_div_two_pos a
  have hXsum := card_inter_add_sdiff_inter A X
  have hYsum := card_inter_add_sdiff_inter A Y
  have hxm : (0 : ℝ) < (X.card : ℝ) - (m₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hym : (0 : ℝ) < (Y.card : ℝ) - (m₂ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hsq_eq : (m₂ : ℝ) * (m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) * ((Y.card : ℝ) - (m₂ : ℝ)) =
      (m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) * (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)) := by ring
  rw [hsq_eq] at hlam
  set rxy : ℝ := Real.sqrt ((X.card : ℝ) * (Y.card : ℝ))
  set rad : ℝ := Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
    (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)))
  have hrxy_pos : 0 < rxy := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega)))
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (mul_pos (mul_pos
    (mul_pos (Nat.cast_pos.mpr hm₁) hxm) (Nat.cast_pos.mpr hm₂)) hym)
  have hgap : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
    have : 0 ≤ (((k : ℝ) - 1) * rxy) / (2 * rad) := by positivity
    linarith
  have h1_mul : ((k : ℝ) - 1) * rxy <
      (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) * (2 * rad) :=
    (div_lt_iff₀ (by positivity)).mp (by linarith)
  have h2_mul := gap_mul_two_rad_le_card_mul_sqrt h hcard hm₁ hm₂ (by omega) (by omega) hgap
    A h1 h2 h3 h4
  have hlt_cut : (k : ℝ) - 1 < ((G.edgeBoundaryFinset A).card : ℝ) :=
    lt_of_mul_lt_mul_right (h1_mul.trans_le h2_mul) hrxy_pos.le
  have hcutR := cast_le_sub_one hk hcut
  linarith

/-- `ℕ∞`-valued edge-connectivity version of `edge_connectivity_of_biregular_lt_formula`. -/
theorem edge_connectivity_ge_of_biregular_lt_formula {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : k ≤ a) (hkb : k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ <
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (((k : ℝ) - 1) * Real.sqrt ((X.card : ℝ) * (Y.card : ℝ))) /
          (2 * Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
            (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ) *
            ((X.card : ℝ) - (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ)) *
            ((Y.card : ℝ) - (Nat.ceil (((a : ℝ) + 1) / 2) : ℝ))))) :
    (k : ℕ∞) ≤ G.edgeConnectivity :=
  SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mp
    (edge_connectivity_of_biregular_lt_formula h hcard hka hkb hlam)

/-- Sufficient spectral gap condition for `k`-edge-connectivity of an `(a, b)`-biregular
bipartite graph (simplified degree-only form). -/
theorem edge_connectivity_of_biregular_lt_simplified {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : k ≤ a) (hkb : k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ <
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        ((k : ℝ) - 1) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ))) :
    G.IsEdgeConnected k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact SimpleGraph.IsEdgeConnected.zero
  by_contra hnot
  obtain ⟨A, hA, hAc, hcut⟩ := exists_cut_of_not_isEdgeConnected hnot
  obtain ⟨h1, h2, h3, h4⟩ := biregular_cut_part_bounds h hk hka hkb hA hAc hcut
  set m₁ : ℕ := Nat.ceil (((b : ℝ) + 1) / 2)
  set m₂ : ℕ := Nat.ceil (((a : ℝ) + 1) / 2)
  have hm₁ : 1 ≤ m₁ := ceil_add_one_div_two_pos b
  have hm₂ : 1 ≤ m₂ := ceil_add_one_div_two_pos a
  have hXsum := card_inter_add_sdiff_inter A X
  have hYsum := card_inter_add_sdiff_inter A Y
  have hsq_pos : 0 < Real.sqrt ((m₂ : ℝ) * (m₁ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm₂) (Nat.cast_pos.mpr hm₁))
  have hgap : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
    have : 0 ≤ ((k : ℝ) - 1) / Real.sqrt ((m₂ : ℝ) * (m₁ : ℝ)) := by positivity
    linarith
  have hratio := biregular_cut_ge_ratio h hcard hm₁ hm₂ (p := 2) (by omega)
    (by omega) (by omega) hgap A h1 h2 h3 h4
  have hratio' : (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
      Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) ≤ ((G.edgeBoundaryFinset A).card : ℝ) := by
    have hcoef : (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    nlinarith
  have hstep := (div_lt_iff₀ hsq_pos).mp (by linarith : ((k : ℝ) - 1) /
    Real.sqrt ((m₂ : ℝ) * (m₁ : ℝ)) <
    Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩)
  rw [mul_comm (m₂ : ℝ) (m₁ : ℝ)] at hstep
  have hcutR := cast_le_sub_one hk hcut
  linarith

/-- `ℕ∞`-valued edge-connectivity version of `edge_connectivity_of_biregular_lt_simplified`. -/
theorem edge_connectivity_ge_of_biregular_lt_simplified {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hka : k ≤ a) (hkb : k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ <
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        ((k : ℝ) - 1) / Real.sqrt ((Nat.ceil (((a : ℝ) + 1) / 2) : ℝ) *
          (Nat.ceil (((b : ℝ) + 1) / 2) : ℝ))) :
    (k : ℕ∞) ≤ G.edgeConnectivity :=
  SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mp
    (edge_connectivity_of_biregular_lt_simplified h hcard hka hkb hlam)

end EdgeConnectivity

section VertexConnectivity

private lemma mul_sub_sub_one_mul_max_pos {a b k : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b) :
    0 < (a : ℝ) * (b : ℝ) - ((k : ℝ) - 1) * ((max a b : ℕ) : ℝ) := by
  have hnat : (k - 1) * max a b < a * b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · rw [max_eq_left hba, mul_comm a b]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hltR : ((k - 1 : ℕ) : ℝ) * ((max a b : ℕ) : ℝ) < (a : ℝ) * (b : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hltR
  linarith

private lemma add_one_le_card_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b) :
    (k : ℕ∞) + 1 ≤ ENat.card V := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hX, hY⟩ := h.nonempty_parts (by omega) (by omega)
  have haY : a ≤ Y.card := h.card_le_right hX
  have hbX : b ≤ X.card := h.card_le_left hY
  have hsum : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint h.disjoint, h.union_eq_univ, Finset.card_univ]
  rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : k + 1 ≤ Fintype.card V)

private lemma card_part_ge_of_left_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y W C : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b)
    (hclosed : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → y ∈ W)
    (hCX : (C ∩ X).Nonempty) :
    a - (W ∩ Y).card ≤ (C ∩ Y).card := by
  obtain ⟨u, hu⟩ := hCX; rw [Finset.mem_inter] at hu
  have hsub : G.neighborFinset u ⊆ (C ∩ Y) ∪ (W ∩ Y) := by
    intro y hy
    rw [mem_neighborFinset] at hy
    have hyY : y ∈ Y := h.isBipartiteWith.mem_of_mem_adj hu.2 hy
    by_cases hyC : y ∈ C
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyC, hyY⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hclosed u hu.1 y hyC hy, hyY⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree, h.degree_left u hu.2] at hcard
  omega

private lemma card_parts_ge_of_closed_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y W C : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hC : C.Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → y ∈ W)
    (hk1 : (W ∩ X).card < b) (hk2 : (W ∩ Y).card < a) :
    b - (W ∩ X).card ≤ (C ∩ X).card ∧ a - (W ∩ Y).card ≤ (C ∩ Y).card := by
  obtain ⟨u₀, hu₀⟩ := hC
  rcases Finset.mem_union.mp (h.union_eq_univ ▸ Finset.mem_univ u₀) with hu₀X | hu₀Y
  · have haY := card_part_ge_of_left_nonempty h hclosed ⟨u₀, Finset.mem_inter.mpr ⟨hu₀, hu₀X⟩⟩
    exact ⟨card_part_ge_of_left_nonempty h.symm hclosed (Finset.card_pos.mp (by omega)), haY⟩
  · have hbX :=
      card_part_ge_of_left_nonempty h.symm hclosed ⟨u₀, Finset.mem_inter.mpr ⟨hu₀, hu₀Y⟩⟩
    exact ⟨hbX, card_part_ge_of_left_nonempty h hclosed (Finset.card_pos.mp (by omega))⟩

private lemma edgeBoundary_subset_of_closed_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W C : Finset V}
    (hdisj : Disjoint C W) (hclosed : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → y ∈ W) :
    G.edgeBoundaryFinset C ⊆ G.edgeBoundaryFinset W := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [sym2_mem_edgeBoundaryFinset_iff] at he ⊢
    rcases he with ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact ⟨hxy, Or.inr ⟨hclosed x hx y hy hxy, Finset.disjoint_left.mp hdisj hx⟩⟩
    · exact ⟨hxy, Or.inl ⟨hclosed y hy x hx hxy.symm, Finset.disjoint_left.mp hdisj hy⟩⟩

private lemma disjoint_edgeBoundary_of_closed_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W A₁ A₂ : Finset V}
    (hdisj12 : Disjoint A₁ A₂) (hdisj2W : Disjoint A₂ W)
    (hclosed1 : ∀ x ∈ A₁, ∀ y ∉ A₁, G.Adj x y → y ∈ W) :
    Disjoint (G.edgeBoundaryFinset A₁) (G.edgeBoundaryFinset A₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [sym2_mem_edgeBoundaryFinset_iff] at he1 he2
    rcases he1.2 with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩
    · have hyW : y ∈ W := hclosed1 x hx1 y hy1 he1.1
      rcases he2.2 with ⟨hx2, _⟩ | ⟨hy2, _⟩
      · exact Finset.disjoint_left.mp hdisj12 hx1 hx2
      · exact Finset.disjoint_left.mp hdisj2W hy2 hyW
    · have hxW : x ∈ W := hclosed1 y hy1 x hx1 he1.1.symm
      rcases he2.2 with ⟨hx2, _⟩ | ⟨hy2, _⟩
      · exact Finset.disjoint_left.mp hdisj2W hx2 hxW
      · exact Finset.disjoint_left.mp hdisj12 hy1 hy2

private lemma part_sdiff_lower {V : Type*} [DecidableEq V] {B B' W U : Finset V} {m : ℕ}
    (hBB' : Disjoint B B') (hBW : Disjoint B W) (hB'W : Disjoint B' W)
    (hm : m ≤ (B' ∩ U).card) :
    m + (W ∩ U).card ≤ (U \ (B ∩ U)).card := by
  have hsub : (B' ∩ U) ∪ (W ∩ U) ⊆ U \ (B ∩ U) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter]
    rcases Finset.mem_union.mp hx with hxB' | hxW
    · rw [Finset.mem_inter] at hxB'
      exact ⟨hxB'.2, fun hB ↦ Finset.disjoint_left.mp hBB' hB.1 hxB'.1⟩
    · rw [Finset.mem_inter] at hxW
      exact ⟨hxW.2, fun hB ↦ Finset.disjoint_left.mp hBW hB.1 hxW.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint
    (hB'W.mono Finset.inter_subset_left Finset.inter_subset_left)] at hcard
  omega

private lemma exists_balanced_component_of_not_preconnected {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    {s : Set V} (hs : s.encard < k) (hnp : ¬ (G.induce sᶜ).Preconnected) :
    ∃ W B : Finset V,
      (W ∩ X).card + (W ∩ Y).card ≤ k - 1 ∧
      2 * (G.edgeBoundaryFinset B).card ≤ a * (W ∩ X).card + b * (W ∩ Y).card ∧
      B.Nonempty ∧ Bᶜ.Nonempty ∧
      b - (W ∩ X).card ≤ (B ∩ X).card ∧
      (b - (W ∩ X).card) + (W ∩ X).card ≤ (X \ (B ∩ X)).card ∧
      a - (W ∩ Y).card ≤ (B ∩ Y).card ∧
      (a - (W ∩ Y).card) + (W ∩ Y).card ≤ (Y \ (B ∩ Y)).card := by
  classical
  let W : Finset V := Finset.univ.filter (· ∈ s)
  have hWs : (W : Set V) = s := by ext x; simp [W]
  have hWcard : W.card ≤ k - 1 := by
    rw [← hWs, Set.encard_coe_eq_coe_finsetCard] at hs
    exact Nat.le_sub_one_of_lt (by exact_mod_cast hs)
  have hWsplit : (W ∩ X).card + (W ∩ Y).card = W.card := by
    have hdisj : Disjoint (W ∩ X) (W ∩ Y) :=
      h.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      h.union_eq_univ, Finset.inter_univ]
  have hk1_lt : (W ∩ X).card < b := by omega
  have hk2_lt : (W ∩ Y).card < a := by omega
  rw [Preconnected] at hnp; push Not at hnp; obtain ⟨u₀, v₀, hnr⟩ := hnp
  let A₁ : Finset V :=
    Finset.univ.filter fun x ↦ ∃ hx : x ∈ sᶜ, (G.induce sᶜ).Reachable u₀ ⟨x, hx⟩
  let A₂ : Finset V := (Finset.univ \ W) \ A₁
  have hA₁_sub : A₁ ⊆ Finset.univ \ W := by
    intro x hx
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hW ↦ hx.1 (Finset.mem_filter.mp hW).2⟩
  have hA₁_ne : A₁.Nonempty :=
    ⟨u₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, Reachable.refl u₀⟩⟩
  have hA₂_ne : A₂.Nonempty := by
    refine ⟨v₀.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hW ↦ v₀.2 (Finset.mem_filter.mp hW).2⟩, ?_⟩⟩
    intro hv₁
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁
    exact hnr hv₁.2
  have hdisj12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (Finset.mem_sdiff.mp hx₂).2 hx₁
  have hdisj1W : Disjoint A₁ W := Finset.disjoint_left.mpr fun _ hx₁ hxW ↦
    (Finset.mem_sdiff.mp (hA₁_sub hx₁)).2 hxW
  have hdisj2W : Disjoint A₂ W := Finset.disjoint_left.mpr fun _ hx₂ hxW ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx₂).1).2 hxW
  have hclosed1 : ∀ x ∈ A₁, ∀ y ∉ A₁, G.Adj x y → y ∈ W := by
    intro x hx₁ y hy₁ hxy
    by_contra hyW
    have hys : y ∈ sᶜ := fun hys ↦ hyW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys⟩)
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
    rcases hx₁ with ⟨hx, hreach⟩
    exact hy₁ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, hys, hreach.trans (induce_adj.mpr hxy).reachable⟩)
  have hclosed2 : ∀ x ∈ A₂, ∀ y ∉ A₂, G.Adj x y → y ∈ W := by
    intro x hx₂ y hy₂ hxy
    by_contra hyW
    have hyA₁ : y ∈ A₁ := by
      by_contra hy_not
      exact hy₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyW⟩, hy_not⟩)
    exact Finset.disjoint_left.mp hdisj2W hx₂
      (hclosed1 y hyA₁ x (fun hx₁ ↦ Finset.disjoint_left.mp hdisj12 hx₁ hx₂) hxy.symm)
  have hE_sum : (G.edgeBoundaryFinset A₁).card + (G.edgeBoundaryFinset A₂).card ≤
      (G.edgeBoundaryFinset W).card := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_edgeBoundary_of_closed_components hdisj12 hdisj2W hclosed1)]
    exact Finset.card_le_card (Finset.union_subset
      (edgeBoundary_subset_of_closed_component hdisj1W hclosed1)
      (edgeBoundary_subset_of_closed_component hdisj2W hclosed2))
  have hW_deg := card_edgeBoundaryFinset_add_two_mul_bipartiteEdgeCount h W
  have hE_W : (G.edgeBoundaryFinset W).card ≤ a * (W ∩ X).card + b * (W ∩ Y).card := by omega
  have hparts1 := card_parts_ge_of_closed_component h hA₁_ne hclosed1 hk1_lt hk2_lt
  have hparts2 := card_parts_ge_of_closed_component h hA₂_ne hclosed2 hk1_lt hk2_lt
  rcases le_total (G.edgeBoundaryFinset A₁).card (G.edgeBoundaryFinset A₂).card with hle | hle
  · obtain ⟨v, hv⟩ := hA₂_ne
    exact ⟨W, A₁, by omega, by omega, hA₁_ne,
      ⟨v, Finset.mem_compl.mpr fun hv1 ↦ Finset.disjoint_left.mp hdisj12 hv1 hv⟩,
      hparts1.1, part_sdiff_lower hdisj12 hdisj1W hdisj2W hparts2.1,
      hparts1.2, part_sdiff_lower hdisj12 hdisj1W hdisj2W hparts2.2⟩
  · obtain ⟨v, hv⟩ := hA₁_ne
    exact ⟨W, A₂, by omega, by omega, hA₂_ne,
      ⟨v, Finset.mem_compl.mpr fun hv2 ↦ Finset.disjoint_left.mp hdisj12 hv hv2⟩,
      hparts2.1, part_sdiff_lower hdisj12.symm hdisj2W hdisj1W hparts1.1,
      hparts2.2, part_sdiff_lower hdisj12.symm hdisj2W hdisj1W hparts1.2⟩

private lemma linear_cut_le_max_and_prod {a b k k₁ k₂ : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b) (hk12 : k₁ + k₂ ≤ k - 1) :
    a * k₁ + b * k₂ ≤ (k - 1) * max a b ∧
      (a : ℝ) * (b : ℝ) - ((k : ℝ) - 1) * ((max a b : ℕ) : ℝ) ≤
        ((b - k₁ : ℕ) : ℝ) * ((a - k₂ : ℕ) : ℝ) := by
  have hlin : a * k₁ + b * k₂ ≤ (k - 1) * max a b := by
    have : a * k₁ + b * k₂ ≤ max a b * k₁ + max a b * k₂ :=
      Nat.add_le_add (Nat.mul_le_mul_right k₁ (le_max_left a b))
        (Nat.mul_le_mul_right k₂ (le_max_right a b))
    have : (k₁ + k₂) * max a b ≤ (k - 1) * max a b := Nat.mul_le_mul_right (max a b) hk12
    nlinarith
  have hmax_le : (k - 1) * max a b ≤ a * b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact Nat.mul_le_mul_right b (by omega)
    · rw [max_eq_left hba, mul_comm a b]; exact Nat.mul_le_mul_right a (by omega)
  have hprod_nat : a * b - (k - 1) * max a b ≤ (b - k₁) * (a - k₂) := by
    zify [show k₁ ≤ b by omega, show k₂ ≤ a by omega, hmax_le]; nlinarith
  have hcast : ((a * b - (k - 1) * max a b : ℕ) : ℝ) ≤ (((b - k₁) * (a - k₂) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hprod_nat
  rw [Nat.cast_sub hmax_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
    Nat.cast_one] at hcast
  exact ⟨hlin, hcast⟩

private lemma strict_biregular_cut_of_pos_shift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y B : Finset V} {a b m₁ m₂ k₁ k₂ : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hpos12 : 0 < k₁ ∨ 0 < k₂)
    (h2X : 2 * m₁ + k₁ ≤ X.card) (h2Y : 2 * m₂ + k₂ ≤ Y.card)
    (hgap_pos : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩)
    (hB1 : m₁ ≤ (B ∩ X).card) (hB2 : m₁ ≤ (X \ (B ∩ X)).card)
    (hB3 : m₂ ≤ (B ∩ Y).card) (hB4 : m₂ ≤ (Y \ (B ∩ Y)).card) :
    (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) < ((G.edgeBoundaryFinset B).card : ℝ) := by
  have hstrictN : X.card * Y.card < 4 * (X.card - m₁) * (Y.card - m₂) := by
    have hX_sub : X.card + k₁ ≤ 2 * (X.card - m₁) := by omega
    have hY_sub : Y.card + k₂ ≤ 2 * (Y.card - m₂) := by omega
    have hXposN : 0 < X.card := by omega
    have hYposN : 0 < Y.card := by omega
    have hlt_prod : X.card * Y.card < (X.card + k₁) * (Y.card + k₂) := by
      rcases hpos12 with hk1p | hk2p <;> nlinarith
    exact lt_of_lt_of_le hlt_prod (by nlinarith)
  have hstrictR : (X.card : ℝ) * (Y.card : ℝ) <
      4 * ((X.card : ℝ) - (m₁ : ℝ)) * ((Y.card : ℝ) - (m₂ : ℝ)) := by
    have hcast : ((X.card * Y.card : ℕ) : ℝ) <
        ((4 * (X.card - m₁) * (Y.card - m₂) : ℕ) : ℝ) := Nat.cast_lt.mpr hstrictN
    push_cast [show m₁ ≤ X.card by omega, show m₂ ≤ Y.card by omega] at hcast; exact hcast
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  set rxy : ℝ := Real.sqrt ((X.card : ℝ) * (Y.card : ℝ))
  set rad : ℝ := Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
    (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)))
  have hrxy_pos : 0 < rxy := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega)))
  have hsqrt_strict : rxy * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) < 2 * rad := by
    have hsq := Real.sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_right hstrictR (mul_pos hm₁R hm₂R))
    have hlhs : Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ))) =
        rxy * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := Real.sqrt_mul (by positivity) _
    have hrhs : Real.sqrt (4 * ((X.card : ℝ) - (m₁ : ℝ)) * ((Y.card : ℝ) - (m₂ : ℝ)) *
        ((m₁ : ℝ) * (m₂ : ℝ))) = 2 * rad := by
      rw [show 4 * ((X.card : ℝ) - (m₁ : ℝ)) * ((Y.card : ℝ) - (m₂ : ℝ)) *
          ((m₁ : ℝ) * (m₂ : ℝ)) = (2 : ℝ) ^ 2 * ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
            (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ))) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith
  have hmul1 : (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
      Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) * rxy <
      (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) * (2 * rad) := by
    linarith [mul_lt_mul_of_pos_left hsqrt_strict hgap_pos]
  have hmul2 := gap_mul_two_rad_le_card_mul_sqrt h hcard hm₁ hm₂ (by omega) (by omega)
    (sub_nonneg.mp hgap_pos.le) B hB1 hB2 hB3 hB4
  exact lt_of_mul_lt_mul_right (hmul1.trans_le hmul2) hrxy_pos.le

/-- Sufficient spectral gap condition for `k`-vertex-connectivity of an `(a, b)`-biregular
bipartite graph with `a, b ≥ k ≥ 2`. -/
theorem vertex_connectivity_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) /
          (2 * Real.sqrt (((a : ℝ) * (b : ℝ)) -
            ((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)))) :
    G.IsVertexConnected k := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨add_one_le_card_of_biregular h hcard hk hka hkb, fun s hs ↦ ?_⟩
  by_contra hnp
  set rad : ℝ := Real.sqrt ((a : ℝ) * (b : ℝ) - ((k : ℝ) - 1) * ((max a b : ℕ) : ℝ))
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (mul_sub_sub_one_mul_max_pos hk hka hkb)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max a b by omega)
  have hterm_pos : 0 < (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) / (2 * rad) := by positivity
  have hgap_pos : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩ := by linarith
  obtain ⟨W, B, hk12, hBcut, -, -, hB1, hB2, hB3, hB4⟩ :=
    exists_balanced_component_of_not_preconnected h hk hka hkb hs hnp
  set k₁ : ℕ := (W ∩ X).card
  set k₂ : ℕ := (W ∩ Y).card
  set m₁ : ℕ := b - k₁
  set m₂ : ℕ := a - k₂
  have hm₁ : 1 ≤ m₁ := by omega
  have hm₂ : 1 ≤ m₂ := by omega
  have hXsum := card_inter_add_sdiff_inter B X
  have hYsum := card_inter_add_sdiff_inter B Y
  have h2X : 2 * m₁ + k₁ ≤ X.card := by omega
  have h2Y : 2 * m₂ + k₂ ≤ Y.card := by omega
  by_cases hk0 : k₁ = 0 ∧ k₂ = 0
  · obtain ⟨hk1_0, hk2_0⟩ := hk0
    have hB0 : (G.edgeBoundaryFinset B).card = 0 := by rw [hk1_0, hk2_0] at hBcut; omega
    have hratio := biregular_cut_ge_ratio h hcard hm₁ hm₂ (p := 2) (by omega)
      (by omega) (by omega) (sub_nonneg.mp hgap_pos.le) B hB1 (by omega) hB3 (by omega)
    have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
    have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
    have hlhs_pos : 0 < 2 * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) *
        (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
      rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 by norm_num]; positivity
    have hrhs0 : ((G.edgeBoundaryFinset B).card : ℝ) = 0 := by exact_mod_cast hB0
    linarith
  · have hstrict_cut := strict_biregular_cut_of_pos_shift h hcard hm₁ hm₂ (by omega) h2X h2Y
      hgap_pos hB1 (by omega) hB3 (by omega)
    obtain ⟨hlin_le, hprod_geR⟩ := linear_cut_le_max_and_prod hk hka hkb hk12
    have hmul_rad : (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) ≤
        (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) * (2 * rad) :=
      (div_le_iff₀ (by positivity)).mp (by linarith)
    have hle_m : (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) / 2 ≤
        (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
          Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) :=
      (by linarith : (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) / 2 ≤
        (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) * rad).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_geR) hgap_pos.le)
    have hB_upper : ((G.edgeBoundaryFinset B).card : ℝ) ≤
        (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) / 2 := by
      have h2BR : 2 * ((G.edgeBoundaryFinset B).card : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * ((max a b : ℕ) : ℝ) := by
        exact_mod_cast (le_trans hBcut hlin_le)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h2BR; linarith
    linarith

/-- `ℕ∞`-valued vertex-connectivity version of `vertex_connectivity_of_biregular`. -/
theorem vertex_connectivity_ge_of_biregular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b k : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V)
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    (hlam : G.adjEigenvalues ⟨1, hcard⟩ ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) -
        (((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)) /
          (2 * Real.sqrt (((a : ℝ) * (b : ℝ)) -
            ((k : ℝ) - 1) * ((max a b : ℕ) : ℝ)))) :
    (k : ℕ∞) ≤ G.vertexConnectivity := by
  have hconn := vertex_connectivity_of_biregular h hcard hk hka hkb hlam
  have : Nonempty V := hconn.nonempty
  exact (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity k).mp hconn

end VertexConnectivity

end Papers.arxiv_2404_06685
