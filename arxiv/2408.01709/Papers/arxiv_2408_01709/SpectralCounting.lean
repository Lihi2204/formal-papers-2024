/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01709.Defs
public import Papers.arxiv_2408_01709.ExtremalGraphs
public import Papers.arxiv_2408_01709.TriangleBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Spectral Triangle Counting and Structural Lemmas for `arxiv-2408.01709`

Formalizes Section 4 of the paper: the edge lower bound, approximate bipartition, internal-edge
bound, refined cut and degree bounds, Perron-vector entry lower bound, balancedness of the
bipartition, strict spectral comparison against `Y_{n,2,q}` when `e(G) ≤ ⌊n^2 / 4⌋ + q - 1`,
the spectral Lovász–Simonovits counting theorem (`spectral_lovasz_simonovits_matching`), the
Section 5 equality-case structural corollary, and the sharp sub-threshold spectral bound
(`turan_add_edges_lt_matchingTuranGraph`), all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Arithmetic Helpers and Edge Lower Bound -/

section Helpers

private lemma sq_bound_of_le_sqrt_div_eleven {n q : ℕ}
    (hqn : (q : ℝ) ≤ Real.sqrt (n : ℝ) / 11) :
    121 * q ^ 2 ≤ n := by
  have h1 : 11 * (q : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
  have h2 : (11 * (q : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
  have h3 : ((121 * q ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact_mod_cast h3

private lemma four_mul_le_of_le_sqrt_div_eleven {n q : ℕ} (hq1 : 1 ≤ q)
    (hqn : (q : ℝ) ≤ Real.sqrt (n : ℝ) / 11) :
    4 * q ≤ n := by
  have h := sq_bound_of_le_sqrt_div_eleven hqn
  have hqsq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  omega

private lemma sq_le_four_mul_sq_div_four_add_one (n : ℕ) :
    n ^ 2 ≤ 4 * (n ^ 2 / 4) + 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    omega
  · have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega

private lemma half_lt_adjSpectralRadius_of_ge_matching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq1 : 1 ≤ q) (h4q : 4 * q ≤ Fintype.card V)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius) :
    (Fintype.card V : ℝ) / 2 < G.adjSpectralRadius ∧
      ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ) < G.adjSpectralRadius ^ 2 := by
  set n : ℕ := Fintype.card V
  have hsqrt : Real.sqrt (((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ)) < G.adjSpectralRadius :=
    (sqrt_lt_adjSpectralRadius_matchingTuranGraph hq1 h4q).trans_le hlam
  have hsq : ((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ) < G.adjSpectralRadius ^ 2 := by
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsqrt
    rw [Real.mul_self_sqrt (by positivity)] at h1
    nlinarith
  have hn2 : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 1 := by
    exact_mod_cast sq_le_four_mul_sq_div_four_add_one n
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hhalf_sq : ((n : ℝ) / 2) ^ 2 < G.adjSpectralRadius ^ 2 := by linarith
  have hlam_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  have hhalf : (n : ℝ) / 2 < G.adjSpectralRadius := by nlinarith
  exact ⟨hhalf, hsq⟩

private lemma cutEdgeCount_le_card_mul_card {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.cutEdgeCount S T ≤ S.card * T.card := by
  classical
  rw [G.cutEdgeCount_eq_sum_degreeIn_left]
  calc
    ∑ u ∈ S, G.degreeIn T u ≤ ∑ _u ∈ S, T.card :=
      Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card T u
    _ = S.card * T.card := by simp

private lemma degreeIn_le_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    G.degreeIn S v ≤ (G.induce (S : Set V)).edgeFinset.card := by
  classical
  rw [G.degreeIn_eq_degree_induce hv, ← SimpleGraph.card_incidenceFinset_eq_degree]
  exact Finset.card_le_card (SimpleGraph.incidenceFinset_subset _ _)

private lemma card_bounds_of_cutEdgeCount_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hST : IsBipartition S T)
    {c : ℝ} (hc : 0 ≤ c)
    (hcut : (Fintype.card V : ℝ) ^ 2 / 4 - c < (G.cutEdgeCount S T : ℝ)) :
    ((Fintype.card V : ℝ) / 2 - Real.sqrt c < (S.card : ℝ) ∧
      (S.card : ℝ) < (Fintype.card V : ℝ) / 2 + Real.sqrt c) ∧
    ((Fintype.card V : ℝ) / 2 - Real.sqrt c < (T.card : ℝ) ∧
      (T.card : ℝ) < (Fintype.card V : ℝ) / 2 + Real.sqrt c) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hsum : (S.card : ℝ) + (T.card : ℝ) = n := by
    change _ = (Fintype.card V : ℝ); exact_mod_cast hST.card_add_card
  have hprod : (G.cutEdgeCount S T : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
    exact_mod_cast cutEdgeCount_le_card_mul_card G S T
  have hsq : ((S.card : ℝ) - n / 2) ^ 2 < (Real.sqrt c) ^ 2 := by
    rw [Real.sq_sqrt hc]
    nlinarith
  have habs : |(S.card : ℝ) - n / 2| < Real.sqrt c := by
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg ((S.card : ℝ) - n / 2), Real.sqrt_nonneg c]
  obtain ⟨hS1, hS2⟩ := abs_lt.mp habs
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma mul_le_add_sq_div_four (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  have h : 4 * (a * b) ≤ (a + b) ^ 2 := by
    have hr : (4 : ℝ) * ((a : ℝ) * (b : ℝ)) ≤ ((a : ℝ) + (b : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
    exact_mod_cast hr
  omega

private lemma sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    ∑ x ∈ A ∩ B, f x + ∑ x ∈ A \ B, f x = ∑ x ∈ A, f x := by
  have hunion : A ∩ B ∪ A \ B = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), hunion]

private lemma triangleCount_cast_le_mul_half {n q t : ℕ} (htri : t ≤ q * (n / 2)) :
    (t : ℝ) ≤ (q : ℝ) * ((n : ℝ) / 2) := by
  have hhalf_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hnat : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hcast : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have h1 : (t : ℝ) ≤ (q : ℝ) * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast htri
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

private lemma standing_arith_bounds {n q : ℕ} (hq1 : 1 ≤ q)
    (hqn : (q : ℝ) ≤ Real.sqrt (n : ℝ) / 11) :
    121 * q ^ 2 ≤ n ∧ (121 : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) ∧ 4 * q ≤ n ∧
      (1 : ℝ) ≤ (q : ℝ) ∧ (0 : ℝ) < (n : ℝ) := by
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  have hn121_r : (121 : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn121
  have h4q : 4 * q ≤ n := four_mul_le_of_le_sqrt_div_eleven hq1 hqn
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  exact ⟨hn121, hn121_r, h4q, hq1r, hn_pos⟩

end Helpers

section SpectralCountingLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge lower bound: under `1 ≤ q ≤ √n / 11`, `λ(G) ≥ λ(Y_{n,2,q})`, and
`t(G) ≤ q * ⌊n / 2⌋`, we have `e(G) > ⌊n^2 / 4⌋ - q`. -/
theorem card_edgeFinset_gt_of_spectral_ge_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) - (q : ℝ) < (G.edgeFinset.card : ℝ) := by
  set n : ℕ := Fintype.card V
  have h4q : 4 * q ≤ n := four_mul_le_of_le_sqrt_div_eleven hq1 hqn
  obtain ⟨hlam_gt, hlam_sq⟩ := half_lt_adjSpectralRadius_of_ge_matching G hq1 h4q hlam
  have hlam_pos : 0 < G.adjSpectralRadius := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  have hspec := triangleCount_ge_spectral_bound G
  have htri_r : (G.triangleCount : ℝ) ≤ (q : ℝ) * ((n : ℝ) / 2) :=
    triangleCount_cast_le_mul_half htri
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3t : 3 * (G.triangleCount : ℝ) < 3 * (q : ℝ) * G.adjSpectralRadius := by
    nlinarith
  have hgap : G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ) < 3 * (q : ℝ) := by
    nlinarith
  linarith

private lemma turan_add_one_le_card_edgeFinset_add_q (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    Fintype.card V ^ 2 / 4 + 1 ≤ G.edgeFinset.card + q := by
  have hlt := card_edgeFinset_gt_of_spectral_ge_matching G hq1 hqn hlam htri
  have hnat : Fintype.card V ^ 2 / 4 < G.edgeFinset.card + q := by
    have hcast : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) < ((G.edgeFinset.card + q : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  omega

private lemma edge_real_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    (Fintype.card V : ℝ) ^ 2 / 4 - (q : ℝ) + 3 / 4 ≤ (G.edgeFinset.card : ℝ) := by
  have hnat := turan_add_one_le_card_edgeFinset_add_q G hq1 hqn hlam htri
  have hcast : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) + 1 ≤ (G.edgeFinset.card : ℝ) + (q : ℝ) := by
    exact_mod_cast hnat
  have hsq : (Fintype.card V : ℝ) ^ 2 ≤ 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) + 1 := by
    exact_mod_cast sq_le_four_mul_sq_div_four_add_one (Fintype.card V)
  linarith

/-! ### 2. Approximate Bipartition and Internal-Edge Bound -/

/-- Approximate bipartition under spectral hypothesis: there exists a bipartition `(S, T)` with
fewer than `4q` internal edges, more than `n^2 / 4 - 5q` cross-edges, and part sizes within
`√(5q)` of `n / 2`. -/
theorem exists_approx_bipartition (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    ∃ S T : Finset V, IsBipartition S T ∧
      (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card < 4 * q ∧
      (Fintype.card V : ℝ) ^ 2 / 4 - 5 * (q : ℝ) < (G.cutEdgeCount S T : ℝ) ∧
      ((Fintype.card V : ℝ) / 2 - Real.sqrt (5 * (q : ℝ)) < (S.card : ℝ) ∧
        (S.card : ℝ) < (Fintype.card V : ℝ) / 2 + Real.sqrt (5 * (q : ℝ))) ∧
      ((Fintype.card V : ℝ) / 2 - Real.sqrt (5 * (q : ℝ)) < (T.card : ℝ) ∧
        (T.card : ℝ) < (Fintype.card V : ℝ) / 2 + Real.sqrt (5 * (q : ℝ))) := by
  set n : ℕ := Fintype.card V
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by nlinarith
    exact Nat.cast_pos.mpr this
  have hedge := edge_real_lower_bound G hq1 hqn hlam htri
  have hnot_far : ¬ IsFarFromBipartite G (4 * (q : ℝ)) := by
    intro hfar
    have hsup := triangleCount_ge_of_isFarFromBipartite G hfar
    have htri_r : (G.triangleCount : ℝ) ≤ (q : ℝ) * ((n : ℝ) / 2) :=
      triangleCount_cast_le_mul_half htri
    have hgt : (q : ℝ) * ((n : ℝ) / 2) <
        (n : ℝ) / 6 * ((G.edgeFinset.card : ℝ) + 4 * (q : ℝ) - (n : ℝ) ^ 2 / 4) := by
      nlinarith
    linarith
  obtain ⟨S, T, hST, hind_r⟩ :=
    exists_isBipartition_induce_add_lt_of_not_isFarFromBipartite hnot_far
  have hind_nat : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card < 4 * q := by
    have hcast : (((G.induce (S : Set V)).edgeFinset.card +
        (G.induce (T : Set V)).edgeFinset.card : ℕ) : ℝ) < ((4 * q : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hcut_gt : (n : ℝ) ^ 2 / 4 - 5 * (q : ℝ) < (G.cutEdgeCount S T : ℝ) := by
    have hsplit : (G.cutEdgeCount S T : ℝ) +
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
    linarith
  obtain ⟨hS, hT⟩ := card_bounds_of_cutEdgeCount_gt G hST (by positivity) hcut_gt
  exact ⟨S, T, hST, hind_nat, hcut_gt, hS, hT⟩

/-- Internal-edge bound: any bipartition `(S, T)` satisfying the approximate cut and size lower
bounds has at most `q` internal edges (`e(S) + e(T) ≤ q`). -/
theorem induce_add_induce_le_q (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2))
    {S T : Finset V} (hST : IsBipartition S T)
    (hcut : (Fintype.card V : ℝ) ^ 2 / 4 - 5 * (q : ℝ) < (G.cutEdgeCount S T : ℝ))
    (hSlo : (Fintype.card V : ℝ) / 2 - Real.sqrt (5 * (q : ℝ)) < (S.card : ℝ))
    (hTlo : (Fintype.card V : ℝ) / 2 - Real.sqrt (5 * (q : ℝ)) < (T.card : ℝ)) :
    (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card ≤ q := by
  by_contra hgt
  push Not at hgt
  set n : ℕ := Fintype.card V
  set k : ℕ := (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card
  set r : ℕ := S.card * T.card - G.cutEdgeCount S T
  have hn121 : (121 : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast sq_bound_of_le_sqrt_div_eleven hqn
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hkq : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
  have hsum : (S.card : ℝ) + (T.card : ℝ) = (n : ℝ) := by
    change _ = (Fintype.card V : ℝ); exact_mod_cast hST.card_add_card
  have hprod_le : (S.card : ℝ) * (T.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))]
  have hcut_le : G.cutEdgeCount S T ≤ S.card * T.card := cutEdgeCount_le_card_mul_card G S T
  have hr_lt : (r : ℝ) < 5 * (q : ℝ) := by
    have hcast : (r : ℝ) = (S.card : ℝ) * (T.card : ℝ) - (G.cutEdgeCount S T : ℝ) := by
      dsimp only [r]
      rw [Nat.cast_sub hcut_le, Nat.cast_mul]
    linarith
  have hmin_gt : (n : ℝ) / 2 - Real.sqrt (5 * (q : ℝ)) < (min S.card T.card : ℝ) := by
    rw [lt_min_iff]
    exact ⟨hSlo, hTlo⟩
  have hsqrt5 : Real.sqrt (5 * (q : ℝ)) ≤ 3 * (q : ℝ) := by
    have hsq : Real.sqrt (5 * (q : ℝ)) ^ 2 ≤ (3 * (q : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (5 * (q : ℝ))]
  have hmargin : (n : ℝ) / 2 - 8 * (q : ℝ) < (min S.card T.card : ℝ) - (r : ℝ) := by linarith
  have hmargin_pos : 0 < (n : ℝ) / 2 - 8 * (q : ℝ) := by nlinarith
  have htri_ge : (k : ℝ) * (min (S.card : ℝ) (T.card : ℝ)) - (r : ℝ) * (k : ℝ) ≤
      (G.triangleCount : ℝ) :=
    bipartition_triangleCount_ge G hST
  have htri_gt : ((q : ℝ) + 1) * ((n : ℝ) / 2 - 8 * (q : ℝ)) < (G.triangleCount : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 : (k : ℝ) * ((n : ℝ) / 2 - 8 * (q : ℝ)) <
        (k : ℝ) * (min (S.card : ℝ) (T.card : ℝ) - (r : ℝ)) :=
      mul_lt_mul_of_pos_left hmargin hk_pos
    have h2 : ((q : ℝ) + 1) * ((n : ℝ) / 2 - 8 * (q : ℝ)) ≤
        (k : ℝ) * ((n : ℝ) / 2 - 8 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hkq hmargin_pos.le
    have h3 : (k : ℝ) * (min (S.card : ℝ) (T.card : ℝ) - (r : ℝ)) =
        (k : ℝ) * min (S.card : ℝ) (T.card : ℝ) - (r : ℝ) * (k : ℝ) := by ring
    linarith
  have htri_r : (G.triangleCount : ℝ) ≤ (q : ℝ) * ((n : ℝ) / 2) :=
    triangleCount_cast_le_mul_half htri
  nlinarith

/-! ### 3. Refined Cut, Size, and Degree Bounds -/

private lemma card_edgeFinset_le_degree_add_of_mem_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) {q : ℕ}
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card ≤ q)
    {v : V} (hv : v ∈ S) :
    G.edgeFinset.card ≤ G.degree v + (Fintype.card V - 1) ^ 2 / 4 + q := by
  have hcut_eq : G.cutEdgeCount S T = G.degreeIn T v + ∑ u ∈ S.erase v, G.degreeIn T u := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, Finset.add_sum_erase S (fun u ↦ G.degreeIn T u) hv]
  have herase_le : ∑ u ∈ S.erase v, G.degreeIn T u ≤ (S.card - 1) * T.card := by
    calc
      ∑ u ∈ S.erase v, G.degreeIn T u ≤ ∑ _u ∈ S.erase v, T.card :=
        Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card T u
      _ = (S.erase v).card * T.card := by simp
      _ = (S.card - 1) * T.card := by rw [Finset.card_erase_of_mem hv]
  have hsum_card : (S.card - 1) + T.card = Fintype.card V - 1 := by
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
    have htot := hST.card_add_card
    omega
  have hprod_le : (S.card - 1) * T.card ≤ (Fintype.card V - 1) ^ 2 / 4 := by
    rw [← hsum_card]
    exact mul_le_add_sq_div_four (S.card - 1) T.card
  have hdeg_ge : G.degreeIn T v ≤ G.degree v := by
    have hsplit := hST.degreeIn_add_degreeIn (G := G) v
    omega
  have hedge_split := G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
  omega

/-- Refined partition and degree bounds: if `(S, T)` is a bipartition with `e(S) + e(T) ≤ q`,
then `e(S, T) > n^2 / 4 - 2q`, `|S|, |T| ∈ (n/2 - √(2q), n/2 + √(2q))`, and
`n/2 - 2q ≤ δ(G) ≤ λ(G) ≤ Δ(G) ≤ n/2 + q + √(2q)`. -/
theorem refine_partition_and_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2))
    {S T : Finset V} (hST : IsBipartition S T)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card ≤ q) :
    (Fintype.card V : ℝ) ^ 2 / 4 - 2 * (q : ℝ) < (G.cutEdgeCount S T : ℝ) ∧
    ((Fintype.card V : ℝ) / 2 - Real.sqrt (2 * (q : ℝ)) < (S.card : ℝ) ∧
      (S.card : ℝ) < (Fintype.card V : ℝ) / 2 + Real.sqrt (2 * (q : ℝ))) ∧
    ((Fintype.card V : ℝ) / 2 - Real.sqrt (2 * (q : ℝ)) < (T.card : ℝ) ∧
      (T.card : ℝ) < (Fintype.card V : ℝ) / 2 + Real.sqrt (2 * (q : ℝ))) ∧
    (Fintype.card V : ℝ) / 2 - 2 * (q : ℝ) ≤ (G.minDegree : ℝ) ∧
    (G.minDegree : ℝ) ≤ G.adjSpectralRadius ∧
    G.adjSpectralRadius ≤ (G.maxDegree : ℝ) ∧
    (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) / 2 + (q : ℝ) + Real.sqrt (2 * (q : ℝ)) := by
  set n : ℕ := Fintype.card V
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  have hn_pos : 1 ≤ n := by nlinarith
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hedge_r := edge_real_lower_bound G hq1 hqn hlam htri
  have hcut_gt : (n : ℝ) ^ 2 / 4 - 2 * (q : ℝ) < (G.cutEdgeCount S T : ℝ) := by
    have hsplit : (G.cutEdgeCount S T : ℝ) +
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
    have hind_r : ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast hind
    linarith
  obtain ⟨hS, hT⟩ := card_bounds_of_cutEdgeCount_gt G hST (by positivity) hcut_gt
  have hmin_ge : (n : ℝ) / 2 - 2 * (q : ℝ) ≤ (G.minDegree : ℝ) := by
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    rw [hv₀]
    have hdeg_up : G.edgeFinset.card ≤ G.degree v₀ + (n - 1) ^ 2 / 4 + q := by
      rcases hST.mem_or_mem v₀ with hvS | hvT
      · exact card_edgeFinset_le_degree_add_of_mem_left G hST hind hvS
      · exact card_edgeFinset_le_degree_add_of_mem_left G hST.symm (by omega) hvT
    have hedge_lo : n ^ 2 / 4 + 1 ≤ G.edgeFinset.card + q :=
      turan_add_one_le_card_edgeFinset_add_q G hq1 hqn hlam htri
    have hcomb : n ^ 2 / 4 + 1 ≤ G.degree v₀ + (n - 1) ^ 2 / 4 + 2 * q := by omega
    have hnat_bound : n + 1 ≤ 2 * (G.degree v₀ + 2 * q) := by
      rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
      · have hm1 : 1 ≤ m := by omega
        have h1 : n ^ 2 / 4 = m * m := by
          have : n ^ 2 = 4 * (m * m) := by rw [hm]; ring
          omega
        have h2 : (n - 1) ^ 2 / 4 = (m - 1) * m := by
          have hnm : n - 1 = 2 * (m - 1) + 1 := by omega
          have hsq : (n - 1) ^ 2 = 4 * ((m - 1) * (m - 1) + (m - 1)) + 1 := by
            rw [hnm]; ring
          have hmul : (m - 1) * (m - 1) + (m - 1) = (m - 1) * m := by
            cases m with
            | zero => omega
            | succ k => simp; ring
          omega
        have hsub : (m - 1) * m + m = m * m := by
          cases m with
          | zero => omega
          | succ k => simp; ring
        omega
      · have h1 : n ^ 2 / 4 = m * m + m := by
          have : n ^ 2 = 4 * (m * m + m) + 1 := by rw [hm]; ring
          omega
        have h2 : (n - 1) ^ 2 / 4 = m * m := by
          have : (n - 1) ^ 2 = 4 * (m * m) := by
            have : n - 1 = 2 * m := by omega
            rw [this]; ring
          omega
        omega
    have hcast : (n : ℝ) + 1 ≤ 2 * ((G.degree v₀ : ℝ) + 2 * (q : ℝ)) := by
      exact_mod_cast hnat_bound
    linarith
  have hmax_le : (G.maxDegree : ℝ) ≤ (n : ℝ) / 2 + (q : ℝ) + Real.sqrt (2 * (q : ℝ)) := by
    obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
    rw [hv₁]
    have hdeg_split : (G.degree v₁ : ℝ) = (G.degreeIn S v₁ : ℝ) + (G.degreeIn T v₁ : ℝ) := by
      exact_mod_cast (hST.degreeIn_add_degreeIn v₁).symm
    rcases hST.mem_or_mem v₁ with hvS | hvT
    · have h1 : (G.degreeIn S v₁ : ℝ) ≤ (q : ℝ) := by
        have hle := (degreeIn_le_card_edgeFinset_induce G hvS).trans
          (Nat.le_trans (Nat.le_add_right _ _) hind)
        exact_mod_cast hle
      have h2 : (G.degreeIn T v₁ : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast G.degreeIn_le_card T v₁
      linarith
    · have h1 : (G.degreeIn T v₁ : ℝ) ≤ (q : ℝ) := by
        have hle := (degreeIn_le_card_edgeFinset_induce G hvT).trans
          (Nat.le_trans (Nat.le_add_left _ _) hind)
        exact_mod_cast hle
      have h2 : (G.degreeIn S v₁ : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast G.degreeIn_le_card S v₁
      linarith
  exact ⟨hcut_gt, hS, hT, hmin_ge, minDegree_le_adjSpectralRadius G,
    adjSpectralRadius_le_maxDegree G, hmax_le⟩

/-! ### 4. Perron-Vector Entry Lower Bound -/

private lemma card_le_half_add_q_of_lt_half_add_sqrt {n q k : ℕ} (hq1 : 1 ≤ q)
    (hk : (k : ℝ) < (n : ℝ) / 2 + Real.sqrt (2 * (q : ℝ))) :
    (k : ℝ) ≤ (n : ℝ) / 2 + (q : ℝ) := by
  by_cases hq2 : 2 ≤ q
  · have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hsqrt : Real.sqrt (2 * (q : ℝ)) ≤ (q : ℝ) := by
      have hsq : Real.sqrt (2 * (q : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (2 * (q : ℝ))]
    linarith
  · have hqeq : q = 1 := by omega
    subst hqeq
    have hsqrt2 : Real.sqrt (2 * ((1 : ℕ) : ℝ)) < 3 / 2 := by
      have hsq : Real.sqrt (2 * ((1 : ℕ) : ℝ)) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (2 * ((1 : ℕ) : ℝ))]
    have hlt_r : (2 * (k : ℝ)) < (n : ℝ) + 3 := by linarith
    have hlt_nat : 2 * k < n + 3 := by exact_mod_cast hlt_r
    have hle_nat : 2 * k ≤ n + 2 := by omega
    have hle_r : 2 * (k : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hle_nat
    push_cast; linarith

private lemma perronVector_entry_gt_of_mem_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2))
    {S T : Finset V} (hST : IsBipartition S T)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card ≤ q)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    {z : V} (hzS : z ∈ S) (hxz : x z = 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ∀ u : V, 1 - 20 * (q : ℝ) / (Fintype.card V : ℝ) < x u := by
  set n : ℕ := Fintype.card V
  obtain ⟨hn121, hn121_r, h4q, hq1r, hn_pos⟩ := standing_arith_bounds hq1 hqn
  obtain ⟨_, hS, hT, hmin, _, hlam_le_max, _⟩ :=
    refine_partition_and_degree G hq1 hqn hlam htri hST hind
  obtain ⟨hlam_gt, _⟩ := half_lt_adjSpectralRadius_of_ge_matching G hq1 h4q hlam
  have hlam_pos : 0 < G.adjSpectralRadius := by linarith
  have hS_le : (S.card : ℝ) ≤ (n : ℝ) / 2 + (q : ℝ) :=
    card_le_half_add_q_of_lt_half_add_sqrt hq1 hS.2
  have hT_le : (T.card : ℝ) ≤ (n : ℝ) / 2 + (q : ℝ) :=
    card_le_half_add_q_of_lt_half_add_sqrt hq1 hT.2
  have hrow : ∀ v : V, G.adjSpectralRadius * x v = ∑ w ∈ G.neighborFinset v, x w := fun v ↦ by
    have h := congrFun heig v
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hdegS_le : ∀ v ∈ S, G.degreeIn S v ≤ q := fun v hv ↦
    (degreeIn_le_card_edgeFinset_induce G hv).trans (Nat.le_trans (Nat.le_add_right _ _) hind)
  have hdegT_le : ∀ v ∈ T, G.degreeIn T v ≤ q := fun v hv ↦
    (degreeIn_le_card_edgeFinset_induce G hv).trans (Nat.le_trans (Nat.le_add_left _ _) hind)
  have hlam_ub : G.adjSpectralRadius ≤ (n : ℝ) / 2 + 2 * (q : ℝ) := by
    have : Nonempty V := ⟨z⟩
    obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
    have hdeg_split : (G.degree v₁ : ℝ) = (G.degreeIn S v₁ : ℝ) + (G.degreeIn T v₁ : ℝ) := by
      exact_mod_cast (hST.degreeIn_add_degreeIn v₁).symm
    have hdv1 : (G.degree v₁ : ℝ) ≤ (n : ℝ) / 2 + 2 * (q : ℝ) := by
      rcases hST.mem_or_mem v₁ with hvS | hvT
      · have h1 : (G.degreeIn S v₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdegS_le v₁ hvS
        have h2 : (G.degreeIn T v₁ : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast G.degreeIn_le_card T v₁
        linarith only [hdeg_split, h1, h2, hT_le]
      · have h1 : (G.degreeIn T v₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdegT_le v₁ hvT
        have h2 : (G.degreeIn S v₁ : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast G.degreeIn_le_card S v₁
        linarith only [hdeg_split, h1, h2, hS_le]
    rw [← hv₁] at hdv1
    exact hlam_le_max.trans hdv1
  -- Step 1: lower bound for every `u ∈ S`
  have hstep1 : ∀ u ∈ S, 1 - 10 * (q : ℝ) / (n : ℝ) < x u := by
    intro u huS
    have hdu_min : (n : ℝ) / 2 - 2 * (q : ℝ) ≤ (G.degree u : ℝ) :=
      hmin.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    have hdu_T : (n : ℝ) / 2 - 3 * (q : ℝ) ≤ (G.degreeIn T u : ℝ) := by
      have hsplit : (G.degree u : ℝ) = (G.degreeIn S u : ℝ) + (G.degreeIn T u : ℝ) := by
        exact_mod_cast (hST.degreeIn_add_degreeIn u).symm
      have hds : (G.degreeIn S u : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdegS_le u huS
      linarith only [hdu_min, hsplit, hds]
    have hdiff_sub : G.neighborFinset z \ G.neighborFinset u ⊆
        (G.neighborFinsetIn T z \ G.neighborFinsetIn T u) ∪ G.neighborFinsetIn S z := by
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinsetIn] at hw ⊢
      rcases hST.mem_or_mem w with hwS | hwT
      · exact Or.inr ⟨hwS, hw.1⟩
      · exact Or.inl ⟨⟨hwT, hw.1⟩, fun h ↦ hw.2 h.2⟩
    have hcard_Tdiff : ((G.neighborFinsetIn T z \ G.neighborFinsetIn T u).card : ℝ) ≤
        4 * (q : ℝ) := by
      have hunion_sub : G.neighborFinsetIn T u ∪
          (G.neighborFinsetIn T z \ G.neighborFinsetIn T u) ⊆ T := by
        intro w hw
        simp only [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinsetIn] at hw
        rcases hw with hw1 | ⟨hw2, _⟩
        · exact hw1.1
        · exact hw2.1
      have hdisj : Disjoint (G.neighborFinsetIn T u)
          (G.neighborFinsetIn T z \ G.neighborFinsetIn T u) :=
        Finset.disjoint_sdiff
      have hcard_le : (G.neighborFinsetIn T u).card +
          (G.neighborFinsetIn T z \ G.neighborFinsetIn T u).card ≤ T.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hunion_sub
      have hcast : (G.degreeIn T u : ℝ) +
          ((G.neighborFinsetIn T z \ G.neighborFinsetIn T u).card : ℝ) ≤ (T.card : ℝ) := by
        rw [SimpleGraph.degreeIn_def]
        exact_mod_cast hcard_le
      linarith only [hcast, hdu_T, hT_le]
    have hcard_diff : ((G.neighborFinset z \ G.neighborFinset u).card : ℝ) ≤ 5 * (q : ℝ) := by
      have h1 : (G.neighborFinset z \ G.neighborFinset u).card ≤
          (G.neighborFinsetIn T z \ G.neighborFinsetIn T u).card + G.degreeIn S z := by
        rw [SimpleGraph.degreeIn_def]
        exact (Finset.card_le_card hdiff_sub).trans (Finset.card_union_le _ _)
      have h2 : ((G.neighborFinset z \ G.neighborFinset u).card : ℝ) ≤
          ((G.neighborFinsetIn T z \ G.neighborFinsetIn T u).card : ℝ) + (G.degreeIn S z : ℝ) := by
        exact_mod_cast h1
      have h3 : (G.degreeIn S z : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdegS_le z hzS
      linarith only [h2, hcard_Tdiff, h3]
    have hsum_diff : ∑ w ∈ G.neighborFinset z, x w - ∑ w ∈ G.neighborFinset u, x w ≤
        ∑ w ∈ G.neighborFinset z \ G.neighborFinset u, x w := by
      have hz_split : ∑ w ∈ G.neighborFinset z, x w =
          ∑ w ∈ G.neighborFinset z ∩ G.neighborFinset u, x w +
            ∑ w ∈ G.neighborFinset z \ G.neighborFinset u, x w :=
        (sum_inter_add_sum_sdiff (G.neighborFinset z) (G.neighborFinset u) x).symm
      have hu_ge : ∑ w ∈ G.neighborFinset z ∩ G.neighborFinset u, x w ≤
          ∑ w ∈ G.neighborFinset u, x w :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ ↦ hx_nn w
      linarith only [hz_split, hu_ge]
    have hsum_le_card : ∑ w ∈ G.neighborFinset z \ G.neighborFinset u, x w ≤
        ((G.neighborFinset z \ G.neighborFinset u).card : ℝ) := by
      calc
        ∑ w ∈ G.neighborFinset z \ G.neighborFinset u, x w
            ≤ ∑ _w ∈ G.neighborFinset z \ G.neighborFinset u, (1 : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ hx_le w
        _ = ((G.neighborFinset z \ G.neighborFinset u).card : ℝ) := by simp
    have hlam_diff : G.adjSpectralRadius * (1 - x u) ≤ 5 * (q : ℝ) := by
      have hzu := hrow z
      have huu := hrow u
      rw [hxz, mul_one] at hzu
      linarith only [hzu, huu, hsum_diff, hsum_le_card, hcard_diff]
    have hdiv_lt : 5 * (q : ℝ) / G.adjSpectralRadius < 10 * (q : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ hlam_pos hn_pos]
      nlinarith only [hlam_gt, hq1r]
    have hsub_le : 1 - x u ≤ 5 * (q : ℝ) / G.adjSpectralRadius := by
      rw [le_div_iff₀ hlam_pos]
      linarith only [hlam_diff]
    linarith only [hsub_le, hdiv_lt]
  -- Step 2: combine with `u ∈ T`
  intro u
  rcases hST.mem_or_mem u with huS | huT
  · have h1 := hstep1 u huS
    have hpos : 0 < 10 * (q : ℝ) / (n : ℝ) := by positivity
    have h2 : 20 * (q : ℝ) / (n : ℝ) = 2 * (10 * (q : ℝ) / (n : ℝ)) := by ring
    linarith only [h1, hpos, h2]
  · have hdu_min : (n : ℝ) / 2 - 2 * (q : ℝ) ≤ (G.degree u : ℝ) :=
      hmin.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    have hdu_S : (n : ℝ) / 2 - 3 * (q : ℝ) ≤ (G.degreeIn S u : ℝ) := by
      have hsplit : (G.degree u : ℝ) = (G.degreeIn S u : ℝ) + (G.degreeIn T u : ℝ) := by
        exact_mod_cast (hST.degreeIn_add_degreeIn u).symm
      have hdt : (G.degreeIn T u : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdegT_le u huT
      linarith only [hdu_min, hsplit, hdt]
    have hdu_S_pos : (0 : ℝ) < (G.degreeIn S u : ℝ) := by nlinarith only [hdu_S, hn121_r, hq1r]
    have hNS_ne : (G.neighborFinsetIn S u).Nonempty := by
      rw [← Finset.card_pos, ← SimpleGraph.degreeIn_def]
      exact_mod_cast hdu_S_pos
    have hNS_sub : G.neighborFinsetIn S u ⊆ G.neighborFinset u := fun w hw ↦
      (G.mem_neighborFinset u w).mpr (G.mem_neighborFinsetIn.mp hw).2
    have hsum_ge : ∑ w ∈ G.neighborFinsetIn S u, x w ≤ G.adjSpectralRadius * x u := by
      rw [hrow u]
      exact Finset.sum_le_sum_of_subset_of_nonneg hNS_sub fun w _ _ ↦ hx_nn w
    have hsum_gt : (1 - 10 * (q : ℝ) / (n : ℝ)) * (G.degreeIn S u : ℝ) <
        ∑ w ∈ G.neighborFinsetIn S u, x w := by
      calc
        (1 - 10 * (q : ℝ) / (n : ℝ)) * (G.degreeIn S u : ℝ)
            = ∑ _w ∈ G.neighborFinsetIn S u, (1 - 10 * (q : ℝ) / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degreeIn_def, mul_comm]
        _ < ∑ w ∈ G.neighborFinsetIn S u, x w :=
            Finset.sum_lt_sum_of_nonempty hNS_ne fun w hw ↦
              hstep1 w (G.mem_neighborFinsetIn.mp hw).1
    have h10_pos : 0 < 1 - 10 * (q : ℝ) / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]; nlinarith only [hn121_r, hq1r]
    have h20_pos : 0 < 1 - 20 * (q : ℝ) / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]; nlinarith only [hn121_r, hq1r]
    have hprod_ge : (1 - 10 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / 2 - 3 * (q : ℝ)) ≤
        (1 - 10 * (q : ℝ) / (n : ℝ)) * (G.degreeIn S u : ℝ) :=
      mul_le_mul_of_nonneg_left hdu_S h10_pos.le
    have hcancel : (1 - 20 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / 2 + 2 * (q : ℝ)) <
        (1 - 10 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / 2 - 3 * (q : ℝ)) := by
      have hdiff : (1 - 10 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / 2 - 3 * (q : ℝ)) -
          (1 - 20 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / 2 + 2 * (q : ℝ)) =
          70 * (q : ℝ) ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      have hpos : 0 < 70 * (q : ℝ) ^ 2 / (n : ℝ) := by positivity
      linarith only [hdiff, hpos]
    have hrhs_ge : (1 - 20 * (q : ℝ) / (n : ℝ)) * G.adjSpectralRadius ≤
        (1 - 20 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / 2 + 2 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hlam_ub h20_pos.le
    have hfin : (1 - 20 * (q : ℝ) / (n : ℝ)) * G.adjSpectralRadius <
        G.adjSpectralRadius * x u := by
      linarith only [hsum_ge, hsum_gt, hprod_ge, hcancel, hrhs_ge]
    nlinarith only [hfin, hlam_pos]

/-- Perron-vector entry lower bound: every entry of a max-normalized Perron eigenvector satisfies
`x_u > 1 - 20q / n`. -/
theorem perronVector_entry_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2))
    {S T : Finset V} (hST : IsBipartition S T)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card ≤ q)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_max : ∃ z, x z = 1) (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ∀ u : V, 1 - 20 * (q : ℝ) / (Fintype.card V : ℝ) < x u := by
  obtain ⟨z, hxz⟩ := hx_max
  rcases hST.mem_or_mem z with hzS | hzT
  · exact perronVector_entry_gt_of_mem_left G hq1 hqn hlam htri hST hind hx_nn hx_le hzS hxz heig
  · exact perronVector_entry_gt_of_mem_left G hq1 hqn hlam htri hST.symm (by omega)
      hx_nn hx_le hzT hxz heig

/-! ### 5. Balancedness of the Bipartition -/

private lemma quad_form_le_completeBipartite_add_internal (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤
      2 * (∑ u ∈ S, x u) * (∑ v ∈ T, x v) +
        2 * (((G.induce (S : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (T : Set V)).edgeFinset.card : ℝ)) := by
  rw [dotProduct_adjMatrix_mulVec_eq]
  have hpart_nb : ∀ v : V,
      ∑ w ∈ G.neighborFinset v, x w =
        ∑ w ∈ G.neighborFinsetIn S v, x w + ∑ w ∈ G.neighborFinsetIn T v, x w := fun v ↦ by
    have hunion : G.neighborFinset v = G.neighborFinsetIn S v ∪ G.neighborFinsetIn T v := by
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinsetIn]
      exact ⟨fun h ↦ (hST.mem_or_mem w).imp (fun hs ↦ ⟨hs, h⟩) (fun ht ↦ ⟨ht, h⟩),
        fun h ↦ h.elim And.right And.right⟩
    have hdisj : Disjoint (G.neighborFinsetIn S v) (G.neighborFinsetIn T v) := by
      rw [Finset.disjoint_left]
      intro w hwS hwT
      exact Finset.disjoint_left.mp hST.1
        (G.mem_neighborFinsetIn.mp hwS).1 (G.mem_neighborFinsetIn.mp hwT).1
    rw [hunion, Finset.sum_union hdisj]
  have hsplit_univ : ∑ v : V, x v * ∑ w ∈ G.neighborFinset v, x w =
      ∑ v ∈ S, x v * ∑ w ∈ G.neighborFinset v, x w +
        ∑ v ∈ T, x v * ∑ w ∈ G.neighborFinset v, x w := by
    rw [← Finset.sum_union hST.1, hST.2]
  have hbound_part : ∀ (A B : Finset V),
      (∀ v ∈ A, ∑ w ∈ G.neighborFinset v, x w =
        ∑ w ∈ G.neighborFinsetIn A v, x w + ∑ w ∈ G.neighborFinsetIn B v, x w) →
      ∑ v ∈ A, x v * ∑ w ∈ G.neighborFinset v, x w ≤
        (∑ u ∈ A, x u) * (∑ w ∈ B, x w) + 2 * ((G.induce (A : Set V)).edgeFinset.card : ℝ) := by
    intro A B hnb
    have hterm : ∀ v ∈ A, x v * ∑ w ∈ G.neighborFinset v, x w ≤
        x v * ∑ w ∈ B, x w + (G.degreeIn A v : ℝ) := fun v hv ↦ by
      rw [hnb v hv, mul_add]
      have h1 : x v * ∑ w ∈ G.neighborFinsetIn A v, x w ≤ (G.degreeIn A v : ℝ) := by
        have hsum1 : ∑ w ∈ G.neighborFinsetIn A v, x w ≤ (G.degreeIn A v : ℝ) := by
          calc
            ∑ w ∈ G.neighborFinsetIn A v, x w
                ≤ ∑ _w ∈ G.neighborFinsetIn A v, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ hx_le w
            _ = (G.degreeIn A v : ℝ) := by simp [SimpleGraph.degreeIn_def]
        have hnn1 : 0 ≤ ∑ w ∈ G.neighborFinsetIn A v, x w := Finset.sum_nonneg fun w _ ↦ hx_nn w
        nlinarith [hx_nn v, hx_le v]
      have h2 : x v * ∑ w ∈ G.neighborFinsetIn B v, x w ≤ x v * ∑ w ∈ B, x w := by
        refine mul_le_mul_of_nonneg_left ?_ (hx_nn v)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ ↦ hx_nn w
        intro w hw; exact (G.mem_neighborFinsetIn.mp hw).1
      linarith
    calc
      ∑ v ∈ A, x v * ∑ w ∈ G.neighborFinset v, x w
          ≤ ∑ v ∈ A, (x v * ∑ w ∈ B, x w + (G.degreeIn A v : ℝ)) := Finset.sum_le_sum hterm
      _ = (∑ u ∈ A, x u) * (∑ w ∈ B, x w) + ∑ v ∈ A, (G.degreeIn A v : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ u ∈ A, x u) * (∑ w ∈ B, x w) + 2 * ((G.induce (A : Set V)).edgeFinset.card : ℝ) := by
            congr 1
            exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A
  have hS_bound := hbound_part S T fun v _ ↦ hpart_nb v
  have hT_bound := hbound_part T S fun v _ ↦ by rw [hpart_nb v, add_comm]
  rw [hsplit_univ]
  linarith

/-- Quantitative balance defect bound:
`2 / n * ⌊n^2 / 4⌋ - √(|S| * |T|) < 80q^2 / (n * (n - 40q))`. -/
theorem two_div_mul_turan_sub_sqrt_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2))
    {S T : Finset V} (hST : IsBipartition S T)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card ≤ q) :
    2 / (Fintype.card V : ℝ) * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) -
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) <
      80 * (q : ℝ) ^ 2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 40 * (q : ℝ))) := by
  set n : ℕ := Fintype.card V
  obtain ⟨hn121, hn121_r, h4q, hq1r, hn_pos⟩ := standing_arith_bounds hq1 hqn
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 40 * (q : ℝ) := by nlinarith
  have : Nonempty V := Fintype.card_pos_iff.mp (by nlinarith)
  have : Nonempty (Fin n) := ⟨⟨0, by nlinarith⟩⟩
  obtain ⟨x, hx_nn, hx_le, hx_max, heig⟩ := exists_max_one_perronVector G
  have hx_lo := perronVector_entry_gt G hq1 hqn hlam htri hST hind hx_nn hx_le hx_max heig
  have h20_pos : 0 < 1 - 20 * (q : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; nlinarith
  have hdot_gt : (n : ℝ) - 40 * (q : ℝ) < x ⬝ᵥ x := by
    have hterm : ∀ u : V, 1 - 40 * (q : ℝ) / (n : ℝ) < x u * x u := fun u ↦ by
      have hlu := hx_lo u
      have hsq : (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 < x u * x u := by
        have := mul_self_lt_mul_self h20_pos.le hlu
        linarith
      have hexp : (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 =
          1 - 40 * (q : ℝ) / (n : ℝ) + (20 * (q : ℝ) / (n : ℝ)) ^ 2 := by ring
      have hpos_sq : 0 < (20 * (q : ℝ) / (n : ℝ)) ^ 2 := by positivity
      linarith
    calc
      (n : ℝ) - 40 * (q : ℝ) = ∑ _u : V, (1 - 40 * (q : ℝ) / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change (n : ℝ) - 40 * (q : ℝ) = (n : ℝ) * (1 - 40 * (q : ℝ) / (n : ℝ))
            field_simp [hn_pos.ne']
      _ < ∑ u : V, x u * x u := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hterm u
      _ = x ⬝ᵥ x := rfl
  have hdot_pos : 0 < x ⬝ᵥ x := hn_sub_pos.trans hdot_gt
  have hquad_eq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (x ⬝ᵥ x) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hquad_le : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) * (x ⬝ᵥ x) + 2 * (q : ℝ) := by
    have h1 := quad_form_le_completeBipartite_add_internal G hST hx_nn hx_le
    have h2 := completeBipartite_quad_le hST x
    have hind_r : ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hind
    linarith
  have hlam_lt : G.adjSpectralRadius <
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) + 2 * (q : ℝ) / ((n : ℝ) - 40 * (q : ℝ)) := by
    have hdiv1 : G.adjSpectralRadius ≤
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) + 2 * (q : ℝ) / (x ⬝ᵥ x) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hdot_pos]
      linarith
    have hdiv2 : 2 * (q : ℝ) / (x ⬝ᵥ x) < 2 * (q : ℝ) / ((n : ℝ) - 40 * (q : ℝ)) := by
      rw [div_lt_div_iff₀ hdot_pos hn_sub_pos]
      nlinarith
    linarith
  have hlam_ge : 2 / (n : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ) / (n : ℝ) ≤
      G.adjSpectralRadius := by
    have hray := two_mul_card_edgeFinset_div_le_adjSpectralRadius (matchingTuranGraph n q)
    rw [card_edgeFinset_matchingTuranGraph (by omega : 2 * q ≤ (n + 1) / 2),
      Fintype.card_fin] at hray
    have hrew : (2 * (((n ^ 2 / 4 + q : ℕ) : ℝ))) / (n : ℝ) =
        2 / (n : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [hrew] at hray
    exact hray.trans hlam
  have hdiff_eq : 2 * (q : ℝ) / ((n : ℝ) - 40 * (q : ℝ)) - 2 * (q : ℝ) / (n : ℝ) =
      80 * (q : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 40 * (q : ℝ))) := by
    rw [div_sub_div _ _ hn_sub_pos.ne' hn_pos.ne']; ring
  linarith

/-- Balancedness of the bipartition: under the standing hypotheses and `e(S) + e(T) ≤ q`,
we have `||S| - |T|| ≤ 1`. -/
theorem bipartition_balanced (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2))
    {S T : Finset V} (hST : IsBipartition S T)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card ≤ q) :
    (S.card : ℤ) - (T.card : ℤ) ≤ 1 ∧ (T.card : ℤ) - (S.card : ℤ) ≤ 1 := by
  set n : ℕ := Fintype.card V
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  have hn121_r : (121 : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn121
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 40 * (q : ℝ) := by nlinarith
  have hover := two_div_mul_turan_sub_sqrt_lt G hq1 hqn hlam htri hST hind
  have hrhs_lt : 80 * (q : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 40 * (q : ℝ))) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hn_pos hn_sub_pos) hn_pos]
    have h80 : 80 * (q : ℝ) ^ 2 < (n : ℝ) - 40 * (q : ℝ) := by nlinarith only [hn121_r, hq1r]
    nlinarith only [h80, hn_pos]
  have hlt_inv : 2 / (n : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) -
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) < 1 / (n : ℝ) := hover.trans hrhs_lt
  by_contra hnot
  have hsum_nat : S.card + T.card = n := hST.card_add_card
  have hsum_r : (S.card : ℝ) + (T.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_nat
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hdiff_ge : (2 : ℝ) ≤ |(S.card : ℝ) - (T.card : ℝ)| := by
      have h2 : (2 : ℤ) ≤ (S.card : ℤ) - (T.card : ℤ) ∨
          (2 : ℤ) ≤ (T.card : ℤ) - (S.card : ℤ) := by omega
      rcases h2 with h | h
      · have hr : (2 : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by exact_mod_cast h
        linarith [le_abs_self ((S.card : ℝ) - (T.card : ℝ))]
      · have hr : (2 : ℝ) ≤ (T.card : ℝ) - (S.card : ℝ) := by exact_mod_cast h
        linarith [neg_le_abs ((S.card : ℝ) - (T.card : ℝ))]
    have hprod_le : (S.card : ℝ) * (T.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 - 1 := by
      have hsq : (4 : ℝ) ≤ ((S.card : ℝ) - (T.card : ℝ)) ^ 2 := by
        rw [← sq_abs]; nlinarith
      nlinarith
    have hturan_eq : ((n ^ 2 / 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 / 4 := by
      have h1 : 4 * (n ^ 2 / 4) = n ^ 2 := by
        have : n ^ 2 = 4 * (k * k) := by rw [hk]; ring
        omega
      have hcast : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    have hlhs_eq : 2 / (n : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) - 1 / (n : ℝ) =
        (n : ℝ) / 2 - 1 / (n : ℝ) := by
      rw [hturan_eq]; field_simp [hn_pos.ne']; ring
    have hrhs_pos : 0 < (n : ℝ) / 2 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hsq_lt : (S.card : ℝ) * (T.card : ℝ) < ((n : ℝ) / 2 - 1 / (n : ℝ)) ^ 2 := by
      have hexp : ((n : ℝ) / 2 - 1 / (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 / 4 - 1 + 1 / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      have hpos : 0 < 1 / (n : ℝ) ^ 2 := by positivity
      linarith
    have hsqrt_lt : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) < (n : ℝ) / 2 - 1 / (n : ℝ) := by
      rw [Real.sqrt_lt' hrhs_pos]; exact hsq_lt
    linarith
  · have hdiff_ge : (3 : ℝ) ≤ |(S.card : ℝ) - (T.card : ℝ)| := by
      have h3 : (3 : ℤ) ≤ (S.card : ℤ) - (T.card : ℤ) ∨
          (3 : ℤ) ≤ (T.card : ℤ) - (S.card : ℤ) := by omega
      rcases h3 with h | h
      · have hr : (3 : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by exact_mod_cast h
        linarith [le_abs_self ((S.card : ℝ) - (T.card : ℝ))]
      · have hr : (3 : ℝ) ≤ (T.card : ℝ) - (S.card : ℝ) := by exact_mod_cast h
        linarith [neg_le_abs ((S.card : ℝ) - (T.card : ℝ))]
    have hprod_le : (S.card : ℝ) * (T.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 - 9 / 4 := by
      have hsq : (9 : ℝ) ≤ ((S.card : ℝ) - (T.card : ℝ)) ^ 2 := by
        rw [← sq_abs]; nlinarith
      nlinarith
    have hturan_eq : ((n ^ 2 / 4 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - 1) / 4 := by
      have h1 : 4 * (n ^ 2 / 4) + 1 = n ^ 2 := by
        have : n ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
        omega
      have hcast : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    have hlhs_eq : 2 / (n : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) - 1 / (n : ℝ) =
        (n : ℝ) / 2 - 3 / (2 * (n : ℝ)) := by
      rw [hturan_eq]; field_simp [hn_pos.ne']; ring
    have hrhs_pos : 0 < (n : ℝ) / 2 - 3 / (2 * (n : ℝ)) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hsq_lt : (S.card : ℝ) * (T.card : ℝ) < ((n : ℝ) / 2 - 3 / (2 * (n : ℝ))) ^ 2 := by
      have hexp : ((n : ℝ) / 2 - 3 / (2 * (n : ℝ))) ^ 2 =
          (n : ℝ) ^ 2 / 4 - 3 / 2 + 9 / (4 * (n : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      have hpos : 0 < 9 / (4 * (n : ℝ) ^ 2) := by positivity
      linarith
    have hsqrt_lt : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) <
        (n : ℝ) / 2 - 3 / (2 * (n : ℝ)) := by
      rw [Real.sqrt_lt' hrhs_pos]; exact hsq_lt
    linarith

/-! ### 6. Strict Spectral Comparison Below `⌊n^2 / 4⌋ + q` Edges -/

private lemma exists_bipartition_equiv {S T : Finset V} (hST : IsBipartition S T)
    (hScard : S.card = (Fintype.card V + 1) / 2) (hTcard : T.card = Fintype.card V / 2) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      (∀ u : Fin (Fintype.card V), u ∈ evenPart (Fintype.card V) ↔ e u ∈ S) ∧
      (∀ u : Fin (Fintype.card V), u ∈ oddPart (Fintype.card V) ↔ e u ∈ T) := by
  set n : ℕ := Fintype.card V
  have heven_card : Fintype.card {u : Fin n // u ∈ evenPart n} = Fintype.card {v : V // v ∈ S} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_evenPart, hScard]
  have hodd_card : Fintype.card {u : Fin n // u ∈ oddPart n} = Fintype.card {v : V // v ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_oddPart, hTcard]
  let eE : {u : Fin n // u ∈ evenPart n} ≃ {v : V // v ∈ S} := Fintype.equivOfCardEq heven_card
  let eO : {u : Fin n // u ∈ oddPart n} ≃ {v : V // v ∈ T} := Fintype.equivOfCardEq hodd_card
  have hpartFin := isBipartition_evenPart_oddPart n
  let toFun : Fin n → V := fun u ↦
    if hu : u ∈ evenPart n then (eE ⟨u, hu⟩).1
    else (eO ⟨u, (hpartFin.mem_or_mem u).resolve_left hu⟩).1
  let invFun : V → Fin n := fun v ↦
    if hv : v ∈ S then (eE.symm ⟨v, hv⟩).1
    else (eO.symm ⟨v, (hST.mem_or_mem v).resolve_left hv⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro u
    by_cases hu : u ∈ evenPart n
    · have h1 : toFun u = (eE ⟨u, hu⟩).1 := by simp only [toFun, hu, ↓reduceDIte]
      have hvS : toFun u ∈ S := h1 ▸ (eE ⟨u, hu⟩).2
      simp only [invFun, hvS, ↓reduceDIte]
      have hsub : (⟨toFun u, hvS⟩ : {v : V // v ∈ S}) = eE ⟨u, hu⟩ := Subtype.ext h1
      rw [hsub, Equiv.symm_apply_apply]
    · have h1 : toFun u = (eO ⟨u, (hpartFin.mem_or_mem u).resolve_left hu⟩).1 := by
        simp only [toFun, hu, ↓reduceDIte]
      have hvT : toFun u ∈ T := h1 ▸ (eO ⟨u, (hpartFin.mem_or_mem u).resolve_left hu⟩).2
      have hvS : toFun u ∉ S := Finset.disjoint_right.mp hST.1 hvT
      simp only [invFun, hvS, ↓reduceDIte]
      have hsub : (⟨toFun u, (hST.mem_or_mem (toFun u)).resolve_left hvS⟩ : {v : V // v ∈ T}) =
          eO ⟨u, (hpartFin.mem_or_mem u).resolve_left hu⟩ := Subtype.ext h1
      rw [hsub, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    by_cases hv : v ∈ S
    · have h1 : invFun v = (eE.symm ⟨v, hv⟩).1 := by simp only [invFun, hv, ↓reduceDIte]
      have huE : invFun v ∈ evenPart n := h1 ▸ (eE.symm ⟨v, hv⟩).2
      simp only [toFun, huE, ↓reduceDIte]
      have hsub : (⟨invFun v, huE⟩ : {u : Fin n // u ∈ evenPart n}) = eE.symm ⟨v, hv⟩ :=
        Subtype.ext h1
      rw [hsub, Equiv.apply_symm_apply]
    · have h1 : invFun v = (eO.symm ⟨v, (hST.mem_or_mem v).resolve_left hv⟩).1 := by
        simp only [invFun, hv, ↓reduceDIte]
      have huO : invFun v ∈ oddPart n := h1 ▸ (eO.symm ⟨v, (hST.mem_or_mem v).resolve_left hv⟩).2
      have huE : invFun v ∉ evenPart n := Finset.disjoint_right.mp hpartFin.1 huO
      simp only [toFun, huE, ↓reduceDIte]
      have hsub : (⟨invFun v, (hpartFin.mem_or_mem (invFun v)).resolve_left huE⟩ :
          {u : Fin n // u ∈ oddPart n}) = eO.symm ⟨v, (hST.mem_or_mem v).resolve_left hv⟩ :=
        Subtype.ext h1
      rw [hsub, Equiv.apply_symm_apply]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun u ↦ ?_, fun u ↦ ?_⟩
  · change u ∈ evenPart n ↔ toFun u ∈ S
    by_cases hu : u ∈ evenPart n
    · simp only [hu, true_iff, toFun, ↓reduceDIte]; exact (eE ⟨u, hu⟩).2
    · simp only [hu, false_iff, toFun, ↓reduceDIte]
      exact Finset.disjoint_right.mp hST.1 (eO ⟨u, (hpartFin.mem_or_mem u).resolve_left hu⟩).2
  · change u ∈ oddPart n ↔ toFun u ∈ T
    by_cases hu : u ∈ evenPart n
    · have hnot : u ∉ oddPart n := Finset.disjoint_left.mp hpartFin.1 hu
      simp only [hnot, false_iff, toFun, hu, ↓reduceDIte]
      exact Finset.disjoint_left.mp hST.1 (eE ⟨u, hu⟩).2
    · have huO : u ∈ oddPart n := (hpartFin.mem_or_mem u).resolve_left hu
      simp only [huO, true_iff, toFun, hu, ↓reduceDIte]
      exact (eO ⟨u, huO⟩).2

private lemma adjSpectralRadius_lt_matchingTuranGraph_of_edges_le_aux (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq1 : 1 ≤ q)
    (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    {S T : Finset V} (hST : IsBipartition S T)
    (hScard : S.card = (Fintype.card V + 1) / 2) (hTcard : T.card = Fintype.card V / 2)
    (hcut : (Fintype.card V : ℝ) ^ 2 / 4 - 2 * (q : ℝ) < (G.cutEdgeCount S T : ℝ))
    {x : V → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (hx_lo : ∀ v, 1 - 20 * (q : ℝ) / (Fintype.card V : ℝ) < x v)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hedge : G.edgeFinset.card + 1 ≤ Fintype.card V ^ 2 / 4 + q) :
    G.adjSpectralRadius < (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨hn121, hn121_r, h4q, hq1r, hn_pos⟩ := standing_arith_bounds hq1 hqn
  have : Nonempty V := Fintype.card_pos_iff.mp (by nlinarith)
  obtain ⟨e, heS, heT⟩ := exists_bipartition_equiv hST hScard hTcard
  let Y : SimpleGraph V :=
    { Adj := fun u v ↦ (matchingTuranGraph n q).Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ (matchingTuranGraph n q).loopless.irrefl (e.symm u) h⟩ }
  let iso : Y ≃g matchingTuranGraph n q := ⟨e.symm, Iff.rfl⟩
  have hY_sr : Y.adjSpectralRadius = (matchingTuranGraph n q).adjSpectralRadius :=
    SimpleGraph.Iso.adjSpectralRadius_eq iso
  have hY_edges : Y.edgeFinset.card = n ^ 2 / 4 + q := by
    rw [← card_edgeFinset_matchingTuranGraph (by omega : 2 * q ≤ (n + 1) / 2)]
    refine Finset.card_bij (fun a _ ↦ Sym2.map e.symm a) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective e.symm.injective h) ?_
    · intro a ha
      induction a using Sym2.ind with
      | _ u v =>
        exact (matchingTuranGraph n q).mem_edgeFinset.mpr (Y.mem_edgeFinset.mp ha)
    · intro b hb
      induction b using Sym2.ind with
      | _ u v =>
        refine ⟨s(e u, e v), ?_, by change s(e.symm (e u), e.symm (e v)) = s(u, v); simp⟩
        rw [Y.mem_edgeFinset]
        change (matchingTuranGraph n q).Adj (e.symm (e u)) (e.symm (e v))
        simpa using (matchingTuranGraph n q).mem_edgeFinset.mp hb
  let E_plus : Finset (Sym2 V) := Y.edgeFinset \ G.edgeFinset
  let E_minus : Finset (Sym2 V) := G.edgeFinset \ Y.edgeFinset
  have hY_split : Y.edgeFinset.card =
      (Y.edgeFinset ∩ G.edgeFinset).card + E_plus.card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hG_split : G.edgeFinset.card =
      (G.edgeFinset ∩ Y.edgeFinset).card + E_minus.card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hdiff_ge : E_minus.card + 1 ≤ E_plus.card := by
    rw [Finset.inter_comm] at hG_split
    omega
  have hcut_le_inter : G.cutEdgeCount S T ≤ (Y.edgeFinset ∩ G.edgeFinset).card := by
    rw [G.cutEdgeCount_eq_card_edgeFinset_between hST.1]
    refine Finset.card_le_card fun a ha ↦ ?_
    induction a using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at ha
      rcases ha with ⟨hGuv, ⟨huS, hvT⟩ | ⟨huT, hvS⟩⟩
      · refine Finset.mem_inter.mpr ⟨Y.mem_edgeFinset.mpr ?_, G.mem_edgeFinset.mpr hGuv⟩
        change (matchingTuranGraph n q).Adj (e.symm u) (e.symm v)
        rw [matchingTuranGraph_adj]
        have huE : e.symm u ∈ evenPart n := (heS (e.symm u)).mpr (by simpa using huS)
        have hvO : e.symm v ∈ oddPart n := (heT (e.symm v)).mpr (by simpa using hvT)
        simp only [mem_evenPart, mem_oddPart] at huE hvO
        exact Or.inl (by omega)
      · refine Finset.mem_inter.mpr ⟨Y.mem_edgeFinset.mpr ?_, G.mem_edgeFinset.mpr hGuv⟩
        change (matchingTuranGraph n q).Adj (e.symm u) (e.symm v)
        rw [matchingTuranGraph_adj]
        have huO : e.symm u ∈ oddPart n := (heT (e.symm u)).mpr (by simpa using huT)
        have hvE : e.symm v ∈ evenPart n := (heS (e.symm v)).mpr (by simpa using hvS)
        simp only [mem_evenPart, mem_oddPart] at huO hvE
        exact Or.inl (by omega)
  have hEplus_le : (E_plus.card : ℝ) < 3 * (q : ℝ) := by
    have hnat : E_plus.card + G.cutEdgeCount S T ≤ n ^ 2 / 4 + q := by omega
    have hcast : (E_plus.card : ℝ) + (G.cutEdgeCount S T : ℝ) ≤
        ((n ^ 2 / 4 : ℕ) : ℝ) + (q : ℝ) := by exact_mod_cast hnat
    have hturan_le : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have h1 : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
      have h2 : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    linarith
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩
  have h20_pos : 0 < 1 - 20 * (q : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; nlinarith
  have hf_gt : ∀ a : Sym2 V, (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 < f a := fun a ↦ by
    induction a using Sym2.ind with
    | _ u v =>
      change (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 < x u * x v
      have hu := hx_lo u
      have hv := hx_lo v
      nlinarith
  have hf_le : ∀ a : Sym2 V, f a ≤ 1 := fun a ↦ by
    induction a using Sym2.ind with
    | _ u v =>
      change x u * x v ≤ 1
      have hu_nn : 0 ≤ x u := h20_pos.le.trans (hx_lo u).le
      have hv_nn : 0 ≤ x v := h20_pos.le.trans (hx_lo v).le
      nlinarith [hx_le u, hx_le v]
  have hsum_diff : ∑ a ∈ Y.edgeFinset, f a - ∑ a ∈ G.edgeFinset, f a =
      ∑ a ∈ E_plus, f a - ∑ a ∈ E_minus, f a := by
    have hY_sum : ∑ a ∈ Y.edgeFinset, f a =
        ∑ a ∈ Y.edgeFinset ∩ G.edgeFinset, f a + ∑ a ∈ E_plus, f a :=
      (sum_inter_add_sum_sdiff Y.edgeFinset G.edgeFinset f).symm
    have hG_sum : ∑ a ∈ G.edgeFinset, f a =
        ∑ a ∈ G.edgeFinset ∩ Y.edgeFinset, f a + ∑ a ∈ E_minus, f a :=
      (sum_inter_add_sum_sdiff G.edgeFinset Y.edgeFinset f).symm
    rw [Finset.inter_comm] at hG_sum
    linarith
  have hEplus_ne : E_plus.Nonempty := Finset.card_pos.mp (by omega)
  have hplus_gt : (E_plus.card : ℝ) * (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 < ∑ a ∈ E_plus, f a := by
    calc
      (E_plus.card : ℝ) * (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2
          = ∑ _a ∈ E_plus, (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ a ∈ E_plus, f a := Finset.sum_lt_sum_of_nonempty hEplus_ne fun a _ ↦ hf_gt a
  have hminus_le : ∑ a ∈ E_minus, f a ≤ (E_minus.card : ℝ) := by
    calc
      ∑ a ∈ E_minus, f a ≤ ∑ _a ∈ E_minus, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ hf_le a
      _ = (E_minus.card : ℝ) := by simp
  have hdiff_r : (E_minus.card : ℝ) + 1 ≤ (E_plus.card : ℝ) := by exact_mod_cast hdiff_ge
  have hsum_pos : 0 < ∑ a ∈ Y.edgeFinset, f a - ∑ a ∈ G.edgeFinset, f a := by
    have hexp : (E_plus.card : ℝ) * (1 - 20 * (q : ℝ) / (n : ℝ)) ^ 2 - (E_minus.card : ℝ) =
        ((E_plus.card : ℝ) - (E_minus.card : ℝ)) -
          40 * (q : ℝ) / (n : ℝ) * (E_plus.card : ℝ) +
          (20 * (q : ℝ) / (n : ℝ)) ^ 2 * (E_plus.card : ℝ) := by ring
    have hterm_lt : 40 * (q : ℝ) / (n : ℝ) * (E_plus.card : ℝ) < 1 := by
      have h1 : 40 * (q : ℝ) / (n : ℝ) * (E_plus.card : ℝ) <
          40 * (q : ℝ) / (n : ℝ) * (3 * (q : ℝ)) :=
        mul_lt_mul_of_pos_left hEplus_le (by positivity)
      have h2 : 40 * (q : ℝ) / (n : ℝ) * (3 * (q : ℝ)) < 1 := by
        rw [show 40 * (q : ℝ) / (n : ℝ) * (3 * (q : ℝ)) = 120 * (q : ℝ) ^ 2 / (n : ℝ) by ring,
          div_lt_one hn_pos]
        nlinarith
      exact h1.trans h2
    have hsq_nn : 0 ≤ (20 * (q : ℝ) / (n : ℝ)) ^ 2 * (E_plus.card : ℝ) := by positivity
    linarith
  have hquad_lt : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) < x ⬝ᵥ (Y.adjMatrix ℝ *ᵥ x) := by
    rw [dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset G x,
      dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset Y x]
    change 2 * ∑ a ∈ G.edgeFinset, f a < 2 * ∑ a ∈ Y.edgeFinset, f a
    linarith
  have hdot_pos : 0 < x ⬝ᵥ x := by
    exact Finset.sum_pos (fun v _ ↦ mul_pos (h20_pos.trans (hx_lo v)) (h20_pos.trans (hx_lo v)))
      Finset.univ_nonempty
  have hG_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (x ⬝ᵥ x) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hY_quad : x ⬝ᵥ (Y.adjMatrix ℝ *ᵥ x) ≤ Y.adjSpectralRadius * (x ⬝ᵥ x) :=
    Y.adjSpectralRadius_dotProduct_mulVec_le x
  rw [← hY_sr]
  nlinarith

/-- Strict spectral comparison when `e(G) ≤ ⌊n^2 / 4⌋ + q - 1`: given a balanced bipartition
`(S, T)` with `e(S, T) > n^2 / 4 - 2q` and a Perron vector with entries in `(1 - 20q/n, 1]`,
we have `λ(G) < λ(Y_{n,2,q})`. -/
theorem adjSpectralRadius_lt_matchingTuranGraph_of_edges_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq1 : 1 ≤ q)
    (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    {S T : Finset V} (hST : IsBipartition S T)
    (hbal : (S.card : ℤ) - (T.card : ℤ) ≤ 1 ∧ (T.card : ℤ) - (S.card : ℤ) ≤ 1)
    (hcut : (Fintype.card V : ℝ) ^ 2 / 4 - 2 * (q : ℝ) < (G.cutEdgeCount S T : ℝ))
    {x : V → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (hx_lo : ∀ v, 1 - 20 * (q : ℝ) / (Fintype.card V : ℝ) < x v)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hedge : G.edgeFinset.card + 1 ≤ Fintype.card V ^ 2 / 4 + q) :
    G.adjSpectralRadius < (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius := by
  have hsum := hST.card_add_card
  by_cases hle : T.card ≤ S.card
  · exact adjSpectralRadius_lt_matchingTuranGraph_of_edges_le_aux G hq1 hqn hST
      (by omega) (by omega) hcut hx_le hx_lo heig hedge
  · have hcut' : (Fintype.card V : ℝ) ^ 2 / 4 - 2 * (q : ℝ) < (G.cutEdgeCount T S : ℝ) := by
      rwa [G.cutEdgeCount_comm T S]
    exact adjSpectralRadius_lt_matchingTuranGraph_of_edges_le_aux G hq1 hqn hST.symm
      (by omega) (by omega) hcut' hx_le hx_lo heig hedge

/-- Under `1 ≤ q ≤ √n / 11`, `λ(G) ≥ λ(Y_{n,2,q})`, and `t(G) ≤ q * ⌊n / 2⌋`, the graph `G`
must have at least `⌊n^2 / 4⌋ + q` edges. -/
theorem card_edgeFinset_ge_of_spectral_ge_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    Fintype.card V ^ 2 / 4 + q ≤ G.edgeFinset.card := by
  by_contra hlt
  push Not at hlt
  have hn121 : 121 * q ^ 2 ≤ Fintype.card V := sq_bound_of_le_sqrt_div_eleven hqn
  have : Nonempty V := Fintype.card_pos_iff.mp (by nlinarith)
  obtain ⟨S, T, hST, _, hcut5, hS5, hT5⟩ := exists_approx_bipartition G hq1 hqn hlam htri
  have hind := induce_add_induce_le_q G hq1 hqn htri hST hcut5 hS5.1 hT5.1
  obtain ⟨hcut2, _⟩ := refine_partition_and_degree G hq1 hqn hlam htri hST hind
  have hbal := bipartition_balanced G hq1 hqn hlam htri hST hind
  obtain ⟨x, hx_nn, hx_le, hx_max, heig⟩ := exists_max_one_perronVector G
  have hx_lo := perronVector_entry_gt G hq1 hqn hlam htri hST hind hx_nn hx_le hx_max heig
  have hstrict := adjSpectralRadius_lt_matchingTuranGraph_of_edges_le G hq1 hqn hST hbal hcut2
    hx_le hx_lo heig (by omega)
  linarith

/-! ### 7. Section 5 Structure Corollary, Theorem 2.2, and Proposition 4.8 -/

/-- Structural characterization of the equality regime: under `1 ≤ q ≤ √n / 11`,
`λ(G) ≥ λ(Y_{n,2,q})`, and `t(G) ≤ q * ⌊n / 2⌋`, we have `t(G) = q * ⌊n / 2⌋` and `G` admits
a balanced bipartition `(S, T)` with `|S| = ⌊n / 2⌋`, `|T| = ⌈n / 2⌉`, complete between `S`
and `T`, with exactly `q` triangle-free internal edges (all inside `T` when `n` is odd). -/
theorem structure_of_spectral_ge_matching_of_triangleCount_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq1 : 1 ≤ q)
    (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    G.triangleCount = q * (Fintype.card V / 2) ∧
    ∃ S T : Finset V, IsBipartition S T ∧
      S.card = Fintype.card V / 2 ∧ T.card = (Fintype.card V + 1) / 2 ∧
      G.cutEdgeCount S T = S.card * T.card ∧
      (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card = q ∧
      (G.induce (S : Set V)).CliqueFree 3 ∧ (G.induce (T : Set V)).CliqueFree 3 ∧
      (Odd (Fintype.card V) → (G.induce (S : Set V)).edgeFinset.card = 0) := by
  set n : ℕ := Fintype.card V
  obtain ⟨S₀, T₀, hST₀, _, hcut5, hS5, hT5⟩ := exists_approx_bipartition G hq1 hqn hlam htri
  have hind₀ := induce_add_induce_le_q G hq1 hqn htri hST₀ hcut5 hS5.1 hT5.1
  have hbal₀ := bipartition_balanced G hq1 hqn hlam htri hST₀ hind₀
  have hedge : n ^ 2 / 4 + q ≤ G.edgeFinset.card :=
    card_edgeFinset_ge_of_spectral_ge_matching G hq1 hqn hlam htri
  have hex_ord : ∃ S T : Finset V, IsBipartition S T ∧
      S.card = n / 2 ∧ T.card = (n + 1) / 2 ∧
      (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card ≤ q := by
    have hsum := hST₀.card_add_card
    by_cases hle : S₀.card ≤ T₀.card
    · exact ⟨S₀, T₀, hST₀, by omega, by omega, hind₀⟩
    · exact ⟨T₀, S₀, hST₀.symm, by omega, by omega, by omega⟩
  obtain ⟨S, T, hST, hScard, hTcard, hind⟩ := hex_ord
  have hprod : S.card * T.card = n ^ 2 / 4 := by
    rw [hScard, hTcard, ← card_oddPart n, ← card_evenPart n, mul_comm]
    exact card_evenPart_mul_card_oddPart n
  have hcut_le : G.cutEdgeCount S T ≤ S.card * T.card := cutEdgeCount_le_card_mul_card G S T
  have hsplit := G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
  have hcomp : G.cutEdgeCount S T = S.card * T.card := by omega
  have hind_eq : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card = q := by omega
  have htri_eq := bipartition_triangleCount_eq_of_completeBetween G hST hcomp
  rw [hScard, hTcard] at htri_eq
  have hbase_ge : q * (n / 2) ≤
      (G.induce (S : Set V)).edgeFinset.card * ((n + 1) / 2) +
        (G.induce (T : Set V)).edgeFinset.card * (n / 2) := by
    have h1 : (G.induce (S : Set V)).edgeFinset.card * (n / 2) ≤
        (G.induce (S : Set V)).edgeFinset.card * ((n + 1) / 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hind_eq, Nat.add_mul]
    omega
  have htri_final : G.triangleCount = q * (n / 2) := by omega
  have htfS : (G.induce (S : Set V)).CliqueFree 3 := by
    rw [← SimpleGraph.triangleCount_eq_zero_iff]; omega
  have htfT : (G.induce (T : Set V)).CliqueFree 3 := by
    rw [← SimpleGraph.triangleCount_eq_zero_iff]; omega
  have hodd : Odd n → (G.induce (S : Set V)).edgeFinset.card = 0 := by
    rintro ⟨k, hk⟩
    have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one] at htri_eq
    have h2 : (G.induce (S : Set V)).edgeFinset.card * (n / 2) +
        (G.induce (T : Set V)).edgeFinset.card * (n / 2) = q * (n / 2) := by
      rw [← Nat.add_mul, hind_eq]
    omega
  exact ⟨htri_final, S, T, hST, hScard, hTcard, hcomp, hind_eq, htfS, htfT, hodd⟩

/-- Spectral Lovász–Simonovits counting theorem: if `1 ≤ q ≤ √n / 11` and
`λ(G) ≥ λ(Y_{n,2,q})`, then `G` contains at least `q * ⌊n / 2⌋` triangles. -/
theorem spectral_lovasz_simonovits_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius) :
    q * (Fintype.card V / 2) ≤ G.triangleCount := by
  by_contra hlt
  push Not at hlt
  have hstr := structure_of_spectral_ge_matching_of_triangleCount_le G hq1 hqn hlam hlt.le
  omega

private lemma triangleCount_le_card_edgeFinset_sq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    H.triangleCount ≤ H.edgeFinset.card ^ 2 := by
  classical
  have hdeg_nb : ∀ v : W, 2 * H.vertexCliqueCount 3 v ≤ H.degree v ^ 2 := fun v ↦ by
    rw [H.vertexCliqueCount_three_eq_card_edgeFinset_induce v]
    set N := H.induce (H.neighborSet v)
    have hcardN : Fintype.card (H.neighborSet v) = H.degree v :=
      SimpleGraph.card_neighborSet_eq_degree H v
    have hsum : 2 * N.edgeFinset.card = ∑ w : H.neighborSet v, N.degree w :=
      N.sum_degrees_eq_twice_card_edges.symm
    have hle : ∑ w : H.neighborSet v, N.degree w ≤
        ∑ _w : H.neighborSet v, Fintype.card (H.neighborSet v) :=
      Finset.sum_le_sum fun w _ ↦ (N.degree_lt_card_verts w).le
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardN, ← sq] at hle
    change 2 * N.edgeFinset.card ≤ H.degree v ^ 2
    omega
  have h6 : 6 * H.triangleCount ≤ H.edgeFinset.card ^ 2 + H.edgeFinset.card := by
    have hsum1 : 6 * H.triangleCount = ∑ v : W, 2 * H.vertexCliqueCount 3 v := by
      rw [← Finset.mul_sum, H.sum_vertexCliqueCount_three_eq]; ring
    have hsum2 : ∑ v : W, 2 * H.vertexCliqueCount 3 v ≤ ∑ v : W, H.degree v ^ 2 :=
      Finset.sum_le_sum fun v _ ↦ hdeg_nb v
    exact (hsum1 ▸ hsum2).trans (sum_degree_sq_le H)
  rcases Nat.eq_zero_or_pos H.edgeFinset.card with h0 | hpos
  · rw [h0] at h6 ⊢; omega
  · have : H.edgeFinset.card ≤ H.edgeFinset.card ^ 2 := Nat.le_self_pow two_ne_zero _
    omega

/-- Sub-threshold spectral and triangle bound: if `1 ≤ q ≤ √n / 11` and `G` is obtained from
`T_{n,2}` by adding `q - 1` arbitrary edges inside the partite sets, then
`t(G) < q * ⌊n / 2⌋` and `λ(G) < λ(Y_{n,2,q})`. -/
theorem turan_add_edges_lt_matchingTuranGraph {n q : ℕ}
    (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (n : ℝ) / 11)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htur : turanGraph n 2 ≤ G)
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + (q - 1)) :
    G.triangleCount < q * (n / 2) ∧
      G.adjSpectralRadius < (matchingTuranGraph n q).adjSpectralRadius := by
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  have hST := isBipartition_evenPart_oddPart n
  have hcomp : G.cutEdgeCount (evenPart n) (oddPart n) = (evenPart n).card * (oddPart n).card := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    have hdeg : ∀ u ∈ evenPart n, G.degreeIn (oddPart n) u = (oddPart n).card := fun u hu ↦ by
      rw [SimpleGraph.degreeIn_def]
      have hf : G.neighborFinsetIn (oddPart n) u = oddPart n := by
        ext v
        simp only [SimpleGraph.mem_neighborFinsetIn, mem_evenPart, mem_oddPart] at hu ⊢
        refine ⟨And.left, fun hv ↦ ⟨hv, htur ((turanGraph_adj).mpr (by omega))⟩⟩
      rw [hf]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hsplit := G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
  rw [hcomp, card_evenPart_mul_card_oddPart] at hsplit
  have hind_eq : (G.induce (evenPart n : Set (Fin n))).edgeFinset.card +
      (G.induce (oddPart n : Set (Fin n))).edgeFinset.card = q - 1 := by omega
  have htri_eq := bipartition_triangleCount_eq_of_completeBetween G hST hcomp
  rw [card_evenPart, card_oddPart] at htri_eq
  set e1 := (G.induce (evenPart n : Set (Fin n))).edgeFinset.card
  set e2 := (G.induce (oddPart n : Set (Fin n))).edgeFinset.card
  have ht1 : (G.induce (evenPart n : Set (Fin n))).triangleCount ≤ e1 ^ 2 :=
    triangleCount_le_card_edgeFinset_sq _
  have ht2 : (G.induce (oddPart n : Set (Fin n))).triangleCount ≤ e2 ^ 2 :=
    triangleCount_le_card_edgeFinset_sq _
  have hsq_sum : e1 ^ 2 + e2 ^ 2 ≤ (q - 1) ^ 2 := by
    rw [← hind_eq]; nlinarith
  have hlin : e1 * (n / 2) + e2 * ((n + 1) / 2) ≤ (q - 1) * (n / 2 + 1) := by
    have h1 : n / 2 ≤ n / 2 + 1 := Nat.le_succ _
    have h2 : (n + 1) / 2 ≤ n / 2 + 1 := by omega
    have h3 : e1 * (n / 2) ≤ e1 * (n / 2 + 1) := Nat.mul_le_mul_left _ h1
    have h4 : e2 * ((n + 1) / 2) ≤ e2 * (n / 2 + 1) := Nat.mul_le_mul_left _ h2
    rw [← hind_eq, Nat.add_mul]
    omega
  have htri_lt : G.triangleCount < q * (n / 2) := by
    have hhalf_ge : 60 * q ^ 2 ≤ n / 2 := by omega
    have hq_sub : (q - 1) + (q - 1) ^ 2 < n / 2 := by
      have hle : q - 1 ≤ q := Nat.sub_le q 1
      have hsq_le : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
      have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
      omega
    have hmul : (q - 1) * (n / 2 + 1) = (q - 1) * (n / 2) + (q - 1) := by ring
    have hqmul : q * (n / 2) = (q - 1) * (n / 2) + n / 2 := by
      cases q with
      | zero => omega
      | succ m => simp [Nat.add_mul]
    omega
  refine ⟨htri_lt, ?_⟩
  by_contra hge
  push Not at hge
  have hqn' : (q : ℝ) ≤ Real.sqrt (Fintype.card (Fin n) : ℝ) / 11 := by
    rw [Fintype.card_fin]; exact hqn
  have hge' : (matchingTuranGraph (Fintype.card (Fin n)) q).adjSpectralRadius ≤
      G.adjSpectralRadius := by
    rw [Fintype.card_fin]; exact hge
  have hcnt := spectral_lovasz_simonovits_matching G hq1 hqn' hge'
  rw [Fintype.card_fin] at hcnt
  omega

end SpectralCountingLemmas

end Papers.arxiv_2408_01709
