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
public import Papers.arxiv_2408_01709.TriangleBounds

import Mathlib.Analysis.Real.Sqrt

/-!
# Spectral Balogh–Clemen Triangle-Covering Stability for `arxiv-2408.01709`

Formalizes Section 6 and Theorem 2.5 (`spectral_balogh_clemen`) of Li–Feng–Peng: for every
finite simple graph `G` on `n ≥ 28 * s ^ 2` vertices with `λ(G) ≥ λ(T_{n,2})` and triangle
covering number `τ_3(G) ≥ s`, the triangle count satisfies `t(G) ≥ (1 / 2) * s * n - 5 * s ^ 2`.

This module establishes Claim 1 (`spectral_balogh_clemen_claim1`), Claim 2
(`spectral_balogh_clemen_claim2`), direct standard-axiom proofs of the small cases `s = 1` and
`s = 2`, the unified main theorem `spectral_balogh_clemen`, and concrete non-vacuity witnesses on
`matchingTuranGraph`, all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset

/-! ### 1. Arithmetic and Bipartition Helpers -/

section Helpers

private lemma sq_div_four_bounds (n : ℕ) :
    (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) ∧
      ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  have hnat : 4 * (n ^ 2 / 4) ≤ n ^ 2 ∧ n ^ 2 ≤ 4 * (n ^ 2 / 4) + 1 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
      omega
    · have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      omega
  have hr1 : (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat.1
  have hr2 : (n : ℝ) ^ 2 ≤ (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat.2
  constructor <;> linarith

private lemma half_sub_one_lt_sqrt_turan {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1) / 2 < Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) := by
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlo : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := (sq_div_four_bounds n).1
  have hsq : (((n : ℝ) - 1) / 2) ^ 2 < ((n ^ 2 / 4 : ℕ) : ℝ) := by nlinarith
  rw [← Real.sqrt_sq (by linarith : 0 ≤ ((n : ℝ) - 1) / 2)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

private lemma nat_add_one_le_add_of_sub_lt {a b c : ℕ}
    (h : (a : ℝ) - (b : ℝ) < (c : ℝ)) : a + 1 ≤ c + b := by
  have hlt : (a : ℝ) < ((c + b : ℕ) : ℝ) := by push_cast; linarith
  have hnat : a < c + b := Nat.cast_lt.mp hlt
  omega

private lemma cutEdgeCount_le_card_mul_card {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.cutEdgeCount S T ≤ S.card * T.card := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left]
  calc
    ∑ u ∈ S, G.degreeIn T u ≤ ∑ _u ∈ S, T.card :=
      Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card T u
    _ = S.card * T.card := by simp

private lemma card_mul_card_le_sq_div_four {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset V} (hST : IsBipartition S T) :
    S.card * T.card ≤ Fintype.card V ^ 2 / 4 := by
  have hsum : S.card + T.card = Fintype.card V := hST.card_add_card
  have h4 : 4 * (S.card * T.card) ≤ Fintype.card V ^ 2 := by
    rw [← hsum]
    have hdiff : (S.card : ℤ) ^ 2 + (T.card : ℤ) ^ 2 ≥ 2 * (S.card : ℤ) * (T.card : ℤ) := by
      nlinarith [sq_nonneg ((S.card : ℤ) - (T.card : ℤ))]
    have hz : (4 : ℤ) * ((S.card : ℤ) * (T.card : ℤ)) ≤ ((S.card : ℤ) + (T.card : ℤ)) ^ 2 := by
      nlinarith
    exact_mod_cast hz
  omega

private lemma part_cards_of_mul_ge {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset V} (hST : IsBipartition S T) {c : ℝ} (hc : 0 ≤ c)
    (hmul : (Fintype.card V : ℝ) ^ 2 / 4 - c ≤ (S.card : ℝ) * (T.card : ℝ)) :
    (Fintype.card V : ℝ) / 2 - Real.sqrt c ≤ (S.card : ℝ) ∧
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + Real.sqrt c ∧
    (Fintype.card V : ℝ) / 2 - Real.sqrt c ≤ (T.card : ℝ) ∧
    (T.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + Real.sqrt c := by
  have hsum : (S.card : ℝ) + (T.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hST.card_add_card
  have hS_sq : ((S.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 ≤ (Real.sqrt c) ^ 2 := by
    rw [Real.sq_sqrt hc]
    nlinarith
  have hS_abs : |(S.card : ℝ) - (Fintype.card V : ℝ) / 2| ≤ Real.sqrt c := by
    rw [← sq_abs] at hS_sq
    exact le_of_sq_le_sq hS_sq (Real.sqrt_nonneg c)
  have hS_lo : (Fintype.card V : ℝ) / 2 - Real.sqrt c ≤ (S.card : ℝ) := by
    linarith [(abs_le.mp hS_abs).1]
  have hS_hi : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + Real.sqrt c := by
    linarith [(abs_le.mp hS_abs).2]
  exact ⟨hS_lo, hS_hi, by linarith, by linarith⟩

private lemma spectralRadius_bounds_of_ge_turan {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hlam : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius) :
    ((Fintype.card V : ℝ) - 1) / 2 < G.adjSpectralRadius ∧
      0 < G.adjSpectralRadius ∧
      ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
  have hge : Real.sqrt ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ G.adjSpectralRadius := by
    simpa [adjSpectralRadius_turanGraph_two] using hlam
  have hgt : ((Fintype.card V : ℝ) - 1) / 2 < G.adjSpectralRadius :=
    (half_sub_one_lt_sqrt_turan hn).trans_le hge
  have hnr : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hsq : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  exact ⟨hgt, by linarith, hsq⟩

end Helpers

/-! ### 2. Bipartition Stability and Exact Internal-Edge Count -/

section SectionSixClaims

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge and bipartition stability step for the spectral Balogh–Clemen theorem: under `1 ≤ s`,
`28 * s ^ 2 ≤ n`, `λ(T_{n,2}) ≤ λ(G)`, and `t(G) ≤ s * (n - 1) / 2`, we have
`e(G) > ⌊n^2 / 4⌋ - 3s` and there exists a bipartition `(S, T)` with `e(S) + e(T) < 6s`,
`e(S, T) > ⌊n^2 / 4⌋ - 9s`, and `n / 2 - 3 * √s ≤ |S|, |T| ≤ n / 2 + 3 * √s`. -/
theorem spectral_balogh_clemen_claim1 (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hs : 1 ≤ s) (hn : 28 * s ^ 2 ≤ Fintype.card V)
    (hlam : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htri : (G.triangleCount : ℝ) ≤ (s : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) :
    (((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) - 3 * (s : ℝ) < (G.edgeFinset.card : ℝ)) ∧
    (∃ S T : Finset V, IsBipartition S T ∧
      (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card < 6 * s ∧
      (((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) - 9 * (s : ℝ) < (G.cutEdgeCount S T : ℝ)) ∧
      (Fintype.card V : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * Real.sqrt (s : ℝ) ∧
      (Fintype.card V : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) ≤ (T.card : ℝ) ∧
      (T.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * Real.sqrt (s : ℝ)) := by
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjSpectralRadius
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn28 : 28 ≤ n := by nlinarith
  have hnr : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn28
  obtain ⟨hlam_gt, hlam_pos, hlam_sq⟩ :=
    spectralRadius_bounds_of_ge_turan G (by omega : 2 ≤ n) hlam
  have hspec := triangleCount_ge_spectral_bound G
  have hm_gt : ((n ^ 2 / 4 : ℕ) : ℝ) - 3 * (s : ℝ) < (G.edgeFinset.card : ℝ) := by
    by_cases ht0 : G.triangleCount = 0
    · rw [ht0, Nat.cast_zero] at hspec
      have hle : lam ^ 2 ≤ (G.edgeFinset.card : ℝ) := by nlinarith
      linarith
    · have ht_pos : (0 : ℝ) < (G.triangleCount : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
      have hdiv1 : 3 * (G.triangleCount : ℝ) / lam <
          3 * (G.triangleCount : ℝ) / (((n : ℝ) - 1) / 2) := by
        rw [div_lt_div_iff₀ hlam_pos (by linarith)]
        nlinarith
      have hdiv2 : 3 * (G.triangleCount : ℝ) / (((n : ℝ) - 1) / 2) ≤ 3 * (s : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have he_ge : lam ^ 2 - 3 * (G.triangleCount : ℝ) / lam ≤ (G.edgeFinset.card : ℝ) := by
        have h1 : lam ^ 2 - (G.edgeFinset.card : ℝ) ≤ 3 * (G.triangleCount : ℝ) / lam := by
          rw [le_div_iff₀ hlam_pos]
          linarith
        linarith
      linarith
  have hm_nat : n ^ 2 / 4 + 1 ≤ G.edgeFinset.card + 3 * s :=
    nat_add_one_le_add_of_sub_lt (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hm_gt)
  have hm_r : (n : ℝ) ^ 2 / 4 - 3 * (s : ℝ) + 3 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    have hlo : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := (sq_div_four_bounds n).1
    have hm_r' : ((n ^ 2 / 4 : ℕ) : ℝ) + 1 ≤ (G.edgeFinset.card : ℝ) + 3 * (s : ℝ) := by
      exact_mod_cast hm_nat
    linarith
  have hnot_far : ¬ IsFarFromBipartite G (6 * (s : ℝ)) := by
    intro hfar
    have h35 := triangleCount_ge_of_isFarFromBipartite G hfar
    have hgt : (s : ℝ) * ((n : ℝ) - 1) / 2 <
        (n : ℝ) / 6 * ((G.edgeFinset.card : ℝ) + 6 * (s : ℝ) - (n : ℝ) ^ 2 / 4) := by
      nlinarith
    linarith
  obtain ⟨S, T, hST, hST_ind_r⟩ :=
    exists_isBipartition_induce_add_lt_of_not_isFarFromBipartite hnot_far
  have hST_ind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card < 6 * s := by
    have hlt : (((G.induce (S : Set V)).edgeFinset.card +
        (G.induce (T : Set V)).edgeFinset.card : ℕ) : ℝ) < ((6 * s : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hlt
  have hcut_gt : ((n ^ 2 / 4 : ℕ) : ℝ) - 9 * (s : ℝ) < (G.cutEdgeCount S T : ℝ) := by
    have hsplit : (G.cutEdgeCount S T : ℝ) +
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
    linarith
  have hcut_nat : n ^ 2 / 4 + 1 ≤ G.cutEdgeCount S T + 9 * s :=
    nat_add_one_le_add_of_sub_lt (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut_gt)
  have hmul_ge : (n : ℝ) ^ 2 / 4 - 9 * (s : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
    have hlo : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := (sq_div_four_bounds n).1
    have hcut_r : ((n ^ 2 / 4 : ℕ) : ℝ) + 1 ≤ (G.cutEdgeCount S T : ℝ) + 9 * (s : ℝ) := by
      exact_mod_cast hcut_nat
    have hcut_le : (G.cutEdgeCount S T : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
      exact_mod_cast cutEdgeCount_le_card_mul_card G S T
    linarith
  have hcards := part_cards_of_mul_ge hST (by positivity : (0 : ℝ) ≤ 9 * (s : ℝ)) hmul_ge
  have hsqrt9 : Real.sqrt (9 * (s : ℝ)) = 3 * Real.sqrt (s : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsqrt9] at hcards
  exact ⟨hm_gt, S, T, hST, hST_ind, hcut_gt, hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2⟩

/-- Exact internal-edge count refinement for the spectral Balogh–Clemen theorem: under `3 ≤ s`,
`28 * s ^ 2 ≤ n`, `s ≤ τ_3(G)`, `t(G) ≤ s * (n - 1) / 2`, and a bipartition `(S, T)` satisfying
cut and part-size lower bounds `e(S, T) > ⌊n^2 / 4⌋ - 9s` and `|S|, |T| ≥ n / 2 - 3 * √s`, the
number of internal edges equals `s` exactly: `e(S) + e(T) = s`. -/
theorem spectral_balogh_clemen_claim2 (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hs : 3 ≤ s) (hn : 28 * s ^ 2 ≤ Fintype.card V)
    (htau : s ≤ triangleCoveringNumber G)
    (htri : (G.triangleCount : ℝ) ≤ (s : ℝ) * ((Fintype.card V : ℝ) - 1) / 2)
    {S T : Finset V} (hST : IsBipartition S T)
    (hcut : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) - 9 * (s : ℝ) < (G.cutEdgeCount S T : ℝ))
    (hS_lo : (Fintype.card V : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) ≤ (S.card : ℝ))
    (hT_lo : (Fintype.card V : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) ≤ (T.card : ℝ)) :
    (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card = s := by
  set n : ℕ := Fintype.card V
  set k : ℕ := (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card
  set r : ℕ := S.card * T.card - G.cutEdgeCount S T
  have hk_ge : s ≤ k := htau.trans (triangleCoveringNumber_le_induce_add_induce G hST)
  by_contra hne
  have hk_gt : s + 1 ≤ k := by omega
  have hcut_nat : n ^ 2 / 4 + 1 ≤ G.cutEdgeCount S T + 9 * s :=
    nat_add_one_le_add_of_sub_lt (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut)
  have hmul_le : S.card * T.card ≤ n ^ 2 / 4 := card_mul_card_le_sq_div_four hST
  have hr_le_nat : r ≤ 9 * s - 1 := by omega
  have hr_le : (r : ℝ) ≤ 9 * (s : ℝ) - 1 := by
    have h1 : (r : ℝ) ≤ ((9 * s - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le_nat
    have h2 : ((9 * s - 1 : ℕ) : ℝ) = 9 * (s : ℝ) - 1 := by
      have : 1 ≤ 9 * s := by omega
      rw [Nat.cast_sub this]
      push_cast
      rfl
    linarith
  have hmin_ge : (n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) ≤ (min S.card T.card : ℝ) :=
    le_min hS_lo hT_lo
  have hbip := bipartition_triangleCount_ge G hST
  dsimp only at hbip
  have hbip' : (k : ℝ) * ((n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) - (9 * (s : ℝ) - 1)) ≤
      (G.triangleCount : ℝ) := by
    have h1 : (k : ℝ) * ((n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ)) - (9 * (s : ℝ) - 1) * (k : ℝ) ≤
        (k : ℝ) * (min S.card T.card : ℝ) - (r : ℝ) * (k : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have hnr : 28 * (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsr : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsqrt_le_2s : 3 * Real.sqrt (s : ℝ) ≤ 2 * (s : ℝ) := by
    have hsq : (3 * Real.sqrt (s : ℝ)) ^ 2 ≤ (2 * (s : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (s : ℝ))]
      nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  have hfac_nn : 0 ≤ (n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) - (9 * (s : ℝ) - 1) := by nlinarith
  have hk_ge_r : (s : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
  have hstep : ((s : ℝ) + 1) * ((n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) - (9 * (s : ℝ) - 1)) ≤
      (s : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hmul_le' : ((s : ℝ) + 1) * ((n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) - (9 * (s : ℝ) - 1)) ≤
        (k : ℝ) * ((n : ℝ) / 2 - 3 * Real.sqrt (s : ℝ) - (9 * (s : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hk_ge_r hfac_nn
    linarith
  by_cases hs3 : s = 3
  · subst hs3
    have hsqrt3 : 3 * Real.sqrt (3 : ℝ) ≤ 5.2 := by
      have hsq : (3 * Real.sqrt (3 : ℝ)) ^ 2 ≤ (5.2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    push_cast at hnr hstep
    linarith
  · have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 4 ≤ s by omega)
    have hsqrt_le : 3 * Real.sqrt (s : ℝ) ≤ (3 / 2 : ℝ) * (s : ℝ) := by
      have hsq : (3 * Real.sqrt (s : ℝ)) ^ 2 ≤ ((3 / 2 : ℝ) * (s : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (s : ℝ))]
        nlinarith
      exact le_of_sq_le_sq hsq (by linarith)
    nlinarith

end SectionSixClaims

/-! ### 3. Direct Small Cases `s = 1, 2` and Main Theorem 2.5 -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral Balogh–Clemen triangle lower bound for `s = 1`: if `28 ≤ n`, `λ(T_{n,2}) ≤ λ(G)`,
and `1 ≤ τ_3(G)`, then `n / 2 - 5 ≤ t(G)`. -/
theorem spectral_balogh_clemen_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 28 ≤ Fintype.card V)
    (hlam : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htau : 1 ≤ triangleCoveringNumber G) :
    (Fintype.card V : ℝ) / 2 - 5 ≤ (G.triangleCount : ℝ) := by
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjSpectralRadius
  have hnr : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_contra hlt
  push Not at hlt
  obtain ⟨hlam_gt, hlam_pos, hlam_sq⟩ :=
    spectralRadius_bounds_of_ge_turan G (by omega : 2 ≤ n) hlam
  have hspec := triangleCount_ge_spectral_bound G
  have h3t_lt : 3 * (G.triangleCount : ℝ) / lam < 3 := by
    rw [div_lt_iff₀ hlam_pos]
    linarith
  have hm_gt : ((n ^ 2 / 4 : ℕ) : ℝ) - 3 < (G.edgeFinset.card : ℝ) := by
    have h1 : lam ^ 2 - (G.edgeFinset.card : ℝ) ≤ 3 * (G.triangleCount : ℝ) / lam := by
      rw [le_div_iff₀ hlam_pos]
      linarith
    linarith
  have hm_nat : n ^ 2 / 4 ≤ G.edgeFinset.card + 2 := by
    have h1 := nat_add_one_le_add_of_sub_lt (b := 3) (by simpa using hm_gt)
    omega
  have hlo : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := (sq_div_four_bounds n).1
  have hm_r : (n : ℝ) ^ 2 / 4 - 9 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    have h1 : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) + 2 := by exact_mod_cast hm_nat
    linarith
  have hnot_far : ¬ IsFarFromBipartite G 6 := by
    intro hfar
    have h35 := triangleCount_ge_of_isFarFromBipartite G hfar
    nlinarith
  obtain ⟨S, T, hST, hST_ind_r⟩ :=
    exists_isBipartition_induce_add_lt_of_not_isFarFromBipartite hnot_far
  set k : ℕ := (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card
  have hk_le : k ≤ 5 := by
    have hk_r : (k : ℝ) = ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) := Nat.cast_add _ _
    have hlt6 : (k : ℝ) < ((6 : ℕ) : ℝ) := by rw [hk_r, Nat.cast_ofNat]; exact hST_ind_r
    have hk6 : k < 6 := Nat.cast_lt.mp hlt6
    omega
  have hk_ge : 1 ≤ k := htau.trans (triangleCoveringNumber_le_induce_add_induce G hST)
  have hsplit : G.cutEdgeCount S T + k = G.edgeFinset.card := by
    have h := G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
    omega
  have hmul_le : S.card * T.card ≤ n ^ 2 / 4 := card_mul_card_le_sq_div_four hST
  have hr_le : S.card * T.card - G.cutEdgeCount S T ≤ k + 2 := by omega
  have hmul_ge : (n : ℝ) ^ 2 / 4 - ((k : ℝ) + 3) ≤ (S.card : ℝ) * (T.card : ℝ) := by
    have hcut_le : (G.cutEdgeCount S T : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
      exact_mod_cast cutEdgeCount_le_card_mul_card G S T
    have hsplit_r : (G.cutEdgeCount S T : ℝ) + (k : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hcards := part_cards_of_mul_ge hST (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3) hmul_ge
  have hmin_ge : (n : ℝ) / 2 - Real.sqrt ((k : ℝ) + 3) ≤ (min S.card T.card : ℝ) :=
    le_min hcards.1 hcards.2.2.1
  have hbip := bipartition_triangleCount_ge G hST
  dsimp only at hbip
  have htri_ge : (k : ℝ) * ((n : ℝ) / 2 - Real.sqrt ((k : ℝ) + 3) - ((k : ℝ) + 2)) ≤
      (G.triangleCount : ℝ) := by
    have hr_r : ((S.card * T.card - G.cutEdgeCount S T : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
      exact_mod_cast hr_le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hsqrt_le_3 : Real.sqrt ((k : ℝ) + 3) ≤ 3 := by
    have hkr : (k : ℝ) ≤ 5 := by exact_mod_cast hk_le
    have hsq : (Real.sqrt ((k : ℝ) + 3)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3)]
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  interval_cases k
  · norm_num at htri_ge
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at htri_ge
    linarith
  · norm_num at htri_ge hsqrt_le_3; linarith
  · norm_num at htri_ge hsqrt_le_3; linarith
  · norm_num at htri_ge hsqrt_le_3; linarith
  · norm_num at htri_ge hsqrt_le_3; linarith

/-- Spectral Balogh–Clemen triangle lower bound for `s = 2`: if `112 ≤ n`, `λ(T_{n,2}) ≤ λ(G)`,
and `2 ≤ τ_3(G)`, then `n - 20 ≤ t(G)`. -/
theorem spectral_balogh_clemen_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 112 ≤ Fintype.card V)
    (hlam : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htau : 2 ≤ triangleCoveringNumber G) :
    (Fintype.card V : ℝ) - 20 ≤ (G.triangleCount : ℝ) := by
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjSpectralRadius
  have hnr : (112 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_contra hlt
  push Not at hlt
  obtain ⟨hlam_gt, hlam_pos, hlam_sq⟩ :=
    spectralRadius_bounds_of_ge_turan G (by omega : 2 ≤ n) hlam
  have hspec := triangleCount_ge_spectral_bound G
  have h3t_lt : 3 * (G.triangleCount : ℝ) / lam < 6 := by
    rw [div_lt_iff₀ hlam_pos]
    linarith
  have hm_gt : ((n ^ 2 / 4 : ℕ) : ℝ) - 6 < (G.edgeFinset.card : ℝ) := by
    have h1 : lam ^ 2 - (G.edgeFinset.card : ℝ) ≤ 3 * (G.triangleCount : ℝ) / lam := by
      rw [le_div_iff₀ hlam_pos]
      linarith
    linarith
  have hm_nat : n ^ 2 / 4 ≤ G.edgeFinset.card + 5 := by
    have h1 := nat_add_one_le_add_of_sub_lt (b := 6) (by simpa using hm_gt)
    omega
  have hlo : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := (sq_div_four_bounds n).1
  have hm_r : (n : ℝ) ^ 2 / 4 - 21 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    have h1 : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) + 5 := by exact_mod_cast hm_nat
    linarith
  have hnot_far : ¬ IsFarFromBipartite G 12 := by
    intro hfar
    have h35 := triangleCount_ge_of_isFarFromBipartite G hfar
    nlinarith
  obtain ⟨S, T, hST, hST_ind_r⟩ :=
    exists_isBipartition_induce_add_lt_of_not_isFarFromBipartite hnot_far
  set k : ℕ := (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card
  have hk_le : k ≤ 11 := by
    have hk_r : (k : ℝ) = ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) := Nat.cast_add _ _
    have hlt12 : (k : ℝ) < ((12 : ℕ) : ℝ) := by rw [hk_r, Nat.cast_ofNat]; exact hST_ind_r
    have hk12 : k < 12 := Nat.cast_lt.mp hlt12
    omega
  have hk_ge : 2 ≤ k := htau.trans (triangleCoveringNumber_le_induce_add_induce G hST)
  have hsplit : G.cutEdgeCount S T + k = G.edgeFinset.card := by
    have h := G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
    omega
  have hmul_le : S.card * T.card ≤ n ^ 2 / 4 := card_mul_card_le_sq_div_four hST
  have hr_le : S.card * T.card - G.cutEdgeCount S T ≤ k + 5 := by omega
  have hmul_ge : (n : ℝ) ^ 2 / 4 - ((k : ℝ) + 6) ≤ (S.card : ℝ) * (T.card : ℝ) := by
    have hcut_le : (G.cutEdgeCount S T : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
      exact_mod_cast cutEdgeCount_le_card_mul_card G S T
    have hsplit_r : (G.cutEdgeCount S T : ℝ) + (k : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hcards := part_cards_of_mul_ge hST (by positivity : (0 : ℝ) ≤ (k : ℝ) + 6) hmul_ge
  have hmin_ge : (n : ℝ) / 2 - Real.sqrt ((k : ℝ) + 6) ≤ (min S.card T.card : ℝ) :=
    le_min hcards.1 hcards.2.2.1
  have hbip := bipartition_triangleCount_ge G hST
  dsimp only at hbip
  have htri_ge : (k : ℝ) * ((n : ℝ) / 2 - Real.sqrt ((k : ℝ) + 6) - ((k : ℝ) + 5)) ≤
      (G.triangleCount : ℝ) := by
    have hr_r : ((S.card * T.card - G.cutEdgeCount S T : ℕ) : ℝ) ≤ (k : ℝ) + 5 := by
      exact_mod_cast hr_le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  by_cases hk2 : k = 2
  · rw [hk2] at htri_ge
    have hsqrt8 : Real.sqrt ((2 : ℝ) + 6) ≤ 3 := by
      have hsq : (Real.sqrt ((2 : ℝ) + 6)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (2 : ℝ) + 6)]
        norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    norm_num at htri_ge hsqrt8
    linarith
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
    have hk11 : (k : ℝ) ≤ 11 := by exact_mod_cast hk_le
    have hsqrt_le_5 : Real.sqrt ((k : ℝ) + 6) ≤ 5 := by
      have hsq : (Real.sqrt ((k : ℝ) + 6)) ^ 2 ≤ (5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ) + 6)]
        linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have htri_ge' : (k : ℝ) * ((n : ℝ) / 2 - 5 - ((k : ℝ) + 5)) ≤ (G.triangleCount : ℝ) := by
      nlinarith
    nlinarith

/-- Spectral Balogh–Clemen triangle-covering stability theorem: if `G` is a graph on
`n ≥ 28 * s ^ 2` vertices with `λ(G) ≥ λ(T_{n,2})` and triangle covering number `τ_3(G) ≥ s`,
then `G` contains at least `(1 / 2) * s * n - 5 * s ^ 2` triangles. -/
theorem spectral_balogh_clemen (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hn : 28 * s ^ 2 ≤ Fintype.card V)
    (hlam : (turanGraph (Fintype.card V) 2).adjSpectralRadius ≤ G.adjSpectralRadius)
    (htau : s ≤ triangleCoveringNumber G) :
    (1 / 2 : ℝ) * (s : ℝ) * (Fintype.card V : ℝ) - 5 * (s : ℝ) ^ 2 ≤ (G.triangleCount : ℝ) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · by_cases hs1 : s = 1
    · subst hs1
      have h1 := spectral_balogh_clemen_one G (by omega) hlam htau
      push_cast
      linarith
    · by_cases hs2 : s = 2
      · subst hs2
        have h2 := spectral_balogh_clemen_two G (by omega) hlam htau
        push_cast
        linarith
      · have hs3 : 3 ≤ s := by omega
        set n : ℕ := Fintype.card V
        by_cases htri : (G.triangleCount : ℝ) ≤ (s : ℝ) * ((n : ℝ) - 1) / 2
        · obtain ⟨hm_gt, S, T, hST, _, hcut, hS_lo, _, hT_lo, _⟩ :=
            spectral_balogh_clemen_claim1 G (by omega : 1 ≤ s) hn hlam htri
          have hind_eq : (G.induce (S : Set V)).edgeFinset.card +
              (G.induce (T : Set V)).edgeFinset.card = s :=
            spectral_balogh_clemen_claim2 G hs3 hn htau htri hST hcut hS_lo hT_lo
          have hsplit : G.cutEdgeCount S T + s = G.edgeFinset.card := by
            have h := G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
            omega
          have hcut4_gt : ((n ^ 2 / 4 : ℕ) : ℝ) - 4 * (s : ℝ) < (G.cutEdgeCount S T : ℝ) := by
            have hsplit_r : (G.cutEdgeCount S T : ℝ) + (s : ℝ) = (G.edgeFinset.card : ℝ) := by
              exact_mod_cast hsplit
            linarith
          have hcut4_nat : n ^ 2 / 4 + 1 ≤ G.cutEdgeCount S T + 4 * s :=
            nat_add_one_le_add_of_sub_lt (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut4_gt)
          have hmul_le : S.card * T.card ≤ n ^ 2 / 4 := card_mul_card_le_sq_div_four hST
          have hr_le_nat : S.card * T.card - G.cutEdgeCount S T ≤ 4 * s - 1 := by omega
          have hr_le : ((S.card * T.card - G.cutEdgeCount S T : ℕ) : ℝ) ≤ 4 * (s : ℝ) - 1 := by
            have h1 : ((S.card * T.card - G.cutEdgeCount S T : ℕ) : ℝ) ≤
                ((4 * s - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le_nat
            have h2 : ((4 * s - 1 : ℕ) : ℝ) = 4 * (s : ℝ) - 1 := by
              have : 1 ≤ 4 * s := by omega
              rw [Nat.cast_sub this]
              push_cast
              rfl
            linarith
          have hmul_ge : (n : ℝ) ^ 2 / 4 - 4 * (s : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
            have hlo : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := (sq_div_four_bounds n).1
            have hcut_r : ((n ^ 2 / 4 : ℕ) : ℝ) + 1 ≤ (G.cutEdgeCount S T : ℝ) + 4 * (s : ℝ) := by
              exact_mod_cast hcut4_nat
            have hcut_le : (G.cutEdgeCount S T : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
              exact_mod_cast cutEdgeCount_le_card_mul_card G S T
            linarith
          have hcards := part_cards_of_mul_ge hST (by positivity : (0 : ℝ) ≤ 4 * (s : ℝ)) hmul_ge
          have hsqrt4 : Real.sqrt (4 * (s : ℝ)) = 2 * Real.sqrt (s : ℝ) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [hsqrt4] at hcards
          have hmin_ge : (n : ℝ) / 2 - 2 * Real.sqrt (s : ℝ) ≤ (min S.card T.card : ℝ) :=
            le_min hcards.1 hcards.2.2.1
          have hbip := bipartition_triangleCount_ge G hST
          dsimp only at hbip
          rw [hind_eq] at hbip
          have hsqrt_le : 2 * Real.sqrt (s : ℝ) ≤ (s : ℝ) + 1 := by
            have hsq : (2 * Real.sqrt (s : ℝ)) ^ 2 ≤ ((s : ℝ) + 1) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
              nlinarith [sq_nonneg ((s : ℝ) - 1)]
            exact le_of_sq_le_sq hsq (by positivity)
          have hsr_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
        · push Not at htri
          have hsr : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
          nlinarith

end MainTheorem

/-! ### 4. Non-Vacuity Witnesses on `matchingTuranGraph` -/

section NonVacuity

/-- For `4 * s ≤ n`, the graph `matchingTuranGraph n s` (`Y_{n,2,s}`) contains `s` pairwise
vertex-disjoint triangles `{4*i, 4*i+2, 2*i+1}`, so its triangle covering number is at least
`s`. -/
theorem triangleCoveringNumber_matchingTuranGraph_ge {n s : ℕ} (h : 4 * s ≤ n) :
    s ≤ triangleCoveringNumber (matchingTuranGraph n s) := by
  obtain ⟨C, hC_cov, hC_card⟩ := exists_isTriangleCover_card_eq (matchingTuranGraph n s)
  rw [← hC_card]
  let tri : Fin s → Finset (Fin n) := fun i ↦
    {⟨4 * i.1, by omega⟩, ⟨4 * i.1 + 2, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}
  have htri_mem : ∀ i : Fin s, tri i ∈ (matchingTuranGraph n s).cliqueFinset 3 := by
    intro i
    rw [SimpleGraph.mem_cliqueFinset_iff]
    let a : Fin n := ⟨4 * i.1, by omega⟩
    let b : Fin n := ⟨4 * i.1 + 2, by omega⟩
    let c : Fin n := ⟨2 * i.1 + 1, by omega⟩
    have hab : a ≠ b := fun heq ↦ by have := congrArg Fin.val heq; dsimp [a, b] at this; omega
    have hac : a ≠ c := fun heq ↦ by have := congrArg Fin.val heq; dsimp [a, c] at this; omega
    have hbc : b ≠ c := fun heq ↦ by have := congrArg Fin.val heq; dsimp [b, c] at this; omega
    have hadj_ab : (matchingTuranGraph n s).Adj a b := by
      rw [matchingTuranGraph_adj]
      exact Or.inr ⟨i.1, i.isLt, Or.inl ⟨rfl, rfl⟩⟩
    have hadj_ac : (matchingTuranGraph n s).Adj a c := by
      rw [matchingTuranGraph_adj]
      exact Or.inl (by dsimp [a, c]; omega)
    have hadj_bc : (matchingTuranGraph n s).Adj b c := by
      rw [matchingTuranGraph_adj]
      exact Or.inl (by dsimp [b, c]; omega)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [tri, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hadj_ab
      · exact hadj_ac
      · exact hadj_ab.symm
      · exact absurd rfl hxy
      · exact hadj_bc
      · exact hadj_ac.symm
      · exact hadj_bc.symm
      · exact absurd rfl hxy
    · change ({a, b, c} : Finset (Fin n)).card = 3
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have htri_disj : ∀ i j : Fin s, i ≠ j → Disjoint (tri i) (tri j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    have hval_i : x.1 = 4 * i.1 ∨ x.1 = 4 * i.1 + 2 ∨ x.1 = 2 * i.1 + 1 := by
      rcases hxi with rfl | rfl | rfl <;> simp
    have hval_j : x.1 = 4 * j.1 ∨ x.1 = 4 * j.1 + 2 ∨ x.1 = 2 * j.1 + 1 := by
      rcases hxj with rfl | rfl | rfl <;> simp
    have : i.1 = j.1 := by omega
    exact hij (Fin.ext this)
  have hpick : ∀ i : Fin s, ∃ v : Fin n, v ∈ tri i ∧ v ∈ C := by
    intro i
    obtain ⟨v, hv⟩ := (isTriangleCover_def _ _).mp hC_cov (tri i) (htri_mem i)
    exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
  choose f hf_tri hf_C using hpick
  have hf_inj : Function.Injective f := by
    intro i j heq
    by_contra hij
    exact Finset.disjoint_left.mp (htri_disj i j hij) (hf_tri i) (heq ▸ hf_tri j)
  have hsub : (Finset.univ : Finset (Fin s)).image f ⊆ C := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hf_C i
  calc
    s = (Finset.univ : Finset (Fin s)).card := by simp
    _ = ((Finset.univ : Finset (Fin s)).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ C.card := Finset.card_le_card hsub

/-- Non-vacuity family for `spectral_balogh_clemen`: for every `s` and `n ≥ 28 * s ^ 2`, the graph
`matchingTuranGraph n s` jointly satisfies all hypotheses of `spectral_balogh_clemen`. -/
theorem spectral_balogh_clemen_nonvacuous_matchingTuranGraph {n s : ℕ} (hn : 28 * s ^ 2 ≤ n) :
    28 * s ^ 2 ≤ Fintype.card (Fin n) ∧
    (turanGraph (Fintype.card (Fin n)) 2).adjSpectralRadius ≤
      (matchingTuranGraph n s).adjSpectralRadius ∧
    s ≤ triangleCoveringNumber (matchingTuranGraph n s) := by
  have h4s : 4 * s ≤ n := by nlinarith
  refine ⟨by simpa using hn, ?_, triangleCoveringNumber_matchingTuranGraph_ge h4s⟩
  rw [Fintype.card_fin]
  exact SimpleGraph.adjSpectralRadius_mono (turanGraph_le_matchingTuranGraph n s)

/-- Concrete non-vacuity witness for `spectral_balogh_clemen` at `s = 1, n = 28` using
`matchingTuranGraph 28 1`. -/
theorem spectral_balogh_clemen_nonvacuous_witness :
    28 * 1 ^ 2 ≤ Fintype.card (Fin 28) ∧
    (turanGraph (Fintype.card (Fin 28)) 2).adjSpectralRadius ≤
      (matchingTuranGraph 28 1).adjSpectralRadius ∧
    1 ≤ triangleCoveringNumber (matchingTuranGraph 28 1) :=
  spectral_balogh_clemen_nonvacuous_matchingTuranGraph (n := 28) (s := 1) (by omega)

/-- Concrete non-vacuity witness for `spectral_balogh_clemen_claim1` and
`spectral_balogh_clemen_claim2` at `s = 3, n = 253` using `matchingTuranGraph 253 3`, which also
attains `t(G) = s * (n - 1) / 2`. -/
theorem spectral_balogh_clemen_claims_nonvacuous_witness :
    3 ≤ (3 : ℕ) ∧
    28 * 3 ^ 2 ≤ Fintype.card (Fin 253) ∧
    (turanGraph (Fintype.card (Fin 253)) 2).adjSpectralRadius ≤
      (matchingTuranGraph 253 3).adjSpectralRadius ∧
    3 ≤ triangleCoveringNumber (matchingTuranGraph 253 3) ∧
    ((matchingTuranGraph 253 3).triangleCount : ℝ) ≤
      (3 : ℝ) * ((Fintype.card (Fin 253) : ℝ) - 1) / 2 := by
  obtain ⟨h1, h2, h3⟩ :=
    spectral_balogh_clemen_nonvacuous_matchingTuranGraph (n := 253) (s := 3) (by omega)
  refine ⟨le_rfl, h1, h2, h3, ?_⟩
  rw [triangleCount_matchingTuranGraph (by omega)]
  norm_num

end NonVacuity

end Papers.arxiv_2408_01709
