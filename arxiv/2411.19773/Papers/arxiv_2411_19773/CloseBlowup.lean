module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Allan Lo, Cong Luo,
   Jie Ma, Yi Zhao, "Complete tripartite subgraphs of balanced tripartite graphs with large
   minimum degree", arXiv:2411.19773, https://arxiv.org/abs/2411.19773. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_19773.Defs

import Papers.arxiv_2411_19773.HeavyNeighborhoods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two Almost $C_6$ Blow-Ups Lemma

Formalizes Appendix A's two-blow-up extension claim (`\label{itm:c6close:1'}`–`5`) and Lemma A.4
from Chen, He, Lo, Luo, Ma, and Zhao: if a balanced tripartite graph
$G = G_3(n)$ with $1 < c \le n^{1/6}$, $\delta(G) \ge n + 28 c^2 n^{1/2}$, and
$3 \delta^+(G) + 2 d \ge n + 26 c^{-1} n$ contains two disjoint approximate $C_6$ blow-ups
$W_1, \dots, W_6$ and $X_1, \dots, X_6$ of sizes $\delta^+(G) \pm c^{-1} n$ and $d \pm c^{-1} n$
satisfying the adjacency density conditions of Lemma A.4, then $G$ contains $K_3(2)$, in Lean with
standard axioms.

## Main declarations

- `exists_expanded_c6Blowup`: Appendix A expansion claim (`\label{itm:c6close:1'}`–`5`),
  extending $W_1, \dots, W_6, X_1, \dots, X_6$ to pairwise disjoint sets
  $W_1^*, \dots, W_6^*, X_1^*, \dots, X_6^*$ covering all but at most $24 c^2 n^{1/2}$ vertices.
- `completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups`: Lemma A.4.

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Appendix A, `\label{lma:C_6-close}` (lines 562–578) and Figure 2 (lines 579–675).
- Appendix A, Subsection `Proof of Lemma~\ref{lma:C_6-close}` (lines 985–1052), including Claim
  `\label{itm:c6close:1'}`–`\label{itm:c6close:5}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Parameter Bounds and Bad-Vertex Elimination -/

section Helpers

private theorem mod3_cases_of_ne_two {i j : ZMod 3} (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    j = i - 1 := by
  decide +revert

private theorem zmod3_eq_of_ne_two {r j : ZMod 3} (h1 : r ≠ j - 1) (h2 : r ≠ j + 1) :
    r = j := by
  decide +revert

private theorem zmod3_add_one_add_one (j : ZMod 3) : j + 1 + 1 = j - 1 := by
  decide +revert

private theorem zmod3_sub_one_sub_one (j : ZMod 3) : j - 1 - 1 = j + 1 := by
  decide +revert

private theorem zmod3_sub_one_eq_add_two (r : ZMod 3) : r - 1 = r + 1 + 1 := by
  decide +revert

private theorem zmod6_val_mod3 (j : ZMod 3) :
    modThreeOfSix (j.val : ZMod 6) = j := by
  decide +revert

private theorem zmod6_pair_exhaust_of_mod3 {r : ZMod 3} (k : ZMod 6)
    (hk : modThreeOfSix k = r) :
    k = (r.val : ZMod 6) ∨ k = (r.val : ZMod 6) + 3 := by
  decide +revert

private theorem zmod6_pick_i_le_three (r : ZMod 3) :
    ∃ i : ZMod 6, modThreeOfSix i = r ∧ (i.val = 1 ∨ i.val = 2 ∨ i.val = 3) := by
  decide +revert

private theorem zmod6_ne_add_three (i : ZMod 6) : i ≠ i + 3 := by
  decide +revert

private theorem zmod6_add_three_add_three (i : ZMod 6) : i + 3 + 3 = i := by
  decide +revert

private theorem zmod6_sub_two_eq_add_four (i : ZMod 6) : i - 2 = i + 4 := by
  decide +revert

private theorem zmod6_add_one_add_three (i : ZMod 6) : i + 1 + 3 = i - 2 := by
  decide +revert

private theorem zmod6_add_four_add_one (i : ZMod 6) : i + 4 + 1 = i - 1 := by
  decide +revert

private theorem zmod6_sub_one_add_three (i : ZMod 6) : i - 1 + 3 = i + 2 := by
  decide +revert

private theorem zmod6_add_one_add_one (i : ZMod 6) : i + 1 + 1 = i + 3 - 1 := by
  decide +revert

private theorem zmod6_eq_add_three_of_mod3_eq {i₁ i₂ : ZMod 6} (hne : i₁ ≠ i₂)
    (hm : modThreeOfSix i₁ = modThreeOfSix i₂) : i₂ = i₁ + 3 := by
  decide +revert

private theorem zmod6_not_both_le_three (i : ZMod 6) :
    ¬ ((i.val = 1 ∨ i.val = 2 ∨ i.val = 3) ∧
      ((i + 3).val = 1 ∨ (i + 3).val = 2 ∨ (i + 3).val = 3)) := by
  decide +revert

private theorem zmod6_eq_or_add_three_of_mod3_eq {i k : ZMod 6}
    (hm : modThreeOfSix i = modThreeOfSix k) : i = k ∨ i = k + 3 := by
  decide +revert

private theorem zmod6_ne_mod3_cases {i k : ZMod 6}
    (hm : modThreeOfSix k ≠ modThreeOfSix i) :
    k = i + 1 ∨ k = i - 1 ∨ k = i + 4 ∨ k = i + 2 := by
  decide +revert

private theorem closeBlowup_param_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {c : ℝ} {d : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hc1 : 1 < c) (hcn : c ≤ (n : ℝ) ^ ((1 : ℝ) / 6))
    (hminDeg : (n : ℝ) + 28 * c ^ 2 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ))
    (hd_le : d ≤ minOutDegree G P)
    (hsum : (n : ℝ) + 26 * c⁻¹ * (n : ℝ) ≤ 3 * (minOutDegree G P : ℝ) + 2 * (d : ℝ)) :
    1 ≤ n ∧ 0 < c ∧ (0 : ℝ) < (n : ℝ) ∧
      c ^ 2 * Real.sqrt (n : ℝ) ≤ c⁻¹ * (n : ℝ) ∧
      5 * c⁻¹ * (n : ℝ) ≤ (minOutDegree G P : ℝ) ∧
      c ^ 2 * Real.sqrt (n : ℝ) ≤ ((minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ)) / 4 ∧
      3 * c⁻¹ * (n : ℝ) ≤ (minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ) := by
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hcn
    linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hc_pos : 0 < c := by linarith
  have hc6_le_n : c ^ 6 ≤ (n : ℝ) := by
    have hpow := pow_le_pow_left₀ hc_pos.le hcn 6
    have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnr_pos.le]
      norm_num
    linarith
  have hc3_le_sqrt : c ^ 3 ≤ Real.sqrt (n : ℝ) := by
    have hsq : (c ^ 3) ^ 2 ≤ (n : ℝ) := by linarith [show (c ^ 3) ^ 2 = c ^ 6 by ring]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c ^ 3)]
    exact Real.sqrt_le_sqrt hsq
  have hc2_sqrt_le : c ^ 2 * Real.sqrt (n : ℝ) ≤ c⁻¹ * (n : ℝ) := by
    have hmul : c * (c ^ 2 * Real.sqrt (n : ℝ)) ≤ c * (c⁻¹ * (n : ℝ)) := by
      have h1 : c * (c ^ 2 * Real.sqrt (n : ℝ)) = c ^ 3 * Real.sqrt (n : ℝ) := by ring
      have h2 : c * (c⁻¹ * (n : ℝ)) = (n : ℝ) := by field_simp
      have h3 : c ^ 3 * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc3_le_sqrt (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hnr_pos.le] at h3
      linarith
    exact le_of_mul_le_mul_left hmul hc_pos
  have h28 : 28 * c ^ 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hle : (G.minDegree : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hP.minDegree_le
    linarith
  have hd_real : (d : ℝ) ≤ (minOutDegree G P : ℝ) := Nat.cast_le.mpr hd_le
  have h5_delta : (n : ℝ) + 26 * c⁻¹ * (n : ℝ) ≤ 5 * (minOutDegree G P : ℝ) := by linarith
  have h5_cinv : 5 * c⁻¹ * (n : ℝ) ≤ (minOutDegree G P : ℝ) := by
    have : 0 ≤ (n : ℝ) / 5 + (1 : ℝ) / 5 * c⁻¹ * (n : ℝ) := by positivity
    linarith
  have hquarter : c ^ 2 * Real.sqrt (n : ℝ) ≤ ((minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ)) / 4 := by
    have h1 : (n : ℝ) / 5 ≤ (minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ) := by
      have : 0 ≤ 21 / 5 * c⁻¹ * (n : ℝ) := by positivity
      linarith
    linarith
  have h3_le : 3 * c⁻¹ * (n : ℝ) ≤ (minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ) := by
    have : 0 ≤ c⁻¹ * (n : ℝ) := by positivity
    linarith
  exact ⟨hn_pos, hc_pos, hnr_pos, hc2_sqrt_le, h5_cinv, hquarter, h3_le⟩

private theorem card_bad_pair_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {c : ℝ}
    (hfree : (completeEquipartiteGraph 3 2).Free G) (hn : 1 ≤ n)
    (hP : IsBalancedTripartiteWith G P n) (hc1 : 1 < c)
    (hcle : c ^ 2 * Real.sqrt (n : ℝ) ≤ c⁻¹ * (n : ℝ))
    {i : ZMod 3} {A B : Finset V} (hA : A ⊆ P i) (hB : B ⊆ P (i + 1))
    (hAB : ∀ a ∈ A, (#B : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G a B : ℝ))
    {Y : Finset V}
    (hY : ∀ v ∈ Y, 3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G v A : ℝ) ∧
      3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G v B : ℝ)) :
    (#Y : ℝ) < c ^ 2 * Real.sqrt (n : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h3_pos : 0 < 3 * c⁻¹ * (n : ℝ) := by positivity
  have hY_sub : Y ⊆ P (i - 1) := fun v hv ↦ by
    obtain ⟨hvA, hvB⟩ := hY v hv
    have hposA : 0 < degreeIn G v A := by
      exact_mod_cast (by linarith : (0 : ℝ) < (degreeIn G v A : ℝ))
    have hposB : 0 < degreeIn G v B := by
      exact_mod_cast (by linarith : (0 : ℝ) < (degreeIn G v B : ℝ))
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hposA
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hposB
    rw [Finset.mem_inter, G.mem_neighborFinset] at ha hb
    obtain ⟨j, hj⟩ := hP.1.exists_mem v
    have hne1 : j ≠ i := fun heq ↦ hP.1.not_adj_of_mem (heq ▸ hj) (hA ha.2) ha.1
    have hne2 : j ≠ i + 1 := fun heq ↦ hP.1.not_adj_of_mem (heq ▸ hj) (hB hb.2) hb.1
    exact (mod3_cases_of_ne_two hne1 hne2) ▸ hj
  have hD : ∀ v ∈ Y, c ^ 2 * Real.sqrt (n : ℝ) ≤
      (#(heavyOutNeighbors G P n (2 / c) v) : ℝ) := fun v hv ↦ by
    have hvP : v ∈ P (i - 1) := hY_sub hv
    obtain ⟨hvA, hvB⟩ := hY v hv
    have hsub : G.neighborFinset v ∩ A ⊆ heavyOutNeighbors G P n (2 / c) v := fun a ha ↦ by
      rw [Finset.mem_inter, G.mem_neighborFinset] at ha
      have haP : a ∈ P i := hA ha.2
      have haP' : a ∈ P ((i - 1) + 1) := by simpa [sub_add_cancel] using haP
      have ha_out : a ∈ outNeighbors G P v := by
        rw [mem_outNeighbors_of_mem hP.1 hvP, sub_add_cancel]
        exact ⟨ha.1, haP⟩
      rw [mem_heavyOutNeighbors_iff]
      refine ⟨ha_out, ?_⟩
      have htri_eq := hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hvP haP' ha.1
      have hinter_sub : (G.neighborFinset v ∩ B) ∩ (G.neighborFinset a ∩ B) ⊆
          inNeighbors G P v ∩ outNeighbors G P a := fun z hz ↦ by
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter,
          G.mem_neighborFinset, G.mem_neighborFinset] at hz
        rw [Finset.mem_inter, mem_inNeighbors_of_mem hP.1 hvP, mem_outNeighbors_of_mem hP.1 haP,
          zmod3_sub_one_sub_one i]
        exact ⟨⟨hz.1.1, hB hz.1.2⟩, ⟨hz.2.1, hB hz.2.2⟩⟩
      have hunion : (G.neighborFinset v ∩ B) ∪ (G.neighborFinset a ∩ B) ⊆ B :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hcard_un := Finset.card_union_add_card_inter
        (G.neighborFinset v ∩ B) (G.neighborFinset a ∩ B)
      have hcard_B := Finset.card_le_card hunion
      have hcard_I := Finset.card_le_card hinter_sub
      rw [← degreeIn_def, ← degreeIn_def] at hcard_un
      have htri_real : (#(G.neighborFinset v ∩ B) : ℝ) + (#(G.neighborFinset a ∩ B) : ℝ) ≤
          (#B : ℝ) + (edgeTriangleCount G v a : ℝ) := by
        exact_mod_cast (by omega : degreeIn G v B + degreeIn G a B ≤ #B + edgeTriangleCount G v a)
      rw [← degreeIn_def, ← degreeIn_def] at htri_real
      have haB := hAB a ha.2
      have h2c : (2 / c) * (n : ℝ) = 2 * c⁻¹ * (n : ℝ) := by ring
      linarith
    have hcard_le : (degreeIn G v A : ℝ) ≤ (#(heavyOutNeighbors G P n (2 / c) v) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq' (degreeIn_def G v A).symm
    linarith
  exact card_heavyOutNeighbors_subset_lt_of_free hfree hn hP hc1 hY_sub hD

private theorem card_sdiff_union_four {V : Type*} [DecidableEq V]
    {P W1 W2 X1 X2 : Finset V} (h1 : W1 ⊆ P) (h2 : W2 ⊆ P) (h3 : X1 ⊆ P) (h4 : X2 ⊆ P)
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 X1) (h14 : Disjoint W1 X2)
    (h23 : Disjoint W2 X1) (h24 : Disjoint W2 X2) (h34 : Disjoint X1 X2) :
    #(P \ (W1 ∪ W2 ∪ X1 ∪ X2)) + #W1 + #W2 + #X1 + #X2 = #P := by
  have hun : W1 ∪ W2 ∪ X1 ∪ X2 ⊆ P :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset h1 h2) h3) h4
  have hsub := Finset.card_sdiff_add_card_eq_card hun
  have hd3 : Disjoint (W1 ∪ W2 ∪ X1) X2 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
  have hd2 : Disjoint (W1 ∪ W2) X1 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint h12] at hsub
  omega

private theorem degreeIn_sum_five_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {P W1 W2 X1 X2 R : Finset V}
    (hP : P = W1 ∪ W2 ∪ X1 ∪ X2 ∪ R)
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 X1) (h14 : Disjoint W1 X2) (h15 : Disjoint W1 R)
    (h23 : Disjoint W2 X1) (h24 : Disjoint W2 X2) (h25 : Disjoint W2 R)
    (h34 : Disjoint X1 X2) (h35 : Disjoint X1 R) (h45 : Disjoint X2 R) :
    degreeIn G v P = degreeIn G v W1 + degreeIn G v W2 + degreeIn G v X1 +
      degreeIn G v X2 + degreeIn G v R := by
  rw [hP]
  have hd4 : Disjoint (W1 ∪ W2 ∪ X1 ∪ X2) R :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨h15, h25⟩, h35⟩, h45⟩
  have hd3 : Disjoint (W1 ∪ W2 ∪ X1) X2 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
  have hd2 : Disjoint (W1 ∪ W2) X1 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  rw [degreeIn_union_disjoint G v hd4, degreeIn_union_disjoint G v hd3,
    degreeIn_union_disjoint G v hd2, degreeIn_union_disjoint G v h12]

private theorem sum_four_W_lt {a1 a2 a3 a4 u b : ℝ}
    (h1 : a1 ≤ u) (h2 : a2 ≤ u) (h3 : a3 ≤ u) (h4 : a4 ≤ u)
    (hAtMostOne : (b ≤ a1 → ¬ b ≤ a2 ∧ ¬ b ≤ a3 ∧ ¬ b ≤ a4) ∧
      (b ≤ a2 → ¬ b ≤ a3 ∧ ¬ b ≤ a4) ∧ (b ≤ a3 → ¬ b ≤ a4)) :
    a1 + a2 + a3 + a4 < u + 3 * b := by
  by_cases c1 : b ≤ a1
  · have ⟨h12, h13, h14⟩ := hAtMostOne.1 c1
    linarith [lt_of_not_ge h12, lt_of_not_ge h13, lt_of_not_ge h14]
  · by_cases c2 : b ≤ a2
    · have ⟨h23, h24⟩ := hAtMostOne.2.1 c2
      linarith [lt_of_not_ge c1, lt_of_not_ge h23, lt_of_not_ge h24]
    · by_cases c3 : b ≤ a3
      · have h34 := hAtMostOne.2.2 c3
        linarith [lt_of_not_ge c1, lt_of_not_ge c2, lt_of_not_ge h34]
      · linarith [lt_of_not_ge c1, lt_of_not_ge c2, lt_of_not_ge c3]

private theorem sum_four_X_le {x1 x2 x3 x4 u b : ℝ}
    (h1 : x1 ≤ u) (h2 : x2 ≤ u) (h3 : x3 ≤ u) (h4 : x4 ≤ u)
    (h12 : ¬ (b ≤ x1 ∧ b ≤ x2)) (h34 : ¬ (b ≤ x3 ∧ b ≤ x4)) :
    x1 + x2 + x3 + x4 ≤ 2 * u + 2 * b := by
  have hA : x1 + x2 ≤ u + b := by
    by_cases c1 : b ≤ x1
    · have h2' : x2 < b := lt_of_not_ge (fun c2 ↦ h12 ⟨c1, c2⟩); linarith
    · have h1' : x1 < b := lt_of_not_ge c1; linarith
  have hB : x3 + x4 ≤ u + b := by
    by_cases c3 : b ≤ x3
    · have h4' : x4 < b := lt_of_not_ge (fun c4 ↦ h34 ⟨c3, c4⟩); linarith
    · have h3' : x3 < b := lt_of_not_ge c3; linarith
  linarith

private theorem sum_four_ge_of_total {a1 a2 a3 a4 t : ℝ} (h : 4 * t ≤ a1 + a2 + a3 + a4) :
    t ≤ a1 ∨ t ≤ a2 ∨ t ≤ a3 ∨ t ≤ a4 := by
  by_contra hno
  push Not at hno
  linarith

private theorem pigeonhole_four_subsets {V : Type*}
    {S : Finset V} {P1 P2 P3 P4 : V → Prop}
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] [DecidablePred P4]
    (hcov : ∀ v ∈ S, P1 v ∨ P2 v ∨ P3 v ∨ P4 v) :
    (#S : ℝ) / 4 ≤ (#(S.filter P1) : ℝ) ∨ (#S : ℝ) / 4 ≤ (#(S.filter P2) : ℝ) ∨
      (#S : ℝ) / 4 ≤ (#(S.filter P3) : ℝ) ∨ (#S : ℝ) / 4 ≤ (#(S.filter P4) : ℝ) := by
  classical
  have hun : S ⊆ S.filter P1 ∪ S.filter P2 ∪ S.filter P3 ∪ S.filter P4 := fun v hv ↦ by
    rcases hcov v hv with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)
  have hle : #S ≤ #(S.filter P1) + #(S.filter P2) + #(S.filter P3) + #(S.filter P4) :=
    (Finset.card_le_card hun).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hreal : (#S : ℝ) ≤ (#(S.filter P1) : ℝ) + (#(S.filter P2) : ℝ) +
      (#(S.filter P3) : ℝ) + (#(S.filter P4) : ℝ) := by exact_mod_cast hle
  by_contra hno
  push Not at hno
  linarith

end Helpers

/-! ### 2. Expansion Claim (`\label{itm:c6close:1'}`–`5`) -/

section ExpansionClaim

/-- Appendix A expansion claim (`\label{itm:c6close:1'}`–`5`) in the proof of Lemma A.4:
assuming `(completeEquipartiteGraph 3 2).Free G` alongside the hypotheses of Lemma A.4, the
disjoint blow-up families `W, X : ZMod 6 → Finset V` extend to pairwise disjoint families
`W', X' : ZMod 6 → Finset V` satisfying `W i ⊆ W' i ⊆ P (modThreeOfSix i)`,
`X i ⊆ X' i ⊆ P (modThreeOfSix i)`, the `3 * c⁻¹ * n` relative-degree bounds into `W`, and
`#(Finset.univ \ (biUnion W' ∪ biUnion X')) ≤ 24 * c ^ 2 * √n`. -/
theorem exists_expanded_c6Blowup {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    {n : ℕ} {c : ℝ} {d : ℕ}
    (hfree : (completeEquipartiteGraph 3 2).Free G)
    (hP : IsBalancedTripartiteWith G P n) (hc1 : 1 < c)
    (hcn : c ≤ (n : ℝ) ^ ((1 : ℝ) / 6))
    (hminDeg : (n : ℝ) + 28 * c ^ 2 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ))
    (hd_le : d ≤ minOutDegree G P)
    (hsum : (n : ℝ) + 26 * c⁻¹ * (n : ℝ) ≤ 3 * (minOutDegree G P : ℝ) + 2 * (d : ℝ))
    {W X : ZMod 6 → Finset V}
    (hW_sub : ∀ i : ZMod 6, W i ⊆ P (modThreeOfSix i))
    (hX_sub : ∀ i : ZMod 6, X i ⊆ P (modThreeOfSix i))
    (hdisj_W : (Set.univ : Set (ZMod 6)).PairwiseDisjoint W)
    (hdisj_X : (Set.univ : Set (ZMod 6)).PairwiseDisjoint X)
    (hdisj_WX : ∀ i k : ZMod 6, Disjoint (W i) (X k))
    (hW_card : ∀ i : ZMod 6, (minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(W i) : ℝ) ∧
      (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ))
    (hX_card : ∀ i : ZMod 6, (d : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(X i) : ℝ) ∧
      (#(X i) : ℝ) ≤ (d : ℝ) + c⁻¹ * (n : ℝ))
    (hW_deg : ∀ i : ZMod 6, ∀ w ∈ W i,
      ((#(W (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
      ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
      ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 1)) : ℝ)) ∧
      ((#(X (i - 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 4)) : ℝ)))
    (hX_deg : ∀ i : ZMod 6, ∀ x ∈ X i,
      ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i - 1)) : ℝ)) ∧
      ((#(X (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i + 1)) : ℝ)) ∧
      ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 1)) : ℝ)) ∧
      ((#(W (i + 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 4)) : ℝ))) :
    ∃ (W' X' : ZMod 6 → Finset V),
      (Set.univ : Set (ZMod 6)).PairwiseDisjoint W' ∧
      (Set.univ : Set (ZMod 6)).PairwiseDisjoint X' ∧
      (∀ i k : ZMod 6, Disjoint (W' i) (X' k)) ∧
      (∀ i : ZMod 6, W i ⊆ W' i ∧ W' i ⊆ P (modThreeOfSix i) ∧
        X i ⊆ X' i ∧ X' i ⊆ P (modThreeOfSix i)) ∧
      (∀ i : ZMod 6, ∀ v ∈ W' i,
        3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G v (W (i + 1)) : ℝ) ∧
        3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G v (W (i - 1)) : ℝ)) ∧
      (∀ i : ZMod 6, ∀ v ∈ X' i,
        3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G v (W (i + 1)) : ℝ) ∧
        3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G v (W (i - 2)) : ℝ)) ∧
      (#(Finset.univ \ (Finset.univ.biUnion W' ∪ Finset.univ.biUnion X')) : ℝ) ≤
        24 * c ^ 2 * Real.sqrt (n : ℝ) := by
  classical
  obtain ⟨hn, hc_pos, hnr_pos, hc2_le, h5_cinv, -, h3_le⟩ :=
    closeBlowup_param_bounds hP hc1 hcn hminDeg hd_le hsum
  let thresh : ℝ := 3 * c⁻¹ * (n : ℝ)
  have hthresh_pos : 0 < thresh := by positivity
  let Rall : Finset V := Finset.univ \ (Finset.univ.biUnion W ∪ Finset.univ.biUnion X)
  let pairA : ZMod 6 → Fin 4 → Finset V := fun i t ↦ match t with
    | 0 => W i | 1 => X i | 2 => X i | 3 => X i
  let pairB : ZMod 6 → Fin 4 → Finset V := fun i t ↦ match t with
    | 0 => W (i + 1) | 1 => X (i + 1) | 2 => W (i - 2) | 3 => W (i + 1)
  have hpair_lt : ∀ (i : ZMod 6) (t : Fin 4),
      (#(Rall.filter fun v ↦ thresh ≤ (degreeIn G v (pairA i t) : ℝ) ∧
        thresh ≤ (degreeIn G v (pairB i t) : ℝ)) : ℝ) < c ^ 2 * Real.sqrt (n : ℝ) := by
    intro i t
    fin_cases t
    · refine card_bad_pair_lt hfree hn hP hc1 hc2_le (hW_sub i)
        (by simpa [modThreeOfSix_add_one] using hW_sub (i + 1))
        (fun a ha ↦ (hW_deg i a ha).2.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    · refine card_bad_pair_lt hfree hn hP hc1 hc2_le (hX_sub i)
        (by simpa [modThreeOfSix_add_one] using hX_sub (i + 1))
        (fun a ha ↦ (hX_deg i a ha).2.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    · refine card_bad_pair_lt hfree hn hP hc1 hc2_le (hX_sub i)
        (by simpa [modThreeOfSix_sub_two] using hW_sub (i - 2)) ?_
        (fun v hv ↦ (Finset.mem_filter.mp hv).2)
      intro a ha; have h4 := (hX_deg i a ha).2.2.2
      change (#(W (i - 2)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G a (W (i - 2)) : ℝ)
      rwa [zmod6_sub_two_eq_add_four i]
    · refine card_bad_pair_lt hfree hn hP hc1 hc2_le (hX_sub i)
        (by simpa [modThreeOfSix_add_one] using hW_sub (i + 1))
        (fun a ha ↦ (hX_deg i a ha).2.2.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
  let badSet : ZMod 6 × Fin 4 → Finset V := fun p ↦
    Rall.filter fun v ↦ thresh ≤ (degreeIn G v (pairA p.1 p.2) : ℝ) ∧
      thresh ≤ (degreeIn G v (pairB p.1 p.2) : ℝ)
  let badAll : Finset V := Finset.univ.biUnion badSet
  let R' : Finset V := Rall \ badAll
  have hbadAll_card : (#badAll : ℝ) ≤ 24 * c ^ 2 * Real.sqrt (n : ℝ) := by
    have hnat : #badAll ≤ ∑ p : ZMod 6 × Fin 4, #(badSet p) := Finset.card_biUnion_le
    have hreal : (#badAll : ℝ) ≤ ∑ p : ZMod 6 × Fin 4, (#(badSet p) : ℝ) := by
      exact_mod_cast hnat
    have hsum_le : ∑ p : ZMod 6 × Fin 4, (#(badSet p) : ℝ) ≤
        ∑ _p : ZMod 6 × Fin 4, c ^ 2 * Real.sqrt (n : ℝ) :=
      Finset.sum_le_sum fun p _ ↦ (hpair_lt p.1 p.2).le
    have hcard_prod : Fintype.card (ZMod 6 × Fin 4) = 24 := by decide
    rw [Finset.sum_const, Finset.card_univ, hcard_prod, nsmul_eq_mul] at hsum_le
    push_cast at hsum_le
    linarith
  have hgood_avoid : ∀ {v : V}, v ∈ R' → ∀ (i : ZMod 6) (t : Fin 4),
      ¬ (thresh ≤ (degreeIn G v (pairA i t) : ℝ) ∧
        thresh ≤ (degreeIn G v (pairB i t) : ℝ)) := by
    intro v hv i t hboth
    rw [Finset.mem_sdiff] at hv
    exact hv.2 (Finset.mem_biUnion.mpr ⟨(i, t), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hv.1, hboth⟩⟩)
  have hgood_W : ∀ {v : V}, v ∈ R' → ∀ i : ZMod 6,
      ¬ (thresh ≤ (degreeIn G v (W i) : ℝ) ∧ thresh ≤ (degreeIn G v (W (i + 1)) : ℝ)) :=
    fun hv i ↦ hgood_avoid hv i 0
  have hgood_X : ∀ {v : V}, v ∈ R' → ∀ i : ZMod 6,
      ¬ (thresh ≤ (degreeIn G v (X i) : ℝ) ∧ thresh ≤ (degreeIn G v (X (i + 1)) : ℝ)) :=
    fun hv i ↦ hgood_avoid hv i 1
  have hgood_XW2 : ∀ {v : V}, v ∈ R' → ∀ i : ZMod 6,
      ¬ (thresh ≤ (degreeIn G v (X i) : ℝ) ∧ thresh ≤ (degreeIn G v (W (i - 2)) : ℝ)) :=
    fun hv i ↦ hgood_avoid hv i 2
  have hgood_XW1 : ∀ {v : V}, v ∈ R' → ∀ i : ZMod 6,
      ¬ (thresh ≤ (degreeIn G v (X i) : ℝ) ∧ thresh ≤ (degreeIn G v (W (i + 1)) : ℝ)) :=
    fun hv i ↦ hgood_avoid hv i 3
  have hP_decomp : ∀ j : ZMod 3,
      let m : ZMod 6 := (j.val : ZMod 6)
      P j = W m ∪ W (m + 3) ∪ X m ∪ X (m + 3) ∪ (P j ∩ Rall) ∧
      Disjoint (W m) (W (m + 3)) ∧ Disjoint (W m) (X m) ∧ Disjoint (W m) (X (m + 3)) ∧
      Disjoint (W m) (P j ∩ Rall) ∧ Disjoint (W (m + 3)) (X m) ∧
      Disjoint (W (m + 3)) (X (m + 3)) ∧ Disjoint (W (m + 3)) (P j ∩ Rall) ∧
      Disjoint (X m) (X (m + 3)) ∧ Disjoint (X m) (P j ∩ Rall) ∧
      Disjoint (X (m + 3)) (P j ∩ Rall) := fun j ↦ by
    let m : ZMod 6 := (j.val : ZMod 6)
    have hm_mod : modThreeOfSix m = j := zmod6_val_mod3 j
    have hm3_mod : modThreeOfSix (m + 3) = j := by rw [modThreeOfSix_add_three, hm_mod]
    have hdisj_R : ∀ S : Finset V,
        S ⊆ Finset.univ.biUnion W ∪ Finset.univ.biUnion X → Disjoint S (P j ∩ Rall) :=
      fun S hS ↦ Finset.disjoint_left.mpr fun u hu hPR ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hPR).2).2 (hS hu)
    have hSWm : W m ⊆ Finset.univ.biUnion W ∪ Finset.univ.biUnion X :=
      fun _ h ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
    have hSWm3 : W (m + 3) ⊆ Finset.univ.biUnion W ∪ Finset.univ.biUnion X :=
      fun _ h ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m + 3, Finset.mem_univ _, h⟩)
    have hSXm : X m ⊆ Finset.univ.biUnion W ∪ Finset.univ.biUnion X :=
      fun _ h ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
    have hSXm3 : X (m + 3) ⊆ Finset.univ.biUnion W ∪ Finset.univ.biUnion X :=
      fun _ h ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m + 3, Finset.mem_univ _, h⟩)
    refine ⟨?_, hdisj_W (Set.mem_univ m) (Set.mem_univ (m + 3)) (zmod6_ne_add_three m),
      hdisj_WX m m, hdisj_WX m (m + 3), hdisj_R _ hSWm,
      hdisj_WX (m + 3) m, hdisj_WX (m + 3) (m + 3), hdisj_R _ hSWm3,
      hdisj_X (Set.mem_univ m) (Set.mem_univ (m + 3)) (zmod6_ne_add_three m),
      hdisj_R _ hSXm, hdisj_R _ hSXm3⟩
    ext v; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      by_cases hW : ∃ k : ZMod 6, v ∈ W k
      · obtain ⟨k, hk⟩ := hW
        have hmod : modThreeOfSix k = j := hP.1.eq_of_mem_of_mem (hW_sub k hk) hv
        rcases zmod6_pair_exhaust_of_mod3 k hmod with rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl hk)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hk)))
      · by_cases hX : ∃ k : ZMod 6, v ∈ X k
        · obtain ⟨k, hk⟩ := hX
          have hmod : modThreeOfSix k = j := hP.1.eq_of_mem_of_mem (hX_sub k hk) hv
          rcases zmod6_pair_exhaust_of_mod3 k hmod with rfl | rfl
          · exact Or.inl (Or.inl (Or.inr hk))
          · exact Or.inl (Or.inr hk)
        · refine Or.inr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hU ↦ ?_⟩⟩
          rcases Finset.mem_union.mp hU with hU | hU
          · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hU; exact hW ⟨k, hk⟩
          · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hU; exact hX ⟨k, hk⟩
    · rintro ((((h | h) | h) | h) | ⟨h, -⟩)
      · exact hm_mod ▸ hW_sub m h
      · exact hm3_mod ▸ hW_sub (m + 3) h
      · exact hm_mod ▸ hX_sub m h
      · exact hm3_mod ▸ hX_sub (m + 3) h
      · exact h
  have hR_card : ∀ j : ZMod 3, (#(P j ∩ Rall) : ℝ) ≤
      (n : ℝ) - 2 * (minOutDegree G P : ℝ) - 2 * (d : ℝ) + 4 * c⁻¹ * (n : ℝ) := fun j ↦ by
    let m : ZMod 6 := (j.val : ZMod 6)
    have hm_mod : modThreeOfSix m = j := zmod6_val_mod3 j
    have hm3_mod : modThreeOfSix (m + 3) = j := by rw [modThreeOfSix_add_three, hm_mod]
    have hPR_sub : P j ∩ Rall ⊆ P j \ (W m ∪ W (m + 3) ∪ X m ∪ X (m + 3)) := fun v hv ↦ by
      rw [Finset.mem_inter, Finset.mem_sdiff] at hv
      refine Finset.mem_sdiff.mpr ⟨hv.1, fun hU ↦ hv.2.2 ?_⟩
      simp only [Finset.mem_union] at hU
      rcases hU with ((h | h) | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m + 3, Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m + 3, Finset.mem_univ _, h⟩)
    obtain ⟨-, d1, d2, d3, -, d5, d6, -, d8, -⟩ := hP_decomp j
    have hW_m : W m ⊆ P j := hm_mod ▸ hW_sub m
    have hW_m3 : W (m + 3) ⊆ P j := hm3_mod ▸ hW_sub (m + 3)
    have hX_m : X m ⊆ P j := hm_mod ▸ hX_sub m
    have hX_m3 : X (m + 3) ⊆ P j := hm3_mod ▸ hX_sub (m + 3)
    have hsum_P := card_sdiff_union_four hW_m hW_m3 hX_m hX_m3 d1 d2 d3 d5 d6 d8
    rw [hP.2 j] at hsum_P
    have hle_nat : #(P j ∩ Rall) + #(W m) + #(W (m + 3)) + #(X m) + #(X (m + 3)) ≤ n := by
      have hcard_le := Finset.card_le_card hPR_sub
      dsimp only [m] at hsum_P hcard_le ⊢
      omega
    have hle_real : (#(P j ∩ Rall) : ℝ) + (#(W m) : ℝ) + (#(W (m + 3)) : ℝ) +
        (#(X m) : ℝ) + (#(X (m + 3)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
    linarith [(hW_card m).1, (hW_card (m + 3)).1, (hX_card m).1, (hX_card (m + 3)).1]
  have hnot_mem_sub_one : ∀ {v : V}, v ∈ R' → ∀ (j : ZMod 3) (k : ZMod 6),
      modThreeOfSix k = j + 1 →
      thresh ≤ (degreeIn G v (W k) : ℝ) → thresh ≤ (degreeIn G v (W (k + 3)) : ℝ) →
      v ∉ P (j - 1) := by
    intro v hv j k hk_mod hk1 hk2 hvP
    let a : ZMod 6 := k - 1
    let m : ZMod 6 := (j.val : ZMod 6)
    have ha_mod : modThreeOfSix a = j := by
      dsimp only [a]; rw [modThreeOfSix_sub_one, hk_mod, add_sub_cancel_right]
    have ha_cases := zmod6_pair_exhaust_of_mod3 a ha_mod
    have hfour : ¬ thresh ≤ (degreeIn G v (W a) : ℝ) ∧
        ¬ thresh ≤ (degreeIn G v (W (a + 3)) : ℝ) ∧
        ¬ thresh ≤ (degreeIn G v (X a) : ℝ) ∧
        ¬ thresh ≤ (degreeIn G v (X (a + 3)) : ℝ) := by
      have ha1 : a + 1 = k := sub_add_cancel k 1
      have ha4 : (a + 3) + 1 = k + 3 := by dsimp only [a]; ring
      have ha2' : (a + 3) - 2 = k := by dsimp only [a]; ring
      refine ⟨fun h ↦ hgood_W hv a ⟨h, ha1 ▸ hk1⟩,
        fun h ↦ hgood_W hv (a + 3) ⟨h, ha4 ▸ hk2⟩,
        fun h ↦ hgood_XW1 hv a ⟨h, ha1 ▸ hk1⟩,
        fun h ↦ hgood_XW2 hv (a + 3) ⟨h, ha2' ▸ hk1⟩⟩
    obtain ⟨hPd, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hP_decomp j
    have hdeg_split := degreeIn_sum_five_parts G v hPd d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
    have hW_eq : degreeIn G v (W m) + degreeIn G v (W (m + 3)) =
        degreeIn G v (W a) + degreeIn G v (W (a + 3)) := by
      rcases ha_cases with h | h
      · rw [h]
      · rw [h, zmod6_add_three_add_three m, add_comm]
    have hX_eq : degreeIn G v (X m) + degreeIn G v (X (m + 3)) =
        degreeIn G v (X a) + degreeIn G v (X (a + 3)) := by
      rcases ha_cases with h | h
      · rw [h]
      · rw [h, zmod6_add_three_add_three m, add_comm]
    have hout_eq : outDegree G P v = degreeIn G v (P j) := by
      rw [outDegree_of_mem hP.1 hvP, show (j - 1 : ZMod 3) + 1 = j from sub_add_cancel j 1]
    have hout_min : (minOutDegree G P : ℝ) ≤ (degreeIn G v (P j) : ℝ) := by
      exact_mod_cast hout_eq ▸ minOutDegree_le_outDegree G P v
    have hdeg_nat : degreeIn G v (P j) = degreeIn G v (W a) +
        degreeIn G v (W (a + 3)) + degreeIn G v (X a) +
        degreeIn G v (X (a + 3)) + degreeIn G v (P j ∩ Rall) := by
      dsimp only [m] at hdeg_split hW_eq hX_eq
      omega
    have hdeg_real : (degreeIn G v (P j) : ℝ) = (degreeIn G v (W a) : ℝ) +
        (degreeIn G v (W (a + 3)) : ℝ) + (degreeIn G v (X a) : ℝ) +
        (degreeIn G v (X (a + 3)) : ℝ) + (degreeIn G v (P j ∩ Rall) : ℝ) := by
      exact_mod_cast hdeg_nat
    have hR_le : (degreeIn G v (P j ∩ Rall) : ℝ) ≤ (#(P j ∩ Rall) : ℝ) :=
      Nat.cast_le.mpr (degreeIn_le_card G v _)
    have hR_j := hR_card j
    linarith [lt_of_not_ge hfour.1, lt_of_not_ge hfour.2.1,
      lt_of_not_ge hfour.2.2.1, lt_of_not_ge hfour.2.2.2]
  let W' : ZMod 6 → Finset V := fun i ↦
    W i ∪ R'.filter fun v ↦ thresh ≤ (degreeIn G v (W (i - 1)) : ℝ) ∧
      thresh ≤ (degreeIn G v (W (i + 1)) : ℝ)
  let X' : ZMod 6 → Finset V := fun i ↦
    if i.val = 1 ∨ i.val = 2 ∨ i.val = 3 then
      X i ∪ R'.filter fun v ↦ thresh ≤ (degreeIn G v (W (i + 1)) : ℝ) ∧
        thresh ≤ (degreeIn G v (W (i - 2)) : ℝ)
    else X i
  have hmem_deg_pos : ∀ {v : V} {k : ZMod 6}, thresh ≤ (degreeIn G v (W k) : ℝ) →
      v ∉ P (modThreeOfSix k) := fun {v k} hk hvP ↦ by
    have hpos : 0 < degreeIn G v (W k) := by exact_mod_cast hthresh_pos.trans_le hk
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter, G.mem_neighborFinset] at hw
    exact hP.1.not_adj_of_mem hvP (hW_sub k hw.2) hw.1
  have hW'_sub : ∀ i : ZMod 6, W i ⊆ W' i ∧ W' i ⊆ P (modThreeOfSix i) := fun i ↦ by
    refine ⟨Finset.subset_union_left, Finset.union_subset (hW_sub i) fun v hv ↦ ?_⟩
    obtain ⟨-, hm, hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, hr⟩ := hP.1.exists_mem v
    have hnot1 : v ∉ P (modThreeOfSix i - 1) := by
      simpa [modThreeOfSix_sub_one] using hmem_deg_pos hm
    have hnot2 : v ∉ P (modThreeOfSix i + 1) := by
      simpa [modThreeOfSix_add_one] using hmem_deg_pos hp
    have hne1 : r ≠ modThreeOfSix i - 1 := fun heq ↦ hnot1 (heq ▸ hr)
    have hne2 : r ≠ modThreeOfSix i + 1 := fun heq ↦ hnot2 (heq ▸ hr)
    have hr_eq : r = modThreeOfSix i := zmod3_eq_of_ne_two hne1 hne2
    exact hr_eq ▸ hr
  have hX'_sub : ∀ i : ZMod 6, X i ⊆ X' i ∧ X' i ⊆ P (modThreeOfSix i) := fun i ↦ by
    dsimp only [X']
    split_ifs with hi
    · refine ⟨Finset.subset_union_left, Finset.union_subset (hX_sub i) fun v hv ↦ ?_⟩
      obtain ⟨hvR, hp, hm2⟩ := Finset.mem_filter.mp hv
      obtain ⟨r, hr⟩ := hP.1.exists_mem v
      have hnot1 : v ∉ P (modThreeOfSix i + 1) := by
        simpa [modThreeOfSix_add_one] using hmem_deg_pos hp
      have hne1 : r ≠ modThreeOfSix i + 1 := fun heq ↦ hnot1 (heq ▸ hr)
      have hnot_sub1 := hnot_mem_sub_one hvR (modThreeOfSix i) (i + 1)
        (modThreeOfSix_add_one i) hp (by rwa [zmod6_add_one_add_three i])
      have hne2 : r ≠ modThreeOfSix i - 1 := fun heq ↦ hnot_sub1 (heq ▸ hr)
      have hr_eq : r = modThreeOfSix i := zmod3_eq_of_ne_two hne2 hne1
      exact hr_eq ▸ hr
    · exact ⟨Subset.rfl, hX_sub i⟩
  have hR'_disj_WX : ∀ (v : V) (k : ZMod 6), v ∈ R' → v ∉ W k ∧ v ∉ X k := fun v k hv ↦ by
    have hvR := (Finset.mem_sdiff.mp hv).1
    rw [Finset.mem_sdiff] at hvR
    exact ⟨fun hw ↦ hvR.2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
      hw⟩)), fun hx ↦ hvR.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, hx⟩))⟩
  have hW'_disj : (Set.univ : Set (ZMod 6)).PairwiseDisjoint W' := fun i₁ _ i₂ _ hne ↦ by
    by_cases hm : modThreeOfSix i₁ = modThreeOfSix i₂
    · have hi2 : i₂ = i₁ + 3 := zmod6_eq_add_three_of_mod3_eq hne hm
      subst hi2
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases Finset.mem_union.mp hv1 with h1 | h1 <;> rcases Finset.mem_union.mp hv2 with h2 | h2
      · exact Finset.disjoint_left.mp (hdisj_W (Set.mem_univ i₁) (Set.mem_univ (i₁ + 3))
          (zmod6_ne_add_three i₁)) h1 h2
      · exact (hR'_disj_WX v i₁ (Finset.mem_filter.mp h2).1).1 h1
      · exact (hR'_disj_WX v (i₁ + 3) (Finset.mem_filter.mp h1).1).1 h2
      · obtain ⟨hvR, -, hp1⟩ := Finset.mem_filter.mp h1
        obtain ⟨-, hm2, -⟩ := Finset.mem_filter.mp h2
        exact hgood_W hvR (i₁ + 1) ⟨hp1, by rwa [zmod6_add_one_add_one i₁]⟩
    · exact (hP.1.disjoint hm).mono (hW'_sub i₁).2 (hW'_sub i₂).2
  have hX'_disj : (Set.univ : Set (ZMod 6)).PairwiseDisjoint X' := fun i₁ _ i₂ _ hne ↦ by
    by_cases hm : modThreeOfSix i₁ = modThreeOfSix i₂
    · have hi2 : i₂ = i₁ + 3 := zmod6_eq_add_three_of_mod3_eq hne hm
      subst hi2
      have hnot_both := zmod6_not_both_le_three i₁
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      dsimp only [X'] at hv1 hv2
      split_ifs at hv1 hv2 with h1_i h2_i
      · exact hnot_both ⟨h1_i, h2_i⟩
      · rcases Finset.mem_union.mp hv1 with h1 | h1
        · exact Finset.disjoint_left.mp (hdisj_X (Set.mem_univ i₁) (Set.mem_univ (i₁ + 3))
            (zmod6_ne_add_three i₁)) h1 hv2
        · exact (hR'_disj_WX v (i₁ + 3) (Finset.mem_filter.mp h1).1).2 hv2
      · rcases Finset.mem_union.mp hv2 with h2 | h2
        · exact Finset.disjoint_left.mp (hdisj_X (Set.mem_univ i₁) (Set.mem_univ (i₁ + 3))
            (zmod6_ne_add_three i₁)) hv1 h2
        · exact (hR'_disj_WX v i₁ (Finset.mem_filter.mp h2).1).2 hv1
      · exact Finset.disjoint_left.mp (hdisj_X (Set.mem_univ i₁) (Set.mem_univ (i₁ + 3))
          (zmod6_ne_add_three i₁)) hv1 hv2
    · exact (hP.1.disjoint hm).mono (hX'_sub i₁).2 (hX'_sub i₂).2
  have hWX'_disj : ∀ i k : ZMod 6, Disjoint (W' i) (X' k) := fun i k ↦ by
    by_cases hm : modThreeOfSix i = modThreeOfSix k
    · have hik : i = k ∨ i = k + 3 := zmod6_eq_or_add_three_of_mod3_eq hm
      refine Finset.disjoint_left.mpr fun v hvi hvk ↦ ?_
      dsimp only [X'] at hvk
      split_ifs at hvk with hk
      · rcases Finset.mem_union.mp hvi with hw | hw <;>
          rcases Finset.mem_union.mp hvk with hx | hx
        · exact Finset.disjoint_left.mp (hdisj_WX i k) hw hx
        · exact (hR'_disj_WX v i (Finset.mem_filter.mp hx).1).1 hw
        · exact (hR'_disj_WX v k (Finset.mem_filter.mp hw).1).2 hx
        · obtain ⟨hvR, hm_w, hp_w⟩ := Finset.mem_filter.mp hw
          obtain ⟨-, hp_x, hm2_x⟩ := Finset.mem_filter.mp hx
          rcases hik with rfl | rfl
          · exact hgood_W hvR (i - 2) ⟨hm2_x, by rwa [show (i - 2 : ZMod 6) + 1 = i - 1 from by
              ring]⟩
          · exact hgood_W hvR (k + 1) ⟨hp_x, by rwa [show (k + 1 : ZMod 6) + 1 = k + 3 - 1 from by
              ring]⟩
      · rcases Finset.mem_union.mp hvi with hw | hw
        · exact Finset.disjoint_left.mp (hdisj_WX i k) hw hvk
        · exact (hR'_disj_WX v k (Finset.mem_filter.mp hw).1).2 hvk
    · exact (hP.1.disjoint hm).mono (hW'_sub i).2 (hX'_sub k).2
  have hW'_deg : ∀ i : ZMod 6, ∀ v ∈ W' i,
      thresh ≤ (degreeIn G v (W (i + 1)) : ℝ) ∧ thresh ≤ (degreeIn G v (W (i - 1)) : ℝ) := by
    intro i v hv
    rcases Finset.mem_union.mp hv with hw | hw
    · have h1 := (hW_deg i v hw).2.1
      have h2 := (hW_deg i v hw).1
      have hc_p := (hW_card (i + 1)).1
      have hc_m := (hW_card (i - 1)).1
      exact ⟨by linarith, by linarith⟩
    · exact ⟨(Finset.mem_filter.mp hw).2.2, (Finset.mem_filter.mp hw).2.1⟩
  have hX'_deg : ∀ i : ZMod 6, ∀ v ∈ X' i,
      thresh ≤ (degreeIn G v (W (i + 1)) : ℝ) ∧ thresh ≤ (degreeIn G v (W (i - 2)) : ℝ) := by
    intro i v hv
    have hx_case : v ∈ X i →
        thresh ≤ (degreeIn G v (W (i + 1)) : ℝ) ∧ thresh ≤ (degreeIn G v (W (i - 2)) : ℝ) :=
      fun hx ↦ by
        have h1 := (hX_deg i v hx).2.2.1
        have h2 := (hX_deg i v hx).2.2.2
        have h2' : (#(W (i - 2)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G v (W (i - 2)) : ℝ) := by
          rwa [zmod6_sub_two_eq_add_four i]
        have hc1' := (hW_card (i + 1)).1
        have hc2' := (hW_card (i - 2)).1
        exact ⟨by linarith, by linarith⟩
    dsimp only [X'] at hv
    split_ifs at hv with hi
    · rcases Finset.mem_union.mp hv with hx | hx
      · exact hx_case hx
      · exact (Finset.mem_filter.mp hx).2
    · exact hx_case hv
  have hR'_covered : ∀ v ∈ R',
      v ∈ Finset.univ.biUnion W' ∨ v ∈ Finset.univ.biUnion X' := fun v hv ↦ by
    by_contra hnot
    rw [not_or, Finset.mem_biUnion, Finset.mem_biUnion] at hnot
    push Not at hnot
    obtain ⟨hnotW, hnotX⟩ := hnot
    obtain ⟨r, hr⟩ := hP.1.exists_mem v
    obtain ⟨m, hm_mod, hm_val⟩ := zmod6_pick_i_le_three r
    have hnot_Wm : ¬ (thresh ≤ (degreeIn G v (W (m - 1)) : ℝ) ∧
        thresh ≤ (degreeIn G v (W (m + 1)) : ℝ)) := fun ⟨hm, hp⟩ ↦
      hnotW m (Finset.mem_univ _) (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hm, hp⟩))
    have hnot_Wm3 : ¬ (thresh ≤ (degreeIn G v (W (m + 2)) : ℝ) ∧
        thresh ≤ (degreeIn G v (W (m + 4)) : ℝ)) := fun ⟨hm, hp⟩ ↦
      hnotW (m + 3) (Finset.mem_univ _) (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,
        by rwa [show (m + 3 : ZMod 6) - 1 = m + 2 from by ring],
        by rwa [show (m + 3 : ZMod 6) + 1 = m + 4 from by ring]⟩))
    have hnot_Xm : ¬ (thresh ≤ (degreeIn G v (W (m + 1)) : ℝ) ∧
        thresh ≤ (degreeIn G v (W (m + 4)) : ℝ)) := fun ⟨hp, hm2⟩ ↦
      hnotX m (Finset.mem_univ _) (by
        dsimp only [X']; split_ifs
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hp, ?_⟩)
        rwa [zmod6_sub_two_eq_add_four m])
    have hnot_m52 : ¬ (thresh ≤ (degreeIn G v (W (m - 1)) : ℝ) ∧
        thresh ≤ (degreeIn G v (W (m + 2)) : ℝ)) := fun ⟨h5, h2⟩ ↦
      hnot_mem_sub_one hv (r + 1) (m - 1)
        (by rw [modThreeOfSix_sub_one, hm_mod]; exact zmod3_sub_one_eq_add_two r)
        h5 (by rwa [zmod6_sub_one_add_three m])
        (by rwa [add_sub_cancel_right])
    have hW4_lt : (degreeIn G v (W (m + 1)) : ℝ) + (degreeIn G v (W (m + 4)) : ℝ) +
        (degreeIn G v (W (m - 1)) : ℝ) + (degreeIn G v (W (m + 2)) : ℝ) <
        ((minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ)) + 3 * thresh := by
      refine sum_four_W_lt
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hW_card _).2)
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hW_card _).2)
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hW_card _).2)
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hW_card _).2) ⟨?_, ?_, ?_⟩
      · intro h1; refine ⟨fun h4 ↦ hnot_Xm ⟨h1, h4⟩, fun h5 ↦ hnot_Wm ⟨h5, h1⟩, fun h2 ↦
          hgood_W hv (m + 1) ⟨h1, by rwa [show (m + 1 : ZMod 6) + 1 = m + 2 from by ring]⟩⟩
      · intro h4; refine ⟨fun h5 ↦ hgood_W hv (m + 4) ⟨h4, by
          rwa [zmod6_add_four_add_one m]⟩,
          fun h2 ↦ hnot_Wm3 ⟨h2, h4⟩⟩
      · intro h5 h2; exact hnot_m52 ⟨h5, h2⟩
    have hX4_le : (degreeIn G v (X (m + 1)) : ℝ) + (degreeIn G v (X (m + 2)) : ℝ) +
        (degreeIn G v (X (m + 4)) : ℝ) + (degreeIn G v (X (m - 1)) : ℝ) ≤
        2 * ((d : ℝ) + c⁻¹ * (n : ℝ)) + 2 * thresh := by
      refine sum_four_X_le
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hX_card _).2)
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hX_card _).2)
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hX_card _).2)
        ((Nat.cast_le.mpr (degreeIn_le_card G v _)).trans (hX_card _).2) ?_ ?_
      · exact fun ⟨h1, h2⟩ ↦ hgood_X hv (m + 1)
          ⟨h1, by rwa [show (m + 1 : ZMod 6) + 1 = m + 2 from by ring]⟩
      · exact fun ⟨h4, h5⟩ ↦ hgood_X hv (m + 4)
          ⟨h4, by rwa [zmod6_add_four_add_one m]⟩
    have hP_deg_k : ∀ (j : ZMod 3) (k : ZMod 6), modThreeOfSix k = j →
        degreeIn G v (P j) = degreeIn G v (W k) + degreeIn G v (W (k + 3)) +
          degreeIn G v (X k) + degreeIn G v (X (k + 3)) + degreeIn G v (P j ∩ Rall) := by
      intro j k hk_mod
      obtain ⟨hPd, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hP_decomp j
      have hsplit := degreeIn_sum_five_parts G v hPd d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
      rcases zmod6_pair_exhaust_of_mod3 k hk_mod with hk | hk
      · rw [hk]; exact hsplit
      · rw [hk, zmod6_add_three_add_three (j.val : ZMod 6), hsplit]; omega
    have hp1_eq := hP_deg_k (r + 1) (m + 1) (by rw [modThreeOfSix_add_one, hm_mod])
    have hm1_eq := hP_deg_k (r - 1) (m - 1) (by rw [modThreeOfSix_sub_one, hm_mod])
    rw [show (m + 1 : ZMod 6) + 3 = m + 4 from by ring] at hp1_eq
    rw [zmod6_sub_one_add_three m] at hm1_eq
    have hdeg_split : (G.degree v : ℝ) = (degreeIn G v (W (m + 1)) : ℝ) +
        (degreeIn G v (W (m + 4)) : ℝ) + (degreeIn G v (W (m - 1)) : ℝ) +
        (degreeIn G v (W (m + 2)) : ℝ) + (degreeIn G v (X (m + 1)) : ℝ) +
        (degreeIn G v (X (m + 2)) : ℝ) + (degreeIn G v (X (m + 4)) : ℝ) +
        (degreeIn G v (X (m - 1)) : ℝ) + (degreeIn G v (P (r + 1) ∩ Rall) : ℝ) +
        (degreeIn G v (P (r - 1) ∩ Rall) : ℝ) := by
      have hsum_deg := outDegree_add_inDegree_eq_degree hP.1 v
      rw [outDegree_of_mem hP.1 hr, inDegree_of_mem hP.1 hr, hp1_eq, hm1_eq] at hsum_deg
      exact_mod_cast (by omega : G.degree v =
        degreeIn G v (W (m + 1)) + degreeIn G v (W (m + 4)) +
        degreeIn G v (W (m - 1)) + degreeIn G v (W (m + 2)) +
        degreeIn G v (X (m + 1)) + degreeIn G v (X (m + 2)) +
        degreeIn G v (X (m + 4)) + degreeIn G v (X (m - 1)) +
        degreeIn G v (P (r + 1) ∩ Rall) + degreeIn G v (P (r - 1) ∩ Rall))
    have hRp_le : (degreeIn G v (P (r + 1) ∩ Rall) : ℝ) ≤ (#(P (r + 1) ∩ Rall) : ℝ) :=
      Nat.cast_le.mpr (degreeIn_le_card G v _)
    have hRm_le : (degreeIn G v (P (r - 1) ∩ Rall) : ℝ) ≤ (#(P (r - 1) ∩ Rall) : ℝ) :=
      Nat.cast_le.mpr (degreeIn_le_card G v _)
    have hRp := hR_card (r + 1)
    have hRm := hR_card (r - 1)
    have hG_deg : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) :=
      Nat.cast_le.mpr (G.minDegree_le_degree v)
    have hsq_pos : 0 < 28 * c ^ 2 * Real.sqrt (n : ℝ) := by positivity
    linarith
  have hrem_sub : Finset.univ \ (Finset.univ.biUnion W' ∪ Finset.univ.biUnion X') ⊆ badAll := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_union] at hv
    by_contra hv_bad
    have hv_Rall : v ∈ Rall := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hU ↦ hv.2 ?_⟩
      rcases Finset.mem_union.mp hU with hW | hX
      · obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hW
        exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hW'_sub i).1 hvi⟩)
      · obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hX
        exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hX'_sub i).1 hvi⟩)
    rcases hR'_covered v (Finset.mem_sdiff.mpr ⟨hv_Rall, hv_bad⟩) with h | h
    exacts [hv.2 (Or.inl h), hv.2 (Or.inr h)]
  have hrem_card : (#(Finset.univ \ (Finset.univ.biUnion W' ∪ Finset.univ.biUnion X')) : ℝ) ≤
      24 * c ^ 2 * Real.sqrt (n : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hrem_sub)).trans hbadAll_card
  exact ⟨W', X', hW'_disj, hX'_disj, hWX'_disj,
    fun i ↦ ⟨(hW'_sub i).1, (hW'_sub i).2, (hX'_sub i).1, (hX'_sub i).2⟩,
    fun i v hv ↦ ⟨(hW'_deg i v hv).1, (hW'_deg i v hv).2⟩, hX'_deg, hrem_card⟩

end ExpansionClaim

/-! ### 3. Two Almost $C_6$ Blow-Ups Lemma -/

section TwoC6Blowups

private theorem sum_six_mod_shift_eq {α : Type*} [AddCommMonoid α] (f : ZMod 6 → α) (k : ZMod 6) :
    ∑ i : ZMod 6, f (i + k) = ∑ i : ZMod 6, f i :=
  Fintype.sum_equiv (Equiv.addRight k) _ f (fun _ ↦ rfl)

private theorem heavy_pair_triangle_lb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {c : ℝ}
    {S : Finset V} {j : ZMod 3} {v w' : V} (hP : IsTripartiteWith G P)
    (hv : v ∈ P j) (hw' : w' ∈ P (j + 1)) (hadj : G.Adj v w')
    (hS_sub : S ⊆ P (j - 1))
    (hvS : (#S : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G v S : ℝ))
    (hw'S : 3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G w' S : ℝ)) :
    (2 / c) * (n : ℝ) ≤ (edgeTriangleCount G v w' : ℝ) := by
  have htri_eq := hP.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hv hw' hadj
  have hinter_sub : (G.neighborFinset v ∩ S) ∩ (G.neighborFinset w' ∩ S) ⊆
      inNeighbors G P v ∩ outNeighbors G P w' := fun z hz ↦ by
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter,
      G.mem_neighborFinset, G.mem_neighborFinset] at hz
    rw [Finset.mem_inter, mem_inNeighbors_of_mem hP hv, mem_outNeighbors_of_mem hP hw',
      zmod3_add_one_add_one j]
    exact ⟨⟨hz.1.1, hS_sub hz.1.2⟩, ⟨hz.2.1, hS_sub hz.2.2⟩⟩
  have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset w' ∩ S) ⊆ S :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hcard_un := Finset.card_union_add_card_inter
    (G.neighborFinset v ∩ S) (G.neighborFinset w' ∩ S)
  have hcard_S := Finset.card_le_card hunion
  have hcard_I := Finset.card_le_card hinter_sub
  rw [← degreeIn_def, ← degreeIn_def] at hcard_un
  have htri_real : (degreeIn G v S : ℝ) + (degreeIn G w' S : ℝ) ≤
      (#S : ℝ) + (edgeTriangleCount G v w' : ℝ) := by
    exact_mod_cast (by omega : degreeIn G v S + degreeIn G w' S ≤ #S + edgeTriangleCount G v w')
  have h2c : (2 / c) * (n : ℝ) = 2 * c⁻¹ * (n : ℝ) := by ring
  linarith

private theorem heavy_in_pair_triangle_lb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {c : ℝ}
    {S : Finset V} {j : ZMod 3} {v w' : V} (hP : IsTripartiteWith G P)
    (hv : v ∈ P j) (hw' : w' ∈ P (j - 1)) (hadj : G.Adj v w')
    (hS_sub : S ⊆ P (j + 1))
    (hvS : (#S : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G v S : ℝ))
    (hw'S : 3 * c⁻¹ * (n : ℝ) ≤ (degreeIn G w' S : ℝ)) :
    (2 / c) * (n : ℝ) ≤ (edgeTriangleCount G v w' : ℝ) := by
  have htri_eq := hP.edgeTriangleCount_eq_card_outNeighbors_inter_inNeighbors hv hw' hadj
  have hinter_sub : (G.neighborFinset v ∩ S) ∩ (G.neighborFinset w' ∩ S) ⊆
      outNeighbors G P v ∩ inNeighbors G P w' := fun z hz ↦ by
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter,
      G.mem_neighborFinset, G.mem_neighborFinset] at hz
    rw [Finset.mem_inter, mem_outNeighbors_of_mem hP hv, mem_inNeighbors_of_mem hP hw',
      zmod3_sub_one_sub_one j]
    exact ⟨⟨hz.1.1, hS_sub hz.1.2⟩, ⟨hz.2.1, hS_sub hz.2.2⟩⟩
  have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset w' ∩ S) ⊆ S :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hcard_un := Finset.card_union_add_card_inter
    (G.neighborFinset v ∩ S) (G.neighborFinset w' ∩ S)
  have hcard_S := Finset.card_le_card hunion
  have hcard_I := Finset.card_le_card hinter_sub
  rw [← degreeIn_def, ← degreeIn_def] at hcard_un
  have htri_real : (degreeIn G v S : ℝ) + (degreeIn G w' S : ℝ) ≤
      (#S : ℝ) + (edgeTriangleCount G v w' : ℝ) := by
    exact_mod_cast (by omega : degreeIn G v S + degreeIn G w' S ≤ #S + edgeTriangleCount G v w')
  have h2c : (2 / c) * (n : ℝ) = 2 * c⁻¹ * (n : ℝ) := by ring
  linarith

/-- Lemma A.4: suppose `1 < c ≤ n ^ (1 / 6)`,
`IsBalancedTripartiteWith G P n`, `G.minDegree ≥ n + 28 * c^2 * √n`, `d ≤ minOutDegree G P`,
and `3 * minOutDegree G P + 2 * d ≥ n + 26 * c⁻¹ * n`. If `G` contains disjoint approximate $C_6$
blow-ups `W, X : ZMod 6 → Finset V` (where `X i` may be empty) satisfying (i)–(iii), then
`completeEquipartiteGraph 3 2 ⊑ G`. -/
theorem completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
    {n : ℕ} {c : ℝ} {d : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hc1 : 1 < c)
    (hcn : c ≤ (n : ℝ) ^ ((1 : ℝ) / 6))
    (hminDeg : (n : ℝ) + 28 * c ^ 2 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ))
    (hd_le : d ≤ minOutDegree G P)
    (hsum : (n : ℝ) + 26 * c⁻¹ * (n : ℝ) ≤ 3 * (minOutDegree G P : ℝ) + 2 * (d : ℝ))
    {W X : ZMod 6 → Finset V}
    (hW_sub : ∀ i : ZMod 6, W i ⊆ P (modThreeOfSix i))
    (hX_sub : ∀ i : ZMod 6, X i ⊆ P (modThreeOfSix i))
    (hdisj_W : (Set.univ : Set (ZMod 6)).PairwiseDisjoint W)
    (hdisj_X : (Set.univ : Set (ZMod 6)).PairwiseDisjoint X)
    (hdisj_WX : ∀ i k : ZMod 6, Disjoint (W i) (X k))
    (hW_card : ∀ i : ZMod 6, (minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(W i) : ℝ) ∧
      (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ))
    (hX_card : ∀ i : ZMod 6, (d : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(X i) : ℝ) ∧
      (#(X i) : ℝ) ≤ (d : ℝ) + c⁻¹ * (n : ℝ))
    (hW_deg : ∀ i : ZMod 6, ∀ w ∈ W i,
      ((#(W (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
      ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
      ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 1)) : ℝ)) ∧
      ((#(X (i - 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 4)) : ℝ)))
    (hX_deg : ∀ i : ZMod 6, ∀ x ∈ X i,
      ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i - 1)) : ℝ)) ∧
      ((#(X (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i + 1)) : ℝ)) ∧
      ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 1)) : ℝ)) ∧
      ((#(W (i + 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 4)) : ℝ))) :
    completeEquipartiteGraph 3 2 ⊑ G := by
  classical
  by_contra hnot
  have hfree : (completeEquipartiteGraph 3 2).Free G := hnot
  obtain ⟨hn, _, _, _, _, hquarter, _⟩ :=
    closeBlowup_param_bounds hP hc1 hcn hminDeg hd_le hsum
  obtain ⟨W', X', hW'_disj, hX'_disj, hWX'_disj, hsub', hW'_deg, hX'_deg, hrem_card⟩ :=
    exists_expanded_c6Blowup hfree hP hc1 hcn hminDeg hd_le hsum hW_sub hX_sub
      hdisj_W hdisj_X hdisj_WX hW_card hX_card hW_deg hX_deg
  let R'' : Finset V := Finset.univ \ (Finset.univ.biUnion W' ∪ Finset.univ.biUnion X')
  let M : ZMod 6 → Finset V := fun i ↦ W' (i + 1) ∪ W' (i - 1) ∪ X' (i + 2) ∪ X' (i - 1)
  have hdisj_all_U : Disjoint (Finset.univ.biUnion W') (Finset.univ.biUnion X') :=
    Finset.disjoint_left.mpr fun v hvW hvX ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hvW
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hvX
      exact Finset.disjoint_left.mp (hWX'_disj i k) hi hk
  have htot_card : ∑ i : ZMod 6, #(W' i) + ∑ i : ZMod 6, #(X' i) ≤ 3 * n := by
    rw [← Finset.card_biUnion (fun i _ k _ hik ↦ hW'_disj (Set.mem_univ i) (Set.mem_univ k) hik),
      ← Finset.card_biUnion (fun i _ k _ hik ↦ hX'_disj (Set.mem_univ i) (Set.mem_univ k) hik),
      ← Finset.card_union_of_disjoint hdisj_all_U]
    exact (Finset.card_le_univ _).trans_eq hP.card_verts
  have hM_sum : ∑ i : ZMod 6, #(M i) ≤ 6 * n := by
    have hM_le : ∀ i : ZMod 6,
        #(M i) ≤ #(W' (i + 1)) + #(W' (i - 1)) + #(X' (i + 2)) + #(X' (i - 1)) := fun i ↦
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    calc ∑ i : ZMod 6, #(M i)
        ≤ ∑ i : ZMod 6, (#(W' (i + 1)) + #(W' (i - 1)) + #(X' (i + 2)) + #(X' (i - 1))) :=
          Finset.sum_le_sum fun i _ ↦ hM_le i
      _ = ∑ i : ZMod 6, #(W' (i + 1)) + ∑ i : ZMod 6, #(W' (i - 1)) +
            ∑ i : ZMod 6, #(X' (i + 2)) + ∑ i : ZMod 6, #(X' (i - 1)) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * (∑ i : ZMod 6, #(W' i) + ∑ i : ZMod 6, #(X' i)) := by
          have h1 := sum_six_mod_shift_eq (fun i ↦ #(W' i)) 1
          have h2 := sum_six_mod_shift_eq (fun i ↦ #(W' i)) (-1)
          have h3 := sum_six_mod_shift_eq (fun i ↦ #(X' i)) 2
          have h4 := sum_six_mod_shift_eq (fun i ↦ #(X' i)) (-1)
          simp only [sub_eq_add_neg] at *
          rw [h1, h2, h3, h4]; ring
      _ ≤ 6 * n := by omega
  have hex_i₀ : ∃ i₀ : ZMod 6, #(M i₀) ≤ n := by
    by_contra hno
    push Not at hno
    have hge : ∑ _i : ZMod 6, (n + 1) ≤ ∑ i : ZMod 6, #(M i) :=
      Finset.sum_le_sum fun i _ ↦ hno i
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (ZMod 6) = 6 by decide,
      smul_eq_mul] at hge
    omega
  obtain ⟨i₀, hi₀_le⟩ := hex_i₀
  let j₀ : ZMod 3 := modThreeOfSix i₀
  have hW_deg4 : ∀ w ∈ W i₀, 4 * (c ^ 2 * Real.sqrt (n : ℝ)) ≤
      (degreeIn G w (W' (i₀ + 4)) : ℝ) + (degreeIn G w (W' (i₀ + 2)) : ℝ) +
      (degreeIn G w (X' (i₀ + 1)) : ℝ) + (degreeIn G w (X' (i₀ + 4)) : ℝ) := fun w hw ↦ by
    have hwP : w ∈ P j₀ := hW_sub i₀ hw
    let remSet : Finset V := W' (i₀ + 4) ∪ W' (i₀ + 2) ∪ X' (i₀ + 1) ∪ X' (i₀ + 4)
    have hcov : G.neighborFinset w ⊆ M i₀ ∪ R'' ∪ remSet := fun u hu ↦ by
      have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu
      by_cases hu_U : u ∈ Finset.univ.biUnion W' ∪ Finset.univ.biUnion X'
      · rcases Finset.mem_union.mp hu_U with hW | hX
        · obtain ⟨k, -, hku⟩ := Finset.mem_biUnion.mp hW
          have hmod_ne : modThreeOfSix k ≠ j₀ := fun heq ↦
            hP.1.not_adj_of_mem hwP (heq ▸ (hsub' k).2.1 hku) hadj
          have hk_cases := zmod6_ne_mod3_cases hmod_ne
          rcases hk_cases with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ hku))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ hku))))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hku)))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hku)))
        · obtain ⟨k, -, hku⟩ := Finset.mem_biUnion.mp hX
          have hmod_ne : modThreeOfSix k ≠ j₀ := fun heq ↦
            hP.1.not_adj_of_mem hwP (heq ▸ (hsub' k).2.2.2 hku) hadj
          have hk_cases := zmod6_ne_mod3_cases hmod_ne
          rcases hk_cases with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hku))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hku))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hku)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ hku)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_U⟩))
    have hsplit_sub : G.neighborFinset w ⊆
        (M i₀) ∪ R'' ∪ (G.neighborFinset w ∩ W' (i₀ + 4)) ∪
          (G.neighborFinset w ∩ W' (i₀ + 2)) ∪ (G.neighborFinset w ∩ X' (i₀ + 1)) ∪
          (G.neighborFinset w ∩ X' (i₀ + 4)) := fun u hu ↦ by
      rcases Finset.mem_union.mp (hcov hu) with hMR | hrem
      · rcases Finset.mem_union.mp hMR with hM | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hM))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hR))))
      · rcases Finset.mem_union.mp hrem with h123 | h4
        · rcases Finset.mem_union.mp h123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h1⟩))))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h2⟩)))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h4⟩)
    have hnat_deg : G.degree w ≤ #(M i₀) + #R'' + degreeIn G w (W' (i₀ + 4)) +
        degreeIn G w (W' (i₀ + 2)) + degreeIn G w (X' (i₀ + 1)) +
        degreeIn G w (X' (i₀ + 4)) := by
      rw [← G.card_neighborFinset_eq_degree w]
      refine (Finset.card_le_card hsplit_sub).trans ?_
      simp only [degreeIn_def]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              (Finset.card_union_le _ _) _)) _)) _)) _)
    have hreal_deg : (G.degree w : ℝ) ≤ (#(M i₀) : ℝ) + (#R'' : ℝ) +
        (degreeIn G w (W' (i₀ + 4)) : ℝ) + (degreeIn G w (W' (i₀ + 2)) : ℝ) +
        (degreeIn G w (X' (i₀ + 1)) : ℝ) + (degreeIn G w (X' (i₀ + 4)) : ℝ) := by
      exact_mod_cast hnat_deg
    have hMi₀_r : (#(M i₀) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi₀_le
    have hmin_w : (G.minDegree : ℝ) ≤ (G.degree w : ℝ) :=
      Nat.cast_le.mpr (G.minDegree_le_degree w)
    linarith
  have hWi₀_card : c ^ 2 * Real.sqrt (n : ℝ) ≤ (#(W i₀) : ℝ) / 4 :=
    hquarter.trans (div_le_div_of_nonneg_right (hW_card i₀).1 (by norm_num))
  let t : ℝ := c ^ 2 * Real.sqrt (n : ℝ)
  have hcov_pred : ∀ w ∈ W i₀,
      t ≤ (degreeIn G w (W' (i₀ + 4)) : ℝ) ∨ t ≤ (degreeIn G w (W' (i₀ + 2)) : ℝ) ∨
      t ≤ (degreeIn G w (X' (i₀ + 1)) : ℝ) ∨ t ≤ (degreeIn G w (X' (i₀ + 4)) : ℝ) :=
    fun w hw ↦ sum_four_ge_of_total (hW_deg4 w hw)
  rcases pigeonhole_four_subsets hcov_pred with hC1 | hC2 | hC3 | hC4
  · let Wsub := (W i₀).filter fun w ↦ t ≤ (degreeIn G w (W' (i₀ + 4)) : ℝ)
    have hWsub_P : Wsub ⊆ P (modThreeOfSix i₀) :=
      (Finset.filter_subset _ _).trans (hW_sub i₀)
    have hlt := card_heavyOutNeighbors_subset_lt_of_free hfree hn hP hc1 hWsub_P fun w hw ↦ by
      obtain ⟨hwW, hwDeg⟩ := Finset.mem_filter.mp hw
      have hsub_out : G.neighborFinset w ∩ W' (i₀ + 4) ⊆
          heavyOutNeighbors G P n (2 / c) w := fun w' hw' ↦ by
        rw [Finset.mem_inter, G.mem_neighborFinset] at hw'
        have hw'P : w' ∈ P (j₀ + 1) := by
          simpa [modThreeOfSix_add_four, modThreeOfSix_add_one] using
            (hsub' (i₀ + 4)).2.1 hw'.2
        rw [mem_heavyOutNeighbors_iff, mem_outNeighbors_of_mem hP.1 (hW_sub i₀ hwW)]
        refine ⟨⟨hw'.1, hw'P⟩, heavy_pair_triangle_lb hP.1 (hW_sub i₀ hwW) hw'P hw'.1
          (by simpa [modThreeOfSix_sub_one] using hW_sub (i₀ - 1)) (hW_deg i₀ w hwW).1 ?_⟩
        have hw'W := (hW'_deg (i₀ + 4) w' hw'.2).1
        rwa [zmod6_add_four_add_one i₀] at hw'W
      exact hwDeg.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_out))
    dsimp only [Wsub] at hlt
    linarith
  · let Wsub := (W i₀).filter fun w ↦ t ≤ (degreeIn G w (W' (i₀ + 2)) : ℝ)
    have hWsub_P : Wsub ⊆ P (modThreeOfSix i₀) :=
      (Finset.filter_subset _ _).trans (hW_sub i₀)
    have hlt := card_heavyInNeighbors_subset_lt_of_free hfree hn hP hc1 hWsub_P fun w hw ↦ by
      obtain ⟨hwW, hwDeg⟩ := Finset.mem_filter.mp hw
      have hsub_in : G.neighborFinset w ∩ W' (i₀ + 2) ⊆
          heavyInNeighbors G P n (2 / c) w := fun w' hw' ↦ by
        rw [Finset.mem_inter, G.mem_neighborFinset] at hw'
        have hw'P : w' ∈ P (j₀ - 1) := by
          simpa [modThreeOfSix_add_two] using (hsub' (i₀ + 2)).2.1 hw'.2
        rw [mem_heavyInNeighbors_iff, mem_inNeighbors_of_mem hP.1 (hW_sub i₀ hwW)]
        refine ⟨⟨hw'.1, hw'P⟩, heavy_in_pair_triangle_lb hP.1 (hW_sub i₀ hwW) hw'P hw'.1
          (by simpa [modThreeOfSix_add_one] using hW_sub (i₀ + 1)) (hW_deg i₀ w hwW).2.1 ?_⟩
        have hw'W := (hW'_deg (i₀ + 2) w' hw'.2).2
        rwa [show (i₀ + 2 : ZMod 6) - 1 = i₀ + 1 from by ring] at hw'W
      exact hwDeg.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_in))
    dsimp only [Wsub] at hlt
    linarith
  · let Wsub := (W i₀).filter fun w ↦ t ≤ (degreeIn G w (X' (i₀ + 1)) : ℝ)
    have hWsub_P : Wsub ⊆ P (modThreeOfSix i₀) :=
      (Finset.filter_subset _ _).trans (hW_sub i₀)
    have hlt := card_heavyOutNeighbors_subset_lt_of_free hfree hn hP hc1 hWsub_P fun w hw ↦ by
      obtain ⟨hwW, hwDeg⟩ := Finset.mem_filter.mp hw
      have hsub_out : G.neighborFinset w ∩ X' (i₀ + 1) ⊆
          heavyOutNeighbors G P n (2 / c) w := fun w' hw' ↦ by
        rw [Finset.mem_inter, G.mem_neighborFinset] at hw'
        have hw'P : w' ∈ P (j₀ + 1) := by
          simpa [modThreeOfSix_add_one] using (hsub' (i₀ + 1)).2.2.2 hw'.2
        rw [mem_heavyOutNeighbors_iff, mem_outNeighbors_of_mem hP.1 (hW_sub i₀ hwW)]
        refine ⟨⟨hw'.1, hw'P⟩, heavy_pair_triangle_lb hP.1 (hW_sub i₀ hwW) hw'P hw'.1
          (by simpa [modThreeOfSix_sub_one] using hW_sub (i₀ - 1)) (hW_deg i₀ w hwW).1 ?_⟩
        have hw'W := (hX'_deg (i₀ + 1) w' hw'.2).2
        rwa [show (i₀ + 1 : ZMod 6) - 2 = i₀ - 1 from by ring] at hw'W
      exact hwDeg.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_out))
    dsimp only [Wsub] at hlt
    linarith
  · let Wsub := (W i₀).filter fun w ↦ t ≤ (degreeIn G w (X' (i₀ + 4)) : ℝ)
    have hWsub_P : Wsub ⊆ P (modThreeOfSix i₀) :=
      (Finset.filter_subset _ _).trans (hW_sub i₀)
    have hlt := card_heavyOutNeighbors_subset_lt_of_free hfree hn hP hc1 hWsub_P fun w hw ↦ by
      obtain ⟨hwW, hwDeg⟩ := Finset.mem_filter.mp hw
      have hsub_out : G.neighborFinset w ∩ X' (i₀ + 4) ⊆
          heavyOutNeighbors G P n (2 / c) w := fun w' hw' ↦ by
        rw [Finset.mem_inter, G.mem_neighborFinset] at hw'
        have hw'P : w' ∈ P (j₀ + 1) := by
          simpa [modThreeOfSix_add_four, modThreeOfSix_add_one] using
            (hsub' (i₀ + 4)).2.2.2 hw'.2
        rw [mem_heavyOutNeighbors_iff, mem_outNeighbors_of_mem hP.1 (hW_sub i₀ hwW)]
        refine ⟨⟨hw'.1, hw'P⟩, heavy_pair_triangle_lb hP.1 (hW_sub i₀ hwW) hw'P hw'.1
          (by simpa [modThreeOfSix_sub_one] using hW_sub (i₀ - 1)) (hW_deg i₀ w hwW).1 ?_⟩
        have hw'W := (hX'_deg (i₀ + 4) w' hw'.2).1
        rwa [zmod6_add_four_add_one i₀] at hw'W
      exact hwDeg.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_out))
    dsimp only [Wsub] at hlt
    linarith

end TwoC6Blowups

end Papers.arxiv_2411_19773
