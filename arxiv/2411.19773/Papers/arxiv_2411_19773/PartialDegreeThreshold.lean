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

import Papers.arxiv_2411_19773.BlowupStructure
import Papers.arxiv_2411_19773.CloseBlowup
import Papers.arxiv_2411_19773.HeavyNeighborhoods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Partial Degree Threshold for $K_3(2)$ in Balanced Tripartite Graphs

Formalizes Appendix A's main result Theorem A.1 and its
stronger weighted oriented-degree form (`\eqref{eq:32m}`) from Chen, He, Lo, Luo, Ma, and Zhao:
for every `c ≥ 58`, there exists `n₀ = n₀(c)` such that every balanced tripartite graph
`G = G_3(n)` with `n ≥ n₀`, `δ(G) ≥ n + 30^5 c^4 n^{1/2}`, and
`2 δ^+(G) + 2 δ^-(G) + max(δ^+(G), δ^-(G)) ≥ (1 + 35 c⁻¹) n` (in particular, whenever
`minPartialDegree G P ≥ (1 / 5 + 7 / c) n`) contains `K_3(2)`
(`SimpleGraph.completeEquipartiteGraph 3 2 ⊑ G`), in Lean with standard axioms.

Also provides intended-domain non-vacuity witnesses verifying that all hypotheses of Lemma A.4
(`completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups`) and Theorem A.1 hold jointly on
genuine balanced tripartite graphs.

## Main declarations

- `partialDegreeThresholdN0`: explicit threshold `n₀(c) = ⌈100 * (35 * c)^5⌉^2`.
- `completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree`: quantitative
  form of `\eqref{eq:32m}` for all `partialDegreeThresholdN0 c ≤ n`.
- `eventually_completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree`:
  asymptotic `\eqref{eq:32m}`.
- `eventually_completeEquipartiteGraph_three_two_isContained_of_minPartialDegree`:
  Theorem A.1.
- `closeBlowup_nonvacuity`: intended-domain non-vacuity witness for Lemma A.4.
- `partialDegreeThreshold_nonvacuity`: intended-domain non-vacuity witness for Theorem A.1.

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Appendix A, `\label{theorem: partial degree}` (lines 490–492) and proof via
  `\eqref{eq:32m}`, `\eqref{eq:d+-}`, `\eqref{eq:32m'}` (lines 677–755).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Threshold Parameters and Greedy Subset Exchange -/

/-- Explicit threshold `n₀(c) = ⌈100 * (35 * c)^5⌉^2` sufficient for Theorem A.1 and
`\eqref{eq:32m}`. -/
@[expose] noncomputable def partialDegreeThresholdN0 (c : ℝ) : ℕ :=
  (Nat.ceil ((100 : ℝ) * (35 * c) ^ 5)) ^ 2

theorem partialDegreeThresholdN0_def (c : ℝ) :
    partialDegreeThresholdN0 c = (Nat.ceil ((100 : ℝ) * (35 * c) ^ 5)) ^ 2 := rfl

section Helpers

private theorem modThreeOfSix_val_cast (j : ZMod 3) :
    modThreeOfSix (j.val : ZMod 6) = j := by decide +revert

private theorem two_sub_modThreeOfSix_add_one (i : ZMod 6) :
    2 - modThreeOfSix (i + 1) = modThreeOfSix ((2 - i) - 1) := by decide +revert

private theorem two_sub_modThreeOfSix_add_four (i : ZMod 6) :
    2 - modThreeOfSix (i + 4) = modThreeOfSix ((2 - i) - 1) := by decide +revert

private theorem exists_max_subset_card_eq {V : Type*} [DecidableEq V]
    (A : Finset V) {m : ℕ} (hm : m ≤ #A) (loss : V → ℕ) :
    ∃ S ⊆ A, #S = m ∧ ∀ v ∈ A \ S, ∀ u ∈ S, loss v ≤ loss u := by
  have hne : (A.powersetCard m).Nonempty := Finset.powersetCard_nonempty.mpr hm
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (A.powersetCard m)
    (fun T ↦ ∑ x ∈ T, loss x) hne
  obtain ⟨hSA, hScard⟩ := Finset.mem_powersetCard.mp hS_mem
  refine ⟨S, hSA, hScard, fun v hv u hu ↦ ?_⟩
  rw [Finset.mem_sdiff] at hv
  let S' : Finset V := insert v (S.erase u)
  have hv_erase : v ∉ S.erase u := fun h ↦ hv.2 (Finset.erase_subset _ _ h)
  have hS'_sub : S' ⊆ A := Finset.insert_subset_iff.mpr
    ⟨hv.1, (Finset.erase_subset _ _).trans hSA⟩
  have hS'_card : #S' = m := by
    rw [Finset.card_insert_of_notMem hv_erase, Finset.card_erase_of_mem hu, hScard]
    have hpos : 0 < #S := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hS'_le := hS_max S' (Finset.mem_powersetCard.mpr ⟨hS'_sub, hS'_card⟩)
  have hsum_S' : ∑ x ∈ S', loss x = loss v + ∑ x ∈ S.erase u, loss x :=
    Finset.sum_insert hv_erase
  have hsum_S : ∑ x ∈ S, loss x = loss u + ∑ x ∈ S.erase u, loss x :=
    (Finset.add_sum_erase S loss hu).symm
  omega

private theorem partialDegree_arith_params {c : ℝ} {n : ℕ}
    (hc : 58 ≤ c) (hn : partialDegreeThresholdN0 c ≤ n) :
    let m₁ := Nat.ceil (4 * (35 * c) ^ 4 * Real.sqrt (n : ℝ))
    let m₂ := 2 * m₁
    let n' := n - m₂
    1 ≤ n ∧ 1 < 2 * (35 * c) ^ 2 ∧ 1 ≤ m₁ ∧ 100 * m₂ ≤ n ∧ 1 ≤ n' ∧
      (2 * (35 * c) ^ 2) ^ 2 * Real.sqrt (n : ℝ) ≤ (m₁ : ℝ) ∧
      (n' : ℝ) + 28 * c ^ 2 * Real.sqrt (n' : ℝ) ≤
        (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) - 6 * (m₁ : ℝ) ∧
      15 * (m₁ : ℝ) + (1 + 30 * c⁻¹) * (n' : ℝ) ≤ (1 + 35 * c⁻¹) * (n : ℝ) ∧
      c ≤ (n' : ℝ) ^ ((1 : ℝ) / 6) ∧
      Nat.ceil (1 / (2 * c⁻¹)) ≤ n' ∧
      (n : ℝ) / (35 * c) ^ 2 ≤ (c⁻¹ / 30) ^ 2 * (n' : ℝ) := by
  intro m₁ m₂ n'
  have hc_pos : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith only [hc]
  let B : ℝ := (100 : ℝ) * (35 * c) ^ 5
  have hB_lb : (100 : ℝ) * (35 * 58) ^ 5 ≤ B := by
    dsimp [B]
    have h35 : (35 : ℝ) * 58 ≤ 35 * c := by linarith only [hc]
    gcongr
  have hB_pos : 0 < B := by positivity
  let R : ℕ := Nat.ceil B
  have hBR : B ≤ (R : ℝ) := Nat.le_ceil B
  have hRn : R ^ 2 ≤ n := hn
  have hR_real_sq : (R : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hRn
  have hB_sq : B ^ 2 ≤ (n : ℝ) := (pow_le_pow_left₀ hB_pos.le hBR 2).trans hR_real_sq
  have hB_sqrt : B ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_le_sqrt hB_sq
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    have h1B : (1 : ℝ) ≤ B := le_trans (by norm_num) hB_lb
    linarith only [h1B, hB_sqrt]
  have hn_lb : 100 ^ 2 * (35 * 58) ^ 10 ≤ (n : ℝ) := by
    have hpow : ((100 : ℝ) * (35 * 58) ^ 5) ^ 2 ≤ B ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) hB_lb 2
    have heq : ((100 : ℝ) * (35 * 58) ^ 5) ^ 2 = 100 ^ 2 * (35 * 58) ^ 10 := by ring
    linarith only [hpow, heq, hB_sq]
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have heq : n = 0 := by omega
    rw [heq, Nat.cast_zero] at hn_lb
    norm_num at hn_lb
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  have hsq_sqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hnr_pos.le
  have hk1 : 1 < 2 * (35 * c) ^ 2 := by
    have h58 : (1 : ℝ) < 2 * (35 * 58) ^ 2 := by norm_num
    have h35 : (35 : ℝ) * 58 ≤ 35 * c := by linarith only [hc]
    have hpow : ((35 : ℝ) * 58) ^ 2 ≤ (35 * c) ^ 2 := pow_le_pow_left₀ (by norm_num) h35 2
    linarith only [h58, hpow]
  have hm₁_lb : 4 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) ≤ (m₁ : ℝ) := Nat.le_ceil _
  have hm₁_ub : (m₁ : ℝ) < 4 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm₁_pos : 1 ≤ m₁ := Nat.ceil_pos.mpr (by positivity)
  have hk_sq_eq : (2 * (35 * c) ^ 2) ^ 2 * Real.sqrt (n : ℝ) =
      4 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) := by ring
  have hpow4_sqrt_le : 3500 * c * (35 * c) ^ 4 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have h1 : 3500 * c * (35 * c) ^ 4 = B := by dsimp [B]; ring
    rw [h1]
    conv_rhs => rw [← hsq_sqrt]
    exact mul_le_mul_of_nonneg_right hB_sqrt hsqrt_pos.le
  have hpow4_le_cinv_n : 3500 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) ≤ c⁻¹ * (n : ℝ) := by
    have hmul : c * (3500 * (35 * c) ^ 4 * Real.sqrt (n : ℝ)) ≤ c * (c⁻¹ * (n : ℝ)) := by
      rw [show c * (3500 * (35 * c) ^ 4 * Real.sqrt (n : ℝ)) =
        3500 * c * (35 * c) ^ 4 * Real.sqrt (n : ℝ) by ring, mul_inv_cancel_left₀ hc_pos.ne']
      exact hpow4_sqrt_le
    exact le_of_mul_le_mul_left hmul hc_pos
  have hpow4_ge1 : 1 ≤ (35 * c) ^ 4 * Real.sqrt (n : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (35 * c) ^ 4 * Real.sqrt (n : ℝ) :=
        mul_le_mul (one_le_pow₀ (by linarith only [hc])) hsqrt_ge1 (by norm_num) (by positivity)
  have hm₂_le : 100 * (m₂ : ℝ) ≤ (n : ℝ) := by
    have hpow4_nn : 0 ≤ (35 * c) ^ 4 * Real.sqrt (n : ℝ) := by positivity
    have h0 : 100 * (2 * (m₁ : ℝ)) ≤ 800 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) + 200 := by
      linarith only [hm₁_ub]
    have h1 : (200 : ℝ) ≤ 200 * ((35 * c) ^ 4 * Real.sqrt (n : ℝ)) := by
      linarith only [hpow4_ge1]
    have h2 : (1000 : ℝ) * ((35 * c) ^ 4 * Real.sqrt (n : ℝ)) ≤
        3500 * 58 * ((35 * c) ^ 4 * Real.sqrt (n : ℝ)) := by
      linarith only [hpow4_nn]
    have h3 : 3500 * 58 * ((35 * c) ^ 4 * Real.sqrt (n : ℝ)) ≤
        3500 * c * (35 * c) ^ 4 * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith only [hc] : (58 : ℝ) ≤ c)
        (by positivity : 0 ≤ 3500 * ((35 * c) ^ 4 * Real.sqrt (n : ℝ)))
      linarith only [hmul]
    have hm₂_cast : (m₂ : ℝ) = 2 * (m₁ : ℝ) := by dsimp [m₂]; push_cast; ring
    linarith only [hm₂_cast, h0, h1, h2, h3, hpow4_sqrt_le]
  have hm₂_nat : 100 * m₂ ≤ n := by exact_mod_cast hm₂_le
  have hn'_pos : 1 ≤ n' := by dsimp [n']; omega
  have hn'_ge : 99 * (n : ℝ) ≤ 100 * (n' : ℝ) := by
    have : 99 * n ≤ 100 * n' := by dsimp [n']; omega
    exact_mod_cast this
  have hn'_eq : (n' : ℝ) = (n : ℝ) - 2 * (m₁ : ℝ) := by
    have hsub : m₂ ≤ n := by omega
    have hm₂_cast : (m₂ : ℝ) = 2 * (m₁ : ℝ) := by dsimp [m₂]; push_cast; ring
    dsimp [n']
    rw [Nat.cast_sub hsub, hm₂_cast]
  have hsqrt_n'_le : Real.sqrt (n' : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n m₂))
  have hdeg_bound : (n' : ℝ) + 28 * c ^ 2 * Real.sqrt (n' : ℝ) ≤
      (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) - 6 * (m₁ : ℝ) := by
    have hpow : (35 * c) ^ 4 = 35 ^ 4 * c ^ 4 := by ring
    have h4m1 : 4 * (m₁ : ℝ) ≤ 16 * 35 ^ 4 * c ^ 4 * Real.sqrt (n : ℝ) + 4 := by
      linarith only [hm₁_ub, hpow]
    have hc4_sqrt : 1 ≤ c ^ 4 * Real.sqrt (n : ℝ) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ c ^ 4 * Real.sqrt (n : ℝ) :=
          mul_le_mul (one_le_pow₀ hc1) hsqrt_ge1 (by norm_num) (by positivity)
    have hc2_le_c4 : c ^ 2 ≤ c ^ 4 := by
      calc c ^ 2 = c ^ 2 * 1 := by ring
        _ ≤ c ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc1) (by positivity)
        _ = c ^ 4 := by ring
    have h28 : 28 * c ^ 2 * Real.sqrt (n' : ℝ) ≤ 28 * c ^ 4 * Real.sqrt (n : ℝ) := by
      calc 28 * c ^ 2 * Real.sqrt (n' : ℝ)
          ≤ 28 * c ^ 2 * Real.sqrt (n : ℝ) := by gcongr
        _ ≤ 28 * c ^ 4 * Real.sqrt (n : ℝ) := by gcongr
    have hcoef : (16 * (35 : ℝ) ^ 4 + 28 + 4) * (c ^ 4 * Real.sqrt (n : ℝ)) ≤
        30 ^ 5 * (c ^ 4 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsum : 28 * c ^ 2 * Real.sqrt (n' : ℝ) + 4 * (m₁ : ℝ) ≤
        30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) := by
      linarith only [h28, h4m1, hc4_sqrt, hcoef]
    linarith only [hn'_eq, hsum]
  have h32m_bound : 15 * (m₁ : ℝ) + (1 + 30 * c⁻¹) * (n' : ℝ) ≤ (1 + 35 * c⁻¹) * (n : ℝ) := by
    have hm1_cinv : 13 * (m₁ : ℝ) ≤ 5 * c⁻¹ * (n : ℝ) := by
      have h13 : 13 * (m₁ : ℝ) ≤ 52 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) + 13 := by
        linarith only [hm₁_ub]
      have h65 : 52 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) + 13 ≤
          65 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) := by
        linarith only [hpow4_ge1]
      have hpow4_nn : 0 ≤ (35 * c) ^ 4 * Real.sqrt (n : ℝ) := by positivity
      have h5 : 65 * (35 * c) ^ 4 * Real.sqrt (n : ℝ) ≤
          5 * (3500 * (35 * c) ^ 4 * Real.sqrt (n : ℝ)) := by
        linarith only [hpow4_nn]
      linarith only [h13, h65, h5, hpow4_le_cinv_n]
    have hrem : 0 ≤ 60 * c⁻¹ * (m₁ : ℝ) := by positivity
    have hdiff : (1 + 35 * c⁻¹) * (n : ℝ) - (15 * (m₁ : ℝ) + (1 + 30 * c⁻¹) * (n' : ℝ)) =
        (5 * c⁻¹ * (n : ℝ) - 13 * (m₁ : ℝ)) + 60 * c⁻¹ * (m₁ : ℝ) := by
      rw [hn'_eq]; ring
    linarith only [hm1_cinv, hrem, hdiff]
  have hc6_le_n' : c ^ 6 ≤ (n' : ℝ) := by
    have hc5_le_B : c ^ 5 ≤ B := by
      calc c ^ 5 = 1 * c ^ 5 := (one_mul _).symm
        _ ≤ ((100 : ℝ) * 35 ^ 5) * c ^ 5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = B := by dsimp [B]; ring
    have hc10_le_n : c ^ 10 ≤ (n : ℝ) := by
      have h1 : (c ^ 5) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hc5_le_B 2
      have h2 : (c ^ 5) ^ 2 = c ^ 10 := by ring
      linarith only [h1, h2, hB_sq]
    have hc4_ge : (2 : ℝ) ≤ c ^ 4 := by
      have : (58 : ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
      linarith only [this, show (2 : ℝ) ≤ 58 ^ 4 by norm_num]
    have hc6_le_c10 : 100 * c ^ 6 ≤ 99 * c ^ 10 := by
      have hc6_nn : (0 : ℝ) ≤ c ^ 6 := by positivity
      calc 100 * c ^ 6 ≤ (99 * 2) * c ^ 6 := by linarith only [hc6_nn]
        _ ≤ (99 * c ^ 4) * c ^ 6 := by gcongr
        _ = 99 * c ^ 10 := by ring
    linarith only [hc6_le_c10, hc10_le_n, hn'_ge]
  have hc_le_rpow : c ≤ (n' : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpow :=
      Real.rpow_le_rpow (by positivity : 0 ≤ c ^ 6) hc6_le_n' (by norm_num : 0 ≤ (1 : ℝ) / 6)
    have hleft : (c ^ 6) ^ ((1 : ℝ) / 6) = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
      norm_num
    rwa [hleft] at hpow
  have hceil_le : Nat.ceil (1 / (2 * c⁻¹)) ≤ n' := by
    refine Nat.ceil_le.mpr ?_
    have h1 : 1 / (2 * c⁻¹) = c / 2 := by field_simp
    have hc_le_c6 : c ≤ c ^ 6 := by
      calc c = c * 1 := by ring
        _ ≤ c * c ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc1) hc_pos.le
        _ = c ^ 6 := by ring
    linarith only [h1, hc_le_c6, hc6_le_n', hc_pos]
  have htri_bound : (n : ℝ) / (35 * c) ^ 2 ≤ (c⁻¹ / 30) ^ 2 * (n' : ℝ) := by
    have h900 : 900 * (n : ℝ) ≤ 1225 * (n' : ℝ) := by linarith only [hn'_ge, hnr_pos]
    have hdiv : 900 * (n : ℝ) / (1102500 * c ^ 2) ≤ 1225 * (n' : ℝ) / (1102500 * c ^ 2) :=
      div_le_div_of_nonneg_right h900 (by positivity)
    have hl : 900 * (n : ℝ) / (1102500 * c ^ 2) = (n : ℝ) / (35 * c) ^ 2 := by
      field_simp; ring
    have hr : 1225 * (n' : ℝ) / (1102500 * c ^ 2) = (c⁻¹ / 30) ^ 2 * (n' : ℝ) := by
      field_simp; ring
    linarith only [hdiv, hl, hr]
  exact ⟨hn1, hk1, hm₁_pos, hm₂_nat, hn'_pos, by rw [hk_sq_eq]; exact hm₁_lb,
    hdeg_bound, h32m_bound, hc_le_rpow, hceil_le, htri_bound⟩

private theorem subset_U_of_disjoint_W {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P)
    {W : ZMod 6 → Finset V} {U : ZMod 3 → Finset V}
    (hunion : (Finset.univ.biUnion W) ∪ (Finset.univ.biUnion U) = Finset.univ)
    (hU_sub : ∀ j : ZMod 3, U j ⊆ P j) {S : Finset V} {j : ZMod 3}
    (hS_sub : S ⊆ P j) (hdisj : ∀ m : ZMod 6, Disjoint S (W m)) :
    S ⊆ U j := by
  intro v hv
  have hv_all : v ∈ (Finset.univ.biUnion W) ∪ (Finset.univ.biUnion U) :=
    hunion ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv_all with hvW | hvU
  · obtain ⟨m, -, hvm⟩ := Finset.mem_biUnion.mp hvW
    exact False.elim (Finset.disjoint_left.mp (hdisj m) hv hvm)
  · obtain ⟨j', -, hvj'⟩ := Finset.mem_biUnion.mp hvU
    have hj_eq : j' = j := hP.eq_of_mem_of_mem (hU_sub j' hvj') (hS_sub hv)
    exact hj_eq ▸ hvj'

end Helpers

/-! ### 2. Theorem A.1 and Stronger Weighted Partial Degree Form (`\eqref{eq:32m}`) -/

section PartialDegreeThreshold

/-- Stronger quantitative weighted partial-degree form (`\eqref{eq:32m}` in Appendix A): for every
`c ≥ 58`, `n ≥ partialDegreeThresholdN0 c`, and every `n`-balanced tripartite graph `G` with
`IsBalancedTripartiteWith G P n`, `(n : ℝ) + 30 ^ 5 * c ^ 4 * √n ≤ G.minDegree`, and
`(1 + 35 * c⁻¹) * n ≤ 2 * minOutDegree G P + 2 * minInDegree G P + max (minOutDegree G P)
(minInDegree G P)`, `G` contains a copy of `K_3(2)`. -/
theorem completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {n : ℕ} {c : ℝ}
    (hc : 58 ≤ c) (hn : partialDegreeThresholdN0 c ≤ n)
    (hP : IsBalancedTripartiteWith G P n)
    (hminDeg : (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ))
    (h32m : (1 + 35 * c⁻¹) * (n : ℝ) ≤
      2 * (minOutDegree G P : ℝ) + 2 * (minInDegree G P : ℝ) +
        (max (minOutDegree G P) (minInDegree G P) : ℝ)) :
    completeEquipartiteGraph 3 2 ⊑ G := by
  classical
  obtain ⟨hn1, hk1, hm₁_pos, hm₂_le, hn'_pos, hm₁_lb, hdeg_arith, h32m_arith,
      hc_rpow, hceil_le, htri_arith⟩ :=
    partialDegree_arith_params hc hn
  have hc_pos : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  by_cases hG_free : completeEquipartiteGraph 3 2 ⊑ G
  · exact hG_free
  have hfree : (completeEquipartiteGraph 3 2).Free G := hG_free
  let α : ℝ := 1 / (35 * c) ^ 2
  let k : ℝ := 2 * (35 * c) ^ 2
  let m₁ : ℕ := Nat.ceil (4 * (35 * c) ^ 4 * Real.sqrt (n : ℝ))
  let m₂ : ℕ := 2 * m₁
  let n' : ℕ := n - m₂
  have h2k_eq : 2 / k = α := by dsimp [k, α]; field_simp
  let Gtilde : SimpleGraph V := {
    Adj u v := G.Adj u v ∧ (edgeTriangleCount G u v : ℝ) ≤ α * (n : ℝ)
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeTriangleCount_comm]; exact h.2⟩⟩
    loopless := ⟨fun v h ↦ G.ne_of_adj h.1 rfl⟩
  }
  let : DecidableRel Gtilde.Adj := Classical.decRel Gtilde.Adj
  have hGtilde_le : Gtilde ≤ G := fun _ _ h ↦ h.1
  have hP_tilde : IsBalancedTripartiteWith Gtilde P n := hP.mono hGtilde_le
  let lossOut : V → ℕ := fun v ↦ outDegree G P v - outDegree Gtilde P v
  let lossIn : V → ℕ := fun v ↦ inDegree G P v - inDegree Gtilde P v
  have hm₁_le_P : ∀ i : ZMod 3, m₁ ≤ #(P i) := fun i ↦ by rw [hP.2 i]; omega
  have hlossOut_le : ∀ {i : ZMod 3} {v : V}, v ∈ P i →
      lossOut v ≤ #(heavyOutNeighbors G P n (2 / k) v) := fun {i v} hv ↦ by
    have hsub : outNeighbors Gtilde P v ⊆ outNeighbors G P v := fun w hw ↦ by
      rw [mem_outNeighbors_of_mem hP_tilde.1 hv] at hw
      rw [mem_outNeighbors_of_mem hP.1 hv]
      exact ⟨hw.1.1, hw.2⟩
    have hsdiff_sub : outNeighbors G P v \ outNeighbors Gtilde P v ⊆
        heavyOutNeighbors G P n (2 / k) v := fun w hw ↦ by
      rw [Finset.mem_sdiff, mem_outNeighbors_of_mem hP.1 hv,
        mem_outNeighbors_of_mem hP_tilde.1 hv] at hw
      rw [mem_heavyOutNeighbors_iff, mem_outNeighbors_of_mem hP.1 hv]
      refine ⟨hw.1, ?_⟩
      have hnot_adj : ¬ Gtilde.Adj v w := fun ha ↦ hw.2 ⟨ha, hw.1.2⟩
      have hgt : α * (n : ℝ) < (edgeTriangleCount G v w : ℝ) := by
        by_contra hle; rw [not_lt] at hle; exact hnot_adj ⟨hw.1.1, hle⟩
      rw [h2k_eq]; exact hgt.le
    dsimp only [lossOut]
    rw [outDegree_def, outDegree_def, ← Finset.card_sdiff_of_subset hsub]
    exact Finset.card_le_card hsdiff_sub
  have hlossIn_le : ∀ {i : ZMod 3} {v : V}, v ∈ P i →
      lossIn v ≤ #(heavyInNeighbors G P n (2 / k) v) := fun {i v} hv ↦ by
    have hsub : inNeighbors Gtilde P v ⊆ inNeighbors G P v := fun w hw ↦ by
      rw [mem_inNeighbors_of_mem hP_tilde.1 hv] at hw
      rw [mem_inNeighbors_of_mem hP.1 hv]
      exact ⟨hw.1.1, hw.2⟩
    have hsdiff_sub : inNeighbors G P v \ inNeighbors Gtilde P v ⊆
        heavyInNeighbors G P n (2 / k) v := fun w hw ↦ by
      rw [Finset.mem_sdiff, mem_inNeighbors_of_mem hP.1 hv,
        mem_inNeighbors_of_mem hP_tilde.1 hv] at hw
      rw [mem_heavyInNeighbors_iff, mem_inNeighbors_of_mem hP.1 hv]
      refine ⟨hw.1, ?_⟩
      have hnot_adj : ¬ Gtilde.Adj v w := fun ha ↦ hw.2 ⟨ha, hw.1.2⟩
      have hgt : α * (n : ℝ) < (edgeTriangleCount G v w : ℝ) := by
        by_contra hle; rw [not_lt] at hle; exact hnot_adj ⟨hw.1.1, hle⟩
      rw [h2k_eq]; exact hgt.le
    dsimp only [lossIn]
    rw [inDegree_def, inDegree_def, ← Finset.card_sdiff_of_subset hsub]
    exact Finset.card_le_card hsdiff_sub
  have hex_Spos : ∀ i : ZMod 3, ∃ S ⊆ P i, #S = m₁ ∧
      ∀ v ∈ P i \ S, outDegree G P v ≤ outDegree Gtilde P v + m₁ := fun i ↦ by
    obtain ⟨S, hSP, hScard, hmax⟩ := exists_max_subset_card_eq (P i) (hm₁_le_P i) lossOut
    refine ⟨S, hSP, hScard, fun v hv ↦ ?_⟩
    by_contra hgt
    have hm₁_v : m₁ ≤ lossOut v := by dsimp [lossOut]; omega
    have hlt := card_heavyOutNeighbors_subset_lt_of_free hfree hn1 hP hk1 hSP fun u hu ↦ by
      have hu_ge : m₁ ≤ lossOut u := hm₁_v.trans (hmax v hv u hu)
      have hu_heavy : (m₁ : ℝ) ≤ (#(heavyOutNeighbors G P n (2 / k) u) : ℝ) := by
        exact_mod_cast hu_ge.trans (hlossOut_le (hSP hu))
      exact hm₁_lb.trans hu_heavy
    have hS_real : (#S : ℝ) = (m₁ : ℝ) := by exact_mod_cast hScard
    linarith
  have hex_Sneg : ∀ i : ZMod 3, ∃ S ⊆ P i, #S = m₁ ∧
      ∀ v ∈ P i \ S, inDegree G P v ≤ inDegree Gtilde P v + m₁ := fun i ↦ by
    obtain ⟨S, hSP, hScard, hmax⟩ := exists_max_subset_card_eq (P i) (hm₁_le_P i) lossIn
    refine ⟨S, hSP, hScard, fun v hv ↦ ?_⟩
    by_contra hgt
    have hm₁_v : m₁ ≤ lossIn v := by dsimp [lossIn]; omega
    have hlt := card_heavyInNeighbors_subset_lt_of_free hfree hn1 hP hk1 hSP fun u hu ↦ by
      have hu_ge : m₁ ≤ lossIn u := hm₁_v.trans (hmax v hv u hu)
      have hu_heavy : (m₁ : ℝ) ≤ (#(heavyInNeighbors G P n (2 / k) u) : ℝ) := by
        exact_mod_cast hu_ge.trans (hlossIn_le (hSP hu))
      exact hm₁_lb.trans hu_heavy
    have hS_real : (#S : ℝ) = (m₁ : ℝ) := by exact_mod_cast hScard
    linarith
  choose Spos hSpos_sub hSpos_card hSpos_deg using hex_Spos
  choose Sneg hSneg_sub hSneg_card hSneg_deg using hex_Sneg
  have hex_Shat : ∀ i : ZMod 3, ∃ S ⊆ P i, #S = m₂ ∧ Spos i ⊆ S ∧ Sneg i ⊆ S := fun i ↦ by
    have hU_sub : Spos i ∪ Sneg i ⊆ P i := Finset.union_subset (hSpos_sub i) (hSneg_sub i)
    have hU_card : #(Spos i ∪ Sneg i) ≤ m₂ := by
      have := (Finset.card_union_le (Spos i) (Sneg i)).trans_eq (by rw [hSpos_card i, hSneg_card i])
      dsimp [m₂]; omega
    have hrem_card : m₂ - #(Spos i ∪ Sneg i) ≤ #(P i \ (Spos i ∪ Sneg i)) := by
      rw [Finset.card_sdiff_of_subset hU_sub, hP.2 i]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem_card
    refine ⟨(Spos i ∪ Sneg i) ∪ T, Finset.union_subset hU_sub (hT_sub.trans Finset.sdiff_subset),
      ?_, Finset.subset_union_left.trans' Finset.subset_union_left,
      Finset.subset_union_left.trans' Finset.subset_union_right⟩
    have hdisj : Disjoint (Spos i ∪ Sneg i) T := Finset.disjoint_left.mpr fun x hx hxt ↦
      (Finset.mem_sdiff.mp (hT_sub hxt)).2 hx
    rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
  choose Shat hShat_sub hShat_card hSpos_in hSneg_in using hex_Shat
  let G' : SimpleGraph (deletedVerts P Shat) := Gtilde.induce (deletedVerts P Shat : Set V)
  let P' : ZMod 3 → Finset (deletedVerts P Shat) := inducedTripartition P Shat
  have hP' : IsBalancedTripartiteWith G' P' n' :=
    hP_tilde.induce_deletedVerts hShat_sub hShat_card
  have hne' : Nonempty (deletedVerts P Shat) := hP'.nonempty_verts hn'_pos
  have hv_rem : ∀ v' : deletedVerts P Shat,
      outDegree G P v'.1 ≤ outDegree G' P' v' + 3 * m₁ ∧
      inDegree G P v'.1 ≤ inDegree G' P' v' + 3 * m₁ ∧
      G.degree v'.1 ≤ G'.degree v' + 6 * m₁ := fun v' ↦ by
    obtain ⟨i, hi, hnot_Shat⟩ := mem_deletedVerts_iff.mp v'.2
    have hnot_pos : v'.1 ∈ P i \ Spos i :=
      Finset.mem_sdiff.mpr ⟨hi, fun h ↦ hnot_Shat (hSpos_in i h)⟩
    have hnot_neg : v'.1 ∈ P i \ Sneg i :=
      Finset.mem_sdiff.mpr ⟨hi, fun h ↦ hnot_Shat (hSneg_in i h)⟩
    have hG_out := hSpos_deg i v'.1 hnot_pos
    have hG_in := hSneg_deg i v'.1 hnot_neg
    have hG'_out := outDegree_sub_le_outDegree_induce_deletedVerts hP_tilde.1
      (fun j ↦ (hShat_card j).le) v'
    have hG'_in := inDegree_sub_le_inDegree_induce_deletedVerts hP_tilde.1
      (fun j ↦ (hShat_card j).le) v'
    have hG_deg := outDegree_add_inDegree_eq_degree hP.1 v'.1
    have hG'_deg := outDegree_add_inDegree_eq_degree hP'.1 v'
    dsimp only [G', P', m₂] at *
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hG'_minDeg : (n' : ℝ) + 28 * c ^ 2 * Real.sqrt (n' : ℝ) ≤ (G'.minDegree : ℝ) := by
    obtain ⟨v', hv'⟩ := G'.exists_minimal_degree_vertex
    have h1 : G.minDegree ≤ G'.minDegree + 6 * m₁ := by
      have hmin := G.minDegree_le_degree v'.1
      have hv3 := (hv_rem v').2.2
      omega
    have h1_real : (G.minDegree : ℝ) - 6 * (m₁ : ℝ) ≤ (G'.minDegree : ℝ) := by
      have : (G.minDegree : ℝ) ≤ (G'.minDegree : ℝ) + 6 * (m₁ : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  have hG'_minOut : minOutDegree G P ≤ minOutDegree G' P' + 3 * m₁ := by
    obtain ⟨v', hv'⟩ := exists_outDegree_eq_minOutDegree G' P'
    have h1 := minOutDegree_le_outDegree G P v'.1
    have h2 := (hv_rem v').1
    omega
  have hG'_minIn : minInDegree G P ≤ minInDegree G' P' + 3 * m₁ := by
    obtain ⟨v', hv'⟩ := exists_inDegree_eq_minInDegree G' P'
    have h1 := minInDegree_le_inDegree G P v'.1
    have h2 := (hv_rem v').2.1
    omega
  let Pdir : ZMod 3 → Finset (deletedVerts P Shat) :=
    if minInDegree G' P' ≤ minOutDegree G' P' then P' else reverseTripartition P'
  have hPdir : IsBalancedTripartiteWith G' Pdir n' := by
    dsimp only [Pdir]; split_ifs
    exacts [hP', hP'.reverse]
  have hPdir_in_le_out : minInDegree G' Pdir ≤ minOutDegree G' Pdir := by
    dsimp only [Pdir]; split_ifs with h
    · exact h
    · rw [minInDegree_reverseTripartition, minOutDegree_reverseTripartition]; omega
  have hPdir_32m : (n' : ℝ) + 30 * c⁻¹ * (n' : ℝ) ≤
      3 * (minOutDegree G' Pdir : ℝ) + 2 * (minInDegree G' Pdir : ℝ) := by
    have hmax_dir :
        3 * (minOutDegree G' Pdir : ℝ) + 2 * (minInDegree G' Pdir : ℝ) =
        2 * (minOutDegree G' P' : ℝ) + 2 * (minInDegree G' P' : ℝ) +
          (max (minOutDegree G' P') (minInDegree G' P') : ℝ) := by
      dsimp only [Pdir]; split_ifs with h
      · rw [max_eq_left (Nat.cast_le.mpr h)]; ring
      · rw [minOutDegree_reverseTripartition, minInDegree_reverseTripartition,
          max_eq_right (Nat.cast_le.mpr (le_of_not_ge h))]
        ring
    have ho : (minOutDegree G P : ℝ) ≤ (minOutDegree G' P' : ℝ) + 3 * (m₁ : ℝ) := by
      exact_mod_cast hG'_minOut
    have hi : (minInDegree G P : ℝ) ≤ (minInDegree G' P' : ℝ) + 3 * (m₁ : ℝ) := by
      exact_mod_cast hG'_minIn
    have hmax_G : (max (minOutDegree G P) (minInDegree G P) : ℝ) ≤
        (max (minOutDegree G' P') (minInDegree G' P') : ℝ) + 3 * (m₁ : ℝ) :=
      max_le
        (by linarith only [ho, le_max_left (minOutDegree G' P' : ℝ) (minInDegree G' P')])
        (by linarith only [hi, le_max_right (minOutDegree G' P' : ℝ) (minInDegree G' P')])
    linarith
  have hnr'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos
  have hG'_tri : ∀ ⦃u v : deletedVerts P Shat⦄, G'.Adj u v →
      (edgeTriangleCount G' u v : ℝ) ≤ (c⁻¹ / 30) ^ 2 * (n' : ℝ) := fun u v huv ↦ by
    have hle1 : (edgeTriangleCount G' u v : ℝ) ≤ (edgeTriangleCount Gtilde u.1 v.1 : ℝ) := by
      exact_mod_cast edgeTriangleCount_induce_le Gtilde (deletedVerts P Shat : Set V) u v
    have hle2 : (edgeTriangleCount Gtilde u.1 v.1 : ℝ) ≤ (edgeTriangleCount G u.1 v.1 : ℝ) := by
      exact_mod_cast edgeTriangleCount_mono hGtilde_le u.1 v.1
    have hadj_t : Gtilde.Adj u.1 v.1 := huv
    have hle3 : (edgeTriangleCount G u.1 v.1 : ℝ) ≤ α * (n : ℝ) := hadj_t.2
    have hαn_eq : α * (n : ℝ) = (n : ℝ) / (35 * c) ^ 2 := by dsimp [α]; ring
    linarith
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hn'_le_minDeg : n' ≤ G'.minDegree := by
    exact_mod_cast (by
      have h0 : 0 ≤ 28 * c ^ 2 * Real.sqrt (n' : ℝ) := by positivity
      linarith : (n' : ℝ) ≤ (G'.minDegree : ℝ))
  have hPdir_out_ge : 2 * c⁻¹ * (n' : ℝ) ≤ (minOutDegree G' Pdir : ℝ) := by
    have hin_le : (minInDegree G' Pdir : ℝ) ≤ (minOutDegree G' Pdir : ℝ) := by
      exact_mod_cast hPdir_in_le_out
    have h5_ge : (n' : ℝ) + 30 * c⁻¹ * (n' : ℝ) ≤ 5 * (minOutDegree G' Pdir : ℝ) := by linarith
    have hc_le10 : 10 * c⁻¹ ≤ 1 := by
      have h1 : 10 ≤ c := by linarith
      exact (div_le_one hc_pos).mpr h1 |>.trans_eq' (by ring)
    have hmul : 2 * c⁻¹ ≤ (1 : ℝ) / 5 := by linarith
    have : 5 * (2 * c⁻¹ * (n' : ℝ)) ≤ (n' : ℝ) := by nlinarith
    linarith
  obtain ⟨W, U, hW_pair, _, hWU_disj, hunion, hWU_sub, hW_card, hW_deg, hW_oi⟩ :=
    exists_c6BlowupPartition hc_inv_pos hceil_le hPdir hn'_le_minDeg hPdir_out_ge hG'_tri
  have hcontain' : completeEquipartiteGraph 3 2 ⊑ G' := by
    by_cases hbig : ((n' : ℝ) + 26 * c⁻¹ * (n' : ℝ)) / 3 ≤ (minOutDegree G' Pdir : ℝ)
    · refine completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups hPdir hc1 hc_rpow
        hG'_minDeg (Nat.zero_le _) (by linarith)
        (fun i ↦ (hWU_sub i).1) (fun _ ↦ Finset.empty_subset _)
        hW_pair (fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _)
        (fun _ _ ↦ Finset.disjoint_empty_right _) hW_card
        (fun _ ↦ ⟨by rw [Finset.card_empty, sub_le_self_iff]; positivity,
          by rw [Finset.card_empty]; exact le_add_of_nonneg_right (by positivity)⟩)
        (fun i w hw ↦ ⟨(hW_deg i w hw).1, (hW_deg i w hw).2.1,
          by rw [Finset.card_empty, degreeIn_empty, sub_le_self_iff]; positivity,
          by rw [Finset.card_empty, degreeIn_empty, sub_le_self_iff]; positivity⟩)
        (fun _ _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    · rw [not_le] at hbig
      have hminIn_ge : 2 * c⁻¹ * (n' : ℝ) ≤ (minOutDegree G' (reverseTripartition Pdir) : ℝ) := by
        rw [minOutDegree_reverseTripartition]
        linarith
      obtain ⟨W', U', hW'_pair, _, _, hunion', hW'U'_sub, hW'_card, hW'_deg, hW'_oi⟩ :=
        exists_c6BlowupPartition hc_inv_pos hceil_le hPdir.reverse hn'_le_minDeg hminIn_ge hG'_tri
      let X : ZMod 6 → Finset (deletedVerts P Shat) := fun i ↦ W' (2 - i)
      have hX_sub : ∀ i : ZMod 6, X i ⊆ Pdir (modThreeOfSix i) := fun i ↦ by
        have hsub := (hW'U'_sub (2 - i)).1
        rw [reverseTripartition_apply, two_sub_modThreeOfSix_two_sub] at hsub
        exact hsub
      have hdisj_X : (Set.univ : Set (ZMod 6)).PairwiseDisjoint X := fun i₁ _ i₂ _ hne ↦
        hW'_pair (Set.mem_univ (2 - i₁)) (Set.mem_univ (2 - i₂)) fun heq ↦ hne (by
          have := congrArg (fun z : ZMod 6 ↦ 2 - z) heq
          simpa using this)
      have hdisj_WX : ∀ i k : ZMod 6, Disjoint (W i) (X k) := fun i k ↦
        Finset.disjoint_left.mpr fun v hvi hvk ↦ by
          have h1 := (hW_oi i v hvi).1
          have h2 := (hW'_oi (2 - k) v hvk).2
          rw [minOutDegree_reverseTripartition, inDegree_reverseTripartition] at h2
          have hin_le : (minInDegree G' Pdir : ℝ) ≤ (minOutDegree G' Pdir : ℝ) := by
            exact_mod_cast hPdir_in_le_out
          have hlt58 : (n' : ℝ) < 58 * c⁻¹ * (n' : ℝ) := by linarith
          have hmul : c * (n' : ℝ) < c * (58 * c⁻¹ * (n' : ℝ)) :=
            mul_lt_mul_of_pos_left hlt58 hc_pos
          have hrhs : c * (58 * c⁻¹ * (n' : ℝ)) = 58 * (n' : ℝ) := by field_simp
          rw [hrhs] at hmul
          have hc58 : 58 * (n' : ℝ) ≤ c * (n' : ℝ) := by gcongr
          linarith
      have hU_sub : ∀ j : ZMod 3, U j ⊆ Pdir j := fun j ↦ by
        have h1 := (hWU_sub (j.val : ZMod 6)).2
        rwa [modThreeOfSix_val_cast] at h1
      have hU'_sub : ∀ j : ZMod 3, U' j ⊆ reverseTripartition Pdir j := fun j ↦ by
        have h1 := (hW'U'_sub (j.val : ZMod 6)).2
        rwa [modThreeOfSix_val_cast] at h1
      have hX_sub_U : ∀ k : ZMod 6, X k ⊆ U (modThreeOfSix k) := fun k ↦
        subset_U_of_disjoint_W hPdir.1 hunion hU_sub (hX_sub k) fun m ↦ (hdisj_WX m k).symm
      have hW_sub_U' : ∀ k : ZMod 6, W k ⊆ U' (2 - modThreeOfSix k) := fun k ↦ by
        refine subset_U_of_disjoint_W hPdir.1.reverse hunion' hU'_sub ?_ fun m' ↦ ?_
        · simpa [reverseTripartition_apply] using (hWU_sub k).1
        · simpa [X] using hdisj_WX k (2 - m')
      have hW_deg' : ∀ i : ZMod 6, ∀ w ∈ W i,
          ((#(W (i - 1)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' w (W (i - 1)) : ℝ)) ∧
          ((#(W (i + 1)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' w (W (i + 1)) : ℝ)) ∧
          ((#(X (i - 1)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' w (X (i - 1)) : ℝ)) ∧
          ((#(X (i - 4)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' w (X (i - 4)) : ℝ)) := by
        intro i w hw
        have hdeg := hW_deg i w hw
        have hX4 : X (i - 4) ⊆ U (modThreeOfSix (i - 1)) := by
          simpa [modThreeOfSix_sub_four] using hX_sub_U (i - 4)
        exact ⟨hdeg.1, hdeg.2.1,
          sub_le_degreeIn_of_subset G' w (hX_sub_U (i - 1)) hdeg.2.2.1,
          sub_le_degreeIn_of_subset G' w hX4 hdeg.2.2.1⟩
      have hX_deg' : ∀ i : ZMod 6, ∀ x ∈ X i,
          ((#(X (i - 1)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' x (X (i - 1)) : ℝ)) ∧
          ((#(X (i + 1)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' x (X (i + 1)) : ℝ)) ∧
          ((#(W (i + 1)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' x (W (i + 1)) : ℝ)) ∧
          ((#(W (i + 4)) : ℝ) - c⁻¹ * (n' : ℝ) ≤ (degreeIn G' x (W (i + 4)) : ℝ)) := by
        intro i x hx
        have hdeg := hW'_deg (2 - i) x hx
        have hm1 : X (i - 1) = W' ((2 - i) + 1) := by dsimp [X]; ring_nf
        have hp1 : X (i + 1) = W' ((2 - i) - 1) := by dsimp [X]; ring_nf
        have hW1 : W (i + 1) ⊆ U' (modThreeOfSix ((2 - i) - 1)) :=
          (two_sub_modThreeOfSix_add_one i) ▸ hW_sub_U' (i + 1)
        have hW4 : W (i + 4) ⊆ U' (modThreeOfSix ((2 - i) - 1)) :=
          (two_sub_modThreeOfSix_add_four i) ▸ hW_sub_U' (i + 4)
        refine ⟨?_, ?_,
          sub_le_degreeIn_of_subset G' x hW1 hdeg.2.2.1,
          sub_le_degreeIn_of_subset G' x hW4 hdeg.2.2.1⟩
        · rw [hm1]; exact hdeg.2.1
        · rw [hp1]; exact hdeg.1
      have hX_card' : ∀ i : ZMod 6,
          (minInDegree G' Pdir : ℝ) - c⁻¹ * (n' : ℝ) ≤ (#(X i) : ℝ) ∧
          (#(X i) : ℝ) ≤ (minInDegree G' Pdir : ℝ) + c⁻¹ * (n' : ℝ) := fun i ↦ by
        simpa [X, minOutDegree_reverseTripartition] using hW'_card (2 - i)
      have hPdir_26 : (n' : ℝ) + 26 * c⁻¹ * (n' : ℝ) ≤
          3 * (minOutDegree G' Pdir : ℝ) + 2 * (minInDegree G' Pdir : ℝ) := by
        have hpos : 0 ≤ c⁻¹ * (n' : ℝ) := by positivity
        linarith only [hPdir_32m, hpos]
      exact completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups hPdir hc1 hc_rpow
        hG'_minDeg hPdir_in_le_out hPdir_26 (fun i ↦ (hWU_sub i).1) hX_sub
        hW_pair hdisj_X hdisj_WX hW_card hX_card' hW_deg' hX_deg'
  obtain ⟨f⟩ := hcontain'
  exact False.elim (hfree ⟨⟨⟨fun p ↦ (f p).1, fun h ↦ hGtilde_le (f.toHom.map_adj h)⟩,
    fun _ _ h ↦ f.injective (Subtype.ext h)⟩⟩)

/-- Asymptotic weighted partial-degree form (`\eqref{eq:32m}` in Appendix A): for every `c ≥ 58`,
there exists `n₀ : ℕ` such that every `n`-balanced tripartite graph `G` (`n₀ ≤ n`) with
`G.minDegree ≥ n + 30 ^ 5 * c ^ 4 * √n` and
`2 * minOutDegree G P + 2 * minInDegree G P + max (minOutDegree G P) (minInDegree G P) ≥
(1 + 35 * c⁻¹) * n` contains `K_3(2)`. -/
theorem eventually_completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree.{u}
    {c : ℝ} (hc : 58 ≤ c) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {P : ZMod 3 → Finset V},
        IsBalancedTripartiteWith G P n →
        (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) →
        (1 + 35 * c⁻¹) * (n : ℝ) ≤
          2 * (minOutDegree G P : ℝ) + 2 * (minInDegree G P : ℝ) +
            (max (minOutDegree G P) (minInDegree G P) : ℝ) →
        completeEquipartiteGraph 3 2 ⊑ G :=
  ⟨partialDegreeThresholdN0 c, fun _ hn _ _ _ G _ _ hP hminDeg h32m ↦
    completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree G hc hn hP
      hminDeg h32m⟩

/-- Theorem A.1 (`\label{theorem: partial degree}` in Appendix A): for every `c ≥ 58`, there
exists `n₀ : ℕ` such that every `n`-balanced tripartite graph `G` (`n₀ ≤ n`) with
`G.minDegree ≥ n + 30 ^ 5 * c ^ 4 * √n` and `minPartialDegree G P ≥ (1 / 5 + 7 / c) * n`
contains `K_3(2)`. -/
theorem eventually_completeEquipartiteGraph_three_two_isContained_of_minPartialDegree.{u}
    {c : ℝ} (hc : 58 ≤ c) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {P : ZMod 3 → Finset V},
        IsBalancedTripartiteWith G P n →
        (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) →
        ((1 : ℝ) / 5 + 7 / c) * (n : ℝ) ≤ (minPartialDegree G P : ℝ) →
        completeEquipartiteGraph 3 2 ⊑ G := by
  refine ⟨partialDegreeThresholdN0 c, fun n hn V _ _ G _ P hP hminDeg hpart ↦ ?_⟩
  refine completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree G hc hn hP
    hminDeg ?_
  have hpart_min : minPartialDegree G P = min (minOutDegree G P) (minInDegree G P) :=
    hP.1.minPartialDegree_eq_min
  have hmin_out : (minPartialDegree G P : ℝ) ≤ (minOutDegree G P : ℝ) := by
    exact_mod_cast hpart_min ▸ min_le_left _ _
  have hmin_in : (minPartialDegree G P : ℝ) ≤ (minInDegree G P : ℝ) := by
    exact_mod_cast hpart_min ▸ min_le_right _ _
  have hmin_max : (minPartialDegree G P : ℝ) ≤
      (max (minOutDegree G P) (minInDegree G P) : ℝ) := by
    exact_mod_cast hpart_min ▸ (min_le_left _ _).trans (le_max_left _ _)
  have h5_eq : 5 * ((1 : ℝ) / 5 + 7 / c) = 1 + 35 * c⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have h5_le : 5 * (minPartialDegree G P : ℝ) ≤
      2 * (minOutDegree G P : ℝ) + 2 * (minInDegree G P : ℝ) +
        (max (minOutDegree G P) (minInDegree G P) : ℝ) := by linarith
  nlinarith

end PartialDegreeThreshold

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private def witnessPart6 (m : ℕ) {n : ℕ} (x : Fin 3 × Fin n) : ZMod 6 :=
  if x.2.val < m then (x.1.val : ZMod 6) else (x.1.val : ZMod 6) + 3

private theorem modThreeOfSix_witnessPart6 (m : ℕ) {n : ℕ} (x : Fin 3 × Fin n) :
    modThreeOfSix (witnessPart6 m x) = (x.1.val : ZMod 3) := by
  have h1 : ∀ a : Fin 3, modThreeOfSix (a.val : ZMod 6) = (a.val : ZMod 3) := by decide
  have h2 : ∀ a : Fin 3, modThreeOfSix ((a.val : ZMod 6) + 3) = (a.val : ZMod 3) := by decide
  dsimp only [witnessPart6]
  split_ifs
  · exact h1 x.1
  · exact h2 x.1

private theorem witnessPart6_eq_iff (m : ℕ) {n : ℕ} (x : Fin 3 × Fin n) (i : ZMod 6) :
    witnessPart6 m x = i ↔
      (x.1.val : ZMod 3) = modThreeOfSix i ∧ (x.2.val < m ↔ i.val < 3) := by
  have h1 : ∀ (a : Fin 3) (i : ZMod 6),
      ((a.val : ZMod 6) = i ↔ (a.val : ZMod 3) = modThreeOfSix i ∧ i.val < 3) := by decide
  have h2 : ∀ (a : Fin 3) (i : ZMod 6),
      ((a.val : ZMod 6) + 3 = i ↔ (a.val : ZMod 3) = modThreeOfSix i ∧ ¬ i.val < 3) := by
    decide
  dsimp only [witnessPart6]
  split_ifs with hx
  · simp [h1 x.1 i, hx]
  · simp [h2 x.1 i, hx]

private def witnessDirAdj (n m t : ℕ) (x y : Fin 3 × Fin n) : Prop :=
  (y.1.val : ZMod 3) = (x.1.val : ZMod 3) + 1 ∧
    (2 * m ≤ x.2.val ∨
      (y.2.val < 2 * m ∧ witnessPart6 m y = witnessPart6 m x + 1) ∨
      (2 * m ≤ y.2.val ∧ y.2.val < 2 * m + t))

private instance instDecidableWitnessDirAdj (n m t : ℕ) :
    DecidableRel (witnessDirAdj n m t) := fun _ _ ↦
  inferInstanceAs <| Decidable (_ ∧ _)

private def witnessGraph (n m t : ℕ) : SimpleGraph (Fin 3 × Fin n) where
  Adj x y := witnessDirAdj n m t x y ∨ witnessDirAdj n m t y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    have h1 : ∀ a : Fin 3, (a.val : ZMod 3) ≠ (a.val : ZMod 3) + 1 := by decide
    rcases h with h | h <;> exact h1 x.1 h.1⟩

private instance instDecidableRelWitnessGraphAdj (n m t : ℕ) :
    DecidableRel (witnessGraph n m t).Adj := fun _ _ ↦
  inferInstanceAs <| Decidable (witnessDirAdj n m t _ _ ∨ _)

private theorem card_fin_filter_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter fun k ↦ a ≤ k.val ∧ k.val < b) = b - a := by
  refine (Finset.card_bij
    (fun k hk ↦ (⟨k.val - a, by rw [Finset.mem_filter] at hk; omega⟩ : Fin (b - a)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin _)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter] at hk₁ hk₂
    have hv : k₁.val - a = k₂.val - a := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j _
    have hj := j.isLt
    refine ⟨⟨a + j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩

private theorem card_fin_filter_two_intervals {n a b c d : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdn : d ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter fun k ↦
      (a ≤ k.val ∧ k.val < b) ∨ (c ≤ k.val ∧ k.val < d)) = (b - a) + (d - c) := by
  have hsplit : ((Finset.univ : Finset (Fin n)).filter fun k ↦
      (a ≤ k.val ∧ k.val < b) ∨ (c ≤ k.val ∧ k.val < d)) =
      ((Finset.univ : Finset (Fin n)).filter fun k ↦ a ≤ k.val ∧ k.val < b) ∪
        ((Finset.univ : Finset (Fin n)).filter fun k ↦ c ≤ k.val ∧ k.val < d) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter fun k ↦ a ≤ k.val ∧ k.val < b)
      ((Finset.univ : Finset (Fin n)).filter fun k ↦ c ≤ k.val ∧ k.val < d) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_filter] at hk1 hk2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    card_fin_filter_Ico hab (hbc.trans (hcd.trans hdn)), card_fin_filter_Ico hcd hdn]

private theorem fin_three_eq_of_zmod_cast {a₁ a₂ : Fin 3}
    (h : (a₁.val : ZMod 3) = (a₂.val : ZMod 3)) : a₁ = a₂ := by decide +revert

private theorem card_pair_filter_fst_eq {n : ℕ} (j : ZMod 3) (Q : Fin n → Prop)
    [DecidablePred Q]
    [DecidablePred fun x : Fin 3 × Fin n ↦ (x.1.val : ZMod 3) = j ∧ Q x.2] :
    #((Finset.univ : Finset (Fin 3 × Fin n)).filter fun x ↦ (x.1.val : ZMod 3) = j ∧ Q x.2) =
      #((Finset.univ : Finset (Fin n)).filter Q) := by
  let a₀ : Fin 3 := ⟨j.val, j.val_lt⟩
  have ha₀ : (a₀.val : ZMod 3) = j := ZMod.natCast_zmod_val j
  refine Finset.card_bij (fun x _ ↦ x.2)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun k hk ↦ ⟨(a₀, k), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha₀, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
  rw [Finset.mem_filter] at hx₁ hx₂
  exact Prod.ext (fin_three_eq_of_zmod_cast (hx₁.2.1.trans hx₂.2.1.symm)) heq

private theorem witnessPart6_add_one_aux (a b : Fin 3) (bx by' : Bool)
    (hmod : (b.val : ZMod 3) = (a.val : ZMod 3) + 1) :
    (if by' then (b.val : ZMod 6) else (b.val : ZMod 6) + 3) =
        (if bx then (a.val : ZMod 6) else (a.val : ZMod 6) + 3) + 1 ↔
      by' = (if a.val = 2 then !bx else bx) := by
  decide +revert

private theorem witnessPart6_pred_aux (a b : Fin 3) (bx by' : Bool)
    (hmod : (b.val : ZMod 3) = (a.val : ZMod 3) - 1) :
    (if bx then (a.val : ZMod 6) else (a.val : ZMod 6) + 3) =
        (if by' then (b.val : ZMod 6) else (b.val : ZMod 6) + 3) + 1 ↔
      by' = (if a.val = 0 then !bx else bx) := by
  decide +revert

private theorem witnessPart6_succ_iff (m : ℕ) {n : ℕ} (x y : Fin 3 × Fin n)
    (hmod : (y.1.val : ZMod 3) = (x.1.val : ZMod 3) + 1) :
    witnessPart6 m y = witnessPart6 m x + 1 ↔
      decide (y.2.val < m) =
        (if x.1.val = 2 then !decide (x.2.val < m) else decide (x.2.val < m)) := by
  have h := witnessPart6_add_one_aux x.1 y.1 (decide (x.2.val < m)) (decide (y.2.val < m)) hmod
  by_cases hx : x.2.val < m <;> by_cases hy : y.2.val < m <;>
    simpa [witnessPart6, hx, hy] using h

private theorem witnessPart6_pred_iff (m : ℕ) {n : ℕ} (x y : Fin 3 × Fin n)
    (hmod : (y.1.val : ZMod 3) = (x.1.val : ZMod 3) - 1) :
    witnessPart6 m x = witnessPart6 m y + 1 ↔
      decide (y.2.val < m) =
        (if x.1.val = 0 then !decide (x.2.val < m) else decide (x.2.val < m)) := by
  have h := witnessPart6_pred_aux x.1 y.1 (decide (x.2.val < m)) (decide (y.2.val < m)) hmod
  by_cases hx : x.2.val < m <;> by_cases hy : y.2.val < m <;>
    simpa [witnessPart6, hx, hy] using h

private theorem minOutDegree_completeEquipartiteGraph_three (n : ℕ) :
    (minOutDegree (completeEquipartiteGraph 3 n)) (equipartiteTripartition n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin 3 × Fin 0) := inferInstance
    simp [minOutDegree_def]
  · have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
    have hB := isBalancedTripartiteWith_completeEquipartiteGraph_three n
    have hout : ∀ v : Fin 3 × Fin n,
        (outDegree (completeEquipartiteGraph 3 n)) (equipartiteTripartition n) v = n := fun v ↦ by
      rw [outDegree_of_mem hB.1 (mem_equipartiteTripartition_iff.mpr rfl), degreeIn_def]
      have hinter : (completeEquipartiteGraph 3 n).neighborFinset v ∩
          equipartiteTripartition n ((v.1.val : ZMod 3) + 1) =
          equipartiteTripartition n ((v.1.val : ZMod 3) + 1) := by
        refine Finset.inter_eq_right.mpr fun w hw ↦ ?_
        rw [mem_equipartiteTripartition_iff] at hw
        rw [mem_neighborFinset]
        intro hfst
        have hcon : (v.1.val : ZMod 3) = (v.1.val : ZMod 3) + 1 := by rw [← hw, hfst]
        have hne : ∀ z : ZMod 3, z ≠ z + 1 := by decide
        exact hne _ hcon
      rw [hinter, card_equipartiteTripartition]
    exact le_antisymm
      (((minOutDegree_le_outDegree (completeEquipartiteGraph 3 n)) _ (0, ⟨0, hn⟩)).trans_eq
        (hout (0, ⟨0, hn⟩)))
      (((le_minOutDegree_iff (completeEquipartiteGraph 3 n)) _).mpr fun v ↦ (hout v).ge)

private theorem minInDegree_completeEquipartiteGraph_three (n : ℕ) :
    (minInDegree (completeEquipartiteGraph 3 n)) (equipartiteTripartition n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin 3 × Fin 0) := inferInstance
    simp [minInDegree_def]
  · have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
    have hB := isBalancedTripartiteWith_completeEquipartiteGraph_three n
    have hin : ∀ v : Fin 3 × Fin n,
        (inDegree (completeEquipartiteGraph 3 n)) (equipartiteTripartition n) v = n := fun v ↦ by
      rw [inDegree_of_mem hB.1 (mem_equipartiteTripartition_iff.mpr rfl), degreeIn_def]
      have hinter : (completeEquipartiteGraph 3 n).neighborFinset v ∩
          equipartiteTripartition n ((v.1.val : ZMod 3) - 1) =
          equipartiteTripartition n ((v.1.val : ZMod 3) - 1) := by
        refine Finset.inter_eq_right.mpr fun w hw ↦ ?_
        rw [mem_equipartiteTripartition_iff] at hw
        rw [mem_neighborFinset]
        intro hfst
        have hcon : (v.1.val : ZMod 3) = (v.1.val : ZMod 3) - 1 := by rw [← hw, hfst]
        have hne : ∀ z : ZMod 3, z ≠ z - 1 := by decide
        exact hne _ hcon
      rw [hinter, card_equipartiteTripartition]
    exact le_antisymm
      (((minInDegree_le_inDegree (completeEquipartiteGraph 3 n)) _ (0, ⟨0, hn⟩)).trans_eq
        (hin (0, ⟨0, hn⟩)))
      (((le_minInDegree_iff (completeEquipartiteGraph 3 n)) _).mpr fun v ↦ (hin v).ge)

/-- Intended-domain non-vacuity witness for Lemma A.4
(`completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups`): at `n = 10 ^ 18`, `c = 100`,
`d = 0`, `m = 45 * 10 ^ 16`, `t = 3 * 10 ^ 14`, `witnessGraph n m t` with `W i` and `X = ∅`
jointly satisfies all hypotheses of Lemma A.4 and contains `completeEquipartiteGraph 3 2`. -/
theorem closeBlowup_nonvacuity :
    ∃ (n : ℕ) (c : ℝ) (d : ℕ) (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj)
      (W X : ZMod 6 → Finset (Fin 3 × Fin n)),
      let P := equipartiteTripartition n
      IsBalancedTripartiteWith G P n ∧
      1 < c ∧ c ≤ (n : ℝ) ^ ((1 : ℝ) / 6) ∧
      (n : ℝ) + 28 * c ^ 2 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) ∧
      d ≤ minOutDegree G P ∧
      (n : ℝ) + 26 * c⁻¹ * (n : ℝ) ≤ 3 * (minOutDegree G P : ℝ) + 2 * (d : ℝ) ∧
      (∀ i : ZMod 6, W i ⊆ P (modThreeOfSix i)) ∧
      (∀ i : ZMod 6, X i ⊆ P (modThreeOfSix i)) ∧
      (Set.univ : Set (ZMod 6)).PairwiseDisjoint W ∧
      (Set.univ : Set (ZMod 6)).PairwiseDisjoint X ∧
      (∀ i k : ZMod 6, Disjoint (W i) (X k)) ∧
      (∀ i : ZMod 6, (minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(W i) : ℝ) ∧
        (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ)) ∧
      (∀ i : ZMod 6, (d : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(X i) : ℝ) ∧
        (#(X i) : ℝ) ≤ (d : ℝ) + c⁻¹ * (n : ℝ)) ∧
      (∀ i : ZMod 6, ∀ w ∈ W i,
        ((#(W (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
        ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
        ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 1)) : ℝ)) ∧
        ((#(X (i - 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 4)) : ℝ))) ∧
      (∀ i : ZMod 6, ∀ x ∈ X i,
        ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i - 1)) : ℝ)) ∧
        ((#(X (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i + 1)) : ℝ)) ∧
        ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 1)) : ℝ)) ∧
        ((#(W (i + 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 4)) : ℝ))) ∧
      completeEquipartiteGraph 3 2 ⊑ G := by
  let n : ℕ := 10 ^ 18
  let m : ℕ := 45 * 10 ^ 16
  let t : ℕ := 3 * 10 ^ 14
  let c : ℝ := 100
  let G := witnessGraph n m t
  let P := equipartiteTripartition n
  let W : ZMod 6 → Finset (Fin 3 × Fin n) := fun i ↦
    Finset.univ.filter fun x ↦ x.2.val < 2 * m ∧ witnessPart6 m x = i
  let X : ZMod 6 → Finset (Fin 3 × Fin n) := fun _ ↦ ∅
  have hn_pos : 0 < n := by dsimp only [n]; norm_num
  have hm2 : 2 * m + t ≤ n := by dsimp only [n, m, t]; norm_num
  have h2m_n : 2 * m ≤ n := by omega
  have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn_pos⟩)⟩
  have hP : IsBalancedTripartiteWith G P n := by
    refine le_completeEquipartiteGraph_three_iff.mp fun x y hadj heq ↦ ?_
    have hneq : ∀ a : Fin 3, (a.val : ZMod 3) ≠ (a.val : ZMod 3) + 1 := by decide
    rcases hadj with h | h
    · exact hneq y.1 (by simpa [heq] using h.1)
    · exact hneq x.1 (by simpa [heq] using h.1)
  have hadj_out : ∀ {j : ZMod 3} {x y : Fin 3 × Fin n},
      x ∈ P j → y ∈ P (j + 1) → (G.Adj x y ↔ witnessDirAdj n m t x y) := by
    intro j x y hx hy
    rw [mem_equipartiteTripartition_iff] at hx hy
    refine ⟨fun h ↦ h.elim id fun hyx ↦ False.elim ?_, Or.inl⟩
    have hcontra : j + 1 + 1 = j := by rw [← hy, ← hyx.1, hx]
    have hne3 : ∀ a : ZMod 3, a + 1 + 1 ≠ a := by decide
    exact hne3 j hcontra
  have hadj_in : ∀ {j : ZMod 3} {x y : Fin 3 × Fin n},
      x ∈ P j → y ∈ P (j - 1) → (G.Adj x y ↔ witnessDirAdj n m t y x) := by
    intro j x y hx hy
    have hx' : x ∈ P ((j - 1) + 1) := by simpa [sub_add_cancel] using hx
    simpa [SimpleGraph.adj_comm] using hadj_out hy hx'
  have hout_eq : ∀ x : Fin 3 × Fin n,
      (x.2.val < 2 * m → outDegree G P x = m + t) ∧
      (2 * m ≤ x.2.val → outDegree G P x = n) := fun x ↦ by
    obtain ⟨j, hj⟩ := hP.1.exists_mem x
    have hx_mod : (x.1.val : ZMod 3) = j := mem_equipartiteTripartition_iff.mp hj
    rw [outDegree_of_mem hP.1 hj, degreeIn_def]
    have hfilt : G.neighborFinset x ∩ P (j + 1) =
        Finset.univ.filter fun y ↦ (y.1.val : ZMod 3) = j + 1 ∧ G.Adj x y := by
      ext y
      simp only [Finset.mem_inter, G.mem_neighborFinset, P, mem_equipartiteTripartition_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hfilt]
    constructor
    · intro hx_lt
      let b : Bool := if x.1.val = 2 then !decide (x.2.val < m) else decide (x.2.val < m)
      have hset : (Finset.univ.filter fun y : Fin 3 × Fin n ↦
            (y.1.val : ZMod 3) = j + 1 ∧ G.Adj x y) =
          Finset.univ.filter fun y : Fin 3 × Fin n ↦
            (y.1.val : ZMod 3) = j + 1 ∧
              ((y.2.val < 2 * m ∧ decide (y.2.val < m) = b) ∨
                (2 * m ≤ y.2.val ∧ y.2.val < 2 * m + t)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hy_mod ↦ ?_
        have hyP : y ∈ P (j + 1) := mem_equipartiteTripartition_iff.mpr hy_mod
        rw [hadj_out hj hyP]
        have hnot2m : ¬ 2 * m ≤ x.2.val := by omega
        have hmod : (y.1.val : ZMod 3) = (x.1.val : ZMod 3) + 1 := hy_mod.trans (by rw [hx_mod])
        simp only [witnessDirAdj, hmod, true_and, hnot2m, false_or,
          witnessPart6_succ_iff m x y hmod, b]
      rw [hset, card_pair_filter_fst_eq (j + 1) (fun k : Fin n ↦
        (k.val < 2 * m ∧ decide (k.val < m) = b) ∨ (2 * m ≤ k.val ∧ k.val < 2 * m + t))]
      cases hb : b
      · have hfilt2 : (Finset.univ.filter fun k : Fin n ↦
            (k.val < 2 * m ∧ decide (k.val < m) = false) ∨
              (2 * m ≤ k.val ∧ k.val < 2 * m + t)) =
            Finset.univ.filter fun k : Fin n ↦
              (m ≤ k.val ∧ k.val < 2 * m) ∨ (2 * m ≤ k.val ∧ k.val < 2 * m + t) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
          omega
        rw [hfilt2, card_fin_filter_two_intervals (by omega : m ≤ 2 * m) (le_refl _)
          (by omega : 2 * m ≤ 2 * m + t) hm2]
        omega
      · have hfilt2 : (Finset.univ.filter fun k : Fin n ↦
            (k.val < 2 * m ∧ decide (k.val < m) = true) ∨
              (2 * m ≤ k.val ∧ k.val < 2 * m + t)) =
            Finset.univ.filter fun k : Fin n ↦
              (0 ≤ k.val ∧ k.val < m) ∨ (2 * m ≤ k.val ∧ k.val < 2 * m + t) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          omega
        rw [hfilt2, card_fin_filter_two_intervals (Nat.zero_le m) (by omega : m ≤ 2 * m)
          (by omega : 2 * m ≤ 2 * m + t) hm2]
        omega
    · intro hx_ge
      have hset : (Finset.univ.filter fun y : Fin 3 × Fin n ↦
            (y.1.val : ZMod 3) = j + 1 ∧ G.Adj x y) =
          Finset.univ.filter fun y : Fin 3 × Fin n ↦
            (y.1.val : ZMod 3) = j + 1 ∧ True := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hy_mod ↦ ?_
        have hyP : y ∈ P (j + 1) := mem_equipartiteTripartition_iff.mpr hy_mod
        rw [hadj_out hj hyP]
        have hmod : (y.1.val : ZMod 3) = (x.1.val : ZMod 3) + 1 := hy_mod.trans (by rw [hx_mod])
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hmod, Or.inl hx_ge⟩⟩
      rw [hset, card_pair_filter_fst_eq (j + 1) (fun _ ↦ True), Finset.filter_true,
        Finset.card_fin]
  have hin_lt : ∀ x : Fin 3 × Fin n, x.2.val < 2 * m → inDegree G P x = n - m := fun x hx_lt ↦ by
    obtain ⟨j, hj⟩ := hP.1.exists_mem x
    have hx_mod : (x.1.val : ZMod 3) = j := mem_equipartiteTripartition_iff.mp hj
    rw [inDegree_of_mem hP.1 hj, degreeIn_def]
    let b' : Bool := if x.1.val = 0 then !decide (x.2.val < m) else decide (x.2.val < m)
    have hfilt : G.neighborFinset x ∩ P (j - 1) =
        Finset.univ.filter fun y ↦ (y.1.val : ZMod 3) = j - 1 ∧
          (2 * m ≤ y.2.val ∨ (y.2.val < 2 * m ∧ decide (y.2.val < m) = b')) := by
      ext y
      simp only [Finset.mem_inter, G.mem_neighborFinset, P, mem_equipartiteTripartition_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [and_comm]
      refine and_congr_right fun hy_mod ↦ ?_
      have hyP : y ∈ P (j - 1) := mem_equipartiteTripartition_iff.mpr hy_mod
      rw [hadj_in hj hyP]
      have hnot2m : ¬ (2 * m ≤ x.2.val ∧ x.2.val < 2 * m + t) := by omega
      have hmod_pred : (y.1.val : ZMod 3) = (x.1.val : ZMod 3) - 1 := hy_mod.trans (by rw [hx_mod])
      have hmod_succ : (x.1.val : ZMod 3) = (y.1.val : ZMod 3) + 1 := by
        rw [hmod_pred]; ring
      simp only [witnessDirAdj, hmod_succ, true_and, hnot2m, or_false,
        witnessPart6_pred_iff m x y hmod_pred]
      by_cases hy2m : 2 * m ≤ y.2.val
      · simp [hy2m]
      · have hy_lt : y.2.val < 2 * m := Nat.lt_of_not_le hy2m
        simp [hy2m, hy_lt, hx_lt, b']
    rw [hfilt, card_pair_filter_fst_eq (j - 1) (fun k : Fin n ↦
      2 * m ≤ k.val ∨ (k.val < 2 * m ∧ decide (k.val < m) = b'))]
    cases hb : b'
    · have hfilt2 : (Finset.univ.filter fun k : Fin n ↦
          2 * m ≤ k.val ∨ (k.val < 2 * m ∧ decide (k.val < m) = false)) =
          Finset.univ.filter fun k : Fin n ↦
            (m ≤ k.val ∧ k.val < 2 * m) ∨ (2 * m ≤ k.val ∧ k.val < n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        have hk := k.isLt; omega
      rw [hfilt2, card_fin_filter_two_intervals (by omega : m ≤ 2 * m) (le_refl _) h2m_n
        (le_refl n)]
      omega
    · have hfilt2 : (Finset.univ.filter fun k : Fin n ↦
          2 * m ≤ k.val ∨ (k.val < 2 * m ∧ decide (k.val < m) = true)) =
          Finset.univ.filter fun k : Fin n ↦
            (0 ≤ k.val ∧ k.val < m) ∨ (2 * m ≤ k.val ∧ k.val < n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        have hk := k.isLt; omega
      rw [hfilt2, card_fin_filter_two_intervals (Nat.zero_le m) (by omega : m ≤ 2 * m) h2m_n
        (le_refl n)]
      omega
  have hin_ge : ∀ x : Fin 3 × Fin n, 2 * m ≤ x.2.val → n - 2 * m ≤ inDegree G P x := fun x _ ↦ by
    obtain ⟨j, hj⟩ := hP.1.exists_mem x
    have hx_mod : (x.1.val : ZMod 3) = j := mem_equipartiteTripartition_iff.mp hj
    rw [inDegree_of_mem hP.1 hj, degreeIn_def]
    have hsub : (Finset.univ.filter fun y : Fin 3 × Fin n ↦
        (y.1.val : ZMod 3) = j - 1 ∧ 2 * m ≤ y.2.val) ⊆ G.neighborFinset x ∩ P (j - 1) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hyP : y ∈ P (j - 1) := mem_equipartiteTripartition_iff.mpr hy.2.1
      refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr ?_, hyP⟩
      rw [hadj_in hj hyP]
      have hmod : (x.1.val : ZMod 3) = (y.1.val : ZMod 3) + 1 := by
        rw [hx_mod, hy.2.1]; ring
      exact ⟨hmod, Or.inl hy.2.2⟩
    have hcard : #((Finset.univ.filter fun y : Fin 3 × Fin n ↦
        (y.1.val : ZMod 3) = j - 1 ∧ 2 * m ≤ y.2.val)) = n - 2 * m := by
      rw [card_pair_filter_fst_eq (j - 1) (fun k : Fin n ↦ 2 * m ≤ k.val)]
      have hfilt2 : (Finset.univ.filter fun k : Fin n ↦ 2 * m ≤ k.val) =
          Finset.univ.filter fun k : Fin n ↦ 2 * m ≤ k.val ∧ k.val < n := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk := k.isLt; omega
      rw [hfilt2, card_fin_filter_Ico h2m_n (le_refl n)]
    exact hcard.symm.trans_le (Finset.card_le_card hsub)
  have hminOut_eq : minOutDegree G P = m + t := by
    apply le_antisymm
    · have hx0 : (0 : Fin n).val < 2 * m := by dsimp only [m]; norm_num
      exact (minOutDegree_le_outDegree G P (0, 0)).trans_eq ((hout_eq (0, 0)).1 hx0)
    · rw [le_minOutDegree_iff]
      intro x
      by_cases hx : x.2.val < 2 * m
      · exact ((hout_eq x).1 hx).ge
      · have hle : m + t ≤ n := by omega
        exact hle.trans_eq ((hout_eq x).2 (by omega)).symm
  have hminDeg_ge : n + t ≤ G.minDegree := by
    apply SimpleGraph.le_minDegree_of_forall_le_degree
    intro x
    have hsum := outDegree_add_inDegree_eq_degree hP.1 x
    by_cases hx : x.2.val < 2 * m
    · rw [(hout_eq x).1 hx, hin_lt x hx] at hsum
      omega
    · have h1 := (hout_eq x).2 (by omega)
      have h2 := hin_ge x (by omega)
      have hm_diff : t ≤ n - 2 * m := by dsimp only [n, m, t]; norm_num
      omega
  have hW_sub : ∀ i : ZMod 6, W i ⊆ P (modThreeOfSix i) := fun i x hx ↦ by
    rw [Finset.mem_filter] at hx
    rw [mem_equipartiteTripartition_iff, ← hx.2.2, modThreeOfSix_witnessPart6]
  have hW_disj : (Set.univ : Set (ZMod 6)).PairwiseDisjoint W := fun i₁ _ i₂ _ hne' ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_filter] at hx₁ hx₂
      exact hne' (hx₁.2.2.symm.trans hx₂.2.2)
  have hW_card_m : ∀ i : ZMod 6, #(W i) = m := fun i ↦ by
    have hfilt : W i = Finset.univ.filter fun x : Fin 3 × Fin n ↦
        (x.1.val : ZMod 3) = modThreeOfSix i ∧ (x.2.val < 2 * m ∧ (x.2.val < m ↔ i.val < 3)) := by
      ext x
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, witnessPart6_eq_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
    rw [hfilt, card_pair_filter_fst_eq (modThreeOfSix i)
      (fun k : Fin n ↦ k.val < 2 * m ∧ (k.val < m ↔ i.val < 3))]
    by_cases hi : i.val < 3
    · have hfilt2 : (Finset.univ.filter fun k : Fin n ↦
          k.val < 2 * m ∧ (k.val < m ↔ i.val < 3)) =
          Finset.univ.filter fun k : Fin n ↦ 0 ≤ k.val ∧ k.val < m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, iff_true]; omega
      rw [hfilt2, card_fin_filter_Ico (Nat.zero_le m) (by omega : m ≤ n)]
      omega
    · have hfilt2 : (Finset.univ.filter fun k : Fin n ↦
          k.val < 2 * m ∧ (k.val < m ↔ i.val < 3)) =
          Finset.univ.filter fun k : Fin n ↦ m ≤ k.val ∧ k.val < 2 * m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, iff_false]; omega
      rw [hfilt2, card_fin_filter_Ico (by omega : m ≤ 2 * m) h2m_n]
      omega
  have hW_adj_succ : ∀ (i : ZMod 6) (w u : Fin 3 × Fin n),
      w ∈ W i → u ∈ W (i + 1) → G.Adj w u := fun i w u hw hu ↦ by
    rw [Finset.mem_filter] at hw hu
    refine Or.inl ⟨?_, Or.inr (Or.inl ⟨hu.2.1, by rw [hu.2.2, hw.2.2]⟩)⟩
    calc (u.1.val : ZMod 3) = modThreeOfSix (witnessPart6 m u) :=
        (modThreeOfSix_witnessPart6 m u).symm
      _ = modThreeOfSix (i + 1) := by rw [hu.2.2]
      _ = modThreeOfSix i + 1 := modThreeOfSix_add_one i
      _ = modThreeOfSix (witnessPart6 m w) + 1 := by rw [hw.2.2]
      _ = (w.1.val : ZMod 3) + 1 := by rw [modThreeOfSix_witnessPart6 m w]
  have hW_deg_full : ∀ (i : ZMod 6) (w : Fin 3 × Fin n), w ∈ W i →
      degreeIn G w (W (i - 1)) = #(W (i - 1)) ∧
      degreeIn G w (W (i + 1)) = #(W (i + 1)) := fun i w hw ↦ by
    refine ⟨?_, ?_⟩
    · rw [degreeIn_def, Finset.inter_eq_right.mpr fun u hu ↦
        (G.mem_neighborFinset w u).mpr
          ((hW_adj_succ (i - 1) u w hu (by simpa [sub_add_cancel] using hw)).symm)]
    · rw [degreeIn_def, Finset.inter_eq_right.mpr fun u hu ↦
        (G.mem_neighborFinset w u).mpr (hW_adj_succ i w u hw hu)]
  have hc1 : 1 < c := by dsimp only [c]; norm_num
  have hcn : c ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpow : c ^ 6 ≤ (n : ℝ) := by dsimp only [c, n]; norm_num
    have hle :=
      Real.rpow_le_rpow (by dsimp only [c]; positivity) hpow (by norm_num : 0 ≤ (1 : ℝ) / 6)
    have hleft : (c ^ 6) ^ ((1 : ℝ) / 6) = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by dsimp only [c]; positivity)]
      norm_num
    rwa [hleft] at hle
  have hsqrt_n : Real.sqrt (n : ℝ) = 10 ^ 9 := by
    rw [show (n : ℝ) = ((10 ^ 9 : ℝ) ^ 2) by dsimp only [n]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hminDeg_real : (n : ℝ) + 28 * c ^ 2 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) := by
    have hcast : (n : ℝ) + (t : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hminDeg_ge
    have harith : (n : ℝ) + 28 * c ^ 2 * 10 ^ 9 ≤ (n : ℝ) + (t : ℝ) := by
      dsimp only [n, c, t]; norm_num
    rw [hsqrt_n]
    linarith only [hcast, harith]
  have hd_le : 0 ≤ minOutDegree G P := Nat.zero_le _
  have hsum_real : (n : ℝ) + 26 * c⁻¹ * (n : ℝ) ≤
      3 * (minOutDegree G P : ℝ) + 2 * ((0 : ℕ) : ℝ) := by
    rw [hminOut_eq]; push_cast; dsimp only [n, c, m, t]; norm_num
  have hW_card_real : ∀ i : ZMod 6,
      (minOutDegree G P : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(W i) : ℝ) ∧
      (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + c⁻¹ * (n : ℝ) := fun i ↦ by
    rw [hW_card_m i, hminOut_eq]; push_cast; dsimp only [n, c, m, t]; constructor <;> norm_num
  have hX_card_real : ∀ i : ZMod 6,
      ((0 : ℕ) : ℝ) - c⁻¹ * (n : ℝ) ≤ (#(X i) : ℝ) ∧
      (#(X i) : ℝ) ≤ ((0 : ℕ) : ℝ) + c⁻¹ * (n : ℝ) := fun _ ↦ by
    have h0 : 0 ≤ c⁻¹ * (n : ℝ) := by dsimp only [c, n]; positivity
    simp only [X, Finset.card_empty, Nat.cast_zero, zero_sub, zero_add]
    exact ⟨by linarith only [h0], h0⟩
  have hW_deg_real : ∀ i : ZMod 6, ∀ w ∈ W i,
      ((#(W (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
      ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
      ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 1)) : ℝ)) ∧
      ((#(X (i - 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G w (X (i - 4)) : ℝ)) := by
    intro i w hw
    obtain ⟨hm1, hp1⟩ := hW_deg_full i w hw
    have h0 : 0 ≤ c⁻¹ * (n : ℝ) := by dsimp only [c, n]; positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm1]; linarith only [h0]
    · rw [hp1]; linarith only [h0]
    · simp only [X, Finset.card_empty, Nat.cast_zero, zero_sub, degreeIn_empty]; linarith only [h0]
    · simp only [X, Finset.card_empty, Nat.cast_zero, zero_sub, degreeIn_empty]; linarith only [h0]
  have hX_disj : (Set.univ : Set (ZMod 6)).PairwiseDisjoint X :=
    fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _
  have hWX_disj : ∀ i k : ZMod 6, Disjoint (W i) (X k) :=
    fun _ _ ↦ Finset.disjoint_empty_right _
  have hX_sub : ∀ i : ZMod 6, X i ⊆ P (modThreeOfSix i) := fun _ ↦ Finset.empty_subset _
  have hX_deg_real : ∀ i : ZMod 6, ∀ x ∈ X i,
      ((#(X (i - 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i - 1)) : ℝ)) ∧
      ((#(X (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (X (i + 1)) : ℝ)) ∧
      ((#(W (i + 1)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 1)) : ℝ)) ∧
      ((#(W (i + 4)) : ℝ) - c⁻¹ * (n : ℝ) ≤ (degreeIn G x (W (i + 4)) : ℝ)) :=
    fun _ _ hx ↦ False.elim (Finset.notMem_empty _ hx)
  have hcontain : completeEquipartiteGraph 3 2 ⊑ G :=
    completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups hP hc1 hcn hminDeg_real hd_le
      hsum_real hW_sub hX_sub hW_disj hX_disj hWX_disj hW_card_real hX_card_real hW_deg_real
      hX_deg_real
  exact ⟨n, c, 0, G, inferInstance, W, X, hP, hc1, hcn, hminDeg_real, hd_le, hsum_real,
    hW_sub, hX_sub, hW_disj, hX_disj, hWX_disj, hW_card_real, hX_card_real, hW_deg_real,
    hX_deg_real, hcontain⟩

/-- Intended-domain non-vacuity witness for Theorem A.1
(`eventually_completeEquipartiteGraph_three_two_isContained_of_minPartialDegree`) and its weighted
form (`\eqref{eq:32m}`): at `c = 58` and `n = partialDegreeThresholdN0 58`,
`completeEquipartiteGraph 3 n` jointly satisfies all hypotheses and contains
`completeEquipartiteGraph 3 2`. -/
theorem partialDegreeThreshold_nonvacuity :
    ∃ (c : ℝ) (n : ℕ) (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
      let P := equipartiteTripartition n
      58 ≤ c ∧ partialDegreeThresholdN0 c ≤ n ∧
      IsBalancedTripartiteWith G P n ∧
      (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) ∧
      ((1 : ℝ) / 5 + 7 / c) * (n : ℝ) ≤ (minPartialDegree G P : ℝ) ∧
      (1 + 35 * c⁻¹) * (n : ℝ) ≤
        2 * (minOutDegree G P : ℝ) + 2 * (minInDegree G P : ℝ) +
          (max (minOutDegree G P) (minInDegree G P) : ℝ) ∧
      completeEquipartiteGraph 3 2 ⊑ G := by
  let c : ℝ := 58
  let R : ℕ := Nat.ceil ((100 : ℝ) * (35 * 58) ^ 5)
  let n : ℕ := partialDegreeThresholdN0 c
  let G := completeEquipartiteGraph 3 n
  let P := equipartiteTripartition n
  have hn_eq : n = R ^ 2 := rfl
  have hn1 : 1 ≤ n := by
    have hR : 1 ≤ R := Nat.ceil_pos.mpr (by norm_num)
    rw [hn_eq]; exact Nat.one_le_pow 2 R hR
  have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn1⟩)⟩
  have hP := isBalancedTripartiteWith_completeEquipartiteGraph_three n
  have hreg : G.IsRegularOfDegree (2 * n) := fun v ↦ by
    simpa [G] using degree_completeEquipartiteGraph v
  have hminDeg_eq : G.minDegree = 2 * n := hreg.minDegree_eq
  have hminOut_eq : minOutDegree G P = n := minOutDegree_completeEquipartiteGraph_three n
  have hminIn_eq : minInDegree G P = n := minInDegree_completeEquipartiteGraph_three n
  have hminPart_eq : minPartialDegree G P = n := by
    rw [hP.1.minPartialDegree_eq_min, hminOut_eq, hminIn_eq, min_self]
  have hsqrt_n : Real.sqrt (n : ℝ) = (R : ℝ) := by
    rw [hn_eq]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg R)
  have hR_ge : 30 ^ 5 * c ^ 4 ≤ (R : ℝ) := by
    have h1 : 30 ^ 5 * c ^ 4 ≤ (100 : ℝ) * (35 * 58) ^ 5 := by dsimp only [c]; norm_num
    exact h1.trans (Nat.le_ceil _)
  have hminDeg_real : (n : ℝ) + 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) := by
    have hmul : 30 ^ 5 * c ^ 4 * Real.sqrt (n : ℝ) ≤ (R : ℝ) * (R : ℝ) := by
      rw [hsqrt_n]
      exact mul_le_mul_of_nonneg_right hR_ge (Nat.cast_nonneg R)
    have hR2 : (R : ℝ) * (R : ℝ) = (n : ℝ) := by
      rw [hn_eq]; push_cast; ring
    have hcast : (G.minDegree : ℝ) = 2 * (n : ℝ) := by rw [hminDeg_eq]; push_cast; ring
    linarith only [hmul, hR2, hcast]
  have hnr_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpart_real : ((1 : ℝ) / 5 + 7 / c) * (n : ℝ) ≤ (minPartialDegree G P : ℝ) := by
    rw [hminPart_eq]
    have hcoeff : (1 : ℝ) / 5 + 7 / c ≤ 1 := by dsimp only [c]; norm_num
    nlinarith only [hcoeff, hnr_nn]
  have h32m_real : (1 + 35 * c⁻¹) * (n : ℝ) ≤
      2 * (minOutDegree G P : ℝ) + 2 * (minInDegree G P : ℝ) +
        (max (minOutDegree G P) (minInDegree G P) : ℝ) := by
    rw [hminOut_eq, hminIn_eq, max_self]
    have hcoeff : 1 + 35 * c⁻¹ ≤ 5 := by dsimp only [c]; norm_num
    nlinarith only [hcoeff, hnr_nn]
  have hcontain : completeEquipartiteGraph 3 2 ⊑ G :=
    completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree G (le_refl 58)
      (le_refl n) hP hminDeg_real h32m_real
  exact ⟨c, n, G, inferInstance, le_refl 58, le_refl n, hP, hminDeg_real, hpart_real,
    h32m_real, hcontain⟩

end NonVacuity

end Papers.arxiv_2411_19773
