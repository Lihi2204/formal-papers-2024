module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06087.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Helpers for Theorem `thm:algo_limit` Refutations

This module provides self-contained finite-probability and moment estimates used by
`RefutationAndRepair.lean` to disprove `thm:algo_limit` (`main.tex:329-332, 92-94`),
the sub-`1/√λ` edge-modification claim (`main.tex:375-377`), and the `p`-local equivalence claim
(`main.tex:489`):

- `binomial_term_le_div_sqrt`: elementary unimodal ratio bound
  `(N.choose k) * p^k * (1 - p)^(N - k) ≤ 8 / √(N * p * (1 - p))`.
- `er_prob_subset_count_eq_le`, `er_prob_vertexDegree_eq_le`: exact anti-concentration of
  subset edge counts and vertex degrees in `G^q_{ER}(n, p)`.
- `passesRegGate`, `passesRegGate_ballSubgraph_iff`, `passesRegGate_permuteHypergraph_iff`:
  the parameter-independent `2`-local isomorphism-invariant regularity gate.
- `er_prob_passesRegGate_le`, `er_expect_passesRegGate_sqrtDeg_le`,
  `er_prob_edge_and_all_regGate_le`: anti-concentration of the regularity gate in `G^q_{ER}(n, p)`.
- `rademacher_abs_sum_mean_ge`: Khintchine `L^1` lower bound `E[|∑_{i : Fin m} ξ_i|] ≥ √(m / 3)`
  via fourth-moment Cauchy–Schwarz.
-/

open Finset TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Elementary anti-concentration of binomial probabilities -/

/-- Exact binomial weight `(N.choose k) * p^k * (1 - p)^(N - k)`. -/
def binomWeight (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Binomial weights are nonnegative for `p ∈ [0, 1]`. -/
theorem binomWeight_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomWeight N p k := by
  unfold binomWeight
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Binomial weights sum to `1` over `k ∈ range (N + 1)`. -/
theorem sum_binomWeight (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), binomWeight N p k = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold binomWeight; ring

/-- Step recurrence between consecutive binomial weights. -/
private lemma binomWeight_step {N k : ℕ} {p : ℝ} (hk : k < N) :
    ((k + 1 : ℕ) : ℝ) * (1 - p) * binomWeight N p (k + 1) =
      ((N - k : ℕ) : ℝ) * p * binomWeight N p k := by
  unfold binomWeight
  have hch : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
    have h := Nat.choose_succ_right_eq N k
    linarith
  have hchR : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) =
      ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hch
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hpow : (1 - p) ^ (N - k) = (1 - p) ^ (N - (k + 1)) * (1 - p) := by
    rw [hsub, pow_succ]
  rw [hpow, pow_succ]
  calc ((k + 1 : ℕ) : ℝ) * (1 - p) *
          ((N.choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)))
      = (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) *
          (p ^ k * p * ((1 - p) ^ (N - (k + 1)) * (1 - p))) := by
        ring
    _ = (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) *
          (p ^ k * p * ((1 - p) ^ (N - (k + 1)) * (1 - p))) := by
        rw [hchR]
    _ = ((N - k : ℕ) : ℝ) * p *
          ((N.choose k : ℝ) * p ^ k * ((1 - p) ^ (N - (k + 1)) * (1 - p))) := by
        ring

/-- **Elementary binomial maximum bound**: for any `N ≥ 1`, `0 < p < 1`, and any `k : ℕ`,
`(N.choose k) * p^k * (1 - p)^(N - k) ≤ 8 / √(N * p * (1 - p))`. -/
theorem binomWeight_le_div_sqrt {N : ℕ} (hN : 0 < N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) : binomWeight N p k ≤ 8 / Real.sqrt ((N : ℝ) * p * (1 - p)) := by
  by_cases hkN : k ≤ N
  · let s := Real.sqrt ((N : ℝ) * p * (1 - p))
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hle1 : binomWeight N p k ≤ 1 := by
      rw [← sum_binomWeight N p]
      exact Finset.single_le_sum (f := binomWeight N p)
        (fun j _ ↦ binomWeight_nonneg hp0.le hp1.le j) (Finset.mem_range.mpr (by omega))
    by_cases hs4 : s ≤ 4
    · have hs_pos : 0 < s := by
        have hpos : (0 : ℝ) < (N : ℝ) * p * (1 - p) := by
          have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
        exact Real.sqrt_pos.mpr hpos
      rw [le_div_iff₀ hs_pos]
      nlinarith
    · push Not at hs4
      have hvar : 16 < (N : ℝ) * p * (1 - p) := by
        have hsq : 16 < s ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hN_pos : 0 < N := by
        by_contra h0; have : N = 0 := by omega
        subst this; simp at hvar; linarith
      have hNp : 16 < (N : ℝ) * p := by nlinarith
      have hNq : 16 < (N : ℝ) * (1 - p) := by nlinarith
      -- Pass to the maximizer `m ∈ range (N + 1)` of `binomWeight N p`
      obtain ⟨m, hm_mem, hm_max⟩ :=
        Finset.exists_max_image (Finset.range (N + 1)) (binomWeight N p)
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
      suffices hmax : binomWeight N p m ≤ 8 / s by
        exact (hm_max k (Finset.mem_range.mpr (by omega))).trans hmax
      have hm_pos : 0 < binomWeight N p m := by
        unfold binomWeight
        have hch : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
        positivity
      -- `0 < m` and `m < N`
      have hm_gt0 : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have h1le := hm_max 1 (Finset.mem_range.mpr (by omega))
        have hst := binomWeight_step (N := N) (k := 0) (p := p) hN_pos
        simp only [zero_add, Nat.cast_one, one_mul, Nat.sub_zero] at hst
        have : (1 - p) * binomWeight N p 1 ≤ (1 - p) * binomWeight N p 0 :=
          mul_le_mul_of_nonneg_left h1le h1p.le
        rw [hst] at this
        have hlt : 1 - p < (N : ℝ) * p := by linarith
        nlinarith
      have hm_ltN : m < N := by
        by_contra hge
        have hmN : m = N := by omega
        subst m
        have h1le := hm_max (N - 1) (Finset.mem_range.mpr (by omega))
        have hst := binomWeight_step (N := N) (k := N - 1) (p := p) (by omega)
        have hsub1 : N - 1 + 1 = N := by omega
        have hsub2 : N - (N - 1) = 1 := by omega
        rw [hsub1, hsub2] at hst
        simp only [Nat.cast_one, one_mul] at hst
        have : p * binomWeight N p (N - 1) ≤ p * binomWeight N p N :=
          mul_le_mul_of_nonneg_left h1le hp0.le
        rw [← hst] at this
        have hlt : p < (N : ℝ) * (1 - p) := by linarith
        nlinarith
      -- Mode optimality gives `N * p ≤ m + 1` and `N * (1 - p) ≤ N - m + 1`
      have hopt_left : ((m : ℝ) / ((N - m + 1 : ℕ) : ℝ)) ≤ p / (1 - p) := by
        have hle := hm_max (m - 1) (Finset.mem_range.mpr (by omega))
        have hst := binomWeight_step (N := N) (k := m - 1) (p := p) (by omega)
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : N - (m - 1) = N - m + 1 := by omega
        rw [hm1, hm2] at hst
        have hmul : (m : ℝ) * (1 - p) * binomWeight N p m ≤
            ((N - m + 1 : ℕ) : ℝ) * p * binomWeight N p m := by
          rw [hst]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        have hcmp : (m : ℝ) * (1 - p) ≤ ((N - m + 1 : ℕ) : ℝ) * p :=
          le_of_mul_le_mul_right hmul hm_pos
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) h1p]
        linarith
      have hNp_le : (N : ℝ) * p ≤ (m : ℝ) + 1 := by
        have hle := hm_max (m + 1) (Finset.mem_range.mpr (by omega))
        have hst := binomWeight_step (N := N) (k := m) (p := p) hm_ltN
        have hmul : ((N - m : ℕ) : ℝ) * p * binomWeight N p m ≤
            ((m + 1 : ℕ) : ℝ) * (1 - p) * binomWeight N p m := by
          rw [← hst]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        have hcmp : ((N - m : ℕ) : ℝ) * p ≤ ((m + 1 : ℕ) : ℝ) * (1 - p) :=
          le_of_mul_le_mul_right hmul hm_pos
        have hc1 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
        have hc2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        rw [hc1, hc2] at hcmp
        nlinarith
      have hNq_le : (N : ℝ) * (1 - p) ≤ ((N - m + 1 : ℕ) : ℝ) := by
        have hle := hm_max (m - 1) (Finset.mem_range.mpr (by omega))
        have hst := binomWeight_step (N := N) (k := m - 1) (p := p) (by omega)
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : N - (m - 1) = N - m + 1 := by omega
        rw [hm1, hm2] at hst
        have hmul : (m : ℝ) * (1 - p) * binomWeight N p m ≤
            ((N - m + 1 : ℕ) : ℝ) * p * binomWeight N p m := by
          rw [hst]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        have hcmp : (m : ℝ) * (1 - p) ≤ ((N - m + 1 : ℕ) : ℝ) * p :=
          le_of_mul_le_mul_right hmul hm_pos
        have hc3 : ((N - m + 1 : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hm_le, Nat.cast_one]
        rw [hc3] at hcmp ⊢
        nlinarith
      -- Take `L = ⌊s / 4⌋`; for `0 ≤ j ≤ L`, prove
      -- `binomWeight N p (m + j) ≥ (1 - j(j+1)/(2 V)) * b_m`
      let L := Nat.floor (s / 4)
      have hL_le : (L : ℝ) ≤ s / 4 := Nat.floor_le (by positivity)
      have hL_ge : s / 4 < (L : ℝ) + 1 := Nat.lt_floor_add_one (s / 4)
      have hL_pos : 1 ≤ L := by
        exact Nat.le_floor (by norm_cast; linarith)
      have hmL_le : m + L ≤ N := by
        have hL_lt : (L : ℝ) ≤ (N : ℝ) * (1 - p) / 4 := by
          have hs_le : s ≤ (N : ℝ) * (1 - p) := by
            have : (N : ℝ) * p * (1 - p) ≤ ((N : ℝ) * (1 - p)) ^ 2 := by nlinarith
            calc s ≤ Real.sqrt (((N : ℝ) * (1 - p)) ^ 2) := Real.sqrt_le_sqrt this
              _ = (N : ℝ) * (1 - p) := Real.sqrt_sq (by positivity)
          linarith
        have hNm : (N : ℝ) * (1 - p) - 1 ≤ ((N - m : ℕ) : ℝ) := by
          have hc3 : ((N - m + 1 : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) + 1 := by push_cast; rfl
          linarith
        have hLR : (L : ℝ) ≤ ((N - m : ℕ) : ℝ) := by linarith
        have hLN : L ≤ N - m := by exact_mod_cast hLR
        omega
      let V : ℝ := (N : ℝ) * p * (1 - p)
      have hV_pos : 0 < V := by linarith
      have hinv_sum :
          1 / ((N - m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / V := by
        have h1 : 1 / ((N - m + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * (1 - p)) :=
          one_div_le_one_div_of_le (by positivity) hNq_le
        have h2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * p) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have hsum_eq : 1 / ((N : ℝ) * (1 - p)) + 1 / ((N : ℝ) * p) = 1 / V := by
          simp only [V]
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          field_simp [hNne, hp0.ne', h1p.ne']
          ring
        linarith
      have hind : ∀ j : ℕ, j ≤ L →
          (1 - ((j : ℝ) * ((j : ℝ) + 1) / 2) / V) * binomWeight N p m ≤
            binomWeight N p (m + j) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hjL
          have hprev := ih (by omega)
          have hstep := binomWeight_step (N := N) (k := m + j) (p := p) (by omega)
          have hratio :
              (1 - ((j : ℝ) + 1) / V) * binomWeight N p (m + j) ≤
                binomWeight N p (m + j + 1) := by
            have h1 : (1 - ((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ)) *
                (1 - ((j : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ≤
                (((N - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (p / (1 - p)) := by
              have ha : 1 - ((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ) =
                  ((N - (m + j) : ℕ) : ℝ) / ((N - m + 1 : ℕ) : ℝ) := by
                have hpos : (0 : ℝ) < ((N - m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                rw [one_sub_div hpos.ne']
                congr 1
                have hc1 : ((N - m + 1 : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) + 1 := by
                  rw [Nat.cast_add, Nat.cast_sub hm_le, Nat.cast_one]
                have hc2 : ((N - (m + j) : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) - (j : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
                rw [hc1, hc2]; ring
              have hb : 1 - ((j : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) ≤
                  (m : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
                have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                have hpos2 : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                have hdiff : 1 - ((j : ℝ) + 1) / ((m + j + 1 : ℕ) : ℝ) =
                    (m : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
                  rw [one_sub_div hpos2.ne']
                  congr 1; push_cast; ring
                rw [← hdiff]
                refine sub_le_sub_left ?_ 1
                exact div_le_div_of_nonneg_left (by positivity) hpos1
                  (by exact_mod_cast (by omega : m + 1 ≤ m + j + 1))
              have ha_nn : 0 ≤ 1 - ((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ) := by
                rw [ha]; positivity
              calc (1 - ((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ)) *
                    (1 - ((j : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))
                  ≤ (((N - (m + j) : ℕ) : ℝ) / ((N - m + 1 : ℕ) : ℝ)) *
                      ((m : ℝ) / ((m + j + 1 : ℕ) : ℝ)) := by
                    rw [ha]
                    exact mul_le_mul_of_nonneg_left hb (by positivity)
                _ = (((N - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) *
                      ((m : ℝ) / ((N - m + 1 : ℕ) : ℝ)) := by ring
                _ ≤ (((N - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (p / (1 - p)) :=
                    mul_le_mul_of_nonneg_left hopt_left (by positivity)
            have h2 : 1 - ((j : ℝ) + 1) / V ≤
                (1 - ((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ)) *
                  (1 - ((j : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := by
              have hprod_ge :
                  1 - ((j : ℝ) + 1) *
                    (1 / ((N - m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ)) ≤
                  (1 - ((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ)) *
                    (1 - ((j : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := by
                have hnn : 0 ≤ (((j : ℝ) + 1) / ((N - m + 1 : ℕ) : ℝ)) *
                    (((j : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := by positivity
                ring_nf at hnn ⊢; linarith
              have h3 : ((j : ℝ) + 1) * (1 / ((N - m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ)) ≤
                  ((j : ℝ) + 1) / V := by
                calc ((j : ℝ) + 1) * (1 / ((N - m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ))
                    ≤ ((j : ℝ) + 1) * (1 / V) := mul_le_mul_of_nonneg_left hinv_sum (by positivity)
                  _ = ((j : ℝ) + 1) / V := by ring
              linarith
            have h3 : 1 - ((j : ℝ) + 1) / V ≤
                (((N - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (p / (1 - p)) := h2.trans h1
            have hden : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
            have hbeq : binomWeight N p (m + j + 1) =
                ((((N - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (p / (1 - p))) *
                  binomWeight N p (m + j) := by
              have hst' : ((m + j + 1 : ℕ) : ℝ) * (1 - p) * binomWeight N p (m + j + 1) =
                  ((N - (m + j) : ℕ) : ℝ) * p * binomWeight N p (m + j) := hstep
              field_simp [h1p.ne', (Nat.cast_pos.mpr (by omega : 0 < m + j + 1)).ne']
              linarith
            rw [hbeq]
            exact mul_le_mul_of_nonneg_right h3 (binomWeight_nonneg hp0.le hp1.le _)
          have hfac_nn : 0 ≤ 1 - ((j : ℝ) + 1) / V := by
            have hj_le : (j : ℝ) + 1 ≤ s / 4 := by
              have h1 : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
              push_cast at h1; linarith
            have hsq : s ^ 2 = V := Real.sq_sqrt (by positivity)
            have : (j : ℝ) + 1 ≤ V := by nlinarith
            rw [sub_nonneg, div_le_one hV_pos]; exact this
          have hcomb :
              1 - (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) / 2) / V ≤
                (1 - ((j : ℝ) + 1) / V) * (1 - ((j : ℝ) * ((j : ℝ) + 1) / 2) / V) := by
            have hnn : 0 ≤ (((j : ℝ) + 1) / V) * (((j : ℝ) * ((j : ℝ) + 1) / 2) / V) := by
              positivity
            push_cast
            ring_nf at hnn ⊢
            linarith
          calc (1 - (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) / 2) / V) *
                binomWeight N p m
              ≤ (1 - ((j : ℝ) + 1) / V) *
                  ((1 - ((j : ℝ) * ((j : ℝ) + 1) / 2) / V) * binomWeight N p m) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hcomb hm_pos.le
            _ ≤ (1 - ((j : ℝ) + 1) / V) * binomWeight N p (m + j) :=
                mul_le_mul_of_nonneg_left hprev hfac_nn
            _ ≤ binomWeight N p (m + (j + 1)) := by
                simpa [Nat.add_assoc] using hratio
      -- For every `j ∈ range (L + 1)`, `binomWeight N p (m + j) ≥ (1 / 2) * binomWeight N p m`
      have hhalf : ∀ j ∈ Finset.range (L + 1),
          (1 / 2 : ℝ) * binomWeight N p m ≤ binomWeight N p (m + j) := by
        intro j hj
        have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hind j hjL
        have hjR : (j : ℝ) ≤ s / 4 := le_trans (by exact_mod_cast hjL) hL_le
        have hsq : s ^ 2 = V := Real.sq_sqrt (by positivity)
        have hnum : (j : ℝ) * ((j : ℝ) + 1) / 2 ≤ V / 2 := by nlinarith
        have hdiv : ((j : ℝ) * ((j : ℝ) + 1) / 2) / V ≤ 1 / 2 := by
          rw [div_le_iff₀ hV_pos]; linarith
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le) h1
      -- Sum over `j ∈ range (L + 1)` inside `range (N + 1)`
      have hsum_le : ((L + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * binomWeight N p m) ≤ 1 := by
        calc ((L + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * binomWeight N p m)
            = ∑ _j ∈ Finset.range (L + 1), ((1 / 2 : ℝ) * binomWeight N p m) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range (L + 1), binomWeight N p (m + j) := Finset.sum_le_sum hhalf
          _ = ∑ r ∈ (Finset.range (L + 1)).image (m + ·), binomWeight N p r := by
              rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
          _ ≤ ∑ r ∈ Finset.range (N + 1), binomWeight N p r := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
                (fun r _ _ ↦ binomWeight_nonneg hp0.le hp1.le r)
              rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              rw [Finset.mem_range] at hj ⊢; omega
          _ = 1 := sum_binomWeight N p
      have hs_pos : 0 < s := by linarith
      rw [le_div_iff₀ hs_pos]
      have hL1 : s / 4 < ((L + 1 : ℕ) : ℝ) := by push_cast; exact hL_ge
      nlinarith
  · have hzero : binomWeight N p k = 0 := by
      unfold binomWeight
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hkN), Nat.cast_zero, zero_mul, zero_mul]
    rw [hzero]; positivity

/-! ### Subset-count anti-concentration under product-Bernoulli `G^q_{ER}(n, p)` -/

/-- Exact law of the count of `true` coordinates on a subset `S ⊆ QEdge n q` under i.i.d.
`bernoulliPMF p hp`: `P(#{e ∈ S | x e = true} = k) = binomWeight S.card p k`. -/
theorem er_prob_subset_count_eq {n q : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (S : Finset (QEdge n q)) (k : ℕ) :
    ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).toOuterMeasure
      {x : QEdge n q → Bool | (S.filter (fun e ↦ x e = true)).card = k}).toReal =
      binomWeight S.card (p : ℝ) k := by
  classical
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  rw [toOuterMeasure_toReal_eq_sum_ite]
  let eSplit : (QEdge n q → Bool) ≃ ({e : QEdge n q // e ∈ S} → Bool) ×
      ({e : QEdge n q // e ∉ S} → Bool) :=
    { toFun := fun x ↦ (fun a ↦ x a.1, fun b ↦ x b.1)
      invFun := fun f e ↦ if he : e ∈ S then f.1 ⟨e, he⟩ else f.2 ⟨e, he⟩
      left_inv := fun x ↦ by ext e; by_cases he : e ∈ S <;> simp [he]
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext ⟨e, he⟩ <;> simp [he] }
  have hpi_factor : ∀ x : QEdge n q → Bool,
      (μ x).toReal =
        (∏ a : {e : QEdge n q // e ∈ S}, (bernoulliPMF p hp (x a.1)).toReal) *
        (∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (x b.1)).toReal) := by
    intro x
    rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_coe_sort S]
    · rw [← Finset.prod_coe_sort Sᶜ]
      refine Finset.prod_bij (fun a _ ↦ ⟨a.1, Finset.mem_compl.mp a.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {e : QEdge n q // e ∉ S} ↦ z.1) h))
        (fun b _ ↦ ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hcard_eq : ∀ x : QEdge n q → Bool,
      (S.filter (fun e ↦ x e = true)).card =
        (Finset.univ.filter (fun a : {e : QEdge n q // e ∈ S} ↦ (eSplit x).1 a = true)).card := by
    intro x
    refine Finset.card_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).1⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a ha ↦ ⟨a.1, Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩, rfl⟩)
  change ∑ x : QEdge n q → Bool,
      (μ x).toReal * (if x ∈ {x | (S.filter (fun e ↦ x e = true)).card = k} then (1 : ℝ) else 0) = _
  simp_rw [hpi_factor]
  rw [Fintype.sum_equiv eSplit _ (fun fg ↦
    ((∏ a : {e : QEdge n q // e ∈ S}, (bernoulliPMF p hp (fg.1 a)).toReal) *
      (if (Finset.univ.filter (fun a : {e : QEdge n q // e ∈ S} ↦ fg.1 a = true)).card = k
        then (1 : ℝ) else 0)) *
    (∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (fg.2 b)).toReal)) (fun x ↦ by
      simp only [eSplit, Equiv.coe_fn_mk, Set.mem_ofPred_eq, hcard_eq x]
      ring)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hsum_compl :
      ∑ g : {e : QEdge n q // e ∉ S} → Bool,
        ∏ b : {e : QEdge n q // e ∉ S}, (bernoulliPMF p hp (g b)).toReal = 1 := by
    rw [← Fintype.prod_sum
      (fun (_ : {e : QEdge n q // e ∉ S}) (b : Bool) ↦ (bernoulliPMF p hp b).toReal)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [bernoulliPMF_true, bernoulliPMF_false, ENNReal.coe_toReal]
    have hsub : ((1 - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := NNReal.coe_sub hp
    linarith
  rw [hsum_compl, mul_one]
  -- Evaluate the sum over `f : S → Bool` with `k` ones
  let T := Finset.univ.filter (fun f : {e : QEdge n q // e ∈ S} → Bool ↦
    (Finset.univ.filter (fun a ↦ f a = true)).card = k)
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hterm : ∀ f ∈ T,
      ∏ a : {e : QEdge n q // e ∈ S}, (bernoulliPMF p hp (f a)).toReal =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (S.card - k) := by
    intro f hf
    let A := Finset.univ.filter (fun a : {e : QEdge n q // e ∈ S} ↦ f a = true)
    have hA : A.card = k := (Finset.mem_filter.mp hf).2
    have hAc : Aᶜ.card = S.card - k := by
      have := Finset.card_compl A
      simpa [hA, Fintype.card_coe] using this
    rw [← Finset.prod_mul_prod_compl A]
    have h1 : ∏ a ∈ A, (bernoulliPMF p hp (f a)).toReal = (p : ℝ) ^ k := by
      calc ∏ a ∈ A, (bernoulliPMF p hp (f a)).toReal
          = ∏ _a ∈ A, (p : ℝ) := Finset.prod_congr rfl fun a ha ↦ by
              have hfa : f a = true := (Finset.mem_filter.mp ha).2
              simp [hfa]
        _ = (p : ℝ) ^ k := by rw [Finset.prod_const, hA]
    have h2 : ∏ a ∈ Aᶜ, (bernoulliPMF p hp (f a)).toReal = (1 - (p : ℝ)) ^ (S.card - k) := by
      calc ∏ a ∈ Aᶜ, (bernoulliPMF p hp (f a)).toReal
          = ∏ _a ∈ Aᶜ, (1 - (p : ℝ)) := Finset.prod_congr rfl fun a ha ↦ by
              have hfa : f a = false := by
                have hnot : a ∉ A := Finset.mem_compl.mp ha
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                exact Bool.eq_false_iff.mpr hnot
              rw [hfa, bernoulliPMF_false, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
        _ = (1 - (p : ℝ)) ^ (S.card - k) := by rw [Finset.prod_const, hAc]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hT_card : T.card = S.card.choose k := by
    have hbij : T.card = ((Finset.univ : Finset {e : QEdge n q // e ∈ S}).powersetCard k).card := by
      refine Finset.card_bij (fun f _ ↦ Finset.univ.filter (fun a ↦ f a = true))
        (fun f hf ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)
        (fun f₁ _ f₂ _ heq ↦ by
          funext a
          have hiff : f₁ a = true ↔ f₂ a = true := by
            have := Finset.ext_iff.mp heq a
            simpa using this
          cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp_all)
        (fun U hU ↦ ?_)
      refine ⟨fun a ↦ decide (a ∈ U), ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        have hfeq : Finset.univ.filter (· ∈ U) = U := by ext a; simp
        rw [hfeq]
        exact (Finset.mem_powersetCard.mp hU).2
      · ext a; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  rw [hT_card]
  unfold binomWeight; ring

/-- Anti-concentration of vertex degree in `G^q_{ER}(n, p)`: for `2 ≤ q ≤ n`, `0 < p < 1`,
and any target degree `D : ℕ`,
`P(vertexDegree H v = D) ≤ 8 / √(((n - 1).choose (q - 1)) * p * (1 - p))`. -/
theorem er_prob_vertexDegree_eq_le {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1) (v : Fin n) (D : ℕ) :
    ((pi (fun _ : QEdge n q ↦ bernoulliPMF p hp1.le)).toOuterMeasure
      {x : QEdge n q → Bool | vertexDegree (indicatorToHypergraph x) v = D}).toReal ≤
      8 / Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  classical
  let S : Finset (QEdge n q) := Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)
  have hScard : S.card = (n - 1).choose (q - 1) := by
    -- Exact bijection `e ↦ e.1.erase v` into `(univ.erase v).powersetCard (q - 1)`
    have hbij : S.card = ((Finset.univ.erase v).powersetCard (q - 1)).card := by
      refine Finset.card_bij (fun e _ ↦ e.1.erase v) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
        (fun s hs ↦ ?_)
      · have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun w hw ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩, ?_⟩
        rw [Finset.card_erase_of_mem hv, e.2]
      · have hv₁ : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
        have hv₂ : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
        apply Subtype.ext
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, h]
      · rw [Finset.mem_powersetCard] at hs
        have hv_not : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (hs.1 hv)).1 rfl
        have hcard : (insert v s).card = q := by
          rw [Finset.card_insert_of_notMem hv_not, hs.2]; omega
        refine ⟨⟨insert v s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_self v s⟩, Finset.erase_insert hv_not⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hset : {x : QEdge n q → Bool | vertexDegree (indicatorToHypergraph x) v = D} =
      {x : QEdge n q → Bool | (S.filter (fun e ↦ x e = true)).card = D} := by
    ext x
    simp only [Set.mem_ofPred_eq, vertexDegree_eq_card_filter]
    suffices hcard : ((indicatorToHypergraph x).edges.filter (v ∈ ·)).card =
        (S.filter (fun e ↦ x e = true)).card by rw [hcard]
    refine Finset.card_bij (fun e he ↦ (⟨e, (indicatorToHypergraph x).edge_card e
        (Finset.mem_filter.mp he).1⟩ : QEdge n q)) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun e he ↦ ?_)
    · rcases Finset.mem_filter.mp he with ⟨heE, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        (mem_indicatorToHypergraph_iff x ⟨e, (indicatorToHypergraph x).edge_card e heE⟩).mp heE⟩
    · rcases Finset.mem_filter.mp he with ⟨heS, hx⟩
      exact ⟨e.1, Finset.mem_filter.mpr ⟨(mem_indicatorToHypergraph_iff x e).mpr hx,
        (Finset.mem_filter.mp heS).2⟩, rfl⟩
  rw [hset, er_prob_subset_count_eq p hp1.le S D, hScard]
  have hpos : 0 < (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
  exact binomWeight_le_div_sqrt hpos (NNReal.coe_pos.mpr hp0) (by exact_mod_cast hp1) D

/-! ### The `2`-local, isomorphism-invariant regularity gate -/

/-- The parameter-independent `2`-local regularity gate at vertex `v`: `v` has degree at least `1`
and every vertex in its `1`-neighbourhood `B_H(v, 1)` has the same degree as `v`. -/
def passesRegGate {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) : Prop :=
  1 ≤ vertexDegree H v ∧ ∀ u ∈ pBallVerts H v 1, vertexDegree H u = vertexDegree H v

/-- Explicit characterization of `passesRegGate`. -/
theorem passesRegGate_iff {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) :
    passesRegGate H v ↔
      1 ≤ vertexDegree H v ∧ ∀ u ∈ pBallVerts H v 1, vertexDegree H u = vertexDegree H v := by rfl

/-- On any `D`-regular hypergraph with `1 ≤ D`, every vertex passes `passesRegGate`. -/
theorem passesRegGate_of_isDRegular {n q D : ℕ} {H : UniformHypergraph q (Fin n)}
    (hreg : IsDRegular H D) (hD : 1 ≤ D) (v : Fin n) : passesRegGate H v := by
  rw [isDRegular_iff] at hreg
  rw [passesRegGate_iff]
  refine ⟨by rw [hreg v]; exact hD, fun u _ ↦ by rw [hreg u, hreg v]⟩

/-- Every edge incident to `u ∈ pBallVerts H v 1` belongs to `pBallInducedEdges H v 2`. -/
theorem mem_pBallInducedEdges_two_of_mem_ball_one {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v u : Fin n) (hu : u ∈ pBallVerts H v 1) {e : Finset (Fin n)} (he : e ∈ H.edges)
    (hue : u ∈ e) : e ∈ pBallInducedEdges H v 2 := by
  refine mem_pBallInducedEdges_of_dist_lt H v 2 he hue ?_
  have hle : hypergraphDist H v u ≤ (1 : ℕ∞) := (mem_pBallVerts_iff H v u 1).mp hu
  exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℕ) < 2))

/-- Exact `1`-ball membership characterization in terms of shared hyperedges. -/
theorem mem_pBallVerts_one_iff {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v u : Fin n) :
    u ∈ pBallVerts H v 1 ↔ u = v ∨ ∃ e ∈ H.edges, v ∈ e ∧ u ∈ e := by
  rw [mem_pBallVerts_iff, hypergraphDist_eq_edist]
  constructor
  · intro hle
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hne : H.toHypergraph.primalGraph.edist v u ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ 1 := by
        have : (p.length : ℕ∞) ≤ (1 : ℕ∞) := hp.trans_le hle
        exact_mod_cast this
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj p' =>
        have hp'0 : p'.length = 0 := by rw [SimpleGraph.Walk.length_cons] at hplen; omega
        have hwu : w = u := SimpleGraph.Walk.eq_of_length_eq_zero hp'0
        subst hwu
        obtain ⟨_, eSet, heSet, hve, hue⟩ := hadj
        rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at heSet
        rcases heSet with ⟨e, he, rfl⟩
        exact ⟨e, he, hve, hue⟩
  · rintro (rfl | ⟨e, he, hv, hu⟩)
    · rw [SimpleGraph.edist_self]; exact bot_le
    · rw [← hypergraphDist_eq_edist]
      exact hypergraphDist_le_one_of_mem_edge he hv hu

/-- `passesRegGate` is strictly `2`-local: for any `v ∈ L`,
`passesRegGate (G.ballSubgraph L 2).graph v` holds iff `passesRegGate G.graph v`. -/
theorem passesRegGate_ballSubgraph_iff {n q : ℕ} (G : SignedHypergraph n q)
    {L : Finset (Fin n)} {v : Fin n} (hv : v ∈ L) :
    passesRegGate (G.ballSubgraph L 2).graph v ↔ passesRegGate G.graph v := by
  let H := G.graph
  let H' := (G.ballSubgraph L 2).graph
  have hsub : H'.edges ⊆ H.edges := fun e he ↦ by
    obtain ⟨w, _, hw⟩ := (G.mem_ballSubgraph_edges_iff L 2 e).mp he
    exact ((mem_pBallInducedEdges_iff H w 2 e).mp hw).1
  have hinc_eq : ∀ u ∈ pBallVerts H v 1, H'.edges.filter (u ∈ ·) = H.edges.filter (u ∈ ·) := by
    intro u hu
    ext e
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨he, hue⟩ ↦ ⟨hsub he, hue⟩
    · intro ⟨he, hue⟩
      refine ⟨(G.mem_ballSubgraph_edges_iff L 2 e).mpr ⟨v, hv, ?_⟩, hue⟩
      exact mem_pBallInducedEdges_two_of_mem_ball_one H v u hu he hue
  have hdeg_eq : ∀ u ∈ pBallVerts H v 1, vertexDegree H' u = vertexDegree H u := fun u hu ↦ by
    simp only [vertexDegree_eq_card_filter, hinc_eq u hu]
  have hball1 : pBallVerts H' v 1 = pBallVerts H v 1 := by
    ext u
    simp only [mem_pBallVerts_one_iff]
    constructor
    · rintro (rfl | ⟨e, he, hve, hue⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨e, hsub he, hve, hue⟩
    · rintro (rfl | ⟨e, he, hve, hue⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨e, ?_, hve, hue⟩
        exact (G.mem_ballSubgraph_edges_iff L 2 e).mpr
          ⟨v, hv, mem_pBallInducedEdges_two_of_mem_ball_one H v v
            (self_mem_pBallVerts H v 1) he hve⟩
  rw [passesRegGate_iff, passesRegGate_iff, hdeg_eq v (self_mem_pBallVerts H v 1), hball1]
  constructor
  · rintro ⟨hd, hall⟩
    exact ⟨hd, fun u hu ↦ by rw [← hdeg_eq u hu]; exact hall u hu⟩
  · rintro ⟨hd, hall⟩
    exact ⟨hd, fun u hu ↦ by rw [hdeg_eq u hu]; exact hall u hu⟩

/-- `passesRegGate` is equivariant under vertex relabeling `permuteHypergraph σ`. -/
theorem passesRegGate_permuteHypergraph_iff {n q : ℕ} (σ : Equiv.Perm (Fin n))
    (H : UniformHypergraph q (Fin n)) (v : Fin n) :
    passesRegGate (permuteHypergraph σ H) v ↔ passesRegGate H (σ.symm v) := by
  have hball : ∀ u : Fin n,
      u ∈ pBallVerts (permuteHypergraph σ H) v 1 ↔ σ.symm u ∈ pBallVerts H (σ.symm v) 1 := by
    intro u
    simp only [mem_pBallVerts_one_iff, mem_permuteHypergraph_edges_iff]
    constructor
    · rintro (rfl | ⟨e, he, hv, hu⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨e.map σ.symm.toEmbedding, he,
          Finset.mem_map.mpr ⟨v, hv, rfl⟩, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
    · rintro (heq | ⟨e, he, hv, hu⟩)
      · exact Or.inl (σ.symm.injective heq)
      · refine Or.inr ⟨e.map σ.toEmbedding, ?_, ?_, ?_⟩
        · simpa [Finset.map_map] using he
        · exact Finset.mem_map.mpr ⟨σ.symm v, hv, σ.apply_symm_apply v⟩
        · exact Finset.mem_map.mpr ⟨σ.symm u, hu, σ.apply_symm_apply u⟩
  simp only [passesRegGate_iff, vertexDegree_permuteHypergraph]
  constructor
  · rintro ⟨hd, hall⟩
    refine ⟨hd, fun u hu ↦ ?_⟩
    have hu' : σ u ∈ pBallVerts (permuteHypergraph σ H) v 1 := by
      rw [hball, Equiv.symm_apply_apply]; exact hu
    simpa using hall (σ u) hu'
  · rintro ⟨hd, hall⟩
    exact ⟨hd, fun u hu ↦ hall (σ.symm u) ((hball u).mp hu)⟩

/-! ### Conditional anti-concentration of `passesRegGate` in `G^q_{ER}(n, p)` -/

/-- Counting `q`-edges containing `u` and NOT containing `v` (`u ≠ v`): exact cardinality
`(n - 2).choose (q - 1)`. -/
theorem card_qEdges_containing_not {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n)
    {v u : Fin n} (hvu : u ≠ v) :
    (Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1 ∧ v ∉ e.1)).card =
      (n - 2).choose (q - 1) := by
  classical
  let base : Finset (Fin n) := (Finset.univ.erase v).erase u
  have hbase_card : base.card = n - 2 := by
    have hu_in : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ u⟩
    rw [Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hbij : (Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1 ∧ v ∉ e.1)).card =
      (base.powersetCard (q - 1)).card := by
    refine Finset.card_bij (fun e _ ↦ e.1.erase u) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
      (fun s hs ↦ ?_)
    · rcases (Finset.mem_filter.mp he).2 with ⟨hu, hv⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun w hw ↦ ?_, by rw [Finset.card_erase_of_mem hu, e.2]⟩
      rcases Finset.mem_erase.mp hw with ⟨hwu, hwe⟩
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hwe)
      exact Finset.mem_erase.mpr ⟨hwu, Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩⟩
    · have hu₁ : u ∈ e₁.1 := (Finset.mem_filter.mp he₁).2.1
      have hu₂ : u ∈ e₂.1 := (Finset.mem_filter.mp he₂).2.1
      apply Subtype.ext
      rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, h]
    · rw [Finset.mem_powersetCard] at hs
      have hu_not : u ∉ s := fun hu ↦ (Finset.mem_erase.mp (hs.1 hu)).1 rfl
      have hv_not : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hs.1 hv)).2).1 rfl
      have hcard : (insert u s).card = q := by
        rw [Finset.card_insert_of_notMem hu_not, hs.2]; omega
      refine ⟨⟨insert u s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self u s, fun h ↦ by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hvu h1.symm
          · exact hv_not h2⟩, Finset.erase_insert hu_not⟩
  rw [hbij, Finset.card_powersetCard, hbase_card]

/-- Comparison `(n - 1).choose (q - 1) ≤ 2 * (n - 2).choose (q - 1)` for `2 ≤ q` and `2 * q ≤ n`. -/
theorem choose_pred_le_two_mul {n q : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n) :
    (n - 1).choose (q - 1) ≤ 2 * (n - 2).choose (q - 1) := by
  have hcomb : (n - q) * (n - 1).choose (q - 1) = (n - 1) * (n - 2).choose (q - 1) := by
    have hs1 : (n - 1).choose (q - 1) = (n - 1).choose (n - q) := by
      have := Nat.choose_symm (n := n - 1) (k := q - 1) (by omega)
      rw [show n - 1 - (q - 1) = n - q by omega] at this
      exact this.symm
    have hs2 : (n - 2).choose (q - 1) = (n - 2).choose (n - q - 1) := by
      have := Nat.choose_symm (n := n - 2) (k := q - 1) (by omega)
      rw [show n - 2 - (q - 1) = n - q - 1 by omega] at this
      exact this.symm
    rw [hs1, hs2]
    have h := Nat.add_one_mul_choose_eq (n - 2) (n - q - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show n - q - 1 + 1 = n - q by omega] at h
    linarith
  have hge : n - 1 ≤ 2 * (n - q) := by omega
  have hmul : (n - q) * (n - 1).choose (q - 1) ≤ (n - q) * (2 * (n - 2).choose (q - 1)) := by
    rw [hcomb]
    have := Nat.mul_le_mul_right ((n - 2).choose (q - 1)) hge
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Conditioning on all edges incident to `v`, for any nonnegative weight function `w : ℕ → ℝ`
depending only on `vertexDegree H v`,
`E[w(deg(v)) * 1_{passesRegGate H v}] ≤
  (8 / √((n - 2).choose (q - 1) * p * (1 - p))) * E[w(deg(v))]`. -/
theorem er_expect_weight_mul_passesRegGate_le {n q : ℕ} (hq : 2 ≤ q) (hqn : q + 1 ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1) (v : Fin n) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp1.le)
    ∑ x : QEdge n q → Bool,
      (μ x).toReal * (w (vertexDegree (indicatorToHypergraph x) v) *
        (by classical exact if passesRegGate (indicatorToHypergraph x) v then (1 : ℝ) else 0)) ≤
      (8 / Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) *
        ∑ x : QEdge n q → Bool, (μ x).toReal * w (vertexDegree (indicatorToHypergraph x) v) := by
  classical
  intro μ
  let Iv : Finset (QEdge n q) := Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)
  let eSplit : (QEdge n q → Bool) ≃ ({e : QEdge n q // e ∈ Iv} → Bool) ×
      ({e : QEdge n q // e ∉ Iv} → Bool) :=
    { toFun := fun x ↦ (fun a ↦ x a.1, fun b ↦ x b.1)
      invFun := fun f e ↦ if he : e ∈ Iv then f.1 ⟨e, he⟩ else f.2 ⟨e, he⟩
      left_inv := fun x ↦ by ext e; by_cases he : e ∈ Iv <;> simp [he]
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext ⟨e, he⟩ <;> simp [he] }
  let μ₁ (f : {e : QEdge n q // e ∈ Iv} → Bool) : ℝ :=
    ∏ a : {e : QEdge n q // e ∈ Iv}, (bernoulliPMF p hp1.le (f a)).toReal
  let μ₂ (g : {e : QEdge n q // e ∉ Iv} → Bool) : ℝ :=
    ∏ b : {e : QEdge n q // e ∉ Iv}, (bernoulliPMF p hp1.le (g b)).toReal
  have hpi_factor : ∀ x : QEdge n q → Bool,
      (μ x).toReal = μ₁ (eSplit x).1 * μ₂ (eSplit x).2 := by
    intro x
    rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl Iv]
    congr 1
    · rw [← Finset.prod_coe_sort Iv]; rfl
    · rw [← Finset.prod_coe_sort Ivᶜ]
      refine Finset.prod_bij (fun a _ ↦ ⟨a.1, Finset.mem_compl.mp a.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {e : QEdge n q // e ∉ Iv} ↦ z.1) h))
        (fun b _ ↦ ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  -- `deg(v)` depends ONLY on `f = (eSplit x).1`
  let degV (f : {e : QEdge n q // e ∈ Iv} → Bool) : ℕ :=
    (Finset.univ.filter (fun a : {e : QEdge n q // e ∈ Iv} ↦ f a = true)).card
  have hdegV_eq : ∀ f g, vertexDegree (indicatorToHypergraph (eSplit.symm (f, g))) v = degV f := by
    intro f g
    rw [vertexDegree_eq_card_filter]
    refine Finset.card_bij (fun e he ↦ ⟨⟨e, (indicatorToHypergraph _).edge_card e
        (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩⟩)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ congrArg (fun z : {e : QEdge n q // e ∈ Iv} ↦ z.1.1) h)
      (fun a ha ↦ ?_)
    · rcases Finset.mem_filter.mp he with ⟨heE, hv⟩
      have hx := (mem_indicatorToHypergraph_iff _ ⟨e,
        (indicatorToHypergraph _).edge_card e heE⟩).mp heE
      have hmem : ⟨e, (indicatorToHypergraph _).edge_card e heE⟩ ∈ Iv :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      simpa [eSplit, hmem] using hx
    · rcases Finset.mem_filter.mp ha with ⟨_, hfa⟩
      refine ⟨a.1.1, Finset.mem_filter.mpr ⟨(mem_indicatorToHypergraph_iff _ a.1).mpr ?_,
        (Finset.mem_filter.mp a.2).2⟩, rfl⟩
      simpa [eSplit, a.2] using hfa
  -- Re-index both sums via `eSplit`
  have hlhs :
      ∑ x : QEdge n q → Bool,
        (μ x).toReal * (w (vertexDegree (indicatorToHypergraph x) v) *
          (if passesRegGate (indicatorToHypergraph x) v then (1 : ℝ) else 0)) =
      ∑ f : {e : QEdge n q // e ∈ Iv} → Bool,
        μ₁ f * w (degV f) *
          ∑ g : {e : QEdge n q // e ∉ Iv} → Bool,
            μ₂ g * (if passesRegGate (indicatorToHypergraph (eSplit.symm (f,
              g))) v then 1 else 0) := by
    rw [Fintype.sum_equiv eSplit _ (fun fg ↦
      μ₁ fg.1 * w (degV fg.1) *
        (μ₂ fg.2 * (if passesRegGate (indicatorToHypergraph (eSplit.symm fg)) v then 1 else 0)))
      (fun x ↦ by
        rw [hpi_factor x]
        have hx : eSplit.symm (eSplit x) = x := eSplit.symm_apply_apply x
        have hd : vertexDegree (indicatorToHypergraph x) v = degV (eSplit x).1 := by
          conv_lhs => rw [← hx]
          exact hdegV_eq (eSplit x).1 (eSplit x).2
        rw [hx, hd]; ring)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ ↦ by dsimp only; rw [← Finset.mul_sum]
  have hrhs :
      ∑ x : QEdge n q → Bool, (μ x).toReal * w (vertexDegree (indicatorToHypergraph x) v) =
      ∑ f : {e : QEdge n q // e ∈ Iv} → Bool, μ₁ f * w (degV f) := by
    rw [Fintype.sum_equiv eSplit _ (fun fg ↦ μ₁ fg.1 * w (degV fg.1) * μ₂ fg.2) (fun x ↦ by
      rw [hpi_factor x]
      have hx : eSplit.symm (eSplit x) = x := eSplit.symm_apply_apply x
      have hd : vertexDegree (indicatorToHypergraph x) v = degV (eSplit x).1 := by
        conv_lhs => rw [← hx]
        exact hdegV_eq (eSplit x).1 (eSplit x).2
      rw [hd]; ring)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum]
    have hμ2 : ∑ g : {e : QEdge n q // e ∉ Iv} → Bool, μ₂ g = 1 := by
      simp only [μ₂]
      rw [← Fintype.prod_sum
        (fun (_ : {e : QEdge n q // e ∉ Iv}) (b : Bool) ↦ (bernoulliPMF p hp1.le b).toReal)]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [bernoulliPMF_true, bernoulliPMF_false, ENNReal.coe_toReal]
      have hsub : ((1 - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := NNReal.coe_sub hp1.le
      linarith
    rw [hμ2, mul_one]
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hμ1_nn : 0 ≤ μ₁ f := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rw [mul_comm (8 / Real.sqrt _)]
  by_cases hf0 : degV f = 0
  · have hzero : ∀ g : {e : QEdge n q // e ∉ Iv} → Bool,
        ¬ passesRegGate (indicatorToHypergraph (eSplit.symm (f, g))) v := by
      intro g hreg
      have h1 := (passesRegGate_iff _ _).mp hreg |>.1
      rw [hdegV_eq f g, hf0] at h1; omega
    have hsum0 :
        ∑ g : {e : QEdge n q // e ∉ Iv} → Bool,
          μ₂ g * (if passesRegGate (indicatorToHypergraph (eSplit.symm (f,
            g))) v then (1 : ℝ) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun g _ ↦ by simp [hzero g]
    rw [hsum0, mul_zero]
    exact mul_nonneg (mul_nonneg hμ1_nn (hw (degV f)))
      (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  · -- Since `degV f ≥ 1`, pick `a₀ ∈ Iv` with `f a₀ = true` and `u₀ ∈ a₀.1.1`, `u₀ ≠ v`
    have hne : (Finset.univ.filter (fun a : {e : QEdge n q // e ∈ Iv} ↦ f a = true)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hf0)
    obtain ⟨a₀, ha₀⟩ := hne
    have hfa₀ : f a₀ = true := (Finset.mem_filter.mp ha₀).2
    have hva₀ : v ∈ a₀.1.1 := (Finset.mem_filter.mp a₀.2).2
    have hother : (a₀.1.1.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := Finset.card_erase_of_mem hva₀
      rw [hemp, Finset.card_empty, a₀.1.2] at hcard; omega
    obtain ⟨u₀, hu₀⟩ := hother
    have hu₀_ne : u₀ ≠ v := (Finset.mem_erase.mp hu₀).1
    have hu₀_mem : u₀ ∈ a₀.1.1 := (Finset.mem_erase.mp hu₀).2
    -- Split `vertexDegree H u₀ = d_shared(f) + d_ext(g)` where `d_ext(g)` counts `e ∈ Ivᶜ` with `u₀
    -- ∈ e`
    let dShared : ℕ :=
      (Finset.univ.filter (fun a : {e : QEdge n q // e ∈ Iv} ↦ u₀ ∈ a.1.1 ∧ f a = true)).card
    let Uext : Finset {e : QEdge n q // e ∉ Iv} :=
      Finset.univ.filter (fun b : {e : QEdge n q // e ∉ Iv} ↦ u₀ ∈ b.1.1)
    have hUext_card : Uext.card = (n - 2).choose (q - 1) := by
      rw [← card_qEdges_containing_not hq (by omega) hu₀_ne]
      refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
      · rcases Finset.mem_filter.mp hb with ⟨_, hu⟩
        have hnotv : v ∉ b.1.1 := by
          have hb' := b.2; simp only [Iv, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
          exact hb'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hnotv⟩
      · rcases Finset.mem_filter.mp he with ⟨_, hu, hv⟩
        have hnotIv : e ∉ Iv := by simp [Iv, hv]
        exact ⟨⟨e, hnotIv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    have hgate_imp : ∀ g : {e : QEdge n q // e ∉ Iv} → Bool,
        passesRegGate (indicatorToHypergraph (eSplit.symm (f, g))) v →
        (Uext.filter (fun b ↦ g b = true)).card = degV f - dShared := by
      intro g hreg
      have hu₀_ball : u₀ ∈ pBallVerts (indicatorToHypergraph (eSplit.symm (f, g))) v 1 := by
        rw [mem_pBallVerts_one_iff]
        refine Or.inr ⟨a₀.1.1, (mem_indicatorToHypergraph_iff _ a₀.1).mpr ?_, hva₀, hu₀_mem⟩
        simpa [eSplit, a₀.2] using hfa₀
      have hdeq : vertexDegree (indicatorToHypergraph (eSplit.symm (f, g))) u₀ = degV f := by
        rw [← hdegV_eq f g]
        exact (passesRegGate_iff _ _).mp hreg |>.2 u₀ hu₀_ball
      have hsplit_u :
          vertexDegree (indicatorToHypergraph (eSplit.symm (f, g))) u₀ =
            dShared + (Uext.filter (fun b ↦ g b = true)).card := by
        rw [vertexDegree_eq_card_filter]
        let E_u := (indicatorToHypergraph (eSplit.symm (f, g))).edges.filter (u₀ ∈ ·)
        have hpart : E_u.card = (E_u.filter (v ∈ ·)).card + (E_u.filter (v ∉ ·)).card :=
          (Finset.card_filter_add_card_filter_not (s := E_u) (p := fun e ↦ v ∈ e)).symm
        rw [hpart]
        congr 1
        · refine Finset.card_bij
            (fun e he ↦ ⟨⟨e, (indicatorToHypergraph _).edge_card e
                (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩)
            (fun e he ↦ ?_)
            (fun _ _ _ _ h ↦ congrArg (fun z : {e : QEdge n q // e ∈ Iv} ↦ z.1.1) h)
            (fun a ha ↦ ?_)
          · rcases Finset.mem_filter.mp he with ⟨heEu, hv⟩
            rcases Finset.mem_filter.mp heEu with ⟨heE, hu⟩
            have hmem : ⟨e, (indicatorToHypergraph _).edge_card e heE⟩ ∈ Iv :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
            have hx := (mem_indicatorToHypergraph_iff _ ⟨e,
              (indicatorToHypergraph _).edge_card e heE⟩).mp heE
            simp only [eSplit, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hx⟩
          · rcases Finset.mem_filter.mp ha with ⟨_, hu, hfa⟩
            refine ⟨a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(mem_indicatorToHypergraph_iff _ a.1).mpr (by simpa [eSplit, a.2] using hfa), hu⟩,
              (Finset.mem_filter.mp a.2).2⟩, rfl⟩
        · refine Finset.card_bij
            (fun e he ↦ ⟨⟨e, (indicatorToHypergraph _).edge_card e
                (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1⟩,
              by simp [Iv, (Finset.mem_filter.mp he).2]⟩)
            (fun e he ↦ ?_)
            (fun _ _ _ _ h ↦ congrArg (fun z : {e : QEdge n q // e ∉ Iv} ↦ z.1.1) h)
            (fun b hb ↦ ?_)
          · rcases Finset.mem_filter.mp he with ⟨heEu, hnv⟩
            rcases Finset.mem_filter.mp heEu with ⟨heE, hu⟩
            have hnotIv : ⟨e, (indicatorToHypergraph _).edge_card e heE⟩ ∉ Iv := by simp [Iv, hnv]
            have hx := (mem_indicatorToHypergraph_iff _ ⟨e,
              (indicatorToHypergraph _).edge_card e heE⟩).mp heE
            simp only [eSplit, Equiv.coe_fn_symm_mk, hnotIv, ↓reduceDIte] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hx⟩
          · rcases Finset.mem_filter.mp hb with ⟨hbU, hgb⟩
            have hu : u₀ ∈ b.1.1 := (Finset.mem_filter.mp hbU).2
            have hnv : v ∉ b.1.1 := by
              have hb' := b.2; simp only [Iv, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
              exact hb'
            refine ⟨b.1.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(mem_indicatorToHypergraph_iff _ b.1).mpr (by simpa [eSplit, b.2] using hgb), hu⟩,
              hnv⟩, rfl⟩
      omega
    -- Bound the inner sum over `g` by the binomial probability `binomWeight Uext.card p (degV f -
    -- dShared)`
    let S_ext : Finset (QEdge n q) := Finset.univ.filter (fun e : QEdge n q ↦ u₀ ∈ e.1 ∧ v ∉ e.1)
    have hinner :
        ∑ g : {e : QEdge n q // e ∉ Iv} → Bool,
          μ₂ g * (if passesRegGate (indicatorToHypergraph (eSplit.symm (f,
            g))) v then (1 : ℝ) else 0) ≤
        binomWeight ((n - 2).choose (q - 1)) (p : ℝ) (degV f - dShared) := by
      -- Compare pointwise with the `μ₂`-probability of `(Uext.filter (g · = true)).card = degV f -
      -- dShared`
      have h1 :
          ∑ g : {e : QEdge n q // e ∉ Iv} → Bool,
            μ₂ g * (if passesRegGate (indicatorToHypergraph (eSplit.symm (f,
              g))) v then (1 : ℝ) else 0) ≤
          ∑ g : {e : QEdge n q // e ∉ Iv} → Bool,
            μ₂ g * (if (Uext.filter (fun b ↦ g b = true)).card =
              degV f - dShared then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        have hμ2_nn : 0 ≤ μ₂ g := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        by_cases hrg : passesRegGate (indicatorToHypergraph (eSplit.symm (f, g))) v
        · simp only [hrg, hgate_imp g hrg, ↓reduceIte, le_refl]
        · simp only [hrg, ↓reduceIte, mul_zero]
          split_ifs <;> positivity
      refine h1.trans_eq ?_
      -- Evaluate `∑ g, μ₂ g * 1_{(Uext.filter (g · = true)).card = k}` via
      -- `er_prob_subset_count_eq`!
      have heq_full :
          ∑ g : {e : QEdge n q // e ∉ Iv} → Bool,
            μ₂ g * (if (Uext.filter (fun b ↦ g b = true)).card =
              degV f - dShared then (1 : ℝ) else 0) =
          (μ.toOuterMeasure
            {x : QEdge n q →
              Bool | (S_ext.filter (fun e ↦ x e = true)).card = degV f - dShared}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        symm
        rw [Fintype.sum_equiv eSplit _ (fun fg ↦
          μ₁ fg.1 * (μ₂ fg.2 * (if (Uext.filter (fun b ↦ fg.2 b = true)).card = degV f - dShared
            then (1 : ℝ) else 0))) (fun x ↦ by
            rw [hpi_factor x]
            have hcnt : (S_ext.filter (fun e ↦ x e = true)).card =
                (Uext.filter (fun b ↦ (eSplit x).2 b = true)).card := by
              refine Finset.card_bij
                (fun e he ↦ ⟨e, by
                  have hnv := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2
                  simp [Iv, hnv]⟩)
                (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1⟩,
                  (Finset.mem_filter.mp he).2⟩)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun b hb ↦ ?_)
              rcases Finset.mem_filter.mp hb with ⟨hbU, hxb⟩
              have hu := (Finset.mem_filter.mp hbU).2
              have hnv : v ∉ b.1.1 := by
                have hb' := b.2; simp only [Iv, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
                exact hb'
              exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hu, hnv⟩, hxb⟩, rfl⟩
            simp only [Set.mem_ofPred_eq, hcnt]; ring)]
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
        have hfactor :
            (∑ x : {e : QEdge n q // e ∈ Iv} → Bool,
              μ₁ x * ∑ i : {e : QEdge n q // e ∉ Iv} → Bool,
                μ₂ i * (if (Uext.filter (fun b ↦ i b = true)).card = degV f - dShared
                  then (1 : ℝ) else 0)) =
            (∑ x : {e : QEdge n q // e ∈ Iv} → Bool, μ₁ x) *
              ∑ i : {e : QEdge n q // e ∉ Iv} → Bool,
                μ₂ i * (if (Uext.filter (fun b ↦ i b = true)).card = degV f - dShared
                  then (1 : ℝ) else 0) := (Finset.sum_mul _ _ _).symm
        rw [hfactor]
        have hμ1_sum : ∑ f' : {e : QEdge n q // e ∈ Iv} → Bool, μ₁ f' = 1 := by
          simp only [μ₁]
          rw [← Fintype.prod_sum
            (fun (_ : {e : QEdge n q // e ∈ Iv}) (b : Bool) ↦ (bernoulliPMF p hp1.le b).toReal)]
          refine Finset.prod_eq_one fun _ _ ↦ ?_
          rw [Fintype.sum_bool]
          simp only [bernoulliPMF_true, bernoulliPMF_false, ENNReal.coe_toReal]
          have hsub : ((1 - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := NNReal.coe_sub hp1.le
          linarith
        rw [hμ1_sum, one_mul]
      rw [heq_full, er_prob_subset_count_eq p hp1.le S_ext (degV f - dShared),
        card_qEdges_containing_not hq (by omega) hu₀_ne]
    have hpos : 0 < (n - 2).choose (q - 1) := Nat.choose_pos (by omega)
    have hbin := binomWeight_le_div_sqrt hpos (NNReal.coe_pos.mpr hp0) (by exact_mod_cast hp1)
      (degV f - dShared)
    have hw_nn : 0 ≤ μ₁ f * w (degV f) := mul_nonneg hμ1_nn (hw (degV f))
    exact mul_le_mul_of_nonneg_left (hinner.trans hbin) hw_nn

/-! ### Khintchine `L^1` lower bound for Rademacher sums -/

/-- Exact second and fourth moments of a Rademacher sum `S(ξ) = ∑ i : Fin m, spinSign (ξ i)`
over `ξ : Fin m → Bool`. -/
private lemma rademacher_sq_and_fourth_sum (m : ℕ) :
    (∑ ξ : Fin m → Bool, (∑ i : Fin m, spinSign (ξ i)) ^ 2 = (m : ℝ) * (2 : ℝ) ^ m) ∧
    (∑ ξ : Fin m → Bool, (∑ i : Fin m, spinSign (ξ i)) ^ 4 ≤ 3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
  classical
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  -- Involution helper: flipping coordinate `a` negates any product with odd multiplicity at `a`
  have hflip_zero : ∀ (f : (Fin m → Bool) → ℝ) (a : Fin m),
      (∀ ξ : Fin m → Bool, f (Function.update ξ a (!ξ a)) = - f ξ) →
      ∑ ξ : Fin m → Bool, f ξ = 0 := by
    intro f a hneg
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun ξ ↦ Function.update ξ a (!ξ a)
        invFun := fun ξ ↦ Function.update ξ a (!ξ a)
        left_inv := fun ξ ↦ by
          ext j; by_cases hja : j = a <;> simp [Function.update, hja]
        right_inv := fun ξ ↦ by
          ext j; by_cases hja : j = a <;> simp [Function.update, hja] }
    have hsum : ∑ ξ : Fin m → Bool, f ξ = ∑ ξ : Fin m → Bool, f (flip ξ) :=
      (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
    have hneg_sum : ∑ ξ : Fin m → Bool, f (flip ξ) = - ∑ ξ : Fin m → Bool, f ξ := by
      simp_rw [flip, Equiv.coe_fn_mk, hneg, Finset.sum_neg_distrib]
    linarith
  have hspin_not : ∀ b : Bool, spinSign (!b) = - spinSign b := by intro b; cases b <;> norm_num
  constructor
  · -- Second moment
    have hexp : ∀ ξ : Fin m → Bool,
        (∑ i : Fin m, spinSign (ξ i)) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, spinSign (ξ i) * spinSign (ξ j) := fun ξ ↦ by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin m,
        ∑ ξ : Fin m → Bool, ∑ j : Fin m, spinSign (ξ i) * spinSign (ξ j) =
          ∑ j : Fin m, ∑ ξ : Fin m → Bool, spinSign (ξ i) * spinSign (ξ j) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    have hterm : ∀ i j : Fin m,
        ∑ ξ : Fin m → Bool, spinSign (ξ i) * spinSign (ξ j) =
          if i = j then (2 : ℝ) ^ m else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, spinSign_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, hcard]
      · simp only [hij, ↓reduceIte]
        refine hflip_zero _ i fun ξ ↦ ?_
        have hji : j ≠ i := fun h ↦ hij h.symm
        simp [Function.update, hji, hspin_not]
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · -- Fourth moment
    have hexp : ∀ ξ : Fin m → Bool,
        (∑ i : Fin m, spinSign (ξ i)) ^ 4 =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
            spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄) := fun ξ ↦ by
      have hsq : (∑ i : Fin m, spinSign (ξ i)) ^ 4 =
          ((∑ i : Fin m, spinSign (ξ i)) * (∑ i : Fin m, spinSign (ξ i))) *
          ((∑ i : Fin m, spinSign (ξ i)) * (∑ i : Fin m, spinSign (ξ i))) := by ring
      have h2 : (∑ i : Fin m, spinSign (ξ i)) * (∑ i : Fin m, spinSign (ξ i)) =
          ∑ i₁ : Fin m, ∑ i₂ : Fin m, spinSign (ξ i₁) * spinSign (ξ i₂) := Finset.sum_mul_sum ..
      rw [hsq, h2]
      calc (∑ i₁ : Fin m, ∑ i₂ : Fin m, spinSign (ξ i₁) * spinSign (ξ i₂)) *
            (∑ i₃ : Fin m, ∑ i₄ : Fin m, spinSign (ξ i₃) * spinSign (ξ i₄))
          = ∑ i₁ : Fin m, (∑ i₂ : Fin m, spinSign (ξ i₁) * spinSign (ξ i₂)) *
              (∑ i₃ : Fin m, ∑ i₄ : Fin m, spinSign (ξ i₃) * spinSign (ξ i₄)) :=
            Finset.sum_mul ..
        _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m, (spinSign (ξ i₁) * spinSign (ξ i₂)) *
              (∑ i₃ : Fin m, ∑ i₄ : Fin m, spinSign (ξ i₃) * spinSign (ξ i₄)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
        _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
              spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₄ _ ↦ by ring
    simp_rw [hexp]
    -- Commute `∑ ξ` inside the 4 sums
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))]
    have hquad : ∀ i₁ i₂ i₃ i₄ : Fin m,
        ∑ ξ : Fin m → Bool,
          spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄) ≤
        ((if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
         (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
         (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0)) * (2 : ℝ) ^ m := by
      intro i₁ i₂ i₃ i₄
      by_cases hpair : (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
      · have hle1 : ∀ ξ : Fin m → Bool,
            spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄) ≤ 1 := by
          intro ξ
          have h1 :
              |spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄)| = 1 := by
            simp [abs_mul]
          exact (le_abs_self _).trans h1.le
        have hsum_le : ∑ ξ : Fin m → Bool,
            spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄) ≤
              (2 : ℝ) ^ m := by
          calc _ ≤ ∑ _ξ : Fin m → Bool, (1 : ℝ) := Finset.sum_le_sum fun ξ _ ↦ hle1 ξ
            _ = (2 : ℝ) ^ m := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hge1 : (1 : ℝ) ≤ (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
            (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
            (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [h1, h2] <;> split_ifs <;> linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
      · -- Not paired: some coordinate occurs with multiplicity 1 or 3 (odd), so sum = 0
        have hzero :
            ∑ ξ : Fin m → Bool,
              spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄) = 0 := by
          have hodd_exists : ∃ a : Fin m,
              ((if i₁ = a then 1 else 0) + (if i₂ = a then 1 else 0) +
               (if i₃ = a then 1 else 0) + (if i₄ = a then 1 else 0)) % 2 = 1 := by
            by_cases h12 : i₁ = i₂
            · by_cases h34 : i₃ = i₄
              · exact absurd (Or.inl ⟨h12, h34⟩) hpair
              · by_cases h13 : i₁ = i₃
                · exact ⟨i₄, by subst h12 h13; simp [h34]⟩
                · exact ⟨i₃, by subst h12; simp [h13, Ne.symm h34]⟩
            · by_cases h13 : i₁ = i₃
              · by_cases h24 : i₂ = i₄
                · exact absurd (Or.inr (Or.inl ⟨h13, h24⟩)) hpair
                · by_cases h14 : i₁ = i₄
                  · exact ⟨i₂, by subst h13 h14; simp [h12]⟩
                  · exact ⟨i₄, by subst h13; simp [h14, h24]⟩
              · by_cases h14 : i₁ = i₄
                · by_cases h23 : i₂ = i₃
                  · exact absurd (Or.inr (Or.inr ⟨h14, h23⟩)) hpair
                  · exact ⟨i₂, by subst h14; simp [h12, Ne.symm h23]⟩
                · exact ⟨i₁, by simp [Ne.symm h12, Ne.symm h13, Ne.symm h14]⟩
          obtain ⟨a, ha⟩ := hodd_exists
          refine hflip_zero _ a fun ξ ↦ ?_
          have hfac : ∀ j : Fin m, spinSign (Function.update ξ a (!ξ a) j) =
              (if j = a then -1 else 1) * spinSign (ξ j) := fun j ↦ by
            by_cases hja : j = a
            · subst hja; simp [Function.update, hspin_not]
            · simp [Function.update, hja]
          simp_rw [hfac]
          have hsign :
              (if i₁ = a then (-1 : ℝ) else 1) * (if i₂ = a then (-1 : ℝ) else 1) *
              (if i₃ = a then (-1 : ℝ) else 1) * (if i₄ = a then (-1 : ℝ) else 1) = -1 := by
            by_cases c1 : i₁ = a <;> by_cases c2 : i₂ = a <;>
              by_cases c3 : i₃ = a <;> by_cases c4 : i₄ = a <;>
              simp [c1, c2, c3, c4] at ha ⊢
          calc ((if i₁ = a then (-1 : ℝ) else 1) * spinSign (ξ i₁)) *
                ((if i₂ = a then (-1 : ℝ) else 1) * spinSign (ξ i₂)) *
                ((if i₃ = a then (-1 : ℝ) else 1) * spinSign (ξ i₃)) *
                ((if i₄ = a then (-1 : ℝ) else 1) * spinSign (ξ i₄))
              = ((if i₁ = a then (-1 : ℝ) else 1) * (if i₂ = a then (-1 : ℝ) else 1) *
                  (if i₃ = a then (-1 : ℝ) else 1) * (if i₄ = a then (-1 : ℝ) else 1)) *
                  (spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄)) := by ring
            _ = -(spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄)) := by
                rw [hsign]; ring
        rw [hzero]
        have hnn : 0 ≤ (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
            (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
            (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        exact mul_nonneg hnn (by positivity)
    calc ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
          ∑ ξ : Fin m → Bool,
            spinSign (ξ i₁) * spinSign (ξ i₂) * spinSign (ξ i₃) * spinSign (ξ i₄)
        ≤ ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
            ((if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
             (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) +
             (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0)) * (2 : ℝ) ^ m :=
          Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
            Finset.sum_le_sum fun i₃ _ ↦ Finset.sum_le_sum fun i₄ _ ↦ hquad i₁ i₂ i₃ i₄
      _ = 3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by
          have h1 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
              (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
            have : ∀ i₁ i₂ i₃ i₄ : Fin m,
                (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) =
                  (if i₁ = i₂ then (1 : ℝ) else 0) * (if i₃ = i₄ then (1 : ℝ) else 0) := by
              intro i₁ i₂ i₃ i₄; split_ifs <;> simp_all
            simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul]
            simp [sq]
          have h2 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
              (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
            have : ∀ i₁ i₂ i₃ i₄ : Fin m,
                (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0) =
                  (if i₁ = i₃ then (1 : ℝ) else 0) * (if i₂ = i₄ then (1 : ℝ) else 0) := by
              intro i₁ i₂ i₃ i₄; split_ifs <;> simp_all
            simp_rw [this]
            simp [Finset.sum_ite_eq, Finset.mem_univ, sq]
          have h3 : ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m, ∑ i₄ : Fin m,
              (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
            have : ∀ i₁ i₂ i₃ i₄ : Fin m,
                (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0) =
                  (if i₁ = i₄ then (1 : ℝ) else 0) * (if i₂ = i₃ then (1 : ℝ) else 0) := by
              intro i₁ i₂ i₃ i₄; split_ifs <;> simp_all
            simp_rw [this]
            simp [Finset.sum_ite_eq, Finset.mem_univ, sq]
          simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
          rw [h1, h2, h3]
          ring

/-- **Khintchine `L^1` lower bound for Rademacher sums**:
`E_{ξ ∼ Unif(Bool^m)}[|∑_{i : Fin m} spinSign (ξ i)|] ≥ √(m / 3)`. -/
theorem rademacher_abs_sum_mean_ge (m : ℕ) :
    Real.sqrt ((m : ℝ) / 3) ≤
      (∑ ξ : Fin m → Bool, |∑ i : Fin m, spinSign (ξ i)|) / (2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let f : (Fin m → Bool) → ℝ := fun ξ ↦ |∑ i : Fin m, spinSign (ξ i)|
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun _ ↦ abs_nonneg _
  let M1 := ∑ ξ : Fin m → Bool, f ξ
  let M2 := ∑ ξ : Fin m → Bool, f ξ ^ 2
  let M3 := ∑ ξ : Fin m → Bool, f ξ ^ 3
  let M4 := ∑ ξ : Fin m → Bool, f ξ ^ 4
  have h24 := rademacher_sq_and_fourth_sum m
  have hM2 : M2 = (m : ℝ) * (2 : ℝ) ^ m := by
    simpa [M2, f, sq_abs] using h24.1
  have hM4 : M4 ≤ 3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by
    have heq : ∀ ξ : Fin m → Bool, f ξ ^ 4 = (∑ i : Fin m, spinSign (ξ i)) ^ 4 := fun ξ ↦ by
      simp only [f]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    simpa [M4, heq] using h24.2
  have hcs1 : M2 ^ 2 ≤ M1 * M3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun ξ ↦ Real.sqrt (f ξ)) (fun ξ ↦ Real.sqrt (f ξ ^ 3))
    have hL : ∑ ξ : Fin m → Bool, Real.sqrt (f ξ) * Real.sqrt (f ξ ^ 3) = M2 := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [← Real.sqrt_mul (hf_nn ξ), show f ξ * f ξ ^ 3 = (f ξ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hR1 : ∑ ξ : Fin m → Bool, Real.sqrt (f ξ) ^ 2 = M1 :=
      Finset.sum_congr rfl fun ξ _ ↦ Real.sq_sqrt (hf_nn ξ)
    have hR2 : ∑ ξ : Fin m → Bool, Real.sqrt (f ξ ^ 3) ^ 2 = M3 :=
      Finset.sum_congr rfl fun ξ _ ↦ Real.sq_sqrt (pow_nonneg (hf_nn ξ) 3)
    rwa [hL, hR1, hR2] at h
  have hcs2 : M3 ^ 2 ≤ M2 * M4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun ξ ↦ f ξ) (fun ξ ↦ f ξ ^ 2)
    have hL : ∑ ξ : Fin m → Bool, f ξ * f ξ ^ 2 = M3 :=
      Finset.sum_congr rfl fun ξ _ ↦ by ring
    have hR2 : ∑ ξ : Fin m → Bool, (f ξ ^ 2) ^ 2 = M4 :=
      Finset.sum_congr rfl fun ξ _ ↦ by ring
    rwa [hL, hR2] at h
  have hM2_pos : 0 < M2 := by
    rw [hM2]
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun ξ _ ↦ hf_nn ξ
  have hM3_pos : 0 < M3 := by
    by_contra hle
    push Not at hle
    have hM3_nn : 0 ≤ M3 := Finset.sum_nonneg fun ξ _ ↦ pow_nonneg (hf_nn ξ) 3
    have h0 : M3 = 0 := le_antisymm hle hM3_nn
    rw [h0, mul_zero] at hcs1
    nlinarith
  -- From `M2^2 ≤ M1 * M3` and `M3^2 ≤ M2 * M4`, deduce `M2^3 ≤ M1^2 * M4`
  have hM23 : M2 ^ 3 ≤ M1 ^ 2 * M4 := by
    have h1 : M2 ^ 4 ≤ M1 ^ 2 * M3 ^ 2 := by
      have : (M2 ^ 2) ^ 2 ≤ (M1 * M3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
      nlinarith
    have h2 : M2 ^ 4 ≤ M1 ^ 2 * (M2 * M4) :=
      h1.trans (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg M1))
    nlinarith
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsq_ge : (m : ℝ) / 3 ≤ (M1 / (2 : ℝ) ^ m) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]
    have h3 : ((m : ℝ) * (2 : ℝ) ^ m) ^ 3 ≤ M1 ^ 2 * (3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
      rw [← hM2]
      exact hM23.trans (mul_le_mul_of_nonneg_left hM4 (sq_nonneg M1))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfac_pos : (0 : ℝ) < (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by positivity
    nlinarith
  calc Real.sqrt ((m : ℝ) / 3) ≤ Real.sqrt ((M1 / (2 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = M1 / (2 : ℝ) ^ m := Real.sqrt_sq (div_nonneg hM1_nn hpow2_pos.le)

end

end Papers.arxiv_2404_06087
