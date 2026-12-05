module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, "Enhanced Deterministic
   Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint
   with Linear Query Complexity", arXiv:2405.12252, https://arxiv.org/abs/2405.12252. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12252.SmallCostAnalysis
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Cost Regime Analysis (Lemma 2) and Main Theorem (Theorem 1)

This module completes the theoretical analysis of Section 3 (`main.tex:432-543`) of Canh V. Pham,
*Enhanced Deterministic Approximation Algorithm for Non-monotone Submodular Maximization under
Knapsack Constraint with Linear Query Complexity* (`arXiv:2405.12252`):

* **Lemma 2 (`lem:dla2`, `main.tex:432-446`)** (`lemma_r_large_one_side`, `lemma_r_large_of_trace`,
  `lemma_r_large_literal`, `lemma_r_large`, `lemma_r_large_case1_union`): when
  `c r ≥ (1 - \epsilon') B`, both the literal algorithm `\EDL` and the repaired algorithm `\EDL^+`
  satisfy the six-clause disjunction `(a ∨ b ∨ c) ∧ (d ∨ e ∨ f)` literally as stated on
  `main.tex:434-444` (in fact `(a ∨ c) ∧ (d ∨ f)` holds unconditionally, and Case 1 additionally
  yields `f (O ∪ X) ≤ 2 f S + \epsilon'(1 - \epsilon') \opt`).
* **Theorem 1 (`theo:dla`, `main.tex:510-513`)** (`theorem_edl_of_approx`, `edl_feasible`,
  `edl_approx`, `theorem_edl`, `theorem_edl_half`): for every `\epsilon ∈ (0, 1)`, the
  deterministic algorithm `edl` / `edlQuery` returns a feasible solution `S` with
  `f O ≤ (5 + \epsilon) f S` (including the missing Case `(c) ∧ (f)` from `main.tex:524`) in at
  most `(2 * edlLastIter ε + 7) * n` value-oracle queries
  (`≤ 300 n (1 + \log(1/\epsilon)) / \epsilon` on `(0, 1)` and
  `≤ 650 n \log(1/\epsilon) / \epsilon` on `(0, 1/2]`).

## Main results

* `Papers.arxiv_2405_12252.lemma_r_large_of_trace`,
  `Papers.arxiv_2405_12252.lemma_r_large_literal`,
  `Papers.arxiv_2405_12252.lemma_r_large`: Lemma 2 (`lem:dla2`).
* `Papers.arxiv_2405_12252.theorem_edl_of_approx`,
  `Papers.arxiv_2405_12252.theorem_edl`,
  `Papers.arxiv_2405_12252.theorem_edl_half`: Theorem 1 (`theo:dla`, repaired `\EDL^+`).
-/

public section

open Cslib
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query

namespace Papers.arxiv_2405_12252

/-! ## Lemma 2 (`lem:dla2`, `main.tex:432-508`) -/

section Lemma2

variable {α : Type*} [DecidableEq α]

/-- One-sided core of Lemma 2 (`lem:dla2`, `main.tex:432-508`): when `c r ≥ (1 - \epsilon') B`,
either (a) `S_val ≥ (1 - \epsilon')^2 / 5 * f O` or (c) there exists `X' ⊆ st.setX` such that
`f (O' ∪ X') ≤ 2 * S_val + \epsilon' * f O / 5`. This uses only `f X ≤ S_val` and `f Y ≤ S_val`,
so it holds for both literal `\EDL` and repaired `\EDL^+`. -/
theorem lemma_r_large_one_side
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hO : IsFeasible V c B O) (hr_max : IsMaxCostElem c O r)
    (hM_le : M ≤ f O) (hopt_le : f O ≤ 19 * M)
    (hr_large : (1 - epsPrime ε) * B ≤ c r)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val) :
    ((1 - epsPrime ε) ^ 2 / 5 * f O ≤ S_val) ∨
      ∃ X' : Finset α, X' ⊆ st.setX ∧
        f (O.erase r ∪ X') ≤ 2 * S_val + epsPrime ε * f O / 5 := by
  have hM : 0 ≤ M := by linarith [hnonneg O]
  have hS_nn : 0 ≤ S_val := (hnonneg st.setX).trans hSX
  by_cases hopt0 : f O ≤ 0
  · left
    have hfO_eq : f O = 0 := le_antisymm hopt0 (hnonneg O)
    simp [hfO_eq, hS_nn]
  have hopt_pos : 0 < f O := lt_of_not_ge hopt0
  set O' := O.erase r
  set yL := yListOf st.events
  have hgainY_nn : ∀ e ∈ yL, 0 ≤ marginalGain f (beforeSet yL e) e := by
    simpa [yL, EDLState.swap_events, xListOf_map_swap] using
      htr.swap.xList_gain_nonneg hc_pos hM hB hε0 hε1
  have hO'_cost : modularSum c O' ≤ epsPrime ε * B := by
    have hsplit := Finset.sum_erase_add O c hr_max.mem
    change modularSum c O' + c r = modularSum c O at hsplit
    linarith [hO.cost_le]
  have hcr_le : c r ≤ B := (modularSum_le_of_subset (Finset.singleton_subset_iff.mpr hr_max.mem)
    fun x hx => (hc_pos x (hO.subset hx)).le).trans hO.cost_le |> fun h => by
      simpa [modularSum] using h
  -- Case 1: `c(X) + c(r) ≤ B` (i.e. `X^t = X`)
  by_cases hX : modularSum c st.setX + c r ≤ B
  · right
    refine ⟨st.setX, Finset.Subset.refl _, ?_⟩
    have h1 := union_sub_le_of_cost_le hf htr hc_pos hM hB hε0 hε1 hO.subset
      (Finset.erase_subset r O) hr_max hX
    have hsumY : ∑ e ∈ O' ∩ st.setY, marginalGain f (beforeSet yL e) e ≤ f st.setY := by
      rw [htr.setY_eq]
      exact sum_marginalGain_beforeSet_subset_le f h0 htr.yList_nodup hgainY_nn
        (htr.setY_eq ▸ Finset.inter_subset_right)
    have hth := edlThreshold_last_le hM hB hε0 hε1
    have hth_nn := edlThreshold_nonneg hM hB hε0 hε1 (edlLastIter ε)
    have hrem : modularSum c O' * edlThreshold M B ε (edlLastIter ε) ≤ epsPrime ε * f O / 5 := by
      have hm1 : modularSum c O' * edlThreshold M B ε (edlLastIter ε) ≤
          (epsPrime ε * B) * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) :=
        (mul_le_mul_of_nonneg_right hO'_cost hth_nn).trans
          (mul_le_mul_of_nonneg_left hth (by have := epsPrime_pos hε0; positivity))
      have hcancel : (epsPrime ε * B) * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) =
          epsPrime ε * (epsPrime ε * (1 - epsPrime ε)) * M / 5 := by field_simp [hB.ne']
      have hprod_le : epsPrime ε * (1 - epsPrime ε) ≤ 1 := by
        have := epsPrime_pos hε0; have := epsPrime_lt_inv_14 hε1; nlinarith
      have hm2 : epsPrime ε * (epsPrime ε * (1 - epsPrime ε)) * M / 5 ≤ epsPrime ε * f O / 5 := by
        have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
        have h1 : (epsPrime ε * (1 - epsPrime ε)) * M ≤ f O := by
          have := one_sub_epsPrime_pos hε1
          nlinarith
        nlinarith
      linarith
    linarith
  -- Case 2: `c(X) + c(r) > B`, so `x_{t+1}` exists
  · push Not at hX
    obtain ⟨ix, hix, _, hXt_le, _, ⟨mx, hXt_eq, _⟩⟩ := exists_first_exceed_left htr hcr_le hX
    obtain ⟨j, hj_le, hth_ge, hth_lt⟩ :=
      exists_edlThreshold_window hopt_pos hM_le hopt_le hB hε0 hε1
    have hj_lt_k : j < edlLastIter ε + 1 := Nat.lt_succ_of_le hj_le
    by_cases hcase21 : st.events[ix].iter ≤ j
    · -- Case 2.1: `X^{t+1} ⊆ X_j`
      set Xj := xAfterIter st.events j
      set Yj := yAfterIter st.events j
      by_cases hcost_big : (1 - epsPrime ε) * B ≤ modularSum c Xj
      · -- Case 2.1a: `c(X_j) ≥ (1 - ε') B` -> clause (a)
        left
        have hval_ge := val_xAfterIter_ge_mul_threshold h0 htr hc_pos hM hB hε0 hε1 j
        have hXj_le : f Xj ≤ f st.setX := htr.val_xAfterIter_le hc_pos hM hB hε0 hε1 j
        have hth_nn : 0 ≤ edlThreshold M B ε j := edlThreshold_nonneg hM hB hε0 hε1 j
        have h1m0 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
        have hmul : (1 - epsPrime ε) * B * ((1 - epsPrime ε) * f O / (5 * B)) ≤ f Xj := by
          calc (1 - epsPrime ε) * B * ((1 - epsPrime ε) * f O / (5 * B))
              ≤ (1 - epsPrime ε) * B * edlThreshold M B ε j :=
                mul_le_mul_of_nonneg_left hth_ge (by positivity)
            _ ≤ modularSum c Xj * edlThreshold M B ε j :=
                mul_le_mul_of_nonneg_right hcost_big hth_nn
            _ ≤ f Xj := hval_ge
        have hcancel : (1 - epsPrime ε) * B * ((1 - epsPrime ε) * f O / (5 * B)) =
            (1 - epsPrime ε) ^ 2 / 5 * f O := by field_simp [hB.ne']
        linarith
      · -- Case 2.1b: `c(X_j) < (1 - ε') B` -> clause (c) with `X' = X_j`
        right
        have hcost_lt : modularSum c Xj < (1 - epsPrime ε) * B := lt_of_not_ge hcost_big
        have hXj_sub_X : Xj ⊆ st.setX := by
          dsimp only [Xj]
          obtain ⟨m, hm⟩ := htr.xAfterIter_eq_take j
          rw [hm, htr.setX_eq]
          intro e he; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
        have hYj_sub_Y : Yj ⊆ st.setY := by
          obtain ⟨m, hm⟩ := htr.swap.xAfterIter_eq_take j
          simp only [EDLState.swap_events, xAfterIter_map_swap, xListOf_map_swap] at hm
          rw [show Yj = (yL.take m).toFinset from hm, htr.setY_eq]
          intro e he; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
        have hdisj_j : Disjoint Xj Yj := htr.disj.mono hXj_sub_X hYj_sub_Y
        refine ⟨Xj, hXj_sub_X, ?_⟩
        have hsub := hf.sub_le_sum_marginalGain_sdiff Xj O'
        rw [Finset.union_comm] at hsub
        have hpart : O' \ Xj = (O' ∩ Yj) ∪ (O' \ (Xj ∪ Yj)) := by
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨heO, heX⟩
            by_cases heY : e ∈ Yj
            · exact Or.inl ⟨heO, heY⟩
            · exact Or.inr ⟨heO, fun h => h.elim heX heY⟩
          · rintro (⟨heO, heY⟩ | ⟨heO, heXY⟩)
            · exact ⟨heO, fun heX => Finset.disjoint_left.mp hdisj_j heX heY⟩
            · exact ⟨heO, fun heX => heXY (Or.inl heX)⟩
        have hdisj_p : Disjoint (O' ∩ Yj) (O' \ (Xj ∪ Yj)) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
        rw [hpart, Finset.sum_union hdisj_p] at hsub
        have hce_O' : ∀ e ∈ O', c e ≤ epsPrime ε * B := fun e he =>
          le_trans (by
            have hle := modularSum_le_of_subset (Finset.singleton_subset_iff.mpr he)
              (fun x hx => (hc_pos x (hO.subset (Finset.erase_subset r O hx))).le)
            simpa [modularSum] using hle) hO'_cost
        have hpart1 : ∑ e ∈ O' ∩ Yj, marginalGain f Xj e ≤ f st.setY := by
          have hterm : ∑ e ∈ O' ∩ Yj, marginalGain f Xj e ≤
              ∑ e ∈ O' ∩ Yj, marginalGain f (beforeSet yL e) e := by
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨heO', heYj⟩ := Finset.mem_inter.mp he
            have heXj : e ∉ Xj := fun h => Finset.disjoint_left.mp hdisj_j h heYj
            obtain ⟨ev, hev_mem, hside_r, hiter_le, rfl⟩ := mem_yAfterIter_iff.mp heYj
            obtain ⟨ie, hie, rfl⟩ := List.getElem_of_mem hev_mem
            have hxBef_sub_Xj : st.events[ie].xBefore ⊆ Xj := by
              rw [(htr.snapshots ie hie).1]
              intro x hx
              rw [List.mem_toFinset, mem_xListOf_iff] at hx
              obtain ⟨ev', hev'_t, hs', rfl⟩ := hx
              obtain ⟨i', hi'_t, rfl⟩ := List.getElem_of_mem hev'_t
              have hi'_lt : i' < ie := by simp at hi'_t; omega
              have hi'_len : i' < st.events.length := Nat.lt_trans hi'_lt hie
              have hget : (st.events.take ie)[i'] = st.events[i'] := by simp
              rw [hget] at hs' ⊢
              have hi'_iter : st.events[i'].iter ≤ j := by
                have hp := List.pairwise_iff_getElem.mp htr.iter_mono i' ie
                  (by simpa using hi'_len) (by simpa using hie) hi'_lt
                simp only [List.getElem_map] at hp
                exact hp.trans hiter_le
              exact mem_xAfterIter_iff.mpr ⟨st.events[i'], List.getElem_mem hi'_len, hs', hi'_iter,
                rfl⟩
            have hfitX : modularSum c st.events[ie].xBefore + c st.events[ie].elem ≤ B := by
              have hc_sub : modularSum c st.events[ie].xBefore ≤ modularSum c Xj :=
                modularSum_le_of_subset hxBef_sub_Xj fun x hx =>
                  (hc_pos x (htr.subX (hXj_sub_X hx))).le
              have hce := hce_O' st.events[ie].elem heO'
              linarith
            have hcmp := (htr.right_spec st.events[ie] (List.getElem_mem hie) hside_r).2 hfitX
            have hbef_y : beforeSet yL st.events[ie].elem = st.events[ie].yBefore := by
              have hb := htr.swap.beforeSet_eq_xBefore (by simpa using hie) (by simp [hside_r])
              simpa [yL, xListOf_map_swap] using hb
            rw [hbef_y]
            exact (hf.marginalGain_le _ hxBef_sub_Xj heXj).trans hcmp
          refine hterm.trans ?_
          rw [htr.setY_eq]
          exact sum_marginalGain_beforeSet_subset_le f h0 htr.yList_nodup hgainY_nn
            (htr.setY_eq ▸ Finset.inter_subset_right.trans hYj_sub_Y)
        have hpart2 : ∑ e ∈ O' \ (Xj ∪ Yj), marginalGain f Xj e ≤ epsPrime ε * f O / 5 := by
          have hterm : ∀ e ∈ O' \ (Xj ∪ Yj),
              marginalGain f Xj e ≤ c e * (f O / (5 * B)) := by
            intro e he
            obtain ⟨heO', heXY⟩ := Finset.mem_sdiff.mp he
            have heXj : e ∉ Xj := fun h => heXY (Finset.mem_union_left _ h)
            have heYj : e ∉ Yj := fun h => heXY (Finset.mem_union_right _ h)
            have hfit : modularSum c Xj + c e ≤ B := by linarith [hce_O' e heO']
            have hrej :=
              (htr.rej_after j hj_lt_k e (hO.subset (Finset.erase_subset r O heO')) heXj heYj).1
                hfit
            have hmul : c e * edlThreshold M B ε j ≤ c e * (f O / (5 * B)) :=
              mul_le_mul_of_nonneg_left hth_lt.le
                (hc_pos e (hO.subset (Finset.erase_subset r O heO'))).le
            exact hrej.le.trans hmul
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.sum_mul]
          have hcost_sub : modularSum c (O' \ (Xj ∪ Yj)) ≤ epsPrime ε * B :=
            (modularSum_le_of_subset Finset.sdiff_subset fun e he =>
              (hc_pos e (hO.subset (Finset.erase_subset r O he))).le).trans hO'_cost
          have hmul : modularSum c (O' \ (Xj ∪ Yj)) * (f O / (5 * B)) ≤
              (epsPrime ε * B) * (f O / (5 * B)) :=
            mul_le_mul_of_nonneg_right hcost_sub (by positivity)
          have hcancel : (epsPrime ε * B) * (f O / (5 * B)) = epsPrime ε * f O / 5 := by
            field_simp [hB.ne']
          exact hmul.trans_eq hcancel
        have hXj_le : f Xj ≤ f st.setX := htr.val_xAfterIter_le hc_pos hM hB hε0 hε1 j
        linarith
    · -- Case 2.2: `j < st.events[ix].iter` -> clause (c) with `X' = X^t`
      right
      have hj_lt_iter : j < st.events[ix].iter := lt_of_not_ge hcase21
      set j' := st.events[ix].iter - 1
      have hj_le_j' : j ≤ j' := by omega
      have hj'_lt_iter : j' < st.events[ix].iter := by omega
      have hj'_lt_k : j' < edlLastIter ε + 1 := by
        have := htr.iter_lt st.events[ix] (List.getElem_mem hix); omega
      set Xt := st.events[ix].xBefore
      set Xj' := xAfterIter st.events j'
      set Yj' := yAfterIter st.events j'
      have hafter := htr.afterIter_subset_before hix hj'_lt_iter
      have hXt_sub_X : Xt ⊆ st.setX := by
        rw [hXt_eq, htr.setX_eq]
        intro e he; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
      have hYj'_sub_Y : Yj' ⊆ st.setY := by
        have hYq_sub : st.events[ix].yBefore ⊆ st.setY := by
          rw [(htr.snapshots ix hix).2, htr.setY_eq]
          intro e he
          rw [List.mem_toFinset, mem_yListOf_iff] at he ⊢
          obtain ⟨ev, hm, hs, rfl⟩ := he
          exact ⟨ev, List.mem_of_mem_take hm, hs, rfl⟩
        exact hafter.2.trans hYq_sub
      have hdisj_t : Disjoint Xt Yj' := htr.disj.mono hXt_sub_X hYj'_sub_Y
      refine ⟨Xt, hXt_sub_X, ?_⟩
      have hsub := hf.sub_le_sum_marginalGain_sdiff Xt O'
      rw [Finset.union_comm] at hsub
      have hpart : O' \ Xt = (O' ∩ Yj') ∪ (O' \ (Xt ∪ Yj')) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨heO, heX⟩
          by_cases heY : e ∈ Yj'
          · exact Or.inl ⟨heO, heY⟩
          · exact Or.inr ⟨heO, fun h => h.elim heX heY⟩
        · rintro (⟨heO, heY⟩ | ⟨heO, heXY⟩)
          · exact ⟨heO, fun heX => Finset.disjoint_left.mp hdisj_t heX heY⟩
          · exact ⟨heO, fun heX => heXY (Or.inl heX)⟩
      have hdisj_p : Disjoint (O' ∩ Yj') (O' \ (Xt ∪ Yj')) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
      rw [hpart, Finset.sum_union hdisj_p] at hsub
      have hpart1 : ∑ e ∈ O' ∩ Yj', marginalGain f Xt e ≤ f st.setY := by
        have hterm : ∑ e ∈ O' ∩ Yj', marginalGain f Xt e ≤
            ∑ e ∈ O' ∩ Yj', marginalGain f (beforeSet yL e) e := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨heO', heYj'⟩ := Finset.mem_inter.mp he
          have heXt : e ∉ Xt := fun h => Finset.disjoint_left.mp hdisj_t h heYj'
          have heYq : e ∈ st.events[ix].yBefore := hafter.2 heYj'
          rw [(htr.snapshots ix hix).2, List.mem_toFinset, mem_yListOf_iff] at heYq
          obtain ⟨ev, hev_take, hside_r, rfl⟩ := heYq
          obtain ⟨ie, hie_take, rfl⟩ := List.getElem_of_mem hev_take
          have hie_lt : ie < ix := by simp at hie_take; omega
          have hie_len : ie < st.events.length := Nat.lt_trans hie_lt hix
          have hget : (st.events.take ix)[ie] = st.events[ie] := by simp
          rw [hget] at hside_r heO' heXt ⊢
          have hxBef_sub_Xt : st.events[ie].xBefore ⊆ Xt :=
            (htr.snapshots_mono hie_len hix hie_lt.le).1
          have hfitX : modularSum c st.events[ie].xBefore + c st.events[ie].elem ≤ B := by
            have hc_sub : modularSum c st.events[ie].xBefore ≤ modularSum c Xt :=
              modularSum_le_of_subset hxBef_sub_Xt fun x hx =>
                (hc_pos x (htr.subX (hXt_sub_X hx))).le
            have hce_le : c st.events[ie].elem ≤ c r :=
              hr_max.cost_le (Finset.erase_subset r O heO')
            linarith
          have hcmp := (htr.right_spec st.events[ie] (List.getElem_mem hie_len) hside_r).2 hfitX
          have hbef_y : beforeSet yL st.events[ie].elem = st.events[ie].yBefore := by
            have hb := htr.swap.beforeSet_eq_xBefore (by simpa using hie_len) (by simp [hside_r])
            simpa [yL, xListOf_map_swap] using hb
          rw [hbef_y]
          exact (hf.marginalGain_le _ hxBef_sub_Xt heXt).trans hcmp
        refine hterm.trans ?_
        rw [htr.setY_eq]
        exact sum_marginalGain_beforeSet_subset_le f h0 htr.yList_nodup hgainY_nn
          (htr.setY_eq ▸ Finset.inter_subset_right.trans hYj'_sub_Y)
      have hpart2 : ∑ e ∈ O' \ (Xt ∪ Yj'), marginalGain f Xt e ≤ epsPrime ε * f O / 5 := by
        have hth_j'_lt : edlThreshold M B ε j' < f O / (5 * B) :=
          (edlThreshold_antitone hM hB hε0 hε1 hj_le_j').trans_lt hth_lt
        have hterm : ∀ e ∈ O' \ (Xt ∪ Yj'), marginalGain f Xt e ≤ c e * (f O / (5 * B)) := by
          intro e he
          obtain ⟨heO', heXY⟩ := Finset.mem_sdiff.mp he
          have heXt : e ∉ Xt := fun h => heXY (Finset.mem_union_left _ h)
          have heYj' : e ∉ Yj' := fun h => heXY (Finset.mem_union_right _ h)
          have heXj' : e ∉ Xj' := fun h => heXt (hafter.1 h)
          have hfit : modularSum c Xj' + c e ≤ B := by
            have hc_sub : modularSum c Xj' ≤ modularSum c Xt :=
              modularSum_le_of_subset hafter.1 fun x hx => (hc_pos x (htr.subX (hXt_sub_X hx))).le
            have hce_le : c e ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
            linarith
          have hrej :=
            (htr.rej_after j' hj'_lt_k e (hO.subset (Finset.erase_subset r O heO')) heXj' heYj').1
              hfit
          have hmul : c e * edlThreshold M B ε j' ≤ c e * (f O / (5 * B)) :=
            mul_le_mul_of_nonneg_left hth_j'_lt.le
              (hc_pos e (hO.subset (Finset.erase_subset r O heO'))).le
          exact ((hf.marginalGain_le e hafter.1 heXt).trans hrej.le).trans hmul
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        have hcost_sub : modularSum c (O' \ (Xt ∪ Yj')) ≤ epsPrime ε * B :=
          (modularSum_le_of_subset Finset.sdiff_subset fun e he =>
            (hc_pos e (hO.subset (Finset.erase_subset r O he))).le).trans hO'_cost
        have hmul : modularSum c (O' \ (Xt ∪ Yj')) * (f O / (5 * B)) ≤
            (epsPrime ε * B) * (f O / (5 * B)) :=
          mul_le_mul_of_nonneg_right hcost_sub (by positivity)
        have hcancel : (epsPrime ε * B) * (f O / (5 * B)) = epsPrime ε * f O / 5 := by
          field_simp [hB.ne']
        exact hmul.trans_eq hcancel
      have hXt_le_X : f Xt ≤ f st.setX := by
        rw [hXt_eq]
        exact val_prefix_le_setX htr hc_pos hM hB hε0 hε1 mx
      linarith

/-- **Lemma 2 (`lem:dla2`, `main.tex:432-446`, trace form)**: reproduces all six clauses
`(a ∨ b ∨ c) ∧ (d ∨ e ∨ f)` literally as stated in `main.tex:434-444` (works for both literal
`\EDL` and repaired `\EDL^+`). -/
theorem lemma_r_large_of_trace
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hO : IsFeasible V c B O) (hr_max : IsMaxCostElem c O r)
    (hM_le : M ≤ f O) (hopt_le : f O ≤ 19 * M)
    (hr_large : (1 - epsPrime ε) * B ≤ c r)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val) :
    (((1 - epsPrime ε) ^ 2 / 5 * f O ≤ S_val) ∨
      (∃ X' ⊆ st.setX, f (O ∪ X') ≤ 2 * S_val + epsPrime ε * (1 - ε) * f O) ∨
      (∃ X' ⊆ st.setX, f (O.erase r ∪ X') ≤ 2 * S_val + epsPrime ε * f O / 5)) ∧
    (((1 - epsPrime ε) ^ 2 / 5 * f O ≤ S_val) ∨
      (∃ Y' ⊆ st.setY, f (O ∪ Y') ≤ 2 * S_val + epsPrime ε * (1 - epsPrime ε) * f O) ∨
      (∃ Y' ⊆ st.setY, f (O.erase r ∪ Y') ≤ 2 * S_val + epsPrime ε * f O / 5)) := by
  have hL := lemma_r_large_one_side hf hnonneg h0 htr hc_pos hB hε0 hε1
    hO hr_max hM_le hopt_le hr_large hSX hSY
  have hR := lemma_r_large_one_side hf hnonneg h0 htr.swap hc_pos hB hε0 hε1
    hO hr_max hM_le hopt_le hr_large hSY hSX
  simp only [EDLState.swap_setX] at hR
  exact ⟨hL.imp id Or.inr, hR.imp id Or.inr⟩

/-- **Lemma 2 (`lem:dla2`, `main.tex:432-446`) for literal Algorithm 1 (`edlLiteral`)**: holds
unconditionally without modifying Algorithm 1. -/
theorem lemma_r_large_literal
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B)
    {O : Finset α} {r : α} (hO : IsOptimal xs.toFinset f c B O)
    (hr_max : IsMaxCostElem c O r)
    (hr_large : (1 - epsPrime ε) * B ≤ c r) :
    let out := la17WithBest f c B xs
    let st := edlPhase2 f c out.solVal B ε xs
    let S := edlLiteral f c B ε xs
    (((1 - epsPrime ε) ^ 2 / 5 * f O ≤ f S) ∨
      (∃ X' ⊆ st.setX, f (O ∪ X') ≤ 2 * f S + epsPrime ε * (1 - ε) * f O) ∨
      (∃ X' ⊆ st.setX, f (O.erase r ∪ X') ≤ 2 * f S + epsPrime ε * f O / 5)) ∧
    (((1 - epsPrime ε) ^ 2 / 5 * f O ≤ f S) ∨
      (∃ Y' ⊆ st.setY, f (O ∪ Y') ≤ 2 * f S + epsPrime ε * (1 - epsPrime ε) * f O) ∨
      (∃ Y' ⊆ st.setY, f (O.erase r ∪ Y') ≤ 2 * f S + epsPrime ε * f O / 5)) := by
  dsimp only
  have hout := la17WithBest_spec hf hnonneg h0 hB xs hc_pos hc_le
  set out := la17WithBest f c B xs
  set st := edlPhase2 f c out.solVal B ε xs
  have htr := edlPhase2_traceSpec hf h0 hB xs hc_pos (M := out.solVal) (ε := ε)
  have hM_le : out.solVal ≤ f O := hout.2.1 ▸ hO.le_of_feasible hout.1
  have hopt_le : f O ≤ 19 * out.solVal := by
    have h17 := hout.2.2.2.2.2.2 O hO.feasible
    have hnn : 0 ≤ out.solVal := hout.2.1 ▸ hnonneg out.sol
    linarith
  have hed_eq : edlLiteral f c B ε xs = edlLiteralSelect st := by
    rw [edlLiteral_eq_phase2, edlLiteralPhase2_eq_select]
  have hSX : f st.setX ≤ f (edlLiteral f c B ε xs) := by
    rw [hed_eq]
    exact val_setX_le_edlLiteralSelect htr.valX_eq htr.valY_eq
  have hSY : f st.setY ≤ f (edlLiteral f c B ε xs) := by
    rw [hed_eq]
    exact val_setY_le_edlLiteralSelect htr.valX_eq htr.valY_eq
  exact lemma_r_large_of_trace hf hnonneg h0 htr hc_pos hB hε0 hε1
    hO.feasible hr_max hM_le hopt_le hr_large hSX hSY

/-- **Lemma 2 (`lem:dla2`, `main.tex:432-446`) for repaired Algorithm 1 (`edl`)**. -/
theorem lemma_r_large
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B)
    {O : Finset α} {r : α} (hO : IsOptimal xs.toFinset f c B O)
    (hr_max : IsMaxCostElem c O r)
    (hr_large : (1 - epsPrime ε) * B ≤ c r) :
    let u := xs.eraseDups
    let out := la17WithBest f c B u
    let st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
    let S := edl f c B ε xs
    (((1 - epsPrime ε) ^ 2 / 5 * f O ≤ f S) ∨
      (∃ X' ⊆ st.setX, f (O ∪ X') ≤ 2 * f S + epsPrime ε * (1 - ε) * f O) ∨
      (∃ X' ⊆ st.setX, f (O.erase r ∪ X') ≤ 2 * f S + epsPrime ε * f O / 5)) ∧
    (((1 - epsPrime ε) ^ 2 / 5 * f O ≤ f S) ∨
      (∃ Y' ⊆ st.setY, f (O ∪ Y') ≤ 2 * f S + epsPrime ε * (1 - epsPrime ε) * f O) ∨
      (∃ Y' ⊆ st.setY, f (O.erase r ∪ Y') ≤ 2 * f S + epsPrime ε * f O / 5)) := by
  dsimp only
  set u := xs.eraseDups
  have hu_fin : u.toFinset = xs.toFinset := List.toFinset_eraseDups xs
  have hne_u : u.isEmpty = false := by
    by_contra h
    have hemp : u = [] := List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false h)
    have hV : xs.toFinset = ∅ := by rw [← hu_fin, hemp, List.toFinset_nil]
    exact Finset.notMem_empty r (Finset.subset_empty.mp (hV ▸ hO.feasible.subset) ▸ hr_max.mem)
  have hc_pos_u : ∀ e ∈ u.toFinset, 0 < c e := fun e he => hc_pos e (hu_fin ▸ he)
  have hc_le_u : ∀ e ∈ u.toFinset, c e ≤ B := fun e he => hc_le e (hu_fin ▸ he)
  have hO_u : IsOptimal u.toFinset f c B O := by simpa [hu_fin] using hO
  have hout := la17WithBest_spec hf hnonneg h0 hB u hc_pos_u hc_le_u
  set out := la17WithBest f c B u
  set st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
  have htr := edlLoop_traceSpec (M := out.solVal) (ε := ε) hf h0 hB u hc_pos_u (edlLastIter ε + 1)
  have hM_le : out.solVal ≤ f O := hout.2.1 ▸ hO_u.le_of_feasible hout.1
  have hopt_le : f O ≤ 19 * out.solVal := by
    have h17 := hout.2.2.2.2.2.2 O hO_u.feasible
    have hnn : 0 ≤ out.solVal := hout.2.1 ▸ hnonneg out.sol
    linarith
  have hed_eq : edl f c B ε xs = edlSelect st out.bestSingle out.bestSingleVal :=
    edl_eq_select_of_nonempty f c B ε hne_u
  have hsel := edlSelect_spec f htr.valX_eq htr.valY_eq hout.2.2.2.1
  rw [hed_eq]
  exact lemma_r_large_of_trace hf hnonneg h0 htr hc_pos_u hB hε0 hε1
    hO_u.feasible hr_max hM_le hopt_le hr_large hsel.2.1 hsel.2.2.1

/-- Case-1 explicit union bound from `main.tex:450-460`: when `c(X) + c(r) ≤ B`,
`f (O ∪ X) ≤ 2 * S_val + \epsilon' (1 - \epsilon') f O` (matching item (e) and `main.tex:460`). -/
theorem lemma_r_large_case1_union
    {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hO : IsFeasible V c B O) (hr_max : IsMaxCostElem c O r)
    (hM_le : M ≤ f O) (hopt_le : f O ≤ 19 * M)
    (hX_le : modularSum c st.setX + c r ≤ B)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val) :
    f (O ∪ st.setX) ≤ 2 * S_val + epsPrime ε * (1 - epsPrime ε) * f O := by
  have hM : 0 ≤ M := by linarith
  have h1 := union_sub_le_of_cost_le hf htr hc_pos hM hB hε0 hε1 hO.subset (Finset.Subset.refl O)
    hr_max hX_le
  have hgainY_nn : ∀ e ∈ yListOf st.events,
      0 ≤ marginalGain f (beforeSet (yListOf st.events) e) e := by
    simpa [EDLState.swap_events, xListOf_map_swap] using
      htr.swap.xList_gain_nonneg hc_pos hM hB hε0 hε1
  have hsumY : ∑ e ∈ O ∩ st.setY, marginalGain f (beforeSet (yListOf st.events) e) e ≤
      f st.setY := by
    rw [htr.setY_eq]
    exact sum_marginalGain_beforeSet_subset_le f h0 htr.yList_nodup hgainY_nn
      (htr.setY_eq ▸ Finset.inter_subset_right)
  have hth := edlThreshold_last_le hM hB hε0 hε1
  have hth_nn := edlThreshold_nonneg hM hB hε0 hε1 (edlLastIter ε)
  have hlast_le : modularSum c O * edlThreshold M B ε (edlLastIter ε) ≤
      epsPrime ε * (1 - epsPrime ε) * f O := by
    have hm : modularSum c O * edlThreshold M B ε (edlLastIter ε) ≤
        B * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) :=
      (mul_le_mul_of_nonneg_right hO.cost_le hth_nn).trans (mul_le_mul_of_nonneg_left hth hB.le)
    have hcancel : B * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) =
        epsPrime ε * (1 - epsPrime ε) * M / 5 := by field_simp [hB.ne']
    have hprod_nn : 0 ≤ epsPrime ε * (1 - epsPrime ε) := by
      have := epsPrime_pos hε0; have := one_sub_epsPrime_pos hε1; positivity
    have hM_fO : epsPrime ε * (1 - epsPrime ε) * M / 5 ≤ epsPrime ε * (1 - epsPrime ε) * f O := by
      have : epsPrime ε * (1 - epsPrime ε) * M ≤ epsPrime ε * (1 - epsPrime ε) * f O :=
        mul_le_mul_of_nonneg_left hM_le hprod_nn
      linarith [mul_nonneg hprod_nn hM]
    linarith
  linarith

end Lemma2

/-! ## Theorem 1 (`theo:dla`, `main.tex:510-543`) -/

section Theorem1

variable {α : Type*} [DecidableEq α]

/-- Parameterized `(5 + \epsilon)`-approximation for Step 2 + singleton maximum given any
preprocessing estimate `M` satisfying `M ≤ f O ≤ 19 * M` (`main.tex:510-543`). -/
theorem theorem_edl_of_approx
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} (hO : IsFeasible V c B O)
    (hM_le : M ≤ f O) (hopt_le : f O ≤ 19 * M)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val)
    (hSsing : ∀ e ∈ V, f {e} ≤ S_val) :
    f O ≤ (5 + ε) * S_val := by
  have hS_nn : 0 ≤ S_val := (hnonneg st.setX).trans hSX
  by_cases hOne : O.Nonempty
  · obtain ⟨r, hr_max⟩ := exists_isMaxCostElem c hOne
    have hSr : f {r} ≤ S_val := hSsing r (hO.subset hr_max.mem)
    by_cases hsmall : c r < (1 - epsPrime ε) * B
    · exact lemma_r_small_of_trace hf hnonneg h0 htr hc_pos hB hε0 hε1
        hO hr_max hM_le hopt_le hsmall hSX hSY hSr
    · have hlarge : (1 - epsPrime ε) * B ≤ c r := le_of_not_gt hsmall
      have hL := lemma_r_large_one_side hf hnonneg h0 htr hc_pos hB hε0 hε1
        hO hr_max hM_le hopt_le hlarge hSX hSY
      have hR := lemma_r_large_one_side hf hnonneg h0 htr.swap hc_pos hB hε0 hε1
        hO hr_max hM_le hopt_le hlarge hSY hSX
      simp only [EDLState.swap_setX] at hR
      have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
      have hep_lt : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
      have h1m0 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
      -- If clause (a) or (d) holds
      have hfrom_a : (1 - epsPrime ε) ^ 2 / 5 * f O ≤ S_val → f O ≤ (5 + ε) * S_val := by
        intro ha
        have hfac : 5 ≤ (5 + ε) * (1 - epsPrime ε) ^ 2 := by
          have hlhs : (5 + ε) * (1 - epsPrime ε) ^ 2 =
              (5 + 14 * epsPrime ε) * (1 - epsPrime ε) ^ 2 := by
            rw [epsPrime_mul_14 ε]
          have hpoly : (5 + 14 * epsPrime ε) * (1 - epsPrime ε) ^ 2 - 5 =
              epsPrime ε * (4 - 23 * epsPrime ε + 14 * epsPrime ε ^ 2) := by ring
          have hinner : 0 < 4 - 23 * epsPrime ε + 14 * epsPrime ε ^ 2 := by nlinarith
          nlinarith
        have h1 : (1 - epsPrime ε) ^ 2 * f O ≤ 5 * S_val := by linarith
        have h2 : (1 - epsPrime ε) ^ 2 * f O ≤ (1 - epsPrime ε) ^ 2 * ((5 + ε) * S_val) := by
          calc (1 - epsPrime ε) ^ 2 * f O
              ≤ 5 * S_val := h1
            _ ≤ ((5 + ε) * (1 - epsPrime ε) ^ 2) * S_val :=
                mul_le_mul_of_nonneg_right hfac hS_nn
            _ = (1 - epsPrime ε) ^ 2 * ((5 + ε) * S_val) := by ring
        exact le_of_mul_le_mul_left h2 (sq_pos_of_pos h1m0)
      rcases hL with ha | ⟨X', hX'_sub, hX'_bd⟩
      · exact hfrom_a ha
      · rcases hR with hd | ⟨Y', hY'_sub, hY'_bd⟩
        · exact hfrom_a hd
        · -- Both (c) and (f) hold (closes the case omitted in `main.tex:524`)
          have hdisj' : Disjoint X' Y' := htr.disj.mono hX'_sub hY'_sub
          have hO_le : f O ≤ f (O.erase r ∪ X') + f (O.erase r ∪ Y') + f {r} := by
            have h1 : f O ≤ f (O.erase r) + f {r} := by
              have h := insert_le_add_singleton hf hnonneg r (O.erase r)
              rwa [Finset.insert_erase hr_max.mem] at h
            have h2 : f (O.erase r) ≤ f (O.erase r ∪ X') + f (O.erase r ∪ Y') :=
              le_union_add_union_of_disjoint hf hnonneg (O.erase r) X' Y' hdisj'
            linarith
          have hcomb : (1 - 2 * epsPrime ε / 5) * f O ≤ 5 * S_val := by linarith
          have hden_pos : 0 < 1 - 2 * epsPrime ε / 5 := by linarith
          have hfac : 5 ≤ (5 + ε) * (1 - 2 * epsPrime ε / 5) := by
            have hlhs : (5 + ε) * (1 - 2 * epsPrime ε / 5) =
                (5 + 14 * epsPrime ε) * (1 - 2 * epsPrime ε / 5) := by
              rw [epsPrime_mul_14 ε]
            have hpoly : (5 + 14 * epsPrime ε) * (1 - 2 * epsPrime ε / 5) - 5 =
                epsPrime ε * (12 - 28 / 5 * epsPrime ε) := by ring
            have hinner : 0 < 12 - 28 / 5 * epsPrime ε := by linarith
            nlinarith
          have h2 : (1 - 2 * epsPrime ε / 5) * f O ≤
              (1 - 2 * epsPrime ε / 5) * ((5 + ε) * S_val) := by
            calc (1 - 2 * epsPrime ε / 5) * f O
                ≤ 5 * S_val := hcomb
              _ ≤ ((5 + ε) * (1 - 2 * epsPrime ε / 5)) * S_val :=
                  mul_le_mul_of_nonneg_right hfac hS_nn
              _ = (1 - 2 * epsPrime ε / 5) * ((5 + ε) * S_val) := by ring
          exact le_of_mul_le_mul_left h2 hden_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hOne, h0]
    positivity

/-- Feasibility of the solution returned by repaired Algorithm 1 (`edl`). -/
theorem edl_feasible
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B) :
    IsFeasible xs.toFinset c B (edl f c B ε xs) := by
  set u := xs.eraseDups
  have hu_fin : u.toFinset = xs.toFinset := List.toFinset_eraseDups xs
  by_cases hemp : u.isEmpty = true
  · rw [edl_eq_empty_of_isEmpty f c B ε hemp]
    exact isFeasible_empty _ _ hB.le
  · have hne_u : u.isEmpty = false := Bool.eq_false_iff.mpr hemp
    have hc_pos_u : ∀ e ∈ u.toFinset, 0 < c e := fun e he => hc_pos e (hu_fin ▸ he)
    have hc_le_u : ∀ e ∈ u.toFinset, c e ≤ B := fun e he => hc_le e (hu_fin ▸ he)
    have hout := la17WithBest_spec hf hnonneg h0 hB u hc_pos_u hc_le_u
    set out := la17WithBest f c B u
    set st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
    have htr := edlLoop_traceSpec (M := out.solVal) (ε := ε) hf h0 hB u hc_pos_u (edlLastIter ε + 1)
    have hsel := edlSelect_spec f htr.valX_eq htr.valY_eq hout.2.2.2.1
    rw [edl_eq_select_of_nonempty f c B ε hne_u, ← hu_fin]
    rcases hsel.1 with h | h | h
    · rw [h]; exact IsFeasible.mk htr.subX htr.costX
    · rw [h]; exact IsFeasible.mk htr.subY htr.costY
    · rw [h]; exact hout.2.2.1

/-- `(5 + \epsilon)`-approximation guarantee for repaired Algorithm 1 (`edl`) against every
optimal solution `O` (`main.tex:510-513`). -/
theorem edl_approx
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B)
    {O : Finset α} (hO : IsOptimal xs.toFinset f c B O) :
    f O ≤ (5 + ε) * f (edl f c B ε xs) := by
  set u := xs.eraseDups
  have hu_fin : u.toFinset = xs.toFinset := List.toFinset_eraseDups xs
  by_cases hemp : u.isEmpty = true
  · rw [edl_eq_empty_of_isEmpty f c B ε hemp]
    have hV : xs.toFinset = ∅ := by
      rw [← hu_fin, List.isEmpty_iff.mp hemp, List.toFinset_nil]
    have hO_eq : O = ∅ := Finset.subset_empty.mp (hV ▸ hO.feasible.subset)
    simp [hO_eq, h0]
  · have hne_u : u.isEmpty = false := Bool.eq_false_iff.mpr hemp
    have hc_pos_u : ∀ e ∈ u.toFinset, 0 < c e := fun e he => hc_pos e (hu_fin ▸ he)
    have hc_le_u : ∀ e ∈ u.toFinset, c e ≤ B := fun e he => hc_le e (hu_fin ▸ he)
    have hO_u : IsOptimal u.toFinset f c B O := by simpa [hu_fin] using hO
    have hout := la17WithBest_spec hf hnonneg h0 hB u hc_pos_u hc_le_u
    set out := la17WithBest f c B u
    set st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
    have htr := edlLoop_traceSpec (M := out.solVal) (ε := ε) hf h0 hB u hc_pos_u (edlLastIter ε + 1)
    have hM_le : out.solVal ≤ f O := hout.2.1 ▸ hO_u.le_of_feasible hout.1
    have hopt_le : f O ≤ 19 * out.solVal := by
      have h17 := hout.2.2.2.2.2.2 O hO_u.feasible
      have hnn : 0 ≤ out.solVal := hout.2.1 ▸ hnonneg out.sol
      linarith
    have hsel := edlSelect_spec f htr.valX_eq htr.valY_eq hout.2.2.2.1
    rw [edl_eq_select_of_nonempty f c B ε hne_u]
    have hSsing : ∀ e ∈ u.toFinset, f {e} ≤ f (edlSelect st out.bestSingle out.bestSingleVal) :=
      fun e he => ((hout.2.2.2.2.1 e he).trans_eq hout.2.2.2.1).trans hsel.2.2.2
    exact theorem_edl_of_approx hf hnonneg h0 htr hc_pos_u hB hε0 hε1
      hO_u.feasible hM_le hopt_le hsel.2.1 hsel.2.2.1 hSsing

end Theorem1

section MainTheorem

variable {α : Type} [DecidableEq α]

/-- **Theorem 1 (`theo:dla`, `main.tex:510-513`, repaired `\EDL^+`)**: for every `\epsilon ∈ (0, 1)`
and every `SMK` instance on ground list `xs` of length `n`, the deterministic value-oracle
algorithm `edlQuery` evaluates to a feasible subset `S` satisfying:
1. Feasibility: `IsFeasible xs.toFinset c B S`;
2. Approximation ratio `5 + \epsilon`: `f O ≤ (5 + \epsilon) * f S` for every feasible `O`;
3. Linear-in-`n` value-oracle query complexity `O(n (1 + \log(1/\epsilon)) / \epsilon)`
   (specifically `≤ (2 * edlLastIter ε + 7) * n ≤ 300 * n * (1 + \log(1/\epsilon)) / \epsilon`
   for all `\epsilon ∈ (0, 1)`, and `≤ 650 * n * \log(1/\epsilon) / \epsilon` for all
   `\epsilon ∈ (0, 1/2]`). -/
theorem theorem_edl
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B) :
    let prog := edlQuery xs c B ε
    let S := prog.eval (ValueQuery.oracleOf f)
    IsFeasible xs.toFinset c B S ∧
      (∀ O : Finset α, IsFeasible xs.toFinset c B O → f O ≤ (5 + ε) * f S) ∧
      prog.countQueries (ValueQuery.oracleOf f) ≤ (2 * edlLastIter ε + 7) * xs.length ∧
      ((prog.countQueries (ValueQuery.oracleOf f) : ℝ) ≤
        300 * (xs.length : ℝ) * (1 + Real.log (1 / ε)) / ε) := by
  dsimp only
  rw [eval_edlQuery_oracleOf]
  have hfeas := edl_feasible hf hnonneg h0 hB xs (ε := ε) hc_pos hc_le
  refine ⟨hfeas, ?_, countQueries_edlQuery_le _ xs c B ε,
    countQueries_edlQuery_real_le _ xs c B hε0 hε1⟩
  intro O hO
  let I : SMKInstance α :=
    ⟨xs.toFinset, f, c, B, hf, hnonneg, h0, hB, hc_pos, hc_le⟩
  obtain ⟨Ostar, hOstar⟩ := I.exists_optimal
  exact (hOstar.le_of_feasible hO).trans
    (edl_approx hf hnonneg h0 hB hε0 hε1 xs hc_pos hc_le hOstar)

/-- **Theorem 1 (`theo:dla`, `main.tex:510-513`, `\epsilon ∈ (0, 1/2]` query bound)**:
same guarantee with the literal `O(n \log(1/\epsilon) / \epsilon)` real query bound
`≤ 650 * n * \log(1/\epsilon) / \epsilon` on `(0, 1/2]`. -/
theorem theorem_edl_half
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B) :
    let prog := edlQuery xs c B ε
    let S := prog.eval (ValueQuery.oracleOf f)
    IsFeasible xs.toFinset c B S ∧
      (∀ O : Finset α, IsFeasible xs.toFinset c B O → f O ≤ (5 + ε) * f S) ∧
      ((prog.countQueries (ValueQuery.oracleOf f) : ℝ) ≤
        650 * (xs.length : ℝ) * Real.log (1 / ε) / ε) := by
  have hε1 : ε < 1 := by linarith
  obtain ⟨hfeas, happrox, _, _⟩ := theorem_edl hf hnonneg h0 hB hε0 hε1 xs hc_pos hc_le
  exact ⟨hfeas, happrox, countQueries_edlQuery_real_le_half _ xs c B hε0 hε_half⟩

end MainTheorem

end Papers.arxiv_2405_12252
