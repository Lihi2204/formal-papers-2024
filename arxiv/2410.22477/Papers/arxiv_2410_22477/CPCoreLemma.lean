module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.CPMinDist
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Analysis Lemma for Closest Pair (Lemma 3.1)

This module proves Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:458-533`) of Alman, Andoni, and Zhang
(`arXiv:2410.22477`) and its scaled integer companion `cp_core_lemma_int`.

## Main definitions

* `cpEventE2`, `cpEventE3`: the high-probability events `E₂` and `E₃` (`main.tex:473-480`).

## Main results

* `cp_events_fail_prob_le`: `Pr[¬(E₂ ∧ E₃)] ≤ n ^ (-1/200)`.
* `cp_core_lemma`: Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:458-463`).
* `cp_core_lemma_int`: scaled integer companion for `cpGroupSumInt`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Events `E₂` and `E₃` for Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:472-502`) -/

/-- Event `E₂` for Closest Pair (`main.tex:473`): every `x ∈ X_i` has
`|‖x - y‖₁ - d/2| ≤ δ₂ d` with `δ₂ = 1 / (10 √c)`. -/
def cpEventE2 (c : ℝ) (d s : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : Prop :=
  ∀ l : Fin s, |(hammingDist (grp l) y : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ)

/-- Event `E₃` for Closest Pair (`main.tex:477-480`): for every integer `k ≤ d` with
`|k - d/2| ≤ δ₂ d`, writing `α = (k - d/2) * √c / d`, the bucket count
`n_k = #{l : Fin s | ‖grp l - y‖₁ = k}` satisfies `n_k ≤ log₂ n · (1 + s · n ^ (-0.5 α²))`. -/
def cpEventE3 (c : ℝ) (n d s : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : Prop :=
  ∀ k : ℕ, k ≤ d →
    |(k : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ) →
    let α := ((k : ℝ) - (d : ℝ) / 2) * Real.sqrt c / (d : ℝ)
    ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ) ≤
      Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2))

/-- Probability bound for `E₂ ∧ E₃` (Proof of (1), `main.tex:483-502`): for any `c > 1`,
when `n` is sufficiently large, `c log₂ n - 1 ≤ d ≤ c log₂ n`, and `s ≤ n ^ (1 / 50000)`,
`Pr[¬(E₂ ∧ E₃)] ≤ n ^ (-1 / 200)`. -/
theorem cp_events_fail_prob_le {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d s : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ) →
      ((cpGroupPairPMF s d).toOuterMeasure
        {ω | ¬(cpEventE2 c d s ω.1 ω.2 ∧ cpEventE3 c n d s ω.1 ω.2)}).toReal ≤
        (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  let B₀ : ℝ := max (Real.exp 200000) (max (Real.exp (Real.exp 26)) (Real.exp (100 * c + 100)))
  refine ⟨Nat.ceil B₀ + 4, fun n hn d s hd_lo hd_hi hs_le => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hB₀_le : B₀ ≤ (n : ℝ) := by
    have h1 : B₀ ≤ (Nat.ceil B₀ : ℝ) := Nat.le_ceil B₀
    have h2 : (Nat.ceil B₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil B₀ ≤ n by omega)
    linarith
  have hln_ge_200k : 200000 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_left _ _).trans hB₀_le)
  have hln_ge_e26 : Real.exp 26 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hB₀_le)
  have hln_ge_c : 100 * c + 100 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hB₀_le)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hlogbn_ge_ln : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith only [hln_pos, hlog2_lt]
  have hd_ratio : 0.99 * (c * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
    have : 100 ≤ c * Real.logb 2 (n : ℝ) := by nlinarith only [hc, hlogbn_ge_ln, hln_ge_200k]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < 0.99 * (c * Real.logb 2 (n : ℝ)) := by positivity
    linarith
  -- Bound 1: `Pr[¬E₂] ≤ s * n ^ (-0.01)`.
  have hPrE2 : ((cpGroupPairPMF s d).toOuterMeasure
      {ω | ¬cpEventE2 c d s ω.1 ω.2}).toReal ≤ (s : ℝ) * (n : ℝ) ^ (-(0.01 : ℝ)) := by
    have hset : {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) | ¬cpEventE2 c d s ω.1 ω.2} =
        ⋃ l ∈ (Finset.univ : Finset (Fin s)),
          {ω | ¬(|(hammingDist (ω.1 l) ω.2 : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ))} := by
      ext ω; simp [cpEventE2]
    rw [hset]
    refine (toOuterMeasure_biUnion_le_toReal _ _ _).trans ?_
    have hsingle : ∀ l : Fin s,
        ((cpGroupPairPMF s d).toOuterMeasure
          {ω | ¬(|(hammingDist (ω.1 l) ω.2 : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ))}).toReal ≤
          (n : ℝ) ^ (-(0.01 : ℝ)) := by
      intro l
      let E2p : Set ((Fin d → Bool) × (Fin d → Bool)) :=
        {q | ¬(|(hammingDist q.1 q.2 : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ))}
      rw [cpGroupPairPMF_eq,
        show {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
            ¬(|(hammingDist (ω.1 l) ω.2 : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ))} =
          {ω | (ω.1 l, ω.2) ∈ E2p} from rfl,
        toOuterMeasure_iid_pair_eval]
      have hcond : ∀ y ∈ (Set.univ : Set (Fin d → Bool)),
          ((uniformVecPMF d).toOuterMeasure
            {x | ¬(|(hammingDist x y : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ))}).toReal ≤
            (n : ℝ) ^ (-(0.01 : ℝ)) := by
        intro y _
        have hsub : {x : Fin d → Bool |
            ¬(|(hammingDist x y : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ))} ⊆
            {x | (d : ℝ) * cpDelta2 c ≤ |(hammingDist x y : ℝ) - (d : ℝ) / 2|} := by
          intro x hx; simp only [Set.mem_ofPred_eq, not_le] at hx ⊢; linarith
        have hδ2_pos : 0 ≤ cpDelta2 c := by rw [cpDelta2_eq]; positivity
        have htail := (toOuterMeasure_mono_toReal _ hsub).trans
          (uniform_hammingDist_hoeffding d y hδ2_pos)
        have hexp : (0.025 : ℝ) * Real.log (n : ℝ) ≤ 2 * (d : ℝ) * (cpDelta2 c) ^ 2 := by
          have hsq : (cpDelta2 c) ^ 2 = 1 / (100 * c) := by
            rw [cpDelta2_eq, div_pow, mul_pow, Real.sq_sqrt hc_pos.le]; norm_num
          rw [hsq]
          have hln_le : Real.log (n : ℝ) ≤ 0.70 * Real.logb 2 (n : ℝ) := by
            rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos]
            nlinarith only [hln_pos, hlog2_lt]
          have h1 : 2 * (0.99 * (c * Real.logb 2 (n : ℝ))) * (1 / (100 * c)) =
              (1.98 / 100 : ℝ) * Real.logb 2 (n : ℝ) := by field_simp; ring
          have h2 : 2 * (0.99 * (c * Real.logb 2 (n : ℝ))) * (1 / (100 * c)) ≤
              2 * (d : ℝ) * (1 / (100 * c)) := by gcongr
          rw [h1] at h2
          nlinarith only [h2, hln_le, hlogbn_pos]
        calc _ ≤ 2 * Real.exp (-2 * (d : ℝ) * (cpDelta2 c) ^ 2) := htail
          _ ≤ 2 * Real.exp (-(0.025 * Real.log (n : ℝ))) := by gcongr; linarith
          _ = 2 * (n : ℝ) ^ (-(0.025 : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 2; ring
          _ ≤ (n : ℝ) ^ (-(0.01 : ℝ)) :=
              two_mul_rpow_le_rpow
                ((Real.exp_le_exp.mpr (by norm_num)).trans
                  ((Real.le_log_iff_exp_le hn_pos).mp hln_ge_200k))
                (by norm_num)
      have hcond_le := toOuterMeasure_pair_cond_le (uniformVecPMF d) (uniformVecPMF d) Set.univ
        (fun x y => ¬(|(hammingDist x y : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ)))
        (Real.rpow_nonneg hn_pos.le _) hcond
      refine le_trans (toOuterMeasure_mono_toReal _ ?_) hcond_le
      intro ω hω; exact ⟨Set.mem_univ _, hω⟩
    calc ∑ l ∈ (Finset.univ : Finset (Fin s)), _
        ≤ ∑ _l ∈ (Finset.univ : Finset (Fin s)), (n : ℝ) ^ (-(0.01 : ℝ)) :=
          Finset.sum_le_sum fun l _ => hsingle l
      _ = (s : ℝ) * (n : ℝ) ^ (-(0.01 : ℝ)) := by simp
  -- Bound 2: `Pr[¬E₃] ≤ n ^ (-10)`.
  have hPrE3 : ((cpGroupPairPMF s d).toOuterMeasure
      {ω | ¬cpEventE3 c n d s ω.1 ω.2}).toReal ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
    rw [cpGroupPairPMF_eq]
    have hcond3 : ∀ y ∈ (Set.univ : Set (Fin d → Bool)),
        ((Cslib.Probability.PMF.iid (uniformVecPMF d) s).toOuterMeasure
          {grp | ¬cpEventE3 c n d s grp y}).toReal ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      intro y _
      let activeK : Finset ℕ := (Finset.range (d + 1)).filter fun k =>
        |(k : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ)
      have hset3 : {grp : Fin s → Fin d → Bool | ¬cpEventE3 c n d s grp y} ⊆
          ⋃ k ∈ activeK, {grp |
            let α := ((k : ℝ) - (d : ℝ) / 2) * Real.sqrt c / (d : ℝ)
            Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2)) ≤
              ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ)} := by
        intro grp hgrp
        simp only [Set.mem_ofPred_eq, cpEventE3, not_forall, not_le] at hgrp
        obtain ⟨k, hkd, hdel, hgt⟩ := hgrp
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdel⟩, hgt.le⟩⟩
      refine (toOuterMeasure_mono_toReal _ hset3).trans
        ((toOuterMeasure_biUnion_le_toReal _ _ _).trans ?_)
      have hterm : ∀ k ∈ activeK,
          ((Cslib.Probability.PMF.iid (uniformVecPMF d) s).toOuterMeasure
            {grp |
              let α := ((k : ℝ) - (d : ℝ) / 2) * Real.sqrt c / (d : ℝ)
              Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2)) ≤
                ((Finset.univ.filter fun l : Fin s =>
                  hammingDist (grp l) y = k).card : ℝ)}).toReal ≤
            (n : ℝ) ^ (-(11 : ℝ)) := by
        intro k _
        set α : ℝ := ((k : ℝ) - (d : ℝ) / 2) * Real.sqrt c / (d : ℝ)
        have hprob_k : ((uniformVecPMF d).toOuterMeasure {x | hammingDist x y = k}).toReal ≤
            2 * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2) := by
          have hsub : {x : Fin d → Bool | hammingDist x y = k} ⊆
              {x | (d : ℝ) * (|α| / Real.sqrt c) ≤ |(hammingDist x y : ℝ) - (d : ℝ) / 2|} := by
            intro x hx
            simp only [Set.mem_ofPred_eq] at hx ⊢
            rw [hx]
            have hsimp : (d : ℝ) * (|α| / Real.sqrt c) = |(k : ℝ) - (d : ℝ) / 2| := by
              dsimp only [α]
              rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hc_pos), abs_of_pos hd_pos]
              field_simp
            rw [hsimp]
          have htail := (toOuterMeasure_mono_toReal _ hsub).trans
            (uniform_hammingDist_hoeffding d y (by positivity))
          have hexp : (0.5 : ℝ) * α ^ 2 * Real.log (n : ℝ) ≤
              2 * (d : ℝ) * (|α| / Real.sqrt c) ^ 2 := by
            have hsq : (|α| / Real.sqrt c) ^ 2 = α ^ 2 / c := by
              rw [div_pow, sq_abs, Real.sq_sqrt hc_pos.le]
            rw [hsq]
            have h1 : 2 * (0.99 * (c * Real.logb 2 (n : ℝ))) * (α ^ 2 / c) =
                1.98 * (α ^ 2 * Real.logb 2 (n : ℝ)) := by field_simp; ring
            have h2 : 2 * (0.99 * (c * Real.logb 2 (n : ℝ))) * (α ^ 2 / c) ≤
                2 * (d : ℝ) * (α ^ 2 / c) := by gcongr
            rw [h1] at h2
            have h3 : α ^ 2 * Real.log (n : ℝ) ≤ α ^ 2 * Real.logb 2 (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlogbn_ge_ln (sq_nonneg α)
            nlinarith only [h2, h3, sq_nonneg α, hln_pos]
          calc _ ≤ 2 * Real.exp (-2 * (d : ℝ) * (|α| / Real.sqrt c) ^ 2) := htail
            _ ≤ 2 * Real.exp (-(0.5 * α ^ 2 * Real.log (n : ℝ))) := by gcongr; linarith
            _ = 2 * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2) := by
                rw [Real.rpow_def_of_pos hn_pos]; congr 2; ring
        have hL_ge : 1 ≤ Real.logb 2 (n : ℝ) / 2 := by linarith
        have hcnt := iid_count_ge_log_mul_le (uniformVecPMF d) s (fun x => hammingDist x y = k)
          hprob_k (by positivity) hL_ge
        have hset_mono : {grp : Fin s → Fin d → Bool |
              Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2)) ≤
                ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ)} ⊆
            {grp | Real.logb 2 (n : ℝ) / 2 *
                (1 + (s : ℝ) * (2 * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2))) ≤
                ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ)} := by
          intro grp hgrp
          simp only [Set.mem_ofPred_eq] at hgrp ⊢
          have hhalf : Real.logb 2 (n : ℝ) / 2 *
                (1 + (s : ℝ) * (2 * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2))) ≤
              Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2)) := by
            have : Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2)) -
                Real.logb 2 (n : ℝ) / 2 * (1 + (s : ℝ) * (2 * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2))) =
                Real.logb 2 (n : ℝ) / 2 := by ring
            linarith
          linarith
        refine ((toOuterMeasure_mono_toReal _ hset_mono).trans hcnt).trans ?_
        rw [Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        have hlogL : (25 : ℝ) ≤ Real.log (Real.logb 2 (n : ℝ) / 2) := by
          refine (Real.le_log_iff_exp_le (by positivity)).mpr ?_
          have he25 : 2 * Real.exp 25 ≤ Real.exp 26 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc 2 * Real.exp 25 ≤ Real.exp 1 * Real.exp 25 := by gcongr
              _ = Real.exp 26 := by rw [← Real.exp_add]; norm_num
          linarith only [he25, hln_ge_e26, hlogbn_ge_ln]
        have hhalf_ge : Real.log (n : ℝ) / 2 ≤ Real.logb 2 (n : ℝ) / 2 := by linarith
        nlinarith only [hlogL, hhalf_ge, hln_pos]
      have hcard_K : (activeK.card : ℝ) ≤ (n : ℝ) := by
        have hsub_r : activeK ⊆ Finset.range (d + 1) := Finset.filter_subset _ _
        have h1 : (activeK.card : ℝ) ≤ (d : ℝ) + 1 := by
          have := (Finset.card_le_card hsub_r).trans_eq (Finset.card_range (d + 1))
          exact_mod_cast this
        have h2 : (d : ℝ) + 1 ≤ (n : ℝ) := by
          have hlog_c : c * Real.logb 2 (n : ℝ) + 1 ≤ (n : ℝ) := by
            have hlog2_gt : (0.5 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
            have hlb : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
              rw [Real.logb, div_le_iff₀ hlog2_pos]; nlinarith only [hln_pos, hlog2_gt]
            have hsq_le : 2 * c * Real.log (n : ℝ) + 1 ≤ Real.exp (Real.log (n : ℝ)) := by
              have hsum3 := Real.sum_le_exp_of_nonneg hln_pos.le 3
              simp [Finset.sum_range_succ, Nat.factorial] at hsum3
              nlinarith only [hsum3, hln_ge_c, hln_pos, hc]
            rw [Real.exp_log hn_pos] at hsq_le
            nlinarith only [hlb, hsq_le, hc_pos]
          linarith
        linarith
      calc ∑ k ∈ activeK, _
          ≤ ∑ _k ∈ activeK, (n : ℝ) ^ (-(11 : ℝ)) := Finset.sum_le_sum hterm
        _ = (activeK.card : ℝ) * (n : ℝ) ^ (-(11 : ℝ)) := by simp
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-(11 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_K (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(10 : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
    have hcond3_le := toOuterMeasure_pair_cond_le (Cslib.Probability.PMF.iid (uniformVecPMF d) s)
      (uniformVecPMF d) Set.univ (fun grp y => ¬cpEventE3 c n d s grp y)
      (Real.rpow_nonneg hn_pos.le _) hcond3
    refine le_trans (toOuterMeasure_mono_toReal _ ?_) hcond3_le
    intro ω hω; exact ⟨Set.mem_univ _, hω⟩
  -- Union bound: `s * n ^ (-0.01) + n ^ (-10) ≤ n ^ (-1/200)`.
  have hsub : {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
        ¬(cpEventE2 c d s ω.1 ω.2 ∧ cpEventE3 c n d s ω.1 ω.2)} ⊆
      {ω | ¬cpEventE2 c d s ω.1 ω.2} ∪ {ω | ¬cpEventE3 c n d s ω.1 ω.2} := by
    intro ω hω; by_cases h2 : cpEventE2 c d s ω.1 ω.2
    · exact Or.inr fun h3 => hω ⟨h2, h3⟩
    · exact Or.inl h2
  have hcomb : ((cpGroupPairPMF s d).toOuterMeasure
      {ω | ¬(cpEventE2 c d s ω.1 ω.2 ∧ cpEventE3 c n d s ω.1 ω.2)}).toReal ≤
      (s : ℝ) * (n : ℝ) ^ (-(0.01 : ℝ)) + (n : ℝ) ^ (-(10 : ℝ)) := by
    refine (toOuterMeasure_mono_toReal _ hsub).trans
      ((toOuterMeasure_union_le_toReal _ _ _).trans (by linarith))
  have hs_term : (s : ℝ) * (n : ℝ) ^ (-(0.01 : ℝ)) ≤ (n : ℝ) ^ (-(0.009 : ℝ)) := by
    calc (s : ℝ) * (n : ℝ) ^ (-(0.01 : ℝ))
        ≤ (n : ℝ) ^ (1 / 50000 : ℝ) * (n : ℝ) ^ (-(0.01 : ℝ)) :=
          mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(499 / 50000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (-(0.009 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have h10_le : (n : ℝ) ^ (-(10 : ℝ)) ≤ (n : ℝ) ^ (-(0.009 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have h2_le : 2 * (n : ℝ) ^ (-(0.009 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
    two_mul_rpow_le_rpow
      ((Real.exp_le_exp.mpr (by norm_num)).trans
        ((Real.le_log_iff_exp_le hn_pos).mp hln_ge_200k))
      (by norm_num)
  linarith

/-! ### Factored deterministic helpers for Lemma 3.1 (`lem:core_lemma_cp`) -/

private theorem cp_det_large_c {c : ℝ} {n d s q : ℕ}
    (hc : 1 < c) (hc_big : Real.exp 500 ≤ c) (hn_ge2 : 2 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_ge1 : 200000 ≤ Real.log (n : ℝ))
    (hln_ge4 : 200000000 * (Real.log c) ^ 2 + 1000 * c ≤ Real.log (n : ℝ))
    (hlogbn_pos : 0 < Real.logb 2 (n : ℝ))
    (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_hi : (d : ℝ) ≤ c * Real.logb 2 (n : ℝ))
    (hq_even : Even q) (hq_pos_nat : 1 ≤ q)
    (hq_hi : (q : ℝ) ≤ Real.log (n : ℝ) / (50 * Real.log c))
    (hq_lo : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) ≤ (q : ℝ))
    (hs_hi : (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c))
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    (hE2 : cpEventE2 c d s grp y) (hE3 : cpEventE3 c n d s grp y) :
    cpGroupSum q grp y < (cpThresholdDelta c * (d : ℝ)) ^ q := by
  have hc_pos : 0 < c := by linarith
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hln_c_ge : (500 : ℝ) ≤ Real.log c := (Real.le_log_iff_exp_le hc_pos).mpr hc_big
  have hln_c_pos : 0 < Real.log c := by linarith
  have hll_ge : (6 : ℝ) ≤ Real.log (Real.log c) := by
    refine (Real.le_log_iff_exp_le hln_c_pos).mpr ?_
    have h1 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
    have h6 : Real.exp 6 ≤ (2.7183 : ℝ) ^ 6 := by
      rw [show Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
    have hnum : (2.7183 : ℝ) ^ 6 ≤ 500 := by norm_num
    linarith
  let activeK : Finset ℕ := (Finset.range (d + 1)).filter fun k =>
    |(k : ℝ) - (d : ℝ) / 2| ≤ cpDelta2 c * (d : ℝ)
  have hmap : ∀ l ∈ (Finset.univ : Finset (Fin s)), hammingDist (grp l) y ∈ activeK := fun l _ =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingDist_le _ _)), hE2 l⟩
  have hfiber : cpGroupSum q grp y =
      ∑ k ∈ activeK,
        ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ) *
          ((k : ℝ) - (d : ℝ) / 2) ^ q := by
    rw [cpGroupSum_eq_sum, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ l ∈ Finset.univ.filter (fun l : Fin s => hammingDist (grp l) y = k),
        ((hammingDist (grp l) y : ℝ) - (d : ℝ) / 2) ^ q =
        ∑ _l ∈ Finset.univ.filter (fun l : Fin s => hammingDist (grp l) y = k),
          ((k : ℝ) - (d : ℝ) / 2) ^ q :=
      Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.mp hl).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  -- Bound each `k ∈ activeK` after factoring out `(d / √c)^q`:
  have hopt_cp : ∀ α : ℝ,
      (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2) * α ^ q ≤
        (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c))) * (1 / 4 : ℝ) ^ q := by
    intro α
    have hrew : (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2) = Real.exp (-(0.5 * Real.log (n : ℝ)) * α ^ 2) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    rw [hrew]
    refine (exp_neg_sq_mul_pow_le_even (lam := 0.5 * Real.log (n : ℝ)) (α := α) (q := q)
      (by positivity) hq_even hq_pos_nat).trans ?_
    have hbase_le : (q : ℝ) / (2 * Real.exp 1 * (0.5 * Real.log (n : ℝ))) ≤
        1 / (50 * Real.exp 1 * Real.log c) := by
      calc (q : ℝ) / (2 * Real.exp 1 * (0.5 * Real.log (n : ℝ)))
          ≤ (Real.log (n : ℝ) / (50 * Real.log c)) /
              (2 * Real.exp 1 * (0.5 * Real.log (n : ℝ))) := by gcongr
        _ = 1 / (50 * Real.exp 1 * Real.log c) := by field_simp; norm_num
    have hbase_pos : 0 < (q : ℝ) / (2 * Real.exp 1 * (0.5 * Real.log (n : ℝ))) := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
      positivity
    have h16_le : 16 / (50 * Real.exp 1 * Real.log c) ≤ 1 / Real.log c := by
      rw [div_le_div_iff₀ (by positivity) hln_c_pos]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith only [this, hln_c_pos]
    have hpow4 : (1 / 4 : ℝ) ^ q = (1 / 16 : ℝ) ^ ((q : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]
      congr 1
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    calc ((q : ℝ) / (2 * Real.exp 1 * (0.5 * Real.log (n : ℝ)))) ^ ((q : ℝ) / 2)
        ≤ (1 / (50 * Real.exp 1 * Real.log c)) ^ ((q : ℝ) / 2) :=
          Real.rpow_le_rpow hbase_pos.le hbase_le (by positivity)
      _ = (16 / (50 * Real.exp 1 * Real.log c)) ^ ((q : ℝ) / 2) * (1 / 16 : ℝ) ^ ((q : ℝ) / 2) := by
          rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 1; ring
      _ ≤ (1 / Real.log c) ^ ((q : ℝ) / 2) * (1 / 4 : ℝ) ^ q := by
          rw [hpow4]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) h16_le (by positivity)) (by positivity)
      _ ≤ (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c))) * (1 / 4 : ℝ) ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hn_pos,
            Real.log_div (by norm_num) hln_c_pos.ne', Real.log_one, zero_sub]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -Real.log (Real.log c) * ((q : ℝ) / 2) ≤
              -Real.log (Real.log c) * (0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) / 2) :=
            mul_le_mul_of_nonpos_left (by linarith) (by linarith)
          have hsimp : -Real.log (Real.log c) *
                (0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) / 2) =
              -(0.99 / 100 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by
            ring
          have htarget : Real.log (n : ℝ) * -(Real.log (Real.log c) / (250 * Real.log c)) =
              -(1 / 250 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by ring
          have hpos : 0 < Real.log (Real.log c) / Real.log c * Real.log (n : ℝ) := by positivity
          rw [htarget]; rw [hsimp] at h1; nlinarith only [h1, hpos]
  have hterm : ∀ k ∈ activeK,
      ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ) *
          ((k : ℝ) - (d : ℝ) / 2) ^ q ≤
        (Real.logb 2 (n : ℝ) * (0.4 : ℝ) ^ q +
          (s : ℝ) * Real.logb 2 (n : ℝ) *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))) *
          (cpThresholdDelta c * (d : ℝ)) ^ q := by
    intro k hk
    obtain ⟨hkd, hdel⟩ := Finset.mem_filter.mp hk
    set α : ℝ := ((k : ℝ) - (d : ℝ) / 2) * Real.sqrt c / (d : ℝ)
    have hα_le : |α| ≤ 1 / 10 := by
      dsimp only [α]
      rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hc_pos), abs_of_pos hd_pos,
        div_le_iff₀ hd_pos]
      rw [cpDelta2_eq] at hdel
      have hmul := mul_le_mul_of_nonneg_right hdel (Real.sqrt_pos.mpr hc_pos).le
      have hsimp : 1 / (10 * Real.sqrt c) * (d : ℝ) * Real.sqrt c = 1 / 10 * (d : ℝ) := by
        have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        field_simp
      linarith
    have hkm_eq : ((k : ℝ) - (d : ℝ) / 2) ^ q = α ^ q * ((d : ℝ) / Real.sqrt c) ^ q := by
      rw [← mul_pow]; congr 1
      dsimp only [α]
      have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
      field_simp
    have hα_pow : α ^ q ≤ (1 / 10 : ℝ) ^ q := by
      rcases hq_even with ⟨j, hj⟩
      rw [hj, ← two_mul, pow_mul, pow_mul, ← sq_abs α]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hα_le 2) j
    have hcard := hE3 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)) hdel
    have hnonneg : 0 ≤ ((k : ℝ) - (d : ℝ) / 2) ^ q := hq_even.pow_nonneg _
    have hscal : (1 / 4 : ℝ) ^ q * ((d : ℝ) / Real.sqrt c) ^ q =
        (cpThresholdDelta c * (d : ℝ)) ^ q := by
      rw [← mul_pow]; congr 1; rw [cpThresholdDelta_eq]; ring
    have h10_4 : (1 / 10 : ℝ) ^ q = (0.4 : ℝ) ^ q * (1 / 4 : ℝ) ^ q := by
      rw [← mul_pow]; congr 1; norm_num
    calc ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ) *
            ((k : ℝ) - (d : ℝ) / 2) ^ q
        ≤ Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2)) *
            (α ^ q * ((d : ℝ) / Real.sqrt c) ^ q) := by
          rw [← hkm_eq]; exact mul_le_mul_of_nonneg_right hcard hnonneg
      _ = (Real.logb 2 (n : ℝ) * α ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) * ((n : ℝ) ^ (-(0.5 : ℝ) * α ^ 2) * α ^ q)) *
            ((d : ℝ) / Real.sqrt c) ^ q := by ring
      _ ≤ (Real.logb 2 (n : ℝ) * (1 / 10 : ℝ) ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) *
              ((n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c))) * (1 / 4 : ℝ) ^ q)) *
            ((d : ℝ) / Real.sqrt c) ^ q :=
          mul_le_mul_of_nonneg_right
            (add_le_add
              (mul_le_mul_of_nonneg_left hα_pow hlogbn_pos.le)
              (mul_le_mul_of_nonneg_left (hopt_cp α) (by positivity)))
            (by positivity)
      _ = (Real.logb 2 (n : ℝ) * (0.4 : ℝ) ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) *
              (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))) *
            (cpThresholdDelta c * (d : ℝ)) ^ q := by
          rw [h10_4, ← hscal]; ring
  have hcard_K : (activeK.card : ℝ) ≤ 2 * c * Real.logb 2 (n : ℝ) := by
    have hsub_r : activeK ⊆ Finset.range (d + 1) := Finset.filter_subset _ _
    have h1 : (activeK.card : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub_r).trans_eq (Finset.card_range (d + 1))
    have hlogbn_ge : 200000 ≤ Real.logb 2 (n : ℝ) := by
      have hlog2_lt : Real.log 2 < 0.70 := Real.log_two_lt_d9.trans (by norm_num)
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith only [hln_ge1, hlog2_lt]
    nlinarith only [h1, hd_hi, hc, hlogbn_ge]
  -- Bound the two summed coefficients by `1/4` each using `two_mul_log_logb_add_log_four_le`:
  have hlog2c_le : Real.log (2 * c) ≤ Real.log (n : ℝ) / (2000 * Real.log c) := by
    have h1 : Real.log (2 * c) = Real.log 2 + Real.log c := Real.log_mul (by norm_num) hc_pos.ne'
    have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.trans (by norm_num) |>.le
    have h3 : (1 + Real.log c) * (2000 * Real.log c) ≤ Real.log (n : ℝ) := by
      nlinarith only [hln_ge4, hln_c_ge, hc_pos]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h1, h2, h3, hln_c_pos]
  have hdom_sq : 2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log 4 ≤
      Real.log (n : ℝ) / (2000 * Real.log c) := by
    have hA : 0 < 1 / (2000 * Real.log c) := by positivity
    have hd := two_mul_log_logb_add_log_four_le hn_ge2 hA (by
      have hsq : 16 / (1 / (2000 * Real.log c)) ^ 2 = 64000000 * (Real.log c) ^ 2 := by
        field_simp; norm_num
      rw [hsq]; nlinarith only [hln_ge4, hc_pos, sq_nonneg (Real.log c)])
    simpa [div_eq_mul_inv, mul_comm] using hd
  have hT1 : 2 * c * (Real.logb 2 (n : ℝ)) ^ 2 * (0.4 : ℝ) ^ q ≤ 1 / 4 := by
    have h04 : (0.4 : ℝ) ≤ Real.exp (-0.9) := by
      rw [Real.exp_neg, inv_eq_one_div]
      have h09 : Real.exp 0.9 ≤ 2.5 := by
        have h1 : Real.exp 0.9 = Real.exp 1 * Real.exp (-0.1) := by rw [← Real.exp_add]; norm_num
        have h2 : Real.exp (-0.1) ≤ 0.91 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1) 2
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h3 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
        nlinarith only [h1, h2, h3, Real.exp_pos (-0.1)]
      exact (by norm_num : (0.4 : ℝ) ≤ 1 / 2.5).trans
        (one_div_le_one_div_of_le (Real.exp_pos _) h09)
    have hpow : (0.4 : ℝ) ^ q ≤ Real.exp (-(0.9 * (q : ℝ))) := by
      calc (0.4 : ℝ) ^ q ≤ (Real.exp (-0.9)) ^ q := pow_le_pow_left₀ (by norm_num) h04 q
        _ = Real.exp (-(0.9 * (q : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_sq : (Real.logb 2 (n : ℝ)) ^ 2 = Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hlogbn_pos, Real.rpow_ofNat]
    calc 2 * c * (Real.logb 2 (n : ℝ)) ^ 2 * (0.4 : ℝ) ^ q
        ≤ Real.exp (Real.log (2 * c)) * Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) *
            Real.exp (-(0.9 * (q : ℝ))) := by
          rw [Real.exp_log (by positivity), ← hexp_sq]; gcongr
      _ = Real.exp (Real.log (2 * c) + 2 * Real.log (Real.logb 2 (n : ℝ)) - 0.9 * (q : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-Real.log 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hpos : 0 < Real.log (n : ℝ) / Real.log c := by positivity
          have hq9 : 0.015 * (Real.log (n : ℝ) / Real.log c) ≤ 0.9 * (q : ℝ) := by
            have hr : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) =
                (0.99 / 50 : ℝ) * (Real.log (n : ℝ) / Real.log c) := by ring
            rw [hr] at hq_lo; nlinarith only [hq_lo, hpos]
          have h2000 : Real.log (n : ℝ) / (2000 * Real.log c) =
              (1 / 2000 : ℝ) * (Real.log (n : ℝ) / Real.log c) := by ring
          rw [h2000] at hlog2c_le hdom_sq
          nlinarith only [hlog2c_le, hdom_sq, hq9, hpos]
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hT2 : 2 * c * (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 *
      (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c))) ≤ 1 / 4 := by
    have hs_exp : (s : ℝ) ≤
        Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ)) := by
      have hsv : ovSavingExp c = Real.log (Real.log c) / (1000 * Real.log c) :=
        ovSavingExp_eq_large hc_big
      calc (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c) := hs_hi
        _ = Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ)) := by
            rw [hsv, Real.rpow_def_of_pos hn_pos, mul_comm]
    have hexp_sq : (Real.logb 2 (n : ℝ)) ^ 2 = Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hlogbn_pos, Real.rpow_ofNat]
    have hn_neg : (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c))) =
        Real.exp (-(Real.log (Real.log c) / (250 * Real.log c)) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    calc 2 * c * (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 *
          (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))
        ≤ Real.exp (Real.log (2 * c)) *
            Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ)) *
            Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) *
            Real.exp (-(Real.log (Real.log c) / (250 * Real.log c)) * Real.log (n : ℝ)) := by
          rw [Real.exp_log (by positivity), ← hexp_sq, ← hn_neg]; gcongr
      _ = Real.exp (Real.log (2 * c) +
            Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ) +
            2 * Real.log (Real.logb 2 (n : ℝ)) -
            Real.log (Real.log c) / (250 * Real.log c) * Real.log (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-Real.log 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hpos : 0 < Real.log (n : ℝ) / Real.log c := by positivity
          have h1000 : Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ) =
              (Real.log (Real.log c) / 1000) * (Real.log (n : ℝ) / Real.log c) := by ring
          have h250 : Real.log (Real.log c) / (250 * Real.log c) * Real.log (n : ℝ) =
              (Real.log (Real.log c) / 250) * (Real.log (n : ℝ) / Real.log c) := by ring
          have h2000 : Real.log (n : ℝ) / (2000 * Real.log c) =
              (1 / 2000 : ℝ) * (Real.log (n : ℝ) / Real.log c) := by ring
          rw [h1000, h250]; rw [h2000] at hlog2c_le hdom_sq
          nlinarith only [hlog2c_le, hdom_sq, hll_ge, hpos]
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hbase_pos : 0 < (cpThresholdDelta c * (d : ℝ)) ^ q := by
    rw [cpThresholdDelta_eq]; positivity
  have hsum : ∑ k ∈ activeK,
      ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ) *
        ((k : ℝ) - (d : ℝ) / 2) ^ q ≤
      2 * c * Real.logb 2 (n : ℝ) *
        ((Real.logb 2 (n : ℝ) * (0.4 : ℝ) ^ q +
          (s : ℝ) * Real.logb 2 (n : ℝ) *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))) *
          (cpThresholdDelta c * (d : ℝ)) ^ q) :=
    (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_K (by positivity))
  calc ∑ k ∈ activeK,
        ((Finset.univ.filter fun l : Fin s => hammingDist (grp l) y = k).card : ℝ) *
          ((k : ℝ) - (d : ℝ) / 2) ^ q
      ≤ (2 * c * (Real.logb 2 (n : ℝ)) ^ 2 * (0.4 : ℝ) ^ q +
          2 * c * (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))) *
          (cpThresholdDelta c * (d : ℝ)) ^ q := by
        have heq : 2 * c * Real.logb 2 (n : ℝ) *
            ((Real.logb 2 (n : ℝ) * (0.4 : ℝ) ^ q +
              (s : ℝ) * Real.logb 2 (n : ℝ) *
                (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))) *
              (cpThresholdDelta c * (d : ℝ)) ^ q) =
            (2 * c * (Real.logb 2 (n : ℝ)) ^ 2 * (0.4 : ℝ) ^ q +
              2 * c * (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 *
                (n : ℝ) ^ (-(Real.log (Real.log c) / (250 * Real.log c)))) *
              (cpThresholdDelta c * (d : ℝ)) ^ q := by ring
        linarith only [hsum, heq]
    _ ≤ (1 / 4 + 1 / 4 : ℝ) * (cpThresholdDelta c * (d : ℝ)) ^ q := by
        exact mul_le_mul_of_nonneg_right (by linarith only [hT1, hT2]) hbase_pos.le
    _ < (cpThresholdDelta c * (d : ℝ)) ^ q := by linarith only [hbase_pos]

private theorem cp_det_small_c {c : ℝ} {n d s : ℕ}
    (hc : 1 < c) (hc_small : ¬(Real.exp 500 ≤ c)) (hn_ge2 : 2 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_ge1 : 200000 ≤ Real.log (n : ℝ))
    (hd_pos : (0 : ℝ) < (d : ℝ))
    (hs_le_50k : (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ))
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    (hE2 : cpEventE2 c d s grp y) :
    cpGroupSum (ovDegree c n) grp y < (cpThresholdDelta c * (d : ℝ)) ^ (ovDegree c n) := by
  set q := ovDegree c n
  have hc_pos : 0 < c := by linarith
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hln_c_pos : 0 < Real.log c := Real.log_pos hc
  have hq_even : Even q := even_ovDegree c n
  have hq_lo : Real.log (n : ℝ) / 40000 ≤ (q : ℝ) :=
    ovDegree_lo_small hc hc_small hn_ge2 hln_ge1
  have h04 : (0.4 : ℝ) ≤ Real.exp (-0.9) := by
    rw [Real.exp_neg, inv_eq_one_div]
    have h09 : Real.exp 0.9 ≤ 2.5 := by
      have h1 : Real.exp 0.9 = Real.exp 1 * Real.exp (-0.1) := by rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (-0.1) ≤ 0.91 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1) 2
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h3 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [h1, h2, h3, Real.exp_pos (-0.1)]
    exact (by norm_num : (0.4 : ℝ) ≤ 1 / 2.5).trans (one_div_le_one_div_of_le (Real.exp_pos _) h09)
  have hprod_lt : (s : ℝ) * (0.4 : ℝ) ^ q < 1 := by
    have hpow : (0.4 : ℝ) ^ q ≤ (n : ℝ) ^ (-(9 / 400000 : ℝ)) := by
      calc (0.4 : ℝ) ^ q ≤ (Real.exp (-0.9)) ^ q := pow_le_pow_left₀ (by norm_num) h04 q
        _ = Real.exp (-(0.9 * (q : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(9 / 400000 * Real.log (n : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            have h40 : Real.log (n : ℝ) / 40000 = (1 / 40000 : ℝ) * Real.log (n : ℝ) := by ring
            rw [h40] at hq_lo; linarith
        _ = (n : ℝ) ^ (-(9 / 400000 : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    calc (s : ℝ) * (0.4 : ℝ) ^ q
        ≤ (n : ℝ) ^ (1 / 50000 : ℝ) * (n : ℝ) ^ (-(9 / 400000 : ℝ)) :=
          mul_le_mul hs_le_50k hpow (by positivity) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 / 400000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
  have hterm : ∀ l : Fin s, ((hammingDist (grp l) y : ℝ) - (d : ℝ) / 2) ^ q ≤
      (cpDelta2 c * (d : ℝ)) ^ q := by
    intro l
    rcases hq_even with ⟨j, hj⟩
    rw [hj, ← two_mul, pow_mul, pow_mul, ← sq_abs ((hammingDist (grp l) y : ℝ) - (d : ℝ) / 2)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (hE2 l) 2) j
  have hratio : cpDelta2 c * (d : ℝ) = 0.4 * (cpThresholdDelta c * (d : ℝ)) := by
    rw [cpDelta2_eq, cpThresholdDelta_eq]; ring
  have hbase_pos : 0 < (cpThresholdDelta c * (d : ℝ)) ^ q := by
    rw [cpThresholdDelta_eq]; positivity
  rw [cpGroupSum_eq_sum]
  calc ∑ l : Fin s, ((hammingDist (grp l) y : ℝ) - (d : ℝ) / 2) ^ q
      ≤ ∑ _l : Fin s, (cpDelta2 c * (d : ℝ)) ^ q := Finset.sum_le_sum fun l _ => hterm l
    _ = ((s : ℝ) * (0.4 : ℝ) ^ q) * (cpThresholdDelta c * (d : ℝ)) ^ q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hratio,
          mul_pow]
        ring
    _ < 1 * (cpThresholdDelta c * (d : ℝ)) ^ q := mul_lt_mul_of_pos_right hprod_lt hbase_pos
    _ = (cpThresholdDelta c * (d : ℝ)) ^ q := one_mul _

/-! ### Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:458-463`) -/

/-- **Lemma 3.1 (`lem:core_lemma_cp`, `main.tex:458-463`)**: for any fixed `c > 1`, with even
degree `q = ovDegree c n` (`log₂ n / (50 log₂ c) + O(1)` for `c ≥ 512`) and group size
`s = ovGroupSize c n = n ^ Θ(log log c / log c)`, for sufficiently large `n` and any
`c log₂ n - 1 ≤ d ≤ c log₂ n`, with probability at least `1 - n ^ (-1/200)` a uniform group `X_i`
and independent uniform vector `y_j` satisfy `A_{i,j} < (d/2 - t)^q` simultaneously for every
integer `t ≤ (1/2 - 1/(4 √c)) d`. -/
theorem cp_core_lemma {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      let q := ovDegree c n
      let s := ovGroupSize c n
      1 - (n : ℝ) ^ (-(1 / 200 : ℝ)) ≤
        ((cpGroupPairPMF s d).toOuterMeasure
          {ω | ∀ t : ℕ, (t : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
            cpGroupSum q ω.1 ω.2 < ((d : ℝ) / 2 - (t : ℝ)) ^ q}).toReal := by
  obtain ⟨n₁, hn₁⟩ := cp_events_fail_prob_le hc
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hln_c_pos : 0 < Real.log c := Real.log_pos hc
  let M_c : ℝ := max (Real.exp 200000)
    (max (Real.exp (200000 * Real.log c + 200000))
         (Real.exp (200000000 * (Real.log c) ^ 2 + 1000 * c)))
  refine ⟨max n₁ (Nat.ceil M_c + 4), fun n hn d hd_lo hd_hi => ?_⟩
  intro q s
  have hn_n1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hMc_le : M_c ≤ (n : ℝ) := by
    have h1 : M_c ≤ (Nat.ceil M_c : ℝ) := Nat.le_ceil M_c
    have h2 : (Nat.ceil M_c : ℝ) ≤ (n : ℝ) := by
      have : Nat.ceil M_c + 4 ≤ n := (le_max_right _ _).trans hn
      exact_mod_cast (show Nat.ceil M_c ≤ n by omega)
    linarith
  have hln_ge1 : 200000 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_left _ _).trans hMc_le)
  have hln_ge2 : 200000 * Real.log c + 200000 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hMc_le)
  have hln_ge4 : 200000000 * (Real.log c) ^ 2 + 1000 * c ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hMc_le)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hlogbn_ge_ln : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith only [hln_pos, hlog2_lt]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 100 ≤ c * Real.logb 2 (n : ℝ) := by nlinarith only [hc, hlogbn_ge_ln, hln_ge1]
    linarith
  have hq_even : Even q := even_ovDegree c n
  obtain ⟨-, -, hs_hi⟩ := ovGroupSize_bounds hc hn_ge2
  have hs_le_50k : (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ) :=
    hs_hi.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (ovSavingExp_le hc))
  have hdet : ∀ ω : (Fin s → Fin d → Bool) × (Fin d → Bool),
      (cpEventE2 c d s ω.1 ω.2 ∧ cpEventE3 c n d s ω.1 ω.2) →
      ∀ t : ℕ, (t : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
        cpGroupSum q ω.1 ω.2 < ((d : ℝ) / 2 - (t : ℝ)) ^ q := by
    intro ω ⟨hE2, hE3⟩ t ht
    have hlt_del : cpGroupSum q ω.1 ω.2 < (cpThresholdDelta c * (d : ℝ)) ^ q := by
      by_cases hc_big : Real.exp 500 ≤ c
      · have hc512 : (512 : ℝ) ≤ c := by
          have h10 : (2.718 : ℝ) ^ 10 ≤ Real.exp 10 := by
            rw [show Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
            exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
          have h500 : Real.exp 10 ≤ Real.exp 500 := Real.exp_le_exp.mpr (by norm_num)
          have hnum : (512 : ℝ) ≤ (2.718 : ℝ) ^ 10 := by norm_num
          linarith
        obtain ⟨hq_lo, hq_hi⟩ := ovDegree_bounds_large hc512 hn_ge2 hln_ge2
        have hq_pos_nat : 1 ≤ q := by
          have h1 : (1 : ℝ) ≤ (q : ℝ) := by
            have : 200 ≤ Real.log (n : ℝ) / (50 * Real.log c) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            linarith
          exact_mod_cast h1
        exact cp_det_large_c hc hc_big hn_ge2 hn_pos hln_ge1 hln_ge4 hlogbn_pos hd_pos hd_hi
          hq_even hq_pos_nat hq_hi hq_lo hs_hi ω.1 ω.2 hE2 hE3
      · exact cp_det_small_c hc hc_big hn_ge2 hn_pos hln_ge1 hd_pos hs_le_50k
          ω.1 ω.2 hE2
    have hpow_le : (cpThresholdDelta c * (d : ℝ)) ^ q ≤ ((d : ℝ) / 2 - (t : ℝ)) ^ q :=
      pow_le_pow_left₀ (by rw [cpThresholdDelta_eq]; positivity) (by linarith) q
    exact hlt_del.trans_le hpow_le
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (cpGroupPairPMF s d)
    {ω | ∀ t : ℕ, (t : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
      cpGroupSum q ω.1 ω.2 < ((d : ℝ) / 2 - (t : ℝ)) ^ q}
  have hsub_compl :
      ({ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
        ∀ t : ℕ, (t : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
          cpGroupSum q ω.1 ω.2 < ((d : ℝ) / 2 - (t : ℝ)) ^ q})ᶜ ⊆
      {ω | ¬(cpEventE2 c d s ω.1 ω.2 ∧ cpEventE3 c n d s ω.1 ω.2)} := fun ω hω hev =>
    hω (hdet ω hev)
  have hfail := (toOuterMeasure_mono_toReal _ hsub_compl).trans
    (hn₁ n hn_n1 d s hd_lo hd_hi hs_le_50k)
  linarith

/-- Scaled integer companion to Lemma 3.1 (`lem:core_lemma_cp`): with probability at least
`1 - n ^ (-1/200)`, `cpGroupSumInt q X_i y_j < (d - 2 t)^q` for all
`t ≤ (1/2 - 1/(4 √c)) d`. -/
theorem cp_core_lemma_int {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      let q := ovDegree c n
      let s := ovGroupSize c n
      1 - (n : ℝ) ^ (-(1 / 200 : ℝ)) ≤
        ((cpGroupPairPMF s d).toOuterMeasure
          {ω | ∀ t : ℕ, (t : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) →
            cpGroupSumInt q ω.1 ω.2 < ((d : ℤ) - 2 * (t : ℤ)) ^ q}).toReal := by
  obtain ⟨n₀, hn₀⟩ := cp_core_lemma hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi => ?_⟩
  refine (hn₀ n hn d hd_lo hd_hi).trans (toOuterMeasure_mono_toReal _ fun ω hω => ?_)
  intro t ht
  have hlt := hω t ht
  have hmul : (2 : ℝ) ^ (ovDegree c n) * cpGroupSum (ovDegree c n) ω.1 ω.2 <
      (2 : ℝ) ^ (ovDegree c n) * ((d : ℝ) / 2 - (t : ℝ)) ^ (ovDegree c n) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  rw [← cpGroupSumInt_cast, ← mul_pow, show (2 : ℝ) * ((d : ℝ) / 2 - (t : ℝ)) =
      (d : ℝ) - 2 * (t : ℝ) by ring] at hmul
  exact_mod_cast hmul

end Papers.arxiv_2410_22477
