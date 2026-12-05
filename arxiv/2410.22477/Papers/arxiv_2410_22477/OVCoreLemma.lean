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

public import Papers.arxiv_2410_22477.ProbHelpers
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Analysis Lemma for Average-Case Orthogonal Vectors (Lemma 2.3)

This module proves Lemma 2.3 (`lem:core_lemma`, `main.tex:311-427`) of Alman, Andoni, and Zhang
(`arXiv:2410.22477`), showing that for `q = log₂ n / (50 log₂ c)` (rounded down to an even
integer) and a power-of-two group size `s = n ^ Θ(log log c / log c)`, a random group `X_i` of
`s` vectors and an independent random vector `y_j` satisfy `A_{i,j} < (p² d)^q` with probability
at least `1 - n ^ (-1/20000)`.

We also prove the companion integer-centered statement `ov_core_lemma_int` with `r = ⌊p² d⌋`,
showing `A^ℤ_{i,j} < r^q` with probability at least `1 - n ^ (-1/20000)` so the Word-RAM
algorithm can evaluate the polynomial exactly over `ℤ`.

## Main definitions

* `ovGroupPairPMF`: the joint law of a group `X_i : Fin s → Fin d → Bool` and vector
  `y_j : Fin d → Bool` drawn i.i.d. from `Bernoulli(p)`.
* `ovSavingExp`, `ovDegree`, `ovGroupSize`: explicit exponent saving `Θ(log log c / log c)`,
  even polynomial degree `q`, and power-of-two group size `s = n ^ Θ(log log c / log c)`.
* `ovEventE1`, `ovEventE2`, `ovEventE3`: the three high-probability events `E₁, E₂, E₃`.

## Main results

* `ov_events_fail_prob_le`: `Pr[¬(E₁ ∧ E₂ ∧ E₃)] ≤ n ^ (-1/20000)`.
* `ov_core_lemma_both`: simultaneous real and integer versions of Lemma 2.3.
* `ov_core_lemma`: Lemma 2.3 (`lem:core_lemma`, `main.tex:311-316`) for `ovGroupSum`.
* `ov_core_lemma_int`: integer-centered companion for `ovGroupSumInt` with `r = ⌊p² d⌋`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.Probability
open scoped BigOperators ENNReal

/-- Joint distribution of a group `X_i : Fin s → Fin d → Bool` and an independent vector
`y_j : Fin d → Bool`, with all coordinates i.i.d. `Bernoulli(p)`. -/
noncomputable def ovGroupPairPMF (s d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Fin s → Fin d → Bool) × (Fin d → Bool)) :=
  (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) s).bind fun grp =>
    (bernoulliVecPMF d p hp0 hp1).map fun y => (grp, y)

/-- Definitional product expansion of `ovGroupPairPMF`. -/
theorem ovGroupPairPMF_eq (s d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ovGroupPairPMF s d p hp0 hp1 =
      (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) s).bind fun grp =>
        (bernoulliVecPMF d p hp0 hp1).map fun y => (grp, y) := by
  unfold ovGroupPairPMF; rfl

/-! ### Deterministic bound under `E₁ ∧ E₂ ∧ E₃` (`main.tex:383-427`) -/

/-- Event `E₁`: `‖y‖₁ ∈ p d ± 0.1 c^{1/4} log₂ n` (`main.tex:344`). -/
def ovEventE1 (c p : ℝ) (n d : ℕ) (y : Fin d → Bool) : Prop :=
  |(hammingWeight y : ℝ) - p * (d : ℝ)| ≤
    0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ)

/-- Event `E₂`: for every `x ∈ X_i`, `⟨x, y⟩ ∈ p² d ± 0.2 log₂ n` (`main.tex:345`). -/
def ovEventE2 (p : ℝ) (n d s : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : Prop :=
  ∀ l : Fin s, |(bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)| ≤ 0.2 * Real.logb 2 (n : ℝ)

/-- Event `E₃`: for every integer `k ≤ d` whose normalized deviation
`α = (k - p² d) / log₂ n` satisfies `c^{-1/4} ≤ |α| ≤ 0.2`, the bucket count
`n_k = #{l : Fin s | ⟨grp l, y⟩ = k}` is at most
`log₂ n · (1 + s · n ^ (-1/10000 · α²))` (`main.tex:346-350`). -/
def ovEventE3 (c p : ℝ) (n d s : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : Prop :=
  ∀ k : ℕ, k ≤ d →
    let α := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
    c ^ (-(1 : ℝ) / 4) ≤ |α| → |α| ≤ 0.2 →
    ((Finset.univ.filter fun l : Fin s => bitInnerProd (grp l) y = k).card : ℝ) ≤
      Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2))

private theorem ov_events_fail_prob_E3 {c p : ℝ} {n d s : ℕ}
    (hc : 1 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hln_pos : 0 < Real.log (n : ℝ))
    (hlogbn_pos : 0 < Real.logb 2 (n : ℝ)) (hlogbn_ge : 200000 ≤ Real.logb 2 (n : ℝ))
    (hlogbn_ge_exp13 : Real.exp 13 ≤ Real.logb 2 (n : ℝ))
    (hp_le_3sqrt : p ≤ 3 / Real.sqrt c)
    (hp2d_lo : 0.75 * Real.logb 2 (n : ℝ) ≤ p ^ 2 * (d : ℝ))
    (hp2d_hi : p ^ 2 * (d : ℝ) ≤ 9 * Real.logb 2 (n : ℝ)) :
    ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
      {ω | ovEventE1 c p n d ω.2 ∧ ¬ovEventE3 c p n d s ω.1 ω.2}).toReal ≤
      (n : ℝ) ^ (-(10 : ℝ)) := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  rw [ovGroupPairPMF]
  refine toOuterMeasure_pair_cond_le _ _ {y | ovEventE1 c p n d y}
    (fun grp y => ¬ovEventE3 c p n d s grp y) (Real.rpow_nonneg hn_pos.le _) fun y hy => ?_
  have hμy_diff : |p * (hammingWeight y : ℝ) - p ^ 2 * (d : ℝ)| ≤
      0.3 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
    have hfac : p * (hammingWeight y : ℝ) - p ^ 2 * (d : ℝ) =
        p * ((hammingWeight y : ℝ) - p * (d : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hp0]
    have hc_id : (3 / Real.sqrt c) * (0.1 * c ^ ((1 : ℝ) / 4)) = 0.3 * c ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      have hdiv : c ^ ((1 : ℝ) / 4) / c ^ ((1 : ℝ) / 2) = c ^ (-(1 : ℝ) / 4) := by
        rw [← Real.rpow_sub hc_pos]; congr 1; norm_num
      calc (3 / c ^ ((1 : ℝ) / 2)) * (0.1 * c ^ ((1 : ℝ) / 4))
          = 0.3 * (c ^ ((1 : ℝ) / 4) / c ^ ((1 : ℝ) / 2)) := by ring
        _ = 0.3 * c ^ (-(1 : ℝ) / 4) := by rw [hdiv]
    calc p * |(hammingWeight y : ℝ) - p * (d : ℝ)|
        ≤ (3 / Real.sqrt c) * (0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hp_le_3sqrt hy (abs_nonneg _) (by positivity)
      _ = 0.3 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by rw [← mul_assoc, hc_id]
  have hc_neg14_le1 : c ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc.le (by norm_num)
  have hμy_lo : 0.45 * Real.logb 2 (n : ℝ) ≤ p * (hammingWeight y : ℝ) := by
    have h1 := (abs_le.mp hμy_diff).1
    nlinarith only [h1, hc_neg14_le1, hp2d_lo, hlogbn_pos]
  have hμy_hi : p * (hammingWeight y : ℝ) ≤ 10 * Real.logb 2 (n : ℝ) := by
    have h2 := (abs_le.mp hμy_diff).2
    nlinarith only [h2, hc_neg14_le1, hp2d_hi, hlogbn_pos]
  have hμy_pos : 0 < p * (hammingWeight y : ℝ) := by linarith only [hμy_lo, hlogbn_pos]
  let activeK : Finset ℕ := (Finset.range (d + 1)).filter fun k =>
    let α := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
    c ^ (-(1 : ℝ) / 4) ≤ |α| ∧ |α| ≤ 0.2
  have hset3 : {grp : Fin s → Fin d → Bool | ¬ovEventE3 c p n d s grp y} ⊆
      ⋃ k ∈ activeK, {grp |
        let α := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
        Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2)) ≤
          ((Finset.univ.filter fun l : Fin s => bitInnerProd (grp l) y = k).card : ℝ)} := by
    intro grp hgrp
    simp only [Set.mem_ofPred_eq, ovEventE3, not_forall, not_le] at hgrp
    obtain ⟨k, hkd, hlo, hhi, hgt⟩ := hgrp
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨?_, hgt.le⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo, hhi⟩
  refine (toOuterMeasure_mono_toReal _ hset3).trans
    ((toOuterMeasure_biUnion_le_toReal _ _ _).trans ?_)
  have hterm : ∀ k ∈ activeK,
      ((Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) s).toOuterMeasure
        {grp |
          let α := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
          Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2)) ≤
            ((Finset.univ.filter fun l : Fin s => bitInnerProd (grp l) y = k).card : ℝ)}).toReal ≤
        (n : ℝ) ^ (-(11 : ℝ)) := by
    intro k hk
    obtain ⟨-, hlo, hhi⟩ := Finset.mem_filter.mp hk
    set α : ℝ := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
    have hprob_k : ((bernoulliVecPMF d p hp0 hp1).toOuterMeasure
        {x | bitInnerProd x y = k}).toReal ≤ (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) := by
      set δy : ℝ := 0.5 * |α| * Real.logb 2 (n : ℝ) / (p * (hammingWeight y : ℝ))
      have hδy_0 : 0 ≤ δy := by positivity
      have hδy_1 : δy ≤ 1 := by
        dsimp only [δy]; rw [div_le_one hμy_pos]; nlinarith only [hhi, hμy_lo, hlogbn_pos]
      have hα_mul : (k : ℝ) - p ^ 2 * (d : ℝ) = α * Real.logb 2 (n : ℝ) :=
        (div_mul_cancel₀ _ hlogbn_pos.ne').symm
      have hexp_y : (1 / 10000 : ℝ) * α ^ 2 * Real.log (n : ℝ) ≤
          δy ^ 2 * (p * (hammingWeight y : ℝ)) / 3 := by
        have hsimp : δy ^ 2 * (p * (hammingWeight y : ℝ)) / 3 =
            0.25 * α ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 / (3 * (p * (hammingWeight y : ℝ))) := by
          dsimp only [δy]; rw [div_pow, mul_pow, mul_pow, sq_abs]; field_simp; ring
        rw [hsimp, le_div_iff₀ (by positivity)]
        have hln_le : Real.log (n : ℝ) ≤ 0.70 * Real.logb 2 (n : ℝ) := by
          rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos]
          nlinarith only [hln_pos, hlog2_lt]
        have h1 : (1 / 10000 : ℝ) * α ^ 2 * Real.log (n : ℝ) *
              (3 * (p * (hammingWeight y : ℝ))) ≤
            (1 / 10000 : ℝ) * α ^ 2 * (0.70 * Real.logb 2 (n : ℝ)) *
              (3 * (10 * Real.logb 2 (n : ℝ))) := by gcongr
        have h2 : (1 / 10000 : ℝ) * α ^ 2 * (0.70 * Real.logb 2 (n : ℝ)) *
              (3 * (10 * Real.logb 2 (n : ℝ))) ≤
            0.25 * α ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by
          have hsq : 0 ≤ α ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
          calc (1 / 10000 : ℝ) * α ^ 2 * (0.70 * Real.logb 2 (n : ℝ)) *
                (3 * (10 * Real.logb 2 (n : ℝ)))
              = 0.0021 * (α ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2) := by ring
            _ ≤ 0.25 * (α ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2) := by nlinarith only [hsq]
            _ = 0.25 * α ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
        linarith only [h1, h2]
      have hδy_mul : δy * (p * (hammingWeight y : ℝ)) = 0.5 * |α| * Real.logb 2 (n : ℝ) :=
        div_mul_cancel₀ _ hμy_pos.ne'
      rcases le_or_gt 0 α with hα0 | hα0
      · have habs : |α| = α := abs_of_nonneg hα0
        have hgap : (1 + δy) * (p * (hammingWeight y : ℝ)) ≤ (k : ℝ) := by
          have h2 := (abs_le.mp hμy_diff).2
          rw [add_mul, one_mul, hδy_mul, habs]; rw [habs] at hlo
          have h03 : 0.3 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ) ≤
              0.3 * α * Real.logb 2 (n : ℝ) := by gcongr
          have hm3 : 0.3 * α * Real.logb 2 (n : ℝ) = 0.3 * (α * Real.logb 2 (n : ℝ)) := by ring
          have hm5 : 0.5 * α * Real.logb 2 (n : ℝ) = 0.5 * (α * Real.logb 2 (n : ℝ)) := by ring
          have hnn : 0 ≤ α * Real.logb 2 (n : ℝ) := mul_nonneg hα0 hlogbn_pos.le
          linarith only [h2, hα_mul, h03, hm3, hm5, hnn]
        have hsub_u : {x : Fin d → Bool | bitInnerProd x y = k} ⊆
            {x | (1 + δy) * (p * (hammingWeight y : ℝ)) ≤ (bitInnerProd x y : ℝ)} := by
          intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢; rw [hx]; exact hgap
        calc _ ≤ Real.exp (-(δy ^ 2 * (p * (hammingWeight y : ℝ)) / 3)) :=
              (toOuterMeasure_mono_toReal _ hsub_u).trans
                (bernoulliVec_innerProd_fixed_upper d y hp0 hp1 hδy_0 hδy_1)
          _ ≤ Real.exp (-(1 / 10000 : ℝ) * α ^ 2 * Real.log (n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith only [hexp_y])
          _ = (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) := by
              rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      · have habs : |α| = -α := abs_of_neg hα0
        have hgap : (k : ℝ) ≤ (1 - δy) * (p * (hammingWeight y : ℝ)) := by
          have h1 := (abs_le.mp hμy_diff).1
          rw [sub_mul, one_mul, hδy_mul, habs]; rw [habs] at hlo
          have h03 : 0.3 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ) ≤
              0.3 * (-α) * Real.logb 2 (n : ℝ) := by gcongr
          have hm3 : 0.3 * (-α) * Real.logb 2 (n : ℝ) = -(0.3 * (α * Real.logb 2 (n : ℝ))) := by
            ring
          have hm5 : 0.5 * (-α) * Real.logb 2 (n : ℝ) = -(0.5 * (α * Real.logb 2 (n : ℝ))) := by
            ring
          have hnp : α * Real.logb 2 (n : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hα0.le hlogbn_pos.le
          linarith only [h1, hα_mul, h03, hm3, hm5, hnp]
        have hsub_l : {x : Fin d → Bool | bitInnerProd x y = k} ⊆
            {x | (bitInnerProd x y : ℝ) ≤ (1 - δy) * (p * (hammingWeight y : ℝ))} := by
          intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢; rw [hx]; exact hgap
        have hhalf : δy ^ 2 * (p * (hammingWeight y : ℝ)) / 3 ≤
            δy ^ 2 * (p * (hammingWeight y : ℝ)) / 2 := by
          have : 0 ≤ δy ^ 2 * (p * (hammingWeight y : ℝ)) := by positivity
          linarith
        calc _ ≤ Real.exp (-(δy ^ 2 * (p * (hammingWeight y : ℝ)) / 2)) :=
              (toOuterMeasure_mono_toReal _ hsub_l).trans
                (bernoulliVec_innerProd_fixed_lower d y hp0 hp1 hδy_0)
          _ ≤ Real.exp (-(1 / 10000 : ℝ) * α ^ 2 * Real.log (n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith only [hexp_y, hhalf])
          _ = (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) := by
              rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have hcnt := iid_count_ge_log_mul_le (bernoulliVecPMF d p hp0 hp1) s
      (fun x => bitInnerProd x y = k) hprob_k (Real.rpow_nonneg hn_pos.le _)
      (by linarith only [hlogbn_ge] : 1 ≤ Real.logb 2 (n : ℝ))
    refine hcnt.trans ?_
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_logbn : (13 : ℝ) ≤ Real.log (Real.logb 2 (n : ℝ)) :=
      (Real.le_log_iff_exp_le hlogbn_pos).mpr hlogbn_ge_exp13
    have hln_le_logbn : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith only [hln_pos, hlog2_lt]
    nlinarith only [hlog_logbn, hln_le_logbn, hlogbn_pos, hln_pos]
  have hcard_active : (activeK.card : ℝ) ≤ (n : ℝ) := by
    have hsub_Icc : activeK ⊆ Finset.Icc ⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊
        (⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊) := by
      intro k hk
      obtain ⟨-, -, hhi⟩ := Finset.mem_filter.mp hk
      have hmul : |(k : ℝ) - p ^ 2 * (d : ℝ)| ≤ 0.2 * Real.logb 2 (n : ℝ) := by
        rwa [abs_div, abs_of_pos hlogbn_pos, div_le_iff₀ hlogbn_pos] at hhi
      exact Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le (by linarith [(abs_le.mp hmul).1]),
        Nat.cast_le.mp ((by linarith [(abs_le.mp hmul).2] : (k : ℝ) ≤ _).trans (Nat.le_ceil _))⟩
    have hcard_le := (Finset.card_le_card hsub_Icc).trans_eq (Nat.card_Icc _ _)
    have hceil_lt : (⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ : ℝ) <
        p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hp2d_lo, hlogbn_pos])
    have hfl_gt : p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ) - 1 <
        (⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)); linarith
    have hlogbn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ 0.5 * (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 2 by positivity)
        rw [Real.log_div hn_pos.ne' (by norm_num)] at this
        have hlog2_pos' : 0 < Real.log 2 := hlog2_pos
        linarith only [this, hlog2_pos', Real.log_two_lt_d9]
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
      nlinarith only [h1, hlog2_gt, hn_pos]
    by_cases hle_fc : ⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊ ≤
        ⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ + 1
    · have h1 : (activeK.card : ℝ) ≤
          ((⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ + 1 -
            ⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rw [Nat.cast_sub hle_fc, Nat.cast_add, Nat.cast_one] at h1
      linarith only [h1, hceil_lt, hfl_gt, hlogbn_le_n, hlogbn_ge]
    · have hzero : activeK.card = 0 := by omega
      rw [hzero, Nat.cast_zero]; exact hn_pos.le
  calc ∑ k ∈ activeK, _
      ≤ ∑ _k ∈ activeK, (n : ℝ) ^ (-(11 : ℝ)) := Finset.sum_le_sum hterm
    _ = (activeK.card : ℝ) * (n : ℝ) ^ (-(11 : ℝ)) := by simp
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(11 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_active (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-(10 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num

/-- Probability bound for `E₁`, `E₂`, and `E₃` combined (Proof of (1), `main.tex:352-380`):
for any `c > 1`, when `n` is sufficiently large, `c log₂ n - 1 ≤ d ≤ c log₂ n`,
`√(0.8 / c) ≤ p ≤ 3 / √c`, and `s ≤ n ^ (1 / 50000)`, we have
`Pr[¬(E₁ ∧ E₂ ∧ E₃)] ≤ n ^ (-1 / 20000)`. -/
theorem ov_events_fail_prob_le {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d s : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0.8 / c ≤ p ^ 2 → p ^ 2 ≤ 9 / c →
      ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
        {ω | ¬(ovEventE1 c p n d ω.2 ∧ ovEventE2 p n d s ω.1 ω.2 ∧
          ovEventE3 c p n d s ω.1 ω.2)}).toReal ≤
        (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  -- Choose threshold `n₀` large enough for all asymptotic inequalities (independent of `p`).
  let B₀ : ℝ := max (Real.exp 200000) (Real.exp (Real.exp 13))
  refine ⟨Nat.ceil B₀ + 2, fun n hn d s hd_lo hd_hi hs_le p hp0 hp1 hp_lo hp_hi => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB₀_le : B₀ ≤ (n : ℝ) := by
    have h1 : B₀ ≤ (Nat.ceil B₀ : ℝ) := Nat.le_ceil B₀
    have h2 : (Nat.ceil B₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
    linarith
  have hln_ge_200k : (200000 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_left _ _).trans hB₀_le)
  have hln_ge_exp13 : Real.exp 13 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_right _ _).trans hB₀_le)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hlogbn_ge : (200000 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hlogbn_ge_exp13 : Real.exp 13 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith [Real.exp_pos 13]
  -- Bounds on `p`, `p * d`, `p^2 * d`:
  have hp_sq_pos : 0 < p ^ 2 := lt_of_lt_of_le (by positivity) hp_lo
  have hp_pos : 0 < p := by
    by_contra h
    have hpz : p = 0 := le_antisymm (not_lt.mp h) hp0
    rw [hpz, zero_pow (by decide : 2 ≠ 0)] at hp_sq_pos
    exact lt_irrefl 0 hp_sq_pos
  have hp_le_3sqrt : p ≤ 3 / Real.sqrt c := by
    have h1 : p ^ 2 ≤ (3 / Real.sqrt c) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hc_pos.le]; norm_num; exact hp_hi
    have h2 : p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp0).symm
    rw [h2]
    calc Real.sqrt (p ^ 2) ≤ Real.sqrt ((3 / Real.sqrt c) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / Real.sqrt c := Real.sqrt_sq (by positivity)
  have hp_ge_sqrt : Real.sqrt (0.8 / c) ≤ p := by
    rw [← Real.sqrt_sq hp0]
    exact Real.sqrt_le_sqrt hp_lo
  have hcd_ratio : 0.99 * (c * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
    have h1 : 100 ≤ c * Real.logb 2 (n : ℝ) := by nlinarith
    linarith
  have hp2d_lo : 0.75 * Real.logb 2 (n : ℝ) ≤ p ^ 2 * (d : ℝ) := by
    calc 0.75 * Real.logb 2 (n : ℝ)
        ≤ (0.8 / c) * (0.99 * (c * Real.logb 2 (n : ℝ))) := by
          have : (0.8 / c) * (0.99 * (c * Real.logb 2 (n : ℝ))) =
              0.792 * Real.logb 2 (n : ℝ) := by field_simp; ring
          rw [this]; linarith
      _ ≤ p ^ 2 * (d : ℝ) := mul_le_mul hp_lo hcd_ratio (by positivity) (by positivity)
  have hp2d_hi : p ^ 2 * (d : ℝ) ≤ 9 * Real.logb 2 (n : ℝ) := by
    calc p ^ 2 * (d : ℝ) ≤ (9 / c) * (c * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hp_hi hd_hi (Nat.cast_nonneg d) (by positivity)
      _ = 9 * Real.logb 2 (n : ℝ) := by field_simp
  have hpd_hi : p * (d : ℝ) ≤ 3 * Real.sqrt c * Real.logb 2 (n : ℝ) := by
    calc p * (d : ℝ) ≤ (3 / Real.sqrt c) * (c * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hp_le_3sqrt hd_hi (Nat.cast_nonneg d) (by positivity)
      _ = 3 * Real.sqrt c * Real.logb 2 (n : ℝ) := by
          have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
          have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
          field_simp
          nlinarith only [hsq]
  have hpd_lo : 0.8 * Real.sqrt c * Real.logb 2 (n : ℝ) ≤ p * (d : ℝ) := by
    calc 0.8 * Real.sqrt c * Real.logb 2 (n : ℝ)
        ≤ 0.88 * Real.sqrt c * (0.99 * Real.logb 2 (n : ℝ)) := by
          have hpos : 0 < Real.sqrt c * Real.logb 2 (n : ℝ) := by positivity
          calc 0.8 * Real.sqrt c * Real.logb 2 (n : ℝ)
              = 0.8 * (Real.sqrt c * Real.logb 2 (n : ℝ)) := by ring
            _ ≤ 0.8712 * (Real.sqrt c * Real.logb 2 (n : ℝ)) := by nlinarith only [hpos]
            _ = 0.88 * Real.sqrt c * (0.99 * Real.logb 2 (n : ℝ)) := by ring
      _ ≤ (Real.sqrt (0.8 / c) * c) * (0.99 * Real.logb 2 (n : ℝ)) := by
          have h088 : 0.88 * Real.sqrt c ≤ Real.sqrt (0.8 / c) * c := by
            have hlhs : (0.88 * Real.sqrt c) ^ 2 = 0.7744 * c := by
              rw [mul_pow, Real.sq_sqrt hc_pos.le]; norm_num
            have hrhs : (Real.sqrt (0.8 / c) * c) ^ 2 = 0.8 * c := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 0.88 * Real.sqrt c),
              ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (0.8 / c) * c)]
            exact Real.sqrt_le_sqrt (by linarith only [hlhs, hrhs, hc_pos])
          exact mul_le_mul_of_nonneg_right h088 (by positivity)
      _ = Real.sqrt (0.8 / c) * (0.99 * (c * Real.logb 2 (n : ℝ))) := by ring
      _ ≤ p * (d : ℝ) := mul_le_mul hp_ge_sqrt hcd_ratio (by positivity) hp0
  have hpd_pos : 0 < p * (d : ℝ) := lt_of_lt_of_le (by positivity) hpd_lo
  have hp2d_pos : 0 < p ^ 2 * (d : ℝ) := lt_of_lt_of_le (by positivity) hp2d_lo
  -- Decompose `¬(E₁ ∧ E₂ ∧ E₃) ⊆ (¬E₁) ∪ (¬E₂) ∪ (E₁ ∧ ¬E₃)`.
  have hsub : {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
        ¬(ovEventE1 c p n d ω.2 ∧ ovEventE2 p n d s ω.1 ω.2 ∧
          ovEventE3 c p n d s ω.1 ω.2)} ⊆
      ({ω | ¬ovEventE1 c p n d ω.2} ∪ {ω | ¬ovEventE2 p n d s ω.1 ω.2}) ∪
        {ω | ovEventE1 c p n d ω.2 ∧ ¬ovEventE3 c p n d s ω.1 ω.2} := by
    intro ω hω
    by_cases h1 : ovEventE1 c p n d ω.2
    · by_cases h2 : ovEventE2 p n d s ω.1 ω.2
      · exact Or.inr ⟨h1, fun h3 => hω ⟨h1, h2, h3⟩⟩
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  -- Bound 1: `Pr[¬E₁] ≤ n ^ (-1/10000)`.
  have hPrE1 : ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
      {ω | ¬ovEventE1 c p n d ω.2}).toReal ≤ (n : ℝ) ^ (-(1 / 10000 : ℝ)) := by
    rw [ovGroupPairPMF,
      show {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) | ¬ovEventE1 c p n d ω.2} =
        {ω | ω.2 ∈ {y | ¬ovEventE1 c p n d y}} from rfl,
      toOuterMeasure_pair_snd]
    set δ₁ : ℝ := 0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ) / (p * (d : ℝ))
    have hc14_pos : 0 < c ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hc_pos _
    have hc14_sq : (c ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le, Real.sqrt_eq_rpow]
      norm_num
    have hc14_le : c ^ ((1 : ℝ) / 4) ≤ Real.sqrt c := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hc.le (by norm_num)
    have hδ1_0 : 0 ≤ δ₁ := by positivity
    have hδ1_1 : δ₁ ≤ 1 := by
      dsimp only [δ₁]
      rw [div_le_one hpd_pos]
      have h1 : 0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ) ≤
          0.8 * Real.sqrt c * Real.logb 2 (n : ℝ) := by
        have hpos : 0 < Real.sqrt c * Real.logb 2 (n : ℝ) := by positivity
        have hstep : 0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ) ≤
            0.1 * Real.sqrt c * Real.logb 2 (n : ℝ) := by gcongr
        nlinarith only [hstep, hpos]
      linarith
    have hsub1 : {y : Fin d → Bool | ¬ovEventE1 c p n d y} ⊆
        {y : Fin d → Bool | δ₁ * (p * (d : ℝ)) ≤ |(hammingWeight y : ℝ) - p * (d : ℝ)|} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, ovEventE1, not_le] at hy ⊢
      have hmul : δ₁ * (p * (d : ℝ)) = 0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ) :=
        div_mul_cancel₀ _ hpd_pos.ne'
      linarith
    have htail := (toOuterMeasure_mono_toReal _ hsub1).trans
      (bernoulliVec_weight_tail d hp0 hp1 hδ1_0 hδ1_1)
    have hexp_bound : (0.001 : ℝ) * Real.log (n : ℝ) ≤ δ₁ ^ 2 * (p * (d : ℝ)) / 3 := by
      have hsimp : δ₁ ^ 2 * (p * (d : ℝ)) / 3 =
          0.01 * Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2 / (3 * (p * (d : ℝ))) := by
        dsimp only [δ₁]
        have hsq : (0.1 * c ^ ((1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ 2 =
            0.01 * Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, hc14_sq]; norm_num
        rw [div_pow, hsq]
        field_simp
      rw [hsimp, le_div_iff₀ (by positivity)]
      have hlb : 0.001 * Real.log (n : ℝ) * (3 * (p * (d : ℝ))) ≤
          0.001 * (0.70 * Real.logb 2 (n : ℝ)) * (3 * (3 * Real.sqrt c * Real.logb 2 (n : ℝ))) := by
        have hln_le : Real.log (n : ℝ) ≤ 0.70 * Real.logb 2 (n : ℝ) := by
          rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos]
          nlinarith only [hln_pos, hlog2_lt]
        gcongr
      have hnum : 0.001 * (0.70 * Real.logb 2 (n : ℝ)) *
          (3 * (3 * Real.sqrt c * Real.logb 2 (n : ℝ))) ≤
          0.01 * Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2 := by
        have hsq_pos : 0 ≤ Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
        calc 0.001 * (0.70 * Real.logb 2 (n : ℝ)) *
              (3 * (3 * Real.sqrt c * Real.logb 2 (n : ℝ)))
            = 0.0063 * (Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2) := by ring
          _ ≤ 0.01 * (Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2) := by nlinarith only [hsq_pos]
          _ = 0.01 * Real.sqrt c * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
      linarith only [hlb, hnum]
    calc ((bernoulliVecPMF d p hp0 hp1).toOuterMeasure {y | ¬ovEventE1 c p n d y}).toReal
        ≤ 2 * Real.exp (-(δ₁ ^ 2 * (p * (d : ℝ)) / 3)) := htail
      _ ≤ 2 * Real.exp (-(0.001 * Real.log (n : ℝ))) := by gcongr
      _ = 2 * (n : ℝ) ^ (-(0.001 : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 2; ring
      _ ≤ (n : ℝ) ^ (-(1 / 10000 : ℝ)) :=
          two_mul_rpow_le_rpow
            ((Real.exp_le_exp.mpr (by norm_num)).trans
              ((Real.le_log_iff_exp_le hn_pos).mp hln_ge_200k))
            (by norm_num)
  -- Bound 2: `Pr[¬E₂] ≤ s * n ^ (-1/10000)`.
  have hPrE2 : ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
      {ω | ¬ovEventE2 p n d s ω.1 ω.2}).toReal ≤ (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ)) := by
    have hset : {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) | ¬ovEventE2 p n d s ω.1 ω.2} =
        ⋃ l ∈ (Finset.univ : Finset (Fin s)),
          {ω | ¬(|(bitInnerProd (ω.1 l) ω.2 : ℝ) - p ^ 2 * (d : ℝ)| ≤
            0.2 * Real.logb 2 (n : ℝ))} := by
      ext ω; simp [ovEventE2]
    rw [hset]
    refine (toOuterMeasure_biUnion_le_toReal _ _ _).trans ?_
    have hsingle : ∀ l : Fin s,
        ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
          {ω | ¬(|(bitInnerProd (ω.1 l) ω.2 : ℝ) - p ^ 2 * (d : ℝ)| ≤
            0.2 * Real.logb 2 (n : ℝ))}).toReal ≤ (n : ℝ) ^ (-(1 / 10000 : ℝ)) := by
      intro l
      let E2_pair : Set ((Fin d → Bool) × (Fin d → Bool)) :=
        {q | ¬(|(bitInnerProd q.1 q.2 : ℝ) - p ^ 2 * (d : ℝ)| ≤ 0.2 * Real.logb 2 (n : ℝ))}
      rw [ovGroupPairPMF,
        show {ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
            ¬(|(bitInnerProd (ω.1 l) ω.2 : ℝ) - p ^ 2 * (d : ℝ)| ≤ 0.2 * Real.logb 2 (n : ℝ))} =
          {ω | (ω.1 l, ω.2) ∈ E2_pair} from rfl,
        toOuterMeasure_iid_pair_eval]
      set δ₂ : ℝ := 0.2 * Real.logb 2 (n : ℝ) / (p ^ 2 * (d : ℝ))
      have hδ2_0 : 0 ≤ δ₂ := by positivity
      have hδ2_1 : δ₂ ≤ 1 := by
        dsimp only [δ₂]
        rw [div_le_one hp2d_pos]
        linarith
      have hsub2 : {q : (Fin d → Bool) × (Fin d → Bool) |
          ¬(|(bitInnerProd q.1 q.2 : ℝ) - p ^ 2 * (d : ℝ)| ≤ 0.2 * Real.logb 2 (n : ℝ))} ⊆
          {q | δ₂ * (p ^ 2 * (d : ℝ)) ≤ |(bitInnerProd q.1 q.2 : ℝ) - p ^ 2 * (d : ℝ)|} := by
        intro q hq
        simp only [Set.mem_ofPred_eq, not_le] at hq ⊢
        have hmul : δ₂ * (p ^ 2 * (d : ℝ)) = 0.2 * Real.logb 2 (n : ℝ) :=
          div_mul_cancel₀ _ hp2d_pos.ne'
        linarith
      have htail := (toOuterMeasure_mono_toReal _ hsub2).trans
        (bernoulliVec_innerProd_tail d hp0 hp1 hδ2_0 hδ2_1)
      have hexp2 : (0.002 : ℝ) * Real.log (n : ℝ) ≤ δ₂ ^ 2 * (p ^ 2 * (d : ℝ)) / 3 := by
        have hsimp : δ₂ ^ 2 * (p ^ 2 * (d : ℝ)) / 3 =
            0.04 * (Real.logb 2 (n : ℝ)) ^ 2 / (3 * (p ^ 2 * (d : ℝ))) := by
          dsimp only [δ₂]
          field_simp
          ring
        rw [hsimp, le_div_iff₀ (by positivity)]
        have hln_le : Real.log (n : ℝ) ≤ 0.70 * Real.logb 2 (n : ℝ) := by
          rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos]
          nlinarith only [hln_pos, hlog2_lt]
        have hlb : 0.002 * Real.log (n : ℝ) * (3 * (p ^ 2 * (d : ℝ))) ≤
            0.002 * (0.70 * Real.logb 2 (n : ℝ)) * (3 * (9 * Real.logb 2 (n : ℝ))) := by gcongr
        have hnum : 0.002 * (0.70 * Real.logb 2 (n : ℝ)) * (3 * (9 * Real.logb 2 (n : ℝ))) ≤
            0.04 * (Real.logb 2 (n : ℝ)) ^ 2 := by
          have hsq := sq_nonneg (Real.logb 2 (n : ℝ))
          calc 0.002 * (0.70 * Real.logb 2 (n : ℝ)) * (3 * (9 * Real.logb 2 (n : ℝ)))
              = 0.0378 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
            _ ≤ 0.04 * (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith only [hsq]
        linarith only [hlb, hnum]
      calc _ ≤ 2 * Real.exp (-(δ₂ ^ 2 * (p ^ 2 * (d : ℝ)) / 3)) := htail
        _ ≤ 2 * Real.exp (-(0.002 * Real.log (n : ℝ))) := by gcongr
        _ = 2 * (n : ℝ) ^ (-(0.002 : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 2; ring
        _ ≤ (n : ℝ) ^ (-(1 / 10000 : ℝ)) :=
            two_mul_rpow_le_rpow
              ((Real.exp_le_exp.mpr (by norm_num)).trans
                ((Real.le_log_iff_exp_le hn_pos).mp hln_ge_200k))
              (by norm_num)
    calc ∑ l ∈ (Finset.univ : Finset (Fin s)), _
        ≤ ∑ _l ∈ (Finset.univ : Finset (Fin s)), (n : ℝ) ^ (-(1 / 10000 : ℝ)) :=
          Finset.sum_le_sum fun l _ => hsingle l
      _ = (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ)) := by simp
  -- Bound 3: `Pr[E₁ ∧ ¬E₃] ≤ n ^ (-10)`.
  have hPrE3 := ov_events_fail_prob_E3 (s := s) hc hp0 hp1 hn_pos hln_pos hlogbn_pos hlogbn_ge
    hlogbn_ge_exp13 hp_le_3sqrt hp2d_lo hp2d_hi
  -- Combine all three bounds by union bound!
  have hcomb : ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
        {ω | ¬(ovEventE1 c p n d ω.2 ∧ ovEventE2 p n d s ω.1 ω.2 ∧
          ovEventE3 c p n d s ω.1 ω.2)}).toReal ≤
      (n : ℝ) ^ (-(1 / 10000 : ℝ)) + (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ)) +
        (n : ℝ) ^ (-(10 : ℝ)) := by
    refine (toOuterMeasure_mono_toReal _ hsub).trans ?_
    refine (toOuterMeasure_union_le_toReal _ _ _).trans ?_
    have h12 := toOuterMeasure_union_le_toReal (ovGroupPairPMF s d p hp0 hp1)
      {ω | ¬ovEventE1 c p n d ω.2} {ω | ¬ovEventE2 p n d s ω.1 ω.2}
    linarith
  have hs_term : (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ)) ≤ (n : ℝ) ^ (-(4 / 50000 : ℝ)) := by
    calc (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ))
        ≤ (n : ℝ) ^ (1 / 50000 : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(4 / 50000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h1_le : (n : ℝ) ^ (-(1 / 10000 : ℝ)) ≤ (n : ℝ) ^ (-(4 / 50000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have h10_le : (n : ℝ) ^ (-(10 : ℝ)) ≤ (n : ℝ) ^ (-(4 / 50000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have h3_le : 3 * (n : ℝ) ^ (-(4 / 50000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ (3 / 100000 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
      calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (Real.log (n : ℝ) * (3 / 100000 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc 3 * (n : ℝ) ^ (-(4 / 50000 : ℝ))
        ≤ (n : ℝ) ^ (3 / 100000 : ℝ) * (n : ℝ) ^ (-(4 / 50000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  linarith

/-! ### Factored deterministic helpers for Lemma 2.3 -/

private theorem ov_det_partB {c p m : ℝ} {n d s q : ℕ}
    (hc : 1 < c) (hc_big : Real.exp 500 ≤ c) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_ge1 : 200000 ≤ Real.log (n : ℝ))
    (hln_ge3 : 1000 * c ^ ((1 : ℝ) / 4) ≤ Real.logb 2 (n : ℝ))
    (hlogbn_pos : 0 < Real.logb 2 (n : ℝ))
    (hq_even : Even q) (hq_lo : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) ≤ (q : ℝ))
    (hs_le_50k : (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ))
    (hm_lo : p ^ 2 * (d : ℝ) - 2 ≤ m) (hm_hi : m ≤ p ^ 2 * (d : ℝ))
    (hm_ge : 0.74 * Real.logb 2 (n : ℝ) ≤ m)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) :
    let smallL : Finset (Fin s) := Finset.univ.filter fun l =>
      |((bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)| <
        c ^ (-(1 : ℝ) / 4)
    ∑ l ∈ smallL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q ≤ (1 / 4 : ℝ) * m ^ q := by
  intro smallL
  have hc_pos : 0 < c := by linarith
  have hln_c_ge : (500 : ℝ) ≤ Real.log c := (Real.le_log_iff_exp_le hc_pos).mpr hc_big
  have hln_c_pos : 0 < Real.log c := by linarith
  have h2_le : (2 : ℝ) ≤ c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
    have hc14 : c ^ (-(1 : ℝ) / 4) = (c ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_neg hc_pos.le]; congr 1; ring
    rw [hc14, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hc_pos _)]
    have : 0 < c ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hc_pos _
    linarith
  have htermB : ∀ l ∈ smallL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q ≤
      (2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ q := by
    intro l hl
    have hlt := (Finset.mem_filter.mp hl).2
    rw [abs_div, abs_of_pos hlogbn_pos, div_lt_iff₀ hlogbn_pos] at hlt
    have habs : |(bitInnerProd (grp l) y : ℝ) - m| ≤
        2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
      have htri : |(bitInnerProd (grp l) y : ℝ) - m| ≤
          |(bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)| + |p ^ 2 * (d : ℝ) - m| := by
        have : (bitInnerProd (grp l) y : ℝ) - m =
            ((bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)) + (p ^ 2 * (d : ℝ) - m) := by ring
        rw [this]; exact abs_add_le _ _
      have hpm : |p ^ 2 * (d : ℝ) - m| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    rcases hq_even with ⟨k, hk⟩
    rw [hk, ← two_mul, pow_mul, pow_mul, ← sq_abs ((bitInnerProd (grp l) y : ℝ) - m)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) habs 2) k
  have hB_sum : ∑ l ∈ smallL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q ≤
      (s : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ q := by
    calc ∑ l ∈ smallL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q
        ≤ ∑ _l ∈ smallL, (2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ q :=
          Finset.sum_le_sum htermB
      _ = (smallL.card : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ q := by simp
      _ ≤ (s : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ q := by
          gcongr
          exact_mod_cast (Finset.card_le_univ smallL).trans_eq (Fintype.card_fin s)
  have hratio_B : (s : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) / 0.74) ^ q ≤ 1 / 4 := by
    have hc_base_pos : 0 < 2 * c ^ (-(1 : ℝ) / 4) / 0.74 := by positivity
    have hlog_base : Real.log (2 * c ^ (-(1 : ℝ) / 4) / 0.74) ≤ -0.24 * Real.log c := by
      rw [Real.log_div (by positivity) (by norm_num),
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_pos _).ne',
        Real.log_rpow hc_pos]
      have hlog274 : Real.log 2 - Real.log 0.74 ≤ 1.5 := by
        have h2 : Real.log (2 / 0.74) ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
        have h3 : Real.log 3 ≤ 1.5 := by
          refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.5) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        rw [Real.log_div (by norm_num) (by norm_num)] at h2
        linarith
      linarith
    have hpow_le : (2 * c ^ (-(1 : ℝ) / 4) / 0.74) ^ q ≤ (n : ℝ) ^ (-(1 / 250 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc_base_pos, Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log (2 * c ^ (-(1 : ℝ) / 4) / 0.74) * (q : ℝ) ≤
          (-0.24 * Real.log c) * (0.99 * (Real.log (n : ℝ) / (50 * Real.log c))) :=
        (mul_le_mul_of_nonneg_right hlog_base (Nat.cast_nonneg q)).trans
          (mul_le_mul_of_nonpos_left hq_lo (by linarith))
      have hsimp : (-0.24 * Real.log c) * (0.99 * (Real.log (n : ℝ) / (50 * Real.log c))) =
          -(0.24 * 0.99 / 50) * Real.log (n : ℝ) := by field_simp
      linarith
    calc (s : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) / 0.74) ^ q
        ≤ (n : ℝ) ^ (1 / 50000 : ℝ) * (n : ℝ) ^ (-(1 / 250 : ℝ)) :=
          mul_le_mul hs_le_50k hpow_le (by positivity) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(199 / 50000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ 1 / 4 := by
          rw [Real.rpow_def_of_pos hn_pos]
          have h4 : Real.exp (-(2 : ℝ)) ≤ 1 / 4 := by
            rw [Real.exp_neg, inv_eq_one_div]
            have h2 : (4 : ℝ) ≤ Real.exp 2 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this
              linarith
            exact one_div_le_one_div_of_le (by norm_num) h2
          exact (Real.exp_le_exp.mpr (by linarith)).trans h4
  calc ∑ l ∈ smallL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q
      ≤ (s : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) * Real.logb 2 (n : ℝ)) ^ q := hB_sum
    _ = ((s : ℝ) * (2 * c ^ (-(1 : ℝ) / 4) / 0.74) ^ q) *
          (0.74 * Real.logb 2 (n : ℝ)) ^ q := by
        rw [mul_assoc (s : ℝ), ← mul_pow]; congr 2; ring
    _ ≤ (1 / 4 : ℝ) * (0.74 * Real.logb 2 (n : ℝ)) ^ q := by gcongr
    _ ≤ (1 / 4 : ℝ) * m ^ q := by gcongr

private theorem ov_det_partC_opt {c α : ℝ} {n q : ℕ}
    (hc : 1 < c) (hc_big : Real.exp 500 ≤ c) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_pos : 0 < Real.log (n : ℝ)) (hα_pos : 0 < |α|) (hq_pos_nat : 1 ≤ q)
    (hq_hi : (q : ℝ) ≤ Real.log (n : ℝ) / (50 * Real.log c))
    (hq_lo : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) ≤ (q : ℝ)) :
    (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) * |α| ^ q ≤
      (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) := by
  have hc_pos : 0 < c := by linarith
  have hln_c_ge : (500 : ℝ) ≤ Real.log c := (Real.le_log_iff_exp_le hc_pos).mpr hc_big
  have hln_c_pos : 0 < Real.log c := by linarith
  have hrewrite : (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) =
      Real.exp (-(Real.log (n : ℝ) / 10000) * |α| ^ 2) := by
    rw [Real.rpow_def_of_pos hn_pos, sq_abs]; congr 1; ring
  rw [hrewrite]
  refine (exp_neg_sq_mul_pow_le (lam := Real.log (n : ℝ) / 10000) (α := |α|) (q := q)
    (by positivity) hα_pos hq_pos_nat).trans ?_
  have hbase_le : (q : ℝ) / (2 * Real.exp 1 * (Real.log (n : ℝ) / 10000)) ≤
      100 / (Real.exp 1 * Real.log c) := by
    calc (q : ℝ) / (2 * Real.exp 1 * (Real.log (n : ℝ) / 10000))
        ≤ (Real.log (n : ℝ) / (50 * Real.log c)) /
            (2 * Real.exp 1 * (Real.log (n : ℝ) / 10000)) := by gcongr
      _ = 100 / (Real.exp 1 * Real.log c) := by field_simp; ring
  have hbase_pos : 0 < (q : ℝ) / (2 * Real.exp 1 * (Real.log (n : ℝ) / 10000)) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
    positivity
  have h100_pos : 0 < 100 / (Real.exp 1 * Real.log c) := by positivity
  have hll_ge : (6 : ℝ) ≤ Real.log (Real.log c) := by
    refine (Real.le_log_iff_exp_le hln_c_pos).mpr ?_
    have h1 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
    have h6 : Real.exp 6 ≤ (2.7183 : ℝ) ^ 6 := by
      rw [show Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
    have hnum : (2.7183 : ℝ) ^ 6 ≤ 500 := by norm_num
    linarith
  have hlog_100 : Real.log (100 / (Real.exp 1 * Real.log c)) ≤
      -(0.3 * Real.log (Real.log c)) := by
    rw [Real.log_div (by norm_num) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' hln_c_pos.ne', Real.log_exp]
    have hlog100 : Real.log 100 ≤ 4.7 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
      have h4 : (2.718 : ℝ) ^ 4 ≤ Real.exp 4 := by
        rw [show Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      have h07 : (1.9 : ℝ) ≤ Real.exp 0.7 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h47 : Real.exp 4.7 = Real.exp 4 * Real.exp 0.7 := by rw [← Real.exp_add]; norm_num
      rw [h47]
      have hnum : (100 : ℝ) ≤ (2.718 : ℝ) ^ 4 * 1.9 := by norm_num
      nlinarith
    linarith
  calc ((q : ℝ) / (2 * Real.exp 1 * (Real.log (n : ℝ) / 10000))) ^ ((q : ℝ) / 2)
      ≤ (100 / (Real.exp 1 * Real.log c)) ^ ((q : ℝ) / 2) :=
        Real.rpow_le_rpow hbase_pos.le hbase_le (by positivity)
    _ = Real.exp (Real.log (100 / (Real.exp 1 * Real.log c)) * ((q : ℝ) / 2)) :=
        Real.rpow_def_of_pos h100_pos _
    _ ≤ Real.exp (-(Real.log (Real.log c) / (400 * Real.log c)) * Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : Real.log (100 / (Real.exp 1 * Real.log c)) * ((q : ℝ) / 2) ≤
            (-(0.3 * Real.log (Real.log c))) *
              (0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) / 2) :=
          (mul_le_mul_of_nonneg_right hlog_100 (by positivity : 0 ≤ (q : ℝ) / 2)).trans
            (mul_le_mul_of_nonpos_left (by linarith) (by linarith))
        have hsimp : (-(0.3 * Real.log (Real.log c))) *
              (0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) / 2) =
            -(0.297 / 100) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by
          field_simp; ring
        have hratio_pos : 0 < Real.log (Real.log c) / Real.log c * Real.log (n : ℝ) := by
          positivity
        have htarget : -(Real.log (Real.log c) / (400 * Real.log c)) * Real.log (n : ℝ) =
            -(1 / 400 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by ring
        rw [htarget]
        rw [hsimp] at h1
        linarith
    _ = (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]

private theorem ov_det_partC_C2 {c : ℝ} {n s q : ℕ}
    (hc : 1 < c) (hc_big : Real.exp 500 ≤ c) (hn_ge2 : 2 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_ge1 : 200000 ≤ Real.log (n : ℝ))
    (hln_ge4 : 200000000 * (Real.log c) ^ 2 ≤ Real.log (n : ℝ))
    (hlogbn_pos : 0 < Real.logb 2 (n : ℝ))
    (hq_hi : (q : ℝ) ≤ Real.log (n : ℝ) / (50 * Real.log c))
    (hs_hi : (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c)) :
    (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 * (1.01 / 0.74 : ℝ) ^ q *
      (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) ≤ 1 / 4 := by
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
  have hs_exp : (s : ℝ) ≤
      Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ)) := by
    have hsv : ovSavingExp c = Real.log (Real.log c) / (1000 * Real.log c) :=
      ovSavingExp_eq_large hc_big
    calc (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c) := hs_hi
      _ = Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ)) := by
          rw [hsv, Real.rpow_def_of_pos hn_pos, mul_comm]
  have hlog101 : Real.log (1.01 / 0.74 : ℝ) ≤ 0.32 := by
    refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.32) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hpow101 : (1.01 / 0.74 : ℝ) ^ q ≤
      Real.exp (Real.log (Real.log c) / (900 * Real.log c) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : Real.log (1.01 / 0.74 : ℝ) * (q : ℝ) ≤
        0.32 * (Real.log (n : ℝ) / (50 * Real.log c)) :=
      mul_le_mul hlog101 hq_hi (Nat.cast_nonneg q) (by norm_num)
    have hratio_pos : 0 < Real.log (n : ℝ) / Real.log c := by positivity
    have h2 : 0.32 * (Real.log (n : ℝ) / (50 * Real.log c)) =
        (0.32 / 50 : ℝ) * (Real.log (n : ℝ) / Real.log c) := by ring
    have h3 : Real.log (Real.log c) / (900 * Real.log c) * Real.log (n : ℝ) =
        (Real.log (Real.log c) / 900) * (Real.log (n : ℝ) / Real.log c) := by ring
    rw [h2] at h1; rw [h3]; nlinarith only [h1, hll_ge, hratio_pos]
  have hlog_sq2 : 2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log 4 ≤
      Real.log (Real.log c) / (3000 * Real.log c) * Real.log (n : ℝ) := by
    have hA : 0 < 1 / (3000 * Real.log c) := by positivity
    have hdom := two_mul_log_logb_add_log_four_le hn_ge2 hA (by
      have hsq : 16 / (1 / (3000 * Real.log c)) ^ 2 = 144000000 * (Real.log c) ^ 2 := by
        field_simp; norm_num
      rw [hsq]; nlinarith only [hln_ge4, sq_nonneg (Real.log c)])
    have hratio_pos : 0 < Real.log (n : ℝ) / (3000 * Real.log c) := by positivity
    have hlhs : 1 / (3000 * Real.log c) * Real.log (n : ℝ) =
        1 * (Real.log (n : ℝ) / (3000 * Real.log c)) := by ring
    have hrhs : Real.log (Real.log c) / (3000 * Real.log c) * Real.log (n : ℝ) =
        Real.log (Real.log c) * (Real.log (n : ℝ) / (3000 * Real.log c)) := by ring
    rw [hlhs] at hdom; rw [hrhs]; nlinarith only [hdom, hll_ge, hratio_pos]
  have hexp_sq : (Real.logb 2 (n : ℝ)) ^ 2 = Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hlogbn_pos, Real.rpow_ofNat]
  have hn_neg : (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) =
      Real.exp (-(Real.log (Real.log c) / (400 * Real.log c)) * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  calc (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 * (1.01 / 0.74 : ℝ) ^ q *
        (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c)))
      ≤ Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ)) *
          Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) *
          Real.exp (Real.log (Real.log c) / (900 * Real.log c) * Real.log (n : ℝ)) *
          Real.exp (-(Real.log (Real.log c) / (400 * Real.log c)) * Real.log (n : ℝ)) := by
        rw [← hexp_sq, ← hn_neg]; gcongr
    _ = Real.exp (Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ) +
          2 * Real.log (Real.logb 2 (n : ℝ)) +
          Real.log (Real.log c) / (900 * Real.log c) * Real.log (n : ℝ) -
          Real.log (Real.log c) / (400 * Real.log c) * Real.log (n : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-Real.log 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 < Real.log (Real.log c) / Real.log c * Real.log (n : ℝ) := by positivity
        have h1000 : Real.log (Real.log c) / (1000 * Real.log c) * Real.log (n : ℝ) =
            (1 / 1000 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by ring
        have h900 : Real.log (Real.log c) / (900 * Real.log c) * Real.log (n : ℝ) =
            (1 / 900 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by ring
        have h3000 : Real.log (Real.log c) / (3000 * Real.log c) * Real.log (n : ℝ) =
            (1 / 3000 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by ring
        have h400 : Real.log (Real.log c) / (400 * Real.log c) * Real.log (n : ℝ) =
            (1 / 400 : ℝ) * (Real.log (Real.log c) / Real.log c * Real.log (n : ℝ)) := by ring
        rw [h1000, h900, h400]; rw [h3000] at hlog_sq2; nlinarith only [hpos, hlog_sq2]
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

private theorem ov_det_partC {c p m : ℝ} {n d s q : ℕ}
    (hc : 1 < c) (hc_big : Real.exp 500 ≤ c) (hn_ge2 : 2 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_ge1 : 200000 ≤ Real.log (n : ℝ))
    (hln_ge3 : 1000 * c ^ ((1 : ℝ) / 4) ≤ Real.logb 2 (n : ℝ))
    (hln_ge4 : 200000000 * (Real.log c) ^ 2 ≤ Real.log (n : ℝ))
    (hlogbn_pos : 0 < Real.logb 2 (n : ℝ))
    (hq_even : Even q) (hq_pos_nat : 1 ≤ q)
    (hq_hi : (q : ℝ) ≤ Real.log (n : ℝ) / (50 * Real.log c))
    (hq_lo : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) ≤ (q : ℝ))
    (hs_hi : (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c))
    (hp2d_lo : 0.75 * Real.logb 2 (n : ℝ) ≤ p ^ 2 * (d : ℝ))
    (hm_lo : p ^ 2 * (d : ℝ) - 2 ≤ m) (hm_hi : m ≤ p ^ 2 * (d : ℝ))
    (hm_ge : 0.74 * Real.logb 2 (n : ℝ) ≤ m)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    (hE2 : ovEventE2 p n d s grp y) (hE3 : ovEventE3 c p n d s grp y) :
    let bigL : Finset (Fin s) := Finset.univ.filter fun l =>
      c ^ (-(1 : ℝ) / 4) ≤
        |((bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)|
    ∑ l ∈ bigL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q ≤ (1 / 2 : ℝ) * m ^ q := by
  intro bigL
  have hc_pos : 0 < c := by linarith
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hln_c_ge : (500 : ℝ) ≤ Real.log c := (Real.le_log_iff_exp_le hc_pos).mpr hc_big
  have hln_c_pos : 0 < Real.log c := by linarith
  have hlogbn_ge : (200000 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith
  let activeK : Finset ℕ := (Finset.range (d + 1)).filter fun k =>
    let α := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
    c ^ (-(1 : ℝ) / 4) ≤ |α| ∧ |α| ≤ 0.2
  have hmap : ∀ l ∈ bigL, bitInnerProd (grp l) y ∈ activeK := by
    intro l hl
    have hlo_l := (Finset.mem_filter.mp hl).2
    have hhi_l : |((bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)) /
        Real.logb 2 (n : ℝ)| ≤ 0.2 := by
      rw [abs_div, abs_of_pos hlogbn_pos, div_le_iff₀ hlogbn_pos]; exact hE2 l
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bitInnerProd_le _ _)), hlo_l, hhi_l⟩
  have hfiber : ∑ l ∈ bigL, ((bitInnerProd (grp l) y : ℝ) - m) ^ q =
      ∑ k ∈ activeK,
        ((bigL.filter fun l => bitInnerProd (grp l) y = k).card : ℝ) * ((k : ℝ) - m) ^ q := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ l ∈ bigL.filter (fun l => bitInnerProd (grp l) y = k),
        ((bitInnerProd (grp l) y : ℝ) - m) ^ q =
        ∑ _l ∈ bigL.filter (fun l => bitInnerProd (grp l) y = k), ((k : ℝ) - m) ^ q :=
      Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.mp hl).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  have htermC : ∀ k ∈ activeK,
      ((bigL.filter fun l => bitInnerProd (grp l) y = k).card : ℝ) * ((k : ℝ) - m) ^ q ≤
        Real.logb 2 (n : ℝ) * (0.21 * Real.logb 2 (n : ℝ)) ^ q +
          (s : ℝ) * Real.logb 2 (n : ℝ) * (1.01 * Real.logb 2 (n : ℝ)) ^ q *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) := by
    intro k hk
    obtain ⟨hkd, hlo_k, hhi_k⟩ := Finset.mem_filter.mp hk
    set α : ℝ := ((k : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)
    have hcard_le : ((bigL.filter fun l => bitInnerProd (grp l) y = k).card : ℝ) ≤
        Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2)) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ _)))).trans
        (hE3 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkd)) hlo_k hhi_k)
    have h2_small : (2 : ℝ) ≤ 0.01 * |α| * Real.logb 2 (n : ℝ) := by
      have hc14 : c ^ (-(1 : ℝ) / 4) * c ^ ((1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hc_pos]; norm_num
      have hmul : 1000 ≤ |α| * Real.logb 2 (n : ℝ) :=
        calc (1000 : ℝ) = 1000 * (c ^ (-(1 : ℝ) / 4) * c ^ ((1 : ℝ) / 4)) := by
              rw [hc14]; ring
          _ = c ^ (-(1 : ℝ) / 4) * (1000 * c ^ ((1 : ℝ) / 4)) := by ring
          _ ≤ |α| * Real.logb 2 (n : ℝ) :=
              mul_le_mul hlo_k hln_ge3 (by positivity) (abs_nonneg _)
      linarith
    have hkm_abs : |(k : ℝ) - m| ≤ 1.01 * |α| * Real.logb 2 (n : ℝ) := by
      have htri : |(k : ℝ) - m| ≤ |(k : ℝ) - p ^ 2 * (d : ℝ)| + |p ^ 2 * (d : ℝ) - m| := by
        have : (k : ℝ) - m = ((k : ℝ) - p ^ 2 * (d : ℝ)) + (p ^ 2 * (d : ℝ) - m) := by ring
        rw [this]; exact abs_add_le _ _
      have hpm : |p ^ 2 * (d : ℝ) - m| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      have hk_eq : |(k : ℝ) - p ^ 2 * (d : ℝ)| = |α| * Real.logb 2 (n : ℝ) := by
        dsimp only [α]
        rw [abs_div, abs_of_pos hlogbn_pos, div_mul_cancel₀ _ hlogbn_pos.ne']
      linarith
    have hkm_pow : ((k : ℝ) - m) ^ q ≤ (1.01 * |α| * Real.logb 2 (n : ℝ)) ^ q := by
      rcases hq_even with ⟨j, hj⟩
      rw [hj, ← two_mul, pow_mul, pow_mul, ← sq_abs ((k : ℝ) - m)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hkm_abs 2) j
    have hkm_021 : ((k : ℝ) - m) ^ q ≤ (0.21 * Real.logb 2 (n : ℝ)) ^ q :=
      hkm_pow.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) q)
    have hopt := ov_det_partC_opt hc hc_big hn_pos hln_pos
      (lt_of_lt_of_le (Real.rpow_pos_of_pos hc_pos _) hlo_k) hq_pos_nat hq_hi hq_lo
    have hnonneg : 0 ≤ ((k : ℝ) - m) ^ q := hq_even.pow_nonneg _
    calc ((bigL.filter fun l => bitInnerProd (grp l) y = k).card : ℝ) * ((k : ℝ) - m) ^ q
        ≤ Real.logb 2 (n : ℝ) * (1 + (s : ℝ) * (n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2)) *
            ((k : ℝ) - m) ^ q := mul_le_mul_of_nonneg_right hcard_le hnonneg
      _ = Real.logb 2 (n : ℝ) * ((k : ℝ) - m) ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) *
              ((n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) * ((k : ℝ) - m) ^ q) := by ring
      _ ≤ Real.logb 2 (n : ℝ) * (0.21 * Real.logb 2 (n : ℝ)) ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) *
              ((n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) *
                (1.01 * |α| * Real.logb 2 (n : ℝ)) ^ q) := by gcongr
      _ = Real.logb 2 (n : ℝ) * (0.21 * Real.logb 2 (n : ℝ)) ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) * (1.01 * Real.logb 2 (n : ℝ)) ^ q *
              ((n : ℝ) ^ (-(1 / 10000 : ℝ) * α ^ 2) * |α| ^ q) := by
          have hpow_fac : (1.01 * |α| * Real.logb 2 (n : ℝ)) ^ q =
              (1.01 * Real.logb 2 (n : ℝ)) ^ q * |α| ^ q := by rw [← mul_pow]; congr 1; ring
          rw [hpow_fac]; ring
      _ ≤ Real.logb 2 (n : ℝ) * (0.21 * Real.logb 2 (n : ℝ)) ^ q +
            (s : ℝ) * Real.logb 2 (n : ℝ) * (1.01 * Real.logb 2 (n : ℝ)) ^ q *
              (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) := by gcongr
  have hcard_K : (activeK.card : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hsub_Icc : activeK ⊆
        Finset.Icc ⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊
          ⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ := by
      intro k hk
      obtain ⟨-, -, hhi⟩ := Finset.mem_filter.mp hk
      have hmul : |(k : ℝ) - p ^ 2 * (d : ℝ)| ≤ 0.2 * Real.logb 2 (n : ℝ) := by
        rwa [abs_div, abs_of_pos hlogbn_pos, div_le_iff₀ hlogbn_pos] at hhi
      exact Finset.mem_Icc.mpr
        ⟨Nat.floor_le_of_le (by linarith [(abs_le.mp hmul).1]),
         Nat.cast_le.mp ((by linarith [(abs_le.mp hmul).2] : (k : ℝ) ≤ _).trans (Nat.le_ceil _))⟩
    have hcard_le := (Finset.card_le_card hsub_Icc).trans_eq (Nat.card_Icc _ _)
    have hceil_lt : (⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ : ℝ) <
        p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hfl_gt : p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ) - 1 <
        (⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)); linarith
    by_cases hfc : ⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊ ≤
        ⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ + 1
    · have h2 : (activeK.card : ℝ) ≤
          ((⌈p ^ 2 * (d : ℝ) + 0.2 * Real.logb 2 (n : ℝ)⌉₊ + 1 -
            ⌊p ^ 2 * (d : ℝ) - 0.2 * Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rw [Nat.cast_sub hfc, Nat.cast_add, Nat.cast_one] at h2
      linarith
    · have h0 : activeK.card = 0 := by omega
      rw [h0, Nat.cast_zero]; exact hlogbn_pos.le
  have hsumC : ∑ k ∈ activeK,
        ((bigL.filter fun l => bitInnerProd (grp l) y = k).card : ℝ) * ((k : ℝ) - m) ^ q ≤
      Real.logb 2 (n : ℝ) *
        (Real.logb 2 (n : ℝ) * (0.21 * Real.logb 2 (n : ℝ)) ^ q +
          (s : ℝ) * Real.logb 2 (n : ℝ) * (1.01 * Real.logb 2 (n : ℝ)) ^ q *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c)))) :=
    (Finset.sum_le_sum htermC).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_K (by positivity)
  have hC1 : (Real.logb 2 (n : ℝ)) ^ 2 * (0.21 / 0.74 : ℝ) ^ q ≤ 1 / 4 := by
    have h021_le : (0.21 / 0.74 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      have : (0.21 / 0.74 : ℝ) ≤ 1 / 3 := by norm_num
      exact this.trans (one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith))
    have hpow1 : (0.21 / 0.74 : ℝ) ^ q ≤ Real.exp (-(q : ℝ)) := by
      calc (0.21 / 0.74 : ℝ) ^ q ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ (by norm_num) h021_le q
        _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hlog_sq : 2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log 4 ≤ (q : ℝ) := by
      have hA : 0 < 1 / (60 * Real.log c) := by positivity
      have hdom := two_mul_log_logb_add_log_four_le hn_ge2 hA (by
        have hsq : 16 / (1 / (60 * Real.log c)) ^ 2 = 57600 * (Real.log c) ^ 2 := by
          field_simp; norm_num
        rw [hsq]; nlinarith only [hln_ge4, sq_nonneg (Real.log c)])
      have hq_ge : 1 / (60 * Real.log c) * Real.log (n : ℝ) ≤ (q : ℝ) := by
        have hpos : 0 < Real.log (n : ℝ) / Real.log c := by positivity
        have hlhs : 1 / (60 * Real.log c) * Real.log (n : ℝ) =
            (1 / 60 : ℝ) * (Real.log (n : ℝ) / Real.log c) := by ring
        have hrhs : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) =
            (0.99 / 50 : ℝ) * (Real.log (n : ℝ) / Real.log c) := by ring
        rw [hlhs]; rw [hrhs] at hq_lo; nlinarith
      linarith
    have hexp_sq : (Real.logb 2 (n : ℝ)) ^ 2 = Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hlogbn_pos, Real.rpow_ofNat]
    calc (Real.logb 2 (n : ℝ)) ^ 2 * (0.21 / 0.74 : ℝ) ^ q
        ≤ Real.exp (2 * Real.log (Real.logb 2 (n : ℝ))) * Real.exp (-(q : ℝ)) := by
          rw [← hexp_sq]; gcongr
      _ = Real.exp (2 * Real.log (Real.logb 2 (n : ℝ)) - (q : ℝ)) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hC2 := ov_det_partC_C2 hc hc_big hn_ge2 hn_pos hln_ge1 hln_ge4 hlogbn_pos hq_hi hs_hi
  calc ∑ k ∈ activeK,
        ((bigL.filter fun l => bitInnerProd (grp l) y = k).card : ℝ) * ((k : ℝ) - m) ^ q
      ≤ (Real.logb 2 (n : ℝ)) ^ 2 * (0.21 * Real.logb 2 (n : ℝ)) ^ q +
          (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 * (1.01 * Real.logb 2 (n : ℝ)) ^ q *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c))) := by nlinarith [hsumC]
    _ = ((Real.logb 2 (n : ℝ)) ^ 2 * (0.21 / 0.74 : ℝ) ^ q +
          (s : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 * (1.01 / 0.74 : ℝ) ^ q *
            (n : ℝ) ^ (-(Real.log (Real.log c) / (400 * Real.log c)))) *
          (0.74 * Real.logb 2 (n : ℝ)) ^ q := by
        have h1 : (0.21 * Real.logb 2 (n : ℝ)) ^ q =
            (0.21 / 0.74 : ℝ) ^ q * (0.74 * Real.logb 2 (n : ℝ)) ^ q := by
          rw [← mul_pow]; congr 1; ring
        have h2 : (1.01 * Real.logb 2 (n : ℝ)) ^ q =
            (1.01 / 0.74 : ℝ) ^ q * (0.74 * Real.logb 2 (n : ℝ)) ^ q := by
          rw [← mul_pow]; congr 1; ring
        rw [h1, h2]; ring
    _ ≤ (1 / 4 + 1 / 4 : ℝ) * (0.74 * Real.logb 2 (n : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith only [hC1, hC2]) (by positivity)
    _ ≤ (1 / 2 : ℝ) * m ^ q := by
        have : (1 / 4 + 1 / 4 : ℝ) = 1 / 2 := by norm_num
        rw [this]; gcongr

private theorem ov_det_small_c {c p m : ℝ} {n d s : ℕ}
    (hc : 1 < c) (hc_small : ¬(Real.exp 500 ≤ c)) (hn_ge2 : 2 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hln_ge1 : 200000 ≤ Real.log (n : ℝ))
    (hlogbn_pos : 0 < Real.logb 2 (n : ℝ)) (hlogbn_ge_ln : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hs_le_50k : (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ))
    (hm_lo : p ^ 2 * (d : ℝ) - 2 ≤ m) (hm_hi : m ≤ p ^ 2 * (d : ℝ))
    (hm_ge : 0.74 * Real.logb 2 (n : ℝ) ≤ m)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    (hE2 : ovEventE2 p n d s grp y) :
    ∑ l : Fin s, ((bitInnerProd (grp l) y : ℝ) - m) ^ (ovDegree c n) < m ^ (ovDegree c n) := by
  set q := ovDegree c n
  have hq_even : Even q := even_ovDegree c n
  have hterm_sm : ∀ l : Fin s, ((bitInnerProd (grp l) y : ℝ) - m) ^ q ≤
      (0.21 * Real.logb 2 (n : ℝ)) ^ q := by
    intro l
    have htri : |(bitInnerProd (grp l) y : ℝ) - m| ≤
        |(bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)| + |p ^ 2 * (d : ℝ) - m| := by
      have : (bitInnerProd (grp l) y : ℝ) - m =
          ((bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)) + (p ^ 2 * (d : ℝ) - m) := by ring
      rw [this]; exact abs_add_le _ _
    have hpm : |p ^ 2 * (d : ℝ) - m| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |(bitInnerProd (grp l) y : ℝ) - m| ≤ 0.21 * Real.logb 2 (n : ℝ) := by
      linarith [hE2 l]
    rcases hq_even with ⟨j, hj⟩
    rw [hj, ← two_mul, pow_mul, pow_mul, ← sq_abs ((bitInnerProd (grp l) y : ℝ) - m)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) h2 2) j
  have hq_lo_sm : Real.log (n : ℝ) / 40000 ≤ (q : ℝ) :=
    ovDegree_lo_small hc hc_small hn_ge2 hln_ge1
  have h021_le : (0.21 / 0.74 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have : (0.21 / 0.74 : ℝ) ≤ 1 / 3 := by norm_num
    exact this.trans (one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith))
  have hpow_sm : (0.21 / 0.74 : ℝ) ^ q ≤ (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    calc (0.21 / 0.74 : ℝ) ^ q ≤ (Real.exp (-1)) ^ q :=
          pow_le_pow_left₀ (by norm_num) h021_le q
      _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(Real.log (n : ℝ) / 40000)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hprod_lt : (s : ℝ) * (0.21 / 0.74 : ℝ) ^ q < 1 := by
    calc (s : ℝ) * (0.21 / 0.74 : ℝ) ^ q
        ≤ (n : ℝ) ^ (1 / 50000 : ℝ) * (n : ℝ) ^ (-(1 / 40000 : ℝ)) :=
          mul_le_mul hs_le_50k hpow_sm (by positivity) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 / 200000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
  calc ∑ l : Fin s, ((bitInnerProd (grp l) y : ℝ) - m) ^ q
      ≤ ∑ _l : Fin s, (0.21 * Real.logb 2 (n : ℝ)) ^ q :=
        Finset.sum_le_sum fun l _ => hterm_sm l
    _ = ((s : ℝ) * (0.21 / 0.74 : ℝ) ^ q) * (0.74 * Real.logb 2 (n : ℝ)) ^ q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_assoc (s : ℝ), ← mul_pow]; congr 2; ring
    _ < 1 * (0.74 * Real.logb 2 (n : ℝ)) ^ q :=
        mul_lt_mul_of_pos_right hprod_lt (by positivity)
    _ ≤ m ^ q := by rw [one_mul]; gcongr

/-- **Lemma 2.3 (`lem:core_lemma`, `main.tex:311-316`)** (with both real-centered `ovGroupSum`
and integer-centered `ovGroupSumInt` with `r = ⌊p² d⌋` under the same events `E₁ ∧ E₂ ∧ E₃`):
for any fixed `c > 1`, with even degree `q = ovDegree c n` (`log₂ n / (50 log₂ c) + O(1)` for
`c ≥ 512`) and power-of-two group size `s = ovGroupSize c n = n ^ Θ(log log c / log c)`,
for every `p ∈ (0, 1)` with `0.8 / c ≤ p² ≤ 9 / c` (in particular `√(1/c) ≤ p ≤ 3/√c`) and
sufficiently large `n`, with probability at least `1 - n ^ (-1/20000)` we simultaneously have
`ovGroupSum p q X_i y_j < (p² d)^q` and `ovGroupSumInt ⌊p² d⌋ q X_i y_j < ⌊p² d⌋^q`. -/
theorem ov_core_lemma_both {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0.8 / c ≤ p ^ 2 → p ^ 2 ≤ 9 / c →
      let q := ovDegree c n
      let s := ovGroupSize c n
      1 - (n : ℝ) ^ (-(1 / 20000 : ℝ)) ≤
        ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
          {ω | ovGroupSum p q ω.1 ω.2 < (p ^ 2 * (d : ℝ)) ^ q ∧
               ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
                 ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q}).toReal := by
  obtain ⟨n₁, hn₁⟩ := ov_events_fail_prob_le hc
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hln_c_pos : 0 < Real.log c := Real.log_pos hc
  let M_c : ℝ := max (Real.exp 200000)
    (max (Real.exp (200000 * Real.log c + 200000))
      (max (Real.exp (1000 * c ^ ((1 : ℝ) / 4) + 100000 * (ovSavingExp c)⁻¹))
           (Real.exp (200000000 * (Real.log c) ^ 2))))
  refine ⟨max n₁ (Nat.ceil M_c + 4), fun n hn d hd_lo hd_hi p hp0 hp1 hp_lo hp_hi => ?_⟩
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
    (Real.le_log_iff_exp_le hn_pos).mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans hMc_le)
  have hln_ge3_raw : 1000 * c ^ ((1 : ℝ) / 4) + 100000 * (ovSavingExp c)⁻¹ ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hMc_le)
  have hln_ge4 : 200000000 * (Real.log c) ^ 2 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hMc_le)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hln_pos hlog2_pos
  have hlogbn_ge_ln : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith
  have hln_ge3 : 1000 * c ^ ((1 : ℝ) / 4) ≤ Real.logb 2 (n : ℝ) := by
    have : 0 < (ovSavingExp c)⁻¹ := inv_pos.mpr (ovSavingExp_pos hc)
    linarith
  have hq_even : Even q := even_ovDegree c n
  obtain ⟨-, -, hs_hi⟩ := ovGroupSize_bounds hc hn_ge2
  have hs_le_50k : (s : ℝ) ≤ (n : ℝ) ^ (1 / 50000 : ℝ) :=
    hs_hi.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (ovSavingExp_le hc))
  have hcd_ratio : 0.99 * (c * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
    have : 100 ≤ c * Real.logb 2 (n : ℝ) := by nlinarith
    linarith
  have hp2d_lo : 0.75 * Real.logb 2 (n : ℝ) ≤ p ^ 2 * (d : ℝ) := by
    calc 0.75 * Real.logb 2 (n : ℝ)
        ≤ (0.8 / c) * (0.99 * (c * Real.logb 2 (n : ℝ))) := by
          have : (0.8 / c) * (0.99 * (c * Real.logb 2 (n : ℝ))) =
              0.792 * Real.logb 2 (n : ℝ) := by field_simp; ring
          rw [this]; linarith
      _ ≤ p ^ 2 * (d : ℝ) := mul_le_mul hp_lo hcd_ratio (by positivity) (by positivity)
  have hdet : ∀ ω : (Fin s → Fin d → Bool) × (Fin d → Bool),
      (ovEventE1 c p n d ω.2 ∧ ovEventE2 p n d s ω.1 ω.2 ∧ ovEventE3 c p n d s ω.1 ω.2) →
      ovGroupSum p q ω.1 ω.2 < (p ^ 2 * (d : ℝ)) ^ q ∧
        ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
          ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q := by
    intro ω ⟨_, hE2, hE3⟩
    suffices hunif : ∀ m : ℝ, p ^ 2 * (d : ℝ) - 2 ≤ m → m ≤ p ^ 2 * (d : ℝ) →
        ∑ l : Fin s, ((bitInnerProd (ω.1 l) ω.2 : ℝ) - m) ^ q < m ^ q by
      refine ⟨?_, fun r hr_ge hr_le => ?_⟩
      · rw [ovGroupSum_eq_sum]
        exact hunif (p ^ 2 * (d : ℝ)) (by linarith) le_rfl
      · have hint := hunif (r : ℝ) hr_ge hr_le
        have hcast : (ovGroupSumInt r q ω.1 ω.2 : ℝ) =
            ∑ l : Fin s, ((bitInnerProd (ω.1 l) ω.2 : ℝ) - (r : ℝ)) ^ q := by
          rw [ovGroupSumInt_eq_sum]; simp
        have hcast_lt : (ovGroupSumInt r q ω.1 ω.2 : ℝ) < ((r : ℤ) ^ q : ℝ) := by
          rw [hcast]; simpa using hint
        exact_mod_cast hcast_lt
    intro m hm_lo hm_hi
    have hm_ge : 0.74 * Real.logb 2 (n : ℝ) ≤ m := by linarith
    have hm_pos : 0 < m := by linarith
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
      have hsplit : ∑ l : Fin s, ((bitInnerProd (ω.1 l) ω.2 : ℝ) - m) ^ q =
          (∑ l ∈ Finset.univ.filter (fun l : Fin s =>
              |((bitInnerProd (ω.1 l) ω.2 : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)| <
                c ^ (-(1 : ℝ) / 4)),
            ((bitInnerProd (ω.1 l) ω.2 : ℝ) - m) ^ q) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin s =>
              c ^ (-(1 : ℝ) / 4) ≤
                |((bitInnerProd (ω.1 l) ω.2 : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)|),
            ((bitInnerProd (ω.1 l) ω.2 : ℝ) - m) ^ q) := by
        have := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin s)))
          (p := fun l =>
            |((bitInnerProd (ω.1 l) ω.2 : ℝ) - p ^ 2 * (d : ℝ)) / Real.logb 2 (n : ℝ)| <
              c ^ (-(1 : ℝ) / 4))
          (f := fun l => ((bitInnerProd (ω.1 l) ω.2 : ℝ) - m) ^ q)).symm
        simpa only [not_lt] using this
      have hB := ov_det_partB hc hc_big hn_pos hln_ge1 hln_ge3 hlogbn_pos hq_even hq_lo
        hs_le_50k hm_lo hm_hi hm_ge ω.1 ω.2
      have hC := ov_det_partC hc hc_big hn_ge2 hn_pos hln_ge1 hln_ge3 hln_ge4 hlogbn_pos hq_even
        hq_pos_nat hq_hi hq_lo hs_hi hp2d_lo hm_lo hm_hi hm_ge ω.1 ω.2 hE2 hE3
      rw [hsplit]
      have hmq_pos : 0 < m ^ q := pow_pos hm_pos q
      linarith
    · exact ov_det_small_c hc hc_big hn_ge2 hn_pos hln_ge1 hlogbn_pos hlogbn_ge_ln hs_le_50k
        hm_lo hm_hi hm_ge ω.1 ω.2 hE2
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (ovGroupPairPMF s d p hp0 hp1)
    {ω | ovGroupSum p q ω.1 ω.2 < (p ^ 2 * (d : ℝ)) ^ q ∧
         ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
           ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q}
  have hsub_compl :
      ({ω : (Fin s → Fin d → Bool) × (Fin d → Bool) |
        ovGroupSum p q ω.1 ω.2 < (p ^ 2 * (d : ℝ)) ^ q ∧
        ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
          ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q})ᶜ ⊆
      {ω | ¬(ovEventE1 c p n d ω.2 ∧ ovEventE2 p n d s ω.1 ω.2 ∧
        ovEventE3 c p n d s ω.1 ω.2)} := by
    intro ω hω hev
    exact hω (hdet ω hev)
  have hfail := (toOuterMeasure_mono_toReal _ hsub_compl).trans
    (hn₁ n hn_n1 d s hd_lo hd_hi hs_le_50k p hp0 hp1 hp_lo hp_hi)
  linarith

/-- **Lemma 2.3 (`lem:core_lemma`, `main.tex:311-316`)**: for any fixed `c > 1`, with even degree
`q = ovDegree c n` (`log₂ n / (50 log₂ c) + O(1)` for `c ≥ 512`) and group size
`s = ovGroupSize c n = n ^ Θ(log log c / log c)`, for every `p ∈ (0, 1)` with
`√(1/c) ≤ p ≤ 3 / √c` and sufficiently large `n`, `Pr[A_{i,j} < (p² d)^q] ≥ 1 - n ^ (-1/20000)`.
-/
theorem ov_core_lemma {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      Real.sqrt (1 / c) ≤ p → p ≤ 3 * Real.sqrt (1 / c) →
      let q := ovDegree c n
      let s := ovGroupSize c n
      1 - (n : ℝ) ^ (-(1 / 20000 : ℝ)) ≤
        ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
          {ω | ovGroupSum p q ω.1 ω.2 < (p ^ 2 * (d : ℝ)) ^ q}).toReal := by
  obtain ⟨n₀, hn₀⟩ := ov_core_lemma_both hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi p hp0 hp1 hplo hphi => ?_⟩
  have hc_pos : 0 < c := by linarith
  have hp_lo : 0.8 / c ≤ p ^ 2 := by
    have h1 : 1 / c ≤ p ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hplo 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have : 0.8 / c ≤ 1 / c := div_le_div_of_nonneg_right (by norm_num) hc_pos.le
    linarith
  have hp_hi : p ^ 2 ≤ 9 / c := by
    have h1 := pow_le_pow_left₀ hp0 hphi 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h2 : (3 : ℝ) ^ 2 * (1 / c) = 9 / c := by ring
    linarith
  exact (hn₀ n hn d hd_lo hd_hi p hp0 hp1 hp_lo hp_hi).trans
    (toOuterMeasure_mono_toReal _ fun ω hω => hω.1)

/-- Integer-centered companion to Lemma 2.3 (`lem:core_lemma`), for `r = ⌊p² d⌋`: with
probability at least `1 - n ^ (-1/20000)`, `ovGroupSumInt ⌊p² d⌋ q X_i y_j < ⌊p² d⌋^q`. -/
theorem ov_core_lemma_int {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0.8 / c ≤ p ^ 2 → p ^ 2 ≤ 9 / c →
      let q := ovDegree c n
      let s := ovGroupSize c n
      let r := ⌊p ^ 2 * (d : ℝ)⌋₊
      1 - (n : ℝ) ^ (-(1 / 20000 : ℝ)) ≤
        ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
          {ω | ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q}).toReal := by
  obtain ⟨n₀, hn₀⟩ := ov_core_lemma_both hc
  refine ⟨n₀, fun n hn d hd_lo hd_hi p hp0 hp1 hplo hphi => ?_⟩
  refine (hn₀ n hn d hd_lo hd_hi p hp0 hp1 hplo hphi).trans
    (toOuterMeasure_mono_toReal _ fun ω hω => ?_)
  exact hω.2 ⌊p ^ 2 * (d : ℝ)⌋₊ (by have := Nat.lt_floor_add_one (p ^ 2 * (d : ℝ)); linarith)
    (Nat.floor_le (by positivity))

/-- Simultaneous integer-centered companion to Lemma 2.3 valid for every integer center
`r ∈ [p² d - 2, p² d]` simultaneously (covering empirical `r̂` estimated from `X` on the Word RAM).
-/
theorem ov_core_lemma_int_any {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      0.8 / c ≤ p ^ 2 → p ^ 2 ≤ 9 / c →
      let q := ovDegree c n
      let s := ovGroupSize c n
      1 - (n : ℝ) ^ (-(1 / 20000 : ℝ)) ≤
        ((ovGroupPairPMF s d p hp0 hp1).toOuterMeasure
          {ω | ∀ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) → (r : ℝ) ≤ p ^ 2 * (d : ℝ) →
            ovGroupSumInt r q ω.1 ω.2 < (r : ℤ) ^ q}).toReal := by
  obtain ⟨n₀, hn₀⟩ := ov_core_lemma_both hc
  exact ⟨n₀, fun n hn d hd_lo hd_hi p hp0 hp1 hplo hphi =>
    (hn₀ n hn d hd_lo hd_hi p hp0 hp1 hplo hphi).trans
      (toOuterMeasure_mono_toReal _ fun ω hω => hω.2)⟩

end Papers.arxiv_2410_22477
