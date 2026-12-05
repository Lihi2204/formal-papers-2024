

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the class of almost
   subadditive weight functions", arXiv:2401.10933, https://arxiv.org/abs/2401.10933, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128682. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10933.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Associated Weight Functions, Growth Criteria, and Sequence Bridges

Structural properties and growth characterizations for the associated weight function `ω_M` of a
logarithmically convex weight sequence `M ∈ ℒ𝒞`, moderate-growth quotient criteria, Komatsu's
non-quasianalyticity equivalence, asymptotic dominance bridges between associated weight functions,
sublinear growth `(ω_5)` versus factorial and quotient asymptotics, and Gevrey benchmark sequences.

## Main declarations

* `Ultradifferentiable.IsLCWeightSeq.isWeightFun_assocWeightFun`,
  `Ultradifferentiable.IsLCWeightSeq.isNormalizedWeightFun_assocWeightFun`,
  `Ultradifferentiable.IsLCWeightSeq.continuousOn_assocWeightFun`,
  `Ultradifferentiable.IsLCWeightSeq.hasOmega3_assocWeightFun`,
  `Ultradifferentiable.IsLCWeightSeq.hasOmega4_assocWeightFun`,
  `Ultradifferentiable.IsLCWeightSeq.isBMTWeight_assocWeightFun_iff_hasOmega1`: every `M ∈ ℒ𝒞`
  yields a continuous normalized weight function `ω_M` satisfying `(ω_3)` and `(ω_4)`, so `ω_M` is
  a BMT weight if and only if `(ω_1)` holds.
* `Ultradifferentiable.IsLCWeightSeq.hasOmega1_assocWeightFun_iff_exists_liminf_rpow_gt_one`,
  `Ultradifferentiable.IsLCWeightSeq.hasOmega1_assocWeightFun_of_hasBeta3`,
  `Ultradifferentiable.IsLCWeightSeq.hasBeta3_iff_hasOmega1_assocWeightFun`: root-ratio and
  `(β_3)` quotient characterizations of `(ω_1)` for `ω_M`.
* `Ultradifferentiable.IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_two`,
  `Ultradifferentiable.IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_div_rpow`: quotient doubling
  and root-versus-quotient characterizations of moderate growth `(mg)`.
* `Ultradifferentiable.IsLCWeightSeq.isNonQuasianalyticWeightFun_assocWeightFun_iff`: Komatsu's
  theorem identifying `(ω_nq)` for `ω_M` with summability `(nq)` of `1 / μ_{j + 1}`.
* `Ultradifferentiable.IsLCWeightSeq.exists_bound_of_weightDominates_assocWeightFun`,
  `Ultradifferentiable.IsLCWeightSeq.not_weightDominates_assocWeightFun_of_unbounded_ratio`:
  sequence upper bounds forced by `ω_N ≼ ω_M` and non-dominance under `(mg)` and unbounded root
  ratios.
* `Ultradifferentiable.IsLCWeightSeq.hasOmega5_assocWeightFun_iff_tendsto_div_factorial`,
  `Ultradifferentiable.IsLCWeightSeq.tendsto_div_factorial_iff_tendsto_quot_div`,
  `Ultradifferentiable.IsLCWeightSeq.tendsto_quot_div_of_isNonQuasianalyticSeq`,
  `Ultradifferentiable.gevreySeq`: characterizations of `(ω_5)` via `(M_j / j!)^{1/j} → +∞` and
  `μ_j / j → +∞`, implication from `(nq)`, and Gevrey sequences `G^s = (j!^s)`.

## Source correspondence

Corresponds to Sections 2.4, 3.2 (end), and 3.3 (opening) of
`Comparisonweightfunction.tex`:
* `\label{assoweightrem}`, `\label{beta3}`:
  `IsLCWeightSeq.isWeightFun_assocWeightFun`,
  `IsLCWeightSeq.isNormalizedWeightFun_assocWeightFun`,
  `IsLCWeightSeq.continuousOn_assocWeightFun`, `IsLCWeightSeq.hasOmega3_assocWeightFun`,
  `IsLCWeightSeq.hasOmega4_assocWeightFun`,
  `IsLCWeightSeq.isBMTWeight_assocWeightFun_iff_hasOmega1`,
  `IsLCWeightSeq.hasOmega1_assocWeightFun_iff_exists_liminf_rpow_gt_one`,
  `IsLCWeightSeq.hasOmega1_assocWeightFun_of_hasBeta3`,
  `IsLCWeightSeq.hasBeta3_iff_hasOmega1_assocWeightFun`,
  `IsLCWeightSeq.isNonQuasianalyticWeightFun_assocWeightFun_iff`,
  `IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_two`,
  `IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_div_rpow`.
* `\label{nonequivequ}`, `\label{64equ}`:
  `IsLCWeightSeq.rpow_div_le_weightQuot`,
  `IsLCWeightSeq.exists_bound_of_weightDominates_assocWeightFun`,
  `IsLCWeightSeq.not_weightDominates_assocWeightFun_of_unbounded_ratio`.
* `\label{quasianalyticweightsequsect}`, `\label{promienentexample}`:
  `IsLCWeightSeq.hasOmega5_assocWeightFun_iff_tendsto_div_factorial`,
  `IsLCWeightSeq.tendsto_div_factorial_iff_tendsto_quot_div`,
  `IsLCWeightSeq.tendsto_quot_div_of_isNonQuasianalyticSeq`,
  `gevreySeq`, `isLCWeightSeq_gevreySeq`,
  `tendsto_gevreySeq_div_factorial_rpow_of_lt_one`,
  `tendsto_gevreySeq_one_div_factorial_rpow`.

-/

open Asymptotics Filter MeasureTheory Topology
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

private lemma pow_rpow_one_div {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ k) ^ (1 / (k : ℝ)) = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hk0, Real.rpow_one]

private lemma rpow_one_div_rpow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ (1 / (k : ℝ))) ^ (k : ℝ) = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk0, Real.rpow_one]

private lemma div_eq_prod_weightQuot {M : ℕ → ℝ} (hW : IsWeightSeq M) {a b : ℕ} (hab : a ≤ b) :
    M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M i := by
  rw [← hW.prod_weightQuot b, ← hW.prod_weightQuot a,
    show Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b by ext i; simp; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    mul_div_cancel_left₀ _ (hW.prod_weightQuot a ▸ hW.ne_zero a)]

/-! ### Pointwise and structural properties of `assocWeightFun` -/

section BasicProperties

variable {M : ℕ → ℝ}

/-- For `M ∈ ℒ𝒞` and `k ≥ 1`, log-convexity and normalization yield `(M k) ^ (1 / k) ≤ μ_k`. -/
theorem IsLCWeightSeq.rpow_div_le_weightQuot (hM : IsLCWeightSeq M) {k : ℕ} (hk : 1 ≤ k) :
    (M k) ^ (1 / (k : ℝ)) ≤ weightQuot M k := by
  have hW := hM.isWeightSeq
  have hprod : M k ≤ (weightQuot M k) ^ k := by
    rw [← hW.prod_weightQuot k]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ (hW.weightQuot_pos i).le) fun i hi ↦
      hW.weightQuot_mono (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).trans_eq ?_
    rw [Finset.prod_const, Nat.card_Icc]; simp
  exact (Real.rpow_le_rpow (hW.pos k).le hprod (by positivity)).trans_eq
    (pow_rpow_one_div (hW.weightQuot_pos k).le hk)

private lemma assocWeightFun_le_of_pos (hM : IsLCWeightSeq M) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Real.log (t ^ j / M j) ≤ assocWeightFun M t := by
  rw [assocWeightFun_eq_assocWeight hM.zero_eq ht.le]
  exact hM.isWeightSeq.le_assocWeight hM.isProperWeight ht j

private lemma assocWeightFun_weightQuot (hM : IsLCWeightSeq M) {k : ℕ} (hk : 1 ≤ k) :
    assocWeightFun M (weightQuot M k) = Real.log ((weightQuot M k) ^ k / M k) := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  set t := weightQuot M k
  have ht : 0 < t := hW.weightQuot_pos k
  rw [assocWeightFun_eq_assocWeight hM.zero_eq ht.le, hW.assocWeight_eq_sum_quotCount hprop ht]
  have hkN : k ≤ quotCount M t := (hW.le_quotCount_iff hprop t hk).mpr le_rfl
  rw [show Finset.Icc 1 (quotCount M t) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (quotCount M t) by
      ext i; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
  have htail : ∑ i ∈ Finset.Icc (k + 1) (quotCount M t), Real.log (t / weightQuot M i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      have h1 : t ≤ weightQuot M i := hW.weightQuot_mono hk (by omega)
      have h2 : weightQuot M i ≤ t := (hW.le_quotCount_iff hprop t (by omega)).mp hi.2
      rw [le_antisymm h2 h1, div_self ht.ne', Real.log_one]
  have hprod : t ^ k / M k = ∏ i ∈ Finset.Icc 1 k, (t / weightQuot M i) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, hW.prod_weightQuot k]; simp
  rw [htail, add_zero, hprod, Real.log_prod fun i _ ↦ (div_pos ht (hW.weightQuot_pos i)).ne']

private lemma assocWeightFun_eq_sum_max_of_le (hM : IsLCWeightSeq M) {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : quotCount M t ≤ N) :
    assocWeightFun M t =
      ∑ k ∈ Finset.range N, max 0 (Real.log (t / weightQuot M (k + 1))) := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  rw [assocWeightFun_eq_assocWeight hM.zero_eq ht.le, hW.assocWeight_eq_sum_quotCount hprop ht]
  set m := quotCount M t
  have hbij : ∑ k ∈ Finset.Icc 1 m, Real.log (t / weightQuot M k) =
      ∑ k ∈ Finset.range m, Real.log (t / weightQuot M (k + 1)) :=
    Finset.sum_nbij' (· - 1) (· + 1)
      (fun k hk ↦ by simp at hk ⊢; omega) (fun k hk ↦ by simp at hk ⊢; omega)
      (fun k hk ↦ by simp at hk; omega) (fun _ _ ↦ by omega)
      (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
  rw [hbij, ← Finset.sum_range_add_sum_Ico _ hN]
  have h1 : ∑ k ∈ Finset.range m, max 0 (Real.log (t / weightQuot M (k + 1))) =
      ∑ k ∈ Finset.range m, Real.log (t / weightQuot M (k + 1)) :=
    Finset.sum_congr rfl fun k hk ↦ max_eq_right <| Real.log_nonneg <|
      (one_le_div (hW.weightQuot_pos (k + 1))).mpr <|
        (hW.le_quotCount_iff hprop t (Nat.succ_pos k)).mp (by simp at hk; omega)
  have h2 : ∑ k ∈ Finset.Ico m N, max 0 (Real.log (t / weightQuot M (k + 1))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ max_eq_left <| by
      have hgt : t < weightQuot M (k + 1) := by
        by_contra hle; push Not at hle
        have := (hW.le_quotCount_iff hprop t (Nat.succ_pos k)).mpr hle
        simp at hk; omega
      exact Real.log_nonpos (div_nonneg ht.le (hW.weightQuot_pos (k + 1)).le)
        ((div_le_one (hW.weightQuot_pos (k + 1))).mpr hgt.le)
  linarith

/-- For `M ∈ ℒ𝒞`, the associated weight function `ω_M` vanishes on `[0, 1]`. -/
theorem IsLCWeightSeq.isNormalizedWeightFun_assocWeightFun (hM : IsLCWeightSeq M) :
    IsNormalizedWeightFun (assocWeightFun M) := by
  rw [isNormalizedWeightFun_iff]
  rintro t ⟨ht0, ht1⟩
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · exact assocWeightFun_zero M
  · rw [assocWeightFun_eq_assocWeight hM.zero_eq ht0]
    refine le_antisymm ?_ (hM.isWeightSeq.assocWeight_nonneg hM.isProperWeight hpos)
    rw [assocWeight_def]
    exact ciSup_le fun j ↦ Real.log_nonpos (div_nonneg (pow_nonneg ht0 j) (hM.pos j).le)
      ((div_le_one (hM.pos j)).mpr ((pow_le_one₀ ht0 ht1).trans (hM.isWeightSeq.one_le j)))

/-- For `M ∈ ℒ𝒞`, the associated weight function `ω_M` is a weight function. -/
theorem IsLCWeightSeq.isWeightFun_assocWeightFun (hM : IsLCWeightSeq M) :
    IsWeightFun (assocWeightFun M) := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  have hnn : ∀ t ≥ 0, 0 ≤ assocWeightFun M t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [assocWeightFun_zero, le_rfl]
    · rw [assocWeightFun_eq_assocWeight hM.zero_eq ht]; exact hW.assocWeight_nonneg hprop hpos
  rw [isWeightFun_iff]
  refine ⟨hnn, fun s hs t ht hst ↦ ?_, (hW.tendsto_assocWeight_atTop hprop).congr' ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simpa only [assocWeightFun_zero] using hnn t ht
    · rw [assocWeightFun_eq_assocWeight hM.zero_eq hs, assocWeightFun_eq_assocWeight hM.zero_eq ht]
      exact hW.monotoneOn_assocWeight hprop hs_pos (hs_pos.trans_le hst) hst
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (assocWeightFun_eq_assocWeight hM.zero_eq ht).symm

/-- For `M ∈ ℒ𝒞`, `ω_M` is continuous on `[0, +∞)`. -/
theorem IsLCWeightSeq.continuousOn_assocWeightFun (hM : IsLCWeightSeq M) :
    ContinuousOn (assocWeightFun M) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · have hnhds : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
    refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (assocWeightFun_zero M)
    filter_upwards [hnhds] with t ht
    exact (isNormalizedWeightFun_iff _).mp hM.isNormalizedWeightFun_assocWeightFun t ⟨ht.1, ht.2.le⟩
  · set B := x + 1
    set N := quotCount M B
    let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range N, max 0 (Real.log (t / weightQuot M (k + 1)))
    have hg_cont : ContinuousAt g x := by
      suffices ∀ n : ℕ, ContinuousAt
          (fun t ↦ ∑ k ∈ Finset.range n, max 0 (Real.log (t / weightQuot M (k + 1)))) x from this N
      intro n; induction n with
      | zero => simpa only [Finset.sum_range_zero] using continuousAt_const
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add <| continuousAt_const.max <|
          (continuousAt_id.div_const _).log
            (div_pos hx_pos (hM.isWeightSeq.weightQuot_pos (n + 1))).ne'
    have hq_le : ∀ {t : ℝ}, t ≤ B → quotCount M t ≤ N := fun {t} htB ↦ by
      rcases Nat.eq_zero_or_pos (quotCount M t) with h0 | hm1
      · omega
      · exact (hM.isWeightSeq.le_quotCount_iff hM.isProperWeight B hm1).mpr
          (((hM.isWeightSeq.le_quotCount_iff hM.isProperWeight t hm1).mp le_rfl).trans htB)
    refine hg_cont.continuousWithinAt.congr_of_eventuallyEq ?_
      (assocWeightFun_eq_sum_max_of_le hM hx_pos (hq_le (by linarith)))
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx_pos (by linarith : x < B))] with t ht
    exact assocWeightFun_eq_sum_max_of_le hM ht.1 (hq_le ht.2.le)

/-- For `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω_3)`, i.e. `log t = o(ω_M(t))` as `t → +∞`. -/
theorem IsLCWeightSeq.hasOmega3_assocWeightFun (hM : IsLCWeightSeq M) :
    HasOmega3 (assocWeightFun M) := by
  rw [hasOmega3_iff, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / c)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (div_pos two_pos hc) hk
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp (2 * Real.log (M k) / (k : ℝ))))] with t ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hbound : 2 * Real.log (M k) / (k : ℝ) ≤ Real.log t := by
    rw [← Real.log_exp (2 * Real.log (M k) / (k : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht)
  have hlogMk : Real.log (M k) ≤ ((k : ℝ) / 2) * Real.log t := by
    have h1 := mul_le_mul_of_nonneg_left hbound hk_pos.le
    rw [mul_div_cancel₀ _ hk_pos.ne'] at h1; linarith
  have hω : ((k : ℝ) / 2) * Real.log t ≤ assocWeightFun M t := by
    have hterm := assocWeightFun_le_of_pos hM ht0 k
    rw [Real.log_div (pow_pos ht0 k).ne' (hM.pos k).ne', Real.log_pow] at hterm; linarith
  rw [Real.norm_of_nonneg hlogt_pos.le,
    Real.norm_of_nonneg (hM.isWeightFun_assocWeightFun.nonneg ht0.le)]
  have hck : 1 ≤ c * ((k : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hk hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h1; linarith
  calc
    Real.log t ≤ (c * ((k : ℝ) / 2)) * Real.log t := le_mul_of_one_le_left hlogt_pos.le hck
    _ = c * (((k : ℝ) / 2) * Real.log t) := by ring
    _ ≤ c * assocWeightFun M t := mul_le_mul_of_nonneg_left hω hc.le

/-- For `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω_4)`, i.e. `s ↦ ω_M(exp s)` is convex on `ℝ`. -/
theorem IsLCWeightSeq.hasOmega4_assocWeightFun (hM : IsLCWeightSeq M) :
    HasOmega4 (assocWeightFun M) := by
  rw [hasOmega4_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hterm : ∀ s : ℝ, ∀ j : ℕ,
      Real.log ((Real.exp s) ^ j / M j) = (j : ℝ) * s - Real.log (M j) := fun s j ↦ by
    rw [Real.log_div (pow_pos (Real.exp_pos s) j).ne' (hM.pos j).ne', Real.log_pow, Real.log_exp]
  simp only [smul_eq_mul]
  rw [assocWeightFun_eq_assocWeight hM.zero_eq (Real.exp_pos _).le, assocWeight_def]
  refine ciSup_le fun j ↦ ?_
  have hlin : Real.log ((Real.exp (a * x + b * y)) ^ j / M j) =
      a * Real.log ((Real.exp x) ^ j / M j) + b * Real.log ((Real.exp y) ^ j / M j) := by
    rw [hterm, hterm, hterm]
    calc
      (j : ℝ) * (a * x + b * y) - Real.log (M j)
          = (j : ℝ) * (a * x + b * y) - (a + b) * Real.log (M j) := by rw [hab, one_mul]
      _ = a * ((j : ℝ) * x - Real.log (M j)) + b * ((j : ℝ) * y - Real.log (M j)) := by ring
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (assocWeightFun_le_of_pos hM (Real.exp_pos x) j) ha)
    (mul_le_mul_of_nonneg_left (assocWeightFun_le_of_pos hM (Real.exp_pos y) j) hb)

/-- For `M ∈ ℒ𝒞`, `ω_M` is a BMT weight function if and only if it satisfies `(ω_1)`. -/
theorem IsLCWeightSeq.isBMTWeight_assocWeightFun_iff_hasOmega1 (hM : IsLCWeightSeq M) :
    IsBMTWeight (assocWeightFun M) ↔ HasOmega1 (assocWeightFun M) := by
  rw [isBMTWeight_iff]
  exact ⟨fun h ↦ h.2.2.2.1, fun h1 ↦ ⟨hM.isWeightFun_assocWeightFun, hM.continuousOn_assocWeightFun,
    assocWeightFun_zero M, h1, hM.hasOmega3_assocWeightFun, hM.hasOmega4_assocWeightFun⟩⟩

end BasicProperties

/-! ### Moderate growth criteria for weight sequences -/

section ModerateGrowth

variable {M : ℕ → ℝ}

private lemma mul_le_mul_of_balanced (hW : IsWeightSeq M) :
    ∀ d a b : ℕ, d ≤ a → a ≤ b → M a * M b ≤ M (a - d) * M (b + d)
  | 0, _, _, _, _ => by simp
  | d + 1, a, b, hd, hab => by
    have h1 := mul_le_mul_of_balanced hW d a b (by omega) hab
    have hq := hW.weightQuot_mono (i := a - d) (j := b + d + 1) (by omega) (by omega)
    rw [weightQuot_def, weightQuot_succ,
      div_le_div_iff₀ (hW.pos (a - d - 1)) (hW.pos (b + d)),
      show a - d - 1 = a - (d + 1) by omega, show b + d + 1 = b + (d + 1) by omega] at hq
    linarith

/-- For `M ∈ ℒ𝒞`, moderate growth `(mg)` holds if and only if `μ_{2j} / μ_j` is bounded for all
`j ∈ ℕ`. -/
theorem IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_two (hM : IsLCWeightSeq M) :
    HasSeqModerateGrowth M ↔ ∃ H > 0, ∀ j : ℕ, weightQuot M (2 * j) ≤ H * weightQuot M j := by
  have hW := hM.isWeightSeq
  constructor
  · intro hmg
    obtain ⟨C, hC1, hC⟩ := (hasModerateGrowth_iff _).mp
      ((hasSeqModerateGrowth_iff_hasModerateGrowth hM.zero_eq hM.pos).mp hmg)
    have hC0 : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨C ^ 3, by positivity, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · nlinarith [one_le_pow₀ hC1 (n := 3), hW.weightQuot_pos 0]
    · have hprod_lb : (weightQuot M (2 * j)) ^ j ≤ M (3 * j) / M (2 * j) := by
        rw [div_eq_prod_weightQuot hW (by omega : 2 * j ≤ 3 * j)]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ (hW.weightQuot_pos _).le) fun i hi ↦
          hW.weightQuot_mono (i := 2 * j) (by omega) (by simp at hi; omega)).trans' ?_
        rw [Finset.prod_const, Nat.card_Icc, show 3 * j + 1 - (2 * j + 1) = j by omega]
      have hprod_ub : M j ≤ (weightQuot M j) ^ j := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg (hM.pos j).le _)
          (hM.rpow_div_le_weightQuot hj) (Nat.cast_nonneg j)
        rwa [rpow_one_div_rpow (hM.pos j).le hj, Real.rpow_natCast] at h
      have h3j : M (3 * j) / M (2 * j) ≤ C ^ (3 * j) * M j := by
        rw [div_le_iff₀ (hW.pos (2 * j))]
        have hstep := hC (2 * j) j
        rw [show 2 * j + j = 3 * j by omega] at hstep; linarith
      have hpow : (weightQuot M (2 * j)) ^ j ≤ (C ^ 3 * weightQuot M j) ^ j := by
        calc
          (weightQuot M (2 * j)) ^ j ≤ C ^ (3 * j) * M j := hprod_lb.trans h3j
          _ ≤ C ^ (3 * j) * (weightQuot M j) ^ j :=
            mul_le_mul_of_nonneg_left hprod_ub (by positivity)
          _ = (C ^ 3 * weightQuot M j) ^ j := by rw [mul_pow, ← pow_mul]
      have hq_nn : 0 ≤ C ^ 3 * weightQuot M j := mul_nonneg (by positivity) (hW.weightQuot_pos j).le
      exact (pow_le_pow_iff_left₀ (hW.weightQuot_pos _).le hq_nn hj.ne').mp hpow
  · rintro ⟨H₀, _, hquot₀⟩
    let H := max H₀ 1
    have hH1 : 1 ≤ H := le_max_right _ _
    have hH0 : 0 < H := zero_lt_one.trans_le hH1
    have hquot : ∀ j : ℕ, weightQuot M (2 * j) ≤ H * weightQuot M j := fun j ↦
      (hquot₀ j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW.weightQuot_pos j).le)
    have hrec_m : ∀ n : ℕ, M (n + 1) = M n * weightQuot M (n + 1) := fun n ↦ by
      rw [weightQuot_succ]; field_simp [hW.ne_zero n]
    have heven : ∀ m : ℕ, M (2 * m) ≤ H ^ (2 * m) * (M m) ^ 2 := fun m ↦ by
      induction m with
      | zero => simp [hM.zero_eq]
      | succ m ih =>
        have hq1 : weightQuot M (2 * m + 1) ≤ H * weightQuot M (m + 1) :=
          (hW.weightQuot_mono (by omega) (by omega : 2 * m + 1 ≤ 2 * (m + 1))).trans (hquot (m + 1))
        have hq2 : weightQuot M (2 * m + 2) ≤ H * weightQuot M (m + 1) := by
          simpa [Nat.mul_add] using hquot (m + 1)
        have hq_nn : 0 ≤ H * weightQuot M (m + 1) :=
          mul_nonneg hH0.le (hW.weightQuot_pos (m + 1)).le
        have hih_nn : 0 ≤ H ^ (2 * m) * (M m) ^ 2 :=
          mul_nonneg (pow_nonneg hH0.le _) (sq_nonneg _)
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, hrec_m (2 * m + 1), hrec_m (2 * m),
          hrec_m m]
        calc
          M (2 * m) * weightQuot M (2 * m + 1) * weightQuot M (2 * m + 2)
              ≤ (H ^ (2 * m) * (M m) ^ 2) * (H * weightQuot M (m + 1)) *
                  (H * weightQuot M (m + 1)) :=
                mul_le_mul (mul_le_mul ih hq1 (hW.weightQuot_pos _).le hih_nn) hq2
                  (hW.weightQuot_pos _).le (mul_nonneg hih_nn hq_nn)
          _ = H ^ (2 * m + 1 + 1) * (M m * weightQuot M (m + 1)) ^ 2 := by
                rw [pow_succ, pow_succ]; ring
    have hodd : ∀ m : ℕ, M (2 * m + 1) ≤ H ^ (2 * m) * M m * M (m + 1) := fun m ↦ by
      induction m with
      | zero => simp [hM.zero_eq]
      | succ m ih =>
        have hq1 : weightQuot M (2 * m + 2) ≤ H * weightQuot M (m + 1) := by
          simpa [Nat.mul_add] using hquot (m + 1)
        have hq2 : weightQuot M (2 * m + 3) ≤ H * weightQuot M (m + 2) :=
          (hW.weightQuot_mono (by omega) (by omega : 2 * m + 3 ≤ 2 * (m + 2))).trans (hquot (m + 2))
        have hih_nn : 0 ≤ H ^ (2 * m) * M m * M (m + 1) :=
          mul_nonneg (mul_nonneg (pow_nonneg hH0.le _) (hM.pos m).le) (hM.pos (m + 1)).le
        have hq1_nn : 0 ≤ H * weightQuot M (m + 1) :=
          mul_nonneg hH0.le (hW.weightQuot_pos (m + 1)).le
        rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega, hrec_m (2 * m + 2),
          show 2 * m + 2 = 2 * m + 1 + 1 by omega, hrec_m (2 * m + 1),
          show m + 1 + 1 = m + 2 from rfl, hrec_m (m + 1)]
        calc
          M (2 * m + 1) * weightQuot M (2 * m + 1 + 1) * weightQuot (M) (2 * m + 2 + 1)
              ≤ (H ^ (2 * m) * M m * M (m + 1)) * (H * weightQuot M (m + 1)) *
                  (H * weightQuot M (m + 2)) :=
                mul_le_mul (mul_le_mul ih hq1 (hW.weightQuot_pos _).le hih_nn) hq2
                  (hW.weightQuot_pos _).le (mul_nonneg hih_nn hq1_nn)
          _ = H ^ (2 * (m + 1)) * (M m * weightQuot M (m + 1)) *
                (M (m + 1) * weightQuot M (m + 2)) := by
                rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ, pow_succ]; ring
          _ = H ^ (2 * (m + 1)) * M (m + 1) * (M (m + 1) * weightQuot M (m + 2)) := by
                rw [← hrec_m m]
    rw [hasSeqModerateGrowth_iff]
    refine ⟨H, hH1, ?_⟩
    suffices hsymm : ∀ j k : ℕ, j ≤ k → M (j + k) ≤ H ^ (j + k + 1) * M j * M k by
      intro j k
      rcases le_total j k with hjk | hkj
      · exact hsymm j k hjk
      · simpa [add_comm, mul_assoc, mul_comm (M k)] using hsymm k j hkj
    intro j k hjk
    rcases Nat.even_or_odd' (j + k) with ⟨m, hm | hm⟩
    · have hbal := mul_le_mul_of_balanced hW (m - j) m m (by omega) le_rfl
      rw [show m - (m - j) = j by omega, show m + (m - j) = k by omega] at hbal
      calc
        M (j + k) ≤ H ^ (2 * m) * (M m * M m) := by rw [hm]; simpa [sq] using heven m
        _ ≤ H ^ (j + k + 1) * (M j * M k) :=
            mul_le_mul (pow_le_pow_right₀ hH1 (by omega)) hbal
              (mul_nonneg (hM.pos m).le (hM.pos m).le) (pow_nonneg hH0.le _)
        _ = H ^ (j + k + 1) * M j * M k := by ring
    · have hbal := mul_le_mul_of_balanced hW (m - j) m (m + 1) (by omega) (by omega)
      rw [show m - (m - j) = j by omega, show m + 1 + (m - j) = k by omega] at hbal
      calc
        M (j + k) ≤ H ^ (2 * m) * (M m * M (m + 1)) := by rw [hm]; simpa [mul_assoc] using hodd m
        _ ≤ H ^ (j + k + 1) * (M j * M k) :=
            mul_le_mul (pow_le_pow_right₀ hH1 (by omega)) hbal
              (mul_nonneg (hM.pos m).le (hM.pos (m + 1)).le) (pow_nonneg hH0.le _)
        _ = H ^ (j + k + 1) * M j * M k := by ring

/-- For `M ∈ ℒ𝒞`, moderate growth `(mg)` holds if and only if `μ_k / (M_k) ^ (1 / k)` is bounded
for all `k ≥ 1`. -/
theorem IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_div_rpow (hM : IsLCWeightSeq M) :
    HasSeqModerateGrowth M ↔ ∃ H > 0, ∀ k ≥ 1, weightQuot M k ≤ H * (M k) ^ (1 / (k : ℝ)) := by
  have hW := hM.isWeightSeq
  constructor
  · intro hmg
    obtain ⟨C, hC1, hC⟩ := (hasModerateGrowth_iff _).mp
      ((hasSeqModerateGrowth_iff_hasModerateGrowth hM.zero_eq hM.pos).mp hmg)
    have hC0 : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨C ^ 2, by positivity, fun k hk ↦ ?_⟩
    have hprod_lb : (weightQuot M k) ^ k ≤ M (2 * k) / M k := by
      rw [div_eq_prod_weightQuot hW (by omega : k ≤ 2 * k)]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ (hW.weightQuot_pos _).le) fun i hi ↦
        hW.weightQuot_mono hk (by simp at hi; omega)).trans' ?_
      rw [Finset.prod_const, Nat.card_Icc, show 2 * k + 1 - (k + 1) = k by omega]
    have h2k : M (2 * k) / M k ≤ (C ^ 2) ^ k * M k := by
      rw [div_le_iff₀ (hW.pos k), ← pow_mul]
      have hstep := hC k k; rw [← two_mul] at hstep; linarith
    have hr := Real.rpow_le_rpow (pow_nonneg (hW.weightQuot_pos k).le k) (hprod_lb.trans h2k)
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rwa [pow_rpow_one_div (hW.weightQuot_pos k).le hk,
      Real.mul_rpow (by positivity) (hW.pos k).le, pow_rpow_one_div (by positivity) hk] at hr
  · rintro ⟨H₀, _, hbd₀⟩
    rw [hM.hasSeqModerateGrowth_iff_bdd_quot_two]
    let H := max H₀ 1
    have hH1 : 1 ≤ H := le_max_right _ _
    have hHpos : 0 < H := zero_lt_one.trans_le hH1
    have hbd : ∀ k ≥ 1, weightQuot M k ≤ H * (M k) ^ (1 / (k : ℝ)) := fun k hk ↦
      (hbd₀ k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (hM.pos k).le _))
    refine ⟨H ^ 2, by positivity, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · nlinarith [one_le_pow₀ hH1 (n := 2), hW.weightQuot_pos 0]
    · let a : ℕ → ℝ := fun i ↦ Real.log (M i) / (i : ℝ)
      have hstep : ∀ i ≥ 2, a i - a (i - 1) ≤ Real.log H / ((i - 1 : ℕ) : ℝ) := fun i hi ↦ by
        have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
        have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ i)
        have hlog := Real.log_le_log (hW.weightQuot_pos i) (hbd i (by omega))
        rw [weightQuot_def, Real.log_div (hM.pos i).ne' (hM.pos (i - 1)).ne',
          Real.log_mul hHpos.ne' (Real.rpow_pos_of_pos (hM.pos i) _).ne',
          Real.log_rpow (hM.pos i)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hi_pos.le
        rw [mul_add, ← mul_assoc, mul_one_div_cancel hi_pos.ne', one_mul] at hmul
        have hdiff : a i - a (i - 1) =
            (((i - 1 : ℕ) : ℝ) * Real.log (M i) - (i : ℝ) * Real.log (M (i - 1))) /
              ((i : ℝ) * ((i - 1 : ℕ) : ℝ)) := by
          dsimp only [a]; field_simp [hi_pos.ne', hi1_pos.ne']
        rw [hdiff, div_le_iff₀ (mul_pos hi_pos hi1_pos)]
        calc
          ((i - 1 : ℕ) : ℝ) * Real.log (M i) - (i : ℝ) * Real.log (M (i - 1))
              ≤ (i : ℝ) * Real.log H := by rw [hcast]; linarith
          _ = Real.log H / ((i - 1 : ℕ) : ℝ) * ((i : ℝ) * ((i - 1 : ℕ) : ℝ)) := by
              field_simp [hi1_pos.ne']
      have htel : a (2 * k) - a k ≤ Real.log H := by
        have hsum_eq := Finset.sum_range_sub (fun j ↦ a (k + j)) k
        rw [Nat.add_zero, ← two_mul] at hsum_eq; rw [← hsum_eq]
        calc
          ∑ j ∈ Finset.range k, (a (k + (j + 1)) - a (k + j))
              ≤ ∑ j ∈ Finset.range k, Real.log H / ((k + j : ℕ) : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ by
                  simpa [Nat.add_assoc] using hstep (k + j + 1) (by omega)
          _ ≤ ∑ _j ∈ Finset.range k, Real.log H / (k : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (Real.log_nonneg hH1)
                  (Nat.cast_pos.mpr hk) (by exact_mod_cast Nat.le_add_right k j)
          _ = Real.log H := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
      have hrpow_2k : (M (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) ≤ H * (M k) ^ (1 / (k : ℝ)) := by
        refine (Real.log_le_log_iff (Real.rpow_pos_of_pos (hM.pos (2 * k)) _)
          (mul_pos hHpos (Real.rpow_pos_of_pos (hM.pos k) _))).mp ?_
        rw [Real.log_rpow (hM.pos (2 * k)),
          Real.log_mul hHpos.ne' (Real.rpow_pos_of_pos (hM.pos k) _).ne',
          Real.log_rpow (hM.pos k)]
        dsimp only [a] at htel
        linarith [one_div_mul_eq_div ((2 * k : ℕ) : ℝ) (Real.log (M (2 * k))),
          one_div_mul_eq_div (k : ℝ) (Real.log (M k))]
      calc
        weightQuot M (2 * k) ≤ H * (M (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) := hbd (2 * k) (by omega)
        _ ≤ H * (H * (M k) ^ (1 / (k : ℝ))) := mul_le_mul_of_nonneg_left hrpow_2k hHpos.le
        _ ≤ H ^ 2 * weightQuot M k := by
            nlinarith [mul_le_mul_of_nonneg_left (hM.rpow_div_le_weightQuot hk) (sq_nonneg H)]

end ModerateGrowth

/-! ### Characterizations of `(ω_1)` via root ratios and `(β_3)` -/

section Omega1Criteria

private lemma one_lt_liminf_ofReal_iff {f : ℕ → ℝ} :
    (1 : ENNReal) < Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (f j)) atTop ↔
      ∃ c : ℝ, 1 < c ∧ ∃ J₀ ≥ 1, ∀ j ≥ J₀, c ≤ f j := by
  rw [Filter.liminf_eq, lt_sSup_iff]
  constructor
  · rintro ⟨a, ha_ev, ha1⟩
    obtain ⟨J₀', hJ₀'⟩ := eventually_atTop.mp ha_ev
    let b : ENNReal := min a 2
    have hb1 : 1 < b := lt_min ha1 (by norm_num)
    have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right a 2)
    have hb_pos : 0 < ENNReal.ofReal b.toReal := by
      rw [ENNReal.ofReal_toReal hb_top]; exact zero_lt_one.trans hb1
    refine ⟨b.toReal, ?_, max J₀' 1, le_max_right _ _, fun j hj ↦ ?_⟩
    · rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (zero_lt_one.trans hb1).ne' hb_top),
        ENNReal.ofReal_one, ENNReal.ofReal_toReal hb_top]
      exact hb1
    · have hle : ENNReal.ofReal b.toReal ≤ ENNReal.ofReal (f j) := by
        rw [ENNReal.ofReal_toReal hb_top]
        exact (min_le_left a 2).trans (hJ₀' j ((le_max_left J₀' 1).trans hj))
      have hfj_pos : 0 < f j := by
        by_contra hnp; push Not at hnp
        rw [ENNReal.ofReal_of_nonpos hnp] at hle
        exact not_lt_of_ge hle hb_pos
      exact (ENNReal.ofReal_le_ofReal_iff hfj_pos.le).mp hle
  · rintro ⟨c, hc1, J₀, _, hJ₀⟩
    exact ⟨ENNReal.ofReal c,
      eventually_atTop.mpr ⟨J₀, fun j hj ↦ ENNReal.ofReal_le_ofReal (hJ₀ j hj)⟩,
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc1⟩

private lemma exists_nat_linear_bound_of_isBigO {f g : ℝ → ℝ} (hf : IsWeightFun f)
    (hg : IsWeightFun g) {s : ℝ} (hs : 1 ≤ s) (hO : (fun t ↦ f (s * t)) =O[atTop] g) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ A ≥ 0, ∀ t ≥ 1, f (s * t) ≤ (L : ℝ) * g t + A := by
  obtain ⟨C₀, hC₀_ev⟩ := hO.bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC₀_ev
  let T₁ := max T₀ 1
  obtain ⟨L, hL_max⟩ := exists_nat_ge (max 1 C₀)
  have hL1 : 1 ≤ L := by exact_mod_cast (le_max_left 1 C₀).trans hL_max
  have hC₀L : C₀ ≤ (L : ℝ) := (le_max_right 1 C₀).trans hL_max
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  refine ⟨L, hL1, f (s * T₁), hf.nonneg (mul_nonneg hs0 (zero_le_one.trans (le_max_right _ _))),
    fun t ht ↦ ?_⟩
  by_cases htT : t ≤ T₁
  · have hle := hf.le_of_le (mul_nonneg hs0 (zero_le_one.trans ht))
      (mul_le_mul_of_nonneg_left htT hs0)
    linarith [mul_nonneg (Nat.cast_nonneg L) (hg.nonneg (zero_le_one.trans ht))]
  · push Not at htT
    have hb := hT₀ t ((le_max_left T₀ 1).trans htT.le)
    rw [Real.norm_of_nonneg (hf.nonneg (mul_nonneg hs0 (zero_le_one.trans ht))),
      Real.norm_of_nonneg (hg.nonneg (zero_le_one.trans ht))] at hb
    linarith [mul_le_mul_of_nonneg_right hC₀L (hg.nonneg (zero_le_one.trans ht)),
      hf.nonneg (mul_nonneg hs0 (zero_le_one.trans (le_max_right T₀ 1)))]

private lemma hasOmega1_of_isBigO_mul {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s : ℝ} (hs : 1 < s)
    (h : (fun t ↦ ω (s * t)) =O[atTop] ω) : HasOmega1 ω := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hiter : ∀ m : ℕ, (fun t ↦ ω (s ^ m * t)) =O[atTop] ω := fun m ↦ by
    induction m with
    | zero => simpa only [pow_zero, one_mul] using isBigO_refl ω atTop
    | succ m ih =>
      simpa only [Function.comp_def, id_eq, pow_succ', mul_assoc] using
        (h.comp_tendsto (tendsto_id.const_mul_atTop (pow_pos hs_pos m))).trans ih
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually_ge_atTop 2).exists
  rw [hasOmega1_iff]
  refine (IsBigO.of_bound 1 ?_).trans (hiter m)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [one_mul, Real.norm_of_nonneg (hω.nonneg (by positivity)),
    Real.norm_of_nonneg (hω.nonneg (mul_nonneg (pow_nonneg hs_pos.le m) ht))]
  exact hω.le_of_le (by positivity) (mul_le_mul_of_nonneg_right hm ht)

private lemma isBigO_mul_assocWeightFun_of_bound {M : ℕ → ℝ} (hM : IsLCWeightSeq M) {s A B C : ℝ}
    (hs : 0 ≤ s)
    (hbound : ∀ t ≥ 1, assocWeightFun M (s * t) ≤ A * assocWeightFun M t + B * Real.log t + C) :
    (fun t ↦ assocWeightFun M (s * t)) =O[atTop] assocWeightFun M := by
  have hω := hM.isWeightFun_assocWeightFun
  have hlog : ∀ᶠ t in atTop, |B| * Real.log t ≤ assocWeightFun M t := by
    rcases eq_or_ne B 0 with rfl | hB
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simpa using hω.nonneg ht
    · have hB_pos : 0 < |B| := abs_pos.mpr hB
      filter_upwards [(Asymptotics.isLittleO_iff.mp
        (hasOmega3_iff _ |>.mp hM.hasOmega3_assocWeightFun) (inv_pos.mpr hB_pos)),
        eventually_ge_atTop (1 : ℝ)] with t ht ht1
      rw [Real.norm_of_nonneg (Real.log_nonneg ht1),
        Real.norm_of_nonneg (hω.nonneg (zero_le_one.trans ht1))] at ht
      have := mul_le_mul_of_nonneg_left ht hB_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at this
  refine IsBigO.of_bound (|A| + 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog, hω.tendsto_atTop.eventually_ge_atTop C]
    with t ht1 hlt hct
  have hωt : 0 ≤ assocWeightFun M t := hω.nonneg (zero_le_one.trans ht1)
  rw [Real.norm_of_nonneg (hω.nonneg (mul_nonneg hs (zero_le_one.trans ht1))),
    Real.norm_of_nonneg hωt]
  linarith [hbound t ht1, mul_le_mul_of_nonneg_right (le_abs_self A) hωt,
    mul_le_mul_of_nonneg_right (le_abs_self B) (Real.log_nonneg ht1)]

/-- For `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω_1)` if and only if there exists `L ≥ 1` with
`liminf_{j → +∞} (M_{L j})^{1 / (L j)} / (M_j)^{1 / j} > 1`. -/
theorem IsLCWeightSeq.hasOmega1_assocWeightFun_iff_exists_liminf_rpow_gt_one {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) :
    HasOmega1 (assocWeightFun M) ↔
      ∃ L : ℕ, 1 ≤ L ∧
        (1 : ENNReal) <
          Filter.liminf
            (fun j : ℕ ↦ ENNReal.ofReal ((M (L * j)) ^ (1 / ((L * j : ℕ) : ℝ)) /
              (M j) ^ (1 / (j : ℝ)))) atTop := by
  have hW := hM.isWeightSeq
  have hω := hM.isWeightFun_assocWeightFun
  constructor
  · intro h1
    obtain ⟨L, hL1, A, hA_nn, hlin⟩ :=
      exists_nat_linear_bound_of_isBigO hω hω one_le_two (hasOmega1_iff _ |>.mp h1)
    obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (max 1 (4 * A))
    refine ⟨L, hL1, one_lt_liminf_ofReal_iff.mpr
      ⟨3 / 2, by norm_num, max J₀ 1, le_max_right _ _, fun j hj ↦ ?_⟩⟩
    have hj1 : 1 ≤ j := (le_max_right J₀ 1).trans hj
    have hLj1 : 1 ≤ L * j := Nat.mul_pos hL1 hj1
    have hLj_pos : (0 : ℝ) < ((L * j : ℕ) : ℝ) := Nat.cast_pos.mpr hLj1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    set t := weightQuot M j
    have ht1 : 1 ≤ t := hW.one_le_weightQuot j
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hsub : Real.log ((2 * t) ^ (L * j) / M (L * j)) + (-A) ≤
        (L : ℝ) * Real.log (t ^ j / M j) := by
      have h := (assocWeightFun_le_of_pos hM (by positivity) (L * j)).trans (hlin t ht1)
      rw [assocWeightFun_weightQuot hM hj1] at h; linarith
    have hexp := Real.exp_le_exp.mpr hsub
    rw [Real.exp_add, Real.exp_log (div_pos (pow_pos (by positivity) _) (hM.pos _)),
      Real.exp_nat_mul, Real.exp_log (div_pos (pow_pos ht_pos j) (hM.pos j)),
      div_pow, ← pow_mul', mul_pow 2 t] at hexp
    have hM_ratio : 2 ^ (L * j) * Real.exp (-A) ≤ M (L * j) / (M j) ^ L := by
      rw [le_div_iff₀ (pow_pos (hM.pos j) L)]
      have hmul : t ^ (L * j) * (2 ^ (L * j) * Real.exp (-A) * (M j) ^ L) ≤
          t ^ (L * j) * M (L * j) := by
        have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos (hM.pos j) L)).mp hexp)
          (hM.pos (L * j)).le
        calc
          t ^ (L * j) * (2 ^ (L * j) * Real.exp (-A) * (M j) ^ L)
              = (2 ^ (L * j) * t ^ (L * j) / M (L * j) * Real.exp (-A) * (M j) ^ L) *
                  M (L * j) := by field_simp [(hM.pos (L * j)).ne']
          _ ≤ t ^ (L * j) * M (L * j) := h1
      exact le_of_mul_le_mul_left hmul (pow_pos ht_pos (L * j))
    have hr := Real.rpow_le_rpow (by positivity) hM_ratio (one_div_nonneg.mpr hLj_pos.le)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, pow_rpow_one_div zero_le_two hLj1,
      ← Real.exp_mul, Real.div_rpow (hM.pos _).le (pow_nonneg (hM.pos j).le L),
      ← Real.rpow_natCast (M j), ← Real.rpow_mul (hM.pos j).le,
      show (L : ℝ) * (1 / ((L * j : ℕ) : ℝ)) = 1 / (j : ℝ) by
        have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hL0, hj_pos.ne']] at hr
    have hA_small : A / ((L * j : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hLj_pos]
      have h4A : 4 * A ≤ (j : ℝ) :=
        ((le_max_right 1 (4 * A)).trans hJ₀).trans (Nat.cast_le.mpr ((le_max_left J₀ 1).trans hj))
      have hjLj : (j : ℝ) ≤ ((L * j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left j hL1
      linarith
    have hexp_lb : 3 / 4 ≤ Real.exp (-A * (1 / ((L * j : ℕ) : ℝ))) := by
      have := Real.add_one_le_exp (-A * (1 / ((L * j : ℕ) : ℝ)))
      linarith [show -A * (1 / ((L * j : ℕ) : ℝ)) = -(A / ((L * j : ℕ) : ℝ)) by ring]
    linarith
  · rintro ⟨L, hL1, hlim⟩
    obtain ⟨c, hc1, J₀, hJ₀1, hJ₀⟩ := one_lt_liminf_ofReal_iff.mp hlim
    have hc_pos : 0 < c := zero_lt_one.trans hc1
    have hM_lb : ∀ j ≥ J₀, c ^ (L * j) * (M j) ^ L ≤ M (L * j) := fun j hj ↦ by
      have hj1 : 1 ≤ j := hJ₀1.trans hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hr := Real.rpow_le_rpow hc_pos.le (hJ₀ j hj) (Nat.cast_nonneg (L * j))
      rw [Real.rpow_natCast, Real.div_rpow (Real.rpow_nonneg (hM.pos _).le _)
        (Real.rpow_nonneg (hM.pos j).le _),
        rpow_one_div_rpow (hM.pos _).le (Nat.mul_pos hL1 hj1),
        ← Real.rpow_mul (hM.pos j).le,
        show 1 / (j : ℝ) * ((L * j : ℕ) : ℝ) = (L : ℝ) by push_cast; field_simp [hj_pos.ne'],
        Real.rpow_natCast, le_div_iff₀ (pow_pos (hM.pos j) L)] at hr
      exact hr
    set s := Real.sqrt c
    have hs1 : 1 < s := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc1
    have hs_pos : 0 < s := zero_lt_one.trans hs1
    refine hasOmega1_of_isBigO_mul hω hs1 <|
      isBigO_mul_assocWeightFun_of_bound hM hs_pos.le
        (A := (L : ℝ)) (B := ((L * J₀ : ℕ) : ℝ)) (C := ((L * J₀ : ℕ) : ℝ) * Real.log s) ?_
    intro t ht1
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hst1 : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs1.le ht1
    rw [assocWeightFun_eq_assocWeight hM.zero_eq (by positivity), assocWeight_def]
    refine ciSup_le fun k ↦ ?_
    by_cases hk : L * J₀ ≤ k
    · let j := k / L
      have hjJ₀ : J₀ ≤ j := (Nat.le_div_iff_mul_le hL1).mpr (by rwa [mul_comm])
      have hj1 : 1 ≤ j := hJ₀1.trans hjJ₀
      have hMj_pos : 0 < M j := hM.pos j
      have hk_le1 : k ≤ L * j + L := by
        have hdiv := Nat.div_add_mod k L
        have hmod := Nat.mod_lt k (by omega : 0 < L)
        dsimp only [j]; omega
      have hk_le2 : k ≤ 2 * (L * j) := by
        have : L ≤ L * j := Nat.le_mul_of_pos_right L hj1; omega
      have hs_pow : s ^ k ≤ c ^ (L * j) :=
        (pow_le_pow_right₀ hs1.le hk_le2).trans_eq
          (by rw [pow_mul s 2 (L * j), Real.sq_sqrt hc_pos.le])
      have ht_pow : t ^ k ≤ (t ^ j) ^ L * t ^ L :=
        (pow_le_pow_right₀ ht1 hk_le1).trans_eq (by rw [pow_add, mul_comm L j, pow_mul])
      have hMk : c ^ (L * j) * (M j) ^ L ≤ M k :=
        (hM_lb j hjJ₀).trans (hW.monotone (Nat.mul_div_le k L))
      have hquot_le : (s * t) ^ k / M k ≤ (t ^ j / M j) ^ L * t ^ L := by
        rw [mul_pow, div_le_iff₀ (hM.pos k)]
        calc
          s ^ k * t ^ k ≤ c ^ (L * j) * ((t ^ j) ^ L * t ^ L) :=
            mul_le_mul hs_pow ht_pow (pow_nonneg ht_pos.le k) (pow_nonneg hc_pos.le _)
          _ = ((t ^ j / M j) ^ L * t ^ L) * (c ^ (L * j) * (M j) ^ L) := by
            rw [div_pow]; field_simp [(pow_pos hMj_pos L).ne']
          _ ≤ ((t ^ j / M j) ^ L * t ^ L) * M k :=
            mul_le_mul_of_nonneg_left hMk (by positivity)
      have hlog := Real.log_le_log (div_pos (pow_pos (by positivity) k) (hM.pos k)) hquot_le
      rw [Real.log_mul (pow_pos (div_pos (pow_pos ht_pos j) hMj_pos) L).ne'
        (pow_pos ht_pos L).ne', Real.log_pow, Real.log_pow] at hlog
      have hLLJ : (L : ℝ) * Real.log t ≤ ((L * J₀ : ℕ) : ℝ) * Real.log t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_right L hJ₀1)
          (Real.log_nonneg ht1)
      linarith [mul_le_mul_of_nonneg_left (assocWeightFun_le_of_pos hM ht_pos j)
        (Nat.cast_nonneg L), mul_nonneg (Nat.cast_nonneg (L * J₀)) (Real.log_nonneg hs1.le)]
    · push Not at hk
      have hle1 : (s * t) ^ k / M k ≤ (s * t) ^ (L * J₀) :=
        (div_le_self (by positivity) (hW.one_le k)).trans (pow_le_pow_right₀ hst1 hk.le)
      have hlog := Real.log_le_log (div_pos (pow_pos (by positivity) k) (hM.pos k)) hle1
      rw [Real.log_pow, Real.log_mul hs_pos.ne' ht_pos.ne', mul_add] at hlog
      linarith [mul_nonneg (Nat.cast_nonneg L) (hω.nonneg ht_pos.le)]

/-- For `M ∈ ℒ𝒞`, condition `(β_3)` implies `(ω_1)` for `ω_M` without assuming `(mg)`. -/
theorem IsLCWeightSeq.hasOmega1_assocWeightFun_of_hasBeta3 {M : ℕ → ℝ} (hM : IsLCWeightSeq M)
    (hβ : HasBeta3 M) : HasOmega1 (assocWeightFun M) := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  obtain ⟨Q, hQ2, hlim⟩ := (hasBeta3_iff M).mp hβ
  obtain ⟨c, hc1, J₀, hJ₀1, hJ₀⟩ := one_lt_liminf_ofReal_iff.mp hlim
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hQ_pos : 0 < Q := by omega
  have hquot_lb : ∀ j ≥ J₀, c * weightQuot M j ≤ weightQuot M (Q * j) := fun j hj ↦
    (le_div_iff₀ (hW.weightQuot_pos j)).mp (hJ₀ j hj)
  refine hasOmega1_of_isBigO_mul hM.isWeightFun_assocWeightFun hc1 <|
    isBigO_mul_assocWeightFun_of_bound hM hc_pos.le
      (A := (Q : ℝ)) (B := ((Q * J₀ : ℕ) : ℝ)) (C := ((Q * J₀ : ℕ) : ℝ) * Real.log c) ?_
  intro t ht1
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
  rw [assocWeightFun_eq_assocWeight hM.zero_eq hct_pos.le,
    hW.assocWeight_eq_sum_quotCount hprop hct_pos]
  let S := Finset.Icc 1 (quotCount M (c * t))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ Q * J₀ ≤ k)]
  have hhead : ∑ k ∈ S.filter (fun k ↦ ¬ Q * J₀ ≤ k), Real.log (c * t / weightQuot M k) ≤
      ((Q * J₀ : ℕ) : ℝ) * Real.log t + ((Q * J₀ : ℕ) : ℝ) * Real.log c := by
    have hsub : S.filter (fun k ↦ ¬ Q * J₀ ≤ k) ⊆ Finset.Icc 1 (Q * J₀) := fun k hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    calc
      ∑ k ∈ S.filter (fun k ↦ ¬ Q * J₀ ≤ k), Real.log (c * t / weightQuot M k)
          ≤ ∑ _k ∈ S.filter (fun k ↦ ¬ Q * J₀ ≤ k), Real.log (c * t) :=
            Finset.sum_le_sum fun k _ ↦ Real.log_le_log (div_pos hct_pos (hW.weightQuot_pos k))
              (div_le_self hct_pos.le (hW.one_le_weightQuot k))
      _ ≤ ∑ _k ∈ Finset.Icc 1 (Q * J₀), Real.log (c * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Real.log_nonneg (one_le_mul_of_one_le_of_one_le hc1.le ht1)
      _ = ((Q * J₀ : ℕ) : ℝ) * Real.log t + ((Q * J₀ : ℕ) : ℝ) * Real.log c := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              Real.log_mul hc_pos.ne' ht_pos.ne']; ring
  have htail : ∑ k ∈ S.filter (fun k ↦ Q * J₀ ≤ k), Real.log (c * t / weightQuot M k) ≤
      (Q : ℝ) * assocWeightFun M t := by
    let φ : ℕ → ℕ × ℕ := fun k ↦ (k / Q, k % Q)
    have hφ_inj : ∀ k₁ ∈ S.filter (fun k ↦ Q * J₀ ≤ k), ∀ k₂ ∈ S.filter (fun k ↦ Q * J₀ ≤ k),
        φ k₁ = φ k₂ → k₁ = k₂ := fun k₁ _ k₂ _ heq ↦ by
      have h1 : k₁ / Q = k₂ / Q := congr_arg Prod.fst heq
      have h2 : k₁ % Q = k₂ % Q := congr_arg Prod.snd heq
      rw [← Nat.div_add_mod k₁ Q, ← Nat.div_add_mod k₂ Q, h1, h2]
    have hmem_prod : (S.filter (fun k ↦ Q * J₀ ≤ k)).image φ ⊆
        Finset.Icc 1 (quotCount M t) ×ˢ Finset.range Q := fun p hp_mem ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp_mem
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      have hjJ₀ : J₀ ≤ k / Q := (Nat.le_div_iff_mul_le hQ_pos).mpr (by rw [mul_comm]; exact hk.2)
      have hj1 : 1 ≤ k / Q := hJ₀1.trans hjJ₀
      have hμk : weightQuot M k ≤ c * t := (hW.le_quotCount_iff hprop (c * t) hk.1.1).mp hk.1.2
      have hμj : c * weightQuot M (k / Q) ≤ c * t := (hquot_lb (k / Q) hjJ₀).trans
        ((hW.weightQuot_mono (Nat.mul_pos hQ_pos hj1) (Nat.mul_div_le k Q)).trans hμk)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hj1,
        (hW.le_quotCount_iff hprop t hj1).mpr (le_of_mul_le_mul_left hμj hc_pos)⟩,
        Finset.mem_range.mpr (Nat.mod_lt k hQ_pos)⟩
    calc
      ∑ k ∈ S.filter (fun k ↦ Q * J₀ ≤ k), Real.log (c * t / weightQuot M k)
          ≤ ∑ k ∈ S.filter (fun k ↦ Q * J₀ ≤ k), Real.log (t / weightQuot M (φ k).1) :=
            Finset.sum_le_sum fun k hk ↦ by
              simp only [S, Finset.mem_filter] at hk
              have hjJ₀ : J₀ ≤ k / Q :=
                (Nat.le_div_iff_mul_le hQ_pos).mpr (by rw [mul_comm]; exact hk.2)
              have hμ : c * weightQuot M (k / Q) ≤ weightQuot M k := (hquot_lb (k / Q) hjJ₀).trans
                (hW.weightQuot_mono (Nat.mul_pos hQ_pos (hJ₀1.trans hjJ₀)) (Nat.mul_div_le k Q))
              refine Real.log_le_log (div_pos hct_pos (hW.weightQuot_pos k)) ?_
              exact (div_le_div_of_nonneg_left hct_pos.le
                (mul_pos hc_pos (hW.weightQuot_pos (k / Q))) hμ).trans_eq
                (mul_div_mul_left t _ hc_pos.ne')
      _ = ∑ p ∈ (S.filter (fun k ↦ Q * J₀ ≤ k)).image φ, Real.log (t / weightQuot M p.1) :=
            (Finset.sum_image (f := fun p : ℕ × ℕ ↦ Real.log (t / weightQuot M p.1)) hφ_inj).symm
      _ ≤ ∑ p ∈ Finset.Icc 1 (quotCount M t) ×ˢ Finset.range Q, Real.log (t / weightQuot M p.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmem_prod fun p hp_mem _ ↦ by
              have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp_mem).1
              exact Real.log_nonneg ((one_le_div (hW.weightQuot_pos p.1)).mpr
                ((hW.le_quotCount_iff hprop t hp1.1).mp hp1.2))
      _ = (Q : ℝ) * assocWeightFun M t := by
            rw [Finset.sum_product, assocWeightFun_eq_assocWeight hM.zero_eq ht_pos.le,
              hW.assocWeight_eq_sum_quotCount hprop ht_pos, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- For `M ∈ ℒ𝒞` satisfying moderate growth `(mg)`, `(β_3)` is equivalent to `(ω_1)` for `ω_M`. -/
theorem IsLCWeightSeq.hasBeta3_iff_hasOmega1_assocWeightFun {M : ℕ → ℝ} (hM : IsLCWeightSeq M)
    (hmg : HasSeqModerateGrowth M) :
    HasBeta3 M ↔ HasOmega1 (assocWeightFun M) := by
  refine ⟨hM.hasOmega1_assocWeightFun_of_hasBeta3, fun h1 ↦ ?_⟩
  obtain ⟨L, _, hlim⟩ := hM.hasOmega1_assocWeightFun_iff_exists_liminf_rpow_gt_one.mp h1
  obtain ⟨c, hc1, J₀, hJ₀1, hJ₀⟩ := one_lt_liminf_ofReal_iff.mp hlim
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hstep : ∀ j ≥ J₀, c * (M j) ^ (1 / (j : ℝ)) ≤ (M (L * j)) ^ (1 / ((L * j : ℕ) : ℝ)) :=
    fun j hj ↦ (le_div_iff₀ (Real.rpow_pos_of_pos (hM.pos j) _)).mp (hJ₀ j hj)
  have hL2 : 2 ≤ L := by
    by_contra hlt
    rcases (by omega : L = 0 ∨ L = 1) with rfl | rfl
    · have hbad := hstep J₀ le_rfl
      simp [hM.zero_eq] at hbad
      nlinarith [Real.rpow_pos_of_pos (hM.pos J₀) (1 / (J₀ : ℝ))]
    · have hbad := hstep J₀ le_rfl
      rw [one_mul] at hbad
      nlinarith [Real.rpow_pos_of_pos (hM.pos J₀) (1 / (J₀ : ℝ))]
  have hiter : ∀ m : ℕ, ∀ j ≥ J₀,
      c ^ m * (M j) ^ (1 / (j : ℝ)) ≤ (M (L ^ m * j)) ^ (1 / ((L ^ m * j : ℕ) : ℝ)) := fun m ↦ by
    induction m with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hj
      calc
        c ^ (m + 1) * (M j) ^ (1 / (j : ℝ))
            ≤ c * (M (L ^ m * j)) ^ (1 / ((L ^ m * j : ℕ) : ℝ)) := by
              rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih j hj) hc_pos.le
        _ ≤ (M (L ^ (m + 1) * j)) ^ (1 / ((L ^ (m + 1) * j : ℕ) : ℝ)) := by
              rw [pow_succ', mul_assoc]
              exact hstep _ (hj.trans (Nat.le_mul_of_pos_left j (Nat.pow_pos (by omega))))
  obtain ⟨H, _, hH⟩ := hM.hasSeqModerateGrowth_iff_bdd_quot_div_rpow.mp hmg
  obtain ⟨m₀, hm₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hc1).eventually_ge_atTop (2 * H)).exists
  let m := max m₀ 1
  have hcm : 2 * H ≤ c ^ m := hm₀.trans (pow_le_pow_right₀ hc1.le (le_max_left _ _))
  let Q := L ^ m
  have hQ2 : 2 ≤ Q := hL2.trans (Nat.le_self_pow (by have : 1 ≤ m := le_max_right _ _; omega) L)
  rw [hasBeta3_iff]
  refine ⟨Q, hQ2, one_lt_liminf_ofReal_iff.mpr ⟨2, one_lt_two, J₀, hJ₀1, fun j hj ↦ ?_⟩⟩
  have hj1 : 1 ≤ j := hJ₀1.trans hj
  rw [le_div_iff₀ (hM.isWeightSeq.weightQuot_pos j)]
  calc
    2 * weightQuot M j ≤ (2 * H) * (M j) ^ (1 / (j : ℝ)) := by
      linarith [hH j hj1]
    _ ≤ c ^ m * (M j) ^ (1 / (j : ℝ)) :=
      mul_le_mul_of_nonneg_right hcm (Real.rpow_nonneg (hM.pos j).le _)
    _ ≤ weightQuot M (Q * j) :=
      (hiter m j hj).trans (hM.rpow_div_le_weightQuot (Nat.mul_pos (by omega) hj1))

end Omega1Criteria

/-! ### Komatsu's non-quasianalyticity theorem -/

section NonQuasianalyticity

private lemma lintegral_max_log_div_sq {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ t in Set.Ici 1, ENNReal.ofReal (max 0 (Real.log (t / a)) / t ^ 2) =
      ENNReal.ofReal (1 / a) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hsplit : Set.Ici (1 : ℝ) = Set.Icc 1 a ∪ Set.Ioi a := by
    ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
    exact ⟨fun h ↦ (le_or_gt t a).imp_left (⟨h, ·⟩),
      fun h ↦ h.elim And.left fun hlt ↦ (ha.trans_lt hlt).le⟩
  rw [hsplit, lintegral_union measurableSet_Ioi
    (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Icc 1 a) (h2 : _ ∈ Set.Ioi a) ↦
      not_lt_of_ge h1.2 h2)]
  have hzero : ∫⁻ t in Set.Icc 1 a, ENNReal.ofReal (max 0 (Real.log (t / a)) / t ^ 2) = 0 :=
    setLIntegral_eq_zero measurableSet_Icc fun t ht ↦ by
      have hnp : Real.log (t / a) ≤ 0 := Real.log_nonpos
        (div_nonneg (zero_lt_one.trans_le ht.1).le ha_pos.le) ((div_le_one ha_pos).mpr ht.2)
      simp [max_eq_left hnp]
  rw [hzero, zero_add]
  let g : ℝ → ℝ := fun t ↦ (Real.log a - 1 - Real.log t) / t
  let g' : ℝ → ℝ := fun t ↦ Real.log (t / a) / t ^ 2
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := ha_pos.trans_le ht
    have hnum := (Real.hasDerivAt_log ht_pos.ne').const_sub (Real.log a - 1)
    refine (hnum.div (hasDerivAt_id t) ht_pos.ne').congr_deriv ?_
    dsimp only [g', id_eq]
    rw [Real.log_div ht_pos.ne' ha_pos.ne']
    field_simp [ht_pos.ne']; ring
  have hg'_nn : ∀ t ∈ Set.Ioi a, 0 ≤ g' t := fun t ht ↦
    div_nonneg (Real.log_nonneg ((one_le_div ha_pos).mpr ht.out.le)) (sq_nonneg t)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hconst_div : Tendsto (fun t : ℝ ↦ (Real.log a - 1) * t⁻¹) atTop
        (𝓝 ((Real.log a - 1) * 0)) := tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hconst_div
    have hsub := hconst_div.sub hlog_div
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [g]; field_simp [ht.ne']
  have hint : IntegrableOn g' (Set.Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nn htend
  have hcongr : ∫⁻ t in Set.Ioi a, ENNReal.ofReal (max 0 (Real.log (t / a)) / t ^ 2) =
      ∫⁻ t in Set.Ioi a, ENNReal.ofReal (g' t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [g', max_eq_right (Real.log_nonneg ((one_le_div ha_pos).mpr ht.out.le))]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg'_nn)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nn htend]
  congr 1; dsimp [g]; ring

/-- For `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω_nq)` if and only if `M` satisfies `(nq)`, i.e.
`∑_{j ≥ 0} 1 / μ_{j + 1} < +∞`. -/
theorem IsLCWeightSeq.isNonQuasianalyticWeightFun_assocWeightFun_iff {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) :
    IsNonQuasianalyticWeightFun (assocWeightFun M) ↔ IsNonQuasianalyticSeq M := by
  have hW := hM.isWeightSeq
  rw [isNonQuasianalyticWeightFun_iff, isNonQuasianalyticSeq_iff]
  let F : ℝ → ℝ := fun t ↦ assocWeightFun M t / t ^ 2
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ici 1)) :=
    ((hM.continuousOn_assocWeightFun.mono (Set.Ici_subset_Ici.mpr zero_le_one)).div
      (continuousOn_pow 2) fun _ ht ↦ pow_ne_zero 2 (zero_lt_one.trans_le ht).ne'
      ).aestronglyMeasurable measurableSet_Ici
  have hF_ae : 0 ≤ᵐ[volume.restrict (Set.Ici 1)] F :=
    (ae_restrict_iff' measurableSet_Ici).mpr <| Eventually.of_forall fun t ht ↦
      div_nonneg (hM.isWeightFun_assocWeightFun.nonneg (zero_le_one.trans ht)) (sq_nonneg t)
  rw [IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal hF_ae, and_iff_right hF_meas]
  let u : ℕ → ℝ → ENNReal := fun j t ↦
    ENNReal.ofReal (max 0 (Real.log (t / weightQuot M (j + 1))) / t ^ 2)
  have hu_meas : ∀ j : ℕ, Measurable (u j) := fun _ ↦
    ENNReal.measurable_ofReal.comp <|
      (measurable_const.max (Real.measurable_log.comp (measurable_id.div_const _))).div
        (measurable_id.pow_const 2)
  have hpt : ∀ t ∈ Set.Ici (1 : ℝ), ENNReal.ofReal (F t) = ∑' j : ℕ, u j t := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hF_sum : F t = ∑ j ∈ Finset.range (quotCount M t),
        max 0 (Real.log (t / weightQuot M (j + 1))) / t ^ 2 := by
      dsimp only [F]; rw [assocWeightFun_eq_sum_max_of_le hM ht_pos le_rfl, Finset.sum_div]
    rw [hF_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (le_max_left _ _) (sq_nonneg t)]
    refine (tsum_eq_sum fun j hj ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hj
    have hgt : t < weightQuot M (j + 1) := by
      by_contra hle; push Not at hle
      have := (hW.le_quotCount_iff hM.isProperWeight t (Nat.succ_pos j)).mpr hle; omega
    have hnp : Real.log (t / weightQuot M (j + 1)) ≤ 0 :=
      Real.log_nonpos (div_nonneg ht_pos.le (hW.weightQuot_pos (j + 1)).le)
        ((div_le_one (hW.weightQuot_pos (j + 1))).mpr hgt.le)
    change ENNReal.ofReal (max 0 (Real.log (t / weightQuot M (j + 1))) / t ^ 2) = 0
    rw [max_eq_left hnp, zero_div, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici hpt,
    lintegral_tsum fun j ↦ (hu_meas j).aemeasurable,
    tsum_congr fun j ↦ lintegral_max_log_div_sq (hW.one_le_weightQuot (j + 1))]
  refine ⟨fun hlt ↦ ?_, Summable.tsum_ofReal_lt_top⟩
  have hcoe : (fun j : ℕ ↦ ((1 / weightQuot M (j + 1)).toNNReal : ENNReal)) =
      fun j : ℕ ↦ ENNReal.ofReal (1 / weightQuot M (j + 1)) := rfl
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (hcoe.symm ▸ hlt.ne))
    ).congr fun j ↦ Real.coe_toNNReal _ (div_nonneg zero_le_one (hW.weightQuot_pos (j + 1)).le)

end NonQuasianalyticity

/-! ### Associated-weight dominance and sequence non-equivalence bridges -/

section DominanceBridges

/-- If `M, N ∈ ℒ𝒞` satisfy `ω_N ≼ ω_M` (meaning `ω_M = O(ω_N)` at `+∞`), then there exist
`c ∈ ℕ` with `1 ≤ c` and `B ≥ 1` such that `N_j ≤ B * (M_{c j})^{1 / c}` for all `j ∈ ℕ`. -/
theorem IsLCWeightSeq.exists_bound_of_weightDominates_assocWeightFun {M N : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hN : IsLCWeightSeq N)
    (hdom : WeightDominates (assocWeightFun N) (assocWeightFun M)) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ B ≥ 1, ∀ j : ℕ, N j ≤ B * (M (c * j)) ^ (1 / (c : ℝ)) := by
  have hO : (fun t ↦ assocWeightFun M (1 * t)) =O[atTop] assocWeightFun N := by
    simpa only [one_mul] using (weightDominates_iff _ _).mp hdom
  obtain ⟨c, hc1, A, hA_nn, hlin⟩ := exists_nat_linear_bound_of_isBigO
    hM.isWeightFun_assocWeightFun hN.isWeightFun_assocWeightFun le_rfl hO
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
  let B := Real.exp (A / (c : ℝ))
  have hB1 : 1 ≤ B := Real.one_le_exp (div_nonneg hA_nn hc_pos.le)
  refine ⟨c, hc1, B, hB1, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hN.zero_eq, hM.zero_eq, hB1]
  · set t := weightQuot N j
    have ht1 : 1 ≤ t := hN.isWeightSeq.one_le_weightQuot j
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hlog := (assocWeightFun_le_of_pos hM ht_pos (c * j)).trans
      (by simpa only [one_mul] using hlin t ht1)
    rw [assocWeightFun_weightQuot hN hj] at hlog
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (pow_pos ht_pos (c * j)) (hM.pos (c * j))), Real.exp_add,
      Real.exp_nat_mul, Real.exp_log (div_pos (pow_pos ht_pos j) (hN.pos j)),
      div_pow, ← pow_mul'] at hexp
    have hpow : (N j) ^ c ≤ Real.exp A * M (c * j) := by
      have hmul := (div_le_iff₀ (hM.pos (c * j))).mp hexp
      have h1 : t ^ (c * j) * 1 ≤ t ^ (c * j) * (Real.exp A * M (c * j) / (N j) ^ c) := by
        calc
          t ^ (c * j) * 1 = t ^ (c * j) := mul_one _
          _ ≤ t ^ (c * j) / (N j) ^ c * Real.exp A * M (c * j) := hmul
          _ = t ^ (c * j) * (Real.exp A * M (c * j) / (N j) ^ c) := by ring
      exact (one_le_div (pow_pos (hN.pos j) c)).mp
        (le_of_mul_le_mul_left h1 (pow_pos ht_pos (c * j)))
    have hr := Real.rpow_le_rpow (pow_nonneg (hN.pos j).le c) hpow (one_div_nonneg.mpr hc_pos.le)
    rwa [pow_rpow_one_div (hN.pos j).le hc1, Real.mul_rpow (Real.exp_pos A).le (hM.pos (c * j)).le,
      ← Real.exp_mul, mul_one_div] at hr

private lemma rpow_mul_le_of_hasSeqModerateGrowth {M : ℕ → ℝ} (hM : IsLCWeightSeq M)
    (hmg : HasSeqModerateGrowth M) {c : ℕ} (hc : 1 ≤ c) :
    ∃ D ≥ 1, ∀ j : ℕ, (M (c * j)) ^ (1 / (c : ℝ)) ≤ D ^ j * M j := by
  obtain ⟨H, hH1, hH⟩ := (hasModerateGrowth_iff _).mp
    ((hasSeqModerateGrowth_iff_hasModerateGrowth hM.zero_eq hM.pos).mp hmg)
  have hH_pos : 0 < H := zero_lt_one.trans_le hH1
  have hiter : ∀ m j : ℕ, M (m * j) ≤ H ^ (m ^ 2 * j) * (M j) ^ m := fun m ↦ by
    induction m with
    | zero => intro j; simp [hM.zero_eq]
    | succ m ih =>
      intro j
      have hexp : (m + 1) * j + m ^ 2 * j ≤ (m + 1) ^ 2 * j := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right j (by nlinarith : (m + 1) + m ^ 2 ≤ (m + 1) ^ 2)
      calc
        M ((m + 1) * j) ≤ H ^ (m * j + j) * M (m * j) * M j := by
          rw [Nat.succ_mul]; exact hH (m * j) j
        _ ≤ H ^ ((m + 1) * j) * (H ^ (m ^ 2 * j) * (M j) ^ m) * M j := by
          rw [← Nat.succ_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (ih j) (pow_nonneg hH_pos.le _)) (hM.pos j).le
        _ = H ^ ((m + 1) * j + m ^ 2 * j) * (M j) ^ (m + 1) := by rw [pow_add, pow_succ]; ring
        _ ≤ H ^ ((m + 1) ^ 2 * j) * (M j) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH1 hexp) (pow_nonneg (hM.pos j).le _)
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  refine ⟨H ^ c, one_le_pow₀ hH1, fun j ↦ ?_⟩
  have hr := Real.rpow_le_rpow (hM.pos (c * j)).le (hiter c j) (one_div_nonneg.mpr hc_pos.le)
  rw [Real.mul_rpow (pow_nonneg hH_pos.le _) (pow_nonneg (hM.pos j).le c),
    pow_rpow_one_div (hM.pos j).le hc, ← Real.rpow_natCast H, ← Real.rpow_mul hH_pos.le,
    show ((c ^ 2 * j : ℕ) : ℝ) * (1 / (c : ℝ)) = ((c * j : ℕ) : ℝ) by
      push_cast; rw [sq]; field_simp [hc_pos.ne'],
    Real.rpow_natCast, pow_mul] at hr
  exact hr

/-- If `M, N ∈ ℒ𝒞`, `M` satisfies moderate growth `(mg)`, and `(N_j / M_j)^{1 / j}` is unbounded
for `j ≥ 1`, then `ω_N ≼ ω_M` fails. -/
theorem IsLCWeightSeq.not_weightDominates_assocWeightFun_of_unbounded_ratio {M N : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hN : IsLCWeightSeq N) (hmg : HasSeqModerateGrowth M)
    (hunb : ∀ K : ℝ, ∃ j ≥ 1, K < (N j / M j) ^ (1 / (j : ℝ))) :
    ¬ WeightDominates (assocWeightFun N) (assocWeightFun M) := by
  intro hdom
  obtain ⟨c, hc1, B, hB1, hB⟩ := hM.exists_bound_of_weightDominates_assocWeightFun hN hdom
  obtain ⟨D, hD1, hD⟩ := rpow_mul_le_of_hasSeqModerateGrowth hM hmg hc1
  obtain ⟨j, hj1, hj_gt⟩ := hunb (B * D)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hNj : N j / M j ≤ (B * D) ^ j := by
    rw [div_le_iff₀ (hM.pos j), mul_pow]
    have hBj : B ≤ B ^ j := by simpa using pow_le_pow_right₀ hB1 hj1
    calc
      N j ≤ B * (D ^ j * M j) := (hB j).trans (mul_le_mul_of_nonneg_left (hD j) hB0.le)
      _ ≤ B ^ j * (D ^ j * M j) :=
        mul_le_mul_of_nonneg_right hBj (mul_nonneg (pow_nonneg hD0.le j) (hM.pos j).le)
      _ = B ^ j * D ^ j * M j := by ring
  have hr := Real.rpow_le_rpow (z := 1 / (j : ℝ)) (div_nonneg (hN.pos j).le (hM.pos j).le) hNj
    (one_div_nonneg.mpr (Nat.cast_nonneg j))
  rw [pow_rpow_one_div (by positivity) hj1] at hr
  linarith

end DominanceBridges

/-! ### Sublinear growth `(ω_5)`, factorial/quotient asymptotics, and Gevrey sequences -/

section SublinearAndGevrey

private lemma factorial_pow_bounds (j : ℕ) :
    ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) ∧ (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by
  refine ⟨?_, by exact_mod_cast Nat.factorial_le_pow j⟩
  have h := Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j
  rw [show Real.exp (j : ℝ) = (Real.exp 1) ^ j by simp,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))] at h
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) j)]; linarith

private lemma factorial_rpow_lb {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) / Real.exp 1 ≤ ((j.factorial : ℝ)) ^ (1 / (j : ℝ)) := by
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) / Real.exp 1 := div_nonneg (Nat.cast_nonneg j) (Real.exp_pos 1).le
  have hr := Real.rpow_le_rpow (z := 1 / (j : ℝ)) (pow_nonneg hj_nn j) (factorial_pow_bounds j).1
    (one_div_nonneg.mpr (Nat.cast_nonneg j))
  rwa [pow_rpow_one_div hj_nn hj] at hr

private lemma prod_Icc_eq_factorial (j : ℕ) :
    ∏ i ∈ Finset.Icc 1 j, (i : ℝ) = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext i; simp; omega,
      Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]

/-- For `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω_5)` (`ω_M(t) = o(t)` as `t → +∞`) if and only if
`(M_j / j!)^{1 / j} → +∞` as `j → +∞`. -/
theorem IsLCWeightSeq.hasOmega5_assocWeightFun_iff_tendsto_div_factorial {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) :
    HasOmega5 (assocWeightFun M) ↔
      Tendsto (fun j : ℕ ↦ (M j / (j.factorial : ℝ)) ^ (1 / (j : ℝ))) atTop atTop := by
  have hω := hM.isWeightFun_assocWeightFun
  rw [hasOmega5_iff]
  constructor
  · intro h5
    rw [tendsto_atTop_atTop]
    intro B
    let C := max B 1
    have hC1 : 1 ≤ C := le_max_right B 1
    have hC_pos : 0 < C := zero_lt_one.trans_le hC1
    let ε := (Real.exp 1 * C)⁻¹
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (Asymptotics.isLittleO_iff.mp h5 (inv_pos.mpr (mul_pos (Real.exp_pos 1) hC_pos)))
    obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (max T₀ 1)
    refine ⟨max J₀ 1, fun j hj ↦ (le_max_left B 1).trans ?_⟩
    have hj1 : 1 ≤ j := (le_max_right J₀ 1).trans hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    let t := Real.exp 1 * C * (j : ℝ)
    have ht_ge_j : (j : ℝ) ≤ t := le_mul_of_one_le_left hj_pos.le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hC1)
    have ht_pos : 0 < t := hj_pos.trans_le ht_ge_j
    have hsmall := hT₀ t (((le_max_left T₀ 1).trans hJ₀).trans
      ((Nat.cast_le.mpr ((le_max_left J₀ 1).trans hj)).trans ht_ge_j))
    rw [Real.norm_of_nonneg (hω.nonneg ht_pos.le), id_eq, Real.norm_of_nonneg ht_pos.le] at hsmall
    have hlog : Real.log (t ^ j / M j) ≤ (j : ℝ) :=
      (assocWeightFun_le_of_pos hM ht_pos j).trans <| hsmall.trans_eq <| by
        dsimp only [ε, t]; field_simp [(Real.exp_pos 1).ne', hC_pos.ne']
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (pow_pos ht_pos j) (hM.pos j)),
      show Real.exp (j : ℝ) = (Real.exp 1) ^ j by simp,
      div_le_iff₀ (hM.pos j),
      show t ^ j = (Real.exp 1) ^ j * (C ^ j * (j : ℝ) ^ j) by dsimp only [t]; ring] at hexp
    have hdiv : C ^ j ≤ M j / (j.factorial : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr <|
        (mul_le_mul_of_nonneg_left (factorial_pow_bounds j).2 (pow_nonneg hC_pos.le j)).trans
          (le_of_mul_le_mul_left hexp (pow_pos (Real.exp_pos 1) j))
    have hr := Real.rpow_le_rpow (z := 1 / (j : ℝ)) (pow_nonneg hC_pos.le j) hdiv
      (one_div_nonneg.mpr hj_pos.le)
    rwa [pow_rpow_one_div hC_pos.le hj1] at hr
  · intro htend
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp htend (2 / ε)
    let K₀ := max K 1
    let S := (Finset.range K₀).image fun i ↦ max 1 ((2 / ε) ^ i * (i.factorial : ℝ) / M i)
    have hSne : S.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    let c₀ : ℝ := S.max' hSne
    have hc₀1 : 1 ≤ c₀ := (le_max_left 1 _).trans <|
      Finset.le_max' S _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
    have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀1
    have hMk_ge : ∀ k : ℕ, (2 / ε) ^ k * (k.factorial : ℝ) ≤ c₀ * M k := fun k ↦ by
      by_cases hk : k < K₀
      · rw [← div_le_iff₀ (hM.pos k)]
        exact (le_max_right 1 _).trans <|
          Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      · push Not at hk
        have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
        have hr := Real.rpow_le_rpow (by positivity) (hK k ((le_max_left K 1).trans hk))
          (Nat.cast_nonneg k)
        rw [Real.rpow_natCast, rpow_one_div_rpow (div_nonneg (hM.pos k).le (by positivity)) hk1,
          le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hr
        exact hr.trans (le_mul_of_one_le_left (hM.pos k).le hc₀1)
    filter_upwards [eventually_ge_atTop (max 1 (2 * Real.log c₀ / ε))] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have hlogc : Real.log c₀ ≤ ε / 2 * t := by
      have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at h1; linarith
    have hω_le : assocWeightFun M t ≤ Real.log c₀ + ε / 2 * t := by
      rw [assocWeightFun_eq_assocWeight hM.zero_eq ht_pos.le, assocWeight_def]
      refine ciSup_le fun k ↦ ?_
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1 : t ^ k / M k ≤ c₀ * ((ε / 2 * t) ^ k / (k.factorial : ℝ)) := by
        rw [div_le_iff₀ (hM.pos k), mul_pow]
        have hstep :=
          mul_le_mul_of_nonneg_left (hMk_ge k) (pow_nonneg (by positivity : 0 ≤ ε / 2) k)
        rw [← mul_assoc, ← mul_pow, show ε / 2 * (2 / ε) = 1 by field_simp [hε.ne'],
          one_pow, one_mul] at hstep
        calc
          t ^ k = (t ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) := by field_simp [hfac_pos.ne']
          _ ≤ (t ^ k / (k.factorial : ℝ)) * ((ε / 2) ^ k * (c₀ * M k)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = c₀ * ((ε / 2) ^ k * t ^ k / (k.factorial : ℝ)) * M k := by ring
      have hterm := h1.trans (mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp (ε / 2 * t) (by positivity) k) hc₀_pos.le)
      exact (Real.log_le_log (div_pos (pow_pos ht_pos k) (hM.pos k)) hterm).trans_eq
        (by rw [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
    rw [Real.norm_of_nonneg (hω.nonneg ht_pos.le), id_eq, Real.norm_of_nonneg ht_pos.le]
    linarith

/-- For `M ∈ ℒ𝒞`, `(M_j / j!)^{1 / j} → +∞` is equivalent to `μ_j / j → +∞` as `j → +∞`. -/
theorem IsLCWeightSeq.tendsto_div_factorial_iff_tendsto_quot_div {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) :
    Tendsto (fun j : ℕ ↦ (M j / (j.factorial : ℝ)) ^ (1 / (j : ℝ))) atTop atTop ↔
      Tendsto (fun j : ℕ ↦ weightQuot M j / (j : ℝ)) atTop atTop := by
  have hW := hM.isWeightSeq
  constructor
  · intro htend
    rw [tendsto_atTop_atTop] at htend ⊢
    intro B
    obtain ⟨J₀, hJ₀⟩ := htend (Real.exp 1 * max B 0)
    refine ⟨max J₀ 1, fun j hj ↦ (le_max_left B 0).trans ?_⟩
    have hj1 : 1 ≤ j := (le_max_right J₀ 1).trans hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hub : (M j / (j.factorial : ℝ)) ^ (1 / (j : ℝ)) ≤
        Real.exp 1 * (weightQuot M j / (j : ℝ)) := by
      rw [Real.div_rpow (hM.pos j).le (Nat.cast_nonneg _)]
      refine (div_le_div₀ (hW.weightQuot_pos j).le (hM.rpow_div_le_weightQuot hj1)
        (div_pos hj_pos (Real.exp_pos 1)) (factorial_rpow_lb hj1)).trans_eq ?_
      field_simp [hj_pos.ne', (Real.exp_pos 1).ne']
    exact le_of_mul_le_mul_left ((hJ₀ j ((le_max_left J₀ 1).trans hj)).trans hub) (Real.exp_pos 1)
  · intro hquot
    rw [tendsto_atTop_atTop] at hquot ⊢
    intro B
    let C := max B 1
    have hC0 : 0 < C := zero_lt_one.trans_le (le_max_right B 1)
    let D := (2 * C) ^ 2
    have hD1 : 1 ≤ D := by dsimp only [D]; nlinarith [le_max_right B 1]
    obtain ⟨K, hK⟩ := hquot D
    let p₀ : ℝ := ∏ i ∈ Finset.Icc 1 K, (weightQuot M i / (i : ℝ))
    have hp₀_pos : 0 < p₀ := Finset.prod_pos fun i hi ↦
      div_pos (hW.weightQuot_pos i) (Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1)
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp <|
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop p₀⁻¹
    refine ⟨max (2 * K) (max J₁ 1), fun j hj ↦ (le_max_left B 1).trans ?_⟩
    have hj2K : 2 * K ≤ j := (le_max_left _ _).trans hj
    have hjJ₁ : J₁ ≤ j := ((le_max_left J₁ 1).trans (le_max_right _ _)).trans hj
    have hj1 : 1 ≤ j := ((le_max_right J₁ 1).trans (le_max_right _ _)).trans hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hprod_eq : M j / (j.factorial : ℝ) =
        p₀ * ∏ i ∈ Finset.Icc (K + 1) j, (weightQuot M i / (i : ℝ)) := by
      rw [← hW.prod_weightQuot j, ← prod_Icc_eq_factorial j, ← Finset.prod_div_distrib,
        show Finset.Icc 1 j = Finset.Icc 1 K ∪ Finset.Icc (K + 1) j by ext i; simp; omega,
        Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
    have hp₀_lb : (2 : ℝ)⁻¹ ^ j ≤ p₀ := by
      rw [inv_pow, inv_le_comm₀ (pow_pos zero_lt_two j) hp₀_pos]; exact hJ₁ j hjJ₁
    have htail_lb : D ^ (j - K) ≤ ∏ i ∈ Finset.Icc (K + 1) j, (weightQuot M i / (i : ℝ)) := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans hD1) fun i hi ↦
        hK i (by simp at hi; omega)).trans' ?_
      rw [Finset.prod_const, Nat.card_Icc, show j + 1 - (K + 1) = j - K by omega]
    have hcomb : (2 : ℝ)⁻¹ ^ j * D ^ (j - K) ≤ M j / (j.factorial : ℝ) := by
      rw [hprod_eq]
      exact mul_le_mul hp₀_lb htail_lb (pow_nonneg (zero_le_one.trans hD1) _) hp₀_pos.le
    have hD0 : 0 < D := zero_lt_one.trans_le hD1
    have hr := Real.rpow_le_rpow (z := 1 / (j : ℝ)) (by positivity) hcomb
      (one_div_nonneg.mpr hj_pos.le)
    rw [Real.mul_rpow (by positivity) (by positivity), pow_rpow_one_div (by positivity) hj1,
      ← Real.rpow_natCast D, ← Real.rpow_mul hD0.le] at hr
    have hexp_half : (1 / 2 : ℝ) ≤ ((j - K : ℕ) : ℝ) * (1 / (j : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ two_pos hj_pos]
      exact_mod_cast (by omega : 1 * j ≤ (j - K) * 2)
    have hD_rpow : 2 * C ≤ D ^ (((j - K : ℕ) : ℝ) * (1 / (j : ℝ))) := by
      refine (Real.rpow_le_rpow_of_exponent_le hD1 hexp_half).trans' ?_
      dsimp only [D]
      rw [← Real.rpow_natCast (2 * C) 2, ← Real.rpow_mul (by positivity)]; norm_num
    linarith [mul_le_mul_of_nonneg_left hD_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]

/-- For `M ∈ ℒ𝒞`, non-quasianalyticity `(nq)` implies `μ_j / j → +∞` as `j → +∞`. -/
theorem IsLCWeightSeq.tendsto_quot_div_of_isNonQuasianalyticSeq {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hnq : IsNonQuasianalyticSeq M) :
    Tendsto (fun j : ℕ ↦ weightQuot M j / (j : ℝ)) atTop atTop := by
  have hW := hM.isWeightSeq
  let f : ℕ → ℝ := fun k ↦ 1 / weightQuot M (k + 1)
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, f k
  have hS : Tendsto S atTop (𝓝 (∑' k, f k)) :=
    ((isNonQuasianalyticSeq_iff M).mp hnq).hasSum.tendsto_sum_nat
  have hdiv2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun n hn ↦ by omega⟩
  have hdiff : Tendsto (fun n : ℕ ↦ 2 * (S n - S (n / 2))) atTop (𝓝 0) := by
    have h1 := hS.sub (hS.comp hdiv2); rw [sub_self] at h1
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (S n - S (n / 2))) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul h1
    rwa [mul_zero] at h2
  have hinv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) / weightQuot M n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Nat.cast_nonneg n) (hW.weightQuot_pos n).le
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hlb : ((n - n / 2 : ℕ) : ℝ) / weightQuot M n ≤ S n - S (n / 2) := by
        rw [← Finset.sum_Ico_eq_sub f (Nat.div_le_self n 2)]
        refine (Finset.sum_le_sum fun k hk ↦ one_div_le_one_div_of_le
          (hW.weightQuot_pos (k + 1))
          (hW.weightQuot_mono (j := n) (Nat.succ_pos k) (by simp at hk; omega))).trans' ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
      have hdiv_le := div_le_div_of_nonneg_right hn_le (hW.weightQuot_pos n).le
      rw [mul_div_assoc] at hdiv_le; linarith
  have hnhdsGT : Tendsto (fun n : ℕ ↦ (n : ℝ) / weightQuot M n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv_zero, by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos (Nat.cast_pos.mpr hn) (hW.weightQuot_pos n)⟩
  refine (tendsto_inv_nhdsGT_zero.comp hnhdsGT).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp [inv_div]

/-- The Gevrey sequence `G^s_j = (j!)^s` for parameter `s : ℝ`. -/
noncomputable def gevreySeq (s : ℝ) (j : ℕ) : ℝ :=
  ((j.factorial : ℝ)) ^ s

theorem gevreySeq_def (s : ℝ) (j : ℕ) :
    gevreySeq s j = ((j.factorial : ℝ)) ^ s := rfl

@[simp, grind =]
theorem gevreySeq_apply (s : ℝ) (j : ℕ) :
    gevreySeq s j = ((j.factorial : ℝ)) ^ s := rfl

/-- For every `s > 0`, the Gevrey sequence `G^s = (j!^s)` belongs to `ℒ𝒞`. -/
theorem isLCWeightSeq_gevreySeq {s : ℝ} (hs : 0 < s) : IsLCWeightSeq (gevreySeq s) := by
  rw [isLCWeightSeq_iff]
  refine ⟨fun j ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) s,
    by simp, by simp, fun j hj ↦ ?_, ?_⟩
  · simp only [gevreySeq_apply]
    have hfac : ((j.factorial : ℝ)) ^ 2 ≤ ((j - 1).factorial : ℝ) * ((j + 1).factorial : ℝ) := by
      have hj_eq : j.factorial = j * (j - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hj, Nat.factorial_succ, Nat.sub_add_cancel hj]
      exact_mod_cast (by
        rw [sq, hj_eq, Nat.factorial_succ]
        nlinarith [Nat.le_succ j] : j.factorial ^ 2 ≤ (j - 1).factorial * (j + 1).factorial)
    calc
      (((j.factorial : ℝ)) ^ s) ^ 2 = (((j.factorial : ℝ)) ^ 2) ^ s := by
        rw [← Real.rpow_natCast (_ ^ s) 2, ← Real.rpow_natCast (j.factorial : ℝ) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
      _ ≤ ((j - 1).factorial : ℝ) ^ s * ((j + 1).factorial : ℝ) ^ s :=
        (Real.rpow_le_rpow (by positivity) hfac hs.le).trans_eq
          (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · rw [tendsto_atTop_atTop]
    intro B
    let C := max B 1
    have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right B 1)
    obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (Real.exp 1 * C ^ (1 / s))
    refine ⟨max J₀ 1, fun j hj ↦ (le_max_left B 1).trans ?_⟩
    have hj_lb : C ^ (1 / s) ≤ (j : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
      exact hJ₀.trans (Nat.cast_le.mpr ((le_max_left J₀ 1).trans hj))
    have hrs := Real.rpow_le_rpow (by positivity)
      (hj_lb.trans (factorial_rpow_lb ((le_max_right J₀ 1).trans hj))) hs.le
    simpa only [gevreySeq_apply, ← Real.rpow_mul hC_pos.le, one_div_mul_cancel hs.ne',
      Real.rpow_one, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm s] using hrs

/-- For `s < 1`, `(G^s_j / j!)^{1 / j} = (j!^s / j!)^{1 / j} → 0` as `j → +∞`. -/
theorem tendsto_gevreySeq_div_factorial_rpow_of_lt_one {s : ℝ} (hs : s < 1) :
    Tendsto (fun j : ℕ ↦ (gevreySeq s j / (j.factorial : ℝ)) ^ (1 / (j : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun j : ℕ ↦ ((j.factorial : ℝ)) ^ (1 / (j : ℝ))) atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop 1] with j hj; exact factorial_rpow_lb hj)
      (tendsto_natCast_atTop_atTop.atTop_div_const (Real.exp_pos 1))
  refine ((tendsto_rpow_neg_atTop (neg_pos.mpr (sub_neg.mpr hs))).comp hbase).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j _
  have hfac_pos : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  simp only [Function.comp_def, gevreySeq_apply, neg_neg]
  rw [← Real.rpow_sub_one hfac_pos.ne', ← Real.rpow_mul hfac_pos.le,
    ← Real.rpow_mul hfac_pos.le, mul_comm]

/-- For `s = 1`, `(G^1_j / j!)^{1 / j} → 1` as `j → +∞`. -/
theorem tendsto_gevreySeq_one_div_factorial_rpow :
    Tendsto (fun j : ℕ ↦ (gevreySeq 1 j / (j.factorial : ℝ)) ^ (1 / (j : ℝ))) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun j ↦ by
    simp [gevreySeq_apply, (Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne' : (j.factorial : ℝ) ≠ 0)]

end SublinearAndGevrey

end

end Ultradifferentiable

end Papers.arxiv_2401_10933
