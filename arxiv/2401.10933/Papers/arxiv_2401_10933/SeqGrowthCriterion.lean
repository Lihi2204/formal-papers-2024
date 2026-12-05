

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

public import Papers.arxiv_2401_10933.GrowthIndex
public import Papers.arxiv_2401_10933.AssociatedWeight

/-!
# Sequence Growth Index Criterion, Dilated Sequences, and Non-Equivalence

Sandwich estimates comparing the quotient counting function `quotCount M` with the associated
weight function `assocWeightFun M` for logarithmically convex weight sequences `M ∈ ℒ𝒞`, the
quotient `liminf` upper-bound criterion `growthIndex (assocWeightFun M) ≤ β` under moderate growth,
characterizations of moderate growth `(mg)` via equivalence with the auxiliary dilated sequences
`dilatedSeq M c`, and pairwise non-equivalence criteria for associated weight functions under
unbounded quotient ratios.

## Main definitions

* `Ultradifferentiable.dilatedSeq`: the auxiliary dilated sequence `M̃^c_j = (M_{c * j})^{1 / c}`
  for `M : ℕ → ℝ` and `c : ℕ`, with companions `dilatedSeq_def` and `dilatedSeq_apply`.

## Main results

* `Ultradifferentiable.IsLCWeightSeq.quotCount_le_assocWeightFun_exp_mul`,
  `Ultradifferentiable.IsLCWeightSeq.quotCount_lt_of_lt_weightQuot`,
  `Ultradifferentiable.IsLCWeightSeq.exists_assocWeightFun_le_mul_quotCount`: two-sided comparison
  between `quotCount M` and `assocWeightFun M` for `M ∈ ℒ𝒞` under moderate growth `(mg)`.
* `Ultradifferentiable.IsLCWeightSeq.growthIndex_assocWeightFun_le_of_liminf_quot_le`,
  `Ultradifferentiable.IsLCWeightSeq.isBMTWeight_and_growthIndex_lt_one_of_stepII`: if `M ∈ ℒ𝒞`
  satisfies `(mg)` and `liminf_{j → +∞} μ_{ℓ j} / μ_j ≤ ℓ^β` for all `ℓ ≥ 2` (`β > 0`), then
  `γ(ω_M) ≤ β`; combined with `(β_3)` and `β < 1`, `ω_M` is a normalized BMT weight with
  `0 < γ(ω_M) < 1`.
* `Ultradifferentiable.IsLCWeightSeq.hasSeqModerateGrowth_iff_forall_seqEquiv_dilatedSeq`,
  `Ultradifferentiable.IsLCWeightSeq.hasSeqModerateGrowth_iff_exists_seqEquiv_dilatedSeq`: for
  `M ∈ ℒ𝒞`, moderate growth `(mg)` holds if and only if `M` is sequence-equivalent to
  `dilatedSeq M c` for all `c ≥ 1` (equivalently, for some `c ≥ 2`).
* `Ultradifferentiable.IsLCWeightSeq.unbounded_rpow_div_of_unbounded_quot_div`,
  `Ultradifferentiable.IsLCWeightSeq.not_seqEquiv_of_unbounded_quot_div`,
  `Ultradifferentiable.IsLCWeightSeq.not_weightDominates_assocWeightFun_of_unbounded_quot_div`,
  `Ultradifferentiable.IsLCWeightSeq.not_weightEquiv_assocWeightFun_of_unbounded_quot_div`:
  unbounded quotient ratios `μ^N_k / μ^M_k` under moderate growth force unbounded root ratios
  `(N_j / M_j)^{1 / j}`, sequence non-equivalence, failure of `ω_N ≼ ω_M`, and asymptotic
  non-equivalence of `ω_M` and `ω_N`.

## Source correspondence

Corresponds to Section 3.2 (Steps II and V) of
`Comparisonweightfunction.tex`:
* `\label{gammaMrelation}`:
  `IsLCWeightSeq.quotCount_le_assocWeightFun_exp_mul`,
  `IsLCWeightSeq.quotCount_lt_of_lt_weightQuot`,
  `IsLCWeightSeq.exists_assocWeightFun_le_mul_quotCount`,
  `IsLCWeightSeq.growthIndex_assocWeightFun_le_of_liminf_quot_le`,
  `IsLCWeightSeq.isBMTWeight_and_growthIndex_lt_one_of_stepII`.
* `\label{nonequivequ}`, `\label{64equ}`:
  `dilatedSeq`, `IsLCWeightSeq.hasSeqModerateGrowth_iff_forall_seqEquiv_dilatedSeq`,
  `IsLCWeightSeq.hasSeqModerateGrowth_iff_exists_seqEquiv_dilatedSeq`,
  `IsLCWeightSeq.unbounded_rpow_div_of_unbounded_quot_div`,
  `IsLCWeightSeq.not_seqEquiv_of_unbounded_quot_div`,
  `IsLCWeightSeq.not_weightDominates_assocWeightFun_of_unbounded_quot_div`,
  `IsLCWeightSeq.not_weightEquiv_assocWeightFun_of_unbounded_quot_div`.

-/

open Filter Topology Asymptotics
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

private lemma pow_rpow_one_div_nat {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ k) ^ (1 / (k : ℝ)) = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hk0, Real.rpow_one]

private lemma rpow_one_div_rpow_nat {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ (1 / (k : ℝ))) ^ (k : ℝ) = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk0, Real.rpow_one]

/-! ### Sandwich estimates between `quotCount` and `assocWeightFun` -/

section QuotCountSandwich

variable {M : ℕ → ℝ}

/-- For `M ∈ ℒ𝒞` and `u > 0`, the quotient counting function is bounded above by the associated
weight function evaluated at `exp(1) * u`: `(quotCount M u : ℝ) ≤ assocWeightFun M (exp 1 * u)`. -/
theorem IsLCWeightSeq.quotCount_le_assocWeightFun_exp_mul (hM : IsLCWeightSeq M) {u : ℝ}
    (hu : 0 < u) : (quotCount M u : ℝ) ≤ assocWeightFun M (Real.exp 1 * u) := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  have heu_pos : 0 < Real.exp 1 * u := mul_pos (Real.exp_pos 1) hu
  have hu_le : u ≤ Real.exp 1 * u := le_mul_of_one_le_left hu.le (Real.one_le_exp zero_le_one)
  rw [assocWeightFun_eq_assocWeight hM.zero_eq heu_pos.le,
    hW.assocWeight_eq_sum_quotCount hprop heu_pos]
  have hsub : Finset.Icc 1 (quotCount M u) ⊆ Finset.Icc 1 (quotCount M (Real.exp 1 * u)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, (hW.le_quotCount_iff hprop (Real.exp 1 * u) hk.1).mpr
      (((hW.le_quotCount_iff hprop u hk.1).mp hk.2).trans hu_le)⟩
  have hsum_ge : (quotCount M u : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (quotCount M u), Real.log (Real.exp 1 * u / weightQuot M k) := by
    calc
      (quotCount M u : ℝ) = ∑ _k ∈ Finset.Icc 1 (quotCount M u), (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ ∑ k ∈ Finset.Icc 1 (quotCount M u), Real.log (Real.exp 1 * u / weightQuot M k) :=
        Finset.sum_le_sum fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          have hku : weightQuot M k ≤ u := (hW.le_quotCount_iff hprop u hk.1).mp hk.2
          have hexp_le : Real.exp 1 ≤ Real.exp 1 * u / weightQuot M k := by
            rw [mul_div_assoc]
            exact le_mul_of_one_le_right (Real.exp_pos 1).le
              ((one_le_div (hW.weightQuot_pos k)).mpr hku)
          simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  refine hsum_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_)
  simp only [Finset.mem_Icc] at hk
  exact Real.log_nonneg ((one_le_div (hW.weightQuot_pos k)).mpr
    ((hW.le_quotCount_iff hprop (Real.exp 1 * u) hk.1).mp hk.2))

/-- For `M ∈ ℒ𝒞`, `j ≥ 1`, and `t < weightQuot M j`, the quotient counting function satisfies
`quotCount M t < j`. -/
theorem IsLCWeightSeq.quotCount_lt_of_lt_weightQuot (hM : IsLCWeightSeq M) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : t < weightQuot M j) : quotCount M t < j := by
  by_contra! hle
  exact ht.not_ge ((hM.isWeightSeq.le_quotCount_iff hM.isProperWeight t hj).mp hle)

/-- For `M ∈ ℒ𝒞` satisfying moderate growth `(mg)`, there exists `C > 0` such that
`assocWeightFun M t ≤ C * (quotCount M t : ℝ)` for all `t ≥ 0`. -/
theorem IsLCWeightSeq.exists_assocWeightFun_le_mul_quotCount (hM : IsLCWeightSeq M)
    (hmg : HasSeqModerateGrowth M) :
    ∃ C > 0, ∀ t ≥ 0, assocWeightFun M t ≤ C * (quotCount M t : ℝ) := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  obtain ⟨H₀, _, hquot₀⟩ := hM.hasSeqModerateGrowth_iff_bdd_quot_two.mp hmg
  let H : ℝ := max H₀ 2
  have hH2 : 2 ≤ H := le_max_right H₀ 2
  have hH_pos : 0 < H := zero_lt_two.trans_le hH2
  have hlogH_pos : 0 < Real.log H := Real.log_pos (one_lt_two.trans_le hH2)
  have hquot : ∀ k : ℕ, weightQuot M (2 * k) ≤ H * weightQuot M k := fun k ↦
    (hquot₀ k).trans (mul_le_mul_of_nonneg_right (le_max_left H₀ 2) (hW.weightQuot_pos k).le)
  have hpow_quot : ∀ s k : ℕ, weightQuot M (2 ^ s * k) ≤ H ^ s * weightQuot M k := fun s ↦ by
    induction s with
    | zero => intro k; simp
    | succ s ih =>
      intro k
      calc
        weightQuot M (2 ^ (s + 1) * k) = weightQuot M (2 * (2 ^ s * k)) := by
          rw [pow_succ', mul_assoc]
        _ ≤ H * weightQuot M (2 ^ s * k) := hquot (2 ^ s * k)
        _ ≤ H * (H ^ s * weightQuot M k) := mul_le_mul_of_nonneg_left (ih k) hH_pos.le
        _ = H ^ (s + 1) * weightQuot M k := by rw [pow_succ', mul_assoc]
  refine ⟨2 * Real.log H, mul_pos two_pos hlogH_pos, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [assocWeightFun_zero]
    positivity
  · rw [assocWeightFun_eq_assocWeight hM.zero_eq ht, hW.assocWeight_eq_sum_quotCount hprop ht_pos]
    set N := quotCount M t
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · rw [hN0]; simp
    · have ht_lt : t < weightQuot M (N + 1) := by
        by_contra! hge
        have hle := (hW.le_quotCount_iff hprop t (Nat.succ_pos N)).mpr hge
        omega
      let S : ℕ → Finset ℕ := fun k ↦ (Finset.range (N + 1)).filter (fun s ↦ 2 ^ s * k ≤ N)
      let r : ℕ → ℕ := fun k ↦ (S k).card
      have hr_gt : ∀ k ∈ Finset.Icc 1 N, N + 1 ≤ 2 ^ (r k) * k := fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        by_contra! hlt
        have hr_lt : r k < N + 1 := by
          have hr_le : r k ≤ N + 1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N + 1))
          rcases eq_or_lt_of_le hr_le with hreq | hlt'
          · have hpow_gt : N + 1 < 2 ^ (N + 1) * k :=
              (Nat.lt_pow_self one_lt_two).trans_le (Nat.le_mul_of_pos_right _ hk.1)
            rw [← hreq] at hpow_gt
            omega
          · exact hlt'
        have hsub : Finset.range (r k + 1) ⊆ S k := fun s hs ↦ by
          rw [Finset.mem_range] at hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          exact (Nat.mul_le_mul_right k (Nat.pow_le_pow_right zero_lt_two (by omega))).trans
            (Nat.lt_succ_iff.mp hlt)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        dsimp only [r] at hcard
        omega
      have hterm : ∀ k ∈ Finset.Icc 1 N,
          Real.log (t / weightQuot M k) ≤ (r k : ℝ) * Real.log H := fun k hk ↦ by
        have hdiv : t / weightQuot M k ≤ H ^ (r k) := by
          rw [div_le_iff₀ (hW.weightQuot_pos k)]
          exact ht_lt.le.trans ((hW.weightQuot_mono (Nat.succ_pos N) (hr_gt k hk)).trans
            (hpow_quot (r k) k))
        exact (Real.log_le_log (div_pos ht_pos (hW.weightQuot_pos k)) hdiv).trans_eq
          (Real.log_pow H (r k))
      have hcard_swap : ∑ k ∈ Finset.Icc 1 N, r k ≤
          ∑ s ∈ Finset.range (N + 1), N / 2 ^ s := by
        have hswap : ∑ k ∈ Finset.Icc 1 N, r k =
            ∑ s ∈ Finset.range (N + 1),
              ((Finset.Icc 1 N).filter (fun k ↦ 2 ^ s * k ≤ N)).card := by
          simp_rw [r, S, Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hsub_s : (Finset.Icc 1 N).filter (fun k ↦ 2 ^ s * k ≤ N) ⊆
            Finset.Icc 1 (N / 2 ^ s) := fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1.1, (Nat.le_div_iff_mul_le (Nat.pow_pos zero_lt_two)).mpr
            (by rw [mul_comm]; exact hk.2)⟩
        exact (Finset.card_le_card hsub_s).trans_eq
          (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      have hgeom : ∑ s ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ s ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
        have halg : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (N + 1) := by ring
        linarith
      have hsum_r : ∑ k ∈ Finset.Icc 1 N, (r k : ℝ) ≤ 2 * (N : ℝ) := by
        calc
          ∑ k ∈ Finset.Icc 1 N, (r k : ℝ) = ((∑ k ∈ Finset.Icc 1 N, r k : ℕ) : ℝ) :=
            (Nat.cast_sum _ _).symm
          _ ≤ ((∑ s ∈ Finset.range (N + 1), N / 2 ^ s : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcard_swap
          _ = ∑ s ∈ Finset.range (N + 1), ((N / 2 ^ s : ℕ) : ℝ) := Nat.cast_sum _ _
          _ ≤ ∑ s ∈ Finset.range (N + 1), (N : ℝ) * (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum fun s _ ↦ by
              rw [one_div, inv_pow, ← div_eq_mul_inv,
                le_div_iff₀ (pow_pos zero_lt_two s)]
              exact_mod_cast Nat.div_mul_le_self N (2 ^ s)
          _ = (N : ℝ) * ∑ s ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ s :=
            (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * (N : ℝ) := by nlinarith
      calc
        ∑ k ∈ Finset.Icc 1 N, Real.log (t / weightQuot M k)
            ≤ ∑ k ∈ Finset.Icc 1 N, (r k : ℝ) * Real.log H := Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Icc 1 N, (r k : ℝ)) * Real.log H := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (N : ℝ)) * Real.log H := mul_le_mul_of_nonneg_right hsum_r hlogH_pos.le
        _ = (2 * Real.log H) * (N : ℝ) := by ring

end QuotCountSandwich

/-! ### Section 3.2 Step II: Sequence quotient `liminf` bound for `growthIndex` -/

section StepII

/-- If `M ∈ ℒ𝒞` satisfies moderate growth `(mg)` and `liminf_{j → +∞} μ_{ℓ j} / μ_j ≤ ℓ^β` for all
`ℓ ≥ 2` with `β > 0`, then `growthIndex (assocWeightFun M) ≤ ENNReal.ofReal β`. -/
theorem IsLCWeightSeq.growthIndex_assocWeightFun_le_of_liminf_quot_le {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hmg : HasSeqModerateGrowth M) {β : ℝ} (hβ : 0 < β)
    (hlim : ∀ ℓ : ℕ, 2 ≤ ℓ →
      Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (ℓ * j) / weightQuot M j))
        atTop ≤ ENNReal.ofReal ((ℓ : ℝ) ^ β)) :
    growthIndex (assocWeightFun M) ≤ ENNReal.ofReal β := by
  have hW := hM.isWeightSeq
  have hprop := hM.isProperWeight
  have hω := hM.isWeightFun_assocWeightFun
  rw [growthIndex_le_iff]
  intro γ hγ hP
  rw [ENNReal.ofReal_le_ofReal_iff hβ.le]
  by_contra! hβγ
  obtain ⟨K, hK, c, hcK, hev⟩ := hω.hasGrowthProp_iff_exists_eventually_le.mp hP
  have hK_pos : 0 < K := zero_lt_one.trans hK
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  let T₀ : ℝ := max T₁ 1
  have hT₀1 : 1 ≤ T₀ := le_max_right T₁ 1
  let c₁ : ℝ := max c 1
  have hc₁1 : 1 ≤ c₁ := le_max_right c 1
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁1
  have hc₁K : c₁ < K := max_lt hcK hK
  let R : ℝ := K ^ γ
  have hR1 : 1 < R := Real.one_lt_rpow hK hγ
  have hstep : ∀ t ≥ T₀, assocWeightFun M (R * t) ≤ c₁ * assocWeightFun M t := fun t ht ↦
    (hT₁ t ((le_max_left T₁ 1).trans ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left c 1)
        (hω.nonneg (zero_le_one.trans (hT₀1.trans ht))))
  have hiter : ∀ m : ℕ, ∀ t ≥ T₀, assocWeightFun M (R ^ m * t) ≤ c₁ ^ m * assocWeightFun M t :=
    fun m ↦ by
      induction m with
      | zero => intro t _; simp
      | succ m ih =>
        intro t ht
        have hRm : 1 ≤ R ^ m := one_le_pow₀ hR1.le
        have hmt : T₀ ≤ R ^ m * t := by
          simpa only [one_mul] using mul_le_mul hRm ht (zero_le_one.trans hT₀1)
            (zero_le_one.trans hRm)
        calc
          assocWeightFun M (R ^ (m + 1) * t) = assocWeightFun M (R * (R ^ m * t)) := by
            rw [pow_succ', mul_assoc]
          _ ≤ c₁ * assocWeightFun M (R ^ m * t) := hstep _ hmt
          _ ≤ c₁ * (c₁ ^ m * assocWeightFun M t) :=
            mul_le_mul_of_nonneg_left (ih t ht) hc₁_pos.le
          _ = c₁ ^ (m + 1) * assocWeightFun M t := by rw [pow_succ', mul_assoc]
  obtain ⟨C, hC_pos, hC⟩ := hM.exists_assocWeightFun_le_mul_quotCount hmg
  let r : ℝ := K ^ (γ / β)
  have hKr : K < r := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hK ((one_lt_div hβ).mpr hβγ)
  have hr_pos : 0 < r := hK_pos.trans hKr
  have hq1 : 1 < r / c₁ := (one_lt_div hc₁_pos).mpr (hc₁K.trans hKr)
  let d : ℝ := (4 * Real.exp 1) ^ (1 / β)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos (by positivity) (1 / β)
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_gt_atTop
    (max 2 (C + 1) * d)).exists
  have hc₁m1 : 1 ≤ c₁ ^ m := one_le_pow₀ hc₁1
  have hc₁m_pos : 0 < c₁ ^ m := zero_lt_one.trans_le hc₁m1
  let x : ℝ := r ^ m / d
  have hx_gt : max 2 (C + 1) * c₁ ^ m < x := by
    rw [lt_div_iff₀ hd_pos]
    have hmul := mul_lt_mul_of_pos_right hm hc₁m_pos
    rw [div_pow, div_mul_cancel₀ _ hc₁m_pos.ne'] at hmul
    linarith
  have hx2 : 2 ≤ x := by
    have h1 : 2 * (1 : ℝ) ≤ max 2 (C + 1) * c₁ ^ m :=
      mul_le_mul (le_max_left _ _) hc₁m1 zero_le_one (by positivity)
    linarith
  have hx_C : C * c₁ ^ m + 1 < x := by
    have h1 : (C + 1) * c₁ ^ m ≤ max 2 (C + 1) * c₁ ^ m :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hc₁m_pos.le
    nlinarith
  let ℓ : ℕ := ⌊x⌋₊
  have hℓ2 : 2 ≤ ℓ := Nat.le_floor (by exact_mod_cast hx2)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_gt : C * c₁ ^ m < (ℓ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hℓ_le_x : (ℓ : ℝ) * d ≤ r ^ m :=
    (le_div_iff₀ hd_pos).mp (Nat.floor_le (zero_le_two.trans hx2))
  have hscale : 4 * Real.exp 1 * (ℓ : ℝ) ^ β ≤ R ^ m := by
    have hrpow := Real.rpow_le_rpow (by positivity) hℓ_le_x hβ.le
    have hd_beta : d ^ β = 4 * Real.exp 1 := by
      dsimp only [d]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hr_beta : (r ^ m) ^ β = R ^ m := by
      dsimp only [r, R]
      rw [← Real.rpow_natCast (K ^ (γ / β)) m, ← Real.rpow_natCast (K ^ γ) m,
        ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le]
      congr 1
      field_simp [hβ.ne']
    rw [Real.mul_rpow hℓ_pos.le hd_pos.le, hd_beta, hr_beta, mul_comm ((ℓ : ℝ) ^ β)] at hrpow
    exact hrpow
  have hℓβ_pos : 0 < (ℓ : ℝ) ^ β := Real.rpow_pos_of_pos hℓ_pos β
  have hlim_lt :
      Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (ℓ * j) / weightQuot M j))
        atTop < ENNReal.ofReal (2 * (ℓ : ℝ) ^ β) :=
    (hlim ℓ hℓ2).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
  have hev_j : ∀ᶠ j : ℕ in atTop, 2 * T₀ ≤ weightQuot M j ∧ 1 ≤ j :=
    ((hW.tendsto_weightQuot_of_isProperWeight hprop).eventually_ge_atTop (2 * T₀)).and
      (eventually_ge_atTop 1)
  obtain ⟨j, hj_quot_lt, hj_T₀, hj1⟩ := (hfreq.and_eventually hev_j).exists
  have hquot_le : weightQuot M (ℓ * j) ≤ 2 * (ℓ : ℝ) ^ β * weightQuot M j :=
    ((div_lt_iff₀ (hW.weightQuot_pos j)).mp
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hj_quot_lt)).le
  let u : ℝ := 2 * (ℓ : ℝ) ^ β * weightQuot M j
  let t₀ : ℝ := weightQuot M j / 2
  have hu_pos : 0 < u := mul_pos (by positivity) (hW.weightQuot_pos j)
  have ht₀_T₀ : T₀ ≤ t₀ := by dsimp only [t₀]; linarith
  have ht₀_pos : 0 < t₀ := (zero_lt_one.trans_le hT₀1).trans_le ht₀_T₀
  have ht₀_lt : t₀ < weightQuot M j := by dsimp only [t₀]; linarith [hW.weightQuot_pos j]
  have hℓj_le_N : ℓ * j ≤ quotCount M u :=
    (hW.le_quotCount_iff hprop u (Nat.mul_pos (by omega) hj1)).mpr hquot_le
  have heu_le : Real.exp 1 * u ≤ R ^ m * t₀ := by
    have heq : Real.exp 1 * u = (4 * Real.exp 1 * (ℓ : ℝ) ^ β) * t₀ := by
      dsimp only [u, t₀]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hscale ht₀_pos.le
  have hN_t₀ : (quotCount M t₀ : ℝ) ≤ (j : ℝ) :=
    Nat.cast_le.mpr (hM.quotCount_lt_of_lt_weightQuot hj1 ht₀_lt).le
  have hchain : (ℓ : ℝ) * (j : ℝ) ≤ (C * c₁ ^ m) * (j : ℝ) := by
    calc
      (ℓ : ℝ) * (j : ℝ) = ((ℓ * j : ℕ) : ℝ) := (Nat.cast_mul ℓ j).symm
      _ ≤ (quotCount M u : ℝ) := Nat.cast_le.mpr hℓj_le_N
      _ ≤ assocWeightFun M (Real.exp 1 * u) := hM.quotCount_le_assocWeightFun_exp_mul hu_pos
      _ ≤ assocWeightFun M (R ^ m * t₀) :=
        hω.le_of_le (mul_pos (Real.exp_pos 1) hu_pos).le heu_le
      _ ≤ c₁ ^ m * assocWeightFun M t₀ := hiter m t₀ ht₀_T₀
      _ ≤ c₁ ^ m * (C * (quotCount M t₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (hC t₀ ht₀_pos.le) hc₁m_pos.le
      _ ≤ c₁ ^ m * (C * (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_t₀ hC_pos.le) hc₁m_pos.le
      _ = (C * c₁ ^ m) * (j : ℝ) := by ring
  have hle := le_of_mul_le_mul_right hchain (Nat.cast_pos.mpr hj1)
  linarith

/-- Packaged Step II criterion: if `M ∈ ℒ𝒞` satisfies `(β_3)`, `(mg)`, and
`liminf_{j → +∞} μ_{ℓ j} / μ_j ≤ ℓ^β` for all `ℓ ≥ 2` with `0 < β < 1`, then `assocWeightFun M`
is a normalized BMT weight function satisfying `0 < growthIndex (assocWeightFun M) < 1`. -/
theorem IsLCWeightSeq.isBMTWeight_and_growthIndex_lt_one_of_stepII {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hβ3 : HasBeta3 M) (hmg : HasSeqModerateGrowth M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlim : ∀ ℓ : ℕ, 2 ≤ ℓ →
      Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (ℓ * j) / weightQuot M j))
        atTop ≤ ENNReal.ofReal ((ℓ : ℝ) ^ β)) :
    IsBMTWeight (assocWeightFun M) ∧ IsNormalizedWeightFun (assocWeightFun M) ∧
      0 < growthIndex (assocWeightFun M) ∧ growthIndex (assocWeightFun M) < 1 := by
  have hbmt : IsBMTWeight (assocWeightFun M) :=
    hM.isBMTWeight_assocWeightFun_iff_hasOmega1.mpr (hM.hasOmega1_assocWeightFun_of_hasBeta3 hβ3)
  have hle : growthIndex (assocWeightFun M) ≤ ENNReal.ofReal β :=
    hM.growthIndex_assocWeightFun_le_of_liminf_quot_le hmg hβ0 hlim
  have hlt1 : ENNReal.ofReal β < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hβ1
  exact ⟨hbmt, hM.isNormalizedWeightFun_assocWeightFun, hbmt.growthIndex_pos, hle.trans_lt hlt1⟩

end StepII

/-! ### Section 3.2 Step V: Dilated sequence characterization of `(mg)` and non-equivalence -/

/-- Auxiliary dilated sequence `M̃^c_j = (M_{c * j})^{1 / c}` for `M : ℕ → ℝ` and `c : ℕ`. -/
noncomputable def dilatedSeq (M : ℕ → ℝ) (c : ℕ) (j : ℕ) : ℝ :=
  (M (c * j)) ^ (1 / (c : ℝ))

/-- Definitional unfolding of `dilatedSeq`. -/
theorem dilatedSeq_def (M : ℕ → ℝ) (c j : ℕ) :
    dilatedSeq M c j = (M (c * j)) ^ (1 / (c : ℝ)) := rfl

/-- Evaluation of `dilatedSeq M c` at index `j`. -/
@[simp, grind =]
theorem dilatedSeq_apply (M : ℕ → ℝ) (c j : ℕ) :
    dilatedSeq M c j = (M (c * j)) ^ (1 / (c : ℝ)) := rfl

section StepV

private lemma pow_le_mul_index {M : ℕ → ℝ} (hW : IsWeightSeq M) (c j : ℕ) :
    (M j) ^ c ≤ M (c * j) := by
  induction c with
  | zero => simp [hW.zero_eq]
  | succ c ih =>
    calc
      (M j) ^ (c + 1) = (M j) ^ c * M j := pow_succ (M j) c
      _ ≤ M (c * j) * M j := mul_le_mul_of_nonneg_right ih (hW.pos j).le
      _ ≤ M (c * j + j) := hW.mul_le_add (c * j) j
      _ = M ((c + 1) * j) := by rw [Nat.succ_mul]

private lemma seqEquiv_dilatedSeq_of_hasSeqModerateGrowth {M : ℕ → ℝ} (hM : IsLCWeightSeq M)
    (hmg : HasSeqModerateGrowth M) {c : ℕ} (hc : 1 ≤ c) :
    SeqEquiv M (dilatedSeq M c) := by
  have hW := hM.isWeightSeq
  obtain ⟨H, hH1, hH⟩ := (hasModerateGrowth_iff M).mp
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
  rw [seqEquiv_iff_expEquiv (M := M) (N := dilatedSeq M c) hM.zero_eq (by simp [hM.zero_eq])
    hM.pos (fun j ↦ by rw [dilatedSeq_apply]; exact Real.rpow_pos_of_pos (hM.pos (c * j)) _),
    expEquiv_iff]
  let D : ℝ := H ^ c
  have hD1 : 1 ≤ D := one_le_pow₀ hH1
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  refine ⟨D, hD1, fun j ↦ ⟨?_, ?_⟩⟩
  · have hinv_le : D⁻¹ ^ j ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hD_pos.le) (inv_le_one_of_one_le₀ hD1)
    have hMj_le : M j ≤ dilatedSeq M c j := by
      rw [dilatedSeq_apply]
      exact (pow_rpow_one_div_nat (hM.pos j).le hc).symm.trans_le
        (Real.rpow_le_rpow (pow_nonneg (hM.pos j).le c) (pow_le_mul_index hW c j)
          (one_div_nonneg.mpr hc_pos.le))
    exact (mul_le_of_le_one_left (hM.pos j).le hinv_le).trans hMj_le
  · rw [dilatedSeq_apply]
    have hr := Real.rpow_le_rpow (hM.pos (c * j)).le (hiter c j) (one_div_nonneg.mpr hc_pos.le)
    rwa [Real.mul_rpow (pow_nonneg hH_pos.le _) (pow_nonneg (hM.pos j).le c),
      pow_rpow_one_div_nat (hM.pos j).le hc, ← Real.rpow_natCast H, ← Real.rpow_mul hH_pos.le,
      show ((c ^ 2 * j : ℕ) : ℝ) * (1 / (c : ℝ)) = ((c * j : ℕ) : ℝ) by
        push_cast; rw [sq]; field_simp [hc_pos.ne'],
      Real.rpow_natCast, pow_mul] at hr

private lemma hasSeqModerateGrowth_of_seqEquiv_dilatedSeq {M : ℕ → ℝ} (hM : IsLCWeightSeq M)
    {c : ℕ} (hc : 2 ≤ c) (heq : SeqEquiv M (dilatedSeq M c)) :
    HasSeqModerateGrowth M := by
  have hW := hM.isWeightSeq
  obtain ⟨K, hK1, hK⟩ := (expEquiv_iff M (dilatedSeq M c)).mp <|
    (seqEquiv_iff_expEquiv hM.zero_eq (by simp [hM.zero_eq]) hM.pos
      (fun j ↦ Real.rpow_pos_of_pos (hM.pos (c * j)) _)).mp heq
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hc1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hM.hasSeqModerateGrowth_iff_bdd_quot_div_rpow]
  refine ⟨K ^ ((c : ℝ) / ((c - 1 : ℕ) : ℝ)), Real.rpow_pos_of_pos hK_pos _, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hub_pow : M (c * k) ≤ K ^ (c * k) * (M k) ^ c := by
    have hub := (hK k).2
    rw [dilatedSeq_apply] at hub
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hM.pos (c * k)).le _) hub (Nat.cast_nonneg c)
    rwa [rpow_one_div_rpow_nat (hM.pos (c * k)).le (by omega), Real.rpow_natCast, mul_pow,
      ← pow_mul'] at hr
  have hlb_prod : M k * (weightQuot M k) ^ ((c - 1) * k) ≤ M (c * k) := by
    rw [← hW.prod_weightQuot (c * k), ← hW.prod_weightQuot k,
      show Finset.Icc 1 (c * k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (c * k) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]
        have : k ≤ c * k := Nat.le_mul_of_pos_left k (by omega)
        omega,
      Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
    refine mul_le_mul_of_nonneg_left ?_ (hW.prod_weightQuot k ▸ (hM.pos k).le)
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ (hW.weightQuot_pos _).le) fun i hi ↦
      hW.weightQuot_mono hk (by simp at hi; omega)).trans' ?_
    rw [Finset.prod_const, Nat.card_Icc,
      show c * k + 1 - (k + 1) = (c - 1) * k by rw [Nat.sub_mul, one_mul]; omega]
  have hpow_le : (weightQuot M k) ^ ((c - 1) * k) ≤ K ^ (c * k) * (M k) ^ (c - 1) := by
    have hMc : (M k) ^ c = M k * (M k) ^ (c - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ c), pow_succ']
    have hcomb : M k * (weightQuot M k) ^ ((c - 1) * k) ≤
        M k * (K ^ (c * k) * (M k) ^ (c - 1)) :=
      (hlb_prod.trans hub_pow).trans_eq (by rw [hMc]; ring)
    exact le_of_mul_le_mul_left hcomb (hM.pos k)
  let m : ℕ := (c - 1) * k
  have hm1 : 1 ≤ m := Nat.mul_pos (by omega) hk
  have hr := Real.rpow_le_rpow (pow_nonneg (hW.weightQuot_pos k).le m) hpow_le
    (one_div_nonneg.mpr (Nat.cast_nonneg m))
  rw [pow_rpow_one_div_nat (hW.weightQuot_pos k).le hm1,
    Real.mul_rpow (pow_nonneg hK_pos.le _) (pow_nonneg (hM.pos k).le _),
    ← Real.rpow_natCast K, ← Real.rpow_mul hK_pos.le,
    ← Real.rpow_natCast (M k), ← Real.rpow_mul (hM.pos k).le,
    show ((c * k : ℕ) : ℝ) * (1 / (m : ℝ)) = (c : ℝ) / ((c - 1 : ℕ) : ℝ) by
      dsimp only [m]; push_cast; field_simp [hc1_pos.ne', hk_pos.ne'],
    show ((c - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = 1 / (k : ℝ) by
      dsimp only [m]; push_cast; field_simp [hc1_pos.ne', hk_pos.ne']] at hr
  exact hr

/-- For `M ∈ ℒ𝒞`, moderate growth `(mg)` holds if and only if `M` is sequence-equivalent to
`dilatedSeq M c` for every `c ≥ 1`. -/
theorem IsLCWeightSeq.hasSeqModerateGrowth_iff_forall_seqEquiv_dilatedSeq {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) :
    HasSeqModerateGrowth M ↔ ∀ c : ℕ, 1 ≤ c → SeqEquiv M (dilatedSeq M c) :=
  ⟨fun hmg _ hc ↦ seqEquiv_dilatedSeq_of_hasSeqModerateGrowth hM hmg hc,
    fun h ↦ hasSeqModerateGrowth_of_seqEquiv_dilatedSeq hM le_rfl (h 2 one_le_two)⟩

/-- For `M ∈ ℒ𝒞`, moderate growth `(mg)` holds if and only if `M` is sequence-equivalent to
`dilatedSeq M c` for some `c ≥ 2`. -/
theorem IsLCWeightSeq.hasSeqModerateGrowth_iff_exists_seqEquiv_dilatedSeq {M : ℕ → ℝ}
    (hM : IsLCWeightSeq M) :
    HasSeqModerateGrowth M ↔ ∃ c : ℕ, 2 ≤ c ∧ SeqEquiv M (dilatedSeq M c) :=
  ⟨fun hmg ↦ ⟨2, le_rfl, seqEquiv_dilatedSeq_of_hasSeqModerateGrowth hM hmg one_le_two⟩,
    fun ⟨_, hc2, heq⟩ ↦ hasSeqModerateGrowth_of_seqEquiv_dilatedSeq hM hc2 heq⟩

/-- If `M, N ∈ ℒ𝒞`, `N` satisfies moderate growth `(mg)`, and `weightQuot N k / weightQuot M k` is
unbounded for `k ≥ 1`, then `(N j / M j)^{1 / j}` is unbounded for `j ≥ 1`. -/
theorem IsLCWeightSeq.unbounded_rpow_div_of_unbounded_quot_div {M N : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hN : IsLCWeightSeq N) (hmgN : HasSeqModerateGrowth N)
    (hunb : ∀ K : ℝ, ∃ k ≥ 1, K < weightQuot N k / weightQuot M k) :
    ∀ K : ℝ, ∃ j ≥ 1, K < (N j / M j) ^ (1 / (j : ℝ)) := by
  obtain ⟨H, hH_pos, hH⟩ := hN.hasSeqModerateGrowth_iff_bdd_quot_div_rpow.mp hmgN
  intro K
  let K₁ : ℝ := max K 0
  obtain ⟨j, hj1, hj_gt⟩ := hunb (H * K₁)
  refine ⟨j, hj1, (le_max_left K 0).trans_lt ?_⟩
  have hMj_rpow_pos : 0 < (M j) ^ (1 / (j : ℝ)) := Real.rpow_pos_of_pos (hM.pos j) _
  have hquot_ub : weightQuot N j / weightQuot M j ≤ H * (N j / M j) ^ (1 / (j : ℝ)) := by
    rw [Real.div_rpow (hN.pos j).le (hM.pos j).le, ← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg hH_pos.le (Real.rpow_nonneg (hN.pos j).le _))
      (hH j hj1) hMj_rpow_pos (hM.rpow_div_le_weightQuot hj1)
  exact lt_of_mul_lt_mul_left (hj_gt.trans_le hquot_ub) hH_pos.le

/-- If `M, N ∈ ℒ𝒞`, `N` satisfies moderate growth `(mg)`, and `weightQuot N k / weightQuot M k` is
unbounded for `k ≥ 1`, then `M` and `N` are not sequence-equivalent in either direction. -/
theorem IsLCWeightSeq.not_seqEquiv_of_unbounded_quot_div {M N : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hN : IsLCWeightSeq N) (hmgN : HasSeqModerateGrowth N)
    (hunb : ∀ K : ℝ, ∃ k ≥ 1, K < weightQuot N k / weightQuot M k) :
    ¬ SeqEquiv M N ∧ ¬ SeqEquiv N M := by
  have hunb_rpow := hM.unbounded_rpow_div_of_unbounded_quot_div hN hmgN hunb
  have hnot_NM : ¬ SeqEquiv N M := by
    intro hNM
    obtain ⟨_, _, C, _, hC⟩ := (seqEquiv_iff N M).mp hNM
    obtain ⟨j, hj1, hj_gt⟩ := hunb_rpow C
    exact hj_gt.not_ge (hC j hj1).2
  exact ⟨fun hMN ↦ hnot_NM (hMN.symm hM.pos hN.pos), hnot_NM⟩

/-- If `M, N ∈ ℒ𝒞` both satisfy moderate growth `(mg)` and `weightQuot N k / weightQuot M k` is
unbounded for `k ≥ 1`, then `assocWeightFun N` does not dominate `assocWeightFun M`. -/
theorem IsLCWeightSeq.not_weightDominates_assocWeightFun_of_unbounded_quot_div {M N : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hN : IsLCWeightSeq N) (hmgM : HasSeqModerateGrowth M)
    (hmgN : HasSeqModerateGrowth N)
    (hunb : ∀ K : ℝ, ∃ k ≥ 1, K < weightQuot N k / weightQuot M k) :
    ¬ WeightDominates (assocWeightFun N) (assocWeightFun M) :=
  hM.not_weightDominates_assocWeightFun_of_unbounded_ratio hN hmgM
    (hM.unbounded_rpow_div_of_unbounded_quot_div hN hmgN hunb)

/-- If `M, N ∈ ℒ𝒞` both satisfy moderate growth `(mg)` and `weightQuot N k / weightQuot M k` is
unbounded for `k ≥ 1`, then `assocWeightFun M` and `assocWeightFun N` are not asymptotically
equivalent. -/
theorem IsLCWeightSeq.not_weightEquiv_assocWeightFun_of_unbounded_quot_div {M N : ℕ → ℝ}
    (hM : IsLCWeightSeq M) (hN : IsLCWeightSeq N) (hmgM : HasSeqModerateGrowth M)
    (hmgN : HasSeqModerateGrowth N)
    (hunb : ∀ K : ℝ, ∃ k ≥ 1, K < weightQuot N k / weightQuot M k) :
    ¬ WeightEquiv (assocWeightFun M) (assocWeightFun N) := fun heq ↦
  hM.not_weightDominates_assocWeightFun_of_unbounded_quot_div hN hmgM hmgN hunb
    ((weightEquiv_iff _ _).mp heq).2

end StepV

end

end Ultradifferentiable

end Papers.arxiv_2401_10933
