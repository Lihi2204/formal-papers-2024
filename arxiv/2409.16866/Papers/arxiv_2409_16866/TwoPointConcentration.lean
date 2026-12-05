module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.TwoPointDecomposition
public import Mathlib.Probability.Independence.Basic

import PaperLib.Statistics.Nonparametric.KolmogorovSmirnovTail
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Point Measurability, Empirical CVaR Concentration, and Martingale Bounds

This module establishes Carathéodory joint measurability, product-law pushforward identification,
empirical CVaR expectation/second-moment/Kolmogorov–Smirnov concentration bounds, and causal
spherical martingale concentration on `twoPointSampleSpace` for Algorithm 2 in S. Wang, Z. Wang,
S. Hirche, and K. H. Johansson, *Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16866».measurable_twoPoint_slot_evals`,
  `Papers.«arxiv-2409.16866».measurable_twoPointSample_all`,
  `Papers.«arxiv-2409.16866».map_eq_twoPointProductMeasure`: joint measurability of trajectories,
  played queries, and dual empirical errors, plus pushforward law identification.
- `Papers.«arxiv-2409.16866».integral_twoPointSlotError_prod_le`,
  `Papers.«arxiv-2409.16866».integral_sq_twoPointSlotError_prod_le`,
  `Papers.«arxiv-2409.16866».integral_sqrt_sum_sq_twoPointSlotError_prod_le`,
  `Papers.«arxiv-2409.16866».measureReal_ks_twoPoint_prod_le`,
  `Papers.«arxiv-2409.16866».measureReal_ks_twoPoint_exists_prod_le`: product-space expectation,
  second-moment, Cauchy–Schwarz root-sum-of-squares, and dual-batch Kolmogorov–Smirnov confidence
  bounds for `twoPointSlotError` (`1 - γ / 2` across all `2 * T` queries).
- `Papers.«arxiv-2409.16866».twoPointMartTerm`,
  `Papers.«arxiv-2409.16866».twoPointMartTerm_meas_bdd_zero`,
  `Papers.«arxiv-2409.16866».integral_twoPointMartingale_prod_eq_zero`,
  `Papers.«arxiv-2409.16866».measureReal_twoPointMartingale_prod_ge_le`: causal spherical
  martingale zero-mean and Azuma–Hoeffding tail concentration (`1 - γ / 2`).

## Source correspondence

Supports `3two-point.tex` in `arXiv:2409.16866v3`:
- `3two-point.tex:105-123`: virtual filtration `\bar{\mathcal F}_\tau` and conditional
  independence on `twoPointSampleSpace`.
- `3two-point.tex:182-224` (`\label{eq:empirical error decomposition 2}`, `\label{eq:DKW 2}`,
  `\label{eq:DKW cvar mismatch 2}`): dual empirical CVaR residual and simultaneous `1 - γ / 2`
  DKW confidence bound across `2 * L_T ≤ 2 * T` query batches.
- `3two-point.tex:265-281` (`\label{eq:multi-update order 2}`): Cauchy–Schwarz coupling of
  squared empirical CVaR estimation errors.
- `3two-point.tex:283-304, 357-367` (`\label{eq:martingale difference 2}`,
  `\label{eq:direction martingale bound}`): conditional unbiasedness of the ideal two-point
  estimator and `1 - γ / 2` Azuma–Hoeffding martingale concentration.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set PaperLib
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Joint Measurability and Product-Law Identification -/

section MeasurabilityAndLaw

/-- Joint measurability of `virtualProjSeq`, `twoPointIterate`, `twoPointPlayedPlus`, and
`twoPointPlayedMinus` on `twoPointSampleSpace`. -/
theorem measurable_twoPoint_slot_evals {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {r δ α η : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X) :
    (∀ n ≤ totalArrivals delays, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (twoPointSlotGrad X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)) n)) ∧
    (∀ k ≤ T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointIterate X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) k)) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  set C := shrunkenSet X r δ
  have hC_cont := Optimization.continuous_convexProj (shrunkenSet_nonempty h0 r δ)
    (isClosed_shrunkenSet hX_cl r δ) (convex_shrunkenSet hX_conv r δ)
  have hJ_joint : ∀ t : Fin T, Measurable (fun p : ↥X × Ξ ↦ J t p.1.1 p.2) :=
    fun t ↦ measurable_cost_on_subtype hball hr (hJ_meas t) (hJ_lip t)
  have hemp : ∀ k, Measurable (empiricalCvar (m := k) α) :=
    fun k ↦ (lipschitzWith_empiricalCvar (m := k) hα).continuous.measurable
  have hu_val (s : Fin T) : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      ((w s).1 : EuclideanSpace ℝ (Fin d))) :=
    continuous_subtype_val.measurable.comp (measurable_pi_apply s).fst
  have hvirt : ∀ n ≤ totalArrivals delays, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      virtualProjSeq C η x₀ delays (twoPointSlotGrad X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)) n) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [measurable_const]
      | succ k =>
        have hk_lt : k < totalArrivals delays := Nat.lt_of_succ_le hn
        have hprev := ih k (Nat.lt_succ_self k) hk_lt.le
        set s := virtualToReal delays ⟨k, hk_lt⟩
        have hcum := cumArrivals_virtualToReal_le delays ⟨k, hk_lt⟩
        have hx_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
            twoPointIterate X r δ α η x₀ m delays J
              (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val) := by
          simp_rw [twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ _ s.isLt.le,
            ← twoPointSlotGrad_def]
          exact ih _ (Nat.lt_succ_of_le hcum) (hcum.trans hk_lt.le)
        have hxp_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
            twoPointPlayedPlus X r δ α η x₀ m delays J
              (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s) := by
          simp_rw [twoPointPlayedPlus_def]; exact hx_meas.add ((hu_val s).const_smul δ)
        have hxm_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
            twoPointPlayedMinus X r δ α η x₀ m delays J
              (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s) := by
          simp_rw [twoPointPlayedMinus_def]; exact hx_meas.sub ((hu_val s).const_smul δ)
        have hvals1 : Measurable (fun (w : twoPointSampleSpace d T Ξ m) (i : Fin (m s)) ↦
            J s (twoPointPlayedPlus X r δ α η x₀ m delays J (fun q ↦ (w q).1)
              (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s) ((w s).2.1 i)) :=
          measurable_pi_iff.mpr fun i ↦ (hJ_joint s).comp
            ((hxp_meas.subtype_mk (h := fun w ↦ twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr
              hδ0 hδr hx₀ m delays J _ _ _ s)).prodMk
              ((measurable_pi_apply i).comp (measurable_pi_apply s).snd.fst))
        have hvals2 : Measurable (fun (w : twoPointSampleSpace d T Ξ m) (i : Fin (m s)) ↦
            J s (twoPointPlayedMinus X r δ α η x₀ m delays J (fun q ↦ (w q).1)
              (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s) ((w s).2.2 i)) :=
          measurable_pi_iff.mpr fun i ↦ (hJ_joint s).comp
            ((hxm_meas.subtype_mk (h := fun w ↦ twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr
              hδ0 hδr hx₀ m delays J _ _ _ s)).prodMk
              ((measurable_pi_apply i).comp (measurable_pi_apply s).snd.snd))
        have hg_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
            twoPointSlotGrad X r δ α η x₀ m delays J
              (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s) := by
          simp_rw [twoPointSlotGrad_apply, twoPointGradEst_apply]
          exact (measurable_const.mul (((hemp _).comp hvals1).sub
            ((hemp _).comp hvals2))).smul (hu_val s)
        simp_rw [virtualProjSeq_succ_of_lt C η x₀ delays _ hk_lt]
        exact hC_cont.measurable.comp (hprev.sub (hg_meas.const_smul η))
  have hiter : ∀ k ≤ T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointIterate X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) k) := fun k hk ↦ by
    simp_rw [twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ _ hk,
      ← twoPointSlotGrad_def]
    exact hvirt _ (by rw [← cumArrivals_horizon]; exact cumArrivals_mono delays hk)
  refine ⟨hvirt, hiter, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [twoPointPlayedPlus_def]; exact (hiter t.val t.isLt.le).add ((hu_val t).const_smul δ)
  · simp_rw [twoPointPlayedMinus_def]; exact (hiter t.val t.isLt.le).sub ((hu_val t).const_smul δ)

/-- Full measurability suite on `twoPointSampleSpace`, including `cvarCost` at both played queries
and `twoPointSlotError`. -/
theorem measurable_twoPointSample_all {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U : ℝ}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r)
    (hδ0 : 0 ≤ δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ : Ξ, |J t x ξ| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X) :
    (∀ n ≤ totalArrivals delays, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (twoPointSlotGrad X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)) n)) ∧
    (∀ k ≤ T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointIterate X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) k)) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t))) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t))) ∧
    (∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointSlotError P X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) := by
  obtain ⟨hv, hi, hp, hm_neg⟩ := measurable_twoPoint_slot_evals (η := η) hX_cl hX_conv hball hr
    hδ0 hδr hα hx₀ m delays hJ_meas hJ_lip
  obtain ⟨hC_lip, _⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  have hJ_sub : ∀ t : Fin T, Measurable (fun p : ↥X × Ξ ↦ J t p.1.1 p.2) :=
    fun t ↦ measurable_cost_on_subtype hball hr (hJ_meas t) (hJ_lip t)
  have hemp : ∀ k, Measurable (empiricalCvar (m := k) α) :=
    fun k ↦ (lipschitzWith_empiricalCvar (m := k) hα).continuous.measurable
  have hcP : ∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) := fun t ↦
    ((hC_lip t).continuousOn.comp_continuous continuous_subtype_val
      (fun x : ↥X ↦ x.2)).measurable.comp
      ((hp t).subtype_mk (h := fun w ↦ twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr hδ0 hδr
        hx₀ m delays J _ _ _ t))
  have hcM : ∀ t : Fin T, Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) := fun t ↦
    ((hC_lip t).continuousOn.comp_continuous continuous_subtype_val
      (fun x : ↥X ↦ x.2)).measurable.comp
      ((hm_neg t).subtype_mk (h := fun w ↦ twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr
        hδ0 hδr hx₀ m delays J _ _ _ t))
  refine ⟨hv, hi, hp, hm_neg, hcP, hcM, fun t ↦ ?_⟩
  simp_rw [twoPointSlotError_apply]
  have hv1 : Measurable (fun (w : twoPointSampleSpace d T Ξ m) (i : Fin (m t)) ↦
      J t (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) ((w t).2.1 i)) :=
    measurable_pi_iff.mpr fun i ↦ (hJ_sub t).comp
      (((hp t).subtype_mk (h := fun w ↦ twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr hδ0 hδr
        hx₀ m delays J _ _ _ t)).prodMk
        ((measurable_pi_apply i).comp (measurable_pi_apply t).snd.fst))
  have hv2 : Measurable (fun (w : twoPointSampleSpace d T Ξ m) (i : Fin (m t)) ↦
      J t (twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) ((w t).2.2 i)) :=
    measurable_pi_iff.mpr fun i ↦ (hJ_sub t).comp
      (((hm_neg t).subtype_mk (h := fun w ↦ twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr
        hδ0 hδr hx₀ m delays J _ _ _ t)).prodMk
        ((measurable_pi_apply i).comp (measurable_pi_apply t).snd.snd))
  exact (continuous_abs.measurable.comp (((hemp _).comp hv1).sub (hcP t))).add
    (continuous_abs.measurable.comp (((hemp _).comp hv2).sub (hcM t)))

/-- Pushforward of an abstract probability space with independent uniform-sphere directions and
independent dual i.i.d. noise batches agrees with `twoPointProductMeasure`. -/
theorem map_eq_twoPointProductMeasure {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {m : Fin T → ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep :
      ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    μ.map (fun ω (t : Fin T) ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) = twoPointProductMeasure d P m := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hm1 : ∀ t, Measurable (fun ω ↦ ξ₁ ω t) := fun t ↦ measurable_pi_iff.mpr (hξ₁_meas t)
  have hm2 : ∀ t, Measurable (fun ω ↦ ξ₂ ω t) := fun t ↦ measurable_pi_iff.mpr (hξ₂_meas t)
  have hm12 : ∀ t, Measurable (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) := fun t ↦ (hm1 t).prodMk (hm2 t)
  have hslot_m : ∀ t, Measurable (fun ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) :=
    fun t ↦ (hu_meas t).prodMk (hm12 t)
  have hpi := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun t ↦ (hslot_m t).aemeasurable)).mp hslot_indep
  rw [twoPointProductMeasure_def]; refine hpi.trans (congrArg Measure.pi (funext fun t ↦ ?_))
  have hlaw1 : μ.map (fun ω ↦ ξ₁ ω t) = Measure.pi (fun _ : Fin (m t) ↦ P) :=
    ((ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (hξ₁_meas t i).aemeasurable)).mp (hξ₁_indep t)).trans
      (congrArg Measure.pi (funext (hξ₁_law t)))
  have hlaw2 : μ.map (fun ω ↦ ξ₂ ω t) = Measure.pi (fun _ : Fin (m t) ↦ P) :=
    ((ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (hξ₂_meas t i).aemeasurable)).mp (hξ₂_indep t)).trans
      (congrArg Measure.pi (funext (hξ₂_law t)))
  have hlaw12 : μ.map (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) =
      (Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hm1 t).aemeasurable (hm2 t).aemeasurable).mp (hbatch_indep t), hlaw1, hlaw2]
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (hu_meas t).aemeasurable (hm12 t).aemeasurable).mp (hu_batch_indep t), hu_law t, hlaw12]

end MeasurabilityAndLaw

/-! ### 2. Product-Space Empirical CVaR Concentration Bounds -/

section EmpiricalCvarConcentration

private lemma twoPointSample_update_proj {d T : ℕ} {Ξ : Type*} {m : Fin T → ℕ}
    (w : twoPointSampleSpace d T Ξ m) (s : Fin T) (z : twoPointSlotSpace d Ξ (m s)) :
    (fun q ↦ (Function.update w s z q).1) = Function.update (fun q ↦ (w q).1) s z.1 ∧
    (fun q ↦ (Function.update w s z q).2.1) = Function.update (fun q ↦ (w q).2.1) s z.2.1 ∧
    (fun q ↦ (Function.update w s z q).2.2) = Function.update (fun q ↦ (w q).2.2) s z.2.2 := by
  refine ⟨funext fun q ↦ ?_, funext fun q ↦ ?_, funext fun q ↦ ?_⟩ <;>
    by_cases hq : q = s <;>
    [ (subst hq; simp); simp [hq]; (subst hq; simp); simp [hq]; (subst hq; simp); simp [hq] ]

private lemma integral_twoPoint_prod_slot_le {d n : ℕ} (hd : 1 ≤ d) {Ξ : Type*}
    [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P] {m : Fin (n + 1) → ℕ}
    (t : Fin (n + 1)) {f : twoPointSampleSpace d (n + 1) Ξ m → ℝ} (B C : ℝ)
    (hf_meas : Measurable f) (hf_bd : ∀ w, |f w| ≤ B) (hf_nn : ∀ w, 0 ≤ f w)
    (hslice : ∀ (w : ∀ j : Fin n, twoPointSlotSpace d Ξ (m (t.succAbove j)))
        (ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∫ p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ),
          f ((MeasurableEquiv.piFinSuccAbove
            (fun r' ↦ twoPointSlotSpace d Ξ (m r')) t).symm ((ut, p), w))
          ∂((Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P)) ≤ C) :
    ∫ w : twoPointSampleSpace d (n + 1) Ξ m, f w ∂twoPointProductMeasure d P m ≤ C := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let αSlot : Fin (n + 1) → Type _ := fun r' ↦ twoPointSlotSpace d Ξ (m r')
  let νSlot : ∀ r' : Fin (n + 1), Measure (αSlot r') := fun r' ↦
    μS.prod ((Measure.pi fun _ : Fin (m r') ↦ P).prod (Measure.pi fun _ : Fin (m r') ↦ P))
  have _ (r' : Fin (n + 1)) : IsProbabilityMeasure (νSlot r') := by dsimp [νSlot]; infer_instance
  let μBatch2 := (Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P)
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  rw [twoPointProductMeasure_def]
  refine integral_piFinSuccAbove_slot_le νSlot t B C hf_meas hf_bd hf_nn fun w ↦ ?_
  have hint_zt : Integrable (fun zt : αSlot t ↦ f (e.symm (zt, w))) (μS.prod μBatch2) :=
    Integrable.of_bound
      ((hf_meas.comp e.symm.measurable).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun zt ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)
  rw [show νSlot t = μS.prod μBatch2 from rfl, integral_prod _ hint_zt]
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ut ↦
    integral_nonneg fun _ ↦ hf_nn _) (integrable_const _)
    (Filter.Eventually.of_forall (hslice w))).trans_eq (by simp [probReal_univ])

private lemma twoPointPlayed_piFinSuccAbove_const {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin (n + 1) → ℕ)
    (J : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (t : Fin (n + 1)) (ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (p p₀ : (Fin (m t) → Ξ) × (Fin (m t) → Ξ))
    (w : ∀ j : Fin n, twoPointSlotSpace d Ξ (m (t.succAbove j))) :
    let e := MeasurableEquiv.piFinSuccAbove (fun q ↦ twoPointSlotSpace d Ξ (m q)) t
    twoPointPlayedPlus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p), w) r').1)
      (fun r' ↦ (e.symm ((ut, p), w) r').2.1) (fun r' ↦ (e.symm ((ut, p), w) r').2.2) t =
    twoPointPlayedPlus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p₀), w) r').1)
      (fun r' ↦ (e.symm ((ut, p₀), w) r').2.1) (fun r' ↦ (e.symm ((ut, p₀), w) r').2.2) t ∧
    twoPointPlayedMinus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p), w) r').1)
      (fun r' ↦ (e.symm ((ut, p), w) r').2.1) (fun r' ↦ (e.symm ((ut, p), w) r').2.2) t =
    twoPointPlayedMinus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p₀), w) r').1)
      (fun r' ↦ (e.symm ((ut, p₀), w) r').2.1)
      (fun r' ↦ (e.symm ((ut, p₀), w) r').2.2) t := by
  intro e
  have hupd := piFinSuccAbove_symm_eq_update
    (α := fun q ↦ twoPointSlotSpace d Ξ (m q)) t (ut, p) (ut, p₀) w
  change e.symm ((ut, p), w) = Function.update (e.symm ((ut, p₀), w)) t (ut, p) at hupd
  have ⟨hu_eq, h1_eq, h2_eq⟩ := twoPointSample_update_proj (e.symm ((ut, p₀), w)) t (ut, p)
  have hut : (e.symm ((ut, p), w) t).1 = ut :=
    congrArg (fun q : twoPointSlotSpace d Ξ (m t) × _ ↦ q.1.1)
      (e.apply_symm_apply ((ut, p), w))
  have hu₀ : (e.symm ((ut, p₀), w) t).1 = ut :=
    congrArg (fun q : twoPointSlotSpace d Ξ (m t) × _ ↦ q.1.1)
      (e.apply_symm_apply ((ut, p₀), w))
  have hiter : twoPointIterate X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p), w) r').1)
      (fun r' ↦ (e.symm ((ut, p), w) r').2.1) (fun r' ↦ (e.symm ((ut, p), w) r').2.2) t.val =
      twoPointIterate X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p₀), w) r').1)
        (fun r' ↦ (e.symm ((ut, p₀), w) r').2.1)
        (fun r' ↦ (e.symm ((ut, p₀), w) r').2.2) t.val := by
    rw [hupd, hu_eq, h1_eq, h2_eq]
    exact twoPointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ _ t ut p.1 p.2
      (Nat.le_add_right _ _) t.isLt.le
  constructor <;> simp only [twoPointPlayedPlus_def, twoPointPlayedMinus_def, hiter, hut, hu₀]

private lemma integral_batch_empErr_le {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {α U : ℝ} (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {f : Ξ → ℝ}
    (hf_meas : Measurable f) (hf_bound : ∀ ξ₀ : Ξ, |f ξ₀| ≤ U) :
    ∫ ξt : Fin k → Ξ, |empiricalCvar α (fun i ↦ f (ξt i)) - cvar P α f|
      ∂Measure.pi (fun _ : Fin k ↦ P) ≤ (8 * U / α) / Real.sqrt (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μBatch : Measure (Fin k → Ξ) := Measure.pi fun _ : Fin k ↦ P
  have hf_map : μBatch.map (fun ξt i ↦ f (ξt i)) = Measure.pi fun _ : Fin k ↦ P.map f :=
    Measure.pi_map_pi fun _ ↦ hf_meas.aemeasurable
  have hf_isProb : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr ‹_›
  have hm_meas : Measurable (fun (ξt : Fin k → Ξ) (i : Fin k) ↦ f (ξt i)) :=
    measurable_pi_iff.mpr fun i ↦ hf_meas.comp (measurable_pi_apply i)
  have hks : ∫ ξt : Fin k → Ξ, (2 * U / α) * ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ f (ξt i)) : Measure ℝ)
      (P.map f) ∂μBatch ≤ (8 * U / α) / Real.sqrt (k : ℝ) := by
    rw [integral_const_mul, ← integral_map hm_meas.aemeasurable
        (ProbabilityTheory.measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype
          (κ := Fin k) (P.map f)).aestronglyMeasurable, hf_map]
    have hle := ProbabilityTheory.integral_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le
      (κ := Fin k) (P.map f)
    rw [Fintype.card_fin] at hle
    exact (mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) hα.1.le)).trans_eq (by ring)
  refine (integral_mono ?_ ?_ fun ξt ↦ ?_).trans hks
  · refine Integrable.of_bound (continuous_abs.measurable.comp
      (((lipschitzWith_empiricalCvar (m := k) hα).continuous.measurable.comp hm_meas).sub
        measurable_const)).aestronglyMeasurable (2 * U) (Filter.Eventually.of_forall fun ξt ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_empiricalCvar_le hk hα (fun i ↦ hf_bound (ξt i))
    have h2 := abs_cvar_le (P := P) hU hα hf_meas.aemeasurable
      (Filter.Eventually.of_forall hf_bound)
    exact (abs_sub _ _).trans (by linarith)
  · exact (Integrable.of_bound
      ((ProbabilityTheory.measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype
        (P.map f)).comp hm_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξt ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (ProbabilityTheory.kolmogorovSmirnovDist_nonneg _ _)]
        exact ProbabilityTheory.kolmogorovSmirnovDist_le_one _ _)).const_mul _
  · have hsub := abs_empiricalCvar_sub_cvar_le (P := P) hk hα hf_meas.aemeasurable hf_bound ξt
    rwa [empiricalSampleMeasure_of_pos hk] at hsub

private lemma measureReal_batch_empErr_gt_le {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {α U δ_KS : ℝ} (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hδ : δ_KS ∈ Set.Ioc 0 1)
    {f : Ξ → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ ξ₀ : Ξ, |f ξ₀| ≤ U) :
    (Measure.pi fun _ : Fin k ↦ P).real
      {ξt : Fin k → Ξ |
        (18 * U / α) * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ))) <
          |empiricalCvar α (fun i ↦ f (ξt i)) - cvar P α f|} ≤ δ_KS := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μBatch : Measure (Fin k → Ξ) := Measure.pi fun _ : Fin k ↦ P
  let thr : ℝ := (18 * U / α) * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ)))
  have hsub : {ξt : Fin k → Ξ | thr < |empiricalCvar α (fun i ↦ f (ξt i)) - cvar P α f|} ⊆
      {ξt : Fin k → Ξ |
        9 * Real.sqrt (Real.log (2 / δ_KS) / (2 * (Fintype.card (Fin k) : ℝ))) ≤
          ProbabilityTheory.kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ f (ξt i)) : Measure ℝ)
            (P.map f)} := by
    intro ξt hξt
    change thr < |empiricalCvar α (fun i ↦ f (ξt i)) - cvar P α f| at hξt
    change 9 * Real.sqrt (Real.log (2 / δ_KS) / (2 * (Fintype.card (Fin k) : ℝ))) ≤ _
    have hcvar := abs_empiricalCvar_sub_cvar_le (P := P) hk hα hf_meas.aemeasurable hf_bound ξt
    rw [empiricalSampleMeasure_of_pos hk] at hcvar
    rw [Fintype.card_fin]
    by_cases hU0 : U = 0
    · subst hU0; dsimp only [thr] at hξt
      simp only [mul_zero, zero_div, zero_mul] at hξt hcvar; linarith
    · have h2U_pos : 0 < 2 * U / α :=
        div_pos (mul_pos zero_lt_two (lt_of_le_of_ne hU (Ne.symm hU0))) hα.1
      have hlt : (2 * U / α) *
          (9 * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ)))) <
          (2 * U / α) * ProbabilityTheory.kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ f (ξt i)) : Measure ℝ)
            (P.map f) :=
        ((show (2 * U / α) * (9 * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ)))) = thr by
          dsimp only [thr]; ring).trans_lt hξt).trans_le hcvar
      exact le_of_lt ((mul_lt_mul_iff_right₀ h2U_pos).mp hlt)
  refine (measureReal_mono hsub).trans ?_
  have hX_meas (i : Fin k) : Measurable (fun ξt : Fin k → Ξ ↦ f (ξt i)) :=
    hf_meas.comp (measurable_pi_apply i)
  have hX_indep : ProbabilityTheory.iIndepFun (fun i (ξt : Fin k → Ξ) ↦ f (ξt i)) μBatch :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ P) (X := fun _ ↦ f)
      fun _ ↦ hf_meas.aemeasurable
  have hX_map (i : Fin k) : μBatch.map (fun ξt ↦ f (ξt i)) = P.map f := by
    change Measure.map (f ∘ fun ξt : Fin k → Ξ ↦ ξt i) μBatch = _
    rw [← Measure.map_map hf_meas (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin k ↦ P) i).map_eq]
  exact ProbabilityTheory.measureReal_kolmogorovSmirnovDist_rv_ge_sqrt_log_le
    hX_meas hX_indep hX_map hδ

/-- Product-space expectation bound for the slot-`t` dual empirical CVaR estimation error:
`𝔼[twoPointSlotError ... t] ≤ (16 U / α) / √(m t)`. -/
theorem integral_twoPointSlotError_prod_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (t : Fin T) :
    ∫ w : twoPointSampleSpace d T Ξ m,
        twoPointSlotError P X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t
        ∂twoPointProductMeasure d P m ≤
      (16 * U / α) / Real.sqrt (m t : ℝ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos t).ne'; subst hn
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty (Fin (m t)) := ⟨⟨0, hm_pos t⟩⟩
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  refine integral_twoPoint_prod_slot_le hd t (4 * U) ((16 * U / α) / Real.sqrt (m t : ℝ))
    (hm.2.2.2.2.2.2 t)
    (fun w ↦ by
      rw [abs_of_nonneg (twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t)]
      exact twoPointSlotError_le_four_mul hX_cl hX_conv hball hr hδ0.le hδr hα hU hx₀ m delays
        hm_pos hJ_meas hJ_bound _ _ _ t)
    (fun w ↦ twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t) fun w ut ↦ ?_
  let αSlot : Fin (n + 1) → Type _ := fun r' ↦ twoPointSlotSpace d Ξ (m r')
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  let μBatch : Measure (Fin (m t) → Ξ) := Measure.pi fun _ : Fin (m t) ↦ P
  let ξ₀ : Fin (m t) → Ξ := fun _ ↦ Classical.arbitrary Ξ
  let zP := twoPointPlayedPlus X r δ α η x₀ m delays J
    (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').1)
    (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.1)
    (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.2) t
  let zM := twoPointPlayedMinus X r δ α η x₀ m delays J
    (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').1)
    (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.1)
    (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.2) t
  have hzP : zP ∈ X := twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays J
    _ _ _ t
  have hzM : zM ∈ X := twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays J
    _ _ _ t
  let err1 : (Fin (m t) → Ξ) → ℝ := fun ξ₁t ↦
    |empiricalCvar α (fun i ↦ J t zP (ξ₁t i)) - cvarCost P α (J t) zP|
  let err2 : (Fin (m t) → Ξ) → ℝ := fun ξ₂t ↦
    |empiricalCvar α (fun i ↦ J t zM (ξ₂t i)) - cvarCost P α (J t) zM|
  have hfn : (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦
      twoPointSlotError P X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, p), w) r').1)
        (fun r' ↦ (e.symm ((ut, p), w) r').2.1) (fun r' ↦ (e.symm ((ut, p), w) r').2.2) t) =
      fun p ↦ err1 p.1 + err2 p.2 := by
    ext p
    have hconst := twoPointPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut p (ξ₀, ξ₀) w
    have hcomp := e.apply_symm_apply ((ut, p), w)
    have hp1 : (e.symm ((ut, p), w) t).2.1 = p.1 :=
      congrArg (fun q : αSlot t × _ ↦ q.1.2.1) hcomp
    have hp2 : (e.symm ((ut, p), w) t).2.2 = p.2 :=
      congrArg (fun q : αSlot t × _ ↦ q.1.2.2) hcomp
    dsimp only [err1, err2, zP, zM]
    rw [twoPointSlotError_apply, hconst.1, hconst.2, hp1, hp2]
  have hm1 : Measurable (fun ξ₁t : Fin (m t) → Ξ ↦ err1 ξ₁t) := continuous_abs.measurable.comp
    (((lipschitzWith_empiricalCvar (m := m t) hα).continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (hJ_meas t zP hzP).comp (measurable_pi_apply i))).sub
      measurable_const)
  have hm2 : Measurable (fun ξ₂t : Fin (m t) → Ξ ↦ err2 ξ₂t) := continuous_abs.measurable.comp
    (((lipschitzWith_empiricalCvar (m := m t) hα).continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (hJ_meas t zM hzM).comp (measurable_pi_apply i))).sub
      measurable_const)
  have hi1 : Integrable (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦ err1 p.1)
      (μBatch.prod μBatch) :=
    Integrable.of_bound (hm1.comp measurable_fst).aestronglyMeasurable (2 * U)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := abs_empiricalCvar_le (hm_pos t) hα (fun i ↦ hJ_bound t zP hzP (p.1 i))
        have h2 := abs_cvarCost_le (P := P) hU hα (hJ_meas t zP hzP).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t zP hzP))
        exact (abs_sub _ _).trans (by linarith))
  have hi2 : Integrable (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦ err2 p.2)
      (μBatch.prod μBatch) :=
    Integrable.of_bound (hm2.comp measurable_snd).aestronglyMeasurable (2 * U)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := abs_empiricalCvar_le (hm_pos t) hα (fun i ↦ hJ_bound t zM hzM (p.2 i))
        have h2 := abs_cvarCost_le (P := P) hU hα (hJ_meas t zM hzM).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t zM hzM))
        exact (abs_sub _ _).trans (by linarith))
  rw [hfn, integral_add hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]
  simp only [integral_const, probReal_univ, one_smul]
  have hb1 := integral_batch_empErr_le (P := P) (hm_pos t) hα hU (hJ_meas t zP hzP)
    (hJ_bound t zP hzP)
  have hb2 := integral_batch_empErr_le (P := P) (hm_pos t) hα hU (hJ_meas t zM hzM)
    (hJ_bound t zM hzM)
  rw [← cvarCost_apply] at hb1 hb2
  calc (∫ x, err1 x ∂μBatch) + ∫ y, err2 y ∂μBatch
      ≤ (8 * U / α) / Real.sqrt (m t : ℝ) + (8 * U / α) / Real.sqrt (m t : ℝ) :=
        add_le_add hb1 hb2
    _ = (16 * U / α) / Real.sqrt (m t : ℝ) := by ring

/-- Product-space second-moment bound for the slot-`t` dual empirical CVaR estimation error:
`𝔼[(twoPointSlotError ... t)²] ≤ (64 U² / α) / √(m t)`. -/
theorem integral_sq_twoPointSlotError_prod_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (t : Fin T) :
    ∫ w : twoPointSampleSpace d T Ξ m,
        twoPointSlotError P X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t ^ 2
        ∂twoPointProductMeasure d P m ≤
      (64 * U ^ 2 / α) / Real.sqrt (m t : ℝ) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let ℙ₂ := twoPointProductMeasure d P m
  have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  let err : twoPointSampleSpace d T Ξ m → ℝ := fun w ↦
    twoPointSlotError P X r δ α η x₀ m delays J
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t
  have herr_nn (w) : 0 ≤ err w := twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t
  have herr_le (w) : err w ≤ 4 * U :=
    twoPointSlotError_le_four_mul hX_cl hX_conv hball hr hδ0.le hδr hα hU hx₀ m delays hm_pos
      hJ_meas hJ_bound _ _ _ t
  have hi_err : Integrable err ℙ₂ :=
    Integrable.of_bound (hm.2.2.2.2.2.2 t).aestronglyMeasurable (4 * U)
      (Filter.Eventually.of_forall fun w ↦ by rw [Real.norm_of_nonneg (herr_nn w)]; exact herr_le w)
  have hi_sq : Integrable (fun w ↦ err w ^ 2) ℙ₂ :=
    Integrable.of_bound ((hm.2.2.2.2.2.2 t).pow_const 2).aestronglyMeasurable ((4 * U) ^ 2)
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (herr_nn w) (herr_le w) 2)
  calc ∫ w, err w ^ 2 ∂ℙ₂
      ≤ ∫ w, (4 * U) * err w ∂ℙ₂ :=
        integral_mono hi_sq (hi_err.const_mul (4 * U)) fun w ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (herr_le w) (herr_nn w)
    _ = (4 * U) * ∫ w, err w ∂ℙ₂ := integral_const_mul _ _
    _ ≤ (4 * U) * ((16 * U / α) / Real.sqrt (m t : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (integral_twoPointSlotError_prod_le hd hX_conv hX_cl hball hr hδ0 hδr hα hU hx₀
            hm_pos hJ_meas hJ_bound hJ_lip t)
          (by positivity)
    _ = (64 * U ^ 2 / α) / Real.sqrt (m t : ℝ) := by ring

/-- Product-space Cauchy–Schwarz expectation bound for the Euclidean norm of the slotwise dual
empirical CVaR estimation errors across `t : Fin T`:
`𝔼[√(∑ t, twoPointSlotError ... t ^ 2)] ≤ √(∑ t, (64 U² / α) / √(m t))`. -/
theorem integral_sqrt_sum_sq_twoPointSlotError_prod_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    ∫ w : twoPointSampleSpace d T Ξ m,
        Real.sqrt (∑ t : Fin T,
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t ^ 2)
        ∂twoPointProductMeasure d P m ≤
      Real.sqrt (∑ t : Fin T, (64 * U ^ 2 / α) / Real.sqrt (m t : ℝ)) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let ℙ₂ := twoPointProductMeasure d P m
  have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  let err (t : Fin T) (w : twoPointSampleSpace d T Ξ m) : ℝ :=
    twoPointSlotError P X r δ α η x₀ m delays J
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t
  have herr_nn (t : Fin T) (w) : 0 ≤ err t w :=
    twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t
  have herr_le (t : Fin T) (w) : err t w ≤ 4 * U :=
    twoPointSlotError_le_four_mul hX_cl hX_conv hball hr hδ0.le hδr hα hU hx₀ m delays hm_pos
      hJ_meas hJ_bound _ _ _ t
  have hi_sq (t : Fin T) : Integrable (fun w ↦ err t w ^ 2) ℙ₂ :=
    Integrable.of_bound ((hm.2.2.2.2.2.2 t).pow_const 2).aestronglyMeasurable ((4 * U) ^ 2)
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (herr_nn t w) (herr_le t w) 2)
  let sumSq (w : twoPointSampleSpace d T Ξ m) : ℝ := ∑ t : Fin T, err t w ^ 2
  have hsumSq_nn (w) : 0 ≤ sumSq w := Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have hsumSq_le (w) : sumSq w ≤ (T : ℝ) * (4 * U) ^ 2 := by
    calc sumSq w
        ≤ ∑ _t : Fin T, (4 * U) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (herr_nn t w) (herr_le t w) 2
      _ = (T : ℝ) * (4 * U) ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsumSq_int : Integrable sumSq ℙ₂ := integrable_finsetSum Finset.univ fun t _ ↦ hi_sq t
  have hsqrt_int : Integrable (fun w ↦ Real.sqrt (sumSq w)) ℙ₂ :=
    Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun t _ ↦
        (hm.2.2.2.2.2.2 t).pow_const 2).sqrt).aestronglyMeasurable
      (Real.sqrt ((T : ℝ) * (4 * U) ^ 2))
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hsumSq_le w))
  let E : ℝ := ∫ w, Real.sqrt (sumSq w) ∂ℙ₂
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hvar : 0 ≤ ∫ w, (sumSq w - 2 * E * Real.sqrt (sumSq w) + E ^ 2) ∂ℙ₂ :=
    integral_nonneg fun w ↦ by
      have hsq : (Real.sqrt (sumSq w) - E) ^ 2 = sumSq w - 2 * E * Real.sqrt (sumSq w) + E ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (hsumSq_nn w)]; ring
      rw [← hsq]; exact sq_nonneg _
  rw [integral_add (f := fun w ↦ sumSq w - 2 * E * Real.sqrt (sumSq w)) (g := fun _ ↦ E ^ 2)
      (hsumSq_int.sub (hsqrt_int.const_mul (2 * E))) (integrable_const _),
    integral_sub (f := sumSq) (g := fun w ↦ 2 * E * Real.sqrt (sumSq w))
      hsumSq_int (hsqrt_int.const_mul (2 * E)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
  have hE_sq : E ^ 2 ≤ ∫ w, sumSq w ∂ℙ₂ := by
    change 0 ≤ (∫ w, sumSq w ∂ℙ₂) - 2 * E * E + E ^ 2 at hvar; linarith
  have hint_sum_le : (∫ w, sumSq w ∂ℙ₂) ≤ ∑ t : Fin T, (64 * U ^ 2 / α) / Real.sqrt (m t : ℝ) := by
    rw [integral_finsetSum Finset.univ fun t _ ↦ hi_sq t]
    exact Finset.sum_le_sum fun t _ ↦
      integral_sq_twoPointSlotError_prod_le hd hX_conv hX_cl hball hr hδ0 hδr hα hU hx₀ hm_pos
        hJ_meas hJ_bound hJ_lip t
  exact (Real.sqrt_sq hE_nn).symm.trans_le (Real.sqrt_le_sqrt (hE_sq.trans hint_sum_le))

/-- Product-space Kolmogorov–Smirnov confidence bound at real slot `t`: allocating `γ / (4 * T)`
to each of the `2 * T` empirical CVaR queries, the dual-batch residual `twoPointSlotError` at slot
`t` exceeds `(36 * U / α) * √(log (8 * T / γ) / (2 * m t))` with probability at most
`γ / (2 * T)`. -/
theorem measureReal_ks_twoPoint_prod_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U γ : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hγ : γ ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ shrunkenSet X r δ) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (t : Fin T) :
    (twoPointProductMeasure d P m).real
      {w : twoPointSampleSpace d T Ξ m |
        (36 * U / α) * Real.sqrt (Real.log (8 * (T : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t} ≤
      γ / (2 * (T : ℝ)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos t).ne'; subst hn
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty (Fin (m t)) := ⟨⟨0, hm_pos t⟩⟩
  let ℙ₂ := twoPointProductMeasure d P m
  have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  have hJ_sub := measurable_cost_on_subtype hball hr (hJ_meas t) (hJ_lip t)
  have hemp : Measurable (empiricalCvar (m := m t) α) :=
    (lipschitzWith_empiricalCvar (m := m t) hα).continuous.measurable
  let errP : twoPointSampleSpace d (n + 1) Ξ m → ℝ := fun w ↦
    |empiricalCvar α (fun i ↦ J t (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) ((w t).2.1 i)) -
      cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)|
  let errM : twoPointSampleSpace d (n + 1) Ξ m → ℝ := fun w ↦
    |empiricalCvar α (fun i ↦ J t (twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) ((w t).2.2 i)) -
      cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)|
  have herrP_meas : Measurable errP := by
    have hv1 : Measurable (fun (w : twoPointSampleSpace d (n + 1) Ξ m) (i : Fin (m t)) ↦
        J t (twoPointPlayedPlus X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) ((w t).2.1 i)) :=
      measurable_pi_iff.mpr fun i ↦ hJ_sub.comp
        (((hm.2.2.1 t).subtype_mk (h := fun w ↦ twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr
          hδ0.le hδr hx₀ m delays J _ _ _ t)).prodMk
          ((measurable_pi_apply i).comp (measurable_pi_apply t).snd.fst))
    exact continuous_abs.measurable.comp ((hemp.comp hv1).sub (hm.2.2.2.2.1 t))
  have herrM_meas : Measurable errM := by
    have hv2 : Measurable (fun (w : twoPointSampleSpace d (n + 1) Ξ m) (i : Fin (m t)) ↦
        J t (twoPointPlayedMinus X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) ((w t).2.2 i)) :=
      measurable_pi_iff.mpr fun i ↦ hJ_sub.comp
        (((hm.2.2.2.1 t).subtype_mk (h := fun w ↦ twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr
          hδ0.le hδr hx₀ m delays J _ _ _ t)).prodMk
          ((measurable_pi_apply i).comp (measurable_pi_apply t).snd.snd))
    exact continuous_abs.measurable.comp ((hemp.comp hv2).sub (hm.2.2.2.2.2.1 t))
  let thr1 : ℝ :=
    (18 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
  have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hT_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hδ_KS : γ / (4 * ((n + 1 : ℕ) : ℝ)) ∈ Set.Ioc 0 1 :=
    ⟨div_pos hγ.1 (by positivity), (div_le_one (by positivity)).mpr (by nlinarith [hγ.2, hT_ge1])⟩
  have hlog_eq : 2 / (γ / (4 * ((n + 1 : ℕ) : ℝ))) = 8 * ((n + 1 : ℕ) : ℝ) / γ := by
    field_simp [hT_pos.ne', hγ.1.ne']; ring
  let αSlot : Fin (n + 1) → Type _ := fun r' ↦ twoPointSlotSpace d Ξ (m r')
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  let μBatch : Measure (Fin (m t) → Ξ) := Measure.pi fun _ : Fin (m t) ↦ P
  let ξ₀ : Fin (m t) → Ξ := fun _ ↦ Classical.arbitrary Ξ
  have htailP : ℙ₂.real {w | thr1 < errP w} ≤ γ / (4 * ((n + 1 : ℕ) : ℝ)) := by
    let S : Set (twoPointSampleSpace d (n + 1) Ξ m) := {w | thr1 < errP w}
    have hS : MeasurableSet S := measurableSet_lt measurable_const herrP_meas
    rw [← MeasureTheory.integral_indicator_one hS]
    refine (integral_twoPoint_prod_slot_le hd t 1 (γ / (4 * ((n + 1 : ℕ) : ℝ)))
      (measurable_one.indicator hS)
      (fun w ↦ by
        have hind_nn : 0 ≤ S.indicator (1 : twoPointSampleSpace d (n + 1) Ξ m → ℝ) w :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
        rw [abs_of_nonneg hind_nn]
        by_cases hw : w ∈ S <;> simp [hw])
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun w ut ↦ ?_).trans_eq rfl
    let zP := twoPointPlayedPlus X r δ α η x₀ m delays J
      (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').1)
      (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.1)
      (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.2) t
    have hzP : zP ∈ X := twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays
      J _ _ _ t
    let S_slice : Set (Fin (m t) → Ξ) :=
      {ξ₁t | thr1 < |empiricalCvar α (fun i ↦ J t zP (ξ₁t i)) - cvarCost P α (J t) zP|}
    have hS_slice : MeasurableSet S_slice := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hemp.comp (measurable_pi_iff.mpr fun i ↦
        (hJ_meas t zP hzP).comp (measurable_pi_apply i))).sub measurable_const))
    have hind_eq : (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦
        S.indicator (1 : twoPointSampleSpace d (n + 1) Ξ m → ℝ) (e.symm ((ut, p), w))) =
        fun p ↦ S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) p.1 := by
      ext p
      have hc := (twoPointPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut p
        (ξ₀, ξ₀) w).1
      have hp1 : (e.symm ((ut, p), w) t).2.1 = p.1 :=
        congrArg (fun q : αSlot t × _ ↦ q.1.2.1) (e.apply_symm_apply ((ut, p), w))
      simp only [S, S_slice, Set.indicator_apply, Set.mem_ofPred_eq, errP, hp1]
      dsimp only [zP, e, αSlot]; rw [hc]; simp only [Pi.one_apply]
    have hint_sl : Integrable (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦
        S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) p.1) (μBatch.prod μBatch) :=
      Integrable.of_bound
        ((measurable_one.indicator hS_slice).comp measurable_fst).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          have hind_nn : 0 ≤ S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) p.1 :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.1
          rw [Real.norm_of_nonneg hind_nn]
          by_cases hp : p.1 ∈ S_slice <;> simp [hp])
    rw [hind_eq, integral_prod _ hint_sl]
    simp only [integral_const, probReal_univ, one_smul]
    rw [MeasureTheory.integral_indicator_one hS_slice]
    have hks := measureReal_batch_empErr_gt_le (P := P) (hm_pos t) hα hU hδ_KS (hJ_meas t zP hzP)
      (hJ_bound t zP hzP)
    rwa [hlog_eq, ← cvarCost_apply] at hks
  have htailM : ℙ₂.real {w | thr1 < errM w} ≤ γ / (4 * ((n + 1 : ℕ) : ℝ)) := by
    let S : Set (twoPointSampleSpace d (n + 1) Ξ m) := {w | thr1 < errM w}
    have hS : MeasurableSet S := measurableSet_lt measurable_const herrM_meas
    rw [← MeasureTheory.integral_indicator_one hS]
    refine (integral_twoPoint_prod_slot_le hd t 1 (γ / (4 * ((n + 1 : ℕ) : ℝ)))
      (measurable_one.indicator hS)
      (fun w ↦ by
        have hind_nn : 0 ≤ S.indicator (1 : twoPointSampleSpace d (n + 1) Ξ m → ℝ) w :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
        rw [abs_of_nonneg hind_nn]
        by_cases hw : w ∈ S <;> simp [hw])
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun w ut ↦ ?_).trans_eq rfl
    let zM := twoPointPlayedMinus X r δ α η x₀ m delays J
      (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').1)
      (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.1)
      (fun r' ↦ (e.symm ((ut, (ξ₀, ξ₀)), w) r').2.2) t
    have hzM : zM ∈ X := twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays
      J _ _ _ t
    let S_slice : Set (Fin (m t) → Ξ) :=
      {ξ₂t | thr1 < |empiricalCvar α (fun i ↦ J t zM (ξ₂t i)) - cvarCost P α (J t) zM|}
    have hS_slice : MeasurableSet S_slice := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hemp.comp (measurable_pi_iff.mpr fun i ↦
        (hJ_meas t zM hzM).comp (measurable_pi_apply i))).sub measurable_const))
    have hind_eq : (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦
        S.indicator (1 : twoPointSampleSpace d (n + 1) Ξ m → ℝ) (e.symm ((ut, p), w))) =
        fun p ↦ S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) p.2 := by
      ext p
      have hc := (twoPointPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut p
        (ξ₀, ξ₀) w).2
      have hp2 : (e.symm ((ut, p), w) t).2.2 = p.2 :=
        congrArg (fun q : αSlot t × _ ↦ q.1.2.2) (e.apply_symm_apply ((ut, p), w))
      simp only [S, S_slice, Set.indicator_apply, Set.mem_ofPred_eq, errM, hp2]
      dsimp only [zM, e, αSlot]; rw [hc]; simp only [Pi.one_apply]
    have hint_sl : Integrable (fun p : (Fin (m t) → Ξ) × (Fin (m t) → Ξ) ↦
        S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) p.2) (μBatch.prod μBatch) :=
      Integrable.of_bound
        ((measurable_one.indicator hS_slice).comp measurable_snd).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          have hind_nn : 0 ≤ S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) p.2 :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.2
          rw [Real.norm_of_nonneg hind_nn]
          by_cases hp : p.2 ∈ S_slice <;> simp [hp])
    rw [hind_eq, integral_prod_symm _ hint_sl]
    simp only [integral_const, probReal_univ, one_smul]
    rw [MeasureTheory.integral_indicator_one hS_slice]
    have hks := measureReal_batch_empErr_gt_le (P := P) (hm_pos t) hα hU hδ_KS (hJ_meas t zM hzM)
      (hJ_bound t zM hzM)
    rwa [hlog_eq, ← cvarCost_apply] at hks
  have hsub_ev : {w : twoPointSampleSpace d (n + 1) Ξ m |
      (36 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
        twoPointSlotError P X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t} ⊆
      {w | thr1 < errP w} ∪ {w | thr1 < errM w} := by
    intro w hw
    rw [Set.mem_ofPred_eq, twoPointSlotError_apply] at hw
    have h2thr : (36 * U / α) *
        Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) = 2 * thr1 := by
      dsimp only [thr1]; ring
    rw [h2thr] at hw
    by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hmem
    dsimp only [errP, errM] at hmem
    linarith
  calc ℙ₂.real {w | (36 * U / α) *
          Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
        twoPointSlotError P X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t}
      ≤ ℙ₂.real ({w | thr1 < errP w} ∪ {w | thr1 < errM w}) := measureReal_mono hsub_ev
    _ ≤ ℙ₂.real {w | thr1 < errP w} + ℙ₂.real {w | thr1 < errM w} := measureReal_union_le _ _
    _ ≤ γ / (4 * ((n + 1 : ℕ) : ℝ)) + γ / (4 * ((n + 1 : ℕ) : ℝ)) := add_le_add htailP htailM
    _ = γ / (2 * ((n + 1 : ℕ) : ℝ)) := by ring

/-- Simultaneous Kolmogorov–Smirnov union bound across all `2 * T` empirical CVaR queries:
the event that `twoPointSlotError` exceeds `(36 * U / α) * √(log (8 * T / γ) / (2 * m t))` at
some real slot `t : Fin T` has probability at most `γ / 2`. -/
theorem measureReal_ks_twoPoint_exists_prod_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U γ : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hγ : γ ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ shrunkenSet X r δ) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    (twoPointProductMeasure d P m).real
      {w : twoPointSampleSpace d T Ξ m | ∃ t : Fin T,
        (36 * U / α) * Real.sqrt (Real.log (8 * (T : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t} ≤
      γ / 2 := by
  cases T with
  | zero =>
    have hempty : {w : twoPointSampleSpace d 0 Ξ m | ∃ t : Fin 0,
        (36 * U / α) * Real.sqrt (Real.log (8 * ((0 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨t, _⟩ ↦ t.elim0
    rw [hempty, measureReal_empty]; linarith [hγ.1]
  | succ n =>
    let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
    let ℙ₂ := twoPointProductMeasure d P m
    have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
    let Eks (t : Fin (n + 1)) : Set (twoPointSampleSpace d (n + 1) Ξ m) :=
      {w | (36 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
        twoPointSlotError P X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t}
    have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hunion : {w : twoPointSampleSpace d (n + 1) Ξ m | ∃ t : Fin (n + 1),
        (36 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t} =
        ⋃ t : Fin (n + 1), Eks t := by
      ext w; simp [Eks]
    rw [hunion]
    calc ℙ₂.real (⋃ t : Fin (n + 1), Eks t)
        ≤ ∑ t : Fin (n + 1), ℙ₂.real (Eks t) := by
          simpa using measureReal_iUnion_fintype_le (μ := ℙ₂) Eks
      _ ≤ ∑ _t : Fin (n + 1), γ / (2 * ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦
            measureReal_ks_twoPoint_prod_le hd hX_conv hX_cl hball hr hδ0 hδr hα hU hγ hx₀
              hm_pos hJ_meas hJ_bound hJ_lip t
      _ = γ / 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hT_pos.ne']

end EmpiricalCvarConcentration

/-! ### 3. Causal Spherical Martingale Concentration -/

section MartingaleConcentration

/-- Virtual-slot spherical martingale difference term for Algorithm 2 on `twoPointSampleSpace`. -/
def twoPointMartTerm {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (τ : Fin (totalArrivals delays))
    (w : twoPointSampleSpace d T Ξ m) : ℝ :=
  let s := virtualToReal delays τ
  let xGen := twoPointIterate X r δ α η x₀ m delays J
    (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val
  let gBar := twoPointSlotGrad X r δ α η x₀ m delays J
    (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)
  let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays gBar τ.val
  ⟪smoothedCvarGrad P α δ (J s) xGen -
      NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen
        ((w s).1 : EuclideanSpace ℝ (Fin d)),
    xVirt - shrunkenPoint r δ (xStar s.val)⟫

lemma twoPointMartTerm_def {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (τ : Fin (totalArrivals delays)) :
    twoPointMartTerm P X r δ α η x₀ m delays J xStar τ = fun w ↦
      let s := virtualToReal delays τ
      let xGen := twoPointIterate X r δ α η x₀ m delays J
        (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val
      let gBar := twoPointSlotGrad X r δ α η x₀ m delays J
        (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)
      let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays gBar τ.val
      ⟪smoothedCvarGrad P α δ (J s) xGen -
          NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen
            ((w s).1 : EuclideanSpace ℝ (Fin d)),
        xVirt - shrunkenPoint r δ (xStar s.val)⟫ := by rfl

theorem twoPointMartTerm_apply {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (τ : Fin (totalArrivals delays))
    (w : twoPointSampleSpace d T Ξ m) :
    twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w =
      ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
          (twoPointIterate X r δ α η x₀ m delays J
            (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)
            (virtualToReal delays τ).val) -
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J (virtualToReal delays τ))) δ
          (twoPointIterate X r δ α η x₀ m delays J
            (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)
            (virtualToReal delays τ).val)
          ((w (virtualToReal delays τ)).1 : EuclideanSpace ℝ (Fin d)),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (twoPointSlotGrad X r δ α η x₀ m delays J
            (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)) τ.val -
        shrunkenPoint r δ (xStar (virtualToReal delays τ).val)⟫ := by rfl

/-- Measurability, uniform boundedness `≤ (1 + d) L₀ D_x`, causal invariance under future-slot
updates, and zero conditional slice expectation of `twoPointMartTerm`. -/
theorem twoPointMartTerm_meas_bdd_zero {d T : ℕ} (hd : 1 ≤ d) {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {r δ α η D_x U : ℝ}
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ : Ξ, |J t x ξ| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} (hxStar : ∀ t < T, xStar t ∈ X)
    (τ : Fin (totalArrivals delays)) :
    Measurable (twoPointMartTerm P X r δ α η x₀ m delays J xStar τ) ∧
    (∀ w, |twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w| ≤
      (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) ∧
    (∀ (k : ℕ), k < τ.val → ∀ (hkt : k < totalArrivals delays)
      (w : twoPointSampleSpace d T Ξ m) z,
      twoPointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩
        (Function.update w (virtualToReal delays τ) z) =
      twoPointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩ w) ∧
    (∀ w : twoPointSampleSpace d T Ξ m,
      ∫ z, twoPointMartTerm P X r δ α η x₀ m delays J xStar τ
        (Function.update w (virtualToReal delays τ) z) ∂
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          ((Measure.pi fun _ : Fin (m (virtualToReal delays τ)) ↦ P).prod
            (Measure.pi fun _ : Fin (m (virtualToReal delays τ)) ↦ P))) = 0) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let E := EuclideanSpace ℝ (Fin d); let μS := TauCeti.Probability.uniformSphereMeasure E
  have h0 : (0 : E) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  set s := virtualToReal delays τ
  obtain ⟨hC_lip, _⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  have hx_mem (w : twoPointSampleSpace d T Ξ m) :
      twoPointIterate X r δ α η x₀ m delays J
        (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val ∈ shrunkenSet X r δ :=
    twoPointIterate_mem_shrunkenSet hX_cl hX_conv hball hr hx₀ m delays J _ _ _ s.isLt.le
  have hgrad_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      smoothedCvarGrad P α δ (J s) (twoPointIterate X r δ α η x₀ m delays J
        (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val)) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_smoothedCvarGrad hd hX_conv hball
      hr hδ0 hδr (hC_lip s))).measurable.comp ((hm.2.1 s.val s.isLt.le).subtype_mk (h := hx_mem))
  have hu_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦ ((w s).1 : E)) :=
    continuous_subtype_val.measurable.comp (measurable_pi_apply s).fst
  have hgt_meas : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ
        (twoPointIterate X r δ α η x₀ m delays J (fun q ↦ (w q).1) (fun q ↦ (w q).2.1)
          (fun q ↦ (w q).2.2) s.val) ((w s).1 : E)) := by
    have heq : (fun w : twoPointSampleSpace d T Ξ m ↦
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ
          (twoPointIterate X r δ α η x₀ m delays J (fun q ↦ (w q).1) (fun q ↦ (w q).2.1)
            (fun q ↦ (w q).2.2) s.val) ((w s).1 : E)) =
        fun w ↦ ((d : ℝ) / (2 * δ) * (cvarCost P α (J s) (twoPointPlayedPlus X r δ α η x₀ m
          delays J (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s) -
          cvarCost P α (J s) (twoPointPlayedMinus X r δ α η x₀ m delays J
            (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s))) • ((w s).1 : E) :=
      funext fun w ↦ by
        rw [NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin,
          twoPointPlayedPlus_def, twoPointPlayedMinus_def, smul_smul]
    rw [heq]; exact (measurable_const.mul ((hm.2.2.2.2.1 s).sub (hm.2.2.2.2.2.1 s))).smul hu_meas
  have hmart_meas : Measurable (twoPointMartTerm P X r δ α η x₀ m delays J xStar τ) :=
    continuous_inner.measurable.comp
      ((hgrad_meas.sub hgt_meas).prodMk ((hm.1 τ.val τ.isLt.le).sub measurable_const))
  have hmart_bdd : ∀ w, |twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w| ≤
      (1 + (d : ℝ)) * (L₀ : ℝ) * D_x := fun w ↦ by
    let xGen := twoPointIterate X r δ α η x₀ m delays J
      (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val
    let gBar := twoPointSlotGrad X r δ α η x₀ m delays J
      (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)
    let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays gBar τ.val
    have hgn := norm_smoothedCvarGrad_le hd hX_conv hball hr hδ0 hδr (hC_lip s) (hx_mem w)
    have hp_mem : xGen + δ • ((w s).1 : E) ∈ X := by
      simpa [xGen, twoPointPlayedPlus_def] using twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr
        hδ0.le hδr hx₀ m delays J (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s
    have hm_mem : xGen - δ • ((w s).1 : E) ∈ X := by
      simpa [xGen, twoPointPlayedMinus_def] using twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr
        hδ0.le hδr hx₀ m delays J (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s
    have htn := norm_twoPointEstimator_cvarCost_le hδ0 (hC_lip s) (norm_eq_of_mem_sphere (w s).1)
      hp_mem hm_mem
    have hxv := virtualProjSeq_mem (shrunkenSet_nonempty h0 r δ) (isClosed_shrunkenSet hX_cl r δ)
      (convex_shrunkenSet hX_conv r δ) η hx₀ delays gBar τ.val
    have hyv := shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0.le hδr (hxStar s.val s.isLt)
    have hxd := hdiam _ (shrunkenSet_subset X r δ hxv) _ (shrunkenSet_subset X r δ hyv)
    have hdx_nn : 0 ≤ D_x := (norm_nonneg _).trans hxd
    rw [twoPointMartTerm_apply]
    calc |⟪smoothedCvarGrad P α δ (J s) xGen -
          NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen ((w s).1 : E),
          xVirt - shrunkenPoint r δ (xStar s.val)⟫|
        ≤ ‖smoothedCvarGrad P α δ (J s) xGen -
            NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen ((w s).1 : E)‖ *
            ‖xVirt - shrunkenPoint r δ (xStar s.val)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖smoothedCvarGrad P α δ (J s) xGen‖ +
            ‖NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen ((w s).1 : E)‖) *
            D_x := mul_le_mul (norm_sub_le _ _) hxd (norm_nonneg _) (by positivity)
      _ ≤ ((L₀ : ℝ) + (L₀ : ℝ) * (d : ℝ)) * D_x :=
          mul_le_mul_of_nonneg_right (add_le_add hgn htn) hdx_nn
      _ = (1 + (d : ℝ)) * (L₀ : ℝ) * D_x := by ring
  have hinv_past : ∀ (k : ℕ) (_ : k < τ.val) (hkt : k < totalArrivals delays)
      (w : twoPointSampleSpace d T Ξ m) z,
      twoPointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩ (Function.update w s z) =
      twoPointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩ w := by
    intro k hk hkt w z; obtain ⟨hu_u, h1_u, h2_u⟩ := twoPointSample_update_proj w s z
    set τ' : Fin (totalArrivals delays) := ⟨k, hkt⟩; set s' := virtualToReal delays τ'
    have hs'_ne : s' ≠ s := fun h ↦ absurd (congrArg Fin.val (virtualToReal_injective delays h))
      (ne_of_lt hk)
    have hs'_le : s'.val ≤ s.val + delays s := by
      have hvir := (virtualToReal_lt_iff delays τ' τ).mp hk
      change s'.val + delays s' < s.val + delays s ∨
        (s'.val + delays s' = s.val + delays s ∧ s' < s) at hvir
      omega
    have hx_eq : twoPointIterate X r δ α η x₀ m delays J (fun q ↦ (Function.update w s z q).1)
        (fun q ↦ (Function.update w s z q).2.1) (fun q ↦ (Function.update w s z q).2.2) s'.val =
        twoPointIterate X r δ α η x₀ m delays J
          (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s'.val := by
      rw [hu_u, h1_u, h2_u]
      exact twoPointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ _ s z.1 z.2.1 z.2.2
        hs'_le s'.isLt.le
    have hv_eq : virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (twoPointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update w s z q).1)
          (fun q ↦ (Function.update w s z q).2.1) (fun q ↦ (Function.update w s z q).2.2))
          τ'.val =
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (twoPointSlotGrad X r δ α η x₀ m delays J
            (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)) τ'.val := by
      refine virtualProjSeq_twoPoint_congr X r δ α η x₀ m delays J hkt.le fun j hj hjk ↦ ?_
      have hjk' : j < τ.val := lt_trans hjk hk
      have hj_ne : virtualToReal delays ⟨j, hj⟩ ≠ s := fun h ↦
        absurd (congrArg Fin.val (virtualToReal_injective delays h)) (ne_of_lt hjk')
      exact ⟨congrArg (fun q ↦ q.1) (Function.update_of_ne hj_ne z w),
        congrArg (fun q ↦ q.2.1) (Function.update_of_ne hj_ne z w),
        congrArg (fun q ↦ q.2.2) (Function.update_of_ne hj_ne z w)⟩
    simp only [twoPointMartTerm_apply]
    change ⟪smoothedCvarGrad P α δ (J s') _ -
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s')) δ _
          ((Function.update w s z s').1 : E),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (twoPointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update w s z q).1)
            (fun q ↦ (Function.update w s z q).2.1) (fun q ↦ (Function.update w s z q).2.2))
          τ'.val - shrunkenPoint r δ (xStar s'.val)⟫ =
      ⟪smoothedCvarGrad P α δ (J s') _ -
          NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s')) δ _ ((w s').1 : E),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (twoPointSlotGrad X r δ α η x₀ m delays J
            (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)) τ'.val -
          shrunkenPoint r δ (xStar s'.val)⟫
    rw [hx_eq, hv_eq, Function.update_of_ne hs'_ne z w]
  refine ⟨hmart_meas, hmart_bdd, hinv_past, fun w ↦ ?_⟩
  let μBatch := (Measure.pi fun _ : Fin (m s) ↦ P).prod (Measure.pi fun _ : Fin (m s) ↦ P)
  let xBase := twoPointIterate X r δ α η x₀ m delays J
    (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2) s.val
  let xVirtBase := virtualProjSeq (shrunkenSet X r δ) η x₀ delays
    (twoPointSlotGrad X r δ α η x₀ m delays J (fun r' ↦ (w r').1) (fun r' ↦ (w r').2.1)
      (fun r' ↦ (w r').2.2)) τ.val
  have hxBase_mem : xBase ∈ shrunkenSet X r δ := hx_mem w
  have hx_upd (z : twoPointSlotSpace d Ξ (m s)) : twoPointIterate X r δ α η x₀ m delays J
      (fun q ↦ (Function.update w s z q).1) (fun q ↦ (Function.update w s z q).2.1)
      (fun q ↦ (Function.update w s z q).2.2) s.val = xBase := by
    obtain ⟨hu_u, h1_u, h2_u⟩ := twoPointSample_update_proj w s z; rw [hu_u, h1_u, h2_u]
    exact twoPointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ _ s z.1 z.2.1 z.2.2
      (Nat.le_add_right _ _) s.isLt.le
  have hv_upd (z : twoPointSlotSpace d Ξ (m s)) : virtualProjSeq (shrunkenSet X r δ) η x₀ delays
      (twoPointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update w s z q).1)
        (fun q ↦ (Function.update w s z q).2.1) (fun q ↦ (Function.update w s z q).2.2)) τ.val =
      xVirtBase := by
    refine virtualProjSeq_twoPoint_congr X r δ α η x₀ m delays J τ.isLt.le fun j hj hjk ↦ ?_
    have hj_ne : virtualToReal delays ⟨j, hj⟩ ≠ s := fun h ↦ by
      have := congrArg Fin.val (virtualToReal_injective delays h); change j = τ.val at this; omega
    exact ⟨congrArg (fun q ↦ q.1) (Function.update_of_ne hj_ne z w),
      congrArg (fun q ↦ q.2.1) (Function.update_of_ne hj_ne z w),
      congrArg (fun q ↦ q.2.2) (Function.update_of_ne hj_ne z w)⟩
  have hfn_eq : (fun z : twoPointSlotSpace d Ξ (m s) ↦
      twoPointMartTerm P X r δ α η x₀ m delays J xStar τ (Function.update w s z)) = fun z ↦
      ⟪xVirtBase - shrunkenPoint r δ (xStar s.val), smoothedCvarGrad P α δ (J s) xBase -
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xBase (z.1 : E)⟫ := by
    ext z; rw [twoPointMartTerm_apply]
    change ⟪smoothedCvarGrad P α δ (J s) _ -
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ _
          ((Function.update w s z s).1 : E),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (twoPointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update w s z q).1)
            (fun q ↦ (Function.update w s z q).2.1) (fun q ↦ (Function.update w s z q).2.2))
          τ.val - shrunkenPoint r δ (xStar s.val)⟫ = _
    rw [hx_upd z, hv_upd z, Function.update_self, real_inner_comm]
  rw [hfn_eq]
  have hcont_tpe : Continuous (fun u₀ : Metric.sphere (0 : E) 1 ↦
      NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xBase (u₀ : E)) := by
    have heq : (fun u₀ : Metric.sphere (0 : E) 1 ↦
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xBase (u₀ : E)) =
        fun u₀ : Metric.sphere (0 : E) 1 ↦
          ((d : ℝ) / (2 * δ) * (cvarCost P α (J s) (xBase + δ • (u₀ : E)) -
            cvarCost P α (J s) (xBase - δ • (u₀ : E)))) • (u₀ : E) :=
      funext fun u₀ ↦ by
        rw [NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin, smul_smul]
    rw [heq]
    have hc1 := (hC_lip s).continuousOn.comp_continuous
      ((continuous_subtype_val.const_smul δ).const_add xBase) fun u₀ ↦
        add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le
    have hc2 := (hC_lip s).continuousOn.comp_continuous
      (continuous_const.sub (continuous_subtype_val.const_smul δ)) fun u₀ ↦
        sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le
    exact (continuous_const.mul (hc1.sub hc2)).smul continuous_subtype_val
  have hint_tpe : Integrable (fun u₀ : Metric.sphere (0 : E) 1 ↦
      NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xBase (u₀ : E)) μS :=
    (integrable_const ((L₀ : ℝ) * (d : ℝ))).mono' hcont_tpe.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u₀ ↦ norm_twoPointEstimator_cvarCost_le hδ0 (hC_lip s)
        (norm_eq_of_mem_sphere u₀)
        (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le)
        (sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le))
  have hint_prod : Integrable (fun z : twoPointSlotSpace d Ξ (m s) ↦
      ⟪xVirtBase - shrunkenPoint r δ (xStar s.val), smoothedCvarGrad P α δ (J s) xBase -
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xBase (z.1 : E)⟫)
      (μS.prod μBatch) :=
    (integrable_const (‖xVirtBase - shrunkenPoint r δ (xStar s.val)‖ *
        ((1 + (d : ℝ)) * (L₀ : ℝ)))).mono'
      ((continuous_const.inner (continuous_const.sub hcont_tpe)).measurable.comp
        measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (norm_sub_le _ _).trans (le_of_le_of_eq (add_le_add
          (norm_smoothedCvarGrad_le hd hX_conv hball hr hδ0 hδr (hC_lip s) hxBase_mem)
          (norm_twoPointEstimator_cvarCost_le hδ0 (hC_lip s) (norm_eq_of_mem_sphere z.1)
            (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
              (norm_eq_of_mem_sphere z.1).le)
            (sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
              (norm_eq_of_mem_sphere z.1).le))) (by ring)))
  rw [integral_prod _ hint_prod]
  simp only [integral_const, probReal_univ, one_smul]
  let diffFn : Metric.sphere (0 : E) 1 → E := fun u₀ ↦
    smoothedCvarGrad P α δ (J s) xBase -
      NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xBase (u₀ : E)
  have hdiff_int : Integrable diffFn μS := (integrable_const _).sub hint_tpe
  change (∫ u₀ : Metric.sphere (0 : E) 1,
      ⟪xVirtBase - shrunkenPoint r δ (xStar s.val), diffFn u₀⟫ ∂μS) = 0
  rw [_root_.integral_inner hdiff_int]
  dsimp only [diffFn]
  rw [integral_sub (integrable_const _) hint_tpe, integral_const, probReal_univ, one_smul,
    ← smoothedCvarGrad_eq_twoPoint hX_conv hball hr hδ0.le hδr (hC_lip s) hxBase_mem,
    sub_self, inner_zero_right]

/-- Zero expectation of the two-point spherical martingale sum on `twoPointProductMeasure`. -/
theorem integral_twoPointMartingale_prod_eq_zero {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x : ℝ} {L₀ : ℝ≥0}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    ∫ w : twoPointSampleSpace d T Ξ m,
      (∑ τ : Fin (totalArrivals delays), twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w)
      ∂twoPointProductMeasure d P m = 0 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hmb (τ : Fin (totalArrivals delays)) :=
    twoPointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_cl hX_conv hball hr hδ0 hδr hα hU
      hdiam hx₀ m delays hJ_meas hJ_bound hJ_lip hxStar τ
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let νSlot : ∀ t : Fin T, Measure (twoPointSlotSpace d Ξ (m t)) := fun t ↦
    μS.prod ((Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P))
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  rw [twoPointProductMeasure_def]
  exact integral_sum_of_causal_eq_zero νSlot (virtualToReal delays)
    (twoPointMartTerm P X r δ α η x₀ m delays J xStar) (B := (1 + (d : ℝ)) * (L₀ : ℝ) * D_x)
    (fun τ ↦ (hmb τ).1) (fun τ ↦ (hmb τ).2.1) (fun τ ↦ (hmb τ).2.2.2)

/-- High-probability Azuma–Hoeffding tail bound for the two-point spherical martingale sum on
`twoPointProductMeasure` (`≤ γ / 2` for `γ ∈ (0, 1]`). -/
theorem measureReal_twoPointMartingale_prod_ge_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x γ : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    (twoPointProductMeasure d P m).real
      {w : twoPointSampleSpace d T Ξ m |
        (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) <
          ∑ τ : Fin (totalArrivals delays),
            twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w} ≤
      γ / 2 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hdiam
  have hmb (τ : Fin (totalArrivals delays)) :=
    twoPointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_cl hX_conv hball hr hδ0 hδr hα hU
      hdiam hx₀ m delays hJ_meas hJ_bound hJ_lip hxStar τ
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let νSlot : ∀ t : Fin T, Measure (twoPointSlotSpace d Ξ (m t)) := fun t ↦
    μS.prod ((Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P))
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  have hγ2 : γ / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hγ.1 zero_lt_two, by linarith [hγ.2]⟩
  have htail := measureReal_sum_of_causal_ge_le νSlot (virtualToReal delays)
    (twoPointMartTerm P X r δ α η x₀ m delays J xStar)
    (B := (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) (γ' := γ / 2)
    (mul_nonneg (mul_nonneg (by positivity) (NNReal.coe_nonneg L₀)) hD_nn)
    (totalArrivals_le_horizon delays) hγ2
    (fun τ ↦ (hmb τ).1) (fun τ ↦ (hmb τ).2.1) (fun τ ↦ (hmb τ).2.2.1)
    (fun τ ↦ (hmb τ).2.2.2)
  rw [twoPointProductMeasure_def]
  rwa [one_div_div] at htail

end MartingaleConcentration

end Papers.arxiv_2409_16866
