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

public import Papers.arxiv_2409_16866.MartingaleConcentration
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
# One-Point Risk-Averse Deterministic Decomposition and Concentration

This module establishes the deterministic pathwise regret decomposition, virtual-timeline causality
invariance, joint Carathéodory measurability, product-measure identification, finite-sample
empirical CVaR Kolmogorov–Smirnov bounds, and causal spherical martingale concentration for the
one-point algorithm (Algorithm 1) in S. Wang, Z. Wang, S. Hirche, and K. H. Johansson,
*Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16866».sum_norm_shrunkenPoint_virtualToReal_sub_index_le`,
  `Papers.«arxiv-2409.16866».onePointDynamicRegret_le_deterministic`: shrunken comparator
  virtual-alignment bound and deterministic pathwise upper bound for `onePointDynamicRegret`.
- `Papers.«arxiv-2409.16866».OnePointSlotSpace`,
  `Papers.«arxiv-2409.16866».OnePointSampleSpace`,
  `Papers.«arxiv-2409.16866».onePointProdMeasure`,
  `Papers.«arxiv-2409.16866».isProbabilityMeasure_onePointProdMeasure`,
  `Papers.«arxiv-2409.16866».onePointSlotUpdate_invariant`,
  `Papers.«arxiv-2409.16866».onePointPlayed_mem_X`,
  `Papers.«arxiv-2409.16866».measurable_onePoint_slot_evals`,
  `Papers.«arxiv-2409.16866».measurable_onePointEmpErr`,
  `Papers.«arxiv-2409.16866».map_eq_onePointProdMeasure`: canonical product space, causality
  under future-slot updates, feasibility, measurability, and product-law pushforward.
- `Papers.«arxiv-2409.16866».integral_empiricalCvar_sub_cvarCost_prod_le`,
  `Papers.«arxiv-2409.16866».measureReal_ks_onePoint_prod_le`,
  `Papers.«arxiv-2409.16866».onePointMartTerm`,
  `Papers.«arxiv-2409.16866».onePointMartTerm_meas_bdd_zero`,
  `Papers.«arxiv-2409.16866».integral_onePointMartingale_prod_eq_zero`,
  `Papers.«arxiv-2409.16866».measureReal_onePointMartingale_prod_ge_le`: product-space empirical
  CVaR expectation/tail bounds and Azuma–Hoeffding martingale concentration.

## Source correspondence

Supports `3one-point.tex` (`\label{eq:convex1}`, `\label{eq:virtual mapping}`,
`\label{eq:delay state mismatch}`, `\label{eq:multi-update order}`, `\label{eq:gt-x}`,
`\label{eq:ideal one-point estimator}`, `\label{eq:conditional ideal gradient}`,
`\label{eq:R2 decomposition}`, `\label{eq:estimated gradient sum}`, `\label{eq:virtual order}`,
`\label{eq:R21}`, `\label{eq:DKW}`, `\label{eq:DKW cvar mismatch}`,
`\label{eq:estimation error order}`, `\label{eq:R23}`,
`\label{eq:one-point nonasymptotic bound}`) and `6appendix.tex` (`\label{lemma:comparator}`)
in `arXiv:2409.16866v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set PaperLib
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Deterministic Pathwise Decomposition of One-Point Dynamic Regret -/

section DeterministicDecomposition

/-- Shrunken comparator alignment bound across the virtual timeline: for `0 < r`, `0 ≤ δ ≤ r`, and
`delays t ≤ dBar`, summing `‖shrunkenPoint r δ (xStar (μ τ)) - shrunkenPoint r δ (xStar τ)‖` over
`τ : Fin (totalArrivals delays)` is at most `2 * dBar * comparatorPathLength T xStar`. -/
theorem sum_norm_shrunkenPoint_virtualToReal_sub_index_le {d T dBar : ℕ} {r δ : ℝ}
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∑ τ : Fin (totalArrivals delays),
      ‖shrunkenPoint r δ (xStar (virtualToReal delays τ).val) -
        shrunkenPoint r δ (xStar τ.val)‖) ≤
      2 * (dBar : ℝ) * comparatorPathLength T xStar := by
  refine (Finset.sum_le_sum fun τ _ ↦ norm_shrunkenPoint_sub_le hr hδ0 hδr _ _).trans ?_
  exact sum_norm_virtualToReal_sub_index_le hd_le xStar

/-- Pathwise deterministic upper bound on `onePointDynamicRegret` decomposing dynamic regret into
smoothing and shrunken-comparator bias, unreceived horizon-tail loss, cumulative-delay state drift,
projected gradient-descent variance and comparator variation, empirical CVaR estimation error, and
the spherical gradient martingale sum. -/
theorem onePointDynamicRegret_le_deterministic {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U D_x : ℝ} {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hη : 0 < η) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hx₀ : x₀ ∈ shrunkenSet X r δ)
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, AEMeasurable (J t x) P)
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) :
    onePointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ ≤
      (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) +
      2 * U * (dBar : ℝ) +
      (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays +
      (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
        (2 * η) +
      (∑ τ : Fin (totalArrivals delays),
        ((d : ℝ) * D_x / δ) *
          |empiricalCvar α
              (fun i ↦ J (virtualToReal delays τ)
                (onePointPlayed X r δ α η x₀ m delays J u ξ (virtualToReal delays τ))
                (ξ (virtualToReal delays τ) i)) -
            cvarCost P α (J (virtualToReal delays τ))
              (onePointPlayed X r δ α η x₀ m delays J u ξ (virtualToReal delays τ))|) +
      ∑ τ : Fin (totalArrivals delays),
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
            (onePointIterate X r δ α η x₀ m delays J u ξ (virtualToReal delays τ).val) -
          ((d : ℝ) / δ * cvarCost P α (J (virtualToReal delays τ))
              (onePointPlayed X r δ α η x₀ m delays J u ξ (virtualToReal delays τ))) •
            (u (virtualToReal delays τ) : EuclideanSpace ℝ (Fin d)),
          virtualProjSeq (shrunkenSet X r δ) η x₀ delays
            (fun s ↦ onePointGradEst α δ
              (fun i ↦ J s (onePointPlayed X r δ α η x₀ m delays J u ξ s) (ξ s i))
              (u s : EuclideanSpace ℝ (Fin d))) τ.val -
          shrunkenPoint r δ (xStar (virtualToReal delays τ).val)⟫ := by
  let E := EuclideanSpace ℝ (Fin d)
  let C := shrunkenSet X r δ
  let L_T := totalArrivals delays
  have h0 : (0 : E) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  have hC_ne : C.Nonempty := shrunkenSet_nonempty h0 r δ
  have hC_cl : IsClosed C := isClosed_shrunkenSet hX_cl r δ
  have hC_conv : Convex ℝ C := convex_shrunkenSet hX_conv r δ
  let xSeq : ℕ → E := onePointIterate X r δ α η x₀ m delays J u ξ
  let xHat : Fin T → E := onePointPlayed X r δ α η x₀ m delays J u ξ
  let slotGrad : Fin T → E := fun s ↦
    onePointGradEst α δ (fun i ↦ J s (xHat s) (ξ s i)) (u s : E)
  let xTilde : ℕ → E := virtualProjSeq C η x₀ delays slotGrad
  let yStar : Fin T → E := fun s ↦ shrunkenPoint r δ (xStar s.val)
  let gTrue : Fin T → E := fun s ↦ ((d : ℝ) / δ * cvarCost P α (J s) (xHat s)) • (u s : E)
  have hJ_int (t : Fin T) (x : E) (hx : x ∈ X) : Integrable (J t x) P :=
    Integrable.of_bound (hJ_meas t x hx).aestronglyMeasurable U
      (Filter.Eventually.of_forall fun ξ₀ ↦ by rw [Real.norm_eq_abs]; exact hJ_bound t x hx ξ₀)
  have hCvar_conv (t : Fin T) : ConvexOn ℝ X (cvarCost P α (J t)) :=
    convexOn_cvarCost hX_conv hα (hJ_int t) (Filter.Eventually.of_forall (hJ_conv t))
  have hCvar_lip (t : Fin T) : LipschitzOnWith L₀ (cvarCost P α (J t)) X :=
    lipschitzOnWith_cvarCost hα (hJ_int t) (Filter.Eventually.of_forall (hJ_lip t))
  have hCvar_bound (t : Fin T) (y : E) (hy : y ∈ X) : |cvarCost P α (J t) y| ≤ U :=
    abs_cvarCost_le hU hα (hJ_meas t y hy) (Filter.Eventually.of_forall (hJ_bound t y hy))
  have hxTilde_mem (k : ℕ) : xTilde k ∈ C :=
    virtualProjSeq_mem hC_ne hC_cl hC_conv η hx₀ delays slotGrad k
  have hxSeq_eq (k : ℕ) (hk : k ≤ T) : xSeq k = xTilde (cumArrivals delays k) :=
    onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u ξ hk
  have hxSeq_mem (t : Fin T) : xSeq t.val ∈ C := by
    rw [hxSeq_eq t.val t.isLt.le]; exact hxTilde_mem _
  have hxHat_mem (t : Fin T) : xHat t ∈ X := by
    change onePointPlayed X r δ α η x₀ m delays J u ξ t ∈ X
    rw [onePointPlayed_def]
    exact add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr (hxSeq_mem t)
      (norm_eq_of_mem_sphere (u t)).le
  have hyStar_mem (t : Fin T) : yStar t ∈ C :=
    shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0.le hδr (hxStar t.val t.isLt)
  have hslotGrad_norm (s : Fin T) : ‖slotGrad s‖ ≤ (d : ℝ) * U / δ :=
    norm_onePointGradEst_le (hm_pos s) hδ0 hα
      (fun i ↦ hJ_bound s (xHat s) (hxHat_mem s) (ξ s i)) (norm_eq_of_mem_sphere (u s))
  have hstep1 : onePointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ ≤
      (∑ t : Fin T, (smoothedCvar P α δ (J t) (xSeq t.val) -
        smoothedCvar P α δ (J t) (yStar t))) + (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) := by
    rw [onePointDynamicRegret_def]
    calc ∑ t : Fin T, (cvarCost P α (J t) (xHat t) - cvarCost P α (J t) (xStar t.val))
        ≤ ∑ t : Fin T, (smoothedCvar P α δ (J t) (xSeq t.val) -
            smoothedCvar P α δ (J t) (yStar t) + (3 + D_x / r) * δ * (L₀ : ℝ)) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          simpa [onePointPlayed_def, xHat, xSeq, yStar] using
            cvarCost_add_smul_sub_le_smoothedCvar hX_conv hball hr hδ0.le hδr hD_x
              (hCvar_lip t) (hxSeq_mem t) (norm_eq_of_mem_sphere (u t)).le (hxStar t.val t.isLt)
      _ = (∑ t : Fin T, (smoothedCvar P α δ (J t) (xSeq t.val) -
            smoothedCvar P α δ (J t) (yStar t))) + (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hstep2 : (∑ t : Fin T, (smoothedCvar P α δ (J t) (xSeq t.val) -
        smoothedCvar P α δ (J t) (yStar t))) ≤
      (∑ τ : Fin L_T,
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
            (xSeq (virtualToReal delays τ).val),
          xSeq (virtualToReal delays τ).val - yStar (virtualToReal delays τ)⟫) +
        2 * U * (dBar : ℝ) := by
    have hvirt := sum_sub_virtualToReal_le hd_le hU
      (f := fun t ↦ smoothedCvar P α δ (J t) (xSeq t.val))
      (g := fun t ↦ smoothedCvar P α δ (J t) (yStar t))
      (fun t ↦ abs_smoothedCvar_le hX_conv hball hr hδ0.le hδr (hCvar_bound t) (hxSeq_mem t))
      (fun t ↦ abs_smoothedCvar_le hX_conv hball hr hδ0.le hδr (hCvar_bound t) (hyStar_mem t))
    refine hvirt.trans (add_le_add_left (Finset.sum_le_sum fun τ _ ↦ ?_) _)
    exact smoothedCvar_sub_le_inner_smoothedCvarGrad hd hX_conv hball hr hδ0 hδr
      (hCvar_conv _) (hCvar_lip _) (hxSeq_mem _) (hyStar_mem _)
  have hR1 : (∑ τ : Fin L_T,
      ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
          (xSeq (virtualToReal delays τ).val),
        xSeq (virtualToReal delays τ).val - xTilde τ.val⟫) ≤
      (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays := by
    have hτ_bound (τ : Fin L_T) :
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
            (xSeq (virtualToReal delays τ).val),
          xSeq (virtualToReal delays τ).val - xTilde τ.val⟫ ≤
          (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * (virtualDelayShift delays τ : ℝ) := by
      set s := virtualToReal delays τ
      have hgnorm : ‖smoothedCvarGrad P α δ (J s) (xSeq s.val)‖ ≤ (L₀ : ℝ) :=
        norm_smoothedCvarGrad_le hd hX_conv hball hr hδ0 hδr (hCvar_lip s) (hxSeq_mem s)
      have hcum_le : cumArrivals delays s.val ≤ τ.val := cumArrivals_virtualToReal_le delays τ
      have hx_diff : ‖xSeq s.val - xTilde τ.val‖ ≤
          (η * (d : ℝ) * U / δ) * (virtualDelayShift delays τ : ℝ) := by
        rw [hxSeq_eq s.val s.isLt.le]
        calc ‖xTilde (cumArrivals delays s.val) - xTilde τ.val‖
            ≤ ∑ j ∈ Finset.Ico (cumArrivals delays s.val) τ.val,
                if hj : j < L_T then η * ‖slotGrad (virtualToReal delays ⟨j, hj⟩)‖ else 0 :=
              norm_sub_virtualProjSeq_le hC_ne hC_cl hC_conv hη.le hx₀ delays slotGrad
                hcum_le τ.isLt.le
          _ ≤ ∑ _j ∈ Finset.Ico (cumArrivals delays s.val) τ.val, (η * ((d : ℝ) * U / δ)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [dite_eq_left (lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt)]
              exact mul_le_mul_of_nonneg_left (hslotGrad_norm _) hη.le
          _ = (η * (d : ℝ) * U / δ) * (virtualDelayShift delays τ : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, virtualDelayShift_apply,
                Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_sub hcum_le]
              ring
      calc ⟪smoothedCvarGrad P α δ (J s) (xSeq s.val), xSeq s.val - xTilde τ.val⟫
          ≤ ‖smoothedCvarGrad P α δ (J s) (xSeq s.val)‖ * ‖xSeq s.val - xTilde τ.val‖ :=
            real_inner_le_norm _ _
        _ ≤ (L₀ : ℝ) * ((η * (d : ℝ) * U / δ) * (virtualDelayShift delays τ : ℝ)) :=
            mul_le_mul hgnorm hx_diff (norm_nonneg _) (NNReal.coe_nonneg L₀)
        _ = (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * (virtualDelayShift delays τ : ℝ) := by ring
    calc (∑ τ : Fin L_T,
          ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
              (xSeq (virtualToReal delays τ).val),
            xSeq (virtualToReal delays τ).val - xTilde τ.val⟫)
        ≤ ∑ τ : Fin L_T, (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * (virtualDelayShift delays τ : ℝ) :=
          Finset.sum_le_sum fun τ _ ↦ hτ_bound τ
      _ = (η * (L₀ : ℝ) * (d : ℝ) * U / δ) *
            ∑ τ : Fin L_T, (virtualDelayShift delays τ : ℝ) := by rw [← Finset.mul_sum]
      _ = (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays := by
          rw [cumulativeDelay_def]
  have htel := sum_telescoping_virtualProjSeq_le hX_cl hX_conv hball hr hδ0.le hδr hη hD_x
    hx₀ hd_le slotGrad hxStar
  have hgd_sum : (∑ τ : Fin L_T,
      ⟪slotGrad (virtualToReal delays τ), xTilde τ.val - yStar (virtualToReal delays τ)⟫) ≤
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
        (2 * η) +
      (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) := by
    have hstep_τ (τ : Fin L_T) :
        ⟪slotGrad (virtualToReal delays τ), xTilde τ.val - yStar (virtualToReal delays τ)⟫ ≤
          (‖xTilde τ.val - yStar (virtualToReal delays τ)‖ ^ 2 -
            ‖xTilde (τ.val + 1) - yStar (virtualToReal delays τ)‖ ^ 2) / (2 * η) +
          (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) := by
      have hgd := virtualProj_gd_step_le hC_ne hC_cl hC_conv hη (xTilde τ.val)
        (slotGrad (virtualToReal delays τ)) (hyStar_mem (virtualToReal delays τ))
      rw [← virtualProjSeq_succ_of_lt C η x₀ delays slotGrad τ.isLt] at hgd
      have hgn_sq : ‖slotGrad (virtualToReal delays τ)‖ ^ 2 ≤ ((d : ℝ) * U / δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hslotGrad_norm _) 2
      have hvar : (η / 2) * ‖slotGrad (virtualToReal delays τ)‖ ^ 2 ≤
          η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2) := by
        calc (η / 2) * ‖slotGrad (virtualToReal delays τ)‖ ^ 2
            ≤ (η / 2) * ((d : ℝ) * U / δ) ^ 2 := mul_le_mul_of_nonneg_left hgn_sq (by positivity)
          _ = η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2) := by ring
      linarith
    have hLT_le : (L_T : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (totalArrivals_le_horizon delays)
    calc (∑ τ : Fin L_T,
          ⟪slotGrad (virtualToReal delays τ), xTilde τ.val - yStar (virtualToReal delays τ)⟫)
        ≤ ∑ τ : Fin L_T,
            ((‖xTilde τ.val - yStar (virtualToReal delays τ)‖ ^ 2 -
              ‖xTilde (τ.val + 1) - yStar (virtualToReal delays τ)‖ ^ 2) / (2 * η) +
            (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2))) := Finset.sum_le_sum fun τ _ ↦ hstep_τ τ
      _ = (∑ τ : Fin L_T,
            (‖xTilde τ.val - yStar (virtualToReal delays τ)‖ ^ 2 -
              ‖xTilde (τ.val + 1) - yStar (virtualToReal delays τ)‖ ^ 2) / (2 * η)) +
          (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (L_T : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
            (2 * η) +
          (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) :=
          add_le_add htel (mul_le_mul_of_nonneg_left hLT_le (by positivity))
  have hemp : (∑ τ : Fin L_T,
      ⟪gTrue (virtualToReal delays τ) - slotGrad (virtualToReal delays τ),
        xTilde τ.val - yStar (virtualToReal delays τ)⟫) ≤
      ∑ τ : Fin L_T, ((d : ℝ) * D_x / δ) *
        |empiricalCvar α (fun i ↦ J (virtualToReal delays τ) (xHat (virtualToReal delays τ))
            (ξ (virtualToReal delays τ) i)) -
          cvarCost P α (J (virtualToReal delays τ)) (xHat (virtualToReal delays τ))| := by
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    set s := virtualToReal delays τ
    have hdiff_eq : gTrue s - slotGrad s =
        (-((d : ℝ) / δ * (empiricalCvar α (fun i ↦ J s (xHat s) (ξ s i)) -
          cvarCost P α (J s) (xHat s)))) • (u s : E) := by
      dsimp only [gTrue, slotGrad]
      rw [onePointGradEst_sub_true P α δ (J s) (xHat s)]; module
    have hgn : ‖gTrue s - slotGrad s‖ =
        ((d : ℝ) / δ) * |empiricalCvar α (fun i ↦ J s (xHat s) (ξ s i)) -
          cvarCost P α (J s) (xHat s)| := by
      rw [hdiff_eq, norm_smul, norm_eq_of_mem_sphere (u s), mul_one, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ)]
    have hxd : ‖xTilde τ.val - yStar s‖ ≤ D_x :=
      hD_x _ (shrunkenSet_subset X r δ (hxTilde_mem τ.val)) _
        (shrunkenSet_subset X r δ (hyStar_mem s))
    calc ⟪gTrue s - slotGrad s, xTilde τ.val - yStar s⟫
        ≤ ‖gTrue s - slotGrad s‖ * ‖xTilde τ.val - yStar s‖ := real_inner_le_norm _ _
      _ ≤ (((d : ℝ) / δ) * |empiricalCvar α (fun i ↦ J s (xHat s) (ξ s i)) -
            cvarCost P α (J s) (xHat s)|) * D_x := by
          rw [← hgn]; exact mul_le_mul_of_nonneg_left hxd (norm_nonneg _)
      _ = ((d : ℝ) * D_x / δ) * |empiricalCvar α (fun i ↦ J s (xHat s) (ξ s i)) -
            cvarCost P α (J s) (xHat s)| := by ring
  have hsplit_inner : (∑ τ : Fin L_T,
      ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
          (xSeq (virtualToReal delays τ).val),
        xSeq (virtualToReal delays τ).val - yStar (virtualToReal delays τ)⟫) =
      (∑ τ : Fin L_T,
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
            (xSeq (virtualToReal delays τ).val),
          xSeq (virtualToReal delays τ).val - xTilde τ.val⟫) +
      (∑ τ : Fin L_T,
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
            (xSeq (virtualToReal delays τ).val) - gTrue (virtualToReal delays τ),
          xTilde τ.val - yStar (virtualToReal delays τ)⟫) +
      (∑ τ : Fin L_T,
        ⟪gTrue (virtualToReal delays τ) - slotGrad (virtualToReal delays τ),
          xTilde τ.val - yStar (virtualToReal delays τ)⟫) +
      (∑ τ : Fin L_T,
        ⟪slotGrad (virtualToReal delays τ),
          xTilde τ.val - yStar (virtualToReal delays τ)⟫) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    set G := smoothedCvarGrad P α δ (J (virtualToReal delays τ))
      (xSeq (virtualToReal delays τ).val)
    set gT := gTrue (virtualToReal delays τ)
    set gH := slotGrad (virtualToReal delays τ)
    have hv : xSeq (virtualToReal delays τ).val - yStar (virtualToReal delays τ) =
        (xSeq (virtualToReal delays τ).val - xTilde τ.val) +
          (xTilde τ.val - yStar (virtualToReal delays τ)) := by abel
    have hg : G = (G - gT) + (gT - gH) + gH := by abel
    rw [hv, inner_add_right]
    conv_lhs => enter [2]; rw [hg]
    rw [inner_add_left, inner_add_left]; ring
  linarith

end DeterministicDecomposition

/-! ### 2. Virtual-Timeline Causality, Measurability, and Product-Measure Concentration -/

section CausalityAndConcentration

/-- Factor space at real slot `t` of the canonical one-point product sample space. -/
abbrev OnePointSlotSpace (d : ℕ) (Ξ : Type*) (m_t : ℕ) : Type _ :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (Fin m_t → Ξ)

/-- Canonical product sample space across `t : Fin T` for the one-point algorithm. -/
abbrev OnePointSampleSpace (d T : ℕ) (Ξ : Type*) (m : Fin T → ℕ) : Type _ :=
  ∀ t : Fin T, OnePointSlotSpace d Ξ (m t)

/-- Canonical product probability measure across uniform spherical directions and sample batches
`ξ` for the one-point algorithm. -/
def onePointProdMeasure {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (m : Fin T → ℕ) : Measure (OnePointSampleSpace d T Ξ m) :=
  Measure.pi fun t : Fin T ↦
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin (m t) ↦ P)

lemma onePointProdMeasure_def {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (m : Fin T → ℕ) :
    onePointProdMeasure (d := d) P m =
      Measure.pi fun t : Fin T ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (Measure.pi fun _ : Fin (m t) ↦ P) := by rfl

/-- The canonical product measure `onePointProdMeasure` is a probability measure whenever
`1 ≤ d` and `P` is a probability measure. -/
theorem isProbabilityMeasure_onePointProdMeasure {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (m : Fin T → ℕ) :
    IsProbabilityMeasure (onePointProdMeasure (d := d) P m) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [onePointProdMeasure_def]; infer_instance

private def onePointSlotGrad {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) : EuclideanSpace ℝ (Fin d) :=
  onePointGradEst α δ
    (fun i ↦ J s (onePointPlayed X r δ α η x₀ m delays J u ξ s) (ξ s i))
    (u s : EuclideanSpace ℝ (Fin d))

private lemma virtualProjSeq_onePoint_congr {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    {u u' : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ ξ' : ∀ t : Fin T, Fin (m t) → Ξ} {n : ℕ} (hn : n ≤ totalArrivals delays)
    (h : ∀ (j : ℕ) (hj : j < totalArrivals delays), j < n →
      u' (virtualToReal delays ⟨j, hj⟩) = u (virtualToReal delays ⟨j, hj⟩) ∧
      ξ' (virtualToReal delays ⟨j, hj⟩) = ξ (virtualToReal delays ⟨j, hj⟩)) :
    virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (onePointSlotGrad X r δ α η x₀ m delays J u' ξ') n =
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (onePointSlotGrad X r δ α η x₀ m delays J u ξ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hk_lt : k < totalArrivals delays := Nat.lt_of_succ_le hn
      rw [virtualProjSeq_succ_of_lt _ _ _ _ _ hk_lt, virtualProjSeq_succ_of_lt _ _ _ _ _ hk_lt]
      have hprev := ih k (Nat.lt_succ_self k) hk_lt.le
        (fun j hj hjk ↦ h j hj (Nat.lt_succ_of_lt hjk))
      set s := virtualToReal delays ⟨k, hk_lt⟩
      have hs_eq := h k hk_lt (Nat.lt_succ_self k)
      have hcum : cumArrivals delays s.val ≤ k := cumArrivals_virtualToReal_le delays ⟨k, hk_lt⟩
      have hx_eq : onePointIterate X r δ α η x₀ m delays J u' ξ' s.val =
          onePointIterate X r δ α η x₀ m delays J u ξ s.val := by
        rw [onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u' ξ' s.isLt.le,
          onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u ξ s.isLt.le]
        exact ih (cumArrivals delays s.val) (Nat.lt_succ_of_le hcum)
          (hcum.trans hk_lt.le) (fun j hj hjc ↦ h j hj (Nat.lt_succ_of_le (hjc.le.trans hcum)))
      rw [hprev]; congr 2
      dsimp only [onePointSlotGrad]
      rw [onePointPlayed_def, onePointPlayed_def, hx_eq, hs_eq.1, hs_eq.2]

/-- Real-slot causality invariance: for every `k ≤ s.val + delays s` with `k ≤ T`,
`onePointIterate` at step `k` is invariant under updating `(u, ξ)` at slot `s`. -/
theorem onePointSlotUpdate_invariant {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ)
    (s : Fin T) (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (b : Fin (m s) → Ξ)
    {k : ℕ} (hk : k ≤ s.val + delays s) (hkT : k ≤ T) :
    onePointIterate X r δ α η x₀ m delays J
        (Function.update u s u₀) (Function.update ξ s b) k =
      onePointIterate X r δ α η x₀ m delays J u ξ k := by
  rw [onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ hkT,
    onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ hkT]
  have hcum_le : cumArrivals delays k ≤ totalArrivals delays := by
    rw [← cumArrivals_horizon]; exact cumArrivals_mono delays hkT
  refine virtualProjSeq_onePoint_congr X r δ α η x₀ m delays J hcum_le fun j hj hjk ↦ ?_
  set q := virtualToReal delays ⟨j, hj⟩
  have hq_mem : q ∈ ((List.finRange T).take k).flatMap (sortedArrivals delays) := by
    have htake : (virtualTimeline delays).take (cumArrivals delays k) =
        ((List.finRange T).take k).flatMap (sortedArrivals delays) := by
      rw [show virtualTimeline delays =
          ((List.finRange T).take k).flatMap (sortedArrivals delays) ++
            ((List.finRange T).drop k).flatMap (sortedArrivals delays) by
          rw [virtualTimeline_def, ← List.flatMap_append, List.take_append_drop],
        cumArrivals_def, List.take_left]
    rw [← htake, List.mem_take_iff_getElem]
    exact ⟨j, by rw [← totalArrivals_def]; exact lt_min hjk hj, by simp [q, virtualToReal_def]⟩
  rcases List.mem_flatMap.mp hq_mem with ⟨t, ht, hqt⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_take_iff_getElem.mp ht
  simp only [List.length_finRange, List.getElem_finRange] at hidx hqt
  have hidx_lt : idx < k := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
  have hq_arr : q.val + delays q = idx := by simpa using mem_sortedArrivals_iff.mp hqt
  have hne : q ≠ s := fun h ↦ by subst h; omega
  exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩

/-- Every perturbed action `onePointPlayed` lies in the admissible set `X`. -/
theorem onePointPlayed_mem_X {d T : ℕ} {Ξ : Type*}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η : ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) :
    onePointPlayed X r δ α η x₀ m delays J u ξ t ∈ X := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  rw [onePointPlayed_def, onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u ξ t.isLt.le]
  exact add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr
    (virtualProjSeq_mem (shrunkenSet_nonempty h0 r δ) (isClosed_shrunkenSet hX_cl r δ)
      (convex_shrunkenSet hX_conv r δ) η hx₀ delays _ _)
    (norm_eq_of_mem_sphere (u t)).le

/-- Joint measurability of `virtualProjSeq`, `onePointIterate`, and `onePointPlayed` on
`OnePointSampleSpace` under Carathéodory cost regularity on `X`. -/
theorem measurable_onePoint_slot_evals {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {r δ α η : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    (∀ n ≤ totalArrivals delays, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (fun s ↦ onePointGradEst α δ
          (fun i ↦ J s (onePointPlayed X r δ α η x₀ m delays J
            (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s) ((ω s).2 i))
          ((ω s).1 : EuclideanSpace ℝ (Fin d))) n)) ∧
    (∀ k ≤ T, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      onePointIterate X r δ α η x₀ m delays J (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) k)) ∧
    (∀ t : Fin T, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      onePointPlayed X r δ α η x₀ m delays J (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) t)) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  set C := shrunkenSet X r δ
  have hC_cont := Optimization.continuous_convexProj (shrunkenSet_nonempty h0 r δ)
    (isClosed_shrunkenSet hX_cl r δ) (convex_shrunkenSet hX_conv r δ)
  have hJ_sub : ∀ t : Fin T, Measurable (fun p : ↥X × Ξ ↦ J t p.1.1 p.2) :=
    fun t ↦ measurable_cost_on_subtype hball hr (hJ_meas t) (hJ_lip t)
  have hemp : ∀ k, Measurable (empiricalCvar (m := k) α) :=
    fun k ↦ (lipschitzWith_empiricalCvar (m := k) hα).continuous.measurable
  have hu_val (s : Fin T) : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      ((ω s).1 : EuclideanSpace ℝ (Fin d))) :=
    continuous_subtype_val.measurable.comp (measurable_pi_apply s).fst
  have hξ_val (s : Fin T) (i : Fin (m s)) :
      Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦ (ω s).2 i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply s).snd
  have hvirt : ∀ n ≤ totalArrivals delays, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      virtualProjSeq C η x₀ delays (onePointSlotGrad X r δ α η x₀ m delays J
        (fun s ↦ (ω s).1) (fun s ↦ (ω s).2)) n) := by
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
        have hx_meas : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
            onePointIterate X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val) := by
          simp_rw [onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ s.isLt.le]
          exact ih _ (Nat.lt_succ_of_le hcum) (hcum.trans hk_lt.le)
        have hxHat : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
            onePointPlayed X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s) := by
          simp_rw [onePointPlayed_def]; exact hx_meas.add ((hu_val s).const_smul δ)
        have hvals : Measurable (fun (ω : OnePointSampleSpace d T Ξ m) (i : Fin (m s)) ↦
            J s (onePointPlayed X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s) ((ω s).2 i)) :=
          measurable_pi_iff.mpr fun i ↦ (hJ_sub s).comp
            ((hxHat.subtype_mk (h := fun ω ↦ onePointPlayed_mem_X hX_conv hX_cl hball hr hδ0 hδr
              hx₀ m delays J _ _ s)).prodMk (hξ_val s i))
        have hg_meas : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
            onePointSlotGrad X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s) := by
          dsimp only [onePointSlotGrad]; simp_rw [onePointGradEst_apply]
          exact (measurable_const.mul ((hemp _).comp hvals)).smul (hu_val s)
        simp_rw [virtualProjSeq_succ_of_lt C η x₀ delays _ hk_lt]
        exact hC_cont.measurable.comp (hprev.sub (hg_meas.const_smul η))
  have hiter : ∀ k ≤ T, Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      onePointIterate X r δ α η x₀ m delays J (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) k) := by
    intro k hk
    simp_rw [onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ hk]
    exact hvirt _ (by rw [← cumArrivals_horizon]; exact cumArrivals_mono delays hk)
  refine ⟨hvirt, hiter, fun t ↦ ?_⟩
  simp_rw [onePointPlayed_def]; exact (hiter t.val t.isLt.le).add ((hu_val t).const_smul δ)

/-- Measurability of the slot-`t` empirical CVaR estimation error on `OnePointSampleSpace`. -/
theorem measurable_onePointEmpErr {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} (hX_conv : Convex ℝ X)
    (hX_cl : IsClosed X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) (t : Fin T) :
    Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      |empiricalCvar α
          (fun i ↦ J t (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1)
            (fun r' ↦ (ω r').2) t) ((ω t).2 i)) -
        cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
          (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|) := by
  obtain ⟨hCvar_lip, _⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  have hJ_sub := measurable_cost_on_subtype hball hr (hJ_meas t) (hJ_lip t)
  have hxHat := (measurable_onePoint_slot_evals (η := η) hX_cl hX_conv hball hr hδ0 hδr hα hx₀
    m delays hJ_meas hJ_lip).2.2 t
  have hx_mem : ∀ ω : OnePointSampleSpace d T Ξ m,
      onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t ∈ X :=
    fun ω ↦ onePointPlayed_mem_X hX_conv hX_cl hball hr hδ0 hδr hx₀ m delays J _ _ t
  have hvals : Measurable (fun (ω : OnePointSampleSpace d T Ξ m) (i : Fin (m t)) ↦
      J t (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)
        ((ω t).2 i)) :=
    measurable_pi_iff.mpr fun i ↦ hJ_sub.comp ((hxHat.subtype_mk (h := hx_mem)).prodMk
      ((measurable_pi_apply i).comp (measurable_pi_apply t).snd))
  have hcvar : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
        (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)) :=
    ((hCvar_lip t).continuousOn.comp_continuous continuous_subtype_val
      (fun x : ↥X ↦ x.2)).measurable.comp (hxHat.subtype_mk (h := hx_mem))
  exact continuous_abs.measurable.comp
    (((lipschitzWith_empiricalCvar (m := m t) hα).continuous.measurable.comp hvals).sub hcvar)

/-- Pushforward of an abstract probability space with independent uniform-sphere directions and
i.i.d. noise batches agrees with `onePointProdMeasure`. -/
theorem map_eq_onePointProdMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {m : Fin T → ℕ}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ}
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    μ.map (fun ω t ↦ (u t ω, fun i ↦ ξ t i ω)) = onePointProdMeasure (d := d) P m := by
  have hbatch_map (t : Fin T) :
      μ.map (fun ω i ↦ ξ t i ω) = Measure.pi (fun _ : Fin (m t) ↦ P) := by
    rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      fun i ↦ (hξ_meas t i).aemeasurable).mp (hbatch_indep t)]
    congr 1; exact funext (hξ_law t)
  have hslot_map (t : Fin T) :
      μ.map (fun ω ↦ (u t ω, fun i ↦ ξ t i ω)) =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (Measure.pi fun _ : Fin (m t) ↦ P) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hu_meas t).aemeasurable
      (measurable_pi_iff.mpr (hξ_meas t)).aemeasurable).mp (huξ_indep t),
      hu_law t, hbatch_map t]
  rw [onePointProdMeasure, (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun t ↦ ((hu_meas t).prodMk (measurable_pi_iff.mpr (hξ_meas t))).aemeasurable).mp hslot_indep]
  congr 1; exact funext hslot_map

private lemma integral_onePoint_prod_slot_le {d n : ℕ} (hd : 1 ≤ d) {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {m : Fin (n + 1) → ℕ}
    (t : Fin (n + 1)) {f : OnePointSampleSpace d (n + 1) Ξ m → ℝ} (B C : ℝ)
    (hf_meas : Measurable f) (hf_bd : ∀ ω, |f ω| ≤ B) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hslice : ∀ (w : ∀ j : Fin n, OnePointSlotSpace d Ξ (m (t.succAbove j)))
        (ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∫ ξt : Fin (m t) → Ξ,
          f ((MeasurableEquiv.piFinSuccAbove
            (fun r' ↦ OnePointSlotSpace d Ξ (m r')) t).symm ((ut, ξt), w))
          ∂Measure.pi (fun _ : Fin (m t) ↦ P) ≤ C) :
    ∫ ω : OnePointSampleSpace d (n + 1) Ξ m, f ω ∂onePointProdMeasure (d := d) P m ≤ C := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let αSlot : Fin (n + 1) → Type _ := fun r' ↦ OnePointSlotSpace d Ξ (m r')
  let νSlot : ∀ r' : Fin (n + 1), Measure (αSlot r') :=
    fun r' ↦ μS.prod (Measure.pi fun _ : Fin (m r') ↦ P)
  have _ (r' : Fin (n + 1)) : IsProbabilityMeasure (νSlot r') := by dsimp [νSlot]; infer_instance
  let μBatch : Measure (Fin (m t) → Ξ) := Measure.pi fun _ : Fin (m t) ↦ P
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  rw [onePointProdMeasure_def]
  refine integral_piFinSuccAbove_slot_le νSlot t B C hf_meas hf_bd hf_nn fun w ↦ ?_
  have hint_zt : Integrable (fun zt : αSlot t ↦ f (e.symm (zt, w))) (μS.prod μBatch) :=
    Integrable.of_bound
      ((hf_meas.comp e.symm.measurable).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun zt ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)
  rw [show νSlot t = μS.prod μBatch from rfl, integral_prod _ hint_zt]
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ut ↦
    integral_nonneg fun _ ↦ hf_nn _) (integrable_const _)
    (Filter.Eventually.of_forall (hslice w))).trans_eq (by simp [probReal_univ])

private lemma onePointPlayed_piFinSuccAbove_const {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin (n + 1) → ℕ)
    (J : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (t : Fin (n + 1)) (ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξt ξ₀ : Fin (m t) → Ξ)
    (w : ∀ j : Fin n, OnePointSlotSpace d Ξ (m (t.succAbove j))) :
    onePointPlayed X r δ α η x₀ m delays J
      (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
        (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) r').1)
      (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
        (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) r').2) t =
    onePointPlayed X r δ α η x₀ m delays J
      (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
        (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξ₀), w) r').1)
      (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
        (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξ₀), w) r').2) t := by
  let αSlot : Fin (n + 1) → Type _ := fun q ↦ OnePointSlotSpace d Ξ (m q)
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  have hupd := piFinSuccAbove_symm_eq_update (α := αSlot) t (ut, ξt) (ut, ξ₀) w
  have hu_eq : (fun r' ↦ (e.symm ((ut, ξt), w) r').1) =
      Function.update (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1) t ut := by
    funext r'; rw [hupd]
    by_cases h : r' = t
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hξ_eq : (fun r' ↦ (e.symm ((ut, ξt), w) r').2) =
      Function.update (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t ξt := by
    funext r'; rw [hupd]
    by_cases h : r' = t
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hut : (e.symm ((ut, ξt), w) t).1 = ut :=
    congrArg (fun p : αSlot t × _ ↦ p.1.1) (e.apply_symm_apply ((ut, ξt), w))
  have hu₀ : (e.symm ((ut, ξ₀), w) t).1 = ut :=
    congrArg (fun p : αSlot t × _ ↦ p.1.1) (e.apply_symm_apply ((ut, ξ₀), w))
  change onePointPlayed X r δ α η x₀ m delays J
      (fun r' ↦ (e.symm ((ut, ξt), w) r').1) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t =
    onePointPlayed X r δ α η x₀ m delays J
      (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1) (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t
  rw [onePointPlayed_def, onePointPlayed_def, hu_eq, hξ_eq, hut, hu₀,
    onePointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ t ut ξt
      (Nat.le_add_right _ _) t.isLt.le]

/-- Product-space expectation bound for the slot-`t` empirical CVaR estimation error:
`𝔼[|CVaR_α(F̂_t) - C_t(x̂_t)|] ≤ (8 U / α) / √(m t)`. -/
theorem integral_empiricalCvar_sub_cvarCost_prod_le {d T : ℕ} (hd : 1 ≤ d)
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
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (t : Fin T) :
    ∫ ω : OnePointSampleSpace d T Ξ m,
      |empiricalCvar α
          (fun i ↦ J t
            (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)
            ((ω t).2 i)) -
        cvarCost P α (J t)
          (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|
      ∂onePointProdMeasure (d := d) P m ≤
      (8 * U / α) / Real.sqrt (m t : ℝ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos t).ne'; subst hn
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty (Fin (m t)) := ⟨⟨0, hm_pos t⟩⟩
  have herr_meas := measurable_onePointEmpErr (P := P) (η := η) hX_conv hX_cl hball hr hδ0.le
    hδr hα hU hx₀ m delays hJ_meas hJ_bound hJ_lip t
  have herr_bd (ω : OnePointSampleSpace d (n + 1) Ξ m) :
      |(|empiricalCvar α (fun i ↦ J t
          (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)
          ((ω t).2 i)) -
        cvarCost P α (J t)
          (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|)| ≤
        2 * U := by
    have hx := onePointPlayed_mem_X (α := α) (η := η) hX_conv hX_cl hball hr hδ0.le hδr hx₀
      m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t
    have h1 := abs_empiricalCvar_le (hm_pos t) hα (fun i ↦ hJ_bound t _ hx ((ω t).2 i))
    have h2 := abs_cvarCost_le (P := P) hU hα (hJ_meas t _ hx).aemeasurable
      (Filter.Eventually.of_forall (hJ_bound t _ hx))
    rw [abs_abs]; exact (abs_sub _ _).trans (by linarith)
  refine integral_onePoint_prod_slot_le hd t (2 * U) ((8 * U / α) / Real.sqrt (m t : ℝ))
    herr_meas herr_bd (fun _ ↦ abs_nonneg _) fun w ut ↦ ?_
  let αSlot : Fin (n + 1) → Type _ := fun r' ↦ OnePointSlotSpace d Ξ (m r')
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  let μBatch : Measure (Fin (m t) → Ξ) := Measure.pi fun _ : Fin (m t) ↦ P
  let ξ₀ : Fin (m t) → Ξ := fun _ ↦ Classical.arbitrary Ξ
  let z : EuclideanSpace ℝ (Fin d) := onePointPlayed X r δ α η x₀ m delays J
    (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1) (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t
  have hz_mem : z ∈ X := onePointPlayed_mem_X hX_conv hX_cl hball hr hδ0.le hδr hx₀ m delays J _ _ t
  have hval (ξt : Fin (m t) → Ξ) :
      |empiricalCvar α (fun i ↦ J t (onePointPlayed X r δ α η x₀ m delays J
            (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
              (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) r').1)
            (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
              (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) r').2) t)
            (((MeasurableEquiv.piFinSuccAbove
              (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) t).2 i)) -
          cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
            (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
              (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) r').1)
            (fun r' ↦ ((MeasurableEquiv.piFinSuccAbove
              (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm ((ut, ξt), w) r').2) t)| =
        |empiricalCvar α (fun i ↦ J t z (ξt i)) - cvarCost P α (J t) z| := by
    have hcomp : (e.symm ((ut, ξt), w) t).2 = ξt :=
      congrArg (fun p : αSlot t × _ ↦ p.1.2) (e.apply_symm_apply ((ut, ξt), w))
    have hplayed := onePointPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut ξt ξ₀ w
    change |empiricalCvar α (fun i ↦ J t (onePointPlayed X r δ α η x₀ m delays J
          (fun r' ↦ (e.symm ((ut, ξt), w) r').1) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t)
          ((e.symm ((ut, ξt), w) t).2 i)) -
        cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
          (fun r' ↦ (e.symm ((ut, ξt), w) r').1) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t)| = _
    dsimp only [e, αSlot] at hcomp ⊢
    rw [hplayed, hcomp]
  rw [integral_congr_ae (Filter.Eventually.of_forall hval)]
  have hm_meas : Measurable (fun ξt : Fin (m t) → Ξ ↦ fun i ↦ J t z (ξt i)) :=
    measurable_pi_iff.mpr fun i ↦ (hJ_meas t z hz_mem).comp (measurable_pi_apply i)
  have h_isProb : IsProbabilityMeasure (P.map (J t z)) :=
    (Measure.isProbabilityMeasure_map_iff (hJ_meas t z hz_mem).aemeasurable).mpr ‹_›
  have hks : (∫ ξt : Fin (m t) → Ξ,
      (2 * U / α) * ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ J t z (ξt i)) : Measure ℝ)
        (P.map (J t z)) ∂μBatch) ≤ (8 * U / α) / Real.sqrt (m t : ℝ) := by
    rw [integral_const_mul, ← integral_map hm_meas.aemeasurable
        (ProbabilityTheory.measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype
          (κ := Fin (m t)) (P.map (J t z))).aestronglyMeasurable,
      Measure.pi_map_pi fun _ ↦ (hJ_meas t z hz_mem).aemeasurable]
    have hle := ProbabilityTheory.integral_kolmogorovSmirnovDist_empiricalMeasureOfFintype_le
      (κ := Fin (m t)) (P.map (J t z))
    rw [Fintype.card_fin] at hle
    exact (mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) hα.1.le)).trans_eq (by ring)
  refine (integral_mono ?_ ?_ fun ξt ↦ ?_).trans hks
  · refine Integrable.of_bound (continuous_abs.measurable.comp
      (((lipschitzWith_empiricalCvar (m := m t) hα).continuous.measurable.comp hm_meas).sub
        measurable_const)).aestronglyMeasurable (2 * U) (Filter.Eventually.of_forall fun ξt ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_empiricalCvar_le (hm_pos t) hα (fun i ↦ hJ_bound t z hz_mem (ξt i))
    have h2 := abs_cvarCost_le (P := P) hU hα (hJ_meas t z hz_mem).aemeasurable
      (Filter.Eventually.of_forall (hJ_bound t z hz_mem))
    exact (abs_sub _ _).trans (by linarith)
  · exact (Integrable.of_bound
      ((ProbabilityTheory.measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype
        (P.map (J t z))).comp hm_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξt ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (ProbabilityTheory.kolmogorovSmirnovDist_nonneg _ _)]
        exact ProbabilityTheory.kolmogorovSmirnovDist_le_one _ _)).const_mul _
  · have hsub := abs_empiricalCvar_sub_cvar_le (P := P) (hm_pos t) hα
      (hJ_meas t z hz_mem).aemeasurable (hJ_bound t z hz_mem) ξt
    rwa [empiricalSampleMeasure_of_pos (hm_pos t), ← cvarCost_apply] at hsub

/-- Product-space Kolmogorov–Smirnov confidence bound at real slot `t`: the event that the
empirical CVaR estimation error exceeds `(18 * U / α) * √(log (4 * T / γ) / (2 * m t))` has
probability at most `γ / (2 * T)`. -/
theorem measureReal_ks_onePoint_prod_le {d T : ℕ} (hd : 1 ≤ d)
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
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (t : Fin T) :
    (onePointProdMeasure (d := d) P m).real
      {ω : OnePointSampleSpace d T Ξ m |
        (18 * U / α) * Real.sqrt (Real.log (4 * (T : ℝ) / γ) / (2 * (m t : ℝ))) <
          |empiricalCvar α
              (fun i ↦ J t
                (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)
                ((ω t).2 i)) -
            cvarCost P α (J t)
              (onePointPlayed X r δ α η x₀ m delays J
                (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|} ≤
      γ / (2 * (T : ℝ)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos t).ne'; subst hn
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty (Fin (m t)) := ⟨⟨0, hm_pos t⟩⟩
  let thr : ℝ := (18 * U / α) * Real.sqrt (Real.log (4 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
  let S : Set (OnePointSampleSpace d (n + 1) Ξ m) :=
    {ω | thr < |empiricalCvar α
        (fun i ↦ J t
          (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)
          ((ω t).2 i)) -
      cvarCost P α (J t)
        (onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_onePointEmpErr (P := P) (η := η) hX_conv hX_cl hball hr hδ0.le hδr hα hU hx₀
      m delays hJ_meas hJ_bound hJ_lip t)
  let μ₁ := onePointProdMeasure (d := d) P m
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_onePointProdMeasure hd P m
  rw [← MeasureTheory.integral_indicator_one hS_meas]
  refine (integral_onePoint_prod_slot_le hd t 1 (γ / (2 * ((n + 1 : ℕ) : ℝ)))
    (measurable_one.indicator hS_meas)
    (fun ω ↦ by
      have hind_nn : 0 ≤ S.indicator (1 : OnePointSampleSpace d (n + 1) Ξ m → ℝ) ω :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      rw [abs_of_nonneg hind_nn]
      by_cases hω : ω ∈ S <;> simp [hω])
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun w ut ↦ ?_).trans_eq rfl
  let αSlot : Fin (n + 1) → Type _ := fun r' ↦ OnePointSlotSpace d Ξ (m r')
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  let μBatch : Measure (Fin (m t) → Ξ) := Measure.pi fun _ : Fin (m t) ↦ P
  let ξ₀ : Fin (m t) → Ξ := fun _ ↦ Classical.arbitrary Ξ
  let z : EuclideanSpace ℝ (Fin d) := onePointPlayed X r δ α η x₀ m delays J
    (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1) (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t
  have hz_mem : z ∈ X := onePointPlayed_mem_X hX_conv hX_cl hball hr hδ0.le hδr hx₀ m delays J _ _ t
  let S_slice : Set (Fin (m t) → Ξ) := {ξt | e.symm ((ut, ξt), w) ∈ S}
  have hS_slice_meas : MeasurableSet S_slice :=
    (hS_meas.preimage e.symm.measurable).preimage
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have h_ind_eq : (fun ξt : Fin (m t) → Ξ ↦
      S.indicator (1 : OnePointSampleSpace d (n + 1) Ξ m → ℝ) (e.symm ((ut, ξt), w))) =
      S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) := by
    ext ξt; simp [S_slice, Set.indicator_apply]
  rw [h_ind_eq, MeasureTheory.integral_indicator_one hS_slice_meas]
  have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hT_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hδ_KS : γ / (2 * ((n + 1 : ℕ) : ℝ)) ∈ Set.Ioc 0 1 :=
    ⟨div_pos hγ.1 (by positivity), (div_le_one (by positivity)).mpr (by nlinarith [hγ.2, hT_ge1])⟩
  have hlog_eq : 2 / (γ / (2 * ((n + 1 : ℕ) : ℝ))) = 4 * ((n + 1 : ℕ) : ℝ) / γ := by
    field_simp [hT_pos.ne', hγ.1.ne']; ring
  have hsub : S_slice ⊆ {ξt : Fin (m t) → Ξ |
      9 * Real.sqrt (Real.log (2 / (γ / (2 * ((n + 1 : ℕ) : ℝ)))) /
        (2 * (Fintype.card (Fin (m t)) : ℝ))) ≤
        ProbabilityTheory.kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ J t z (ξt i)) : Measure ℝ)
          (P.map (J t z))} := by
    intro ξt hξt
    have hcomp : (e.symm ((ut, ξt), w) t).2 = ξt :=
      congrArg (fun p : αSlot t × _ ↦ p.1.2) (e.apply_symm_apply ((ut, ξt), w))
    have hplayed := onePointPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut ξt ξ₀ w
    change thr < |empiricalCvar α (fun i ↦ J t (onePointPlayed X r δ α η x₀ m delays J
        (fun r' ↦ (e.symm ((ut, ξt), w) r').1) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t)
        ((e.symm ((ut, ξt), w) t).2 i)) -
      cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
        (fun r' ↦ (e.symm ((ut, ξt), w) r').1) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t)| at hξt
    dsimp only [e, αSlot] at hξt hcomp
    rw [hplayed, hcomp] at hξt
    change thr < |empiricalCvar α (fun i ↦ J t z (ξt i)) - cvarCost P α (J t) z| at hξt
    change 9 * Real.sqrt (Real.log (2 / (γ / (2 * ((n + 1 : ℕ) : ℝ)))) /
      (2 * (Fintype.card (Fin (m t)) : ℝ))) ≤ _
    have hcvar := abs_empiricalCvar_sub_cvar_le (P := P) (hm_pos t) hα
      (hJ_meas t z hz_mem).aemeasurable (hJ_bound t z hz_mem) ξt
    rw [empiricalSampleMeasure_of_pos (hm_pos t), ← cvarCost_apply] at hcvar
    rw [Fintype.card_fin, hlog_eq]
    by_cases hU0 : U = 0
    · subst hU0; dsimp only [thr] at hξt
      simp only [mul_zero, zero_div, zero_mul] at hξt hcvar
      linarith
    · have h2U_pos : 0 < 2 * U / α := div_pos (by positivity) hα.1
      have hlt : (2 * U / α) *
          (9 * Real.sqrt (Real.log (4 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))) <
          (2 * U / α) * ProbabilityTheory.kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ J t z (ξt i)) : Measure ℝ)
            (P.map (J t z)) :=
        ((show (2 * U / α) *
              (9 * Real.sqrt (Real.log (4 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))) =
              thr by dsimp only [thr]; ring).trans_lt hξt).trans_le hcvar
      exact le_of_lt ((mul_lt_mul_iff_right₀ h2U_pos).mp hlt)
  refine (measureReal_mono hsub).trans ?_
  have hX_meas (i : Fin (m t)) : Measurable (fun ξt : Fin (m t) → Ξ ↦ J t z (ξt i)) :=
    (hJ_meas t z hz_mem).comp (measurable_pi_apply i)
  have hX_indep : ProbabilityTheory.iIndepFun (fun i (ξt : Fin (m t) → Ξ) ↦ J t z (ξt i)) μBatch :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin (m t) ↦ P) (X := fun _ ↦ J t z)
      fun _ ↦ (hJ_meas t z hz_mem).aemeasurable
  have hX_map (i : Fin (m t)) : μBatch.map (fun ξt ↦ J t z (ξt i)) = P.map (J t z) := by
    change Measure.map (J t z ∘ fun ξt : Fin (m t) → Ξ ↦ ξt i) μBatch = _
    rw [← Measure.map_map (hJ_meas t z hz_mem) (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin (m t) ↦ P) i).map_eq]
  exact ProbabilityTheory.measureReal_kolmogorovSmirnovDist_rv_ge_sqrt_log_le
    hX_meas hX_indep hX_map hδ_KS

/-- Virtual-slot spherical martingale difference term for Algorithm 1 on `OnePointSampleSpace`. -/
def onePointMartTerm {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (τ : Fin (totalArrivals delays)) (ω : OnePointSampleSpace d T Ξ m) : ℝ :=
  let s := virtualToReal delays τ
  let xGen := onePointIterate X r δ α η x₀ m delays J
    (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) s.val
  let xHat := onePointPlayed X r δ α η x₀ m delays J
    (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) s
  let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays
    (fun q ↦ onePointGradEst α δ
      (fun i ↦ J q (onePointPlayed X r δ α η x₀ m delays J
        (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) q) ((ω q).2 i))
      ((ω q).1 : EuclideanSpace ℝ (Fin d))) τ.val
  ⟪smoothedCvarGrad P α δ (J s) xGen -
      ((d : ℝ) / δ * cvarCost P α (J s) xHat) • ((ω s).1 : EuclideanSpace ℝ (Fin d)),
    xVirt - shrunkenPoint r δ (xStar s.val)⟫

theorem onePointMartTerm_apply {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (τ : Fin (totalArrivals delays)) (ω : OnePointSampleSpace d T Ξ m) :
    onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω =
      ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
          (onePointIterate X r δ α η x₀ m delays J
            (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) (virtualToReal delays τ).val) -
        ((d : ℝ) / δ * cvarCost P α (J (virtualToReal delays τ))
            (onePointPlayed X r δ α η x₀ m delays J
              (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) (virtualToReal delays τ))) •
          ((ω (virtualToReal delays τ)).1 : EuclideanSpace ℝ (Fin d)),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (fun q ↦ onePointGradEst α δ
            (fun i ↦ J q (onePointPlayed X r δ α η x₀ m delays J
              (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) q) ((ω q).2 i))
            ((ω q).1 : EuclideanSpace ℝ (Fin d))) τ.val -
        shrunkenPoint r δ (xStar (virtualToReal delays τ).val)⟫ := by rfl

/-- Measurability, uniform boundedness, causal invariance under future-slot updates, and
zero conditional slice expectation of `onePointMartTerm`. -/
theorem onePointMartTerm_meas_bdd_zero {d T : ℕ} (hd : 1 ≤ d) {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U D_x : ℝ} (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (τ : Fin (totalArrivals delays)) :
    Measurable (onePointMartTerm P X r δ α η x₀ m delays J xStar τ) ∧
    (∀ ω, |onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω| ≤
      ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x) ∧
    (∀ (k : ℕ), k < τ.val → ∀ (hkt : k < totalArrivals delays)
      (ω : OnePointSampleSpace d T Ξ m) z,
      onePointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩
        (Function.update ω (virtualToReal delays τ) z) =
      onePointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩ ω) ∧
    (∀ ω : OnePointSampleSpace d T Ξ m,
      ∫ z, onePointMartTerm P X r δ α η x₀ m delays J xStar τ
        (Function.update ω (virtualToReal delays τ) z) ∂
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (Measure.pi fun _ : Fin (m (virtualToReal delays τ)) ↦ P)) = 0) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let E := EuclideanSpace ℝ (Fin d); let μS := TauCeti.Probability.uniformSphereMeasure E
  have h0 : (0 : E) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  set s := virtualToReal delays τ
  obtain ⟨hCvar_lip, hCvar_bd⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  have hm := measurable_onePoint_slot_evals (η := η) hX_cl hX_conv hball hr hδ0.le hδr hα hx₀
    m delays hJ_meas hJ_lip
  have hxSeq_mem (ω : OnePointSampleSpace d T Ξ m) :
      onePointIterate X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val ∈
        shrunkenSet X r δ := by
    rw [onePointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ s.isLt.le]
    exact virtualProjSeq_mem (shrunkenSet_nonempty h0 r δ) (isClosed_shrunkenSet hX_cl r δ)
      (convex_shrunkenSet hX_conv r δ) η hx₀ delays _ _
  have hgrad_meas : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      smoothedCvarGrad P α δ (J s) (onePointIterate X r δ α η x₀ m delays J
        (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val)) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_smoothedCvarGrad hd hX_conv hball
      hr hδ0 hδr (hCvar_lip s))).measurable.comp
        ((hm.2.1 s.val s.isLt.le).subtype_mk (h := hxSeq_mem))
  have hcvar_meas : Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      ((d : ℝ) / δ * cvarCost P α (J s) (onePointPlayed X r δ α η x₀ m delays J
        (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s)) • ((ω s).1 : E)) :=
    (measurable_const.mul
      (((hCvar_lip s).continuousOn.comp_continuous continuous_subtype_val
        (fun x : ↥X ↦ x.2)).measurable.comp ((hm.2.2 s).subtype_mk (h := fun ω ↦
          onePointPlayed_mem_X hX_conv hX_cl hball hr hδ0.le hδr hx₀ m delays J _ _ s)))).smul
      (continuous_subtype_val.measurable.comp (measurable_pi_apply s).fst)
  have hmart_meas : Measurable (onePointMartTerm P X r δ α η x₀ m delays J xStar τ) := by
    refine continuous_inner.measurable.comp ((hgrad_meas.sub hcvar_meas).prodMk ?_)
    exact (hm.1 τ.val τ.isLt.le).sub measurable_const
  have hmart_bdd : ∀ ω, |onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω| ≤
      ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x := fun ω ↦ by
    have hgn := norm_smoothedCvarGrad_le hd hX_conv hball hr hδ0 hδr (hCvar_lip s) (hxSeq_mem ω)
    have hgt : ‖((d : ℝ) / δ * cvarCost P α (J s) (onePointPlayed X r δ α η x₀ m delays J
        (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s)) • ((ω s).1 : E)‖ ≤ (d : ℝ) * U / δ := by
      rw [norm_smul, norm_eq_of_mem_sphere (ω s).1, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ)]
      have hc := hCvar_bd s _ (onePointPlayed_mem_X (η := η) (α := α) hX_conv hX_cl hball hr
        hδ0.le hδr hx₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s)
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
    let gHat := onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2)
    have hxv := virtualProjSeq_mem (shrunkenSet_nonempty h0 r δ) (isClosed_shrunkenSet hX_cl r δ)
      (convex_shrunkenSet hX_conv r δ) η hx₀ delays gHat τ.val
    have hyv := shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0.le hδr (hxStar s.val s.isLt)
    have hxd := hD_x _ (shrunkenSet_subset X r δ hxv) _ (shrunkenSet_subset X r δ hyv)
    have hdx_nn : 0 ≤ D_x := (norm_nonneg _).trans hxd
    rw [onePointMartTerm_apply]
    calc |⟪smoothedCvarGrad P α δ (J s) (onePointIterate X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val) -
            ((d : ℝ) / δ * cvarCost P α (J s) (onePointPlayed X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s)) • ((ω s).1 : E),
            virtualProjSeq (shrunkenSet X r δ) η x₀ delays gHat τ.val -
              shrunkenPoint r δ (xStar s.val)⟫|
        ≤ ‖smoothedCvarGrad P α δ (J s) (onePointIterate X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val) -
            ((d : ℝ) / δ * cvarCost P α (J s) (onePointPlayed X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s)) • ((ω s).1 : E)‖ *
            ‖virtualProjSeq (shrunkenSet X r δ) η x₀ delays gHat τ.val -
              shrunkenPoint r δ (xStar s.val)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖smoothedCvarGrad P α δ (J s) (onePointIterate X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val)‖ +
            ‖((d : ℝ) / δ * cvarCost P α (J s) (onePointPlayed X r δ α η x₀ m delays J
              (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s)) • ((ω s).1 : E)‖) * D_x :=
          mul_le_mul (norm_sub_le _ _) hxd (norm_nonneg _) (by positivity)
      _ ≤ ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x :=
          mul_le_mul_of_nonneg_right (add_le_add hgn hgt) hdx_nn
  have hupd_proj (ω : OnePointSampleSpace d T Ξ m) z :
      (fun q ↦ (Function.update ω s z q).1) = Function.update (fun q ↦ (ω q).1) s z.1 ∧
      (fun q ↦ (Function.update ω s z q).2) = Function.update (fun q ↦ (ω q).2) s z.2 :=
    ⟨funext fun q ↦ by
        by_cases h : q = s
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h],
      funext fun q ↦ by
        by_cases h : q = s
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]⟩
  have hinv_past : ∀ (k : ℕ), k < τ.val → ∀ (hkt : k < totalArrivals delays)
      (ω : OnePointSampleSpace d T Ξ m) z,
      onePointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩ (Function.update ω s z) =
      onePointMartTerm P X r δ α η x₀ m delays J xStar ⟨k, hkt⟩ ω := by
    intro k hk hkt ω z; obtain ⟨hu_u, hξ_u⟩ := hupd_proj ω z
    set τ' : Fin (totalArrivals delays) := ⟨k, hkt⟩; set s' := virtualToReal delays τ'
    have hs'_ne : s' ≠ s := fun h ↦ absurd (congrArg Fin.val (virtualToReal_injective delays h))
      (ne_of_lt hk)
    have hs'_le : s'.val ≤ s.val + delays s := by
      have hvir := (virtualToReal_lt_iff delays τ' τ).mp hk
      change s'.val + delays s' < s.val + delays s ∨
        (s'.val + delays s' = s.val + delays s ∧ s' < s) at hvir
      omega
    have hx_eq : onePointIterate X r δ α η x₀ m delays J (fun q ↦ (Function.update ω s z q).1)
        (fun q ↦ (Function.update ω s z q).2) s'.val =
        onePointIterate X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s'.val := by
      rw [hu_u, hξ_u]
      exact onePointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ s z.1 z.2 hs'_le s'.isLt.le
    have hxp_eq : onePointPlayed X r δ α η x₀ m delays J (fun q ↦ (Function.update ω s z q).1)
        (fun q ↦ (Function.update ω s z q).2) s' =
        onePointPlayed X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s' := by
      rw [onePointPlayed_def, onePointPlayed_def, hx_eq]
      rw [Function.update_of_ne hs'_ne]
    have hv_eq : virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update ω s z q).1)
          (fun q ↦ (Function.update ω s z q).2)) τ'.val =
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2))
          τ'.val := by
      refine virtualProjSeq_onePoint_congr X r δ α η x₀ m delays J hkt.le fun j hj hjk ↦ ?_
      have hjk' : j < τ.val := lt_trans hjk hk
      have hj_ne : virtualToReal delays ⟨j, hj⟩ ≠ s := fun h ↦
        absurd (congrArg Fin.val (virtualToReal_injective delays h)) (ne_of_lt hjk')
      exact ⟨congrArg Prod.fst (Function.update_of_ne hj_ne z ω),
        congrArg Prod.snd (Function.update_of_ne hj_ne z ω)⟩
    simp only [onePointMartTerm_apply]
    change ⟪smoothedCvarGrad P α δ (J s') _ -
        ((d : ℝ) / δ * cvarCost P α (J s') _) • ((Function.update ω s z s').1 : E),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update ω s z q).1)
            (fun q ↦ (Function.update ω s z q).2)) τ'.val -
          shrunkenPoint r δ (xStar s'.val)⟫ =
      ⟪smoothedCvarGrad P α δ (J s') _ -
          ((d : ℝ) / δ * cvarCost P α (J s') _) • ((ω s').1 : E),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2))
          τ'.val - shrunkenPoint r δ (xStar s'.val)⟫
    rw [hx_eq, hxp_eq, hv_eq, Function.update_of_ne hs'_ne z ω]
  refine ⟨hmart_meas, hmart_bdd, hinv_past, fun ω ↦ ?_⟩
  let μBatch := Measure.pi fun _ : Fin (m s) ↦ P
  let xBase := onePointIterate X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2) s.val
  let xVirtBase := virtualProjSeq (shrunkenSet X r δ) η x₀ delays
    (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (ω q).1) (fun q ↦ (ω q).2)) τ.val
  have hxBase_mem : xBase ∈ shrunkenSet X r δ := hxSeq_mem ω
  have hx_upd (z : OnePointSlotSpace d Ξ (m s)) : onePointIterate X r δ α η x₀ m delays J
      (fun q ↦ (Function.update ω s z q).1)
      (fun q ↦ (Function.update ω s z q).2) s.val = xBase := by
    obtain ⟨hu_u, hξ_u⟩ := hupd_proj ω z; rw [hu_u, hξ_u]
    exact onePointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ s z.1 z.2 (Nat.le_add_right _ _)
      s.isLt.le
  have hv_upd (z : OnePointSlotSpace d Ξ (m s)) : virtualProjSeq (shrunkenSet X r δ) η x₀ delays
      (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update ω s z q).1)
        (fun q ↦ (Function.update ω s z q).2)) τ.val = xVirtBase := by
    refine virtualProjSeq_onePoint_congr X r δ α η x₀ m delays J τ.isLt.le fun j hj hjk ↦ ?_
    have hj_ne : virtualToReal delays ⟨j, hj⟩ ≠ s := fun h ↦ by
      have := congrArg Fin.val (virtualToReal_injective delays h); change j = τ.val at this; omega
    exact ⟨congrArg Prod.fst (Function.update_of_ne hj_ne z ω),
      congrArg Prod.snd (Function.update_of_ne hj_ne z ω)⟩
  have hfn_eq : (fun z : OnePointSlotSpace d Ξ (m s) ↦
      onePointMartTerm P X r δ α η x₀ m delays J xStar τ (Function.update ω s z)) = fun z ↦
      ⟪xVirtBase - shrunkenPoint r δ (xStar s.val), smoothedCvarGrad P α δ (J s) xBase -
        ((d : ℝ) / δ * cvarCost P α (J s) (xBase + δ • (z.1 : E))) • (z.1 : E)⟫ := by
    ext z; simp only [onePointMartTerm_apply]
    change ⟪smoothedCvarGrad P α δ (J s) _ -
        ((d : ℝ) / δ * cvarCost P α (J s) _) • ((Function.update ω s z s).1 : E),
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (onePointSlotGrad X r δ α η x₀ m delays J (fun q ↦ (Function.update ω s z q).1)
            (fun q ↦ (Function.update ω s z q).2)) τ.val -
        shrunkenPoint r δ (xStar s.val)⟫ = _
    rw [onePointPlayed_def, hx_upd z, hv_upd z, Function.update_self, real_inner_comm]
  rw [hfn_eq]
  have hcont_g : Continuous (fun u₀ : Metric.sphere (0 : E) 1 ↦
      ((d : ℝ) / δ * cvarCost P α (J s) (xBase + δ • (u₀ : E))) • (u₀ : E)) :=
    (continuous_const.mul ((hCvar_lip s).continuousOn.comp_continuous
      ((continuous_subtype_val.const_smul δ).const_add xBase) fun u₀ ↦
        add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le)).smul continuous_subtype_val
  have hint_g : Integrable (fun u₀ : Metric.sphere (0 : E) 1 ↦
      ((d : ℝ) / δ * cvarCost P α (J s) (xBase + δ • (u₀ : E))) • (u₀ : E)) μS :=
    (integrable_const ((d : ℝ) * U / δ)).mono' hcont_g.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u₀ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere u₀, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ)]
        have hc := hCvar_bd s _ (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr
          hxBase_mem (norm_eq_of_mem_sphere u₀).le)
        exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring))
  have hint_prod : Integrable (fun z : OnePointSlotSpace d Ξ (m s) ↦
      ⟪xVirtBase - shrunkenPoint r δ (xStar s.val), smoothedCvarGrad P α δ (J s) xBase -
        ((d : ℝ) / δ * cvarCost P α (J s) (xBase + δ • (z.1 : E))) • (z.1 : E)⟫)
      (μS.prod μBatch) :=
    (integrable_const (((L₀ : ℝ) + (d : ℝ) * U / δ) *
        ‖xVirtBase - shrunkenPoint r δ (xStar s.val)‖)).mono'
      ((continuous_const.inner (continuous_const.sub hcont_g)).measurable.comp
        measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_comm _ _))
        have hgn := norm_smoothedCvarGrad_le hd hX_conv hball hr hδ0 hδr (hCvar_lip s) hxBase_mem
        have hgt : ‖((d : ℝ) / δ * cvarCost P α (J s) (xBase + δ • (z.1 : E))) • (z.1 : E)‖ ≤
            (d : ℝ) * U / δ := by
          rw [norm_smul, norm_eq_of_mem_sphere z.1, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ)]
          have hc := hCvar_bd s _ (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr
            hxBase_mem (norm_eq_of_mem_sphere z.1).le)
          exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
        exact (norm_sub_le _ _).trans (add_le_add hgn hgt))
  rw [integral_prod _ hint_prod]
  simp only [integral_const, probReal_univ, one_smul]
  let diffFn : Metric.sphere (0 : E) 1 → E := fun u₀ ↦
    smoothedCvarGrad P α δ (J s) xBase -
      ((d : ℝ) / δ * cvarCost P α (J s) (xBase + δ • (u₀ : E))) • (u₀ : E)
  have hdiff_int : Integrable diffFn μS := (integrable_const _).sub hint_g
  change (∫ u₀ : Metric.sphere (0 : E) 1,
      ⟪xVirtBase - shrunkenPoint r δ (xStar s.val), diffFn u₀⟫ ∂μS) = 0
  rw [_root_.integral_inner hdiff_int]
  dsimp only [diffFn]
  rw [integral_sub (integrable_const _) hint_g, integral_const, probReal_univ, one_smul,
    ← smoothedCvarGrad_apply, sub_self, inner_zero_right]

/-- Zero expectation of the one-point spherical martingale sum on `onePointProdMeasure`. -/
theorem integral_onePointMartingale_prod_eq_zero {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x : ℝ} {L₀ : ℝ≥0}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    ∫ ω : OnePointSampleSpace d T Ξ m,
      (∑ τ : Fin (totalArrivals delays), onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω)
      ∂onePointProdMeasure (d := d) P m = 0 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hmb (τ : Fin (totalArrivals delays)) :=
    onePointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0 hδr hα hU
      hD_x hx₀ m delays hxStar hJ_meas hJ_bound hJ_lip τ
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let νSlot : ∀ t : Fin T, Measure (OnePointSlotSpace d Ξ (m t)) :=
    fun t ↦ μS.prod (Measure.pi fun _ : Fin (m t) ↦ P)
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  rw [onePointProdMeasure_def]
  exact integral_sum_of_causal_eq_zero νSlot (virtualToReal delays)
    (onePointMartTerm P X r δ α η x₀ m delays J xStar) (B := ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x)
    (fun τ ↦ (hmb τ).1) (fun τ ↦ (hmb τ).2.1) (fun τ ↦ (hmb τ).2.2.2)

/-- High-probability Azuma–Hoeffding tail bound for the one-point spherical martingale sum on
`onePointProdMeasure` (`≤ γ / 2` for `γ ∈ (0, 1]`). -/
theorem measureReal_onePointMartingale_prod_ge_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x γ : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    (onePointProdMeasure (d := d) P m).real
      {ω : OnePointSampleSpace d T Ξ m |
        ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) <
          ∑ τ : Fin (totalArrivals delays),
            onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω} ≤
      γ / 2 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hmb (τ : Fin (totalArrivals delays)) :=
    onePointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0 hδr hα hU
      hD_x hx₀ m delays hxStar hJ_meas hJ_bound hJ_lip τ
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let νSlot : ∀ t : Fin T, Measure (OnePointSlotSpace d Ξ (m t)) :=
    fun t ↦ μS.prod (Measure.pi fun _ : Fin (m t) ↦ P)
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  have hγ2 : γ / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hγ.1 zero_lt_two, by linarith [hγ.2]⟩
  have htail := measureReal_sum_of_causal_ge_le νSlot (virtualToReal delays)
    (onePointMartTerm P X r δ α η x₀ m delays J xStar)
    (B := ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x) (γ' := γ / 2)
    (mul_nonneg (by positivity) hD_nn) (totalArrivals_le_horizon delays) hγ2
    (fun τ ↦ (hmb τ).1) (fun τ ↦ (hmb τ).2.1) (fun τ ↦ (hmb τ).2.2.1)
    (fun τ ↦ (hmb τ).2.2.2)
  rwa [one_div_div] at htail

end CausalityAndConcentration

end Papers.arxiv_2409_16866
