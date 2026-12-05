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

public import Papers.arxiv_2409_16866.OnePointConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Point Risk-Averse Dynamic Regret Bounds and Small-Sampling Rates

This module derives expected and finite-sample high-probability dynamic regret bounds for the
one-point algorithm (Algorithm 1) as well as tuned step-size and smoothing-radius rates for
Theorem 1 in the small-sampling regime `0 < a < 1` in S. Wang, Z. Wang, S. Hirche, and
K. H. Johansson, *Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under
standard Lean axioms. The large-sampling regime `1 ≤ a`, Remarks 1–2, and polynomial-sampling
specializations are developed in `Papers.«arxiv-2409.16866».OnePointRates`.

## Main declarations

- `Papers.«arxiv-2409.16866».onePoint_expectedDynamicRegret_le`,
  `Papers.«arxiv-2409.16866».onePoint_dynamicRegret_highProb_le`: expected and finite-sample
  `1 - γ` high-probability dynamic regret bounds for arbitrary smoothing radius `0 < δ < r` and
  step size `0 < η` using cumulative virtual delay `cumulativeDelay delays` (`D_T`).
- `Papers.«arxiv-2409.16866».onePointRegretConst`,
  `Papers.«arxiv-2409.16866».onePointRegretConst_def`,
  `Papers.«arxiv-2409.16866».sqrt_log_four_le`,
  `Papers.«arxiv-2409.16866».max_one_two_dBar_mul_le_two_one_add`,
  `Papers.«arxiv-2409.16866».nonneg_of_sum_inv_sqrt_le`,
  `Papers.«arxiv-2409.16866».theorem_onePoint_lt_one`: problem-dependent Theorem 1 constant,
  logarithmic and comparator-scale helpers, and Theorem 1(1) high-probability dynamic regret
  bound in the `0 < a < 1` sampling regime with `δ = T^(-a / 4) √(1 + dBar * P_T)` and
  `η = (T + D_T)^(-3 a / 4) √(1 + dBar * P_T)`.

## Source correspondence

Corresponds to `3one-point.tex` in `arXiv:2409.16866v3`:
- `3one-point.tex` (`\label{eq:one-point nonasymptotic bound}`): finite-sample expected and
  `1 - γ` high-probability non-asymptotic dynamic regret bounds.
- `3one-point.tex` (`\label{theorem:one-point}`): Theorem 1, part 1 (`0 < a < 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Finite-Sample Expected and High-Probability Dynamic Regret Bounds -/

section FiniteSampleBounds

private lemma measurable_onePointDynamicRegret_prod {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} {L₀ : ℝ≥0} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      onePointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2)) := by
  obtain ⟨hCvar_lip, _⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  have hxHat := (measurable_onePoint_slot_evals (η := η) hX_cl hX_conv hball hr hδ0 hδr hα hx₀ m
    delays hJ_meas hJ_lip).2.2
  simp only [onePointDynamicRegret_def]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hc_sub : Continuous (fun x : ↥X ↦ cvarCost P α (J t) x.1) :=
    (hCvar_lip t).continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hx_mem (ω : OnePointSampleSpace d T Ξ m) :
      onePointPlayed X r δ α η x₀ m delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t ∈ X :=
    onePointPlayed_mem_X hX_conv hX_cl hball hr hδ0 hδr hx₀ m delays J _ _ t
  exact (hc_sub.measurable.comp ((hxHat t).subtype_mk (h := hx_mem))).sub measurable_const

private lemma abs_onePointDynamicRegret_le {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) :
    |onePointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ| ≤ (2 * U) * (T : ℝ) := by
  rw [onePointDynamicRegret_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t : Fin T, |cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J u ξ t) -
          cvarCost P α (J t) (xStar t.val)|
      ≤ ∑ _t : Fin T, (2 * U) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hx := onePointPlayed_mem_X (η := η) (α := α) hX_conv hX_cl hball hr hδ0 hδr hx₀ m
          delays J u ξ t
        have h1 := abs_cvarCost_le (P := P) hU hα (hJ_meas t _ hx).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t _ hx))
        have h2 := abs_cvarCost_le (P := P) hU hα
          (hJ_meas t _ (hxStar t.val t.isLt)).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t _ (hxStar t.val t.isLt)))
        exact (abs_sub _ _).trans (by linarith)
    _ = (2 * U) * (T : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

private lemma sum_virtualToReal_le_univ_of_nonneg {T : ℕ} (delays : Fin T → ℕ) {g : Fin T → ℝ}
    (hg : ∀ t, 0 ≤ g t) :
    (∑ τ : Fin (totalArrivals delays), g (virtualToReal delays τ)) ≤ ∑ t : Fin T, g t := by
  calc ∑ τ : Fin (totalArrivals delays), g (virtualToReal delays τ)
      = ∑ t ∈ Finset.univ.image (virtualToReal delays), g t :=
        (Finset.sum_image fun _ _ _ _ h ↦ virtualToReal_injective delays h).symm
    _ ≤ ∑ t : Fin T, g t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ hg t

private lemma sum_onePointMartTerm_eq {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (ω : OnePointSampleSpace d T Ξ m) :
    (∑ τ : Fin (totalArrivals delays),
        onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω) =
      ∑ τ : Fin (totalArrivals delays),
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
            (onePointIterate X r δ α η x₀ m delays J
              (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) (virtualToReal delays τ).val) -
          ((d : ℝ) / δ * cvarCost P α (J (virtualToReal delays τ))
              (onePointPlayed X r δ α η x₀ m delays J
                (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) (virtualToReal delays τ))) •
            ((ω (virtualToReal delays τ)).1 : EuclideanSpace ℝ (Fin d)),
          virtualProjSeq (shrunkenSet X r δ) η x₀ delays
            (fun s ↦ onePointGradEst α δ
              (fun i ↦ J s (onePointPlayed X r δ α η x₀ m delays J
                (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) s) ((ω s).2 i))
              ((ω s).1 : EuclideanSpace ℝ (Fin d))) τ.val -
          shrunkenPoint r δ (xStar (virtualToReal delays τ).val)⟫ :=
  Finset.sum_congr rfl fun τ _ ↦ onePointMartTerm_apply P X r δ α η x₀ m delays J xStar τ ω

/-- Finite-sample expected dynamic regret bound for Algorithm 1. -/
theorem onePoint_expectedDynamicRegret_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ} (hd : 1 ≤ d)
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hη : 0 < η) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hx₀ : x₀ ∈ shrunkenSet X r δ)
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    ∫ ω, onePointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ∂μ ≤
      (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays +
      (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
        (2 * η) +
      ∑ t : Fin T, (8 * (d : ℝ) * U * D_x / (α * δ)) / Real.sqrt (m t : ℝ) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μ₁ := onePointProdMeasure (d := d) P m
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_onePointProdMeasure hd P m
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  let Φ : Ω → OnePointSampleSpace d T Ξ m := fun ω t ↦ (u t ω, fun i ↦ ξ t i ω)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun t ↦
    (hu_meas t).prodMk (measurable_pi_iff.mpr (hξ_meas t))
  have hΦ_map : μ.map Φ = μ₁ := map_eq_onePointProdMeasure hu_meas hξ_meas hu_law hξ_law
    hslot_indep huξ_indep hbatch_indep
  let regProd : OnePointSampleSpace d T Ξ m → ℝ := fun ω ↦
    onePointDynamicRegret P X r δ α η x₀ m delays J xStar (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2)
  have hreg_meas : Measurable regProd := measurable_onePointDynamicRegret_prod hX_cl hX_conv hball
    hr hδ0.le hδr hα hU hx₀ m delays xStar hJ_meas hJ_bound hJ_lip
  have hmap_eq : (∫ ω, onePointDynamicRegret P X r δ α η x₀ m delays J xStar
      (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ∂μ) = ∫ ω', regProd ω' ∂μ₁ := by
    change (∫ ω, regProd (Φ ω) ∂μ) = ∫ ω', regProd ω' ∂μ₁
    rw [← hΦ_map, integral_map hΦ_meas.aemeasurable hreg_meas.aestronglyMeasurable]
  rw [hmap_eq]
  let err : Fin T → OnePointSampleSpace d T Ξ m → ℝ := fun t ω ↦
    |empiricalCvar α (fun i ↦ J t (onePointPlayed X r δ α η x₀ m delays J
        (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t) ((ω t).2 i)) -
      cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
        (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|
  let detConst : ℝ :=
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
    (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays +
    (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
    (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η)
  let rhsProd : OnePointSampleSpace d T Ξ m → ℝ := fun ω ↦
    detConst + (∑ t : Fin T, ((d : ℝ) * D_x / δ) * err t ω) +
      ∑ τ : Fin (totalArrivals delays), onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω
  have herr_int (t : Fin T) : Integrable (err t) μ₁ := by
    refine Integrable.of_bound (measurable_onePointEmpErr (P := P) (η := η) hX_conv hX_cl hball
      hr hδ0.le hδr hα hU hx₀ m delays hJ_meas hJ_bound hJ_lip t).aestronglyMeasurable
      (2 * U) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hx := onePointPlayed_mem_X (η := η) (α := α) hX_conv hX_cl hball hr hδ0.le hδr hx₀ m
      delays J (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t
    have h1 := abs_empiricalCvar_le (hm_pos t) hα (fun i ↦ hJ_bound t _ hx ((ω t).2 i))
    have h2 := abs_cvarCost_le (P := P) hU hα (hJ_meas t _ hx).aemeasurable
      (Filter.Eventually.of_forall (hJ_bound t _ hx))
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  have hmart_int : Integrable (fun ω : OnePointSampleSpace d T Ξ m ↦
      ∑ τ : Fin (totalArrivals delays), onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω)
      μ₁ := by
    refine integrable_finsetSum Finset.univ fun τ _ ↦ ?_
    have hmb := onePointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0 hδr
      hα hU hD_x hx₀ m delays hxStar hJ_meas hJ_bound hJ_lip τ
    exact Integrable.of_bound hmb.1.aestronglyMeasurable (((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hmb.2.1 ω)
  have hreg_int : Integrable regProd μ₁ :=
    Integrable.of_bound hreg_meas.aestronglyMeasurable ((2 * U) * (T : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_onePointDynamicRegret_le (P := P) (η := η) hX_conv hX_cl hball hr hδ0.le hδr
          hα hU hx₀ m delays hxStar hJ_meas hJ_bound _ _)
  have hrhs_int : Integrable rhsProd μ₁ :=
    ((integrable_const detConst).add
      (integrable_finsetSum Finset.univ fun t _ ↦ (herr_int t).const_mul _)).add hmart_int
  have hpt : ∀ ω, regProd ω ≤ rhsProd ω := fun ω ↦ by
    have hdet := onePointDynamicRegret_le_deterministic (P := P) hd hX_conv hX_cl hball hr hδ0
      hδr hη hα hU hD_x hx₀ hxStar hm_pos hd_le (fun t x hx ↦ (hJ_meas t x hx).aemeasurable)
      hJ_bound hJ_conv hJ_lip (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2)
    have hsum_err : (∑ τ : Fin (totalArrivals delays),
          ((d : ℝ) * D_x / δ) * err (virtualToReal delays τ) ω) ≤
        ∑ t : Fin T, ((d : ℝ) * D_x / δ) * err t ω :=
      sum_virtualToReal_le_univ_of_nonneg delays (g := fun t ↦ ((d : ℝ) * D_x / δ) * err t ω)
        fun t ↦ mul_nonneg (by positivity) (abs_nonneg _)
    have hmart_eq := sum_onePointMartTerm_eq P X r δ α η x₀ m delays J xStar ω
    dsimp only [regProd, rhsProd, detConst]
    linarith
  refine (integral_mono hreg_int hrhs_int hpt).trans ?_
  have hsum_int : Integrable (fun ω ↦ ∑ t : Fin T, ((d : ℝ) * D_x / δ) * err t ω) μ₁ :=
    integrable_finsetSum Finset.univ fun t _ ↦ (herr_int t).const_mul _
  have hdet_sum_int : Integrable (fun ω ↦ detConst + ∑ t : Fin T, ((d : ℝ) * D_x / δ) * err t ω)
      μ₁ := (integrable_const detConst).add hsum_int
  change (∫ ω, (detConst + ∑ t : Fin T, ((d : ℝ) * D_x / δ) * err t ω) +
      ∑ τ : Fin (totalArrivals delays),
        onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω ∂μ₁) ≤ _
  rw [integral_add hdet_sum_int hmart_int, integral_add (integrable_const detConst) hsum_int,
    integral_const, probReal_univ, one_smul,
    integral_onePointMartingale_prod_eq_zero (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0 hδr
      hα hU hD_x hx₀ m delays hxStar hJ_meas hJ_bound hJ_lip,
    add_zero, integral_finsetSum Finset.univ fun t _ ↦ (herr_int t).const_mul _]
  refine add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [integral_const_mul]
  have hks := integral_empiricalCvar_sub_cvarCost_prod_le (P := P) (η := η) (m := m)
    (delays := delays) hd hX_conv hX_cl hball hr hδ0 hδr hα hU hx₀ hm_pos hJ_meas hJ_bound
    hJ_lip t
  exact (mul_le_mul_of_nonneg_left hks (by positivity : 0 ≤ (d : ℝ) * D_x / δ)).trans_eq (by ring)

/-- Finite-sample high-probability dynamic regret bound for Algorithm 1 (`≥ 1 - γ` confidence). -/
theorem onePoint_dynamicRegret_highProb_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ} (hd : 1 ≤ d)
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hη : 0 < η) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    1 - γ ≤ μ.real {ω |
      onePointDynamicRegret P X r δ α η x₀ m delays J xStar
          (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤
        (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
        (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays +
        (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
        (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
          (2 * η) +
        (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
          Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
        ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x *
          Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ))} := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μ₁ := onePointProdMeasure (d := d) P m
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_onePointProdMeasure hd P m
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  let Φ : Ω → OnePointSampleSpace d T Ξ m := fun ω t ↦ (u t ω, fun i ↦ ξ t i ω)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun t ↦
    (hu_meas t).prodMk (measurable_pi_iff.mpr (hξ_meas t))
  have hΦ_map : μ.map Φ = μ₁ := map_eq_onePointProdMeasure hu_meas hξ_meas hu_law hξ_law
    hslot_indep huξ_indep hbatch_indep
  let B : ℝ :=
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
    (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * cumulativeDelay delays +
    (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
    (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η) +
    (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
      Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
    ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ))
  let regProd : OnePointSampleSpace d T Ξ m → ℝ := fun ω ↦
    onePointDynamicRegret P X r δ α η x₀ m delays J xStar (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2)
  have hreg_meas : Measurable regProd := measurable_onePointDynamicRegret_prod hX_cl hX_conv hball
    hr hδ0.le hδr hα hU hx₀ m delays xStar hJ_meas hJ_bound hJ_lip
  let goodProd : Set (OnePointSampleSpace d T Ξ m) := {ω | regProd ω ≤ B}
  let badProd : Set (OnePointSampleSpace d T Ξ m) := {ω | B < regProd ω}
  have hbad_meas : MeasurableSet badProd := measurableSet_lt measurable_const hreg_meas
  have hgood_meas : MeasurableSet goodProd := measurableSet_le hreg_meas measurable_const
  have hcompl : goodProd = badProdᶜ := by ext ω; simp [goodProd, badProd, not_lt]
  have hreal_eq : μ.real {ω | onePointDynamicRegret P X r δ α η x₀ m delays J xStar
      (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤ B} = 1 - μ₁.real badProd := by
    have hpre : {ω | onePointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤ B} = Φ ⁻¹' goodProd := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hΦ_meas hgood_meas, hΦ_map, ← measureReal_def,
      hcompl, measureReal_compl hbad_meas, probReal_univ]
  rw [hreal_eq]
  suffices hbad_le : μ₁.real badProd ≤ γ by linarith
  cases T with
  | zero =>
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have hα_pos := hα.1
      have hcum := cumulativeDelay_nonneg delays
      have hPT := comparatorPathLength_nonneg 0 xStar
      positivity
    have hempty : badProd = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      have h0 : regProd ω = 0 := by simp [regProd, onePointDynamicRegret_def]
      change B < regProd ω at hω; linarith
    rw [hempty, measureReal_empty]; exact hγ.1.le
  | succ N =>
    have hT_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hT_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    let thr (t : Fin (N + 1)) : ℝ :=
      (18 * U / α) * Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
    let err (t : Fin (N + 1)) (ω : OnePointSampleSpace d (N + 1) Ξ m) : ℝ :=
      |empiricalCvar α (fun i ↦ J t (onePointPlayed X r δ α η x₀ m delays J
          (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t) ((ω t).2 i)) -
        cvarCost P α (J t) (onePointPlayed X r δ α η x₀ m delays J
          (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2) t)|
    let Eks (t : Fin (N + 1)) : Set (OnePointSampleSpace d (N + 1) Ξ m) := {ω | thr t < err t ω}
    let Emart : Set (OnePointSampleSpace d (N + 1) Ξ m) :=
      {ω | ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x *
          Real.sqrt (2 * ((N + 1 : ℕ) : ℝ) * Real.log (2 / γ)) <
        ∑ τ : Fin (totalArrivals delays),
          onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω}
    have hlog_nn : 0 ≤ Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) := by
      refine Real.log_nonneg ((one_le_div hγ.1).mpr ?_)
      nlinarith [hγ.2, hT_ge1]
    have hsub : badProd ⊆ (⋃ t : Fin (N + 1), Eks t) ∪ Emart := by
      intro ω hω; by_contra hmem; simp only [Set.mem_union, Set.mem_iUnion, not_or,
        not_exists] at hmem
      have hks_le (t : Fin (N + 1)) : err t ω ≤ thr t := by
        by_contra hlt; exact hmem.1 t (not_le.mp hlt)
      have hmart_le : (∑ τ : Fin (totalArrivals delays),
          onePointMartTerm P X r δ α η x₀ m delays J xStar τ ω) ≤
          ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x *
            Real.sqrt (2 * ((N + 1 : ℕ) : ℝ) * Real.log (2 / γ)) := by
        by_contra hlt; exact hmem.2 (not_le.mp hlt)
      have hdet := onePointDynamicRegret_le_deterministic (P := P) hd hX_conv hX_cl hball hr
        hδ0 hδr hη hα hU hD_x hx₀ hxStar hm_pos hd_le (fun t x hx ↦ (hJ_meas t x hx).aemeasurable)
        hJ_bound hJ_conv hJ_lip (fun r' ↦ (ω r').1) (fun r' ↦ (ω r').2)
      have herr_sum : (∑ τ : Fin (totalArrivals delays),
            ((d : ℝ) * D_x / δ) * err (virtualToReal delays τ) ω) ≤
          (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
            Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
        calc ∑ τ : Fin (totalArrivals delays),
              ((d : ℝ) * D_x / δ) * err (virtualToReal delays τ) ω
            ≤ ∑ t : Fin (N + 1), ((d : ℝ) * D_x / δ) * err t ω :=
              sum_virtualToReal_le_univ_of_nonneg delays
                (g := fun t ↦ ((d : ℝ) * D_x / δ) * err t ω) fun t ↦
                mul_nonneg (by positivity) (abs_nonneg _)
          _ ≤ ∑ t : Fin (N + 1), ((d : ℝ) * D_x / δ) * thr t :=
              Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hks_le t) (by positivity)
          _ = (18 * (d : ℝ) * U * D_x / (α * δ)) *
                Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
                ∑ t : Fin (N + 1), 1 / Real.sqrt (m t : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
              have hdiv : Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) =
                  Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
                    (1 / Real.sqrt (m t : ℝ)) := by
                rw [show Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)) =
                    (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / 2) / (m t : ℝ) by ring,
                  Real.sqrt_div (div_nonneg hlog_nn zero_le_two), one_div, div_eq_mul_inv]
              dsimp only [thr]; rw [hdiv]; ring
          _ ≤ (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
                Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
                ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
              have hα_pos := hα.1
              have hle := mul_le_mul_of_nonneg_left hsamp
                (by positivity : 0 ≤ (18 * (d : ℝ) * U * D_x / (α * δ)) *
                  Real.sqrt (Real.log (4 * ((N + 1 : ℕ) : ℝ) / γ) / 2))
              exact hle.trans_eq (by ring)
      have hmart_eq := sum_onePointMartTerm_eq P X r δ α η x₀ m delays J xStar ω
      change B < regProd ω at hω
      dsimp only [regProd, B] at hω herr_sum hmart_le
      linarith
    have hunion_ks : μ₁.real (⋃ t : Fin (N + 1), Eks t) ≤ ∑ t : Fin (N + 1), μ₁.real (Eks t) := by
      simpa using measureReal_iUnion_fintype_le (μ := μ₁) Eks
    have hks_each (t : Fin (N + 1)) : μ₁.real (Eks t) ≤ γ / (2 * ((N + 1 : ℕ) : ℝ)) :=
      measureReal_ks_onePoint_prod_le (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0 hδr hα hU
        hγ hx₀ hm_pos hJ_meas hJ_bound hJ_lip t
    have hmart_tail : μ₁.real Emart ≤ γ / 2 :=
      measureReal_onePointMartingale_prod_ge_le (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0
        hδr hα hU hD_x hγ hx₀ hxStar hJ_meas hJ_bound hJ_lip
    calc μ₁.real badProd
        ≤ μ₁.real ((⋃ t : Fin (N + 1), Eks t) ∪ Emart) := measureReal_mono hsub
      _ ≤ μ₁.real (⋃ t : Fin (N + 1), Eks t) + μ₁.real Emart := measureReal_union_le _ _
      _ ≤ (∑ t : Fin (N + 1), μ₁.real (Eks t)) + γ / 2 := add_le_add hunion_ks hmart_tail
      _ ≤ (∑ _t : Fin (N + 1), γ / (2 * ((N + 1 : ℕ) : ℝ))) + γ / 2 :=
          add_le_add (Finset.sum_le_sum fun t _ ↦ hks_each t) le_rfl
      _ = γ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hT_pos.ne']; ring

end FiniteSampleBounds

/-! ### 2. Tuned High-Probability Dynamic Regret Rates (Theorem 1, `0 < a < 1`) -/

section TunedRatesTheorem1LtOne

/-- Problem-dependent constant factor in Theorem 1 (depending only on `d`, `r`, `α`, `U`, `L₀`,
`D_x`, and `c`, independent of `T`, `D`, `dBar`, `P_T`, `a`, and `γ`). -/
def onePointRegretConst (d : ℕ) (r α U : ℝ) (L₀ : ℝ≥0) (D_x c : ℝ) : ℝ :=
  (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) * (d : ℝ) * U + (d : ℝ) ^ 2 * U ^ 2 / 2 +
    (3 * D_x ^ 2 + 4 * D_x) / 2 + 18 * c * (d : ℝ) * U * D_x / α +
    2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x

lemma onePointRegretConst_def (d : ℕ) (r α U : ℝ) (L₀ : ℝ≥0) (D_x c : ℝ) :
    onePointRegretConst d r α U L₀ D_x c =
      (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) * (d : ℝ) * U +
        (d : ℝ) ^ 2 * U ^ 2 / 2 + (3 * D_x ^ 2 + 4 * D_x) / 2 +
        18 * c * (d : ℝ) * U * D_x / α + 2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x := by
  rfl

/-- Logarithmic confidence-factor bounds relating `√(log(4 T / γ) / 2)` and `√(2 log(2 / γ))`
to `1 + √(log(4 T / γ))` when `1 ≤ T` and `γ ∈ (0, 1]`. -/
lemma sqrt_log_four_le {T : ℕ} {γ : ℝ} (hT1 : 1 ≤ T) (hγ : γ ∈ Set.Ioc 0 1) :
    0 ≤ Real.log (4 * (T : ℝ) / γ) ∧
    Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) ≤ 1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ)) ∧
    Real.sqrt (2 * Real.log (2 / γ)) ≤ 2 * (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) := by
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hlog4 : 0 ≤ Real.log (4 * (T : ℝ) / γ) :=
    Real.log_nonneg ((one_le_div hγ.1).mpr (by nlinarith [hγ.2, hT_ge1]))
  have h1 : Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) ≤
      1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ)) :=
    (Real.sqrt_le_sqrt (half_le_self hlog4)).trans (by linarith)
  have hlog24 : Real.log (2 / γ) ≤ Real.log (4 * (T : ℝ) / γ) :=
    Real.log_le_log (div_pos zero_lt_two hγ.1)
      (div_le_div_of_nonneg_right (by linarith [hT_ge1]) hγ.1.le)
  have h2 : Real.sqrt (2 * Real.log (2 / γ)) ≤
      2 * (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    calc Real.sqrt (2 * Real.log (2 / γ))
        = Real.sqrt 2 * Real.sqrt (Real.log (2 / γ)) := Real.sqrt_mul zero_le_two _
      _ ≤ 2 * Real.sqrt (Real.log (4 * (T : ℝ) / γ)) :=
          mul_le_mul hsq2 (Real.sqrt_le_sqrt hlog24) (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 2 * (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) := by linarith
  exact ⟨hlog4, h1, h2⟩

private lemma onePoint_lt_one_algebra {d T dBar : ℕ} (hT1 : 1 ≤ T)
    {r α U D_x γ a c D P_T S : ℝ} {L₀ : ℝ≥0}
    (ha0 : 0 < a) (ha1 : a < 1) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x_nn : 0 ≤ D_x)
    (hr : 0 < r) (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c) (hD_nn : 0 ≤ D)
    (hS_ge1 : 1 ≤ S)
    (hP_le_S : (max 1 (2 * dBar) : ℝ) * P_T ≤ 2 * S ^ 2) :
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-3 * a / 4) * S
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * D + (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) +
      (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
        Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
      ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      onePointRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) *
        (((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S +
          ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D + (dBar : ℝ)) := by
  intro δ η
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have hS_pos : 0 < S := by linarith
  set M : ℝ :=
    ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S +
      ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D + (dBar : ℝ)
  set Lf : ℝ := 1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))
  have ⟨_, hsqrt4_le, hsqrt2_le⟩ := sqrt_log_four_le hT1 hγ
  have hLf_ge1 : 1 ≤ Lf := by
    dsimp only [Lf]; linarith [Real.sqrt_nonneg (Real.log (4 * (T : ℝ) / γ))]
  have hLf_nn : 0 ≤ Lf := by linarith
  have hT_1ma4_nn : 0 ≤ (T : ℝ) ^ (1 - a / 4) := Real.rpow_nonneg hT_pos.le _
  have hTD_3a4_nn : 0 ≤ ((T : ℝ) + D) ^ (3 * a / 4) := Real.rpow_nonneg hTD_pos.le _
  have hrest_nn : 0 ≤ ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D := by positivity
  have hdBar_nn : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have h1S : 1 / S ≤ S :=
    (one_div_le_one_div_of_le zero_lt_one hS_ge1).trans (by simpa using hS_ge1)
  have hT_1ma4_le_M : (T : ℝ) ^ (1 - a / 4) * S ≤ M := by
    dsimp only [M]
    calc (T : ℝ) ^ (1 - a / 4) * S
        ≤ ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S := by
          rw [add_mul]; exact le_add_of_nonneg_right (mul_nonneg hTD_3a4_nn hS_pos.le)
      _ ≤ M := by linarith only [hrest_nn, hdBar_nn]
  have hTD_3a4_le_M : ((T : ℝ) + D) ^ (3 * a / 4) * S ≤ M := by
    dsimp only [M]
    calc ((T : ℝ) + D) ^ (3 * a / 4) * S
        ≤ ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S := by
          rw [add_mul]; exact le_add_of_nonneg_left (mul_nonneg hT_1ma4_nn hS_pos.le)
      _ ≤ M := by linarith only [hrest_nn, hdBar_nn]
  have hterm1 : (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) ≤
      ((3 + D_x / r) * (L₀ : ℝ)) * Lf * M := by
    have hδT : δ * (T : ℝ) = (T : ℝ) ^ (1 - a / 4) * S := by
      dsimp only [δ]; rw [mul_assoc, mul_comm S (T : ℝ), ← mul_assoc]
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, show -a / 4 + 1 = 1 - a / 4 by ring]
    calc (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ)
        = ((3 + D_x / r) * (L₀ : ℝ)) * ((T : ℝ) ^ (1 - a / 4) * S) := by rw [← hδT]; ring
      _ ≤ ((3 + D_x / r) * (L₀ : ℝ)) * (Lf * M) :=
          mul_le_mul_of_nonneg_left (hT_1ma4_le_M.trans (le_mul_of_one_le_left hM_nn hLf_ge1))
            (by positivity)
      _ = _ := by ring
  have hterm2 : 2 * U * (dBar : ℝ) ≤ (2 * U) * Lf * M := by
    have hd_le_M : (dBar : ℝ) ≤ M := by
      dsimp only [M]
      have hmain_nn : 0 ≤ ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S := by
        positivity
      linarith only [hmain_nn, hrest_nn]
    calc 2 * U * (dBar : ℝ) ≤ (2 * U) * M := mul_le_mul_of_nonneg_left hd_le_M (by positivity)
      _ ≤ (2 * U) * (Lf * M) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM_nn hLf_ge1) (by positivity)
      _ = _ := by ring
  have hterm3 : (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * D ≤
      ((L₀ : ℝ) * (d : ℝ) * U) * Lf * M := by
    have hratio : η / δ = ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) := by
      dsimp only [η, δ]; rw [show -a / 4 = -(a / 4) by ring, Real.rpow_neg hT_pos.le]
      field_simp [hS_pos.ne']
    have hleM : ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D ≤ M := by
      dsimp only [M]
      linarith only [mul_nonneg (add_nonneg hT_1ma4_nn hTD_3a4_nn) hS_pos.le, hdBar_nn]
    calc (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * D
        = ((L₀ : ℝ) * (d : ℝ) * U) * (((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D) := by
          rw [← hratio]; ring
      _ ≤ ((L₀ : ℝ) * (d : ℝ) * U) * (Lf * M) :=
          mul_le_mul_of_nonneg_left
            (hleM.trans (le_mul_of_one_le_left hM_nn hLf_ge1)) (by positivity)
      _ = _ := by ring
  have hterm4 : (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) ≤
      ((d : ℝ) ^ 2 * U ^ 2 / 2) * Lf * M := by
    have hTD_neg_le : ((T : ℝ) + D) ^ (-3 * a / 4) ≤ (T : ℝ) ^ (-3 * a / 4) :=
      Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by linarith)
    have hrp : (T : ℝ) ^ (-3 * a / 4) * (T : ℝ) / ((T : ℝ) ^ (-a / 4)) ^ 2 =
        (T : ℝ) ^ (1 - a / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hT_pos.le,
        show (-a / 4) * (2 : ℝ) = -(a / 2) by ring, Real.rpow_neg hT_pos.le, div_inv_eq_mul]
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
    have hcoeff : η * (T : ℝ) / δ ^ 2 ≤ (T : ℝ) ^ (1 - a / 4) * S := by
      calc η * (T : ℝ) / δ ^ 2
          = (((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) / ((T : ℝ) ^ (-a / 4)) ^ 2) * (1 / S) := by
            dsimp only [η, δ]; field_simp [hS_pos.ne']
        _ ≤ ((T : ℝ) ^ (-3 * a / 4) * (T : ℝ) / ((T : ℝ) ^ (-a / 4)) ^ 2) * S :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hTD_neg_le hT_pos.le) (by positivity))
              h1S (by positivity) (by positivity)
        _ = (T : ℝ) ^ (1 - a / 4) * S := by rw [hrp]
    calc (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ)
        = ((d : ℝ) ^ 2 * U ^ 2 / 2) * (η * (T : ℝ) / δ ^ 2) := by ring
      _ ≤ ((d : ℝ) ^ 2 * U ^ 2 / 2) * (Lf * M) :=
          mul_le_mul_of_nonneg_left
            ((hcoeff.trans hT_1ma4_le_M).trans (le_mul_of_one_le_left hM_nn hLf_ge1))
            (by positivity)
      _ = _ := by ring
  have hterm5 : (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) ≤
      ((3 * D_x ^ 2 + 4 * D_x) / 2) * Lf * M := by
    have hnum : 3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T ≤
        (3 * D_x ^ 2 + 4 * D_x) * S ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hP_le_S (by positivity : 0 ≤ 2 * D_x)
      have h1 := mul_le_mul_of_nonneg_left (by nlinarith only [hS_ge1] : 1 ≤ S ^ 2)
        (by positivity : 0 ≤ 3 * D_x ^ 2)
      linarith only [hmul, h1]
    have hη_inv : S ^ 2 / η = ((T : ℝ) + D) ^ (3 * a / 4) * S := by
      dsimp only [η]; rw [show -3 * a / 4 = -(3 * a / 4) by ring, Real.rpow_neg hTD_pos.le]
      field_simp [hS_pos.ne']
    calc (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η)
        ≤ ((3 * D_x ^ 2 + 4 * D_x) * S ^ 2) / (2 * η) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((3 * D_x ^ 2 + 4 * D_x) / 2) * (((T : ℝ) + D) ^ (3 * a / 4) * S) := by
          rw [← hη_inv]; ring
      _ ≤ ((3 * D_x ^ 2 + 4 * D_x) / 2) * (Lf * M) :=
          mul_le_mul_of_nonneg_left
            (hTD_3a4_le_M.trans (le_mul_of_one_le_left hM_nn hLf_ge1)) (by positivity)
      _ = _ := by ring
  have hterm6 : (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
      Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) ≤
      (18 * c * (d : ℝ) * U * D_x / α) * Lf * M := by
    have hrp : (T : ℝ) ^ (1 - a / 2) / (T : ℝ) ^ (-a / 4) = (T : ℝ) ^ (1 - a / 4) := by
      rw [show -a / 4 = -(a / 4) by ring, Real.rpow_neg hT_pos.le, div_inv_eq_mul,
        ← Real.rpow_add hT_pos]; congr 1; ring
    have hpow : (T : ℝ) ^ (1 - a / 2) / δ ≤ (T : ℝ) ^ (1 - a / 4) * S := by
      calc (T : ℝ) ^ (1 - a / 2) / δ
          = ((T : ℝ) ^ (1 - a / 2) / (T : ℝ) ^ (-a / 4)) * (1 / S) := by dsimp only [δ]; ring
        _ ≤ (T : ℝ) ^ (1 - a / 4) * S := by
            rw [hrp]; exact mul_le_mul_of_nonneg_left h1S hT_1ma4_nn
    have hα_nn : 0 ≤ 18 * c * (d : ℝ) * U * D_x / α := div_nonneg (by positivity) hα.1.le
    calc (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
          Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2)
        = (18 * c * (d : ℝ) * U * D_x / α) * Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) *
            ((T : ℝ) ^ (1 - a / 2) / δ) := by ring
      _ ≤ (18 * c * (d : ℝ) * U * D_x / α) * Lf * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt4_le hα_nn)
            (hpow.trans hT_1ma4_le_M) (by positivity) (mul_nonneg hα_nn hLf_nn)
      _ = _ := by ring
  have hterm7 : ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf * M := by
    have hsqrt_split : Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) =
        Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (2 / γ)) := by
      rw [show 2 * (T : ℝ) * Real.log (2 / γ) = (T : ℝ) * (2 * Real.log (2 / γ)) by ring,
        Real.sqrt_mul hT_pos.le]
    have hT_half_le : Real.sqrt (T : ℝ) ≤ (T : ℝ) ^ (1 - a / 4) * S := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)).trans
        (le_mul_of_one_le_right hT_1ma4_nn hS_ge1)
    have hT_half_div_le : Real.sqrt (T : ℝ) / δ ≤ (T : ℝ) ^ (1 - a / 4) * S := by
      rw [Real.sqrt_eq_rpow]
      have hinv : (T : ℝ) ^ (1 / 2 : ℝ) / δ = (T : ℝ) ^ (1 / 2 + a / 4) * (1 / S) := by
        dsimp only [δ]; rw [show -a / 4 = -(a / 4) by ring, Real.rpow_neg hT_pos.le,
          Real.rpow_add hT_pos, div_mul_eq_div_div, div_inv_eq_mul]; ring
      rw [hinv]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith))
        h1S (by positivity) hT_1ma4_nn
    calc ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ))
        = (((L₀ : ℝ) * D_x) * Real.sqrt (T : ℝ) +
            ((d : ℝ) * U * D_x) * (Real.sqrt (T : ℝ) / δ)) *
            Real.sqrt (2 * Real.log (2 / γ)) := by rw [hsqrt_split]; ring
      _ ≤ (((L₀ : ℝ) * D_x) * ((T : ℝ) ^ (1 - a / 4) * S) +
            ((d : ℝ) * U * D_x) * ((T : ℝ) ^ (1 - a / 4) * S)) * (2 * Lf) :=
          mul_le_mul
            (add_le_add (mul_le_mul_of_nonneg_left hT_half_le (by positivity))
              (mul_le_mul_of_nonneg_left hT_half_div_le (by positivity)))
            hsqrt2_le (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf * M := by
          have := mul_le_mul_of_nonneg_left hT_1ma4_le_M
            (by positivity : 0 ≤ (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf)
          linarith only [this]
  calc _ ≤ ((3 + D_x / r) * (L₀ : ℝ)) * Lf * M + (2 * U) * Lf * M +
        ((L₀ : ℝ) * (d : ℝ) * U) * Lf * M + ((d : ℝ) ^ 2 * U ^ 2 / 2) * Lf * M +
        ((3 * D_x ^ 2 + 4 * D_x) / 2) * Lf * M + (18 * c * (d : ℝ) * U * D_x / α) * Lf * M +
        (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf * M := by
          linarith only [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7]
    _ = onePointRegretConst d r α U L₀ D_x c * Lf * M := by
        rw [onePointRegretConst_def]; ring

/-- Comparator-scale domination `max 1 (2 dBar) * P_T ≤ 2 * S^2` for
`S = √(1 + max 1 dBar * P_T)` when `0 ≤ P_T`. -/
lemma max_one_two_dBar_mul_le_two_one_add {dBar : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T) :
    (max 1 (2 * dBar) : ℝ) * P_T ≤
      2 * (Real.sqrt (1 + (max 1 dBar : ℝ) * P_T)) ^ 2 := by
  have hm_le : (max 1 (2 * dBar) : ℝ) ≤ 2 * (max 1 dBar : ℝ) := by norm_cast; omega
  have hS_sq : (Real.sqrt (1 + (max 1 dBar : ℝ) * P_T)) ^ 2 = 1 + (max 1 dBar : ℝ) * P_T :=
    Real.sq_sqrt (by positivity)
  rw [hS_sq]
  nlinarith [mul_le_mul_of_nonneg_right hm_le hPT]

/-- Nonnegativity of the sampling-budget constant `c` whenever `1 ≤ T` and
`∑ t : Fin T, 1 / √(m t) ≤ c * T ^ (1 - a / 2)`. -/
lemma nonneg_of_sum_inv_sqrt_le {T : ℕ} (hT1 : 1 ≤ T) {m : Fin T → ℕ} {a c : ℝ}
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2)) : 0 ≤ c := by
  have hsum_nn : 0 ≤ ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  exact nonneg_of_mul_nonneg_left (hsum_nn.trans hsamp) (Real.rpow_pos_of_pos hT_pos _)

/-- **Theorem 1 (part 1, `0 < a < 1`)**: under `1 ≤ dBar` and `0 < a < 1`, choosing
`δ = T^(-a / 4) √(1 + dBar * P_T)` and `η = (T + D_T)^(-3 a / 4) √(1 + dBar * P_T)` yields
high-probability dynamic regret
`≤ C · (1 + √(log(4 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(3 a / 4)) √(1 + dBar * P_T) +
(T + D_T)^(-3 a / 4) T^(a / 4) D_T + dBar)` with probability at least `1 - γ`. -/
theorem theorem_onePoint_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ} (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar)
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (ha0 : 0 < a)
    (ha1 : a < 1) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S; let η : ℝ := ((T : ℝ) + D) ^ (-3 * a / 4) * S
    1 - γ ≤ μ.real {ω | onePointDynamicRegret P X r δ α η x₀ m delays J xStar (fun t ↦ u t ω)
      (fun t i ↦ ξ t i ω) ≤ onePointRegretConst d r α U L₀ D_x c *
      (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) * (((T : ℝ) ^ (1 - a / 4) +
      ((T : ℝ) + D) ^ (3 * a / 4)) * S + ((T : ℝ) + D) ^ (-3 * a / 4) *
        (T : ℝ) ^ (a / 4) * D + (dBar : ℝ))} := by
  intro D S δ η
  have hc : 0 ≤ c := nonneg_of_sum_inv_sqrt_le hT1 hsamp
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hD_nn : 0 ≤ D := cumulativeDelay_nonneg delays
  have hTD_pos : 0 < (T : ℝ) + D := by linarith [horizon_add_cumulativeDelay_ge_one delays hT1]
  have hPT_nn := comparatorPathLength_nonneg T xStar
  have hS_ge1 : 1 ≤ S :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg dBar) hPT_nn))
  have hS_pos : 0 < S := by linarith
  have hδ0 : 0 < δ := mul_pos (Real.rpow_pos_of_pos hT_pos _) hS_pos
  have hη0 : 0 < η := mul_pos (Real.rpow_pos_of_pos hTD_pos _) hS_pos
  have hD_x_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hP_le_S : (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar ≤ 2 * S ^ 2 := by
    have hmax := max_one_two_dBar_mul_le_two_one_add (dBar := dBar) hPT_nn
    rwa [max_eq_right (Nat.one_le_cast.mpr hdBar)] at hmax
  have hhp := onePoint_dynamicRegret_highProb_le (P := P) hd hX_conv hX_cl hball hr hδ0 hδ_lt
    hη0 hα hU hD_x hγ hc hx₀ hxStar hm_pos hsamp hd_le hJ_meas hJ_bound hJ_conv hJ_lip
    hu_meas hξ_meas hu_law hξ_law hslot_indep huξ_indep hbatch_indep (a := a)
  exact hhp.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans
    (onePoint_lt_one_algebra hT1 ha0 ha1 hα hU hD_x_nn hr hγ hc hD_nn hS_ge1 hP_le_S))

end TunedRatesTheorem1LtOne

end Papers.arxiv_2409_16866
