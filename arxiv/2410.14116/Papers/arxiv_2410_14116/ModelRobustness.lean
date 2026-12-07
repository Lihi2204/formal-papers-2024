module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.OptimalityEquations

import Mathlib.MeasureTheory.Measure.Sub

/-!
# Continuity and Robustness of Discounted and Minorized Average-Cost MDPs

Continuity of optimal discounted and minorized average-cost value functions with respect to cost
and transition-kernel perturbations, and performance-loss bounds when deploying policies optimal
for an approximate MDP in a reference MDP (`arXiv:2410.14116v6`, Sections 2.2 and 2.3).

## Main declarations

- Discounted-cost continuity: `discounted_continuity_of_dcoe`,
  `discounted_continuity_basicRegularity`,
  `discounted_continuity_lipschitz_ennreal_basicRegularity`,
  `discounted_continuity_lipschitz_basicRegularity`, `discounted_continuity_fintype`,
  `discounted_continuity_mixed`.
- Discounted-cost robustness: `discounted_robust_one_of_dcoe`, `discounted_robust_two_of_dcoe`,
  `discounted_robust_three_of_dcoe`, `thrm_discounted_robust`,
  `discounted_robust_three_lipschitz_ennreal`, `discounted_robust_three_lipschitz`,
  `discounted_robust_fintype`, `discounted_robust_one_fintype`, `discounted_robust_mixed`.
- Minorized average-cost continuity: `minorMeasureDelta`, `minorMeasureDelta_eq_of_le`,
  `minorMeasureDelta_eq_of_le_fintype`, `ofReal_minorMeasureDelta_le_mul_wassersteinEDist`,
  `minorMeasureDelta_le_mul_wassersteinEDist`, `supNorm_minorRelValue_sub_le_of_fixedPt`,
  `average_continuity_minorized_of_acoe`, `upperboundacoe1_basicRegularity`,
  `average_continuity_minorized_sharp`, `upperboundacoe1_lipschitz_ennreal_basicRegularity`,
  `upperboundacoe1_lipschitz_basicRegularity`, `upperboundacoe1_fintype`,
  `average_continuity_minorized_sharp_fintype`, `upperboundacoe1_mixed`,
  `average_continuity_minorized_sharp_mixed`.
- Minorized average-cost robustness: `average_robust_minorized_of_acoe`,
  `upperbound3acoe_basicRegularity`, `upperbound3acoe_fintype`, `upperbound3acoe_mixed_fintype`.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`):
- Section 2.2.1: discounted-cost value continuity.
- Section 2.2.2: minorized average-cost value continuity and vanishing-`ε`
  sharpening.
- Section 2.3.1 (`\label{thrm:discounted_robust}` / `\label{upperbound3proof}`):
  discounted-cost model-misspecification robustness bounds and Lipschitz specialization.
- Section 2.3.2: minorized average-cost model-misspecification
  robustness bounds.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 0. Private Bounded-Measurable & Supremum-Norm Helpers -/

section Helpers

private lemma integrable_of_bdd_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ ω, |f ω| ≤ M) :
    Integrable f μ :=
  let ⟨M, hM⟩ := hbdd
  .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω)

private lemma abs_integral_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ ω, |f ω| ≤ M) :
    |∫ ω, f ω ∂μ| ≤ M := by
  by_cases hi : Integrable f μ
  · exact abs_integral_le_integral_abs.trans
      ((integral_mono hi.abs (integrable_const M) hf).trans (by simp))
  · rw [integral_undef hi, abs_zero]; exact hM

private lemma abs_ciInf_sub_ciInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {D : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g)) (hfg : ∀ i, |f i - g i| ≤ D) :
    |(⨅ i, f i) - (⨅ i, g i)| ≤ D := by
  have h1 : (⨅ i, g i) - D ≤ ⨅ i, f i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hg i, (abs_le.1 (hfg i)).1]
  have h2 : (⨅ i, f i) - D ≤ ⨅ i, g i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hf i, (abs_le.1 (hfg i)).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma bddBelow_range_of_bdd {ι : Type*} {f : ι → ℝ} (h : ∃ M : ℝ, ∀ i, |f i| ≤ M) :
    BddBelow (Set.range f) :=
  let ⟨M, hM⟩ := h; ⟨-M, forall_mem_range.2 fun i ↦ (abs_le.1 (hM i)).1⟩

private lemma bddAbove_abs_of_bdd {α : Type*} {f : α → ℝ} (h : ∃ M : ℝ, ∀ a, |f a| ≤ M) :
    BddAbove (Set.range fun a ↦ |f a|) :=
  let ⟨M, hM⟩ := h; ⟨M, forall_mem_range.2 hM⟩

private lemma bdd_sub_of_bdd {α : Type*} {v w : α → ℝ} (hv : ∃ M : ℝ, ∀ a, |v a| ≤ M)
    (hw : ∃ M : ℝ, ∀ a, |w a| ≤ M) : ∃ M : ℝ, ∀ a, |v a - w a| ≤ M :=
  let ⟨Mv, hMv⟩ := hv; let ⟨Mw, hMw⟩ := hw
  ⟨Mv + Mw, fun a ↦ (abs_sub (v a) (w a)).trans (add_le_add (hMv a) (hMw a))⟩

private lemma abs_integral_sub_prob_le_supNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {v w : Ω → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ ω, |v ω| ≤ M)
    (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ ω, |w ω| ≤ M) :
    |∫ ω, v ω ∂μ - ∫ ω, w ω ∂μ| ≤ supNorm (fun ω ↦ v ω - w ω) := by
  rw [← integral_sub (integrable_of_bdd_meas hv hv_bdd) (integrable_of_bdd_meas hw hw_bdd)]
  exact abs_integral_prob_le (supNorm_nonneg _)
    fun ω ↦ abs_le_supNorm_of_bdd (bdd_sub_of_bdd hv_bdd hw_bdd) ω

private lemma abs_bellman_term_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T] {β Mc Mv : ℝ}
    (hβ0 : 0 ≤ β) (hMv0 : 0 ≤ Mv) {v : X → ℝ} (hc : ∀ p, |c p| ≤ Mc) (hv : ∀ y, |v y| ≤ Mv)
    (x : X) (u : U) : |c (x, u) + β * ∫ y, v y ∂(T (x, u))| ≤ Mc + β * Mv :=
  (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_of_nonneg hβ0]
    exact add_le_add (hc (x, u)) (mul_le_mul_of_nonneg_left (abs_integral_prob_le hMv0 hv) hβ0)

private lemma abs_minor_integral_sub_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hmin : Minorization T ρ ε) (x : X) (u : U) {v w : X → ℝ}
    (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M)
    (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) :
    |(∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ) - (∫ y, w y ∂(T (x, u)) - ε * ∫ y, w y ∂ρ)| ≤
      (1 - ε) * supNorm (fun y ↦ v y - w y) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  rw [← integral_minorSub hmin x u hv hv_bdd, ← integral_minorSub hmin x u hw hw_bdd,
    ← integral_sub (integrable_of_bdd_meas hv hv_bdd) (integrable_of_bdd_meas hw hw_bdd)]
  set μ := T (x, u) - ENNReal.ofReal ε • ρ; have hdiff_bdd := bdd_sub_of_bdd hv_bdd hw_bdd
  calc |∫ y, (v y - w y) ∂μ|
      ≤ ∫ y, |v y - w y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, supNorm (fun z ↦ v z - w z) ∂μ :=
        integral_mono (integrable_of_bdd_meas (hv.sub hw) hdiff_bdd).abs
          (integrable_const _) (fun y ↦ abs_le_supNorm_of_bdd hdiff_bdd y)
    _ = (1 - ε) * supNorm (fun y ↦ v y - w y) := by
        rw [integral_const, smul_eq_mul, minorSub_real_univ hmin x u]

private lemma abs_minor_integral_of_sub_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hmin : Minorization T ρ ε) (x : X) (u : U) {f : X → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M) :
    |∫ y, f y ∂(T (x, u)) - ε * ∫ y, f y ∂ρ| ≤ (1 - ε) * supNorm f := by
  simpa only [Pi.zero_apply, integral_zero, mul_zero, sub_zero] using
    abs_minor_integral_sub_le hmin x u hf hf_bdd (w := (0 : X → ℝ))
      measurable_const ⟨0, fun _ ↦ by simp⟩

private lemma abs_minor_integral_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε Mv : ℝ}
    (hmin : Minorization T ρ ε) (hMv0 : 0 ≤ Mv) {v : X → ℝ} (hv : Measurable v)
    (hMv : ∀ y, |v y| ≤ Mv) (x : X) (u : U) :
    |∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ| ≤ (1 - ε) * Mv := by
  have : Nonempty U := ⟨u⟩
  exact (abs_minor_integral_of_sub_le hmin x u hv ⟨Mv, hMv⟩).trans
    (mul_le_mul_of_nonneg_left (supNorm_le hMv0 hMv) (sub_nonneg.2 hmin.eps_le_one))

private lemma discountedValue_stationary_measurable_bdd {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hMDP : BoundedMeasurableMDP c T)
    {γ : X → U} (hγ : Measurable γ) :
    Measurable (discountedValue c T β (stationaryPolicy γ hγ)) ∧
      ∃ M : ℝ, ∀ x, |discountedValue c T β (stationaryPolicy γ hγ) x| ≤ M := by
  obtain ⟨Mc, hMc⟩ := hMDP.cost_bdd
  have hcg : Measurable fun y : X ↦ c (y, γ y) :=
    hMDP.cost_measurable.comp (measurable_id.prodMk hγ)
  have hfun : discountedValue c T β (stationaryPolicy γ hγ) =
      fun x ↦ ∑' t : ℕ, β ^ t * (policyStepOp T γ)^[t] (fun y ↦ c (y, γ y)) x :=
    funext fun x ↦ discountedValue_stationary_eq_tsum c T β hγ x hMDP.cost_measurable ⟨Mc, hMc⟩
  have hpart : ∀ N : ℕ, Measurable fun x : X ↦
      ∑ t ∈ Finset.range N, β ^ t * (policyStepOp T γ)^[t] (fun y ↦ c (y, γ y)) x := fun N ↦
    Finset.measurable_sum (Finset.range N) fun t _ ↦
      measurable_const.mul (measurable_iterate_policyStepOp T hγ hcg t)
  have htend : ∀ x : X, Tendsto (fun N : ℕ ↦
        ∑ t ∈ Finset.range N, β ^ t * (policyStepOp T γ)^[t] (fun y ↦ c (y, γ y)) x)
      atTop (𝓝 (discountedValue c T β (stationaryPolicy γ hγ) x)) := fun x ↦ by
    have hM0 : 0 ≤ Mc := le_trans (abs_nonneg (c (x, γ x))) (hMc (x, γ x))
    have hsum : Summable fun t : ℕ ↦ β ^ t * (policyStepOp T γ)^[t] (fun y ↦ c (y, γ y)) x := by
      refine Summable.of_norm_bounded (g := fun t ↦ β ^ t * Mc)
        ((summable_geometric_of_lt_one hβ0 hβ1).mul_right Mc) fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
      exact mul_le_mul_of_nonneg_left
        (abs_iterate_policyStepOp_le T γ hM0 (fun y ↦ hMc (y, γ y)) t x) (pow_nonneg hβ0 t)
    simpa only [hfun] using hsum.hasSum.tendsto_sum_nat
  exact ⟨measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.2 htend),
    ⟨Mc / (1 - β), fun x ↦ abs_discountedValue_le T hβ0 hβ1 _ x hMc⟩⟩

private lemma le_of_forall_pos_le_add_mul {a b K : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * K) :
    a ≤ b := by
  rcases le_or_gt K 0 with hK | hK
  · exact (h 1 zero_lt_one).trans (by nlinarith)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    exact (h (δ / K) (div_pos hδ hK)).trans_eq (by rw [div_mul_cancel₀ δ hK.ne'])

end Helpers

/-! ### 1. Discounted-Cost Continuity -/

section DiscountedContinuity

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- **Core discounted-cost value continuity bound**: for any two `BoundedMeasurableMDP`s `(c, T)`
and `(cHat, S)` on a nonempty action space `U` with `0 ≤ β < 1` whose optimal value functions
satisfy their respective DCOEs, `‖J_β^*(c, T) - J_β^*(cHat, S)‖_∞ ≤ (1 - β)⁻¹ * ‖c - cHat‖_∞ +
(β / (1 - β)) * d_{J_β^*(c, T)}(T, S)`. -/
theorem discounted_continuity_of_dcoe [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hv₁_meas : Measurable (optDiscountedValue c T β))
    (hv₁_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue c T β x| ≤ M)
    (hv₁_fix : ∀ x, optDiscountedValue c T β x = bellmanOp c T β (optDiscountedValue c T β) x)
    (hv₂_meas : Measurable (optDiscountedValue cHat S β))
    (hv₂_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue cHat S β x| ≤ M)
    (hv₂_fix : ∀ x,
      optDiscountedValue cHat S β x = bellmanOp cHat S β (optDiscountedValue cHat S β) x) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * kernelFunDist (optDiscountedValue c T β) T S := by
  set v₁ := optDiscountedValue c T β; set v₂ := optDiscountedValue cHat S β
  obtain ⟨Mc₁, hMc₁⟩ := hMDP₁.cost_bdd; obtain ⟨Mc₂, hMc₂⟩ := hMDP₂.cost_bdd
  obtain ⟨Mv₁, hMv₁⟩ := hv₁_bdd; obtain ⟨Mv₂, hMv₂⟩ := hv₂_bdd
  set Dc := supNorm (fun p ↦ c p - cHat p); set KT := kernelFunDist v₁ T S
  set Dv := supNorm (fun x ↦ v₁ x - v₂ x); have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hstep : Dv ≤ Dc + β * KT + β * Dv := by
    refine supNorm_le (add_nonneg (add_nonneg (supNorm_nonneg _)
      (mul_nonneg hβ0 (kernelFunDist_nonneg v₁ T S))) (mul_nonneg hβ0 (supNorm_nonneg _)))
      fun x ↦ ?_
    rw [hv₁_fix x, hv₂_fix x, bellmanOp_apply, bellmanOp_apply]
    refine abs_ciInf_sub_ciInf_le
      (bddBelow_range_of_bdd ⟨Mc₁ + β * Mv₁,
        abs_bellman_term_le T hβ0 (le_trans (abs_nonneg (v₁ x)) (hMv₁ x)) hMc₁ hMv₁ x⟩)
      (bddBelow_range_of_bdd ⟨Mc₂ + β * Mv₂,
        abs_bellman_term_le S hβ0 (le_trans (abs_nonneg (v₂ x)) (hMv₂ x)) hMc₂ hMv₂ x⟩)
      fun u ↦ ?_
    have hsplit : (c (x, u) + β * ∫ y, v₁ y ∂(T (x, u))) -
        (cHat (x, u) + β * ∫ y, v₂ y ∂(S (x, u))) = (c (x, u) - cHat (x, u)) +
          β * (∫ y, v₁ y ∂(T (x, u)) - ∫ y, v₁ y ∂(S (x, u))) +
          β * (∫ y, v₁ y ∂(S (x, u)) - ∫ y, v₂ y ∂(S (x, u))) := by ring
    have hc_le := abs_le_supNorm_of_bdd (bdd_sub_of_bdd ⟨Mc₁, hMc₁⟩ ⟨Mc₂, hMc₂⟩) (x, u)
    have hT_le := abs_integral_sub_le_kernelFunDist_of_bdd (T := T) (S := S) ⟨Mv₁, hMv₁⟩ (x, u)
    have hS_le : |∫ y, v₁ y ∂(S (x, u)) - ∫ y, v₂ y ∂(S (x, u))| ≤ Dv :=
      abs_integral_sub_prob_le_supNorm hv₁_meas ⟨Mv₁, hMv₁⟩ hv₂_meas ⟨Mv₂, hMv₂⟩
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
      exact add_le_add (add_le_add hc_le (mul_le_mul_of_nonneg_left hT_le hβ0))
        (mul_le_mul_of_nonneg_left hS_le hβ0)
  have hdiv : Dv ≤ (Dc + β * KT) / (1 - β) := (le_div_iff₀ h1β).2 (by linarith)
  exact hdiv.trans_eq (by rw [add_div, inv_mul_eq_div, div_mul_eq_mul_div])

/-- **Discounted-cost continuity under basic regularity**: for two MDPs `(c, T)` and `(cHat, S)`
satisfying `BasicRegularity` on a compact Polish action space `U` with `0 ≤ β < 1`. -/
theorem discounted_continuity_basicRegularity [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hreg₁ : BasicRegularity c T)
    (hreg₂ : BasicRegularity cHat S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * kernelFunDist (optDiscountedValue c T β) T S := by
  obtain ⟨hc₁, hb₁, hf₁, -⟩ := dcoe_basicRegularity hreg₁ hβ0 hβ1
  obtain ⟨hc₂, hb₂, hf₂, -⟩ := dcoe_basicRegularity hreg₂ hβ0 hβ1
  exact discounted_continuity_of_dcoe hreg₁.toBoundedMeasurableMDP hreg₂.toBoundedMeasurableMDP
    hβ0 hβ1 hc₁.measurable hb₁ hf₁ hc₂.measurable hb₂ hf₂

/-- **Lipschitz discounted-cost continuity in `ℝ≥0∞` under basic regularity** (no finiteness
assumption on `kernelWassersteinEDist T S`). -/
theorem discounted_continuity_lipschitz_ennreal_basicRegularity [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hreg₁ : BasicRegularity c T)
    (hreg₂ : BasicRegularity cHat S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {L : ℝ≥0} (hLip : LipschitzWith L (optDiscountedValue c T β)) :
    ENNReal.ofReal (supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x)) ≤
      ENNReal.ofReal ((1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p)) +
        ENNReal.ofReal (β / (1 - β)) * (L : ℝ≥0∞) * kernelWassersteinEDist T S := by
  obtain ⟨hc₁, hb₁, -⟩ := dcoe_basicRegularity hreg₁ hβ0 hβ1
  have h1β : 0 ≤ 1 - β := (sub_pos.2 hβ1).le; have hb0 : 0 ≤ β / (1 - β) := div_nonneg hβ0 h1β
  have hbase := ENNReal.ofReal_le_ofReal (discounted_continuity_basicRegularity hreg₁ hreg₂ hβ0 hβ1)
  rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 h1β) (supNorm_nonneg _))
    (mul_nonneg hb0 (kernelFunDist_nonneg _ T S)), ENNReal.ofReal_mul hb0] at hbase
  refine hbase.trans (add_le_add_right ?_ _); rw [mul_assoc]
  exact mul_le_mul_right (kernelFunDist_ofReal_le_mul_wassersteinEDist hLip
    (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
    (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)) _

/-- **Lipschitz discounted-cost continuity under basic regularity**: if `optDiscountedValue c T β`
is `L`-Lipschitz and `kernelWassersteinEDist T S ≠ ∞`. -/
theorem discounted_continuity_lipschitz_basicRegularity [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hreg₁ : BasicRegularity c T)
    (hreg₂ : BasicRegularity cHat S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {L : ℝ≥0} (hLip : LipschitzWith L (optDiscountedValue c T β))
    (hfin : kernelWassersteinEDist T S ≠ ∞) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * (L : ℝ) * (kernelWassersteinEDist T S).toReal := by
  obtain ⟨hc₁, hb₁, -⟩ := dcoe_basicRegularity hreg₁ hβ0 hβ1
  have hkr := kernelFunDist_le_mul_wassersteinEDist_toReal hLip
    (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
    (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁) hfin
  have h1 := (discounted_continuity_basicRegularity hreg₁ hreg₂ hβ0 hβ1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hkr (div_nonneg hβ0 (sub_pos.2 hβ1).le)) _)
  linarith

/-- **Discounted-cost continuity for finite-action bounded measurable MDPs**: holds for any two
`BoundedMeasurableMDP`s `(c, T)` and `(cHat, S)` over a finite nonempty action space `U`. -/
theorem discounted_continuity_fintype [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * kernelFunDist (optDiscountedValue c T β) T S := by
  obtain ⟨hm₁, hb₁, hf₁, -⟩ := dcoe_boundedMeasurable_fintype hMDP₁ hβ0 hβ1
  obtain ⟨hm₂, hb₂, hf₂, -⟩ := dcoe_boundedMeasurable_fintype hMDP₂ hβ0 hβ1
  exact discounted_continuity_of_dcoe hMDP₁ hMDP₂ hβ0 hβ1 hm₁ hb₁ hf₁ hm₂ hb₂ hf₂

/-- **Mixed discounted-cost continuity**: continuous reference MDP `(c, T)` satisfying
`BasicRegularity` and finite-action bounded measurable approximate MDP `(cHat, S)`. -/
theorem discounted_continuity_mixed [TopologicalSpace X] [TopologicalSpace U]
    [OpensMeasurableSpace (X × U)] [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hreg₁ : BasicRegularity c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * kernelFunDist (optDiscountedValue c T β) T S :=
  discounted_continuity_fintype hreg₁.toBoundedMeasurableMDP hMDP₂ hβ0 hβ1

end DiscountedContinuity

/-! ### 2. Discounted-Cost Robustness -/

section DiscountedRobustness

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

private lemma supNorm_eval_sub_approx_le_of_bound
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hv₂_meas : Measurable (optDiscountedValue cHat S β))
    (hv₂_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue cHat S β x| ≤ M)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) {B : ℝ} (hB0 : 0 ≤ B)
    (hI : ∀ x, |∫ y, optDiscountedValue cHat S β y ∂(T (x, γHat x)) -
      ∫ y, optDiscountedValue cHat S β y ∂(S (x, γHat x))| ≤ B) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
      optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) + (β / (1 - β)) * B := by
  set vTilde := discountedValue c T β (stationaryPolicy γHat hγHat)
  set v₂ := optDiscountedValue cHat S β
  obtain ⟨hvT_meas, hvT_bdd⟩ := discountedValue_stationary_measurable_bdd T hβ0 hβ1 hMDP₁ hγHat
  have hbellT : ∀ x, vTilde x = c (x, γHat x) + β * ∫ y, vTilde y ∂(T (x, γHat x)) := fun x ↦
    discountedValue_stationary_bellman c T hβ0 hβ1 hγHat x hMDP₁.cost_measurable hMDP₁.cost_bdd
  have hbellS : ∀ x, v₂ x = cHat (x, γHat x) + β * ∫ y, v₂ y ∂(S (x, γHat x)) := fun x ↦ by
    have hfun : discountedValue cHat S β (stationaryPolicy γHat hγHat) = v₂ := funext hopt
    simpa only [hfun] using discountedValue_stationary_bellman cHat S hβ0 hβ1 hγHat x
      hMDP₂.cost_measurable hMDP₂.cost_bdd
  set Dc := supNorm (fun p ↦ c p - cHat p); set D := supNorm (fun x ↦ vTilde x - v₂ x)
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hstep : D ≤ Dc + β * D + β * B := by
    refine supNorm_le (add_nonneg (add_nonneg (supNorm_nonneg _)
      (mul_nonneg hβ0 (supNorm_nonneg _))) (mul_nonneg hβ0 hB0)) fun x ↦ ?_
    have hsplit : vTilde x - v₂ x = (c (x, γHat x) - cHat (x, γHat x)) +
        β * (∫ y, vTilde y ∂(T (x, γHat x)) - ∫ y, v₂ y ∂(T (x, γHat x))) +
        β * (∫ y, v₂ y ∂(T (x, γHat x)) - ∫ y, v₂ y ∂(S (x, γHat x))) := by
      rw [hbellT x, hbellS x]; ring
    have hc_le := abs_le_supNorm_of_bdd (bdd_sub_of_bdd hMDP₁.cost_bdd hMDP₂.cost_bdd) (x, γHat x)
    have hT_le : |∫ y, vTilde y ∂(T (x, γHat x)) - ∫ y, v₂ y ∂(T (x, γHat x))| ≤ D :=
      abs_integral_sub_prob_le_supNorm hvT_meas hvT_bdd hv₂_meas hv₂_bdd
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
      exact add_le_add (add_le_add hc_le (mul_le_mul_of_nonneg_left hT_le hβ0))
        (mul_le_mul_of_nonneg_left (hI x) hβ0)
  have hdiv : D ≤ (Dc + β * B) / (1 - β) := (le_div_iff₀ h1β).2 (by linarith)
  exact hdiv.trans_eq (by rw [add_div, inv_mul_eq_div, div_mul_eq_mul_div])

/-- **Core discounted-cost robustness bound 1** (depending only on the reference optimal value
function `J_β^*(c, T)`):
`‖J_β(c, T, γHat) - J_β^*(c, T)‖_∞ ≤ (2 / (1 - β)^2) * ‖c - cHat‖_∞ +
(2 * β / (1 - β)^2) * d_{J_β^*(c, T)}(T, S)`. -/
theorem discounted_robust_one_of_dcoe [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hv₁_meas : Measurable (optDiscountedValue c T β))
    (hv₁_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue c T β x| ≤ M)
    (hv₁_fix : ∀ x, optDiscountedValue c T β x = bellmanOp c T β (optDiscountedValue c T β) x)
    (hv₂_meas : Measurable (optDiscountedValue cHat S β))
    (hv₂_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue cHat S β x| ≤ M)
    (hv₂_fix : ∀ x,
      optDiscountedValue cHat S β x = bellmanOp cHat S β (optDiscountedValue cHat S β) x)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
      optDiscountedValue c T β x) ≤
      (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
        (2 * β / (1 - β) ^ 2) * kernelFunDist (optDiscountedValue c T β) T S := by
  set vTilde := discountedValue c T β (stationaryPolicy γHat hγHat)
  set v₁ := optDiscountedValue c T β; set v₂ := optDiscountedValue cHat S β
  obtain ⟨_, hvT_bdd⟩ := discountedValue_stationary_measurable_bdd T hβ0 hβ1 hMDP₁ hγHat
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hcont := discounted_continuity_of_dcoe hMDP₁ hMDP₂ hβ0 hβ1
    hv₁_meas hv₁_bdd hv₁_fix hv₂_meas hv₂_bdd hv₂_fix
  have hI : ∀ x, |∫ y, v₂ y ∂(T (x, γHat x)) - ∫ y, v₂ y ∂(S (x, γHat x))| ≤
      kernelFunDist v₁ T S + 2 * supNorm (fun y ↦ v₁ y - v₂ y) := fun x ↦ by
    have hsplit : ∫ y, v₂ y ∂(T (x, γHat x)) - ∫ y, v₂ y ∂(S (x, γHat x)) =
        (∫ y, v₁ y ∂(T (x, γHat x)) - ∫ y, v₁ y ∂(S (x, γHat x))) +
          ((∫ y, v₂ y ∂(T (x, γHat x)) - ∫ y, v₁ y ∂(T (x, γHat x))) -
            (∫ y, v₂ y ∂(S (x, γHat x)) - ∫ y, v₁ y ∂(S (x, γHat x)))) := by ring
    have h1 := abs_integral_sub_le_kernelFunDist_of_bdd (T := T) (S := S) hv₁_bdd (x, γHat x)
    have h2 : |∫ y, v₂ y ∂(T (x, γHat x)) - ∫ y, v₁ y ∂(T (x, γHat x))| ≤
        supNorm (fun y ↦ v₁ y - v₂ y) := by
      rw [abs_sub_comm]; exact abs_integral_sub_prob_le_supNorm hv₁_meas hv₁_bdd hv₂_meas hv₂_bdd
    have h3 : |∫ y, v₂ y ∂(S (x, γHat x)) - ∫ y, v₁ y ∂(S (x, γHat x))| ≤
        supNorm (fun y ↦ v₁ y - v₂ y) := by
      rw [abs_sub_comm]; exact abs_integral_sub_prob_le_supNorm hv₁_meas hv₁_bdd hv₂_meas hv₂_bdd
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)).trans (by linarith)
  have hmid := supNorm_eval_sub_approx_le_of_bound hMDP₁ hMDP₂ hβ0 hβ1 hv₂_meas hv₂_bdd
    hγHat hopt (add_nonneg (kernelFunDist_nonneg v₁ T S)
      (mul_nonneg (by norm_num) (supNorm_nonneg _))) hI
  have htri : supNorm (fun x ↦ vTilde x - v₁ x) ≤
      supNorm (fun x ↦ vTilde x - v₂ x) + supNorm (fun x ↦ v₁ x - v₂ x) := by
    rw [supNorm_sub_comm v₁ v₂]
    exact supNorm_sub_le_add (bddAbove_abs_of_bdd (bdd_sub_of_bdd hvT_bdd hv₂_bdd))
      (bddAbove_abs_of_bdd (bdd_sub_of_bdd hv₂_bdd hv₁_bdd))
  set Dc := supNorm (fun p ↦ c p - cHat p); set KT := kernelFunDist v₁ T S
  set Dv := supNorm (fun x ↦ v₁ x - v₂ x)
  have hcoeff : 0 ≤ 2 * (β / (1 - β)) + 1 := by
    have : 0 ≤ β / (1 - β) := div_nonneg hβ0 h1β.le; linarith
  have hcomb : supNorm (fun x ↦ vTilde x - v₁ x) ≤
      (1 - β)⁻¹ * Dc + (β / (1 - β)) * KT + (2 * (β / (1 - β)) + 1) * Dv := by linarith
  refine (hcomb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcont hcoeff) _)).trans_eq ?_
  field_simp [h1β.ne']; ring

/-- **Core discounted-cost robustness bound 2** (hybrid dependence on `J_β^*(c, T)` and
`J_β^*(cHat, S)` with `1 / (1 - β)` scaling). -/
theorem discounted_robust_two_of_dcoe [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hv₁_meas : Measurable (optDiscountedValue c T β))
    (hv₁_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue c T β x| ≤ M)
    (hv₁_fix : ∀ x, optDiscountedValue c T β x = bellmanOp c T β (optDiscountedValue c T β) x)
    (hv₂_meas : Measurable (optDiscountedValue cHat S β))
    (hv₂_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue cHat S β x| ≤ M)
    (hv₂_fix : ∀ x,
      optDiscountedValue cHat S β x = bellmanOp cHat S β (optDiscountedValue cHat S β) x)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
      optDiscountedValue c T β x) ≤
      (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * (kernelFunDist (optDiscountedValue c T β) T S +
          kernelFunDist (optDiscountedValue cHat S β) T S) := by
  set vTilde := discountedValue c T β (stationaryPolicy γHat hγHat)
  set v₁ := optDiscountedValue c T β; set v₂ := optDiscountedValue cHat S β
  obtain ⟨_, hvT_bdd⟩ := discountedValue_stationary_measurable_bdd T hβ0 hβ1 hMDP₁ hγHat
  have hcont := discounted_continuity_of_dcoe hMDP₁ hMDP₂ hβ0 hβ1
    hv₁_meas hv₁_bdd hv₁_fix hv₂_meas hv₂_bdd hv₂_fix
  have hmid := supNorm_eval_sub_approx_le_of_bound hMDP₁ hMDP₂ hβ0 hβ1 hv₂_meas hv₂_bdd
    hγHat hopt (kernelFunDist_nonneg v₂ T S)
    (fun x ↦ abs_integral_sub_le_kernelFunDist_of_bdd hv₂_bdd (x, γHat x))
  have htri : supNorm (fun x ↦ vTilde x - v₁ x) ≤
      supNorm (fun x ↦ vTilde x - v₂ x) + supNorm (fun x ↦ v₁ x - v₂ x) := by
    rw [supNorm_sub_comm v₁ v₂]
    exact supNorm_sub_le_add (bddAbove_abs_of_bdd (bdd_sub_of_bdd hvT_bdd hv₂_bdd))
      (bddAbove_abs_of_bdd (bdd_sub_of_bdd hv₂_bdd hv₁_bdd))
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  refine (htri.trans (add_le_add hmid hcont)).trans_eq ?_; field_simp [h1β.ne']; ring

/-- **Core discounted-cost robustness bound 3** (depending only on `J_β^*(cHat, S)` with
`1 / (1 - β)` scaling). -/
theorem discounted_robust_three_of_dcoe [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hv₁_meas : Measurable (optDiscountedValue c T β))
    (hv₁_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue c T β x| ≤ M)
    (hv₁_fix : ∀ x, optDiscountedValue c T β x = bellmanOp c T β (optDiscountedValue c T β) x)
    (hv₂_meas : Measurable (optDiscountedValue cHat S β))
    (hv₂_bdd : ∃ M : ℝ, ∀ x, |optDiscountedValue cHat S β x| ≤ M)
    (hv₂_fix : ∀ x,
      optDiscountedValue cHat S β x = bellmanOp cHat S β (optDiscountedValue cHat S β) x)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
      optDiscountedValue c T β x) ≤
      (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
        (2 * β / (1 - β)) * kernelFunDist (optDiscountedValue cHat S β) T S := by
  set vTilde := discountedValue c T β (stationaryPolicy γHat hγHat)
  set v₁ := optDiscountedValue c T β; set v₂ := optDiscountedValue cHat S β
  obtain ⟨_, hvT_bdd⟩ := discountedValue_stationary_measurable_bdd T hβ0 hβ1 hMDP₁ hγHat
  have hcont_sym : supNorm (fun x ↦ v₂ x - v₁ x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) + (β / (1 - β)) * kernelFunDist v₂ T S := by
    have h := discounted_continuity_of_dcoe hMDP₂ hMDP₁ hβ0 hβ1
      hv₂_meas hv₂_bdd hv₂_fix hv₁_meas hv₁_bdd hv₁_fix
    rwa [supNorm_sub_comm cHat c, kernelFunDist_symm v₂ S T] at h
  have hmid := supNorm_eval_sub_approx_le_of_bound hMDP₁ hMDP₂ hβ0 hβ1 hv₂_meas hv₂_bdd
    hγHat hopt (kernelFunDist_nonneg v₂ T S)
    (fun x ↦ abs_integral_sub_le_kernelFunDist_of_bdd hv₂_bdd (x, γHat x))
  have htri : supNorm (fun x ↦ vTilde x - v₁ x) ≤
      supNorm (fun x ↦ vTilde x - v₂ x) + supNorm (fun x ↦ v₂ x - v₁ x) :=
    supNorm_sub_le_add (bddAbove_abs_of_bdd (bdd_sub_of_bdd hvT_bdd hv₂_bdd))
      (bddAbove_abs_of_bdd (bdd_sub_of_bdd hv₂_bdd hv₁_bdd))
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  refine (htri.trans (add_le_add hmid hcont_sym)).trans_eq ?_; field_simp [h1β.ne']; ring

/-- **Discounted-cost robustness under basic regularity**: bundles all three performance-loss
bounds for any optimal measurable stationary policy `γHat` of `(cHat, S)` evaluated on `(c, T)`. -/
theorem thrm_discounted_robust [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hreg₁ : BasicRegularity c T)
    (hreg₂ : BasicRegularity cHat S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β / (1 - β) ^ 2) * kernelFunDist (optDiscountedValue c T β) T S ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
          (β / (1 - β)) * (kernelFunDist (optDiscountedValue c T β) T S +
            kernelFunDist (optDiscountedValue cHat S β) T S) ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β / (1 - β)) * kernelFunDist (optDiscountedValue cHat S β) T S := by
  obtain ⟨hc₁, hb₁, hf₁, -⟩ := dcoe_basicRegularity hreg₁ hβ0 hβ1
  obtain ⟨hc₂, hb₂, hf₂, -⟩ := dcoe_basicRegularity hreg₂ hβ0 hβ1
  exact ⟨discounted_robust_one_of_dcoe hreg₁.toBoundedMeasurableMDP hreg₂.toBoundedMeasurableMDP
      hβ0 hβ1 hc₁.measurable hb₁ hf₁ hc₂.measurable hb₂ hf₂ hγHat hopt,
    discounted_robust_two_of_dcoe hreg₁.toBoundedMeasurableMDP hreg₂.toBoundedMeasurableMDP
      hβ0 hβ1 hc₁.measurable hb₁ hf₁ hc₂.measurable hb₂ hf₂ hγHat hopt,
    discounted_robust_three_of_dcoe hreg₁.toBoundedMeasurableMDP hreg₂.toBoundedMeasurableMDP
      hβ0 hβ1 hc₁.measurable hb₁ hf₁ hc₂.measurable hb₂ hf₂ hγHat hopt⟩

/-- **Lipschitz discounted-cost robustness bound 3 in `ℝ≥0∞`** (no finiteness assumption on
`kernelWassersteinEDist T S`). -/
theorem discounted_robust_three_lipschitz_ennreal [PseudoEMetricSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hreg₁ : BasicRegularity c T)
    (hreg₂ : BasicRegularity cHat S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x)
    {L₂ : ℝ≥0} (hLip₂ : LipschitzWith L₂ (optDiscountedValue cHat S β)) :
    ENNReal.ofReal (supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x)) ≤
      ENNReal.ofReal ((2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p)) +
        ENNReal.ofReal (2 * β / (1 - β)) * (L₂ : ℝ≥0∞) * kernelWassersteinEDist T S := by
  obtain ⟨hc₂, hb₂, -⟩ := dcoe_basicRegularity hreg₂ hβ0 hβ1
  have h1β : 0 ≤ 1 - β := (sub_pos.2 hβ1).le
  have hb0 : 0 ≤ 2 * β / (1 - β) := div_nonneg (mul_nonneg (by norm_num) hβ0) h1β
  have hbase := ENNReal.ofReal_le_ofReal (thrm_discounted_robust hreg₁ hreg₂ hβ0 hβ1 hγHat hopt).2.2
  rw [ENNReal.ofReal_add (mul_nonneg (div_nonneg (by norm_num) h1β) (supNorm_nonneg _))
    (mul_nonneg hb0 (kernelFunDist_nonneg _ T S)), ENNReal.ofReal_mul hb0] at hbase
  refine hbase.trans (add_le_add_right ?_ _); rw [mul_assoc]
  exact mul_le_mul_right (kernelFunDist_ofReal_le_mul_wassersteinEDist hLip₂
    (fun _ ↦ integrable_of_bdd_meas hc₂.measurable hb₂)
    (fun _ ↦ integrable_of_bdd_meas hc₂.measurable hb₂)) _

/-- **Lipschitz discounted-cost robustness bound 3** (real-valued form under finite
`kernelWassersteinEDist T S`). -/
theorem discounted_robust_three_lipschitz [PseudoEMetricSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hreg₁ : BasicRegularity c T)
    (hreg₂ : BasicRegularity cHat S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x)
    {L₂ : ℝ≥0} (hLip₂ : LipschitzWith L₂ (optDiscountedValue cHat S β))
    (hfin : kernelWassersteinEDist T S ≠ ∞) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
      (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
        (2 * β / (1 - β)) * (L₂ : ℝ) * (kernelWassersteinEDist T S).toReal := by
  obtain ⟨hc₂, hb₂, -⟩ := dcoe_basicRegularity hreg₂ hβ0 hβ1
  have hkr := kernelFunDist_le_mul_wassersteinEDist_toReal hLip₂
    (fun _ ↦ integrable_of_bdd_meas hc₂.measurable hb₂)
    (fun _ ↦ integrable_of_bdd_meas hc₂.measurable hb₂) hfin
  have h1 := (thrm_discounted_robust hreg₁ hreg₂ hβ0 hβ1 hγHat hopt).2.2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hkr
      (div_nonneg (mul_nonneg (by norm_num) hβ0) (sub_pos.2 hβ1).le)) _)
  linarith

/-- **All three discounted-cost robustness bounds for finite-action bounded measurable MDPs**. -/
theorem discounted_robust_fintype [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β / (1 - β) ^ 2) * kernelFunDist (optDiscountedValue c T β) T S ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
          (β / (1 - β)) * (kernelFunDist (optDiscountedValue c T β) T S +
            kernelFunDist (optDiscountedValue cHat S β) T S) ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β / (1 - β)) * kernelFunDist (optDiscountedValue cHat S β) T S := by
  obtain ⟨hm₁, hb₁, hf₁, -⟩ := dcoe_boundedMeasurable_fintype hMDP₁ hβ0 hβ1
  obtain ⟨hm₂, hb₂, hf₂, -⟩ := dcoe_boundedMeasurable_fintype hMDP₂ hβ0 hβ1
  exact ⟨discounted_robust_one_of_dcoe hMDP₁ hMDP₂ hβ0 hβ1 hm₁ hb₁ hf₁ hm₂ hb₂ hf₂ hγHat hopt,
    discounted_robust_two_of_dcoe hMDP₁ hMDP₂ hβ0 hβ1 hm₁ hb₁ hf₁ hm₂ hb₂ hf₂ hγHat hopt,
    discounted_robust_three_of_dcoe hMDP₁ hMDP₂ hβ0 hβ1 hm₁ hb₁ hf₁ hm₂ hb₂ hf₂ hγHat hopt⟩

/-- **Discounted-cost robustness bound 1 for finite-action bounded measurable MDPs**: directly
applicable to piecewise-constant quantized models whose cost and kernel lack weak continuity. -/
theorem discounted_robust_one_fintype [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
      (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
        (2 * β / (1 - β) ^ 2) * kernelFunDist (optDiscountedValue c T β) T S :=
  (discounted_robust_fintype hMDP₁ hMDP₂ hβ0 hβ1 hγHat hopt).1

/-- **Mixed discounted-cost robustness**: continuous reference MDP `(c, T)` satisfying
`BasicRegularity` and finite-action bounded measurable approximate MDP `(cHat, S)`. -/
theorem discounted_robust_mixed [TopologicalSpace X] [TopologicalSpace U]
    [OpensMeasurableSpace (X × U)] [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hreg₁ : BasicRegularity c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β / (1 - β) ^ 2) * kernelFunDist (optDiscountedValue c T β) T S ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
          (β / (1 - β)) * (kernelFunDist (optDiscountedValue c T β) T S +
            kernelFunDist (optDiscountedValue cHat S β) T S) ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
        (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β / (1 - β)) * kernelFunDist (optDiscountedValue cHat S β) T S :=
  discounted_robust_fintype hreg₁.toBoundedMeasurableMDP hMDP₂ hβ0 hβ1 hγHat hopt

end DiscountedRobustness

/-! ### 3. Average-Cost Continuity under Minorization -/

section AverageContinuityMinorized

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Minorant discrepancy `Δ_{c, T, ε}(ρ, τ) = |∫ h^*_{c, T, ε} dρ - ∫ h^*_{c, T, ε} dτ|` between
minorizing probability measures `ρ` and `τ`. -/
noncomputable def minorMeasureDelta (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ τ : Measure X)
    (ε : ℝ) : ℝ := |∫ x, minorRelValue c T ρ ε x ∂ρ - ∫ x, minorRelValue c T ρ ε x ∂τ|

/-- Definitional unfolding of `minorMeasureDelta`. -/
theorem minorMeasureDelta_def (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ τ : Measure X) (ε : ℝ) :
    minorMeasureDelta c T ρ τ ε =
      |∫ x, minorRelValue c T ρ ε x ∂ρ - ∫ x, minorRelValue c T ρ ε x ∂τ| := by
  rw [minorMeasureDelta]

/-- `minorMeasureDelta` is always nonnegative. -/
theorem minorMeasureDelta_nonneg (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ τ : Measure X)
    (ε : ℝ) : 0 ≤ minorMeasureDelta c T ρ τ ε := by
  rw [minorMeasureDelta_def]; exact abs_nonneg _

private lemma minorMeasureDelta_eq_of_sub_const {c : X × U → ℝ} {T : Kernel (X × U) X}
    {ρ τ : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] {ε₁ ε₂ : ℝ}
    (hm₁ : Measurable (minorRelValue c T ρ ε₁))
    (hb₁ : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε₁ x| ≤ M)
    (hconst : ∃ C : ℝ, ∀ x, minorRelValue c T ρ ε₁ x - minorRelValue c T ρ ε₂ x = C) :
    minorMeasureDelta c T ρ τ ε₂ = minorMeasureDelta c T ρ τ ε₁ := by
  obtain ⟨C, hC⟩ := hconst
  rw [minorMeasureDelta_def, minorMeasureDelta_def,
    show minorRelValue c T ρ ε₂ = fun x ↦ minorRelValue c T ρ ε₁ x - C from
      funext fun x ↦ by linarith [hC x],
    integral_sub (integrable_of_bdd_meas hm₁ hb₁) (integrable_const C),
    integral_sub (integrable_of_bdd_meas hm₁ hb₁) (integrable_const C)]
  simp only [integral_const, probReal_univ, one_smul, sub_sub_sub_cancel_right]

/-- **Invariance of `minorMeasureDelta` in the minorization constant (`BasicRegularity`)**. -/
theorem minorMeasureDelta_eq_of_le [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ τ : Measure X} [IsProbabilityMeasure τ] {ε ε' : ℝ}
    (hreg : BasicRegularity c T) (hmin : Minorization T ρ ε) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    minorMeasureDelta c T ρ τ ε' = minorMeasureDelta c T ρ τ ε := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  obtain ⟨hc, hb, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg hmin
  exact minorMeasureDelta_eq_of_sub_const hc.measurable hb
    (minorRelValue_sub_const hreg hmin hε' hle)

/-- **Invariance of `minorMeasureDelta` in the minorization constant (finite-action)**. -/
theorem minorMeasureDelta_eq_of_le_fintype [Finite U] [Nonempty U] {c : X × U → ℝ}
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ τ : Measure X} [IsProbabilityMeasure τ]
    {ε ε' : ℝ} (hMDP : BoundedMeasurableMDP c T) (hmin : Minorization T ρ ε)
    (hε' : 0 < ε') (hle : ε' ≤ ε) :
    minorMeasureDelta c T ρ τ ε' = minorMeasureDelta c T ρ τ ε := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  obtain ⟨hm, hb, -⟩ := minoracoe_boundedMeasurable_fintype hMDP hmin
  exact minorMeasureDelta_eq_of_sub_const hm hb (minorRelValue_sub_const_fintype hMDP hmin hε' hle)

/-- **Kantorovich–Rubinstein upper bound for `minorMeasureDelta` in `ℝ≥0∞`**. -/
theorem ofReal_minorMeasureDelta_le_mul_wassersteinEDist [PseudoEMetricSpace X]
    {c : X × U → ℝ} {T : Kernel (X × U) X} {ρ τ : Measure X}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] {ε : ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (minorRelValue c T ρ ε))
    (hm : Measurable (minorRelValue c T ρ ε))
    (hb : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M) :
    ENNReal.ofReal (minorMeasureDelta c T ρ τ ε) ≤
      (L : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ρ τ := by
  rw [minorMeasureDelta_def]
  exact ofReal_abs_integral_sub_le_mul_wassersteinEDist hLip
    (integrable_of_bdd_meas hm hb) (integrable_of_bdd_meas hm hb)

/-- **Kantorovich–Rubinstein upper bound for `minorMeasureDelta` (real-valued form)**. -/
theorem minorMeasureDelta_le_mul_wassersteinEDist [PseudoEMetricSpace X]
    {c : X × U → ℝ} {T : Kernel (X × U) X} {ρ τ : Measure X}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] {ε : ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (minorRelValue c T ρ ε))
    (hm : Measurable (minorRelValue c T ρ ε))
    (hb : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M)
    (hfin : TauCeti.wassersteinEDist 1 ρ τ ≠ ∞) :
    minorMeasureDelta c T ρ τ ε ≤ (L : ℝ) * (TauCeti.wassersteinEDist 1 ρ τ).toReal := by
  have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)).1
    (ofReal_minorMeasureDelta_le_mul_wassersteinEDist hLip hm hb)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h

/-- **Core minorized relative value-function continuity bound**: for any two minorized
`BoundedMeasurableMDP`s `(c, T)` and `(cHat, S)` whose `minorRelValue` functions are bounded
measurable fixed points of `minorBellmanOp`,
`‖h₁ - h₂‖_∞ ≤ ε⁻¹ * (‖c - cHat‖_∞ + d_{h₁}(T, S)) + Δ_{c, T, ε}(ρ, τ)`. -/
theorem supNorm_minorRelValue_sub_le_of_fixedPt [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ}
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    (hh₁_meas : Measurable (minorRelValue c T ρ ε))
    (hh₁_bdd : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M)
    (hh₁_fix : ∀ x, minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x)
    (hh₂_meas : Measurable (minorRelValue cHat S τ ε))
    (hh₂_bdd : ∃ M : ℝ, ∀ x, |minorRelValue cHat S τ ε x| ≤ M)
    (hh₂_fix : ∀ x,
      minorRelValue cHat S τ ε x = minorBellmanOp cHat S τ ε (minorRelValue cHat S τ ε) x) :
    supNorm (fun x ↦ minorRelValue c T ρ ε x - minorRelValue cHat S τ ε x) ≤
      ε⁻¹ * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S) +
        minorMeasureDelta c T ρ τ ε := by
  set h₁ := minorRelValue c T ρ ε; set h₂ := minorRelValue cHat S τ ε
  obtain ⟨Mc₁, hMc₁⟩ := hMDP₁.cost_bdd; obtain ⟨Mc₂, hMc₂⟩ := hMDP₂.cost_bdd
  obtain ⟨Mh₁, hMh₁⟩ := hh₁_bdd; obtain ⟨Mh₂, hMh₂⟩ := hh₂_bdd
  set Dc := supNorm (fun p ↦ c p - cHat p); set KT := kernelFunDist h₁ T S
  set Δ := minorMeasureDelta c T ρ τ ε; set Dh := supNorm (fun x ↦ h₁ x - h₂ x)
  have hε0 : 0 < ε := hmin₁.eps_pos; have h1ε : 0 ≤ 1 - ε := sub_nonneg.2 hmin₁.eps_le_one
  have hstep : Dh ≤ Dc + (KT + ε * Δ) + (1 - ε) * Dh := by
    refine supNorm_le (add_nonneg (add_nonneg (supNorm_nonneg _)
      (add_nonneg (kernelFunDist_nonneg h₁ T S)
        (mul_nonneg hε0.le (minorMeasureDelta_nonneg c T ρ τ ε))))
      (mul_nonneg h1ε (supNorm_nonneg _))) fun x ↦ ?_
    rw [hh₁_fix x, hh₂_fix x, minorBellmanOp_apply, minorBellmanOp_apply]
    refine abs_ciInf_sub_ciInf_le
      (bddBelow_range_of_bdd ⟨Mc₁ + (1 - ε) * Mh₁, fun u ↦ (abs_add_le _ _).trans
        (add_le_add (hMc₁ (x, u))
          (abs_minor_integral_le hmin₁ (le_trans (abs_nonneg (h₁ x)) (hMh₁ x))
            hh₁_meas hMh₁ x u))⟩)
      (bddBelow_range_of_bdd ⟨Mc₂ + (1 - ε) * Mh₂, fun u ↦ (abs_add_le _ _).trans
        (add_le_add (hMc₂ (x, u))
          (abs_minor_integral_le hmin₂ (le_trans (abs_nonneg (h₂ x)) (hMh₂ x))
            hh₂_meas hMh₂ x u))⟩) fun u ↦ ?_
    have hsplit : (c (x, u) + (∫ y, h₁ y ∂(T (x, u)) - ε * ∫ y, h₁ y ∂ρ)) -
        (cHat (x, u) + (∫ y, h₂ y ∂(S (x, u)) - ε * ∫ y, h₂ y ∂τ)) =
        (c (x, u) - cHat (x, u)) +
          ((∫ y, h₁ y ∂(T (x, u)) - ∫ y, h₁ y ∂(S (x, u))) -
            ε * (∫ y, h₁ y ∂ρ - ∫ y, h₁ y ∂τ)) +
          ((∫ y, h₁ y ∂(S (x, u)) - ε * ∫ y, h₁ y ∂τ) -
            (∫ y, h₂ y ∂(S (x, u)) - ε * ∫ y, h₂ y ∂τ)) := by ring
    have hc_le := abs_le_supNorm_of_bdd (bdd_sub_of_bdd ⟨Mc₁, hMc₁⟩ ⟨Mc₂, hMc₂⟩) (x, u)
    have hI_le : |(∫ y, h₁ y ∂(T (x, u)) - ∫ y, h₁ y ∂(S (x, u))) -
        ε * (∫ y, h₁ y ∂ρ - ∫ y, h₁ y ∂τ)| ≤ KT + ε * Δ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hε0.le, ← minorMeasureDelta_def]
      exact add_le_add (abs_integral_sub_le_kernelFunDist_of_bdd ⟨Mh₁, hMh₁⟩ (x, u)) le_rfl
    have hII_le : |(∫ y, h₁ y ∂(S (x, u)) - ε * ∫ y, h₁ y ∂τ) -
        (∫ y, h₂ y ∂(S (x, u)) - ε * ∫ y, h₂ y ∂τ)| ≤ (1 - ε) * Dh :=
      abs_minor_integral_sub_le hmin₂ x u hh₁_meas ⟨Mh₁, hMh₁⟩ hh₂_meas ⟨Mh₂, hMh₂⟩
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
      (add_le_add (add_le_add hc_le hI_le) hII_le)
  have hdiv : Dh ≤ (Dc + KT + ε * Δ) / ε := (le_div_iff₀ hε0).2 (by linarith)
  exact hdiv.trans_eq (by field_simp [hε0.ne'])

/-- **Core minorized average-cost continuity bound**:
`‖J_∞^*(c, T) - J_∞^*(cHat, S)‖_∞ ≤ 2 * ε * Δ_{c, T, ε}(ρ, τ) + ‖c - cHat‖_∞ + d_{h₁}(T, S)`. -/
theorem average_continuity_minorized_of_acoe [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ}
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    (hh₁_meas : Measurable (minorRelValue c T ρ ε))
    (hh₁_bdd : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M)
    (hh₁_fix : ∀ x, minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x)
    (hg₁ : ∀ x, optAverageValue c T x = ε * ∫ y, minorRelValue c T ρ ε y ∂ρ)
    (hh₂_meas : Measurable (minorRelValue cHat S τ ε))
    (hh₂_bdd : ∃ M : ℝ, ∀ x, |minorRelValue cHat S τ ε x| ≤ M)
    (hh₂_fix : ∀ x,
      minorRelValue cHat S τ ε x = minorBellmanOp cHat S τ ε (minorRelValue cHat S τ ε) x)
    (hg₂ : ∀ x, optAverageValue cHat S x = ε * ∫ y, minorRelValue cHat S τ ε y ∂τ) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      2 * ε * minorMeasureDelta c T ρ τ ε + supNorm (fun p ↦ c p - cHat p) +
        kernelFunDist (minorRelValue c T ρ ε) T S := by
  have : IsProbabilityMeasure τ := hmin₂.rho_prob
  set h₁ := minorRelValue c T ρ ε; set h₂ := minorRelValue cHat S τ ε
  have hε0 : 0 < ε := hmin₁.eps_pos
  have hDh : supNorm (fun x ↦ h₁ x - h₂ x) ≤
      ε⁻¹ * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₁ T S) +
        minorMeasureDelta c T ρ τ ε :=
    supNorm_minorRelValue_sub_le_of_fixedPt hMDP₁ hMDP₂ hmin₁ hmin₂
      hh₁_meas hh₁_bdd hh₁_fix hh₂_meas hh₂_bdd hh₂_fix
  have hεDh : ε * supNorm (fun x ↦ h₁ x - h₂ x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₁ T S +
        ε * minorMeasureDelta c T ρ τ ε :=
    (mul_le_mul_of_nonneg_left hDh hε0.le).trans_eq (by field_simp [hε0.ne'])
  refine supNorm_le (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (minorMeasureDelta_nonneg c T ρ τ ε))
    (supNorm_nonneg _)) (kernelFunDist_nonneg h₁ T S)) fun x ↦ ?_
  rw [hg₁ x, hg₂ x, show ε * ∫ y, h₁ y ∂ρ - ε * ∫ y, h₂ y ∂τ =
      ε * (∫ y, h₁ y ∂ρ - ∫ y, h₁ y ∂τ) + ε * (∫ y, h₁ y ∂τ - ∫ y, h₂ y ∂τ) by ring]
  have hdiff := abs_integral_sub_prob_le_supNorm (μ := τ) hh₁_meas hh₁_bdd hh₂_meas hh₂_bdd
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hε0.le, ← minorMeasureDelta_def]
  have hmul : ε * |∫ y, h₁ y ∂τ - ∫ y, h₂ y ∂τ| ≤ ε * supNorm (fun y ↦ h₁ y - h₂ y) :=
    mul_le_mul_of_nonneg_left hdiff hε0.le
  linarith

/-- **Minorized average-cost continuity under basic regularity (claim 1)**. -/
theorem upperboundacoe1_basicRegularity [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] {ρ τ : Measure X} {ε : ℝ}
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      2 * ε * minorMeasureDelta c T ρ τ ε + supNorm (fun p ↦ c p - cHat p) +
        kernelFunDist (minorRelValue c T ρ ε) T S := by
  obtain ⟨hc₁, hb₁, hf₁, -, -, hg₁, -⟩ := minoracoe_basicRegularity hreg₁ hmin₁
  obtain ⟨hc₂, hb₂, hf₂, -, -, hg₂, -⟩ := minoracoe_basicRegularity hreg₂ hmin₂
  exact average_continuity_minorized_of_acoe
    hreg₁.toBoundedMeasurableMDP hreg₂.toBoundedMeasurableMDP hmin₁ hmin₂
    hc₁.measurable hb₁ hf₁ hg₁ hc₂.measurable hb₂ hf₂ hg₂

private lemma kernelFunDist_minorRelValue_eq_of_sub_const {c : X × U → ℝ}
    {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S] {ρ : Measure X} {ε ε' : ℝ}
    (hm : Measurable (minorRelValue c T ρ ε))
    (hb : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M)
    (hconst : ∃ C : ℝ, ∀ x, minorRelValue c T ρ ε x - minorRelValue c T ρ ε' x = C) :
    kernelFunDist (minorRelValue c T ρ ε') T S = kernelFunDist (minorRelValue c T ρ ε) T S := by
  obtain ⟨C, hC⟩ := hconst
  rw [show minorRelValue c T ρ ε' = fun x ↦ minorRelValue c T ρ ε x - C from
    funext fun x ↦ by linarith [hC x]]
  exact kernelFunDist_sub_const (fun _ ↦ integrable_of_bdd_meas hm hb)
    (fun _ ↦ integrable_of_bdd_meas hm hb) C

private lemma average_continuity_minorized_sharp_of_family {c cHat : X × U → ℝ}
    {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε →
      supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        2 * ε' * minorMeasureDelta c T ρ τ ε' + supNorm (fun p ↦ c p - cHat p) +
          kernelFunDist (minorRelValue c T ρ ε') T S)
    (hΔ : ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε →
      minorMeasureDelta c T ρ τ ε' = minorMeasureDelta c T ρ τ ε)
    (hK : ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε →
      kernelFunDist (minorRelValue c T ρ ε') T S = kernelFunDist (minorRelValue c T ρ ε) T S) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S := by
  refine le_of_forall_pos_le_add_mul (K := 2 * minorMeasureDelta c T ρ τ ε) fun δ hδ ↦ ?_
  set ε' := min δ ε
  have hε'0 : 0 < ε' := lt_min hδ hε; have hε'le : ε' ≤ ε := min_le_right δ ε
  have hε'δ : ε' ≤ δ := min_le_left δ ε; have hbase := hbound ε' hε'0 hε'le
  rw [hΔ ε' hε'0 hε'le, hK ε' hε'0 hε'le] at hbase
  have hΔ0 : 0 ≤ minorMeasureDelta c T ρ τ ε := minorMeasureDelta_nonneg c T ρ τ ε; nlinarith

/-- **Sharpened minorized average-cost continuity under basic regularity (`ε' → 0⁺`)**: sending
`ε' → 0⁺` eliminates the `2 * ε * Δ` term without assuming `W_1(ρ, τ) < ∞`. -/
theorem average_continuity_minorized_sharp [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] {ρ τ : Measure X} {ε : ℝ}
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S := by
  have : IsProbabilityMeasure τ := hmin₂.rho_prob
  obtain ⟨hc₁, hb₁, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg₁ hmin₁
  exact average_continuity_minorized_sharp_of_family hmin₁.eps_pos
    (fun ε' h0 hle ↦ upperboundacoe1_basicRegularity hreg₁ hreg₂
      (hmin₁.mono h0 hle) (hmin₂.mono h0 hle))
    (fun ε' h0 hle ↦ minorMeasureDelta_eq_of_le (τ := τ) hreg₁ hmin₁ h0 hle)
    (fun ε' h0 hle ↦ kernelFunDist_minorRelValue_eq_of_sub_const (S := S) hc₁.measurable hb₁
      (minorRelValue_sub_const hreg₁ hmin₁ h0 hle))

/-- **Lipschitz minorized average-cost continuity in `ℝ≥0∞` under basic regularity** (no finiteness
assumption on `kernelWassersteinEDist T S` or `W_1(ρ, τ)`). -/
theorem upperboundacoe1_lipschitz_ennreal_basicRegularity [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] {ρ τ : Measure X} {ε : ℝ}
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    {Lh : ℝ≥0} (hLip : LipschitzWith Lh (minorRelValue c T ρ ε)) :
    ENNReal.ofReal (supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x)) ≤
      ENNReal.ofReal (supNorm (fun p ↦ c p - cHat p)) +
        (Lh : ℝ≥0∞) * kernelWassersteinEDist T S := by
  obtain ⟨hc₁, hb₁, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg₁ hmin₁
  have hbase :=
    ENNReal.ofReal_le_ofReal (average_continuity_minorized_sharp hreg₁ hreg₂ hmin₁ hmin₂)
  rw [ENNReal.ofReal_add (supNorm_nonneg _) (kernelFunDist_nonneg _ T S)] at hbase
  exact hbase.trans (add_le_add_right
    (kernelFunDist_ofReal_le_mul_wassersteinEDist hLip
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)) _)

/-- **Lipschitz minorized average-cost continuity under basic regularity (claim 2)**. -/
theorem upperboundacoe1_lipschitz_basicRegularity [PseudoEMetricSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] {ρ τ : Measure X} {ε : ℝ}
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    {Lh : ℝ≥0} (hLip : LipschitzWith Lh (minorRelValue c T ρ ε))
    (hfin : kernelWassersteinEDist T S ≠ ∞) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + (Lh : ℝ) * (kernelWassersteinEDist T S).toReal := by
  obtain ⟨hc₁, hb₁, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg₁ hmin₁
  exact (average_continuity_minorized_sharp hreg₁ hreg₂ hmin₁ hmin₂).trans
    (add_le_add_right (kernelFunDist_le_mul_wassersteinEDist_toReal hLip
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁) hfin) _)

/-- **Minorized average-cost continuity for finite-action bounded measurable MDPs**. -/
theorem upperboundacoe1_fintype [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hMDP₁ : BoundedMeasurableMDP c T)
    (hMDP₂ : BoundedMeasurableMDP cHat S) (hmin₁ : Minorization T ρ ε)
    (hmin₂ : Minorization S τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      2 * ε * minorMeasureDelta c T ρ τ ε + supNorm (fun p ↦ c p - cHat p) +
        kernelFunDist (minorRelValue c T ρ ε) T S := by
  obtain ⟨hm₁, hb₁, hf₁, -, -, hg₁, -⟩ := minoracoe_boundedMeasurable_fintype hMDP₁ hmin₁
  obtain ⟨hm₂, hb₂, hf₂, -, -, hg₂, -⟩ := minoracoe_boundedMeasurable_fintype hMDP₂ hmin₂
  exact average_continuity_minorized_of_acoe hMDP₁ hMDP₂ hmin₁ hmin₂
    hm₁ hb₁ hf₁ hg₁ hm₂ hb₂ hf₂ hg₂

/-- **Sharpened minorized average-cost continuity for finite-action bounded measurable MDPs**. -/
theorem average_continuity_minorized_sharp_fintype [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hMDP₁ : BoundedMeasurableMDP c T)
    (hMDP₂ : BoundedMeasurableMDP cHat S) (hmin₁ : Minorization T ρ ε)
    (hmin₂ : Minorization S τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S := by
  have : IsProbabilityMeasure τ := hmin₂.rho_prob
  obtain ⟨hm₁, hb₁, -⟩ := minoracoe_boundedMeasurable_fintype hMDP₁ hmin₁
  exact average_continuity_minorized_sharp_of_family hmin₁.eps_pos
    (fun ε' h0 hle ↦ upperboundacoe1_fintype hMDP₁ hMDP₂
      (hmin₁.mono h0 hle) (hmin₂.mono h0 hle))
    (fun ε' h0 hle ↦ minorMeasureDelta_eq_of_le_fintype (τ := τ) hMDP₁ hmin₁ h0 hle)
    (fun ε' h0 hle ↦ kernelFunDist_minorRelValue_eq_of_sub_const (S := S) hm₁ hb₁
      (minorRelValue_sub_const_fintype hMDP₁ hmin₁ h0 hle))

/-- **Mixed minorized average-cost continuity** (continuous reference, finite-action approx). -/
theorem upperboundacoe1_mixed [TopologicalSpace X] [TopologicalSpace U]
    [OpensMeasurableSpace (X × U)] [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hreg₁ : BasicRegularity c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      2 * ε * minorMeasureDelta c T ρ τ ε + supNorm (fun p ↦ c p - cHat p) +
        kernelFunDist (minorRelValue c T ρ ε) T S :=
  upperboundacoe1_fintype hreg₁.toBoundedMeasurableMDP hMDP₂ hmin₁ hmin₂

/-- **Sharpened mixed minorized average-cost continuity**. -/
theorem average_continuity_minorized_sharp_mixed [TopologicalSpace X] [TopologicalSpace U]
    [OpensMeasurableSpace (X × U)] [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hreg₁ : BasicRegularity c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S :=
  average_continuity_minorized_sharp_fintype hreg₁.toBoundedMeasurableMDP hMDP₂ hmin₁ hmin₂

end AverageContinuityMinorized

/-! ### 4. Average-Cost Robustness under Minorization -/

section AverageRobustnessMinorized

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- **Core minorized average-cost robustness bounds**: given two minorized `BoundedMeasurableMDP`s
`(c, T)` and `(cHat, S)`, their bounded measurable ACOE solutions `(g₁, h₁)` and `(g₂, h₂)`, and
any measurable stationary policy `γHat` achieving the ACOE of `(cHat, S)`, both performance-loss
bounds hold. -/
theorem average_robust_minorized_of_acoe [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ}
    (hMDP₁ : BoundedMeasurableMDP c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    (hh₁_meas : Measurable (minorRelValue c T ρ ε))
    (hh₁_bdd : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M)
    (hh₁_fix : ∀ x, minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x)
    (hg₁ : ∀ x, optAverageValue c T x = ε * ∫ y, minorRelValue c T ρ ε y ∂ρ)
    (hh₂_meas : Measurable (minorRelValue cHat S τ ε))
    (hh₂_bdd : ∃ M : ℝ, ∀ x, |minorRelValue cHat S τ ε x| ≤ M)
    (hh₂_fix : ∀ x,
      minorRelValue cHat S τ ε x = minorBellmanOp cHat S τ ε (minorRelValue cHat S τ ε) x)
    (hg₂ : ∀ x, optAverageValue cHat S x = ε * ∫ y, minorRelValue cHat S τ ε y ∂τ)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hγHat_acoe : ∀ x,
      ε * ∫ y, minorRelValue cHat S τ ε y ∂τ + minorRelValue cHat S τ ε x =
        cHat (x, γHat x) + ∫ y, minorRelValue cHat S τ ε y ∂(S (x, γHat x))) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S) +
          2 * minorMeasureDelta c T ρ τ ε ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S +
          kernelFunDist (minorRelValue cHat S τ ε) T S +
          2 * ε * minorMeasureDelta c T ρ τ ε := by
  have : IsProbabilityMeasure ρ := hmin₁.rho_prob
  have : IsProbabilityMeasure τ := hmin₂.rho_prob
  set h₁ := minorRelValue c T ρ ε; set h₂ := minorRelValue cHat S τ ε
  set g₁ := ε * ∫ y, h₁ y ∂ρ; set g₂ := ε * ∫ y, h₂ y ∂τ
  set Dc := supNorm (fun p ↦ c p - cHat p)
  set K₁ := kernelFunDist h₁ T S; set K₂ := kernelFunDist h₂ T S
  set Δ := minorMeasureDelta c T ρ τ ε
  have hε0 : 0 < ε := hmin₁.eps_pos; have h1ε : 0 ≤ 1 - ε := sub_nonneg.2 hmin₁.eps_le_one
  refine ⟨?_, ?_⟩
  · have hDh : supNorm (fun x ↦ h₁ x - h₂ x) ≤ ε⁻¹ * (Dc + K₁) + Δ :=
      supNorm_minorRelValue_sub_le_of_fixedPt hMDP₁ hMDP₂ hmin₁ hmin₂
        hh₁_meas hh₁_bdd hh₁_fix hh₂_meas hh₂_bdd hh₂_fix
    obtain ⟨hhT_meas, hhT_bdd, hhT_fix, -, -, hgT⟩ :=
      averageValue_bellman_consistency hMDP₁ hmin₁ hγHat
    set hT := policyMinorRelValue c T ρ ε γHat; set gT := ε * ∫ y, hT y ∂ρ
    set Dth := supNorm (fun x ↦ hT x - h₂ x); set Dh := supNorm (fun x ↦ h₁ x - h₂ x)
    have hstep : Dth ≤ Dc + (1 - ε) * Dth + (2 - 2 * ε) * Dh + (K₁ + ε * Δ) := by
      refine supNorm_le (add_nonneg (add_nonneg (add_nonneg (supNorm_nonneg _)
        (mul_nonneg h1ε (supNorm_nonneg _))) (mul_nonneg (by linarith) (supNorm_nonneg _)))
        (add_nonneg (kernelFunDist_nonneg h₁ T S)
          (mul_nonneg hε0.le (minorMeasureDelta_nonneg c T ρ τ ε)))) fun x ↦ ?_
      have hhT_eq : hT x = c (x, γHat x) + (∫ y, hT y ∂(T (x, γHat x)) - ε * ∫ y, hT y ∂ρ) := by
        simpa only [policyMinorBellmanOp_apply] using hhT_fix x
      have hh₂_eq : h₂ x = cHat (x, γHat x) + (∫ y, h₂ y ∂(S (x, γHat x)) - ε * ∫ y, h₂ y ∂τ) := by
        linarith [hγHat_acoe x]
      have hsub_h : Measurable (fun y ↦ h₂ y - h₁ y) := hh₂_meas.sub hh₁_meas
      have hsub_bdd := bdd_sub_of_bdd hh₂_bdd hh₁_bdd
      have hsplit : hT x - h₂ x = (c (x, γHat x) - cHat (x, γHat x)) +
          ((∫ y, hT y ∂(T (x, γHat x)) - ε * ∫ y, hT y ∂ρ) -
            (∫ y, h₂ y ∂(T (x, γHat x)) - ε * ∫ y, h₂ y ∂ρ)) +
          ((∫ y, (h₂ y - h₁ y) ∂(T (x, γHat x)) - ε * ∫ y, (h₂ y - h₁ y) ∂ρ) -
            (∫ y, (h₂ y - h₁ y) ∂(S (x, γHat x)) - ε * ∫ y, (h₂ y - h₁ y) ∂τ)) +
          ((∫ y, h₁ y ∂(T (x, γHat x)) - ∫ y, h₁ y ∂(S (x, γHat x))) -
            ε * (∫ y, h₁ y ∂ρ - ∫ y, h₁ y ∂τ)) := by
        rw [hhT_eq, hh₂_eq,
          integral_sub (integrable_of_bdd_meas hh₂_meas hh₂_bdd)
            (integrable_of_bdd_meas hh₁_meas hh₁_bdd),
          integral_sub (integrable_of_bdd_meas hh₂_meas hh₂_bdd)
            (integrable_of_bdd_meas hh₁_meas hh₁_bdd),
          integral_sub (integrable_of_bdd_meas hh₂_meas hh₂_bdd)
            (integrable_of_bdd_meas hh₁_meas hh₁_bdd),
          integral_sub (integrable_of_bdd_meas hh₂_meas hh₂_bdd)
            (integrable_of_bdd_meas hh₁_meas hh₁_bdd)]; ring
      have hc_le := abs_le_supNorm_of_bdd (bdd_sub_of_bdd hMDP₁.cost_bdd hMDP₂.cost_bdd) (x, γHat x)
      have hI_le : |(∫ y, hT y ∂(T (x, γHat x)) - ε * ∫ y, hT y ∂ρ) -
          (∫ y, h₂ y ∂(T (x, γHat x)) - ε * ∫ y, h₂ y ∂ρ)| ≤ (1 - ε) * Dth :=
        abs_minor_integral_sub_le hmin₁ x (γHat x) hhT_meas hhT_bdd hh₂_meas hh₂_bdd
      have hII_le : |(∫ y, (h₂ y - h₁ y) ∂(T (x, γHat x)) - ε * ∫ y, (h₂ y - h₁ y) ∂ρ) -
          (∫ y, (h₂ y - h₁ y) ∂(S (x, γHat x)) - ε * ∫ y, (h₂ y - h₁ y) ∂τ)| ≤
          (2 - 2 * ε) * Dh := by
        have h1 := abs_minor_integral_of_sub_le hmin₁ x (γHat x) hsub_h hsub_bdd
        have h2 := abs_minor_integral_of_sub_le hmin₂ x (γHat x) hsub_h hsub_bdd
        rw [supNorm_sub_comm h₂ h₁] at h1 h2
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hIII_le : |(∫ y, h₁ y ∂(T (x, γHat x)) - ∫ y, h₁ y ∂(S (x, γHat x))) -
          ε * (∫ y, h₁ y ∂ρ - ∫ y, h₁ y ∂τ)| ≤ K₁ + ε * Δ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hε0.le, ← minorMeasureDelta_def]
        exact add_le_add (abs_integral_sub_le_kernelFunDist_of_bdd hh₁_bdd (x, γHat x)) le_rfl
      rw [hsplit]
      exact ((abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)).trans
        (add_le_add (add_le_add (add_le_add hc_le hI_le) hII_le) hIII_le)
    have hεDth : ε * Dth ≤ Dc + (2 - 2 * ε) * Dh + K₁ + ε * Δ := by linarith
    have hgain : |gT - g₁| ≤ (2 / ε) * (Dc + K₁) + 2 * Δ := by
      have hg_diff : |gT - g₁| ≤ ε * Dth + ε * Dh := by
        rw [show gT - g₁ = ε * (∫ y, hT y ∂ρ - ∫ y, h₁ y ∂ρ) by ring, abs_mul,
          abs_of_nonneg hε0.le]
        have htri : |∫ y, hT y ∂ρ - ∫ y, h₁ y ∂ρ| ≤ Dth + Dh := by
          rw [show ∫ y, hT y ∂ρ - ∫ y, h₁ y ∂ρ =
              (∫ y, hT y ∂ρ - ∫ y, h₂ y ∂ρ) + (∫ y, h₂ y ∂ρ - ∫ y, h₁ y ∂ρ) by ring]
          refine (abs_add_le _ _).trans (add_le_add
            (abs_integral_sub_prob_le_supNorm hhT_meas hhT_bdd hh₂_meas hh₂_bdd) ?_)
          rw [abs_sub_comm]
          exact abs_integral_sub_prob_le_supNorm hh₁_meas hh₁_bdd hh₂_meas hh₂_bdd
        nlinarith
      have hcomb : |gT - g₁| ≤ Dc + K₁ + ε * Δ + (2 - ε) * Dh := by linarith
      refine (hcomb.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hDh (by linarith : 0 ≤ 2 - ε)) _)).trans_eq ?_
      field_simp [hε0.ne']; ring
    refine supNorm_le (add_nonneg (mul_nonneg (div_nonneg (by norm_num) hε0.le)
      (add_nonneg (supNorm_nonneg _) (kernelFunDist_nonneg h₁ T S)))
      (mul_nonneg (by norm_num) (minorMeasureDelta_nonneg c T ρ τ ε))) fun x ↦ ?_
    rw [hgT x, hg₁ x]; exact hgain
  · have hcont : supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        2 * ε * Δ + Dc + K₁ :=
      average_continuity_minorized_of_acoe hMDP₁ hMDP₂ hmin₁ hmin₂
        hh₁_meas hh₁_bdd hh₁_fix hg₁ hh₂_meas hh₂_bdd hh₂_fix hg₂
    have hineq : ∀ x, c (x, γHat x) + ∫ y, h₂ y ∂(T (x, γHat x)) ≤ (g₂ + Dc + K₂) + h₂ x :=
      fun x ↦ by
        have hc_le :=
          abs_le_supNorm_of_bdd (bdd_sub_of_bdd hMDP₁.cost_bdd hMDP₂.cost_bdd) (x, γHat x)
        have hK_le := abs_integral_sub_le_kernelFunDist_of_bdd (T := T) (S := S) hh₂_bdd (x, γHat x)
        linarith [hγHat_acoe x, (abs_le.1 hc_le).2, (abs_le.1 hK_le).2]
    have hcomp : ∀ x, averageValue c T (stationaryPolicy γHat hγHat) x ≤ g₂ + Dc + K₂ :=
      averageValue_le_of_bellman_ineq T hMDP₁.cost_measurable hMDP₁.cost_bdd
        hh₂_meas hh₂_bdd hγHat hineq
    have hopt_le : ∀ x, optAverageValue c T x ≤ averageValue c T (stationaryPolicy γHat hγHat) x :=
      fun x ↦ optAverageValue_le T _ x hMDP₁.cost_nonneg
        (let ⟨M, hM⟩ := hMDP₁.cost_bdd; ⟨M, fun p ↦ (le_abs_self _).trans (hM p)⟩)
    have hg_diff : |g₁ - g₂| ≤ 2 * ε * Δ + Dc + K₁ := by
      obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ρ
      have hbdd : BddAbove (Set.range fun x ↦ |optAverageValue c T x - optAverageValue cHat S x|) :=
        ⟨|g₁ - g₂|, forall_mem_range.2 fun x ↦ by rw [hg₁ x, hg₂ x]⟩
      have hpt := abs_le_supNorm hbdd x₀
      rw [hg₁ x₀, hg₂ x₀] at hpt; exact hpt.trans hcont
    refine supNorm_le (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (supNorm_nonneg _)) (kernelFunDist_nonneg h₁ T S))
      (kernelFunDist_nonneg h₂ T S))
      (mul_nonneg (mul_nonneg (by norm_num) hε0.le)
        (minorMeasureDelta_nonneg c T ρ τ ε))) fun x ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.2 (hopt_le x)), hg₁ x]; linarith [hcomp x, (abs_le.1 hg_diff).1]

/-- **Minorized average-cost robustness under basic regularity**: both performance-loss bounds for
any measurable stationary policy `γHat` attaining the ACOE of `(cHat, S)`. -/
theorem upperbound3acoe_basicRegularity [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] {ρ τ : Measure X} {ε : ℝ}
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hγHat_acoe : ∀ x,
      ε * ∫ y, minorRelValue cHat S τ ε y ∂τ + minorRelValue cHat S τ ε x =
        cHat (x, γHat x) + ∫ y, minorRelValue cHat S τ ε y ∂(S (x, γHat x))) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S) +
          2 * minorMeasureDelta c T ρ τ ε ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S +
          kernelFunDist (minorRelValue cHat S τ ε) T S +
          2 * ε * minorMeasureDelta c T ρ τ ε := by
  obtain ⟨hc₁, hb₁, hf₁, -, -, hg₁, -⟩ := minoracoe_basicRegularity hreg₁ hmin₁
  obtain ⟨hc₂, hb₂, hf₂, -, -, hg₂, -⟩ := minoracoe_basicRegularity hreg₂ hmin₂
  exact average_robust_minorized_of_acoe
    hreg₁.toBoundedMeasurableMDP hreg₂.toBoundedMeasurableMDP hmin₁ hmin₂
    hc₁.measurable hb₁ hf₁ hg₁ hc₂.measurable hb₂ hf₂ hg₂ hγHat hγHat_acoe

/-- **Minorized average-cost robustness for finite-action bounded measurable MDPs**. -/
theorem upperbound3acoe_fintype [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hMDP₁ : BoundedMeasurableMDP c T)
    (hMDP₂ : BoundedMeasurableMDP cHat S) (hmin₁ : Minorization T ρ ε)
    (hmin₂ : Minorization S τ ε) {γHat : X → U} (hγHat : Measurable γHat)
    (hγHat_acoe : ∀ x,
      ε * ∫ y, minorRelValue cHat S τ ε y ∂τ + minorRelValue cHat S τ ε x =
        cHat (x, γHat x) + ∫ y, minorRelValue cHat S τ ε y ∂(S (x, γHat x))) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S) +
          2 * minorMeasureDelta c T ρ τ ε ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S +
          kernelFunDist (minorRelValue cHat S τ ε) T S +
          2 * ε * minorMeasureDelta c T ρ τ ε := by
  obtain ⟨hm₁, hb₁, hf₁, -, -, hg₁, -⟩ := minoracoe_boundedMeasurable_fintype hMDP₁ hmin₁
  obtain ⟨hm₂, hb₂, hf₂, -, -, hg₂, -⟩ := minoracoe_boundedMeasurable_fintype hMDP₂ hmin₂
  exact average_robust_minorized_of_acoe hMDP₁ hMDP₂ hmin₁ hmin₂
    hm₁ hb₁ hf₁ hg₁ hm₂ hb₂ hf₂ hg₂ hγHat hγHat_acoe

/-- **Mixed minorized average-cost robustness**: continuous reference MDP `(c, T)` satisfying
`BasicRegularity` and finite-action bounded measurable approximate MDP `(cHat, S)`. -/
theorem upperbound3acoe_mixed_fintype [TopologicalSpace X] [TopologicalSpace U]
    [OpensMeasurableSpace (X × U)] [Finite U] [Nonempty U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} (hreg₁ : BasicRegularity c T) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hγHat_acoe : ∀ x,
      ε * ∫ y, minorRelValue cHat S τ ε y ∂τ + minorRelValue cHat S τ ε x =
        cHat (x, γHat x) + ∫ y, minorRelValue cHat S τ ε y ∂(S (x, γHat x))) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S) +
          2 * minorMeasureDelta c T ρ τ ε ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S +
          kernelFunDist (minorRelValue cHat S τ ε) T S +
          2 * ε * minorMeasureDelta c T ρ τ ε :=
  upperbound3acoe_fintype hreg₁.toBoundedMeasurableMDP hMDP₂ hmin₁ hmin₂ hγHat hγHat_acoe

end AverageRobustnessMinorized

end Papers.arxiv_2410_14116
