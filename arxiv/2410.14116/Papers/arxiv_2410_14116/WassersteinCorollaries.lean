module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v1), https://arxiv.org/abs/2410.14116v1. Original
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
public import Papers.arxiv_2410_14116.VanishingDiscount
public import Papers.arxiv_2410_14116.ModelRobustness
public import Papers.arxiv_2410_14116.Quantization
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Vanishing-Discount Continuity & Robustness, Wasserstein Corollaries, and Invariant-Measure Bounds

Vanishing-discount average-cost continuity and robustness theorems, Wasserstein-regular discounted
and average-cost corollaries, finite-state quantization performance-loss corollaries, and the
control-free invariant-measure stability corollary (`arXiv:2410.14116v1`, Sections 2.2, 2.3, 2.4,
3.1, and 5).

## Main declarations

- `Papers.arxiv_2410_14116.wassersteinEDist_le_diam_of_compactSpace`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_le_diam_of_compactSpace`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_ne_top_of_compactSpace`:
  automatic diameter bound and finiteness of `W_1` and `kernelWassersteinEDist` on compact spaces.
- `Papers.arxiv_2410_14116.vanishing_continuity_wasserstein`,
  `Papers.arxiv_2410_14116.vanishing_continuity_wasserstein_ennreal`,
  `Papers.arxiv_2410_14116.vanishing_continuity_funDist`,
  `Papers.arxiv_2410_14116.thrm_vanishing_continuity`:
  Theorem 2.6, vanishing-discount average-cost continuity.
- `Papers.arxiv_2410_14116.vanishing_robust_of_canonicalTriplet`,
  `Papers.arxiv_2410_14116.vanishing_robust_two_const`,
  `Papers.arxiv_2410_14116.vanishing_robust_funDist`,
  `Papers.arxiv_2410_14116.thrm_vanishing_robust`:
  Theorem 2.9, vanishing-discount average-cost robustness.
- `Papers.arxiv_2410_14116.cor_discounted_wasserstein_regular`,
  `Papers.arxiv_2410_14116.cor_discounted_wasserstein_regular_fintype`,
  `Papers.arxiv_2410_14116.cor_discounted_both_wasserstein_regular`:
  Corollary 2.1, discounted Wasserstein-regular bounds.
- `Papers.arxiv_2410_14116.cor_average_cost_final`,
  `Papers.arxiv_2410_14116.cor_average_cost_final_fintype`:
  Corollary 2.2, minorized average-cost bounds.
- `Papers.arxiv_2410_14116.cor_average_cost_vanishing_continuity`,
  `Papers.arxiv_2410_14116.cor_average_cost_vanishing`,
  `Papers.arxiv_2410_14116.cor_average_cost_vanishing_exists`:
  Corollary 2.3, vanishing-discount Wasserstein bounds.
- `Papers.arxiv_2410_14116.cor_quantized_discounted_of_dcoe`,
  `Papers.arxiv_2410_14116.cor_quantized_discounted`,
  `Papers.arxiv_2410_14116.Minorization.quantizedKernel`,
  `Papers.arxiv_2410_14116.cor_quantized_average_sharp`,
  `Papers.arxiv_2410_14116.cor_quantized_average`:
  Section 3.1 quantization corollaries (Kara–Saldi–Yüksel Theorem 6 & Kara–Yüksel Theorem 3.5).
- `Papers.arxiv_2410_14116.continuous_integral_of_wasserstein_lipschitz`,
  `Papers.arxiv_2410_14116.rudolf_schweizer_integral_bound`,
  `Papers.arxiv_2410_14116.rudolf_schweizer_wasserstein_bound`:
  Section 5, Rudolf–Schweizer (2018) Corollary 3.1.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v1`),
Sections 2.2, 2.3, 2.4,
3.1, and 5.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 0. Compact-Space Wasserstein Finiteness and `kernelFunDist` Stability -/

section Helpers

private lemma integrable_of_bdd_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ ω, |f ω| ≤ M) :
    Integrable f μ :=
  let ⟨M, hM⟩ := hbdd
  .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω)

private lemma bdd_sub_of_bdd {α : Type*} {v w : α → ℝ} (hv : ∃ M : ℝ, ∀ a, |v a| ≤ M)
    (hw : ∃ M : ℝ, ∀ a, |w a| ≤ M) : ∃ M : ℝ, ∀ a, |v a - w a| ≤ M :=
  let ⟨Mv, hMv⟩ := hv; let ⟨Mw, hMw⟩ := hw
  ⟨Mv + Mw, fun a ↦ (abs_sub (v a) (w a)).trans (add_le_add (hMv a) (hMw a))⟩

private lemma abs_integral_sub_prob_le_supNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hfb : ∃ M : ℝ, ∀ ω, |f ω| ≤ M)
    (hg : Measurable g) (hgb : ∃ M : ℝ, ∀ ω, |g ω| ≤ M) :
    |∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ| ≤ supNorm (fun ω ↦ f ω - g ω) := by
  have hf_int : Integrable f μ := integrable_of_bdd_meas hf hfb
  have hg_int : Integrable g μ := integrable_of_bdd_meas hg hgb
  rw [← integral_sub hf_int hg_int]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (μ := μ) (hf_int.sub hg_int).abs (integrable_const _) fun ω ↦
      abs_le_supNorm_of_bdd (bdd_sub_of_bdd hfb hgb) ω).trans_eq (by simp))

private lemma bddBelow_bellman_range {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β)
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {v : X → ℝ} (hv : Measurable v)
    (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (x : X) :
    BddBelow (Set.range fun u : U ↦ c (x, u) + β * ∫ y, v y ∂(T (x, u))) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd
  refine ⟨-(max Mc 0 + β * max Mv 0), forall_mem_range.2 fun u ↦ ?_⟩
  have h1 : |c (x, u)| ≤ max Mc 0 := (hMc (x, u)).trans (le_max_left _ _)
  have h2 : |∫ y, v y ∂(T (x, u))| ≤ max Mv 0 :=
    abs_integral_le_integral_abs.trans ((integral_mono (μ := T (x, u))
      (integrable_of_bdd_meas hv ⟨Mv, hMv⟩).abs (integrable_const (max Mv 0)) fun y ↦
        (hMv y).trans (le_max_left _ _)).trans_eq (by simp))
  have h3 : |β * ∫ y, v y ∂(T (x, u))| ≤ β * max Mv 0 := by
    rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left h2 hβ0
  linarith [(abs_le.1 h1).1, (abs_le.1 h3).1]

/-- On a compact pseudometric space with open sets measurable, the `1`-Wasserstein distance between
any two probability measures is bounded above by the diameter of the space. -/
theorem wassersteinEDist_le_diam_of_compactSpace {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X)) := by
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) 1).trans ?_
  have hbound : ∀ z : X × X,
      ‖edist z.1 z.2‖ₑ ≤ ‖ENNReal.ofReal (Metric.diam (Set.univ : Set X))‖ₑ := fun z ↦ by
    simp only [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z.1) (mem_univ z.2))
  refine (eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable hbound).trans ?_
  rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero (μ.prod ν))]
  simp

/-- On a compact pseudometric state space, `kernelWassersteinEDist T S` is bounded above by the
diameter of the space. -/
theorem kernelWassersteinEDist_le_diam_of_compactSpace {X U : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace U]
    (T S : Kernel (X × U) X) [IsMarkovKernel T] [IsMarkovKernel S] :
    kernelWassersteinEDist T S ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X)) :=
  (kernelWassersteinEDist_le_iff T S _).2 fun p ↦
    wassersteinEDist_le_diam_of_compactSpace (T p) (S p)

/-- On a compact pseudometric state space, `kernelWassersteinEDist T S` is automatically finite. -/
theorem kernelWassersteinEDist_ne_top_of_compactSpace {X U : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace U]
    (T S : Kernel (X × U) X) [IsMarkovKernel T] [IsMarkovKernel S] :
    kernelWassersteinEDist T S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (kernelWassersteinEDist_le_diam_of_compactSpace T S)

private lemma kernelFunDist_le_add_two_mul_supNorm {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {f g : X → ℝ} (hf : Measurable f) (hfb : ∃ M : ℝ, ∀ y, |f y| ≤ M)
    (hg : Measurable g) (hgb : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    kernelFunDist f T S ≤ kernelFunDist g T S + 2 * supNorm (fun y ↦ f y - g y) := by
  refine kernelFunDist_le
    (add_nonneg (kernelFunDist_nonneg g T S) (mul_nonneg (by norm_num) (supNorm_nonneg _)))
    fun p ↦ ?_
  have hsplit : ∫ y, f y ∂(T p) - ∫ y, f y ∂(S p) =
      (∫ y, g y ∂(T p) - ∫ y, g y ∂(S p)) +
        ((∫ y, f y ∂(T p) - ∫ y, g y ∂(T p)) - (∫ y, f y ∂(S p) - ∫ y, g y ∂(S p))) := by ring
  have h1 := abs_integral_sub_le_kernelFunDist_of_bdd (T := T) (S := S) hgb p
  have h2 := abs_integral_sub_prob_le_supNorm (μ := T p) hf hfb hg hgb
  have h3 := abs_integral_sub_prob_le_supNorm (μ := S p) hf hfb hg hgb
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)).trans (by linarith)

private lemma tendsto_kernelFunDist_of_tendstoUniformly {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {hSeq : ℕ → X → ℝ} {h : X → ℝ}
    (hhSeq_meas : ∀ k, Measurable (hSeq k))
    (hhSeq_bdd : ∀ k, ∃ M : ℝ, ∀ y, |hSeq k y| ≤ M)
    (hh_meas : Measurable h) (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M)
    (hunif : TendstoUniformly hSeq h atTop) :
    Tendsto (fun k ↦ kernelFunDist (hSeq k) T S) atTop (𝓝 (kernelFunDist h T S)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif (ε / 4) (by linarith))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsup : supNorm (fun y ↦ hSeq k y - h y) ≤ ε / 4 :=
    supNorm_le (by linarith) fun y ↦ by
      have hy := hN k hk y; rw [Real.dist_eq, abs_sub_comm] at hy; exact hy.le
  have h1 := kernelFunDist_le_add_two_mul_supNorm (T := T) (S := S)
    (hhSeq_meas k) (hhSeq_bdd k) hh_meas hh_bdd
  have h2 := kernelFunDist_le_add_two_mul_supNorm (T := T) (S := S)
    hh_meas hh_bdd (hhSeq_meas k) (hhSeq_bdd k)
  rw [supNorm_sub_comm h (hSeq k)] at h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Helpers

/-! ### 1. Vanishing-Discount Average-Cost Continuity (Theorem 2.6) -/

section VanishingContinuity

/-- **Theorem 2.6 (`\label{vanishingproof1}`, Part 1)**: vanishing-discount average-cost continuity
in terms of the uniform Wasserstein-1 kernel discrepancy `kernelWassersteinEDist T S` on a compact
metric state space (where finiteness of `kernelWassersteinEDist T S` is automatic). -/
theorem vanishing_continuity_wasserstein {X U : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {L₁ L₂ : ℝ≥0} (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (heq₁ : EquicontinuousAssump c T L₁) (heq₂ : EquicontinuousAssump cHat S L₂) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal := by
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨βStar, -, hβStar1, hLip_tail⟩ := heq₁.exists_betaStar
  obtain ⟨β, g₁, _, _, g₂, _, _, -, hβ_mem, hβ_lim, htrip₁, -, -, -, hg₁_lim, -,
    htrip₂, -, -, -, hg₂_lim, -⟩ :=
    exists_common_vanishing_discount_subseq hreg₁ hreg₂ heq₁ heq₂ z
  have hfin := kernelWassersteinEDist_ne_top_of_compactSpace T S
  have hdiff_lim : Tendsto (fun k ↦ |(1 - β k) * optDiscountedValue c T (β k) z -
      (1 - β k) * optDiscountedValue cHat S (β k) z|) atTop (𝓝 |g₁ - g₂|) :=
    ((hg₁_lim z).sub (hg₂_lim z)).abs
  have hrhs_lim : Tendsto (fun k ↦ supNorm (fun p ↦ c p - cHat p) +
        β k * (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal) atTop
      (𝓝 (supNorm (fun p ↦ c p - cHat p) + (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal)) := by
    simpa only [one_mul] using
      ((hβ_lim.mul_const (L₁ : ℝ)).mul_const (kernelWassersteinEDist T S).toReal).const_add
        (supNorm (fun p ↦ c p - cHat p))
  have hev : ∀ᶠ k in atTop, |(1 - β k) * optDiscountedValue c T (β k) z -
        (1 - β k) * optDiscountedValue cHat S (β k) z| ≤
      supNorm (fun p ↦ c p - cHat p) + β k * (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal := by
    filter_upwards [(tendsto_order.1 hβ_lim).1 βStar hβStar1] with k hk
    have hβ0 : 0 ≤ β k := (hβ_mem k).1.le; have hβ1 : β k < 1 := (hβ_mem k).2
    have h1β : 0 < 1 - β k := sub_pos.2 hβ1
    obtain ⟨-, hb₁, -⟩ := dcoe_basicRegularity hreg₁ hβ0 hβ1
    obtain ⟨-, hb₂, -⟩ := dcoe_basicRegularity hreg₂ hβ0 hβ1
    have hcont := discounted_continuity_lipschitz_basicRegularity hreg₁ hreg₂ hβ0 hβ1
      (hLip_tail (β k) hk.le hβ1) hfin
    have hpt := abs_le_supNorm_of_bdd (bdd_sub_of_bdd hb₁ hb₂) z
    calc |(1 - β k) * optDiscountedValue c T (β k) z -
            (1 - β k) * optDiscountedValue cHat S (β k) z|
        = (1 - β k) * |optDiscountedValue c T (β k) z - optDiscountedValue cHat S (β k) z| := by
            rw [← mul_sub, abs_mul, abs_of_pos h1β]
      _ ≤ (1 - β k) * ((1 - β k)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
            (β k / (1 - β k)) * (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal) :=
            mul_le_mul_of_nonneg_left (hpt.trans hcont) h1β.le
      _ = supNorm (fun p ↦ c p - cHat p) +
            β k * (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal := by field_simp [h1β.ne']
  have hgap := le_of_tendsto_of_tendsto hdiff_lim hrhs_lim hev
  refine supNorm_le
    (add_nonneg (supNorm_nonneg _) (mul_nonneg L₁.coe_nonneg ENNReal.toReal_nonneg)) fun x ↦ ?_
  rw [htrip₁.optAverageValue_eq x, htrip₂.optAverageValue_eq x]; exact hgap

/-- **Theorem 2.6 (`\label{vanishingproof1}`, Part 1, `ℝ≥0∞` form)**: extended-nonnegative-real
statement of vanishing-discount average-cost continuity. -/
theorem vanishing_continuity_wasserstein_ennreal {X U : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {L₁ L₂ : ℝ≥0} (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (heq₁ : EquicontinuousAssump c T L₁) (heq₂ : EquicontinuousAssump cHat S L₂) :
    ENNReal.ofReal (supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x)) ≤
      ENNReal.ofReal (supNorm (fun p ↦ c p - cHat p)) +
        (L₁ : ℝ≥0∞) * kernelWassersteinEDist T S := by
  have hbase := ENNReal.ofReal_le_ofReal (vanishing_continuity_wasserstein hreg₁ hreg₂ heq₁ heq₂)
  rw [ENNReal.ofReal_add (supNorm_nonneg _) (mul_nonneg L₁.coe_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul L₁.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_toReal (kernelWassersteinEDist_ne_top_of_compactSpace T S)] at hbase
  exact hbase

/-- **Theorem 2.6 (`\label{vanishingproof1}`, Part 2)**: vanishing-discount average-cost continuity
in terms of the test-function kernel discrepancy `kernelFunDist h₁ T S` along any common
vanishing-discount sequence `β k → 1` with uniform convergence of `shiftedDiscountedValue c T (β k)
z` to `h₁`. Note that uniform convergence of shifted value functions suffices without requiring
Assumption 2.1(c). -/
theorem vanishing_continuity_funDist {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    {β : ℕ → ℝ} (hβ_mem : ∀ k, 0 < β k ∧ β k < 1) (hβ_lim : Tendsto β atTop (𝓝 1))
    {z : X} {g₁ g₂ : ℝ} {h₁ : X → ℝ} {γ₁ : X → U}
    (htrip₁ : IsCanonicalTriplet c T g₁ h₁ γ₁) (hg₂_eq : ∀ x, optAverageValue cHat S x = g₂)
    (hg₁_lim : Tendsto (fun k ↦ (1 - β k) * optDiscountedValue c T (β k) z) atTop (𝓝 g₁))
    (hg₂_lim : Tendsto (fun k ↦ (1 - β k) * optDiscountedValue cHat S (β k) z) atTop (𝓝 g₂))
    (hh₁_unif : TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β k) z) h₁ atTop) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₁ T S := by
  have hshift_meas : ∀ k, Measurable (shiftedDiscountedValue c T (β k) z) := fun k ↦ by
    obtain ⟨hc₁, -⟩ := dcoe_basicRegularity hreg₁ (hβ_mem k).1.le (hβ_mem k).2
    rw [shiftedDiscountedValue_def]; exact hc₁.measurable.sub measurable_const
  have hshift_bdd : ∀ k, ∃ M : ℝ, ∀ y, |shiftedDiscountedValue c T (β k) z y| ≤ M := fun k ↦ by
    obtain ⟨-, ⟨M, hM⟩, -⟩ := dcoe_basicRegularity hreg₁ (hβ_mem k).1.le (hβ_mem k).2
    exact ⟨M + M, fun y ↦ by
      rw [shiftedDiscountedValue_apply]; exact (abs_sub _ _).trans (add_le_add (hM y) (hM z))⟩
  have hkd_eq : ∀ k, kernelFunDist (optDiscountedValue c T (β k)) T S =
      kernelFunDist (shiftedDiscountedValue c T (β k) z) T S := fun k ↦ by
    obtain ⟨hc₁, hb₁, -⟩ := dcoe_basicRegularity hreg₁ (hβ_mem k).1.le (hβ_mem k).2
    rw [shiftedDiscountedValue_def]
    exact (kernelFunDist_sub_const (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁) (optDiscountedValue c T (β k) z)).symm
  have hkd_lim : Tendsto (fun k ↦ kernelFunDist (optDiscountedValue c T (β k)) T S) atTop
      (𝓝 (kernelFunDist h₁ T S)) := by
    simp_rw [hkd_eq]
    exact tendsto_kernelFunDist_of_tendstoUniformly hshift_meas hshift_bdd
      htrip₁.h_meas htrip₁.h_bdd hh₁_unif
  have hdiff_lim : Tendsto (fun k ↦ |(1 - β k) * optDiscountedValue c T (β k) z -
      (1 - β k) * optDiscountedValue cHat S (β k) z|) atTop (𝓝 |g₁ - g₂|) :=
    (hg₁_lim.sub hg₂_lim).abs
  have hrhs_lim : Tendsto (fun k ↦ supNorm (fun p ↦ c p - cHat p) +
        β k * kernelFunDist (optDiscountedValue c T (β k)) T S) atTop
      (𝓝 (supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₁ T S)) := by
    simpa only [one_mul] using (hβ_lim.mul hkd_lim).const_add (supNorm (fun p ↦ c p - cHat p))
  have hbound : ∀ k, |(1 - β k) * optDiscountedValue c T (β k) z -
        (1 - β k) * optDiscountedValue cHat S (β k) z| ≤
      supNorm (fun p ↦ c p - cHat p) +
        β k * kernelFunDist (optDiscountedValue c T (β k)) T S := fun k ↦ by
    have hβ0 : 0 ≤ β k := (hβ_mem k).1.le; have hβ1 : β k < 1 := (hβ_mem k).2
    have h1β : 0 < 1 - β k := sub_pos.2 hβ1
    obtain ⟨-, hb₁, -⟩ := dcoe_basicRegularity hreg₁ hβ0 hβ1
    obtain ⟨-, hb₂, -⟩ := dcoe_basicRegularity hreg₂ hβ0 hβ1
    have hcont := discounted_continuity_basicRegularity hreg₁ hreg₂ hβ0 hβ1
    have hpt := abs_le_supNorm_of_bdd (bdd_sub_of_bdd hb₁ hb₂) z
    calc |(1 - β k) * optDiscountedValue c T (β k) z -
            (1 - β k) * optDiscountedValue cHat S (β k) z|
        = (1 - β k) * |optDiscountedValue c T (β k) z - optDiscountedValue cHat S (β k) z| := by
            rw [← mul_sub, abs_mul, abs_of_pos h1β]
      _ ≤ (1 - β k) * ((1 - β k)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
            (β k / (1 - β k)) * kernelFunDist (optDiscountedValue c T (β k)) T S) :=
            mul_le_mul_of_nonneg_left (hpt.trans hcont) h1β.le
      _ = supNorm (fun p ↦ c p - cHat p) +
            β k * kernelFunDist (optDiscountedValue c T (β k)) T S := by field_simp [h1β.ne']
  have hgap := le_of_tendsto_of_tendsto hdiff_lim hrhs_lim (Eventually.of_forall hbound)
  refine supNorm_le (add_nonneg (supNorm_nonneg _) (kernelFunDist_nonneg h₁ T S)) fun x ↦ ?_
  rw [htrip₁.optAverageValue_eq x, hg₂_eq x]; exact hgap

/-- **Theorem 2.6 (`\label{vanishingproof1}`, full existential form)**: on a compact metric state
space and compact Polish action space, there exist canonical vanishing-discount triplets
`(g₁, h₁, γ₁)` for `(c, T)` and `(g₂, h₂, γ₂)` for `(cHat, S)` satisfying both the
`kernelWassersteinEDist` and `kernelFunDist h₁` average-cost continuity bounds. -/
theorem thrm_vanishing_continuity {X U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {L₁ L₂ : ℝ≥0} (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (heq₁ : EquicontinuousAssump c T L₁) (heq₂ : EquicontinuousAssump cHat S L₂) :
    ∃ (g₁ : ℝ) (h₁ : X → ℝ) (γ₁ : X → U) (g₂ : ℝ) (h₂ : X → ℝ) (γ₂ : X → U),
      IsCanonicalTriplet c T g₁ h₁ γ₁ ∧ Continuous h₁ ∧ LipschitzWith L₁ h₁ ∧
      IsCanonicalTriplet cHat S g₂ h₂ γ₂ ∧ Continuous h₂ ∧ LipschitzWith L₂ h₂ ∧
      supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) + (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₁ T S := by
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨β, g₁, h₁, γ₁, g₂, h₂, γ₂, -, hβ_mem, hβ_lim, htrip₁, hcont₁, hlip₁, -, hg₁_lim,
    hh₁_unif, htrip₂, hcont₂, hlip₂, -, hg₂_lim, -⟩ :=
    exists_common_vanishing_discount_subseq hreg₁ hreg₂ heq₁ heq₂ z
  exact ⟨g₁, h₁, γ₁, g₂, h₂, γ₂, htrip₁, hcont₁, hlip₁, htrip₂, hcont₂, hlip₂,
    vanishing_continuity_wasserstein hreg₁ hreg₂ heq₁ heq₂,
    vanishing_continuity_funDist hreg₁ hreg₂ hβ_mem hβ_lim htrip₁ htrip₂.optAverageValue_eq
      (hg₁_lim z) (hg₂_lim z) hh₁_unif⟩

end VanishingContinuity

/-! ### 2. Vanishing-Discount Average-Cost Robustness (Theorem 2.9) -/

section VanishingRobustness

/-- **Core canonical-triplet comparison bound** (proof of Theorem 2.9, lines 1155–1186):
for any bounded measurable reference MDP `(c, T)` with constant optimal average value `g₁` and any
canonical triplet `(g₂, h₂, γ₂)` of `(cHat, S)` with bounded `cHat`, evaluating `γ₂` on `(c, T)`
incurs performance loss at most `|g₂ - g₁| + ‖c - cHat‖_∞ + d_{h₂}(T, S)`. -/
theorem vanishing_robust_of_canonicalTriplet {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hMDP₁ : BoundedMeasurableMDP c T) (hcHat_bdd : ∃ M : ℝ, ∀ p, |cHat p| ≤ M)
    {g₁ g₂ : ℝ} {h₂ : X → ℝ} {γ₂ : X → U}
    (htrip₂ : IsCanonicalTriplet cHat S g₂ h₂ γ₂)
    (hg₁ : ∀ x, optAverageValue c T x = g₁) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
        optAverageValue c T x) ≤
      |g₂ - g₁| + supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₂ T S := by
  set gu : ℝ := g₁ + |g₂ - g₁| + supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₂ T S
  have hineq : ∀ x, c (x, γ₂ x) + ∫ y, h₂ y ∂(T (x, γ₂ x)) ≤ gu + h₂ x := fun x ↦ by
    have hc_le := abs_le_supNorm_of_bdd (bdd_sub_of_bdd hMDP₁.cost_bdd hcHat_bdd) (x, γ₂ x)
    have hK_le := abs_integral_sub_le_kernelFunDist_of_bdd (T := T) (S := S) htrip₂.h_bdd (x, γ₂ x)
    have hg_le : g₂ - g₁ ≤ |g₂ - g₁| := le_abs_self _
    linarith [htrip₂.attain x, (abs_le.1 hc_le).2, (abs_le.1 hK_le).2]
  have hcomp := averageValue_le_of_bellman_ineq T hMDP₁.cost_measurable hMDP₁.cost_bdd
    htrip₂.h_meas htrip₂.h_bdd htrip₂.γ_meas hineq
  have hopt_le : ∀ x, optAverageValue c T x ≤
      averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x := fun x ↦
    optAverageValue_le T _ x hMDP₁.cost_nonneg
      (let ⟨M, hM⟩ := hMDP₁.cost_bdd; ⟨M, fun p ↦ (le_abs_self _).trans (hM p)⟩)
  refine supNorm_le (add_nonneg (add_nonneg (abs_nonneg _) (supNorm_nonneg _))
    (kernelFunDist_nonneg h₂ T S)) fun x ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.2 (hopt_le x)), hg₁ x]; linarith [hcomp x]

/-- **Two-constant vanishing-discount average-cost robustness**: under `BasicRegularity` and
`EquicontinuousAssump` with constants `L₁` and `L₂` on a compact metric state space, any canonical
triplet `(g₂, h₂, γ₂)` of `(cHat, S)` with `L₂`-Lipschitz `h₂` satisfies
`‖J_∞(c, T, γ₂) - J_∞^*(c, T)‖_∞ ≤ 2‖c - cHat‖_∞ + (L₁ + L₂) d_{W_1}(T, S)`. -/
theorem vanishing_robust_two_const {X U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {L₁ L₂ : ℝ≥0} (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (heq₁ : EquicontinuousAssump c T L₁) (heq₂ : EquicontinuousAssump cHat S L₂)
    {g₂ : ℝ} {h₂ : X → ℝ} {γ₂ : X → U}
    (htrip₂ : IsCanonicalTriplet cHat S g₂ h₂ γ₂) (hLip₂ : LipschitzWith L₂ h₂) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
        optAverageValue c T x) ≤
      2 * supNorm (fun p ↦ c p - cHat p) +
        ((L₁ : ℝ) + (L₂ : ℝ)) * (kernelWassersteinEDist T S).toReal := by
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨_, g₁, _, _, -, -, -, htrip₁, -⟩ := thrm_vanish_main hreg₁ heq₁ z
  have hcont := vanishing_continuity_wasserstein hreg₁ hreg₂ heq₁ heq₂
  have hgap : |g₂ - g₁| ≤ supNorm (fun p ↦ c p - cHat p) +
      (L₁ : ℝ) * (kernelWassersteinEDist T S).toReal := by
    have hbdd : BddAbove (Set.range fun x ↦ |optAverageValue c T x - optAverageValue cHat S x|) :=
      ⟨|g₁ - g₂|, forall_mem_range.2 fun x ↦ by
        rw [htrip₁.optAverageValue_eq x, htrip₂.optAverageValue_eq x]⟩
    have hpt := abs_le_supNorm hbdd z
    rw [htrip₁.optAverageValue_eq z, htrip₂.optAverageValue_eq z, abs_sub_comm] at hpt
    exact hpt.trans hcont
  have hK₂ : kernelFunDist h₂ T S ≤ (L₂ : ℝ) * (kernelWassersteinEDist T S).toReal :=
    kernelFunDist_le_mul_wassersteinEDist_toReal hLip₂
      (fun _ ↦ integrable_of_bdd_meas htrip₂.h_meas htrip₂.h_bdd)
      (fun _ ↦ integrable_of_bdd_meas htrip₂.h_meas htrip₂.h_bdd)
      (kernelWassersteinEDist_ne_top_of_compactSpace T S)
  have hbase := vanishing_robust_of_canonicalTriplet
    hreg₁.toBoundedMeasurableMDP hreg₂.cost_bdd htrip₂ htrip₁.optAverageValue_eq
  linarith

/-- **Test-function vanishing-discount average-cost robustness**: along any common
vanishing-discount sequence `β k → 1` yielding canonical triplets `(g₁, h₁, γ₁)` and
`(g₂, h₂, γ₂)`, evaluating `γ₂` on `(c, T)` satisfies
`‖J_∞(c, T, γ₂) - J_∞^*(c, T)‖_∞ ≤ 2‖c - cHat‖_∞ + (d_{h₁}(T, S) + d_{h₂}(T, S))`. -/
theorem vanishing_robust_funDist {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    {β : ℕ → ℝ} (hβ_mem : ∀ k, 0 < β k ∧ β k < 1) (hβ_lim : Tendsto β atTop (𝓝 1))
    {z : X} {g₁ : ℝ} {h₁ : X → ℝ} {γ₁ : X → U} {g₂ : ℝ} {h₂ : X → ℝ} {γ₂ : X → U}
    (htrip₁ : IsCanonicalTriplet c T g₁ h₁ γ₁) (htrip₂ : IsCanonicalTriplet cHat S g₂ h₂ γ₂)
    (hg₁_lim : Tendsto (fun k ↦ (1 - β k) * optDiscountedValue c T (β k) z) atTop (𝓝 g₁))
    (hg₂_lim : Tendsto (fun k ↦ (1 - β k) * optDiscountedValue cHat S (β k) z) atTop (𝓝 g₂))
    (hh₁_unif : TendstoUniformly (fun k ↦ shiftedDiscountedValue c T (β k) z) h₁ atTop) :
    supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
        optAverageValue c T x) ≤
      2 * supNorm (fun p ↦ c p - cHat p) + (kernelFunDist h₁ T S + kernelFunDist h₂ T S) := by
  have hcont := vanishing_continuity_funDist hreg₁ hreg₂ hβ_mem hβ_lim htrip₁
    htrip₂.optAverageValue_eq hg₁_lim hg₂_lim hh₁_unif
  have hgap : |g₂ - g₁| ≤ supNorm (fun p ↦ c p - cHat p) + kernelFunDist h₁ T S := by
    have hbdd : BddAbove (Set.range fun x ↦ |optAverageValue c T x - optAverageValue cHat S x|) :=
      ⟨|g₁ - g₂|, forall_mem_range.2 fun x ↦ by
        rw [htrip₁.optAverageValue_eq x, htrip₂.optAverageValue_eq x]⟩
    have hpt := abs_le_supNorm hbdd z
    rw [htrip₁.optAverageValue_eq z, htrip₂.optAverageValue_eq z, abs_sub_comm] at hpt
    exact hpt.trans hcont
  have hbase := vanishing_robust_of_canonicalTriplet
    hreg₁.toBoundedMeasurableMDP hreg₂.cost_bdd htrip₂ htrip₁.optAverageValue_eq
  linarith

/-- **Theorem 2.9**: under `BasicRegularity` and `EquicontinuousAssump`
with a common Lipschitz constant `L` on a compact metric state space and compact Polish action
space, there exist canonical vanishing-discount triplets `(g₁, h₁, γ₁)` and `(g₂, h₂, γ₂)`
satisfying both the Wasserstein-1 and test-function robustness bounds. -/
theorem thrm_vanishing_robust {X U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {L : ℝ≥0} (hreg₁ : BasicRegularity c T) (hreg₂ : BasicRegularity cHat S)
    (heq₁ : EquicontinuousAssump c T L) (heq₂ : EquicontinuousAssump cHat S L) :
    ∃ (g₁ : ℝ) (h₁ : X → ℝ) (γ₁ : X → U) (g₂ : ℝ) (h₂ : X → ℝ) (γ₂ : X → U)
      (_ : IsCanonicalTriplet c T g₁ h₁ γ₁) (htrip₂ : IsCanonicalTriplet cHat S g₂ h₂ γ₂),
      Continuous h₁ ∧ LipschitzWith L h₁ ∧ Continuous h₂ ∧ LipschitzWith L h₂ ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
          optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) +
          2 * (L : ℝ) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
          optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) + (kernelFunDist h₁ T S + kernelFunDist h₂ T S) := by
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨β, g₁, h₁, γ₁, g₂, h₂, γ₂, -, hβ_mem, hβ_lim, htrip₁, hcont₁, hlip₁, -, hg₁_lim,
    hh₁_unif, htrip₂, hcont₂, hlip₂, -, hg₂_lim, -⟩ :=
    exists_common_vanishing_discount_subseq hreg₁ hreg₂ heq₁ heq₂ z
  have hw := vanishing_robust_two_const hreg₁ hreg₂ heq₁ heq₂ htrip₂ hlip₂
  refine ⟨g₁, h₁, γ₁, g₂, h₂, γ₂, htrip₁, htrip₂, hcont₁, hlip₁, hcont₂, hlip₂, ?_,
    vanishing_robust_funDist hreg₁ hreg₂ hβ_mem hβ_lim htrip₁ htrip₂ (hg₁_lim z) (hg₂_lim z)
      hh₁_unif⟩
  linarith

end VanishingRobustness

/-! ### 3. Wasserstein-Regular Corollaries (Corollaries 2.1, 2.2, 2.3) -/

section WassersteinRegularCorollaries

private lemma discounted_bounds_of_funDist {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {β : ℝ} {Lc LT : ℝ≥0} (hW₁ : WassersteinRegular c T β Lc LT)
    (hfin : kernelWassersteinEDist T S ≠ ∞) {γHat : X → U} (hγHat : Measurable γHat)
    (hcont : supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
      (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) * kernelFunDist (optDiscountedValue c T β) T S)
    (hrob : supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
      (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
        (2 * β / (1 - β) ^ 2) * kernelFunDist (optDiscountedValue c T β) T S) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
        (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
          (β * (Lc : ℝ) / ((1 - β) * (1 - β * (LT : ℝ)))) *
            (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
          optDiscountedValue c T β x) ≤
        (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β * (Lc : ℝ) / ((1 - β) ^ 2 * (1 - β * (LT : ℝ)))) *
            (kernelWassersteinEDist T S).toReal := by
  have hβ0 : 0 ≤ β := hW₁.beta_pos.le
  have h1β : 0 < 1 - β := sub_pos.2 hW₁.beta_lt_one
  have h1βL : 0 < 1 - β * (LT : ℝ) := sub_pos.2 hW₁.beta_mul_LT_lt_one
  obtain ⟨hc₁, hb₁, -⟩ := dcoe_basicRegularity hW₁.toBasicRegularity hβ0 hW₁.beta_lt_one
  have hkr : kernelFunDist (optDiscountedValue c T β) T S ≤
      ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (kernelWassersteinEDist T S).toReal :=
    kernelFunDist_le_mul_wassersteinEDist_toReal (lipschitzWith_optDiscountedValue hW₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁) hfin
  refine ⟨(hcont.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hkr (div_nonneg hβ0 h1β.le)) _)).trans_eq ?_,
    (hrob.trans (add_le_add_right (mul_le_mul_of_nonneg_left hkr
      (div_nonneg (mul_nonneg (by norm_num) hβ0) (sq_nonneg _))) _)).trans_eq ?_⟩
  · field_simp [h1β.ne', h1βL.ne']
  · field_simp [h1β.ne', h1βL.ne']

/-- **Corollary 2.1 (`\label{upperbound3cor}`, claims 1 and 2)**: discounted-cost continuity and
robustness bounds when the reference MDP satisfies `WassersteinRegular` and the approximate MDP
satisfies `BasicRegularity`. -/
theorem cor_discounted_wasserstein_regular {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {β : ℝ} {Lc LT : ℝ≥0} (hW₁ : WassersteinRegular c T β Lc LT)
    (hreg₂ : BasicRegularity cHat S) (hfin : kernelWassersteinEDist T S ≠ ∞)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
        (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
          (β * (Lc : ℝ) / ((1 - β) * (1 - β * (LT : ℝ)))) *
            (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
          optDiscountedValue c T β x) ≤
        (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β * (Lc : ℝ) / ((1 - β) ^ 2 * (1 - β * (LT : ℝ)))) *
            (kernelWassersteinEDist T S).toReal :=
  discounted_bounds_of_funDist hW₁ hfin hγHat
    (discounted_continuity_basicRegularity hW₁.toBasicRegularity hreg₂
      hW₁.beta_pos.le hW₁.beta_lt_one)
    (thrm_discounted_robust hW₁.toBasicRegularity hreg₂
      hW₁.beta_pos.le hW₁.beta_lt_one hγHat hopt).1

/-- **Mixed finite-action Corollary 2.1**: discounted-cost continuity and robustness bounds when
the reference MDP satisfies `WassersteinRegular` and the finite-action approximate MDP only
satisfies `BoundedMeasurableMDP` (e.g. piecewise-constant quantized models). -/
theorem cor_discounted_wasserstein_regular_fintype {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Finite U] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {β : ℝ} {Lc LT : ℝ≥0} (hW₁ : WassersteinRegular c T β Lc LT)
    (hMDP₂ : BoundedMeasurableMDP cHat S) (hfin : kernelWassersteinEDist T S ≠ ∞)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ optDiscountedValue c T β x - optDiscountedValue cHat S β x) ≤
        (1 - β)⁻¹ * supNorm (fun p ↦ c p - cHat p) +
          (β * (Lc : ℝ) / ((1 - β) * (1 - β * (LT : ℝ)))) *
            (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
          optDiscountedValue c T β x) ≤
        (2 / (1 - β) ^ 2) * supNorm (fun p ↦ c p - cHat p) +
          (2 * β * (Lc : ℝ) / ((1 - β) ^ 2 * (1 - β * (LT : ℝ)))) *
            (kernelWassersteinEDist T S).toReal :=
  discounted_bounds_of_funDist hW₁ hfin hγHat
    (discounted_continuity_mixed hW₁.toBasicRegularity hMDP₂ hW₁.beta_pos.le hW₁.beta_lt_one)
    (discounted_robust_mixed hW₁.toBasicRegularity hMDP₂
      hW₁.beta_pos.le hW₁.beta_lt_one hγHat hopt).1

/-- **Corollary 2.1 (`\label{upperbound3cor}`, claim 3)**: improved `(1 - β)⁻¹`-scaled robustness
bound when both the reference and approximate MDPs satisfy `WassersteinRegular`. -/
theorem cor_discounted_both_wasserstein_regular {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {β : ℝ} {Lc LT LcHat LS : ℝ≥0} (hW₁ : WassersteinRegular c T β Lc LT)
    (hW₂ : WassersteinRegular cHat S β LcHat LS) (hfin : kernelWassersteinEDist T S ≠ ∞)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hopt : ∀ x, discountedValue cHat S β (stationaryPolicy γHat hγHat) x =
      optDiscountedValue cHat S β x) :
    supNorm (fun x ↦ discountedValue c T β (stationaryPolicy γHat hγHat) x -
        optDiscountedValue c T β x) ≤
      (2 / (1 - β)) * supNorm (fun p ↦ c p - cHat p) +
        (β / (1 - β)) *
          ((Lc : ℝ) / (1 - β * (LT : ℝ)) + (LcHat : ℝ) / (1 - β * (LS : ℝ))) *
          (kernelWassersteinEDist T S).toReal := by
  have hβ0 : 0 ≤ β := hW₁.beta_pos.le; have h1β : 0 < 1 - β := sub_pos.2 hW₁.beta_lt_one
  obtain ⟨hc₁, hb₁, -⟩ := dcoe_basicRegularity hW₁.toBasicRegularity hβ0 hW₁.beta_lt_one
  obtain ⟨hc₂, hb₂, -⟩ := dcoe_basicRegularity hW₂.toBasicRegularity hβ0 hW₁.beta_lt_one
  have hkr₁ : kernelFunDist (optDiscountedValue c T β) T S ≤
      ((Lc : ℝ) / (1 - β * (LT : ℝ))) * (kernelWassersteinEDist T S).toReal :=
    kernelFunDist_le_mul_wassersteinEDist_toReal (lipschitzWith_optDiscountedValue hW₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁) hfin
  have hkr₂ : kernelFunDist (optDiscountedValue cHat S β) T S ≤
      ((LcHat : ℝ) / (1 - β * (LS : ℝ))) * (kernelWassersteinEDist T S).toReal :=
    kernelFunDist_le_mul_wassersteinEDist_toReal (lipschitzWith_optDiscountedValue hW₂)
      (fun _ ↦ integrable_of_bdd_meas hc₂.measurable hb₂)
      (fun _ ↦ integrable_of_bdd_meas hc₂.measurable hb₂) hfin
  have hrob := (thrm_discounted_robust hW₁.toBasicRegularity hW₂.toBasicRegularity
    hβ0 hW₁.beta_lt_one hγHat hopt).2.1
  exact (hrob.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add hkr₁ hkr₂) (div_nonneg hβ0 h1β.le)) _)).trans_eq
    (by ring)

private lemma minorized_average_bounds_of_funDist {X U : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] {c cHat : X × U → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] {ρ τ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW₁ : AverageWassersteinRegular c T Lc LT) (hmin₁ : Minorization T ρ ε)
    (hmin₂ : Minorization S τ ε) (hfin_TS : kernelWassersteinEDist T S ≠ ∞)
    (hfin_ρτ : TauCeti.wassersteinEDist 1 ρ τ ≠ ∞) {γHat : X → U} (hγHat : Measurable γHat)
    (hcont : supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S)
    (hrob : supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
        optAverageValue c T x) ≤
      (2 / ε) * (supNorm (fun p ↦ c p - cHat p) + kernelFunDist (minorRelValue c T ρ ε) T S) +
        2 * minorMeasureDelta c T ρ τ ε) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
          optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal) +
          (2 * (Lc : ℝ) / (1 - (LT : ℝ))) * (TauCeti.wassersteinEDist 1 ρ τ).toReal := by
  have : IsProbabilityMeasure ρ := hmin₁.rho_prob
  have : IsProbabilityMeasure τ := hmin₂.rho_prob
  have hLip := lipschitzWith_minorRelValue hAW₁ hmin₁
  obtain ⟨hc₁, hb₁, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hAW₁.toBasicRegularity hmin₁
  have hkr : kernelFunDist (minorRelValue c T ρ ε) T S ≤
      ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal :=
    kernelFunDist_le_mul_wassersteinEDist_toReal hLip
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁)
      (fun _ ↦ integrable_of_bdd_meas hc₁.measurable hb₁) hfin_TS
  have hΔ : minorMeasureDelta c T ρ τ ε ≤
      ((Lc : ℝ) / (1 - (LT : ℝ))) * (TauCeti.wassersteinEDist 1 ρ τ).toReal :=
    minorMeasureDelta_le_mul_wassersteinEDist hLip hc₁.measurable hb₁ hfin_ρτ
  refine ⟨hcont.trans (add_le_add_right hkr _), (hrob.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_right hkr _) (div_nonneg (by norm_num) hmin₁.eps_pos.le))
    (mul_le_mul_of_nonneg_left hΔ (by norm_num)))).trans_eq (by ring)⟩

/-- **Corollary 2.2**: minorized average-cost continuity and
robustness bounds when the reference MDP satisfies `AverageWassersteinRegular` and the approximate
MDP satisfies `BasicRegularity`. -/
theorem cor_average_cost_final {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW₁ : AverageWassersteinRegular c T Lc LT) (hreg₂ : BasicRegularity cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    (hfin_TS : kernelWassersteinEDist T S ≠ ∞) (hfin_ρτ : TauCeti.wassersteinEDist 1 ρ τ ≠ ∞)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hγHat_acoe : ∀ x,
      ε * ∫ y, minorRelValue cHat S τ ε y ∂τ + minorRelValue cHat S τ ε x =
        cHat (x, γHat x) + ∫ y, minorRelValue cHat S τ ε y ∂(S (x, γHat x))) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
          optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal) +
          (2 * (Lc : ℝ) / (1 - (LT : ℝ))) * (TauCeti.wassersteinEDist 1 ρ τ).toReal :=
  minorized_average_bounds_of_funDist hAW₁ hmin₁ hmin₂ hfin_TS hfin_ρτ hγHat
    (average_continuity_minorized_sharp hAW₁.toBasicRegularity hreg₂ hmin₁ hmin₂)
    (upperbound3acoe_basicRegularity hAW₁.toBasicRegularity hreg₂ hmin₁ hmin₂ hγHat hγHat_acoe).1

/-- **Mixed finite-action Corollary 2.2**: minorized average-cost continuity and robustness bounds
when the reference MDP satisfies `AverageWassersteinRegular` and the finite-action approximate MDP
only satisfies `BoundedMeasurableMDP`. -/
theorem cor_average_cost_final_fintype {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [CompactSpace U] [Finite U] [Nonempty U]
    [MeasurableSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {ρ τ : Measure X} {ε : ℝ} {Lc LT : ℝ≥0}
    (hAW₁ : AverageWassersteinRegular c T Lc LT) (hMDP₂ : BoundedMeasurableMDP cHat S)
    (hmin₁ : Minorization T ρ ε) (hmin₂ : Minorization S τ ε)
    (hfin_TS : kernelWassersteinEDist T S ≠ ∞) (hfin_ρτ : TauCeti.wassersteinEDist 1 ρ τ ≠ ∞)
    {γHat : X → U} (hγHat : Measurable γHat)
    (hγHat_acoe : ∀ x,
      ε * ∫ y, minorRelValue cHat S τ ε y ∂τ + minorRelValue cHat S τ ε x =
        cHat (x, γHat x) + ∫ y, minorRelValue cHat S τ ε y ∂(S (x, γHat x))) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γHat hγHat) x -
          optAverageValue c T x) ≤
        (2 / ε) * (supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal) +
          (2 * (Lc : ℝ) / (1 - (LT : ℝ))) * (TauCeti.wassersteinEDist 1 ρ τ).toReal :=
  minorized_average_bounds_of_funDist hAW₁ hmin₁ hmin₂ hfin_TS hfin_ρτ hγHat
    (average_continuity_minorized_sharp_mixed hAW₁.toBasicRegularity hMDP₂ hmin₁ hmin₂)
    (upperbound3acoe_mixed_fintype hAW₁.toBasicRegularity hMDP₂ hmin₁ hmin₂ hγHat hγHat_acoe).1

/-- **Corollary 2.3 (`\label{drivingnoisecorollary2}`, claim 1)**: vanishing-discount average-cost
continuity when both MDPs satisfy `AverageWassersteinRegular` on a compact metric state space. -/
theorem cor_average_cost_vanishing_continuity {X U : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {Lc LT LcHat LS : ℝ≥0}
    (hAW₁ : AverageWassersteinRegular c T Lc LT)
    (hAW₂ : AverageWassersteinRegular cHat S LcHat LS) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
      supNorm (fun p ↦ c p - cHat p) +
        ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal :=
  vanishing_continuity_wasserstein hAW₁.toBasicRegularity hAW₂.toBasicRegularity
    hAW₁.toEquicontinuousAssump hAW₂.toEquicontinuousAssump

/-- **Corollary 2.3**: vanishing-discount average-cost
continuity and robustness for two `AverageWassersteinRegular` MDPs on a compact metric state space
and compact Polish action space, valid for any canonical triplet `(g₂, h₂, γ₂)` of `(cHat, S)`
whose relative value function `h₂` is `(LcHat / (1 - LS))`-Lipschitz. -/
theorem cor_average_cost_vanishing {X U : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {Lc LT LcHat LS : ℝ≥0}
    (hAW₁ : AverageWassersteinRegular c T Lc LT)
    (hAW₂ : AverageWassersteinRegular cHat S LcHat LS)
    {g₂ : ℝ} {h₂ : X → ℝ} {γ₂ : X → U}
    (htrip₂ : IsCanonicalTriplet cHat S g₂ h₂ γ₂)
    (hLip₂ : LipschitzWith
      (⟨(LcHat : ℝ) / (1 - (LS : ℝ)),
        div_nonneg LcHat.coe_nonneg (sub_pos.2 hAW₂.LT_lt_one).le⟩ : ℝ≥0) h₂) :
    supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
          optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ)) + (LcHat : ℝ) / (1 - (LS : ℝ))) *
            (kernelWassersteinEDist T S).toReal :=
  ⟨cor_average_cost_vanishing_continuity hAW₁ hAW₂,
    vanishing_robust_two_const hAW₁.toBasicRegularity hAW₂.toBasicRegularity
      hAW₁.toEquicontinuousAssump hAW₂.toEquicontinuousAssump htrip₂ hLip₂⟩

/-- **Corollary 2.3 (`\label{drivingnoisecorollary2}`, existential form)**: guarantees the
existence of a canonical triplet `(g₂, h₂, γ₂)` of `(cHat, S)` with `(LcHat / (1 - LS))`-Lipschitz
`h₂` satisfying both bounds of Corollary 2.3. -/
theorem cor_average_cost_vanishing_exists {X U : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c cHat : X × U → ℝ} {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    {Lc LT LcHat LS : ℝ≥0}
    (hAW₁ : AverageWassersteinRegular c T Lc LT)
    (hAW₂ : AverageWassersteinRegular cHat S LcHat LS) :
    ∃ (g₂ : ℝ) (h₂ : X → ℝ) (γ₂ : X → U) (htrip₂ : IsCanonicalTriplet cHat S g₂ h₂ γ₂),
      Continuous h₂ ∧
      LipschitzWith
        (⟨(LcHat : ℝ) / (1 - (LS : ℝ)),
          div_nonneg LcHat.coe_nonneg (sub_pos.2 hAW₂.LT_lt_one).le⟩ : ℝ≥0) h₂ ∧
      supNorm (fun x ↦ optAverageValue c T x - optAverageValue cHat S x) ≤
        supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ))) * (kernelWassersteinEDist T S).toReal ∧
      supNorm (fun x ↦ averageValue c T (stationaryPolicy γ₂ htrip₂.γ_meas) x -
          optAverageValue c T x) ≤
        2 * supNorm (fun p ↦ c p - cHat p) +
          ((Lc : ℝ) / (1 - (LT : ℝ)) + (LcHat : ℝ) / (1 - (LS : ℝ))) *
            (kernelWassersteinEDist T S).toReal := by
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨-, g₂, h₂, γ₂, -, -, -, htrip₂, hcont₂, hlip₂, -⟩ :=
    thrm_vanish_main hAW₂.toBasicRegularity hAW₂.toEquicontinuousAssump z
  have hres := cor_average_cost_vanishing hAW₁ hAW₂ htrip₂ hlip₂
  exact ⟨g₂, h₂, γ₂, htrip₂, hcont₂, hlip₂, hres.1, hres.2⟩

end WassersteinRegularCorollaries

/-! ### 4. Section 3.1 Quantization Corollaries (Corollaries 3.1 and 3.2) -/

section QuantizationCorollaries

/-- **Corollary 3.1 (DCOE-solution form, Theorem 6 of Kara–Saldi–Yüksel)**: under
`WassersteinRegular c T β Lc LT`, any stationary policy `γ_fin : Fin M → U` solving the finite
discounted Bellman optimality equation on `(quantizedCost P π c, quantizedKernel P π T)`, when
extended piecewisely to `X`, incurs discounted performance loss at most
`(2 * Lc / ((1 - β)^2 * (1 - β * LT))) * P.quantizationError`. -/
theorem cor_quantized_discounted_of_dcoe {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [Finite U] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} {Lc LT : ℝ≥0}
    (hW : WassersteinRegular c T β Lc LT) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (hπ : ∀ i, 0 < π (P.bins i)) {v_fin : Fin M → ℝ} {γ_fin : Fin M → U}
    (hle_fin : ∀ (i : Fin M) (u : U),
      v_fin i ≤ quantizedCost P π c (i, u) + β * ∫ j, v_fin j ∂(quantizedKernel P π T (i, u)))
    (heq_fin : ∀ i : Fin M,
      v_fin i = quantizedCost P π c (i, γ_fin i) +
        β * ∫ j, v_fin j ∂(quantizedKernel P π T (i, γ_fin i))) :
    supNorm (fun x ↦ discountedValue c T β
        (stationaryPolicy (extIPolicy P γ_fin) (measurable_extIPolicy P γ_fin)) x -
      optDiscountedValue c T β x) ≤
      (2 * (Lc : ℝ) / ((1 - β) ^ 2 * (1 - β * (LT : ℝ)))) * P.quantizationError := by
  have : IsMarkovKernel (extIKernel P π T) := isMarkovKernel_extIKernel P T hπ
  have hMDP_ext := hW.toBasicRegularity.toBoundedMeasurableMDP.extI P hπ
  obtain ⟨B, hB⟩ := (Set.finite_range fun i : Fin M ↦ |v_fin i|).bddAbove
  have hv_meas : Measurable (v_fin ∘ P.binIndex) :=
    (measurable_of_finite v_fin).comp P.measurable_binIndex
  have hv_bdd : ∃ B' : ℝ, ∀ x : X, |(v_fin ∘ P.binIndex) x| ≤ B' :=
    ⟨B, fun x ↦ hB ⟨P.binIndex x, rfl⟩⟩
  have hle : ∀ x u, (v_fin ∘ P.binIndex) x ≤
      extICost P (quantizedCost P π c) (x, u) +
        β * ∫ y, (v_fin ∘ P.binIndex) y ∂(extIKernel P π T (x, u)) := fun x u ↦ by
    dsimp only [Function.comp_apply]
    rw [extICost_apply, integral_comp_binIndex_extIKernel]; exact hle_fin (P.binIndex x) u
  have heq : ∀ x, (v_fin ∘ P.binIndex) x =
      extICost P (quantizedCost P π c) (x, extIPolicy P γ_fin x) +
        β * ∫ y, (v_fin ∘ P.binIndex) y ∂(extIKernel P π T (x, extIPolicy P γ_fin x)) := fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [extICost_apply, extIPolicy_apply, integral_comp_binIndex_extIKernel]
    exact heq_fin (P.binIndex x)
  obtain ⟨hstat_eq, hopt_eq⟩ := optDiscountedValue_eq_of_bellman_eq (extIKernel P π T)
    hW.beta_pos.le hW.beta_lt_one hMDP_ext.cost_measurable hMDP_ext.cost_bdd
    hv_meas hv_bdd (measurable_extIPolicy P γ_fin) hle heq
  obtain ⟨hc_err, hT_err⟩ := lemma_piecewise_constant_extension_error P
    hW.cost_lipschitz_x hW.cost_bdd hW.kernel_lipschitz_x hbdd hπ
  have hfin : kernelWassersteinEDist T (extIKernel P π T) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hT_err
  have hT_real : (kernelWassersteinEDist T (extIKernel P π T)).toReal ≤
      (LT : ℝ) * P.quantizationError := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hT_err
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal P.quantizationError_nonneg] at h1
  have hrob := (cor_discounted_wasserstein_regular_fintype hW hMDP_ext hfin
    (measurable_extIPolicy P γ_fin) fun x ↦ (hstat_eq x).trans (hopt_eq x).symm).2
  have h1β : 0 < 1 - β := sub_pos.2 hW.beta_lt_one
  have h1βL : 0 < 1 - β * (LT : ℝ) := sub_pos.2 hW.beta_mul_LT_lt_one
  refine (hrob.trans (add_le_add
    (mul_le_mul_of_nonneg_left hc_err (div_nonneg (by norm_num) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hT_real
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW.beta_pos.le) Lc.coe_nonneg)
        (mul_nonneg (sq_nonneg _) h1βL.le))))).trans_eq ?_
  field_simp [h1β.ne', h1βL.ne']; ring

/-- **Corollary 3.1 (Theorem 6 of Kara–Saldi–Yüksel)**: under `WassersteinRegular c T β Lc LT`,
for any stationary policy `γ_fin : Fin M → U` optimal for the finite discounted MDP
`(quantizedCost P π c, quantizedKernel P π T)`, its piecewise-constant extension incurs discounted
performance loss at most `(2 * Lc / ((1 - β)^2 * (1 - β * LT))) * P.quantizationError`. -/
theorem cor_quantized_discounted {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [Finite U] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {β : ℝ} {Lc LT : ℝ≥0}
    (hW : WassersteinRegular c T β Lc LT) (hbdd : ∀ i, Bornology.IsBounded (P.bins i))
    (hπ : ∀ i, 0 < π (P.bins i)) [IsMarkovKernel (quantizedKernel P π T)]
    {γ_fin : Fin M → U}
    (hopt : ∀ i : Fin M,
      discountedValue (quantizedCost P π c) (quantizedKernel P π T) β
          (stationaryPolicy γ_fin (measurable_of_finite γ_fin)) i =
        optDiscountedValue (quantizedCost P π c) (quantizedKernel P π T) β i) :
    supNorm (fun x ↦ discountedValue c T β
        (stationaryPolicy (extIPolicy P γ_fin) (measurable_extIPolicy P γ_fin)) x -
      optDiscountedValue c T β x) ≤
      (2 * (Lc : ℝ) / ((1 - β) ^ 2 * (1 - β * (LT : ℝ)))) * P.quantizationError := by
  have hMDP_fin := hW.toBasicRegularity.toBoundedMeasurableMDP.quantized P hπ
  obtain ⟨-, hv_bdd, hv_fix, -⟩ :=
    dcoe_boundedMeasurable_fintype hMDP_fin hW.beta_pos.le hW.beta_lt_one
  set v_fin := optDiscountedValue (quantizedCost P π c) (quantizedKernel P π T) β
  refine cor_quantized_discounted_of_dcoe P hW hbdd hπ (v_fin := v_fin) (fun i u ↦ ?_) (fun i ↦ ?_)
  · rw [hv_fix i, bellmanOp_apply]
    exact ciInf_le (bddBelow_bellman_range hW.beta_pos.le hMDP_fin.cost_bdd
      (measurable_of_finite v_fin) hv_bdd i) u
  · have hfun : discountedValue (quantizedCost P π c) (quantizedKernel P π T) β
        (stationaryPolicy γ_fin (measurable_of_finite γ_fin)) = v_fin := funext hopt
    simpa only [hfun] using discountedValue_stationary_bellman
      (quantizedCost P π c) (quantizedKernel P π T) hW.beta_pos.le hW.beta_lt_one
      (measurable_of_finite γ_fin) i hMDP_fin.cost_measurable hMDP_fin.cost_bdd

/-- **Minorization preservation for the quantized kernel**: if `T` satisfies `Minorization T ρ ε`,
then `quantizedKernel P π T` satisfies `Minorization (quantizedKernel P π T) (ρ.map P.binIndex) ε`.
-/
theorem Minorization.quantizedKernel {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε : ℝ} (h : Minorization T ρ ε)
    (hπ : ∀ i, 0 < π (P.bins i)) :
    Minorization (Papers.arxiv_2410_14116.quantizedKernel P π T) (ρ.map P.binIndex) ε where
  rho_prob := (Measure.isProbabilityMeasure_map_iff P.measurable_binIndex.aemeasurable).2 h.rho_prob
  eps_pos := h.eps_pos
  minorize i u A hA := by
    have hmap := map_binIndex_extIKernel P π T (P.reps i) u
    rw [P.binIndex_reps i] at hmap
    rw [← hmap, Measure.map_apply P.measurable_binIndex hA,
      Measure.map_apply P.measurable_binIndex hA]
    exact (h.extIKernel P hπ).minorize (P.reps i) u (P.binIndex ⁻¹' A) (P.measurable_binIndex hA)

/-- **Corollary 3.2 (sharp `(2 / ε)` form)**: under `AverageWassersteinRegular c T Lc LT` and
`Minorization T ρ ε`, any finite-state ACOE solution `(g_fin, h_fin, γ_fin)` for
`(quantizedCost P π c, quantizedKernel P π T)` lifts via `extIPolicy` to a policy on `(c, T)` with
average-cost performance loss at most `(2 / ε) * (Lc / (1 - LT)) * P.quantizationError`. -/
theorem cor_quantized_average_sharp {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [TopologicalSpace U] [CompactSpace U] [Finite U] [Nonempty U]
    [MeasurableSpace U] [OpensMeasurableSpace (X × U)]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    {Lc LT : ℝ≥0} (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    {g_fin : ℝ} {h_fin : Fin M → ℝ} {γ_fin : Fin M → U}
    (hle_fin : ∀ (i : Fin M) (u : U),
      g_fin + h_fin i ≤ quantizedCost P π c (i, u) + ∫ j, h_fin j ∂(quantizedKernel P π T (i, u)))
    (heq_fin : ∀ i : Fin M,
      g_fin + h_fin i = quantizedCost P π c (i, γ_fin i) +
        ∫ j, h_fin j ∂(quantizedKernel P π T (i, γ_fin i))) :
    supNorm (fun x ↦ averageValue c T
        (stationaryPolicy (extIPolicy P γ_fin) (measurable_extIPolicy P γ_fin)) x -
      optAverageValue c T x) ≤
      (2 / ε) * ((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  have : IsMarkovKernel (extIKernel P π T) := isMarkovKernel_extIKernel P T hπ
  have hMDP_ext := hAW.toBasicRegularity.toBoundedMeasurableMDP.extI P hπ
  have hmin_ext := hmin.extIKernel P hπ
  obtain ⟨B, hB⟩ := (Set.finite_range fun i : Fin M ↦ |h_fin i|).bddAbove
  have hh_meas : Measurable (h_fin ∘ P.binIndex) :=
    (measurable_of_finite h_fin).comp P.measurable_binIndex
  have hh_bdd : ∃ B' : ℝ, ∀ x : X, |(h_fin ∘ P.binIndex) x| ≤ B' :=
    ⟨B, fun x ↦ hB ⟨P.binIndex x, rfl⟩⟩
  obtain ⟨hm_ext, hb_ext, -, -, hacoe_ext, -, γ_ext, _, hγ_ext_att, -⟩ :=
    minoracoe_boundedMeasurable_fintype hMDP_ext hmin_ext
  set cExt := extICost P (quantizedCost P π c); set TExt := extIKernel P π T
  set hExt := minorRelValue cExt TExt ρ ε; set gExt := ε * ∫ y, hExt y ∂ρ
  have hle_ext : ∀ x u, gExt + hExt x ≤ cExt (x, u) + ∫ y, hExt y ∂(TExt (x, u)) := fun x u ↦ by
    rw [hacoe_ext x]
    simpa only [one_mul] using ciInf_le
      (bddBelow_bellman_range zero_le_one hMDP_ext.cost_bdd hm_ext hb_ext x) u
  have hle_lift : ∀ x u, g_fin + (h_fin ∘ P.binIndex) x ≤
      cExt (x, u) + ∫ y, (h_fin ∘ P.binIndex) y ∂(TExt (x, u)) := fun x u ↦ by
    dsimp only [Function.comp_apply, cExt, TExt]
    rw [extICost_apply, integral_comp_binIndex_extIKernel]; exact hle_fin (P.binIndex x) u
  have hatt_lift : ∀ x, g_fin + (h_fin ∘ P.binIndex) x =
      cExt (x, extIPolicy P γ_fin x) +
        ∫ y, (h_fin ∘ P.binIndex) y ∂(TExt (x, extIPolicy P γ_fin x)) := fun x ↦ by
    dsimp only [Function.comp_apply, cExt, TExt]
    rw [extICost_apply, extIPolicy_apply, integral_comp_binIndex_extIKernel]
    exact heq_fin (P.binIndex x)
  obtain ⟨hg_eq, hdiff_const⟩ := acoe_sub_const_of_minorization hmin_ext hm_ext hb_ext
    hh_meas hh_bdd hle_ext hle_lift (fun x ↦ ⟨γ_ext x, hγ_ext_att x⟩)
    (fun x ↦ ⟨extIPolicy P γ_fin x, hatt_lift x⟩)
  set C : ℝ := ∫ y, (hExt y - (h_fin ∘ P.binIndex) y) ∂ρ
  have hγ_acoe : ∀ x, gExt + hExt x =
      cExt (x, extIPolicy P γ_fin x) + ∫ y, hExt y ∂(TExt (x, extIPolicy P γ_fin x)) := fun x ↦ by
    have hfun : hExt = fun y ↦ (h_fin ∘ P.binIndex) y + C :=
      funext fun y ↦ by linarith [hdiff_const y]
    have hint : ∫ y, hExt y ∂(TExt (x, extIPolicy P γ_fin x)) =
        ∫ y, (h_fin ∘ P.binIndex) y ∂(TExt (x, extIPolicy P γ_fin x)) + C := by
      conv_lhs => rw [hfun]
      rw [integral_add (integrable_of_bdd_meas hh_meas hh_bdd) (integrable_const C)]; simp
    rw [hg_eq, hint]; linarith [hdiff_const x, hatt_lift x]
  obtain ⟨hc_err, hT_err⟩ := lemma_piecewise_constant_extension_error P
    hAW.cost_lipschitz_x hAW.cost_bdd hAW.kernel_lipschitz_x hbdd hπ
  have hfin_TS : kernelWassersteinEDist T TExt ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hT_err
  have hT_real : (kernelWassersteinEDist T TExt).toReal ≤ (LT : ℝ) * P.quantizationError := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hT_err
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal P.quantizationError_nonneg] at h1
  have hWρ : TauCeti.wassersteinEDist 1 ρ ρ = 0 :=
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist 1 ρ
  have hrob := (cor_average_cost_final_fintype hAW hMDP_ext hmin hmin_ext hfin_TS
    (by rw [hWρ]; exact ENNReal.zero_ne_top) (measurable_extIPolicy P γ_fin) hγ_acoe).2
  rw [hWρ, ENNReal.toReal_zero, mul_zero, add_zero] at hrob
  have h1L : 0 < 1 - (LT : ℝ) := sub_pos.2 hAW.LT_lt_one; have hε0 : 0 < ε := hmin.eps_pos
  refine (hrob.trans (mul_le_mul_of_nonneg_left
    (add_le_add hc_err (mul_le_mul_of_nonneg_left hT_real (div_nonneg Lc.coe_nonneg h1L.le)))
    (div_nonneg (by norm_num) hε0.le))).trans_eq ?_
  field_simp [h1L.ne', hε0.ne']; ring

/-- **Corollary 3.2 (Theorem 3.5 of Kara–Yüksel)**: under `AverageWassersteinRegular c T Lc LT`
and `Minorization T ρ ε`, any finite-state ACOE solution `(g_fin, h_fin, γ_fin)` for
`(quantizedCost P π c, quantizedKernel P π T)` lifts via `extIPolicy` to a policy on `(c, T)` with
average-cost performance loss at most `(1 + 2 / ε) * (Lc / (1 - LT)) * P.quantizationError`. -/
theorem cor_quantized_average {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [TopologicalSpace U] [CompactSpace U] [Finite U] [Nonempty U]
    [MeasurableSpace U] [OpensMeasurableSpace (X × U)]
    {M : ℕ} (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    {Lc LT : ℝ≥0} (hAW : AverageWassersteinRegular c T Lc LT) (hmin : Minorization T ρ ε)
    (hbdd : ∀ i, Bornology.IsBounded (P.bins i)) (hπ : ∀ i, 0 < π (P.bins i))
    {g_fin : ℝ} {h_fin : Fin M → ℝ} {γ_fin : Fin M → U}
    (hle_fin : ∀ (i : Fin M) (u : U),
      g_fin + h_fin i ≤ quantizedCost P π c (i, u) + ∫ j, h_fin j ∂(quantizedKernel P π T (i, u)))
    (heq_fin : ∀ i : Fin M,
      g_fin + h_fin i = quantizedCost P π c (i, γ_fin i) +
        ∫ j, h_fin j ∂(quantizedKernel P π T (i, γ_fin i))) :
    supNorm (fun x ↦ averageValue c T
        (stationaryPolicy (extIPolicy P γ_fin) (measurable_extIPolicy P γ_fin)) x -
      optAverageValue c T x) ≤
      (1 + 2 / ε) * ((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError := by
  have hsharp := cor_quantized_average_sharp P hAW hmin hbdd hπ hle_fin heq_fin
  have hnonneg : 0 ≤ ((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError :=
    mul_nonneg (div_nonneg Lc.coe_nonneg (sub_pos.2 hAW.LT_lt_one).le) P.quantizationError_nonneg
  calc supNorm (fun x ↦ averageValue c T
          (stationaryPolicy (extIPolicy P γ_fin) (measurable_extIPolicy P γ_fin)) x -
        optAverageValue c T x)
      ≤ (2 / ε) * (((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError) := by
          simpa only [mul_assoc] using hsharp
    _ ≤ (1 + 2 / ε) * (((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ = (1 + 2 / ε) * ((Lc : ℝ) / (1 - (LT : ℝ))) * P.quantizationError := by ring

end QuantizationCorollaries

/-! ### 5. Section 5 Concluding Remarks: Rudolf–Schweizer (2018) Invariant-Measure Stability -/

section InvariantMeasureStability

/-- On a compact metric space, any Markov kernel that is Lipschitz in the `1`-Wasserstein distance
is weakly continuous: `x ↦ ∫ y, v y ∂(T₀ x)` is continuous for every `v : X →ᵇ ℝ`. -/
theorem continuous_integral_of_wasserstein_lipschitz {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T₀ : Kernel X X} [IsMarkovKernel T₀] {L : ℝ≥0}
    (hT₀ : ∀ x y : X, TauCeti.wassersteinEDist 1 (T₀ x) (T₀ y) ≤ (L : ℝ≥0∞) * edist x y)
    (v : X →ᵇ ℝ) :
    Continuous (fun x : X ↦ ∫ y, v y ∂(T₀ x)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous v.continuous) (ε / 2) (by linarith)
  set M : ℝ := 2 * ‖v‖ / δ + 1
  have hM : 0 < M := by positivity
  have hpw : ∀ a b : X, |v a - v b| ≤ ε / 2 + M * dist a b := fun a b ↦ by
    by_cases hab : dist a b < δ
    · have h1 := hδ_unif hab; rw [Real.dist_eq] at h1
      have h2 : 0 ≤ M * dist a b := mul_nonneg hM.le dist_nonneg; linarith
    · have hle : δ ≤ dist a b := le_of_not_gt hab
      have hnorm : |v a - v b| ≤ 2 * ‖v‖ := by
        have ha : |v a| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm a
        have hb : |v b| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm b
        exact (abs_sub _ _).trans (by linarith)
      have hdiv : 2 * ‖v‖ = (2 * ‖v‖ / δ) * δ := by field_simp [hδ.ne']
      have hnonneg : 0 ≤ 2 * ‖v‖ / δ := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) hδ.le
      have hstep : (2 * ‖v‖ / δ) * δ ≤ M * dist a b :=
        (mul_le_mul_of_nonneg_left hle hnonneg).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) dist_nonneg)
      linarith
  set η : ℝ := ε / (4 * ((L : ℝ) + 1) * M)
  have hL1 : 0 < (L : ℝ) + 1 := by positivity
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  set r : ℝ := ((L : ℝ) + 1) * η
  have hr : 0 < r := mul_pos hL1 hη
  have hMr : M * r = ε / 4 := by dsimp only [r, η]; field_simp [hL1.ne', hM.ne']
  have hW_lt : TauCeti.wassersteinEDist 1 (T₀ y) (T₀ x) < ENNReal.ofReal r := by
    have h1 : (L : ℝ) * dist y x < r := by
      have hle := mul_le_mul_of_nonneg_left hy.le L.coe_nonneg; dsimp only [r]; linarith
    calc TauCeti.wassersteinEDist 1 (T₀ y) (T₀ x)
        ≤ (L : ℝ≥0∞) * edist y x := hT₀ y x
      _ = ENNReal.ofReal ((L : ℝ) * dist y x) := by
          rw [edist_dist, ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).2 h1
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hW_lt
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hfst : ∫ a, v a ∂(T₀ y) = ∫ z, v z.1 ∂π := by
    rw [← hπ.fst_eq]
    exact integral_map measurable_fst.aemeasurable v.continuous.aestronglyMeasurable
  have hsnd : ∫ b, v b ∂(T₀ x) = ∫ z, v z.2 ∂π := by
    rw [← hπ.snd_eq]
    exact integral_map measurable_snd.aemeasurable v.continuous.aestronglyMeasurable
  have hv1 : Integrable (fun z : X × X ↦ v z.1) π :=
    (v.continuous.comp continuous_fst).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv2 : Integrable (fun z : X × X ↦ v z.2) π :=
    (v.continuous.comp continuous_snd).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdist_int : Integrable (fun z : X × X ↦ dist z.1 z.2) π :=
    continuous_dist.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdist_lt : ∫ z : X × X, dist z.1 z.2 ∂π < r := by
    refine (ENNReal.ofReal_lt_ofReal_iff hr).1 ?_
    calc ENNReal.ofReal (∫ z : X × X, dist z.1 z.2 ∂π)
        = ∫⁻ z : X × X, ENNReal.ofReal (dist z.1 z.2) ∂π :=
            ofReal_integral_eq_lintegral_ofReal hdist_int (ae_of_all _ fun _ ↦ dist_nonneg)
      _ = ∫⁻ z : X × X, ‖edist z.1 z.2‖ₑ ∂π := by congr 1; funext z; simp [edist_dist]
      _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := lintegral_eNorm_le_eLpNorm_one
      _ < ENNReal.ofReal r := hπ_lt
  rw [Real.dist_eq, hfst, hsnd, ← integral_sub hv1 hv2]
  calc |∫ z : X × X, (v z.1 - v z.2) ∂π|
      ≤ ∫ z : X × X, |v z.1 - v z.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z : X × X, (ε / 2 + M * dist z.1 z.2) ∂π :=
        integral_mono (hv1.sub hv2).abs ((integrable_const _).add (hdist_int.const_mul M))
          fun z ↦ hpw z.1 z.2
    _ = ε / 2 + M * ∫ z : X × X, dist z.1 z.2 ∂π := by
        rw [integral_add (integrable_const _) (hdist_int.const_mul M), integral_const_mul]; simp
    _ < ε / 2 + M * r := by gcongr
    _ < ε := by linarith [hMr]

private lemma averageWassersteinRegular_controlFree {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T₀ : Kernel X X} [IsMarkovKernel T₀]
    {Lc LT : ℝ≥0} (hT₀ : ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T₀ x) (T₀ y) ≤ (LT : ℝ≥0∞) * edist x y)
    (hLT : (LT : ℝ) < 1) {c : X → ℝ} (hc : LipschitzWith Lc c) {M : ℝ} (hM : ∀ x, |c x| ≤ M) :
    AverageWassersteinRegular (fun p : X × Unit ↦ c p.1 + M)
      (T₀.comap Prod.fst measurable_fst) Lc LT where
  cost_nonneg p := by linarith [(abs_le.1 (hM p.1)).1]
  cost_bdd := ⟨M + |M|, fun p ↦ (abs_add_le (c p.1) M).trans (add_le_add (hM p.1) le_rfl)⟩
  cost_continuous := (hc.continuous.comp continuous_fst).add continuous_const
  kernel_weaklyContinuous v := by
    have hcont : Continuous (fun p : X × Unit ↦ ∫ y, v y ∂(T₀ p.1)) :=
      (continuous_integral_of_wasserstein_lipschitz hT₀ v).comp continuous_fst
    simpa only [Kernel.comap_apply] using hcont
  cost_lipschitz_x _ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hc.dist_le_mul x y
  kernel_lipschitz_x _ x y := by simpa only [Kernel.comap_apply] using hT₀ x y
  LT_lt_one := hLT

private lemma optAverageValue_controlFree_eq_integral {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T₀ : Kernel X X} [IsMarkovKernel T₀]
    {Lc LT : ℝ≥0} (hT₀ : ∀ x y : X,
      TauCeti.wassersteinEDist 1 (T₀ x) (T₀ y) ≤ (LT : ℝ≥0∞) * edist x y)
    (hLT : (LT : ℝ) < 1) {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hinv : ρ.bind T₀ = ρ) {c : X → ℝ} (hc : LipschitzWith Lc c)
    {M : ℝ} (hM : ∀ x, |c x| ≤ M) (x₀ : X) :
    optAverageValue (fun p : X × Unit ↦ c p.1 + M)
        (T₀.comap Prod.fst measurable_fst) x₀ =
      ∫ x, c x ∂ρ + M := by
  have hAW := averageWassersteinRegular_controlFree hT₀ hLT hc hM
  obtain ⟨-, g, h, γ, -, -, -, htrip, -⟩ :=
    thrm_vanish_main hAW.toBasicRegularity hAW.toEquicontinuousAssump x₀
  have hh_int : Integrable h ρ := integrable_of_bdd_meas htrip.h_meas htrip.h_bdd
  have hc_int : Integrable c ρ :=
    hc.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh_bind : Integrable h (ρ.bind T₀) := hinv.symm ▸ hh_int
  have hTh_int : Integrable (fun x ↦ ∫ y, h y ∂(T₀ x)) ρ :=
    Measure.integrable_integral_bind T₀.measurable hh_bind
  have hbind_eq : ∫ x, (∫ y, h y ∂(T₀ x)) ∂ρ = ∫ y, h y ∂ρ := by
    rw [← Measure.integral_bind T₀.measurable.aemeasurable hh_bind, hinv]
  have hpt : (fun x : X ↦ g + h x) = fun x : X ↦ (c x + M) + ∫ y, h y ∂(T₀ x) :=
    funext fun x ↦ by simpa only [Kernel.comap_apply] using htrip.attain x
  have hleft : ∫ x, (g + h x) ∂ρ = g + ∫ y, h y ∂ρ := by
    rw [integral_add (integrable_const g) hh_int, integral_const, probReal_univ, one_smul]
  have hright : ∫ x, (c x + M + ∫ y, h y ∂(T₀ x)) ∂ρ = (∫ x, c x ∂ρ + M) + ∫ y, h y ∂ρ := by
    rw [integral_add (f := fun x ↦ c x + M) (g := fun x ↦ ∫ y, h y ∂(T₀ x))
        (hc_int.add (integrable_const M)) hTh_int,
      integral_add (f := c) (g := fun _ ↦ M) hc_int (integrable_const M),
      integral_const, probReal_univ, one_smul, hbind_eq]
  have hint_eq := congrArg (fun f : X → ℝ ↦ ∫ x, f x ∂ρ) hpt
  rw [hleft, hright] at hint_eq
  rw [htrip.optAverageValue_eq x₀]; linarith

/-- **Section 5 Concluding Remarks (`\label{ivpcontinuity}`, integral bound)**: for two
Wasserstein-1 contractive Markov kernels `T₀, S₀` on a compact metric space with invariant
probability measures `ρ_T, ρ_S`, and any `Lc`-Lipschitz observable `c : X → ℝ`,
`|∫ c dρ_T - ∫ c dρ_S| ≤ (Lc / (1 - LT)) * (⨆ x, W_1(T₀ x, S₀ x)).toReal`. -/
theorem rudolf_schweizer_integral_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T₀ S₀ : Kernel X X} [IsMarkovKernel T₀] [IsMarkovKernel S₀] {LT LS : ℝ≥0}
    (hT₀ : ∀ x y : X, TauCeti.wassersteinEDist 1 (T₀ x) (T₀ y) ≤ (LT : ℝ≥0∞) * edist x y)
    (hLT : (LT : ℝ) < 1)
    (hS₀ : ∀ x y : X, TauCeti.wassersteinEDist 1 (S₀ x) (S₀ y) ≤ (LS : ℝ≥0∞) * edist x y)
    (hLS : (LS : ℝ) < 1)
    {ρ_T ρ_S : Measure X} [IsProbabilityMeasure ρ_T] [IsProbabilityMeasure ρ_S]
    (hinvT : ρ_T.bind T₀ = ρ_T) (hinvS : ρ_S.bind S₀ = ρ_S)
    {Lc : ℝ≥0} {c : X → ℝ} (hc : LipschitzWith Lc c) :
    |∫ x, c x ∂ρ_T - ∫ x, c x ∂ρ_S| ≤
      ((Lc : ℝ) / (1 - (LT : ℝ))) *
        (⨆ x : X, TauCeti.wassersteinEDist 1 (T₀ x) (S₀ x)).toReal := by
  have : Nonempty X := Measure.nonempty_of_neZero ρ_T
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨M, hM'⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuous.continuousOn
  have hM : ∀ x : X, |c x| ≤ M := fun x ↦ by
    simpa only [Real.norm_eq_abs] using hM' x (mem_univ x)
  set T : Kernel (X × Unit) X := T₀.comap Prod.fst measurable_fst
  set S : Kernel (X × Unit) X := S₀.comap Prod.fst measurable_fst
  set cPos : X × Unit → ℝ := fun p ↦ c p.1 + M
  have hcont := cor_average_cost_vanishing_continuity
    (averageWassersteinRegular_controlFree hT₀ hLT hc hM)
    (averageWassersteinRegular_controlFree hS₀ hLS hc hM)
  have hc_zero : supNorm (fun p : X × Unit ↦ cPos p - cPos p) = 0 := by
    simp only [sub_self, supNorm_zero]
  have hW_eq : kernelWassersteinEDist T S =
      ⨆ x : X, TauCeti.wassersteinEDist 1 (T₀ x) (S₀ x) := by
    rw [kernelWassersteinEDist_def]
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun x ↦ ?_)
    · simpa only [T, S, Kernel.comap_apply] using
        le_iSup (fun y : X ↦ TauCeti.wassersteinEDist 1 (T₀ y) (S₀ y)) p.1
    · exact le_iSup (fun p : X × Unit ↦ TauCeti.wassersteinEDist 1 (T p) (S p)) (x, ())
  have hgT : ∀ x, optAverageValue cPos T x = ∫ y, c y ∂ρ_T + M :=
    optAverageValue_controlFree_eq_integral hT₀ hLT hinvT hc hM
  have hgS : ∀ x, optAverageValue cPos S x = ∫ y, c y ∂ρ_S + M :=
    optAverageValue_controlFree_eq_integral hS₀ hLS hinvS hc hM
  have hbdd : BddAbove (Set.range fun x ↦ |optAverageValue cPos T x - optAverageValue cPos S x|) :=
    ⟨|(∫ y, c y ∂ρ_T + M) - (∫ y, c y ∂ρ_S + M)|,
      forall_mem_range.2 fun x ↦ by rw [hgT x, hgS x]⟩
  have hpt := (abs_le_supNorm hbdd x₀).trans hcont
  rw [hgT x₀, hgS x₀, add_sub_add_right_eq_sub, hc_zero, zero_add, hW_eq] at hpt
  exact hpt

/-- **Section 5 Concluding Remarks (`\label{ivpcontinuity}`, Corollary 3.1 of Rudolf–Schweizer
2018)**: for two Wasserstein-1 contractive Markov kernels `T₀, S₀` on a compact metric space with
invariant probability measures `ρ_T, ρ_S`,
`W_1(ρ_T, ρ_S) ≤ (1 - LT)⁻¹ * ⨆ x, W_1(T₀ x, S₀ x)`. -/
theorem rudolf_schweizer_wasserstein_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T₀ S₀ : Kernel X X} [IsMarkovKernel T₀] [IsMarkovKernel S₀] {LT LS : ℝ≥0}
    (hT₀ : ∀ x y : X, TauCeti.wassersteinEDist 1 (T₀ x) (T₀ y) ≤ (LT : ℝ≥0∞) * edist x y)
    (hLT : (LT : ℝ) < 1)
    (hS₀ : ∀ x y : X, TauCeti.wassersteinEDist 1 (S₀ x) (S₀ y) ≤ (LS : ℝ≥0∞) * edist x y)
    (hLS : (LS : ℝ) < 1)
    {ρ_T ρ_S : Measure X} [IsProbabilityMeasure ρ_T] [IsProbabilityMeasure ρ_S]
    (hinvT : ρ_T.bind T₀ = ρ_T) (hinvS : ρ_S.bind S₀ = ρ_S) :
    TauCeti.wassersteinEDist 1 ρ_T ρ_S ≤
      ENNReal.ofReal (1 - (LT : ℝ))⁻¹ *
        ⨆ x : X, TauCeti.wassersteinEDist 1 (T₀ x) (S₀ x) := by
  have h1L : 0 < 1 - (LT : ℝ) := sub_pos.2 hLT
  have hfin : (⨆ x : X, TauCeti.wassersteinEDist 1 (T₀ x) (S₀ x)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun x ↦ wassersteinEDist_le_diam_of_compactSpace (T₀ x) (S₀ x))
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine iSup₂_le fun c hc ↦ ?_
  have hbd := rudolf_schweizer_integral_bound hT₀ hLT hS₀ hLS hinvT hinvS hc
  simp only [NNReal.coe_one, one_div] at hbd
  calc ENNReal.ofReal (∫ x, c x ∂ρ_T - ∫ x, c x ∂ρ_S)
      ≤ ENNReal.ofReal ((1 - (LT : ℝ))⁻¹ *
          (⨆ x : X, TauCeti.wassersteinEDist 1 (T₀ x) (S₀ x)).toReal) :=
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hbd)
    _ = ENNReal.ofReal (1 - (LT : ℝ))⁻¹ * ⨆ x : X, TauCeti.wassersteinEDist 1 (T₀ x) (S₀ x) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 h1L.le), ENNReal.ofReal_toReal hfin]

end InvariantMeasureStability
end Papers.arxiv_2410_14116
