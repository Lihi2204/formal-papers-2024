module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.ProximalSubproblem

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expectation Bounds for the Proximal Subproblem Solver (PSS)

This module formalizes Lemmas 3.2 and 3.3 and Proposition 3.1 of Jiaming Liang, *Variance
Reduction and Low Sample Complexity in Stochastic
Optimization via Proximal Point Method* (`arXiv:2402.08992v3`), together with Tonelli-based
integrability derivations and the decoupled-parameter expected gap bound.

## Main declarations

- `Papers.arxiv_2402_08992.pss_basic_relations`: Expectation inequalities
  `\mathbb{E}[\phi^\lambda(y_i)] \le \mathbb{E}[u_i]` and `\mathbb{E}[\mathcal{L}_i(x)] \le
  \phi(x)`.
- `Papers.arxiv_2402_08992.pss_residual_and_gap_bounds`: Residual variance bound
  `\mathbb{E}[r_i] \le \lambda \sigma^2 / M`, initial gap bound
  `\mathbb{E}[t_1] \le \sigma D + L D^2 / 2`, and primal gap lower bound
  `\mathbb{E}[t_i] \ge \mathbb{E}[\phi^\lambda(y_i) - \phi^\lambda(\hat{x})]`.
- `Papers.arxiv_2402_08992.pss_expected_gap_bound_of_stepsize`,
  `Papers.arxiv_2402_08992.pss_expected_gap_bound`: Decoupled and standard variance-reduced
  subproblem gap bounds.

## Source correspondence

- `paper_ver3.tex` (`\label{sec:PSS}`, lines 270–461):
  - `\label{lem:101}`, `\label{ineq:basic2}`:
    `Papers.arxiv_2402_08992.pss_basic_relations`.
  - `\label{lem:rt}` (a), (b), (c):
    `Papers.arxiv_2402_08992.pss_residual_and_gap_bounds`.
  - `\label{prop:rsk}`, `\label{ineq:expectation}`:
    `Papers.arxiv_2402_08992.pss_expected_gap_bound`.

## Formalization notes

None (see `Papers/arxiv_2402_08992/Errata.lean` for how Proposition 3.1 interacts with
Theorem 6.2).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P
section PSSBounds

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (prob : CompositeObjective d Ω)

/-- Convexity of `\phi^\lambda(x) = \phi(x) + \frac{1}{2\lambda}\|x - x_0\|^2` on
`\mathrm{dom}\, h`. -/
theorem proxObj_convexOn {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ prob.domH (prob.proxObj lam x₀) := by
  have hphi_cv : ConvexOn ℝ prob.domH prob.compositeObj := by
    have heq : prob.compositeObj = fun x ↦ prob.f x + prob.h x :=
      funext prob.compositeObj_apply
    rw [heq]
    exact prob.f_convex.add prob.h_convex
  have hq_cv : ConvexOn ℝ prob.domH (fun x ↦ (1 / (2 * lam)) * ‖x - x₀‖ ^ 2) := by
    have hsc : StrongConvexOn prob.domH (1 / lam)
        (fun x ↦ (1 / (2 * lam)) * ‖x - x₀‖ ^ 2) :=
      ⟨prob.domH_convex, fun x _ y _ a b ha hb hab ↦
        (CompositeObjective.half_norm_sq_strongConvex (d := d) lam x₀).2
          (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    exact strongConvexOn_zero.mp (hsc.mono (one_div_pos.mpr hlam).le)
  have heq : prob.proxObj lam x₀ =
      fun x ↦ prob.compositeObj x + (1 / (2 * lam)) * ‖x - x₀‖ ^ 2 := by
    ext x
    simp only [CompositeObjective.proxObj_apply]
  rw [heq]
  exact hphi_cv.add hq_cv

theorem integrable_f_of_mem_domH {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Integrable (fun ω ↦ prob.f (X ω)) ℙ := by
  obtain ⟨Cf, hCf⟩ := prob.domH_compact.exists_bound_of_continuousOn prob.f_continuousOn
  exact Integrable.of_bound (prob.measurable_f_comp hX_meas hX_mem).aestronglyMeasurable Cf
    (ae_of_all _ fun ω ↦ hCf (X ω) (hX_mem ω))

theorem integrable_quad_of_mem_domH {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH) {lam : ℝ} (hlam : 0 < lam)
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Integrable (fun ω ↦ (1 / (2 * lam)) * ‖X ω - x₀‖ ^ 2) ℙ := by
  have hmeas : Measurable (fun ω ↦ (1 / (2 * lam)) * ‖X ω - x₀‖ ^ 2) :=
    measurable_const.mul ((hX_meas.sub measurable_const).norm.pow_const 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 / (2 * lam)) * prob.D ^ 2)
    (ae_of_all _ fun ω ↦ ?_)
  have hdist : ‖X ω - x₀‖ ≤ prob.D := prob.domH_diam (X ω) (hX_mem ω) x₀ hx₀
  have hnonneg : 0 ≤ (1 / (2 * lam)) * ‖X ω - x₀‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg prob.D_pos.le]; exact hdist))
    (by positivity)

theorem integrable_gradF_inner_of_mem_domH {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH)
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Integrable (fun ω ↦ ⟪prob.gradF (X ω), x - X ω⟫_ℝ) ℙ := by
  have hmeas : Measurable (fun ω ↦ ⟪prob.gradF (X ω), x - X ω⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((prob.gradF_meas.comp hX_meas).prodMk (measurable_const.sub hX_meas))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((‖prob.gradF x‖ + prob.L * prob.D) * prob.D) (ae_of_all _ fun ω ↦ ?_)
  have hdist : ‖x - X ω‖ ≤ prob.D := prob.domH_diam x hx (X ω) (hX_mem ω)
  have hdist' : ‖X ω - x‖ ≤ prob.D := prob.domH_diam (X ω) (hX_mem ω) x hx
  have hgrad_le : ‖prob.gradF (X ω)‖ ≤ ‖prob.gradF x‖ + prob.L * prob.D := by
    calc
      ‖prob.gradF (X ω)‖ = ‖(prob.gradF (X ω) - prob.gradF x) + prob.gradF x‖ := by abel_nf
      _ ≤ ‖prob.gradF (X ω) - prob.gradF x‖ + ‖prob.gradF x‖ := norm_add_le _ _
      _ ≤ prob.L * ‖X ω - x‖ + ‖prob.gradF x‖ :=
          add_le_add_left (prob.gradF_lipschitz (X ω) (hX_mem ω) x hx) _
      _ ≤ prob.L * prob.D + ‖prob.gradF x‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hdist' prob.L_pos.le) _
      _ = ‖prob.gradF x‖ + prob.L * prob.D := add_comm _ _
  have hC_nn : 0 ≤ ‖prob.gradF x‖ + prob.L * prob.D :=
    add_nonneg (norm_nonneg _) (mul_nonneg prob.L_pos.le prob.D_pos.le)
  calc
    ‖⟪prob.gradF (X ω), x - X ω⟫_ℝ‖
      ≤ ‖prob.gradF (X ω)‖ * ‖x - X ω‖ := norm_inner_le_norm _ _
    _ ≤ (‖prob.gradF x‖ + prob.L * prob.D) * prob.D :=
        mul_le_mul hgrad_le hdist (norm_nonneg _) hC_nn

theorem integrable_proxObj_of_mem_domH {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH) {lam : ℝ} (hlam : 0 < lam)
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) (hint_h : Integrable (fun ω ↦ prob.h (X ω)) ℙ) :
    Integrable (fun ω ↦ prob.proxObj lam x₀ (X ω)) ℙ := by
  have heq : (fun ω ↦ prob.proxObj lam x₀ (X ω)) =
      fun ω ↦ (prob.f (X ω) + prob.h (X ω)) + (1 / (2 * lam)) * ‖X ω - x₀‖ ^ 2 := by
    ext ω
    simp only [CompositeObjective.proxObj_apply, CompositeObjective.compositeObj_apply]
  rw [heq]
  exact ((integrable_f_of_mem_domH prob hX_meas hX_mem).add hint_h).add
    (integrable_quad_of_mem_domH prob hx₀ hlam hX_meas hX_mem)

private lemma integrable_comp_of_indep_prod {Ω₀ β γ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace β]
    [NormedAddCommGroup γ]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {Pβ : Measure β}
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} {Y : Ω₀ → β}
    {G : EuclideanSpace ℝ (Fin d) × β → γ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hindep : IndepFun X Y ℙ) (hmapY : ℙ.map Y = Pβ)
    (hint : Integrable G ((ℙ.map X).prod Pβ)) :
    Integrable (fun ω ↦ G (X ω, Y ω)) ℙ := by
  have hprod : ℙ.map (fun ω ↦ (X ω, Y ω)) = (ℙ.map X).prod Pβ := by
    rw [← hmapY]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable
      hY_meas.aemeasurable).mp hindep
  rw [← hprod] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (hX_meas.prodMk hY_meas).aemeasurable).mp hint

private lemma integrable_sq_sub_gradF_prod {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2) ((ℙ.map X).prod prob.P) := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2) :=
    (prob.oracleS_meas.sub (prob.gradF_meas.comp measurable_fst)).norm.pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hmap_ae : ∀ᵐ u ∂(ℙ.map X), u ∈ prob.domH :=
    (ae_map_iff hX_meas.aemeasurable prob.domH_closed.measurableSet).mpr (ae_of_all _ hX_mem)
  have hfin : ∫⁻ p : EuclideanSpace ℝ (Fin d) × Ω,
      ‖‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2‖ₑ ∂((ℙ.map X).prod prob.P) < ⊤ := by
    have hnorm_eq : (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        ‖‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal (‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2) := by
      ext p; exact Real.eNorm_of_nonneg (sq_nonneg _)
    rw [hnorm_eq,
      lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        ENNReal.ofReal (‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2))
        (ENNReal.measurable_ofReal.comp hmeas).aemeasurable]
    have hpt_ae : ∀ᵐ u ∂(ℙ.map X),
        (∫⁻ y, ENNReal.ofReal (‖prob.s u y - prob.gradF u‖ ^ 2) ∂prob.P) ≤
          ENNReal.ofReal (prob.σ ^ 2) := by
      refine hmap_ae.mono fun u hu ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (prob.oracleS_sq_integrable u hu)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (prob.oracleS_variance u hu)
    have hle : (∫⁻ u, ∫⁻ y, ENNReal.ofReal (‖prob.s u y - prob.gradF u‖ ^ 2) ∂prob.P ∂(ℙ.map X)) ≤
        ∫⁻ _u, ENNReal.ofReal (prob.σ ^ 2) ∂(ℙ.map X) :=
      lintegral_mono_ae hpt_ae
    have hconst : (∫⁻ _u, ENNReal.ofReal (prob.σ ^ 2) ∂(ℙ.map X)) =
        ENNReal.ofReal (prob.σ ^ 2) := by
      rw [lintegral_const, Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ, mul_one]
    exact lt_of_le_of_lt (hle.trans_eq hconst) ENNReal.ofReal_lt_top
  exact hfin

private lemma integrable_inner_s_prod {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ⟪prob.s p.1 p.2, x - p.1⟫_ℝ) ((ℙ.map X).prod prob.P) := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ ⟪prob.s p.1 p.2, x - p.1⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      (prob.oracleS_meas.prodMk (measurable_const.sub measurable_fst))
  let C : ℝ := 1 + (‖prob.gradF x‖ + prob.L * prob.D)
  let bound : EuclideanSpace ℝ (Fin d) × Ω → ℝ := fun p ↦
    (‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2 + C) * prob.D
  have hbound_int : Integrable bound ((ℙ.map X).prod prob.P) :=
    ((integrable_sq_sub_gradF_prod prob hX_meas hX_mem).add (integrable_const C)).mul_const prob.D
  have hdom_null : ((ℙ.map X).prod prob.P) (prob.domHᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, Measure.map_apply hX_meas prob.domH_closed.measurableSet.compl]
    have hempty : X ⁻¹' prob.domHᶜ = ∅ := by
      ext ω; simp [hX_mem ω]
    simp [hempty]
  have hae_mem : ∀ᵐ p ∂((ℙ.map X).prod prob.P), p.1 ∈ prob.domH := by
    rw [ae_iff]
    have heq : {p : EuclideanSpace ℝ (Fin d) × Ω | ¬ p.1 ∈ prob.domH} = prob.domHᶜ ×ˢ Set.univ := by
      ext p; simp
    rw [heq]
    exact hdom_null
  refine Integrable.mono' hbound_int hmeas.aestronglyMeasurable (hae_mem.mono fun p hp ↦ ?_)
  have hdist : ‖x - p.1‖ ≤ prob.D := prob.domH_diam x hx p.1 hp
  have hdist' : ‖p.1 - x‖ ≤ prob.D := prob.domH_diam p.1 hp x hx
  have hgrad_le : ‖prob.gradF p.1‖ ≤ ‖prob.gradF x‖ + prob.L * prob.D := by
    calc
      ‖prob.gradF p.1‖ = ‖(prob.gradF p.1 - prob.gradF x) + prob.gradF x‖ := by abel_nf
      _ ≤ ‖prob.gradF p.1 - prob.gradF x‖ + ‖prob.gradF x‖ := norm_add_le _ _
      _ ≤ prob.L * ‖p.1 - x‖ + ‖prob.gradF x‖ :=
          add_le_add_left (prob.gradF_lipschitz p.1 hp x hx) _
      _ ≤ prob.L * prob.D + ‖prob.gradF x‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hdist' prob.L_pos.le) _
      _ = ‖prob.gradF x‖ + prob.L * prob.D := add_comm _ _
  have hsq : ‖prob.s p.1 p.2 - prob.gradF p.1‖ ≤ 1 + ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2 := by
    nlinarith [norm_nonneg (prob.s p.1 p.2 - prob.gradF p.1)]
  have hs_le : ‖prob.s p.1 p.2‖ ≤ ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2 + C := by
    calc
      ‖prob.s p.1 p.2‖ = ‖(prob.s p.1 p.2 - prob.gradF p.1) + prob.gradF p.1‖ := by abel_nf
      _ ≤ ‖prob.s p.1 p.2 - prob.gradF p.1‖ + ‖prob.gradF p.1‖ := norm_add_le _ _
      _ ≤ (1 + ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2) + (‖prob.gradF x‖ + prob.L * prob.D) :=
          add_le_add hsq hgrad_le
      _ = ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2 + C := by simp only [C]; ring
  have hC_nn : 0 ≤ ‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2 + C :=
    add_nonneg (sq_nonneg _)
      (add_nonneg zero_le_one (add_nonneg (norm_nonneg _) (mul_nonneg prob.L_pos.le prob.D_pos.le)))
  calc
    ‖⟪prob.s p.1 p.2, x - p.1⟫_ℝ‖
      ≤ ‖prob.s p.1 p.2‖ * ‖x - p.1‖ := norm_inner_le_norm _ _
    _ ≤ (‖prob.s p.1 p.2 - prob.gradF p.1‖ ^ 2 + C) * prob.D :=
        mul_le_mul hs_le hdist (norm_nonneg _) hC_nn

private lemma integrable_s_norm_comp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) (i : ℕ) :
    Integrable (fun ω ↦ ‖prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) (ξ i ω)‖) ℙ := by
  have hXi_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas i
  have hXi_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ i).1
  have hindep := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep i
  have hvar_int := integrable_comp_of_indep_prod (ℙ := ℙ) (Pβ := prob.P)
    hXi_meas (hξ_meas i) hindep (hξ_map i)
    (integrable_sq_sub_gradF_prod prob hXi_meas hXi_mem)
  have hmeas : Measurable
      (fun ω ↦ ‖prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) (ξ i ω)‖) :=
    (prob.oracleS_meas.comp (hXi_meas.prodMk (hξ_meas i))).norm
  let C : ℝ := 1 + (‖prob.gradF x₀‖ + prob.L * prob.D)
  have hbound : Integrable (fun ω ↦
      ‖prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) (ξ i ω) -
        prob.gradF (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i)‖ ^ 2 + C) ℙ :=
    hvar_int.add (integrable_const C)
  refine Integrable.mono' hbound hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  set x := pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i
  have hx : x ∈ prob.domH := hXi_mem ω
  have hdist : ‖x - x₀‖ ≤ prob.D := prob.domH_diam x hx x₀ hx₀
  have hgrad_le : ‖prob.gradF x‖ ≤ ‖prob.gradF x₀‖ + prob.L * prob.D := by
    calc
      ‖prob.gradF x‖ = ‖(prob.gradF x - prob.gradF x₀) + prob.gradF x₀‖ := by abel_nf
      _ ≤ ‖prob.gradF x - prob.gradF x₀‖ + ‖prob.gradF x₀‖ := norm_add_le _ _
      _ ≤ prob.L * ‖x - x₀‖ + ‖prob.gradF x₀‖ :=
          add_le_add_left (prob.gradF_lipschitz x hx x₀ hx₀) _
      _ ≤ prob.L * prob.D + ‖prob.gradF x₀‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hdist prob.L_pos.le) _
      _ = ‖prob.gradF x₀‖ + prob.L * prob.D := add_comm _ _
  have hsq : ‖prob.s x (ξ i ω) - prob.gradF x‖ ≤
      1 + ‖prob.s x (ξ i ω) - prob.gradF x‖ ^ 2 := by
    nlinarith [norm_nonneg (prob.s x (ξ i ω) - prob.gradF x)]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖prob.s x (ξ i ω)‖ = ‖(prob.s x (ξ i ω) - prob.gradF x) + prob.gradF x‖ := by abel_nf
    _ ≤ ‖prob.s x (ξ i ω) - prob.gradF x‖ + ‖prob.gradF x‖ := norm_add_le _ _
    _ ≤ (1 + ‖prob.s x (ξ i ω) - prob.gradF x‖ ^ 2) + (‖prob.gradF x₀‖ + prob.L * prob.D) :=
        add_le_add hsq hgrad_le
    _ = ‖prob.s x (ξ i ω) - prob.gradF x‖ ^ 2 + C := by simp only [C]; ring

private lemma integrable_pssGradSeq_norm {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) (k : ℕ) :
    Integrable (fun ω ↦ ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) k‖) ℙ := by
  induction k with
  | zero =>
    have h0 : (fun ω ↦ ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) 0‖) = fun _ ↦ (0 : ℝ) := by
      ext ω; rw [pssGradSeq_zero, norm_zero]
    rw [h0]
    exact integrable_zero _ _ _
  | succ n ih =>
    cases n with
    | zero =>
      have heq : (fun ω ↦ ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) 1‖) =
          fun ω ↦ ‖prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 0) (ξ 0 ω)‖ := by
        ext ω
        rw [pssGradSeq_one, pssIterateX_zero]
      rw [heq]
      exact integrable_s_norm_comp prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map 0
    | succ m =>
      have hmeas := (measurable_pssGradSeq prob x₀ α hlam hξ_meas (m + 2)).norm
      have hs_int := integrable_s_norm_comp prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map (m + 1)
      have hbound : Integrable (fun ω ↦
          |α| * ‖pssGradSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)‖ +
            |1 - α| * ‖prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1))
              (ξ (m + 1) ω)‖) ℙ :=
        (ih.const_mul |α|).add (hs_int.const_mul |1 - α|)
      refine Integrable.mono' hbound hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), pssGradSeq_succ]
      calc
        ‖α • pssGradSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) +
            (1 - α) • prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω)‖
          ≤ ‖α • pssGradSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)‖ +
              ‖(1 - α) • prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1))
                (ξ (m + 1) ω)‖ := norm_add_le _ _
        _ = |α| * ‖pssGradSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)‖ +
              |1 - α| * ‖prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1))
                (ξ (m + 1) ω)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem integrable_h_pssIterateX {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) (k : ℕ) :
    Integrable (fun ω ↦ prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k)) ℙ := by
  have hXk_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas k
  have hXk_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ k).1
  have hh_meas := prob.measurable_h_comp hXk_meas hXk_mem
  obtain ⟨xMin, _, hxMin_le⟩ := prob.h_exists_isMinOn
  cases k with
  | zero =>
    have heq : (fun ω ↦ prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 0)) =
        fun _ ↦ prob.h x₀ := by
      ext ω; rw [pssIterateX_zero]
    rw [heq]
    exact integrable_const _
  | succ n =>
    have hS_int := integrable_pssGradSeq_norm prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map (n + 1)
    let C : ℝ := |prob.h xMin| + |prob.h x₀|
    have hbound : Integrable (fun ω ↦
        C + ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ * prob.D) ℙ :=
      (integrable_const C).add (hS_int.mul_const prob.D)
    refine Integrable.mono' hbound hh_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hmin : IsMinOn (pssSubproblemObj prob x₀ lam
        (pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1))) prob.domH
        (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)) := by
      cases n with
      | zero =>
        rw [pssIterateX_one]
        exact pssSubproblemMinimizer_isMinOn prob x₀ hlam _
      | succ m =>
        rw [pssIterateX_succ]
        exact pssSubproblemMinimizer_isMinOn prob x₀ hlam _
    have hobj_le := hmin hx₀
    simp only [Set.mem_ofPred_eq, pssSubproblemObj_def] at hobj_le
    have hquad_nn : 0 ≤ (1 / (2 * lam)) *
        ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1) - x₀‖ ^ 2 := by positivity
    have hnorm_zero : ‖x₀ - x₀‖ ^ 2 = 0 := by simp
    rw [hnorm_zero, mul_zero, add_zero] at hobj_le
    have hip_le : ⟪pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1),
        x₀ - pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)⟫_ℝ ≤
        ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ * prob.D := by
      calc
        ⟪pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1),
            x₀ - pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)⟫_ℝ
          ≤ ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ *
              ‖x₀ - pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ := real_inner_le_norm _ _
        _ ≤ ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ * prob.D :=
            mul_le_mul_of_nonneg_left (prob.domH_diam x₀ hx₀ _ (hXk_mem ω)) (norm_nonneg _)
    have hup : prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)) ≤
        prob.h x₀ + ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ * prob.D := by
      have hinner : ⟪pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1), x₀⟫_ℝ -
          ⟪pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1),
            pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)⟫_ℝ =
          ⟪pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1),
            x₀ - pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)⟫_ℝ := by
        rw [inner_sub_right]
      linarith
    have hlo : prob.h xMin ≤ prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)) :=
      hxMin_le _ (hXk_mem ω)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have := neg_abs_le (prob.h xMin)
      have hdn : 0 ≤ ‖pssGradSeq prob x₀ α lam (fun m ↦ ξ m ω) (n + 1)‖ * prob.D :=
        mul_nonneg (norm_nonneg _) prob.D_pos.le
      linarith [abs_nonneg (prob.h x₀)]
    · have := le_abs_self (prob.h x₀)
      have := abs_nonneg (prob.h xMin)
      linarith

theorem integrable_h_pssIterateY {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) (k : ℕ) :
    Integrable (fun ω ↦ prob.h (pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) k)) ℙ := by
  have hYk_meas := measurable_pssIterateY prob x₀ α hlam hξ_meas k
  have hYk_mem : ∀ ω, pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) k ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ k).2
  have hh_meas := prob.measurable_h_comp hYk_meas hYk_mem
  obtain ⟨xMin, _, hxMin_le⟩ := prob.h_exists_isMinOn
  induction k with
  | zero =>
    have heq : (fun ω ↦ prob.h (pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) 0)) =
        fun _ ↦ prob.h x₀ := by
      ext ω; rw [pssIterateY_zero]
    rw [heq]
    exact integrable_const _
  | succ n ih =>
    cases n with
    | zero =>
      have heq : (fun ω ↦ prob.h (pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) 1)) =
          fun ω ↦ prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) := by
        ext ω; rw [pssIterateY_one]
      rw [heq]
      exact integrable_h_pssIterateX prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map 1
    | succ m =>
      have ih' := ih (measurable_pssIterateY prob x₀ α hlam hξ_meas (m + 1))
        (fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ (m + 1)).2)
        (prob.measurable_h_comp (measurable_pssIterateY prob x₀ α hlam hξ_meas (m + 1))
          (fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ (m + 1)).2))
      have hX_int := integrable_h_pssIterateX prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map (m + 2)
      have hbound : Integrable (fun ω ↦
          |prob.h xMin| + α * ‖prob.h (pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 1))‖ +
            (1 - α) * ‖prob.h (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2))‖) ℙ :=
        ((integrable_const |prob.h xMin|).add (ih'.norm.const_mul α)).add
          (hX_int.norm.const_mul (1 - α))
      refine Integrable.mono' hbound hh_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hcv := prob.h_convex.2
        (pssIterate_mem prob hx₀ hα0 hα1 hlam (fun r ↦ ξ r ω) (m + 1)).2
        (pssIterate_mem prob hx₀ hα0 hα1 hlam (fun r ↦ ξ r ω) (m + 2)).1
        hα0 (sub_nonneg.mpr hα1) (add_sub_cancel α 1)
      rw [← pssIterateY_succ] at hcv
      simp only [smul_eq_mul] at hcv
      have hlo := hxMin_le _ (hYk_mem ω)
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have h1 := neg_abs_le (prob.h xMin)
        have h2 : 0 ≤ α * ‖prob.h (pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 1))‖ :=
          mul_nonneg hα0 (norm_nonneg _)
        have h3 : 0 ≤ (1 - α) * ‖prob.h (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2))‖ :=
          mul_nonneg (sub_nonneg.mpr hα1) (norm_nonneg _)
        linarith
      · have h1 := mul_le_mul_of_nonneg_left
          (le_abs_self (prob.h (pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)))) hα0
        have h2 := mul_le_mul_of_nonneg_left
          (le_abs_self (prob.h (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2))))
          (sub_nonneg.mpr hα1)
        have h3 := abs_nonneg (prob.h xMin)
        simp only [Real.norm_eq_abs]
        linarith

theorem integrable_pssUpperSeq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    (k : ℕ) :
    Integrable (fun ω ↦ pssUpperSeq prob x₀ α lam (fun m ↦ ξ m ω) k) ℙ := by
  induction k with
  | zero => simp [pssUpperSeq_zero]
  | succ n ih =>
    cases n with
    | zero =>
      have hX1_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas 1
      have hX1_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ 1).1
      have hindep1 := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep 1
      have hF1 := integrable_comp_of_indep_prod (ℙ := ℙ) (Pβ := prob.P)
        hX1_meas (hξ_meas 1) hindep1 (hξ_map 1) hint_F1
      have hh1 := integrable_h_pssIterateX prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map 1
      have heq : (fun ω ↦ pssUpperSeq prob x₀ α lam (fun m ↦ ξ m ω) 1) =
          fun ω ↦ (prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) +
            prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)) +
              (1 / (2 * lam)) * ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ^ 2 := by
        ext ω
        simp only [pssUpperSeq_one, pssStochObj_def]
      rw [heq]
      exact (hF1.add hh1).add (integrable_quad_of_mem_domH prob hx₀ hlam hX1_meas hX1_mem)
    | succ m =>
      have hXm_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas (m + 2)
      have hXm_mem : ∀ ω, pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2) ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ (m + 2)).1
      have hh_next := integrable_h_pssIterateX prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map (m + 2)
      have heq : (fun ω ↦ pssUpperSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 2)) =
          fun ω ↦ α * pssUpperSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) +
            (1 - α) * prob.proxObj lam x₀
              (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2)) := by
        ext ω; exact pssUpperSeq_succ prob x₀ α lam _ m
      rw [heq]
      exact (ih.const_mul α).add
        ((integrable_proxObj_of_mem_domH prob hx₀ hlam hXm_meas hXm_mem hh_next).const_mul (1 - α))

theorem integrable_pssModel_comp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) (hint_hX : Integrable (fun ω ↦ prob.h (X ω)) ℙ)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) k (X ω)) ℙ := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hF0_int : Integrable (fun ω ↦ prob.F x₀ (ξ 0 ω)) ℙ := by
      have h1 := prob.oracleF_integrable x₀ hx₀
      rw [← hξ_map 0] at h1
      exact (integrable_map_measure h1.aestronglyMeasurable (hξ_meas 0).aemeasurable).mp h1
    have hs0_norm := integrable_s_norm_comp prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map 0
    have hip_meas : Measurable (fun ω ↦ ⟪prob.s x₀ (ξ 0 ω), X ω - x₀⟫_ℝ) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        ((prob.oracleS_meas.comp (measurable_const.prodMk (hξ_meas 0))).prodMk
          (hX_meas.sub measurable_const))
    have hip_int : Integrable (fun ω ↦ ⟪prob.s x₀ (ξ 0 ω), X ω - x₀⟫_ℝ) ℙ := by
      refine Integrable.mono' (hs0_norm.mul_const prob.D) hip_meas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [pssIterateX_zero]
      calc
        ‖⟪prob.s x₀ (ξ 0 ω), X ω - x₀⟫_ℝ‖
          ≤ ‖prob.s x₀ (ξ 0 ω)‖ * ‖X ω - x₀‖ := norm_inner_le_norm _ _
        _ ≤ ‖prob.s x₀ (ξ 0 ω)‖ * prob.D :=
            mul_le_mul_of_nonneg_left (prob.domH_diam (X ω) (hX_mem ω) x₀ hx₀) (norm_nonneg _)
    have heq : (fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) 1 (X ω)) =
        fun ω ↦ (prob.F x₀ (ξ 0 ω) + ⟪prob.s x₀ (ξ 0 ω), X ω - x₀⟫_ℝ) + prob.h (X ω) := by
      ext ω; exact pssModel_one prob x₀ α lam (fun m ↦ ξ m ω) (X ω)
    rw [heq]
    exact (hF0_int.add hip_int).add hint_hX
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hXm_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas (m + 1)
    have hXm_mem : ∀ ω, pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) ∈ prob.domH :=
      fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ (m + 1)).1
    have hsm_norm := integrable_s_norm_comp prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map (m + 1)
    have hip_meas : Measurable (fun ω ↦
        ⟪prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω),
          X ω - pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)⟫_ℝ) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        ((prob.oracleS_meas.comp (hXm_meas.prodMk (hξ_meas (m + 1)))).prodMk
          (hX_meas.sub hXm_meas))
    have hip_int : Integrable (fun ω ↦
        ⟪prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω),
          X ω - pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)⟫_ℝ) ℙ := by
      refine Integrable.mono' (hsm_norm.mul_const prob.D) hip_meas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      calc
        ‖⟪prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω),
            X ω - pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)⟫_ℝ‖
          ≤ ‖prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω)‖ *
              ‖X ω - pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)‖ := norm_inner_le_norm _ _
        _ ≤ ‖prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω)‖ *
              prob.D :=
            mul_le_mul_of_nonneg_left (prob.domH_diam _ (hX_mem ω) _ (hXm_mem ω)) (norm_nonneg _)
    have hlin_int : Integrable (fun ω ↦
        pssLinearModel prob (X ω) (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1))
          (ξ (m + 1) ω)) ℙ := by
      have heq : (fun ω ↦ pssLinearModel prob (X ω)
          (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω)) =
          fun ω ↦ (prob.f (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) +
            ⟪prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω),
              X ω - pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)⟫_ℝ) + prob.h (X ω) := by
        ext ω; exact pssLinearModel_def prob _ _ _
      rw [heq]
      exact ((integrable_f_of_mem_domH prob hXm_meas hXm_mem).add hip_int).add hint_hX
    have heq : (fun ω ↦ pssModel prob x₀ α lam (fun r ↦ ξ r ω) (m + 2) (X ω)) =
        fun ω ↦ α * pssModel prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) (X ω) +
          (1 - α) * pssLinearModel prob (X ω)
            (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω) := by
      ext ω; exact pssModel_succ prob x₀ α lam _ m (X ω)
    rw [heq]
    exact (ih.const_mul α).add (hlin_int.const_mul (1 - α))

theorem integrable_pssModel {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) k x) ℙ :=
  integrable_pssModel_comp prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map
    measurable_const (fun _ ↦ hx) (integrable_const _) hk

theorem integrable_pssModelProx_pssIterateX {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) k
      (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k)) ℙ := by
  have hXk_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas k
  have hXk_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ k).1
  have hhXk := integrable_h_pssIterateX prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map k
  have heq : (fun ω ↦ pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) k
      (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k)) =
      fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) k
          (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k) +
        (1 / (2 * lam)) * ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k - x₀‖ ^ 2 := by
    ext ω; exact pssModelProx_def prob x₀ α lam _ k _
  rw [heq]
  exact (integrable_pssModel_comp prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map
      hXk_meas hXk_mem hhXk hk).add
    (integrable_quad_of_mem_domH prob hx₀ hlam hXk_meas hXk_mem)

theorem integrable_pssGap {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ pssGap prob x₀ α lam (fun m ↦ ξ m ω) k) ℙ := by
  have heq : (fun ω ↦ pssGap prob x₀ α lam (fun m ↦ ξ m ω) k) =
      fun ω ↦ pssUpperSeq prob x₀ α lam (fun m ↦ ξ m ω) k -
        pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) k
          (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) k) := by
    ext ω; exact pssGap_def prob x₀ α lam _ k
  rw [heq]
  exact (integrable_pssUpperSeq prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map hint_F1 k).sub
    (integrable_pssModelProx_pssIterateX prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map hk)

theorem integrable_pssNoiseResid {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) (M : ℕ)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P) (i : ℕ) :
    Integrable (fun ω ↦ pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) i) ℙ := by
  have hXi_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas i
  have hXi_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i ∈ prob.domH :=
    fun ω ↦ (pssIterate_mem prob hx₀ hα0 hα1 hlam _ i).1
  have hindep_i := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep i
  have hsq_int := integrable_comp_of_indep_prod (ℙ := ℙ) (Pβ := prob.P)
    hXi_meas (hξ_meas i) hindep_i (hξ_map i)
    (integrable_sq_sub_gradF_prod prob hXi_meas hXi_mem)
  have heq : (fun ω ↦ pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) i) =
      fun ω ↦ (lam / (M : ℝ)) *
        ‖prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) (ξ i ω) -
          prob.gradF (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i)‖ ^ 2 := by
    ext ω
    rw [pssNoiseResid_def, norm_sub_rev]
    ring
  rw [heq]
  exact hsq_int.const_mul (lam / (M : ℝ))

/-- Basic expectation inequalities: for every `i \ge 1`, `\mathbb{E}[\phi^\lambda(y_i)] \le
\mathbb{E}[u_i]`
and `\mathbb{E}[\mathcal{L}_i(x)] \le \phi(x)` for all `x \in \mathrm{dom}\, h`. -/
theorem pss_basic_relations {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)).prod prob.P))
    {i : ℕ} (hi : 1 ≤ i) :
    (∫ ω, prob.proxObj lam x₀ (pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) i) ∂ℙ ≤
      ∫ ω, pssUpperSeq prob x₀ α lam (fun m ↦ ξ m ω) i ∂ℙ) ∧
    (∀ x ∈ prob.domH,
      ∫ ω, pssModel prob x₀ α lam (fun m ↦ ξ m ω) i x ∂ℙ ≤ prob.compositeObj x) := by
  have hint_hX := fun k ↦ integrable_h_pssIterateX prob hx₀ hα0.le hα1.le hlam hξ_meas
    hξ_indep hξ_map k
  have hint_hY := fun k ↦ integrable_h_pssIterateY prob hx₀ hα0.le hα1.le hlam hξ_meas
    hξ_indep hξ_map k
  refine ⟨?_, ?_⟩
  · induction i, hi using Nat.le_induction with
    | base =>
      have hX1_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas 1
      have hX1_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ 1).1
      have hindep1 := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep 1
      have hF_eq : ∫ ω, prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) ∂ℙ =
          ∫ ω, prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) ∂ℙ :=
        pss_indep_expectation_F prob hX1_meas hX1_mem (hξ_meas 1) hindep1 (hξ_map 1) hint_F1
      have hF1_int := integrable_comp_of_indep_prod (ℙ := ℙ) (Pβ := prob.P)
        hX1_meas (hξ_meas 1) hindep1 (hξ_map 1) hint_F1
      have htail_int : Integrable (fun ω ↦
          prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) +
            (1 / (2 * lam)) * ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ^ 2) ℙ :=
        (hint_hX 1).add (integrable_quad_of_mem_domH prob hx₀ hlam hX1_meas hX1_mem)
      have hlhs : (fun ω ↦ prob.proxObj lam x₀
          (pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) 1)) =
          fun ω ↦ prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) +
            (prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) +
              (1 / (2 * lam)) * ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ^ 2) := by
        ext ω
        rw [pssIterateY_one]
        simp only [CompositeObjective.proxObj_apply, CompositeObjective.compositeObj_apply]
        ring
      have hrhs : (fun ω ↦ pssUpperSeq prob x₀ α lam (fun m ↦ ξ m ω) 1) =
          fun ω ↦ prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) +
            (prob.h (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) +
              (1 / (2 * lam)) * ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ^ 2) := by
        ext ω
        simp only [pssUpperSeq_one, pssStochObj_def]
        ring
      rw [hlhs, hrhs,
        integral_add (integrable_f_of_mem_domH prob hX1_meas hX1_mem) htail_int,
        integral_add hF1_int htail_int, hF_eq]
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hYk_meas := measurable_pssIterateY prob x₀ α hlam hξ_meas (m + 1)
      have hYk_mem : ∀ ω, pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ (m + 1)).2
      have hXk1_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas (m + 2)
      have hXk1_mem : ∀ ω, pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2) ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ (m + 2)).1
      have hYk1_meas := measurable_pssIterateY prob x₀ α hlam hξ_meas (m + 2)
      have hYk1_mem : ∀ ω, pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 2) ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ (m + 2)).2
      have hcv := proxObj_convexOn prob hlam x₀
      have hpt : ∀ ω,
          prob.proxObj lam x₀ (pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 2)) ≤
            α * prob.proxObj lam x₀ (pssIterateY prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) +
              (1 - α) * prob.proxObj lam x₀
                (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2)) := by
        intro ω
        rw [pssIterateY_succ]
        have h1 := hcv.2 (hYk_mem ω) (hXk1_mem ω) hα0.le (sub_nonneg.mpr hα1.le)
          (add_sub_cancel α 1)
        simpa only [smul_eq_mul] using h1
      have hint_lhs := integrable_proxObj_of_mem_domH prob hx₀ hlam hYk1_meas hYk1_mem
        (hint_hY (m + 2))
      have hint_r1 := (integrable_proxObj_of_mem_domH prob hx₀ hlam hYk_meas hYk_mem
        (hint_hY (m + 1))).const_mul α
      have hint_r2 := (integrable_proxObj_of_mem_domH prob hx₀ hlam hXk1_meas hXk1_mem
        (hint_hX (m + 2))).const_mul (1 - α)
      have hmono := integral_mono hint_lhs (hint_r1.add hint_r2) hpt
      have hadd := integral_add hint_r1 hint_r2
      simp only [Pi.add_apply, integral_const_mul] at hmono hadd
      have hu_succ : (fun ω ↦ pssUpperSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 2)) =
          fun ω ↦ α * pssUpperSeq prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) +
            (1 - α) * prob.proxObj lam x₀
              (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 2)) := by
        ext ω; exact pssUpperSeq_succ prob x₀ α lam _ m
      have hint_u1 := (integrable_pssUpperSeq prob hx₀ hα0.le hα1.le hlam hξ_meas hξ_indep
        hξ_map hint_F1 (m + 1)).const_mul α
      rw [hu_succ, integral_add hint_u1 hint_r2]
      simp only [integral_const_mul]
      have hmul_ih := mul_le_mul_of_nonneg_left ih hα0.le
      linarith
  · intro x hx
    induction i, hi using Nat.le_induction with
    | base =>
      have hL1 : (fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) 1 x) =
          fun ω ↦ (prob.F x₀ (ξ 0 ω) + prob.h x) + ⟪prob.s x₀ (ξ 0 ω), x - x₀⟫_ℝ := by
        ext ω
        rw [pssModel_one]
        ring
      have hF0_int : Integrable (fun ω ↦ prob.F x₀ (ξ 0 ω)) ℙ := by
        have h1 := prob.oracleF_integrable x₀ hx₀
        rw [← hξ_map 0] at h1
        exact (integrable_map_measure h1.aestronglyMeasurable (hξ_meas 0).aemeasurable).mp h1
      have hs0_int : Integrable (fun ω ↦ ⟪prob.s x₀ (ξ 0 ω), x - x₀⟫_ℝ) ℙ := by
        have h1 : Integrable (fun y : Ω ↦ ⟪prob.s x₀ y, x - x₀⟫_ℝ) prob.P := by
          have hcomp : (fun y : Ω ↦ ⟪prob.s x₀ y, x - x₀⟫_ℝ) =
              fun y ↦ (innerSL ℝ (x - x₀)) (prob.s x₀ y) := by
            ext y; simp only [innerSL_apply_apply]; exact real_inner_comm _ _
          rw [hcomp]
          exact (innerSL ℝ (x - x₀)).integrable_comp (prob.oracleS_integrable x₀ hx₀)
        rw [← hξ_map 0] at h1
        exact (integrable_map_measure h1.aestronglyMeasurable (hξ_meas 0).aemeasurable).mp h1
      have hF0_exp : ∫ ω, prob.F x₀ (ξ 0 ω) ∂ℙ = prob.f x₀ := by
        have hmap : ∫ ω, prob.F x₀ (ξ 0 ω) ∂ℙ = ∫ y, prob.F x₀ y ∂(ℙ.map (ξ 0)) :=
          (integral_map (hξ_meas 0).aemeasurable
            (prob.oracleF_meas.comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
        rw [hmap, hξ_map 0, prob.oracleF_unbiased x₀ hx₀]
      have hs0_exp : ∫ ω, ⟪prob.s x₀ (ξ 0 ω), x - x₀⟫_ℝ ∂ℙ = ⟪prob.gradF x₀, x - x₀⟫_ℝ := by
        have hmeas_y : Measurable (fun y : Ω ↦ ⟪prob.s x₀ y, x - x₀⟫_ℝ) :=
          (continuous_fst.inner continuous_snd).measurable.comp
            ((prob.oracleS_meas.comp (measurable_const.prodMk measurable_id)).prodMk
              measurable_const)
        have hmap : ∫ ω, ⟪prob.s x₀ (ξ 0 ω), x - x₀⟫_ℝ ∂ℙ =
            ∫ y, ⟪prob.s x₀ y, x - x₀⟫_ℝ ∂(ℙ.map (ξ 0)) :=
          (integral_map (hξ_meas 0).aemeasurable hmeas_y.aestronglyMeasurable).symm
        rw [hmap, hξ_map 0]
        have hcomm := (innerSL ℝ (x - x₀)).integral_comp_comm (prob.oracleS_integrable x₀ hx₀)
        simp only [innerSL_apply_apply] at hcomm
        calc
          ∫ y, ⟪prob.s x₀ y, x - x₀⟫_ℝ ∂prob.P
            = ∫ y, ⟪x - x₀, prob.s x₀ y⟫_ℝ ∂prob.P :=
              integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
          _ = ⟪x - x₀, ∫ y, prob.s x₀ y ∂prob.P⟫_ℝ := hcomm
          _ = ⟪∫ y, prob.s x₀ y ∂prob.P, x - x₀⟫_ℝ := real_inner_comm _ _
          _ = ⟪prob.gradF x₀, x - x₀⟫_ℝ := by rw [prob.oracleS_unbiased x₀ hx₀]
      have hc_int : Integrable (fun _ : Ω₀ ↦ prob.h x) ℙ := integrable_const (prob.h x)
      have hadd1 := integral_add (hF0_int.add hc_int) hs0_int
      dsimp only [Pi.add_apply] at hadd1
      have hadd2 : ∫ ω, (prob.F x₀ (ξ 0 ω) + prob.h x) ∂ℙ =
          (∫ ω, prob.F x₀ (ξ 0 ω) ∂ℙ) + prob.h x := by
        rw [integral_add hF0_int hc_int]
        simp
      rw [hL1, hadd1, hadd2, hF0_exp, hs0_exp]
      obtain ⟨hlo, _⟩ := prob.twoSided_smooth_strongConvex hx₀ hx
      have hnonneg : 0 ≤ prob.μ / 2 * ‖x - x₀‖ ^ 2 := by
        have := prob.mu_pos; positivity
      simp only [CompositeObjective.compositeObj_apply]
      linarith
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hXm_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas (m + 1)
      have hXm_mem : ∀ ω, pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) ∈ prob.domH :=
        fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ (m + 1)).1
      have hindep_m := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep (m + 1)
      have hip_prod := integrable_inner_s_prod prob (ℙ := ℙ) hXm_meas hXm_mem hx
      have hlin_exp : ∫ ω, pssLinearModel prob x
          (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω) ∂ℙ ≤
          prob.compositeObj x :=
        pss_indep_expectation_linearModel prob hXm_meas hXm_mem (hξ_meas (m + 1)) hindep_m
          (hξ_map (m + 1)) hx hip_prod
          (integrable_f_of_mem_domH prob hXm_meas hXm_mem)
          (integrable_gradF_inner_of_mem_domH prob hx hXm_meas hXm_mem)
      have hint_lin : Integrable (fun ω ↦ pssLinearModel prob x
          (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω)) ℙ := by
        have hip_s := integrable_comp_of_indep_prod (ℙ := ℙ) (Pβ := prob.P)
          hXm_meas (hξ_meas (m + 1)) hindep_m (hξ_map (m + 1)) hip_prod
        have heq : (fun ω ↦ pssLinearModel prob x
            (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω)) =
            fun ω ↦ (prob.f (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) + prob.h x) +
              ⟪prob.s (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω),
                x - pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)⟫_ℝ := by
          ext ω; simp only [pssLinearModel_def]; ring
        rw [heq]
        exact ((integrable_f_of_mem_domH prob hXm_meas hXm_mem).add (integrable_const _)).add hip_s
      have hL_succ : (fun ω ↦ pssModel prob x₀ α lam (fun r ↦ ξ r ω) (m + 2) x) =
          fun ω ↦ α * pssModel prob x₀ α lam (fun r ↦ ξ r ω) (m + 1) x +
            (1 - α) * pssLinearModel prob x
              (pssIterateX prob x₀ α lam (fun r ↦ ξ r ω) (m + 1)) (ξ (m + 1) ω) := by
        ext ω; exact pssModel_succ prob x₀ α lam _ m x
      have hint_Lm := integrable_pssModel prob hx₀ hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map hx
        (by omega : 1 ≤ m + 1)
      rw [hL_succ, integral_add (hint_Lm.const_mul α) (hint_lin.const_mul (1 - α))]
      simp only [integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left ih hα0.le
      have h2 := mul_le_mul_of_nonneg_left hlin_exp (sub_nonneg.mpr hα1.le)
      linarith

/-- Residual variance bound, initial gap bound, and primal gap lower bound:
(a) `\mathbb{E}[r_i] \le \lambda \sigma^2 / M`;
(b) `\mathbb{E}[t_1] \le \sigma D + L D^2 / 2`;
(c) `\mathbb{E}[\phi^\lambda(y_i) - \phi^\lambda(\hat{x})] \le \mathbb{E}[t_i]`. -/
theorem pss_residual_and_gap_bounds {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {M : ℕ} (hM : 1 ≤ M)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    (∀ {i : ℕ}, 1 ≤ i →
      ∫ ω, pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) i ∂ℙ ≤
        lam * prob.σ ^ 2 / (M : ℝ)) ∧
    (∫ ω, pssGap prob x₀ α lam (fun m ↦ ξ m ω) 1 ∂ℙ ≤
      prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) ∧
    (∀ {i : ℕ} {xHat : EuclideanSpace ℝ (Fin d)}, 1 ≤ i → xHat ∈ prob.domH →
      ∫ ω, (prob.proxObj lam x₀ (pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) i) -
        prob.proxObj lam x₀ xHat) ∂ℙ ≤
        ∫ ω, pssGap prob x₀ α lam (fun m ↦ ξ m ω) i ∂ℙ) := by
  have hint_hY := fun k ↦ integrable_h_pssIterateY prob hx₀ hα0.le hα1.le hlam hξ_meas
    hξ_indep hξ_map k
  have hint_L : ∀ k, ∀ x ∈ prob.domH, 1 ≤ k →
      Integrable (fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) k x) ℙ :=
    fun _ _ hx hk ↦ integrable_pssModel prob hx₀ hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map hx hk
  have hint_t : ∀ k, 1 ≤ k → Integrable (fun ω ↦ pssGap prob x₀ α lam (fun m ↦ ξ m ω) k) ℙ :=
    fun _ hk ↦ integrable_pssGap prob hx₀ hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map hint_F1 hk
  have hint_s0_sq : Integrable (fun ω ↦ ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖ ^ 2) ℙ := by
    have h1 : Integrable (fun y ↦ ‖prob.gradF x₀ - prob.s x₀ y‖ ^ 2) prob.P := by
      have heq : (fun y ↦ ‖prob.gradF x₀ - prob.s x₀ y‖ ^ 2) =
          fun y ↦ ‖prob.s x₀ y - prob.gradF x₀‖ ^ 2 := by
        ext y; rw [norm_sub_rev]
      rw [heq]
      exact prob.oracleS_sq_integrable x₀ hx₀
    rw [← hξ_map 0] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable (hξ_meas 0).aemeasurable).mp h1
  have hint_s0_norm : Integrable (fun ω ↦ ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖) ℙ := by
    have heq : (fun ω ↦ ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖) =
        fun ω ↦ ‖prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 0) (ξ 0 ω) -
          prob.gradF (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 0)‖ := by
      ext ω; rw [pssIterateX_zero, norm_sub_rev]
    have hmeas : Measurable (fun ω ↦ ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖) :=
      (measurable_const.sub (prob.oracleS_meas.comp
        (measurable_const.prodMk (hξ_meas 0)))).norm
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_s0_sq)
      hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (prob.gradF x₀ - prob.s x₀ (ξ 0 ω))]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hXi_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas i
    have hXi_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i ∈ prob.domH :=
      fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ i).1
    have hindep_i := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep i
    have hvar := pss_indep_variance_bound prob hXi_meas hXi_mem (hξ_meas i) hindep_i
      (hξ_map i) (integrable_sq_sub_gradF_prod prob hXi_meas hXi_mem)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have heq : (fun ω ↦ pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) i) =
        fun ω ↦ (lam / (M : ℝ)) *
          ‖prob.gradF (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) -
            prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) (ξ i ω)‖ ^ 2 := by
      ext ω; rw [pssNoiseResid_def]; ring
    rw [heq, integral_const_mul]
    calc
      (lam / (M : ℝ)) * ∫ ω,
          ‖prob.gradF (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) -
            prob.s (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) (ξ i ω)‖ ^ 2 ∂ℙ
        ≤ (lam / (M : ℝ)) * prob.σ ^ 2 :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = lam * prob.σ ^ 2 / (M : ℝ) := by ring
  · have hX1_meas := measurable_pssIterateX prob x₀ α hlam hξ_meas 1
    have hX1_mem : ∀ ω, pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 ∈ prob.domH :=
      fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ 1).1
    have hindep1 := pssIterateX_indepFun prob x₀ α hlam hξ_meas hξ_indep 1
    have hpt : ∀ ω, pssGap prob x₀ α lam (fun m ↦ ξ m ω) 1 ≤
        (prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) -
          prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)) -
        (prob.F x₀ (ξ 0 ω) - prob.f x₀) +
        ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖ * prob.D +
        prob.L * prob.D ^ 2 / 2 := by
      intro ω
      have hsm := pss_pointwise_smooth_bound prob hx₀ (hX1_mem ω) (ξ 0 ω)
      have hdist : ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ≤ prob.D :=
        prob.domH_diam _ (hX1_mem ω) x₀ hx₀
      have hdist_sq : ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ^ 2 ≤ prob.D ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg prob.D_pos.le]; exact hdist)
      have hterm1 : ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖ *
          ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ≤
          ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖ * prob.D :=
        mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      have hterm2 : prob.L / 2 * ‖pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1 - x₀‖ ^ 2 ≤
          prob.L * prob.D ^ 2 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hdist_sq
          (by have := prob.L_pos; positivity : 0 ≤ prob.L / 2)
        linarith
      have hgap1 : pssGap prob x₀ α lam (fun m ↦ ξ m ω) 1 =
          (prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) -
            prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)) -
          (prob.F x₀ (ξ 0 ω) - prob.f x₀) +
          (prob.compositeObj (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) -
            pssLinearModel prob (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) x₀ (ξ 0 ω)) := by
        simp only [pssGap_def, pssUpperSeq_one, pssStochObj_def, pssModelProx_def, pssModel_one,
          pssLinearModel_def, CompositeObjective.compositeObj_apply]
        ring
      linarith
    have hF1_int := integrable_comp_of_indep_prod (ℙ := ℙ) (Pβ := prob.P)
      hX1_meas (hξ_meas 1) hindep1 (hξ_map 1) hint_F1
    have hF0_int : Integrable (fun ω ↦ prob.F x₀ (ξ 0 ω)) ℙ := by
      have h1 := prob.oracleF_integrable x₀ hx₀
      rw [← hξ_map 0] at h1
      exact (integrable_map_measure h1.aestronglyMeasurable (hξ_meas 0).aemeasurable).mp h1
    have he1_int : Integrable (fun ω ↦
        prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) -
          prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)) ℙ :=
      hF1_int.sub (integrable_f_of_mem_domH prob hX1_meas hX1_mem)
    have he0_int : Integrable (fun ω ↦ prob.F x₀ (ξ 0 ω) - prob.f x₀) ℙ :=
      hF0_int.sub (integrable_const _)
    have hrhs_int : Integrable (fun ω ↦
        (prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) -
          prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)) -
        (prob.F x₀ (ξ 0 ω) - prob.f x₀) +
        ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖ * prob.D +
        prob.L * prob.D ^ 2 / 2) ℙ :=
      ((he1_int.sub he0_int).add (hint_s0_norm.mul_const prob.D)).add (integrable_const _)
    have hmono := integral_mono (hint_t 1 (by omega)) hrhs_int hpt
    have he1_exp : ∫ ω, (prob.F (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1) (ξ 1 ω) -
        prob.f (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)) ∂ℙ = 0 := by
      rw [integral_sub hF1_int (integrable_f_of_mem_domH prob hX1_meas hX1_mem),
        pss_indep_expectation_F prob hX1_meas hX1_mem (hξ_meas 1) hindep1 (hξ_map 1) hint_F1,
        sub_self]
    have he0_exp : ∫ ω, (prob.F x₀ (ξ 0 ω) - prob.f x₀) ∂ℙ = 0 := by
      have hF0_exp : ∫ ω, prob.F x₀ (ξ 0 ω) ∂ℙ = prob.f x₀ := by
        have hmap : ∫ ω, prob.F x₀ (ξ 0 ω) ∂ℙ = ∫ y, prob.F x₀ y ∂(ℙ.map (ξ 0)) :=
          (integral_map (hξ_meas 0).aemeasurable
            (prob.oracleF_meas.comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
        rw [hmap, hξ_map 0, prob.oracleF_unbiased x₀ hx₀]
      rw [integral_sub hF0_int (integrable_const _)]
      simp [hF0_exp]
    have hnorm_exp : ∫ ω, ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖ ∂ℙ ≤ prob.σ := by
      set g : Ω₀ → ℝ := fun ω ↦ ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖
      set m : ℝ := ∫ ω, g ω ∂ℙ
      have hvar_nn : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂ℙ :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have hint_gm : Integrable (fun ω ↦ g ω * m) ℙ := hint_s0_norm.mul_const m
      have hexp_sq : ∫ ω, (g ω - m) ^ 2 ∂ℙ = (∫ ω, g ω ^ 2 ∂ℙ) - m ^ 2 := by
        have hsub : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * (g ω * m)) + m ^ 2 := by
          ext ω; ring
        have h1 := integral_add (hint_s0_sq.sub (hint_gm.const_mul 2)) (integrable_const (m ^ 2))
        have h2 := integral_sub hint_s0_sq (hint_gm.const_mul 2)
        have h3 := integral_const_mul (μ := ℙ) (2 : ℝ) (fun ω ↦ g ω * m)
        have h4 := integral_mul_const (μ := ℙ) m g
        simp only [Pi.sub_apply, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          one_smul] at h1 h2 h3 h4
        rw [hsub, h1, h2, h3, h4]
        change (∫ ω, g ω ^ 2 ∂ℙ) - 2 * (m * m) + m ^ 2 = (∫ ω, g ω ^ 2 ∂ℙ) - m ^ 2
        ring
      have hsq_le : m ^ 2 ≤ ∫ ω, g ω ^ 2 ∂ℙ := by linarith
      have hg2_le : ∫ ω, g ω ^ 2 ∂ℙ ≤ prob.σ ^ 2 := by
        have hmeas_y : Measurable (fun y : Ω ↦ ‖prob.s x₀ y - prob.gradF x₀‖ ^ 2) :=
          ((prob.oracleS_meas.comp (measurable_const.prodMk measurable_id)).sub
            measurable_const).norm.pow_const 2
        have heq_y : (fun ω ↦ g ω ^ 2) =
            fun ω ↦ ‖prob.s x₀ (ξ 0 ω) - prob.gradF x₀‖ ^ 2 := by
          ext ω; simp only [g]; rw [norm_sub_rev]
        rw [heq_y, ← integral_map (hξ_meas 0).aemeasurable hmeas_y.aestronglyMeasurable, hξ_map 0]
        exact prob.oracleS_variance x₀ hx₀
      have hm_sq_le : m ^ 2 ≤ prob.σ ^ 2 := le_trans hsq_le hg2_le
      nlinarith [prob.sigma_nonneg]
    have hadd1 := integral_add ((he1_int.sub he0_int).add (hint_s0_norm.mul_const prob.D))
      (integrable_const (prob.L * prob.D ^ 2 / 2))
    have hadd2 := integral_add (he1_int.sub he0_int) (hint_s0_norm.mul_const prob.D)
    have hsub12 := integral_sub he1_int he0_int
    have hmulc := integral_mul_const (μ := ℙ) prob.D
      (fun ω ↦ ‖prob.gradF x₀ - prob.s x₀ (ξ 0 ω)‖)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul] at hadd1 hadd2 hsub12 hmulc
    rw [hadd1, hadd2, hsub12, hmulc, he1_exp, he0_exp, sub_zero, zero_add] at hmono
    have hmul_D := mul_le_mul_of_nonneg_right hnorm_exp prob.D_pos.le
    linarith
  · intro i xHat hi hxHat
    have hbasic := pss_basic_relations prob hx₀ hα0 hα1 hlam hξ_meas hξ_indep hξ_map hint_F1 hi
    have hYi_meas := measurable_pssIterateY prob x₀ α hlam hξ_meas i
    have hYi_mem : ∀ ω, pssIterateY prob x₀ α lam (fun m ↦ ξ m ω) i ∈ prob.domH :=
      fun ω ↦ (pssIterate_mem prob hx₀ hα0.le hα1.le hlam _ i).2
    have hYi_int := integrable_proxObj_of_mem_domH prob hx₀ hlam hYi_meas hYi_mem (hint_hY i)
    have hL_low : ∫ ω, pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i
        (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) ∂ℙ ≤ prob.proxObj lam x₀ xHat := by
      have hpt : ∀ ω, pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i
          (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) ≤
          pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i xHat :=
        fun ω ↦ (pssModelProx_quadratic_ge prob x₀ α hlam _ hi hxHat).1 hxHat
      have hint_lhs := integrable_pssModelProx_pssIterateX prob hx₀ hα0.le hα1.le hlam
        hξ_meas hξ_indep hξ_map hi
      have hint_rhs : Integrable
          (fun ω ↦ pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i xHat) ℙ := by
        have heq_r : (fun ω ↦ pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i xHat) =
            fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) i xHat +
              (1 / (2 * lam)) * ‖xHat - x₀‖ ^ 2 := by
          ext ω; exact pssModelProx_def prob x₀ α lam _ i xHat
        rw [heq_r]
        exact (hint_L i xHat hxHat hi).add (integrable_const _)
      have hmono := integral_mono hint_lhs hint_rhs hpt
      have heq_rhs : (fun ω ↦ pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i xHat) =
          fun ω ↦ pssModel prob x₀ α lam (fun m ↦ ξ m ω) i xHat +
            (1 / (2 * lam)) * ‖xHat - x₀‖ ^ 2 := by
        ext ω; exact pssModelProx_def prob x₀ α lam _ i xHat
      rw [heq_rhs, integral_add (hint_L i xHat hxHat hi) (integrable_const _)] at hmono
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        at hmono
      have hLx := hbasic.2 xHat hxHat
      simp only [CompositeObjective.proxObj_apply]
      linarith
    have hgap_int : Integrable (fun ω ↦ pssGap prob x₀ α lam (fun m ↦ ξ m ω) i) ℙ := hint_t i hi
    have hu_int := integrable_pssUpperSeq prob hx₀ hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map
      hint_F1 i
    have hgap_eq : (fun ω ↦ pssGap prob x₀ α lam (fun m ↦ ξ m ω) i) =
        fun ω ↦ pssUpperSeq prob x₀ α lam (fun m ↦ ξ m ω) i -
          pssModelProx prob x₀ α lam (fun m ↦ ξ m ω) i
            (pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) i) := by
      ext ω; exact pssGap_def prob x₀ α lam _ i
    have hL_int := integrable_pssModelProx_pssIterateX prob hx₀ hα0.le hα1.le hlam
      hξ_meas hξ_indep hξ_map hi
    rw [integral_sub hYi_int (integrable_const _), hgap_eq, integral_sub hu_int hL_int]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have h1 := hbasic.1
    linarith

/-- Decoupled variance-reduced expected subproblem gap bound: for any `M \ge 1` satisfying
`pssStepsizeCond M lam prob.L α` and any `I \ge 1` inner steps,
`\mathbb{E}[t_{I+1}] \le \alpha^I (\sigma D + \frac{L D^2}{2}) + \frac{\lambda \sigma^2}{M}`. -/
theorem pss_expected_gap_bound_of_stepsize {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) (htau : pssStepsizeCond M lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    ∫ ω, pssGap prob x₀ α lam (fun m ↦ ξ m ω) (I + 1) ∂ℙ ≤
      α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (M : ℝ) := by
  have hint_t : ∀ k, 1 ≤ k → Integrable (fun ω ↦ pssGap prob x₀ α lam (fun m ↦ ξ m ω) k) ℙ :=
    fun _ hk ↦ integrable_pssGap prob hx₀ hα0.le hα1.le hlam hξ_meas hξ_indep hξ_map hint_F1 hk
  have hint_r : ∀ k, Integrable (fun ω ↦ pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) k) ℙ :=
    fun k ↦ integrable_pssNoiseResid prob hx₀ hα0.le hα1.le hlam M hξ_meas hξ_indep hξ_map k
  have hrt := pss_residual_and_gap_bounds prob hx₀ hα0 hα1 hlam hM hξ_meas hξ_indep hξ_map hint_F1
  have hpt : ∀ ω, pssGap prob x₀ α lam (fun m ↦ ξ m ω) (I + 1) ≤
      α ^ I * pssGap prob x₀ α lam (fun m ↦ ξ m ω) 1 +
        (1 - α) * ∑ j ∈ Finset.Icc 1 I,
          α ^ (I - j) * pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) j := by
    intro ω
    have hrec := pss_gap_recursive prob hx₀ hα0 hα1 hlam hM htau (fun m ↦ ξ m ω)
      (by omega : 2 ≤ I + 1)
    have hsub_idx : ∀ x, I + 1 - x - 1 = I - x := fun _ ↦ by omega
    simp_rw [Nat.add_sub_cancel, hsub_idx] at hrec
    exact hrec
  have hint_and_sum : ∀ S : Finset ℕ,
      Integrable (fun ω ↦ ∑ j ∈ S,
        α ^ (I - j) * pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) j) ℙ ∧
      ∫ ω, (∑ j ∈ S,
        α ^ (I - j) * pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) j) ∂ℙ =
        ∑ j ∈ S, ∫ ω, α ^ (I - j) * pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) j ∂ℙ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, integral_zero]
      exact ⟨integrable_zero _ _ _, trivial⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine ⟨((hint_r a).const_mul (α ^ (I - a))).add ih.1, ?_⟩
      have hadd := integral_add ((hint_r a).const_mul (α ^ (I - a))) ih.1
      rw [hadd, ih.2]
  have hint_sum := (hint_and_sum (Finset.Icc 1 I)).1
  have hsum_int_eq := (hint_and_sum (Finset.Icc 1 I)).2
  have hint_rhs : Integrable (fun ω ↦
      α ^ I * pssGap prob x₀ α lam (fun m ↦ ξ m ω) 1 +
        (1 - α) * ∑ j ∈ Finset.Icc 1 I,
          α ^ (I - j) * pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) j) ℙ :=
    ((hint_t 1 (by omega)).const_mul _).add (hint_sum.const_mul _)
  have hmono := integral_mono (hint_t (I + 1) (by omega)) hint_rhs hpt
  have hadd_rhs := integral_add ((hint_t 1 (by omega)).const_mul (α ^ I))
    (hint_sum.const_mul (1 - α))
  simp only [integral_const_mul] at hadd_rhs
  rw [hadd_rhs, hsum_int_eq] at hmono
  have hsum_le : ∑ j ∈ Finset.Icc 1 I,
      (∫ ω, α ^ (I - j) * pssNoiseResid prob x₀ α lam M (fun m ↦ ξ m ω) j ∂ℙ) ≤
      (∑ j ∈ Finset.Icc 1 I, α ^ (I - j)) * (lam * prob.σ ^ 2 / (M : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrt.1 hj1) (pow_nonneg hα0.le _)
  have hgeom : (1 - α) * ∑ j ∈ Finset.Icc 1 I, α ^ (I - j) ≤ 1 := by
    have htele : (1 - α) * ∑ j ∈ Finset.Icc 1 I, α ^ (I - j) = 1 - α ^ I := by
      clear hmono hsum_le hpt hint_rhs hint_sum hrt htau hint_F1
        hint_t hint_r hint_and_sum hsum_int_eq hadd_rhs
      induction I, hI using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, pow_one]
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
        have hshift : ∑ j ∈ Finset.Icc 1 k, α ^ (k + 1 - j) =
            α * ∑ j ∈ Finset.Icc 1 k, α ^ (k - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
          have : k + 1 - j = k - j + 1 := by omega
          rw [this, pow_succ']
        rw [hshift]
        have hcalc : (1 - α) * (1 + α * ∑ j ∈ Finset.Icc 1 k, α ^ (k - j)) =
            (1 - α) + α * ((1 - α) * ∑ j ∈ Finset.Icc 1 k, α ^ (k - j)) := by ring
        rw [hcalc, ih, pow_succ']
        ring
    rw [htele]
    linarith [pow_nonneg hα0.le I]
  have h1 := mul_le_mul_of_nonneg_left hrt.2.1 (pow_nonneg hα0.le I)
  have h2 := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hα1.le)
  have hvar_nn : 0 ≤ lam * prob.σ ^ 2 / (M : ℝ) := by positivity
  have h3 : (1 - α) * ((∑ j ∈ Finset.Icc 1 I, α ^ (I - j)) * (lam * prob.σ ^ 2 / (M : ℝ))) ≤
      1 * (lam * prob.σ ^ 2 / (M : ℝ)) := by
    have hassoc : (1 - α) * ((∑ j ∈ Finset.Icc 1 I, α ^ (I - j)) * (lam * prob.σ ^ 2 / (M : ℝ))) =
        ((1 - α) * ∑ j ∈ Finset.Icc 1 I, α ^ (I - j)) * (lam * prob.σ ^ 2 / (M : ℝ)) := by ring
    rw [hassoc]
    exact mul_le_mul_of_nonneg_right hgeom hvar_nn
  linarith

/-- Variance-reduced expected subproblem gap bound:
under `\eqref{def:tau}`, `\mathbb{E}[t_{I+1}] \le \alpha^I (\sigma D + \frac{L D^2}{2}) +
\frac{\lambda \sigma^2}{I}`. -/
theorem pss_expected_gap_bound {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {I : ℕ} (hI : 1 ≤ I) (htau : pssStepsizeCond I lam prob.L α)
    {ξ : ℕ → Ω₀ → Ω} (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ ℙ)
    (hξ_map : ∀ k, ℙ.map (ξ k) = prob.P)
    (hint_F1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
      ((ℙ.map (fun ω ↦ pssIterateX prob x₀ α lam (fun m ↦ ξ m ω) 1)).prod prob.P)) :
    ∫ ω, pssGap prob x₀ α lam (fun m ↦ ξ m ω) (I + 1) ∂ℙ ≤
      α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (I : ℝ) :=
  pss_expected_gap_bound_of_stepsize prob hx₀ hα0 hα1 hlam hI hI htau hξ_meas hξ_indep hξ_map
    hint_F1

end PSSBounds

end Papers.arxiv_2402_08992
