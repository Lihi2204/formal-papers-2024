module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
public import Papers.arxiv_2406_00502.ConvexTransport
public import Papers.arxiv_2406_00502.SemiFBEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2406_00502.SubdiffCalculus

/-!
# Non-Asymptotic Stationarity Rates for Semi Forward-Backward Euler

This module proves the non-asymptotic convergence guarantees of the semi Forward-Backward (FB)
Euler scheme on $\mathcal{P}_2(\mathbb{R}^d)$:

1. **Wasserstein (sub)gradient mapping rate (`thm:gradientmapping`)**: non-asymptotic $O(N^{-1})$
   convergence of $\min_{1 \le n \le N} \|\mathcal{G}_\eta(\mu_n)\|_{L^2(\mu_n)}^2$ without
   differentiability of $G$ or $H$.
2. **Fréchet subdifferential stationarity rate (`thm:frechetnonasymp`)**: when $H \in C^2$ has
   uniformly bounded Hessian, $\eta^{-1}(T_{\mu_{n+1}}^{\nu_{n+1}} - I) - \nabla H \in
   \partial_F^- \mathcal{F}(\mu_{n+1})$ yields an explicit single-step bound on
   $\mathrm{dist}(0, \partial_F^- \mathcal{F}(\mu_{n+1}))$ and $O(N^{-1/2})$ convergence of
   $\min_{1 \le n \le N} \mathrm{dist}(0, \partial_F^- \mathcal{F}(\mu_n))$.

## Main declarations

* `Papers.«arxiv-2406.00502».wassersteinGradMappingSqNorm_iterates_eq`,
  `Papers.«arxiv-2406.00502».gradient_mapping_rate_explicit`,
  `Papers.«arxiv-2406.00502».gradient_mapping_rate_range_of_mem_effDom`,
  `Papers.«arxiv-2406.00502».gradient_mapping_rate`
* `Papers.«arxiv-2406.00502».isMeasurableSelector_of_hasUniformlyBoundedHessian_seq`,
  `Papers.«arxiv-2406.00502».jko_sub_gradient_mem_frechetSubdiff_dcObjective`,
  `Papers.«arxiv-2406.00502».frechetSubdiffEDistZero_iterates_ne_top`,
  `Papers.«arxiv-2406.00502».frechetSubdiffDistZero_sq_iterates_le`,
  `Papers.«arxiv-2406.00502».frechetSubdiffDistZero_iterates_le`,
  `Papers.«arxiv-2406.00502».frechet_subdiff_rate_explicit`,
  `Papers.«arxiv-2406.00502».frechet_subdiff_rate`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Section 4.2 and Appendix B.5–B.6):
  `\label{thm:gradientmapping}`, `\label{assmption:HHessian}`, `\label{thm:frechetnonasymp}`,
  `\label{subsect:proofgradmap}`, `\label{subsect:prooffretnonasym}`, `\label{eq:subFinclusion}`,
  `\label{eq:disFreeval}`–`\label{eq:somthingelsewww}`.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

/-! ### Section 1: Non-asymptotic convergence of the Wasserstein (sub)gradient mapping -/

/-- Exact Monge-displacement identity $\|\mathcal{G}_\eta(\mu_n)\|_{L^2(\mu_n)}^2 =
\eta^{-2} W_2^2(\mu_n, \mu_{n+1})$ along semi FB Euler iterates (`plain.tex`, lines 1311–1315). -/
theorem wassersteinGradMappingSqNorm_iterates_eq {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (n : ℕ) :
    wassersteinGradMappingSqNorm G ℋ S η (μ n) = dist (μ n) (μ (n + 1)) ^ 2 / η ^ 2 := by
  have hμn : IsAbsCont (μ n) := (isAbsCont_iterates h hS hη hseq hμ₀).1 n
  rw [hμn.wassersteinGradMappingSqNorm_eq_dist_sq_div, jkoStep_iterates_eq h hS hη hseq hμ₀ n]

/-- Explicit non-asymptotic $O(N^{-1})$ bound on the minimum squared Wasserstein (sub)gradient
mapping norm over $n \in \{1, \dots, N\}$ (`thm:gradientmapping`). -/
theorem gradient_mapping_rate_explicit {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    {m : ℝ} (hm : ∀ σ, (m : EReal) ≤ dcObjective G H ℋ σ) {N : ℕ} (hN : 1 ≤ N) :
    (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.2 hN)
        (fun n ↦ wassersteinGradMappingSqNorm G ℋ S η (μ n)) ≤
      ((dcObjective G H ℋ (μ 1)).toReal - m) / (η * (N : ℝ)) := by
  have hne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.2 hN
  set g_min := (Finset.Icc 1 N).inf' hne fun n ↦ wassersteinGradMappingSqNorm G ℋ S η (μ n)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc]
    have hN_sub : N + 1 - 1 = N := by omega
    rw [hN_sub]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum_min : (N : ℝ) * g_min ≤
      (∑ n ∈ Finset.Icc 1 N,
        ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
          ∂(wMeasure (ν n))) / η ^ 2 := by
    calc (N : ℝ) * g_min
        = ∑ _ ∈ Finset.Icc 1 N, g_min := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, wassersteinGradMappingSqNorm G ℋ S η (μ n) :=
          Finset.sum_le_sum fun n hn ↦ Finset.inf'_le _ hn
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (∫ x, ‖optimalTransportMap (ν n) (μ n) x -
              optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n))) / η ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [wassersteinGradMappingSqNorm_iterates_eq h hS hη hseq hμ₀ n]
          exact div_le_div_of_nonneg_right
            (dist_sq_iterates_le_step_integral h hS hη hseq hμ₀ n) (sq_nonneg η)
      _ = (∑ n ∈ Finset.Icc 1 N,
            ∫ x, ‖optimalTransportMap (ν n) (μ n) x -
              optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n))) / η ^ 2 := by
          rw [Finset.sum_div]
  have htel := div_le_div_of_nonneg_right (sum_Icc_step_integral_le h hS hη hseq hμ₀ hm N)
    (sq_nonneg η)
  have hbound : (N : ℝ) * g_min ≤ ((dcObjective G H ℋ (μ 1)).toReal - m) / η := by
    refine (hsum_min.trans htel).trans_eq ?_
    field_simp [hη.1.ne']
  rw [le_div_iff₀ (mul_pos hη.1 hN_pos)]
  have hbound' := (le_div_iff₀ hη.1).1 hbound
  linarith

/-- Variant of `gradient_mapping_rate_explicit` over $n \in \{0, \dots, N - 1\}$ when
$\mu_0 \in \mathrm{dom}(\mathcal{F})$. -/
theorem gradient_mapping_rate_range_of_mem_effDom {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hdom₀ : μ 0 ∈ effDom (dcObjective G H ℋ))
    {m : ℝ} (hm : ∀ σ, (m : EReal) ≤ dcObjective G H ℋ σ) {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun n ↦ wassersteinGradMappingSqNorm G ℋ S η (μ n)) ≤
      ((dcObjective G H ℋ (μ 0)).toReal - m) / (η * (N : ℝ)) := by
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  set g_min := (Finset.range N).inf' hne fun n ↦ wassersteinGradMappingSqNorm G ℋ S η (μ n)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum_min : (N : ℝ) * g_min ≤
      (∑ n ∈ Finset.range N,
        ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
          ∂(wMeasure (ν n))) / η ^ 2 := by
    calc (N : ℝ) * g_min
        = ∑ _ ∈ Finset.range N, g_min := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, wassersteinGradMappingSqNorm G ℋ S η (μ n) :=
          Finset.sum_le_sum fun n hn ↦ Finset.inf'_le _ hn
      _ ≤ ∑ n ∈ Finset.range N,
            (∫ x, ‖optimalTransportMap (ν n) (μ n) x -
              optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n))) / η ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [wassersteinGradMappingSqNorm_iterates_eq h hS hη hseq hμ₀ n]
          exact div_le_div_of_nonneg_right
            (dist_sq_iterates_le_step_integral h hS hη hseq hμ₀ n) (sq_nonneg η)
      _ = (∑ n ∈ Finset.range N,
            ∫ x, ‖optimalTransportMap (ν n) (μ n) x -
              optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n))) / η ^ 2 := by
          rw [Finset.sum_div]
  have htel := div_le_div_of_nonneg_right
    (sum_range_step_integral_le_of_mem_effDom h hS hη hseq hμ₀ hdom₀ hm N) (sq_nonneg η)
  have hbound : (N : ℝ) * g_min ≤ ((dcObjective G H ℋ (μ 0)).toReal - m) / η := by
    refine (hsum_min.trans htel).trans_eq ?_
    field_simp [hη.1.ne']
  rw [le_div_iff₀ (mul_pos hη.1 hN_pos)]
  have hbound' := (le_div_iff₀ hη.1).1 hbound
  linarith

/-- Non-asymptotic $O(N^{-1})$ convergence rate of the squared Wasserstein (sub)gradient mapping
norm (`thm:gradientmapping`). -/
theorem gradient_mapping_rate {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    ∃ C ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N),
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.2 hN)
        (fun n ↦ wassersteinGradMappingSqNorm G ℋ S η (μ n)) ≤ C * (N : ℝ)⁻¹ := by
  obtain ⟨m, hm⟩ := h.bddBelow_objective
  have hdom1 := (mem_effDom_iterates_succ h hη.1 hseq 0).2.1
  have hm_le : m ≤ (dcObjective G H ℋ (μ 1)).toReal := by
    have h1 := hm (μ 1)
    rwa [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom1))
      (h.dcObjective_ne_bot _), EReal.coe_le_coe_iff] at h1
  refine ⟨((dcObjective G H ℋ (μ 1)).toReal - m) / η,
    div_nonneg (sub_nonneg.2 hm_le) hη.1.le, fun N hN ↦ ?_⟩
  refine (gradient_mapping_rate_explicit h hS hη hseq hμ₀ hm hN).trans_eq ?_
  rw [div_mul_eq_div_div, div_eq_mul_inv]

/-! ### Section 2: Non-asymptotic Fréchet subdifferential stationarity rate -/

private lemma dcObjective_eq_add_neg_potentialFunctional {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) :
    dcObjective G H ℋ =
      fun ρ ↦ (potentialFunctional G ρ + ℋ ρ) + (-potentialFunctional H ρ) := by
  ext ρ
  rw [h.dcObjective_eq ρ, h.potentialFunctional_G_eq ρ, h.potentialFunctional_H_eq ρ]
  have hnb : ℋ ρ ≠ ⊥ := (isProperFunctional_iff.1 h.proper_reg).1 ρ
  induction hℋ : ℋ ρ using EReal.rec with
  | bot => exact absurd hℋ hnb
  | top => rw [EReal.coe_add_top, EReal.coe_add_top, ← EReal.coe_neg, EReal.top_add_coe]
  | coe r =>
    simp only [← EReal.coe_neg, ← EReal.coe_add]
    congr 1
    ring

/-- Under `HasUniformlyBoundedHessian H L_H`, any subgradient selector $S$ driving a semi FB Euler
sequence equals $\nabla H$ and is automatically Borel measurable. -/
theorem isMeasurableSelector_of_hasUniformlyBoundedHessian_seq {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {L_H : ℝ} {S : EucSpace d → EucSpace d} {η : ℝ}
    {μ ν : ℕ → WSpace d} (hH_hess : HasUniformlyBoundedHessian H L_H)
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) :
    S = gradient H ∧ IsMeasurableSelector H S := by
  have hC1 : ContDiff ℝ 1 H := (hasUniformlyBoundedHessian_iff.1 hH_hess).1.of_le (by norm_num)
  have hsub : IsSubgradSelector H S := (isSemiFBEulerSeq_iff.1 hseq).1
  exact ⟨eq_gradient_of_contDiff_isSubgradSelector hC1 hsub,
    isMeasurableSelector_of_contDiff_isSubgradSelector hC1 hsub⟩

/-- Under `HasUniformlyBoundedHessian H L_H`, at every backward iterate $\mu_{n+1}$, the vector
field $\eta^{-1}(T_{\mu_{n+1}}^{\nu_{n+1}} - I) - \nabla H$ belongs to
$\partial_F^- \mathcal{F}(\mu_{n+1})$, so `frechetSubdiffEDistZero` is finite (`eq:subFinclusion`,
`plain.tex` line 1326). -/
theorem jko_sub_gradient_mem_frechetSubdiff_dcObjective {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) {S : EucSpace d → EucSpace d}
    {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) (n : ℕ) :
    let hμn1 : IsAbsCont (μ (n + 1)) :=
      (isAbsCont_iterates h (isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq).2
        hη hseq hμ₀).1 (n + 1)
    ((memLp_smul_optimalTransportMap_sub_id hμn1 η⁻¹).sub
      (memLp_gradient_of_hasUniformlyBoundedHessian hH_hess (μ (n + 1)))).toLp
      (fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y) - gradient H y) ∈
      frechetSubdiff (dcObjective G H ℋ) (μ (n + 1)) := by
  obtain ⟨-, hS⟩ := isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq
  have hμn1 : IsAbsCont (μ (n + 1)) := (isAbsCont_iterates h hS hη hseq hμ₀).1 (n + 1)
  set hL2_1 := memLp_smul_optimalTransportMap_sub_id hμn1 η⁻¹
  set hL2_2 := memLp_gradient_of_hasUniformlyBoundedHessian hH_hess (μ (n + 1))
  have hmem1 : hL2_1.toLp (fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y)) ∈
      frechetSubdiff (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) (μ (n + 1)) :=
    jko_optimalTransportMap_mem_frechetSubdiff hη.1 h.isProperFunctional_potential_add_reg
      ((isSemiFBEulerSeq_iff.1 hseq).2.2 n) hμn1
  have hgrad := isWassersteinGradient_potentialFunctional_of_hasUniformlyBoundedHessian
    hH_hess (μ (n + 1))
  have hmem2 : -(hL2_2.toLp (gradient H)) ∈
      frechetSubdiff (fun ρ ↦ -potentialFunctional H ρ) (μ (n + 1)) :=
    mem_frechetSuperdiff_iff.1 (isWassersteinGradient_iff.1 hgrad).2
  have hsum : hL2_1.toLp (fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y)) +
      (-(hL2_2.toLp (gradient H))) ∈
      frechetSubdiff (dcObjective G H ℋ) (μ (n + 1)) := by
    rw [dcObjective_eq_add_neg_potentialFunctional h]
    exact frechetSubdiff_add_subset _ _ _ ⟨_, hmem1, _, hmem2, rfl⟩
  have htoLp_eq : (hL2_1.sub hL2_2).toLp
      (fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y) - gradient H y) =
      hL2_1.toLp (fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y)) +
        (-(hL2_2.toLp (gradient H))) := by
    rw [← sub_eq_add_neg]
    exact MemLp.toLp_sub hL2_1 hL2_2
  dsimp only
  rwa [htoLp_eq]

/-- Finiteness of `frechetSubdiffEDistZero (dcObjective G H ℋ) (μ (n + 1))` along semi FB Euler
iterates under `HasUniformlyBoundedHessian H L_H`. -/
theorem frechetSubdiffEDistZero_iterates_ne_top {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) {S : EucSpace d → EucSpace d}
    {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) (n : ℕ) :
    frechetSubdiffEDistZero (dcObjective G H ℋ) (μ (n + 1)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top
    (frechetSubdiffEDistZero_le_of_mem
      (jko_sub_gradient_mem_frechetSubdiff_dcObjective h hH_hess hη hseq hμ₀ n))

/-- Squared single-step Fréchet subdifferential bound (`eq:disFreeval`–`eq:somthingelsewww`,
`plain.tex` lines 1330–1376):
$\mathrm{dist}(0, \partial_F^- \mathcal{F}(\mu_{n+1}))^2 \le \frac{2(\eta^2 L_H^2 + 1)}{\eta^2}
\int \|T_{\nu_{n+1}}^{\mu_n} - T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1}$. -/
theorem frechetSubdiffDistZero_sq_iterates_le {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) {S : EucSpace d → EucSpace d}
    {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) (n : ℕ) :
    frechetSubdiffDistZero (dcObjective G H ℋ) (μ (n + 1)) ^ 2 ≤
      (2 * (η ^ 2 * L_H ^ 2 + 1) / η ^ 2) *
        ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
          ∂(wMeasure (ν n)) := by
  obtain ⟨hS_eq, hS⟩ := isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq
  obtain ⟨hμ_abs, hν_abs, -⟩ := isAbsCont_iterates h hS hη hseq hμ₀
  have hμn : IsAbsCont (μ n) := hμ_abs n
  have hμn1 : IsAbsCont (μ (n + 1)) := hμ_abs (n + 1)
  have hνn : IsAbsCont (ν n) := hν_abs n
  let f_ζ : EucSpace d → EucSpace d :=
    fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y) - gradient H y
  have hL2_ζ : MemLp f_ζ 2 (wMeasure (μ (n + 1))) :=
    (memLp_smul_optimalTransportMap_sub_id hμn1 η⁻¹).sub
      (memLp_gradient_of_hasUniformlyBoundedHessian hH_hess (μ (n + 1)))
  set ζ := hL2_ζ.toLp f_ζ
  have hζ_mem : ζ ∈ frechetSubdiff (dcObjective G H ℋ) (μ (n + 1)) :=
    jko_sub_gradient_mem_frechetSubdiff_dcObjective h hH_hess hη hseq hμ₀ n
  have hdist_le : frechetSubdiffDistZero (dcObjective G H ℋ) (μ (n + 1)) ^ 2 ≤ ‖ζ‖ ^ 2 :=
    pow_le_pow_left₀ (frechetSubdiffDistZero_nonneg _ _) (frechetSubdiffDistZero_le_of_mem hζ_mem) 2
  have hnorm_ζ : ‖ζ‖ ^ 2 = ∫ y, ‖f_ζ y‖ ^ 2 ∂(wMeasure (μ (n + 1))) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hL2_ζ] with y hy
    change ⟪ζ y, ζ y⟫ = ‖f_ζ y‖ ^ 2
    rw [hy, real_inner_self_eq_norm_sq]
  set u := optimalTransportMap (ν n) (μ n)
  set v := optimalTransportMap (ν n) (μ (n + 1))
  have hf_meas : Measurable (fun y : EucSpace d ↦ ‖f_ζ y‖ ^ 2) := by
    have hg_meas : Measurable (gradient H) := hH_hess.differentiable_gradient.continuous.measurable
    have h1 : Measurable f_ζ :=
      (((measurable_optimalTransportMap _ _).sub measurable_id).const_smul η⁻¹).sub hg_meas
    exact h1.norm.pow_const 2
  have htrans : ∫ y, ‖f_ζ y‖ ^ 2 ∂(wMeasure (μ (n + 1))) =
      ∫ x, ‖f_ζ (v x)‖ ^ 2 ∂(wMeasure (ν n)) := by
    rw [← hνn.map_optimalTransportMap (μ (n + 1)),
      integral_map (measurable_optimalTransportMap _ _).aemeasurable hf_meas.aestronglyMeasurable]
  have hmp_u : MeasurePreserving u (wMeasure (ν n)) (wMeasure (μ n)) :=
    ⟨measurable_optimalTransportMap (ν n) (μ n), hνn.map_optimalTransportMap (μ n)⟩
  have hfwd_ae : optimalTransportMap (μ n) (ν n) =ᵐ[wMeasure (μ n)]
      fun y ↦ y + η • gradient H y := by
    rw [← hS_eq, ← forwardStep_eq_of_isSemiFBEulerSeq hS hseq n]
    exact optimalTransportMap_forwardStep_ae_eq h.quadGrowth_H hS hη.1.le hμn
  have hae_le : (fun x ↦ ‖f_ζ (v x)‖ ^ 2) ≤ᵐ[wMeasure (ν n)]
      fun x ↦ (2 * (η ^ 2 * L_H ^ 2 + 1) / η ^ 2) * ‖u x - v x‖ ^ 2 := by
    filter_upwards [hμn1.optimalTransportMap_comp_ae_eq_id hνn,
      hmp_u.quasiMeasurePreserving.ae hfwd_ae,
      hμn.optimalTransportMap_comp_ae_eq_id hνn] with x hinv_v hfwd_u hinv_u
    simp only [Function.comp_apply, id_eq] at hinv_v hfwd_u hinv_u
    have hu_id : u x + η • gradient H (u x) = x := hfwd_u.symm.trans hinv_u
    have hf_eq : f_ζ (v x) = η⁻¹ • (u x - v x) + (gradient H (u x) - gradient H (v x)) := by
      dsimp only [f_ζ]
      rw [hinv_v]
      nth_rw 1 [← hu_id]
      have hsub : u x + η • gradient H (u x) - v x = (u x - v x) + η • gradient H (u x) := by abel
      rw [hsub, smul_add, inv_smul_smul₀ hη.1.ne', add_sub_assoc]
    rw [hf_eq]
    set a := η⁻¹ • (u x - v x)
    set b := gradient H (u x) - gradient H (v x)
    have hab : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h1 := norm_add_sq_real a b
      have h2 := norm_sub_sq_real a b
      nlinarith [sq_nonneg ‖a - b‖]
    have ha_sq : ‖a‖ ^ 2 = η⁻¹ ^ 2 * ‖u x - v x‖ ^ 2 := by
      dsimp only [a]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.1.le), mul_pow]
    have hb_sq : ‖b‖ ^ 2 ≤ L_H ^ 2 * ‖u x - v x‖ ^ 2 := by
      have hlip := hH_hess.lipschitz_gradient (u x) (v x)
      have hpow := pow_le_pow_left₀ (norm_nonneg b) hlip 2
      rwa [mul_pow] at hpow
    have hconst_eq : 2 * η⁻¹ ^ 2 + 2 * L_H ^ 2 = 2 * (η ^ 2 * L_H ^ 2 + 1) / η ^ 2 := by
      field_simp [hη.1.ne']
      ring
    nlinarith
  have hint_lhs : Integrable (fun x ↦ ‖f_ζ (v x)‖ ^ 2) (wMeasure (ν n)) := by
    have hint_μ : Integrable (fun y ↦ ‖f_ζ y‖ ^ 2) (wMeasure (μ (n + 1))) :=
      (memLp_two_iff_integrable_sq_norm hL2_ζ.aestronglyMeasurable).1 hL2_ζ
    rw [← hνn.map_optimalTransportMap (μ (n + 1))] at hint_μ
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_optimalTransportMap _ _).aemeasurable).1 hint_μ
  have huv_L2 : MemLp (fun x ↦ u x - v x) 2 (wMeasure (ν n)) :=
    (hνn.memLp_optimalTransportMap (μ n)).sub (hνn.memLp_optimalTransportMap (μ (n + 1)))
  have hint_rhs : Integrable
      (fun x ↦ (2 * (η ^ 2 * L_H ^ 2 + 1) / η ^ 2) * ‖u x - v x‖ ^ 2) (wMeasure (ν n)) :=
    ((memLp_two_iff_integrable_sq_norm huv_L2.aestronglyMeasurable).1 huv_L2).const_mul _
  refine hdist_le.trans ?_
  rw [hnorm_ζ, htrans, ← integral_const_mul]
  exact integral_mono_ae hint_lhs hint_rhs hae_le

/-- Single-step Fréchet subdifferential bound (`plain.tex` line 1375):
$\mathrm{dist}(0, \partial_F^- \mathcal{F}(\mu_{n+1})) \le \frac{\sqrt{2(\eta^2 L_H^2 + 1)}}{\eta}
\left(\int \|T_{\nu_{n+1}}^{\mu_n} - T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1}\right)^{1/2}$. -/
theorem frechetSubdiffDistZero_iterates_le {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) {S : EucSpace d → EucSpace d}
    {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) (n : ℕ) :
    frechetSubdiffDistZero (dcObjective G H ℋ) (μ (n + 1)) ≤
      (Real.sqrt (2 * (η ^ 2 * L_H ^ 2 + 1)) / η) *
        Real.sqrt (∫ x, ‖optimalTransportMap (ν n) (μ n) x -
          optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n))) := by
  have hsq := Real.sqrt_le_sqrt (frechetSubdiffDistZero_sq_iterates_le h hH_hess hη hseq hμ₀ n)
  rw [Real.sqrt_sq (frechetSubdiffDistZero_nonneg _ _),
    Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hη.1.le] at hsq
  exact hsq

private lemma sq_sum_range_le_mul_sum_sq (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, a k) ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.range N, a k ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    set S := ∑ k ∈ Finset.range n, a k
    set Q := ∑ k ∈ Finset.range n, a k ^ 2
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hn0 : n = 0
    · subst hn0
      simp [S, Q]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
      have hcross : (n : ℝ) * (2 * S * a n) ≤ (n : ℝ) * (Q + (n : ℝ) * a n ^ 2) := by
        nlinarith [sq_nonneg (S - (n : ℝ) * a n)]
      have hcross' : 2 * S * a n ≤ Q + (n : ℝ) * a n ^ 2 :=
        le_of_mul_le_mul_left hcross hn_pos
      nlinarith

/-- Explicit non-asymptotic $O(N^{-1/2})$ Fréchet subdifferential rate bound (`plain.tex`
lines 1383–1392). -/
theorem frechet_subdiff_rate_explicit {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) {S : EucSpace d → EucSpace d}
    {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) {N : ℕ} (hN : 1 ≤ N) :
    (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.2 hN)
        (fun n ↦ frechetSubdiffDistZero (dcObjective G H ℋ) (μ n)) ≤
      ((Real.sqrt (2 * (η ^ 2 * L_H ^ 2 + 1)) / η) *
        Real.sqrt (∑' k, ∫ x, ‖optimalTransportMap (ν k) (μ k) x -
          optimalTransportMap (ν k) (μ (k + 1)) x‖ ^ 2 ∂(wMeasure (ν k)))) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨-, hS⟩ := isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq
  let r : ℕ → ℝ := fun k ↦
    ∫ x, ‖optimalTransportMap (ν k) (μ k) x - optimalTransportMap (ν k) (μ (k + 1)) x‖ ^ 2
      ∂(wMeasure (ν k))
  have hr_nn : ∀ k, 0 ≤ r k := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hr_sum : Summable r := summable_step_integral h hS hη hseq hμ₀
  have hne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.2 hN
  set d_min := (Finset.Icc 1 N).inf' hne fun n ↦ frechetSubdiffDistZero (dcObjective G H ℋ) (μ n)
  set K := Real.sqrt (2 * (η ^ 2 * L_H ^ 2 + 1)) / η
  have hη_pos : 0 < η := hη.1
  have hK_nn : 0 ≤ K := by positivity
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum1 : (N : ℝ) * d_min ≤ K * ∑ k ∈ Finset.range N, Real.sqrt (r k) := by
    calc (N : ℝ) * d_min
        = ∑ _ ∈ Finset.range N, d_min := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, frechetSubdiffDistZero (dcObjective G H ℋ) (μ (k + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ ?_
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
      _ ≤ ∑ k ∈ Finset.range N, K * Real.sqrt (r k) :=
          Finset.sum_le_sum fun k _ ↦ frechetSubdiffDistZero_iterates_le h hH_hess hη hseq hμ₀ k
      _ = K * ∑ k ∈ Finset.range N, Real.sqrt (r k) := by rw [← Finset.mul_sum]
  have hcs_sq : (∑ k ∈ Finset.range N, Real.sqrt (r k)) ^ 2 ≤ (N : ℝ) * ∑' k, r k := by
    calc (∑ k ∈ Finset.range N, Real.sqrt (r k)) ^ 2
        ≤ (N : ℝ) * ∑ k ∈ Finset.range N, (Real.sqrt (r k)) ^ 2 :=
          sq_sum_range_le_mul_sum_sq (fun k ↦ Real.sqrt (r k)) N
      _ = (N : ℝ) * ∑ k ∈ Finset.range N, r k := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hr_nn k)
      _ ≤ (N : ℝ) * ∑' k, r k :=
          mul_le_mul_of_nonneg_left (hr_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hr_nn k)
            hN_pos.le
  have hcs : ∑ k ∈ Finset.range N, Real.sqrt (r k) ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑' k, r k) := by
    have h1 := Real.sqrt_le_sqrt hcs_sq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
      Real.sqrt_mul hN_pos.le] at h1
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos
  have hmul_bound : (N : ℝ) * d_min ≤ K * Real.sqrt (∑' k, r k) * Real.sqrt (N : ℝ) := by
    have := hsum1.trans (mul_le_mul_of_nonneg_left hcs hK_nn)
    linarith
  have hrpow_eq : (N : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (N : ℝ) / (N : ℝ) := by
    rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [hN_pos.ne', hsqrtN_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]
  rw [hrpow_eq, ← mul_div_assoc, le_div_iff₀ hN_pos]
  linarith

/-- Non-asymptotic $O(N^{-1/2})$ convergence rate of
$\min_{1 \le n \le N} \mathrm{dist}(0, \partial_F^- \mathcal{F}(\mu_n))$ under uniformly bounded
Hessian of $H$ (`thm:frechetnonasymp`). -/
theorem frechet_subdiff_rate {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ L_H : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) {S : EucSpace d → EucSpace d}
    {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    ∃ C ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N),
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.2 hN)
        (fun n ↦ frechetSubdiffDistZero (dcObjective G H ℋ) (μ n)) ≤
      C * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨(Real.sqrt (2 * (η ^ 2 * L_H ^ 2 + 1)) / η) *
    Real.sqrt (∑' k, ∫ x, ‖optimalTransportMap (ν k) (μ k) x -
      optimalTransportMap (ν k) (μ (k + 1)) x‖ ^ 2 ∂(wMeasure (ν k))),
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hη.1.le) (Real.sqrt_nonneg _),
    fun N hN ↦ frechet_subdiff_rate_explicit h hH_hess hη hseq hμ₀ hN⟩

end Papers.arxiv_2406_00502
