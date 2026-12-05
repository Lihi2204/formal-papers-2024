module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaStormDrift

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Primal STORM Momentum Error Recurrences for `FSPDA-STORM`

This module formalizes the mean-zero STORM control-variate variance decomposition, the binary-mask
spectral second-moment bound, and the one-step conditional expectation recurrences for the
network-average and local primal momentum errors of `FSPDA-STORM` on
`EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms.

## Main declarations

- **Control-variate and random-Laplacian variance bounds**: `storm_control_variate_bound`,
  `integrable_and_norm_transpose_randIncidence_sub_sq_le`.
- **Primal STORM momentum error recurrences**: `fspdaStorm_net_mom_err`,
  `fspdaStormGradFactor`, `fspdaStorm_mom_err_tight`, `fspdaStorm_mom_err`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix D:
- Network-average primal momentum error (`\label{lem:net_mom_err}`, lines 1833–1840 and
  1953–1975): `fspdaStorm_net_mom_err`.
- Local primal momentum error (`\label{lem:mom_err}`, lines 1844–1852 and 1978–2006):
  `fspdaStormGradFactor`, `fspdaStorm_mom_err_tight`, `fspdaStorm_mom_err` (holding without the
  redundant $\gamma \le 1 / (8\sqrt{a_x}\sigma_A^2)$ step-size condition via
  `integrable_and_norm_transpose_randIncidence_sub_sq_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. STORM Control-Variate and Random-Laplacian Second-Moment Helpers -/

private theorem norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private theorem norm_sub_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two u (-v)

private theorem norm_add_four_sq_le {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u₁ u₂ u₃ u₄ : H) :
    ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤
      4 * ‖u₁‖ ^ 2 + 4 * ‖u₂‖ ^ 2 + 4 * ‖u₃‖ ^ 2 + 4 * ‖u₄‖ ^ 2 := by
  rw [show u₁ + u₂ + u₃ + u₄ = (u₁ + u₂) + (u₃ + u₄) by abel]
  linarith [norm_add_sq_le_two (u₁ + u₂) (u₃ + u₄), norm_add_sq_le_two u₁ u₂,
    norm_add_sq_le_two u₃ u₄]

private theorem norm_stackedGrad_diff_sq_le {n d : ℕ} {L f_star : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖stackedGrad gradf x - stackedGrad gradf y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  rw [norm_sq_eq_sum_agentBlock, norm_sq_eq_sum_agentBlock, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [agentBlock_sub, agentBlock_stackedGrad, agentBlock_stackedGrad, agentBlock_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((hsmooth.1 i).lipschitz (agentBlock x i) (agentBlock y i)) 2).trans_eq (mul_pow L _ 2)

private def netAvgCLM (n d : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := netAvg, map_add' := netAvg_add, map_smul' := netAvg_smul }

private theorem norm_netAvg_sq_le_inv {n d : ℕ} (hn : 0 < n)
    (w : EuclideanSpace ℝ (Fin n × Fin d)) : ‖netAvg w‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖w‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have horth :
      inner ℝ ((consensusMat n d).toEuclideanLin w) (oneTensor n (netAvg w)) = 0 := by
    rw [real_inner_comm, inner_oneTensor_left, netAvg_toEuclideanLin_consensusMat,
      inner_zero_right, mul_zero]
  have hpyth :
      ‖w‖ ^ 2 = ‖(consensusMat n d).toEuclideanLin w‖ ^ 2 + (n : ℝ) * ‖netAvg w‖ ^ 2 := by
    conv_lhs => rw [show w = (consensusMat n d).toEuclideanLin w + oneTensor n (netAvg w) by
      rw [toEuclideanLin_consensusMat_of_pos hn, sub_add_cancel]]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_sq_oneTensor]
  have hmul : (n : ℝ) * ‖netAvg w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hpyth]; linarith [sq_nonneg ‖(consensusMat n d).toEuclideanLin w‖]
  calc ‖netAvg w‖ ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ‖netAvg w‖ ^ 2) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)

private theorem integrable_norm_sq_comp_clm {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁ →L[ℝ] E₂) {g : Ω → E₁} (hg : AEStronglyMeasurable g μ)
    (hsq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖T (g ω)‖ ^ 2) μ := by
  refine (hsq.const_mul (‖T‖ ^ 2)).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      (T.continuous.comp_aestronglyMeasurable hg))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (g ω)) 2

private theorem integrable_norm_add_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : Ω → H}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) μ := by
  refine ((hf_sq.const_mul 2).add (hg_sq.const_mul 2)).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable (hf.add hg))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_add_sq_le_two (f ω) (g ω)

private theorem integrable_norm_sub_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : Ω → H}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ := by
  refine ((hf_sq.const_mul 2).add (hg_sq.const_mul 2)).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable (hf.sub hg))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_two (f ω) (g ω)

private theorem integrable_norm_smul_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (r : ℝ) {f : Ω → H}
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖r • f ω‖ ^ 2) μ := by
  have heq : (fun ω ↦ ‖r • f ω‖ ^ 2) = fun ω ↦ r ^ 2 * ‖f ω‖ ^ 2 := by
    ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq]; exact hf_sq.const_mul (r ^ 2)

private theorem integral_two_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g₁ g₂ : Ω → ℝ} (hf : Integrable f μ) (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (c₁ c₂ : ℝ) (hpw : ∀ ω, f ω ≤ c₁ * g₁ ω + c₂ * g₂ ω) :
    ∫ ω, f ω ∂μ ≤ c₁ * ∫ ω, g₁ ω ∂μ + c₂ * ∫ ω, g₂ ω ∂μ := by
  have h1 : Integrable (fun ω ↦ c₁ * g₁ ω) μ := hg₁.const_mul c₁
  have h2 : Integrable (fun ω ↦ c₂ * g₂ ω) μ := hg₂.const_mul c₂
  refine (integral_mono hf (h1.add h2) hpw).trans_eq ?_
  dsimp only [Pi.add_apply]; rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

private theorem integral_four_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g₁ g₂ g₃ g₄ : Ω → ℝ} (hf : Integrable f μ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hg₃ : Integrable g₃ μ) (hg₄ : Integrable g₄ μ)
    (hpw : ∀ ω, f ω ≤ 4 * g₁ ω + 4 * g₂ ω + 4 * g₃ ω + 4 * g₄ ω) :
    ∫ ω, f ω ∂μ ≤
      4 * ∫ ω, g₁ ω ∂μ + 4 * ∫ ω, g₂ ω ∂μ + 4 * ∫ ω, g₃ ω ∂μ + 4 * ∫ ω, g₄ ω ∂μ := by
  have h1 : Integrable (fun ω ↦ 4 * g₁ ω) μ := hg₁.const_mul 4
  have h2 : Integrable (fun ω ↦ 4 * g₂ ω) μ := hg₂.const_mul 4
  have h3 : Integrable (fun ω ↦ 4 * g₃ ω) μ := hg₃.const_mul 4
  have h4 : Integrable (fun ω ↦ 4 * g₄ ω) μ := hg₄.const_mul 4
  have h12 : Integrable (fun ω ↦ 4 * g₁ ω + 4 * g₂ ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ 4 * g₁ ω + 4 * g₂ ω + 4 * g₃ ω) μ := h12.add h3
  refine (integral_mono hf (h123.add h4) hpw).trans_eq ?_
  dsimp only [Pi.add_apply]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_norm_const_add_mean_zero_sq {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (c : H) {Z : Ω → H} (hZ : Integrable Z μ)
    (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ) (hmean : ∫ ω, Z ω ∂μ = 0) :
    Integrable (fun ω ↦ ‖c + Z ω‖ ^ 2) μ ∧
      ∫ ω, ‖c + Z ω‖ ^ 2 ∂μ = ‖c‖ ^ 2 + ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  have hexp : (fun ω ↦ ‖c + Z ω‖ ^ 2) =
      fun ω ↦ (‖c‖ ^ 2 + 2 * inner ℝ c (Z ω)) + ‖Z ω‖ ^ 2 := funext fun _ ↦ norm_add_sq_real _ _
  have hinn_int : Integrable (fun ω ↦ 2 * inner ℝ c (Z ω)) μ :=
    ((innerSL ℝ c).integrable_comp hZ).const_mul 2
  have hpart_int : Integrable (fun ω ↦ ‖c‖ ^ 2 + 2 * inner ℝ c (Z ω)) μ :=
    (integrable_const _).add hinn_int
  have hint : Integrable (fun ω ↦ ‖c + Z ω‖ ^ 2) μ := by rw [hexp]; exact hpart_int.add hZ_sq
  refine ⟨hint, ?_⟩
  rw [hexp, integral_add hpart_int hZ_sq, integral_add (integrable_const _) hinn_int,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hinn0 : ∫ ω, inner ℝ c (Z ω) ∂μ = 0 := by
    change ∫ ω, innerSL ℝ c (Z ω) ∂μ = 0
    rw [(innerSL ℝ c).integral_comp_comm hZ, hmean, map_zero]
  rw [hinn0, mul_zero, add_zero]

/-- Mean-zero STORM control-variate second-moment decomposition: for deterministic `e` and
mean-zero square-integrable `U, V`,
$\mathbb{E}[\|(1 - a)e + a U + (1 - a)V\|^2] \le (1 - a)^2 \|e\|^2 + 2a^2\mathbb{E}[\|U\|^2] +
2(1 - a)^2\mathbb{E}[\|V\|^2]$. -/
theorem storm_control_variate_bound {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a : ℝ) (e : H) {U V : Ω → H} (hU : Integrable U μ) (hV : Integrable V μ)
    (hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ) (hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ)
    (hU0 : ∫ ω, U ω ∂μ = 0) (hV0 : ∫ ω, V ω ∂μ = 0) :
    Integrable (fun ω ↦ ‖(1 - a) • e + (a • U ω + (1 - a) • V ω)‖ ^ 2) μ ∧
      ∫ ω, ‖(1 - a) • e + (a • U ω + (1 - a) • V ω)‖ ^ 2 ∂μ ≤
        (1 - a) ^ 2 * ‖e‖ ^ 2 + 2 * a ^ 2 * ∫ ω, ‖U ω‖ ^ 2 ∂μ +
          2 * (1 - a) ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have h1 : Integrable (fun ω ↦ a • U ω) μ := hU.smul a
  have h2 : Integrable (fun ω ↦ (1 - a) • V ω) μ := hV.smul (1 - a)
  let Z : Ω → H := fun ω ↦ a • U ω + (1 - a) • V ω
  have hZ_int : Integrable Z μ := h1.add h2
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    integrable_norm_add_sq h1.aestronglyMeasurable h2.aestronglyMeasurable
      (integrable_norm_smul_sq a hU_sq) (integrable_norm_smul_sq (1 - a) hV_sq)
  have hZ0 : ∫ ω, Z ω ∂μ = 0 := by
    dsimp only [Z]
    rw [integral_add h1 h2, integral_smul, integral_smul, hU0, hV0, smul_zero, smul_zero, add_zero]
  obtain ⟨hint, heq⟩ := integral_norm_const_add_mean_zero_sq ((1 - a) • e) hZ_int hZ_sq hZ0
  refine ⟨hint, ?_⟩
  rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hZ_le := integral_two_sum_le hZ_sq hU_sq hV_sq (2 * a ^ 2) (2 * (1 - a) ^ 2) fun ω ↦ by
    have h := norm_add_sq_le_two (a • U ω) ((1 - a) • V ω)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs] at h
    linarith
  linarith

/-- Integrability and spectral second-moment bound
$\mathbb{E}[\|(\mathbf{A}^\top\mathbf{A}(\xi_a) -
\mathbf{A}^\top\mathbf{R}\mathbf{A})\mathbf{x}\|^2] \le
\bar{\rho}_{\max}^2 \|\mathbf{x}\|_{\mathbf{K}}^2$ for any random binary mask. -/
theorem integrable_and_norm_transpose_randIncidence_sub_sq_le
    {Ξ_a E : Type*} [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E] {n d : ℕ}
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a] {mask : Ξ_a → E × Fin d → ℝ}
    (hmask : IsRandomMask mask) {ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ω_a ↦ ‖(Aᵀ * randIncidence A (mask ω_a) -
      Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2) P_a ∧
    ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) -
      Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2 ∂P_a ≤
      bar_ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  let Y : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x
  let μ_Y : EuclideanSpace ℝ (Fin n × Fin d) :=
    (Aᵀ * expectedMask P_a mask * A).toEuclideanLin x
  have hY_int : Integrable Y P_a :=
    hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x
  have hY_sq_le : ∀ ω_a, ‖Y ω_a‖ ^ 2 ≤
      bar_ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x :=
    fun ω_a ↦ hspec.norm_toEuclideanLin_transpose_randIncidence_sq_le (hmask.2 ω_a) x
  have hY_sq_int : Integrable (fun ω_a ↦ ‖Y ω_a‖ ^ 2) P_a := by
    refine (integrable_const (bar_ρ_max ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hY_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω_a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hY_sq_le ω_a
  let Z : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) := fun ω_a ↦ Y ω_a - μ_Y
  have hZ_int : Integrable Z P_a := hY_int.sub (integrable_const μ_Y)
  have hZ_eq : (fun ω_a ↦ ‖(Aᵀ * randIncidence A (mask ω_a) -
      Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2) = fun ω_a ↦ ‖Z ω_a‖ ^ 2 :=
    funext fun _ ↦ congrArg (‖·‖ ^ 2) (by rw [map_sub, LinearMap.sub_apply])
  have hZ_sq_int : Integrable (fun ω_a ↦ ‖Z ω_a‖ ^ 2) P_a :=
    integrable_norm_sub_sq hY_int.aestronglyMeasurable
      (integrable_const μ_Y).aestronglyMeasurable hY_sq_int (integrable_const _)
  have hZ_mean : ∫ ω_a, Z ω_a ∂P_a = 0 := by
    dsimp only [Z]
    rw [integral_sub hY_int (integrable_const μ_Y),
      hmask.integral_toEuclideanLin_transpose_randIncidence P_a A x, integral_const, probReal_univ,
      one_smul, sub_self]
  obtain ⟨_, hvar_id⟩ := integral_norm_const_add_mean_zero_sq μ_Y hZ_int hZ_sq_int hZ_mean
  rw [show (fun ω_a ↦ ‖μ_Y + Z ω_a‖ ^ 2) = fun ω_a ↦ ‖Y ω_a‖ ^ 2 from
    funext fun _ ↦ congrArg (‖·‖ ^ 2) (add_sub_cancel μ_Y _)] at hvar_id
  have hY_int_le : ∫ ω_a, ‖Y ω_a‖ ^ 2 ∂P_a ≤
      bar_ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
    refine (integral_mono hY_sq_int (integrable_const _) hY_sq_le).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hZ_eq]
  exact ⟨hZ_sq_int, by linarith [sq_nonneg ‖μ_Y‖]⟩

/-! ### 2. Network-Average and Local Primal STORM Momentum Error Recurrences -/

/-- One-step conditional expectation bound for the network-average primal STORM momentum error
$\mathbb{E}[\|\overline{\mathbf{m}}_x^{t+1} - \overline{\nabla \mathbf{f}(\mathbf{x}^{t+1})}\|^2]$.
-/
theorem fspdaStorm_net_mom_err {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hsamp : HasSampleSmoothness P_i L_s stocGrad)
    (hn : 0 < n) (hα : α ≠ 0) (hη : η ≠ 0) (hax0 : 0 < a_x) (hax1 : a_x ≤ 1)
    (s : FspdaStormState E n d) :
    let x_next := s.x - α • s.mx
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
        ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
          netAvg (stackedGrad gradf x_next)‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
      (1 - a_x) ^ 2 * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 +
        (8 * (L_s ^ 2 + L ^ 2) * α ^ 2 / (n : ℝ)) *
          ‖s.mx - lagPrimalGrad α η γ gradf A (expectedMask P_a mask) s.x s.lam‖ ^ 2 +
        32 * (L_s ^ 2 + L ^ 2) * α ^ 2 * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        (32 * (L_s ^ 2 + L ^ 2) * η ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        (32 * (L_s ^ 2 + L ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        2 * a_x ^ 2 * avgVar σ := by
  dsimp only
  let x_next := s.x - α • s.mx
  let e_bar := netAvgMom s.mx - netAvg (stackedGrad gradf s.x)
  let δ : EuclideanSpace ℝ (Fin n × Fin d) → (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin d) :=
    fun x ζ ↦ netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedGrad gradf x)
  have hδ_props : ∀ x, Integrable (δ x) (Measure.pi P_i) ∧
      (∫ ζ, δ x ζ ∂(Measure.pi P_i) = 0) ∧
      Integrable (fun ζ ↦ ‖δ x ζ‖ ^ 2) (Measure.pi P_i) := fun x ↦ by
    let g_sub : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
      fun ζ ↦ stackedStocGrad stocGrad x ζ - stackedGrad gradf x
    have hg_int : Integrable g_sub (Measure.pi P_i) :=
      (hvar.integrable_stackedStocGrad x).sub (integrable_const _)
    have heq : δ x = fun ζ ↦ netAvgCLM n d (g_sub ζ) := funext fun _ ↦ (netAvg_sub _ _).symm
    refine ⟨heq ▸ (netAvgCLM n d).integrable_comp hg_int, ?_, ?_⟩
    · rw [heq, (netAvgCLM n d).integral_comp_comm hg_int,
        hvar.integral_stackedStocGrad_sub_eq_zero x, map_zero]
    · rw [show (fun ζ ↦ ‖δ x ζ‖ ^ 2) = fun ζ ↦ ‖netAvgCLM n d (g_sub ζ)‖ ^ 2 from
        funext fun _ ↦ congrArg (‖·‖ ^ 2) (netAvg_sub _ _).symm]
      exact integrable_norm_sq_comp_clm (netAvgCLM n d) hg_int.aestronglyMeasurable
        (hvar.integrable_norm_stackedStocGrad_sub_sq x)
  let V_bar : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin d) := fun ζ ↦ δ x_next ζ - δ s.x ζ
  have hV_int : Integrable V_bar (Measure.pi P_i) := (hδ_props x_next).1.sub (hδ_props s.x).1
  have hdiff_sq_int : Integrable (fun ζ ↦ ‖V_bar ζ‖ ^ 2) (Measure.pi P_i) :=
    integrable_norm_sub_sq (hδ_props x_next).1.aestronglyMeasurable
      (hδ_props s.x).1.aestronglyMeasurable (hδ_props x_next).2.2 (hδ_props s.x).2.2
  have hdiff_mean : ∫ ζ, V_bar ζ ∂(Measure.pi P_i) = 0 := by
    dsimp only [V_bar]
    rw [integral_sub (hδ_props x_next).1 (hδ_props s.x).1, (hδ_props x_next).2.1,
      (hδ_props s.x).2.1, sub_self]
  obtain ⟨hcv_int, hcv_le⟩ := storm_control_variate_bound a_x e_bar (hδ_props x_next).1 hV_int
    (hδ_props x_next).2.2 hdiff_sq_int (hδ_props x_next).2.1 hdiff_mean
  have hstep_eq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
        netAvg (stackedGrad gradf x_next)‖ ^ 2) =
      fun ω ↦ ‖(1 - a_x) • e_bar + (a_x • δ x_next ω.1 + (1 - a_x) • V_bar ω.1)‖ ^ 2 := by
    ext ω; congr 2
    rw [netAvgMom_storm_step α β η γ a_x a_lam stocGrad hspec.netAvg_toEuclideanLin_transpose s ω.1
      (mask ω.2)]
    dsimp only [e_bar, V_bar, δ, x_next]
    ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hstep_eq, integral_prod _ (hcv_int.comp_fst P_a)]
  simp only [integral_const, probReal_univ, one_smul]
  have hvar_term := hvar.integral_norm_netAvg_stackedStocGrad_sub_sq_le_avgVar hn x_next
  have hdiff_term : ∫ ζ, ‖V_bar ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      2 * ((L_s ^ 2 + L ^ 2) / (n : ℝ)) * ‖x_next - s.x‖ ^ 2 := by
    let g_stoc : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin d) := fun ζ ↦
      netAvg (stackedStocGrad stocGrad x_next ζ) - netAvg (stackedStocGrad stocGrad s.x ζ)
    let d_det : EuclideanSpace ℝ (Fin d) :=
      netAvg (stackedGrad gradf x_next) - netAvg (stackedGrad gradf s.x)
    have hstoc_int : Integrable (fun ζ ↦ ‖g_stoc ζ‖ ^ 2) (Measure.pi P_i) := by
      rw [show (fun ζ ↦ ‖g_stoc ζ‖ ^ 2) = fun ζ ↦ ‖netAvgCLM n d
        (stackedStocGrad stocGrad x_next ζ - stackedStocGrad stocGrad s.x ζ)‖ ^ 2 from
        funext fun _ ↦ congrArg (‖·‖ ^ 2) (netAvg_sub _ _).symm]
      exact integrable_norm_sq_comp_clm (netAvgCLM n d)
        ((hvar.integrable_stackedStocGrad x_next).sub
          (hvar.integrable_stackedStocGrad s.x)).aestronglyMeasurable
        (hsamp.integrable_norm_stackedStocGrad_diff_sq x_next s.x)
    have h1 := integral_two_sum_le hdiff_sq_int hstoc_int (integrable_const (‖d_det‖ ^ 2)) 2 2
      fun ζ ↦ by
        rw [show V_bar ζ = g_stoc ζ - d_det by dsimp only [V_bar, δ, g_stoc, d_det]; abel]
        exact norm_sub_sq_le_two _ _
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, g_stoc] at h1
    have hstoc_le := hsamp.integral_norm_netAvg_stackedStocGrad_diff_sq_le hn x_next s.x
      hvar.measurable_sample
    have hdet_le : ‖d_det‖ ^ 2 ≤ (L ^ 2 / (n : ℝ)) * ‖x_next - s.x‖ ^ 2 := by
      dsimp only [d_det]; rw [← netAvg_sub]
      exact (norm_netAvg_sq_le_inv hn _).trans
        ((mul_le_mul_of_nonneg_left (norm_stackedGrad_diff_sq_le hsmooth x_next s.x)
          (by positivity)).trans_eq (by ring))
    rw [add_div, mul_add, add_mul]
    linarith
  have h1ax_sq : (1 - a_x) ^ 2 ≤ 1 := by nlinarith
  have hxdiff := fspdaStorm_x_diff_sq_le (γ := γ) hsmooth hspec hn hα hη s
  have hcomb : 2 * (1 - a_x) ^ 2 * ∫ ζ, ‖V_bar ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      4 * ((L_s ^ 2 + L ^ 2) / (n : ℝ)) * ‖x_next - s.x‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1ax_sq
      (mul_nonneg (by positivity : 0 ≤ 4 * ((L_s ^ 2 + L ^ 2) / (n : ℝ)))
        (sq_nonneg ‖x_next - s.x‖))
    linarith [mul_le_mul_of_nonneg_left hdiff_term (by positivity : 0 ≤ 2 * (1 - a_x) ^ 2)]
  have hring : 4 * ((L_s ^ 2 + L ^ 2) / (n : ℝ)) *
      (2 * α ^ 2 * ‖s.mx - lagPrimalGrad α η γ gradf A (expectedMask P_a mask) s.x s.lam‖ ^ 2 +
        8 * α ^ 2 * (n : ℝ) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        8 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A s.x s.lam) +
        (8 * α ^ 2 * L ^ 2 + 8 * γ ^ 2 * ρ_max ^ 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x) =
      (8 * (L_s ^ 2 + L ^ 2) * α ^ 2 / (n : ℝ)) *
          ‖s.mx - lagPrimalGrad α η γ gradf A (expectedMask P_a mask) s.x s.lam‖ ^ 2 +
        32 * (L_s ^ 2 + L ^ 2) * α ^ 2 * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        (32 * (L_s ^ 2 + L ^ 2) * η ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        (32 * (L_s ^ 2 + L ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x := by
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hne]; ring
  have hstep_mul := (mul_le_mul_of_nonneg_left hxdiff
    (by positivity : 0 ≤ 4 * ((L_s ^ 2 + L ^ 2) / (n : ℝ)))).trans_eq hring
  have hvar_mul : 2 * a_x ^ 2 * ∫ ζ, ‖δ x_next ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      2 * a_x ^ 2 * avgVar σ :=
    mul_le_mul_of_nonneg_left hvar_term (by positivity : 0 ≤ 2 * a_x ^ 2)
  have hV_final : 2 * (1 - a_x) ^ 2 * ∫ ζ, ‖V_bar ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      (8 * (L_s ^ 2 + L ^ 2) * α ^ 2 / (n : ℝ)) *
          ‖s.mx - lagPrimalGrad α η γ gradf A (expectedMask P_a mask) s.x s.lam‖ ^ 2 +
        32 * (L_s ^ 2 + L ^ 2) * α ^ 2 * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        (32 * (L_s ^ 2 + L ^ 2) * η ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        (32 * (L_s ^ 2 + L ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x :=
    hcomb.trans hstep_mul
  refine hcv_le.trans ?_
  have he_eq : ‖e_bar‖ ^ 2 = ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 := rfl
  linarith

/-- Effective stochastic-and-network smoothness factor
$G := L_s^2 + L^2 + \frac{\gamma^2}{\alpha^2}\bar{\rho}_{\max}^2 +
\frac{\gamma^2}{\alpha^2}\rho_{\max}^2$ appearing in the local primal STORM momentum error bound. -/
def fspdaStormGradFactor (L L_s α γ ρ_max bar_ρ_max : ℝ) : ℝ :=
  L_s ^ 2 + L ^ 2 + (γ ^ 2 / α ^ 2) * bar_ρ_max ^ 2 + (γ ^ 2 / α ^ 2) * ρ_max ^ 2

/-- Definitional unfolding of `fspdaStormGradFactor`. -/
theorem fspdaStormGradFactor_def (L L_s α γ ρ_max bar_ρ_max : ℝ) :
    fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max =
      L_s ^ 2 + L ^ 2 + (γ ^ 2 / α ^ 2) * bar_ρ_max ^ 2 + (γ ^ 2 / α ^ 2) * ρ_max ^ 2 := rfl

/-- Nonnegativity of `fspdaStormGradFactor`. -/
theorem fspdaStormGradFactor_nonneg (L L_s α γ ρ_max bar_ρ_max : ℝ) :
    0 ≤ fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max := by
  rw [fspdaStormGradFactor_def]; positivity

private theorem mom_err_step_scalars {a_x α γ L L_s ρ_min ρ_max bar_ρ_max : ℝ}
    (hα : 0 < α) (hγ0 : 0 ≤ γ) (hρ_min : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max)
    (hbar_pos : 0 < bar_ρ_max) (hax0 : 0 < a_x) (hax1 : a_x ≤ 1)
    (hα_ax : 64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x)
    (hγ_ax : γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2)))) :
    64 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * γ ^ 2 ≤ a_x ∧
      γ * (ρ_min + ρ_max) ≤ 2 ∧
      (1 - γ * ρ_min) ^ 2 ≤ 1 ∧
      α ^ 2 * L ^ 2 ≤ 1 / 4 ∧
      4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * (4 * bar_ρ_max ^ 2 * α ^ 2)) ≤ a_x ^ 3 / 4 := by
  have hρ_pos : 0 < ρ_max := hρ_min.trans_le hρ_le
  have hden_pos : 0 < 64 * (ρ_max ^ 2 + bar_ρ_max ^ 2) := by
    nlinarith [sq_pos_of_pos hρ_pos, sq_pos_of_pos hbar_pos]
  have hγ_sq : 64 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * γ ^ 2 ≤ a_x :=
    (le_div_iff₀' hden_pos).mp
      ((pow_le_pow_left₀ hγ0 hγ_ax 2).trans_eq (Real.sq_sqrt (by positivity)))
  have hγ_rho : γ * ρ_max ≤ 1 / 8 := by
    have h64 : 64 * (γ * ρ_max) ^ 2 ≤ 1 := by nlinarith [hγ_sq, sq_nonneg bar_ρ_max]
    nlinarith
  have hγ_min_nn : 0 ≤ γ * ρ_min := mul_nonneg hγ0 hρ_min.le
  have hγ_min_le : γ * ρ_min ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hρ_le hγ0).trans hγ_rho
  have h4bar : 4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * (4 * bar_ρ_max ^ 2 * α ^ 2)) ≤ a_x ^ 3 / 4 := by
    rw [show 4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * (4 * bar_ρ_max ^ 2 * α ^ 2)) =
      16 * a_x ^ 2 * γ ^ 2 * bar_ρ_max ^ 2 by field_simp [hα.ne']; ring]
    have hbar : 64 * bar_ρ_max ^ 2 * γ ^ 2 ≤ a_x := by nlinarith [sq_nonneg ρ_max, sq_nonneg γ]
    nlinarith [sq_nonneg a_x]
  exact ⟨hγ_sq, by linarith, by nlinarith, by nlinarith [sq_nonneg L_s], h4bar⟩

private theorem mom_err_scalar_combine {a_x α γ L L_s ρ_max bar_ρ_max G E_mx R_rest : ℝ}
    (hα : 0 < α) (hax0 : 0 < a_x) (hax1 : a_x ≤ 1)
    (hα_ax : 64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x)
    (hγ_sq : 64 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * γ ^ 2 ≤ a_x)
    (hG : G = fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max)
    (hE_nn : 0 ≤ E_mx) (hR_nn : 0 ≤ R_rest) :
    ((1 - a_x) ^ 2 + a_x ^ 3 / 4) * E_mx +
        2 * (1 - a_x) ^ 2 * (4 * G * (2 * α ^ 2 * E_mx + R_rest)) ≤
      (1 - 3 * a_x / 4) * E_mx + 8 * G * R_rest := by
  have hG_nn : 0 ≤ G := hG ▸ fspdaStormGradFactor_nonneg L L_s α γ ρ_max bar_ρ_max
  have h16 : 16 * α ^ 2 * G ≤ a_x / 2 := by
    have hs : 16 * α ^ 2 * G =
        16 * (L ^ 2 + L_s ^ 2) * α ^ 2 + 16 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * γ ^ 2 := by
      rw [hG, fspdaStormGradFactor_def]; field_simp [hα.ne']; ring
    linarith
  have h1ax : (1 - a_x) ^ 2 ≤ 1 := by nlinarith
  have hpoly : (1 - a_x) ^ 2 + a_x ^ 3 / 4 + (a_x / 2) * (1 - a_x) ^ 2 ≤ 1 - 3 * a_x / 4 := by
    have hd : (1 - 3 * a_x / 4) - ((1 - a_x) ^ 2 + a_x ^ 3 / 4 + (a_x / 2) * (1 - a_x) ^ 2) =
        (3 * a_x / 4) * (1 - a_x ^ 2) := by ring
    have hsq1 : a_x ^ 2 ≤ 1 := by nlinarith
    linarith [mul_nonneg (by positivity : 0 ≤ 3 * a_x / 4) (sub_nonneg.mpr hsq1)]
  have hE1 : 16 * (1 - a_x) ^ 2 * α ^ 2 * G * E_mx ≤ (a_x / 2) * (1 - a_x) ^ 2 * E_mx :=
    (by ring : 16 * (1 - a_x) ^ 2 * α ^ 2 * G * E_mx =
        (16 * α ^ 2 * G) * ((1 - a_x) ^ 2 * E_mx)) ▸
      (mul_le_mul_of_nonneg_right h16 (mul_nonneg (sq_nonneg _) hE_nn)).trans_eq (by ring)
  have hE2 := mul_le_mul_of_nonneg_right hpoly hE_nn
  have hR1 : 8 * (1 - a_x) ^ 2 * G * R_rest ≤ 8 * G * R_rest :=
    (by ring : 8 * (1 - a_x) ^ 2 * G * R_rest = (1 - a_x) ^ 2 * (8 * G * R_rest)) ▸
      (mul_le_mul_of_nonneg_right h1ax (by positivity)).trans_eq (one_mul _)
  linarith

/-- Sharpened one-step conditional expectation bound for the local primal STORM momentum error
with contraction factor `1 - 3 * a_x / 4`. -/
theorem fspdaStorm_mom_err_tight {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hgvar : HasBoundedGraphVar P_a mask A σ_A)
    (hsamp : HasSampleSmoothness P_i L_s stocGrad)
    (hn : 0 < n) (hα : 0 < α) (hη : η ≠ 0) (hγ0 : 0 ≤ γ) (hax0 : 0 < a_x) (hax1 : a_x ≤ 1)
    (hα_ax : 64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x)
    (hγ_ax : γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))))
    (s : FspdaStormState E n d) :
    let R := expectedMask P_a mask
    let G := fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
        ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
          lagPrimalGrad α η γ gradf A R (s.x - α • s.mx) (s.lam + β • s.mlam)‖ ^ 2
        ∂((Measure.pi P_i).prod P_a) ≤
      (1 - 3 * a_x / 4) * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        4 * a_x ^ 2 * (n : ℝ) * avgVar σ +
        64 * α ^ 2 * (n : ℝ) * G * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2 + 64 * η ^ 2 * G) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2 +
          64 * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) * G) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x := by
  dsimp only
  have hgvar_var := HasBoundedGraphVar.integral_norm_transpose_randIncidence_sub_sq_le hgvar
  have hmask : IsRandomMask mask := (hasBoundedGraphVar_iff.mp hgvar).1
  obtain ⟨hγ_sq, hγ_sum_le, hγ_contr1, hαL, h4bar_coeff⟩ :=
    mom_err_step_scalars hα hγ0 hspec.1 hspec.2.1 hspec.bar_rho_max_pos hax0 hax1 hα_ax hγ_ax
  let R := expectedMask P_a mask; let G := fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max
  let x_next := s.x - α • s.mx; let lam_next := s.lam + β • s.mlam
  let e_mx := s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam
  let Δg : EuclideanSpace ℝ (Fin n × Fin d) → (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun x ζ ↦ stackedStocGrad stocGrad x ζ - stackedGrad gradf x
  let ΔA : EuclideanSpace ℝ (Fin n × Fin d) → Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun x ω_a ↦ (γ / α) • (Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x
  let U : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ Δg x_next ω.1 + ΔA x_next ω.2
  let V : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ (Δg x_next ω.1 - Δg s.x ω.1) + ΔA (x_next - s.x) ω.2
  have hΔg_int : ∀ x, Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ Δg x ω.1)
      ((Measure.pi P_i).prod P_a) :=
    fun x ↦ ((hvar.integrable_stackedStocGrad x).sub (integrable_const _)).comp_fst P_a
  have hΔg_sq_int : ∀ x, Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ ‖Δg x ω.1‖ ^ 2)
      ((Measure.pi P_i).prod P_a) :=
    fun x ↦ (hvar.integrable_norm_stackedStocGrad_sub_sq x).comp_fst P_a
  have hΔg_mean : ∀ x, ∫ ω, Δg x ω.1 ∂((Measure.pi P_i).prod P_a) = 0 := fun x ↦ by
    rw [integral_prod _ (hΔg_int x)]; simp only [integral_const, probReal_univ, one_smul]
    exact hvar.integral_stackedStocGrad_sub_eq_zero x
  have hΔA_base_int : ∀ x, Integrable (ΔA x) P_a := fun x ↦ by
    have heq : (fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x) =
        fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x -
          (Aᵀ * R * A).toEuclideanLin x :=
      funext fun _ ↦ by rw [map_sub, LinearMap.sub_apply]
    have hb : Integrable (fun ω_a ↦
        (Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x) P_a := by
      rw [heq]
      exact (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).sub
        (integrable_const _)
    exact hb.smul (γ / α)
  have hΔA_int : ∀ x, Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ ΔA x ω.2)
      ((Measure.pi P_i).prod P_a) := fun x ↦ (hΔA_base_int x).comp_snd (Measure.pi P_i)
  have hΔA_sq_int : ∀ x, Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ ‖ΔA x ω.2‖ ^ 2)
      ((Measure.pi P_i).prod P_a) := fun x ↦
    (integrable_norm_smul_sq (γ / α)
      (integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec x).1).comp_snd
      (Measure.pi P_i)
  have hΔA_mean : ∀ x, ∫ ω, ΔA x ω.2 ∂((Measure.pi P_i).prod P_a) = 0 := fun x ↦ by
    rw [integral_prod_symm _ (hΔA_int x)]
    simp only [integral_const, probReal_univ, one_smul, ΔA]
    have heq : (fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x) =
        fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x -
          (Aᵀ * R * A).toEuclideanLin x :=
      funext fun _ ↦ by rw [map_sub, LinearMap.sub_apply]
    rw [integral_smul, heq,
      integral_sub (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x)
        (integrable_const _),
      hmask.integral_toEuclideanLin_transpose_randIncidence P_a A x, integral_const, probReal_univ,
      one_smul, sub_self, smul_zero]
  have hU_int : Integrable U ((Measure.pi P_i).prod P_a) := (hΔg_int x_next).add (hΔA_int x_next)
  have hVg_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ Δg x_next ω.1 - Δg s.x ω.1)
      ((Measure.pi P_i).prod P_a) := (hΔg_int x_next).sub (hΔg_int s.x)
  have hV_int : Integrable V ((Measure.pi P_i).prod P_a) := hVg_int.add (hΔA_int (x_next - s.x))
  have hU_sq_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) ((Measure.pi P_i).prod P_a) :=
    integrable_norm_add_sq (hΔg_int x_next).aestronglyMeasurable
      (hΔA_int x_next).aestronglyMeasurable (hΔg_sq_int x_next) (hΔA_sq_int x_next)
  have hV_sq_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) ((Measure.pi P_i).prod P_a) :=
    integrable_norm_add_sq hVg_int.aestronglyMeasurable
      (hΔA_int (x_next - s.x)).aestronglyMeasurable
      (integrable_norm_sub_sq (hΔg_int x_next).aestronglyMeasurable
        (hΔg_int s.x).aestronglyMeasurable (hΔg_sq_int x_next) (hΔg_sq_int s.x))
      (hΔA_sq_int (x_next - s.x))
  have hU_mean : ∫ ω, U ω ∂((Measure.pi P_i).prod P_a) = 0 := by
    dsimp only [U]
    rw [integral_add (hΔg_int x_next) (hΔA_int x_next), hΔg_mean x_next, hΔA_mean x_next, add_zero]
  have hV_mean : ∫ ω, V ω ∂((Measure.pi P_i).prod P_a) = 0 := by
    dsimp only [V]
    rw [integral_add hVg_int (hΔA_int (x_next - s.x)),
      integral_sub (hΔg_int x_next) (hΔg_int s.x), hΔg_mean x_next, hΔg_mean s.x,
      hΔA_mean (x_next - s.x), sub_self, add_zero]
  obtain ⟨_, hcv_le⟩ := storm_control_variate_bound a_x e_mx hU_int hV_int hU_sq_int hV_sq_int
    hU_mean hV_mean
  have hstep_eq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
        lagPrimalGrad α η γ gradf A R x_next lam_next‖ ^ 2) =
      fun ω ↦ ‖(1 - a_x) • e_mx + (a_x • U ω + (1 - a_x) • V ω)‖ ^ 2 := by
    ext ω; congr 2; rw [fspdaStormStep_mx]
    dsimp only [e_mx, U, V, Δg, ΔA, x_next, lam_next]
    simp only [stocLagPrimalGrad_def, lagPrimalGrad_def, map_sub, map_add, map_smul,
      LinearMap.sub_apply]
    ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hU_bound : 2 * a_x ^ 2 * ∫ ω, ‖U ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
      4 * a_x ^ 2 * (n : ℝ) * avgVar σ +
        (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        (a_x ^ 3 / 4) * ‖e_mx‖ ^ 2 := by
    have hU_split := integral_two_sum_le hU_sq_int (hΔg_sq_int x_next) (hΔA_sq_int x_next) 2 2
      fun _ ↦ norm_add_sq_le_two _ _
    have hg_le : ∫ ω, ‖Δg x_next ω.1‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤ (n : ℝ) * avgVar σ := by
      rw [integral_prod _ (hΔg_sq_int x_next)]
      simp only [integral_const, probReal_univ, one_smul, mul_avgVar_eq_sum hn σ]
      exact hvar.integral_norm_stackedStocGrad_sub_sq_le x_next
    let u₁ := (1 - γ • (Aᵀ * R * A)).toEuclideanLin s.x
    let u₂ := -(η • dualTrackVec α η gradf A s.x s.lam)
    let u₃ := -(α • (stackedGrad gradf s.x - stackedGrad gradf (oneTensor n (netAvg s.x))))
    let u₄ := -(α • e_mx)
    have hf_int := fun u ↦ (integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec u).1
    have hA_four := integral_four_sum_le (hf_int x_next) (hf_int u₁) (hf_int u₂) (hf_int u₃)
      (hf_int u₄) fun ω_a ↦ by
        have hx_eq : x_next = u₁ + u₂ + u₃ + u₄ := by
          dsimp only [x_next, u₁, u₂, u₃, u₄, e_mx]
          rw [fspdaStorm_primal_step_decomp hα.ne' hη γ gradf A R s]; abel
        rw [hx_eq, map_add, map_add, map_add]; exact norm_add_four_sq_le _ _ _ _
    have hu₁_le : ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin u₁‖ ^ 2
        ∂P_a ≤
        σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x := by
      refine (hgvar_var u₁).trans ?_
      have hc1 := (hspec.weightedNormSq_one_sub_smul_lap_le_sq hγ0 hγ_sum_le s.x).trans
        (mul_le_mul_of_nonneg_right hγ_contr1
          (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) s.x))
      rw [one_mul] at hc1; exact mul_le_mul_of_nonneg_left hc1 (sq_nonneg σ_A)
    have hu₂_le : ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin u₂‖ ^ 2
        ∂P_a ≤
        σ_A ^ 2 * (η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A s.x s.lam)) := by
      refine (hgvar_var u₂).trans ?_; dsimp only [u₂]
      rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul]
    have hu₃_le : ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin u₃‖ ^ 2
        ∂P_a ≤
        (σ_A ^ 2 / 4) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x := by
      refine (hgvar_var u₃).trans ?_; dsimp only [u₃]
      rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul]
      have hm2 := ((mul_le_mul_of_nonneg_left
        ((weightedNormSq_consensusMat_le_norm_sq n d _).trans
          (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x)) (sq_nonneg α)).trans_eq
        (mul_assoc (α ^ 2) (L ^ 2) _).symm).trans (mul_le_mul_of_nonneg_right hαL
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) s.x))
      exact (mul_le_mul_of_nonneg_left hm2 (sq_nonneg σ_A)).trans_eq (by ring)
    have hu₄_le : ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin u₄‖ ^ 2
        ∂P_a ≤
        bar_ρ_max ^ 2 * (α ^ 2 * ‖e_mx‖ ^ 2) := by
      refine (integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec u₄).2.trans ?_
      dsimp only [u₄]; rw [matWeightedNormSq_neg, ContinuousLinearMap.weightedNormSq_smul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d e_mx) (sq_nonneg α))
        (sq_nonneg bar_ρ_max)
    have hΔA_le : ∫ ω, ‖ΔA x_next ω.2‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
        (γ ^ 2 / α ^ 2) *
          (5 * σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
            4 * σ_A ^ 2 * η ^ 2 *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
                (dualTrackVec α η gradf A s.x s.lam) +
            4 * bar_ρ_max ^ 2 * α ^ 2 * ‖e_mx‖ ^ 2) := by
      rw [integral_prod_symm _ (hΔA_sq_int x_next)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [show (fun ω_a ↦ ‖ΔA x_next ω_a‖ ^ 2) = fun ω_a ↦ (γ ^ 2 / α ^ 2) *
        ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x_next‖ ^ 2 from
        funext fun _ ↦ by
          dsimp only [ΔA]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow],
        integral_const_mul]
      dsimp only [R] at hu₁_le hu₂_le hu₃_le hu₄_le ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4bar : 4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * 4 * bar_ρ_max ^ 2 * α ^ 2) * ‖e_mx‖ ^ 2 ≤
        (a_x ^ 3 / 4) * ‖e_mx‖ ^ 2 :=
      (by ring : 4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * 4 * bar_ρ_max ^ 2 * α ^ 2) * ‖e_mx‖ ^ 2 =
          (4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * (4 * bar_ρ_max ^ 2 * α ^ 2))) * ‖e_mx‖ ^ 2) ▸
        mul_le_mul_of_nonneg_right h4bar_coeff (sq_nonneg ‖e_mx‖)
    have hmul_U := mul_le_mul_of_nonneg_left hU_split (by positivity : 0 ≤ 2 * a_x ^ 2)
    have hmul_g := mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ 4 * a_x ^ 2)
    have hmul_A := (mul_le_mul_of_nonneg_left hΔA_le (by positivity : 0 ≤ 4 * a_x ^ 2)).trans_eq
      (by ring : 4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) *
            (5 * σ_A ^ 2 *
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
              4 * σ_A ^ 2 * η ^ 2 *
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
                  (dualTrackVec α η gradf A s.x s.lam) +
              4 * bar_ρ_max ^ 2 * α ^ 2 * ‖e_mx‖ ^ 2)) =
          (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
            (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
                (dualTrackVec α η gradf A s.x s.lam) +
            4 * a_x ^ 2 * ((γ ^ 2 / α ^ 2) * 4 * bar_ρ_max ^ 2 * α ^ 2) * ‖e_mx‖ ^ 2)
    linarith
  have hV_bound : ∫ ω, ‖V ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤ 4 * G * ‖x_next - s.x‖ ^ 2 := by
    let v₁ : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
      fun ω ↦ stackedStocGrad stocGrad x_next ω.1 - stackedStocGrad stocGrad s.x ω.1
    let v₂ : EuclideanSpace ℝ (Fin n × Fin d) := -(stackedGrad gradf x_next - stackedGrad gradf s.x)
    let v₃ : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
      fun ω ↦ (γ / α) • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin (x_next - s.x)
    let v₄ : EuclideanSpace ℝ (Fin n × Fin d) :=
      -((γ / α) • (Aᵀ * R * A).toEuclideanLin (x_next - s.x))
    have hv₁_int : Integrable (fun ω ↦ ‖v₁ ω‖ ^ 2) ((Measure.pi P_i).prod P_a) :=
      (hsamp.integrable_norm_stackedStocGrad_diff_sq x_next s.x).comp_fst P_a
    have hv₃_pw : ∀ ω_a,
        ‖(γ / α) • (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin (x_next - s.x)‖ ^ 2 ≤
          (γ ^ 2 / α ^ 2) * bar_ρ_max ^ 2 * ‖x_next - s.x‖ ^ 2 := fun ω_a ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hspec.norm_toEuclideanLin_transpose_randIncidence_sq_le (hmask.2 ω_a) _).trans
          (mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d _)
            (sq_nonneg bar_ρ_max)))
        (by positivity)
    have hv₃_base_int : Integrable (fun ω_a ↦
        ‖(γ / α) • (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin (x_next - s.x)‖ ^ 2) P_a := by
      refine (integrable_const ((γ ^ 2 / α ^ 2) * bar_ρ_max ^ 2 * ‖x_next - s.x‖ ^ 2)).mono'
        (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
          ((hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A
            (x_next - s.x)).smul (γ / α)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω_a ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hv₃_pw ω_a
    have hv₃_int : Integrable (fun ω ↦ ‖v₃ ω‖ ^ 2) ((Measure.pi P_i).prod P_a) :=
      hv₃_base_int.comp_snd (Measure.pi P_i)
    have hmono := integral_four_sum_le hV_sq_int hv₁_int (integrable_const (‖v₂‖ ^ 2)) hv₃_int
      (integrable_const (‖v₄‖ ^ 2)) fun ω ↦ by
        rw [show V ω = v₁ ω + v₂ + v₃ ω + v₄ by
          dsimp only [V, Δg, ΔA, v₁, v₂, v₃, v₄]
          simp only [map_sub, LinearMap.sub_apply, smul_sub]; abel]
        exact norm_add_four_sq_le _ _ _ _
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    have hv₁_le : ∫ ω, ‖v₁ ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤ L_s ^ 2 * ‖x_next - s.x‖ ^ 2 := by
      rw [integral_prod _ hv₁_int]; dsimp only [v₁]
      simp only [integral_const, probReal_univ, one_smul]
      exact hsamp.integral_norm_stackedStocGrad_diff_sq_le x_next s.x
    have hv₂_le : ‖v₂‖ ^ 2 ≤ L ^ 2 * ‖x_next - s.x‖ ^ 2 := by
      dsimp only [v₂]; rw [norm_neg]; exact norm_stackedGrad_diff_sq_le hsmooth x_next s.x
    have hv₃_le : ∫ ω, ‖v₃ ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
        (γ ^ 2 / α ^ 2) * bar_ρ_max ^ 2 * ‖x_next - s.x‖ ^ 2 := by
      rw [integral_prod_symm _ hv₃_int]; dsimp only [v₃]
      simp only [integral_const, probReal_univ, one_smul]
      refine (integral_mono hv₃_base_int (integrable_const _) hv₃_pw).trans_eq ?_
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hv₄_le : ‖v₄‖ ^ 2 ≤ (γ ^ 2 / α ^ 2) * ρ_max ^ 2 * ‖x_next - s.x‖ ^ 2 := by
      dsimp only [v₄]; rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hspec.norm_toEuclideanLin_lap_sq_le _).trans
          (mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d _)
            (sq_nonneg ρ_max)))
        (by positivity)
    exact hmono.trans (by dsimp only [G]; rw [fspdaStormGradFactor_def]; linarith)
  have hG_nn : 0 ≤ G := fspdaStormGradFactor_nonneg L L_s α γ ρ_max bar_ρ_max
  have hxdiff := fspdaStorm_x_diff_sq_le (γ := γ) hsmooth hspec hn hα.ne' hη s
  let R_rest := 8 * α ^ 2 * (n : ℝ) * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
    8 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
      (dualTrackVec α η gradf A s.x s.lam) +
    (8 * α ^ 2 * L ^ 2 + 8 * γ ^ 2 * ρ_max ^ 2) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x
  have hR_nn : 0 ≤ R_rest := by
    have hKv := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d)
      (dualTrackVec α η gradf A s.x s.lam)
    have hKx := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) s.x
    dsimp only [R_rest]; positivity
  have hV_mul : 2 * (1 - a_x) ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
      2 * (1 - a_x) ^ 2 * (4 * G * (2 * α ^ 2 * ‖e_mx‖ ^ 2 + R_rest)) :=
    (mul_le_mul_of_nonneg_left
      (hV_bound.trans (mul_le_mul_of_nonneg_left hxdiff (by positivity)))
      (by positivity)).trans_eq (by dsimp only [e_mx, R, R_rest]; ring)
  have hcomb := mom_err_scalar_combine hα hax0 hax1 hα_ax hγ_sq (rfl : G = _)
    (sq_nonneg ‖e_mx‖) hR_nn
  rw [hstep_eq]
  refine hcv_le.trans ?_
  calc (1 - a_x) ^ 2 * ‖e_mx‖ ^ 2 + 2 * a_x ^ 2 * ∫ ω, ‖U ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a) +
          2 * (1 - a_x) ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂((Measure.pi P_i).prod P_a)
      ≤ (1 - a_x) ^ 2 * ‖e_mx‖ ^ 2 +
          (4 * a_x ^ 2 * (n : ℝ) * avgVar σ +
            (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
            (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
                (dualTrackVec α η gradf A s.x s.lam) +
            (a_x ^ 3 / 4) * ‖e_mx‖ ^ 2) +
          2 * (1 - a_x) ^ 2 * (4 * G * (2 * α ^ 2 * ‖e_mx‖ ^ 2 + R_rest)) :=
        add_le_add (add_le_add le_rfl hU_bound) hV_mul
    _ = 4 * a_x ^ 2 * (n : ℝ) * avgVar σ +
          (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
          (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
              (dualTrackVec α η gradf A s.x s.lam) +
          (((1 - a_x) ^ 2 + a_x ^ 3 / 4) * ‖e_mx‖ ^ 2 +
            2 * (1 - a_x) ^ 2 * (4 * G * (2 * α ^ 2 * ‖e_mx‖ ^ 2 + R_rest))) := by ring
    _ ≤ 4 * a_x ^ 2 * (n : ℝ) * avgVar σ +
          (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
          (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
              (dualTrackVec α η gradf A s.x s.lam) +
          ((1 - 3 * a_x / 4) * ‖e_mx‖ ^ 2 + 8 * G * R_rest) := add_le_add le_rfl hcomb
    _ = _ := by dsimp only [R_rest, e_mx, R, G]; ring

/-- One-step conditional expectation bound for the local primal STORM momentum error
$\mathbb{E}[\|\mathbf{m}_x^{t+1} - \nabla_{\mathbf{x}}\mathcal{L}(\mathbf{x}^{t+1},
\bm{\lambda}^{t+1})\|^2]$. -/
theorem fspdaStorm_mom_err {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L L_s f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hgvar : HasBoundedGraphVar P_a mask A σ_A)
    (hsamp : HasSampleSmoothness P_i L_s stocGrad)
    (hn : 0 < n) (hα : 0 < α) (hη : η ≠ 0) (hγ0 : 0 ≤ γ) (hax0 : 0 < a_x) (hax1 : a_x ≤ 1)
    (hα_ax : 64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x)
    (hγ_ax : γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))))
    (s : FspdaStormState E n d) :
    let R := expectedMask P_a mask
    let G := fspdaStormGradFactor L L_s α γ ρ_max bar_ρ_max
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
        ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
          lagPrimalGrad α η γ gradf A R (s.x - α • s.mx) (s.lam + β • s.mlam)‖ ^ 2
        ∂((Measure.pi P_i).prod P_a) ≤
      (1 - a_x / 4) * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        4 * a_x ^ 2 * (n : ℝ) * avgVar σ +
        64 * α ^ 2 * (n : ℝ) * G * ‖globalGrad gradf (netAvg s.x)‖ ^ 2 +
        (16 * a_x ^ 2 * η ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2 + 64 * η ^ 2 * G) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        (20 * a_x ^ 2 * γ ^ 2 * σ_A ^ 2 / α ^ 2 +
          64 * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2) * G) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x := by
  refine (fspdaStorm_mom_err_tight hsmooth hspec hvar hgvar hsamp hn hα hη hγ0 hax0 hax1
    hα_ax hγ_ax s).trans ?_
  linarith [mul_nonneg hax0.le
    (sq_nonneg ‖s.mx - lagPrimalGrad α η γ gradf A (expectedMask P_a mask) s.x s.lam‖)]

end Papers.arxiv_2410_18774

end
