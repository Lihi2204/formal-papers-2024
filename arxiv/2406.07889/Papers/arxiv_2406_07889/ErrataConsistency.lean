module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2406_07889.DeviationBounds
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.KernelEstimator
import Papers.arxiv_2406_07889.LimitingODE
import Papers.arxiv_2406_07889.LinearSDE
import Papers.arxiv_2406_07889.MultiplierSmoothness

/-!
# Counterexamples for Uniform Consistency Without Uniform Lipschitz Regularity

Formal counterexamples on canonical bifractional Brownian motion and Duhamel SDE carriers showing
that uniform $L^2(P)$ consistency of `kernelEstimatorProd` on `[1 / 2, 3 / 2] ⊂ (0, 2)` fails
whenever the multiplier class omits a uniform Lipschitz bound `L₁`: both over the union
`⋃_{L₁ > 0} IsInThetaClass 0 1 L₁` of Lipschitz multipliers with unbounded Lipschitz constant and
over the class `{θ | Measurable θ ∧ ∀ s, |θ s| ≤ 1}` of `1`-bounded measurable multipliers.

## Main declarations

* `Papers.«arxiv-2406.07889».boxcarKernel`,
  `Papers.«arxiv-2406.07889».boxcarKernel_neg`,
  `Papers.«arxiv-2406.07889».isOrderKernel_zero_boxcarKernel`, and
  `Papers.«arxiv-2406.07889».isOrderKernel_one_boxcarKernel`: the symmetric compactly supported
  boxcar kernel `(1 / 2) * 1_{[-1, 1]}` of order `0` and `1`.
* `Papers.«arxiv-2406.07889».not_tendsto_sSup_mse_unbounded_lipschitz`: failure of uniform
  $L^2(P)$ consistency over `{θ | ∃ L₁ > 0, IsInThetaClass 0 1 L₁ θ}` when `L₁` is not fixed.
* `Papers.«arxiv-2406.07889».not_tendsto_sSup_mse_bounded_without_lipschitz`: failure of uniform
  $L^2(P)$ consistency over `{θ | Measurable θ ∧ ∀ s, |θ s| ≤ 1}` without uniform Lipschitz
  regularity.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 4, condition `(A₁)` and
  Theorem 4.1 (equation (4.2), p. 7).

## Formalization notes

* Corresponds to Item 3 in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Explicit symmetric boxcar kernel witness -/

/-- Symmetric boxcar smoothing kernel `(1 / 2) * 1_{[-1, 1]}` supported on `[-1, 1]`. -/
noncomputable def boxcarKernel : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))

/-- Definitional unfolding of `boxcarKernel`. -/
theorem boxcarKernel_def :
    boxcarKernel = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
  rfl

/-- Evaluation lemma for `boxcarKernel`. -/
@[simp, grind =]
theorem boxcarKernel_apply (u : ℝ) :
    boxcarKernel u = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) u := by
  rfl

/-- `boxcarKernel` is even: `boxcarKernel (-u) = boxcarKernel u`. -/
theorem boxcarKernel_neg : (fun u : ℝ ↦ boxcarKernel (-u)) = boxcarKernel := by
  ext u
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · have hneg : -u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp [boxcarKernel_apply, hu, hneg]
  · have hneg : -u ∉ Icc (-1 : ℝ) 1 := fun hm ↦ hu ⟨by linarith [hm.2], by linarith [hm.1]⟩
    simp [boxcarKernel_apply, hu, hneg]

/-- `boxcarKernel` is an order-`0` compactly supported kernel on `[-1, 1]`. -/
theorem isOrderKernel_zero_boxcarKernel : IsOrderKernel 0 (-1) 1 boxcarKernel := by
  rw [isOrderKernel_iff, isCompactKernel_iff, boxcarKernel_def]
  refine ⟨⟨by norm_num, by norm_num, measurable_const.indicator measurableSet_Icc,
    ⟨1 / 2, fun u ↦ ?_⟩, fun u hu ↦ ?_, ?_⟩, fun j hj ↦ ?_⟩
  · by_cases hu : u ∈ Icc (-1 : ℝ) 1 <;> simp [hu]
  · by_contra hmem
    exact hu (by simp [hmem])
  · have hcongr :
        EqOn ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)))
          (fun _ ↦ (1 / 2 : ℝ)) (uIcc (-1) 1) := fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      simp [hu]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · simp at hj

/-- `boxcarKernel` is an order-`1` compactly supported kernel on `[-1, 1]`. -/
theorem isOrderKernel_one_boxcarKernel : IsOrderKernel 1 (-1) 1 boxcarKernel := by
  rw [isOrderKernel_iff]
  refine ⟨isOrderKernel_zero_boxcarKernel.isCompactKernel, fun j hj ↦ ?_⟩
  obtain rfl : j = 1 := by
    have hmem := Finset.mem_Icc.mp hj
    omega
  have hsupp : ∀ u : ℝ, u ∉ Icc (-1 : ℝ) 1 → u ^ 1 * boxcarKernel u = 0 := fun u hu ↦ by
    simp [boxcarKernel_apply, hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : EqOn (fun u : ℝ ↦ u ^ 1 * boxcarKernel u) (fun u : ℝ ↦ u / 2) (uIcc (-1) 1) :=
    fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      dsimp only
      rw [boxcarKernel_apply, Set.indicator_of_mem hu]
      ring
  rw [intervalIntegral.integral_congr hcongr]
  have hP : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 4) (u / 2) u := fun u _ ↦ by
    simpa using ((hasDerivAt_pow 2 u).div_const 4).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (continuous_id.div_const 2).continuousOn.intervalIntegrable]
  norm_num

/-! ### High-frequency bias lower bound and uniform MSE upper bound -/

private lemma exists_of_eventually_nhdsWithin_Ioi {Q : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, Q ε) :
    ∃ ε > 0, Q ε := by
  rw [Filter.Eventually, mem_nhdsWithin] at h
  obtain ⟨U, hU_open, h0U, hUQ⟩ := h
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  refine ⟨δ / 2, half_pos hδ_pos, hUQ ⟨hball ?_, half_pos hδ_pos⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
  exact half_lt_self hδ_pos

private lemma exists_uniform_mse_bound_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    {H K ε φ : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφε : 0 < φ) (hφε_lt : φ < 1 / 4) :
    ∃ R : ℝ, ∀ {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
      Measurable θ → (∀ s : ℝ, |θ s| ≤ 1) → IsLinearBifbmSDESolution 1 ε 2 θ W P X →
      ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2),
        ∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ t ω -
          multiplierFlux 1 θ t) ^ 2 ∂P ≤ R := by
  have _hprob := hW.isProbabilityMeasure
  have hGc := isOrderKernel_zero_boxcarKernel.isCompactKernel
  have hT : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨Cmax, _, hCmax⟩ := exists_integral_sSup_sub_limitingODE_sq_le hH0 hK0 hK1 hHK hW
  obtain ⟨Cvar, _, hCvar⟩ :=
    variance_wienerIntegralL2_kernel_le (T := 2) hH0 hH1 hK0 hK1 hHK
      (by norm_num : (0 : ℝ) < 1 / 4) hGc
  let G₁ : ℝ := ∫ u : ℝ, |boxcarKernel u|
  let C₁ : ℝ := G₁ ^ 2 * Cmax * Real.exp 4 * (2 : ℝ) ^ (2 * H * K) + 1
  let B₂ : ℝ := (G₁ + 1) * Real.exp 2
  refine ⟨3 * (C₁ * ε ^ 2 + B₂ ^ 2 + Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))),
    fun {θ X} hθ_meas hθ_bdd hX t ht ↦ ?_⟩
  have hlo_t : 1 / 4 ≤ t + φ * (-1) := by linarith [ht.1]
  have hhi_t : t + φ * 1 ≤ 2 := by linarith [ht.2]
  have hlo_0 : 0 ≤ t + φ * (-1) := by linarith [hlo_t]
  have hODE_cont : ContinuousOn (limitingODE 1 θ) (Icc 0 2) :=
    limitingODE_continuousOn hT hθ_meas.aestronglyMeasurable fun s _ ↦ hθ_bdd s
  have hf_meas : AEStronglyMeasurable (fun τ : ℝ ↦ boxcarKernel ((τ - t) / φ) * θ τ)
      (volume.restrict (Icc 0 2)) :=
    ((hGc.measurable.comp ((measurable_id.sub_const t).div_const φ)).mul
      hθ_meas).aestronglyMeasurable
  have hf_bdd : ∀ τ ∈ Icc (0 : ℝ) 2, |boxcarKernel ((τ - t) / φ) * θ τ| ≤ 1 / 2 := fun τ _ ↦ by
    rw [abs_mul]
    have hG_le : |boxcarKernel ((τ - t) / φ)| ≤ 1 / 2 := by
      by_cases hm : (τ - t) / φ ∈ Icc (-1 : ℝ) 1 <;> simp [boxcarKernel_apply, hm]
    simpa only [mul_one] using mul_le_mul hG_le (hθ_bdd τ) (abs_nonneg _) (by norm_num)
  have hf_int : IntervalIntegrable (fun τ : ℝ ↦ boxcarKernel ((τ - t) / φ) * θ τ) volume 0 2 :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hf_meas hf_bdd
  let term₁ : Ω → ℝ := fun ω ↦
    φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * (θ τ * (X τ ω - limitingODE 1 θ τ))
  let term₂ : ℝ :=
    (φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * multiplierFlux 1 θ τ) -
      multiplierFlux 1 θ t
  let Z : Lp ℝ 2 P :=
    hW.wienerIntegralL2 (2 : ℝ).toNNReal (toTimeLp (2 : ℝ).toNNReal
      (fun τ ↦ boxcarKernel ((τ - t) / φ)))
  let term₃ : Ω → ℝ := fun ω ↦ φ⁻¹ * ε * Z ω
  have h_ae_decomp :
      (fun ω ↦ kernelEstimatorProd hW 2 θ X boxcarKernel ε φ t ω - multiplierFlux 1 θ t) =ᵐ[P]
        fun ω ↦ term₁ ω + term₂ + term₃ ω := by
    filter_upwards [hX.ae_continuousOn] with ω hX_cont
    have hX_int := hf_int.mul_continuousOn (by rw [uIcc_of_le hT]; exact hX_cont)
    have hODE_int := hf_int.mul_continuousOn (by rw [uIcc_of_le hT]; exact hODE_cont)
    have hsplit_int :
        (∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * (θ τ * X τ ω)) =
          (∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * (θ τ * (X τ ω - limitingODE 1 θ τ))) +
            ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * multiplierFlux 1 θ τ := by
      have hsub := intervalIntegral.integral_sub hX_int hODE_int
      have hcongr1 :
          (∫ τ in (0 : ℝ)..2, (boxcarKernel ((τ - t) / φ) * θ τ) * X τ ω -
              (boxcarKernel ((τ - t) / φ) * θ τ) * limitingODE 1 θ τ) =
            ∫ τ in (0 : ℝ)..2,
              boxcarKernel ((τ - t) / φ) * (θ τ * (X τ ω - limitingODE 1 θ τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ by ring
      have hcongr2 :
          (∫ τ in (0 : ℝ)..2, (boxcarKernel ((τ - t) / φ) * θ τ) * X τ ω) =
            ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * (θ τ * X τ ω) :=
        intervalIntegral.integral_congr fun τ _ ↦ by ring
      have hcongr3 :
          (∫ τ in (0 : ℝ)..2, (boxcarKernel ((τ - t) / φ) * θ τ) * limitingODE 1 θ τ) =
            ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - t) / φ) * multiplierFlux 1 θ τ :=
        intervalIntegral.integral_congr fun τ _ ↦ by rw [multiplierFlux_apply]; ring
      linarith [hsub, hcongr1, hcongr2, hcongr3]
    rw [kernelEstimatorProd_apply, linearSDEStochIntegral_apply, hsplit_int]
    dsimp only [term₁, term₂, term₃, Z]
    ring
  have hterm1_meas : AEStronglyMeasurable term₁ P := by
    have hbase : AEStronglyMeasurable
        (fun ω ↦ ∫ τ in (0 : ℝ)..2,
          (boxcarKernel ((τ - t) / φ) * θ τ) * (X τ ω - limitingODE 1 θ τ)) P :=
      aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hT hf_meas hf_bdd
        (fun τ hτ ↦ (hX.aemeasurable τ hτ).sub_const _)
        (hX.ae_continuousOn.mono fun ω hω ↦ hω.sub hODE_cont)
    have hcongr : term₁ = fun ω ↦
        φ⁻¹ * ∫ τ in (0 : ℝ)..2,
          (boxcarKernel ((τ - t) / φ) * θ τ) * (X τ ω - limitingODE 1 θ τ) := by
      ext ω
      dsimp only [term₁]
      congr 1
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hcongr]
    exact hbase.const_mul φ⁻¹
  let S : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ ↦ |X s ω - limitingODE 1 θ s|) '' Icc 0 2)
  have hS := hCmax hT zero_le_one hθ_meas.aestronglyMeasurable (fun s _ ↦ hθ_bdd s) hX
  have hmaps : MapsTo (fun u : ℝ ↦ t + φ * u) (Icc (-1) 1) (Icc 0 2) := fun u hu ↦
    ⟨hlo_0.trans (by nlinarith [hu.1]),
     (by nlinarith [hu.2] : t + φ * u ≤ t + φ * 1).trans hhi_t⟩
  have haff : Measurable (fun u : ℝ ↦ t + φ * u) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have haff_cont : Continuous (fun u : ℝ ↦ t + φ * u) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hterm1_abs_ae : ∀ᵐ ω ∂P, |term₁ ω| ≤ G₁ * S ω := by
    filter_upwards [hX.ae_continuousOn] with ω hX_cont
    have hbdd_S : BddAbove ((fun s : ℝ ↦ |X s ω - limitingODE 1 θ s|) '' Icc 0 2) :=
      (isCompact_Icc.image_of_continuousOn (hX_cont.sub hODE_cont).abs).bddAbove
    dsimp only [term₁]
    rw [intervalIntegral_kernel_mul_eq hGc hφε hlo_0 hhi_t]
    let g : ℝ → ℝ := (Icc (-1) 1).indicator
      (fun u ↦ θ (t + φ * u) * (X (t + φ * u) ω - limitingODE 1 θ (t + φ * u)))
    have hg_meas : AEStronglyMeasurable g volume := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Icc]
      exact (hθ_meas.comp haff).aestronglyMeasurable.mul
        (((hX_cont.sub hODE_cont).comp haff_cont.continuousOn hmaps).aestronglyMeasurable
          measurableSet_Icc)
    have hg_bdd : ∀ u ∈ Icc (-1 : ℝ) 1, |g u| ≤ S ω := fun u hu ↦ by
      dsimp only [g]
      rw [Set.indicator_of_mem hu, abs_mul]
      simpa only [one_mul] using mul_le_mul (hθ_bdd (t + φ * u))
        (le_csSup hbdd_S ⟨t + φ * u, hmaps hu, rfl⟩) (abs_nonneg _) zero_le_one
    have hGg_int : Integrable (fun u : ℝ ↦ boxcarKernel u * g u) volume :=
      hGc.integrable_mul_of_bdd hg_meas hg_bdd
    have hcongr_g :
        (fun u : ℝ ↦ boxcarKernel u *
            (θ (t + φ * u) * (X (t + φ * u) ω - limitingODE 1 θ (t + φ * u)))) =
          fun u : ℝ ↦ boxcarKernel u * g u := by
      ext u
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · simp [g, hu]
      · simp [g, hu]
    rw [hcongr_g]
    have hpt : ∀ u : ℝ, ‖boxcarKernel u * g u‖ ≤ S ω * |boxcarKernel u| := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · calc |boxcarKernel u| * |g u| ≤ |boxcarKernel u| * S ω :=
            mul_le_mul_of_nonneg_left (hg_bdd u hu) (abs_nonneg _)
          _ = S ω * |boxcarKernel u| := mul_comm _ _
      · rw [hGc.eq_zero_of_notMem_Icc hu, abs_zero, zero_mul, mul_zero]
    calc |∫ u : ℝ, boxcarKernel u * g u|
        = ‖∫ u : ℝ, boxcarKernel u * g u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : ℝ, ‖boxcarKernel u * g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, S ω * |boxcarKernel u| :=
          integral_mono hGg_int.norm (hGc.integrable.abs.const_mul _) hpt
      _ = G₁ * S ω := by rw [integral_const_mul]; dsimp only [G₁]; ring
  have hterm1_sq_ae : ∀ᵐ ω ∂P, (term₁ ω) ^ 2 ≤ G₁ ^ 2 * (S ω) ^ 2 := by
    filter_upwards [hterm1_abs_ae] with ω hω
    calc (term₁ ω) ^ 2 = |term₁ ω| ^ 2 := (sq_abs _).symm
      _ ≤ (G₁ * S ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
      _ = G₁ ^ 2 * (S ω) ^ 2 := by ring
  have hterm1_sq_int : Integrable (fun ω ↦ (term₁ ω) ^ 2) P := by
    refine (hS.2.1.const_mul (G₁ ^ 2)).mono' (hterm1_meas.pow 2) ?_
    filter_upwards [hterm1_sq_ae] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hterm1_memLp : MemLp term₁ 2 P :=
    (memLp_two_iff_integrable_sq hterm1_meas).mpr hterm1_sq_int
  have hterm1_int_le : ∫ ω, (term₁ ω) ^ 2 ∂P ≤ C₁ * ε ^ 2 := by
    calc ∫ ω, (term₁ ω) ^ 2 ∂P
        ≤ ∫ ω, G₁ ^ 2 * (S ω) ^ 2 ∂P :=
          integral_mono_ae hterm1_sq_int (hS.2.1.const_mul _) hterm1_sq_ae
      _ = G₁ ^ 2 * ∫ ω, (S ω) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ G₁ ^ 2 * (Cmax * Real.exp (2 * 1 * 2) * ε ^ 2 * (2 : ℝ) ^ (2 * H * K)) :=
          mul_le_mul_of_nonneg_left hS.2.2 (sq_nonneg _)
      _ = (G₁ ^ 2 * Cmax * Real.exp 4 * (2 : ℝ) ^ (2 * H * K)) * ε ^ 2 := by
          norm_num; ring
      _ ≤ C₁ * ε ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (sq_nonneg ε)
  have hflux_bdd : ∀ τ ∈ Icc (0 : ℝ) 2, |multiplierFlux 1 θ τ| ≤ Real.exp 2 := fun τ hτ ↦ by
    rw [multiplierFlux_apply, abs_mul]
    have hexp_le : Real.exp (1 * τ) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith [hτ.2])
    have hode : |limitingODE 1 θ τ| ≤ Real.exp 2 :=
      (limitingODE_bound hτ fun s _ ↦ hθ_bdd s).trans
        (by simpa only [abs_one, one_mul] using hexp_le)
    simpa only [one_mul] using mul_le_mul (hθ_bdd τ) hode (abs_nonneg _) zero_le_one
  have hterm2_le : |term₂| ≤ B₂ := by
    dsimp only [term₂]
    rw [intervalIntegral_kernel_mul_eq hGc hφε hlo_0 hhi_t]
    let j_ind : ℝ → ℝ := (Icc (-1) 1).indicator (fun u ↦ multiplierFlux 1 θ (t + φ * u))
    have hj_meas : AEStronglyMeasurable j_ind volume := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Icc]
      have hflux_eq : (fun u : ℝ ↦ multiplierFlux 1 θ (t + φ * u)) =
          fun u : ℝ ↦ θ (t + φ * u) * limitingODE 1 θ (t + φ * u) :=
        funext fun _ ↦ multiplierFlux_apply _ _ _
      rw [hflux_eq]
      exact (hθ_meas.comp haff).aestronglyMeasurable.mul
        ((hODE_cont.comp haff_cont.continuousOn hmaps).aestronglyMeasurable measurableSet_Icc)
    have hj_bdd : ∀ u ∈ Icc (-1 : ℝ) 1, |j_ind u| ≤ Real.exp 2 := fun u hu ↦ by
      dsimp only [j_ind]
      rw [Set.indicator_of_mem hu]
      exact hflux_bdd _ (hmaps hu)
    have hGj_int : Integrable (fun u : ℝ ↦ boxcarKernel u * j_ind u) volume :=
      hGc.integrable_mul_of_bdd hj_meas hj_bdd
    have hcongr_j :
        (fun u : ℝ ↦ boxcarKernel u * multiplierFlux 1 θ (t + φ * u)) =
          fun u : ℝ ↦ boxcarKernel u * j_ind u := by
      ext u
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · simp [j_ind, hu]
      · simp [j_ind, hu]
    have hint_j_le : |∫ u : ℝ, boxcarKernel u * multiplierFlux 1 θ (t + φ * u)| ≤
        G₁ * Real.exp 2 := by
      rw [hcongr_j]
      have hpt : ∀ u : ℝ, ‖boxcarKernel u * j_ind u‖ ≤ Real.exp 2 * |boxcarKernel u| := fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hu : u ∈ Icc (-1 : ℝ) 1
        · calc |boxcarKernel u| * |j_ind u| ≤ |boxcarKernel u| * Real.exp 2 :=
              mul_le_mul_of_nonneg_left (hj_bdd u hu) (abs_nonneg _)
            _ = Real.exp 2 * |boxcarKernel u| := mul_comm _ _
        · rw [hGc.eq_zero_of_notMem_Icc hu, abs_zero, zero_mul, mul_zero]
      calc |∫ u : ℝ, boxcarKernel u * j_ind u|
          = ‖∫ u : ℝ, boxcarKernel u * j_ind u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u : ℝ, ‖boxcarKernel u * j_ind u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, Real.exp 2 * |boxcarKernel u| :=
            integral_mono hGj_int.norm (hGc.integrable.abs.const_mul _) hpt
        _ = G₁ * Real.exp 2 := by rw [integral_const_mul]; dsimp only [G₁]; ring
    have ht_mem : t ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |(∫ u : ℝ, boxcarKernel u * multiplierFlux 1 θ (t + φ * u)) - multiplierFlux 1 θ t|
        ≤ |∫ u : ℝ, boxcarKernel u * multiplierFlux 1 θ (t + φ * u)| + |multiplierFlux 1 θ t| :=
          abs_sub _ _
      _ ≤ G₁ * Real.exp 2 + Real.exp 2 := add_le_add hint_j_le (hflux_bdd t ht_mem)
      _ = B₂ := by dsimp only [B₂]; ring
  have hterm2_memLp : MemLp (fun _ : Ω ↦ term₂) 2 P := memLp_const term₂
  have hterm2_int_le : ∫ _ : Ω, term₂ ^ 2 ∂P ≤ B₂ ^ 2 := by
    have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans hterm2_le
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      ← sq_abs term₂]
    exact pow_le_pow_left₀ (abs_nonneg _) hterm2_le 2
  have hterm3_memLp : MemLp term₃ 2 P := (Lp.memLp Z).const_mul (φ⁻¹ * ε)
  have hZ_var : ∫ ω, (Z ω) ^ 2 ∂P = Var[Z; P] := by
    have hvar := variance_eq_sub (Lp.memLp Z)
    have hmean : ∫ ω, Z ω ∂P = 0 :=
      hW.integral_wienerIntegralL2_eq_zero hH0 hK0 hK1 hHK (2 : ℝ).toNNReal _
    rw [hmean, zero_pow two_ne_zero, sub_zero] at hvar
    simpa only [Pi.pow_apply] using hvar.symm
  have hZ_var_le : Var[Z; P] ≤ Cvar * (φ ^ 2 + φ ^ (2 * H * K)) := by
    have h2 : ((2 : ℝ).toNNReal : ℝ) = 2 := Real.coe_toNNReal 2 (by norm_num)
    exact hCvar hW hφε hlo_t hhi_t
  have hterm3_int_le : ∫ ω, (term₃ ω) ^ 2 ∂P ≤ Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
    have hsq_eq : (fun ω ↦ (term₃ ω) ^ 2) = fun ω ↦ (φ⁻¹ * ε) ^ 2 * (Z ω) ^ 2 :=
      funext fun ω ↦ by dsimp only [term₃]; ring
    rw [hsq_eq, integral_const_mul, hZ_var]
    calc (φ⁻¹ * ε) ^ 2 * Var[Z; P]
        ≤ (φ⁻¹ * ε) ^ 2 * (Cvar * (φ ^ 2 + φ ^ (2 * H * K))) :=
          mul_le_mul_of_nonneg_left hZ_var_le (sq_nonneg _)
      _ = Cvar * (ε ^ 2 * (φ⁻¹ ^ 2 * φ ^ 2) + ε ^ 2 * (φ⁻¹ ^ 2 * φ ^ (2 * H * K))) := by ring
      _ = Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
          have h1 : φ⁻¹ ^ 2 * φ ^ 2 = 1 := by field_simp [hφε.ne']
          have h2 : φ⁻¹ ^ 2 * φ ^ (2 * H * K) = φ ^ (2 * H * K - 2) := by
            rw [inv_pow, ← Real.rpow_natCast φ 2, ← Real.rpow_neg hφε.le, ← Real.rpow_add hφε]
            congr 1; ring
          rw [h1, h2, mul_one]
  have hsum_memLp : MemLp (fun ω ↦ term₁ ω + term₂ + term₃ ω) 2 P :=
    (hterm1_memLp.add hterm2_memLp).add hterm3_memLp
  have h_sq_ae :
      (fun ω ↦ (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ t ω - multiplierFlux 1 θ t) ^ 2) =ᵐ[P]
        fun ω ↦ (term₁ ω + term₂ + term₃ ω) ^ 2 :=
    h_ae_decomp.mono fun ω hω ↦ congrArg (· ^ 2) hω
  have h_le_3 : ∀ ω : Ω,
      (term₁ ω + term₂ + term₃ ω) ^ 2 ≤ 3 * ((term₁ ω) ^ 2 + term₂ ^ 2 + (term₃ ω) ^ 2) :=
    fun ω ↦ by nlinarith [sq_nonneg (term₁ ω - term₂), sq_nonneg (term₂ - term₃ ω),
      sq_nonneg (term₃ ω - term₁ ω)]
  have h12_int : Integrable (fun ω ↦ (term₁ ω) ^ 2 + term₂ ^ 2) P :=
    hterm1_memLp.integrable_sq.add hterm2_memLp.integrable_sq
  have hint_sum3 : Integrable (fun ω ↦ 3 * ((term₁ ω) ^ 2 + term₂ ^ 2 + (term₃ ω) ^ 2)) P :=
    (h12_int.add hterm3_memLp.integrable_sq).const_mul 3
  calc ∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ t ω - multiplierFlux 1 θ t) ^ 2 ∂P
      = ∫ ω, (term₁ ω + term₂ + term₃ ω) ^ 2 ∂P := integral_congr_ae h_sq_ae
    _ ≤ ∫ ω, 3 * ((term₁ ω) ^ 2 + term₂ ^ 2 + (term₃ ω) ^ 2) ∂P :=
        integral_mono hsum_memLp.integrable_sq hint_sum3 h_le_3
    _ = 3 * ((∫ ω, (term₁ ω) ^ 2 ∂P) + (∫ _ : Ω, term₂ ^ 2 ∂P) + ∫ ω, (term₃ ω) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add h12_int hterm3_memLp.integrable_sq,
          integral_add hterm1_memLp.integrable_sq hterm2_memLp.integrable_sq]
    _ ≤ 3 * (C₁ * ε ^ 2 + B₂ ^ 2 + Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))) := by
        gcongr

private lemma exists_high_freq_cosine_mse_lb {Ω : Type*} [MeasurableSpace Ω]
    {H K ε φ : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφε : 0 < φ) (hφε_lt : φ < 1 / 4) :
    ∃ (L₁ : ℝ) (θ : ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < L₁ ∧ IsInThetaClass 0 1 L₁ θ ∧ IsLinearBifbmSDESolution 1 ε 2 θ W P X ∧
      (1 / 16 : ℝ) ≤
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ t ω -
            multiplierFlux 1 θ t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2)) := by
  have _hprob := hW.isProbabilityMeasure
  have hGc := isOrderKernel_zero_boxcarKernel.isCompactKernel
  let n : ℕ := Nat.ceil (12 * Real.exp 2 * (1 + φ) / φ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn_ge : 12 * Real.exp 2 * (1 + φ) / φ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let θ : ℝ → ℝ := fun s ↦ Real.cos ((n : ℝ) * (s - 1))
  have hθ_cont : Continuous θ :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hθ_bdd : ∀ s : ℝ, |θ s| ≤ 1 := fun s ↦ Real.abs_cos_le_one _
  have hθ_class : IsInThetaClass 0 1 (n : ℝ) θ := by
    rw [isInThetaClass_iff]
    refine ⟨hθ_bdd, fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun x y ↦ ?_⟩
    simp only [iteratedDeriv_zero]
    have hlip : LipschitzWith (Real.toNNReal (n : ℝ)) θ := by
      refine lipschitzWith_of_nnNorm_deriv_le (by dsimp only [θ]; fun_prop) fun r ↦ ?_
      have hd : deriv θ r = -((n : ℝ) * Real.sin ((n : ℝ) * (r - 1))) := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * (s - 1)) (n : ℝ) r := by
          simpa using ((hasDerivAt_id r).sub_const 1).const_mul (n : ℝ)
        exact ((Real.hasDerivAt_cos _).comp r h1).deriv.trans (by ring)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        Real.coe_toNNReal _ hn_pos.le, hd, abs_neg, abs_mul, abs_of_pos hn_pos]
      exact mul_le_of_le_one_right hn_pos.le (Real.abs_sin_le_one _)
    have hdist := hlip.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hn_pos.le] at hdist
  let X : ℝ → Ω → ℝ := linearBifbmSDESolution 1 ε θ W
  have hX_sol : IsLinearBifbmSDESolution 1 ε 2 θ W P X :=
    isLinearBifbmSDESolution_linearBifbmSDESolution (by norm_num) hθ_cont.aestronglyMeasurable
      (fun s _ ↦ hθ_bdd s) hW
  have hODE_cont : ContinuousOn (limitingODE 1 θ) (Icc 0 2) :=
    limitingODE_continuousOn (by norm_num) hθ_cont.aestronglyMeasurable fun s _ ↦ hθ_bdd s
  let M_W : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ |W s ω|) '' Icc 0 2)
  have hMW_memLp : MemLp M_W 2 P :=
    (memLp_two_iff_integrable_sq (hW.aestronglyMeasurable_sSup_abs_Icc 2)).mpr
      (hW.integrable_sSup_abs_Icc_sq hH0 hK0 hK1 hHK 2)
  have hMW_int : Integrable M_W P := hMW_memLp.integrable one_le_two
  have hmean_X (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 2) :
      ∫ ω, X τ ω ∂P = limitingODE 1 θ τ := by
    have hsub := integral_sub_limitingODE_sq_le hH0 hK0 (by norm_num : (0 : ℝ) ≤ 2) zero_le_one
      hθ_cont.aestronglyMeasurable (fun s _ ↦ hθ_bdd s) hW hX_sol τ hτ
    have hdiff_int : Integrable (fun ω ↦ X τ ω - limitingODE 1 θ τ) P :=
      hsub.1.integrable one_le_two
    have hdu := eq_duhamel_of_isLinearBifbmSDESolution (by norm_num : (0 : ℝ) ≤ 2)
      hθ_cont.aestronglyMeasurable (fun s _ ↦ hθ_bdd s) hW hX_sol
    have hae_eq : (fun ω ↦ X τ ω - limitingODE 1 θ τ) =ᵐ[P] fun ω ↦
        ε * W τ.toNNReal ω +
          ε * ∫ s in (0 : ℝ)..τ, θ s * Real.exp (∫ r in s..τ, θ r) * W s.toNNReal ω := by
      filter_upwards [hdu] with ω hω
      rw [hω τ hτ, linearBifbmSDESolution_apply]
      ring
    let g : ℝ → ℝ := fun s ↦ θ s * Real.exp (∫ r in s..τ, θ r)
    have hg_cont : ContinuousOn g (Icc 0 τ) := by
      refine (hθ_cont.continuousOn.mono (Icc_subset_Icc_right hτ.2)).mul ?_
      have hdiv_eq : EqOn (fun s ↦ Real.exp (∫ r in s..τ, θ r))
          (fun s ↦ limitingODE 1 θ τ / limitingODE 1 θ s) (Icc 0 τ) :=
        fun s _ ↦ by
          dsimp only
          rw [limitingODE_apply, limitingODE_apply, one_mul, one_mul, ← Real.exp_sub,
            intervalIntegral.integral_interval_sub_left
              (hθ_cont.intervalIntegrable 0 τ) (hθ_cont.intervalIntegrable 0 s)]
      exact (continuousOn_const.div (hODE_cont.mono (Icc_subset_Icc_right hτ.2)) fun s _ ↦
        (limitingODE_pos zero_lt_one θ s).ne').congr hdiv_eq
    have hg_bdd : ∀ s ∈ Icc 0 τ, |g s| ≤ Real.exp 2 := fun s hs ↦ by
      dsimp only [g]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hint_le : ∫ r in s..τ, θ r ≤ 2 := by
        have habs := abs_integral_le_mul_of_bdd hs.2 fun r _ ↦ hθ_bdd r
        linarith [(abs_le.mp habs).2, hs.1, hτ.2]
      calc |θ s| * Real.exp (∫ r in s..τ, θ r) ≤ 1 * Real.exp 2 :=
            mul_le_mul (hθ_bdd s) (Real.exp_le_exp.mpr hint_le) (Real.exp_pos _).le zero_le_one
        _ = Real.exp 2 := one_mul _
    have hint_dom_ae :
        ∀ᵐ ω ∂P, ‖∫ s in (0 : ℝ)..τ, g s * W s.toNNReal ω‖ ≤ Real.exp 2 * τ * M_W ω := by
      filter_upwards [hW.ae_continuous] with ω hWc
      rw [Real.norm_eq_abs]
      have hbdd_W : BddAbove ((fun s : ℝ≥0 ↦ |W s ω|) '' Icc 0 2) :=
        (isCompact_Icc.image_of_continuousOn (hWc.abs.continuousOn)).bddAbove
      have hg_uIcc : ContinuousOn g (uIcc 0 τ) := by rwa [uIcc_of_le hτ.1]
      calc |∫ s in (0 : ℝ)..τ, g s * W s.toNNReal ω|
          ≤ ∫ s in (0 : ℝ)..τ, |g s * W s.toNNReal ω| :=
            intervalIntegral.abs_integral_le_integral_abs hτ.1
        _ ≤ ∫ _ in (0 : ℝ)..τ, Real.exp 2 * M_W ω :=
            intervalIntegral.integral_mono_on hτ.1
              (hg_uIcc.mul
                ((hWc.comp continuous_real_toNNReal).continuousOn)).abs.intervalIntegrable
              intervalIntegrable_const fun s hs ↦ by
                rw [abs_mul]
                exact mul_le_mul (hg_bdd s hs)
                  (le_csSup hbdd_W ⟨s.toNNReal,
                    ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hτ.2)⟩, rfl⟩)
                  (abs_nonneg _) (by positivity)
        _ = Real.exp 2 * τ * M_W ω := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            ring
    have hint_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..τ, g s * W s.toNNReal ω) P :=
      (hMW_int.const_mul _).mono'
        (aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hτ.1
          (hg_cont.aestronglyMeasurable measurableSet_Icc) hg_bdd
          (fun s _ ↦ hW.aemeasurable _)
          (hW.ae_continuous.mono fun ω hWc ↦
            (hWc.comp continuous_real_toNNReal).continuousOn))
        hint_dom_ae
    have hint_mean : ∫ ω, (∫ s in (0 : ℝ)..τ, g s * W s.toNNReal ω) ∂P = 0 := by
      have hg_int : IntervalIntegrable g volume 0 τ := by
        have hg_uIcc : ContinuousOn g (uIcc 0 τ) := by rwa [uIcc_of_le hτ.1]
        exact hg_uIcc.intervalIntegrable
      let R_n : ℕ → Ω → ℝ := fun m ω ↦
        ∑ k ∈ Finset.range (2 ^ m),
          (∫ s in dyadicNode τ m k..dyadicNode τ m (k + 1), g s) *
            W (dyadicNode τ m k).toNNReal ω
      have hRn_meas (m : ℕ) : AEStronglyMeasurable (R_n m) P :=
        Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          ((hW.aemeasurable _).aestronglyMeasurable.const_mul _)
      have hRn_tend : ∀ᵐ ω ∂P,
          Tendsto (fun m ↦ R_n m ω) atTop (𝓝 (∫ s in (0 : ℝ)..τ, g s * W s.toNNReal ω)) := by
        filter_upwards [hW.ae_continuous] with ω hWc
        have ht := tendsto_dyadicRiemannSum hτ.1 hg_int hg_bdd
          (hWc.comp continuous_real_toNNReal).continuousOn
        simpa only [Function.comp_apply] using ht
      have hRn_abs : ∀ m : ℕ, ∀ᵐ ω ∂P, ‖R_n m ω‖ ≤ Real.exp 2 * τ * M_W ω := by
        intro m
        filter_upwards [hW.ae_continuous] with ω hWc
        have hbdd_W : BddAbove ((fun s : ℝ≥0 ↦ |W s ω|) '' Icc 0 2) :=
          (isCompact_Icc.image_of_continuousOn (hWc.abs.continuousOn)).bddAbove
        rw [Real.norm_eq_abs]
        calc |R_n m ω|
            ≤ ∑ k ∈ Finset.range (2 ^ m),
                |(∫ s in dyadicNode τ m k..dyadicNode τ m (k + 1), g s) *
                  W (dyadicNode τ m k).toNNReal ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (2 ^ m),
                (∫ _ in dyadicNode τ m k..dyadicNode τ m (k + 1), Real.exp 2) * M_W ω := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk' : k < 2 ^ m := Finset.mem_range.mp hk
              have hle := dyadicNode_mono hτ.1 m k.le_succ
              have hk_mem := dyadicNode_mem_Icc hτ.1 m hk'.le
              have hk1_mem := dyadicNode_mem_Icc hτ.1 m hk'
              have hW_le : |W (dyadicNode τ m k).toNNReal ω| ≤ M_W ω :=
                le_csSup hbdd_W ⟨(dyadicNode τ m k).toNNReal,
                  ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr (hk_mem.2.trans hτ.2)⟩, rfl⟩
              have hg_sub : IntervalIntegrable g volume (dyadicNode τ m k)
                  (dyadicNode τ m (k + 1)) :=
                hg_int.mono_set (by
                  rw [uIcc_of_le hle, uIcc_of_le hτ.1]
                  exact Icc_subset_Icc hk_mem.1 hk1_mem.2)
              have hint_le : |∫ s in dyadicNode τ m k..dyadicNode τ m (k + 1), g s| ≤
                  ∫ _ in dyadicNode τ m k..dyadicNode τ m (k + 1), Real.exp 2 :=
                (intervalIntegral.abs_integral_le_integral_abs hle).trans
                  (intervalIntegral.integral_mono_on hle hg_sub.abs
                    intervalIntegrable_const fun s hs ↦
                      hg_bdd s ⟨hk_mem.1.trans hs.1, hs.2.trans hk1_mem.2⟩)
              have hint_nn : 0 ≤ ∫ _ in dyadicNode τ m k..dyadicNode τ m (k + 1), Real.exp 2 := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                exact mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos 2).le
              rw [abs_mul]
              exact mul_le_mul hint_le hW_le (abs_nonneg _) hint_nn
          _ = (∑ k ∈ Finset.range (2 ^ m),
                ∫ _ in dyadicNode τ m k..dyadicNode τ m (k + 1), Real.exp 2) * M_W ω :=
              (Finset.sum_mul _ _ _).symm
          _ = Real.exp 2 * τ * M_W ω := by
              have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ m) fun k _ ↦
                intervalIntegrable_const (μ := volume) (a := dyadicNode τ m k)
                  (b := dyadicNode τ m (k + 1)) (c := Real.exp 2)
              rw [dyadicNode_zero, dyadicNode_two_pow] at hsum
              rw [hsum, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
              ring
      have ht := tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp 2 * τ * M_W ω)
        hRn_meas (hMW_int.const_mul _) hRn_abs hRn_tend
      have hRn0 (m : ℕ) : ∫ ω, R_n m ω ∂P = 0 := by
        dsimp only [R_n]
        rw [integral_finsetSum _ fun k _ ↦ (hW.integrable_eval _).const_mul _]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [integral_const_mul, hW.integral_eval, mul_zero]
      exact tendsto_nhds_unique (ht.congr fun m ↦ hRn0 m) tendsto_const_nhds
    have hdiff0 : ∫ ω, (X τ ω - limitingODE 1 θ τ) ∂P = 0 := by
      rw [integral_congr_ae hae_eq,
        integral_add ((hW.integrable_eval _).const_mul _) (hint_int.const_mul ε),
        integral_const_mul, hW.integral_eval, mul_zero, zero_add, integral_const_mul,
        hint_mean, mul_zero]
    have hX_int : Integrable (fun ω ↦ X τ ω) P :=
      (hdiff_int.add (integrable_const (limitingODE 1 θ τ))).congr
        (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
    rw [integral_sub hX_int (integrable_const _), integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_eq_zero] at hdiff0
    exact hdiff0
  have hbias_lb :
      1 / 4 ≤ |∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
        multiplierFlux 1 θ 1) ∂P| := by
    have hJ1 : 1 / 3 ≤ multiplierFlux 1 θ 1 := by
      rw [multiplierFlux_apply, limitingODE_apply]
      have hθ1 : θ 1 = 1 := by simp [θ]
      have hint_ge : -1 ≤ ∫ s in (0 : ℝ)..1, θ s := by
        have habs := abs_integral_le_mul_of_bdd zero_le_one fun s _ ↦ hθ_bdd s
        linarith [(abs_le.mp habs).1]
      have hexp_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hexp_neg1 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) hexp_le3
      rw [hθ1, one_mul, one_mul]
      exact hexp_neg1.trans (Real.exp_le_exp.mpr hint_ge)
    have hint_ibp :
        |φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ| ≤
          1 / 12 := by
      rw [intervalIntegral_kernel_mul_eq hGc hφε (by linarith) (by linarith)]
      have hsupp : ∀ u : ℝ, u ∉ Icc (-1 : ℝ) 1 →
          boxcarKernel u * multiplierFlux 1 θ (1 + φ * u) = 0 := fun u hu ↦ by
        simp [boxcarKernel_apply, hu]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hcongr :
          EqOn (fun u : ℝ ↦ boxcarKernel u * multiplierFlux 1 θ (1 + φ * u))
            (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.cos ((n : ℝ) * φ * u) *
              limitingODE 1 θ (1 + φ * u))) (uIcc (-1) 1) := by
        intro u hu
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        dsimp only
        rw [boxcarKernel_apply, Set.indicator_of_mem hu, multiplierFlux_apply]
        dsimp only [θ]
        have harg : (n : ℝ) * (1 + φ * u - 1) = (n : ℝ) * φ * u := by ring
        rw [harg]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      let u_fn : ℝ → ℝ := fun u ↦ limitingODE 1 θ (1 + φ * u)
      let v_fn : ℝ → ℝ := fun u ↦ Real.sin ((n : ℝ) * φ * u) / ((n : ℝ) * φ)
      have hmaps : MapsTo (fun r : ℝ ↦ 1 + φ * r) (Icc (-1) 1) (Icc 0 2) := fun r hr ↦
        ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      have hu_deriv : ∀ u ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt u_fn (φ * θ (1 + φ * u) * u_fn u) u := by
        intro u _
        have haff : HasDerivAt (fun r : ℝ ↦ 1 + φ * r) φ u := by
          simpa using ((hasDerivAt_id u).const_mul φ).const_add (1 : ℝ)
        have hode := (hasDerivAt_limitingODE_of_continuous 1 hθ_cont (1 + φ * u)).comp u haff
        refine hode.congr_deriv ?_
        rw [multiplierFlux_apply]
        dsimp only [u_fn]
        ring
      have hv_deriv : ∀ u ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt v_fn (Real.cos ((n : ℝ) * φ * u)) u := by
        intro u _
        have hlin : HasDerivAt (fun r : ℝ ↦ (n : ℝ) * φ * r) ((n : ℝ) * φ) u := by
          simpa using (hasDerivAt_id u).const_mul ((n : ℝ) * φ)
        have hsin := (Real.hasDerivAt_sin ((n : ℝ) * φ * u)).comp u hlin
        have hnφ : (n : ℝ) * φ ≠ 0 := by positivity
        refine (hsin.div_const ((n : ℝ) * φ)).congr_deriv ?_
        field_simp [hnφ]
      have hu_cont : ContinuousOn u_fn (Icc (-1) 1) :=
        hODE_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          hmaps
      have hv_cont : Continuous v_fn :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _
      have hup_cont : ContinuousOn (fun u ↦ φ * θ (1 + φ * u) * u_fn u) (Icc (-1) 1) :=
        ((continuous_const.mul (hθ_cont.comp
          (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn).mul hu_cont
      have hup_int : IntervalIntegrable (fun u ↦ φ * θ (1 + φ * u) * u_fn u) volume (-1) 1 :=
        (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] :
          ContinuousOn (fun u ↦ φ * θ (1 + φ * u) * u_fn u) (uIcc (-1) 1)).intervalIntegrable
      have hv'_int : IntervalIntegrable (fun u ↦ Real.cos ((n : ℝ) * φ * u)) volume (-1) 1 :=
        (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hup_int
        hv'_int
      have hmul_comm :
          (∫ u in (-1 : ℝ)..1, Real.cos ((n : ℝ) * φ * u) * u_fn u) =
            ∫ u in (-1 : ℝ)..1, u_fn u * Real.cos ((n : ℝ) * φ * u) :=
        intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
      rw [hmul_comm, hibp]
      have hu_bdd : ∀ u ∈ Icc (-1 : ℝ) 1, |u_fn u| ≤ Real.exp 2 := fun u hu ↦ by
        have hexp_le : Real.exp (1 * (1 + φ * u)) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith [(hmaps hu).2])
        exact (limitingODE_bound (hmaps hu) fun s _ ↦ hθ_bdd s).trans
          (by simpa only [abs_one, one_mul] using hexp_le)
      have hv_bdd : ∀ u : ℝ, |v_fn u| ≤ 1 / ((n : ℝ) * φ) := fun u ↦ by
        dsimp only [v_fn]
        rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) * φ)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      have hbd_term : |u_fn 1 * v_fn 1 - u_fn (-1) * v_fn (-1)| ≤
          2 * Real.exp 2 / ((n : ℝ) * φ) := by
        calc |u_fn 1 * v_fn 1 - u_fn (-1) * v_fn (-1)|
            ≤ |u_fn 1 * v_fn 1| + |u_fn (-1) * v_fn (-1)| := abs_sub _ _
          _ = |u_fn 1| * |v_fn 1| + |u_fn (-1)| * |v_fn (-1)| := by rw [abs_mul, abs_mul]
          _ ≤ Real.exp 2 * (1 / ((n : ℝ) * φ)) + Real.exp 2 * (1 / ((n : ℝ) * φ)) :=
              add_le_add
                (mul_le_mul (hu_bdd 1 ⟨by norm_num, le_rfl⟩) (hv_bdd 1) (abs_nonneg _)
                  (by positivity))
                (mul_le_mul (hu_bdd (-1) ⟨le_rfl, by norm_num⟩) (hv_bdd (-1)) (abs_nonneg _)
                  (by positivity))
          _ = 2 * Real.exp 2 / ((n : ℝ) * φ) := by ring
      have hint_term :
          |∫ u in (-1 : ℝ)..1, (φ * θ (1 + φ * u) * u_fn u) * v_fn u| ≤
            2 * Real.exp 2 / (n : ℝ) := by
        have hint_prod :
            IntervalIntegrable (fun u ↦ (φ * θ (1 + φ * u) * u_fn u) * v_fn u)
              volume (-1) 1 :=
          hup_int.mul_continuousOn hv_cont.continuousOn
        calc |∫ u in (-1 : ℝ)..1, (φ * θ (1 + φ * u) * u_fn u) * v_fn u|
            ≤ ∫ u in (-1 : ℝ)..1, |(φ * θ (1 + φ * u) * u_fn u) * v_fn u| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (-1 : ℝ)..1, Real.exp 2 / (n : ℝ) := by
              refine intervalIntegral.integral_mono_on (by norm_num) hint_prod.abs
                intervalIntegrable_const fun u hu ↦ ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hφε]
              have h1 : φ * |θ (1 + φ * u)| * |u_fn u| * |v_fn u| ≤
                  φ * 1 * Real.exp 2 * (1 / ((n : ℝ) * φ)) :=
                mul_le_mul
                  (mul_le_mul (mul_le_mul_of_nonneg_left (hθ_bdd _) hφε.le)
                    (hu_bdd u hu) (abs_nonneg _) (by positivity))
                  (hv_bdd u) (abs_nonneg _) (by positivity)
              have h2 : φ * 1 * Real.exp 2 * (1 / ((n : ℝ) * φ)) = Real.exp 2 / (n : ℝ) := by
                field_simp [hφε.ne', hn_pos.ne']
              linarith
          _ = 2 * Real.exp 2 / (n : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htot :
          |(u_fn 1 * v_fn 1 - u_fn (-1) * v_fn (-1)) -
              ∫ u in (-1 : ℝ)..1, (φ * θ (1 + φ * u) * u_fn u) * v_fn u| ≤
            2 * Real.exp 2 * (1 + φ) / ((n : ℝ) * φ) := by
        calc |(u_fn 1 * v_fn 1 - u_fn (-1) * v_fn (-1)) -
                ∫ u in (-1 : ℝ)..1, (φ * θ (1 + φ * u) * u_fn u) * v_fn u|
            ≤ |u_fn 1 * v_fn 1 - u_fn (-1) * v_fn (-1)| +
                |∫ u in (-1 : ℝ)..1, (φ * θ (1 + φ * u) * u_fn u) * v_fn u| := abs_sub _ _
          _ ≤ 2 * Real.exp 2 / ((n : ℝ) * φ) + 2 * Real.exp 2 / (n : ℝ) :=
              add_le_add hbd_term hint_term
          _ = 2 * Real.exp 2 * (1 + φ) / ((n : ℝ) * φ) := by
              field_simp [hn_pos.ne', hφε.ne']
      have hdiv_le : 2 * Real.exp 2 * (1 + φ) / ((n : ℝ) * φ) ≤ 1 / 6 := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ hφε).mp hn_ge
        nlinarith
      linarith
    have hmean_est :
        ∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
            multiplierFlux 1 θ 1) ∂P =
          (φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ) -
            multiplierFlux 1 θ 1 := by
      let K_fn : ℝ → ℝ := fun τ ↦ boxcarKernel ((τ - 1) / φ) * θ τ
      have hK_meas : AEStronglyMeasurable K_fn (volume.restrict (Icc 0 2)) :=
        ((hGc.measurable.comp ((measurable_id.sub_const 1).div_const _)).mul
          hθ_cont.measurable).aestronglyMeasurable
      have hK_bdd : ∀ τ ∈ Icc (0 : ℝ) 2, |K_fn τ| ≤ 1 / 2 := fun τ _ ↦ by
        dsimp only [K_fn]
        rw [abs_mul]
        have hG_le : |boxcarKernel ((τ - 1) / φ)| ≤ 1 / 2 := by
          by_cases hm : (τ - 1) / φ ∈ Icc (-1 : ℝ) 1 <;> simp [boxcarKernel_apply, hm]
        simpa only [mul_one] using mul_le_mul hG_le (hθ_bdd τ) (abs_nonneg _) (by norm_num)
      have hK_int : IntervalIntegrable K_fn volume 0 2 :=
        intervalIntegrable_of_aestronglyMeasurable_bdd (by norm_num) hK_meas hK_bdd
      have hX_dom : ∀ᵐ ω ∂P, ∀ τ ∈ Icc (0 : ℝ) 2,
          |X τ ω| ≤ Real.exp 2 + |ε| * Real.exp 2 * M_W ω := by
        filter_upwards [abs_sub_limitingODE_le_exp_mul_sSup (by norm_num : (0 : ℝ) ≤ 2)
          zero_le_one hθ_cont.aestronglyMeasurable (fun s _ ↦ hθ_bdd s) hW hX_sol,
          hW.ae_continuous] with ω hpath hWc
        intro τ hτ
        have hbdd_W : BddAbove ((fun s : ℝ≥0 ↦ |W s ω|) '' Icc 0 2) :=
          (isCompact_Icc.image_of_continuousOn (hWc.abs.continuousOn)).bddAbove
        have hW_sub : sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 τ) ≤ M_W ω := by
          refine csSup_le ⟨|W (0 : ℝ).toNNReal ω|, ⟨0, left_mem_Icc.mpr hτ.1, rfl⟩⟩ ?_
          rintro _ ⟨s, hs, rfl⟩
          exact le_csSup hbdd_W ⟨s.toNNReal,
            ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hτ.2)⟩, rfl⟩
        have hexp_le : Real.exp (1 * τ) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith [hτ.2])
        have hode_le : |limitingODE 1 θ τ| ≤ Real.exp 2 :=
          (limitingODE_bound hτ fun s _ ↦ hθ_bdd s).trans (by simpa using hexp_le)
        have hdiff_le : |X τ ω - limitingODE 1 θ τ| ≤ |ε| * Real.exp 2 * M_W ω := by
          calc |X τ ω - limitingODE 1 θ τ|
              ≤ Real.exp (1 * τ) * |ε| * sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 τ) :=
                hpath τ hτ
            _ ≤ Real.exp 2 * |ε| * M_W ω :=
                mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg ε)) hW_sub
                  ((abs_nonneg _).trans (le_csSup
                    ((isCompact_Icc (a := (0 : ℝ)) (b := τ)).image_of_continuousOn
                      ((hWc.comp continuous_real_toNNReal).abs.continuousOn)).bddAbove
                    ⟨0, left_mem_Icc.mpr hτ.1, rfl⟩))
                  (by positivity)
            _ = |ε| * Real.exp 2 * M_W ω := by ring
        calc |X τ ω| ≤ |X τ ω - limitingODE 1 θ τ| + |limitingODE 1 θ τ| := by
              have := abs_sub_le (X τ ω) (limitingODE 1 θ τ) 0
              simpa only [sub_zero] using this
          _ ≤ Real.exp 2 + |ε| * Real.exp 2 * M_W ω := by linarith
      have h1 :
          ∫ ω, (∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω)) ∂P =
            ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ := by
        let B_n : ℕ → Ω → ℝ := fun m ω ↦
          ∑ k ∈ Finset.range (2 ^ m),
            (∫ τ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), K_fn τ) *
              X (dyadicNode 2 m k) ω
        have hBn_meas (m : ℕ) : AEStronglyMeasurable (B_n m) P :=
          Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦
            ((hX_sol.aemeasurable _
              (dyadicNode_mem_Icc (by norm_num) m (Finset.mem_range.mp hk).le)).const_mul
              _).aestronglyMeasurable
        have hBn_tend : ∀ᵐ ω ∂P,
            Tendsto (fun m ↦ B_n m ω) atTop
              (𝓝 (∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω))) := by
          filter_upwards [hX_sol.ae_continuousOn] with ω hXc
          have ht := tendsto_dyadicRiemannSum (by norm_num : (0 : ℝ) ≤ 2) hK_int hK_bdd hXc
          have hcongr : (∫ τ in (0 : ℝ)..2, K_fn τ * X τ ω) =
              ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω) :=
            intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [K_fn]; ring
          rwa [hcongr] at ht
        have hBn_abs (m : ℕ) :
            ∀ᵐ ω ∂P, ‖B_n m ω‖ ≤ Real.exp 2 + |ε| * Real.exp 2 * M_W ω := by
          filter_upwards [hX_dom] with ω hω
          rw [Real.norm_eq_abs]
          calc |B_n m ω|
              ≤ ∑ k ∈ Finset.range (2 ^ m),
                  |(∫ τ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), K_fn τ) *
                    X (dyadicNode 2 m k) ω| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (2 ^ m),
                  (∫ _ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), (1 / 2 : ℝ)) *
                    (Real.exp 2 + |ε| * Real.exp 2 * M_W ω) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk' : k < 2 ^ m := Finset.mem_range.mp hk
                have hle := dyadicNode_mono (by norm_num : (0 : ℝ) ≤ 2) m k.le_succ
                have hk_mem := dyadicNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 2) m hk'.le
                have hk1_mem := dyadicNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 2) m hk'
                have hint_le : |∫ τ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), K_fn τ| ≤
                    ∫ _ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), (1 / 2 : ℝ) :=
                  (intervalIntegral.abs_integral_le_integral_abs hle).trans
                    (intervalIntegral.integral_mono_on hle
                      (hK_int.mono_set (by
                        rw [uIcc_of_le hle, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                        exact Icc_subset_Icc hk_mem.1 hk1_mem.2)).abs
                      intervalIntegrable_const fun τ hτ ↦
                        hK_bdd τ ⟨hk_mem.1.trans hτ.1, hτ.2.trans hk1_mem.2⟩)
                have hint_nn :
                    0 ≤ ∫ _ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), (1 / 2 : ℝ) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]
                  exact mul_nonneg (sub_nonneg.mpr hle) (by norm_num)
                rw [abs_mul]
                exact mul_le_mul hint_le (hω _ hk_mem) (abs_nonneg _) hint_nn
            _ = (∑ k ∈ Finset.range (2 ^ m),
                  ∫ _ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), (1 / 2 : ℝ)) *
                  (Real.exp 2 + |ε| * Real.exp 2 * M_W ω) := (Finset.sum_mul _ _ _).symm
            _ = Real.exp 2 + |ε| * Real.exp 2 * M_W ω := by
                have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ m) fun k _ ↦
                  intervalIntegrable_const (μ := volume) (a := dyadicNode 2 m k)
                    (b := dyadicNode 2 m (k + 1)) (c := (1 / 2 : ℝ))
                rw [dyadicNode_zero, dyadicNode_two_pow, intervalIntegral.integral_const,
                  smul_eq_mul] at hsum
                rw [hsum]
                ring
        have hdom_int : Integrable (fun ω ↦ Real.exp 2 + |ε| * Real.exp 2 * M_W ω) P :=
          (integrable_const _).add (hMW_int.const_mul _)
        have ht := tendsto_integral_of_dominated_convergence
          (fun ω ↦ Real.exp 2 + |ε| * Real.exp 2 * M_W ω) hBn_meas hdom_int hBn_abs hBn_tend
        have hBn_eval (m : ℕ) :
            ∫ ω, B_n m ω ∂P =
              ∑ k ∈ Finset.range (2 ^ m),
                (∫ τ in dyadicNode 2 m k..dyadicNode 2 m (k + 1), K_fn τ) *
                  limitingODE 1 θ (dyadicNode 2 m k) := by
          dsimp only [B_n]
          have hX_int (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
              Integrable (fun ω ↦ X (dyadicNode 2 m k) ω) P := by
            have hsub := integral_sub_limitingODE_sq_le hH0 hK0 (by norm_num : (0 : ℝ) ≤ 2)
              zero_le_one hθ_cont.aestronglyMeasurable (fun s _ ↦ hθ_bdd s) hW hX_sol
              (dyadicNode 2 m k)
              (dyadicNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 2) m (Finset.mem_range.mp hk).le)
            exact ((hsub.1.integrable one_le_two).add
              (integrable_const (limitingODE 1 θ (dyadicNode 2 m k)))).congr
              (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
          rw [integral_finsetSum _ fun k hk ↦ (hX_int k hk).const_mul _]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [integral_const_mul,
            hmean_X _ (dyadicNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 2) m
              (Finset.mem_range.mp hk).le)]
        have hriem := tendsto_dyadicRiemannSum (by norm_num : (0 : ℝ) ≤ 2) hK_int hK_bdd hODE_cont
        have hcongr2 : (∫ τ in (0 : ℝ)..2, K_fn τ * limitingODE 1 θ τ) =
            ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            dsimp only [K_fn]; rw [multiplierFlux_apply]; ring
        rw [hcongr2] at hriem
        exact tendsto_nhds_unique (ht.congr fun m ↦ hBn_eval m) hriem
      have hwiener0 :
          ∫ ω, hW.wienerIntegralL2 (2 : ℝ).toNNReal
            (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ boxcarKernel ((τ - 1) / φ))) ω ∂P = 0 :=
        hW.integral_wienerIntegralL2_eq_zero hH0 hK0 hK1 hHK _ _
      have h1_int :
          Integrable (fun ω ↦ ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω))
            P := by
        refine ((integrable_const (2 * Real.exp 2)).add
          (hMW_int.const_mul (2 * |ε| * Real.exp 2))).mono'
          (aestronglyMeasurable_intervalIntegral_mul_of_continuousOn (by norm_num : (0 : ℝ) ≤ 2)
            hK_meas hK_bdd (fun τ hτ ↦ hX_sol.aemeasurable τ hτ) hX_sol.ae_continuousOn |>.congr
            (.of_forall fun ω ↦ intervalIntegral.integral_congr fun τ _ ↦ by
              dsimp only [K_fn]; ring)) ?_
        filter_upwards [hX_sol.ae_continuousOn, hX_dom] with ω hXc hω
        rw [Real.norm_eq_abs]
        calc |∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω)|
            ≤ ∫ τ in (0 : ℝ)..2, |boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω)| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (0 : ℝ)..2, (Real.exp 2 + |ε| * Real.exp 2 * M_W ω) :=
              intervalIntegral.integral_mono_on (by norm_num)
                (by
                  have hcongr : (fun τ ↦ |boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω)|) =
                      fun τ ↦ |K_fn τ * X τ ω| := funext fun τ ↦ by
                    dsimp only [K_fn]
                    rw [mul_assoc]
                  rw [hcongr]
                  exact (hK_int.mul_continuousOn (by
                    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; exact hXc)).abs)
                intervalIntegrable_const fun τ hτ ↦ by
                  have hrew : |boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω)| =
                      |K_fn τ| * |X τ ω| := by
                    dsimp only [K_fn]
                    rw [abs_mul, abs_mul, abs_mul, mul_assoc]
                  rw [hrew]
                  calc |K_fn τ| * |X τ ω|
                      ≤ (1 / 2) * (Real.exp 2 + |ε| * Real.exp 2 * M_W ω) :=
                        mul_le_mul (hK_bdd τ hτ) (hω τ hτ) (abs_nonneg _) (by norm_num)
                    _ ≤ Real.exp 2 + |ε| * Real.exp 2 * M_W ω := by
                        have hnn := (abs_nonneg (X 0 ω)).trans
                          (hω 0 (left_mem_Icc.mpr (by norm_num)))
                        linarith
          _ = 2 * Real.exp 2 + 2 * |ε| * Real.exp 2 * M_W ω := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      let Z_w : Lp ℝ 2 P :=
        hW.wienerIntegralL2 (2 : ℝ).toNNReal
          (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ boxcarKernel ((τ - 1) / φ)))
      have hZw_int : Integrable (fun ω ↦ Z_w ω) P := (Lp.memLp Z_w).integrable one_le_two
      have heq_f : kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 =
          fun ω ↦ φ⁻¹ * ((∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * (θ τ * X τ ω)) +
            ε * Z_w ω) := by
        ext ω
        rw [kernelEstimatorProd_apply, linearSDEStochIntegral_apply]
      have hfull_int :
          Integrable (fun ω ↦ kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω) P := by
        rw [heq_f]
        exact (h1_int.add (hZw_int.const_mul ε)).const_mul φ⁻¹
      rw [integral_sub hfull_int (integrable_const _), integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      congr 1
      rw [heq_f, integral_const_mul, integral_add h1_int (hZw_int.const_mul ε),
        h1, integral_const_mul, hwiener0, mul_zero, add_zero]
    rw [hmean_est]
    have htri : multiplierFlux 1 θ 1 ≤
        |(φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ) -
            multiplierFlux 1 θ 1| +
          |φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ| := by
      have hsub_tri := abs_sub_le (multiplierFlux 1 θ 1)
        (φ⁻¹ * ∫ τ in (0 : ℝ)..2, boxcarKernel ((τ - 1) / φ) * multiplierFlux 1 θ τ) 0
      simp only [sub_zero] at hsub_tri
      rw [abs_sub_comm] at hsub_tri
      linarith [le_abs_self (multiplierFlux 1 θ 1), hsub_tri]
    linarith
  obtain ⟨C₀, _, hC₀⟩ :=
    kernelEstimator_uniform_mse_bound_of_isCompactKernel 1 hH0 hH1 hK0 hK1 hHK
      zero_le_one hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (3 / 2 : ℝ) < 2) hW hGc
  have hmse_lb :
      (1 / 16 : ℝ) ≤
        ∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
          multiplierFlux 1 θ 1) ^ 2 ∂P := by
    have hsq_pos : (1 / 4 : ℝ) ^ 2 ≤
        (∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
          multiplierFlux 1 θ 1) ∂P) ^ 2 := by
      rw [← sq_abs (∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
        multiplierFlux 1 θ 1) ∂P)]
      exact pow_le_pow_left₀ (by norm_num) hbias_lb 2
    have hmemLp :
        MemLp (fun ω ↦ kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
          multiplierFlux 1 θ 1) 2 P :=
      (hC₀ hφε (by linarith) (by linarith) hθ_class hX_sol 1 (by norm_num)).1
    have hvar_nn : 0 ≤ Var[fun ω ↦ kernelEstimatorProd hW 2 θ X boxcarKernel ε φ 1 ω -
        multiplierFlux 1 θ 1; P] := variance_nonneg _ P
    have hvar_eq := variance_eq_sub hmemLp
    simp only [Pi.pow_apply] at hvar_eq
    linarith
  have hinner_bdd :
      BddAbove ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW 2 θ X boxcarKernel ε φ t ω -
            multiplierFlux 1 θ t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2)) := by
    refine ⟨C₀ * (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hC₀ hφε (by linarith) (by linarith) hθ_class hX_sol t ht).2
  refine ⟨n, θ, X, hn_pos, hθ_class, hX_sol, ?_⟩
  exact le_csSup_of_le hinner_bdd ⟨1, by norm_num, rfl⟩ hmse_lb

/-! ### Main uniform-consistency counterexample theorems -/

/-- If the Lipschitz constant `L₁` is allowed to vary without a uniform bound across the multiplier
class `{θ | ∃ L₁ > 0, IsInThetaClass 0 1 L₁ θ}`, uniform $L^2(P)$ consistency on `[1 / 2, 3 / 2]`
fails for `boxcarKernel` under every bandwidth schedule `φ ε > 0` with `φ ε → 0`. -/
theorem not_tendsto_sSup_mse_unbounded_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {φ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < φ ε) (hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ¬ Tendsto (fun ε : ℝ ↦
      sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW 2 p.1 p.2 boxcarKernel ε (φ ε) t ω -
            multiplierFlux 1 p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
        {p | (∃ L₁ > 0, IsInThetaClass 0 1 L₁ p.1) ∧
          IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}))
      (𝓝[>] 0) (𝓝 0) := by
  intro htend
  have hev_φ_lt : ∀ᶠ ε in 𝓝[>] 0, φ ε < 1 / 4 :=
    hφ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_lb :
      ∀ᶠ ε in 𝓝[>] 0,
        (1 / 16 : ℝ) ≤
          sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (kernelEstimatorProd hW 2 p.1 p.2 boxcarKernel ε (φ ε) t ω -
                multiplierFlux 1 p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
            {p | (∃ L₁ > 0, IsInThetaClass 0 1 L₁ p.1) ∧
              IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) := by
    filter_upwards [hφ_pos, hev_φ_lt] with ε hφε hφε_lt
    obtain ⟨L₁, θ, X, hL₁, hθ_class, hX_sol, hinner_lb⟩ :=
      exists_high_freq_cosine_mse_lb hH0 hH1 hK0 hK1 hHK hW hφε hφε_lt
    obtain ⟨R, hR⟩ :=
      exists_uniform_mse_bound_measurable_bounded (ε := ε) hH0 hH1 hK0 hK1 hHK hW hφε hφε_lt
    have houter_bdd :
        BddAbove ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (kernelEstimatorProd hW 2 p.1 p.2 boxcarKernel ε (φ ε) t ω -
              multiplierFlux 1 p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
          {p | (∃ L₁ > 0, IsInThetaClass 0 1 L₁ p.1) ∧
            IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) := by
      refine ⟨R, ?_⟩
      rintro _ ⟨⟨θ', X'⟩, ⟨⟨L₁', _, hθ'⟩, hX'⟩, rfl⟩
      refine csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hR hθ'.continuous.measurable hθ'.abs_le hX' t ht
    exact le_csSup_of_le houter_bdd ⟨(θ, X), ⟨⟨L₁, hL₁, hθ_class⟩, hX_sol⟩, rfl⟩ hinner_lb
  have hev_ub := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨ε, _, hle, hlt⟩ := exists_of_eventually_nhdsWithin_Ioi (hev_lb.and hev_ub)
  linarith

/-- Without a uniform Lipschitz condition, uniform $L^2(P)$ consistency over the class
`{θ | Measurable θ ∧ ∀ s, |θ s| ≤ 1}` of `1`-bounded measurable multipliers fails for
`boxcarKernel` on `[1 / 2, 3 / 2]` under every bandwidth schedule `φ ε > 0` with `φ ε → 0`. -/
theorem not_tendsto_sSup_mse_bounded_without_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {φ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < φ ε) (hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ¬ Tendsto (fun ε : ℝ ↦
      sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW 2 p.1 p.2 boxcarKernel ε (φ ε) t ω -
            multiplierFlux 1 p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
        {p | Measurable p.1 ∧ (∀ s : ℝ, |p.1 s| ≤ 1) ∧
          IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}))
      (𝓝[>] 0) (𝓝 0) := by
  intro htend
  have hev_φ_lt : ∀ᶠ ε in 𝓝[>] 0, φ ε < 1 / 4 :=
    hφ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_lb :
      ∀ᶠ ε in 𝓝[>] 0,
        (1 / 16 : ℝ) ≤
          sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (kernelEstimatorProd hW 2 p.1 p.2 boxcarKernel ε (φ ε) t ω -
                multiplierFlux 1 p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
            {p | Measurable p.1 ∧ (∀ s : ℝ, |p.1 s| ≤ 1) ∧
              IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) := by
    filter_upwards [hφ_pos, hev_φ_lt] with ε hφε hφε_lt
    obtain ⟨_, θ, X, _, hθ_class, hX_sol, hinner_lb⟩ :=
      exists_high_freq_cosine_mse_lb hH0 hH1 hK0 hK1 hHK hW hφε hφε_lt
    obtain ⟨R, hR⟩ :=
      exists_uniform_mse_bound_measurable_bounded (ε := ε) hH0 hH1 hK0 hK1 hHK hW hφε hφε_lt
    have houter_bdd :
        BddAbove ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (kernelEstimatorProd hW 2 p.1 p.2 boxcarKernel ε (φ ε) t ω -
              multiplierFlux 1 p.1 t) ^ 2 ∂P) '' Icc (1 / 2) (3 / 2))) ''
          {p | Measurable p.1 ∧ (∀ s : ℝ, |p.1 s| ≤ 1) ∧
            IsLinearBifbmSDESolution 1 ε 2 p.1 W P p.2}) := by
      refine ⟨R, ?_⟩
      rintro _ ⟨⟨θ', X'⟩, ⟨hθ'_m, hθ'_b, hX'⟩, rfl⟩
      refine csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hR hθ'_m hθ'_b hX' t ht
    exact le_csSup_of_le houter_bdd
      ⟨(θ, X), ⟨hθ_class.continuous.measurable, hθ_class.abs_le, hX_sol⟩, rfl⟩ hinner_lb
  have hev_ub := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨ε, _, hle, hlt⟩ := exists_of_eventually_nhdsWithin_Ioi (hev_lb.and hev_ub)
  linarith

end Papers.arxiv_2406_07889
