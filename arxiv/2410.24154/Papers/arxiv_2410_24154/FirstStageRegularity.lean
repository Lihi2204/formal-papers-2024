/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24154.ProblemSetup

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Auxiliary Function Regularity and Cross-Lipschitz Smoothness

Formalizes channel-field measurability, uniform `C^2` bounds, the fixed-beamformer auxiliary
objectives `auxStageObj` and `auxStageObjXi`, and Lemma 2
(`\label{lemma: auxiliary function properties}`, `iZoSGA_TWC.tex:314-324`) of Pougkakiotis, Hashmi,
and Kalogerias (`arXiv:2410.24154v1`):

1. **Uniform `C^2` and Lipschitz bounds**: bounds on `F`, `fderiv ℝ (F W)`, and `compGrad`
   across compact `W_set` and bounded channel states `‖H θ ω‖ ≤ B_H`.
2. **Measurability & integrability**: `AEStronglyMeasurable` for `fderiv ℝ (H · ω)` and
   `compGrad`, plus integrability of `secondStageVal` and `compGrad` on probability space `P`.
3. **Auxiliary functions `auxStageObj` and `auxStageObjXi`**: fixed-beamformer expectations
   `f_W(θ) = E[F(W(ω), H(θ, ω))]` and `f_W(θ) = E[F(W(ξ), H(θ, ω(ξ)))]`, with differentiation
   under the integral sign (`hasGradientAt_auxStageObj`, `hasGradientAt_auxStageObjXi`, and
   interior-domain versions).
4. **Cross-Lipschitz smoothness (Lemma 2)**:
   `‖∇_θ f_{W₁}(θ) - ∇_θ f_{W₂}(θ)‖ ≤ L_{f,1} E[‖W₁ - W₂‖]`
   for measurable selections taking values in `W_set` `P`-a.e. (`lemma_auxStageObj_crossLipschitz`,
   `lemma_auxStageObjXi_crossLipschitz`, and interior-domain versions).

## Main declarations

- `auxStageObj`, `auxStageObjXi`, `hasGradientAt_auxStageObj`, `hasGradientAt_auxStageObjXi`,
  `gradient_auxStageObj`, `gradient_auxStageObjXi`
- `lemma_auxStageObjXi_crossLipschitz`, `lemma_auxStageObj_crossLipschitz`,
  `lemma_auxStageObjXi_crossLipschitz_interior`, `lemma_auxStageObj_crossLipschitz_interior`

## Source correspondence

- `iZoSGA_TWC.tex:313-324` (`\label{lemma: auxiliary function properties}`,
  `\eqref{eqn: cross Lipschitz smooth}`, Lemma 2): `auxStageObj`, `auxStageObjXi`,
  `lemma_auxStageObj_crossLipschitz`, `lemma_auxStageObjXi_crossLipschitz`,
  `lemma_auxStageObj_crossLipschitz_interior`, `lemma_auxStageObjXi_crossLipschitz_interior`.

## Formalization Notes

Under `LiteralTwoStageAssumptions` (where `H(·, ω)` is assumed `L_{H,0}`-Lipschitz only on `Θ`),
when `Θ` has boundary or lower-dimensional points (`interior Θ ≠ Θ`), transverse derivatives of
`H(·, ω)` at `θ ∈ Θ \ interior Θ` are unbounded across `ω`, so no finite constant `L_{f,1}`
satisfies `\eqref{eqn: cross Lipschitz smooth}` on all of `Θ` (`erratum2_counterexample` in
`DomainCounterexamples.lean`; see `README.md#formalization-notes` §2). The bound holds on
`interior Θ` under `LiteralTwoStageAssumptions` and on all of `U ⊇ Θ` under `TwoStageAssumptions`.
-/

public section

namespace Papers.arxiv_2410_24154

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal

/-! ### 1. Calculus, Lipschitz, and Selection Helpers -/

section Helpers

/-- Directional line derivative of a Fréchet-differentiable map along `t ↦ x + t • v` at `0`. -/
theorem hasDerivAt_line {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E' → F'} {D : E' →L[ℝ] F'} {x v : E'}
    (hf : HasFDerivAt f D x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (D v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const v).const_add x
  have hfd : HasFDerivAt f D (x + (0 : ℝ) • v) := by simpa using hf
  exact hfd.comp_hasDerivAt 0 h1

/-- Operator-norm bound on `fderiv ℝ f θ` at an interior point of a `LipschitzOnWith` set. -/
theorem norm_fderiv_le_of_lipschitzOnWith_interior
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {s : Set E'} {f : E' → F'} {K : ℝ≥0} {θ : E'}
    (hlip : LipschitzOnWith K f s) (hθ : θ ∈ interior s) (hf : DifferentiableAt ℝ f θ) :
    ‖fderiv ℝ f θ‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hθ)
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (θ + t • v) - f θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f θ v)) := by
    simpa using (hasDerivAt_line hf.hasFDerivAt).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (f (θ + t • v) - f θ)‖ ≤ (K : ℝ) * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr_pos (norm_pos_iff.2 hv))] with t ht
    have hball : θ + t • v ∈ ball θ r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (lt_div_iff₀ (norm_pos_iff.2 hv)).1 ht.2
    have hlip_t := hlip.norm_sub_le (interior_subset (hr_sub hball)) (interior_subset hθ)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hlip_t
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.1.le)]
    calc t⁻¹ * ‖f (θ + t • v) - f θ‖ ≤ t⁻¹ * ((K : ℝ) * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.2 ht.1.le)
      _ = (K : ℝ) * ‖v‖ := by field_simp [ht.1.ne']
  exact le_of_tendsto htend.norm hev

/-- Directional derivative bound along a convex segment `[y, x] ⊆ s` for `LipschitzOnWith` maps.
-/
theorem norm_fderiv_apply_sub_le_of_lipschitzOnWith_segment
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {s : Set E'} {f : E' → F'} {K : ℝ≥0} {x y : E'}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hlip : LipschitzOnWith K f s) (hf : Differentiable ℝ f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ f (y + t • (x - y)) (x - y)‖ ≤ K * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  set z : ℝ → E' := fun u ↦ y + u • (x - y)
  have hz_mem : ∀ u ∈ Icc (0 : ℝ) 1, z u ∈ s := fun u hu ↦ by
    have hc : z u = (1 - u) • y + u • x := by simp only [z]; module
    rw [hc]; exact hs hy hx (by linarith [hu.2]) hu.1 (by ring)
  by_cases ht1 : t < 1
  · have htend : Tendsto (fun u : ℝ ↦ u⁻¹ • (f (z t + u • (x - y)) - f (z t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f (z t) (x - y))) := by
      simpa using (hasDerivAt_line (v := x - y) (hf (z t)).hasFDerivAt).tendsto_slope_zero_right
    have hev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        ‖u⁻¹ • (f (z t + u • (x - y)) - f (z t))‖ ≤ (K : ℝ) * ‖x - y‖ := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht1)] with u hu
      have hpt : z t + u • (x - y) = z (t + u) := by simp only [z]; module
      have htu : t + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩
      have hlip_u := hlip.norm_sub_le (hz_mem (t + u) htu) (hz_mem t ht)
      rw [← hpt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1.le] at hlip_u
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.1.le)]
      calc u⁻¹ * ‖f (z t + u • (x - y)) - f (z t)‖ ≤ u⁻¹ * ((K : ℝ) * (u * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left hlip_u (inv_nonneg.2 hu.1.le)
        _ = (K : ℝ) * ‖x - y‖ := by field_simp [hu.1.ne']
    exact le_of_tendsto htend.norm hev
  · have hteq : t = 1 := le_antisymm ht.2 (not_lt.1 ht1)
    subst hteq
    have htend : Tendsto (fun u : ℝ ↦ u⁻¹ • (f (z 1 + u • (y - x)) - f (z 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f (z 1) (y - x))) := by
      simpa using (hasDerivAt_line (v := y - x) (hf (z 1)).hasFDerivAt).tendsto_slope_zero_right
    have hev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        ‖u⁻¹ • (f (z 1 + u • (y - x)) - f (z 1))‖ ≤ (K : ℝ) * ‖x - y‖ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hpt : z 1 + u • (y - x) = z (1 - u) := by simp only [z]; module
      have htu : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hlip_u := hlip.norm_sub_le (hz_mem (1 - u) htu) (hz_mem 1 ⟨zero_le_one, le_rfl⟩)
      rw [← hpt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1.le,
        norm_sub_rev y x] at hlip_u
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.1.le)]
      calc u⁻¹ * ‖f (z 1 + u • (y - x)) - f (z 1)‖ ≤ u⁻¹ * ((K : ℝ) * (u * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left hlip_u (inv_nonneg.2 hu.1.le)
        _ = (K : ℝ) * ‖x - y‖ := by field_simp [hu.1.ne']
    have hle := le_of_tendsto htend.norm hev
    have hneg : fderiv ℝ f (z 1) (y - x) = -fderiv ℝ f (z 1) (x - y) := by
      rw [← map_neg]; congr 1; abel
    rwa [hneg, norm_neg] at hle

/-- Nonemptiness of the second-stage maximizer set for `C^2` `F` and compact nonempty `W_set`. -/
theorem nonempty_argMax_of_contDiff {S M_U : ℕ} {Ω : Type*}
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (θ : ParamSpace S) (ω' : Ω) :
    (secondStageArgMax F W_set H θ ω').Nonempty :=
  secondStageArgMax_nonempty hW_ne hW_cpct
    (hF_contDiff.continuous.comp (continuous_id.prodMk continuous_const))

/-- Arbitrary (possibly non-measurable) selector into `secondStageArgMax`. -/
noncomputable def arbitraryArgMaxSelector {S M_U : ℕ} {Ω : Type*}
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U) (W₀ : SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : SignalSpace M_U :=
  @dite _ (secondStageArgMax F W_set H θ ω').Nonempty (Classical.propDecidable _)
    (fun h ↦ h.some) (fun _ ↦ W₀)

/-- `arbitraryArgMaxSelector` attains `secondStageArgMax` whenever `W_set` is nonempty compact
and `F` is `C^2`. -/
theorem arbitraryArgMaxSelector_mem {S M_U : ℕ} {Ω : Type*}
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (W₀ : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) :
    arbitraryArgMaxSelector F W_set H W₀ θ ω' ∈ secondStageArgMax F W_set H θ ω' := by
  have hne := nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ ω'
  dsimp [arbitraryArgMaxSelector]
  split
  · next h => exact h.some_mem
  · next h => exact absurd hne h

end Helpers

/-! ### 2. Measurability and Uniform `C^2` Bounds -/

section UniformBounds

variable {S M_U : ℕ} {Ω Ξ : Type*}

private lemma paramSpace_sum_eval {S : ℕ} (v : ParamSpace S) :
    v = ∑ i : Fin S, (v i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hsum : ∀ (s : Finset (Fin S)) (f : Fin S → ParamSpace S),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma signalSpace_sum_eval {M_U : ℕ} (v : SignalSpace M_U) :
    v = ∑ k : Fin M_U,
      ((v k).re • EuclideanSpace.single k (1 : ℂ) +
        (v k).im • EuclideanSpace.single k (I : ℂ)) := by
  ext j
  have hsum : ∀ (s : Finset (Fin M_U)) (f : Fin M_U → SignalSpace M_U),
      (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ]
  simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp [Complex.re_add_im]
  · intro k _ hkj; simp [hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Measurability of `ξ ↦ fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ` obtained via finite-difference
approximations from `∀ θ', Measurable (H θ')`. -/
theorem aestronglyMeasurable_fderiv_channel [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {θ : ParamSpace S}
    (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hH_diff : ∀ᵐ ξ ∂P, DifferentiableAt ℝ (fun θ' ↦ H θ' (ω ξ)) θ) :
    AEStronglyMeasurable (fun ξ ↦ fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ) P := by
  have hcol : ∀ i : Fin S, AEStronglyMeasurable
      (fun ξ ↦ fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ (EuclideanSpace.single i (1 : ℝ))) P := by
    intro i
    let e_i : ParamSpace S := EuclideanSpace.single i (1 : ℝ)
    let approx : ℕ → Ξ → SignalSpace M_U := fun n ξ ↦
      ((n : ℝ) + 1) • (H (θ + ((n : ℝ) + 1)⁻¹ • e_i) (ω ξ) - H θ (ω ξ))
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (approx n) P := fun n ↦
      ((((hH_meas _).comp hω_meas).sub ((hH_meas θ).comp hω_meas)).const_smul
        ((n : ℝ) + 1)).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas ?_
    filter_upwards [hH_diff] with ξ hξ
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (H (θ + t • e_i) (ω ξ) - H θ (ω ξ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ e_i)) := by
      simpa using (hasDerivAt_line (v := e_i) hξ.hasFDerivAt).tendsto_slope_zero_right
    have hnat_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero.comp hnat_top,
        Eventually.of_forall fun n ↦ inv_pos.2 (by positivity)⟩
    have hcomp : Tendsto (fun n ↦ approx n ξ) atTop
        (𝓝 (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ (EuclideanSpace.single i (1 : ℝ)))) := by
      simpa only [Function.comp_def, inv_inv] using htend.comp hnat
    exact hcomp
  let T : Fin S → SignalSpace M_U →L[ℝ] (ParamSpace S →L[ℝ] SignalSpace M_U) := fun i ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight u
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp [ContinuousLinearMap.smulRight_apply, smul_add]
        map_smul' := fun c u ↦ by
          ext v
          rw [RingHom.id_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
            smul_comm] }
  have hsum : (fun ξ ↦ fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ) =
      ∑ i : Fin S, fun ξ ↦ T i
        (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ (EuclideanSpace.single i (1 : ℝ))) := by
    ext ξ v k
    rw [Finset.sum_apply, FunLike.coe_sum]
    conv_lhs => rw [paramSpace_sum_eval v]
    simp only [map_sum, map_smul, Finset.sum_apply]
    have hpt2 : ∀ s : Finset (Fin S), ∀ g : Fin S → SignalSpace M_U,
        (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
      intro s g
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hpt2 Finset.univ, hpt2 Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, conj_trivial]
  rw [hsum]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (T i).continuous.comp_aestronglyMeasurable (hcol i)

/-- Measurability of `ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)` for `AEStronglyMeasurable W_sel P`. -/
theorem aestronglyMeasurable_compGrad [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {W_sel : Ξ → SignalSpace M_U} {θ : ParamSpace S}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hW_meas : AEStronglyMeasurable W_sel P)
    (hH_diff : ∀ᵐ ξ ∂P, DifferentiableAt ℝ (fun θ' ↦ H θ' (ω ξ)) θ) :
    AEStronglyMeasurable (fun ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)) P := by
  have hF_diff : ∀ W z, DifferentiableAt ℝ (F W) z := fun W z ↦
    (hF_contDiff.differentiable (by decide) (W, z)).comp z
      (differentiableAt_const W |>.prodMk differentiableAt_id)
  have hcomp_eq : (fun ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)) =ᵐ[P] fun ξ ↦
      (InnerProductSpace.toDual ℝ (ParamSpace S)).symm
        ((fderiv ℝ (Function.uncurry F) (W_sel ξ, H θ (ω ξ))).comp
          ((ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)).comp
            (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ))) := by
    filter_upwards [hH_diff] with ξ hξ
    apply (InnerProductSpace.toDual ℝ (ParamSpace S)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hgrad := (hasGradientAt_compObj (hF_diff (W_sel ξ) (H θ (ω ξ))) hξ).hasFDerivAt.fderiv
    have hfderiv_pair : fderiv ℝ (F (W_sel ξ)) (H θ (ω ξ)) =
        (fderiv ℝ (Function.uncurry F) (W_sel ξ, H θ (ω ξ))).comp
          (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)) :=
      ((hF_contDiff.differentiable (by decide) (W_sel ξ, H θ (ω ξ))).hasFDerivAt.comp
        (H θ (ω ξ)) ((hasFDerivAt_const (W_sel ξ) (H θ (ω ξ))).prodMk
          (hasFDerivAt_id (H θ (ω ξ))))).fderiv
    have hchain : fderiv ℝ (fun θ' ↦ F (W_sel ξ) (H θ' (ω ξ))) θ =
        (fderiv ℝ (F (W_sel ξ)) (H θ (ω ξ))).comp (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ) :=
      (hF_diff (W_sel ξ) (H θ (ω ξ))).hasFDerivAt.comp θ hξ.hasFDerivAt |>.fderiv
    rw [← hgrad, hchain, hfderiv_pair, ContinuousLinearMap.comp_assoc]
  refine AEStronglyMeasurable.congr ?_ hcomp_eq.symm
  have hpair_meas : AEStronglyMeasurable (fun ξ ↦ (W_sel ξ, H θ (ω ξ))) P :=
    hW_meas.prodMk ((hH_meas θ).comp hω_meas).aestronglyMeasurable
  have hDF_meas : AEStronglyMeasurable
      (fun ξ ↦ fderiv ℝ (Function.uncurry F) (W_sel ξ, H θ (ω ξ))) P :=
    (hF_contDiff.continuous_fderiv (by decide)).comp_aestronglyMeasurable hpair_meas
  have hH'_meas : AEStronglyMeasurable
      (fun ξ ↦ (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)).comp
        (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ)) P := by
    let inrCLM := ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)
    exact (ContinuousLinearMap.compL ℝ (ParamSpace S) (SignalSpace M_U)
      (SignalSpace M_U × SignalSpace M_U) inrCLM).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_channel hω_meas hH_meas hH_diff)
  have hcomp_meas := (ContinuousLinearMap.compL ℝ (ParamSpace S)
    (SignalSpace M_U × SignalSpace M_U) ℝ).continuous₂.comp_aestronglyMeasurable₂
    hDF_meas hH'_meas
  exact (InnerProductSpace.toDual ℝ (ParamSpace S)).symm.continuous.comp_aestronglyMeasurable
    hcomp_meas

/-- Uniform `C^2` value, gradient-norm, and derivative-Lipschitz bounds for `F` on `W_set ×
closedBall 0 (max B_H 0)`. -/
theorem exists_uniform_bounds_of_contDiff
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)) (hW_cpct : IsCompact W_set) (B_H : ℝ) :
    ∃ M_F B_F1 L_F1 : ℝ, 0 < M_F ∧ 0 < B_F1 ∧ 0 < L_F1 ∧
      (∀ W ∈ W_set, ∀ z : SignalSpace M_U, ‖z‖ ≤ B_H → |F W z| ≤ M_F) ∧
      (∀ W ∈ W_set, ∀ z : SignalSpace M_U, ‖z‖ ≤ B_H → ‖fderiv ℝ (F W) z‖ ≤ B_F1) ∧
      (∀ W₁ ∈ W_set, ∀ W₂ ∈ W_set, ∀ z₁ z₂ : SignalSpace M_U, ‖z₁‖ ≤ B_H → ‖z₂‖ ≤ B_H →
        ‖fderiv ℝ (F W₁) z₁ - fderiv ℝ (F W₂) z₂‖ ≤ L_F1 * max ‖W₁ - W₂‖ ‖z₁ - z₂‖) := by
  obtain ⟨R_W, hR_W⟩ : ∃ R_W : ℝ, 0 ≤ R_W ∧ W_set ⊆ closedBall 0 R_W := by
    obtain ⟨C, hC⟩ := hW_cpct.isBounded.subset_closedBall 0
    refine ⟨max C 0, le_max_right _ _, hC.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  let K : Set (SignalSpace M_U × SignalSpace M_U) :=
    closedBall 0 R_W ×ˢ closedBall 0 (max B_H 0)
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall 0 R_W).prod (isCompact_closedBall 0 (max B_H 0))
  have hK_conv : Convex ℝ K := (convex_closedBall 0 R_W).prod (convex_closedBall 0 (max B_H 0))
  obtain ⟨C0, hC0⟩ := hK_cpct.exists_bound_of_continuousOn hF_contDiff.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK_cpct.exists_bound_of_continuousOn
    (hF_contDiff.continuous_fderiv (by decide)).continuousOn
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry F)) :=
    hF_contDiff.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hdir_lip : ∀ e : SignalSpace M_U, ∃ L_e : ℝ, 0 ≤ L_e ∧
      ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        |fderiv ℝ (Function.uncurry F) p₁ (0, e) - fderiv ℝ (Function.uncurry F) p₂ (0, e)| ≤
          L_e * ‖p₁ - p₂‖ := fun e ↦ by
    let φ : SignalSpace M_U × SignalSpace M_U → ℝ := fun p ↦
      fderiv ℝ (Function.uncurry F) p (0, e)
    have happ_cd : ContDiff ℝ 1
        (ContinuousLinearMap.apply ℝ ℝ ((0 : SignalSpace M_U), e) :
          ((SignalSpace M_U × SignalSpace M_U) →L[ℝ] ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    have hφ_cd : ContDiff ℝ 1 φ := happ_cd.comp hfd_cd
    obtain ⟨C_e, hC_e⟩ := hK_cpct.exists_bound_of_continuousOn
      (hφ_cd.continuous_fderiv (by decide)).continuousOn
    refine ⟨max C_e 0, le_max_right _ _, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    have hmvt := hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hφ_cd.differentiable (by decide) p) hC_e hp₂ hp₁
    calc |φ p₁ - φ p₂| = ‖φ p₁ - φ p₂‖ := (Real.norm_eq_abs _).symm
      _ ≤ C_e * ‖p₁ - p₂‖ := hmvt
      _ ≤ max C_e 0 * ‖p₁ - p₂‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  choose L_re hL_re_nn hL_re using fun k : Fin M_U ↦ hdir_lip (EuclideanSpace.single k (1 : ℂ))
  choose L_im hL_im_nn hL_im using fun k : Fin M_U ↦ hdir_lip (EuclideanSpace.single k (I : ℂ))
  let L_tot : ℝ := ∑ k : Fin M_U, (L_re k + L_im k)
  have hL_tot_nn : 0 ≤ L_tot :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (hL_re_nn k) (hL_im_nn k)
  refine ⟨max C0 0 + 1, max C1 0 + 1, L_tot + 1,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro W hW z hz
    have hp : (W, z) ∈ K :=
      ⟨hR_W.2 hW, mem_closedBall.2 (by rw [dist_zero_right]; exact hz.trans (le_max_left _ _))⟩
    calc |F W z| = ‖Function.uncurry F (W, z)‖ := by simp
      _ ≤ C0 := hC0 (W, z) hp
      _ ≤ max C0 0 + 1 := by linarith [le_max_left C0 0]
  · intro W hW z hz
    have hp : (W, z) ∈ K :=
      ⟨hR_W.2 hW, mem_closedBall.2 (by rw [dist_zero_right]; exact hz.trans (le_max_left _ _))⟩
    have hcomp_eq : fderiv ℝ (F W) z = (fderiv ℝ (Function.uncurry F) (W, z)).comp
        (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)) :=
      ((hF_contDiff.differentiable (by decide) (W, z)).hasFDerivAt.comp z
        ((hasFDerivAt_const W z).prodMk (hasFDerivAt_id z))).fderiv
    rw [hcomp_eq]
    calc ‖(fderiv ℝ (Function.uncurry F) (W, z)).comp
            (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U))‖
        ≤ ‖fderiv ℝ (Function.uncurry F) (W, z)‖ *
            ‖ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (Function.uncurry F) (W, z)‖ * 1 := by
          gcongr; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          simp [Prod.norm_def]
      _ ≤ max C1 0 + 1 := by
          rw [mul_one]
          exact (hC1 (W, z) hp).trans (by linarith [le_max_left C1 0])
  · intro W₁ hW₁ W₂ hW₂ z₁ z₂ hz₁ hz₂
    have hp₁ : (W₁, z₁) ∈ K :=
      ⟨hR_W.2 hW₁, mem_closedBall.2 (by rw [dist_zero_right]; exact hz₁.trans (le_max_left _ _))⟩
    have hp₂ : (W₂, z₂) ∈ K :=
      ⟨hR_W.2 hW₂, mem_closedBall.2 (by rw [dist_zero_right]; exact hz₂.trans (le_max_left _ _))⟩
    have heq₁ : fderiv ℝ (F W₁) z₁ = (fderiv ℝ (Function.uncurry F) (W₁, z₁)).comp
        (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)) :=
      ((hF_contDiff.differentiable (by decide) (W₁, z₁)).hasFDerivAt.comp z₁
        ((hasFDerivAt_const W₁ z₁).prodMk (hasFDerivAt_id z₁))).fderiv
    have heq₂ : fderiv ℝ (F W₂) z₂ = (fderiv ℝ (Function.uncurry F) (W₂, z₂)).comp
        (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)) :=
      ((hF_contDiff.differentiable (by decide) (W₂, z₂)).hasFDerivAt.comp z₂
        ((hasFDerivAt_const W₂ z₂).prodMk (hasFDerivAt_id z₂))).fderiv
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (le_max_of_le_left (norm_nonneg _))) fun v ↦ ?_
    rw [sub_apply, heq₁, heq₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Real.norm_eq_abs]
    have hD : (fderiv ℝ (Function.uncurry F) (W₁, z₁) -
        fderiv ℝ (Function.uncurry F) (W₂, z₂)) (0, v) =
        ∑ k : Fin M_U,
          ((v k).re * (fderiv ℝ (Function.uncurry F) (W₁, z₁) (0, EuclideanSpace.single k 1) -
            fderiv ℝ (Function.uncurry F) (W₂, z₂) (0, EuclideanSpace.single k 1)) +
          (v k).im * (fderiv ℝ (Function.uncurry F) (W₁, z₁) (0, EuclideanSpace.single k I) -
            fderiv ℝ (Function.uncurry F) (W₂, z₂) (0, EuclideanSpace.single k I))) := by
      have hsum0 : ∀ (s : Finset (Fin M_U)) (f : Fin M_U → SignalSpace M_U),
          ((0 : SignalSpace M_U), ∑ k ∈ s, f k) = ∑ k ∈ s, (0, f k) := by
        intro s f
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          ext <;> simp
      conv_lhs =>
        rw [signalSpace_sum_eval v, hsum0 Finset.univ, sub_apply, map_sum, map_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ha : ((0 : SignalSpace M_U), (v k).re • EuclideanSpace.single k (1 : ℂ) +
          (v k).im • EuclideanSpace.single k (I : ℂ)) =
          (v k).re • ((0 : SignalSpace M_U), EuclideanSpace.single k (1 : ℂ)) +
          (v k).im • ((0 : SignalSpace M_U), EuclideanSpace.single k (I : ℂ)) := by
        ext <;> simp
      rw [ha, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    change |(fderiv ℝ (Function.uncurry F) (W₁, z₁) -
      fderiv ℝ (Function.uncurry F) (W₂, z₂)) (0, v)| ≤ _
    rw [hD]
    have hnorm_p : ‖(W₁, z₁) - (W₂, z₂)‖ = max ‖W₁ - W₂‖ ‖z₁ - z₂‖ := by simp [Prod.norm_def]
    calc |∑ k : Fin M_U,
          ((v k).re * (fderiv ℝ (Function.uncurry F) (W₁, z₁) (0, EuclideanSpace.single k 1) -
            fderiv ℝ (Function.uncurry F) (W₂, z₂) (0, EuclideanSpace.single k 1)) +
          (v k).im * (fderiv ℝ (Function.uncurry F) (W₁, z₁) (0, EuclideanSpace.single k I) -
            fderiv ℝ (Function.uncurry F) (W₂, z₂) (0, EuclideanSpace.single k I)))|
        ≤ ∑ k : Fin M_U,
          (|(v k).re| * |fderiv ℝ (Function.uncurry F) (W₁, z₁) (0, EuclideanSpace.single k 1) -
              fderiv ℝ (Function.uncurry F) (W₂, z₂) (0, EuclideanSpace.single k 1)| +
            |(v k).im| * |fderiv ℝ (Function.uncurry F) (W₁, z₁) (0, EuclideanSpace.single k I) -
              fderiv ℝ (Function.uncurry F) (W₂, z₂) (0, EuclideanSpace.single k I)|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (abs_add_le _ _).trans
              (add_le_add (by rw [abs_mul]) (by rw [abs_mul])))
      _ ≤ ∑ k : Fin M_U, (‖v‖ * (L_re k * ‖(W₁, z₁) - (W₂, z₂)‖) +
            ‖v‖ * (L_im k * ‖(W₁, z₁) - (W₂, z₂)‖)) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_
          · exact mul_le_mul ((Complex.abs_re_le_norm (v k)).trans
              (PiLp.norm_apply_le v k)) (hL_re k _ hp₁ _ hp₂) (abs_nonneg _) (norm_nonneg _)
          · exact mul_le_mul ((Complex.abs_im_le_norm (v k)).trans
              (PiLp.norm_apply_le v k)) (hL_im k _ hp₁ _ hp₂) (abs_nonneg _) (norm_nonneg _)
      _ = L_tot * ‖(W₁, z₁) - (W₂, z₂)‖ * ‖v‖ := by
          simp only [L_tot, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (L_tot + 1) * max ‖W₁ - W₂‖ ‖z₁ - z₂‖ * ‖v‖ := by
          rw [hnorm_p]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left (norm_nonneg _)))
            (norm_nonneg _)

private lemma exists_bound_compGrad_on [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)) (hW_cpct : IsCompact W_set)
    (hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖H θ (ω ξ)‖ ≤ B_H)
    (hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ))) (hL0 : 0 ≤ L_H0)
    (hH'_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ ≤ L_H0) :
    ∃ B_G : ℝ, 0 < B_G ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ s, ∀ W ∈ W_set, ‖compGrad F H W θ (ω ξ)‖ ≤ B_G := by
  obtain ⟨_, B_F1, _, _, hB_F1, _, _, hBF_le, _⟩ :=
    exists_uniform_bounds_of_contDiff hF_contDiff hW_cpct B_H
  refine ⟨B_F1 * L_H0 + 1, by positivity, ?_⟩
  filter_upwards [hH_bound, hH_contDiff, hH'_bound] with ξ hbd hcd hderiv θ hθ W hW
  have hF_diff : DifferentiableAt ℝ (F W) (H θ (ω ξ)) :=
    (hF_contDiff.differentiable (by decide) (W, H θ (ω ξ))).comp (H θ (ω ξ))
      (differentiableAt_const W |>.prodMk differentiableAt_id)
  have hH_diff : DifferentiableAt ℝ (fun θ' ↦ H θ' (ω ξ)) θ := hcd.differentiable (by decide) θ
  have hgrad_eq : InnerProductSpace.toDual ℝ (ParamSpace S) (compGrad F H W θ (ω ξ)) =
      (fderiv ℝ (F W) (H θ (ω ξ))).comp (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ) :=
    (hasGradientAt_compObj hF_diff hH_diff).hasFDerivAt.fderiv.symm.trans
      (hF_diff.hasFDerivAt.comp θ hH_diff.hasFDerivAt).fderiv
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (ParamSpace S)), hgrad_eq]
  calc ‖(fderiv ℝ (F W) (H θ (ω ξ))).comp (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ)‖
      ≤ ‖fderiv ℝ (F W) (H θ (ω ξ))‖ * ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B_F1 * L_H0 := mul_le_mul (hBF_le W hW _ (hbd θ hθ)) (hderiv θ hθ) (norm_nonneg _)
        hB_F1.le
    _ ≤ B_F1 * L_H0 + 1 := by linarith

/-- Uniform upper bound on `‖compGrad F H W θ (ω ξ)‖` for `W ∈ W_set` and `θ ∈ U` under
`TwoStageAssumptions`. -/
theorem exists_bound_compGrad [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ B_G : ℝ, 0 < B_G ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ U, ∀ W ∈ W_set, ‖compGrad F H W θ (ω ξ)‖ ≤ B_G := by
  refine exists_bound_compGrad_on hA.hF_contDiff hA.hW_compact hA.hH_bound hA.hH_contDiff
    hA.hL_H0_nonneg ?_
  filter_upwards [hA.hH_contDiff, hA.hH_lip0] with ξ hcd hlip0 θ _
  simpa [Real.coe_toNNReal _ hA.hL_H0_nonneg] using
    norm_fderiv_le_of_lipschitzOnWith_interior (hlip0.lipschitzOnWith (s := Set.univ))
      (show θ ∈ interior (Set.univ : Set (ParamSpace S)) by simp)
      (hcd.differentiable (by decide) θ)

/-- Uniform upper bound on `‖compGrad F H W θ (ω ξ)‖` for `W ∈ W_set` and `θ ∈ interior Θ`
under `LiteralTwoStageAssumptions`. -/
theorem exists_bound_compGrad_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ B_G : ℝ, 0 < B_G ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ interior Θ, ∀ W ∈ W_set,
      ‖compGrad F H W θ (ω ξ)‖ ≤ B_G := by
  refine exists_bound_compGrad_on hA.hF_contDiff hA.hW_compact
    (hA.hH_bound.mono fun _ h θ hθ ↦ h θ (interior_subset hθ))
    hA.hH_contDiff hA.hL_H0_nonneg ?_
  filter_upwards [hA.hH_contDiff, hA.hH_lip0] with ξ hcd hlip0 θ hθ
  simpa [Real.coe_toNNReal _ hA.hL_H0_nonneg] using
    norm_fderiv_le_of_lipschitzOnWith_interior hlip0 hθ (hcd.differentiable (by decide) θ)

/-- Measurability of `ξ ↦ secondStageVal F W_set H θ (ω ξ)` when `F` is continuous and `W_set`
is nonempty and compact. -/
theorem measurable_secondStageVal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {H : ParamSpace S → Ω → SignalSpace M_U} {ω : Ξ → Ω}
    (hF_cont : Continuous (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ')) (θ : ParamSpace S) :
    Measurable (fun ξ ↦ secondStageVal F W_set H θ (ω ξ)) := by
  have hcont_z := continuous_sSup_image_of_isCompact hF_cont hW_ne hW_cpct
  have heq : (fun ξ ↦ secondStageVal F W_set H θ (ω ξ)) =
      (fun z ↦ sSup ((fun W ↦ F W z) '' W_set)) ∘ (fun ξ ↦ H θ (ω ξ)) := by
    ext ξ; rw [Function.comp_apply, secondStageVal_def]
  rw [heq]; exact hcont_z.measurable.comp ((hH_meas θ).comp hω_meas)

/-- Integrability of `ξ ↦ secondStageVal F W_set H θ (ω ξ)` on a set `s` where `H θ (ω ξ)` is
`B_H`-bounded. -/
theorem integrable_secondStageVal_on [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖H θ (ω ξ)‖ ≤ B_H)
    {θ : ParamSpace S} (hθ : θ ∈ s) :
    Integrable (fun ξ ↦ secondStageVal F W_set H θ (ω ξ)) P := by
  obtain ⟨M_F, _, _, _, _, _, hF_le, _, _⟩ :=
    exists_uniform_bounds_of_contDiff hF_contDiff hW_cpct B_H
  refine Integrable.of_bound
    (measurable_secondStageVal hF_contDiff.continuous hW_ne hW_cpct hω_meas
      hH_meas θ).aestronglyMeasurable M_F ?_
  filter_upwards [hH_bound] with ξ hξ
  obtain ⟨Wstar, hWstar⟩ := nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ (ω ξ)
  rw [← secondStageObj_eq_secondStageVal_of_mem hWstar]
  exact hF_le Wstar (mem_secondStageArgMax_iff.1 hWstar).1 _ (hξ θ hθ)

/-- Integrability of `ξ ↦ secondStageVal F W_set H θ (ω ξ)` on `[IsProbabilityMeasure P]` for
`θ ∈ U` under `TwoStageAssumptions`. -/
theorem integrable_secondStageVal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ U) :
    Integrable (fun ξ ↦ secondStageVal F W_set H θ (ω ξ)) P :=
  integrable_secondStageVal_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact hA.hω_meas hA.hH_meas
    hA.hH_bound hθ

/-- Integrability of `ξ ↦ secondStageVal F W_set H θ (ω ξ)` on `[IsProbabilityMeasure P]` for
`θ ∈ Θ` under `LiteralTwoStageAssumptions`. -/
theorem integrable_secondStageVal_literal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ secondStageVal F W_set H θ (ω ξ)) P :=
  integrable_secondStageVal_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact hA.hω_meas hA.hH_meas
    hA.hH_bound hθ

end UniformBounds

/-! ### 3. Auxiliary Function `auxStageObj` and Cross-Lipschitz Smoothness -/

section AuxiliaryFunction

variable {S M_U : ℕ} {Ω Ξ : Type*}

/-- Sample-space auxiliary function `f_W(θ) = E[F(W(ξ), H(θ, ω(ξ)))]` for a random beamformer
`W_sel : Ξ → SignalSpace M_U` on `(Ξ, P)`. -/
noncomputable def auxStageObjXi [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ξ → SignalSpace M_U) (θ : ParamSpace S) : ℝ :=
  ∫ ξ, F (W_sel ξ) (H θ (ω ξ)) ∂P

/-- Unfolding identity for `auxStageObjXi`. -/
theorem auxStageObjXi_def [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ξ → SignalSpace M_U) (θ : ParamSpace S) :
    auxStageObjXi F H P ω W_sel θ = ∫ ξ, F (W_sel ξ) (H θ (ω ξ)) ∂P := by
  rw [auxStageObjXi]

/-- Evaluation lemma for `auxStageObjXi`. -/
@[simp]
theorem auxStageObjXi_apply [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ξ → SignalSpace M_U) (θ : ParamSpace S) :
    auxStageObjXi F H P ω W_sel θ = ∫ ξ, F (W_sel ξ) (H θ (ω ξ)) ∂P := by
  rw [auxStageObjXi]

/-- Auxiliary expected objective `f_W(θ) = ∫ ξ, F (W_sel (ω ξ)) (H θ (ω ξ)) ∂P` for a beamformer
policy `W_sel : Ω → SignalSpace M_U`. -/
noncomputable def auxStageObj [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ω → SignalSpace M_U) (θ : ParamSpace S) : ℝ :=
  ∫ ξ, F (W_sel (ω ξ)) (H θ (ω ξ)) ∂P

/-- Unfolding identity for `auxStageObj`. -/
theorem auxStageObj_def [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ω → SignalSpace M_U) (θ : ParamSpace S) :
    auxStageObj F H P ω W_sel θ = ∫ ξ, F (W_sel (ω ξ)) (H θ (ω ξ)) ∂P := by
  rw [auxStageObj]

/-- Evaluation lemma for `auxStageObj`. -/
@[simp]
theorem auxStageObj_apply [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ω → SignalSpace M_U) (θ : ParamSpace S) :
    auxStageObj F H P ω W_sel θ = ∫ ξ, F (W_sel (ω ξ)) (H θ (ω ξ)) ∂P := by
  rw [auxStageObj]

/-- `auxStageObj` specializes `auxStageObjXi` to `W_sel ∘ ω`. -/
theorem auxStageObj_eq_auxStageObjXi [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (W_sel : Ω → SignalSpace M_U) (θ : ParamSpace S) :
    auxStageObj F H P ω W_sel θ = auxStageObjXi F H P ω (W_sel ∘ ω) θ := by
  rw [auxStageObj_def, auxStageObjXi_def]; rfl

/-- Integrability of `ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)` given uniform `B_G` bound on `s`. -/
theorem integrable_compGradXi_on [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_G : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ)))
    (hB_G : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ∀ W ∈ W_set, ‖compGrad F H W θ (ω ξ)‖ ≤ B_G)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ : ParamSpace S} (hθ : θ ∈ s) :
    Integrable (fun ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)) P := by
  refine Integrable.of_bound (aestronglyMeasurable_compGrad hF_contDiff hω_meas hH_meas hW_meas
    (hH_contDiff.mono fun _ hcd ↦ hcd.differentiable (by decide) θ)) B_G ?_
  filter_upwards [hB_G, hW_mem] with ξ hξ hW
  exact hξ θ hθ (W_sel ξ) hW

/-- Integrability of `ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)` under `TwoStageAssumptions` and
`[IsProbabilityMeasure P]`. -/
theorem integrable_compGradXi [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ : ParamSpace S} (hθ : θ ∈ U) :
    Integrable (fun ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)) P :=
  let ⟨_, _, hB_G⟩ := exists_bound_compGrad hA
  integrable_compGradXi_on hA.hF_contDiff hA.hω_meas hA.hH_meas hA.hH_contDiff hB_G
    hW_meas hW_mem hθ

private lemma hasGradientAt_auxStageObjXi_on [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H B_G : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)) (hW_cpct : IsCompact W_set)
    (hs_open : IsOpen s) (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖H θ (ω ξ)‖ ≤ B_H)
    (hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ)))
    (hB_G : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ∀ W ∈ W_set, ‖compGrad F H W θ (ω ξ)‖ ≤ B_G)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ s) :
    HasGradientAt (auxStageObjXi F H P ω W_sel)
      (∫ ξ, compGrad F H (W_sel ξ) θ₀ (ω ξ) ∂P) θ₀ := by
  obtain ⟨M_F, _, _, _, _, _, hF_le, _, _⟩ :=
    exists_uniform_bounds_of_contDiff hF_contDiff hW_cpct B_H
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (hs_open.mem_nhds hθ₀)
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun ξ ↦ F (W_sel ξ) (H θ (ω ξ))) P :=
    Eventually.of_forall fun θ ↦ hF_contDiff.continuous.comp_aestronglyMeasurable
      (hW_meas.prodMk ((hH_meas θ).comp hω_meas).aestronglyMeasurable)
  have hF_int : Integrable (fun ξ ↦ F (W_sel ξ) (H θ₀ (ω ξ))) P := by
    refine Integrable.of_bound hF_meas.self_of_nhds M_F ?_
    filter_upwards [hW_mem, hH_bound] with ξ hW hbd
    exact hF_le (W_sel ξ) hW _ (hbd θ₀ hθ₀)
  let F' : ParamSpace S → Ξ → ParamSpace S →L[ℝ] ℝ := fun θ ξ ↦
    InnerProductSpace.toDual ℝ (ParamSpace S) (compGrad F H (W_sel ξ) θ (ω ξ))
  have hF'_meas : AEStronglyMeasurable (F' θ₀) P :=
    (InnerProductSpace.toDual ℝ (ParamSpace S)).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_compGrad hF_contDiff hω_meas hH_meas hW_meas
        (hH_contDiff.mono fun _ hcd ↦ hcd.differentiable (by decide) θ₀))
  have h_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ ball θ₀ r, ‖F' θ ξ‖ ≤ B_G := by
    filter_upwards [hB_G, hW_mem] with ξ hξ hW θ hθ
    rw [show ‖F' θ ξ‖ = ‖compGrad F H (W_sel ξ) θ (ω ξ)‖ from
      (InnerProductSpace.toDual ℝ (ParamSpace S)).norm_map _]
    exact hξ θ (hr_sub hθ) (W_sel ξ) hW
  have h_diff : ∀ᵐ ξ ∂P, ∀ θ ∈ ball θ₀ r,
      HasFDerivAt (fun θ' ↦ F (W_sel ξ) (H θ' (ω ξ))) (F' θ ξ) θ := by
    filter_upwards [hH_contDiff] with ξ hcd θ _
    have hF_diff : DifferentiableAt ℝ (F (W_sel ξ)) (H θ (ω ξ)) :=
      (hF_contDiff.differentiable (by decide) (W_sel ξ, H θ (ω ξ))).comp (H θ (ω ξ))
        (differentiableAt_const (W_sel ξ) |>.prodMk differentiableAt_id)
    exact (hasGradientAt_compObj hF_diff (hcd.differentiable (by decide) θ)).hasFDerivAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds θ₀ hr_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const B_G) h_diff
  have hg_int := integrable_compGradXi_on hF_contDiff hω_meas hH_meas hH_contDiff hB_G
    hW_meas hW_mem hθ₀
  have hcomm : ∫ ξ, F' θ₀ ξ ∂P =
      InnerProductSpace.toDual ℝ (ParamSpace S) (∫ ξ, compGrad F H (W_sel ξ) θ₀ (ω ξ) ∂P) :=
    (InnerProductSpace.toDual ℝ (ParamSpace S)).toContinuousLinearMap.integral_comp_comm hg_int
  have heq_aux : auxStageObjXi F H P ω W_sel = fun θ ↦ ∫ ξ, F (W_sel ξ) (H θ (ω ξ)) ∂P := by
    ext θ; exact auxStageObjXi_def F H P ω W_sel θ
  rw [hasGradientAt_iff_hasFDerivAt, ← hcomm, heq_aux]
  convert hfd using 1

/-- Differentiability and integral gradient representation for `auxStageObjXi` on `U` under
`TwoStageAssumptions` and `[IsProbabilityMeasure P]`. -/
theorem hasGradientAt_auxStageObjXi [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U) :
    HasGradientAt (auxStageObjXi F H P ω W_sel)
      (∫ ξ, compGrad F H (W_sel ξ) θ₀ (ω ξ) ∂P) θ₀ :=
  let ⟨_, _, hB_G⟩ := exists_bound_compGrad hA
  hasGradientAt_auxStageObjXi_on hA.hF_contDiff hA.hW_compact hA.hU_open hA.hω_meas hA.hH_meas
    hA.hH_bound hA.hH_contDiff hB_G hW_meas hW_mem hθ₀

/-- Gradient equality for `auxStageObjXi` on `U` under `TwoStageAssumptions`. -/
theorem gradient_auxStageObjXi [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U) :
    gradient (auxStageObjXi F H P ω W_sel) θ₀ =
      ∫ ξ, compGrad F H (W_sel ξ) θ₀ (ω ξ) ∂P :=
  (hasGradientAt_auxStageObjXi hA hW_meas hW_mem hθ₀).gradient

/-- Differentiability and integral gradient representation for `auxStageObj` on `U` under
`TwoStageAssumptions`. -/
theorem hasGradientAt_auxStageObj [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ω → SignalSpace M_U} (hW_meas : AEStronglyMeasurable (W_sel ∘ ω) P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel (ω ξ) ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U) :
    HasGradientAt (auxStageObj F H P ω W_sel)
      (∫ ξ, compGrad F H (W_sel (ω ξ)) θ₀ (ω ξ) ∂P) θ₀ := by
  have heq : auxStageObj F H P ω W_sel = auxStageObjXi F H P ω (W_sel ∘ ω) := by
    ext θ; exact auxStageObj_eq_auxStageObjXi F H P ω W_sel θ
  rw [heq]; exact hasGradientAt_auxStageObjXi hA hW_meas hW_mem hθ₀

/-- Gradient equality for `auxStageObj` on `U` under `TwoStageAssumptions`. -/
theorem gradient_auxStageObj [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ω → SignalSpace M_U} (hW_meas : AEStronglyMeasurable (W_sel ∘ ω) P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel (ω ξ) ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U) :
    gradient (auxStageObj F H P ω W_sel) θ₀ =
      ∫ ξ, compGrad F H (W_sel (ω ξ)) θ₀ (ω ξ) ∂P :=
  (hasGradientAt_auxStageObj hA hW_meas hW_mem hθ₀).gradient

/-- Interior-domain differentiability and integral gradient representation for `auxStageObjXi`
under `LiteralTwoStageAssumptions`. -/
theorem hasGradientAt_auxStageObjXi_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ) :
    HasGradientAt (auxStageObjXi F H P ω W_sel)
      (∫ ξ, compGrad F H (W_sel ξ) θ₀ (ω ξ) ∂P) θ₀ :=
  let ⟨_, _, hB_G⟩ := exists_bound_compGrad_interior hA
  hasGradientAt_auxStageObjXi_on hA.hF_contDiff hA.hW_compact isOpen_interior hA.hω_meas
    hA.hH_meas (hA.hH_bound.mono fun _ h θ hθ ↦ h θ (interior_subset hθ))
    hA.hH_contDiff hB_G hW_meas hW_mem hθ₀

/-- Interior-domain gradient equality for `auxStageObjXi` under `LiteralTwoStageAssumptions`. -/
theorem gradient_auxStageObjXi_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ) :
    gradient (auxStageObjXi F H P ω W_sel) θ₀ =
      ∫ ξ, compGrad F H (W_sel ξ) θ₀ (ω ξ) ∂P :=
  (hasGradientAt_auxStageObjXi_interior hA hW_meas hW_mem hθ₀).gradient

/-- Interior-domain differentiability and integral gradient representation for `auxStageObj`
under `LiteralTwoStageAssumptions`. -/
theorem hasGradientAt_auxStageObj_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ω → SignalSpace M_U} (hW_meas : AEStronglyMeasurable (W_sel ∘ ω) P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel (ω ξ) ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ) :
    HasGradientAt (auxStageObj F H P ω W_sel)
      (∫ ξ, compGrad F H (W_sel (ω ξ)) θ₀ (ω ξ) ∂P) θ₀ := by
  have heq : auxStageObj F H P ω W_sel = auxStageObjXi F H P ω (W_sel ∘ ω) := by
    ext θ; exact auxStageObj_eq_auxStageObjXi F H P ω W_sel θ
  rw [heq]; exact hasGradientAt_auxStageObjXi_interior hA hW_meas hW_mem hθ₀

/-- Interior-domain gradient equality for `auxStageObj` under `LiteralTwoStageAssumptions`. -/
theorem gradient_auxStageObj_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ω → SignalSpace M_U} (hW_meas : AEStronglyMeasurable (W_sel ∘ ω) P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel (ω ξ) ∈ W_set) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ) :
    gradient (auxStageObj F H P ω W_sel) θ₀ =
      ∫ ξ, compGrad F H (W_sel (ω ξ)) θ₀ (ω ξ) ∂P :=
  (hasGradientAt_auxStageObj_interior hA hW_meas hW_mem hθ₀).gradient

private lemma compGrad_sub_le_pt
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {H : ParamSpace S → Ω → SignalSpace M_U} {B_H L_F1 L_H0 : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hL_F1 : 0 < L_F1)
    (hDF_lip : ∀ W₁ ∈ W_set, ∀ W₂ ∈ W_set, ∀ z₁ z₂ : SignalSpace M_U,
      ‖z₁‖ ≤ B_H → ‖z₂‖ ≤ B_H →
      ‖fderiv ℝ (F W₁) z₁ - fderiv ℝ (F W₂) z₂‖ ≤ L_F1 * max ‖W₁ - W₂‖ ‖z₁ - z₂‖)
    {θ : ParamSpace S} {ω' : Ω} {W₁ W₂ : SignalSpace M_U}
    (h1 : W₁ ∈ W_set) (h2 : W₂ ∈ W_set) (hbd : ‖H θ ω'‖ ≤ B_H)
    (hcd : ContDiff ℝ 2 (fun θ' ↦ H θ' ω'))
    (hderiv : ‖fderiv ℝ (fun θ' ↦ H θ' ω') θ‖ ≤ L_H0) :
    ‖compGrad F H W₁ θ ω' - compGrad F H W₂ θ ω'‖ ≤
      (L_F1 * L_H0 + 1) * ‖W₁ - W₂‖ := by
  have hF₁ : DifferentiableAt ℝ (F W₁) (H θ ω') :=
    (hF_contDiff.differentiable (by decide) (W₁, H θ ω')).comp (H θ ω')
      (differentiableAt_const W₁ |>.prodMk differentiableAt_id)
  have hF₂ : DifferentiableAt ℝ (F W₂) (H θ ω') :=
    (hF_contDiff.differentiable (by decide) (W₂, H θ ω')).comp (H θ ω')
      (differentiableAt_const W₂ |>.prodMk differentiableAt_id)
  have hH_diff := hcd.differentiable (by decide) θ
  have hg₁ := (hasGradientAt_compObj hF₁ hH_diff).hasFDerivAt.fderiv
  have hg₂ := (hasGradientAt_compObj hF₂ hH_diff).hasFDerivAt.fderiv
  have hc₁ : fderiv ℝ (fun θ' ↦ F W₁ (H θ' ω')) θ =
      (fderiv ℝ (F W₁) (H θ ω')).comp (fderiv ℝ (fun θ' ↦ H θ' ω') θ) :=
    (hF₁.hasFDerivAt.comp θ hH_diff.hasFDerivAt).fderiv
  have hc₂ : fderiv ℝ (fun θ' ↦ F W₂ (H θ' ω')) θ =
      (fderiv ℝ (F W₂) (H θ ω')).comp (fderiv ℝ (fun θ' ↦ H θ' ω') θ) :=
    (hF₂.hasFDerivAt.comp θ hH_diff.hasFDerivAt).fderiv
  have hdiff_eq :
      ‖compGrad F H W₁ θ ω' - compGrad F H W₂ θ ω'‖ =
        ‖((fderiv ℝ (F W₁) (H θ ω') - fderiv ℝ (F W₂) (H θ ω')).comp
          (fderiv ℝ (fun θ' ↦ H θ' ω') θ))‖ := by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (ParamSpace S)),
      map_sub, ← hg₁, ← hg₂, hc₁, hc₂, ContinuousLinearMap.sub_comp]
  have hDF : ‖fderiv ℝ (F W₁) (H θ ω') - fderiv ℝ (F W₂) (H θ ω')‖ ≤ L_F1 * ‖W₁ - W₂‖ := by
    have hle := hDF_lip W₁ h1 W₂ h2 (H θ ω') (H θ ω') hbd hbd
    simpa [sub_self, norm_zero, max_eq_left (norm_nonneg _)] using hle
  rw [hdiff_eq]
  calc ‖((fderiv ℝ (F W₁) (H θ ω') - fderiv ℝ (F W₂) (H θ ω')).comp
          (fderiv ℝ (fun θ' ↦ H θ' ω') θ))‖
      ≤ ‖fderiv ℝ (F W₁) (H θ ω') - fderiv ℝ (F W₂) (H θ ω')‖ *
          ‖fderiv ℝ (fun θ' ↦ H θ' ω') θ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (L_F1 * ‖W₁ - W₂‖) * L_H0 :=
        mul_le_mul hDF hderiv (norm_nonneg _) (mul_nonneg hL_F1.le (norm_nonneg _))
    _ ≤ (L_F1 * L_H0 + 1) * ‖W₁ - W₂‖ := by
        have hnn : 0 ≤ ‖W₁ - W₂‖ := norm_nonneg _; nlinarith

/-- Pointwise cross-Lipschitz bound for `compGrad` with respect to `W ∈ W_set` under
`TwoStageAssumptions`. -/
theorem compGrad_sub_le_of_mem [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ U, ∀ W₁ ∈ W_set, ∀ W₂ ∈ W_set,
      ‖compGrad F H W₁ θ (ω ξ) - compGrad F H W₂ θ (ω ξ)‖ ≤ L_f1 * ‖W₁ - W₂‖ := by
  obtain ⟨_, _, L_F1, _, _, hL_F1, _, _, hDF_lip⟩ :=
    exists_uniform_bounds_of_contDiff hA.hF_contDiff hA.hW_compact B_H
  have hL0 := hA.hL_H0_nonneg
  refine ⟨L_F1 * L_H0 + 1, by positivity, ?_⟩
  filter_upwards [hA.hH_bound, hA.hH_contDiff, hA.hH_lip0]
    with ξ hbd hcd hlip0 θ hθ W₁ h1 W₂ h2
  have hderiv : ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ ≤ L_H0 := by
    simpa [Real.coe_toNNReal _ hL0] using
      norm_fderiv_le_of_lipschitzOnWith_interior (hlip0.lipschitzOnWith (s := Set.univ))
        (show θ ∈ interior (Set.univ : Set (ParamSpace S)) by simp)
        (hcd.differentiable (by decide) θ)
  exact compGrad_sub_le_pt hA.hF_contDiff hL_F1 hDF_lip h1 h2 (hbd θ hθ) hcd hderiv

/-- Interior-domain pointwise cross-Lipschitz bound for `compGrad` with respect to `W ∈ W_set`
under `LiteralTwoStageAssumptions`. -/
theorem compGrad_sub_le_of_mem_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ interior Θ, ∀ W₁ ∈ W_set, ∀ W₂ ∈ W_set,
      ‖compGrad F H W₁ θ (ω ξ) - compGrad F H W₂ θ (ω ξ)‖ ≤ L_f1 * ‖W₁ - W₂‖ := by
  obtain ⟨_, _, L_F1, _, _, hL_F1, _, _, hDF_lip⟩ :=
    exists_uniform_bounds_of_contDiff hA.hF_contDiff hA.hW_compact B_H
  have hL0 := hA.hL_H0_nonneg
  refine ⟨L_F1 * L_H0 + 1, by positivity, ?_⟩
  filter_upwards [hA.hH_bound, hA.hH_contDiff, hA.hH_lip0]
    with ξ hbd hcd hlip0 θ hθ W₁ h1 W₂ h2
  have hderiv : ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ ≤ L_H0 := by
    simpa [Real.coe_toNNReal _ hL0] using
      norm_fderiv_le_of_lipschitzOnWith_interior hlip0 hθ (hcd.differentiable (by decide) θ)
  exact compGrad_sub_le_pt hA.hF_contDiff hL_F1 hDF_lip h1 h2 (hbd θ (interior_subset hθ)) hcd
    hderiv

private lemma crossLipschitz_auxStageObjXi_on [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 B_G : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)) (hW_cpct : IsCompact W_set)
    (hs_open : IsOpen s) (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖H θ (ω ξ)‖ ≤ B_H)
    (hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ))) (hL0 : 0 ≤ L_H0)
    (hH'_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ ≤ L_H0)
    (hB_G : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ∀ W ∈ W_set, ‖compGrad F H W θ (ω ξ)‖ ≤ B_G) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧
      ∀ (W₁ W₂ : Ξ → SignalSpace M_U),
        AEStronglyMeasurable W₁ P → AEStronglyMeasurable W₂ P →
        (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) →
        ∀ θ ∈ s,
          ‖gradient (auxStageObjXi F H P ω W₁) θ -
              gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
            L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P := by
  obtain ⟨_, _, L_F1, _, _, hL_F1, _, _, hDF_lip⟩ :=
    exists_uniform_bounds_of_contDiff hF_contDiff hW_cpct B_H
  refine ⟨L_F1 * L_H0 + 1, by positivity, fun W₁ W₂ hW₁_m hW₂_m hW₁_mem hW₂_mem θ hθ ↦ ?_⟩
  rw [(hasGradientAt_auxStageObjXi_on hF_contDiff hW_cpct hs_open hω_meas hH_meas hH_bound
    hH_contDiff hB_G hW₁_m hW₁_mem hθ).gradient]
  rw [(hasGradientAt_auxStageObjXi_on hF_contDiff hW_cpct hs_open hω_meas hH_meas hH_bound
    hH_contDiff hB_G hW₂_m hW₂_mem hθ).gradient]
  have hint₁ := integrable_compGradXi_on hF_contDiff hω_meas hH_meas hH_contDiff hB_G
    hW₁_m hW₁_mem hθ
  have hint₂ := integrable_compGradXi_on hF_contDiff hω_meas hH_meas hH_contDiff hB_G
    hW₂_m hW₂_mem hθ
  rw [← integral_sub hint₁ hint₂]
  have hpt : ∀ᵐ ξ ∂P,
      ‖compGrad F H (W₁ ξ) θ (ω ξ) - compGrad F H (W₂ ξ) θ (ω ξ)‖ ≤
        (L_F1 * L_H0 + 1) * ‖W₁ ξ - W₂ ξ‖ := by
    filter_upwards [hH_bound, hH_contDiff, hH'_bound, hW₁_mem, hW₂_mem]
      with ξ hbd hcd hderiv h1 h2
    exact compGrad_sub_le_pt hF_contDiff hL_F1 hDF_lip h1 h2 (hbd θ hθ) hcd (hderiv θ hθ)
  have hW_int : Integrable (fun ξ ↦ ‖W₁ ξ - W₂ ξ‖) P := by
    obtain ⟨R_W, hR_W⟩ := hW_cpct.isBounded.subset_closedBall 0
    refine Integrable.of_bound ((hW₁_m.sub hW₂_m).norm) (2 * max R_W 0) ?_
    filter_upwards [hW₁_mem, hW₂_mem] with ξ h1 h2
    have n1 : ‖W₁ ξ‖ ≤ max R_W 0 :=
      (by simpa [dist_zero_right] using hR_W h1 : ‖W₁ ξ‖ ≤ R_W).trans (le_max_left _ _)
    have n2 : ‖W₂ ξ‖ ≤ max R_W 0 :=
      (by simpa [dist_zero_right] using hR_W h2 : ‖W₂ ξ‖ ≤ R_W).trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖W₁ ξ - W₂ ξ‖ ≤ ‖W₁ ξ‖ + ‖W₂ ξ‖ := norm_sub_le _ _
      _ ≤ 2 * max R_W 0 := by linarith
  calc ‖∫ ξ, compGrad F H (W₁ ξ) θ (ω ξ) - compGrad F H (W₂ ξ) θ (ω ξ) ∂P‖
      ≤ ∫ ξ, ‖compGrad F H (W₁ ξ) θ (ω ξ) - compGrad F H (W₂ ξ) θ (ω ξ)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, (L_F1 * L_H0 + 1) * ‖W₁ ξ - W₂ ξ‖ ∂P :=
        integral_mono_ae (hint₁.sub hint₂).norm (hW_int.const_mul _) hpt
    _ = (L_F1 * L_H0 + 1) * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P := integral_const_mul _ _

/-- Under `TwoStageAssumptions` and `[IsProbabilityMeasure P]`, there exists `L_{f,1} > 0` such
that for all `θ ∈ U` and all `P`-a.e. measurable selections `W₁, W₂ : Ξ → SignalSpace M_U`
taking values in `W_set` `P`-a.e.,
`‖∇_θ f_{W₁}(θ) - ∇_θ f_{W₂}(θ)‖ ≤ L_{f,1} ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P`. -/
theorem lemma_auxStageObjXi_crossLipschitz [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧
      ∀ (W₁ W₂ : Ξ → SignalSpace M_U),
        AEStronglyMeasurable W₁ P → AEStronglyMeasurable W₂ P →
        (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) →
        ∀ θ ∈ U,
          ‖gradient (auxStageObjXi F H P ω W₁) θ -
              gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
            L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P := by
  obtain ⟨_, _, hB_G⟩ := exists_bound_compGrad hA
  refine crossLipschitz_auxStageObjXi_on hA.hF_contDiff hA.hW_compact hA.hU_open hA.hω_meas
    hA.hH_meas hA.hH_bound hA.hH_contDiff hA.hL_H0_nonneg ?_ hB_G
  filter_upwards [hA.hH_contDiff, hA.hH_lip0] with ξ hcd hlip0 θ _
  simpa [Real.coe_toNNReal _ hA.hL_H0_nonneg] using
    norm_fderiv_le_of_lipschitzOnWith_interior (hlip0.lipschitzOnWith (s := Set.univ))
      (show θ ∈ interior (Set.univ : Set (ParamSpace S)) by simp)
      (hcd.differentiable (by decide) θ)

/-- Under `TwoStageAssumptions` and `[IsProbabilityMeasure P]`, there exists `L_{f,1} > 0` such
that for all `θ ∈ U` and all policies `W₁, W₂ : Ω → SignalSpace M_U` with `Wᵢ ∘ ω` `P`-a.e.
measurable and valued in `W_set` `P`-a.e.,
`‖∇_θ f_{W₁}(θ) - ∇_θ f_{W₂}(θ)‖ ≤ L_{f,1} ∫ ξ, ‖W₁ (ω ξ) - W₂ (ω ξ)‖ ∂P`. -/
theorem lemma_auxStageObj_crossLipschitz [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧
      ∀ (W₁ W₂ : Ω → SignalSpace M_U),
        AEStronglyMeasurable (W₁ ∘ ω) P → AEStronglyMeasurable (W₂ ∘ ω) P →
        (∀ᵐ ξ ∂P, W₁ (ω ξ) ∈ W_set) → (∀ᵐ ξ ∂P, W₂ (ω ξ) ∈ W_set) →
        ∀ θ ∈ U,
          ‖gradient (auxStageObj F H P ω W₁) θ -
              gradient (auxStageObj F H P ω W₂) θ‖ ≤
            L_f1 * ∫ ξ, ‖W₁ (ω ξ) - W₂ (ω ξ)‖ ∂P := by
  obtain ⟨L_f1, hL, hxi⟩ := lemma_auxStageObjXi_crossLipschitz hA
  refine ⟨L_f1, hL, fun W₁ W₂ h1 h2 hm1 hm2 θ hθ ↦ ?_⟩
  have heq₁ : auxStageObj F H P ω W₁ = auxStageObjXi F H P ω (W₁ ∘ ω) := by
    ext θ'; exact auxStageObj_eq_auxStageObjXi F H P ω W₁ θ'
  have heq₂ : auxStageObj F H P ω W₂ = auxStageObjXi F H P ω (W₂ ∘ ω) := by
    ext θ'; exact auxStageObj_eq_auxStageObjXi F H P ω W₂ θ'
  rw [heq₁, heq₂]; exact hxi (W₁ ∘ ω) (W₂ ∘ ω) h1 h2 hm1 hm2 θ hθ

/-- Interior-domain cross-Lipschitz gradient bound for `auxStageObjXi` on `interior Θ` under
`LiteralTwoStageAssumptions`. -/
theorem lemma_auxStageObjXi_crossLipschitz_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧
      ∀ (W₁ W₂ : Ξ → SignalSpace M_U),
        AEStronglyMeasurable W₁ P → AEStronglyMeasurable W₂ P →
        (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) →
        ∀ θ ∈ interior Θ,
          ‖gradient (auxStageObjXi F H P ω W₁) θ -
              gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
            L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P := by
  obtain ⟨_, _, hB_G⟩ := exists_bound_compGrad_interior hA
  refine crossLipschitz_auxStageObjXi_on hA.hF_contDiff hA.hW_compact isOpen_interior hA.hω_meas
    hA.hH_meas (hA.hH_bound.mono fun _ h θ hθ ↦ h θ (interior_subset hθ)) hA.hH_contDiff
    hA.hL_H0_nonneg ?_ hB_G
  filter_upwards [hA.hH_contDiff, hA.hH_lip0] with ξ hcd hlip0 θ hθ
  simpa [Real.coe_toNNReal _ hA.hL_H0_nonneg] using
    norm_fderiv_le_of_lipschitzOnWith_interior hlip0 hθ (hcd.differentiable (by decide) θ)

/-- Interior-domain cross-Lipschitz gradient bound for `auxStageObj` on `interior Θ` under
`LiteralTwoStageAssumptions`. -/
theorem lemma_auxStageObj_crossLipschitz_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ L_f1 : ℝ, 0 < L_f1 ∧
      ∀ (W₁ W₂ : Ω → SignalSpace M_U),
        AEStronglyMeasurable (W₁ ∘ ω) P → AEStronglyMeasurable (W₂ ∘ ω) P →
        (∀ᵐ ξ ∂P, W₁ (ω ξ) ∈ W_set) → (∀ᵐ ξ ∂P, W₂ (ω ξ) ∈ W_set) →
        ∀ θ ∈ interior Θ,
          ‖gradient (auxStageObj F H P ω W₁) θ -
              gradient (auxStageObj F H P ω W₂) θ‖ ≤
            L_f1 * ∫ ξ, ‖W₁ (ω ξ) - W₂ (ω ξ)‖ ∂P := by
  obtain ⟨L_f1, hL, hxi⟩ := lemma_auxStageObjXi_crossLipschitz_interior hA
  refine ⟨L_f1, hL, fun W₁ W₂ h1 h2 hm1 hm2 θ hθ ↦ ?_⟩
  have heq₁ : auxStageObj F H P ω W₁ = auxStageObjXi F H P ω (W₁ ∘ ω) := by
    ext θ'; exact auxStageObj_eq_auxStageObjXi F H P ω W₁ θ'
  have heq₂ : auxStageObj F H P ω W₂ = auxStageObjXi F H P ω (W₂ ∘ ω) := by
    ext θ'; exact auxStageObj_eq_auxStageObjXi F H P ω W₂ θ'
  rw [heq₁, heq₂]; exact hxi (W₁ ∘ ω) (W₂ ∘ ω) h1 h2 hm1 hm2 θ hθ

end AuxiliaryFunction

end Papers.arxiv_2410_24154
