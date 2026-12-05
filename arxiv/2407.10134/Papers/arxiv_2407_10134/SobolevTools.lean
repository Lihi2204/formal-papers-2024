module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Chain Rules, Gelfand Triple Density, and Clamped `L²` Products

Provides Gelfand-triple density/injectivity, bounded `W^{1,2}(Ω)` chain rules for `u²` and
`log (u + δ)`, and continuous `L²` clamped product operators `(u, v) ↦ √(clamp_{[0, M]}(u)) • v`
(`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».w1pValueL_denseRange`,
  `Papers.«arxiv-2407.10134».w1pValueL_gelfandDual_injective`:
  Gelfand triple `W^{1,2}(Ω) ↪ L²(Ω) ↪ (W^{1,2}(Ω))*`.
* `Papers.«arxiv-2407.10134».w1p_gradient_sq_ae_eq`,
  `Papers.«arxiv-2407.10134».w1p_norm_gradient_sq_le`,
  `Papers.«arxiv-2407.10134».w1p_exists_sq_of_bounded`,
  `Papers.«arxiv-2407.10134».w1p_exists_log_add_const`:
  bounded Sobolev chain rules for `u²` and `log (u + δ)`.
* `Papers.«arxiv-2407.10134».memLp_sqrtClampedSmul`,
  `Papers.«arxiv-2407.10134».sqrtClampedSmulLp`,
  `Papers.«arxiv-2407.10134».sqrtClampedSmulLp_def`,
  `Papers.«arxiv-2407.10134».sqrtClampedSmulLp_coeFn_ae`,
  `Papers.«arxiv-2407.10134».sqrtClampedSmulLp_apply_ae`,
  `Papers.«arxiv-2407.10134».norm_sqrtClampedSmulLp_le`,
  `Papers.«arxiv-2407.10134».continuous_sqrtClampedSmulLp`,
  `Papers.«arxiv-2407.10134».memLp_sqrtClampedSmulLp`:
  continuous `L²` realization of `(u, v) ↦ √(clamp_{[0, M]}(u)) • v` and Bochner `L²` stability.
* `Papers.«arxiv-2407.10134».invAddClampedSmulLp`,
  `Papers.«arxiv-2407.10134».invAddClampedSmulLp_apply_ae`,
  `Papers.«arxiv-2407.10134».invAddClampedSmulLp_sub_right`,
  `Papers.«arxiv-2407.10134».norm_invAddClampedSmulLp_le`,
  `Papers.«arxiv-2407.10134».continuous_invAddClampedSmulLp`,
  `Papers.«arxiv-2407.10134».memLp_invAddClampedSmulLp`:
  continuous `L²` realization of `(u, v) ↦ (clamp_{[0, 1]}(u) + δ)⁻¹ • v` and Bochner `L²`
  stability.

## Source correspondence (`main.tex`)

* `\label{lemma}`, `\label{continuity}` (Gelfand embedding density) —
  `w1pValueL_denseRange`, `w1pValueL_gelfandDual_injective`.
* `\label{theorem}` (bounded `W^{1,2}` regularity of `cᵢ` and `log (cᵢ^ε + δ)`) —
  `w1p_gradient_sq_ae_eq`, `w1p_norm_gradient_sq_le`, `w1p_exists_sq_of_bounded`,
  `w1p_exists_log_add_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Real

section GelfandAndChainRule

private lemma isFiniteMeasure_of_isBounded {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

/-- The canonical Sobolev-to-`L²` value map `W^{1,2}(Ω) →L[ℝ] L²(Ω)` has dense range. -/
theorem w1pValueL_denseRange {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    DenseRange (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  have hsub : range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ⊆
      range (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
    rintro _ ⟨u, rfl⟩; exact ⟨(u : TauCeti.W1p volume Ω 2), by simp⟩
  exact (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono hsub

/-- The Gelfand-triple embedding `L²(Ω) →L[ℝ] (W^{1,2}(Ω))*` is injective. -/
theorem w1pValueL_gelfandDual_injective {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    Function.Injective
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual_injective
    (w1pValueL_denseRange Ω)

private def sqBump (M t : ℝ) : ℝ :=
  (Real.smoothTransition (t + 2) * (1 - Real.smoothTransition (t - (M + 1)))) * t ^ 2

private lemma sqBump_zero (M : ℝ) : sqBump M 0 = 0 := by simp [sqBump]

private lemma contDiff_sqBump (M : ℝ) : ContDiff ℝ 1 (sqBump M) :=
  (((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)))).mul (contDiff_id.pow 2)).of_le
    (WithTop.coe_le_coe.mpr le_top)

private lemma sqBump_eq_sq {M t : ℝ} (ht1 : -1 < t) (ht2 : t < M + 1) : sqBump M t = t ^ 2 := by
  simp [sqBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 2),
    Real.smoothTransition.zero_of_nonpos (by linarith : t - (M + 1) ≤ 0)]

private lemma exists_bound_deriv_sqBump (M : ℝ) :
    ∃ K : ℝ≥0, ∀ t : ℝ, ‖deriv (sqBump M) t‖₊ ≤ K := by
  have hcont : Continuous (deriv (sqBump M)) := (contDiff_one_iff_deriv.mp (contDiff_sqBump M)).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := M + 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨Real.toNNReal (max B 0), fun t ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
  by_cases hlt : t < -2
  · have hev : sqBump M =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        rw [sqBump, Real.smoothTransition.zero_of_nonpos (by linarith [hs.out] : s + 2 ≤ 0),
          zero_mul, zero_mul]
    rw [hev.deriv_eq, deriv_const, norm_zero]; exact le_max_right _ _
  · by_cases hgt : M + 2 < t
    · have hev : sqBump M =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          rw [sqBump, Real.smoothTransition.one_of_one_le (by linarith [hs.out] : 1 ≤ s - (M + 1)),
            sub_self, mul_zero, zero_mul]
      rw [hev.deriv_eq, deriv_const, norm_zero]; exact le_max_right _ _
    · exact (hB t ⟨not_lt.mp hlt, not_lt.mp hgt⟩).trans (le_max_left _ _)

private lemma deriv_sqBump_eq {M t : ℝ} (ht1 : -1 < t) (ht2 : t < M + 1) :
    deriv (sqBump M) t = 2 * t := by
  have hev : sqBump M =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht1 ht2) fun s hs ↦ sqBump_eq_sq hs.1 hs.2
  rw [hev.deriv_eq]; simp [(hasDerivAt_pow 2 t).deriv]

/-- Weak gradient formula for the square of a bounded nonnegative `W^{1,2}` function: if
`0 ≤ s ≤ M` a.e. and `c = s²` a.e. in `W^{1,2}(Ω)`, then `∇c = 2 s ∇s` a.e. on `Ω`. -/
theorem w1p_gradient_sq_ae_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {M : ℝ} {s c : TauCeti.W1p volume Ω 2}
    (hs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value s x ∧ TauCeti.W1p.value s x ≤ M)
    (hc : TauCeti.W1p.value c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ TauCeti.W1p.value s x ^ 2) :
    TauCeti.W1p.gradient c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (2 * TauCeti.W1p.value s x) • TauCeti.W1p.gradient s x := by
  obtain ⟨K, hK⟩ := exists_bound_deriv_sqBump M
  let w := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_sqBump M) hK (sqBump_zero M) s
  have hcw : c = w := TauCeti.W1p.ext_value <| Lp.ext <| by
    filter_upwards [hc, hs, TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
      (contDiff_sqBump M) hK (sqBump_zero M) s] with x hcx hsx hwx
    rw [hcx, hwx, sqBump_eq_sq (by linarith [hsx.1]) (by linarith [hsx.2])]
  subst hcw
  filter_upwards [hs, TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
    (contDiff_sqBump M) hK (sqBump_zero M) s] with x hsx hgx
  rw [hgx, deriv_sqBump_eq (by linarith [hsx.1]) (by linarith [hsx.2])]

/-- `L²` gradient bound for the square of a bounded nonnegative `W^{1,2}` function:
`‖∇c‖_{L²(Ω)} ≤ 2 M ‖∇s‖_{L²(Ω)}`. -/
theorem w1p_norm_gradient_sq_le {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {M : ℝ} (hM : 0 ≤ M) {s c : TauCeti.W1p volume Ω 2}
    (hs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value s x ∧ TauCeti.W1p.value s x ≤ M)
    (hc : TauCeti.W1p.value c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ TauCeti.W1p.value s x ^ 2) :
    ‖TauCeti.W1p.gradient c‖ ≤ 2 * M * ‖TauCeti.W1p.gradient s‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hbound : ∀ᵐ x ∂μ,
      ‖TauCeti.W1p.gradient c x‖ ≤ ‖(2 * M) • TauCeti.W1p.gradient s x‖ := by
    filter_upwards [w1p_gradient_sq_ae_eq hs hc, hs] with x hgx hsx
    rw [hgx, norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hsx.1),
      Real.norm_of_nonneg (mul_nonneg zero_le_two hM)]
    exact mul_le_mul_of_nonneg_right (by linarith [hsx.2]) (norm_nonneg _)
  have he' : eLpNorm (TauCeti.W1p.gradient c) 2 μ ≤
      eLpNorm ((2 * M) • TauCeti.W1p.gradient s) 2 μ :=
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hbound).trans_eq
      (eLpNorm_congr_ae (Lp.coeFn_smul (2 * M) (TauCeti.W1p.gradient s)).symm)
  have hle : ‖TauCeti.W1p.gradient c‖ ≤ ‖(2 * M) • TauCeti.W1p.gradient s‖ := by
    simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne he'
  simpa only [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hM)] using hle

/-- Squaring a bounded nonnegative `W^{1,2}(Ω)` function produces a `W^{1,2}(Ω)` element with
value `s²` and gradient `2 s ∇s`. -/
theorem w1p_exists_sq_of_bounded {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {M : ℝ} (s : TauCeti.W1p volume Ω 2)
    (hs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value s x ∧ TauCeti.W1p.value s x ≤ M) :
    ∃ c : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        (fun x ↦ TauCeti.W1p.value s x ^ 2) ∧
      TauCeti.W1p.gradient c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        (fun x ↦ (2 * TauCeti.W1p.value s x) • TauCeti.W1p.gradient s x) := by
  obtain ⟨K, hK⟩ := exists_bound_deriv_sqBump M
  let c := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_sqBump M) hK (sqBump_zero M) s
  have hc : TauCeti.W1p.value c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ TauCeti.W1p.value s x ^ 2 := by
    filter_upwards [hs, TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
      (contDiff_sqBump M) hK (sqBump_zero M) s] with x hsx hcx
    rw [hcx, sqBump_eq_sq (by linarith [hsx.1]) (by linarith [hsx.2])]
  exact ⟨c, hc, w1p_gradient_sq_ae_eq hs hc⟩

/-- Regularized logarithm `log (u + δ)` in `W^{1,2}(Ω)` on a bounded open set `Ω` for any
nonnegative `u ∈ W^{1,2}(Ω)` and `δ > 0`, with weak gradient `(u + δ)⁻¹ ∇u`. -/
theorem w1p_exists_log_add_const {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.W1p volume Ω 2)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value u x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        (fun x ↦ Real.log (TauCeti.W1p.value u x + δ)) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        (fun x ↦ (TauCeti.W1p.value u x + δ)⁻¹ • TauCeti.W1p.gradient u x) := by
  have := isFiniteMeasure_of_isBounded hΩ
  have hge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      δ ≤ TauCeti.W1p.value (u + TauCeti.W1p.const δ) x := by
    filter_upwards [hu, TauCeti.W1p.value_add_const_ae u δ] with x hux hadd; rw [hadd]; linarith
  obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_log ENNReal.ofNat_ne_top hδ hge
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hwv, TauCeti.W1p.value_add_const_ae u δ] with x h1 h2; rw [h1, h2]
  · filter_upwards [hwg, TauCeti.W1p.value_add_const_ae u δ] with x h1 h2
    rw [h1, h2, TauCeti.W1p.gradient_add_const]

/-- `L²` integrability of the clamped product `x ↦ √(max 0 (min M (u x))) • v x`. -/
theorem memLp_sqrtClampedSmul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℝ} (hM : 0 ≤ M)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    MemLp (fun x ↦ Real.sqrt (max 0 (min M (u x))) • v x) 2 μ := by
  refine (Lp.memLp v).const_smul (Real.sqrt M) |>.of_le ?_ ?_
  · exact ((Real.continuous_sqrt.comp (continuous_const.max (continuous_const.min continuous_id)))
      |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul (Lp.aestronglyMeasurable v)
  · filter_upwards with x
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (max_le hM (min_le_left _ _))) (norm_nonneg _)

/-- Continuous `L²` multiplication `(u, v) ↦ √(max 0 (min M u)) • v` for `0 ≤ M`. -/
def sqrtClampedSmulLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℝ) (hM : 0 ≤ M)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) : Lp F 2 μ :=
  (memLp_sqrtClampedSmul hM u v).toLp _

/-- Unfolding equality for `sqrtClampedSmulLp`. -/
theorem sqrtClampedSmulLp_def {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℝ) (hM : 0 ≤ M)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    sqrtClampedSmulLp M hM u v = (memLp_sqrtClampedSmul hM u v).toLp _ := by
  rw [sqrtClampedSmulLp]

/-- Almost-everywhere evaluation of `sqrtClampedSmulLp` without bounds on `u`. -/
theorem sqrtClampedSmulLp_coeFn_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℝ) (hM : 0 ≤ M)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    (sqrtClampedSmulLp M hM u v : E → F) =ᵐ[μ]
      fun x ↦ Real.sqrt (max 0 (min M (u x))) • v x :=
  MemLp.coeFn_toLp _

/-- When `0 ≤ u ≤ M` a.e., `sqrtClampedSmulLp M hM u v` agrees a.e. with `x ↦ √(u x) • v x`. -/
theorem sqrtClampedSmulLp_apply_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℝ} (hM : 0 ≤ M)
    {u : Lp ℝ 2 μ} (hu : ∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ M) (v : Lp F 2 μ) :
    (sqrtClampedSmulLp M hM u v : E → F) =ᵐ[μ] fun x ↦ Real.sqrt (u x) • v x := by
  filter_upwards [sqrtClampedSmulLp_coeFn_ae M hM u v, hu] with x hx hux
  rw [hx, min_eq_right hux.2, max_eq_right hux.1]

/-- `L²` norm bound `‖sqrtClampedSmulLp M hM u v‖ ≤ √M * ‖v‖`. -/
theorem norm_sqrtClampedSmulLp_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℝ) (hM : 0 ≤ M)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    ‖sqrtClampedSmulLp M hM u v‖ ≤ Real.sqrt M * ‖v‖ := by
  have he : eLpNorm (sqrtClampedSmulLp M hM u v) 2 μ ≤ eLpNorm (Real.sqrt M • v) 2 μ := by
    refine (eLpNorm_congr_ae (sqrtClampedSmulLp_coeFn_ae M hM u v)).trans_le ?_
    refine (eLpNorm_mono_ae ?_ ?_).trans_eq
      (eLpNorm_congr_ae (Lp.coeFn_smul (Real.sqrt M) v).symm)
    · exact ((Real.continuous_sqrt.comp (continuous_const.max (continuous_const.min continuous_id)))
        |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul (Lp.aestronglyMeasurable v)
    · filter_upwards with x
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (max_le hM (min_le_left _ _))) (norm_nonneg _)
  have hle : ‖sqrtClampedSmulLp M hM u v‖ ≤ ‖Real.sqrt M • v‖ := by
    simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne he
  simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hle

/-- Joint continuity of `(u, v) ↦ sqrtClampedSmulLp M hM u v` on `L²(μ) × L²(μ; F)`. -/
theorem continuous_sqrtClampedSmulLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℝ) (hM : 0 ≤ M) :
    Continuous (fun p : Lp ℝ 2 μ × Lp F 2 μ ↦ sqrtClampedSmulLp M hM p.1 p.2) := by
  rw [continuous_iff_seqContinuous]
  rintro a ⟨u, v⟩ ha
  have hau : Tendsto (fun k ↦ (a k).1) atTop (𝓝 u) := continuous_fst.continuousAt.tendsto.comp ha
  have hav : Tendsto (fun k ↦ (a k).2) atTop (𝓝 v) := continuous_snd.continuousAt.tendsto.comp ha
  let g : ℝ → ℝ := fun r ↦ Real.sqrt (max 0 (min M r))
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.min continuous_id))
  have hg_bd : ∀ r, 0 ≤ g r ∧ g r ≤ Real.sqrt M := fun r ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (max_le hM (min_le_left _ _))⟩
  have h1 : Tendsto (fun k ↦ ‖sqrtClampedSmulLp M hM (a k).1 (a k).2 -
      sqrtClampedSmulLp M hM (a k).1 v‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hav).const_mul (Real.sqrt M))
    have hdiff : sqrtClampedSmulLp M hM (a k).1 (a k).2 - sqrtClampedSmulLp M hM (a k).1 v =
        sqrtClampedSmulLp M hM (a k).1 ((a k).2 - v) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (sqrtClampedSmulLp M hM (a k).1 (a k).2)
        (sqrtClampedSmulLp M hM (a k).1 v), sqrtClampedSmulLp_coeFn_ae M hM (a k).1 (a k).2,
        sqrtClampedSmulLp_coeFn_ae M hM (a k).1 v,
        sqrtClampedSmulLp_coeFn_ae M hM (a k).1 ((a k).2 - v), Lp.coeFn_sub (a k).2 v]
        with x hsub h1 h2 h3 h4
      rw [hsub, Pi.sub_apply, h1, h2, h3, h4, Pi.sub_apply, smul_sub]
    rw [hdiff]; exact norm_sqrtClampedSmulLp_le M hM (a k).1 ((a k).2 - v)
  have h2 : Tendsto (fun k ↦ ‖sqrtClampedSmulLp M hM (a k).1 v -
      sqrtClampedSmulLp M hM u v‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖sqrtClampedSmulLp M hM (a k).1 v -
        sqrtClampedSmulLp M hM u v‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hau.comp hns)).exists_seq_tendsto_ae
      refine ⟨ms, ?_⟩
      have hconv : Tendsto (fun j ↦ ∫ x, ‖(sqrtClampedSmulLp M hM (a (ns (ms j))).1 v -
          sqrtClampedSmulLp M hM u v : Lp F 2 μ) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
        refine (tendsto_integral_of_dominated_convergence
          (F := fun j x ↦ ‖(sqrtClampedSmulLp M hM (a (ns (ms j))).1 v -
            sqrtClampedSmulLp M hM u v : Lp F 2 μ) x‖ ^ 2)
          (f := fun _ ↦ (0 : ℝ))
          (fun x ↦ (2 * Real.sqrt M) ^ 2 * ‖v x‖ ^ 2)
          (fun _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)
          (((Lp.memLp v).integrable_norm_pow (by decide)).const_mul ((2 * Real.sqrt M) ^ 2))
          (fun j ↦ ?_) ?_).trans_eq (by rw [integral_zero])
        · filter_upwards [Lp.coeFn_sub (sqrtClampedSmulLp M hM (a (ns (ms j))).1 v)
            (sqrtClampedSmulLp M hM u v), sqrtClampedSmulLp_coeFn_ae M hM (a (ns (ms j))).1 v,
            sqrtClampedSmulLp_coeFn_ae M hM u v] with x hsub h1 h2
          rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply, h1, h2, ← sub_smul, norm_smul,
            Real.norm_eq_abs, mul_pow]
          have hab : |Real.sqrt (max 0 (min M ((a (ns (ms j))).1 x))) -
              Real.sqrt (max 0 (min M (u x)))| ≤ 2 * Real.sqrt M := by
            rw [abs_le]; constructor <;> linarith [hg_bd ((a (ns (ms j))).1 x), hg_bd (u x)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab 2) (sq_nonneg _)
        · filter_upwards [hae, ae_all_iff.mpr fun j ↦ Lp.coeFn_sub
              (sqrtClampedSmulLp M hM (a (ns (ms j))).1 v) (sqrtClampedSmulLp M hM u v),
            ae_all_iff.mpr fun j ↦ sqrtClampedSmulLp_coeFn_ae M hM (a (ns (ms j))).1 v,
            sqrtClampedSmulLp_coeFn_ae M hM u v] with x hx hsub h1 h2
          have h0 : Tendsto (fun j ↦ g ((a (ns (ms j))).1 x) - g (u x)) atTop (𝓝 0) := by
            simpa [sub_self] using (hg_cont.continuousAt.tendsto.comp hx).sub_const (g (u x))
          have hlim : Tendsto (fun j ↦ (g ((a (ns (ms j))).1 x) - g (u x)) ^ 2 * ‖v x‖ ^ 2)
              atTop (𝓝 0) := by
            simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
              (h0.pow 2).mul_const (‖v x‖ ^ 2)
          exact hlim.congr fun j ↦ by
            rw [hsub j, Pi.sub_apply, h1 j, h2, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
      exact hconv.congr fun j ↦ Lp.integral_norm_sq_eq_norm_sq _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (Real.sqrt_sq (norm_nonneg _)).symm.le) ?_
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_sub_le_norm_sub_add_norm_sub _ (sqrtClampedSmulLp M hM (a k).1 v) _)
    (by simpa using h1.add h2)

/-- Bochner `L²(0, T; L²(Ω; ℝ^N))` integrability of `t ↦ sqrtClampedSmulLp M hM (value (c t)) (m t)`
for `c ∈ L²(0, T; W^{1,2}(Ω))` and `m ∈ L²(0, T; L²(Ω; ℝ^N))`. -/
theorem memLp_sqrtClampedSmulLp {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T M : ℝ} (hM : 0 ≤ M) {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hm : MemLp m 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t)) 2
      (volume.restrict (Ioo 0 T)) := by
  have hc_val : MemLp (fun t ↦ TauCeti.W1p.value (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  refine (hm.norm.const_mul (Real.sqrt M)).of_le ?_ ?_
  · exact (continuous_sqrtClampedSmulLp M hM).comp_aestronglyMeasurable
      (hc_val.aestronglyMeasurable.prodMk hm.aestronglyMeasurable)
  · filter_upwards with t
    calc ‖sqrtClampedSmulLp M hM (TauCeti.W1p.value (c t)) (m t)‖
        ≤ Real.sqrt M * ‖m t‖ := norm_sqrtClampedSmulLp_le M hM (TauCeti.W1p.value (c t)) (m t)
      _ = ‖Real.sqrt M * ‖m t‖‖ :=
          (Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).symm

private lemma continuous_invAddClamped (δ : ℝ) (hδ : 0 < δ) :
    Continuous (fun r : ℝ ↦ (max 0 (min 1 r) + δ)⁻¹) :=
  ((continuous_const.max (continuous_const.min continuous_id)).add continuous_const).inv₀
    fun r ↦ (by linarith [le_max_left (0 : ℝ) (min 1 r)] : (0 : ℝ) < max 0 (min 1 r) + δ).ne'

private lemma invAddClamped_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    0 ≤ (max 0 (min 1 r) + δ)⁻¹ :=
  inv_nonneg.mpr (by linarith [le_max_left (0 : ℝ) (min 1 r)])

private lemma invAddClamped_le_inv {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    (max 0 (min 1 r) + δ)⁻¹ ≤ δ⁻¹ :=
  inv_anti₀ hδ (by linarith [le_max_left (0 : ℝ) (min 1 r)])

/-- `L²` integrability of `(max 0 (min 1 (u x)) + δ)⁻¹ • v x` for `δ > 0`. -/
theorem memLp_invAddClampedSmul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    MemLp (fun x ↦ (max 0 (min 1 (u x)) + δ)⁻¹ • v x) 2 μ := by
  refine (Lp.memLp v).const_smul δ⁻¹ |>.of_le ?_ ?_
  · exact ((continuous_invAddClamped δ hδ).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)).smul (Lp.aestronglyMeasurable v)
  · filter_upwards with x
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (invAddClamped_nonneg hδ (u x)),
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact mul_le_mul_of_nonneg_right (invAddClamped_le_inv hδ (u x)) (norm_nonneg _)

/-- Continuous `L²` operator `(u, v) ↦ (clamp_{[0, 1]}(u) + δ)⁻¹ • v` for `δ > 0`. -/
def invAddClampedSmulLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) : Lp F 2 μ :=
  (memLp_invAddClampedSmul hδ u v).toLp _

/-- Unfolding equality for `invAddClampedSmulLp`. -/
theorem invAddClampedSmulLp_def {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    invAddClampedSmulLp δ hδ u v = (memLp_invAddClampedSmul hδ u v).toLp _ := by
  rw [invAddClampedSmulLp]

/-- Almost-everywhere evaluation of `invAddClampedSmulLp` without bounds on `u`. -/
theorem invAddClampedSmulLp_coeFn_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    (invAddClampedSmulLp δ hδ u v : E → F) =ᵐ[μ]
      fun x ↦ (max 0 (min 1 (u x)) + δ)⁻¹ • v x :=
  MemLp.coeFn_toLp _

/-- When `0 ≤ u ≤ 1` a.e., `invAddClampedSmulLp δ hδ u v` agrees a.e. with `(u x + δ)⁻¹ • v x`. -/
theorem invAddClampedSmulLp_apply_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ)
    {u : Lp ℝ 2 μ} (hu : ∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ 1) (v : Lp F 2 μ) :
    (invAddClampedSmulLp δ hδ u v : E → F) =ᵐ[μ] fun x ↦ (u x + δ)⁻¹ • v x := by
  filter_upwards [invAddClampedSmulLp_coeFn_ae δ hδ u v, hu] with x hx hux
  rw [hx, min_eq_right hux.2, max_eq_right hux.1]

/-- Linearity of `invAddClampedSmulLp` with respect to subtraction in the second argument. -/
theorem invAddClampedSmulLp_sub_right {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℝ 2 μ) (v₁ v₂ : Lp F 2 μ) :
    invAddClampedSmulLp δ hδ u v₁ - invAddClampedSmulLp δ hδ u v₂ =
      invAddClampedSmulLp δ hδ u (v₁ - v₂) := Lp.ext <| by
  filter_upwards [Lp.coeFn_sub (invAddClampedSmulLp δ hδ u v₁) (invAddClampedSmulLp δ hδ u v₂),
    invAddClampedSmulLp_coeFn_ae δ hδ u v₁, invAddClampedSmulLp_coeFn_ae δ hδ u v₂,
    invAddClampedSmulLp_coeFn_ae δ hδ u (v₁ - v₂), Lp.coeFn_sub v₁ v₂] with x hs h1 h2 h3 h4
  rw [hs, Pi.sub_apply, h1, h2, h3, h4, Pi.sub_apply, smul_sub]

/-- `L²` norm bound `‖invAddClampedSmulLp δ hδ u v‖ ≤ δ⁻¹ * ‖v‖`. -/
theorem norm_invAddClampedSmulLp_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℝ 2 μ) (v : Lp F 2 μ) :
    ‖invAddClampedSmulLp δ hδ u v‖ ≤ δ⁻¹ * ‖v‖ := by
  have he : eLpNorm (invAddClampedSmulLp δ hδ u v) 2 μ ≤ eLpNorm (δ⁻¹ • v) 2 μ := by
    refine (eLpNorm_congr_ae (invAddClampedSmulLp_coeFn_ae δ hδ u v)).trans_le ?_
    refine (eLpNorm_mono_ae ?_ ?_).trans_eq
      (eLpNorm_congr_ae (Lp.coeFn_smul δ⁻¹ v).symm)
    · exact ((continuous_invAddClamped δ hδ).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)).smul (Lp.aestronglyMeasurable v)
    · filter_upwards with x
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (invAddClamped_nonneg hδ (u x)),
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact mul_le_mul_of_nonneg_right (invAddClamped_le_inv hδ (u x)) (norm_nonneg _)
  have hle : ‖invAddClampedSmulLp δ hδ u v‖ ≤ ‖δ⁻¹ • v‖ := by
    simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne he
  simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] using hle

/-- Joint continuity of `(u, v) ↦ invAddClampedSmulLp δ hδ u v` on `L²(μ) × L²(μ; F)`. -/
theorem continuous_invAddClampedSmulLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ) :
    Continuous (fun p : Lp ℝ 2 μ × Lp F 2 μ ↦ invAddClampedSmulLp δ hδ p.1 p.2) := by
  rw [continuous_iff_seqContinuous]
  rintro a ⟨u, v⟩ ha
  have hau : Tendsto (fun k ↦ (a k).1) atTop (𝓝 u) := continuous_fst.continuousAt.tendsto.comp ha
  have hav : Tendsto (fun k ↦ (a k).2) atTop (𝓝 v) := continuous_snd.continuousAt.tendsto.comp ha
  let g : ℝ → ℝ := fun r ↦ (max 0 (min 1 r) + δ)⁻¹
  have hg_cont : Continuous g := continuous_invAddClamped δ hδ
  have hg_bd : ∀ r, 0 ≤ g r ∧ g r ≤ δ⁻¹ := fun r ↦
    ⟨invAddClamped_nonneg hδ r, invAddClamped_le_inv hδ r⟩
  have h1 : Tendsto (fun k ↦ ‖invAddClampedSmulLp δ hδ (a k).1 (a k).2 -
      invAddClampedSmulLp δ hδ (a k).1 v‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hav).const_mul δ⁻¹)
    rw [invAddClampedSmulLp_sub_right]
    exact norm_invAddClampedSmulLp_le δ hδ (a k).1 ((a k).2 - v)
  have h2 : Tendsto (fun k ↦ ‖invAddClampedSmulLp δ hδ (a k).1 v -
      invAddClampedSmulLp δ hδ u v‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖invAddClampedSmulLp δ hδ (a k).1 v -
        invAddClampedSmulLp δ hδ u v‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hau.comp hns)).exists_seq_tendsto_ae
      refine ⟨ms, ?_⟩
      have hconv : Tendsto (fun j ↦ ∫ x, ‖(invAddClampedSmulLp δ hδ (a (ns (ms j))).1 v -
          invAddClampedSmulLp δ hδ u v : Lp F 2 μ) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
        refine (tendsto_integral_of_dominated_convergence
          (F := fun j x ↦ ‖(invAddClampedSmulLp δ hδ (a (ns (ms j))).1 v -
            invAddClampedSmulLp δ hδ u v : Lp F 2 μ) x‖ ^ 2)
          (f := fun _ ↦ (0 : ℝ))
          (fun x ↦ (2 * δ⁻¹) ^ 2 * ‖v x‖ ^ 2)
          (fun _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)
          (((Lp.memLp v).integrable_norm_pow (by decide)).const_mul ((2 * δ⁻¹) ^ 2))
          (fun j ↦ ?_) ?_).trans_eq (by rw [integral_zero])
        · filter_upwards [Lp.coeFn_sub (invAddClampedSmulLp δ hδ (a (ns (ms j))).1 v)
            (invAddClampedSmulLp δ hδ u v), invAddClampedSmulLp_coeFn_ae δ hδ (a (ns (ms j))).1 v,
            invAddClampedSmulLp_coeFn_ae δ hδ u v] with x hsub h1 h2
          rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply, h1, h2, ← sub_smul, norm_smul,
            Real.norm_eq_abs, mul_pow]
          have hab : |g ((a (ns (ms j))).1 x) - g (u x)| ≤ 2 * δ⁻¹ := by
            rw [abs_le]; constructor <;> linarith [hg_bd ((a (ns (ms j))).1 x), hg_bd (u x)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab 2) (sq_nonneg _)
        · filter_upwards [hae, ae_all_iff.mpr fun j ↦ Lp.coeFn_sub
              (invAddClampedSmulLp δ hδ (a (ns (ms j))).1 v) (invAddClampedSmulLp δ hδ u v),
            ae_all_iff.mpr fun j ↦ invAddClampedSmulLp_coeFn_ae δ hδ (a (ns (ms j))).1 v,
            invAddClampedSmulLp_coeFn_ae δ hδ u v] with x hx hsub h1 h2
          have h0 : Tendsto (fun j ↦ g ((a (ns (ms j))).1 x) - g (u x)) atTop (𝓝 0) := by
            simpa [sub_self] using (hg_cont.continuousAt.tendsto.comp hx).sub_const (g (u x))
          have hlim : Tendsto (fun j ↦ (g ((a (ns (ms j))).1 x) - g (u x)) ^ 2 * ‖v x‖ ^ 2)
              atTop (𝓝 0) := by
            simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
              (h0.pow 2).mul_const (‖v x‖ ^ 2)
          exact hlim.congr fun j ↦ by
            rw [hsub j, Pi.sub_apply, h1 j, h2, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
      exact hconv.congr fun j ↦ Lp.integral_norm_sq_eq_norm_sq _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (Real.sqrt_sq (norm_nonneg _)).symm.le) ?_
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_sub_le_norm_sub_add_norm_sub _ (invAddClampedSmulLp δ hδ (a k).1 v) _)
    (by simpa using h1.add h2)

/-- Bochner `L²(0, T; L²(Ω; ℝ^N))` stability of `invAddClampedSmulLp`. -/
theorem memLp_invAddClampedSmulLp {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T δ : ℝ} (hδ : 0 < δ) {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {v : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ invAddClampedSmulLp δ hδ (u t) (v t)) 2 (volume.restrict (Ioo 0 T)) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hmeas : AEStronglyMeasurable
      ((fun p : Lp ℝ 2 μΩ × Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ ↦
          invAddClampedSmulLp δ hδ p.1 p.2) ∘ fun t ↦ (u t, v t))
      (volume.restrict (Ioo 0 T)) :=
    (continuous_invAddClampedSmulLp δ hδ).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  refine (hv.norm.const_mul δ⁻¹).of_le hmeas ?_
  filter_upwards with t
  calc ‖invAddClampedSmulLp δ hδ (u t) (v t)‖
      ≤ δ⁻¹ * ‖v t‖ := norm_invAddClampedSmulLp_le δ hδ (u t) (v t)
    _ = ‖δ⁻¹ * ‖v t‖‖ :=
        (Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _))).symm

end GelfandAndChainRule

end Papers.arxiv_2407_10134
