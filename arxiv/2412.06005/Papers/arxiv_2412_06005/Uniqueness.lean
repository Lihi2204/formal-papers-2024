module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The Gauss image problem
   for pseudo-cones", arXiv:2412.06005, https://arxiv.org/abs/2412.06005, DOI:
   https://doi.org/10.1016/j.aim.2025.110461. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06005.GaussImage

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniqueness for the Gauss Image Problem of Restricted $C$-Pseudo-Cones

Formalizes Section `\label{sec6}` (`Theorem \ref{T6.1}`) of `arXiv:2412.06005v1`: if $\lambda$ is
an admissible Gauss dual measure that is strictly positive on nonempty open subsets of
$\Omega_{C^\circ}$ and $K, L$ are restricted $C$-pseudo-cones with $\lambda(K, \cdot) =
\lambda(L, \cdot)$, then $K$ is a positive dilate of $L$.

## Main declarations

- `exists_smul_eq_of_ae_radialGaussMapPC_eq`: if `K, L ⊆ interior C` and `radialGaussMapPC K =
  radialGaussMapPC L` a.e. on `omegaCone C` with respect to spherical Lebesgue measure, then
  `∃ c > 0, K = c • L`.
- `isCPseudoCone_smul_eq_of_gaussImageMeasure_eq`: **Theorem 6.1 (`\ref{T6.1}`)**, uniqueness up
  to positive dilation via Aleksandrov's contradiction argument.

## Source correspondence

`main.tex` (`arXiv:2412.06005v1`):
- Section `\label{sec6}`: `Theorem \ref{T6.1}`, `\eqref{6.1}`, and `\eqref{6.5}` (`L598–639`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Private geometric and analytic helpers -/

private lemma smul_mem_interior_cone_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma add_mem_interior_cone_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ C) :
    x + y ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.add_mem (interior_subset hz) hy)
    ((Homeomorph.addRight y).isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private noncomputable def unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

private lemma isPseudoOuterNormal_smul_iff_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {c : ℝ} (hc : 0 < c) {y u : E} :
    IsPseudoOuterNormal (c • K) (c • y) u ↔ IsPseudoOuterNormal K y u := by
  have himg : (Homeomorph.smulOfNeZero c hc.ne') '' K = c • K := by
    ext z; simp only [Set.mem_image, Homeomorph.smulOfNeZero_apply, Set.mem_smul_set]
  have hfr : (Homeomorph.smulOfNeZero c hc.ne') '' frontier K = frontier (c • K) := by
    rw [← himg, (Homeomorph.smulOfNeZero c hc.ne').image_frontier]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hfr ▸ ⟨y, h.mem_frontier, rfl⟩, h.norm_eq_one, ?_⟩⟩
  · obtain ⟨w, hw, hwy⟩ := hfr ▸ h.mem_frontier
    change c • w = c • y at hwy
    refine ⟨(smul_right_injective E hc.ne' hwy) ▸ hw, h.norm_eq_one, fun z hz ↦ ?_⟩
    have hle := h.inner_sub_le (Set.smul_mem_smul_set hz)
    rw [← smul_sub, real_inner_smul_left] at hle
    exact nonpos_of_mul_nonpos_right hle hc
  · rintro _ ⟨z, hz, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (h.inner_sub_le hz)

private lemma zero_notMem_interior_of_isCPseudoCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    (0 : E) ∉ interior (C : Set E) := by
  intro h0
  obtain ⟨y, hyK⟩ := hK.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ hK.zero_notMem (h ▸ hyK)
  set t : ℝ := r / (2 * ‖y‖)
  have ht_pos : 0 < t := div_pos hr (mul_pos two_pos hyn)
  have hmemC : t • (-y) ∈ (C : Set E) := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hyn.ne']; exact half_lt_self hr
  have hneg_y : -y ∈ (C : Set E) := by
    have h1 := C.smul_mem hmemC (inv_pos.mpr ht_pos).le
    rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at h1
  exact hK.zero_notMem (by simpa [add_neg_cancel] using hK.add_mem_of_mem_cone hyK hneg_y)

private lemma lipschitzOnWith_sub_local {α : Type*} [PseudoMetricSpace α]
    {K₁ K₂ : ℝ≥0} {f g : α → ℝ} {s : Set α}
    (hf : LipschitzOnWith K₁ f s) (hg : LipschitzOnWith K₂ g s) :
    LipschitzOnWith (K₁ + K₂) (fun x ↦ f x - g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 := hf.dist_le_mul x hx y hy; have h2 := hg.dist_le_mul x hx y hy
  rw [NNReal.coe_add, add_mul, Real.dist_eq,
    show (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) by ring]
  refine (abs_sub _ _).trans ?_; rw [← Real.dist_eq, ← Real.dist_eq]; linarith

private lemma hasFDerivAt_log_inv_pseudoRadialFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hxU : x ∈ interior (C : Set E)) (hx0 : x ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun y ↦ (pseudoRadialFun K y)⁻¹) x) :
    HasFDerivAt (fun y ↦ Real.log (pseudoRadialFun K y)⁻¹)
      (⟪x, (radialGaussMapPC K (unitVec hx0)).1⟫⁻¹ •
        InnerProductSpace.toDual ℝ E (radialGaussMapPC K (unitVec hx0)).1) x := by
  let f : E → ℝ := fun y ↦ (pseudoRadialFun K y)⁻¹
  let v : Metric.sphere (0 : E) 1 := unitVec hx0
  let u : Metric.sphere (0 : E) 1 := radialGaussMapPC K v
  have hv_om : v ∈ omegaCone C :=
    smul_mem_interior_cone_local (inv_pos.mpr (norm_pos_iff.mpr hx0)) hxU
  have hnor : IsPseudoOuterNormal K (pseudoRadialMap K v) u.1 :=
    isPseudoOuterNormal_radialGaussMapPC hK hv_om
  have hu0 : u.1 ≠ 0 := fun h ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h] at h1
  have hv_intP : v.1 ∈ interior (polarCone (polarCone C) : Set E) := by rwa [polarCone_polarCone]
  have hvu_neg : ⟪v.1, u.1⟫ < 0 :=
    (interior_polarCone_iff (polarCone C) v.1).mp hv_intP u.1 (hnor.mem_polarCone hK) hu0
  have hrpos_v : 0 < pseudoRadialFun K v.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv_om)).1
  have hden_pos : 0 < -⟪pseudoRadialMap K v, u.1⟫ := by
    rw [pseudoRadialMap_def, real_inner_smul_left, neg_pos]
    exact mul_neg_of_pos_of_neg hrpos_v hvu_neg
  let c₀ : ℝ := (-⟪pseudoRadialMap K v, u.1⟫)⁻¹
  let L₁ : StrongDual ℝ E := c₀ • (-InnerProductSpace.toDual ℝ E u.1)
  have hL₁_apply : ∀ z : E, L₁ z = c₀ * (-⟪z, u.1⟫) := fun z ↦ by
    simp [L₁, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hle : ∀ z ∈ interior (C : Set E), f z ≤ L₁ z := fun z hz ↦ by
    obtain ⟨hrz_pos, hrz_mem, _⟩ :=
      exists_smul_eq_pseudoRadialFun hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hz)
    have hsup := hnor.inner_le hrz_mem
    rw [real_inner_smul_left] at hsup
    have hf_pos : 0 < f z := inv_pos.mpr hrz_pos
    have hmul : f z * (-⟪pseudoRadialMap K v, u.1⟫) ≤ -⟪z, u.1⟫ := by
      calc f z * (-⟪pseudoRadialMap K v, u.1⟫)
          ≤ f z * (pseudoRadialFun K z * (-⟪z, u.1⟫)) :=
            mul_le_mul_of_nonneg_left (by linarith) hf_pos.le
        _ = -⟪z, u.1⟫ := by
            dsimp [f]; rw [← mul_assoc, inv_mul_cancel₀ hrz_pos.ne', one_mul]
    rw [hL₁_apply, mul_comm]; exact (le_mul_inv_iff₀ hden_pos).mpr hmul
  have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hfx_eq : f x = L₁ x := by
    have hx_smul : x = ‖x‖ • v.1 := by
      change x = ‖x‖ • (‖x‖⁻¹ • x); rw [smul_smul, mul_inv_cancel₀ hx_norm.ne', one_smul]
    have hfx_hom : f x = ‖x‖ * f v.1 := by
      nth_rw 1 [hx_smul]; dsimp [f]; rw [pseudoRadialFun_smul_pos hx_norm, mul_inv, inv_inv]
    rw [hL₁_apply, hfx_hom]; nth_rw 2 [hx_smul]
    dsimp [c₀, f]; rw [real_inner_smul_left, pseudoRadialMap_def, real_inner_smul_left]
    field_simp [hrpos_v.ne', hvu_neg.ne]
  have hmin : IsLocalMin (fun z ↦ L₁ z - f z) x := by
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds hxU) fun z hz ↦ ?_
    change L₁ x - f x ≤ L₁ z - f z; rw [hfx_eq, sub_self, sub_nonneg]; exact hle z hz
  have hf_fderiv : HasFDerivAt f L₁ x := by
    have heq : L₁ = fderiv ℝ f x :=
      sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (L₁.hasFDerivAt.sub hdiff.hasFDerivAt))
    exact heq ▸ hdiff.hasFDerivAt
  have hfx_pos : 0 < f x := inv_pos.mpr
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hxU)).1
  have hprod : f x * (-⟪pseudoRadialMap K v, u.1⟫) = -⟪x, u.1⟫ := by
    rw [hfx_eq, hL₁_apply]; dsimp [c₀]
    rw [mul_comm _ (-⟪x, u.1⟫), mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one]
  have hder_eq : (f x)⁻¹ • L₁ = ⟪x, u.1⟫⁻¹ • InnerProductSpace.toDual ℝ E u.1 := by
    ext z
    simp only [smul_apply, smul_eq_mul, hL₁_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_comm]
    dsimp [c₀]
    rw [← mul_assoc, ← mul_inv, hprod, inv_neg, mul_neg, neg_mul, neg_neg]
  simpa only [hder_eq] using hf_fderiv.log hfx_pos.ne'

private lemma volume_ae_unitVec_notMem_of_toSphere_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    {S : Set (Metric.sphere (0 : E) 1)} (hS : (volume : Measure E).toSphere S = 0) :
    ∀ᵐ x ∂(volume : Measure E), ∀ hx : x ≠ 0, unitVec hx ∉ S := by
  let T : Set (Metric.sphere (0 : E) 1) := toMeasurable (volume : Measure E).toSphere S
  let P : Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) := T ×ˢ Set.univ
  have hprod_zero :
      ((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) P = 0 := by
    rw [Measure.prod_prod, (measure_toMeasurable S).trans hS, zero_mul]
  have hpre_zero :
      ((volume : Measure E).comap Subtype.val) (homeomorphUnitSphereProd E ⁻¹' P) = 0 := by
    rwa [← ((volume : Measure E).measurePreserving_homeomorphUnitSphereProd).measure_preimage
      ((measurableSet_toMeasurable _ S).prod MeasurableSet.univ).nullMeasurableSet] at hprod_zero
  have hA_zero : volume (Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' P)) = 0 := by
    rwa [comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl] at hpre_zero
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hA_zero
  simp only [mem_ofPred_eq, not_forall, Classical.not_not] at hx
  obtain ⟨hx0, hxS⟩ := hx; refine ⟨⟨x, hx0⟩, ⟨?_, Set.mem_univ _⟩, rfl⟩
  have hfst : ((homeomorphUnitSphereProd E ⟨x, hx0⟩).1 : E) = (unitVec hx0).1 := by simp [unitVec]
  rw [Subtype.ext hfst]; exact subset_toMeasurable (volume : Measure E).toSphere S hxS

private lemma const_on_open_convex_of_locallyLipschitz_ae_hasFDerivAt_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty)
    {φ : E → ℝ} (hφ_lip : LocallyLipschitzOn U φ)
    (hφ_ae : ∀ᵐ x ∂(volume : Measure E), x ∈ U → HasFDerivAt φ (0 : E →L[ℝ] ℝ) x) :
    ∃ C₀ : ℝ, ∀ x ∈ U, φ x = C₀ := by
  let N : Set E := {y ∈ U | ¬ HasFDerivAt φ (0 : E →L[ℝ] ℝ) y}
  let N₀ : Set E := toMeasurable (volume : Measure E) N
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable (volume : Measure E) N
  have hN₀_zero : volume N₀ = 0 := (measure_toMeasurable N).trans <| by
    rw [ae_iff] at hφ_ae
    exact measure_mono_null (fun y hy ↦ by simp only [mem_ofPred_eq, not_imp]; exact hy) hφ_ae
  have hloc : IsLocallyConstant (U.domRestrict φ) := by
    rw [IsLocallyConstant.iff_exists_open]; rintro ⟨x₀, hx₀⟩
    obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀)
    set r : ℝ := r' / 2; have hr : 0 < r := half_pos hr'
    have hcb_sub : Metric.closedBall x₀ r ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr')).trans hball'
    obtain ⟨L₀, hL₀⟩ := (hφ_lip.mono hcb_sub).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x₀ r)
    refine ⟨Subtype.val ⁻¹' Metric.ball x₀ (r / 2),
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self (half_pos hr), ?_⟩
    rintro ⟨b, hbU⟩ hb; change φ b = φ x₀
    let a : E := x₀; let B : Set E := Metric.ball (0 : E) (r / 4); let I : Set ℝ := Set.Icc 0 1
    let F : E × ℝ → E := fun p ↦ a + p.1 + p.2 • (b - a)
    have hF_mem : ∀ s ∈ B, ∀ t ∈ I, F (s, t) ∈ Metric.closedBall x₀ r := fun s hs t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show F (s, t) - x₀ = s + t • (b - x₀) by dsimp [F, a]; abel]
      have hb_n : ‖b - x₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
      have hs_n : ‖s‖ < r / 4 := by simpa [B, Metric.mem_ball, dist_zero_right] using hs
      calc ‖s + t • (b - x₀)‖ ≤ ‖s‖ + ‖t • (b - x₀)‖ := norm_add_le _ _
        _ = ‖s‖ + t * ‖b - x₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ r / 4 + 1 * (r / 2) := by gcongr; exact ht.2
        _ ≤ r := by linarith
    let S : Set (E × ℝ) := (B ×ˢ I) ∩ F ⁻¹' N₀
    have hS_meas : MeasurableSet S :=
      (Metric.isOpen_ball.measurableSet.prod measurableSet_Icc).inter
        (hN₀_meas.preimage (by fun_prop))
    have hprod_S : (volume.prod (volume : Measure ℝ)) S = 0 := by
      rw [Measure.prod_apply_symm hS_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
      refine measure_mono_null (t := (fun s : E ↦ F (s, t)) ⁻¹' N₀) (fun _ hs ↦ hs.2) ?_
      have htr : (fun s : E ↦ F (s, t)) ⁻¹' N₀ =
          (fun s : E ↦ s + (a + t • (b - a))) ⁻¹' N₀ := by
        ext s; simp [F, add_assoc, add_left_comm]
      rw [htr, measure_preimage_add_right, hN₀_zero]
    have hae_s : ∀ᵐ s ∂(volume : Measure E), volume {t : ℝ | (s, t) ∈ S} = 0 := by
      rw [Measure.prod_apply hS_meas] at hprod_S
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mp hprod_S
    have hchoose : ∀ k : ℕ, ∃ s ∈ Metric.ball (0 : E) (min (r / 4) (1 / (k + 1 : ℕ))),
        volume {t : ℝ | (s, t) ∈ S} = 0 := fun k ↦ by
      let Bk : Set E := Metric.ball (0 : E) (min (r / 4) (1 / (k + 1 : ℕ)))
      have hBk_pos : 0 < volume Bk := Metric.isOpen_ball.measure_pos _
        ⟨0, Metric.mem_ball_self (lt_min (by positivity) (by positivity))⟩
      by_contra! hnot
      exact hBk_pos.ne' (measure_mono_null (fun s hs ↦ hnot s hs) (ae_iff.mp hae_s))
    choose s hs_ball hs_null using hchoose
    have hs_tend : Tendsto s atTop (𝓝 (0 : E)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ le_of_lt <| by
          simpa [Metric.mem_ball, dist_zero_right] using
            (Metric.mem_ball.mp (hs_ball k)).trans_le (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hstep : ∀ k : ℕ, φ (b + s k) = φ (a + s k) := fun k ↦ by
      let sk := s k
      have hsk_B : sk ∈ B := Metric.ball_subset_ball (min_le_left _ _) (hs_ball k)
      let γ : ℝ → E := fun t ↦ F (sk, t)
      have hγ_lip : LipschitzOnWith (L₀ * ‖b - a‖₊) (φ ∘ γ) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        refine hL₀.comp (LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ ?_)
          (fun t ht ↦ hF_mem sk hsk_B t ht)
        rw [dist_eq_norm, show γ t₁ - γ t₂ = (t₁ - t₂) • (b - a) by dsimp [γ, F]; module,
          norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm, coe_nnNorm]
      have hftc := hγ_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
      have hae_deriv : ∀ᵐ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → deriv (φ ∘ γ) t = 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hs_null k)] with t ht htIoc
        have htI : t ∈ I := Set.Ioc_subset_Icc_self htIoc
        have hfd : HasFDerivAt φ (0 : E →L[ℝ] ℝ) (γ t) := by
          by_contra hno
          exact ht ⟨⟨hsk_B, htI⟩, subset_toMeasurable (volume : Measure E) N
            ⟨hcb_sub (hF_mem sk hsk_B t htI), hno⟩⟩
        have hγ_d : HasDerivAt γ (b - a) t := by
          simpa [γ, F, add_assoc] using ((hasDerivAt_id t).smul_const (b - a)).const_add (a + sk)
        exact (by simpa using hfd.comp_hasDerivAt t hγ_d : HasDerivAt (φ ∘ γ) 0 t).deriv
      have hint_zero : ∫ t in (0 : ℝ)..1, deriv (φ ∘ γ) t = 0 := by
        rw [intervalIntegral.integral_congr_ae
          (by rw [Set.uIoc_of_le zero_le_one]; exact hae_deriv)]
        simp
      rw [hint_zero] at hftc
      change (0 : ℝ) = φ (γ 1) - φ (γ 0) at hftc
      rw [show γ 1 = b + sk by dsimp [γ, F]; simp; abel,
        show γ 0 = a + sk by dsimp [γ, F]; simp] at hftc
      linarith
    have hta : Tendsto (fun k ↦ φ (a + s k)) atTop (𝓝 (φ a)) :=
      (hφ_lip.continuousOn.continuousAt (hU_open.mem_nhds hx₀)).tendsto.comp
        (by simpa using tendsto_const_nhds.add hs_tend)
    have htb : Tendsto (fun k ↦ φ (b + s k)) atTop (𝓝 (φ b)) :=
      (hφ_lip.continuousOn.continuousAt (hU_open.mem_nhds hbU)).tendsto.comp
        (by simpa using tendsto_const_nhds.add hs_tend)
    exact tendsto_nhds_unique htb (hta.congr fun k ↦ (hstep k).symm)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU_conv.isPreconnected
  obtain ⟨x₁, hx₁⟩ := hU_ne
  exact ⟨φ x₁, fun x hx ↦ by
    simpa [Set.domRestrict_apply] using hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨x₁, hx₁⟩)⟩

/-! ### Part 1: Radial Gauss map agreement implies positive dilation -/

/-- If `K, L ⊆ interior C` are $C$-pseudo-cones whose radial Gauss maps agree almost everywhere on
`omegaCone C` with respect to spherical Lebesgue measure, then `K` is a positive dilate of `L`. -/
theorem exists_smul_eq_of_ae_radialGaussMapPC_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K L : Set E}
    (hK : IsCPseudoCone C K) (hL : IsCPseudoCone C L)
    (hK_sub : K ⊆ interior (C : Set E)) (hL_sub : L ⊆ interior (C : Set E))
    (hae : ∀ᵐ v ∂((volume : Measure E).toSphere),
      v ∈ omegaCone C → radialGaussMapPC K v = radialGaussMapPC L v) :
    ∃ c : ℝ, 0 < c ∧ K = c • L := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  let U : Set E := interior (C : Set E)
  let fK : E → ℝ := fun y ↦ (pseudoRadialFun K y)⁻¹
  let fL : E → ℝ := fun y ↦ (pseudoRadialFun L y)⁻¹
  let φ : E → ℝ := fun y ↦ Real.log (fK y) - Real.log (fL y)
  have hconcK : ConcaveOn ℝ U fK := (concaveOn_inv_pseudoRadialFun hK.isPseudoCone).subset
    (interior_cone_subset_radialConeDomain hK) C.convex.interior
  have hconcL : ConcaveOn ℝ U fL := (concaveOn_inv_pseudoRadialFun hL.isPseudoCone).subset
    (interior_cone_subset_radialConeDomain hL) C.convex.interior
  have hfK_lip : LocallyLipschitzOn U fK := hconcK.locallyLipschitzOn isOpen_interior
  have hfL_lip : LocallyLipschitzOn U fL := hconcL.locallyLipschitzOn isOpen_interior
  have hlog_lip : LocallyLipschitzOn (Set.Ioi (0 : ℝ)) Real.log :=
    (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).locallyLipschitzOn (convex_Ioi 0)
  have hfK_pos : ∀ x ∈ U, 0 < fK x := fun x hx ↦ inv_pos.mpr
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hx)).1
  have hfL_pos : ∀ x ∈ U, 0 < fL x := fun x hx ↦ inv_pos.mpr
    (exists_smul_eq_pseudoRadialFun hL.isPseudoCone
      (interior_cone_subset_radialConeDomain hL hx)).1
  have hφ_lip : LocallyLipschitzOn U φ := fun x hx ↦ by
    obtain ⟨K₁, t₁, ht₁, hLip₁⟩ := hfK_lip hx
    obtain ⟨K₂, t₂, ht₂, hLip₂⟩ := hfL_lip hx
    obtain ⟨L₁, u₁, hu₁, hLipL₁⟩ := hlog_lip (hfK_pos x hx)
    obtain ⟨L₂, u₂, hu₂, hLipL₂⟩ := hlog_lip (hfL_pos x hx)
    rw [isOpen_Ioi.nhdsWithin_eq (hfK_pos x hx)] at hu₁
    rw [isOpen_Ioi.nhdsWithin_eq (hfL_pos x hx)] at hu₂
    let t : Set E := t₁ ∩ t₂ ∩ (fK ⁻¹' u₁) ∩ (fL ⁻¹' u₂)
    have ht_mem : t ∈ 𝓝[U] x :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ht₁ ht₂)
        ((hfK_lip.continuousOn x hx).preimage_mem_nhdsWithin hu₁))
        ((hfL_lip.continuousOn x hx).preimage_mem_nhdsWithin hu₂)
    refine ⟨L₁ * K₁ + L₂ * K₂, t, ht_mem, lipschitzOnWith_sub_local ?_ ?_⟩
    · exact hLipL₁.comp (hLip₁.mono fun _ h ↦ h.1.1.1) fun _ h ↦ h.1.2
    · exact hLipL₂.comp (hLip₂.mono fun _ h ↦ h.1.1.2) fun _ h ↦ h.2
  have hae_S : (volume : Measure E).toSphere
      {v ∈ omegaCone C | radialGaussMapPC K v ≠ radialGaussMapPC L v} = 0 := by
    rw [ae_iff] at hae; simpa only [not_imp] using hae
  have hφ_ae : ∀ᵐ x ∂(volume : Measure E), x ∈ U → HasFDerivAt φ (0 : E →L[ℝ] ℝ) x := by
    filter_upwards [volume_ae_unitVec_notMem_of_toSphere_eq_zero hae_S,
      hconcK.ae_differentiableAt (μ := (volume : Measure E)) isOpen_interior,
      hconcL.ae_differentiableAt (μ := (volume : Measure E)) isOpen_interior]
      with x hvec hdK hdL hxU
    have hx0 : x ≠ 0 := fun h ↦ zero_notMem_interior_of_isCPseudoCone hK (h ▸ hxU)
    have hv_om : unitVec hx0 ∈ omegaCone C :=
      smul_mem_interior_cone_local (inv_pos.mpr (norm_pos_iff.mpr hx0)) hxU
    have hrad_eq : radialGaussMapPC K (unitVec hx0) = radialGaussMapPC L (unitVec hx0) := by
      by_contra hne; exact hvec hx0 ⟨hv_om, hne⟩
    have hfdK := hasFDerivAt_log_inv_pseudoRadialFun hK hxU hx0 (hdK hxU)
    have hfdL := hasFDerivAt_log_inv_pseudoRadialFun hL hxU hx0 (hdL hxU)
    rw [← hrad_eq] at hfdL; simpa [φ, fK, fL] using hfdK.fun_sub hfdL
  obtain ⟨C₀, hC₀⟩ := const_on_open_convex_of_locallyLipschitz_ae_hasFDerivAt_zero
    isOpen_interior C.convex.interior hint hφ_lip hφ_ae
  set c : ℝ := Real.exp (-C₀); have hc_pos : 0 < c := Real.exp_pos (-C₀)
  have hrad_eq : ∀ x ∈ U, pseudoRadialFun K x = pseudoRadialFun (c • L) x := fun x hxU ↦ by
    have hlog_div : Real.log (fK x / fL x) = C₀ := by
      rw [Real.log_div (hfK_pos x hxU).ne' (hfL_pos x hxU).ne']; exact hC₀ x hxU
    have hinv : (pseudoRadialFun K x)⁻¹ = Real.exp C₀ * (pseudoRadialFun L x)⁻¹ :=
      (div_eq_iff (hfL_pos x hxU).ne').mp
        (by rw [← hlog_div, Real.exp_log (div_pos (hfK_pos x hxU) (hfL_pos x hxU))])
    rw [pseudoRadialFun_set_smul hc_pos]
    calc pseudoRadialFun K x = ((pseudoRadialFun K x)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (Real.exp C₀ * (pseudoRadialFun L x)⁻¹)⁻¹ := by rw [hinv]
      _ = c * pseudoRadialFun L x := by rw [mul_inv, inv_inv, ← Real.exp_neg]
  have hL_smul_cp : IsCPseudoCone C (c • L) := hL.smul_pos hc_pos
  have hcL_sub : c • L ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩; exact smul_mem_interior_cone_local hc_pos (hL_sub hy)
  refine ⟨c, hc_pos, Subset.antisymm ?_ ?_⟩
  · intro x hxK; have hxU : x ∈ U := hK_sub hxK
    have hleK : pseudoRadialFun K x ≤ 1 :=
      (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
        (interior_cone_subset_radialConeDomain hK hxU) zero_lt_one).mp (by simpa using hxK)
    rw [hrad_eq x hxU] at hleK
    simpa using (smul_mem_iff_pseudoRadialFun_le hL_smul_cp.isPseudoCone
      (interior_cone_subset_radialConeDomain hL_smul_cp hxU) zero_lt_one).mpr hleK
  · intro x hxcL; have hxU : x ∈ U := hcL_sub hxcL
    have hlecL : pseudoRadialFun (c • L) x ≤ 1 :=
      (smul_mem_iff_pseudoRadialFun_le hL_smul_cp.isPseudoCone
        (interior_cone_subset_radialConeDomain hL_smul_cp hxU) zero_lt_one).mp
        (by simpa using hxcL)
    rw [← hrad_eq x hxU] at hlecL
    simpa using (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hxU) zero_lt_one).mpr hlecL

/-! ### Part 2: Aleksandrov contradiction and Theorem 6.1 -/

private lemma pseudoRadialMap_of_frontier_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {M : Set E} (hM : IsCPseudoCone C M)
    {y : E} (hy_fr : y ∈ frontier M) (hy_int : y ∈ interior (C : Set E)) :
    ∃ hy0 : y ≠ 0, unitVec hy0 ∈ omegaCone C ∧ pseudoRadialMap M (unitVec hy0) = y := by
  have hy0 : y ≠ 0 := fun h ↦ zero_notMem_interior_of_isCPseudoCone hM (h ▸ hy_int)
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let v : Metric.sphere (0 : E) 1 := unitVec hy0
  have hv_om : v ∈ omegaCone C := smul_mem_interior_cone_local (inv_pos.mpr hyn) hy_int
  have hv_dom := omegaCone_subset_omegaConeSet hM hv_om
  have hsmul : ‖y‖ • v.1 = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y; rw [smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
  have hle : pseudoRadialFun M v.1 ≤ ‖y‖ :=
    (smul_mem_iff_pseudoRadialFun_le hM.isPseudoCone hv_dom hyn).mp
      (hsmul.symm ▸ hM.isClosed.frontier_subset hy_fr)
  have hge : ‖y‖ ≤ pseudoRadialFun M v.1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨_, hr_mem, _⟩ := exists_smul_eq_pseudoRadialFun hM.isPseudoCone hv_dom
    let U : Set E := {z : E | z - pseudoRadialMap M v ∈ interior (C : Set E)}
    have hyU : y ∈ U := by
      have heq : y - pseudoRadialMap M v = (‖y‖ - pseudoRadialFun M v.1) • v.1 := by
        rw [pseudoRadialMap_def, sub_smul, hsmul]
      change y - pseudoRadialMap M v ∈ interior (C : Set E)
      rw [heq]; exact smul_mem_interior_cone_local (sub_pos.mpr hlt) hv_om
    exact hy_fr.2 (interior_maximal (fun z hz ↦ by
        rw [show z = pseudoRadialMap M v + (z - pseudoRadialMap M v) by abel]
        exact hM.add_mem_of_mem_cone hr_mem (interior_subset hz))
      (isOpen_interior.preimage (continuous_id.sub continuous_const)) hyU)
  exact ⟨hy0, hv_om, by rw [pseudoRadialMap_def, le_antisymm hle hge, hsmul]⟩

private lemma isOpen_omegaDualCone_sdiff_radialGaussImage_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {M A B : Set E}
    (hM : IsInternalCPseudoCone C M) (hA : IsCPseudoCone C A) (hB : IsCPseudoCone C B) :
    IsOpen (omegaDualCone C \ radialGaussImage C M
      {v ∈ omegaCone C | pseudoRadialFun A v.1 ≤ pseudoRadialFun B v.1}) := by
  let S : Set (Metric.sphere (0 : E) 1) :=
    {v ∈ omegaCone C | pseudoRadialFun A v.1 ≤ pseudoRadialFun B v.1}
  have hS_sub : S ⊆ omegaCone C := fun _ hv ↦ hv.1
  rw [Metric.isOpen_iff]; intro u₀ hu₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_omegaDualCone C) u₀ hu₀.1
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨a, ha, hbound⟩ := exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
    isClosed_closedBall.isCompact ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub)
  obtain ⟨p, hpM⟩ := hM.isCPseudoCone.nonempty
  by_contra hnot; push Not at hnot
  have hstep : ∀ n : ℕ, ∃ u : Metric.sphere (0 : E) 1,
      dist u u₀ < min (r / 2) (1 / (n + 1 : ℕ)) ∧ u ∈ radialGaussImage C M S := fun n ↦ by
    obtain ⟨u, hu_ball, hu_not⟩ := Set.not_subset.mp
      (hnot (min (r / 2) (1 / (n + 1 : ℕ))) (lt_min (half_pos hr) (by positivity)))
    have hu_om : u ∈ omegaDualCone C :=
      hr_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr).le) hu_ball)
    exact ⟨u, hu_ball, by_contra fun hu_not_rg ↦ hu_not ⟨hu_om, hu_not_rg⟩⟩
  choose u hu_dist hu_rg using hstep
  have hu_tend : Tendsto u atTop (𝓝 u₀) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ le_of_lt <| by
        simpa [Nat.cast_add, Nat.cast_one] using (hu_dist n).trans_le (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv_mem hnor_v using fun n ↦ (mem_radialGaussImage_of_subset hS_sub).mp (hu_rg n)
  let y : ℕ → E := fun n ↦ pseudoRadialMap M (v n)
  have hy_bdd : ∀ n, y n ∈ Metric.closedBall (0 : E) (‖p‖ / a) := fun n ↦ by
    have h1 := hbound (y n) (hM.isCPseudoCone.subset ((hnor_v n).mem hM.isCPseudoCone.isClosed))
      (u n) (Metric.mem_closedBall.mpr ((hu_dist n).le.trans (min_le_left _ _)))
    have h2 : -⟪y n, (u n).1⟫ ≤ -⟪p, (u n).1⟫ := neg_le_neg ((hnor_v n).inner_le hpM)
    have h3 : -⟪p, (u n).1⟫ ≤ ‖p‖ := by
      have hcs := abs_real_inner_le_norm p (u n).1
      rw [norm_eq_of_mem_sphere (u n), mul_one] at hcs
      linarith [(neg_le_abs _).trans hcs]
    rw [Metric.mem_closedBall, dist_zero_right]; exact (le_div_iff₀' ha).mpr (by linarith)
  obtain ⟨y₀, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E) (‖p‖ / a)).tendsto_subseq hy_bdd
  have hnor_y₀ : IsPseudoOuterNormal M y₀ u₀.1 :=
    ⟨isClosed_frontier.mem_of_tendsto hφ_tend
        (Eventually.of_forall fun k ↦ (hnor_v (φ k)).mem_frontier),
      norm_eq_of_mem_sphere u₀, fun z hzM ↦ le_of_tendsto ((tendsto_const_nhds.sub hφ_tend).inner
        (continuous_subtype_val.continuousAt.tendsto.comp (hu_tend.comp hφ_mono.tendsto_atTop)))
        (Eventually.of_forall fun k ↦ (hnor_v (φ k)).inner_sub_le hzM)⟩
  obtain ⟨hy₀_ne, hv₀_om, hv₀_rad⟩ := pseudoRadialMap_of_frontier_mem_interior
    hM.isCPseudoCone hnor_y₀.mem_frontier (hM.mem_interior hu₀.1 hnor_y₀)
  let v₀ : Metric.sphere (0 : E) 1 := unitVec hy₀_ne
  have hv_coe : ∀ n, (v n : E) = ‖y n‖⁻¹ • y n := fun n ↦ by
    have hrpos := (exists_smul_eq_pseudoRadialFun hM.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hM.isCPseudoCone (hS_sub (hv_mem n)))).1
    dsimp [y]
    rw [norm_pseudoRadialMap, pseudoRadialMap_def, smul_smul, inv_mul_cancel₀ hrpos.ne',
      one_smul]
  have hv_tend : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 v₀) := tendsto_subtype_rng.mpr <| by
    have hinv : Tendsto (fun k ↦ ‖y (φ k)‖⁻¹ • y (φ k)) atTop (𝓝 (‖y₀‖⁻¹ • y₀)) :=
      (hφ_tend.norm.inv₀ (norm_ne_zero_iff.mpr hy₀_ne)).smul hφ_tend
    simpa only [hv_coe, v₀, unitVec] using hinv
  have htA : Tendsto (fun k ↦ pseudoRadialFun A (v (φ k)).1) atTop
      (𝓝 (pseudoRadialFun A v₀.1)) :=
    ((continuousOn_pseudoRadialFun_omegaCone hA).continuousAt
      ((isOpen_omegaCone C).mem_nhds hv₀_om)).tendsto.comp hv_tend
  have htB : Tendsto (fun k ↦ pseudoRadialFun B (v (φ k)).1) atTop
      (𝓝 (pseudoRadialFun B v₀.1)) :=
    ((continuousOn_pseudoRadialFun_omegaCone hB).continuousAt
      ((isOpen_omegaCone C).mem_nhds hv₀_om)).tendsto.comp hv_tend
  have hv₀_S : v₀ ∈ S := ⟨hv₀_om, le_of_tendsto_of_tendsto htA htB
    (Eventually.of_forall fun k ↦ (hv_mem (φ k)).2)⟩
  exact hu₀.2 ((mem_radialGaussImage_of_subset hS_sub).mpr
    ⟨v₀, hv₀_S, by simpa [v₀, hv₀_rad] using hnor_y₀⟩)

private lemma radialGaussImage_subset_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {K' L : Set E}
    (hK' : IsInternalCPseudoCone C K') (hL : IsRestrictedCPseudoCone C L) :
    let η' : Set (Metric.sphere (0 : E) 1) :=
      {v ∈ omegaCone C | pseudoRadialFun K' v.1 < pseudoRadialFun L v.1}
    radialGaussImage C L η' ⊆ radialGaussImage C K' η' := by
  intro η' u hu
  have hη'_sub : η' ⊆ omegaCone C := fun _ hv ↦ hv.1
  obtain ⟨v, hv_η', hnor_L⟩ := (mem_radialGaussImage_of_subset hη'_sub).mp hu
  have hv_om : v ∈ omegaCone C := hv_η'.1
  have hu_om : u ∈ omegaDualCone C := hL.mem_omegaDualCone hnor_L
  let v' : Metric.sphere (0 : E) 1 := revRadialGaussMapPC K' u
  have hv'_om : v' ∈ omegaCone C := hK'.revRadialGaussMapPC_mem_omegaCone hu_om
  have hrad_v' : pseudoRadialMap K' v' = revSphericalImageMap K' u :=
    pseudoRadialMap_revRadialGaussMapPC hK'.isCPseudoCone hu_om
      (hK'.revSphericalImageMap_mem_interior hu_om)
  have hnor_K' : IsPseudoOuterNormal K' (pseudoRadialMap K' v') u.1 := by
    rw [hrad_v']
    obtain ⟨w, hw, hnor⟩ := (mem_revSphericalImage_iff_exists_isPseudoOuterNormal
      hK'.isCPseudoCone (Set.singleton_subset_iff.mpr (subset_closure hu_om))).mp
      (revSphericalImageMap_mem hK'.isCPseudoCone hu_om)
    rwa [Set.mem_singleton_iff.mp hw] at hnor
  have hvu_neg : ⟪v.1, u.1⟫ < 0 := by
    rw [real_inner_comm]
    exact (interior_polarCone_iff C u.1).mp hu_om v.1 (interior_subset hv_om)
      fun h ↦ zero_notMem_interior_of_isCPseudoCone hK'.isCPseudoCone (h ▸ hv_om)
  have hrK'_mem : pseudoRadialMap K' v ∈ K' :=
    (exists_smul_eq_pseudoRadialFun hK'.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hK'.isCPseudoCone hv_om)).2.1
  have hstrict : ⟪pseudoRadialMap L v, u.1⟫ < ⟪pseudoRadialMap K' v', u.1⟫ := calc
    ⟪pseudoRadialMap L v, u.1⟫
        = pseudoRadialFun L v.1 * ⟪v.1, u.1⟫ := by rw [pseudoRadialMap_def, real_inner_smul_left]
    _ < pseudoRadialFun K' v.1 * ⟪v.1, u.1⟫ := mul_lt_mul_of_neg_right hv_η'.2 hvu_neg
    _ = ⟪pseudoRadialMap K' v, u.1⟫ := by rw [pseudoRadialMap_def, real_inner_smul_left]
    _ ≤ ⟪pseudoRadialMap K' v', u.1⟫ := hnor_K'.inner_le hrK'_mem
  have hv'_lt : pseudoRadialFun K' v'.1 < pseudoRadialFun L v'.1 := by
    by_contra hle; push Not at hle
    have hv'u_neg : ⟪v'.1, u.1⟫ < 0 := by
      rw [real_inner_comm]
      exact (interior_polarCone_iff C u.1).mp hu_om v'.1 (interior_subset hv'_om)
        fun h ↦ zero_notMem_interior_of_isCPseudoCone hK'.isCPseudoCone (h ▸ hv'_om)
    have hrL_mem : pseudoRadialMap L v' ∈ L :=
      (exists_smul_eq_pseudoRadialFun hL.isCPseudoCone.isPseudoCone
        (omegaCone_subset_omegaConeSet hL.isCPseudoCone hv'_om)).2.1
    have hcontra : ⟪pseudoRadialMap K' v', u.1⟫ ≤ ⟪pseudoRadialMap L v, u.1⟫ := calc
      ⟪pseudoRadialMap K' v', u.1⟫
          = pseudoRadialFun K' v'.1 * ⟪v'.1, u.1⟫ := by
            rw [pseudoRadialMap_def, real_inner_smul_left]
      _ ≤ pseudoRadialFun L v'.1 * ⟪v'.1, u.1⟫ := mul_le_mul_of_nonpos_right hle hv'u_neg.le
      _ = ⟪pseudoRadialMap L v', u.1⟫ := by rw [pseudoRadialMap_def, real_inner_smul_left]
      _ ≤ ⟪pseudoRadialMap L v, u.1⟫ := hnor_L.inner_le hrL_mem
    linarith
  exact (mem_radialGaussImage_of_subset hη'_sub).mpr ⟨v', ⟨hv'_om, hv'_lt⟩, hnor_K'⟩

/-- **Theorem 6.1 (`\ref{T6.1}`)**: if $\lambda$ is an admissible Gauss dual measure that
is positive on nonempty open subsets of $\Omega_{C^\circ}$, and $K, L$ are restricted
$C$-pseudo-cones with $\lambda(K, \cdot) = \lambda(L, \cdot)$, then $K$ is a positive dilate
of $L$. -/
theorem isCPseudoCone_smul_eq_of_gaussImageMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {lam : Measure (Metric.sphere (0 : E) 1)}
    (hlam : IsGaussDualMeasure C lam)
    (hlam_open : ∀ U : Set (Metric.sphere (0 : E) 1), IsOpen U → U.Nonempty →
      U ⊆ omegaDualCone C → 0 < lam U)
    {K L : Set E} (hK : IsRestrictedCPseudoCone C K) (hL : IsRestrictedCPseudoCone C L)
    (heq : gaussImageMeasure C lam K = gaussImageMeasure C lam L) :
    ∃ c : ℝ, 0 < c ∧ K = c • L := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_contra hnot
  have hnot_ae : ¬ ∀ᵐ v ∂((volume : Measure E).toSphere),
      v ∈ omegaCone C → radialGaussMapPC K v = radialGaussMapPC L v := fun hae ↦
    hnot (exists_smul_eq_of_ae_radialGaussMapPC_eq hint hK.isCPseudoCone hL.isCPseudoCone
      (hK.subset_interior hint) (hL.subset_interior hint) hae)
  have hpos_diff : 0 < (volume : Measure E).toSphere
      {v ∈ omegaCone C | radialGaussMapPC K v ≠ radialGaussMapPC L v} :=
    pos_iff_ne_zero.mpr (by simpa only [ae_iff, not_imp] using hnot_ae)
  have hnull_sing : (volume : Measure E).toSphere
      (singularRadialDirs K ∪ singularRadialDirs L) = 0 :=
    measure_union_null (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone)
      (toSphere_singularRadialDirs_eq_zero hL.isCPseudoCone)
  have hex_v₀ : ∃ v₀ ∈ omegaCone C, v₀ ∉ singularRadialDirs K ∧ v₀ ∉ singularRadialDirs L ∧
      radialGaussMapPC K v₀ ≠ radialGaussMapPC L v₀ := by
    by_contra! hnone
    refine hpos_diff.ne' (measure_mono_null (fun v hv ↦ ?_) hnull_sing)
    by_contra hmem; simp only [Set.mem_union, not_or] at hmem
    exact hv.2 (hnone v hv.1 hmem.1 hmem.2)
  obtain ⟨v₀, hv₀_om, hv₀_notK, hv₀_notL, hv₀_ne⟩ := hex_v₀
  have hrK_pos : 0 < pseudoRadialFun K v₀.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hK.isCPseudoCone hv₀_om)).1
  have hrL_pos : 0 < pseudoRadialFun L v₀.1 :=
    (exists_smul_eq_pseudoRadialFun hL.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hL.isCPseudoCone hv₀_om)).1
  set c₀ : ℝ := pseudoRadialFun L v₀.1 / pseudoRadialFun K v₀.1
  have hc₀_pos : 0 < c₀ := div_pos hrL_pos hrK_pos
  set K' : Set E := c₀ • K
  have hK' : IsRestrictedCPseudoCone C K' := hK.smul_pos hc₀_pos
  have hK'_cp : IsCPseudoCone C K' := hK'.isCPseudoCone
  have hK'_int : IsInternalCPseudoCone C K' := hK'.isInternal hint
  have hL_int : IsInternalCPseudoCone C L := hL.isInternal hint
  have heq' : gaussImageMeasure C lam K' = gaussImageMeasure C lam L := by
    rw [gaussImageMeasure_smul_pos hdim hsal hint hlam hK.isCPseudoCone hc₀_pos, heq]
  have hy₀_eq : pseudoRadialMap K' v₀ = pseudoRadialMap L v₀ := by
    rw [pseudoRadialMap_def, pseudoRadialMap_def, pseudoRadialFun_set_smul hc₀_pos]
    dsimp [c₀]; rw [div_mul_cancel₀ _ hrK_pos.ne']
  set y₀ : E := pseudoRadialMap L v₀
  have hnor_K'_iff : ∀ w : E, IsPseudoOuterNormal K' y₀ w ↔
      IsPseudoOuterNormal K (pseudoRadialMap K v₀) w := fun w ↦ by
    have hy₀_scale : y₀ = c₀ • pseudoRadialMap K v₀ := by
      rw [← hy₀_eq, pseudoRadialMap_def, pseudoRadialMap_def, pseudoRadialFun_set_smul hc₀_pos,
        smul_smul]
    rw [hy₀_scale]; exact isPseudoOuterNormal_smul_iff_local hc₀_pos
  have hv₀_notK' : v₀ ∉ singularRadialDirs K' := fun hsing ↦ by
    rw [mem_singularRadialDirs, mem_singularBoundary, hy₀_eq] at hsing
    apply hv₀_notK; refine ⟨pseudoRadialMap_mem_frontier hK.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hK.isCPseudoCone hv₀_om), ?_⟩
    rintro ⟨u, hu, huniq⟩; apply hsing.2
    exact ⟨u, (hnor_K'_iff u.1).mpr hu, fun w hw ↦ huniq w ((hnor_K'_iff w.1).mp hw)⟩
  set uK' : Metric.sphere (0 : E) 1 := radialGaussMapPC K' v₀
  set uL : Metric.sphere (0 : E) 1 := radialGaussMapPC L v₀
  have hnor_uK' : IsPseudoOuterNormal K' y₀ uK'.1 := by
    simpa [y₀, ← hy₀_eq] using isPseudoOuterNormal_radialGaussMapPC hK'_cp hv₀_om
  have hnor_uL : IsPseudoOuterNormal L y₀ uL.1 :=
    isPseudoOuterNormal_radialGaussMapPC hL.isCPseudoCone hv₀_om
  have huK'_om : uK' ∈ omegaDualCone C := hK'.mem_omegaDualCone hnor_uK'
  have huL_om : uL ∈ omegaDualCone C := hL.mem_omegaDualCone hnor_uL
  have huK'_eq : uK' = radialGaussMapPC K v₀ := by
    have hmem_K : pseudoRadialMap K v₀ ∈ frontier K \ singularBoundary K :=
      ⟨pseudoRadialMap_mem_frontier hK.isCPseudoCone.isPseudoCone
        (omegaCone_subset_omegaConeSet hK.isCPseudoCone hv₀_om), hv₀_notK⟩
    exact eq_sphericalImageMap_of_isPseudoOuterNormal hmem_K ((hnor_K'_iff uK'.1).mp hnor_uK')
  have hu_ne : uK' ≠ uL := by rwa [huK'_eq]
  have huniq_K' : ∀ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K' y₀ u.1 → u = uK' :=
    fun u hu ↦ by
      have hmem_K' : y₀ ∈ frontier K' \ singularBoundary K' := by
        rw [← hy₀_eq]
        exact ⟨pseudoRadialMap_mem_frontier hK'_cp.isPseudoCone
          (omegaCone_subset_omegaConeSet hK'_cp hv₀_om), hv₀_notK'⟩
      exact (eq_sphericalImageMap_of_isPseudoOuterNormal hmem_K' hu).trans
        (eq_sphericalImageMap_of_isPseudoOuterNormal hmem_K' hnor_uK').symm
  have huniq_L : ∀ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal L y₀ u.1 → u = uL :=
    fun u hu ↦ by
      have hmem_L : y₀ ∈ frontier L \ singularBoundary L :=
        ⟨pseudoRadialMap_mem_frontier hL.isCPseudoCone.isPseudoCone
          (omegaCone_subset_omegaConeSet hL.isCPseudoCone hv₀_om), hv₀_notL⟩
      exact (eq_sphericalImageMap_of_isPseudoOuterNormal hmem_L hu).trans
        (eq_sphericalImageMap_of_isPseudoOuterNormal hmem_L hnor_uL).symm
  let η' : Set (Metric.sphere (0 : E) 1) :=
    {v ∈ omegaCone C | pseudoRadialFun K' v.1 < pseudoRadialFun L v.1}
  let η : Set (Metric.sphere (0 : E) 1) :=
    {v ∈ omegaCone C | pseudoRadialFun L v.1 < pseudoRadialFun K' v.1}
  let η₀ : Set (Metric.sphere (0 : E) 1) :=
    {v ∈ omegaCone C | pseudoRadialFun K' v.1 = pseudoRadialFun L v.1}
  have hη_eq :
      η ∪ η₀ = {v ∈ omegaCone C | pseudoRadialFun L v.1 ≤ pseudoRadialFun K' v.1} := by
    ext v; simp [η, η₀, le_iff_lt_or_eq, and_or_left, eq_comm]
  have hη'_eq :
      η' ∪ η₀ = {v ∈ omegaCone C | pseudoRadialFun K' v.1 ≤ pseudoRadialFun L v.1} := by
    ext v; simp [η', η₀, le_iff_lt_or_eq, and_or_left]
  have hη'_om : η' ⊆ omegaCone C := fun _ h ↦ h.1
  have hη_sub : η ∪ η₀ ⊆ omegaCone C := hη_eq ▸ fun _ h ↦ h.1
  have hη'_sub : η' ∪ η₀ ⊆ omegaCone C := hη'_eq ▸ fun _ h ↦ h.1
  have hη'_open : IsOpen η' := by
    have hcont : ContinuousOn
        (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K' v.1 - pseudoRadialFun L v.1)
        (omegaCone C) :=
      (continuousOn_pseudoRadialFun_omegaCone hK'_cp).sub
        (continuousOn_pseudoRadialFun_omegaCone hL.isCPseudoCone)
    have heq_set : η' = omegaCone C ∩
        (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K' v.1 - pseudoRadialFun L v.1) ⁻¹'
          Set.Iio 0 := by ext v; simp [η']
    rw [heq_set]; exact hcont.isOpen_inter_preimage (isOpen_omegaCone C) isOpen_Iio
  have h61 : radialGaussImage C L η' ⊆ radialGaussImage C K' η' :=
    radialGaussImage_subset_of_lt hK'_int hL
  have hopen1 : IsOpen (omegaDualCone C \ radialGaussImage C K' (η ∪ η₀)) := by
    rw [hη_eq]
    exact isOpen_omegaDualCone_sdiff_radialGaussImage_le hK'_int hL.isCPseudoCone hK'_cp
  have hopen2 : IsOpen (omegaDualCone C \ radialGaussImage C L (η' ∪ η₀)) := by
    rw [hη'_eq]
    exact isOpen_omegaDualCone_sdiff_radialGaussImage_le hL_int hK'_cp hL.isCPseudoCone
  let β : Set (Metric.sphere (0 : E) 1) :=
    (omegaDualCone C \ radialGaussImage C K' (η ∪ η₀)) ∩
      (omegaDualCone C \ radialGaussImage C L (η' ∪ η₀))
  have hβ_open : IsOpen β := hopen1.inter hopen2
  have hβ_sub_om : β ⊆ omegaDualCone C := fun _ hu ↦ hu.1.1
  have hβ_disj : Disjoint β (radialGaussImage C L η') := Set.disjoint_left.mpr fun u huβ huL ↦
    huβ.2.2 (radialGaussImage_mono C L Set.subset_union_left huL)
  have hβ_sub_K' : β ⊆ radialGaussImage C K' η' := fun u huβ ↦ by
    have hu_om : u ∈ omegaDualCone C := huβ.1.1
    let v' : Metric.sphere (0 : E) 1 := revRadialGaussMapPC K' u
    have hv'_om : v' ∈ omegaCone C := hK'_int.revRadialGaussMapPC_mem_omegaCone hu_om
    have hrad_v' : pseudoRadialMap K' v' = revSphericalImageMap K' u :=
      pseudoRadialMap_revRadialGaussMapPC hK'_cp hu_om
        (hK'_int.revSphericalImageMap_mem_interior hu_om)
    have hnor_v' : IsPseudoOuterNormal K' (pseudoRadialMap K' v') u.1 := by
      rw [hrad_v']
      obtain ⟨w, hw, hnor⟩ := (mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK'_cp
        (Set.singleton_subset_iff.mpr (subset_closure hu_om))).mp
        (revSphericalImageMap_mem hK'_cp hu_om)
      rwa [Set.mem_singleton_iff.mp hw] at hnor
    have hv'_η' : v' ∈ η' := by
      by_contra hv'_not
      have hge : pseudoRadialFun L v'.1 ≤ pseudoRadialFun K' v'.1 :=
        not_lt.mp fun hlt ↦ hv'_not ⟨hv'_om, hlt⟩
      exact huβ.1.2 ((mem_radialGaussImage_of_subset hη_sub).mpr
        ⟨v', hη_eq ▸ ⟨hv'_om, hge⟩, hnor_v'⟩)
    exact (mem_radialGaussImage_of_subset hη'_om).mpr ⟨v', hv'_η', hnor_v'⟩
  have hv₀_ne_vec : v₀.1 ≠ 0 := fun h ↦ zero_notMem_interior_of_isCPseudoCone hK'_cp (h ▸ hv₀_om)
  have huL_v₀ : ⟪uL.1, v₀.1⟫ < 0 :=
    (interior_polarCone_iff C uL.1).mp huL_om v₀.1 (interior_subset hv₀_om) hv₀_ne_vec
  have huK'_v₀ : ⟪uK'.1, v₀.1⟫ < 0 :=
    (interior_polarCone_iff C uK'.1).mp huK'_om v₀.1 (interior_subset hv₀_om) hv₀_ne_vec
  let u_vec : ℝ → E := fun t ↦ uL.1 + t • uK'.1
  have hu_vec_ne : ∀ t : ℝ, 0 ≤ t → u_vec t ≠ 0 := fun t ht h0 ↦ by
    have hin : ⟪u_vec t, v₀.1⟫ < 0 := by
      dsimp [u_vec]; rw [inner_add_left, real_inner_smul_left]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht huK'_v₀.le]
    simp [h0] at hin
  let u_t : ∀ t : ℝ, 0 ≤ t → Metric.sphere (0 : E) 1 := fun t ht ↦ unitVec (hu_vec_ne t ht)
  have hu_t_om : ∀ t : ℝ, ∀ ht : 0 ≤ t, u_t t ht ∈ omegaDualCone C := fun t ht ↦
    smul_mem_interior_cone_local (inv_pos.mpr (norm_pos_iff.mpr (hu_vec_ne t ht)))
      (add_mem_interior_cone_local huL_om ((polarCone C).smul_mem (interior_subset huK'_om) ht))
  have hu_t_notL : ∀ t : ℝ, ∀ ht : 0 < t,
      u_t t ht.le ∈ omegaDualCone C \ radialGaussImage C L (η' ∪ η₀) := fun t ht ↦ by
    refine ⟨hu_t_om t ht.le, fun hmem ↦ ?_⟩
    obtain ⟨v, hv_mem, hnor⟩ := (mem_radialGaussImage_of_subset hη'_sub).mp hmem
    have hv_om : v ∈ omegaCone C := hη'_sub hv_mem
    have hle_r : pseudoRadialFun K' v.1 ≤ pseudoRadialFun L v.1 := (hη'_eq ▸ hv_mem).2
    let y : E := pseudoRadialMap L v
    have hyL : y ∈ L := (exists_smul_eq_pseudoRadialFun hL.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hL.isCPseudoCone hv_om)).2.1
    have hrL_v_pos : 0 < pseudoRadialFun L v.1 :=
      (exists_smul_eq_pseudoRadialFun hL.isCPseudoCone.isPseudoCone
        (omegaCone_subset_omegaConeSet hL.isCPseudoCone hv_om)).1
    have hyK' : y ∈ K' := by
      simpa [y, pseudoRadialMap_def] using (smul_mem_iff_pseudoRadialFun_le hK'_cp.isPseudoCone
        (omegaCone_subset_omegaConeSet hK'_cp hv_om) hrL_v_pos).mpr hle_r
    have hge0 : 0 ≤ ⟪y - y₀, (u_t t ht.le).1⟫ := by
      have h1 := hnor.inner_sub_le (hnor_uL.mem hL.isCPseudoCone.isClosed)
      rw [show y₀ - y = -(y - y₀) by abel, inner_neg_left] at h1; linarith
    have hle_L : ⟪y - y₀, uL.1⟫ ≤ 0 := hnor_uL.inner_sub_le hyL
    have hle_K' : ⟪y - y₀, uK'.1⟫ ≤ 0 := hnor_uK'.inner_sub_le hyK'
    have hle0 : ⟪y - y₀, (u_t t ht.le).1⟫ ≤ 0 := by
      change ⟪y - y₀, ‖u_vec t‖⁻¹ • (uL.1 + t • uK'.1)⟫ ≤ 0
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by nlinarith)
    have heq0 : ⟪y - y₀, (u_t t ht.le).1⟫ = 0 := le_antisymm hle0 hge0
    have hnor_y₀ : IsPseudoOuterNormal L y₀ (u_t t ht.le).1 :=
      ⟨hnor_uL.mem_frontier, norm_eq_of_mem_sphere _, fun z hzL ↦ by
        rw [show z - y₀ = (z - y) + (y - y₀) by abel, inner_add_left, heq0, add_zero]
        exact hnor.inner_sub_le hzL⟩
    have hvec_eq : ‖u_vec t‖⁻¹ • (uL.1 + t • uK'.1) = uL.1 :=
      congrArg Subtype.val (huniq_L (u_t t ht.le) hnor_y₀)
    have ha_pos : 0 < ‖u_vec t‖ := norm_pos_iff.mpr (hu_vec_ne t ht.le)
    have hsm : uL.1 + t • uK'.1 = ‖u_vec t‖ • uL.1 := by
      have := congrArg (‖u_vec t‖ • ·) hvec_eq
      rwa [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul] at this
    have hdiff_eq : t • uK'.1 = (‖u_vec t‖ - 1) • uL.1 := by rw [sub_smul, one_smul, ← hsm]; abel
    have hinner_eq := congrArg (fun w : E ↦ ⟪w, v₀.1⟫) hdiff_eq
    simp only [real_inner_smul_left] at hinner_eq
    have ha1_pos : 0 < ‖u_vec t‖ - 1 := by nlinarith [mul_neg_of_pos_of_neg ht huK'_v₀]
    have hnorm_eq := congrArg norm hdiff_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ha1_pos.le,
      norm_eq_of_mem_sphere uK', norm_eq_of_mem_sphere uL, mul_one, mul_one] at hnorm_eq
    rw [← hnorm_eq] at hdiff_eq
    exact hu_ne (Subtype.ext (smul_right_injective E ht.ne' hdiff_eq))
  have huL_notK' : uL ∈ omegaDualCone C \ radialGaussImage C K' (η ∪ η₀) := by
    refine ⟨huL_om, fun hmem ↦ ?_⟩
    obtain ⟨v, hv_mem, hnor⟩ := (mem_radialGaussImage_of_subset hη_sub).mp hmem
    have hv_om : v ∈ omegaCone C := hη_sub hv_mem
    have hle_r : pseudoRadialFun L v.1 ≤ pseudoRadialFun K' v.1 := (hη_eq ▸ hv_mem).2
    let y : E := pseudoRadialMap K' v
    have hyK' : y ∈ K' := (exists_smul_eq_pseudoRadialFun hK'_cp.isPseudoCone
      (omegaCone_subset_omegaConeSet hK'_cp hv_om)).2.1
    have hrK'_v_pos : 0 < pseudoRadialFun K' v.1 :=
      (exists_smul_eq_pseudoRadialFun hK'_cp.isPseudoCone
        (omegaCone_subset_omegaConeSet hK'_cp hv_om)).1
    have hyL : y ∈ L := by
      simpa [y, pseudoRadialMap_def] using (smul_mem_iff_pseudoRadialFun_le
        hL.isCPseudoCone.isPseudoCone (omegaCone_subset_omegaConeSet hL.isCPseudoCone hv_om)
        hrK'_v_pos).mpr hle_r
    have hge0 : 0 ≤ ⟪y - y₀, uL.1⟫ := by
      have h1 := hnor.inner_sub_le (hnor_uK'.mem hK'_cp.isClosed)
      rw [show y₀ - y = -(y - y₀) by abel, inner_neg_left] at h1; linarith
    have heq0 : ⟪y - y₀, uL.1⟫ = 0 := le_antisymm (hnor_uL.inner_sub_le hyL) hge0
    have hnor_y₀ : IsPseudoOuterNormal K' y₀ uL.1 :=
      ⟨hnor_uK'.mem_frontier, norm_eq_of_mem_sphere _, fun z hzK' ↦ by
        rw [show z - y₀ = (z - y) + (y - y₀) by abel, inner_add_left, heq0, add_zero]
        exact hnor.inner_sub_le hzK'⟩
    exact hu_ne (huniq_K' uL hnor_y₀).symm
  have hβ_ne : β.Nonempty := by
    have hvec_cont : Continuous u_vec :=
      continuous_const.add (continuous_id.smul continuous_const)
    have huL_ne : uL.1 ≠ 0 := fun h ↦ by have h1 := norm_eq_of_mem_sphere uL; simp [h] at h1
    have hu0_ne : u_vec 0 ≠ 0 := by simpa [u_vec] using huL_ne
    have hu_cont : ContinuousAt (fun t : ℝ ↦ ‖u_vec t‖⁻¹ • u_vec t) 0 :=
      (hvec_cont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hu0_ne)).smul hvec_cont.continuousAt
    have hu0_val : ‖u_vec 0‖⁻¹ • u_vec 0 = uL.1 := by simp [u_vec, norm_eq_of_mem_sphere uL]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen1 uL huL_notK'
    have hev_dist : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), dist (‖u_vec t‖⁻¹ • u_vec t) uL.1 < ε := by
      simpa only [hu0_val] using Metric.tendsto_nhds.mp hu_cont.tendsto ε hε
    obtain ⟨t, ht_ioo, ht_dist⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      (hev_dist.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨u_t t ht_ioo.1.le, hball ?_, hu_t_notL t ht_ioo.1⟩
    simpa [Metric.mem_ball, Subtype.dist_eq, u_t, unitVec] using ht_dist
  have hβ_pos : 0 < lam β := hlam_open β hβ_open hβ_ne hβ_sub_om
  have hmeas_L : gaussImageMeasure C lam L η' = lam (radialGaussImage C L η') :=
    gaussImageMeasure_apply hdim hsal hint hlam hL.isCPseudoCone hη'_open.measurableSet
  have hmeas_K' : gaussImageMeasure C lam K' η' = lam (radialGaussImage C K' η') :=
    gaussImageMeasure_apply hdim hsal hint hlam hK'_cp hη'_open.measurableSet
  have hle_diff : lam (radialGaussImage C L η') ≤ lam (radialGaussImage C K' η' \ β) :=
    measure_mono (Set.subset_sdiff.mpr ⟨h61, hβ_disj.symm⟩)
  have hadd_β : lam (radialGaussImage C K' η' \ β) + lam β = lam (radialGaussImage C K' η') := by
    have h := measure_sdiff_add_inter (radialGaussImage C K' η') hβ_open.measurableSet (μ := lam)
    rwa [Set.inter_eq_right.mpr hβ_sub_K'] at h
  have hfin : lam (radialGaussImage C K' η' \ β) ≠ ∞ := by
    have := hlam.isFiniteMeasure; exact measure_ne_top lam _
  have hlt_meas : gaussImageMeasure C lam L η' < gaussImageMeasure C lam K' η' := by
    rw [hmeas_L, hmeas_K']
    exact hle_diff.trans_lt (hadd_β ▸ ENNReal.lt_add_right hfin hβ_pos.ne')
  rw [heq'] at hlt_meas; exact lt_irrefl _ hlt_meas

end Papers.arxiv_2412_06005
