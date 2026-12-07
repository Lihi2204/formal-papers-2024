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

public import Papers.arxiv_2412_06005.Convexification
public import Papers.arxiv_2412_06005.GaussImage
public import Papers.arxiv_2412_06005.Variation

import PaperLib.Geometry.Convex.PseudoCone.Convergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IsLUB

/-!
# Existence for the Gauss Image Problem of $C$-Pseudo-Cones

Formalizes Section `\label{sec5}` (`Lemma \ref{L5.1}`, `Lemma \ref{L5.2}`) and `Theorem \ref{T1.1}`
(sufficiency, push-forward form `\alpha_K^* \# \lambda = \mu`, and repaired necessity under
`IsInternalCPseudoCone`) of `arXiv:2412.06005v4` under standard Lean axioms.

## Main declarations

- `exists_isCPseudoCone_isMin_wulffLogFunctional`: **Lemma 5.1 (`\ref{L5.1}`)**, existence of a
  $C$-pseudo-cone minimizing `wulffLogFunctional` over `IsCPseudoCone C`.
- `exists_isCDefinedBy_gaussImageMeasure_eq`: **Lemma 5.2 (`\ref{L5.2}`)**, existence of a
  unit-distance $C$-pseudo-cone `K` with `IsCDefinedBy C η K` and
  `mu = (mu η / lam (omegaDualCone C)) • gaussImageMeasure C lam K`.
- `gaussImageMeasure_eq_map_of_omegaCone_eq`: push-forward identity
  `gaussImageMeasure C lam K = Measure.map (revRadialGaussMapPC K) lam` whenever the full mass
  `lam (omegaDualCone C)` is attained on `omegaCone C`.
- `exists_isCPseudoCone_gaussImageMeasure_eq`: **Theorem 1.1 (`\ref{T1.1}`, sufficiency)**,
  existence of `K` with `IsCPseudoCone C K`, `mu = gaussImageMeasure C lam K`, and
  `mu = Measure.map (revRadialGaussMapPC K) lam` whenever
  `lam (omegaDualCone C) = mu (omegaCone C)`.
- `omegaDualCone_measure_eq_of_isInternal_gaussImageMeasure_eq`: repaired necessity direction of
  **Theorem 1.1 (`\ref{T1.1}`)** for internal $C$-pseudo-cones `IsInternalCPseudoCone C K`.

## Source correspondence & errata

`main.tex` (`arXiv:2412.06005v4`): Section `\label{sec5}`
(`L522–586`) and Section `\label{sec1}` (`Theorem \ref{T1.1}`, `L157–161`). Unconditional necessity
in `Theorem \ref{T1.1}` for arbitrary (non-internal) $C$-pseudo-cones is false, as witnessed in
`Counterexamples.lean`; necessity holds for all internal $C$-pseudo-cones.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Private analytic and measure-theoretic helpers -/

private lemma exists_neg_mem_interior_polarCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) :
    ∃ v : E, -v ∈ interior (polarCone C : Set E) := by
  obtain ⟨u, hu⟩ := interior_polarCone_nonempty_of_salient hsal
  exact ⟨-u, by simpa using hu⟩

private lemma exists_omegaDualCone_notMem_omegaCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    ∃ u : Metric.sphere (0 : E) 1, u ∈ (omegaCone C)ᶜ := by
  obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
  obtain ⟨v₀, hv₀_norm, hv₀_int, _⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hlt := (interior_polarCone_iff C u₀).mp hu₀ v₀ (interior_subset hv₀_int) hv₀_ne
    simp [h0] at hlt
  have hnu : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : Metric.sphere (0 : E) 1 := ⟨‖u₀‖⁻¹ • u₀, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne'])⟩
  have hu_int : u.1 ∈ interior (polarCone C : Set E) := by
    refine interior_maximal ?_
      ((Homeomorph.smulOfNeZero ‖u₀‖⁻¹ (inv_pos.mpr hnu).ne').isOpenMap _ isOpen_interior)
      ⟨u₀, hu₀, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (polarCone C).smul_mem (interior_subset hz) (inv_nonneg.mpr hnu.le)
  refine ⟨u, fun hu_om ↦ ?_⟩
  have hlt := (interior_polarCone_iff C u.1).mp hu_int u.1 (interior_subset hu_om)
    (fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1)
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u] at hlt
  linarith

private noncomputable def smul_mem_sphere_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ProperCone ℝ E) (m : ℕ) :
    BoundedContinuousFunction (Metric.sphere (0 : E) 1) ℝ where
  toFun v := min 1 ((m : ℝ) * Metric.infDist v (omegaCone C)ᶜ)
  continuous_toFun :=
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
  map_bounded' := ⟨1, fun x y ↦ by
    have hnonneg : ∀ z : Metric.sphere (0 : E) 1,
        0 ≤ min (1 : ℝ) ((m : ℝ) * Metric.infDist z (omegaCone C)ᶜ) := fun z ↦
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg)
    have hle1 : ∀ z : Metric.sphere (0 : E) 1,
        min (1 : ℝ) ((m : ℝ) * Metric.infDist z (omegaCone C)ᶜ) ≤ 1 := fun z ↦
      min_le_left _ _
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hnonneg x, hle1 y], by linarith [hle1 x, hnonneg y]⟩⟩

private lemma smul_mem_sphere_cutoff_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ProperCone ℝ E) (m : ℕ) (v : Metric.sphere (0 : E) 1) :
    smul_mem_sphere_cutoff C m v = min 1 ((m : ℝ) * Metric.infDist v (omegaCone C)ᶜ) :=
  rfl

/-! ### Section 1: Lemma `L5.1` (existence of a minimizer of $\Phi_{\mu,\lambda,\eta}$) -/

section ExistenceSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 5.1 (`\ref{L5.1}`)**: for `mu`, `lam`, `η` as in Definition 4.1, there exists a
$C$-pseudo-cone `K₀` minimizing `wulffLogFunctional C mu lam η (fun v ↦ pseudoRadialFun K v.1)`
among all $C$-pseudo-cones `K`. -/
theorem exists_isCPseudoCone_isMin_wulffLogFunctional [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C)
    {mu : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu] (hmu_pos : 0 < mu η) :
    ∃ K₀ : Set E, IsCPseudoCone C K₀ ∧
      ∀ K : Set E, IsCPseudoCone C K →
        wulffLogFunctional C mu lam η (fun v ↦ pseudoRadialFun K₀ v.1) ≤
          wulffLogFunctional C mu lam η (fun v ↦ pseudoRadialFun K v.1) := by
  have := hlam.isFiniteMeasure
  obtain ⟨v₀, hv₀⟩ := hη_ne
  have hint : (interior (C : Set E)).Nonempty := ⟨v₀.1, hη_sub hv₀⟩
  have hlam_pos : 0 < lam (omegaDualCone C) := hlam.measure_omegaDualCone_pos hdim hsal hint
  let Φ : Set E → ℝ := fun K ↦ wulffLogFunctional C mu lam η (fun v ↦ pseudoRadialFun K v.1)
  let S : Set ℝ := {x : ℝ | ∃ K : Set E, IsCPseudoCone C K ∧ x = Φ K}
  have hK_ex : IsCPseudoCone C (convexification C η (fun _ ↦ 1)) :=
    isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub continuousOn_const
      fun _ _ ↦ zero_lt_one
  have hS_ne : S.Nonempty := ⟨_, _, hK_ex, rfl⟩
  have hrad_props : ∀ {K : Set E}, IsCPseudoCone C K →
      ContinuousOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1) η ∧
        ∀ v ∈ η, 0 < pseudoRadialFun K v.1 := fun hK ↦
    ⟨(continuousOn_pseudoRadialFun_omegaCone hK).mono hη_sub, fun v hv ↦
      (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
        (omegaCone_subset_omegaConeSet hK (hη_sub hv))).1⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨hc, hp⟩ := hrad_props hK
    exact wulffLogFunctional_nonneg hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hmu_pos hlam_pos hc hp⟩
  obtain ⟨xseq, _, hxseq_lim, hxseq_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  have hxseq_mem' : ∀ n, ∃ K : Set E, IsCPseudoCone C K ∧ xseq n = Φ K := hxseq_mem
  choose Kraw hKraw hxseq_eq using hxseq_mem'
  let Kseq : ℕ → Set E := fun j ↦ (pseudoConeDist (Kraw j))⁻¹ • Kraw j
  have hd_pos : ∀ j, 0 < pseudoConeDist (Kraw j) := fun j ↦
    (hKraw j).isPseudoCone.pseudoConeDist_pos
  have hKseq : ∀ j, IsCPseudoCone C (Kseq j) := fun j ↦
    (hKraw j).smul_pos (inv_pos.mpr (hd_pos j))
  have hdist_one : ∀ j, pseudoConeDist (Kseq j) = 1 := fun j ↦ by
    rw [pseudoConeDist_smul_pos (inv_pos.mpr (hd_pos j)), inv_mul_cancel₀ (hd_pos j).ne']
  have hΦ_eq : ∀ j, Φ (Kseq j) = xseq j := fun j ↦ by
    have hfun : (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun (Kseq j) v.1) =
        (pseudoConeDist (Kraw j))⁻¹ •
          (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun (Kraw j) v.1) := by
      ext v; exact pseudoRadialFun_set_smul (inv_pos.mpr (hd_pos j)) (Kraw j) v.1
    obtain ⟨hc, hp⟩ := hrad_props (hKraw j)
    have hΦ_raw : Φ (Kraw j) = xseq j := (hxseq_eq j).symm
    dsimp [Φ] at hΦ_raw ⊢
    rw [hfun, wulffLogFunctional_smul_pos hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hmu_pos hlam_pos
      hc hp (inv_pos.mpr (hd_pos j)), hΦ_raw]
  obtain ⟨v_ax, hv_ax⟩ := exists_neg_mem_interior_polarCone hsal
  obtain ⟨K₀, φ, hK₀, hφ_mono, hlim⟩ := pseudoCone_blaschke_selection hv_ax hKseq zero_lt_one
    (fun j ↦ (hdist_one j).ge) (fun j ↦ (hdist_one j).le)
  have hunif := tendstoUniformlyOn_pseudoRadialFun_of_tendstoPseudoCone hv_ax
    (fun k ↦ hKseq (φ k)) hK₀ hlim hη_cpt hη_sub
  obtain ⟨hc₀, hp₀⟩ := hrad_props hK₀
  have hΦ_lim : Tendsto (fun k ↦ Φ (Kseq (φ k))) atTop (𝓝 (Φ K₀)) :=
    tendsto_wulffLogFunctional_of_tendstoUniformlyOn hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
      (fun k ↦ (hrad_props (hKseq (φ k))).1) (fun k ↦ (hrad_props (hKseq (φ k))).2)
      hc₀ hp₀ hunif
  have hΦ_inf : Φ K₀ = sInf S := tendsto_nhds_unique hΦ_lim
    ((hxseq_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hΦ_eq (φ k)).symm)
  refine ⟨K₀, hK₀, fun K hK ↦ ?_⟩
  change Φ K₀ ≤ Φ K
  exact hΦ_inf ▸ csInf_le hS_bdd ⟨K, hK, rfl⟩

/-! ### Section 2: Lemma `L5.2` (existence on compact $\eta \subseteq \Omega_C$) -/

/-- **Lemma 5.2 (`\ref{L5.2}`)**: for `lam`, `η`, `mu` as in Definition 4.1 (with `mu` supported
on `η`), there exists a $C$-pseudo-cone `K` with `IsCDefinedBy C η K` and `pseudoConeDist K = 1`
such that `mu = (mu η / lam (omegaDualCone C)) • gaussImageMeasure C lam K`. -/
theorem exists_isCDefinedBy_gaussImageMeasure_eq [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C)
    {mu : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure mu] (hmu_pos : 0 < mu η)
    (hmu_supp : mu ηᶜ = 0) :
    ∃ K : Set E, IsCDefinedBy C η K ∧ pseudoConeDist K = 1 ∧
      mu = (mu η / lam (omegaDualCone C)) • gaussImageMeasure C lam K := by
  have := hlam.isFiniteMeasure
  obtain ⟨v₀, hv₀⟩ := hη_ne
  have hint : (interior (C : Set E)).Nonempty := ⟨v₀.1, hη_sub hv₀⟩
  have hlam_pos : 0 < lam (omegaDualCone C) := hlam.measure_omegaDualCone_pos hdim hsal hint
  obtain ⟨K₀, hK₀, hmin⟩ := exists_isCPseudoCone_isMin_wulffLogFunctional hdim hsal hlam ⟨v₀, hv₀⟩
    hη_cpt hη_sub hmu_pos
  let f₀ : Metric.sphere (0 : E) 1 → ℝ := fun v ↦ pseudoRadialFun K₀ v.1
  have hf₀_cont : ContinuousOn f₀ η := (continuousOn_pseudoRadialFun_omegaCone hK₀).mono hη_sub
  have hf₀_pos : ∀ v ∈ η, 0 < f₀ v := fun v hv ↦
    (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone
      (omegaCone_subset_omegaConeSet hK₀ (hη_sub hv))).1
  have hmin_all : ∀ f : Metric.sphere (0 : E) 1 → ℝ, ContinuousOn f η → (∀ v ∈ η, 0 < f v) →
      wulffLogFunctional C mu lam η f₀ ≤ wulffLogFunctional C mu lam η f := by
    intro f hf_cont hf_pos
    let L : Set E := convexification C η f
    have hL_def := isCDefinedBy_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf_cont hf_pos
    have hL_cp := hL_def.isCPseudoCone
    have hL_cont : ContinuousOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun L v.1) η :=
      (continuousOn_pseudoRadialFun_omegaCone hL_cp).mono hη_sub
    have hL_pos : ∀ v ∈ η, 0 < pseudoRadialFun L v.1 := fun v hv ↦
      (exists_smul_eq_pseudoRadialFun hL_cp.isPseudoCone
        (omegaCone_subset_omegaConeSet hL_cp (hη_sub hv))).1
    have hle_int : ∫ v in η, Real.log (pseudoRadialFun L v.1) ∂mu ≤
        ∫ v in η, Real.log (f v) ∂mu := by
      refine setIntegral_mono_on
        ((hL_cont.log fun v hv ↦ (hL_pos v hv).ne').integrableOn_compact hη_cpt)
        ((hf_cont.log fun v hv ↦ (hf_pos v hv).ne').integrableOn_compact hη_cpt)
        hη_cpt.isClosed.measurableSet fun v hv ↦ ?_
      exact Real.log_le_log (hL_pos v hv)
        (pseudoRadialFun_convexification_le C η f hv (hf_pos v hv))
    have hmu_real_pos : 0 < mu.real η := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hmu_pos.ne' (measure_ne_top mu η)
    have hle_L : wulffLogFunctional C mu lam η (fun v ↦ pseudoRadialFun L v.1) ≤
        wulffLogFunctional C mu lam η f := by
      rw [wulffLogFunctional_def, wulffLogFunctional_def, ← hL_def.eq_convexification]
      gcongr
    exact (hmin L hL_cp).trans hle_L
  let K₁ : Set E := convexification C η f₀
  have hK₁_def := isCDefinedBy_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos
  let d₁ : ℝ := pseudoConeDist K₁
  have hd₁_pos : 0 < d₁ := hK₁_def.isCPseudoCone.isPseudoCone.pseudoConeDist_pos
  let K : Set E := d₁⁻¹ • K₁
  have hK_cp : IsCPseudoCone C K := hK₁_def.isCPseudoCone.smul_pos (inv_pos.mpr hd₁_pos)
  have hK_def : IsCDefinedBy C η K := isCDefinedBy_iff.mpr ⟨hK_cp, by
    have hfun : (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1) =
        d₁⁻¹ • (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K₁ v.1) := by
      ext v; exact pseudoRadialFun_set_smul (inv_pos.mpr hd₁_pos) K₁ v.1
    rw [hfun, convexification_smul_pos C η _ (inv_pos.mpr hd₁_pos), ← hK₁_def.eq_convexification]⟩
  have hK_dist : pseudoConeDist K = 1 := by
    dsimp [K]; rw [pseudoConeDist_smul_pos (inv_pos.mpr hd₁_pos), inv_mul_cancel₀ hd₁_pos.ne']
  have hgauss_eq : gaussImageMeasure C lam K = gaussImageMeasure C lam K₁ :=
    gaussImageMeasure_smul_pos hdim hsal hint hlam hK₁_def.isCPseudoCone (inv_pos.mpr hd₁_pos)
  let c : ℝ≥0∞ := mu η / lam (omegaDualCone C)
  let nu : Measure (Metric.sphere (0 : E) 1) := c • gaussImageMeasure C lam K
  have hc_ne_top : c ≠ ∞ := ENNReal.div_ne_top (measure_ne_top mu η) hlam_pos.ne'
  have : IsFiniteMeasure (gaussImageMeasure C lam K) := isFiniteMeasure_gaussImageMeasure K
  have : IsFiniteMeasure nu := ⟨by
    change c * gaussImageMeasure C lam K Set.univ < ∞
    exact ENNReal.mul_lt_top hc_ne_top.lt_top (measure_lt_top _ _)⟩
  refine ⟨K, hK_def, hK_dist, ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_⟩
  let f : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t v ↦ f₀ v * Real.exp (t * g v)
  have hf_log : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ η,
      0 < f t v ∧ Real.log (f t v) = Real.log (f₀ v) + t * g v := fun t _ v hv ↦
    ⟨mul_pos (hf₀_pos v hv) (Real.exp_pos _), by
      rw [Real.log_mul (hf₀_pos v hv).ne' (Real.exp_pos _).ne', Real.log_exp]⟩
  have hderiv := hasDerivAt_wulffLogFunctional_of_continuousOn (mu := mu) hdim hsal hlam
    ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos g.continuous.continuousOn zero_lt_one hf_log
  have hloc_min : IsLocalMin (fun t ↦ wulffLogFunctional C mu lam η (f t)) 0 :=
    Eventually.of_forall fun t ↦ by
      have h0 : wulffLogFunctional C mu lam η (f 0) = wulffLogFunctional C mu lam η f₀ := by
        have hf0 : f 0 = f₀ := by ext v; simp [f]
        rw [hf0]
      dsimp only
      rw [h0]
      exact hmin_all (f t) (hf₀_cont.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul g.continuous.continuousOn)))
        fun v hv ↦ mul_pos (hf₀_pos v hv) (Real.exp_pos _)
  have hder0 := hloc_min.hasDerivAt_eq_zero hderiv
  have hmu_eq : ∫ v in η, g v ∂mu = ∫ v, g v ∂mu := by
    have hr : mu.restrict η = mu := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hmu_supp)
    change ∫ v, g v ∂(mu.restrict η) = ∫ v, g v ∂mu; rw [hr]
  have hK₁_compl : gaussImageMeasure C lam K₁ ηᶜ = 0 :=
    gaussImageMeasure_compl_eq_zero_of_isCDefinedBy hdim hsal hlam ⟨v₀, hv₀⟩ hη_cpt hη_sub hK₁_def
  have hK₁_eq : ∫ v in η, g v ∂(gaussImageMeasure C lam K₁) =
      ∫ v, g v ∂(gaussImageMeasure C lam K) := by
    have hr : (gaussImageMeasure C lam K₁).restrict η = gaussImageMeasure C lam K₁ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hK₁_compl)
    change ∫ v, g v ∂((gaussImageMeasure C lam K₁).restrict η) = _
    rw [hr, hgauss_eq]
  rw [hmu_eq, hK₁_eq] at hder0
  have hmu_real_pos : 0 < mu.real η := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hmu_pos.ne' (measure_ne_top mu η)
  have heq_mul : ∫ v, g v ∂mu =
      (mu.real η / lam.real (omegaDualCone C)) * ∫ v, g v ∂(gaussImageMeasure C lam K) := by
    have h1 : (mu.real η)⁻¹ * ∫ v, g v ∂mu =
        (lam.real (omegaDualCone C))⁻¹ * ∫ v, g v ∂(gaussImageMeasure C lam K) :=
      sub_eq_zero.mp hder0
    have h2 := congrArg (mu.real η * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hmu_real_pos.ne', one_mul] at h2
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm (mu.real η) _] using h2
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def]
  exact heq_mul

/-! ### Section 3: Theorem `T1.1` (existence, push-forward form, and repaired necessity) -/

/-- Push-forward representation `\mu = (\alpha_K^*)\# \lambda`: whenever a $C$-pseudo-cone `K`
satisfies `gaussImageMeasure C lam K (omegaCone C) = lam (omegaDualCone C)`, `lam` concentrates on
`dualActiveDomain C K` and `gaussImageMeasure C lam K = Measure.map (revRadialGaussMapPC K) lam`.
-/
theorem gaussImageMeasure_eq_map_of_omegaCone_eq [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K)
    (hmass : gaussImageMeasure C lam K (omegaCone C) = lam (omegaDualCone C)) :
    gaussImageMeasure C lam K = Measure.map (revRadialGaussMapPC K) lam := by
  have := hlam.isFiniteMeasure
  have htot : gaussImageMeasure C lam K Set.univ = lam Set.univ := by
    have hadd := measure_add_measure_compl (isOpen_omegaCone C).measurableSet
      (μ := gaussImageMeasure C lam K)
    rw [gaussImageMeasure_compl_omegaCone lam hK, add_zero] at hadd
    rw [← hadd, hmass, hlam.measure_omegaDualCone_eq_univ hdim hsal hint]
  have hact_univ : lam (dualActiveDomain C K) = lam Set.univ := by
    rw [← htot, gaussImageMeasure_def, Measure.map_apply_of_aemeasurable
      (aemeasurable_revRadialGaussMapPC hK lam) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hcompl : lam (dualActiveDomain C K)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (measurableSet_dualActiveDomain hK) (μ := lam)
    rw [hact_univ] at hadd
    exact (ENNReal.add_right_inj (measure_ne_top lam _)).mp (hadd.trans (add_zero _).symm)
  rw [gaussImageMeasure_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)]

/-- **Theorem 1.1 (`\ref{T1.1}`, sufficiency and push-forward representation)**: if `lam` is an
admissible Gauss dual measure on `sphere (0 : E) 1`, `mu` is a Borel measure concentrated on
`omegaCone C`, and `lam (omegaDualCone C) = mu (omegaCone C)`, then there exists a $C$-pseudo-cone
`K` such that `mu = gaussImageMeasure C lam K` and `mu = Measure.map (revRadialGaussMapPC K) lam`.
-/
theorem exists_isCPseudoCone_gaussImageMeasure_eq [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {mu : Measure (Metric.sphere (0 : E) 1)} (hmu_supp : mu (omegaCone C)ᶜ = 0)
    (hmass : lam (omegaDualCone C) = mu (omegaCone C)) :
    ∃ K : Set E, IsCPseudoCone C K ∧ mu = gaussImageMeasure C lam K ∧
      mu = Measure.map (revRadialGaussMapPC K) lam := by
  have := hlam.isFiniteMeasure
  have : IsFiniteMeasure mu := ⟨by
    have hadd := measure_add_measure_compl (isOpen_omegaCone C).measurableSet (μ := mu)
    rw [hmu_supp, add_zero, ← hmass] at hadd
    exact hadd ▸ measure_lt_top lam (omegaDualCone C)⟩
  have hlam_pos : 0 < lam (omegaDualCone C) := hlam.measure_omegaDualCone_pos hdim hsal hint
  have hmu_pos : 0 < mu (omegaCone C) := hmass ▸ hlam_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le zero_lt_two hdim)
  have hcompl_ne : (omegaCone C)ᶜ.Nonempty := exists_omegaDualCone_notMem_omegaCone hsal hint
  let A : ℕ → Set (Metric.sphere (0 : E) 1) := fun j ↦
    {v | (1 : ℝ) / ((j : ℝ) + 1) ≤ Metric.infDist v (omegaCone C)ᶜ}
  have hA_closed : ∀ j, IsClosed (A j) := fun j ↦
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hA_cpt : ∀ j, IsCompact (A j) := fun j ↦ (hA_closed j).isCompact
  have hA_sub : ∀ j, A j ⊆ omegaCone C := fun j v hv ↦ by
    by_contra hv_not
    have h0 : Metric.infDist v (omegaCone C)ᶜ = 0 := Metric.infDist_zero_of_mem hv_not
    change (1 : ℝ) / ((j : ℝ) + 1) ≤ Metric.infDist v (omegaCone C)ᶜ at hv
    linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
  have hA_mono : Monotone A := fun i j hij v hv ↦ by
    change (1 : ℝ) / ((j : ℝ) + 1) ≤ Metric.infDist v (omegaCone C)ᶜ
    have hij' : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact hij'.trans hv
  have hA_union : ⋃ j : ℕ, A j = omegaCone C := by
    refine subset_antisymm (Set.iUnion_subset hA_sub) fun v hv ↦ ?_
    have hinf_pos : 0 < Metric.infDist v (omegaCone C)ᶜ :=
      ((isOpen_omegaCone C).isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp
        (Set.notMem_compl_iff.mpr hv)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hinf_pos
    exact Set.mem_iUnion.mpr ⟨j, by simpa [A, Nat.cast_add, Nat.cast_one] using hj.le⟩
  have hlim_muA : Tendsto (fun j ↦ mu (A j)) atTop (𝓝 (mu (omegaCone C))) := by
    simpa only [Function.comp_def, hA_union] using tendsto_measure_iUnion_atTop hA_mono (μ := mu)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hlim_muA.eventually (lt_mem_nhds hmu_pos))
  let η : ℕ → Set (Metric.sphere (0 : E) 1) := fun j ↦ A (j + j₀)
  have hη_pos : ∀ j, 0 < mu (η j) := fun j ↦ hj₀ (j + j₀) (Nat.le_add_left j₀ j)
  have hη_ne : ∀ j, (η j).Nonempty := fun j ↦ by
    by_contra hmt; have hpos := hη_pos j
    rw [Set.not_nonempty_iff_eq_empty.mp hmt, measure_empty] at hpos; exact lt_irrefl 0 hpos
  have hη_cpt : ∀ j, IsCompact (η j) := fun j ↦ hA_cpt (j + j₀)
  have hη_sub : ∀ j, η j ⊆ omegaCone C := fun j ↦ hA_sub (j + j₀)
  have hη_mono : Monotone η := fun i j hij ↦ hA_mono (Nat.add_le_add_right hij j₀)
  have hη_union : ⋃ j : ℕ, η j = omegaCone C := by
    refine subset_antisymm (Set.iUnion_subset hη_sub) fun v hv ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hA_union ▸ hv)
    exact Set.mem_iUnion.mpr ⟨k, hA_mono (Nat.le_add_right k j₀) hk⟩
  have hsolve : ∀ j, ∃ Kj : Set E, IsCDefinedBy C (η j) Kj ∧ pseudoConeDist Kj = 1 ∧
      mu.restrict (η j) =
        (mu (η j) / lam (omegaDualCone C)) • gaussImageMeasure C lam Kj := fun j ↦ by
    have hsupp_j : (mu.restrict (η j)) (η j)ᶜ = 0 := by
      rw [Measure.restrict_apply' (hη_cpt j).isClosed.measurableSet, Set.compl_inter_self,
        measure_empty]
    have hpos_j : 0 < (mu.restrict (η j)) (η j) := by
      rw [Measure.restrict_apply' (hη_cpt j).isClosed.measurableSet, Set.inter_self]
      exact hη_pos j
    obtain ⟨Kj, hKj_def, hKj_dist, hKj_eq⟩ := exists_isCDefinedBy_gaussImageMeasure_eq hdim hsal
      hlam (hη_ne j) (hη_cpt j) (hη_sub j) hpos_j hsupp_j
    rw [Measure.restrict_apply' (hη_cpt j).isClosed.measurableSet, Set.inter_self] at hKj_eq
    exact ⟨Kj, hKj_def, hKj_dist, hKj_eq⟩
  choose Kseq hKseq_def hKseq_dist hKseq_eq using hsolve
  have hKseq_cp : ∀ j, IsCPseudoCone C (Kseq j) := fun j ↦ (hKseq_def j).isCPseudoCone
  obtain ⟨v_ax, hv_ax⟩ := exists_neg_mem_interior_polarCone hsal
  obtain ⟨K, φ, hK, hφ_mono, hlim⟩ := pseudoCone_blaschke_selection hv_ax hKseq_cp zero_lt_one
    (fun j ↦ (hKseq_dist j).ge) (fun j ↦ (hKseq_dist j).le)
  have hK_fin : IsFiniteMeasure (gaussImageMeasure C lam K) := isFiniteMeasure_gaussImageMeasure K
  have hη_φ_union : ⋃ k : ℕ, η (φ k) = omegaCone C := by
    refine subset_antisymm (Set.iUnion_subset fun k ↦ hη_sub (φ k)) fun v hv ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hη_union ▸ hv)
    exact Set.mem_iUnion.mpr ⟨k, hη_mono (hφ_mono.id_le k) hk⟩
  have heq_meas : mu = gaussImageMeasure C lam K := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let χ : ℕ → Metric.sphere (0 : E) 1 →ᵇ ℝ := smul_mem_sphere_cutoff C
    have hcut_int : ∀ m : ℕ, ∫ v, (χ m * f) v ∂mu =
        ∫ v, (χ m * f) v ∂(gaussImageMeasure C lam K) := fun m ↦ by
      let g : Metric.sphere (0 : E) 1 →ᵇ ℝ := χ m * f
      have hg_van : ∀ v, v ∉ omegaCone C → g v = 0 := fun v hv ↦ by
        have h0 : Metric.infDist v (omegaCone C)ᶜ = 0 := Metric.infDist_zero_of_mem hv
        have hχ0 : χ m v = 0 := by
          dsimp [χ]; rw [smul_mem_sphere_cutoff_apply, h0, mul_zero]
          exact min_eq_right zero_le_one
        change χ m v * f v = 0; rw [hχ0, zero_mul]
      have hlhs : Tendsto (fun k ↦ ∫ v, g v ∂(mu.restrict (η (φ k)))) atTop
          (𝓝 (∫ v, g v ∂mu)) := by
        have hrew : (fun k ↦ ∫ v, g v ∂(mu.restrict (η (φ k)))) =
            fun k ↦ ∫ v, (η (φ k)).indicator g v ∂mu := funext fun k ↦
          (integral_indicator (hη_cpt (φ k)).isClosed.measurableSet (f := g)).symm
        rw [hrew]
        have heq_mu : ∫ v, g v ∂mu = ∫ v, (omegaCone C).indicator g v ∂mu :=
          integral_congr_ae (ae_iff.mpr (measure_mono_null (fun v hv ↦ by
            intro hv_om; exact hv (Set.indicator_of_mem hv_om (⇑g)).symm) hmu_supp))
        rw [heq_mu]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
          (fun k ↦ (g.continuous.measurable.indicator
            (hη_cpt (φ k)).isClosed.measurableSet).aestronglyMeasurable)
          (integrable_const ‖g‖)
          (fun k ↦ Eventually.of_forall fun v ↦ (norm_indicator_le_norm_self _ _).trans
            (g.norm_coe_le_norm v))
          (Eventually.of_forall fun v ↦ ?_)
        by_cases hv : v ∈ omegaCone C
        · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hη_φ_union ▸ hv)
          rw [Set.indicator_of_mem hv]
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
          exact (Set.indicator_of_mem (hη_mono (hφ_mono.monotone hk) hk₀) (⇑g)).symm
        · rw [Set.indicator_of_notMem hv]
          have heq : (fun k ↦ (η (φ k)).indicator (⇑g) v) = fun _ ↦ 0 := funext fun k ↦
            Set.indicator_of_notMem (fun hmem ↦ hv (hη_sub (φ k) hmem)) (⇑g)
          rw [heq]; exact tendsto_const_nhds
      have hrhs_g := tendsto_integral_gaussImageMeasure_of_vanish_compl hdim hsal hint hlam hv_ax
        (fun k ↦ hKseq_cp (φ k)) hK hlim g hg_van
      have hrhs_c :
          Tendsto (fun k ↦ (mu (η (φ k)) / lam (omegaDualCone C)).toReal) atTop (𝓝 1) := by
        have hlim_η : Tendsto (fun k ↦ mu (η (φ k))) atTop (𝓝 (mu (omegaCone C))) := by
          have h1 : Tendsto (fun j ↦ mu (η j)) atTop (𝓝 (mu (omegaCone C))) := by
            simpa only [Function.comp_def, hη_union] using
              tendsto_measure_iUnion_atTop hη_mono (μ := mu)
          exact h1.comp hφ_mono.tendsto_atTop
        have hdiv : Tendsto (fun k ↦ mu (η (φ k)) / lam (omegaDualCone C)) atTop
            (𝓝 (mu (omegaCone C) / lam (omegaDualCone C))) :=
          ENNReal.Tendsto.div_const hlim_η (Or.inr hlam_pos.ne')
        rw [← hmass, ENNReal.div_self hlam_pos.ne' (measure_ne_top lam _)] at hdiv
        simpa only [ENNReal.toReal_one, Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hdiv
      have hrhs : Tendsto (fun k ↦ ∫ v, g v ∂(mu.restrict (η (φ k)))) atTop
          (𝓝 (∫ v, g v ∂(gaussImageMeasure C lam K))) := by
        have hrew : (fun k ↦ ∫ v, g v ∂(mu.restrict (η (φ k)))) =
            fun k ↦ (mu (η (φ k)) / lam (omegaDualCone C)).toReal *
              ∫ v, g v ∂(gaussImageMeasure C lam (Kseq (φ k))) := funext fun k ↦ by
          rw [hKseq_eq (φ k), integral_smul_measure, smul_eq_mul]
        rw [hrew, ← one_mul (∫ v, g v ∂(gaussImageMeasure C lam K))]
        exact hrhs_c.mul hrhs_g
      exact tendsto_nhds_unique hlhs hrhs
    have hae_lim : ∀ {ν : Measure (Metric.sphere (0 : E) 1)}, ν (omegaCone C)ᶜ = 0 →
        ∀ᵐ v ∂ν, Tendsto (fun m ↦ (χ m * f) v) atTop (𝓝 (f v)) := fun hν ↦ by
      filter_upwards [ae_iff.mpr hν] with v hv
      have hinf_pos : 0 < Metric.infDist v (omegaCone C)ᶜ :=
        ((isOpen_omegaCone C).isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp
          (Set.notMem_compl_iff.mpr hv)
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hinf_pos
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M + 1, fun m hm ↦ ?_⟩)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos M) hm)
      have hge1 : 1 ≤ (m : ℝ) * Metric.infDist v (omegaCone C)ᶜ := by
        have hle : (m : ℝ)⁻¹ ≤ Metric.infDist v (omegaCone C)ᶜ := by
          refine le_trans (inv_anti₀ (by positivity)
            (by exact_mod_cast hm : ((M : ℝ) + 1) ≤ m)) ?_
          rw [inv_eq_one_div]
          exact hM.le
        calc (1 : ℝ) = (m : ℝ) * (m : ℝ)⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
          _ ≤ (m : ℝ) * Metric.infDist v (omegaCone C)ᶜ :=
            mul_le_mul_of_nonneg_left hle hm_pos.le
      have hχ1 : χ m v = 1 := by
        dsimp [χ]; rw [smul_mem_sphere_cutoff_apply]; exact min_eq_left hge1
      change f v = χ m v * f v; rw [hχ1, one_mul]
    have hbd : ∀ m : ℕ, ∀ v : Metric.sphere (0 : E) 1, ‖(χ m * f) v‖ ≤ ‖f‖ := fun m v ↦ by
      have hnonneg : 0 ≤ χ m v := by
        dsimp [χ]; rw [smul_mem_sphere_cutoff_apply]
        exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg)
      have hle1 : χ m v ≤ 1 := by
        dsimp [χ]; rw [smul_mem_sphere_cutoff_apply]; exact min_le_left _ _
      change |χ m v * f v| ≤ ‖f‖
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) hle1).trans (f.norm_coe_le_norm v)
    have hint_mu := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ (χ m * f).continuous.measurable.aestronglyMeasurable) (integrable_const ‖f‖)
      (fun m ↦ Eventually.of_forall (hbd m)) (hae_lim hmu_supp)
    have hint_K := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ (χ m * f).continuous.measurable.aestronglyMeasurable) (integrable_const ‖f‖)
      (fun m ↦ Eventually.of_forall (hbd m)) (hae_lim (gaussImageMeasure_compl_omegaCone lam hK))
    exact tendsto_nhds_unique (hint_mu.congr fun m ↦ hcut_int m) hint_K
  have hmap : gaussImageMeasure C lam K = Measure.map (revRadialGaussMapPC K) lam := by
    refine gaussImageMeasure_eq_map_of_omegaCone_eq hdim hsal hint hlam hK ?_
    rw [← heq_meas, hmass]
  exact ⟨K, hK, heq_meas, heq_meas.trans hmap⟩

/-- Repaired necessity direction of **Theorem 1.1 (`\ref{T1.1}`)**: for any internal
$C$-pseudo-cone `K` with `mu = gaussImageMeasure C lam K`, we necessarily have
`lam (omegaDualCone C) = mu (omegaCone C)`. -/
theorem omegaDualCone_measure_eq_of_isInternal_gaussImageMeasure_eq
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {mu : Measure (Metric.sphere (0 : E) 1)} {K : Set E} (hK : IsInternalCPseudoCone C K)
    (heq : mu = gaussImageMeasure C lam K) :
    lam (omegaDualCone C) = mu (omegaCone C) := by
  rw [heq, gaussImageMeasure_omegaCone_eq_of_isInternal hdim hsal hint hlam hK]

end ExistenceSection

end Papers.arxiv_2412_06005
