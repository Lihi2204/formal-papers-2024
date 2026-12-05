module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Integral
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Papers.arxiv_2407_05095.Defs
public import Papers.arxiv_2407_05095.Measures
public import Papers.arxiv_2407_05095.NecessaryGrowth
public import Papers.arxiv_2407_05095.WeightedProperties
public import Papers.arxiv_2407_05095.WeakConvergence
public import Papers.arxiv_2407_05095.LocalWeakConvergence
public import Papers.arxiv_2407_05095.Variational

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Compact-Support Variational Realization

Formalization of Step 1 of Section 5 (`\label{sec5}`) of Rolf Schneider, *Weighted cone-volume
measures of pseudo-cones* (`arXiv:2407.05095`):

- **Compact-support realization**
  (`exists_isCDetermined_weightedConeVolumeMeasure_eq_of_isCompact_support`): every nonzero finite
  Borel measure $\varphi$ on $\Omega_{C^\circ}$ whose support is contained in a compact set
  $\varpi \subset \Omega_{C^\circ}$ is the $\Theta$-weighted cone-volume measure $V_K^\Theta$ of
  some $C$-determined pseudo-cone $K \in \mathcal{K}(C, \varpi)$, constructed by maximizing
  $\Phi(f) = V_\Theta([f])^{-1/(n-q)} \exp \int_\varpi \log f\,\mathrm{d}\varphi$ and applying
  Lemma 8 (`\label{L5.1}`) and Lemma 4 (`\label{L3.5}`).

## Source correspondence

`main.tex` (Section `\label{sec5}`, lines 433–446):
- Compact-support variational realization:
  `exists_isCDetermined_weightedConeVolumeMeasure_eq_of_isCompact_support`.
-/

@[expose] public section
noncomputable section

open BoundedContinuousFunction Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

section Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Private analytic and geometric helpers -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_isPseudoCone {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ne_zero_of_sphere (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h1x : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1x_pos : 0 < 1 + x := by linarith
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · set a : ℝ := min 0 x
    set b : ℝ := max 0 x
    have ha_ge : -(1 / 2 : ℝ) ≤ a := le_min (by norm_num) (abs_le.mp hx).1
    have hab_lt : a < b := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · simpa [a, b, min_eq_right hlt.le, max_eq_left hlt.le] using hlt
      · simpa [a, b, min_eq_left hgt.le, max_eq_right hgt.le] using hgt
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t) - t) (Icc a b) := fun t ht ↦ by
      have ht1 : 0 < 1 + t := by linarith [ha_ge.trans ht.1]
      exact (((Real.continuousAt_log ht1.ne').comp
        (continuousAt_const.add continuousAt_id)).sub continuousAt_id).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo a b,
        HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - s) (-t / (1 + t)) t := by
      intro t ht
      have ht1 : 0 < 1 + t := by linarith [ha_ge.trans ht.1.le]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log ht1.ne').comp t hd1
      have heq_d : (1 + t)⁻¹ * 1 - 1 = -t / (1 + t) := by
        field_simp [ht1.ne']; ring
      rw [← heq_d]
      exact hd2.sub (hasDerivAt_id t)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.log (1 + t) - t) _ hab_lt hcont hderiv
    have hc1 : 1 / 2 ≤ 1 + c := by linarith [ha_ge.trans hc.1.le]
    have hc_abs : |c| ≤ |x| := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · rw [abs_of_neg hlt]
        have hc_lo : x ≤ c := (min_eq_right hlt.le) ▸ hc.1.le
        have hc_hi : c ≤ 0 := (max_eq_left hlt.le) ▸ hc.2.le
        rw [abs_of_nonpos hc_hi]; linarith
      · rw [abs_of_pos hgt]
        have hc_lo : 0 ≤ c := (min_eq_left hgt.le) ▸ hc.1.le
        have hc_hi : c ≤ x := (max_eq_right hgt.le) ▸ hc.2.le
        rw [abs_of_nonneg hc_lo]; exact hc_hi
    have hba_eq : b - a = |x| := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · simp [a, b, min_eq_right hlt.le, max_eq_left hlt.le, abs_of_neg hlt]
      · simp [a, b, min_eq_left hgt.le, max_eq_right hgt.le, abs_of_pos hgt]
    have hdiff_eq : (Real.log (1 + b) - b) - (Real.log (1 + a) - a) =
        (-c / (1 + c)) * (b - a) :=
      (div_eq_iff (sub_pos.mpr hab_lt).ne').mp hslope.symm
    have habs_lhs : |Real.log (1 + x) - x| =
        |(Real.log (1 + b) - b) - (Real.log (1 + a) - a)| := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · simp only [a, b, min_eq_right hlt.le, max_eq_left hlt.le, add_zero, Real.log_one, sub_self,
          zero_sub, abs_neg]
      · simp only [a, b, min_eq_left hgt.le, max_eq_right hgt.le, add_zero, Real.log_one, sub_self,
          sub_zero]
    rw [habs_lhs, hdiff_eq, hba_eq, abs_mul, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + c),
      abs_of_nonneg (abs_nonneg x)]
    calc |c| / (1 + c) * |x| ≤ (|x| / (1 / 2)) * |x| := by
          gcongr
      _ = 2 * x ^ 2 := by rw [← sq_abs]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coneWulffShape_smul_pos {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} {h : Metric.sphere (0 : E) 1 → ℝ}
    {c : ℝ} (hc : 0 < c) :
    coneWulffShape C ω (fun u ↦ c * h u) = c • coneWulffShape C ω h := by
  ext y
  simp only [mem_coneWulffShape, Set.mem_smul_set]
  constructor
  · rintro ⟨hyC, hy⟩
    refine ⟨c⁻¹ • y, ⟨C.smul_mem hyC (inv_nonneg.mpr hc.le), fun u hu ↦ ?_⟩,
      smul_inv_smul₀ hc.ne' y⟩
    rw [real_inner_smul_left]
    have h1 := hy u hu
    calc c⁻¹ * ⟪y, u.1⟫ ≤ c⁻¹ * (-(c * h u)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      _ = -h u := by field_simp [hc.ne']
  · rintro ⟨x, ⟨hxC, hx⟩, rfl⟩
    refine ⟨C.smul_mem hxC hc.le, fun u hu ↦ ?_⟩
    rw [real_inner_smul_left]
    calc c * ⟪x, u.1⟫ ≤ c * (-h u) := mul_le_mul_of_nonneg_left (hx u hu) hc.le
      _ = -(c * h u) := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma absPseudoSupportFun_smul_pos {C : ProperCone ℝ E} {K : Set E}
    (hK_ne : K.Nonempty) (hKC : K ⊆ (C : Set E)) {c : ℝ} (hc : 0 < c) {u : E}
    (hu : u ∈ polarCone C) :
    absPseudoSupportFun (c • K) u = c * absPseudoSupportFun K u := by
  rw [absPseudoSupportFun_def, absPseudoSupportFun_def, pseudoSupportFun_def,
    pseudoSupportFun_def]
  set S : Set ℝ := (fun y ↦ ⟪u, y⟫) '' K
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hne_S : S.Nonempty := ⟨_, ⟨x₀, hx₀, rfl⟩⟩
  have hbdd_S : BddAbove S := bddAbove_inner_image_of_mem_polarCone hKC hu
  obtain ⟨M₀, hM₀⟩ := hbdd_S
  have himg : (fun y ↦ ⟪u, y⟫) '' (c • K) = (fun t : ℝ ↦ c * t) '' S := by
    ext r; simp only [S, mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
      exact ⟨⟪u, y⟫, ⟨y, hyK, rfl⟩, by rw [real_inner_smul_right]⟩
    · rintro ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
      exact ⟨c • y, ⟨y, hyK, rfl⟩, by rw [real_inner_smul_right]⟩
  have hsup_eq : sSup ((fun t : ℝ ↦ c * t) '' S) = c * sSup S := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_S.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨M₀, hM₀⟩ ht) hc.le
    · rw [← le_div_iff₀' hc]
      refine csSup_le hne_S fun t ht ↦ (le_div_iff₀' hc).mpr ?_
      refine le_csSup ⟨c * M₀, ?_⟩ ⟨t, ht, rfl⟩
      rintro _ ⟨s, hs, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM₀ hs) hc.le
  rw [himg, hsup_eq]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCDetermined_smul_pos {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_sub : ω ⊆ omegaDualCone C)
    {K : Set E} (hK : IsCDetermined C ω K) {c : ℝ} (hc : 0 < c) :
    IsCDetermined C ω (c • K) := by
  refine ⟨hK.isCPseudoCone.smul_pos hc, ?_⟩
  rw [← coneTrunc_def, coneTrunc_eq_coneWulffShape]
  have hw_eq : coneWulffShape C ω (fun u ↦ absPseudoSupportFun (c • K) u.1) =
      coneWulffShape C ω (fun u ↦ c * absPseudoSupportFun K u.1) := by
    ext y; simp only [mem_coneWulffShape]
    refine ⟨fun ⟨hyC, hy⟩ ↦ ⟨hyC, fun u hu ↦ ?_⟩, fun ⟨hyC, hy⟩ ↦ ⟨hyC, fun u hu ↦ ?_⟩⟩
    · have h1 := hy u hu
      rwa [absPseudoSupportFun_smul_pos hK.isCPseudoCone.nonempty hK.isCPseudoCone.subset hc
        (interior_subset (hω_sub hu))] at h1
    · rw [absPseudoSupportFun_smul_pos hK.isCPseudoCone.nonempty hK.isCPseudoCone.subset hc
        (interior_subset (hω_sub hu))]
      exact hy u hu
  rw [hw_eq, coneWulffShape_smul_pos hc, coneWulffShape_absPseudoSupportFun_eq hK]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pseudoRadialFun_anti_of_subset {C : ProperCone ℝ E}
    {K₁ K₂ : Set E} (hK₁ : IsCPseudoCone C K₁) (hK₂ : IsCPseudoCone C K₂)
    (hsub : K₁ ⊆ K₂) {v : E} (hv : v ∈ interior (C : Set E)) :
    pseudoRadialFun K₂ v ≤ pseudoRadialFun K₁ v := by
  have hv₁ := interior_cone_subset_radialConeDomain hK₁ hv
  obtain ⟨hρ₁_pos, hmem₁⟩ := exists_smul_eq_pseudoRadialFun hK₁.isPseudoCone hv₁
  have hv₂ : v ∈ radialConeDomain C K₂ := ⟨hv₁.1, pseudoRadialFun K₁ v, hρ₁_pos, hsub hmem₁.1⟩
  exact (smul_mem_iff_pseudoRadialFun_le hK₂.isPseudoCone hv₂ hρ₁_pos).mp (hsub hmem₁.1)

private lemma weightedCovolume_anti_of_subset {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {K₁ K₂ : Set E} (hK₁ : IsCDetermined C ϖ K₁) (hK₂ : IsCDetermined C ϖ K₂)
    (hsub : K₁ ⊆ K₂) {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    weightedCovolume C K₂ Θ ≤ weightedCovolume C K₁ Θ := by
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  rw [weightedCovolume_eq_div_integral_omegaCone hsal hint hϖ_cpt hϖ_sub hK₂ hΘ,
    weightedCovolume_eq_div_integral_omegaCone hsal hint hϖ_cpt hϖ_sub hK₁ hΘ]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnq_pos.le)
  refine setIntegral_mono_on
    (integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hK₂ hΘ)
    (integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hK₁ hΘ)
    (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
  have hρ₂_pos := (exists_smul_eq_pseudoRadialFun hK₂.isCPseudoCone.isPseudoCone
    (interior_cone_subset_radialConeDomain hK₂.isCPseudoCone hv)).1
  have hρ_le := pseudoRadialFun_anti_of_subset hK₁.isCPseudoCone hK₂.isCPseudoCone hsub hv
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hρ₂_pos.le hρ_le hnq_pos.le)
    (hΘ.nonneg ⟨interior_subset hv, ne_zero_of_sphere v⟩)

/-! ### Section 1: Compact-support variational realization -/

/-- **Compact-support realization (Section 5, Step 1)**: given a nonzero finite Borel
measure $\varphi$ on $\Omega_{C^\circ}$ whose support is contained in a nonempty compact set
$\varpi \subset \Omega_{C^\circ}$, there exists $K \in \mathcal{K}(C, \varpi)$ such that
$V_K^\Theta = \varphi$. -/
theorem exists_isCDetermined_weightedConeVolumeMeasure_eq_of_isCompact_support
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_ne : ϖ.Nonempty) (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {φ : Measure (omegaDualCone C)} [IsFiniteMeasure φ] (hφ_ne : φ ≠ 0)
    (hφ_supp : φ {u : omegaDualCone C | u.1 ∉ ϖ} = 0) :
    ∃ K : Set E, IsCDetermined C ϖ K ∧ weightedConeVolumeMeasure C K Θ = φ := by
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  have hC_ne : ∃ p ∈ C, p ≠ 0 := by
    obtain ⟨p, hp⟩ := hint
    refine ⟨p, interior_subset hp, fun h0 ↦ ?_⟩
    obtain ⟨u₀, hu₀⟩ := hϖ_ne
    have hlt := (interior_polarCone_iff C u₀.1).mp (hϖ_sub hu₀) p (interior_subset hp)
    rw [h0] at hp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    have h1 : (r / 2) • u₀.1 ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u₀, mul_one]
      exact half_lt_self hr
    have h2 : -((r / 2) • u₀.1) ∈ Metric.ball (0 : E) r := by
      rwa [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← Metric.mem_ball]
    exact hsal _ (interior_subset (hball h1))
      (smul_ne_zero (half_pos hr).ne' (ne_zero_of_sphere u₀))
      (interior_subset (hball h2))
  -- Step 1: Normalize to total mass 1, then scale back by φ(Ω_{C^\circ})^{1/(n-q)}
  suffices hnorm_case : ∀ (ψ : Measure (omegaDualCone C)), IsFiniteMeasure ψ →
      ψ Set.univ = 1 → ψ {u : omegaDualCone C | u.1 ∉ ϖ} = 0 →
      ∃ K₀ : Set E, IsCDetermined C ϖ K₀ ∧ weightedConeVolumeMeasure C K₀ Θ = ψ by
    have hφ_tot_pos : 0 < φ.real Set.univ := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_lt_top φ Set.univ⟩
      rw [pos_iff_ne_zero]
      exact fun h0 ↦ hφ_ne (Measure.measure_univ_eq_zero.mp h0)
    set M_φ : ℝ := φ.real Set.univ
    let ψ : Measure (omegaDualCone C) := (ENNReal.ofReal M_φ⁻¹) • φ
    have hψ_fin : IsFiniteMeasure ψ := by
      refine ⟨?_⟩
      simp only [ψ, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top φ Set.univ)
    have hψ_univ : ψ Set.univ = 1 := by
      simp only [ψ, smul_apply, smul_eq_mul]
      rw [← ENNReal.ofReal_toReal (measure_lt_top φ Set.univ).ne,
        ← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (M_φ⁻¹ * M_φ) = 1
      rw [inv_mul_cancel₀ hφ_tot_pos.ne', ENNReal.ofReal_one]
    have hψ_supp : ψ {u : omegaDualCone C | u.1 ∉ ϖ} = 0 := by
      simp only [ψ, smul_apply, smul_eq_mul, hφ_supp, mul_zero]
    obtain ⟨K₀, hK₀_det, hK₀_eq⟩ := hnorm_case ψ hψ_fin hψ_univ hψ_supp
    set c : ℝ := M_φ ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - q))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hφ_tot_pos _
    refine ⟨c • K₀, isCDetermined_smul_pos hϖ_sub hK₀_det hc_pos, ?_⟩
    rw [weightedConeVolumeMeasure_smul_pos hint hK₀_det.isCPseudoCone hΘ hc_pos, hK₀_eq]
    have hcpow : c ^ ((Module.finrank ℝ E : ℝ) - q) = M_φ := by
      dsimp [c]
      rw [← Real.rpow_mul hφ_tot_pos.le, one_div_mul_cancel hnq_pos.ne', Real.rpow_one]
    ext s hs
    simp only [ψ, smul_apply, smul_eq_mul, hcpow, ← mul_assoc,
      ← ENNReal.ofReal_mul hφ_tot_pos.le, mul_inv_cancel₀ hφ_tot_pos.ne', ENNReal.ofReal_one,
      one_mul]
  -- Normalized case: ψ Set.univ = 1 and ψ supported inside ϖ
  intro ψ hψ_fin hψ_univ hψ_supp
  have : Nontrivial E := by
    obtain ⟨p, _, hp0⟩ := hC_ne; exact ⟨⟨p, 0, hp0⟩⟩
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set ϖ_om : Set (omegaDualCone C) := {u : omegaDualCone C | u.1 ∈ ϖ}
  have hϖ_meas : MeasurableSet ϖ_om :=
    hϖ_cpt.isClosed.measurableSet.preimage continuous_subtype_val.measurable
  have hψ_ϖ : ψ ϖ_om = 1 := by
    have huniv : (Set.univ : Set (omegaDualCone C)) = ϖ_om ∪ {u | u.1 ∉ ϖ} := by
      ext u; simp [ϖ_om, em]
    have hdisj : Disjoint ϖ_om {u : omegaDualCone C | u.1 ∉ ϖ} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    rw [huniv, measure_union hdisj hϖ_meas.compl, hψ_supp, add_zero] at hψ_univ
    exact hψ_univ
  have hψ_real_ϖ : ψ.real ϖ_om = 1 := by simp [Measure.real, hψ_ϖ]
  -- Step 2: Uniform positive bounds on b(L) and absPseudoSupportFun L on 𝒜
  let W_one : Set E := coneWulffShape C ϖ (fun _ ↦ 1)
  have hW_one_det : IsCDetermined C ϖ W_one :=
    isCDetermined_coneWulffShape hC_ne hϖ_ne hϖ_cpt hϖ_sub continuousOn_const
      (fun _ _ ↦ zero_lt_one)
  set V_one : ℝ := weightedCovolume C W_one Θ
  have hV_one_pos : 0 < V_one := weightedCovolume_pos hsal hint hϖ_cpt hϖ_sub hW_one_det hΘ
  set b_min : ℝ := V_one ^ (-((Module.finrank ℝ E : ℝ) - q)⁻¹)
  have hb_min_pos : 0 < b_min := Real.rpow_pos_of_pos hV_one_pos _
  -- Upper bound b_max from the spherical integral of Θ over Ω_C
  have hint_Θ : IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦ Θ v.1)
      (omegaCone C) ((volume : Measure E).toSphere) := by
    refine (integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hW_one_det hΘ).mono'
      ((hΘ.continuousOn.comp continuous_subtype_val.continuousOn
        fun v hv ↦ ⟨interior_subset hv, ne_zero_of_sphere v⟩).aestronglyMeasurable
        (isOpen_omegaCone C).measurableSet) ?_
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have hv0 : v.1 ≠ 0 := ne_zero_of_sphere v
    have hΘ_nn := hΘ.nonneg ⟨interior_subset hv, hv0⟩
    rw [Real.norm_of_nonneg hΘ_nn]
    obtain ⟨u₀, hu₀⟩ := hϖ_ne
    have hρ_ge1 : 1 ≤ pseudoRadialFun W_one v.1 := by
      obtain ⟨_, hmem⟩ := exists_smul_eq_pseudoRadialFun hW_one_det.isCPseudoCone.isPseudoCone
        (interior_cone_subset_radialConeDomain hW_one_det.isCPseudoCone hv)
      have hmem1 := mem_coneWulffShape.mp hmem.1
      have h1 := hmem1.2 u₀ hu₀
      rw [real_inner_smul_left] at h1
      have h2 : 1 ≤ pseudoRadialFun W_one v.1 * (-⟪v.1, u₀.1⟫) := by linarith
      calc (1 : ℝ) ≤ pseudoRadialFun W_one v.1 * (-⟪v.1, u₀.1⟫) := h2
        _ ≤ pseudoRadialFun W_one v.1 * 1 := by
              refine mul_le_mul_of_nonneg_left ?_
                (exists_smul_eq_pseudoRadialFun hW_one_det.isCPseudoCone.isPseudoCone
                  (interior_cone_subset_radialConeDomain hW_one_det.isCPseudoCone hv)).1.le
              calc -⟪v.1, u₀.1⟫ ≤ |⟪v.1, u₀.1⟫| := neg_le_abs _
                _ ≤ ‖v.1‖ * ‖u₀.1‖ := abs_real_inner_le_norm v.1 u₀.1
                _ = 1 := by rw [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere u₀, mul_one]
        _ = pseudoRadialFun W_one v.1 := mul_one _
    have hpow_ge1 : 1 ≤ pseudoRadialFun W_one v.1 ^ ((Module.finrank ℝ E : ℝ) - q) :=
      Real.one_le_rpow hρ_ge1 hnq_pos.le
    calc Θ v.1 = Θ v.1 * 1 := (mul_one _).symm
      _ ≤ Θ v.1 * pseudoRadialFun W_one v.1 ^ ((Module.finrank ℝ E : ℝ) - q) :=
          mul_le_mul_of_nonneg_left hpow_ge1 hΘ_nn
  set c_ball : ℝ := ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
    ∫ v in omegaCone C, Θ v.1 ∂(volume : Measure E).toSphere
  have hball1_pos : 0 < c_ball := by
    dsimp [c_ball]
    refine mul_pos (inv_pos.mpr hnq_pos) ?_
    have hnn : 0 ≤ᵐ[(volume : Measure E).toSphere.restrict (omegaCone C)]
        fun v : Metric.sphere (0 : E) 1 ↦ Θ v.1 := by
      rw [EventuallyLE, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
      exact Eventually.of_forall fun v hv ↦ hΘ.nonneg ⟨interior_subset hv, ne_zero_of_sphere v⟩
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint_Θ]
    obtain ⟨v₀, hv₀_norm, hv₀_int, _⟩ :=
      exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
    let u₀ : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
    have hopen_sub : IsOpen ((omegaCone C) ∩ (fun v : Metric.sphere (0 : E) 1 ↦ Θ v.1) ⁻¹' Ioi 0) :=
      (hΘ.continuousOn.comp continuous_subtype_val.continuousOn
        fun v hv ↦ ⟨interior_subset hv, ne_zero_of_sphere v⟩).isOpen_inter_preimage
        (isOpen_omegaCone C) isOpen_Ioi
    refine lt_of_lt_of_le
      (hopen_sub.measure_pos ((volume : Measure E).toSphere) ⟨u₀, hv₀_int,
        hΘ.pos ⟨interior_subset (hv₀_int : u₀ ∈ omegaCone C), ne_zero_of_sphere u₀⟩⟩) ?_
    rw [Measure.restrict_apply' (isOpen_omegaCone C).measurableSet]
    exact measure_mono fun v ⟨hv1, hv2⟩ ↦ ⟨Function.mem_support.mpr (ne_of_gt hv2), hv1⟩
  set b_max : ℝ := c_ball ^ (-((Module.finrank ℝ E : ℝ) - q)⁻¹)
  have hb_max_pos : 0 < b_max := Real.rpow_pos_of_pos hball1_pos _
  obtain ⟨η, hη_pos, hη_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hϖ_cpt hϖ_sub
  set m_min : ℝ := η * b_min
  have hm_min_pos : 0 < m_min := mul_pos hη_pos hb_min_pos
  -- Admissible class 𝒜 := {L | IsCDetermined C ϖ L ∧ weightedCovolume C L Θ = 1}
  let 𝒜 : Set (Set E) := {L : Set E | IsCDetermined C ϖ L ∧ weightedCovolume C L Θ = 1}
  have h𝒜_ne : 𝒜.Nonempty := by
    set c₁ : ℝ := V_one ^ (-((Module.finrank ℝ E : ℝ) - q)⁻¹)
    have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hV_one_pos _
    refine ⟨c₁ • W_one, isCDetermined_smul_pos hϖ_sub hW_one_det hc₁_pos, ?_⟩
    rw [weightedCovolume_smul_pos hint hW_one_det.isCPseudoCone hΘ hc₁_pos]
    have hpow : c₁ ^ ((Module.finrank ℝ E : ℝ) - q) = V_one⁻¹ := by
      dsimp [c₁]
      rw [← Real.rpow_mul hV_one_pos.le, neg_mul,
        inv_mul_cancel₀ hnq_pos.ne', Real.rpow_neg_one]
    rw [hpow, inv_mul_cancel₀ hV_one_pos.ne']
  -- Prove uniform bounds on pseudoConeDist L and absPseudoSupportFun L u.1 for all L ∈ 𝒜
  have h𝒜_bounds : ∀ L ∈ 𝒜,
      b_min ≤ pseudoConeDist L ∧ pseudoConeDist L ≤ b_max ∧
        ∀ u ∈ ϖ, m_min ≤ absPseudoSupportFun L u.1 ∧ absPseudoSupportFun L u.1 ≤ b_max := by
    rintro L ⟨hL_det, hL_cov⟩
    have hbL_pos : 0 < pseudoConeDist L := hL_det.isCPseudoCone.isPseudoCone.pseudoConeDist_pos
    have hsup_le_b : ∀ u ∈ ϖ, absPseudoSupportFun L u.1 ≤ pseudoConeDist L := by
      intro u hu
      obtain ⟨z, hzL, hznorm, _⟩ := hL_det.isCPseudoCone.isPseudoCone.exists_norm_eq_pseudoConeDist
      calc absPseudoSupportFun L u.1
          ≤ -⟪z, u.1⟫ := by
            rw [absPseudoSupportFun_def, pseudoSupportFun_def, neg_le]
            exact le_csSup (bddAbove_inner_image_of_mem_polarCone hL_det.isCPseudoCone.subset
              (interior_subset (hϖ_sub hu))) ⟨z, hzL, by simp [real_inner_comm]⟩
        _ ≤ |⟪z, u.1⟫| := neg_le_abs _
        _ ≤ ‖z‖ * ‖(u.1 : E)‖ := abs_real_inner_le_norm z u.1
        _ = pseudoConeDist L := by rw [hznorm, norm_eq_of_mem_sphere u, mul_one]
    -- Lower bound b_min ≤ pseudoConeDist L
    have hb_ge : b_min ≤ pseudoConeDist L := by
      have hsub_W : pseudoConeDist L • W_one ⊆ L := by
        have hL_eq : L = coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun L u.1) :=
          (coneWulffShape_absPseudoSupportFun_eq hL_det).symm
        conv_lhs => rw [← coneWulffShape_smul_pos hbL_pos]
        conv_rhs => rw [hL_eq]
        intro y hy
        obtain ⟨hyC, hyW⟩ := mem_coneWulffShape.mp hy
        refine mem_coneWulffShape.mpr ⟨hyC, fun u hu ↦ ?_⟩
        have h1 := hyW u hu
        calc ⟪y, u.1⟫ ≤ -(pseudoConeDist L * 1) := h1
          _ = -pseudoConeDist L := by ring
          _ ≤ -absPseudoSupportFun L u.1 := neg_le_neg (hsup_le_b u hu)
      have hcov_le : weightedCovolume C L Θ ≤ weightedCovolume C (pseudoConeDist L • W_one) Θ :=
        weightedCovolume_anti_of_subset hsal hint hϖ_cpt hϖ_sub
          (isCDetermined_smul_pos hϖ_sub hW_one_det hbL_pos) hL_det hsub_W hΘ
      rw [hL_cov, weightedCovolume_smul_pos hint hW_one_det.isCPseudoCone hΘ hbL_pos]
        at hcov_le
      have h1 : V_one⁻¹ ≤ pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q) :=
        (inv_le_iff_one_le_mul₀' hV_one_pos).mpr (by simpa [mul_comm] using hcov_le)
      calc b_min = V_one ^ ((-1 : ℝ) * ((Module.finrank ℝ E : ℝ) - q)⁻¹) := by
            dsimp [b_min]; congr 1; ring
        _ = (V_one ^ (-1 : ℝ)) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) :=
            Real.rpow_mul hV_one_pos.le _ _
        _ = (V_one⁻¹) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) := by
            rw [Real.rpow_neg_one]
        _ ≤ (pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q)) ^
              (((Module.finrank ℝ E : ℝ) - q)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = pseudoConeDist L := by
            rw [← Real.rpow_mul hbL_pos.le, mul_inv_cancel₀ hnq_pos.ne', Real.rpow_one]
    -- Upper bound pseudoConeDist L ≤ b_max
    have hb_le : pseudoConeDist L ≤ b_max := by
      have hint_bound :
          pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q) * c_ball ≤
            weightedCovolume C L Θ := by
        rw [weightedCovolume_eq_div_integral_omegaCone hsal hint hϖ_cpt hϖ_sub hL_det hΘ]
        dsimp [c_ball]
        have hconst_int : IntegrableOn
            (fun v : Metric.sphere (0 : E) 1 ↦
              Θ v.1 * pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q))
            (omegaCone C) ((volume : Measure E).toSphere) :=
          hint_Θ.mul_const _
        have hmono := setIntegral_mono_on hconst_int
          (integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hL_det hΘ)
          (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
        · calc pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q) *
                (((Module.finrank ℝ E : ℝ) - q)⁻¹ *
                  ∫ v in omegaCone C, Θ v.1 ∂(volume : Measure E).toSphere)
              = ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
                  ∫ v in omegaCone C,
                    Θ v.1 * pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q)
                    ∂(volume : Measure E).toSphere := by
                  rw [integral_mul_const]; ring
            _ ≤ ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
                  ∫ v in omegaCone C,
                    Θ v.1 * pseudoRadialFun L v.1 ^ ((Module.finrank ℝ E : ℝ) - q)
                    ∂(volume : Measure E).toSphere :=
                  mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hnq_pos.le)
        · obtain ⟨_, hmem⟩ := exists_smul_eq_pseudoRadialFun hL_det.isCPseudoCone.isPseudoCone
            (interior_cone_subset_radialConeDomain hL_det.isCPseudoCone hv)
          have hb_le_ρ : pseudoConeDist L ≤ pseudoRadialFun L v.1 := by
            calc pseudoConeDist L
                ≤ ‖pseudoRadialFun L v.1 • v.1‖ :=
                  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩ ⟨_, hmem.1, rfl⟩
              _ = pseudoRadialFun L v.1 := by
                  rw [norm_smul, Real.norm_of_nonneg
                    (exists_smul_eq_pseudoRadialFun hL_det.isCPseudoCone.isPseudoCone
                      (interior_cone_subset_radialConeDomain hL_det.isCPseudoCone hv)).1.le,
                    norm_eq_of_mem_sphere v, mul_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hbL_pos.le hb_le_ρ hnq_pos.le)
            (hΘ.nonneg ⟨interior_subset hv, ne_zero_of_sphere v⟩)
      rw [hL_cov] at hint_bound
      have h1 : pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q) ≤ c_ball⁻¹ := by
        rw [← one_div, le_div_iff₀' hball1_pos]
        simpa [mul_comm] using hint_bound
      calc pseudoConeDist L =
            (pseudoConeDist L ^ ((Module.finrank ℝ E : ℝ) - q)) ^
              (((Module.finrank ℝ E : ℝ) - q)⁻¹) := by
            rw [← Real.rpow_mul hbL_pos.le, mul_inv_cancel₀ hnq_pos.ne', Real.rpow_one]
        _ ≤ (c_ball⁻¹) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hbL_pos.le _) h1 (by positivity)
        _ = (c_ball ^ (-1 : ℝ)) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) := by
            rw [Real.rpow_neg_one]
        _ = c_ball ^ ((-1 : ℝ) * ((Module.finrank ℝ E : ℝ) - q)⁻¹) :=
            (Real.rpow_mul hball1_pos.le _ _).symm
        _ = b_max := by
            dsimp [b_max]; congr 1; ring
    refine ⟨hb_ge, hb_le, fun u hu ↦ ⟨?_, (hsup_le_b u hu).trans hb_le⟩⟩
    obtain ⟨z₀, hz₀L, hz₀_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hL_det.isCPseudoCone
      (hϖ_sub hu)
    have hnorm_ge : b_min ≤ ‖z₀‖ :=
      hb_ge.trans (csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩ ⟨_, hz₀L, rfl⟩)
    have hinner_ge : η * ‖z₀‖ ≤ absPseudoSupportFun L u.1 := by
      have h1 := hη_bound z₀ (hL_det.isCPseudoCone.subset hz₀L) u hu
      rw [real_inner_comm, hz₀_eq, ← absPseudoSupportFun_def] at h1
      exact h1
    exact (mul_le_mul_of_nonneg_left hnorm_ge hη_pos.le).trans hinner_ge
  -- Step 3: Maximize logPhi over 𝒜 via Blaschke selection + Lemma 6
  let logPhi : (Metric.sphere (0 : E) 1 → ℝ) → ℝ := fun f ↦
    -((Module.finrank ℝ E : ℝ) - q)⁻¹ *
      Real.log (weightedCovolume C (coneWulffShape C ϖ f) Θ) +
    ∫ u in ϖ_om, Real.log (f u.1) ∂ψ
  have hlogPhi_L : ∀ L ∈ 𝒜,
      logPhi (fun u ↦ absPseudoSupportFun L u.1) =
        ∫ u in ϖ_om, Real.log (absPseudoSupportFun L u.1) ∂ψ := by
    intro L hL
    dsimp [logPhi]
    rw [coneWulffShape_absPseudoSupportFun_eq hL.1, hL.2, Real.log_one, mul_zero, zero_add]
  have hlogPhi_bdd : BddAbove ((fun L ↦ logPhi (fun u ↦ absPseudoSupportFun L u.1)) '' 𝒜) := by
    refine ⟨Real.log b_max, ?_⟩
    rintro _ ⟨L, hL, rfl⟩
    dsimp only
    rw [hlogPhi_L L hL]
    obtain ⟨_, _, hsup_b⟩ := h𝒜_bounds L hL
    have hint_le : ∫ u in ϖ_om, Real.log (absPseudoSupportFun L u.1) ∂ψ ≤
        ∫ _ in ϖ_om, Real.log b_max ∂ψ := by
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ne_top ψ ϖ_om)) hϖ_meas
        fun u hu ↦ Real.log_le_log (absPseudoSupportFun_pos hL.1.isCPseudoCone (hϖ_sub hu))
          (hsup_b u.1 hu).2
      refine (integrableOn_const (C := max |Real.log m_min| |Real.log b_max|)
          (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
      · exact ((Real.continuousOn_log.comp
          ((continuousOn_absPseudoSupportFun hL.1.isCPseudoCone.nonempty
            hL.1.isCPseudoCone.subset).comp
            (continuous_subtype_val.comp continuous_subtype_val).continuousOn
            fun u _ ↦ u.2)
          fun u _ ↦ (absPseudoSupportFun_pos hL.1.isCPseudoCone u.2).ne').aestronglyMeasurable
          hϖ_meas)
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        have hlo : -(max |Real.log m_min| |Real.log b_max|) ≤
            Real.log (absPseudoSupportFun L u.1) := by
          have h1 : Real.log m_min ≤ Real.log (absPseudoSupportFun L u.1) :=
            Real.log_le_log hm_min_pos (hsup_b u.1 hu).1
          have h2 : -(max |Real.log m_min| |Real.log b_max|) ≤ Real.log m_min := by
            linarith [neg_abs_le (Real.log m_min), le_max_left |Real.log m_min| |Real.log b_max|]
          exact h2.trans h1
        have hhi : Real.log (absPseudoSupportFun L u.1) ≤
            max |Real.log m_min| |Real.log b_max| :=
          (Real.log_le_log (absPseudoSupportFun_pos hL.1.isCPseudoCone (hϖ_sub hu))
            (hsup_b u.1 hu).2).trans
            ((le_abs_self (Real.log b_max)).trans (le_max_right |Real.log m_min| |Real.log b_max|))
        exact ⟨hlo, hhi⟩
    rw [setIntegral_const, smul_eq_mul, hψ_real_ϖ, one_mul] at hint_le
    exact hint_le
  set S_val : ℝ := sSup ((fun L ↦ logPhi (fun u ↦ absPseudoSupportFun L u.1)) '' 𝒜)
  obtain ⟨yseq, _, hyseq_lim⟩ :=
    exists_seq_tendsto_sSup (h𝒜_ne.image _) hlogPhi_bdd
  have hyseq_mem' : ∀ n, ∃ L, L ∈ 𝒜 ∧ logPhi (fun u ↦ absPseudoSupportFun L u.1) = yseq n :=
    fun n ↦ hyseq_lim.2 n
  choose Lseq hLseq using hyseq_mem'
  have hLseq_𝒜 : ∀ j, Lseq j ∈ 𝒜 := fun j ↦ (hLseq j).1
  have hLseq_eq : ∀ j, logPhi (fun u ↦ absPseudoSupportFun (Lseq j) u.1) = yseq j :=
    fun j ↦ (hLseq j).2
  obtain ⟨v_ax, hv_ax_norm, _, hv_ax_dual⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  obtain ⟨K₀, φ_sub, hK₀_pc, hφ_mono, hK₀_tendsto⟩ :=
    pseudoCone_blaschke_selection hv_ax_dual (fun j ↦ (hLseq_𝒜 j).1.isCPseudoCone)
      hb_min_pos (fun j ↦ (h𝒜_bounds _ (hLseq_𝒜 j)).1)
      (fun j ↦ (h𝒜_bounds _ (hLseq_𝒜 j)).2.1)
  have hK₀_det : IsCDetermined C ϖ K₀ := by
    have hunif := tendstoUniformlyOn_absPseudoSupportFun hv_ax_dual hϖ_cpt hϖ_sub
      (fun j ↦ (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone) hK₀_pc hK₀_tendsto
    have hwulff_lim := tendstoPseudoCone_coneWulffShape hC_ne hv_ax_dual hϖ_ne hϖ_cpt hϖ_sub
      (fun j ↦ (continuousOn_absPseudoSupportFun (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone.nonempty
        (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone.subset).comp continuous_subtype_val.continuousOn
        fun _ hu ↦ hϖ_sub hu)
      (fun j u hu ↦ absPseudoSupportFun_pos (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone (hϖ_sub hu))
      ((continuousOn_absPseudoSupportFun hK₀_pc.nonempty hK₀_pc.subset).comp
        continuous_subtype_val.continuousOn fun _ hu ↦ hϖ_sub hu)
      (fun u hu ↦ absPseudoSupportFun_pos hK₀_pc (hϖ_sub hu)) hunif
    have hwulff_eq_seq :
        (fun j ↦ coneWulffShape C ϖ (absPseudoSupportFun (Lseq (φ_sub j)) ∘ Subtype.val)) =
          Lseq ∘ φ_sub :=
      funext fun j ↦ coneWulffShape_absPseudoSupportFun_eq (hLseq_𝒜 (φ_sub j)).1
    rw [hwulff_eq_seq] at hwulff_lim
    have hK₀_wulff : K₀ = coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun K₀ u.1) :=
      tendstoPseudoCone_unique hv_ax_dual hK₀_pc
        (isCPseudoCone_coneWulffShape hC_ne hϖ_ne hϖ_cpt hϖ_sub
          ((continuousOn_absPseudoSupportFun hK₀_pc.nonempty hK₀_pc.subset).comp
            continuous_subtype_val.continuousOn fun _ hu ↦ hϖ_sub hu)
          (fun u hu ↦ absPseudoSupportFun_pos hK₀_pc (hϖ_sub hu)))
        hK₀_tendsto hwulff_lim
    refine ⟨hK₀_pc, ?_⟩
    rw [← coneTrunc_def, coneTrunc_eq_coneWulffShape]
    exact hK₀_wulff
  have hK₀_cov : weightedCovolume C K₀ Θ = 1 := by
    have hweak := tendsto_weightedConeVolumeMeasure_of_isCDetermined hsal hint hv_ax_dual
      hϖ_ne hϖ_cpt hϖ_sub (fun j ↦ (hLseq_𝒜 (φ_sub j)).1) hK₀_det hΘ hK₀_tendsto
    have h1_lim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak)
      (1 : BoundedContinuousFunction (omegaDualCone C) ℝ)
    simp only [FunLike.coe_one, Pi.one_apply, integral_const, smul_eq_mul, mul_one] at h1_lim
    have h1_lim' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
        (nhds (weightedCovolume C K₀ Θ)) :=
      h1_lim.congr fun j ↦ (hLseq_𝒜 (φ_sub j)).2
    exact tendsto_nhds_unique h1_lim' tendsto_const_nhds
  have hK₀_𝒜 : K₀ ∈ 𝒜 := ⟨hK₀_det, hK₀_cov⟩
  have hK₀_max_𝒜 : logPhi (fun u ↦ absPseudoSupportFun K₀ u.1) = S_val := by
    have hunif := tendstoUniformlyOn_absPseudoSupportFun hv_ax_dual hϖ_cpt hϖ_sub
      (fun j ↦ (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone) hK₀_pc hK₀_tendsto
    have hdom_int : Integrable (fun _ : omegaDualCone C ↦ max |Real.log m_min| |Real.log b_max|)
        (ψ.restrict ϖ_om) :=
      integrableOn_const (hs := measure_ne_top ψ ϖ_om)
    have hint_lim : Tendsto
        (fun j ↦ ∫ u in ϖ_om, Real.log (absPseudoSupportFun (Lseq (φ_sub j)) u.1.1) ∂ψ)
        atTop (nhds (∫ u in ϖ_om, Real.log (absPseudoSupportFun K₀ u.1.1) ∂ψ)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun j ↦ ?_) hdom_int
        (fun j ↦ ?_) ?_
      · exact ((Real.continuousOn_log.comp
          ((continuousOn_absPseudoSupportFun (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone.nonempty
            (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone.subset).comp
            (continuous_subtype_val.comp continuous_subtype_val).continuousOn
            fun u _ ↦ u.2)
          fun u _ ↦ (absPseudoSupportFun_pos (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone
            u.2).ne').aestronglyMeasurable hϖ_meas)
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        obtain ⟨_, _, hsup_b⟩ := h𝒜_bounds _ (hLseq_𝒜 (φ_sub j))
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le (Real.log m_min))).trans
          (Real.log_le_log hm_min_pos (hsup_b u.1 hu).1),
          (Real.log_le_log (absPseudoSupportFun_pos (hLseq_𝒜 (φ_sub j)).1.isCPseudoCone
            (hϖ_sub hu)) (hsup_b u.1 hu).2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        have hpt := Metric.tendstoUniformlyOn_iff.mp hunif
        have hlim_u : Tendsto (fun j ↦ absPseudoSupportFun (Lseq (φ_sub j)) u.1.1) atTop
            (nhds (absPseudoSupportFun K₀ u.1.1)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt ε hε)
          exact ⟨N, fun j hj ↦ by rw [dist_comm]; exact hN j hj u.1 hu⟩
        exact (Real.continuousAt_log (absPseudoSupportFun_pos hK₀_pc (hϖ_sub hu)).ne').tendsto.comp
          hlim_u
    have hsub_lim : Tendsto
        (fun j ↦ logPhi (fun u ↦ absPseudoSupportFun (Lseq (φ_sub j)) u.1))
        atTop (nhds (logPhi (fun u ↦ absPseudoSupportFun K₀ u.1))) := by
      have heq1 : (fun j ↦ logPhi (fun u ↦ absPseudoSupportFun (Lseq (φ_sub j)) u.1)) =
          (fun j ↦ ∫ u in ϖ_om, Real.log (absPseudoSupportFun (Lseq (φ_sub j)) u.1.1) ∂ψ) :=
        funext fun j ↦ hlogPhi_L _ (hLseq_𝒜 (φ_sub j))
      rw [heq1, hlogPhi_L K₀ hK₀_𝒜]
      exact hint_lim
    have hsub_lim' : Tendsto
        (fun j ↦ logPhi (fun u ↦ absPseudoSupportFun (Lseq (φ_sub j)) u.1))
        atTop (nhds S_val) :=
      (hyseq_lim.1.comp hφ_mono.tendsto_atTop).congr fun j ↦ (hLseq_eq (φ_sub j)).symm
    exact tendsto_nhds_unique hsub_lim hsub_lim'
  -- Step 4: Maximality of logPhi on all positive continuous functions on ϖ
  have hlogPhi_scale : ∀ {h : Metric.sphere (0 : E) 1 → ℝ},
      ContinuousOn h ϖ → (∀ u ∈ ϖ, 0 < h u) → ∀ {c : ℝ}, 0 < c →
      logPhi (fun u ↦ c * h u) = logPhi h := by
    intro h hh_cont hh_pos c hc
    have hW_pc := isCPseudoCone_coneWulffShape hC_ne hϖ_ne hϖ_cpt hϖ_sub hh_cont hh_pos
    have hW_det := isCDetermined_coneWulffShape hC_ne hϖ_ne hϖ_cpt hϖ_sub hh_cont hh_pos
    have hVW_pos := weightedCovolume_pos hsal hint hϖ_cpt hϖ_sub hW_det hΘ
    dsimp [logPhi]
    rw [coneWulffShape_smul_pos hc,
      weightedCovolume_smul_pos hint hW_pc hΘ hc,
      Real.log_mul (Real.rpow_pos_of_pos hc _).ne' hVW_pos.ne',
      Real.log_rpow hc]
    have hlog_int : ∫ u in ϖ_om, Real.log (c * h u.1) ∂ψ =
        Real.log c + ∫ u in ϖ_om, Real.log (h u.1) ∂ψ := by
      have hint_h : IntegrableOn (fun u : omegaDualCone C ↦ Real.log (h u.1)) ϖ_om ψ := by
        obtain ⟨u_min, hu_min, hmin⟩ := hϖ_cpt.exists_isMinOn hϖ_ne hh_cont
        obtain ⟨u_max, _, hmax⟩ := hϖ_cpt.exists_isMaxOn hϖ_ne hh_cont
        refine (integrableOn_const (C := max |Real.log (h u_min)| |Real.log (h u_max)|)
            (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
        · exact ((Real.continuousOn_log.comp
            (hh_cont.comp continuous_subtype_val.continuousOn fun _ hu ↦ hu)
            fun u hu ↦ Set.mem_compl_singleton_iff.mpr (hh_pos u.1 hu).ne').aestronglyMeasurable
            hϖ_meas)
        · rw [ae_restrict_iff' hϖ_meas]
          refine Eventually.of_forall fun u hu ↦ ?_
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le (Real.log (h u_min)))).trans
            (Real.log_le_log (hh_pos u_min hu_min) (hmin hu)),
            (Real.log_le_log (hh_pos u.1 hu) (hmax hu)).trans
              ((le_abs_self _).trans (le_max_right _ _))⟩
      have heq_fn : EqOn (fun u : omegaDualCone C ↦ Real.log (c * h u.1))
          (fun u : omegaDualCone C ↦ Real.log c + Real.log (h u.1)) ϖ_om := fun u hu ↦
        Real.log_mul hc.ne' (hh_pos u.1 hu).ne'
      rw [setIntegral_congr_fun hϖ_meas heq_fn,
        integral_add (integrableOn_const (hs := measure_ne_top ψ ϖ_om)) hint_h]
      simp [hψ_real_ϖ]
    rw [hlog_int]
    field_simp [hnq_pos.ne']; ring
  have hlogPhi_max_all : ∀ {h : Metric.sphere (0 : E) 1 → ℝ},
      ContinuousOn h ϖ → (∀ u ∈ ϖ, 0 < h u) →
      logPhi h ≤ logPhi (fun u ↦ absPseudoSupportFun K₀ u.1) := by
    intro h hh_cont hh_pos
    let W := coneWulffShape C ϖ h
    have hW_det := isCDetermined_coneWulffShape hC_ne hϖ_ne hϖ_cpt hϖ_sub hh_cont hh_pos
    set V_W := weightedCovolume C W Θ
    have hVW_pos := weightedCovolume_pos hsal hint hϖ_cpt hϖ_sub hW_det hΘ
    set c := V_W ^ (-((Module.finrank ℝ E : ℝ) - q)⁻¹)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hVW_pos _
    let L := c • W
    have hL_det : IsCDetermined C ϖ L := isCDetermined_smul_pos hϖ_sub hW_det hc_pos
    have hL_cov : weightedCovolume C L Θ = 1 := by
      rw [weightedCovolume_smul_pos hint hW_det.isCPseudoCone hΘ hc_pos]
      have hpow : c ^ ((Module.finrank ℝ E : ℝ) - q) = V_W⁻¹ := by
        dsimp [c]
        rw [← Real.rpow_mul hVW_pos.le, neg_mul,
          inv_mul_cancel₀ hnq_pos.ne', Real.rpow_neg_one]
      rw [hpow, inv_mul_cancel₀ hVW_pos.ne']
    have hL_𝒜 : L ∈ 𝒜 := ⟨hL_det, hL_cov⟩
    rw [← hlogPhi_scale hh_cont hh_pos hc_pos]
    have hch_le : ∀ u ∈ ϖ, c * h u ≤ absPseudoSupportFun L u.1 := by
      intro u hu
      rw [absPseudoSupportFun_smul_pos hW_det.isCPseudoCone.nonempty
        hW_det.isCPseudoCone.subset hc_pos (interior_subset (hϖ_sub hu))]
      exact mul_le_mul_of_nonneg_left
        (le_absPseudoSupportFun_coneWulffShape hW_det.isCPseudoCone.nonempty hu
          (interior_subset (hϖ_sub hu))) hc_pos.le
    have hw_eq : coneWulffShape C ϖ (fun u ↦ c * h u) =
        coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun L u.1) := by
      rw [coneWulffShape_smul_pos hc_pos, coneWulffShape_absPseudoSupportFun_eq hL_det]
    have hstep1 : logPhi (fun u ↦ c * h u) ≤ logPhi (fun u ↦ absPseudoSupportFun L u.1) := by
      have hint_le : ∫ u in ϖ_om, Real.log (c * h u.1) ∂ψ ≤
          ∫ u in ϖ_om, Real.log (absPseudoSupportFun L u.1.1) ∂ψ := by
        refine setIntegral_mono_on ?_ ?_ hϖ_meas fun u hu ↦
          Real.log_le_log (mul_pos hc_pos (hh_pos u.1 hu)) (hch_le u.1 hu)
        · obtain ⟨u_min, hu_min, hmin⟩ := hϖ_cpt.exists_isMinOn hϖ_ne hh_cont
          obtain ⟨u_max, hu_max, hmax⟩ := hϖ_cpt.exists_isMaxOn hϖ_ne hh_cont
          refine (integrableOn_const (C := max |Real.log (c * h u_min)| |Real.log (c * h u_max)|)
              (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
          · exact ((Real.continuousOn_log.comp
              ((continuousOn_const.mul hh_cont).comp
                continuous_subtype_val.continuousOn fun _ hu ↦ hu)
              fun u hu ↦ Set.mem_compl_singleton_iff.mpr
                (mul_pos hc_pos (hh_pos u.1 hu)).ne').aestronglyMeasurable hϖ_meas)
          · rw [ae_restrict_iff' hϖ_meas]
            refine Eventually.of_forall fun u hu ↦ ?_
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨((neg_le_neg (le_max_left _ _)).trans
                (neg_abs_le (Real.log (c * h u_min)))).trans
              (Real.log_le_log (mul_pos hc_pos (hh_pos u_min hu_min))
                (mul_le_mul_of_nonneg_left (hmin hu) hc_pos.le)),
              (Real.log_le_log (mul_pos hc_pos (hh_pos u.1 hu))
                (mul_le_mul_of_nonneg_left (hmax hu) hc_pos.le)).trans
                ((le_abs_self _).trans (le_max_right _ _))⟩
        · obtain ⟨_, _, hsup_b⟩ := h𝒜_bounds L hL_𝒜
          refine (integrableOn_const (C := max |Real.log m_min| |Real.log b_max|)
              (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
          · exact ((Real.continuousOn_log.comp
              ((continuousOn_absPseudoSupportFun hL_det.isCPseudoCone.nonempty
                hL_det.isCPseudoCone.subset).comp
                (continuous_subtype_val.comp continuous_subtype_val).continuousOn
                fun u _ ↦ u.2)
              fun u _ ↦ Set.mem_compl_singleton_iff.mpr
                (absPseudoSupportFun_pos hL_det.isCPseudoCone u.2).ne').aestronglyMeasurable
              hϖ_meas)
          · rw [ae_restrict_iff' hϖ_meas]
            refine Eventually.of_forall fun u hu ↦ ?_
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le (Real.log m_min))).trans
              (Real.log_le_log hm_min_pos (hsup_b u.1 hu).1),
              (Real.log_le_log (absPseudoSupportFun_pos hL_det.isCPseudoCone (hϖ_sub hu))
                (hsup_b u.1 hu).2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
      dsimp [logPhi]
      rw [hw_eq]
      exact add_le_add_right hint_le _
    exact hstep1.trans ((le_csSup hlogPhi_bdd ⟨L, hL_𝒜, rfl⟩).trans_eq hK₀_max_𝒜.symm)
  -- Step 5: First-variation Euler-Lagrange equation via Lemma 8 and Lemma 5
  have heuler : ∀ (f : Metric.sphere (0 : E) 1 → ℝ), ContinuousOn f ϖ →
      ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ u in ϖ_om, f u.1 ∂weightedSurfaceAreaMeasure C K₀ Θ =
      ∫ u in ϖ_om, f u.1 / absPseudoSupportFun K₀ u.1.1 ∂ψ := by
    intro f hf_cont
    set h₀ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ absPseudoSupportFun K₀ u.1
    have hh₀_cont : ContinuousOn h₀ ϖ :=
      (continuousOn_absPseudoSupportFun hK₀_pc.nonempty hK₀_pc.subset).comp
        continuous_subtype_val.continuousOn fun _ hu ↦ hϖ_sub hu
    obtain ⟨m₀, hm₀_pos, hm₀_le⟩ :=
      exists_pos_le_absPseudoSupportFun_of_isCDetermined hϖ_cpt hϖ_sub hK₀_det
    obtain ⟨u_fmax, _, hmax_f⟩ := hϖ_cpt.exists_isMaxOn hϖ_ne hf_cont.norm
    set M_f : ℝ := ‖f u_fmax‖ + 1
    have hMf_pos : 0 < M_f := by dsimp [M_f]; positivity
    have hf_bound : ∀ u ∈ ϖ, |f u| ≤ M_f := fun u hu ↦
      (hmax_f hu).trans (by dsimp [M_f]; linarith)
    set ε₀ : ℝ := m₀ / (2 * M_f)
    have hε₀_pos : 0 < ε₀ := by positivity
    set h_t : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t u ↦ h₀ u + t * f u
    have hht_pos : ∀ {t : ℝ}, |t| ≤ ε₀ → ∀ u ∈ ϖ, 0 < h_t t u := by
      intro t ht u hu
      have habs : |t * f u| ≤ m₀ / 2 := by
        rw [abs_mul]
        calc |t| * |f u| ≤ ε₀ * M_f := mul_le_mul ht (hf_bound u hu) (abs_nonneg _) hε₀_pos.le
          _ = m₀ / 2 := by dsimp [ε₀]; field_simp [hMf_pos.ne']
      have h1 := (abs_le.mp habs).1
      have h2 := hm₀_le u hu
      dsimp [h_t]; linarith
    have hloc_max : IsLocalMax (fun t : ℝ ↦ logPhi (h_t t)) 0 := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h0_eq : h_t 0 = h₀ := funext fun u ↦ by simp [h_t]
      rw [h0_eq]
      exact hlogPhi_max_all (hh₀_cont.add (continuousOn_const.mul hf_cont)) (hht_pos ht.le)
    -- Derivative of the log-covolume term at t = 0 via Lemma 8
    have hd_cov := hasDerivAt_weightedCovolume_coneWulffShape hsal hint hϖ_ne hϖ_cpt hϖ_sub
      hK₀_det hf_cont hΘ
    have hcov0 : weightedCovolume C (coneWulffShape C ϖ (h_t 0)) Θ = 1 := by
      have heq : h_t 0 = h₀ := funext fun u ↦ by simp [h_t]
      rw [heq, coneWulffShape_absPseudoSupportFun_eq hK₀_det, hK₀_cov]
    have hd_log_cov : HasDerivAt
        (fun t : ℝ ↦ -((Module.finrank ℝ E : ℝ) - q)⁻¹ *
          Real.log (weightedCovolume C (coneWulffShape C ϖ (h_t t)) Θ))
        (-((Module.finrank ℝ E : ℝ) - q)⁻¹ *
          ∫ u in ϖ_om, f u.1 ∂weightedSurfaceAreaMeasure C K₀ Θ) 0 := by
      have h1 := ((Real.hasDerivAt_log (by rw [hcov0]; exact one_ne_zero)).comp
        (0 : ℝ) hd_cov).const_mul (-((Module.finrank ℝ E : ℝ) - q)⁻¹)
      convert h1 using 1
      · funext t; simp [h_t, h₀]
      · simp only [zero_mul, add_zero]
        rw [coneWulffShape_absPseudoSupportFun_eq hK₀_det, hK₀_cov, inv_one, one_mul]
    -- Derivative of the log-integral term at t = 0 via Dominated Convergence
    have hint_log0 : IntegrableOn (fun u : omegaDualCone C ↦ Real.log (h₀ u.1)) ϖ_om ψ := by
      obtain ⟨_, _, hsup_b⟩ := h𝒜_bounds K₀ hK₀_𝒜
      refine (integrableOn_const (C := max |Real.log m_min| |Real.log b_max|)
          (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
      · exact ((Real.continuousOn_log.comp
          (hh₀_cont.comp continuous_subtype_val.continuousOn fun _ hu ↦ hu)
          fun u hu ↦ Set.mem_compl_singleton_iff.mpr
            (hm₀_pos.trans_le (hm₀_le u.1 hu)).ne').aestronglyMeasurable hϖ_meas)
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le (Real.log m_min))).trans
          (Real.log_le_log hm_min_pos (hsup_b u.1 hu).1),
          (Real.log_le_log (hm₀_pos.trans_le (hm₀_le u.1 hu)) (hsup_b u.1 hu).2).trans
            ((le_abs_self _).trans (le_max_right _ _))⟩
    have hint_quot : IntegrableOn (fun u : omegaDualCone C ↦ f u.1 / h₀ u.1) ϖ_om ψ := by
      refine (integrableOn_const (C := M_f / m₀) (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
      · have hcont_q : ContinuousOn (fun u : omegaDualCone C ↦ f u.1 / h₀ u.1) ϖ_om :=
          (hf_cont.div hh₀_cont fun u hu ↦ (hm₀_pos.trans_le (hm₀_le u hu)).ne').comp
            continuous_subtype_val.continuousOn fun _ hu ↦ hu
        exact hcont_q.aestronglyMeasurable hϖ_meas
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hm₀_pos.trans_le (hm₀_le u.1 hu))]
        exact div_le_div₀ (by positivity) (hf_bound u.1 hu) hm₀_pos (hm₀_le u.1 hu)
    have hd_log_int : HasDerivAt
        (fun t : ℝ ↦ ∫ u in ϖ_om, Real.log (h_t t u.1) ∂ψ)
        (∫ u in ϖ_om, f u.1 / h₀ u.1 ∂ψ) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_seq_tendsto]
      intro tseq htseq
      simp only [zero_add, smul_eq_mul]
      have htseq_lim : Tendsto tseq atTop (nhds 0) := (tendsto_nhdsWithin_iff.mp htseq).1
      have htseq_ne : ∀ᶠ k in atTop, tseq k ≠ 0 := (tendsto_nhdsWithin_iff.mp htseq).2
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htseq_lim) ε₀ hε₀_pos)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp htseq_ne
      set N : ℕ := max N₁ N₂
      let g_seq : ℕ → omegaDualCone C → ℝ := fun k u ↦
        if k < N then 0 else (tseq k)⁻¹ * (Real.log (h_t (tseq k) u.1) - Real.log (h₀ u.1))
      have hslope_eq : ∀ᶠ k in atTop,
          (tseq k)⁻¹ * ((∫ u in ϖ_om, Real.log (h_t (tseq k) u.1) ∂ψ) -
            (∫ u in ϖ_om, Real.log (h_t 0 u.1) ∂ψ)) =
          ∫ u in ϖ_om, g_seq k u ∂ψ := by
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have htk : |tseq k| ≤ ε₀ := by
          simpa [Real.dist_eq] using (hN₁ k ((le_max_left _ _).trans hk)).le
        have hint_tk : IntegrableOn (fun u : omegaDualCone C ↦ Real.log (h_t (tseq k) u.1))
            ϖ_om ψ := by
          obtain ⟨_, _, hsup_b⟩ := h𝒜_bounds K₀ hK₀_𝒜
          refine (integrableOn_const
              (C := max |Real.log ((1 / 2 : ℝ) * m_min)| |Real.log ((3 / 2 : ℝ) * b_max)|)
              (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
          · exact ((Real.continuousOn_log.comp
              ((hh₀_cont.add (continuousOn_const.mul hf_cont)).comp
                continuous_subtype_val.continuousOn fun _ hu ↦ hu)
              fun u hu ↦ Set.mem_compl_singleton_iff.mpr
                (hht_pos htk u.1 hu).ne').aestronglyMeasurable hϖ_meas)
          · rw [ae_restrict_iff' hϖ_meas]
            refine Eventually.of_forall fun u hu ↦ ?_
            have habs : |tseq k * f u.1| ≤ m₀ / 2 := by
              rw [abs_mul]
              calc |tseq k| * |f u.1| ≤ ε₀ * M_f :=
                    mul_le_mul htk (hf_bound u.1 hu) (abs_nonneg _) hε₀_pos.le
                _ = m₀ / 2 := by dsimp [ε₀]; field_simp [hMf_pos.ne']
            have hlo : (1 / 2 : ℝ) * m_min ≤ h_t (tseq k) u.1 := by
              dsimp [h_t]; linarith [(abs_le.mp habs).1, hm₀_le u.1 hu, (hsup_b u.1 hu).1]
            have hhi : h_t (tseq k) u.1 ≤ (3 / 2 : ℝ) * b_max := by
              dsimp [h_t]; linarith [(abs_le.mp habs).2, hm₀_le u.1 hu, (hsup_b u.1 hu).2]
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨((neg_le_neg (le_max_left _ _)).trans
                (neg_abs_le (Real.log ((1 / 2 : ℝ) * m_min)))).trans
              (Real.log_le_log (by positivity) hlo),
              (Real.log_le_log (hht_pos htk u.1 hu) hhi).trans
                ((le_abs_self _).trans (le_max_right _ _))⟩
        have h0_eq : (fun u : omegaDualCone C ↦ Real.log (h_t 0 u.1)) =
            (fun u : omegaDualCone C ↦ Real.log (h₀ u.1)) :=
          funext fun u ↦ by simp [h_t]
        rw [h0_eq, ← integral_sub hint_tk hint_log0, ← integral_const_mul]
        refine setIntegral_congr_fun hϖ_meas fun u _ ↦ ?_
        simp [g_seq, not_lt.mpr hk]
      refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
      set C_dom : ℝ := M_f / m₀ + 2 * ε₀ * (M_f / m₀) ^ 2
      have hdom_int : Integrable (fun _ : omegaDualCone C ↦ C_dom) (ψ.restrict ϖ_om) :=
        integrableOn_const (hs := measure_ne_top ψ ϖ_om)
      refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hdom_int
        (fun k ↦ ?_) ?_
      · by_cases hk : k < N
        · have : g_seq k = fun _ ↦ 0 := funext fun u ↦ by simp [g_seq, hk]
          rw [this]; exact aestronglyMeasurable_const
        · push Not at hk
          have htk : |tseq k| ≤ ε₀ := by
            simpa [Real.dist_eq] using (hN₁ k ((le_max_left _ _).trans hk)).le
          have hint_tk : IntegrableOn (fun u : omegaDualCone C ↦ Real.log (h_t (tseq k) u.1))
              ϖ_om ψ := by
            obtain ⟨_, _, hsup_b⟩ := h𝒜_bounds K₀ hK₀_𝒜
            refine (integrableOn_const
                (C := max |Real.log ((1 / 2 : ℝ) * m_min)| |Real.log ((3 / 2 : ℝ) * b_max)|)
                (hs := measure_ne_top ψ ϖ_om)).mono' ?_ ?_
            · exact ((Real.continuousOn_log.comp
                ((hh₀_cont.add (continuousOn_const.mul hf_cont)).comp
                  continuous_subtype_val.continuousOn fun _ hu ↦ hu)
                fun u hu ↦ Set.mem_compl_singleton_iff.mpr
                  (hht_pos htk u.1 hu).ne').aestronglyMeasurable hϖ_meas)
            · rw [ae_restrict_iff' hϖ_meas]
              refine Eventually.of_forall fun u hu ↦ ?_
              have habs : |tseq k * f u.1| ≤ m₀ / 2 := by
                rw [abs_mul]
                calc |tseq k| * |f u.1| ≤ ε₀ * M_f :=
                      mul_le_mul htk (hf_bound u.1 hu) (abs_nonneg _) hε₀_pos.le
                  _ = m₀ / 2 := by dsimp [ε₀]; field_simp [hMf_pos.ne']
              have hlo : (1 / 2 : ℝ) * m_min ≤ h_t (tseq k) u.1 := by
                dsimp [h_t]; linarith [(abs_le.mp habs).1, hm₀_le u.1 hu, (hsup_b u.1 hu).1]
              have hhi : h_t (tseq k) u.1 ≤ (3 / 2 : ℝ) * b_max := by
                dsimp [h_t]; linarith [(abs_le.mp habs).2, hm₀_le u.1 hu, (hsup_b u.1 hu).2]
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨((neg_le_neg (le_max_left _ _)).trans
                  (neg_abs_le (Real.log ((1 / 2 : ℝ) * m_min)))).trans
                (Real.log_le_log (by positivity) hlo),
                (Real.log_le_log (hht_pos htk u.1 hu) hhi).trans
                  ((le_abs_self _).trans (le_max_right _ _))⟩
          have heq : g_seq k = fun u ↦ (tseq k)⁻¹ *
              (Real.log (h_t (tseq k) u.1) - Real.log (h₀ u.1)) :=
            funext fun u ↦ by simp [g_seq, not_lt.mpr hk]
          rw [heq]
          exact ((hint_tk.sub hint_log0).const_mul (tseq k)⁻¹).aestronglyMeasurable
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        by_cases hk : k < N
        · simp only [g_seq, hk, ↓reduceIte, norm_zero]
          dsimp [C_dom]; positivity
        · push Not at hk
          have htk_le : |tseq k| ≤ ε₀ := by
            simpa [Real.dist_eq] using (hN₁ k ((le_max_left _ _).trans hk)).le
          have htk_ne : tseq k ≠ 0 := hN₂ k ((le_max_right _ _).trans hk)
          simp only [g_seq, not_lt.mpr hk, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv]
          have hh₀u_pos : 0 < h₀ u.1 := hm₀_pos.trans_le (hm₀_le u.1 hu)
          have hhtu_pos : 0 < h_t (tseq k) u.1 := hht_pos htk_le u.1 hu
          set x : ℝ := tseq k * (f u.1 / h₀ u.1)
          have hx_abs : |x| ≤ 1 / 2 := by
            dsimp [x]
            rw [abs_mul, abs_div, abs_of_pos hh₀u_pos]
            calc |tseq k| * (|f u.1| / h₀ u.1)
                ≤ ε₀ * (M_f / m₀) :=
                  mul_le_mul htk_le (div_le_div₀ (by positivity) (hf_bound u.1 hu) hm₀_pos
                    (hm₀_le u.1 hu)) (by positivity) hε₀_pos.le
              _ = 1 / 2 := by dsimp [ε₀]; field_simp [hMf_pos.ne', hm₀_pos.ne']
          have h1x : 1 + x = h_t (tseq k) u.1 / h₀ u.1 := by
            dsimp [x, h_t]; field_simp [hh₀u_pos.ne']
          have hlog_sub : Real.log (h_t (tseq k) u.1) - Real.log (h₀ u.1) =
              Real.log (1 + x) := by
            rw [h1x, Real.log_div hhtu_pos.ne' hh₀u_pos.ne']
          have hquad := abs_log_one_add_sub_le hx_abs
          have hlin_bd : |x| ≤ |tseq k| * (M_f / m₀) := by
            dsimp [x]; rw [abs_mul, abs_div, abs_of_pos hh₀u_pos]
            exact mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) (hf_bound u.1 hu) hm₀_pos (hm₀_le u.1 hu))
              (abs_nonneg _)
          have hquad_bd : 2 * x ^ 2 ≤ |tseq k| * (2 * ε₀ * (M_f / m₀) ^ 2) := by
            have hx2 : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
            rw [hx2]
            calc 2 * (|x| * |x|) ≤ 2 * ((|tseq k| * (M_f / m₀)) * (ε₀ * (M_f / m₀))) := by
                  gcongr
                  calc |x| ≤ |tseq k| * (M_f / m₀) := hlin_bd
                    _ ≤ ε₀ * (M_f / m₀) :=
                        mul_le_mul_of_nonneg_right htk_le (by positivity)
              _ = |tseq k| * (2 * ε₀ * (M_f / m₀) ^ 2) := by ring
          have htot : |Real.log (1 + x)| ≤ |tseq k| * C_dom := by
            calc |Real.log (1 + x)| = |(Real.log (1 + x) - x) + x| := by ring_nf
              _ ≤ |Real.log (1 + x) - x| + |x| := abs_add_le _ _
              _ ≤ 2 * x ^ 2 + |x| := add_le_add_left hquad _
              _ ≤ |tseq k| * (2 * ε₀ * (M_f / m₀) ^ 2) + |tseq k| * (M_f / m₀) :=
                  add_le_add hquad_bd hlin_bd
              _ = |tseq k| * C_dom := by dsimp [C_dom]; ring
          rw [hlog_sub]
          calc |tseq k|⁻¹ * |Real.log (1 + x)|
              ≤ |tseq k|⁻¹ * (|tseq k| * C_dom) :=
                mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (abs_nonneg _))
            _ = C_dom := inv_mul_cancel_left₀ (abs_ne_zero.mpr htk_ne) _
      · rw [ae_restrict_iff' hϖ_meas]
        refine Eventually.of_forall fun u hu ↦ ?_
        have hh₀u_pos : 0 < h₀ u.1 := hm₀_pos.trans_le (hm₀_le u.1 hu)
        have hderiv_u : HasDerivAt (fun t : ℝ ↦ Real.log (h_t t u.1))
            (f u.1 / h₀ u.1) 0 := by
          have hd1 : HasDerivAt (fun t : ℝ ↦ h₀ u.1 + t * f u.1) (f u.1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f u.1)).const_add (h₀ u.1)
          have hd2 := (Real.hasDerivAt_log (by simp [hh₀u_pos.ne'])).comp (0 : ℝ) hd1
          simpa [h_t, Function.comp_def, div_eq_inv_mul] using hd2
        have hslope_u := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_u).comp htseq
        refine hslope_u.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        have h0_eq : h_t 0 u.1 = h₀ u.1 := by simp [h_t]
        dsimp only [Function.comp_def, g_seq]
        rw [ite_eq_right (not_lt.mpr hk)]
        simp [h0_eq]
    have hd_tot := hd_log_cov.add hd_log_int
    have hzero := hloc_max.hasDerivAt_eq_zero hd_tot
    linarith
  -- Step 6: Conclude V_{K₀}^Θ = ψ by testing against BoundedContinuousFunction (omegaDualCone C) ℝ
  classical
  have : IsFiniteMeasure (weightedConeVolumeMeasure C K₀ Θ) :=
    isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK₀_pc hΘ
  refine ⟨K₀, hK₀_det, MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_⟩
  let f : Metric.sphere (0 : E) 1 → ℝ :=
    Function.extend Subtype.val (fun u : omegaDualCone C ↦ g u * absPseudoSupportFun K₀ u.1.1) 0
  have hf_cont : ContinuousOn f ϖ := by
    have hcont_g : Continuous (fun u : omegaDualCone C ↦ g u * absPseudoSupportFun K₀ u.1.1) :=
      g.continuous.mul
        ((continuousOn_absPseudoSupportFun hK₀_pc.nonempty hK₀_pc.subset).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2)
    have heq_on : EqOn f
        (fun u : Metric.sphere (0 : E) 1 ↦
          if hu : u ∈ omegaDualCone C then g ⟨u, hu⟩ * absPseudoSupportFun K₀ u.1 else 0) ϖ := by
      intro u hu
      have hu_om : u ∈ omegaDualCone C := hϖ_sub hu
      dsimp only
      rw [dite_eq_left hu_om]
      change Function.extend Subtype.val
        (fun w : omegaDualCone C ↦ g w * absPseudoSupportFun K₀ w.1.1) 0
        (Subtype.val (⟨u, hu_om⟩ : omegaDualCone C)) = g ⟨u, hu_om⟩ * absPseudoSupportFun K₀ u.1
      rw [Subtype.val_injective.extend_apply]
    refine ContinuousOn.congr ?_ heq_on
    intro u hu
    have hu_om : u ∈ omegaDualCone C := hϖ_sub hu
    have hnhds : {w : Metric.sphere (0 : E) 1 | w ∈ omegaDualCone C} ∈ nhds u :=
      (isOpen_omegaDualCone C).mem_nhds hu_om
    have hcont_at : ContinuousAt
        (fun w : Metric.sphere (0 : E) 1 ↦
          if hw : w ∈ omegaDualCone C then g ⟨w, hw⟩ * absPseudoSupportFun K₀ w.1 else 0) u := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hball₁⟩ :=
        Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := ⟨u, hu_om⟩)) ε hε
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
      have hw_om : w ∈ omegaDualCone C := hball₂ ((lt_min_iff.mp hw).2)
      rw [dite_eq_left hw_om, dite_eq_left hu_om]
      exact hball₁ (lt_min_iff.mp hw).1
    exact hcont_at.continuousWithinAt
  have hf_val : ∀ u : omegaDualCone C, f u.1 = g u * absPseudoSupportFun K₀ u.1.1 := fun u ↦ by
    change Function.extend Subtype.val
      (fun w : omegaDualCone C ↦ g w * absPseudoSupportFun K₀ w.1.1) 0 (Subtype.val u) = _
    rw [Subtype.val_injective.extend_apply]
  have hS_supp : weightedSurfaceAreaMeasure C K₀ Θ {u : omegaDualCone C | u.1 ∉ ϖ} = 0 :=
    weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined hsal hint hϖ_cpt hϖ_sub hK₀_det hΘ
  have hmeas_compl : MeasurableSet {u : omegaDualCone C | u.1 ∉ ϖ} := hϖ_meas.compl
  have hV_supp : weightedConeVolumeMeasure C K₀ Θ {u : omegaDualCone C | u.1 ∉ ϖ} = 0 := by
    rw [weightedConeVolumeMeasure_eq_div_lintegral hsal hint hK₀_pc hΘ hmeas_compl]
    simp [setLIntegral_measure_zero _ _ hS_supp]
  have hint_V : ∫ u, g u ∂weightedConeVolumeMeasure C K₀ Θ =
      ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ u in ϖ_om, f u.1 ∂weightedSurfaceAreaMeasure C K₀ Θ := by
    have huniv_V : ∫ u, g u ∂weightedConeVolumeMeasure C K₀ Θ =
        ∫ u in ϖ_om, g u ∂weightedConeVolumeMeasure C K₀ Θ := by
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun _ h ↦ h.2) hV_supp,
        measure_mono_null (fun _ h ↦ False.elim (h.2 trivial)) measure_empty⟩
    let dens_nn : omegaDualCone C → ℝ≥0 := fun u ↦
      ⟨((Module.finrank ℝ E : ℝ) - q)⁻¹ * absPseudoSupportFun K₀ u.1.1,
        mul_nonneg (inv_nonneg.mpr hnq_pos.le) (absPseudoSupportFun_pos hK₀_pc u.2).le⟩
    have hdens_eq : (fun u : omegaDualCone C ↦
        ENNReal.ofReal (((Module.finrank ℝ E : ℝ) - q)⁻¹ * absPseudoSupportFun K₀ u.1.1)) =
        fun u : omegaDualCone C ↦ (dens_nn u : ℝ≥0∞) := by
      ext u
      exact ENNReal.ofReal_eq_coe_nnreal _
    have hcont_nn : Continuous dens_nn :=
      Continuous.subtype_mk
        (((continuousOn_absPseudoSupportFun hK₀_pc.nonempty hK₀_pc.subset).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2).const_mul _) _
    rw [huniv_V, weightedConeVolumeMeasure_eq_withDensity_weightedSurfaceAreaMeasure
        hsal hint hK₀_pc hΘ, hdens_eq,
      setIntegral_withDensity_eq_setIntegral_smul₀ hcont_nn.aemeasurable g hϖ_meas,
      ← integral_const_mul]
    refine setIntegral_congr_fun hϖ_meas fun u hu ↦ ?_
    change (((Module.finrank ℝ E : ℝ) - q)⁻¹ * absPseudoSupportFun K₀ u.1.1) * g u = _
    rw [hf_val u]
    ring
  have hint_ψ : ∫ u, g u ∂ψ =
      ∫ u in ϖ_om, f u.1 / absPseudoSupportFun K₀ u.1.1 ∂ψ := by
    have huniv_ψ : ∫ u, g u ∂ψ = ∫ u in ϖ_om, g u ∂ψ := by
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun _ h ↦ h.2) hψ_supp,
        measure_mono_null (fun _ h ↦ False.elim (h.2 trivial)) measure_empty⟩
    rw [huniv_ψ]
    refine setIntegral_congr_fun hϖ_meas fun u hu ↦ ?_
    rw [hf_val u, mul_div_cancel_right₀ _ (absPseudoSupportFun_pos hK₀_pc (hϖ_sub hu)).ne']
  rw [hint_V, hint_ψ, heuler f hf_cont]

end Realization

end Papers.arxiv_2407_05095
