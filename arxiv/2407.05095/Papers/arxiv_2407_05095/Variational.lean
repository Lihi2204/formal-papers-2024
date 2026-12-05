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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_05095.Defs
public import Papers.arxiv_2407_05095.Measures
public import Papers.arxiv_2407_05095.WeightedProperties
public import Papers.arxiv_2407_05095.WeakConvergence
public import Papers.arxiv_2407_05095.LocalWeakConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Variational Lemma and Integral Representation of Weighted Covolume

Formalization of the first half of Section 5 (`\label{sec5}`) of Rolf Schneider,
*Weighted cone-volume measures of pseudo-cones* (`arXiv:2407.05095`):

- **Radial integral formula & positivity for weighted covolume**
  (`weightedCovolume_eq_div_integral_omegaCone`, `weightedCovolume_pos`):
  $$V_\Theta(K) = \frac{1}{n - q} \int_{\Omega_C} \Theta(w)\,\rho_K(w)^{n - q}\,
    \mathrm{d}\sigma(w) > 0.$$
- **Variational formula for cone Wulff shapes** (`hasDerivAt_weightedCovolume_coneWulffShape`,
  Lemma 8 / `\label{L5.1}`): for $K \in \mathcal{K}(C, \varpi)$ and $f \in C(\varpi)$,
  $$\lim_{t \to 0} \frac{V_\Theta([\overline{h}_K|_{\varpi} + t f]) - V_\Theta(K)}{t} =
    \int_{\varpi} f(u)\,S_{n-1}^\Theta(K, \mathrm{d}u).$$

## Source correspondence

`main.tex` (Section `\label{sec5}`):
- Lemma 8 (`\label{L5.1}`): `hasDerivAt_weightedCovolume_coneWulffShape`.
-/

@[expose] public section
noncomputable section

open BoundedContinuousFunction Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

attribute [local instance] Subtype.borelSpace

namespace Papers.arxiv_2407_05095

section Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Private analytic helpers -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_isPseudoCone {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ne_zero_of_sphere (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma abs_rpow_sub_rpow_le {p r₁ r₂ : ℝ} (hp : 0 < p) (hr₁ : 0 < r₁)
    (hlo : (1 / 2 : ℝ) * r₁ ≤ r₂) (hhi : r₂ ≤ (3 / 2 : ℝ) * r₁) :
    |r₂ ^ p - r₁ ^ p| ≤
      p * max ((3 / 2 : ℝ) ^ (p - 1)) ((1 / 2 : ℝ) ^ (p - 1)) *
        r₁ ^ (p - 1) * |r₂ - r₁| := by
  set C_p : ℝ := max ((3 / 2 : ℝ) ^ (p - 1)) ((1 / 2 : ℝ) ^ (p - 1))
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · simp
  · set a : ℝ := min r₁ r₂
    set b : ℝ := max r₁ r₂
    have ha_pos : 0 < a := lt_min hr₁ (by linarith)
    have ha_ge : (1 / 2 : ℝ) * r₁ ≤ a := le_min (by linarith) hlo
    have hb_le : b ≤ (3 / 2 : ℝ) * r₁ := max_le (by linarith) hhi
    have hab_lt : a < b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa [a, b, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
      · simpa [a, b, min_eq_right hgt.le, max_eq_left hgt.le] using hgt
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Icc a b) := fun x hx ↦
      (Real.continuousAt_rpow_const x p
        (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p) _ hab_lt hcont hderiv
    have hc_pos : 0 < c := ha_pos.trans hc.1
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hdiff_eq : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) :=
      (div_eq_iff hba_pos.ne').mp hslope.symm
    have habs_val : |r₂ ^ p - r₁ ^ p| = b ^ p - a ^ p := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_pos (sub_pos.mpr (Real.rpow_lt_rpow hr₁.le hlt hp))]
        simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
      · rw [abs_of_neg (sub_neg.mpr (Real.rpow_lt_rpow (by linarith) hgt hp)), neg_sub]
        simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le]
    have habs_arg : |r₂ - r₁| = b - a := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_pos (sub_pos.mpr hlt)]
        simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
      · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
        simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le]
    have hcp_le : c ^ (p - 1) ≤ C_p * r₁ ^ (p - 1) := by
      by_cases hp1 : 0 ≤ p - 1
      · have h1 : c ≤ (3 / 2 : ℝ) * r₁ := hc.2.le.trans hb_le
        calc c ^ (p - 1) ≤ ((3 / 2 : ℝ) * r₁) ^ (p - 1) :=
              Real.rpow_le_rpow hc_pos.le h1 hp1
          _ = (3 / 2 : ℝ) ^ (p - 1) * r₁ ^ (p - 1) :=
              Real.mul_rpow (by positivity) hr₁.le
          _ ≤ C_p * r₁ ^ (p - 1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr₁.le _)
      · push Not at hp1
        have h1 : (1 / 2 : ℝ) * r₁ ≤ c := ha_ge.trans hc.1.le
        calc c ^ (p - 1) ≤ ((1 / 2 : ℝ) * r₁) ^ (p - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1 hp1.le
          _ = (1 / 2 : ℝ) ^ (p - 1) * r₁ ^ (p - 1) :=
              Real.mul_rpow (by positivity) hr₁.le
          _ ≤ C_p * r₁ ^ (p - 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr₁.le _)
    rw [habs_val, habs_arg, hdiff_eq]
    have hnonneg : 0 ≤ p * c ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg hc_pos.le _)
    calc p * c ^ (p - 1) * (b - a)
        ≤ (p * (C_p * r₁ ^ (p - 1))) * (b - a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp_le hp.le) hba_pos.le
      _ = p * C_p * r₁ ^ (p - 1) * (b - a) := by ring

/-! ### Section 1: Radial integral formula for weighted covolume -/

omit [MeasurableSpace E] [BorelSpace E] in
private lemma weightedRadial_integrand_eq {C : ProperCone ℝ E}
    (hn : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    Θ (pseudoRadialMap K v) * absPseudoSupportFun K (radialGaussMapPC K v).1 *
        pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) /
          |⟪v.1, (radialGaussMapPC K v).1⟫| =
      Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q) := by
  have hv0 : v.1 ≠ 0 := ne_zero_of_sphere v
  have hv_dom := interior_cone_subset_radialConeDomain hK hv
  have hρ_pos : 0 < pseudoRadialFun K v.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom).1
  have hinner_pos : 0 < |⟪v.1, (radialGaussMapPC K v).1⟫| :=
    abs_inner_radialGaussMapPC_pos hK hv
  rw [absPseudoSupportFun_radialGaussMapPC_eq hK hv, pseudoRadialMap_def,
    hΘ.smul_pos ⟨interior_subset hv, hv0⟩ hρ_pos]
  have hpow1 : pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) =
      pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [hpow1]
  have hsplit : pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q) =
      pseudoRadialFun K v.1 * (pseudoRadialFun K v.1 ^ (-q) *
        pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - 1)) := by
    rw [← Real.rpow_add hρ_pos,
      ← Real.rpow_one_add' hρ_pos.le (by linarith [hΘ.lt_finrank])]
    congr 1; ring
  rw [hsplit]
  field_simp [hinner_pos.ne']

private lemma omegaCone_inter_preimage_coeDualSet_univ_ae_eq {C : ProperCone ℝ E}
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C) {K : Set E} (hK : IsCDetermined C ϖ K) :
    (omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C Set.univ)
      =ᵐ[(volume : Measure E).toSphere] omegaCone C := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 h.1.1)) measure_empty,
    measure_mono_null (fun v hv ↦ ?_) (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone)⟩
  by_contra hv_reg
  have hmem_du : radialGaussMapPC K v ∈ omegaDualCone C :=
    hϖ_sub (radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv.1 hv_reg)
  refine hv.2 ⟨hv.1, ?_⟩
  simp only [mem_preimage, coeDualSet_def, Set.image_univ, mem_range]
  exact ⟨⟨radialGaussMapPC K v, hmem_du⟩, rfl⟩

/-- Integrability of $v \mapsto \Theta(v)\,\rho_K(v)^{n - q}$ on $\Omega_C$ for
$K \in \mathcal{K}(C, \varpi)$. -/
theorem integrableOn_weightedRadial_omegaCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C) {K : Set E} (hK : IsCDetermined C ϖ K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    IntegrableOn
      (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q))
      (omegaCone C) ((volume : Measure E).toSphere) := by
  classical
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isCPseudoCone.isPseudoCone
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have : IsFiniteMeasure (weightedSurfaceAreaMeasure C K Θ) :=
    isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint hK.isCPseudoCone hΘ
  have hcont_g : ContinuousOn
      (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q)) (omegaCone C) := by
    refine (hΘ.continuousOn.comp continuous_subtype_val.continuousOn
      fun v hv ↦ ⟨interior_subset hv, ne_zero_of_sphere v⟩).mul ?_
    exact (continuousOn_pseudoRadialFun_omegaCone hK.isCPseudoCone).rpow_const fun v hv ↦ Or.inl
      (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
        (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1.ne'
  have hae_meas : AEStronglyMeasurable
      (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q))
      (((volume : Measure E).toSphere).restrict (omegaCone C)) :=
    hcont_g.aestronglyMeasurable (isOpen_omegaCone C).measurableSet
  have hnonneg : ∀ᵐ v ∂(((volume : Measure E).toSphere).restrict (omegaCone C)),
      0 ≤ Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q) := by
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have hρ_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1
    exact mul_nonneg (hΘ.nonneg ⟨interior_subset hv, ne_zero_of_sphere v⟩)
      (Real.rpow_nonneg hρ_pos.le _)
  refine ⟨hae_meas, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
  have hbound : ∀ u : omegaDualCone C, absPseudoSupportFun K u.1 ≤ pseudoConeDist K := by
    intro u
    obtain ⟨z, hzK, hznorm, _⟩ := hK.isCPseudoCone.isPseudoCone.exists_norm_eq_pseudoConeDist
    have hle_neg : absPseudoSupportFun K u.1 ≤ -⟪z, u.1⟫ := by
      rw [absPseudoSupportFun_def, pseudoSupportFun_def, neg_le]
      exact le_csSup (bddAbove_inner_image_of_mem_polarCone hK.isCPseudoCone.subset
        (interior_subset u.2 : u.1.1 ∈ (polarCone C : Set E)))
        ⟨z, hzK, by simp [real_inner_comm]⟩
    calc absPseudoSupportFun K u.1 ≤ -⟪z, u.1⟫ := hle_neg
      _ ≤ |⟪z, u.1⟫| := neg_le_abs _
      _ ≤ ‖z‖ * ‖(u.1 : E)‖ := abs_real_inner_le_norm z u.1
      _ = pseudoConeDist K := by rw [hznorm, mem_sphere_zero_iff_norm.mp u.1.2, mul_one]
  have hae_univ := omegaCone_inter_preimage_coeDualSet_univ_ae_eq hϖ_cpt hϖ_sub hK
  have hlint_eq :
      ∫⁻ v in omegaCone C,
        ENNReal.ofReal (Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q))
        ∂(volume : Measure E).toSphere =
      ∫⁻ u in Set.univ, ENNReal.ofReal (absPseudoSupportFun K u.1.1)
        ∂weightedSurfaceAreaMeasure C K Θ := by
    rw [lintegral_weightedSurfaceAreaMeasure_eq_lintegral_omegaCone hsal hint hK.isCPseudoCone
      hΘ.continuousOn MeasurableSet.univ
      (F := fun u : omegaDualCone C ↦ ENNReal.ofReal (absPseudoSupportFun K u.1.1))
      (ENNReal.measurable_ofReal.comp ((continuousOn_absPseudoSupportFun hK.isCPseudoCone.nonempty
        hK.isCPseudoCone.subset).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2).measurable),
      Measure.restrict_congr_set hae_univ]
    refine setLIntegral_congr_fun_ae (isOpen_omegaCone C).measurableSet
      (Filter.Eventually.mono
        (compl_mem_ae_iff.mpr (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone))
        fun v hv_nsing hv ↦ ?_)
    have hmem_du : radialGaussMapPC K v ∈ omegaDualCone C :=
      hϖ_sub (radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv hv_nsing)
    rw [dite_eq_left hmem_du, ← weightedRadial_integrand_eq hn hK.isCPseudoCone hΘ hv,
      surfDensity_def,
      ← ENNReal.ofReal_mul (absPseudoSupportFun_pos hK.isCPseudoCone hmem_du).le]
    congr 1; ring
  rw [hlint_eq]
  calc ∫⁻ u in Set.univ, ENNReal.ofReal (absPseudoSupportFun K u.1.1)
        ∂weightedSurfaceAreaMeasure C K Θ
      ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (pseudoConeDist K)
          ∂weightedSurfaceAreaMeasure C K Θ :=
        setLIntegral_mono' MeasurableSet.univ fun u _ ↦ ENNReal.ofReal_le_ofReal (hbound u)
    _ = ENNReal.ofReal (pseudoConeDist K) * weightedSurfaceAreaMeasure C K Θ Set.univ := by
        simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **Radial integral formula for $\Theta$-weighted covolume**:
$$V_\Theta(K) = \frac{1}{n - q} \int_{\Omega_C} \Theta(w)\,\rho_K(w)^{n - q}\,\mathrm{d}\sigma(w)$$
for $K \in \mathcal{K}(C, \varpi)$. -/
theorem weightedCovolume_eq_div_integral_omegaCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C) {K : Set E} (hK : IsCDetermined C ϖ K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    weightedCovolume C K Θ =
      ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ v in omegaCone C, Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q)
          ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isCPseudoCone.isPseudoCone
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rw [weightedCovolume_def,
    weightedConeVolumeMeasure_eq_div_integral hsal hint hK.isCPseudoCone hΘ MeasurableSet.univ,
    Measure.restrict_univ, ← Measure.restrict_univ (μ := weightedSurfaceAreaMeasure C K Θ),
    integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone hsal hint hK.isCPseudoCone
      (fun _ hy ↦ hΘ.nonneg hy) hΘ.continuousOn MeasurableSet.univ
      (g := fun u : omegaDualCone C ↦ absPseudoSupportFun K u.1.1)
      ((continuousOn_absPseudoSupportFun hK.isCPseudoCone.nonempty
        hK.isCPseudoCone.subset).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2).measurable]
  congr 1
  have hae_univ := omegaCone_inter_preimage_coeDualSet_univ_ae_eq hϖ_cpt hϖ_sub hK
  rw [setIntegral_congr_set hae_univ]
  refine setIntegral_congr_ae (isOpen_omegaCone C).measurableSet
    (Filter.Eventually.mono
      (compl_mem_ae_iff.mpr (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone))
      fun v hv_nsing hv ↦ ?_)
  have hmem_du : radialGaussMapPC K v ∈ omegaDualCone C :=
    hϖ_sub (radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv hv_nsing)
  rw [dite_eq_left hmem_du, ← weightedRadial_integrand_eq hn hK.isCPseudoCone hΘ hv]
  ring

/-- For any $C$-determined pseudo-cone `K ∈ K(C, ϖ)` and weight density `Θ`,
`0 < weightedCovolume C K Θ`. -/
theorem weightedCovolume_pos {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C) {K : Set E} (hK : IsCDetermined C ϖ K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    0 < weightedCovolume C K Θ := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isCPseudoCone.isPseudoCone
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  rw [weightedCovolume_eq_div_integral_omegaCone hsal hint hϖ_cpt hϖ_sub hK hΘ]
  refine mul_pos (inv_pos.mpr hnq_pos) ?_
  have hint_g := integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hK hΘ
  have hnonneg : 0 ≤ᵐ[(volume : Measure E).toSphere.restrict (omegaCone C)]
      fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q) := by
    rw [EventuallyLE, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have hρ_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1
    exact mul_nonneg (hΘ.nonneg ⟨interior_subset hv, ne_zero_of_sphere v⟩)
      (Real.rpow_nonneg hρ_pos.le _)
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint_g]
  obtain ⟨v₀, hv₀_norm, hv₀_int, _⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  let u₀ : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  have hu₀_om : u₀ ∈ omegaCone C := hv₀_int
  have hcont_g : ContinuousOn
      (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q)) (omegaCone C) := by
    refine (hΘ.continuousOn.comp continuous_subtype_val.continuousOn
      fun v hv ↦ ⟨interior_subset hv, ne_zero_of_sphere v⟩).mul ?_
    exact (continuousOn_pseudoRadialFun_omegaCone hK.isCPseudoCone).rpow_const fun v hv ↦ Or.inl
      (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
        (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1.ne'
  have hu₀_pos : 0 < Θ u₀.1 * pseudoRadialFun K u₀.1 ^ ((Module.finrank ℝ E : ℝ) - q) := by
    have hρ_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (interior_cone_subset_radialConeDomain hK.isCPseudoCone hu₀_om)).1
    exact mul_pos (hΘ.pos ⟨interior_subset hu₀_om, ne_zero_of_sphere u₀⟩)
      (Real.rpow_pos_of_pos hρ_pos _)
  have hopen_sub : IsOpen ((omegaCone C) ∩
      (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q)) ⁻¹' Ioi 0) :=
    hcont_g.isOpen_inter_preimage (isOpen_omegaCone C) isOpen_Ioi
  have hne_sub : ((omegaCone C) ∩
      (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q)) ⁻¹' Ioi 0).Nonempty :=
    ⟨u₀, hu₀_om, hu₀_pos⟩
  have hpos_meas : 0 < ((volume : Measure E).toSphere)
      ((omegaCone C) ∩ (fun v : Metric.sphere (0 : E) 1 ↦
        Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q)) ⁻¹' Ioi 0) :=
    hopen_sub.measure_pos (volume : Measure E).toSphere hne_sub
  refine lt_of_lt_of_le hpos_meas ?_
  rw [Measure.restrict_apply' (isOpen_omegaCone C).measurableSet]
  refine measure_mono fun v ⟨hv_om, hv_pos⟩ ↦ ⟨?_, hv_om⟩
  rw [Function.mem_support]
  exact ne_of_gt hv_pos

/-! ### Section 2: Lemma 8 (`\label{L5.1}`) — Variational derivative of weighted covolume -/

/-- **Lemma 8** (`\label{L5.1}`): let $\emptyset \ne \varpi \subset \Omega_{C^\circ}$ be compact,
$K \in \mathcal{K}(C, \varpi)$, and $f : \varpi \to \mathbb{R}$ continuous. Then the Wulff shape
$[\overline{h}_K|_{\varpi} + t f]$ satisfies
$$\lim_{t \to 0} \frac{V_\Theta([\overline{h}_K|_{\varpi} + t f]) - V_\Theta(K)}{t} =
  \int_{\varpi} f(u)\,S_{n-1}^\Theta(K, \mathrm{d}u).$$ -/
theorem hasDerivAt_weightedCovolume_coneWulffShape {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_ne : ϖ.Nonempty) (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {K : Set E} (hK : IsCDetermined C ϖ K)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f ϖ)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    HasDerivAt
      (fun t : ℝ ↦
        weightedCovolume C (coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun K u.1 + t * f u)) Θ)
      (∫ u in {u : omegaDualCone C | u.1 ∈ ϖ}, f u.1 ∂weightedSurfaceAreaMeasure C K Θ) 0 := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isCPseudoCone.isPseudoCone
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  have hC_ne : ∃ p ∈ C, p ≠ 0 := by
    obtain ⟨p, hp⟩ := hint; exact ⟨p, interior_subset hp, fun h0 ↦ by
      obtain ⟨w, hw⟩ := hK.isCPseudoCone.nonempty
      exact hK.isCPseudoCone.zero_notMem (by
        have h1 : (0 : E) ∉ interior (C : Set E) := fun h0_int ↦ by
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
          have hw0 : w ≠ 0 := fun h0w ↦ hK.isCPseudoCone.zero_notMem (h0w ▸ hw)
          have hm : (r / (2 * ‖w‖)) • w ∈ Metric.ball (0 : E) r := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
              div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
            linarith
          exact hsal _ (interior_subset (hball hm))
            (smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0)
            (interior_subset (hball (by simpa [Metric.mem_ball] using hm)))
        exact False.elim (h1 (h0 ▸ hp)))⟩
  set h₀ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ absPseudoSupportFun K u.1
  have hh₀_cont : ContinuousOn h₀ ϖ :=
    (continuousOn_absPseudoSupportFun hK.isCPseudoCone.nonempty hK.isCPseudoCone.subset).comp
      continuous_subtype_val.continuousOn fun _ hu ↦ hϖ_sub hu
  obtain ⟨m, hm_pos, hm_le⟩ :=
    exists_pos_le_absPseudoSupportFun_of_isCDetermined hϖ_cpt hϖ_sub hK
  obtain ⟨u_fmax, _, hmax_f⟩ := hϖ_cpt.exists_isMaxOn hϖ_ne hf_cont.norm
  set M_f : ℝ := ‖f u_fmax‖ + 1
  have hMf_pos : 0 < M_f := by dsimp [M_f]; positivity
  have hf_bound : ∀ u ∈ ϖ, |f u| ≤ M_f := fun u hu ↦
    (hmax_f hu).trans (by dsimp [M_f]; linarith)
  set ε₀ : ℝ := m / (2 * M_f)
  have hε₀_pos : 0 < ε₀ := by positivity
  set h_t : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t u ↦ h₀ u + t * f u
  set K_t : ℝ → Set E := fun t ↦ coneWulffShape C ϖ (h_t t)
  have hK₀_eq : K_t 0 = K := by
    have heq : h_t 0 = h₀ := funext fun u ↦ by simp [h_t]
    rw [show K_t 0 = coneWulffShape C ϖ (h_t 0) from rfl, heq]
    exact coneWulffShape_absPseudoSupportFun_eq hK
  have hht_bounds : ∀ {t : ℝ}, |t| ≤ ε₀ → ∀ u ∈ ϖ,
      (1 / 2 : ℝ) * h₀ u ≤ h_t t u ∧ h_t t u ≤ (3 / 2 : ℝ) * h₀ u := by
    intro t ht u hu
    have hmu : m ≤ h₀ u := hm_le u hu
    have habs : |t * f u| ≤ m / 2 := by
      rw [abs_mul]
      calc |t| * |f u| ≤ ε₀ * M_f :=
            mul_le_mul ht (hf_bound u hu) (abs_nonneg _) hε₀_pos.le
        _ = m / 2 := by dsimp [ε₀]; field_simp [hMf_pos.ne']
    have h1 := abs_le.mp habs
    dsimp [h_t]
    constructor <;> linarith
  have hht_pos : ∀ {t : ℝ}, |t| ≤ ε₀ → ∀ u ∈ ϖ, 0 < h_t t u := fun ht u hu ↦ by
    have h1 := (hht_bounds ht u hu).1
    have hmu := hm_le u hu
    linarith
  have hht_cont : ∀ t : ℝ, ContinuousOn (h_t t) ϖ := fun t ↦
    hh₀_cont.add (continuousOn_const.mul hf_cont)
  have hKt_det : ∀ {t : ℝ}, |t| ≤ ε₀ → IsCDetermined C ϖ (K_t t) := fun {t} ht ↦
    isCDetermined_coneWulffShape hC_ne hϖ_ne hϖ_cpt hϖ_sub (hht_cont t) (hht_pos ht)
  have hKt_pc : ∀ {t : ℝ}, |t| ≤ ε₀ → IsCPseudoCone C (K_t t) := fun {t} ht ↦
    (hKt_det ht).isCPseudoCone
  -- Step 1: Uniform radial ratio and difference bounds for |t| ≤ ε₀
  have hρ_ratio : ∀ {t : ℝ}, |t| ≤ ε₀ → ∀ {v : Metric.sphere (0 : E) 1}, v ∈ omegaCone C →
      (1 / 2 : ℝ) * pseudoRadialFun K v.1 ≤ pseudoRadialFun (K_t t) v.1 ∧
        pseudoRadialFun (K_t t) v.1 ≤ (3 / 2 : ℝ) * pseudoRadialFun K v.1 := by
    intro t ht v hv
    have hρ₀_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1
    have hρt_pos := (exists_smul_eq_pseudoRadialFun (hKt_pc ht).isPseudoCone
      (interior_cone_subset_radialConeDomain (hKt_pc ht) hv)).1
    have hleast₀ := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      hh₀_cont (fun u hu ↦ hm_pos.trans_le (hm_le u hu)) hv
    have hleast_t := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      (hht_cont t) (hht_pos ht) hv
    rw [coneWulffShape_absPseudoSupportFun_eq hK] at hleast₀
    rcases hleast_t with ⟨⟨u_t, hu_t, hu_t_eq⟩, hleast_t_lb⟩
    rcases hleast₀ with ⟨⟨u₀, hu₀, hu₀_eq⟩, hleast₀_lb⟩
    dsimp only at hu_t_eq hu₀_eq
    have hinv_le : (pseudoRadialFun (K_t t) v.1)⁻¹ ≤ 2 * (pseudoRadialFun K v.1)⁻¹ := by
      calc (pseudoRadialFun (K_t t) v.1)⁻¹
          ≤ |⟪v.1, u₀.1⟫| / h_t t u₀ := hleast_t_lb ⟨u₀, hu₀, rfl⟩
        _ ≤ |⟪v.1, u₀.1⟫| / ((1 / 2 : ℝ) * h₀ u₀) := by
            gcongr
            · linarith [hm_pos.trans_le (hm_le u₀ hu₀)]
            · exact (hht_bounds ht u₀ hu₀).1
        _ = 2 * (|⟪v.1, u₀.1⟫| / h₀ u₀) := by ring
        _ = 2 * (pseudoRadialFun K v.1)⁻¹ := by rw [hu₀_eq]
    have hinv_ge : (2 / 3 : ℝ) * (pseudoRadialFun K v.1)⁻¹ ≤ (pseudoRadialFun (K_t t) v.1)⁻¹ := by
      calc (2 / 3 : ℝ) * (pseudoRadialFun K v.1)⁻¹
          ≤ (2 / 3 : ℝ) * (|⟪v.1, u_t.1⟫| / h₀ u_t) := by
            gcongr; exact hleast₀_lb ⟨u_t, hu_t, rfl⟩
        _ = |⟪v.1, u_t.1⟫| / ((3 / 2 : ℝ) * h₀ u_t) := by ring
        _ ≤ |⟪v.1, u_t.1⟫| / h_t t u_t := by
            gcongr
            · exact hht_pos ht u_t hu_t
            · exact (hht_bounds ht u_t hu_t).2
        _ = (pseudoRadialFun (K_t t) v.1)⁻¹ := hu_t_eq
    refine ⟨(inv_le_inv₀ hρt_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hρ₀_pos)).mp ?_,
      (inv_le_inv₀ (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hρ₀_pos) hρt_pos).mp ?_⟩
    · rw [mul_inv, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hinv_le
    · rw [mul_inv, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]; exact hinv_ge
  have hρ_lip : ∀ {t : ℝ}, |t| ≤ ε₀ → ∀ {v : Metric.sphere (0 : E) 1}, v ∈ omegaCone C →
      |pseudoRadialFun (K_t t) v.1 - pseudoRadialFun K v.1| ≤
        (12 * M_f / m) * |t| * pseudoRadialFun K v.1 := by
    intro t ht v hv
    have hρ₀_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1
    have hρt_pos := (exists_smul_eq_pseudoRadialFun (hKt_pc ht).isPseudoCone
      (interior_cone_subset_radialConeDomain (hKt_pc ht) hv)).1
    have hleast₀ := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      hh₀_cont (fun u hu ↦ hm_pos.trans_le (hm_le u hu)) hv
    have hleast_t := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      (hht_cont t) (hht_pos ht) hv
    rw [coneWulffShape_absPseudoSupportFun_eq hK] at hleast₀
    rcases hleast₀ with ⟨⟨u₀, hu₀, hu₀_eq⟩, hleast₀_lb⟩
    rcases hleast_t with ⟨⟨u_t, hu_t, hu_t_eq⟩, hleast_t_lb⟩
    dsimp only at hu₀_eq hu_t_eq
    have hupp : (pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹ ≤
        (8 * M_f / m) * |t| * (pseudoRadialFun K v.1)⁻¹ := by
      have h1 : (pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹ ≤
          |⟪v.1, u₀.1⟫| / h_t t u₀ - |⟪v.1, u₀.1⟫| / h₀ u₀ := by
        linarith [hleast_t_lb ⟨u₀, hu₀, rfl⟩, hu₀_eq]
      have hh₀_u₀ : 0 < h₀ u₀ := hm_pos.trans_le (hm_le u₀ hu₀)
      have hht_u₀ : 0 < h_t t u₀ := hht_pos ht u₀ hu₀
      have hdiff_frac : |⟪v.1, u₀.1⟫| / h_t t u₀ - |⟪v.1, u₀.1⟫| / h₀ u₀ =
          (-t * f u₀ / h_t t u₀) * (|⟪v.1, u₀.1⟫| / h₀ u₀) := by
        rw [div_sub_div _ _ hht_u₀.ne' hh₀_u₀.ne']
        dsimp [h_t]; field_simp [hh₀_u₀.ne', hht_u₀.ne']; ring
      have hquot_le : -t * f u₀ / h_t t u₀ ≤ (8 * M_f / m) * |t| := by
        have hnum : -t * f u₀ ≤ |t| * M_f := by
          calc -t * f u₀ ≤ |-t * f u₀| := le_abs_self _
            _ = |t| * |f u₀| := by rw [abs_mul, abs_neg]
            _ ≤ |t| * M_f := mul_le_mul_of_nonneg_left (hf_bound u₀ hu₀) (abs_nonneg _)
        have hden : (1 / 2 : ℝ) * m ≤ h_t t u₀ :=
          (mul_le_mul_of_nonneg_left (hm_le u₀ hu₀) (by positivity)).trans (hht_bounds ht u₀ hu₀).1
        calc -t * f u₀ / h_t t u₀ ≤ (|t| * M_f) / ((1 / 2 : ℝ) * m) := by gcongr
          _ = (2 * M_f / m) * |t| := by ring
          _ ≤ (8 * M_f / m) * |t| := by gcongr; norm_num
      rw [hdiff_frac, hu₀_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hquot_le (inv_nonneg.mpr hρ₀_pos.le))
    have hlow : (pseudoRadialFun K v.1)⁻¹ - (pseudoRadialFun (K_t t) v.1)⁻¹ ≤
        (8 * M_f / m) * |t| * (pseudoRadialFun K v.1)⁻¹ := by
      have h1 : (pseudoRadialFun K v.1)⁻¹ - (pseudoRadialFun (K_t t) v.1)⁻¹ ≤
          |⟪v.1, u_t.1⟫| / h₀ u_t - |⟪v.1, u_t.1⟫| / h_t t u_t := by
        linarith [hleast₀_lb ⟨u_t, hu_t, rfl⟩, hu_t_eq]
      have hh₀_ut : 0 < h₀ u_t := hm_pos.trans_le (hm_le u_t hu_t)
      have hht_ut : 0 < h_t t u_t := hht_pos ht u_t hu_t
      have hdiff_frac : |⟪v.1, u_t.1⟫| / h₀ u_t - |⟪v.1, u_t.1⟫| / h_t t u_t =
          (t * f u_t / h₀ u_t) * (|⟪v.1, u_t.1⟫| / h_t t u_t) := by
        rw [div_sub_div _ _ hh₀_ut.ne' hht_ut.ne']
        dsimp [h_t]; field_simp [hh₀_ut.ne', hht_ut.ne']; ring
      have hquot_le : t * f u_t / h₀ u_t ≤ (4 * M_f / m) * |t| := by
        have hnum : t * f u_t ≤ |t| * M_f := (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bound u_t hu_t) (abs_nonneg _))
        calc t * f u_t / h₀ u_t ≤ (|t| * M_f) / m := by gcongr; exact hm_le u_t hu_t
          _ ≤ (4 * M_f / m) * |t| := by
              rw [show (4 * M_f / m) * |t| = (|t| * (4 * M_f)) / m by ring]
              gcongr; linarith
      have hinv_ut : |⟪v.1, u_t.1⟫| / h_t t u_t ≤ 2 * (pseudoRadialFun K v.1)⁻¹ := by
        rw [hu_t_eq]
        have h1' := (inv_le_inv₀ hρt_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hρ₀_pos)).mpr
          (hρ_ratio ht hv).1
        rw [mul_inv, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h1'
        exact h1'
      rw [hdiff_frac] at h1
      calc (pseudoRadialFun K v.1)⁻¹ - (pseudoRadialFun (K_t t) v.1)⁻¹
          ≤ (t * f u_t / h₀ u_t) * (|⟪v.1, u_t.1⟫| / h_t t u_t) := h1
        _ ≤ ((4 * M_f / m) * |t|) * (2 * (pseudoRadialFun K v.1)⁻¹) :=
            mul_le_mul hquot_le hinv_ut (by positivity) (by positivity)
        _ = (8 * M_f / m) * |t| * (pseudoRadialFun K v.1)⁻¹ := by ring
    have hinv_abs : |(pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹| ≤
        (8 * M_f / m) * |t| * (pseudoRadialFun K v.1)⁻¹ :=
      abs_le.mpr ⟨by linarith, hupp⟩
    have hprod_id : |pseudoRadialFun (K_t t) v.1 - pseudoRadialFun K v.1| =
        pseudoRadialFun (K_t t) v.1 * pseudoRadialFun K v.1 *
          |(pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹| := by
      have h2 : pseudoRadialFun (K_t t) v.1 - pseudoRadialFun K v.1 =
          -(pseudoRadialFun (K_t t) v.1 * pseudoRadialFun K v.1 *
            ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹)) := by
        field_simp [hρt_pos.ne', hρ₀_pos.ne']; ring
      rw [h2, abs_neg, abs_mul, abs_mul, abs_of_pos hρt_pos, abs_of_pos hρ₀_pos]
    rw [hprod_id]
    calc pseudoRadialFun (K_t t) v.1 * pseudoRadialFun K v.1 *
          |(pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹|
        ≤ ((3 / 2 : ℝ) * pseudoRadialFun K v.1) * pseudoRadialFun K v.1 *
            ((8 * M_f / m) * |t| * (pseudoRadialFun K v.1)⁻¹) := by
          gcongr
          exact (hρ_ratio ht hv).2
      _ = (12 * M_f / m) * |t| *
            (pseudoRadialFun K v.1 * (pseudoRadialFun K v.1 * (pseudoRadialFun K v.1)⁻¹)) := by ring
      _ = (12 * M_f / m) * |t| * pseudoRadialFun K v.1 := by
          rw [mul_inv_cancel₀ hρ₀_pos.ne', mul_one]
  -- Step 2: Pointwise derivative at t = 0 for regular radial directions
  have hpt_deriv : ∀ v ∈ omegaCone C \ singularRadialDirs K,
      HasDerivAt (fun t : ℝ ↦ Θ v.1 * pseudoRadialFun (K_t t) v.1 ^ ((Module.finrank ℝ E : ℝ) - q))
        (((Module.finrank ℝ E : ℝ) - q) * Θ v.1 *
          pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q - 1) *
            (f (radialGaussMapPC K v) / |⟪v.1, (radialGaussMapPC K v).1⟫|)) 0 := by
    intro v ⟨hv_om, hv_nsing⟩
    set u₀ : Metric.sphere (0 : E) 1 := radialGaussMapPC K v
    have hu₀_ϖ : u₀ ∈ ϖ :=
      radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv_om hv_nsing
    have hρ₀_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv_om)).1
    have hinner₀_pos : 0 < |⟪v.1, u₀.1⟫| := abs_inner_radialGaussMapPC_pos hK.isCPseudoCone hv_om
    have hh₀_u₀_eq : h₀ u₀ = pseudoRadialFun K v.1 * |⟪v.1, u₀.1⟫| :=
      absPseudoSupportFun_radialGaussMapPC_eq hK.isCPseudoCone hv_om
    have hh₀_u₀_pos : 0 < h₀ u₀ := hm_pos.trans_le (hm_le u₀ hu₀_ϖ)
    have hleast₀ := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      hh₀_cont (fun u hu ↦ hm_pos.trans_le (hm_le u hu)) hv_om
    rw [coneWulffShape_absPseudoSupportFun_eq hK] at hleast₀
    -- Unique minimizer on ϖ is u₀
    have huniq_min : ∀ u ∈ ϖ, |⟪v.1, u.1⟫| / h₀ u = (pseudoRadialFun K v.1)⁻¹ → u = u₀ := by
      intro u hu heq
      have hhu_pos : 0 < h₀ u := hm_pos.trans_le (hm_le u hu)
      have hnor_u : IsPseudoOuterNormal K (pseudoRadialFun K v.1 • v.1) u.1 :=
        (inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal hK.isCPseudoCone hv_om
          (subset_closure (hϖ_sub hu)) hhu_pos).mp heq.symm
      have hnor₀ : IsPseudoOuterNormal K (pseudoRadialFun K v.1 • v.1) u₀.1 :=
        isPseudoOuterNormal_radialGaussMapPC hK.isCPseudoCone hv_om
      have h_eq1 : u = sphericalImageMap K (pseudoRadialMap K v) :=
        eq_sphericalImageMap_of_isPseudoOuterNormal
          ⟨(exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
            (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv_om)).2.2, hv_nsing⟩ hnor_u
      have h_eq2 : u₀ = sphericalImageMap K (pseudoRadialMap K v) :=
        eq_sphericalImageMap_of_isPseudoOuterNormal
          ⟨(exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
            (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv_om)).2.2, hv_nsing⟩ hnor₀
      exact h_eq1.trans h_eq2.symm
    -- Choose a minimizer u_t ∈ ϖ for each |t| ≤ ε₀ (and u₀ at t = 0)
    have hex_ut : ∀ t : ℝ, ∃ u_t ∈ ϖ,
        |t| ≤ ε₀ → (pseudoRadialFun (K_t t) v.1)⁻¹ = |⟪v.1, u_t.1⟫| / h_t t u_t := by
      intro t
      by_cases ht : |t| ≤ ε₀
      · obtain ⟨⟨u_t, hu_t, hu_t_eq⟩, _⟩ := isLeast_inv_pseudoRadialFun_coneWulffShape
          hϖ_ne hϖ_cpt hϖ_sub (hht_cont t) (hht_pos ht) hv_om
        exact ⟨u_t, hu_t, fun _ ↦ hu_t_eq.symm⟩
      · exact ⟨u₀, hu₀_ϖ, fun h ↦ absurd h ht⟩
    choose u_t hu_t_ϖ hu_t_eq using hex_ut
    -- Prove Tendsto u_t (𝓝 0) (𝓝 u₀) via sequence characterization
    have hut_lim : Tendsto u_t (nhds 0) (nhds u₀) := by
      rw [tendsto_iff_seq_tendsto]
      intro tseq htseq
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
      obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
      obtain ⟨u_star, hu_star_ϖ, ψ, hψ_mono, hu_star_lim⟩ :=
        hϖ_cpt.tendsto_subseq (fun k ↦ hu_t_ϖ (tseq (φ k)))
      have hdist_ge : δ ≤ dist u_star u₀ :=
        ge_of_tendsto (hu_star_lim.dist tendsto_const_nhds)
          (Eventually.of_forall fun k ↦ hφ_ge (ψ k))
      have ht_sub : Tendsto (fun k ↦ tseq (φ (ψ k))) atTop (nhds 0) :=
        htseq.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp ht_sub) ε₀ hε₀_pos)
      have hcont_num : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫|) :=
        (continuous_const.inner continuous_subtype_val).abs
      have hlim_lhs : Tendsto (fun k ↦ |⟪v.1, (u_t (tseq (φ (ψ k)))).1⟫| /
          h_t (tseq (φ (ψ k))) (u_t (tseq (φ (ψ k))))) atTop
          (nhds (|⟪v.1, u_star.1⟫| / h₀ u_star)) := by
        refine (hcont_num.continuousAt.tendsto.comp hu_star_lim).div ?_
          (hm_pos.trans_le (hm_le u_star hu_star_ϖ)).ne'
        have h1 : Tendsto (fun k ↦ h₀ (u_t (tseq (φ (ψ k))))) atTop (nhds (h₀ u_star)) :=
          (hh₀_cont.continuousWithinAt hu_star_ϖ).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_star_lim
              (Eventually.of_forall fun k ↦ hu_t_ϖ _))
        have h2 : Tendsto (fun k ↦ f (u_t (tseq (φ (ψ k))))) atTop (nhds (f u_star)) :=
          (hf_cont.continuousWithinAt hu_star_ϖ).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_star_lim
              (Eventually.of_forall fun k ↦ hu_t_ϖ _))
        simpa [h_t] using h1.add (ht_sub.mul h2)
      have hlim_rhs : Tendsto (fun k ↦ |⟪v.1, u₀.1⟫| / h_t (tseq (φ (ψ k))) u₀) atTop
          (nhds (|⟪v.1, u₀.1⟫| / h₀ u₀)) := by
        refine tendsto_const_nhds.div ?_ hh₀_u₀_pos.ne'
        simpa [h_t] using tendsto_const_nhds.add (ht_sub.mul tendsto_const_nhds)
      have hle_star : |⟪v.1, u_star.1⟫| / h₀ u_star ≤ |⟪v.1, u₀.1⟫| / h₀ u₀ := by
        refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)
        dsimp only
        have htk : |tseq (φ (ψ k))| ≤ ε₀ := by
          simpa [Real.dist_eq] using (hN₀ k hk).le
        have hleast_tk := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
          (hht_cont _) (hht_pos htk) hv_om
        rw [← hu_t_eq _ htk]
        exact hleast_tk.2 ⟨u₀, hu₀_ϖ, rfl⟩
      have hge_star : (pseudoRadialFun K v.1)⁻¹ ≤ |⟪v.1, u_star.1⟫| / h₀ u_star :=
        hleast₀.2 ⟨u_star, hu_star_ϖ, rfl⟩
      have hu₀_val : |⟪v.1, u₀.1⟫| / h₀ u₀ = (pseudoRadialFun K v.1)⁻¹ :=
        ((inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal hK.isCPseudoCone hv_om
          (subset_closure (hϖ_sub hu₀_ϖ)) hh₀_u₀_pos).mpr
          (isPseudoOuterNormal_radialGaussMapPC hK.isCPseudoCone hv_om)).symm
      have heq_star : u_star = u₀ :=
        huniq_min u_star hu_star_ϖ (le_antisymm (hle_star.trans_eq hu₀_val) hge_star)
      rw [heq_star, dist_self] at hdist_ge
      linarith
    -- Differentiate t ↦ (pseudoRadialFun (K_t t) v.1)⁻¹ at t = 0 via two-sided slope sandwich
    set L₀ : ℝ := -f u₀ * |⟪v.1, u₀.1⟫| / h₀ u₀ ^ 2
    have hderiv_inv :
        HasDerivAt (fun t : ℝ ↦ (pseudoRadialFun (K_t t) v.1)⁻¹) L₀ 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add, hK₀_eq, smul_eq_mul]
      set up_sl : ℝ → ℝ := fun t ↦ -f u₀ * |⟪v.1, u₀.1⟫| / (h₀ u₀ * h_t t u₀)
      set lo_sl : ℝ → ℝ := fun t ↦
        -f (u_t t) * |⟪v.1, (u_t t).1⟫| / (h₀ (u_t t) * h_t t (u_t t))
      have hup_lim : Tendsto up_sl (nhdsWithin 0 {0}ᶜ) (nhds L₀) := by
        have h1 : Tendsto (fun t : ℝ ↦ h_t t u₀) (nhds (0 : ℝ)) (nhds (h₀ u₀)) := by
          simpa [h_t] using tendsto_const_nhds.add
            ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (nhds 0) (nhds 0)).mul tendsto_const_nhds)
        have hlim0 : Tendsto up_sl (nhds 0) (nhds L₀) := by
          dsimp [up_sl, L₀]
          rw [sq]
          exact tendsto_const_nhds.div
            (tendsto_const_nhds.mul h1) (mul_ne_zero hh₀_u₀_pos.ne' hh₀_u₀_pos.ne')
        exact hlim0.mono_left nhdsWithin_le_nhds
      have hlo_lim : Tendsto lo_sl (nhdsWithin 0 {0}ᶜ) (nhds L₀) := by
        have hf_lim : Tendsto (fun t ↦ f (u_t t)) (nhds 0) (nhds (f u₀)) :=
          (hf_cont.continuousWithinAt hu₀_ϖ).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut_lim
              (Eventually.of_forall hu_t_ϖ))
        have hh₀_lim : Tendsto (fun t ↦ h₀ (u_t t)) (nhds 0) (nhds (h₀ u₀)) :=
          (hh₀_cont.continuousWithinAt hu₀_ϖ).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut_lim
              (Eventually.of_forall hu_t_ϖ))
        have hht_lim : Tendsto (fun t ↦ h_t t (u_t t)) (nhds 0) (nhds (h₀ u₀)) := by
          simpa [h_t] using hh₀_lim.add (tendsto_id.mul hf_lim)
        have hnum_lim : Tendsto (fun t ↦ -f (u_t t) * |⟪v.1, (u_t t).1⟫|) (nhds 0)
            (nhds (-f u₀ * |⟪v.1, u₀.1⟫|)) :=
          hf_lim.neg.mul
            (((continuous_const.inner continuous_subtype_val).abs.continuousAt.tendsto).comp
              hut_lim)
        have hlim0 : Tendsto lo_sl (nhds 0) (nhds L₀) := by
          dsimp [lo_sl, L₀]
          rw [sq]
          exact hnum_lim.div (hh₀_lim.mul hht_lim) (mul_ne_zero hh₀_u₀_pos.ne' hh₀_u₀_pos.ne')
        exact hlim0.mono_left nhdsWithin_le_nhds
      have hev_sand : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
          min (lo_sl t) (up_sl t) ≤
            t⁻¹ * ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹) ∧
          t⁻¹ * ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹) ≤
            max (lo_sl t) (up_sl t) := by
        have hball : Metric.ball (0 : ℝ) ε₀ ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hε₀_pos
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht_ball ht0
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
        have ht : |t| ≤ ε₀ := ht_ball.le
        have hleast_t := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
          (hht_cont t) (hht_pos ht) hv_om
        have hu₀_val : (pseudoRadialFun K v.1)⁻¹ = |⟪v.1, u₀.1⟫| / h₀ u₀ :=
          (inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal hK.isCPseudoCone hv_om
            (subset_closure (hϖ_sub hu₀_ϖ)) hh₀_u₀_pos).mpr
            (isPseudoOuterNormal_radialGaussMapPC hK.isCPseudoCone hv_om)
        have hht_u₀_pos : 0 < h_t t u₀ := hht_pos ht u₀ hu₀_ϖ
        have hh₀_ut_pos : 0 < h₀ (u_t t) := hm_pos.trans_le (hm_le _ (hu_t_ϖ t))
        have hht_ut_pos : 0 < h_t t (u_t t) := hht_pos ht _ (hu_t_ϖ t)
        have h_upp_diff : (pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹ ≤
            t * up_sl t := by
          have h1 : (pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹ ≤
              |⟪v.1, u₀.1⟫| / h_t t u₀ - |⟪v.1, u₀.1⟫| / h₀ u₀ := by
            linarith [hleast_t.2 ⟨u₀, hu₀_ϖ, rfl⟩, hu₀_val]
          have h2 : |⟪v.1, u₀.1⟫| / h_t t u₀ - |⟪v.1, u₀.1⟫| / h₀ u₀ = t * up_sl t := by
            dsimp [up_sl]
            have hne1 : h_t t u₀ ≠ 0 := hht_u₀_pos.ne'
            have hne2 : h₀ u₀ ≠ 0 := hh₀_u₀_pos.ne'
            field_simp [hne1, hne2]
            dsimp [h_t]; ring
          linarith
        have h_low_diff : t * lo_sl t ≤
            (pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹ := by
          have h1 : |⟪v.1, (u_t t).1⟫| / h_t t (u_t t) - |⟪v.1, (u_t t).1⟫| / h₀ (u_t t) ≤
              (pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹ := by
            linarith [hleast₀.2 ⟨u_t t, hu_t_ϖ t, rfl⟩, hu_t_eq t ht]
          have h2 : |⟪v.1, (u_t t).1⟫| / h_t t (u_t t) - |⟪v.1, (u_t t).1⟫| / h₀ (u_t t) =
              t * lo_sl t := by
            dsimp [lo_sl]
            have hne1 : h_t t (u_t t) ≠ 0 := hht_ut_pos.ne'
            have hne2 : h₀ (u_t t) ≠ 0 := hh₀_ut_pos.ne'
            field_simp [hne1, hne2]
            dsimp [h_t]; ring
          linarith
        rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp ht0) with hneg | hpos
        · have h1 : t⁻¹ * (t * up_sl t) ≤
              t⁻¹ * ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹) :=
            mul_le_mul_of_nonpos_left h_upp_diff (inv_nonpos.mpr hneg.le)
          have h2 : t⁻¹ * ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹) ≤
              t⁻¹ * (t * lo_sl t) :=
            mul_le_mul_of_nonpos_left h_low_diff (inv_nonpos.mpr hneg.le)
          rw [inv_mul_cancel_left₀ hneg.ne] at h1 h2
          exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
        · have h1 : t⁻¹ * (t * lo_sl t) ≤
              t⁻¹ * ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹) :=
            mul_le_mul_of_nonneg_left h_low_diff (inv_nonneg.mpr hpos.le)
          have h2 : t⁻¹ * ((pseudoRadialFun (K_t t) v.1)⁻¹ - (pseudoRadialFun K v.1)⁻¹) ≤
              t⁻¹ * (t * up_sl t) :=
            mul_le_mul_of_nonneg_left h_upp_diff (inv_nonneg.mpr hpos.le)
          rw [inv_mul_cancel_left₀ hpos.ne'] at h1 h2
          exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [min_self] using hlo_lim.min hup_lim)
        (by simpa only [max_self] using hlo_lim.max hup_lim)
        (hev_sand.mono fun _ h ↦ h.1) (hev_sand.mono fun _ h ↦ h.2)
    have hderiv_ρ : HasDerivAt (fun t : ℝ ↦ pseudoRadialFun (K_t t) v.1)
        (f u₀ / |⟪v.1, u₀.1⟫|) 0 := by
      have hne0 : (pseudoRadialFun (K_t 0) v.1)⁻¹ ≠ 0 := by
        rw [hK₀_eq]; exact inv_ne_zero hρ₀_pos.ne'
      have hinv := hderiv_inv.inv hne0
      have hinv' : HasDerivAt (fun t : ℝ ↦ pseudoRadialFun (K_t t) v.1)
          (-L₀ / ((pseudoRadialFun (K_t 0) v.1)⁻¹) ^ 2) 0 :=
        hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (inv_inv _).symm)
      convert hinv' using 1
      rw [hK₀_eq]
      dsimp [L₀]
      rw [hh₀_u₀_eq]
      field_simp [hρ₀_pos.ne', hinner₀_pos.ne']
    have hpow0 := Real.hasDerivAt_rpow_const (x := pseudoRadialFun (K_t 0) v.1)
      (Or.inl (by rw [hK₀_eq]; exact hρ₀_pos.ne')) (p := (Module.finrank ℝ E : ℝ) - q)
    have hderiv_pow := hpow0.comp (0 : ℝ) hderiv_ρ
    convert hderiv_pow.const_mul (Θ v.1) using 1
    · rfl
    · rw [hK₀_eq]; ring
  -- Step 3: Differentiate the radial integral under the integral sign via Dominated Convergence
  set p : ℝ := (Module.finrank ℝ E : ℝ) - q
  set C_p : ℝ := max ((3 / 2 : ℝ) ^ (p - 1)) ((1 / 2 : ℝ) ^ (p - 1))
  set C_dom : ℝ := p * C_p * (12 * M_f / m)
  have hCdom_nonneg : 0 ≤ C_dom := by dsimp [C_dom, C_p]; positivity
  have hint_deriv : HasDerivAt
      (fun t : ℝ ↦
        ∫ v in omegaCone C, Θ v.1 * pseudoRadialFun (K_t t) v.1 ^ p
          ∂(volume : Measure E).toSphere)
      (∫ v in omegaCone C,
        p * Θ v.1 * pseudoRadialFun K v.1 ^ (p - 1) *
          (f (radialGaussMapPC K v) / |⟪v.1, (radialGaussMapPC K v).1⟫|)
        ∂(volume : Measure E).toSphere) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_seq_tendsto]
    intro tseq htseq
    simp only [zero_add, hK₀_eq, smul_eq_mul]
    have htseq_lim : Tendsto tseq atTop (nhds 0) :=
      tendsto_nhdsWithin_iff.mp htseq |>.1
    have htseq_ne : ∀ᶠ k in atTop, tseq k ≠ 0 :=
      tendsto_nhdsWithin_iff.mp htseq |>.2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp htseq_lim) ε₀ hε₀_pos)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp htseq_ne
    set N : ℕ := max N₁ N₂
    let g_seq : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun k v ↦
      if k < N then 0 else
        (tseq k)⁻¹ * (Θ v.1 * pseudoRadialFun (K_t (tseq k)) v.1 ^ p -
          Θ v.1 * pseudoRadialFun K v.1 ^ p)
    have hslope_eq : ∀ᶠ k in atTop,
        (tseq k)⁻¹ *
          ((∫ v in omegaCone C, Θ v.1 * pseudoRadialFun (K_t (tseq k)) v.1 ^ p
              ∂(volume : Measure E).toSphere) -
            (∫ v in omegaCone C, Θ v.1 * pseudoRadialFun K v.1 ^ p
              ∂(volume : Measure E).toSphere)) =
        ∫ v in omegaCone C, g_seq k v ∂(volume : Measure E).toSphere := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have htk : |tseq k| ≤ ε₀ := by
        simpa [Real.dist_eq] using (hN₁ k ((le_max_left _ _).trans hk)).le
      have hint_k := integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub (hKt_det htk) hΘ
      have hint_0 := integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hK hΘ
      rw [← integral_sub hint_k hint_0, ← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v _ ↦ ?_
      simp [g_seq, not_lt.mpr hk, p]
    refine (Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_)
    have hdom_int : Integrable
        (fun v : Metric.sphere (0 : E) 1 ↦ C_dom * (Θ v.1 * pseudoRadialFun K v.1 ^ p))
        ((volume : Measure E).toSphere.restrict (omegaCone C)) :=
      (integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hK hΘ).const_mul C_dom
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hdom_int
      (fun k ↦ ?_) ?_
    · by_cases hk : k < N
      · have : g_seq k = fun _ ↦ 0 := funext fun v ↦ by simp [g_seq, hk]
        rw [this]; exact aestronglyMeasurable_const
      · push Not at hk
        have htk : |tseq k| ≤ ε₀ := by
          simpa [Real.dist_eq] using (hN₁ k ((le_max_left _ _).trans hk)).le
        have hint_k :=
          integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub (hKt_det htk) hΘ
        have hint_0 := integrableOn_weightedRadial_omegaCone hsal hint hϖ_cpt hϖ_sub hK hΘ
        have heq : g_seq k = fun v ↦ (tseq k)⁻¹ *
            (Θ v.1 * pseudoRadialFun (K_t (tseq k)) v.1 ^ p -
              Θ v.1 * pseudoRadialFun K v.1 ^ p) :=
          funext fun v ↦ by simp [g_seq, not_lt.mpr hk]
        rw [heq]
        exact ((hint_k.sub hint_0).const_mul (tseq k)⁻¹).aestronglyMeasurable
    · rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
      refine Eventually.of_forall fun v hv ↦ ?_
      have hρ₀_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
        (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1
      have hΘv_nn : 0 ≤ Θ v.1 := hΘ.nonneg ⟨interior_subset hv, ne_zero_of_sphere v⟩
      by_cases hk : k < N
      · simp only [g_seq, hk, ↓reduceIte, norm_zero]
        exact mul_nonneg hCdom_nonneg (mul_nonneg hΘv_nn (Real.rpow_nonneg hρ₀_pos.le _))
      · push Not at hk
        have htk_le : |tseq k| ≤ ε₀ := by
          simpa [Real.dist_eq] using (hN₁ k ((le_max_left _ _).trans hk)).le
        have htk_ne : tseq k ≠ 0 := hN₂ k ((le_max_right _ _).trans hk)
        simp only [g_seq, not_lt.mpr hk, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv]
        rw [← mul_sub, abs_mul, abs_of_nonneg hΘv_nn]
        obtain ⟨hlo_r, hhi_r⟩ := hρ_ratio htk_le hv
        have hrpow_bd := abs_rpow_sub_rpow_le hnq_pos hρ₀_pos hlo_r hhi_r
        have hlip_bd := hρ_lip htk_le hv
        have hp_split : pseudoRadialFun K v.1 ^ p =
            pseudoRadialFun K v.1 ^ (p - 1) * pseudoRadialFun K v.1 := by
          rw [mul_comm, ← Real.rpow_one_add' hρ₀_pos.le (by dsimp [p]; linarith)]
          congr 1; ring
        calc |tseq k|⁻¹ * (Θ v.1 * |pseudoRadialFun (K_t (tseq k)) v.1 ^ p -
              pseudoRadialFun K v.1 ^ p|)
            ≤ |tseq k|⁻¹ * (Θ v.1 * (p * C_p * pseudoRadialFun K v.1 ^ (p - 1) *
                |pseudoRadialFun (K_t (tseq k)) v.1 - pseudoRadialFun K v.1|)) := by
              gcongr
          _ ≤ |tseq k|⁻¹ * (Θ v.1 * (p * C_p * pseudoRadialFun K v.1 ^ (p - 1) *
                ((12 * M_f / m) * |tseq k| * pseudoRadialFun K v.1))) := by
              gcongr
          _ = (|tseq k|⁻¹ * |tseq k|) *
                (C_dom * (Θ v.1 * (pseudoRadialFun K v.1 ^ (p - 1) * pseudoRadialFun K v.1))) := by
              dsimp [C_dom]; ring
          _ = C_dom * (Θ v.1 * pseudoRadialFun K v.1 ^ p) := by
              rw [inv_mul_cancel₀ (abs_ne_zero.mpr htk_ne), one_mul, hp_split]
    · rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone)]
        with v hv_nsing hv_om
      have hslope_pt := (hasDerivAt_iff_tendsto_slope_zero.mp
        (hpt_deriv v ⟨hv_om, hv_nsing⟩)).comp htseq
      simp only [Function.comp_def, hK₀_eq, smul_eq_mul] at hslope_pt
      refine hslope_pt.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      simp [g_seq, not_lt.mpr hk]
  -- Step 4: Multiply by (n - q)⁻¹ and identify the right-hand side with ∫_ϖ f dS_{n-1}^Θ
  have hev_cov :
      (fun t : ℝ ↦ weightedCovolume C (K_t t) Θ) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ ↦ ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
          ∫ v in omegaCone C, Θ v.1 * pseudoRadialFun (K_t t) v.1 ^ p
            ∂(volume : Measure E).toSphere) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact weightedCovolume_eq_div_integral_omegaCone hsal hint hϖ_cpt hϖ_sub (hKt_det ht.le) hΘ
  have hcov_deriv := (hint_deriv.const_mul (((Module.finrank ℝ E : ℝ) - q)⁻¹)).congr_of_eventuallyEq
    hev_cov
  convert hcov_deriv using 1
  set ϖ_om : Set (omegaDualCone C) := {u : omegaDualCone C | u.1 ∈ ϖ}
  have hϖ_meas : MeasurableSet ϖ_om :=
    hϖ_cpt.isClosed.measurableSet.preimage continuous_subtype_val.measurable
  let f_ext : Metric.sphere (0 : E) 1 → ℝ :=
    Function.extend Subtype.val (ϖ.domRestrict f) 0
  have hf_ext_meas : Measurable f_ext :=
    (MeasurableEmbedding.subtype_coe hϖ_cpt.isClosed.measurableSet).measurable_extend
      hf_cont.domRestrict.measurable measurable_const
  have hf_eq_ext : ∀ u ∈ ϖ_om, f u.1 = f_ext u.1 := fun u hu ↦ by
    change f u.1 = Function.extend Subtype.val (ϖ.domRestrict f) 0 (Subtype.val (⟨u.1, hu⟩ : ϖ))
    rw [Subtype.val_injective.extend_apply]
    rfl
  rw [setIntegral_congr_fun hϖ_meas hf_eq_ext]
  change ∫ u in ϖ_om, (f_ext ∘ Subtype.val) u ∂weightedSurfaceAreaMeasure C K Θ = _
  rw [integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone hsal hint hK.isCPseudoCone
      (fun _ hy ↦ hΘ.nonneg hy) hΘ.continuousOn hϖ_meas
      (hf_ext_meas.comp continuous_subtype_val.measurable),
    ← integral_const_mul]
  have hae_dom :
      (omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C ϖ_om)
        =ᵐ[(volume : Measure E).toSphere] omegaCone C := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 h.1.1)) measure_empty,
      measure_mono_null (fun v hv ↦ ?_) (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone)⟩
    by_contra hv_reg
    have hα_mem := radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv.1 hv_reg
    refine hv.2 ⟨hv.1, ?_⟩
    simp only [mem_preimage, coeDualSet_def, mem_image, ϖ_om, Set.mem_ofPred_eq]
    exact ⟨⟨radialGaussMapPC K v, hϖ_sub hα_mem⟩, hα_mem, rfl⟩
  rw [setIntegral_congr_set hae_dom]
  refine setIntegral_congr_ae (isOpen_omegaCone C).measurableSet
    (Filter.Eventually.mono
      (compl_mem_ae_iff.mpr (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone))
      fun v hv_nsing hv ↦ ?_)
  classical
  have hv0 : v.1 ≠ 0 := ne_zero_of_sphere v
  have hρ₀_pos := (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
    (interior_cone_subset_radialConeDomain hK.isCPseudoCone hv)).1
  have hinner₀_pos : 0 < |⟪v.1, (radialGaussMapPC K v).1⟫| :=
    abs_inner_radialGaussMapPC_pos hK.isCPseudoCone hv
  have hα_mem := radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv hv_nsing
  have hf_v : (if hv_d : radialGaussMapPC K v ∈ omegaDualCone C then
      (f_ext ∘ Subtype.val) ⟨radialGaussMapPC K v, hv_d⟩ else 0) =
      f (radialGaussMapPC K v) := by
    rw [dite_eq_left (hϖ_sub hα_mem)]
    change Function.extend Subtype.val (ϖ.domRestrict f) 0
      (Subtype.val (⟨radialGaussMapPC K v, hα_mem⟩ : ϖ)) = f (radialGaussMapPC K v)
    rw [Subtype.val_injective.extend_apply]
    rfl
  rw [hf_v, pseudoRadialMap_def, hΘ.smul_pos ⟨interior_subset hv, hv0⟩ hρ₀_pos]
  have hpow1 : pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) =
      pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [hpow1]
  have hpow_split : pseudoRadialFun K v.1 ^ (p - 1) =
      pseudoRadialFun K v.1 ^ (-q) * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [← Real.rpow_add hρ₀_pos]
    congr 1; dsimp [p]; ring
  rw [hpow_split]
  have hnq_ne : ((Module.finrank ℝ E : ℝ) - q) ≠ 0 := hnq_pos.ne'
  dsimp [p]
  field_simp [hnq_ne, hinner₀_pos.ne']

end Variational

end Papers.arxiv_2407_05095
