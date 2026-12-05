module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.CentroidDefs

import PaperLib.Geometry.Convex.RadialArea
import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Grünbaum's Existence Theorem and Lower-Dimensional Barycentric Sections

This module proves Grünbaum's existence theorem for barycentric hyperplane sections of compact
convex bodies, its consequences for Loewner's section count and minimum (`1 ≤ loewnerMin n`), and
the infinite-family theorem for $k$-dimensional sections with $1 \le k \le n - 2$, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2404_15188.exists_unitSphere_hyperplaneSection_centroid_eq_zero`
- `Papers.arxiv_2404_15188.exists_hyperplane_through_point_sectionCentroid_eq`
- `Papers.arxiv_2404_15188.exists_hyperplane_sectionCentroid_eq`
- `Papers.arxiv_2404_15188.one_le_loewnerSectionCount`
- `Papers.arxiv_2404_15188.one_le_loewnerMin`
- `Papers.arxiv_2404_15188.infinite_kDimSections_sectionCentroid_eq_barycenter`

## Source correspondence

- Section 1 (`main.tex` lines 102–103): Grünbaum's theorem that every interior point of a convex
  body is the centroid of at least one hyperplane section, and $\mu(n) \ge 1$
  (`exists_hyperplane_through_point_sectionCentroid_eq`, `exists_hyperplane_sectionCentroid_eq`,
  `one_le_loewnerSectionCount`, `one_le_loewnerMin`).
- Remark 2 (`main.tex` lines 364–368): infinitely many $k$-dimensional sections with centroid at
  $c(K)$ for $1 \le k \le n - 2$ (`infinite_kDimSections_sectionCentroid_eq_barycenter`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_15188

open MeasureTheory Metric Set Filter Module PaperLib
open scoped Pointwise RealInnerProductSpace Topology ENNReal

section GrunbaumExistence

/-- In dimension $\dim_{\mathbb{R}} E \ge 2$, every great-sphere equator
$\{u \in S(E) \mid \langle u, \xi \rangle = 0\}$ has spherical measure zero. -/
private lemma toSphere_equator_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E) (ξ : sphere (0 : E) 1) :
    (volume : Measure E).toSphere {u : sphere (0 : E) 1 | ⟪u.1, ξ.1⟫ = 0} = 0 := by
  set n := Module.finrank ℝ E
  set W : Submodule ℝ E := (ℝ ∙ (ξ : E))ᗮ
  have hdimW : Module.finrank ℝ W = n - 1 := finrank_orthogonal_unitSphere ξ
  have hposW : 0 < Module.finrank ℝ W := by omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hposW
  let eWLp := TauCeti.orthogonalLineIsometry (ξ : E) (norm_eq_of_mem_sphere ξ)
  have hmap_sph : (volume : Measure (WithLp 2 (W × ℝ))).toSphere.map eWLp.unitSphereEquiv =
      (volume : Measure E).toSphere := by
    rw [show (eWLp.unitSphereEquiv : _ → _) = Subtype.map eWLp (fun x hx ↦ by simpa using hx) from
      funext fun _ ↦ Subtype.ext (by simp), eWLp.map_toSphere _, eWLp.measurePreserving.map_eq]
  have hmeas_eq : MeasurableSet {u : sphere (0 : E) 1 | ⟪u.1, ξ.1⟫ = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [← hmap_sph, Measure.map_apply eWLp.isometry_unitSphereEquiv.continuous.measurable hmeas_eq]
  set S₀ := eWLp.unitSphereEquiv ⁻¹' {u : sphere (0 : E) 1 | ⟪u.1, ξ.1⟫ = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    hmeas_eq.preimage eWLp.isometry_unitSphereEquiv.continuous.measurable
  rw [← MeasureTheory.lintegral_indicator_one hS₀_meas,
    MeasureTheory.lintegral_toSphere_withLp_prod (E' := W) (measurable_one.indicator hS₀_meas)]
  have hae0 : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo (-Real.pi / 2) (Real.pi / 2)),
      ENNReal.ofReal (Real.cos s ^ (Module.finrank ℝ W - 1)) *
        (∫⁻ η : sphere (0 : W) 1,
          S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (MeasureTheory.sphereSliceProd η s)
            ∂(volume : Measure W).toSphere) = 0 := by
    have hne0 : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo (-Real.pi / 2) (Real.pi / 2)),
        s ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hcomp : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]
        exact measure_singleton 0
      filter_upwards [hcomp] with s hs _
      simpa using hs
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne0] with s hs hs0
    have hsin_ne : Real.sin s ≠ 0 := fun hsin ↦ by
      rcases lt_or_gt_of_ne hs0 with hlt | hgt
      · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hs.1, Real.pi_pos])]
      · linarith [Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hs.2, Real.pi_pos])]
    have hind0 : ∀ η : sphere (0 : W) 1,
        S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (MeasureTheory.sphereSliceProd η s) = 0 := fun η ↦ by
      refine indicator_of_notMem (f := fun _ ↦ (1 : ℝ≥0∞)) fun hmem ↦ hsin_ne ?_
      have hin : ⟪(eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd η s) : E), (ξ : E)⟫ = 0 :=
        hmem
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply] at hin
      change ⟪eWLp (WithLp.toLp 2 (Real.cos s • (η : W), Real.sin s)), (ξ : E)⟫ = 0 at hin
      rw [TauCeti.orthogonalLineIsometry_apply, real_inner_comm,
        TauCeti.inner_add_smul (ξ : E) (norm_eq_of_mem_sphere ξ)
          (Real.cos s • (η : W)) (Real.sin s)] at hin
      exact hin
    simp [hind0]
  exact lintegral_eq_zero_iff
    (((Real.continuous_cos.pow _).measurable.ennreal_ofReal).mul
      (((measurable_one.indicator hS₀_meas).comp
        MeasureTheory.measurable_sphereSliceProd).lintegral_prod_left')) |>.mpr hae0

/-- Continuity of the hemisphere integral $\xi \mapsto \int_{\langle u, \xi \rangle \ge 0} g(u)$
for a continuous function $g$ on $S(E)$ when $\dim_{\mathbb{R}} E \ge 2$. -/
private lemma continuous_halfSphere_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E) {g : sphere (0 : E) 1 → ℝ} (hg_cont : Continuous g)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hg_bd : ∀ u : sphere (0 : E) 1, |g u| ≤ M₀) :
    Continuous (fun ξ : sphere (0 : E) 1 ↦
      ∫ u : sphere (0 : E) 1,
        (if 0 ≤ ⟪u.1, ξ.1⟫ then g u else 0) ∂(volume : Measure E).toSphere) := by
  have hV_meas : ∀ ξ : sphere (0 : E) 1,
      AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ if 0 ≤ ⟪u.1, ξ.1⟫ then g u else 0)
        (volume : Measure E).toSphere := fun ξ ↦ by
    have hm : MeasurableSet ((fun u : sphere (0 : E) 1 ↦ ⟪u.1, ξ.1⟫) ⁻¹' Ici 0) :=
      isClosed_Ici.measurableSet.preimage (continuous_subtype_val.inner continuous_const).measurable
    refine (hg_cont.aestronglyMeasurable.indicator hm).congr (ae_of_all _ fun u ↦ ?_)
    by_cases h0 : 0 ≤ ⟪u.1, ξ.1⟫ <;> simp [Set.indicator, h0]
  refine continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₀)
    (Filter.Eventually.of_forall hV_meas)
    (Filter.Eventually.of_forall fun ξ ↦ ae_of_all _ fun u ↦ ?_)
    (integrable_const M₀) ?_
  · rw [Real.norm_eq_abs]
    split_ifs
    · exact hg_bd u
    · rw [abs_zero]; exact hM₀
  · have hae_ne : ∀ᵐ u ∂(volume : Measure E).toSphere, ⟪u.1, ξ₀.1⟫ ≠ 0 := by
      rw [ae_iff]; simpa [not_ne_iff] using toSphere_equator_eq_zero h2 ξ₀
    filter_upwards [hae_ne] with u hu_ne
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · have hev : ∀ᶠ ξ : sphere (0 : E) 1 in 𝓝 ξ₀, ¬ (0 ≤ ⟪u.1, ξ.1⟫) := by
        have hc : Continuous (fun ξ : sphere (0 : E) 1 ↦ ⟪u.1, ξ.1⟫) :=
          continuous_const.inner continuous_subtype_val
        filter_upwards [hc.tendsto ξ₀ (isOpen_Iio.mem_nhds hneg)] with ξ hξ
        exact not_le.mpr hξ
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hev] with ξ hξ
        simp [not_le.mpr hneg, hξ])
    · have hev : ∀ᶠ ξ : sphere (0 : E) 1 in 𝓝 ξ₀, 0 ≤ ⟪u.1, ξ.1⟫ := by
        have hc : Continuous (fun ξ : sphere (0 : E) 1 ↦ ⟪u.1, ξ.1⟫) :=
          continuous_const.inner continuous_subtype_val
        filter_upwards [hc.tendsto ξ₀ (isOpen_Ioi.mem_nhds hpos)] with ξ hξ
        exact le_of_lt hξ
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hev] with ξ hξ
        simp [hpos.le, hξ])

/-- In a finite-dimensional real inner product space with $\dim_{\mathbb{R}} E \ge 2$, every
compact convex set $K$ containing $0$ in its interior admits a unit vector $\xi_0 \in S(E)$ such
that `sectionCentroid (finrank ℝ E - 1) (hyperplaneSection ξ₀ K) = 0`, proved via the variational
extremum of the halfspace volume functional
$V_+(\xi) = \mathrm{vol}_n \{x \in K \mid \langle x, \xi \rangle \ge 0\}$ on $S(E)$. -/
theorem exists_unitSphere_hyperplaneSection_centroid_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : E) ∈ interior K) :
    ∃ ξ₀ : sphere (0 : E) 1,
      sectionCentroid (Module.finrank ℝ E - 1) (Convex.hyperplaneSection (ξ₀ : E) K) = 0 := by
  have hposE : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hposE
  have hstar : Convex.IsStarBody K := Convex.isStarBody_of_isCompact_convex hK_cpt hK_conv h0_int
  set n := Module.finrank ℝ E
  let g : sphere (0 : E) 1 → ℝ := fun u ↦ Convex.radialFun K u.1 ^ n
  have hg_cont : Continuous g := (continuous_pow n).comp hstar.continuous_radialFun
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hg_bd : ∀ u : sphere (0 : E) 1, |g u| ≤ M₀ := fun u ↦ by
    have hbd := hM u (mem_univ u)
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (le_max_left M 0)
  let V : sphere (0 : E) 1 → ℝ := fun ξ ↦
    ∫ u : sphere (0 : E) 1,
      (if 0 ≤ ⟪u.1, ξ.1⟫ then g u else 0) ∂(volume : Measure E).toSphere
  have hV_meas : ∀ ξ : sphere (0 : E) 1,
      AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ if 0 ≤ ⟪u.1, ξ.1⟫ then g u else 0)
        (volume : Measure E).toSphere := fun ξ ↦ by
    have hm : MeasurableSet ((fun u : sphere (0 : E) 1 ↦ ⟪u.1, ξ.1⟫) ⁻¹' Ici 0) :=
      isClosed_Ici.measurableSet.preimage (continuous_subtype_val.inner continuous_const).measurable
    refine (hg_cont.aestronglyMeasurable.indicator hm).congr (ae_of_all _ fun u ↦ ?_)
    by_cases h0 : 0 ≤ ⟪u.1, ξ.1⟫ <;> simp [Set.indicator, h0]
  have hV_cont : Continuous V := continuous_halfSphere_integral h2 hg_cont hM₀ hg_bd
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨u_any, hu_any⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  have hS_ne : (univ : Set (sphere (0 : E) 1)).Nonempty := ⟨⟨u_any, hu_any⟩, mem_univ _⟩
  obtain ⟨ξ₀, -, hξ₀_max⟩ := isCompact_univ.exists_isMaxOn hS_ne hV_cont.continuousOn
  refine ⟨ξ₀, ?_⟩
  set W₀ : Submodule ℝ E := (ℝ ∙ (ξ₀ : E))ᗮ
  have hdimW₀ : Module.finrank ℝ W₀ = n - 1 := finrank_orthogonal_unitSphere ξ₀
  have hposW₀_dim : 0 < Module.finrank ℝ W₀ := by omega
  have : Nontrivial W₀ := Module.nontrivial_of_finrank_pos hposW₀_dim
  have hposW₀ : 0 < μHE[n - 1].real (Convex.hyperplaneSection (ξ₀ : E) K) := by
    rw [Convex.hyperplaneSection_def]
    exact euclideanHausdorffMeasure_real_inter_submodule_pos hdimW₀ hK_cpt hK_conv h0_int
  have hcent_mem : sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K) ∈ W₀ := by
    rw [Convex.hyperplaneSection_def, sectionCentroid_inter_submodule hdimW₀ K]
    exact Subtype.prop _
  suffices horth_all : ∀ η : sphere (0 : W₀) 1,
      ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K), (η.1 : E)⟫ ≤ 0 by
    by_contra hc_ne
    have hc_pos : 0 < ‖sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K)‖ :=
      norm_pos_iff.mpr hc_ne
    let cW : W₀ := ⟨sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K), hcent_mem⟩
    let η₀ : sphere (0 : W₀) 1 := ⟨‖cW‖⁻¹ • cW, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (by simpa [cW, Submodule.norm_coe] using hc_pos.ne')]⟩
    have hle := horth_all η₀
    have hval : ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K), (η₀.1 : E)⟫ =
        ‖sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K)‖ := by
      change ⟪(cW : E), ‖cW‖⁻¹ • (cW : E)⟫ = ‖(cW : E)‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, Submodule.norm_coe, sq,
        ← mul_assoc, inv_mul_cancel₀ (by simpa [cW, Submodule.norm_coe] using hc_pos.ne'),
        one_mul]
    linarith
  intro η
  have hη_norm : ‖(η.1 : E)‖ = 1 := by simp [Submodule.norm_coe]
  have hη_orth : ⟪(η.1 : E), (ξ₀ : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp η.1.2
  have hξη_orth : ⟪(ξ₀ : E), (η.1 : E)⟫ = 0 := by rw [real_inner_comm, hη_orth]
  let ξt : ℝ → sphere (0 : E) 1 := fun t ↦
    ⟨Real.cos t • (ξ₀ : E) + Real.sin t • (η.1 : E), by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere ξ₀, hη_norm,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hξη_orth, mul_zero, mul_zero, mul_zero,
        add_zero]
      exact Real.cos_sq_add_sin_sq t⟩
  let eWLp := TauCeti.orthogonalLineIsometry (ξ₀ : E) (norm_eq_of_mem_sphere ξ₀)
  have hmap_sph : (volume : Measure (WithLp 2 (W₀ × ℝ))).toSphere.map eWLp.unitSphereEquiv =
      (volume : Measure E).toSphere := by
    rw [show (eWLp.unitSphereEquiv : _ → _) = Subtype.map eWLp (fun x hx ↦ by simpa using hx) from
      funext fun _ ↦ Subtype.ext (by simp), eWLp.map_toSphere _, eWLp.measurePreserving.map_eq]
  have hemb_sph : MeasurableEmbedding eWLp.unitSphereEquiv := by
    rw [show (eWLp.unitSphereEquiv : _ → _) = eWLp.unitSphereIsometryEquiv.toHomeomorph from
      funext fun _ ↦ Subtype.ext (by simp)]
    exact eWLp.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  have hqmp_sph : QuasiMeasurePreserving eWLp.unitSphereEquiv
      (volume : Measure (WithLp 2 (W₀ × ℝ))).toSphere (volume : Measure E).toSphere := by
    rw [← hmap_sph]
    exact eWLp.isometry_unitSphereEquiv.continuous.measurable.quasiMeasurePreserving _
  have hV_slice : ∀ ξ : sphere (0 : E) 1,
      V ξ = ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (n - 2) *
        ∫ v : sphere (0 : W₀) 1,
          (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0)
          ∂(volume : Measure W₀).toSphere := fun ξ ↦ by
    have hf_int : Integrable (fun ω : sphere (0 : WithLp 2 (W₀ × ℝ)) 1 ↦
        if 0 ≤ ⟪(eWLp.unitSphereEquiv ω : E), (ξ : E)⟫ then
          g (eWLp.unitSphereEquiv ω) else 0)
        (volume : Measure (WithLp 2 (W₀ × ℝ))).toSphere := by
      refine Integrable.mono' (integrable_const M₀) ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact (hV_meas ξ).comp_quasiMeasurePreserving hqmp_sph
      · rw [Real.norm_eq_abs]; split_ifs
        · exact hg_bd _
        · rw [abs_zero]; exact hM₀
    dsimp only [V]
    rw [← hmap_sph, hemb_sph.integral_map,
      MeasureTheory.integral_toSphere_withLp_prod (E' := W₀) hf_int, hdimW₀,
      show n - 1 - 1 = n - 2 by omega]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  let ψ : sphere (0 : W₀) 1 → ℝ → ℝ := fun v s ↦
    Real.cos s ^ (n - 2) * g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s))
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    refine Continuous.mul ((continuous_pow (n - 2)).comp (Real.continuous_cos.comp continuous_snd))
      (hg_cont.comp (eWLp.isometry_unitSphereEquiv.continuous.comp
        MeasureTheory.continuous_sphereSliceProd))
  have hψ_bd : ∀ v s, |ψ v s| ≤ M₀ := fun v s ↦ by
    dsimp only [ψ]
    rw [abs_mul]
    have hc : |Real.cos s ^ (n - 2)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one s)
    calc |Real.cos s ^ (n - 2)| * |g _| ≤ 1 * M₀ :=
          mul_le_mul hc (hg_bd _) (abs_nonneg _) zero_le_one
      _ = M₀ := one_mul M₀
  have hdiff_eq : ∀ τ : ℝ, 0 < τ →
      V (ξt (Real.arctan τ)) - V ξ₀ =
        ∫ v : sphere (0 : W₀) 1,
          (∫ s in (-Real.arctan (τ * ⟪(v.1 : E), (η.1 : E)⟫))..(0 : ℝ), ψ v s)
          ∂(volume : Measure W₀).toSphere := fun τ hτ ↦ by
    set t := Real.arctan τ
    have ht_gt : -(Real.pi / 2) < t := Real.neg_pi_div_two_lt_arctan τ
    have ht_lt : t < Real.pi / 2 := Real.arctan_lt_pi_div_two τ
    have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨ht_gt, ht_lt⟩
    have htan_t : Real.tan t = τ := Real.tan_arctan τ
    let f_diff : sphere (0 : W₀) 1 → ℝ → ℝ := fun v s ↦
      (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then ψ v s else 0) -
        (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then ψ v s else 0)
    have hprod_int : Integrable (Function.uncurry f_diff)
        ((volume : Measure W₀).toSphere.prod
          ((volume : Measure ℝ).restrict (Ioc (-Real.pi / 2) (Real.pi / 2)))) := by
      refine Integrable.mono' (integrable_const (2 * M₀)) ?_ (ae_of_all _ fun ⟨v, s⟩ ↦ ?_)
      · have hcont_slice : Continuous (fun p : sphere (0 : W₀) 1 × ℝ ↦
            eWLp (MeasureTheory.sphereSliceProd p.1 p.2 : WithLp 2 (W₀ × ℝ))) :=
          eWLp.continuous.comp
            (continuous_subtype_val.comp MeasureTheory.continuous_sphereSliceProd)
        have hm1 : MeasurableSet ((fun p : sphere (0 : W₀) 1 × ℝ ↦
            ⟪eWLp (MeasureTheory.sphereSliceProd p.1 p.2), (ξt t : E)⟫) ⁻¹' Ici 0) :=
          isClosed_Ici.measurableSet.preimage (hcont_slice.inner continuous_const).measurable
        have hm2 : MeasurableSet ((fun p : sphere (0 : W₀) 1 × ℝ ↦
            ⟪eWLp (MeasureTheory.sphereSliceProd p.1 p.2), (ξ₀ : E)⟫) ⁻¹' Ici 0) :=
          isClosed_Ici.measurableSet.preimage (hcont_slice.inner continuous_const).measurable
        refine ((hψ_cont.aestronglyMeasurable.indicator hm1).sub
          (hψ_cont.aestronglyMeasurable.indicator hm2)).congr (ae_of_all _ fun ⟨v, s⟩ ↦ ?_)
        change Set.indicator _ (Function.uncurry ψ) (v, s) -
            Set.indicator _ (Function.uncurry ψ) (v, s) =
          (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then ψ v s else 0) -
            (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then ψ v s else 0)
        refine congrArg₂ Sub.sub ?_ ?_
        · by_cases h1 : 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫
          · simp [Set.indicator, Function.uncurry, h1]
          · simp [Set.indicator, h1]
        · by_cases h2 : 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫
          · simp [Set.indicator, Function.uncurry, h2]
          · simp [Set.indicator, h2]
      · dsimp only [Function.uncurry, f_diff]
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        have h1 : |if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then ψ v s
            else 0| ≤ M₀ := by
          split_ifs
          · exact hψ_bd v s
          · rw [abs_zero]; exact hM₀
        have h2 : |if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then ψ v s
            else 0| ≤ M₀ := by
          split_ifs
          · exact hψ_bd v s
          · rw [abs_zero]; exact hM₀
        linarith
    have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have h1_int : IntervalIntegrable (fun s ↦ Real.cos s ^ (n - 2) *
        ∫ v : sphere (0 : W₀) 1,
          (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0)
          ∂(volume : Measure W₀).toSphere) volume (-Real.pi / 2) (Real.pi / 2) := by
      have hf_int : Integrable (fun ω : sphere (0 : WithLp 2 (W₀ × ℝ)) 1 ↦
          if 0 ≤ ⟪(eWLp.unitSphereEquiv ω : E), (ξt t : E)⟫ then
            g (eWLp.unitSphereEquiv ω) else 0)
          (volume : Measure (WithLp 2 (W₀ × ℝ))).toSphere := by
        refine Integrable.mono' (integrable_const M₀) ?_ (ae_of_all _ fun _ ↦ ?_)
        · exact (hV_meas (ξt t)).comp_quasiMeasurePreserving hqmp_sph
        · rw [Real.norm_eq_abs]; split_ifs
          · exact hg_bd _
          · rw [abs_zero]; exact hM₀
      simpa [hdimW₀, show n - 1 - 1 = n - 2 by omega, smul_eq_mul] using
        MeasureTheory.intervalIntegrable_cos_pow_smul_integral_sphereSliceProd (E' := W₀) hf_int
    have h2_int : IntervalIntegrable (fun s ↦ Real.cos s ^ (n - 2) *
        ∫ v : sphere (0 : W₀) 1,
          (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0)
          ∂(volume : Measure W₀).toSphere) volume (-Real.pi / 2) (Real.pi / 2) := by
      have hf_int : Integrable (fun ω : sphere (0 : WithLp 2 (W₀ × ℝ)) 1 ↦
          if 0 ≤ ⟪(eWLp.unitSphereEquiv ω : E), (ξ₀ : E)⟫ then
            g (eWLp.unitSphereEquiv ω) else 0)
          (volume : Measure (WithLp 2 (W₀ × ℝ))).toSphere := by
        refine Integrable.mono' (integrable_const M₀) ?_ (ae_of_all _ fun _ ↦ ?_)
        · exact (hV_meas ξ₀).comp_quasiMeasurePreserving hqmp_sph
        · rw [Real.norm_eq_abs]; split_ifs
          · exact hg_bd _
          · rw [abs_zero]; exact hM₀
      simpa [hdimW₀, show n - 1 - 1 = n - 2 by omega, smul_eq_mul] using
        MeasureTheory.intervalIntegrable_cos_pow_smul_integral_sphereSliceProd (E' := W₀) hf_int
    rw [hV_slice (ξt t), hV_slice ξ₀, ← intervalIntegral.integral_sub h1_int h2_int,
      intervalIntegral.integral_of_le hab]
    have hsec_eq : ∀ s ∈ Ioc (-Real.pi / 2) (Real.pi / 2),
        Real.cos s ^ (n - 2) * (∫ v : sphere (0 : W₀) 1,
          (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0)
          ∂(volume : Measure W₀).toSphere) -
        Real.cos s ^ (n - 2) * (∫ v : sphere (0 : W₀) 1,
          (if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0)
          ∂(volume : Measure W₀).toSphere) =
        ∫ v : sphere (0 : W₀) 1, f_diff v s ∂(volume : Measure W₀).toSphere := fun s _ ↦ by
      have hcont_v : Continuous (fun v : sphere (0 : W₀) 1 ↦
          eWLp (MeasureTheory.sphereSliceProd v s : WithLp 2 (W₀ × ℝ))) :=
        eWLp.continuous.comp (continuous_subtype_val.comp
          (MeasureTheory.continuous_sphereSliceProd.comp (continuous_id.prodMk continuous_const)))
      have hψ_s : Continuous (fun v : sphere (0 : W₀) 1 ↦ ψ v s) :=
        hψ_cont.comp (continuous_id.prodMk continuous_const)
      have hi_a : Integrable (fun v : sphere (0 : W₀) 1 ↦
          if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then ψ v s else 0)
          (volume : Measure W₀).toSphere := by
        refine Integrable.mono' (integrable_const M₀) ?_ (ae_of_all _ fun v ↦ ?_)
        · have hm : MeasurableSet ((fun v : sphere (0 : W₀) 1 ↦
              ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫) ⁻¹' Ici 0) :=
            isClosed_Ici.measurableSet.preimage (hcont_v.inner continuous_const).measurable
          refine (hψ_s.aestronglyMeasurable.indicator hm).congr (ae_of_all _ fun v ↦ ?_)
          by_cases hv : 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ <;>
            simp [Set.indicator, hv]
        · rw [Real.norm_eq_abs]; split_ifs
          · exact hψ_bd v s
          · rw [abs_zero]; exact hM₀
      have hi_b : Integrable (fun v : sphere (0 : W₀) 1 ↦
          if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then ψ v s else 0)
          (volume : Measure W₀).toSphere := by
        refine Integrable.mono' (integrable_const M₀) ?_ (ae_of_all _ fun v ↦ ?_)
        · have hm : MeasurableSet ((fun v : sphere (0 : W₀) 1 ↦
              ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫) ⁻¹' Ici 0) :=
            isClosed_Ici.measurableSet.preimage (hcont_v.inner continuous_const).measurable
          refine (hψ_s.aestronglyMeasurable.indicator hm).congr (ae_of_all _ fun v ↦ ?_)
          by_cases hv : 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ <;>
            simp [Set.indicator, hv]
        · rw [Real.norm_eq_abs]; split_ifs
          · exact hψ_bd v s
          · rw [abs_zero]; exact hM₀
      rw [← integral_const_mul, ← integral_const_mul,
        show (fun v : sphere (0 : W₀) 1 ↦ Real.cos s ^ (n - 2) *
          if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0) =
          fun v ↦ if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ then ψ v s else 0
          by ext v; split_ifs <;> simp [ψ],
        show (fun v : sphere (0 : W₀) 1 ↦ Real.cos s ^ (n - 2) *
          if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then
            g (eWLp.unitSphereEquiv (MeasureTheory.sphereSliceProd v s)) else 0) =
          fun v ↦ if 0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ then ψ v s else 0
          by ext v; split_ifs <;> simp [ψ],
        ← integral_sub hi_a hi_b]
    rw [setIntegral_congr_fun measurableSet_Ioc hsec_eq]
    have hprod_swap : Integrable (Function.uncurry fun s v ↦ f_diff v s)
        (((volume : Measure ℝ).restrict (Ioc (-Real.pi / 2) (Real.pi / 2))).prod
          (volume : Measure W₀).toSphere) :=
      hprod_int.swap
    rw [integral_integral_swap hprod_swap]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    set a_v := -Real.arctan (τ * ⟪(v.1 : E), (η.1 : E)⟫)
    have ha_gt : -Real.pi / 2 < a_v := by
      dsimp only [a_v]; linarith [Real.arctan_lt_pi_div_two (τ * ⟪(v.1 : E), (η.1 : E)⟫)]
    have ha_lt : a_v < Real.pi / 2 := by
      dsimp only [a_v]; linarith [Real.neg_pi_div_two_lt_arctan (τ * ⟪(v.1 : E), (η.1 : E)⟫)]
    have hin_0 : ∀ s : ℝ, ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ = Real.sin s :=
      fun s ↦ by
        change ⟪eWLp (WithLp.toLp 2 (Real.cos s • (v : W₀), Real.sin s)), (ξ₀ : E)⟫ = Real.sin s
        rw [TauCeti.orthogonalLineIsometry_apply, real_inner_comm,
          TauCeti.inner_add_smul (ξ₀ : E) (norm_eq_of_mem_sphere ξ₀)
            (Real.cos s • (v : W₀)) (Real.sin s)]
    have hin_t : ∀ s : ℝ, ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ =
        Real.cos t * Real.sin s + Real.sin t * Real.cos s * ⟪(v.1 : E), (η.1 : E)⟫ := fun s ↦ by
      change ⟪eWLp (WithLp.toLp 2 (Real.cos s • (v : W₀), Real.sin s)),
        Real.cos t • (ξ₀ : E) + Real.sin t • (η.1 : E)⟫ = _
      rw [TauCeti.orthogonalLineIsometry_apply, Submodule.coe_smul,
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.1.2,
        hξη_orth, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ₀]
      ring
    have hiff_0 : ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξ₀ : E)⟫ ↔ 0 ≤ s := fun s hs ↦ by
      rw [hin_0 s]
      constructor
      · intro h; by_contra hs_neg; push Not at hs_neg
        linarith [Real.sin_neg_of_neg_of_neg_pi_lt hs_neg (by linarith [hs.1, Real.pi_pos])]
      · intro h
        rcases eq_or_lt_of_le h with rfl | hs_pos
        · simp
        · exact (Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [hs.2, Real.pi_pos])).le
    have hiff_t : ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        0 ≤ ⟪eWLp (MeasureTheory.sphereSliceProd v s), (ξt t : E)⟫ ↔ a_v ≤ s := fun s hs ↦ by
      rw [hin_t s]
      have hcos_s : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
      have hprod_pos : 0 < Real.cos t * Real.cos s := mul_pos hcos_t hcos_s
      have hrew : Real.cos t * Real.sin s + Real.sin t * Real.cos s * ⟪(v.1 : E), (η.1 : E)⟫ =
          (Real.cos t * Real.cos s) * (Real.tan s + τ * ⟪(v.1 : E), (η.1 : E)⟫) := by
        rw [Real.tan_eq_sin_div_cos, ← htan_t, Real.tan_eq_sin_div_cos]
        field_simp [hcos_t.ne', hcos_s.ne']
      rw [hrew, mul_nonneg_iff_of_pos_left hprod_pos]
      have htan_a : Real.tan a_v = -(τ * ⟪(v.1 : E), (η.1 : E)⟫) := by
        dsimp only [a_v]; rw [Real.tan_neg, Real.tan_arctan]
      rw [show (0 ≤ Real.tan s + τ * ⟪(v.1 : E), (η.1 : E)⟫) ↔ Real.tan a_v ≤ Real.tan s by
        rw [htan_a]; constructor <;> intro h <;> linarith]
      exact Real.strictMonoOn_tan.le_iff_le ⟨by linarith [ha_gt], ha_lt⟩ ⟨by linarith [hs.1], hs.2⟩
    have h0_null : ∀ x : ℝ, ∀ᵐ s ∂(volume : Measure ℝ), s ≠ x := fun x ↦
      ae_iff.mpr (by simp)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rcases le_or_gt a_v 0 with ha_le0 | ha_gt0
    · have hsub : Ioc a_v 0 ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun s hs ↦
        ⟨ha_gt.trans hs.1, lt_of_le_of_lt hs.2 (half_pos Real.pi_pos)⟩
      rw [intervalIntegral.integral_of_le ha_le0, ← Set.inter_eq_right.mpr hsub,
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [h0_null 0, h0_null a_v] with s hs_ne0 hs_nea hs
      dsimp only [f_diff]
      by_cases hs0 : 0 ≤ s
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 hs_ne0.symm
        have hsa : a_v ≤ s := ha_le0.trans hs0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff_t s hs).mpr hsa) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff_0 s hs).mpr hs0) h),
          sub_self, indicator_of_notMem (s := Ioc a_v 0) (fun hm ↦ not_le.mpr hs_pos hm.2)]
      · have hs_neg : s < 0 := not_le.mp hs0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff_0 s hs).mp h) hs0), sub_zero]
        by_cases hsa : a_v ≤ s
        · have hsa_lt : a_v < s := lt_of_le_of_ne hsa hs_nea.symm
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff_t s hs).mpr hsa) h),
            indicator_of_mem (s := Ioc a_v 0) ⟨hsa_lt, hs_neg.le⟩]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff_t s hs).mp h) hsa),
            indicator_of_notMem (s := Ioc a_v 0) (fun hm ↦ hsa hm.1.le)]
    · have hsub : Ioc 0 a_v ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun s hs ↦
        ⟨lt_trans (by linarith [Real.pi_pos]) hs.1, lt_of_le_of_lt hs.2 ha_lt⟩
      rw [intervalIntegral.integral_of_ge ha_gt0.le, ← Set.inter_eq_right.mpr hsub,
        ← setIntegral_indicator measurableSet_Ioc, ← integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [h0_null 0, h0_null a_v] with s hs_ne0 hs_nea hs
      dsimp only [f_diff, Pi.neg_apply]
      by_cases hs0 : 0 ≤ s
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 hs_ne0.symm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff_0 s hs).mpr hs0) h)]
        by_cases hsa : a_v ≤ s
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff_t s hs).mpr hsa) h), sub_self,
            indicator_of_notMem (s := Ioc 0 a_v)
              (fun hm ↦ not_le.mpr (lt_of_le_of_ne hsa hs_nea.symm) hm.2), neg_zero]
        · have hs_lt_a : s < a_v := not_le.mp hsa
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff_t s hs).mp h) hsa), zero_sub,
            indicator_of_mem (s := Ioc 0 a_v) ⟨hs_pos, hs_lt_a.le⟩]
      · have hs_neg : s < 0 := not_le.mp hs0
        have hn_a : ¬ (a_v ≤ s) := not_le.mpr (hs_neg.trans ha_gt0)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff_t s hs).mp h) hn_a),
          ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff_0 s hs).mp h) hs0), sub_self,
          indicator_of_notMem (s := Ioc 0 a_v) (fun hm ↦ not_lt.mpr hs_neg.le hm.1), neg_zero]
  let τseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hτ_pos : ∀ m, 0 < τseq m := fun m ↦ by dsimp [τseq]; positivity
  have hτ_lim : Tendsto τseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hquot_nonpos : ∀ m : ℕ,
      (V (ξt (Real.arctan (τseq m))) - V ξ₀) / τseq m ≤ 0 := fun m ↦ by
    have hmax : V (ξt (Real.arctan (τseq m))) ≤ V ξ₀ := hξ₀_max (mem_univ _)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmax) (hτ_pos m).le
  have hquot_lim : Tendsto (fun m : ℕ ↦ (V (ξt (Real.arctan (τseq m))) - V ξ₀) / τseq m)
      atTop (𝓝 (∫ v : sphere (0 : W₀) 1,
        ⟪(v.1 : E), (η.1 : E)⟫ * Convex.radialFun K (v.1 : E) ^ n
          ∂(volume : Measure W₀).toSphere)) := by
    have hcongr_m : ∀ m : ℕ,
        (V (ξt (Real.arctan (τseq m))) - V ξ₀) / τseq m =
          ∫ v : sphere (0 : W₀) 1,
            ((∫ s in (-Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫))..(0 : ℝ), ψ v s) /
              τseq m) ∂(volume : Measure W₀).toSphere := fun m ↦ by
      rw [hdiff_eq (τseq m) (hτ_pos m), div_eq_inv_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only; ring
    simp_rw [hcongr_m]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₀)
      (fun m ↦ ?_) (integrable_const M₀) (fun m ↦ ae_of_all _ fun v ↦ ?_) (ae_of_all _ fun v ↦ ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.div_const ?_ _)
      have heq_unit : ∀ v : sphere (0 : W₀) 1,
          (∫ s in (-Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫))..(0 : ℝ), ψ v s) =
            Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫) *
              ∫ r in (0 : ℝ)..1,
                ψ v (-Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫) * (1 - r)) := fun v ↦ by
        set c := Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫)
        have hc := intervalIntegral.integral_comp_mul_add (f := ψ v) (a := (0 : ℝ)) (b := 1)
          (c := c) (d := -c)
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hc' := hc hc0
          rw [show c * 0 + -c = -c by ring, show c * 1 + -c = 0 by ring, smul_eq_mul] at hc'
          have hmul := congrArg (c * ·) hc'
          rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at hmul
          rw [← hmul]
          congr 1
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          congr 1; ring
      rw [funext heq_unit]
      refine Continuous.mul (Real.continuous_arctan.comp
        (continuous_const.mul ((continuous_subtype_val.comp continuous_subtype_val).inner
          continuous_const))) ?_
      have hInt_cont : Continuous (fun v : sphere (0 : W₀) 1 ↦
          ∫ r in Ioc (0 : ℝ) 1,
            ψ v (-Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫) * (1 - r))) := by
        refine continuous_of_dominated (bound := fun _ ↦ M₀)
          (fun v ↦ ?_) (fun v ↦ ae_of_all _ fun r ↦ ?_) (integrable_const M₀)
          (ae_of_all _ fun r ↦ ?_)
        · exact (hψ_cont.comp (continuous_const.prodMk
            (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs]; exact hψ_bd v _
        · exact hψ_cont.comp (continuous_id.prodMk
            ((Real.continuous_arctan.comp (continuous_const.mul
              ((continuous_subtype_val.comp continuous_subtype_val).inner
                continuous_const))).neg.mul continuous_const))
      simpa [intervalIntegral.integral_of_le zero_le_one] using hInt_cont
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hτ_pos m), div_le_iff₀ (hτ_pos m)]
      have hv_norm : ‖(v.1 : E)‖ = 1 := by simp [Submodule.norm_coe]
      have hcs : |⟪(v.1 : E), (η.1 : E)⟫| ≤ 1 := by
        calc |⟪(v.1 : E), (η.1 : E)⟫| ≤ ‖(v.1 : E)‖ * ‖(η.1 : E)‖ := abs_real_inner_le_norm _ _
          _ = 1 * 1 := by rw [hv_norm, hη_norm]
          _ = 1 := one_mul 1
      have harctan_le : |Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫)| ≤ τseq m := by
        set y := τseq m * ⟪(v.1 : E), (η.1 : E)⟫
        have hy_abs : |y| ≤ τseq m := by
          dsimp [y]
          rw [abs_mul, abs_of_pos (hτ_pos m)]
          exact mul_le_of_le_one_right (hτ_pos m).le hcs
        have harc_abs : |Real.arctan y| ≤ |y| := by
          have hd : ∀ x : ℝ, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan
          have hlip : LipschitzWith 1 Real.arctan :=
            lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ by
              rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
                Real.norm_of_nonneg (by positivity), one_div]
              exact inv_le_one_of_one_le₀ (by nlinarith)
          simpa [Real.dist_eq] using hlip.dist_le_mul y 0
        exact harc_abs.trans hy_abs
      have hint_bd : |∫ s in (-Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫))..(0 : ℝ), ψ v s| ≤
          M₀ * |Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫)| := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := -Real.arctan (τseq m * ⟪(v.1 : E), (η.1 : E)⟫)) (b := (0 : ℝ))
          (C := M₀) (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hψ_bd v s)
        simpa [Real.norm_eq_abs] using hbd
      exact hint_bd.trans (mul_le_mul_of_nonneg_left harctan_le hM₀)
    · let Fv : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, ψ v s
      have hψv_cont : Continuous (ψ v) := hψ_cont.comp (continuous_const.prodMk continuous_id)
      have hFv_deriv : HasDerivAt Fv (ψ v 0) 0 :=
        intervalIntegral.integral_hasDerivAt_right (hψv_cont.intervalIntegrable 0 0)
          (hψv_cont.stronglyMeasurableAtFilter _ _) hψv_cont.continuousAt
      let αv : ℝ → ℝ := fun τ ↦ -Real.arctan (τ * ⟪(v.1 : E), (η.1 : E)⟫)
      have hαv_deriv : HasDerivAt αv (-⟪(v.1 : E), (η.1 : E)⟫) 0 := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪(v.1 : E), (η.1 : E)⟫) ⟪(v.1 : E), (η.1 : E)⟫ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪(v.1 : E), (η.1 : E)⟫
        have h2 := (Real.hasDerivAt_arctan (0 * ⟪(v.1 : E), (η.1 : E)⟫)).comp 0 h1
        have h3 : HasDerivAt (fun τ : ℝ ↦ -Real.arctan (τ * ⟪(v.1 : E), (η.1 : E)⟫))
            (-(1 / (1 + (0 * ⟪(v.1 : E), (η.1 : E)⟫) ^ 2) * ⟪(v.1 : E), (η.1 : E)⟫)) 0 :=
          h2.neg
        simpa [αv] using h3
      have hαv_zero : αv 0 = 0 := by simp [αv]
      have hcomp_deriv : HasDerivAt (fun τ : ℝ ↦ -Fv (αv τ))
          (⟪(v.1 : E), (η.1 : E)⟫ * ψ v 0) 0 := by
        have hFv0 : HasDerivAt Fv (ψ v 0) (αv 0) := by rwa [hαv_zero]
        have hc := (hFv0.comp (0 : ℝ) hαv_deriv).neg
        have hd : (-(ψ v 0 * -⟪(v.1 : E), (η.1 : E)⟫)) = ⟪(v.1 : E), (η.1 : E)⟫ * ψ v 0 := by ring
        rwa [← hd]
      have hψv0 : ψ v 0 = Convex.radialFun K (v.1 : E) ^ n := by
        dsimp only [ψ, g]
        rw [Real.cos_zero, one_pow, one_mul]
        congr 2
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        change eWLp (WithLp.toLp 2 (Real.cos 0 • (v : W₀), Real.sin 0)) = (v.1 : E)
        rw [TauCeti.orthogonalLineIsometry_apply, Real.cos_zero, Real.sin_zero,
          one_smul, zero_smul, add_zero]
      rw [← hψv0]
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp_deriv).comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hτ_lim, Filter.Eventually.of_forall fun m ↦ (hτ_pos m).ne'⟩)
      refine hslope.congr fun m ↦ ?_
      dsimp only [Function.comp_apply, Fv, αv]
      rw [zero_add, zero_mul, Real.arctan_zero, neg_zero, intervalIntegral.integral_same,
        neg_zero, sub_zero, intervalIntegral.integral_symm, neg_neg, smul_eq_mul, inv_mul_eq_div]
  have hint_le : (∫ v : sphere (0 : W₀) 1,
      ⟪(v.1 : E), (η.1 : E)⟫ * Convex.radialFun K (v.1 : E) ^ n
        ∂(volume : Measure W₀).toSphere) ≤ 0 :=
    le_of_tendsto hquot_lim (Filter.Eventually.of_forall hquot_nonpos)
  have hpol := hyperplaneSection_centroid_inner_eq_polar h2 hK_cpt hstar.starConvex ξ₀ (η.1 : E)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_nonpos : μHE[n - 1].real (Convex.hyperplaneSection (ξ₀ : E) K) *
      ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection (ξ₀ : E) K), (η.1 : E)⟫ ≤ 0 := by
    rw [hpol]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hint_le
  exact nonpos_of_mul_nonpos_right hprod_nonpos hposW₀

/-- **Grünbaum's existence theorem**: in a nontrivial finite-dimensional real inner product
space $E$, for every compact convex set $K \subseteq E$ and every interior point
$p \in \mathrm{int}(K)$, there exists an affine hyperplane $H$ passing through $p$ such that
`sectionCentroid (finrank ℝ E - 1) (K ∩ H) = p`. -/
theorem exists_hyperplane_through_point_sectionCentroid_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) {p : E} (hp : p ∈ interior K) :
    ∃ H : AffineSubspace ℝ E, IsAffineHyperplane H ∧ p ∈ H ∧
      sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = p := by
  set n := Module.finrank ℝ E
  have hn_pos : 1 ≤ n := Module.finrank_pos
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · let H : AffineSubspace ℝ E := p +ᵥ (⊥ : Submodule ℝ E).toAffineSubspace
    have hpH : p ∈ H := by
      change p ∈ (H : Set E)
      rw [AffineSubspace.coe_pointwise_vadd]
      exact ⟨0, Submodule.zero_mem (⊥ : Submodule ℝ E), by simp⟩
    have hcoeH : (H : Set E) = {p} := by
      ext x
      rw [AffineSubspace.coe_pointwise_vadd, Set.mem_vadd_set]
      simp [eq_comm, vadd_eq_add]
    have hKH : K ∩ (H : Set E) = {p} := by
      rw [hcoeH]
      exact Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (interior_subset hp))
    refine ⟨H, isAffineHyperplane_iff.mpr ⟨⟨p, hpH⟩, hn_pos, ?_⟩, hpH, ?_⟩
    · rw [AffineSubspace.pointwise_vadd_direction, Submodule.toAffineSubspace_direction,
        finrank_bot]
      omega
    · have hsub : n - 1 = 0 := by omega
      rw [hsub, hKH, sectionCentroid_def, Measure.euclideanHausdorffMeasure_zero]
      simp [Measure.real]
  · have h2 : 2 ≤ n := hn2
    obtain ⟨ξ₀, hc0⟩ := exists_unitSphere_hyperplaneSection_centroid_eq_zero h2 (hK_cpt.vadd (-p))
      (hK_conv.translate (-p)) (zero_mem_interior_neg_vadd hp)
    let W₀ : Submodule ℝ E := (ℝ ∙ (ξ₀ : E))ᗮ
    let H : AffineSubspace ℝ E := p +ᵥ W₀.toAffineSubspace
    have hpH : p ∈ H := by
      change p ∈ (H : Set E)
      rw [AffineSubspace.coe_pointwise_vadd]
      exact ⟨0, Submodule.zero_mem W₀, by simp⟩
    refine ⟨H, (isAffineHyperplane_orthogonal ξ₀).vadd p, hpH, ?_⟩
    rw [Convex.hyperplaneSection_def] at hc0
    exact sectionCentroid_inter_vadd_submodule (finrank_orthogonal_unitSphere ξ₀)
      hK_cpt hK_conv hp hc0

/-- Special case of Grünbaum's existence theorem at the barycenter $c(K)$: every compact convex set
$K \subseteq E$ with nonempty interior admits at least one affine hyperplane $H \in
\mathrm{loewnerHyperplanes}(K)$ passing through $c(K)$ whose section has centroid $c(K)$. -/
theorem exists_hyperplane_sectionCentroid_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    (loewnerHyperplanes K).Nonempty := by
  obtain ⟨H, hH, hbH, hc⟩ := exists_hyperplane_through_point_sectionCentroid_eq hK_cpt hK_conv
    (barycenter_mem_interior hK_cpt hK_conv hK_int)
  exact ⟨H, mem_loewnerHyperplanes.mpr ⟨hH, hbH, hc⟩⟩

/-- For every compact convex set $K \subseteq E$ with nonempty interior in a nontrivial
finite-dimensional real inner product space, Loewner's section count satisfies $1 \le \mu(K)$. -/
theorem one_le_loewnerSectionCount
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    1 ≤ loewnerSectionCount K := by
  rw [loewnerSectionCount_def]
  exact Set.one_le_encard_iff_nonempty.mpr
    (exists_hyperplane_sectionCentroid_eq hK_cpt hK_conv hK_int)

/-- **Grünbaum's lower bound on Loewner's minimum**: $1 \le \mu(n)$ for all $n \ge 1$. -/
theorem one_le_loewnerMin {n : ℕ} (hn : 1 ≤ n) : 1 ≤ loewnerMin n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [loewnerMin_def]
  exact le_iInf₂ fun K hK_int ↦ one_le_loewnerSectionCount K.isCompact K.convex hK_int

/-- In any real vector space $V$ of dimension $d \ge k + 2$ with $1 \le k \le d - 2$ ($d \ge 3$),
no finite family of $k$-dimensional subspaces can cover every $(k + 1)$-dimensional subspace in the
sense that every $(k + 1)$-dimensional subspace contains one of them. -/
private lemma exists_subspace_succ_not_containing_finset
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ Module.finrank ℝ V)
    (F : Finset (Submodule ℝ V)) (hF_dim : ∀ W ∈ F, Module.finrank ℝ W = k) :
    ∃ U : Submodule ℝ V, Module.finrank ℝ U = k + 1 ∧ ∀ W ∈ F, ¬ (W ≤ U) := by
  classical
  set d := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  have hex_vec : ∀ W : Submodule ℝ V, Module.finrank ℝ W = k → ∃ w ∈ W, w ≠ 0 := fun W hW ↦
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at hW; omega
  let pickVec : {W : Submodule ℝ V // W ∈ F} → V := fun W ↦
    (hex_vec W.1 (hF_dim W.1 W.2)).choose
  have hpick_mem : ∀ W : {W : Submodule ℝ V // W ∈ F}, pickVec W ∈ W.1 := fun W ↦
    (hex_vec W.1 (hF_dim W.1 W.2)).choose_spec.1
  have hpick_ne : ∀ W : {W : Submodule ℝ V // W ∈ F}, pickVec W ≠ 0 := fun W ↦
    (hex_vec W.1 (hF_dim W.1 W.2)).choose_spec.2
  let T : Finset V := Finset.univ.image pickVec
  have hT_ne : ∀ x ∈ T, x ≠ 0 := by
    intro x hx
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hx
    exact hpick_ne W
  let polyOf (x : V) : Polynomial ℝ := ∑ j : Fin d, Polynomial.monomial j.1 (b.repr x j)
  have hpoly_ne : ∀ x ∈ T, polyOf x ≠ 0 := fun x hx h0 ↦ by
    have hrepr_ne : b.repr x ≠ 0 :=
      fun hr ↦ hT_ne x hx (b.repr.injective (hr.trans (map_zero _).symm))
    obtain ⟨j, hj⟩ : ∃ j : Fin d, b.repr x j ≠ 0 := by
      by_contra! hall; exact hrepr_ne (Finsupp.ext hall)
    have hcoeff := congrArg (Polynomial.lcoeff ℝ j.1) h0
    rw [map_sum, map_zero] at hcoeff; simp only [Polynomial.lcoeff_apply] at hcoeff
    rw [Finset.sum_eq_single j (fun m _ hmj ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.val_ne_of_ne hmj))])
      (fun hj' ↦ absurd (Finset.mem_univ j) hj'), Polynomial.coeff_monomial_same] at hcoeff
    exact hj hcoeff
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (T.biUnion fun x ↦ (polyOf x).roots.toFinset)
  let φ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ j : Fin d, t ^ j.1 * b.repr v j
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let i₀ : Fin d := ⟨0, by omega⟩
  have hφ_b0 : φ (b i₀) = 1 := by
    change ∑ j : Fin d, t ^ j.1 * b.repr (b i₀) j = 1
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [b.repr_self, hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [i₀]
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨c • b i₀, by rw [map_smul, hφ_b0, smul_eq_mul, mul_one]⟩
  set H₀ : Submodule ℝ V := LinearMap.ker φ
  have hH₀_dim : Module.finrank ℝ H₀ = d - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrn
    have hd_def : Module.finrank ℝ V = d := rfl
    have hker : H₀ = LinearMap.ker φ := rfl
    rw [← hker] at hrn
    omega
  have hH₀_avoid : ∀ x ∈ T, x ∉ H₀ := fun x hx hmem ↦ by
    apply ht (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩)
    have heval : Polynomial.eval t (polyOf x) = φ x := by
      change (Polynomial.evalRingHom t) (∑ j : Fin d, Polynomial.monomial j.1 (b.repr x j)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne x hx), Polynomial.IsRoot.def, heval]
    exact LinearMap.mem_ker.mp hmem
  have hk_le : k + 1 ≤ Module.finrank ℝ H₀ := by omega
  let bH := Module.finBasis ℝ H₀
  let emb : Fin (k + 1) ↪ Fin (Module.finrank ℝ H₀) := Fin.castLEEmb hk_le
  let U_sub : Submodule ℝ H₀ := Submodule.span ℝ (Set.range (bH ∘ emb))
  have hU_sub_dim : Module.finrank ℝ U_sub = k + 1 := by
    rw [finrank_span_eq_card (bH.linearIndependent.comp emb emb.injective), Fintype.card_fin]
  refine ⟨U_sub.map H₀.subtype, ?_, fun W hWF hWU ↦ ?_⟩
  · rwa [Submodule.finrank_map_subtype_eq]
  · have hWU_H₀ : W ≤ H₀ := hWU.trans (Submodule.map_subtype_le H₀ U_sub)
    exact hH₀_avoid (pickVec ⟨W, hWF⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (hWU_H₀ (hpick_mem ⟨W, hWF⟩))

/-- In any finite-dimensional real inner product space $E$ of dimension $n \ge 3$, for every
$1 \le k \le n - 2$ and every compact convex set $K \subseteq E$ with nonempty interior, there
exist infinitely many $k$-dimensional affine subspaces $A \subseteq E$ passing through $c(K)$ such
that `sectionCentroid k (K ∩ A) = Convex.barycenter K`. -/
theorem infinite_kDimSections_sectionCentroid_eq_barycenter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    Set.Infinite {A : AffineSubspace ℝ E |
      (A : Set E).Nonempty ∧ Module.finrank ℝ A.direction = k ∧ Convex.barycenter K ∈ A ∧
        sectionCentroid k (K ∩ (A : Set E)) = Convex.barycenter K} := by
  set p := Convex.barycenter K
  set S_aff := {A : AffineSubspace ℝ E |
    (A : Set E).Nonempty ∧ Module.finrank ℝ A.direction = k ∧ p ∈ A ∧
      sectionCentroid k (K ∩ (A : Set E)) = p}
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F_dir : Finset (Submodule ℝ E) := hfin.toFinset.image AffineSubspace.direction
  have hF_dim : ∀ W ∈ F_dir, Module.finrank ℝ W = k := by
    intro W hW
    obtain ⟨A, hA_mem, rfl⟩ := Finset.mem_image.mp hW
    exact (hfin.mem_toFinset.mp hA_mem).2.1
  obtain ⟨U, hU_dim, hU_avoid⟩ := exists_subspace_succ_not_containing_finset hk1 hk2 F_dir hF_dim
  let K₀ : Set E := (-p) +ᵥ K
  have hK₀_cpt : IsCompact K₀ := hK_cpt.vadd (-p)
  have hK₀_conv : Convex ℝ K₀ := hK_conv.translate (-p)
  have hp_int : p ∈ interior K := barycenter_mem_interior hK_cpt hK_conv hK_int
  have h0_int : (0 : E) ∈ interior K₀ := zero_mem_interior_neg_vadd hp_int
  set KU : Set U := (Subtype.val : U → E) ⁻¹' K₀
  have hKU_cpt : IsCompact KU := isometry_subtype_coe.isClosedEmbedding.isCompact_preimage hK₀_cpt
  have hKU_conv : Convex ℝ KU := hK₀_conv.linear_preimage U.subtype
  have h0_KU : (0 : U) ∈ interior KU :=
    preimage_interior_subset_interior_preimage continuous_subtype_val h0_int
  have hposU : 0 < Module.finrank ℝ U := by omega
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hposU
  obtain ⟨HU, hHU_hyp, h0_HU, hc_HU⟩ :=
    exists_hyperplane_through_point_sectionCentroid_eq hKU_cpt hKU_conv h0_KU
  let W_sub : Submodule ℝ U := HU.direction
  have hHU_coe : (HU : Set U) = (W_sub : Set U) := by
    ext u
    rw [SetLike.mem_coe, SetLike.mem_coe]
    constructor
    · intro hu; simpa [vsub_eq_sub] using HU.vsub_mem_direction hu h0_HU
    · intro hu; simpa using AffineSubspace.vadd_mem_of_mem_direction hu h0_HU
  have hW_sub_dim : Module.finrank ℝ W_sub = k := by
    have hd := (isAffineHyperplane_iff.mp hHU_hyp).2.2
    have hd_dir : W_sub = HU.direction := rfl
    rw [← hd_dir, hU_dim] at hd
    omega
  let W : Submodule ℝ E := W_sub.map U.subtype
  have hW_dim : Module.finrank ℝ W = k := by
    rw [Submodule.finrank_map_subtype_eq, hW_sub_dim]
  have hWU : W ≤ U := Submodule.map_subtype_le U W_sub
  have hc_W0 : sectionCentroid k (K₀ ∩ (W : Set E)) = 0 := by
    rw [hHU_coe, hU_dim, Nat.add_sub_cancel, sectionCentroid_inter_submodule hW_sub_dim KU] at hc_HU
    let eWW : W_sub ≃ₗᵢ[ℝ] W :=
      { toFun := fun v ↦ ⟨(v.1 : E), ⟨v.1, v.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨(y : E), hWU y.2⟩, by
          obtain ⟨u, huW, huE⟩ := y.2
          have : u = ⟨(y : E), hWU y.2⟩ := Subtype.ext huE
          rwa [← this]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
    have himg_S : eWW '' ((Subtype.val : W_sub → U) ⁻¹' KU) = (Subtype.val : W → E) ⁻¹' K₀ := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hy; exact ⟨eWW.symm y, hy, eWW.apply_symm_apply y⟩
    have hbary_zero : Convex.barycenter ((Subtype.val : W_sub → U) ⁻¹' KU) = 0 :=
      Subtype.ext hc_HU
    have hmap_vol : Measure.map eWW (volume : Measure W_sub) = volume :=
      eWW.measurePreserving.map_eq
    have hemb_W : MeasurableEmbedding (eWW : W_sub → W) :=
      eWW.toHomeomorph.measurableEmbedding
    have himg_bary : Convex.barycenter (eWW '' ((Subtype.val : W_sub → U) ⁻¹' KU)) =
        eWW (Convex.barycenter ((Subtype.val : W_sub → U) ⁻¹' KU)) := by
      have hmeas_pre : MeasurableSet ((Subtype.val : W_sub → U) ⁻¹' KU) :=
        (isometry_subtype_coe.isClosedEmbedding.isCompact_preimage hKU_cpt).measurableSet
      have hvol : (volume : Measure W).real (eWW '' ((Subtype.val : W_sub → U) ⁻¹' KU)) =
          (volume : Measure W_sub).real ((Subtype.val : W_sub → U) ⁻¹' KU) := by
        rw [← hmap_vol, Measure.real, Measure.real,
          Measure.map_apply eWW.continuous.measurable (hemb_W.measurableSet_image.mpr hmeas_pre),
          Set.preimage_image_eq _ eWW.injective]
      have hint_eq : (∫ x in eWW '' ((Subtype.val : W_sub → U) ⁻¹' KU), x ∂(volume : Measure W)) =
          ∫ x in ((Subtype.val : W_sub → U) ⁻¹' KU), eWW x ∂(volume : Measure W_sub) := by
        rw [← hmap_vol, hemb_W.setIntegral_map, Set.preimage_image_eq _ eWW.injective]
      have hcomm : ∫ x in (Subtype.val : W_sub → U) ⁻¹' KU, eWW x =
          eWW (∫ x in (Subtype.val : W_sub → U) ⁻¹' KU, x) := by
        by_cases hi : IntegrableOn (fun x : W_sub ↦ x) ((Subtype.val : W_sub → U) ⁻¹' KU)
        · exact eWW.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
        · have hei : ¬ IntegrableOn (fun x : W_sub ↦ eWW x)
              ((Subtype.val : W_sub → U) ⁻¹' KU) := fun h ↦
            hi (by simpa [IntegrableOn] using
              eWW.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h)
          rw [integral_undef hei, integral_undef hi, map_zero]
      rw [Convex.barycenter_def, Convex.barycenter_def, hvol, hint_eq, hcomm, map_smul]
    rw [sectionCentroid_inter_submodule hW_dim K₀, ← himg_S, himg_bary, hbary_zero, map_zero,
      Submodule.coe_zero]
  let A : AffineSubspace ℝ E := p +ᵥ W.toAffineSubspace
  have hpA : p ∈ A := by
    change p ∈ (A : Set E)
    rw [AffineSubspace.coe_pointwise_vadd]
    exact ⟨0, Submodule.zero_mem W, by simp⟩
  have hA_dir : A.direction = W := by
    rw [AffineSubspace.pointwise_vadd_direction, Submodule.toAffineSubspace_direction]
  have hA_mem : A ∈ S_aff := by
    refine ⟨⟨p, hpA⟩, ?_, hpA, ?_⟩
    · rw [hA_dir, hW_dim]
    · exact sectionCentroid_inter_vadd_submodule hW_dim hK_cpt hK_conv hp_int hc_W0
  have hW_mem : W ∈ F_dir := by
    rw [← hA_dir]
    exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hA_mem)
  exact hU_avoid W hW_mem hWU

end GrunbaumExistence

end Papers.arxiv_2404_15188
