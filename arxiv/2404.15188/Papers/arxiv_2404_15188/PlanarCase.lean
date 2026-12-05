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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Planar Three-Chord Theorem and Grünbaum's Problem in Dimension Two

This module proves that the centroid of every planar convex body $K \subset \mathbb{R}^2$ with
nonempty interior bisects at least three distinct chords of $K$, yielding $3 \le \mu(K)$,
$3 \le \mu(2)$, and a positive answer to Grünbaum's problem in $\mathbb{R}^2$, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2404_15188.circleMap2D`
- `Papers.arxiv_2404_15188.circleMap2D_def`
- `Papers.arxiv_2404_15188.circleMap2D_apply_zero`
- `Papers.arxiv_2404_15188.circleMap2D_apply_one`
- `Papers.arxiv_2404_15188.continuous_circleMap2D`
- `Papers.arxiv_2404_15188.circleMap2D_add_pi`
- `Papers.arxiv_2404_15188.circleMap2D_add_two_pi`
- `Papers.arxiv_2404_15188.planar_three_bisected_chords`
- `Papers.arxiv_2404_15188.three_le_loewnerSectionCount_two`
- `Papers.arxiv_2404_15188.three_le_loewnerMin_two`
- `Papers.arxiv_2404_15188.grunbaumProblem_two`

## Source correspondence

- Section 3 (`main.tex` lines 178–192): planar chord-bisection proof (`circleMap2D`,
  `planar_three_bisected_chords`, `three_le_loewnerSectionCount_two`, `three_le_loewnerMin_two`,
  `grunbaumProblem_two`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_15188

open MeasureTheory Metric Set Filter Module PaperLib
open scoped Pointwise RealInnerProductSpace Topology ENNReal

section PlanarCase

/-- Standard unit-circle parametrization $\theta \mapsto (\cos\theta, \sin\theta)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleMap2D (θ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ⟩

/-- Definitional unfolding of `circleMap2D`. -/
theorem circleMap2D_def (θ : ℝ) :
    (circleMap2D θ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rfl

/-- First coordinate of `circleMap2D θ`. -/
@[simp, grind =]
theorem circleMap2D_apply_zero (θ : ℝ) :
    (circleMap2D θ : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos θ := by rfl

/-- Second coordinate of `circleMap2D θ`. -/
@[simp, grind =]
theorem circleMap2D_apply_one (θ : ℝ) :
    (circleMap2D θ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin θ := by rfl

/-- Continuity of `circleMap2D`. -/
theorem continuous_circleMap2D : Continuous circleMap2D := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Antipodal shift identity: `circleMap2D (θ + π) = -circleMap2D θ`. -/
theorem circleMap2D_add_pi (θ : ℝ) : circleMap2D (θ + Real.pi) = -circleMap2D θ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Periodicity of `circleMap2D` with period `2 * π`. -/
theorem circleMap2D_add_two_pi (θ : ℝ) : circleMap2D (θ + 2 * Real.pi) = circleMap2D θ := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]

/-- Integration over `S¹ = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` against `volume.toSphere`
equals the angular integral `∫ θ in 0..(2 * π)` along `circleMap2D`. -/
private lemma integral_toSphere_fin_two_eq_intervalIntegral
    {h : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hh : Continuous h) :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        h u ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap2D θ) := by
  rw [MeasureTheory.integral_toSphere_fin_succ_of_continuous 0 hh]
  let pos0 : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg0 : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hS0_univ : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = {pos0, neg0} := by
    ext η
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    have hsq := congrArg (· ^ 2) (norm_eq_of_mem_sphere η)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow,
      sq_eq_one_iff] at hsq
    rcases hsq with h1 | h1
    · left; apply Subtype.ext; ext i; fin_cases i; simpa [pos0] using h1
    · right; apply Subtype.ext; ext i; fin_cases i; simpa [neg0] using h1
  have hne_pn : pos0 ≠ neg0 := fun heq ↦ by
    have h0 := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ u.1 0) heq
    simp [pos0, neg0] at h0; linarith
  have hsym_S0 : (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {pos0} = 1 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {neg0} = 1 := by
    have htot := MeasureTheory.toSphere_real_univ_fin_one
    rw [Measure.real, hS0_univ, Set.insert_eq,
      measure_union (Set.disjoint_singleton.mpr hne_pn) (measurableSet_singleton neg0)] at htot
    let negEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearIsometryEquiv.neg ℝ
    have hmap_neg : (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.map
        negEquiv.unitSphereEquiv = (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere := by
      rw [show (negEquiv.unitSphereEquiv : _ → _) =
          Subtype.map negEquiv (fun x hx ↦ by simpa using hx) from
        funext fun _ ↦ Subtype.ext (by simp),
        negEquiv.map_toSphere _, negEquiv.measurePreserving.map_eq]
    have heq_m : (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {pos0} =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {neg0} := by
      nth_rw 2 [← hmap_neg]
      rw [Measure.map_apply negEquiv.isometry_unitSphereEquiv.continuous.measurable
        (measurableSet_singleton neg0)]
      congr 1; ext η
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply, negEquiv, neg0, pos0]
      change (η : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 ↔
        -(η : EuclideanSpace ℝ (Fin 1)) = -EuclideanSpace.single 0 1
      exact neg_inj.symm
    have hfin1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {pos0} ≠ ⊤ :=
      measure_ne_top _ _
    have h2 : ((volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {pos0}).toReal = 1 := by
      rw [← heq_m, ENNReal.toReal_add hfin1 hfin1] at htot
      linarith
    have hm1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere {pos0} = 1 := by
      rw [← ENNReal.ofReal_toReal hfin1, h2, ENNReal.ofReal_one]
    exact ⟨hm1, heq_m.symm.trans hm1⟩
  have hS0_eval : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ,
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, f η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) = f pos0 + f neg0 := fun f ↦ by
    rw [← setIntegral_univ, hS0_univ, Set.insert_eq,
      setIntegral_union (Set.disjoint_singleton.mpr hne_pn) (measurableSet_singleton neg0)
        integrableOn_singleton integrableOn_singleton,
      integral_singleton, integral_singleton]
    simp [Measure.real, hsym_S0.1, hsym_S0.2]
  have hslice_pos : ∀ s : ℝ, MeasureTheory.sphereSlice pos0 s = circleMap2D s := fun s ↦ by
    apply Subtype.ext; ext i; fin_cases i
    · change (MeasureTheory.sphereSlice pos0 s : EuclideanSpace ℝ (Fin 2)) (0 : Fin 1).castSucc =
        (circleMap2D s : EuclideanSpace ℝ (Fin 2)) 0
      rw [MeasureTheory.sphereSlice_castSucc, circleMap2D_apply_zero]
      simp [pos0]
    · change (MeasureTheory.sphereSlice pos0 s : EuclideanSpace ℝ (Fin 2)) (Fin.last 1) =
        (circleMap2D s : EuclideanSpace ℝ (Fin 2)) 1
      rw [MeasureTheory.sphereSlice_last, circleMap2D_apply_one]
  have hslice_neg : ∀ s : ℝ, MeasureTheory.sphereSlice neg0 s =
      circleMap2D (Real.pi - s) := fun s ↦ by
    apply Subtype.ext; ext i; fin_cases i
    · change (MeasureTheory.sphereSlice neg0 s : EuclideanSpace ℝ (Fin 2)) (0 : Fin 1).castSucc =
        (circleMap2D (Real.pi - s) : EuclideanSpace ℝ (Fin 2)) 0
      rw [MeasureTheory.sphereSlice_castSucc, circleMap2D_apply_zero, Real.cos_pi_sub]
      simp [neg0]
    · change (MeasureTheory.sphereSlice neg0 s : EuclideanSpace ℝ (Fin 2)) (Fin.last 1) =
        (circleMap2D (Real.pi - s) : EuclideanSpace ℝ (Fin 2)) 1
      rw [MeasureTheory.sphereSlice_last, circleMap2D_apply_one, Real.sin_pi_sub]
  simp_rw [pow_zero, one_smul, hS0_eval, hslice_pos, hslice_neg]
  have hcont_hc : Continuous (fun θ : ℝ ↦ h (circleMap2D θ)) := hh.comp continuous_circleMap2D
  have hcont_sub : Continuous (fun s : ℝ ↦ h (circleMap2D (Real.pi - s))) :=
    hcont_hc.comp (continuous_const.sub continuous_id)
  have hper : Function.Periodic (fun θ : ℝ ↦ h (circleMap2D θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg h (circleMap2D_add_two_pi θ)
  rw [intervalIntegral.integral_add
    (hcont_hc.intervalIntegrable _ _)
    (hcont_sub.intervalIntegrable _ _)]
  have hsub_pi : (∫ s in (-Real.pi / 2)..(Real.pi / 2), h (circleMap2D (Real.pi - s))) =
      ∫ u in (Real.pi / 2)..(3 * Real.pi / 2), h (circleMap2D u) := by
    change (∫ s in (-Real.pi / 2)..(Real.pi / 2),
      (fun u ↦ h (circleMap2D u)) (Real.pi - s)) = _
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ h (circleMap2D u)) Real.pi]
    congr 1 <;> ring
  rw [hsub_pi, intervalIntegral.integral_add_adjacent_intervals
    (hcont_hc.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
    (hcont_hc.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
  have hlen : (3 * Real.pi / 2 : ℝ) = -Real.pi / 2 + 2 * Real.pi := by ring
  rw [hlen]
  exact (hper.intervalIntegral_add_eq (-Real.pi / 2) 0).trans (by rw [zero_add])

/-- Orthogonal unit normal $(\sin\theta, -\cos\theta) \in S^1$ whose orthogonal complement in
$\mathbb{R}^2$ is spanned by `circleMap2D θ = (cos θ, sin θ)`. -/
private noncomputable def normalMap2D (θ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  circleMap2D (θ - Real.pi / 2)

private lemma orthogonal_normalMap2D (θ : ℝ) :
    (ℝ ∙ (normalMap2D θ : EuclideanSpace ℝ (Fin 2)))ᗮ =
      (ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))) := by
  have horth : ⟪(circleMap2D θ : EuclideanSpace ℝ (Fin 2)),
      (normalMap2D θ : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [normalMap2D, circleMap2D_apply_zero, circleMap2D_apply_one,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, RCLike.inner_apply, conj_trivial]
    ring
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact horth
  · rw [finrank_orthogonal_unitSphere, finrank_euclideanSpace_fin,
      finrank_span_singleton (fun h0 ↦ by
        have h1 := norm_eq_of_mem_sphere (circleMap2D θ)
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1)]

/-- In $\mathbb{R}^2$, for a compact convex body $K$ containing $0$ in its interior, the 1D
centroid of the chord $K \cap (\mathbb{R} \cdot u(\theta))$ equals `0` whenever
$\rho_K(u(\theta)) = \rho_K(u(\theta + \pi))$. -/
private lemma chord_centroid_eq_zero_of_radialFun_eq
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K) {θ : ℝ}
    (hρ : Convex.radialFun K (circleMap2D θ : EuclideanSpace ℝ (Fin 2)) =
      Convex.radialFun K (circleMap2D (θ + Real.pi) : EuclideanSpace ℝ (Fin 2))) :
    sectionCentroid 1 (K ∩ ((ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))) : Set _)) = 0 := by
  have hstar : Convex.IsStarBody K := Convex.isStarBody_of_isCompact_convex hK_cpt hK_conv h0_int
  set u := (circleMap2D θ : EuclideanSpace ℝ (Fin 2))
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ u
  have hsec_eq : K ∩ (W : Set _) =
      Convex.hyperplaneSection (normalMap2D θ : EuclideanSpace ℝ (Fin 2)) K := by
    rw [Convex.hyperplaneSection_def, orthogonal_normalMap2D]
  have hpos_sec : 0 < μHE[1].real
      (Convex.hyperplaneSection (normalMap2D θ : EuclideanSpace ℝ (Fin 2)) K) := by
    have hdimN : Module.finrank ℝ (ℝ ∙ (normalMap2D θ : EuclideanSpace ℝ (Fin 2)))ᗮ = 1 := by
      rw [finrank_orthogonal_unitSphere, finrank_euclideanSpace_fin]
    rw [Convex.hyperplaneSection_def]
    exact euclideanHausdorffMeasure_real_inter_submodule_pos hdimN hK_cpt hK_conv h0_int
  rw [hsec_eq]
  apply ext_inner_right ℝ
  intro y
  have hpol := hyperplaneSection_centroid_inner_eq_polar
    (by rw [finrank_euclideanSpace_fin] : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    hK_cpt hstar.starConvex (normalMap2D θ) y
  rw [finrank_euclideanSpace_fin] at hpol
  set W' := (ℝ ∙ (normalMap2D θ : EuclideanSpace ℝ (Fin 2)))ᗮ
  have hneg_eq : (circleMap2D (θ + Real.pi) : EuclideanSpace ℝ (Fin 2)) = -u :=
    congrArg Subtype.val (circleMap2D_add_pi θ)
  have hρ_neg : Convex.radialFun K (-u) = Convex.radialFun K u := by rw [← hneg_eq, hρ]
  have hint_zero : (∫ v : sphere (0 : W') 1,
      ⟪(v.1 : EuclideanSpace ℝ (Fin 2)), y⟫ * Convex.radialFun K (v.1 : _) ^ 2
        ∂(volume : Measure W').toSphere) = 0 := by
    let negW : W' ≃ₗᵢ[ℝ] W' := LinearIsometryEquiv.neg ℝ
    have hmap_neg : (volume : Measure W').toSphere.map negW.unitSphereEquiv =
        (volume : Measure W').toSphere := by
      rw [show (negW.unitSphereEquiv : _ → _) = Subtype.map negW (fun x hx ↦ by simpa using hx) from
        funext fun _ ↦ Subtype.ext (by simp),
        negW.map_toSphere _, negW.measurePreserving.map_eq]
    have hemb_neg : MeasurableEmbedding negW.unitSphereEquiv := by
      rw [show (negW.unitSphereEquiv : _ → _) = negW.unitSphereIsometryEquiv.toHomeomorph from
        funext fun _ ↦ Subtype.ext (by simp)]
      exact negW.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
    have hself : (∫ v : sphere (0 : W') 1,
          ⟪(v.1 : EuclideanSpace ℝ (Fin 2)), y⟫ * Convex.radialFun K (v.1 : _) ^ 2
            ∂(volume : Measure W').toSphere) =
        -(∫ v : sphere (0 : W') 1,
          ⟪(v.1 : EuclideanSpace ℝ (Fin 2)), y⟫ * Convex.radialFun K (v.1 : _) ^ 2
            ∂(volume : Measure W').toSphere) := by
      conv_lhs => rw [← hmap_neg, hemb_neg.integral_map]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      have hv_span : (v.1 : EuclideanSpace ℝ (Fin 2)) ∈ ℝ ∙ u := by
        rw [← orthogonal_normalMap2D]; exact v.1.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
      have hu_norm : ‖u‖ = 1 := norm_eq_of_mem_sphere (circleMap2D θ)
      have hv_norm : ‖(v.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [Submodule.norm_coe]
      have hc_abs : |c| = 1 := by
        have h1 : ‖c • u‖ = 1 := by rwa [hc]
        simpa [norm_smul, hu_norm] using h1
      have hρ_v : Convex.radialFun K (-(v.1 : EuclideanSpace ℝ (Fin 2))) =
          Convex.radialFun K (v.1 : EuclideanSpace ℝ (Fin 2)) := by
        rcases abs_eq (zero_le_one' ℝ) |>.mp hc_abs with rfl | rfl
        · rw [← hc, one_smul, hρ_neg]
        · rw [← hc, neg_one_smul, neg_neg, hρ_neg]
      have hneg_val : ((negW.unitSphereEquiv v : sphere (0 : W') 1).1 :
          EuclideanSpace ℝ (Fin 2)) = -(v.1 : EuclideanSpace ℝ (Fin 2)) := by
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        rfl
      rw [hneg_val, inner_neg_left, hρ_v, neg_mul]
    linarith
  rw [hint_zero, mul_zero] at hpol
  simpa [inner_zero_left] using (mul_eq_zero.mp hpol).resolve_left hpos_sec.ne'

/-- Auxiliary Sturm–Hurwitz 1D lemma: if $f : \mathbb{R} \to \mathbb{R}$ is continuous, satisfies
$f(\theta + \pi) = -f(\theta)$ for all $\theta \in \mathbb{R}$, and is orthogonal to $\cos\theta$
and $\sin\theta$ on $[0, \pi]$, then $f$ has at least three distinct zeros in $[0, \pi)$. -/
private lemma exists_three_zeros_in_Ico_pi_of_antiperiodic_ortho
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_anti : ∀ θ : ℝ, f (θ + Real.pi) = -f θ)
    (hcos : ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.cos θ = 0)
    (hsin : ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ = 0) :
    ∃ θ₁ θ₂ θ₃ : ℝ,
      0 ≤ θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < Real.pi ∧
      f θ₁ = 0 ∧ f θ₂ = 0 ∧ f θ₃ = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hortho_shift : ∀ α : ℝ,
      ∫ θ in α..(α + Real.pi), f θ * Real.sin (θ - α) = 0 := fun α ↦ by
    have hper : Function.Periodic (fun θ : ℝ ↦ f θ * Real.sin (θ - α)) Real.pi := fun θ ↦ by
      dsimp only
      rw [hf_anti θ, show θ + Real.pi - α = (θ - α) + Real.pi by ring, Real.sin_add_pi,
        neg_mul_neg]
    rw [hper.intervalIntegral_add_eq α 0, zero_add]
    have hexp : (fun θ : ℝ ↦ f θ * Real.sin (θ - α)) = fun θ ↦
        Real.cos α * (f θ * Real.sin θ) - Real.sin α * (f θ * Real.cos θ) := by
      ext θ; rw [Real.sin_sub]; ring
    have hc1 : IntervalIntegrable (fun θ ↦ Real.cos α * (f θ * Real.sin θ)) volume 0 Real.pi :=
      ((hf_cont.mul Real.continuous_sin).const_mul _).intervalIntegrable 0 Real.pi
    have hc2 : IntervalIntegrable (fun θ ↦ Real.sin α * (f θ * Real.cos θ)) volume 0 Real.pi :=
      ((hf_cont.mul Real.continuous_cos).const_mul _).intervalIntegrable 0 Real.pi
    rw [hexp, intervalIntegral.integral_sub hc1 hc2]
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos α * (f θ * Real.sin θ)) =
        Real.cos α * (∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ) :=
      intervalIntegral.integral_const_mul _ _
    have h2 : (∫ θ in (0 : ℝ)..Real.pi, Real.sin α * (f θ * Real.cos θ)) =
        Real.sin α * (∫ θ in (0 : ℝ)..Real.pi, f θ * Real.cos θ) :=
      intervalIntegral.integral_const_mul _ _
    rw [hsin, mul_zero] at h1
    rw [hcos, mul_zero] at h2
    linarith [h1, h2]
  have hint_pos_of_nonneg_pos : ∀ {a b c : ℝ} {g : ℝ → ℝ},
      Continuous g → a < c → c < b → (∀ x ∈ Icc a b, 0 ≤ g x) → 0 < g c →
      0 < ∫ x in a..b, g x := by
    intro a b c g hg hac hcb hnn hgc
    have hab : a ≤ b := (hac.trans hcb).le
    rw [intervalIntegral.integral_of_le hab]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := c)) (g c / 2)
      (half_pos hgc)
    let r := min (δ / 2) (min (c - a) (b - c) / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (lt_min (sub_pos.mpr hac)
      (sub_pos.mpr hcb)))
    have hsub : Ioo (c - r) (c + r) ⊆ Ioc a b := fun x hx ↦ by
      have hr1 : r ≤ (c - a) / 2 := (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
      have hr2 : r ≤ (b - c) / 2 := (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc (0 : ℝ) < (g c / 2) * (2 * r) := by positivity
      _ = ∫ _ in Ioo (c - r) (c + r), (g c / 2) := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith : c - r ≤ c + r),
            smul_eq_mul]
          ring
      _ ≤ ∫ x in Ioo (c - r) (c + r), g x := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hg.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
              (hsub.trans Ioc_subset_Icc_self)) measurableSet_Ioo fun x hx ↦ ?_
          have hdist : dist x c < δ := by
            rw [Real.dist_eq, abs_lt]
            have hr_δ : r ≤ δ / 2 := min_le_left _ _
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hd := abs_lt.mp (by simpa [Real.dist_eq] using hδ_ball hdist)
          linarith [hd.1]
      _ ≤ ∫ x in Ioc a b, g x := by
          refine setIntegral_mono_set
            (hg.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
            ((ae_restrict_iff' measurableSet_Ioc).mpr
              (ae_of_all _ fun x hx ↦ hnn x (Ioc_subset_Icc_self hx)))
            (ae_of_all _ hsub)
  have hsame_sign_on_Ioo : ∀ {a b : ℝ}, a < b → (∀ x ∈ Ioo a b, f x ≠ 0) →
      ∀ x ∈ Ioo a b, 0 < f ((a + b) / 2) * f x := by
    intro a b hab hnz x hx
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq0 | hneg
    · rcases mul_eq_zero.mp heq0 with hm0 | hx0
      · exact hnz _ hmid hm0
      · exact hnz x hx hx0
    · let u := min ((a + b) / 2) x
      let v := max ((a + b) / 2) x
      have huv : u ≤ v := min_le_max
      have hu_mem : u ∈ Ioo a b := by
        dsimp [u]
        rcases le_total ((a + b) / 2) x with h1 | h1
        · rwa [min_eq_left h1]
        · rwa [min_eq_right h1]
      have hv_mem : v ∈ Ioo a b := by
        dsimp [v]
        rcases le_total ((a + b) / 2) x with h1 | h1
        · rwa [max_eq_right h1]
        · rwa [max_eq_left h1]
      have hprod_uv : f u * f v < 0 := by
        dsimp [u, v]
        rcases le_total ((a + b) / 2) x with h1 | h1
        · rwa [min_eq_left h1, max_eq_right h1]
        · rwa [min_eq_right h1, max_eq_left h1, mul_comm]
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (f u) (f v) := by
        rcases lt_or_gt_of_ne (hnz u hu_mem) with hfu | hfu
        · have hfv : 0 < f v := by nlinarith
          rw [Set.uIcc_of_le (by linarith)]; exact ⟨hfu.le, hfv.le⟩
        · have hfv : f v < 0 := by nlinarith
          rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hfv.le, hfu.le⟩
      obtain ⟨z, hz_mem, fz0⟩ := intermediate_value_uIcc (hf_cont.continuousOn) h0_mem
      rw [Set.uIcc_of_le huv] at hz_mem
      exact hnz z ⟨lt_of_lt_of_le hu_mem.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hv_mem.2⟩ fz0
  by_contra hno3
  have hex1 : ∃ r₁ ∈ Ico (0 : ℝ) Real.pi, f r₁ = 0 := by
    by_cases hf0 : f 0 = 0
    · exact ⟨0, ⟨le_rfl, hpi⟩, hf0⟩
    · have hfpi : f Real.pi = -f 0 := by simpa using hf_anti 0
      have h0_in : (0 : ℝ) ∈ Set.uIcc (f 0) (f Real.pi) := by
        rw [hfpi]
        rcases lt_or_gt_of_ne hf0 with hlt | hgt
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hlt.le, by linarith⟩
        · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith, hgt.le⟩
      obtain ⟨z, hz, fz0⟩ := intermediate_value_uIcc hf_cont.continuousOn h0_in
      rw [Set.uIcc_of_le hpi.le] at hz
      have hz_lt : z < Real.pi := lt_of_le_of_ne hz.2 fun hEq ↦ by
        rw [hEq, hfpi, neg_eq_zero] at fz0; exact hf0 fz0
      exact ⟨z, ⟨hz.1, hz_lt⟩, fz0⟩
  obtain ⟨r₁, hr₁, hfr₁⟩ := hex1
  have hex2 : ∃ r₂ ∈ Ico (0 : ℝ) Real.pi, r₂ ≠ r₁ ∧ f r₂ = 0 := by
    by_contra! hall1
    have hnz : ∀ θ ∈ Ioo r₁ (r₁ + Real.pi), f θ ≠ 0 := by
      intro θ hθ hfθ
      rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
      · have hmem : θ ∈ Ico (0 : ℝ) Real.pi := ⟨hr₁.1.trans hθ.1.le, hlt⟩
        exact (ne_of_gt hθ.1) (by by_contra hne; exact hall1 θ hmem hne hfθ)
      · have hr₁_pos : 0 < r₁ := by linarith [hθ.2]
        have hf0 : f 0 = 0 := by
          have := hf_anti 0; rw [zero_add, hfθ] at this; linarith
        exact hall1 0 ⟨le_rfl, hpi⟩ hr₁_pos.ne hf0
      · have hsub_mem : θ - Real.pi ∈ Ico (0 : ℝ) Real.pi :=
          ⟨by linarith, by linarith [hθ.2, hr₁.2]⟩
        have hsub_ne : θ - Real.pi ≠ r₁ := by linarith [hθ.2]
        have hf_sub : f (θ - Real.pi) = 0 := by
          have := hf_anti (θ - Real.pi)
          rw [sub_add_cancel, hfθ] at this; linarith
        exact hall1 (θ - Real.pi) hsub_mem hsub_ne hf_sub
    let mid := (r₁ + (r₁ + Real.pi)) / 2
    have hmid_in : mid ∈ Ioo r₁ (r₁ + Real.pi) :=
      ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    let sgn : ℝ := if 0 < f mid then 1 else -1
    have hsgn_pos : 0 < sgn * f mid := by
      dsimp [sgn]; split_ifs with hp
      · linarith
      · have hneg : f mid < 0 := lt_of_le_of_ne (not_lt.mp hp) (hnz mid hmid_in)
        linarith
    let G : ℝ → ℝ := fun θ ↦ sgn * (f θ * Real.sin (θ - r₁))
    have hG_nn : ∀ θ ∈ Icc r₁ (r₁ + Real.pi), 0 ≤ G θ := fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ.1 with rfl | h1
      · simp [G]
      · rcases eq_or_lt_of_le hθ.2 with rfl | h2
        · simp [G]
        · have hpos_f : 0 < f mid * f θ := hsame_sign_on_Ioo (by linarith) hnz θ ⟨h1, h2⟩
          have hsf : 0 < sgn * f θ := by
            dsimp [sgn] at hsgn_pos ⊢
            split_ifs at hsgn_pos ⊢ <;> nlinarith
          have hsin_p : 0 < Real.sin (θ - r₁) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          dsimp [G]; nlinarith
    have hG_mid : 0 < G mid := by
      have hsin_m : 0 < Real.sin (mid - r₁) := by
        rw [show mid - r₁ = Real.pi / 2 by dsimp [mid]; ring, Real.sin_pi_div_two]
        exact one_pos
      dsimp [G]; nlinarith
    have hG_cont : Continuous G :=
      continuous_const.mul (hf_cont.mul (Real.continuous_sin.comp (continuous_id.sub
        continuous_const)))
    have hint_pos := hint_pos_of_nonneg_pos hG_cont hmid_in.1 hmid_in.2 hG_nn hG_mid
    have hint_zero : ∫ θ in r₁..(r₁ + Real.pi), G θ = 0 := by
      change ∫ θ in r₁..(r₁ + Real.pi), sgn * (f θ * Real.sin (θ - r₁)) = 0
      rw [intervalIntegral.integral_const_mul, hortho_shift r₁, mul_zero]
    linarith [hint_pos, hint_zero]
  obtain ⟨r₂', hr₂', hne12, hfr₂'⟩ := hex2
  let a := min r₁ r₂'
  let b := max r₁ r₂'
  have ha_mem : a ∈ Ico (0 : ℝ) Real.pi := by
    dsimp [a]
    rcases le_total r₁ r₂' with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hb_mem : b ∈ Ico (0 : ℝ) Real.pi := by
    dsimp [b]
    rcases le_total r₁ r₂' with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hab : a < b := by
    dsimp [a, b]
    rcases lt_or_gt_of_ne hne12.symm with h | h
    · rwa [min_eq_left h.le, max_eq_right h.le]
    · rwa [min_eq_right h.le, max_eq_left h.le]
  have hfa : f a = 0 := by
    dsimp [a]
    rcases le_total r₁ r₂' with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hfb : f b = 0 := by
    dsimp [b]
    rcases le_total r₁ r₂' with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hall2 : ∀ θ ∈ Ico (0 : ℝ) Real.pi, f θ = 0 → θ = a ∨ θ = b := by
    intro θ hθ hfθ
    by_contra! hne
    rcases lt_trichotomy θ a with h1 | rfl | h1
    · exact hno3 ⟨θ, a, b, hθ.1, h1, hab, hb_mem.2, hfθ, hfa, hfb⟩
    · exact hne.1 rfl
    · rcases lt_trichotomy θ b with h2 | rfl | h2
      · exact hno3 ⟨a, θ, b, ha_mem.1, h1, h2, hb_mem.2, hfa, hfθ, hfb⟩
      · exact hne.2 rfl
      · exact hno3 ⟨a, b, θ, ha_mem.1, hab, h2, hθ.2, hfa, hfb, hfθ⟩
  have hnz_J1 : ∀ θ ∈ Ioo a b, f θ ≠ 0 := fun θ hθ hfθ ↦ by
    rcases hall2 θ ⟨ha_mem.1.trans hθ.1.le, hθ.2.trans hb_mem.2⟩ hfθ with rfl | rfl
    · exact lt_irrefl _ hθ.1
    · exact lt_irrefl _ hθ.2
  have hnz_J2 : ∀ θ ∈ Ioo b (a + Real.pi), f θ ≠ 0 := fun θ hθ hfθ ↦ by
    rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
    · rcases hall2 θ ⟨(ha_mem.1.trans hab.le).trans hθ.1.le, hlt⟩ hfθ with rfl | rfl
      · linarith [hθ.1]
      · exact lt_irrefl _ hθ.1
    · have ha_pos : 0 < a := by linarith [hθ.2]
      have hf0 : f 0 = 0 := by have := hf_anti 0; rw [zero_add, hfθ] at this; linarith
      rcases hall2 0 ⟨le_rfl, hpi⟩ hf0 with h0a | h0b <;> linarith
    · have hsub_mem : θ - Real.pi ∈ Ico (0 : ℝ) Real.pi :=
        ⟨by linarith, by linarith [hθ.2, ha_mem.2]⟩
      have hf_sub : f (θ - Real.pi) = 0 := by
        have := hf_anti (θ - Real.pi); rw [sub_add_cancel, hfθ] at this; linarith
      rcases hall2 (θ - Real.pi) hsub_mem hf_sub with h1 | h2 <;> linarith [hθ.2]
  let m₁ := (a + b) / 2
  let m₂ := (b + (a + Real.pi)) / 2
  have hm₁ : m₁ ∈ Ioo a b := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm₂ : m₂ ∈ Ioo b (a + Real.pi) :=
    ⟨by dsimp [m₂]; linarith [hb_mem.2, ha_mem.1], by dsimp [m₂]; linarith [hb_mem.2, ha_mem.1]⟩
  have hfm₁_ne : f m₁ ≠ 0 := hnz_J1 m₁ hm₁
  have hfm₂_ne : f m₂ ≠ 0 := hnz_J2 m₂ hm₂
  rcases lt_trichotomy (f m₁ * f m₂) 0 with hopp | hzero | hsame
  · let sgn : ℝ := if 0 < f m₂ then 1 else -1
    have hsgn_m₂ : 0 < sgn * f m₂ := by
      dsimp [sgn]; split_ifs with hp; · linarith
      · linarith [lt_of_le_of_ne (not_lt.mp hp) hfm₂_ne]
    have hsgn_m₁ : sgn * f m₁ < 0 := by
      dsimp [sgn] at hsgn_m₂ ⊢; split_ifs at hsgn_m₂ ⊢ <;> nlinarith
    let G : ℝ → ℝ := fun θ ↦ sgn * (f θ * Real.sin (θ - b))
    have hG_nn : ∀ θ ∈ Icc b (b + Real.pi), 0 ≤ G θ := fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ.1 with rfl | h1
      · simp [G]
      · rcases eq_or_lt_of_le hθ.2 with rfl | h2
        · simp [G]
        · rcases lt_trichotomy θ (a + Real.pi) with hlt | rfl | hgt
          · have hp := hsame_sign_on_Ioo (by linarith [hb_mem.2, ha_mem.1]) hnz_J2 θ ⟨h1, hlt⟩
            have hsf : 0 < sgn * f θ := by
              change 0 < f m₂ * f θ at hp
              dsimp [sgn] at hsgn_m₂ ⊢; split_ifs at hsgn_m₂ ⊢ <;> nlinarith
            have hsin_p : 0 < Real.sin (θ - b) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            dsimp [G]; nlinarith
          · have hf_api : f (a + Real.pi) = 0 := by rw [hf_anti a, hfa, neg_zero]
            simp [G, hf_api]
          · have hp := hsame_sign_on_Ioo hab hnz_J1 (θ - Real.pi) ⟨by linarith, by linarith⟩
            change 0 < f m₁ * f (θ - Real.pi) at hp
            have hfθ_eq : f θ = -f (θ - Real.pi) := by
              simpa [sub_add_cancel] using hf_anti (θ - Real.pi)
            have hsf : 0 < sgn * f θ := by
              rw [hfθ_eq]
              dsimp [sgn] at hsgn_m₁ ⊢; split_ifs at hsgn_m₁ ⊢ <;> nlinarith
            have hsin_p : 0 < Real.sin (θ - b) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            dsimp [G]; nlinarith
    have hm₂_in : m₂ ∈ Ioo b (b + Real.pi) := ⟨hm₂.1, hm₂.2.trans (by linarith)⟩
    have hG_m₂ : 0 < G m₂ := by
      have hsin_p : 0 < Real.sin (m₂ - b) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hm₂_in.1]) (by linarith [hm₂_in.2])
      dsimp [G]; nlinarith
    have hG_cont : Continuous G :=
      continuous_const.mul (hf_cont.mul (Real.continuous_sin.comp (continuous_id.sub
        continuous_const)))
    have hint_pos := hint_pos_of_nonneg_pos hG_cont hm₂_in.1 hm₂_in.2 hG_nn hG_m₂
    have hint_zero : ∫ θ in b..(b + Real.pi), G θ = 0 := by
      change ∫ θ in b..(b + Real.pi), sgn * (f θ * Real.sin (θ - b)) = 0
      rw [intervalIntegral.integral_const_mul, hortho_shift b, mul_zero]
    linarith [hint_pos, hint_zero]
  · exact absurd hzero (mul_ne_zero hfm₁_ne hfm₂_ne)
  · let sgn : ℝ := if 0 < f m₁ then 1 else -1
    have hsgn_m₁ : 0 < sgn * f m₁ := by
      dsimp [sgn]; split_ifs with hp; · linarith
      · linarith [lt_of_le_of_ne (not_lt.mp hp) hfm₁_ne]
    have hsgn_m₂ : 0 < sgn * f m₂ := by
      dsimp [sgn] at hsgn_m₁ ⊢; split_ifs at hsgn_m₁ ⊢ <;> nlinarith
    let G : ℝ → ℝ := fun θ ↦ sgn * (f θ * Real.sin (θ - a))
    have hG_nn : ∀ θ ∈ Icc a (a + Real.pi), 0 ≤ G θ := fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ.1 with rfl | h1
      · simp [G]
      · rcases eq_or_lt_of_le hθ.2 with rfl | h2
        · simp [G]
        · rcases lt_trichotomy θ b with hlt | rfl | hgt
          · have hp := hsame_sign_on_Ioo hab hnz_J1 θ ⟨h1, hlt⟩
            change 0 < f m₁ * f θ at hp
            have hsf : 0 < sgn * f θ := by
              dsimp [sgn] at hsgn_m₁ ⊢; split_ifs at hsgn_m₁ ⊢ <;> nlinarith
            have hsin_p : 0 < Real.sin (θ - a) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            dsimp [G]; nlinarith
          · simp [G, hfb]
          · have hp := hsame_sign_on_Ioo (by linarith [hb_mem.2, ha_mem.1]) hnz_J2 θ ⟨hgt, h2⟩
            change 0 < f m₂ * f θ at hp
            have hsf : 0 < sgn * f θ := by
              dsimp [sgn] at hsgn_m₂ ⊢; split_ifs at hsgn_m₂ ⊢ <;> nlinarith
            have hsin_p : 0 < Real.sin (θ - a) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            dsimp [G]; nlinarith
    have hm₁_in : m₁ ∈ Ioo a (a + Real.pi) :=
      ⟨hm₁.1, hm₁.2.trans (by linarith [hb_mem.2, ha_mem.1])⟩
    have hG_m₁ : 0 < G m₁ := by
      have hsin_p : 0 < Real.sin (m₁ - a) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hm₁_in.1]) (by linarith [hm₁_in.2])
      dsimp [G]; nlinarith
    have hG_cont : Continuous G :=
      continuous_const.mul (hf_cont.mul (Real.continuous_sin.comp (continuous_id.sub
        continuous_const)))
    have hint_pos := hint_pos_of_nonneg_pos hG_cont hm₁_in.1 hm₁_in.2 hG_nn hG_m₁
    have hint_zero : ∫ θ in a..(a + Real.pi), G θ = 0 := by
      change ∫ θ in a..(a + Real.pi), sgn * (f θ * Real.sin (θ - a)) = 0
      rw [intervalIntegral.integral_const_mul, hortho_shift a, mul_zero]
    linarith [hint_pos, hint_zero]

/-- **Planar Three-Chord Theorem**: for every planar convex body $K \subset \mathbb{R}^2$ with
nonempty interior and centroid at the origin (`Convex.barycenter K = 0`), there exist three angles
$0 \le \theta_1 < \theta_2 < \theta_3 < \pi$ such that
$\rho_K(u(\theta_i)) = \rho_K(u(\theta_i + \pi))$ and the corresponding three central lines bisect
$K$ (`sectionCentroid 1 (K ∩ (ℝ ∙ u(θᵢ))) = 0`). -/
theorem planar_three_bisected_chords
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) (hbary : Convex.barycenter K = 0) :
    ∃ θ₁ θ₂ θ₃ : ℝ,
      0 ≤ θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < Real.pi ∧
      Convex.radialFun K (circleMap2D θ₁ : EuclideanSpace ℝ (Fin 2)) =
        Convex.radialFun K (circleMap2D (θ₁ + Real.pi) : EuclideanSpace ℝ (Fin 2)) ∧
      Convex.radialFun K (circleMap2D θ₂ : EuclideanSpace ℝ (Fin 2)) =
        Convex.radialFun K (circleMap2D (θ₂ + Real.pi) : EuclideanSpace ℝ (Fin 2)) ∧
      Convex.radialFun K (circleMap2D θ₃ : EuclideanSpace ℝ (Fin 2)) =
        Convex.radialFun K (circleMap2D (θ₃ + Real.pi) : EuclideanSpace ℝ (Fin 2)) ∧
      sectionCentroid 1 (K ∩ ((ℝ ∙ (circleMap2D θ₁ : EuclideanSpace ℝ (Fin 2))) : Set _)) = 0 ∧
      sectionCentroid 1 (K ∩ ((ℝ ∙ (circleMap2D θ₂ : EuclideanSpace ℝ (Fin 2))) : Set _)) = 0 ∧
      sectionCentroid 1 (K ∩ ((ℝ ∙ (circleMap2D θ₃ : EuclideanSpace ℝ (Fin 2))) : Set _)) = 0 := by
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K :=
    hbary ▸ barycenter_mem_interior hK_cpt hK_conv hK_int
  have hstar : Convex.IsStarBody K := Convex.isStarBody_of_isCompact_convex hK_cpt hK_conv h0_int
  let ρ : ℝ → ℝ := fun θ ↦ Convex.radialFun K (circleMap2D θ : EuclideanSpace ℝ (Fin 2))
  have hρ_cont : Continuous ρ := hstar.continuous_radialFun.comp continuous_circleMap2D
  let f : ℝ → ℝ := fun θ ↦ ρ θ ^ 3 - ρ (θ + Real.pi) ^ 3
  have hf_cont : Continuous f :=
    (hρ_cont.pow 3).sub ((hρ_cont.comp (continuous_id.add continuous_const)).pow 3)
  have hf_anti : ∀ θ : ℝ, f (θ + Real.pi) = -f θ := fun θ ↦ by
    dsimp only [f, ρ]
    rw [show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring, circleMap2D_add_two_pi]
    ring
  have hbary_polar := fun (i : Fin 2) ↦
    barycenter_inner_eq_polar hK_cpt hstar.starConvex (EuclideanSpace.single i (1 : ℝ))
  have hm0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ρ θ ^ 3 * Real.cos θ = 0 := by
    have h0 := hbary_polar 0
    rw [hbary, inner_zero_left, mul_zero, finrank_euclideanSpace_fin] at h0
    have h1 : (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪(x : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (1 : ℝ)⟫ *
          Convex.radialFun K (x : EuclideanSpace ℝ (Fin 2)) ^ 3
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 0 := by
      have hne : ((2 : ℝ) + 1)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0.symm).resolve_left hne
    have hfun_cont : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (1 : ℝ)⟫ *
          Convex.radialFun K (x : EuclideanSpace ℝ (Fin 2)) ^ 3) :=
      (continuous_subtype_val.inner continuous_const).mul
        ((continuous_pow 3).comp hstar.continuous_radialFun)
    have h2 := integral_toSphere_fin_two_eq_intervalIntegral hfun_cont
    rw [h1] at h2
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans h2.symm
    dsimp only [ρ]
    have hin : ⟪(circleMap2D θ : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (1 : ℝ)⟫ =
        Real.cos θ := by
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, circleMap2D_apply_zero]
    rw [hin, mul_comm]
  have hm1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ρ θ ^ 3 * Real.sin θ = 0 := by
    have h0 := hbary_polar 1
    rw [hbary, inner_zero_left, mul_zero, finrank_euclideanSpace_fin] at h0
    have h1 : (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪(x : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 (1 : ℝ)⟫ *
          Convex.radialFun K (x : EuclideanSpace ℝ (Fin 2)) ^ 3
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 0 := by
      have hne : ((2 : ℝ) + 1)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0.symm).resolve_left hne
    have hfun_cont : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 (1 : ℝ)⟫ *
          Convex.radialFun K (x : EuclideanSpace ℝ (Fin 2)) ^ 3) :=
      (continuous_subtype_val.inner continuous_const).mul
        ((continuous_pow 3).comp hstar.continuous_radialFun)
    have h2 := integral_toSphere_fin_two_eq_intervalIntegral hfun_cont
    rw [h1] at h2
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans h2.symm
    dsimp only [ρ]
    have hin : ⟪(circleMap2D θ : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 (1 : ℝ)⟫ =
        Real.sin θ := by
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, circleMap2D_apply_one]
    rw [hin, mul_comm]
  have hcos_f : ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.cos θ = 0 := by
    have hc_a : IntervalIntegrable (fun θ ↦ ρ θ ^ 3 * Real.cos θ) volume 0 Real.pi :=
      ((hρ_cont.pow 3).mul Real.continuous_cos).intervalIntegrable 0 Real.pi
    have hc_a2 : IntervalIntegrable (fun θ ↦ ρ θ ^ 3 * Real.cos θ) volume Real.pi (2 * Real.pi) :=
      ((hρ_cont.pow 3).mul Real.continuous_cos).intervalIntegrable Real.pi (2 * Real.pi)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hc_a hc_a2
    have hshift : (∫ θ in Real.pi..(2 * Real.pi), ρ θ ^ 3 * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, -(ρ (θ + Real.pi) ^ 3 * Real.cos θ) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun θ ↦ ρ θ ^ 3 * Real.cos θ) Real.pi (a := 0) (b := Real.pi)
      rw [zero_add, ← two_mul] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_add_pi]; ring
    have hc_b : IntervalIntegrable (fun θ ↦ -(ρ (θ + Real.pi) ^ 3 * Real.cos θ)) volume 0 Real.pi :=
      (((hρ_cont.comp (continuous_id.add continuous_const)).pow 3).mul
        Real.continuous_cos).neg.intervalIntegrable 0 Real.pi
    rw [hshift, ← intervalIntegral.integral_add hc_a hc_b, hm0] at hsplit
    exact (intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [f]; ring).trans hsplit
  have hsin_f : ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ = 0 := by
    have hs_a : IntervalIntegrable (fun θ ↦ ρ θ ^ 3 * Real.sin θ) volume 0 Real.pi :=
      ((hρ_cont.pow 3).mul Real.continuous_sin).intervalIntegrable 0 Real.pi
    have hs_a2 : IntervalIntegrable (fun θ ↦ ρ θ ^ 3 * Real.sin θ) volume Real.pi (2 * Real.pi) :=
      ((hρ_cont.pow 3).mul Real.continuous_sin).intervalIntegrable Real.pi (2 * Real.pi)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hs_a hs_a2
    have hshift : (∫ θ in Real.pi..(2 * Real.pi), ρ θ ^ 3 * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, -(ρ (θ + Real.pi) ^ 3 * Real.sin θ) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun θ ↦ ρ θ ^ 3 * Real.sin θ) Real.pi (a := 0) (b := Real.pi)
      rw [zero_add, ← two_mul] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sin_add_pi]; ring
    have hs_b : IntervalIntegrable (fun θ ↦ -(ρ (θ + Real.pi) ^ 3 * Real.sin θ)) volume 0 Real.pi :=
      (((hρ_cont.comp (continuous_id.add continuous_const)).pow 3).mul
        Real.continuous_sin).neg.intervalIntegrable 0 Real.pi
    rw [hshift, ← intervalIntegral.integral_add hs_a hs_b, hm1] at hsplit
    exact (intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [f]; ring).trans hsplit
  obtain ⟨θ₁, θ₂, θ₃, h1, h12, h23, h3pi, hf1, hf2, hf3⟩ :=
    exists_three_zeros_in_Ico_pi_of_antiperiodic_ortho hf_cont hf_anti hcos_f hsin_f
  have hcube_inj : ∀ {x y : ℝ}, x ^ 3 - y ^ 3 = 0 → x = y := fun {x y} h ↦
    (Odd.strictMono_pow (by decide : Odd 3)).injective (sub_eq_zero.mp h)
  have hρ1 : ρ θ₁ = ρ (θ₁ + Real.pi) := hcube_inj hf1
  have hρ2 : ρ θ₂ = ρ (θ₂ + Real.pi) := hcube_inj hf2
  have hρ3 : ρ θ₃ = ρ (θ₃ + Real.pi) := hcube_inj hf3
  exact ⟨θ₁, θ₂, θ₃, h1, h12, h23, h3pi, hρ1, hρ2, hρ3,
    chord_centroid_eq_zero_of_radialFun_eq hK_cpt hK_conv h0_int hρ1,
    chord_centroid_eq_zero_of_radialFun_eq hK_cpt hK_conv h0_int hρ2,
    chord_centroid_eq_zero_of_radialFun_eq hK_cpt hK_conv h0_int hρ3⟩

/-- Distinctness of central lines spanned by `circleMap2D α` and `circleMap2D β` for
$0 \le \alpha < \beta < \pi$. -/
private lemma span_circleMap2D_ne_of_Ico_lt {α β : ℝ} (h0 : 0 ≤ α) (hlt : α < β)
    (hpi : β < Real.pi) :
    Submodule.toAffineSubspace (ℝ ∙ (circleMap2D α : EuclideanSpace ℝ (Fin 2))) ≠
      Submodule.toAffineSubspace (ℝ ∙ (circleMap2D β : EuclideanSpace ℝ (Fin 2))) := by
  intro heq
  have hsub := Submodule.toAffineSubspace_injective heq
  have hmem : (circleMap2D β : EuclideanSpace ℝ (Fin 2)) ∈
      (ℝ ∙ (circleMap2D α : EuclideanSpace ℝ (Fin 2))) :=
    hsub ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
  have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
  simp only [PiLp.smul_apply, smul_eq_mul, circleMap2D_apply_zero, circleMap2D_apply_one] at hc0 hc1
  have hsin_diff : Real.sin (β - α) = 0 := by
    rw [Real.sin_sub, ← hc0, ← hc1]; ring
  have hpos : 0 < Real.sin (β - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-- For every planar convex body $K \subset \mathbb{R}^2$ with nonempty interior, Loewner's section
count satisfies $3 \le \mu(K)$. -/
theorem three_le_loewnerSectionCount_two
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) :
    3 ≤ loewnerSectionCount K := by
  set p := Convex.barycenter K
  have hp_int : p ∈ interior K := barycenter_mem_interior hK_cpt hK_conv hK_int
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := (-p) +ᵥ K
  have hK₀_cpt : IsCompact K₀ := hK_cpt.vadd (-p)
  have hK₀_conv : Convex ℝ K₀ := hK_conv.translate (-p)
  have hK₀_int : (interior K₀).Nonempty := ⟨0, zero_mem_interior_neg_vadd hp_int⟩
  have hfin : volume K ≠ ⊤ := hK_cpt.measure_lt_top.ne
  have hpos : 0 < volume.real K :=
    ENNReal.toReal_pos
      ((Convex.addHaar_pos_iff_interior_nonempty (μ := volume) hK_conv).mpr hK_int).ne' hfin
  have hbary0 : Convex.barycenter K₀ = 0 := by
    rw [← sectionCentroid_eq_barycenter K₀]
    have hpos_k : 0 < μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))].real K := by
      rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hv := sectionCentroid_vadd hK_cpt.isClosed hK_cpt.isBounded hpos_k (-p)
    change sectionCentroid (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) K₀ =
      -p + sectionCentroid (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) K at hv
    rw [hv, sectionCentroid_eq_barycenter]
    change -p + p = 0
    exact neg_add_cancel p
  obtain ⟨θ₁, θ₂, θ₃, h1, h12, h23, h3pi, _, _, _, hc1, hc2, hc3⟩ :=
    planar_three_bisected_chords hK₀_cpt hK₀_conv hK₀_int hbary0
  let mkLine (θ : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    p +ᵥ Submodule.toAffineSubspace (ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2)))
  have hmem_L : ∀ θ : ℝ,
      sectionCentroid 1 (K₀ ∩ ((ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))) : Set _)) = 0 →
      mkLine θ ∈ loewnerHyperplanes K := fun θ hc0 ↦ by
    rw [mem_loewnerHyperplanes, finrank_euclideanSpace_fin]
    have hp_mem : p ∈ mkLine θ := by
      change p ∈ (mkLine θ : Set _)
      rw [AffineSubspace.coe_pointwise_vadd]
      exact ⟨0, Submodule.zero_mem (ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))), by simp⟩
    have hhyp : IsAffineHyperplane (mkLine θ) := by
      have heq_orth :
          Submodule.toAffineSubspace (ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))) =
            Submodule.toAffineSubspace (ℝ ∙ (normalMap2D θ : EuclideanSpace ℝ (Fin 2)))ᗮ :=
        congrArg Submodule.toAffineSubspace (orthogonal_normalMap2D θ).symm
      change IsAffineHyperplane (p +ᵥ
        Submodule.toAffineSubspace (ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))))
      rw [heq_orth]
      exact (isAffineHyperplane_orthogonal (normalMap2D θ)).vadd p
    have hu_ne : (circleMap2D θ : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere (circleMap2D θ)
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hdimW : Module.finrank ℝ (ℝ ∙ (circleMap2D θ : EuclideanSpace ℝ (Fin 2))) = 1 :=
      finrank_span_singleton hu_ne
    refine ⟨hhyp, hp_mem, ?_⟩
    exact sectionCentroid_inter_vadd_submodule hdimW hK_cpt hK_conv hp_int hc0
  have hne_mk : ∀ {α β : ℝ}, 0 ≤ α → α < β → β < Real.pi → mkLine α ≠ mkLine β :=
    fun hα hαβ hβ heq ↦ span_circleMap2D_ne_of_Ico_lt hα hαβ hβ <| by
      have hdir := congrArg AffineSubspace.direction heq
      rw [AffineSubspace.pointwise_vadd_direction, AffineSubspace.pointwise_vadd_direction,
        Submodule.toAffineSubspace_direction, Submodule.toAffineSubspace_direction] at hdir
      exact congrArg Submodule.toAffineSubspace hdir
  rw [loewnerSectionCount_def, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    Set.le_encard_iff_exists_fin_injective]
  refine ⟨![mkLine θ₁, mkLine θ₂, mkLine θ₃], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hmem_L θ₁ hc1
    · exact hmem_L θ₂ hc2
    · exact hmem_L θ₃ hc3
  · intro i j hij
    have h12_ne := hne_mk h1 h12 (h23.trans h3pi)
    have h13_ne := hne_mk h1 (h12.trans h23) h3pi
    have h23_ne := hne_mk (h1.trans h12.le) h23 h3pi
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- **Lower bound on Loewner's minimum in the plane**: $3 \le \mu(2)$. -/
theorem three_le_loewnerMin_two : 3 ≤ loewnerMin 2 := by
  rw [loewnerMin_def]
  exact le_iInf₂ fun K hK_int ↦ three_le_loewnerSectionCount_two K.isCompact K.convex hK_int

/-- Positive answer to Grünbaum's problem in $\mathbb{R}^2$: `GrunbaumProblem 2` holds. -/
theorem grunbaumProblem_two : GrunbaumProblem 2 :=
  (grunbaumProblem_iff_succ_le_loewnerMin 2).mpr three_le_loewnerMin_two

end PlanarCase

end Papers.arxiv_2404_15188
