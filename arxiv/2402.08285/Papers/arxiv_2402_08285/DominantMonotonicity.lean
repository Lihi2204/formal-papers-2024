module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.LevelSetHausdorff
public import Papers.arxiv_2402_08285.Desiderata

import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Strict Monotonicity under a Dominant Hemisphere

Formalization of Section 4.3 Theorem 12 and Appendix A.13 of Stanislav Nagy
and Petra Laketa, *Theoretical properties of angular halfspace depth* (`arXiv:2402.08285v1`).

## Main declarations

* `isStrictlyMonotoneLevels_angularHalfspaceDepth_of_hasDominantHemisphere`: Theorem 12.

## Source correspondence

* `arxiv.tex`: Section 4.3 (`\label{thm:xx}`, lines 585–587)
  and Appendix A.13 (lines 845–850).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

open ProbabilityTheory

private abbrev Sph (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private lemma compactSpace_unitSphere' (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : CompactSpace (Sph E) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)

section DominantHemisphereMonotonicity

private lemma measureReal_closedHemisphere_add_neg_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure (Sph E)) [IsProbabilityMeasure P]
    (hSmooth : IsSmoothSphereMeasure P) (w : Sph E) :
    P.real (Metric.closedHemisphere (w : E)) + P.real (Metric.closedHemisphere (-(w : E))) = 1 := by
  have hunion := measureReal_union_add_inter (μ := P) (s := Metric.closedHemisphere (w : E))
    (Metric.isClosed_closedHemisphere (-(w : E))).measurableSet
  have h0 : P.real (TauCeti.sphereEquator (w : E)) = 0 := by
    rw [measureReal_def, isSmoothSphereMeasure_iff.1 hSmooth w, ENNReal.toReal_zero]
  rw [Metric.closedHemisphere_union_neg, Metric.closedHemisphere_inter_neg_eq_sphereEquator,
    probReal_univ, h0, add_zero] at hunion
  exact hunion.symm

private lemma measureReal_closedHemisphere_sub_lt_of_hasDominantHemisphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure (Sph E)) [IsProbabilityMeasure P]
    (hSmooth : IsSmoothSphereMeasure P) {u v w : Sph E}
    (hu : ∀ B : Set (Sph E), MeasurableSet B → B ⊆ Metric.closedHemisphere (u : E) →
      0 < (volume : Measure E).toSphere B → P ((- ·) '' B) < P B)
    (hsub : Metric.closedHemisphere (v : E) \ Metric.closedHemisphere (w : E) ⊆
      Metric.closedHemisphere (u : E)) (hvw : w ≠ v) :
    P.real (Metric.closedHemisphere (w : E)) < P.real (Metric.closedHemisphere (v : E)) := by
  let B := Metric.closedHemisphere (v : E) \ Metric.closedHemisphere (w : E)
  let B' := Metric.closedHemisphere (w : E) \ Metric.closedHemisphere (v : E)
  have hB_meas : MeasurableSet B :=
    (Metric.isClosed_closedHemisphere _).measurableSet.diff
      (Metric.isClosed_closedHemisphere _).measurableSet
  have hB_pos : 0 < (volume : Measure E).toSphere B := by
    let U := Metric.openHemisphere (v : E) ∩ Metric.openHemisphere (-(w : E))
    have hU_sub : U ⊆ B := fun y hy ↦ by
      rw [Set.mem_inter_iff, Metric.mem_openHemisphere, Metric.mem_openHemisphere,
        inner_neg_right, neg_pos] at hy
      exact ⟨Metric.mem_closedHemisphere.2 hy.1.le,
        fun hmem ↦ not_le.2 hy.2 (Metric.mem_closedHemisphere.1 hmem)⟩
    have hne : (v : E) - (w : E) ≠ 0 := sub_ne_zero.2 (Subtype.coe_ne_coe.2 hvw.symm)
    have hv_norm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hw_norm : ‖(w : E)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    have hinner_lt : ⟪(v : E), (w : E)⟫ < 1 := by
      have hsq : 0 < ‖(v : E) - (w : E)‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hne)
      rw [norm_sub_sq_real, hv_norm, hw_norm] at hsq; linarith
    have hvw_symm : ⟪(w : E), (v : E)⟫ = ⟪(v : E), (w : E)⟫ := real_inner_comm (v : E) (w : E)
    have hz_mem : unitNormalize ((v : E) - (w : E)) hne ∈ U := by
      rw [Set.mem_inter_iff, Metric.mem_openHemisphere, Metric.mem_openHemisphere,
        coe_unitNormalize, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
        inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hv_norm, hw_norm, one_pow, hvw_symm]
      have hinv : 0 < ‖(v : E) - (w : E)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
      exact ⟨mul_pos hinv (by linarith), mul_pos hinv (by linarith)⟩
    have hunif_pos : 0 < (TauCeti.Probability.uniformSphereMeasure E) U :=
      (Measure.mem_support_iff_forall (unitNormalize ((v : E) - (w : E)) hne)).1
        (by rw [TauCeti.Probability.support_uniformSphereMeasure (E := E)]; exact Set.mem_univ _)
        U (((Metric.isOpen_openHemisphere _).inter (Metric.isOpen_openHemisphere _)).mem_nhds
          hz_mem)
    have hunif_ne : (TauCeti.Probability.uniformSphereMeasure E) U ≠ 0 := hunif_pos.ne'
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
      mul_ne_zero_iff] at hunif_ne
    exact (pos_iff_ne_zero.2 hunif_ne.2).trans_le (measure_mono hU_sub)
  have hlt_real : P.real ((- ·) '' B) < P.real B :=
    (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top P _)).2
      (hu B hB_meas hsub hB_pos)
  have hnegB_eq : P.real ((- ·) '' B) = P.real B' := by
    let N := TauCeti.sphereEquator (v : E) ∪ TauCeti.sphereEquator (w : E)
    have hN_null : P N = 0 :=
      measure_union_null (isSmoothSphereMeasure_iff.1 hSmooth _)
        (isSmoothSphereMeasure_iff.1 hSmooth _)
    have hsym : (- ·) '' B ∪ N = B' ∪ N := by
      ext y; constructor
      · rintro (⟨x, hx, rfl⟩ | hyN)
        · simp only [B, Set.mem_sdiff, Metric.mem_closedHemisphere, not_le] at hx
          by_cases hyv : ⟪(x : E), (v : E)⟫ = 0
          · exact Or.inr (Or.inl (TauCeti.mem_sphereEquator.2 (by simp [hyv])))
          · by_cases hyw : ⟪(x : E), (w : E)⟫ = 0
            · exact Or.inr (Or.inr (TauCeti.mem_sphereEquator.2 (by simp [hyw])))
            · left; refine ⟨Metric.mem_closedHemisphere.2 (by simp [hx.2.le]), fun hy_v ↦ ?_⟩
              have hv_ge := Metric.mem_closedHemisphere.1 hy_v
              simp only [coe_neg_sphere, inner_neg_left, neg_nonneg] at hv_ge
              linarith [lt_of_le_of_ne hx.1 (Ne.symm hyv)]
        · exact Or.inr hyN
      · rintro (hyB' | hyN)
        · simp only [B', Set.mem_sdiff, Metric.mem_closedHemisphere, not_le] at hyB'
          by_cases hyv : ⟪(y : E), (v : E)⟫ = 0
          · exact Or.inr (Or.inl (TauCeti.mem_sphereEquator.2 hyv))
          · by_cases hyw : ⟪(y : E), (w : E)⟫ = 0
            · exact Or.inr (Or.inr (TauCeti.mem_sphereEquator.2 hyw))
            · left; refine ⟨-y, ?_, neg_neg y⟩
              simp only [B, Set.mem_sdiff, Metric.mem_closedHemisphere, coe_neg_sphere,
                inner_neg_left, neg_nonneg, not_le]
              exact ⟨hyB'.2.le, by linarith [lt_of_le_of_ne hyB'.1 (Ne.symm hyw)]⟩
        · exact Or.inr hyN
    have h1 : P ((- ·) '' B ∪ N) = P ((- ·) '' B) :=
      le_antisymm ((measure_union_le _ _).trans (by simp [hN_null]))
        (measure_mono Set.subset_union_left)
    have h2 : P (B' ∪ N) = P B' :=
      le_antisymm ((measure_union_le _ _).trans (by simp [hN_null]))
        (measure_mono Set.subset_union_left)
    rw [measureReal_def, measureReal_def, ← h1, ← h2, hsym]
  have hdec : ∀ a b : Sph E, P.real (Metric.closedHemisphere (a : E)) =
      P.real (Metric.closedHemisphere (a : E) ∩ Metric.closedHemisphere (b : E)) +
        P.real (Metric.closedHemisphere (a : E) \ Metric.closedHemisphere (b : E)) := fun a b ↦ by
    have hu_eq := measureReal_union_add_inter (μ := P)
      (s := Metric.closedHemisphere (a : E) ∩ Metric.closedHemisphere (b : E))
      ((Metric.isClosed_closedHemisphere (a : E)).measurableSet.diff
        (Metric.isClosed_closedHemisphere (b : E)).measurableSet)
    rw [Set.inter_union_sdiff,
      show (Metric.closedHemisphere (a : E) ∩ Metric.closedHemisphere (b : E)) ∩
        (Metric.closedHemisphere (a : E) \ Metric.closedHemisphere (b : E)) = ∅ by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]; tauto,
      measureReal_empty, add_zero] at hu_eq
    exact hu_eq
  have hw := hdec w v
  rw [Set.inter_comm (Metric.closedHemisphere (w : E)) (Metric.closedHemisphere (v : E))] at hw
  linarith [hdec v w]

/-- **Theorem 12**: if `P` is a smooth probability measure on the unit sphere
admitting a dominant hemisphere (`ProbabilityTheory.HasDominantHemisphere P`), then
`angularHalfspaceDepth P` is strictly monotone on `(min ahD, max ahD)`. -/
theorem isStrictlyMonotoneLevels_angularHalfspaceDepth_of_hasDominantHemisphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hSmooth : ProbabilityTheory.IsSmoothSphereMeasure P)
    (hDom : ProbabilityTheory.HasDominantHemisphere P) :
    Topology.IsStrictlyMonotoneLevels (ProbabilityTheory.angularHalfspaceDepth P)
      (⨅ x : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P x)
      (⨆ x : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P x) := by
  obtain ⟨u, hu⟩ := hasDominantHemisphere_iff.1 hDom
  have : Nonempty (Sph E) := ⟨u⟩
  let Pprob : ProbabilityMeasure (Sph E) := ⟨P, inferInstance⟩
  let ahD := angularHalfspaceDepth P
  have hUSC : UpperSemicontinuous ahD :=
    satisfiesSphericalUSC_iff.1 (angularHalfspaceDepth_satisfiesSphericalUSC (E := E)) P
  have hhem_cont : Continuous (fun v : Sph E ↦ P.real (Metric.closedHemisphere (v : E))) :=
    continuous_iff_continuousAt.2 fun v ↦
      (continuousAt_hemisphere_prob_of_isSmooth (P₀ := Pprob) hSmooth v).comp_of_eq
        (continuous_const.prodMk continuous_id).continuousAt rfl
  have hmax_v : ∀ v : Sph E, v ≠ u →
      P.real (Metric.closedHemisphere (v : E)) < P.real (Metric.closedHemisphere (u : E)) :=
    fun v hvu ↦ measureReal_closedHemisphere_sub_lt_of_hasDominantHemisphere P hSmooth hu
      Set.sdiff_subset hvu
  have hmin_v : ∀ v : Sph E, v ≠ -u →
      P.real (Metric.closedHemisphere (-(u : E))) < P.real (Metric.closedHemisphere (v : E)) := by
    intro v hvu
    have hlt := hmax_v (-v) (fun h ↦ hvu (by rw [← neg_neg v, h]))
    rw [coe_neg_sphere] at hlt
    linarith [measureReal_closedHemisphere_add_neg_eq_one P hSmooth v,
      measureReal_closedHemisphere_add_neg_eq_one P hSmooth u]
  let m := ⨅ x : Sph E, ahD x
  let M := ⨆ x : Sph E, ahD x
  have hm_eq : m = P.real (Metric.closedHemisphere (-(u : E))) := by
    refine le_antisymm ?_ ?_
    · refine (ciInf_le ⟨0, Set.forall_mem_range.2 (angularHalfspaceDepth_nonneg P)⟩ (-u)).trans ?_
      have hmem_neg : -u ∈ Metric.closedHemisphere (((-u : Sph E) : E)) := by
        rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_left, inner_neg_right, neg_neg,
          real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2]; norm_num
      have hle :=
        angularHalfspaceDepth_le_measureReal_closedHemisphere (x := -u) (u := -u) P hmem_neg
      rwa [coe_neg_sphere] at hle
    · refine le_ciInf fun x ↦ ?_
      dsimp only [ahD]; rw [angularHalfspaceDepth_def]
      have : Nonempty {v : Sph E // x ∈ Metric.closedHemisphere (v : E)} :=
        ⟨⟨x, Metric.mem_closedHemisphere.2 real_inner_self_nonneg⟩⟩
      refine le_ciInf fun v ↦ ?_
      by_cases hvu : v.1 = -u
      · rw [hvu, coe_neg_sphere]
      · exact (hmin_v v.1 hvu).le
  rw [Topology.isStrictlyMonotoneLevels_iff]; intro α hα
  ext x₀; constructor
  · intro hx₀; rw [Set.mem_ofPred_eq] at hx₀
    have hx₀_open_u : 0 < ⟪(x₀ : E), (u : E)⟫ := by
      by_contra hle; push Not at hle
      have hmem_neg : x₀ ∈ Metric.closedHemisphere (((-u : Sph E) : E)) := by
        rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right, neg_nonneg]; exact hle
      have hle_m : ahD x₀ ≤ m := by
        rw [hm_eq, ← coe_neg_sphere]
        exact angularHalfspaceDepth_le_measureReal_closedHemisphere (u := -u) P hmem_neg
      linarith [hα.1]
    have := compactSpace_unitSphere' E
    obtain ⟨xStar, _, hxStar_max⟩ :=
      (hUSC.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
    have hxStar_eq : ahD xStar = M := le_antisymm
      (le_ciSup ⟨1, Set.forall_mem_range.2 (angularHalfspaceDepth_le_one P)⟩ xStar)
      (ciSup_le fun y ↦ hxStar_max (Set.mem_univ y))
    by_cases hx_eq : x₀ = xStar
    · subst hx_eq; refine subset_closure ?_
      simp only [Set.mem_ofPred_eq]; change α < ahD x₀; rw [hxStar_eq]; exact hα.2
    · have hx_ne_neg : x₀ ≠ -xStar := by
        intro hneg
        have hxStar_mem : xStar ∈ Metric.closedHemisphere (((-u : Sph E) : E)) := by
          rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right,
            show (xStar : E) = -(x₀ : E) by
              have hval := congrArg Subtype.val hneg
              rw [coe_neg_sphere] at hval; rw [hval, neg_neg],
            inner_neg_left, neg_neg]
          exact hx₀_open_u.le
        have hle_m : ahD xStar ≤ m := by
          rw [hm_eq, ← coe_neg_sphere]
          exact angularHalfspaceDepth_le_measureReal_closedHemisphere (u := -u) P hxStar_mem
        linarith [hα.1, hα.2, hxStar_eq]
      have ht_mem : ∀ n : ℕ, (1 - ((n : ℝ) + 2)⁻¹) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
        have h1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h2 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        exact ⟨by linarith, by linarith⟩
      let seq : ℕ → Sph E := fun n ↦ geodesicLerp xStar x₀ hx_ne_neg (ht_mem n)
      have hseq_tendsto : Tendsto seq atTop (𝓝 x₀) := by
        rw [tendsto_subtype_rng]
        have ht_lim : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hden_lim : Tendsto (fun n : ℕ ↦
            (xStar : E) + (1 - ((n : ℝ) + 2)⁻¹) • ((x₀ : E) - (xStar : E))) atTop (𝓝 (x₀ : E)) := by
          simpa using (tendsto_const_nhds (x := (xStar : E))).add
            (ht_lim.smul (tendsto_const_nhds (x := (x₀ : E) - (xStar : E))))
        have hx₀_norm : ‖(x₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x₀.2
        have hnorm_lim : Tendsto (fun n : ℕ ↦
            ‖(xStar : E) + (1 - ((n : ℝ) + 2)⁻¹) • ((x₀ : E) - (xStar : E))‖⁻¹)
            atTop (𝓝 (1 : ℝ)) := by
          simpa [hx₀_norm] using hden_lim.norm.inv₀ (by simp [hx₀_norm])
        have hcoe : (fun n : ℕ ↦ ((seq n : Sph E) : E)) = fun n : ℕ ↦
            ‖(xStar : E) + (1 - ((n : ℝ) + 2)⁻¹) • ((x₀ : E) - (xStar : E))‖⁻¹ •
              ((xStar : E) + (1 - ((n : ℝ) + 2)⁻¹) • ((x₀ : E) - (xStar : E))) :=
          funext fun n ↦ coe_geodesicLerp xStar x₀ hx_ne_neg (ht_mem n)
        rw [hcoe]; simpa using hnorm_lim.smul hden_lim
      have hseq_gt : ∀ n : ℕ, α < ahD (seq n) := by
        intro n
        let t : ℝ := 1 - ((n : ℝ) + 2)⁻¹
        have ht_pos : 0 < t := by
          have : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          dsimp [t]; linarith
        have ht_lt : t < 1 := by
          have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
          dsimp [t]; linarith
        let K : Set (Sph E) := {v : Sph E | seq n ∈ Metric.closedHemisphere (v : E)}
        have hK_closed : IsClosed K := by
          have heq : K = {v : Sph E | 0 ≤ ⟪((seq n : Sph E) : E), (v : E)⟫} := by
            ext v; exact Metric.mem_closedHemisphere
          rw [heq]
          exact isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
        have hK_ne : K.Nonempty := ⟨seq n, by
          rw [Set.mem_ofPred_eq, Metric.mem_closedHemisphere, real_inner_self_eq_norm_sq,
            mem_sphere_zero_iff_norm.1 (seq n).2]; norm_num⟩
        obtain ⟨v, hvK, hv_min⟩ := hK_closed.isCompact.exists_isMinOn hK_ne hhem_cont.continuousOn
        have hdepth_seq : ahD (seq n) = P.real (Metric.closedHemisphere (v : E)) := by
          refine le_antisymm (angularHalfspaceDepth_le_measureReal_closedHemisphere P hvK) ?_
          dsimp only [ahD]; rw [angularHalfspaceDepth_def]
          have : Nonempty {w : Sph E // seq n ∈ Metric.closedHemisphere (w : E)} := ⟨⟨v, hvK⟩⟩
          exact le_ciInf fun w ↦ hv_min w.2
        rw [hdepth_seq]
        have hcomb : 0 ≤ (1 - t) * ⟪(xStar : E), (v : E)⟫ + t * ⟪(x₀ : E), (v : E)⟫ := by
          have hv_inner : 0 ≤ ⟪((seq n : Sph E) : E), (v : E)⟫ := Metric.mem_closedHemisphere.1 hvK
          rw [show ((seq n : Sph E) : E) =
              ‖(xStar : E) + t • ((x₀ : E) - (xStar : E))‖⁻¹ •
                ((xStar : E) + t • ((x₀ : E) - (xStar : E))) from
                coe_geodesicLerp xStar x₀ hx_ne_neg (ht_mem n),
              real_inner_smul_left] at hv_inner
          have hinv_pos : 0 < ‖(xStar : E) + t • ((x₀ : E) - (xStar : E))‖⁻¹ := inv_pos.2
            (norm_pos_iff.2 (geodesicLerp_denom_ne_zero xStar x₀ hx_ne_neg ⟨ht_pos.le, ht_lt.le⟩))
          have hpos_inner := nonneg_of_mul_nonneg_right hv_inner hinv_pos
          have hlin : (xStar : E) + t • ((x₀ : E) - (xStar : E)) =
              (1 - t) • (xStar : E) + t • (x₀ : E) := by generalize t = s; module
          rwa [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hpos_inner
        rcases le_or_gt 0 ⟪(xStar : E), (v : E)⟫ with hxStar_v | hxStar_v
        · linarith [angularHalfspaceDepth_le_measureReal_closedHemisphere P
            (Metric.mem_closedHemisphere.2 hxStar_v), hα.2, hxStar_eq]
        · have hx₀_v : 0 < ⟪(x₀ : E), (v : E)⟫ := pos_of_mul_pos_right
            (by linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - t) hxStar_v] :
              0 < t * ⟪(x₀ : E), (v : E)⟫) ht_pos.le
          by_cases hvu : v = u
          · rw [hvu]
            have hle_u : P.real (Metric.closedHemisphere (xStar : E)) ≤
                P.real (Metric.closedHemisphere (u : E)) := by
              by_cases h : xStar = u
              · rw [h]
              · exact (hmax_v xStar h).le
            have hxStar_le : ahD xStar ≤ P.real (Metric.closedHemisphere (xStar : E)) :=
              angularHalfspaceDepth_le_measureReal_closedHemisphere P
                (x := xStar) (u := xStar) (Metric.mem_closedHemisphere.2 (by
                  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 xStar.2]
                  norm_num))
            linarith [hle_u, hxStar_le, hα.2, hxStar_eq]
          · have hv_ne_neg_u : v ≠ -u := fun hneg ↦ by
              have heq_v : (v : E) = -(u : E) := by
                have := congrArg Subtype.val hneg; simpa using this
              rw [heq_v, inner_neg_right] at hx₀_v; linarith
            let s : ℝ := min (1 / 2) (⟪(x₀ : E), (v : E)⟫ / 2)
            have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hx₀_v)
            have hw_ne : (v : E) + s • (-(u : E)) ≠ 0 := fun h0 ↦ by
              have heq1 : (v : E) = s • (u : E) := by
                rw [smul_neg] at h0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
              have hn := congrArg norm heq1
              rw [mem_sphere_zero_iff_norm.1 v.2, norm_smul, Real.norm_of_nonneg hs_pos.le,
                mem_sphere_zero_iff_norm.1 u.2, mul_one] at hn
              linarith [min_le_left (1 / 2) (⟪(x₀ : E), (v : E)⟫ / 2)]
            let w := unitNormalize ((v : E) + s • (-(u : E))) hw_ne
            have hw_ne_v : w ≠ v := fun hwv ↦ by
              let r := ‖(v : E) + s • (-(u : E))‖
              have hr_pos : 0 < r := norm_pos_iff.2 hw_ne
              have heq2 : (v : E) + s • (-(u : E)) = r • (v : E) := by
                have hval : (w : E) = (v : E) := congrArg Subtype.val hwv
                rw [coe_unitNormalize] at hval
                calc (v : E) + s • (-(u : E)) = r • (r⁻¹ • ((v : E) + s • (-(u : E)))) := by
                      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
                  _ = r • (v : E) := by rw [hval]
              have heq3 : (u : E) = (s⁻¹ * (1 - r)) • (v : E) := by
                have hsub : s • (u : E) = (1 - r) • (v : E) := by
                  rw [smul_neg] at heq2; rw [sub_smul, one_smul]
                  calc s • (u : E) = (v : E) - ((v : E) + -(s • (u : E))) := by abel
                    _ = (v : E) - r • (v : E) := by rw [heq2]
                simpa [smul_smul, inv_mul_cancel₀ hs_pos.ne'] using
                  congrArg (fun z : E ↦ s⁻¹ • z) hsub
              have hn := congrArg norm heq3
              rw [mem_sphere_zero_iff_norm.1 u.2, norm_smul,
                mem_sphere_zero_iff_norm.1 v.2, mul_one] at hn
              rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hn.symm with hpos1 | hneg1
              · rw [hpos1, one_smul] at heq3; exact hvu (Subtype.ext heq3.symm)
              · rw [hneg1, neg_one_smul] at heq3
                exact hv_ne_neg_u (Subtype.ext (by
                  rw [coe_neg_sphere]; exact neg_eq_iff_eq_neg.1 heq3.symm))
            have hx₀_w : x₀ ∈ Metric.closedHemisphere (w : E) := by
              rw [Metric.mem_closedHemisphere, coe_unitNormalize, real_inner_smul_right,
                inner_add_right, real_inner_smul_right, inner_neg_right]
              have hcs : ⟪(x₀ : E), (u : E)⟫ ≤ 1 := by
                have := real_inner_le_norm (x₀ : E) (u : E)
                rwa [mem_sphere_zero_iff_norm.1 x₀.2, mem_sphere_zero_iff_norm.1 u.2,
                  mul_one] at this
              exact mul_nonneg (inv_nonneg.2 (norm_nonneg _))
                (by linarith [mul_le_mul_of_nonneg_left hcs hs_pos.le,
                  min_le_right (1 / 2) (⟪(x₀ : E), (v : E)⟫ / 2)])
            have hsub_u : Metric.closedHemisphere (v : E) \ Metric.closedHemisphere (w : E) ⊆
                Metric.closedHemisphere (u : E) := fun y hy ↦ by
              rw [Set.mem_sdiff, Metric.mem_closedHemisphere, Metric.mem_closedHemisphere,
                coe_unitNormalize, real_inner_smul_right, inner_add_right, real_inner_smul_right,
                inner_neg_right, not_le] at hy
              have hneg_inner : ⟪(y : E), (v : E)⟫ + s * -⟪(y : E), (u : E)⟫ < 0 :=
                neg_of_mul_neg_right hy.2 (inv_nonneg.2 (norm_nonneg _))
              rw [Metric.mem_closedHemisphere]
              exact (pos_of_mul_pos_right (by linarith : 0 < s * ⟪(y : E), (u : E)⟫) hs_pos.le).le
            linarith [measureReal_closedHemisphere_sub_lt_of_hasDominantHemisphere P hSmooth hu
              hsub_u hw_ne_v, angularHalfspaceDepth_le_measureReal_closedHemisphere P hx₀_w]
      exact mem_closure_of_tendsto hseq_tendsto (Eventually.of_forall hseq_gt)
  · intro hx₀
    have hsub : {y : Sph E | α < ahD y} ⊆ {y : Sph E | α ≤ ahD y} :=
      fun _ hy ↦ le_of_lt (show α < ahD _ from hy)
    exact closure_minimal hsub (hUSC.isClosed_preimage α) hx₀

end DominantHemisphereMonotonicity

end Papers.arxiv_2402_08285
