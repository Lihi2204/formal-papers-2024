module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.MultidimQ2Efron

/-!
# Sub-Prism Upper Bound, 2D `Q2D` Formula, and Non-Convex Remark Erratum

This module establishes Section 2.1.1 (`arkiv_version.tex:539-559`) and the erratum for
the Remark (`arkiv_version.tex:408-410`) of Marckert and Morin (`arXiv:2411.08456v2`):

- Top function `topFun hd K`, characterization of `K ∈ SubPrism hd F` as a hypograph over `F`,
  exact integral identities `∫ z in F, topFun hd K z = 1` and
  `QFloor hd F K 2 = 1 - (1 / d) * ∫ z in F, (topFun hd K z)^2`, and upper bound
  `QFloor hd F K 2 ≤ 1 - 1 / d`.
- Two-dimensional identity `Q2D_two_eq` for `G ∈ Conca` (`hypograph G ∈ SubPrism floor2D`).
- Explicit measurable counterexample `counterexample_nonconvex_remark` refuting the non-convex
  claim of Remark (`arkiv_version.tex:408-410`), together with the repaired integral inequality
  `integral_sq_bound_measurable`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Top function `topFun` and SubPrism upper bound (Section 2.1.1) -/

/-- The top function `G_K(z) = sup {y ∈ ℝ : (z, y) ∈ K}` of a set `K ⊆ ℝ^d`
(`arkiv_version.tex:542`). -/
noncomputable def topFun {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  sSup {y : ℝ | appendCoord (by omega : 1 ≤ d) z y ∈ K}

theorem topFun_def {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin (d - 1))) :
    topFun hd K z = sSup {y : ℝ | appendCoord (by omega : 1 ≤ d) z y ∈ K} := by rfl

/-- For `K` a sub-prism with floor `F` and `z ∈ F`, `(z, topFun hd K z) ∈ K` and
`0 ≤ topFun hd K z`. -/
theorem appendCoord_topFun_mem {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsSubPrism hd F K) {z : EuclideanSpace ℝ (Fin (d - 1))} (hz : z ∈ F) :
    appendCoord (by omega : 1 ≤ d) z (topFun hd K z) ∈ K ∧ 0 ≤ topFun hd K z := by
  rcases (isSubPrism_def hd F K).mp hK with ⟨hfloor, H, _, hH⟩
  let S : Set ℝ := {y : ℝ | appendCoord (by omega : 1 ≤ d) z y ∈ K}
  have h0 : (0 : ℝ) ∈ S := by
    change appendCoord (by omega : 1 ≤ d) z 0 ∈ K
    rw [appendCoord_zero]
    have hmem := hfloor.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor (by omega : 1 ≤ d)) hz
    exact hmem.1
  have hbdd : BddAbove S := ⟨H, fun y hy => by
    have := (hH _ hy).2
    simpa using this⟩
  have hcl : IsClosed S := by
    have hSeq : S = ((splitLastEquiv (by omega : 1 ≤ d)).symm ∘ fun y => (z, y)) ⁻¹' K := by
      ext y; simp [S]
    rw [hSeq]
    exact hfloor.isCompact.isClosed.preimage
      ((splitLastEquiv (by omega : 1 ≤ d)).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hmem : topFun hd K z ∈ S := hcl.csSup_mem ⟨0, h0⟩ hbdd
  exact ⟨hmem, le_csSup hbdd h0⟩

/-- Hypograph characterization of `K ∈ SubPrism hd F` (`arkiv_version.tex:544`, `eq:Cara`). -/
theorem eq_hypograph_topFun_of_isSubPrism {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsSubPrism hd F K) :
    K = {x | initCoords (by omega : 1 ≤ d) x ∈ F ∧
      0 ≤ lastCoord (by omega : 1 ≤ d) x ∧
      lastCoord (by omega : 1 ≤ d) x ≤ topFun hd K (initCoords (by omega : 1 ≤ d) x)} := by
  let hd1 : 1 ≤ d := by omega
  rcases (isSubPrism_def hd F K).mp hK with ⟨hfloor, H, _, hH⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hbdd : BddAbove {y : ℝ | appendCoord hd1 (initCoords hd1 x) y ∈ K} :=
      ⟨H, fun y hy => by simpa using (hH _ hy).2⟩
    refine ⟨(hH x hx).1, hfloor.lastCoord_nonneg hx, ?_⟩
    rw [topFun_def]
    exact le_csSup hbdd (by simpa using hx)
  · rintro ⟨hzF, hy0, hyle⟩
    obtain ⟨htop_mem, htop_nonneg⟩ := appendCoord_topFun_mem hK hzF
    have hbot_mem : appendCoord hd1 (initCoords hd1 x) 0 ∈ K := by
      rw [appendCoord_zero]
      have hmem := hfloor.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor hd1) hzF
      exact hmem.1
    by_cases h0 : topFun hd K (initCoords hd1 x) = 0
    · have hx0 : lastCoord hd1 x = 0 := le_antisymm (h0 ▸ hyle) hy0
      have hx_eq : x = appendCoord hd1 (initCoords hd1 x) 0 := by
        rw [← hx0, appendCoord_init_last]
      exact hx_eq ▸ hbot_mem
    · have hpos : 0 < topFun hd K (initCoords hd1 x) := lt_of_le_of_ne htop_nonneg (Ne.symm h0)
      set t := lastCoord hd1 x / topFun hd K (initCoords hd1 x)
      have ht0 : 0 ≤ t := div_nonneg hy0 (le_of_lt hpos)
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr hyle
      have hcomb := hfloor.convex (a := t) (b := 1 - t) htop_mem hbot_mem ht0
        (by linarith) (by ring)
      have hEq : t • appendCoord hd1 (initCoords hd1 x) (topFun hd K (initCoords hd1 x)) +
          (1 - t) • appendCoord hd1 (initCoords hd1 x) 0 = x := by
        apply (splitLastEquiv hd1).injective
        simp only [map_add, map_smul, splitLastEquiv_apply, initCoords_appendCoord,
          lastCoord_appendCoord, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
        apply Prod.ext
        · rw [← add_smul]
          simp
        · simp [t, div_mul_cancel₀ _ h0]
      exact hEq ▸ hcomb

/-- For `K` a sub-prism with floor `F`, `topFun hd K` is Borel measurable. -/
theorem measurable_topFun_of_isSubPrism {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsSubPrism hd F K) :
    Measurable (topFun hd K) := by
  let hd1 : 1 ≤ d := by omega
  rcases (isSubPrism_def hd F K).mp hK with ⟨hfloor, _, _, hH⟩
  have hchar := eq_hypograph_topFun_of_isSubPrism hK
  refine measurable_of_Ici fun c => ?_
  by_cases hc : c ≤ 0
  · have huniv : topFun hd K ⁻¹' Set.Ici c = Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      by_cases hz : z ∈ F
      · exact hc.trans (appendCoord_topFun_mem hK hz).2
      · have hempty : {y : ℝ | appendCoord hd1 z y ∈ K} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hy
          have := (hH _ hy).1
          rw [initCoords_appendCoord] at this
          exact hz this
        rw [topFun_def, hempty, Real.sSup_empty]
        exact hc
    rw [huniv]
    exact MeasurableSet.univ
  · push Not at hc
    have hEq : topFun hd K ⁻¹' Set.Ici c = F ∩ (fun z => appendCoord hd1 z c) ⁻¹' K := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff]
      constructor
      · intro hcz
        by_cases hz : z ∈ F
        · refine ⟨hz, ?_⟩
          rw [hchar]
          simp [hz, le_of_lt hc, hcz]
        · exfalso
          have hempty : {y : ℝ | appendCoord hd1 z y ∈ K} = ∅ := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hy
            have := (hH _ hy).1
            rw [initCoords_appendCoord] at this
            exact hz this
          rw [topFun_def, hempty, Real.sSup_empty] at hcz
          linarith
      · rintro ⟨hz, hmem⟩
        rw [hchar] at hmem
        simpa using hmem.2.2
    rw [hEq]
    have hcl : IsClosed ((fun z => appendCoord hd1 z c) ⁻¹' K) := by
      have hpre : (fun z => appendCoord hd1 z c) ⁻¹' K =
          ((splitLastEquiv hd1).symm ∘ fun z => (z, c)) ⁻¹' K := by
        ext z; simp
      rw [hpre]
      exact hfloor.isCompact.isClosed.preimage
        ((splitLastEquiv hd1).symm.continuous.comp (continuous_id.prodMk continuous_const))
    exact hF.isCompact.measurableSet.inter hcl.measurableSet

/-- For `K ∈ SubPrism hd F`, `∫ z in F, topFun hd K z = 1`. -/
theorem integral_topFun_eq_one {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ SubPrism hd F) :
    ∫ z in F, topFun hd K z = 1 := by
  let hd1 : 1 ≤ d := by omega
  rcases (mem_subPrism_iff hd F K).mp hK with ⟨hsub, hvol⟩
  rcases (isSubPrism_def hd F K).mp hsub with ⟨hfloor, H, hH0, hH⟩
  have hchar := eq_hypograph_topFun_of_isSubPrism hsub
  let e := splitLastEquiv hd1
  have hmp := volume_preserving_splitLastEquiv hd1
  have hK' : MeasurableSet (e '' K) := by
    have hEq : e '' K = e.symm ⁻¹' K := e.toEquiv.image_eq_preimage_symm K
    rw [hEq]
    exact hfloor.isCompact.measurableSet.preimage e.symm.continuous.measurable
  have hvol_eK : volume (e '' K) = 1 := by
    have hpre : e ⁻¹' (e '' K) = K := Set.preimage_image_eq K e.injective
    have h2 := hmp.measure_preimage hK'.nullMeasurableSet
    rw [hpre, hvol] at h2
    exact h2.symm
  have hprod : (volume.prod volume) (e '' K) = ∫⁻ z in F, ENNReal.ofReal (topFun hd K z) := by
    rw [Measure.prod_apply hK']
    have hzero : ∫⁻ z in Fᶜ, volume (Prod.mk z ⁻¹' (e '' K)) = 0 := by
      refine setLIntegral_eq_zero hF.isCompact.measurableSet.compl fun z hz => ?_
      have hempty : Prod.mk z ⁻¹' (e '' K) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hx, hEq⟩
        have h1 := congrArg Prod.fst hEq
        simp only [e, splitLastEquiv_apply] at h1
        exact hz (h1 ▸ (hH x hx).1)
      simp [hempty]
    have hsplit := lintegral_add_compl (μ := volume)
      (fun z => volume (Prod.mk z ⁻¹' (e '' K))) hF.isCompact.measurableSet
    rw [← hsplit, hzero, add_zero]
    refine setLIntegral_congr_fun hF.isCompact.measurableSet fun z hz => ?_
    have hslice : Prod.mk z ⁻¹' (e '' K) = Set.Icc 0 (topFun hd K z) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨x, hx, hEq⟩
        have h1 := congrArg e.symm hEq
        simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
        rw [h1] at hx
        rw [hchar] at hx
        simpa [e] using hx.2
      · rintro ⟨hy0, hyle⟩
        refine ⟨appendCoord hd1 z y, ?_, by simp [e]⟩
        rw [hchar]
        simpa [hz] using ⟨hy0, hyle⟩
    rw [hslice, Real.volume_Icc, sub_zero]
  have hInt : IntegrableOn (topFun hd K) F := by
    refine Integrable.mono' (g := fun _ => H)
      (integrableOn_const (by simp [hF.isCompact.measure_lt_top.ne]))
      (measurable_topFun_of_isSubPrism hF hsub).aestronglyMeasurable ?_
    change ∀ᵐ z ∂volume.restrict F, ‖topFun hd K z‖ ≤ H
    rw [ae_restrict_iff' hF.isCompact.measurableSet]
    refine Filter.Eventually.of_forall fun z hz => ?_
    obtain ⟨hmem, hnn⟩ := appendCoord_topFun_mem hsub hz
    rw [Real.norm_of_nonneg hnn]
    simpa using (hH _ hmem).2
  have hnn : 0 ≤ᵐ[volume.restrict F] topFun hd K := by
    change ∀ᵐ z ∂volume.restrict F, 0 ≤ topFun hd K z
    rw [ae_restrict_iff' hF.isCompact.measurableSet]
    exact Filter.Eventually.of_forall fun z hz => (appendCoord_topFun_mem hsub hz).2
  have h1 : ENNReal.ofReal (∫ z in F, topFun hd K z) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hnn, ← hprod]
    exact hvol_eK
  have hnonneg : 0 ≤ ∫ z in F, topFun hd K z :=
    setIntegral_nonneg hF.isCompact.measurableSet fun z hz => (appendCoord_topFun_mem hsub hz).2
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_one] at h2

/-- Exact formula for `K ∈ SubPrism hd F` (`arkiv_version.tex:552-553`, `eq:relrhte`):
`Q_K(2) = 1 - (1 / d) * ∫ z in F, (topFun hd K z)^2`. -/
theorem Q_two_subPrism_eq {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ SubPrism hd F) :
    QFloor hd F K 2 = 1 - (1 / (d : ℝ)) * ∫ z in F, (topFun hd K z) ^ 2 := by
  let hd1 : 1 ≤ d := by omega
  rcases (mem_subPrism_iff hd F K).mp hK with ⟨hsub, _⟩
  rcases (isSubPrism_def hd F K).mp hsub with ⟨hfloor, _, _, hH⟩
  have hchar := eq_hypograph_topFun_of_isSubPrism hsub
  rw [Q_two_eq_one_sub_two_expect_height hF (subPrism_subset_ccsf hd F hK)]
  let e := splitLastEquiv hd1
  have hmp := volume_preserving_splitLastEquiv_symm hd1
  have hK' : MeasurableSet (e '' K) := by
    have hEq : e '' K = e.symm ⁻¹' K := e.toEquiv.image_eq_preimage_symm K
    rw [hEq]
    exact hfloor.isCompact.measurableSet.preimage e.symm.continuous.measurable
  have hpre_symm : e.symm ⁻¹' K = e '' K := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hp; exact ⟨e.symm p, hp, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hInt_eq : ∫ u in K, lastCoord hd1 u / (d : ℝ) =
      (1 / (2 * (d : ℝ))) * ∫ z in F, (topFun hd K z) ^ 2 := by
    have h1 : ∫ u in K, lastCoord hd1 u / (d : ℝ) =
        ∫ p in e '' K, p.2 / (d : ℝ) := by
      rw [← integral_indicator hfloor.isCompact.measurableSet, ← integral_indicator hK']
      let em : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
        e.symm.toHomeomorph.toMeasurableEquiv
      have hmp' : MeasurePreserving em volume volume := hmp
      rw [← hmp'.integral_comp' (K.indicator (fun u => lastCoord hd1 u / (d : ℝ)))]
      congr 1
      funext p
      change K.indicator (fun u => lastCoord hd1 u / (d : ℝ)) (e.symm p) =
        (e '' K).indicator (fun p => p.2 / (d : ℝ)) p
      rw [← Set.indicator_comp_right, hpre_symm]
      congr 1
      funext q
      simp [e]
    rw [h1, ← integral_indicator hK']
    have hIntProd : Integrable
        ((e '' K).indicator (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ => p.2 / (d : ℝ)))
        (volume.prod volume) := by
      have hcomp' : IsCompact (e '' K) := hfloor.isCompact.image e.continuous
      exact ((continuous_snd.div_const (d : ℝ)).continuousOn.integrableOn_compact
        hcomp').integrable_indicator hK'
    rw [show (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)) = volume.prod volume from rfl,
      integral_prod _ hIntProd]
    have hcongr : ∫ z : EuclideanSpace ℝ (Fin (d - 1)),
          ∫ y : ℝ, (e '' K).indicator (fun p => p.2 / (d : ℝ)) (z, y) =
        ∫ z in F, (1 / (2 * (d : ℝ))) * (topFun hd K z) ^ 2 := by
      rw [← integral_indicator hF.isCompact.measurableSet]
      congr 1
      funext z
      by_cases hz : z ∈ F
      · rw [Set.indicator_of_mem hz]
        have hslice : (fun y : ℝ => (e '' K).indicator (fun p => p.2 / (d : ℝ)) (z, y)) =
            (Set.Icc 0 (topFun hd K z)).indicator (fun y => y / (d : ℝ)) := by
          funext y
          by_cases hy : y ∈ Set.Icc 0 (topFun hd K z)
          · have hp : (z, y) ∈ e '' K := by
              refine ⟨appendCoord hd1 z y, ?_, by simp [e]⟩
              rw [hchar]; simpa [hz] using hy
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem hy]
          · have hp : (z, y) ∉ e '' K := by
              rintro ⟨x, hx, hEq⟩
              have h1' := congrArg e.symm hEq
              simp only [ContinuousLinearEquiv.symm_apply_apply] at h1'
              rw [h1'] at hx
              rw [hchar] at hx
              exact hy (by simpa [e] using hx.2)
            rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hy]
        rw [hslice, integral_indicator measurableSet_Icc]
        have hnn := (appendCoord_topFun_mem hsub hz).2
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hnn,
          intervalIntegral.integral_div]
        have hyint : ∫ y in (0 : ℝ)..(topFun hd K z), y = (topFun hd K z) ^ 2 / 2 := by
          have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (topFun hd K z),
              HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            intro t _
            have h := ((hasDerivAt_id t).pow 2).div_const 2
            have hfun : (fun x : ℝ => (id ^ 2) x / 2) = fun s : ℝ => s ^ 2 / 2 := by
              funext s; rfl
            rw [hfun] at h
            convert h using 1
            simp
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (continuous_id.intervalIntegrable 0 _)]
          ring
        rw [hyint]
        ring
      · rw [Set.indicator_of_notMem hz]
        have hslice : (fun y : ℝ => (e '' K).indicator (fun p => p.2 / (d : ℝ)) (z, y)) =
            fun _ => 0 := by
          funext y
          have hp : (z, y) ∉ e '' K := by
            rintro ⟨x, hx, hEq⟩
            have h1' := congrArg Prod.fst hEq
            simp only [e, splitLastEquiv_apply] at h1'
            exact hz (h1' ▸ (hH x hx).1)
          simp [hp]
        rw [hslice, integral_zero]
    rw [hcongr, integral_const_mul]
  rw [hInt_eq]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd0]

/-- Repaired integral inequality for Remark (`arkiv_version.tex:408-410`):
for any square-integrable `G` on a valid floor `F` with `∫ z in F, G z = 1`,
`1 - (1 / d) * ∫ z in F, (G z)^2 ≤ 1 - 1 / d`. -/
theorem integral_sq_bound_measurable {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hG_int : IntegrableOn G F)
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) F)
    (hG_eq : ∫ z in F, G z = 1) :
    1 - (1 / (d : ℝ)) * ∫ z in F, (G z) ^ 2 ≤ 1 - 1 / (d : ℝ) := by
  have h1_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (d - 1)) => (1 : ℝ)) F :=
    integrableOn_const (by simp [hF.isCompact.measure_lt_top.ne])
  have h2G_int : IntegrableOn (fun z => 2 * G z) F := hG_int.const_mul 2
  have hsub_int : IntegrableOn (fun z => (G z) ^ 2 - 2 * G z) F := hG2_int.sub h2G_int
  have hsq_nonneg : 0 ≤ ∫ z in F, (G z - 1) ^ 2 :=
    setIntegral_nonneg hF.isCompact.measurableSet fun z _ => sq_nonneg _
  have hexpand : ∫ z in F, (G z - 1) ^ 2 = (∫ z in F, (G z) ^ 2) - 1 := by
    have hfun : (fun z => (G z - 1) ^ 2) = fun z => ((G z) ^ 2 - 2 * G z) + 1 := by
      funext z; ring
    rw [hfun, integral_add hsub_int h1_int, integral_sub hG2_int h2G_int,
      integral_const_mul, hG_eq, setIntegral_const, smul_eq_mul, mul_one,
      hF.volume_real_eq_one]
    ring
  have hge1 : 1 ≤ ∫ z in F, (G z) ^ 2 := by linarith
  have hmul : (1 / (d : ℝ)) * 1 ≤ (1 / (d : ℝ)) * ∫ z in F, (G z) ^ 2 :=
    mul_le_mul_of_nonneg_left hge1 (by positivity)
  linarith

/-- Upper bound of Theorem `theo:Prism` (`arkiv_version.tex:398, 556-559`):
for every `K ∈ SubPrism hd F`, `Q_K(2) ≤ 1 - 1 / d`. -/
theorem Q_two_subPrism_le {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ SubPrism hd F) :
    QFloor hd F K 2 ≤ 1 - 1 / (d : ℝ) := by
  rcases (mem_subPrism_iff hd F K).mp hK with ⟨hsub, _⟩
  rcases (isSubPrism_def hd F K).mp hsub with ⟨_, H, _, hH⟩
  have hmeas := measurable_topFun_of_isSubPrism hF hsub
  have hG_int : IntegrableOn (topFun hd K) F := by
    refine Integrable.mono' (g := fun _ => H)
      (integrableOn_const (by simp [hF.isCompact.measure_lt_top.ne]))
      hmeas.aestronglyMeasurable ?_
    change ∀ᵐ z ∂volume.restrict F, ‖topFun hd K z‖ ≤ H
    rw [ae_restrict_iff' hF.isCompact.measurableSet]
    refine Filter.Eventually.of_forall fun z hz => ?_
    obtain ⟨hmem, hnn⟩ := appendCoord_topFun_mem hsub hz
    rw [Real.norm_of_nonneg hnn]
    simpa using (hH _ hmem).2
  have hG2_int : IntegrableOn (fun z => (topFun hd K z) ^ 2) F := by
    refine Integrable.mono' (g := fun _ => H ^ 2)
      (integrableOn_const (by simp [hF.isCompact.measure_lt_top.ne]))
      (hmeas.pow_const 2).aestronglyMeasurable ?_
    change ∀ᵐ z ∂volume.restrict F, ‖(topFun hd K z) ^ 2‖ ≤ H ^ 2
    rw [ae_restrict_iff' hF.isCompact.measurableSet]
    refine Filter.Eventually.of_forall fun z hz => ?_
    obtain ⟨hmem, hnn⟩ := appendCoord_topFun_mem hsub hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : topFun hd K z ≤ H := by simpa using (hH _ hmem).2
    nlinarith
  rw [Q_two_subPrism_eq hF hK]
  exact integral_sq_bound_measurable hF hG_int hG2_int (integral_topFun_eq_one hF hK)

/-! ### Two-dimensional `floor2D` and `Q2D_two_eq` for `G ∈ Conca` -/

/-- The canonical 2D floor `floor2D = [0, 1] ⊆ ℝ^1` is a valid floor. -/
theorem isValidFloor_floor2D : IsValidFloor (d := 2) (by decide) floor2D := by
  rw [isValidFloor_def]
  let e1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hImg : floor2D = e1.symm '' Set.Icc (0 : ℝ) 1 := by
    ext z
    simp only [mem_floor2D_iff, Set.mem_image]
    constructor
    · intro hz
      refine ⟨z 0, hz, ?_⟩
      ext i; fin_cases i; rfl
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hcomp : IsCompact floor2D := by
    rw [hImg]
    exact isCompact_Icc.image e1.symm.continuous
  have hconv : Convex ℝ floor2D := by
    intro x hx y hy a b ha hb hab
    rw [mem_floor2D_iff] at hx hy ⊢
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    rw [h0]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hvol : volume floor2D = 1 := by
    have hmp1 := PiLp.volume_preserving_ofLp (Fin 1)
    have hmp2 := volume_preserving_funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 1) => z 0) volume volume :=
      hmp2.comp hmp1
    have hpre : (fun z : EuclideanSpace ℝ (Fin 1) => z 0) ⁻¹' Set.Icc (0 : ℝ) 1 = floor2D := by
      ext z; simp [mem_floor2D_iff]
    rw [← hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    simp
  exact ⟨hcomp, hconv, hvol⟩

/-- Measure-preserving identification of integrals over `floor2D ⊆ ℝ^1` with `[0, 1] ⊆ ℝ`. -/
theorem setIntegral_floor2D_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ z in floor2D, f (z 0) = ∫ x in (0 : ℝ)..1, f x := by
  have hmp1 := PiLp.volume_preserving_ofLp (Fin 1)
  have hmp2 := volume_preserving_funUnique (Fin 1) ℝ
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e1 volume volume := hmp2.comp hmp1
  have hpre : e1 ⁻¹' Set.Icc (0 : ℝ) 1 = floor2D := by
    ext z; simp [e1, mem_floor2D_iff]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator isValidFloor_floor2D.isCompact.measurableSet,
    ← integral_indicator measurableSet_Icc]
  rw [← hmp.integral_comp' (Set.Icc (0 : ℝ) 1 |>.indicator f)]
  congr 1
  funext z
  change floor2D.indicator (fun z => f (z 0)) z =
    (Set.Icc (0 : ℝ) 1).indicator f (e1 z)
  rw [← Set.indicator_comp_right, hpre]
  rfl

/-- For `G ∈ Conca`, its hypograph `hypograph G` belongs to `SubPrism floor2D`. -/
theorem hypograph_mem_subPrism_of_mem_conca {G : ℝ → ℝ} (hG : G ∈ Conca) :
    hypograph G ∈ SubPrism (d := 2) (by decide) floor2D := by
  rcases (mem_conca_iff G).mp hG with ⟨hG_conc, hG_cont, hG_nn, hG_int⟩
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  have hH0 : 0 ≤ H := by
    have h0 := hH 0 ⟨le_rfl, zero_le_one⟩
    have hnn := hG_nn 0 ⟨le_rfl, zero_le_one⟩
    rw [Real.norm_of_nonneg hnn] at h0
    linarith
  have hclosed : IsClosed (hypograph G) := by
    let S1 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Icc (0 : ℝ) 1}
    let S2 : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1}
    have hS1 : IsClosed S1 := isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous
    have hS2 : IsClosed S2 := isClosed_le continuous_const (EuclideanSpace.proj 1).continuous
    have hsub : hypograph G = (S1 ∩ S2) ∩ (fun p : EuclideanSpace ℝ (Fin 2) => p 1 - G (p 0)) ⁻¹'
        Set.Iic 0 := by
      ext p
      simp only [mem_hypograph_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        Set.mem_ofPred_eq, S1, S2, sub_nonpos]
      tauto
    rw [hsub]
    have hcont_G : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) => G (p 0)) (S1 ∩ S2) :=
      hG_cont.comp (EuclideanSpace.proj 0).continuous.continuousOn fun p hp => hp.1
    have hcont_y : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) => p 1) (S1 ∩ S2) :=
      (EuclideanSpace.proj 1).continuous.continuousOn
    exact (hcont_y.sub hcont_G).preimage_isClosed_of_isClosed (hS1.inter hS2) isClosed_Iic
  have hcomp : IsCompact (hypograph G) := by
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      (splitLastEquiv (d := 2) (by decide)).symm '' (floor2D ×ˢ Set.Icc 0 H)
    have hB_comp : IsCompact B :=
      (isValidFloor_floor2D.isCompact.prod isCompact_Icc).image
        (splitLastEquiv (d := 2) (by decide)).symm.continuous
    refine hB_comp.of_isClosed_subset hclosed fun p hp => ?_
    rw [mem_hypograph_iff] at hp
    refine ⟨(initCoords (by decide) p, lastCoord (by decide) p), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_floor2D_iff, initCoords_apply]; exact hp.1
    · rw [lastCoord_apply]; exact hp.2.1
    · rw [lastCoord_apply]
      have hb := hH (p 0) hp.1
      rw [Real.norm_of_nonneg (hG_nn (p 0) hp.1)] at hb
      exact hp.2.2.trans hb
    · rw [splitLastEquiv_symm_apply, appendCoord_init_last]
  have hconv : Convex ℝ (hypograph G) := by
    intro p hp q hq a b ha hb hab
    rw [mem_hypograph_iff] at hp hq ⊢
    have h0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
    have h1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
    rw [h0, h1]
    refine ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
      by nlinarith [hp.2.1, hq.2.1], ?_⟩
    have hconc := hG_conc.2 hp.1 hq.1 ha hb hab
    simp only [smul_eq_mul] at hconc
    nlinarith [hp.2.2, hq.2.2]
  have hfloor : IsFloor (d := 2) (by decide) floor2D (hypograph G) := by
    rw [isFloor_def]
    refine ⟨hcomp, hconv, fun p hp => by
      rw [lastCoord_apply]; exact ((mem_hypograph_iff G p).mp hp).2.1, ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq, mem_hypograph_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨hp0, _, _⟩, hp1⟩
      refine ⟨initCoords (by decide) p, ?_, ?_⟩
      · rw [mem_floor2D_iff, initCoords_apply]; exact hp0
      · apply (splitLastEquiv (d := 2) (by decide)).injective
        rw [splitLastEquiv_apply, splitLastEquiv_apply, initCoords_embedFloor,
          lastCoord_embedFloor, hp1]
    · rintro ⟨z, hz, rfl⟩
      have hz' : z 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_floor2D_iff z).mp hz
      have h0 : embedFloor (d := 2) (by decide) z 0 = z 0 := by
        have := initCoords_apply (d := 2) (by decide) (embedFloor (by decide) z) 0
        rw [initCoords_embedFloor] at this
        exact this.symm
      have h1 : embedFloor (d := 2) (by decide) z 1 = 0 := by
        have := lastCoord_embedFloor (d := 2) (by decide) z
        rw [lastCoord_apply] at this
        exact this
      exact ⟨⟨h0 ▸ hz', h1 ▸ le_rfl, h1 ▸ h0 ▸ hG_nn (z 0) hz'⟩, lastCoord_embedFloor _ z⟩
  have hsub : IsSubPrism (d := 2) (by decide) floor2D (hypograph G) := by
    rw [isSubPrism_def]
    refine ⟨hfloor, H, hH0, fun p hp => ?_⟩
    rw [mem_hypograph_iff] at hp
    have hb := hH (p 0) hp.1
    rw [Real.norm_of_nonneg (hG_nn (p 0) hp.1)] at hb
    refine ⟨?_, ?_⟩
    · rw [mem_floor2D_iff, initCoords_apply]; exact hp.1
    · rw [lastCoord_apply]; exact hp.2.2.trans hb
  have hvol : volume (hypograph G) = 1 := by
    let e := splitLastEquiv (d := 2) (by decide)
    have hmp := volume_preserving_splitLastEquiv (d := 2) (by decide)
    have hK' : MeasurableSet (e '' hypograph G) := by
      have hEq : e '' hypograph G = e.symm ⁻¹' hypograph G :=
        e.toEquiv.image_eq_preimage_symm (hypograph G)
      rw [hEq]
      exact hcomp.measurableSet.preimage e.symm.continuous.measurable
    have hvol_eq : volume (hypograph G) = (volume.prod volume) (e '' hypograph G) := by
      have hpre : e ⁻¹' (e '' hypograph G) = hypograph G :=
        Set.preimage_image_eq _ e.injective
      have h2 := hmp.measure_preimage hK'.nullMeasurableSet
      rw [hpre] at h2
      exact h2
    rw [hvol_eq, Measure.prod_apply hK']
    have hzero : ∫⁻ z in floor2Dᶜ, volume (Prod.mk z ⁻¹' (e '' hypograph G)) = 0 := by
      refine setLIntegral_eq_zero isValidFloor_floor2D.isCompact.measurableSet.compl fun z hz => ?_
      have hempty : Prod.mk z ⁻¹' (e '' hypograph G) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, hEq⟩
        have h1 := congrArg Prod.fst hEq
        simp only [e, splitLastEquiv_apply] at h1
        have hp0 : initCoords (by decide) p ∈ floor2D := by
          rw [mem_floor2D_iff, initCoords_apply]; exact ((mem_hypograph_iff G p).mp hp).1
        exact hz (h1 ▸ hp0)
      simp [hempty]
    have hsplit := lintegral_add_compl (μ := volume)
      (fun z => volume (Prod.mk z ⁻¹' (e '' hypograph G)))
      isValidFloor_floor2D.isCompact.measurableSet
    rw [← hsplit, hzero, add_zero]
    have hcongr : ∫⁻ z in floor2D, volume (Prod.mk z ⁻¹' (e '' hypograph G)) =
        ∫⁻ z in floor2D, ENNReal.ofReal (G (z 0)) := by
      refine setLIntegral_congr_fun isValidFloor_floor2D.isCompact.measurableSet fun z hz => ?_
      dsimp only
      have hz' : z 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_floor2D_iff z).mp hz
      have hslice : Prod.mk z ⁻¹' (e '' hypograph G) = Set.Icc 0 (G (z 0)) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨p, hp, hEq⟩
          have h1 := congrArg e.symm hEq
          simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
          rw [h1, splitLastEquiv_symm_apply, mem_hypograph_iff] at hp
          have h0 : appendCoord (d := 2) (by decide) z y 0 = z 0 := by
            have := initCoords_apply (d := 2) (by decide) (appendCoord (by decide) z y) 0
            rw [initCoords_appendCoord] at this
            exact this.symm
          have hy : appendCoord (d := 2) (by decide) z y 1 = y := by
            have := lastCoord_appendCoord (d := 2) (by decide) z y
            rw [lastCoord_apply] at this
            exact this
          rw [h0, hy] at hp
          exact hp.2
        · rintro ⟨hy0, hyle⟩
          refine ⟨appendCoord (by decide) z y, ?_, ?_⟩
          · rw [mem_hypograph_iff]
            have h0 : appendCoord (d := 2) (by decide) z y 0 = z 0 := by
              have := initCoords_apply (d := 2) (by decide) (appendCoord (by decide) z y) 0
              rw [initCoords_appendCoord] at this
              exact this.symm
            have hy : appendCoord (d := 2) (by decide) z y 1 = y := by
              have := lastCoord_appendCoord (d := 2) (by decide) z y
              rw [lastCoord_apply] at this
              exact this
            rw [h0, hy]
            exact ⟨hz', hy0, hyle⟩
          · rw [show e = splitLastEquiv (d := 2) (by decide) from rfl, splitLastEquiv_apply,
              initCoords_appendCoord, lastCoord_appendCoord]
      rw [hslice, Real.volume_Icc, sub_zero]
    rw [hcongr]
    have hIntF : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 1) => G (z 0)) floor2D :=
      (hG_cont.comp (EuclideanSpace.proj 0).continuous.continuousOn
        (fun z hz => (mem_floor2D_iff z).mp hz)).integrableOn_compact isValidFloor_floor2D.isCompact
    have hnnF : 0 ≤ᵐ[volume.restrict floor2D] fun z : EuclideanSpace ℝ (Fin 1) => G (z 0) := by
      change ∀ᵐ z ∂volume.restrict floor2D, 0 ≤ G (z 0)
      rw [ae_restrict_iff' isValidFloor_floor2D.isCompact.measurableSet]
      exact Filter.Eventually.of_forall fun z hz => hG_nn (z 0) ((mem_floor2D_iff z).mp hz)
    rw [← ofReal_integral_eq_lintegral_ofReal hIntF hnnF, setIntegral_floor2D_eq_intervalIntegral,
      hG_int, ENNReal.ofReal_one]
  rw [mem_subPrism_iff]
  exact ⟨hsub, hvol⟩

/-- Two-dimensional identity (`arkiv_version.tex:553`) for `G ∈ Conca`:
`Q2D G 2 = 1 - (1 / 2) * ∫ x in 0..1, (G x)^2`. -/
theorem Q2D_two_eq {G : ℝ → ℝ} (hG : G ∈ Conca) :
    Q2D G 2 = 1 - (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (G x) ^ 2 := by
  have hsub := hypograph_mem_subPrism_of_mem_conca hG
  rcases (mem_conca_iff G).mp hG with ⟨_, _, hG_nn, _⟩
  rw [Q2D_def, Q_two_subPrism_eq isValidFloor_floor2D hsub]
  norm_num
  rw [← setIntegral_floor2D_eq_intervalIntegral (fun x => (G x) ^ 2)]
  refine setIntegral_congr_fun isValidFloor_floor2D.isCompact.measurableSet fun z hz => ?_
  have hz' : z 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_floor2D_iff z).mp hz
  have htop : topFun (d := 2) (by decide) (hypograph G) z = G (z 0) := by
    rw [topFun_def]
    have hS : {y : ℝ | appendCoord (d := 2) (by decide) z y ∈ hypograph G} =
        Set.Icc 0 (G (z 0)) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_hypograph_iff, Set.mem_Icc]
      have h0 : appendCoord (d := 2) (by decide) z y 0 = z 0 := by
        have := initCoords_apply (d := 2) (by decide) (appendCoord (by decide) z y) 0
        rw [initCoords_appendCoord] at this
        exact this.symm
      have hy : appendCoord (d := 2) (by decide) z y 1 = y := by
        have := lastCoord_appendCoord (d := 2) (by decide) z y
        rw [lastCoord_apply] at this
        exact this
      rw [h0, hy]
      exact ⟨fun h => h.2, fun h => ⟨hz', h⟩⟩
    rw [hS, csSup_Icc (hG_nn (z 0) hz')]
  rw [htop]

/-! ### Counterexample to Non-Convex Remark (`arkiv_version.tex:408-410`) -/

/-- Helper: in `ℝ^2`, the Lebesgue measure of a Cartesian rectangle `[a, b] × [c, d]` is
`(b - a) * (d - c)` (in `ENNReal`). -/
private theorem volume_rect2D {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let e := splitLastEquiv (d := 2) (by decide)
  have hmp := volume_preserving_splitLastEquiv (d := 2) (by decide)
  have hpre : e ⁻¹' ({z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc a b} ×ˢ Set.Icc c d) =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, e, splitLastEquiv_apply,
      initCoords_apply, lastCoord_apply]
    rfl
  have hm1 : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc a b} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable
  rw [← hpre, hmp.measure_preimage (hm1.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume)
      ({z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc a b} ×ˢ Set.Icc c d) = _
  rw [Measure.prod_prod]
  have hvol1 : volume {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) := by
    have hmp1 : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 1) => z 0) volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
    have hpre1 : (fun z : EuclideanSpace ℝ (Fin 1) => z 0) ⁻¹' Set.Icc a b =
        {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc a b} := rfl
    rw [← hpre1, hmp1.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  rw [hvol1, Real.volume_Icc, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

/-- Helper: in `ℝ^2`, if a nonzero vector `v = (vx, vy)` maximizes `vx * x + vy * y` at `p` over
`{p, q} ∪ ([0, 1] × {0})`, then `p ∈ frontier (convexHull ℝ ({p, q} ∪ embedFloor '' floor2D))`. -/
private theorem mem_frontier_of_linear_sep2D {p q : EuclideanSpace ℝ (Fin 2)}
    (vx vy : ℝ) (hne : vx ≠ 0 ∨ vy ≠ 0)
    (hq : vx * q 0 + vy * q 1 ≤ vx * p 0 + vy * p 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, vx * t ≤ vx * p 0 + vy * p 1) :
    p ∈ frontier (convexHull ℝ ({p, q} ∪ embedFloor (d := 2) (by decide) '' floor2D)) := by
  let F_emb := embedFloor (d := 2) (by decide) '' floor2D
  have hcomp : IsCompact (convexHull ℝ ({p, q} ∪ F_emb)) :=
    isCompact_convexHull_of_isCompact
      ((isCompact_singleton.union isCompact_singleton).union
        (isValidFloor_floor2D.isCompact.image (continuous_embedFloor (d := 2) (by decide))))
  have hp_mem : p ∈ convexHull ℝ ({p, q} ∪ F_emb) :=
    subset_convexHull ℝ _ (Or.inl (Or.inl rfl))
  rw [mem_frontier_iff_exists_unit_supporting (d := 2) (by decide) (convex_convexHull ℝ _)
    hcomp.isClosed hp_mem]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![vx, vy]
  have hw_inner : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪w, z⟫ = vx * z 0 + vy * z 1 := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [w, mul_comm]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hw0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hw0
    simp [w] at h0 h1
    rcases hne with h | h <;> exact h (by assumption)
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
  have hconv_half : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) |
      ⟪‖w‖⁻¹ • w, z⟫ ≤ ⟪‖w‖⁻¹ • w, p⟫} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left ha hs
    have h2 := mul_le_mul_of_nonneg_left hb ht
    calc s * ⟪‖w‖⁻¹ • w, a⟫ + t * ⟪‖w‖⁻¹ • w, b⟫
        ≤ s * ⟪‖w‖⁻¹ • w, p⟫ + t * ⟪‖w‖⁻¹ • w, p⟫ := add_le_add h1 h2
      _ = (s + t) * ⟪‖w‖⁻¹ • w, p⟫ := by ring
      _ = ⟪‖w‖⁻¹ • w, p⟫ := by rw [hst, one_mul]
  refine convexHull_min ?_ hconv_half
  intro z hz
  simp only [Set.mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg w))
  rw [hw_inner, hw_inner]
  rcases hz with (hz_pq | ⟨u, hu, rfl⟩)
  · rcases hz_pq with (hzp | hzq)
    · rw [hzp]
    · simp only [Set.mem_singleton_iff] at hzq
      rw [hzq]; exact hq
  · have h0 : embedFloor (d := 2) (by decide) u 0 = u 0 := by
      have := initCoords_apply (d := 2) (by decide) (embedFloor (by decide) u) 0
      rw [initCoords_embedFloor] at this
      exact this.symm
    have h1 : embedFloor (d := 2) (by decide) u 1 = 0 := by
      have := lastCoord_embedFloor (d := 2) (by decide) u
      rw [lastCoord_apply] at this
      exact this
    rw [h0, h1, mul_zero, add_zero]
    exact hf (u 0) ((mem_floor2D_iff u).mp hu)

/-- Counterexample to Remark (`arkiv_version.tex:408-410`):
there exists a non-negative measurable function `G : ℝ → ℝ` with `∫ x in 0..1, G x = 1`
whose hypograph `K = hypograph G` has `volume K = 1` yet strictly violates
`Q_K(2) ≤ Q_{UnitPrism}(2) = 1/2`. -/
theorem counterexample_nonconvex_remark :
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G x) ∧
      (∫ x in (0 : ℝ)..1, G x = 1) ∧
      volume (hypograph G) = 1 ∧
      QFloor (d := 2) (by decide) floor2D (UnitPrism (d := 2) (by decide) floor2D) 2 <
        QFloor (d := 2) (by decide) floor2D (hypograph G) 2 := by
  let ε : ℝ := 1 / 1000
  let H : ℝ := 500
  let S : Set ℝ := Set.Icc 0 ε ∪ Set.Icc (1 - ε) 1
  let G : ℝ → ℝ := fun x => if x ∈ S then H else 0
  have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hG_meas : Measurable G := Measurable.ite hS_meas measurable_const measurable_const
  have hG_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G x := fun x _ => by
    dsimp only [G]; split_ifs <;> norm_num [H]
  have hG_int : ∫ x in (0 : ℝ)..1, G x = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hEq : Set.indicator (Set.Icc (0 : ℝ) 1) G =
        fun x => (Set.Icc 0 ε).indicator (fun _ => H) x +
          (Set.Icc (1 - ε) 1).indicator (fun _ => H) x := by
      funext x
      by_cases h1 : x ∈ Set.Icc 0 ε
      · have h2 : x ∉ Set.Icc (1 - ε) 1 := by intro h; norm_num [ε] at h1 h; linarith
        have h01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨h1.1, by norm_num [ε] at h1; linarith⟩
        rw [Set.indicator_of_mem h01, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          add_zero]
        exact ite_eq_left (Or.inl h1)
      · by_cases h2 : x ∈ Set.Icc (1 - ε) 1
        · have h01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [ε] at h2; linarith, h2.2⟩
          rw [Set.indicator_of_mem h01, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            zero_add]
          exact ite_eq_left (Or.inr h2)
        · have hS : x ∉ S := fun h => h.elim h1 h2
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
          by_cases h01 : x ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem h01]
            exact ite_eq_right hS
          · rw [Set.indicator_of_notMem h01]
    have hI1 : Integrable ((Set.Icc 0 ε).indicator (fun _ : ℝ => H)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hI2 : Integrable ((Set.Icc (1 - ε) 1).indicator (fun _ : ℝ => H)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    rw [← integral_indicator measurableSet_Icc, hEq, integral_add hI1 hI2,
      integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ measurableSet_Icc]
    simp only [smul_eq_mul, Measure.real, Real.volume_Icc]
    norm_num [ε, H]
  let RL : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc 0 ε ∧ p 1 ∈ Set.Icc 0 H}
  let RR : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (1 - ε) 1 ∧ p 1 ∈ Set.Icc 0 H}
  have hRL_meas : MeasurableSet RL :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)
  have hRR_meas : MeasurableSet RR :=
    (measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)
  have hRL_RR_disj : Disjoint RL RR := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 := hp1.1.2
    have h2 := hp2.1.1
    norm_num [ε] at h1 h2
    linarith
  have hK_sup : RL ∪ RR ⊆ hypograph G := by
    rintro p (⟨hp0, hp1⟩ | ⟨hp0, hp1⟩)
    · rw [mem_hypograph_iff]
      refine ⟨⟨hp0.1, by norm_num [ε] at hp0; linarith⟩, hp1.1, ?_⟩
      have hpS : p 0 ∈ S := Or.inl hp0
      have hGval : G (p 0) = H := ite_eq_left hpS
      rw [hGval]
      exact hp1.2
    · rw [mem_hypograph_iff]
      refine ⟨⟨by norm_num [ε] at hp0; linarith, hp0.2⟩, hp1.1, ?_⟩
      have hpS : p 0 ∈ S := Or.inr hp0
      have hGval : G (p 0) = H := ite_eq_left hpS
      rw [hGval]
      exact hp1.2
  have hK_sub : hypograph G ⊆ (RL ∪ RR) ∪ {p | lastCoord (d := 2) (by decide) p = 0} := by
    intro p hp
    rw [mem_hypograph_iff] at hp
    by_cases h1 : p 0 ∈ Set.Icc 0 ε
    · have hp1 : p 1 ≤ H := by
        have hS : p 0 ∈ S := Or.inl h1
        have hGval : G (p 0) = H := ite_eq_left hS
        rw [hGval] at hp
        exact hp.2.2
      exact Or.inl (Or.inl ⟨h1, hp.2.1, hp1⟩)
    · by_cases h2 : p 0 ∈ Set.Icc (1 - ε) 1
      · have hp1 : p 1 ≤ H := by
          have hS : p 0 ∈ S := Or.inr h2
          have hGval : G (p 0) = H := ite_eq_left hS
          rw [hGval] at hp
          exact hp.2.2
        exact Or.inl (Or.inr ⟨h2, hp.2.1, hp1⟩)
      · have hp1 : p 1 ≤ 0 := by
          have hS : p 0 ∉ S := fun h => h.elim h1 h2
          have hGval : G (p 0) = 0 := ite_eq_right hS
          rw [hGval] at hp
          exact hp.2.2
        refine Or.inr ?_
        change lastCoord (d := 2) (by decide) p = 0
        rw [lastCoord_apply]
        exact le_antisymm hp1 hp.2.1
  have hvol_union : volume (RL ∪ RR) = 1 := by
    rw [measure_union hRL_RR_disj hRR_meas,
      volume_rect2D (by norm_num [ε]) (by norm_num [H]),
      volume_rect2D (by norm_num [ε]) (by norm_num [H]),
      ← ENNReal.ofReal_add (by norm_num [ε, H]) (by norm_num [ε, H])]
    norm_num [ε, H]
  have hK_vol : volume (hypograph G) = 1 := by
    apply le_antisymm
    · calc volume (hypograph G)
          ≤ volume ((RL ∪ RR) ∪ {p | lastCoord (d := 2) (by decide) p = 0}) :=
              measure_mono hK_sub
        _ ≤ volume (RL ∪ RR) + volume {p | lastCoord (d := 2) (by decide) p = 0} :=
              measure_union_le _ _
        _ = 1 := by rw [hvol_union, volume_lastCoord_eq_zero (by decide), add_zero]
    · rw [← hvol_union]
      exact measure_mono hK_sup
  refine ⟨G, hG_meas, hG_nn, hG_int, hK_vol, ?_⟩
  rw [Q_two_unitPrism isValidFloor_floor2D]
  norm_num
  let F_emb := embedFloor (d := 2) (by decide) '' floor2D
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (hypograph G)
  have hν_prob : IsProbabilityMeasure ν := by constructor; simp [ν, hK_vol]
  let e2 : (Fin 2 → EuclideanSpace ℝ (Fin 2)) ≃ᵐ
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow
  have hmp2 : MeasurePreserving e2 (Measure.pi (fun _ : Fin 2 => ν)) (ν.prod ν) :=
    MeasureTheory.measurePreserving_finTwoArrow ν
  let E_good : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {p | InConvexPositionWithFloor F_emb ![p.1, p.2]}
  have hE_closed : IsClosed E_good := by
    have hcl := isClosed_inConvexPositionWithFloor (d := 2) (by decide) (n := 2)
      (isValidFloor_floor2D.isCompact.image (continuous_embedFloor (d := 2) (by decide)))
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        ![p.1, p.2]) := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact hcl.preimage hcont
  have hpre_good : e2 ⁻¹' E_good = {u : Fin 2 → EuclideanSpace ℝ (Fin 2) |
      InConvexPositionWithFloor F_emb u} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_good, e2, MeasurableEquiv.finTwoArrow_apply]
    have hu : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    rw [hu]
  have hQ_eq : QFloor (d := 2) (by decide) floor2D (hypograph G) 2 = (ν.prod ν).real E_good := by
    rw [QFloor_def, Q_def, uniformMeasureOn_of_volume_eq_one hK_vol, Measure.real, Measure.real,
      ← hpre_good, hmp2.measure_preimage hE_closed.measurableSet.nullMeasurableSet]
  rw [hQ_eq]
  let rect (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d}
  have hrect_meas : ∀ a b c d, MeasurableSet (rect a b c d) := fun a b c d =>
    (measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)
  let R1 := rect 0 (1 / 1000) 1 500
  let R2 := rect (999 / 1000) 1 1 500
  let AL := rect 0 (1 / 3000) 260 350
  let BL := rect (2 / 3000) (1 / 1000) 350 500
  let AR := rect (1 - 1 / 3000) 1 260 350
  let BR := rect (1 - 1 / 1000) (1 - 2 / 3000) 350 500
  have hR1_sub : R1 ⊆ hypograph G := fun p hp =>
    hK_sup (Or.inl ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩)
  have hR2_sub : R2 ⊆ hypograph G := fun p hp =>
    hK_sup (Or.inr ⟨by norm_num [ε]; exact hp.1, by linarith [hp.2.1], hp.2.2⟩)
  have hAL_sub : AL ⊆ hypograph G := fun p hp =>
    hK_sup (Or.inl ⟨⟨hp.1.1, by norm_num [ε]; linarith [hp.1.2]⟩,
      by linarith [hp.2.1], by norm_num [H]; linarith [hp.2.2]⟩)
  have hBL_sub : BL ⊆ hypograph G := fun p hp =>
    hK_sup (Or.inl ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by linarith [hp.2.1], hp.2.2⟩)
  have hAR_sub : AR ⊆ hypograph G := fun p hp =>
    hK_sup (Or.inr ⟨⟨by norm_num [ε]; linarith [hp.1.1], hp.1.2⟩,
      by linarith [hp.2.1], by norm_num [H]; linarith [hp.2.2]⟩)
  have hBR_sub : BR ⊆ hypograph G := fun p hp =>
    hK_sup (Or.inr ⟨⟨hp.1.1, by linarith [hp.1.2]⟩,
      by linarith [hp.2.1], hp.2.2⟩)
  have hgood_pair : ∀ (p q : EuclideanSpace ℝ (Fin 2)),
      p ∈ frontier (convexHull ℝ ({p, q} ∪ F_emb)) →
      q ∈ frontier (convexHull ℝ ({q, p} ∪ F_emb)) →
      (p, q) ∈ E_good := by
    intro p q hp hq
    change InConvexPositionWithFloor F_emb ![p, q]
    rw [inConvexPositionWithFloor_def]
    have hrange : Set.range (![p, q] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = {p, q} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    intro i
    rw [hrange]
    fin_cases i
    · exact hp
    · rw [Set.pair_comm]; exact hq
  have hE1_sub : R1 ×ˢ R2 ⊆ E_good := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    refine hgood_pair p q ?_ ?_
    · exact mem_frontier_of_linear_sep2D (-500) 1 (Or.inr one_ne_zero)
        (by linarith [hp.1.2, hp.2.1, hq.1.1, hq.2.2])
        (fun t ht => by linarith [ht.1, hp.1.2, hp.2.1])
    · exact mem_frontier_of_linear_sep2D 500 1 (Or.inr one_ne_zero)
        (by linarith [hp.1.2, hp.2.2, hq.1.1, hq.2.1])
        (fun t ht => by linarith [ht.2, hq.1.1, hq.2.1])
  have hE2_sub : R2 ×ˢ R1 ⊆ E_good := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    refine hgood_pair p q ?_ ?_
    · exact mem_frontier_of_linear_sep2D 500 1 (Or.inr one_ne_zero)
        (by linarith [hq.1.2, hq.2.2, hp.1.1, hp.2.1])
        (fun t ht => by linarith [ht.2, hp.1.1, hp.2.1])
    · exact mem_frontier_of_linear_sep2D (-500) 1 (Or.inr one_ne_zero)
        (by linarith [hq.1.2, hq.2.1, hp.1.1, hp.2.2])
        (fun t ht => by linarith [ht.1, hq.1.2, hq.2.1])
  have hE3_sub : AL ×ˢ BL ⊆ E_good := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    refine hgood_pair p q ?_ ?_
    · exact mem_frontier_of_linear_sep2D (-750000) 1 (Or.inr one_ne_zero)
        (by linarith [hp.1.2, hp.2.1, hq.1.1, hq.2.2])
        (fun t ht => by linarith [ht.1, hp.1.2, hp.2.1])
    · exact mem_frontier_of_linear_sep2D 0 1 (Or.inr one_ne_zero)
        (by linarith [hp.2.2, hq.2.1])
        (fun t _ => by linarith [hq.2.1])
  have hE4_sub : BL ×ˢ AL ⊆ E_good := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    refine hgood_pair p q ?_ ?_
    · exact mem_frontier_of_linear_sep2D 0 1 (Or.inr one_ne_zero)
        (by linarith [hq.2.2, hp.2.1])
        (fun t _ => by linarith [hp.2.1])
    · exact mem_frontier_of_linear_sep2D (-750000) 1 (Or.inr one_ne_zero)
        (by linarith [hq.1.2, hq.2.1, hp.1.1, hp.2.2])
        (fun t ht => by linarith [ht.1, hq.1.2, hq.2.1])
  have hE5_sub : AR ×ˢ BR ⊆ E_good := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    refine hgood_pair p q ?_ ?_
    · exact mem_frontier_of_linear_sep2D 750000 1 (Or.inr one_ne_zero)
        (by linarith [hp.1.1, hp.2.1, hq.1.2, hq.2.2])
        (fun t ht => by linarith [ht.2, hp.1.1, hp.2.1])
    · exact mem_frontier_of_linear_sep2D 0 1 (Or.inr one_ne_zero)
        (by linarith [hp.2.2, hq.2.1])
        (fun t _ => by linarith [hq.2.1])
  have hE6_sub : BR ×ˢ AR ⊆ E_good := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    refine hgood_pair p q ?_ ?_
    · exact mem_frontier_of_linear_sep2D 0 1 (Or.inr one_ne_zero)
        (by linarith [hq.2.2, hp.2.1])
        (fun t _ => by linarith [hp.2.1])
    · exact mem_frontier_of_linear_sep2D 750000 1 (Or.inr one_ne_zero)
        (by linarith [hq.1.1, hq.2.1, hp.1.2, hp.2.2])
        (fun t ht => by linarith [ht.2, hq.1.1, hq.2.1])
  have hprod_val : ∀ {A B : Set (EuclideanSpace ℝ (Fin 2))},
      MeasurableSet A → MeasurableSet B → A ⊆ hypograph G → B ⊆ hypograph G →
      (ν.prod ν) (A ×ˢ B) = volume A * volume B := by
    intro A B hAm hBm hAs hBs
    rw [Measure.prod_prod]
    simp only [ν, Measure.restrict_apply hAm, Measure.restrict_apply hBm,
      Set.inter_eq_left.mpr hAs, Set.inter_eq_left.mpr hBs]
  let sets : Fin 6 → Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    ![R1 ×ˢ R2, R2 ×ˢ R1, AL ×ˢ BL, BL ×ˢ AL, AR ×ˢ BR, BR ×ˢ AR]
  have hsets_meas : ∀ i : Fin 6, MeasurableSet (sets i) := by
    intro i; fin_cases i <;> exact (hrect_meas _ _ _ _).prod (hrect_meas _ _ _ _)
  let idx (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℕ :=
    if pq.1 0 ≤ 1 / 1000 ∧ 999 / 1000 ≤ pq.2 0 then 0
    else if 999 / 1000 ≤ pq.1 0 ∧ pq.2 0 ≤ 1 / 1000 then 1
    else if pq.1 0 ≤ 1 / 3000 ∧ pq.2 0 ≤ 1 / 1000 then 2
    else if pq.1 0 ≤ 1 / 1000 ∧ pq.2 0 ≤ 1 / 3000 then 3
    else if 1 - 1 / 3000 ≤ pq.1 0 then 4
    else 5
  have hidx : ∀ (i : Fin 6) (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      pq ∈ sets i → idx pq = i.1 := by
    intro i pq hpq
    fin_cases i <;> dsimp only [sets, idx] at hpq ⊢
    · rcases hpq with ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩
      exact ite_eq_left ⟨hp1.2, hq1.1⟩
    · rcases hpq with ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩
      rw [ite_eq_right (fun h => by linarith [h.1, hp1.1]), ite_eq_left ⟨hp1.1, hq1.2⟩]
    · rcases hpq with ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩
      rw [ite_eq_right (fun h => by linarith [h.2, hq1.2]),
        ite_eq_right (fun h => by linarith [h.1, hp1.2]), ite_eq_left ⟨hp1.2, hq1.2⟩]
    · rcases hpq with ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩
      rw [ite_eq_right (fun h => by linarith [h.2, hq1.2]),
        ite_eq_right (fun h => by linarith [h.1, hp1.2]),
        ite_eq_right (fun h => by linarith [h.1, hp1.1]), ite_eq_left ⟨hp1.2, hq1.2⟩]
    · rcases hpq with ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩
      rw [ite_eq_right (fun h => by linarith [h.1, hp1.1]),
        ite_eq_right (fun h => by linarith [h.2, hq1.1]),
        ite_eq_right (fun h => by linarith [h.1, hp1.1]),
        ite_eq_right (fun h => by linarith [h.1, hp1.1]), ite_eq_left hp1.1]
    · rcases hpq with ⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩
      rw [ite_eq_right (fun h => by linarith [h.1, hp1.1]),
        ite_eq_right (fun h => by linarith [h.2, hq1.1]),
        ite_eq_right (fun h => by linarith [h.1, hp1.1]),
        ite_eq_right (fun h => by linarith [h.1, hp1.1]),
        ite_eq_right (fun h => by linarith [hp1.2])]
  have hsets_disj : Pairwise (fun i j => Disjoint (sets i) (sets j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro pq hi hj
    exact hij (Fin.ext ((hidx i pq hi).symm.trans (hidx j pq hj)))
  have hunion_sub : (⋃ i : Fin 6, sets i) ⊆ E_good := by
    refine Set.iUnion_subset fun i => ?_
    fin_cases i
    · exact hE1_sub
    · exact hE2_sub
    · exact hE3_sub
    · exact hE4_sub
    · exact hE5_sub
    · exact hE6_sub
  have hvR1 : volume R1 = ENNReal.ofReal (499 / 1000) := by
    dsimp only [R1, rect]
    rw [volume_rect2D (by norm_num) (by norm_num)]
    norm_num
  have hvR2 : volume R2 = ENNReal.ofReal (499 / 1000) := by
    dsimp only [R2, rect]
    rw [volume_rect2D (by norm_num) (by norm_num)]
    norm_num
  have hvAL : volume AL = ENNReal.ofReal (3 / 100) := by
    dsimp only [AL, rect]
    rw [volume_rect2D (by norm_num) (by norm_num)]
    norm_num
  have hvBL : volume BL = ENNReal.ofReal (5 / 100) := by
    dsimp only [BL, rect]
    rw [volume_rect2D (by norm_num) (by norm_num)]
    norm_num
  have hvAR : volume AR = ENNReal.ofReal (3 / 100) := by
    dsimp only [AR, rect]
    rw [volume_rect2D (by norm_num) (by norm_num)]
    norm_num
  have hvBR : volume BR = ENNReal.ofReal (5 / 100) := by
    dsimp only [BR, rect]
    rw [volume_rect2D (by norm_num) (by norm_num)]
    norm_num
  have hm1 : ENNReal.ofReal (499 / 1000) * ENNReal.ofReal (499 / 1000) =
      ENNReal.ofReal (249001 / 1000000) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hm2 : ENNReal.ofReal (3 / 100) * ENNReal.ofReal (5 / 100) =
      ENNReal.ofReal (1500 / 1000000) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hm3 : ENNReal.ofReal (5 / 100) * ENNReal.ofReal (3 / 100) =
      ENNReal.ofReal (1500 / 1000000) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hsum_ge : ENNReal.ofReal (504002 / 1000000 : ℝ) ≤ (ν.prod ν) E_good := by
    calc ENNReal.ofReal (504002 / 1000000 : ℝ)
        = ∑ i : Fin 6, (ν.prod ν) (sets i) := by
          rw [Fin.sum_univ_six]
          change ENNReal.ofReal (504002 / 1000000 : ℝ) =
            (ν.prod ν) (R1 ×ˢ R2) + (ν.prod ν) (R2 ×ˢ R1) + (ν.prod ν) (AL ×ˢ BL) +
            (ν.prod ν) (BL ×ˢ AL) + (ν.prod ν) (AR ×ˢ BR) + (ν.prod ν) (BR ×ˢ AR)
          rw [hprod_val (hrect_meas _ _ _ _) (hrect_meas _ _ _ _) hR1_sub hR2_sub,
            hprod_val (hrect_meas _ _ _ _) (hrect_meas _ _ _ _) hR2_sub hR1_sub,
            hprod_val (hrect_meas _ _ _ _) (hrect_meas _ _ _ _) hAL_sub hBL_sub,
            hprod_val (hrect_meas _ _ _ _) (hrect_meas _ _ _ _) hBL_sub hAL_sub,
            hprod_val (hrect_meas _ _ _ _) (hrect_meas _ _ _ _) hAR_sub hBR_sub,
            hprod_val (hrect_meas _ _ _ _) (hrect_meas _ _ _ _) hBR_sub hAR_sub,
            hvR1, hvR2, hvAL, hvBL, hvAR, hvBR, hm1, hm2, hm3]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ = ∑' i : Fin 6, (ν.prod ν) (sets i) := (tsum_fintype _).symm
      _ = (ν.prod ν) (⋃ i : Fin 6, sets i) :=
          (measure_iUnion hsets_disj hsets_meas).symm
      _ ≤ (ν.prod ν) E_good := measure_mono hunion_sub
  have hreal_ge : (504002 / 1000000 : ℝ) ≤ (ν.prod ν).real E_good := by
    have h := ENNReal.toReal_mono (measure_ne_top (ν.prod ν) E_good) hsum_ge
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  linarith

end

end Papers.arxiv_2411_08456
