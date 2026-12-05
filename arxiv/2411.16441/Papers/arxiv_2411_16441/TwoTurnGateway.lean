module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16441.TwoTurnEuclidean

/-!
# Nearest-Gateway Chord Lengths and Mecke Inner Expectation (Section 5)

This module proves the exact 1D chord-length formulas for the nearest-gateway reachable set
`nearestGatewayBranchReachableSet t (η + Measure.dirac q)` and the conditional Mecke inner
expectation (`eq:conditional-SG`) used in the spatial proof of **Theorem 5.1** (`eq:SG`):

1. `atom_mem_Ico_and_cos_ne_zero` and `expNeg_lintegral_top_ite`: atom regularity and the
   `∞`-indicator Laplace functional identity.
2. `planarChordLengthENN_nearestGateway_gatewayLine`: chord length $2(t - |x(q)|)$ along the
   unique nearest-gateway line `q`.
3. `planarChordLengthENN_nearestGateway_otherLine`: chord length $\ell_{\mathrm{G}}(t; \sigma p,
   \alpha, s, \gamma)$ along every other residual line `q'`.
4. `mecke_inner_gateway_eq`: exact evaluation of the Mecke inner expectation for a fixed gateway
   line `q ∈ hitBox t`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Atom Regularity and `∞`-Indicator Identity -/

theorem expNeg_lintegral_top_ite {X : Type*} [MeasurableSpace X]
    (η : Measure X) {A : Set X} (hA : MeasurableSet A) {h : X → ℝ≥0∞}
    [Decidable (η A = 0)] [DecidablePred (· ∈ A)] :
    (if η A = 0 then (ENNReal.expNeg (∫⁻ x, h x ∂η) : ℝ≥0∞) else 0) =
      ENNReal.expNeg (∫⁻ x, (if x ∈ A then ∞ else h x) ∂η) := by
  by_cases h0 : η A = 0
  · simp only [h0, ↓reduceIte]; congr 2
    have hnotA : ∀ᵐ x ∂η, x ∉ A :=
      ae_iff.mpr (by simpa only [Classical.not_not, ofPred_mem_eq] using h0)
    exact lintegral_congr_ae (hnotA.mono fun x hx ↦ by simp [hx])
  · simp only [h0, ↓reduceIte]
    have htop : (∫⁻ x, (if x ∈ A then ∞ else h x) ∂η) = ∞ :=
      top_unique <| calc
        ∞ = ∞ * η A := (ENNReal.top_mul h0).symm
        _ = ∫⁻ _ in A, (∞ : ℝ≥0∞) ∂η := (setLIntegral_const A ∞).symm
        _ = ∫⁻ x in A, (if x ∈ A then ∞ else h x) ∂η :=
          setLIntegral_congr_fun hA fun x hx ↦ by simp [hx]
        _ ≤ ∫⁻ x, (if x ∈ A then ∞ else h x) ∂η := setLIntegral_le_lintegral A _
    rw [htop, ENNReal.expNeg_top, ENNReal.coe_zero]

theorem atom_mem_Ico_and_cos_ne_zero {η : Measure (ℝ × ℝ)}
    (hsupp : η ((Ico 0 π)ᶜ ×ˢ univ) = 0) (hpi2 : η ({π / 2} ×ˢ univ) = 0)
    {q : ℝ × ℝ} (hq1 : 1 ≤ η {q}) : q.1 ∈ Ico 0 π ∧ cos q.1 ≠ 0 := by
  have hq_ang : q.1 ∈ Ico 0 π := by
    by_contra hnot
    have hsub : ({q} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
      singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
    exact absurd (hq1.trans ((measure_mono hsub).trans hsupp.le)) (by norm_num)
  have hq_ne : q.1 ≠ π / 2 := fun heq ↦ by
    have hsub : ({q} : Set (ℝ × ℝ)) ⊆ {π / 2} ×ˢ univ :=
      singleton_subset_iff.mpr ⟨heq, mem_univ _⟩
    exact absurd (hq1.trans ((measure_mono hsub).trans hpi2.le)) (by norm_num)
  refine ⟨hq_ang, fun hc ↦ ?_⟩
  rcases cos_eq_zero_iff.mp hc with ⟨k, hk⟩
  have h1 : (-1 : ℝ) < k := by nlinarith [hq_ang.1, pi_pos]
  have h2 : (k : ℝ) < 1 := by nlinarith [hq_ang.2, pi_pos]
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero] at hk
  exact hq_ne (by linarith)

private theorem unique_gateway_atom_eq {η : Measure (ℝ × ℝ)} (hint : η.IsIntegerValued)
    {q q₁ : ℝ × ℝ} (hq_cos : cos q.1 ≠ 0) (hclose : η (strictCloserSet q) = 0)
    (hno_tie : ∀ q' ∈ η.positiveSingletons,
      |xAxisIntersectionCoord q'.1 q'.2| ≠ |xAxisIntersectionCoord q.1 q.2|)
    (hm₁ : 1 ≤ (η + Measure.dirac q) {q₁}) (hcl₁ : (η + Measure.dirac q) (strictCloserSet q₁) = 0)
    (hq₁_cos : cos q₁.1 ≠ 0) : q₁ = q := by
  by_contra hne
  have hq₁_η : q₁ ∈ η.positiveSingletons := by
    rw [Measure.mem_positiveSingletons_iff]; intro h0
    have : (η + Measure.dirac q) {q₁} = 0 := by simp [h0, hne]
    rw [this] at hm₁; exact absurd hm₁ (by norm_num)
  rcases lt_or_gt_of_ne (hno_tie q₁ hq₁_η) with hlt | hgt
  · have h1' := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq₁_η)
    exact absurd (h1'.trans ((measure_mono (singleton_subset_iff.mpr
      ((mem_strictCloserSet_iff hq_cos hq₁_cos).mpr hlt))).trans hclose.le)) (by norm_num)
  · have h1' : (1 : ℝ≥0∞) ≤ (η + Measure.dirac q) (strictCloserSet q₁) :=
      calc
        (1 : ℝ≥0∞) = Measure.dirac q (strictCloserSet q₁) := by
          rw [Measure.dirac_apply' _ (measurableSet_strictCloserSet _),
            indicator_of_mem ((mem_strictCloserSet_iff hq₁_cos hq_cos).mpr hgt), Pi.one_apply]
        _ ≤ (η + Measure.dirac q) (strictCloserSet q₁) := by simp
    rw [hcl₁] at h1'; exact absurd h1' (by norm_num)

/-! ## Paper Hesse Line Parameterization and Exact Chord Lengths -/

private noncomputable def paperLineParam (α p u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-p * sin α + u * cos α, p * cos α + u * sin α]

private theorem isometry_paperLineParam (α p : ℝ) : Isometry (paperLineParam α p) := by
  intro u v; rw [edist_dist, edist_dist]; congr 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [paperLineParam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  have hsq : |-p * sin α + u * cos α - (-p * sin α + v * cos α)| ^ 2 +
      |p * cos α + u * sin α - (p * cos α + v * sin α)| ^ 2 = (u - v) ^ 2 := by
    rw [sq_abs, sq_abs]
    have hsc := cos_sq_add_sin_sq α; nlinarith [sq_nonneg (u - v)]
  rw [hsq, Real.sqrt_sq_eq_abs]

private theorem paperLineParam_eq_planarLineParam (q : ℝ × ℝ) (v : ℝ) :
    Geometry.planarLineParam q.1 q.2 v =
      paperLineParam (toPaperParam q).1 (toPaperParam q).2 (if q.1 < π / 2 then v else -v) := by
  unfold paperLineParam
  rw [sin_toPaperParam_fst, cos_toPaperParam_fst]
  by_cases hlt : q.1 < π / 2
  · rw [toPaperParam_of_lt hlt]
    simp only [hlt, ↓reduceIte]
    ext i; fin_cases i
    · change (Geometry.planarLineParam q.1 q.2 v) 0 = _
      rw [Geometry.planarLineParam_apply_zero]
      simp only [Fin.mk_zero, Matrix.cons_val_zero]; ring
    · change (Geometry.planarLineParam q.1 q.2 v) 1 = _
      rw [Geometry.planarLineParam_apply_one]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · have hge : π / 2 ≤ q.1 := not_lt.mp hlt
    rw [toPaperParam_of_ge hge]
    simp only [hlt, ↓reduceIte]
    ext i; fin_cases i
    · change (Geometry.planarLineParam q.1 q.2 v) 0 = _
      rw [Geometry.planarLineParam_apply_zero]
      simp only [Fin.mk_zero, Matrix.cons_val_zero]; ring
    · change (Geometry.planarLineParam q.1 q.2 v) 1 = _
      rw [Geometry.planarLineParam_apply_one]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private theorem planarChordLengthENN_eq_paperLineParam {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (q : ℝ × ℝ) :
    Geometry.planarChordLengthENN S q.1 q.2 =
      volume ((paperLineParam (toPaperParam q).1 (toPaperParam q).2) ⁻¹' S) := by
  rw [Geometry.planarChordLengthENN_def]
  by_cases hlt : q.1 < π / 2
  · congr 1; ext v; simp [paperLineParam_eq_planarLineParam q v, hlt]
  · have hpre : (Geometry.planarLineParam q.1 q.2) ⁻¹' S =
        (fun v : ℝ ↦ -v) ⁻¹' ((paperLineParam (toPaperParam q).1 (toPaperParam q).2) ⁻¹' S) := by
      ext v; simp [paperLineParam_eq_planarLineParam q v, hlt]
    rw [hpre]
    have hm : MeasurableSet ((paperLineParam (toPaperParam q).1 (toPaperParam q).2) ⁻¹' S) :=
      hS.preimage (isometry_paperLineParam _ _).continuous.measurable
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hm.nullMeasurableSet

private theorem sin_sub_ne_zero_of_Ico {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Ico 0 π) (h2 : θ₂ ∈ Ico 0 π) (hne : θ₁ ≠ θ₂) : sin (θ₂ - θ₁) ≠ 0 := by
  intro hsin; obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsin
  have hkl : (-1 : ℝ) < k := by nlinarith [h1.1, h1.2, h2.1, h2.2, pi_pos]
  have hku : (k : ℝ) < 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2, pi_pos]
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hkl
    have : k < (1 : ℤ) := by exact_mod_cast hku
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk; exact hne (by linarith)

private theorem null_inter_other_line {q q'' : ℝ × ℝ}
    (hq : q.1 ∈ Ico 0 π) (hq'' : q''.1 ∈ Ico 0 π) (hne : q'' ≠ q) :
    volume {v : ℝ | Geometry.planarLineParam q.1 q.2 v ∈ Geometry.planarLineCarrier q''.1 q''.2} =
      0 := by
  have hsub : {v : ℝ | Geometry.planarLineParam q.1 q.2 v ∈
      Geometry.planarLineCarrier q''.1 q''.2}.Subsingleton := by
    intro v₁ hv₁ v₂ hv₂
    have hmem1 : Geometry.planarLineParam q.1 q.2 v₁ ∈ Geometry.planarLineCarrier q.1 q.2 := by
      rw [Geometry.planarLineCarrier_eq_range]; exact ⟨v₁, rfl⟩
    have hmem2 : Geometry.planarLineParam q.1 q.2 v₂ ∈ Geometry.planarLineCarrier q.1 q.2 := by
      rw [Geometry.planarLineCarrier_eq_range]; exact ⟨v₂, rfl⟩
    have hang_ne : q''.1 ≠ q.1 := fun heq ↦ by
      have h1 := Geometry.mem_planarLineCarrier_iff.mp hmem1
      have h2 := Geometry.mem_planarLineCarrier_iff.mp hv₁
      rw [heq] at h2; exact hne (Prod.ext heq (by linarith))
    have hsin := sin_sub_ne_zero_of_Ico hq hq'' hang_ne.symm
    have hz1 : Geometry.planarLineParam q.1 q.2 v₁ ∈
        Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q''.1 q''.2 :=
      ⟨hmem1, hv₁⟩
    have hz2 : Geometry.planarLineParam q.1 q.2 v₂ ∈
        Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q''.1 q''.2 :=
      ⟨hmem2, hv₂⟩
    rw [planarLineCarrier_inter_eq_singleton hsin, mem_singleton_iff] at hz1 hz2
    exact (Geometry.isometry_planarLineParam q.1 q.2).injective (hz1.trans hz2.symm)
  exact hsub.measure_zero volume

/-- Exact chord length of `nearestGatewayBranchReachableSet t (η + dirac q)` along the unique
nearest-gateway line `q` itself: equals $2(t - |x(q)|)$. -/
theorem planarChordLengthENN_nearestGateway_gatewayLine {t : ℝ} (ht : 0 ≤ t)
    {η : Measure (ℝ × ℝ)} (hint : η.IsIntegerValued)
    (hsupp : η ((Ico 0 π)ᶜ ×ˢ univ) = 0) (hfin : η (singleTurnBox t) < ∞)
    {q : ℝ × ℝ} (hq_box : q ∈ hitBox t) (hclose : η (strictCloserSet q) = 0)
    (hno_tie : ∀ q' ∈ η.positiveSingletons,
      |xAxisIntersectionCoord q'.1 q'.2| ≠ |xAxisIntersectionCoord q.1 q.2|) :
    Geometry.planarChordLengthENN (nearestGatewayBranchReachableSet t (η + Measure.dirac q))
        q.1 q.2 =
      ENNReal.ofReal (2 * (t - |xAxisIntersectionCoord q.1 q.2|)) := by
  have hq_box' := mem_hitBox_iff.mp hq_box
  let μ := η + Measure.dirac q
  have hint_μ : μ.IsIntegerValued := hint.add (Measure.isIntegerValued_dirac q)
  have hsupp_μ : μ ((Ico 0 π)ᶜ ×ˢ univ) = 0 := by
    simp [μ, hsupp, Measure.dirac_apply' _ (measurableSet_Ico.compl.prod MeasurableSet.univ),
      hq_box'.1]
  have hfin_μ : μ (singleTurnBox t) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hfin, measure_lt_top (Measure.dirac q) _⟩
  have hst : |xAxisIntersectionCoord q.1 q.2| ≤ t := by
    rw [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hq_box'.2.1)]
    exact hq_box'.2.2
  have h1 := planarChordLengthENN_singleTurnBranchReachableSet ht hint_μ hsupp_μ hfin_μ
    (by rw [Measure.mem_positiveSingletons_iff]; simp [μ]) hq_box'.1 hq_box'.2.1
  rw [max_eq_right (sub_nonneg.mpr hst)] at h1
  refine le_antisymm ?_ (by
    rw [← h1, Geometry.planarChordLengthENN_def, Geometry.planarChordLengthENN_def]
    exact measure_mono (preimage_mono (singleTurnBranchReachableSet_subset_nearestGateway t μ)))
  rw [Geometry.planarChordLengthENN_def, nearestGatewayBranchReachableSet_eq_union]
  have hF := positiveSingletons_inter_finite_of_lt_top hint_μ hfin_μ
  let S_step2 := (Geometry.planarLineParam q.1 q.2) ⁻¹' nearestGatewaySecondStepSet t μ
  have hcov : S_step2 ⊆ ⋃ q₂ ∈ (hF.toFinset : Set (ℝ × ℝ)),
      {v : ℝ | q₂ ≠ q ∧ Geometry.planarLineParam q.1 q.2 v ∈
        Geometry.planarLineCarrier q₂.1 q₂.2} := by
    intro v hv
    rw [mem_preimage, mem_nearestGatewaySecondStepSet_iff] at hv
    obtain ⟨n, q₁, _, q₂, hq₂K, hm₁, hm₂, hcl₁, hrel⟩ := hv
    have hq₁_eq := unique_gateway_atom_eq hint hq_box'.2.1 hclose hno_tie hm₁ hcl₁
      (abs_pos.mp (lt_of_lt_of_le (by positivity) (twoTurnPairRelN_cos_ge hrel)))
    subst q₁
    have hq₂_ne : q₂ ≠ q := fun heq ↦ by
      subst heq; have := twoTurnPairRelN_sin_ge hrel; simp at this; linarith
    have hq₂_pos : q₂ ∈ μ.positiveSingletons := by
      rw [Measure.mem_positiveSingletons_iff]
      intro h0; rw [h0] at hm₂; exact absurd hm₂ (by norm_num)
    exact mem_iUnion₂.mpr ⟨q₂, hF.mem_toFinset.mpr ⟨hq₂_pos, hq₂K⟩, hq₂_ne,
      twoTurnPairRelN_mem_line hrel⟩
  have hnull : volume S_step2 = 0 := by
    refine measure_mono_null hcov ?_
    rw [measure_biUnion_null_iff hF.toFinset.countable_toSet]
    intro q₂ hq₂F
    have hq₂_ang : q₂.1 ∈ Ico 0 π := by
      by_contra hnot
      have h1' := hint_μ.one_le_apply
        ((Measure.mem_positiveSingletons_iff _ _).mp (hF.mem_toFinset.mp hq₂F).1)
      have hsub : ({q₂} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
        singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
      exact absurd (h1'.trans ((measure_mono hsub).trans hsupp_μ.le)) (by norm_num)
    by_cases hne : q₂ = q
    · simp [hne]
    · exact measure_mono_null (fun _ hv ↦ hv.2) (null_inter_other_line hq_box'.1 hq₂_ang hne)
  calc
    volume ((Geometry.planarLineParam q.1 q.2) ⁻¹'
        (singleTurnBranchReachableSet t μ ∪ nearestGatewaySecondStepSet t μ))
      ≤ volume ((Geometry.planarLineParam q.1 q.2) ⁻¹' singleTurnBranchReachableSet t μ) +
          volume S_step2 := by rw [preimage_union]; exact measure_union_le _ _
    _ = ENNReal.ofReal (2 * (t - |xAxisIntersectionCoord q.1 q.2|)) := by
        rw [hnull, add_zero, ← Geometry.planarChordLengthENN_def, h1]

private theorem abs_sub_le_max_iff {a c u b : ℝ} (hu : u ≠ c) :
    (a + |u - c| ≤ b) ↔ u ∈ Icc (c - max 0 (b - a)) (c + max 0 (b - a)) := by
  simp only [mem_Icc]
  have hpos : 0 < |u - c| := abs_pos.mpr (sub_ne_zero.mpr hu)
  constructor
  · intro hle
    rw [max_eq_right (by linarith)]
    have := abs_le.mp (show |u - c| ≤ b - a by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hle_max : |u - c| ≤ max 0 (b - a) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpos_rhs : 0 < max 0 (b - a) := lt_of_lt_of_le hpos hle_max
    have hnn : 0 < b - a := by
      by_contra hle0; rw [max_eq_left (not_lt.mp hle0)] at hpos_rhs; exact lt_irrefl 0 hpos_rhs
    rw [max_eq_right hnn.le] at hle_max; linarith

/-- Exact chord length of `nearestGatewayBranchReachableSet t (η + dirac q)` along any other
atom `q'` of `η`. -/
theorem planarChordLengthENN_nearestGateway_otherLine {t : ℝ} (ht : 0 ≤ t)
    {η : Measure (ℝ × ℝ)} (hint : η.IsIntegerValued)
    (hsupp : η ((Ico 0 π)ᶜ ×ˢ univ) = 0) (hfin : η (singleTurnBox t) < ∞)
    {q : ℝ × ℝ}
    (hmeas_RG : MeasurableSet (nearestGatewayBranchReachableSet t (η + Measure.dirac q)))
    (hq_box : q ∈ hitBox t) (hq_xne : xAxisIntersectionCoord q.1 q.2 ≠ 0)
    (hclose : η (strictCloserSet q) = 0)
    (hno_tie : ∀ q'' ∈ η.positiveSingletons,
      |xAxisIntersectionCoord q''.1 q''.2| ≠ |xAxisIntersectionCoord q.1 q.2|)
    {q' : ℝ × ℝ} (hq'_mem : q' ∈ η.positiveSingletons)
    (hq'_ang : q'.1 ∈ Ico 0 π) (hq'_cos : cos q'.1 ≠ 0) (hq'_ne_ang : q'.1 ≠ q.1) :
    let s := |xAxisIntersectionCoord q.1 q.2|
    let σ : ℝ := if 0 < xAxisIntersectionCoord q.1 q.2 then 1 else -1
    Geometry.planarChordLengthENN (nearestGatewayBranchReachableSet t (η + Measure.dirac q))
        q'.1 q'.2 =
      ENNReal.ofReal (gatewayUnionLength t (σ * (toPaperParam q').2) (toPaperParam q').1 s
        (toPaperParam q).1) := by
  intro s σ
  have hq_box' := mem_hitBox_iff.mp hq_box
  let μ := η + Measure.dirac q
  let α := (toPaperParam q').1; let p := (toPaperParam q').2; let γ := (toPaperParam q).1
  have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hxG_eq : xAxisIntersectionCoord q.1 q.2 = σ * s := by
    dsimp [σ, s]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hq_xne)]; ring
  have hγ_mem : γ ∈ Ioo 0 π :=
    toPaperParam_fst_mem_Ioo hq_box'.1 (fun heq ↦ hq_box'.2.1 (by rw [heq, cos_pi_div_two]))
  have hα_mem : α ∈ Ioo 0 π :=
    toPaperParam_fst_mem_Ioo hq'_ang (fun heq ↦ hq'_cos (by rw [heq, cos_pi_div_two]))
  have hsin_γ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ_mem.1 hγ_mem.2
  have hsin_α : 0 < sin α := sin_pos_of_pos_of_lt_pi hα_mem.1 hα_mem.2
  have hsin_diff_ne : sin (γ - α) ≠ 0 :=
    sin_sub_ne_zero_of_Ico ⟨hα_mem.1.le, hα_mem.2⟩ ⟨hγ_mem.1.le, hγ_mem.2⟩
      (toPaperParam_fst_ne hq'_ang hq_box'.1 hq'_ne_ang.symm)
  have hsin_q_ne : sin (q'.1 - q.1) ≠ 0 :=
    sin_sub_ne_zero_of_Ico hq_box'.1 hq'_ang hq'_ne_ang.symm
  have hint_μ : μ.IsIntegerValued := hint.add (Measure.isIntegerValued_dirac q)
  have hsupp_μ : μ ((Ico 0 π)ᶜ ×ˢ univ) = 0 := by
    simp [μ, hsupp, Measure.dirac_apply' _ (measurableSet_Ico.compl.prod MeasurableSet.univ),
      hq_box'.1]
  have hfin_μ : μ (singleTurnBox t) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hfin, measure_lt_top (Measure.dirac q) _⟩
  have hq'_1 : 1 ≤ μ {q'} :=
    (hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq'_mem)).trans (by simp [μ])
  have hq_1 : 1 ≤ μ {q} := by simp [μ]
  have hq_cl : μ (strictCloserSet q) = 0 := by
    simp [μ, hclose, Measure.dirac_apply' _ (measurableSet_strictCloserSet q)]
  let u₀ := gatewayQ0 p α; let b₀ := gatewayB0 t p α
  let vG := σ * gatewayVG (σ * p) α s γ
  let uG := σ * gatewayQG (σ * p) α s γ; let bG := gatewayBG t (σ * p) α s γ
  have hu₀_pt : paperLineParam α p u₀ = xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2) := by
    have hsc := sin_sq_add_cos_sq α
    ext i; fin_cases i
    · change (paperLineParam α p u₀) 0 = (xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2)) 0
      rw [xAxisEmbed_apply_zero, xAxisIntersectionCoord_eq_toPaperParam]
      simp only [paperLineParam, Matrix.cons_val_zero, u₀, gatewayQ0_of_sin_ne hsin_α.ne']
      change -p * sin α + -p * cos α / sin α * cos α = -p / sin α
      field_simp [hsin_α.ne']; linear_combination -p * hsc
    · change (paperLineParam α p u₀) 1 = (xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2)) 1
      rw [xAxisEmbed_apply_one]
      simp only [paperLineParam, Matrix.cons_val_one, Matrix.cons_val_zero, u₀,
        gatewayQ0_of_sin_ne hsin_α.ne']
      field_simp [hsin_α.ne']; ring
  have hvG_eq : vG * sin (γ - α) = p + σ * s * sin α := by
    dsimp [vG]; rw [gatewayVG_of_sin_ne hsin_diff_ne]; field_simp [hsin_diff_ne]
    calc σ * (σ * p + s * sin α) = (σ * σ) * p + σ * s * sin α := by ring
      _ = p + σ * s * sin α := by rw [hσ_sq, one_mul]
  have huG_coord : paperLineParam α p uG = !₂[σ * s + vG * cos γ, vG * sin γ] := by
    have huG_exp : uG = σ * s * cos α + vG * cos (γ - α) := by
      dsimp [uG, vG]; rw [gatewayQG_eq]; ring
    have hp_eq : p = vG * sin (γ - α) - σ * s * sin α := by linarith [hvG_eq]
    have hsin_sub := sin_sub γ α; have hcos_sub := cos_sub γ α; have hsc := sin_sq_add_cos_sq α
    ext i; fin_cases i
    · change (paperLineParam α p uG) 0 = (!₂[σ * s + vG * cos γ, vG * sin γ] :
        EuclideanSpace ℝ (Fin 2)) 0
      simp only [paperLineParam, Matrix.cons_val_zero, huG_exp, hp_eq, hsin_sub, hcos_sub]
      linear_combination (σ * s + vG * cos γ) * hsc
    · change (paperLineParam α p uG) 1 = (!₂[σ * s + vG * cos γ, vG * sin γ] :
        EuclideanSpace ℝ (Fin 2)) 1
      simp only [paperLineParam, Matrix.cons_val_one, Matrix.cons_val_zero, huG_exp, hp_eq,
        hsin_sub, hcos_sub]
      linear_combination (vG * sin γ) * hsc
  have huG_inter : paperLineParam α p uG = lineIntersection q.1 q.2 q'.1 q'.2 := by
    have hmem_q' : paperLineParam α p uG ∈ Geometry.planarLineCarrier q'.1 q'.2 := by
      rw [mem_planarLineCarrier_iff_toPaperParam]
      change -(paperLineParam α p uG 0) * sin α + (paperLineParam α p uG 1) * cos α = p
      simp only [paperLineParam, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p * sin_sq_add_cos_sq α
    have hmem_q : paperLineParam α p uG ∈ Geometry.planarLineCarrier q.1 q.2 := by
      rw [mem_planarLineCarrier_iff_toPaperParam, huG_coord]
      change -(σ * s + vG * cos γ) * sin γ + (vG * sin γ) * cos γ = (toPaperParam q).2
      have hx := xAxisIntersectionCoord_eq_toPaperParam q; rw [hxG_eq] at hx
      change σ * s = -(toPaperParam q).2 / sin γ at hx
      linarith [(eq_div_iff hsin_γ.ne').mp hx]
    have hboth : paperLineParam α p uG ∈
        Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q'.1 q'.2 :=
          ⟨hmem_q, hmem_q'⟩
    rwa [planarLineCarrier_inter_eq_singleton hsin_q_ne, mem_singleton_iff] at hboth
  have hdist_G :
      dist (xAxisEmbed (xAxisIntersectionCoord q.1 q.2)) (lineIntersection q.1 q.2 q'.1 q'.2) =
        |gatewayVG (σ * p) α s γ| := by
    rw [← huG_inter, huG_coord, hxG_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [xAxisEmbed_apply_zero, xAxisEmbed_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.dist_eq, sub_add_cancel_left, abs_neg, zero_sub]
    have hsq : |vG * cos γ| ^ 2 + |vG * sin γ| ^ 2 = vG ^ 2 := by
      rw [sq_abs, sq_abs]; nlinarith [cos_sq_add_sin_sq γ]
    rw [hsq, Real.sqrt_sq_eq_abs]; dsimp [vG]; rw [abs_mul, hσ_abs, one_mul]
  let J₀ : Set ℝ := Icc (u₀ - b₀) (u₀ + b₀); let JG : Set ℝ := Icc (uG - bG) (uG + bG)
  have hmap_J : volume (J₀ ∪ JG) = ENNReal.ofReal (gatewayUnionLength t (σ * p) α s γ) := by
    rw [gatewayUnionLength_eq_volume_union]
    have hpre_σ : (fun u : ℝ ↦ σ * u) ⁻¹'
        (gatewayInterval0 t (σ * p) α ∪ gatewayIntervalG t (σ * p) α s γ) = J₀ ∪ JG := by
      have hqG_σ : gatewayQG (σ * p) α s γ = σ * uG := by
        dsimp [uG]; rw [← mul_assoc, hσ_sq, one_mul]
      ext u
      simp only [mem_preimage, mem_union, mem_gatewayInterval0_iff, mem_gatewayIntervalG_iff,
        J₀, JG, mem_Icc, gatewayQ0_mul_left, gatewayB0_mul_sign hσ_abs, hqG_σ]
      have hiff (c b : ℝ) : (σ * c - b ≤ σ * u ∧ σ * u ≤ σ * c + b) ↔ (c - b ≤ u ∧ u ≤ c + b) := by
        dsimp [σ]; split_ifs <;> exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      exact or_congr (hiff u₀ b₀) (hiff uG bG)
    rw [← hpre_σ]
    have hm_int : MeasurableSet (gatewayInterval0 t (σ * p) α ∪
        gatewayIntervalG t (σ * p) α s γ) := by
      rw [gatewayInterval0_def, gatewayIntervalG_def]
      exact measurableSet_Icc.union measurableSet_Icc
    by_cases hσ1 : 0 < xAxisIntersectionCoord q.1 q.2
    · have hσ_eq : σ = 1 := by simp [σ, hσ1]
      simp [hσ_eq]
    · have hσ_eq : σ = -1 := by simp [σ, hσ1]
      simpa [hσ_eq, neg_one_mul] using
        (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
          hm_int.nullMeasurableSet
  have hae_eq : ((paperLineParam α p) ⁻¹' nearestGatewayBranchReachableSet t μ : Set ℝ) =ᵐ[volume]
      (J₀ ∪ JG) := by
    have hF := positiveSingletons_inter_finite_of_lt_top hint_μ hfin_μ
    let N_bad : Set ℝ := {u₀, uG} ∪ ⋃ q'' ∈ (hF.toFinset : Set (ℝ × ℝ)),
      {u : ℝ | q'' ≠ q' ∧ paperLineParam α p u ∈ Geometry.planarLineCarrier q''.1 q''.2}
    have hN_null : volume N_bad = 0 := by
      refine measure_union_null (Set.Finite.measure_zero (by simp) volume) ?_
      rw [measure_biUnion_null_iff hF.toFinset.countable_toSet]
      intro q'' hq''F
      have hq''_ang : q''.1 ∈ Ico 0 π := by
        by_contra hnot
        have h1' := hint_μ.one_le_apply
          ((Measure.mem_positiveSingletons_iff _ _).mp (hF.mem_toFinset.mp hq''F).1)
        have hsub : ({q''} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
          singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
        exact absurd (h1'.trans ((measure_mono hsub).trans hsupp_μ.le)) (by norm_num)
      by_cases hne : q'' = q'
      · simp [hne]
      · have hvol_eq : volume {u : ℝ | paperLineParam α p u ∈
            Geometry.planarLineCarrier q''.1 q''.2} =
            volume {v : ℝ | Geometry.planarLineParam q'.1 q'.2 v ∈
              Geometry.planarLineCarrier q''.1 q''.2} := by
          have h := (planarChordLengthENN_eq_paperLineParam
            (Geometry.measurableSet_planarLineCarrier q''.1 q''.2) q').symm
          rw [Geometry.planarChordLengthENN_def] at h
          exact h
        exact measure_mono_null (fun _ hu ↦ hu.2)
          (hvol_eq.trans (null_inter_other_line hq'_ang hq''_ang hne))
    have hN_ae : ∀ᵐ u ∂volume, u ∉ N_bad := by
      rw [ae_iff]; simpa only [Classical.not_not, ofPred_mem_eq] using hN_null
    filter_upwards [hN_ae] with u hu
    have hu_u₀ : u ≠ u₀ := fun h ↦ hu (Or.inl (Or.inl h))
    have hu_uG : u ≠ uG := fun h ↦ hu (Or.inl (Or.inr h))
    have hu_other : ∀ q'' ∈ μ.positiveSingletons ∩ singleTurnBox t, q'' ≠ q' →
        paperLineParam α p u ∉ Geometry.planarLineCarrier q''.1 q''.2 := fun q'' hmem hne hc ↦
      hu (Or.inr (mem_iUnion₂.mpr ⟨q'', hF.mem_toFinset.mpr hmem, hne, hc⟩))
    have hmem_L : paperLineParam α p u ∈ Geometry.planarLineCarrier q'.1 q'.2 := by
      rw [mem_planarLineCarrier_iff_toPaperParam]
      change -(paperLineParam α p u 0) * sin α + (paperLineParam α p u 1) * cos α = p
      simp only [paperLineParam, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p * sin_sq_add_cos_sq α
    have hy_u : |(paperLineParam α p u) 1| = |cos q'.1| * |u - u₀| := by
      have : (paperLineParam α p u) 1 = sin α * (u - u₀) := by
        simp only [paperLineParam, Matrix.cons_val_one, Matrix.cons_val_zero, u₀,
          gatewayQ0_of_sin_ne hsin_α.ne']
        field_simp [hsin_α.ne']; ring
      rw [this, abs_mul, abs_sin_toPaperParam_fst]
    have h1turn_iff : (|xAxisIntersectionCoord q'.1 q'.2| + |u - u₀| ≤ t) ↔ u ∈ J₀ := by
      have hx_abs : |xAxisIntersectionCoord q'.1 q'.2| = |p| / |sin α| := by
        rw [xAxisIntersectionCoord_eq_toPaperParam, abs_div, abs_neg]
      simpa [J₀, b₀, gatewayB0_of_sin_ne hsin_α.ne', hx_abs] using
        abs_sub_le_max_iff (a := |p| / |sin α|) (b := t) hu_u₀
    have h2turn_iff : (s + |gatewayVG (σ * p) α s γ| + |u - uG| ≤ t) ↔ u ∈ JG := by
      have heq : t - (s + |gatewayVG (σ * p) α s γ|) = t - s - |gatewayVG (σ * p) α s γ| := by ring
      simpa [JG, bG, gatewayBG_of_sin_ne hsin_diff_ne, heq] using
        abs_sub_le_max_iff (a := s + |gatewayVG (σ * p) α s γ|) (b := t) hu_uG
    simp only [mem_preimage, nearestGatewayBranchReachableSet_eq_union, mem_union]
    constructor
    · rintro (h1 | h2)
      · rw [singleTurnBranchReachableSet_def] at h1
        obtain ⟨q'', hq''K, hm'', hrel⟩ := h1
        rw [singleTurnBranchRel_def] at hrel
        have hq''_eq : q'' = q' := by
          by_contra hne
          have hpos : q'' ∈ μ.positiveSingletons := by
            rw [Measure.mem_positiveSingletons_iff]
            intro h0; rw [h0] at hm''; exact absurd hm'' (by norm_num)
          exact hu_other q'' ⟨hpos, hq''K⟩ hne (Geometry.mem_planarLineCarrier_iff.mpr hrel.1)
        subst q''; left; refine h1turn_iff.mp ?_
        have h1_rel := hrel.2.1; rw [hy_u] at h1_rel
        have hcpos := abs_pos.mpr hq'_cos
        have hdiv : |q'.2| / |cos q'.1| + |u - u₀| ≤ t := by
          calc
            |q'.2| / |cos q'.1| + |u - u₀| = (|q'.2| + |cos q'.1| * |u - u₀|) / |cos q'.1| := by
              field_simp [hcpos.ne']
            _ ≤ (t * |cos q'.1|) / |cos q'.1| := div_le_div_of_nonneg_right h1_rel hcpos.le
            _ = t := mul_div_cancel_right₀ t hcpos.ne'
        simpa [xAxisIntersectionCoord_def, abs_div] using hdiv
      · rw [mem_nearestGatewaySecondStepSet_iff] at h2
        obtain ⟨n, q₁, _, q₂, hq₂K, hm₁, hm₂, hcl₁, hrel⟩ := h2
        have hq₂_eq : q₂ = q' := by
          by_contra hne
          have hpos : q₂ ∈ μ.positiveSingletons := by
            rw [Measure.mem_positiveSingletons_iff]
            intro h0; rw [h0] at hm₂; exact absurd hm₂ (by norm_num)
          exact hu_other q₂ ⟨hpos, hq₂K⟩ hne (twoTurnPairRelN_mem_line hrel)
        subst q₂
        have hq₁_eq := unique_gateway_atom_eq hint hq_box'.2.1 hclose hno_tie hm₁ hcl₁
          (abs_pos.mp (lt_of_lt_of_le (by positivity) (twoTurnPairRelN_cos_ge hrel)))
        subst q₁; right; refine h2turn_iff.mp ?_
        have hdistG : dist (lineIntersection q.1 q.2 q'.1 q'.2) (paperLineParam α p u) =
            |u - uG| := by
          rw [← huG_inter, (isometry_paperLineParam α p).dist_eq, Real.dist_eq, abs_sub_comm]
        simpa [s, hdist_G, hdistG] using
          (mem_twoTurnPairRelN_iff (twoTurnPairRelN_cos_ge hrel)
            (twoTurnPairRelN_sin_ge hrel) hmem_L).mp hrel
    · rintro (hu0 | huG)
      · left; rw [singleTurnBranchReachableSet_def]
        have hle := h1turn_iff.mpr hu0
        have hq'K : q' ∈ singleTurnBox t := by
          rw [mem_singleTurnBox_iff]
          refine ⟨⟨hq'_ang.1, hq'_ang.2.le⟩, abs_le.mp ?_⟩
          have hx_le : |xAxisIntersectionCoord q'.1 q'.2| ≤ t := by linarith [abs_nonneg (u - u₀)]
          rw [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hq'_cos)] at hx_le
          exact hx_le.trans (by simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one q'.1) ht)
        refine ⟨q', hq'K, hq'_1, ?_⟩
        rw [singleTurnBranchRel_def]
        refine ⟨Geometry.mem_planarLineCarrier_iff.mp hmem_L, ?_, ?_⟩
        · rw [hy_u]
          have hcpos := abs_pos.mpr hq'_cos; rw [xAxisIntersectionCoord_def, abs_div] at hle
          calc |q'.2| + |cos q'.1| * |u - u₀| = |cos q'.1| * (|q'.2| / |cos q'.1| + |u - u₀|) := by
                field_simp [hcpos.ne']
            _ ≤ |cos q'.1| * t := mul_le_mul_of_nonneg_left hle hcpos.le
            _ = t * |cos q'.1| := mul_comm _ _
        · rw [Metric.mem_closedBall, dist_zero_right]
          have hdist0 : dist (xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2))
              (paperLineParam α p u) = |u - u₀| := by
            rw [← hu₀_pt, (isometry_paperLineParam α p).dist_eq, Real.dist_eq, abs_sub_comm]
          have hx_n : dist (0 : EuclideanSpace ℝ (Fin 2))
              (xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2)) =
              |xAxisIntersectionCoord q'.1 q'.2| := by
            rw [← xAxisEmbed_zero, isometry_xAxisEmbed.dist_eq, Real.dist_eq, zero_sub, abs_neg]
          calc
            ‖paperLineParam α p u‖ = dist 0 (paperLineParam α p u) := (dist_zero_left _).symm
            _ ≤ dist 0 (xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2)) +
                dist (xAxisEmbed (xAxisIntersectionCoord q'.1 q'.2)) (paperLineParam α p u) :=
              dist_triangle _ _ _
            _ = |xAxisIntersectionCoord q'.1 q'.2| + |u - u₀| := by rw [hx_n, hdist0]
            _ ≤ t := hle
      · right; rw [mem_nearestGatewaySecondStepSet_iff]
        have hle := h2turn_iff.mpr huG
        have hdistG : dist (lineIntersection q.1 q.2 q'.1 q'.2) (paperLineParam α p u) =
            |u - uG| := by
          rw [← huG_inter, (isometry_paperLineParam α p).dist_eq, Real.dist_eq, abs_sub_comm]
        have hlen_full : |xAxisIntersectionCoord q.1 q.2| +
            dist (xAxisEmbed (xAxisIntersectionCoord q.1 q.2))
              (lineIntersection q.1 q.2 q'.1 q'.2) +
            dist (lineIntersection q.1 q.2 q'.1 q'.2) (paperLineParam α p u) ≤ t := by
          simpa [s, hdist_G, hdistG] using hle
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (abs_pos.mpr hq_box'.2.1)
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (abs_pos.mpr hsin_q_ne)
        let n := max n₁ n₂
        have hc₁ : 1 / ((n : ℝ) + 1) ≤ |cos q.1| :=
          (one_div_le_one_div_of_le (by positivity)
            (by gcongr; exact_mod_cast le_max_left n₁ n₂)).trans hn₁.le
        have hs₁₂ : 1 / ((n : ℝ) + 1) ≤ |sin (q'.1 - q.1)| :=
          (one_div_le_one_div_of_le (by positivity)
            (by gcongr; exact_mod_cast le_max_right n₁ n₂)).trans hn₂.le
        have hrel := (mem_twoTurnPairRelN_iff hc₁ hs₁₂ hmem_L).mpr hlen_full
        have hq'K : q' ∈ singleTurnBox t := by
          rw [mem_singleTurnBox_iff]
          refine ⟨⟨hq'_ang.1, hq'_ang.2.le⟩, abs_le.mp ?_⟩
          have hz_le : ‖paperLineParam α p u‖ ≤ t := by
            simpa [Metric.mem_closedBall, dist_zero_right] using twoTurnPairRelN_mem_closedBall hrel
          have hcs : |q'.2| ≤ ‖paperLineParam α p u‖ := by
            rw [← Geometry.mem_planarLineCarrier_iff.mp hmem_L]
            have hnorm_sq : ‖paperLineParam α p u‖ ^ 2 =
                (paperLineParam α p u 0) ^ 2 + (paperLineParam α p u 1) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
              simp [Real.norm_eq_abs, sq_abs]
            have hsq_le : ((paperLineParam α p u) 0 * cos q'.1 +
                (paperLineParam α p u) 1 * sin q'.1) ^ 2 ≤ ‖paperLineParam α p u‖ ^ 2 := by
              rw [hnorm_sq]; nlinarith [cos_sq_add_sin_sq q'.1,
                sq_nonneg ((paperLineParam α p u) 0 * sin q'.1 -
                  (paperLineParam α p u) 1 * cos q'.1)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq_le)
          exact hcs.trans hz_le
        exact ⟨n, q, hitBox_subset_singleTurnBox ht hq_box, q', hq'K, hq_1, hq'_1, hq_cl, hrel⟩
  rw [planarChordLengthENN_eq_paperLineParam hmeas_RG, measure_congr hae_eq, hmap_J]

/-! ## Mecke Inner Expectation (`eq:conditional-SG`) -/

/-- Exact conditional Mecke inner expectation for a fixed gateway line `q ∈ hitBox t`
(`arXiv:2411.16441v3`, eq. `eq:conditional-SG`). -/
theorem mecke_inner_gateway_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    (hPLP : IsPlanarPoissonLineProcess P Φ_L lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    {E_G : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))} (hE_G : MeasurableSet E_G)
    (hE_G_iff : ∀ μ : Measure (ℝ × ℝ), μ.IsIntegerValued → μ (singleTurnBox t) < ∞ →
      nearestGatewayBranchReachableSet t μ = {z | (μ, z) ∈ E_G})
    {q : ℝ × ℝ} (hq_box : q ∈ hitBox t) (hq_xne : xAxisIntersectionCoord q.1 q.2 ≠ 0) :
    ∫⁻ ω,
      (if (Φ_L ω + Measure.dirac q) (strictCloserSet q) = 0 then
        (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω + Measure.dirac q)
          {z | (Φ_L ω + Measure.dirac q, z) ∈ E_G}) : ℝ≥0∞)
      else 0) ∂P =
      ENNReal.ofReal
        (exp (-2 * mu * (t - |xAxisIntersectionCoord q.1 q.2|)) *
          exp (-4 * lam * |xAxisIntersectionCoord q.1 q.2|) *
          exp (-lam * gatewayKernelK mu t |xAxisIntersectionCoord q.1 q.2| (toPaperParam q).1))
            := by
  classical
  have hq_box' := mem_hitBox_iff.mp hq_box
  let s := |xAxisIntersectionCoord q.1 q.2|
  let σ : ℝ := if 0 < xAxisIntersectionCoord q.1 q.2 then 1 else -1
  let γ := (toPaperParam q).1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hst : s ≤ t := by
    dsimp [s]; rw [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hq_box'.2.1)]
    exact hq_box'.2.2
  let h_q : ℝ × ℝ → ℝ≥0∞ := fun q' ↦
    ENNReal.ofReal (mu * gatewayUnionLength t (σ * (toPaperParam q').2) (toPaperParam q').1 s γ)
  have hh_meas : Measurable h_q :=
    ((measurable_gatewayUnionLength.comp
      (measurable_const.prodMk (((measurable_snd.comp measurable_toPaperParam).const_mul σ).prodMk
        ((measurable_fst.comp measurable_toPaperParam).prodMk
          (measurable_const.prodMk measurable_const))))).const_mul mu).ennreal_ofReal
  let f_q : ℝ × ℝ → ℝ≥0∞ := fun q' ↦ if q' ∈ strictCloserSet q then ∞ else h_q q'
  have hf_meas : Measurable f_q :=
    Measurable.ite (measurableSet_strictCloserSet q) measurable_const hh_meas
  have hnull_ang : ∀ᵐ ω ∂P, Φ_L ω ({q.1} ×ˢ univ) = 0 :=
    hPLP.ae_null_set_zero ((measurableSet_singleton q.1).prod MeasurableSet.univ) (by
      rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod,
        Measure.restrict_apply (measurableSet_singleton _)]
      have h0 : (volume : Measure ℝ) ({q.1} ∩ Ico 0 π) = 0 :=
        measure_mono_null inter_subset_left (by simp)
      rw [h0, zero_mul, mul_zero])
  have hnull_tie : ∀ᵐ ω ∂P, Φ_L ω {q' : ℝ × ℝ | |xAxisIntersectionCoord q'.1 q'.2| = s} = 0 := by
    have hm_tie : MeasurableSet {q' : ℝ × ℝ | |xAxisIntersectionCoord q'.1 q'.2| = s} :=
      (continuous_abs.measurable.comp measurable_xAxisIntersectionCoord) (measurableSet_singleton s)
    refine hPLP.ae_null_set_zero hm_tie ?_
    rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_apply hm_tie]
    have h0 : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ico 0 π),
        (volume : Measure ℝ) (Prod.mk θ ⁻¹' {q' : ℝ × ℝ | |xAxisIntersectionCoord q'.1 q'.2| = s}) =
          0 := by
      have hne_pi2 : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ico 0 π), θ ≠ π / 2 := by
        rw [ae_iff]
        have hset : {θ : ℝ | ¬θ ≠ π / 2} = {π / 2} := by ext θ; simp
        rw [hset, Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null inter_subset_left (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ico, hne_pi2] with θ hθ hne
      have hcos : cos θ ≠ 0 := by
        intro hc; rcases cos_eq_zero_iff.mp hc with ⟨k, hk⟩
        have h1 : (-1 : ℝ) < k := by nlinarith [hθ.1, pi_pos]
        have h2 : (k : ℝ) < 1 := by nlinarith [hθ.2, pi_pos]
        have hk0 : k = 0 := by
          have : (-1 : ℤ) < k := by exact_mod_cast h1
          have : k < (1 : ℤ) := by exact_mod_cast h2
          omega
        rw [hk0, Int.cast_zero] at hk; exact hne (by linarith)
      have hsub : Prod.mk θ ⁻¹' {q' : ℝ × ℝ | |xAxisIntersectionCoord q'.1 q'.2| = s} ⊆
          {s * |cos θ|, -(s * |cos θ|)} := fun r hr ↦ by
        simp only [mem_preimage, mem_ofPred_eq, xAxisIntersectionCoord_def, abs_div] at hr
        have habs : |r| = s * |cos θ| := (div_eq_iff (abs_pos.mpr hcos).ne').mp hr
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
    rw [lintegral_congr_ae h0, lintegral_zero, mul_zero]
  have hae_integrand : ∀ᵐ ω ∂P,
      (if (Φ_L ω + Measure.dirac q) (strictCloserSet q) = 0 then
        (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω + Measure.dirac q)
          {z | (Φ_L ω + Measure.dirac q, z) ∈ E_G}) : ℝ≥0∞)
      else 0) =
      (ENNReal.expNeg (ENNReal.ofReal (2 * mu * (t - s))) : ℝ≥0∞) *
        (ENNReal.expNeg (∫⁻ q', f_q q' ∂Φ_L ω) : ℝ≥0∞) := by
    filter_upwards [hPLP.ae_isSimple_full, ae_singleTurnBox_lt_top hPLP t, hnull_ang, hnull_tie]
      with ω hsimp hfin hqang hqtie
    rcases hsimp with ⟨hint, hsig, hle1, hsupp, hpi2, _⟩
    have hcl_eq : (Φ_L ω + Measure.dirac q) (strictCloserSet q) = Φ_L ω (strictCloserSet q) := by
      simp [Measure.dirac_apply' _ (measurableSet_strictCloserSet q)]
    rw [hcl_eq]
    by_cases h0 : Φ_L ω (strictCloserSet q) = 0
    · simp only [h0, ↓reduceIte]
      have hno_tie : ∀ q'' ∈ (Φ_L ω).positiveSingletons,
          |xAxisIntersectionCoord q''.1 q''.2| ≠ s := fun q'' hq'' heq ↦
        absurd ((hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq'')).trans
          ((measure_mono (singleton_subset_iff.mpr heq)).trans hqtie.le)) (by norm_num)
      have hset_eq := hE_G_iff (Φ_L ω + Measure.dirac q)
        (hint.add (Measure.isIntegerValued_dirac q))
        (ENNReal.add_lt_top.mpr ⟨hfin, measure_lt_top (Measure.dirac q) _⟩)
      have hmeas_E : MeasurableSet {z | (Φ_L ω + Measure.dirac q, z) ∈ E_G} :=
        measurable_prodMk_left hE_G
      have hmeas_RG : MeasurableSet (nearestGatewayBranchReachableSet t (Φ_L ω +
        Measure.dirac q)) :=
        hset_eq.symm ▸ hmeas_E
      have hplcp : plcpDirectedMeasure mu (Φ_L ω + Measure.dirac q)
          {z | (Φ_L ω + Measure.dirac q, z) ∈ E_G} =
          ENNReal.ofReal (2 * mu * (t - s)) + ∫⁻ q', h_q q' ∂Φ_L ω := by
        rw [plcpDirectedMeasure_apply mu _ hmeas_E, lintegral_add_measure,
          lintegral_dirac' _ (Geometry.measurable_planarChordLengthENN hmeas_E), mul_add,
          ← hset_eq, planarChordLengthENN_nearestGateway_gatewayLine ht hint hsupp hfin hq_box h0
            hno_tie, ← ENNReal.ofReal_mul hmu,
          show mu * (2 * (t - s)) = 2 * mu * (t - s) by ring, add_comm]
        congr 1
        rw [lintegral_eq_tsum_of_isSimple hint hle1 (Geometry.measurable_planarChordLengthENN
          hmeas_RG), lintegral_eq_tsum_of_isSimple hint hle1 hh_meas, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun q' ↦ ?_
        have h1q' := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp q'.2)
        obtain ⟨hq'_ang, hq'_cos⟩ := atom_mem_Ico_and_cos_ne_zero hsupp hpi2 h1q'
        have hq'_ne_ang : (q' : ℝ × ℝ).1 ≠ q.1 := fun heq ↦ by
          have hsub : ({(q' : ℝ × ℝ)} : Set (ℝ × ℝ)) ⊆ {q.1} ×ˢ univ :=
            singleton_subset_iff.mpr ⟨heq, mem_univ _⟩
          exact absurd (h1q'.trans ((measure_mono hsub).trans hqang.le)) (by norm_num)
        rw [planarChordLengthENN_nearestGateway_otherLine ht hint hsupp hfin hmeas_RG hq_box hq_xne
          h0 hno_tie q'.2 hq'_ang hq'_cos hq'_ne_ang, ← ENNReal.ofReal_mul hmu]
      rw [hplcp, ENNReal.expNeg_add, ENNReal.coe_mul]
      congr 1
      have hite := expNeg_lintegral_top_ite (Φ_L ω) (measurableSet_strictCloserSet q) (h := h_q)
      simpa only [h0, ↓reduceIte] using hite
    · simp only [h0, ↓reduceIte]
      have hite := expNeg_lintegral_top_ite (Φ_L ω) (measurableSet_strictCloserSet q) (h := h_q)
      simp only [h0, ↓reduceIte] at hite
      rw [← hite, mul_zero]
  have hm_exp_f : Measurable fun ω ↦ (ENNReal.expNeg (∫⁻ q', f_q q' ∂Φ_L ω) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp ((Measure.measurable_lintegral hf_meas).comp hPLP.measurable))
  rw [lintegral_congr_ae hae_integrand, lintegral_const_mul _ hm_exp_f]
  have hlap := hPLP.isPoissonRandomMeasure.laplaceFunctional_eq_expNeg hf_meas
  rw [Measure.laplaceFunctional_def] at hlap; rw [hlap]
  have hsplit_int :
      (∫⁻ q', 1 - (ENNReal.expNeg (f_q q') : ℝ≥0∞) ∂def1PlpIntensity lam) =
        ENNReal.ofReal (4 * lam * s) + ENNReal.ofReal (lam * gatewayKernelK mu t s γ) := by
    have hadd : (fun q' : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (f_q q') : ℝ≥0∞)) =
        fun q' ↦ (if q' ∈ strictCloserSet q then (1 : ℝ≥0∞) else 0) +
          (if q' ∉ strictCloserSet q then 1 - (ENNReal.expNeg (h_q q') : ℝ≥0∞) else 0) := by
      ext q'; by_cases hmem : q' ∈ strictCloserSet q
      · simp only [f_q, hmem, ↓reduceIte, not_true_eq_false, ENNReal.expNeg_top, ENNReal.coe_zero,
          tsub_zero, add_zero]
      · simp only [f_q, hmem, ↓reduceIte, not_false_eq_true, zero_add]
    have hm_ind : Measurable (fun q' : ℝ × ℝ ↦ if q' ∈ strictCloserSet q then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_strictCloserSet q) measurable_const measurable_const
    rw [hadd, lintegral_add_left hm_ind]
    congr 1
    · rw [show (fun q' : ℝ × ℝ ↦ if q' ∈ strictCloserSet q then (1 : ℝ≥0∞) else 0) =
          (strictCloserSet q).indicator 1 from rfl,
        lintegral_indicator_one (measurableSet_strictCloserSet q),
        def1PlpIntensity_strictCloserSet hPLP.nonneg hq_box'.2.1]
    · let ψ : ℝ × ℝ → ℝ × ℝ := fun q' ↦ ((toPaperParam q').1, σ * (toPaperParam q').2)
      have hψ_meas : Measurable ψ :=
        (measurable_fst.comp measurable_toPaperParam).prodMk
          ((measurable_snd.comp measurable_toPaperParam).const_mul σ)
      have hψ_map : (def1PlpIntensity lam).map ψ = def1PlpIntensity lam := by
        rw [show ψ = (fun p : ℝ × ℝ ↦ (p.1, σ * p.2)) ∘ toPaperParam from rfl,
          ← Measure.map_map (measurable_fst.prodMk (measurable_snd.const_mul σ))
            measurable_toPaperParam, map_toPaperParam_def1PlpIntensity lam]
        dsimp [σ]; split_ifs
        · simp
        · simpa [neg_one_mul] using map_negSnd_def1PlpIntensity lam
      have hm_rhs : Measurable fun p : ℝ × ℝ ↦
          if s * sin p.1 ≤ |p.2| then
            1 - (ENNReal.expNeg (ENNReal.ofReal (mu * gatewayUnionLength t p.2 p.1 s γ)) : ℝ≥0∞)
          else 0 := by
        have hlen : Measurable fun p : ℝ × ℝ ↦ gatewayUnionLength t p.2 p.1 s γ :=
          measurable_gatewayUnionLength.comp
            (measurable_const.prodMk (measurable_snd.prodMk
              (measurable_fst.prodMk (measurable_const.prodMk measurable_const))))
        refine Measurable.ite
          (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ ↦ s * sin p.1)
            (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |p.2|)).measurableSet
          ?_ measurable_const
        have hof : Measurable fun p : ℝ × ℝ ↦
            ENNReal.ofReal (mu * gatewayUnionLength t p.2 p.1 s γ) :=
          (hlen.const_mul mu).ennreal_ofReal
        exact measurable_const.sub
          (ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hof))
      conv_rhs =>
        rw [ofReal_gatewayKernelK_eq_lintegral hPLP.nonneg hmu (abs_nonneg _) hst γ,
          ← hψ_map, lintegral_map hm_rhs hψ_meas]
      refine lintegral_congr_ae ?_
      have h1 : ∀ᵐ q' ∂def1PlpIntensity lam, q'.1 ∈ Ico 0 π := by
        rw [ae_iff, def1PlpIntensity_def]
        refine measure_mono_null (t := (Ico (0 : ℝ) π)ᶜ ×ˢ (univ : Set ℝ))
          (fun q' hq' ↦ ⟨hq', mem_univ _⟩) ?_
        rw [smul_apply, smul_eq_mul, Measure.prod_prod,
          Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty,
          zero_mul, mul_zero]
      have h2 : ∀ᵐ q' ∂def1PlpIntensity lam, q'.1 ≠ π / 2 := by
        rw [ae_iff, def1PlpIntensity_def]
        refine measure_mono_null (t := ({π / 2} : Set ℝ) ×ˢ (univ : Set ℝ))
          (fun q' hq' ↦ ⟨by simpa using hq', mem_univ _⟩) ?_
        rw [smul_apply, smul_eq_mul, Measure.prod_prod,
          Measure.restrict_apply (measurableSet_singleton _)]
        have h0 : (volume : Measure ℝ) ({π / 2} ∩ Ico 0 π) = 0 :=
          measure_mono_null inter_subset_left (by simp)
        rw [h0, zero_mul, mul_zero]
      filter_upwards [h1, h2] with q' hq'1 hq'2
      have hsin_pos : 0 < sin (toPaperParam q').1 :=
        sin_pos_of_pos_of_lt_pi (toPaperParam_fst_mem_Ioo hq'1 hq'2).1
          (toPaperParam_fst_mem_Ioo hq'1 hq'2).2
      have hcond : q' ∉ strictCloserSet q ↔ s * sin (ψ q').1 ≤ |(ψ q').2| := by
        simp only [mem_strictCloserSet_raw_iff, not_lt, ψ, abs_mul, hσ_abs, one_mul,
          abs_toPaperParam_snd, s, xAxisIntersectionCoord_def, abs_div]
        rw [← abs_of_pos hsin_pos, abs_sin_toPaperParam_fst, div_mul_eq_mul_div,
          div_le_iff₀ (abs_pos.mpr hq_box'.2.1), mul_comm |q'.2| |cos q.1|]
      by_cases hc : q' ∉ strictCloserSet q
      · simp only [hc, hcond.mp hc, not_false_eq_true, ↓reduceIte]; rfl
      · simp only [hc, mt hcond.mpr hc, ↓reduceIte]
  rw [hsplit_int, ENNReal.expNeg_add, ENNReal.coe_mul]
  have hofReal_exp (x : ℝ) (hx : 0 ≤ x) :
      (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (exp (-x)) := by
    have hcoe : ENNReal.ofReal x = ((x.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ hx]; rfl
  rw [hofReal_exp _ (by nlinarith [hmu, sub_nonneg.mpr hst]),
    hofReal_exp _ (by positivity [hPLP.nonneg]),
    hofReal_exp _ (mul_nonneg hPLP.nonneg (gatewayKernelK_nonneg hmu t s γ)),
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  rw [← mul_assoc]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

end Papers.arxiv_2411_16441
