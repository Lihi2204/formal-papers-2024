module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.CircleDensity

/-!
# Perturbation Bounds, Regularity Approximation, and Planar Strip Lift

Endpoint perturbation bounds for the circle small-difference measure $\Phi(A)$, continuity with
respect to symmetric difference, lower bounds for $g_I$ on circle intervals, regularity
approximation by finite unions of circle intervals, and the planar strip decomposition
$D_1 \cup D_2 \subseteq [0, L)^2$.

## Main declarations

* **Perturbation and continuity bounds**:
  * `abs_smallDiffMeasure_union_left_sub_le`, `abs_smallDiffMeasure_union_right_sub_le`,
    `abs_smallDiffMeasure_sub_le`.
* **Circle-interval density lower bound and regularity approximation**:
  * `le_symmUnitDensity_of_isCircleInterval`,
    `exists_isFiniteCircleIntervalUnion_symmDiff_lt`.
* **Planar close pairs and strip decomposition**:
  * `realClosePairs`, `realClosePairs_def`, `mem_realClosePairs_iff`,
    `measurableSet_realClosePairs`.
  * `realSmallDiffMeasure`, `realSmallDiffMeasure_def`, `realSmallDiffMeasure_empty`,
    `realSmallDiffMeasure_nonneg`.
  * `planarMainStrip`, `planarMainStrip_def`, `mem_planarMainStrip_iff`,
    `measurableSet_planarMainStrip`.
  * `planarWrapStrip`, `planarWrapStrip_def`, `mem_planarWrapStrip_iff`,
    `measurableSet_planarWrapStrip`, `volume_planarWrapStrip`.
  * `smallDiffMeasure_coe_image_Ico_eq`.

## Source correspondence

Formalizes the perturbation, interval-density, approximation, and planar-lift lemmas of
`main.tex` (`arXiv:2410.23868`):

* Abstract & Section 1.1 (`main.tex`, lines 235–236, 290–293):
  `realClosePairs`, `realSmallDiffMeasure`.
* Section 2, Equation `(2.2)` (`\label{eq:gix}`, `main.tex`, lines 521–525):
  `le_symmUnitDensity_of_isCircleInterval`.
* Section 3, Claim 3.3 endpoint perturbation (`\label{eq:1959}`, `main.tex`, lines 1116–1154):
  `abs_smallDiffMeasure_union_left_sub_le`, `abs_smallDiffMeasure_union_right_sub_le`.
* Section 3, Claim 3.4 planar lift (`\label{eq:3D1}`, `\label{eq:3D2}`, `main.tex`,
  lines 1232–1241) and Section 4 (`main.tex`, lines 1381–1389):
  `planarMainStrip`, `planarWrapStrip`, `volume_planarWrapStrip`,
  `smallDiffMeasure_coe_image_Ico_eq`.
* Section 3, regularity approximation and $\Phi$-continuity (`main.tex`, lines 1293–1298):
  `exists_isFiniteCircleIntervalUnion_symmDiff_lt`, `abs_smallDiffMeasure_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle
open scoped ENNReal NNReal Pointwise symmDiff

section PerturbationAndApprox

variable {L : ℝ} [Fact (0 < L)]

private lemma volume_singleton_eq_zero (x : AddCircle L) :
    volume ({x} : Set (AddCircle L)) = 0 := by
  have hpos : 0 < L := Fact.out
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
    min_eq_right hpos.le, ENNReal.ofReal_zero]

private instance instNullSingletonClassVolume :
    NullSingletonClass (volume : Measure (AddCircle L)) :=
  ⟨volume_singleton_eq_zero⟩

private lemma volume_real_univ : volume.real (Set.univ : Set (AddCircle L)) = L := by
  have hpos : 0 < L := Fact.out
  rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hpos.le]

private lemma preimage_coe_image_Ioc_inter_Ioc {a b : ℝ} (habL : b - a ≤ L) :
    ((↑) : ℝ → AddCircle L) ⁻¹' (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) ∩
      Set.Ioc a (a + L) = Set.Ioc a b := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_Ioc]
  constructor
  · rintro ⟨⟨s, ⟨has, hsb⟩, hst⟩, hat, htL⟩
    have hst_eq : s = t :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨has, by linarith⟩ ⟨hat, htL⟩).mp hst
    exact hst_eq ▸ ⟨has, hsb⟩
  · rintro ⟨hat, htb⟩
    exact ⟨⟨t, ⟨hat, htb⟩, rfl⟩, hat, by linarith⟩

private lemma coe_image_Ioc_ae_eq_Icc (a b : ℝ) :
    (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) =ᵐ[volume]
      (((↑) : ℝ → AddCircle L) '' Set.Icc a b) := by
  have hempty : (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) \
      (((↑) : ℝ → AddCircle L) '' Set.Icc a b) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h2 (image_mono Ioc_subset_Icc_self h1)
  have hdiff : (((↑) : ℝ → AddCircle L) '' Set.Icc a b) \
      (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) ⊆ {(a : AddCircle L)} := by
    rintro _ ⟨⟨t, ⟨hat, htb⟩, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le hat with rfl | hat'
    · exact mem_singleton _
    · exact (hnot ⟨t, ⟨hat', htb⟩, rfl⟩).elim
  exact ae_eq_set.mpr ⟨by simp [hempty], measure_mono_null hdiff (measure_singleton _)⟩

private lemma coe_image_Ico_ae_eq_Ioc (a b : ℝ) :
    (((↑) : ℝ → AddCircle L) '' Set.Ico a b) =ᵐ[volume]
      (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) := by
  refine (?_ : (((↑) : ℝ → AddCircle L) '' Set.Ico a b) =ᵐ[volume]
      (((↑) : ℝ → AddCircle L) '' Set.Icc a b)).trans (coe_image_Ioc_ae_eq_Icc a b).symm
  have hempty : (((↑) : ℝ → AddCircle L) '' Set.Ico a b) \
      (((↑) : ℝ → AddCircle L) '' Set.Icc a b) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h2 (image_mono Ico_subset_Icc_self h1)
  have hdiff : (((↑) : ℝ → AddCircle L) '' Set.Icc a b) \
      (((↑) : ℝ → AddCircle L) '' Set.Ico a b) ⊆ {(b : AddCircle L)} := by
    rintro _ ⟨⟨t, ⟨hat, htb⟩, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le htb with rfl | htb'
    · exact mem_singleton _
    · exact (hnot ⟨t, ⟨hat, htb'⟩, rfl⟩).elim
  exact ae_eq_set.mpr ⟨by simp [hempty], measure_mono_null hdiff (measure_singleton _)⟩

private lemma volume_coe_image_Icc_inter_eq_real {a b : ℝ} (habL : b - a ≤ L)
    {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    volume.real ((((↑) : ℝ → AddCircle L) '' Set.Icc a b) ∩ A) =
      volume.real (Set.Icc a b ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) := by
  let U₀ : Set (AddCircle L) := ((↑) : ℝ → AddCircle L) '' Set.Ioc a b
  have hU₀_meas : MeasurableSet U₀ :=
    IsCircleInterval.measurableSet ⟨Set.Ioc a b, Set.ordConnected_Ioc, rfl⟩
  have hU₀_ae : U₀ ∩ A =ᵐ[volume] (((↑) : ℝ → AddCircle L) '' Set.Icc a b) ∩ A :=
    Filter.EventuallyEqSet.inter (coe_image_Ioc_ae_eq_Icc a b) .rfl
  rw [← measureReal_congr hU₀_ae, measureReal_def,
    AddCircle.add_projection_respects_measure L a (hU₀_meas.inter hA)]
  have hset : ((↑) : ℝ → AddCircle L) ⁻¹' (U₀ ∩ A) ∩ Set.Ioc a (a + L) =
      Set.Ioc a b ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A := by
    calc
      ((↑) : ℝ → AddCircle L) ⁻¹' (U₀ ∩ A) ∩ Set.Ioc a (a + L)
          = (((↑) : ℝ → AddCircle L) ⁻¹' U₀ ∩ Set.Ioc a (a + L)) ∩
              ((↑) : ℝ → AddCircle L) ⁻¹' A := by
            ext t; simp only [mem_inter_iff, mem_preimage]; tauto
      _ = Set.Ioc a b ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A := by
            rw [preimage_coe_image_Ioc_inter_Ioc habL]
  rw [hset, ← measureReal_def]
  exact measureReal_congr (Filter.EventuallyEqSet.inter Ioc_ae_eq_Icc .rfl)

omit [Fact (0 < L)] in
private lemma mem_unitArc_iff_mem_unitArc_sub_one {x y : AddCircle L} :
    y ∈ unitArc x ↔ x ∈ unitArc (y - ((1 : ℝ) : AddCircle L)) := by
  simp only [mem_unitArc_iff, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hty⟩
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [coe_sub L 1 t, hty]
    abel
  · rintro ⟨s, ⟨hs0, hs1⟩, hsx⟩
    refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [coe_sub L 1 s, hsx]
    abel

private lemma volume_real_prod_eq_integral_fst {E : Set (AddCircle L × AddCircle L)}
    (hE : MeasurableSet E) :
    volume.real E = ∫ x : AddCircle L, volume.real (Prod.mk x ⁻¹' E) := by
  have hm : Measurable (fun x : AddCircle L ↦ volume (Prod.mk x ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  have hfin : ∀ᵐ x : AddCircle L ∂volume, volume (Prod.mk x ⁻¹' E) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  symm
  calc
    (∫ x : AddCircle L, volume.real (Prod.mk x ⁻¹' E))
        = (∫⁻ x : AddCircle L, volume (Prod.mk x ⁻¹' E) ∂volume).toReal :=
        integral_toReal hm.aemeasurable hfin
    _ = ((volume.prod volume) E).toReal := by rw [← Measure.prod_apply hE]
    _ = volume.real E := rfl

private lemma volume_real_prod_eq_integral_snd {E : Set (AddCircle L × AddCircle L)}
    (hE : MeasurableSet E) :
    volume.real E = ∫ y : AddCircle L, volume.real ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E) := by
  have hm : Measurable (fun y : AddCircle L ↦ volume ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E)) :=
    measurable_measure_prodMk_left (measurable_swap hE)
  have hfin : ∀ᵐ y : AddCircle L ∂volume, volume ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  symm
  calc
    (∫ y : AddCircle L, volume.real ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E))
        = (∫⁻ y : AddCircle L, volume ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E) ∂volume).toReal :=
        integral_toReal hm.aemeasurable hfin
    _ = ((volume.prod volume) E).toReal := by rw [← Measure.prod_apply_symm hE]
    _ = volume.real E := rfl

private lemma measurable_forwardUnitDensity {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Measurable (forwardUnitDensity A) := by
  let E : Set (AddCircle L × AddCircle L) :=
    (Set.univ ×ˢ A) ∩ {p | p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1}
  have hK : MeasurableSet (((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet
  have hE : MeasurableSet E :=
    (MeasurableSet.univ.prod hA).inter ((measurable_snd.sub measurable_fst) hK)
  have hm : Measurable (fun x : AddCircle L ↦ (volume (Prod.mk x ⁻¹' E)).toReal) :=
    (measurable_measure_prodMk_left hE).ennreal_toReal
  convert hm using 1
  ext x
  rw [forwardUnitDensity_def, measureReal_def]
  congr 2
  ext y
  simp [E, and_comm]

private lemma integrable_forwardUnitDensity {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Integrable (forwardUnitDensity A) volume := by
  refine Integrable.of_bound (measurable_forwardUnitDensity hA).aestronglyMeasurable L
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (forwardUnitDensity_nonneg A x)]
  exact (measureReal_mono (subset_univ _)).trans_eq volume_real_univ

private lemma integrable_forwardUnitDensity_sub_one {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Integrable (fun x ↦ forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L))) volume := by
  let c : AddCircle L := (1 : ℝ)
  have hcA : MeasurableSet (c +ᵥ A) := by
    have heq : c +ᵥ A = (-c + ·) ⁻¹' A := by
      ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact heq ▸ hA.preimage (measurable_const_add (-c))
  have hfun : (fun x ↦ forwardUnitDensity A (x - c)) = forwardUnitDensity (c +ᵥ A) :=
    funext fun x ↦ (forwardUnitDensity_vadd c A x).symm
  exact hfun ▸ integrable_forwardUnitDensity hcA

omit [Fact (0 < L)] in
private lemma symmDiff_closePairs_subset (A B : Set (AddCircle L)) :
    symmDiff (closePairs A) (closePairs B) ⊆
      (symmDiff A B) ×ˢ Set.univ ∪ Set.univ ×ˢ (symmDiff A B) := by
  rintro ⟨x, y⟩ hp
  by_cases hx : x ∈ symmDiff A B
  · exact Or.inl ⟨hx, trivial⟩
  · by_cases hy : y ∈ symmDiff A B
    · exact Or.inr ⟨trivial, hy⟩
    · exfalso
      have hxAB : x ∈ A ↔ x ∈ B :=
        ⟨fun h ↦ by by_contra h'; exact hx (Or.inl ⟨h, h'⟩),
         fun h ↦ by by_contra h'; exact hx (Or.inr ⟨h, h'⟩)⟩
      have hyAB : y ∈ A ↔ y ∈ B :=
        ⟨fun h ↦ by by_contra h'; exact hy (Or.inl ⟨h, h'⟩),
         fun h ↦ by by_contra h'; exact hy (Or.inr ⟨h, h'⟩)⟩
      rcases hp with ⟨hpA, hpB⟩ | ⟨hpB, hpA⟩
      · exact hpB ⟨⟨hxAB.mp hpA.1.1, hyAB.mp hpA.1.2⟩, hpA.2⟩
      · exact hpA ⟨⟨hxAB.mpr hpB.1.1, hyAB.mpr hpB.1.2⟩, hpB.2⟩

/-! ### Endpoint perturbation and symmetric-difference continuity bounds -/

private lemma smallDiffMeasure_union_disjoint {A K : Set (AddCircle L)}
    (hA : MeasurableSet A) (hK : MeasurableSet K) (hdisj : Disjoint A K) :
    smallDiffMeasure (A ∪ K) =
      smallDiffMeasure A + (∫ x in K, symmUnitDensity A x) + smallDiffMeasure K := by
  let Uarc : Set (AddCircle L × AddCircle L) :=
    {p | p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1}
  have hUarc : MeasurableSet Uarc :=
    (measurable_snd.sub measurable_fst)
      (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet
  let E_KA := (K ×ˢ A) ∩ Uarc
  let E_AK := (A ×ˢ K) ∩ Uarc
  have hE_KA : MeasurableSet E_KA := (hK.prod hA).inter hUarc
  have hE_AK : MeasurableSet E_AK := (hA.prod hK).inter hUarc
  have hcp : closePairs (A ∪ K) = closePairs A ∪ (E_KA ∪ (E_AK ∪ closePairs K)) := by
    ext ⟨x, y⟩
    simp only [closePairs_def, E_KA, E_AK, Uarc, mem_inter_iff, mem_union, mem_prod, mem_ofPred_eq]
    tauto
  have hd1 : Disjoint (closePairs A) (E_KA ∪ (E_AK ∪ closePairs K)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨hxA, hyA⟩, _⟩ (⟨⟨hxK, _⟩, _⟩ | ⟨⟨_, hyK⟩, _⟩ | ⟨⟨hxK, _⟩, _⟩)
    · exact Set.disjoint_left.mp hdisj hxA hxK
    · exact Set.disjoint_left.mp hdisj hyA hyK
    · exact Set.disjoint_left.mp hdisj hxA hxK
  have hd2 : Disjoint E_KA (E_AK ∪ closePairs K) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨hxK, hyA⟩, _⟩ (⟨⟨hxA, _⟩, _⟩ | ⟨⟨_, hyK⟩, _⟩)
    · exact Set.disjoint_left.mp hdisj hxA hxK
    · exact Set.disjoint_left.mp hdisj hyA hyK
  have hd3 : Disjoint E_AK (closePairs K) := by
    rw [Set.disjoint_left]
    rintro ⟨x, _⟩ ⟨⟨hxA, _⟩, _⟩ ⟨⟨hxK, _⟩, _⟩
    exact Set.disjoint_left.mp hdisj hxA hxK
  have hKA_int : volume.real E_KA = ∫ x in K, forwardUnitDensity A x := by
    rw [volume_real_prod_eq_integral_fst hE_KA, ← integral_indicator hK]
    congr 1 with x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, forwardUnitDensity_def]
      congr 1; ext y; simp [E_KA, Uarc, hx, and_comm]
    · rw [indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' E_KA = ∅ := by ext y; simp [E_KA, hx]
      simp [hempty]
  have hAK_int : volume.real E_AK =
      ∫ y in K, forwardUnitDensity A (y - ((1 : ℝ) : AddCircle L)) := by
    rw [volume_real_prod_eq_integral_snd hE_AK, ← integral_indicator hK]
    congr 1 with y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, forwardUnitDensity_def]; congr 1; ext x
      simp only [E_AK, Uarc, mem_preimage, mem_inter_iff, mem_prod, hy, and_true, mem_ofPred_eq]
      rw [and_comm, ← mem_unitArc_iff, mem_unitArc_iff_mem_unitArc_sub_one]
    · rw [indicator_of_notMem hy]
      have hempty : (fun x : AddCircle L ↦ (x, y)) ⁻¹' E_AK = ∅ := by ext x; simp [E_AK, hy]
      simp [hempty]
  have hcross : volume.real E_KA + volume.real E_AK = ∫ x in K, symmUnitDensity A x := by
    rw [hKA_int, hAK_int, ← integral_add (integrable_forwardUnitDensity hA).integrableOn
      (integrable_forwardUnitDensity_sub_one hA).integrableOn]
    rfl
  simp only [smallDiffMeasure_def]
  rw [hcp, measureReal_union hd1 (hE_KA.union (hE_AK.union (measurableSet_closePairs hK))),
    measureReal_union hd2 (hE_AK.union (measurableSet_closePairs hK)),
    measureReal_union hd3 (measurableSet_closePairs hK)]
  linarith [hcross]

private lemma abs_smallDiffMeasure_union_Ico_sub_le (hL : 1 ≤ L) {A : Set (AddCircle L)}
    (hA : MeasurableSet A) {a z' δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hz' : z' ∈ Set.Icc a (a + δ))
    (hdisj : Disjoint A (((↑) : ℝ → AddCircle L) '' Set.Ico a (a + δ))) :
    |smallDiffMeasure (A ∪ ((↑) : ℝ → AddCircle L) '' Set.Ico a (a + δ)) -
        smallDiffMeasure A - δ * symmUnitDensity A (z' : AddCircle L)| ≤ 3 * δ ^ 2 := by
  have hδL : δ ≤ L := hδ1.trans hL
  let K : Set (AddCircle L) := ((↑) : ℝ → AddCircle L) '' Set.Ico a (a + δ)
  let K_oc : Set (AddCircle L) := ((↑) : ℝ → AddCircle L) '' Set.Ioc a (a + δ)
  have hab : a ≤ a + δ := by linarith
  have hK_meas : MeasurableSet K :=
    IsCircleInterval.measurableSet ⟨Set.Ico a (a + δ), Set.ordConnected_Ico, rfl⟩
  have hK_oc_meas : MeasurableSet K_oc :=
    IsCircleInterval.measurableSet ⟨Set.Ioc a (a + δ), Set.ordConnected_Ioc, rfl⟩
  have hK_ae : K =ᵐ[volume] K_oc := coe_image_Ico_ae_eq_Ioc a (a + δ)
  have hK_vol : volume.real K = δ := by
    rw [measureReal_congr hK_ae, measureReal_def,
      AddCircle.add_projection_respects_measure L a hK_oc_meas,
      preimage_coe_image_Ioc_inter_Ioc (L := L) (by linarith), Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hδ0]
  have hvol_decomp := smallDiffMeasure_union_disjoint hA hK_meas hdisj
  have hint_lift : (∫ x in K, symmUnitDensity A x) =
      ∫ t in Set.Ioc a (a + δ), symmUnitDensity A (t : AddCircle L) := by
    rw [setIntegral_congr_set hK_ae, ← integral_indicator hK_oc_meas,
      ← AddCircle.integral_preimage L a (K_oc.indicator (symmUnitDensity A))]
    have hind_eq : Set.EqOn
        (fun t : ℝ ↦ K_oc.indicator (symmUnitDensity A) (t : AddCircle L))
        ((Set.Ioc a (a + δ)).indicator (fun t : ℝ ↦ symmUnitDensity A (t : AddCircle L)))
        (Set.Ioc a (a + L)) := by
      intro t ht
      have hmem : (t : AddCircle L) ∈ K_oc ↔ t ∈ Set.Ioc a (a + δ) := by
        have h := Set.ext_iff.mp
          (preimage_coe_image_Ioc_inter_Ioc (L := L) (a := a) (b := a + δ) (by linarith)) t
        simpa only [K_oc, mem_inter_iff, mem_preimage, ht, and_true] using h
      dsimp only
      by_cases htδ : t ∈ Set.Ioc a (a + δ)
      · rw [indicator_of_mem (hmem.mpr htδ), indicator_of_mem htδ]
      · rw [indicator_of_notMem (mt hmem.mp htδ), indicator_of_notMem htδ]
    rw [setIntegral_congr_fun measurableSet_Ioc hind_eq, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right (by linarith))]
  have hlip := lipschitzWith_symmUnitDensity_coe hL hA
  have hconst_int : δ * symmUnitDensity A (z' : AddCircle L) =
      ∫ _t in Set.Ioc a (a + δ), symmUnitDensity A (z' : AddCircle L) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, add_sub_cancel_left]
  have hint_g : IntegrableOn (fun t : ℝ ↦ symmUnitDensity A (t : AddCircle L))
      (Set.Ioc a (a + δ)) volume := by
    have : Fact (volume (Set.Ioc a (a + δ)) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine Integrable.of_bound hlip.continuous.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (symmUnitDensity_nonneg A _)]
    linarith [forwardUnitDensity_le_one hL hA (t : AddCircle L),
      forwardUnitDensity_le_one hL hA ((t : AddCircle L) - ((1 : ℝ) : AddCircle L)),
      symmUnitDensity_def A (t : AddCircle L)]
  have hint_c : IntegrableOn (fun _ : ℝ ↦ symmUnitDensity A (z' : AddCircle L))
      (Set.Ioc a (a + δ)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have herr_cross : |(∫ x in K, symmUnitDensity A x) -
      δ * symmUnitDensity A (z' : AddCircle L)| ≤ δ ^ 2 := by
    rw [hint_lift, hconst_int, ← integral_sub hint_g hint_c, ← Real.norm_eq_abs]
    calc
      ‖∫ t in Set.Ioc a (a + δ),
          (symmUnitDensity A (t : AddCircle L) - symmUnitDensity A (z' : AddCircle L))‖
          ≤ ∫ t in Set.Ioc a (a + δ),
              ‖symmUnitDensity A (t : AddCircle L) - symmUnitDensity A (z' : AddCircle L)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Set.Ioc a (a + δ), δ := by
            refine setIntegral_mono_on (hint_g.sub hint_c).norm
              (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦ ?_
            have hd := hlip.dist_le_mul t z'
            simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
            rw [Real.norm_eq_abs]
            exact hd.trans (abs_le.mpr ⟨by linarith [ht.1, hz'.2], by linarith [ht.2, hz'.1]⟩)
      _ = δ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab,
              add_sub_cancel_left, sq]
  have hKK_le : smallDiffMeasure K ≤ δ ^ 2 := by
    calc
      smallDiffMeasure K ≤ volume.real (K ×ˢ K) := measureReal_mono fun _ hp ↦ hp.1
      _ = volume.real K * volume.real K := measureReal_prod_prod K K
      _ = δ ^ 2 := by rw [hK_vol, sq]
  have hKK_nn : 0 ≤ smallDiffMeasure K := smallDiffMeasure_nonneg K
  have hgoal_eq : smallDiffMeasure (A ∪ K) - smallDiffMeasure A -
      δ * symmUnitDensity A (z' : AddCircle L) =
      ((∫ x in K, symmUnitDensity A x) - δ * symmUnitDensity A (z' : AddCircle L)) +
        smallDiffMeasure K := by
    linarith [hvol_decomp]
  rw [hgoal_eq]
  calc
    |((∫ x in K, symmUnitDensity A x) - δ * symmUnitDensity A (z' : AddCircle L)) +
        smallDiffMeasure K|
        ≤ |(∫ x in K, symmUnitDensity A x) - δ * symmUnitDensity A (z' : AddCircle L)| +
            |smallDiffMeasure K| := abs_add_le _ _
    _ ≤ δ ^ 2 + δ ^ 2 := add_le_add herr_cross (by rw [abs_of_nonneg hKK_nn]; exact hKK_le)
    _ ≤ 3 * δ ^ 2 := by nlinarith

/-- First-order left-endpoint perturbation of $\Phi(A)$ when adjoining a disjoint short arc
$[z' - \delta, z')$ (`0 ≤ δ ≤ 1 ≤ L`). -/
theorem abs_smallDiffMeasure_union_left_sub_le (hL : 1 ≤ L) {A : Set (AddCircle L)}
    (hA : MeasurableSet A) {z' δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdisj : Disjoint A (((↑) : ℝ → AddCircle L) '' Set.Ico (z' - δ) z')) :
    |smallDiffMeasure (A ∪ ((↑) : ℝ → AddCircle L) '' Set.Ico (z' - δ) z') -
        smallDiffMeasure A - δ * symmUnitDensity A (z' : AddCircle L)| ≤ 3 * δ ^ 2 := by
  have heq : z' - δ + δ = z' := sub_add_cancel z' δ
  have hdisj' : Disjoint A (((↑) : ℝ → AddCircle L) '' Set.Ico (z' - δ) (z' - δ + δ)) := by
    rwa [heq]
  simpa only [heq] using abs_smallDiffMeasure_union_Ico_sub_le hL hA hδ0 hδ1
    ⟨by linarith, by linarith⟩ hdisj'

/-- First-order right-endpoint perturbation of $\Phi(A)$ when adjoining a disjoint short arc
$[z', z' + \delta)$ (`0 ≤ δ ≤ 1 ≤ L`). -/
theorem abs_smallDiffMeasure_union_right_sub_le (hL : 1 ≤ L) {A : Set (AddCircle L)}
    (hA : MeasurableSet A) {z' δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdisj : Disjoint A (((↑) : ℝ → AddCircle L) '' Set.Ico z' (z' + δ))) :
    |smallDiffMeasure (A ∪ ((↑) : ℝ → AddCircle L) '' Set.Ico z' (z' + δ)) -
        smallDiffMeasure A - δ * symmUnitDensity A (z' : AddCircle L)| ≤ 3 * δ ^ 2 :=
  abs_smallDiffMeasure_union_Ico_sub_le hL hA hδ0 hδ1 ⟨le_rfl, by linarith⟩ hdisj

/-- Lipschitz continuity of the small-difference measure $\Phi$ with respect to the measure of the
symmetric difference $A \mathbin{\triangle} B$ on $\mathrm{AddCircle}\ L$. -/
theorem abs_smallDiffMeasure_sub_le {A B : Set (AddCircle L)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    |smallDiffMeasure A - smallDiffMeasure B| ≤ 2 * L * volume.real (symmDiff A B) := by
  have hcpA : MeasurableSet (closePairs A) := measurableSet_closePairs hA
  have hcpB : MeasurableSet (closePairs B) := measurableSet_closePairs hB
  have h1 := measureReal_inter_add_sdiff hcpB (measure_ne_top volume (closePairs A))
  have h2 := measureReal_inter_add_sdiff hcpA (measure_ne_top volume (closePairs B))
  rw [inter_comm (closePairs B)] at h2
  have hdiff_eq : smallDiffMeasure A - smallDiffMeasure B =
      volume.real (closePairs A \ closePairs B) - volume.real (closePairs B \ closePairs A) := by
    simp only [smallDiffMeasure_def]; linarith
  have habs_le : |smallDiffMeasure A - smallDiffMeasure B| ≤
      volume.real (symmDiff (closePairs A) (closePairs B)) := by
    rw [hdiff_eq, measureReal_symmDiff_eq hcpA hcpB, abs_le]
    have hnn1 : 0 ≤ volume.real (closePairs A \ closePairs B) := measureReal_nonneg
    have hnn2 : 0 ≤ volume.real (closePairs B \ closePairs A) := measureReal_nonneg
    exact ⟨by linarith, by linarith⟩
  calc
    |smallDiffMeasure A - smallDiffMeasure B|
        ≤ volume.real (symmDiff (closePairs A) (closePairs B)) := habs_le
    _ ≤ volume.real ((symmDiff A B) ×ˢ (Set.univ : Set (AddCircle L)) ∪
          (Set.univ : Set (AddCircle L)) ×ˢ (symmDiff A B)) :=
        measureReal_mono (symmDiff_closePairs_subset A B)
    _ ≤ volume.real ((symmDiff A B) ×ˢ (Set.univ : Set (AddCircle L))) +
          volume.real ((Set.univ : Set (AddCircle L)) ×ˢ (symmDiff A B)) :=
        measureReal_union_le _ _
    _ = volume.real (symmDiff A B) * L + L * volume.real (symmDiff A B) := by
        change (volume.prod volume).real _ + (volume.prod volume).real _ = _
        rw [measureReal_prod_prod, measureReal_prod_prod, volume_real_univ]
    _ = 2 * L * volume.real (symmDiff A B) := by ring

/-! ### Circle-interval density lower bound and regularity approximation -/

/-- For $1 \le L$, every circle interval $I \subseteq \mathrm{AddCircle}\ L$, and every point
$x \in I$, the symmetric unit-arc density satisfies $g_I(x) \ge \min\{\lambda(I), 1\}$. -/
theorem le_symmUnitDensity_of_isCircleInterval (hL : 1 ≤ L) {I : Set (AddCircle L)}
    (hI : IsCircleInterval I) {x : AddCircle L} (hx : x ∈ I) :
    min (volume.real I) 1 ≤ symmUnitDensity I x := by
  have hI_meas : MeasurableSet I := hI.measurableSet
  obtain ⟨J, hJ, rfl⟩ := hI
  obtain ⟨x', hx'J, rfl⟩ := hx
  rw [symmUnitDensity_coe_eq hL hI_meas x']
  have hJ_pre : Set.Icc (x' - 1) (x' + 1) ∩ J ⊆
      Set.Icc (x' - 1) (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' (((↑) : ℝ → AddCircle L) '' J) :=
    inter_subset_inter_right _ (subset_preimage_image _ _)
  have hmono : volume.real (Set.Icc (x' - 1) (x' + 1) ∩ J) ≤
      volume.real (Set.Icc (x' - 1) (x' + 1) ∩
        ((↑) : ℝ → AddCircle L) ⁻¹' (((↑) : ℝ → AddCircle L) '' J)) :=
    measureReal_mono hJ_pre (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
  by_cases hleft : x' - 1 ∈ J
  · have hsub : Set.Icc (x' - 1) x' ⊆ Set.Icc (x' - 1) (x' + 1) ∩ J :=
      subset_inter (Icc_subset_Icc_right (by linarith)) (hJ.out hleft hx'J)
    have h1 : 1 ≤ volume.real (Set.Icc (x' - 1) (x' + 1) ∩ J) := by
      calc
        (1 : ℝ) = volume.real (Set.Icc (x' - 1) x') := by
          rw [Real.volume_real_Icc_of_le (by linarith)]; ring
        _ ≤ volume.real (Set.Icc (x' - 1) (x' + 1) ∩ J) :=
          measureReal_mono hsub (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
    exact (min_le_right _ _).trans (h1.trans hmono)
  · by_cases hright : x' + 1 ∈ J
    · have hsub : Set.Icc x' (x' + 1) ⊆ Set.Icc (x' - 1) (x' + 1) ∩ J :=
        subset_inter (Icc_subset_Icc_left (by linarith)) (hJ.out hx'J hright)
      have h1 : 1 ≤ volume.real (Set.Icc (x' - 1) (x' + 1) ∩ J) := by
        calc
          (1 : ℝ) = volume.real (Set.Icc x' (x' + 1)) := by
            rw [Real.volume_real_Icc_of_le (by linarith)]; ring
          _ ≤ volume.real (Set.Icc (x' - 1) (x' + 1) ∩ J) :=
            measureReal_mono hsub
              (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
      exact (min_le_right _ _).trans (h1.trans hmono)
    · have hJ_sub : J ⊆ Set.Icc (x' - 1) (x' + 1) := fun t ht ↦
        ⟨by by_contra hlt; exact hleft (hJ.out ht hx'J ⟨by linarith, by linarith⟩),
         by by_contra hgt; exact hright (hJ.out hx'J ht ⟨by linarith, by linarith⟩)⟩
      rw [inter_eq_self_of_subset_right hJ_sub] at hmono
      let a := sInf J
      let b := sSup J
      have hbdd_below : BddBelow J := ⟨x' - 1, fun t ht ↦ (hJ_sub ht).1⟩
      have hbdd_above : BddAbove J := ⟨x' + 1, fun t ht ↦ (hJ_sub ht).2⟩
      have hab : a ≤ b := (csInf_le hbdd_below hx'J).trans (le_csSup hbdd_above hx'J)
      have hJ_Icc : J ⊆ Set.Icc a b := fun t ht ↦ ⟨csInf_le hbdd_below ht, le_csSup hbdd_above ht⟩
      have hIoo_J : Set.Ioo a b ⊆ J := by
        rintro t ⟨hat, htb⟩
        obtain ⟨u, huJ, hut⟩ := exists_lt_of_csInf_lt ⟨x', hx'J⟩ hat
        obtain ⟨v, hvJ, htv⟩ := exists_lt_of_lt_csSup ⟨x', hx'J⟩ htb
        exact hJ.out huJ hvJ ⟨hut.le, htv.le⟩
      have hvol_J : volume.real J = b - a := by
        have hle1 : volume.real J ≤ volume.real (Set.Icc a b) :=
          measureReal_mono hJ_Icc measure_Icc_lt_top.ne
        have hle2 : volume.real (Set.Ioo a b) ≤ volume.real J :=
          measureReal_mono hIoo_J (measure_ne_top_of_subset hJ_Icc measure_Icc_lt_top.ne)
        rw [Real.volume_real_Icc_of_le hab] at hle1
        rw [Real.volume_real_Ioo_of_le hab] at hle2
        exact le_antisymm hle1 hle2
      have hvol_img : volume.real (((↑) : ℝ → AddCircle L) '' J) ≤ b - a := by
        rcases le_or_gt (b - a) L with habL | habL
        · calc
            volume.real (((↑) : ℝ → AddCircle L) '' J)
                ≤ volume.real (((↑) : ℝ → AddCircle L) '' Set.Icc a b) :=
                  measureReal_mono (image_mono hJ_Icc)
            _ = b - a := by
                  simpa only [inter_univ, preimage_univ, Real.volume_real_Icc_of_le hab] using
                    volume_coe_image_Icc_inter_eq_real habL MeasurableSet.univ
        · calc
            volume.real (((↑) : ℝ → AddCircle L) '' J)
                ≤ volume.real (Set.univ : Set (AddCircle L)) :=
                  measureReal_mono (subset_univ _)
            _ = L := volume_real_univ
            _ ≤ b - a := habL.le
      exact (min_le_left _ _).trans (hvol_img.trans (hvol_J ▸ hmono))

/-- Every measurable set $A \subseteq \mathrm{AddCircle}\ L$ can be approximated to within any
$\varepsilon > 0$ in symmetric-difference Haar measure by a finite union of circle intervals. -/
theorem exists_isFiniteCircleIntervalUnion_symmDiff_lt {A : Set (AddCircle L)}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (AddCircle L), IsFiniteCircleIntervalUnion B ∧ volume.real (symmDiff B A) < ε := by
  let F : Set ℝ := Set.Ioc 0 (0 + L)
  let A₀ : Set ℝ := ((↑) : ℝ → AddCircle L) ⁻¹' A ∩ F
  have hA₀_meas : MeasurableSet A₀ :=
    (hA.preimage AddCircle.measurable_mk').inter measurableSet_Ioc
  have hA₀_fin : volume A₀ ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne
  have hε2_ne : ENNReal.ofReal (ε / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨U, hA₀U, hUo, _, hU_diff⟩ := hA₀_meas.exists_isOpen_sdiff_lt hA₀_fin hε2_ne
  obtain ⟨K, hKA₀, hKc, hK_diff⟩ := hA₀_meas.exists_isCompact_sdiff_lt hA₀_fin hε2_ne
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Set.Ioo (x - r) (x + r) ⊆ U := fun x hxK ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hUo x (hA₀U (hKA₀ hxK))
    exact ⟨r, hr, by simpa only [Real.ball_eq_Ioo] using hsub⟩
  classical
  choose r hr_pos hr_sub using fun x : K ↦ hball x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Set.Ioo (x.1 - r x) (x.1 + r x) := fun y hyK ↦
    mem_iUnion.mpr ⟨⟨y, hyK⟩, ⟨by linarith [hr_pos ⟨y, hyK⟩], by linarith [hr_pos ⟨y, hyK⟩]⟩⟩
  obtain ⟨t, ht_cov⟩ := hKc.elim_finite_subcover
    (fun x : K ↦ Set.Ioo (x.1 - r x) (x.1 + r x)) (fun _ ↦ isOpen_Ioo) hcov
  let e := t.equivFin.symm
  let J : Fin t.card → Set ℝ :=
    fun i ↦ Set.Ioo ((e i).1.1 - r (e i).1) ((e i).1.1 + r (e i).1) ∩ F
  let B₀ : Set ℝ := ⋃ i, J i
  have hJ_ord : ∀ i, (J i).OrdConnected := fun _ ↦
    Set.ordConnected_Ioo.inter Set.ordConnected_Ioc
  have hB₀_sub_F : B₀ ⊆ F := iUnion_subset fun _ ↦ inter_subset_right
  have hK_sub_B₀ : K ⊆ B₀ := fun y hyK ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht_cov hyK)
    refine mem_iUnion.mpr ⟨t.equivFin ⟨x, hxt⟩, ?_⟩
    simp only [J, e, Equiv.symm_apply_apply]
    exact ⟨hyx, (hKA₀ hyK).2⟩
  have hB₀_sub_U : B₀ ⊆ U := iUnion_subset fun i ↦ inter_subset_left.trans (hr_sub (e i).1)
  let B : Set (AddCircle L) := ((↑) : ℝ → AddCircle L) '' B₀
  have hB_union : IsFiniteCircleIntervalUnion B :=
    ⟨t.card, fun i ↦ ((↑) : ℝ → AddCircle L) '' J i, fun i ↦ ⟨J i, hJ_ord i, rfl⟩,
      by simp only [B, B₀, image_iUnion]⟩
  refine ⟨B, hB_union, ?_⟩
  have hpre_B : ((↑) : ℝ → AddCircle L) ⁻¹' B ∩ F = B₀ := by
    ext y
    simp only [B, mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun hyB₀ ↦ ⟨⟨y, hyB₀, rfl⟩, hB₀_sub_F hyB₀⟩⟩
    rintro ⟨⟨z, hzB₀, hzy⟩, hyF⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hB₀_sub_F hzB₀) hyF).mp hzy ▸ hzB₀
  have hpre_symm : ((↑) : ℝ → AddCircle L) ⁻¹' (symmDiff B A) ∩ F = symmDiff B₀ A₀ := by
    ext y
    have hB_iff : y ∈ F → ((y : AddCircle L) ∈ B ↔ y ∈ B₀) := fun hyF ↦ by
      simpa only [mem_inter_iff, mem_preimage, hyF, and_true] using Set.ext_iff.mp hpre_B y
    by_cases hyF : y ∈ F
    · simp only [A₀, mem_inter_iff, hyF, and_true, mem_preimage, Set.mem_symmDiff, hB_iff hyF]
    · have hyB₀ : y ∉ B₀ := fun h ↦ hyF (hB₀_sub_F h)
      have hyA₀ : y ∉ A₀ := fun h ↦ hyF h.2
      simp [hyF, hyB₀, hyA₀, Set.mem_symmDiff]
  have hsymm_sub : symmDiff B₀ A₀ ⊆ (U \ A₀) ∪ (A₀ \ K) := by
    rintro y (⟨hyB₀, hyA₀⟩ | ⟨hyA₀, hyB₀⟩)
    · exact Or.inl ⟨hB₀_sub_U hyB₀, hyA₀⟩
    · exact Or.inr ⟨hyA₀, fun hyK ↦ hyB₀ (hK_sub_B₀ hyK)⟩
  have hvol_lt : volume (symmDiff B A) < ENNReal.ofReal ε := by
    rw [AddCircle.add_projection_respects_measure L 0 (hB_union.measurableSet.symmDiff hA),
      hpre_symm]
    calc
      volume (symmDiff B₀ A₀) ≤ volume ((U \ A₀) ∪ (A₀ \ K)) := measure_mono hsymm_sub
      _ ≤ volume (U \ A₀) + volume (A₀ \ K) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hU_diff hK_diff
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  rw [measureReal_def]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hvol_lt).trans_eq
    (ENNReal.toReal_ofReal hε.le)

end PerturbationAndApprox

/-! ### Planar close pairs and strip decomposition -/

/-- The set of real close pairs $\{(x, y) \in A^2 : x \le y \le x + 1\}$ for a subset
$A \subseteq \mathbb{R}$. -/
def realClosePairs (A : Set ℝ) : Set (ℝ × ℝ) :=
  {p ∈ A ×ˢ A | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1}

/-- Definitional equality for `realClosePairs`. -/
theorem realClosePairs_def (A : Set ℝ) :
    realClosePairs A = {p ∈ A ×ˢ A | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1} :=
  rfl

@[simp, grind =]
theorem mem_realClosePairs_iff {A : Set ℝ} {p : ℝ × ℝ} :
    p ∈ realClosePairs A ↔ p ∈ A ×ˢ A ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1 :=
  Iff.rfl

/-- If $A \subseteq \mathbb{R}$ is measurable, then `realClosePairs A` is measurable in
$\mathbb{R}^2$. -/
theorem measurableSet_realClosePairs {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (realClosePairs A) :=
  (hA.prod hA).inter ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
    (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet)

/-- The two-dimensional Lebesgue measure $\Phi(A)$ of close pairs in $A \subseteq \mathbb{R}$. -/
noncomputable def realSmallDiffMeasure (A : Set ℝ) : ℝ :=
  volume.real (realClosePairs A)

/-- Definitional equality for `realSmallDiffMeasure`. -/
theorem realSmallDiffMeasure_def (A : Set ℝ) :
    realSmallDiffMeasure A = volume.real (realClosePairs A) :=
  rfl

@[simp, grind =]
theorem realSmallDiffMeasure_empty : realSmallDiffMeasure ∅ = 0 := by
  simp [realSmallDiffMeasure, realClosePairs]

/-- The real small-difference measure is always nonnegative. -/
theorem realSmallDiffMeasure_nonneg (A : Set ℝ) : 0 ≤ realSmallDiffMeasure A :=
  measureReal_nonneg

/-- The main diagonal strip $D_1 = \{(x, y) \in [0, L)^2 : x \le y \le x + 1\}$ in
$\mathbb{R}^2$. -/
def planarMainStrip (L : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Set.Ico 0 L ×ˢ Set.Ico 0 L | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1}

/-- Definitional equality for `planarMainStrip`. -/
theorem planarMainStrip_def (L : ℝ) :
    planarMainStrip L = {p ∈ Set.Ico 0 L ×ˢ Set.Ico 0 L | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1} :=
  rfl

@[simp, grind =]
theorem mem_planarMainStrip_iff {L : ℝ} {p : ℝ × ℝ} :
    p ∈ planarMainStrip L ↔ p ∈ Set.Ico 0 L ×ˢ Set.Ico 0 L ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 1 :=
  Iff.rfl

/-- The main strip `planarMainStrip L` is measurable in $\mathbb{R}^2$. -/
theorem measurableSet_planarMainStrip (L : ℝ) : MeasurableSet (planarMainStrip L) :=
  (measurableSet_Ico.prod measurableSet_Ico).inter
    ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet)

/-- The wrap-around corner triangle $D_2 = \{(x, y) \in [L - 1, L) \times [0, 1] :
y \le x + 1 - L\}$ in $\mathbb{R}^2$. -/
def planarWrapStrip (L : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Set.Ico (L - 1) L ×ˢ Set.Icc (0 : ℝ) 1 | p.2 ≤ p.1 + 1 - L}

/-- Definitional equality for `planarWrapStrip`. -/
theorem planarWrapStrip_def (L : ℝ) :
    planarWrapStrip L = {p ∈ Set.Ico (L - 1) L ×ˢ Set.Icc (0 : ℝ) 1 | p.2 ≤ p.1 + 1 - L} :=
  rfl

@[simp, grind =]
theorem mem_planarWrapStrip_iff {L : ℝ} {p : ℝ × ℝ} :
    p ∈ planarWrapStrip L ↔ p ∈ Set.Ico (L - 1) L ×ˢ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ p.1 + 1 - L :=
  Iff.rfl

/-- The wrap-around strip `planarWrapStrip L` is measurable in $\mathbb{R}^2$. -/
theorem measurableSet_planarWrapStrip (L : ℝ) : MeasurableSet (planarWrapStrip L) :=
  (measurableSet_Ico.prod measurableSet_Icc).inter
    (isClosed_le continuous_snd
      ((continuous_fst.add continuous_const).sub continuous_const)).measurableSet

/-- For every $L \ge 1$, the two-dimensional Lebesgue measure of `planarWrapStrip L` is $1 / 2$. -/
theorem volume_planarWrapStrip {L : ℝ} (hL : 1 ≤ L) :
    volume.real (planarWrapStrip L) = 1 / 2 := by
  let B : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc (0 : ℝ) 1
  have hsub_box : planarWrapStrip L ⊆ B := fun ⟨x, y⟩ ⟨⟨⟨hx1, hx2⟩, hy⟩, _⟩ ↦
    ⟨⟨by linarith [hL], hx2.le⟩, hy⟩
  have hfin_wrap : volume (planarWrapStrip L) ≠ ⊤ :=
    measure_ne_top_of_subset hsub_box <| by
      change (volume.prod volume) B ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let W : Set (ℝ × ℝ) := {p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 | p.2 ≤ p.1}
  let W₁ : Set (ℝ × ℝ) := {p ∈ S | p.2 ≤ p.1}
  let W₂ : Set (ℝ × ℝ) := {p ∈ S | p.1 ≤ p.2}
  have hS_fin : volume S ≠ ⊤ := by
    change (volume.prod volume) S ≠ ⊤
    rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hW_meas : MeasurableSet W :=
    (measurableSet_Ico.prod measurableSet_Icc).inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hW₂_meas : MeasurableSet W₂ :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hW₁_meas : MeasurableSet W₁ :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hshift_mp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - (L - 1), p.2)) volume volume :=
    (measurePreserving_sub_right volume (L - 1)).prod (MeasurePreserving.id volume)
  have hshift_eq : (fun p : ℝ × ℝ ↦ (p.1 - (L - 1), p.2)) ⁻¹' W = planarWrapStrip L := by
    ext ⟨x, y⟩
    simp only [W, mem_preimage, mem_planarWrapStrip_iff, mem_prod, mem_Ico, mem_Icc, mem_ofPred_eq]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, hy⟩, h3⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, hy⟩, by linarith⟩,
      fun ⟨⟨⟨h1, h2⟩, hy⟩, h3⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, hy⟩, by linarith⟩⟩
  have hW_eq_W₁ : volume W = volume W₁ := by
    have hsub : W ⊆ W₁ := fun ⟨x, y⟩ ⟨⟨⟨hx0, hx1⟩, hy⟩, hyx⟩ ↦ ⟨⟨⟨hx0, hx1.le⟩, hy⟩, hyx⟩
    have hdiff : W₁ \ W ⊆ ({1} : Set ℝ) ×ˢ Set.Icc 0 1 := by
      rintro ⟨x, y⟩ ⟨⟨⟨⟨hx0, hx1⟩, hy⟩, hyx⟩, hnot⟩
      exact ⟨mem_singleton_iff.mpr (le_antisymm hx1
        (not_lt.mp fun hlt ↦ hnot ⟨⟨⟨hx0, hlt⟩, hy⟩, hyx⟩)), hy⟩
    have hedge : volume (({1} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1) = 0 := by
      change (volume.prod volume) _ = 0; simp [prod_prod]
    exact measure_eq_measure_of_null_sdiff hsub (measure_mono_null hdiff hedge)
  have hW₂_eq_W₁ : volume W₂ = volume W₁ := by
    have hswap : Prod.swap ⁻¹' W₁ = W₂ := by
      ext ⟨x, y⟩; simp [W₁, W₂, S, and_comm]
    have hmp_swap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_swap
    rw [← hswap, hmp_swap.measure_preimage hW₁_meas.nullMeasurableSet]
  have hdiag : volume (W₁ ∩ W₂) = 0 := by
    change (volume.prod volume) (W₁ ∩ W₂) = 0
    rw [Measure.prod_apply (hW₁_meas.inter hW₂_meas)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hW₁_meas.inter hW₂_meas))).mpr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpt : Prod.mk x ⁻¹' (W₁ ∩ W₂) ⊆ {x} :=
      fun y ⟨⟨_, hyx⟩, ⟨_, hxy⟩⟩ ↦ mem_singleton_iff.mpr (le_antisymm hyx hxy)
    exact measure_mono_null hpt (measure_singleton x)
  have hunion : W₁ ∪ W₂ = S := by
    ext ⟨x, y⟩; simp only [W₁, W₂, S, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hS ↦ (le_total y x).elim (fun h ↦ Or.inl ⟨hS, h⟩) (fun h ↦ Or.inr ⟨hS, h⟩)⟩
  have hW₁_fin : volume W₁ ≠ ⊤ := measure_ne_top_of_subset (fun _ h ↦ h.1) hS_fin
  have hW₂_fin : volume W₂ ≠ ⊤ := measure_ne_top_of_subset (fun _ h ↦ h.1) hS_fin
  have hadd := measureReal_union_add_inter hW₂_meas hW₁_fin hW₂_fin
  have hS_real : volume.real S = 1 := by
    change (volume.prod volume).real S = 1
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
  have hdiag_real : volume.real (W₁ ∩ W₂) = 0 := by simp [measureReal_def, hdiag]
  have hW₂_real : volume.real W₂ = volume.real W₁ := by simp [measureReal_def, hW₂_eq_W₁]
  have hwrap_real : volume.real (planarWrapStrip L) = volume.real W₁ := by
    rw [measureReal_eq_measureReal_iff hfin_wrap hW₁_fin, ← hshift_eq,
      hshift_mp.measure_preimage hW_meas.nullMeasurableSet, hW_eq_W₁]
  rw [hunion, hS_real, hdiag_real, hW₂_real] at hadd
  linarith

/-- For $1 \le L$ and any measurable set $B \subseteq [0, L)$, the circle small-difference measure
$\Phi(\pi(B))$ equals the planar Lebesgue measure of $(B \times B) \cap (D_1 \cup D_2)$. -/
theorem smallDiffMeasure_coe_image_Ico_eq {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Set.Ico 0 L) :
    smallDiffMeasure (((↑) : ℝ → AddCircle L) '' B) =
      volume.real ((B ×ˢ B) ∩ (planarMainStrip L ∪ planarWrapStrip L)) := by
  have hLpos : 0 < L := Fact.out
  let π : ℝ → AddCircle L := (↑)
  let A : Set (AddCircle L) := π '' B
  have hA_meas : MeasurableSet A := by
    let e := (AddCircle.measurableEquivIco L 0).symm
    have hB_sub' : B ⊆ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub
    have hB_eq : A = e '' ((Subtype.val : Set.Ico 0 (0 + L) → ℝ) ⁻¹' B) := by
      ext y
      simp only [A, e, measurableEquivIco, equivIco, QuotientAddGroup.equivIcoMod,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, mem_image,
        mem_preimage, Subtype.exists]
      exact ⟨fun ⟨x, hxB, hy⟩ ↦ ⟨x, hB_sub' hxB, hxB, hy⟩, fun ⟨x, _, hxB, hy⟩ ↦ ⟨x, hxB, hy⟩⟩
    rw [hB_eq]
    exact e.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hB_meas)
  have hmp₁ : MeasurePreserving π (volume.restrict (Set.Ico 0 L)) volume := by
    have h := AddCircle.measurePreserving_mk L 0
    rwa [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at h
  have hmp₂ : MeasurePreserving (Prod.map π π)
      (volume.restrict (Set.Ico 0 L ×ˢ Set.Ico 0 L)) volume := by
    have h := hmp₁.prod hmp₁
    change MeasurePreserving (Prod.map π π) ((volume.prod volume).restrict _) volume
    rwa [← Measure.prod_restrict]
  have hvol_eq : volume (closePairs A) =
      volume ((Prod.map π π) ⁻¹' closePairs A ∩ (Set.Ico 0 L ×ˢ Set.Ico 0 L)) := by
    rw [← hmp₂.measure_preimage (measurableSet_closePairs hA_meas).nullMeasurableSet,
      Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ico)]
  have hset_eq : (Prod.map π π) ⁻¹' closePairs A ∩ (Set.Ico 0 L ×ˢ Set.Ico 0 L) =
      (B ×ˢ B) ∩ (planarMainStrip L ∪ planarWrapStrip L) := by
    ext ⟨x, y⟩
    have hinj : ∀ {u : ℝ}, u ∈ Set.Ico 0 L → (π u ∈ A ↔ u ∈ B) := fun {u} hu ↦ by
      refine ⟨?_, fun huB ↦ ⟨u, huB, rfl⟩⟩
      rintro ⟨v, hvB, hvu⟩
      have hv : v ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub hvB
      have hu' : u ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hu
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hv hu').mp hvu ▸ hvB
    constructor
    · rintro ⟨⟨⟨hxA, hyA⟩, ⟨t, ⟨ht0, ht1⟩, htyx⟩⟩, ⟨hxQ, hyQ⟩⟩
      dsimp only [Prod.map_apply] at hxA hyA htyx hxQ hyQ
      refine ⟨⟨(hinj hxQ).mp hxA, (hinj hyQ).mp hyA⟩, ?_⟩
      have hzero : ((y - x - t : ℝ) : AddCircle L) = 0 := by
        rw [coe_sub L, coe_sub L, htyx]
        exact sub_self _
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L).mp hzero
      rw [zsmul_eq_mul] at hk
      have hk_lt_one : (k : ℝ) < 1 := by nlinarith [hxQ.1, hyQ.2, ht0, hk, hLpos]
      have hk_gt_neg_two : (-2 : ℝ) < k := by nlinarith [hxQ.2, hyQ.1, ht1, hL, hk, hLpos]
      have hk1 : k < 1 := by exact_mod_cast hk_lt_one
      have hk2 : -2 < k := by exact_mod_cast hk_gt_neg_two
      have hk_cases : k = 0 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl
      · simp only [Int.cast_zero, zero_mul] at hk
        exact Or.inl ⟨⟨hxQ, hyQ⟩, by linarith, by linarith⟩
      · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
        exact Or.inr ⟨⟨⟨by linarith [hyQ.1, ht1, hk], hxQ.2⟩,
          ⟨hyQ.1, by linarith [hxQ.2, ht1, hk]⟩⟩, by linarith⟩
    · rintro ⟨⟨hxB, hyB⟩, hstrip⟩
      have hxQ : x ∈ Set.Ico 0 L := hB_sub hxB
      have hyQ : y ∈ Set.Ico 0 L := hB_sub hyB
      refine ⟨⟨⟨⟨x, hxB, rfl⟩, ⟨y, hyB, rfl⟩⟩, ?_⟩, ⟨hxQ, hyQ⟩⟩
      rcases hstrip with ⟨_, hxy1, hxy2⟩ | ⟨⟨hxL1, _⟩, hyxL⟩
      · exact ⟨y - x, ⟨by linarith, by linarith⟩, coe_sub L y x⟩
      · refine ⟨y - x + L, ⟨by linarith [hxQ.2, hyQ.1], by linarith⟩, ?_⟩
        rw [coe_add_period, coe_sub L]
        rfl
  rw [smallDiffMeasure_def, measureReal_def, hvol_eq, hset_eq, ← measureReal_def]

end Papers.arxiv_2410_23868
