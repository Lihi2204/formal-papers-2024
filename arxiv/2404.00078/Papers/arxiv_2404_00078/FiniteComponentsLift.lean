module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.FiniteComponents

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multiplicity-1 Lifted Skyscrapers and Component-Sequence Injectivity

This module formalizes the foundational skyscraper-lifting and injectivity machinery needed for
Lemma 6.3 and Theorem 6 of Section 6 of `arXiv:2404.00078` (*Irreversible and dissipative systems*,
J. Beck, W. W. L. Chen, Y. Yang):

- **Multiplicity-1 lifted skyscrapers (`IsMultOne`, `liftPsi`, `liftPhi`, eq. `(6.8)`)**:
  exact vertical fiber preservation, finite-interval-union structure, and unit area
  `(Count × vol) (liftPsi P α S) = 1` when `yCoord S` has nonempty interior.
- **Iterative component sequence and collision-free injectivity (`compSeq`, `collYSet`,
  `dissipativeEdgeMap_injOn_of_not_mem_coll`, `injOn_dissipativeEdgeMap_infSkyscraper_inter`)**:
  injectivity of `P.dissipativeEdgeMap α` on `infSkyscraper P α` away from the null collision set
  `collYSet P α` (`eq5.15`), together with measurability and backward-preimage measure
  preservation lemmas used in `FiniteComponentsTheorem6`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section LocalHelpers

lemma dissipativeEdgeMap_snd_eq {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (q : Sq × ℝ) : (P.dissipativeEdgeMap α q).2 = circleRot α q.2 := by
  simpa only [projModOne_apply] using projModOne_dissipativeEdgeMap P α q

lemma dissipativeEdgeMap_iterate_snd_eq {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (n : ℕ)
    (q : Sq × ℝ) : ((P.dissipativeEdgeMap α)^[n] q).2 = (circleRot α)^[n] q.2 := by
  simpa only [projModOne_apply] using projModOne_dissipativeEdgeMap_iterate P α n q

private lemma dissipativeEdgeMap_last_eq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {n : ℕ}
    {q : Sq × ℝ} (hq : q ∈ infEdgeA P α)
    (hret : q ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) :
    P.dissipativeEdgeMap α ((origamiEdgeMap P.origami α)^[n] q) = dissipativeInducedA P α q := by
  have hhit : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[n] q) =
      inducedAB P α q := by
    rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) n q, inducedAB_def,
      firstReturnTime_eq_of_mem_returnLevelSet hret]
  have hAB := (bijOn_inducedAB P hα0 hα hne).mapsTo
    ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq)
  by_cases hB : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[n] q) ∈ edgeSetB P
  · rw [dissipativeEdgeMap_eq_jump_of_mem P α hB, hhit, dissipativeInducedA_def]
  · rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α hB, hhit, dissipativeInducedA_def]
    exact Prod.ext ((mem_edgeSetAB_iff.mp hAB).1.resolve_right fun hc ↦
      hB (hhit ▸ mem_edgeSetB_iff.mpr ⟨hc, (mem_edgeSetAB_iff.mp hAB).2⟩)) rfl

lemma measurable_dissipativeEdgeMap {Sq : Type*} [Countable Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ) :
    Measurable (P.dissipativeEdgeMap α) := by
  classical
  let q : Sq × ℝ → Sq × ℝ :=
    fun p ↦ ((P.origami.σb ^ ⌊p.2 + α⌋.toNat) p.1, Int.fract (p.2 + α))
  have hq : Measurable q := (measurable_nat_apply
    (fun k ↦ (measurable_of_countable ⇑(P.origami.σb ^ k)).comp measurable_fst)
    ((measurable_of_countable Int.toNat).comp
      (Int.measurable_floor.comp (measurable_snd.add_const α)))).prodMk
    (measurable_fract.comp (measurable_snd.add_const α))
  rw [show P.dissipativeEdgeMap α = fun p ↦ (if q p ∈ ({P.barrierSquare} : Set _) ×ˢ P.barrierSet
      then P.jumpTargetSquare else P.origami.σa (q p).1, (q p).2) from by
    ext p <;> simp [q, DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def,
      DissipativeSystem.edgeTarget_def]]
  exact ((Measurable.ite ((measurableSet_singleton P.barrierSquare).prod
    P.barrierFiniteUnion.measurableSet) measurable_const
    ((measurable_of_countable ⇑P.origami.σa).comp measurable_fst)).comp hq).prodMk
    (measurable_snd.comp hq)

lemma flowCoord_flowUnstraighten {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    {q : (Sq × ℝ) × ℝ} (hq : q.1.2 ∈ Ico 0 1)
    (hmem : flowUnstraighten P α q ∈ P.systemDomain) :
    flowCoord P α ⟨flowUnstraighten P α q, hmem⟩ = q := by
  rw [flowCoord_def]; dsimp only; rw [flowUnstraighten_def]; refine Prod.ext ?_ rfl; dsimp only
  rw [origamiBackwardStep_eq_edgeInv,
    show ((P.origami.σb ^ ⌊q.1.2 + α * q.2⌋.toNat) q.1.1, Int.fract (q.1.2 + α * q.2)) =
      origamiEdgeMap ⟨1, P.origami.σb⟩ (α * q.2) q.1 from by
        simp [origamiEdgeMap_def, Equiv.Perm.one_apply],
    origamiEdgeInv_origamiEdgeMap ⟨1, P.origami.σb⟩ _ hq]

private lemma isFiniteIntervalUnion_image_add {S : Set ℝ} (hS : IsFiniteIntervalUnion S) (t : ℝ)
    (hsub : (· + t) '' S ⊆ Ico 0 1) : IsFiniteIntervalUnion ((· + t) '' S) := by
  rcases (isFiniteIntervalUnion_def S).mp hS with ⟨n, I, hI, rfl⟩
  rw [show (· + t) '' ⋃ k, I k = ⋃ k, (· - t) ⁻¹' I k from by
    ext y; simp only [mem_image, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨_, ⟨k, hx⟩, h⟩ ↦ ⟨k, by simpa [← h] using hx⟩,
      fun ⟨k, hy⟩ ↦ ⟨y - t, ⟨k, hy⟩, sub_add_cancel y t⟩⟩]
  exact (isFiniteIntervalUnion_def _).mpr ⟨n, fun k ↦ (· - t) ⁻¹' I k, fun k ↦
    ⟨ordConnected_preimage_sub_const (hI k).1 t,
      fun y hy ↦ hsub ⟨y - t, mem_iUnion.mpr ⟨k, hy⟩, sub_add_cancel y t⟩⟩, rfl⟩

private lemma hasFiniteIntervalUnionFibers_image_dissipativeEdgeMap {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) {S : Set (Sq × ℝ)}
    (hS : HasFiniteIntervalUnionFibers P S) :
    HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α) '' S) := by
  have := Fintype.ofFinite Sq
  classical
  let β := Int.fract α; have hβ0 := Int.fract_nonneg α; have hβ1 := Int.fract_lt_one α
  have him (c : Sq) (k : ℤ) (t : ℝ) {T : Set ℝ} (hT : IsFiniteIntervalUnion T)
      (hfl : ∀ y ∈ T, ⌊y + α⌋ = k ∧ Int.fract (y + α) = y + t) :
      HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α) '' ({c} ×ˢ T)) := by
    have hT' := isFiniteIntervalUnion_image_add hT t fun _ ⟨y, hy, hy'⟩ ↦ by
      subst hy'; dsimp only; rw [← (hfl y hy).2]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let c_b := (P.origami.σb ^ k.toNat) c
    have hmem {c' : Sq} {y' : ℝ} :
        (c', y') ∈ (P.dissipativeEdgeMap α) '' ({c} ×ˢ T) ↔ y' ∈ (· + t) '' T ∧
          c' = if c_b = P.barrierSquare ∧ y' ∈ P.barrierSet
            then P.jumpTargetSquare else P.origami.σa c_b := by
      refine ⟨fun ⟨⟨_, y⟩, ⟨rfl, hy⟩, hq⟩ ↦ ?_, fun ⟨⟨y, hy, hy'⟩, hc'⟩ ↦ ⟨(c, y), ⟨rfl, hy⟩, ?_⟩⟩
      · rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, (hfl y hy).1, (hfl y hy).2,
          DissipativeSystem.edgeTarget_def] at hq
        rcases Prod.ext_iff.mp hq with ⟨hc', hy'⟩; dsimp only at hc' hy'
        exact ⟨⟨y, hy, hy'⟩, hc'.symm.trans (by rw [hy'])⟩
      · dsimp only at hy'; rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def,
          (hfl y hy).1, (hfl y hy).2, DissipativeSystem.edgeTarget_def, hy']
        exact Prod.ext hc'.symm rfl
    by_cases hcb : c_b = P.barrierSquare
    · rw [show (P.dissipativeEdgeMap α) '' ({c} ×ˢ T) =
          ({P.jumpTargetSquare} ×ˢ (((· + t) '' T) ∩ P.barrierSet)) ∪
          ({P.origami.σa c_b} ×ˢ (((· + t) '' T) \ P.barrierSet)) from by
        ext ⟨c', y'⟩; rw [hmem]; simp only [mem_union, mem_prod, mem_singleton_iff, mem_inter_iff,
          Set.mem_sdiff, hcb, true_and]
        by_cases hyB : y' ∈ P.barrierSet <;> simp [hyB, and_comm]]
      exact (HasFiniteIntervalUnionFibers.singleton_prod _ (hT'.inter P.barrierFiniteUnion)).union
        (HasFiniteIntervalUnionFibers.singleton_prod _ (hT'.sdiff P.barrierFiniteUnion))
    · rw [show (P.dissipativeEdgeMap α) '' ({c} ×ˢ T) = {P.origami.σa c_b} ×ˢ ((· + t) '' T) from by
        ext ⟨c', y'⟩; rw [hmem]; simp [hcb, and_comm]]
      exact HasFiniteIntervalUnionFibers.singleton_prod _ hT'
  rw [show (P.dissipativeEdgeMap α) '' S = ⋃ c ∈ (Finset.univ : Finset Sq),
      ((P.dissipativeEdgeMap α) '' ({c} ×ˢ ((Prod.mk c ⁻¹' S) ∩ Ico 0 (1 - β)))) ∪
      ((P.dissipativeEdgeMap α) '' ({c} ×ˢ ((Prod.mk c ⁻¹' S) ∩ Ico (1 - β) 1))) from by
    ext r; simp only [mem_image, mem_iUnion, Finset.mem_univ, exists_true_left, mem_union, mem_prod,
      mem_singleton_iff, mem_inter_iff]
    refine ⟨fun ⟨⟨c, y⟩, hcy, hr⟩ ↦ ?_, fun ⟨c, h⟩ ↦ by
      rcases h with ⟨_, ⟨rfl, hq, _⟩, rfl⟩ | ⟨_, ⟨rfl, hq, _⟩, rfl⟩ <;> exact ⟨_, hq, rfl⟩⟩
    by_cases hyb : y < 1 - β
    exacts [⟨c, Or.inl ⟨(c, y), ⟨rfl, hcy, (hS.subset_Ico hcy).2.1, hyb⟩, hr⟩⟩,
      ⟨c, Or.inr ⟨(c, y), ⟨rfl, hcy, not_lt.mp hyb, (hS.subset_Ico hcy).2.2⟩, hr⟩⟩]]
  refine HasFiniteIntervalUnionFibers.biUnion_finset Finset.univ fun c _ ↦
    (him c ⌊α⌋ β (((hasFiniteIntervalUnionFibers_def P S).mp hS c).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico fun _ h ↦ ⟨h.1, by linarith [h.2, hβ0]⟩))
      fun y hy ↦ by
        have hfl : ⌊y + α⌋ = ⌊α⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith [hy.2.1, Int.floor_le α], by linarith [hy.2.2, Int.floor_add_fract α]⟩
        exact ⟨hfl, by rw [Int.fract, hfl]; linarith [Int.floor_add_fract α]⟩).union
      (him c (⌊α⌋ + 1) (β - 1) (((hasFiniteIntervalUnionFibers_def P S).mp hS c).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico fun _ h ↦ ⟨by linarith [h.1, hβ1], h.2⟩))
      fun y hy ↦ by
        have hfl : ⌊y + α⌋ = ⌊α⌋ + 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hy.2.1, Int.floor_add_fract α],
           by push_cast; linarith [hy.2.2, Int.floor_add_fract α, hβ1]⟩
        exact ⟨hfl, by rw [Int.fract, hfl]; push_cast; linarith [Int.floor_add_fract α]⟩)

private lemma hasFiniteIntervalUnionFibers_iterate_image {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) {S : Set (Sq × ℝ)}
    (hS : HasFiniteIntervalUnionFibers P S) :
    ∀ k : ℕ, HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α)^[k] '' S)
  | 0 => by simpa using hS
  | k + 1 => by
    rw [Function.iterate_succ', Set.image_comp]
    exact hasFiniteIntervalUnionFibers_image_dissipativeEdgeMap P α
      (hasFiniteIntervalUnionFibers_iterate_image P α hS k)

lemma measurePreserving_dissipativeFlowDom_backwardPreimage {Sq : Type*} [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq)
    {α t : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) {T : Set (Sq × ℝ)}
    (hTm : MeasurableSet T) (hT : T ⊆ univ ×ˢ Ico 0 1)
    (hmp_T : MeasurePreserving (P.dissipativeEdgeMap α)
      ((Measure.count.prod volume).restrict T) ((Measure.count.prod volume).restrict T)) :
    MeasurePreserving (P.dissipativeFlowDom α t ht)
      (P.phaseMeasure.restrict { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T })
      (P.phaseMeasure.restrict
        { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T }) := by
  let h := t / √(1 + α ^ 2); let μI := volume.restrict (Ico (0 : ℝ) 1)
  let μE : Measure (Sq × ℝ) := Measure.count.prod μI
  let νS : Measure ((Sq × ℝ) × ℝ) := (μE.restrict T).prod μI
  have hm_T := measurable_dissipativeFlowDom P hα0.le ht; have hm_fc := measurable_flowCoord P α
  have hfc_map : Measure.map (flowCoord P α) (P.phaseMeasure.restrict
      { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T }) = νS := by
    rw [show { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T } =
      flowCoord P α ⁻¹' (T ×ˢ univ) from by ext p; simp [flowCoord_def]]
    refine Measure.ext fun A hAm ↦ ?_
    rw [Measure.map_apply hm_fc hAm, Measure.restrict_apply (hAm.preimage hm_fc), ← preimage_inter,
      (measurePreserving_flowCoord P hα0.le).measure_preimage
        (hAm.inter (hTm.prod MeasurableSet.univ)).nullMeasurableSet,
      show νS = (μE.prod μI).restrict (T ×ˢ univ) from by
        dsimp only [νS]; rw [← Measure.restrict_univ (μ := μI), Measure.prod_restrict,
          Measure.restrict_univ], Measure.restrict_apply hAm]
  let S_flow : (Sq × ℝ) × ℝ → (Sq × ℝ) × ℝ :=
    fun qx ↦ ((P.dissipativeEdgeMap α)^[⌊qx.2 + h⌋.toNat] qx.1, Int.fract (qx.2 + h))
  have hm_S : Measurable S_flow := (measurable_nat_apply
    (fun k ↦ ((measurable_dissipativeEdgeMap P α).iterate k).comp measurable_fst)
    ((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp
      (measurable_snd.add_const h)))).prodMk (measurable_fract.comp (measurable_snd.add_const h))
  have hmp_edge : MeasurePreserving (P.dissipativeEdgeMap α) (μE.restrict T) (μE.restrict T) := by
    rwa [show μE.restrict T = (Measure.count.prod volume).restrict T from Measure.ext fun E hEm ↦ by
      rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm]
      exact (count_prod_eq_restrict_Ico (hEm.inter hTm) (inter_subset_right.trans hT)).symm]
  have hmp_S : MeasurePreserving S_flow νS νS := ⟨hm_S, Measure.ext fun A hAm ↦ by
    have hswap {B} (hBm : MeasurableSet B) :
        νS B = ∫⁻ y, (μE.restrict T) { q | (q, y) ∈ B } ∂μI := by
      dsimp only [νS]; rw [← Measure.prod_swap, Measure.map_apply measurable_swap hBm,
        Measure.prod_apply (hBm.preimage measurable_swap)]; rfl
    rw [Measure.map_apply hm_S hAm, hswap (hm_S hAm), hswap hAm]
    calc ∫⁻ x, (μE.restrict T) { q | S_flow (q, x) ∈ A } ∂μI
        = ∫⁻ x, (μE.restrict T) { q | (q, Int.fract (x + h)) ∈ A } ∂μI :=
          lintegral_congr fun x ↦ (hmp_edge.iterate ⌊x + h⌋.toNat).measure_preimage
            (((measurable_id.prodMk measurable_const :
                Measurable fun q : Sq × ℝ ↦ (q, Int.fract (x + h)))
              hAm).nullMeasurableSet)
      _ = ∫⁻ y, (μE.restrict T) { q | (q, y) ∈ A } ∂μI := (measurePreserving_fract_add h
          ).lintegral_comp (measurable_measure_prodMk_left (hAm.preimage measurable_swap))⟩
  refine ⟨hm_T, Measure.ext fun U hUm ↦ ?_⟩
  let W : Set ((Sq × ℝ) × ℝ) := flowUnstraighten P α ⁻¹' (Subtype.val '' U)
  have hWm : MeasurableSet W := ((MeasurableEmbedding.subtype_coe (P.systemDomain_def ▸
    MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))).measurableSet_image.mpr
      hUm).preimage (measurable_flowUnstraighten P α)
  have hpre_U : U = flowCoord P α ⁻¹' W := by
    ext p; simp [W, Subtype.val_injective.eq_iff, flowUnstraighten_flowCoord]
  have hpre_TU : P.dissipativeFlowDom α t ht ⁻¹' U = flowCoord P α ⁻¹' (S_flow ⁻¹' W) := by
    ext p
    have hp_val : (P.dissipativeFlowDom α t ht p).1 =
        flowUnstraighten P α (S_flow (flowCoord P α p)) := by
      rw [← flowUnstraighten_flowCoord P α (P.dissipativeFlowDom α t ht p),
        flowCoord_dissipativeFlowDom P hα0.le ht p]; dsimp only [S_flow, h]; rw [flowCoord_def]
    simp only [mem_preimage, W, Set.mem_image]
    exact ⟨fun hU ↦ ⟨_, hU, hp_val⟩, fun ⟨_, hxU, e⟩ ↦ (Subtype.ext (hp_val.trans e.symm)) ▸ hxU⟩
  rw [Measure.map_apply hm_T hUm, hpre_TU, ← Measure.map_apply hm_fc (hm_S hWm), hfc_map,
    hmp_S.measure_preimage hWm.nullMeasurableSet, ← hfc_map, Measure.map_apply hm_fc hWm, ← hpre_U]

private lemma yCoord_mono {Sq : Type*} {S₁ S₂ : Set (Sq × ℝ)} (h : S₁ ⊆ S₂) :
    yCoord S₁ ⊆ yCoord S₂ := fun _ hy ↦
  let ⟨c, hc⟩ := mem_yCoord_iff.mp hy; mem_yCoord_iff.mpr ⟨c, h hc⟩

lemma count_prod_sdiff_goodY_eq_zero {Sq : Type*} [MeasurableSpace Sq] (_P : DissipativeSystem Sq)
    {S : Set (Sq × ℝ)} (hS : S ⊆ univ ×ˢ Ico 0 1)
    {GoodY : Set ℝ} (hGfull : volume (Ico 0 1 \ GoodY) = 0) :
    (Measure.count.prod volume) (S \ (S ∩ (univ ×ˢ GoodY))) = 0 := by
  refine measure_mono_null (fun _ hr ↦ ⟨trivial, (hS hr.1).2, fun h ↦ hr.2 ⟨hr.1, trivial, h⟩⟩)
    (t := (univ : Set Sq) ×ˢ (Ico 0 1 \ GoodY)) ?_
  rw [Measure.prod_prod, hGfull, mul_zero]

lemma count_prod_inter_goodY_eq {Sq : Type*} [MeasurableSpace Sq] (P : DissipativeSystem Sq)
    {S : Set (Sq × ℝ)} (hS : S ⊆ univ ×ˢ Ico 0 1)
    {GoodY : Set ℝ} (hGm : MeasurableSet GoodY) (hGfull : volume (Ico 0 1 \ GoodY) = 0) :
    (Measure.count.prod volume) (S ∩ (univ ×ˢ GoodY)) = (Measure.count.prod volume) S := by
  have hdiff : (Measure.count.prod volume) (S \ (univ ×ˢ GoodY)) = 0 := by
    rw [show S \ (univ ×ˢ GoodY) = S \ (S ∩ (univ ×ˢ GoodY)) from by ext; simp]
    exact count_prod_sdiff_goodY_eq_zero P hS hGfull
  have hsplit := measure_inter_add_sdiff (μ := Measure.count.prod volume) S
    (MeasurableSet.univ.prod hGm)
  rwa [hdiff, add_zero] at hsplit

end LocalHelpers

section LiftPsiAndPhi

/-- Multiplicity `1`: `Prod.snd` is injective on `S ⊆ Sq × ℝ`. -/
def IsMultOne {Sq : Type*} (S : Set (Sq × ℝ)) : Prop := Set.InjOn Prod.snd S

lemma isMultOne_def {Sq : Type*} (S : Set (Sq × ℝ)) : IsMultOne S ↔ Set.InjOn Prod.snd S := by rfl

lemma IsMultOne.mono {Sq : Type*} {S₁ S₂ : Set (Sq × ℝ)} (h : S₁ ⊆ S₂) (h₂ : IsMultOne S₂) :
    IsMultOne S₁ := (isMultOne_def S₂).mp h₂ |>.mono h

lemma IsMultOne.eq_of_snd_eq {Sq : Type*} {S : Set (Sq × ℝ)} (hS : IsMultOne S)
    {p₁ p₂ : Sq × ℝ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hsnd : p₁.2 = p₂.2) : p₁ = p₂ :=
  (isMultOne_def S).mp hS hp₁ hp₂ hsnd

lemma isMultOne_singleton_prod {Sq : Type*} (c : Sq) (B : Set ℝ) : IsMultOne ({c} ×ˢ B) :=
  (isMultOne_def _).mpr fun _ hp₁ _ hp₂ h ↦ Prod.ext (hp₁.1.trans hp₂.1.symm) h

/-- Lifted skyscraper `Ψ(S)` (`eq6.8`): forward iterates `f_α^k(p)` (`1 ≤ k ≤ n_{y(S)}(p.2)`)
for `p ∈ S`. -/
noncomputable def liftPsi {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (S : Set (Sq × ℝ)) : Set (Sq × ℝ) :=
  { r | ∃ p ∈ S, ∃ k : ℕ, 1 ≤ k ∧
    k ≤ firstReturnTime (circleRot α) (yCoord S) p.2 ∧ r = (P.dissipativeEdgeMap α)^[k] p }

lemma liftPsi_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (S : Set (Sq × ℝ)) :
    liftPsi P α S = { r | ∃ p ∈ S, ∃ k : ℕ, 1 ≤ k ∧
      k ≤ firstReturnTime (circleRot α) (yCoord S) p.2 ∧
      r = (P.dissipativeEdgeMap α)^[k] p } := by rfl

@[simp]
lemma mem_liftPsi_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {S : Set (Sq × ℝ)}
    {r : Sq × ℝ} : r ∈ liftPsi P α S ↔ ∃ p ∈ S, ∃ k : ℕ, 1 ≤ k ∧
      k ≤ firstReturnTime (circleRot α) (yCoord S) p.2 ∧
      r = (P.dissipativeEdgeMap α)^[k] p := by rw [liftPsi_def]; rfl

/-- First-return lift `φ(S)` collecting points `f_α^{n_{y(S)}(p.2)}(p)` for `p ∈ S`. -/
noncomputable def liftPhi {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (S : Set (Sq × ℝ)) : Set (Sq × ℝ) :=
  { r | ∃ p ∈ S, 1 ≤ firstReturnTime (circleRot α) (yCoord S) p.2 ∧
    r = (P.dissipativeEdgeMap α)^[firstReturnTime (circleRot α) (yCoord S) p.2] p }

lemma liftPhi_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (S : Set (Sq × ℝ)) :
    liftPhi P α S = { r | ∃ p ∈ S, 1 ≤ firstReturnTime (circleRot α) (yCoord S) p.2 ∧
      r = (P.dissipativeEdgeMap α)^[firstReturnTime (circleRot α) (yCoord S) p.2] p } := by rfl

@[simp]
lemma mem_liftPhi_iff {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {S : Set (Sq × ℝ)}
    {r : Sq × ℝ} : r ∈ liftPhi P α S ↔
      ∃ p ∈ S, 1 ≤ firstReturnTime (circleRot α) (yCoord S) p.2 ∧
        r = (P.dissipativeEdgeMap α)^[firstReturnTime (circleRot α) (yCoord S) p.2] p := by
  rw [liftPhi_def]; rfl

lemma liftPhi_subset_liftPsi {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (S : Set (Sq × ℝ)) : liftPhi P α S ⊆ liftPsi P α S := fun _ hr ↦
  let ⟨p, hp, hn, heq⟩ := mem_liftPhi_iff.mp hr; mem_liftPsi_iff.mpr ⟨p, hp, _, hn, le_rfl, heq⟩

lemma liftPsi_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (S : Set (Sq × ℝ)) :
    liftPsi P α S ⊆ univ ×ˢ Ico 0 1 := fun _ hr ↦ by
  obtain ⟨p, _, k, hk1, _, rfl⟩ := mem_liftPsi_iff.mp hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Function.iterate_succ_apply']
  exact ⟨trivial, dissipativeEdgeMap_snd P α _ ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

lemma liftPhi_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (S : Set (Sq × ℝ)) :
    liftPhi P α S ⊆ univ ×ˢ Ico 0 1 :=
  (liftPhi_subset_liftPsi P α S).trans (liftPsi_subset_Ico P α S)

lemma not_mem_of_lt_firstReturnTime {X : Type*} {T : X → X} {S : Set X} {x : X} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < firstReturnTime T S x) : T^[k] x ∉ S :=
  fun hmem ↦ hk.not_ge (Nat.sInf_le ⟨hk1, hmem⟩)

private lemma firstReturnTime_nonempty_of_pos {X : Type*} {T : X → X} {S : Set X} {x : X}
    (h1 : 1 ≤ firstReturnTime T S x) : { m : ℕ | 1 ≤ m ∧ T^[m] x ∈ S }.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : firstReturnTime T S x = 0 := by rw [firstReturnTime_def, hemp, Nat.sInf_empty]
  omega

lemma yCoord_liftPhi_subset {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (S : Set (Sq × ℝ)) : yCoord (liftPhi P α S) ⊆ yCoord S := fun _ hy ↦ by
  obtain ⟨_, hc⟩ := mem_yCoord_iff.mp hy; obtain ⟨p, _, hn, heq⟩ := mem_liftPhi_iff.mp hc
  have h1 := congrArg Prod.snd heq; dsimp only at h1; rw [dissipativeEdgeMap_iterate_snd_eq] at h1
  exact h1 ▸ (Nat.sInf_mem (firstReturnTime_nonempty_of_pos hn)).2

lemma yCoord_subset_Ico_of_subset {Sq : Type*} {S : Set (Sq × ℝ)} (hS : S ⊆ univ ×ˢ Ico 0 1) :
    yCoord S ⊆ Ico 0 1 := fun _ hy ↦ let ⟨_, hp⟩ := mem_yCoord_iff.mp hy; (hS hp).2

lemma yCoord_isFiniteIntervalUnion {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {S : Set (Sq × ℝ)} (hS : HasFiniteIntervalUnionFibers P S) :
    IsFiniteIntervalUnion (yCoord S) := by
  have := Fintype.ofFinite Sq
  classical
  rw [show yCoord S = ⋃ c ∈ (Finset.univ : Finset Sq), Prod.mk c ⁻¹' S from
    by ext y; simp [mem_yCoord_iff]]
  exact IsFiniteIntervalUnion.biUnion_finset Finset.univ fun c _ ↦
    (hasFiniteIntervalUnionFibers_def P S).mp hS c

lemma count_prod_eq_volume_yCoord_of_isMultOne {Sq : Type*} [Countable Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (_P : DissipativeSystem Sq) {T : Set (Sq × ℝ)}
    (hTm : MeasurableSet T) (hmult : IsMultOne T) :
    (Measure.count.prod volume) T = volume (yCoord T) := by
  classical
  have hdisj : Pairwise (fun c₁ c₂ : Sq ↦
      Disjoint (Prod.mk c₁ ⁻¹' T) (Prod.mk c₂ ⁻¹' T)) := fun c₁ c₂ hne ↦
    disjoint_left.mpr fun _ h₁ h₂ ↦ hne (congrArg Prod.fst (hmult.eq_of_snd_eq h₁ h₂ rfl))
  rw [Measure.prod_apply hTm, lintegral_count,
    ← measure_iUnion hdisj fun c ↦ measurable_prodMk_left hTm,
    show (⋃ c : Sq, Prod.mk c ⁻¹' T) = yCoord T from by ext y; simp [mem_yCoord_iff]]

lemma liftPsi_rep_unique {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} {S : Set (Sq × ℝ)}
    (hS : S ⊆ univ ×ˢ Ico 0 1) (hmult : IsMultOne S) {p₁ p₂ : Sq × ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁_le : k₁ ≤ firstReturnTime (circleRot α) (yCoord S) p₁.2) (hk₂ : 1 ≤ k₂)
    (hk₂_le : k₂ ≤ firstReturnTime (circleRot α) (yCoord S) p₂.2)
    (heq : ((P.dissipativeEdgeMap α)^[k₁] p₁).2 = ((P.dissipativeEdgeMap α)^[k₂] p₂).2) :
    k₁ = k₂ ∧ p₁ = p₂ := by
  have heq_rot : (circleRot α)^[k₁] p₁.2 = (circleRot α)^[k₂] p₂.2 := by
    rwa [dissipativeEdgeMap_iterate_snd_eq, dissipativeEdgeMap_iterate_snd_eq] at heq
  have hlt_abs {a b : Sq × ℝ} (ha : a ∈ S) (hbI : b.2 ∈ Ico 0 1) {m n : ℕ}
      (hm : 1 ≤ m) (hlt : m < n) (hn : n ≤ firstReturnTime (circleRot α) (yCoord S) b.2)
      (hrot : (circleRot α)^[m] a.2 = (circleRot α)^[n] b.2) : False := by
    have h := congrArg ((circleRotInv α)^[m]) hrot
    rw [circleRotInv_iterate_circleRot_iterate α m (hS ha).2,
      show n = m + (n - m) from (Nat.add_sub_cancel' hlt.le).symm, Function.iterate_add_apply,
      circleRotInv_iterate_circleRot_iterate α m (circleRot_iterate_mem_Ico α _ hbI)] at h
    exact not_mem_of_lt_firstReturnTime (by omega) (by omega)
      (h.symm ▸ mem_yCoord_iff.mpr ⟨a.1, ha⟩)
  have hk_eq : k₁ = k₂ := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ hlt_abs hp₁ (hS hp₂).2 hk₁ h hk₂_le heq_rot)
    (fun h ↦ hlt_abs hp₂ (hS hp₁).2 hk₂ h hk₁_le heq_rot.symm)
  subst hk_eq
  exact ⟨rfl, hmult.eq_of_snd_eq hp₁ hp₂
    (circleRot_iterate_injOn_Ico α k₁ (hS hp₁).2 (hS hp₂).2 heq_rot)⟩

lemma IsMultOne.liftPsi {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) {S : Set (Sq × ℝ)}
    (hS : S ⊆ univ ×ˢ Ico 0 1) (hmult : IsMultOne S) : IsMultOne (liftPsi P α S) :=
  (isMultOne_def _).mpr fun _ hr₁ _ hr₂ hsnd ↦ by
    obtain ⟨p₁, hp₁, k₁, hk₁1, hk₁n, rfl⟩ := mem_liftPsi_iff.mp hr₁
    obtain ⟨p₂, hp₂, k₂, hk₂1, hk₂n, rfl⟩ := mem_liftPsi_iff.mp hr₂
    obtain ⟨rfl, rfl⟩ := liftPsi_rep_unique P hS hmult hp₁ hp₂ hk₁1 hk₁n hk₂1 hk₂n hsnd; rfl

lemma IsMultOne.liftPhi {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) {S : Set (Sq × ℝ)}
    (hS : S ⊆ univ ×ˢ Ico 0 1) (hmult : IsMultOne S) : IsMultOne (liftPhi P α S) :=
  (hmult.liftPsi P α hS).mono (liftPhi_subset_liftPsi P α S)

theorem liftPsi_eq_iUnion_Icc {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} {S : Set (Sq × ℝ)}
    (hS : S ⊆ univ ×ˢ Ico 0 1) {N_star : ℕ}
    (hfwd : ∀ x ∈ Ico (0 : ℝ) 1, 1 ≤ firstReturnTime (circleRot α) (yCoord S) x ∧
      firstReturnTime (circleRot α) (yCoord S) x ≤ N_star ∧
      (circleRot α)^[firstReturnTime (circleRot α) (yCoord S) x] x ∈ yCoord S) :
    liftPsi P α S =
      ⋃ n ∈ Finset.Icc 1 N_star, ⋃ k ∈ Finset.Icc 1 n,
        (P.dissipativeEdgeMap α)^[k] ''
          { p ∈ S | firstReturnTime (circleRot α) (yCoord S) p.2 = n } := by
  ext r; simp only [mem_liftPsi_iff, mem_iUnion, Finset.mem_Icc, mem_image, mem_sep_iff]
  exact ⟨fun ⟨p, hpS, k, hk1, hkn, hr⟩ ↦ let hn := hfwd p.2 (hS hpS).2
      ⟨_, ⟨hn.1, hn.2.1⟩, k, ⟨hk1, hkn⟩, p, ⟨hpS, rfl⟩, hr.symm⟩,
    fun ⟨_, _, k, ⟨hk1, hkn⟩, p, ⟨hpS, hn⟩, hr⟩ ↦ ⟨p, hpS, k, hk1, hn ▸ hkn, hr.symm⟩⟩

theorem liftPhi_eq_iUnion {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} {S : Set (Sq × ℝ)}
    (hS : S ⊆ univ ×ˢ Ico 0 1) {N_star : ℕ}
    (hfwd : ∀ x ∈ Ico (0 : ℝ) 1, 1 ≤ firstReturnTime (circleRot α) (yCoord S) x ∧
      firstReturnTime (circleRot α) (yCoord S) x ≤ N_star ∧
      (circleRot α)^[firstReturnTime (circleRot α) (yCoord S) x] x ∈ yCoord S) :
    liftPhi P α S =
      ⋃ n ∈ Finset.Icc 1 N_star,
        (P.dissipativeEdgeMap α)^[n] ''
          { p ∈ S | firstReturnTime (circleRot α) (yCoord S) p.2 = n } := by
  ext r; simp only [mem_liftPhi_iff, mem_iUnion, Finset.mem_Icc, mem_image, mem_sep_iff]
  exact ⟨fun ⟨p, hpS, _, hr⟩ ↦ let hn := hfwd p.2 (hS hpS).2
      ⟨_, ⟨hn.1, hn.2.1⟩, p, ⟨hpS, rfl⟩, hr.symm⟩,
    fun ⟨_, ⟨hn1, _⟩, p, ⟨hpS, hn⟩, hr⟩ ↦ ⟨p, hpS, hn.symm ▸ hn1, by rw [hn, hr]⟩⟩

private lemma hasFiniteIntervalUnionFibers_level_iter {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) {S : Set (Sq × ℝ)}
    (hfib : HasFiniteIntervalUnionFibers P S) (hy_fu : IsFiniteIntervalUnion (yCoord S))
    {n k : ℕ} (hn1 : 1 ≤ n) :
    HasFiniteIntervalUnionFibers P ((P.dissipativeEdgeMap α)^[k] ''
      { p ∈ S | firstReturnTime (circleRot α) (yCoord S) p.2 = n }) := by
  rw [show { p ∈ S | firstReturnTime (circleRot α) (yCoord S) p.2 = n } =
      S ∩ (univ ×ˢ returnLevelSet (circleRot α) (yCoord S) n) from by
    ext p; simp only [mem_sep_iff, mem_inter_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun ⟨hpS, hfr⟩ ↦ ⟨hpS, hfr ▸ mem_returnLevelSet_firstReturnTime
        (mem_yCoord_iff.mpr ⟨p.1, hpS⟩) (firstReturnTime_nonempty_of_pos (hfr.symm ▸ hn1))⟩,
      fun ⟨hpS, hret⟩ ↦ ⟨hpS, firstReturnTime_eq_of_mem_returnLevelSet hret⟩⟩]
  refine hasFiniteIntervalUnionFibers_iterate_image P α ((hasFiniteIntervalUnionFibers_def P _).mpr
    fun c ↦ ?_) k
  rw [show Prod.mk c ⁻¹' (S ∩ (univ ×ˢ returnLevelSet (circleRot α) (yCoord S) n)) =
      (Prod.mk c ⁻¹' S) ∩ returnLevelSet (circleRot α) (yCoord S) n from by ext y; simp]
  exact ((hasFiniteIntervalUnionFibers_def P S).mp hfib c).inter
    (returnLevelSet_circleRot_isFiniteIntervalUnion hy_fu n)

lemma hasFiniteIntervalUnionFibers_liftPsi {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) {S : Set (Sq × ℝ)}
    (hfib : HasFiniteIntervalUnionFibers P S) (hne : (interior (yCoord S)).Nonempty) :
    HasFiniteIntervalUnionFibers P (liftPsi P α S) := by
  have hy_fu := yCoord_isFiniteIntervalUnion P hfib
  obtain ⟨N, _, hfwd, _⟩ :=
    circleRot_uniform_hitting_of_interior_nonempty hα0 hα hy_fu.subset_Ico hne
  rw [liftPsi_eq_iUnion_Icc P hfib.subset_Ico hfwd]
  exact HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Icc 1 N) fun n hn ↦
    HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Icc 1 n) fun _ _ ↦
      hasFiniteIntervalUnionFibers_level_iter P α hfib hy_fu (Finset.mem_Icc.mp hn).1

lemma hasFiniteIntervalUnionFibers_liftPhi {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) {S : Set (Sq × ℝ)}
    (hfib : HasFiniteIntervalUnionFibers P S) (hne : (interior (yCoord S)).Nonempty) :
    HasFiniteIntervalUnionFibers P (liftPhi P α S) := by
  have hy_fu := yCoord_isFiniteIntervalUnion P hfib
  obtain ⟨N, _, hfwd, _⟩ :=
    circleRot_uniform_hitting_of_interior_nonempty hα0 hα hy_fu.subset_Ico hne
  rw [liftPhi_eq_iUnion P hfib.subset_Ico hfwd]
  exact HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Icc 1 N) fun n hn ↦
    hasFiniteIntervalUnionFibers_level_iter P α hfib hy_fu (Finset.mem_Icc.mp hn).1

lemma yCoord_liftPsi_eq_Ico {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ)} (hfib : HasFiniteIntervalUnionFibers P S)
    (hne : (interior (yCoord S)).Nonempty) : yCoord (liftPsi P α S) = Ico 0 1 := by
  have hy_sub := yCoord_subset_Ico_of_subset hfib.subset_Ico
  obtain ⟨_, _, hfwd, hbij⟩ := circleRot_uniform_hitting_of_interior_nonempty hα0 hα hy_sub hne
  obtain ⟨hcov, _⟩ := circleRot_eq6_7_exact hy_sub hfwd hbij.surjOn
  refine Subset.antisymm (yCoord_subset_Ico_of_subset (liftPsi_subset_Ico P α S)) fun y hy ↦ ?_
  rw [← hcov] at hy; simp only [mem_iUnion, Finset.mem_Icc, mem_image, mem_sep_iff] at hy
  obtain ⟨_, _, k, ⟨hk1, hkn⟩, x, ⟨hxS, hfr⟩, rfl⟩ := hy; obtain ⟨c, hcS⟩ := mem_yCoord_iff.mp hxS
  have hmem := mem_yCoord_iff.mpr
    ⟨_, (mem_liftPsi_iff (P := P)).mpr ⟨(c, x), hcS, k, hk1, hfr ▸ hkn, rfl⟩⟩
  rwa [dissipativeEdgeMap_iterate_snd_eq] at hmem

lemma yCoord_liftPhi_eq {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ)} (hfib : HasFiniteIntervalUnionFibers P S)
    (hne : (interior (yCoord S)).Nonempty) : yCoord (liftPhi P α S) = yCoord S := by
  have hy_sub := yCoord_subset_Ico_of_subset hfib.subset_Ico
  obtain ⟨_, _, hfwd, hbij⟩ := circleRot_uniform_hitting_of_interior_nonempty hα0 hα hy_sub hne
  refine Subset.antisymm (yCoord_liftPhi_subset P α S) fun y hy ↦ ?_
  obtain ⟨x, hxS, hxy⟩ := hbij.surjOn hy; obtain ⟨c, hcS⟩ := mem_yCoord_iff.mp hxS
  have hmem := mem_yCoord_iff.mpr
    ⟨_, (mem_liftPhi_iff (P := P)).mpr ⟨(c, x), hcS, (hfwd x (hy_sub hxS)).1, rfl⟩⟩
  rwa [dissipativeEdgeMap_iterate_snd_eq, ← inducedMap_def, hxy] at hmem

lemma count_prod_liftPsi_eq_one {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ)} (hmult : IsMultOne S)
    (hfib : HasFiniteIntervalUnionFibers P S) (hne : (interior (yCoord S)).Nonempty) :
    (Measure.count.prod volume) (liftPsi P α S) = 1 := by
  rw [count_prod_eq_volume_yCoord_of_isMultOne P
      (hasFiniteIntervalUnionFibers_liftPsi P hα0 hα hfib hne).measurableSet
      (hmult.liftPsi P α hfib.subset_Ico),
    yCoord_liftPsi_eq_Ico P hα0 hα hfib hne, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

end LiftPsiAndPhi

section CompSeqAndInjectivity

/-- Iterative component-building sequence `I₀, I₁, I₂, ...` (`eq6.9`):
`I₀ ↦ I₀`, `I_{j+1} = φ(I_j) \ I₀`. -/
noncomputable def compSeq {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (I₀ : Set (Sq × ℝ)) : ℕ → Set (Sq × ℝ)
  | 0 => I₀
  | j + 1 => liftPhi P α (compSeq P α I₀ j) \ I₀

@[simp]
lemma compSeq_zero {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I₀ : Set (Sq × ℝ)) :
    compSeq P α I₀ 0 = I₀ := by rfl

@[simp]
lemma compSeq_succ {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I₀ : Set (Sq × ℝ)) (j : ℕ) :
    compSeq P α I₀ (j + 1) = liftPhi P α (compSeq P α I₀ j) \ I₀ := by rfl

lemma compSeq_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) {I₀ : Set (Sq × ℝ)}
    (hI₀ : I₀ ⊆ univ ×ˢ Ico 0 1) : ∀ j : ℕ, compSeq P α I₀ j ⊆ univ ×ˢ Ico 0 1 := fun
  | 0 => compSeq_zero P α I₀ ▸ hI₀
  | _ + 1 => compSeq_succ P α I₀ _ ▸ sdiff_subset.trans (liftPhi_subset_Ico P α _)

lemma yCoord_compSeq_succ_subset {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (I₀ : Set (Sq × ℝ)) (j : ℕ) :
    yCoord (compSeq P α I₀ (j + 1)) ⊆ yCoord (compSeq P α I₀ j) :=
  (yCoord_mono (compSeq_succ P α I₀ j ▸ sdiff_subset)).trans (yCoord_liftPhi_subset P α _)

lemma yCoord_compSeq_antitone {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (I₀ : Set (Sq × ℝ)) :
    Antitone fun j ↦ yCoord (compSeq P α I₀ j) :=
  antitone_nat_of_succ_le (yCoord_compSeq_succ_subset P α I₀)

lemma IsMultOne.compSeq {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) {I₀ : Set (Sq × ℝ)}
    (hI₀ : I₀ ⊆ univ ×ˢ Ico 0 1) (hmult : IsMultOne I₀) :
    ∀ j : ℕ, IsMultOne (compSeq P α I₀ j) := fun
  | 0 => compSeq_zero P α I₀ ▸ hmult
  | j + 1 => compSeq_succ P α I₀ j ▸ ((IsMultOne.compSeq P α hI₀ hmult j).liftPhi P α
      (compSeq_subset_Ico P α hI₀ j)).mono sdiff_subset

lemma hasFiniteIntervalUnionFibers_compSeq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) {I₀ : Set (Sq × ℝ)}
    (hI₀ : HasFiniteIntervalUnionFibers P I₀) :
    ∀ n : ℕ, (∀ j < n, 0 < volume (yCoord (compSeq P α I₀ j))) →
      HasFiniteIntervalUnionFibers P (compSeq P α I₀ n)
  | 0, _ => compSeq_zero P α I₀ ▸ hI₀
  | j + 1, hpos => by
    have hfib := hasFiniteIntervalUnionFibers_compSeq P hα0 hα hI₀ j fun k hk ↦
      hpos k (Nat.lt_succ_of_lt hk)
    exact compSeq_succ P α I₀ j ▸ (hasFiniteIntervalUnionFibers_liftPhi P hα0 hα hfib
      ((yCoord_isFiniteIntervalUnion P hfib).volume_pos_iff_interior_nonempty.mp
        (hpos j (Nat.lt_succ_self j)))).sdiff hI₀

/-- Collision locus `Y_coll := y(T*(A_∞) ∩ A) ∩ y(T*(A_∞) ∩ B)` (`eq5.15`), where
`P.dissipativeEdgeMap α` can lose `2`-to-`1` injectivity on `infSkyscraper P α`. -/
noncomputable def collYSet {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : Set ℝ :=
  yCoord (infIm P α ∩ edgeSetA P) ∩ yCoord (infIm P α ∩ edgeSetB P)

lemma collYSet_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    collYSet P α = yCoord (infIm P α ∩ edgeSetA P) ∩ yCoord (infIm P α ∩ edgeSetB P) := by rfl

lemma volume_collYSet_eq_zero {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    volume (collYSet P α) = 0 :=
  collYSet_def P α ▸ infIm_yCoord_inter_eq_zero P hα0 hα hne

lemma dissipativeEdgeMap_injOn_of_not_mem_coll {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) {r₁ r₂ : Sq × ℝ} (hr₁ : r₁ ∈ infSkyscraper P α)
    (hr₂ : r₂ ∈ infSkyscraper P α) (hnot : (P.dissipativeEdgeMap α r₁).2 ∉ collYSet P α)
    (heq : P.dissipativeEdgeMap α r₁ = P.dissipativeEdgeMap α r₂) : r₁ = r₂ := by
  have hr₁I := (infSkyscraper_subset_Ico P α hr₁).2
  have hr₂I := (infSkyscraper_subset_Ico P α hr₂).2
  rw [infSkyscraper_def, mem_iUnion] at hr₁ hr₂
  obtain ⟨⟨N₁, ⟨k₁, _⟩⟩, q₁, ⟨hq₁, hret₁⟩, rfl⟩ := hr₁
  obtain ⟨⟨N₂, ⟨k₂, _⟩⟩, q₂, ⟨hq₂, hret₂⟩, rfl⟩ := hr₂
  dsimp only at *
  have hstep_notB {q} {N k : ℕ}
      (hret : q ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (N + 1))
      (hk : k < N) :
      origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[k] q) ∉ edgeSetAB P :=
    Function.iterate_succ_apply' (origamiEdgeMap P.origami α) k q ▸
      (mem_returnLevelSet_iff.mp hret).2.2.2 (k + 1) (Nat.succ_pos k) (by omega)
  have himp {qa qb : Sq × ℝ} {Na Nb kb : ℕ} (hqa : qa ∈ infEdgeA P α)
      (hreta : qa ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (Na + 1))
      (hretb : qb ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (Nb + 1))
      (hkb : kb < Nb) (heq' : P.dissipativeEdgeMap α ((origamiEdgeMap P.origami α)^[Na] qa) =
        P.dissipativeEdgeMap α ((origamiEdgeMap P.origami α)^[kb] qb)) : False := by
    have hnb := hstep_notB hretb hkb
    rw [dissipativeEdgeMap_last_eq P hα0 hα hne hqa hreta,
      dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α
        (fun h ↦ hnb (edgeSetB_subset_edgeSetAB P h))] at heq'
    exact hnb (heq' ▸ dissipativeInducedA_def P α qa ▸ edgeSetA_subset_edgeSetAB P
      (mem_edgeSetA_iff.mpr ⟨rfl, (mem_edgeSetAB_iff.mp ((bijOn_inducedAB P hα0 hα hne).mapsTo
        ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hqa))).2⟩))
  by_cases hlt₁ : k₁ < N₁ <;> by_cases hlt₂ : k₂ < N₂
  · rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α
        (fun h ↦ hstep_notB hret₁ hlt₁ (edgeSetB_subset_edgeSetAB P h)),
      dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α
        (fun h ↦ hstep_notB hret₂ hlt₂ (edgeSetB_subset_edgeSetAB P h))] at heq
    have hinv := congrArg (origamiEdgeInv P.origami α) heq
    rwa [origamiEdgeInv_origamiEdgeMap P.origami α hr₁I,
      origamiEdgeInv_origamiEdgeMap P.origami α hr₂I] at hinv
  · exact (himp hq₂ hret₂ hret₁ hlt₁ (by rw [show k₂ = N₂ by omega] at heq; exact heq.symm)).elim
  · exact (himp hq₁ hret₁ hret₂ hlt₂ (by rw [show k₁ = N₁ by omega] at heq; exact heq)).elim
  · obtain rfl : k₁ = N₁ := by omega
    obtain rfl : k₂ = N₂ := by omega
    rw [dissipativeEdgeMap_last_eq P hα0 hα hne hq₁ hret₁] at heq hnot
    rw [dissipativeEdgeMap_last_eq P hα0 hα hne hq₂ hret₂] at heq
    have hsnd : (inducedAB P α q₁).2 = (inducedAB P α q₂).2 := by
      simpa only [dissipativeInducedA_def] using congrArg Prod.snd heq
    have hnot' : (inducedAB P α q₁).2 ∉ collYSet P α := by rwa [dissipativeInducedA_def] at hnot
    have hq₁AB := (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq₁
    have hq₂AB := (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq₂
    have hAB₁ := (bijOn_inducedAB P hα0 hα hne).mapsTo hq₁AB
    have hAB₂ := (bijOn_inducedAB P hα0 hα hne).mapsTo hq₂AB
    have hcross {a b : Sq × ℝ} (ha : a ∈ infEdgeA P α) (hb : b ∈ infEdgeA P α)
        (haA : inducedAB P α a ∈ edgeSetA P) (hbB : inducedAB P α b ∈ edgeSetB P)
        (ha_s : (inducedAB P α a).2 = (inducedAB P α q₁).2)
        (hb_s : (inducedAB P α b).2 = (inducedAB P α q₁).2) : False := hnot' (collYSet_def P α ▸
      ⟨ha_s ▸ mem_yCoord_iff.mpr ⟨_, by rw [infIm_def]; exact ⟨a, ha, rfl⟩, haA⟩,
       hb_s ▸ mem_yCoord_iff.mpr ⟨_, by rw [infIm_def]; exact ⟨b, hb, rfl⟩, hbB⟩⟩)
    have hq_eq : q₁ = q₂ := (bijOn_inducedAB P hα0 hα hne).injOn hq₁AB hq₂AB <| by
      rcases (mem_edgeSetAB_iff.mp hAB₁).1 with hc₁ | hc₁ <;>
        rcases (mem_edgeSetAB_iff.mp hAB₂).1 with hc₂ | hc₂
      · exact Prod.ext (hc₁.trans hc₂.symm) hsnd
      · exact (hcross hq₁ hq₂ (mem_edgeSetA_iff.mpr ⟨hc₁, (mem_edgeSetAB_iff.mp hAB₁).2⟩)
          (mem_edgeSetB_iff.mpr ⟨hc₂, (mem_edgeSetAB_iff.mp hAB₂).2⟩) rfl hsnd.symm).elim
      · exact (hcross hq₂ hq₁ (mem_edgeSetA_iff.mpr ⟨hc₂, (mem_edgeSetAB_iff.mp hAB₂).2⟩)
          (mem_edgeSetB_iff.mpr ⟨hc₁, (mem_edgeSetAB_iff.mp hAB₁).2⟩) hsnd.symm rfl).elim
      · exact Prod.ext (hc₁.trans hc₂.symm) hsnd
    have hN_eq : k₁ = k₂ := by
      have := firstReturnTime_eq_of_mem_returnLevelSet hret₁
      have := firstReturnTime_eq_of_mem_returnLevelSet (hq_eq ▸ hret₂); omega
    rw [hN_eq, hq_eq]

lemma injOn_dissipativeEdgeMap_infSkyscraper_inter {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) {GoodY : Set ℝ}
    (hGood_fwd : MapsTo (circleRot α) GoodY GoodY) (hGood_coll : Disjoint GoodY (collYSet P α)) :
    Set.InjOn (P.dissipativeEdgeMap α) (infSkyscraper P α ∩ (univ ×ˢ GoodY)) :=
  fun r₁ ⟨hr₁_sky, _, hr₁_good⟩ r₂ ⟨hr₂_sky, _, hr₂_good⟩ heq ↦
    dissipativeEdgeMap_injOn_of_not_mem_coll P hα0 hα hne hr₁_sky hr₂_sky
      (by rw [dissipativeEdgeMap_snd_eq]
          exact disjoint_left.mp hGood_coll (hGood_fwd hr₁_good)) heq

end CompSeqAndInjectivity

end Papers.arxiv_2404_00078
