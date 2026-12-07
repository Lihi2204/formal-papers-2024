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

public import Papers.arxiv_2404_00078.ExtensionFibers

import TauCeti.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dissipative Flow Invariance on `F(A_∞)` and Lebesgue-Density Recurrence

Part 2 of Section 5 of `arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck,
W. W. L. Chen, Y. Yang):

- **Dissipative return invariance on `F(A_∞)`** (`infIm_yCoord_inter_eq_zero`,
  `measurePreserving_dissipativeFlowDom_infStrip`): exact balance on `A_∞`, surjectivity of
  `dissipativeInducedA`, and `phaseMeasure` preservation of `P.dissipativeFlowDom α t ht` on
  `infStrip P α`.
- **Lebesgue density and Poincaré recurrence**
  (`ae_mem_recurrentSet_of_flow_invariant_measurePreserving`): via
  `TauCeti.MeasureTheory.Covering.DensityTheorem.Measure.ae_tendsto_setLAverage_ball` and
  Poincaré recurrence on finite measure spaces.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section CaseBalanceAndInfInvariantFlow

/-- Equation (5.15) exact balance: `y(T*(A_∞) ∩ A)` and `y(T*(A_∞) ∩ B)` have null intersection.
-/
theorem infIm_yCoord_inter_eq_zero {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    volume (yCoord (infIm P α ∩ edgeSetA P) ∩ yCoord (infIm P α ∩ edgeSetB P)) = 0 := by
  let _ : MeasurableSpace Sq := ⊤
  have : DiscreteMeasurableSpace Sq := ⟨fun _ ↦ trivial⟩
  have him_sub : infIm P α ⊆ edgeSetAB P := by
    rw [infIm_def]
    exact (image_mono ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P))).trans
      (bijOn_inducedAB P hα0 hα hne).mapsTo.image_subset
  have him_m : MeasurableSet (infIm P α) := by
    rw [infIm_def]
    exact measurableSet_image_inducedAB P hα0 hα hne (measurableSet_infEdgeA P hα0 hα hne)
      ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P))
  let Y_A := yCoord (infIm P α ∩ edgeSetA P); let Y_B := yCoord (infIm P α ∩ edgeSetB P)
  have hYB_m : MeasurableSet Y_B := by
    dsimp only [Y_B]; rw [yCoord_inter_edgeSetB_eq P him_sub]; exact measurable_prodMk_left him_m
  have hsum : volume Y_A + volume Y_B = volume (extInfSet P α) := by
    rw [← count_prod_inter_edgeSetA P him_sub, ← count_prod_inter_edgeSetB P him_sub,
      ← measure_union (Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_edgeSetA_edgeSetB P)) (him_m.inter (measurableSet_edgeSetB P)),
      show (infIm P α ∩ edgeSetA P) ∪ (infIm P α ∩ edgeSetB P) = infIm P α from by
        rw [← inter_union_distrib_left, ← edgeSetAB_def, inter_eq_left.mpr him_sub],
      infIm_def, measure_image_inducedAB P hα0 hα hne (measurableSet_infEdgeA P hα0 hα hne)
        ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P)),
      infEdgeA_def, count_prod_singleton_prod P]
  have h1 := measure_union_add_inter (μ := volume) Y_A hYB_m
  rw [show Y_A ∪ Y_B = extInfSet P α from (extInfSet_eq_yCoord_union P hα0 hα hne).symm, hsum]
    at h1
  have hfin : volume (extInfSet P α) ≠ ⊤ := (measure_mono ((extInfSet_subset_barrierSet P α).trans
    P.barrierFiniteUnion.subset_Ico)).trans_lt
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) |>.ne
  exact (ENNReal.add_right_inj hfin).mp (h1.trans (add_zero _).symm)

lemma count_prod_eq_restrict_Ico {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {T : Set (Sq × ℝ)} (hTm : MeasurableSet T)
    (hT : T ⊆ univ ×ˢ Ico 0 1) :
    (Measure.count.prod volume) T =
      (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) T := by
  have hsub_c (c : Sq) : Prod.mk c ⁻¹' T ⊆ Ico 0 1 := fun _ hy ↦ (hT hy).2
  rw [Measure.prod_apply hTm, Measure.prod_apply hTm, lintegral_count, lintegral_count]
  refine tsum_congr fun c ↦ ?_
  rw [Measure.restrict_apply (measurable_prodMk_left hTm), inter_eq_left.mpr (hsub_c c)]

lemma mapsTo_dissipativeInducedA {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    MapsTo (dissipativeInducedA P α) (infEdgeA P α) (infEdgeA P α) := by
  intro q hq
  have him : inducedAB P α q ∈ infIm P α := by rw [infIm_def]; exact ⟨q, hq, rfl⟩
  have hAB : inducedAB P α q ∈ edgeSetAB P :=
    (bijOn_inducedAB P hα0 hα hne).mapsTo ((infEdgeA_subset_edgeSetA P α).trans
      (edgeSetA_subset_edgeSetAB P) hq)
  rw [dissipativeInducedA_def, infEdgeA_def, mem_prod, mem_singleton_iff]
  refine ⟨rfl, (extInfSet_eq_yCoord_union P hα0 hα hne).symm ▸ ?_⟩
  rcases (mem_edgeSetAB_iff.mp hAB).1 with hc | hc
  · exact Or.inl (by
      rw [mem_yCoord_iff]
      exact ⟨_, him, mem_edgeSetA_iff.mpr ⟨hc, (mem_edgeSetAB_iff.mp hAB).2⟩⟩)
  · exact Or.inr (by
      rw [mem_yCoord_iff]
      exact ⟨_, him, mem_edgeSetB_iff.mpr ⟨hc, (mem_edgeSetAB_iff.mp hAB).2⟩⟩)

lemma surjOn_dissipativeInducedA {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    (dissipativeInducedA P α) '' infEdgeA P α = infEdgeA P α := by
  refine Subset.antisymm (mapsTo_dissipativeInducedA P hα0 hα hne).image_subset ?_
  rintro ⟨c, y⟩ hcy; rw [infEdgeA_def, mem_prod, mem_singleton_iff] at hcy
  rcases hcy with ⟨rfl, hy⟩; rw [extInfSet_eq_yCoord_union P hα0 hα hne] at hy
  simp only [mem_union, mem_yCoord_iff, mem_inter_iff, infIm_def, mem_image] at hy
  rcases hy with ⟨c', ⟨q, hq, hqc⟩, _⟩ | ⟨c', ⟨q, hq, hqc⟩, _⟩ <;>
    exact ⟨q, hq, by rw [dissipativeInducedA_def, hqc]⟩

lemma measurePreserving_dissipativeInducedA {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    MeasurePreserving (dissipativeInducedA P α)
      ((Measure.count.prod volume).restrict (infEdgeA P α))
      ((Measure.count.prod volume).restrict (infEdgeA P α)) := by
  have hm : Measurable (dissipativeInducedA P α) := by
    rw [show dissipativeInducedA P α = fun q ↦ (P.jumpTargetSquare, (inducedAB P α q).2) from
      funext (dissipativeInducedA_def P α)]
    exact measurable_const.prodMk (measurable_snd.comp (measurable_inducedAB P α))
  refine ⟨hm, Measure.ext fun U hUm ↦ ?_⟩
  rw [Measure.map_apply hm hUm, Measure.restrict_apply (hm hUm), Measure.restrict_apply hUm]
  have him_sub : infIm P α ⊆ edgeSetAB P := by
    rw [infIm_def]
    exact (image_mono ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P))).trans
      (bijOn_inducedAB P hα0 hα hne).mapsTo.image_subset
  let V : Set ℝ := Prod.mk P.jumpTargetSquare ⁻¹' U
  have hVm : MeasurableSet V := measurable_prodMk_left hUm
  let S_pre := infEdgeA P α ∩ (inducedAB P α ⁻¹' (univ ×ˢ V))
  have him_pre : (inducedAB P α) '' S_pre = infIm P α ∩ (univ ×ˢ V) := by
    ext r; simp only [S_pre, infIm_def, mem_image, mem_inter_iff, mem_preimage, mem_prod, mem_univ,
      true_and]
    exact ⟨by rintro ⟨q, ⟨hq, hrV⟩, hqr⟩; exact ⟨⟨q, hq, hqr⟩, hqr ▸ hrV⟩,
      by rintro ⟨⟨q, hq, hqr⟩, hrV⟩; exact ⟨q, ⟨hq, hqr.symm ▸ hrV⟩, hqr⟩⟩
  rw [show dissipativeInducedA P α ⁻¹' U ∩ infEdgeA P α = S_pre from by
      ext q; simp [S_pre, dissipativeInducedA_def, V, and_comm],
    ← measure_image_inducedAB P hα0 hα hne ((measurableSet_infEdgeA P hα0 hα hne).inter
      ((MeasurableSet.univ.prod hVm).preimage (measurable_inducedAB P α)))
      (fun _ hq ↦ (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq.1),
    him_pre]
  let Y_A := yCoord (infIm P α ∩ edgeSetA P); let Y_B := yCoord (infIm P α ∩ edgeSetB P)
  have him_m : MeasurableSet (infIm P α) := by
    rw [infIm_def]
    exact measurableSet_image_inducedAB P hα0 hα hne (measurableSet_infEdgeA P hα0 hα hne)
      ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P))
  have hYB_m : MeasurableSet Y_B := by
    dsimp only [Y_B]; rw [yCoord_inter_edgeSetB_eq P him_sub]; exact measurable_prodMk_left him_m
  have hsplit_V : infIm P α ∩ (univ ×ˢ V) =
      ((infIm P α ∩ (univ ×ˢ V)) ∩ edgeSetA P) ∪
      ((infIm P α ∩ (univ ×ˢ V)) ∩ edgeSetB P) := by
    rw [← inter_union_distrib_left, ← edgeSetAB_def,
      inter_eq_left.mpr (inter_subset_left.trans him_sub)]
  have hyA_V : yCoord ((infIm P α ∩ (univ ×ˢ V)) ∩ edgeSetA P) = Y_A ∩ V := by
    rw [yCoord_inter_edgeSetA_eq P (inter_subset_left.trans him_sub),
      show Y_A = Prod.mk P.jumpTargetSquare ⁻¹' infIm P α from yCoord_inter_edgeSetA_eq P him_sub]
    ext y; simp [V]
  have hyB_V : yCoord ((infIm P α ∩ (univ ×ˢ V)) ∩ edgeSetB P) = Y_B ∩ V := by
    rw [yCoord_inter_edgeSetB_eq P (inter_subset_left.trans him_sub),
      show Y_B = Prod.mk (P.origami.σa P.barrierSquare) ⁻¹' infIm P α from
        yCoord_inter_edgeSetB_eq P him_sub]
    ext y; simp [V]
  rw [hsplit_V, measure_union (Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_edgeSetA_edgeSetB P))
      ((him_m.inter (MeasurableSet.univ.prod hVm)).inter (measurableSet_edgeSetB P)),
    count_prod_inter_edgeSetA P (inter_subset_left.trans him_sub),
    count_prod_inter_edgeSetB P (inter_subset_left.trans him_sub),
    hyA_V, hyB_V, ← measure_union_add_inter (Y_A ∩ V) (hYB_m.inter hVm),
    measure_mono_null (Set.inter_subset_inter inter_subset_left inter_subset_left)
      (infIm_yCoord_inter_eq_zero P hα0 hα hne), add_zero, ← union_inter_distrib_right,
    show Y_A ∪ Y_B = extInfSet P α from (extInfSet_eq_yCoord_union P hα0 hα hne).symm,
    show U ∩ infEdgeA P α = {P.jumpTargetSquare} ×ˢ (extInfSet P α ∩ V) from by
      ext ⟨c, y⟩; simp only [mem_inter_iff, infEdgeA_def, mem_prod, mem_singleton_iff, V,
        mem_preimage]
      exact ⟨fun ⟨hU, hc, hy⟩ ↦ ⟨hc, hy, hc ▸ hU⟩, fun ⟨hc, hy, hV⟩ ↦ ⟨hc ▸ hV, hc, hy⟩⟩,
    count_prod_singleton_prod P]

lemma dissipativeEdgeMap_snd {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (p : Sq × ℝ) : (P.dissipativeEdgeMap α p).2 = Int.fract (p.2 + α) := rfl

lemma dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem {Sq : Type*} (P : DissipativeSystem Sq)
    (α : ℝ) {p : Sq × ℝ} (hnot : origamiEdgeMap P.origami α p ∉ edgeSetB P) :
    P.dissipativeEdgeMap α p = origamiEdgeMap P.origami α p := by
  rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, origamiEdgeMap_def]
  refine Prod.ext (P.edgeTarget_of_not_and fun ⟨hc, hy⟩ ↦ hnot ?_) rfl
  rw [mem_edgeSetB_iff, origamiEdgeMap_def]; exact ⟨congrArg P.origami.σa hc, hy⟩

lemma dissipativeEdgeMap_eq_jump_of_mem {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    {p : Sq × ℝ} (hmem : origamiEdgeMap P.origami α p ∈ edgeSetB P) :
    P.dissipativeEdgeMap α p = (P.jumpTargetSquare, (origamiEdgeMap P.origami α p).2) := by
  rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def]
  rw [mem_edgeSetB_iff, origamiEdgeMap_def] at hmem
  exact Prod.ext (P.edgeTarget_of_mem (P.origami.σa.injective hmem.1) hmem.2) rfl

private lemma measurable_dissipativeEdgeMap {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (P : DissipativeSystem Sq) (α : ℝ) :
    Measurable (P.dissipativeEdgeMap α) := by
  classical
  have hed : Measurable fun p : Sq × ℝ ↦
      if (p.1 = P.barrierSquare ∧ p.2 ∈ P.barrierSet) then P.jumpTargetSquare
      else P.origami.σa p.1 :=
    Measurable.ite (((measurableSet_singleton P.barrierSquare).preimage measurable_fst).inter
      (P.barrierFiniteUnion.measurableSet.preimage measurable_snd))
      measurable_const ((measurable_of_countable ⇑P.origami.σa).comp measurable_fst)
  have hfn : P.dissipativeEdgeMap α = fun p ↦
      (if ((P.origami.σb ^ ⌊p.2 + α⌋.toNat) p.1 = P.barrierSquare ∧
          Int.fract (p.2 + α) ∈ P.barrierSet)
        then P.jumpTargetSquare else P.origami.σa ((P.origami.σb ^ ⌊p.2 + α⌋.toNat) p.1),
       Int.fract (p.2 + α)) := by
    ext p <;> simp [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def,
      DissipativeSystem.edgeTarget_def]
  have hz : Measurable fun p : Sq × ℝ ↦ p.2 + α := measurable_snd.add_const α
  have hfst : Measurable fun p : Sq × ℝ ↦ (P.origami.σb ^ ⌊p.2 + α⌋.toNat) p.1 :=
    measurable_nat_apply (fun k ↦ (measurable_of_countable ⇑(P.origami.σb ^ k)).comp
      measurable_fst) ((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp hz))
  rw [hfn]; exact (hed.comp (hfst.prodMk (measurable_fract.comp hz))).prodMk
    (measurable_fract.comp hz)

private lemma infSkyscraper_piece_eq {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    (origamiEdgeMap P.origami α)^[k.1] ''
      (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) =
    (origamiEdgeInv P.origami α)^[k.1] ⁻¹'
      (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) ∩
      (univ ×ˢ Ico 0 1) :=
  image_origamiEdgeMap_iterate_eq P α k.1
    (inter_subset_right.trans ((returnLevelSet_subset (n + 1)).trans (edgeSetAB_subset_Ico P)))

private lemma measurableSet_infSkyscraper_piece {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (p : Σ n : ℕ, Fin (n + 1)) :
    MeasurableSet ((origamiEdgeMap P.origami α)^[p.2.1] ''
      (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (p.1 + 1))) := by
  rw [infSkyscraper_piece_eq]
  exact (((measurableSet_infEdgeA P hα0 hα hne).inter
    (measurableSet_returnLevelSet (measurable_origamiEdgeMap P.origami α)
      (measurableSet_edgeSetAB P) (p.1 + 1))).preimage
    ((measurable_origamiEdgeInv P.origami α).iterate p.2.1)).inter
    (MeasurableSet.univ.prod measurableSet_Ico)

lemma infSkyscraper_subset_Ico {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    infSkyscraper P α ⊆ univ ×ˢ Ico 0 1 := by
  rw [infSkyscraper_def P α]; refine iUnion_subset fun p ↦ ?_
  rw [infSkyscraper_piece_eq P α]; exact inter_subset_right

private lemma not_mem_returnLevelSet_of_lt {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {q₁ q₂ : Sq × ℝ} {n₁ n₂ k₁ k₂ : ℕ}
    (hret₁ : q₁ ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n₁ + 1))
    (hret₂ : q₂ ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n₂ + 1))
    (hk₂ : k₂ ≤ n₂) (hlt : k₁ < k₂)
    (hqr : (origamiEdgeMap P.origami α)^[k₁] q₁ = (origamiEdgeMap P.origami α)^[k₂] q₂) :
    False := by
  have hI₁ := (edgeSetAB_subset_Ico P (returnLevelSet_subset _ hret₁)).2
  have hmem₁ := mem_returnLevelSet_iff.mp hret₁; have hmem₂ := mem_returnLevelSet_iff.mp hret₂
  have hstep : (origamiEdgeMap P.origami α)^[k₁] ((origamiEdgeMap P.origami α)^[k₂ - k₁] q₂) =
      (origamiEdgeMap P.origami α)^[k₁] q₁ := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hqr]
  have hinv := congrArg ((origamiEdgeInv P.origami α)^[k₁]) hstep
  have hI_shift : ((origamiEdgeMap P.origami α)^[k₂ - k₁] q₂).2 ∈ Ico 0 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ - k₁ ≠ 0)
    rw [hm, Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico _ _ _
  rw [origamiEdgeInv_iterate_origamiEdgeMap_iterate _ _ _ hI_shift,
    origamiEdgeInv_iterate_origamiEdgeMap_iterate _ _ _ hI₁] at hinv
  exact hmem₂.2.2.2 (k₂ - k₁) (by omega) (by omega) (hinv.symm ▸ hmem₁.2.1)

private lemma pairwise_disjoint_infSkyscraper_piece {Sq : Type*} (P : DissipativeSystem Sq)
    (α : ℝ) :
    Pairwise fun p₁ p₂ : Σ n : ℕ, Fin (n + 1) ↦ Disjoint
      ((origamiEdgeMap P.origami α)^[p₁.2.1] ''
        (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (p₁.1 + 1)))
      ((origamiEdgeMap P.origami α)^[p₂.2.1] ''
        (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (p₂.1 + 1))) := by
  intro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ hne; dsimp only; rw [disjoint_left]
  rintro r ⟨q₁, ⟨_, hret₁⟩, rfl⟩ ⟨q₂, ⟨_, hret₂⟩, hqr⟩
  have hk_eq : k₁.1 = k₂.1 := by
    by_contra hk; rcases lt_or_gt_of_ne hk with hlt | hlt
    · exact not_mem_returnLevelSet_of_lt hret₁ hret₂ (Nat.lt_succ_iff.mp k₂.is_lt) hlt hqr.symm
    · exact not_mem_returnLevelSet_of_lt hret₂ hret₁ (Nat.lt_succ_iff.mp k₁.is_lt) hlt hqr
  have hq_eq : q₁ = q₂ := by
    have hinv := congrArg ((origamiEdgeInv P.origami α)^[k₁.1]) hqr
    rw [origamiEdgeInv_iterate_origamiEdgeMap_iterate _ _ _
        (edgeSetAB_subset_Ico P (returnLevelSet_subset _ hret₁)).2, hk_eq,
      origamiEdgeInv_iterate_origamiEdgeMap_iterate _ _ _
        (edgeSetAB_subset_Ico P (returnLevelSet_subset _ hret₂)).2] at hinv
    exact hinv.symm
  have hn_eq : n₁ = n₂ := by
    have ha := firstReturnTime_eq_of_mem_returnLevelSet hret₁
    have hb := firstReturnTime_eq_of_mem_returnLevelSet (hq_eq ▸ hret₂)
    omega
  apply hne; cases hn_eq; congr 1; exact Fin.ext hk_eq

lemma measurableSet_infSkyscraper {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    MeasurableSet (infSkyscraper P α) := by
  rw [infSkyscraper_def]
  exact MeasurableSet.iUnion (measurableSet_infSkyscraper_piece P hα0 hα hne)

private lemma dissipativeEdgeMap_last_eq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {n : ℕ}
    {q : Sq × ℝ} (hq : q ∈ infEdgeA P α)
    (hret : q ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) :
    P.dissipativeEdgeMap α ((origamiEdgeMap P.origami α)^[n] q) = dissipativeInducedA P α q := by
  have hhit_ind : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[n] q) =
      inducedAB P α q := by
    rw [← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) n q, inducedAB_def,
      firstReturnTime_eq_of_mem_returnLevelSet hret]
  have hAB : inducedAB P α q ∈ edgeSetAB P := (bijOn_inducedAB P hα0 hα hne).mapsTo
    ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq)
  by_cases hB : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[n] q) ∈ edgeSetB P
  · rw [dissipativeEdgeMap_eq_jump_of_mem P α hB, hhit_ind, dissipativeInducedA_def]
  · rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α hB, hhit_ind, dissipativeInducedA_def]
    rw [hhit_ind] at hB
    exact Prod.ext (((mem_edgeSetAB_iff.mp hAB).1).resolve_right fun hc ↦
      hB (mem_edgeSetB_iff.mpr ⟨hc, (mem_edgeSetAB_iff.mp hAB).2⟩)) rfl

lemma mapsTo_dissipativeEdgeMap_infSkyscraper {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    MapsTo (P.dissipativeEdgeMap α) (infSkyscraper P α) (infSkyscraper P α) := by
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  rintro r hr; rw [infSkyscraper_def, mem_iUnion] at hr
  obtain ⟨⟨n, k⟩, q, ⟨hq, hret⟩, rfl⟩ := hr; dsimp only at k hret ⊢
  by_cases hlast : k.1 < n
  · have hnotB : origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[k.1] q) ∉ edgeSetB P :=
      fun hB ↦ (mem_returnLevelSet_iff.mp hret).2.2.2 (k.1 + 1) (Nat.succ_pos _) (by omega)
        (by rw [Function.iterate_succ_apply']; exact edgeSetB_subset_edgeSetAB P hB)
    rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α hnotB,
      ← Function.iterate_succ_apply' (origamiEdgeMap P.origami α) k.1 q]
    rw [infSkyscraper_def, mem_iUnion]
    exact ⟨⟨n, ⟨k.1 + 1, by omega⟩⟩, q, ⟨hq, hret⟩, rfl⟩
  · have hkn : k.1 = n := by omega
    rw [hkn, dissipativeEdgeMap_last_eq P hα0 hα hne hq hret]
    let q' := dissipativeInducedA P α q
    have hq' : q' ∈ infEdgeA P α := mapsTo_dissipativeInducedA P hα0 hα hne hq
    have hq'AB : q' ∈ edgeSetAB P :=
      (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq'
    have hret' := hfwd q' (edgeSetAB_subset_Ico P hq'AB).2
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q' ≠ 0)
    rw [infSkyscraper_def, mem_iUnion]
    exact ⟨⟨m', 0⟩, q', ⟨hq', (Nat.succ_eq_add_one m' ▸ hm') ▸
      mem_returnLevelSet_firstReturnTime hq'AB ⟨_, hret'.1, hret'.2.2⟩⟩, rfl⟩

lemma measurePreserving_dissipativeEdgeMap_infSkyscraper {Sq : Type*} [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    MeasurePreserving (P.dissipativeEdgeMap α)
      ((Measure.count.prod volume).restrict (infSkyscraper P α))
      ((Measure.count.prod volume).restrict (infSkyscraper P α)) := by
  let _ : Fintype Sq := Fintype.ofFinite Sq
  let μI : Measure (Sq × ℝ) := Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))
  have : Nonempty Sq := P.isConnected_origami.nonempty
  have hmp_orig : MeasurePreserving (origamiEdgeMap P.origami α) μI μI := by
    have hc0 : (Fintype.card Sq : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [show μI = (Fintype.card Sq : ℝ≥0∞) • origamiEdgeMeasure Sq
      from by rw [origamiEdgeMeasure_def, smul_smul, ENNReal.mul_inv_cancel hc0
        (ENNReal.natCast_ne_top _), one_smul]]
    exact (measurePreserving_origamiEdgeMap P.origami hα0.le).smul_measure _
  have hμI_restrict {S : Set (Sq × ℝ)} (_ : MeasurableSet S) :
      μI (S ∩ (univ ×ˢ Ico 0 1)) = μI S := by
    have hμI_supp : μI (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = 0 := by
      rw [show (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ =
          univ ×ˢ (Ico (0 : ℝ) 1)ᶜ from by ext ⟨_, _⟩; simp, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero]
    refine measure_congr (measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun p hp ↦ ?_)
      hμI_supp))
    rintro hI; rcases hp with ⟨⟨hp1, _⟩, hnot⟩ | ⟨hp1, hnot⟩
    exacts [hnot hp1, hnot ⟨hp1, hI⟩]
  let B (p : Σ n : ℕ, Fin (n + 1)) : Set (Sq × ℝ) :=
    (origamiEdgeMap P.origami α)^[p.2.1] ''
      (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (p.1 + 1))
  have hB_m := measurableSet_infSkyscraper_piece P hα0 hα hne
  have hB_sub (p : Σ n : ℕ, Fin (n + 1)) : B p ⊆ univ ×ˢ Ico 0 1 := by
    rw [show B p = (origamiEdgeMap P.origami α)^[p.2.1] '' _ from rfl, infSkyscraper_piece_eq]
    exact inter_subset_right
  have hB_disj := pairwise_disjoint_infSkyscraper_piece P α
  have hm_dind : Measurable (dissipativeInducedA P α) := by
    rw [show dissipativeInducedA P α = fun q ↦ (P.jumpTargetSquare, (inducedAB P α q).2) from
      funext (dissipativeInducedA_def P α)]
    exact measurable_const.prodMk (measurable_snd.comp (measurable_inducedAB P α))
  refine ⟨measurable_dissipativeEdgeMap P α, Measure.ext fun U hUm ↦ ?_⟩
  rw [Measure.map_apply (measurable_dissipativeEdgeMap P α) hUm,
    Measure.restrict_apply ((measurable_dissipativeEdgeMap P α) hUm), Measure.restrict_apply hUm]
  have hpart (T : Set (Sq × ℝ)) (hTm : MeasurableSet T) :
      (Measure.count.prod volume) (T ∩ infSkyscraper P α) =
        ∑' n : ℕ, ∑ k : Fin (n + 1), (Measure.count.prod volume) (T ∩ B ⟨n, k⟩) := by
    rw [infSkyscraper_def, inter_iUnion, measure_iUnion
      (fun _ _ hij ↦ (hB_disj hij).mono inter_subset_right inter_subset_right)
      (fun p ↦ hTm.inter (hB_m p)), tsum_sigma']
    exact tsum_congr fun n ↦ tsum_fintype _
  have hstep_meas (n : ℕ) (k : Fin n) :
      (Measure.count.prod volume) (P.dissipativeEdgeMap α ⁻¹' U ∩ B ⟨n, k.castSucc⟩) =
        (Measure.count.prod volume) (U ∩ B ⟨n, k.succ⟩) := by
    have hkc : (k.castSucc : ℕ) = k.1 := Fin.val_castSucc k
    have hks : (k.succ : ℕ) = k.1 + 1 := Fin.val_succ k
    have hpre_eq : P.dissipativeEdgeMap α ⁻¹' U ∩ B ⟨n, k.castSucc⟩ =
        origamiEdgeMap P.origami α ⁻¹' (U ∩ B ⟨n, k.succ⟩) ∩ (univ ×ˢ Ico 0 1) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
      have hnotB_of {q : Sq × ℝ}
          (hret : q ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) :
          origamiEdgeMap P.origami α ((origamiEdgeMap P.origami α)^[k.1] q) ∉ edgeSetB P := by
        intro hB
        refine (mem_returnLevelSet_iff.mp hret).2.2.2 (k.1 + 1) (Nat.succ_pos _)
          (Nat.succ_lt_succ k.is_lt) ?_
        rw [Function.iterate_succ_apply']; exact edgeSetB_subset_edgeSetAB P hB
      have hIk {q : Sq × ℝ}
          (hret : q ∈ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (n + 1)) :
          ((origamiEdgeMap P.origami α)^[k.1] q).2 ∈ Ico 0 1 := by
        cases hk0 : k.1 with
        | zero => exact (edgeSetAB_subset_Ico P (returnLevelSet_subset _ hret)).2
        | succ j => rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico _ _ _
      constructor
      · rintro ⟨hrU, q, ⟨hq, hret⟩, rfl⟩
        dsimp only at hrU ⊢; rw [hkc] at hrU ⊢
        rw [dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α (hnotB_of hret)] at hrU
        exact ⟨⟨hrU, q, ⟨hq, hret⟩,
          by dsimp only; rw [hks, ← Nat.succ_eq_add_one, Function.iterate_succ_apply']⟩, hIk hret⟩
      · rintro ⟨⟨hrU, q, ⟨hq, hret⟩, hqr⟩, hrI⟩
        dsimp only at hqr; rw [hks, ← Nat.succ_eq_add_one, Function.iterate_succ_apply'] at hqr
        have heq_r : r = (origamiEdgeMap P.origami α)^[k.1] q := by
          have := congrArg (origamiEdgeInv P.origami α) hqr
          rw [origamiEdgeInv_origamiEdgeMap _ _ hrI,
            origamiEdgeInv_origamiEdgeMap _ _ (hIk hret)] at this
          exact this.symm
        rw [heq_r] at hrU
        rw [heq_r, dissipativeEdgeMap_eq_origamiEdgeMap_of_not_mem P α (hnotB_of hret)]
        exact ⟨hrU, q, ⟨hq, hret⟩, by dsimp only; rw [hkc]⟩
    rw [count_prod_eq_restrict_Ico
        (((measurable_dissipativeEdgeMap P α) hUm).inter (hB_m ⟨n, k.castSucc⟩))
        (inter_subset_right.trans (hB_sub ⟨n, k.castSucc⟩)),
      hpre_eq, hμI_restrict ((measurable_origamiEdgeMap P.origami α)
        (hUm.inter (hB_m ⟨n, k.succ⟩))),
      hmp_orig.measure_preimage (hUm.inter (hB_m ⟨n, k.succ⟩)).nullMeasurableSet,
      ← count_prod_eq_restrict_Ico (hUm.inter (hB_m ⟨n, k.succ⟩))
        (inter_subset_right.trans (hB_sub ⟨n, k.succ⟩))]
  have hlast_meas (n : ℕ) :
      (Measure.count.prod volume) (P.dissipativeEdgeMap α ⁻¹' U ∩ B ⟨n, Fin.last n⟩) =
        (Measure.count.prod volume) (dissipativeInducedA P α ⁻¹' U ∩ B ⟨n, 0⟩) := by
    let S := dissipativeInducedA P α ⁻¹' U ∩ B ⟨n, 0⟩
    have hS_sub : S ⊆ univ ×ˢ Ico 0 1 := inter_subset_right.trans (hB_sub ⟨n, 0⟩)
    have hSm : MeasurableSet S := (hm_dind hUm).inter (hB_m ⟨n, 0⟩)
    have him_eq : P.dissipativeEdgeMap α ⁻¹' U ∩ B ⟨n, Fin.last n⟩ =
        (origamiEdgeMap P.origami α)^[n] '' S := by
      ext r; simp only [S, mem_inter_iff, mem_preimage, mem_image]; constructor
      · rintro ⟨hrU, q, ⟨hq, hret⟩, rfl⟩; dsimp only at hrU ⊢; rw [Fin.val_last] at hrU ⊢
        rw [dissipativeEdgeMap_last_eq P hα0 hα hne hq hret] at hrU
        exact ⟨q, ⟨hrU, q, ⟨hq, hret⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨hpU, q, ⟨hq, hret⟩, hqp⟩, rfl⟩
        dsimp only at hqp; rw [Fin.val_zero, Function.iterate_zero_apply] at hqp; subst hqp
        exact ⟨(dissipativeEdgeMap_last_eq P hα0 hα hne hq hret) ▸ hpU, q, ⟨hq, hret⟩, rfl⟩
    have him_m : MeasurableSet ((origamiEdgeMap P.origami α)^[n] '' S) := by
      rw [image_origamiEdgeMap_iterate_eq P α n hS_sub]
      exact (hSm.preimage ((measurable_origamiEdgeInv P.origami α).iterate n)).inter
        (MeasurableSet.univ.prod measurableSet_Ico)
    have hpre_S : (origamiEdgeMap P.origami α)^[n] ⁻¹' ((origamiEdgeMap P.origami α)^[n] '' S) ∩
        (univ ×ˢ Ico 0 1) = S := by
      ext q; simp only [mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_univ, true_and]
      refine ⟨fun ⟨⟨p, hpS, hpq⟩, hqI⟩ ↦ ?_, fun hqS ↦ ⟨⟨q, hqS, rfl⟩, (hS_sub hqS).2⟩⟩
      have hinv := congrArg ((origamiEdgeInv P.origami α)^[n]) hpq
      rw [origamiEdgeInv_iterate_origamiEdgeMap_iterate P.origami α n (hS_sub hpS).2,
        origamiEdgeInv_iterate_origamiEdgeMap_iterate P.origami α n hqI] at hinv
      exact hinv ▸ hpS
    rw [count_prod_eq_restrict_Ico
        (((measurable_dissipativeEdgeMap P α) hUm).inter (hB_m ⟨n, Fin.last n⟩))
        (inter_subset_right.trans (hB_sub ⟨n, Fin.last n⟩)),
      him_eq, ← (hmp_orig.iterate n).measure_preimage him_m.nullMeasurableSet,
      ← hμI_restrict (him_m.preimage ((measurable_origamiEdgeMap P.origami α).iterate n)),
      hpre_S, ← count_prod_eq_restrict_Ico hSm hS_sub]
  have hB0_union : infEdgeA P α = ⋃ n : ℕ, B ⟨n, 0⟩ := by
    obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
    ext q; simp only [B, Fin.val_zero, Function.iterate_zero_apply, mem_iUnion, mem_inter_iff,
      mem_image, exists_eq_right]
    refine ⟨fun hq ↦ ?_, fun ⟨_, hq, _⟩ ↦ hq⟩
    have hqAB := (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq
    have hret := hfwd q (edgeSetAB_subset_Ico P hqAB).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≠ 0)
    exact ⟨m, hq, (Nat.succ_eq_add_one m ▸ hm) ▸
      mem_returnLevelSet_firstReturnTime hqAB ⟨_, hret.1, hret.2.2⟩⟩
  have h0_sum (T : Set (Sq × ℝ)) (hTm : MeasurableSet T) :
      ∑' n : ℕ, (Measure.count.prod volume) (T ∩ B ⟨n, 0⟩) =
        (Measure.count.prod volume) (T ∩ infEdgeA P α) := by
    rw [hB0_union, inter_iUnion, measure_iUnion
      (fun _ _ hij ↦ (hB_disj fun heq ↦ hij (congrArg Sigma.fst heq)).mono
        inter_subset_right inter_subset_right) (fun n ↦ hTm.inter (hB_m ⟨n, 0⟩))]
  have hind_U : (Measure.count.prod volume) (dissipativeInducedA P α ⁻¹' U ∩ infEdgeA P α) =
      (Measure.count.prod volume) (U ∩ infEdgeA P α) := by
    have hmp := (measurePreserving_dissipativeInducedA P hα0 hα hne).measure_preimage
      hUm.nullMeasurableSet
    rwa [Measure.restrict_apply (hm_dind hUm), Measure.restrict_apply hUm] at hmp
  have hlhs : ∑' n : ℕ, ∑ k : Fin (n + 1),
        (Measure.count.prod volume) (P.dissipativeEdgeMap α ⁻¹' U ∩ B ⟨n, k⟩) =
      ∑' n : ℕ, (∑ k : Fin n, (Measure.count.prod volume) (U ∩ B ⟨n, k.succ⟩) +
        (Measure.count.prod volume) (dissipativeInducedA P α ⁻¹' U ∩ B ⟨n, 0⟩)) := by
    simp_rw [Fin.sum_univ_castSucc, hstep_meas, hlast_meas]
  have hrhs : ∑' n : ℕ, ∑ k : Fin (n + 1), (Measure.count.prod volume) (U ∩ B ⟨n, k⟩) =
      ∑' n : ℕ, ((Measure.count.prod volume) (U ∩ B ⟨n, 0⟩) +
        ∑ k : Fin n, (Measure.count.prod volume) (U ∩ B ⟨n, k.succ⟩)) := by
    simp_rw [Fin.sum_univ_succ]
  rw [hpart (P.dissipativeEdgeMap α ⁻¹' U) ((measurable_dissipativeEdgeMap P α) hUm), hpart U hUm,
    hlhs, hrhs, tsum_add, tsum_add,
    h0_sum (dissipativeInducedA P α ⁻¹' U) (hm_dind hUm), hind_U, ← h0_sum U hUm, add_comm]

private lemma flowCoord_flowUnstraighten {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    {q : Sq × ℝ} (hq : q.2 ∈ Ico 0 1) {x : ℝ} (_ : x ∈ Ico 0 1)
    (hmem : flowUnstraighten P α (q, x) ∈ P.systemDomain) :
    flowCoord P α ⟨flowUnstraighten P α (q, x), hmem⟩ = (q, x) := by
  let p : P.SystemDomain := ⟨flowUnstraighten P α (q, x), hmem⟩
  have hp1 : p.1 = flowUnstraighten P α (q, x) := rfl
  rw [flowCoord_def, hp1, flowUnstraighten_def]; refine Prod.ext ?_ rfl; dsimp only
  have h1 : ((P.origami.σb ^ ⌊q.2 + α * x⌋.toNat) q.1, Int.fract (q.2 + α * x)) =
      origamiEdgeMap ⟨1, P.origami.σb⟩ (α * x) q := by
    simp [origamiEdgeMap_def, Equiv.Perm.one_apply]
  rw [origamiBackwardStep_eq_edgeInv, h1, origamiEdgeInv_origamiEdgeMap ⟨1, P.origami.σb⟩ _ hq]

private lemma flowWithHoriz_natCast_edgeMapWith {Sq : Type*} (O : Dynamics.Origami Sq)
    (edgeTarget : Sq → ℝ → Sq) {α : ℝ} (hα : 0 ≤ α) {c : Sq} {y : ℝ} (hy : y ∈ Ico 0 1) :
    ∀ k : ℕ, flowWithHoriz O edgeTarget α (k : ℝ) (c, 0, y) =
      (((edgeMapWith O edgeTarget α)^[k] (c, y)).1, 0,
       ((edgeMapWith O edgeTarget α)^[k] (c, y)).2)
  | 0 => by rw [Nat.cast_zero, flowWithHoriz_zero _ _ _ ⟨le_rfl, one_pos⟩ hy]; rfl
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← flowWithHoriz_add O _ hα (Nat.cast_nonneg k) zero_le_one
      ⟨le_rfl, one_pos⟩ hy, flowWithHoriz_natCast_edgeMapWith O edgeTarget hα hy k,
      flowWithHoriz_def, ite_eq_right_iff.mpr (by norm_num)]
    simp [edgeMapWith_def, Function.iterate_succ_apply']

private lemma flowWithHoriz_dissipative_eq_flowUnstraighten {Sq : Type*} (P : DissipativeSystem Sq)
    {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) (p : P.SystemDomain) :
    flowWithHoriz P.origami P.edgeTarget α h p.1 = flowUnstraighten P α
      ((P.dissipativeEdgeMap α)^[⌊p.1.2.1 + h⌋.toNat] (flowCoord P α p).1,
       Int.fract (p.1.2.1 + h)) := by
  have hp := DissipativeSystem.mem_systemDomain_iff.mp p.2
  have hq₀I : (origamiBackwardStep P.origami α p.1).2 ∈ Ico 0 1 := by
    rw [origamiBackwardStep_def]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hx' : Int.fract (p.1.2.1 + h) ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let k := ⌊p.1.2.1 + h⌋.toNat
  have hk : p.1.2.1 + h = (k : ℝ) + Int.fract (p.1.2.1 + h) := by
    dsimp only [k]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (add_nonneg hp.1 hh)),
      Int.fract]; ring
  rw [flowCoord_def]; dsimp only
  conv_lhs =>
    rw [← flowUnstraighten_flowCoord P α p, flowCoord_def,
      flowUnstraighten_eq_flowWithHoriz P α P.edgeTarget ⟨hp.1, hp.2.1⟩,
      flowWithHoriz_add P.origami P.edgeTarget hα hp.1 hh ⟨le_rfl, one_pos⟩ hq₀I, hk,
      ← flowWithHoriz_add P.origami P.edgeTarget hα (Nat.cast_nonneg k) hx'.1
        ⟨le_rfl, one_pos⟩ hq₀I,
      flowWithHoriz_natCast_edgeMapWith P.origami P.edgeTarget hα hq₀I k,
      ← DissipativeSystem.dissipativeEdgeMap_def]
  exact (flowUnstraighten_eq_flowWithHoriz P α P.edgeTarget (q := (_, _)) hx').symm

lemma flowCoord_dissipativeFlowDom {Sq : Type*} (P : DissipativeSystem Sq) {α t : ℝ} (hα : 0 ≤ α)
    (ht : 0 ≤ t) (p : P.SystemDomain) :
    flowCoord P α (P.dissipativeFlowDom α t ht p) =
      ((P.dissipativeEdgeMap α)^[⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat] (flowCoord P α p).1,
       Int.fract (p.1.2.1 + t / √(1 + α ^ 2))) := by
  let h := t / √(1 + α ^ 2)
  have hqI : ((P.dissipativeEdgeMap α)^[⌊p.1.2.1 + h⌋.toNat] (flowCoord P α p).1).2 ∈ Ico 0 1 := by
    cases ⌊p.1.2.1 + h⌋.toNat with
    | zero =>
      rw [Function.iterate_zero_apply, flowCoord_def, origamiBackwardStep_def]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    | succ m =>
      rw [Function.iterate_succ_apply', dissipativeEdgeMap_snd]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hval : (P.dissipativeFlowDom α t ht p).1 = flowUnstraighten P α
      ((P.dissipativeEdgeMap α)^[⌊p.1.2.1 + h⌋.toNat] (flowCoord P α p).1,
       Int.fract (p.1.2.1 + h)) := by
    rw [DissipativeSystem.coe_dissipativeFlowDom, DissipativeSystem.dissipativeFlow_def,
      flowWithTime_def]
    exact flowWithHoriz_dissipative_eq_flowUnstraighten P hα (div_nonneg ht (Real.sqrt_nonneg _)) p
  rw [show P.dissipativeFlowDom α t ht p = ⟨flowUnstraighten P α
      ((P.dissipativeEdgeMap α)^[⌊p.1.2.1 + h⌋.toNat] (flowCoord P α p).1,
       Int.fract (p.1.2.1 + h)), hval ▸ (P.dissipativeFlowDom α t ht p).2⟩ from Subtype.ext hval]
  exact flowCoord_flowUnstraighten P α hqI ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _

lemma infStrip_eq_preimage_infSkyscraper {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    infStrip P α = flowCoord P α ⁻¹' (infSkyscraper P α ×ˢ univ) := by
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  ext p; rw [infStrip_def, mem_firstReturnStrip_iff_backward hα0.le]
  simp only [mem_preimage, mem_prod, mem_univ, and_true, flowCoord_def, infSkyscraper_def,
    mem_iUnion]
  constructor
  · rintro ⟨q, ⟨hq, _⟩, k, hk_lt, hback⟩
    have hqAB := (infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P) hq
    have hret := hfwd q (edgeSetAB_subset_Ico P hqAB).2
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≠ 0)
    exact ⟨⟨n, ⟨k, (Nat.succ_eq_add_one n ▸ hn) ▸ hk_lt⟩⟩, q,
      ⟨hq, (Nat.succ_eq_add_one n ▸ hn) ▸
        mem_returnLevelSet_firstReturnTime hqAB ⟨_, hret.1, hret.2.2⟩⟩, hback.symm⟩
  · rintro ⟨⟨n, k⟩, q, ⟨hq, hret⟩, hback⟩
    exact ⟨q, ⟨hq, returnLevelSet_subset _ hret⟩, k.1,
      (firstReturnTime_eq_of_mem_returnLevelSet hret).symm ▸ k.is_lt, hback.symm⟩

lemma measurableSet_infStrip {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) : MeasurableSet (infStrip P α) := by
  rw [infStrip_eq_preimage_infSkyscraper P hα0 hα hne]
  exact ((measurableSet_infSkyscraper P hα0 hα hne).prod MeasurableSet.univ).preimage
    (measurable_flowCoord P α)

lemma measurable_dissipativeFlowDom {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (P : DissipativeSystem Sq) {α t : ℝ} (hα : 0 ≤ α)
    (ht : 0 ≤ t) : Measurable (P.dissipativeFlowDom α t ht) := by
  let h := t / √(1 + α ^ 2)
  have hval : (fun p : P.SystemDomain ↦ (P.dissipativeFlowDom α t ht p).1) =
      fun p : P.SystemDomain ↦ flowUnstraighten P α
        ((P.dissipativeEdgeMap α)^[⌊p.1.2.1 + h⌋.toNat] (flowCoord P α p).1,
         Int.fract (p.1.2.1 + h)) := by
    ext1 p; rw [DissipativeSystem.coe_dissipativeFlowDom, DissipativeSystem.dissipativeFlow_def,
      flowWithTime_def]
    exact flowWithHoriz_dissipative_eq_flowUnstraighten P hα (div_nonneg ht (Real.sqrt_nonneg _)) p
  have hx : Measurable fun p : P.SystemDomain ↦ p.1.2.1 + h :=
    (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).add_const h
  have hfst : Measurable fun p : P.SystemDomain ↦
      (P.dissipativeEdgeMap α)^[⌊p.1.2.1 + h⌋.toNat] (flowCoord P α p).1 :=
    measurable_nat_apply (fun k ↦ ((measurable_dissipativeEdgeMap P α).iterate k).comp
      (measurable_fst.comp (measurable_flowCoord P α)))
      ((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp hx))
  have hm_val : Measurable fun p : P.SystemDomain ↦ (P.dissipativeFlowDom α t ht p).1 := by
    rw [hval]; exact (measurable_flowUnstraighten P α).comp (hfst.prodMk (measurable_fract.comp hx))
  exact hm_val.subtype_mk

lemma mapsTo_dissipativeFlowDom_infStrip {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α t : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (ht : 0 ≤ t) :
    MapsTo (P.dissipativeFlowDom α t ht) (infStrip P α) (infStrip P α) := by
  intro p hp
  rw [infStrip_eq_preimage_infSkyscraper P hα0 hα hne] at hp ⊢
  simp only [mem_preimage, mem_prod, mem_univ, and_true,
    flowCoord_dissipativeFlowDom P hα0.le ht p] at hp ⊢
  exact (mapsTo_dissipativeEdgeMap_infSkyscraper P hα0 hα hne).iterate _ hp

/-- Equation (5.16) flow invariance and measure preservation: `P.dissipativeFlowDom α t ht`
preserves `P.phaseMeasure.restrict (infStrip P α)` for all `t ≥ 0`. -/
theorem measurePreserving_dissipativeFlowDom_infStrip {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α t : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (ht : 0 ≤ t) :
    MeasurePreserving (P.dissipativeFlowDom α t ht)
      (P.phaseMeasure.restrict (infStrip P α))
      (P.phaseMeasure.restrict (infStrip P α)) := by
  let h := t / √(1 + α ^ 2); let μI := volume.restrict (Ico (0 : ℝ) 1)
  let μE : Measure (Sq × ℝ) := Measure.count.prod μI
  let νS : Measure ((Sq × ℝ) × ℝ) := (μE.restrict (infSkyscraper P α)).prod μI
  have hm_T := measurable_dissipativeFlowDom P hα0.le ht
  have hm_fc := measurable_flowCoord P α
  have hfc_map : Measure.map (flowCoord P α) (P.phaseMeasure.restrict (infStrip P α)) = νS := by
    have hinf_m := measurableSet_infSkyscraper P hα0 hα hne
    rw [infStrip_eq_preimage_infSkyscraper P hα0 hα hne]
    refine Measure.ext fun A hAm ↦ ?_
    rw [Measure.map_apply hm_fc hAm, Measure.restrict_apply (hAm.preimage hm_fc),
      show flowCoord P α ⁻¹' A ∩ flowCoord P α ⁻¹' (infSkyscraper P α ×ˢ univ) =
        flowCoord P α ⁻¹' (A ∩ (infSkyscraper P α ×ˢ univ)) from rfl,
      (measurePreserving_flowCoord P hα0.le).measure_preimage
        (hAm.inter (hinf_m.prod MeasurableSet.univ)).nullMeasurableSet]
    have hres_prod : νS = (μE.prod μI).restrict (infSkyscraper P α ×ˢ univ) := by
      dsimp only [νS]
      rw [show (μE.restrict (infSkyscraper P α)).prod μI =
          (μE.restrict (infSkyscraper P α)).prod (μI.restrict univ) from by
        rw [Measure.restrict_univ], Measure.prod_restrict]
    rw [hres_prod, Measure.restrict_apply hAm]
  let S_flow : (Sq × ℝ) × ℝ → (Sq × ℝ) × ℝ := fun qx ↦
    ((P.dissipativeEdgeMap α)^[⌊qx.2 + h⌋.toNat] qx.1, Int.fract (qx.2 + h))
  have hm_S : Measurable S_flow := (measurable_nat_apply
    (fun k ↦ ((measurable_dissipativeEdgeMap P α).iterate k).comp measurable_fst)
    ((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp
      (measurable_snd.add_const h)))).prodMk (measurable_fract.comp (measurable_snd.add_const h))
  have hmp_edge : MeasurePreserving (P.dissipativeEdgeMap α)
      (μE.restrict (infSkyscraper P α)) (μE.restrict (infSkyscraper P α)) := by
    have hres_eq : μE.restrict (infSkyscraper P α) =
        (Measure.count.prod volume).restrict (infSkyscraper P α) := by
      refine Measure.ext fun E hEm ↦ ?_
      rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm]
      exact (count_prod_eq_restrict_Ico (hEm.inter (measurableSet_infSkyscraper P hα0 hα hne))
        (inter_subset_right.trans (infSkyscraper_subset_Ico P α))).symm
    rw [hres_eq]; exact measurePreserving_dissipativeEdgeMap_infSkyscraper P hα0 hα hne
  have hmp_S : MeasurePreserving S_flow νS νS := by
    refine ⟨hm_S, Measure.ext fun A hAm ↦ ?_⟩
    dsimp only [νS]
    rw [Measure.map_apply hm_S hAm]
    conv_lhs => rw [← Measure.prod_swap (μ := μI) (ν := μE.restrict (infSkyscraper P α)),
      Measure.map_apply measurable_swap (hm_S hAm),
      Measure.prod_apply ((hm_S hAm).preimage measurable_swap)]
    conv_rhs => rw [← Measure.prod_swap (μ := μI) (ν := μE.restrict (infSkyscraper P α)),
      Measure.map_apply measurable_swap hAm, Measure.prod_apply (hAm.preimage measurable_swap)]
    calc ∫⁻ x, (μE.restrict (infSkyscraper P α)) { q | S_flow (q, x) ∈ A } ∂μI
        = ∫⁻ x, (μE.restrict (infSkyscraper P α))
            ((P.dissipativeEdgeMap α)^[⌊x + h⌋.toNat] ⁻¹'
              { q | (q, Int.fract (x + h)) ∈ A }) ∂μI := rfl
      _ = ∫⁻ x, (μE.restrict (infSkyscraper P α)) { q | (q, Int.fract (x + h)) ∈ A } ∂μI :=
          lintegral_congr fun x ↦ (hmp_edge.iterate _).measure_preimage
            (((measurable_id.prodMk measurable_const :
                Measurable fun q : Sq × ℝ ↦ (q, Int.fract (x + h)))
              hAm).nullMeasurableSet)
      _ = ∫⁻ y, (μE.restrict (infSkyscraper P α)) { q | (q, y) ∈ A } ∂μI :=
          (measurePreserving_fract_add h).lintegral_comp
            (measurable_measure_prodMk_left (hAm.preimage measurable_swap))
  refine ⟨hm_T, Measure.ext fun U hUm ↦ ?_⟩
  rw [Measure.map_apply hm_T hUm]
  have hdom_m : MeasurableSet P.systemDomain := by
    rw [P.systemDomain_def]
    exact MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)
  let W : Set ((Sq × ℝ) × ℝ) := flowUnstraighten P α ⁻¹' (Subtype.val '' U)
  have hWm : MeasurableSet W := ((MeasurableEmbedding.subtype_coe hdom_m).measurableSet_image.mpr
    hUm).preimage (measurable_flowUnstraighten P α)
  have hpre_U : U = flowCoord P α ⁻¹' W := by
    ext p; simp only [W, mem_preimage, Set.mem_image, Subtype.val_injective.eq_iff,
      exists_eq_right, flowUnstraighten_flowCoord]
  have hpre_TU : P.dissipativeFlowDom α t ht ⁻¹' U = flowCoord P α ⁻¹' (S_flow ⁻¹' W) := by
    ext p
    have hfc2 : (flowCoord P α p).2 = p.1.2.1 := by rw [flowCoord_def]
    have hp_val : (P.dissipativeFlowDom α t ht p).1 =
        flowUnstraighten P α (S_flow (flowCoord P α p)) := by
      rw [DissipativeSystem.coe_dissipativeFlowDom, DissipativeSystem.dissipativeFlow_def,
        flowWithTime_def]
      dsimp only [S_flow, h]; rw [hfc2]
      exact flowWithHoriz_dissipative_eq_flowUnstraighten P hα0.le
        (div_nonneg ht (Real.sqrt_nonneg _)) p
    simp only [mem_preimage, W, Set.mem_image]
    exact ⟨fun hU ↦ ⟨_, hU, hp_val⟩,
      fun ⟨_, hxU, hxeq⟩ ↦ (Subtype.ext (hp_val.trans hxeq.symm)) ▸ hxU⟩
  rw [hpre_TU, ← Measure.map_apply hm_fc (hm_S hWm), hfc_map,
    hmp_S.measure_preimage hWm.nullMeasurableSet, ← hfc_map, Measure.map_apply hm_fc hWm, ← hpre_U]

end CaseBalanceAndInfInvariantFlow

section LebesgueDensityAndRecurrence

private lemma dissipativeFlowDom_iterate {Sq : Type*} (P : DissipativeSystem Sq) {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (p : P.SystemDomain) :
    ∀ n : ℕ, (P.dissipativeFlowDom α t ht)^[n] p =
      P.dissipativeFlowDom α ((n : ℝ) * t) (mul_nonneg (Nat.cast_nonneg n) ht) p
  | 0 => Subtype.ext (by
    rw [Function.iterate_zero_apply, DissipativeSystem.coe_dissipativeFlowDom, Nat.cast_zero,
      zero_mul, P.dissipativeFlow_zero α p.2])
  | n + 1 => Subtype.ext (by
    rw [Function.iterate_succ_apply', dissipativeFlowDom_iterate P hα ht p n]
    simp only [DissipativeSystem.coe_dissipativeFlowDom]
    rw [P.dissipativeFlow_add hα (mul_nonneg (Nat.cast_nonneg n) ht) ht p.2,
      show (n : ℝ) * t + t = ((n + 1 : ℕ) : ℝ) * t by push_cast; ring])

private lemma volume_finTwoArrow_ball (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    MeasurableEquiv.finTwoArrow '' Metric.ball (![p.1, p.2] : Fin 2 → ℝ) r = Metric.ball p r := by
  ext z; simp only [mem_image, Metric.mem_ball, dist_pi_lt_iff hr]
  refine ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ max_lt (hf 0) (hf 1), fun hz ↦ ⟨![z.1, z.2], fun i ↦ ?_,
    Prod.ext rfl rfl⟩⟩
  fin_cases i; exacts [lt_of_le_of_lt (le_max_left _ _) hz, lt_of_le_of_lt (le_max_right _ _) hz]

/-- Any measurable `S ⊆ P.SystemDomain` for which `P.dissipativeFlowDom α t ht` preserves
`P.phaseMeasure.restrict S` for all `t ≥ 0` consists almost everywhere of non-wandering points
(`P.recurrentSet α`). -/
theorem ae_mem_recurrentSet_of_flow_invariant_measurePreserving {Sq : Type*} [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα : 0 ≤ α) {S : Set P.SystemDomain} (hSm : MeasurableSet S)
    (hmp : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      MeasurePreserving (P.dissipativeFlowDom α t ht)
        (P.phaseMeasure.restrict S) (P.phaseMeasure.restrict S)) :
    ∀ᵐ p ∂P.phaseMeasure.restrict S, p ∈ P.recurrentSet α := by
  let _ : Fintype Sq := Fintype.ofFinite Sq
  have hdom_m : MeasurableSet P.systemDomain := by
    rw [P.systemDomain_def]
    exact MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)
  let Sc (c : Sq) : Set (ℝ × ℝ) := (fun xy : ℝ × ℝ ↦ (c, xy)) ⁻¹' (Subtype.val '' S)
  let Fc (c : Sq) : Set (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow ⁻¹' Sc c
  have hSc_m (c : Sq) : MeasurableSet (Sc c) :=
    ((MeasurableEmbedding.subtype_coe hdom_m).measurableSet_image.mpr hSm).preimage
      (measurable_const.prodMk measurable_id)
  have hFc_m (c : Sq) : MeasurableSet (Fc c) :=
    (hSc_m c).preimage MeasurableEquiv.finTwoArrow.measurable
  have hFc_fin (c : Sq) :
      ∫⁻ f, (Fc c).indicator (fun _ ↦ (1 : ℝ≥0∞)) f ∂volume ≠ ∞ := by
    rw [lintegral_indicator (hFc_m c), setLIntegral_const, one_mul]
    dsimp only [Fc]
    rw [(volume_preserving_finTwoArrow ℝ).measure_preimage (hSc_m c).nullMeasurableSet]
    refine ((measure_mono (t := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ?_).trans_lt (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
        mul_one]; exact ENNReal.one_lt_top)).ne
    rintro xy ⟨p, _, hp⟩
    have hp' := DissipativeSystem.mem_systemDomain_iff.mp p.2
    have hxy : xy = p.1.2 := congrArg Prod.snd hp.symm
    rw [hxy]; exact ⟨⟨hp'.1, hp'.2.1⟩, ⟨hp'.2.2.1, hp'.2.2.2⟩⟩
  let Bad2 (c : Sq) : Set (Fin 2 → ℝ) :=
    { f | ¬ Tendsto (fun r ↦ ⨍⁻ y in Metric.ball f r,
        (Fc c).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume)
      (𝓝[>] 0) (𝓝 ((Fc c).indicator (fun _ ↦ (1 : ℝ≥0∞)) f)) }
  have hBad2_null (c : Sq) : volume (Bad2 c) = 0 := ae_iff.mp
    (MeasureTheory.Measure.ae_tendsto_setLAverage_ball (volume : Measure (Fin 2 → ℝ))
      (measurable_const.indicator (hFc_m c)).aemeasurable (hFc_fin c))
  let Bad (c : Sq) : Set (ℝ × ℝ) :=
    ((Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) ∪
      (MeasurableEquiv.finTwoArrow '' Bad2 c)
  have hBad_null (c : Sq) : volume (Bad c) = 0 := by
    obtain ⟨N, hBadN, hNm, hN0⟩ := exists_measurable_superset_of_null (hBad2_null c)
    refine measure_union_null (measure_mono_null (fun ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩ ↦ ?_)
      (measure_union_null (by simp [Measure.volume_eq_prod, Measure.prod_prod] :
          volume ({(0 : ℝ)} ×ˢ univ : Set (ℝ × ℝ)) = 0)
        (by simp [Measure.volume_eq_prod, Measure.prod_prod] :
          volume (univ ×ˢ {(0 : ℝ)} : Set (ℝ × ℝ)) = 0)))
      (measure_mono_null (image_mono hBadN) ?_)
    · by_cases hx0 : x = 0; · exact Or.inl ⟨hx0, trivial⟩
      · refine Or.inr ⟨trivial, le_antisymm ?_ hy.1⟩
        by_contra! hy0; exact hnot ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩, ⟨hy0, hy.2⟩⟩
    · rw [MeasurableEquiv.image_eq_preimage_symm,
        ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow).measure_preimage
          hNm.nullMeasurableSet, hN0]
  have : IsFiniteMeasure P.phaseMeasure := ⟨by
    rw [P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
    exact ENNReal.natCast_lt_top _⟩
  have hS_good : ∀ p ∈ S, p.1.2 ∉ Bad p.1.1 → p ∈ P.recurrentSet α := by
    intro p hpS hnotBad
    rw [DissipativeSystem.mem_recurrentSet_iff, DissipativeSystem.isWanderingPoint_def]
    rintro ⟨D, hD_open, hpD, t₀, _, hdisj⟩
    have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
    have hp_Ioo : p.1.2 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      by_contra hnot
      exact hnotBad (Or.inl ⟨⟨⟨hp_dom.1, hp_dom.2.1⟩, ⟨hp_dom.2.2.1, hp_dom.2.2.2⟩⟩, hnot⟩)
    let f₀ : Fin 2 → ℝ := ![p.1.2.1, p.1.2.2]
    have hf₀_mem : f₀ ∈ Fc p.1.1 := by
      change MeasurableEquiv.finTwoArrow f₀ ∈ Sc p.1.1
      rw [show MeasurableEquiv.finTwoArrow f₀ = p.1.2 from Prod.ext rfl rfl]
      exact ⟨p, hpS, rfl⟩
    have htend : Tendsto (fun r ↦ ⨍⁻ y in Metric.ball f₀ r,
        (Fc p.1.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume) (𝓝[>] 0) (𝓝 1) := by
      have hf := not_not.mp fun hf ↦ hnotBad (Or.inr ⟨f₀, hf, Prod.ext rfl rfl⟩)
      rwa [Set.indicator_of_mem hf₀_mem] at hf
    obtain ⟨r₁, hr₁, hsub₁⟩ := (isOpen_systemDomain_iff.mp hD_open) p hpD
    let r₂ := min r₁ (min (min p.1.2.1 (1 - p.1.2.1)) (min p.1.2.2 (1 - p.1.2.2)))
    have hr₂ : 0 < r₂ := lt_min hr₁ (lt_min (lt_min hp_Ioo.1.1 (sub_pos.mpr hp_Ioo.1.2))
      (lt_min hp_Ioo.2.1 (sub_pos.mpr hp_Ioo.2.2)))
    obtain ⟨r, ⟨hr_pos, hr_lt⟩, havg_pos⟩ :=
      ((eventually_mem_nhdsWithin.and (Ioo_mem_nhdsGT hr₂)).and
        (htend (isOpen_Ioi.mem_nhds zero_lt_one))).exists
    have hvol_pos : 0 < volume (Metric.ball p.1.2 r ∩ Sc p.1.1) := by
      by_contra! h0
      have hball_eq : Metric.ball f₀ r ∩ Fc p.1.1 =
          MeasurableEquiv.finTwoArrow ⁻¹' (Metric.ball p.1.2 r ∩ Sc p.1.1) := by
        ext f; simp only [mem_inter_iff, mem_preimage, Fc]; refine and_congr ?_ Iff.rfl
        refine ⟨fun hf ↦ (volume_finTwoArrow_ball p.1.2 hr_pos) ▸ ⟨f, hf, rfl⟩, fun hf ↦ ?_⟩
        obtain ⟨g, hg, hgf⟩ := (volume_finTwoArrow_ball p.1.2 hr_pos).symm ▸ hf
        exact (MeasurableEquiv.finTwoArrow.injective hgf) ▸ hg
      have hFc_int : volume (Metric.ball f₀ r ∩ Fc p.1.1) = 0 := by
        rw [hball_eq]
        obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (le_antisymm h0 bot_le)
        refine measure_mono_null (preimage_mono hM) ?_
        rwa [(volume_preserving_finTwoArrow ℝ).measure_preimage hMm.nullMeasurableSet]
      have h0 : ⨍⁻ y in Metric.ball f₀ r,
          (Fc p.1.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume = 0 := by
        rw [setLAverage_eq, setLIntegral_indicator (hFc_m p.1.1), setLIntegral_const, one_mul,
          inter_comm (Fc p.1.1), hFc_int, ENNReal.zero_div]
      exact (Set.mem_Ioi.mp havg_pos).ne' h0
    let U : Set P.SystemDomain := { q | q.1.1 = p.1.1 ∧ q.1.2 ∈ Metric.ball p.1.2 r }
    have hUD : U ⊆ D := fun _ ⟨hc, hdist⟩ ↦ hsub₁ (Or.inl ⟨hc, lt_of_lt_of_le hdist
      (hr_lt.2.le.trans (min_le_left _ _))⟩)
    have hUm : MeasurableSet U :=
      ((measurableSet_singleton p.1.1).preimage
        (measurable_fst.comp measurable_subtype_coe)).inter
        (measurableSet_ball.preimage (measurable_snd.comp measurable_subtype_coe))
    have hU_pos : 0 < (P.phaseMeasure.restrict S) U := by
      rw [Measure.restrict_apply hUm, P.phaseMeasure_apply]
      have him_eq : Subtype.val '' (U ∩ S) = {p.1.1} ×ˢ (Metric.ball p.1.2 r ∩ Sc p.1.1) := by
        ext ⟨c, xy⟩; simp only [Set.mem_image, mem_inter_iff, mem_prod, mem_singleton_iff, U, Sc,
          mem_preimage]
        refine ⟨fun ⟨q, ⟨⟨hc, hball⟩, hqS⟩, hq⟩ ↦ ?_, fun ⟨hc, hball, q, hqS, hq⟩ ↦ ?_⟩
        · have h1 : q.1.1 = c := congrArg Prod.fst hq
          have h2 : q.1.2 = xy := congrArg Prod.snd hq
          exact ⟨h1.symm.trans hc, h2.symm ▸ hball, q, hqS, Prod.ext hc h2⟩
        · subst hc
          have h1 : q.1.1 = p.1.1 := by rw [hq]
          have h2 : q.1.2 = xy := by rw [hq]
          exact ⟨q, ⟨⟨h1, h2.symm ▸ hball⟩, hqS⟩, hq⟩
      rw [him_eq, Measure.prod_prod, Measure.count_singleton, one_mul]; exact hvol_pos
    let T := P.dissipativeFlowDom α (t₀ + 1) (by linarith)
    have hrec := measure_diff_iUnion_returnLevelSet_eq_zero (hmp (t₀ + 1) (by linarith)) hUm
    have hne_ret : (U ∩ ⋃ n : ℕ, returnLevelSet T U (n + 1)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hU0 : (P.phaseMeasure.restrict S) U = 0 := by
        refine measure_mono_null (fun q hq ↦ ?_) hrec
        refine ⟨hq, ?_⟩
        intro hm
        exact Set.eq_empty_iff_forall_notMem.mp hemp q ⟨hq, hm⟩
      exact hU_pos.ne' hU0
    obtain ⟨q, hqU, hq_ret⟩ := hne_ret; obtain ⟨n, hq_ret⟩ := mem_iUnion.mp hq_ret
    let t := ((n + 1 : ℕ) : ℝ) * (t₀ + 1)
    have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have ht_gt : t₀ < t := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hTq : P.dissipativeFlowDom α t ht0 q ∈ U := by
      rw [← dissipativeFlowDom_iterate P hα (by linarith) q (n + 1)]
      exact (mem_returnLevelSet_iff.mp hq_ret).2.2.1
    exact (disjoint_left.mp (hdisj t ht0 ht_gt)) (hUD hTq) ⟨q, hUD hqU, rfl⟩
  rw [ae_restrict_iff' hSm, ae_iff, P.phaseMeasure_apply]
  have hbad_union : (Measure.count.prod volume) (⋃ c : Sq, {c} ×ˢ Bad c) = 0 :=
    measure_iUnion_null fun c ↦ by
      rw [Measure.prod_prod, Measure.count_singleton, one_mul, hBad_null c]
  refine measure_mono_null (fun x ⟨p, hp, hpx⟩ ↦ ?_) hbad_union
  rcases not_imp.mp hp with ⟨hpS, hpR⟩
  refine mem_iUnion.mpr ⟨p.1.1, ?_⟩
  rw [← hpx]
  exact ⟨rfl, by_contra fun hb ↦ hpR (hS_good p hpS hb)⟩

end LebesgueDensityAndRecurrence

end Papers.arxiv_2404_00078
