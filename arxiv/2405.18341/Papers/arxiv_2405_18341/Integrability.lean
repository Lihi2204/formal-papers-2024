module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.LebesgueEquivalence
public import Papers.arxiv_2405_18341.SaltusDecomposition

import Mathlib.Analysis.Real.Cardinality
import Papers.arxiv_2405_18341.ConvergenceAndSaltus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# BV Integrands, Endpoint Normalization, and the RDS-Lebesgue Criterion

This module formalizes Section 7 integrability theorems from David Cruz-Uribe, OFS and Jacob
Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard
Lean axioms: `BV` integrands in `RDS_α[a, b]`, left/right-continuous integrator normalizations
with an endpoint jump counterexample, and the full RDS-Lebesgue integrability criterion via
`G(Pα)` and `G(Nα)`.

## Main declarations

* `Papers.arxiv_2405_18341.rdsIntegrableOn_of_boundedVariationOn`: `BV[a, b] ⊆ RDS_α[a, b]`.
* `Papers.arxiv_2405_18341.wlogLeftContinuity_counterexample`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_left`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_right`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left_endpoints`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_left_endpoints`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right_endpoints`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_right_endpoints`: endpoint
  counterexample and sharp left/right-continuous integrator normalizations.
* `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart_of_monotoneOn`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart`: full
  RDS-Lebesgue criterion.

## Source correspondence

* Section 7, `\label{thm:BVinRDS}`: `rdsIntegrableOn_of_boundedVariationOn`.
* Section 7, `\label{eqn:wlog1}`:
  `wlogLeftContinuity_counterexample` and sharp left/right-continuous normalizations.
* Section 7, `\label{thm:RDSLebcrit}`:
  `rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart_of_monotoneOn`,
  `rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart`.

## Formalization Notes

* Statement discrepancy in `\label{cor:WLOGleftcontinuity}` (lines 1363–1371): when `α` has a
  right-hand jump at `a`, `β(a) = β(a-)` need not equal `α(a)`, altering `μ_α({a})` (witnessed by
  `wlogLeftContinuity_counterexample` on `[0, 1]` with `α = H_0`, `β = 1`, `f = 1`). Adding
  `β a = α a` (symmetrically `β b = α b`) or endpoint continuity restores the conclusion.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open MeasureTheory Filter Set
open scoped MeasureTheory Topology ENNReal NNReal

private lemma bvOn_of_monoOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

/-! ### Bounded-variation integrands are RDS-integrable -/

/-- Every finite partial sum of a saltus function on `[a, b]` (`a < b`) is a step function. -/
theorem isStepFun_partialSum {a b : ℝ} (hab : a < b) (S : SaltusSet a b)
    (F : Finset S.pts) (c : ℝ) : IsStepFun a b (S.partialSum F c) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (isStepFun_const hab 0).congr fun x _ ↦ (S.partialSum_empty c x).symm
  | @insert p F hp ih =>
    exact (((isStepFun_heavisideFun_sub hab c p.1).const_mul (S.weight p)).add ih).congr
      fun x _ ↦ by simp [SaltusSet.partialSum_def, Finset.sum_insert hp]
private lemma rdsIntegrableOn_saltusFun_integrand {a b : ℝ} (hab : a < b) (S : SaltusSet a b)
    (c : ℝ) {α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b)) :
    RDSIntegrableOn (S.saltusFun c) α a b :=
  rdsIntegrableOn_of_tendstoUniformlyOn
    (fun n ↦ ((isStepFun_partialSum hab S (S.approxFinset n) c).congr
      (fun x _ ↦ (S.approxFun_def c n x).symm)).rdsIntegrableOn hα)
    (S.tendstoUniformlyOn_approxFun c)
/-- Every function of bounded variation on `[a, b]` (`a < b`) belongs to `RDS_α[a, b]` for any
`α ∈ BV[a, b]`. -/
theorem rdsIntegrableOn_of_boundedVariationOn {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b := by
  have hG := rdsIntegrableOn_of_continuousOn hab (continuousOn_continuousPart hf) hα
  have hL : RDSIntegrableOn (leftSaltus a b f) α a b := by
    rw [leftSaltus_def]; exact rdsIntegrableOn_saltusFun_integrand hab (leftSaltusSet a b f) 0 hα
  have hR : RDSIntegrableOn (rightSaltus a b f) α a b := by
    rw [rightSaltus_def]; exact rdsIntegrableOn_saltusFun_integrand hab (rightSaltusSet a b f) 1 hα
  exact ((hG.add hL).add hR).congr (fun x _ ↦ (saltus_decomposition_eq a b f x).symm)
    (Set.eqOn_refl α _)

/-! ### Left/right-continuous integrator normalization and endpoint counterexample -/

/-- Counterexample on `[0, 1]` with `α = heavisideFun 0`, `β = 1`, and `f = 1`: `α` is continuous
at `1`, agrees with `β` outside `discontSet 0 1 α`, and `β` is left-continuous on `[0, 1]`, yet
`rdsIntegral 0 1 1 α = 1 ≠ 0 = rdsIntegral 0 1 1 β` due to the right-jump of `α` at `0`. -/
theorem wlogLeftContinuity_counterexample :
    BoundedVariationOn (heavisideFun 0) (Set.Icc 0 1) ∧
    BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) ∧
    ContinuousWithinAt (heavisideFun 0) (Set.Icc 0 1) 1 ∧
    (∀ x ∈ Set.Icc 0 1 \ discontSet 0 1 (heavisideFun 0), heavisideFun 0 x = (1 : ℝ)) ∧
    (∀ x ∈ Set.Icc 0 1, (1 : ℝ) = leftLimIcc 0 1 (fun _ ↦ (1 : ℝ)) x) ∧
    RDSIntegrableOn (fun _ ↦ (1 : ℝ)) (heavisideFun 0) 0 1 ∧
    RDSIntegrableOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 1 ∧
    rdsIntegral 0 1 (fun _ ↦ (1 : ℝ)) (heavisideFun 0) = 1 ∧
    rdsIntegral 0 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
  have hsub : (fun y : ℝ ↦ heavisideFun 0 (y - 0)) = heavisideFun 0 := by ext y; simp
  have hbv0 : BoundedVariationOn (heavisideFun 0) (Set.Icc 0 1) :=
    hsub ▸ boundedVariationOn_heavisideFun_sub 0 0 0 1
  have hbv1 : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) :=
    bvOn_of_monoOn_Icc monotoneOn_const
  have hstep : IsStepFun 0 1 (fun _ : ℝ ↦ (1 : ℝ)) := isStepFun_const zero_lt_one 1
  refine ⟨hbv0, hbv1,
    hsub ▸ (continuousAt_heavisideFun_sub_of_ne (c := 0) (x₀ := 0) (x := 1)
      one_ne_zero).continuousWithinAt,
    ?_, fun x _ ↦ (leftLimIcc_const 0 1 1 x).symm,
    hstep.rdsIntegrableOn hbv0, hstep.rdsIntegrableOn hbv1, ?_, rdsIntegral_integrator_const ..⟩
  · intro x hx
    rcases hx.1.1.eq_or_lt with rfl | hpos
    · exfalso
      have hcont : ContinuousWithinAt (heavisideFun 0) (Set.Icc 0 1) 0 :=
        Classical.byContradiction fun hnc ↦ hx.2 ⟨hx.1, hnc⟩
      have hr := ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hbv0 hx.1).mp hcont).2
      have hr1 : rightLimIcc 0 1 (heavisideFun 0) 0 = 1 :=
        hsub ▸ rightLimIcc_heavisideFun_sub_left zero_lt_one 0
      rw [hr1, heavisideFun_zero] at hr; norm_num at hr
    · exact heavisideFun_of_pos hpos
  · rw [← rdsStepIntegral_eq_rdsIntegral hbv0 hstep,
      rdsStepIntegral_const_eq_mul_sub zero_lt_one hbv0 1, heavisideFun_of_pos zero_lt_one,
      heavisideFun_zero]; ring

private lemma ioo_diff_countable_nonempty {u v : ℝ} {D : Set ℝ} (huv : u < v) (hD : D.Countable) :
    (Set.Ioo u v \ D).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  linarith [Cardinal.Real.Ioo_countable_iff.mp (hD.mono hemp)]
private lemma countable_discontSet {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) : (discontSet a b α).Countable := by
  rw [discontSet_def]; exact countable_not_continuousWithinAt_Icc hα
private lemma leftLimIcc_eq_of_eqOn_compl_discontSet {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    leftLimIcc a b α x = leftLimIcc a b β x := by
  refine tendsto_nhds_unique_of_frequently_eq (tendsto_leftLimIcc_of_mem_Ioc hα hx)
    (tendsto_leftLimIcc_of_mem_Ioc hβ hx) fun hne ↦ ?_
  obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp hne
  obtain ⟨y, hy_ioo, hy_nd⟩ := ioo_diff_countable_nonempty
    (max_lt hx.1 (by linarith) : max a (x - δ) < x) (countable_discontSet hα)
  have hy_ball : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right a (x - δ), hy_ioo.1], by linarith [hy_ioo.2]⟩
  have hy_ico : y ∈ Set.Ico a x := ⟨(le_max_left a (x - δ)).trans hy_ioo.1.le, hy_ioo.2⟩
  exact hball ⟨hy_ball, hy_ico⟩ (hEq y ⟨⟨hy_ico.1, hy_ico.2.le.trans hx.2⟩, hy_nd⟩)
private lemma rightLimIcc_eq_of_eqOn_compl_discontSet {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    rightLimIcc a b α x = rightLimIcc a b β x := by
  refine tendsto_nhds_unique_of_frequently_eq (tendsto_rightLimIcc_of_mem_Ico hα hx)
    (tendsto_rightLimIcc_of_mem_Ico hβ hx) fun hne ↦ ?_
  obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp hne
  obtain ⟨y, hy_ioo, hy_nd⟩ := ioo_diff_countable_nonempty
    (lt_min hx.2 (by linarith) : x < min b (x + δ)) (countable_discontSet hα)
  have hy_ball : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy_ioo.1], by linarith [min_le_right b (x + δ), hy_ioo.2]⟩
  have hy_ioc : y ∈ Set.Ioc x b := ⟨hy_ioo.1, hy_ioo.2.le.trans (min_le_left b (x + δ))⟩
  exact hball ⟨hy_ball, hy_ioc⟩ (hEq y ⟨⟨hx.1.trans hy_ioc.1.le, hy_ioc.2⟩, hy_nd⟩)
private lemma saltusFun_one_sub_zero_eq {a b : ℝ} (S : SaltusSet a b) (w : ℝ → ℝ)
    (hw_mem : ∀ p : S.pts, S.weight p = w p.1)
    (hw_notMem : ∀ x ∈ Set.Icc a b, x ∉ S.pts → w x = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    S.saltusFun 1 x - S.saltusFun 0 x = w x := by
  rw [S.saltusFun_one_sub_saltusFun_zero x]
  by_cases hxp : x ∈ S.pts
  · have heq : (fun p : S.pts ↦ if p.1 = x then S.weight p else 0) =
        fun p : S.pts ↦ if p = ⟨x, hxp⟩ then S.weight p else 0 := by ext p; simp [Subtype.ext_iff]
    rw [heq, tsum_ite_eq, hw_mem ⟨x, hxp⟩]
  · rw [(tsum_congr fun p : S.pts ↦ by simp [show p.1 ≠ x from fun h ↦ hxp (h ▸ p.2)]).trans
      tsum_zero, hw_notMem x hx hxp]
private lemma rdsIntegrableOn_and_zero_of_saltusFun_diff {a b : ℝ} (hab : a < b) {S : SaltusSet a b}
    (hred1 : S.IsReduced 1) (hred0 : S.IsReduced 0) {f γ : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hEq : Set.EqOn (S.saltusFun 1 - S.saltusFun 0) γ (Set.Icc a b)) :
    RDSIntegrableOn f γ a b ∧ rdsIntegral a b f γ = 0 := by
  have hi1 := S.rdsIntegrableOn_saltusFun hab hred1 hf
  have hi0 := S.rdsIntegrableOn_saltusFun hab hred0 hf
  refine ⟨(hi1.integrator_sub hi0).congr (Set.eqOn_refl f _) hEq, ?_⟩
  rw [← rdsIntegral_congr (Set.eqOn_refl f _) hEq, rdsIntegral_integrator_sub hi1 hi0,
    S.rdsIntegral_saltusFun hab hred1 hf, S.rdsIntegral_saltusFun hab hred0 hf, sub_self]
private lemma rdsIntegrableOn_and_zero_diff_left {a b : ℝ} (hab : a < b) {f α β : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b))
    (hβ : BoundedVariationOn β (Set.Icc a b)) (hb : ContinuousWithinAt α (Set.Icc a b) b)
    (ha : β a = α a) (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hleft : ∀ x ∈ discontSet a b α, β x = leftLimIcc a b β x) :
    RDSIntegrableOn f (α - β) a b ∧ rdsIntegral a b f (α - β) = 0 := by
  let R := rightSaltusSet a b α
  have hred0 : R.IsReduced 0 := by
    rw [SaltusSet.isReduced_iff]; right; refine ⟨rfl, fun p hp ↦ ?_⟩
    have hbR : b ∈ R.pts := Set.mem_of_eq_of_mem hp.symm p.2
    rw [pts_rightSaltusSet hα] at hbR
    have hbl :=
      ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα ⟨hab.le, le_rfl⟩).mp hb).1
    exact hbR.2 (by linarith)
  refine rdsIntegrableOn_and_zero_of_saltusFun_diff hab (isReduced_rightSaltusSet a b α) hred0 hf
    fun x hx ↦ ?_
  simp only [Pi.sub_apply]
  rw [saltusFun_one_sub_zero_eq R (fun z ↦ α z - leftLimIcc a b α z) (weight_rightSaltusSet a b α)
    (fun z hz hzn ↦ by rw [pts_rightSaltusSet hα] at hzn; exact not_not.mp fun h ↦ hzn ⟨hz, h⟩) hx]
  rcases hx.1.eq_or_lt with rfl | hgt
  · rw [leftLimIcc_left hab.le α, ha, sub_self]
  · by_cases hxd : x ∈ discontSet a b α
    · rw [hleft x hxd, leftLimIcc_eq_of_eqOn_compl_discontSet hα hβ hEq ⟨hgt, hx.2⟩]
    · have hcont : ContinuousWithinAt α (Set.Icc a b) x :=
        Classical.byContradiction fun hnc ↦ hxd ⟨hx, hnc⟩
      rw [((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα hx).mp hcont).1,
        hEq x ⟨hx, hxd⟩, sub_self]
private lemma rdsIntegrableOn_and_zero_diff_right {a b : ℝ} (hab : a < b) {f α β : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b))
    (hβ : BoundedVariationOn β (Set.Icc a b)) (ha : ContinuousWithinAt α (Set.Icc a b) a)
    (hb : β b = α b) (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hright : ∀ x ∈ discontSet a b α, β x = rightLimIcc a b β x) :
    RDSIntegrableOn f (β - α) a b ∧ rdsIntegral a b f (β - α) = 0 := by
  let L := leftSaltusSet a b α
  have hred1 : L.IsReduced 1 := by
    rw [SaltusSet.isReduced_iff]; left; refine ⟨rfl, fun p hp ↦ ?_⟩
    have haL : a ∈ L.pts := Set.mem_of_eq_of_mem hp.symm p.2
    rw [pts_leftSaltusSet hα] at haL
    have har :=
      ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα ⟨le_rfl, hab.le⟩).mp ha).2
    exact haL.2 (by linarith)
  refine rdsIntegrableOn_and_zero_of_saltusFun_diff hab hred1 (isReduced_leftSaltusSet a b α) hf
    fun x hx ↦ ?_
  simp only [Pi.sub_apply]
  rw [saltusFun_one_sub_zero_eq L (fun z ↦ rightLimIcc a b α z - α z) (weight_leftSaltusSet a b α)
    (fun z hz hzn ↦ by rw [pts_leftSaltusSet hα] at hzn; exact not_not.mp fun h ↦ hzn ⟨hz, h⟩) hx]
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [rightLimIcc_right hab.le α, hb, sub_self]
  · by_cases hxd : x ∈ discontSet a b α
    · rw [hright x hxd, rightLimIcc_eq_of_eqOn_compl_discontSet hα hβ hEq ⟨hx.1, hlt⟩]
    · have hcont : ContinuousWithinAt α (Set.Icc a b) x :=
        Classical.byContradiction fun hnc ↦ hxd ⟨hx, hnc⟩
      rw [((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα hx).mp hcont).2,
        hEq x ⟨hx, hxd⟩, sub_self]

/-- Left-continuous integrator normalization: if `α, β ∈ BV[a, b]`, `α` is continuous within
`[a, b]` at `b`, `β a = α a`, `α` and `β` agree outside `discontSet a b α`, and `β` is
left-continuous at every discontinuity of `α`, then `RDSIntegrableOn f α a b` iff
`RDSIntegrableOn f β a b`. -/
theorem rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hb : ContinuousWithinAt α (Set.Icc a b) b) (ha : β a = α a)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hleft : ∀ x ∈ discontSet a b α, β x = leftLimIcc a b β x) :
    RDSIntegrableOn f α a b ↔ RDSIntegrableOn f β a b :=
  ⟨fun hfα ↦ (hfα.integrator_sub (rdsIntegrableOn_and_zero_diff_left hfα.lt_endpoints
      hfα.isBounded_image hα hβ hb ha hEq hleft).1).congr (Set.eqOn_refl f _) fun _ _ ↦ by simp,
    fun hfβ ↦ (hfβ.integrator_add (rdsIntegrableOn_and_zero_diff_left hfβ.lt_endpoints
      hfβ.isBounded_image hα hβ hb ha hEq hleft).1).congr (Set.eqOn_refl f _) fun _ _ ↦ by simp⟩
/-- Left-continuous integrator normalization of `rdsIntegral` for `f ∈ RDS_α[a, b]`. -/
theorem rdsIntegral_eq_of_eqOn_compl_discontSet_left {a b : ℝ} {f α β : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hb : ContinuousWithinAt α (Set.Icc a b) b) (ha : β a = α a)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hleft : ∀ x ∈ discontSet a b α, β x = leftLimIcc a b β x) :
    rdsIntegral a b f α = rdsIntegral a b f β := by
  have hd := rdsIntegrableOn_and_zero_diff_left hf.lt_endpoints hf.isBounded_image
    hf.boundedVariationOn hβ hb ha hEq hleft
  have hfβ := (rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left hf.boundedVariationOn hβ hb ha
    hEq hleft).mp hf
  linarith [rdsIntegral_integrator_sub hf hfβ, hd.2]
/-- Right-continuous integrator normalization: if `α, β ∈ BV[a, b]`, `α` is continuous within
`[a, b]` at `a`, `β b = α b`, `α` and `β` agree outside `discontSet a b α`, and `β` is
right-continuous at every discontinuity of `α`, then `RDSIntegrableOn f α a b` iff
`RDSIntegrableOn f β a b`. -/
theorem rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ha : ContinuousWithinAt α (Set.Icc a b) a) (hb : β b = α b)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hright : ∀ x ∈ discontSet a b α, β x = rightLimIcc a b β x) :
    RDSIntegrableOn f α a b ↔ RDSIntegrableOn f β a b :=
  ⟨fun hfα ↦ (hfα.integrator_add (rdsIntegrableOn_and_zero_diff_right hfα.lt_endpoints
      hfα.isBounded_image hα hβ ha hb hEq hright).1).congr (Set.eqOn_refl f _) fun _ _ ↦ by simp,
    fun hfβ ↦ (hfβ.integrator_sub (rdsIntegrableOn_and_zero_diff_right hfβ.lt_endpoints
      hfβ.isBounded_image hα hβ ha hb hEq hright).1).congr (Set.eqOn_refl f _) fun _ _ ↦ by simp⟩
/-- Right-continuous integrator normalization of `rdsIntegral` for `f ∈ RDS_α[a, b]`. -/
theorem rdsIntegral_eq_of_eqOn_compl_discontSet_right {a b : ℝ} {f α β : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ha : ContinuousWithinAt α (Set.Icc a b) a) (hb : β b = α b)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hright : ∀ x ∈ discontSet a b α, β x = rightLimIcc a b β x) :
    rdsIntegral a b f α = rdsIntegral a b f β := by
  have hd := rdsIntegrableOn_and_zero_diff_right hf.lt_endpoints hf.isBounded_image
    hf.boundedVariationOn hβ ha hb hEq hright
  have hfβ := (rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right hf.boundedVariationOn hβ ha hb
    hEq hright).mp hf
  linarith [rdsIntegral_integrator_sub hfβ hf, hd.2]
/-- Left-continuous integrator normalization when `α` is continuous at both endpoints. -/
theorem rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left_endpoints {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ha : ContinuousWithinAt α (Set.Icc a b) a) (hb : ContinuousWithinAt α (Set.Icc a b) b)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hleft : ∀ x ∈ discontSet a b α, β x = leftLimIcc a b β x) :
    RDSIntegrableOn f α a b ↔ RDSIntegrableOn f β a b :=
  ⟨fun hfα ↦ (rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left hα hβ hb
      (hEq a ⟨⟨le_rfl, hfα.lt_endpoints.le⟩, fun hd ↦ hd.2 ha⟩).symm hEq hleft).mp hfα,
    fun hfβ ↦ (rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left hα hβ hb
      (hEq a ⟨⟨le_rfl, hfβ.lt_endpoints.le⟩, fun hd ↦ hd.2 ha⟩).symm hEq hleft).mpr hfβ⟩
/-- Left-continuous normalization of `rdsIntegral` when `α` is continuous at both endpoints. -/
theorem rdsIntegral_eq_of_eqOn_compl_discontSet_left_endpoints {a b : ℝ} {f α β : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ha : ContinuousWithinAt α (Set.Icc a b) a) (hb : ContinuousWithinAt α (Set.Icc a b) b)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hleft : ∀ x ∈ discontSet a b α, β x = leftLimIcc a b β x) :
    rdsIntegral a b f α = rdsIntegral a b f β :=
  rdsIntegral_eq_of_eqOn_compl_discontSet_left hf hβ hb
    (hEq a ⟨⟨le_rfl, hf.lt_endpoints.le⟩, fun hd ↦ hd.2 ha⟩).symm hEq hleft
/-- Right-continuous integrator normalization when `α` is continuous at both endpoints. -/
theorem rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right_endpoints {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ha : ContinuousWithinAt α (Set.Icc a b) a) (hb : ContinuousWithinAt α (Set.Icc a b) b)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hright : ∀ x ∈ discontSet a b α, β x = rightLimIcc a b β x) :
    RDSIntegrableOn f α a b ↔ RDSIntegrableOn f β a b :=
  ⟨fun hfα ↦ (rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right hα hβ ha
      (hEq b ⟨⟨hfα.lt_endpoints.le, le_rfl⟩, fun hd ↦ hd.2 hb⟩).symm hEq hright).mp hfα,
    fun hfβ ↦ (rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right hα hβ ha
      (hEq b ⟨⟨hfβ.lt_endpoints.le, le_rfl⟩, fun hd ↦ hd.2 hb⟩).symm hEq hright).mpr hfβ⟩
/-- Right-continuous normalization of `rdsIntegral` when `α` is continuous at both endpoints. -/
theorem rdsIntegral_eq_of_eqOn_compl_discontSet_right_endpoints {a b : ℝ} {f α β : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ha : ContinuousWithinAt α (Set.Icc a b) a) (hb : ContinuousWithinAt α (Set.Icc a b) b)
    (hEq : ∀ x ∈ Set.Icc a b \ discontSet a b α, α x = β x)
    (hright : ∀ x ∈ discontSet a b α, β x = rightLimIcc a b β x) :
    rdsIntegral a b f α = rdsIntegral a b f β :=
  rdsIntegral_eq_of_eqOn_compl_discontSet_right hf hβ ha
    (hEq b ⟨⟨hf.lt_endpoints.le, le_rfl⟩, fun hd ↦ hd.2 hb⟩).symm hEq hright

/-! ### Full Ross-Darboux-Stieltjes Lebesgue integrability criterion -/

/-- Monotone RDS-Lebesgue integrability criterion: when `a < b`, `α` is monotone on `[a, b]`, and
`f` is bounded on `[a, b]`, `f` belongs to `RDS_α[a, b]` iff `discontSet a b f` has
`continuousPart a b α`-measure zero. -/
theorem rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart_of_monotoneOn {a b : ℝ}
    (hab : a < b) {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔
      HasAlphaMeasureZero a b (continuousPart a b α) (discontSet a b f) := by
  have hbv := bvOn_of_monoOn_Icc hα
  exact (rdsIntegrableOn_iff_continuousPart hbv).trans
    (rdsIntegrableOn_iff_hasAlphaMeasureZero_of_continuousOn hab (monotoneOn_continuousPart hα)
      (continuousOn_continuousPart hbv) hf)
/-- Full RDS-Lebesgue integrability criterion: when `a < b`, `α ∈ BV[a, b]`, and `f` is bounded on
`[a, b]`, `f` belongs to `RDS_α[a, b]` iff `discontSet a b f` has measure zero with respect to the
continuous saltus parts of both `posVariationFun a b α` and `negVariationFun a b α`. -/
theorem rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart {a b : ℝ} (hab : a < b)
    {f α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔
      HasAlphaMeasureZero a b (continuousPart a b (posVariationFun a b α)) (discontSet a b f) ∧
        HasAlphaMeasureZero a b (continuousPart a b (negVariationFun a b α))
          (discontSet a b f) := by
  rw [rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα,
    rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart_of_monotoneOn hab
      (monotoneOn_posVariationFun hab.le hα) hf,
    rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart_of_monotoneOn hab
      (monotoneOn_negVariationFun hab.le hα) hf]


end Papers.arxiv_2405_18341
