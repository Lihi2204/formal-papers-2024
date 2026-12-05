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

public import Papers.arxiv_2405_18341.Integrability

import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Papers.arxiv_2405_18341.ConvergenceAndSaltus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Generalized Integration by Parts for the Ross-Darboux-Stieltjes Integral

This module defines the balanced-jump correction term `ibpCorrection`, proves its symmetry,
vanishing at balanced jumps, saltus splitting, and absolute summability, establishes continuous,
cross, and saltus integration by parts, proves full integration by parts for `α, β ∈ BV[a, b]`,
and constructs a concrete non-degenerate witness, following Section 7 of David Cruz-Uribe, OFS
and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.ibpCorrection`, `Papers.arxiv_2405_18341.ibpCorrection_comm`,
  `Papers.arxiv_2405_18341.ibpCorrection_eq_zero_of_balanced`,
  `Papers.arxiv_2405_18341.ibpCorrection_eq_leftSaltus_add_rightSaltus`,
  `Papers.arxiv_2405_18341.summable_ibpCorrection`: jump correction term and summability.
* `Papers.arxiv_2405_18341.rdsIntegral_ibp_continuous`,
  `Papers.arxiv_2405_18341.rdsIntegral_ibp_continuous_saltus`,
  `Papers.arxiv_2405_18341.rdsIntegral_ibp_saltus`,
  `Papers.arxiv_2405_18341.rdsIntegral_integration_by_parts`,
  `Papers.arxiv_2405_18341.ibp_nondegenerate_witness`: integration by parts on `BV[a, b]`.

## Source correspondence

* Section 7, `\label{lem:IBPsaltus}`: `ibpCorrection`, `ibpCorrection_def`,
  `ibpCorrection_comm`, `ibpCorrection_eq_zero_of_balanced`,
  `ibpCorrection_eq_leftSaltus_add_rightSaltus`, `summable_ibpCorrection`,
  `rdsIntegral_ibp_continuous`, `rdsIntegral_ibp_continuous_saltus`, `rdsIntegral_ibp_saltus`,
  `rdsIntegral_integration_by_parts`, `ibp_nondegenerate_witness`.

## Formalization Notes

None.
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


/-! ### Integration by parts -/

/-- Common-discontinuity jump correction term `A_{α, β}(t)` in the integration-by-parts formula on
`[a, b]`. -/
def ibpCorrection (a b : ℝ) (α β : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α t - (rightLimIcc a b α t + leftLimIcc a b α t) / 2) * alphaLengthSingleton a b β t +
    (β t - (rightLimIcc a b β t + leftLimIcc a b β t) / 2) * alphaLengthSingleton a b α t
theorem ibpCorrection_def (a b : ℝ) (α β : ℝ → ℝ) (t : ℝ) :
    ibpCorrection a b α β t =
      (α t - (rightLimIcc a b α t + leftLimIcc a b α t) / 2) * alphaLengthSingleton a b β t +
        (β t - (rightLimIcc a b β t + leftLimIcc a b β t) / 2) * alphaLengthSingleton a b α t := rfl
/-- Symmetry `A_{α, β}(t) = A_{β, α}(t)` of the integration-by-parts correction term. -/
theorem ibpCorrection_comm (a b : ℝ) (α β : ℝ → ℝ) (t : ℝ) :
    ibpCorrection a b α β t = ibpCorrection a b β α t := add_comm _ _
private lemma ibpCorrection_eq_sub_mul (a b : ℝ) (α β : ℝ → ℝ) (t : ℝ) :
    ibpCorrection a b α β t =
      (α t - leftLimIcc a b α t) * (β t - leftLimIcc a b β t) -
        (rightLimIcc a b α t - α t) * (rightLimIcc a b β t - β t) := by
  rw [ibpCorrection_def, alphaLengthSingleton_def, alphaLengthSingleton_def]; ring
private lemma ibpCorrection_congr {a b : ℝ} (hab : a ≤ b) {α α' β β' : ℝ → ℝ}
    (hα : Set.EqOn α α' (Set.Icc a b)) (hβ : Set.EqOn β β' (Set.Icc a b)) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : ibpCorrection a b α β t = ibpCorrection a b α' β' t := by
  rw [ibpCorrection_def, ibpCorrection_def, hα ht, hβ ht, leftLimIcc_congr hab hα,
    rightLimIcc_congr hab hα, leftLimIcc_congr hab hβ, rightLimIcc_congr hab hβ,
    alphaLengthSingleton_congr hab hα, alphaLengthSingleton_congr hab hβ]
/-- If both `α` and `β` have balanced one-sided limits at `t`, then `ibpCorrection` vanishes. -/
theorem ibpCorrection_eq_zero_of_balanced {a b t : ℝ} {α β : ℝ → ℝ}
    (hα : α t = (leftLimIcc a b α t + rightLimIcc a b α t) / 2)
    (hβ : β t = (leftLimIcc a b β t + rightLimIcc a b β t) / 2) :
    ibpCorrection a b α β t = 0 := by
  rw [ibpCorrection_def, hα, hβ]; ring
/-- Decomposition of `ibpCorrection` into the left- and right-saltus correction terms at any point
`t ∈ [a, b]` for `α, β ∈ BV[a, b]`. -/
theorem ibpCorrection_eq_leftSaltus_add_rightSaltus {a b t : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) :
    ibpCorrection a b α β t =
      ibpCorrection a b (leftSaltus a b α) (leftSaltus a b β) t +
        ibpCorrection a b (rightSaltus a b α) (rightSaltus a b β) t := by
  rw [ibpCorrection_eq_sub_mul, ibpCorrection_eq_sub_mul, ibpCorrection_eq_sub_mul,
    leftLimIcc_leftSaltus ht α, leftLimIcc_leftSaltus ht β,
    rightLimIcc_sub_leftSaltus hα ht, rightLimIcc_sub_leftSaltus hβ ht,
    rightLimIcc_rightSaltus ht α, rightLimIcc_rightSaltus ht β,
    rightSaltus_sub_leftLimIcc hα ht, rightSaltus_sub_leftLimIcc hβ ht]
  ring

private lemma ibpCorrection_eq_zero_of_notMem_inter {a b t : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hnot : t ∉ discontSet a b α ∩ discontSet a b β) :
    ibpCorrection a b α β t = 0 := by
  rw [ibpCorrection_eq_sub_mul]
  by_cases hαt : t ∈ discontSet a b α
  · have hcβ : ContinuousWithinAt β (Set.Icc a b) t :=
      Classical.byContradiction fun hnc ↦ hnot ⟨hαt, ht, hnc⟩
    obtain ⟨hl, hr⟩ := (continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hβ ht).mp hcβ
    rw [hl, hr]; ring
  · have hcα : ContinuousWithinAt α (Set.Icc a b) t :=
      Classical.byContradiction fun hnc ↦ hαt ⟨ht, hnc⟩
    obtain ⟨hl, hr⟩ := (continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα ht).mp hcα
    rw [hl, hr]; ring
private lemma abs_iccExtendFun_le_bvSupNorm {a b : ℝ} (hab : a ≤ b) {β : ℝ → ℝ}
    (hβ : BoundedVariationOn β (Set.Icc a b)) (y : ℝ) :
    |iccExtendFun a b β y| ≤ bvSupNorm a b β := by
  rcases lt_or_ge y a with hya | hay
  · rw [iccExtendFun_of_lt_left β hya]; exact abs_le_bvSupNorm hβ ⟨le_rfl, hab⟩
  · rcases le_or_gt y b with hyb | hby
    · rw [iccExtendFun_of_mem_Icc β ⟨hay, hyb⟩]; exact abs_le_bvSupNorm hβ ⟨hay, hyb⟩
    · rw [iccExtendFun_of_gt_right hab β hby]; exact abs_le_bvSupNorm hβ ⟨hab, le_rfl⟩
private lemma summable_indicator_abs_of_ne_zero {s : Set ℝ} {w : ℝ → ℝ}
    (h : Summable fun p : {x ∈ s | w x ≠ 0} ↦ |w p.1|) :
    Summable (s.indicator fun x ↦ |w x|) := by
  let t : Set ℝ := {x ∈ s | w x ≠ 0}
  refine ((summable_subtype_iff_indicator (f := fun x ↦ |w x|) (s := t)).mp h).congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · by_cases hw : w x = 0
    · rw [Set.indicator_of_notMem (fun hm : x ∈ t ↦ hm.2 hw), Set.indicator_of_mem hx, hw, abs_zero]
    · rw [Set.indicator_of_mem (⟨hx, hw⟩ : x ∈ t), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (fun hm : x ∈ t ↦ hx hm.1), Set.indicator_of_notMem hx]
private lemma summable_indicator_ibpCorrection {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) :
    Summable ((Set.Icc a b).indicator (ibpCorrection a b α β)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty hba.not_ge, Set.indicator_empty]; exact summable_zero
  · have hsL := summable_indicator_abs_of_ne_zero (summable_abs_sub_leftLimIcc hα)
    have hsR := summable_indicator_abs_of_ne_zero (summable_abs_rightLimIcc_sub hα)
    let M := 2 * bvSupNorm a b β
    refine Summable.of_norm_bounded ((hsL.add hsR).mul_left M) fun t ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Set.indicator_of_mem ht, ibpCorrection_eq_sub_mul]
      have hbt : |β t| ≤ bvSupNorm a b β := abs_le_bvSupNorm hβ ht
      have hbl : |leftLimIcc a b β t| ≤ bvSupNorm a b β :=
        le_of_tendsto (tendsto_iccExtendFun_leftLimIcc hab hβ t).abs
          (Eventually.of_forall fun y ↦ abs_iccExtendFun_le_bvSupNorm hab hβ y)
      have hbr : |rightLimIcc a b β t| ≤ bvSupNorm a b β :=
        le_of_tendsto (tendsto_iccExtendFun_rightLimIcc hab hβ t).abs
          (Eventually.of_forall fun y ↦ abs_iccExtendFun_le_bvSupNorm hab hβ y)
      have hd1 := mul_le_mul_of_nonneg_left ((abs_sub (β t) (leftLimIcc a b β t)).trans
        (by linarith : |β t| + |leftLimIcc a b β t| ≤ M)) (abs_nonneg (α t - leftLimIcc a b α t))
      have hd2 := mul_le_mul_of_nonneg_left ((abs_sub (rightLimIcc a b β t) (β t)).trans
        (by linarith : |rightLimIcc a b β t| + |β t| ≤ M)) (abs_nonneg (rightLimIcc a b α t - α t))
      have htri : |(α t - leftLimIcc a b α t) * (β t - leftLimIcc a b β t) -
          (rightLimIcc a b α t - α t) * (rightLimIcc a b β t - β t)| ≤
          |α t - leftLimIcc a b α t| * |β t - leftLimIcc a b β t| +
            |rightLimIcc a b α t - α t| * |rightLimIcc a b β t - β t| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      linarith
    · simp [ht]
/-- Summability of the integration-by-parts jump correction series over the common discontinuities
of `α, β ∈ BV[a, b]`. -/
theorem summable_ibpCorrection {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) :
    Summable fun t : ↑(discontSet a b α ∩ discontSet a b β) ↦ ibpCorrection a b α β t := by
  refine (summable_subtype_iff_indicator (f := ibpCorrection a b α β)
    (s := discontSet a b α ∩ discontSet a b β)).mpr
    ((summable_indicator_ibpCorrection hα hβ).congr fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc a b
  · by_cases hmem : t ∈ discontSet a b α ∩ discontSet a b β
    · simp [ht, hmem]
    · simp [ht, hmem, ibpCorrection_eq_zero_of_notMem_inter hα hβ ht hmem]
  · simp [ht, show t ∉ discontSet a b α ∩ discontSet a b β from
      fun h ↦ ht (discontSet_subset_Icc a b α h.1)]
private lemma tsum_ibpCorrection_eq_indicator {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) :
    (∑' t : ↑(discontSet a b α ∩ discontSet a b β), ibpCorrection a b α β t) =
      ∑' t : ℝ, (Set.Icc a b).indicator (ibpCorrection a b α β) t := by
  let g := (Set.Icc a b).indicator (ibpCorrection a b α β)
  have hsupp : Function.support g ⊆ discontSet a b α ∩ discontSet a b β := fun t ht ↦ by
    rw [Function.mem_support] at ht
    by_cases hIcc : t ∈ Set.Icc a b
    · simp only [g, Set.indicator_of_mem hIcc] at ht
      by_contra hnot; exact ht (ibpCorrection_eq_zero_of_notMem_inter hα hβ hIcc hnot)
    · simp [g, hIcc] at ht
  exact (tsum_congr fun p ↦ (Set.indicator_of_mem (discontSet_subset_Icc a b α p.2.1) _).symm).trans
    (tsum_subtype_eq_of_support_subset hsupp)

/-- Integration by parts for continuous functions of bounded variation on `[a, b]` (`a < b`). -/
theorem rdsIntegral_ibp_continuous {a b : ℝ} (hab : a < b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hcα : ContinuousOn α (Set.Icc a b)) (hcβ : ContinuousOn β (Set.Icc a b)) :
    rdsIntegral a b α β + rdsIntegral a b β α = α b * β b - α a * β a := by
  have hiαβ := rdsIntegrableOn_of_continuousOn hab hcα hβ
  have hiβα := rdsIntegrableOn_of_continuousOn hab hcβ hα
  let A := iccExtendFun a b α; let B := iccExtendFun a b β
  have hA := boundedVariationOn_iccExtendFun hab.le hα
  have hB := boundedVariationOn_iccExtendFun hab.le hβ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hL_flip : L.flip = L := by ext; simp [L]
  have hL_apply : ∀ x y : ℝ, L x y = x * y := fun x y ↦ by simp [L, mul_comm]
  have hibp := hA.setIntegral_Icc_leftLim_vectorMeasure_eq_sub hB hab.le (B := L)
  have hcongr₁ : ∫ᵛ x in Set.Icc a b, Function.leftLim A x ∂[L; hB.vectorMeasure] =
      rdsIntegral a b α β := by
    rw [rdsIntegral_eq_setIntegral_stieltjesVectorMeasure hiαβ, stieltjesVectorMeasure_def]
    exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
      (leftLimIcc_def a b α x).symm.trans
        ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα hx).mp (hcα x hx)).1
  have hcongr₂ : ∫ᵛ x in Set.Icc a b, Function.rightLim B x ∂[L.flip; hA.vectorMeasure] =
      rdsIntegral a b β α := by
    rw [hL_flip, rdsIntegral_eq_setIntegral_stieltjesVectorMeasure hiβα, stieltjesVectorMeasure_def]
    exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
      (rightLimIcc_def a b β x).symm.trans
        ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hβ hx).mp (hcβ x hx)).2
  rw [hcongr₁, hcongr₂, hL_apply, hL_apply,
    show Function.rightLim A b = α b from (rightLimIcc_def a b α b).symm.trans
      (rightLimIcc_right hab.le α),
    show Function.rightLim B b = β b from (rightLimIcc_def a b β b).symm.trans
      (rightLimIcc_right hab.le β),
    show Function.leftLim A a = α a from (leftLimIcc_def a b α a).symm.trans
      (leftLimIcc_left hab.le α),
    show Function.leftLim B a = β a from (leftLimIcc_def a b β a).symm.trans
      (leftLimIcc_left hab.le β)] at hibp
  linarith

private lemma rdsStepIntegral_of_const_on_Ioo {p q v : ℝ} (hpq : p < q) {η α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc p q)) (hcα : ContinuousOn α (Set.Icc p q))
    (hη : ∀ x ∈ Set.Ioo p q, η x = v) : rdsStepIntegral p q η α = v * (α q - α p) := by
  let P := IntervalPartition.trivial hpq
  have hPη : IsStepOnPartition P η := isStepOnPartition_iff_exists_const.mpr fun j ↦
    ⟨v, fun x hx ↦ hη x (P.openCell_subset_Ioo j hx)⟩
  have hdiff : rdsStepIntegral p q (η - fun _ ↦ v) α = 0 := by
    rw [rdsStepIntegral_eq_with hα (hPη.sub (isStepOnPartition_const P v)), rdsStepIntegralWith_def,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [alphaLengthSingleton_eq_zero_of_continuousWithinAt hα (P.pts_mem_Icc i)
          (hcα _ (P.pts_mem_Icc i)), mul_zero],
      Finset.sum_eq_zero fun j _ ↦ by
        rw [P.cellVal_apply, Pi.sub_apply,
          hη _ (P.openCell_subset_Ioo j (P.cellMid_mem_openCell j)), sub_self, zero_mul], add_zero]
  linarith [rdsStepIntegral_sub hα (isStepFun_iff_exists_partition.mpr ⟨P, hPη⟩)
    (isStepFun_const hpq v), rdsStepIntegral_const_eq_mul_sub hpq hα v]
private lemma rdsIntegral_heavisideFun_integrand_of_continuousOn {a b c : ℝ} (hab : a < b)
    {S : SaltusSet a b} (hred : S.IsReduced c) (p : S.pts) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hcα : ContinuousOn α (Set.Icc a b)) :
    rdsIntegral a b (fun x ↦ heavisideFun c (x - p.1)) α = α b - α p.1 := by
  let η : ℝ → ℝ := fun x ↦ heavisideFun c (x - p.1)
  have hstep : IsStepFun a b η := isStepFun_heavisideFun_sub hab c p.1
  rw [← rdsStepIntegral_eq_rdsIntegral hα hstep]
  rcases hred.cases_mem p with hioo | ⟨hp, hc⟩ | ⟨hp, hc⟩
  · rw [← rdsStepIntegral_add_adjacent hα hstep hioo,
      rdsStepIntegral_of_const_on_Ioo (v := 0) hioo.1 (hα.mono (Set.Icc_subset_Icc_right hioo.2.le))
        (hcα.mono (Set.Icc_subset_Icc_right hioo.2.le))
        (fun x hx ↦ heavisideFun_of_neg (sub_neg.mpr hx.2)),
      rdsStepIntegral_of_const_on_Ioo (v := 1) hioo.2 (hα.mono (Set.Icc_subset_Icc_left hioo.1.le))
        (hcα.mono (Set.Icc_subset_Icc_left hioo.1.le))
        (fun x hx ↦ heavisideFun_of_pos (sub_pos.mpr hx.1))]; ring
  · rw [rdsStepIntegral_of_const_on_Ioo (v := 1) hab hα hcα fun x hx ↦ by
      dsimp only [η]; rw [hp, hc]; exact heavisideFun_of_pos (sub_pos.mpr hx.1), hp]; ring
  · rw [rdsStepIntegral_of_const_on_Ioo (v := 0) hab hα hcα fun x hx ↦ by
      dsimp only [η]; rw [hp, hc]; exact heavisideFun_of_neg (sub_neg.mpr hx.2), hp]; ring
private lemma rdsIntegral_partialSum_integrand {a b c : ℝ} (hab : a < b) {S : SaltusSet a b}
    (hred : S.IsReduced c) {α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hcα : ContinuousOn α (Set.Icc a b)) (F : Finset S.pts) :
    rdsIntegral a b (S.partialSum F c) α = ∑ p ∈ F, S.weight p * (α b - α p.1) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [rdsIntegral_congr (g := 0) (fun x _ ↦ S.partialSum_empty c x) (Set.eqOn_refl α _),
      rdsIntegral_zero, Finset.sum_empty]
  | @insert p F hp ih =>
    have hsum_eq : Set.EqOn (S.partialSum (insert p F) c)
        ((fun x ↦ S.weight p * heavisideFun c (x - p.1)) + S.partialSum F c) (Set.Icc a b) :=
      fun x _ ↦ by simp [SaltusSet.partialSum_def, Finset.sum_insert hp]
    have hi_p := (isStepFun_heavisideFun_sub hab c p.1).rdsIntegrableOn hα
    have hi_F := (isStepFun_partialSum hab S F c).rdsIntegrableOn hα
    rw [rdsIntegral_congr hsum_eq (Set.eqOn_refl α _),
      rdsIntegral_add (hi_p.const_mul (S.weight p)) hi_F, rdsIntegral_const_mul hi_p (S.weight p),
      rdsIntegral_heavisideFun_integrand_of_continuousOn hab hred p hα hcα, ih,
      Finset.sum_insert hp]
/-- Cross-term integration by parts when `α ∈ BV[a, b]` is continuous on `[a, b]` (`a < b`) and
`β` is a reduced saltus function on `[a, b]`. -/
theorem rdsIntegral_ibp_continuous_saltus {a b : ℝ} (hab : a < b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hcα : ContinuousOn α (Set.Icc a b))
    (hβ : IsReducedSaltusFun a b β) :
    rdsIntegral a b α β + rdsIntegral a b β α = α b * β b - α a * β a := by
  obtain ⟨S, c, hred, hEq⟩ := (isReducedSaltusFun_iff a b β).mp hβ
  have hEq' : Set.EqOn β (S.saltusFun c) (Set.Icc a b) := hEq
  have hα_bdd := isBounded_image_of_boundedVariationOn hα
  have hint_seq : ∀ n, RDSIntegrableOn (S.approxFun c n) α a b := fun n ↦
    ((isStepFun_partialSum hab S (S.approxFinset n) c).congr
      (fun x _ ↦ (S.approxFun_def c n x).symm)).rdsIntegrableOn hα
  have hs_w : Summable S.weight := S.summable_weight
  have hs_wα : Summable fun p : S.pts ↦ S.weight p * α p.1 :=
    S.summable_weight_mul_of_isBounded hα_bdd
  have hs_diff : Summable fun p : S.pts ↦ S.weight p * (α b - α p.1) :=
    ((hs_w.mul_right (α b)).sub hs_wα).congr fun _ ↦ by simp [mul_sub]
  have hInt₂ : rdsIntegral a b (S.saltusFun c) α = ∑' p : S.pts, S.weight p * (α b - α p.1) :=
    tendsto_nhds_unique
      (tendsto_rdsIntegral_of_tendstoUniformlyOn hint_seq (S.tendstoUniformlyOn_approxFun c))
      ((S.tendsto_sum_approxFinset_of_summable hs_diff).congr fun n ↦
        ((rdsIntegral_congr (fun x _ ↦ S.approxFun_def c n x) (Set.eqOn_refl α _)).trans
          (rdsIntegral_partialSum_integrand hab hred hα hcα (S.approxFinset n))).symm)
  have htsum_split : (∑' p : S.pts, S.weight p * (α b - α p.1)) =
      α b * (∑' p : S.pts, S.weight p) - ∑' p : S.pts, S.weight p * α p.1 := by
    rw [tsum_congr fun p : S.pts ↦
        show S.weight p * (α b - α p.1) = S.weight p * α b - S.weight p * α p.1 by ring,
      (hs_w.mul_right (α b)).tsum_sub hs_wα, tsum_mul_right, mul_comm]
  rw [rdsIntegral_congr (Set.eqOn_refl α _) hEq', rdsIntegral_congr hEq' (Set.eqOn_refl α _),
    S.rdsIntegral_saltusFun hab hred hα_bdd, hInt₂, htsum_split,
    hEq a ⟨le_rfl, hab.le⟩, hEq b ⟨hab.le, le_rfl⟩, hred.saltusFun_left, hred.saltusFun_right]
  ring

private lemma heavisideFun_add_swap (c d x y : ℝ) :
    heavisideFun c (y - x) + heavisideFun d (x - y) = 1 + if x = y then c + d - 1 else 0 := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [heavisideFun_of_pos (sub_pos.mpr hlt), heavisideFun_of_neg (sub_neg.mpr hlt), hlt.ne]
  · simp [heavisideFun_zero]
  · simp [heavisideFun_of_neg (sub_neg.mpr hgt), heavisideFun_of_pos (sub_pos.mpr hgt), hgt.ne']
private lemma ibpCorrection_saltusFun_eq {a b c d : ℝ} {Sα Sβ : SaltusSet a b}
    (hredα : Sα.IsReduced c) (hredβ : Sβ.IsReduced d) (t : ℝ) :
    (Set.Icc a b).indicator (ibpCorrection a b (Sα.saltusFun c) (Sβ.saltusFun d)) t =
      (c + d - 1) * (∑' p : Sα.pts, if p.1 = t then Sα.weight p else 0) *
        (∑' q : Sβ.pts, if q.1 = t then Sβ.weight q else 0) := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht, ibpCorrection_eq_sub_mul]
    rcases (SaltusSet.isReduced_iff Sα c).mp hredα with ⟨rfl, hnaα⟩ | ⟨rfl, hnbα⟩ <;>
      rcases (SaltusSet.isReduced_iff Sβ d).mp hredβ with ⟨rfl, hnaβ⟩ | ⟨rfl, hnbβ⟩
    · rw [Sα.saltusFun_one_sub_leftLimIcc hnaα ht, Sβ.saltusFun_one_sub_leftLimIcc hnaβ ht,
        Sα.rightLimIcc_saltusFun_one ht, Sβ.rightLimIcc_saltusFun_one ht]; ring
    · rw [Sα.saltusFun_one_sub_leftLimIcc hnaα ht, Sβ.leftLimIcc_saltusFun_zero ht,
        Sα.rightLimIcc_saltusFun_one ht, Sβ.rightLimIcc_saltusFun_zero_sub hnbβ ht]; ring
    · rw [Sα.leftLimIcc_saltusFun_zero ht, Sβ.saltusFun_one_sub_leftLimIcc hnaβ ht,
        Sα.rightLimIcc_saltusFun_zero_sub hnbα ht, Sβ.rightLimIcc_saltusFun_one ht]; ring
    · rw [Sα.leftLimIcc_saltusFun_zero ht, Sβ.leftLimIcc_saltusFun_zero ht,
        Sα.rightLimIcc_saltusFun_zero_sub hnbα ht, Sβ.rightLimIcc_saltusFun_zero_sub hnbβ ht]; ring
  · rw [Set.indicator_of_notMem ht,
      (tsum_congr fun p : Sα.pts ↦ by
        simp [show p.1 ≠ t from fun h ↦ ht (h ▸ Sα.pts_subset p.2)]).trans tsum_zero]; ring
private lemma summable_prod_abs_weight {a b : ℝ} (Sα Sβ : SaltusSet a b) :
    Summable fun x : Sα.pts × Sβ.pts ↦ |Sα.weight x.1| * |Sβ.weight x.2| := by
  classical
  refine summable_of_sum_le (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (c := (∑' p : Sα.pts, |Sα.weight p|) * ∑' q : Sβ.pts, |Sβ.weight q|) fun F ↦ ?_
  have hsub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun x hx ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans ?_
  rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
  exact mul_le_mul (Sα.summable_abs_weight.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
    (Sβ.summable_abs_weight.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
private lemma tsum_comm_saltus {a b c : ℝ} (Sα Sβ : SaltusSet a b) (hc : c = 0 ∨ c = 1) :
    (∑' q : Sβ.pts, Sβ.weight q * Sα.saltusFun c q.1) =
      ∑' p : Sα.pts, ∑' q : Sβ.pts, Sα.weight p * Sβ.weight q * heavisideFun c (q.1 - p.1) := by
  have hbound : ∀ z : ℝ, |heavisideFun c z| ≤ 1 := fun z ↦ by
    rcases hc with rfl | rfl <;> (rw [heavisideFun_def]; split_ifs <;> norm_num)
  let F : Sα.pts → Sβ.pts → ℝ := fun p q ↦ Sα.weight p * Sβ.weight q * heavisideFun c (q.1 - p.1)
  have hs_unc : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (summable_prod_abs_weight Sα Sβ) fun x ↦ by
      dsimp only [Function.uncurry, F]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hbound _)
  have hs_p : ∀ p, Summable (F p) := fun p ↦
    Summable.of_norm_bounded (Sβ.summable_abs_weight.mul_left |Sα.weight p|) fun q ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hbound _)
  have hs_q : ∀ q, Summable fun p ↦ F p q := fun q ↦
    Summable.of_norm_bounded (Sα.summable_abs_weight.mul_left |Sβ.weight q|) fun p ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm |Sα.weight p|]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hbound _)
  refine (tsum_congr fun q ↦ ?_).trans (hs_unc.tsum_comm' hs_p hs_q)
  rw [SaltusSet.saltusFun_def, ← tsum_mul_left]
  exact tsum_congr fun p ↦ by dsimp only [F]; ring
private lemma saltusFun_ibp_series_eq {a b c d : ℝ} {Sα Sβ : SaltusSet a b}
    (hredα : Sα.IsReduced c) (hredβ : Sβ.IsReduced d) :
    (∑' q : Sβ.pts, Sβ.weight q * Sα.saltusFun c q.1) +
        (∑' p : Sα.pts, Sα.weight p * Sβ.saltusFun d p.1) =
      Sα.saltusFun c b * Sβ.saltusFun d b - Sα.saltusFun c a * Sβ.saltusFun d a +
        ∑' t : ℝ, (Set.Icc a b).indicator
          (ibpCorrection a b (Sα.saltusFun c) (Sβ.saltusFun d)) t := by
  have hc : c = 0 ∨ c = 1 := by
    rcases (SaltusSet.isReduced_iff Sα c).mp hredα with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hbound : ∀ z : ℝ, |heavisideFun c z| ≤ 1 := fun z ↦ by
    rcases hc with rfl | rfl <;> (rw [heavisideFun_def]; split_ifs <;> norm_num)
  let g := (Set.Icc a b).indicator (ibpCorrection a b (Sα.saltusFun c) (Sβ.saltusFun d))
  have hinner : ∀ p : Sα.pts,
      (∑' q : Sβ.pts, Sα.weight p * Sβ.weight q * heavisideFun c (q.1 - p.1)) +
        Sα.weight p * Sβ.saltusFun d p.1 =
        Sα.weight p * (∑' q : Sβ.pts, Sβ.weight q) + g p.1 := fun p ↦ by
    have hs₁ : Summable fun q : Sβ.pts ↦ Sα.weight p * Sβ.weight q * heavisideFun c (q.1 - p.1) :=
      Summable.of_norm_bounded (Sβ.summable_abs_weight.mul_left |Sα.weight p|) fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hbound _)
    have hs₂ : Summable fun q : Sβ.pts ↦ Sα.weight p * Sβ.weight q * heavisideFun d (p.1 - q.1) :=
      ((Sβ.summable_weight_mul_heavisideFun d p.1).mul_left (Sα.weight p)).congr fun _ ↦ by ring
    have hs_ite : Summable fun q : Sβ.pts ↦ if q.1 = p.1 then Sβ.weight q else 0 :=
      Summable.of_norm_bounded Sβ.summable_abs_weight fun _ ↦ by split_ifs <;> simp
    have hwp : (∑' p' : Sα.pts, if p'.1 = p.1 then Sα.weight p' else 0) = Sα.weight p := by
      have heq : (fun p' : Sα.pts ↦ if p'.1 = p.1 then Sα.weight p' else 0) =
          fun p' : Sα.pts ↦ if p' = p then Sα.weight p' else 0 := by ext p'; simp [Subtype.ext_iff]
      rw [heq, tsum_ite_eq]
    dsimp only [g]
    rw [SaltusSet.saltusFun_def, ← tsum_mul_left,
      tsum_congr fun q : Sβ.pts ↦ show Sα.weight p * (Sβ.weight q * heavisideFun d (p.1 - q.1)) =
        Sα.weight p * Sβ.weight q * heavisideFun d (p.1 - q.1) by ring,
      ← hs₁.tsum_add hs₂,
      tsum_congr fun q : Sβ.pts ↦ show
        Sα.weight p * Sβ.weight q * heavisideFun c (q.1 - p.1) +
          Sα.weight p * Sβ.weight q * heavisideFun d (p.1 - q.1) =
        Sα.weight p * Sβ.weight q +
          ((c + d - 1) * Sα.weight p) * (if q.1 = p.1 then Sβ.weight q else 0) by
        rw [← mul_add, heavisideFun_add_swap c d p.1 q.1]
        by_cases h : p.1 = q.1
        · simp [h]; ring
        · simp [h, Ne.symm h],
      (Sβ.summable_weight.mul_left (Sα.weight p)).tsum_add
        (hs_ite.mul_left ((c + d - 1) * Sα.weight p)),
      tsum_mul_left, tsum_mul_left, ibpCorrection_saltusFun_eq hredα hredβ p.1, hwp]
  have hg_sub : Summable fun p : Sα.pts ↦ g p.1 :=
    (summable_indicator_ibpCorrection (Sα.boundedVariationOn_saltusFun c)
      (Sβ.boundedVariationOn_saltusFun d)).comp_injective Subtype.val_injective
  have hsupp : Function.support g ⊆ Set.range (Subtype.val : Sα.pts → ℝ) := fun t ht ↦ by
    rw [Function.mem_support] at ht; by_contra hnot
    have hw0 : (∑' p : Sα.pts, if p.1 = t then Sα.weight p else 0) = 0 :=
      (tsum_congr fun p : Sα.pts ↦ by
        simp [show p.1 ≠ t from fun h ↦ hnot ⟨p, h⟩]).trans tsum_zero
    exact ht (by dsimp only [g]; rw [ibpCorrection_saltusFun_eq hredα hredβ t, hw0]; ring)
  have hs_1 : Summable fun p : Sα.pts ↦
      ∑' q : Sβ.pts, Sα.weight p * Sβ.weight q * heavisideFun c (q.1 - p.1) :=
    Summable.of_norm_bounded
      (Sα.summable_abs_weight.mul_right (∑' q : Sβ.pts, |Sβ.weight q|)) fun p ↦ by
        rw [Real.norm_eq_abs, ← tsum_mul_left]
        exact Real.norm_eq_abs _ ▸ tsum_of_norm_bounded
          (Sβ.summable_abs_weight.mul_left |Sα.weight p|).hasSum fun q ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hbound _)
  have hs_2 : Summable fun p : Sα.pts ↦ Sα.weight p * Sβ.saltusFun d p.1 :=
    Sα.summable_weight_mul_of_isBounded
      (isBounded_image_of_boundedVariationOn (Sβ.boundedVariationOn_saltusFun d))
  change _ = _ + ∑' t : ℝ, g t
  rw [tsum_comm_saltus Sα Sβ hc, ← hs_1.tsum_add hs_2, tsum_congr hinner,
    (Sα.summable_weight.mul_right _).tsum_add hg_sub,
    tsum_mul_right, Subtype.val_injective.tsum_eq hsupp,
    hredα.saltusFun_left, hredα.saltusFun_right, hredβ.saltusFun_right]
  ring
/-- Integration by parts when both `α` and `β` are reduced saltus functions on `[a, b]` (`a < b`).
-/
theorem rdsIntegral_ibp_saltus {a b : ℝ} (hab : a < b) {α β : ℝ → ℝ}
    (hα : IsReducedSaltusFun a b α) (hβ : IsReducedSaltusFun a b β) :
    rdsIntegral a b α β + rdsIntegral a b β α =
      α b * β b - α a * β a +
        ∑' t : ↑(discontSet a b α ∩ discontSet a b β), ibpCorrection a b α β t := by
  obtain ⟨Sα, c, hredα, hEqα⟩ := (isReducedSaltusFun_iff a b α).mp hα
  obtain ⟨Sβ, d, hredβ, hEqβ⟩ := (isReducedSaltusFun_iff a b β).mp hβ
  have hEqα' : Set.EqOn α (Sα.saltusFun c) (Set.Icc a b) := hEqα
  have hEqβ' : Set.EqOn β (Sβ.saltusFun d) (Set.Icc a b) := hEqβ
  have hbvα₀ := Sα.boundedVariationOn_saltusFun c; have hbvβ₀ := Sβ.boundedVariationOn_saltusFun d
  have htsum_congr :
      (∑' t : ↑(discontSet a b α ∩ discontSet a b β), ibpCorrection a b α β t) =
        ∑' t : ℝ, (Set.Icc a b).indicator
          (ibpCorrection a b (Sα.saltusFun c) (Sβ.saltusFun d)) t := by
    rw [tsum_ibpCorrection_eq_indicator (hbvα₀.congr hEqα'.symm) (hbvβ₀.congr hEqβ'.symm)]
    refine tsum_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Set.indicator_of_mem ht]; exact ibpCorrection_congr hab.le hEqα' hEqβ' ht
    · simp [ht]
  rw [rdsIntegral_congr hEqα' hEqβ', rdsIntegral_congr hEqβ' hEqα',
    hEqα a ⟨le_rfl, hab.le⟩, hEqα b ⟨hab.le, le_rfl⟩,
    hEqβ a ⟨le_rfl, hab.le⟩, hEqβ b ⟨hab.le, le_rfl⟩, htsum_congr,
    Sβ.rdsIntegral_saltusFun hab hredβ (isBounded_image_of_boundedVariationOn hbvα₀),
    Sα.rdsIntegral_saltusFun hab hredα (isBounded_image_of_boundedVariationOn hbvβ₀)]
  exact saltusFun_ibp_series_eq hredα hredβ

private lemma rdsIntegral_saltus_split_left {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : BoundedVariationOn u (Set.Icc a b)) (hv : BoundedVariationOn v (Set.Icc a b)) :
    rdsIntegral a b u v = rdsIntegral a b (continuousPart a b u) v +
      rdsIntegral a b (leftSaltus a b u) v + rdsIntegral a b (rightSaltus a b u) v := by
  have hG := boundedVariationOn_continuousPart hu; have hL := boundedVariationOn_leftSaltus a b u
  have hR := boundedVariationOn_rightSaltus a b u
  rw [rdsIntegral_congr (g := continuousPart a b u + leftSaltus a b u + rightSaltus a b u)
      (fun x _ ↦ saltus_decomposition_eq a b u x) (Set.eqOn_refl v _),
    rdsIntegral_add (rdsIntegrableOn_of_boundedVariationOn hab (hG.add hL) hv)
      (rdsIntegrableOn_of_boundedVariationOn hab hR hv),
    rdsIntegral_add (rdsIntegrableOn_of_boundedVariationOn hab hG hv)
      (rdsIntegrableOn_of_boundedVariationOn hab hL hv)]
private lemma rdsIntegral_saltus_split_right {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : BoundedVariationOn u (Set.Icc a b)) (hv : BoundedVariationOn v (Set.Icc a b)) :
    rdsIntegral a b u v = rdsIntegral a b u (continuousPart a b v) +
      rdsIntegral a b u (leftSaltus a b v) + rdsIntegral a b u (rightSaltus a b v) := by
  have hG := boundedVariationOn_continuousPart hv; have hL := boundedVariationOn_leftSaltus a b v
  have hR := boundedVariationOn_rightSaltus a b v
  rw [rdsIntegral_congr (Set.eqOn_refl u _)
      (β := continuousPart a b v + leftSaltus a b v + rightSaltus a b v)
      (fun x _ ↦ saltus_decomposition_eq a b v x),
    rdsIntegral_integrator_add (rdsIntegrableOn_of_boundedVariationOn hab hu (hG.add hL))
      (rdsIntegrableOn_of_boundedVariationOn hab hu hR),
    rdsIntegral_integrator_add (rdsIntegrableOn_of_boundedVariationOn hab hu hG)
      (rdsIntegrableOn_of_boundedVariationOn hab hu hL)]
/-- Integration by parts for the Ross-Darboux-Stieltjes integral on `[a, b]` (`a < b`): for any
`α, β ∈ BV[a, b]`, `∫_a^b α dβ + ∫_a^b β dα` equals `α(b)β(b) - α(a)β(a)` plus the jump correction
series over `discontSet a b α ∩ discontSet a b β`. -/
theorem rdsIntegral_integration_by_parts {a b : ℝ} (hab : a < b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) :
    rdsIntegral a b α β + rdsIntegral a b β α =
      α b * β b - α a * β a +
        ∑' t : ↑(discontSet a b α ∩ discontSet a b β), ibpCorrection a b α β t := by
  let αG := continuousPart a b α; let αL := leftSaltus a b α; let αR := rightSaltus a b α
  let βG := continuousPart a b β; let βL := leftSaltus a b β; let βR := rightSaltus a b β
  have hbv_αG := boundedVariationOn_continuousPart hα
  have hbv_αL := boundedVariationOn_leftSaltus a b α
  have hbv_αR := boundedVariationOn_rightSaltus a b α
  have hcα := continuousOn_continuousPart hα; have hcβ := continuousOn_continuousPart hβ
  have hrαL := isReducedSaltusFun_leftSaltus a b α
  have hrαR := isReducedSaltusFun_rightSaltus a b α
  have hrβL := isReducedSaltusFun_leftSaltus a b β
  have hrβR := isReducedSaltusFun_rightSaltus a b β
  have hGG := rdsIntegral_ibp_continuous hab hbv_αG (boundedVariationOn_continuousPart hβ) hcα hcβ
  have hGL := rdsIntegral_ibp_continuous_saltus hab hbv_αG hcα hrβL
  have hGR := rdsIntegral_ibp_continuous_saltus hab hbv_αG hcα hrβR
  have hLG := rdsIntegral_ibp_continuous_saltus hab (boundedVariationOn_continuousPart hβ) hcβ hrαL
  have hRG := rdsIntegral_ibp_continuous_saltus hab (boundedVariationOn_continuousPart hβ) hcβ hrαR
  have hLL := rdsIntegral_ibp_saltus hab hrαL hrβL; have hRR := rdsIntegral_ibp_saltus hab hrαR hrβR
  have hLR := rdsIntegral_ibp_saltus hab hrαL hrβR; have hRL := rdsIntegral_ibp_saltus hab hrαR hrβL
  have hLR_zero : (∑' t : ↑(discontSet a b αL ∩ discontSet a b βR), ibpCorrection a b αL βR t) =
      0 := (tsum_congr fun p ↦ by
    have ht := discontSet_subset_Icc a b αL p.2.1
    rw [ibpCorrection_eq_sub_mul, leftLimIcc_leftSaltus ht α, rightLimIcc_rightSaltus ht β]
    ring).trans tsum_zero
  have hRL_zero : (∑' t : ↑(discontSet a b αR ∩ discontSet a b βL), ibpCorrection a b αR βL t) =
      0 := (tsum_congr fun p ↦ by
    have ht := discontSet_subset_Icc a b αR p.2.1
    rw [ibpCorrection_eq_sub_mul, rightLimIcc_rightSaltus ht α, leftLimIcc_leftSaltus ht β]
    ring).trans tsum_zero
  rw [hLR_zero, add_zero] at hLR; rw [hRL_zero, add_zero] at hRL
  rw [tsum_ibpCorrection_eq_indicator hbv_αL (boundedVariationOn_leftSaltus a b β)] at hLL
  rw [tsum_ibpCorrection_eq_indicator hbv_αR (boundedVariationOn_rightSaltus a b β)] at hRR
  have htsum_comb :
      (∑' t : ℝ, (Set.Icc a b).indicator (ibpCorrection a b αL βL) t) +
        (∑' t : ℝ, (Set.Icc a b).indicator (ibpCorrection a b αR βR) t) =
        ∑' t : ↑(discontSet a b α ∩ discontSet a b β), ibpCorrection a b α β t := by
    rw [← (summable_indicator_ibpCorrection hbv_αL (boundedVariationOn_leftSaltus a b β)).tsum_add
        (summable_indicator_ibpCorrection hbv_αR (boundedVariationOn_rightSaltus a b β)),
      tsum_ibpCorrection_eq_indicator hα hβ]
    refine tsum_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Set.indicator_of_mem ht]
      exact (ibpCorrection_eq_leftSaltus_add_rightSaltus hα hβ ht).symm
    · simp [ht]
  have hmul : α b * β b - α a * β a =
      (αG b * βG b - αG a * βG a) + (αG b * βL b - αG a * βL a) + (αG b * βR b - αG a * βR a) +
        (βG b * αL b - βG a * αL a) + (βG b * αR b - βG a * αR a) +
        (αL b * βL b - αL a * βL a) + (αR b * βR b - αR a * βR a) +
        (αL b * βR b - αL a * βR a) + (αR b * βL b - αR a * βL a) := by
    rw [saltus_decomposition_eq a b α a, saltus_decomposition_eq a b α b,
      saltus_decomposition_eq a b β a, saltus_decomposition_eq a b β b]
    dsimp only [αG, αL, αR, βG, βL, βR]; ring
  rw [rdsIntegral_saltus_split_left hab hα hβ, rdsIntegral_saltus_split_right hab hbv_αG hβ,
    rdsIntegral_saltus_split_right hab hbv_αL hβ, rdsIntegral_saltus_split_right hab hbv_αR hβ,
    rdsIntegral_saltus_split_left hab hβ hα,
    rdsIntegral_saltus_split_right hab (boundedVariationOn_continuousPart hβ) hα,
    rdsIntegral_saltus_split_right hab (boundedVariationOn_leftSaltus a b β) hα,
    rdsIntegral_saltus_split_right hab (boundedVariationOn_rightSaltus a b β) hα]
  dsimp only [αG, αL, αR, βG, βL, βR] at hGG hGL hGR hLG hRG hLL hRR hLR hRL htsum_comb hmul ⊢
  linarith

/-- Non-degenerate intended-domain witness for integration by parts on `[-1, 1]` with
`α(x) = x + heavisideFun (1 / 4) x` and `β(x) = x - heavisideFun (1 / 4) x`: both functions have
bounded variation with continuous and jump components, `β` is not monotone on `[-1, 1]`, they share
an unbalanced jump at `0` with `ibpCorrection (-1) 1 α β 0 = 1 / 2 ≠ 0`, and
`rdsIntegral (-1) 1 α β + rdsIntegral (-1) 1 β α = -1 / 2`. -/
theorem ibp_nondegenerate_witness :
    let α : ℝ → ℝ := fun x ↦ x + heavisideFun (1 / 4) x
    let β : ℝ → ℝ := fun x ↦ x - heavisideFun (1 / 4) x
    BoundedVariationOn α (Set.Icc (-1) 1) ∧ BoundedVariationOn β (Set.Icc (-1) 1) ∧
    ¬ MonotoneOn β (Set.Icc (-1) 1) ∧
    RDSIntegrableOn α β (-1) 1 ∧ RDSIntegrableOn β α (-1) 1 ∧
    ibpCorrection (-1) 1 α β 0 = 1 / 2 ∧ ibpCorrection (-1) 1 α β 0 ≠ 0 ∧
    rdsIntegral (-1) 1 α β + rdsIntegral (-1) 1 β α = -1 / 2 := by
  intro α β
  have hab : (-1 : ℝ) < 1 := by norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hid : BoundedVariationOn (fun x : ℝ ↦ x) (Set.Icc (-1) 1) := bvOn_of_monoOn_Icc monotoneOn_id
  have hsub : (fun x : ℝ ↦ heavisideFun (1 / 4) (x - 0)) = heavisideFun (1 / 4) := by ext x; simp
  have hH : BoundedVariationOn (heavisideFun (1 / 4)) (Set.Icc (-1) 1) :=
    hsub ▸ boundedVariationOn_heavisideFun_sub (1 / 4) 0 (-1) 1
  have hα : BoundedVariationOn α (Set.Icc (-1) 1) := hid.add hH
  have hβ : BoundedVariationOn β (Set.Icc (-1) 1) := hid.sub hH
  have hnmono : ¬ MonotoneOn β (Set.Icc (-1) 1) := fun hm ↦ by
    have hle := @hm (-1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩
      (by norm_num)
    dsimp only [β] at hle
    rw [heavisideFun_of_neg (by norm_num), heavisideFun_of_pos (by norm_num)] at hle; linarith
  obtain ⟨hl_id, hr_id⟩ :=
    (continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hid h0_mem).mp continuousWithinAt_id
  have hl_H : leftLimIcc (-1) 1 (heavisideFun (1 / 4)) 0 = 0 :=
    hsub ▸ leftLimIcc_heavisideFun_sub_self_of_mem_Ioo (c := 1 / 4) ⟨by norm_num, by norm_num⟩
  have hr_H : rightLimIcc (-1) 1 (heavisideFun (1 / 4)) 0 = 1 :=
    hsub ▸ rightLimIcc_heavisideFun_sub_self_of_mem_Ioo (c := 1 / 4) ⟨by norm_num, by norm_num⟩
  have hlα : leftLimIcc (-1) 1 α 0 = 0 :=
    (leftLimIcc_add hab.le hid hH 0).trans (by rw [hl_id, hl_H, add_zero])
  have hrα : rightLimIcc (-1) 1 α 0 = 1 :=
    (rightLimIcc_add hab.le hid hH 0).trans (by rw [hr_id, hr_H, zero_add])
  have hlβ : leftLimIcc (-1) 1 β 0 = 0 :=
    (leftLimIcc_sub hab.le hid hH 0).trans (by rw [hl_id, hl_H, sub_self])
  have hrβ : rightLimIcc (-1) 1 β 0 = -1 :=
    (rightLimIcc_sub hab.le hid hH 0).trans (by rw [hr_id, hr_H]; norm_num)
  have hcorr0 : ibpCorrection (-1) 1 α β 0 = 1 / 2 := by
    rw [ibpCorrection_eq_sub_mul, hlα, hrα, hlβ, hrβ]
    dsimp only [α, β]; rw [heavisideFun_zero]; norm_num
  have h0_discα : (0 : ℝ) ∈ discontSet (-1) 1 α := ⟨h0_mem, fun hc ↦ by
    have hl := ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα h0_mem).mp hc).1
    rw [hlα] at hl; dsimp only [α] at hl; rw [heavisideFun_zero] at hl; norm_num at hl⟩
  have h0_discβ : (0 : ℝ) ∈ discontSet (-1) 1 β := ⟨h0_mem, fun hc ↦ by
    have hl := ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hβ h0_mem).mp hc).1
    rw [hlβ] at hl; dsimp only [β] at hl; rw [heavisideFun_zero] at hl; norm_num at hl⟩
  have hinter : discontSet (-1) 1 α ∩ discontSet (-1) 1 β = {0} :=
    Set.Subset.antisymm (fun t ht ↦ Classical.byContradiction fun hne ↦ ht.1.2
      (continuousWithinAt_id.add (hsub ▸ (continuousAt_heavisideFun_sub_of_ne (c := 1 / 4)
        (x₀ := 0) (x := t) hne).continuousWithinAt)))
      (Set.singleton_subset_iff.mpr ⟨h0_discα, h0_discβ⟩)
  refine ⟨hα, hβ, hnmono, rdsIntegrableOn_of_boundedVariationOn hab hα hβ,
    rdsIntegrableOn_of_boundedVariationOn hab hβ hα, hcorr0, by rw [hcorr0]; norm_num, ?_⟩
  have htsum_zero :
      (∑' t : ↑(discontSet (-1) 1 α ∩ discontSet (-1) 1 β), ibpCorrection (-1) 1 α β t) =
        ibpCorrection (-1) 1 α β 0 := by rw [hinter, tsum_fintype]; simp
  rw [rdsIntegral_integration_by_parts hab hα hβ, htsum_zero, hcorr0]
  dsimp only [α, β]; rw [heavisideFun_of_pos (by norm_num), heavisideFun_of_neg (by norm_num)]
  norm_num


end Papers.arxiv_2405_18341
