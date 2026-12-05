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

public import Papers.arxiv_2405_18341.Saltus

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Explicit Value, Endpoint, and One-Sided Limit Formulas for Saltus Functions

This module proves explicit series formulas, endpoint evaluations, monotonicity, one-sided limit
identities, and singleton Ross `α`-length formulas for left- and right-continuous saltus functions
on `[a, b]` for David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.SaltusSet.saltusFun_zero_apply`,
  `SaltusSet.saltusFun_one_apply`, `SaltusSet.saltusFun_one_sub_saltusFun_zero`: explicit series
  formulas and jump isolation.
* `Papers.arxiv_2405_18341.SaltusSet.IsReduced.saltusFun_left`, `IsReduced.saltusFun_right`,
  `SaltusSet.monotone_saltusFun`: endpoint formulas and monotonicity.
* `Papers.arxiv_2405_18341.SaltusSet.leftLimIcc_saltusFun_zero`,
  `SaltusSet.rightLimIcc_saltusFun_zero_sub`, `SaltusSet.rightLimIcc_saltusFun_one`,
  `SaltusSet.saltusFun_one_sub_leftLimIcc`: one-sided limits and singleton `α`-lengths.

## Source correspondence

* Section 7, Proposition 7.3 and Remark 7.4: endpoint
  values and one-sided jump formulas for left- and right-continuous saltus functions.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

namespace SaltusSet

private lemma boundedVariationOn_const_mul_Icc {a b : ℝ} (r : ℝ) {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ r * f x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |r|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hf

section ExplicitValues

variable {a b : ℝ} (S : SaltusSet a b)

/-! ### Explicit value, endpoint, and one-sided limit formulas for saltus functions -/

/-- Explicit series formula for a left-continuous saltus function (`c = 0`). -/
theorem saltusFun_zero_apply (x : ℝ) :
    S.saltusFun 0 x = ∑' p : S.pts, if p.1 < x then S.weight p else 0 :=
  tsum_congr fun p ↦ by
    rcases lt_trichotomy p.1 x with hlt | heq | hgt
    · simp [hlt, sub_pos.mpr hlt]
    · simp [heq]
    · simp [not_lt.mpr hgt.le, sub_neg.mpr hgt]

/-- Explicit series formula for a right-continuous saltus function (`c = 1`). -/
theorem saltusFun_one_apply (x : ℝ) :
    S.saltusFun 1 x = ∑' p : S.pts, if p.1 ≤ x then S.weight p else 0 :=
  tsum_congr fun p ↦ by
    rcases lt_trichotomy p.1 x with hlt | heq | hgt
    · simp [hlt.le, sub_pos.mpr hlt]
    · simp [heq]
    · simp [not_le.mpr hgt, sub_neg.mpr hgt]

private lemma tsum_ite_eq_of_mem {x : ℝ} (hx : x ∈ S.pts) :
    (∑' p : S.pts, if p.1 = x then S.weight p else 0) = S.weight ⟨x, hx⟩ := by
  have heq : (fun p : S.pts ↦ if p.1 = x then S.weight p else 0) =
      fun p : S.pts ↦ if p = ⟨x, hx⟩ then S.weight p else 0 := by ext p; simp [Subtype.ext_iff]
  rw [heq, tsum_ite_eq]

private lemma tsum_ite_eq_of_notMem {x : ℝ} (hx : x ∉ S.pts) :
    (∑' p : S.pts, if p.1 = x then S.weight p else 0) = 0 :=
  (tsum_congr fun p ↦ by simp [show p.1 ≠ x from fun h ↦ hx (h ▸ p.2)]).trans tsum_zero

/-- Pointwise difference `S.saltusFun 1 x - S.saltusFun 0 x`, isolating the jump weight at `x`. -/
theorem saltusFun_one_sub_saltusFun_zero (x : ℝ) :
    S.saltusFun 1 x - S.saltusFun 0 x = ∑' p : S.pts, if p.1 = x then S.weight p else 0 := by
  have hs1 : Summable fun p : S.pts ↦ if p.1 ≤ x then S.weight p else 0 :=
    Summable.of_norm_bounded S.summable_abs_weight fun _ ↦ by split_ifs <;> simp
  have hs0 : Summable fun p : S.pts ↦ if p.1 < x then S.weight p else 0 :=
    Summable.of_norm_bounded S.summable_abs_weight fun _ ↦ by split_ifs <;> simp
  rw [S.saltusFun_one_apply x, S.saltusFun_zero_apply x, ← hs1.tsum_sub hs0]
  refine tsum_congr fun p ↦ ?_
  rcases lt_trichotomy p.1 x with hlt | heq | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp [heq]
  · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']


end ExplicitValues

/-- Every reduced saltus function vanishes at the left endpoint `a`. -/
theorem IsReduced.saltusFun_left {a b c : ℝ} {S : SaltusSet a b} (hred : S.IsReduced c) :
    S.saltusFun c a = 0 := by
  refine (tsum_congr fun p ↦ ?_).trans tsum_zero
  have hp := (S.pts_subset p.2).1
  rcases hred with ⟨rfl, hna⟩ | ⟨rfl, _⟩
  · simp [sub_neg.mpr (lt_of_le_of_ne hp (hna p).symm)]
  · rcases hp.eq_or_lt with heq | hlt
    · simp [← heq]
    · simp [sub_neg.mpr hlt]

/-- Every reduced saltus function evaluates at the right endpoint `b` to `∑' p, S.weight p`. -/
theorem IsReduced.saltusFun_right {a b c : ℝ} {S : SaltusSet a b} (hred : S.IsReduced c) :
    S.saltusFun c b = ∑' p : S.pts, S.weight p := by
  refine tsum_congr fun p ↦ ?_
  have hp := (S.pts_subset p.2).2
  rcases hred with ⟨rfl, _⟩ | ⟨rfl, hnb⟩
  · rcases hp.eq_or_lt with heq | hlt
    · simp [heq]
    · simp [sub_pos.mpr hlt]
  · simp [sub_pos.mpr (lt_of_le_of_ne hp (hnb p))]

section Limits

variable {a b : ℝ} (S : SaltusSet a b)

/-- Monotonicity of `S.saltusFun c` on `ℝ` when `0 ≤ c ≤ 1` and all weights are nonnegative. -/
theorem monotone_saltusFun {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hw : ∀ p : S.pts, 0 ≤ S.weight p) : Monotone (S.saltusFun c) :=
  fun x y hxy ↦ (S.summable_weight_mul_heavisideFun c x).tsum_le_tsum
    (fun p ↦ mul_le_mul_of_nonneg_left
      (monotone_heavisideFun hc0 hc1 (sub_le_sub_right hxy p.1)) (hw p))
    (S.summable_weight_mul_heavisideFun c y)

private lemma tendsto_of_tendstoUniformly_of_tendsto {l : Filter ℝ} [l.NeBot]
    {gseq : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {lseq : ℕ → ℝ} {lim_g : ℝ}
    (hunif : TendstoUniformly gseq g Filter.atTop)
    (hseq : ∀ n, Filter.Tendsto (gseq n) l (nhds (lseq n)))
    (hg : Filter.Tendsto g l (nhds lim_g)) :
    Filter.Tendsto lseq Filter.atTop (nhds lim_g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 3) hε3] with n hn
  obtain ⟨y, hy1, hy2⟩ := ((Metric.tendsto_nhds.mp (hseq n) (ε / 3) hε3).and
    (Metric.tendsto_nhds.mp hg (ε / 3) hε3)).exists
  have hyu : dist (g y) (gseq n y) < ε / 3 := hn y
  have htri := dist_triangle4 (lseq n) (gseq n y) (g y) lim_g
  rw [dist_comm (gseq n y)] at hy1; rw [dist_comm (g y)] at hyu; linarith

private lemma tendstoUniformly_iccExtendFun (hab : a ≤ b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hunif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    TendstoUniformly (fun n ↦ iccExtendFun a b (fseq n)) (iccExtendFun a b f) Filter.atTop := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif; rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hunif ε hε] with n hn y
  rcases lt_or_ge y a with hya | hay
  · simpa [iccExtendFun_of_lt_left _ hya] using hn a (Set.left_mem_Icc.mpr hab)
  · rcases le_or_gt y b with hyb | hby
    · simpa [iccExtendFun_of_mem_Icc _ ⟨hay, hyb⟩] using hn y ⟨hay, hyb⟩
    · simpa [iccExtendFun_of_gt_right hab _ hby] using hn b (Set.right_mem_Icc.mpr hab)

private lemma tendsto_leftLimIcc_approxFun (hab : a ≤ b) (c x : ℝ) :
    Filter.Tendsto (fun n ↦ leftLimIcc a b (S.approxFun c n) x) Filter.atTop
      (nhds (leftLimIcc a b (S.saltusFun c) x)) :=
  tendsto_of_tendstoUniformly_of_tendsto
    (tendstoUniformly_iccExtendFun hab (S.tendstoUniformlyOn_approxFun c))
    (fun n ↦ tendsto_iccExtendFun_leftLimIcc hab (S.boundedVariationOn_approxFun c n) x)
    (tendsto_iccExtendFun_leftLimIcc hab (S.boundedVariationOn_saltusFun c) x)

private lemma tendsto_rightLimIcc_approxFun (hab : a ≤ b) (c x : ℝ) :
    Filter.Tendsto (fun n ↦ rightLimIcc a b (S.approxFun c n) x) Filter.atTop
      (nhds (rightLimIcc a b (S.saltusFun c) x)) :=
  tendsto_of_tendstoUniformly_of_tendsto
    (tendstoUniformly_iccExtendFun hab (S.tendstoUniformlyOn_approxFun c))
    (fun n ↦ tendsto_iccExtendFun_rightLimIcc hab (S.boundedVariationOn_approxFun c n) x)
    (tendsto_iccExtendFun_rightLimIcc hab (S.boundedVariationOn_saltusFun c) x)

private lemma linear_partialSum {L : (ℝ → ℝ) → ℝ} (h0 : L (fun _ ↦ 0) = 0)
    (hadd : ∀ f g, BoundedVariationOn f (Set.Icc a b) → BoundedVariationOn g (Set.Icc a b) →
      L (f + g) = L f + L g)
    (hmul : ∀ r f, BoundedVariationOn f (Set.Icc a b) → L (fun y ↦ r * f y) = r * L f)
    (F : Finset S.pts) (c : ℝ) :
    L (S.partialSum F c) = ∑ p ∈ F, S.weight p * L (fun y ↦ heavisideFun c (y - p.1)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [show S.partialSum ∅ c = fun _ ↦ (0 : ℝ) by ext; simp [partialSum_empty], h0,
      Finset.sum_empty]
  | @insert p F hp ih =>
    have heq : S.partialSum (insert p F) c =
        (fun y ↦ S.weight p * heavisideFun c (y - p.1)) + S.partialSum F c := by
      ext y; simp [partialSum_def, Finset.sum_insert hp]
    have hbv := boundedVariationOn_heavisideFun_sub c p.1 a b
    rw [heq, hadd _ _ (boundedVariationOn_const_mul_Icc (S.weight p) hbv)
      (S.boundedVariationOn_partialSum F c), hmul _ _ hbv, ih, Finset.sum_insert hp]

private lemma leftLimIcc_partialSum (hab : a ≤ b) (F : Finset S.pts) (c x : ℝ) :
    leftLimIcc a b (S.partialSum F c) x =
      ∑ p ∈ F, S.weight p * leftLimIcc a b (fun y ↦ heavisideFun c (y - p.1)) x :=
  S.linear_partialSum (L := fun g ↦ leftLimIcc a b g x) (leftLimIcc_const a b 0 x)
    (fun _ _ hf hg ↦ leftLimIcc_add hab hf hg x)
    (fun r _ hf ↦ leftLimIcc_const_mul hab r hf x) F c

private lemma rightLimIcc_partialSum (hab : a ≤ b) (F : Finset S.pts) (c x : ℝ) :
    rightLimIcc a b (S.partialSum F c) x =
      ∑ p ∈ F, S.weight p * rightLimIcc a b (fun y ↦ heavisideFun c (y - p.1)) x :=
  S.linear_partialSum (L := fun g ↦ rightLimIcc a b g x) (rightLimIcc_const a b 0 x)
    (fun _ _ hf hg ↦ rightLimIcc_add hab hf hg x)
    (fun r _ hf ↦ rightLimIcc_const_mul hab r hf x) F c

/-- Left continuity of `S.saltusFun 0` at every `x ∈ [a, b]`. -/
theorem leftLimIcc_saltusFun_zero {x : ℝ} (hx : x ∈ Set.Icc a b) :
    leftLimIcc a b (S.saltusFun 0) x = S.saltusFun 0 x := by
  have hab : a ≤ b := hx.1.trans hx.2
  refine tendsto_nhds_unique (S.tendsto_leftLimIcc_approxFun hab 0 x)
    ((S.tendsto_sum_approxFinset_of_summable
      (S.summable_weight_mul_heavisideFun 0 x)).congr fun n ↦ ?_)
  rw [show S.approxFun 0 n = S.partialSum (S.approxFinset n) 0 from funext (S.approxFun_def 0 n),
    S.leftLimIcc_partialSum hab (S.approxFinset n) 0 x]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (S.weight p * ·) ?_
  by_cases hxp : x = p.1
  · rw [hxp]
    rcases (S.pts_subset p.2).1.eq_or_lt with heq | hlt
    · simp [← heq, hab]
    · simp [leftLimIcc_heavisideFun_sub_self_of_mem_Ioc ⟨hlt, (S.pts_subset p.2).2⟩]
  · exact (leftLimIcc_heavisideFun_sub_of_ne hx hxp).symm

/-- Right-hand jump of `S.saltusFun 0` at `x ∈ [a, b]` when `b ∉ S.pts` (reduced `c = 0`). -/
theorem rightLimIcc_saltusFun_zero_sub (hnb : ∀ p : S.pts, p.1 ≠ b) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    rightLimIcc a b (S.saltusFun 0) x - S.saltusFun 0 x =
      ∑' p : S.pts, if p.1 = x then S.weight p else 0 := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hs_ite : Summable fun p : S.pts ↦ if p.1 = x then S.weight p else 0 :=
    Summable.of_norm_bounded S.summable_abs_weight fun _ ↦ by split_ifs <;> simp
  refine tendsto_nhds_unique
    ((S.tendsto_rightLimIcc_approxFun hab 0 x).sub
      (S.tendsto_sum_approxFinset_of_summable (S.summable_weight_mul_heavisideFun 0 x)))
    ((S.tendsto_sum_approxFinset_of_summable hs_ite).congr fun n ↦ ?_)
  rw [show S.approxFun 0 n = S.partialSum (S.approxFinset n) 0 from funext (S.approxFun_def 0 n),
    S.rightLimIcc_partialSum hab (S.approxFinset n) 0 x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sub]
  by_cases hpx : p.1 = x
  · rw [← hpx]
    have hp := S.pts_subset p.2
    simp [rightLimIcc_heavisideFun_sub_self_of_mem_Ico ⟨hp.1, lt_of_le_of_ne hp.2 (hnb p)⟩]
  · simp [hpx, rightLimIcc_heavisideFun_sub_of_ne hx (Ne.symm hpx)]

/-- Right-hand jump of `S.saltusFun 0` at a jump point `x ∈ S.pts` (`b ∉ S.pts`). -/
theorem rightLimIcc_saltusFun_zero_sub_of_mem (hnb : ∀ p : S.pts, p.1 ≠ b) {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxp : x ∈ S.pts) :
    rightLimIcc a b (S.saltusFun 0) x - S.saltusFun 0 x = S.weight ⟨x, hxp⟩ := by
  rw [S.rightLimIcc_saltusFun_zero_sub hnb hx, S.tsum_ite_eq_of_mem hxp]

/-- Vanishing right-hand jump of `S.saltusFun 0` at `x ∉ S.pts` (`b ∉ S.pts`). -/
theorem rightLimIcc_saltusFun_zero_sub_of_notMem (hnb : ∀ p : S.pts, p.1 ≠ b) {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxp : x ∉ S.pts) :
    rightLimIcc a b (S.saltusFun 0) x - S.saltusFun 0 x = 0 := by
  rw [S.rightLimIcc_saltusFun_zero_sub hnb hx, S.tsum_ite_eq_of_notMem hxp]

/-- Singleton Ross `α`-length of `S.saltusFun 0` at `x ∈ [a, b]` when `b ∉ S.pts`. -/
theorem alphaLengthSingleton_saltusFun_zero (hnb : ∀ p : S.pts, p.1 ≠ b) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    alphaLengthSingleton a b (S.saltusFun 0) x =
      ∑' p : S.pts, if p.1 = x then S.weight p else 0 := by
  rw [alphaLengthSingleton_def, S.leftLimIcc_saltusFun_zero hx,
    S.rightLimIcc_saltusFun_zero_sub hnb hx]

/-- Right continuity of `S.saltusFun 1` at every `x ∈ [a, b]`. -/
theorem rightLimIcc_saltusFun_one {x : ℝ} (hx : x ∈ Set.Icc a b) :
    rightLimIcc a b (S.saltusFun 1) x = S.saltusFun 1 x := by
  have hab : a ≤ b := hx.1.trans hx.2
  refine tendsto_nhds_unique (S.tendsto_rightLimIcc_approxFun hab 1 x)
    ((S.tendsto_sum_approxFinset_of_summable
      (S.summable_weight_mul_heavisideFun 1 x)).congr fun n ↦ ?_)
  rw [show S.approxFun 1 n = S.partialSum (S.approxFinset n) 1 from funext (S.approxFun_def 1 n),
    S.rightLimIcc_partialSum hab (S.approxFinset n) 1 x]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (S.weight p * ·) ?_
  by_cases hxp : x = p.1
  · rw [hxp]
    rcases (S.pts_subset p.2).2.eq_or_lt with heq | hlt
    · simp [heq, hab]
    · simp [rightLimIcc_heavisideFun_sub_self_of_mem_Ico ⟨(S.pts_subset p.2).1, hlt⟩]
  · exact (rightLimIcc_heavisideFun_sub_of_ne hx hxp).symm

/-- Left-hand jump of `S.saltusFun 1` at `x ∈ [a, b]` when `a ∉ S.pts` (reduced `c = 1`). -/
theorem saltusFun_one_sub_leftLimIcc (hna : ∀ p : S.pts, p.1 ≠ a) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    S.saltusFun 1 x - leftLimIcc a b (S.saltusFun 1) x =
      ∑' p : S.pts, if p.1 = x then S.weight p else 0 := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hs_ite : Summable fun p : S.pts ↦ if p.1 = x then S.weight p else 0 :=
    Summable.of_norm_bounded S.summable_abs_weight fun _ ↦ by split_ifs <;> simp
  refine tendsto_nhds_unique
    ((S.tendsto_sum_approxFinset_of_summable (S.summable_weight_mul_heavisideFun 1 x)).sub
      (S.tendsto_leftLimIcc_approxFun hab 1 x))
    ((S.tendsto_sum_approxFinset_of_summable hs_ite).congr fun n ↦ ?_)
  rw [show S.approxFun 1 n = S.partialSum (S.approxFinset n) 1 from funext (S.approxFun_def 1 n),
    S.leftLimIcc_partialSum hab (S.approxFinset n) 1 x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sub]
  by_cases hpx : p.1 = x
  · rw [← hpx]
    have hp := S.pts_subset p.2
    simp [leftLimIcc_heavisideFun_sub_self_of_mem_Ioc ⟨lt_of_le_of_ne hp.1 (hna p).symm, hp.2⟩]
  · simp [hpx, leftLimIcc_heavisideFun_sub_of_ne hx (Ne.symm hpx)]

/-- Left-hand jump of `S.saltusFun 1` at a jump point `x ∈ S.pts` (`a ∉ S.pts`). -/
theorem saltusFun_one_sub_leftLimIcc_of_mem (hna : ∀ p : S.pts, p.1 ≠ a) {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxp : x ∈ S.pts) :
    S.saltusFun 1 x - leftLimIcc a b (S.saltusFun 1) x = S.weight ⟨x, hxp⟩ := by
  rw [S.saltusFun_one_sub_leftLimIcc hna hx, S.tsum_ite_eq_of_mem hxp]

/-- Vanishing left-hand jump of `S.saltusFun 1` at `x ∉ S.pts` (`a ∉ S.pts`). -/
theorem saltusFun_one_sub_leftLimIcc_of_notMem (hna : ∀ p : S.pts, p.1 ≠ a) {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxp : x ∉ S.pts) :
    S.saltusFun 1 x - leftLimIcc a b (S.saltusFun 1) x = 0 := by
  rw [S.saltusFun_one_sub_leftLimIcc hna hx, S.tsum_ite_eq_of_notMem hxp]

/-- Singleton Ross `α`-length of `S.saltusFun 1` at `x ∈ [a, b]` when `a ∉ S.pts`. -/
theorem alphaLengthSingleton_saltusFun_one (hna : ∀ p : S.pts, p.1 ≠ a) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    alphaLengthSingleton a b (S.saltusFun 1) x =
      ∑' p : S.pts, if p.1 = x then S.weight p else 0 := by
  rw [alphaLengthSingleton_def, S.rightLimIcc_saltusFun_one hx,
    S.saltusFun_one_sub_leftLimIcc hna hx]

end Limits

end SaltusSet

end Papers.arxiv_2405_18341
