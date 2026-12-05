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

public import Papers.arxiv_2405_18341.DarbouxHeaviside
public import Papers.arxiv_2405_18341.Integrability

import Papers.arxiv_2405_18341.ConvergenceAndSaltus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Comparison of the Ross-Darboux-Stieltjes and Interior Darboux-Stieltjes Integrals

This module formalizes interior Darboux-Stieltjes integration against left- and right-continuous
saltus integrators, the interior DS-Lebesgue integrability criterion, the necessary and sufficient
jump-cancellation characterization for `RDS = DS`, and the opposite one-sided continuity and
disjoint-discontinuity sufficient conditions, following Section 9 of David Cruz-Uribe, OFS and
Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.dsIntegrableOn_leftSaltus_iff`,
  `Papers.arxiv_2405_18341.dsIntegral_leftSaltus`,
  `Papers.arxiv_2405_18341.dsIntegrableOn_rightSaltus_iff`,
  `Papers.arxiv_2405_18341.dsIntegral_rightSaltus`: interior DS saltus evaluation.
* `Papers.arxiv_2405_18341.dsIntegrableOn_iff_hasAlphaMeasureZero_and_oneSidedLimits`: interior
  DS-Lebesgue integrability criterion.
* `Papers.arxiv_2405_18341.DSIntegrableOn.rdsIntegrableOn`,
  `Papers.arxiv_2405_18341.dsIntegrableOn_and_rdsIntegral_eq_dsIntegral_iff`: full
  characterization of agreement between `RDS` and interior `DS`.
* `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_dsIntegrableOn_of_opposite_continuity`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_dsIntegral_of_opposite_continuity`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_dsIntegrableOn_of_disjoint_discont`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_dsIntegral_of_disjoint_discont`: opposite-continuity
  and disjoint-discontinuity `RDS = DS` theorems.

## Source correspondence

* Section 9, Theorem 9.1:
  `dsIntegrableOn_iff_hasAlphaMeasureZero_and_oneSidedLimits`.
* Section 9, Theorem 9.2:
  `DSIntegrableOn.rdsIntegrableOn`, `rdsIntegrableOn_iff_dsIntegrableOn_of_disjoint_discont`,
  `rdsIntegral_eq_dsIntegral_of_disjoint_discont`.
* Section 9, Theorem 9.3:
  `dsIntegrableOn_and_rdsIntegral_eq_dsIntegral_iff`.
* Section 9, Corollary 9.4 (lines 1956–1966):
  `rdsIntegrableOn_iff_dsIntegrableOn_of_opposite_continuity`,
  `rdsIntegral_eq_dsIntegral_of_opposite_continuity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology

private lemma bvOn_of_monoOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

private lemma exists_pos_bound_on_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩

/-! ### Section 9: Interior DS saltus evaluation, DS-Lebesgue criterion, and RDS vs. DS -/

private lemma nhdsWithin_Icc_inter_Ioi_eq {a b x : ℝ} (hx : x ∈ Set.Ico a b) :
    nhdsWithin x (Set.Icc a b ∩ Set.Ioi x) = nhdsWithin x (Set.Ioi x) :=
  (Set.inter_comm _ _) ▸ nhdsWithin_inter_of_mem'
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2) fun _ hy ↦ ⟨hx.1.trans hy.1.le, hy.2.le⟩)

private lemma nhdsWithin_Icc_inter_Iio_eq {a b x : ℝ} (hx : x ∈ Set.Ioc a b) :
    nhdsWithin x (Set.Icc a b ∩ Set.Iio x) = nhdsWithin x (Set.Iio x) :=
  (Set.inter_comm _ _) ▸ nhdsWithin_inter_of_mem'
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hx.1) fun _ hy ↦ ⟨hy.1.le, hy.2.le.trans hx.2⟩)

private lemma Icc_inter_Ici_eq {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    Set.Icc a b ∩ Set.Ici x = Set.Icc x b := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
  exact ⟨fun ⟨⟨_, hyb⟩, hxy⟩ ↦ ⟨hxy, hyb⟩, fun ⟨hxy, hyb⟩ ↦ ⟨⟨hx.1.trans hxy, hyb⟩, hxy⟩⟩

private lemma Icc_inter_Iic_eq {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    Set.Icc a b ∩ Set.Iic x = Set.Icc a x := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
  exact ⟨fun ⟨⟨hay, _⟩, hyx⟩ ↦ ⟨hay, hyx⟩, fun ⟨hay, hyx⟩ ↦ ⟨⟨hay, hyx.trans hx.2⟩, hyx⟩⟩

private lemma rightLimIcc_eq_of_tendsto_Ioi {a b x l : ℝ} {f : ℝ → ℝ} (hx : x ∈ Set.Ico a b)
    (hl : Filter.Tendsto f (nhdsWithin x (Set.Ioi x)) (nhds l)) : rightLimIcc a b f x = l :=
  rightLimIcc_eq_of_tendsto_Ioc hx (hl.mono_left (nhdsWithin_mono x Set.Ioc_subset_Ioi_self))

private lemma leftLimIcc_eq_of_tendsto_Iio {a b x l : ℝ} {f : ℝ → ℝ} (hx : x ∈ Set.Ioc a b)
    (hl : Filter.Tendsto f (nhdsWithin x (Set.Iio x)) (nhds l)) : leftLimIcc a b f x = l :=
  leftLimIcc_eq_of_tendsto_Ico hx (hl.mono_left (nhdsWithin_mono x Set.Ico_subset_Iio_self))

private lemma dsSaltus_bundle {a b c : ℝ} (hab : a < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {S : SaltusSet a b} (hw_pos : ∀ p : S.pts, 0 < S.weight p) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (F : ℝ → Filter ℝ) [∀ z, (F z).NeBot] (limVal : ℝ → ℝ)
    (hheav_iff : ∀ p : S.pts,
      DSIntegrableOn f (fun x ↦ heavisideFun c (x - p.1)) a b ↔
        ∃ l : ℝ, Filter.Tendsto f (F p.1) (nhds l))
    (hheav_val : ∀ (p : S.pts) (l : ℝ), Filter.Tendsto f (F p.1) (nhds l) →
      limVal p.1 = l ∧ dsIntegral a b f (fun x ↦ heavisideFun c (x - p.1)) = l)
    (hF_mem_Icc : ∀ p : S.pts, Set.Icc a b ∈ F p.1) :
    (DSIntegrableOn f (S.saltusFun c) a b ↔
      ∀ p : S.pts, ∃ l : ℝ, Filter.Tendsto f (F p.1) (nhds l)) ∧
    (DSIntegrableOn f (S.saltusFun c) a b →
      Summable (fun p : S.pts ↦ S.weight p * limVal p.1) ∧
        dsIntegral a b f (S.saltusFun c) = ∑' p : S.pts, S.weight p * limVal p.1) := by
  classical
  have hfwd : DSIntegrableOn f (S.saltusFun c) a b →
      ∀ p : S.pts, ∃ l : ℝ, Filter.Tendsto f (F p.1) (nhds l) := by
    intro hds p₀
    let term : ℝ → ℝ := fun x ↦ S.weight p₀ * heavisideFun c (x - p₀.1)
    let rest : ℝ → ℝ := fun x ↦
      ∑' p : {q : S.pts // q ∉ ({p₀} : Finset S.pts)}, S.weight p.1 * heavisideFun c (x - p.1.1)
    have hsplit : S.saltusFun c = term + rest := by
      ext x; rw [S.saltusFun_def, Pi.add_apply]
      simpa [term, rest] using
        ((S.summable_weight_mul_heavisideFun c x).sum_add_tsum_subtype_compl {p₀}).symm
    have hterm_mono : MonotoneOn term (Set.Icc a b) := fun _ _ _ _ hxy ↦
      mul_le_mul_of_nonneg_left
        (monotone_heavisideFun hc0 hc1 (sub_le_sub_right hxy p₀.1)) (hw_pos p₀).le
    have hrest_mono : MonotoneOn rest (Set.Icc a b) := fun x _ y _ hxy ↦
      ((S.summable_weight_mul_heavisideFun c x).subtype _).tsum_le_tsum
        (fun p ↦ mul_le_mul_of_nonneg_left
          (monotone_heavisideFun hc0 hc1 (sub_le_sub_right hxy p.1.1)) (hw_pos p.1).le)
        ((S.summable_weight_mul_heavisideFun c y).subtype _)
    have hds_term := (dsIntegrableOn_of_integrator_add_mono hterm_mono hrest_mono
      (hsplit ▸ hds)).1
    exact (hheav_iff p₀).mp <| (dsIntegrableOn_congr_integrator (f := f) fun x _ ↦
      show (S.weight p₀)⁻¹ * term x = heavisideFun c (x - p₀.1) by
        dsimp only [term]; rw [← mul_assoc, inv_mul_cancel₀ (hw_pos p₀).ne', one_mul]).mp
      (dsIntegrableOn_integrator_const_mul (S.weight p₀)⁻¹ hds_term)
  have hbwd_and_eq :
      (∀ p : S.pts, ∃ l : ℝ, Filter.Tendsto f (F p.1) (nhds l)) →
      DSIntegrableOn f (S.saltusFun c) a b ∧
        Summable (fun p : S.pts ↦ S.weight p * limVal p.1) ∧
        dsIntegral a b f (S.saltusFun c) = ∑' p : S.pts, S.weight p * limVal p.1 := by
    intro hlim
    have htend : ∀ p : S.pts, Filter.Tendsto f (F p.1) (nhds (limVal p.1)) ∧
        dsIntegral a b f (fun x ↦ heavisideFun c (x - p.1)) = limVal p.1 := fun p ↦ by
      obtain ⟨l, hl⟩ := hlim p; obtain ⟨hl_eq, hds_eq⟩ := hheav_val p l hl
      exact ⟨hl_eq ▸ hl, hl_eq ▸ hds_eq⟩
    obtain ⟨M, _, hfM⟩ := exists_pos_bound_on_Icc hf
    let g : ℝ → ℝ := fun x ↦ if x ∈ S.pts then limVal x else 0
    have hg_bdd : Bornology.IsBounded (g '' Set.Icc a b) :=
      (Metric.isBounded_Icc (-M) M).subset fun _ ⟨x, _, hgx⟩ ↦ by
        rw [← hgx]; dsimp only [g]; split_ifs with hxp
        · refine abs_le.mp (le_of_tendsto (htend ⟨x, hxp⟩).1.abs ?_)
          filter_upwards [hF_mem_Icc ⟨x, hxp⟩] with y hy using hfM y hy
        · exact abs_le.mp (by rw [abs_zero]; exact (abs_nonneg _).trans (hfM a ⟨le_rfl, hab.le⟩))
    have hfin : ∀ T : Finset S.pts, DSIntegrableOn f (S.partialSum T c) a b ∧
        dsIntegral a b f (S.partialSum T c) = ∑ p ∈ T, S.weight p * limVal p.1 := fun T ↦ by
      induction T using Finset.induction_on with
      | empty =>
        rw [show S.partialSum ∅ c = fun _ ↦ 0 by ext x; simp, Finset.sum_empty]
        exact ⟨dsIntegrableOn_integrator_const hab hf 0, dsIntegral_integrator_const a b 0 f⟩
      | @insert p T hp ih =>
        have hp_int := (hheav_iff p).mpr ⟨_, (htend p).1⟩
        have hsum_eq : S.partialSum (insert p T) c =
            (fun x ↦ S.weight p * heavisideFun c (x - p.1)) + S.partialSum T c := by
          ext x; simp only [Pi.add_apply, SaltusSet.partialSum_def, Finset.sum_insert hp]
        have hterm := dsIntegrableOn_integrator_const_mul (S.weight p) hp_int
        rw [hsum_eq, Finset.sum_insert hp]
        exact ⟨dsIntegrableOn_integrator_add hterm ih.1, by
          rw [dsIntegral_integrator_add hterm ih.1,
            dsIntegral_integrator_const_mul (S.weight p) hp_int, (htend p).2, ih.2]⟩
    have hseq : ∀ k, DSIntegrableOn f (S.approxFun c k) a b ∧
        dsIntegral a b f (S.approxFun c k) =
          ∑ p ∈ S.approxFinset k, S.weight p * g p.1 := fun k ↦ by
      have happ : S.approxFun c k = S.partialSum (S.approxFinset k) c := by
        ext x; exact S.approxFun_def c k x
      rw [happ]; obtain ⟨hi, hv⟩ := hfin (S.approxFinset k)
      exact ⟨hi, hv.trans (Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2])⟩
    have hconv := S.tendstoBVNorm_approxFun hab.le c
    refine ⟨dsIntegrableOn_of_tendstoBVNorm hconv fun k ↦ (hseq k).1,
      (S.summable_weight_mul_of_isBounded hg_bdd).congr fun p ↦ by simp [g, p.2], ?_⟩
    exact (tendsto_nhds_unique
      (tendsto_dsIntegral_of_tendstoBVNorm hconv fun k ↦ (hseq k).1)
      ((S.tendsto_sum_approxFinset_mul hg_bdd).congr fun k ↦ ((hseq k).2).symm)).trans
      (tsum_congr fun p ↦ by simp [g, p.2])
  exact ⟨⟨hfwd, fun h ↦ (hbwd_and_eq h).1⟩, fun hds ↦ (hbwd_and_eq (hfwd hds)).2⟩

private lemma mem_Ico_of_leftSaltusSet (a b : ℝ) (α : ℝ → ℝ) (p : (leftSaltusSet a b α).pts) :
    p.1 ∈ Set.Ico a b := by
  have hp := (leftSaltusSet a b α).pts_subset p.2
  rcases isReduced_leftSaltusSet a b α with ⟨h10, _⟩ | ⟨_, hnb⟩
  · norm_num at h10
  · exact ⟨hp.1, lt_of_le_of_ne hp.2 (hnb p)⟩

private lemma mem_Ioc_of_rightSaltusSet (a b : ℝ) (α : ℝ → ℝ) (q : (rightSaltusSet a b α).pts) :
    q.1 ∈ Set.Ioc a b := by
  have hq := (rightSaltusSet a b α).pts_subset q.2
  rcases isReduced_rightSaltusSet a b α with ⟨_, hna⟩ | ⟨h01, _⟩
  · exact ⟨lt_of_le_of_ne hq.1 (hna q).symm, hq.2⟩
  · norm_num at h01

private lemma dsLeftSaltus_bundle {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    (DSIntegrableOn f (leftSaltus a b α) a b ↔
      ∀ p : (leftSaltusSet a b α).pts,
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin p.1 (Set.Ioi p.1)) (nhds l)) ∧
    (DSIntegrableOn f (leftSaltus a b α) a b →
      Summable (fun p : (leftSaltusSet a b α).pts ↦
        (leftSaltusSet a b α).weight p * rightLimIcc a b f p.1) ∧
      dsIntegral a b f (leftSaltus a b α) =
        ∑' p : (leftSaltusSet a b α).pts,
          (leftSaltusSet a b α).weight p * rightLimIcc a b f p.1) := by
  rw [leftSaltus_def]
  refine dsSaltus_bundle hab le_rfl zero_le_one (weight_pos_leftSaltusSet hα) hf
    (fun x ↦ nhdsWithin x (Set.Ioi x)) (rightLimIcc a b f)
    (fun p ↦ dsIntegrableOn_heavisideFun_zero_sub_iff hab (mem_Ico_of_leftSaltusSet a b α p) hf)
    (fun p l hl ↦ ⟨rightLimIcc_eq_of_tendsto_Ioi (mem_Ico_of_leftSaltusSet a b α p) hl,
      dsIntegral_heavisideFun_zero_sub_of_tendsto hab (mem_Ico_of_leftSaltusSet a b α p) hf hl⟩)
    fun p ↦ ?_
  have hp := mem_Ico_of_leftSaltusSet a b α p
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hp.2) fun _ hy ↦ ⟨hp.1.trans hy.1.le, hy.2.le⟩

private lemma dsRightSaltus_bundle {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    (DSIntegrableOn f (rightSaltus a b α) a b ↔
      ∀ q : (rightSaltusSet a b α).pts,
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin q.1 (Set.Iio q.1)) (nhds l)) ∧
    (DSIntegrableOn f (rightSaltus a b α) a b →
      Summable (fun q : (rightSaltusSet a b α).pts ↦
        (rightSaltusSet a b α).weight q * leftLimIcc a b f q.1) ∧
      dsIntegral a b f (rightSaltus a b α) =
        ∑' q : (rightSaltusSet a b α).pts,
          (rightSaltusSet a b α).weight q * leftLimIcc a b f q.1) := by
  rw [rightSaltus_def]
  refine dsSaltus_bundle hab zero_le_one le_rfl (weight_pos_rightSaltusSet hα) hf
    (fun y ↦ nhdsWithin y (Set.Iio y)) (leftLimIcc a b f)
    (fun q ↦ dsIntegrableOn_heavisideFun_one_sub_iff hab (mem_Ioc_of_rightSaltusSet a b α q) hf)
    (fun q l hl ↦ ⟨leftLimIcc_eq_of_tendsto_Iio (mem_Ioc_of_rightSaltusSet a b α q) hl,
      dsIntegral_heavisideFun_one_sub_of_tendsto hab (mem_Ioc_of_rightSaltusSet a b α q) hf hl⟩)
    fun q ↦ ?_
  have hq := mem_Ioc_of_rightSaltusSet a b α q
  exact Filter.mem_of_superset (Ioo_mem_nhdsLT hq.1) fun _ hy ↦ ⟨hy.1.le, hy.2.le.trans hq.2⟩

/-- For `α` monotone on `[a, b]` (`a < b`) and `f` bounded on `[a, b]`, `f` is interior
Darboux-Stieltjes integrable against `leftSaltus a b α` if and only if the right-hand limit of `f`
exists at every jump point in `(leftSaltusSet a b α).pts`. -/
theorem dsIntegrableOn_leftSaltus_iff {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    DSIntegrableOn f (leftSaltus a b α) a b ↔
      ∀ p : (leftSaltusSet a b α).pts,
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin p.1 (Set.Ioi p.1)) (nhds l) :=
  (dsLeftSaltus_bundle hab hα hf).1

/-- For `α` monotone on `[a, b]` and `f ∈ DS_{S_L α}[a, b]`, the interior Darboux-Stieltjes
integral of `f` against `leftSaltus a b α` equals `∑' p, w(p) f(p+)`. -/
theorem dsIntegral_leftSaltus {a b : ℝ} {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : DSIntegrableOn f (leftSaltus a b α) a b) :
    dsIntegral a b f (leftSaltus a b α) =
      ∑' p : (leftSaltusSet a b α).pts,
        (leftSaltusSet a b α).weight p * rightLimIcc a b f p.1 := by
  have hdef := (dsIntegrableOn_def f (leftSaltus a b α) a b).mp hf
  exact ((dsLeftSaltus_bundle hdef.1 hα hdef.2.1).2 hf).2

/-- For `α` monotone on `[a, b]` (`a < b`) and `f` bounded on `[a, b]`, `f` is interior
Darboux-Stieltjes integrable against `rightSaltus a b α` if and only if the left-hand limit of `f`
exists at every jump point in `(rightSaltusSet a b α).pts`. -/
theorem dsIntegrableOn_rightSaltus_iff {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    DSIntegrableOn f (rightSaltus a b α) a b ↔
      ∀ q : (rightSaltusSet a b α).pts,
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin q.1 (Set.Iio q.1)) (nhds l) :=
  (dsRightSaltus_bundle hab hα hf).1

/-- For `α` monotone on `[a, b]` and `f ∈ DS_{S_R α}[a, b]`, the interior Darboux-Stieltjes
integral of `f` against `rightSaltus a b α` equals `∑' q, w(q) f(q-)`. -/
theorem dsIntegral_rightSaltus {a b : ℝ} {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : DSIntegrableOn f (rightSaltus a b α) a b) :
    dsIntegral a b f (rightSaltus a b α) =
      ∑' q : (rightSaltusSet a b α).pts,
        (rightSaltusSet a b α).weight q * leftLimIcc a b f q.1 := by
  have hdef := (dsIntegrableOn_def f (rightSaltus a b α) a b).mp hf
  exact ((dsRightSaltus_bundle hdef.1 hα hdef.2.1).2 hf).2

/-- Lebesgue criterion for interior Darboux-Stieltjes integrability (`[TSI, Theorem 5.19]`): for
`α` monotone on `[a, b]` (`a < b`) and `f` bounded on `[a, b]`, `f ∈ DS_α[a, b]` if and only if
the discontinuity set of `f` has `Gα`-measure zero and at every discontinuity `x` of `α` on
`[a, b]`, `α` is right-continuous or `f(x+)` exists, and `α` is left-continuous or `f(x-)` exists.
-/
theorem dsIntegrableOn_iff_hasAlphaMeasureZero_and_oneSidedLimits {a b : ℝ} (hab : a < b)
    {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    DSIntegrableOn f α a b ↔
      HasAlphaMeasureZero a b (continuousPart a b α) (discontSet a b f) ∧
      (∀ x ∈ discontSet a b α, ContinuousWithinAt α (Set.Icc a b ∩ Set.Ici x) x ∨
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Icc a b ∩ Set.Ioi x)) (nhds l)) ∧
      (∀ x ∈ discontSet a b α, ContinuousWithinAt α (Set.Icc a b ∩ Set.Iic x) x ∨
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Icc a b ∩ Set.Iio x)) (nhds l)) := by
  have hbv := bvOn_of_monoOn hα
  have hG_mono := monotoneOn_continuousPart hα; have hL_mono := monotoneOn_leftSaltus hα
  have hR_mono := monotoneOn_rightSaltus hα
  have hG_cont := continuousOn_continuousPart hbv
  have hG_bv := boundedVariationOn_continuousPart hbv
  have hdec : Set.EqOn α ((continuousPart a b α + leftSaltus a b α) + rightSaltus a b α)
      (Set.Icc a b) := fun x _ ↦ saltus_decomposition_eq a b α x
  have hsplit_iff : DSIntegrableOn f α a b ↔ DSIntegrableOn f (continuousPart a b α) a b ∧
      DSIntegrableOn f (leftSaltus a b α) a b ∧ DSIntegrableOn f (rightSaltus a b α) a b := by
    rw [dsIntegrableOn_congr_integrator hdec]
    refine ⟨fun h ↦ ?_, fun ⟨hG, hL, hR⟩ ↦
      dsIntegrableOn_integrator_add (dsIntegrableOn_integrator_add hG hL) hR⟩
    obtain ⟨hGL, hR⟩ := dsIntegrableOn_of_integrator_add_mono (hG_mono.add hL_mono) hR_mono h
    exact ⟨(dsIntegrableOn_of_integrator_add_mono hG_mono hL_mono hGL).1,
      (dsIntegrableOn_of_integrator_add_mono hG_mono hL_mono hGL).2, hR⟩
  have hG_iff : DSIntegrableOn f (continuousPart a b α) a b ↔
      HasAlphaMeasureZero a b (continuousPart a b α) (discontSet a b f) :=
    (rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrator hG_bv hG_cont).symm.trans
      (rdsIntegrableOn_iff_hasAlphaMeasureZero_of_continuousOn hab hG_mono hG_cont hf)
  have hL_iff : DSIntegrableOn f (leftSaltus a b α) a b ↔
      ∀ x ∈ discontSet a b α, ContinuousWithinAt α (Set.Icc a b ∩ Set.Ici x) x ∨
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Icc a b ∩ Set.Ioi x)) (nhds l) := by
    rw [dsIntegrableOn_leftSaltus_iff hab hα hf]
    refine ⟨fun h x hx ↦ ?_, fun h p ↦ ?_⟩
    · rw [Icc_inter_Ici_eq hx.1, continuousWithinAt_Icc_right_iff_rightLimIcc hbv hx.1]
      by_cases hrc : rightLimIcc a b α x = α x
      · exact Or.inl hrc
      · have hxp : x ∈ (leftSaltusSet a b α).pts := by
          rw [pts_leftSaltusSet hbv]; exact ⟨hx.1, sub_ne_zero.mpr hrc⟩
        rw [nhdsWithin_Icc_inter_Ioi_eq (mem_Ico_of_leftSaltusSet a b α ⟨x, hxp⟩)]
        exact Or.inr (h ⟨x, hxp⟩)
    · have hp_mem : (p : ℝ) ∈ {z ∈ Set.Icc a b | rightLimIcc a b α z - α z ≠ 0} :=
        pts_leftSaltusSet hbv ▸ p.2
      have hp_disc : p.1 ∈ discontSet a b α := ⟨hp_mem.1, fun hc ↦ hp_mem.2 <|
        sub_eq_zero.mpr ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hbv hp_mem.1).mp
          hc).2⟩
      rcases h p.1 hp_disc with hrc | hlim
      · rw [Icc_inter_Ici_eq hp_mem.1, continuousWithinAt_Icc_right_iff_rightLimIcc hbv hp_mem.1]
          at hrc
        exact (hp_mem.2 (sub_eq_zero.mpr hrc)).elim
      · rwa [nhdsWithin_Icc_inter_Ioi_eq (mem_Ico_of_leftSaltusSet a b α p)] at hlim
  have hR_iff : DSIntegrableOn f (rightSaltus a b α) a b ↔
      ∀ x ∈ discontSet a b α, ContinuousWithinAt α (Set.Icc a b ∩ Set.Iic x) x ∨
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Icc a b ∩ Set.Iio x)) (nhds l) := by
    rw [dsIntegrableOn_rightSaltus_iff hab hα hf]
    refine ⟨fun h x hx ↦ ?_, fun h q ↦ ?_⟩
    · rw [Icc_inter_Iic_eq hx.1, continuousWithinAt_Icc_left_iff_leftLimIcc hbv hx.1]
      by_cases hlc : leftLimIcc a b α x = α x
      · exact Or.inl hlc
      · have hxq : x ∈ (rightSaltusSet a b α).pts := by
          rw [pts_rightSaltusSet hbv]; exact ⟨hx.1, sub_ne_zero.mpr (Ne.symm hlc)⟩
        rw [nhdsWithin_Icc_inter_Iio_eq (mem_Ioc_of_rightSaltusSet a b α ⟨x, hxq⟩)]
        exact Or.inr (h ⟨x, hxq⟩)
    · have hq_mem : (q : ℝ) ∈ {z ∈ Set.Icc a b | α z - leftLimIcc a b α z ≠ 0} :=
        pts_rightSaltusSet hbv ▸ q.2
      have hq_disc : q.1 ∈ discontSet a b α := ⟨hq_mem.1, fun hc ↦ hq_mem.2 <|
        sub_eq_zero.mpr ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hbv hq_mem.1).mp
          hc).1.symm⟩
      rcases h q.1 hq_disc with hlc | hlim
      · rw [Icc_inter_Iic_eq hq_mem.1, continuousWithinAt_Icc_left_iff_leftLimIcc hbv hq_mem.1]
          at hlc
        exact (hq_mem.2 (sub_eq_zero.mpr hlc.symm)).elim
      · rwa [nhdsWithin_Icc_inter_Iio_eq (mem_Ioc_of_rightSaltusSet a b α q)] at hlim
  rw [hsplit_iff, hG_iff, hL_iff, hR_iff]

/-- Every function that is interior Darboux-Stieltjes integrable on `[a, b]` with respect to `α`
is Ross-Darboux-Stieltjes integrable on `[a, b]` with respect to `α`. -/
theorem DSIntegrableOn.rdsIntegrableOn {a b : ℝ} {f α : ℝ → ℝ} (h : DSIntegrableOn f α a b) :
    RDSIntegrableOn f α a b := by
  have hmono : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) → DSIntegrableOn f β a b →
      RDSIntegrableOn f β a b := fun hβ hds ↦ by
    have hdef := (dsIntegrableOn_def f _ a b).mp hds; have hbvβ := bvOn_of_monoOn hβ
    have hz := (dsIntegrableOn_iff_hasAlphaMeasureZero_and_oneSidedLimits hdef.1 hβ hdef.2.1).mp
      hds |>.1
    exact (rdsIntegrableOn_iff_continuousPart hbvβ).mpr
      ((rdsIntegrableOn_iff_hasAlphaMeasureZero_of_continuousOn hdef.1
        (monotoneOn_continuousPart hβ) (continuousOn_continuousPart hbvβ) hdef.2.1).mpr hz)
  have hdef := (dsIntegrableOn_def f α a b).mp h
  obtain ⟨hP, hN⟩ := (dsIntegrableOn_iff_pos_neg hdef.2.2.1).mp h
  exact (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hdef.2.2.1).mpr
    ⟨hmono (monotoneOn_posVariationFun hdef.1.le hdef.2.2.1) hP.dsIntegrableOn,
      hmono (monotoneOn_negVariationFun hdef.1.le hdef.2.2.1) hN.dsIntegrableOn⟩

/-- Complete characterization of when a bounded function `f` on `[a, b]` (`a < b`) is interior
Darboux-Stieltjes integrable with respect to a monotone integrator `α` and its RDS and interior DS
integrals agree. -/
theorem dsIntegrableOn_and_rdsIntegral_eq_dsIntegral_iff {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    (DSIntegrableOn f α a b ∧ rdsIntegral a b f α = dsIntegral a b f α) ↔
      RDSIntegrableOn f α a b ∧
      (∀ p : (leftSaltusSet a b α).pts,
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin p.1 (Set.Ioi p.1)) (nhds l)) ∧
      (∀ q : (rightSaltusSet a b α).pts,
        ∃ l : ℝ, Filter.Tendsto f (nhdsWithin q.1 (Set.Iio q.1)) (nhds l)) ∧
      (∑' p : (leftSaltusSet a b α).pts,
        (leftSaltusSet a b α).weight p * (f p.1 - rightLimIcc a b f p.1)) +
      (∑' q : (rightSaltusSet a b α).pts,
        (rightSaltusSet a b α).weight q * (f q.1 - leftLimIcc a b f q.1)) = 0 := by
  let L := leftSaltusSet a b α; let R := rightSaltusSet a b α
  have hbv := bvOn_of_monoOn hα
  have hG_mono := monotoneOn_continuousPart hα; have hL_mono := monotoneOn_leftSaltus hα
  have hR_mono := monotoneOn_rightSaltus hα
  have hG_bv := boundedVariationOn_continuousPart hbv
  have hG_cont := continuousOn_continuousPart hbv
  have hdec : Set.EqOn α ((continuousPart a b α + leftSaltus a b α) + rightSaltus a b α)
      (Set.Icc a b) := fun x _ ↦ saltus_decomposition_eq a b α x
  have hdiff_eq : ∀ (hrds : RDSIntegrableOn f α a b)
      (hdsG : DSIntegrableOn f (continuousPart a b α) a b)
      (hdsL : DSIntegrableOn f (leftSaltus a b α) a b)
      (hdsR : DSIntegrableOn f (rightSaltus a b α) a b),
      rdsIntegral a b f α - dsIntegral a b f α =
        (∑' p : L.pts, L.weight p * (f p.1 - rightLimIcc a b f p.1)) +
        (∑' q : R.pts, R.weight q * (f q.1 - leftLimIcc a b f q.1)) := by
    intro hrds hdsG hdsL hdsR
    have hrdsG := (rdsIntegrableOn_iff_continuousPart hbv).mp hrds
    have hrdsL := (isReducedSaltusFun_leftSaltus a b α).rdsIntegrableOn hab hf
    have hrdsR := (isReducedSaltusFun_rightSaltus a b α).rdsIntegrableOn hab hf
    have hrds_sum : rdsIntegral a b f α = rdsIntegral a b f (continuousPart a b α) +
        rdsIntegral a b f (leftSaltus a b α) + rdsIntegral a b f (rightSaltus a b α) := by
      rw [rdsIntegral_congr (Set.eqOn_refl f _) hdec,
        rdsIntegral_integrator_add (hrdsG.integrator_add hrdsL) hrdsR,
        rdsIntegral_integrator_add hrdsG hrdsL]
    have hds_sum : dsIntegral a b f α = dsIntegral a b f (continuousPart a b α) +
        dsIntegral a b f (leftSaltus a b α) + dsIntegral a b f (rightSaltus a b α) := by
      rw [dsIntegral_congr_integrator f hdec,
        dsIntegral_integrator_add (dsIntegrableOn_integrator_add hdsG hdsL) hdsR,
        dsIntegral_integrator_add hdsG hdsL]
    have hG_eq := rdsIntegral_eq_dsIntegral_of_continuousOn_integrator (f := f) hG_bv hG_cont
    have hrdsL_val : rdsIntegral a b f (leftSaltus a b α) = ∑' p : L.pts, L.weight p * f p.1 := by
      rw [leftSaltus_def]; exact L.rdsIntegral_saltusFun hab (isReduced_leftSaltusSet a b α) hf
    have hrdsR_val : rdsIntegral a b f (rightSaltus a b α) = ∑' q : R.pts, R.weight q * f q.1 := by
      rw [rightSaltus_def]; exact R.rdsIntegral_saltusFun hab (isReduced_rightSaltusSet a b α) hf
    obtain ⟨hsumL_r, hdsL_val⟩ := (dsLeftSaltus_bundle hab hα hf).2 hdsL
    obtain ⟨hsumR_l, hdsR_val⟩ := (dsRightSaltus_bundle hab hα hf).2 hdsR
    have hsubL : (∑' p : L.pts, L.weight p * f p.1) -
        (∑' p : L.pts, L.weight p * rightLimIcc a b f p.1) =
        ∑' p : L.pts, L.weight p * (f p.1 - rightLimIcc a b f p.1) :=
      ((L.summable_weight_mul_of_isBounded hf).tsum_sub hsumL_r).symm.trans
        (tsum_congr fun _ ↦ (mul_sub _ _ _).symm)
    have hsubR : (∑' q : R.pts, R.weight q * f q.1) -
        (∑' q : R.pts, R.weight q * leftLimIcc a b f q.1) =
        ∑' q : R.pts, R.weight q * (f q.1 - leftLimIcc a b f q.1) :=
      ((R.summable_weight_mul_of_isBounded hf).tsum_sub hsumR_l).symm.trans
        (tsum_congr fun _ ↦ (mul_sub _ _ _).symm)
    rw [hrds_sum, hds_sum, hG_eq, hrdsL_val, hrdsR_val, hdsL_val, hdsR_val]; linarith
  refine ⟨fun ⟨hds, heq⟩ ↦ ?_, fun ⟨hrds, hlL, hlR, hsum0⟩ ↦ ?_⟩
  · obtain ⟨hdsGL, hdsR⟩ := dsIntegrableOn_of_integrator_add_mono (hG_mono.add hL_mono) hR_mono
      ((dsIntegrableOn_congr_integrator hdec).mp hds)
    obtain ⟨hdsG, hdsL⟩ := dsIntegrableOn_of_integrator_add_mono hG_mono hL_mono hdsGL
    have hrds := hds.rdsIntegrableOn
    exact ⟨hrds, (dsIntegrableOn_leftSaltus_iff hab hα hf).mp hdsL,
      (dsIntegrableOn_rightSaltus_iff hab hα hf).mp hdsR,
      by linarith [hdiff_eq hrds hdsG hdsL hdsR]⟩
  · have hdsG := (rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrator hG_bv hG_cont).mp
      ((rdsIntegrableOn_iff_continuousPart hbv).mp hrds)
    have hdsL := (dsIntegrableOn_leftSaltus_iff hab hα hf).mpr hlL
    have hdsR := (dsIntegrableOn_rightSaltus_iff hab hα hf).mpr hlR
    exact ⟨(dsIntegrableOn_congr_integrator hdec.symm).mp
        (dsIntegrableOn_integrator_add (dsIntegrableOn_integrator_add hdsG hdsL) hdsR),
      sub_eq_zero.mp ((hdiff_eq hrds hdsG hdsL hdsR).trans hsum0)⟩

private lemma opposite_continuity_saltus_tendsto {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b))
    (hopp : ∀ x ∈ discontSet a b f ∩ discontSet a b α,
      (ContinuousWithinAt α (Set.Icc a b ∩ Set.Ici x) x ∧
        ContinuousWithinAt f (Set.Icc a b ∩ Set.Iic x) x) ∨
      (ContinuousWithinAt α (Set.Icc a b ∩ Set.Iic x) x ∧
        ContinuousWithinAt f (Set.Icc a b ∩ Set.Ici x) x)) :
    (∀ p : (leftSaltusSet a b α).pts,
      Filter.Tendsto f (nhdsWithin p.1 (Set.Ioi p.1)) (nhds (f p.1)) ∧
        rightLimIcc a b f p.1 = f p.1) ∧
    (∀ q : (rightSaltusSet a b α).pts,
      Filter.Tendsto f (nhdsWithin q.1 (Set.Iio q.1)) (nhds (f q.1)) ∧
        leftLimIcc a b f q.1 = f q.1) := by
  have hbv := bvOn_of_monoOn hα
  refine ⟨fun p ↦ ?_, fun q ↦ ?_⟩
  · have hp_mem : (p : ℝ) ∈ {z ∈ Set.Icc a b | rightLimIcc a b α z - α z ≠ 0} :=
      pts_leftSaltusSet hbv ▸ p.2
    have hp_Ico := mem_Ico_of_leftSaltusSet a b α p
    have hp_not_rc : ¬ ContinuousWithinAt α (Set.Icc a b ∩ Set.Ici p.1) p.1 := by
      rw [Icc_inter_Ici_eq hp_mem.1, continuousWithinAt_Icc_right_iff_rightLimIcc hbv hp_mem.1]
      exact sub_ne_zero.mp hp_mem.2
    have hf_rc : ContinuousWithinAt f (Set.Icc a b ∩ Set.Ici p.1) p.1 := by
      by_cases hpf : p.1 ∈ discontSet a b f
      · rcases hopp p.1 ⟨hpf, hp_mem.1, fun hc ↦ hp_not_rc (hc.mono Set.inter_subset_left)⟩ with
          ⟨hrc, _⟩ | ⟨_, hfrc⟩
        · exact (hp_not_rc hrc).elim
        · exact hfrc
      · exact (Classical.byContradiction fun hnc ↦ hpf ⟨hp_mem.1, hnc⟩).mono Set.inter_subset_left
    have htend : Filter.Tendsto f (nhdsWithin p.1 (Set.Ioi p.1)) (nhds (f p.1)) := by
      rw [← nhdsWithin_Icc_inter_Ioi_eq hp_Ico]
      exact hf_rc.tendsto.mono_left
        (nhdsWithin_mono p.1 (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self))
    exact ⟨htend, rightLimIcc_eq_of_tendsto_Ioi hp_Ico htend⟩
  · have hq_mem : (q : ℝ) ∈ {z ∈ Set.Icc a b | α z - leftLimIcc a b α z ≠ 0} :=
      pts_rightSaltusSet hbv ▸ q.2
    have hq_Ioc := mem_Ioc_of_rightSaltusSet a b α q
    have hq_not_lc : ¬ ContinuousWithinAt α (Set.Icc a b ∩ Set.Iic q.1) q.1 := by
      rw [Icc_inter_Iic_eq hq_mem.1, continuousWithinAt_Icc_left_iff_leftLimIcc hbv hq_mem.1]
      exact fun h ↦ hq_mem.2 (sub_eq_zero.mpr h.symm)
    have hf_lc : ContinuousWithinAt f (Set.Icc a b ∩ Set.Iic q.1) q.1 := by
      by_cases hqf : q.1 ∈ discontSet a b f
      · rcases hopp q.1 ⟨hqf, hq_mem.1, fun hc ↦ hq_not_lc (hc.mono Set.inter_subset_left)⟩ with
          ⟨_, hflc⟩ | ⟨hlc, _⟩
        · exact hflc
        · exact (hq_not_lc hlc).elim
      · exact (Classical.byContradiction fun hnc ↦ hqf ⟨hq_mem.1, hnc⟩).mono Set.inter_subset_left
    have htend : Filter.Tendsto f (nhdsWithin q.1 (Set.Iio q.1)) (nhds (f q.1)) := by
      rw [← nhdsWithin_Icc_inter_Iio_eq hq_Ioc]
      exact hf_lc.tendsto.mono_left
        (nhdsWithin_mono q.1 (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self))
    exact ⟨htend, leftLimIcc_eq_of_tendsto_Iio hq_Ioc htend⟩

/-- For `α` monotone on `[a, b]` (`a < b`) and `f` bounded on `[a, b]`, if at every common point
of discontinuity on `[a, b]` either `α` is right-continuous and `f` is left-continuous or `α` is
left-continuous and `f` is right-continuous, then `f ∈ RDS_α[a, b]` iff `f ∈ DS_α[a, b]`. -/
theorem rdsIntegrableOn_iff_dsIntegrableOn_of_opposite_continuity {a b : ℝ} (hab : a < b)
    {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hopp : ∀ x ∈ discontSet a b f ∩ discontSet a b α,
      (ContinuousWithinAt α (Set.Icc a b ∩ Set.Ici x) x ∧
        ContinuousWithinAt f (Set.Icc a b ∩ Set.Iic x) x) ∨
      (ContinuousWithinAt α (Set.Icc a b ∩ Set.Iic x) x ∧
        ContinuousWithinAt f (Set.Icc a b ∩ Set.Ici x) x)) :
    RDSIntegrableOn f α a b ↔ DSIntegrableOn f α a b := by
  obtain ⟨hL, hR⟩ := opposite_continuity_saltus_tendsto hα hopp
  refine ⟨fun hrds ↦ ((dsIntegrableOn_and_rdsIntegral_eq_dsIntegral_iff hab hα hf).mpr
    ⟨hrds, fun p ↦ ⟨f p.1, (hL p).1⟩, fun q ↦ ⟨f q.1, (hR q).1⟩, ?_⟩).1,
    DSIntegrableOn.rdsIntegrableOn⟩
  simp only [(hL _).2, (hR _).2, sub_self, mul_zero, tsum_zero, add_zero]

/-- Under the opposite one-sided continuity condition at common discontinuities of `f` and a
monotone integrator `α` on `[a, b]` (`a < b`), the RDS and interior DS integrals of `f` agree. -/
theorem rdsIntegral_eq_dsIntegral_of_opposite_continuity {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hopp : ∀ x ∈ discontSet a b f ∩ discontSet a b α,
      (ContinuousWithinAt α (Set.Icc a b ∩ Set.Ici x) x ∧
        ContinuousWithinAt f (Set.Icc a b ∩ Set.Iic x) x) ∨
      (ContinuousWithinAt α (Set.Icc a b ∩ Set.Iic x) x ∧
        ContinuousWithinAt f (Set.Icc a b ∩ Set.Ici x) x)) :
    rdsIntegral a b f α = dsIntegral a b f α := by
  by_cases hrds : RDSIntegrableOn f α a b
  · obtain ⟨hL, hR⟩ := opposite_continuity_saltus_tendsto hα hopp
    refine ((dsIntegrableOn_and_rdsIntegral_eq_dsIntegral_iff hab hα hf).mpr
      ⟨hrds, fun p ↦ ⟨f p.1, (hL p).1⟩, fun q ↦ ⟨f q.1, (hR q).1⟩, ?_⟩).2
    simp only [(hL _).2, (hR _).2, sub_self, mul_zero, tsum_zero, add_zero]
  · have hnot : ¬ DSIntegrableOn f α a b :=
      mt (rdsIntegrableOn_iff_dsIntegrableOn_of_opposite_continuity hab hα hf hopp).mpr hrds
    classical rw [rdsIntegral_def, dsIntegral_of_not_dsIntegrableOn hnot]; simp [hrds]

private lemma discontSet_posVariationFun_subset {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    discontSet a b (posVariationFun a b α) ⊆ discontSet a b α := fun _ hx ↦
  ⟨hx.1, fun hc ↦ hx.2 (continuousWithinAt_posVariationFun_of_continuousWithinAt hα hx.1 hc)⟩

private lemma discontSet_negVariationFun_subset {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    discontSet a b (negVariationFun a b α) ⊆ discontSet a b α := fun _ hx ↦
  ⟨hx.1, fun hc ↦ hx.2 (continuousWithinAt_negVariationFun_of_continuousWithinAt hα hx.1 hc)⟩

/-- For any `α ∈ BV[a, b]` (`a < b`) and bounded `f` on `[a, b]`, if `f` and `α` share no points
of discontinuity on `[a, b]`, then `f ∈ RDS_α[a, b]` if and only if `f ∈ DS_α[a, b]`. -/
theorem rdsIntegrableOn_iff_dsIntegrableOn_of_disjoint_discont {a b : ℝ} (hab : a < b)
    {f α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hdisj : Disjoint (discontSet a b f) (discontSet a b α)) :
    RDSIntegrableOn f α a b ↔ DSIntegrableOn f α a b := by
  have hmP := monotoneOn_posVariationFun hab.le hα
  have hmN := monotoneOn_negVariationFun hab.le hα
  have hdisjP := hdisj.mono_right (discontSet_posVariationFun_subset hα)
  have hdisjN := hdisj.mono_right (discontSet_negVariationFun_subset hα)
  rw [rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα, dsIntegrableOn_iff_pos_neg hα,
    rdsIntegrableOn_iff_dsIntegrableOn_of_opposite_continuity hab hmP hf
      (fun _ hx ↦ (Set.disjoint_left.mp hdisjP hx.1 hx.2).elim),
    rdsIntegrableOn_iff_dsIntegrableOn_of_opposite_continuity hab hmN hf
      (fun _ hx ↦ (Set.disjoint_left.mp hdisjN hx.1 hx.2).elim),
    dsIntegrableOn_iff_dsIntegrableMono hmP, dsIntegrableOn_iff_dsIntegrableMono hmN]


/-- For any `α ∈ BV[a, b]` (`a < b`) and bounded `f` on `[a, b]` whose discontinuity set on `[a, b]`
is disjoint from that of `α`, the Ross-Darboux-Stieltjes and interior Darboux-Stieltjes integrals of
`f` agree. -/
theorem rdsIntegral_eq_dsIntegral_of_disjoint_discont {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hdisj : Disjoint (discontSet a b f) (discontSet a b α)) :
    rdsIntegral a b f α = dsIntegral a b f α := by
  by_cases hrds : RDSIntegrableOn f α a b
  · have hds := (rdsIntegrableOn_iff_dsIntegrableOn_of_disjoint_discont hab hα hf hdisj).mp hrds
    have hdisjP := hdisj.mono_right (discontSet_posVariationFun_subset hα)
    have hdisjN := hdisj.mono_right (discontSet_negVariationFun_subset hα)
    rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hrds, dsIntegral_eq_pos_sub_neg hds,
      rdsIntegral_eq_dsIntegral_of_opposite_continuity hab (monotoneOn_posVariationFun hab.le hα)
        hf (fun _ hx ↦ (Set.disjoint_left.mp hdisjP hx.1 hx.2).elim),
      rdsIntegral_eq_dsIntegral_of_opposite_continuity hab (monotoneOn_negVariationFun hab.le hα)
        hf (fun _ hx ↦ (Set.disjoint_left.mp hdisjN hx.1 hx.2).elim)]
  · have hnot : ¬ DSIntegrableOn f α a b :=
      mt (rdsIntegrableOn_iff_dsIntegrableOn_of_disjoint_discont hab hα hf hdisj).mpr hrds
    classical rw [rdsIntegral_def, dsIntegral_of_not_dsIntegrableOn hnot]; simp [hrds]

end Papers.arxiv_2405_18341
