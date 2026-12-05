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

public import Papers.arxiv_2405_18341.DarbouxStieltjes

/-!
# Interior Darboux-Stieltjes Integral Against Shifted Heaviside Integrators

This module characterizes interior Darboux-Stieltjes integrability and evaluates the interior DS
integral against shifted left- and right-continuous Heaviside integrators `H_0(x - x_0)` and
`H_1(x - x_0)` in terms of one-sided limits of the integrand, supporting Section 9 of David
Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.dsIntegrableOn_heavisideFun_zero_sub_iff`,
  `Papers.arxiv_2405_18341.dsIntegral_heavisideFun_zero_sub_of_tendsto`: interior DS criterion
  and value for `H_0(x - x_0)`.
* `Papers.arxiv_2405_18341.dsIntegrableOn_heavisideFun_one_sub_iff`,
  `Papers.arxiv_2405_18341.dsIntegral_heavisideFun_one_sub_of_tendsto`: interior DS criterion
  and value for `H_1(x - x_0)`.

## Source correspondence

* Section 9:
  Heaviside saltus building blocks for interior DS integrability and evaluation.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

private lemma mem_pointSet_insertPt_self {a b : ℝ} (P : IntervalPartition a b) (y : ℝ)
    (hy : y ∈ Set.Icc a b) : y ∈ (P.insertPt y hy).pointSet := by
  rw [P.pointSet_insertPt y hy]; exact Finset.mem_insert_self y P.pointSet
private lemma mem_pointSet_insertPt_of_mem {a b y : ℝ} {P : IntervalPartition a b} (z : ℝ)
    (hz : z ∈ Set.Icc a b) (hy : y ∈ P.pointSet) : y ∈ (P.insertPt z hz).pointSet := by
  rw [P.pointSet_insertPt z hz]; exact Finset.mem_insert_of_mem hy
private lemma exists_pos_abs_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩

/-! ### Interior Darboux-Stieltjes integral against shifted Heaviside integrators -/

section HeavisideDS

variable {a b : ℝ}

private lemma heavisideFun_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : heavisideFun 0 t = 0 :=
  ht.lt_or_eq.elim heavisideFun_of_neg fun h ↦ h ▸ heavisideFun_zero 0
private lemma heavisideFun_one_of_nonneg {t : ℝ} (ht : 0 ≤ t) : heavisideFun 1 t = 1 :=
  ht.lt_or_eq.elim heavisideFun_of_pos fun h ↦ h ▸ heavisideFun_zero 1
private lemma isStepFun_ite_Ioo {p q : ℝ} (hab : a < b) (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b)
    (c d : ℝ) :
    IsStepFun a b (fun x ↦ ite (h := Classical.propDecidable _) (x ∈ Set.Ioo p q) c d) := by
  classical
  let P₀ := IntervalPartition.trivial hab; let P₁ := P₀.insertPt p ⟨hp, hpq.le.trans hq⟩
  let Q := P₁.insertPt q ⟨hp.trans hpq.le, hq⟩
  have hpQ : p ∈ Q.pointSet := mem_pointSet_insertPt_of_mem q _ (mem_pointSet_insertPt_self P₀ p _)
  have hqQ : q ∈ Q.pointSet := mem_pointSet_insertPt_self P₁ q _
  refine isStepFun_iff_exists_partition.mpr ⟨Q, isStepOnPartition_iff_exists_const.mpr fun j ↦ ?_⟩
  by_cases hsub : p ≤ Q.pts j.castSucc ∧ Q.pts j.succ ≤ q
  · exact ⟨c, fun x hx ↦ by
      simp [show x ∈ Set.Ioo p q from ⟨hsub.1.trans_lt hx.1, hx.2.trans_le hsub.2⟩]⟩
  · refine ⟨d, fun x hx ↦ ?_⟩
    have hx' : x ∉ Set.Ioo p q := fun hxpq ↦ hsub ⟨by
      by_contra hlt; push Not at hlt
      exact Q.notMem_openCell_of_mem_pointSet hpQ j ⟨hlt, hxpq.1.trans hx.2⟩, by
      by_contra hgt; push Not at hgt
      exact Q.notMem_openCell_of_mem_pointSet hqQ j ⟨hx.1.trans hxpq.2, hgt⟩⟩
    simp [hx']
private lemma dsIntegral_filter_heaviside_core (hab : a < b) {f β : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b))
    (F : Filter ℝ) [F.NeBot]
    (heval : ∀ g, IsStepFun a b g → {x ∈ Set.Icc a b | g x = dsStepIntegral a b g β} ∈ F)
    (hbuild : ∀ s ∈ F, ∃ U ∈ F, U ⊆ s ∧ ∀ c d : ℝ,
      IsStepFun a b (fun x ↦ ite (h := Classical.propDecidable _) (x ∈ U) c d)) :
    (∀ l : ℝ, Filter.Tendsto f F (nhds l) → DSIntegrableOn f β a b ∧ dsIntegral a b f β = l) ∧
    (DSIntegrableOn f β a b → ∃ l : ℝ, Filter.Tendsto f F (nhds l)) := by
  classical
  obtain ⟨M, _, hfM⟩ := exists_pos_abs_bound hf; refine ⟨fun l hl ↦ ?_, fun h ↦ ?_⟩
  · have hbounds : ∀ ε > 0, l - ε ≤ dsLowerIntegral a b f β ∧
        dsUpperIntegral a b f β ≤ l + ε := fun ε hε ↦ by
      obtain ⟨U, hUF, hUsub, hUstep⟩ :=
        hbuild {x | dist (f x) l < ε} (Metric.tendsto_nhds.mp hl ε hε)
      let u := fun x ↦ ite (h := Classical.propDecidable _) (x ∈ U) (l + ε) M
      let v := fun x ↦ ite (h := Classical.propDecidable _) (x ∈ U) (l - ε) (-M)
      have hu_step := hUstep (l + ε) M; have hv_step := hUstep (l - ε) (-M)
      have hu_mem : u ∈ upperStepSet a b f := ⟨hu_step, fun x hx ↦ by
        dsimp only [u]; split_ifs with hxU
        · have hfl : |f x - l| < ε := by simpa [Real.dist_eq] using hUsub hxU
          linarith [(abs_lt.mp hfl).2]
        · exact (abs_le.mp (hfM x hx)).2⟩
      have hv_mem : v ∈ lowerStepSet a b f := ⟨hv_step, fun x hx ↦ by
        dsimp only [v]; split_ifs with hxU
        · have hfl : |f x - l| < ε := by simpa [Real.dist_eq] using hUsub hxU
          linarith [(abs_lt.mp hfl).1]
        · exact (abs_le.mp (hfM x hx)).1⟩
      obtain ⟨m₁, hm₁U, _, hm₁_eq⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem hUF (heval u hu_step))
      obtain ⟨m₂, hm₂U, _, hm₂_eq⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem hUF (heval v hv_step))
      have hu_eq : dsStepIntegral a b u β = l + ε := hm₁_eq.symm.trans (by simp [u, hm₁U])
      have hv_eq : dsStepIntegral a b v β = l - ε := hm₂_eq.symm.trans (by simp [v, hm₂U])
      exact ⟨hv_eq ▸ dsStepIntegral_le_dsLowerIntegral hf hβ hv_mem,
        hu_eq ▸ dsUpperIntegral_le_dsStepIntegral hf hβ hu_mem⟩
    have hLU := dsLowerIntegral_le_dsUpperIntegral hab hf hβ
    have hl_le : l ≤ dsLowerIntegral a b f β :=
      le_of_forall_pos_lt_add fun ε hε ↦ by linarith [(hbounds (ε / 2) (half_pos hε)).1]
    have hU_le : dsUpperIntegral a b f β ≤ l :=
      le_of_forall_pos_lt_add fun ε hε ↦ by linarith [(hbounds (ε / 2) (half_pos hε)).2]
    have hm : DSIntegrableMono f β a b := ⟨hab, hf, hβ, le_antisymm hLU (hU_le.trans hl_le)⟩
    exact ⟨hm.dsIntegrableOn, hm.dsIntegral_eq_lower.trans (le_antisymm (hLU.trans hU_le) hl_le)⟩
  · have hm := (dsIntegrableOn_iff_dsIntegrableMono hβ).mp h
    let l := dsLowerIntegral a b f β; refine ⟨l, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt
      ((upperStepSet_nonempty hab hf).image _) (lt_add_of_pos_right (dsUpperIntegral a b f β) hε)
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup
      ((lowerStepSet_nonempty hab hf).image _) (sub_lt_self (dsLowerIntegral a b f β) hε)
    filter_upwards [heval u hu.1, heval v hv.1] with x ⟨hxIcc, hu_eq⟩ ⟨_, hv_eq⟩
    have h1 : f x < l + ε :=
      (hu.2 x hxIcc).trans_lt (hu_eq.trans_lt (by simpa [l, hm.2.2.2] using hu_lt))
    have h2 : l - ε < f x := (hv_gt.trans_eq hv_eq.symm).trans_le (hv.2 x hxIcc)
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
private lemma dsIntegral_heaviside_zero_bundle {x₀ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Set.Ico a b)
    {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    (∀ l : ℝ, Filter.Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds l) →
      DSIntegrableOn f (fun x ↦ heavisideFun 0 (x - x₀)) a b ∧
        dsIntegral a b f (fun x ↦ heavisideFun 0 (x - x₀)) = l) ∧
    (DSIntegrableOn f (fun x ↦ heavisideFun 0 (x - x₀)) a b →
      ∃ l : ℝ, Filter.Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds l)) := by
  refine dsIntegral_filter_heaviside_core hab hf
    (fun _ _ _ _ hxy ↦ monotone_heavisideFun le_rfl zero_le_one (sub_le_sub_right hxy x₀))
    (nhdsWithin x₀ (Set.Ioi x₀)) (fun g ⟨_, P, hPg⟩ ↦ ?_) (fun s hs ↦ ?_)
  · let Q := P.insertPt x₀ ⟨hx₀.1, hx₀.2.le⟩
    have hQg : IsStepOnPartition Q g := hPg.mono_refinement (P.isRefinement_insertPt x₀ _)
    obtain ⟨k, hk⟩ := IntervalPartition.mem_pointSet.mp (mem_pointSet_insertPt_self P x₀ _)
    have hk_lt : k.val < Q.n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h ↦ by
      have hl : k = Fin.last Q.n := Fin.ext h; rw [hl, Q.pts_last] at hk; exact hx₀.2.ne hk.symm
    let j₀ : Fin Q.n := ⟨k.val, hk_lt⟩
    have hpts : Q.pts j₀.castSucc = x₀ := (show j₀.castSucc = k from Fin.ext rfl) ▸ hk
    have hd_gt : x₀ < Q.pts j₀.succ := hpts ▸ Q.pts_castSucc_lt_succ j₀
    filter_upwards [Ioo_mem_nhdsGT hd_gt] with x hx
    refine ⟨⟨hx₀.1.trans hx.1.le, hx.2.le.trans (Q.pts_mem_Icc j₀.succ).2⟩, ?_⟩
    rw [dsStepIntegral_eq_with hQg _, dsStepIntegralWith_def, Finset.sum_eq_single j₀]
    · rw [classicalAlphaLength_def, hpts, sub_self, heavisideFun_zero,
        heavisideFun_of_pos (sub_pos.mpr hd_gt), sub_zero, mul_one]
      exact hQg j₀ x (by simpa [IntervalPartition.openCell_def, hpts] using hx)
    · intro j _ hjne; rw [classicalAlphaLength_def]
      rcases hjne.lt_or_gt with hlt | hgt
      · have hle : Q.pts j.succ ≤ x₀ :=
          hpts ▸ Q.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        rw [heavisideFun_zero_of_nonpos (sub_nonpos.mpr hle),
          heavisideFun_zero_of_nonpos (sub_nonpos.mpr ((Q.pts_castSucc_lt_succ j).le.trans hle)),
          sub_self, mul_zero]
      · have hgt1 : x₀ < Q.pts j.castSucc :=
          hd_gt.trans_le (Q.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
        rw [heavisideFun_of_pos (sub_pos.mpr (hgt1.trans (Q.pts_castSucc_lt_succ j))),
          heavisideFun_of_pos (sub_pos.mpr hgt1), sub_self, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    have hgt : x₀ < min (x₀ + δ) b := lt_min (by linarith) hx₀.2
    refine ⟨Set.Ioo x₀ (min (x₀ + δ) b), Ioo_mem_nhdsGT hgt, fun x hx ↦ hsub ⟨?_, hx.1⟩,
      fun c d ↦ isStepFun_ite_Ioo hab hx₀.1 hgt (min_le_right _ _) c d⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2.trans_le (min_le_left (x₀ + δ) b)]
private lemma dsIntegral_heaviside_one_bundle {y₀ : ℝ} (hab : a < b) (hy₀ : y₀ ∈ Set.Ioc a b)
    {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    (∀ l : ℝ, Filter.Tendsto f (nhdsWithin y₀ (Set.Iio y₀)) (nhds l) →
      DSIntegrableOn f (fun x ↦ heavisideFun 1 (x - y₀)) a b ∧
        dsIntegral a b f (fun x ↦ heavisideFun 1 (x - y₀)) = l) ∧
    (DSIntegrableOn f (fun x ↦ heavisideFun 1 (x - y₀)) a b →
      ∃ l : ℝ, Filter.Tendsto f (nhdsWithin y₀ (Set.Iio y₀)) (nhds l)) := by
  refine dsIntegral_filter_heaviside_core hab hf
    (fun _ _ _ _ hxy ↦ monotone_heavisideFun zero_le_one le_rfl (sub_le_sub_right hxy y₀))
    (nhdsWithin y₀ (Set.Iio y₀)) (fun g ⟨_, P, hPg⟩ ↦ ?_) (fun s hs ↦ ?_)
  · let Q := P.insertPt y₀ ⟨hy₀.1.le, hy₀.2⟩
    have hQg : IsStepOnPartition Q g := hPg.mono_refinement (P.isRefinement_insertPt y₀ _)
    obtain ⟨k, hk⟩ :=
      IntervalPartition.mem_pointSet.mp (mem_pointSet_insertPt_self P y₀ ⟨hy₀.1.le, hy₀.2⟩)
    have hk0 : k ≠ 0 := fun h ↦ by rw [h, Q.pts_zero] at hk; exact hy₀.1.ne hk
    let j₀ : Fin Q.n := k.pred hk0
    have hpts : Q.pts j₀.succ = y₀ := by simpa [j₀] using hk
    have hd_lt : Q.pts j₀.castSucc < y₀ := hpts ▸ Q.pts_castSucc_lt_succ j₀
    filter_upwards [Ioo_mem_nhdsLT hd_lt] with x hx
    refine ⟨⟨(Q.pts_mem_Icc j₀.castSucc).1.trans hx.1.le, hx.2.le.trans hy₀.2⟩, ?_⟩
    rw [dsStepIntegral_eq_with hQg _, dsStepIntegralWith_def, Finset.sum_eq_single j₀]
    · rw [classicalAlphaLength_def, hpts, sub_self, heavisideFun_zero,
        heavisideFun_of_neg (sub_neg.mpr hd_lt), sub_zero, mul_one]
      exact hQg j₀ x (by simpa [IntervalPartition.openCell_def, hpts] using hx)
    · intro j _ hjne; rw [classicalAlphaLength_def]
      rcases hjne.lt_or_gt with hlt | hgt
      · have hlt2 : Q.pts j.succ < y₀ :=
          (Q.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans_lt hd_lt
        rw [heavisideFun_of_neg (sub_neg.mpr hlt2),
          heavisideFun_of_neg (sub_neg.mpr ((Q.pts_castSucc_lt_succ j).trans hlt2)),
          sub_self, mul_zero]
      · have hge : y₀ ≤ Q.pts j.castSucc :=
          hpts ▸ Q.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        rw [heavisideFun_one_of_nonneg (sub_nonneg.mpr (hge.trans (Q.pts_castSucc_lt_succ j).le)),
          heavisideFun_one_of_nonneg (sub_nonneg.mpr hge), sub_self, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    have hlt : max (y₀ - δ) a < y₀ := max_lt (by linarith) hy₀.1
    refine ⟨Set.Ioo (max (y₀ - δ) a) y₀, Ioo_mem_nhdsLT hlt, fun x hx ↦ hsub ⟨?_, hx.2⟩,
      fun c d ↦ isStepFun_ite_Ioo hab (le_max_right _ _) hlt hy₀.2 c d⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith [(le_max_left (y₀ - δ) a).trans_lt hx.1]
/-- Characterization of `DSIntegrableOn` against `x ↦ heavisideFun 0 (x - x₀)` (`x₀ ∈ [a, b)`):
integrability holds if and only if the right-hand limit `f(x₀+)` exists (`[TSI, Proposition 5.9]`).
-/
theorem dsIntegrableOn_heavisideFun_zero_sub_iff {x₀ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Set.Ico a b)
    {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    DSIntegrableOn f (fun x ↦ heavisideFun 0 (x - x₀)) a b ↔
      ∃ l : ℝ, Filter.Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds l) :=
  let hb := dsIntegral_heaviside_zero_bundle hab hx₀ hf; ⟨hb.2, fun ⟨l, hl⟩ ↦ (hb.1 l hl).1⟩
/-- Evaluation of `dsIntegral` against `x ↦ heavisideFun 0 (x - x₀)` (`x₀ ∈ [a, b)`) when `f(x₀+)`
exists (`[TSI, Proposition 5.9]`). -/
theorem dsIntegral_heavisideFun_zero_sub_of_tendsto {x₀ l : ℝ} (hab : a < b)
    (hx₀ : x₀ ∈ Set.Ico a b) {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hl : Filter.Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds l)) :
    dsIntegral a b f (fun x ↦ heavisideFun 0 (x - x₀)) = l :=
  ((dsIntegral_heaviside_zero_bundle hab hx₀ hf).1 l hl).2
/-- Characterization of `DSIntegrableOn` against `x ↦ heavisideFun 1 (x - y₀)` (`y₀ ∈ (a, b]`):
integrability holds if and only if the left-hand limit `f(y₀-)` exists (`[TSI, Proposition 5.9]`).
-/
theorem dsIntegrableOn_heavisideFun_one_sub_iff {y₀ : ℝ} (hab : a < b) (hy₀ : y₀ ∈ Set.Ioc a b)
    {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    DSIntegrableOn f (fun x ↦ heavisideFun 1 (x - y₀)) a b ↔
      ∃ l : ℝ, Filter.Tendsto f (nhdsWithin y₀ (Set.Iio y₀)) (nhds l) :=
  let hb := dsIntegral_heaviside_one_bundle hab hy₀ hf; ⟨hb.2, fun ⟨l, hl⟩ ↦ (hb.1 l hl).1⟩
/-- Evaluation of `dsIntegral` against `x ↦ heavisideFun 1 (x - y₀)` (`y₀ ∈ (a, b]`) when `f(y₀-)`
exists (`[TSI, Proposition 5.9]`). -/
theorem dsIntegral_heavisideFun_one_sub_of_tendsto {y₀ l : ℝ} (hab : a < b)
    (hy₀ : y₀ ∈ Set.Ioc a b) {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hl : Filter.Tendsto f (nhdsWithin y₀ (Set.Iio y₀)) (nhds l)) :
    dsIntegral a b f (fun x ↦ heavisideFun 1 (x - y₀)) = l :=
  ((dsIntegral_heaviside_one_bundle hab hy₀ hf).1 l hl).2

end HeavisideDS


end Papers.arxiv_2405_18341
