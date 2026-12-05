module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.CircleExcursion
public import Papers.arxiv_2401_08479.VariationContent

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Circle Lifting and General Dyadic Zig-Zag Infrastructure

Provides circle lifting (`liftIccToCircle`), excursion shift and contour-tree identification for
lifted excursions, piecewise-linear tent building blocks (`unitTent`, `multiTent`), and the
general Section 6 dyadic zig-zag construction `dyadicZigZag K h` of Gröger and Troscheit
(*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479`) under standard Lean
axioms.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Lifting Interval Functions to `UnitAddCircle` -/

/-- Lift a continuous function `g : ℝ → ℝ` on `[0, 1]` satisfying `g 0 = g 1` to
`C(UnitAddCircle, ℝ)`. -/
noncomputable def liftIccToCircle (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1) :
    C(UnitAddCircle, ℝ) :=
  ⟨AddCircle.liftIco 1 0 g,
    AddCircle.liftIco_zero_continuous (p := (1 : ℝ)) (by simpa using h01) (by simpa using hg)⟩

/-- Evaluation of `liftIccToCircle` on `[0, 1)`. -/
@[simp]
theorem liftIccToCircle_coe_Ico (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : liftIccToCircle g hg h01 (t : UnitAddCircle) = g t :=
  AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (by simpa using ht)

/-- Evaluation of `liftIccToCircle` on `[0, 1]` using `g 0 = g 1`. -/
theorem liftIccToCircle_coe_Icc (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : liftIccToCircle g hg h01 (t : UnitAddCircle) = g t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
    rw [h10, liftIccToCircle_coe_Ico g hg h01 (left_mem_Ico.mpr zero_lt_one), h01]
  · exact liftIccToCircle_coe_Ico g hg h01 ⟨ht.1, hlt⟩

/-- For any excursion `g`, `circleExcursion` of its circle lift equals a shift of `g` at some
`s₀ ∈ [0, 1)` where `g s₀ = 0`. -/
theorem circleExcursion_liftIccToCircle_eq {g : ℝ → ℝ} (hg : IsExcursion g) :
    ∃ s₀ ∈ Ico (0 : ℝ) 1, g s₀ = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      circleExcursion (liftIccToCircle g hg.continuousOn (hg.zero_eq.trans hg.one_eq.symm)) t =
        if t ≤ 1 - s₀ then g (s₀ + t) else g (s₀ + t - 1) := by
  have h01 : g 0 = g 1 := hg.zero_eq.trans hg.one_eq.symm
  let f := liftIccToCircle g hg.continuousOn h01
  have hf_nonneg : ∀ x : UnitAddCircle, 0 ≤ f x := fun x ↦ by
    obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
    rw [liftIccToCircle_coe_Ico g hg.continuousOn h01 hs]; exact hg.nonneg (Ico_subset_Icc_self hs)
  have hf_zero : f 0 = 0 := by
    simpa [hg.zero_eq] using
      liftIccToCircle_coe_Ico g hg.continuousOn h01 (left_mem_Ico.mpr zero_lt_one)
  have hf_min : f (circleMinPoint f) = 0 :=
    le_antisymm ((circleMinPoint_le f 0).trans_eq hf_zero) (hf_nonneg _)
  let s₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (circleMinPoint f) : ℝ)
  have hs₀_ico : s₀ ∈ Ico (0 : ℝ) 1 := by
    simpa [s₀] using (AddCircle.equivIco (1 : ℝ) 0 (circleMinPoint f)).2
  have hs₀_coe : (s₀ : UnitAddCircle) = circleMinPoint f := AddCircle.coe_equivIco
  refine ⟨s₀, hs₀_ico, by
    rw [← liftIccToCircle_coe_Ico g hg.continuousOn h01 hs₀_ico, hs₀_coe, hf_min], fun t ht ↦ ?_⟩
  rw [circleExcursion_def, hf_min, sub_zero, ← hs₀_coe, ← AddCircle.coe_add]
  split_ifs with hle
  · exact liftIccToCircle_coe_Icc g hg.continuousOn h01
      ⟨by linarith [hs₀_ico.1, ht.1], by linarith⟩
  · have hper : ((s₀ + t : ℝ) : UnitAddCircle) = ((s₀ + t - 1 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [hper, liftIccToCircle_coe_Ico g hg.continuousOn h01
      ⟨by linarith, by linarith [hs₀_ico.2, ht.2]⟩]

private lemma contourInf_eq_zero_of_mem {g : ℝ → ℝ} (hg : IsExcursion g) {x y s₀ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (min x y) (max x y))
    (hgs₀ : g s₀ = 0) : Metric.contourInf g x y = 0 := by
  refine le_antisymm ?_ (Metric.le_contourInf fun r hr ↦ hg.nonneg
    ⟨(le_min hx.1 hy.1).trans hr.1, hr.2.trans (max_le hx.2 hy.2)⟩)
  simpa [hgs₀] using Metric.contourInf_le_of_mem_Icc hg.continuousOn hx hy hs₀

private lemma contourDist_eq_of_shift {g₁ g : ℝ → ℝ} (hg₁ : IsExcursion g₁) (hg : IsExcursion g)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hgs₀ : g s₀ = 0)
    (hshift : ∀ t ∈ Icc (0 : ℝ) 1, g₁ t = if t ≤ 1 - s₀ then g (s₀ + t) else g (s₀ + t - 1))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    Metric.contourDist g₁ u v =
      Metric.contourDist g (if u ≤ 1 - s₀ then s₀ + u else s₀ + u - 1)
        (if v ≤ 1 - s₀ then s₀ + v else s₀ + v - 1) := by
  wlog huv : u ≤ v generalizing u v
  · rw [Metric.contourDist_comm, this hv hu (le_of_not_ge huv), Metric.contourDist_comm]
  have h1s₀ : 1 - s₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs₀.2, sub_le_self 1 hs₀.1⟩
  have hg₁_1s₀ : g₁ (1 - s₀) = 0 := by
    rw [hshift (1 - s₀) h1s₀]
    simp only [le_rfl, ↓reduceIte]
    rw [show s₀ + (1 - s₀) = 1 by ring, hg.one_eq]
  rcases le_or_gt v (1 - s₀) with hv_le | hv_gt
  · have hu_le : u ≤ 1 - s₀ := huv.trans hv_le
    rw [Metric.contourDist_def, Metric.contourDist_def, hshift u hu, hshift v hv]
    simp only [hu_le, hv_le, ↓reduceIte]
    congr 2
    rw [Metric.contourInf_def, Metric.contourInf_def]
    congr 1
    ext z
    simp only [mem_image, mem_Icc, min_eq_left huv, max_eq_right huv,
      min_eq_left (add_le_add_right huv s₀), max_eq_right (add_le_add_right huv s₀)]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans ht1, ht2.trans hv.2⟩
      refine ⟨s₀ + t, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hshift t ht_mem]
      simp [ht2.trans hv_le]
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have ht_mem : w - s₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hv.2]⟩
      refine ⟨w - s₀, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hshift (w - s₀) ht_mem]
      simp [show w - s₀ ≤ 1 - s₀ by linarith]
  · rcases lt_or_ge u (1 - s₀) with hu_lt | hu_ge
    · have hu_le : u ≤ 1 - s₀ := hu_lt.le
      have hv_not : ¬ v ≤ 1 - s₀ := not_le.mpr hv_gt
      rw [Metric.contourDist_def, Metric.contourDist_def, hshift u hu, hshift v hv]
      simp only [hu_le, hv_not, ↓reduceIte]
      have hinfL : Metric.contourInf g₁ u v = 0 :=
        contourInf_eq_zero_of_mem hg₁ hu hv
          ⟨(min_le_left u v).trans hu_le, hv_gt.le.trans (le_max_right u v)⟩ hg₁_1s₀
      have hsu : s₀ + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₀.1, hu.1], by linarith⟩
      have hsv : s₀ + v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs₀.2, hv.2]⟩
      have hinfR : Metric.contourInf g (s₀ + u) (s₀ + v - 1) = 0 :=
        contourInf_eq_zero_of_mem hg hsu hsv (by
          rw [min_eq_right (by linarith [hs₀.1, hu.1, hv.2]),
            max_eq_left (by linarith [hs₀.1, hu.1, hv.2])]
          exact ⟨by linarith [hs₀.2, hv.2], by linarith [hu.1]⟩) hgs₀
      rw [hinfL, hinfR]
    · by_cases hu_eq : u = 1 - s₀
      · subst hu_eq
        have hv_not : ¬ v ≤ 1 - s₀ := not_le.mpr hv_gt
        rw [Metric.contourDist_def, Metric.contourDist_def, hshift (1 - s₀) h1s₀, hshift v hv]
        simp only [le_rfl, hv_not, ↓reduceIte, show s₀ + (1 - s₀) = 1 by ring, hg.one_eq]
        have hinfL : Metric.contourInf g₁ (1 - s₀) v = 0 :=
          contourInf_eq_zero_of_mem hg₁ h1s₀ hv
            ⟨min_le_left (1 - s₀) v, le_max_left (1 - s₀) v⟩ hg₁_1s₀
        have hsv : s₀ + v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs₀.2, hv.2]⟩
        have hinfR : Metric.contourInf g 1 (s₀ + v - 1) = 0 :=
          contourInf_eq_zero_of_mem hg (right_mem_Icc.mpr zero_le_one) hsv
            ⟨(min_le_right _ _).trans hsv.2, le_max_left _ _⟩ hg.one_eq
        rw [hinfL, hinfR]
      · have hu_gt : 1 - s₀ < u := lt_of_le_of_ne hu_ge (Ne.symm hu_eq)
        have hu_not : ¬ u ≤ 1 - s₀ := not_le.mpr hu_gt
        have hv_not : ¬ v ≤ 1 - s₀ := not_le.mpr hv_gt
        rw [Metric.contourDist_def, Metric.contourDist_def, hshift u hu, hshift v hv]
        simp only [hu_not, hv_not, ↓reduceIte]
        congr 2
        rw [Metric.contourInf_def, Metric.contourInf_def]
        congr 1
        ext z
        simp only [mem_image, mem_Icc, min_eq_left huv, max_eq_right huv,
          min_eq_left (sub_le_sub_right (add_le_add_right huv s₀) 1),
          max_eq_right (sub_le_sub_right (add_le_add_right huv s₀) 1)]
        constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans ht1, ht2.trans hv.2⟩
          refine ⟨s₀ + t - 1, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hshift t ht_mem]
          simp [not_le.mpr (hu_gt.trans_le ht1)]
        · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
          have ht_mem : w + 1 - s₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hv.2]⟩
          have hnot : ¬ w + 1 - s₀ ≤ 1 - s₀ := by linarith
          refine ⟨w + 1 - s₀, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hshift (w + 1 - s₀) ht_mem, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          congr 1; ring

/-- Isometric identification between the real tree `CircleTree (liftIccToCircle g ...)` and
`Metric.ContourTree g hg.continuousOn` for any excursion function `g`. -/
noncomputable def circleTree_liftIccToCircle_isometry {g : ℝ → ℝ} (hg : IsExcursion g) :
    CircleTree (liftIccToCircle g hg.continuousOn (hg.zero_eq.trans hg.one_eq.symm)) ≃ᵢ
      Metric.ContourTree g hg.continuousOn := by
  classical
  let f := liftIccToCircle g hg.continuousOn (hg.zero_eq.trans hg.one_eq.symm)
  let hex := circleExcursion_liftIccToCircle_eq hg
  let s₀ : ℝ := hex.choose
  have hs₀_ico : s₀ ∈ Ico (0 : ℝ) 1 := hex.choose_spec.1
  have hgs₀ : g s₀ = 0 := hex.choose_spec.2.1
  have hshift := hex.choose_spec.2.2
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs₀_ico
  let hf_exc := isExcursion_circleExcursion f
  let shiftPt (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
    if hu : u.1 ≤ 1 - s₀ then
      ⟨s₀ + u.1, by linarith [hs₀.1, u.2.1], by linarith⟩
    else
      ⟨s₀ + u.1 - 1, by linarith, by linarith [hs₀.2, u.2.2]⟩
  have hdist : ∀ u v : Icc (0 : ℝ) 1,
      dist (Metric.contourTreeMk hg.continuousOn (shiftPt u))
        (Metric.contourTreeMk hg.continuousOn (shiftPt v)) =
      dist (circleTreeProj f u) (circleTreeProj f v) := by
    intro u v
    rw [Metric.dist_contourTreeMk, dist_circleTreeProj,
      contourDist_eq_of_shift hf_exc hg hs₀ hgs₀ hshift u.2 v.2]
    dsimp [shiftPt]
    split_ifs <;> rfl
  let fwd : CircleTree f → Metric.ContourTree g hg.continuousOn :=
    fun x ↦ Metric.contourTreeMk hg.continuousOn
      (shiftPt (Classical.choose (Metric.surjective_contourTreeMk hf_exc.continuousOn x)))
  have hfwd_mk : ∀ u : Icc (0 : ℝ) 1,
      fwd (circleTreeProj f u) = Metric.contourTreeMk hg.continuousOn (shiftPt u) := by
    intro u
    have hu := Classical.choose_spec
      (Metric.surjective_contourTreeMk hf_exc.continuousOn (circleTreeProj f u))
    rw [← dist_eq_zero, hdist, circleTreeProj_def f (Classical.choose _)]
    exact dist_eq_zero.mpr hu
  have hfwd_isom : Isometry fwd := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    obtain ⟨u, rfl⟩ := Metric.surjective_contourTreeMk hf_exc.continuousOn x
    obtain ⟨v, rfl⟩ := Metric.surjective_contourTreeMk hf_exc.continuousOn y
    rw [← circleTreeProj_def f u, ← circleTreeProj_def f v, hfwd_mk u, hfwd_mk v, hdist u v]
  have hfwd_surj : Function.Surjective fwd := by
    intro y
    obtain ⟨w, rfl⟩ := Metric.surjective_contourTreeMk hg.continuousOn y
    rcases le_or_gt s₀ w.1 with hsw | hsw
    · let u : Icc (0 : ℝ) 1 := ⟨w.1 - s₀, sub_nonneg.mpr hsw, by linarith [w.2.2, hs₀.1]⟩
      refine ⟨circleTreeProj f u, ?_⟩
      rw [hfwd_mk u]
      have hu : u.1 ≤ 1 - s₀ := by dsimp [u]; linarith [w.2.2]
      simp only [shiftPt, hu, ↓reduceDIte]
      congr 1; ext; dsimp [u]; ring
    · by_cases h0 : w.1 = 0
      · let u₀ : Icc (0 : ℝ) 1 := ⟨1 - s₀, sub_nonneg.mpr hs₀.2, sub_le_self 1 hs₀.1⟩
        refine ⟨circleTreeProj f u₀, ?_⟩
        rw [hfwd_mk u₀]
        have hu₀ : u₀.1 ≤ 1 - s₀ := le_rfl
        simp only [shiftPt, hu₀, ↓reduceDIte]
        rw [Metric.contourTreeMk_eq_iff, Metric.contourDist_def]
        have h1 : s₀ + u₀.1 = 1 := by dsimp [u₀]; ring
        have hinf : Metric.contourInf g 1 w.1 = 0 :=
          contourInf_eq_zero_of_mem hg (right_mem_Icc.mpr zero_le_one) w.2
            ⟨min_le_right 1 w.1, le_max_right 1 w.1⟩ (by rw [h0]; exact hg.zero_eq)
        rw [h0] at hinf
        dsimp only
        rw [h1, h0, hg.one_eq, hg.zero_eq, hinf]
        norm_num
      · let u : Icc (0 : ℝ) 1 := ⟨w.1 + 1 - s₀, by linarith [w.2.1, hs₀.2], by linarith⟩
        refine ⟨circleTreeProj f u, ?_⟩
        rw [hfwd_mk u]
        have hu : ¬ u.1 ≤ 1 - s₀ := by dsimp [u]; linarith [lt_of_le_of_ne w.2.1 (Ne.symm h0)]
        simp only [shiftPt, hu, ↓reduceDIte]
        congr 1; ext; dsimp [u]; ring
  exact
    { toEquiv := Equiv.ofBijective fwd ⟨hfwd_isom.injective, hfwd_surj⟩
      isometry_toFun := hfwd_isom }

/-! ### 2. General Section 6 Dyadic Zig-Zag Setup -/

/-- Standard unit tent function `max 0 (1 - |2 * x - 1|)` supported on `[0, 1]`. -/
def unitTent (x : ℝ) : ℝ := max 0 (1 - |2 * x - 1|)

/-- Vanishing locus characterization for `unitTent`. -/
theorem unitTent_eq_zero_iff {x : ℝ} : unitTent x = 0 ↔ x ≤ 0 ∨ 1 ≤ x := by
  rw [unitTent, max_eq_left_iff, sub_nonpos, le_abs']
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))⟩

private lemma unitTent_eq_two_mul {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1 / 2) :
    unitTent x = 2 * x := by
  rw [unitTent, abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring

private lemma unitTent_eq_two_sub {x : ℝ} (hx0 : 1 / 2 ≤ x) (_hx1 : x ≤ 1) :
    unitTent x = 2 - 2 * x := by
  rw [unitTent, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring

/-- Exact total variation of a single-peak tent function on `[0, 1]`. -/
theorem eVariationOn_tent_shape {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hm1 : MonotoneOn f (Icc 0 c)) (hm2 : MonotoneOn (-f) (Icc c 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) : eVariationOn f (Icc 0 1) = ENNReal.ofReal (2 * f c) := by
  have hv1 : eVariationOn f (Icc 0 c) = ENNReal.ofReal (f c) := by
    have h := hm1.eVariationOn_eq (a := (0 : ℝ)) (b := c) ⟨le_rfl, hc0⟩ ⟨hc0, le_rfl⟩
    rwa [inter_self, hf0, sub_zero] at h
  have hv2 : eVariationOn f (Icc c 1) = ENNReal.ofReal (f c) := by
    have h := hm2.eVariationOn_eq (a := c) (b := (1 : ℝ)) ⟨le_rfl, hc1⟩ ⟨hc1, le_rfl⟩
    rw [inter_self] at h
    rw [← ePVariationOn_one, ← ePVariationOn_neg, ePVariationOn_one, h]; simp [hf1]
  have hadd := eVariationOn.Icc_add_Icc f (s := univ) hc0 hc1 (mem_univ _)
  have hfc : 0 ≤ f c := hf0 ▸ hm1 ⟨le_rfl, hc0⟩ ⟨hc0, le_rfl⟩ hc0
  simp only [univ_inter, hv1, hv2] at hadd
  rw [← hadd, ← ENNReal.ofReal_add hfc hfc, two_mul]

private lemma eVariationOn_unitTent_Icc : eVariationOn unitTent (Icc 0 1) = 2 := by
  have h := eVariationOn_tent_shape (f := unitTent) (c := 1 / 2) (by norm_num) (by norm_num)
    (fun _ hx _ hy _ ↦ by
      rw [unitTent_eq_two_mul hx.1 hx.2, unitTent_eq_two_mul hy.1 hy.2]; linarith)
    (fun _ hx _ hy _ ↦ by
      simp only [Pi.neg_apply]
      rw [unitTent_eq_two_sub hx.1 hx.2, unitTent_eq_two_sub hy.1 hy.2]; linarith)
    (unitTent_eq_zero_iff.mpr (Or.inl le_rfl)) (unitTent_eq_zero_iff.mpr (Or.inr le_rfl))
  rw [h, show unitTent (1 / 2) = 1 by norm_num [unitTent]]; norm_num

/-- Lower bound on `ePVariationOn` from an `M`-step monotone chain of uniform increment `C`. -/
theorem mul_le_ePVariationOn_of_step_chain {p : ℝ} {f : ℝ → ℝ} {s : Set ℝ} {M : ℕ}
    {x : Fin (M + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ s) {C : ℝ≥0∞}
    (hstep : ∀ i : Fin M, C ≤ edist (f (x i.succ)) (f (x i.castSucc)) ^ p) :
    (M : ℝ≥0∞) * C ≤ ePVariationOn p f s := by
  let u : ℕ → ℝ := fun i ↦ if hi : i < M + 1 then x ⟨i, hi⟩ else x (Fin.last M)
  have hu_mono : MonotoneOn u (Iic M) := fun _ ha _ hb hab ↦ by
    dsimp [u]; rw [dite_eq_left (Nat.lt_succ_of_le ha), dite_eq_left (Nat.lt_succ_of_le hb)]
    exact hx_mono.monotone (Fin.mk_le_mk.mpr hab)
  have hu_mem : ∀ i ≤ M, u i ∈ s := fun i hi ↦ by
    dsimp [u]; rw [dite_eq_left (Nat.lt_succ_of_le hi)]; exact hx_mem _
  calc (M : ℝ≥0∞) * C = ∑ _i ∈ Finset.range M, C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range M, edist (f (u (i + 1))) (f (u i)) ^ p :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_range] at hi
          have h1 : u (i + 1) = x (⟨i, hi⟩ : Fin M).succ := by
            dsimp [u, Fin.succ]; exact dite_eq_left (Nat.succ_lt_succ hi)
          have h0 : u i = x (⟨i, hi⟩ : Fin M).castSucc := by
            dsimp [u, Fin.castSucc]; exact dite_eq_left (Nat.lt_succ_of_lt hi)
          rw [h1, h0]; exact hstep ⟨i, hi⟩
    _ ≤ ePVariationOn p f s := ePVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem

/-- Insert decomposition for `Finset.Icc a (c + 1)`. -/
theorem finset_Icc_insert_succ {a c : ℕ} (h : a ≤ c + 1) :
    Finset.Icc a (c + 1) = insert (c + 1) (Finset.Icc a c) := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Sawtooth wave of `k` uniform unit-height tents on `[0, 1]`. -/
def multiTent (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, unitTent ((k : ℝ) * u - (j : ℝ))

private lemma multiTent_eq_zero_of_le_zero (k : ℕ) {u : ℝ} (hu : u ≤ 0) : multiTent k u = 0 :=
  Finset.sum_eq_zero fun j _ ↦ unitTent_eq_zero_iff.mpr (Or.inl <| by
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hu, Nat.cast_nonneg (α := ℝ) j])

private lemma multiTent_eq_zero_of_one_le (k : ℕ) {u : ℝ} (hu : 1 ≤ u) : multiTent k u = 0 :=
  Finset.sum_eq_zero fun j hj ↦ unitTent_eq_zero_iff.mpr (Or.inr <| by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    nlinarith)

/-- On `[j / k, (j + 1) / k]`, `multiTent k` agrees with a single shifted `unitTent`. -/
theorem multiTent_on_subinterval {k j : ℕ} (hj : j < k) {u : ℝ}
    (hu : u ∈ Icc ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k)) :
    multiTent k u = unitTent ((k : ℝ) * u - j) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hu1 : (j : ℝ) ≤ (k : ℝ) * u := (div_le_iff₀' hk_pos).mp hu.1
  have hu2 : (k : ℝ) * u ≤ (j : ℝ) + 1 := by
    have := (le_div_iff₀' hk_pos).mp hu.2; push_cast at this; exact this
  refine Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) fun m _ hm ↦ ?_
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact unitTent_eq_zero_iff.mpr (Or.inr (by linarith))
  · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact unitTent_eq_zero_iff.mpr (Or.inl (by linarith))

private lemma multiTent_le_one (k : ℕ) (u : ℝ) : multiTent k u ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [multiTent]
  · rcases le_or_gt u 0 with hu0 | hu0
    · rw [multiTent_eq_zero_of_le_zero _ hu0]; exact zero_le_one
    · rcases le_or_gt 1 u with hu1 | hu1
      · rw [multiTent_eq_zero_of_one_le _ hu1]; exact zero_le_one
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hj : Nat.floor ((k : ℝ) * u) < k := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
        rw [multiTent_on_subinterval hj
          ⟨(div_le_iff₀' hk_pos).mpr (Nat.floor_le (by positivity)),
           (le_div_iff₀' hk_pos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩]
        exact max_le zero_le_one
          (by linarith [abs_nonneg (2 * ((k : ℝ) * u - ↑⌊(k : ℝ) * u⌋₊) - 1)])

private lemma multiTent_div_eq_zero {k j : ℕ} (hj : j ≤ k) : multiTent k ((j : ℝ) / k) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [multiTent]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact multiTent_eq_zero_of_one_le _ (by rw [div_self hk_pos.ne'])
    · have hmem : (j : ℝ) / k ∈ Icc ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k) :=
        ⟨le_rfl, div_le_div_of_nonneg_right (by push_cast; linarith) hk_pos.le⟩
      rw [multiTent_on_subinterval hlt hmem, mul_div_cancel₀ _ hk_pos.ne', sub_self]
      exact unitTent_eq_zero_iff.mpr (Or.inl le_rfl)

private lemma multiTent_peak {k j : ℕ} (hj : j < k) :
    multiTent k ((2 * (j : ℝ) + 1) / (2 * (k : ℝ))) = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hmem : (2 * (j : ℝ) + 1) / (2 * (k : ℝ)) ∈
      Icc ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k) := by
    constructor <;> rw [div_le_div_iff₀] <;> first | positivity | (push_cast; linarith)
  rw [multiTent_on_subinterval hj hmem, show (k : ℝ) * ((2 * (j : ℝ) + 1) / (2 * (k : ℝ))) - j =
    1 / 2 by field_simp [hk_pos.ne']; ring]; norm_num [unitTent]

private lemma eVariationOn_multiTent_Icc (k : ℕ) :
    eVariationOn (multiTent k) (Icc 0 1) = (2 * k : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz : EqOn (multiTent 0) (fun _ ↦ 0) (Icc 0 1) := fun _ _ ↦ by simp [multiTent]
    rw [← ePVariationOn_one, ePVariationOn.congr hz, ePVariationOn_const zero_lt_one]; simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hseg : ∀ j < k,
      eVariationOn (multiTent k) (Icc ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k)) = 2 := fun j hj ↦ by
    let φ : ℝ → ℝ := fun u ↦ (k : ℝ) * u - j
    have hφ_img : φ '' Icc ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k) = Icc 0 1 := by
      ext v; simp only [φ, mem_image, mem_Icc]
      refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hu_eq⟩ ↦ ?_, fun ⟨hv0, hv1⟩ ↦
        ⟨(v + j) / k, ⟨div_le_div_of_nonneg_right (by linarith) hk_pos.le, by
          push_cast; exact div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩,
          by field_simp [hk_pos.ne']; ring⟩⟩
      have := (div_le_iff₀' hk_pos).mp hu1
      have := (le_div_iff₀' hk_pos).mp hu2; push_cast at this; rw [← hu_eq]
      exact ⟨by linarith, by linarith⟩
    rw [← ePVariationOn_one, ePVariationOn.congr (fun _ hu ↦ multiTent_on_subinterval hj hu)]
    change ePVariationOn 1 (unitTent ∘ φ) _ = 2
    rw [ePVariationOn.comp_eq_of_monotoneOn unitTent φ
      (fun _ _ _ _ huv ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left huv hk_pos.le) _),
      hφ_img, ePVariationOn_one, eVariationOn_unitTent_Icc]
  have hind : ∀ m ≤ k, eVariationOn (multiTent k) (Icc 0 ((m : ℝ) / k)) = (2 * m : ℝ≥0∞) := by
    intro m hm; induction m with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_div, mul_zero]; rw [← ePVariationOn_one]
      exact ePVariationOn_subsingleton zero_lt_one _ (by simp [Set.Subsingleton])
    | succ m ih =>
      have hadd := eVariationOn.Icc_add_Icc (multiTent k) (s := univ)
        (a := 0) (b := (m : ℝ) / k) (c := ((m + 1 : ℕ) : ℝ) / k) (by positivity)
        (div_le_div_of_nonneg_right (by push_cast; linarith) hk_pos.le) (mem_univ _)
      simp only [univ_inter] at hadd; rw [← hadd, ih (Nat.le_of_succ_le hm), hseg m hm]
      push_cast; ring
  simpa [div_self hk_pos.ne'] using hind k le_rfl

private lemma dyadic_block_half {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [show -((n - 1 : ℕ) : ℤ) = (1 : ℤ) + -(n : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]

private lemma dyadic_block_inv (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
  rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_add zero_lt_two]; simp

/-- Dyadic sequence `2^{-n}` tends to `0`. -/
theorem tendsto_zpow_two_neg :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
    ext n; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- General Section 6 dyadic zig-zag function on `[0, 1]` with `K n` triangular peaks of height
`h n` on `[2^{-n}, 2^{-(n-1)}]` for `n ≥ 1`, vanishing outside `(0, 1)`. -/
noncomputable def dyadicZigZag (K : ℕ → ℕ) (h : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else h n * multiTent (K n) ((t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n)

private lemma dyadicZigZag_term_eq_zero_of_not_Ioo {K : ℕ → ℕ} {h : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∉ Ioo ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) :
    (if n = 0 then 0
      else h n * multiTent (K n) ((t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n)) = 0 := by
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht; rcases ht with hle | hge
  · rw [multiTent_eq_zero_of_le_zero (K n)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by positivity)), mul_zero]
  · have hge1 : 1 ≤ (t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n := by
      rw [dyadic_block_half hn] at hge
      calc (1 : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := (dyadic_block_inv n).symm
        _ ≤ (t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n := by gcongr; linarith
    rw [multiTent_eq_zero_of_one_le (K n) hge1, mul_zero]

/-- On the dyadic block `[2^{-n}, 2^{-(n-1)}]`, `dyadicZigZag K h` reduces to the `n`-th term. -/
theorem dyadicZigZag_eq_on_block (K : ℕ → ℕ) (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) :
    dyadicZigZag K h t = h n * multiTent (K n) ((t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n) := by
  have hsingle : ∀ m : ℕ, m ≠ n →
      (if m = 0 then 0
        else h m * multiTent (K m) ((t - (2 : ℝ) ^ (-(m : ℤ))) * (2 : ℝ) ^ m)) = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp
    · refine dyadicZigZag_term_eq_zero_of_not_Ioo hm1 fun hmem ↦ ?_
      rcases lt_or_gt_of_ne hm with hmn | hnm
      · have : (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [ht.2, hmem.1]
      · have : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [ht.1, hmem.2]
  rw [dyadicZigZag, tsum_eq_single n hsingle, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]

/-- Outside `(0, 1)`, `dyadicZigZag K h` vanishes identically. -/
theorem dyadicZigZag_eq_zero_of_not_mem (K : ℕ → ℕ) (h : ℕ → ℝ) {t : ℝ}
    (ht : t ∉ Ioo (0 : ℝ) 1) : dyadicZigZag K h t = 0 := by
  have hzero : ∀ n : ℕ,
      (if n = 0 then 0
        else h n * multiTent (K n) ((t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n)) = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp
    · refine dyadicZigZag_term_eq_zero_of_not_Ioo hn1 fun hmem ↦ ht
        ⟨lt_trans (by positivity) hmem.1, hmem.2.trans_le
          ((zpow_le_zpow_right₀ (by norm_num) (by omega : -((n - 1 : ℕ) : ℤ) ≤ 0)).trans_eq
            (zpow_zero 2))⟩
  rw [dyadicZigZag, tsum_congr hzero, tsum_zero]

/-- At every dyadic point `2^{-k}`, `dyadicZigZag K h` vanishes. -/
theorem dyadicZigZag_zpow_eq_zero (K : ℕ → ℕ) (h : ℕ → ℝ) (k : ℕ) :
    dyadicZigZag K h ((2 : ℝ) ^ (-(k : ℤ))) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact dyadicZigZag_eq_zero_of_not_mem K h (by simp)
  · rw [dyadicZigZag_eq_on_block K h hk ⟨le_rfl, zpow_le_zpow_right₀ (by norm_num) (by omega)⟩,
      sub_self, zero_mul, multiTent_eq_zero_of_le_zero _ le_rfl, mul_zero]

private lemma exists_dyadic_block_of_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, 1 ≤ n ∧ t ∈ Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ))) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t⁻¹ (by norm_num : (1 : ℝ) < 2)
  classical
  let hex : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ t := ⟨m, by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) ht.1]; exact hm.le⟩
  let n : ℕ := Nat.find hex
  have hn_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ t := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · exfalso; rw [hn0] at hn_le; simp at hn_le; linarith [ht.2]
  · exact ⟨n, hn_pos, hn_le, le_of_not_gt fun hgt ↦
      Nat.find_min hex (by omega : n - 1 < n) hgt.le⟩

/-- `dyadicZigZag K h` is everywhere nonnegative when `h n ≥ 0` for all `n ≥ 1`. -/
theorem dyadicZigZag_nonneg {K : ℕ → ℕ} {h : ℕ → ℝ} (hh : ∀ n ≥ 1, 0 ≤ h n) (t : ℝ) :
    0 ≤ dyadicZigZag K h t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · obtain ⟨n, hn, hmem⟩ := exists_dyadic_block_of_Ioo ht
    rw [dyadicZigZag_eq_on_block K h hn hmem]
    exact mul_nonneg (hh n hn) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  · rw [dyadicZigZag_eq_zero_of_not_mem K h ht]

/-- On the dyadic block `[2^{-n}, 2^{-(n-1)}]`, `dyadicZigZag K h` is bounded above by `h n`. -/
theorem dyadicZigZag_le_h {K : ℕ → ℕ} {h : ℕ → ℝ} (hh : ∀ n ≥ 1, 0 ≤ h n) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) :
    dyadicZigZag K h t ≤ h n := by
  rw [dyadicZigZag_eq_on_block K h hn ht]
  exact mul_le_of_le_one_right (hh n hn) (multiTent_le_one _ _)

/-- Uniform upper bound on `[0, 2^{-k}]` from block height bounds on `n ≥ k + 1`. -/
theorem dyadicZigZag_le_of_le_zpow {K : ℕ → ℕ} {h : ℕ → ℝ} (hh : ∀ n ≥ 1, 0 ≤ h n) {k : ℕ}
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ n ≥ k + 1, h n ≤ B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ)))) : dyadicZigZag K h t ≤ B := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [dyadicZigZag_eq_zero_of_not_mem K h (by simp)]; exact hB0
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [dyadicZigZag_zpow_eq_zero]; exact hB0
    · have hk_le1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k : ℤ) ≤ 0)
      obtain ⟨n, hn1, hmem⟩ := exists_dyadic_block_of_Ioo ⟨ht0, ht_lt.trans_le hk_le1⟩
      have hnk : k + 1 ≤ n := by
        by_contra! hlt
        have : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [hmem.1, ht_lt]
      exact (dyadicZigZag_le_h hh hn1 hmem).trans (hB n hnk)

/-- Valley values of `dyadicZigZag K h` vanish at `2^{-n} + (j / K n) * 2^{-n}`. -/
theorem dyadicZigZag_valley (K : ℕ → ℕ) (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j ≤ K n) :
    dyadicZigZag K h ((2 : ℝ) ^ (-(n : ℤ)) + ((j : ℝ) / (K n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ))) =
      0 := by
  rcases Nat.eq_zero_or_pos (K n) with hK | hK
  · simp only [hK, CharP.cast_eq_zero, div_zero, zero_mul, add_zero]
    exact dyadicZigZag_zpow_eq_zero K h n
  · have hj_le1 : (j : ℝ) / (K n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hK)).mpr (by exact_mod_cast hj)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    rw [dyadicZigZag_eq_on_block K h hn ⟨le_add_of_nonneg_right (by positivity), by
        rw [dyadic_block_half hn]; nlinarith⟩,
      add_sub_cancel_left, mul_assoc, dyadic_block_inv, mul_one, multiTent_div_eq_zero hj, mul_zero]

/-- Peak values of `dyadicZigZag K h` equal `h n` at
`2^{-n} + ((2*j + 1) / (2 * K n)) * 2^{-n}`. -/
theorem dyadicZigZag_peak (K : ℕ → ℕ) (h : ℕ → ℝ) {n j : ℕ} (hn : 1 ≤ n) (hj : j < K n) :
    dyadicZigZag K h
        ((2 : ℝ) ^ (-(n : ℤ)) +
          ((2 * (j : ℝ) + 1) / (2 * (K n : ℝ))) * (2 : ℝ) ^ (-(n : ℤ))) =
      h n := by
  have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hfrac : (2 * (j : ℝ) + 1) / (2 * (K n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (j : ℝ) + 1 ≤ K n := by exact_mod_cast hj
    linarith
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  rw [dyadicZigZag_eq_on_block K h hn ⟨le_add_of_nonneg_right (by positivity), by
      rw [dyadic_block_half hn]; nlinarith⟩,
    add_sub_cancel_left, mul_assoc, dyadic_block_inv, mul_one, multiTent_peak hj, mul_one]

/-- When `h n ≥ 0` for `n ≥ 1` and `h n → 0`, `dyadicZigZag K h` is an excursion on `[0, 1]`. -/
theorem isExcursion_dyadicZigZag {K : ℕ → ℕ} {h : ℕ → ℝ} (hh0 : ∀ n ≥ 1, 0 ≤ h n)
    (hh_tend : Tendsto h atTop (𝓝 0)) : IsExcursion (dyadicZigZag K h) := by
  have hfin_cont : ∀ N : ℕ, ContinuousOn (dyadicZigZag K h) (Ici ((2 : ℝ) ^ (-(N : ℤ)))) := by
    intro N
    have hcongr : EqOn (dyadicZigZag K h)
        (fun t ↦ ∑ n ∈ Finset.Icc 1 N,
          h n * multiTent (K n) ((t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n))
        (Ici ((2 : ℝ) ^ (-(N : ℤ)))) := fun t ht ↦ by
      rw [dyadicZigZag, tsum_eq_sum (s := Finset.Icc 1 N)]
      · exact Finset.sum_congr rfl fun n hn ↦
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by rw [Finset.mem_Icc] at hn; omega)
      · intro n hn; rw [Finset.mem_Icc, not_and_or, not_le] at hn
        rcases hn with hlt0 | hgtN
        · simp [show n = 0 by omega]
        · refine dyadicZigZag_term_eq_zero_of_not_Ioo (by omega) fun hmem ↦ ?_
          have : (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith [mem_Ici.mp ht, hmem.2]
    exact ContinuousOn.congr
      (Continuous.continuousOn (by simp only [multiTent, unitTent]; fun_prop)) hcongr
  have hcont_Icc : ContinuousOn (dyadicZigZag K h) (Icc 0 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hh_tend) (ε / 2) (by positivity)
      refine ⟨(2 : ℝ) ^ (-(N : ℤ)), by positivity, fun y hy hyd ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at hyd
      have hy_bd := dyadicZigZag_le_of_le_zpow (K := K) (B := ε / 2) hh0 (by positivity)
        (fun n hn ↦ le_of_lt <| by
          have hNn := hN n (by omega)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hh0 n (by omega))] at hNn)
        ⟨hy.1, hyd.le⟩
      rw [dyadicZigZag_eq_zero_of_not_mem K h (t := 0) (by simp), Real.dist_eq, sub_zero,
        abs_of_nonneg (dyadicZigZag_nonneg hh0 y)]
      linarith
    · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t⁻¹ (by norm_num : (1 : ℝ) < 2)
      have hmt : (2 : ℝ) ^ (-(m : ℤ)) < t := by
        rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) ht0]; exact hm
      exact ((hfin_cont m).continuousWithinAt hmt.le).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ici_mem_nhds hmt))
  exact isExcursion_iff.mpr ⟨hcont_Icc, dyadicZigZag_eq_zero_of_not_mem K h (by simp),
    dyadicZigZag_eq_zero_of_not_mem K h (by simp), fun x _ ↦ dyadicZigZag_nonneg hh0 x⟩

/-- Exact `1`-variation upper bound on `[2^{-k}, 1]` of `dyadicZigZag K h`. -/
theorem ePVariationOn_one_dyadicZigZag_Icc_le {K : ℕ → ℕ} {h : ℕ → ℝ} (hh0 : ∀ n ≥ 1, 0 ≤ h n)
    (k : ℕ) :
    ePVariationOn 1 (dyadicZigZag K h) (Icc ((2 : ℝ) ^ (-(k : ℤ))) 1) ≤
      ENNReal.ofReal (∑ n ∈ Finset.Icc 1 k, 2 * (K n : ℝ) * h n) := by
  have hblock : ∀ n : ℕ, 1 ≤ n →
      eVariationOn (dyadicZigZag K h)
        (Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) ≤
        ENNReal.ofReal (2 * (K n : ℝ) * h n) := fun n hn ↦ by
    let φ : ℝ → ℝ := fun t ↦ (t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n
    have hφ_maps : MapsTo φ (Icc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ))))
        (Icc 0 1) := fun t ht ↦ ⟨mul_nonneg (sub_nonneg.mpr ht.1) (by positivity), by
      rw [dyadic_block_half hn] at ht
      calc (t - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n
          ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := by gcongr; linarith [ht.2]
        _ = 1 := dyadic_block_inv n⟩
    rw [← ePVariationOn_one, ePVariationOn.congr (fun _ ht ↦ dyadicZigZag_eq_on_block K h hn ht)]
    change ePVariationOn 1 (h n • (multiTent (K n) ∘ φ)) _ ≤ _
    rw [ePVariationOn_const_smul zero_le_one, ENNReal.rpow_one, Real.eNorm_of_nonneg (hh0 n hn)]
    refine (mul_le_mul_of_nonneg_left
      ((ePVariationOn.comp_le_of_monotoneOn (multiTent (K n)) φ
        (fun _ _ _ _ huv ↦ mul_le_mul_of_nonneg_right (sub_le_sub_right huv _) (by positivity))
        hφ_maps).trans (by rw [ePVariationOn_one, eVariationOn_multiTent_Icc])) bot_le).trans ?_
    rw [show (2 * K n : ℝ≥0∞) = ENNReal.ofReal (2 * (K n : ℝ)) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast]; norm_num,
      ← ENNReal.ofReal_mul (hh0 n hn), mul_comm (h n)]
  rw [ePVariationOn_one]
  induction k with
  | zero =>
    simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, Finset.Icc_eq_empty_of_lt one_pos,
      Finset.sum_empty, ENNReal.ofReal_zero]; rw [← ePVariationOn_one]
    exact le_of_eq (ePVariationOn_subsingleton zero_lt_one _
      fun x hx y hy ↦ by linarith [hx.1, hx.2, hy.1, hy.2])
  | succ k ih =>
    have hle1 : -((k + 1 : ℕ) : ℤ) ≤ -(k : ℤ) := by omega
    have hadd := eVariationOn.Icc_add_Icc (dyadicZigZag K h) (s := univ)
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle1)
      ((zpow_le_zpow_right₀ (by norm_num) (by omega : -(k : ℤ) ≤ 0)).trans_eq (zpow_zero 2))
      (mem_univ _)
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 k, 2 * (K n : ℝ) * h n :=
      Finset.sum_nonneg fun n hn ↦ mul_nonneg (by positivity) (hh0 n (Finset.mem_Icc.mp hn).1)
    simp only [univ_inter] at hadd
    rw [← hadd, finset_Icc_insert_succ (by omega), Finset.sum_insert (by simp),
      ENNReal.ofReal_add (mul_nonneg (by positivity) (hh0 (k + 1) (by omega))) hsum_nn]
    exact add_le_add (hblock (k + 1) (by omega)) ih

private lemma exists_step_chain_multiTent {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ x : Fin (2 * k * m + 1) → ℝ, StrictMono x ∧ x 0 = 0 ∧ x (Fin.last (2 * k * m)) = 1 ∧
      ∀ i : Fin (2 * k * m),
        |multiTent k (x i.succ) - multiTent k (x i.castSucc)| = (1 : ℝ) / m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let x : Fin (2 * k * m + 1) → ℝ := fun q ↦ (q.1 : ℝ) / (2 * k * m)
  refine ⟨x, fun _ _ hab ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity),
    by simp [x], by dsimp [x, Fin.last]; push_cast; field_simp [hk_pos.ne', hm_pos.ne'],
    fun i ↦ ?_⟩
  let j : ℕ := i.1 / (2 * m)
  let r : ℕ := i.1 % (2 * m)
  have hj_lt : j < k := Nat.div_lt_of_lt_mul (by linarith [i.2])
  have hr_lt : r < 2 * m := Nat.mod_lt _ (by omega)
  have hi_eq : i.1 = 2 * m * j + r := (Nat.div_add_mod i.1 (2 * m)).symm
  have hval : ∀ q ∈ Icc (2 * m * j) (2 * m * j + 2 * m),
      multiTent k ((q : ℝ) / (2 * k * m)) =
        unitTent (((q - 2 * m * j : ℕ) : ℝ) / (2 * m)) := fun q hq ↦ by
    have hmem : (q : ℝ) / (2 * k * m) ∈ Icc ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k) := by
      constructor <;> rw [div_le_div_iff₀] <;> first | positivity |
        (have : (2 * m * j : ℝ) ≤ q := by exact_mod_cast hq.1
         have : (q : ℝ) ≤ 2 * m * j + 2 * m := by exact_mod_cast hq.2
         push_cast; nlinarith)
    rw [multiTent_on_subinterval hj_lt hmem, Nat.cast_sub hq.1]
    push_cast; congr 1; field_simp [hk_pos.ne', hm_pos.ne']
  change |multiTent k ((↑(i.1 + 1) : ℝ) / (2 * k * m)) -
    multiTent k ((↑i.1 : ℝ) / (2 * k * m))| = _
  rw [hval (i.1 + 1) ⟨by omega, by omega⟩, hval i.1 ⟨by omega, by omega⟩,
    show i.1 - 2 * m * j = r by omega, show i.1 + 1 - 2 * m * j = r + 1 by omega]
  have h01 : ∀ s ≤ 2 * m, (s : ℝ) / (2 * m) ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hs)⟩
  rcases le_or_gt (r + 1) m with hrm | hmr
  · have hle : ∀ s ≤ m, (s : ℝ) / (2 * m) ≤ 1 / 2 := fun s hs ↦
      (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by norm_cast; omega)
    rw [unitTent_eq_two_mul (h01 _ hr_lt).1 (hle _ hrm),
      unitTent_eq_two_mul (h01 _ hr_lt.le).1 (hle _ (by omega))]; push_cast
    rw [show 2 * (((r : ℝ) + 1) / (2 * m)) - 2 * ((r : ℝ) / (2 * m)) = 1 / m by
      field_simp [hm_pos.ne']; ring, abs_of_pos (one_div_pos.mpr hm_pos)]
  · have hge : ∀ s : ℕ, m ≤ s → 1 / 2 ≤ (s : ℝ) / (2 * m) := fun s hs ↦
      (div_le_div_iff₀ zero_lt_two (by positivity)).mpr (by norm_cast; omega)
    rw [unitTent_eq_two_sub (hge _ (by omega)) (h01 _ hr_lt).2,
      unitTent_eq_two_sub (hge _ (by omega)) (h01 _ hr_lt.le).2]; push_cast
    rw [show (2 - 2 * (((r : ℝ) + 1) / (2 * m))) - (2 - 2 * ((r : ℝ) / (2 * m))) = -(1 / m) by
      field_simp [hm_pos.ne']; ring, abs_neg, abs_of_pos (one_div_pos.mpr hm_pos)]

private lemma concat_step_chain {g : ℝ → ℝ} {r u v w : ℝ} {M₁ M₂ : ℕ}
    {x₁ : Fin (M₁ + 1) → ℝ} {x₂ : Fin (M₂ + 1) → ℝ}
    (hx₁_mono : StrictMono x₁) (hx₁_0 : x₁ 0 = u) (hx₁_last : x₁ (Fin.last M₁) = v)
    (hx₁_step : ∀ i : Fin M₁, |g (x₁ i.succ) - g (x₁ i.castSucc)| = r)
    (hx₂_mono : StrictMono x₂) (hx₂_0 : x₂ 0 = v) (hx₂_last : x₂ (Fin.last M₂) = w)
    (hx₂_step : ∀ i : Fin M₂, |g (x₂ i.succ) - g (x₂ i.castSucc)| = r) :
    ∃ x : Fin (M₁ + M₂ + 1) → ℝ, StrictMono x ∧ x 0 = u ∧ x (Fin.last (M₁ + M₂)) = w ∧
      ∀ i : Fin (M₁ + M₂), |g (x i.succ) - g (x i.castSucc)| = r := by
  let x : Fin (M₁ + M₂ + 1) → ℝ := fun i ↦
    if h : i.1 ≤ M₁ then x₁ ⟨i.1, Nat.lt_succ_of_le h⟩ else x₂ ⟨i.1 - M₁, by omega⟩
  have hx_ge : ∀ (j : Fin (M₁ + M₂ + 1)) (hj : M₁ ≤ j.1), x j = x₂ ⟨j.1 - M₁, by omega⟩ :=
    fun j hj ↦ by
      dsimp [x]; split_ifs with h
      · rw [show (⟨j.1, Nat.lt_succ_of_le h⟩ : Fin (M₁ + 1)) = Fin.last M₁ from
            Fin.ext (by dsimp; omega),
          show (⟨j.1 - M₁, by omega⟩ : Fin (M₂ + 1)) = 0 from Fin.ext (by dsimp; omega),
          hx₁_last, hx₂_0]
      · rfl
  refine ⟨x, fun i j hij ↦ ?_, by simp [x, hx₁_0], ?_, fun i ↦ ?_⟩
  · rcases le_or_gt j.1 M₁ with hj | hj
    · have hi : i.1 ≤ M₁ := Nat.le_trans (Nat.le_of_lt hij) hj
      dsimp [x]; simp only [dite_eq_left hi, dite_eq_left hj]; exact hx₁_mono (Fin.mk_lt_mk.mpr hij)
    · rcases le_or_gt M₁ i.1 with hi | hi
      · rw [hx_ge i hi, hx_ge j hj.le]; exact hx₂_mono (Fin.mk_lt_mk.mpr (by omega))
      · have h1 : x i < v := by
          dsimp [x]; rw [dite_eq_left hi.le, ← hx₁_last]; exact hx₁_mono (Fin.mk_lt_mk.mpr hi)
        have h2 : v < x j := by
          rw [hx_ge j hj.le, ← hx₂_0]; exact hx₂_mono (Fin.mk_lt_mk.mpr (Nat.sub_pos_of_lt hj))
        exact h1.trans h2
  · rw [hx_ge _ (by dsimp [Fin.last]; omega),
      show (⟨(Fin.last (M₁ + M₂)).1 - M₁, _⟩ : Fin (M₂ + 1)) = Fin.last M₂ from
        Fin.ext (by dsimp; omega), hx₂_last]
  · rcases lt_or_ge i.1 M₁ with hi | hi
    · dsimp [x, Fin.succ, Fin.castSucc]
      simp only [dite_eq_left (Nat.succ_le_of_lt hi), dite_eq_left hi.le]
      exact hx₁_step ⟨i.1, hi⟩
    · rw [hx_ge i.succ (by dsimp; omega), hx_ge i.castSucc (by dsimp; omega),
        show (⟨i.succ.1 - M₁, _⟩ : Fin (M₂ + 1)) = (⟨i.1 - M₁, by omega⟩ : Fin M₂).succ from
          Fin.ext (by dsimp; omega),
        show (⟨i.castSucc.1 - M₁, _⟩ : Fin (M₂ + 1)) =
          (⟨i.1 - M₁, by omega⟩ : Fin M₂).castSucc from Fin.ext rfl]
      exact hx₂_step ⟨i.1 - M₁, by omega⟩

/-- Exact step-partition chain on `[2^{-b}, 2^{-(a-1)}]` for `dyadicZigZag K h` when
`h n = m n * r` (`1 ≤ K n, 1 ≤ m n`) on `a ≤ n ≤ b`. -/
theorem exists_strictMono_step_chain_dyadicZigZag {K : ℕ → ℕ} {h : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (m : ℕ → ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hK : ∀ n ∈ Finset.Icc a b, 1 ≤ K n) (hm_pos : ∀ n ∈ Finset.Icc a b, 1 ≤ m n)
    (hm : ∀ n ∈ Finset.Icc a b, h n = (m n : ℝ) * r) :
    ∃ (M : ℕ) (x : Fin (M + 1) → ℝ),
      M = ∑ n ∈ Finset.Icc a b, 2 * K n * m n ∧ StrictMono x ∧
        x 0 = (2 : ℝ) ^ (-(b : ℤ)) ∧ x (Fin.last M) = (2 : ℝ) ^ (-((a - 1 : ℕ) : ℤ)) ∧
        ∀ i : Fin M, |dyadicZigZag K h (x i.succ) - dyadicZigZag K h (x i.castSucc)| = r := by
  have hblock : ∀ n : ℕ, 1 ≤ n → 1 ≤ K n → 1 ≤ m n → h n = (m n : ℝ) * r →
      ∃ x : Fin (2 * K n * m n + 1) → ℝ, StrictMono x ∧ x 0 = (2 : ℝ) ^ (-(n : ℤ)) ∧
        x (Fin.last (2 * K n * m n)) = (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) ∧
        ∀ i : Fin (2 * K n * m n),
          |dyadicZigZag K h (x i.succ) - dyadicZigZag K h (x i.castSucc)| = r := by
    intro n hn1 hKn hmn hhm
    obtain ⟨u, hu_m, hu_0, hu_l, hu_s⟩ := exists_step_chain_multiTent hKn hmn
    let x : Fin (2 * K n * m n + 1) → ℝ :=
      fun q ↦ (2 : ℝ) ^ (-(n : ℤ)) + u q * (2 : ℝ) ^ (-(n : ℤ))
    have hx_val : ∀ q, dyadicZigZag K h (x q) = h n * multiTent (K n) (u q) := fun q ↦ by
      have hu_mem : u q ∈ Icc (0 : ℝ) 1 :=
        ⟨hu_0 ▸ hu_m.monotone (Fin.zero_le q), hu_l ▸ hu_m.monotone (Fin.le_last q)⟩
      have h2n : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      rw [dyadicZigZag_eq_on_block K h hn1 ⟨le_add_of_nonneg_right
        (mul_nonneg hu_mem.1 h2n.le), by rw [dyadic_block_half hn1]; nlinarith [hu_mem.2]⟩,
        show (x q - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n = u q by
          dsimp [x]; rw [add_sub_cancel_left, mul_assoc, dyadic_block_inv, mul_one]]
    refine ⟨x, fun _ _ hpq ↦ by dsimp [x]; gcongr; exact hu_m hpq, by simp [x, hu_0],
      by dsimp [x]; rw [hu_l, one_mul, dyadic_block_half hn1]; ring, fun i ↦ ?_⟩
    rw [hx_val i.succ, hx_val i.castSucc, ← mul_sub, abs_mul, hhm,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le), hu_s i]
    have hm_ne : ((m n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]
  suffices hrec : ∀ c : ℕ, a ≤ c → (∀ n ∈ Finset.Icc a c, 1 ≤ K n) →
      (∀ n ∈ Finset.Icc a c, 1 ≤ m n) → (∀ n ∈ Finset.Icc a c, h n = (m n : ℝ) * r) →
      ∃ (M : ℕ) (x : Fin (M + 1) → ℝ),
        M = ∑ n ∈ Finset.Icc a c, 2 * K n * m n ∧ StrictMono x ∧
          x 0 = (2 : ℝ) ^ (-(c : ℤ)) ∧ x (Fin.last M) = (2 : ℝ) ^ (-((a - 1 : ℕ) : ℤ)) ∧
          ∀ i : Fin M, |dyadicZigZag K h (x i.succ) - dyadicZigZag K h (x i.castSucc)| = r from
    hrec b hab hK hm_pos hm
  intro c hac; induction c, hac using Nat.le_induction with
  | base =>
    intro hKc hmc hhc
    have hm_a : a ∈ Finset.Icc a a := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    obtain ⟨x, hx_m, hx_0, hx_l, hx_s⟩ := hblock a ha (hKc a hm_a) (hmc a hm_a) (hhc a hm_a)
    exact ⟨2 * K a * m a, x, by simp, hx_m, hx_0, hx_l, hx_s⟩
  | succ c hca ih =>
    intro hKc hmc hhc
    have hsub := Finset.Icc_subset_Icc_right (a := a) (Nat.le_succ c)
    obtain ⟨M₂, x₂, hM₂, hx₂m, hx₂0, hx₂l, hx₂s⟩ :=
      ih (fun n hn ↦ hKc n (hsub hn))
        (fun n hn ↦ hmc n (hsub hn)) (fun n hn ↦ hhc n (hsub hn))
    have hc1 : c + 1 ∈ Finset.Icc a (c + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    obtain ⟨x₁, hx₁m, hx₁0, hx₁l, hx₁s⟩ :=
      hblock (c + 1) (by omega) (hKc _ hc1) (hmc _ hc1) (hhc _ hc1)
    obtain ⟨x, hx_m, hx_0, hx_l, hx_s⟩ :=
      concat_step_chain hx₁m hx₁0 (by simpa using hx₁l) hx₁s hx₂m hx₂0 hx₂l hx₂s
    exact ⟨2 * K (c + 1) * m (c + 1) + M₂, x, by
      rw [finset_Icc_insert_succ (by omega), Finset.sum_insert (by simp), hM₂],
      hx_m, hx_0, hx_l, hx_s⟩

/-- Upper bound on the exact `r`-step count of any cyclic shift of `dyadicZigZag K h` once blocks
`n ≥ k + 1` stay strictly below `r`. -/
theorem discretisedStepCount_dyadicZigZag_shift_le {K : ℕ → ℕ} {h : ℕ → ℝ}
    (hh0 : ∀ n ≥ 1, 0 ≤ h n) {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) 1)
    {g₀ : ℝ → ℝ} (hcont : ContinuousOn g₀ (Icc 0 1))
    (hg₀ : EqOn g₀ (fun t ↦ if t ≤ 1 - s₀ then dyadicZigZag K h (s₀ + t)
      else dyadicZigZag K h (s₀ + t - 1)) (Icc 0 1))
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ t ∈ Icc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))), dyadicZigZag K h t < r) :
    (discretisedStepCount r g₀ : ℝ) * r ≤
      (eVariationOn (dyadicZigZag K h) (Icc ((2 : ℝ) ^ (-(k : ℤ))) 1)).toReal := by
  let g := dyadicZigZag K h
  let c : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(k : ℤ) ≤ -1)).trans_lt (by norm_num)
  let u_coord : ℝ → ℝ := fun t ↦ if t ≤ 1 - s₀ then s₀ + t else s₀ + t - 1
  let g_trunc : ℝ → ℝ := fun t ↦ if u_coord t ≤ c then 0 else g₀ t
  have hgc : g c = 0 := dyadicZigZag_zpow_eq_zero K h k
  have hg1 : g 1 = 0 := dyadicZigZag_eq_zero_of_not_mem K h (by simp)
  have hg_var : eVariationOn g_trunc (Icc 0 1) ≤ eVariationOn g (Icc c 1) := by
    let m : ℝ := max c s₀
    let φ₁ : ℝ → ℝ := fun t ↦ max c (s₀ + t)
    let φ₂ : ℝ → ℝ := fun t ↦ max c (s₀ + t - 1)
    have h1 : EqOn g_trunc (g ∘ φ₁) (Icc 0 (1 - s₀)) := fun t ht ↦ by
      dsimp [g_trunc, u_coord, φ₁]; simp only [ht.2, ↓reduceIte]; split_ifs with hle
      · rw [max_eq_left hle, hgc]
      · rw [max_eq_right (not_le.mp hle).le, hg₀ ⟨ht.1, ht.2.trans (sub_le_self 1 hs₀.1)⟩]
        simp only [ht.2, ↓reduceIte]; rfl
    have h2 : EqOn g_trunc (g ∘ φ₂) (Icc (1 - s₀) 1) := fun t ht ↦ by
      dsimp [g_trunc, u_coord, φ₂]
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp only [le_rfl, ↓reduceIte, show s₀ + (1 - s₀) = 1 by ring, sub_self, max_eq_left hc0.le]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1.not_ge),
          hg₀ ⟨sub_nonneg.mpr hs₀.2.le, sub_le_self 1 hs₀.1⟩]
        simp only [le_rfl, ↓reduceIte, show s₀ + (1 - s₀) = 1 by ring]; exact hg1.trans hgc.symm
      · have hnot : ¬ t ≤ 1 - s₀ := not_le.mpr hgt
        simp only [hnot, ↓reduceIte]; split_ifs with hle
        · rw [max_eq_left hle, hgc]
        · rw [max_eq_right (not_le.mp hle).le, hg₀ ⟨(sub_nonneg.mpr hs₀.2.le).trans ht.1, ht.2⟩]
          simp only [hnot, ↓reduceIte]; rfl
    have hadd := eVariationOn.Icc_add_Icc g_trunc (s := univ) (sub_nonneg.mpr hs₀.2.le)
      (sub_le_self 1 hs₀.1) (mem_univ _)
    have hadd_g := eVariationOn.Icc_add_Icc g (s := univ) (le_max_left c s₀)
      (max_le hc1.le hs₀.2.le) (mem_univ _)
    simp only [univ_inter] at hadd hadd_g
    have hv1 : eVariationOn g_trunc (Icc 0 (1 - s₀)) ≤ eVariationOn g (Icc m 1) := by
      rw [← ePVariationOn_one, ePVariationOn.congr h1, ← ePVariationOn_one]
      exact ePVariationOn.comp_le_of_monotoneOn g φ₁
        (fun _ _ _ _ huv ↦ max_le_max_left c (by linarith))
        (fun t ht ↦ ⟨max_le_max_left c (by linarith [ht.1]), max_le hc1.le (by linarith [ht.2])⟩)
    have hv2 : eVariationOn g_trunc (Icc (1 - s₀) 1) ≤ eVariationOn g (Icc c m) := by
      rw [← ePVariationOn_one, ePVariationOn.congr h2, ← ePVariationOn_one]
      exact ePVariationOn.comp_le_of_monotoneOn g φ₂
        (fun _ _ _ _ huv ↦ max_le_max_left c (by linarith)) (fun t ht ↦
          ⟨le_max_left _ _, max_le (le_max_left c s₀) (le_trans (by linarith [ht.2])
            (le_max_right c s₀))⟩)
    rw [← hadd, ← hadd_g, add_comm (eVariationOn g (Icc c m))]; exact add_le_add hv1 hv2
  set M := discretisedStepCount r g₀
  obtain ⟨x, hx_mono, hx_step⟩ :=
    hasDiscretisedStepPartition_iff.mp (exists_hasDiscretisedStepPartition_of_continuousOn hr hcont)
  have hval : ∀ j : Fin (M + 1), g₀ (x j).1 = g (u_coord (x j).1) ∧ 0 ≤ g₀ (x j).1 := fun j ↦ by
    have heq : g₀ (x j).1 = g (u_coord (x j).1) := by
      dsimp [g, u_coord]; rw [hg₀ (x j).2]; dsimp only; split_ifs <;> rfl
    exact ⟨heq, heq ▸ dyadicZigZag_nonneg hh0 _⟩
  have hstep_trunc : ∀ i : Fin M, r ≤ |g_trunc (x i.succ).1 - g_trunc (x i.castSucc).1| := by
    intro i; have hstep := hx_step i
    have hlt_c : ∀ j, u_coord (x j).1 ≤ c → g₀ (x j).1 < r := fun j hj ↦ by
      have hu_nn : 0 ≤ u_coord (x j).1 := by
        dsimp [u_coord]; split_ifs <;> linarith [hs₀.1, hs₀.2, (x j).2.1]
      exact (hval j).1 ▸ hlow _ ⟨hu_nn, hj⟩
    dsimp [g_trunc]; split_ifs with hb ha ha
    · rcases (abs_eq hr.le).mp hstep with h | h <;>
        linarith [hlt_c _ hb, hlt_c _ ha, (hval i.succ).2, (hval i.castSucc).2]
    · rw [zero_sub, abs_neg, abs_of_nonneg (hval i.castSucc).2]
      rcases (abs_eq hr.le).mp hstep with h | h <;>
        linarith [hlt_c _ hb, (hval i.succ).2, (hval i.castSucc).2]
    · rw [sub_zero, abs_of_nonneg (hval i.succ).2]
      rcases (abs_eq hr.le).mp hstep with h | h <;>
        linarith [hlt_c _ ha, (hval i.succ).2, (hval i.castSucc).2]
    · exact hstep.ge
  have hsum_le : ENNReal.ofReal ((M : ℝ) * r) ≤ eVariationOn g (Icc c 1) :=
    calc ENNReal.ofReal ((M : ℝ) * r)
        = (M : ℝ≥0∞) * ENNReal.ofReal r := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ePVariationOn 1 g_trunc (Icc 0 1) :=
          mul_le_ePVariationOn_of_step_chain (fun _ _ hab ↦ hx_mono hab) (fun i ↦ (x i).2)
            fun i ↦ by
              rw [ENNReal.rpow_one, edist_dist, Real.dist_eq]
              exact ENNReal.ofReal_le_ofReal (hstep_trunc i)
      _ ≤ eVariationOn g (Icc c 1) := by rw [ePVariationOn_one]; exact hg_var
  have hfin : eVariationOn g (Icc c 1) ≠ ⊤ := by
    have h := ePVariationOn_one_dyadicZigZag_Icc_le (K := K) hh0 k
    rw [ePVariationOn_one] at h; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  simpa [g, c, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg M) hr.le)] using
    ENNReal.toReal_mono hfin hsum_le

end Papers.arxiv_2401_08479
