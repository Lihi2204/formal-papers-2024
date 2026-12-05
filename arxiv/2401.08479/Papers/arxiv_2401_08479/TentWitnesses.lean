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

public import Papers.arxiv_2401_08479.DyadicZigZag
public import Papers.arxiv_2401_08479.GraphTimeChange
public import Papers.arxiv_2401_08479.GraphVariationBound
public import Papers.arxiv_2401_08479.PicardTheorem
public import Papers.arxiv_2401_08479.TreeVariationEquiv

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symmetric Tent Excursion, Doubling Tree Witness, and Boundary Behavior

Constructs the symmetric tent excursion `tentReal` (`min t (1 - t)`) and its circle lift
`tentCircle`, proves `CircleTree tentCircle` is isometric to `[0, 1 / 2]` (hence metric doubling,
providing the joint non-trivial witness `witness_tentCircle_doubling` for Corollary 4.7), and
computes the exact finite-variation boundary values $V^1(\text{tentCircle}) = 1$,
$\overline{V}^1(\text{tentCircle}) = \underline{V}^1(\text{tentCircle}) = 1$,
$I(\text{tentCircle}) = 0$ (in $[0, \infty]$ with $\sup \emptyset = 0$), and
$\dim_{\mathrm{B}} \mathcal{T}(\text{tentCircle}) =
\overline{\dim}_{\mathrm{B}} \Gamma(\text{tentCircle}) = 1$.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-- Standard symmetric tent excursion `min t (1 - t)` on `[0, 1]`. -/
def tentReal (t : ℝ) : ℝ := min t (1 - t)

/-- `tentReal` is an excursion on `[0, 1]`. -/
theorem isExcursion_tentReal : IsExcursion tentReal :=
  isExcursion_iff.mpr ⟨(continuous_id.min (continuous_const.sub continuous_id)).continuousOn,
    by simp [tentReal], by simp [tentReal], fun _ hx ↦ le_min hx.1 (sub_nonneg.mpr hx.2)⟩

/-- Circle lift of `tentReal` to `C(UnitAddCircle, ℝ)`. -/
noncomputable def tentCircle : C(UnitAddCircle, ℝ) :=
  liftIccToCircle tentReal isExcursion_tentReal.continuousOn
    (isExcursion_tentReal.zero_eq.trans isExcursion_tentReal.one_eq.symm)

private lemma tentCircle_zero : tentCircle 0 = 0 := by
  rw [tentCircle, ← AddCircle.coe_zero (p := (1 : ℝ)),
    liftIccToCircle_coe_Ico _ _ _ (left_mem_Ico.mpr zero_lt_one)]; simp [tentReal]

private lemma tentCircle_nontrivial : ∃ x y : UnitAddCircle, tentCircle x ≠ tentCircle y := by
  refine ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
  rw [tentCircle_zero, tentCircle, liftIccToCircle_coe_Ico _ _ _ ⟨by norm_num, by norm_num⟩]
  norm_num [tentReal]

/-- The unique global minimum of `tentCircle` occurs at `0 : UnitAddCircle`. -/
theorem circleMinPoint_tentCircle : circleMinPoint tentCircle = 0 := by
  obtain ⟨s, hs, hs_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (circleMinPoint tentCircle)
  have hle := circleMinPoint_le tentCircle 0
  have hge := isExcursion_tentReal.nonneg (Ico_subset_Icc_self hs)
  have hs_val : tentCircle (circleMinPoint tentCircle) = tentReal s := by
    rw [← hs_eq, tentCircle, liftIccToCircle_coe_Ico _ _ _ hs]
  have hmin : tentReal s = 0 := by linarith [tentCircle_zero]
  have hs0 : s = 0 := by
    dsimp [tentReal] at hmin; rcases le_total s (1 - s) with h | h <;>
      [rwa [min_eq_left h] at hmin; (rw [min_eq_right h] at hmin; linarith [hs.2])]
  rw [← hs_eq, hs0, AddCircle.coe_zero]

/-- On `[0, 1]`, `circleExcursion tentCircle` agrees identically with `tentReal`. -/
theorem circleExcursion_tentCircle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleExcursion tentCircle t = tentReal t := by
  rw [circleExcursion_def, circleMinPoint_tentCircle, zero_add, tentCircle_zero, sub_zero,
    tentCircle, liftIccToCircle_coe_Icc _ _ _ ht]

private lemma dist_circleTreeProj_tentCircle (s t : Icc (0 : ℝ) 1) :
    dist (circleTreeProj tentCircle s) (circleTreeProj tentCircle t) =
      |tentReal s.1 - tentReal t.1| := by
  rw [dist_circleTreeProj, Metric.contourDist_def, circleExcursion_tentCircle s.2,
    circleExcursion_tentCircle t.2]
  have hcont := (isExcursion_circleExcursion tentCircle).continuousOn
  have hinf : Metric.contourInf (circleExcursion tentCircle) s.1 t.1 =
      min (tentReal s.1) (tentReal t.1) := by
    refine le_antisymm (le_min
      (by simpa [circleExcursion_tentCircle s.2] using Metric.contourInf_le_left hcont s.2 t.2)
      (by simpa [circleExcursion_tentCircle t.2] using Metric.contourInf_le_right hcont s.2 t.2))
      (Metric.le_contourInf fun r hr ↦ ?_)
    rw [circleExcursion_tentCircle ⟨(le_min s.2.1 t.2.1).trans hr.1,
      hr.2.trans (max_le s.2.2 t.2.2)⟩]; dsimp [tentReal]
    rcases le_total s.1 t.1 with h | h <;>
      [rw [min_eq_left h, max_eq_right h] at hr; rw [min_eq_right h, max_eq_left h] at hr]
    · exact le_min ((min_le_left _ _).trans ((min_le_left _ _).trans hr.1))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (sub_le_sub_left hr.2 1)))
    · exact le_min ((min_le_right _ _).trans ((min_le_left _ _).trans hr.1))
        ((min_le_left _ _).trans ((min_le_right _ _).trans (sub_le_sub_left hr.2 1)))
  rw [hinf]; rcases le_total (tentReal s.1) (tentReal t.1) with h | h <;>
    [rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)];
     rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]] <;> ring

/-- The real tree `CircleTree tentCircle` is isometric to the interval `[0, 1 / 2]`. -/
noncomputable def circleTree_tentCircle_iso_Icc :
    CircleTree tentCircle ≃ᵢ Icc (0 : ℝ) (1 / 2) := by
  classical
  let proj := circleTreeProj tentCircle
  have hsurj := Metric.surjective_contourTreeMk
    (isExcursion_circleExcursion tentCircle).continuousOn
  let pick : CircleTree tentCircle → Icc (0 : ℝ) 1 := fun p ↦ Classical.choose (hsurj p)
  have hpick : ∀ p, proj (pick p) = p := fun p ↦ by
    dsimp [proj, pick]; rw [circleTreeProj_def]; exact Classical.choose_spec (hsurj p)
  let toF : CircleTree tentCircle → Icc (0 : ℝ) (1 / 2) := fun p ↦
    ⟨tentReal (pick p).1, isExcursion_tentReal.nonneg (pick p).2, by
      rcases le_total (pick p).1 (1 / 2) with h | h <;>
        [exact (min_le_left _ _).trans h; exact (min_le_right _ _).trans (by linarith)]⟩
  let invF : Icc (0 : ℝ) (1 / 2) → CircleTree tentCircle :=
    fun y ↦ proj ⟨y.1, y.2.1, y.2.2.trans (by norm_num)⟩
  have hid : ∀ y : Icc (0 : ℝ) (1 / 2), tentReal y.1 = y.1 := fun y ↦
    min_eq_left (by linarith [y.2.2])
  refine IsometryEquiv.mk ⟨toF, invF, fun p ↦ dist_eq_zero.mp ?_, fun y ↦ Subtype.ext ?_⟩
    (Isometry.of_dist_eq fun p q ↦ ?_)
  · conv_lhs => arg 2; rw [← hpick p]
    dsimp only [invF]; rw [dist_circleTreeProj_tentCircle]; dsimp only
    rw [hid (toF p), sub_self, abs_zero]
  · have h0 : dist (proj (pick (invF y))) (invF y) = 0 := by rw [hpick, dist_self]
    dsimp only [invF, proj] at h0
    rw [dist_circleTreeProj_tentCircle] at h0
    exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).trans (hid y)
  · calc dist (toF p) (toF q) = |tentReal (pick p).1 - tentReal (pick q).1| := rfl
      _ = dist (proj (pick p)) (proj (pick q)) := (dist_circleTreeProj_tentCircle _ _).symm
      _ = dist p q := by rw [hpick p, hpick q]

/-- `CircleTree tentCircle` is a metric doubling space. -/
scoped instance instIsDoubling_circleTree_tentCircle :
    Metric.IsDoubling (CircleTree tentCircle) := by
  classical
  let e := circleTree_tentCircle_iso_Icc
  obtain ⟨N, hN⟩ := Metric.isDoubling_iff.mp
    (inferInstance : Metric.IsDoubling (Icc (0 : ℝ) (1 / 2)))
  refine Metric.isDoubling_iff.mpr ⟨N, fun x r hr ↦ ?_⟩
  obtain ⟨s, hs_card, hs_cov⟩ := hN (e x) hr
  refine ⟨s.image e.symm, Finset.card_image_le.trans hs_card, fun z hz ↦ ?_⟩
  obtain ⟨y, hy, hyb⟩ := mem_iUnion₂.mp
    (hs_cov (by rw [Metric.mem_closedBall, e.dist_eq]; exact Metric.mem_closedBall.mp hz))
  exact mem_iUnion₂.mpr ⟨e.symm y, Finset.mem_image_of_mem _ hy, by
    rw [Metric.mem_closedBall, ← e.dist_eq, e.apply_symm_apply]; exact Metric.mem_closedBall.mp hyb⟩

/-- Joint non-trivial doubling witness for Corollary 4.7 (`doubling_comparable_separatedCardNumber`
and `doubling_comparable_diamCoveringNumber`). -/
theorem witness_tentCircle_doubling :
    ∃ (f : C(UnitAddCircle, ℝ)) (_ : Metric.IsDoubling (CircleTree f)),
      (∃ x y : UnitAddCircle, f x ≠ f y) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {p ε : ℝ}, 0 < p → 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
        C⁻¹ * discretisedPVariation p r f - ε ≤
          (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
        (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
          C * discretisedPVariation p r f + ε) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {p ε : ℝ}, 0 < p → 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
        C⁻¹ * discretisedPVariation p r f - ε ≤
          (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
        (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
          C * discretisedPVariation p r f + ε) :=
  ⟨tentCircle, instIsDoubling_circleTree_tentCircle, tentCircle_nontrivial,
    doubling_comparable_separatedCardNumber tentCircle,
    doubling_comparable_diamCoveringNumber tentCircle⟩

/-- Exact `1`-variation of `tentCircle`: $V^1(\text{tentCircle}) = 1$. -/
theorem circlePVariation_one_tentCircle : circlePVariation 1 tentCircle = 1 := by
  rw [circlePVariation_def, ePVariationOn.congr (fun _ ht ↦ circleExcursion_tentCircle ht),
    ePVariationOn_one]
  have h := eVariationOn_tent_shape (f := tentReal) (c := 1 / 2) (by norm_num) (by norm_num)
    (fun _ ha _ hb _ ↦ by
      dsimp [tentReal]; rwa [min_eq_left (by linarith [ha.2]), min_eq_left (by linarith [hb.2])])
    (fun _ ha _ hb _ ↦ by
      simp only [Pi.neg_apply, tentReal]
      rw [min_eq_right (by linarith [ha.1]), min_eq_right (by linarith [hb.1])]; linarith)
    (by simp [tentReal]) (by simp [tentReal])
  rw [h, show tentReal (1 / 2) = 1 / 2 by norm_num [tentReal]]; norm_num

private lemma ePVariationOn_tentCircle_le_one {p : ℝ} (hp : 1 ≤ p) :
    ePVariationOn p (circleExcursion tentCircle) (Icc 0 1) ≤ 1 :=
  (ePVariationOn_le_rpow_of_le zero_lt_one hp _ _).trans_eq
    (by rw [← circlePVariation_def, circlePVariation_one_tentCircle, ENNReal.one_rpow])

/-- Exact variation index of `tentCircle`: $I(\text{tentCircle}) = 0$. -/
theorem variationIndex_tentCircle : variationIndex tentCircle = 0 := by
  have hemp : {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ circlePVariation p.toReal tentCircle = ⊤} = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp1, hpt, h⟩ ↦ ?_
    have hle := ePVariationOn_tentCircle_le_one (by simpa using ENNReal.toReal_mono hpt hp1)
    rw [← circlePVariation_def, h] at hle
    exact (hle.trans_lt ENNReal.one_lt_top).false
  rw [variationIndex_def, hemp, sSup_empty, bot_eq_zero]

/-- Exact upper variation index of `tentCircle`: $\overline{I}(\text{tentCircle}) = 0$. -/
theorem upperVariationIndex_tentCircle : upperVariationIndex tentCircle = 0 := by
  rw [upperVariationIndex_eq_variationIndex, variationIndex_tentCircle]

/-- Exact lower variation index of `tentCircle`: $\underline{I}(\text{tentCircle}) = 0$. -/
theorem lowerVariationIndex_tentCircle : lowerVariationIndex tentCircle = 0 := by
  have hemp :
      {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ lowerVariationContent p.toReal tentCircle = ⊤} = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp1, hpt, h⟩ ↦ ?_
    have hlim : lowerVariationContent p.toReal tentCircle ≤
        upperVariationContent p.toReal tentCircle := by
      rw [lowerVariationContent_def, upperVariationContent_def]
      exact Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    have hle : lowerVariationContent p.toReal tentCircle ≤ 1 :=
      hlim.trans ((upperVariationContent_le_ePVariationOn p.toReal tentCircle).trans
        (ePVariationOn_tentCircle_le_one (by simpa using ENNReal.toReal_mono hpt hp1)))
    rw [h] at hle
    exact (hle.trans_lt ENNReal.one_lt_top).false
  rw [lowerVariationIndex_def, hemp, sSup_empty, bot_eq_zero]

private lemma tendsto_discretisedPVariation_one_tentCircle :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (discretisedPVariation 1 r tentCircle))
      (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      1 - 2 * r ≤ discretisedPVariation 1 r tentCircle ∧
        discretisedPVariation 1 r tentCircle ≤ 1 := fun r ⟨hr0, _⟩ ↦ by
    have hcont := (isExcursion_circleExcursion tentCircle).continuousOn
    have hup : discretisedPVariation 1 r tentCircle ≤ 1 := by
      have h1 := discretisedPVariationOn_le_ePVariationOn (p := 1) hr0 hcont
      rw [← circlePVariation_def, circlePVariation_one_tentCircle, ← ENNReal.ofReal_one] at h1
      rw [discretisedPVariation_def]
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
    let m : ℕ := Nat.floor (1 / (2 * r))
    have hm_pos : 1 ≤ m :=
      Nat.le_floor (by push_cast; exact (one_le_div (by positivity)).mpr (by linarith))
    have hm_le : (m : ℝ) * r ≤ 1 / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp
        (Nat.floor_le (show (0 : ℝ) ≤ 1 / (2 * r) by positivity))
      change (m : ℝ) * (2 * r) ≤ 1 at h; linarith
    have hm_gt : 1 / 2 - r < (m : ℝ) * r := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp (Nat.lt_floor_add_one (1 / (2 * r)))
      change 1 < ((m : ℝ) + 1) * (2 * r) at h; linarith
    let z : Fin (2 * m + 1) → Icc (0 : ℝ) 1 := fun i ↦
      ⟨if i.1 ≤ m then (i.1 : ℝ) * r else 1 - ((2 * m - i.1 : ℕ) : ℝ) * r,
        by split_ifs with h <;> [positivity; linarith [mul_le_mul_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr (by omega : 2 * m - i.1 ≤ m)) hr0.le]],
        by split_ifs with h <;> [linarith [mul_le_mul_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr h) hr0.le];
          linarith [show (0 : ℝ) ≤ ((2 * m - i.1 : ℕ) : ℝ) * r by positivity]]⟩
    have hz_mono : StrictMono z := fun a b hab ↦ by
      change (z a).1 < (z b).1; dsimp [z]; split_ifs with ha hb hb
      · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hr0
      · have h1 := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr ha) hr0.le).trans hm_le
        have h2 := mul_le_mul_of_nonneg_right
          (Nat.cast_le (α := ℝ).mpr (by omega : 2 * m - b.1 ≤ m - 1)) hr0.le
        have hm1 : ((m - 1 : ℕ) : ℝ) * r < 1 / 2 := by rw [Nat.cast_sub hm_pos]; push_cast; linarith
        linarith
      · omega
      · have := mul_lt_mul_of_pos_right
          (Nat.cast_lt (α := ℝ).mpr (by omega : 2 * m - b.1 < 2 * m - a.1)) hr0; linarith
    have hval : ∀ j : Fin (2 * m + 1), circleExcursion tentCircle (z j).1 =
        (if j.1 ≤ m then (j.1 : ℝ) else ((2 * m - j.1 : ℕ) : ℝ)) * r := fun j ↦ by
      rw [circleExcursion_tentCircle (z j).2]; dsimp [z, tentReal]; split_ifs with h
      · exact min_eq_left
          (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h) hr0.le])
      · have : ((2 * m - j.1 : ℕ) : ℝ) * r ≤ 1 / 2 := (mul_le_mul_of_nonneg_right
          (Nat.cast_le (α := ℝ).mpr (by omega : 2 * m - j.1 ≤ m)) hr0.le).trans hm_le
        rw [min_eq_right (by linarith)]; ring
    have hpart : HasDiscretisedStepPartition r (circleExcursion tentCircle) (2 * m) :=
      hasDiscretisedStepPartition_iff.mpr ⟨z, hz_mono, fun i ↦ by
        rw [hval i.succ, hval i.castSucc]; simp only [Fin.val_succ, Fin.val_castSucc]
        split_ifs with h1 h2 h2
        · push_cast; rw [show ((i.1 : ℝ) + 1) * r - (i.1 : ℝ) * r = r by ring, abs_of_pos hr0]
        · omega
        · rw [show i.1 = m by omega, show 2 * m - (m + 1) = m - 1 by omega,
            Nat.cast_sub hm_pos]; push_cast
          rw [show ((m : ℝ) - 1) * r - (m : ℝ) * r = -r by ring, abs_neg, abs_of_pos hr0]
        · rw [show 2 * m - (i.1 + 1) = 2 * m - i.1 - 1 by omega,
            Nat.cast_sub (by omega : 1 ≤ 2 * m - i.1)]; push_cast
          rw [show (((2 * m - i.1 : ℕ) : ℝ) - 1) * r - ((2 * m - i.1 : ℕ) : ℝ) * r = -r by
            ring, abs_neg, abs_of_pos hr0]⟩
    have hM_ge := Nat.cast_le (α := ℝ).mpr
      (HasDiscretisedStepPartition.le_discretisedStepCount hr0 hcont hpart)
    rw [discretisedPVariation_def, discretisedPVariationOn_def, Real.rpow_one] at hup ⊢
    have h2 := mul_le_mul_of_nonneg_right hM_ge hr0.le; push_cast at h2; exact ⟨by linarith, hup⟩
  have htend0 : Tendsto (fun r : ℝ ↦ 1 - 2 * r) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦ 1 - 2 * r).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have htend_real : Tendsto (fun r : ℝ ↦ discretisedPVariation 1 r tentCircle) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' htend0 tendsto_const_nhds
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
          exact (hbound r hr).1)
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
          exact (hbound r hr).2)
  simpa only [Function.comp_def, ENNReal.ofReal_one] using
    (ENNReal.continuous_ofReal.tendsto 1).comp htend_real

/-- Exact upper `1`-variation content of `tentCircle`: $\overline{V}^1(\text{tentCircle}) = 1$. -/
theorem upperVariationContent_one_tentCircle : upperVariationContent 1 tentCircle = 1 := by
  rw [upperVariationContent_def]; exact tendsto_discretisedPVariation_one_tentCircle.limsup_eq

/-- Exact lower `1`-variation content of `tentCircle`: $\underline{V}^1(\text{tentCircle}) = 1$. -/
theorem lowerVariationContent_one_tentCircle : lowerVariationContent 1 tentCircle = 1 := by
  rw [lowerVariationContent_def]; exact tendsto_discretisedPVariation_one_tentCircle.liminf_eq

/-- Exact upper box-counting dimension of `CircleTree tentCircle`:
$\overline{\dim}_{\mathrm{B}} \mathcal{T}(\text{tentCircle}) = 1$. -/
theorem upperBoxDim_circleTree_tentCircle :
    Metric.upperBoxDim (univ : Set (CircleTree tentCircle)) = 1 := by
  rw [picard_upperBoxDim_eq_max_one_variationIndex tentCircle_nontrivial, variationIndex_tentCircle]
  norm_num

/-- Exact lower box-counting dimension of `CircleTree tentCircle`:
$\underline{\dim}_{\mathrm{B}} \mathcal{T}(\text{tentCircle}) = 1$. -/
theorem lowerBoxDim_circleTree_tentCircle :
    Metric.lowerBoxDim (univ : Set (CircleTree tentCircle)) = 1 := by
  rw [lowerBoxDim_circleTree_eq_max_one_lowerVariationIndex tentCircle_nontrivial,
    lowerVariationIndex_tentCircle]; norm_num

/-- Exact upper box-counting dimension of `circleGraph tentCircle`:
$\overline{\dim}_{\mathrm{B}} \Gamma(\text{tentCircle}) = 1$. -/
theorem upperBoxDim_circleGraph_tentCircle :
    Metric.upperBoxDim (circleGraph tentCircle) = 1 := by
  refine le_antisymm ?_ (one_le_upperBoxDim_circleGraph tentCircle)
  have hle := upperBoxDim_circleGraph_le_variationIndex tentCircle
  rw [variationIndex_tentCircle] at hle; norm_num at hle
  exact hle.trans_eq (by rw [← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top])

end Papers.arxiv_2401_08479
