module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.Examples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillatory Examples from Section 5 (Examples 5.3, 5.4, 5.7 part 2, and 5.8)

Analytical regularity, convexity/non-convexity, smoothness/non-smoothness, KKT optimality,
non-unique global optima, and initial-value-problem trajectories for the oscillatory trigonometric
examples in Section 5 of `arXiv:2409.03188` (`pre9.4.tex:1090-1137, 1188-1197, 1212-1223`).
-/

public section

open Filter Matrix SimpleGraph
open scoped Topology

namespace Papers.arxiv_2409_03188

private lemma vec1_coord (x : AgentVec 1) : vec1 (x 0) = x := by ext i; fin_cases i; simp

private noncomputable def proj0CLM : AgentVec 1 →L[ℝ] ℝ :=
  ⟨⟨⟨fun z ↦ z 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)⟩

private noncomputable def vec1CLM : ℝ →L[ℝ] AgentVec 1 :=
  ContinuousLinearMap.toSpanSingleton ℝ (vec1 1)

private lemma vec1_eq_vec1CLM : vec1 = vec1CLM :=
  funext fun t ↦ by ext k; simp [vec1CLM, ContinuousLinearMap.toSpanSingleton_apply]

private lemma differentiable_vec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (vec1 s)) (g' t) t) :
    Differentiable ℝ f := fun z ↦ by
  have hc := ((hf (z 0)).hasFDerivAt.comp z proj0CLM.hasFDerivAt).differentiableAt
  exact (show (fun s ↦ f (vec1 s)) ∘ proj0CLM = f from
    funext fun w ↦ congrArg f (vec1_coord w)) ▸ hc

/-! ### Example 5.3: Piecewise Oscillatory Convex Cost -/

/-- Piecewise continuous monotone derivative on `ℝ` in Example 5.3 (`\label{5e7}`,
`pre9.4.tex:1092-1099`). -/
noncomputable def ex53Deriv1D (x : ℝ) : ℝ :=
  if x ≤ 1 / 5 then (2 / 5 : ℝ) * Real.sin 5 - Real.cos 5
  else if x ≤ 2 / 5 then 2 * x * Real.sin (1 / x) - Real.cos (1 / x)
  else (4 / 5 : ℝ) * Real.sin (5 / 2) - Real.cos (5 / 2)

theorem ex53Deriv1D_def : ex53Deriv1D = fun x ↦
    if x ≤ 1 / 5 then (2 / 5 : ℝ) * Real.sin 5 - Real.cos 5
    else if x ≤ 2 / 5 then 2 * x * Real.sin (1 / x) - Real.cos (1 / x)
    else (4 / 5 : ℝ) * Real.sin (5 / 2) - Real.cos (5 / 2) := by unfold ex53Deriv1D; rfl
@[simp] theorem ex53Deriv1D_apply (x : ℝ) : ex53Deriv1D x =
    if x ≤ 1 / 5 then (2 / 5 : ℝ) * Real.sin 5 - Real.cos 5
    else if x ≤ 2 / 5 then 2 * x * Real.sin (1 / x) - Real.cos (1 / x)
    else (4 / 5 : ℝ) * Real.sin (5 / 2) - Real.cos (5 / 2) := by rw [ex53Deriv1D_def]

private noncomputable def ex53Core (x : ℝ) : ℝ := 2 * x * Real.sin (1 / x) - Real.cos (1 / x)

private noncomputable def ex53CoreDeriv (x : ℝ) : ℝ :=
  (2 - (1 / x) ^ 2) * Real.sin (1 / x) - 2 * (1 / x) * Real.cos (1 / x)

private noncomputable def ex53Clamp (x : ℝ) : ℝ := max (1 / 5 : ℝ) (min x (2 / 5))

private lemma ex53Clamp_mem_Icc (x : ℝ) : ex53Clamp x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private lemma ex53Core_eq_clamp (x : ℝ) : ex53Deriv1D x = ex53Core (ex53Clamp x) := by
  rw [ex53Deriv1D_apply]; split_ifs with h1 h2
  · rw [show ex53Clamp x = 1 / 5 from max_eq_left (min_le_of_left_le h1), ex53Core]; norm_num
  · rw [show ex53Clamp x = x by rw [ex53Clamp, min_eq_left h2, max_eq_right (le_of_not_ge h1)],
      ex53Core]
  · rw [show ex53Clamp x = 2 / 5 by
      rw [ex53Clamp, min_eq_right (le_of_not_ge h2), max_eq_right (by norm_num)],
        ex53Core]; norm_num

private lemma ex53Deriv1D_eq_core {x : ℝ} (hx : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    ex53Deriv1D x = ex53Core x := by
  rw [ex53Core_eq_clamp]; simp only [ex53Clamp, min_eq_left hx.2, max_eq_right hx.1]

private lemma hasDerivAt_ex53Core {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ex53Core (ex53CoreDeriv x) x := by
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have hsub := (h1.mul ((Real.hasDerivAt_sin (1 / x)).comp x hd_inv)).sub
    ((Real.hasDerivAt_cos (1 / x)).comp x hd_inv)
  exact hsub.congr_deriv (by simp only [ex53CoreDeriv, Function.comp_apply]; field_simp [hx]; ring)

private lemma polyTrigDeriv_pos_on_le_pi {u u_lo u_hi : ℝ} (s_hi : ℝ)
    (hu_lo : u_lo ≤ u) (hu_hi : u ≤ u_hi) (hupi : u ≤ Real.pi)
    (hs_hi : Real.pi - u_lo ≤ s_hi) (hlo_pos : 0 < u_lo) (hu2 : 2 < u_lo ^ 2)
    (hcs : 0 ≤ 1 - s_hi ^ 2 / 2)
    (hgap : (u_hi ^ 2 - 2) * s_hi < 2 * u_lo * (1 - s_hi ^ 2 / 2)) :
    0 < (2 - u ^ 2) * Real.sin u - 2 * u * Real.cos u := by
  set s := Real.pi - u
  have hs_le : 0 ≤ s ∧ s ≤ s_hi := ⟨sub_nonneg.mpr hupi, by linarith⟩
  have hu2_pos : 0 < u ^ 2 - 2 := by nlinarith
  have h1 : (u ^ 2 - 2) * s ≤ (u_hi ^ 2 - 2) * s_hi :=
    mul_le_mul (by nlinarith) hs_le.2 hs_le.1 (by nlinarith)
  have h2 : 2 * u_lo * (1 - s_hi ^ 2 / 2) ≤ 2 * u * (1 - s ^ 2 / 2) :=
    mul_le_mul (by linarith) (by nlinarith) hcs (by linarith)
  have hcos_u : Real.cos u = -Real.cos s := by have := Real.cos_pi_sub u; linarith
  rw [(Real.sin_pi_sub u).symm, hcos_u]
  linarith [mul_le_mul_of_nonneg_left (Real.sin_le hs_le.1) hu2_pos.le,
    mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := s)) (by linarith : 0 ≤ 2 * u)]

private lemma polyTrigDeriv_pos {u : ℝ} (hu1 : 5 / 2 ≤ u) (hu2 : u ≤ 5) :
    0 < (2 - u ^ 2) * Real.sin u - 2 * u * Real.cos u := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  by_cases h1 : u ≤ 57 / 20
  · exact polyTrigDeriv_pos_on_le_pi (31416 / 10000 - 5 / 2) hu1 h1 (by linarith)
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hu_gt1 : 57 / 20 < u := lt_of_not_ge h1
    by_cases h2 : u ≤ Real.pi
    · exact polyTrigDeriv_pos_on_le_pi (31416 / 10000 - 57 / 20) (u_hi := (3.1416 : ℝ))
        hu_gt1.le (by linarith) h2 (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · have hu_gt2 : Real.pi < u := lt_of_not_ge h2
      by_cases h3 : u ≤ 3 * Real.pi / 2
      · have hsin_u : Real.sin u < 0 := by
          rw [show u = (u - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u - Real.pi)
            (by linarith [Real.pi_pos])]
        have hcos_u : Real.cos u ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        nlinarith [show 0 < u ^ 2 - 2 by nlinarith]
      · have hu_gt3 : 3 * Real.pi / 2 < u := lt_of_not_ge h3
        let t := u - 3 * Real.pi / 2
        have ht0 : 0 ≤ t ∧ t ≤ 3 / 10 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
        have hct : 1 - (3 / 10 : ℝ) ^ 2 / 2 ≤ Real.cos t := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := t),
            show 1 - (3 / 10 : ℝ) ^ 2 / 2 ≤ 1 - t ^ 2 / 2 by nlinarith]
        rw [show Real.sin u = -Real.cos t by
            rw [show u = (t + Real.pi / 2) + Real.pi by dsimp [t]; ring,
              Real.sin_add_pi, Real.sin_add_pi_div_two],
          show Real.cos u = Real.sin t by
            rw [show u = (t + Real.pi / 2) + Real.pi by dsimp [t]; ring,
              Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]]
        linarith [mul_le_mul (by nlinarith : (20 : ℝ) ≤ u ^ 2 - 2) hct
            (by norm_num) (by nlinarith),
          show 2 * u * Real.sin t ≤ 2 * 5 * (3 / 10) by nlinarith [Real.sin_le ht0.1]]

private lemma polyTrigDeriv_abs_le {u : ℝ} (hu1 : 5 / 2 ≤ u) (hu2 : u ≤ 5) :
    |(2 - u ^ 2) * Real.sin u - 2 * u * Real.cos u| ≤ 37 := by
  have hs := abs_le.mp (Real.abs_sin_le_one u); have hc := abs_le.mp (Real.abs_cos_le_one u)
  have hu2_b : 0 ≤ u ^ 2 - 2 ∧ u ^ 2 - 2 ≤ 23 := ⟨by nlinarith, by nlinarith⟩
  rw [abs_le]; constructor <;>
    linarith [show -(u ^ 2 - 2) ≤ (2 - u ^ 2) * Real.sin u by nlinarith,
      show (2 - u ^ 2) * Real.sin u ≤ u ^ 2 - 2 by nlinarith,
      show -(2 * u) ≤ 2 * u * Real.cos u by nlinarith,
      show 2 * u * Real.cos u ≤ 2 * u by nlinarith]

private lemma ex53Core_mvt_Icc {x y : ℝ} (hx : x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5))
    (hy : y ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) (hxy : x < y) :
    ex53Core x < ex53Core y ∧ ex53Core y - ex53Core x ≤ 37 * (y - x) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ex53Core ex53CoreDeriv hxy
    (fun z hz ↦ (hasDerivAt_ex53Core (by linarith [hx.1, hz.1])).continuousAt.continuousWithinAt)
    fun z hz ↦ hasDerivAt_ex53Core (by linarith [hx.1, hz.1])
  have hc0 : 0 < c := by linarith [hx.1, hc.1]
  have hu1 : (5 / 2 : ℝ) ≤ 1 / c := (le_div_iff₀ hc0).mpr (by linarith [hc.2, hy.2])
  have hu2 : 1 / c ≤ (5 : ℝ) := (div_le_iff₀ hc0).mpr (by linarith [hx.1, hc.1])
  have hdiff : ex53Core y - ex53Core x = ex53CoreDeriv c * (y - x) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
  have hpos : 0 < ex53CoreDeriv c := polyTrigDeriv_pos hu1 hu2
  have hle : ex53CoreDeriv c ≤ 37 := (abs_le.mp (polyTrigDeriv_abs_le hu1 hu2)).2
  exact ⟨by nlinarith [sub_pos.mpr hxy], by nlinarith [sub_pos.mpr hxy]⟩

theorem continuous_ex53Deriv1D : Continuous ex53Deriv1D := by
  rw [show ex53Deriv1D = fun x ↦ ex53Core (ex53Clamp x) from funext ex53Core_eq_clamp]
  have hcore : ContinuousOn ex53Core (Set.Icc (1 / 5 : ℝ) (2 / 5)) := fun z hz ↦
    (hasDerivAt_ex53Core (by linarith [hz.1])).continuousAt.continuousWithinAt
  exact hcore.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    ex53Clamp_mem_Icc

theorem strictMonoOn_ex53Deriv1D_Icc :
    StrictMonoOn ex53Deriv1D (Set.Icc (1 / 5 : ℝ) (2 / 5)) := fun x hx y hy hxy ↦ by
  rw [ex53Deriv1D_eq_core hx, ex53Deriv1D_eq_core hy]; exact (ex53Core_mvt_Icc hx hy hxy).1

theorem monotone_ex53Deriv1D : Monotone ex53Deriv1D := fun x y hxy ↦ by
  rw [ex53Core_eq_clamp x, ex53Core_eq_clamp y]
  rcases eq_or_lt_of_le (show ex53Clamp x ≤ ex53Clamp y from
      max_le_max le_rfl (min_le_min hxy le_rfl)) with heq | hlt
  · rw [heq]
  · exact (ex53Core_mvt_Icc (ex53Clamp_mem_Icc x) (ex53Clamp_mem_Icc y) hlt).1.le

theorem ex53Deriv1D_lipschitz (t s : ℝ) : |ex53Deriv1D t - ex53Deriv1D s| ≤ 37 * |t - s| := by
  rw [ex53Core_eq_clamp t, ex53Core_eq_clamp s]
  have hclamp : |ex53Clamp t - ex53Clamp s| ≤ |t - s| :=
    (show |ex53Clamp t - ex53Clamp s| ≤ |min t (2 / 5) - min s (2 / 5)| by
      simpa [ex53Clamp] using
        abs_max_sub_max_le_max (1 / 5 : ℝ) (min t (2 / 5)) (1 / 5) (min s (2 / 5))).trans
      (by simpa using abs_min_sub_min_le_max t (2 / 5 : ℝ) s (2 / 5))
  have hcore_lip : ∀ a b : ℝ, a ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) →
      b ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) → |ex53Core a - ex53Core b| ≤ 37 * |a - b| := by
    intro a b ha hb; rcases lt_trichotomy a b with hab | rfl | hba
    · obtain ⟨hlt, hle⟩ := ex53Core_mvt_Icc ha hb hab
      rw [abs_sub_comm (ex53Core a), abs_sub_comm a b,
        abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr hab)]; exact hle
    · simp
    · obtain ⟨hlt, hle⟩ := ex53Core_mvt_Icc hb ha hba
      rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr hba)]; exact hle
  exact (hcore_lip _ _ (ex53Clamp_mem_Icc t) (ex53Clamp_mem_Icc s)).trans
    (mul_le_mul_of_nonneg_left hclamp (by norm_num))

/-- `C¹` convex `37`-smooth cost function in Example 5.3 (`\label{5e7}`,
`pre9.4.tex:1090-1118`). -/
noncomputable def ex53Cost (x : AgentVec 1) : ℝ := ∫ t in (0 : ℝ)..(x 0), ex53Deriv1D t

theorem ex53Cost_def : ex53Cost = fun x : AgentVec 1 ↦ ∫ t in (0 : ℝ)..(x 0), ex53Deriv1D t := by
  unfold ex53Cost; rfl
@[simp] theorem ex53Cost_apply (x : AgentVec 1) :
    ex53Cost x = ∫ t in (0 : ℝ)..(x 0), ex53Deriv1D t := by rw [ex53Cost_def]

private lemma hasDerivAt_ex53Cost1D (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ex53Cost (vec1 s)) (ex53Deriv1D t) t := by
  rw [show (fun s : ℝ ↦ ex53Cost (vec1 s)) = fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, ex53Deriv1D u from
    funext fun s ↦ by simp [ex53Cost_apply]]
  exact intervalIntegral.integral_hasDerivAt_right (continuous_ex53Deriv1D.intervalIntegrable 0 t)
    (continuous_ex53Deriv1D.stronglyMeasurableAtFilter _ _) continuous_ex53Deriv1D.continuousAt

theorem ex53Cost_isMSmooth : IsMSmooth 37 ex53Cost :=
  isMSmooth_vec1 hasDerivAt_ex53Cost1D (by norm_num) ex53Deriv1D_lipschitz

theorem ex53Cost_convex : ConvexOn ℝ Set.univ ex53Cost := by
  have h1d := Monotone.convexOn_univ_of_deriv (fun t ↦ (hasDerivAt_ex53Cost1D t).differentiableAt)
    (by rw [show deriv (fun s ↦ ex53Cost (vec1 s)) = ex53Deriv1D from
      funext fun t ↦ (hasDerivAt_ex53Cost1D t).deriv]; exact monotone_ex53Deriv1D)
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  rw [(congrArg ex53Cost (vec1_coord (a • z₁ + b • z₂))).symm,
    (congrArg ex53Cost (vec1_coord z₁)).symm, (congrArg ex53Cost (vec1_coord z₂)).symm,
    show (a • z₁ + b • z₂) 0 = a * z₁ 0 + b * z₂ 0 by simp [smul_eq_mul]]
  simpa only [smul_eq_mul] using h1d.2 (Set.mem_univ (z₁ 0)) (Set.mem_univ (z₂ 0)) ha hb hab

private lemma ex53Cost_convex_grad_le (c z : AgentVec 1) :
    ex53Cost c + inner ℝ (gradient ex53Cost c) (z - c) ≤ ex53Cost z := by
  rw [gradient_vec1 hasDerivAt_ex53Cost1D, inner_vec1,
    show (vec1 (ex53Deriv1D (c 0))) 0 * (z - c) 0 = ex53Deriv1D (c 0) * (z 0 - c 0) by simp,
    (congrArg ex53Cost (vec1_coord c)).symm, (congrArg ex53Cost (vec1_coord z)).symm]
  have hmvt : ∀ a b : ℝ, a < b → ∃ ξ ∈ Set.Ioo a b,
      ex53Cost (vec1 b) - ex53Cost (vec1 a) = ex53Deriv1D ξ * (b - a) := fun a b hab ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope _ ex53Deriv1D hab
      (fun s _ ↦ (hasDerivAt_ex53Cost1D s).continuousAt.continuousWithinAt)
      fun s _ ↦ hasDerivAt_ex53Cost1D s
    exact ⟨ξ, hξ, by rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩
  rcases lt_trichotomy (c 0) (z 0) with hlt | heq | hgt
  · obtain ⟨ξ, hξ, _⟩ := hmvt (c 0) (z 0) hlt
    linarith [mul_le_mul_of_nonneg_right (monotone_ex53Deriv1D hξ.1.le) (sub_nonneg.mpr hlt.le)]
  · rw [heq]; simp
  · obtain ⟨ξ, hξ, _⟩ := hmvt (z 0) (c 0) hgt
    linarith [mul_le_mul_of_nonneg_right (monotone_ex53Deriv1D hξ.2.le) (sub_nonneg.mpr hgt.le)]

private lemma ex53_grad_of_ge_two_fifths {s : ℝ} (hs : (2 / 5 : ℝ) ≤ s) :
    gradient ex53Cost (vec1 s) = vec1 ((4 / 5 : ℝ) * Real.sin (5 / 2) - Real.cos (5 / 2)) := by
  rw [gradient_vec1 hasDerivAt_ex53Cost1D, vec1_apply, ex53Deriv1D_apply]
  split_ifs with h1 h2
  · exfalso; linarith
  · rw [le_antisymm h2 hs]; norm_num
  · rfl

/-- Example 5.3 (`\label{5e7}`, `pre9.4.tex:1090-1118`): non-uniqueness of KKT and global RAP
optimal solutions for `ex53Cost` on `P₃` with `q = (3, 0, 0)`. -/
theorem example5_3_rap_nonunique_optimal :
    let q : Fin 3 → AgentVec 1 := ![vec1 3, 0, 0]
    let xStar₁ : Fin 3 → AgentVec 1 := fun _ ↦ vec1 1
    let xStar₂ : Fin 3 → AgentVec 1 := ![vec1 (1 / 2), vec1 (1 / 2), vec1 2]
    xStar₁ ≠ xStar₂ ∧ IsRAPKKT (fun _ ↦ ex53Cost) q xStar₁ ∧
      IsRAPOptimal (fun _ ↦ ex53Cost) q xStar₁ ∧ IsRAPKKT (fun _ ↦ ex53Cost) q xStar₂ ∧
      IsRAPOptimal (fun _ ↦ ex53Cost) q xStar₂ := by
  intro q xStar₁ xStar₂
  set cR : ℝ := (4 / 5 : ℝ) * Real.sin (5 / 2) - Real.cos (5 / 2)
  have hne : xStar₁ ≠ xStar₂ := fun heq ↦ by
    have h0 := congrArg (fun v : Fin 3 → AgentVec 1 ↦ v 0 0) heq
    rw [show xStar₁ 0 = vec1 1 from rfl, show xStar₂ 0 = vec1 (1 / 2) from rfl,
      vec1_apply, vec1_apply] at h0; norm_num at h0
  have hkkt_and_opt : ∀ xStar : Fin 3 → AgentVec 1, IsRAPFeasible q xStar →
      (∀ i : Fin 3, gradient ex53Cost (xStar i) = vec1 cR) →
      IsRAPKKT (fun _ ↦ ex53Cost) q xStar ∧ IsRAPOptimal (fun _ ↦ ex53Cost) q xStar := by
    intro xStar hfeas hgrad
    refine ⟨isRAPKKT_iff.mpr ⟨hfeas, ⟨-vec1 cR, fun i ↦ by simp [hgrad i]⟩,
      fun i ↦ ex53Cost_isMSmooth.differentiable (xStar i)⟩,
      isRAPOptimal_iff.mpr ⟨hfeas, fun x hx ↦ ?_⟩⟩
    rw [isRAPFeasible_iff] at hx hfeas
    have hsum_inner : ∑ i : Fin 3, inner ℝ (gradient ex53Cost (xStar i)) (x i - xStar i) = 0 := by
      simp_rw [hgrad, ← inner_sum, Finset.sum_sub_distrib, hx, hfeas, sub_self, inner_zero_right]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      ex53Cost_convex_grad_le (xStar i) (x i)
    rw [Finset.sum_add_distrib, hsum_inner, add_zero] at hsum; exact hsum
  have h1 := hkkt_and_opt xStar₁ (by rw [isRAPFeasible_iff]; ext k; simp [Fin.sum_univ_three, q,
    xStar₁]) fun _ ↦ ex53_grad_of_ge_two_fifths (by norm_num)
  have h2 := hkkt_and_opt xStar₂
    (by rw [isRAPFeasible_iff]; ext k; simp [Fin.sum_univ_three, q, xStar₂]; norm_num)
    fun i ↦ by fin_cases i <;> exact ex53_grad_of_ge_two_fifths (by norm_num)
  exact ⟨hne, h1.1, h1.2, h2.1, h2.2⟩

/-- Example 5.3 (`\label{5e7}`, `pre9.4.tex:1090-1118`): unique global `[0, ∞)` trajectory of
MAS (4.10) on `laplacianP3_weighted` with `ex53Cost`, `q = (3, 0, 0)`, `A(t) = 8000`, `ϱ = 80`,
`x0 = (5, -5, -1)`, `y0 = z0 = u0 = 0`, equilibrium `x* = (1, 1, 1)`, and energy bound. -/
theorem example5_3_rap_trajectory :
    let q : Fin 3 → AgentVec 1 := ![vec1 3, 0, 0]
    let x0 : Fin 3 → AgentVec 1 := ![vec1 5, vec1 (-5), vec1 (-1)]
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 1
    let cR : ℝ := (4 / 5 : ℝ) * Real.sin (5 / 2) - Real.cos (5 / 2)
    let yStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (1 + cR / 100)
    let zStar : Fin 3 → AgentVec 1 := (8000 / 80 : ℝ) • ![vec1 (-2), 0, vec1 1]
    let uStar : Fin 3 → AgentVec 1 := fun i ↦ -zStar i
    IsRAPMASEquilibrium laplacianP3_weighted (fun _ ↦ ex53Cost) q 8000 80
      xStar yStar zStar uStar ∧
    ∃ x y z u : ℝ → Fin 3 → AgentVec 1, (x 0 = x0 ∧ y 0 = 0 ∧ z 0 = 0 ∧ u 0 = 0) ∧
      IsRAPMASTrajectory laplacianP3_weighted (fun _ ↦ ex53Cost) q (fun _ ↦ 8000) 80 x y z u ∧
      (∀ x' y' z' u' : ℝ → Fin 3 → AgentVec 1, (x' 0 = x0 ∧ y' 0 = 0 ∧ z' 0 = 0 ∧ u' 0 = 0) →
        IsRAPMASTrajectory laplacianP3_weighted (fun _ ↦ ex53Cost) q (fun _ ↦ 8000) 80
          x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy 200 14 2
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(8000 / (200 + 14 + 3 * 2)) *
            rapLyapunovEnergy 200 14 2
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * 80 * rapLambda1 200 2 37 9 / min 200 14) *
            rapLyapunovEnergy 200 14 2
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          80 * ((200 + 2 * 2) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 := by
  intro q x0 xStar cR yStar zStar uStar
  have heq : IsRAPMASEquilibrium laplacianP3_weighted (fun _ ↦ ex53Cost) q 8000 80
      xStar yStar zStar uStar := by
    rw [isRAPMASEquilibrium_iff]
    have hgrad : ∀ i : Fin 3, gradient ex53Cost (xStar i) = vec1 cR := fun _ ↦
      ex53_grad_of_ge_two_fifths (by norm_num)
    have hz_lap := graphLapApply_P3 zStar
    intro i; refine ⟨by ext k; simp [xStar, yStar, hgrad i]; ring, ?_,
      by rw [graphLapApply_const, show uStar = (fun _ ↦ 0) - zStar from funext fun j ↦
          (zero_sub (zStar j)).symm, graphLapApply_sub_apply, graphLapApply_const, zero_sub]; abel,
      by dsimp only [xStar, yStar]; simp only [graphLapApply_const, sub_self]⟩
    rw [graphLapApply_const]; fin_cases i
    · erw [hz_lap.1]; ext k; simp [xStar, q, zStar]; norm_num
    · erw [hz_lap.2.1]; ext k; simp [xStar, q, zStar]; norm_num
    · erw [hz_lap.2.2]; ext k; simp [xStar, q, zStar]
  refine ⟨heq, rap_ivp_lyapunovEnergy_hasDerivAt_le (W := laplacianP3_weighted)
    (f := fun _ ↦ ex53Cost) (q := q) (A := fun _ ↦ 8000) (A0 := 8000) (varrho := 80) (M := 37)
    (lam2 := 1) (lamN2 := 9) (rho := 200) (beta := 14) (gamma := 2) (by norm_num)
    (fun _ _ ↦ rfl) (by norm_num) (fun _ ↦ ex53Cost_isMSmooth) (laplacianP3_weighted_low 1)
    (laplacianP3_weighted_high 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) x0 0 0 0 heq⟩

/-! ### Example 5.7 part 2: Consensus MAS on `P₃` with `ex53Cost` -/

private lemma ex53Deriv1D_one_fifth_neg : ex53Deriv1D (1 / 5) < 0 := by
  have hsin : Real.sin 5 < 0 := by
    rw [show (5 : ℝ) = (5 - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_d4])
      (by linarith [Real.pi_lt_d4])
  have hcos : 0 < Real.cos 5 := by
    rw [show (5 : ℝ) = (5 - 2 * Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_lt_d4], by linarith [Real.pi_gt_d4]⟩
  rw [ex53Deriv1D_apply]; split_ifs <;> linarith

private lemma ex53Deriv1D_two_fifths_pos : 0 < ex53Deriv1D (2 / 5) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 5 / 2)
    (by linarith [Real.pi_gt_d4])
  have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_d4] : Real.pi / 2 <
    5 / 2) (by linarith [Real.pi_gt_d4])
  rw [ex53Deriv1D_apply]; split_ifs <;> linarith

/-- Example 5.7 part 2 (`\label{5e10}`, `pre9.4.tex:1188-1197`): existence of a consensus optimal
equilibrium `(x*, 0)` (by IVT on `ex53Deriv1D` over `[1/5, 2/5]`) and unique global `[0, ∞)`
trajectory of MAS (4.11) on `laplacianP3_weighted` with `f = (1, 2, 7) * ex53Cost`,
`A(t) = 10`, `ϱ = 1/10`, `x0 = (-50, 10, 50)`, `w0 = 0`. -/
theorem example5_7_part2_consensus_trajectory :
    let f : Fin 3 → AgentVec 1 → ℝ :=
      fun i x ↦ (match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 7) * ex53Cost x
    let x0 : Fin 3 → AgentVec 1 := ![vec1 (-50), vec1 10, vec1 50]
    (∃ xStar : Fin 3 → AgentVec 1, IsConsensusOptimal f xStar ∧
      IsConsensusMASEquilibrium laplacianP3_weighted f 10 (1 / 10) xStar 0) ∧
    ∃ x w : ℝ → Fin 3 → AgentVec 1, (x 0 = x0 ∧ w 0 = 0) ∧
      IsConsensusMASTrajectory laplacianP3_weighted f (fun _ ↦ 10) (1 / 10) x w ∧
      (∀ x' w' : ℝ → Fin 3 → AgentVec 1, (x' 0 = x0 ∧ w' 0 = 0) →
        IsConsensusMASTrajectory laplacianP3_weighted f (fun _ ↦ 10) (1 / 10) x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) := by
  intro f x0
  have hwt : ∀ i : Fin 3, 0 < (match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 7) ∧
      (match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 7) ≤ 7 := fun i ↦ by fin_cases i <;> norm_num
  have hderiv_f : ∀ i : Fin 3, ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f i (vec1 s))
      ((match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 7) * ex53Deriv1D t) t := fun i t ↦
    (hasDerivAt_ex53Cost1D t).const_mul _
  have hf_smooth : ∀ i : Fin 3, IsMSmooth (7 * 37) (f i) := fun i ↦
    isMSmooth_vec1 (hderiv_f i) (by norm_num) fun t s ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (hwt i).1,
        show (7 * 37 : ℝ) * |t - s| = 7 * (37 * |t - s|) by ring]
      exact mul_le_mul (hwt i).2 (ex53Deriv1D_lipschitz t s) (abs_nonneg _) (by norm_num)
  obtain ⟨sStar, _, hsStar⟩ := intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5)
    continuous_ex53Deriv1D.continuousOn ⟨ex53Deriv1D_one_fifth_neg.le,
      ex53Deriv1D_two_fifths_pos.le⟩
  let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 sStar
  have heq : IsConsensusMASEquilibrium laplacianP3_weighted f 10 (1 / 10) xStar 0 := by
    rw [isConsensusMASEquilibrium_iff]; intro i
    rw [gradient_vec1 (hderiv_f i), show (xStar i) 0 = sStar from vec1_apply _ _, hsStar,
      mul_zero, vec1_zero, show xStar = fun _ ↦ vec1 sStar from rfl, graphLapApply_const,
      show (0 : Fin 3 → AgentVec 1) = fun _ ↦ 0 from rfl, graphLapApply_const]; simp
  have hopt : IsConsensusOptimal f xStar := by
    rw [isConsensusOptimal_iff]
    refine ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl, fun x _ ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    have hle := ex53Cost_convex_grad_le (vec1 sStar) (x i)
    rw [gradient_vec1 hasDerivAt_ex53Cost1D, vec1_apply, hsStar, vec1_zero,
      inner_zero_left, add_zero] at hle
    exact mul_le_mul_of_nonneg_left hle (hwt i).1.le
  exact ⟨⟨xStar, hopt, heq⟩, existsUnique_consensusMASTrajectory_const laplacianP3_weighted
    (by norm_num : (0 : ℝ) < 10) (fun _ _ ↦ rfl) hf_smooth x0 0⟩

/-! ### Examples 5.4 & 5.8: Oscillatory Non-Smooth and Non-Differentiable Costs -/

private lemma tendsto_one_div_mul_two_pi_add {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) * (2 * Real.pi) + c)) atTop (𝓝[≠] 0) := by
  set m : ℝ := min (2 * Real.pi) c; have hm : 0 < m := lt_min (by positivity) hc
  have hle (k : ℕ) : 1 / ((k : ℝ) * (2 * Real.pi) + c) ≤ (1 / m) * (1 / ((k : ℝ) + 1)) :=
    (one_div_le_one_div_of_le (by positivity : 0 < m * ((k : ℝ) + 1)) <| by
      nlinarith [min_le_left (2 * Real.pi) c, min_le_right (2 * Real.pi) c,
        Nat.cast_nonneg (α := ℝ) k]).trans_eq (by field_simp)
  exact tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun k ↦ by positivity) hle
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / m)),
    Filter.Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩

private lemma not_convex_of_osc_pow (p : ℕ) :
    ¬ ConvexOn ℝ Set.univ (fun x : AgentVec 1 ↦
      if x 0 = 0 then 0 else (x 0) ^ p * Real.sin (1 / x 0)) := by
  intro hconv
  have hs7 : Real.sin (1 / (2 / (7 * Real.pi))) = -1 := by
    rw [show 1 / (2 / (7 * Real.pi)) = (Real.pi / 2 + Real.pi) + 2 * Real.pi by field_simp; ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hs3 : Real.sin (1 / (2 / (3 * Real.pi))) = -1 := by
    rw [show 1 / (2 / (3 * Real.pi)) = Real.pi / 2 + Real.pi by field_simp; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hs5 : Real.sin (1 / (2 / (5 * Real.pi))) = 1 := by
    rw [show 1 / (2 / (5 * Real.pi)) = Real.pi / 2 + 2 * Real.pi by field_simp; ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hcomb : (7 / 10 : ℝ) • vec1 (2 / (7 * Real.pi)) +
      (3 / 10 : ℝ) • vec1 (2 / (3 * Real.pi)) = vec1 (2 / (5 * Real.pi)) := by
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply]; field_simp; ring
  have hineq := hconv.2 (Set.mem_univ (vec1 (2 / (7 * Real.pi))))
    (Set.mem_univ (vec1 (2 / (3 * Real.pi))))
    (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num : (0 : ℝ) ≤ 3 / 10) (by norm_num)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
  have hn (n : ℝ) (h : 0 < n) : 2 / (n * Real.pi) ≠ 0 := by positivity
  simp only [vec1_apply, hn 7 (by norm_num), hn 3 (by norm_num), hn 5 (by norm_num), ↓reduceIte,
    hs7, hs3, hs5, mul_neg_one, mul_one] at hineq
  linarith [show 0 < (2 / (7 * Real.pi)) ^ p by positivity,
    show 0 < (2 / (3 * Real.pi)) ^ p by positivity, show 0 < (2 / (5 * Real.pi)) ^ p by positivity]

/-- Oscillatory differentiable cost with discontinuous gradient in Example 5.4 (`\label{5e8}`,
`pre9.4.tex:1122-1137`): `f(x) = x² sin(1/x)` (`0` at `0`). -/
noncomputable def ex54Cost (x : AgentVec 1) : ℝ :=
  if x 0 = 0 then 0 else (x 0) ^ 2 * Real.sin (1 / x 0)

theorem ex54Cost_def :
    ex54Cost = fun x : AgentVec 1 ↦ if x 0 = 0 then 0 else (x 0) ^ 2 * Real.sin (1 / x 0) := by
  unfold ex54Cost; rfl
@[simp] theorem ex54Cost_apply (x : AgentVec 1) :
    ex54Cost x = if x 0 = 0 then 0 else (x 0) ^ 2 * Real.sin (1 / x 0) := by rw [ex54Cost_def]

private noncomputable def ex54Deriv1D (t : ℝ) : ℝ :=
  if t = 0 then 0 else 2 * t * Real.sin (1 / t) - Real.cos (1 / t)

private lemma hasDerivAt_ex54Cost1D (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ex54Cost (vec1 s)) (ex54Deriv1D t) t := by
  rw [show (fun s : ℝ ↦ ex54Cost (vec1 s)) = fun s ↦ if s = 0 then 0 else
    s ^ 2 * Real.sin (1 / s) from funext fun s ↦ by simp [ex54Cost_apply]]
  by_cases ht : t = 0
  · subst ht; rw [ex54Deriv1D, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε; filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [slope_def_field, Real.dist_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; simp only [sub_zero]
    by_cases hs0 : s = 0
    · subst hs0; simpa
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0, sq, mul_assoc, mul_div_cancel_left₀ _ hs0,
        abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sin_le_one (1 / s))).trans_lt hs
  · rw [ex54Deriv1D, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa only [one_div] using hasDerivAt_inv ht
    have hd_val : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sin (1 / s))
        (2 * t * Real.sin (1 / t) - Real.cos (1 / t)) t :=
      ((hasDerivAt_pow 2 t).mul ((Real.hasDerivAt_sin (1 / t)).comp t hd_inv)).congr_deriv
        (by simp only [Function.comp_apply]; field_simp [ht]; ring)
    exact hd_val.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (compl_singleton_mem_nhds ht)
      fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs)

theorem ex54Cost_differentiable : Differentiable ℝ ex54Cost :=
  differentiable_vec1 hasDerivAt_ex54Cost1D

theorem ex54Cost_not_continuous_grad : ¬ Continuous (gradient ex54Cost) := by
  intro hcont
  let seq : ℕ → AgentVec 1 := fun k ↦ vec1 (1 / ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi))
  have hseq : Tendsto seq atTop (𝓝 0) := by
    have h0 := ((vec1_eq_vec1CLM ▸ vec1CLM.continuous).tendsto 0).comp
      ((tendsto_one_div_mul_two_pi_add (by positivity : 0 < 2 * Real.pi)).mono_right
        nhdsWithin_le_nhds)
    simpa only [vec1_zero, Function.comp_def] using h0
  have h_grad_tend : Tendsto (fun k ↦ gradient ex54Cost (seq k)) atTop (𝓝 (gradient ex54Cost 0)) :=
    (hcont.tendsto 0).comp hseq
  have h_grad_zero : gradient ex54Cost 0 = 0 := by
    rw [← vec1_zero, gradient_vec1 hasDerivAt_ex54Cost1D]; ext m; simp [ex54Deriv1D]
  have h_grad_seq : ∀ k : ℕ, gradient ex54Cost (seq k) = vec1 (-1) := fun k ↦ by
    rw [gradient_vec1 hasDerivAt_ex54Cost1D]
    have hne : 1 / ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi) ≠ 0 := by positivity
    have hinv : 1 / (1 / ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi)) =
        (0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by rw [one_div_one_div]; push_cast; ring
    simp only [seq, vec1_apply, ex54Deriv1D, hne, ↓reduceIte, hinv, Real.sin_add_nat_mul_two_pi,
      Real.cos_add_nat_mul_two_pi, Real.sin_zero, Real.cos_zero, mul_zero, zero_sub]
  simp only [h_grad_seq, h_grad_zero] at h_grad_tend
  exact absurd (congrArg (fun v : AgentVec 1 ↦ v 0)
    (tendsto_nhds_unique tendsto_const_nhds h_grad_tend : vec1 (-1) = 0)) (by simp)

theorem ex54Cost_not_isMSmooth (M : ℝ) : ¬ IsMSmooth M ex54Cost :=
  fun h ↦ ex54Cost_not_continuous_grad h.continuous_grad

theorem ex54Cost_not_isGenSmooth (M Mtilde : ℝ) : ¬ IsGenSmooth M Mtilde ex54Cost :=
  fun h ↦ ex54Cost_not_continuous_grad h.continuous_grad

theorem ex54Cost_not_convex : ¬ ConvexOn ℝ Set.univ ex54Cost := by
  simpa only [ex54Cost_def] using not_convex_of_osc_pow 2

/-- Oscillatory non-differentiable cost in Example 5.8 (`\label{5e11}`, `pre9.4.tex:1212-1223`):
`f(x) = x sin(1/x)` (`0` at `0`). -/
noncomputable def ex58Cost (x : AgentVec 1) : ℝ :=
  if x 0 = 0 then 0 else (x 0) * Real.sin (1 / x 0)

theorem ex58Cost_def :
    ex58Cost = fun x : AgentVec 1 ↦ if x 0 = 0 then 0 else (x 0) * Real.sin (1 / x 0) := by
  unfold ex58Cost; rfl
@[simp] theorem ex58Cost_apply (x : AgentVec 1) :
    ex58Cost x = if x 0 = 0 then 0 else (x 0) * Real.sin (1 / x 0) := by rw [ex58Cost_def]

theorem ex58Cost_not_differentiableAt_zero : ¬ DifferentiableAt ℝ ex58Cost 0 := by
  intro hdiff
  have hvec : HasDerivAt vec1 (vec1 1) 0 := by rw [vec1_eq_vec1CLM]; simpa [vec1CLM,
    ContinuousLinearMap.toSpanSingleton_apply] using vec1CLM.hasDerivAt
  have hsl : Tendsto (slope (fun s ↦ ex58Cost (vec1 s)) 0) (𝓝[≠] 0)
      (𝓝 (deriv (fun s ↦ ex58Cost (vec1 s)) 0)) :=
    hasDerivAt_iff_tendsto_slope.mp ((vec1_zero ▸ hdiff).comp 0 hvec.differentiableAt).hasDerivAt
  have hlim : ∀ c v : ℝ, 0 < c → (∀ k : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi) + c) = v) →
      deriv (fun s : ℝ ↦ ex58Cost (vec1 s)) 0 = v := fun c v hc hv ↦ by
    refine tendsto_nhds_unique (hsl.comp (tendsto_one_div_mul_two_pi_add hc))
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_))
    have hne : 1 / ((k : ℝ) * (2 * Real.pi) + c) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    rw [slope_def_field, ex58Cost_apply, vec1_apply, ex58Cost_apply, vec1_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      sub_zero, sub_zero, mul_div_cancel_left₀ _ hne, one_div_one_div, hv k]
  linarith [hlim (Real.pi / 2) 1 (by positivity) fun k ↦ by
      rw [add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two],
    hlim (3 * Real.pi / 2) (-1) (by positivity) fun k ↦ by
      rw [show (k : ℝ) * (2 * Real.pi) + 3 * Real.pi / 2 =
          (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]]

theorem ex58Cost_not_convex : ¬ ConvexOn ℝ Set.univ ex58Cost := by
  simpa only [ex58Cost_def, pow_one] using not_convex_of_osc_pow 1

end Papers.arxiv_2409_03188
