module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Piccioli, "Computing an Aircraft's
   Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind",
   arXiv:2407.18056 (v1), https://arxiv.org/abs/2407.18056v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2407_18056.AnalyticalAndTurns
public import Papers.arxiv_2407_18056.Defs
public import Papers.arxiv_2407_18056.MinimalReturnAltitude
public import Papers.arxiv_2407_18056.ReachableRegion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# MRAP vs. GRRP Trajectory Comparison, Staircase Analysis, and Joint Domain Non-Vacuity

Formalizes the minimal return altitude threshold property, the MRAP optimal direction field
$\hat{\bm a}_M$, windless cone value functions and obstacle-free trajectory coincidence, the
staircase-terrain comparison between GRRP and MRAP trajectories, and intended-domain joint
non-vacuity from `arXiv:2407.18056v1` (*Computing an Aircraft's Gliding Range and Minimal Return
Altitude in Presence of Obstacles and Wind* by Giovanni Piccioli).

## Source correspondence
- `apssamp.tex` Section I (line 117) and Section II.D (`sec:mrap_main`, lines 260--278): minimal
  return altitude threshold property and MRAP vector field $\hat{\bm a}_M$ (`IsMRAPOptimalDir`).
- `apssamp.tex` Section II.D (lines 276--277), Appendix B (`app:analytic_grrp_mrap`), and
  Appendix H (`app:optimal_traj_mrap_grrp`, line 933): windless cone value functions and
  obstacle-free trajectory coincidence (`obstacleFree_trajectories_coincide`).
- `apssamp.tex` Appendix H (`app:optimal_traj_mrap_grrp`, `fig:grrp_mrap_traj_diff`, lines
  897--932): staircase terrain return altitude and comparison of $\gamma_G$ and $\gamma_M$.

## Formalization Notes
See `README.md#formalization-notes` for the transverse-strip domain restriction on the printed
staircase formula in Appendix H (`apssamp.tex` lines 916--923), witnessed by
`staircasePrintedV_counterexample` and proved on $|y_2| \le \sqrt{8911}$ by
`minReturnAltitude_staircase_eq_printed`.
-/

public section
namespace Papers.arxiv_2407_18056
open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology ContDiff
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. MRAP Reachability Threshold and Optimal Direction Field -/

/-- Monotonicity of gliding reachability in initial altitude under altitude-independent wind. -/
theorem glidingReachableRegion_mono_altitude {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : Plane × ℝ → Plane} {hMin : Plane → ℝ} (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂))
    {y x_a : Plane} {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂)
    (hx : x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₁) :
    x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₂ := by
  rcases mem_glidingReachableRegion_iff.mp hx with ⟨h_f, x, a, hadm⟩
  rw [admissibleHeightTraj_def] at hadm
  rcases hadm with ⟨hh_f, ha_meas, hvel_int, hx_eq, hxf, hhMin, hctrl⟩
  have hvel (p : Plane) (u : ℝ) (v : Plane) :
      altitudeLossVel s W p (z₂ - u) v = altitudeLossVel s W p (z₁ - u) v := by
    simp only [altitudeLossVel_def, hW p (z₂ - u) (z₁ - u)]
  rw [mem_glidingReachableRegion_iff]; refine ⟨h_f, x, a, ?_⟩; rw [admissibleHeightTraj_def]
  refine ⟨hh_f, ha_meas, hvel_int.congr fun u _ ↦ (hvel (x u) u (a u)).symm, fun h hh ↦ ?_, hxf,
    fun h hh ↦ (hhMin h hh).trans (by linarith), fun h hh ↦ ?_⟩
  · rw [hx_eq h hh]; congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ (hvel (x u) u (a u)).symm
  · rw [mem_allowedGroundSpeeds_iff_sub, hW (x h) (z₂ - h) (z₁ - h)]
    exact mem_allowedGroundSpeeds_iff_sub.mp (hctrl h hh)

/-- Reachability of $\bm x_a$ from $(\bm y, z_0)$ bounds `minReturnAltitude` above by $z_0$. -/
theorem minReturnAltitude_le_of_mem_glidingReachableRegion {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : Plane × ℝ → Plane} {hMin : Plane → ℝ} {x_a y : Plane} {z₀ : ℝ}
    (hx : x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀) :
    minReturnAltitude s vStall vNeverExceed W hMin x_a y ≤ z₀ := by
  rw [minReturnAltitude_def]; exact csInf_le (bddBelow_mrap_set _ _ _ _ _ _ _) hx

/-- Under altitude-independent wind and nonempty return reachability, every initial altitude
strictly above `minReturnAltitude` reaches the airfield $\bm x_a$. -/
theorem mem_glidingReachableRegion_of_minReturnAltitude_lt {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : Plane × ℝ → Plane} {hMin : Plane → ℝ} (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂))
    {x_a y : Plane} {z₀ : ℝ}
    (hne : {z : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z}.Nonempty)
    (hlt : minReturnAltitude s vStall vNeverExceed W hMin x_a y < z₀) :
    x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀ := by
  rw [minReturnAltitude_def] at hlt
  obtain ⟨z₁, hz₁, hlt₁⟩ := (csInf_lt_iff (bddBelow_mrap_set _ _ _ _ _ _ _) hne).mp hlt
  exact glidingReachableRegion_mono_altitude hW hlt₁.le hz₁

/-- Threshold equivalence when `minReturnAltitude` is attained under altitude-independent wind. -/
theorem mem_glidingReachableRegion_iff_minReturnAltitude_le {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : Plane × ℝ → Plane} {hMin : Plane → ℝ} (hW : ∀ x z₁ z₂, W (x, z₁) = W (x, z₂))
    {x_a y : Plane} {z₀ : ℝ} (hatt : x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y
      (minReturnAltitude s vStall vNeverExceed W hMin x_a y)) :
    x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀ ↔
      minReturnAltitude s vStall vNeverExceed W hMin x_a y ≤ z₀ :=
  ⟨minReturnAltitude_le_of_mem_glidingReachableRegion,
    fun hle ↦ glidingReachableRegion_mono_altitude hW hle hatt⟩

/-- Predicate stating that $\hat{\bm a}_M(\bm y) \in S^1$ attains the directional maximum in the
MRAP Hamilton-Jacobi-Bellman equation at contact and interior points. -/
def IsMRAPOptimalDir (g : Plane → ℝ → Plane → ℝ) (hMin V : Plane → ℝ) (y aHatM : Plane) : Prop :=
  aHatM ∈ unitCircle ∧ (V y = hMin y → ∀ aHat ∈ unitCircle,
    ⟪gradient V y, aHat⟫ * (max (1 / g y (V y) (-aHat)) ⟪gradient hMin y, aHat⟫)⁻¹ ≤
      ⟪gradient V y, aHatM⟫ * (max (1 / g y (V y) (-aHatM)) ⟪gradient hMin y, aHatM⟫)⁻¹) ∧
  (hMin y < V y → ∀ aHat ∈ unitCircle,
    ⟪gradient V y, aHat⟫ * g y (V y) (-aHat) ≤ ⟪gradient V y, aHatM⟫ * g y (V y) (-aHatM))
/-- Explicit unfolding characterization of `IsMRAPOptimalDir`. -/
theorem isMRAPOptimalDir_def (g : Plane → ℝ → Plane → ℝ) (hMin V : Plane → ℝ) (y aHatM : Plane) :
    IsMRAPOptimalDir g hMin V y aHatM ↔ aHatM ∈ unitCircle ∧ (V y = hMin y → ∀ aHat ∈ unitCircle,
      ⟪gradient V y, aHat⟫ * (max (1 / g y (V y) (-aHat)) ⟪gradient hMin y, aHat⟫)⁻¹ ≤
        ⟪gradient V y, aHatM⟫ * (max (1 / g y (V y) (-aHatM)) ⟪gradient hMin y, aHatM⟫)⁻¹) ∧
    (hMin y < V y → ∀ aHat ∈ unitCircle, ⟪gradient V y, aHat⟫ * g y (V y) (-aHat) ≤
      ⟪gradient V y, aHatM⟫ * g y (V y) (-aHatM)) := by rfl
/-- Simp characterization of `IsMRAPOptimalDir`. -/
@[simp] theorem isMRAPOptimalDir_iff {g : Plane → ℝ → Plane → ℝ} {hMin V : Plane → ℝ}
    {y aHatM : Plane} : IsMRAPOptimalDir g hMin V y aHatM ↔ aHatM ∈ unitCircle ∧
      (V y = hMin y → ∀ aHat ∈ unitCircle,
        ⟪gradient V y, aHat⟫ * (max (1 / g y (V y) (-aHat)) ⟪gradient hMin y, aHat⟫)⁻¹ ≤
          ⟪gradient V y, aHatM⟫ * (max (1 / g y (V y) (-aHatM)) ⟪gradient hMin y, aHatM⟫)⁻¹) ∧
      (hMin y < V y → ∀ aHat ∈ unitCircle, ⟪gradient V y, aHat⟫ * g y (V y) (-aHat) ≤
        ⟪gradient V y, aHatM⟫ * g y (V y) (-aHatM)) := by rfl

private lemma norm_inv_smul_mem_unitCircle' {v : Plane} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ unitCircle := by
  rw [mem_unitCircle_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
private lemma inner_norm_inv_smul_self' {v : Plane} (hv : v ≠ 0) : ⟪v, ‖v‖⁻¹ • v⟫ = ‖v‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
private lemma neg_mem_unitCircle {u : Plane} (hu : u ∈ unitCircle) : -u ∈ unitCircle := by
  rw [mem_unitCircle_iff, norm_neg, (mem_unitCircle_iff u).mp hu]

private lemma isMRAPOptimalDir_of_const_on_unitCircle {g : Plane → ℝ → Plane → ℝ} {gConst : ℝ}
    {hMin V : Plane → ℝ} {y : Plane} (hg_pos : 0 < gConst)
    (hg : ∀ u ∈ unitCircle, g y (V y) u = gConst) (hgrad : gradient V y ≠ 0)
    (hcontact : V y = hMin y → gradient V y = gradient hMin y ∧ 1 / gConst ≤ ‖gradient hMin y‖) :
    IsMRAPOptimalDir g hMin V y (‖gradient V y‖⁻¹ • gradient V y) := by
  set u := ‖gradient V y‖⁻¹ • gradient V y
  have hu : u ∈ unitCircle := norm_inv_smul_mem_unitCircle' hgrad
  rw [isMRAPOptimalDir_iff]; refine ⟨hu, fun heq aHat haHat ↦ ?_, fun _ aHat haHat ↦ ?_⟩
  · obtain ⟨hgrad_eq, hst⟩ := hcontact heq
    have hpos : 0 < ‖gradient hMin y‖ := (one_div_pos.mpr hg_pos).trans_le hst
    rw [hgrad_eq, hg (-aHat) (neg_mem_unitCircle haHat), hg (-u) (neg_mem_unitCircle hu),
      show u = ‖gradient hMin y‖⁻¹ • gradient hMin y by simp [u, hgrad_eq],
      inner_norm_inv_smul_self' (norm_ne_zero_iff.mp hpos.ne'), max_eq_right hst,
      mul_inv_cancel₀ hpos.ne']
    have hden : 0 < max (1 / gConst) ⟪gradient hMin y, aHat⟫ :=
      (one_div_pos.mpr hg_pos).trans_le (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hden.le)).trans_eq
      (mul_inv_cancel₀ hden.ne')
  · rw [hg (-aHat) (neg_mem_unitCircle haHat), hg (-u) (neg_mem_unitCircle hu),
      inner_norm_inv_smul_self' hgrad]
    exact mul_le_mul_of_nonneg_right
      ((real_inner_le_norm _ _).trans_eq (by rw [(mem_unitCircle_iff aHat).mp haHat, mul_one]))
      hg_pos.le

/-- Windless normalized-gradient formula for `IsMRAPOptimalDir` under constant $g_{\mathrm{const}}
> 0$. -/
theorem isMRAPOptimalDir_const {gConst : ℝ} (hg_pos : 0 < gConst) {hMin V : Plane → ℝ} {y : Plane}
    (hgrad : gradient V y ≠ 0)
    (hcontact : V y = hMin y → gradient V y = gradient hMin y ∧ 1 / gConst ≤ ‖gradient hMin y‖) :
    IsMRAPOptimalDir (fun _ _ _ ↦ gConst) hMin V y (‖gradient V y‖⁻¹ • gradient V y) :=
  isMRAPOptimalDir_of_const_on_unitCircle hg_pos (fun _ _ ↦ rfl) hgrad hcontact

private lemma isMRAPOptimalDir_unit_of_lt {g : Plane → ℝ → Plane → ℝ} {hMin V : Plane → ℝ}
    {y w : Plane} (hg : ∀ u ∈ unitCircle, g y (V y) u = 1) (hlt : hMin y < V y)
    (hw : w ∈ unitCircle) (hgrad : gradient V y = w) : IsMRAPOptimalDir g hMin V y w := by
  have hnorm : ‖w‖ = 1 := (mem_unitCircle_iff w).mp hw
  have hne : gradient V y ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hnorm, ← hgrad, h0, norm_zero])
  have hunit : ‖gradient V y‖⁻¹ • gradient V y = w := by rw [hgrad, hnorm, inv_one, one_smul]
  exact hunit ▸ isMRAPOptimalDir_of_const_on_unitCircle zero_lt_one hg hne
    fun heq ↦ absurd heq hlt.ne'

private lemma isGRRPOptimalDir_unit {g : Plane → ℝ → Plane → ℝ} {z₀ : ℝ} {U : Plane → ℝ}
    {y w : Plane} (hg : ∀ u ∈ unitCircle, g y (z₀ - U y) u = 1) (hw : w ∈ unitCircle)
    (hgrad : gradient U y = w) : IsGRRPOptimalDir g z₀ U y w := by
  rw [isGRRPOptimalDir_iff]; refine ⟨hw, fun aHat haHat ↦ ?_⟩
  rw [hg aHat haHat, hg w hw, hgrad, mul_one, mul_one, real_inner_self_eq_norm_sq,
    (mem_unitCircle_iff w).mp hw, one_pow]
  exact (real_inner_le_norm w aHat).trans_eq
    (by rw [(mem_unitCircle_iff w).mp hw, (mem_unitCircle_iff aHat).mp haHat, mul_one])

/-! ### 2. Quadratic Unit-Glide Polar, Cone Value Functions, and Trajectory Coincidence -/

/-- Smooth quadratic aerodynamic polar $s(v) = -(v^2 + 1) / 2$ with unit maximal glide ratio. -/
noncomputable def unitGlidePolar (v : ℝ) : ℝ := -(v ^ 2 + 1) / 2
/-- Function-level unfolding identity for `unitGlidePolar`. -/
theorem unitGlidePolar_def : unitGlidePolar = fun v : ℝ ↦ -(v ^ 2 + 1) / 2 := by rfl
/-- Pointwise evaluation formula for `unitGlidePolar`. -/
@[simp] theorem unitGlidePolar_apply (v : ℝ) : unitGlidePolar v = -(v ^ 2 + 1) / 2 := by rfl
/-- Smoothness ($C^\infty$) of `unitGlidePolar` on $\mathbb{R}$. -/
theorem contDiff_unitGlidePolar : ContDiff ℝ ∞ unitGlidePolar := by
  rw [unitGlidePolar_def]; exact ((contDiff_id.pow 2).add contDiff_const).neg.div_const 2
/-- Strict negativity of `unitGlidePolar` for all nonnegative horizontal airspeeds. -/
theorem unitGlidePolar_neg : ∀ v ≥ 0, unitGlidePolar v < 0 := fun v _ ↦ by
  rw [unitGlidePolar_apply]; linarith [sq_nonneg v]
/-- Every unit horizontal vector lies in `allowedAirspeeds unitGlidePolar 1 2`. -/
theorem unitCircle_subset_allowedAirspeeds_unitGlidePolar :
    ∀ u ∈ unitCircle, u ∈ allowedAirspeeds unitGlidePolar 1 2 := fun u hu ↦ by
  rw [mem_allowedAirspeeds_iff, norm_airspeedVec, (mem_unitCircle_iff u).mp hu,
    unitGlidePolar_apply]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [Real.sq_sqrt (by positivity)]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [Real.sq_sqrt (by positivity)]; norm_num)⟩
/-- Nonemptiness of `allowedAirspeeds unitGlidePolar 1 2`. -/
theorem allowedAirspeeds_unitGlidePolar_nonempty :
    (allowedAirspeeds unitGlidePolar 1 2).Nonempty :=
  ⟨vec2 1 0, unitCircle_subset_allowedAirspeeds_unitGlidePolar _
    (by simp [mem_unitCircle_iff, norm_vec2])⟩
/-- Under zero wind, `unitGlidePolar` has glide ratio bounded above by $1$ everywhere. -/
theorem glideRatio_unitGlidePolar_le_one (x : Plane) (z : ℝ) (a : Plane) :
    glideRatio unitGlidePolar 0 x z a ≤ 1 := by
  rw [glideRatio_def, Pi.zero_apply, sub_zero, unitGlidePolar_apply,
    div_le_one (abs_pos.mpr (by linarith [sq_nonneg ‖a‖])),
    abs_of_neg (by linarith [sq_nonneg ‖a‖])]; nlinarith [sq_nonneg (‖a‖ - 1)]
/-- Under zero wind, every unit horizontal ground speed achieves exact glide ratio $1$. -/
theorem glideRatio_unitGlidePolar_of_mem_unitCircle (x : Plane) (z : ℝ) {u : Plane}
    (hu : u ∈ unitCircle) : glideRatio unitGlidePolar 0 x z u = 1 := by
  rw [glideRatio_def, Pi.zero_apply, sub_zero, (mem_unitCircle_iff u).mp hu, unitGlidePolar_apply]
  norm_num
/-- Maximal isotropic windless glide ratio of `unitGlidePolar` on $(1, 2)$ equals $1$. -/
theorem windlessGlideRatio_unitGlidePolar : windlessGlideRatio unitGlidePolar 1 2 = 1 := by
  rw [windlessGlideRatio_def]
  let S := {v : ℝ | ∃ r > (0 : ℝ), 1 < √(r ^ 2 + (unitGlidePolar r) ^ 2) ∧
    √(r ^ 2 + (unitGlidePolar r) ^ 2) < 2 ∧ v = r / |unitGlidePolar r|}
  have hmem : (1 : ℝ) ∈ S := ⟨1, zero_lt_one,
    lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [unitGlidePolar_apply, Real.sq_sqrt (by positivity)]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [unitGlidePolar_apply, Real.sq_sqrt (by positivity)]; norm_num),
    by simp [unitGlidePolar_apply]⟩
  have hub : ∀ v ∈ S, v ≤ 1 := fun v ⟨r, hr, _, _, hv⟩ ↦ by
    rw [hv, div_le_one (abs_pos.mpr (unitGlidePolar_neg r hr.le).ne), unitGlidePolar_apply,
      abs_of_neg (by linarith [sq_nonneg r])]; nlinarith [sq_nonneg (r - 1)]
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem)

private lemma dirGlideRatio_unitGlidePolar (y : Plane) (z : ℝ) {u : Plane} (hu : u ∈ unitCircle) :
    dirGlideRatio unitGlidePolar 1 2 0 y z u = 1 := by
  rw [dirGlideRatio_zero_wind unitGlidePolar 1 2 y z hu, windlessGlideRatio_unitGlidePolar]
private lemma altitudeLossVel_unitGlidePolar_unitCircle (x : Plane) (z : ℝ) {u : Plane}
    (hu : u ∈ unitCircle) : altitudeLossVel unitGlidePolar 0 x z u = u := by
  rw [altitudeLossVel_eq_glideRatio_smul, glideRatio_unitGlidePolar_of_mem_unitCircle x z hu,
    (mem_unitCircle_iff u).mp hu, inv_one, one_smul, one_smul]

/-- $1$-Lipschitz horizontal displacement bound along every admissible lost-altitude trajectory for
`unitGlidePolar` under zero wind. -/
theorem admissibleHeightTraj_norm_sub_le {hMin : Plane → ℝ} {x₀ y : Plane} {z₀ h_f : ℝ}
    {x a : ℝ → Plane} (hadm : AdmissibleHeightTraj unitGlidePolar 1 2 0 hMin x₀ z₀ y h_f x a)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ∈ Icc 0 h_f) (hh₂ : h₂ ∈ Icc 0 h_f) (hle : h₁ ≤ h₂) :
    ‖x h₂ - x h₁‖ ≤ h₂ - h₁ := by
  rw [admissibleHeightTraj_def] at hadm; rcases hadm with ⟨hh_f, _, hvel_int, hx_eq, _, _, _⟩
  let F : ℝ → Plane := fun u ↦ altitudeLossVel unitGlidePolar 0 (x u) (z₀ - u) (a u)
  have hsub (b c : ℝ) (hb : b ∈ Icc 0 h_f) (hc : c ∈ Icc 0 h_f) : IntervalIntegrable F volume b c :=
    hvel_int.mono_set ((uIcc_subset_Icc hb hc).trans (by rw [uIcc_of_le hh_f]))
  have hdiff : x h₂ - x h₁ = ∫ u in h₁..h₂, F u := by
    rw [hx_eq h₂ hh₂, hx_eq h₁ hh₁, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (hsub 0 h₂ ⟨le_rfl, hh_f⟩ hh₂)
      (hsub 0 h₁ ⟨le_rfl, hh_f⟩ hh₁)
  have hnorm : ‖∫ u in h₁..h₂, F u‖ ≤ 1 * |h₂ - h₁| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
      rw [norm_altitudeLossVel]; exact glideRatio_unitGlidePolar_le_one (x u) (z₀ - u) (a u)
  rw [hdiff]; rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm

/-- Endpoint altitude-loss lower bound $\|\bm y - \bm x_0\| \le h_f$ for `unitGlidePolar` under
zero wind. -/
theorem admissibleHeightTraj_dist_le {hMin : Plane → ℝ} {x₀ y : Plane} {z₀ h_f : ℝ}
    {x a : ℝ → Plane} (hadm : AdmissibleHeightTraj unitGlidePolar 1 2 0 hMin x₀ z₀ y h_f x a) :
    ‖y - x₀‖ ≤ h_f := by
  have h := hadm; rw [admissibleHeightTraj_def] at h; rcases h with ⟨hh_f, _, _, hx_eq, hxf, _, _⟩
  have hx0 : x 0 = x₀ := by simpa using hx_eq 0 ⟨le_rfl, hh_f⟩
  simpa [hx0, hxf] using admissibleHeightTraj_norm_sub_le hadm ⟨le_rfl, hh_f⟩ ⟨hh_f, le_rfl⟩ hh_f

private lemma continuousOn_admissibleHeightTraj_unitGlidePolar {hMin : Plane → ℝ} {x₀ y : Plane}
    {z₀ h_f : ℝ} {x a : ℝ → Plane}
    (hadm : AdmissibleHeightTraj unitGlidePolar 1 2 0 hMin x₀ z₀ y h_f x a) :
    ContinuousOn x (Icc 0 h_f) := by
  rw [Metric.continuousOn_iff]; intro h₁ hh₁ ε hε; refine ⟨ε, hε, fun h₂ hh₂ hd ↦ ?_⟩
  rw [dist_eq_norm]; rw [Real.dist_eq] at hd; rcases le_total h₁ h₂ with hle | hle
  · exact (admissibleHeightTraj_norm_sub_le hadm hh₁ hh₂ hle).trans_lt
      (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd)
  · rw [norm_sub_rev]; exact (admissibleHeightTraj_norm_sub_le hadm hh₂ hh₁ hle).trans_lt
      (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd)

private noncomputable def unitStepDir (p q : Plane) : Plane :=
  if q = p then vec2 1 0 else ‖q - p‖⁻¹ • (q - p)
private lemma admissibleHeightTraj_segment {hMin : Plane → ℝ} (p q : Plane) (z₀ : ℝ)
    (hhMin : ∀ h ∈ Icc 0 ‖q - p‖, hMin (p + h • unitStepDir p q) ≤ z₀ - h) :
    AdmissibleHeightTraj unitGlidePolar 1 2 0 hMin p z₀ q ‖q - p‖
      (fun h ↦ p + h • unitStepDir p q) (fun _ ↦ unitStepDir p q) := by
  have hu : unitStepDir p q ∈ unitCircle := by
    dsimp [unitStepDir]; split_ifs with hqp
    · simp [mem_unitCircle_iff, norm_vec2]
    · exact norm_inv_smul_mem_unitCircle' (sub_ne_zero.mpr hqp)
  have hsmul : ‖q - p‖ • unitStepDir p q = q - p := by
    dsimp [unitStepDir]; split_ifs with hqp
    · simp [hqp]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqp)) (q - p)
  have hvel : (fun h ↦ altitudeLossVel unitGlidePolar 0 (p + h • unitStepDir p q) (z₀ - h)
      (unitStepDir p q)) = fun _ ↦ unitStepDir p q :=
    funext fun _ ↦ altitudeLossVel_unitGlidePolar_unitCircle _ _ hu
  rw [admissibleHeightTraj_def]
  refine ⟨norm_nonneg _, measurable_const, by rw [hvel]; exact intervalIntegrable_const,
    fun h _ ↦ by rw [hvel, intervalIntegral.integral_const, sub_zero],
    by rw [hsmul, add_sub_cancel], hhMin, fun _ _ ↦ ?_⟩
  rw [mem_allowedGroundSpeeds_iff_sub, Pi.zero_apply, sub_zero]
  exact unitCircle_subset_allowedAirspeeds_unitGlidePolar _ hu

private lemma uniformWindGauge_const_one (r : Plane) : uniformWindGauge (fun _ ↦ 1) r = ‖r‖ := by
  by_cases hr : r = 0; · simp [hr]
  rw [uniformWindGauge_of_ne_zero _ hr, div_one]

/-- Exact obstacle-free GRRP value function on flat terrain $h_{\min} \equiv h_a$ for
`unitGlidePolar` under zero wind. -/
theorem minAltitudeLoss_flatTerrain_unitGlidePolar (h_a : ℝ) (x₀ y : Plane) {z₀ : ℝ}
    (hz₀ : h_a + ‖y - x₀‖ ≤ z₀) :
    y ∈ glidingReachableRegion unitGlidePolar 1 2 0 (fun _ ↦ h_a) x₀ z₀ ∧
      minAltitudeLoss unitGlidePolar 1 2 0 (fun _ ↦ h_a) x₀ z₀ y = ‖y - x₀‖ ∧
      minAltitudeLoss unitGlidePolar 1 2 0 (fun _ ↦ h_a) x₀ z₀ y =
        uniformWindGRRP (fun _ ↦ 1) x₀ y := by
  have hseg := admissibleHeightTraj_segment (hMin := fun _ ↦ h_a) x₀ y z₀
    fun h hh ↦ by linarith [hh.2]
  have heq : minAltitudeLoss unitGlidePolar 1 2 0 (fun _ ↦ h_a) x₀ z₀ y = ‖y - x₀‖ := by
    rw [minAltitudeLoss_def]
    exact le_antisymm (csInf_le (bddBelow_altitudeLoss_set _ _ _ _ _ _ _ _) ⟨_, _, hseg⟩)
      (le_csInf ⟨‖y - x₀‖, _, _, hseg⟩ fun _ ⟨_, _, hadm⟩ ↦ admissibleHeightTraj_dist_le hadm)
  exact ⟨mem_glidingReachableRegion_iff.mpr ⟨‖y - x₀‖, _, _, hseg⟩, heq,
    by rw [heq, uniformWindGRRP_def, uniformWindGauge_const_one]⟩

/-- Exact obstacle-free MRAP cone value function on flat terrain $h_{\min} \equiv h_a$ for
`unitGlidePolar` under zero wind. -/
theorem minReturnAltitude_flatTerrain_unitGlidePolar (h_a : ℝ) (x_a y : Plane) :
    x_a ∈ glidingReachableRegion unitGlidePolar 1 2 0 (fun _ ↦ h_a) y (h_a + ‖y - x_a‖) ∧
      minReturnAltitude unitGlidePolar 1 2 0 (fun _ ↦ h_a) x_a y = h_a + ‖y - x_a‖ ∧
      minReturnAltitude unitGlidePolar 1 2 0 (fun _ ↦ h_a) x_a y =
        uniformWindMRAP (fun _ ↦ 1) x_a h_a y := by
  have hreach := (minAltitudeLoss_flatTerrain_unitGlidePolar h_a y x_a (by rw [norm_sub_rev])).1
  have heq : minReturnAltitude unitGlidePolar 1 2 0 (fun _ ↦ h_a) x_a y = h_a + ‖y - x_a‖ := by
    rw [minReturnAltitude_def]
    refine le_antisymm (csInf_le (bddBelow_mrap_set _ _ _ _ _ _ _) hreach)
      (le_csInf ⟨h_a + ‖y - x_a‖, hreach⟩ fun z₀ hz₀ ↦ ?_)
    rcases mem_glidingReachableRegion_iff.mp hz₀ with ⟨h_f, x, a, hadm⟩
    have hdist : ‖y - x_a‖ ≤ h_f := by rw [norm_sub_rev]; exact admissibleHeightTraj_dist_le hadm
    rw [admissibleHeightTraj_def] at hadm; linarith [hadm.2.2.2.2.2.1 h_f ⟨hadm.1, le_rfl⟩]
  exact ⟨hreach, heq, by rw [heq, uniformWindMRAP_def, uniformWindGauge_const_one, norm_sub_rev]⟩

private lemma gradient_const_add_norm_ray (c₀ : ℝ) (c : Plane) {r : ℝ} (hr : 0 < r) {v : Plane}
    (hv : v ∈ unitCircle) : gradient (fun z : Plane ↦ c₀ + ‖z - c‖) (c + r • v) = v := by
  have hnorm : ‖(c + r • v) - c‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      (mem_unitCircle_iff v).mp hv, mul_one]
  have hp : c + r • v ≠ c := fun h ↦ hr.ne' (by simpa [h] using hnorm.symm)
  have hd := differentiableAt_uniformWindGRRP (g := fun _ ↦ 1) hp (differentiableAt_const 1)
    one_ne_zero
  have hgr := gradient_uniformWindGRRP (g := fun _ ↦ 1) hp (differentiableAt_const 1) one_ne_zero
  dsimp only at hgr
  rw [(hasGradientAt_const (x := ‖(c + r • v) - c‖⁻¹ • ((c + r • v) - c))
    (c := (1 : ℝ))).gradient] at hgr
  simp only [inv_one, one_smul, one_pow, inner_zero_left, zero_smul, sub_self, smul_zero,
    sub_zero] at hgr
  have hfun : uniformWindGRRP (fun _ ↦ 1) c = fun z : Plane ↦ ‖z - c‖ :=
    funext fun z ↦ by rw [uniformWindGRRP_def, uniformWindGauge_const_one]
  rw [hfun] at hd hgr
  have hg : HasGradientAt (fun z : Plane ↦ c₀ + ‖z - c‖)
      (‖(c + r • v) - c‖⁻¹ • ((c + r • v) - c)) (c + r • v) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((hasFDerivAt_const (𝕜 := ℝ) c₀ _).fun_add (hgr ▸ hd.hasGradientAt).hasFDerivAt
      ).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  rw [hg.gradient, hnorm, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

/-- Obstacle-free trajectory coincidence for $\bm y \ne \bm x_a$ on flat terrain $h_{\min} \equiv
h_a$: $\gamma_G$ integrates $-\hat{\bm a}_G$ from $\bm x_a$ to $\bm y$, $\gamma_M$ integrates
$-\hat{\bm a}_M$ from $\bm y$ to $\bm x_a$, and both trace $\mathrm{segment}\,\mathbb{R}\,\bm x_a\,
\bm y$. -/
theorem obstacleFree_trajectories_coincide (h_a : ℝ) {x_a y : Plane} (hne : y ≠ x_a) :
    let rHat := ‖y - x_a‖⁻¹ • (y - x_a)
    let γ_G : ℝ → Plane := fun u ↦ x_a + u • rHat
    let γ_M : ℝ → Plane := fun u ↦ y - u • rHat
    let V := minReturnAltitude unitGlidePolar 1 2 0 (fun _ ↦ h_a) x_a
    let U := uniformWindGRRP (fun _ ↦ 1) y
    γ_G 0 = x_a ∧ γ_G ‖y - x_a‖ = y ∧ (∀ u ∈ Ico 0 ‖y - x_a‖, HasDerivAt γ_G rHat u ∧
      IsGRRPOptimalDir (dirGlideRatio unitGlidePolar 1 2 0) (V y) U (γ_G u) (-rHat)) ∧
    γ_M 0 = y ∧ γ_M ‖y - x_a‖ = x_a ∧ (∀ u ∈ Ico 0 ‖y - x_a‖, HasDerivAt γ_M (-rHat) u ∧
      IsMRAPOptimalDir (dirGlideRatio unitGlidePolar 1 2 0) (fun _ ↦ h_a) V (γ_M u) rHat) ∧
    (∀ p ∈ segment ℝ x_a y, minAltitudeLoss unitGlidePolar 1 2 0 (fun _ ↦ h_a) y (V y) p = U p) ∧
    γ_G '' Icc 0 ‖y - x_a‖ = segment ℝ x_a y ∧ γ_M '' Icc 0 ‖y - x_a‖ = segment ℝ x_a y ∧
    γ_G '' Icc 0 ‖y - x_a‖ = γ_M '' Icc 0 ‖y - x_a‖ := by
  intro rHat γ_G γ_M V U
  have hdist_pos : 0 < ‖y - x_a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hrHat : rHat ∈ unitCircle := norm_inv_smul_mem_unitCircle' (sub_ne_zero.mpr hne)
  have hLrHat : ‖y - x_a‖ • rHat = y - x_a := smul_inv_smul₀ hdist_pos.ne' (y - x_a)
  have hV_eq : V = fun p : Plane ↦ h_a + ‖p - x_a‖ :=
    funext fun p ↦ (minReturnAltitude_flatTerrain_unitGlidePolar h_a x_a p).2.1
  have hU_eq : U = fun p : Plane ↦ 0 + ‖p - y‖ :=
    funext fun p ↦ by dsimp [U]; rw [uniformWindGRRP_def, uniformWindGauge_const_one, zero_add]
  have hγG_ode : ∀ u ∈ Ico 0 ‖y - x_a‖, HasDerivAt γ_G rHat u ∧
      IsGRRPOptimalDir (dirGlideRatio unitGlidePolar 1 2 0) (V y) U (γ_G u) (-rHat) := fun u hu ↦ by
    have hray : γ_G u = y + (‖y - x_a‖ - u) • (-rHat) := by
      dsimp [γ_G]; rw [smul_neg, sub_smul, hLrHat]; abel
    exact ⟨by simpa [γ_G] using ((hasDerivAt_id u).smul_const rHat).const_add x_a,
      isGRRPOptimalDir_unit (fun _ hw ↦ dirGlideRatio_unitGlidePolar _ _ hw)
        (neg_mem_unitCircle hrHat) (by
          rw [hU_eq, hray]
          exact gradient_const_add_norm_ray 0 y (sub_pos.mpr hu.2) (neg_mem_unitCircle hrHat))⟩
  have hγM_ode : ∀ u ∈ Ico 0 ‖y - x_a‖, HasDerivAt γ_M (-rHat) u ∧
      IsMRAPOptimalDir (dirGlideRatio unitGlidePolar 1 2 0) (fun _ ↦ h_a) V (γ_M u) rHat :=
    fun u hu ↦ by
    have hray : γ_M u = x_a + (‖y - x_a‖ - u) • rHat := by
      dsimp [γ_M]; rw [sub_smul, hLrHat]; abel
    have hV_gt : h_a < V (γ_M u) := by
      rw [congr_fun hV_eq (γ_M u), hray, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hu.2), (mem_unitCircle_iff rHat).mp hrHat, mul_one]; linarith [hu.2]
    exact ⟨by simpa [γ_M] using (hasDerivAt_const u y).fun_sub ((hasDerivAt_id u).smul_const rHat),
      isMRAPOptimalDir_unit_of_lt (fun _ hw ↦ dirGlideRatio_unitGlidePolar _ _ hw) hV_gt hrHat
        (by rw [hV_eq, hray]; exact gradient_const_add_norm_ray h_a x_a (sub_pos.mpr hu.2) hrHat)⟩
  have hseg_val : ∀ p ∈ segment ℝ x_a y,
      minAltitudeLoss unitGlidePolar 1 2 0 (fun _ ↦ h_a) y (V y) p = U p := by
    rintro p ⟨a, b, ha, _, hab, rfl⟩
    have hp_dist : ‖(a • x_a + b • y) - y‖ ≤ ‖y - x_a‖ := by
      rw [show (a • x_a + b • y) - y = a • (x_a - y) by
        calc (a • x_a + b • y) - y = a • x_a + b • y - (a + b) • y := by rw [hab, one_smul]
          _ = a • (x_a - y) := by rw [add_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev]
      exact mul_le_of_le_one_left hdist_pos.le (by linarith)
    rw [congr_fun hV_eq y, congr_fun hU_eq (a • x_a + b • y), zero_add]
    exact (minAltitudeLoss_flatTerrain_unitGlidePolar h_a y (a • x_a + b • y) (by linarith)).2.1
  have himg_G : γ_G '' Icc 0 ‖y - x_a‖ = segment ℝ x_a y := by
    rw [segment_eq_image']; ext p; simp only [mem_image, mem_Icc]; constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨u / ‖y - x_a‖, ⟨div_nonneg hu0 hdist_pos.le, (div_le_one hdist_pos).mpr hu1⟩, ?_⟩
      dsimp [γ_G, rHat]; rw [div_eq_mul_inv, smul_smul, add_comm]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨t * ‖y - x_a‖, ⟨mul_nonneg ht0 hdist_pos.le, mul_le_of_le_one_left hdist_pos.le ht1⟩,
        ?_⟩
      dsimp [γ_G, rHat]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hdist_pos.ne', mul_one, add_comm]
  have himg_eq : γ_M '' Icc 0 ‖y - x_a‖ = γ_G '' Icc 0 ‖y - x_a‖ := by
    ext p; simp only [mem_image, mem_Icc]
    have hrel (u : ℝ) : γ_M u = γ_G (‖y - x_a‖ - u) := by
      dsimp [γ_M, γ_G]; rw [sub_smul, hLrHat]; abel
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hp⟩ ↦
        ⟨‖y - x_a‖ - u, ⟨by linarith, by linarith⟩, hp ▸ (hrel u).symm⟩,
      fun ⟨u, ⟨hu0, hu1⟩, hp⟩ ↦
        ⟨‖y - x_a‖ - u, ⟨by linarith, by linarith⟩, by rw [hrel, sub_sub_cancel, hp]⟩⟩
  exact ⟨by simp [γ_G], by dsimp [γ_G]; rw [hLrHat, add_sub_cancel], hγG_ode, by simp [γ_M],
    by dsimp [γ_M]; rw [hLrHat, sub_sub_cancel], hγM_ode, hseg_val, himg_G, himg_eq.trans himg_G,
    himg_eq.symm⟩

/-! ### 3. Staircase Terrain: Counterexample, Exact Strip Formula, and Trajectory Divergence -/

/-- Piecewise-constant three-step staircase terrain jumping to $100$ at $y_1 = 33$ and $200$ at
$y_1 = 66$. -/
noncomputable def staircaseTerrain (y : Plane) : ℝ :=
  if y 0 ≤ 33 then 0 else if y 0 ≤ 66 then 100 else 200
/-- Function-level unfolding identity for `staircaseTerrain`. -/
theorem staircaseTerrain_def : staircaseTerrain = fun y : Plane ↦
    if y 0 ≤ 33 then 0 else if y 0 ≤ 66 then 100 else 200 := by rfl
/-- Pointwise evaluation formula for `staircaseTerrain`. -/
@[simp] theorem staircaseTerrain_apply (y : Plane) :
    staircaseTerrain y = if y 0 ≤ 33 then 0 else if y 0 ≤ 66 then 100 else 200 := by rfl

/-- Candidate piecewise minimal return altitude function on `staircaseTerrain`. -/
noncomputable def staircasePrintedV (y : Plane) : ℝ :=
  if y 0 ≤ 33 then ‖y‖ else if y 0 ≤ 66 then 100 + (y 0 - 33) else 200 + (y 0 - 66)
/-- Function-level unfolding identity for `staircasePrintedV`. -/
theorem staircasePrintedV_def : staircasePrintedV = fun y : Plane ↦
    if y 0 ≤ 33 then ‖y‖ else if y 0 ≤ 66 then 100 + (y 0 - 33) else 200 + (y 0 - 66) := by rfl
/-- Pointwise evaluation formula for `staircasePrintedV`. -/
@[simp] theorem staircasePrintedV_apply (y : Plane) : staircasePrintedV y =
    if y 0 ≤ 33 then ‖y‖ else if y 0 ≤ 66 then 100 + (y 0 - 33) else 200 + (y 0 - 66) := by rfl

private lemma staircaseTerrain_le_200 (p : Plane) : staircaseTerrain p ≤ 200 := by
  rw [staircaseTerrain_apply]; split_ifs <;> norm_num
private lemma coord_sub_le_norm (p q : Plane) (i : Fin 2) : |p i - q i| ≤ ‖p - q‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (p - q)), eq_vec2 (p - q), norm_sq_vec2]
  fin_cases i <;> simp only [PiLp.sub_apply]
  · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Far-transverse counterexample outside $|y_2| \le \sqrt{8911}$: at $\bm y = (34, 100)$,
`staircasePrintedV y = 101`, whereas `minReturnAltitude` exceeds $105$. -/
theorem staircasePrintedV_counterexample :
    let y : Plane := vec2 34 100
    (33 < y 0 ∧ y 0 ≤ 66) ∧ staircasePrintedV y = 101 ∧
      (∀ z₀, 0 ∈ glidingReachableRegion unitGlidePolar 1 2 0 staircaseTerrain y z₀ → √11156 ≤ z₀) ∧
      {z₀ : ℝ | 0 ∈ glidingReachableRegion unitGlidePolar 1 2 0 staircaseTerrain y z₀}.Nonempty ∧
      105 < minReturnAltitude unitGlidePolar 1 2 0 staircaseTerrain 0 y ∧
      minReturnAltitude unitGlidePolar 1 2 0 staircaseTerrain 0 y ≠ staircasePrintedV y := by
  intro y
  have hprint : staircasePrintedV y = 101 := by rw [staircasePrintedV_apply]; simp [y]; norm_num
  have hy_norm : ‖y‖ = √11156 := by rw [show y = vec2 34 100 from rfl, norm_vec2]; norm_num
  have hlower : ∀ z₀, 0 ∈ glidingReachableRegion unitGlidePolar 1 2 0 staircaseTerrain y z₀ →
      √11156 ≤ z₀ := fun z₀ hz₀ ↦ by
    rcases mem_glidingReachableRegion_iff.mp hz₀ with ⟨h_f, x, a, hadm⟩
    have hdist : √11156 ≤ h_f := by
      have h1 := admissibleHeightTraj_dist_le hadm; rwa [zero_sub, norm_neg, hy_norm] at h1
    rw [admissibleHeightTraj_def] at hadm; rcases hadm with ⟨hh_f, _, _, _, hxf, hhMin, _⟩
    have h0 := hhMin h_f ⟨hh_f, le_rfl⟩; rw [hxf, staircaseTerrain_apply] at h0; simp at h0
    linarith
  have hne : {z₀ : ℝ |
      0 ∈ glidingReachableRegion unitGlidePolar 1 2 0 staircaseTerrain y z₀}.Nonempty :=
    ⟨200 + ‖0 - y‖, mem_glidingReachableRegion_iff.mpr ⟨‖0 - y‖, _, _,
      admissibleHeightTraj_segment y 0 (200 + ‖0 - y‖) fun h hh ↦ by
        linarith [staircaseTerrain_le_200 (y + h • unitStepDir y 0), hh.2]⟩⟩
  have hgt : 105 < minReturnAltitude unitGlidePolar 1 2 0 staircaseTerrain 0 y :=
    (lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [Real.sq_sqrt (by positivity)]; norm_num) : (105 : ℝ) < √11156).trans_le
      (by rw [minReturnAltitude_def]; exact le_csInf hne fun z₀ hz₀ ↦ hlower z₀ hz₀)
  exact ⟨by simp [y]; norm_num, hprint, hlower, hne, hgt, by linarith⟩

/-- Transverse-coordinate inclusion: $|y_2| \le 50$ implies $|y_2| \le \sqrt{8911}$. -/
theorem abs_le_sqrt_8911_of_abs_le_50 {t : ℝ} (ht : |t| ≤ 50) : |t| ≤ √8911 :=
  ht.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [Real.sq_sqrt (by positivity)]; norm_num))

private lemma staircase_step_lower_bound {c H_c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ p : Plane, c < p 0 → p 0 < c + 33 → staircaseTerrain p = H_c) {y : Plane}
    (hy : c < y 0) {z₀ h_f : ℝ} {x a : ℝ → Plane}
    (hadm : AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y z₀ 0 h_f x a) :
    H_c + (y 0 - c) ≤ z₀ := by
  by_contra! hlt
  have h := hadm; rw [admissibleHeightTraj_def] at h
  rcases h with ⟨hh_f, _, _, hx_eq, hxf, hhMin, _⟩
  have hx0 : x 0 = y := by simpa using hx_eq 0 ⟨le_rfl, hh_f⟩
  let δ := min (min ((y 0 - c) / 2) 16) ((H_c + (y 0 - c) - z₀) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hδ1 : δ ≤ (y 0 - c) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (H_c + (y 0 - c) - z₀) / 2 := min_le_right _ _
  have hf_cont : ContinuousOn (fun u ↦ (x u) 0) (Icc 0 h_f) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn
      (continuousOn_admissibleHeightTraj_unitGlidePolar hadm)
  obtain ⟨h_δ, hh_δ, hx_δ⟩ := intermediate_value_Icc' hh_f hf_cont
    (by rw [hxf, hx0]; simp only [PiLp.zero_apply, mem_Icc]; exact ⟨by linarith, by linarith⟩ :
      c + δ ∈ Icc ((x h_f) 0) ((x 0) 0))
  dsimp only at hx_δ
  have hobs := hhMin h_δ hh_δ; rw [hstep (x h_δ) (by linarith) (by linarith)] at hobs
  have hlip : y 0 - (c + δ) ≤ h_δ :=
    calc y 0 - (c + δ) = y 0 - (x h_δ) 0 := by rw [hx_δ]
      _ ≤ |(x h_δ) 0 - y 0| := (le_abs_self _).trans_eq (abs_sub_comm _ _)
      _ ≤ ‖x h_δ - x 0‖ := by rw [hx0]; exact coord_sub_le_norm (x h_δ) y 0
      _ ≤ h_δ := by simpa using admissibleHeightTraj_norm_sub_le hadm ⟨le_rfl, hh_f⟩ hh_δ hh_δ.1
  linarith

private noncomputable def westOriginTraj (c : ℝ) (y : Plane) (h : ℝ) : Plane :=
  if h ≤ y 0 - c then vec2 (y 0 - h) (y 1)
  else vec2 c (y 1) - (h - (y 0 - c)) • (‖vec2 c (y 1)‖⁻¹ • vec2 c (y 1))

private lemma admissible_westOriginTraj {c z₀ : ℝ} {y : Plane} (hc : 0 < c) (hyc : c < y 0)
    {x : ℝ → Plane} (hx : ∀ h ∈ Icc 0 ((y 0 - c) + ‖vec2 c (y 1)‖), x h = westOriginTraj c y h)
    (hhMin : ∀ h ∈ Icc 0 ((y 0 - c) + ‖vec2 c (y 1)‖), staircaseTerrain (westOriginTraj c y h) ≤
      z₀ - h) :
    ∃ a, AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y z₀ 0
      ((y 0 - c) + ‖vec2 c (y 1)‖) x a := by
  let p₁ := vec2 c (y 1); let L₁ := y 0 - c; let L₂ := ‖p₁‖
  let u₁ := vec2 (-1) 0; let u₂ := -(L₂⁻¹ • p₁)
  have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ hc.ne' (by simpa [p₁] using congr_arg (fun v : Plane ↦ v 0) h0)
  have hL₂_pos : 0 < L₂ := norm_pos_iff.mpr hp₁_ne
  have ha_unit (h : ℝ) : (if h ≤ L₁ then u₁ else u₂) ∈ unitCircle := by
    split_ifs
    · simp [u₁, mem_unitCircle_iff, norm_vec2]
    · exact neg_mem_unitCircle (norm_inv_smul_mem_unitCircle' hp₁_ne)
  let a : ℝ → Plane := fun h ↦ if h ≤ L₁ then u₁ else u₂
  have ha_meas : Measurable a := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hvel (h : ℝ) : altitudeLossVel unitGlidePolar 0 (x h) (z₀ - h) (a h) = a h :=
    altitudeLossVel_unitGlidePolar_unitCircle _ _ (ha_unit h)
  have ha_int (b d : ℝ) (hbd : b ≤ d) : IntervalIntegrable a volume b d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hbd).mpr
      (Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const 1) ha_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by rw [(mem_unitCircle_iff _).mp (ha_unit u)]))
  have hint1 (h : ℝ) (hh : h ∈ Icc 0 L₁) : ∫ u in (0 : ℝ)..h, a u = h • u₁ := by
    have hc1 : ∫ u in (0 : ℝ)..h, a u = ∫ _ in (0 : ℝ)..h, u₁ :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hh.1] at hu
        exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hu.2.trans hh.2)))
    rw [hc1, intervalIntegral.integral_const, sub_zero]
  refine ⟨a, ?_⟩; rw [admissibleHeightTraj_def]; simp_rw [hvel]
  have hL_nonneg : 0 ≤ L₁ + L₂ := by dsimp [L₁]; linarith [hL₂_pos]
  refine ⟨hL_nonneg, ha_meas, ha_int 0 (L₁ + L₂) hL_nonneg, fun h hh ↦ ?_, ?_,
    fun h hh ↦ by rw [hx h hh]; exact hhMin h hh, fun h _ ↦ ?_⟩
  · rw [hx h hh]; dsimp [westOriginTraj]; split_ifs with hh1
    · rw [hint1 h ⟨hh.1, hh1⟩]; conv_rhs => rw [eq_vec2 y]
      ext i; fin_cases i <;> simp [u₁, sub_eq_add_neg]
    · push Not at hh1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ha_int 0 L₁ (sub_nonneg.mpr hyc.le)) (ha_int L₁ h hh1.le),
        hint1 L₁ ⟨sub_nonneg.mpr hyc.le, le_rfl⟩]
      have hc2 : ∫ u in L₁..h, a u = ∫ _ in L₁..h, u₂ :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hh1.le] at hu
          exact ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le.mpr hu.1 hle))
      have hyL : y + L₁ • u₁ = p₁ := by
        conv_lhs => rw [eq_vec2 y]
        ext i; fin_cases i <;> simp [p₁, L₁, u₁]
      rw [hc2, intervalIntegral.integral_const, ← add_assoc, hyL]
      dsimp [p₁, L₁, L₂, u₂]; rw [smul_neg, sub_eq_add_neg]
  · rw [hx (L₁ + L₂) ⟨hL_nonneg, le_rfl⟩]; dsimp [westOriginTraj, L₁, L₂, p₁]
    rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (by dsimp [L₂, p₁] at hL₂_pos; linarith),
      add_sub_cancel_left, smul_inv_smul₀ hL₂_pos.ne', sub_self]
  · rw [mem_allowedGroundSpeeds_iff_sub, Pi.zero_apply, sub_zero]
    exact unitCircle_subset_allowedAirspeeds_unitGlidePolar _ (ha_unit h)

/-- MRAP return trajectory $\gamma_M$ on the staircase terrain: moves straight west to $(33, y_2)$
before turning radially toward $\bm 0$. -/
noncomputable def staircaseGammaM (y : Plane) (u : ℝ) : Plane :=
  if u ≤ y 0 - 33 then vec2 (y 0 - u) (y 1)
  else vec2 33 (y 1) - (u - (y 0 - 33)) • (‖vec2 33 (y 1)‖⁻¹ • vec2 33 (y 1))
/-- Function-level unfolding identity for `staircaseGammaM`. -/
theorem staircaseGammaM_def : staircaseGammaM = fun (y : Plane) (u : ℝ) ↦
    if u ≤ y 0 - 33 then vec2 (y 0 - u) (y 1)
    else vec2 33 (y 1) - (u - (y 0 - 33)) • (‖vec2 33 (y 1)‖⁻¹ • vec2 33 (y 1)) := by rfl
/-- Pointwise evaluation formula for `staircaseGammaM`. -/
@[simp] theorem staircaseGammaM_apply (y : Plane) (u : ℝ) : staircaseGammaM y u =
    if u ≤ y 0 - 33 then vec2 (y 0 - u) (y 1)
    else vec2 33 (y 1) - (u - (y 0 - 33)) • (‖vec2 33 (y 1)‖⁻¹ • vec2 33 (y 1)) := by rfl

/-- Backward-integrated GRRP optimal curve $\gamma_G$ on the staircase terrain: moves radially from
$\bm 0$ to $(66, y_2)$ and then east to $\bm y$. -/
noncomputable def staircaseGammaG (y : Plane) (u : ℝ) : Plane :=
  if u ≤ ‖vec2 66 (y 1)‖ then u • (‖vec2 66 (y 1)‖⁻¹ • vec2 66 (y 1))
  else vec2 (66 + (u - ‖vec2 66 (y 1)‖)) (y 1)
/-- Function-level unfolding identity for `staircaseGammaG`. -/
theorem staircaseGammaG_def : staircaseGammaG = fun (y : Plane) (u : ℝ) ↦
    if u ≤ ‖vec2 66 (y 1)‖ then u • (‖vec2 66 (y 1)‖⁻¹ • vec2 66 (y 1))
    else vec2 (66 + (u - ‖vec2 66 (y 1)‖)) (y 1) := by rfl
/-- Pointwise evaluation formula for `staircaseGammaG`. -/
@[simp] theorem staircaseGammaG_apply (y : Plane) (u : ℝ) : staircaseGammaG y u =
    if u ≤ ‖vec2 66 (y 1)‖ then u • (‖vec2 66 (y 1)‖⁻¹ • vec2 66 (y 1))
    else vec2 (66 + (u - ‖vec2 66 (y 1)‖)) (y 1) := by rfl

private lemma sq_coord1_le_8911 {y : Plane} (hy : |y 1| ≤ √8911) : (y 1) ^ 2 ≤ 8911 := by
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq (Real.sq_sqrt (by norm_num))

private lemma staircaseGammaM_admissible_gt_33 {y : Plane} (hy33 : 33 < y 0) (hy1 : |y 1| ≤ √8911) :
    ∃ a_M, AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0
      ((y 0 - 33) + ‖vec2 33 (y 1)‖) (staircaseGammaM y) a_M := by
  have hp₁_le : ‖vec2 33 (y 1)‖ ≤ 100 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [norm_sq_vec2]; linarith [sq_coord1_le_8911 hy1])
  refine admissible_westOriginTraj (by norm_num) hy33 (fun h _ ↦ staircaseGammaM_apply y h)
    fun h hh ↦ ?_
  have hVp : 100 + (y 0 - 33) ≤ staircasePrintedV y ∧
      (66 < y 0 → staircasePrintedV y = 200 + (y 0 - 66)) := by
    rw [staircasePrintedV_apply]; simp only [not_le.mpr hy33, ↓reduceIte]
    exact ⟨by split_ifs <;> linarith, fun h66 ↦ by simp [not_le.mpr h66]⟩
  dsimp [westOriginTraj]; split_ifs with hh1
  · rw [staircaseTerrain_apply]; simp only [vec2_apply_zero]; split_ifs with hc1 hc2
    · linarith [hVp.1]
    · linarith [hVp.1]
    · rw [hVp.2 (by linarith [hh.1, not_le.mp hc2])]; linarith
  · push Not at hh1
    have hx0 : (vec2 33 (y 1) - (h - (y 0 - 33)) • (‖vec2 33 (y 1)‖⁻¹ • vec2 33 (y 1))) 0 ≤ 33 := by
      simp only [vec2_smul, vec2_sub, vec2_apply_zero]
      linarith [mul_nonneg (sub_nonneg.mpr hh1.le)
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg (vec2 33 (y 1)))) (by norm_num : (0 : ℝ) ≤ 33))]
    rw [staircaseTerrain_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hx0)]
    linarith [hVp.1, hh.2]

private lemma staircaseGammaG_reversed_admissible {y : Plane} (hy0 : 66 < y 0)
    (hy1 : |y 1| ≤ √8911) :
    let x_G : ℝ → Plane := fun h ↦ staircaseGammaG y ((‖vec2 66 (y 1)‖ + (y 0 - 66)) - h)
    ∃ a_G, AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0
      ((y 0 - 66) + ‖vec2 66 (y 1)‖) x_G a_G := by
  intro x_G; let p₁ := vec2 66 (y 1)
  have hp₁_pos : 0 < ‖p₁‖ := norm_pos_iff.mpr fun h0 ↦
    (by norm_num : (66 : ℝ) ≠ 0) (by simpa [p₁] using congr_arg (fun v : Plane ↦ v 0) h0)
  have hp₁_le : ‖p₁‖ ≤ 200 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [norm_sq_vec2]; linarith [sq_coord1_le_8911 hy1])
  refine admissible_westOriginTraj (by norm_num) hy0 (fun h _ ↦ ?_) (fun h hh ↦ ?_)
  · dsimp [x_G, westOriginTraj]; rw [staircaseGammaG_apply]; by_cases hh1 : h ≤ y 0 - 66
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hh1)]; rcases hh1.eq_or_lt with rfl | hlt
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (by linarith)), add_sub_cancel_right,
          smul_inv_smul₀ hp₁_pos.ne']; dsimp [p₁]; congr 1; ring
      · rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (by linarith)]; congr 1; ring
    · rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hh1 hle),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (by linarith [not_le.mp hh1])),
        show (‖p₁‖ + (y 0 - 66)) - h = ‖p₁‖ - (h - (y 0 - 66)) by dsimp [p₁]; ring, sub_smul,
        smul_inv_smul₀ hp₁_pos.ne']
  · have hVp : staircasePrintedV y = 200 + (y 0 - 66) := by
      rw [staircasePrintedV_apply]; simp [show ¬ y 0 ≤ 33 by linarith, not_le.mpr hy0]
    rw [hVp]; dsimp [westOriginTraj]; split_ifs with hh1
    · linarith [staircaseTerrain_le_200 (vec2 (y 0 - h) (y 1))]
    · push Not at hh1; let s := h - (y 0 - 66)
      change staircaseTerrain (p₁ - s • (‖p₁‖⁻¹ • p₁)) ≤ 200 + (y 0 - 66) - h
      have hx0_eq : (p₁ - s • (‖p₁‖⁻¹ • p₁)) 0 = 66 - s * (‖p₁‖⁻¹ * 66) := by simp [p₁, s]
      have hx0_le66 : (p₁ - s • (‖p₁‖⁻¹ • p₁)) 0 ≤ 66 := by
        rw [hx0_eq]; linarith [mul_nonneg (sub_nonneg.mpr hh1.le)
          (mul_nonneg (inv_nonneg.mpr hp₁_pos.le) (by norm_num : (0 : ℝ) ≤ 66))]
      rw [staircaseTerrain_apply]; by_cases hx33 : (p₁ - s • (‖p₁‖⁻¹ • p₁)) 0 ≤ 33
      · simp only [hx33, ↓reduceIte]; linarith [hh.2]
      · simp only [hx33, hx0_le66, ↓reduceIte]; push Not at hx33; rw [hx0_eq] at hx33
        have hmul := mul_lt_mul_of_pos_left (show s * (‖p₁‖⁻¹ * 66) < 33 by linarith) hp₁_pos
        rw [← mul_assoc, mul_comm ‖p₁‖ s, mul_assoc, mul_inv_cancel_left₀ hp₁_pos.ne'] at hmul
        dsimp [s] at hmul; linarith

/-- Sharp closed-form minimal return altitude theorem on the staircase terrain for $|y_2| \le
\sqrt{8911}$. -/
theorem minReturnAltitude_staircase_eq_printed {y : Plane} (hy : |y 1| ≤ √8911) :
    0 ∈ glidingReachableRegion unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) ∧
      minReturnAltitude unitGlidePolar 1 2 0 staircaseTerrain 0 y = staircasePrintedV y := by
  have hreach : 0 ∈ glidingReachableRegion unitGlidePolar 1 2 0 staircaseTerrain y
      (staircasePrintedV y) := by
    by_cases hy33 : y 0 ≤ 33
    · have hVp : staircasePrintedV y = ‖0 - y‖ := by
        rw [staircasePrintedV_apply, zero_sub, norm_neg]; simp [hy33]
      rw [hVp, mem_glidingReachableRegion_iff]
      refine ⟨‖0 - y‖, _, _, admissibleHeightTraj_segment y 0 ‖0 - y‖ fun h hh ↦ ?_⟩
      have hx0_le : (y + h • unitStepDir y 0) 0 ≤ 33 := by
        dsimp [unitStepDir]; split_ifs with h0y
        · subst h0y; obtain rfl : h = 0 := le_antisymm (by simpa using hh.2) hh.1; simp
        · have hy_pos : 0 < ‖0 - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0y)
          let t := h * ‖0 - y‖⁻¹
          have ht0 : 0 ≤ t := mul_nonneg hh.1 (inv_nonneg.mpr hy_pos.le)
          have ht1 : t ≤ 1 := by
            dsimp [t]; rw [← div_eq_mul_inv]; exact (div_le_one hy_pos).mpr hh.2
          simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
          have hlin : y 0 + h * (‖0 - y‖⁻¹ * (0 - y 0)) = (1 - t) * y 0 := by dsimp [t]; ring
          nlinarith
      rw [staircaseTerrain_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hx0_le)]
      linarith [hh.2]
    · obtain ⟨a_M, hadm_M⟩ := staircaseGammaM_admissible_gt_33 (not_le.mp hy33) hy
      exact mem_glidingReachableRegion_iff.mpr ⟨_, _, a_M, hadm_M⟩
  refine ⟨hreach, le_antisymm (minReturnAltitude_le_of_mem_glidingReachableRegion hreach) ?_⟩
  rw [minReturnAltitude_def]; refine le_csInf ⟨staircasePrintedV y, hreach⟩ fun z₀ hz₀ ↦ ?_
  rcases mem_glidingReachableRegion_iff.mp hz₀ with ⟨h_f, x, a, hadm⟩
  rw [staircasePrintedV_apply]; split_ifs with hy33 hy66
  · have hdist : ‖y‖ ≤ h_f := by
      have h1 := admissibleHeightTraj_dist_le hadm; rwa [zero_sub, norm_neg] at h1
    rw [admissibleHeightTraj_def] at hadm
    have h0 := hadm.2.2.2.2.2.1 h_f ⟨hadm.1, le_rfl⟩
    rw [hadm.2.2.2.2.1, staircaseTerrain_apply] at h0; simp at h0; linarith
  · exact staircase_step_lower_bound (by norm_num)
      (fun p hp1 hp2 ↦ by
        rw [staircaseTerrain_apply]; simp [not_le.mpr hp1, show p 0 ≤ 66 by linarith])
      (not_le.mp hy33) hadm
  · exact staircase_step_lower_bound (by norm_num)
      (fun p hp1 _ ↦ by
        rw [staircaseTerrain_apply]; simp [show ¬ p 0 ≤ 33 by linarith, not_le.mpr hp1])
      (not_le.mp hy66) hadm

/-- On the open steps $y_1 > 33$ with $y_1 \ne 66$, `staircasePrintedV` has eastward gradient
$(1, 0)$, which satisfies `IsMRAPOptimalDir` under `unitGlidePolar` and zero wind. -/
theorem gradient_staircasePrintedV_of_gt_33 {y : Plane} (hy33 : 33 < y 0) (hy66 : y 0 ≠ 66) :
    DifferentiableAt ℝ staircasePrintedV y ∧ gradient staircasePrintedV y = vec2 1 0 ∧
      IsMRAPOptimalDir (dirGlideRatio unitGlidePolar 1 2 0) staircaseTerrain staircasePrintedV y
        (vec2 1 0) := by
  have hlin_grad (c : ℝ) : HasGradientAt (fun z : Plane ↦ ⟪vec2 1 0, z⟫ + c) (vec2 1 0) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((toDual ℝ Plane (vec2 1 0)).hasFDerivAt (x := y)).fun_add
      (hasFDerivAt_const (𝕜 := ℝ) c y)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hcoord (z : Plane) : ⟪vec2 1 0, z⟫ = z 0 := by
    conv_lhs => rw [eq_vec2 z]; rw [inner_vec2]; simp
  have hgrad_at : HasGradientAt staircasePrintedV (vec2 1 0) y := by
    rcases lt_or_gt_of_ne hy66 with hlt | hgt
    · have hopen : IsOpen {z : Plane | 33 < z 0 ∧ z 0 < 66} :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
      refine (hlin_grad 67).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy33, hlt⟩] with z ⟨hz1, hz2⟩
      rw [staircasePrintedV_apply, hcoord z,
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hz1 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hz2.le)]; ring
    · have hopen : IsOpen {z : Plane | 66 < z 0} :=
        isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      refine (hlin_grad 134).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with z hz
      rw [staircasePrintedV_apply, hcoord z, ite_eq_right_iff.mpr fun _ ↦ False.elim (by linarith),
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hz h)]; ring
  have hstrict : staircaseTerrain y < staircasePrintedV y := by
    rw [staircaseTerrain_apply, staircasePrintedV_apply]; rcases lt_or_gt_of_ne hy66 with hlt | hgt
    · simp [not_le.mpr hy33, hlt.le]; linarith
    · simp [show ¬ y 0 ≤ 33 by linarith, not_le.mpr hgt]; linarith
  exact ⟨hgrad_at.differentiableAt, hgrad_at.gradient,
    isMRAPOptimalDir_unit_of_lt (fun _ hu ↦ dirGlideRatio_unitGlidePolar _ _ hu) hstrict
      (by simp [mem_unitCircle_iff, norm_vec2]) hgrad_at.gradient⟩

/-- Optimal GRRP trajectory and minimal altitude loss on the staircase terrain for $y_1 > 66$ and
$|y_2| \le \sqrt{8911}$. -/
theorem staircaseGammaG_optimal_and_minAltitudeLoss {y : Plane} (hy0 : 66 < y 0)
    (hy1 : |y 1| ≤ √8911) :
    let L_G := (y 0 - 66) + ‖vec2 66 (y 1)‖
    let x_G : ℝ → Plane := fun h ↦ staircaseGammaG y ((‖vec2 66 (y 1)‖ + (y 0 - 66)) - h)
    (∃ a_G, AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0
      L_G x_G a_G) ∧ x_G (y 0 - 66) = vec2 66 (y 1) ∧ staircasePrintedV y - (y 0 - 66) = 200 ∧
      minAltitudeLoss unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0 = L_G := by
  intro L_G x_G
  have hVp : staircasePrintedV y = 200 + (y 0 - 66) := by
    rw [staircasePrintedV_apply]; simp [show ¬ y 0 ≤ 33 by linarith, not_le.mpr hy0]
  have hp66_pos : 0 < ‖vec2 66 (y 1)‖ := norm_pos_iff.mpr fun h0 ↦
    (by norm_num : (66 : ℝ) ≠ 0) (by simpa using congr_arg (fun v : Plane ↦ v 0) h0)
  have hxG_66 : x_G (y 0 - 66) = vec2 66 (y 1) := by
    dsimp [x_G]; rw [staircaseGammaG_apply, add_sub_cancel_right,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl), smul_inv_smul₀ hp66_pos.ne']
  have hlower_all : ∀ h_f x a,
      AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0 h_f x a →
        L_G ≤ h_f := fun h_f x a hadm ↦ by
    have h := hadm; rw [admissibleHeightTraj_def] at h
    rcases h with ⟨hh_f, _, _, hx_eq, hxf, hhMin, _⟩
    have hx0 : x 0 = y := by simpa using hx_eq 0 ⟨le_rfl, hh_f⟩
    let h₁ := y 0 - 66
    have hh₁_nonneg : 0 ≤ h₁ := by dsimp [h₁]; linarith
    have hh₁_le_hf : h₁ ≤ h_f := by
      have hdist := admissibleHeightTraj_dist_le hadm; rw [zero_sub, norm_neg] at hdist
      have hc0 := coord_sub_le_norm y 0 0; simp only [PiLp.zero_apply, sub_zero] at hc0
      dsimp [h₁]; linarith [le_abs_self (y 0)]
    have hh₁_mem : h₁ ∈ Icc 0 h_f := ⟨hh₁_nonneg, hh₁_le_hf⟩
    have hlip1 : ‖x h₁ - y‖ ≤ h₁ := by
      simpa [hx0] using admissibleHeightTraj_norm_sub_le hadm ⟨le_rfl, hh_f⟩ hh₁_mem hh₁_nonneg
    have hx1_ge_66 : 66 ≤ (x h₁) 0 := by
      have hc := ((le_abs_self (y 0 - (x h₁) 0)).trans_eq (abs_sub_comm _ _)).trans
        ((coord_sub_le_norm (x h₁) y 0).trans hlip1); dsimp [h₁] at hc; linarith
    have hx1_le_66 : (x h₁) 0 ≤ 66 := by
      by_contra! hgt; let δ := ((x h₁) 0 - 66) / 2
      have hf_cont : ContinuousOn (fun u ↦ (x u) 0) (Icc h₁ h_f) :=
        ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
          (continuousOn_admissibleHeightTraj_unitGlidePolar hadm)).mono
          (Icc_subset_Icc_left hh₁_nonneg)
      obtain ⟨h_δ, hh_δ, hx_δ⟩ := intermediate_value_Icc' hh₁_le_hf hf_cont
        (by rw [hxf]; simp only [PiLp.zero_apply, mem_Icc]
            exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩ :
          66 + δ ∈ Icc ((x h_f) 0) ((x h₁) 0))
      dsimp only at hx_δ
      have hh_δ_gt : h₁ < h_δ := lt_of_le_of_ne hh_δ.1 fun heq ↦ by
        rw [← heq] at hx_δ; dsimp [δ] at hx_δ; linarith
      have hobs := hhMin h_δ ⟨hh₁_nonneg.trans hh_δ.1, hh_δ.2⟩
      rw [hVp, staircaseTerrain_apply,
        ite_eq_right_iff.mpr fun _ ↦ False.elim (by dsimp [δ] at *; linarith),
        ite_eq_right_iff.mpr fun _ ↦ False.elim (by dsimp [δ] at *; linarith)] at hobs
      dsimp [h₁] at hobs hh_δ_gt; linarith
    have hx1_eq_66 : (x h₁) 0 = 66 := le_antisymm hx1_le_66 hx1_ge_66
    have hx1_vec : x h₁ = vec2 66 (y 1) := by
      have hsq : ‖x h₁ - y‖ ^ 2 ≤ h₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip1 2
      rw [eq_vec2 (x h₁ - y), norm_sq_vec2, PiLp.sub_apply, PiLp.sub_apply, hx1_eq_66] at hsq
      have hy1_eq : (x h₁) 1 = y 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by dsimp [h₁] at hsq; nlinarith) (sq_nonneg _)))
      rw [eq_vec2 (x h₁), hx1_eq_66, hy1_eq]
    have hlip2 := admissibleHeightTraj_norm_sub_le hadm hh₁_mem ⟨hh_f, le_rfl⟩ hh₁_le_hf
    rw [hxf, hx1_vec, zero_sub, norm_neg] at hlip2; dsimp [L_G, h₁] at hlip2 ⊢; linarith
  obtain ⟨a_G, hadm_G⟩ := staircaseGammaG_reversed_admissible hy0 hy1
  have hmin_eq : minAltitudeLoss unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0 =
      L_G := by
    rw [minAltitudeLoss_def]
    exact le_antisymm (csInf_le (bddBelow_altitudeLoss_set _ _ _ _ _ _ _ _) ⟨x_G, a_G, hadm_G⟩)
      (le_csInf ⟨L_G, x_G, a_G, hadm_G⟩ fun h_f ⟨x, a, hadm⟩ ↦ hlower_all h_f x a hadm)
  exact ⟨⟨a_G, hadm_G⟩, hxG_66, by rw [hVp]; ring, hmin_eq⟩

/-- Staircase comparison for $y_1 > 66$ and $0 < |y_2| \le \sqrt{8911}$: $\gamma_M$ is feasible
with strictly greater altitude loss than minimal loss, and $(33, y_2)$ separates the path images of
$\gamma_M$ and $\gamma_G$. -/
theorem staircase_trajectories_comparison {y : Plane} (hy0 : 66 < y 0) (hy1_pos : 0 < |y 1|)
    (hy1_le : |y 1| ≤ √8911) :
    let L_M := (y 0 - 33) + ‖vec2 33 (y 1)‖
    (∃ a_M, AdmissibleHeightTraj unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0
      L_M (staircaseGammaM y) a_M) ∧
    minAltitudeLoss unitGlidePolar 1 2 0 staircaseTerrain y (staircasePrintedV y) 0 < L_M ∧
    vec2 33 (y 1) ∈ staircaseGammaM y '' Icc 0 L_M ∧
    vec2 33 (y 1) ∉ staircaseGammaG y '' Icc 0 (‖vec2 66 (y 1)‖ + (y 0 - 66)) ∧
    staircaseGammaM y '' Icc 0 L_M ≠
      staircaseGammaG y '' Icc 0 (‖vec2 66 (y 1)‖ + (y 0 - 66)) := by
  intro L_M
  obtain ⟨_, _, _, hmin_G⟩ := staircaseGammaG_optimal_and_minAltitudeLoss hy0 hy1_le
  have hy1_sq : 0 < (y 1) ^ 2 := by rw [← sq_abs]; positivity
  have h33_gt : 33 < ‖vec2 33 (y 1)‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [norm_sq_vec2]; linarith)
  have h66 : ‖vec2 66 (y 1)‖ < 33 + ‖vec2 33 (y 1)‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by nlinarith [norm_sq_vec2 66 (y 1), norm_sq_vec2 33 (y 1)])
  have hmem_M : vec2 33 (y 1) ∈ staircaseGammaM y '' Icc 0 L_M :=
    ⟨y 0 - 33, ⟨by linarith, le_add_of_nonneg_right (norm_nonneg _)⟩, by
      rw [staircaseGammaM_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)]; congr 1; ring⟩
  have hnot_G : vec2 33 (y 1) ∉ staircaseGammaG y '' Icc 0 (‖vec2 66 (y 1)‖ + (y 0 - 66)) := by
    rintro ⟨u, _, heq⟩; rw [staircaseGammaG_apply] at heq; split_ifs at heq with hu
    · rw [smul_smul, vec2_smul, vec2_ext_iff] at heq; obtain ⟨h0, h1⟩ := heq
      rw [show u * ‖vec2 66 (y 1)‖⁻¹ = 1 / 2 by linarith] at h1
      rw [show y 1 = 0 by linarith, abs_zero] at hy1_pos; exact lt_irrefl 0 hy1_pos
    · obtain ⟨h0, _⟩ := vec2_ext_iff.mp heq; linarith
  exact ⟨staircaseGammaM_admissible_gt_33 (by linarith) hy1_le,
    by rw [hmin_G]; dsimp [L_M]; linarith, hmem_M, hnot_G, fun hset ↦ hnot_G (hset ▸ hmem_M)⟩

/-! ### 4. Intended-Domain Joint Non-Vacuity -/

/-- Joint intended-domain non-vacuity witness: smooth `unitGlidePolar`, speed bounds $(1, 2)$,
nonzero sub-airspeed uniform wind $\bm W \equiv (3/10, 2/5)$ with $\|\bm w_0\| = 1/2 < 1$, smooth
non-constant obstacle profile $h_{\min}(\bm p) = 2 / (1 + \|\bm p\|^2)$, $\bm x_0 = \bm 0$,
$\bm y = (9/10, 6/5) \ne \bm x_0$, and $z_0 = 20$ jointly satisfy all reachability, convexity, and
HJB hypotheses. -/
theorem joint_gliding_domain_nonvacuous :
    let w₀ : Plane := vec2 (3 / 10) (2 / 5)
    let W : Plane × ℝ → Plane := fun _ ↦ w₀
    let hMin : Plane → ℝ := fun p ↦ 2 / (1 + ‖p‖ ^ 2)
    let x₀ : Plane := 0
    let y : Plane := vec2 (9 / 10) (6 / 5)
    let z₀ : ℝ := 20
    let g := constAirspeedGlideRatio w₀ 1 (unitGlidePolar 1)
    ContDiff ℝ ∞ unitGlidePolar ∧ (∀ v ≥ 0, unitGlidePolar v < 0) ∧
      (allowedAirspeeds unitGlidePolar 1 2).Nonempty ∧
      ContDiff ℝ ∞ W ∧ W (0, 0) ≠ 0 ∧ ‖w₀‖ = 1 / 2 ∧ ‖w₀‖ < 1 ∧
      ContDiff ℝ ∞ hMin ∧ hMin x₀ ≠ hMin y ∧ y ≠ x₀ ∧ y ∈ Metric.ball x₀ 2 ∧
      y ∈ glidingReachableRegionTime unitGlidePolar 1 2 W hMin x₀ z₀ ∧
      y ∈ glidingReachableRegion unitGlidePolar 1 2 W hMin x₀ z₀ ∧
      ConvexOn ℝ univ (uniformWindGauge g) ∧
      IsGRRPHJBSolution (fun _ _ aHat ↦ g aHat) hMin x₀ z₀ (Metric.ball x₀ 2)
        (uniformWindGRRP g x₀) ∧
      IsMRAPHJBSolution (fun _ _ aHat ↦ g aHat) (fun _ ↦ hMin x₀) x₀ univ
        (uniformWindMRAP g x₀ (hMin x₀)) := by
  intro w₀ W hMin x₀ y z₀ g
  have hw₀_norm : ‖w₀‖ = 1 / 2 := by
    rw [show w₀ = vec2 (3 / 10) (2 / 5) from rfl, norm_vec2,
      show (3 / 10 : ℝ) ^ 2 + (2 / 5) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw₀_lt : ‖w₀‖ < 1 := by rw [hw₀_norm]; norm_num
  have hW_ne : W (0, 0) ≠ 0 := fun h0 ↦ by
    have := congr_arg norm h0; rw [norm_zero, show W (0, 0) = w₀ from rfl, hw₀_norm] at this
    norm_num at this
  have hnorm_sq : (fun p : Plane ↦ ‖p‖ ^ 2) = fun p ↦ ⟪p, p⟫ :=
    funext fun p ↦ (real_inner_self_eq_norm_sq p).symm
  have hhMin_smooth : ContDiff ℝ ∞ hMin := contDiff_const.div
    (contDiff_const.add (hnorm_sq ▸ contDiff_id.inner ℝ contDiff_id)) fun _ ↦ by positivity
  have hhMin_le_two (p : Plane) : hMin p ≤ 2 := by
    dsimp [hMin]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖p‖]
  have hy_norm : ‖y‖ = 3 / 2 := by
    rw [show y = vec2 (9 / 10) (6 / 5) from rfl, norm_vec2,
      show (9 / 10 : ℝ) ^ 2 + (6 / 5) ^ 2 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy_ne : y ≠ x₀ := fun h0 ↦ by
    rw [h0, show x₀ = 0 from rfl, norm_zero] at hy_norm; norm_num at hy_norm
  have hhMin_ne : hMin x₀ ≠ hMin y := by
    dsimp [hMin]; rw [show x₀ = 0 from rfl, norm_zero, hy_norm]; norm_num
  have hy_ball : y ∈ Metric.ball x₀ 2 := by
    rw [Metric.mem_ball, dist_eq_norm, show x₀ = 0 from rfl, sub_zero, hy_norm]; norm_num
  have hs1 : unitGlidePolar 1 = -1 := by rw [unitGlidePolar_apply]; norm_num
  have hreach_time : y ∈ glidingReachableRegionTime unitGlidePolar 1 2 W hMin x₀ z₀ := by
    let x_t : ℝ → Plane := fun t ↦ t • y; let z_t : ℝ → ℝ := fun t ↦ 20 - t
    have ha_unit : y - w₀ ∈ unitCircle := by
      rw [show y - w₀ = vec2 (3 / 5) (4 / 5) by dsimp [y, w₀]; rw [vec2_sub]; norm_num,
        mem_unitCircle_iff, norm_vec2]; norm_num
    have hode : IsGroundSpeedODETraj unitGlidePolar W (fun _ ↦ y) x_t z_t 1 := by
      rw [isGroundSpeedODETraj_iff]; refine ⟨zero_le_one, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
      · simpa [x_t, one_smul] using ((hasDerivAt_id t).smul_const y).hasDerivWithinAt
      · have hd : HasDerivAt z_t (-1) t := by
          simpa [z_t] using (hasDerivAt_const t (20 : ℝ)).fun_sub (hasDerivAt_id t)
        exact (show unitGlidePolar ‖y - W (x_t t, z_t t)‖ = -1 by
          dsimp [W]; rw [(mem_unitCircle_iff _).mp ha_unit, hs1]) ▸ hd.hasDerivWithinAt
    exact mem_glidingReachableRegionTime_iff.mpr ⟨1, x_t, z_t, fun _ ↦ y,
      hode.admissibleTimeTraj (hMin := hMin) (x₀ := x₀) (z₀ := z₀) (y := y)
        contDiff_unitGlidePolar.continuous continuous_const measurable_const (by simp [x_t, x₀])
        (by simp [z_t, z₀]) (by simp [x_t])
        (fun t ht ↦ (hhMin_le_two _).trans (by dsimp [z_t]; linarith [ht.2]))
        (fun _ _ ↦ by
          rw [mem_allowedGroundSpeeds_iff_sub]
          exact unitCircle_subset_allowedAirspeeds_unitGlidePolar _ ha_unit)⟩
  have hreach_h : y ∈ glidingReachableRegion unitGlidePolar 1 2 W hMin x₀ z₀ := by
    rwa [← glidingReachableRegionTime_eq_glidingReachableRegion contDiff_unitGlidePolar.continuous
      unitGlidePolar_neg continuous_const]
  have hConv : ConvexOn ℝ univ (uniformWindGauge g) :=
    convexOn_uniformWindGauge_constAirspeed w₀ 1 (unitGlidePolar 1) zero_lt_one
      (by rw [hs1]; norm_num) hw₀_lt
  have hg_ge : ∀ u ∈ unitCircle, 3 / 10 ≤ g u := fun u hu ↦ by
    dsimp [g]; rw [constAirspeedGlideRatio_def, hs1, abs_neg, abs_one, div_one, hw₀_norm]
    have habs : |⟪w₀, u⟫| ≤ 1 / 2 := (abs_real_inner_le_norm w₀ u).trans_eq
      (by rw [hw₀_norm, (mem_unitCircle_iff u).mp hu, mul_one])
    have hsqrt : 4 / 5 ≤ √(⟪w₀, u⟫ ^ 2 + 1 ^ 2 - (1 / 2) ^ 2) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (by rw [Real.sq_sqrt (by nlinarith [sq_nonneg ⟪w₀, u⟫])]; nlinarith [sq_nonneg ⟪w₀, u⟫])
    linarith [neg_abs_le ⟪w₀, u⟫]
  have hg_pos : ∀ u ∈ unitCircle, 0 < g u := fun u hu ↦ by linarith [hg_ge u hu]
  have hg_diff : Differentiable ℝ g := fun u ↦ by
    have hg_fun : g = fun z : Plane ↦ ⟪w₀, z⟫ + √(⟪w₀, z⟫ ^ 2 + 1 ^ 2 - ‖w₀‖ ^ 2) :=
      funext fun z ↦ by dsimp [g]; rw [constAirspeedGlideRatio_def, hs1, abs_neg, abs_one, div_one]
    rw [hg_fun]
    have hl : DifferentiableAt ℝ (fun z : Plane ↦ ⟪w₀, z⟫) u :=
      (toDual ℝ Plane w₀).differentiableAt (x := u)
    refine hl.fun_add ((((hl.fun_pow 2).fun_add (differentiableAt_const _)).fun_sub
      (differentiableAt_const _)).sqrt ?_)
    rw [hw₀_norm]
    exact (by nlinarith [sq_nonneg ⟪w₀, u⟫] : (0 : ℝ) < ⟪w₀, u⟫ ^ 2 + 1 ^ 2 - (1 / 2) ^ 2).ne'
  have hQ_diff : ∀ r ≠ (0 : Plane), DifferentiableAt ℝ (uniformWindGauge g) r := fun r hr ↦
    (hasGradientAt_uniformWindGauge hr (hg_diff _)
      (hg_pos _ (norm_inv_smul_mem_unitCircle' hr)).ne').differentiableAt
  have hGRRP_hjb : IsGRRPHJBSolution (fun _ _ aHat ↦ g aHat) hMin x₀ z₀ (Metric.ball x₀ 2)
      (uniformWindGRRP g x₀) := by
    refine uniformWindGRRP_isGRRPHJBSolution hg_pos hQ_diff hConv fun p hp ↦ ?_
    have hp_lt : ‖p - x₀‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hU_le : uniformWindGRRP g x₀ p ≤ 20 / 3 := by
      rw [uniformWindGRRP_def]; by_cases hr : p - x₀ = 0
      · simp [hr]; norm_num
      · rw [uniformWindGauge_of_ne_zero g hr]
        have h1 := div_le_div_of_nonneg_left (norm_nonneg (p - x₀)) (by norm_num)
          (hg_ge _ (norm_inv_smul_mem_unitCircle' hr))
        linarith
    linarith [hhMin_le_two p, show z₀ = 20 from rfl]
  exact ⟨contDiff_unitGlidePolar, unitGlidePolar_neg, allowedAirspeeds_unitGlidePolar_nonempty,
    contDiff_const, hW_ne, hw₀_norm, hw₀_lt, hhMin_smooth, hhMin_ne, hy_ne, hy_ball, hreach_time,
    hreach_h, hConv, hGRRP_hjb, uniformWindMRAP_solves_hjb_of_convex hg_pos hQ_diff hConv x₀ _⟩

end Papers.arxiv_2407_18056
