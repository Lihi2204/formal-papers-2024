module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.Asymptotics

import Papers.arxiv_2412_05952.WeakLimits
import Papers.arxiv_2412_05952.WellPosednessPrep
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence Under Strong Metric Subregularity (`arXiv:2412.05952`, Section 4.1)

Convergence and quantitative convergence rates for energetic solutions of the Newton-like
dynamical system under strong metric subregularity of `∂φ₁ + ∂φ₂` (`arXiv:2412.05952`,
Theorem `rateundermetric_reg`, Appendix `Proofofrateundermetric_reg`, and the tightness remark):
- local weak-convexity subgradient inequality (`subgradient_ineq_of_isWeaklyConvexAroundWith`) and
  its locally Lipschitz `-φ₂` counterpart (`sub_le_quad_of_neg_isWeaklyConvexAroundWith`);
- quadratic growth from strong metric subregularity and weak convexity with `σ < κ⁻¹`
  (`quadratic_growth_of_stronglyMetricallySubregular_of_weaklyConvex`);
- trajectory convergence, `L²` tail energy bound, and `O(1/√(t - T))` best-iterate rate
  (`rateundermetric_reg_base`);
- exponential objective/subgradient-integral decay and exponential trajectory convergence
  (`rateundermetric_reg_exp`, `rateundermetric_reg`).

All theorems in this file are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2412_05952

section WeakConvexitySubgradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Fréchet subgradient inequality on a ball contained in a convex domain of `σ`-weak convexity. -/
private lemma frechet_subgradient_ineq_of_weaklyConvexOn {f : E → EReal} {U : Set E}
    {xStar x y v : E} {σ δ : ℝ} (hball : ball xStar δ ⊆ U)
    (hwc : ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      f (t • a + (1 - t) • b) ≤
        ((t : EReal) * f a + ((1 - t : ℝ) : EReal) * f b) +
          ((σ * (t * (1 - t) / 2) * ‖a - b‖ ^ 2 : ℝ) : EReal))
    (hbot : ∀ z ∈ ball xStar δ, f z ≠ ⊥)
    (hx : x ∈ ball xStar δ) (hy : y ∈ ball xStar δ)
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff f x) :
    (((f x).toReal + ⟪v, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y := by
  by_cases hfy_top : f y = ⊤
  · simp [hfy_top]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
  rcases hv with ⟨hfx_bot, hfx_top, hfrech⟩
  have hfy_bot : f y ≠ ⊥ := hbot y hy
  have hfx_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx_top hfx_bot).symm
  have hfy_coe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hfy_top hfy_bot).symm
  rw [hfy_coe, EReal.coe_le_coe_iff]
  by_cases hyx : y = x
  · subst hyx; simp
  have hd_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  suffices h : ⟪v, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal - (f x).toReal by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε₁ : 0 < ε / (2 * ‖y - x‖) := by positivity
  obtain ⟨r, hr_pos, hr⟩ := hfrech (ε / (2 * ‖y - x‖)) hε₁
  set denom : ℝ := |σ| * ‖y - x‖ ^ 2 + 1
  have hdenom_pos : 0 < denom := by positivity
  set t : ℝ := min 1 (min (r / (2 * ‖y - x‖)) (ε / (2 * denom)))
  have ht_pos : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_lt_r : t * ‖y - x‖ < r := by
    have ht1 : t ≤ r / (2 * ‖y - x‖) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * ‖y - x‖ ≤ (r / (2 * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ht1 hd_pos.le
      _ = r / 2 := by field_simp [hd_pos.ne']
      _ < r := half_lt_self hr_pos
  have ht_sig : |σ| * (t / 2) * ‖y - x‖ ^ 2 ≤ ε / 2 := by
    have ht2 : t ≤ ε / (2 * denom) := (min_le_right _ _).trans (min_le_right _ _)
    have hnum : |σ| * ‖y - x‖ ^ 2 ≤ denom := by dsimp [denom]; linarith
    calc |σ| * (t / 2) * ‖y - x‖ ^ 2
        = (t / 2) * (|σ| * ‖y - x‖ ^ 2) := by ring
      _ ≤ (t / 2) * denom := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ ≤ ((ε / (2 * denom)) / 2) * denom :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2 (by norm_num)) hdenom_pos.le
      _ = ε / 4 := by field_simp [hdenom_pos.ne']; ring
      _ ≤ ε / 2 := by linarith
  set z : E := (1 - t) • x + t • y
  have hz_sub : z - x = t • (y - x) := by
    dsimp [z]; module
  have hz_ball : z ∈ ball xStar δ :=
    (convex_ball xStar δ) hx hy (by linarith) ht_pos.le (by ring)
  have hz_norm : ‖z - x‖ < r := by
    rw [hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt_r
  have h1t_mem : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hwc_z := hwc x (hball hx) y (hball hy) (1 - t) h1t_mem
  have h1_sub : 1 - (1 - t) = t := by ring
  rw [h1_sub] at hwc_z
  change f z ≤ (((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y) +
      ((σ * ((1 - t) * t / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) at hwc_z
  rw [hfx_coe, hfy_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add] at hwc_z
  have hfz_top : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hwc_z
  have hfz_bot : f z ≠ ⊥ := hbot z hz_ball
  have hfz_coe : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hfz_top hfz_bot).symm
  rw [hfz_coe, EReal.coe_le_coe_iff, norm_sub_rev x y] at hwc_z
  have hfr_z := hr z hz_norm
  rw [hfz_coe, EReal.coe_le_coe_iff, hz_sub, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht_pos.le] at hfr_z
  have hε_eq : (ε / (2 * ‖y - x‖)) * (t * ‖y - x‖) = t * (ε / 2) := by
    field_simp [hd_pos.ne']
  rw [hε_eq] at hfr_z
  have hcomb : t * (⟪v, y - x⟫_ℝ - ε / 2) ≤
      t * ((f y).toReal - (f x).toReal + σ * ((1 - t) / 2) * ‖y - x‖ ^ 2) := by
    linarith
  have hdiv : ⟪v, y - x⟫_ℝ - ε / 2 ≤
      (f y).toReal - (f x).toReal + σ * ((1 - t) / 2) * ‖y - x‖ ^ 2 :=
    le_of_mul_le_mul_left hcomb ht_pos
  have hrem : -(σ * (t / 2) * ‖y - x‖ ^ 2) ≤ |σ| * (t / 2) * ‖y - x‖ ^ 2 := by
    have h1 : -σ ≤ |σ| := neg_le_abs σ
    have h2 : 0 ≤ (t / 2) * ‖y - x‖ ^ 2 := by positivity
    calc -(σ * (t / 2) * ‖y - x‖ ^ 2)
        = (-σ) * ((t / 2) * ‖y - x‖ ^ 2) := by ring
      _ ≤ |σ| * ((t / 2) * ‖y - x‖ ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ = |σ| * (t / 2) * ‖y - x‖ ^ 2 := by ring
  linarith

/-- Core local weak-convexity subgradient inequality at a single point `x ∈ ball xStar δ` where
`f` is locally lower semicontinuous. -/
private lemma subgradient_ineq_at_of_weaklyConvexOn {f : E → EReal} {U : Set E}
    {xStar x y v : E} {σ δ : ℝ} (hball : ball xStar δ ⊆ U)
    (hwc : ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      f (t • a + (1 - t) • b) ≤
        ((t : EReal) * f a + ((1 - t : ℝ) : EReal) * f b) +
          ((σ * (t * (1 - t) / 2) * ‖a - b‖ ^ 2 : ℝ) : EReal))
    (hbot : ∀ z ∈ ball xStar δ, f z ≠ ⊥)
    (hx : x ∈ ball xStar δ) (hy : y ∈ ball xStar δ)
    (hlsc_x : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hv : v ∈ VariationalAnalysis.innerErealClarkeSubdiff f x) :
    (((f x).toReal + ⟪v, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y := by
  by_cases hfy_top : f y = ⊤
  · simp [hfy_top]
  have hfy_bot : f y ≠ ⊥ := hbot y hy
  have hfy_coe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hfy_top hfy_bot).symm
  rw [hfy_coe, EReal.coe_le_coe_iff]
  let S : Set E := {g : E | (f x).toReal + ⟪g, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal}
  suffices hmem : v ∈ S from hmem
  have hS_closed : IsClosed S :=
    isClosed_le ((continuous_const.add (continuous_id.inner continuous_const)).sub continuous_const)
      continuous_const
  have hS_conv : Convex ℝ S := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    change (f x).toReal + ⟪a • g₁ + b • g₂, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : (f x).toReal + ⟪g₁, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal := hg₁
    have h2 : (f x).toReal + ⟪g₂, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal := hg₂
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hid : a * ((f x).toReal + ⟪g₁, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2) +
        b * ((f x).toReal + ⟪g₂, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2) =
        (a + b) * (f x).toReal + (a * ⟪g₁, y - x⟫_ℝ + b * ⟪g₂, y - x⟫_ℝ) -
          (a + b) * ((σ / 2) * ‖y - x‖ ^ 2) := by ring
    have hrhs : a * (f y).toReal + b * (f y).toReal = (a + b) * (f y).toReal := by ring
    rw [hid, hrhs, hab, one_mul, one_mul, one_mul] at hcomb
    exact hcomb
  have hlim_sub : ∀ g ∈ VariationalAnalysis.innerLimitingSubdiff f x, g ∈ S := by
    intro g hg
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hg
    rcases hg with ⟨_, _, u, d, hd_mem, hu_lim, hval_lim, hd_lim⟩
    have hev : ∀ᶠ n in atTop,
        (f (u n)).toReal + ⟪d n, y - u n⟫_ℝ - (σ / 2) * ‖y - u n‖ ^ 2 ≤ (f y).toReal := by
      filter_upwards [hu_lim.eventually (Metric.isOpen_ball.mem_nhds hx)] with n hn
      have hineq := frechet_subgradient_ineq_of_weaklyConvexOn hball hwc hbot hn hy (hd_mem n)
      rwa [hfy_coe, EReal.coe_le_coe_iff] at hineq
    have hlim : Tendsto (fun n ↦ (f (u n)).toReal + ⟪d n, y - u n⟫_ℝ - (σ / 2) * ‖y - u n‖ ^ 2)
        atTop (𝓝 ((f x).toReal + ⟪g, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2)) :=
      (hval_lim.add (hd_lim.inner (tendsto_const_nhds.sub hu_lim))).sub
        (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hu_lim).norm.pow 2))
    exact le_of_tendsto hlim hev
  have hhor_sub : ∀ w ∈ VariationalAnalysis.innerHorizonSubdiff f x, ⟪w, y - x⟫_ℝ ≤ 0 := by
    intro w hw
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq] at hw
    rcases hw with ⟨_, _, u, d, t, ht_pos, ht0, hd_mem, hu_lim, hval_lim, htd_lim⟩
    have hev : ∀ᶠ n in atTop,
        t n * (f (u n)).toReal + ⟪t n • d n, y - u n⟫_ℝ -
          t n * ((σ / 2) * ‖y - u n‖ ^ 2) ≤ t n * (f y).toReal := by
      filter_upwards [hu_lim.eventually (Metric.isOpen_ball.mem_nhds hx)] with n hn
      have hineq := frechet_subgradient_ineq_of_weaklyConvexOn hball hwc hbot hn hy (hd_mem n)
      rw [hfy_coe, EReal.coe_le_coe_iff] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (ht_pos n).le
      rw [real_inner_smul_left]
      linarith
    have hlimL : Tendsto (fun n ↦ t n * (f (u n)).toReal + ⟪t n • d n, y - u n⟫_ℝ -
        t n * ((σ / 2) * ‖y - u n‖ ^ 2)) atTop (𝓝 (0 * (f x).toReal + ⟪w, y - x⟫_ℝ -
          0 * ((σ / 2) * ‖y - x‖ ^ 2))) :=
      ((ht0.mul hval_lim).add (htd_lim.inner (tendsto_const_nhds.sub hu_lim))).sub
        (ht0.mul (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hu_lim).norm.pow 2)))
    have hlimR : Tendsto (fun n ↦ t n * (f y).toReal) atTop (𝓝 (0 * (f y).toReal)) :=
      ht0.mul tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto hlimL hlimR hev
    simpa using hle
  have hsum_sub : {z : E | ∃ g ∈ VariationalAnalysis.innerLimitingSubdiff f x,
      ∃ w ∈ VariationalAnalysis.innerHorizonSubdiff f x, z = g + w} ⊆ S := by
    rintro z ⟨g, hg, w, hw, rfl⟩
    change (f x).toReal + ⟪g + w, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal
    rw [inner_add_left]
    have hgS : (f x).toReal + ⟪g, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal := hlim_sub g hg
    have hw0 : ⟪w, y - x⟫_ℝ ≤ 0 := hhor_sub w hw
    linarith
  have hcl_sub : closure (convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff f x) +
      convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x)) ⊆ S := by
    refine closure_minimal ?_ hS_closed
    rintro z ⟨g, hg, w, hw, rfl⟩
    change (f x).toReal + ⟪g + w, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal
    rw [inner_add_left]
    have hgS : (f x).toReal + ⟪g, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal :=
      convexHull_min hlim_sub hS_conv hg
    let S₀ : Set E := {w : E | ⟪w, y - x⟫_ℝ ≤ 0}
    have hS₀_conv : Convex ℝ S₀ := fun w₁ hw₁ w₂ hw₂ a b ha hb _ ↦ by
      change ⟪a • w₁ + b • w₂, y - x⟫_ℝ ≤ 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hw₁)
        (mul_nonpos_of_nonneg_of_nonpos hb hw₂)
    have hw0 : ⟪w, y - x⟫_ℝ ≤ 0 :=
      convexHull_min (show VariationalAnalysis.innerHorizonSubdiff f x ⊆ S₀ from hhor_sub)
        hS₀_conv hw
    linarith
  rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hlsc_x] at hv
  exact hcl_sub hv

/-- Local subgradient inequality for weakly convex lower semicontinuous extended-real functions:
if `f` is `σ`-weakly convex around `xStar`, then on a neighborhood `ball xStar δ` every Clarke
subgradient `v ∈ ∂f(x)` satisfies `f(x) + ⟪v, y - x⟫ - (σ / 2) ‖y - x‖² ≤ f(y)`. -/
theorem subgradient_ineq_of_isWeaklyConvexAroundWith {f : E → EReal} {xStar : E} {σ : ℝ}
    (hbot : ∀ z, f z ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeaklyConvexAroundWith σ f xStar) :
    ∃ δ > (0 : ℝ), ∀ x ∈ ball xStar δ, ∀ v ∈ VariationalAnalysis.innerErealClarkeSubdiff f x,
      ∀ y ∈ ball xStar δ,
        (((f x).toReal + ⟪v, y - x⟫_ℝ - (σ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y := by
  obtain ⟨U, hU, _, hwc_on⟩ := isWeaklyConvexAroundWith_iff.1 hwc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨δ, hδ, fun x hx v hv y hy ↦ ?_⟩
  have hfx_top : f x ≠ ⊤ := innerErealClarkeSubdiff_ne_top hv
  have hlsc_x : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x :=
    hlsc.isLocallyLowerSemicontinuousAt (hbot x) hfx_top
  exact subgradient_ineq_at_of_weaklyConvexOn hball hwc_on (fun z _ ↦ hbot z) hx hy hlsc_x hv

/-- Real-valued quadratic upper bound when `0 ∈ ∂φ₂(xStar)` and `-φ₂` is `σ`-weakly convex around
`xStar`: there exists `δ > 0` such that `φ₂ y - φ₂ xStar ≤ (σ / 2) * ‖y - xStar‖ ^ 2` for all
`y ∈ ball xStar δ`. -/
theorem sub_le_quad_of_neg_isWeaklyConvexAroundWith {φ₂ : E → ℝ} {xStar : E} {σ : ℝ}
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt φ₂ xStar)
    (h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ xStar)
    (hwc : IsWeaklyConvexAroundWith σ (fun z ↦ (-φ₂ z : EReal)) xStar) :
    ∃ δ > (0 : ℝ), ∀ y ∈ ball xStar δ, φ₂ y - φ₂ xStar ≤ (σ / 2) * ‖y - xStar‖ ^ 2 := by
  obtain ⟨U, hU, _, hwc_on⟩ := isWeaklyConvexAroundWith_iff.1 hwc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hlip_neg : VariationalAnalysis.IsLocallyLipschitzAt (-φ₂) xStar := hlip.neg
  have h0_neg : (0 : E) ∈ VariationalAnalysis.innerErealClarkeSubdiff
      (fun z ↦ (-φ₂ z : EReal)) xStar := by
    have hfun : (fun z ↦ (-φ₂ z : EReal)) = fun z ↦ (((-φ₂) z : ℝ) : EReal) := rfl
    rw [hfun, VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip_neg,
      VariationalAnalysis.clarkeGradSubdiff_neg]
    simpa using h0
  have hlsc_xStar : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
      (fun z ↦ (-φ₂ z : EReal)) xStar :=
    hlip_neg.isLocallyLowerSemicontinuousAt_coe
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hineq := subgradient_ineq_at_of_weaklyConvexOn hball hwc_on
    (fun z _ ↦ EReal.coe_ne_bot _) (Metric.mem_ball_self hδ) hy hlsc_xStar h0_neg
  simp only [EReal.toReal_coe, inner_zero_left, add_zero, EReal.coe_le_coe_iff] at hineq
  linarith

end WeakConvexitySubgradient

section QuadraticGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Local optimality of a proximal minimizer in an interior ball yields a Fréchet subgradient. -/
private lemma proximal_min_mem_frechet {f : E → EReal} {xBar p w : E} {r₁ lam : ℝ}
    (hlam : 0 < lam) (hp_ball : p ∈ ball xBar r₁)
    (hfp_bot : f p ≠ ⊥) (hfp_top : f p ≠ ⊤)
    (hmin : ∀ z ∈ closedBall xBar r₁,
      f p + (((1 / (2 * lam)) * ‖p - w‖ ^ 2 : ℝ) : EReal) ≤
        f z + (((1 / (2 * lam)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) :
    lam⁻¹ • (w - p) ∈ VariationalAnalysis.innerFrechetSubdiff f p := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hfp_bot, hfp_top, fun eps heps ↦ ?_⟩
  obtain ⟨delta, hdelta, hsub_ball⟩ :=
    Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hp_ball)
  refine ⟨min delta (2 * lam * eps), lt_min hdelta (by positivity), fun y hy ↦ ?_⟩
  have hy_cb : y ∈ closedBall xBar r₁ :=
    Metric.ball_subset_closedBall (hsub_ball (Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _)))
  have hmy := hmin y hy_cb
  by_cases hfy_top : f y = ⊤
  · simp [hfy_top]
  by_cases hfy_bot : f y = ⊥
  · rw [hfy_bot, EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at hmy
    rcases hmy with h | h
    · exact False.elim (hfp_bot h)
    · exact False.elim (EReal.coe_ne_bot _ h)
  have hfp_coe : f p = ((f p).toReal : EReal) := (EReal.coe_toReal hfp_top hfp_bot).symm
  have hfy_coe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hfy_top hfy_bot).symm
  rw [hfp_coe, hfy_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmy
  rw [hfy_coe, EReal.coe_le_coe_iff]
  have hsq : ‖p - w‖ ^ 2 - ‖y - w‖ ^ 2 = 2 * ⟪w - p, y - p⟫_ℝ - ‖y - p‖ ^ 2 := by
    have h1 : ‖y - w‖ ^ 2 = ‖(y - p) - (w - p)‖ ^ 2 := by congr 1; abel_nf
    rw [h1, norm_sub_sq_real (y - p) (w - p), norm_sub_rev p w, real_inner_comm (y - p) (w - p)]
    ring
  have hquad : (1 / (2 * lam)) * (‖p - w‖ ^ 2 - ‖y - w‖ ^ 2) =
      ⟪lam⁻¹ • (w - p), y - p⟫_ℝ - (1 / (2 * lam)) * ‖y - p‖ ^ 2 := by
    rw [hsq, real_inner_smul_left]
    field_simp [hlam.ne']
  have hbound : (1 / (2 * lam)) * ‖y - p‖ ≤ eps := by
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * lam), mul_comm (2 * lam) eps]
    linarith [hy.trans_le (min_le_right delta (2 * lam * eps))]
  have hquad_eps : (1 / (2 * lam)) * ‖y - p‖ ^ 2 ≤ eps * ‖y - p‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  linarith

omit [FiniteDimensional ℝ E] in
/-- Monotonicity of `IsWeaklyConvexAroundWith` in the weak-convexity parameter `σ`. -/
private lemma isWeaklyConvexAroundWith_mono {f : E → EReal} {xStar : E} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (hwc : IsWeaklyConvexAroundWith σ₁ f xStar) :
    IsWeaklyConvexAroundWith σ₂ f xStar := by
  obtain ⟨U, hU, hconv, hwc_on⟩ := isWeaklyConvexAroundWith_iff.1 hwc
  refine isWeaklyConvexAroundWith_iff.2 ⟨U, hU, hconv, fun x hx y hy a ha ↦ ?_⟩
  have hnn : 0 ≤ (a * (1 - a) / 2) * ‖x - y‖ ^ 2 := by
    have h1 : 0 ≤ a := ha.1
    have h2 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
    positivity
  have hterm : ((σ₁ * (a * (1 - a) / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
      ((σ₂ * (a * (1 - a) / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff, mul_assoc σ₁, mul_assoc σ₂]
    exact mul_le_mul_of_nonneg_right hσ hnn
  exact (hwc_on x hx y hy a ha).trans (add_le_add_right hterm _)

/-- Local quadratic growth from strong metric subregularity of `∂f` at `(xStar, 0)` with modulus
`κ > 0` and `σ`-weak convexity around `xStar` with `σ < κ⁻¹`. -/
theorem quadratic_growth_of_stronglyMetricallySubregular_of_weaklyConvex
    {f : E → EReal} {xStar : E} {κ σ : ℝ}
    (hbot : ∀ z, f z ≠ ⊥) (hlsc : LowerSemicontinuous f) (_hfin : f xStar ≠ ⊤)
    (h0 : (0 : E) ∈ VariationalAnalysis.innerErealClarkeSubdiff f xStar)
    (hκ : 0 < κ)
    (hsub : IsStronglyMetricallySubregularAtWith
      (VariationalAnalysis.innerErealClarkeSubdiff f) xStar 0 κ)
    (hwc : IsWeaklyConvexAroundWith σ f xStar) (hσκ : σ < κ⁻¹) :
    ∃ γ' > (0 : ℝ), ∃ δ' > (0 : ℝ), ∀ x ∈ closedBall xStar δ',
      (((f xStar).toReal + γ' * ‖x - xStar‖ ^ 2 : ℝ) : EReal) ≤ f x := by
  set σ₀ : ℝ := max σ 0
  have hσ₀_nn : 0 ≤ σ₀ := le_max_right σ 0
  have hσ₀_lt : σ₀ < κ⁻¹ := max_lt hσκ (inv_pos.2 hκ)
  have hwc₀ : IsWeaklyConvexAroundWith σ₀ f xStar :=
    isWeaklyConvexAroundWith_mono (le_max_left σ 0) hwc
  obtain ⟨δ₁, hδ₁, hsubg⟩ := subgradient_ineq_of_isWeaklyConvexAroundWith hbot hlsc hwc₀
  obtain ⟨δ₂, hδ₂, hsmr⟩ := isStronglyMetricallySubregularAtWith_implies_forall_mem hκ hsub
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set γ' : ℝ := (κ⁻¹ - σ₀) / 8
  have hγ' : 0 < γ' := by dsimp [γ']; linarith
  set θ : ℝ := (κ⁻¹ + σ₀) / 2
  have hθ_sub : 0 < θ - σ₀ := by dsimp [θ]; linarith
  have hκ_sub : 0 < κ⁻¹ - θ := by dsimp [θ]; linarith
  set M : ℝ := σ₀ * θ / (θ - σ₀)
  have hM_nn : 0 ≤ M := by
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith [inv_pos.2 hκ]
    exact div_nonneg (mul_nonneg hσ₀_nn hθ_nn) hθ_sub.le
  set C : ℝ := Real.sqrt ((γ' + M / 2) / ((κ⁻¹ - θ) / 2)) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hC_sq : (γ' + M / 2) / ((κ⁻¹ - θ) / 2) ≤ C ^ 2 := by
    have harg_nn : 0 ≤ (γ' + M / 2) / ((κ⁻¹ - θ) / 2) := by positivity
    have hle : Real.sqrt ((γ' + M / 2) / ((κ⁻¹ - θ) / 2)) ≤ C := by dsimp [C]; linarith
    calc (γ' + M / 2) / ((κ⁻¹ - θ) / 2)
        = (Real.sqrt ((γ' + M / 2) / ((κ⁻¹ - θ) / 2))) ^ 2 := (Real.sq_sqrt harg_nn).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  set δ' : ℝ := min (δ / 4) (δ / (4 * (1 + C)))
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  refine ⟨γ', hγ', δ', hδ', fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hfx_top : f x ≠ ⊤ := ne_top_of_lt hlt
  have hfx_bot : f x ≠ ⊥ := hbot x
  have hfx_lt : (f x).toReal < (f xStar).toReal + γ' * ‖x - xStar‖ ^ 2 := by
    rw [← EReal.coe_toReal hfx_top hfx_bot, EReal.coe_lt_coe_iff] at hlt
    exact hlt
  let g : E → EReal := fun z ↦ f z + (((1 / (2 * κ)) * ‖z - x‖ ^ 2 : ℝ) : EReal)
  have hg_lsc : LowerSemicontinuousOn g (closedBall xStar (δ / 2)) := fun z _ ↦
    (lowerSemicontinuousAt_add_continuousAt_coe (hlsc z)
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt
      hbot).lowerSemicontinuousWithinAt _
  obtain ⟨p, hp_cb, hp_min⟩ := hg_lsc.exists_isMinOn
    ⟨xStar, Metric.mem_closedBall_self (by positivity)⟩ (isCompact_closedBall xStar (δ / 2))
  have hx_norm_le : ‖x - xStar‖ ≤ δ' := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have hx_cb : x ∈ closedBall xStar (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx_norm_le.trans ((min_le_left _ _).trans (by linarith))
  have hgp_le_gx : g p ≤ g x := hp_min hx_cb
  have hgx_eq : g x = f x := by simp [g]
  rw [hgx_eq] at hgp_le_gx
  have hfp_top : f p ≠ ⊤ := by
    intro htop
    have : g p = ⊤ := by
      dsimp [g]; rw [htop, ← EReal.coe_mul, EReal.top_add_coe]
    rw [this, top_le_iff] at hgp_le_gx
    exact hfx_top hgp_le_gx
  have hfp_bot : f p ≠ ⊥ := hbot p
  have hfp_le : (f p).toReal + (1 / (2 * κ)) * ‖p - x‖ ^ 2 ≤ (f x).toReal := by
    dsimp [g] at hgp_le_gx
    rw [← EReal.coe_toReal hfp_top hfp_bot, ← EReal.coe_toReal hfx_top hfx_bot,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hgp_le_gx
    exact hgp_le_gx
  have hp_ball_δ : p ∈ ball xStar δ :=
    Metric.closedBall_subset_ball (by linarith) hp_cb
  have hp_ball_δ₁ : p ∈ ball xStar δ₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hp_ball_δ
  have hwc_p := hsubg xStar (Metric.mem_ball_self hδ₁) 0 h0 p hp_ball_δ₁
  rw [← EReal.coe_toReal hfp_top hfp_bot, inner_zero_left, add_zero, EReal.coe_le_coe_iff] at hwc_p
  have hquad_le : (1 / (2 * κ)) * ‖p - x‖ ^ 2 - (σ₀ / 2) * ‖p - xStar‖ ^ 2 ≤
      (f x).toReal - (f xStar).toReal := by linarith
  have hquad_lt : (1 / (2 * κ)) * ‖p - x‖ ^ 2 - (σ₀ / 2) * ‖p - xStar‖ ^ 2 <
      γ' * ‖x - xStar‖ ^ 2 := hquad_le.trans_lt (by linarith)
  have htri_p : ‖p - xStar‖ ≤ ‖p - x‖ + ‖x - xStar‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (p - x) (x - xStar)
  have hyoung : σ₀ * ‖p - xStar‖ ^ 2 ≤ θ * ‖p - x‖ ^ 2 + M * ‖x - xStar‖ ^ 2 := by
    have hsq_le : ‖p - xStar‖ ^ 2 ≤ (‖p - x‖ + ‖x - xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri_p 2
    have hmul := mul_le_mul_of_nonneg_left hsq_le hσ₀_nn
    have hcsq : 0 ≤ ((θ - σ₀) * ‖p - x‖ - σ₀ * ‖x - xStar‖) ^ 2 := sq_nonneg _
    have hdiv_nn : 0 ≤ ((θ - σ₀) * ‖p - x‖ - σ₀ * ‖x - xStar‖) ^ 2 / (θ - σ₀) :=
      div_nonneg hcsq hθ_sub.le
    have hid : θ * ‖p - x‖ ^ 2 + M * ‖x - xStar‖ ^ 2 - σ₀ * (‖p - x‖ + ‖x - xStar‖) ^ 2 =
        ((θ - σ₀) * ‖p - x‖ - σ₀ * ‖x - xStar‖) ^ 2 / (θ - σ₀) := by
      dsimp [M]; field_simp [hθ_sub.ne']; ring
    linarith
  have h12κ : 1 / (2 * κ) = κ⁻¹ / 2 := by field_simp [hκ.ne']
  have hpx_sq_le : ((κ⁻¹ - θ) / 2) * ‖p - x‖ ^ 2 ≤ (γ' + M / 2) * ‖x - xStar‖ ^ 2 := by
    rw [h12κ] at hquad_lt
    linarith
  have hpx_le : ‖p - x‖ ≤ C * ‖x - xStar‖ := by
    have hsq : ‖p - x‖ ^ 2 ≤ (C * ‖x - xStar‖) ^ 2 := by
      have hdiv : ‖p - x‖ ^ 2 ≤ ((γ' + M / 2) / ((κ⁻¹ - θ) / 2)) * ‖x - xStar‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc ‖p - x‖ ^ 2
          ≤ ((γ' + M / 2) / ((κ⁻¹ - θ) / 2)) * ‖x - xStar‖ ^ 2 := hdiv
        _ ≤ C ^ 2 * ‖x - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
        _ = (C * ‖x - xStar‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg hC_pos.le (norm_nonneg _))
  have hp_int : p ∈ ball xStar (δ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖p - xStar‖ ≤ (1 + C) * ‖x - xStar‖ := by linarith
    have h2 : (1 + C) * δ' ≤ δ / 4 := by
      have hle : δ' ≤ δ / (4 * (1 + C)) := min_le_right _ _
      calc (1 + C) * δ' ≤ (1 + C) * (δ / (4 * (1 + C))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = δ / 4 := by field_simp [(by positivity : (1 + C) ≠ 0)]
    have h3 : (1 + C) * ‖x - xStar‖ ≤ (1 + C) * δ' :=
      mul_le_mul_of_nonneg_left hx_norm_le (by positivity)
    linarith
  have hfr_p : κ⁻¹ • (x - p) ∈ VariationalAnalysis.innerFrechetSubdiff f p :=
    proximal_min_mem_frechet hκ hp_int hfp_bot hfp_top hp_min
  have hcl_p : κ⁻¹ • (x - p) ∈ VariationalAnalysis.innerErealClarkeSubdiff f p :=
    innerFrechetSubdiff_subset_innerErealClarkeSubdiff f p hfr_p
  have hp_ball_δ₂ : p ∈ ball xStar δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) hp_ball_δ
  have hsmr_p := hsmr p hp_ball_δ₂ (κ⁻¹ • (x - p)) hcl_p
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le),
    ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul, norm_sub_rev x p] at hsmr_p
  have htri_x : ‖x - xStar‖ ≤ 2 * ‖p - x‖ := by
    have h1 : ‖x - xStar‖ ≤ ‖x - p‖ + ‖p - xStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - p) (p - xStar)
    rw [norm_sub_rev x p] at h1
    linarith
  have hpx_sq_ge : (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2 ≤ ‖p - x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri_x 2
    linarith
  have hps_sq_le : ‖p - xStar‖ ^ 2 ≤ ‖p - x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsmr_p 2
  have hfinal : γ' * ‖x - xStar‖ ^ 2 ≤ (f x).toReal - (f xStar).toReal := by
    have h1 : ((κ⁻¹ - σ₀) / 2) * ‖p - x‖ ^ 2 ≤
        (1 / (2 * κ)) * ‖p - x‖ ^ 2 - (σ₀ / 2) * ‖p - xStar‖ ^ 2 := by
      rw [h12κ]
      nlinarith [hps_sq_le, hσ₀_nn]
    have h2 : γ' * ‖x - xStar‖ ^ 2 ≤ ((κ⁻¹ - σ₀) / 2) * ‖p - x‖ ^ 2 := by
      dsimp [γ']
      nlinarith [hpx_sq_ge, hσ₀_lt]
    exact h2.trans (h1.trans hquad_le)
  linarith

end QuadraticGrowth

section MetricSubregularityRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_Ici_of_ac' {x : ℝ → E}
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) :
    ContinuousOn x (Ici (0 : ℝ)) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hcwa : ContinuousWithinAt x (Icc 0 (t + 1)) t :=
    (hx_ac (t + 1) hb).continuousOn hb t ⟨mem_Ici.1 ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun _ ⟨hs0, hs1⟩ ↦ ⟨hs0, hs1.le⟩
  exact hcwa.mono_left (nhdsWithin_le_iff.2 hmem)

private lemma integrableOn_norm_deriv_sq_Ici' {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x) :
    IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Ici (0 : ℝ)) volume := by
  obtain ⟨⟨_, hxStar_bot, hxStar_top, _⟩, ⟨s, hs_nn, hs_top, _, _, _, hs_obj, _⟩, _⟩ :=
    asym_behavior_b hstand h_en hxStar
  have h_en' := isEnergeticWith_iff.1 h_en
  have hx0 : x 0 = x₀ := (isNewtonSolution_iff.1 h_en'.1).1
  have hρ_pos : 0 < ρ := h_en'.2.1
  have hV_anti : AntitoneOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) (Ici (0 : ℝ)) :=
    h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
  have hge : ∀ t ≥ (0 : ℝ), (objFun φ₁ φ₂ xStar).toReal ≤ (objFun φ₁ φ₂ (x t)).toReal := by
    intro t ht
    refine le_of_tendsto hs_obj ?_
    filter_upwards [hs_top.eventually (eventually_ge_atTop t)] with n hn
    exact hV_anti ht (hs_nn n) hn
  set C₀ : ℝ := ((objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ xStar).toReal) / ρ
  have hIoi : IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C₀ (0 : ℝ) (l := atTop)
      (b := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop ?_
    · intro n
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).1
        (h_en.intervalIntegrable_norm_deriv_sq le_rfl (Nat.cast_nonneg n))
    · filter_upwards with n
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 := h_en.integral_le_sub_toReal hstand.ne_bot hstand.dom_x₀ le_rfl hn
      rw [hx0] at h1
      have hsub : (objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ (x (n : ℝ))).toReal ≤
          (objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ xStar).toReal := by
        linarith [hge (n : ℝ) hn]
      calc ∫ τ in (0 : ℝ)..(n : ℝ), ‖‖deriv x τ‖ ^ 2‖
          = ∫ τ in (0 : ℝ)..(n : ℝ), ‖deriv x τ‖ ^ 2 :=
            intervalIntegral.integral_congr fun _ _ ↦ Real.norm_of_nonneg (sq_nonneg _)
        _ ≤ C₀ := (le_div_iff₀' hρ_pos).2 (h1.trans hsub)
  rwa [integrableOn_Ici_iff_integrableOn_Ioi]

private lemma objFun_toReal_ge_and_tendsto' {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x) :
    (∀ t ≥ (0 : ℝ), (objFun φ₁ φ₂ xStar).toReal ≤ (objFun φ₁ φ₂ (x t)).toReal) ∧
      Tendsto (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) atTop (𝓝 (objFun φ₁ φ₂ xStar).toReal) := by
  obtain ⟨_, ⟨s, hs_nn, hs_top, _, _, _, hs_obj, _⟩, _⟩ := asym_behavior_b hstand h_en hxStar
  have hV_anti : AntitoneOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) (Ici (0 : ℝ)) :=
    h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
  have hge : ∀ t ≥ (0 : ℝ), (objFun φ₁ φ₂ xStar).toReal ≤ (objFun φ₁ φ₂ (x t)).toReal := by
    intro t ht
    refine le_of_tendsto hs_obj ?_
    filter_upwards [hs_top.eventually (eventually_ge_atTop t)] with n hn
    exact hV_anti ht (hs_nn n) hn
  refine ⟨hge, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs_obj ε hε
  refine ⟨s N, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (hs_nn N).trans ht
  have h1 := hge t ht0
  have h2 := hV_anti (hs_nn N) ht0 ht
  have h3 : (objFun φ₁ φ₂ (x (s N))).toReal - (objFun φ₁ φ₂ xStar).toReal < ε := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    exact (le_abs_self _).trans_lt hdist
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- Any function `h : ℝ → ENNReal` that is lower semicontinuous `μ`-a.e. is `AEMeasurable`. -/
private lemma aemeasurable_ennreal_of_ae_lsc {μ : Measure ℝ} {h : ℝ → ENNReal}
    (hlsc : ∀ᵐ s ∂μ, LowerSemicontinuousAt h s) : AEMeasurable h μ := by
  have hb : (inferInstance : MeasurableSpace ENNReal) =
      MeasurableSpace.generateFrom (Set.range Set.Ioi) :=
    (BorelSpace.measurable_eq :
      (inferInstance : MeasurableSpace ENNReal) = borel ENNReal).trans
      (borel_eq_generateFrom_Ioi ENNReal)
  have hm : @NullMeasurable ℝ ENNReal _ (MeasurableSpace.generateFrom (Set.range Set.Ioi)) h μ :=
    nullMeasurable_generateFrom (by
      rintro _ ⟨a, rfl⟩
      let S : Set ℝ := h ⁻¹' Ioi a
      have hcongr : (interior S : Set ℝ) =ᵐ[μ] S := by
        filter_upwards [hlsc] with s hs
        exact ⟨fun hmem ↦ interior_subset hmem,
          fun hmem ↦ mem_interior_iff_mem_nhds.2 (hs a hmem)⟩
      exact isOpen_interior.measurableSet.nullMeasurableSet.congr hcongr)
  refine NullMeasurable.aemeasurable fun s hs ↦ @hm s (hb ▸ hs)

/-- Along an energetic solution, the `ENNReal` distance from `0` to `∂φ₁(x(s)) + ∂φ₂(x(s))` is
lower semicontinuous at every `t > 0` where `s ↦ (objFun φ₁ φ₂ (x s)).toReal` is continuous. -/
private lemma lscAt_infEdist_subdiff {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ t : ℝ} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (ht : 0 < t)
    (hcontV : ContinuousAt (fun s ↦ (objFun φ₁ φ₂ (x s)).toReal) t) :
    LowerSemicontinuousAt (fun s ↦ Metric.infEDist (0 : E)
      {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x s),
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x s), v = v₁ + v₂}) t := by
  let D : E → Set E := fun y ↦
    {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
      ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}
  intro a ha
  by_contra hnot
  have hfreq : ∃ᶠ s in 𝓝 t, Metric.infEDist (0 : E) (D (x s)) ≤ a := by
    change ¬ ∀ᶠ s in 𝓝 t, a < Metric.infEDist (0 : E) (D (x s)) at hnot
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun _ ↦ not_lt.1
  have ha_lt_top : a < ⊤ := ha.trans_le le_top
  obtain ⟨b, hab, hblt⟩ := exists_between (show a < Metric.infEDist (0 : E) (D (x t)) from ha)
  have hb_lt_top : b < ⊤ := hblt.trans_le le_top
  set r : ℝ := b.toReal
  have hofReal_r : ENNReal.ofReal r = b := ENNReal.ofReal_toReal hb_lt_top.ne
  have ha_lt_r : a < ENNReal.ofReal r := hofReal_r.symm ▸ hab
  have hr_lt_ht : ENNReal.ofReal r < Metric.infEDist (0 : E) (D (x t)) := hofReal_r.symm ▸ hblt
  have hcont_x_t : ContinuousAt x t :=
    (continuousOn_Ici_of_ac'
      (isNewtonSolution_iff.1 (isEnergeticWith_iff.1 h_en).1).2.1).continuousAt
      (Ici_mem_nhds ht)
  have hxt_Ω : x t ∈ Ω := h_en.mem_Ω hstand ht.le
  obtain ⟨L₂, U₂, hU₂, hLip₂⟩ := isLocallyLipschitzOn_iff.1 hstand.lip₂ (x t) hxt_Ω
  have hlip₂_xt : VariationalAnalysis.IsLocallyLipschitzAt φ₂ (x t) :=
    isLocallyLipschitzOn_real_iff_forall.1 hstand.lip₂ (x t) hxt_Ω
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.1 hU₂
  have hU₂_nhds : ∀ᶠ s in 𝓝 t, s ∈ Ioi (0 : ℝ) ∧ x s ∈ ball (x t) r₂ :=
    Filter.Eventually.and (Ioi_mem_nhds ht)
      (hcont_x_t.eventually (Metric.ball_mem_nhds (x t) hr₂_pos))
  have hfreq' : ∃ᶠ s in 𝓝 t, (s ∈ Ioi (0 : ℝ) ∧ x s ∈ ball (x t) r₂) ∧
      Metric.infEDist (0 : E) (D (x s)) ≤ a :=
    (hfreq.and_eventually hU₂_nhds).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hseq : ∀ n : ℕ, ∃ s : ℝ, |s - t| < ((n : ℝ) + 1)⁻¹ ∧
      0 < s ∧ x s ∈ ball (x t) r₂ ∧ Metric.infEDist (0 : E) (D (x s)) ≤ a := by
    intro n
    have hball_nhds : ball t ((n : ℝ) + 1)⁻¹ ∈ 𝓝 t :=
      Metric.ball_mem_nhds t (by positivity)
    obtain ⟨s, ⟨⟨hs0, hxs⟩, hdist⟩, hsb⟩ := (hfreq'.and_eventually hball_nhds).exists
    refine ⟨s, ?_, hs0, hxs, hdist⟩
    rwa [← Real.dist_eq]
  choose s hs_close hs_pos hxs_ball hs_dist using hseq
  have hs_lim : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
      gcongr
    exact (hs_close n).trans_le (hle.trans (by simpa [one_div] using hN.le))
  have hxs_lim : Tendsto (fun n ↦ x (s n)) atTop (𝓝 (x t)) := hcont_x_t.tendsto.comp hs_lim
  have hchoose : ∀ n : ℕ, ∃ v₁ v₂ : E,
      v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x (s n)) ∧
      v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x (s n)) ∧
      ‖v₁ + v₂‖ < r ∧ ‖v₂‖ ≤ (L₂ : ℝ) := by
    intro n
    have hlt_r : Metric.infEDist (0 : E) (D (x (s n))) < ENNReal.ofReal r :=
      (hs_dist n).trans_lt ha_lt_r
    obtain ⟨z, hz_mem, hz_lt⟩ := Metric.infEDist_lt_iff.1 hlt_r
    rcases hz_mem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hz_norm : ‖v₁ + v₂‖ < r := by
      rw [edist_dist, dist_zero_left] at hz_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _)
        (by
          by_contra hle
          push Not at hle
          have : ENNReal.ofReal r ≤ ENNReal.ofReal ‖v₁ + v₂‖ := ENNReal.ofReal_le_ofReal hle
          exact not_le_of_gt hz_lt this))).1 hz_lt
    have hlip_sn : VariationalAnalysis.IsLocallyLipschitzWithAt (L₂ : ℝ) φ₂ (x (s n)) :=
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨ball (x t) r₂, Metric.isOpen_ball.mem_nhds (hxs_ball n), hLip₂.mono hr₂_sub⟩
    exact ⟨v₁, v₂, hv₁, hv₂, hz_norm, hlip_sn.norm_le_of_mem_clarkeGradSubdiff hv₂⟩
  choose v₁ v₂ hv₁ hv₂ hv_sum hv₂_bd using hchoose
  have hpair_mem : ∀ n,
      (v₁ n, v₂ n) ∈ closedBall (0 : E) (r + (L₂ : ℝ)) ×ˢ closedBall (0 : E) L₂ := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : v₁ n = (v₁ n + v₂ n) - v₂ n := by abel
      rw [h1]
      exact (norm_sub_le _ _).trans (by linarith [hv_sum n, hv₂_bd n])
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hv₂_bd n
  have hcomp : IsCompact (closedBall (0 : E) (r + (L₂ : ℝ)) ×ˢ closedBall (0 : E) (L₂ : ℝ)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨w₁, w₂⟩, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hpair_mem
  have hw₁_lim : Tendsto (fun k ↦ v₁ (φ k)) atTop (𝓝 w₁) :=
    (continuous_fst.tendsto (w₁, w₂)).comp hφ_lim
  have hw₂_lim : Tendsto (fun k ↦ v₂ (φ k)) atTop (𝓝 w₂) :=
    (continuous_snd.tendsto (w₁, w₂)).comp hφ_lim
  have hxφ_lim : Tendsto (fun k ↦ x (s (φ k))) atTop (𝓝 (x t)) :=
    hxs_lim.comp hφ_mono.tendsto_atTop
  have hw₂_mem : w₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t) :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hlip₂_xt hxφ_lim hw₂_lim
      (Eventually.of_forall fun k ↦ hv₂ (φ k))
  have hφ₁_top : φ₁ (x t) ≠ ⊤ := objFun_ne_top_iff.1 (h_en.objFun_ne_top hstand.dom_x₀ ht.le)
  have hval_φ₁ : Tendsto (fun k ↦ (φ₁ (x (s (φ k)))).toReal) atTop (𝓝 (φ₁ (x t)).toReal) := by
    have hV_lim : Tendsto (fun k ↦ (objFun φ₁ φ₂ (x (s (φ k)))).toReal) atTop
        (𝓝 (objFun φ₁ φ₂ (x t)).toReal) :=
      (hcontV.tendsto.comp hs_lim).comp hφ_mono.tendsto_atTop
    have hφ₂_lim : Tendsto (fun k ↦ φ₂ (x (s (φ k)))) atTop (𝓝 (φ₂ (x t))) :=
      hlip₂_xt.continuousAt.tendsto.comp hxφ_lim
    have hsub_lim := hV_lim.sub hφ₂_lim
    have hxt_eq : (objFun φ₁ φ₂ (x t)).toReal - φ₂ (x t) = (φ₁ (x t)).toReal := by
      rw [toReal_objFun (hstand.ne_bot (x t)) hφ₁_top]; ring
    rw [hxt_eq] at hsub_lim
    refine hsub_lim.congr fun k ↦ ?_
    have hk_top : φ₁ (x (s (φ k))) ≠ ⊤ :=
      objFun_ne_top_iff.1 (h_en.objFun_ne_top hstand.dom_x₀ (hs_pos (φ k)).le)
    rw [toReal_objFun (hstand.ne_bot _) hk_top]; ring
  have hw₁_mem : w₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) :=
    innerErealClarkeSubdiff_closed_graph_of_isPlrAt hstand.ne_bot hφ₁_top
      (isPlrOn_iff.1 hstand.plr₁ (x t) hxt_Ω) hxφ_lim hw₁_lim hval_φ₁
      (fun k ↦ hv₁ (φ k))
  have hw_mem : w₁ + w₂ ∈ D (x t) := ⟨w₁, hw₁_mem, w₂, hw₂_mem, rfl⟩
  have hw_norm : ‖w₁ + w₂‖ ≤ r :=
    le_of_tendsto (hw₁_lim.add hw₂_lim).norm (Eventually.of_forall fun k ↦ (hv_sum (φ k)).le)
  have hle_edist : Metric.infEDist (0 : E) (D (x t)) ≤ ENNReal.ofReal r := by
    calc Metric.infEDist (0 : E) (D (x t))
        ≤ edist (0 : E) (w₁ + w₂) := Metric.infEDist_le_edist_of_mem hw_mem
      _ = ENNReal.ofReal ‖w₁ + w₂‖ := by rw [edist_dist, dist_zero_left]
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hw_norm
  exact not_le_of_gt hr_lt_ht hle_edist

/-- Claims 1 and 2 of Theorem `rateundermetric_reg`, factored for reuse across Claims 3 and 4. -/
private lemma rateundermetric_reg_claims12 {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ κ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hκ : 0 < κ)
    (hsub : IsStronglyMetricallySubregularAtWith
      (fun y ↦ {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}) xStar 0 κ) :
    Tendsto x atTop (𝓝 xStar) ∧
      ∃ T > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ v₁ v₂ : ℝ → E,
        (∀ᵐ t ∂(volume.restrict (Ici T)),
          v₁ t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
          v₂ t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t) ∧
          ‖v₁ t + v₂ t‖ ≤ b * ‖deriv x t‖ ∧
          ‖x t - xStar‖ ≤ c * ‖deriv x t‖) := by
  let D : E → Set E := fun y ↦
    {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
      ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}
  obtain ⟨η, hη, hsmr⟩ := isStronglyMetricallySubregularAtWith_implies_forall_mem hκ hsub
  obtain ⟨⟨hxStar_Ω, _, _, _⟩, _, hiso⟩ := asym_behavior_b hstand h_en hxStar
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    refine hiso ⟨η, hη, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hz_ball, hz_om⟩ ↦ ?_,
      fun hzx ↦ by subst hzx; exact ⟨Metric.mem_ball_self hη, hxStar⟩⟩
    have hz_stat := (asym_behavior_b hstand h_en hz_om).1.2.2.2
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := mem_stationaryPoints_iff.1 hz_stat
    have h0D : (0 : E) ∈ D z := ⟨v₁, hv₁, v₂, hv₂, hsum.symm⟩
    have hle := hsmr z hz_ball 0 h0D
    simp only [sub_zero, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  obtain ⟨L_F, U_F, hU_F, hLipF⟩ := isLocallyLipschitzOn_iff.1 hstand.lipF xStar hxStar_Ω
  obtain ⟨r_F, hr_F, hr_F_sub⟩ := Metric.mem_nhds_iff.1 hU_F
  set r : ℝ := min η r_F
  have hr : 0 < r := lt_min hη hr_F
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hx_lim r hr
  set T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right T₀ 1)
  set b : ℝ := (L_F : ℝ) + 1
  have hb_pos : 0 < b := by dsimp [b]; positivity
  set c : ℝ := κ * b
  have hc_pos : 0 < c := mul_pos hκ hb_pos
  rcases (isNewtonSolution_iff.1 (isEnergeticWith_iff.1 h_en).1).2.2 with ⟨v₁, v₂, _, hv_ae⟩
  refine ⟨hx_lim, T, hT_pos, b, hb_pos, c, hc_pos, v₁, v₂, ?_⟩
  have hv_ae_T := ae_restrict_of_ae_restrict_of_subset
    (Ici_subset_Ici.2 hT_pos.le) hv_ae
  filter_upwards [hv_ae_T, ae_restrict_mem measurableSet_Ici] with t ⟨hv₁, hv₂, hgd⟩ ht
  have hxt_r : x t ∈ ball xStar r := by
    rw [Metric.mem_ball]
    exact hT₀ t ((le_max_left T₀ 1).trans ht)
  have hxt_rF : x t ∈ ball xStar r_F := Metric.ball_subset_ball (min_le_right _ _) hxt_r
  have hxt_η : x t ∈ ball xStar η := Metric.ball_subset_ball (min_le_left _ _) hxt_r
  have hnorm_v : ‖v₁ t + v₂ t‖ ≤ b * ‖deriv x t‖ := by
    have h1 := graphicalDerivSingle_norm_le_of_lipschitzOn
      ⟨ball xStar r_F, Metric.isOpen_ball.mem_nhds hxt_rF, hLipF.mono hr_F_sub⟩ hgd
    rw [norm_neg] at h1
    have hle : (L_F : ℝ) * ‖deriv x t‖ ≤ b * ‖deriv x t‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (norm_nonneg _)
    exact h1.trans hle
  have hnorm_x : ‖x t - xStar‖ ≤ c * ‖deriv x t‖ := by
    have h1 := hsmr (x t) hxt_η (v₁ t + v₂ t) ⟨v₁ t, hv₁, v₂ t, hv₂, rfl⟩
    rw [sub_zero] at h1
    calc ‖x t - xStar‖ ≤ κ * ‖v₁ t + v₂ t‖ := h1
      _ ≤ κ * (b * ‖deriv x t‖) := mul_le_mul_of_nonneg_left hnorm_v hκ.le
      _ = c * ‖deriv x t‖ := by dsimp [c]; ring
  exact ⟨hv₁, hv₂, hnorm_v, hnorm_x⟩

/-- **Theorem `rateundermetric_reg` (Claims 1–3)**:
Under the standing assumptions and strong metric subregularity of `∂φ₁ + ∂φ₂` at `(xStar, 0)` with
modulus `κ > 0`, any `ρ`-energetic solution with `xStar ∈ ω(x)` satisfies `x(t) → xStar` as
`t → ∞`, the `L²` objective-descent estimate `σ ∫_s^t ‖x(τ) - xStar‖² dτ ≤ φ(x(s)) - φ(x(t))`,
and the `O(1 / √(t - T))` minimum-distance estimate on `[T, t]`. -/
theorem rateundermetric_reg_base {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ κ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hκ : 0 < κ)
    (hsub : IsStronglyMetricallySubregularAtWith
      (fun y ↦ {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}) xStar 0 κ) :
    Tendsto x atTop (𝓝 xStar) ∧
      ∃ σ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ ν > (0 : ℝ),
        (∀ s t : ℝ, T ≤ s → s ≤ t →
          σ * ∫ τ in s..t, ‖x τ - xStar‖ ^ 2 ≤
            (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal) ∧
        (∀ t : ℝ, T < t → ∃ s ∈ Icc T t,
          (∀ r ∈ Icc T t, ‖x s - xStar‖ ≤ ‖x r - xStar‖) ∧
            ‖x s - xStar‖ ≤ ν / Real.sqrt (t - T)) := by
  obtain ⟨hx_lim, T, hT_pos, _, _, c, hc_pos, _, _, hae_T⟩ :=
    rateundermetric_reg_claims12 hstand h_en hxStar hκ hsub
  have hρ_pos : 0 < ρ := (isEnergeticWith_iff.1 h_en).2.1
  have hcont_x : ContinuousOn x (Ici (0 : ℝ)) :=
    continuousOn_Ici_of_ac' (isNewtonSolution_iff.1 (isEnergeticWith_iff.1 h_en).1).2.1
  have hL2 : IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_norm_deriv_sq_Ici' hstand h_en hxStar
  set A : ℝ := ∫ τ in Ici (0 : ℝ), ‖deriv x τ‖ ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
  set σ : ℝ := ρ / c ^ 2
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  set ν : ℝ := c * Real.sqrt A + 1
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  have hint_c : ∀ s t : ℝ, T ≤ s → s ≤ t →
      ∫ τ in s..t, ‖x τ - xStar‖ ^ 2 ≤ c ^ 2 * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 := by
    intro s t hs hst
    have hs0 : 0 ≤ s := hT_pos.le.trans hs
    have hcont_sq : ContinuousOn (fun τ ↦ ‖x τ - xStar‖ ^ 2) (Icc s t) :=
      ((hcont_x.mono fun τ (hτ : τ ∈ Icc s t) ↦ hs0.trans hτ.1).sub continuousOn_const).norm.pow 2
    have hint1 : IntegrableOn (fun τ ↦ ‖x τ - xStar‖ ^ 2) (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 (hcont_sq.intervalIntegrable_of_Icc hst)
    have hint2 : IntegrableOn (fun τ ↦ c ^ 2 * ‖deriv x τ‖ ^ 2) (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
        ((h_en.intervalIntegrable_norm_deriv_sq hs0 hst).const_mul (c ^ 2))
    have hae_ioc : ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
        ‖x τ - xStar‖ ^ 2 ≤ c ^ 2 * ‖deriv x τ‖ ^ 2 := by
      have hsub_set : Ioc s t ⊆ Ici T := fun τ hτ ↦ hs.trans hτ.1.le
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_set hae_T] with τ hτ
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hτ.2.2.2 2
      rwa [mul_pow] at hsq
    have hmono := MeasureTheory.integral_mono_ae hint1 hint2 hae_ioc
    rw [← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  refine ⟨hx_lim, σ, hσ_pos, T, hT_pos, ν, hν_pos, fun s t hs hst ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hint_c s t hs hst
    have h2 := h_en.integral_le_sub_toReal hstand.ne_bot hstand.dom_x₀ (hT_pos.le.trans hs) hst
    calc σ * ∫ τ in s..t, ‖x τ - xStar‖ ^ 2
        ≤ σ * (c ^ 2 * ∫ τ in s..t, ‖deriv x τ‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hσ_pos.le
      _ = ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 := by dsimp [σ]; field_simp [hc_pos.ne']
      _ ≤ (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal := h2
  · have hcont_n : ContinuousOn (fun r ↦ ‖x r - xStar‖) (Icc T t) :=
      ((hcont_x.mono fun r (hr : r ∈ Icc T t) ↦ hT_pos.le.trans hr.1).sub
        continuousOn_const).norm
    obtain ⟨s, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.le) hcont_n
    refine ⟨s, hs_mem, fun r hr ↦ hs_min hr, ?_⟩
    have hcont_sq : ContinuousOn (fun r ↦ ‖x r - xStar‖ ^ 2) (Icc T t) := hcont_n.pow 2
    have hconst_le : (t - T) * ‖x s - xStar‖ ^ 2 ≤ ∫ τ in T..t, ‖x τ - xStar‖ ^ 2 := by
      have h1 : (t - T) * ‖x s - xStar‖ ^ 2 = ∫ _ in T..t, ‖x s - xStar‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1]
      exact intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
        (hcont_sq.intervalIntegrable_of_Icc ht.le)
        fun r hr ↦ pow_le_pow_left₀ (norm_nonneg _) (hs_min hr) 2
    have htail_le : ∫ τ in T..t, ‖deriv x τ‖ ^ 2 ≤ A := by
      rw [intervalIntegral.integral_of_le ht.le]
      exact setIntegral_mono_set hL2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun τ (hτ : τ ∈ Ioc T t) ↦ hT_pos.le.trans hτ.1.le)
    have hcA_le : c ^ 2 * A ≤ ν ^ 2 := by
      have h1 : c * Real.sqrt A ≤ ν := by dsimp [ν]; linarith
      calc c ^ 2 * A = (c * Real.sqrt A) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA_nn]
        _ ≤ ν ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq_le : ‖x s - xStar‖ ^ 2 ≤ (ν / Real.sqrt (t - T)) ^ 2 := by
      have hdt : 0 < t - T := sub_pos.2 ht
      rw [div_pow, Real.sq_sqrt hdt.le, le_div_iff₀ hdt, mul_comm]
      calc (t - T) * ‖x s - xStar‖ ^ 2
          ≤ ∫ τ in T..t, ‖x τ - xStar‖ ^ 2 := hconst_le
        _ ≤ c ^ 2 * ∫ τ in T..t, ‖deriv x τ‖ ^ 2 := hint_c T t le_rfl ht.le
        _ ≤ c ^ 2 * A := mul_le_mul_of_nonneg_left htail_le (sq_nonneg c)
        _ ≤ ν ^ 2 := hcA_le
    exact le_of_sq_le_sq hsq_le (by positivity)

/-- Exponential decay for a nonnegative antitone function `V` on `[τ, ∞)` satisfying the
differential inequality `β * V s ≤ -deriv V s` a.e. on `(τ, ∞)`. -/
private lemma exp_decay_of_antitoneOn_ae_deriv_le {V : ℝ → ℝ} {τ β : ℝ} (hβ : 0 < β)
    (hV_anti : AntitoneOn V (Ici τ)) (hV_nn : ∀ t ≥ τ, 0 ≤ V t)
    (hdiff : ∀ᵐ s ∂(volume.restrict (Ioi τ)), β * V s ≤ -deriv V s) :
    ∀ t ≥ τ, V t ≤ V τ * Real.exp (-β * (t - τ)) := by
  intro t ht
  by_cases hVt0 : V t = 0
  · rw [hVt0]
    exact mul_nonneg (hV_nn τ le_rfl) (Real.exp_pos _).le
  have hVt_pos : 0 < V t := lt_of_le_of_ne (hV_nn t ht) (Ne.symm hVt0)
  have hV_pos_Icc : ∀ s ∈ Icc τ t, 0 < V s := fun s hs ↦
    lt_of_lt_of_le hVt_pos (hV_anti hs.1 ht hs.2)
  let g : ℝ → ℝ := fun s ↦ Real.log (V s)
  have hg_anti : AntitoneOn g (Icc τ t) := fun u hu v hv huv ↦
    Real.log_le_log (hV_pos_Icc v hv) (hV_anti hu.1 hv.1 huv)
  have h_ae_g : ∀ᵐ s ∂(volume.restrict (Ioc τ t)), β ≤ -deriv g s := by
    have hV_d := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (antitoneOn_ae_hasDerivAt ht (hV_anti.mono Icc_subset_Ici_self))
    have hdiff_ioc : ∀ᵐ s ∂(volume.restrict (Ioc τ t)), β * V s ≤ -deriv V s :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc τ t ⊆ Ioi τ) hdiff
    filter_upwards [hV_d, hdiff_ioc, ae_restrict_mem measurableSet_Ioc] with s hs_d hs_diff hs_mem
    have hVs_pos : 0 < V s := hV_pos_Icc s ⟨hs_mem.1.le, hs_mem.2⟩
    have hgd : HasDerivAt g ((V s)⁻¹ * deriv V s) s :=
      (Real.hasDerivAt_log hVs_pos.ne').comp s hs_d.1
    have hderiv_g : -deriv g s = (V s)⁻¹ * (-deriv V s) := by rw [hgd.deriv]; ring
    rw [hderiv_g]
    calc β = (V s)⁻¹ * (β * V s) := by field_simp [hVs_pos.ne']
      _ ≤ (V s)⁻¹ * (-deriv V s) := mul_le_mul_of_nonneg_left hs_diff (inv_nonneg.2 hVs_pos.le)
  have hmono := MeasureTheory.integral_mono_ae
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (antitoneOn_intervalIntegrable_deriv ht hg_anti).neg)
    h_ae_g
  simp_rw [← intervalIntegral.integral_of_le ht] at hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsub := hmono.trans (antitoneOn_integral_neg_deriv_le_sub ht hg_anti)
  have hlog : Real.log (V t) ≤ Real.log (V τ) + (-β * (t - τ)) := by
    change (t - τ) * β ≤ Real.log (V τ) - Real.log (V t) at hsub
    linarith
  have hexp := Real.exp_le_exp.2 hlog
  rw [Real.exp_log hVt_pos, Real.exp_add, Real.exp_log (hV_pos_Icc τ (left_mem_Icc.2 ht))] at hexp
  exact hexp

/-- **Theorem `rateundermetric_reg` (Claim 4)**:
Under strong metric subregularity of `∂φ₁ + ∂φ₂` at `(xStar, 0)` and weak convexity of either
`φ₁` (with `φ₂ = 0`) or `-φ₂` (with `φ₁ = 0`) around `xStar`, both the objective gap
`φ(x(t)) - φ(xStar)` and the tail integral `∫_t^∞ dist²(0, ∂φ₁(x(s)) + ∂φ₂(x(s))) ds` decay
exponentially for all sufficiently large `t`. -/
theorem rateundermetric_reg_exp {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ κ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hκ : 0 < κ)
    (hsub : IsStronglyMetricallySubregularAtWith
      (fun y ↦ {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}) xStar 0 κ)
    (hcase : (IsWeaklyConvexAround φ₁ xStar ∧ φ₂ = 0) ∨
      (φ₁ = 0 ∧ IsWeaklyConvexAround (fun z ↦ (-φ₂ z : EReal)) xStar)) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ t ≥ τ,
      IntegrableOn (fun s ↦ (Metric.infDist (0 : E)
        {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x s),
          ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x s), v = v₁ + v₂}) ^ 2)
        (Ici t) volume ∧
      γ * ∫ s in Ici t, (Metric.infDist (0 : E)
        {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x s),
          ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x s), v = v₁ + v₂}) ^ 2 ≤
        (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ∧
      (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ≤ α * Real.exp (-β * t) := by
  let D : E → Set E := fun y ↦
    {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
      ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}
  obtain ⟨hx_lim, T, hT_pos, b, hb_pos, c, hc_pos, v₁, v₂, hae_T⟩ :=
    rateundermetric_reg_claims12 hstand h_en hxStar hκ hsub
  obtain ⟨⟨hxStar_Ω, hxStar_bot, hxStar_top, hxStar_stat⟩, _, _⟩ :=
    asym_behavior_b hstand h_en hxStar
  have hρ_pos : 0 < ρ := (isEnergeticWith_iff.1 h_en).2.1
  have hL2 : IntegrableOn (fun s ↦ ‖deriv x s‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_norm_deriv_sq_Ici' hstand h_en hxStar
  obtain ⟨hV_ge, _⟩ := objFun_toReal_ge_and_tendsto' hstand h_en hxStar
  let V : ℝ → ℝ := fun s ↦ (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ xStar).toReal
  have hV_nn : ∀ s ≥ (0 : ℝ), 0 ≤ V s := fun s hs ↦ sub_nonneg.2 (hV_ge s hs)
  have hV_anti : AntitoneOn V (Ici (0 : ℝ)) := fun u hu v hv huv ↦
    sub_le_sub_right (h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀ hu hv huv) _
  have h_ae_en := h_en.ae_mul_norm_deriv_sq_le_neg_deriv_objFun hstand.ne_bot hstand.dom_x₀
  have h_ae_dV : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ρ * ‖deriv x s‖ ^ 2 ≤ -deriv V s := by
    filter_upwards [h_ae_en] with s hs
    have hdV : deriv V s = deriv (fun r ↦ (objFun φ₁ φ₂ (x r)).toReal) s := deriv_sub_const _
    rwa [hdV]
  -- Integrability and tail integral bound for `dist(0, D (x s))²` for all `t ≥ T`.
  have htail_dist : ∀ t ≥ T,
      IntegrableOn (fun s ↦ (Metric.infDist (0 : E) (D (x s))) ^ 2) (Ici t) volume ∧
      (ρ / b ^ 2) * ∫ s in Ici t, (Metric.infDist (0 : E) (D (x s))) ^ 2 ≤ V t := by
    intro t ht
    have ht0 : 0 ≤ t := hT_pos.le.trans ht
    have h_ae_contV : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
        ContinuousAt (fun r ↦ (objFun φ₁ φ₂ (x r)).toReal) s :=
      (antitoneOn_Ici_ae_hasDerivAt
        (h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀)).mono fun _ h ↦
        h.1.continuousAt
    have h_ae_lsc : ∀ᵐ s ∂(volume.restrict (Ici t)),
        LowerSemicontinuousAt (fun r ↦ Metric.infEDist (0 : E) (D (x r))) s := by
      have hsub_oi : Ioi t ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ht0
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oi h_ae_contV,
        ae_restrict_mem measurableSet_Ioi] with s hs_cont hs_gt
      exact lscAt_infEdist_subdiff hstand h_en (ht0.trans_lt hs_gt) hs_cont
    have h_aem_edist : AEMeasurable (fun s ↦ Metric.infEDist (0 : E) (D (x s)))
        (volume.restrict (Ici t)) := aemeasurable_ennreal_of_ae_lsc h_ae_lsc
    have h_aesm_sq : AEStronglyMeasurable (fun s ↦ (Metric.infDist (0 : E) (D (x s))) ^ 2)
        (volume.restrict (Ici t)) := by
      have h1 : AEStronglyMeasurable
          (fun s ↦ ((Metric.infEDist (0 : E) (D (x s))).toReal) ^ 2)
          (volume.restrict (Ici t)) :=
        (h_aem_edist.ennreal_toReal.pow_const 2).aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.2 ht) hae_T] with s _
      simp [Metric.infDist]
    have h_dom_int : IntegrableOn (fun s ↦ b ^ 2 * ‖deriv x s‖ ^ 2) (Ici t) volume :=
      (hL2.mono_set (Ici_subset_Ici.2 ht0)).const_mul (b ^ 2)
    have h_ae_bound : ∀ᵐ s ∂(volume.restrict (Ici t)),
        ‖(Metric.infDist (0 : E) (D (x s))) ^ 2‖ ≤ b ^ 2 * ‖deriv x s‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.2 ht) hae_T] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hd_le : Metric.infDist (0 : E) (D (x s)) ≤ ‖v₁ s + v₂ s‖ := by
        simpa [dist_zero_left] using
          Metric.infDist_le_dist_of_mem (x := (0 : E))
            (show v₁ s + v₂ s ∈ D (x s) from ⟨v₁ s, hs.1, v₂ s, hs.2.1, rfl⟩)
      have hle : Metric.infDist (0 : E) (D (x s)) ≤ b * ‖deriv x s‖ := hd_le.trans hs.2.2.1
      have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hle 2
      rwa [mul_pow] at hsq
    have hint_dist : IntegrableOn (fun s ↦ (Metric.infDist (0 : E) (D (x s))) ^ 2)
        (Ici t) volume := h_dom_int.mono' h_aesm_sq h_ae_bound
    refine ⟨hint_dist, ?_⟩
    have hmono_int : ∫ s in Ici t, (Metric.infDist (0 : E) (D (x s))) ^ 2 ≤
        b ^ 2 * ∫ s in Ici t, ‖deriv x s‖ ^ 2 := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_mono_ae hint_dist h_dom_int ?_
      filter_upwards [h_ae_bound] with s hs
      rwa [Real.norm_of_nonneg (sq_nonneg _)] at hs
    have hint_vel_le : ρ * ∫ s in Ici t, ‖deriv x s‖ ^ 2 ≤ V t := by
      have htend : Tendsto (fun n : ℕ ↦ ∫ s in t..(t + (n : ℝ)), ‖deriv x s‖ ^ 2) atTop
          (𝓝 (∫ s in Ioi t, ‖deriv x s‖ ^ 2)) :=
        intervalIntegral_tendsto_integral_Ioi t
          ((hL2.mono_set (Ici_subset_Ici.2 ht0)).mono_set Ioi_subset_Ici_self)
          (tendsto_atTop_add_const_left atTop t tendsto_natCast_atTop_atTop)
      rw [integral_Ici_eq_integral_Ioi]
      refine le_of_tendsto (htend.const_mul ρ) (Eventually.of_forall fun n ↦ ?_)
      have hn : t ≤ t + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 := h_en.integral_le_sub_toReal hstand.ne_bot hstand.dom_x₀ ht0 hn
      have h2 := hV_ge (t + (n : ℝ)) (ht0.trans hn)
      dsimp [V]
      linarith
    calc (ρ / b ^ 2) * ∫ s in Ici t, (Metric.infDist (0 : E) (D (x s))) ^ 2
        ≤ (ρ / b ^ 2) * (b ^ 2 * ∫ s in Ici t, ‖deriv x s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmono_int (by positivity)
      _ = ρ * ∫ s in Ici t, ‖deriv x s‖ ^ 2 := by field_simp [hb_pos.ne']
      _ ≤ V t := hint_vel_le
  -- Establish differential inequality `β * V s ≤ -deriv V s` a.e. on `(τ, ∞)` in both cases.
  have hex_diff : ∃ β > (0 : ℝ), ∃ τ ≥ T,
      ∀ᵐ s ∂(volume.restrict (Ioi τ)), β * V s ≤ -deriv V s := by
    rcases hcase with ⟨hwc₁, rfl⟩ | ⟨rfl, hwc₂⟩
    · obtain ⟨σ_wc, hσ_nn, hwc₁'⟩ := isWeaklyConvexAround_iff.1 hwc₁
      obtain ⟨δ, hδ, hsubg⟩ :=
        subgradient_ineq_of_isWeaklyConvexAroundWith hstand.ne_bot hstand.lsc₁ hwc₁'
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hx_lim δ hδ
      set τ : ℝ := max T T₁
      have hτ_ge_T : T ≤ τ := le_max_left T T₁
      have hτ_pos : 0 < τ := lt_of_lt_of_le hT_pos hτ_ge_T
      set g₁ : ℝ := (b * c + σ_wc * c ^ 2 / 2) / ρ
      have hg₁_pos : 0 < g₁ := by dsimp [g₁]; positivity
      refine ⟨g₁⁻¹, inv_pos.2 hg₁_pos, τ, hτ_ge_T, ?_⟩
      have hae_τ := ae_restrict_of_ae_restrict_of_subset
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hτ_ge_T)) hae_T
      have hdV_τ := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ_pos.le) h_ae_dV
      filter_upwards [hae_τ, hdV_τ, ae_restrict_mem measurableSet_Ioi] with s hs hs_dV hs_gt
      have hs0 : 0 ≤ s := hτ_pos.le.trans hs_gt.le
      have hxs_ball : x s ∈ ball xStar δ := by
        rw [Metric.mem_ball]; exact hT₁ s ((le_max_right T T₁).trans hs_gt.le)
      have hv₂_zero : v₂ s = 0 := by
        have hv₂' := hs.2.1
        rw [VariationalAnalysis.clarkeGradSubdiff_zero] at hv₂'
        exact mem_singleton_iff.1 hv₂'
      have hvs_norm : ‖v₁ s‖ ≤ b * ‖deriv x s‖ := by
        simpa [hv₂_zero] using hs.2.2.1
      have hineq := hsubg (x s) hxs_ball (v₁ s) hs.1 xStar (Metric.mem_ball_self hδ)
      have hφ₁_xStar_top : φ₁ xStar ≠ ⊤ := objFun_ne_top_iff.1 hxStar_top
      have hφ₁_xStar_bot : φ₁ xStar ≠ ⊥ := hstand.ne_bot xStar
      rw [← EReal.coe_toReal hφ₁_xStar_top hφ₁_xStar_bot, EReal.coe_le_coe_iff] at hineq
      have hobj_eq : ∀ y, objFun φ₁ (0 : E → ℝ) y = φ₁ y := fun y ↦ by
        simp
      have hVs_eq : V s = (φ₁ (x s)).toReal - (φ₁ xStar).toReal := by
        dsimp [V]; rw [hobj_eq, hobj_eq]
      have hinner_le : -⟪v₁ s, xStar - x s⟫_ℝ ≤ ‖v₁ s‖ * ‖x s - xStar‖ := by
        rw [← inner_neg_right, neg_sub]
        exact real_inner_le_norm (v₁ s) (x s - xStar)
      have hVs_le : V s ≤ (b * c + σ_wc * c ^ 2 / 2) * ‖deriv x s‖ ^ 2 := by
        have h1 : V s ≤ ‖v₁ s‖ * ‖x s - xStar‖ + (σ_wc / 2) * ‖x s - xStar‖ ^ 2 := by
          rw [hVs_eq, norm_sub_rev xStar (x s)] at *
          linarith
        have h2 : ‖v₁ s‖ * ‖x s - xStar‖ ≤ (b * c) * ‖deriv x s‖ ^ 2 := by
          calc ‖v₁ s‖ * ‖x s - xStar‖
              ≤ (b * ‖deriv x s‖) * (c * ‖deriv x s‖) :=
                mul_le_mul hvs_norm hs.2.2.2 (norm_nonneg _) (by positivity)
            _ = (b * c) * ‖deriv x s‖ ^ 2 := by ring
        have h3 : (σ_wc / 2) * ‖x s - xStar‖ ^ 2 ≤ (σ_wc * c ^ 2 / 2) * ‖deriv x s‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hs.2.2.2 2
          rw [mul_pow] at hsq
          nlinarith
        linarith
      have hmul : g₁⁻¹ * V s ≤ ρ * ‖deriv x s‖ ^ 2 := by
        rw [inv_mul_le_iff₀ hg₁_pos]
        have h_eq : g₁ * (ρ * ‖deriv x s‖ ^ 2) =
            (b * c + σ_wc * c ^ 2 / 2) * ‖deriv x s‖ ^ 2 := by
          dsimp [g₁]; field_simp [hρ_pos.ne']
        linarith
      exact hmul.trans hs_dV
    · obtain ⟨σ_wc, hσ_nn, hwc₂'⟩ := isWeaklyConvexAround_iff.1 hwc₂
      have hlip₂_xStar : VariationalAnalysis.IsLocallyLipschitzAt φ₂ xStar :=
        isLocallyLipschitzOn_real_iff_forall.1 hstand.lip₂ xStar hxStar_Ω
      have h0_φ₂ : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ xStar := by
        obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := mem_stationaryPoints_iff.1 hxStar_stat
        have hu₁0 : u₁ = 0 := by
          have hfun : (0 : E → EReal) = fun z ↦ (((0 : E → ℝ) z : ℝ) : EReal) := rfl
          have hlip0 : VariationalAnalysis.IsLocallyLipschitzAt (0 : E → ℝ) xStar :=
            isLocallyLipschitzOn_real_iff_forall.1
              (isLocallyLipschitzOn_iff.2 fun y _ ↦ ⟨0, Set.univ, Filter.univ_mem,
                LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩) xStar (Set.mem_univ _)
          rw [hfun, VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip0,
            VariationalAnalysis.clarkeGradSubdiff_zero] at hu₁
          exact mem_singleton_iff.1 hu₁
        have hu₂0 : u₂ = 0 := by simpa [hu₁0] using hsum
        rwa [← hu₂0]
      obtain ⟨δ, hδ, hquad⟩ :=
        sub_le_quad_of_neg_isWeaklyConvexAroundWith hlip₂_xStar h0_φ₂ hwc₂'
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.1 hx_lim δ hδ
      set τ : ℝ := max T T₂
      have hτ_ge_T : T ≤ τ := le_max_left T T₂
      have hτ_pos : 0 < τ := lt_of_lt_of_le hT_pos hτ_ge_T
      set g₂ : ℝ := ((σ_wc + 1) * c ^ 2) / (2 * ρ)
      have hg₂_pos : 0 < g₂ := by dsimp [g₂]; positivity
      refine ⟨g₂⁻¹, inv_pos.2 hg₂_pos, τ, hτ_ge_T, ?_⟩
      have hae_τ := ae_restrict_of_ae_restrict_of_subset
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hτ_ge_T)) hae_T
      have hdV_τ := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ_pos.le) h_ae_dV
      filter_upwards [hae_τ, hdV_τ, ae_restrict_mem measurableSet_Ioi] with s hs hs_dV hs_gt
      have hxs_ball : x s ∈ ball xStar δ := by
        rw [Metric.mem_ball]; exact hT₂ s ((le_max_right T T₂).trans hs_gt.le)
      have hobj0 : ∀ y, (objFun (0 : E → EReal) φ₂ y).toReal = φ₂ y := fun y ↦ by
        simp
      have hVs_le : V s ≤ ((σ_wc + 1) * c ^ 2 / 2) * ‖deriv x s‖ ^ 2 := by
        have h1 : V s ≤ (σ_wc / 2) * ‖x s - xStar‖ ^ 2 := by
          dsimp [V]; rw [hobj0, hobj0]; exact hquad (x s) hxs_ball
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hs.2.2.2 2
        rw [mul_pow] at hsq
        nlinarith [sq_nonneg ‖x s - xStar‖]
      have hmul : g₂⁻¹ * V s ≤ ρ * ‖deriv x s‖ ^ 2 := by
        rw [inv_mul_le_iff₀ hg₂_pos]
        have h1 : g₂ * (ρ * ‖deriv x s‖ ^ 2) =
            ((σ_wc + 1) * c ^ 2 / 2) * ‖deriv x s‖ ^ 2 := by
          dsimp [g₂]; field_simp [hρ_pos.ne']
        linarith
      exact hmul.trans hs_dV
  obtain ⟨β, hβ_pos, τ, hτ_ge_T, hdiff⟩ := hex_diff
  have hτ_pos : 0 < τ := lt_of_lt_of_le hT_pos hτ_ge_T
  set α : ℝ := V τ * Real.exp (β * τ) + 1
  have hα_pos : 0 < α := by
    have hVτ_nn : 0 ≤ V τ := hV_nn τ hτ_pos.le
    dsimp [α]; positivity
  set γ : ℝ := ρ / b ^ 2
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hexp_decay := exp_decay_of_antitoneOn_ae_deriv_le hβ_pos
    (hV_anti.mono (Ici_subset_Ici.2 hτ_pos.le))
    (fun t ht ↦ hV_nn t (hτ_pos.le.trans ht)) hdiff
  refine ⟨α, hα_pos, β, hβ_pos, γ, hγ_pos, τ, hτ_pos, fun t ht ↦ ?_⟩
  obtain ⟨hint_t, hle_t⟩ := htail_dist t (hτ_ge_T.trans ht)
  refine ⟨hint_t, hle_t, ?_⟩
  have h1 := hexp_decay t ht
  have hexp_eq : Real.exp (-β * (t - τ)) = Real.exp (β * τ) * Real.exp (-β * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq, ← mul_assoc] at h1
  have h2 : V τ * Real.exp (β * τ) ≤ α := by dsimp [α]; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)

/-- **Theorem `rateundermetric_reg` (combined statement)**:
Combines Claims 1–3 (`rateundermetric_reg_base`), Claim 4 (`rateundermetric_reg_exp`), and the
exponential trajectory convergence rate in Case `(i)` when `φ₁` is `σ`-weakly convex around
`xStar` with `σ < κ⁻¹`. -/
theorem rateundermetric_reg {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ κ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hκ : 0 < κ)
    (hsub : IsStronglyMetricallySubregularAtWith
      (fun y ↦ {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}) xStar 0 κ) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∃ σ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ ν > (0 : ℝ),
        (∀ s t : ℝ, T ≤ s → s ≤ t →
          σ * ∫ τ in s..t, ‖x τ - xStar‖ ^ 2 ≤
            (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal) ∧
        (∀ t : ℝ, T < t → ∃ s ∈ Icc T t,
          (∀ r ∈ Icc T t, ‖x s - xStar‖ ≤ ‖x r - xStar‖) ∧
            ‖x s - xStar‖ ≤ ν / Real.sqrt (t - T))) ∧
      (((IsWeaklyConvexAround φ₁ xStar ∧ φ₂ = 0) ∨
        (φ₁ = 0 ∧ IsWeaklyConvexAround (fun z ↦ (-φ₂ z : EReal)) xStar)) →
        ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ t ≥ τ,
          IntegrableOn (fun s ↦ (Metric.infDist (0 : E)
            {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x s),
              ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x s), v = v₁ + v₂}) ^ 2)
            (Ici t) volume ∧
          γ * ∫ s in Ici t, (Metric.infDist (0 : E)
            {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x s),
              ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x s), v = v₁ + v₂}) ^ 2 ≤
            (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ∧
          (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ≤ α * Real.exp (-β * t)) ∧
      (∀ σ : ℝ, σ < κ⁻¹ → IsWeaklyConvexAroundWith σ φ₁ xStar → φ₂ = 0 →
        ∃ αHat > (0 : ℝ), ∃ βHat > (0 : ℝ), ∃ τHat > (0 : ℝ), ∀ t ≥ τHat,
          ‖x t - xStar‖ ≤ αHat * Real.exp (-βHat * t)) := by
  obtain ⟨hx_lim, hbase⟩ := rateundermetric_reg_base hstand h_en hxStar hκ hsub
  refine ⟨hx_lim, hbase, fun hcase ↦ rateundermetric_reg_exp hstand h_en hxStar hκ hsub hcase,
    fun σ hσκ hwc hφ₂ ↦ ?_⟩
  subst hφ₂
  have hwc_ar : IsWeaklyConvexAround φ₁ xStar :=
    isWeaklyConvexAround_iff.2 ⟨max σ 0, le_max_right σ 0,
      isWeaklyConvexAroundWith_mono (le_max_left σ 0) hwc⟩
  obtain ⟨α, hα_pos, β, hβ_pos, _, _, τ, hτ_pos, hexp⟩ :=
    rateundermetric_reg_exp hstand h_en hxStar hκ hsub (Or.inl ⟨hwc_ar, rfl⟩)
  have hD_eq : (fun y ↦ {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
      ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff (0 : E → ℝ) y, v = v₁ + v₂}) =
      VariationalAnalysis.innerErealClarkeSubdiff φ₁ := by
    funext y; ext v
    simp [VariationalAnalysis.clarkeGradSubdiff_zero]
  rw [hD_eq] at hsub
  have h0_sub : (0 : E) ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ xStar :=
    (isStronglyMetricallySubregularAtWith_iff.1 hsub).1
  have hφ₁_top : φ₁ xStar ≠ ⊤ :=
    objFun_ne_top_iff.1 (asym_behavior_b hstand h_en hxStar).1.2.2.1
  obtain ⟨γ', hγ'_pos, δ', hδ'_pos, hqg⟩ :=
    quadratic_growth_of_stronglyMetricallySubregular_of_weaklyConvex
      hstand.ne_bot hstand.lsc₁ hφ₁_top h0_sub hκ hsub hwc hσκ
  obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.1 hx_lim δ' hδ'_pos
  set τHat : ℝ := max τ T'
  have hτHat_pos : 0 < τHat := lt_of_lt_of_le hτ_pos (le_max_left τ T')
  set αHat : ℝ := Real.sqrt (α / γ')
  have hαHat_pos : 0 < αHat := Real.sqrt_pos.2 (div_pos hα_pos hγ'_pos)
  set βHat : ℝ := β / 2
  have hβHat_pos : 0 < βHat := half_pos hβ_pos
  refine ⟨αHat, hαHat_pos, βHat, hβHat_pos, τHat, hτHat_pos, fun t ht ↦ ?_⟩
  have hxt_cb : x t ∈ closedBall xStar δ' := by
    rw [Metric.mem_closedBall]
    exact (hT' t ((le_max_right τ T').trans ht)).le
  have hqg_t := hqg (x t) hxt_cb
  have hφ₁_xt_top : φ₁ (x t) ≠ ⊤ :=
    objFun_ne_top_iff.1 (h_en.objFun_ne_top hstand.dom_x₀ (hτHat_pos.le.trans ht))
  rw [← EReal.coe_toReal hφ₁_xt_top (hstand.ne_bot (x t)), EReal.coe_le_coe_iff] at hqg_t
  have hV_le := (hexp t ((le_max_left τ T').trans ht)).2.2
  have hobj_eq : ∀ y, (objFun φ₁ (0 : E → ℝ) y).toReal = (φ₁ y).toReal := fun y ↦ by
    simp
  rw [hobj_eq, hobj_eq] at hV_le
  have hsq : ‖x t - xStar‖ ^ 2 ≤ (αHat * Real.exp (-βHat * t)) ^ 2 := by
    have h1 : γ' * ‖x t - xStar‖ ^ 2 ≤ α * Real.exp (-β * t) := by linarith
    have h2 : ‖x t - xStar‖ ^ 2 ≤ (α / γ') * Real.exp (-β * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ'_pos, mul_comm]; exact h1
    have hrhs : (αHat * Real.exp (-βHat * t)) ^ 2 = (α / γ') * Real.exp (-β * t) := by
      rw [mul_pow, Real.sq_sqrt (div_pos hα_pos hγ'_pos).le, ← Real.exp_nat_mul]
      congr 2; dsimp [βHat]; ring
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg hαHat_pos.le (Real.exp_pos _).le)

end MetricSubregularityRates

end Papers.arxiv_2412_05952
