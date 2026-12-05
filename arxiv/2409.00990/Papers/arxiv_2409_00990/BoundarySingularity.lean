module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2409_00990.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Boundary Singularity, Optimality of Regularity, and Semiconductor Relaxation Effect

This module establishes the boundary singularity of interior subsonic steady-state solutions to the
one-dimensional isothermal semiconductor Euler–Poisson equations with sonic boundary conditions,
proves the sharpness of the `C^{1/2}[0, 1]` Hölder and `W^{1, p}(0, 1)` (`1 ≤ p < 2`) Sobolev
regularity exponents, and characterizes the semiconductor relaxation-time transition at the left
sonic boundary `x = 0`, from Sections 1 and 3 of Siying Li, Ming Mei, Kaijun Zhang, and Guojing
Zhang, `arXiv:2409.00990v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».derivWithin_transformedPotential_one_neg`,
  `Papers.«arxiv-2409.00990».hasDerivAt_density_of_one_lt`,
  `Papers.«arxiv-2409.00990».contDiffAt_density_of_one_lt`,
  `Papers.«arxiv-2409.00990».right_boundary_singularity`: strict negativity `w_x(1) < 0` for every
  relaxation time `τ > 0`, interior `C¹` regularity where `ρ > 1`, and two-sided square-root
  density and inverse-square-root derivative asymptotics near the right sonic boundary `x = 1`.
* `Papers.«arxiv-2409.00990».not_holderOnWith_density_of_half_lt`,
  `Papers.«arxiv-2409.00990».not_exists_holderSpace_density_of_half_lt`,
  `Papers.«arxiv-2409.00990».not_holderOnWith_derivWithin_transformedPotential_of_half_lt`,
  `Papers.«arxiv-2409.00990».not_exists_holderSpace_derivWithin_transformedPotential_of_half_lt`:
  optimality of the Hölder exponent `1 / 2` (`ρ ∉ C^ν[0, 1]` and `w ∉ C^{1, ν}[0, 1]` for every
  `ν > 1 / 2`).
* `Papers.«arxiv-2409.00990».not_exists_w1p_density_of_two_le`,
  `Papers.«arxiv-2409.00990».not_exists_wkp_two_transformedPotential_of_two_le`: optimality of the
  Sobolev integrability threshold `p < 2` (`ρ ∉ W^{1, κ}(0, 1)` and `w ∉ W^{2, κ}(0, 1)` for every
  `κ ≥ 2`, including `κ = ∞`).
* `Papers.«arxiv-2409.00990».largeRelaxationThreshold`,
  `Papers.«arxiv-2409.00990».derivWithin_transformedPotential_zero_pos`,
  `Papers.«arxiv-2409.00990».left_boundary_singularity_of_large_relaxation`: explicit large-`τ`
  threshold above which `w_x(0) > 0` and `ρ` develops a two-sided square-root boundary singularity
  at the left sonic endpoint `x = 0`.
* `Papers.«arxiv-2409.00990».smallRelaxationThreshold`,
  `Papers.«arxiv-2409.00990».density_sub_one_le_linear_of_small_relaxation`,
  `Papers.«arxiv-2409.00990».derivWithin_transformedPotential_zero_eq_zero_of_small_relaxation`,
  `Papers.«arxiv-2409.00990».not_left_sqrt_singularity_of_small_relaxation`: explicit small-`τ`
  regime in which comparison against `w̄(x) = F(1 + b̄ x)` yields `ρ(x) - 1 ≤ b̄ x`, `w_x(0) = 0`,
  and absence of any square-root lower singularity at `x = 0`.

## Source correspondence

* Lemma 3.1 (`\label{le1}`, `\eqref{eq55}`): `derivWithin_transformedPotential_one_neg`.
* Lemma 1.1 (`\label{le4}`, `\eqref{y3}`), Theorem 1.1 Bullet 3a (`\label{th1}`), and Section 3
  (`\eqref{eq56}`–`\eqref{eq58}`): `right_boundary_singularity`.
* Theorem 1.1 Bullet 2 (`\label{th1}`) and Section 3 (`\eqref{eq59}`–`\eqref{eq61}`):
  `not_holderOnWith_density_of_half_lt`, `not_exists_holderSpace_density_of_half_lt`,
  `not_holderOnWith_derivWithin_transformedPotential_of_half_lt`,
  `not_exists_holderSpace_derivWithin_transformedPotential_of_half_lt`,
  `not_exists_w1p_density_of_two_le`, `not_exists_wkp_two_transformedPotential_of_two_le`.
* Lemma 3.2 (`\label{le2}`, `\eqref{eq62}`–`\eqref{eq66}`):
  `largeRelaxationThreshold`, `largeRelaxationThreshold_def`, `largeRelaxationThreshold_pos`,
  `derivWithin_transformedPotential_zero_pos`.
* Theorem 1.1 Bullet 3b (`\label{th1}`, left-endpoint singularity for `τ ≫ 1` and contrast for
  `τ ≪ 1`): `left_boundary_singularity_of_large_relaxation`, `smallRelaxationThreshold`,
  `smallRelaxationThreshold_def`, `smallRelaxationThreshold_pos`,
  `density_sub_one_le_linear_of_small_relaxation`,
  `derivWithin_transformedPotential_zero_eq_zero_of_small_relaxation`,
  `not_left_sqrt_singularity_of_small_relaxation`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_00990

local instance instIsFiniteMeasureIooBoundary {a d : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a d, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Right-Endpoint Slope Sign and Square-Root Singularity (`x = 1`) -/

private theorem derivWithin_transformedPotential_one_nonpos {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) 1 ≤ 0 := by
  by_contra hpos
  replace hpos : 0 < derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) 1 := not_le.mp hpos
  obtain ⟨hρ1, _, hρ_one, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hdw_cont := (contDiffOn_transformedPotential hτ hb2 hsol).continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdw_cont 1 (right_mem_Icc.2 zero_le_one)).eventually (isOpen_Ioi.mem_nhds hpos))
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hw_cont : ContinuousOn (transformedPotential ρ) (Icc (1 - δ) 1) :=
    hsol.isTransformedWeakSolution.continuousOn.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (transformedPotential ρ)
    (derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1)) (by linarith : 1 - δ < 1) hw_cont
    fun y hy ↦ by
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
      rw [derivWithin_transformedPotential hτ hb2 hsol (Ioo_subset_Icc_self hy01)]
      exact hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hy01
  have hz_pos : 0 < derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) z := hr_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hz.2]), neg_sub]
    linarith [hz.1, (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)],
    ⟨by linarith [hz.1], hz.2.le⟩⟩
  have hw1 : transformedPotential ρ 1 = 1 / 2 := by simp [hρ_one]
  have hw_ge : 1 / 2 ≤ transformedPotential ρ (1 - δ) := by
    rw [transformedPotential_apply]
    exact half_le_potentialF (hρ1 (1 - δ) ⟨by linarith, by linarith⟩)
  linarith [div_nonpos_of_nonpos_of_nonneg
    (by linarith : transformedPotential ρ 1 - transformedPotential ρ (1 - δ) ≤ 0)
    (by linarith : 0 ≤ 1 - (1 - δ))]

private theorem derivWithin_transformedPotential_zero_nonneg {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    0 ≤ derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) 0 := by
  by_contra hneg
  replace hneg : derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) 0 < 0 := not_le.mp hneg
  obtain ⟨hρ1, hρ_zero, _, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hdw_cont := (contDiffOn_transformedPotential hτ hb2 hsol).continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdw_cont 0 (left_mem_Icc.2 zero_le_one)).eventually (isOpen_Iio.mem_nhds hneg))
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hw_cont : ContinuousOn (transformedPotential ρ) (Icc 0 δ) :=
    hsol.isTransformedWeakSolution.continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith)⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (transformedPotential ρ)
    (derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1)) hδ_pos hw_cont fun y hy ↦ by
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (by linarith)⟩
      rw [derivWithin_transformedPotential hτ hb2 hsol (Ioo_subset_Icc_self hy01)]
      exact hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hy01
  have hz_neg : derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) z < 0 := hr_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
    linarith [hz.2, (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)],
    ⟨hz.1.le, hz.2.le.trans (by linarith)⟩⟩
  have hw0 : transformedPotential ρ 0 = 1 / 2 := by simp [hρ_zero]
  have hw_ge : 1 / 2 ≤ transformedPotential ρ δ := by
    rw [transformedPotential_apply]
    exact half_le_potentialF (hρ1 δ ⟨hδ_pos.le, by linarith⟩)
  linarith [div_nonneg (by linarith : 0 ≤ transformedPotential ρ δ - transformedPotential ρ 0)
    (by linarith : 0 ≤ δ - 0)]

private theorem intervalIntegral_rho_sub_b_le {b ρ : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1)) {a d k : ℝ}
    (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ 1)
    (hρ_le : ∀ s ∈ Ioo a d, ρ s ≤ k + dopingLower b) :
    ∫ s in a..d, (ρ s - b s) ≤ k * (d - a) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  have hρ_mem : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hρ_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg_int01 : IntegrableOn (fun s ↦ ρ s - b s) (Ioo (0 : ℝ) 1) volume :=
    (hρ_mem.sub hb2).integrable Fact.out
  have hg_int : IntegrableOn (fun s ↦ ρ s - b s) (Ioo a d) volume :=
    hg_int01.mono_set fun s hs ↦ ⟨ha.trans_lt hs.1, hs.2.trans_le hd⟩
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ k) (Ioo a d) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hae : ∀ᵐ s ∂volume.restrict (Ioo a d), ρ s - b s ≤ k := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_dopingLower_le hb)]
      with s hbs hs_mem
    linarith [hbs ⟨ha.trans_lt hs_mem.1, hs_mem.2.trans_le hd⟩, hρ_le s hs_mem]
  rw [intervalIntegral.integral_of_le had, integral_Ioc_eq_integral_Ioo]
  calc ∫ s in Ioo a d, (ρ s - b s)
      ≤ ∫ _ in Ioo a d, k := setIntegral_mono_ae_restrict hg_int hconst_int hae
    _ = k * (d - a) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.2 had), mul_comm]

/-- For every positive relaxation time `τ > 0` and subsonic doping profile `b ∈ L^∞(0, 1)` with
`1 < dopingLower b`, the transformed potential `w = F(ρ)` of an interior subsonic weak solution `ρ`
has strictly negative left-hand derivative at the right sonic boundary `x = 1`. -/
theorem derivWithin_transformedPotential_one_neg {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) 1 < 0 := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := hsol.continuousOn
  obtain ⟨hρ1, _, hρ_one, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  refine lt_of_le_of_ne (derivWithin_transformedPotential_one_nonpos hτ hb2 hsol) fun hzero ↦ ?_
  have hdw1_eq := derivWithin_transformedPotential hτ hb2 hsol (right_mem_Icc.2 zero_le_one)
  have hE1 : electricFieldFun τ b ρ 1 = 1 / τ := by
    rw [hzero, hρ_one, mul_one] at hdw1_eq; linarith
  set c : ℝ := (dopingLower b - 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have h1c : ρ 1 < 1 + c := by rw [hρ_one]; linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hρ_cont 1 (right_mem_Icc.2 zero_le_one)).eventually (isOpen_Iio.mem_nhds h1c))
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hρ_le_c : ∀ x ∈ Icc (1 - δ) 1, ρ x ≤ 1 + c := fun x hx ↦
    (hr_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hx.2]), neg_sub]
      linarith [hx.1, (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)],
      ⟨by linarith [hx.1], hx.2⟩⟩).le
  have hw_cont : ContinuousOn (transformedPotential ρ) (Icc (1 - δ / 2) 1) :=
    hsol.isTransformedWeakSolution.continuousOn.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (transformedPotential ρ)
    (fun y ↦ electricFieldFun τ b ρ y - 1 / (τ * ρ y)) (by linarith : 1 - δ / 2 < 1) hw_cont
    fun y hy ↦ hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol ⟨by linarith [hy.1], hy.2⟩
  have hz_icc : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], hz.2.le⟩
  have hE_diff := electricFieldFun_sub_eq_integral hb2 hsol hz_icc (right_mem_Icc.2 zero_le_one)
  rw [hE1] at hE_diff
  have hint_bound : ∫ s in z..1, (ρ s - b s) ≤ -c * (1 - z) :=
    intervalIntegral_rho_sub_b_le hb hρ_cont hz_icc.1 hz.2.le le_rfl fun s hs ↦ by
      have hs_δ := hρ_le_c s ⟨by linarith [hs.1, hz.1], hs.2.le⟩
      dsimp [c] at hs_δ ⊢; linarith
  have htau_ge : 0 ≤ 1 / τ - 1 / (τ * ρ z) := by
    have hρz := hρ1 z hz_icc
    linarith [div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith : τ ≤ τ * ρ z)]
  have hw_one : transformedPotential ρ 1 = 1 / 2 := by simp [hρ_one]
  have hw_ge : 1 / 2 ≤ transformedPotential ρ (1 - δ / 2) := by
    rw [transformedPotential_apply]
    exact half_le_potentialF (hρ1 (1 - δ / 2) ⟨by linarith, by linarith⟩)
  linarith [mul_pos hc_pos (sub_pos.2 hz.2),
    div_nonpos_of_nonpos_of_nonneg
      (by linarith : transformedPotential ρ 1 - transformedPotential ρ (1 - δ / 2) ≤ 0)
      (by linarith : 0 ≤ 1 - (1 - δ / 2))]

/-- At any interior point `x ∈ (0, 1)` where `1 < ρ(x)`, an interior subsonic weak solution `ρ` is
classically differentiable with derivative `(ρ(x)³ / ((ρ(x) + 1)(ρ(x) - 1))) w_x(x)`. -/
theorem hasDerivAt_density_of_one_lt {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hρx : 1 < ρ x) :
    HasDerivAt ρ
      (ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) *
        derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) x) x := by
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hw_gt : 1 / 2 < transformedPotential ρ x := by
    rw [transformedPotential_apply]; exact (half_lt_potentialF_iff (hρ1 x hxicc)).2 hρx
  have hinv_x : potentialInv (transformedPotential ρ x) = ρ x := by
    rw [transformedPotential_apply]; exact potentialInv_potentialF (hρ1 x hxicc)
  have hd_inv : HasDerivAt potentialInv (ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)))
      (transformedPotential ρ x) := by simpa only [hinv_x] using hasDerivAt_potentialInv hw_gt
  have hd_w : HasDerivAt (transformedPotential ρ)
      (derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) x) x := by
    rw [derivWithin_transformedPotential hτ hb2 hsol hxicc]
    exact hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hx
  have heq : ρ =ᶠ[𝓝 x] (potentialInv ∘ transformedPotential ρ) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    simp [Function.comp, potentialInv_potentialF (hρ1 y hy)]
  exact (hd_inv.comp x hd_w).congr_of_eventuallyEq heq

/-- At any interior point `x ∈ (0, 1)` where `1 < ρ(x)`, an interior subsonic weak solution `ρ` is
locally `C¹`. -/
theorem contDiffAt_density_of_one_lt {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hρx : 1 < ρ x) :
    ContDiffAt ℝ 1 ρ x := by
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hw_gt : 1 / 2 < transformedPotential ρ x := by
    rw [transformedPotential_apply]
    exact (half_lt_potentialF_iff (hρ1 x (Ioo_subset_Icc_self hx))).2 hρx
  have hcd_w := (contDiffOn_transformedPotential hτ hb2 hsol).contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have heq : ρ =ᶠ[𝓝 x] (potentialInv ∘ transformedPotential ρ) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    simp [Function.comp, potentialInv_potentialF (hρ1 y hy)]
  exact ((contDiffAt_potentialInv hw_gt).comp x hcd_w).congr_of_eventuallyEq heq

private theorem sing_constants_lt {B C₁ C₂ : ℝ}
    (hB : 1 < B) (hC₁ : 0 < C₁) (hC₁₂ : C₁ < C₂) :
    let B₁ := Real.sqrt C₁
    let B₂ := Real.sqrt (2 * B ^ 3 / (B + 1) * C₂)
    let B₃ := B ^ 3 * C₂ / (2 * B₁)
    let B₄ := C₁ / ((B + 1) * B₂)
    0 < B₁ ∧ B₁ < B₂ ∧ 0 < B₄ ∧ B₄ < B₃ := by
  intro B₁ B₂ B₃ B₄
  have hB3_gt : B + 1 < 2 * B ^ 3 := by
    have hsq : 1 < B ^ 2 := by nlinarith
    have hcube : B < B ^ 3 := by nlinarith
    linarith [one_lt_pow₀ hB (by norm_num : 3 ≠ 0)]
  have hratio_gt1 : 1 < 2 * B ^ 3 / (B + 1) := (one_lt_div (by positivity)).2 hB3_gt
  have hB₁_pos : 0 < B₁ := Real.sqrt_pos.2 hC₁
  have hC₂_pos : 0 < C₂ := hC₁.trans hC₁₂
  have hB₁_lt_B₂ : B₁ < B₂ := Real.sqrt_lt_sqrt hC₁.le
    (by linarith [mul_lt_mul_of_pos_right hratio_gt1 hC₂_pos])
  have hB₂_pos : 0 < B₂ := hB₁_pos.trans hB₁_lt_B₂
  refine ⟨hB₁_pos, hB₁_lt_B₂, by dsimp [B₄]; positivity, ?_⟩
  dsimp [B₃, B₄]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hnum_lt : C₁ < B ^ 3 * C₂ := by
    linarith [mul_lt_mul_of_pos_right (one_lt_pow₀ hB (by norm_num : 3 ≠ 0)) hC₂_pos]
  exact mul_lt_mul'' hnum_lt (mul_lt_mul'' (by linarith) hB₁_lt_B₂ (by positivity) hB₁_pos.le)
    hC₁.le (by positivity)

private theorem sing_density_bounds_of_linear_potential {B C₁ C₂ r wVal t : ℝ}
    (hB : 1 < B) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hr_ge : 1 ≤ r) (hw_eq : wVal = potentialF r)
    (hw_ge : 1 / 2 ≤ wVal) (hw_le : wVal ≤ potentialF B)
    (hw_l : C₁ * t ≤ wVal - 1 / 2) (hw_u : wVal - 1 / 2 ≤ C₂ * t) :
    Real.sqrt C₁ * t ^ (1 / 2 : ℝ) ≤ r - 1 ∧
      r - 1 ≤ Real.sqrt (2 * B ^ 3 / (B + 1) * C₂) * t ^ (1 / 2 : ℝ) := by
  have hinv : potentialInv wVal = r := by rw [hw_eq]; exact potentialInv_potentialF hr_ge
  rw [← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_⟩
  · calc Real.sqrt C₁ * Real.sqrt t
        = Real.sqrt (C₁ * t) := (Real.sqrt_mul hC₁.le t).symm
      _ ≤ Real.sqrt (wVal - 1 / 2) := Real.sqrt_le_sqrt hw_l
      _ ≤ potentialInv wVal - 1 := sqrt_sub_half_le_potentialInv_sub_one hw_ge
      _ = r - 1 := by rw [hinv]
  · calc r - 1
        = potentialInv wVal - 1 := by rw [hinv]
      _ ≤ Real.sqrt (2 * B ^ 3 / (B + 1)) * Real.sqrt (wVal - 1 / 2) :=
          potentialInv_sub_one_le_sqrt hw_ge hB.le hw_le
      _ ≤ Real.sqrt (2 * B ^ 3 / (B + 1)) * Real.sqrt (C₂ * t) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_u) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * B ^ 3 / (B + 1) * C₂) * Real.sqrt t := by
          rw [Real.sqrt_mul hC₂.le t, Real.sqrt_mul (by positivity) C₂, mul_assoc]

private theorem sing_deriv_bounds_of_density_bounds {B C₁ C₂ B₁ B₂ r s t : ℝ}
    (hB : 1 < B) (hC₁ : 0 < C₁) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hr_ge1 : 1 ≤ r) (hr_leB : r ≤ B) (ht_pos : 0 < t)
    (hr_low : B₁ * t ^ (1 / 2 : ℝ) ≤ r - 1) (hr_upp : r - 1 ≤ B₂ * t ^ (1 / 2 : ℝ))
    (hs_low : C₁ ≤ s) (hs_upp : s ≤ C₂) :
    (C₁ / ((B + 1) * B₂)) * t ^ (-(1 / 2 : ℝ)) ≤ r ^ 3 / ((r + 1) * (r - 1)) * s ∧
      r ^ 3 / ((r + 1) * (r - 1)) * s ≤ (B ^ 3 * C₂ / (2 * B₁)) * t ^ (-(1 / 2 : ℝ)) := by
  have hrpow_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have hr_sub_pos : 0 < r - 1 := lt_of_lt_of_le (mul_pos hB₁ hrpow_pos) hr_low
  have hs_nn : 0 ≤ s := hC₁.le.trans hs_low
  have hC₂_pos : 0 < C₂ := hC₁.trans_le (hs_low.trans hs_upp)
  rw [Real.rpow_neg ht_pos.le (1 / 2)]
  constructor
  · have hnum : 1 * C₁ ≤ r ^ 3 * s :=
      mul_le_mul (one_le_pow₀ hr_ge1) hs_low hC₁.le (by positivity)
    have hden : (r + 1) * (r - 1) ≤ (B + 1) * (B₂ * t ^ (1 / 2 : ℝ)) :=
      mul_le_mul (by linarith) hr_upp hr_sub_pos.le (by positivity)
    rw [← show (1 * C₁) / ((B + 1) * (B₂ * t ^ (1 / 2 : ℝ))) =
      (C₁ / ((B + 1) * B₂)) * (t ^ (1 / 2 : ℝ))⁻¹ by
        have := hB₂.ne'; have := hrpow_pos.ne'; have : B + 1 ≠ 0 := (by positivity); field_simp]
    exact (div_le_div₀ (mul_nonneg (by positivity) hs_nn) hnum (by positivity) hden).trans_eq
      (by ring)
  · have hnum : r ^ 3 * s ≤ B ^ 3 * C₂ :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hr_leB 3) hs_upp hs_nn (by positivity)
    have hden : 2 * (B₁ * t ^ (1 / 2 : ℝ)) ≤ (r + 1) * (r - 1) :=
      mul_le_mul (by linarith) hr_low (by positivity) (by positivity)
    rw [← show (B ^ 3 * C₂) / (2 * (B₁ * t ^ (1 / 2 : ℝ))) =
      (B ^ 3 * C₂ / (2 * B₁)) * (t ^ (1 / 2 : ℝ))⁻¹ by
        have := hB₁.ne'; have := hrpow_pos.ne'; field_simp, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-- **Right-endpoint boundary singularity**: for every relaxation time `τ > 0` and subsonic doping
profile `b ∈ L^∞(0, 1)` with `1 < dopingLower b`, any interior subsonic weak solution `ρ` exhibits a
two-sided `(1 - x)^{1/2}` cusp and a two-sided `-(1 - x)^{-1/2}` derivative blow-up near the right
sonic boundary `x = 1`. -/
theorem right_boundary_singularity {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₁ B₂ B₃ B₄ : ℝ,
      0 < B₁ ∧ B₁ < B₂ ∧ 0 < B₄ ∧ B₄ < B₃ ∧
      (∀ x ∈ Set.Icc (1 - δ₁) 1,
        B₁ * (1 - x) ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * (1 - x) ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Set.Ico (1 - δ₁) 1,
        -B₃ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ deriv ρ x ∧
          deriv ρ x ≤ -B₄ * (1 - x) ^ (-(1 / 2 : ℝ))) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  set w := transformedPotential ρ
  set dw := derivWithin w (Icc (0 : ℝ) 1)
  have hdw1_neg : dw 1 < 0 := derivWithin_transformedPotential_one_neg hτ hb hsub hsol
  set C₁ : ℝ := -dw 1 / 2
  set C₂ : ℝ := 2 * (-dw 1)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
  have hC₁₂ : C₁ < C₂ := by dsimp [C₁, C₂]; linarith
  have hdw_cont : ContinuousOn dw (Icc (0 : ℝ) 1) :=
    (contDiffOn_transformedPotential hτ hb2 hsol).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hmem_one : dw 1 ∈ Ioo (-C₂) (-C₁) := by dsimp [C₁, C₂]; constructor <;> linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdw_cont 1 (right_mem_Icc.2 zero_le_one)).eventually (isOpen_Ioo.mem_nhds hmem_one))
  set δ₁ : ℝ := min (r / 2) (1 / 2)
  have hδ₁_mem : δ₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hdw_bounds : ∀ x ∈ Icc (1 - δ₁) 1, -C₂ ≤ dw x ∧ dw x ≤ -C₁ := fun x hx ↦ by
    have hioo := hr_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hx.2]), neg_sub]
      linarith [hx.1, (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)],
      ⟨by linarith [hx.1, hδ₁_mem.2], hx.2⟩⟩
    exact ⟨hioo.1.le, hioo.2.le⟩
  obtain ⟨_, _, hρ_one, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hw_one : w 1 = 1 / 2 := by simp [w, hρ_one]
  have hw_linear : ∀ x ∈ Icc (1 - δ₁) 1,
      C₁ * (1 - x) ≤ w x - 1 / 2 ∧ w x - 1 / 2 ≤ C₂ * (1 - x) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · simp [hw_one]
    · have hw_cont : ContinuousOn w (Icc x 1) :=
        hsol.isTransformedWeakSolution.continuousOn.mono fun y hy ↦
          ⟨by linarith [hx.1, hy.1, hδ₁_mem.2], hy.2⟩
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w dw hx_lt hw_cont fun y hy ↦ by
        have hy_ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hy.1, hδ₁_mem.2], hy.2⟩
        dsimp only [dw, w]
        rw [derivWithin_transformedPotential hτ hb2 hsol (Ioo_subset_Icc_self hy_ioo)]
        exact hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hy_ioo
      obtain ⟨hz_low, hz_upp⟩ := hdw_bounds z ⟨hx.1.trans hz.1.le, hz.2.le⟩
      rw [hw_one] at hslope
      have hpos : 0 < 1 - x := sub_pos.2 hx_lt
      have heq_w : w x - 1 / 2 = -dw z * (1 - x) := by
        have := (eq_div_iff hpos.ne').1 hslope; linarith
      rw [heq_w]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hpos.le,
        mul_le_mul_of_nonneg_right (by linarith) hpos.le⟩
  set B : ℝ := dopingUpper b
  have hB : 1 < B := one_lt_dopingUpper hb hsub
  set B₁ : ℝ := Real.sqrt C₁
  set B₂ : ℝ := Real.sqrt (2 * B ^ 3 / (B + 1) * C₂)
  set B₃ : ℝ := B ^ 3 * C₂ / (2 * B₁)
  set B₄ : ℝ := C₁ / ((B + 1) * B₂)
  obtain ⟨hB₁_pos, hB₁₂, hB₄_pos, hB₄₃⟩ := sing_constants_lt hB hC₁_pos hC₁₂
  have hρ_sing : ∀ x ∈ Icc (1 - δ₁) 1,
      B₁ * (1 - x) ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * (1 - x) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hxicc : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ₁_mem.2], hx.2⟩
    obtain ⟨hρ_ge, _⟩ := hsol.bounds hτ hb hsub x hxicc
    obtain ⟨hw_ge, hw_le⟩ := hsol.transformedPotential_bounds hτ hb hsub x hxicc
    obtain ⟨hw_l, hw_u⟩ := hw_linear x hx
    exact sing_density_bounds_of_linear_potential hB hC₁_pos (hC₁_pos.trans hC₁₂) hρ_ge
      (transformedPotential_apply ρ x) hw_ge hw_le hw_l hw_u
  refine ⟨δ₁, hδ₁_mem, B₁, B₂, B₃, B₄, hB₁_pos, hB₁₂, hB₄_pos, hB₄₃, hρ_sing, ?_⟩
  intro x hx
  have hx_icc_δ : x ∈ Icc (1 - δ₁) 1 := ⟨hx.1, hx.2.le⟩
  have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ₁_mem.2], hx.2⟩
  have h1x_pos : 0 < 1 - x := sub_pos.2 hx.2
  obtain ⟨hρ_low, hρ_upp⟩ := hρ_sing x hx_icc_δ
  have hρ_gt1 : 1 < ρ x := by linarith [mul_pos hB₁_pos (Real.rpow_pos_of_pos h1x_pos (1 / 2 : ℝ))]
  obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx_ioo)
  obtain ⟨hdw_low, hdw_upp⟩ := hdw_bounds x hx_icc_δ
  have hderiv_eq : deriv ρ x = ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * dw x :=
    (hasDerivAt_density_of_one_lt hτ hb2 hsol hx_ioo hρ_gt1).deriv
  obtain ⟨h1, h2⟩ := sing_deriv_bounds_of_density_bounds hB hC₁_pos hB₁_pos (hB₁_pos.trans hB₁₂)
    hρ_ge1 hρ_leB h1x_pos hρ_low hρ_upp
    (show C₁ ≤ -dw x by linarith) (show -dw x ≤ C₂ by linarith)
  rw [hderiv_eq]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Optimality of Hölder (`ν > 1 / 2`) and Sobolev (`κ ≥ 2`) Regularity -/

private theorem not_holderOnWith_of_rpow_half_lower_bound {δ B₁ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hB₁ : 0 < B₁) {g : ℝ → ℝ}
    (hlower : ∀ x ∈ Icc (1 - δ) 1, B₁ * (1 - x) ^ (1 / 2 : ℝ) ≤ |g x - g 1|)
    {ν : ℝ≥0} (hν : (1 / 2 : ℝ≥0) < ν) {K : ℝ≥0}
    (hK : HolderOnWith K ν g (Icc (0 : ℝ) 1)) : False := by
  have hν_real : (1 / 2 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  set α : ℝ := (ν : ℝ) - 1 / 2
  have hα_pos : 0 < α := sub_pos.2 hν_real
  set q : ℝ := B₁ / (2 * ((K : ℝ) + 1))
  have hq_pos : 0 < q := by dsimp [q]; positivity
  set t : ℝ := min (δ / 2) (q ^ (1 / α))
  have ht_pos : 0 < t := lt_min (half_pos hδ.1) (Real.rpow_pos_of_pos hq_pos _)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ.1)
  set x : ℝ := 1 - t
  have hx_δ : x ∈ Icc (1 - δ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x]; linarith [hδ.2], hx_δ.2⟩
  have hlow := hlower x hx_δ
  rw [show 1 - x = t by dsimp [x]; ring] at hlow
  have hupp := hK.dist_le hx_icc (right_mem_Icc.2 zero_le_one)
  rw [Real.dist_eq, Real.dist_eq, show |x - 1| = t by
    dsimp [x]; rw [show 1 - t - 1 = -t by ring, abs_neg, abs_of_pos ht_pos]] at hupp
  have hcomb : B₁ * t ^ (1 / 2 : ℝ) ≤ (K : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ α) := by
    have hsplit : t ^ (ν : ℝ) = t ^ (1 / 2 : ℝ) * t ^ α := by
      rw [← Real.rpow_add ht_pos, show (1 / 2 : ℝ) + α = (ν : ℝ) by dsimp [α]; ring]
    rw [← hsplit]; exact hlow.trans hupp
  have hB₁_le : B₁ ≤ (K : ℝ) * t ^ α :=
    le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ))
  have ht_α_le : t ^ α ≤ q := by
    calc t ^ α ≤ (q ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hα_pos.le
      _ = q ^ ((1 / α) * α) := (Real.rpow_mul hq_pos.le _ _).symm
      _ = q := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hK_lt : (K : ℝ) * t ^ α ≤ B₁ / 2 := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
    calc (K : ℝ) * t ^ α ≤ ((K : ℝ) + 1) * q :=
          mul_le_mul (by linarith) ht_α_le (Real.rpow_nonneg ht_pos.le _) (by positivity)
      _ = B₁ / 2 := by dsimp [q]; field_simp
  linarith

/-- **Optimality of `C^{1/2}[0, 1]` Hölder regularity for `ρ`**: for every `ν > 1 / 2`, an interior
subsonic weak solution `ρ` does not satisfy a `ν`-Hölder condition on `[0, 1]`. -/
theorem not_holderOnWith_density_of_half_lt {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {ν : ℝ≥0} (hν : (1 / 2 : ℝ≥0) < ν) :
    ¬ ∃ K : ℝ≥0, HolderOnWith K ν ρ (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨K, hK⟩
  obtain ⟨hρ1, _, hρ_one, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  obtain ⟨δ₁, hδ₁, B₁, _, _, _, hB₁_pos, _, _, _, hρ_sing, _⟩ :=
    right_boundary_singularity hτ hb hsub hsol
  refine not_holderOnWith_of_rpow_half_lower_bound hδ₁ hB₁_pos (fun x hx ↦ ?_) hν hK
  rw [hρ_one, abs_of_nonneg (sub_nonneg.2 (hρ1 x ⟨by linarith [hx.1, hδ₁.2], hx.2⟩))]
  exact (hρ_sing x hx).1

/-- **Non-membership in `TauCeti.HolderSpace ν (Set.Icc 0 1) ℝ` for `ν > 1 / 2`**: no interior
subsonic weak solution `ρ` admits a representative in the Banach Hölder space `C^ν([0, 1])` for any
exponent `ν > 1 / 2`. -/
theorem not_exists_holderSpace_density_of_half_lt {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {ν : ℝ≥0} (hν : (1 / 2 : ℝ≥0) < ν) :
    ¬ ∃ R : TauCeti.HolderSpace ν (Set.Icc (0 : ℝ) 1) ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, R t = ρ t.1 := by
  rintro ⟨R, hR⟩
  refine not_holderOnWith_density_of_half_lt hτ hb hsub hsol hν
    ⟨nnHolderNorm ν (R : Icc (0 : ℝ) 1 → ℝ), fun x hx y hy ↦ ?_⟩
  have h := R.holderWith ⟨x, hx⟩ ⟨y, hy⟩
  rwa [hR ⟨x, hx⟩, hR ⟨y, hy⟩, Subtype.edist_mk_mk] at h

/-- **Optimality of `C^{1, 1/2}[0, 1]` Hölder regularity for `w = F(ρ)`**: for every `ν > 1 / 2`,
the derivative `derivWithin (transformedPotential ρ) (Set.Icc 0 1)` is not `ν`-Hölder continuous on
`[0, 1]`. -/
theorem not_holderOnWith_derivWithin_transformedPotential_of_half_lt {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {ν : ℝ≥0} (hν : (1 / 2 : ℝ≥0) < ν) :
    ¬ ∃ K : ℝ≥0, HolderOnWith K ν
      (derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨K, hK⟩
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  obtain ⟨_, _, hρ_one, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  obtain ⟨δ₁, hδ₁, B₁, _, _, _, hB₁_pos, _, _, _, hρ_sing, _⟩ :=
    right_boundary_singularity hτ hb hsub hsol
  have hB : 1 < dopingUpper b := one_lt_dopingUpper hb hsub
  set B : ℝ := dopingUpper b
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hE_lip := lipschitzOnWith_electricFieldFun hτ hb hsub hsol
  set δ₂ : ℝ := min δ₁ ((B₁ / (2 * τ * B ^ 2)) ^ 2)
  have hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hδ₁.1 (by positivity), (min_le_left _ _).trans_lt hδ₁.2⟩
  refine not_holderOnWith_of_rpow_half_lower_bound hδ₂
    (by positivity : 0 < B₁ / (2 * τ * B)) (fun x hx ↦ ?_) hν hK
  have hx_δ₁ : x ∈ Icc (1 - δ₁) 1 :=
    ⟨by linarith [hx.1, min_le_left δ₁ ((B₁ / (2 * τ * B ^ 2)) ^ 2)], hx.2⟩
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ₂.2], hx.2⟩
  have h1_icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [derivWithin_transformedPotential hτ hb2 hsol hx_icc,
    derivWithin_transformedPotential hτ hb2 hsol h1_icc, hρ_one, mul_one]
  obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x hx_icc
  have h1x_nonneg : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hdr_low : B₁ / (τ * B) * (1 - x) ^ (1 / 2 : ℝ) ≤ 1 / τ - 1 / (τ * ρ x) := by
    have hρ_pos : 0 < ρ x := zero_lt_one.trans_le hρ_ge1
    rw [show 1 / τ - 1 / (τ * ρ x) = (ρ x - 1) / (τ * ρ x) by field_simp]
    calc B₁ / (τ * B) * (1 - x) ^ (1 / 2 : ℝ)
        = (B₁ * (1 - x) ^ (1 / 2 : ℝ)) / (τ * B) := by ring
      _ ≤ (ρ x - 1) / (τ * B) := div_le_div_of_nonneg_right (hρ_sing x hx_δ₁).1 (by positivity)
      _ ≤ (ρ x - 1) / (τ * ρ x) := div_le_div_of_nonneg_left (sub_nonneg.2 hρ_ge1)
          (mul_pos hτ hρ_pos) (mul_le_mul_of_nonneg_left hρ_leB hτ.le)
  have hE_upp : |electricFieldFun τ b ρ x - electricFieldFun τ b ρ 1| ≤
      B₁ / (2 * τ * B) * (1 - x) ^ (1 / 2 : ℝ) := by
    have hd := hE_lip.dist_le_mul x hx_icc 1 h1_icc
    rw [Real.coe_toNNReal B hB_pos.le, Real.dist_eq, Real.dist_eq,
      show |x - 1| = 1 - x by rw [abs_of_nonpos (by linarith [hx.2])]; ring] at hd
    have hsqrt_le : (1 - x) ^ (1 / 2 : ℝ) ≤ B₁ / (2 * τ * B ^ 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt (by linarith [hx.1, min_le_right δ₁ ((B₁ / (2 * τ * B ^ 2)) ^ 2)]))
        |>.trans_eq (Real.sqrt_sq (by positivity))
    calc |electricFieldFun τ b ρ x - electricFieldFun τ b ρ 1|
        ≤ B * (1 - x) := hd
      _ = B * (1 - x) ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt h1x_nonneg]
      _ ≤ B * (B₁ / (2 * τ * B ^ 2)) * (1 - x) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hB_pos.le)
            (Real.rpow_nonneg h1x_nonneg _)
      _ = B₁ / (2 * τ * B) * (1 - x) ^ (1 / 2 : ℝ) := by field_simp
  rw [show (electricFieldFun τ b ρ x - 1 / (τ * ρ x)) - (electricFieldFun τ b ρ 1 - 1 / τ) =
      (1 / τ - 1 / (τ * ρ x)) + (electricFieldFun τ b ρ x - electricFieldFun τ b ρ 1) by ring]
  have hhalf_sub : B₁ / (τ * B) * (1 - x) ^ (1 / 2 : ℝ) -
      B₁ / (2 * τ * B) * (1 - x) ^ (1 / 2 : ℝ) =
      B₁ / (2 * τ * B) * (1 - x) ^ (1 / 2 : ℝ) := by ring
  linarith [neg_abs_le (electricFieldFun τ b ρ x - electricFieldFun τ b ρ 1),
    le_abs_self ((1 / τ - 1 / (τ * ρ x)) + (electricFieldFun τ b ρ x - electricFieldFun τ b ρ 1))]

/-- **Non-membership of `w_x` in `TauCeti.HolderSpace ν (Set.Icc 0 1) ℝ` for `ν > 1 / 2`**:
the derivative `derivWithin (transformedPotential ρ) (Set.Icc 0 1)` does not belong to `C^ν([0, 1])`
for any `ν > 1 / 2`. -/
theorem not_exists_holderSpace_derivWithin_transformedPotential_of_half_lt {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {ν : ℝ≥0} (hν : (1 / 2 : ℝ≥0) < ν) :
    ¬ ∃ Wx : TauCeti.HolderSpace ν (Set.Icc (0 : ℝ) 1) ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1,
        Wx t = derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) t.1 := by
  rintro ⟨Wx, hWx⟩
  refine not_holderOnWith_derivWithin_transformedPotential_of_half_lt hτ hb hsub hsol hν
    ⟨nnHolderNorm ν (Wx : Icc (0 : ℝ) 1 → ℝ), fun x hx y hy ↦ ?_⟩
  have h := Wx.holderWith ⟨x, hx⟩ ⟨y, hy⟩
  rwa [hWx ⟨x, hx⟩, hWx ⟨y, hy⟩, Subtype.edist_mk_mk] at h

private theorem not_integrableOn_of_ae_rpow_neg_half_le {δ c : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun x ↦ (g x) ^ 2) (Ioo (0 : ℝ) 1) volume)
    (hge : ∀ᵐ x ∂volume, x ∈ Ioo (1 - δ) 1 → c * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ |g x|) :
    False := by
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, (g x) ^ 2
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  set L : ℝ := M / c ^ 2 + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  set ε : ℝ := δ * Real.exp (-L)
  have hε_pos : 0 < ε := mul_pos hδ.1 (Real.exp_pos _)
  have hε_lt_δ : ε < δ := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by linarith : -L < 0)) hδ.1
  have hab : 1 - δ ≤ 1 - ε := by linarith
  have hsub_01 : Ioo (1 - δ) (1 - ε) ⊆ Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1, hδ.2], by linarith [hx.2]⟩
  have hint_upper : ∫ x in Ioo (1 - δ) (1 - ε), (g x) ^ 2 ≤ M :=
    setIntegral_mono_set hg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub_01)
  let prim : ℝ → ℝ := fun x ↦ -c ^ 2 * Real.log (1 - x)
  have hprim_deriv : ∀ x ∈ uIcc (1 - δ) (1 - ε), HasDerivAt prim (c ^ 2 * (1 - x)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hlog := (Real.hasDerivAt_log (by linarith [hx.2] : 1 - x ≠ 0)).comp x
      ((hasDerivAt_id x).const_sub 1)
    exact (hlog.const_mul (-c ^ 2)).congr_deriv (by ring)
  have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ c ^ 2 * (1 - x)⁻¹) volume (1 - δ) (1 - ε) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun x hx ↦ by dsimp; linarith [hx.2])).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim_deriv hinv_ii
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc
  have hprim_diff : prim (1 - ε) - prim (1 - δ) = M + c ^ 2 := by
    dsimp [prim, ε]
    rw [show 1 - (1 - δ * Real.exp (-L)) = δ * Real.exp (-L) by ring,
      show 1 - (1 - δ) = δ by ring, Real.log_mul hδ.1.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [L]; field_simp; ring
  rw [hprim_diff] at hftc
  have hinv_int : IntegrableOn (fun x : ℝ ↦ c ^ 2 * (1 - x)⁻¹) (Ioo (1 - δ) (1 - ε)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hinv_ii
  have hae_sq : ∀ᵐ x ∂volume.restrict (Ioo (1 - δ) (1 - ε)),
      c ^ 2 * (1 - x)⁻¹ ≤ (g x) ^ 2 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hge] with x hx hmem
    have h1x_pos : 0 < 1 - x := by linarith [hmem.2]
    have hsq_le : (c * (1 - x) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ |g x| ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hx ⟨hmem.1, by linarith [hmem.2]⟩) 2
    rwa [sq_abs, mul_pow, ← Real.rpow_natCast ((1 - x) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul h1x_pos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one] at hsq_le
  have hint_lower : M + c ^ 2 ≤ ∫ x in Ioo (1 - δ) (1 - ε), (g x) ^ 2 := by
    rw [← hftc]
    exact setIntegral_mono_ae_restrict hinv_int (hg.mono_set hsub_01) hae_sq
  linarith [sq_pos_of_pos hc]

/-- **Optimality of `W^{1, p}(0, 1)` Sobolev regularity for `ρ`**: for every exponent `κ ≥ 2`
(including `κ = ⊤`), no interior subsonic weak solution `ρ` belongs to `W^{1, κ}(0, 1)`. -/
theorem not_exists_w1p_density_of_two_le {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {κ : ℝ≥0∞} [Fact (1 ≤ κ)] (hκ : 2 ≤ κ) :
    ¬ ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ κ,
      (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ := by
  rintro ⟨R, hR_ae⟩
  obtain ⟨δ₁, hδ₁, _, _, _, B₄, _, _, hB₄_pos, _, _, hderiv_ρ⟩ :=
    right_boundary_singularity hτ hb hsub hsol
  let rMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ ρ t.1, hsol.continuousOn.domRestrict⟩
  have hR_rep : TauCeti.W1p.intervalRepresentativeL zero_lt_one R = rMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one R rMap).2
    filter_upwards [hR_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; exact hx
  have hgrad_mem2 : MemLp (TauCeti.W1p.gradient R) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp (TauCeti.W1p.gradient R)).mono_exponent hκ
  have hgrad_sq_int : IntegrableOn (fun x ↦ (TauCeti.W1p.gradient R x) ^ 2)
      (Ioo (0 : ℝ) 1) volume :=
    (hgrad_mem2.integrable_mul hgrad_mem2).congr (Eventually.of_forall fun x ↦ by simp [sq])
  refine not_integrableOn_of_ae_rpow_neg_half_le hδ₁ hB₄_pos hgrad_sq_int ?_
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one R] with x hx hmem
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1, hδ₁.2], hmem.2⟩
  have hx_uIoc : x ∈ uIoc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact ⟨hx01.1, hx01.2.le⟩
  have hloc_eq : ρ =ᶠ[𝓝 x] fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one R
      (projIcc 0 1 zero_le_one t) := by
    filter_upwards [Ioo_mem_nhds hx01.1 hx01.2] with t ht
    rw [hR_rep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]; rfl
  rw [((hx hx_uIoc).congr_of_eventuallyEq hloc_eq).deriv.symm]
  have hupp := (hderiv_ρ x ⟨hmem.1.le, hmem.2⟩).2
  exact (by linarith : B₄ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ -deriv ρ x).trans (neg_le_abs _)

/-- **Optimality of `W^{2, p}(0, 1)` Sobolev regularity for `w = F(ρ)`**: for every exponent
`κ ≥ 2` (including `κ = ⊤`), the transformed potential `transformedPotential ρ` does not belong to
`W^{2, κ}(0, 1)`. -/
theorem not_exists_wkp_two_transformedPotential_of_two_le {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {κ : ℝ≥0∞} [Fact (1 ≤ κ)] (hκ : 2 ≤ κ) :
    ¬ ∃ W₂ : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ κ 2,
      (TauCeti.Wkp.value 2 W₂ : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        transformedPotential ρ := by
  rintro ⟨W₂, hW₂_ae⟩
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  obtain ⟨E, hE, -⟩ := existsUnique_sonicSubsonicPair_of_solution hb2 hsol
  obtain ⟨δ₁, hδ₁, B₁, _, _, B₄, hB₁_pos, _, hB₄_pos, _, hρ_sing, hderiv_ρ⟩ :=
    right_boundary_singularity hτ hb hsub hsol
  set B : ℝ := dopingUpper b
  have hB : 1 < B := one_lt_dopingUpper hb hsub
  let wMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ transformedPotential ρ t.1, hsol.isTransformedWeakSolution.continuousOn.domRestrict⟩
  have hlo_rep : TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 W₂) = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ wMap).2
    rw [TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hW₂_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; exact hx
  let D₁ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ κ :=
    TauCeti.Wkp.derivW1pL 0 1 κ W₂
  have hpt_ident : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / (τ * ρ t) =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one E (projIcc 0 1 zero_le_one t) -
        TauCeti.W1p.intervalRepresentativeL zero_lt_one D₁ (projIcc 0 1 zero_le_one t) := by
    intro t ht
    have hticc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hloc_w : transformedPotential ρ =ᶠ[𝓝 t] fun s ↦ TauCeti.W1p.intervalRepresentativeL
        zero_lt_one (TauCeti.Wkp.lowerOrder 1 W₂) (projIcc 0 1 zero_le_one s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hlo_rep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]; rfl
    have hD₁_val : TauCeti.W1p.intervalRepresentativeL zero_lt_one D₁ ⟨t, hticc⟩ =
        electricFieldFun τ b ρ t - 1 / (τ * ρ t) := by
      rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one W₂]
      exact ((TauCeti.Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one W₂
        ht).congr_of_eventuallyEq hloc_w).unique
          (hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol ht)
    rw [projIcc_of_mem zero_le_one hticc, ← electricFieldFun_eq_intervalRepresentativeL hE hticc,
      hD₁_val]
    ring
  let g : ℝ → ℝ := fun x ↦ TauCeti.W1p.gradient E x - TauCeti.W1p.gradient D₁ x
  have hg_mem2 : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp (TauCeti.W1p.gradient E)).sub ((Lp.memLp (TauCeti.W1p.gradient D₁)).mono_exponent hκ)
  have hg_sq_int : IntegrableOn (fun x ↦ (g x) ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hg_mem2.integrable_mul hg_mem2).congr (Eventually.of_forall fun x ↦ by simp [sq])
  refine not_integrableOn_of_ae_rpow_neg_half_le hδ₁
    (by positivity : 0 < B₄ / (τ * B ^ 2)) hg_sq_int ?_
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one E,
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one D₁] with x hEx hDx hmem
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1, hδ₁.2], hmem.2⟩
  have hx_uIoc : x ∈ uIoc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact ⟨hx01.1, hx01.2.le⟩
  have h1x_pos : 0 < 1 - x := sub_pos.2 hmem.2
  have hρ_gt1 : 1 < ρ x := by
    have := (hρ_sing x ⟨hmem.1.le, hmem.2.le⟩).1
    linarith [mul_pos hB₁_pos (Real.rpow_pos_of_pos h1x_pos (1 / 2 : ℝ))]
  have hd_ρ := (hasDerivAt_density_of_one_lt hτ hb2 hsol hx01 hρ_gt1).differentiableAt.hasDerivAt
  have hd_inv : HasDerivAt (fun t ↦ 1 / (τ * ρ t)) (-deriv ρ x / (τ * ρ x ^ 2)) x := by
    have hne : τ * ρ x ≠ 0 := (mul_pos hτ (zero_lt_one.trans hρ_gt1)).ne'
    refine ((hd_ρ.const_mul τ).inv hne).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [one_div]) |>.congr_deriv ?_
    have : ρ x ≠ 0 := (zero_lt_one.trans hρ_gt1).ne'
    field_simp
  have hloc_diff : (fun t ↦ 1 / (τ * ρ t)) =ᶠ[𝓝 x] fun t ↦
      TauCeti.W1p.intervalRepresentativeL zero_lt_one E (projIcc 0 1 zero_le_one t) -
        TauCeti.W1p.intervalRepresentativeL zero_lt_one D₁ (projIcc 0 1 zero_le_one t) := by
    filter_upwards [Ioo_mem_nhds hx01.1 hx01.2] with t ht using hpt_ident t ht
  have hgx_eq : g x = -deriv ρ x / (τ * ρ x ^ 2) :=
    (((hEx hx_uIoc).fun_sub (hDx hx_uIoc)).congr_of_eventuallyEq hloc_diff).unique hd_inv
  obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx01)
  have hneg_d : B₄ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ -deriv ρ x := by
    linarith [(hderiv_ρ x ⟨hmem.1.le, hmem.2⟩).2]
  have hneg_d_nn : 0 ≤ -deriv ρ x :=
    (by positivity : 0 ≤ B₄ * (1 - x) ^ (-(1 / 2 : ℝ))).trans hneg_d
  have hden_le : τ * ρ x ^ 2 ≤ τ * B ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_leB 2) hτ.le
  rw [hgx_eq]
  calc B₄ / (τ * B ^ 2) * (1 - x) ^ (-(1 / 2 : ℝ))
      = (B₄ * (1 - x) ^ (-(1 / 2 : ℝ))) / (τ * B ^ 2) := by ring
    _ ≤ (-deriv ρ x) / (τ * B ^ 2) := div_le_div_of_nonneg_right hneg_d (by positivity)
    _ ≤ (-deriv ρ x) / (τ * ρ x ^ 2) :=
        div_le_div_of_nonneg_left hneg_d_nn
          (mul_pos hτ (sq_pos_of_pos (zero_lt_one.trans_le hρ_ge1))) hden_le
    _ ≤ |-deriv ρ x / (τ * ρ x ^ 2)| := le_abs_self _

/-! ### 3. Semiconductor Relaxation Effect at the Left Sonic Boundary (`x = 0`) -/

/-- Explicit large-relaxation threshold above which the semiconductor relaxation term fails to
suppress the sonic singularity at the left endpoint `x = 0`. -/
def largeRelaxationThreshold (bLower : ℝ) : ℝ :=
  max (1 / (potentialF (1 + (bLower - 1) / 4) - 1 / 2)) (16 / (bLower - 1))

/-- Unfolding identity for `largeRelaxationThreshold`. -/
theorem largeRelaxationThreshold_def (bLower : ℝ) :
    largeRelaxationThreshold bLower =
      max (1 / (potentialF (1 + (bLower - 1) / 4) - 1 / 2)) (16 / (bLower - 1)) := by rfl

/-- For any subsonic lower doping bound `1 < bLower`, `largeRelaxationThreshold bLower` is strictly
positive. -/
theorem largeRelaxationThreshold_pos {bLower : ℝ} (hsub : 1 < bLower) :
    0 < largeRelaxationThreshold bLower := by
  rw [largeRelaxationThreshold]
  exact lt_of_lt_of_le (div_pos (by norm_num) (sub_pos.2 hsub)) (le_max_right _ _)

/-- For any subsonic doping profile `b ∈ L^∞(0, 1)` (`1 < dopingLower b`) and sufficiently large
relaxation time `τ ≥ largeRelaxationThreshold (dopingLower b)`, the transformed potential
`w = F(ρ)` of an interior subsonic weak solution satisfies `w_x(0) > 0`. -/
theorem derivWithin_transformedPotential_zero_pos {τ : ℝ} {b ρ : ℝ → ℝ}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b)
    (hτ : largeRelaxationThreshold (dopingLower b) ≤ τ)
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    0 < derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) 0 := by
  have hτ_pos : 0 < τ := (largeRelaxationThreshold_pos hsub).trans_le hτ
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := hsol.continuousOn
  obtain ⟨hρ1, hρ_zero, hρ_one, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  set w := transformedPotential ρ
  set dw := derivWithin w (Icc (0 : ℝ) 1)
  have hw_zero : w 0 = 1 / 2 := by simp [w, hρ_zero]
  have hw_one : w 1 = 1 / 2 := by simp [w, hρ_one]
  refine lt_of_le_of_ne (derivWithin_transformedPotential_zero_nonneg hτ_pos hb2 hsol)
    fun hzero_rev ↦ ?_
  have hdw0_eq := derivWithin_transformedPotential hτ_pos hb2 hsol (left_mem_Icc.2 zero_le_one)
  have hE0 : electricFieldFun τ b ρ 0 = 1 / τ := by
    change dw 0 = _ at hdw0_eq; rw [← hzero_rev, hρ_zero, mul_one] at hdw0_eq; linarith
  set c : ℝ := (dopingLower b - 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hF_c2_pos : 0 < potentialF (1 + c / 2) - 1 / 2 :=
    sub_pos.2 ((half_lt_potentialF_iff (by linarith)).2 (by linarith))
  have hτ_F : 1 / τ ≤ potentialF (1 + c / 2) - 1 / 2 := by
    have h1 : 1 / (potentialF (1 + c / 2) - 1 / 2) ≤ τ := by
      rw [← show 1 + (dopingLower b - 1) / 4 = 1 + c / 2 by dsimp [c]; ring]
      exact (le_max_left _ _).trans hτ
    exact (div_le_iff₀ hτ_pos).2 ((div_le_iff₀ hF_c2_pos).1 h1 |>.trans_eq (mul_comm _ _))
  have hτ_c : 1 / τ ≤ c / 8 := by
    have h2 : 8 / c ≤ τ := by
      have : dopingLower b - 1 ≠ 0 := (sub_pos.2 hsub).ne'
      rw [← show 16 / (dopingLower b - 1) = 8 / c by dsimp [c]; field_simp; ring]
      exact (le_max_right _ _).trans hτ
    rw [div_le_div_iff₀ hτ_pos (by norm_num)]
    linarith [(div_le_iff₀ hc_pos).1 h2]
  have hρ_lt_all : ∀ x ∈ Icc (0 : ℝ) 1, ρ x < 1 + c := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_icc, hx₀_ge⟩ := hnot
    let ρ_ext : ℝ → ℝ := fun x ↦ ρ (projIcc 0 1 zero_le_one x)
    have hρ_ext_cont : Continuous ρ_ext :=
      hρ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun x ↦ (projIcc 0 1 zero_le_one x).2
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ {x : ℝ | 1 + c ≤ ρ_ext x}
    have hS_ne : S.Nonempty := ⟨x₀, hx₀_icc, by
      change 1 + c ≤ ρ (projIcc 0 1 zero_le_one x₀); rwa [projIcc_of_mem zero_le_one hx₀_icc]⟩
    have hS_bdd : BddBelow S := ⟨0, fun x hx ↦ hx.1.1⟩
    set ξ : ℝ := sInf S
    have hξ_mem : ξ ∈ S :=
      (isClosed_Icc.inter (isClosed_le continuous_const hρ_ext_cont)).csInf_mem hS_ne hS_bdd
    have hξ_icc : ξ ∈ Icc (0 : ℝ) 1 := hξ_mem.1
    have hρξ_ge : 1 + c ≤ ρ ξ := by
      have h := hξ_mem.2
      change 1 + c ≤ ρ (projIcc 0 1 zero_le_one ξ) at h
      rwa [projIcc_of_mem zero_le_one hξ_icc] at h
    have hξ_pos : 0 < ξ := lt_of_le_of_ne hξ_icc.1 fun h0 ↦ by
      rw [← h0, hρ_zero] at hρξ_ge; linarith
    have hρ_lt_before : ∀ s ∈ Ioo (0 : ℝ) ξ, ρ s < 1 + c := by
      intro s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hξ_icc.2⟩
      by_contra hge
      have hs_in : s ∈ S := ⟨hs_icc, by
        change 1 + c ≤ ρ (projIcc 0 1 zero_le_one s)
        rw [projIcc_of_mem zero_le_one hs_icc]; linarith⟩
      linarith [csInf_le hS_bdd hs_in, hs.2]
    have hdw_le_inv_tau : ∀ z ∈ Ioo (0 : ℝ) ξ, dw z ≤ 1 / τ := by
      intro z hz
      have hz_icc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans hξ_icc.2⟩
      dsimp only [dw, w]
      rw [derivWithin_transformedPotential hτ_pos hb2 hsol hz_icc]
      have hE_diff := electricFieldFun_sub_eq_integral hb2 hsol (left_mem_Icc.2 zero_le_one) hz_icc
      rw [hE0] at hE_diff
      have hint_le : ∫ s in (0 : ℝ)..z, (ρ s - b s) ≤ 0 * (z - 0) :=
        intervalIntegral_rho_sub_b_le hb hρ_cont le_rfl hz.1.le hz_icc.2 fun s hs ↦ by
          have hρs := hρ_lt_before s ⟨hs.1, hs.2.trans hz.2⟩
          dsimp [c] at hρs; linarith
      have hdr_pos : 0 < 1 / (τ * ρ z) := by have := hρ1 z hz_icc; positivity
      linarith
    have hw_cont_ξ : ContinuousOn w (Icc 0 ξ) :=
      hsol.isTransformedWeakSolution.continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans hξ_icc.2⟩
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w dw hξ_pos hw_cont_ξ fun y hy ↦ by
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hξ_icc.2⟩
      dsimp only [dw, w]
      rw [derivWithin_transformedPotential hτ_pos hb2 hsol (Ioo_subset_Icc_self hy01)]
      exact hasDerivAt_transformedPotential_of_mem_Ioo hτ_pos hb2 hsol hy01
    rw [hw_zero, sub_zero] at hslope
    have hwξ_sub : w ξ - 1 / 2 = ξ * dw z := by
      have := (eq_div_iff hξ_pos.ne').1 hslope; linarith
    have hwξ_le : potentialF (ρ ξ) ≤ potentialF (1 + c / 2) := by
      have h1 : ξ * dw z ≤ 1 / τ :=
        (mul_le_mul_of_nonneg_left (hdw_le_inv_tau z hz) hξ_pos.le).trans
          ((mul_le_mul_of_nonneg_right hξ_icc.2 (by positivity)).trans_eq (one_mul _))
      rw [← transformedPotential_apply ρ ξ]
      change w ξ ≤ potentialF (1 + c / 2)
      linarith [hτ_F]
    have hρξ_le : ρ ξ ≤ 1 + c / 2 := by
      by_contra hgt
      linarith [strictMonoOn_potentialF (by linarith : (1 : ℝ) ≤ 1 + c / 2)
        (hρ1 ξ hξ_icc) (not_le.mp hgt)]
    linarith
  have hdw_upper : ∀ y ∈ Ioo (0 : ℝ) 1, dw y ≤ 1 / τ - c * y := by
    intro y hy
    have hy_icc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    dsimp only [dw, w]
    rw [derivWithin_transformedPotential hτ_pos hb2 hsol hy_icc]
    have hE_diff := electricFieldFun_sub_eq_integral hb2 hsol (left_mem_Icc.2 zero_le_one) hy_icc
    rw [hE0] at hE_diff
    have hint_le : ∫ s in (0 : ℝ)..y, (ρ s - b s) ≤ -c * (y - 0) :=
      intervalIntegral_rho_sub_b_le hb hρ_cont le_rfl hy.1.le hy.2.le fun s hs ↦ by
        have hρs := hρ_lt_all s ⟨hs.1.le, (hs.2.trans hy.2).le⟩
        dsimp [c] at hρs ⊢; linarith
    have hdr_pos : 0 < 1 / (τ * ρ y) := by have := hρ1 y hy_icc; positivity
    linarith
  have hw_cont_all : ContinuousOn w (Icc (0 : ℝ) 1) := hsol.isTransformedWeakSolution.continuousOn
  obtain ⟨z₁, hz₁, hslope₁⟩ := exists_hasDerivAt_eq_slope w dw (by norm_num : (0 : ℝ) < 1 / 2)
    (hw_cont_all.mono fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩) fun y hy ↦ by
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
      dsimp only [dw, w]
      rw [derivWithin_transformedPotential hτ_pos hb2 hsol (Ioo_subset_Icc_self hy01)]
      exact hasDerivAt_transformedPotential_of_mem_Ioo hτ_pos hb2 hsol hy01
  have hw_half_le : w (1 / 2) ≤ 1 / 2 + 1 / τ := by
    have hdz₁ := hdw_upper z₁ ⟨hz₁.1, hz₁.2.trans (by norm_num)⟩
    rw [hw_zero] at hslope₁; norm_num at hslope₁
    linarith [mul_nonneg hc_pos.le hz₁.1.le, show (0 : ℝ) < 1 / τ by positivity]
  obtain ⟨z₂, hz₂, hslope₂⟩ := exists_hasDerivAt_eq_slope w dw (by norm_num : (1 / 2 : ℝ) < 1)
    (hw_cont_all.mono fun x hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩) fun y hy ↦ by
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hy.1, hy.2⟩
      dsimp only [dw, w]
      rw [derivWithin_transformedPotential hτ_pos hb2 hsol (Ioo_subset_Icc_self hy01)]
      exact hasDerivAt_transformedPotential_of_mem_Ioo hτ_pos hb2 hsol hy01
  have hdz₂ : dw z₂ ≤ -3 * c / 8 := by
    have h1 := hdw_upper z₂ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hz₂.1, hz₂.2⟩
    linarith [mul_le_mul_of_nonneg_left hz₂.1.le hc_pos.le]
  norm_num at hslope₂
  linarith [hw_one]

/-- **Left-endpoint boundary singularity for large relaxation time**: for any subsonic doping
profile `b ∈ L^∞(0, 1)` (`1 < dopingLower b`) and `τ ≥ largeRelaxationThreshold (dopingLower b)`,
every interior subsonic weak solution `ρ` develops a two-sided `x^{1/2}` cusp and a two-sided
`x^{-1/2}` derivative blow-up near the left sonic boundary `x = 0`. -/
theorem left_boundary_singularity_of_large_relaxation {τ : ℝ} {b ρ : ℝ → ℝ}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b)
    (hτ : largeRelaxationThreshold (dopingLower b) ≤ τ)
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₁ B₂ B₃ B₄ : ℝ,
      0 < B₁ ∧ B₁ < B₂ ∧ 0 < B₄ ∧ B₄ < B₃ ∧
      (∀ x ∈ Set.Icc 0 δ₀,
        B₁ * x ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * x ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Set.Ioc 0 δ₀,
        B₄ * x ^ (-(1 / 2 : ℝ)) ≤ deriv ρ x ∧ deriv ρ x ≤ B₃ * x ^ (-(1 / 2 : ℝ))) := by
  have hτ_pos : 0 < τ := (largeRelaxationThreshold_pos hsub).trans_le hτ
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  set w := transformedPotential ρ
  set dw := derivWithin w (Icc (0 : ℝ) 1)
  have hL_pos : 0 < dw 0 := derivWithin_transformedPotential_zero_pos hb hsub hτ hsol
  set C₁ : ℝ := dw 0 / 2
  set C₂ : ℝ := 2 * dw 0
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
  have hC₁₂ : C₁ < C₂ := by dsimp [C₁, C₂]; linarith
  have hdw_cont : ContinuousOn dw (Icc (0 : ℝ) 1) :=
    (contDiffOn_transformedPotential hτ_pos hb2 hsol).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hmem_zero : dw 0 ∈ Ioo C₁ C₂ := by dsimp [C₁, C₂]; constructor <;> linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdw_cont 0 (left_mem_Icc.2 zero_le_one)).eventually (isOpen_Ioo.mem_nhds hmem_zero))
  set δ₀ : ℝ := min (r / 2) (1 / 2)
  have hδ₀_mem : δ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hdw_bounds : ∀ x ∈ Icc 0 δ₀, C₁ ≤ dw x ∧ dw x ≤ C₂ := fun x hx ↦ by
    have hioo := hr_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      linarith [hx.2, (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)],
      ⟨hx.1, hx.2.trans hδ₀_mem.2.le⟩⟩
    exact ⟨hioo.1.le, hioo.2.le⟩
  obtain ⟨_, hρ_zero, _, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hw_zero : w 0 = 1 / 2 := by simp [w, hρ_zero]
  have hw_linear : ∀ x ∈ Icc 0 δ₀, C₁ * x ≤ w x - 1 / 2 ∧ w x - 1 / 2 ≤ C₂ * x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [hw_zero]
    · have hw_cont : ContinuousOn w (Icc 0 x) :=
        hsol.isTransformedWeakSolution.continuousOn.mono fun y hy ↦
          ⟨hy.1, hy.2.trans (hx.2.trans hδ₀_mem.2.le)⟩
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w dw hx_pos hw_cont fun y hy ↦ by
        have hy_ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (hx.2.trans hδ₀_mem.2.le)⟩
        dsimp only [dw, w]
        rw [derivWithin_transformedPotential hτ_pos hb2 hsol (Ioo_subset_Icc_self hy_ioo)]
        exact hasDerivAt_transformedPotential_of_mem_Ioo hτ_pos hb2 hsol hy_ioo
      obtain ⟨hz_low, hz_upp⟩ := hdw_bounds z ⟨hz.1.le, hz.2.le.trans hx.2⟩
      rw [hw_zero, sub_zero] at hslope
      have heq_w : w x - 1 / 2 = dw z * x := by
        have := (eq_div_iff hx_pos.ne').1 hslope; linarith
      rw [heq_w]
      exact ⟨mul_le_mul_of_nonneg_right hz_low hx_pos.le,
        mul_le_mul_of_nonneg_right hz_upp hx_pos.le⟩
  set B : ℝ := dopingUpper b
  have hB : 1 < B := one_lt_dopingUpper hb hsub
  set B₁ : ℝ := Real.sqrt C₁
  set B₂ : ℝ := Real.sqrt (2 * B ^ 3 / (B + 1) * C₂)
  set B₃ : ℝ := B ^ 3 * C₂ / (2 * B₁)
  set B₄ : ℝ := C₁ / ((B + 1) * B₂)
  obtain ⟨hB₁_pos, hB₁₂, hB₄_pos, hB₄₃⟩ := sing_constants_lt hB hC₁_pos hC₁₂
  have hρ_sing : ∀ x ∈ Icc 0 δ₀,
      B₁ * x ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * x ^ (1 / 2 : ℝ) := by
    intro x hx
    have hxicc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hδ₀_mem.2.le⟩
    obtain ⟨hρ_ge, _⟩ := hsol.bounds hτ_pos hb hsub x hxicc
    obtain ⟨hw_ge, hw_le⟩ := hsol.transformedPotential_bounds hτ_pos hb hsub x hxicc
    obtain ⟨hw_l, hw_u⟩ := hw_linear x hx
    exact sing_density_bounds_of_linear_potential hB hC₁_pos (hC₁_pos.trans hC₁₂) hρ_ge
      (transformedPotential_apply ρ x) hw_ge hw_le hw_l hw_u
  refine ⟨δ₀, hδ₀_mem, B₁, B₂, B₃, B₄, hB₁_pos, hB₁₂, hB₄_pos, hB₄₃, hρ_sing, ?_⟩
  intro x hx
  have hx_icc_δ : x ∈ Icc 0 δ₀ := ⟨hx.1.le, hx.2⟩
  have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt hδ₀_mem.2⟩
  obtain ⟨hρ_low, hρ_upp⟩ := hρ_sing x hx_icc_δ
  have hρ_gt1 : 1 < ρ x := by linarith [mul_pos hB₁_pos (Real.rpow_pos_of_pos hx.1 (1 / 2 : ℝ))]
  obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ_pos hb hsub x (Ioo_subset_Icc_self hx_ioo)
  obtain ⟨hdw_low, hdw_upp⟩ := hdw_bounds x hx_icc_δ
  rw [(hasDerivAt_density_of_one_lt hτ_pos hb2 hsol hx_ioo hρ_gt1).deriv]
  exact sing_deriv_bounds_of_density_bounds hB hC₁_pos hB₁_pos (hB₁_pos.trans hB₁₂)
    hρ_ge1 hρ_leB hx.1 hρ_low hρ_upp hdw_low hdw_upp

/-! ### 4. Small-Relaxation Contrast at the Left Sonic Boundary (`x = 0`) -/

/-- Explicit small-relaxation threshold below which the strong damping term `-(1 / (τ ρ))_x`
prevents any square-root singularity at the left sonic boundary `x = 0`. -/
def smallRelaxationThreshold (bUpper : ℝ) : ℝ :=
  1 / (bUpper * (3 * bUpper ^ 2 + bUpper))

/-- Unfolding identity for `smallRelaxationThreshold`. -/
theorem smallRelaxationThreshold_def (bUpper : ℝ) :
    smallRelaxationThreshold bUpper = 1 / (bUpper * (3 * bUpper ^ 2 + bUpper)) := by rfl

/-- For any positive upper doping bound `0 < bUpper`, `smallRelaxationThreshold bUpper` is strictly
positive. -/
theorem smallRelaxationThreshold_pos {bUpper : ℝ} (hbUpper : 0 < bUpper) :
    0 < smallRelaxationThreshold bUpper := by
  rw [smallRelaxationThreshold]; positivity

private theorem w1p_mk_of_hasDerivAt_Ioo {d : ℝ} (hd : 0 < d) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 d)) (hg'_cont : ContinuousOn g' (Icc 0 d))
    (hderiv : ∀ x ∈ Ioo 0 d, HasDerivAt g (g' x) x) :
    ∃ G : TauCeti.W1p volume ⟨Ioo 0 d, isOpen_Ioo⟩ 2,
      (∀ x (hx : x ∈ Icc 0 d),
        g x = TauCeti.W1p.intervalRepresentativeL hd G ⟨x, hx⟩) ∧
      (TauCeti.W1p.gradient G : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 d)] g' := by
  have hg_mem : MemLp g 2 (volume.restrict (Ioo 0 d)) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg'_mem : MemLp g' 2 (volume.restrict (Ioo 0 d)) :=
    hg'_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 d, isOpen_Ioo⟩ g g' 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hg_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hg'_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (hderiv x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hfderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 d, isOpen_Ioo⟩
      (hg_mem.toLp g) (fun x ↦ innerSL ℝ (hg'_mem.toLp g' x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := hline.smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae hg_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg'_mem.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let G : TauCeti.W1p volume ⟨Ioo 0 d, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.mk (hg_mem.toLp g) (hg'_mem.toLp g') hfderiv
  let gMap : C(Icc 0 d, ℝ) := ⟨fun t ↦ g t.1, hg_cont.domRestrict⟩
  have hrep_eq : TauCeti.W1p.intervalRepresentativeL hd G = gMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hd G gMap).2
    rw [TauCeti.W1p.value_mk]
    filter_upwards [hg_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [projIcc_of_mem hd.le (Ioo_subset_Icc_self hmem)]; exact hx
  refine ⟨G, fun x hx ↦ by rw [hrep_eq]; rfl, ?_⟩
  rw [TauCeti.W1p.gradient_mk]; exact hg'_mem.coeFn_toLp

private theorem ibp_w1p0_Ioo {d : ℝ} (hd : 0 < d) {g g' : ℝ → ℝ}
    {G φ : TauCeti.W1p volume ⟨Ioo 0 d, isOpen_Ioo⟩ 2}
    (hGrep : ∀ x (hx : x ∈ Icc 0 d),
      g x = TauCeti.W1p.intervalRepresentativeL hd G ⟨x, hx⟩)
    (hGgrad : (TauCeti.W1p.gradient G : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 d)] g')
    (hφ0 : φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 d, isOpen_Ioo⟩ 2) :
    (∫ x in Ioo 0 d, g x * TauCeti.W1p.gradient φ x) =
      -∫ x in Ioo 0 d, g' x * TauCeti.W1p.value φ x := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hd G φ
  rw [TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hd hφ0, Prod.fst_zero,
    Prod.snd_zero, mul_zero, mul_zero, sub_self, zero_sub,
    intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hd.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  have h1 : (∫ x in Ioo 0 d, g x * TauCeti.W1p.gradient φ x) =
      ∫ x in Ioo 0 d,
        TauCeti.W1p.intervalRepresentativeL hd G (projIcc 0 d hd.le x) *
          TauCeti.W1p.gradient φ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [projIcc_of_mem hd.le (Ioo_subset_Icc_self hx), ← hGrep x (Ioo_subset_Icc_self hx)]
  have h2 : (∫ x in Ioo 0 d,
      TauCeti.W1p.gradient G x *
        TauCeti.W1p.intervalRepresentativeL hd φ (projIcc 0 d hd.le x)) =
      ∫ x in Ioo 0 d, g' x * TauCeti.W1p.value φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hGgrad, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hd φ] with x hgx hφv
    rw [hgx, hφv]
  rw [h1, hibp, h2]

private theorem dopingUpper_cutoff_bounds {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) (hsub : 1 < dopingLower b) :
    0 < dopingUpper b ∧ 1 < dopingUpper b ∧
      0 < (dopingUpper b - 1) / dopingUpper b ∧ (dopingUpper b - 1) / dopingUpper b < 1 := by
  have hB : 1 < dopingUpper b := one_lt_dopingUpper hb hsub
  have hB_pos : 0 < dopingUpper b := zero_lt_one.trans hB
  exact ⟨hB_pos, hB, div_pos (sub_pos.2 hB) hB_pos, (div_lt_one hB_pos).2 (by linarith)⟩

/-- **Linear upper barrier near `x = 0` for small relaxation time**: when
`0 < τ ≤ smallRelaxationThreshold (dopingUpper b)`, comparison against `w̄(x) = F(1 + b̄ x)` on
`[0, (b̄ - 1) / b̄]` yields `ρ(x) - 1 ≤ b̄ x` everywhere on `[0, (b̄ - 1) / b̄]`. -/
theorem density_sub_one_le_linear_of_small_relaxation {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ_pos : 0 < τ) (hτ : τ ≤ smallRelaxationThreshold (dopingUpper b))
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc 0 ((dopingUpper b - 1) / dopingUpper b), ρ x - 1 ≤ dopingUpper b * x := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  obtain ⟨hB_pos, _, hxStar_pos, hxStar_lt1⟩ := dopingUpper_cutoff_bounds hb hsub
  set B : ℝ := dopingUpper b
  set xStar : ℝ := (B - 1) / B
  have hxStar_end : 1 + B * xStar = B := by dsimp [xStar]; field_simp; ring
  let u : ℝ → ℝ := transformedPotential ρ
  let wBar : ℝ → ℝ := fun x ↦ potentialF (1 + B * x)
  let wBar' : ℝ → ℝ := fun x ↦ B * (1 / (1 + B * x) - 1 / (1 + B * x) ^ 3)
  let wBar'' : ℝ → ℝ := fun x ↦ B ^ 2 * (3 - (1 + B * x) ^ 2) / (1 + B * x) ^ 4
  have hlin_ge1 : ∀ x ∈ Icc 0 xStar, 1 ≤ 1 + B * x := fun x hx ↦ by nlinarith [hx.1]
  have haff_d : ∀ x, HasDerivAt (fun y : ℝ ↦ 1 + B * y) B x := fun x ↦ by
    simpa only [zero_add, mul_one, id_eq] using ((hasDerivAt_id x).const_mul B).const_add 1
  have hwBar_deriv1 : ∀ x ∈ Icc 0 xStar, HasDerivAt wBar (wBar' x) x := fun x hx ↦
    ((hasDerivAt_potentialF (zero_lt_one.trans_le (hlin_ge1 x hx))).comp x
      (haff_d x)).congr_deriv (by dsimp [wBar']; ring)
  have hwBar_deriv2 : ∀ x ∈ Icc 0 xStar, HasDerivAt wBar' (wBar'' x) x := by
    intro x hx
    set s : ℝ := 1 + B * x
    have hs_pos : 0 < s := zero_lt_one.trans_le (hlin_ge1 x hx)
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + B * y)⁻¹) (-B / s ^ 2) x := (haff_d x).inv hs_pos.ne'
    have hd3 : HasDerivAt (fun y : ℝ ↦ ((1 + B * y) ^ 3)⁻¹) (-(3 * s ^ 2 * B) / (s ^ 3) ^ 2) x :=
      ((haff_d x).pow 3).inv (pow_ne_zero 3 hs_pos.ne')
    have hfun : wBar' = fun y ↦ B * ((1 + B * y)⁻¹ - ((1 + B * y) ^ 3)⁻¹) := by
      funext y; simp [wBar', one_div]
    rw [hfun]
    refine ((hd1.fun_sub hd3).const_mul B).congr_deriv ?_
    dsimp [wBar'', s]; have : s ≠ 0 := hs_pos.ne'; field_simp; ring
  obtain ⟨hρ1, hρ_zero, _, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hsub_icc : Icc 0 xStar ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans hxStar_lt1.le⟩
  have hu_cont : ContinuousOn u (Icc 0 xStar) :=
    hsol.isTransformedWeakSolution.continuousOn.mono hsub_icc
  have hlin_cont : ContinuousOn (fun x : ℝ ↦ 1 + B * x) (Icc 0 xStar) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hwBar_cont : ContinuousOn wBar (Icc 0 xStar) :=
    continuousOn_potentialF.comp hlin_cont fun x hx ↦ hlin_ge1 x hx
  have hu_deriv_cont : ContinuousOn (fun x ↦ electricFieldFun τ b ρ x - 1 / (τ * ρ x))
      (Icc 0 xStar) :=
    (((contDiffOn_transformedPotential hτ_pos hb2 hsol).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono hsub_icc).congr fun x hx ↦
        (derivWithin_transformedPotential hτ_pos hb2 hsol (hsub_icc hx)).symm
  have hwBar'_cont : ContinuousOn wBar' (Icc 0 xStar) :=
    continuousOn_const.mul ((continuousOn_const.div hlin_cont fun x hx ↦ by
      linarith [hlin_ge1 x hx]).sub (continuousOn_const.div (hlin_cont.pow 3) fun x hx ↦
        pow_ne_zero 3 (by linarith [hlin_ge1 x hx])))
  have hwBar''_cont : ContinuousOn wBar'' (Icc 0 xStar) :=
    (continuousOn_const.mul (continuousOn_const.sub (hlin_cont.pow 2))).div (hlin_cont.pow 4)
      fun x hx ↦ pow_ne_zero 4 (by linarith [hlin_ge1 x hx])
  obtain ⟨V, hVrep, hVgrad⟩ := w1p_mk_of_hasDerivAt_Ioo hxStar_pos
    (hu_cont.sub hwBar_cont) (hu_deriv_cont.sub hwBar'_cont) fun x hx ↦
      (hasDerivAt_transformedPotential_of_mem_Ioo hτ_pos hb2 hsol
        ⟨hx.1, hx.2.trans hxStar_lt1⟩).fun_sub (hwBar_deriv1 x (Ioo_subset_Icc_self hx))
  let ψ : ℝ → ℝ := fun x ↦ wBar' x + 1 / (τ * (1 + B * x))
  let ψ' : ℝ → ℝ := fun x ↦ wBar'' x - B / (τ * (1 + B * x) ^ 2)
  have hψ_cont : ContinuousOn ψ (Icc 0 xStar) :=
    hwBar'_cont.add (continuousOn_const.div (continuousOn_const.mul hlin_cont) fun x hx ↦ by
      have := hlin_ge1 x hx; positivity)
  have hψ'_cont : ContinuousOn ψ' (Icc 0 xStar) :=
    hwBar''_cont.sub (continuousOn_const.div (continuousOn_const.mul (hlin_cont.pow 2))
      fun x hx ↦ by have := hlin_ge1 x hx; positivity)
  obtain ⟨Ψ, hΨrep, hΨgrad⟩ := w1p_mk_of_hasDerivAt_Ioo hxStar_pos hψ_cont hψ'_cont fun x hx ↦ by
    have hpos : 0 < 1 + B * x := zero_lt_one.trans_le (hlin_ge1 x (Ioo_subset_Icc_self hx))
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 / (τ * (1 + B * y)))
        (-B / (τ * (1 + B * x) ^ 2)) x := by
      refine (((haff_d x).const_mul τ).inv (mul_pos hτ_pos hpos).ne').congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [one_div]) |>.congr_deriv ?_
      have : 1 + B * x ≠ 0 := hpos.ne'; field_simp
    exact ((hwBar_deriv2 x (Ioo_subset_Icc_self hx)).fun_add hinv).congr_deriv (by dsimp [ψ']; ring)
  obtain ⟨E, hE, -⟩ := existsUnique_sonicSubsonicPair_of_solution hb2 hsol
  have hU_sub : (⟨Ioo 0 xStar, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans hxStar_lt1⟩
  let E_res : TauCeti.W1p volume ⟨Ioo 0 xStar, isOpen_Ioo⟩ 2 := TauCeti.W1p.restrictL hU_sub E
  have hE_cont_sub : ContinuousOn (electricFieldFun τ b ρ) (Icc 0 xStar) :=
    (lipschitzOnWith_electricFieldFun hτ_pos hb hsub hsol).continuousOn.mono hsub_icc
  let eMap : C(Icc 0 xStar, ℝ) := ⟨fun t ↦ electricFieldFun τ b ρ t.1, hE_cont_sub.domRestrict⟩
  have hE_res_rep_eq : TauCeti.W1p.intervalRepresentativeL hxStar_pos E_res = eMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hxStar_pos E_res eMap).2
    have hE_val_all := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one E).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hU_sub))
    filter_upwards [TauCeti.W1p.value_restrictL_ae hU_sub E, hE_val_all,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
    have hx01 : x ∈ Icc (0 : ℝ) 1 := hsub_icc (Ioo_subset_Icc_self hmem)
    rw [hx1, hx2, projIcc_of_mem zero_le_one hx01,
      ← electricFieldFun_eq_intervalRepresentativeL hE hx01,
      projIcc_of_mem hxStar_pos.le (Ioo_subset_Icc_self hmem)]
    rfl
  have hE_res_rep : ∀ x (hx : x ∈ Icc 0 xStar),
      electricFieldFun τ b ρ x = TauCeti.W1p.intervalRepresentativeL hxStar_pos E_res ⟨x, hx⟩ :=
    fun x hx ↦ by rw [hE_res_rep_eq]; rfl
  obtain ⟨_, _, _, hE_grad_01, _⟩ := (isSonicSubsonicPair_def τ b ρ E).mp hE
  have hE_res_grad : (TauCeti.W1p.gradient E_res : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 xStar)]
      fun x ↦ ρ x - b x :=
    (TauCeti.W1p.gradient_restrictL_ae hU_sub E).trans
      (hE_grad_01.filter_mono (ae_mono (Measure.restrict_mono_set volume hU_sub)))
  have hu_le_wBar : ∀ x ∈ Icc 0 xStar, u x ≤ wBar x := by
    refine degenerate_elliptic_comparison hxStar_pos hτ_pos hu_cont hwBar_cont
      (fun x hx ↦ by
        dsimp [u]; rw [transformedPotential_apply]
        exact half_le_potentialF (hρ1 x (hsub_icc hx)))
      (fun x hx ↦ half_le_potentialF (hlin_ge1 x hx))
      (by simp [u, wBar, hρ_zero])
      (by dsimp [u, wBar]; rw [hxStar_end]
          exact (hsol.transformedPotential_bounds hτ_pos hb hsub xStar
            ⟨hxStar_pos.le, hxStar_lt1.le⟩).2)
      V hVrep ?_
    intro φ hφ0 hφ_nonneg
    have hflux_split : (∫ x in Ioo 0 xStar,
        (TauCeti.W1p.gradient V x +
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (wBar x)))) *
          TauCeti.W1p.gradient φ x) =
        (∫ x in Ioo 0 xStar, electricFieldFun τ b ρ x * TauCeti.W1p.gradient φ x) -
        (∫ x in Ioo 0 xStar, ψ x * TauCeti.W1p.gradient φ x) := by
      have hint1 : Integrable (fun x ↦ electricFieldFun τ b ρ x * TauCeti.W1p.gradient φ x)
          (volume.restrict (Ioo 0 xStar)) :=
        (hE_cont_sub.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2).integrable_mul (Lp.memLp (TauCeti.W1p.gradient φ))
      have hint2 : Integrable (fun x ↦ ψ x * TauCeti.W1p.gradient φ x)
          (volume.restrict (Ioo 0 xStar)) :=
        (hψ_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2).integrable_mul (Lp.memLp (TauCeti.W1p.gradient φ))
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [hVgrad, ae_restrict_mem measurableSet_Ioo] with x hVg hmem
      have hxicc : x ∈ Icc 0 xStar := Ioo_subset_Icc_self hmem
      dsimp [u, wBar, ψ] at hVg ⊢
      rw [hVg, transformedPotential_apply, potentialInv_potentialF (hρ1 x (hsub_icc hxicc)),
        potentialInv_potentialF (hlin_ge1 x hxicc)]
      ring
    rw [hflux_split, ibp_w1p0_Ioo hxStar_pos hE_res_rep hE_res_grad hφ0,
      ibp_w1p0_Ioo hxStar_pos hΨrep hΨgrad hφ0]
    have hint_E' : Integrable (fun x ↦ (ρ x - b x) * TauCeti.W1p.value φ x)
        (volume.restrict (Ioo 0 xStar)) :=
      (((hsol.continuousOn.mono hsub_icc).memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2).sub
          (hb2.mono_measure (Measure.restrict_mono_set volume hU_sub))).integrable_mul
            (Lp.memLp (TauCeti.W1p.value φ))
    have hint_Ψ' : Integrable (fun x ↦ ψ' x * TauCeti.W1p.value φ x)
        (volume.restrict (Ioo 0 xStar)) :=
      (hψ'_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).integrable_mul (Lp.memLp (TauCeti.W1p.value φ))
    have hint_reac : Integrable
        (fun x ↦ (potentialInv (u x) - potentialInv (wBar x)) * TauCeti.W1p.value φ x)
        (volume.restrict (Ioo 0 xStar)) :=
      (((continuous_potentialInv.comp_continuousOn hu_cont).sub
        (continuous_potentialInv.comp_continuousOn hwBar_cont)).memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).integrable_mul
            (Lp.memLp (TauCeti.W1p.value φ))
    have hcomb_int :
        -(∫ x in Ioo 0 xStar, (ρ x - b x) * TauCeti.W1p.value φ x) -
          (-(∫ x in Ioo 0 xStar, ψ' x * TauCeti.W1p.value φ x)) +
          (∫ x in Ioo 0 xStar,
            (potentialInv (u x) - potentialInv (wBar x)) * TauCeti.W1p.value φ x) =
        ∫ x in Ioo 0 xStar,
          (b x - (1 + B * x) + ψ' x) * TauCeti.W1p.value φ x := by
      have hdiff_int : Integrable
          (fun x ↦ ψ' x * TauCeti.W1p.value φ x - (ρ x - b x) * TauCeti.W1p.value φ x)
          (volume.restrict (Ioo 0 xStar)) := hint_Ψ'.sub hint_E'
      rw [show -(∫ x in Ioo 0 xStar, (ρ x - b x) * TauCeti.W1p.value φ x) -
          (-(∫ x in Ioo 0 xStar, ψ' x * TauCeti.W1p.value φ x)) =
          (∫ x in Ioo 0 xStar, ψ' x * TauCeti.W1p.value φ x) -
          (∫ x in Ioo 0 xStar, (ρ x - b x) * TauCeti.W1p.value φ x) by ring,
        ← integral_sub hint_Ψ' hint_E', ← integral_add hdiff_int hint_reac]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hmem
      have hxicc : x ∈ Icc 0 xStar := Ioo_subset_Icc_self hmem
      dsimp [u, wBar]
      rw [transformedPotential_apply, potentialInv_potentialF (hρ1 x (hsub_icc hxicc)),
        potentialInv_potentialF (hlin_ge1 x hxicc)]
      ring
    rw [hcomb_int]
    have hb_upp_sub : ∀ᵐ x ∂volume.restrict (Ioo 0 xStar), b x ≤ B :=
      (ae_le_dopingUpper hb).filter_mono (ae_mono (Measure.restrict_mono_set volume hU_sub))
    have htau_inv_ge : 3 * B ^ 2 + B ≤ 1 / (τ * B) := by
      rw [smallRelaxationThreshold] at hτ
      have h1 : τ * (B * (3 * B ^ 2 + B)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hτ
      rw [le_div_iff₀ (mul_pos hτ_pos hB_pos)]; linarith
    refine integral_nonpos_of_ae ?_
    filter_upwards [hb_upp_sub, hφ_nonneg, ae_restrict_mem measurableSet_Ioo]
      with x hbx hφx hmem
    have hxicc : x ∈ Icc 0 xStar := Ioo_subset_Icc_self hmem
    set s : ℝ := 1 + B * x
    have hs1 : 1 ≤ s := hlin_ge1 x hxicc
    have hsB : s ≤ B := by
      linarith [hxStar_end, mul_le_mul_of_nonneg_left hxicc.2 hB_pos.le]
    have hw2_le : wBar'' x ≤ 3 * B ^ 2 := by
      dsimp [wBar'']; change B ^ 2 * (3 - s ^ 2) / s ^ 4 ≤ 3 * B ^ 2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [one_le_pow₀ (n := 2) hs1, one_le_pow₀ (n := 4) hs1, sq_nonneg B]
    have hdr_ge : 1 / (τ * B) ≤ B / (τ * s ^ 2) := by
      have hden : τ * s ^ 2 ≤ τ * B ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsB 2) hτ_pos.le
      calc 1 / (τ * B) = B / (τ * B ^ 2) := by field_simp
        _ ≤ B / (τ * s ^ 2) := div_le_div_of_nonneg_left hB_pos.le (by positivity) hden
    have hcoef_le : b x - (1 + B * x) + ψ' x ≤ 0 := by
      change b x - s + (wBar'' x - B / (τ * s ^ 2)) ≤ 0; linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoef_le hφx
  intro x hx
  have hle : potentialF (ρ x) ≤ potentialF (1 + B * x) := by
    simpa only [u, wBar, transformedPotential_apply] using hu_le_wBar x hx
  have hρ_le : ρ x ≤ 1 + B * x := by
    by_contra hgt
    linarith [strictMonoOn_potentialF (hlin_ge1 x hx) (hρ1 x (hsub_icc hx)) (not_le.mp hgt)]
  linarith

/-- **Vanishing initial slope `w_x(0) = 0` for small relaxation time**: when
`0 < τ ≤ smallRelaxationThreshold (dopingUpper b)`, the transformed potential `w = F(ρ)` has zero
right-hand derivative at the left sonic boundary `x = 0`. -/
theorem derivWithin_transformedPotential_zero_eq_zero_of_small_relaxation {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ_pos : 0 < τ) (hτ : τ ≤ smallRelaxationThreshold (dopingUpper b))
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  refine le_antisymm ?_ (derivWithin_transformedPotential_zero_nonneg hτ_pos hb2 hsol)
  by_contra hpos
  replace hpos : 0 < derivWithin (transformedPotential ρ) (Icc (0 : ℝ) 1) 0 := not_le.mp hpos
  obtain ⟨hρ1, hρ_zero, _, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  set w := transformedPotential ρ
  set dw := derivWithin w (Icc (0 : ℝ) 1)
  have hdw_cont : ContinuousOn dw (Icc (0 : ℝ) 1) :=
    (contDiffOn_transformedPotential hτ_pos hb2 hsol).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdw_cont 0 (left_mem_Icc.2 zero_le_one)).eventually
      (isOpen_Ioi.mem_nhds (show dw 0 / 2 < dw 0 from half_lt_self hpos)))
  obtain ⟨hB_pos, _, hxStar_pos, hxStar_lt1⟩ := dopingUpper_cutoff_bounds hb hsub
  set B : ℝ := dopingUpper b
  set xStar : ℝ := (B - 1) / B
  have hlin := density_sub_one_le_linear_of_small_relaxation hτ_pos hτ hb hsub hsol
  set x : ℝ := min (min (r / 2) xStar) (dw 0 / (4 * B ^ 2))
  have hx_pos : 0 < x := lt_min (lt_min (by positivity) hxStar_pos) (by positivity)
  have hx_le_star : x ≤ xStar := (min_le_left _ _).trans (min_le_right _ _)
  have hx_lt_r : x < r :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_pos)
  have hw_cont : ContinuousOn w (Icc 0 x) :=
    hsol.isTransformedWeakSolution.continuousOn.mono fun y hy ↦
      ⟨hy.1, hy.2.trans (hx_le_star.trans hxStar_lt1.le)⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w dw hx_pos hw_cont fun y hy ↦ by
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (hx_le_star.trans hxStar_lt1.le)⟩
    dsimp only [dw, w]
    rw [derivWithin_transformedPotential hτ_pos hb2 hsol (Ioo_subset_Icc_self hy01)]
    exact hasDerivAt_transformedPotential_of_mem_Ioo hτ_pos hb2 hsol hy01
  have hz_gt : dw 0 / 2 < dw z := hr_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
    exact hz.2.trans hx_lt_r, ⟨hz.1.le, hz.2.le.trans (hx_le_star.trans hxStar_lt1.le)⟩⟩
  have hw0 : w 0 = 1 / 2 := by simp [w, hρ_zero]
  rw [hw0, sub_zero] at hslope
  have hwx_gt : dw 0 / 2 * x < w x - 1 / 2 := by
    have heq := (eq_div_iff hx_pos.ne').1 hslope
    nlinarith [mul_lt_mul_of_pos_right hz_gt hx_pos]
  have hρ_ge : 1 ≤ ρ x := hρ1 x ⟨hx_pos.le, hx_le_star.trans hxStar_lt1.le⟩
  have hwx_le : w x - 1 / 2 ≤ dw 0 / 4 * x := by
    have hx_bound : B ^ 2 * x ≤ dw 0 / 4 := by
      calc B ^ 2 * x ≤ B ^ 2 * (dw 0 / (4 * B ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg B)
        _ = dw 0 / 4 := by field_simp
    calc w x - 1 / 2
        = potentialF (ρ x) - 1 / 2 := by rw [← transformedPotential_apply]
      _ ≤ (ρ x - 1) ^ 2 := potentialF_sub_half_le_sq hρ_ge
      _ ≤ (B * x) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hρ_ge) (hlin x ⟨hx_pos.le, hx_le_star⟩) 2
      _ = (B ^ 2 * x) * x := by ring
      _ ≤ dw 0 / 4 * x := mul_le_mul_of_nonneg_right hx_bound hx_pos.le
  nlinarith

/-- **Absence of a square-root lower singularity at `x = 0` for small relaxation time**: when
`0 < τ ≤ smallRelaxationThreshold (dopingUpper b)`, no positive constant `B₁ > 0` and interval
`[0, δ]` (`δ > 0`) can satisfy `B₁ x^{1/2} ≤ ρ(x) - 1` across `[0, δ]`. -/
theorem not_left_sqrt_singularity_of_small_relaxation {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ_pos : 0 < τ) (hτ : τ ≤ smallRelaxationThreshold (dopingUpper b))
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ¬ ∃ δ > 0, ∃ B₁ > 0, ∀ x ∈ Set.Icc 0 δ, B₁ * x ^ (1 / 2 : ℝ) ≤ ρ x - 1 := by
  rintro ⟨δ, hδ_pos, B₁, hB₁_pos, hsing⟩
  obtain ⟨hB_pos, _, hxStar_pos, _⟩ := dopingUpper_cutoff_bounds hb hsub
  set B : ℝ := dopingUpper b
  set xStar : ℝ := (B - 1) / B
  have hlin := density_sub_one_le_linear_of_small_relaxation hτ_pos hτ hb hsub hsol
  set x : ℝ := min (min δ xStar) ((B₁ / (2 * B)) ^ 2)
  have hx_pos : 0 < x := lt_min (lt_min hδ_pos hxStar_pos) (by positivity)
  have hlow := hsing x ⟨hx_pos.le, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hupp := hlin x ⟨hx_pos.le, (min_le_left _ _).trans (min_le_right _ _)⟩
  rw [← Real.sqrt_eq_rpow] at hlow
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
  have hsqrt_le : Real.sqrt x ≤ B₁ / (2 * B) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hBx_eq : B * x = (B * Real.sqrt x) * Real.sqrt x := by
    rw [mul_assoc, Real.mul_self_sqrt hx_pos.le]
  have hB₁_le : B₁ ≤ B * Real.sqrt x :=
    le_of_mul_le_mul_right (hlow.trans (hupp.trans_eq hBx_eq)) hsqrt_pos
  have hB_sqrt_le : B * Real.sqrt x ≤ B₁ / 2 := by
    calc B * Real.sqrt x ≤ B * (B₁ / (2 * B)) := mul_le_mul_of_nonneg_left hsqrt_le hB_pos.le
      _ = B₁ / 2 := by field_simp
  linarith

end Papers.arxiv_2409_00990

end
