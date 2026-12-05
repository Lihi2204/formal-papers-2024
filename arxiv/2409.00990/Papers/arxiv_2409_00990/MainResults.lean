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

public import Papers.arxiv_2409_00990.BoundarySingularity
public import Papers.arxiv_2409_00990.Comparison
public import Papers.arxiv_2409_00990.Existence
public import Papers.arxiv_2409_00990.HolderRegularity
public import Papers.arxiv_2409_00990.SobolevRegularity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Main Theorems: Optimal Regularity, Boundary Singularity, and Pure Subsonic Contrast

This module assembles the headline results of Siying Li, Ming Mei, Kaijun Zhang, and Guojing
Zhang, *"Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
semiconductors with sonic boundary"*, `arXiv:2409.00990v1`, proved under standard Lean axioms,
together with uniqueness of strictly subsonic steady-state solutions and a concrete spatially
varying doping profile witnessing every hypothesis and regime simultaneously.

## Main declarations

* `Papers.«arxiv-2409.00990».existsUnique_sonicSubsonicSolution`: existence and uniqueness of the
  sonic-subsonic steady-state pair `(ρ, E) ∈ C^{1/2}[0, 1] × H¹(0, 1)` together with the global
  sine-envelope density bounds and the right-endpoint `(1 - x)^{1/2}` / `-(1 - x)^{-1/2}` cusp.
* `Papers.«arxiv-2409.00990».optimal_regularity_and_singularity_of_sonicSubsonicSolution`: complete
  statement of optimal `C^{1/2}[0, 1] ∩ W^{1,p}(0, 1)` and `C^{1, 1/2}[0, 1] ∩ W^{2,p}(0, 1)`
  regularity (`1 ≤ p < 2`), sharpness for `ν > 1 / 2` and `κ ≥ 2`, and the relaxation-time
  dichotomy governing the boundary singularity at `x = 0` versus `x = 1`.
* `Papers.«arxiv-2409.00990».eqOn_of_isPureSubsonicSolution`,
  `Papers.«arxiv-2409.00990».existsUnique_pureSubsonicSolution_wkp_top_two_c11`: existence,
  uniqueness on `[0, 1]`, and `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]` regularity of strictly subsonic
  steady-state solutions (`ρ(0) = ρL > 1`, `ρ(1) = ρR > 1`).
* `Papers.«arxiv-2409.00990».sampleSubsonicDoping`,
  `Papers.«arxiv-2409.00990».sampleSubsonicDoping_instantiates_all_main_results`: concrete
  non-constant doping profile `b(x) = 2 + x` (`dopingLower b = 2`, `dopingUpper b = 3`)
  simultaneously inhabiting all main theorems across both small and large relaxation times.

## Source correspondence

* Lemma 1.1 (`\label{le4}`, `\eqref{y2}`, `\eqref{y3}`): `existsUnique_sonicSubsonicSolution`.
* Theorem 1.1 (`\label{th1}`, `\eqref{eq11}`, `\eqref{eq12}`):
  `optimal_regularity_and_singularity_of_sonicSubsonicSolution`.
* Abstract and Remark 1.2 (`\label{r2}`, pure subsonic `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]` contrast):
  `eqOn_of_isPureSubsonicSolution`, `existsUnique_pureSubsonicSolution_wkp_top_two_c11`.
* Lemma 3.1 (`\label{le1}`, `\eqref{eq55}`) and Lemma 3.2 (`\label{le2}`,
  `\eqref{eq62}`–`\eqref{eq66}`): exported from `Papers.«arxiv-2409.00990».BoundarySingularity`
  and bundled into `optimal_regularity_and_singularity_of_sonicSubsonicSolution`.
-/

public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_00990

/-! ### 1. Existence, Uniqueness, Sine Envelope, and Right-Endpoint Cusp -/

/-- **Existence, uniqueness, interior sine envelope, and right-endpoint cusp of sonic-subsonic
steady states**: for every relaxation time `τ > 0` and subsonic doping profile `b ∈ L^∞(0, 1)`
with `1 < dopingLower b`, there exists a sonic-subsonic steady-state pair
`(ρ, E) ∈ C^{1/2}[0, 1] × H¹(0, 1)`, unique on `[0, 1] × H¹(0, 1)`, satisfying
`1 + m sin(π x) ≤ ρ(x) ≤ dopingUpper b` on `[0, 1]` with `m = subsonicSineConst τ (dopingLower b)`
(`0 < m < dopingUpper b - 1`, depending only on `τ` and `dopingLower b`) and exhibiting a
two-sided `(1 - x)^{1/2}` cusp and `-(1 - x)^{-1/2}` derivative blow-up near `x = 1`. -/
theorem existsUnique_sonicSubsonicSolution {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) :
    ∃ ρ : ℝ → ℝ, ∃ E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      IsSonicSubsonicPair τ b ρ E ∧
      (∀ ρ' : ℝ → ℝ, ∀ E' : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        IsSonicSubsonicPair τ b ρ' E' → Set.EqOn ρ' ρ (Set.Icc (0 : ℝ) 1) ∧ E' = E) ∧
      (∃ R : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ,
        ∀ t : Set.Icc (0 : ℝ) 1, R t = ρ t.1) ∧
      0 < subsonicSineConst τ (dopingLower b) ∧
      subsonicSineConst τ (dopingLower b) < dopingUpper b - 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        1 + subsonicSineConst τ (dopingLower b) * Real.sin (Real.pi * x) ≤ ρ x ∧
          ρ x ≤ dopingUpper b) ∧
      (∃ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₁ B₂ B₃ B₄ : ℝ,
        0 < B₁ ∧ B₁ < B₂ ∧ 0 < B₄ ∧ B₄ < B₃ ∧
        (∀ x ∈ Set.Icc (1 - δ₁) 1,
          B₁ * (1 - x) ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * (1 - x) ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Set.Ico (1 - δ₁) 1,
          -B₃ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ deriv ρ x ∧
            deriv ρ x ≤ -B₄ * (1 - x) ^ (-(1 / 2 : ℝ)))) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  obtain ⟨ρ, hsol⟩ := exists_interiorSubsonicSolution hτ hb hsub
  obtain ⟨E, hpair, _⟩ := existsUnique_sonicSubsonicPair_of_solution hb2 hsol
  refine ⟨ρ, E, hpair, fun ρ' E' hpair' ↦ eq_of_isSonicSubsonicPair hτ hb hpair' hpair,
    exists_holderSpace_density hτ hb hsub hsol,
    subsonicSineConst_pos hτ hsub,
    subsonicSineConst_lt_dopingUpper_sub_one hτ hb hsub,
    hsol.sine_bounds hτ hb hsub,
    right_boundary_singularity hτ hb hsub hsol⟩

/-! ### 2. Optimal Regularity and Semiconductor Boundary-Singularity Dichotomy -/

/-- **Optimal Hölder and Sobolev regularity and boundary-singularity dichotomy for sonic-subsonic
steady states**: for every relaxation time `τ > 0`, subsonic doping profile `b ∈ L^∞(0, 1)` with
`1 < dopingLower b`, and interior subsonic weak solution `ρ` with transformed potential
`w = transformedPotential ρ`:
1. **Hölder and Sobolev regularity**: `ρ ∈ C^{1/2}[0, 1]`, `w ∈ C^{1, 1/2}[0, 1]`, and for every
   `p : ℝ≥0∞` with `1 ≤ p < 2`, `ρ ∈ W^{1,p}(0, 1)` and `w ∈ W^{2,p}(0, 1)`.
2. **Optimality**: for every `ν > 1 / 2`, `ρ ∉ C^ν[0, 1]` and `w' ∉ C^ν[0, 1]`; for every
   `κ ≥ 2` (including `κ = ⊤`), `ρ ∉ W^{1,κ}(0, 1)` and `w ∉ W^{2,κ}(0, 1)`.
3. **Semiconductor effect on sonic boundary singularities**: near `x = 1`, `w_x(1) < 0` and `ρ`
   exhibits a two-sided `(1 - x)^{1/2}` cusp and `-(1 - x)^{-1/2}` derivative blow-up for **all**
   `τ > 0`; near `x = 0`, `w_x(0) > 0` and `ρ` develops the analogous `x^{1/2}` / `x^{-1/2}`
   singularity when `τ ≥ largeRelaxationThreshold (dopingLower b)`, whereas when
   `τ ≤ smallRelaxationThreshold (dopingUpper b)` one has `w_x(0) = 0`, `ρ(x) - 1 ≤ b̄ x` near `0`,
   and no `x^{1/2}` lower singularity occurs at `x = 0`. -/
theorem optimal_regularity_and_singularity_of_sonicSubsonicSolution {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    -- (1a) Hölder regularity of `ρ ∈ C^{1/2}[0, 1]` and `w ∈ C^{1, 1/2}[0, 1]`
    (∃ R : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, R t = ρ t.1) ∧
    (ContDiffOn ℝ 1 (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) ∧
      ∃ Wx : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ,
        ∀ t : Set.Icc (0 : ℝ) 1,
          Wx t = derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) t.1) ∧
    -- (1b) Sobolev regularity `ρ ∈ W^{1,p}(0, 1)` and `w ∈ W^{2,p}(0, 1)` for `1 ≤ p < 2`
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p < 2 →
      (∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p,
        (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ ∧
        (TauCeti.W1p.gradient R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          deriv ρ) ∧
      (∃ W₂ : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p 2,
        (TauCeti.Wkp.value 2 W₂ : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          transformedPotential ρ)) ∧
    -- (2a) Sharpness of Hölder exponent (`ν > 1 / 2`)
    (∀ ⦃ν : ℝ≥0⦄, (1 / 2 : ℝ≥0) < ν →
      (¬ ∃ K : ℝ≥0, HolderOnWith K ν ρ (Set.Icc (0 : ℝ) 1)) ∧
      (¬ ∃ R : TauCeti.HolderSpace ν (Set.Icc (0 : ℝ) 1) ℝ,
        ∀ t : Set.Icc (0 : ℝ) 1, R t = ρ t.1) ∧
      (¬ ∃ K : ℝ≥0, HolderOnWith K ν
        (derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1))) ∧
    -- (2b) Sharpness of Sobolev exponent (`κ ≥ 2`)
    (∀ (κ : ℝ≥0∞) [Fact (1 ≤ κ)], 2 ≤ κ →
      (¬ ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ κ,
        (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ) ∧
      (¬ ∃ W₂ : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ κ 2,
        (TauCeti.Wkp.value 2 W₂ : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          transformedPotential ρ)) ∧
    -- (3a) Universal right-endpoint singularity at `x = 1` for every `τ > 0`
    (derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) 1 < 0 ∧
      ∃ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₁ B₂ B₃ B₄ : ℝ,
        0 < B₁ ∧ B₁ < B₂ ∧ 0 < B₄ ∧ B₄ < B₃ ∧
        (∀ x ∈ Set.Icc (1 - δ₁) 1,
          B₁ * (1 - x) ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * (1 - x) ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Set.Ico (1 - δ₁) 1,
          -B₃ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ deriv ρ x ∧
            deriv ρ x ≤ -B₄ * (1 - x) ^ (-(1 / 2 : ℝ)))) ∧
    -- (3b) Large-relaxation left-endpoint singularity at `x = 0` (`τ ≥ largeRelaxationThreshold`)
    (largeRelaxationThreshold (dopingLower b) ≤ τ →
      0 < derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) 0 ∧
      ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₁ B₂ B₃ B₄ : ℝ,
        0 < B₁ ∧ B₁ < B₂ ∧ 0 < B₄ ∧ B₄ < B₃ ∧
        (∀ x ∈ Set.Icc 0 δ₀,
          B₁ * x ^ (1 / 2 : ℝ) ≤ ρ x - 1 ∧ ρ x - 1 ≤ B₂ * x ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Set.Ioc 0 δ₀,
          B₄ * x ^ (-(1 / 2 : ℝ)) ≤ deriv ρ x ∧ deriv ρ x ≤ B₃ * x ^ (-(1 / 2 : ℝ)))) ∧
    -- (3c) Small-relaxation absence of left-endpoint singularity (`τ ≤ smallRelaxationThreshold`)
    (τ ≤ smallRelaxationThreshold (dopingUpper b) →
      derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) 0 = 0 ∧
      (∀ x ∈ Set.Icc 0 ((dopingUpper b - 1) / dopingUpper b),
        ρ x - 1 ≤ dopingUpper b * x) ∧
      ¬ ∃ δ > 0, ∃ B₁ > 0, ∀ x ∈ Set.Icc 0 δ, B₁ * x ^ (1 / 2 : ℝ) ≤ ρ x - 1) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  refine ⟨exists_holderSpace_density hτ hb hsub hsol,
    ⟨contDiffOn_transformedPotential hτ hb2 hsol,
      exists_holderSpace_derivWithin_transformedPotential hτ hb hsub hsol⟩,
    fun p _ hp2 ↦ ⟨exists_w1p_density hτ hb hsub hsol hp2,
      let ⟨W₂, hW₂, _, _⟩ := exists_wkp_two_transformedPotential hτ hb hsub hsol hp2
      ⟨W₂, hW₂⟩⟩,
    fun ν hν ↦ ⟨not_holderOnWith_density_of_half_lt hτ hb hsub hsol hν,
      not_exists_holderSpace_density_of_half_lt hτ hb hsub hsol hν,
      not_holderOnWith_derivWithin_transformedPotential_of_half_lt hτ hb hsub hsol hν⟩,
    fun κ _ hκ ↦ ⟨not_exists_w1p_density_of_two_le hτ hb hsub hsol hκ,
      not_exists_wkp_two_transformedPotential_of_two_le hτ hb hsub hsol hκ⟩,
    ⟨derivWithin_transformedPotential_one_neg hτ hb hsub hsol,
      right_boundary_singularity hτ hb hsub hsol⟩,
    fun hτ_large ↦ ⟨derivWithin_transformedPotential_zero_pos hb hsub hτ_large hsol,
      left_boundary_singularity_of_large_relaxation hb hsub hτ_large hsol⟩,
    fun hτ_small ↦
      ⟨derivWithin_transformedPotential_zero_eq_zero_of_small_relaxation hτ hτ_small hb hsub hsol,
        density_sub_one_le_linear_of_small_relaxation hτ hτ_small hb hsub hsol,
        not_left_sqrt_singularity_of_small_relaxation hτ hτ_small hb hsub hsol⟩⟩

/-! ### 3. Uniqueness and Higher `W^{2,∞} ↪ C^{1,1}` Regularity of Pure Subsonic Solutions -/

private theorem two_ne_top_main : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

local instance instIsFiniteMeasureIooMain : IsFiniteMeasure (volume.restrict
    ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private def purePotentialLiftDeriv (s : ℝ) : ℝ :=
  1 / max s 1 - 1 / (max s 1) ^ 3

private theorem continuous_purePotentialLiftDeriv : Continuous purePotentialLiftDeriv := by
  refine (continuous_const.div (continuous_id.max continuous_const) fun s ↦ ?_).sub
    (continuous_const.div ((continuous_id.max continuous_const).pow 3) fun s ↦ ?_)
  · dsimp; linarith [le_max_right s 1]
  · dsimp; exact pow_ne_zero 3 (by linarith [le_max_right s 1])

private def purePotentialLift (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, purePotentialLiftDeriv s

private theorem hasDerivAt_purePotentialLift (t : ℝ) :
    HasDerivAt purePotentialLift (purePotentialLiftDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_purePotentialLiftDeriv.intervalIntegrable _ _)
    (continuous_purePotentialLiftDeriv.stronglyMeasurableAtFilter _ _)
    continuous_purePotentialLiftDeriv.continuousAt

private theorem contDiff_purePotentialLift : ContDiff ℝ 1 purePotentialLift :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_purePotentialLift t).differentiableAt, by
    simpa only [funext fun t ↦ (hasDerivAt_purePotentialLift t).deriv] using
      continuous_purePotentialLiftDeriv⟩

private theorem nnnorm_deriv_purePotentialLift_le (t : ℝ) :
    ‖deriv purePotentialLift t‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, (hasDerivAt_purePotentialLift t).deriv,
    purePotentialLiftDeriv, Real.norm_eq_abs]
  set m := max t 1
  have hm1 : 1 ≤ m := le_max_right t 1
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have h1 : 0 ≤ 1 / m - 1 / m ^ 3 := by
    have : 1 / m ^ 3 ≤ 1 / m :=
      div_le_div_of_nonneg_left zero_le_one hm_pos (by nlinarith [sq_nonneg (m - 1)])
    linarith
  have h2 : 1 / m - 1 / m ^ 3 ≤ 1 := by
    have : 1 / m ≤ 1 := div_le_one_of_le₀ hm1 hm_pos.le
    have : 0 ≤ 1 / m ^ 3 := by positivity
    linarith
  rw [abs_of_nonneg h1]
  exact h2

private theorem purePotentialLift_eq_potentialF_sub_half {r : ℝ} (hr : 1 ≤ r) :
    purePotentialLift r = potentialF r - 1 / 2 := by
  have h01 : ∫ s in (0 : ℝ)..1, purePotentialLiftDeriv s = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hs
    dsimp [purePotentialLiftDeriv]
    rw [max_eq_right hs.2]
    norm_num
  have h1r : ∫ s in (1 : ℝ)..r, purePotentialLiftDeriv s = potentialF r - 1 / 2 := by
    have hcongr : ∫ s in (1 : ℝ)..r, purePotentialLiftDeriv s =
        ∫ s in (1 : ℝ)..r, (1 / s - 1 / s ^ 3) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr] at hs
      dsimp [purePotentialLiftDeriv]
      rw [max_eq_left hs.1]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := potentialF) (f' := fun s ↦ 1 / s - 1 / s ^ 3)
      (fun s hs ↦ by
        rw [uIcc_of_le hr] at hs
        exact hasDerivAt_potentialF (zero_lt_one.trans_le hs.1))
      ((continuousOn_const.div continuousOn_id fun s hs ↦ by
          rw [uIcc_of_le hr] at hs; dsimp; linarith [hs.1]).sub
        (continuousOn_const.div (continuousOn_id.pow 3) fun s hs ↦ by
          rw [uIcc_of_le hr] at hs; dsimp
          exact pow_ne_zero 3 (by linarith [hs.1]))).intervalIntegrable
    rw [hftc, potentialF_one]
  dsimp [purePotentialLift]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_purePotentialLiftDeriv.intervalIntegrable 0 1)
    (continuous_purePotentialLiftDeriv.intervalIntegrable 1 r), h01, zero_add, h1r]

private theorem exists_pure_transformed_w1p {τ ρL ρR : ℝ} {b ρ : ℝ → ℝ}
    (hsol : IsPureSubsonicSolution τ ρL ρR b ρ) :
    ∃ W : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        transformedPotential ρ x - 1 / 2 =
          TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩) ∧
      ∀ φ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
        (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (transformedPotential ρ x))) *
            TauCeti.W1p.gradient φ x) +
        (∫ x in Ioo (0 : ℝ) 1,
          (potentialInv (transformedPotential ρ x) - b x) * TauCeti.W1p.value φ x) = 0 := by
  obtain ⟨_, _, ⟨ρMin, hρMin_gt, hρMin_le⟩, _, _, R, hRrep, hweak⟩ :=
    (isPureSubsonicSolution_def τ ρL ρR b ρ).mp hsol
  have hρ_ge1 : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ ρ x := fun x hx ↦ hρMin_gt.le.trans (hρMin_le x hx)
  let W : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.contDiffComp two_ne_top_main contDiff_purePotentialLift
      nnnorm_deriv_purePotentialLift_le intervalIntegral.integral_same R
  let wMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ purePotentialLift (TauCeti.W1p.intervalRepresentativeL zero_lt_one R t),
      contDiff_purePotentialLift.continuous.comp
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one R).continuous⟩
  have hW_rep_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one W = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one W wMap).2
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top_main contDiff_purePotentialLift
      nnnorm_deriv_purePotentialLift_le intervalIntegral.integral_same R,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one R] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hWrep : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      transformedPotential ρ x - 1 / 2 =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩ := by
    intro x hx
    rw [hW_rep_eq]
    change transformedPotential ρ x - 1 / 2 =
      purePotentialLift (TauCeti.W1p.intervalRepresentativeL zero_lt_one R ⟨x, hx⟩)
    rw [← hRrep x hx, purePotentialLift_eq_potentialF_sub_half (hρ_ge1 x hx),
      transformedPotential_apply]
  have hR_val_ae : (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ρ := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one R,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem),
      ← hRrep x (Ioo_subset_Icc_self hmem)]
  have hW_grad_ae : (TauCeti.W1p.gradient W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae two_ne_top_main contDiff_purePotentialLift
      nnnorm_deriv_purePotentialLift_le intervalIntegral.integral_same R, hR_val_ae,
      ae_restrict_mem measurableSet_Ioo] with x hx hRv hmem
    rw [hx, hRv, (hasDerivAt_purePotentialLift _).deriv, purePotentialLiftDeriv,
      max_eq_left (hρ_ge1 x (Ioo_subset_Icc_self hmem)), smul_eq_mul]
  refine ⟨W, hWrep, fun φ hφ0 ↦ ?_⟩
  refine Eq.trans ?_ (hweak φ hφ0)
  congr 1
  · refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hW_grad_ae, ae_restrict_mem measurableSet_Ioo] with x hxg hmem
    rw [hxg, transformedPotential_apply,
      potentialInv_potentialF (hρ_ge1 x (Ioo_subset_Icc_self hmem))]
  · refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hmem
    rw [transformedPotential_apply, potentialInv_potentialF (hρ_ge1 x (Ioo_subset_Icc_self hmem))]

/-- **Uniqueness of pure subsonic steady-state solutions**: for any `τ > 0`, `b ∈ L^∞(0, 1)`, and
boundary values `ρL, ρR > 1`, any two pure subsonic weak solutions `ρ₁, ρ₂` coincide everywhere on
`[0, 1]`. -/
theorem eqOn_of_isPureSubsonicSolution {τ ρL ρR : ℝ} (hτ : 0 < τ) {b ρ₁ ρ₂ : ℝ → ℝ}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol₁ : IsPureSubsonicSolution τ ρL ρR b ρ₁)
    (hsol₂ : IsPureSubsonicSolution τ ρL ρR b ρ₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Icc (0 : ℝ) 1) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  obtain ⟨_, _, ⟨ρMin₁, hMin₁_gt, hMin₁_le⟩, hρ₁0, hρ₁1, _⟩ :=
    (isPureSubsonicSolution_def τ ρL ρR b ρ₁).mp hsol₁
  obtain ⟨_, _, ⟨ρMin₂, hMin₂_gt, hMin₂_le⟩, hρ₂0, hρ₂1, _⟩ :=
    (isPureSubsonicSolution_def τ ρL ρR b ρ₂).mp hsol₂
  have hge₁ : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ ρ₁ x := fun x hx ↦ hMin₁_gt.le.trans (hMin₁_le x hx)
  have hge₂ : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ ρ₂ x := fun x hx ↦ hMin₂_gt.le.trans (hMin₂_le x hx)
  obtain ⟨W₁, hW₁rep, hweak₁⟩ := exists_pure_transformed_w1p hsol₁
  obtain ⟨W₂, hW₂rep, hweak₂⟩ := exists_pure_transformed_w1p hsol₂
  set u₁ := transformedPotential ρ₁
  set u₂ := transformedPotential ρ₂
  have hu₁_cont : ContinuousOn u₁ (Icc (0 : ℝ) 1) :=
    (continuousOn_potentialF.comp hsol₁.continuousOn fun x hx ↦ hge₁ x hx).congr
      fun x _ ↦ transformedPotential_apply ρ₁ x
  have hu₂_cont : ContinuousOn u₂ (Icc (0 : ℝ) 1) :=
    (continuousOn_potentialF.comp hsol₂.continuousOn fun x hx ↦ hge₂ x hx).congr
      fun x _ ↦ transformedPotential_apply ρ₂ x
  have hu₁_half : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ u₁ x := fun x hx ↦ by
    dsimp [u₁]; rw [transformedPotential_apply]; exact half_le_potentialF (hge₁ x hx)
  have hu₂_half : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ u₂ x := fun x hx ↦ by
    dsimp [u₂]; rw [transformedPotential_apply]; exact half_le_potentialF (hge₂ x hx)
  have hsub_weak : ∀ (W_a W_b : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
      (ua ub : ℝ → ℝ), ContinuousOn ua (Icc (0 : ℝ) 1) → ContinuousOn ub (Icc (0 : ℝ) 1) →
      (∀ φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient W_a x + 1 / (τ * potentialInv (ua x))) *
            TauCeti.W1p.gradient φ x) +
        (∫ x in Ioo (0 : ℝ) 1, (potentialInv (ua x) - b x) * TauCeti.W1p.value φ x) = 0) →
      (∀ φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient W_b x + 1 / (τ * potentialInv (ub x))) *
            TauCeti.W1p.gradient φ x) +
        (∫ x in Ioo (0 : ℝ) 1, (potentialInv (ub x) - b x) * TauCeti.W1p.value φ x) = 0) →
      ∀ φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient (W_a - W_b) x +
            (1 / (τ * potentialInv (ua x)) - 1 / (τ * potentialInv (ub x)))) *
            TauCeti.W1p.gradient φ x) +
        (∫ x in Ioo (0 : ℝ) 1,
          (potentialInv (ua x) - potentialInv (ub x)) * TauCeti.W1p.value φ x) ≤ 0 := by
    intro W_a W_b ua ub hua hub hwa hwb φ hφ0
    have hint_g : ∀ (W : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (u : ℝ → ℝ),
        ContinuousOn u (Icc (0 : ℝ) 1) →
        Integrable (fun x ↦
          (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (u x))) *
            TauCeti.W1p.gradient φ x) (volume.restrict (Ioo 0 1)) := by
      intro W u hu_c
      have h1 := (Lp.memLp (TauCeti.W1p.gradient W)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient φ))
      have h2 : Integrable (fun x ↦ 1 / (τ * potentialInv (u x)) * TauCeti.W1p.gradient φ x)
          (volume.restrict (Ioo 0 1)) := by
        refine (((Lp.memLp (TauCeti.W1p.gradient φ)).integrable Fact.out).norm.const_mul
          (1 / τ)).mono' ?_ ?_
        · have hc : ContinuousOn (fun x ↦ 1 / (τ * potentialInv (u x))) (Ioo 0 1) :=
            continuousOn_const.div (continuousOn_const.mul
              ((continuous_potentialInv.comp_continuousOn hu_c).mono Ioo_subset_Icc_self))
              fun x _ ↦ mul_ne_zero hτ.ne' (zero_lt_one.trans_le (one_le_potentialInv _)).ne'
          exact (hc.aestronglyMeasurable measurableSet_Ioo).mul (Lp.aestronglyMeasurable _)
        · filter_upwards with x
          have : 1 ≤ potentialInv (u x) := one_le_potentialInv _
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)) (abs_nonneg _)
      exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_v : ∀ u : ℝ → ℝ, ContinuousOn u (Icc (0 : ℝ) 1) →
        Integrable (fun x ↦ (potentialInv (u x) - b x) * TauCeti.W1p.value φ x)
          (volume.restrict (Ioo 0 1)) := by
      intro u hu_c
      have hfu :=
        (continuous_potentialInv.comp_continuousOn hu_c).memLp_restrict_of_subset_isCompact
          (μ := volume) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      exact (hfu.sub hb2).integrable_mul (Lp.memLp (TauCeti.W1p.value φ))
    have hgrad_sub : (TauCeti.W1p.gradient (W_a - W_b) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        ⇑(TauCeti.W1p.gradient W_a) - ⇑(TauCeti.W1p.gradient W_b) := by
      rw [TauCeti.W1p.gradient_sub W_a W_b]; exact Lp.coeFn_sub _ _
    have hsg : (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient (W_a - W_b) x +
          (1 / (τ * potentialInv (ua x)) - 1 / (τ * potentialInv (ub x)))) *
          TauCeti.W1p.gradient φ x) =
        (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient W_a x + 1 / (τ * potentialInv (ua x))) *
            TauCeti.W1p.gradient φ x) -
        (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient W_b x + 1 / (τ * potentialInv (ub x))) *
            TauCeti.W1p.gradient φ x) := by
      rw [← integral_sub (hint_g W_a ua hua) (hint_g W_b ub hub)]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hgrad_sub] with x hxg
      rw [hxg]; dsimp; ring
    have hsv : (∫ x in Ioo (0 : ℝ) 1,
        (potentialInv (ua x) - potentialInv (ub x)) * TauCeti.W1p.value φ x) =
        (∫ x in Ioo (0 : ℝ) 1, (potentialInv (ua x) - b x) * TauCeti.W1p.value φ x) -
        (∫ x in Ioo (0 : ℝ) 1, (potentialInv (ub x) - b x) * TauCeti.W1p.value φ x) := by
      rw [← integral_sub (hint_v ua hua) (hint_v ub hub)]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hsg, hsv]
    linarith [hwa φ hφ0, hwb φ hφ0]
  have h12 : ∀ x ∈ Icc (0 : ℝ) 1, u₁ x ≤ u₂ x := by
    refine degenerate_elliptic_comparison zero_lt_one hτ hu₁_cont hu₂_cont hu₁_half hu₂_half
      (by simp [u₁, u₂, transformedPotential_apply, hρ₁0, hρ₂0])
      (by simp [u₁, u₂, transformedPotential_apply, hρ₁1, hρ₂1]) (W₁ - W₂)
      (fun x hx ↦ by rw [map_sub, ContinuousMap.sub_apply, ← hW₁rep x hx, ← hW₂rep x hx]; ring)
      (fun φ hφ0 _ ↦ hsub_weak W₁ W₂ u₁ u₂ hu₁_cont hu₂_cont hweak₁ hweak₂ φ hφ0)
  have h21 : ∀ x ∈ Icc (0 : ℝ) 1, u₂ x ≤ u₁ x := by
    refine degenerate_elliptic_comparison zero_lt_one hτ hu₂_cont hu₁_cont hu₂_half hu₁_half
      (by simp [u₁, u₂, transformedPotential_apply, hρ₁0, hρ₂0])
      (by simp [u₁, u₂, transformedPotential_apply, hρ₁1, hρ₂1]) (W₂ - W₁)
      (fun x hx ↦ by rw [map_sub, ContinuousMap.sub_apply, ← hW₂rep x hx, ← hW₁rep x hx]; ring)
      (fun φ hφ0 _ ↦ hsub_weak W₂ W₁ u₂ u₁ hu₂_cont hu₁_cont hweak₂ hweak₁ φ hφ0)
  intro x hx
  have hueq : u₁ x = u₂ x := le_antisymm (h12 x hx) (h21 x hx)
  dsimp only [u₁, u₂] at hueq
  rw [transformedPotential_apply, transformedPotential_apply] at hueq
  simpa only [potentialInv_potentialF (hge₁ x hx), potentialInv_potentialF (hge₂ x hx)] using
    congrArg potentialInv hueq

/-- **Existence, uniqueness, and `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]` regularity of strictly subsonic
steady states**: for `τ > 0`, `ρL > 1`, `ρR > 1`, and `b ∈ L^∞(0, 1)` with `1 < dopingLower b`,
there exists a pure subsonic weak solution `ρ`, unique on `[0, 1]`, belonging to `W^{2,∞}(0, 1)`
and agreeing on `[0, 1]` with a `C^{1,1}[0, 1]` function with Lipschitz derivative on `[0, 1]`. -/
theorem existsUnique_pureSubsonicSolution_wkp_top_two_c11 {τ ρL ρR : ℝ}
    (hτ : 0 < τ) (hρL : 1 < ρL) (hρR : 1 < ρR) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) :
    ∃ ρ : ℝ → ℝ,
      IsPureSubsonicSolution τ ρL ρR b ρ ∧
      (∀ ρ' : ℝ → ℝ, IsPureSubsonicSolution τ ρL ρR b ρ' →
        Set.EqOn ρ' ρ (Set.Icc (0 : ℝ) 1)) ∧
      (∃ W : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2,
        (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ) ∧
      ∃ ρRep : ℝ → ℝ,
        Set.EqOn ρ ρRep (Set.Icc (0 : ℝ) 1) ∧
        ContDiffOn ℝ 1 ρRep (Set.Icc (0 : ℝ) 1) ∧
        (∃ L : ℝ≥0, HolderOnWith L 1 (deriv ρRep) (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨ρ, hρ⟩ := exists_pureSubsonicSolution hτ hρL hρR hb hsub
  obtain ⟨hW, hRep⟩ := hρ.exists_wkp_top_two_and_c11 hτ hb
  exact ⟨ρ, hρ, fun ρ' hρ' ↦ eqOn_of_isPureSubsonicSolution hτ hb hρ' hρ, hW, hRep⟩

/-! ### 4. Non-Vacuity: Spatially Varying Doping Profile Witnessing All Regimes -/

/-- Concrete spatially varying subsonic doping profile `b(x) = 2 + x` on `[0, 1]`. -/
def sampleSubsonicDoping (x : ℝ) : ℝ := 2 + x

/-- Unfolding identity for `sampleSubsonicDoping`. -/
theorem sampleSubsonicDoping_def (x : ℝ) : sampleSubsonicDoping x = 2 + x := by rfl

/-- `sampleSubsonicDoping` belongs to `L^∞(0, 1)`. -/
theorem memLp_sampleSubsonicDoping :
    MemLp sampleSubsonicDoping ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine memLp_top_of_bound
    (((continuous_const.add continuous_id).continuousOn).aestronglyMeasurable measurableSet_Ioo) 3
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, sampleSubsonicDoping_def, abs_of_pos (by linarith [hx.1])]
  linarith [hx.2]

/-- The essential infimum of `sampleSubsonicDoping` on `(0, 1)` is `2` (`> 1`). -/
theorem dopingLower_sampleSubsonicDoping : dopingLower sampleSubsonicDoping = 2 := by
  apply le_antisymm
  · by_contra hgt
    replace hgt : 2 < dopingLower sampleSubsonicDoping := not_le.mp hgt
    set ε : ℝ := min ((dopingLower sampleSubsonicDoping - 2) / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_dopingLower_le memLp_sampleSubsonicDoping)
    have hpos_meas : 0 < volume (Ioo (0 : ℝ) ε) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hne : (Ioo (0 : ℝ) ε ∩ {x | x ∈ Ioo (0 : ℝ) 1 →
        dopingLower sampleSubsonicDoping ≤ sampleSubsonicDoping x}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_compl : Ioo (0 : ℝ) ε ⊆
          {x | x ∈ Ioo (0 : ℝ) 1 →
            dopingLower sampleSubsonicDoping ≤ sampleSubsonicDoping x}ᶜ :=
        Set.subset_compl_iff_disjoint_right.2 (Set.disjoint_iff_inter_eq_empty.2 hempty)
      have hzero : volume (Ioo (0 : ℝ) ε) = 0 :=
        measure_mono_null hsub_compl (mem_ae_iff.mp hae)
      exact hpos_meas.ne' hzero
    obtain ⟨x, hx_ioo, hx_ge⟩ := hne
    have hge := hx_ge ⟨hx_ioo.1, hx_ioo.2.trans hε_lt1⟩
    rw [sampleSubsonicDoping_def] at hge
    have hx_le : x ≤ (dopingLower sampleSubsonicDoping - 2) / 2 :=
      hx_ioo.2.le.trans (min_le_left _ _)
    linarith
  · refine le_dopingLower_of_ae_le memLp_sampleSubsonicDoping ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [sampleSubsonicDoping_def]
    linarith [hx.1]

/-- The essential supremum of `sampleSubsonicDoping` on `(0, 1)` is `3`, confirming strict spatial
non-constancy `1 < dopingLower sampleSubsonicDoping < dopingUpper sampleSubsonicDoping`. -/
theorem dopingUpper_sampleSubsonicDoping : dopingUpper sampleSubsonicDoping = 3 := by
  apply le_antisymm
  · refine dopingUpper_le_of_ae_le memLp_sampleSubsonicDoping ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [sampleSubsonicDoping_def]
    linarith [hx.2]
  · by_contra hlt
    replace hlt : dopingUpper sampleSubsonicDoping < 3 := not_le.mp hlt
    set ε : ℝ := min ((3 - dopingUpper sampleSubsonicDoping) / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_le_dopingUpper memLp_sampleSubsonicDoping)
    have hpos_meas : 0 < volume (Ioo (1 - ε) 1) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hne : (Ioo (1 - ε) 1 ∩ {x | x ∈ Ioo (0 : ℝ) 1 →
        sampleSubsonicDoping x ≤ dopingUpper sampleSubsonicDoping}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_compl : Ioo (1 - ε) 1 ⊆
          {x | x ∈ Ioo (0 : ℝ) 1 →
            sampleSubsonicDoping x ≤ dopingUpper sampleSubsonicDoping}ᶜ :=
        Set.subset_compl_iff_disjoint_right.2 (Set.disjoint_iff_inter_eq_empty.2 hempty)
      have hzero : volume (Ioo (1 - ε) 1) = 0 :=
        measure_mono_null hsub_compl (mem_ae_iff.mp hae)
      exact hpos_meas.ne' hzero
    obtain ⟨x, hx_ioo, hx_le⟩ := hne
    have hle := hx_le ⟨by linarith [hx_ioo.1], hx_ioo.2⟩
    rw [sampleSubsonicDoping_def] at hle
    have hx_ge : 1 - (3 - dopingUpper sampleSubsonicDoping) / 2 ≤ x := by
      linarith [hx_ioo.1, min_le_left ((3 - dopingUpper sampleSubsonicDoping) / 2) (1 / 2)]
    linarith

/-- **Joint intended-domain instantiation**: the spatially varying subsonic doping profile
`sampleSubsonicDoping(x) = 2 + x` (`1 < 2 = dopingLower < dopingUpper = 3`) simultaneously
instantiates:
1. a unique sonic-subsonic solution in the **small-relaxation regime**
   (`τ = smallRelaxationThreshold 3`) possessing `C^{1/2}[0, 1] ∩ W^{1, 3/2}(0, 1)` regularity,
   sharpness (`∉ C^{3/4}[0, 1]`, `∉ W^{1, 2}(0, 1)`), a square-root singularity at `x = 1`, and
   **no** square-root singularity at `x = 0` (`w_x(0) = 0`);
2. a unique sonic-subsonic solution in the **large-relaxation regime**
   (`τ = largeRelaxationThreshold 2`) possessing **two-sided square-root singularities at both sonic
   endpoints `x = 0` and `x = 1`**;
3. a unique strictly subsonic solution (`ρ(0) = 2`, `ρ(1) = 3`) belonging to
   `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]`. -/
theorem sampleSubsonicDoping_instantiates_all_main_results :
    1 < dopingLower sampleSubsonicDoping ∧
    dopingLower sampleSubsonicDoping < dopingUpper sampleSubsonicDoping ∧
    (∃ ρSmall : ℝ → ℝ,
      IsInteriorSubsonicSolution (smallRelaxationThreshold 3) sampleSubsonicDoping ρSmall ∧
      (have : Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
       ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (ENNReal.ofReal (3 / 2 : ℝ)),
        (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          ρSmall) ∧
      (¬ ∃ K : ℝ≥0, HolderOnWith K (3 / 4 : ℝ≥0) ρSmall (Set.Icc (0 : ℝ) 1)) ∧
      (¬ ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          ρSmall) ∧
      derivWithin (transformedPotential ρSmall) (Set.Icc (0 : ℝ) 1) 1 < 0 ∧
      derivWithin (transformedPotential ρSmall) (Set.Icc (0 : ℝ) 1) 0 = 0 ∧
      ¬ ∃ δ > 0, ∃ B₁ > 0, ∀ x ∈ Set.Icc 0 δ, B₁ * x ^ (1 / 2 : ℝ) ≤ ρSmall x - 1) ∧
    (∃ ρLarge : ℝ → ℝ,
      IsInteriorSubsonicSolution (largeRelaxationThreshold 2) sampleSubsonicDoping ρLarge ∧
      derivWithin (transformedPotential ρLarge) (Set.Icc (0 : ℝ) 1) 1 < 0 ∧
      0 < derivWithin (transformedPotential ρLarge) (Set.Icc (0 : ℝ) 1) 0 ∧
      (∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ B₁ < B₂ ∧
        ∀ x ∈ Set.Icc 0 δ₀,
          B₁ * x ^ (1 / 2 : ℝ) ≤ ρLarge x - 1 ∧ ρLarge x - 1 ≤ B₂ * x ^ (1 / 2 : ℝ))) ∧
    (∃ ρPure : ℝ → ℝ,
      IsPureSubsonicSolution 1 2 3 sampleSubsonicDoping ρPure ∧
      ∃ W : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2,
        (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          ρPure) := by
  have hb := memLp_sampleSubsonicDoping
  have hlow : dopingLower sampleSubsonicDoping = 2 := dopingLower_sampleSubsonicDoping
  have hupp : dopingUpper sampleSubsonicDoping = 3 := dopingUpper_sampleSubsonicDoping
  have hsub : 1 < dopingLower sampleSubsonicDoping := by rw [hlow]; norm_num
  have hstrict : dopingLower sampleSubsonicDoping < dopingUpper sampleSubsonicDoping := by
    rw [hlow, hupp]; norm_num
  have hτ_small_pos : 0 < smallRelaxationThreshold 3 := smallRelaxationThreshold_pos (by norm_num)
  have hτ_small_le : smallRelaxationThreshold 3 ≤
      smallRelaxationThreshold (dopingUpper sampleSubsonicDoping) := by rw [hupp]
  obtain ⟨ρSmall, hsolSmall⟩ := exists_interiorSubsonicSolution hτ_small_pos hb hsub
  have hmainSmall :=
    optimal_regularity_and_singularity_of_sonicSubsonicSolution hτ_small_pos hb hsub hsolSmall
  have : Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
  have hp32 : ENNReal.ofReal (3 / 2 : ℝ) < 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).2 (by norm_num)
  obtain ⟨⟨R32, hR32, _⟩, _⟩ := hmainSmall.2.2.1 (ENNReal.ofReal (3 / 2 : ℝ)) hp32
  have hnotH := (hmainSmall.2.2.2.1 (by norm_num : (1 / 2 : ℝ≥0) < 3 / 4)).1
  have hnotW := (hmainSmall.2.2.2.2.1 2 le_rfl).1
  have hsmall0 := hmainSmall.2.2.2.2.2.2.2 hτ_small_le
  have hτ_large_pos : 0 < largeRelaxationThreshold 2 := largeRelaxationThreshold_pos (by norm_num)
  have hτ_large_ge : largeRelaxationThreshold (dopingLower sampleSubsonicDoping) ≤
      largeRelaxationThreshold 2 := by rw [hlow]
  obtain ⟨ρLarge, hsolLarge⟩ := exists_interiorSubsonicSolution hτ_large_pos hb hsub
  have hmainLarge :=
    optimal_regularity_and_singularity_of_sonicSubsonicSolution hτ_large_pos hb hsub hsolLarge
  obtain ⟨hdw0_pos, δ₀, hδ₀, B₁, B₂, _, _, hB₁, hB₁₂, _, _, hsing0, _⟩ :=
    hmainLarge.2.2.2.2.2.2.1 hτ_large_ge
  obtain ⟨ρPure, hρPure, _, hWPure, _⟩ :=
    existsUnique_pureSubsonicSolution_wkp_top_two_c11 (ρL := 2) (ρR := 3) zero_lt_one
      (by norm_num) (by norm_num) hb hsub
  exact ⟨hsub, hstrict,
    ⟨ρSmall, hsolSmall, ⟨R32, hR32⟩, hnotH, hnotW, hmainSmall.2.2.2.2.2.1.1, hsmall0.1,
      hsmall0.2.2⟩,
    ⟨ρLarge, hsolLarge, hmainLarge.2.2.2.2.2.1.1, hdw0_pos, δ₀, hδ₀, B₁, B₂, hB₁, hB₁₂, hsing0⟩,
    ⟨ρPure, hρPure, hWPure⟩⟩

end Papers.arxiv_2409_00990

end
