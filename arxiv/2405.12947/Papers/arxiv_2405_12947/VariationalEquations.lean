module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Variational Equations for Nonparametric Circle Catenaries

This module establishes the 1D Fundamental Lemma of Calculus of Variations, the Du Bois-Reymond
lemma, and the Euler--Lagrange variational characterizations for nonparametric circle catenaries
under standard Lean axioms:

1. **Fundamental Lemma of Calculus of Variations and Du Bois-Reymond Lemma**: $C^2$ cubic-bump
   constructions on compact intervals (`smoothBumpC2`), vanishing characterization for continuous
   multipliers against endpoint-vanishing $C^2$ variations
   (`eq_zero_on_Icc_of_integral_mul_eq_zero`), and constancy characterization against derivatives
   of endpoint-vanishing $C^2$ variations (`eq_const_on_Icc_of_integral_mul_deriv_eq_zero`).
2. **Nonparametric Variational Characterizations**: first-variation formula for
   `nonparamPowerEnergy` (`hasDerivAt_nonparamPowerEnergy`), equivalence between
   `IsPowerExtremal` and `IsPowerCatenaryODE` (`isPowerExtremal_iff_isPowerCatenaryODE`),
   exclusion of unit-circle contact via one-sided corner slopes (`isCircleCatenary_ne_one`), and
   unconditional equivalence between `IsCircleCatenary` and `IsCatenaryODE`
   (`isCircleCatenary_iff_isCatenaryODE`).

## Main declarations

- `Papers.arxiv_2405_12947.smoothBumpC2`, `Papers.arxiv_2405_12947.contDiff_smoothBumpC2`,
  `Papers.arxiv_2405_12947.smoothBumpC2_eq_zero_of_le`,
  `Papers.arxiv_2405_12947.smoothBumpC2_eq_zero_of_ge`,
  `Papers.arxiv_2405_12947.smoothBumpC2_nonneg`,
  `Papers.arxiv_2405_12947.smoothBumpC2_pos`,
  `Papers.arxiv_2405_12947.integral_smoothBumpC2_pos`
- `Papers.arxiv_2405_12947.eq_zero_on_Icc_of_integral_mul_eq_zero`,
  `Papers.arxiv_2405_12947.eq_const_on_Icc_of_integral_mul_deriv_eq_zero`
- `Papers.arxiv_2405_12947.hasDerivAt_nonparamPowerEnergy`,
  `Papers.arxiv_2405_12947.isPowerExtremal_iff_isPowerCatenaryODE`,
  `Papers.arxiv_2405_12947.corner_variation_contradiction`,
  `Papers.arxiv_2405_12947.isCircleCatenary_ne_one`,
  `Papers.arxiv_2405_12947.isCircleCatenary_iff_isCatenaryODE`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*):
- Section `\label{s2}` (`\label{pr1}`, `\eqref{eq2}`): `isCircleCatenary_ne_one`,
  `isCircleCatenary_iff_isCatenaryODE`.
- Section `\label{s3}` (`\eqref{e2}`, `\eqref{sol2}`): `hasDerivAt_nonparamPowerEnergy`,
  `isPowerExtremal_iff_isPowerCatenaryODE`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2405_12947

/-! ### 1. Fundamental Lemma of Calculus of Variations and Smooth Bump Engine -/

private def posLin (t : ℝ) : ℝ := if 0 ≤ t then 6 * t else 0
private def posSq (t : ℝ) : ℝ := if 0 ≤ t then 3 * t ^ 2 else 0
private def posCube (t : ℝ) : ℝ := if 0 ≤ t then t ^ 3 else 0

private lemma continuous_posLin : Continuous posLin := by
  refine continuous_if_le (f := fun _ : ℝ ↦ (0 : ℝ)) (g := id)
    (f' := fun t : ℝ ↦ 6 * t) (g' := fun _ : ℝ ↦ (0 : ℝ))
    continuous_const continuous_id
    (continuous_const.mul continuous_id).continuousOn continuousOn_const ?_
  intro x hx; have hx0 : x = 0 := hx.symm; subst hx0; norm_num

private lemma hasDerivAt_posSq (t : ℝ) : HasDerivAt posSq (posLin t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : posSq =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with x hx; simp [posSq, not_le.mpr hx]
    simpa [posLin, not_le.mpr ht] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, posSq, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, posLin, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc (by norm_num : (0 : ℝ) < 3))]
      with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    by_cases hh0 : 0 ≤ h
    · simp only [hh0, ↓reduceIte, Real.norm_eq_abs]
      rw [show |3 * h ^ 2| = 3 * |h| * |h| by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, sq]; ring]
      nlinarith [abs_nonneg h]
    · simp only [hh0, ↓reduceIte, Real.norm_eq_abs, abs_zero]; exact mul_nonneg hc.le (abs_nonneg h)
  · have heq : posSq =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with x hx; simp [posSq, hx.le]
    simpa [posLin, ht.le] using
      (((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma contDiff_posSq : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posSq t).differentiableAt, ?_⟩
  rw [show deriv posSq = posLin from funext fun t ↦ (hasDerivAt_posSq t).deriv]
  exact continuous_posLin

private lemma hasDerivAt_posCube (t : ℝ) : HasDerivAt posCube (posSq t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : posCube =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with x hx; simp [posCube, not_le.mpr hx]
    simpa [posSq, not_le.mpr ht] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, posCube, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, posSq, mul_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhc : |h| < c := hh.trans_le (min_le_right _ _)
    by_cases hh0 : 0 ≤ h
    · simp only [hh0, ↓reduceIte, Real.norm_eq_abs, abs_pow]
      have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
      calc |h| ^ 3 = |h| ^ 2 * |h| := by ring
        _ ≤ c * |h| := by nlinarith [abs_nonneg h]
    · simp only [hh0, ↓reduceIte, Real.norm_eq_abs, abs_zero]; exact mul_nonneg hc.le (abs_nonneg h)
  · have heq : posCube =ᶠ[𝓝 t] fun x ↦ x ^ 3 := by
      filter_upwards [lt_mem_nhds ht] with x hx; simp [posCube, hx.le]
    simpa [posSq, ht.le] using
      ((hasDerivAt_pow 3 t).congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma contDiff_posCube : ContDiff ℝ 2 posCube := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posCube t).differentiableAt, by simp, ?_⟩
  rw [show deriv posCube = posSq from funext fun t ↦ (hasDerivAt_posCube t).deriv]
  exact contDiff_posSq

/-- Compactly supported $C^2$ cubic bump function $(s - a)_+^3 (b - s)_+^3$ on $[a, b]$. -/
def smoothBumpC2 (a b s : ℝ) : ℝ := posCube (s - a) * posCube (b - s)

/-- Regularity of `smoothBumpC2 a b`: it is twice continuously differentiable on $\mathbb{R}$. -/
theorem contDiff_smoothBumpC2 (a b : ℝ) : ContDiff ℝ 2 (smoothBumpC2 a b) :=
  (contDiff_posCube.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_posCube.comp (contDiff_const.sub contDiff_id))

/-- `smoothBumpC2 a b s` vanishes for $s \le a$. -/
theorem smoothBumpC2_eq_zero_of_le {a b s : ℝ} (hs : s ≤ a) : smoothBumpC2 a b s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp [smoothBumpC2, posCube]
  · simp [smoothBumpC2, posCube, not_le.mpr (sub_neg.mpr hlt)]

/-- `smoothBumpC2 a b s` vanishes for $b \le s$. -/
theorem smoothBumpC2_eq_zero_of_ge {a b s : ℝ} (hs : b ≤ s) : smoothBumpC2 a b s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp [smoothBumpC2, posCube]
  · simp [smoothBumpC2, posCube, not_le.mpr (sub_neg.mpr hlt)]

/-- `smoothBumpC2 a b s` is everywhere nonnegative. -/
theorem smoothBumpC2_nonneg (a b s : ℝ) : 0 ≤ smoothBumpC2 a b s := by
  have h : ∀ t, 0 ≤ posCube t := fun t ↦ by
    unfold posCube
    split_ifs with ht
    · exact pow_nonneg ht 3
    · exact le_rfl
  exact mul_nonneg (h _) (h _)

/-- `smoothBumpC2 a b s` is strictly positive on the open interval $(a, b)$. -/
theorem smoothBumpC2_pos {a b s : ℝ} (hs : s ∈ Set.Ioo a b) : 0 < smoothBumpC2 a b s := by
  have h1 : 0 < s - a := sub_pos.mpr hs.1
  have h2 : 0 < b - s := sub_pos.mpr hs.2
  simp [smoothBumpC2, posCube, h1.le, h2.le, pow_pos h1, pow_pos h2]

/-- The integral of `smoothBumpC2 a b` over $[a, b]$ is strictly positive when $a < b$. -/
theorem integral_smoothBumpC2_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ s in a..b, smoothBumpC2 a b s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((contDiff_smoothBumpC2 a b).continuous.intervalIntegrable a b)
    (fun _ hx ↦ smoothBumpC2_pos hx) hab

/-- **1D Fundamental Lemma of Calculus of Variations**: if $g \colon \mathbb{R} \to \mathbb{R}$ is
continuous on $[s_1, s_2]$ ($s_1 < s_2$) and $\int_{s_1}^{s_2} g(s) \eta(s)\, ds = 0$ for every
$C^2$ variation $\eta \colon \mathbb{R} \to \mathbb{R}$ with $\eta(s_1) = \eta(s_2) = 0$, then
$g(s) = 0$ for all $s \in [s_1, s_2]$. -/
theorem eq_zero_on_Icc_of_integral_mul_eq_zero {s₁ s₂ : ℝ} (hs : s₁ < s₂) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc s₁ s₂))
    (hint : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
      (∫ s in s₁..s₂, g s * η s) = 0) :
    ∀ s ∈ Set.Icc s₁ s₂, g s = 0 := by
  have hIoo : ∀ s ∈ Set.Ioo s₁ s₂, g s = 0 := by
    intro s₀ hs₀; by_contra hne
    have hcont_at : ContinuousAt g s₀ := hg.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
    have hnhds : ∀ᶠ s in 𝓝 s₀, (0 < g s₀ → 0 < g s) ∧ (g s₀ < 0 → g s < 0) := by
      refine Eventually.and ?_ ?_
      · by_cases hp : 0 < g s₀
        · exact (hcont_at.eventually (lt_mem_nhds hp)).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ absurd h hp
      · by_cases hn : g s₀ < 0
        · exact (hcont_at.eventually (gt_mem_nhds hn)).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ absurd h hn
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hnhds.and (Ioo_mem_nhds hs₀.1 hs₀.2))
    let a : ℝ := s₀ - δ / 2
    let b : ℝ := s₀ + δ / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hab_sub : Set.Icc a b ⊆ Metric.ball s₀ δ := by
      intro x hx; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
    have hs₁a : s₁ < a := (hball a (hab_sub ⟨le_rfl, hab.le⟩)).2.1
    have hbs₂ : b < s₂ := (hball b (hab_sub ⟨hab.le, le_rfl⟩)).2.2
    let η := smoothBumpC2 a b
    have hη_cd : ContDiff ℝ 2 η := contDiff_smoothBumpC2 a b
    have hzero := hint η hη_cd (smoothBumpC2_eq_zero_of_le hs₁a.le)
      (smoothBumpC2_eq_zero_of_ge hbs₂.le)
    have hint_gη : ∀ u v : ℝ, u ∈ Set.Icc s₁ s₂ → v ∈ Set.Icc s₁ s₂ →
        IntervalIntegrable (fun s ↦ g s * η s) MeasureTheory.volume u v := fun u v hu hv ↦
      ((hg.mono (Set.uIcc_subset_Icc hu hv)).mul hη_cd.continuous.continuousOn).intervalIntegrable
    have hleft : (∫ s in s₁..a, g s * η s) = 0 := by
      have hc : (∫ s in s₁..a, g s * η s) = ∫ _ in s₁..a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr ?_; rw [Set.uIcc_of_le hs₁a.le]
        intro s hs_mem; change g s * smoothBumpC2 a b s = 0
        rw [smoothBumpC2_eq_zero_of_le hs_mem.2, mul_zero]
      simpa using hc
    have hright : (∫ s in b..s₂, g s * η s) = 0 := by
      have hc : (∫ s in b..s₂, g s * η s) = ∫ _ in b..s₂, (0 : ℝ) := by
        refine intervalIntegral.integral_congr ?_; rw [Set.uIcc_of_le hbs₂.le]
        intro s hs_mem; change g s * smoothBumpC2 a b s = 0
        rw [smoothBumpC2_eq_zero_of_ge hs_mem.1, mul_zero]
      simpa using hc
    have hsplit : (∫ s in s₁..s₂, g s * η s) = ∫ s in a..b, g s * η s := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_gη s₁ a ⟨le_rfl, hs.le⟩ ⟨hs₁a.le, hbs₂.le.trans' hab.le⟩)
        (hint_gη a s₂ ⟨hs₁a.le, hbs₂.le.trans' hab.le⟩ ⟨hs.le, le_rfl⟩)).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_gη a b ⟨hs₁a.le, hbs₂.le.trans' hab.le⟩ ⟨hs₁a.le.trans hab.le, hbs₂.le⟩)
        (hint_gη b s₂ ⟨hs₁a.le.trans hab.le, hbs₂.le⟩ ⟨hs.le, le_rfl⟩)).symm
      rw [h1, h2, hleft, hright, zero_add, add_zero]
    rw [hsplit] at hzero
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg_int : 0 < ∫ s in a..b, -(g s * η s) := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (hint_gη a b ⟨hs₁a.le, hbs₂.le.trans' hab.le⟩ ⟨hs₁a.le.trans hab.le, hbs₂.le⟩).neg
          (fun s hs_ab ↦ ?_) hab
        have hg_neg := (hball s (hab_sub (Set.Ioo_subset_Icc_self hs_ab))).1.2 hneg
        have hη_pos := smoothBumpC2_pos hs_ab; nlinarith
      rw [intervalIntegral.integral_neg, hzero, neg_zero] at hneg_int; exact lt_irrefl 0 hneg_int
    · have hpos_int : 0 < ∫ s in a..b, g s * η s :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          (hint_gη a b ⟨hs₁a.le, hbs₂.le.trans' hab.le⟩ ⟨hs₁a.le.trans hab.le, hbs₂.le⟩)
          (fun s hs_ab ↦ mul_pos ((hball s (hab_sub (Set.Ioo_subset_Icc_self hs_ab))).1.1 hpos)
            (smoothBumpC2_pos hs_ab)) hab
      rw [hzero] at hpos_int; exact lt_irrefl 0 hpos_int
  exact Set.EqOn.of_subset_closure hIoo hg continuousOn_const Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo hs.ne])

/-- **1D Du Bois-Reymond Lemma**: if $g \colon \mathbb{R} \to \mathbb{R}$ is continuous on
$[s_1, s_2]$ ($s_1 < s_2$) and $\int_{s_1}^{s_2} g(s) \eta'(s)\, ds = 0$ for every $C^2$ variation
$\eta \colon \mathbb{R} \to \mathbb{R}$ with $\eta(s_1) = \eta(s_2) = 0$, then $g$ is constant on
$[s_1, s_2]$. -/
theorem eq_const_on_Icc_of_integral_mul_deriv_eq_zero {s₁ s₂ : ℝ} (hs : s₁ < s₂) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc s₁ s₂))
    (hint : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
      (∫ s in s₁..s₂, g s * deriv η s) = 0) :
    ∀ a ∈ Set.Icc s₁ s₂, ∀ b ∈ Set.Icc s₁ s₂, g a = g b := by
  set φ := smoothBumpC2 s₁ s₂
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_smoothBumpC2 s₁ s₂
  set Cφ : ℝ := ∫ t in s₁..s₂, φ t
  have hCφ_pos : 0 < Cφ := integral_smoothBumpC2_pos hs
  set c : ℝ := (∫ t in s₁..s₂, g t * φ t) / Cφ
  have hg_sub : ∀ s ∈ Set.Icc s₁ s₂, g s - c = 0 := by
    refine eq_zero_on_Icc_of_integral_mul_eq_zero hs (hg.sub continuousOn_const) ?_
    intro ξ hξ hξ₁ hξ₂
    set k : ℝ := (∫ t in s₁..s₂, ξ t) / Cφ
    let ψ : ℝ → ℝ := fun t ↦ ξ t - k * φ t
    have hψ_cd : ContDiff ℝ 2 ψ := hξ.sub (contDiff_const.mul hφ_cd)
    let η : ℝ → ℝ := fun s ↦ ∫ t in s₁..s, ψ t
    have hη_deriv : ∀ s : ℝ, HasDerivAt η (ψ s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hψ_cd.continuous.intervalIntegrable _ _)
        (hψ_cd.continuous.stronglyMeasurableAtFilter _ _) hψ_cd.continuous.continuousAt
    have hderiv_eq : deriv η = ψ := funext fun s ↦ (hη_deriv s).deriv
    have hη_cd : ContDiff ℝ 2 η :=
      (by rw [contDiff_succ_iff_deriv]
          exact ⟨fun s ↦ (hη_deriv s).differentiableAt, by simp, hderiv_eq ▸ hψ_cd⟩ :
        ContDiff ℝ (2 + 1 : WithTop ℕ∞) η).of_le (by norm_num)
    have hη₂ : η s₂ = 0 := by
      change (∫ t in s₁..s₂, (ξ t - k * φ t)) = 0
      rw [intervalIntegral.integral_sub (hξ.continuous.intervalIntegrable _ _)
        ((contDiff_const.mul hφ_cd).continuous.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      change (∫ t in s₁..s₂, ξ t) - k * Cφ = 0
      rw [div_mul_cancel₀ _ hCφ_pos.ne', sub_self]
    have h0 := hint η hη_cd intervalIntegral.integral_same hη₂
    rw [hderiv_eq] at h0
    have hint_gξ : IntervalIntegrable (fun s ↦ g s * ξ s) MeasureTheory.volume s₁ s₂ :=
      (hg.mul hξ.continuous.continuousOn).intervalIntegrable_of_Icc hs.le
    have hint_gφ : IntervalIntegrable (fun s ↦ g s * φ s) MeasureTheory.volume s₁ s₂ :=
      (hg.mul hφ_cd.continuous.continuousOn).intervalIntegrable_of_Icc hs.le
    have hint_cξ : IntervalIntegrable (fun s ↦ c * ξ s) MeasureTheory.volume s₁ s₂ :=
      (continuous_const.mul hξ.continuous).intervalIntegrable s₁ s₂
    have hexpand : (∫ s in s₁..s₂, g s * ψ s) =
        (∫ s in s₁..s₂, g s * ξ s) - k * (∫ s in s₁..s₂, g s * φ s) := by
      have hcongr : (fun s ↦ g s * ψ s) = fun s ↦ g s * ξ s - k * (g s * φ s) := by
        ext s; dsimp [ψ]; ring
      rw [hcongr, intervalIntegral.integral_sub hint_gξ (hint_gφ.const_mul k),
        intervalIntegral.integral_const_mul]
    rw [hexpand] at h0
    have hkc : k * (∫ s in s₁..s₂, g s * φ s) = c * (∫ s in s₁..s₂, ξ s) := by dsimp [k, c]; ring
    have hsub : (fun s ↦ (g s - c) * ξ s) = fun s ↦ g s * ξ s - c * ξ s := by ext s; ring
    rw [hsub, intervalIntegral.integral_sub hint_gξ hint_cξ, intervalIntegral.integral_const_mul,
      ← hkc]
    exact h0
  intro a ha b hb; linarith [hg_sub a ha, hg_sub b hb]

/-! ### 2. Parametric Differentiation Engine and Nonparametric Variational Characterizations -/

private lemma hasDerivAt_integral_of_continuousOn_deriv {F F' : ℝ → ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hF_cont : ContinuousOn F.uncurry (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂))
    (hF'_cont : ContinuousOn F'.uncurry (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂))
    (hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun t ↦ F t s) (F' ε s) ε) :
    HasDerivAt (fun ε ↦ ∫ s in s₁..s₂, F ε s) (∫ s in s₁..s₂, F' 0 s) 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hF'_cont.norm
  have huIoc : Set.uIoc s₁ s₂ ⊆ Set.Icc s₁ s₂ := by
    rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self
  have hball_sub : Metric.ball (0 : ℝ) δ ⊆ Metric.closedBall (0 : ℝ) δ :=
    Metric.ball_subset_closedBall
  have h0_cb : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) δ := Metric.mem_closedBall_self hδ.le
  have hF0_cont : ContinuousOn (F 0) (Set.Icc s₁ s₂) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs_mem ↦ ⟨h0_cb, hs_mem⟩
  have hF'0_cont : ContinuousOn (F' 0) (Set.Icc s₁ s₂) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs_mem ↦ ⟨h0_cb, hs_mem⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds (0 : ℝ) hδ) ?_ (hF0_cont.intervalIntegrable_of_Icc hs) ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
    have hε_cont : ContinuousOn (F ε) (Set.Icc s₁ s₂) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs_mem ↦ ⟨hball_sub hε, hs_mem⟩
    exact (hε_cont.aestronglyMeasurable measurableSet_Icc).mono_set huIoc
  · exact (hF'0_cont.aestronglyMeasurable measurableSet_Icc).mono_set huIoc
  · refine Filter.Eventually.of_forall fun s hs_mem ε hε ↦ ?_
    exact hB ⟨(ε, s), ⟨hball_sub hε, huIoc hs_mem⟩, rfl⟩
  · exact Filter.Eventually.of_forall fun s hs_mem ε hε ↦ hdiff ε hε s (huIoc hs_mem)

/-- The derivative of a $C^2$ function at $s$ is $C^1$ at $s$. -/
theorem contDiffAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) : ContDiffAt ℝ 1 (deriv f) s := by
  have hf' : ContDiffAt ℝ ((1 : ℕ) + 1) f s := hf
  obtain ⟨f', ⟨u, hu, hfd⟩, hcd'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf'
  have heq : deriv f =ᶠ[𝓝 s] fun t ↦ f' t 1 := by
    filter_upwards [hu] with t ht using (hfd t ht).hasDerivAt.deriv
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s
    hcd').congr_of_eventuallyEq heq

/-- The derivative of a $C^2$ function at $s$ is differentiable at $s$. -/
theorem differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) : DifferentiableAt ℝ (deriv f) s :=
  (contDiffAt_deriv_of_contDiffAt_two hf).differentiableAt one_ne_zero

/-- The second derivative of a $C^2$ function at $s$ is continuous at $s$. -/
theorem continuousAt_deriv_deriv_of_contDiffAt_two {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) : ContinuousAt (deriv (deriv f)) s := by
  have h1 : ContDiffAt ℝ ((0 : ℕ) + 1) (deriv f) s := contDiffAt_deriv_of_contDiffAt_two hf
  obtain ⟨f'', ⟨u, hu, hfd⟩, hcd''⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h1
  have heq : deriv (deriv f) =ᶠ[𝓝 s] fun t ↦ f'' t 1 := by
    filter_upwards [hu] with t ht using (hfd t ht).hasDerivAt.deriv
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
    hcd''.continuousAt).congr_of_eventuallyEq heq

/-- The derivative of a globally $C^2$ function on $\mathbb{R}$ is $C^1$. -/
theorem contDiff_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((1 : ℕ) + 1) f)).2.2

/-- The second derivative of a globally $C^2$ function on $\mathbb{R}$ is continuous. -/
theorem continuous_deriv_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv f) := contDiff_deriv_of_contDiff_two hf
  exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous

/-- Derivative of $t \mapsto |u(t)|^\alpha$ at a point $t_0$ where $u(t_0) \ne 0$. -/
theorem hasDerivAt_abs_rpow_const {u : ℝ → ℝ} {u' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hu0 : u t₀ ≠ 0) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |u t| ^ α) (α * |u t₀| ^ α / u t₀ * u') t₀ := by
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have heq : (fun t : ℝ ↦ |u t| ^ α) =ᶠ[𝓝 t₀] fun t ↦ (-u t) ^ α := by
      filter_upwards [hu.continuousAt.eventually (gt_mem_nhds hneg)] with t ht
      rw [abs_of_neg ht]
    have hnpos : 0 < -u t₀ := neg_pos.mpr hneg
    have hd : HasDerivAt (fun t : ℝ ↦ (-u t) ^ α) (-u' * α * (-u t₀) ^ (α - 1)) t₀ :=
      hu.neg.rpow_const (Or.inl hnpos.ne')
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [Real.rpow_sub_one hnpos.ne' α, abs_of_neg hneg]
    have hu0' : u t₀ ≠ 0 := hneg.ne
    field_simp [hu0']
  · have heq : (fun t : ℝ ↦ |u t| ^ α) =ᶠ[𝓝 t₀] fun t ↦ (u t) ^ α := by
      filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
      rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (u t) ^ α) (u' * α * (u t₀) ^ (α - 1)) t₀ :=
      hu.rpow_const (Or.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [Real.rpow_sub_one hpos.ne' α, abs_of_pos hpos]
    ring

/-- Uniform nonvanishing margin on a compact interval $[s_1, s_2]$ under linear perturbations
$f(s) + \varepsilon g(s)$ for $|\varepsilon| \le \delta$. -/
theorem exists_uniform_perturbation_bound {f g : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hf : ContinuousOn f (Set.Icc s₁ s₂)) (hg : ContinuousOn g (Set.Icc s₁ s₂))
    (hf0 : ∀ s ∈ Set.Icc s₁ s₂, f s ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
      f s + ε * g s ≠ 0 := by
  obtain ⟨sₘ, hsₘ, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs) hf.abs
  have hm_pos : 0 < |f sₘ| := abs_pos.mpr (hf0 sₘ hsₘ)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg.abs
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
  refine ⟨|f sₘ| / (2 * M'), div_pos hm_pos (by positivity), fun ε hε s hs_mem ↦ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hε
  have hgs : |g s| ≤ M' := by
    have h1 : |g s| ≤ M := hM ⟨s, hs_mem, rfl⟩
    dsimp [M']; linarith [le_max_left M 0]
  have hε_abs : |ε| ≤ |f sₘ| / (2 * M') := abs_le.mpr hε
  have hprod : |ε * g s| ≤ |f sₘ| / 2 := by
    rw [abs_mul]
    calc
      |ε| * |g s| ≤ (|f sₘ| / (2 * M')) * M' :=
        mul_le_mul hε_abs hgs (abs_nonneg _) (div_nonneg hm_pos.le (by positivity))
      _ = |f sₘ| / 2 := by field_simp [hM'_pos.ne']
  have hfs : |f sₘ| ≤ |f s| := hmin hs_mem
  intro heq
  have h0 : |f s| ≤ |ε * g s| := by
    have hrew : f s = -(ε * g s) := eq_neg_of_add_eq_zero_left heq
    rw [hrew, abs_neg]
  linarith

private lemma rpow_three_halves_eq_mul_sq {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Positive-or-signed Euler--Lagrange multiplier weight
$r(s) |r(s) - 1|^\alpha / ((r(s) - 1)(r(s)^2 + r'(s)^2)^{3/2})$ for `nonparamPowerEnergy α`. -/
noncomputable def nonparamPowerELWeight (α : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  r s * |r s - 1| ^ α / ((r s - 1) * (r s ^ 2 + deriv r s ^ 2) ^ ((3 : ℝ) / 2))

/-- Unfolding identity for `nonparamPowerELWeight`. -/
theorem nonparamPowerELWeight_def (α : ℝ) (r : ℝ → ℝ) (s : ℝ) :
    nonparamPowerELWeight α r s =
      r s * |r s - 1| ^ α / ((r s - 1) * (r s ^ 2 + deriv r s ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- Second-order Euler--Lagrange differential equation residual
$r(r - 1) r'' - (((\alpha + 2) r - 2) r'^2 + ((\alpha + 1) r - 1) r^2)$ for
`nonparamPowerEnergy α`. -/
noncomputable def nonparamPowerODEResidual (α : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  r s * (r s - 1) * deriv (deriv r) s -
    (((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2)

/-- Unfolding identity for `nonparamPowerODEResidual`. -/
theorem nonparamPowerODEResidual_def (α : ℝ) (r : ℝ → ℝ) (s : ℝ) :
    nonparamPowerODEResidual α r s =
      r s * (r s - 1) * deriv (deriv r) s -
        (((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2) := by rfl

private lemma nonparamPowerELWeight_ne_zero {α : ℝ} {r : ℝ → ℝ} {s : ℝ}
    (hr0 : 0 < r s) (hr1 : r s ≠ 1) : nonparamPowerELWeight α r s ≠ 0 := by
  rw [nonparamPowerELWeight_def]
  have hsub : r s - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have habs_pos : 0 < |r s - 1| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hsub) α
  have hD_pos : 0 < r s ^ 2 + deriv r s ^ 2 := by positivity
  have hrpow_pos : 0 < (r s ^ 2 + deriv r s ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hD_pos _
  exact div_ne_zero (mul_ne_zero hr0.ne' habs_pos.ne') (mul_ne_zero hsub hrpow_pos.ne')

private lemma continuousOn_abs_sub_one_rpow {α s₁ s₂ : ℝ} {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Icc s₁ s₂)) (hr1 : ∀ s ∈ Set.Icc s₁ s₂, r s ≠ 1) :
    ContinuousOn (fun s ↦ |r s - 1| ^ α) (Set.Icc s₁ s₂) :=
  ((hr_cont.sub continuousOn_const).abs).rpow_const fun s hs ↦
    Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (hr1 s hs)))

private lemma continuousOn_sqrt_sum_sq {s₁ s₂ : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc s₁ s₂)) (hg : ContinuousOn g (Set.Icc s₁ s₂)) :
    ContinuousOn (fun s ↦ √(f s ^ 2 + g s ^ 2)) (Set.Icc s₁ s₂) :=
  ((hf.pow 2).add (hg.pow 2)).sqrt

private lemma continuousOn_nonparamPowerELWeight {α : ℝ} {r : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hr_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 r s)
    (hdom : ∀ s ∈ Set.Icc s₁ s₂, 0 < r s ∧ r s ≠ 1) :
    ContinuousOn (nonparamPowerELWeight α r) (Set.Icc s₁ s₂) := by
  have hr_cont : ContinuousOn r (Set.Icc s₁ s₂) :=
    fun s hs ↦ (hr_cd s hs).continuousAt.continuousWithinAt
  have hdr_cont : ContinuousOn (deriv r) (Set.Icc s₁ s₂) :=
    fun s hs ↦
      (differentiableAt_deriv_of_contDiffAt_two (hr_cd s hs)).continuousAt.continuousWithinAt
  have hnum : ContinuousOn (fun s ↦ r s * |r s - 1| ^ α) (Set.Icc s₁ s₂) :=
    hr_cont.mul (continuousOn_abs_sub_one_rpow hr_cont fun s hs ↦ (hdom s hs).2)
  have hden : ContinuousOn
      (fun s ↦ (r s - 1) * (r s ^ 2 + deriv r s ^ 2) ^ ((3 : ℝ) / 2)) (Set.Icc s₁ s₂) := by
    refine (hr_cont.sub continuousOn_const).mul
      (((hr_cont.pow 2).add (hdr_cont.pow 2)).rpow_const fun s hs ↦ Or.inl ?_)
    have hr0 := (hdom s hs).1
    dsimp
    positivity
  exact hnum.div hden fun s hs ↦ by
    have hr0 := (hdom s hs).1
    have hD : 0 < r s ^ 2 + deriv r s ^ 2 := by positivity
    exact mul_ne_zero (sub_ne_zero.mpr (hdom s hs).2) (Real.rpow_pos_of_pos hD _).ne'

private lemma continuousOn_nonparamPowerODEResidual {α : ℝ} {r : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hr_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 r s) :
    ContinuousOn (nonparamPowerODEResidual α r) (Set.Icc s₁ s₂) := by
  have hr_cont : ContinuousOn r (Set.Icc s₁ s₂) :=
    fun s hs ↦ (hr_cd s hs).continuousAt.continuousWithinAt
  have hdr_cont : ContinuousOn (deriv r) (Set.Icc s₁ s₂) :=
    fun s hs ↦
      (differentiableAt_deriv_of_contDiffAt_two (hr_cd s hs)).continuousAt.continuousWithinAt
  have hddr_cont : ContinuousOn (deriv (deriv r)) (Set.Icc s₁ s₂) :=
    fun s hs ↦ (continuousAt_deriv_deriv_of_contDiffAt_two (hr_cd s hs)).continuousWithinAt
  unfold nonparamPowerODEResidual
  exact ((hr_cont.mul (hr_cont.sub continuousOn_const)).mul hddr_cont).sub
    ((((continuousOn_const.mul hr_cont).sub continuousOn_const).mul (hdr_cont.pow 2)).add
      (((continuousOn_const.mul hr_cont).sub continuousOn_const).mul (hr_cont.pow 2)))

/-- First variation of `nonparamPowerEnergy α` along `r + ε • η` at `ε = 0`, integrated by parts
into `-∫ s in s₁..s₂, (nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) * η s`. -/
theorem hasDerivAt_nonparamPowerEnergy (α : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {r η : ℝ → ℝ}
    (hr_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 r s)
    (hdom : ∀ s ∈ Set.Icc s₁ s₂, 0 < r s ∧ r s ≠ 1)
    (hη_cd : ContDiff ℝ 2 η) (hη₁ : η s₁ = 0) (hη₂ : η s₂ = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ nonparamPowerEnergy α s₁ s₂ (fun s ↦ r s + ε * η s))
      (-∫ s in s₁..s₂,
        (nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) * η s)
      0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simpa [nonparamPowerEnergy_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hr_cont : ContinuousOn r (Set.Icc s₁ s₂) :=
    fun s hs_mem ↦ (hr_cd s hs_mem).continuousAt.continuousWithinAt
  have hdr_cont : ContinuousOn (deriv r) (Set.Icc s₁ s₂) :=
    fun s hs_mem ↦
      (differentiableAt_deriv_of_contDiffAt_two (hr_cd s hs_mem)).continuousAt.continuousWithinAt
  have hη_cont : Continuous η := hη_cd.continuous
  have hdη_cont : Continuous (deriv η) := (contDiff_deriv_of_contDiff_two hη_cd).continuous
  obtain ⟨δ₁, hδ₁, hsub_ne⟩ := exists_uniform_perturbation_bound hs
    (hr_cont.sub continuousOn_const) hη_cont.continuousOn
    fun s hs_mem ↦ sub_ne_zero.mpr (hdom s hs_mem).2
  obtain ⟨δ₂, hδ₂, hr_ne⟩ := exists_uniform_perturbation_bound hs
    hr_cont hη_cont.continuousOn fun s hs_mem ↦ (hdom s hs_mem).1.ne'
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ_le₁ := Metric.closedBall_subset_closedBall (x := (0 : ℝ)) (min_le_left δ₁ δ₂)
  have hδ_le₂ := Metric.closedBall_subset_closedBall (x := (0 : ℝ)) (min_le_right δ₁ δ₂)
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂
  have hr_snd : ContinuousOn (fun p : ℝ × ℝ ↦ r p.2) K :=
    hr_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hdr_snd : ContinuousOn (fun p : ℝ × ℝ ↦ deriv r p.2) K :=
    hdr_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hη_K : ContinuousOn (fun p : ℝ × ℝ ↦ η p.2) K :=
    hη_cont.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  have hdη_K : ContinuousOn (fun p : ℝ × ℝ ↦ deriv η p.2) K :=
    hdη_cont.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  have hR_cont : ContinuousOn (fun p : ℝ × ℝ ↦ r p.2 + p.1 * η p.2) K :=
    hr_snd.add (continuousOn_fst.mul hη_K)
  have hdR_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv r p.2 + p.1 * deriv η p.2) K :=
    hdr_snd.add (continuousOn_fst.mul hdη_K)
  have hD_pos_K : ∀ p ∈ K,
      0 < (r p.2 + p.1 * η p.2) ^ 2 + (deriv r p.2 + p.1 * deriv η p.2) ^ 2 := by
    intro p hp; have hne : r p.2 + p.1 * η p.2 ≠ 0 := hr_ne p.1 (hδ_le₂ hp.1) p.2 hp.2; positivity
  have hSub_ne_K : ∀ p ∈ K, r p.2 + p.1 * η p.2 - 1 ≠ 0 := fun p hp heq ↦
    hsub_ne p.1 (hδ_le₁ hp.1) p.2 hp.2 (by dsimp; linarith)
  let F : ℝ → ℝ → ℝ := fun ε s ↦
    |r s + ε * η s - 1| ^ α * √((r s + ε * η s) ^ 2 + (deriv r s + ε * deriv η s) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun ε s ↦
    (α * |r s + ε * η s - 1| ^ α / (r s + ε * η s - 1) * η s) *
        √((r s + ε * η s) ^ 2 + (deriv r s + ε * deriv η s) ^ 2) +
      |r s + ε * η s - 1| ^ α *
        (((r s + ε * η s) * η s + (deriv r s + ε * deriv η s) * deriv η s) /
          √((r s + ε * η s) ^ 2 + (deriv r s + ε * deriv η s) ^ 2))
  have h1_K : ContinuousOn (fun p : ℝ × ℝ ↦ |r p.2 + p.1 * η p.2 - 1| ^ α) K :=
    ((hR_cont.sub continuousOn_const).abs).rpow_const fun p hp ↦
      Or.inl (abs_ne_zero.mpr (hSub_ne_K p hp))
  have h2_K : ContinuousOn
      (fun p : ℝ × ℝ ↦ √((r p.2 + p.1 * η p.2) ^ 2 + (deriv r p.2 + p.1 * deriv η p.2) ^ 2)) K :=
    ((hR_cont.pow 2).add (hdR_cont.pow 2)).sqrt
  have hF_cont : ContinuousOn F.uncurry K := h1_K.mul h2_K
  have hF'_cont : ContinuousOn F'.uncurry K :=
    ((((continuousOn_const.mul h1_K).div (hR_cont.sub continuousOn_const) hSub_ne_K).mul
      hη_K).mul h2_K).add
      (h1_K.mul (((hR_cont.mul hη_K).add (hdR_cont.mul hdη_K)).div h2_K
        fun p hp ↦ (Real.sqrt_pos.mpr (hD_pos_K p hp)).ne'))
  have hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun t ↦ F t s) (F' ε s) ε := by
    intro ε hε s hs_mem
    have hpK : (ε, s) ∈ K := ⟨Metric.ball_subset_closedBall hε, hs_mem⟩
    have hR_d : HasDerivAt (fun t : ℝ ↦ r s + t * η s) (η s) ε :=
      ((hasDerivAt_const ε (r s)).add ((hasDerivAt_id ε).mul_const (η s))).congr_deriv (by simp)
    have hpow_d := hasDerivAt_abs_rpow_const (hR_d.sub_const 1) (hSub_ne_K (ε, s) hpK) α
    have hdR_d : HasDerivAt (fun t : ℝ ↦ deriv r s + t * deriv η s) (deriv η s) ε :=
      ((hasDerivAt_const ε (deriv r s)).add
        ((hasDerivAt_id ε).mul_const (deriv η s))).congr_deriv (by simp)
    have hD_d : HasDerivAt
        (fun t : ℝ ↦ (r s + t * η s) ^ 2 + (deriv r s + t * deriv η s) ^ 2)
        (2 * (r s + ε * η s) * η s + 2 * (deriv r s + ε * deriv η s) * deriv η s) ε :=
      (by simpa [sq] using (hR_d.fun_mul hR_d).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ (r s + t * η s) ^ 2) (2 * (r s + ε * η s) * η s) ε).add
        (by simpa [sq] using (hdR_d.fun_mul hdR_d).congr_deriv (by ring))
    have hsqrt_d : HasDerivAt
        (fun t : ℝ ↦ √((r s + t * η s) ^ 2 + (deriv r s + t * deriv η s) ^ 2))
        (((r s + ε * η s) * η s + (deriv r s + ε * deriv η s) * deriv η s) /
          √((r s + ε * η s) ^ 2 + (deriv r s + ε * deriv η s) ^ 2)) ε := by
      refine (hD_d.sqrt (hD_pos_K (ε, s) hpK).ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr (hD_pos_K (ε, s) hpK)).ne']
    exact hpow_d.fun_mul hsqrt_d
  have hint_deriv := hasDerivAt_integral_of_continuousOn_deriv hδ hs hF_cont hF'_cont hdiff
  have hcongr_E : (fun ε : ℝ ↦ nonparamPowerEnergy α s₁ s₂ (fun s ↦ r s + ε * η s)) =
      fun ε : ℝ ↦ ∫ s in s₁..s₂, F ε s := by
    ext ε; rw [nonparamPowerEnergy_def]
    refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
    rw [Set.uIcc_of_le hs] at hs_mem
    have hrs : DifferentiableAt ℝ r s := (hr_cd s hs_mem).differentiableAt two_ne_zero
    have hηs : DifferentiableAt ℝ η s := (hη_cd.differentiable two_ne_zero).differentiableAt
    have hd_s : deriv (fun t ↦ r t + ε * η t) s = deriv r s + ε * deriv η s :=
      (hrs.hasDerivAt.add (hηs.hasDerivAt.const_mul ε)).deriv
    simp only [F, hd_s]
  rw [hcongr_E]
  let A : ℝ → ℝ := fun s ↦
    |r s - 1| ^ α * (α * √(r s ^ 2 + deriv r s ^ 2) / (r s - 1) + r s / √(r s ^ 2 + deriv r s ^ 2))
  let B : ℝ → ℝ := fun s ↦ |r s - 1| ^ α * deriv r s / √(r s ^ 2 + deriv r s ^ 2)
  let B' : ℝ → ℝ := fun s ↦
    (α * |r s - 1| ^ α / (r s - 1) * deriv r s) * (deriv r s / √(r s ^ 2 + deriv r s ^ 2)) +
      |r s - 1| ^ α *
        ((deriv (deriv r) s * √(r s ^ 2 + deriv r s ^ 2) -
          deriv r s * ((r s * deriv r s + deriv r s * deriv (deriv r) s) /
            √(r s ^ 2 + deriv r s ^ 2))) /
          √(r s ^ 2 + deriv r s ^ 2) ^ 2)
  have hpow_c := continuousOn_abs_sub_one_rpow (α := α) hr_cont fun s hs_mem ↦ (hdom s hs_mem).2
  have hsq_c := continuousOn_sqrt_sum_sq hr_cont hdr_cont
  have hsq_ne : ∀ s ∈ Set.Icc s₁ s₂, √(r s ^ 2 + deriv r s ^ 2) ≠ 0 :=
    fun s hs_mem ↦ (Real.sqrt_pos.mpr (by have hr0 := (hdom s hs_mem).1; positivity)).ne'
  have hsub_ne' : ∀ s ∈ Set.Icc s₁ s₂, r s - 1 ≠ 0 :=
    fun s hs_mem ↦ sub_ne_zero.mpr (hdom s hs_mem).2
  have hB_cont : ContinuousOn B (Set.Icc s₁ s₂) := (hpow_c.mul hdr_cont).div hsq_c hsq_ne
  have hB_deriv : ∀ s ∈ Set.Icc s₁ s₂, HasDerivAt B (B' s) s := by
    intro s hs_mem
    have hr0 := (hdom s hs_mem).1
    have hrs : DifferentiableAt ℝ r s := (hr_cd s hs_mem).differentiableAt two_ne_zero
    have hdrs : DifferentiableAt ℝ (deriv r) s :=
      differentiableAt_deriv_of_contDiffAt_two (hr_cd s hs_mem)
    have hpow := hasDerivAt_abs_rpow_const (hrs.hasDerivAt.sub_const 1) (hsub_ne' s hs_mem) α
    have hD_pos : 0 < r s ^ 2 + deriv r s ^ 2 := by positivity
    have hD_d : HasDerivAt (fun t : ℝ ↦ r t ^ 2 + deriv r t ^ 2)
        (2 * r s * deriv r s + 2 * deriv r s * deriv (deriv r) s) s :=
      (by simpa [sq] using (hrs.hasDerivAt.fun_mul hrs.hasDerivAt).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ r t ^ 2) (2 * r s * deriv r s) s).add
        (by simpa [sq] using (hdrs.hasDerivAt.fun_mul hdrs.hasDerivAt).congr_deriv (by ring))
    have hsqrt_d : HasDerivAt (fun t : ℝ ↦ √(r t ^ 2 + deriv r t ^ 2))
        ((r s * deriv r s + deriv r s * deriv (deriv r) s) / √(r s ^ 2 + deriv r s ^ 2)) s := by
      refine (hD_d.sqrt hD_pos.ne').congr_deriv ?_
      field_simp [hsq_ne s hs_mem]
    have hBeq : B = fun t ↦ |r t - 1| ^ α * (deriv r t / √(r t ^ 2 + deriv r t ^ 2)) := by
      ext t; ring
    rw [hBeq]
    exact hpow.fun_mul (hdrs.hasDerivAt.div hsqrt_d (hsq_ne s hs_mem))
  have hB'_cont : ContinuousOn B' (Set.Icc s₁ s₂) := by
    have hddr_cont : ContinuousOn (deriv (deriv r)) (Set.Icc s₁ s₂) :=
      fun s hs_mem ↦
        (continuousAt_deriv_deriv_of_contDiffAt_two (hr_cd s hs_mem)).continuousWithinAt
    exact ((((continuousOn_const.mul hpow_c).div (hr_cont.sub continuousOn_const) hsub_ne').mul
      hdr_cont).mul (hdr_cont.div hsq_c hsq_ne)).add
      (hpow_c.mul (((hddr_cont.mul hsq_c).sub
        (hdr_cont.mul (((hr_cont.mul hdr_cont).add (hdr_cont.mul hddr_cont)).div hsq_c hsq_ne))).div
        (hsq_c.pow 2) fun s hs_mem ↦ pow_ne_zero 2 (hsq_ne s hs_mem)))
  have hA_cont : ContinuousOn A (Set.Icc s₁ s₂) :=
    hpow_c.mul (((continuousOn_const.mul hsq_c).div (hr_cont.sub continuousOn_const) hsub_ne').add
      (hr_cont.div hsq_c hsq_ne))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := B) (v := η) (u' := B') (v' := deriv η)
    (by rwa [Set.uIcc_of_le hs])
    (by rw [Set.uIcc_of_le hs]; exact hη_cont.continuousOn)
    (fun s hs_mem ↦
      hB_deriv s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs, max_eq_right hs] at hs_mem)))
    (fun s _ ↦ (hη_cd.differentiable two_ne_zero).differentiableAt.hasDerivAt)
    (hB'_cont.intervalIntegrable_of_Icc hs) (hdη_cont.intervalIntegrable _ _)
  rw [hη₁, hη₂, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hEL_id : ∀ s ∈ Set.Icc s₁ s₂,
      A s - B' s = -(nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) := by
    intro s hs_mem
    have hr0 := (hdom s hs_mem).1
    have hsub := hsub_ne' s hs_mem
    set D : ℝ := r s ^ 2 + deriv r s ^ 2
    have hD_pos : 0 < D := by dsimp [D]; positivity
    set S : ℝ := √D
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hD_pos
    have hS_sq : S ^ 2 = D := Real.sq_sqrt hD_pos.le
    dsimp only [A, B', nonparamPowerELWeight, nonparamPowerODEResidual]
    rw [rpow_three_halves_eq_mul_sq hD_pos]
    change |r s - 1| ^ α * (α * S / (r s - 1) + r s / S) -
        ((α * |r s - 1| ^ α / (r s - 1) * deriv r s) * (deriv r s / S) +
          |r s - 1| ^ α *
            ((deriv (deriv r) s * S -
              deriv r s * ((r s * deriv r s + deriv r s * deriv (deriv r) s) / S)) / S ^ 2)) =
      -(r s * |r s - 1| ^ α / ((r s - 1) * (D * S)) *
        (r s * (r s - 1) * deriv (deriv r) s -
          (((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2)))
    field_simp [hsub, hS_pos.ne', hD_pos.ne']
    rw [hS_sq]; dsimp [D]; ring
  have hint_eq : (∫ s in s₁..s₂, F' 0 s) =
      -∫ s in s₁..s₂, (nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) * η s := by
    have hcongr1 : (∫ s in s₁..s₂, F' 0 s) = ∫ s in s₁..s₂, (A s * η s + B s * deriv η s) := by
      refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
      rw [Set.uIcc_of_le hs] at hs_mem
      dsimp [F', A, B]; simp only [zero_mul, add_zero]; ring
    have hint_Aη : IntervalIntegrable (fun s ↦ A s * η s) MeasureTheory.volume s₁ s₂ :=
      (hA_cont.mul hη_cont.continuousOn).intervalIntegrable_of_Icc hs
    have hint_Bη' : IntervalIntegrable (fun s ↦ B s * deriv η s) MeasureTheory.volume s₁ s₂ :=
      (hB_cont.mul hdη_cont.continuousOn).intervalIntegrable_of_Icc hs
    have hint_B'η : IntervalIntegrable (fun s ↦ B' s * η s) MeasureTheory.volume s₁ s₂ :=
      (hB'_cont.mul hη_cont.continuousOn).intervalIntegrable_of_Icc hs
    rw [hcongr1, intervalIntegral.integral_add hint_Aη hint_Bη', hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hint_Aη hint_B'η, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
    rw [Set.uIcc_of_le hs] at hs_mem
    have h1 := hEL_id s hs_mem
    calc
      A s * η s - B' s * η s = (A s - B' s) * η s := by ring
      _ = -((nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) * η s) := by
        rw [h1]; ring
  rwa [hint_eq] at hint_deriv

/-- Characterization of `IsPowerExtremal α I r` on an open set $I$ with $0 < r(s)$ and $r(s) \ne 1$
via the second-order Euler--Lagrange ODE `IsPowerCatenaryODE α I r`. -/
theorem isPowerExtremal_iff_isPowerCatenaryODE {α : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ → ℝ} (hdom : ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) :
    IsPowerExtremal α I r ↔ IsPowerCatenaryODE α I r := by
  rw [isPowerExtremal_iff, isPowerCatenaryODE_iff]
  constructor
  · rintro ⟨_, hr_cd, _, hvar⟩
    refine ⟨hr_cd, fun s₀ hs₀ ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
    let s₁ : ℝ := s₀ - δ / 2
    let s₂ : ℝ := s₀ + δ / 2
    have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hsub : Set.Icc s₁ s₂ ⊆ I := by
      intro s hs_mem; apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [s₁] at hs_mem; linarith [hs_mem.1],
        by dsimp [s₂] at hs_mem; linarith [hs_mem.2]⟩
    have hprod0 := eq_zero_on_Icc_of_integral_mul_eq_zero
      (g := fun s ↦ nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) hs₁₂
      ((continuousOn_nonparamPowerELWeight
        (fun s hs_mem ↦ hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem)))
        (fun s hs_mem ↦ hdom s (hsub hs_mem))).mul
        (continuousOn_nonparamPowerODEResidual
          (fun s hs_mem ↦ hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem)))))
      (fun η hη hη₁ hη₂ ↦ by
        have heq := (hvar s₁ s₂ hs₁₂ hsub η hη hη₁ hη₂).unique
          (hasDerivAt_nonparamPowerEnergy α hs₁₂.le
            (fun s hs_mem ↦ hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem)))
            (fun s hs_mem ↦ hdom s (hsub hs_mem)) hη hη₁ hη₂)
        linarith)
      s₀ ⟨by dsimp [s₁]; linarith, by dsimp [s₂]; linarith⟩
    have hres0 : nonparamPowerODEResidual α r s₀ = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left
        (nonparamPowerELWeight_ne_zero (α := α) (hdom s₀ hs₀).1 (hdom s₀ hs₀).2)
    dsimp [nonparamPowerODEResidual] at hres0; linarith
  · rintro ⟨hr_cd, hode⟩
    refine ⟨hI, hr_cd, hdom, fun s₁ s₂ hs₁₂ hsub η hη hη₁ hη₂ ↦ ?_⟩
    have hv := hasDerivAt_nonparamPowerEnergy α hs₁₂.le
      (fun s hs_mem ↦ hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem)))
      (fun s hs_mem ↦ hdom s (hsub hs_mem)) hη hη₁ hη₂
    have hint0 : (∫ s in s₁..s₂,
        (nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) * η s) = 0 := by
      have hc : (∫ s in s₁..s₂,
          (nonparamPowerELWeight α r s * nonparamPowerODEResidual α r s) * η s) =
          ∫ _ in s₁..s₂, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
        rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
        have hres : nonparamPowerODEResidual α r s = 0 := by
          dsimp [nonparamPowerODEResidual]; linarith [hode s (hsub hs_mem)]
        simp [hres]
      simpa using hc
    rwa [hint0, neg_zero] at hv

/-- One-sided V-shaped corner contradiction: if a stationary function $f$ (`HasDerivAt f 0 0`)
admits a factorization $f(\varepsilon) = |\varepsilon| g(\varepsilon)$ with $g$ continuous and
$g(0) > 0$, then a contradiction follows from comparing right-hand difference quotients. -/
theorem corner_variation_contradiction {f g : ℝ → ℝ}
    (hf : HasDerivAt f 0 0) (hfg : ∀ ε : ℝ, f ε = |ε| * g ε)
    (hg : Continuous g) (hg0 : 0 < g 0) : False := by
  have hf0 : f 0 = 0 := by rw [hfg 0, abs_zero, zero_mul]
  have hlim_zero : Tendsto (fun ε : ℝ ↦ (f ε - f 0) / (ε - 0)) (𝓝[>] 0) (𝓝 0) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')).congr fun ε ↦ ?_
    rw [slope_def_module, smul_eq_mul, inv_mul_eq_div]
  have hlim_pos : Tendsto (fun ε : ℝ ↦ (f ε - f 0) / (ε - 0)) (𝓝[>] 0) (𝓝 (g 0)) := by
    refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hfg ε, hf0, sub_zero, sub_zero, abs_of_pos hε, mul_div_cancel_left₀ _ hε.ne']
  linarith [tendsto_nhds_unique hlim_pos hlim_zero]

/-- Any nonparametric circle catenary (`IsCircleCatenary I r`) cannot intersect the unit circle:
$r(s) \ne 1$ for all $s \in I$. -/
theorem isCircleCatenary_ne_one {I : Set ℝ} {r : ℝ → ℝ} (hCat : IsCircleCatenary I r) :
    ∀ s ∈ I, r s ≠ 1 := by
  intro s₀ hs₀ hr₀
  rw [isCircleCatenary_iff] at hCat
  obtain ⟨hI, hr_cd, hr0, hvar⟩ := hCat
  let U : Set ℝ := {s ∈ I | r s ≠ 1}
  have hU_open : IsOpen U := hr_cd.continuousOn.isOpen_inter_preimage hI isOpen_ne
  have hUI : U ⊆ I := fun _ h ↦ h.1
  by_cases hs₀_cl : s₀ ∈ closure U
  · have hCatU : IsCircleCatenary U r := by
      rw [isCircleCatenary_iff]
      exact ⟨hU_open, hr_cd.mono hUI, fun s hs ↦ hr0 s hs.1,
        fun s₁ s₂ hs₁₂ hsub ↦ hvar s₁ s₂ hs₁₂ (hsub.trans hUI)⟩
    have hODEU : IsPowerCatenaryODE 1 U r :=
      (isPowerExtremal_iff_isPowerCatenaryODE hU_open fun s hs ↦ ⟨hr0 s hs.1, hs.2⟩).mp
        ((isPowerExtremal_one_iff_of_ne_one fun (s : ℝ) (hs : s ∈ U) ↦ hs.2).mpr hCatU)
    rw [isPowerCatenaryODE_iff] at hODEU
    have hres_eq : Set.EqOn (nonparamPowerODEResidual 1 r) 0 U := fun s hs ↦ by
      dsimp [nonparamPowerODEResidual]; linarith [hODEU.2 s hs]
    have hcd₀ : ContDiffAt ℝ 2 r s₀ := hr_cd.contDiffAt (hI.mem_nhds hs₀)
    have hcont₀ : ContinuousAt (nonparamPowerODEResidual 1 r) s₀ := by
      have hrc := hcd₀.continuousAt
      have hdrc := (differentiableAt_deriv_of_contDiffAt_two hcd₀).continuousAt
      have hddrc := continuousAt_deriv_deriv_of_contDiffAt_two hcd₀
      unfold nonparamPowerODEResidual
      exact ((hrc.mul (hrc.sub continuousAt_const)).mul hddrc).sub
        ((((continuousAt_const.mul hrc).sub continuousAt_const).mul (hdrc.pow 2)).add
          (((continuousAt_const.mul hrc).sub continuousAt_const).mul (hrc.pow 2)))
    have hne_bot : (𝓝[U] s₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs₀_cl
    have hres₀ : nonparamPowerODEResidual 1 r s₀ = 0 :=
      tendsto_nhds_unique (hcont₀.tendsto.mono_left nhdsWithin_le_nhds)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr'
          (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ U) ↦ by
            have h0 : nonparamPowerODEResidual 1 r s = 0 := hres_eq hs
            exact h0.symm))
    dsimp [nonparamPowerODEResidual] at hres₀; rw [hr₀] at hres₀
    nlinarith [sq_nonneg (deriv r s₀)]
  · have hnot : ¬ ∀ δ > 0, ∃ y ∈ U, dist s₀ y < δ :=
      fun h ↦ hs₀_cl (Metric.mem_closure_iff.mpr h)
    push Not at hnot
    obtain ⟨δ, hδ_pos, hball_disj⟩ := hnot
    obtain ⟨δ', hδ'_pos, hball_I⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
    let d : ℝ := min δ δ' / 2
    have hd_pos : 0 < d := half_pos (lt_min hδ_pos hδ'_pos)
    let a : ℝ := s₀ - d
    let b : ℝ := s₀ + d
    have hab : a < b := by dsimp [a, b]; linarith
    have hab_ball : Set.Icc a b ⊆ Metric.ball s₀ (min δ δ') := by
      intro s hs_mem; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hd_lt : d < min δ δ' := half_lt_self (lt_min hδ_pos hδ'_pos)
      exact ⟨by dsimp [a] at hs_mem; linarith [hs_mem.1],
        by dsimp [b] at hs_mem; linarith [hs_mem.2]⟩
    have hab_I : Set.Icc a b ⊆ I :=
      hab_ball.trans ((Metric.ball_subset_ball (min_le_right _ _)).trans hball_I)
    have hr_one_ball : ∀ s ∈ Metric.ball s₀ (min δ δ'), r s = 1 := by
      intro s hs_mem; rw [Metric.mem_ball] at hs_mem; by_contra hne
      have hsI : s ∈ I := hball_I (Metric.mem_ball.mpr (hs_mem.trans_le (min_le_right _ _)))
      rw [dist_comm] at hs_mem
      linarith [hball_disj s ⟨hsI, hne⟩, hs_mem.trans_le (min_le_left _ _)]
    have hdr_zero_ab : ∀ s ∈ Set.Icc a b, deriv r s = 0 := by
      intro s hs_mem
      have heq : r =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hab_ball hs_mem)] with t ht using
          hr_one_ball t ht
      rw [heq.deriv_eq, deriv_const]
    let η := smoothBumpC2 a b
    have hη_cd : ContDiff ℝ 2 η := contDiff_smoothBumpC2 a b
    have hv := hvar a b hab hab_I η hη_cd
      (smoothBumpC2_eq_zero_of_le le_rfl) (smoothBumpC2_eq_zero_of_ge le_rfl)
    let g : ℝ → ℝ := fun ε ↦
      ∫ s in a..b, η s * √((1 + ε * η s) ^ 2 + (ε * deriv η s) ^ 2)
    have hE_eq : ∀ ε : ℝ,
        nonparamCircleEnergy a b (fun s ↦ r s + ε * η s) = |ε| * g ε := by
      intro ε; rw [nonparamCircleEnergy_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs_mem
      have hd_s : deriv (fun t ↦ r t + ε * η t) s = ε * deriv η s := by
        have hrs : DifferentiableAt ℝ r s :=
          (hr_cd.contDiffAt (hI.mem_nhds (hab_I hs_mem))).differentiableAt two_ne_zero
        have hηs : DifferentiableAt ℝ η s := (hη_cd.differentiable two_ne_zero).differentiableAt
        have hsum := (hrs.hasDerivAt.add (hηs.hasDerivAt.const_mul ε)).deriv
        change deriv (r + fun y ↦ ε * η y) s = ε * deriv η s
        rw [hsum, hdr_zero_ab s hs_mem, zero_add]
      rw [hr_one_ball s (hab_ball hs_mem), hd_s, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (smoothBumpC2_nonneg a b s)]
      ring
    have hg_cont : Continuous g :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hη_cd.continuous.comp continuous_snd).mul
          ((((continuous_const.add (continuous_fst.mul
            (hη_cd.continuous.comp continuous_snd))).pow 2).add
            ((continuous_fst.mul ((contDiff_deriv_of_contDiff_two hη_cd).continuous.comp
              continuous_snd)).pow 2)).sqrt)) a b
    have hg0_pos : 0 < g 0 := by
      have hg0_eq : g 0 = ∫ s in a..b, smoothBumpC2 a b s :=
        intervalIntegral.integral_congr fun s _ ↦ by dsimp [g, η]; simp
      rw [hg0_eq]; exact integral_smoothBumpC2_pos hab
    exact corner_variation_contradiction hv hE_eq hg_cont hg0_pos

/-- Unconditional variational characterization of nonparametric circle catenaries (`α = 1`):
on an open set $I$ with $r(s) > 0$, `IsCircleCatenary I r ↔ IsCatenaryODE I r`. -/
theorem isCircleCatenary_iff_isCatenaryODE {I : Set ℝ} (hI : IsOpen I) {r : ℝ → ℝ}
    (hr0 : ∀ s ∈ I, 0 < r s) :
    IsCircleCatenary I r ↔ IsCatenaryODE I r := by
  constructor
  · intro hCat
    have hr1 : ∀ s ∈ I, r s ≠ 1 := isCircleCatenary_ne_one hCat
    exact isPowerCatenaryODE_one_iff.mp
      ((isPowerExtremal_iff_isPowerCatenaryODE hI fun s hs ↦ ⟨hr0 s hs, hr1 s hs⟩).mp
        ((isPowerExtremal_one_iff_of_ne_one hr1).mpr hCat))
  · intro hODE
    have hODE1 : IsPowerCatenaryODE 1 I r := isPowerCatenaryODE_one_iff.mpr hODE
    rw [isCatenaryODE_iff] at hODE
    have hr1 : ∀ s ∈ I, r s ≠ 1 := fun s hs hr1_eq ↦ by
      have heq := hODE.2 s hs; rw [hr1_eq] at heq; nlinarith [sq_nonneg (deriv r s)]
    exact (isPowerExtremal_one_iff_of_ne_one hr1).mp
      ((isPowerExtremal_iff_isPowerCatenaryODE hI fun s hs ↦ ⟨hr0 s hs, hr1 s hs⟩).mpr hODE1)


end Papers.arxiv_2405_12947
