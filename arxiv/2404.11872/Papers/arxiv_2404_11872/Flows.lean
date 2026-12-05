module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Yang, Yanwen Zhao, Jianbo Fang,
   Yanlong Zhang, "On length-preserving and area-preserving inverse curvature flow of planar
   curves with singularities", arXiv:2404.11872, https://arxiv.org/abs/2404.11872, DOI:
   https://doi.org/10.1016/j.jde.2025.113517. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.LowerHarmonics
public import PaperLib.Geometry.PlanarCurve.LegendreCircle
public import PaperLib.Geometry.PlanarCurve.LegendreSupport
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2404_11872.Defs

import PaperLib.Analysis.Fourier.HigherWirtinger
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Harmonic Orthogonality, Spectral Gap, and Exponential Decay for Nonlocal Legendre Flows

Section 2 harmonic orthogonality, higher-order Wirtinger inequalities, and exponential `L²`/`L^∞`
decay estimates along nonlocal unit-`ℓ` gauge-fixed inverse curvature flows (`arXiv:2404.11872`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`l-convex-2.tex`)

* Lemma 2.2 (`\label{lem2.2}`, `\eqref{btj}`): `lem2_2`.
* Corollary (`\label{lem-gd}`, `\eqref{gdds}`): `lem_gd`,
  `isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta`.
* Lemma 2.4 (`\label{lem2.4}`, `\eqref{gjgc}`): `eqn_gjgc`, `lem2_4_L2`, `lem2_4`,
  `tendstoInCInfty_legendreCurvatureBeta_of_tendsto_lengthNonlocalTerm`.
* Sections 3–4 (`\label{lem4.3}`, Steiner point invariance):
  `integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp`,
  `abs_iteratedDeriv_legendreCurvatureBeta_le_exp`,
  `steinerPoint_eq_initial_of_isNonlocalUnitFlow`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral FourierSeries
open scoped ContDiff Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Smoothness, periodicity, and iterated spatial derivatives -/

private lemma gaugeFlow_of_nonlocal {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) :
    IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lam t) γ ν :=
  (isNonlocalUnitFlow_iff.mp hflow).2

private lemma closedCurve_of_nonlocal {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) :
    ν t = unitOuterNormal ∧ IsClosedUnitLegendreCurve (γ t) :=
  isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow (gaugeFlow_of_nonlocal hflow) ht

private lemma contDiffOn_beta_of_nonlocal {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) :
    ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreCurvatureBeta (γ s) (ν s) θ)
      (Set.Ici 0 ×ˢ Set.univ) :=
  let h := isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_nonlocal hflow)
  contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici h.1 h.2.1

private lemma integral_two_pi_eq_zero_of_hasDerivAt_periodic {F f : ℝ → ℝ}
    (hF : ∀ θ, HasDerivAt F (f θ) θ) (hf : Continuous f)
    (hper : Function.Periodic F (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    (hf.intervalIntegrable _ _), show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring,
    hper 0, sub_self]

private lemma integral_two_pi_cos_eq_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 :=
  integral_two_pi_eq_zero_of_hasDerivAt_periodic Real.hasDerivAt_sin Real.continuous_cos
    Real.sin_add_two_pi

private lemma integral_two_pi_sin_eq_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 :=
  integral_two_pi_eq_zero_of_hasDerivAt_periodic
    (fun θ ↦ (Real.hasDerivAt_cos θ).neg.congr_deriv (by ring)) Real.continuous_sin
    fun θ ↦ congrArg Neg.neg (Real.cos_add_two_pi θ)

private lemma contDiff_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i g) := by
  induction i with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ i ih => simpa only [iteratedDeriv_succ] using (contDiff_infty_iff_deriv.mp ih).2

private lemma deriv_add_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℕ) (u : ℝ) :
    deriv (fun θ ↦ iteratedDeriv a g θ + iteratedDeriv b g θ) u =
      iteratedDeriv (a + 1) g u + iteratedDeriv (b + 1) g u := by
  have ha := ((contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv hg a)).1 u).hasDerivAt
  have hb := ((contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv hg b)).1 u).hasDerivAt
  rw [show (fun θ ↦ iteratedDeriv a g θ + iteratedDeriv b g θ) =
      iteratedDeriv a g + iteratedDeriv b g from rfl,
    (ha.add hb).deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]

private lemma integral_two_pi_sub_const_mul_eq_zero {f ϕ : ℝ → ℝ} (c : ℝ)
    (hf : Continuous f) (hϕ : Continuous ϕ)
    (hfϕ : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * ϕ θ = 0)
    (hϕ0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ϕ θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - c) * ϕ θ = 0 := by
  have h1 : Continuous fun θ ↦ f θ * ϕ θ := hf.mul hϕ
  have h2 : Continuous fun θ ↦ c * ϕ θ := continuous_const.mul hϕ
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    hfϕ, intervalIntegral.integral_const_mul, hϕ0, mul_zero, sub_self]

private lemma integral_two_pi_add_deriv_deriv_mul_cos_sin_eq_zero {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + deriv (deriv g) θ) * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + deriv (deriv g) θ) * Real.sin θ = 0) := by
  obtain ⟨hdg, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨hdg', hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  refine ⟨integral_two_pi_eq_zero_of_hasDerivAt_periodic
      (fun θ ↦ (((hdg' θ).hasDerivAt.mul (Real.hasDerivAt_cos θ)).add
        ((hdg θ).hasDerivAt.mul (Real.hasDerivAt_sin θ))).congr_deriv (by ring))
      ((hg.continuous.add hg''.continuous).mul Real.continuous_cos)
      (fun θ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, hper θ, hper.deriv θ, Real.cos_add_two_pi,
          Real.sin_add_two_pi]),
    integral_two_pi_eq_zero_of_hasDerivAt_periodic
      (fun θ ↦ (((hdg' θ).hasDerivAt.mul (Real.hasDerivAt_sin θ)).sub
        ((hdg θ).hasDerivAt.mul (Real.hasDerivAt_cos θ))).congr_deriv (by ring))
      ((hg.continuous.add hg''.continuous).mul Real.continuous_sin)
      (fun θ ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, hper θ, hper.deriv θ, Real.cos_add_two_pi,
          Real.sin_add_two_pi])⟩

/-- For any closed unit-`ℓ` Legendre curve, `legendreCurvatureBeta γ unitOuterNormal` is
`2π`-periodic. -/
theorem periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    Function.Periodic (legendreCurvatureBeta γ unitOuterNormal) (2 * Real.pi) := fun θ ↦ by
  rw [legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal, hγ.periodic.deriv θ,
    periodic_unitTangent θ, ← legendreMovingNormal_unitOuterNormal, ← legendreCurvatureBeta_def]

/-- For a closed unit-`ℓ` Legendre curve, every `iteratedDeriv i` of `legendreCurvatureBeta` is
`2π`-periodic. -/
theorem periodic_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) (i : ℕ) :
    Function.Periodic (iteratedDeriv i (legendreCurvatureBeta γ unitOuterNormal)) (2 * Real.pi) :=
  (periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ).iteratedDeriv i

/-- Along any nonlocal unit-`ℓ` flow, `iteratedDeriv i β(·, t)` is `2π`-periodic for `t ≥ 0`. -/
theorem periodic_iteratedDeriv_legendreCurvatureBeta {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    Function.Periodic (iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t))) (2 * Real.pi) := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_nonlocal hflow ht
  exact hνt ▸ periodic_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosed i

/-- Evolution equation for `β` along a nonlocal unit-`ℓ` flow in terms of `iteratedDeriv`. -/
theorem hasDerivWithinAt_legendreCurvatureBeta_of_isNonlocalUnitFlow {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
      (iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ +
        legendreCurvatureBeta (γ t) (ν t) θ - lam t)
      (Set.Ici 0) t := by
  have hd := eqn2_9 (gaugeFlow_of_nonlocal hflow) ht θ
  rw [show deriv (fun u ↦ legendreCurvatureBeta (γ t) (ν t) u - lam t) =
      deriv (legendreCurvatureBeta (γ t) (ν t)) from funext fun _ ↦ deriv_sub_const _,
    show deriv (deriv (legendreCurvatureBeta (γ t) (ν t))) θ =
      iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    at hd
  exact hd.congr_deriv (by ring)

/-- Higher-derivative evolution `∂_t β^{(i)} = β^{(i+2)} + β^{(i)}` (`i ≥ 1`) along a nonlocal
unit-`ℓ` flow on `[0, +∞)`. -/
theorem hasDerivWithinAt_iteratedDeriv_legendreCurvatureBeta {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ iteratedDeriv i (legendreCurvatureBeta (γ s) (ν s)) θ)
      (iteratedDeriv (i + 2) (legendreCurvatureBeta (γ t) (ν t)) θ +
        iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ)
      (Set.Ici 0) t := by
  cases i with
  | zero => omega
  | succ n =>
    have hB := contDiffOn_beta_of_nonlocal hflow
    suffices ∀ m : ℕ, ∀ s ≥ 0, ∀ u : ℝ,
        HasDerivWithinAt (fun τ ↦ iteratedDeriv (m + 1) (legendreCurvatureBeta (γ τ) (ν τ)) u)
          (iteratedDeriv (m + 3) (legendreCurvatureBeta (γ s) (ν s)) u +
            iteratedDeriv (m + 1) (legendreCurvatureBeta (γ s) (ν s)) u) (Set.Ici 0) s from
      this n t ht θ
    intro m; induction m with
    | zero =>
      intro s hs u
      have hd := hasDerivWithinAt_deriv_of_contDiffOn_Ici hB
        (fun τ hτ w ↦ hasDerivWithinAt_legendreCurvatureBeta_of_isNonlocalUnitFlow hflow hτ w) hs
        u
      rw [show (fun w ↦ iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) w +
          legendreCurvatureBeta (γ s) (ν s) w - lam s) =
        fun w ↦ (iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) w +
          iteratedDeriv 0 (legendreCurvatureBeta (γ s) (ν s)) w) - lam s from rfl,
        deriv_sub_const,
        deriv_add_iteratedDeriv (contDiff_slice_of_contDiffOn_Ici hB hs) 2 0 u] at hd
      simpa only [zero_add, iteratedDeriv_one] using hd
    | succ m ih =>
      intro s hs u
      have hd := hasDerivWithinAt_deriv_of_contDiffOn_Ici
        (contDiffOn_iteratedDeriv_of_contDiffOn_Ici hB (m + 1)) ih hs u
      rw [deriv_add_iteratedDeriv
        (contDiff_slice_of_contDiffOn_Ici hB hs) (m + 3) (m + 1) u] at hd
      simpa only [iteratedDeriv_succ] using hd

/-- Integration by parts on `[0, 2π]` for smooth `2π`-periodic `g`: `∫ (g g'' + g'²) = 0`. -/
theorem integral_two_pi_iteratedDeriv_mul_add_eq_zero {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ * deriv (deriv g) θ + deriv g θ ^ 2) = 0 := by
  obtain ⟨hdg, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨hdg', hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  exact integral_two_pi_eq_zero_of_hasDerivAt_periodic
    (fun θ ↦ ((hdg θ).hasDerivAt.mul (hdg' θ).hasDerivAt).congr_deriv (by ring))
    ((hg.continuous.mul hg''.continuous).add (hg'.continuous.pow 2))
    (fun θ ↦ by simp only [Pi.mul_apply, hper θ, hper.deriv θ])

private lemma integral_two_pi_mul_add_deriv_deriv {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * (deriv (deriv g) θ + g θ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ ^ 2 := by
  obtain ⟨_, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨_, hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  have h1 : Continuous fun θ ↦ g θ * deriv (deriv g) θ + deriv g θ ^ 2 :=
    (hg.continuous.mul hg''.continuous).add (hg'.continuous.pow 2)
  have h2 : Continuous fun θ ↦ g θ ^ 2 - deriv g θ ^ 2 :=
    (hg.continuous.pow 2).sub (hg'.continuous.pow 2)
  have h3 : Continuous fun θ ↦ g θ ^ 2 := hg.continuous.pow 2
  have h4 : Continuous fun θ ↦ deriv g θ ^ 2 := hg'.continuous.pow 2
  simp_rw [show ∀ θ, g θ * (deriv (deriv g) θ + g θ) =
      (g θ * deriv (deriv g) θ + deriv g θ ^ 2) + (g θ ^ 2 - deriv g θ ^ 2) from fun _ ↦ by ring]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    integral_two_pi_iteratedDeriv_mul_add_eq_zero hg hper, zero_add,
    intervalIntegral.integral_sub (h3.intervalIntegrable _ _) (h4.intervalIntegrable _ _)]

/-- For any closed unit-`ℓ` Legendre curve and `i ≥ 1`, `∫₀^{2π} β^{(i)}(θ) dθ = 0`. -/
theorem integral_two_pi_iteratedDeriv_eq_zero_of_isClosedUnitLegendreCurve {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) {i : ℕ} (hi : 1 ≤ i) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv i (legendreCurvatureBeta γ unitOuterNormal) θ = 0 := by
  cases i with
  | zero => omega
  | succ n =>
    obtain ⟨hd, hcd⟩ := contDiff_infty_iff_deriv.mp
      (contDiff_iteratedDeriv hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ n)
    simp_rw [iteratedDeriv_succ]
    exact integral_two_pi_eq_zero_of_hasDerivAt_periodic (fun θ ↦ (hd θ).hasDerivAt)
      hcd.continuous
      (periodic_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ n)

/-- Along any nonlocal unit-`ℓ` flow, `∫₀^{2π} β^{(i)}(θ, t) dθ = 0` for `i ≥ 1` and `t ≥ 0`. -/
theorem integral_two_pi_iteratedDeriv_eq_zero {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ = 0 := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_nonlocal hflow ht
  exact hνt ▸ integral_two_pi_iteratedDeriv_eq_zero_of_isClosedUnitLegendreCurve hclosed hi

/-! ### 2. Lower-harmonic orthogonality and Steiner point invariance -/

private lemma integral_beta_mul_const_of_hasDerivWithinAt_zero {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {ϕ : ℝ → ℝ}
    (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), ϕ θ = 0)
    (hϕ_eq : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Periodic g (2 * Real.pi) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + deriv (deriv g) θ) * ϕ θ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * ϕ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ 0) (ν 0) θ * ϕ θ := by
  have hBϕ : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreCurvatureBeta (γ s) (ν s) θ * ϕ θ)
      (Set.Ici 0 ×ˢ Set.univ) :=
    (contDiffOn_beta_of_nonlocal hflow).mul (hϕ_cd.comp_contDiffOn contDiffOn_snd)
  have hd : ∀ s ≥ 0, HasDerivWithinAt
      (fun τ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ τ) (ν τ) θ * ϕ θ)
      0 (Set.Ici 0) s := fun s hs ↦ by
    have hderiv := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hBϕ
      (fun τ hτ θ ↦
        (hasDerivWithinAt_legendreCurvatureBeta_of_isNonlocalUnitFlow hflow hτ θ).mul_const
          (ϕ θ)) hs
    obtain ⟨hνs, hclosed⟩ := closedCurve_of_nonlocal hflow hs
    have hβ_cd := hνs ▸ hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ
    obtain ⟨_, hβ'⟩ := contDiff_infty_iff_deriv.mp hβ_cd
    obtain ⟨_, hβ''⟩ := contDiff_infty_iff_deriv.mp hβ'
    have hsum : Continuous fun θ ↦
        legendreCurvatureBeta (γ s) (ν s) θ +
          deriv (deriv (legendreCurvatureBeta (γ s) (ν s))) θ :=
      hβ_cd.continuous.add hβ''.continuous
    have hzero := integral_two_pi_sub_const_mul_eq_zero (lam s) hsum hϕ_cd.continuous
      (hϕ_eq hβ_cd
        (hνs ▸ periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosed)) hϕ_int
    simp_rw [show ∀ θ, iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) θ +
        legendreCurvatureBeta (γ s) (ν s) θ - lam s =
      (legendreCurvatureBeta (γ s) (ν s) θ +
        deriv (deriv (legendreCurvatureBeta (γ s) (ν s))) θ) - lam s from
        fun θ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; ring] at hderiv
    rwa [hzero] at hderiv
  exact eq_on_Ici_of_hasDerivWithinAt_zero hd ht

/-- Preservation of `ℓ`-convexity and vanishing first-harmonic moments of `β` along the flow. -/
theorem lem2_2 {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * Real.sin θ = 0) ∧
      IsEllConvexLegendreCurve (γ t) (ν t) := by
  obtain ⟨hν0, hclosed0⟩ := closedCurve_of_nonlocal hflow le_rfl
  obtain ⟨hc0, hs0⟩ := integral_legendreCurvatureBeta_mul_cos_sin_eq_zero hclosed0
  obtain ⟨hνt, hclosedt⟩ := closedCurve_of_nonlocal hflow ht
  refine ⟨?_, ?_, hνt ▸ hclosedt.isEllConvexLegendreCurve⟩
  · rw [integral_beta_mul_const_of_hasDerivWithinAt_zero hflow Real.contDiff_cos
      integral_two_pi_cos_eq_zero
      (fun hg hp ↦ (integral_two_pi_add_deriv_deriv_mul_cos_sin_eq_zero hg hp).1) ht, hν0, hc0]
  · rw [integral_beta_mul_const_of_hasDerivWithinAt_zero hflow Real.contDiff_sin
      integral_two_pi_sin_eq_zero
      (fun hg hp ↦ (integral_two_pi_add_deriv_deriv_mul_cos_sin_eq_zero hg hp).2) ht, hν0, hs0]

/-- On any closed unit-`ℓ` Legendre curve, `β - L / (2π)` is orthogonal to harmonics `< 2`. -/
theorem isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_of_isClosedUnitLegendreCurve
    {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (fun θ ↦
        legendreCurvatureBeta γ unitOuterNormal θ - lengthNonlocalTerm γ unitOuterNormal) := by
  rw [isOrthogonalToLowerHarmonics_two_two_pi_iff]
  have hβc := hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  obtain ⟨hcos, hsin⟩ := integral_legendreCurvatureBeta_mul_cos_sin_eq_zero hγ
  refine ⟨?_,
    integral_two_pi_sub_const_mul_eq_zero _ hβc Real.continuous_cos hcos
      integral_two_pi_cos_eq_zero,
    integral_two_pi_sub_const_mul_eq_zero _ hβc Real.continuous_sin hsin
      integral_two_pi_sin_eq_zero⟩
  rw [intervalIntegral.integral_sub (hβc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, lengthNonlocalTerm_def,
    algebraicLength_def]
  field_simp [Real.two_pi_pos.ne']; ring

/-- Along any nonlocal unit-`ℓ` flow, `β - L / (2π)` is orthogonal to harmonics `< 2`. -/
theorem isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_lengthNonlocalTerm {γ₀ : ℝ → ℝ²}
    {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν)
    {t : ℝ} (ht : 0 ≤ t) :
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (fun θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_nonlocal hflow ht
  exact hνt ▸
    isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_of_isClosedUnitLegendreCurve hclosed

/-- On a closed unit-`ℓ` Legendre curve, `iteratedDeriv i β` (`i ≥ 1`) has no harmonics `< 2`. -/
theorem
    isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve
    {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) {i : ℕ} (hi : 1 ≤ i) :
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (iteratedDeriv i (legendreCurvatureBeta γ unitOuterNormal)) := by
  have hsub : ∀ {g : ℝ → ℝ} (c : ℝ), iteratedDeriv i (fun θ ↦ g θ - c) = iteratedDeriv i g := by
    intro g c
    cases i with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      exact congrArg (iteratedDeriv n) (funext fun _ ↦ deriv_sub_const c)
  have hid := (isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_of_isClosedUnitLegendreCurve
      hγ).iteratedDeriv_of_periodic Real.two_pi_pos
    (hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.sub contDiff_const)
    (fun θ ↦ by
      simp only [sub_zero, periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ θ]) i
  rwa [hsub _] at hid

/-- Along a nonlocal unit-`ℓ` flow, `iteratedDeriv i β(·, t)` (`i ≥ 1`) has no harmonics `< 2`. -/
theorem isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta {γ₀ : ℝ → ℝ²}
    {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i)
    {t : ℝ} (ht : 0 ≤ t) :
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t))) := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_nonlocal hflow ht
  exact hνt ▸
    isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve
      hclosed hi

/-- Vanishing first-harmonic integrals of `iteratedDeriv i β(·, t)` (`i ≥ 1`) along the flow. -/
theorem lem_gd {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ * Real.sin θ = 0) :=
  (isOrthogonalToLowerHarmonics_two_two_pi_iff.mp
    (isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta hflow hi ht)).2

/-- Constancy of the Steiner point along any nonlocal unit-`ℓ` flow on `[0, +∞)`. -/
theorem steinerPoint_eq_initial_of_isNonlocalUnitFlow {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) :
    steinerPoint (γ t) = steinerPoint γ₀ := by
  have hp : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreSupportFun (γ s) θ)
      (Set.Ici 0 ×ˢ Set.univ) := by
    simp only [legendreSupportFun_def]
    exact (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_nonlocal hflow)).1.inner ℝ
      (contDiff_unitOuterNormal.comp_contDiffOn contDiffOn_snd)
  have hconst_int : ∀ {ϕ : ℝ → ℝ}, ContDiff ℝ ∞ ϕ →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ϕ θ = 0) →
      (∀ s ≥ 0, ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ * ϕ θ = 0) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun (γ t) θ * ϕ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun (γ 0) θ * ϕ θ := by
    intro ϕ hϕ_cd hϕ_int hβ_orth
    have hd : ∀ s ≥ 0, HasDerivWithinAt
        (fun τ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun (γ τ) θ * ϕ θ)
        0 (Set.Ici 0) s := fun s hs ↦ by
      have hpϕ : ContDiffOn ℝ ∞ (Function.uncurry fun τ θ ↦ legendreSupportFun (γ τ) θ * ϕ θ)
          (Set.Ici 0 ×ˢ Set.univ) := hp.mul (hϕ_cd.comp_contDiffOn contDiffOn_snd)
      have hderiv := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hpϕ
        (fun τ hτ θ ↦ (eqn2_6 (gaugeFlow_of_nonlocal hflow) hτ θ).mul_const (ϕ θ)) hs
      have hβc :=
        (contDiff_slice_of_contDiffOn_Ici (contDiffOn_beta_of_nonlocal hflow) hs).continuous
      rwa [integral_two_pi_sub_const_mul_eq_zero (lam s) hβc hϕ_cd.continuous
        (hβ_orth s hs) hϕ_int] at hderiv
    exact eq_on_Ici_of_hasDerivWithinAt_zero hd ht
  rw [steinerPoint_def, steinerPoint_def,
    ← (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_nonlocal hflow)).2.2.2.1,
    hconst_int Real.contDiff_cos integral_two_pi_cos_eq_zero (fun s hs ↦ (lem2_2 hflow hs).1),
    hconst_int Real.contDiff_sin integral_two_pi_sin_eq_zero (fun s hs ↦ (lem2_2 hflow hs).2.1)]

/-! ### 3. Higher-derivative `L²` and `L^∞` exponential decay -/

/-- Time derivative of `∫₀^{2π} (β^{(i)})² dθ` along a nonlocal unit-`ℓ` flow (`i ≥ 1`). -/
theorem hasDerivWithinAt_integral_sq_iteratedDeriv_legendreCurvatureBeta {γ₀ : ℝ → ℝ²}
    {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2)
      ((-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv (i + 1) (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2)
      (Set.Ici 0) t := by
  let F : ℝ → ℝ → ℝ := fun s θ ↦ iteratedDeriv i (legendreCurvatureBeta (γ s) (ν s)) θ
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ) :=
    contDiffOn_iteratedDeriv_of_contDiffOn_Ici (contDiffOn_beta_of_nonlocal hflow) i
  have hF2 : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ F s θ ^ 2) (Set.Ici 0 ×ˢ Set.univ) :=
    hF.pow 2
  have hd := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hF2
    (H_t := fun s θ ↦
      2 * (F s θ * (iteratedDeriv (i + 2) (legendreCurvatureBeta (γ s) (ν s)) θ + F s θ)))
    (fun s hs θ ↦
      ((hasDerivWithinAt_iteratedDeriv_legendreCurvatureBeta hflow hi hs θ).pow 2).congr_deriv
        (by ring)) ht
  have hid := integral_two_pi_mul_add_deriv_deriv (contDiff_slice_of_contDiffOn_Ici hF ht)
    (periodic_iteratedDeriv_legendreCurvatureBeta hflow ht i)
  refine hd.congr_deriv ?_
  rw [intervalIntegral.integral_const_mul]
  simp_rw [show ∀ θ, iteratedDeriv (i + 2) (legendreCurvatureBeta (γ t) (ν t)) θ =
    deriv (deriv (F t)) θ from fun θ ↦ by
      dsimp only [F]; rw [iteratedDeriv_succ (n := i + 1), iteratedDeriv_succ (n := i)]]
  rw [hid]
  simp_rw [show ∀ θ, deriv (F t) θ =
      iteratedDeriv (i + 1) (legendreCurvatureBeta (γ t) (ν t)) θ from
    fun θ ↦ by dsimp only [F]; rw [iteratedDeriv_succ]]
  ring

/-- Exponential `L²` decay of `β^{(i)}` (`i ≥ 1`) along a nonlocal unit-`ℓ` flow (`e^{-6t}`). -/
theorem integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv i (legendreCurvatureBeta (γ 0) (ν 0)) θ ^ 2) *
        Real.exp (-6 * t) := by
  refine le_mul_exp_of_hasDerivWithinAt_le (c := 6)
    (fun s hs ↦ hasDerivWithinAt_integral_sq_iteratedDeriv_legendreCurvatureBeta hflow hi hs) ?_
    ht
  intro s hs
  have hw := four_mul_integral_sq_le_integral_deriv_sq_two_pi
    ((contDiff_iteratedDeriv
      (contDiff_slice_of_contDiffOn_Ici (contDiffOn_beta_of_nonlocal hflow) hs) i).of_le
      (by simp))
    (periodic_iteratedDeriv_legendreCurvatureBeta hflow hs i)
    (isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta hflow hi hs)
  simp_rw [← iteratedDeriv_succ] at hw
  linarith

private lemma abs_le_sqrt_two_pi_mul_exp_of_le_exp {x : ℝ} {g : ℝ → ℝ} {t I₀ : ℝ}
    (hsob : |x| ≤ Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), g s ^ 2))
    (hL2 : ∫ s in (0 : ℝ)..(2 * Real.pi), g s ^ 2 ≤ I₀ * Real.exp (-6 * t))
    (hI₀ : 0 ≤ I₀) :
    |x| ≤ Real.sqrt (2 * Real.pi * I₀) * Real.exp (-3 * t) := by
  have hmul : 2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), g s ^ 2 ≤
      (2 * Real.pi * I₀) * Real.exp (-6 * t) :=
    (mul_le_mul_of_nonneg_left hL2 Real.two_pi_pos.le).trans_eq (by ring)
  have hsqrt := (Real.sqrt_le_sqrt hmul).trans_eq
    (Real.sqrt_mul (mul_nonneg Real.two_pi_pos.le hI₀) _)
  rw [show -6 * t = -3 * t + -3 * t by ring, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
  exact hsob.trans hsqrt

/-- Exponential `L^∞` decay of `β^{(i)}` (`i ≥ 1`) along a nonlocal unit-`ℓ` flow (`e^{-3t}`). -/
theorem abs_iteratedDeriv_legendreCurvatureBeta_le_exp {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {i : ℕ} (hi : 1 ≤ i)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    |iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ| ≤
      Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv (i + 1) (legendreCurvatureBeta (γ 0) (ν 0)) s ^ 2) * Real.exp (-3 * t) := by
  have hgt := contDiff_iteratedDeriv
    (contDiff_slice_of_contDiffOn_Ici (contDiffOn_beta_of_nonlocal hflow) ht) i
  have hsob := abs_le_sqrt_two_pi_mul_integral_deriv_sq (hgt.of_le (by simp))
    (periodic_iteratedDeriv_legendreCurvatureBeta hflow ht i)
    (integral_two_pi_iteratedDeriv_eq_zero hflow hi ht) θ
  simp_rw [← iteratedDeriv_succ] at hsob
  exact abs_le_sqrt_two_pi_mul_exp_of_le_exp hsob
    (integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp hflow (i := i + 1) (by omega) ht)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)

/-! ### 4. Second-order spectral gap, Lemma 2.4, and `C^∞` convergence of `β` -/

/-- Second-order Wirtinger inequality on `[0, 2π]` for `β - L / (2π)` on a closed Legendre
curve. -/
theorem four_mul_integral_sq_legendreCurvatureBeta_sub_le {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    4 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (legendreCurvatureBeta γ unitOuterNormal θ - lengthNonlocalTerm γ unitOuterNormal) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 := by
  have hw := four_mul_integral_sq_le_integral_deriv_sq_two_pi
    ((hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.sub contDiff_const).of_le
      (by simp))
    (fun θ ↦ by simp only [periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ θ])
    (isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_of_isClosedUnitLegendreCurve hγ)
  simpa only [show deriv (fun θ ↦ legendreCurvatureBeta γ unitOuterNormal θ -
      lengthNonlocalTerm γ unitOuterNormal) = deriv (legendreCurvatureBeta γ unitOuterNormal) from
    funext fun _ ↦ deriv_sub_const _] using hw

/-- Equality in `four_mul_integral_sq_legendreCurvatureBeta_sub_le` iff `legendreSupportFun` has
degree `≤ 2`. -/
theorem four_mul_integral_sq_legendreCurvatureBeta_sub_eq_iff {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    (4 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (legendreCurvatureBeta γ unitOuterNormal θ - lengthNonlocalTerm γ unitOuterNormal) ^ 2 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) ↔
      IsDegreeAtMostTwoSupportFun (legendreSupportFun γ) := by
  have heq := four_mul_integral_sq_eq_integral_deriv_sq_two_pi_iff
    ((hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.sub contDiff_const).of_le
      (by simp))
    (fun θ ↦ by simp only [periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ θ])
    (isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_of_isClosedUnitLegendreCurve hγ)
  rw [show deriv (fun θ ↦ legendreCurvatureBeta γ unitOuterNormal θ -
      lengthNonlocalTerm γ unitOuterNormal) = deriv (legendreCurvatureBeta γ unitOuterNormal) from
    funext fun _ ↦ deriv_sub_const _] at heq
  rw [heq, isDegreeAtMostTwoSupportFun_iff_add_deriv_deriv (contDiff_legendreSupportFun hγ)]
  have hmean : lengthNonlocalTerm γ unitOuterNormal = supportMean (legendreSupportFun γ) := by
    rw [lengthNonlocalTerm_def, algebraicLength_eq_two_pi_mul_supportMean hγ,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  constructor <;> rintro ⟨c₂, d₂, h⟩ <;> refine ⟨c₂, d₂, fun θ ↦ ?_⟩
  · rw [← legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ, ← hmean]; linarith [h θ]
  · have hθ := h θ
    rw [← legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ, ← hmean] at hθ
    linarith

/-- Higher-order Wirtinger inequality on `[0, 2π]` for `iteratedDeriv i β` (`i ≥ 1`). -/
theorem four_mul_integral_sq_iteratedDeriv_legendreCurvatureBeta_le {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) {i : ℕ} (hi : 1 ≤ i) :
    4 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv (i + 1) (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 := by
  have hw := four_mul_integral_sq_le_integral_deriv_sq_two_pi
    ((contDiff_iteratedDeriv
      hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ i).of_le (by simp))
    (periodic_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ i)
    (isOrthogonalToLowerHarmonics_iteratedDeriv_legendreCurvatureBeta_of_isClosedUnitLegendreCurve
      hγ hi)
  simpa only [← iteratedDeriv_succ] using hw

/-- Second-order Wirtinger inequality along any nonlocal unit-`ℓ` flow for `t ≥ 0`. -/
theorem eqn_gjgc {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) :
    4 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_nonlocal hflow ht
  exact hνt ▸ four_mul_integral_sq_legendreCurvatureBeta_sub_le hclosed

/-- Exponential `L²` decay of `β - L / (2π)` along any nonlocal unit-`ℓ` flow (`e^{-6t}`). -/
theorem lem2_4_L2 {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) ^ 2 ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (legendreCurvatureBeta (γ 0) (ν 0) θ - lengthNonlocalTerm (γ 0) (ν 0)) ^ 2) *
        Real.exp (-6 * t) := by
  have hB := contDiffOn_beta_of_nonlocal hflow
  let E : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (legendreCurvatureBeta (γ s) (ν s) θ - lengthNonlocalTerm (γ s) (ν s)) ^ 2
  have hL_int : ∀ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ =
      2 * Real.pi * lengthNonlocalTerm (γ s) (ν s) := fun s ↦ by
    rw [lengthNonlocalTerm_def, algebraicLength_def, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hE_eq : ∀ s ≥ 0, E s =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ ^ 2) -
        2 * Real.pi * lengthNonlocalTerm (γ s) (ν s) ^ 2 := fun s hs ↦ by
    have hBs := (contDiff_slice_of_contDiffOn_Ici hB hs).continuous
    have hc1 : Continuous fun θ ↦ legendreCurvatureBeta (γ s) (ν s) θ ^ 2 -
        2 * legendreCurvatureBeta (γ s) (ν s) θ * lengthNonlocalTerm (γ s) (ν s) := by fun_prop
    have hc2 : Continuous fun θ ↦ legendreCurvatureBeta (γ s) (ν s) θ ^ 2 := hBs.pow 2
    have hc3 : Continuous fun θ ↦ 2 * legendreCurvatureBeta (γ s) (ν s) θ *
        lengthNonlocalTerm (γ s) (ν s) := by fun_prop
    simp_rw [E, sub_sq]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      show (∫ θ in (0 : ℝ)..(2 * Real.pi),
          2 * legendreCurvatureBeta (γ s) (ν s) θ * lengthNonlocalTerm (γ s) (ν s)) =
        2 * lengthNonlocalTerm (γ s) (ν s) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      hL_int s, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E
      ((-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2) + 2 * E s)
      (Set.Ici 0) s := fun s hs ↦ by
    have hB2 : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreCurvatureBeta (γ s) (ν s) θ ^ 2)
        (Set.Ici 0 ×ˢ Set.univ) := hB.pow 2
    have hd_sq := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hB2
      (H_t := fun τ θ ↦ 2 * legendreCurvatureBeta (γ τ) (ν τ) θ *
        (iteratedDeriv 2 (legendreCurvatureBeta (γ τ) (ν τ)) θ +
          legendreCurvatureBeta (γ τ) (ν τ) θ - lam τ))
      (fun τ hτ θ ↦
        ((hasDerivWithinAt_legendreCurvatureBeta_of_isNonlocalUnitFlow hflow hτ θ).pow 2)
          |>.congr_deriv (by ring)) hs
    have hd_L : HasDerivWithinAt (fun τ ↦ lengthNonlocalTerm (γ τ) (ν τ))
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          (legendreCurvatureBeta (γ s) (ν s) θ - lam s)) / (2 * Real.pi))
        (Set.Ici 0) s := by
      simpa only [lengthNonlocalTerm_def] using
        (eqn2_7 (gaugeFlow_of_nonlocal hflow) hs).div_const (2 * Real.pi)
    have hd_comb := (hd_sq.sub ((hd_L.pow 2).const_mul (2 * Real.pi))).congr
      (fun τ hτ ↦ by simp only [Pi.sub_apply, Pi.pow_apply]; exact hE_eq τ hτ)
      (by simp only [Pi.sub_apply, Pi.pow_apply]; exact hE_eq s hs)
    have hBs := contDiff_slice_of_contDiffOn_Ici hB hs
    obtain ⟨hνs, hclosed⟩ := closedCurve_of_nonlocal hflow hs
    have hid := integral_two_pi_mul_add_deriv_deriv hBs
      (hνs ▸ periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosed)
    obtain ⟨_, hBs''⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hBs).2
    have hL_term : ∫ θ in (0 : ℝ)..(2 * Real.pi), (legendreCurvatureBeta (γ s) (ν s) θ - lam s) =
        2 * Real.pi * (lengthNonlocalTerm (γ s) (ν s) - lam s) := by
      rw [intervalIntegral.integral_sub (hBs.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, hL_int s, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]; ring
    have ha1 : Continuous fun θ ↦ 2 * (legendreCurvatureBeta (γ s) (ν s) θ *
        (deriv (deriv (legendreCurvatureBeta (γ s) (ν s))) θ +
          legendreCurvatureBeta (γ s) (ν s) θ)) := by
      have := hBs.continuous; have := hBs''.continuous; fun_prop
    have ha2 : Continuous fun θ ↦ 2 * lam s * legendreCurvatureBeta (γ s) (ν s) θ :=
      continuous_const.mul hBs.continuous
    have hsq_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * legendreCurvatureBeta (γ s) (ν s) θ *
          (iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) θ +
            legendreCurvatureBeta (γ s) (ν s) θ - lam s)) =
        2 * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ ^ 2) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2) -
          lam s * (2 * Real.pi * lengthNonlocalTerm (γ s) (ν s))) := by
      simp_rw [show ∀ θ, 2 * legendreCurvatureBeta (γ s) (ν s) θ *
          (iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) θ +
            legendreCurvatureBeta (γ s) (ν s) θ - lam s) =
        2 * (legendreCurvatureBeta (γ s) (ν s) θ *
          (deriv (deriv (legendreCurvatureBeta (γ s) (ν s))) θ +
            legendreCurvatureBeta (γ s) (ν s) θ)) -
        2 * lam s * legendreCurvatureBeta (γ s) (ν s) θ from fun θ ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; ring]
      rw [intervalIntegral.integral_sub (ha1.intervalIntegrable _ _) (ha2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hid, hL_int s]; ring
    refine hd_comb.congr_deriv ?_
    rw [hsq_int, hL_term, hE_eq s hs]
    norm_num; field_simp [Real.two_pi_pos.ne']; ring
  exact le_mul_exp_of_hasDerivWithinAt_le (c := 6) hE_deriv (fun s hs ↦ by
    have hg := eqn_gjgc hflow hs
    change 4 * E s ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2 at hg
    linarith) ht

/-- Explicit exponential decay of `|β - L / (2π)|` in terms of initial `β₀'`. -/
theorem abs_legendreCurvatureBeta_sub_lengthNonlocalTerm_le_exp {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {t : ℝ} (ht : 0 ≤ t)
    (θ : ℝ) :
    |legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)| ≤
      Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
        deriv (legendreCurvatureBeta γ₀ unitOuterNormal) s ^ 2) * Real.exp (-3 * t) := by
  have hBt := contDiff_slice_of_contDiffOn_Ici (contDiffOn_beta_of_nonlocal hflow) ht
  have hsob := abs_le_sqrt_two_pi_mul_integral_deriv_sq ((hBt.sub contDiff_const).of_le (by simp))
    (fun u ↦ by
      have hp := periodic_iteratedDeriv_legendreCurvatureBeta hflow ht 0 u
      simp only [iteratedDeriv_zero] at hp; exact congrArg (· - _) hp)
    ((isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_lengthNonlocalTerm
      hflow ht).integral_eq_zero (by decide)) θ
  simp_rw [show ∀ s, deriv (fun u ↦ legendreCurvatureBeta (γ t) (ν t) u -
      lengthNonlocalTerm (γ t) (ν t)) s = deriv (legendreCurvatureBeta (γ t) (ν t)) s from
    fun _ ↦ deriv_sub_const _] at hsob
  have hL2 := integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp hflow (i := 1) le_rfl ht
  rw [(isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_nonlocal hflow)).2.2.2.1,
    nu_eq_initial_of_isGaugeFixedLegendreFlow (gaugeFlow_of_nonlocal hflow) le_rfl] at hL2
  simp_rw [iteratedDeriv_one] at hL2
  exact abs_le_sqrt_two_pi_mul_exp_of_le_exp hsob hL2
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)

/-- Uniform exponential decay of `|β - L / (2π)|` along a flow, with `Λ₁` depending only on
`γ₀`. -/
theorem lem2_4 (γ₀ : ℝ → ℝ²) :
    ∃ Λ₁ ≥ 0, ∀ {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}, IsNonlocalUnitFlow γ₀ lam γ ν →
      ∀ {t : ℝ}, 0 ≤ t → ∀ θ : ℝ,
        |legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)| ≤
          Λ₁ * Real.exp (-3 * t) :=
  ⟨Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
      deriv (legendreCurvatureBeta γ₀ unitOuterNormal) s ^ 2),
    Real.sqrt_nonneg _,
    fun hflow _ ht θ ↦ abs_legendreCurvatureBeta_sub_lengthNonlocalTerm_le_exp hflow ht θ⟩

/-- Smooth `C^∞` convergence of `β(·, t)` to `r` along a flow whenever `L / (2π) → r`. -/
theorem tendstoInCInfty_legendreCurvatureBeta_of_tendsto_lengthNonlocalTerm {γ₀ : ℝ → ℝ²}
    {lam : ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²} (hflow : IsNonlocalUnitFlow γ₀ lam γ ν) {r : ℝ}
    (hr : Tendsto (fun t ↦ lengthNonlocalTerm (γ t) (ν t)) atTop (𝓝 r)) :
    TendstoInCInfty (fun t ↦ legendreCurvatureBeta (γ t) (ν t)) (fun _ ↦ r) := by
  refine tendstoInCInfty_of_norm_iteratedDeriv_le fun k ↦ ?_
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  cases k with
  | zero =>
    obtain ⟨Λ₁, _, hbound⟩ := lem2_4 γ₀
    refine ⟨fun t ↦ Λ₁ * Real.exp (-3 * t) + |lengthNonlocalTerm (γ t) (ν t) - r|, ?_, ?_⟩
    · simpa only [mul_zero, sub_self, abs_zero, add_zero] using
        (tendsto_const_nhds (x := Λ₁) |>.mul hexp_zero).add
          (hr.sub (tendsto_const_nhds (x := r))).abs
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht θ
      simp only [iteratedDeriv_zero, Real.norm_eq_abs]
      exact (abs_sub_le (legendreCurvatureBeta (γ t) (ν t) θ)
        (lengthNonlocalTerm (γ t) (ν t)) r).trans (add_le_add (hbound hflow ht θ) le_rfl)
  | succ n =>
    let C : ℝ := Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv (n + 2) (legendreCurvatureBeta (γ 0) (ν 0)) s ^ 2)
    refine ⟨fun t ↦ C * Real.exp (-3 * t),
      by simpa only [mul_zero] using tendsto_const_nhds (x := C) |>.mul hexp_zero, ?_⟩
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht θ
    have hconst : iteratedDeriv (n + 1) (fun _ : ℝ ↦ r) θ = 0 := by
      rw [iteratedDeriv_succ']; simp [deriv_const']
    rw [hconst, sub_zero, Real.norm_eq_abs]
    exact abs_iteratedDeriv_legendreCurvatureBeta_le_exp hflow (i := n + 1) (by omega) ht θ

end Papers.arxiv_2404_11872
