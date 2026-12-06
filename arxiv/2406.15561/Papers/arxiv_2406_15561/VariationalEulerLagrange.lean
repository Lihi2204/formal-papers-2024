module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2406_15561.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2406_15561.FokkerPlanck

/-!
# Ring Level-2.5 Reduction, Brownian Lower Bound, and Euler–Lagrange Equation

Formalization of §3.2.2–§3.2.3 (`:542–593`) and the Brownian lower-bound discussion (`:816–828`)
of `arXiv:2406.15561v1`: reduction of the ring level-2.5 rate functional to angular current `ω`,
zero-rate characterization, Cauchy–Schwarz Brownian lower bound, Gateaux first variation of the
contracted Lagrangian, and the Riccati Euler–Lagrange equation.

## Main declarations

* `level25RateRingExtended`, `level25RateRingExtended_def`,
  `level25RateRingExtended_const`, `level25RateRingExtended_of_not_const`,
  `level25RateRingExtended_eq_final_of_const`, `level25RateRing_eq_final`,
  `level25RateRingFinal_nonneg`, `level25RateRingFinal_eq_zero_iff`,
  `four_pi_sq_le_integral_inv_of_isRingDensity`, `four_pi_sq_lt_integral_inv_of_nonconst`,
  `brownian_rate_le_level25RateRingFinal`, `level25RateRingFinal_uniform`,
  `brownian_rate_lt_level25RateRingFinal`, `brownian_rate_lt_level25RateRingFinal_of_not_ae_const`,
  `sInf_level25RateRingFinal_eq_brownian`:
  extended ring rate functional, ring reduction, zero-rate characterization, Cauchy–Schwarz
  Brownian lower bound, and global infimum over `C¹` ring densities.
* `firstVarIntegrand`, `hasDerivAt_lagrangian25_firstVar`,
  `integral_firstVarIntegrand_eq_eulerLagrange`, `hasDerivAt_lagrangian25`,
  `eulerLagrangeResidual_uniform`, `eulerLagrangeResidual_eq_sub_of_current_eq_zero`,
  `eulerLagrangeResidual_gibbs_ne_zero`, `gibbsDensity_eulerLagrange_eq_zero_iff`: first
  variation, Fubini swap, and Euler–Lagrange stationarity analysis.
* `hasDerivAt_lagrangian25_k`, `erratum_lagrangian25_k_constraint`, `lagrangian25Repaired`,
  `lagrangian25Repaired_apply`, `lagrangian25Repaired_eq_add`,
  `hasDerivAt_lagrangian25Repaired_k`, `deriv_lagrangian25Repaired_k_eq_zero_iff`,
  `hasDerivAt_lagrangian25Repaired`: Lagrange-multiplier derivative, erratum disproof,
  and normalized repaired Lagrangian.

## Source correspondence & errata

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`):
  §3.2.2–§3.2.3 Eqs. (54)–(59) (`:542–593`) and §4.2 (`:816–828`).
* Source discrepancies: In Eq. (57) (`:574–576`), placing `k (ρ(θ) - 1)` inside
  `∫_0^{2π} ... dθ` gives `∂ℒ/∂k = (D/2)(∫_0^{2π} ρ - 2π)` rather than `∫_0^{2π} ρ - 1`
  (`erratum_lagrangian25_k_constraint`); repairing the integrand to `k (ρ(θ) - (2π)⁻¹)`
  (`lagrangian25Repaired`) restores the unit-mass constraint without changing the `ρ`-variation.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2406_15561

private lemma ci {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable f volume 0 (2 * π) := hf.intervalIntegrable _ _

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hfun : (fun t ↦ f (t + T)) = f := funext hf
  have hcomp : deriv (fun t ↦ f (t + T)) θ = deriv f (θ + T) := by
    simpa using deriv_comp_add_const f T θ
  rw [← hcomp, hfun]

private lemma exists_add_zsmul_mem_Ico_two_pi (θ : ℝ) :
    ∃ m : ℤ, θ + m • (2 * π) ∈ Ico (0 : ℝ) (2 * π) := by
  refine ⟨-⌊θ / (2 * π)⌋, ?_, ?_⟩
  · have hfl := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * π)))
    rw [zsmul_eq_mul, Int.cast_neg]; linarith
  · have hfl := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * π)))
    rw [zsmul_eq_mul, Int.cast_neg]; linarith

private lemma integral_eq_zero_iff_of_nonneg_continuous {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫ x in a..b, f x = 0 ↔ ∀ x ∈ Icc a b, f x = 0 := by
  constructor
  · intro hint x hx
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hf_nn x hx) (Ne.symm hne)
    have hopen : IsOpen (f ⁻¹' Ioi (0 : ℝ) ∩ Ioo a b) :=
      (isOpen_Ioi.preimage hf_cont).inter isOpen_Ioo
    have hx_cl : x ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
    have hne_empty : (f ⁻¹' Ioi (0 : ℝ) ∩ Ioo a b).Nonempty :=
      mem_closure_iff_nhds.mp hx_cl _ ((isOpen_Ioi.preimage hf_cont).mem_nhds hpos)
    have hmeas_pos : 0 < volume (Function.support f ∩ Ioc a b) :=
      lt_of_lt_of_le (hopen.measure_pos volume hne_empty)
        (measure_mono fun y hy ↦ ⟨ne_of_gt hy.1, Ioo_subset_Ioc_self hy.2⟩)
    have hae : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (uIoc a b)] f := by
      rw [uIoc_of_le hab.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hf_nn y (Ioc_subset_Icc_self hy)
    have hpos_int : 0 < ∫ t in a..b, f t := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr hmeas_pos
      · rw [← uIoc_of_le hab.le]; exact hae
      · exact hf_cont.integrableOn_Ioc
    exact hpos_int.ne' hint
  · intro hz
    exact (intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hab.le] at ht; exact hz t ht).trans intervalIntegral.integral_zero

/-! ### Section 3.2.2 & 4.2: Ring Reduction and Cauchy–Schwarz Brownian Lower Bound -/

private lemma continuous_actionResidual (c D φ : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) :
    Continuous (actionResidual c D φ ρ) := by
  have hρ_int := hρ_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  rw [show actionResidual c D φ ρ = fun θ ↦ deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D
    from funext (actionResidual_apply c D φ ρ)]
  exact (hρ_cd.continuous_deriv_one.div (continuous_const.mul hρ_cd.continuous)
      fun θ ↦ mul_ne_zero two_ne_zero (hρ_pos θ).ne').sub
    ((effectiveDrift_smooth c φ hρ_int).continuous.div_const D)

private lemma level25RateRingFinal_eq_add (c D φ ω : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) :
    level25RateRingFinal c D φ ρ ω =
      (D / 2) * (∫ θ in (0 : ℝ)..(2 * π), ρ θ * (actionResidual c D φ ρ θ) ^ 2) +
        (D / 2) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2) * ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹) := by
  have ht1 : IntervalIntegrable (fun θ ↦ ρ θ * (actionResidual c D φ ρ θ) ^ 2)
      volume 0 (2 * π) :=
    ci (hρ_cd.continuous.mul ((continuous_actionResidual c D φ hρ_pos hρ_cd).pow 2))
  have ht2 : IntervalIntegrable (fun θ ↦ ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ θ)⁻¹)
      volume 0 (2 * π) :=
    ci (continuous_const.mul (hρ_cd.continuous.inv₀ fun θ ↦ (hρ_pos θ).ne'))
  have hsplit := intervalIntegral.integral_add ht1 ht2
  simp only [actionResidual_apply] at hsplit
  rw [level25RateRingFinal_apply, hsplit, mul_add, intervalIntegral.integral_const_mul]
  simp only [← actionResidual_apply]

/-- Extended ring level-2.5 large deviation rate functional `I_{2.5}^{(SID)}[ρ, j]`
(Eq. (54), `:547`): equals `ENNReal.ofReal (level25RateRing c D φ ρ (j 0))` when `0 < D`,
`ρ` is a `C¹` normalized ring density, and `j` is differentiable with zero derivative
everywhere, and `⊤` otherwise. -/
@[nolint defsWithUnderscore]
def level25RateRingExtended (c D φ : ℝ) (ρ j : ℝ → ℝ) : ENNReal :=
  @ite ENNReal
    (0 < D ∧ IsRingDensity ρ ∧ ContDiff ℝ 1 ρ ∧ Differentiable ℝ j ∧ ∀ θ : ℝ, deriv j θ = 0)
    (Classical.propDecidable _) (ENNReal.ofReal (level25RateRing c D φ ρ (j 0))) ⊤

/-- Unfolding of `level25RateRingExtended`. -/
theorem level25RateRingExtended_def (c D φ : ℝ) (ρ j : ℝ → ℝ) :
    level25RateRingExtended c D φ ρ j =
      @ite ENNReal
        (0 < D ∧ IsRingDensity ρ ∧ ContDiff ℝ 1 ρ ∧ Differentiable ℝ j ∧ ∀ θ : ℝ, deriv j θ = 0)
        (Classical.propDecidable _) (ENNReal.ofReal (level25RateRing c D φ ρ (j 0))) ⊤ := by rfl

/-- On a constant current `fun _ ↦ j₀` with `0 < D` and `C¹` `IsRingDensity` `ρ`,
`level25RateRingExtended` reduces to `ENNReal.ofReal (level25RateRing c D φ ρ j₀)`. -/
theorem level25RateRingExtended_const (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) (j₀ : ℝ) :
    level25RateRingExtended c D φ ρ (fun _ ↦ j₀) =
      ENNReal.ofReal (level25RateRing c D φ ρ j₀) := by
  rw [level25RateRingExtended_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
    fun h ↦ absurd ⟨hD, hρ_dens, hρ_cd, differentiable_const j₀, fun θ ↦ deriv_const θ j₀⟩ h

/-- When `j` does not satisfy `Differentiable ℝ j ∧ ∀ θ, deriv j θ = 0`,
`level25RateRingExtended` takes the value `⊤`. -/
@[simp] theorem level25RateRingExtended_of_not_const (c D φ : ℝ) (ρ : ℝ → ℝ) {j : ℝ → ℝ}
    (hj : ¬ (Differentiable ℝ j ∧ ∀ θ : ℝ, deriv j θ = 0)) :
    level25RateRingExtended c D φ ρ j = ⊤ := by
  rw [level25RateRingExtended_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
    fun h ↦ absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ hj

/-- Ring reduction (Eqs. (54)–(55), `:547 = :556`): for any `0 < D`, `C¹` `IsRingDensity` `ρ`,
and `ω = 2π j`, `level25RateRing c D φ ρ j = level25RateRingFinal c D φ ρ ω`. -/
theorem level25RateRing_eq_final (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) {j ω : ℝ}
    (hω : ω = 2 * π * j) :
    level25RateRing c D φ ρ j = level25RateRingFinal c D φ ρ ω := by
  obtain ⟨hper, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  have hρ_int := hρ_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  have hlog_int : ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * deriv ρ θ = 0 := by
    have hlog_cont : Continuous (fun θ ↦ deriv ρ θ / ρ θ) :=
      hρ_cd.continuous_deriv_one.div hρ_cd.continuous fun θ ↦ (hpos θ).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hρ_cd.differentiable_one θ).hasDerivAt.log (hpos θ).ne') (ci hlog_cont)
    have hp := hper 0; rw [zero_add] at hp
    rw [show (fun θ ↦ (ρ θ)⁻¹ * deriv ρ θ) = fun θ ↦ deriv ρ θ / ρ θ from funext fun _ ↦ by ring,
      hftc, hp, sub_self]
  have hcross : ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * ringFPCurrent c D φ ρ θ = 0 := by
    have hinv_int : IntervalIntegrable (fun θ ↦ (ρ θ)⁻¹ * deriv ρ θ) volume 0 (2 * π) :=
      ci ((hρ_cd.continuous.inv₀ fun θ ↦ (hpos θ).ne').mul hρ_cd.continuous_deriv_one)
    rw [show (fun θ ↦ (ρ θ)⁻¹ * ringFPCurrent c D φ ρ θ) =
        fun θ ↦ effectiveDrift c φ ρ θ - (D / 2) * ((ρ θ)⁻¹ * deriv ρ θ) from
        funext fun θ ↦ by rw [ringFPCurrent_apply]; field_simp [(hpos θ).ne'],
      intervalIntegral.integral_sub (ci (effectiveDrift_smooth c φ hρ_int).continuous)
        (hinv_int.const_mul _),
      intervalIntegral.integral_const_mul, integral_effectiveDrift_eq_zero c φ hρ_int, hlog_int]
    ring
  have hfirst : (1 / (2 * D)) *
      ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * (ringFPCurrent c D φ ρ θ) ^ 2 =
      (D / 2) * ∫ θ in (0 : ℝ)..(2 * π), ρ θ * (actionResidual c D φ ρ θ) ^ 2 := by
    rw [show (fun θ ↦ (ρ θ)⁻¹ * (ringFPCurrent c D φ ρ θ) ^ 2) =
        fun θ ↦ D ^ 2 * (ρ θ * (actionResidual c D φ ρ θ) ^ 2) from
        funext fun θ ↦ by
          rw [ringFPCurrent_apply, actionResidual_apply]; field_simp [hD.ne', (hpos θ).ne']; ring,
      intervalIntegral.integral_const_mul]
    field_simp [hD.ne']
  rw [level25RateRing_apply, hcross, hfirst,
    level25RateRingFinal_eq_add c D φ ω hpos hρ_cd, hω]
  field_simp [hD.ne', Real.pi_ne_zero]; ring

/-- Reduction of `level25RateRingExtended` on a constant current `fun _ ↦ j₀` to the
simplified angular-current rate `ENNReal.ofReal (level25RateRingFinal c D φ ρ ω)` with
`ω = 2 * π * j₀` (Eqs. (54)–(55), `:547 = :556`). -/
theorem level25RateRingExtended_eq_final_of_const (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) {j₀ ω : ℝ}
    (hω : ω = 2 * π * j₀) :
    level25RateRingExtended c D φ ρ (fun _ ↦ j₀) =
      ENNReal.ofReal (level25RateRingFinal c D φ ρ ω) := by
  rw [level25RateRingExtended_const c D φ hD hρ_dens hρ_cd,
    level25RateRing_eq_final c D φ hD hρ_dens hρ_cd hω]

/-- Nonnegativity of `level25RateRingFinal` for `0 < D` and strictly positive `ρ`. -/
theorem level25RateRingFinal_nonneg (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (ω : ℝ) :
    0 ≤ level25RateRingFinal c D φ ρ ω := by
  rw [level25RateRingFinal_apply]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      add_nonneg (mul_nonneg (hρ_pos θ).le (sq_nonneg _))
        (mul_nonneg (by positivity) (inv_nonneg.mpr (hρ_pos θ).le)))

/-- Zero-rate characterization of `level25RateRingFinal`: the rate vanishes if and only if
`ω = 0` and the stationary Fokker–Planck probability current vanishes everywhere. -/
theorem level25RateRingFinal_eq_zero_iff (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) (ω : ℝ) :
    level25RateRingFinal c D φ ρ ω = 0 ↔ ω = 0 ∧ ∀ θ, ringFPCurrent c D φ ρ θ = 0 := by
  obtain ⟨hper, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  let g : ℝ → ℝ := fun θ ↦
    ρ θ * (actionResidual c D φ ρ θ) ^ 2 + ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ θ)⁻¹
  have hg_cont : Continuous g :=
    (hρ_cd.continuous.mul ((continuous_actionResidual c D φ hpos hρ_cd).pow 2)).add
      (continuous_const.mul (hρ_cd.continuous.inv₀ fun θ ↦ (hpos θ).ne'))
  have hg_nn : ∀ θ ∈ Icc (0 : ℝ) (2 * π), 0 ≤ g θ := fun θ _ ↦
    add_nonneg (mul_nonneg (hpos θ).le (sq_nonneg _))
      (mul_nonneg (by positivity) (inv_nonneg.mpr (hpos θ).le))
  have hcur_eq : ∀ θ, ringFPCurrent c D φ ρ θ = -D * ρ θ * actionResidual c D φ ρ θ := fun θ ↦ by
    rw [ringFPCurrent_apply, actionResidual_apply]; field_simp [hD.ne', (hpos θ).ne']; ring
  constructor
  · intro hrate
    rw [level25RateRingFinal_apply] at hrate
    simp only [← actionResidual_apply] at hrate
    have hint0 : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0 :=
      (mul_eq_zero.mp hrate).resolve_left (by positivity)
    have hpt0 := (integral_eq_zero_iff_of_nonneg_continuous Real.two_pi_pos hg_cont hg_nn).mp hint0
    have h0 := hpt0 0 ⟨le_rfl, Real.two_pi_pos.le⟩
    have hω : ω = 0 := by
      have ht1_nn : 0 ≤ ρ 0 * (actionResidual c D φ ρ 0) ^ 2 := mul_nonneg (hpos 0).le (sq_nonneg _)
      have ht2_nn : 0 ≤ ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ 0)⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (hpos 0).le)
      have ht2 : ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ 0)⁻¹ = 0 := by dsimp [g] at h0; linarith
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_right
        (inv_ne_zero (hpos 0).ne'))).resolve_right (by positivity))
    have hres_per : Function.Periodic (actionResidual c D φ ρ) (2 * π) := fun θ ↦ by
      simp only [actionResidual_apply, periodic_deriv hper θ, hper θ,
        effectiveDrift_periodic c φ ρ θ]
    refine ⟨hω, fun θ ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_add_zsmul_mem_Ico_two_pi θ
    have hgm := hpt0 (θ + m • (2 * π)) ⟨hm.1, hm.2.le⟩
    have hm_t1 : ρ (θ + m • (2 * π)) * (actionResidual c D φ ρ (θ + m • (2 * π))) ^ 2 = 0 := by
      dsimp [g] at hgm
      have : 0 ≤ ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ (θ + m • (2 * π)))⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (hpos _).le)
      have : 0 ≤ ρ (θ + m • (2 * π)) * (actionResidual c D φ ρ (θ + m • (2 * π))) ^ 2 :=
        mul_nonneg (hpos _).le (sq_nonneg _)
      linarith
    have har0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hm_t1).resolve_left (hpos _).ne')
    rw [hres_per.zsmul] at har0; rw [hcur_eq θ, har0, mul_zero]
  · rintro ⟨rfl, hJ⟩
    rw [level25RateRingFinal_apply]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * π),
        ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
          0 ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ θ)⁻¹ = ∫ _ in (0 : ℝ)..(2 * π), (0 : ℝ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        have hJθ := hJ θ; rw [hcur_eq θ] at hJθ
        have har0 := (mul_eq_zero.mp hJθ).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr hD.ne') (hpos θ).ne')
        rw [← actionResidual_apply, har0]; ring
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]

private lemma integral_inv_sub_four_pi_sq {ρ : ℝ → ℝ} (hρ_dens : IsRingDensity ρ)
    (hρ_cont : Continuous ρ) :
    ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * (1 - 2 * π * ρ θ) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹) - 4 * π ^ 2 := by
  obtain ⟨_, hpos, hnorm⟩ := (isRingDensity_iff ρ).mp hρ_dens
  have hinv_int : IntervalIntegrable (fun θ ↦ (ρ θ)⁻¹) volume 0 (2 * π) :=
    ci (hρ_cont.inv₀ fun θ ↦ (hpos θ).ne')
  have hc_int : IntervalIntegrable (fun _ : ℝ ↦ 4 * π) volume 0 (2 * π) := ci continuous_const
  have hρ_int : IntervalIntegrable (fun θ ↦ 4 * π ^ 2 * ρ θ) volume 0 (2 * π) :=
    ci (continuous_const.mul hρ_cont)
  rw [show (fun θ ↦ (ρ θ)⁻¹ * (1 - 2 * π * ρ θ) ^ 2) =
      fun θ ↦ ((ρ θ)⁻¹ - 4 * π) + 4 * π ^ 2 * ρ θ from funext fun θ ↦ by
        field_simp [(hpos θ).ne']; ring,
    intervalIntegral.integral_add (hinv_int.sub hc_int) hρ_int,
    intervalIntegral.integral_sub hinv_int hc_int,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hnorm]
  simp only [sub_zero, smul_eq_mul]; ring

/-- Cauchy–Schwarz inequality for positive normalized ring densities:
`(2π)² ≤ ∫_0^{2π} ρ(θ)⁻¹ dθ`. -/
theorem four_pi_sq_le_integral_inv_of_isRingDensity {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cont : Continuous ρ) :
    4 * π ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ := by
  obtain ⟨_, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * (1 - 2 * π * ρ θ) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      mul_nonneg (inv_nonneg.mpr (hpos θ).le) (sq_nonneg _)
  linarith [integral_inv_sub_four_pi_sq hρ_dens hρ_cont]

/-- Strict Cauchy–Schwarz inequality for non-constant continuous `IsRingDensity`:
`4π² < ∫_0^{2π} ρ(θ)⁻¹ dθ`. -/
theorem four_pi_sq_lt_integral_inv_of_nonconst {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cont : Continuous ρ)
    (hnonconst : ∃ θ₁ θ₂, ρ θ₁ ≠ ρ θ₂) :
    4 * π ^ 2 < ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ := by
  obtain ⟨hper, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  refine lt_of_le_of_ne (four_pi_sq_le_integral_inv_of_isRingDensity hρ_dens hρ_cont) fun heq ↦ ?_
  have hint0 : ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * (1 - 2 * π * ρ θ) ^ 2 = 0 := by
    rw [integral_inv_sub_four_pi_sq hρ_dens hρ_cont, ← heq, sub_self]
  have hf_cont : Continuous (fun θ ↦ (ρ θ)⁻¹ * (1 - 2 * π * ρ θ) ^ 2) :=
    (hρ_cont.inv₀ fun θ ↦ (hpos θ).ne').mul
      ((continuous_const.sub (continuous_const.mul hρ_cont)).pow 2)
  have hpt := (integral_eq_zero_iff_of_nonneg_continuous Real.two_pi_pos hf_cont
    fun θ _ ↦ mul_nonneg (inv_nonneg.mpr (hpos θ).le) (sq_nonneg _)).mp hint0
  have hconst : ∀ θ, ρ θ = (2 * π)⁻¹ := fun θ ↦ by
    obtain ⟨m, hm⟩ := exists_add_zsmul_mem_Ico_two_pi θ
    have h0 := hpt (θ + m • (2 * π)) ⟨hm.1, hm.2.le⟩
    have hlin := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hpos _).ne'))
    rw [hper.zsmul] at hlin; exact eq_inv_of_mul_eq_one_right (by linarith)
  obtain ⟨θ₁, θ₂, hne⟩ := hnonconst
  exact hne (by rw [hconst θ₁, hconst θ₂])

/-- **Brownian Cauchy–Schwarz lower bound**: for any `0 < D` and `C¹` `IsRingDensity` `ρ`,
the pure Brownian current rate `ω² / (2 D)` bounds `level25RateRingFinal c D φ ρ ω` from
below (`:816–828`). -/
theorem brownian_rate_le_level25RateRingFinal (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) (ω : ℝ) :
    ω ^ 2 / (2 * D) ≤ level25RateRingFinal c D φ ρ ω := by
  obtain ⟨_, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  rw [level25RateRingFinal_eq_add c D φ ω hpos hρ_cd]
  have h1_nn : 0 ≤ (D / 2) * ∫ θ in (0 : ℝ)..(2 * π), ρ θ * (actionResidual c D φ ρ θ) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le
      fun θ _ ↦ mul_nonneg (hpos θ).le (sq_nonneg _))
  have hcs := four_pi_sq_le_integral_inv_of_isRingDensity hρ_dens hρ_cd.continuous
  have h2_le : ω ^ 2 / (2 * D) ≤
      (D / 2) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2) * ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹) := by
    rw [show ω ^ 2 / (2 * D) = (D / 2) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (4 * π ^ 2)) by
      field_simp [hD.ne', Real.pi_ne_zero]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
  exact le_add_of_nonneg_of_le h1_nn h2_le

/-- Uniform density `(2π)⁻¹` achieves equality `level25RateRingFinal = ω² / (2 D)`. -/
theorem level25RateRingFinal_uniform (c D φ : ℝ) (hD : 0 < D) (ω : ℝ) :
    level25RateRingFinal c D φ (fun _ : ℝ ↦ (2 * π)⁻¹) ω = ω ^ 2 / (2 * D) := by
  rw [level25RateRingFinal_apply]
  have heq : (fun θ : ℝ ↦
      (2 * π)⁻¹ * (deriv (fun _ : ℝ ↦ (2 * π)⁻¹) θ / (2 * (2 * π)⁻¹) -
        effectiveDrift c φ (fun _ : ℝ ↦ (2 * π)⁻¹) θ / D) ^ 2 +
      ω ^ 2 / (4 * π ^ 2 * D ^ 2) * ((2 * π)⁻¹)⁻¹) =
      fun _ ↦ ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (2 * π) := by
    ext θ; rw [deriv_const, effectiveDrift_uniform]; simp only [zero_div, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, inv_inv]
  rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hD.ne', Real.pi_ne_zero]; ring

/-- Strict Brownian lower bound: when `0 < D`, `ω ≠ 0`, and `ρ` is non-constant, the level-2.5
rate strictly exceeds `ω² / (2 D)`. -/
theorem brownian_rate_lt_level25RateRingFinal (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) {ω : ℝ} (hω : ω ≠ 0)
    (hnonconst : ∃ θ₁ θ₂, ρ θ₁ ≠ ρ θ₂) :
    ω ^ 2 / (2 * D) < level25RateRingFinal c D φ ρ ω := by
  obtain ⟨_, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  rw [level25RateRingFinal_eq_add c D φ ω hpos hρ_cd]
  have h1_nn : 0 ≤ (D / 2) * ∫ θ in (0 : ℝ)..(2 * π), ρ θ * (actionResidual c D φ ρ θ) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le
      fun θ _ ↦ mul_nonneg (hpos θ).le (sq_nonneg _))
  have hcs := four_pi_sq_lt_integral_inv_of_nonconst hρ_dens hρ_cd.continuous hnonconst
  have h2_lt : ω ^ 2 / (2 * D) <
      (D / 2) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2) * ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹) := by
    rw [show ω ^ 2 / (2 * D) = (D / 2) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (4 * π ^ 2)) by
      field_simp [hD.ne', Real.pi_ne_zero]]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left hcs (div_pos (sq_pos_of_ne_zero hω) (by positivity))) (by positivity)
  exact lt_add_of_nonneg_of_lt h1_nn h2_lt

/-- Strict Brownian lower bound whenever `ω ≠ 0` and `ρ` is not almost everywhere equal to
`(2π)⁻¹` on `(0, 2π]`. -/
theorem brownian_rate_lt_level25RateRingFinal_of_not_ae_const (c D φ : ℝ) (hD : 0 < D)
    {ρ : ℝ → ℝ} (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 1 ρ) {ω : ℝ} (hω : ω ≠ 0)
    (hnot_ae : ¬ (∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), ρ θ = (2 * π)⁻¹)) :
    ω ^ 2 / (2 * D) < level25RateRingFinal c D φ ρ ω := by
  refine brownian_rate_lt_level25RateRingFinal c D φ hD hρ_dens hρ_cd hω ?_
  by_contra hconst
  push Not at hconst
  have hnorm := ((isRingDensity_iff ρ).mp hρ_dens).2.2
  rw [show ρ = fun _ ↦ ρ 0 from funext fun θ ↦ hconst θ 0,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm
  have hval : ρ 0 = (2 * π)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  exact hnot_ae (ae_of_all _ fun θ ↦ (hconst θ 0).trans hval)

/-- Global contraction infimum of `level25RateRingFinal` over all `C¹` normalized ring
densities (Eq. (56), `:567`): for any `0 < D`, the infimum equals the pure Brownian rate
`ω ^ 2 / (2 * D)`, attained at the uniform density `(2π)⁻¹`. Note that §3.2.3–§3.2.4 studies
the local perturbative branch around the localized stationary density `ρ_inv` for `c / D > 1 / 2`,
whereas the global infimum over all `C¹` ring densities equals the Brownian rate attained at
`(2π)⁻¹`. -/
theorem sInf_level25RateRingFinal_eq_brownian (c D φ ω : ℝ) (hD : 0 < D) :
    sInf { r : ℝ | ∃ ρ : ℝ → ℝ, IsRingDensity ρ ∧ ContDiff ℝ 1 ρ ∧
      r = level25RateRingFinal c D φ ρ ω } = ω ^ 2 / (2 * D) := by
  let S : Set ℝ := { r : ℝ | ∃ ρ : ℝ → ℝ, IsRingDensity ρ ∧ ContDiff ℝ 1 ρ ∧
    r = level25RateRingFinal c D φ ρ ω }
  have hmem : ω ^ 2 / (2 * D) ∈ S :=
    ⟨fun _ ↦ (2 * π)⁻¹, isRingDensity_uniform, contDiff_const,
      (level25RateRingFinal_uniform c D φ hD ω).symm⟩
  have hlb : ∀ r ∈ S, ω ^ 2 / (2 * D) ≤ r := by
    rintro r ⟨ρ, hρ_dens, hρ_cd, rfl⟩
    exact brownian_rate_le_level25RateRingFinal c D φ hD hρ_dens hρ_cd ω
  exact le_antisymm (csInf_le ⟨ω ^ 2 / (2 * D), hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-! ### Section 3.2.3: Current Contraction & Euler–Lagrange Equation -/

/-- First-variation integrand `(d/dε)|_{ε=0}` of the contraction Lagrangian integrand (Eq. (58),
`:580`). -/
@[nolint defsWithUnderscore]
def firstVarIntegrand (c D ω k : ℝ) (ρ η : ℝ → ℝ) (θ : ℝ) : ℝ :=
  η θ * ((actionResidual c D π ρ θ) ^ 2 + k -
      (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2))) +
    2 * ρ θ * actionResidual c D π ρ θ *
      (deriv η θ / (2 * ρ θ) - 2 * deriv ρ θ * η θ / (2 * ρ θ) ^ 2 -
        (2 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * η θ₁)

/-- Function-level unfolding of `firstVarIntegrand`. -/
theorem firstVarIntegrand_def (c D ω k : ℝ) (ρ η : ℝ → ℝ) :
    firstVarIntegrand c D ω k ρ η = fun θ ↦
      η θ * ((actionResidual c D π ρ θ) ^ 2 + k -
          (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2))) +
        2 * ρ θ * actionResidual c D π ρ θ *
          (deriv η θ / (2 * ρ θ) - 2 * deriv ρ θ * η θ / (2 * ρ θ) ^ 2 -
            (2 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * η θ₁) := by rfl

/-- Pointwise evaluation of `firstVarIntegrand`. -/
@[simp] theorem firstVarIntegrand_apply (c D ω k : ℝ) (ρ η : ℝ → ℝ) (θ : ℝ) :
    firstVarIntegrand c D ω k ρ η θ =
      η θ * ((actionResidual c D π ρ θ) ^ 2 + k -
          (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2))) +
        2 * ρ θ * actionResidual c D π ρ θ *
          (deriv η θ / (2 * ρ θ) - 2 * deriv ρ θ * η θ / (2 * ρ θ) ^ 2 -
            (2 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * η θ₁) := by rfl

private lemma contDiff_actionResidual (c D φ : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 2 ρ) :
    ContDiff ℝ 1 (actionResidual c D φ ρ) := by
  have hρ_int := hρ_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  rw [show actionResidual c D φ ρ = fun θ ↦ deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D
    from funext (actionResidual_apply c D φ ρ)]
  have hderiv1 : ContDiff ℝ 1 (deriv ρ) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hρ_cd).2.2
  exact (hderiv1.div (contDiff_const.mul (hρ_cd.of_le (by decide)))
    fun θ ↦ mul_ne_zero two_ne_zero (hρ_pos θ).ne').sub
    (((effectiveDrift_smooth c φ hρ_int).of_le le_top).div_const D)

private lemma continuous_sin_conv_left {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun θ ↦ ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * g θ₁) := by
  have h : ∀ θ, (∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * g θ₁) =
      Real.cos θ * (∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin θ₁ * g θ₁) -
        Real.sin θ * (∫ θ₁ in (0 : ℝ)..(2 * π), Real.cos θ₁ * g θ₁) := fun θ ↦ by
    rw [show (fun θ₁ ↦ Real.sin (θ₁ - θ) * g θ₁) =
        fun θ₁ ↦ Real.cos θ * (Real.sin θ₁ * g θ₁) - Real.sin θ * (Real.cos θ₁ * g θ₁) from
        funext fun θ₁ ↦ by rw [Real.sin_sub]; ring,
      intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [h]; fun_prop

private lemma continuous_sin_conv_right {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun θ ↦ ∫ θ₁ in (0 : ℝ)..(2 * π), g θ₁ * Real.sin (θ - θ₁)) := by
  have h : ∀ θ, (∫ θ₁ in (0 : ℝ)..(2 * π), g θ₁ * Real.sin (θ - θ₁)) =
      Real.sin θ * (∫ θ₁ in (0 : ℝ)..(2 * π), g θ₁ * Real.cos θ₁) -
        Real.cos θ * (∫ θ₁ in (0 : ℝ)..(2 * π), g θ₁ * Real.sin θ₁) := fun θ ↦ by
    rw [show (fun θ₁ ↦ g θ₁ * Real.sin (θ - θ₁)) =
        fun θ₁ ↦ Real.sin θ * (g θ₁ * Real.cos θ₁) - Real.cos θ * (g θ₁ * Real.sin θ₁) from
        funext fun θ₁ ↦ by rw [Real.sin_sub]; ring,
      intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [h]; fun_prop

/-- Unconstrained Gateaux first variation of `lagrangian25` (`:580`). -/
theorem hasDerivAt_lagrangian25_firstVar (c D ω k : ℝ) (hD : 0 < D) {ρ η : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) (hη_cd : ContDiff ℝ 1 η) :
    HasDerivAt (fun ε ↦ lagrangian25 c D π ω k (fun θ ↦ ρ θ + ε * η θ))
      ((D / 2) * ∫ θ in (0 : ℝ)..(2 * π), firstVarIntegrand c D ω k ρ η θ) 0 := by
  have hρ_int := ci hρ_cd.continuous
  have hη_int := ci hη_cd.continuous
  let Fη : ℝ → ℝ := effectiveDrift c π η
  have hFη_cont : Continuous Fη := (effectiveDrift_smooth c π hη_int).continuous
  have hFρ_cont : Continuous (effectiveDrift c π ρ) := (effectiveDrift_smooth c π hρ_int).continuous
  have hFη_eq : ∀ θ, Fη θ = 2 * c * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * η θ₁ :=
    fun θ ↦ by
      dsimp [Fη]; rw [effectiveDrift_pi_eq_sine, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ₁ _ ↦ by ring
  let ρE : ℝ → ℝ → ℝ := fun ε θ ↦ ρ θ + ε * η θ
  let dρE : ℝ → ℝ → ℝ := fun ε θ ↦ deriv ρ θ + ε * deriv η θ
  let AE : ℝ → ℝ → ℝ := fun ε θ ↦
    dρE ε θ / (2 * ρE ε θ) - (effectiveDrift c π ρ θ + ε * Fη θ) / D
  let L : ℝ → ℝ → ℝ := fun ε θ ↦
    ρE ε θ * (AE ε θ) ^ 2 + (ρE ε θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρE ε θ - 1)
  let dAE : ℝ → ℝ → ℝ := fun ε θ ↦
    (deriv η θ * (2 * ρE ε θ) - dρE ε θ * (2 * η θ)) / (2 * ρE ε θ) ^ 2 - Fη θ / D
  let dL : ℝ → ℝ → ℝ := fun ε θ ↦
    η θ * (AE ε θ) ^ 2 + 2 * ρE ε θ * AE ε θ * dAE ε θ -
      η θ * (ρE ε θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * η θ
  have hLag_eq : ∀ ε : ℝ,
      lagrangian25 c D π ω k (fun θ ↦ ρ θ + ε * η θ) =
        (D / 2) * ∫ θ in (0 : ℝ)..(2 * π), L ε θ := fun ε ↦ by
    rw [lagrangian25_apply]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hd : deriv (fun t ↦ ρ t + ε * η t) θ = deriv ρ θ + ε * deriv η θ :=
      ((hρ_cd.differentiable_one θ).hasDerivAt.add
        ((hη_cd.differentiable_one θ).hasDerivAt.const_mul ε)).deriv
    have hF : effectiveDrift c π (fun t ↦ ρ t + ε * η t) θ =
        effectiveDrift c π ρ θ + ε * Fη θ := by
      rw [effectiveDrift_apply, effectiveDrift_apply, show Fη θ = effectiveDrift c π η θ from rfl,
        effectiveDrift_apply,
        show (fun θ₁ ↦ 2 * c * Real.sin (θ₁ - θ + π) * (ρ θ₁ + ε * η θ₁)) =
          fun θ₁ ↦ 2 * c * Real.sin (θ₁ - θ + π) * ρ θ₁ +
            ε * (2 * c * Real.sin (θ₁ - θ + π) * η θ₁) from funext fun _ ↦ by ring,
        intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
        intervalIntegral.integral_const_mul]; ring
    dsimp [L, AE, ρE, dρE]; rw [hd, hF]
  obtain ⟨θm, _, hθm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ hρ_cd.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cd.continuous.continuousOn
  let M : ℝ := max M₀ 0
  let δ : ℝ := ρ θm / (2 * (M + 1))
  have hm : 0 < ρ θm := hρ_pos θm
  have hδ : 0 < δ := by positivity
  let S : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) δ ×ˢ Icc (0 : ℝ) (2 * π)
  have hρE_pos : ∀ p ∈ S, 0 < ρE p.1 p.2 := by
    rintro ⟨ε, θ⟩ ⟨hε, hθ⟩
    have hε_le : |ε| ≤ δ := by simpa [Real.dist_eq] using hε
    have hprod : |ε * η θ| ≤ δ * M := by
      rw [abs_mul]; exact mul_le_mul hε_le ((hM₀ θ hθ).trans (le_max_left _ _)) (abs_nonneg _) hδ.le
    have hδM : δ * M < ρ θm / 2 := by
      calc δ * M = (ρ θm / 2) * (M / (M + 1)) := by dsimp [δ]; field_simp
        _ < (ρ θm / 2) * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one M)) (by positivity)
        _ = ρ θm / 2 := mul_one _
    have hmin_θ : ρ θm ≤ ρ θ := hθm_min hθ
    dsimp [ρE]; linarith [neg_abs_le (ε * η θ), hmin_θ]
  have hρE_cont : Continuous (fun p : ℝ × ℝ ↦ ρE p.1 p.2) :=
    (hρ_cd.continuous.comp continuous_snd).add
      (continuous_fst.mul (hη_cd.continuous.comp continuous_snd))
  have hdρE_cont : Continuous (fun p : ℝ × ℝ ↦ dρE p.1 p.2) :=
    (hρ_cd.continuous_deriv_one.comp continuous_snd).add
      (continuous_fst.mul (hη_cd.continuous_deriv_one.comp continuous_snd))
  have hAE_cont : ContinuousOn (fun p : ℝ × ℝ ↦ AE p.1 p.2) S :=
    (hdρE_cont.continuousOn.div (continuousOn_const.mul hρE_cont.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hρE_pos p hp).ne').sub
      (((hFρ_cont.comp continuous_snd).add
        (continuous_fst.mul (hFη_cont.comp continuous_snd))).continuousOn.div_const D)
  have hL_cont : ContinuousOn (fun p : ℝ × ℝ ↦ L p.1 p.2) S :=
    ((hρE_cont.continuousOn.mul (hAE_cont.pow 2)).add
      ((hρE_cont.continuousOn.inv₀ fun p hp ↦ (hρE_pos p hp).ne').mul continuousOn_const)).add
      (continuousOn_const.mul (hρE_cont.continuousOn.sub continuousOn_const))
  have hdAE_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dAE p.1 p.2) S :=
    (((hη_cd.continuous_deriv_one.comp continuous_snd).continuousOn.mul
        (continuousOn_const.mul hρE_cont.continuousOn)).sub
      (hdρE_cont.continuousOn.mul
        (continuousOn_const.mul (hη_cd.continuous.comp continuous_snd).continuousOn))).div
      ((continuousOn_const.mul hρE_cont.continuousOn).pow 2)
      (fun p hp ↦ pow_ne_zero 2 (mul_ne_zero two_ne_zero (hρE_pos p hp).ne')) |>.sub
      ((hFη_cont.comp continuous_snd).continuousOn.div_const D)
  have hdL_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dL p.1 p.2) S :=
    ((((hη_cd.continuous.comp continuous_snd).continuousOn.mul (hAE_cont.pow 2)).add
      (((continuousOn_const.mul hρE_cont.continuousOn).mul hAE_cont).mul hdAE_cont)).sub
      (((hη_cd.continuous.comp continuous_snd).continuousOn.mul
        (ContinuousOn.zpow₀ hρE_cont.continuousOn (-2) fun p hp ↦ Or.inl (hρE_pos p hp).ne')).mul
        continuousOn_const)).add
      (continuousOn_const.mul (hη_cd.continuous.comp continuous_snd).continuousOn)
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall 0 δ).prod isCompact_Icc).exists_bound_of_continuousOn hdL_cont
  have hL0_int : IntervalIntegrable (L 0) volume 0 (2 * π) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mpr
      ((hL_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨Metric.mem_closedBall_self hδ.le, hθ⟩).integrableOn_compact isCompact_Icc)
  have hL_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (L ε) (volume.restrict (uIoc 0 (2 * π))) := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with ε hε
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact ((hL_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
      ⟨Metric.ball_subset_closedBall hε, hθ⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hdL0_meas : AEStronglyMeasurable (dL 0) (volume.restrict (uIoc 0 (2 * π))) := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact ((hdL_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
      ⟨Metric.mem_closedBall_self hδ.le, hθ⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hbound : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * π) → ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖dL ε θ‖ ≤ B := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact ae_of_all _ fun θ hθ ε hε ↦
      hB (ε, θ) ⟨Metric.ball_subset_closedBall hε, Ioc_subset_Icc_self hθ⟩
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * π) →
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun e ↦ L e θ) (dL ε θ) ε := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    refine ae_of_all _ fun θ hθ ε hε ↦ ?_
    have hpos_eθ : 0 < ρE ε θ :=
      hρE_pos (ε, θ) ⟨Metric.ball_subset_closedBall hε, Ioc_subset_Icc_self hθ⟩
    have hρE_d : HasDerivAt (fun e ↦ ρE e θ) (η θ) ε := by
      simpa [ρE] using ((hasDerivAt_id ε).mul_const (η θ)).const_add (ρ θ)
    have hdρE_d : HasDerivAt (fun e ↦ dρE e θ) (deriv η θ) ε := by
      simpa [dρE] using ((hasDerivAt_id ε).mul_const (deriv η θ)).const_add (deriv ρ θ)
    have hAE_d : HasDerivAt (fun e ↦ AE e θ) (dAE ε θ) ε := by
      have hnum_d := hdρE_d.div (hρE_d.const_mul 2) (mul_ne_zero two_ne_zero hpos_eθ.ne')
      have hdrift_d : HasDerivAt (fun e ↦ (effectiveDrift c π ρ θ + e * Fη θ) / D)
          (Fη θ / D) ε :=
        (((hasDerivAt_id ε).mul_const (Fη θ)).const_add (effectiveDrift c π ρ θ)).div_const D
          |>.congr_deriv (by ring)
      exact (hnum_d.sub hdrift_d).congr_deriv (by dsimp [dAE])
    have hinv_d : HasDerivAt (fun e ↦ (ρE e θ)⁻¹) (-(η θ) * (ρE ε θ) ^ (-2 : ℤ)) ε := by
      refine (hρE_d.inv hpos_eθ.ne').congr_deriv ?_
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; ring
    exact (((hρE_d.mul (hAE_d.pow 2)).add (hinv_d.mul_const (ω ^ 2 / (4 * π ^ 2 * D ^ 2)))).add
      ((hρE_d.sub_const 1).const_mul k)).congr_deriv (by dsimp [dL]; ring)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ) hL_meas hL0_int hdL0_meas hbound (ci continuous_const) hdiff).2
  have hdL0_eq : dL 0 = firstVarIntegrand c D ω k ρ η := by
    ext θ
    have hρ0 : ρE 0 θ = ρ θ := by simp [ρE]
    have hdρ0 : dρE 0 θ = deriv ρ θ := by simp [dρE]
    have hAE0 : AE 0 θ = actionResidual c D π ρ θ := by simp [AE, hρ0, hdρ0, actionResidual_apply]
    have hdAE0 : dAE 0 θ = deriv η θ / (2 * ρ θ) - 2 * deriv ρ θ * η θ / (2 * ρ θ) ^ 2 -
        (2 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * η θ₁ := by
      dsimp [dAE]; rw [hρ0, hdρ0, hFη_eq θ]; field_simp [(hρ_pos θ).ne', hD.ne']
    dsimp [dL]; rw [hρ0, hAE0, hdAE0, firstVarIntegrand_apply]; ring
  rw [hdL0_eq] at hmain
  exact (hmain.const_mul (D / 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall hLag_eq)

/-- Integration by parts and Fubini swap (`:580 → :586`) turning the integral of
`firstVarIntegrand` into `∫ (eulerLagrangeResidual c D π ω k ρ θ) * η θ dθ`. -/
theorem integral_firstVarIntegrand_eq_eulerLagrange (c D ω k : ℝ) (hD : 0 < D) {ρ η : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hη_per : Function.Periodic η (2 * π)) (hη_cd : ContDiff ℝ 1 η) :
    ∫ θ in (0 : ℝ)..(2 * π), firstVarIntegrand c D ω k ρ η θ =
      ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ := by
  obtain ⟨hper, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  have hA_cd : ContDiff ℝ 1 (actionResidual c D π ρ) := contDiff_actionResidual c D π hpos hρ_cd
  have hA_per : Function.Periodic (actionResidual c D π ρ) (2 * π) := fun θ ↦ by
    simp only [actionResidual_apply, periodic_deriv hper θ, hper θ,
      effectiveDrift_periodic c π ρ θ]
  let A : ℝ → ℝ := actionResidual c D π ρ
  let t1 : ℝ → ℝ := fun θ ↦
    ((A θ) ^ 2 + k - (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2))) * η θ
  let t2 : ℝ → ℝ := fun θ ↦ A θ * deriv η θ
  let t3 : ℝ → ℝ := fun θ ↦ -((deriv ρ θ / ρ θ) * A θ) * η θ
  let t4 : ℝ → ℝ := fun θ ↦
    -(4 * c / D) * (ρ θ * A θ * ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin (θ₁ - θ) * η θ₁)
  have hsplit_pt : firstVarIntegrand c D ω k ρ η = fun θ ↦ t1 θ + t2 θ + t3 θ + t4 θ := by
    ext θ; dsimp [firstVarIntegrand, t1, t2, t3, t4, A]; field_simp [(hpos θ).ne']; ring
  have ht1_cont : Continuous t1 :=
    (((hA_cd.continuous.pow 2).add continuous_const).sub
      ((Continuous.zpow₀ hρ_cd.continuous (-2) fun θ ↦ Or.inl (hpos θ).ne').mul
        continuous_const)).mul hη_cd.continuous
  have ht2_cont : Continuous t2 := hA_cd.continuous.mul hη_cd.continuous_deriv_one
  have ht3_cont : Continuous t3 :=
    (((hρ_cd.of_le (by decide)).continuous_deriv_one.div hρ_cd.continuous
      fun θ ↦ (hpos θ).ne').mul hA_cd.continuous).neg.mul hη_cd.continuous
  have ht4_cont : Continuous t4 :=
    continuous_const.mul ((hρ_cd.continuous.mul hA_cd.continuous).mul
      (continuous_sin_conv_left hη_cd.continuous))
  have ht2'_cont : Continuous (fun θ ↦ (-deriv A θ) * η θ) :=
    hA_cd.continuous_deriv_one.neg.mul hη_cd.continuous
  have hibp : ∫ θ in (0 : ℝ)..(2 * π), t2 θ = ∫ θ in (0 : ℝ)..(2 * π), (-deriv A θ) * η θ := by
    have hprod := intervalIntegral.integral_deriv_mul_eq_sub (u := A) (v := η)
      (u' := deriv A) (v' := deriv η) (fun θ _ ↦ (hA_cd.differentiable_one θ).hasDerivAt)
      (fun θ _ ↦ (hη_cd.differentiable_one θ).hasDerivAt) (ci hA_cd.continuous_deriv_one)
      (ci hη_cd.continuous_deriv_one)
    have hbdry : A (2 * π) * η (2 * π) - A 0 * η 0 = 0 := by
      have h1 := hA_per 0; have h2 := hη_per 0; rw [zero_add] at h1 h2
      dsimp [A]; rw [h1, h2, sub_self]
    have hsplit_p : ∫ θ in (0 : ℝ)..(2 * π), deriv A θ * η θ + t2 θ =
        (∫ θ in (0 : ℝ)..(2 * π), deriv A θ * η θ) + ∫ θ in (0 : ℝ)..(2 * π), t2 θ :=
      intervalIntegral.integral_add (ci (hA_cd.continuous_deriv_one.mul hη_cd.continuous))
        (ci ht2_cont)
    have hneg : ∫ θ in (0 : ℝ)..(2 * π), t2 θ = - ∫ θ in (0 : ℝ)..(2 * π), deriv A θ * η θ := by
      change ∫ x in (0 : ℝ)..(2 * π), deriv A x * η x + t2 x =
        A (2 * π) * η (2 * π) - A 0 * η 0 at hprod
      linarith
    rw [hneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hfubini : ∫ θ in (0 : ℝ)..(2 * π), t4 θ =
      ∫ θ in (0 : ℝ)..(2 * π),
        (-(4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), ρ θ₁ * A θ₁ * Real.sin (θ - θ₁)) * η θ := by
    let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
    let K : ℝ → ℝ → ℝ := fun θ θ₁ ↦ ρ θ * A θ * Real.sin (θ₁ - θ) * η θ₁
    have hK_cont : Continuous (Function.uncurry K) :=
      (((hρ_cd.continuous.comp continuous_fst).mul (hA_cd.continuous.comp continuous_fst)).mul
        (Real.continuous_sin.comp (continuous_snd.sub continuous_fst))).mul
        (hη_cd.continuous.comp continuous_snd)
    have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
      have hmono := ((hK_cont.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))) (μ := volume.prod volume)).mono_set
        (Set.prod_mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 2 * π))
          (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 2 * π)))).integrable
      rwa [← Measure.prod_restrict] at hmono
    have hL_eq : ∫ θ in (0 : ℝ)..(2 * π), t4 θ = -(4 * c / D) * ∫ θ, ∫ θ₁, K θ θ₁ ∂μ ∂μ := by
      rw [show (fun θ ↦ t4 θ) = fun θ ↦ -(4 * c / D) * ∫ θ₁, K θ θ₁ ∂μ from funext fun θ ↦ by
        dsimp [t4, K]
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← MeasureTheory.integral_const_mul]
        congr 1; exact integral_congr_ae (ae_of_all _ fun θ₁ ↦ by ring),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hR_eq : ∫ θ in (0 : ℝ)..(2 * π),
        (-(4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), ρ θ₁ * A θ₁ * Real.sin (θ - θ₁)) * η θ =
        -(4 * c / D) * ∫ θ₁, ∫ θ, K θ θ₁ ∂μ ∂μ := by
      rw [show (fun θ ↦
          (-(4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), ρ θ₁ * A θ₁ * Real.sin (θ - θ₁)) * η θ) =
          fun θ ↦ -(4 * c / D) * ∫ θ₁, K θ₁ θ ∂μ from funext fun θ ↦ by
        dsimp [K]
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, mul_assoc,
          ← MeasureTheory.integral_mul_const],
        intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hL_eq, hR_eq, MeasureTheory.integral_integral_swap hK_int]
  have ht4'_cont : Continuous (fun θ ↦
      (-(4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π), ρ θ₁ * A θ₁ * Real.sin (θ - θ₁)) * η θ) :=
    (continuous_const.mul (continuous_sin_conv_right (hρ_cd.continuous.mul hA_cd.continuous))).mul
      hη_cd.continuous
  rw [hsplit_pt,
    intervalIntegral.integral_add (((ci ht1_cont).add (ci ht2_cont)).add (ci ht3_cont))
      (ci ht4_cont),
    intervalIntegral.integral_add ((ci ht1_cont).add (ci ht2_cont)) (ci ht3_cont),
    intervalIntegral.integral_add (ci ht1_cont) (ci ht2_cont), hibp, hfubini,
    ← intervalIntegral.integral_add (ci ht1_cont) (ci ht2'_cont),
    ← intervalIntegral.integral_add ((ci ht1_cont).add (ci ht2'_cont)) (ci ht3_cont),
    ← intervalIntegral.integral_add (((ci ht1_cont).add (ci ht2'_cont)).add (ci ht3_cont))
      (ci ht4'_cont)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [eulerLagrangeResidual_apply]; dsimp [t1, t3, A]; ring

/-- **First variation and Euler–Lagrange equation (`:578–586`)**: for `0 < D`, `C²`
`IsRingDensity` `ρ`, and `2π`-periodic `C²` variation `η` with `∫_0^{2π} η = 0`, the Gateaux
derivative of `lagrangian25` equals both the raw first variation (`:580`) and the
Euler–Lagrange residual pairing (`:586`), and is independent of the multiplier `k`. -/
theorem hasDerivAt_lagrangian25 (c D ω k : ℝ) (hD : 0 < D) {ρ η : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hη_per : Function.Periodic η (2 * π)) (hη_cd : ContDiff ℝ 2 η)
    (hη_int : ∫ θ in (0 : ℝ)..(2 * π), η θ = 0) :
    HasDerivAt (fun ε ↦ lagrangian25 c D π ω k (fun θ ↦ ρ θ + ε * η θ))
      ((D / 2) * ∫ θ in (0 : ℝ)..(2 * π), firstVarIntegrand c D ω k ρ η θ) 0 ∧
    HasDerivAt (fun ε ↦ lagrangian25 c D π ω k (fun θ ↦ ρ θ + ε * η θ))
      ((D / 2) * ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ) 0 ∧
    ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ =
      ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω 0 ρ θ * η θ := by
  obtain ⟨_, hpos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  have h1 := hasDerivAt_lagrangian25_firstVar c D ω k hD hpos
    (hρ_cd.of_le (by decide)) (hη_cd.of_le (by decide))
  have hibp := integral_firstVarIntegrand_eq_eulerLagrange c D ω k hD hρ_dens hρ_cd hη_per
    (hη_cd.of_le (by decide))
  have h2 : HasDerivAt (fun ε ↦ lagrangian25 c D π ω k (fun θ ↦ ρ θ + ε * η θ))
      ((D / 2) * ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ) 0 := by
    rwa [← hibp]
  have hk : ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ =
      ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω 0 ρ θ * η θ := by
    have hA_cd := contDiff_actionResidual c D π hpos hρ_cd
    have hEL0_cont : Continuous (eulerLagrangeResidual c D π ω 0 ρ) := by
      rw [show eulerLagrangeResidual c D π ω 0 ρ = fun θ ↦
          (actionResidual c D π ρ θ) ^ 2 + 0 - (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) -
            deriv (actionResidual c D π ρ) θ - (deriv ρ θ / ρ θ) * actionResidual c D π ρ θ -
            (4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π),
              ρ θ₁ * actionResidual c D π ρ θ₁ * Real.sin (θ - θ₁) from
          funext (eulerLagrangeResidual_apply c D π ω 0 ρ)]
      exact (((((hA_cd.continuous.pow 2).add continuous_const).sub
        ((Continuous.zpow₀ hρ_cd.continuous (-2) fun θ ↦ Or.inl (hpos θ).ne').mul
          continuous_const)).sub hA_cd.continuous_deriv_one).sub
        (((hρ_cd.of_le (by decide)).continuous_deriv_one.div hρ_cd.continuous
          fun θ ↦ (hpos θ).ne').mul hA_cd.continuous)).sub
        (continuous_const.mul (continuous_sin_conv_right (hρ_cd.continuous.mul hA_cd.continuous)))
    have hi1 : IntervalIntegrable (fun θ ↦ eulerLagrangeResidual c D π ω 0 ρ θ * η θ)
        volume 0 (2 * π) := ci (hEL0_cont.mul hη_cd.continuous)
    have hi2 : IntervalIntegrable (fun θ ↦ k * η θ) volume 0 (2 * π) :=
      ci (continuous_const.mul hη_cd.continuous)
    rw [show (fun θ ↦ eulerLagrangeResidual c D π ω k ρ θ * η θ) =
        fun θ ↦ eulerLagrangeResidual c D π ω 0 ρ θ * η θ + k * η θ from
        funext fun θ ↦ by simp only [eulerLagrangeResidual_apply]; ring,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      hη_int, mul_zero, add_zero]
  exact ⟨h1, h2, hk⟩

/-- The uniform density `(2π)⁻¹` solves the Euler–Lagrange equation with Lagrange multiplier
`k = ω² / D²` (`:590`). -/
theorem eulerLagrangeResidual_uniform (c D ω θ : ℝ) (hD : 0 < D) :
    eulerLagrangeResidual c D π ω (ω ^ 2 / D ^ 2) (fun _ : ℝ ↦ (2 * π)⁻¹) θ = 0 := by
  have hA0 : actionResidual c D π (fun _ : ℝ ↦ (2 * π)⁻¹) = fun _ ↦ (0 : ℝ) := by
    ext t; simp [actionResidual_apply, deriv_const]
  rw [eulerLagrangeResidual_apply, hA0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, deriv_const,
    mul_zero, zero_mul, sub_zero, intervalIntegral.integral_zero]
  rw [show ((2 * π)⁻¹ : ℝ) ^ (-2 : ℤ) = 4 * π ^ 2 by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow, inv_inv]; ring]
  field_simp [hD.ne', Real.pi_ne_zero]; ring

/-- Reduction of `eulerLagrangeResidual` on any zero-current positive density. -/
theorem eulerLagrangeResidual_eq_sub_of_current_eq_zero (c D φ ω k : ℝ) (hD : D ≠ 0)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ θ, 0 < ρ θ) (hJ : ∀ θ, ringFPCurrent c D φ ρ θ = 0) (θ : ℝ) :
    eulerLagrangeResidual c D φ ω k ρ θ = k - (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) := by
  have hA0 : actionResidual c D φ ρ = fun _ ↦ (0 : ℝ) := by
    ext t
    have hJt := hJ t; rw [ringFPCurrent_apply] at hJt
    rw [actionResidual_apply]; field_simp [hD, (hρ_pos t).ne']; linarith
  rw [eulerLagrangeResidual_apply, hA0]; simp

/-- Obstruction for non-constant zero-current profiles (`:592`): if `0 < D`, `ρ > 0` is
non-constant (`∃ θ₁ θ₂, ρ θ₁ ≠ ρ θ₂`) with `∀ θ, ringFPCurrent c D π ρ θ = 0`, then
`∀ θ, eulerLagrangeResidual c D π ω k ρ θ = 0` forces `ω = 0` and `k = 0`. -/
theorem eulerLagrangeResidual_gibbs_ne_zero (c D ω k : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hnonconst : ∃ θ₁ θ₂, ρ θ₁ ≠ ρ θ₂)
    (hJ : ∀ θ, ringFPCurrent c D π ρ θ = 0)
    (hEL : ∀ θ, eulerLagrangeResidual c D π ω k ρ θ = 0) :
    ω = 0 ∧ k = 0 := by
  obtain ⟨θ₁, θ₂, hne⟩ := hnonconst
  have he1 := hEL θ₁; have he2 := hEL θ₂
  rw [eulerLagrangeResidual_eq_sub_of_current_eq_zero c D π ω k hD.ne' hρ_pos hJ] at he1 he2
  have hdiff : ((ρ θ₁) ^ (-2 : ℤ) - (ρ θ₂) ^ (-2 : ℤ)) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) = 0 := by
    linarith
  have hpow_ne : (ρ θ₁) ^ (-2 : ℤ) - (ρ θ₂) ^ (-2 : ℤ) ≠ 0 := by
    intro h0
    have heq_inv : (ρ θ₁) ^ (-2 : ℤ) = (ρ θ₂) ^ (-2 : ℤ) := sub_eq_zero.mp h0
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      inv_inj] at heq_inv
    exact hne ((sq_eq_sq₀ (hρ_pos θ₁).le (hρ_pos θ₂).le).mp heq_inv)
  have hω : ω = 0 := sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp ((mul_eq_zero.mp hdiff).resolve_left hpow_ne)).resolve_right
      (by positivity))
  refine ⟨hω, ?_⟩
  rw [hω] at he1; norm_num at he1; exact he1

/-- Characterization on any non-uniform self-consistent `gibbsDensity` (`α₁ ≠ 0 ∨ α₂ ≠ 0`,
`c ≠ 0`): `gibbsDensity` solves the Euler–Lagrange equation if and only if `ω = 0 ∧ k = 0`. -/
theorem gibbsDensity_eulerLagrange_eq_zero_iff (c D α₁ α₂ ω k : ℝ) (hc : c ≠ 0) (hD : 0 < D)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂)
    (hne : α₁ ≠ 0 ∨ α₂ ≠ 0) :
    (∀ θ, eulerLagrangeResidual c D π ω k (gibbsDensity c D π α₁ α₂) θ = 0) ↔ ω = 0 ∧ k = 0 := by
  let ρ := gibbsDensity c D π α₁ α₂
  have hJ : ∀ θ, ringFPCurrent c D π ρ θ = 0 :=
    (gibbsDensity_solves_fokkerPlanck c D π α₁ α₂ hD h1 h2).1
  have hnonconst : ∃ θ₁ θ₂, ρ θ₁ ≠ ρ θ₂ := by
    rcases hne with hα₁ | hα₂
    · refine ⟨0, π, fun heq ↦ hα₁ ?_⟩
      simp only [ρ, gibbsDensity_apply] at heq
      have hexp := Real.exp_eq_exp.mp (div_left_inj₀ (gibbsZ_pos c D π α₁ α₂).ne' |>.mp heq)
      simp only [zero_sub, Real.cos_neg, Real.cos_pi, Real.cos_zero, Real.sin_neg, Real.sin_pi,
        Real.sin_zero, sub_self] at hexp
      have h8 : (8 * c / D) * α₁ = 0 := by linear_combination hexp
      exact (mul_eq_zero.mp h8).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hc) hD.ne')
    · refine ⟨π / 2, -(π / 2), fun heq ↦ hα₂ ?_⟩
      simp only [ρ, gibbsDensity_apply] at heq
      have hexp := Real.exp_eq_exp.mp (div_left_inj₀ (gibbsZ_pos c D π α₁ α₂).ne' |>.mp heq)
      simp only [show π / 2 - π = -(π / 2) by ring, show -(π / 2) - π = -(3 * π / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] at hexp
      rw [show Real.cos (3 * π / 2) = 0 by
          rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero],
        show Real.sin (3 * π / 2) = -1 by
          rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]] at hexp
      have h8 : (8 * c / D) * α₂ = 0 := by linear_combination hexp
      exact (mul_eq_zero.mp h8).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hc) hD.ne')
  refine ⟨fun hEL ↦ eulerLagrangeResidual_gibbs_ne_zero c D ω k hD (gibbsDensity_pos c D π α₁ α₂)
    hnonconst hJ hEL, ?_⟩
  rintro ⟨rfl, rfl⟩ θ
  rw [eulerLagrangeResidual_eq_sub_of_current_eq_zero c D π 0 0 hD.ne'
    (gibbsDensity_pos c D π α₁ α₂) hJ θ]
  simp

/-! ### Lagrange-Multiplier Derivative, Normalization Erratum, and Repaired Lagrangian -/

/-- Derivative of `lagrangian25` with respect to the Lagrange multiplier `k`: placing
`k * (ρ θ - 1)` inside the integral over `[0, 2π]` yields `(D / 2) * (∫_0^{2π} ρ - 2π)` rather
than `(D / 2) * (∫_0^{2π} ρ - 1)`. -/
theorem hasDerivAt_lagrangian25_k (c D φ ω k : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) :
    HasDerivAt (fun k' ↦ lagrangian25 c D φ ω k' ρ)
      ((D / 2) * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 2 * π)) k := by
  let base : ℝ → ℝ := fun θ ↦
    ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
      (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2))
  have hbase_cont : Continuous base := by
    have hA : Continuous (actionResidual c D φ ρ) := continuous_actionResidual c D φ hρ_pos hρ_cd
    have hbase_eq : base = fun θ ↦
        ρ θ * (actionResidual c D φ ρ θ) ^ 2 + (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) :=
      funext fun θ ↦ by dsimp [base]; rw [actionResidual_apply]
    rw [hbase_eq]
    exact (hρ_cd.continuous.mul (hA.pow 2)).add
      ((hρ_cd.continuous.inv₀ fun θ ↦ (hρ_pos θ).ne').mul continuous_const)
  have heq : ∀ k' : ℝ, lagrangian25 c D φ ω k' ρ =
      (D / 2) * (∫ θ in (0 : ℝ)..(2 * π), base θ) +
        k' * ((D / 2) * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 2 * π)) := fun k' ↦ by
    rw [lagrangian25_apply]
    have hsplit : ∫ θ in (0 : ℝ)..(2 * π), (base θ + k' * (ρ θ - 1)) =
        (∫ θ in (0 : ℝ)..(2 * π), base θ) +
          k' * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 2 * π) := by
      have hk_cont : Continuous fun θ : ℝ ↦ k' * (ρ θ - 1) :=
        continuous_const.mul (hρ_cd.continuous.sub continuous_const)
      rw [intervalIntegral.integral_add (ci hbase_cont) (ci hk_cont),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (ci hρ_cd.continuous) (ci continuous_const),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    change (D / 2) * ∫ θ in (0 : ℝ)..(2 * π), (base θ + k' * (ρ θ - 1)) = _
    rw [hsplit]; ring
  have hd : HasDerivAt
      (fun k' : ℝ ↦ (D / 2) * (∫ θ in (0 : ℝ)..(2 * π), base θ) +
        k' * ((D / 2) * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 2 * π)))
      ((D / 2) * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 2 * π)) k := by
    simpa using (((hasDerivAt_id k).mul_const
      ((D / 2) * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 2 * π))).const_add
        ((D / 2) * (∫ θ in (0 : ℝ)..(2 * π), base θ)))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)

/-- Source erratum (Eq. (57), `:574–576`): differentiating the literal Lagrangian `lagrangian25`
with respect to the multiplier `k` does not vanish on normalized ring densities, since
`∂ℒ/∂k = (D / 2) * (1 - 2π) ≠ 0` whenever `D > 0`. -/
theorem erratum_lagrangian25_k_constraint :
    ¬ (∀ (c D φ ω k : ℝ) (ρ : ℝ → ℝ), 0 < c → 0 < D → IsRingDensity ρ → ContDiff ℝ ⊤ ρ →
      deriv (fun k' ↦ lagrangian25 c D φ ω k' ρ) k = 0) := by
  intro h
  have h0 := h 1 2 π 0 0 (fun _ ↦ (2 * π)⁻¹) zero_lt_one zero_lt_two
    isRingDensity_uniform contDiff_const
  have hd := (hasDerivAt_lagrangian25_k 1 2 π 0 0 (ρ := fun _ ↦ (2 * π)⁻¹)
    (fun _ ↦ inv_pos.mpr Real.two_pi_pos) contDiff_const).deriv
  have hint : ∫ _ in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ : ℝ) = 1 :=
    ((isRingDensity_iff _).mp isRingDensity_uniform).2.2
  rw [hd, hint] at h0
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  linarith

/-- Repaired contraction Lagrangian with normalized Lagrange-multiplier integrand
`k * (ρ θ - (2π)⁻¹)`, whose `k`-derivative enforces `∫_0^{2π} ρ = 1`. -/
@[nolint defsWithUnderscore]
def lagrangian25Repaired (c D φ ω k : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  (D / 2) * ∫ θ in (0 : ℝ)..(2 * π),
    ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
      (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρ θ - (2 * π)⁻¹)

/-- Pointwise unfolding of `lagrangian25Repaired`. -/
@[simp] theorem lagrangian25Repaired_apply (c D φ ω k : ℝ) (ρ : ℝ → ℝ) :
    lagrangian25Repaired c D φ ω k ρ =
      (D / 2) * ∫ θ in (0 : ℝ)..(2 * π),
        ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
          (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρ θ - (2 * π)⁻¹) := by rfl

/-- `lagrangian25Repaired` differs from `lagrangian25` by the `ρ`-independent constant
`(D / 2) * k * (2 * π - 1)`. -/
theorem lagrangian25Repaired_eq_add (c D φ ω k : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) :
    lagrangian25Repaired c D φ ω k ρ =
      lagrangian25 c D φ ω k ρ + (D / 2) * k * (2 * π - 1) := by
  let L0 : ℝ → ℝ := fun θ ↦
    ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
      (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρ θ - 1)
  have hL0_cont : Continuous L0 := by
    have hA : Continuous (actionResidual c D φ ρ) := continuous_actionResidual c D φ hρ_pos hρ_cd
    have hL0_eq : L0 = fun θ ↦
        ρ θ * (actionResidual c D φ ρ θ) ^ 2 + (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) +
          k * (ρ θ - 1) :=
      funext fun θ ↦ by dsimp [L0]; rw [actionResidual_apply]
    rw [hL0_eq]
    exact ((hρ_cd.continuous.mul (hA.pow 2)).add
      ((hρ_cd.continuous.inv₀ fun θ ↦ (hρ_pos θ).ne').mul continuous_const)).add
      (continuous_const.mul (hρ_cd.continuous.sub continuous_const))
  have hpt : (fun θ ↦ ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
      (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρ θ - (2 * π)⁻¹)) =
      fun θ ↦ L0 θ + k * (1 - (2 * π)⁻¹) :=
    funext fun θ ↦ by dsimp [L0]; ring
  rw [lagrangian25Repaired_apply, lagrangian25_apply, hpt,
    intervalIntegral.integral_add (ci hL0_cont) (ci continuous_const),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hconst : (2 * π) * (k * (1 - (2 * π)⁻¹)) = k * (2 * π - 1) := by
    field_simp [Real.two_pi_pos.ne']
  rw [hconst]; dsimp [L0]; ring

/-- Derivative of `lagrangian25Repaired` with respect to the multiplier `k` equals
`(D / 2) * (∫_0^{2π} ρ - 1)`. -/
theorem hasDerivAt_lagrangian25Repaired_k (c D φ ω k : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) :
    HasDerivAt (fun k' ↦ lagrangian25Repaired c D φ ω k' ρ)
      ((D / 2) * ((∫ θ in (0 : ℝ)..(2 * π), ρ θ) - 1)) k := by
  have heq : ∀ k' : ℝ, lagrangian25Repaired c D φ ω k' ρ =
      lagrangian25 c D φ ω k' ρ + k' * ((D / 2) * (2 * π - 1)) := fun k' ↦ by
    rw [lagrangian25Repaired_eq_add c D φ ω k' hρ_pos hρ_cd]; ring
  have hd := (hasDerivAt_lagrangian25_k c D φ ω k hρ_pos hρ_cd).add
    (((hasDerivAt_id k).mul_const ((D / 2) * (2 * π - 1))).congr_deriv (one_mul _))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv (by ring)

/-- For `0 < D`, stationarity of `lagrangian25Repaired` with respect to `k` holds if and only if
`ρ` has unit integral over `[0, 2π]`. -/
theorem deriv_lagrangian25Repaired_k_eq_zero_iff (c D φ ω k : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hρ_cd : ContDiff ℝ 1 ρ) :
    deriv (fun k' ↦ lagrangian25Repaired c D φ ω k' ρ) k = 0 ↔
      ∫ θ in (0 : ℝ)..(2 * π), ρ θ = 1 := by
  rw [(hasDerivAt_lagrangian25Repaired_k c D φ ω k hρ_pos hρ_cd).deriv, mul_eq_zero,
    sub_eq_zero]
  exact or_iff_right (div_ne_zero hD.ne' two_ne_zero)

/-- First variation and Euler–Lagrange equation for `lagrangian25Repaired`: the `ρ`-Gateaux
derivative coincides identically with `hasDerivAt_lagrangian25`. -/
theorem hasDerivAt_lagrangian25Repaired (c D ω k : ℝ) (hD : 0 < D) {ρ η : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hη_per : Function.Periodic η (2 * π)) (hη_cd : ContDiff ℝ 2 η)
    (hη_int : ∫ θ in (0 : ℝ)..(2 * π), η θ = 0) :
    HasDerivAt (fun ε ↦ lagrangian25Repaired c D π ω k (fun θ ↦ ρ θ + ε * η θ))
      ((D / 2) * ∫ θ in (0 : ℝ)..(2 * π), firstVarIntegrand c D ω k ρ η θ) 0 ∧
    HasDerivAt (fun ε ↦ lagrangian25Repaired c D π ω k (fun θ ↦ ρ θ + ε * η θ))
      ((D / 2) * ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ) 0 ∧
    ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω k ρ θ * η θ =
      ∫ θ in (0 : ℝ)..(2 * π), eulerLagrangeResidual c D π ω 0 ρ θ * η θ := by
  obtain ⟨hρ_per, hρ_pos, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  obtain ⟨h1, h2, hk⟩ := hasDerivAt_lagrangian25 c D ω k hD hρ_dens hρ_cd hη_per hη_cd hη_int
  obtain ⟨θm, _, hθm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ hρ_cd.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cd.continuous.continuousOn
  let M : ℝ := max M₀ 0
  let δ : ℝ := ρ θm / (2 * (M + 1))
  have hm : 0 < ρ θm := hρ_pos θm
  have hδ : 0 < δ := by positivity
  have hev : (fun ε ↦ lagrangian25Repaired c D π ω k (fun θ ↦ ρ θ + ε * η θ)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ lagrangian25 c D π ω k (fun θ ↦ ρ θ + ε * η θ) + (D / 2) * k * (2 * π - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
    have hpos : ∀ θ : ℝ, 0 < ρ θ + ε * η θ := fun θ ↦ by
      obtain ⟨m, hmI⟩ := exists_add_zsmul_mem_Ico_two_pi θ
      have hθ'_Icc : θ + (m : ℝ) * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
        simpa [zsmul_eq_mul] using Ico_subset_Icc_self hmI
      have hρ_eq : ρ (θ + (m : ℝ) * (2 * π)) = ρ θ := hρ_per.int_mul m θ
      have hη_eq : η (θ + (m : ℝ) * (2 * π)) = η θ := hη_per.int_mul m θ
      have hmin : ρ θm ≤ ρ θ := by rw [← hρ_eq]; exact hθm_min hθ'_Icc
      have hη_bd : |η θ| ≤ M := by
        rw [← hη_eq]; exact (hM₀ _ hθ'_Icc).trans (le_max_left _ _)
      have hε_lt : |ε| < δ := by simpa [Real.dist_eq] using hε
      have hprod : |ε * η θ| ≤ δ * M := by
        rw [abs_mul]; exact mul_le_mul hε_lt.le hη_bd (abs_nonneg _) hδ.le
      have hδM : δ * M < ρ θm / 2 := by
        calc δ * M = (ρ θm / 2) * (M / (M + 1)) := by dsimp [δ]; field_simp
          _ < (ρ θm / 2) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one M)) (by positivity)
          _ = ρ θm / 2 := mul_one _
      linarith [neg_abs_le (ε * η θ)]
    have hcd : ContDiff ℝ 1 (fun θ ↦ ρ θ + ε * η θ) :=
      (hρ_cd.of_le (by decide)).add (contDiff_const.mul (hη_cd.of_le (by decide)))
    exact lagrangian25Repaired_eq_add c D π ω k hpos hcd
  exact ⟨(h1.add_const _).congr_of_eventuallyEq hev,
    (h2.add_const _).congr_of_eventuallyEq hev, hk⟩

end Papers.arxiv_2406_15561
