module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.PeriodicAsymptotics

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Resonance Curves and Monodromy Eigenvalue Perturbation Bounds

Approximated monodromy eigenvalues (`\eqref{def:GammaAV}`, `\eqref{def:muCP0}`), distance
`\mathbf{L}` to integer multiples of `\pi` (`\ref{rem:mathbfL}`), complex quadratic discriminant
perturbation bounds (`\ref{lem:mathbfL}`), low-order parametric resonance curves
`\widehat{\Gamma}^{(k)}(\delta)` and `\Gamma^{(k)}(L)` (`\ref{lem:Gamkpm}`), and compiling
counterexamples for formula discrepancies in Section 3.2 of `arXiv:2405.14593v1` (compiled
`Averaged.tex`, Sections 3.2 and 5.2).

## Main declarations

* `hatGammaCP0`, `GammaCP0`, `hatT0`, `T0True`, `T0Paper`, `muCP0True`, `muCP0Paper`:
  first-order energy-corrected action, approximated period (both true `(4L^7)/(3\rho_0)` scaling
  and literal printed `(3\rho_0)/(4L^7)` scaling), and approximated monodromy eigenvalues, with
  `muCP0True_eq_hat`, `hatT0_sub_hatPeriodOfEnergy_le`, and
  `exp_hatT0_sub_exp_hatPeriodOfEnergy_le`.
* `distPiNat`, `csqrtDisc`, `deltaMu`, `eigBranch`, `eigPlus`, `eigMinus`, `rem_mathbfL`,
  `charpoly_isRoot_eigBranch`, `lem_mathbfL`, `deltaMu_elliptic_of_distPiNat_ge`:
  distance `\mathbf{L}(x) = \inf_{k \in \mathbb{N}} |x - k\pi|`, Jordan trigonometric bounds,
  `SL(2, \mathbb{R})` characteristic roots, and eigenvalue perturbation bounds across hyperbolic,
  near-parabolic, and elliptic regimes.
* `resPhase`, `HResonance`, `hatGammaRes`, `GammaRes`, `hatGamma0_1_resPhase`,
  `hatGamma0_2_resPhase`, `hatGammaRes_sub_hatGamma0_le`, `muCP0True_eq_pm_one_iff`,
  `lem_Gamkpm`, `erratum_muCP0Paper_no_minus_one_galileo`:
  parametric resonance curves `\widehat{\Gamma}^{(k)}(\delta)` (`k = 1, 2`), quadratic
  closeness to `\widehat{\Gamma}_0^{(k)}`, exact `\mu_{\CP}^{(0)} = \pm 1` locus on `(0, L/2)`,
  and Galileo refutation of the literal `T0Paper` prefactor.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`):
  - Remark L925–930, `\eqref{defhata1c1d1}` (L980–994), `\eqref{def:GammaAV}` and
    `\eqref{def:muCP0}` (L1111–1120), `\eqref{def:Gamma0k}` and Lemma `\ref{lem:Gamkpm}`
    (L1195–1234).
  - Remark `\ref{rem:mathbfL}` (L3325–3332), Lemma `\ref{lem:mathbfL}` (L3506–3553), period
    closeness `\eqref{defT0hat_proof}` (L3557–3564), and Section `\ref{subsec:lastlema}`
    (L3566–3586).

## Formalization notes

- In `\eqref{def:muCP0}` (L1118), the dimensional prefactor of `\mathcal{T}^{(0)}` is printed
  inverted as `3\rho_0 / (4L^7)` (`T0Paper`) instead of `4L^7 / (3\rho_0)` (`T0True`, matching
  `\eqref{formula_period_theorem}` and `\eqref{defT0hat_proof}`).
- In `\eqref{def:Gamma0k}` (L1196), `2\pi / \hat{a}_0` omits absolute values and factor `1/4`
  before `|1 - 16\hat{\Gamma}_0^{(k)} - 20(\hat{\Gamma}_0^{(k)})^2|`; L1198 is exact.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Topology

/-! ### Section 1: Approximated Monodromy Eigenvalues
    (`\eqref{def:GammaAV}`, `\eqref{def:muCP0}`) -/

/-- Dimensionless first-order energy-corrected action
`\hat{\Gamma}_{\mathrm{CP}}^{(0)}(s; d) = s + d \hat{c}_0(s; d)`. -/
noncomputable def hatGammaCP0 (s d : ℝ) : ℝ := s + d * hatC0 s d

/-- Dimensional first-order energy-corrected action
`\Gamma_{\mathrm{CP}}^{(0)}(\Gamma; L) = L \hat{\Gamma}_{\mathrm{CP}}^{(0)}(\Gamma / L; \delta(L))`.
-/
noncomputable def GammaCP0 (Γ L : ℝ) : ℝ := L * hatGammaCP0 (Γ / L) (delta L)

/-- Dimensionless zeroth-order period
`\widehat{\mathcal{T}}^{(0)}(s; d) = 2\pi / |\hat{a}_0(s; d)|`. -/
noncomputable def hatT0 (s d : ℝ) : ℝ := 2 * Real.pi / |hatA0 s d|

/-- Dimensional zeroth-order period
`(4L^7 / (3\rho_0)) \widehat{\mathcal{T}}^{(0)}(\Gamma/L; \delta)` with true time scaling. -/
noncomputable def T0True (Γ L : ℝ) : ℝ := (4 * L ^ 7 / (3 * rho0)) * hatT0 (Γ / L) (delta L)

/-- Literal dimensional period `(3\rho_0 / (4L^7)) \widehat{\mathcal{T}}^{(0)}(\Gamma/L; \delta)`
with the inverted prefactor printed in the source display equation. -/
noncomputable def T0Paper (Γ L : ℝ) : ℝ := (3 * rho0 / (4 * L ^ 7)) * hatT0 (Γ / L) (delta L)

/-- Approximated monodromy eigenvalue `\exp(T_0^{\mathrm{true}}(\Gamma; L) \lambda_{\mathrm{AV}})`
using the true period prefactor. -/
noncomputable def muCP0True (Γ L : ℝ) : ℂ := Complex.exp ((T0True Γ L : ℂ) * lambdaAV Γ L)

/-- Literal approximated monodromy eigenvalue
`\exp(T_0^{\mathrm{paper}}(\Gamma; L) \lambda_{\mathrm{AV}})` using `T0Paper`. -/
noncomputable def muCP0Paper (Γ L : ℝ) : ℂ := Complex.exp ((T0Paper Γ L : ℂ) * lambdaAV Γ L)

lemma hatGammaCP0_def (s d : ℝ) : hatGammaCP0 s d = s + d * hatC0 s d := by rfl
lemma GammaCP0_def (Γ L : ℝ) : GammaCP0 Γ L = L * hatGammaCP0 (Γ / L) (delta L) := by rfl
lemma hatT0_def (s d : ℝ) : hatT0 s d = 2 * Real.pi / |hatA0 s d| := by rfl
lemma T0True_def (Γ L : ℝ) :
    T0True Γ L = (4 * L ^ 7 / (3 * rho0)) * hatT0 (Γ / L) (delta L) := by rfl
lemma T0Paper_def (Γ L : ℝ) :
    T0Paper Γ L = (3 * rho0 / (4 * L ^ 7)) * hatT0 (Γ / L) (delta L) := by rfl
lemma muCP0True_def (Γ L : ℝ) :
    muCP0True Γ L = Complex.exp ((T0True Γ L : ℂ) * lambdaAV Γ L) := by rfl
lemma muCP0Paper_def (Γ L : ℝ) :
    muCP0Paper Γ L = Complex.exp ((T0Paper Γ L : ℂ) * lambdaAV Γ L) := by rfl

lemma GammaCP0_div_eq {Γ L : ℝ} (hL : L ≠ 0) :
    GammaCP0 Γ L / L = hatGammaCP0 (Γ / L) (delta L) := by
  rw [GammaCP0_def, mul_div_cancel_left₀ _ hL]

/-- Exact cancellation of dimensional prefactors in `T0True Γ L * lambdaAV Γ L` for `L ≠ 0`. -/
theorem T0True_mul_lambdaAV_eq {Γ L : ℝ} (hL : L ≠ 0) :
    (T0True Γ L : ℂ) * lambdaAV Γ L =
      (hatT0 (Γ / L) (delta L) : ℂ) * hatLambdaAV (Γ / L) (delta L) := by
  have hr : (rho0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho0_pos.ne'
  have hl : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [T0True_def, lambdaAV_def]; push_cast; field_simp [hr, hl]

/-- Dimensionless reduction of `muCP0True Γ L` to `hatT0` and `hatLambdaAV` for `L ≠ 0`. -/
theorem muCP0True_eq_hat {Γ L : ℝ} (hL : L ≠ 0) :
    muCP0True Γ L =
      Complex.exp ((hatT0 (Γ / L) (delta L) : ℂ) * hatLambdaAV (Γ / L) (delta L)) := by
  rw [muCP0True_def, T0True_mul_lambdaAV_eq hL]

/-- Dimensionless reduction of `muCP0True (GammaCP0 Γ0 L) L` for `L ≠ 0`. -/
theorem muCP0True_GammaCP0_eq_hat {Γ0 L : ℝ} (hL : L ≠ 0) :
    muCP0True (GammaCP0 Γ0 L) L =
      Complex.exp ((hatT0 (hatGammaCP0 (Γ0 / L) (delta L)) (delta L) : ℂ) *
        hatLambdaAV (hatGammaCP0 (Γ0 / L) (delta L)) (delta L)) := by
  rw [muCP0True_eq_hat hL, GammaCP0_div_eq hL]

lemma hatA0_hatGammaCP0_eq (s0 d : ℝ) :
    hatA0 (hatGammaCP0 s0 d) d = hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d := by
  have h := hatA0_sub_eq (hatGammaCP0 s0 d) s0 d; rw [hatGammaCP0_def] at h ⊢; linarith

lemma hatC0_nonneg_of_Icc {s0 d : ℝ} (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2)) (hd : 0 ≤ d) :
    0 ≤ hatC0 s0 d := by
  have ha := hatA0_neg hs0.1 hd
  rw [hatC0_eq_hatHCP1Star_div (by linarith [hs0.1]), hatHCP1Star_def, Real.cos_zero,
    show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
  have h1 : 0 ≤ 2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) := by
    have := U2_10_pos; positivity [hs0.1]
  have h2 : 0 ≤ (U2_20 / 2) * (1 - 2 * s0) * (3 + 2 * s0) := by
    rw [mul_assoc]; exact mul_nonneg (by positivity [U2_20_pos]) (by nlinarith [hs0.1, hs0.2])
  exact div_nonneg_of_nonpos (by linarith) (by linarith [hs0.1])

lemma hatT0_pos {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) : 0 < hatT0 s d := by
  rw [hatT0_def]; exact div_pos (by positivity) (abs_pos.mpr (hatA0_ne_zero hs hd))

private lemma hatT0_zero (s0 : ℝ) (hs0 : 0 ≤ s0) :
    hatT0 (hatGammaCP0 s0 0) 0 = 2 * Real.pi / (1 + 2 * s0) := by
  rw [hatGammaCP0_def, zero_mul, add_zero, hatT0_def, hatA0_def, zero_mul, zero_div, add_zero,
    mul_one, abs_neg, abs_of_pos (by linarith)]

/-- Quadratic closeness between `hatT0 (hatGammaCP0 s0 d) d` and the exact dimensionless period
`hatPeriodOfEnergy d (hatHCPCirc s0 0 d)` uniformly on `d ∈ [0, deltaMax]` and `s0 ∈ [0, 0.49]`. -/
theorem hatT0_sub_hatPeriodOfEnergy_le :
    ∃ M > 0, ∀ d ∈ Set.Icc 0 deltaMax, ∀ s0 ∈ Set.Icc (0 : ℝ) 0.49,
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
      |hatT0 (hatGammaCP0 s0 d) d - hatPeriodOfEnergy d (hatHCPCirc s0 0 d)| ≤ M * d ^ 2 := by
  obtain ⟨_, Mstar, _, hM_pos, hprop⟩ := prop_firstaproximation_periodic
  refine ⟨Mstar, hM_pos, fun d hd s0 hs0 hEhat ↦ ?_⟩
  rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
  · obtain ⟨_, _, hfo⟩ := hatPeriodOfEnergy_first_order
    have h0 := hfo 0 s0 ⟨le_rfl, deltaMax_pos.le⟩ ⟨hs0.1, by linarith [hs0.2]⟩ hEhat
    rw [mul_zero] at h0
    rw [hatT0_zero s0 hs0.1, show hatPeriodOfEnergy 0 (hatHCPCirc s0 0 0) =
      2 * Real.pi / (1 + 2 * s0) by linarith [abs_le.mp h0], sub_self, abs_zero]; positivity
  · let L := LOfDelta d; have hL_mem := LOfDelta_mem hd_pos hd.2
    have hL_pos := hL_mem.1; have hL_ne : L ≠ 0 := hL_pos.ne'
    have hdL : delta L = d := delta_LOfDelta hd_pos.le
    have hE_eq : calHCP L 0 (L * s0) 0 0 = (rho0 / (16 * L ^ 6)) * hatHCPCirc s0 0 d := by
      simpa [hdL] using calHCPCirc_eq_hatHCPCirc (L := L) (s := s0) (h := 0) hL_pos
    have hk : 0 ≤ rho0 / (16 * L ^ 6) := by positivity [rho0_pos]
    have hE_mem : calHCP L 0 (L * s0) 0 0 ∈ Set.Icc (EMin L) (EMax L) := by
      rw [hE_eq, EMin_eq hL_pos, EMax_eq hL_pos, hdL]
      exact ⟨mul_le_mul_of_nonneg_left hEhat.1 hk, mul_le_mul_of_nonneg_left hEhat.2 hk⟩
    have hp := hprop L (L * s0) hL_mem ⟨mul_nonneg hL_pos.le hs0.1, by nlinarith [hs0.2, hL_pos]⟩
      hE_mem
    have hper := hp.2.2.1; have hrem := hp.2.2.2
    change orbitPeriod L (calHCP L 0 (L * s0) 0 0) = _ at hper
    change |hatPeriod2Remainder ((L * s0) / L) (delta L)| ≤ Mstar at hrem
    rw [mul_div_cancel_left₀ s0 hL_ne, hdL] at hper hrem
    have hE_sc : (16 * L ^ 6 / rho0) * calHCP L 0 (L * s0) 0 0 = hatHCPCirc s0 0 d := by
      rw [hE_eq]; field_simp [rho0_pos.ne', hL_ne]
    rw [orbitPeriod_def, hdL, hE_sc] at hper
    have hper_hat : hatPeriodOfEnergy d (hatHCPCirc s0 0 d) =
        (2 * Real.pi + d ^ 2 * hatPeriod2Remainder s0 d) /
          |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d| :=
      mul_left_cancel₀ (by positivity [rho0_pos] : 0 < 4 * L ^ 7 / (3 * rho0)).ne' hper
    have ha_neg : hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d ≤ -1 := by
      have := hatA0_neg hs0.1 hd.1
      have hDa : hatA0Deriv d ≤ -2 := by rw [hatA0Deriv_def]; nlinarith [hd.1, U2_00_pos]
      nlinarith [mul_nonneg hd.1 (hatC0_nonneg_of_Icc ⟨hs0.1, by linarith [hs0.2]⟩ hd.1), hs0.1]
    have hden_ge : 1 ≤ |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d| := by
      rw [abs_of_neg (by linarith)]; linarith
    rw [hatT0_def, hatA0_hatGammaCP0_eq, hper_hat, ← sub_div, sub_add_cancel_left, abs_div,
      abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hd_pos),
      abs_of_pos (by linarith : 0 < |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d|)]
    exact (div_le_self (by positivity) hden_ge).trans
      ((mul_le_mul_of_nonneg_left hrem (sq_nonneg d)).trans_eq (by ring))

private lemma norm_hatLambdaAV_eq (σ d : ℝ) : ‖hatLambdaAV σ d‖ = Real.sqrt |hatMcal σ d| := by
  rw [hatLambdaAV_def]; split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (lt_of_not_ge h)]

private lemma norm_exp_sub_exp_le_of_re_le {z w : ℂ} {B : ℝ} (hz : z.re ≤ B) (hw : w.re ≤ B) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp B * ‖z - w‖ := by
  have hbd : ∀ u ∈ convexHull ℝ ({w, z} : Set ℂ),
      ‖(ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp u)).restrictScalars ℝ‖ ≤ Real.exp B := by
    intro u hu; rw [convexHull_pair] at hu; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
    have hre : (a • w + b • z).re ≤ B := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hw ha, mul_le_mul_of_nonneg_left hz hb,
        show a * B + b * B = B by rw [← add_mul, hab, one_mul]]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg B) fun v ↦ ?_
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, Complex.norm_exp]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg v)
  exact (convex_convexHull ℝ ({w, z} : Set ℂ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ ↦ ((Complex.hasDerivAt_exp u).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    hbd (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

private lemma norm_hatLambdaAV_le_five {σ d : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 0.6)
    (hd : d ∈ Set.Icc 0 deltaMax) : ‖hatLambdaAV σ d‖ ≤ 5 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have ha_bd : |aCirc σ| ≤ 16 := by rw [aCirc_def, abs_le]; constructor <;> nlinarith
  have hb_bd : |bCirc σ| ≤ 9 := by
    have hsq : Real.sqrt (3 - 4 * σ - 4 * σ ^ 2) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    rw [bCirc_def, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  have hf1 : 0 < 1 + U2_00 / 2 * d := by rw [U2_00_def]; linarith [hd.1]
  have hf2 : 0 < 5 * U2_10 / 3 := by rw [U2_10_def]; norm_num
  have hpm : |aDeltaPlus σ d| ≤ 19 ∧ |aDeltaMinus σ d| ≤ 19 := by
    rw [aDeltaPlus_def, aDeltaMinus_def]
    refine ⟨(abs_add_le _ _).trans ?_, (abs_sub _ _).trans ?_⟩ <;>
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hf1, abs_of_pos hf2, abs_of_nonneg hd.1,
          U2_00_def, U2_10_def] at *
        nlinarith [abs_nonneg (aCirc σ), abs_nonneg (bCirc σ)]
  have hm25 : |hatMcal σ d| ≤ 25 := by
    rw [hatMcal_def, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
    nlinarith [abs_nonneg (aDeltaPlus σ d), abs_nonneg (aDeltaMinus σ d)]
  rw [norm_hatLambdaAV_eq]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

/-- Quadratic closeness between `\exp(\widehat{\mathcal{T}}^{(0)} \hat{\lambda}_0)` and
`\exp(\widehat{\mathcal{T}} \hat{\lambda}_0)` along `\hat{\Gamma}_{\mathrm{CP}}^{(0)}(s_0; \delta)`.
-/
theorem exp_hatT0_sub_exp_hatPeriodOfEnergy_le :
    ∃ M > 0, ∀ d ∈ Set.Icc 0 deltaMax, ∀ s0 ∈ Set.Icc (0 : ℝ) 0.49,
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
      let σ0 := hatGammaCP0 s0 d
      ‖Complex.exp ((hatT0 σ0 d : ℂ) * hatLambdaAV σ0 d) -
        Complex.exp ((hatPeriodOfEnergy d (hatHCPCirc s0 0 d) : ℂ) * hatLambdaAV σ0 d)‖ ≤
        M * d ^ 2 := by
  obtain ⟨M0, hM0_pos, hT⟩ := hatT0_sub_hatPeriodOfEnergy_le
  refine ⟨5 * Real.exp (20 * Real.pi) * M0, by positivity, fun d hd s0 hs0 hEhat ↦ ?_⟩
  intro σ0; have hT_diff := hT d hd s0 hs0 hEhat
  have hc0_nn := hatC0_nonneg_of_Icc ⟨hs0.1, by linarith [hs0.2]⟩ hd.1
  have hσ0_nn : 0 ≤ σ0 := by dsimp [σ0]; rw [hatGammaCP0_def]; positivity [hs0.1, hd.1]
  have hσ0_le : σ0 ≤ 0.6 := by
    have hd_lt : d ≤ 0.12 := hd.2.trans (deltaMax_bounds.2.le.trans (by norm_num))
    have hc0_le : hatC0 s0 d ≤ 0.8 := by
      have ha_neg := hatA0_neg hs0.1 hd.1
      have h12_neg : 12 * hatA0 s0 d < 0 := by linarith [hs0.1]
      rw [hatC0_eq_hatHCP1Star_div (hatA0_ne_zero hs0.1 hd.1), hatHCP1Star_def, Real.cos_zero,
        show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one,
        div_le_iff_of_neg h12_neg]
      have hsq : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hs0.1, hs0.2]⟩
      have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s0) * (3 + 2 * s0))
      rw [U2_10_def, U2_20_def]; nlinarith [hs0.1, hs0.2]
    dsimp [σ0]; rw [hatGammaCP0_def]; nlinarith [hs0.2, hd.1, hd_lt]
  have hnorm_lam := norm_hatLambdaAV_le_five hσ0_nn hσ0_le hd
  have hT0_le : hatT0 σ0 d ≤ 2 * Real.pi := by
    rw [hatT0_def]; have := hatA0_neg hσ0_nn hd.1
    exact div_le_self (by positivity) (by rw [abs_of_neg (by linarith)]; linarith)
  have hre_bd : ∀ T : ℝ, 0 < T → T ≤ 4 * Real.pi →
      ((T : ℂ) * hatLambdaAV σ0 d).re ≤ 20 * Real.pi := fun T hT0 hT4 ↦ by
    have hle := Complex.re_le_norm ((T : ℂ) * hatLambdaAV σ0 d)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0] at hle
    nlinarith [Real.pi_pos, norm_nonneg (hatLambdaAV σ0 d)]
  have hmvt := norm_exp_sub_exp_le_of_re_le
    (hre_bd _ (hatT0_pos hσ0_nn hd.1) (hT0_le.trans (by linarith [Real.pi_pos])))
    (hre_bd _ (hatPeriodOfEnergy_pos hd hEhat) (hatPeriodOfEnergy_bounds hd hEhat).2)
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hmvt
  exact hmvt.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hT_diff hnorm_lam (norm_nonneg _)
    (by positivity)) (Real.exp_pos _).le).trans_eq (by ring))

/-! ### Section 2: Distance `\mathbf{L}` (`\ref{rem:mathbfL}`) and
    Perturbation Lemma (`\ref{lem:mathbfL}`) -/

/-- Distance `\mathbf{L}(x) = \inf_{k \in \mathbb{N}} |x - k\pi|` from `x` to nonnegative integer
multiples of `\pi`. -/
noncomputable def distPiNat (x : ℝ) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ |x - (k : ℝ) * Real.pi|)

/-- Principal complex square root of `\tau^2 - 4`: `\sqrt{\tau^2 - 4}` for `\tau^2 \ge 4` and
`i \sqrt{4 - \tau^2}` for `\tau^2 < 4`. -/
noncomputable def csqrtDisc (τ : ℝ) : ℂ :=
  if 4 ≤ τ ^ 2 then (Real.sqrt (τ ^ 2 - 4) : ℂ)
  else Complex.I * (Real.sqrt (4 - τ ^ 2) : ℂ)

/-- Discriminant perturbation `|\sqrt{\tau^2 - 4} - \sqrt{\tau_0^2 - 4}|`. -/
noncomputable def deltaMu (τ τ0 : ℝ) : ℝ := ‖csqrtDisc τ - csqrtDisc τ0‖

/-- Signed quadratic root `(\tau + \mathrm{sgn} \cdot \sqrt{\tau^2 - 4}) / 2` of
`X^2 - \tau X + 1 = 0`. -/
noncomputable def eigBranch (sgn τ : ℝ) : ℂ := ((τ : ℂ) + (sgn : ℂ) * csqrtDisc τ) / 2

/-- Plus-branch eigenvalue `(\tau + \sqrt{\tau^2 - 4}) / 2` of `X^2 - \tau X + 1 = 0`. -/
noncomputable def eigPlus (τ : ℝ) : ℂ := eigBranch 1 τ

/-- Minus-branch eigenvalue `(\tau - \sqrt{\tau^2 - 4}) / 2` of `X^2 - \tau X + 1 = 0`. -/
noncomputable def eigMinus (τ : ℝ) : ℂ := eigBranch (-1) τ

lemma distPiNat_def (x : ℝ) :
    distPiNat x = sInf (Set.range fun k : ℕ ↦ |x - (k : ℝ) * Real.pi|) := by rfl
lemma csqrtDisc_def (τ : ℝ) :
    csqrtDisc τ = if 4 ≤ τ ^ 2 then (Real.sqrt (τ ^ 2 - 4) : ℂ)
      else Complex.I * (Real.sqrt (4 - τ ^ 2) : ℂ) := by rfl
lemma deltaMu_def (τ τ0 : ℝ) : deltaMu τ τ0 = ‖csqrtDisc τ - csqrtDisc τ0‖ := by rfl
lemma eigBranch_def (sgn τ : ℝ) :
    eigBranch sgn τ = ((τ : ℂ) + (sgn : ℂ) * csqrtDisc τ) / 2 := by rfl
lemma eigPlus_def (τ : ℝ) : eigPlus τ = eigBranch 1 τ := by rfl
lemma eigMinus_def (τ : ℝ) : eigMinus τ = eigBranch (-1) τ := by rfl

lemma distPiNat_le (x : ℝ) (k : ℕ) : distPiNat x ≤ |x - (k : ℝ) * Real.pi| :=
  csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact abs_nonneg _⟩ ⟨k, rfl⟩

lemma distPiNat_nonneg (x : ℝ) : 0 ≤ distPiNat x :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact abs_nonneg _)

private lemma floor_pi_bounds {x : ℝ} (hx : 0 ≤ x) :
    (⌊x / Real.pi⌋₊ : ℝ) * Real.pi ≤ x ∧ x < ((⌊x / Real.pi⌋₊ + 1 : ℕ) : ℝ) * Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨(le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg hx hpi.le)), ?_⟩
  push_cast; exact (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one (x / Real.pi))

/-- Closed-form floor characterization of `distPiNat x` for `0 ≤ x`. -/
theorem distPiNat_eq_min_floor {x : ℝ} (hx : 0 ≤ x) :
    let k' := ⌊x / Real.pi⌋₊
    distPiNat x = min (x - (k' : ℝ) * Real.pi) (((k' + 1 : ℕ) : ℝ) * Real.pi - x) := by
  intro k'; obtain ⟨hk_le, hx_lt⟩ := floor_pi_bounds hx
  have ha1 : |x - (k' : ℝ) * Real.pi| = x - (k' : ℝ) * Real.pi :=
    abs_of_nonneg (sub_nonneg.mpr hk_le)
  have ha2 : |x - ((k' + 1 : ℕ) : ℝ) * Real.pi| = ((k' + 1 : ℕ) : ℝ) * Real.pi - x := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx_lt)]
  refine le_antisymm (le_min (ha1 ▸ distPiNat_le x k') (ha2 ▸ distPiNat_le x (k' + 1)))
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨k, rfl⟩; dsimp only
  rcases le_or_gt k k' with hle | hgt
  · have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) Real.pi_pos.le
    rw [abs_of_nonneg (by linarith)]; exact (min_le_left _ _).trans (by linarith)
  · have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k' + 1 ≤ k from hgt)) Real.pi_pos.le
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact (min_le_right _ _).trans (by linarith)

/-- Exact identity `\sin(\mathbf{L}(x)) = |\sin x|` for `0 ≤ x`. -/
theorem sin_distPiNat_eq_abs_sin {x : ℝ} (hx : 0 ≤ x) :
    Real.sin (distPiNat x) = |Real.sin x| := by
  let k' := ⌊x / Real.pi⌋₊; obtain ⟨hk_le, hx_lt⟩ := floor_pi_bounds hx
  set r := x - (k' : ℝ) * Real.pi
  have hr_mem : r ∈ Set.Ico 0 Real.pi :=
    ⟨sub_nonneg.mpr hk_le, by dsimp [r]; push_cast at hx_lt; linarith⟩
  have hsin_x : |Real.sin x| = Real.sin r := by
    rw [show x = r + (k' : ℤ) * Real.pi by dsimp [r]; push_cast; ring, Real.sin_add_int_mul_pi,
      abs_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr_mem.1 hr_mem.2.le),
      zpow_natCast, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hmin := (distPiNat_eq_min_floor hx).trans (congrArg (min r)
    (show ((k' + 1 : ℕ) : ℝ) * Real.pi - x = Real.pi - r by dsimp [r]; push_cast; ring))
  rw [hmin, hsin_x]
  rcases le_total r (Real.pi - r) with h | h <;> [rw [min_eq_left h];
    rw [min_eq_right h, Real.sin_pi_sub]]

/-- Well-definedness, `[0, \pi/2]` range, floor characterization, and Jordan trigonometric bounds
for `distPiNat x` (`x ≥ 0`). -/
theorem rem_mathbfL {x : ℝ} (hx : 0 ≤ x) :
    let k' := ⌊x / Real.pi⌋₊
    (∃ k : ℕ, distPiNat x = |x - (k : ℝ) * Real.pi|) ∧
      (∀ k : ℕ, distPiNat x ≤ |x - (k : ℝ) * Real.pi|) ∧
      0 ≤ distPiNat x ∧ distPiNat x ≤ Real.pi / 2 ∧
      x - (k' : ℝ) * Real.pi ∈ Set.Ico 0 Real.pi ∧
      (x - (k' : ℝ) * Real.pi ≤ Real.pi / 2 → distPiNat x = x - (k' : ℝ) * Real.pi) ∧
      (Real.pi / 2 ≤ x - (k' : ℝ) * Real.pi →
        distPiNat x = ((k' + 1 : ℕ) : ℝ) * Real.pi - x ∧
          distPiNat x = |x - ((k' + 1 : ℕ) : ℝ) * Real.pi|) ∧
      (2 / Real.pi) * distPiNat x ≤ |Real.sin x| ∧ |Real.sin x| ≤ distPiNat x := by
  intro k'; obtain ⟨hk_le, hx_lt⟩ := floor_pi_bounds hx
  have hr_mem : x - (k' : ℝ) * Real.pi ∈ Set.Ico 0 Real.pi :=
    ⟨sub_nonneg.mpr hk_le, by push_cast at hx_lt; linarith⟩
  have hmin := distPiNat_eq_min_floor hx
  change distPiNat x = min (x - (k' : ℝ) * Real.pi) (((k' + 1 : ℕ) : ℝ) * Real.pi - x) at hmin
  have hsum : (x - (k' : ℝ) * Real.pi) + (((k' + 1 : ℕ) : ℝ) * Real.pi - x) = Real.pi := by
    push_cast; ring
  have hle_pi2 : distPiNat x ≤ Real.pi / 2 := by
    rw [hmin]; rcases le_total (x - (k' : ℝ) * Real.pi) (Real.pi / 2) with h1 | h2 <;>
      [exact (min_le_left _ _).trans h1; exact (min_le_right _ _).trans (by linarith)]
  have hex : ∃ k : ℕ, distPiNat x = |x - (k : ℝ) * Real.pi| := by
    rw [hmin]
    rcases le_total (x - (k' : ℝ) * Real.pi) (((k' + 1 : ℕ) : ℝ) * Real.pi - x) with h1 | h2
    · exact ⟨k', by rw [min_eq_left h1, abs_of_nonneg hr_mem.1]⟩
    · exact ⟨k' + 1, by rw [min_eq_right h2, abs_sub_comm, abs_of_pos (sub_pos.mpr hx_lt)]⟩
  have hnn := distPiNat_nonneg x; have hsin_eq := sin_distPiNat_eq_abs_sin hx
  refine ⟨hex, distPiNat_le x, hnn, hle_pi2, hr_mem,
    fun h1 ↦ by rw [hmin, min_eq_left (by linarith)],
    fun h2 ↦ ⟨by rw [hmin, min_eq_right (by linarith)],
      by rw [hmin, min_eq_right (by linarith), abs_sub_comm, abs_of_pos (sub_pos.mpr hx_lt)]⟩,
    hsin_eq ▸ Real.mul_le_sin hnn hle_pi2, hsin_eq ▸ Real.sin_le hnn⟩

lemma distPiNat_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) :
    distPiNat x = 0 ↔ ∃ k : ℕ, x = (k : ℝ) * Real.pi := by
  constructor
  · intro h0; obtain ⟨⟨k, hk⟩, _⟩ := rem_mathbfL hx
    rw [h0, eq_comm, abs_eq_zero, sub_eq_zero] at hk; exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩; exact le_antisymm ((distPiNat_le _ k).trans_eq (by simp)) (distPiNat_nonneg _)

lemma csqrtDisc_sq (τ : ℝ) : csqrtDisc τ ^ 2 = (τ : ℂ) ^ 2 - 4 := by
  rw [csqrtDisc_def]; split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith),
      neg_one_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_pow]; ring

lemma norm_csqrtDisc (τ : ℝ) : ‖csqrtDisc τ‖ = Real.sqrt |τ ^ 2 - 4| := by
  rw [csqrtDisc_def]; split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by linarith)]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (by linarith), neg_sub]

lemma csqrtDisc_eq_I_mul_of_le {τ : ℝ} (h : τ ^ 2 ≤ 4) :
    csqrtDisc τ = Complex.I * (Real.sqrt (4 - τ ^ 2) : ℂ) := by
  rw [csqrtDisc_def]; split_ifs with hge <;> [simp [le_antisymm h hge]; rfl]

/-- Both signed branches `eigBranch (±1) τ` satisfy `μ^2 - τ μ + 1 = 0`. -/
theorem eigBranch_quadratic {sgn τ : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    eigBranch sgn τ ^ 2 - (τ : ℂ) * eigBranch sgn τ + 1 = 0 := by
  have hs2 : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  rw [eigBranch_def]
  linear_combination ((1 / 4 : ℂ) * (sgn : ℂ) ^ 2) * csqrtDisc_sq τ +
    ((1 / 4 : ℂ) * ((τ : ℂ) ^ 2 - 4)) * hs2

/-- For any `2 × 2` real matrix `M` with `det M = 1`, `eigBranch (±1) M.trace` is a root of the
complexified characteristic polynomial `(M.map Complex.ofReal).charpoly`. -/
theorem charpoly_isRoot_eigBranch {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    (M.map Complex.ofReal).charpoly.IsRoot (eigBranch sgn M.trace) := by
  rw [Polynomial.IsRoot.def, ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two, hdet, Complex.ofReal_one]
  exact eigBranch_quadratic hsgn

/-- Perturbation inequality `2 ‖eigBranch sgn τ - eigBranch sgn τ0‖ ≤ |τ - τ0| + deltaMu τ τ0`. -/
theorem norm_eigBranch_sub_le {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (τ τ0 : ℝ) :
    2 * ‖eigBranch sgn τ - eigBranch sgn τ0‖ ≤ |τ - τ0| + deltaMu τ τ0 := by
  have hs_norm : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hdiff : eigBranch sgn τ - eigBranch sgn τ0 =
      (((τ - τ0 : ℝ) : ℂ) + (sgn : ℂ) * (csqrtDisc τ - csqrtDisc τ0)) / 2 := by
    rw [eigBranch_def, eigBranch_def]; push_cast; ring
  rw [hdiff, norm_div, RCLike.norm_ofNat, deltaMu_def]
  have htri := norm_add_le ((τ - τ0 : ℝ) : ℂ) ((sgn : ℂ) * (csqrtDisc τ - csqrtDisc τ0))
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, hs_norm, one_mul] at htri; linarith

/-- Representation of `Complex.exp ((T : ℂ) * hatLambdaAV σ d)` as `eigBranch sgn τ0` with
`τ0 = 2 * Real.cosh (T * ‖hatLambdaAV σ d‖)` in the saddle/parabolic regime and
`τ0 = 2 * Real.cos (T * ‖hatLambdaAV σ d‖)` in the center regime. -/
theorem exp_hatLambdaAV_eq_eigBranch {σ d T : ℝ} (hT : 0 ≤ T) :
    let μ0 := Complex.exp ((T : ℂ) * hatLambdaAV σ d)
    (0 ≤ hatMcal σ d →
      eigBranch 1 (2 * Real.cosh (T * ‖hatLambdaAV σ d‖)) = μ0) ∧
    (hatMcal σ d < 0 →
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        eigBranch sgn (2 * Real.cos (T * ‖hatLambdaAV σ d‖)) = μ0) := by
  intro μ0; refine ⟨fun hm ↦ ?_, fun hm_neg ↦ ?_⟩
  · set w := Real.sqrt (hatMcal σ d); have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
    have hlam : hatLambdaAV σ d = (w : ℂ) := by rw [hatLambdaAV_def]; split_ifs; rfl
    have hnorm : ‖hatLambdaAV σ d‖ = w := by
      rw [hlam, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    set τ0 := 2 * Real.cosh (T * w)
    have hdisc : 4 ≤ τ0 ^ 2 := by dsimp [τ0]; nlinarith [Real.one_le_cosh (T * w)]
    have hsq : Real.sqrt (τ0 ^ 2 - 4) = 2 * Real.sinh (T * w) := by
      have hid : τ0 ^ 2 - 4 = (2 * Real.sinh (T * w)) ^ 2 := by
        dsimp [τ0]; linear_combination 4 * Real.cosh_sq_sub_sinh_sq (T * w)
      have hsh_nn : 0 ≤ Real.sinh (T * w) := Real.sinh_nonneg_iff.mpr (mul_nonneg hT hw_nn)
      rw [hid, Real.sqrt_sq (by positivity)]
    have hcdisc : csqrtDisc τ0 = ((2 * Real.sinh (T * w) : ℝ) : ℂ) := by
      rw [csqrtDisc_def]; split_ifs; rw [hsq]
    rw [hnorm]; change eigBranch 1 τ0 = μ0; dsimp [μ0]
    rw [eigBranch_def, hcdisc, hlam, show (T : ℂ) * (w : ℂ) = ((T * w : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.cosh_add_sinh (T * w)]
    dsimp [τ0]; push_cast; ring
  · have hm : ¬ 0 ≤ hatMcal σ d := hm_neg.not_ge
    set w := Real.sqrt (-hatMcal σ d); have hw_pos : 0 < w := Real.sqrt_pos.mpr (neg_pos.mpr hm_neg)
    have hlam : hatLambdaAV σ d = Complex.I * (w : ℂ) := by rw [hatLambdaAV_def]; split_ifs; rfl
    have hnorm : ‖hatLambdaAV σ d‖ = w := by
      rw [hlam, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hw_pos]
    have hμ0_real : μ0 = (Real.cos (T * w) : ℂ) + Complex.I * (Real.sin (T * w) : ℂ) := by
      dsimp [μ0]; rw [hlam, show (T : ℂ) * (Complex.I * (w : ℂ)) =
          ((T * w : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_mul]; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    set τ0 := 2 * Real.cos (T * w)
    have hdisc_le : τ0 ^ 2 ≤ 4 := by dsimp [τ0]; nlinarith [Real.cos_sq_le_one (T * w)]
    have hsq : Real.sqrt (4 - τ0 ^ 2) = 2 * |Real.sin (T * w)| := by
      have hid : 4 - τ0 ^ 2 = (2 * |Real.sin (T * w)|) ^ 2 := by
        dsimp [τ0]; rw [mul_pow, mul_pow, sq_abs]
        linear_combination -4 * Real.sin_sq_add_cos_sq (T * w)
      rw [hid, Real.sqrt_sq (by positivity)]
    rw [hnorm]; change ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ eigBranch sgn τ0 = μ0
    have hfin : ∀ sgn : ℝ, sgn * |Real.sin (T * w)| = Real.sin (T * w) → eigBranch sgn τ0 = μ0 :=
      fun sgn hs ↦ by
        rw [eigBranch_def, csqrtDisc_eq_I_mul_of_le hdisc_le, hsq, hμ0_real,
          show (sgn : ℂ) * (Complex.I * ((2 * |Real.sin (T * w)| : ℝ) : ℂ)) =
            2 * Complex.I * (((sgn * |Real.sin (T * w)| : ℝ) : ℂ)) by push_cast; ring, hs]
        dsimp [τ0]; push_cast; ring
    rcases le_or_gt 0 (Real.sin (T * w)) with hs | hs
    · exact ⟨1, Or.inl rfl, hfin 1 (by rw [one_mul, abs_of_nonneg hs])⟩
    · exact ⟨-1, Or.inr rfl, hfin (-1) (by rw [abs_of_neg hs]; ring)⟩

private lemma pert_sq_le {τ τ0 P : ℝ} (hpert : (2 * |τ0| + |τ - τ0|) * |τ - τ0| ≤ P) :
    |τ ^ 2 - τ0 ^ 2| ≤ P := by
  rw [show τ ^ 2 - τ0 ^ 2 = (2 * τ0 + (τ - τ0)) * (τ - τ0) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (by rw [abs_mul, abs_of_pos (by norm_num)])) (abs_nonneg _)).trans hpert

private lemma deltaMu_le_of_same_sign_disc {τ τ0 : ℝ}
    (hsame : (4 ≤ τ ^ 2 ∧ 4 ≤ τ0 ^ 2) ∨ (τ ^ 2 ≤ 4 ∧ τ0 ^ 2 ≤ 4))
    (hden : 0 < Real.sqrt |τ0 ^ 2 - 4|) :
    deltaMu τ τ0 ≤ (2 * |τ0| + |τ - τ0|) * |τ - τ0| / Real.sqrt |τ0 ^ 2 - 4| := by
  have hdiff_eq : deltaMu τ τ0 = abs (Real.sqrt |τ ^ 2 - 4| - Real.sqrt |τ0 ^ 2 - 4|) := by
    rw [deltaMu_def]; rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [csqrtDisc_def, csqrtDisc_def]; split_ifs
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ τ ^ 2 - 4), abs_of_nonneg (by linarith : 0 ≤ τ0 ^ 2 - 4)]
    · rw [csqrtDisc_eq_I_mul_of_le h1, csqrtDisc_eq_I_mul_of_le h2, ← mul_sub, norm_mul,
        Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm (τ ^ 2) 4, abs_of_nonneg (by linarith : 0 ≤ 4 - τ ^ 2),
        abs_sub_comm (τ0 ^ 2) 4, abs_of_nonneg (by linarith : 0 ≤ 4 - τ0 ^ 2)]
  have hprod : (Real.sqrt |τ ^ 2 - 4| - Real.sqrt |τ0 ^ 2 - 4|) *
      (Real.sqrt |τ ^ 2 - 4| + Real.sqrt |τ0 ^ 2 - 4|) = |τ ^ 2 - 4| - |τ0 ^ 2 - 4| := by
    nlinarith [Real.sq_sqrt (abs_nonneg (τ ^ 2 - 4)), Real.sq_sqrt (abs_nonneg (τ0 ^ 2 - 4))]
  have habs_sub : abs (|τ ^ 2 - 4| - |τ0 ^ 2 - 4|) ≤ (2 * |τ0| + |τ - τ0|) * |τ - τ0| :=
    (abs_abs_sub_abs_le_abs_sub (τ ^ 2 - 4) (τ0 ^ 2 - 4)).trans
      (by simpa [show (τ ^ 2 - 4) - (τ0 ^ 2 - 4) = τ ^ 2 - τ0 ^ 2 by ring] using
        pert_sq_le (le_refl _))
  have hsum_pos : 0 < Real.sqrt |τ ^ 2 - 4| + Real.sqrt |τ0 ^ 2 - 4| := by positivity
  rw [hdiff_eq, le_div_iff₀ hden]
  exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    (abs_nonneg _)).trans_eq (by rw [← abs_of_pos hsum_pos, ← abs_mul, hprod])).trans habs_sub

private lemma deltaMu_le_div_of_disc_lo {τ τ0 L P : ℝ} (hL : 0 < L)
    (hL2 : L ^ 2 ≤ |τ0 ^ 2 - 4|) (hpert : (2 * |τ0| + |τ - τ0|) * |τ - τ0| ≤ P)
    (_hPL : P ≤ L ^ 2) : deltaMu τ τ0 ≤ P / L := by
  have habs := pert_sq_le hpert
  have hsame : (4 ≤ τ ^ 2 ∧ 4 ≤ τ0 ^ 2) ∨ (τ ^ 2 ≤ 4 ∧ τ0 ^ 2 ≤ 4) := by
    rcases le_total 4 (τ0 ^ 2) with h0 | h0
    · refine Or.inl ⟨?_, h0⟩; rw [abs_of_nonneg (sub_nonneg.mpr h0)] at hL2
      linarith [show τ0 ^ 2 - τ ^ 2 ≤ |τ ^ 2 - τ0 ^ 2| by rw [abs_sub_comm]; exact le_abs_self _]
    · refine Or.inr ⟨?_, h0⟩; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h0)] at hL2
      linarith [le_abs_self (τ ^ 2 - τ0 ^ 2)]
  have hsq0_ge : L ≤ Real.sqrt |τ0 ^ 2 - 4| :=
    (Real.sqrt_sq hL.le).symm.trans_le (Real.sqrt_le_sqrt hL2)
  exact (deltaMu_le_of_same_sign_disc hsame (lt_of_lt_of_le hL hsq0_ge)).trans
    ((div_le_div_of_nonneg_right hpert (by positivity)).trans
      (div_le_div_of_nonneg_left (le_trans (by positivity) hpert) hL hsq0_ge))

private lemma deltaMu_le_sqrt_sum {τ τ0 A B : ℝ} (hA : 0 ≤ A)
    (h0 : |τ0 ^ 2 - 4| ≤ A ^ 2) (hpert : (2 * |τ0| + |τ - τ0|) * |τ - τ0| ≤ B) :
    deltaMu τ τ0 ≤ A + Real.sqrt (A ^ 2 + B) := by
  have habs := pert_sq_le hpert
  have h1 : |τ ^ 2 - 4| ≤ A ^ 2 + B := by
    have h2 := abs_add_le (τ0 ^ 2 - 4) (τ ^ 2 - τ0 ^ 2)
    rw [show τ0 ^ 2 - 4 + (τ ^ 2 - τ0 ^ 2) = τ ^ 2 - 4 by ring] at h2; linarith
  have hadd : deltaMu τ τ0 ≤ Real.sqrt |τ ^ 2 - 4| + Real.sqrt |τ0 ^ 2 - 4| := by
    rw [deltaMu_def, ← norm_csqrtDisc, ← norm_csqrtDisc]; exact norm_sub_le _ _
  linarith [(Real.sqrt_le_sqrt h0).trans_eq (Real.sqrt_sq hA), Real.sqrt_le_sqrt h1]

private lemma elliptic_disc_bounds {x : ℝ} (hx : 0 ≤ x) :
    distPiNat x ^ 2 ≤ |(2 * Real.cos x) ^ 2 - 4| ∧
      |(2 * Real.cos x) ^ 2 - 4| ≤ 4 * distPiNat x ^ 2 := by
  have hrem := rem_mathbfL hx; have hL_nn := hrem.2.2.1
  have heq : 4 - (2 * Real.cos x) ^ 2 = 4 * Real.sin x ^ 2 := by
    linear_combination -4 * Real.sin_sq_add_cos_sq x
  have habs : |(2 * Real.cos x) ^ 2 - 4| = 4 * Real.sin x ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by rw [heq]; positivity), heq]
  have hpi : (1 / 2 : ℝ) ≤ 2 / Real.pi :=
    (div_le_div_iff₀ (by norm_num) Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hsq1 := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right hpi hL_nn).trans hrem.2.2.2.2.2.2.2.1) 2
  have hsq2 := pow_le_pow_left₀ (abs_nonneg _) hrem.2.2.2.2.2.2.2.2 2
  rw [mul_pow, sq_abs] at hsq1; rw [sq_abs] at hsq2; rw [habs]; exact ⟨by linarith, by linarith⟩

/-- General elliptic discriminant perturbation bound: when `\tau_0 = 2 \cos x` (`x \ge 0`) and
`|\tau - \tau_0| \le M \delta^2` on `[0, \delta_{\max}]`, `deltaMu τ τ0 ≤ Cstar * d` globally and
`deltaMu τ τ0 ≤ Cstar * d ^ 2 / r` whenever `0 < r ≤ distPiNat x`. -/
theorem deltaMu_elliptic_of_distPiNat_ge {M : ℝ} (hM : 0 ≤ M) :
    ∃ Cstar > 0, ∀ d ∈ Set.Icc 0 deltaMax, ∀ x : ℝ, 0 ≤ x → ∀ τ : ℝ,
      |τ - 2 * Real.cos x| ≤ M * d ^ 2 →
      deltaMu τ (2 * Real.cos x) ≤ Cstar * d ∧
        (∀ r : ℝ, 0 < r → r ≤ distPiNat x → deltaMu τ (2 * Real.cos x) ≤ Cstar * d ^ 2 / r) := by
  let S : ℝ := (4 + M) * M; let K : ℝ := Real.sqrt S + 1; let C1 : ℝ := S + 1
  let C2 : ℝ := 2 * K + Real.sqrt (4 * K ^ 2 + S) + 1; let Cstar : ℝ := max C1 (max C2 (C2 * K))
  have hK_pos : 0 < K := by positivity
  refine ⟨Cstar, lt_of_lt_of_le (by positivity : 0 < C1) (le_max_left _ _), fun d hd x hx τ hτ ↦ ?_⟩
  set τ0 := 2 * Real.cos x; set L := distPiNat x; have hL_nn := distPiNat_nonneg x
  have hτ0_abs : |τ0| ≤ 2 := by
    dsimp [τ0]; rw [abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one x]
  obtain ⟨hdisc0_lo, hdisc0_hi⟩ := elliptic_disc_bounds hx
  have hd_le1 : d ≤ 1 := by linarith [hd.2, deltaMax_bounds.2]
  have hpert : (2 * |τ0| + |τ - τ0|) * |τ - τ0| ≤ S * d ^ 2 := by
    have hMd2 : M * d ^ 2 ≤ M := mul_le_of_le_one_right hM (by nlinarith [hd.1, hd_le1])
    exact (mul_le_mul (by linarith : 2 * |τ0| + |τ - τ0| ≤ 4 + M) hτ
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp [S]; ring)
  rcases lt_or_ge (K * d) L with hbig | hsmall
  · have hL_pos : 0 < L := lt_of_le_of_lt (by positivity [hd.1]) hbig
    have hS_K2 : S ≤ K ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ S); dsimp [K]; nlinarith [Real.sqrt_nonneg S]
    have hSd2_L2 : S * d ^ 2 ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (by positivity [hd.1]) hbig.le 2; nlinarith [sq_nonneg d]
    have hdm : deltaMu τ τ0 ≤ C1 * d ^ 2 / L := (deltaMu_le_div_of_disc_lo hL_pos hdisc0_lo hpert
      hSd2_L2).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [C1]; linarith) (sq_nonneg d)) hL_pos.le)
    refine ⟨?_, fun r hr hrL ↦ (hdm.trans (div_le_div_of_nonneg_left (by positivity [hd.1]) hr
      hrL)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg d)) hr.le)⟩
    have hK1 : 1 ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg S]
    rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
    · simpa [deltaMu_def] using hdm
    · exact ((hdm.trans (div_le_div_of_nonneg_left (by positivity) hd_pos (by nlinarith [hd_pos,
        hbig]))).trans_eq (by field_simp)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.1)
  · have h0_disc : |τ0 ^ 2 - 4| ≤ (2 * K * d) ^ 2 := hdisc0_hi.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_nn hsmall 2) (by norm_num)).trans_eq
        (by ring))
    have hsum_eq : 2 * K * d + Real.sqrt ((2 * K * d) ^ 2 + S * d ^ 2) =
        (2 * K + Real.sqrt (4 * K ^ 2 + S)) * d := by
      rw [show (2 * K * d) ^ 2 + S * d ^ 2 = (4 * K ^ 2 + S) * d ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hd.1]; ring
    have hdm_d : deltaMu τ τ0 ≤ C2 * d :=
      ((deltaMu_le_sqrt_sum (by positivity [hd.1]) h0_disc hpert).trans_eq hsum_eq).trans
        (by dsimp [C2]; nlinarith [hd.1])
    refine ⟨hdm_d.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hd.1), fun r hr hrL ↦ ?_⟩
    rw [le_div_iff₀ hr]
    exact ((mul_le_mul hdm_d (hrL.trans hsmall) hr.le (by positivity [hd.1])).trans_eq
      (by ring)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg d))

private lemma sinh_ge_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) x)
    (Real.continuous_sinh.sub continuous_id).continuousOn
    (fun t _ ↦ ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)).hasDerivWithinAt)
    (fun t _ ↦ sub_nonneg.mpr (Real.one_le_cosh t)) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [Pi.sub_apply, id_eq, Real.sinh_zero, sub_zero] at h0; linarith

private lemma sinh_le_mul_of_le {x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    Real.sinh x ≤ Real.cosh B * x := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh) (f' := Real.cosh)
    (C := Real.cosh B) (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt) (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t), Real.cosh_le_cosh,
        abs_of_nonneg ht.1, abs_of_nonneg (hx0.trans hxB)]
      exact ht.2.trans hxB) (convex_Icc (0 : ℝ) x) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩
  rwa [Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0), abs_of_nonneg hx0] at hm

/-- Discriminant perturbation bounds across elliptic (`\mathbf{L} \ge C_1 \delta`), intermediate
(`C_2 \delta^{3/2} \le \mathbf{L} \le C_1 \delta`), and near-parabolic
(`(\mathbf{L} \le C_2 \delta^{3/2})`) regimes, yielding `\Delta\mu \le M \delta^{3/2}` globally. -/
theorem lem_mathbfL {C1 C2 M1 M2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    ∃ d0 ∈ Set.Ioo 0 deltaMax, ∃ Cstar > 0, ∃ M > 0, ∀ d ∈ Set.Icc 0 d0, ∀ x : ℝ, 0 ≤ x →
      ∀ τ τ0 L : ℝ,
        ((τ0 = 2 * Real.cos x ∧ L = distPiNat x ∧
            (C1 * d ≤ L → |τ - τ0| ≤ M1 * L * d ^ 2)) ∨
          (τ0 = 2 * Real.cosh x ∧ L = x ∧ L ≤ C1 * d)) →
        (L ≤ C1 * d → |τ - τ0| ≤ M2 * d ^ 3) →
        (C1 * d ≤ L → L = distPiNat x ∧ τ0 = 2 * Real.cos x → deltaMu τ τ0 ≤ Cstar * d ^ 2) ∧
          (C2 * d ^ ((3 : ℝ) / 2) ≤ L → L ≤ C1 * d →
            deltaMu τ τ0 ≤ Cstar * d ^ 3 / L ∧
              Cstar * d ^ 3 / L ≤ (Cstar / C2) * d ^ ((3 : ℝ) / 2)) ∧
          (L ≤ C2 * d ^ ((3 : ℝ) / 2) → deltaMu τ τ0 ≤ Cstar * d ^ ((3 : ℝ) / 2)) ∧
          deltaMu τ τ0 ≤ M * d ^ ((3 : ℝ) / 2) := by
  let S1 : ℝ := (4 + 2 * M1) * M1; let tauMax : ℝ := 2 * Real.cosh (C1 * deltaMax)
  let S2 : ℝ := (2 * tauMax + M2) * M2; let K2 : ℝ := max C2 (Real.sqrt S2 + 1)
  let d0 : ℝ := min (deltaMax / 2) (min (C1 / (2 * S1 + 2)) ((C1 / C2) ^ 2 / 4))
  let A_ell : ℝ := S1 + 1; let A_par : ℝ := tauMax * K2 + Real.sqrt ((tauMax * K2) ^ 2 + S2) + 1
  let Cstar : ℝ := max A_ell (max (max S2 (A_par * K2)) A_par)
  let M : ℝ := max Cstar (Cstar / C2) + 1
  have hd0_lt : d0 < deltaMax := (min_le_left _ _).trans_lt (half_lt_self deltaMax_pos)
  have hK2_pos : 0 < K2 := lt_of_lt_of_le hC2 (le_max_left _ _)
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le (by positivity : 0 < A_ell) (le_max_left _ _)
  refine ⟨d0, ⟨lt_min (half_pos deltaMax_pos) (lt_min (by positivity) (by positivity)), hd0_lt⟩,
    Cstar, hCstar_pos, M, by positivity, fun d hd x hx τ τ0 L hmode htau_small ↦ ?_⟩
  have hd_le1 : d ≤ 1 := by linarith [hd.2, hd0_lt, deltaMax_bounds.2]
  have hd32_nn : 0 ≤ d ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hd.1 _
  have hd32_eq : d ^ ((3 : ℝ) / 2) = d * d ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hd.1 (by norm_num) (by norm_num), Real.rpow_one]
  have hd2_le_d32 : d ^ 2 ≤ d ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = 3 / 2 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hd.1 (by norm_num) (by norm_num)]
    exact mul_le_of_le_one_right hd32_nn (Real.rpow_le_one hd.1 hd_le1 (by norm_num))
  have hd3_eq : d ^ 3 = (d ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast d 3, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.1]; norm_num
  have hC2_le_C1 : C2 * d ^ ((3 : ℝ) / 2) ≤ C1 * d := by
    have hd_sq : d ≤ (C1 / C2) ^ 2 / 4 := (hd.2.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hd12_sq : (d ^ ((1 : ℝ) / 2)) ^ 2 = d := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.1]; norm_num
    have hd12_le : d ^ ((1 : ℝ) / 2) ≤ C1 / C2 := le_of_not_gt fun hlt ↦ by
      linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0), sq_nonneg (C1 / C2)]
    rw [hd32_eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hd12_le (by positivity [hd.1])).trans_eq (by field_simp)
  have hK2_sq : S2 ≤ K2 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ S2)
    exact (by nlinarith [Real.sqrt_nonneg S2] : S2 ≤ (Real.sqrt S2 + 1) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2)
  have h_ell :
      C1 * d ≤ L → L = distPiNat x → τ0 = 2 * Real.cos x → deltaMu τ τ0 ≤ Cstar * d ^ 2 := by
    intro hL_ge hL_eq hτ0_eq
    rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
    · have hτ0 : |τ - τ0| ≤ 0 := by
        rcases hmode with ⟨_, _, hτ⟩ | ⟨_, _, hL_le⟩ <;> [simpa using hτ hL_ge;
          simpa using htau_small hL_le]
      rw [sub_eq_zero.mp (abs_nonpos_iff.mp hτ0), deltaMu_def, sub_self, norm_zero]; simp
    · have hτ_ell : |τ - τ0| ≤ M1 * L * d ^ 2 := by
        rcases hmode with ⟨_, _, hτ⟩ | ⟨_, hxL, _⟩
        · exact hτ hL_ge
        · exfalso; have hsh := (by linarith [mul_pos hC1 hd_pos] : 0 < x).trans_le
            (sinh_ge_self_of_nonneg hx); have := Real.cosh_sq_sub_sinh_sq x
          nlinarith [sq_pos_of_pos hsh, Real.cosh_pos x, Real.cos_le_one x]
      have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hC1 hd_pos) hL_ge
      have hL_le2 : L ≤ 2 :=
        (hL_eq ▸ (rem_mathbfL hx).2.2.2.1).trans (by linarith [Real.pi_lt_four])
      have hdisc0_lo : L ^ 2 ≤ |τ0 ^ 2 - 4| := by
        rw [hL_eq, hτ0_eq]; exact (elliptic_disc_bounds hx).1
      have hτ0_abs : |τ0| ≤ 2 := by
        rw [hτ0_eq, abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one x]
      have hpert : (2 * |τ0| + |τ - τ0|) * |τ - τ0| ≤ S1 * L * d ^ 2 := by
        have hML : M1 * L * d ^ 2 ≤ 2 * M1 :=
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.1 hd_le1)).trans
            ((mul_le_mul_of_nonneg_left hL_le2 hM1).trans_eq (mul_comm _ _))
        exact (mul_le_mul (by linarith : 2 * |τ0| + |τ - τ0| ≤ 4 + 2 * M1) hτ_ell
          (abs_nonneg _) (by positivity)).trans_eq (by dsimp [S1]; ring)
      have hS1_L2 : S1 * L * d ^ 2 ≤ L ^ 2 := by
        have hmul : d * (2 * S1 + 2) ≤ C1 :=
          (le_div_iff₀ (by positivity)).mp ((hd.2.trans (min_le_right _ _)).trans (min_le_left _ _))
        have hS1d2 : S1 * d ^ 2 ≤ L := (show S1 * d ^ 2 = (S1 * d) * d by ring) ▸
          (mul_le_mul_of_nonneg_right (by nlinarith [hmul, hd.1, show 0 ≤ S1 by positivity])
            hd.1).trans hL_ge
        nlinarith [hS1d2, hL_pos]
      exact ((deltaMu_le_div_of_disc_lo hL_pos hdisc0_lo hpert hS1_L2).trans_eq
        (by field_simp [hL_pos.ne'])).trans (mul_le_mul_of_nonneg_right
          ((by dsimp [A_ell]; linarith : S1 ≤ A_ell).trans (le_max_left _ _)) (sq_nonneg d))
  have h_sm : L ≤ C1 * d →
      (L ≤ K2 * d ^ ((3 : ℝ) / 2) → deltaMu τ τ0 ≤ A_par * d ^ ((3 : ℝ) / 2)) ∧
        (K2 * d ^ ((3 : ℝ) / 2) < L → deltaMu τ τ0 ≤ S2 * d ^ 3 / L) := by
    intro hL_le; have hτ_bd := htau_small hL_le
    have htauMax_ge2 : 2 ≤ tauMax := by dsimp [tauMax]; linarith [Real.one_le_cosh (C1 * deltaMax)]
    have hL_nn : 0 ≤ L := by rcases hmode with ⟨_, hL_eq, _⟩ | ⟨_, hL_eq, _⟩ <;>
      [exact hL_eq ▸ distPiNat_nonneg x; exact hL_eq ▸ hx]
    have hx_bd (hLx : L = x) : x ≤ C1 * deltaMax := by nlinarith [hd.2, hd0_lt, hC1]
    have hτ0_abs : |τ0| ≤ tauMax := by
      rcases hmode with ⟨hτ0_eq, _, _⟩ | ⟨hτ0_eq, hL_eq, _⟩
      · rw [hτ0_eq, abs_mul, abs_of_pos (by norm_num)]
        exact (by linarith [Real.abs_cos_le_one x] : 2 * |Real.cos x| ≤ 2).trans htauMax_ge2
      · rw [hτ0_eq, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.cosh_pos x)]
        refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (by norm_num)
        rw [abs_of_nonneg hx, abs_of_nonneg (mul_nonneg hC1.le deltaMax_pos.le)]; exact hx_bd hL_eq
    have hdisc_bds : L ^ 2 ≤ |τ0 ^ 2 - 4| ∧ |τ0 ^ 2 - 4| ≤ tauMax ^ 2 * L ^ 2 := by
      rcases hmode with ⟨hτ0_eq, hL_eq, _⟩ | ⟨hτ0_eq, hL_eq, _⟩
      · obtain ⟨hlo, hhi⟩ := elliptic_disc_bounds hx; rw [hL_eq, hτ0_eq]
        exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))⟩
      · have heq : τ0 ^ 2 - 4 = 4 * Real.sinh x ^ 2 := by
          rw [hτ0_eq]; linear_combination 4 * Real.cosh_sq_sub_sinh_sq x
        rw [abs_of_nonneg (by rw [heq]; positivity), heq]
        have h1 : L ^ 2 ≤ Real.sinh x ^ 2 :=
          pow_le_pow_left₀ hL_nn (by rw [hL_eq]; exact sinh_ge_self_of_nonneg hx) 2
        have h2 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hx)
          ((sinh_le_mul_of_le hx (hx_bd hL_eq)).trans_eq (by rw [← hL_eq])) 2
        exact ⟨by linarith [sq_nonneg L], by dsimp [tauMax]; nlinarith⟩
    have hpert2 : (2 * |τ0| + |τ - τ0|) * |τ - τ0| ≤ S2 * d ^ 3 := by
      have hMd3 : M2 * d ^ 3 ≤ M2 := mul_le_of_le_one_right hM2 (pow_le_one₀ hd.1 hd_le1)
      exact (mul_le_mul (by linarith : 2 * |τ0| + |τ - τ0| ≤ 2 * tauMax + M2) hτ_bd
        (abs_nonneg _) (by positivity)).trans_eq (by dsimp [S2]; ring)
    refine ⟨fun hLK ↦ ?_, fun hKL ↦ ?_⟩
    · have hL2 : L ^ 2 ≤ K2 ^ 2 * d ^ 3 := by
        have hp := pow_le_pow_left₀ hL_nn hLK 2; rwa [mul_pow, ← hd3_eq] at hp
      let B2 := tauMax * K2
      have h0_disc : |τ0 ^ 2 - 4| ≤ (B2 * d ^ ((3 : ℝ) / 2)) ^ 2 :=
        (hdisc_bds.2.trans (mul_le_mul_of_nonneg_left hL2 (sq_nonneg tauMax))).trans_eq
          (by rw [hd3_eq]; dsimp [B2]; ring)
      have hsq_eq : B2 * d ^ ((3 : ℝ) / 2) + Real.sqrt ((B2 * d ^ ((3 : ℝ) / 2)) ^ 2 + S2 * d ^ 3) =
          (B2 + Real.sqrt (B2 ^ 2 + S2)) * d ^ ((3 : ℝ) / 2) := by
        rw [show (B2 * d ^ ((3 : ℝ) / 2)) ^ 2 + S2 * d ^ 3 =
            (B2 ^ 2 + S2) * (d ^ ((3 : ℝ) / 2)) ^ 2 by rw [hd3_eq]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hd32_nn]; ring
      exact ((deltaMu_le_sqrt_sum (mul_nonneg (mul_nonneg (by linarith) hK2_pos.le) hd32_nn)
        h0_disc hpert2).trans_eq hsq_eq).trans
        (mul_le_mul_of_nonneg_right (by dsimp [A_par, B2]; linarith) hd32_nn)
    · have hS2_L2 : S2 * d ^ 3 ≤ L ^ 2 := by
        have hKL_sq := pow_lt_pow_left₀ hKL (by positivity) (by norm_num : 2 ≠ 0)
        rw [mul_pow, ← hd3_eq] at hKL_sq
        exact (mul_le_mul_of_nonneg_right hK2_sq (pow_nonneg hd.1 3)).trans hKL_sq.le
      exact deltaMu_le_div_of_disc_lo (lt_of_le_of_lt (by positivity) hKL) hdisc_bds.1 hpert2 hS2_L2
  have h_int : C2 * d ^ ((3 : ℝ) / 2) ≤ L → L ≤ C1 * d →
      deltaMu τ τ0 ≤ Cstar * d ^ 3 / L ∧ Cstar * d ^ 3 / L ≤ (Cstar / C2) * d ^ ((3 : ℝ) / 2) := by
    intro hL_ge hL_le
    rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
    · have hτ0 : |τ - τ0| ≤ 0 := by simpa using htau_small hL_le
      rw [sub_eq_zero.mp (abs_nonpos_iff.mp hτ0), deltaMu_def, sub_self, norm_zero]; simp
    have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hC2 (Real.rpow_pos_of_pos hd_pos _)) hL_ge
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge (K2 * d ^ ((3 : ℝ) / 2)) L with hKL | hLK
      · have hS2_C : S2 ≤ Cstar :=
          (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
        exact ((h_sm hL_le).2 hKL).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hS2_C (pow_nonneg hd.1 3)) hL_pos.le)
      · rw [le_div_iff₀ hL_pos]
        exact ((mul_le_mul ((h_sm hL_le).1 hLK) hLK hL_pos.le (by positivity)).trans_eq
          (by rw [hd3_eq]; ring)).trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
            (pow_nonneg hd.1 3))
    · rw [div_le_iff₀ hL_pos]
      exact ((show Cstar * d ^ 3 = (Cstar / C2) * d ^ ((3 : ℝ) / 2) * (C2 * d ^ ((3 : ℝ) / 2))
        by rw [hd3_eq]; field_simp).le).trans (mul_le_mul_of_nonneg_left hL_ge (by positivity))
  have h_par : L ≤ C2 * d ^ ((3 : ℝ) / 2) → deltaMu τ τ0 ≤ Cstar * d ^ ((3 : ℝ) / 2) := fun hL_le ↦
    ((h_sm (hL_le.trans hC2_le_C1)).1
      (hL_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd32_nn))).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hd32_nn)
  have hC_M : Cstar ≤ M := by dsimp [M]; linarith [le_max_left Cstar (Cstar / C2)]
  have hCC2_M : Cstar / C2 ≤ M := by dsimp [M]; linarith [le_max_right Cstar (Cstar / C2)]
  refine ⟨fun h1 h2 ↦ h_ell h1 h2.1 h2.2, h_int, h_par, ?_⟩
  rcases le_or_gt L (C1 * d) with hL_le | hL_gt
  · rcases le_or_gt L (C2 * d ^ ((3 : ℝ) / 2)) with h2 | h2
    · exact (h_par h2).trans (mul_le_mul_of_nonneg_right hC_M hd32_nn)
    · obtain ⟨hi1, hi2⟩ := h_int h2.le hL_le
      exact (hi1.trans hi2).trans (mul_le_mul_of_nonneg_right hCC2_M hd32_nn)
  · rcases hmode with ⟨hτ0_eq, hL_eq, _⟩ | ⟨_, _, hL_le⟩
    · exact ((h_ell hL_gt.le hL_eq hτ0_eq).trans (mul_le_mul_of_nonneg_left hd2_le_d32
        hCstar_pos.le)).trans (mul_le_mul_of_nonneg_right hC_M hd32_nn)
    · linarith

/-! ### Section 3: Parametric Resonance Curves (`\ref{lem:Gamkpm}`) and `T0Paper` Discrepancy -/

/-- Dimensionless oscillation phase
`\widehat{\mathcal{T}}^{(0)}(\sigma; \delta) \|\hat{\lambda}_{\AV}(\sigma; \delta)\|`. -/
noncomputable def resPhase (σ d : ℝ) : ℝ := hatT0 σ d * ‖hatLambdaAV σ d‖

/-- Polynomialized parametric resonance equation
`\mathbf{A}_+(\sigma; \delta) \mathbf{A}_-(\sigma; \delta) - 4 k^2 \hat{a}_0(\sigma; \delta)^2`.
-/
noncomputable def HResonance (k : ℕ) (σ d : ℝ) : ℝ :=
  aDeltaPlus σ d * aDeltaMinus σ d - 4 * (k : ℝ) ^ 2 * hatA0 σ d ^ 2

lemma resPhase_def (σ d : ℝ) : resPhase σ d = hatT0 σ d * ‖hatLambdaAV σ d‖ := by rfl
lemma HResonance_def (k : ℕ) (σ d : ℝ) :
    HResonance k σ d = aDeltaPlus σ d * aDeltaMinus σ d - 4 * (k : ℝ) ^ 2 * hatA0 σ d ^ 2 := by
  rfl

lemma HResonance_eq (k : ℕ) (σ d : ℝ) :
    HResonance k σ d =
      (1 + (U2_00 / 2) * d) ^ 2 * (aCirc σ ^ 2 - 4 * (k : ℝ) ^ 2 * (1 + 2 * σ) ^ 2) -
        ((5 * U2_10 / 3) * bCirc σ) ^ 2 * d ^ 2 := by
  rw [HResonance_def, aDeltaPlus_def, aDeltaMinus_def, hatA0_def]; ring

lemma hatGamma0_1_mem_Ioo : hatGamma0_1 ∈ Set.Ioo (mResonance / 2) (1 / 2) :=
  ⟨by linarith [mResonance_bounds.2, hatGamma0_1_bounds.1], by linarith [hatGamma0_1_bounds.2]⟩

lemma hatGamma0_2_mem_Ioo : hatGamma0_2 ∈ Set.Ioo (mResonance / 2) (1 / 2) :=
  ⟨by linarith [mResonance_bounds.2, hatGamma0_2_bounds.1], by linarith [hatGamma0_2_bounds.2]⟩

lemma hatGamma0_1_lt_hatGamma0_2 : hatGamma0_1 < hatGamma0_2 := by
  linarith [hatGamma0_1_bounds.2, hatGamma0_2_bounds.1]

private lemma resPhase_zero_of_eq {s : ℝ} {k : ℕ}
    (hs : s ∈ Set.Ioo (mResonance / 2) (1 / 2)) (heq : -aCirc s = 2 * (k : ℝ) * (1 + 2 * s)) :
    resPhase s 0 = (k : ℝ) * Real.pi ∧ hatT0 s 0 * ‖hatLambdaAV s 0‖ = (k : ℝ) * Real.pi ∧
      |aCirc s| = 2 * (1 + 2 * s) * (k : ℝ) := by
  have hm0 : (0 : ℝ) ≤ mResonance / 2 := by linarith [mResonance_pos]
  have ha_neg : aCirc s < 0 :=
    aCirc_mResonance_half ▸ aCirc_strictAntiOn hm0 (hm0.trans hs.1.le) hs.1
  have habs : |aCirc s| = 2 * (1 + 2 * s) * (k : ℝ) := by rw [abs_of_neg ha_neg, heq]; ring
  have h12 : 0 < 1 + 2 * s := by linarith [hs.1, hm0]
  have ha0 : hatA0 s 0 = -(1 + 2 * s) := by rw [hatA0_def]; ring
  have hm0_val : hatMcal s 0 = -((aCirc s / 4) ^ 2) := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]; ring
  have hr : resPhase s 0 = (k : ℝ) * Real.pi := by
    rw [resPhase_def, hatT0_def, norm_hatLambdaAV_eq, ha0, hm0_val, abs_neg, abs_neg,
      abs_of_pos h12, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), habs]
    field_simp [h12.ne']; ring
  exact ⟨hr, hr, habs⟩

/-- Characterization `\eqref{def:Gamma0k}` for `k = 1`. -/
theorem hatGamma0_1_resPhase :
    resPhase hatGamma0_1 0 = 1 * Real.pi ∧
      hatT0 hatGamma0_1 0 * ‖hatLambdaAV hatGamma0_1 0‖ = 1 * Real.pi ∧
      |aCirc hatGamma0_1| = 2 * (1 + 2 * hatGamma0_1) * 1 := by
  simpa using resPhase_zero_of_eq (k := 1) hatGamma0_1_mem_Ioo
    (by rw [aCirc_def]; norm_num; linear_combination hatGamma0_1_eq)

/-- Characterization `\eqref{def:Gamma0k}` for `k = 2`. -/
theorem hatGamma0_2_resPhase :
    resPhase hatGamma0_2 0 = 2 * Real.pi ∧
      hatT0 hatGamma0_2 0 * ‖hatLambdaAV hatGamma0_2 0‖ = 2 * Real.pi ∧
      |aCirc hatGamma0_2| = 2 * (1 + 2 * hatGamma0_2) * 2 := by
  simpa using resPhase_zero_of_eq (k := 2) hatGamma0_2_mem_Ioo
    (by rw [aCirc_def]; norm_num; linear_combination hatGamma0_2_eq)

private lemma hatMcal_nonpos_right {d σ : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hσ : σ ∈ Set.Icc (hatGammaPlus d) (1 / 2)) :
    hatMcal σ d ≤ 0 ∧ (hatGammaPlus d < σ → hatMcal σ d < 0) := by
  have hgp := tildeSigmaPlus_mem_Icc hd
  have hm0 : 0 ≤ hatGammaPlus d := (by linarith [mResonance_pos] : 0 ≤ mResonance / 2).trans hgp.1
  have hgp_le : hatGammaPlus d ≤ 1 / 2 := hgp.2.trans (by norm_num)
  have hp0 : aDeltaPlus (hatGammaPlus d) d = 0 := by
    rw [hatGammaPlus_def]; exact (tildeSigmaPlus_spec hd).2
  have hap_le : aDeltaPlus σ d ≤ 0 := by
    linarith [(aDeltaPlus_strictAntiOn hd.1).antitoneOn ⟨hm0, hgp_le⟩ ⟨hm0.trans hσ.1, hσ.2⟩ hσ.1]
  have ham_le : aDeltaMinus σ d ≤ 0 := by
    rcases eq_or_lt_of_le (hgp.1.trans hσ.1) with heq | hlt
    · rw [← heq, aDeltaMinus_def, aCirc_mResonance_half, zero_mul, zero_sub]
      have := bCirc_nonneg (mResonance / 2) (by linarith [mResonance_pos]); have := U2_10_pos
      nlinarith [mul_nonneg hd.1 ‹0 ≤ bCirc (mResonance / 2)›]
    · exact (aDeltaMinus_neg_of_Ioc hd.1 ⟨hlt, hσ.2⟩).le
  refine ⟨by rw [hatMcal_def]; nlinarith, fun hgt ↦ ?_⟩
  have hap_lt := aDeltaPlus_strictAntiOn hd.1 ⟨hm0, hgp_le⟩ ⟨hm0.trans hσ.1, hσ.2⟩ hgt
  have ham_lt := aDeltaMinus_neg_of_Ioc hd.1 ⟨hgp.1.trans_lt hgt, hσ.2⟩
  rw [hatMcal_def]; nlinarith [hp0, hap_lt, ham_lt]

lemma resPhase_hatGammaPlus {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    resPhase (hatGammaPlus d) d = 0 := by
  rw [resPhase_def, norm_hatLambdaAV_eq, show hatMcal (hatGammaPlus d) d = 0 by
    rw [hatMcal_def, hatGammaPlus_def, (tildeSigmaPlus_spec hd).2, mul_zero, zero_mul],
    abs_zero, Real.sqrt_zero, mul_zero]

lemma resPhase_half {d : ℝ} (hd : 0 ≤ d) : resPhase (1 / 2 : ℝ) d = 3 * Real.pi := by
  have ha : aCirc (1 / 2 : ℝ) = -12 := by rw [aCirc_def]; norm_num
  have hb : bCirc (1 / 2 : ℝ) = 0 := by rw [bCirc_def]; norm_num
  have hU0 := U2_00_pos; have hf : 0 < 1 + (U2_00 / 2) * d := by positivity
  have ha0 : |hatA0 (1 / 2 : ℝ) d| = 2 * (1 + (U2_00 / 2) * d) := by
    rw [hatA0_def, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_pos (by linarith : 0 < 1 + d * U2_00 / 2)]; ring
  have hm_eq : hatMcal (1 / 2 : ℝ) d = -((3 * (1 + (U2_00 / 2) * d)) ^ 2) := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def, ha, hb]; ring
  rw [resPhase_def, hatT0_def, norm_hatLambdaAV_eq, ha0, hm_eq, abs_neg,
    abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]; field_simp [hf.ne']

private lemma continuousOn_resPhase {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    ContinuousOn (fun σ ↦ resPhase σ d) (Set.Icc (hatGammaPlus d) (1 / 2)) := by
  have hm0 : 0 ≤ hatGammaPlus d :=
    (by linarith [mResonance_pos] : 0 ≤ mResonance / 2).trans (tildeSigmaPlus_mem_Icc hd).1
  have hcont_m : ContinuousOn (fun σ ↦ hatMcal σ d) (Set.Icc (hatGammaPlus d) (1 / 2)) := by
    simp_rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def, aCirc_def, bCirc_def]; fun_prop
  have hcont_t : ContinuousOn (fun σ ↦ hatT0 σ d) (Set.Icc (hatGammaPlus d) (1 / 2)) := by
    simp_rw [hatT0_def]; refine continuousOn_const.div ?_ (fun σ hσ ↦ abs_ne_zero.mpr
      (hatA0_ne_zero (hm0.trans hσ.1) hd.1))
    simp_rw [hatA0_def]; fun_prop
  exact (hcont_t.mul hcont_m.abs.sqrt).congr fun σ _ ↦ by
    dsimp; rw [resPhase_def, norm_hatLambdaAV_eq]

private lemma strictMonoOn_resPhase {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    StrictMonoOn (fun σ ↦ resPhase σ d) (Set.Icc (hatGammaPlus d) (1 / 2)) := by
  intro x hx y hy hxy
  have hgp := tildeSigmaPlus_mem_Icc hd
  have hm0 : 0 ≤ hatGammaPlus d := (by linarith [mResonance_pos] : 0 ≤ mResonance / 2).trans hgp.1
  have hx0 : 0 ≤ x := hm0.trans hx.1; have hy0 : 0 ≤ y := hx0.trans hxy.le
  have hres_sq : ∀ σ ∈ Set.Icc (hatGammaPlus d) (1 / 2),
      resPhase σ d ^ 2 = (Real.pi ^ 2 / 4) * ((-aCirc σ / (1 + 2 * σ)) ^ 2 -
        (((5 * U2_10 / 3) * d) / (1 + (U2_00 / 2) * d)) ^ 2 *
          (((2 * σ + 3) / (1 + 2 * σ)) ^ 2 * (3 - 4 * σ - 4 * σ ^ 2))) := by
    intro σ hσ
    have hb2 : bCirc σ ^ 2 = (2 * σ + 3) ^ 2 * (3 - 4 * σ - 4 * σ ^ 2) := by
      rw [bCirc_def, mul_pow, Real.sq_sqrt (by nlinarith [hσ.2, hm0.trans hσ.1])]
    set u := 1 + (U2_00 / 2) * d
    have hu : u ≠ 0 := by have := U2_00_pos; positivity [hd.1]
    have hv : 1 + 2 * σ ≠ 0 := by linarith [hm0.trans hσ.1]
    have hid : (aCirc σ * u + 5 * U2_10 / 3 * d * bCirc σ) *
        (aCirc σ * u - 5 * U2_10 / 3 * d * bCirc σ) =
        aCirc σ ^ 2 * u ^ 2 - (5 * U2_10 / 3 * d) ^ 2 * bCirc σ ^ 2 := by ring
    rw [resPhase_def, mul_pow, hatT0_def, div_pow, sq_abs, norm_hatLambdaAV_eq,
      Real.sq_sqrt (abs_nonneg _), abs_of_nonpos (hatMcal_nonpos_right hd hσ).1, hatMcal_def,
      aDeltaPlus_def, aDeltaMinus_def, hatA0_def,
      show 1 + d * U2_00 / 2 = u by dsimp [u]; ring, mul_assoc (-(1 / 16 : ℝ)), hid, hb2]
    field_simp [hu, hv]; ring
  have hax_nn : 0 ≤ -aCirc x := by
    have hle := aCirc_strictAntiOn.antitoneOn
      (Set.mem_Ici.mpr (by linarith [mResonance_pos])) (Set.mem_Ici.mpr hx0) (hgp.1.trans hx.1)
    linarith [aCirc_mResonance_half]
  have hqA_lt : -aCirc x / (1 + 2 * x) < -aCirc y / (1 + 2 * y) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith), ← sub_pos, aCirc_def, aCirc_def,
      show -(1 - 16 * y - 20 * y ^ 2) * (1 + 2 * x) - -(1 - 16 * x - 20 * x ^ 2) * (1 + 2 * y) =
        (y - x) * (40 * x * y + 20 * (x + y) + 18) by ring]
    exact mul_pos (sub_pos.mpr hxy) (by nlinarith [hx0, hy0])
  have hqA_sq := pow_lt_pow_left₀ hqA_lt (div_nonneg hax_nn (by linarith)) (by norm_num : 2 ≠ 0)
  have hrat_sq := pow_lt_pow_left₀
    ((div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith : (2 * y + 3) * (1 + 2 * x) <
      (2 * x + 3) * (1 + 2 * y))) (by positivity) (by norm_num : 2 ≠ 0)
  have hB_le := mul_le_mul hrat_sq.le (by nlinarith : 3 - 4 * y - 4 * y ^ 2 ≤ 3 - 4 * x - 4 * x ^ 2)
    (by nlinarith [hy.2, hy0] : 0 ≤ 3 - 4 * y - 4 * y ^ 2) (by positivity)
  have hB_mul := mul_le_mul_of_nonneg_left hB_le
    (sq_nonneg (((5 * U2_10 / 3) * d) / (1 + (U2_00 / 2) * d)))
  refine lt_of_pow_lt_pow_left₀ 2 ?_
    (by rw [hres_sq x hx, hres_sq y hy]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
  dsimp only; rw [resPhase_def]; exact mul_nonneg (hatT0_pos hy0 hd.1).le (norm_nonneg _)

/-- Existence and uniqueness of the low-order parametric resonance root in
`(\hat{\Gamma}_+(\delta), 1/2)` for `k \in \{1, 2\}` and `\delta \in [0, \delta_{\max}]`. -/
lemma exists_unique_resPhase_eq {k : ℕ} (hk : k = 1 ∨ k = 2) {d : ℝ}
    (hd : d ∈ Set.Icc 0 deltaMax) :
    ∃! σ, σ ∈ Set.Ioo (hatGammaPlus d) (1 / 2) ∧ resPhase σ d = (k : ℝ) * Real.pi := by
  have hgp_le : hatGammaPlus d ≤ 1 / 2 := (tildeSigmaPlus_mem_Icc hd).2.trans (by norm_num)
  have hk12 : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hk_mem : (k : ℝ) * Real.pi ∈ Set.Icc (resPhase (hatGammaPlus d) d) (resPhase (1 / 2) d) := by
    rw [resPhase_hatGammaPlus hd, resPhase_half hd.1]
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨σ, hσ, hfeq⟩ := intermediate_value_Icc hgp_le (continuousOn_resPhase hd) hk_mem
  dsimp only at hfeq
  have hne1 : σ ≠ hatGammaPlus d := fun h ↦ by
    rw [h, resPhase_hatGammaPlus hd] at hfeq; nlinarith [Real.pi_pos]
  have hne2 : σ ≠ 1 / 2 := fun h ↦ by rw [h, resPhase_half hd.1] at hfeq; nlinarith [Real.pi_pos]
  exact ⟨σ, ⟨⟨lt_of_le_of_ne hσ.1 (Ne.symm hne1), lt_of_le_of_ne hσ.2 hne2⟩, hfeq⟩,
    fun t ⟨ht, hft⟩ ↦ (strictMonoOn_resPhase hd).injOn ⟨ht.1.le, ht.2.le⟩ hσ (hft.trans hfeq.symm)⟩

/-- Dimensionless `k`-th parametric resonance curve `\widehat{\Gamma}^{(k)}(\delta)` for
`k \in \{1, 2\}` and `\delta \in [0, \delta_{\max}]`. -/
noncomputable def hatGammaRes (k : ℕ) (d : ℝ) : ℝ :=
  @dite ℝ ((k = 1 ∨ k = 2) ∧ d ∈ Set.Icc 0 deltaMax) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_resPhase_eq h.1 h.2).exists) (fun _ ↦ 1 / 2)

/-- Dimensional `k`-th parametric resonance curve `\Gamma^{(k)}(L) = L \widehat{\Gamma}^{(k)}
(\delta(L))`. -/
noncomputable def GammaRes (k : ℕ) (L : ℝ) : ℝ := L * hatGammaRes k (delta L)

lemma hatGammaRes_def (k : ℕ) (d : ℝ) :
    hatGammaRes k d =
      @dite ℝ ((k = 1 ∨ k = 2) ∧ d ∈ Set.Icc 0 deltaMax) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_unique_resPhase_eq h.1 h.2).exists) (fun _ ↦ 1 / 2) := by
  rfl

lemma GammaRes_def (k : ℕ) (L : ℝ) : GammaRes k L = L * hatGammaRes k (delta L) := by rfl

lemma hatGammaRes_mem_Ioo {k : ℕ} (hk : k = 1 ∨ k = 2) {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    hatGammaRes k d ∈ Set.Ioo (hatGammaPlus d) (1 / 2) := by
  rw [hatGammaRes_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_unique_resPhase_eq h.1 h.2).exists).1
  · exact absurd ⟨hk, hd⟩ h

lemma hatGammaRes_resPhase {k : ℕ} (hk : k = 1 ∨ k = 2) {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    resPhase (hatGammaRes k d) d = (k : ℝ) * Real.pi := by
  rw [hatGammaRes_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_unique_resPhase_eq h.1 h.2).exists).2
  · exact absurd ⟨hk, hd⟩ h

lemma hatGammaRes_eq_iff {k : ℕ} (hk : k = 1 ∨ k = 2) {d σ : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hσ : σ ∈ Set.Ioo (hatGammaPlus d) (1 / 2)) :
    resPhase σ d = (k : ℝ) * Real.pi ↔ σ = hatGammaRes k d :=
  ⟨fun h ↦ (exists_unique_resPhase_eq hk hd).unique ⟨hσ, h⟩
      ⟨hatGammaRes_mem_Ioo hk hd, hatGammaRes_resPhase hk hd⟩,
    fun h ↦ h ▸ hatGammaRes_resPhase hk hd⟩

private lemma hatGammaPlus_zero : hatGammaPlus 0 = mResonance / 2 := by
  rw [hatGammaPlus_def, tildeSigmaPlus_zero]

lemma hatGammaRes_zero_one : hatGammaRes 1 0 = hatGamma0_1 :=
  ((hatGammaRes_eq_iff (Or.inl rfl) ⟨le_rfl, deltaMax_pos.le⟩
    (hatGammaPlus_zero ▸ hatGamma0_1_mem_Ioo)).mp (by simpa using hatGamma0_1_resPhase.1)).symm

lemma hatGammaRes_zero_two : hatGammaRes 2 0 = hatGamma0_2 :=
  ((hatGammaRes_eq_iff (Or.inr rfl) ⟨le_rfl, deltaMax_pos.le⟩
    (hatGammaPlus_zero ▸ hatGamma0_2_mem_Ioo)).mp (by simpa using hatGamma0_2_resPhase.1)).symm

lemma hatGammaRes_one_lt_two {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    hatGammaRes 1 d < hatGammaRes 2 d := by
  by_contra hle; push Not at hle
  have h1 := hatGammaRes_mem_Ioo (Or.inl rfl) hd; have h2 := hatGammaRes_mem_Ioo (Or.inr rfl) hd
  have hle' := (strictMonoOn_resPhase hd).monotoneOn ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩ hle
  rw [hatGammaRes_resPhase (Or.inr rfl) hd, hatGammaRes_resPhase (Or.inl rfl) hd] at hle'
  norm_num at hle'; linarith [Real.pi_pos]

private lemma resPhase_eq_pi_mul_iff_HResonance {k : ℕ} {d σ : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hσ : σ ∈ Set.Icc (hatGammaPlus d) (1 / 2)) :
    resPhase σ d = (k : ℝ) * Real.pi ↔ HResonance k σ d = 0 := by
  have hσ0 : 0 ≤ σ :=
    ((by linarith [mResonance_pos] : 0 ≤ mResonance / 2).trans (tildeSigmaPlus_mem_Icc hd).1).trans
      hσ.1
  have ha_ne := hatA0_ne_zero hσ0 hd.1
  have hdiff : resPhase σ d ^ 2 - ((k : ℝ) * Real.pi) ^ 2 =
      (Real.pi ^ 2 / (4 * hatA0 σ d ^ 2)) * HResonance k σ d := by
    rw [resPhase_def, mul_pow, hatT0_def, div_pow, sq_abs, norm_hatLambdaAV_eq,
      Real.sq_sqrt (abs_nonneg _), abs_of_nonpos (hatMcal_nonpos_right hd hσ).1, hatMcal_def,
      HResonance_def]
    field_simp [ha_ne]; ring
  have hfac_pos : 0 < Real.pi ^ 2 / (4 * hatA0 σ d ^ 2) := by positivity
  have hsq_eq :
      resPhase σ d = (k : ℝ) * Real.pi ↔ resPhase σ d ^ 2 = ((k : ℝ) * Real.pi) ^ 2 :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ (sq_eq_sq₀ (by
      rw [resPhase_def]; exact mul_nonneg (hatT0_pos hσ0 hd.1).le (norm_nonneg _))
      (by positivity)).mp h⟩
  rw [hsq_eq, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hfac_pos.ne']

private lemma hatGammaRes_sub_bound {k : ℕ} (hk : k = 1 ∨ k = 2) {s0 : ℝ} (hs0_lo : 0.18 < s0)
    (hs0_eq : 20 * s0 ^ 2 + (16 - 4 * (k : ℝ)) * s0 - (2 * (k : ℝ) + 1) = 0)
    {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) : |hatGammaRes k d - s0| ≤ 2 * d ^ 2 := by
  set s := hatGammaRes k d; have hs := hatGammaRes_mem_Ioo hk hd
  have hm0 : (0 : ℝ) ≤ mResonance / 2 := by linarith [mResonance_pos]
  have hs0_nn : 0 ≤ s := (hm0.trans (tildeSigmaPlus_mem_Icc hd).1).trans hs.1.le
  have ha_neg : aCirc s < 0 := aCirc_mResonance_half ▸
    aCirc_strictAntiOn hm0 hs0_nn ((tildeSigmaPlus_mem_Icc hd).1.trans_lt hs.1)
  have hb_lt6 : bCirc s < 6 := by
    have hsq3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hb0 : bCirc 0 < 6 := by rw [bCirc_def]; norm_num; linarith
    linarith [bCirc_strictAntiOn.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hs0_nn, hs.2.le⟩ hs0_nn]
  have hU1_lt : 5 * U2_10 / 3 < 1 := by rw [U2_10_def]; norm_num
  have hU1_pos : 0 < 5 * U2_10 / 3 := by rw [U2_10_def]; positivity
  have hU0_pos := U2_00_pos; have hb_nn := bCirc_nonneg s (by linarith)
  have hrhs_le : ((5 * U2_10 / 3) * bCirc s) ^ 2 ≤ 36 :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith : (5 * U2_10 / 3) * bCirc s ≤ 6) 2).trans_eq
      (by norm_num)
  have hf_ge : 1 ≤ (1 + (U2_00 / 2) * d) ^ 2 :=
    (pow_le_pow_left₀ zero_le_one (by nlinarith [hd.1]) 2).trans_eq' (one_pow 2)
  have hH := (resPhase_eq_pi_mul_iff_HResonance hd ⟨hs.1.le, hs.2.le⟩).mp
    (hatGammaRes_resPhase hk hd)
  rw [HResonance_eq, sub_eq_zero] at hH
  have hk_bds : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hfac : aCirc s ^ 2 - 4 * (k : ℝ) ^ 2 * (1 + 2 * s) ^ 2 =
      (-aCirc s + 2 * (k : ℝ) * (1 + 2 * s)) *
        (20 * (s + s0) + (16 - 4 * (k : ℝ))) * (s - s0) := by
    rw [aCirc_def]
    have hquad_id : (1 - 16 * s - 20 * s ^ 2) ^ 2 - 4 * (k : ℝ) ^ 2 * (1 + 2 * s) ^ 2 =
        (-(1 - 16 * s - 20 * s ^ 2) + 2 * (k : ℝ) * (1 + 2 * s)) *
          ((20 * (s + s0) + (16 - 4 * (k : ℝ))) * (s - s0) +
            (20 * s0 ^ 2 + (16 - 4 * (k : ℝ)) * s0 - (2 * (k : ℝ) + 1))) := by ring
    rw [hquad_id, hs0_eq, add_zero, ← mul_assoc]
  set Q := (-aCirc s + 2 * (k : ℝ) * (1 + 2 * s)) * (20 * (s + s0) + (16 - 4 * (k : ℝ)))
  have hQ18 : 18 ≤ Q := by
    dsimp [Q]; have h1 : 2 ≤ -aCirc s + 2 * (k : ℝ) * (1 + 2 * s) := by nlinarith [hk_bds.1, hs0_nn]
    nlinarith [show 9 ≤ 20 * (s + s0) + (16 - 4 * (k : ℝ)) by linarith]
  set P := (1 + (U2_00 / 2) * d) ^ 2 * Q
  have hP18 : 18 ≤ P := by dsimp [P]; nlinarith
  have hPeq : P * (s - s0) = ((5 * U2_10 / 3) * bCirc s) ^ 2 * d ^ 2 := by
    dsimp [P, Q]; rw [← hH, hfac]; ring
  have habs : 18 * |s - s0| ≤ 36 * d ^ 2 :=
    calc 18 * |s - s0| ≤ P * |s - s0| := mul_le_mul_of_nonneg_right hP18 (abs_nonneg _)
      _ = |P * (s - s0)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < P)]
      _ = ((5 * U2_10 / 3) * bCirc s) ^ 2 * d ^ 2 := by rw [hPeq, abs_of_nonneg (by positivity)]
      _ ≤ 36 * d ^ 2 := mul_le_mul_of_nonneg_right hrhs_le (sq_nonneg d)
  linarith

/-- Uniform quadratic closeness `|\widehat{\Gamma}^{(k)}(\delta) - \widehat{\Gamma}_0^{(k)}|
\le 2 \delta^2` on `[0, \delta_{\max}]` (`k = 1, 2`). -/
theorem hatGammaRes_sub_hatGamma0_le :
    ∀ d ∈ Set.Icc 0 deltaMax,
      |hatGammaRes 1 d - hatGamma0_1| ≤ 2 * d ^ 2 ∧
        |hatGammaRes 2 d - hatGamma0_2| ≤ 2 * d ^ 2 := fun d hd ↦
  ⟨hatGammaRes_sub_bound (Or.inl rfl) (by linarith [hatGamma0_1_bounds.1])
      (by norm_num; exact hatGamma0_1_eq) hd,
    hatGammaRes_sub_bound (Or.inr rfl) (by linarith [hatGamma0_2_bounds.1])
      (by norm_num; exact hatGamma0_2_eq) hd⟩

private lemma exp_I_mul_ofReal_re_im (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ ∧
      (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private lemma exp_I_mul_pi_val : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  apply Complex.ext <;>
    simp [(exp_I_mul_ofReal_re_im Real.pi).1, (exp_I_mul_ofReal_re_im Real.pi).2]

private lemma exp_I_mul_two_pi_val : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  apply Complex.ext
  · rw [(exp_I_mul_ofReal_re_im (2 * Real.pi)).1, Real.cos_two_pi, Complex.one_re]
  · rw [(exp_I_mul_ofReal_re_im (2 * Real.pi)).2, Real.sin_two_pi, Complex.one_im]

private lemma exp_I_mul_eq_one_or_neg_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h3 : θ < 3 * Real.pi) :
    (Complex.exp (Complex.I * (θ : ℂ)) = 1 ↔ θ = 2 * Real.pi) ∧
      (Complex.exp (Complex.I * (θ : ℂ)) = -1 ↔ θ = Real.pi) := by
  have him_eq := (exp_I_mul_ofReal_re_im θ).2
  have hsin0 : Real.sin θ = 0 → θ = Real.pi ∨ θ = 2 * Real.pi := fun hs ↦ by
    rcases lt_trichotomy θ Real.pi with h1 | rfl | h1
    · linarith [Real.sin_pos_of_pos_of_lt_pi h0 h1]
    · exact Or.inl rfl
    · rcases lt_trichotomy θ (2 * Real.pi) with h2 | rfl | h2
      · have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith)
        have hsin := Real.sin_add_pi (θ - Real.pi); rw [sub_add_cancel] at hsin; linarith
      · exact Or.inr rfl
      · have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2) (by linarith)
        have hsin := Real.sin_add_two_pi (θ - 2 * Real.pi); rw [sub_add_cancel] at hsin; linarith
  refine ⟨⟨fun he ↦ ?_, fun h ↦ h ▸ exp_I_mul_two_pi_val⟩,
    ⟨fun he ↦ ?_, fun h ↦ h ▸ exp_I_mul_pi_val⟩⟩ <;>
  · have him := congr_arg Complex.im he; rw [him_eq] at him
    rcases hsin0 (by simpa using him) with rfl | rfl <;>
      first | rfl | (rw [exp_I_mul_pi_val] at he; norm_num at he) |
        (rw [exp_I_mul_two_pi_val] at he; norm_num at he)

private lemma muCP0True_eq_exp_I_resPhase {Γ L : ℝ} (hL : L ≠ 0)
    (hm : hatMcal (Γ / L) (delta L) < 0) :
    muCP0True Γ L = Complex.exp (Complex.I * (resPhase (Γ / L) (delta L) : ℂ)) := by
  have hlam : hatLambdaAV (Γ / L) (delta L) =
      Complex.I * (‖hatLambdaAV (Γ / L) (delta L)‖ : ℂ) := by
    rw [norm_hatLambdaAV_eq, abs_of_neg hm, hatLambdaAV_def]; split_ifs with h <;> [linarith; rfl]
  rw [muCP0True_eq_hat hL, hlam, show (hatT0 (Γ / L) (delta L) : ℂ) *
      (Complex.I * (‖hatLambdaAV (Γ / L) (delta L)‖ : ℂ)) =
    Complex.I * (resPhase (Γ / L) (delta L) : ℂ) by rw [resPhase_def, Complex.ofReal_mul]; ring]

/-- Exact evaluation `\mu_{\CP}^{(0)}(\Gamma^{(1)}(L); L) = -1` and
`\mu_{\CP}^{(0)}(\Gamma^{(2)}(L); L) = 1` for all `L \in (0, L_{\max}]`. -/
theorem muCP0True_GammaRes {k : ℕ} (hk : k = 1 ∨ k = 2) {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    muCP0True (GammaRes k L) L = (-1 : ℂ) ^ k := by
  have hd := delta_pos_and_le_deltaMax hL
  have hcc : delta L ∈ Set.Icc 0 deltaMax := ⟨hd.1.le, hd.2⟩
  have hmem := hatGammaRes_mem_Ioo hk hcc
  have hm_res : hatMcal (GammaRes k L / L) (delta L) < 0 := by
    rw [GammaRes_def, mul_div_cancel_left₀ _ hL.1.ne']
    exact (hatMcal_nonpos_right hcc ⟨hmem.1.le, hmem.2.le⟩).2 hmem.1
  rw [muCP0True_eq_exp_I_resPhase hL.1.ne' hm_res, GammaRes_def,
    mul_div_cancel_left₀ _ hL.1.ne', hatGammaRes_resPhase hk hcc]
  rcases hk with rfl | rfl
  · simpa using exp_I_mul_pi_val
  · simpa [show ((2 : ℕ) : ℝ) * Real.pi = 2 * Real.pi by norm_num] using exp_I_mul_two_pi_val

private lemma resPhase_lt_pi_of_lt_GammaMinus {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (h0 : 0 < Γ) (hlt : Γ < GammaMinus L) :
    hatMcal (Γ / L) (delta L) < 0 ∧
      0 < resPhase (Γ / L) (delta L) ∧ resPhase (Γ / L) (delta L) < Real.pi := by
  have hd := delta_pos_and_le_deltaMax hL
  have hcc : delta L ∈ Set.Icc 0 deltaMax := ⟨hd.1.le, hd.2⟩
  set s := Γ / L; have hs0 : 0 < s := div_pos h0 hL.1
  have hdet := (originJac_det_pos_of_center hL (Or.inl ⟨h0, hlt⟩)).1
  rw [originJac_det_eq_neg_Mcal hL.1, Mcal_eq_hatMcal hL.1.ne'] at hdet
  have hm_neg : hatMcal s (delta L) < 0 := by
    nlinarith [show 0 < 9 * rho0 ^ 2 / (16 * L ^ 14) by positivity [rho0_pos, hL.1]]
  have hr_pos : 0 < resPhase s (delta L) := by
    rw [resPhase_def, norm_hatLambdaAV_eq]
    exact mul_pos (hatT0_pos hs0.le hd.1.le) (Real.sqrt_pos.mpr (abs_pos.mpr hm_neg.ne))
  have hs_lt_m : s < mResonance / 2 := by
    have h1 := div_lt_div_of_pos_right hlt hL.1
    rw [GammaMinus_div_eq hL.1.ne', hatGammaMinus_def] at h1
    exact h1.trans_le (tildeSigmaMinus_mem_Icc hcc).2
  have ha_pos : 0 < aCirc s := aCirc_mResonance_half ▸ aCirc_strictAntiOn
    (Set.mem_Ici.mpr hs0.le) (Set.mem_Ici.mpr (by linarith [mResonance_pos])) hs_lt_m
  have ha_lt1 : aCirc s < 1 := (aCirc_strictAntiOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hs0.le) hs0).trans_eq (by rw [aCirc_def]; norm_num)
  have hf_pos : 0 < 1 + delta L * U2_00 / 2 := by have := U2_00_pos; positivity [hd.1]
  have hm_le : -hatMcal s (delta L) ≤ ((1 + delta L * U2_00 / 2) * aCirc s / 4) ^ 2 := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]
    nlinarith [sq_nonneg ((5 * U2_10 / 3) * delta L * bCirc s)]
  have hnorm_le : ‖hatLambdaAV s (delta L)‖ ≤ (1 + delta L * U2_00 / 2) * aCirc s / 4 := by
    rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg]
    exact (Real.sqrt_le_sqrt hm_le).trans_eq (Real.sqrt_sq (by positivity))
  have ha0 : |hatA0 s (delta L)| = (1 + 2 * s) * (1 + delta L * U2_00 / 2) := by
    rw [hatA0_def, abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_pos hf_pos]
  refine ⟨hm_neg, hr_pos, ?_⟩
  rw [resPhase_def, hatT0_def, ha0]
  calc (2 * Real.pi / ((1 + 2 * s) * (1 + delta L * U2_00 / 2))) * ‖hatLambdaAV s (delta L)‖
      ≤ (2 * Real.pi / ((1 + 2 * s) * (1 + delta L * U2_00 / 2))) *
          ((1 + delta L * U2_00 / 2) * aCirc s / 4) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = (Real.pi / (2 * (1 + 2 * s))) * aCirc s := by
        field_simp [hf_pos.ne', (by linarith : 1 + 2 * s ≠ 0),
          (by linarith : 2 + delta L * U2_00 ≠ 0)]; ring
    _ < (Real.pi / 2) * 1 := mul_lt_mul (div_lt_div_of_pos_left Real.pi_pos (by norm_num)
        (by linarith)) ha_lt1.le ha_pos (by positivity)
    _ < Real.pi := by linarith [Real.pi_pos]

/-- Exact classification of `\mu_{\CP}^{(0)}(\Gamma; L) = \pm 1` on `(0, L/2)` for
`L \in (0, L_{\max}]`. -/
theorem muCP0True_eq_pm_one_iff {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo 0 (L / 2)) :
    (muCP0True Γ L = 1 ∨ muCP0True Γ L = -1) ↔
      Γ = GammaMinus L ∨ Γ = GammaPlus L ∨ Γ = GammaRes 1 L ∨ Γ = GammaRes 2 L := by
  have hd := delta_pos_and_le_deltaMax hL
  have hcc : delta L ∈ Set.Icc 0 deltaMax := ⟨hd.1.le, hd.2⟩
  set s := Γ / L; have hs : s ∈ Set.Ioo 0 (1 / 2) :=
    ⟨div_pos hΓ.1 hL.1, (div_lt_iff₀ hL.1).mpr (by linarith [hΓ.2])⟩
  constructor
  · intro hpm
    rcases lt_trichotomy Γ (GammaMinus L) with hlt | rfl | hgt
    · exfalso; obtain ⟨hm_neg, hr_pos, hr_lt_pi⟩ := resPhase_lt_pi_of_lt_GammaMinus hL hΓ.1 hlt
      have him_pos : 0 < (muCP0True Γ L).im := by
        rw [muCP0True_eq_exp_I_resPhase hL.1.ne' hm_neg, (exp_I_mul_ofReal_re_im _).2]
        exact Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt_pi
      rcases hpm with h1 | h1 <;> rw [h1] at him_pos <;> norm_num at him_pos
    · exact Or.inl rfl
    · rcases lt_trichotomy Γ (GammaPlus L) with hlt2 | rfl | hgt2
      · exfalso; have hlam := lambdaAV_saddle_pos hL ⟨hgt, hlt2⟩
        have hT_pos : 0 < T0True Γ L :=
          mul_pos (by positivity [rho0_pos, hL.1]) (hatT0_pos hs.1.le hd.1.le)
        have hz : (T0True Γ L : ℂ) * lambdaAV Γ L =
            ((T0True Γ L * (lambdaAV Γ L).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hlam.1]
        rw [muCP0True_def, hz, ← Complex.ofReal_exp] at hpm
        have hexp : 1 < Real.exp (T0True Γ L * (lambdaAV Γ L).re) :=
          Real.one_lt_exp_iff.mpr (mul_pos hT_pos hlam.2)
        rcases hpm with h1 | h1 <;> [have hre := congr_arg Complex.re h1;
          have hre := congr_arg Complex.re h1] <;>
          simp only [Complex.ofReal_re, Complex.one_re, Complex.neg_re] at hre <;> linarith
      · exact Or.inr (Or.inl rfl)
      · have hs_gp : hatGammaPlus (delta L) < s := by
          have := div_lt_div_of_pos_right hgt2 hL.1; rwa [GammaPlus_div_eq hL.1.ne'] at this
        have hm_neg := (hatMcal_nonpos_right hcc ⟨hs_gp.le, hs.2.le⟩).2 hs_gp
        have hgp_le : hatGammaPlus (delta L) ≤ 1 / 2 :=
          (tildeSigmaPlus_mem_Icc hcc).2.trans (by norm_num)
        have hr_lo : 0 < resPhase s (delta L) := (resPhase_hatGammaPlus hcc) ▸
          strictMonoOn_resPhase hcc ⟨le_rfl, hgp_le⟩ ⟨hs_gp.le, hs.2.le⟩ hs_gp
        have hr_hi : resPhase s (delta L) < 3 * Real.pi := (resPhase_half hcc.1) ▸
          strictMonoOn_resPhase hcc ⟨hs_gp.le, hs.2.le⟩ ⟨hgp_le, le_rfl⟩ hs.2
        have hiff := exp_I_mul_eq_one_or_neg_one_of_Ioo hr_lo hr_hi
        rw [muCP0True_eq_exp_I_resPhase hL.1.ne' hm_neg] at hpm
        rcases hpm with h1 | h1
        · exact Or.inr (Or.inr (Or.inr (by rw [GammaRes_def, ← (hatGammaRes_eq_iff (Or.inr rfl) hcc
            ⟨hs_gp, hs.2⟩).mp (by simpa using hiff.1.mp h1)]; dsimp [s]; field_simp [hL.1.ne'])))
        · exact Or.inr (Or.inr (Or.inl (by rw [GammaRes_def, ← (hatGammaRes_eq_iff (Or.inl rfl) hcc
            ⟨hs_gp, hs.2⟩).mp (by simpa using hiff.2.mp h1)]; dsimp [s]; field_simp [hL.1.ne'])))
  · rintro (rfl | rfl | rfl | rfl) <;> first
      | exact Or.inl (by rw [muCP0True_def, lambdaAV_parabolic_zero hL (by tauto), mul_zero,
          Complex.exp_zero])
      | exact Or.inr (by simpa using muCP0True_GammaRes (Or.inl rfl) hL)
      | exact Or.inl (by simpa using muCP0True_GammaRes (Or.inr rfl) hL)

/-- Existence, `O(\delta^2)` closeness to `\widehat{\Gamma}_0^{(k)}`, and exact `\pm 1`
characterization of the parametric resonance curves `\Gamma^{(1)}(L), \Gamma^{(2)}(L)`
(Lemma `\ref{lem:Gamkpm}`). -/
theorem lem_Gamkpm :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ M > 0,
      (∀ d ∈ Set.Icc 0 d0,
        hatGammaRes 1 d ∈ Set.Ioo (hatGammaPlus d) (1 / 2) ∧
        hatGammaRes 2 d ∈ Set.Ioo (hatGammaPlus d) (1 / 2) ∧
        hatGammaRes 1 d < hatGammaRes 2 d ∧
        |hatGammaRes 1 d - hatGamma0_1| ≤ M * d ^ 2 ∧
        |hatGammaRes 2 d - hatGamma0_2| ≤ M * d ^ 2) ∧
      (∀ L ∈ Set.Ioc 0 LMax, delta L ∈ Set.Icc 0 d0 →
        GammaRes 1 L = L * hatGammaRes 1 (delta L) ∧
        GammaRes 2 L = L * hatGammaRes 2 (delta L) ∧
        GammaRes 1 L ∈ Set.Ioo (GammaPlus L) (L / 2) ∧
        GammaRes 2 L ∈ Set.Ioo (GammaPlus L) (L / 2) ∧
        GammaRes 1 L < GammaRes 2 L ∧
        muCP0True (GammaRes 1 L) L = -1 ∧
        muCP0True (GammaRes 2 L) L = 1 ∧
        (∀ Γ ∈ Set.Ioo 0 (L / 2),
          muCP0True Γ L = 1 ∨ muCP0True Γ L = -1 ↔
            Γ = GammaMinus L ∨ Γ = GammaPlus L ∨
              Γ = GammaRes 1 L ∨ Γ = GammaRes 2 L)) := by
  refine ⟨deltaMax, ⟨deltaMax_pos, le_rfl⟩, 2, by norm_num, fun d hd ↦
    ⟨hatGammaRes_mem_Ioo (Or.inl rfl) hd, hatGammaRes_mem_Ioo (Or.inr rfl) hd,
      hatGammaRes_one_lt_two hd, (hatGammaRes_sub_hatGamma0_le d hd).1,
      (hatGammaRes_sub_hatGamma0_le d hd).2⟩, fun L hL _ ↦ ?_⟩
  have hcc : delta L ∈ Set.Icc 0 deltaMax := ⟨(delta_pos hL.1).le, delta_le_deltaMax hL.1.le hL.2⟩
  have h1 := hatGammaRes_mem_Ioo (Or.inl rfl) hcc; have h2 := hatGammaRes_mem_Ioo (Or.inr rfl) hcc
  have hgp : GammaPlus L = L * hatGammaPlus (delta L) := by
    rw [GammaPlus_def, hatGammaPlus_def, sigmaPlus_def]
  refine ⟨GammaRes_def 1 L, GammaRes_def 2 L,
    by rw [GammaRes_def, hgp]; exact ⟨mul_lt_mul_of_pos_left h1.1 hL.1,
      (mul_lt_mul_of_pos_left h1.2 hL.1).trans_eq (by ring)⟩,
    by rw [GammaRes_def, hgp]; exact ⟨mul_lt_mul_of_pos_left h2.1 hL.1,
      (mul_lt_mul_of_pos_left h2.2 hL.1).trans_eq (by ring)⟩,
    by rw [GammaRes_def, GammaRes_def]
       exact mul_lt_mul_of_pos_left (hatGammaRes_one_lt_two hcc) hL.1,
    by simpa using muCP0True_GammaRes (Or.inl rfl) hL,
    by simpa using muCP0True_GammaRes (Or.inr rfl) hL, fun Γ hΓ ↦ muCP0True_eq_pm_one_iff hL hΓ⟩

private lemma galileo_T0Paper_scale_bound :
    ∀ L : ℝ, L = LGalileo → (3 * rho0 / (4 * L ^ 7)) ^ 2 * 40 < 1 := by
  intro L hL
  have hL_sq : L ^ 2 = mu * aGalileo := by
    rw [hL, LGalileo_def]; exact Real.sq_sqrt (by rw [mu_def, aGalileo_def]; norm_num)
  have hden_pos : 0 < 16 * (mu * aGalileo) ^ 7 := by rw [mu_def, aGalileo_def]; norm_num
  rw [div_pow, mul_pow, show (4 * L ^ 7) ^ 2 = 16 * (L ^ 2) ^ 7 by ring, hL_sq,
    div_mul_eq_mul_div, div_lt_one hden_pos, rho0_def, mu_def, J2_def, Rearth_def, aGalileo_def]
  norm_num

private lemma no_minus_one_at_L {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hsc_bd : (3 * rho0 / (4 * L ^ 7)) ^ 2 * 40 < 1) :
    ∀ Γ ∈ Set.Ioo 0 (L / 2),
      ‖(T0Paper Γ L : ℂ) * lambdaAV Γ L‖ < 1 ∧ muCP0Paper Γ L ≠ -1 := by
  intro Γ hΓ
  have hd : delta L ∈ Set.Icc 0 deltaMax := ⟨(delta_pos hL.1).le, delta_le_deltaMax hL.1.le hL.2⟩
  set s := Γ / L; have hs0 : 0 ≤ s := (div_pos hΓ.1 hL.1).le
  have hs1 : s ≤ 0.6 := (div_le_iff₀ hL.1).mpr (by linarith [hΓ.2, hL.1])
  have hnorm_lam := norm_hatLambdaAV_le_five hs0 hs1 hd
  have hT0_le : hatT0 s (delta L) ≤ 8 := by
    have := hatA0_neg hs0 hd.1
    have hge : 1 ≤ |hatA0 s (delta L)| := by rw [abs_of_neg (by linarith)]; linarith
    linarith [Real.pi_lt_four, show hatT0 s (delta L) ≤ 2 * Real.pi by
      rw [hatT0_def]; exact div_le_self (by positivity) hge]
  have hnorm_lt : ‖(T0Paper Γ L : ℂ) * lambdaAV Γ L‖ < 1 := by
    have hfac_pos : 0 ≤ 3 * rho0 / (4 * L ^ 7) := by positivity [rho0_pos, hL.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, T0Paper_def, lambdaAV_def, abs_mul,
      abs_of_nonneg hfac_pos, abs_of_nonneg (hatT0_pos hs0 hd.1).le, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hfac_pos]
    calc (3 * rho0 / (4 * L ^ 7)) * hatT0 s (delta L) *
          ((3 * rho0 / (4 * L ^ 7)) * ‖hatLambdaAV s (delta L)‖)
        = (3 * rho0 / (4 * L ^ 7)) ^ 2 * (hatT0 s (delta L) * ‖hatLambdaAV s (delta L)‖) := by ring
      _ ≤ (3 * rho0 / (4 * L ^ 7)) ^ 2 * 40 := mul_le_mul_of_nonneg_left
          ((mul_le_mul hT0_le hnorm_lam (norm_nonneg _) (by positivity)).trans_eq (by norm_num))
          (sq_nonneg _)
      _ < 1 := hsc_bd
  refine ⟨hnorm_lt, fun hneg ↦ ?_⟩
  set z : ℂ := (T0Paper Γ L : ℂ) * lambdaAV Γ L
  have him : z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp
    ((Complex.abs_im_le_norm z).trans_lt (hnorm_lt.trans (by linarith [Real.pi_gt_three])))
  have hre_pos : 0 < (Complex.exp z).re := by
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos z.re) (Real.cos_pos_of_mem_Ioo him)
  have hre_neg : (muCP0Paper Γ L).re = -1 := by rw [hneg]; simp
  rw [muCP0Paper_def] at hre_neg; linarith

/-- Counterexample for the literal `T0Paper` prefactor `(3\rho_0)/(4L^7)` in `\eqref{def:muCP0}`:
at Galileo semi-major axis `L_{\mathrm{Gal}}`, the exponent has norm strictly less than `1 < \pi`
for every `\Gamma \in (0, L_{\mathrm{Gal}}/2)`, so
`\mu_{\CP}^{\mathrm{paper}}(\Gamma; L_{\mathrm{Gal}}) \neq -1` everywhere, refuting Lemma
`\ref{lem:Gamkpm}` (`k = 1`) under the literal printed `T0Paper`. -/
theorem erratum_muCP0Paper_no_minus_one_galileo :
    ∀ Γ ∈ Set.Ioo 0 (LGalileo / 2),
      ‖(T0Paper Γ LGalileo : ℂ) * lambdaAV Γ LGalileo‖ < 1 ∧
        muCP0Paper Γ LGalileo ≠ -1 :=
  no_minus_one_at_L (Icc_LMin_LMax_subset_Ioc_zero_LMax LGalileo_mem)
    (galileo_T0Paper_scale_bound LGalileo rfl)

end Papers.arxiv_2405_14593

end
