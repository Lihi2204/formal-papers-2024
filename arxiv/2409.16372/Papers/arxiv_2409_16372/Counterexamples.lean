module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Bolle, Ibrahim Jarra, Jeffery A.
   Secrest, "An Exposition on the Kaniadakis \kappa-Deformed Decay Differential Equation",
   arXiv:2409.16372 (v1), https://arxiv.org/abs/2409.16372. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16372.Basic
public import Papers.arxiv_2409_16372.ElementaryMethods
public import Papers.arxiv_2409_16372.PicardAndSeries
public import Papers.arxiv_2409_16372.NumericalMethods

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2409.16372v1`)

Formalizes genuine-carrier disproofs on the shared paper carriers (`Real.kExp`, `Real.kLog`,
`Real.kNum`, `Real.kMul`, `paperKMul`, `kLogOneAddTaylorPoly5`, `SolvesDecayODE`,
`SolvesKappaDecayODE`, `kappaDecaySlope`, `picardApprox`, `kappaSqrtSeries`, `kappaDecaySeries`,
`kappaAB2Step`, `rk4Step`) witnessing all nine mathematical discrepancies in
`IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`), proved entirely
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.16372».tendsto_kLog_div_log_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_tendsto_kLog_div_log_zero`,
  `Papers.«arxiv-2409.16372».not_isEquivalent_kLog_log_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_isEquivalent_kLog_log_nhds_zero`,
  `Papers.«arxiv-2409.16372».not_tendsto_kLog_div_log_zero_half`:
  divergence of $\ln_\kappa(x)/\ln x$ to $+\infty$ as $x \to 0^+$ for $\kappa \ne 0$.
* `Papers.«arxiv-2409.16372».tendsto_kLog_div_inv_abs_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_tendsto_kLog_div_inv_abs_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_isEquivalent_kLog_inv_abs_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_tendsto_kLog_div_inv_abs_nhdsGT_zero_half`:
  missing $-1/2$ factor in the $x \to 0^+$ asymptotic of $\ln_\kappa(x)$.
* `Papers.«arxiv-2409.16372».not_group_paperKMul`,
  `Papers.«arxiv-2409.16372».not_group_rawKMul`,
  `Papers.«arxiv-2409.16372».not_group_paperKMul_half`,
  `Papers.«arxiv-2409.16372».not_group_kMul`:
  failure of $(\mathbb{R}, \otimes)$ to form a group for $\kappa \in [0, 1)$ (both for `paperKMul`
  and for Kaniadakis's canonical `Real.kMul`).
* `Papers.«arxiv-2409.16372».tendsto_kLog_one_add_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_tendsto_kLog_one_add_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».not_kLog_one_add_sub_taylor5_isLittleO`,
  `Papers.«arxiv-2409.16372».not_kLog_one_add_sub_taylor5_isLittleO_half`,
  `Papers.«arxiv-2409.16372».kLog_one_add_zero_one_ne_taylor5`:
  divergence at $0^+$ and pointwise failure of the misprinted $\ln_{1+\kappa}(x)$ expansion.
* `Papers.«arxiv-2409.16372».exp_neg_solvesDecayODE_not_paper_if_eqn`,
  `Papers.«arxiv-2409.16372».kExp_neg_solvesKappaDecayODE_not_paper_if_eqn`,
  `Papers.«arxiv-2409.16372».paper_if_exponent_not_if_ode`,
  `Papers.«arxiv-2409.16372».paper_if_exponent_kappa_not_if_ode`,
  `Papers.«arxiv-2409.16372».paper_if_soln_with_true_if_fails_ode`,
  `Papers.«arxiv-2409.16372».paper_if_soln_with_true_kappa_if_fails_ode`:
  sign and exponent reversals in the integrating-factor derivation.
* `Papers.«arxiv-2409.16372».wkbj_integral_ne_neg_arsinh`,
  `Papers.«arxiv-2409.16372».wkbj_integral_ne_neg_arsinh_witness`,
  `Papers.«arxiv-2409.16372».wkbj_pos_integral_fails_phase_ode`:
  missing minus sign in the WKBJ phase integral.
* `Papers.«arxiv-2409.16372».paperPicardF3`,
  `Papers.«arxiv-2409.16372».paperPicardF3_sub_picardApprox_three`,
  `Papers.«arxiv-2409.16372».paperPicardF3_ne_picardApprox_three`,
  `Papers.«arxiv-2409.16372».paperPicardF3_half_sinh2_eq`,
  `Papers.«arxiv-2409.16372».picardApprox_three_half_sinh2_eq`,
  `Papers.«arxiv-2409.16372».paperPicardF3_half_sinh2_ne_picardApprox_three`:
  missing square on the third $\mathrm{arsinh}(\kappa x)$ in the third Picard iterate
  `picardApprox κ 3`.
* `Papers.«arxiv-2409.16372».not_sqrt_mul_kExp_neg_eq_neg_deriv`,
  `Papers.«arxiv-2409.16372».not_sqrt_mul_kExp_neg_eq_neg_deriv_witness`,
  `Papers.«arxiv-2409.16372».not_kappaSqrtSeries_mul_kappaDecaySeries_eq_neg_deriv`,
  `Papers.«arxiv-2409.16372».coeff_two_kappaSqrtSeries_ne_sq`,
  `Papers.«arxiv-2409.16372».not_sqrt_sub_intended_line531_isLittleO`,
  `Papers.«arxiv-2409.16372».not_sqrt_sub_literal_line531_isLittleO`,
  `Papers.«arxiv-2409.16372».not_sqrt_sub_intended_line531_isLittleO_half`,
  `Papers.«arxiv-2409.16372».not_sqrt_sub_literal_line531_isLittleO_half`:
  swapped $f, f'$ in the power-series substitution and quadratic binomial-expansion typo.
* `Papers.«arxiv-2409.16372».paperAB2Step`, `Papers.«arxiv-2409.16372».paperRK4Step`,
  `Papers.«arxiv-2409.16372».paperAB2Step_zero_rhs_ne_adamsBashforthStep`,
  `Papers.«arxiv-2409.16372».paperAB2Step_kappaDecay_ne_kappaAB2Step`,
  `Papers.«arxiv-2409.16372».tendsto_kappaAB2Step_div_kappaDecay`,
  `Papers.«arxiv-2409.16372».tendsto_paperAB2Step_div_kappaDecay_atTop`,
  `Papers.«arxiv-2409.16372».paperRK4Step_kappaDecay_ne_rk4Step`,
  `Papers.«arxiv-2409.16372».paperRK4Step_linear_eq`,
  `Papers.«arxiv-2409.16372».tendsto_paperRK4Step_linear_consistency`,
  `Papers.«arxiv-2409.16372».not_tendsto_paperRK4Step_linear_consistency`,
  `Papers.«arxiv-2409.16372».tendsto_rk4Step_linear_consistency`,
  `Papers.«arxiv-2409.16372».tendsto_paperRK4Step_kappaDecay_consistency`,
  `Papers.«arxiv-2409.16372».not_tendsto_paperRK4Step_kappaDecay_consistency`,
  `Papers.«arxiv-2409.16372».tendsto_rk4Step_kappaDecay_consistency`:
  exact mismatches and consistency failures for the printed $\mathrm{AB}2$ and $\mathrm{RK}4$
  formulas on `kappaAB2Step`, `rk4Step`, and `kappaDecaySlope`.

## Source correspondence

* `IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`):
  - Line 88: `tendsto_kLog_div_log_nhdsGT_zero`, `not_tendsto_kLog_div_log_zero`,
    `not_isEquivalent_kLog_log_nhdsGT_zero`, `not_isEquivalent_kLog_log_nhds_zero`,
    `not_tendsto_kLog_div_log_zero_half`.
  - Line 92: `tendsto_kLog_div_inv_abs_nhdsGT_zero`, `not_tendsto_kLog_div_inv_abs_nhdsGT_zero`,
    `not_isEquivalent_kLog_inv_abs_nhdsGT_zero`, `not_tendsto_kLog_div_inv_abs_nhdsGT_zero_half`.
  - Lines 126–129: `not_group_paperKMul`, `not_group_rawKMul`, `not_group_paperKMul_half`,
    `not_group_kMul`.
  - Lines 169–171: `tendsto_kLog_one_add_nhdsGT_zero`, `not_tendsto_kLog_one_add_nhdsGT_zero`,
    `not_kLog_one_add_sub_taylor5_isLittleO`, `not_kLog_one_add_sub_taylor5_isLittleO_half`,
    `kLog_one_add_zero_one_ne_taylor5`.
  - Lines 295–305 (`eqn:if_eqn`, `eqn:if_soln`, `eqn:if`):
    `exp_neg_solvesDecayODE_not_paper_if_eqn`, `kExp_neg_solvesKappaDecayODE_not_paper_if_eqn`,
    `paper_if_exponent_not_if_ode`, `paper_if_exponent_kappa_not_if_ode`,
    `paper_if_soln_with_true_if_fails_ode`, `paper_if_soln_with_true_kappa_if_fails_ode`.
  - Line 333 (`eqn:wkb_phase`): `wkbj_integral_ne_neg_arsinh`,
    `wkbj_integral_ne_neg_arsinh_witness`, `wkbj_pos_integral_fails_phase_ode`.
  - Line 485 (`f_3`): `paperPicardF3`, `paperPicardF3_sub_picardApprox_three`,
    `paperPicardF3_ne_picardApprox_three`, `paperPicardF3_half_sinh2_eq`,
    `picardApprox_three_half_sinh2_eq`, `paperPicardF3_half_sinh2_ne_picardApprox_three`.
  - Line 525: `not_sqrt_mul_kExp_neg_eq_neg_deriv`,
    `not_sqrt_mul_kExp_neg_eq_neg_deriv_witness`,
    `not_kappaSqrtSeries_mul_kappaDecaySeries_eq_neg_deriv`.
  - Line 531: `coeff_two_kappaSqrtSeries_ne_sq`, `not_sqrt_sub_intended_line531_isLittleO`,
    `not_sqrt_sub_literal_line531_isLittleO`, `not_sqrt_sub_intended_line531_isLittleO_half`,
    `not_sqrt_sub_literal_line531_isLittleO_half`.
  - Line 605 (Adams's Method): `paperAB2Step`, `paperAB2Step_zero_rhs_ne_adamsBashforthStep`,
    `paperAB2Step_kappaDecay_ne_kappaAB2Step`, `tendsto_kappaAB2Step_div_kappaDecay`,
    `tendsto_paperAB2Step_div_kappaDecay_atTop`.
  - Lines 622–628 (Runge–Kutta Method): `paperRK4Step`, `paperRK4Step_kappaDecay_ne_rk4Step`,
    `paperRK4Step_linear_eq`, `tendsto_paperRK4Step_linear_consistency`,
    `not_tendsto_paperRK4Step_linear_consistency`, `tendsto_rk4Step_linear_consistency`,
    `tendsto_paperRK4Step_kappaDecay_consistency`,
    `not_tendsto_paperRK4Step_kappaDecay_consistency`,
    `tendsto_rk4Step_kappaDecay_consistency`.

## Source discrepancies

All nine items documented in `Papers/arxiv-2409.16372/README.md` (`## Formalization Notes`) for
compiled `IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`) are
disproved here on the shared paper carriers satisfying the source's standing assumptions.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Asymptotics Topology intervalIntegral

namespace Papers.arxiv_2409_16372

private lemma continuous_kappaRHS (κ : ℝ) :
    Continuous (Function.uncurry (kappaDecaySlope κ)) := by
  simp only [Function.uncurry_def, kappaDecaySlope_apply]
  exact (continuous_snd.div (Continuous.sqrt (by fun_prop))
    fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne').neg

/-! ### 1. Erratum 1 (Line 88): $\ln_\kappa(x) / \ln x \to +\infty$ as $x \to 0^+$ -/

/-- For $\kappa \ne 0$, the ratio $\ln_\kappa(x) / \ln x$ diverges to $+\infty$ as $x \to 0^+$.
The asymptotic $\ln_\kappa(x) \sim \ln x$ holds at $x \to 1$, not $x \to 0^+$. -/
theorem tendsto_kLog_div_log_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x : ℝ ↦ Real.kLog κ x / Real.log x) (𝓝[>] 0) atTop := by
  have hnum : Tendsto (fun x : ℝ ↦ Real.kLog κ x / (-(2 * |κ|)⁻¹ * x ^ (-|κ|)))
      (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_kLog_nhdsGT_zero hκ
  have hlog_pow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (-|κ|)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_div_rpow_nhdsGT_zero (neg_lt_zero.mpr (abs_pos.mpr hκ))
  let den : ℝ → ℝ := fun x ↦ -(2 * |κ|) * (Real.log x / x ^ (-|κ|))
  have hden0 : Tendsto den (𝓝[>] 0) (𝓝 0) := by
    simpa [den] using hlog_pow.const_mul (-(2 * |κ|))
  have hmem_Ioo : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlt1 : {x : ℝ | x < 1} ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with x hx0 hx1
    exact ⟨hx0, hx1⟩
  have hden_pos : ∀ᶠ x : ℝ in 𝓝[>] 0, den x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hmem_Ioo] with x hx
    have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    have hrpow_pos : 0 < x ^ (-|κ|) := Real.rpow_pos_of_pos hx.1 (-|κ|)
    have hdiv_neg : Real.log x / x ^ (-|κ|) < 0 := div_neg_of_neg_of_pos hlog_neg hrpow_pos
    have hmul_pos : 0 < -(2 * |κ|) * (Real.log x / x ^ (-|κ|)) :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) hdiv_neg
    simpa [den] using hmul_pos
  have hden_gt : Tendsto den (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within den hden0 hden_pos
  have hinv : Tendsto (fun x : ℝ ↦ (den x)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  have hprod : Tendsto (fun x : ℝ ↦
      (Real.kLog κ x / (-(2 * |κ|)⁻¹ * x ^ (-|κ|))) * (den x)⁻¹) (𝓝[>] 0) atTop :=
    hnum.pos_mul_atTop zero_lt_one hinv
  refine hprod.congr' ?_
  filter_upwards [hmem_Ioo] with x hx
  have hlog_ne : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
  have hrpow_ne : x ^ (-|κ|) ≠ 0 := (Real.rpow_pos_of_pos hx.1 (-|κ|)).ne'
  have habs_ne : |κ| ≠ 0 := abs_ne_zero.mpr hκ
  dsimp [den]
  field_simp [habs_ne, hrpow_ne, hlog_ne]

/-- For every $\kappa \ne 0$, the quotient $\ln_\kappa(x) / \ln x$ does not converge to $1$ as
$x \to 0^+$. -/
theorem not_tendsto_kLog_div_log_zero {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ Tendsto (fun x : ℝ ↦ Real.kLog κ x / Real.log x) (𝓝[>] 0) (𝓝 1) := by
  intro h
  have hev := (h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    ((tendsto_kLog_div_log_nhdsGT_zero hκ).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨x, hx1, hx2⟩ := hev.exists
  linarith

/-- Concrete witness ($\kappa = 1/2$) showing $\ln_\kappa(x) / \ln x \not\to 1$ as $x \to 0^+$. -/
theorem not_tendsto_kLog_div_log_zero_half :
    ¬ Tendsto (fun x : ℝ ↦ Real.kLog (1 / 2) x / Real.log x) (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_kLog_div_log_zero (by norm_num)

/-- For $\kappa \ne 0$, $\ln_\kappa(x)$ is not asymptotically equivalent to $\ln(x)$ as
$x \to 0^+$. -/
theorem not_isEquivalent_kLog_log_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ ((Real.kLog κ) ~[𝓝[>] 0] Real.log) := by
  have hne : ∀ᶠ x : ℝ in 𝓝[>] 0, Real.log x ≠ 0 := by
    have hlt1 : {x : ℝ | x < 1} ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with x hx0 hx1
    exact (Real.log_neg hx0 hx1).ne
  rw [isEquivalent_iff_tendsto_one hne]
  exact not_tendsto_kLog_div_log_zero hκ

/-- For $\kappa \ne 0$, $\ln_\kappa(x)$ is not asymptotically equivalent to $\ln(x)$ on
$\mathcal{N}(0)$. -/
theorem not_isEquivalent_kLog_log_nhds_zero {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ ((Real.kLog κ) ~[𝓝 0] Real.log) :=
  fun h ↦ not_isEquivalent_kLog_log_nhdsGT_zero hκ (h.mono nhdsWithin_le_nhds)

/-! ### 2. Erratum 2 (Line 92): Missing $-1/2$ Factor as $x \to 0^+$ -/

/-- For $\kappa \ne 0$, the ratio $\ln_\kappa(x) / (|\kappa|^{-1} x^{-|\kappa|})$ converges to
$-1/2$ as $x \to 0^+$. -/
theorem tendsto_kLog_div_inv_abs_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x : ℝ ↦ Real.kLog κ x / ((|κ|)⁻¹ * x ^ (-|κ|)))
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
  have hlim := (Real.tendsto_kLog_nhdsGT_zero hκ).const_mul (-(1 / 2 : ℝ))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have habs_ne : |κ| ≠ 0 := abs_ne_zero.mpr hκ
  have hrpow_ne : x ^ (-|κ|) ≠ 0 := (Real.rpow_pos_of_pos hx (-|κ|)).ne'
  field_simp [habs_ne, hrpow_ne]

/-- For every $\kappa \ne 0$, omitting the factor $-1/2$ fails:
$\ln_\kappa(x) / (|\kappa|^{-1} x^{-|\kappa|}) \not\to 1$ as $x \to 0^+$. -/
theorem not_tendsto_kLog_div_inv_abs_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ Tendsto (fun x : ℝ ↦ Real.kLog κ x / ((|κ|)⁻¹ * x ^ (-|κ|))) (𝓝[>] 0) (𝓝 1) := by
  intro h
  have heq := tendsto_nhds_unique h (tendsto_kLog_div_inv_abs_nhdsGT_zero hκ)
  norm_num at heq

/-- Concrete witness ($\kappa = 1/2$) for the missing $-1/2$ factor as $x \to 0^+$. -/
theorem not_tendsto_kLog_div_inv_abs_nhdsGT_zero_half :
    ¬ Tendsto (fun x : ℝ ↦ Real.kLog (1 / 2) x / ((|(1 / 2 : ℝ)|)⁻¹ * x ^ (-|(1 / 2 : ℝ)|)))
      (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_kLog_div_inv_abs_nhdsGT_zero (by norm_num)

/-- For $\kappa \ne 0$, $\ln_\kappa(x) \not\sim |\kappa|^{-1} x^{-|\kappa|}$ as $x \to 0^+$. -/
theorem not_isEquivalent_kLog_inv_abs_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ ((Real.kLog κ) ~[𝓝[>] 0] (fun x : ℝ ↦ (|κ|)⁻¹ * x ^ (-|κ|))) := by
  have hne : ∀ᶠ x : ℝ in 𝓝[>] 0, (|κ|)⁻¹ * x ^ (-|κ|) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr hκ)) (Real.rpow_pos_of_pos hx _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  exact not_tendsto_kLog_div_inv_abs_nhdsGT_zero hκ

/-! ### 3. Erratum 3 (Lines 126–129): $(\mathbb{R}, \otimes)$ Is Not a Group -/

/-- For $\kappa \in [0, 1)$, $(\mathbb{R}, \mathrm{paperKMul}\,\kappa)$ admits no identity $e$ for
which every $x \in \mathbb{R}$ (in particular $x = 0$) has an inverse. -/
theorem not_group_paperKMul {κ : ℝ} (hκ : κ ∈ Set.Ico 0 1) :
    ¬ ∃ e : ℝ, (∀ x : ℝ, paperKMul κ x e = x) ∧ (∀ x : ℝ, ∃ y : ℝ, paperKMul κ x y = e) := by
  rintro ⟨e, hid, hinv⟩
  rcases eq_or_lt_of_le hκ.1 with rfl | hκ_pos
  · have h1 := hid 1
    simp [paperKMul_def] at h1
  · obtain ⟨y, hy⟩ := hinv 0
    have hzero : paperKMul κ 0 y = 0 := by simp [paperKMul_def, hκ_pos.ne']
    have he0 : e = 0 := hy.symm.trans hzero
    have h1 := hid 1
    rw [he0] at h1
    simp [paperKMul_def, hκ_pos.ne'] at h1

/-- On the unextended formula
$x \otimes y = \frac{1}{\kappa}\sinh(\mathrm{arsinh}(\kappa x)\,\mathrm{arsinh}(\kappa y))$,
$(\mathbb{R}, \otimes)$ fails to form a group for every $\kappa \in (0, 1)$. -/
theorem not_group_rawKMul {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    ¬ ∃ e : ℝ,
      (∀ x : ℝ, Real.sinh (Real.arsinh (κ * x) * Real.arsinh (κ * e)) / κ = x) ∧
      (∀ x : ℝ, ∃ y : ℝ, Real.sinh (Real.arsinh (κ * x) * Real.arsinh (κ * y)) / κ = e) := by
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  refine fun ⟨e, hid, hinv⟩ ↦ not_group_paperKMul ⟨hκ.1.le, hκ.2⟩ ⟨e, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [paperKMul_def, hκ0] using hid x
  · simpa [paperKMul_def, hκ0] using hinv x

/-- Concrete witness ($\kappa = 1/2$) showing $(\mathbb{R}, \otimes)$ is not a group. -/
theorem not_group_paperKMul_half :
    ¬ ∃ e : ℝ,
      (∀ x : ℝ, Real.sinh (Real.arsinh ((1 / 2 : ℝ) * x) *
        Real.arsinh ((1 / 2 : ℝ) * e)) / (1 / 2) = x) ∧
      (∀ x : ℝ, ∃ y : ℝ, Real.sinh (Real.arsinh ((1 / 2 : ℝ) * x) *
        Real.arsinh ((1 / 2 : ℝ) * y)) / (1 / 2) = e) :=
  not_group_rawKMul (by norm_num)

/-- Even under Kaniadakis's canonical $\kappa$-product `Real.kMul`, $(\mathbb{R}, \otimes_\kappa)$
admits no group structure for any $\kappa \in \mathbb{R}$, because $0 \otimes_\kappa y = 0$
whereas the multiplicative identity $1^{\{\kappa\}}$ is nonzero. -/
theorem not_group_kMul (κ : ℝ) :
    ¬ ∃ e : ℝ, (∀ x : ℝ, Real.kMul κ x e = x) ∧ (∀ x : ℝ, ∃ y : ℝ, Real.kMul κ x y = e) := by
  rintro ⟨e, hid, hinv⟩
  obtain ⟨y, hy⟩ := hinv 0
  have hzero : Real.kMul κ 0 y = 0 := by simp [Real.kMul_def]
  have he0 : e = 0 := hy.symm.trans hzero
  have h1 := hid 1
  rw [he0] at h1
  simp [Real.kMul_def] at h1

/-! ### 4. Erratum 4 (Lines 169–170): Misprinted $\ln_{1+\kappa}(x)$ Taylor Expansion -/

/-- For $\kappa \in (-1, 1)$, $\ln_{1+\kappa}(x) \to -\infty$ as $x \to 0^+$. -/
theorem tendsto_kLog_one_add_nhdsGT_zero {κ : ℝ} (hκ : κ ∈ Set.Ioo (-1) 1) :
    Tendsto (fun x : ℝ ↦ Real.kLog (1 + κ) x) (𝓝[>] 0) atBot := by
  have h1κ_pos : 0 < 1 + κ := by linarith [hκ.1]
  have h1κ : 1 + κ ≠ 0 := h1κ_pos.ne'
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-|1 + κ|)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (abs_pos.mpr h1κ))
  have hden : Tendsto (fun x : ℝ ↦ (2 * |1 + κ|)⁻¹ * x ^ (-|1 + κ|)) (𝓝[>] 0) atTop :=
    hrpow.const_mul_atTop (by positivity)
  have hq : Tendsto (fun x : ℝ ↦ Real.kLog (1 + κ) x / (-(2 * |1 + κ|)⁻¹ * x ^ (-|1 + κ|)))
      (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_kLog_nhdsGT_zero h1κ
  have hneg : Tendsto (fun x : ℝ ↦ -Real.kLog (1 + κ) x) (𝓝[>] 0) atTop := by
    refine (hq.pos_mul_atTop zero_lt_one hden).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hden_ne : (2 * |1 + κ|)⁻¹ * x ^ (-|1 + κ|) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (by positivity)) (Real.rpow_pos_of_pos hx (-|1 + κ|)).ne'
    field_simp [hden_ne]
  simpa only [Function.comp_def, neg_neg] using tendsto_neg_atTop_atBot.comp hneg

/-- For $\kappa \in (-1, 1)$, $\ln_{1+\kappa}(x)$ does not tend to $0$ as $x \to 0^+$. -/
theorem not_tendsto_kLog_one_add_nhdsGT_zero {κ : ℝ} (hκ : κ ∈ Set.Ioo (-1) 1) :
    ¬ Tendsto (fun x : ℝ ↦ Real.kLog (1 + κ) x) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhds_of_tendsto_atBot (tendsto_kLog_one_add_nhdsGT_zero hκ) 0

/-- For $\kappa \in (-1, 1)$, replacing $\ln_\kappa(1+x)$ by $\ln_{1+\kappa}(x)$ violates
$\ln_{1+\kappa}(x) - Q_5(\kappa, x) = o(x^5)$ as $x \to 0^+$. -/
theorem not_kLog_one_add_sub_taylor5_isLittleO {κ : ℝ} (hκ : κ ∈ Set.Ioo (-1) 1) :
    ¬ ((fun x : ℝ ↦ Real.kLog (1 + κ) x - kLogOneAddTaylorPoly5 κ x) =o[𝓝[>] 0]
        (fun x : ℝ ↦ x ^ 5)) := by
  intro ho
  have hx5 : Tendsto (fun x : ℝ ↦ x ^ 5) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 5).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hdiff0 : Tendsto (fun x : ℝ ↦ Real.kLog (1 + κ) x - kLogOneAddTaylorPoly5 κ x)
      (𝓝[>] 0) (𝓝 0) :=
    ho.tendsto_zero_of_tendsto hx5
  have hpoly0 : Tendsto (kLogOneAddTaylorPoly5 κ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (kLogOneAddTaylorPoly5 κ) := by
      have heq : kLogOneAddTaylorPoly5 κ = fun x ↦
          x - x ^ 2 / 2 + (1 + κ ^ 2 / 2) / 3 * x ^ 3 - (1 + κ ^ 2) / 4 * x ^ 4 +
            (24 + 35 * κ ^ 2 + κ ^ 4) / 120 * x ^ 5 :=
        funext (kLogOneAddTaylorPoly5_def κ)
      rw [heq]; fun_prop
    have hp0 : kLogOneAddTaylorPoly5 κ 0 = 0 := by rw [kLogOneAddTaylorPoly5_def]; ring
    simpa [hp0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hklog0 : Tendsto (fun x : ℝ ↦ Real.kLog (1 + κ) x) (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_add_cancel] using hdiff0.add hpoly0
  exact not_tendsto_kLog_one_add_nhdsGT_zero hκ hklog0

/-- Concrete witness ($\kappa = 1/2$) showing $\ln_{1+\kappa}(x) - Q_5(\kappa, x) \ne o(x^5)$ as
$x \to 0^+$. -/
theorem not_kLog_one_add_sub_taylor5_isLittleO_half :
    ¬ ((fun x : ℝ ↦ Real.kLog (1 + 1 / 2) x - kLogOneAddTaylorPoly5 (1 / 2) x) =o[𝓝[>] 0]
        (fun x : ℝ ↦ x ^ 5)) :=
  not_kLog_one_add_sub_taylor5_isLittleO (by norm_num)

/-- Pointwise mismatch at $\kappa = 0, x = 1$: $\ln_{1+0}(1) = 0 \ne 47/60 = Q_5(0, 1)$. -/
theorem kLog_one_add_zero_one_ne_taylor5 :
    Real.kLog (1 + 0) 1 ≠ kLogOneAddTaylorPoly5 0 1 := by
  rw [add_zero, Real.kLog_one, kLogOneAddTaylorPoly5_def]
  norm_num

/-! ### 5. Erratum 5 (Lines 295–305): Integrating Factor Sign and Exponent Errors -/

/-- On the standard decay ODE ($P(x) = 1$, $Q(x) = 0$), $f(x) = \exp(-x)$ solves $f' + P f = Q$
yet fails $f'(0) = f(0) P(0)$ since $-1 \ne 1$. -/
theorem exp_neg_solvesDecayODE_not_paper_if_eqn :
    SolvesDecayODE (fun x : ℝ ↦ Real.exp (-x)) ∧
      ¬ HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-0) * 1) 0 := by
  have hsol : SolvesDecayODE (fun x : ℝ ↦ Real.exp (-x)) :=
    ((solvesDecayODE_iff_eq_exp_neg _).mpr fun _ ↦ rfl).1
  refine ⟨hsol, fun h ↦ ?_⟩
  have heq := ((solvesDecayODE_iff _).mp hsol 0).unique h
  norm_num at heq

/-- On the $\kappa$-decay ODE ($P(x) = (1+\kappa^2 x^2)^{-1/2}$, $Q(x) = 0$), $f(x) =
\exp_\kappa(-x)$ solves the ODE yet fails $f'(0) = f(0) P(0)$ for every $\kappa \in \mathbb{R}$.
-/
theorem kExp_neg_solvesKappaDecayODE_not_paper_if_eqn (κ : ℝ) :
    SolvesKappaDecayODE κ (fun x : ℝ ↦ Real.kExp κ (-x)) ∧
      ¬ HasDerivAt (fun x : ℝ ↦ Real.kExp κ (-x))
        (Real.kExp κ (-0) * (√(1 + κ ^ 2 * 0 ^ 2))⁻¹) 0 := by
  have hsol : SolvesKappaDecayODE κ (fun x : ℝ ↦ Real.kExp κ (-x)) :=
    ((solvesKappaDecayODE_iff_eq_kExp_neg κ _).mpr fun _ ↦ rfl).1
  refine ⟨hsol, fun h ↦ ?_⟩
  have heq := (Real.hasDerivAt_kExp_neg κ 0).unique h
  norm_num at heq

/-- For $P(x) = 1$, the exponent $I(x) = -\int_0^x 1\,\mathrm{d}t = -x$ fails the integrating
factor ODE $I'(0) = I(0) P(0)$ since $-1 \ne 0$. -/
theorem paper_if_exponent_not_if_ode :
    ¬ HasDerivAt (fun x : ℝ ↦ -∫ _ in (0 : ℝ)..x, (1 : ℝ))
      ((-∫ _ in (0 : ℝ)..0, (1 : ℝ)) * 1) 0 := by
  intro h
  have heq : (fun x : ℝ ↦ -∫ _ in (0 : ℝ)..x, (1 : ℝ)) = fun x ↦ -x := by ext x; simp
  rw [heq, intervalIntegral.integral_same, neg_zero, zero_mul] at h
  have heq_d := h.unique (hasDerivAt_id' (0 : ℝ)).neg
  norm_num at heq_d

/-- For $P(x) = (1 + \kappa^2 x^2)^{-1/2}$, the function
$I(x) = -\int_0^x P(t)\,\mathrm{d}t = -x_{\{\kappa\}}$ fails $I'(0) = I(0) P(0)$ since
$-1 \ne 0$. -/
theorem paper_if_exponent_kappa_not_if_ode (κ : ℝ) :
    ¬ HasDerivAt (fun x : ℝ ↦ -∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹)
      ((-∫ t in (0 : ℝ)..0, (√(1 + κ ^ 2 * t ^ 2))⁻¹) * (√(1 + κ ^ 2 * 0 ^ 2))⁻¹) 0 := by
  intro h
  have heq : (fun x : ℝ ↦ -∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) =
      fun x ↦ -Real.kNum κ x := by
    ext x
    rw [Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero]
  rw [heq, intervalIntegral.integral_same, neg_zero, zero_mul] at h
  have heq_d := h.unique (Real.hasDerivAt_kNum κ 0).neg
  norm_num at heq_d

/-- When $I(x) = \exp(x)$ genuinely solves $I' = I \cdot 1$ with $I(0) = 1$, the ansatz
$g(x) = A \exp(I(x))$ fails the homogeneous decay ODE $g' + g = 0$ at $x = 0$ for every
$A \ne 0$. -/
theorem paper_if_soln_with_true_if_fails_ode {A : ℝ} (hA : A ≠ 0) :
    (∀ x : ℝ, HasDerivAt Real.exp (Real.exp x * 1) x) ∧
      ¬ SolvesDecayODE (fun x : ℝ ↦ A * Real.exp (Real.exp x)) := by
  refine ⟨fun x ↦ by simpa using Real.hasDerivAt_exp x, fun hode ↦ ?_⟩
  have h0 := (solvesDecayODE_iff _).mp hode 0
  have htrue : HasDerivAt (fun x : ℝ ↦ A * Real.exp (Real.exp x))
      (A * (Real.exp (Real.exp 0) * Real.exp 0)) 0 :=
    ((Real.hasDerivAt_exp 0).exp).const_mul A
  have heq := htrue.unique h0
  rw [Real.exp_zero, mul_one] at heq
  have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hmul : A * Real.exp 1 = 0 := by linarith
  rcases mul_eq_zero.mp hmul with rfl | h0'
  · exact hA rfl
  · exact hexp1 h0'

/-- On the $\kappa$-decay ODE itself ($P(x) = (1 + \kappa^2 x^2)^{-1/2}$), the true integrating
factor $I(x) = \exp_\kappa(x)$ solves $I'(x) = I(x) P(x)$ for every $\kappa \in \mathbb{R}$, yet
$g(x) = A \exp(I(x))$ fails `SolvesKappaDecayODE κ` for every $A \ne 0$. -/
theorem paper_if_soln_with_true_kappa_if_fails_ode (κ : ℝ) {A : ℝ} (hA : A ≠ 0) :
    (∀ x : ℝ, HasDerivAt (Real.kExp κ) (Real.kExp κ x * (√(1 + κ ^ 2 * x ^ 2))⁻¹) x) ∧
      ¬ SolvesKappaDecayODE κ (fun x : ℝ ↦ A * Real.exp (Real.kExp κ x)) := by
  refine ⟨fun x ↦ ?_, fun hode ↦ ?_⟩
  · simpa [div_eq_mul_inv] using Real.hasDerivAt_kExp κ x
  · have h0 := (solvesKappaDecayODE_iff κ _).mp hode 0
    have htrue : HasDerivAt (fun x : ℝ ↦ A * Real.exp (Real.kExp κ x))
        (A * (Real.exp (Real.kExp κ 0) * (Real.kExp κ 0 / √(1 + κ ^ 2 * 0 ^ 2)))) 0 :=
      ((Real.hasDerivAt_kExp κ 0).exp).const_mul A
    have heq := htrue.unique h0
    norm_num [Real.kExp_zero] at heq
    have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hmul : A * Real.exp 1 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | h0'
    · exact hA rfl
    · exact hexp1 h0'

/-! ### 6. Erratum 6 (Line 333): Missing Minus Sign in the WKBJ Phase Integral -/

/-- For every $\kappa \ne 0$ and $x > 0$,
$\int_0^x (1+\kappa^2 t^2)^{-1/2}\,\mathrm{d}t = x_{\{\kappa\}} > 0$, which differs from
$-\frac{\mathrm{arsinh}(\kappa x)}{\kappa} = -x_{\{\kappa\}} < 0$. -/
theorem wkbj_integral_ne_neg_arsinh {κ x : ℝ} (hκ : κ ≠ 0) (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) ≠ -(Real.arsinh (κ * x) / κ) := by
  rw [Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero]
  have hrhs : Real.arsinh (κ * x) / κ = Real.kNum κ x := by simp [Real.kNum_def, hκ]
  have hpos : 0 < Real.kNum κ x := by
    simpa [Real.kNum_zero] using Real.strictMono_kNum κ hx
  rw [hrhs]
  linarith

/-- Concrete witness ($\kappa = 1/2, x = 1$) showing
$\int_0^1 (1 + t^2/4)^{-1/2}\,\mathrm{d}t \ne -2\,\mathrm{arsinh}(1/2)$. -/
theorem wkbj_integral_ne_neg_arsinh_witness :
    (∫ t in (0 : ℝ)..(1 : ℝ), (√(1 + (1 / 2 : ℝ) ^ 2 * t ^ 2))⁻¹) ≠
      -(Real.arsinh ((1 / 2 : ℝ) * 1) / (1 / 2)) :=
  wkbj_integral_ne_neg_arsinh (by norm_num) zero_lt_one

/-- The unsigned integral $B(x) = \int_0^x (1+\kappa^2 t^2)^{-1/2}\,\mathrm{d}t$ fails the WKBJ
phase equation $\sqrt{1+\kappa^2 x^2}\,B'(x) = -1$ at $x = 0$. -/
theorem wkbj_pos_integral_fails_phase_ode (κ : ℝ) :
    ¬ (√(1 + κ ^ 2 * 0 ^ 2) *
        deriv (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) 0 = -1) := by
  have heq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) = Real.kNum κ := by
    ext x
    rw [Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero]
  rw [heq, (Real.hasDerivAt_kNum κ 0).deriv]
  norm_num

/-! ### 7. Erratum 7 (Line 485): Missing Exponent in Picard Iterate $f_3$ -/

/-- The formula omitting the square on the third $\mathrm{arsinh}(\kappa x)$ in the third Picard
iterate: $1 - \frac{\mathrm{arsinh}(\kappa x)(6\kappa^2 - 3\kappa\,\mathrm{arsinh}(\kappa x)
+ \mathrm{arsinh}(\kappa x))}{6\kappa^3}$. -/
noncomputable def paperPicardF3 (κ x : ℝ) : ℝ :=
  1 - Real.arsinh (κ * x) * (6 * κ ^ 2 - 3 * κ * Real.arsinh (κ * x) + Real.arsinh (κ * x)) /
    (6 * κ ^ 3)

/-- Unfolding of `paperPicardF3`. -/
lemma paperPicardF3_def (κ x : ℝ) :
    paperPicardF3 κ x =
      1 - Real.arsinh (κ * x) *
        (6 * κ ^ 2 - 3 * κ * Real.arsinh (κ * x) + Real.arsinh (κ * x)) / (6 * κ ^ 3) := by
  rfl

/-- Evaluation formula for `paperPicardF3`. -/
@[simp]
theorem paperPicardF3_apply (κ x : ℝ) :
    paperPicardF3 κ x =
      1 - Real.arsinh (κ * x) *
        (6 * κ ^ 2 - 3 * κ * Real.arsinh (κ * x) + Real.arsinh (κ * x)) / (6 * κ ^ 3) := by
  rw [paperPicardF3_def]

/-- Exact discrepancy between `paperPicardF3` and the genuine third Picard iterate
`picardApprox κ 3` for $\kappa \ne 0$. -/
theorem paperPicardF3_sub_picardApprox_three {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    paperPicardF3 κ x - picardApprox κ 3 x =
      Real.arsinh (κ * x) ^ 2 * (Real.arsinh (κ * x) - 1) / (6 * κ ^ 3) := by
  rw [paperPicardF3_apply, picardApprox_three hκ]
  field_simp [hκ]
  ring

/-- For $\kappa \ne 0$, `paperPicardF3` disagrees with `picardApprox κ 3` whenever
$\mathrm{arsinh}(\kappa x) \notin \{0, 1\}$. -/
theorem paperPicardF3_ne_picardApprox_three {κ x : ℝ} (hκ : κ ≠ 0) (hu0 : Real.arsinh (κ * x) ≠ 0)
    (hu1 : Real.arsinh (κ * x) ≠ 1) :
    paperPicardF3 κ x ≠ picardApprox κ 3 x := by
  intro heq
  have hsub := paperPicardF3_sub_picardApprox_three hκ x
  rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hsub
  rcases hsub with hnum | hden
  · rcases mul_eq_zero.mp hnum with hsq | h1
    · exact hu0 (eq_zero_of_pow_eq_zero hsq)
    · exact hu1 (sub_eq_zero.mp h1)
  · exact hκ (eq_zero_of_pow_eq_zero (by linarith : κ ^ 3 = 0))

/-- Exact value of `paperPicardF3` at $\kappa = 1/2$, $x = 2\sinh 2$: $-1/3$. -/
theorem paperPicardF3_half_sinh2_eq :
    paperPicardF3 (1 / 2) (2 * Real.sinh 2) = -1 / 3 := by
  rw [paperPicardF3_apply, show (1 / 2 : ℝ) * (2 * Real.sinh 2) = Real.sinh 2 by ring,
    Real.arsinh_sinh]
  norm_num

/-- Exact value of `picardApprox (1 / 2) 3` at $x = 2\sinh 2$: $-17/3$. -/
theorem picardApprox_three_half_sinh2_eq :
    picardApprox (1 / 2) 3 (2 * Real.sinh 2) = -17 / 3 := by
  rw [picardApprox_three (by norm_num : (1 / 2 : ℝ) ≠ 0),
    show (1 / 2 : ℝ) * (2 * Real.sinh 2) = Real.sinh 2 by ring, Real.arsinh_sinh]
  norm_num

/-- Concrete witness ($\kappa = 1/2$, $x = 2\sinh 2$) separating `paperPicardF3` and
`picardApprox (1 / 2) 3`: $-1/3 \ne -17/3$. -/
theorem paperPicardF3_half_sinh2_ne_picardApprox_three :
    paperPicardF3 (1 / 2) (2 * Real.sinh 2) ≠ picardApprox (1 / 2) 3 (2 * Real.sinh 2) := by
  rw [paperPicardF3_half_sinh2_eq, picardApprox_three_half_sinh2_eq]
  norm_num

/-! ### 8. Erratum 8 (Lines 525 and 531): Power Series Substitution and Binomial Typo -/

/-- Formal power-series disproof of line 525: for $\kappa \ne 0$, the Maclaurin solution
`kappaDecaySeries κ` violates the swapped equation
`kappaSqrtSeries κ * kappaDecaySeries κ = -PowerSeries.derivative (kappaDecaySeries κ)`. -/
theorem not_kappaSqrtSeries_mul_kappaDecaySeries_eq_neg_deriv {κ : ℝ} (hκ : κ ≠ 0) :
    kappaSqrtSeries κ * kappaDecaySeries κ ≠
      -PowerSeries.derivative (kappaDecaySeries κ) := by
  intro heq
  have hc2 := congrArg (PowerSeries.coeff 2) heq
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (kappaSqrtSeries κ) *
      PowerSeries.coeff j (kappaDecaySeries κ)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add,
    map_neg, PowerSeries.coeff_derivative,
    coeff_zero_kappaSqrtSeries, coeff_one_kappaSqrtSeries, coeff_two_kappaSqrtSeries,
    coeff_zero_kappaDecaySeries, coeff_two_kappaDecaySeries, coeff_three_kappaDecaySeries] at hc2
  norm_num at hc2
  exact hκ (sq_eq_zero_iff.mp (by linarith))

/-- Formal power-series disproof of the unhalved quadratic binomial coefficient on line 531: for
$\kappa \ne 0$, $[X^2]\sqrt{1 + \kappa^2 X^2} = \kappa^2 / 2 \ne \kappa^2$. -/
theorem coeff_two_kappaSqrtSeries_ne_sq {κ : ℝ} (hκ : κ ≠ 0) :
    PowerSeries.coeff 2 (kappaSqrtSeries κ) ≠ κ ^ 2 := by
  rw [coeff_two_kappaSqrtSeries]
  intro heq
  exact hκ (sq_eq_zero_iff.mp (by linarith))

/-- The true solution $f(x) = \exp_\kappa(-x)$ fails the swapped equation
$\sqrt{1 + \kappa^2 x^2}\,f(x) = -f'(x)$ whenever $\kappa \ne 0$ and $x \ne 0$. -/
theorem not_sqrt_mul_kExp_neg_eq_neg_deriv {κ x : ℝ} (hκ : κ ≠ 0) (hx : x ≠ 0) :
    √(1 + κ ^ 2 * x ^ 2) * Real.kExp κ (-x) ≠ -deriv (fun t : ℝ ↦ Real.kExp κ (-t)) x := by
  rw [(Real.hasDerivAt_kExp_neg κ x).deriv]
  intro heq
  have hsqrt_pos : 0 < √(1 + κ ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : 0 < Real.kExp κ (-x) := Real.kExp_pos κ (-x)
  have hmul : (1 + κ ^ 2 * x ^ 2) * Real.kExp κ (-x) = Real.kExp κ (-x) := by
    have h1 := congr_arg (fun z : ℝ ↦ √(1 + κ ^ 2 * x ^ 2) * z) heq
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity), neg_div, neg_neg,
      mul_div_cancel₀ _ hsqrt_pos.ne'] at h1
    exact h1
  have hone : 1 + κ ^ 2 * x ^ 2 = 1 := mul_right_cancel₀ hk_pos.ne' (by simpa using hmul)
  have hkx : κ * x = 0 := sq_eq_zero_iff.mp (by linarith)
  rcases mul_eq_zero.mp hkx with rfl | rfl <;> contradiction

/-- Concrete witness ($\kappa = 1/2, x = 1$) for failure of the swapped equation
$\sqrt{1 + \kappa^2 x^2}\,f(x) = -f'(x)$ on $f(x) = \exp_\kappa(-x)$. -/
theorem not_sqrt_mul_kExp_neg_eq_neg_deriv_witness :
    √(1 + (1 / 2 : ℝ) ^ 2 * 1 ^ 2) * Real.kExp (1 / 2) (-1) ≠
      -deriv (fun t : ℝ ↦ Real.kExp (1 / 2) (-t)) 1 :=
  not_sqrt_mul_kExp_neg_eq_neg_deriv (by norm_num) one_ne_zero

/-- Disproof of the unhalved quadratic binomial expansion $1 + \kappa^2 x^2 - \kappa^4 x^4 / 8$
for $\sqrt{1 + \kappa^2 x^2}$: for $\kappa \ne 0$, the remainder is not $o(x^2)$ as $x \to 0$. -/
theorem not_sqrt_sub_intended_line531_isLittleO {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ ((fun x : ℝ ↦ √(1 + κ ^ 2 * x ^ 2) - (1 + κ ^ 2 * x ^ 2 - κ ^ 4 * x ^ 4 / 8)) =o[𝓝 0]
        (fun x : ℝ ↦ x ^ 2)) := by
  intro ho
  have ho_ne : (fun x : ℝ ↦
      (√(1 + κ ^ 2 * x ^ 2) - (1 + κ ^ 2 * x ^ 2 - κ ^ 4 * x ^ 4 / 8)) / x ^ 2) =o[𝓝[≠] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hmul := (ho.mono nhdsWithin_le_nhds).mul_isBigO
      (isBigO_refl (fun x : ℝ ↦ (x ^ 2)⁻¹) (𝓝[≠] 0))
    refine hmul.congr' (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_inv_cancel₀ (pow_ne_zero 2 hx)
  have ht0 : Tendsto (fun x : ℝ ↦
      (√(1 + κ ^ 2 * x ^ 2) - (1 + κ ^ 2 * x ^ 2 - κ ^ 4 * x ^ 4 / 8)) / x ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    ho_ne.tendsto_zero_of_tendsto tendsto_const_nhds
  have heq : (fun x : ℝ ↦
      (√(1 + κ ^ 2 * x ^ 2) - (1 + κ ^ 2 * x ^ 2 - κ ^ 4 * x ^ 4 / 8)) / x ^ 2) =ᶠ[𝓝[≠] 0]
      fun x : ℝ ↦ κ ^ 2 / (√(1 + κ ^ 2 * x ^ 2) + 1) - κ ^ 2 + κ ^ 4 * x ^ 2 / 8 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    have hden : √(1 + κ ^ 2 * x ^ 2) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one).ne'
    have hsq : √(1 + κ ^ 2 * x ^ 2) - 1 = κ ^ 2 * x ^ 2 / (√(1 + κ ^ 2 * x ^ 2) + 1) := by
      rw [eq_div_iff hden, sub_mul, mul_add, one_mul, mul_one, Real.mul_self_sqrt (by positivity)]
      ring
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    calc (√(1 + κ ^ 2 * x ^ 2) - (1 + κ ^ 2 * x ^ 2 - κ ^ 4 * x ^ 4 / 8)) / x ^ 2
        = ((√(1 + κ ^ 2 * x ^ 2) - 1) - κ ^ 2 * x ^ 2 + κ ^ 4 * x ^ 4 / 8) / x ^ 2 := by ring
      _ = (κ ^ 2 * x ^ 2 / (√(1 + κ ^ 2 * x ^ 2) + 1) - κ ^ 2 * x ^ 2 +
            κ ^ 4 * x ^ 4 / 8) / x ^ 2 := by rw [hsq]
      _ = κ ^ 2 / (√(1 + κ ^ 2 * x ^ 2) + 1) - κ ^ 2 + κ ^ 4 * x ^ 2 / 8 := by
            field_simp [hx2]
  have ht_lim : Tendsto
      (fun x : ℝ ↦ κ ^ 2 / (√(1 + κ ^ 2 * x ^ 2) + 1) - κ ^ 2 + κ ^ 4 * x ^ 2 / 8)
      (𝓝[≠] 0) (𝓝 (-(κ ^ 2 / 2))) := by
    have hc : Continuous
        (fun x : ℝ ↦ κ ^ 2 / (√(1 + κ ^ 2 * x ^ 2) + 1) - κ ^ 2 + κ ^ 4 * x ^ 2 / 8) :=
      ((continuous_const.div ((Continuous.sqrt (by fun_prop)).add continuous_const)
        fun t ↦ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one).ne').sub
        continuous_const).add (by fun_prop)
    have hval : κ ^ 2 / (√(1 + κ ^ 2 * (0 : ℝ) ^ 2) + 1) - κ ^ 2 + κ ^ 4 * 0 ^ 2 / 8 =
        -(κ ^ 2 / 2) := by
      norm_num; ring
    rw [← hval]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq_lim := tendsto_nhds_unique (ht0.congr' heq) ht_lim
  exact hκ (sq_eq_zero_iff.mp (by linarith))

/-- Concrete witness ($\kappa = 1/2$) disproving the unhalved quadratic binomial expansion of
$\sqrt{1 + \kappa^2 x^2}$. -/
theorem not_sqrt_sub_intended_line531_isLittleO_half :
    ¬ ((fun x : ℝ ↦
        √(1 + (1 / 2 : ℝ) ^ 2 * x ^ 2) -
          (1 + (1 / 2 : ℝ) ^ 2 * x ^ 2 - (1 / 2 : ℝ) ^ 4 * x ^ 4 / 8))
        =o[𝓝 0] (fun x : ℝ ↦ x ^ 2)) :=
  not_sqrt_sub_intended_line531_isLittleO (by norm_num)

/-- Disproof of the literal expansion $1 + (\kappa^2 / x)^2 - \kappa^4 x^4 / 8$ for
$\sqrt{1 + \kappa^2 x^2}$: for $\kappa \ne 0$, the remainder is not $o(x^2)$ on
$\mathcal{N}_{\ne}(0)$. -/
theorem not_sqrt_sub_literal_line531_isLittleO {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ ((fun x : ℝ ↦ √(1 + κ ^ 2 * x ^ 2) - (1 + (κ ^ 2 / x) ^ 2 - κ ^ 4 * x ^ 4 / 8))
        =o[𝓝[≠] 0] (fun x : ℝ ↦ x ^ 2)) := by
  intro ho
  have hx2 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hf0 := ho.tendsto_zero_of_tendsto hx2
  have hprod0 : Tendsto
      (fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) - (1 + (κ ^ 2 / x) ^ 2 - κ ^ 4 * x ^ 4 / 8)) * x ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using hf0.mul hx2
  have heq :
      (fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) - (1 + (κ ^ 2 / x) ^ 2 - κ ^ 4 * x ^ 4 / 8)) * x ^ 2)
      =ᶠ[𝓝[≠] 0]
      fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) - 1 + κ ^ 4 * x ^ 4 / 8) * x ^ 2 - κ ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    field_simp [hx]
    ring
  have ht_lim : Tendsto
      (fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) - 1 + κ ^ 4 * x ^ 4 / 8) * x ^ 2 - κ ^ 4)
      (𝓝[≠] 0) (𝓝 (-(κ ^ 4))) := by
    have hc : Continuous
        (fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) - 1 + κ ^ 4 * x ^ 4 / 8) * x ^ 2 - κ ^ 4) :=
      (((Continuous.sqrt (by fun_prop)).sub continuous_const).add (by fun_prop)).mul
        (by fun_prop) |>.sub continuous_const
    have hval : (√(1 + κ ^ 2 * (0 : ℝ) ^ 2) - 1 + κ ^ 4 * 0 ^ 4 / 8) * 0 ^ 2 - κ ^ 4 =
        -(κ ^ 4) := by
      norm_num
    rw [← hval]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq_lim := tendsto_nhds_unique (hprod0.congr' heq) ht_lim
  exact hκ (eq_zero_of_pow_eq_zero (by linarith : κ ^ 4 = 0))

/-- Concrete witness ($\kappa = 1/2$) disproving the literal expansion
$1 + (\kappa^2 / x)^2 - \kappa^4 x^4 / 8$. -/
theorem not_sqrt_sub_literal_line531_isLittleO_half :
    ¬ ((fun x : ℝ ↦
        √(1 + (1 / 2 : ℝ) ^ 2 * x ^ 2) -
          (1 + ((1 / 2 : ℝ) ^ 2 / x) ^ 2 - (1 / 2 : ℝ) ^ 4 * x ^ 4 / 8))
        =o[𝓝[≠] 0] (fun x : ℝ ↦ x ^ 2)) :=
  not_sqrt_sub_literal_line531_isLittleO (by norm_num)

/-! ### 9. Erratum 9 (Lines 605 and 622–628): Printed AB2 and RK4 Formulas -/

/-- The malformed two-step Adams–Bashforth update
$f_n + 1 + \frac{3}{2} h\,g_{\mathrm{next}} - \frac{1}{2} f_{\mathrm{pair}}$. -/
noncomputable def paperAB2Step (h f_curr g_next f_pair : ℝ) : ℝ :=
  f_curr + 1 + (3 / 2) * h * g_next - (1 / 2) * f_pair

/-- Unfolding of `paperAB2Step`. -/
lemma paperAB2Step_def (h f_curr g_next f_pair : ℝ) :
    paperAB2Step h f_curr g_next f_pair =
      f_curr + 1 + (3 / 2) * h * g_next - (1 / 2) * f_pair := by
  rfl

/-- Evaluation formula for `paperAB2Step`. -/
@[simp]
theorem paperAB2Step_apply (h f_curr g_next f_pair : ℝ) :
    paperAB2Step h f_curr g_next f_pair =
      f_curr + 1 + (3 / 2) * h * g_next - (1 / 2) * f_pair := by
  rw [paperAB2Step_def]

/-- `paperAB2Step` disagrees with `LinearMultistep.adamsBashforthStep ![3 / 2, -1 / 2]` even on
the zero ODE $G \equiv 0$. -/
theorem paperAB2Step_zero_rhs_ne_adamsBashforthStep (h f_curr : ℝ) :
    paperAB2Step h f_curr 0 0 ≠
      LinearMultistep.adamsBashforthStep ![3 / 2, -1 / 2] h f_curr ![0, 0] := by
  simp [LinearMultistep.adamsBashforthStep_apply, paperAB2Step_apply]

/-- Mismatch between `paperAB2Step` and `kappaAB2Step` on `kappaDecaySlope` at $\kappa = 1/2$,
$x_n = 0$, $h = 1/2$, under both readings of the trailing term (as $G_\kappa(0, 1) = -1$ or as
$f_0 = 1$). -/
theorem paperAB2Step_kappaDecay_ne_kappaAB2Step :
    paperAB2Step (1 / 2) 1
        (kappaDecaySlope (1 / 2) (1 / 2) (Real.kExp (1 / 2) (-1 / 2)))
        (kappaDecaySlope (1 / 2) 0 1) ≠
      kappaAB2Step (1 / 2) (1 / 2) (-1 / 2) 0 (Real.kExp (1 / 2) (1 / 2)) 1 ∧
    paperAB2Step (1 / 2) 1
        (kappaDecaySlope (1 / 2) (1 / 2) (Real.kExp (1 / 2) (-1 / 2))) 1 ≠
      kappaAB2Step (1 / 2) (1 / 2) (-1 / 2) 0 (Real.kExp (1 / 2) (1 / 2)) 1 := by
  have hg_lt : -1 < kappaDecaySlope (1 / 2) (1 / 2) (Real.kExp (1 / 2) (-1 / 2)) := by
    have hk_pos : 0 < Real.kExp (1 / 2) (-1 / 2) := Real.kExp_pos _ _
    have hk_lt1 : Real.kExp (1 / 2) (-1 / 2) < 1 := by
      simpa using Real.strictMono_kExp (1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
    have hsqrt_ge : 1 ≤ √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) :=
      Real.one_le_sqrt.mpr (by norm_num)
    have hdiv_lt : Real.kExp (1 / 2) (-1 / 2) / √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) < 1 :=
      (div_le_self hk_pos.le hsqrt_ge).trans_lt hk_lt1
    rw [kappaDecaySlope_apply]
    linarith
  have hk_half_lt2 : Real.kExp (1 / 2) (1 / 2) < 2 := by
    have hr : Real.kExp (1 / 2) (1 / 2) = (√(1 + (1 / 4 : ℝ) ^ 2) + 1 / 4) ^ 2 := by
      rw [Real.kExp_eq_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      norm_num [Real.rpow_two]
    have hsqrt_lt : √(1 + (1 / 4 : ℝ) ^ 2) < 9 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsq0 : 0 ≤ √(1 + (1 / 4 : ℝ) ^ 2) := Real.sqrt_nonneg _
    rw [hr]
    nlinarith
  have htrue_lt :
      kappaAB2Step (1 / 2) (1 / 2) (-1 / 2) 0 (Real.kExp (1 / 2) (1 / 2)) 1 < 3 / 4 := by
    rw [kappaAB2Step_apply]
    have hsqrt_ge : 1 ≤ √(1 + (1 / 2 : ℝ) ^ 2 * (-1 / 2 : ℝ) ^ 2) :=
      Real.one_le_sqrt.mpr (by norm_num)
    have hdiv_lt : Real.kExp (1 / 2) (1 / 2) / √(1 + (1 / 2 : ℝ) ^ 2 * (-1 / 2 : ℝ) ^ 2) < 2 :=
      (div_le_self (Real.kExp_pos _ _).le hsqrt_ge).trans_lt hk_half_lt2
    norm_num at hdiv_lt ⊢
    linarith
  have hG0 : kappaDecaySlope (1 / 2) 0 1 = -1 := by simp [kappaDecaySlope_apply]
  have hp1_gt : 3 / 4 < paperAB2Step (1 / 2) 1
      (kappaDecaySlope (1 / 2) (1 / 2) (Real.kExp (1 / 2) (-1 / 2)))
      (kappaDecaySlope (1 / 2) 0 1) := by
    rw [paperAB2Step_apply, hG0]
    linarith
  have hp2_gt : 3 / 4 < paperAB2Step (1 / 2) 1
      (kappaDecaySlope (1 / 2) (1 / 2) (Real.kExp (1 / 2) (-1 / 2))) 1 := by
    rw [paperAB2Step_apply]
    linarith
  exact ⟨ne_of_gt (htrue_lt.trans hp1_gt), ne_of_gt (htrue_lt.trans hp2_gt)⟩

/-- True `kappaAB2Step` consistency on the $\kappa$-decay ODE at $x = 0$: the difference quotient
converges to $f'(0) = -1$ as $h \to 0$. -/
theorem tendsto_kappaAB2Step_div_kappaDecay (κ : ℝ) :
    Tendsto (fun h : ℝ ↦ (kappaAB2Step κ h (-h) 0 (Real.kExp κ h) 1 - 1) / h)
      (𝓝[≠] 0) (𝓝 (-1)) := by
  have hGcont := continuous_kappaRHS κ
  have hGlim : Tendsto (fun h : ℝ ↦ kappaDecaySlope κ (-h) (Real.kExp κ h))
      (𝓝[≠] 0) (𝓝 (-1)) := by
    have hp : Tendsto (fun h : ℝ ↦ (-h, Real.kExp κ h)) (𝓝 0) (𝓝 (0, 1)) := by
      rw [nhds_prod_eq]
      simpa using (continuous_neg.tendsto 0).prodMk ((Real.continuous_kExp κ).tendsto 0)
    have hval : kappaDecaySlope κ 0 1 = -1 := by simp [kappaDecaySlope_apply]
    rw [← hval]
    exact ((hGcont.tendsto (0, 1)).comp hp).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun h : ℝ ↦ (3 / 2 : ℝ) * kappaDecaySlope κ 0 1 +
        (-1 / 2 : ℝ) * kappaDecaySlope κ (-h) (Real.kExp κ h))
      (𝓝[≠] 0) (𝓝 (-1)) := by
    have hG0 : kappaDecaySlope κ 0 1 = -1 := by simp [kappaDecaySlope_apply]
    have hadd :=
      (tendsto_const_nhds (x := (3 / 2 : ℝ) * kappaDecaySlope κ 0 1)).add
        (hGlim.const_mul (-1 / 2 : ℝ))
    refine hadd.trans_eq ?_
    rw [hG0]
    norm_num
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [kappaAB2Step_apply]
  simp only [ ← kappaDecaySlope_apply]
  field_simp [hh]
  ring

/-- Consistency divergence of `paperAB2Step` on `kappaDecaySlope κ` at $x = 0$: the difference
quotient diverges to $+\infty$ as $h \to 0^+$ under both readings of the trailing term. -/
theorem tendsto_paperAB2Step_div_kappaDecay_atTop (κ : ℝ) :
    Tendsto (fun h : ℝ ↦
        (paperAB2Step h 1 (kappaDecaySlope κ h (Real.kExp κ (-h)))
          (kappaDecaySlope κ 0 1) - 1) / h)
      (𝓝[>] 0) atTop ∧
    Tendsto (fun h : ℝ ↦
        (paperAB2Step h 1 (kappaDecaySlope κ h (Real.kExp κ (-h))) 1 - 1) / h)
      (𝓝[>] 0) atTop := by
  have hGcont := continuous_kappaRHS κ
  have hGlim : Tendsto (fun h : ℝ ↦ kappaDecaySlope κ h (Real.kExp κ (-h)))
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hp : Tendsto (fun h : ℝ ↦ (h, Real.kExp κ (-h))) (𝓝 0) (𝓝 (0, 1)) := by
      have hkneg : Continuous (fun h : ℝ ↦ Real.kExp κ (-h)) :=
        (Real.continuous_kExp κ).comp continuous_neg
      rw [nhds_prod_eq]
      simpa using (continuous_id.tendsto (0 : ℝ)).prodMk (hkneg.tendsto 0)
    have hval : kappaDecaySlope κ 0 1 = -1 := by simp [kappaDecaySlope_apply]
    rw [← hval]
    exact ((hGcont.tendsto (0, 1)).comp hp).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun h : ℝ ↦ h⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hG0 : kappaDecaySlope κ 0 1 = -1 := by simp [kappaDecaySlope_apply]
  refine ⟨?_, ?_⟩
  · have ht1 : Tendsto
        (fun h : ℝ ↦ (3 / 2 : ℝ) * h⁻¹ + (3 / 2 : ℝ) * kappaDecaySlope κ h (Real.kExp κ (-h)))
        (𝓝[>] 0) atTop :=
      (hinv.const_mul_atTop (by norm_num)).atTop_add (hGlim.const_mul (3 / 2 : ℝ))
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [paperAB2Step_apply, hG0]
    field_simp [hh.ne']
    ring
  · have ht2 : Tendsto
        (fun h : ℝ ↦ (1 / 2 : ℝ) * h⁻¹ + (3 / 2 : ℝ) * kappaDecaySlope κ h (Real.kExp κ (-h)))
        (𝓝[>] 0) atTop :=
      (hinv.const_mul_atTop (by norm_num)).atTop_add (hGlim.const_mul (3 / 2 : ℝ))
    refine ht2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [paperAB2Step_apply]
    field_simp [hh.ne']
    ring

/-- The four-stage Runge–Kutta step omitting the step size $h$ inside stages $K_2$, $K_3$, and
$K_4$. -/
noncomputable def paperRK4Step (G : ℝ → ℝ → ℝ) (h x y : ℝ) : ℝ :=
  y + (h / 6) *
    (G x y +
      2 * G (x + h / 2) (y + G x y / 2) +
      2 * G (x + h / 2) (y + G (x + h / 2) (y + G x y / 2) / 2) +
      G (x + h) (y + G (x + h / 2) (y + G (x + h / 2) (y + G x y / 2) / 2)))

/-- Unfolding of `paperRK4Step`. -/
lemma paperRK4Step_def (G : ℝ → ℝ → ℝ) (h x y : ℝ) :
    paperRK4Step G h x y =
      y + (h / 6) *
        (G x y +
          2 * G (x + h / 2) (y + G x y / 2) +
          2 * G (x + h / 2) (y + G (x + h / 2) (y + G x y / 2) / 2) +
          G (x + h) (y + G (x + h / 2) (y + G (x + h / 2) (y + G x y / 2) / 2))) := by
  rfl

/-- Evaluation formula for `paperRK4Step`. -/
@[simp]
theorem paperRK4Step_apply (G : ℝ → ℝ → ℝ) (h x y : ℝ) :
    paperRK4Step G h x y =
      y + (h / 6) *
        (G x y +
          2 * G (x + h / 2) (y + G x y / 2) +
          2 * G (x + h / 2) (y + G (x + h / 2) (y + G x y / 2) / 2) +
          G (x + h) (y + G (x + h / 2) (y + G (x + h / 2) (y + G x y / 2) / 2))) := by
  rw [paperRK4Step_def]

/-- Exact mismatch between `paperRK4Step` and the true `rk4Step` on `kappaDecaySlope (1 / 2)` at
$x = 0$, $y = 1$, $h = 1/2$. -/
theorem paperRK4Step_kappaDecay_ne_rk4Step :
    paperRK4Step (kappaDecaySlope (1 / 2)) (1 / 2) 0 1 ≠
      rk4Step (kappaDecaySlope (1 / 2)) (1 / 2) 0 1 := by
  let G : ℝ → ℝ → ℝ := kappaDecaySlope (1 / 2)
  let c1 : ℝ := (√(1 + (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2))⁻¹
  let c2 : ℝ := (√(1 + (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2))⁻¹
  have hc1_le : c1 ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hc2_le : c2 ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hc2_ge : 9 / 10 ≤ c2 := by
    have hsq : √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) ≤ (9 / 10 : ℝ)⁻¹ := by
      rw [show (9 / 10 : ℝ)⁻¹ = 10 / 9 by norm_num, Real.sqrt_le_left (by norm_num)]
      norm_num
    have hpos : 0 < √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    exact (le_inv_comm₀ (by norm_num) hpos).mpr hsq
  have hc1_ge : 9 / 10 ≤ c1 := by
    refine hc2_ge.trans ?_
    have hle : √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) ≤
        √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    have hpos1 : 0 < √(1 + (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    exact inv_anti₀ hpos1 hle
  have hG0 : G 0 1 = -1 := by simp [G, kappaDecaySlope_apply]
  have hGc1 : ∀ y : ℝ, G (1 / 4) y = -(y * c1) := fun y ↦ by
    simp [G, c1, kappaDecaySlope_apply, div_eq_mul_inv]
  have hGc2 : ∀ y : ℝ, G (1 / 2) y = -(y * c2) := fun y ↦ by
    simp [G, c2, kappaDecaySlope_apply, div_eq_mul_inv]
  have hrk4_le : rk4Step G (1 / 2) 0 1 ≤ 1 + (1 / 12 : ℝ) * (-13883 / 3200) := by
    rw [rk4Step_apply, rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply,
      rk4Stage1_apply, hG0]
    norm_num [smul_eq_mul]
    rw [hGc1 (3 / 4 : ℝ), hGc1 (1 + 1 / 4 * -((3 / 4 : ℝ) * c1)),
      hGc2 (1 + 1 / 2 * -((1 + 1 / 4 * -((3 / 4 : ℝ) * c1)) * c1))]
    set k2 : ℝ := -((3 / 4 : ℝ) * c1)
    set k3 : ℝ := -((1 + 1 / 4 * k2) * c1)
    set k4 : ℝ := -((1 + 1 / 2 * k3) * c2)
    have hk2_hi : k2 ≤ -27 / 40 := by dsimp [k2]; linarith
    have hk2_lo : -3 / 4 ≤ k2 := by dsimp [k2]; linarith
    have hk3_hi : k3 ≤ -117 / 160 := by dsimp [k3]; nlinarith
    have hk3_lo : -133 / 160 ≤ k3 := by dsimp [k3]; nlinarith
    have hk4_hi : k4 ≤ -1683 / 3200 := by dsimp [k4]; nlinarith
    have heq : 1 + (1 / 2 : ℝ) * (1 / 6 * (-1 + 2 * k2 + 2 * k3 + k4)) =
        1 + (1 / 12 : ℝ) * (-1 + 2 * k2 + 2 * k3 + k4) := by ring
    rw [heq]
    linarith
  have hpaper_ge : 1 + (1 / 12 : ℝ) * (-155 / 40) ≤ paperRK4Step G (1 / 2) 0 1 := by
    rw [paperRK4Step_apply]
    norm_num [hG0]
    rw [hGc1 (1 / 2 : ℝ), hGc1 (1 + -((1 / 2 : ℝ) * c1) / 2),
      hGc2 (1 + -((1 + -((1 / 2 : ℝ) * c1) / 2) * c1))]
    set K2 : ℝ := -((1 / 2 : ℝ) * c1)
    set K3 : ℝ := -((1 + K2 / 2) * c1)
    set K4 : ℝ := -((1 + K3) * c2)
    have hK2_hi : K2 ≤ -9 / 20 := by dsimp [K2]; linarith
    have hK2_lo : -1 / 2 ≤ K2 := by dsimp [K2]; linarith
    have hK3_hi : K3 ≤ -27 / 40 := by dsimp [K3]; nlinarith
    have hK3_lo : -31 / 40 ≤ K3 := by dsimp [K3]; nlinarith
    have hK4_lo : -13 / 40 ≤ K4 := by dsimp [K4]; nlinarith
    linarith
  have hsep : (1 : ℝ) + (1 / 12 : ℝ) * (-13883 / 3200) < 1 + (1 / 12 : ℝ) * (-155 / 40) := by
    norm_num
  exact ne_of_gt (hrk4_le.trans_lt (hsep.trans_le hpaper_ge))

/-- Exact evaluation of `paperRK4Step` on the linear decay ODE $y' = -y$ at $(0, 1)$:
$1 - \frac{5}{8} h$ instead of $1 - h + \frac{h^2}{2} - \frac{h^3}{6} + \frac{h^4}{24}$. -/
theorem paperRK4Step_linear_eq (h : ℝ) :
    paperRK4Step (fun _ y ↦ -y) h 0 1 = 1 - 5 / 8 * h := by
  rw [paperRK4Step_apply]
  ring

/-- On $y' = -y$, the consistency quotient of `paperRK4Step` converges to $-5/8$, not $-1$. -/
theorem tendsto_paperRK4Step_linear_consistency :
    Tendsto (fun h : ℝ ↦ (paperRK4Step (fun _ y ↦ -y) h 0 1 - 1) / h) (𝓝[≠] 0)
      (𝓝 (-(5 / 8 : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [paperRK4Step_linear_eq]
  field_simp [hh]
  ring

/-- Failure of first-order consistency for `paperRK4Step` on $y' = -y$. -/
theorem not_tendsto_paperRK4Step_linear_consistency :
    ¬ Tendsto (fun h : ℝ ↦ (paperRK4Step (fun _ y ↦ -y) h 0 1 - 1) / h) (𝓝[≠] 0) (𝓝 (-1)) := by
  intro h
  have heq := tendsto_nhds_unique h tendsto_paperRK4Step_linear_consistency
  norm_num at heq

/-- By contrast, true `rk4Step` satisfies first-order consistency on $y' = -y$. -/
theorem tendsto_rk4Step_linear_consistency :
    Tendsto (fun h : ℝ ↦ (rk4Step (fun _ y ↦ -y) h 0 1 - 1) / h) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hc : Continuous (fun h : ℝ ↦ -1 + h / 2 - h ^ 2 / 6 + h ^ 3 / 24) := by fun_prop
  have hlim : Tendsto (fun h : ℝ ↦ -1 + h / 2 - h ^ 2 / 6 + h ^ 3 / 24) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hstep : rk4Step (fun _ y ↦ -y) h 0 1 = rk4StabilityPoly (h * (-1)) * 1 := by
    simpa [neg_one_mul] using rk4Step_mul_autonomous (-1) h 0 1
  rw [hstep, rk4StabilityPoly_apply]
  field_simp [hh]
  ring

/-- Consistency failure of `paperRK4Step` directly on `kappaDecaySlope κ` for every
$\kappa \in \mathbb{R}$: the difference quotient converges to $-5/8$, not $-1$. -/
theorem tendsto_paperRK4Step_kappaDecay_consistency (κ : ℝ) :
    Tendsto (fun h : ℝ ↦ (paperRK4Step (kappaDecaySlope κ) h 0 1 - 1) / h)
      (𝓝[≠] 0) (𝓝 (-(5 / 8 : ℝ))) := by
  let G : ℝ → ℝ → ℝ := kappaDecaySlope κ
  have hGcont := continuous_kappaRHS κ
  let K2 : ℝ → ℝ := fun h ↦ G (0 + h / 2) (1 + G 0 1 / 2)
  let K3 : ℝ → ℝ := fun h ↦ G (0 + h / 2) (1 + K2 h / 2)
  let K4 : ℝ → ℝ := fun h ↦ G (0 + h) (1 + K3 h)
  have hG0 : G 0 1 = -1 := by simp [G, kappaDecaySlope_apply]
  have hK2c : Continuous K2 :=
    hGcont.comp ((continuous_const.add (continuous_id.div_const 2)).prodMk continuous_const)
  have hK2v : K2 0 = -(1 / 2) := by simp [K2, G, kappaDecaySlope_apply]; norm_num
  have hK3c : Continuous K3 :=
    hGcont.comp ((continuous_const.add (continuous_id.div_const 2)).prodMk
      (continuous_const.add (hK2c.div_const 2)))
  have hK3v : K3 0 = -(3 / 4) := by
    dsimp [K3]
    rw [hK2v]
    simp [G, kappaDecaySlope_apply]
    norm_num
  have hK4c : Continuous K4 :=
    hGcont.comp ((continuous_const.add continuous_id).prodMk (continuous_const.add hK3c))
  have hK4v : K4 0 = -(1 / 4) := by
    dsimp [K4]
    rw [hK3v]
    simp [G, kappaDecaySlope_apply]
    norm_num
  have havgc : Continuous (fun h : ℝ ↦ (G 0 1 + 2 * K2 h + 2 * K3 h + K4 h) / 6) :=
    (((continuous_const.add (continuous_const.mul hK2c)).add
      (continuous_const.mul hK3c)).add hK4c).div_const 6
  have havgv : (G 0 1 + 2 * K2 0 + 2 * K3 0 + K4 0) / 6 = -(5 / 8) := by
    rw [hG0, hK2v, hK3v, hK4v]
    norm_num
  have hlim : Tendsto (fun h : ℝ ↦ (G 0 1 + 2 * K2 h + 2 * K3 h + K4 h) / 6)
      (𝓝[≠] 0) (𝓝 (-(5 / 8 : ℝ))) := by
    rw [← havgv]
    exact (havgc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [paperRK4Step_apply]
  dsimp [K2, K3, K4, G]
  field_simp [hh]
  ring

/-- `paperRK4Step` fails first-order consistency on `kappaDecaySlope κ` for every
$\kappa \in \mathbb{R}$. -/
theorem not_tendsto_paperRK4Step_kappaDecay_consistency (κ : ℝ) :
    ¬ Tendsto (fun h : ℝ ↦ (paperRK4Step (kappaDecaySlope κ) h 0 1 - 1) / h)
      (𝓝[≠] 0) (𝓝 (-1)) := by
  intro h
  have heq := tendsto_nhds_unique h (tendsto_paperRK4Step_kappaDecay_consistency κ)
  norm_num at heq

/-- By contrast, true `rk4Step` satisfies first-order consistency on `kappaDecaySlope κ` for
every $\kappa \in \mathbb{R}$. -/
theorem tendsto_rk4Step_kappaDecay_consistency (κ : ℝ) :
    Tendsto (fun h : ℝ ↦ (rk4Step (kappaDecaySlope κ) h 0 1 - 1) / h)
      (𝓝[≠] 0) (𝓝 (-1)) := by
  let G : ℝ → ℝ → ℝ := kappaDecaySlope κ
  have hGcont := continuous_kappaRHS κ
  have hkc : Continuous (fun h : ℝ ↦ rk4Increment G h 0 1) := by
    have hk1 : Continuous (fun _ : ℝ ↦ rk4Stage1 G 0 1) := continuous_const
    have hk2 : Continuous (fun h : ℝ ↦ rk4Stage2 G h 0 1) := by
      simp only [rk4Stage2_apply, zero_add]
      exact hGcont.comp ((continuous_id.div_const 2).prodMk
        (continuous_const.add ((continuous_id.div_const 2).mul hk1)))
    have hk3 : Continuous (fun h : ℝ ↦ rk4Stage3 G h 0 1) := by
      simp only [rk4Stage3_apply, zero_add]
      exact hGcont.comp ((continuous_id.div_const 2).prodMk
        (continuous_const.add ((continuous_id.div_const 2).mul hk2)))
    have hk4 : Continuous (fun h : ℝ ↦ rk4Stage4 G h 0 1) := by
      simp only [rk4Stage4_apply, zero_add]
      exact hGcont.comp (continuous_id.prodMk (continuous_const.add (continuous_id.mul hk3)))
    have hfun : (fun h : ℝ ↦ rk4Increment G h 0 1) =
        fun h ↦ (1 / 6 : ℝ) * (rk4Stage1 G 0 1 + 2 * rk4Stage2 G h 0 1 +
          2 * rk4Stage3 G h 0 1 + rk4Stage4 G h 0 1) := by
      ext h
      simp [rk4Increment_apply, smul_eq_mul]
    rw [hfun]
    exact continuous_const.mul (((hk1.add (continuous_const.mul hk2)).add
      (continuous_const.mul hk3)).add hk4)
  have hk0 : rk4Increment G 0 0 1 = -1 := by
    rw [rk4Increment_zero]
    simp [G, kappaDecaySlope_apply]
  have hlim : Tendsto (fun h : ℝ ↦ rk4Increment G h 0 1) (𝓝[≠] 0) (𝓝 (-1)) := by
    rw [← hk0]
    exact (hkc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [rk4Step_apply]
  simp only [smul_eq_mul]
  field_simp [hh]
  ring

end Papers.arxiv_2409_16372
