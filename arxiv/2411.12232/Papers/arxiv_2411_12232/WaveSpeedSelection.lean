module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v1), https://arxiv.org/abs/2411.12232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12232.PhaseSpace
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Wavespeed Selection Criteria, Near-`V`-Axis Trichotomy, and Degenerate-Diffusion Tail

This module formalizes under standard Lean axioms the traveling-wave speed selection laws,
oscillatory-to-monotone threshold `V_c = 1 - c / 2`, near-`V`-axis two-mode asymptotic sign and
decay-rate trichotomy, and degenerate-diffusion (`V_∞ = 1`) algebraic far-field expansion for the
acid-mediated cancer invasion ODE studied by Yuhui Chen and Michael C. Dallaston
(`arXiv:2411.12232v1`).

## Main declarations

* `Papers.arxiv_2411_12232.exponentialDecayWaveSpeed`,
  `Papers.arxiv_2411_12232.supercriticalDecayThreshold`,
  `Papers.arxiv_2411_12232.criticalResidentThreshold`,
  `Papers.arxiv_2411_12232.monotoneThresholdWaveSpeed`: wavespeed selection laws (`eq:speed1`,
  `eq:stupidSpeed`, `eq:Vc`, `eq:speed2`) and exact eigenvalue-matching equivalences.
* `Papers.arxiv_2411_12232.residentComplexEig_nonreal_iff`,
  `Papers.arxiv_2411_12232.oscillatory_linear_solution_takes_neg_U`: complex-conjugate spiral
  regime `V_∞ < V_c` and rigorous sign-change obstruction to physical nonnegativity.
* `Papers.arxiv_2411_12232.nearVAxisLinearProfile`,
  `Papers.arxiv_2411_12232.eventually_neg_of_nearVAxisAsymp_pos_r2`,
  `Papers.arxiv_2411_12232.eventually_pos_slow_of_nearVAxisAsymp_neg_r2`,
  `Papers.arxiv_2411_12232.eventually_pos_fast_of_nearVAxisAsymp_zero_r2`: two-mode linearized
  far-field profile (`eq:nearVaxisExpansion`) and exact sign/decay-rate trichotomy separating
  `r₂ > 0` (`U < 0`), `r₂ < 0` (slow positive decay `-λ₂'`), and `r₂ = 0, r₃ < 0` at `V_∞ = V_s`
  (fast positive decay `-λ₃' > -λ₂'`).
* `Papers.arxiv_2411_12232.degenerateAlgebraicProfile`,
  `Papers.arxiv_2411_12232.degenerateAlgebraicProfile_residual_zero_one`,
  `Papers.arxiv_2411_12232.degenerateAlgebraicProfile_residual_two`: algebraic far-field
  expansion at `V_∞ = 1` with exact `-c W - U (1 - V) = 0` cancellation and asymptotic ODE
  residuals.

## Source correspondence

* Section 3 (`article.tex`, lines 262--297): `eq:speed1`, `eq:stupidSpeed`, `eq:Vc`, `eq:speed2`,
  spiral sign-change obstruction, and `eq:nearVaxisExpansion`.
* Section 5 (`article.tex`, lines 501--505, 518--522): wavespeed selection summary and algebraic
  far-field expansion at `V_∞ = 1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Filter Matrix Set Topology
open scoped Asymptotics Matrix

/-! ### 1. Wavespeed Selection Formulas and Critical Thresholds -/

/-- Wavespeed `c = (1 - V_∞) (a + 1 / a)` selected by slow exponential decay `u(x, 0) ~ e^{-a x}`
(`eq:speed1`). -/
def exponentialDecayWaveSpeed (V_inf a : ℝ) : ℝ := (1 - V_inf) * (a + 1 / a)

theorem exponentialDecayWaveSpeed_def (V_inf a : ℝ) :
    exponentialDecayWaveSpeed V_inf a = (1 - V_inf) * (a + 1 / a) := by rfl

/-- Supercritical decay-rate threshold `a_*(V_∞) = 1 / (1 - V_∞) - √(1 / (1 - V_∞)² - 1)` below
which `exponentialDecayWaveSpeed V_∞ a > 2` (`eq:stupidSpeed`). -/
def supercriticalDecayThreshold (V_inf : ℝ) : ℝ :=
  1 / (1 - V_inf) - Real.sqrt (1 / (1 - V_inf) ^ 2 - 1)

theorem supercriticalDecayThreshold_def (V_inf : ℝ) :
    supercriticalDecayThreshold V_inf =
      1 / (1 - V_inf) - Real.sqrt (1 / (1 - V_inf) ^ 2 - 1) := by rfl

/-- Critical resident density `V_c(c) = 1 - c / 2` separating oscillatory spirals (`V_∞ < V_c`)
from monotone real exponential decay (`V_c ≤ V_∞ < 1`) (`eq:Vc`). -/
def criticalResidentThreshold (c : ℝ) : ℝ := 1 - c / 2

theorem criticalResidentThreshold_def (c : ℝ) : criticalResidentThreshold c = 1 - c / 2 := by rfl

/-- Minimum monotone-decay wavespeed `c = 2 (1 - V_∞)` at `V_∞ = V_c` (`eq:speed2`). -/
def monotoneThresholdWaveSpeed (V_inf : ℝ) : ℝ := 2 * (1 - V_inf)

theorem monotoneThresholdWaveSpeed_def (V_inf : ℝ) :
    monotoneThresholdWaveSpeed V_inf = 2 * (1 - V_inf) := by rfl

/-- Equivalence `𝒞 = 1 ↔ V_∞ = V_c(c)` for `V_∞ < 1`. -/
theorem residentSpeedRatio_eq_one_iff {c V_inf : ℝ} (hV : V_inf < 1) :
    residentSpeedRatio c V_inf = 1 ↔ V_inf = criticalResidentThreshold c := by
  rw [residentSpeedRatio_def, criticalResidentThreshold_def, div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

/-- Equivalence `𝒞 = 1 ↔ c = 2 (1 - V_∞)` (`eq:speed2`) for `V_∞ < 1`. -/
theorem residentSpeedRatio_eq_one_iff_speed {c V_inf : ℝ} (hV : V_inf < 1) :
    residentSpeedRatio c V_inf = 1 ↔ c = monotoneThresholdWaveSpeed V_inf := by
  rw [residentSpeedRatio_def, monotoneThresholdWaveSpeed_def, div_eq_one_iff_eq (by linarith)]

/-- Equivalence `1 < 𝒞 ↔ V_c(c) < V_∞` for `V_∞ < 1`. -/
theorem one_lt_residentSpeedRatio_iff {c V_inf : ℝ} (hV : V_inf < 1) :
    1 < residentSpeedRatio c V_inf ↔ criticalResidentThreshold c < V_inf := by
  rw [residentSpeedRatio_def, criticalResidentThreshold_def, one_lt_div (by linarith)]
  constructor <;> intro h <;> linarith

/-- Equivalence `𝒞 < 1 ↔ V_∞ < V_c(c)` for `V_∞ < 1`. -/
theorem residentSpeedRatio_lt_one_iff {c V_inf : ℝ} (hV : V_inf < 1) :
    residentSpeedRatio c V_inf < 1 ↔ V_inf < criticalResidentThreshold c := by
  rw [residentSpeedRatio_def, criticalResidentThreshold_def, div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

private lemma ratio_eq_avg_of_c_eq {c V_inf a : ℝ} (hden : 1 - V_inf ≠ 0) (ha0 : 0 < a)
    (hc : c = exponentialDecayWaveSpeed V_inf a) :
    residentSpeedRatio c V_inf = (a + 1 / a) / 2 ∧ 1 ≤ residentSpeedRatio c V_inf := by
  have hC_eq : residentSpeedRatio c V_inf = (a + 1 / a) / 2 := by
    rw [residentSpeedRatio_def, hc, exponentialDecayWaveSpeed_def]; field_simp [hden]
  refine ⟨hC_eq, ?_⟩; rw [hC_eq]
  have hdiff : (a + 1 / a) / 2 - 1 = (a - 1) ^ 2 / (2 * a) := by field_simp [ha0.ne']; ring
  linarith [div_nonneg (sq_nonneg (a - 1)) (by positivity : 0 ≤ 2 * a)]

private lemma c_eq_expDecay_of_sq_sub {c V_inf a : ℝ} (hden : 1 - V_inf ≠ 0) (ha0 : 0 < a)
    (hsq : residentSpeedRatio c V_inf ^ 2 - 1 = (residentSpeedRatio c V_inf - a) ^ 2) :
    c = exponentialDecayWaveSpeed V_inf a := by
  have hC_eq : 2 * residentSpeedRatio c V_inf = a + 1 / a := by field_simp [ha0.ne']; linarith
  rw [residentSpeedRatio_def] at hC_eq
  rw [exponentialDecayWaveSpeed_def, ← hC_eq]; field_simp [hden]

/-- **Exact Wavespeed Selection Equivalence (`eq:speed1`)**: for `V_∞ < 1` and `0 < a ≤ 1`,
`1 ≤ 𝒞 ∧ -λ₂' = a ↔ c = (1 - V_∞) (a + 1 / a)`. -/
theorem neg_residentEig2_eq_iff_exponentialDecayWaveSpeed {c V_inf a : ℝ}
    (hV : V_inf < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 ≤ residentSpeedRatio c V_inf ∧ -residentEig2 c V_inf = a) ↔
      c = exponentialDecayWaveSpeed V_inf a := by
  have hden : 0 < 1 - V_inf := sub_pos.mpr hV
  constructor
  · rintro ⟨hC, heq⟩
    have hsqrt : Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1) =
        residentSpeedRatio c V_inf - a := by rw [residentEig2_def] at heq; linarith
    exact c_eq_expDecay_of_sq_sub hden.ne' ha0 (by rw [← hsqrt, Real.sq_sqrt (by nlinarith)])
  · intro hc; obtain ⟨hC_eq, hC_ge⟩ := ratio_eq_avg_of_c_eq hden.ne' ha0 hc; refine ⟨hC_ge, ?_⟩
    have hsq_id : residentSpeedRatio c V_inf ^ 2 - 1 = ((1 / a - a) / 2) ^ 2 := by
      rw [hC_eq]; field_simp [ha0.ne']; ring
    have hle : a ≤ 1 / a := (le_div_iff₀ ha0).mpr (by nlinarith)
    rw [residentEig2_def, hsq_id, Real.sqrt_sq (by linarith), hC_eq]; ring

/-- Fast-mode companion to `eq:speed1`: for `a ≥ 1`,
`1 ≤ 𝒞 ∧ -λ₃' = a ↔ c = (1 - V_∞) (a + 1 / a)`. -/
theorem neg_residentEig3_eq_iff_exponentialDecayWaveSpeed {c V_inf a : ℝ}
    (hV : V_inf < 1) (ha1 : 1 ≤ a) :
    (1 ≤ residentSpeedRatio c V_inf ∧ -residentEig3 c V_inf = a) ↔
      c = exponentialDecayWaveSpeed V_inf a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hden : 0 < 1 - V_inf := sub_pos.mpr hV
  constructor
  · rintro ⟨hC, heq⟩
    have hsqrt : Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1) =
        a - residentSpeedRatio c V_inf := by rw [residentEig3_def] at heq; linarith
    exact c_eq_expDecay_of_sq_sub hden.ne' ha0 (by
      rw [← Real.sq_sqrt (by nlinarith : 0 ≤ residentSpeedRatio c V_inf ^ 2 - 1), hsqrt]; ring)
  · intro hc; obtain ⟨hC_eq, hC_ge⟩ := ratio_eq_avg_of_c_eq hden.ne' ha0 hc; refine ⟨hC_ge, ?_⟩
    have hsq_id : residentSpeedRatio c V_inf ^ 2 - 1 = ((a - 1 / a) / 2) ^ 2 := by
      rw [hC_eq]; field_simp [ha0.ne']; ring
    have hle : 1 / a ≤ a := (div_le_iff₀ ha0).mpr (by nlinarith)
    rw [residentEig3_def, hsq_id, Real.sqrt_sq (by linarith), hC_eq]; ring

/-- For `V_∞ < 1` and `a > 0`,
`monotoneThresholdWaveSpeed V_∞ ≤ exponentialDecayWaveSpeed V_∞ a`. -/
theorem monotoneThresholdWaveSpeed_le_exponentialDecayWaveSpeed {V_inf a : ℝ}
    (hV : V_inf < 1) (ha : 0 < a) :
    monotoneThresholdWaveSpeed V_inf ≤ exponentialDecayWaveSpeed V_inf a := by
  have hden : 0 < 1 - V_inf := sub_pos.mpr hV
  have hge : 2 ≤ a + 1 / a := by
    have : a + 1 / a - 2 = (a - 1) ^ 2 / a := by field_simp [ha.ne']; ring
    linarith [div_nonneg (sq_nonneg (a - 1)) ha.le]
  rw [monotoneThresholdWaveSpeed_def, exponentialDecayWaveSpeed_def]
  linarith [mul_le_mul_of_nonneg_left hge hden.le]

/-- Strict inequality `monotoneThresholdWaveSpeed V_∞ < exponentialDecayWaveSpeed V_∞ a` whenever
`V_∞ < 1`, `a > 0`, and `a ≠ 1`. -/
theorem monotoneThresholdWaveSpeed_lt_exponentialDecayWaveSpeed {V_inf a : ℝ}
    (hV : V_inf < 1) (ha : 0 < a) (hne : a ≠ 1) :
    monotoneThresholdWaveSpeed V_inf < exponentialDecayWaveSpeed V_inf a := by
  have hden : 0 < 1 - V_inf := sub_pos.mpr hV
  have hgt : 2 < a + 1 / a := by
    have hid : a + 1 / a - 2 = (a - 1) ^ 2 / a := by field_simp [ha.ne']; ring
    linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) ha]
  rw [monotoneThresholdWaveSpeed_def, exponentialDecayWaveSpeed_def]
  linarith [mul_lt_mul_of_pos_left hgt hden]

/-- For `0 < V_∞ < 1`, `0 < supercriticalDecayThreshold V_∞`. -/
theorem supercriticalDecayThreshold_pos {V_inf : ℝ} (_hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    0 < supercriticalDecayThreshold V_inf := by
  rw [supercriticalDecayThreshold_def]
  have hm : 1 < 1 / (1 - V_inf) := one_lt_one_div (sub_pos.mpr hV1) (by linarith)
  have hsq_eq : (1 / (1 - V_inf)) ^ 2 = 1 / (1 - V_inf) ^ 2 := _root_.one_div_pow _ 2
  have hsqrt : Real.sqrt (1 / (1 - V_inf) ^ 2 - 1) < 1 / (1 - V_inf) :=
    (Real.sqrt_lt' (by linarith : 0 < 1 / (1 - V_inf))).mpr (by linarith [hsq_eq])
  linarith

/-- For `0 < V_∞ < 1`, `supercriticalDecayThreshold V_∞ < 1`. -/
theorem supercriticalDecayThreshold_lt_one {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    supercriticalDecayThreshold V_inf < 1 := by
  rw [supercriticalDecayThreshold_def]
  have hm : 1 < 1 / (1 - V_inf) := one_lt_one_div (sub_pos.mpr hV1) (by linarith)
  have hsq_eq : (1 / (1 - V_inf)) ^ 2 = 1 / (1 - V_inf) ^ 2 := _root_.one_div_pow _ 2
  have hlt : 1 / (1 - V_inf) - 1 < Real.sqrt (1 / (1 - V_inf) ^ 2 - 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 / (1 - V_inf) - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hsq_eq])
  linarith

/-- **Supercritical Speed Condition (`eq:stupidSpeed`)**: for `0 < V_∞ < 1` and `0 < a ≤ 1`,
`2 < (1 - V_∞)(a + 1 / a) ↔ a < supercriticalDecayThreshold V_∞`. -/
theorem two_lt_exponentialDecayWaveSpeed_iff {V_inf a : ℝ}
    (_hV0 : 0 < V_inf) (hV1 : V_inf < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    2 < exponentialDecayWaveSpeed V_inf a ↔ a < supercriticalDecayThreshold V_inf := by
  let m : ℝ := 1 / (1 - V_inf)
  have hm : 1 < m := one_lt_one_div (sub_pos.mpr hV1) (by linarith [hV1])
  have heq_speed : 2 < exponentialDecayWaveSpeed V_inf a ↔ m ^ 2 - 1 < (m - a) ^ 2 := by
    rw [exponentialDecayWaveSpeed_def]
    have hmul : (2 < (1 - V_inf) * (a + 1 / a)) ↔ 2 * m < a + 1 / a := by
      rw [show 1 - V_inf = m⁻¹ by simp [m], inv_mul_eq_div, lt_div_iff₀ (by linarith : 0 < m)]
    have hquad : 2 * m < a + 1 / a ↔ 2 * m * a < a ^ 2 + 1 := by
      have hid : a + 1 / a - 2 * m = (a ^ 2 + 1 - 2 * m * a) / a := by field_simp [ha0.ne']
      rw [← sub_pos, hid, div_pos_iff_of_pos_right ha0, sub_pos]
    rw [hmul, hquad]; constructor <;> intro h <;> nlinarith
  rw [heq_speed, supercriticalDecayThreshold_def, ← Real.sqrt_lt' (by linarith : 0 < m - a),
    show 1 / (1 - V_inf) ^ 2 = m ^ 2 by simp [m]]
  change Real.sqrt (m ^ 2 - 1) < m - a ↔ a < m - Real.sqrt (m ^ 2 - 1)
  constructor <;> intro h <;> linarith

/-! ### 2. Spiral Non-Positivity Obstruction and Near-`V`-Axis Trichotomy -/

/-- The non-zero eigenvalues of `residentJacobian γ c V_inf` are strictly non-real complex
conjugates iff `V_inf < criticalResidentThreshold c` (`0 < c`, `V_inf < 1`). -/
theorem residentComplexEig_nonreal_iff {c V_inf : ℝ} (hc : 0 < c) (hV : V_inf < 1) :
    (residentComplexEigPlus c V_inf).im ≠ 0 ↔ V_inf < criticalResidentThreshold c := by
  have hC0 : 0 < residentSpeedRatio c V_inf := by
    rw [residentSpeedRatio_def]; exact div_pos hc (by linarith : 0 < 2 * (1 - V_inf))
  rw [residentComplexEigPlus_def]
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
    Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, one_mul, zero_add, ne_eq]
  rw [← residentSpeedRatio_lt_one_iff hV]
  constructor
  · intro h; by_contra hle; push Not at hle; exact h (Real.sqrt_eq_zero_of_nonpos (by nlinarith))
  · intro h; exact (Real.sqrt_pos.mpr (by nlinarith)).ne'

/-- Any nontrivial damped oscillatory mode `z ↦ e^{-C z} (a cos (ω z) + b sin (ω z))` (`ω > 0`)
takes strictly negative values at arbitrarily large `z`. -/
theorem exists_neg_oscillatory_mode (C : ℝ) {ω a b : ℝ} (hω : 0 < ω) (hab : a ≠ 0 ∨ b ≠ 0)
    (Z : ℝ) :
    ∃ z ≥ Z, Real.exp (-C * z) * (a * Real.cos (ω * z) + b * Real.sin (ω * z)) < 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Z * ω / (2 * Real.pi))
  let z₀ : ℝ := (2 * (k : ℝ) * Real.pi) / ω
  have hk_ge : Z ≤ z₀ := by
    rw [le_div_iff₀ hω]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
    nlinarith
  have harg0 : ω * z₀ = (k : ℝ) * (2 * Real.pi) := by dsimp [z₀]; field_simp [hω.ne']
  have hcos0 : Real.cos (ω * z₀) = 1 := by rw [harg0, Real.cos_nat_mul_two_pi]
  have hsin0 : Real.sin (ω * z₀) = 0 := by
    have h := Real.sin_nat_mul_pi (2 * k); push_cast at h
    rwa [harg0, show (k : ℝ) * (2 * Real.pi) = 2 * (k : ℝ) * Real.pi by ring]
  have neg_of_nz : ∀ z, Z ≤ z → a * Real.cos (ω * z) + b * Real.sin (ω * z) ≠ 0 →
      ∃ z' ≥ Z, Real.exp (-C * z') * (a * Real.cos (ω * z') + b * Real.sin (ω * z')) < 0 := by
    intro z hz hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨z, hz, mul_neg_of_pos_of_neg (Real.exp_pos _) hlt⟩
    · refine ⟨z + Real.pi / ω, le_trans hz (by linarith [div_pos Real.pi_pos hω]), ?_⟩
      rw [show ω * (z + Real.pi / ω) = ω * z + Real.pi by field_simp [hω.ne'],
        Real.cos_add_pi, Real.sin_add_pi]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  rcases hab with ha | hb
  · exact neg_of_nz z₀ hk_ge (by simp [hcos0, hsin0, ha])
  · let z₁ : ℝ := z₀ + Real.pi / (2 * ω)
    have harg1 : ω * z₁ = ω * z₀ + Real.pi / 2 := by dsimp [z₁]; field_simp [hω.ne']
    have hz₁_ge : Z ≤ z₁ :=
      le_trans hk_ge (by linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * ω)])
    exact neg_of_nz z₁ hz₁_ge (by simp [harg1, Real.cos_add, Real.sin_add, hcos0, hsin0, hb])

private theorem tendsto_exp_neg_mul_trig_zero {C : ℝ} (hC : 0 < C) (ω A B : ℝ) :
    Tendsto (fun z : ℝ ↦ Real.exp (-C * z) * (A * Real.cos (ω * z) + B * Real.sin (ω * z)))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-C * z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hC))
  refine squeeze_zero_norm (a := fun z ↦ (|A| + |B|) * Real.exp (-C * z)) (fun z ↦ ?_)
    (by simpa using (tendsto_const_nhds (x := |A| + |B|)).mul hexp)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htr : |A * Real.cos (ω * z) + B * Real.sin (ω * z)| ≤ |A| + |B| :=
    (abs_add_le _ _).trans (by
      simpa [abs_mul] using add_le_add
        (mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg B) (Real.abs_sin_le_one _)))
  nlinarith [Real.exp_pos (-C * z)]

/-- **Spiral Non-Positivity Obstruction (`V_∞ < V_c`, `article.tex:279--280`)**: whenever
`V_∞ < criticalResidentThreshold c` (`0 < c`, `V_∞ < 1`), every nontrivial oscillatory linear mode
about `(0, V_∞, 0)` solves `y' = residentJacobian γ c V_∞ *ᵥ y`, decays to `0` at `+∞`, and
takes strictly negative `U`-component values at arbitrarily large `z`. -/
theorem oscillatory_linear_solution_takes_neg_U {γ c V_inf a b : ℝ}
    (hc : 0 < c) (hV : V_inf < 1) (hVc : V_inf < criticalResidentThreshold c)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    let C := residentSpeedRatio c V_inf
    let ω := Real.sqrt (1 - C ^ 2)
    let u : ℝ → ℝ := fun z ↦ Real.exp (-C * z) * (a * Real.cos (ω * z) + b * Real.sin (ω * z))
    let w : ℝ → ℝ := deriv u
    let y : ℝ → (Fin 3 → ℝ) := fun z ↦ ![u z, -((γ / c) * V_inf) * (w z + 2 * C * u z), w z]
    (∀ z : ℝ, HasDerivAt y (residentJacobian γ c V_inf *ᵥ y z) z) ∧
      Tendsto y atTop (𝓝 0) ∧ (∀ Z : ℝ, ∃ z ≥ Z, y z 0 < 0) := by
  intro C ω u w y
  have hC0 : 0 < C := by
    change 0 < residentSpeedRatio c V_inf
    rw [residentSpeedRatio_def]; exact div_pos hc (by linarith : 0 < 2 * (1 - V_inf))
  have hC1 : C < 1 := (residentSpeedRatio_lt_one_iff hV).mpr hVc
  have hω : 0 < ω := Real.sqrt_pos.mpr (by nlinarith)
  have hω_sq : ω ^ 2 = 1 - C ^ 2 := Real.sq_sqrt (by nlinarith)
  have hratio : c / (1 - V_inf) = 2 * C := by
    change c / (1 - V_inf) = 2 * residentSpeedRatio c V_inf
    rw [residentSpeedRatio_def]; field_simp [sub_ne_zero.mpr (ne_of_lt hV).symm]
  have hasDeriv_osc : ∀ A B z : ℝ, HasDerivAt
      (fun s ↦ Real.exp (-C * s) * (A * Real.cos (ω * s) + B * Real.sin (ω * s)))
      (Real.exp (-C * z) *
        ((-C * A + ω * B) * Real.cos (ω * z) + (-ω * A - C * B) * Real.sin (ω * z))) z := by
    intro A B z
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-C * s)) (-C * Real.exp (-C * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-C)).exp
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * z)) z := by
      simpa [mul_comm, mul_neg] using ((hasDerivAt_id z).const_mul ω).cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul ω).sin
    convert hexp.mul ((hcos.const_mul A).add (hsin.const_mul B)) using 1
    simp only [Pi.add_apply]; ring
  have hw_eq : w = fun z ↦ Real.exp (-C * z) *
      ((-C * a + ω * b) * Real.cos (ω * z) + (-ω * a - C * b) * Real.sin (ω * z)) :=
    funext fun z ↦ (hasDeriv_osc a b z).deriv
  have hw_deriv : ∀ z : ℝ, HasDerivAt w (-u z - 2 * C * w z) z := fun z ↦ by
    rw [hw_eq]; have hd := hasDeriv_osc (-C * a + ω * b) (-ω * a - C * b) z
    rwa [show Real.exp (-C * z) *
        ((-C * (-C * a + ω * b) + ω * (-ω * a - C * b)) * Real.cos (ω * z) +
          (-ω * (-C * a + ω * b) - C * (-ω * a - C * b)) * Real.sin (ω * z)) =
        -u z - 2 * C * (Real.exp (-C * z) *
          ((-C * a + ω * b) * Real.cos (ω * z) + (-ω * a - C * b) * Real.sin (ω * z))) by
      dsimp only [u]; linear_combination
        -Real.exp (-C * z) * (a * Real.cos (ω * z) + b * Real.sin (ω * z)) * hω_sq] at hd
  refine ⟨fun z ↦ hasDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_pi.mpr fun i : Fin 3 ↦
    hasDerivAt_iff_hasFDerivAt.mp
      (?_ : HasDerivAt (fun s ↦ y s i) ((residentJacobian γ c V_inf *ᵥ y z) i) z)).congr_fderiv
    (by ext s; simp)), ?_, fun Z ↦ exists_neg_oscillatory_mode C hω hab Z⟩
  · fin_cases i
    · change HasDerivAt (fun s ↦ u s) ((residentJacobian γ c V_inf *ᵥ y z) 0) z
      dsimp only [u]; simpa [y, hw_eq] using hasDeriv_osc a b z
    · have hv := ((hw_deriv z).add ((hasDeriv_osc a b z).const_mul (2 * C))).const_mul
        (-((γ / c) * V_inf))
      rwa [show -((γ / c) * V_inf) * (-u z - 2 * C * w z + 2 * C * (Real.exp (-C * z) *
          ((-C * a + ω * b) * Real.cos (ω * z) + (-ω * a - C * b) * Real.sin (ω * z)))) =
          (residentJacobian γ c V_inf *ᵥ y z) 1 by rw [← congrFun hw_eq z]; simp [y]] at hv
    · have hd := hw_deriv z
      rwa [show -u z - 2 * C * w z = (residentJacobian γ c V_inf *ᵥ y z) 2 by
        simp [y, hratio]] at hd
  · have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_exp_neg_mul_trig_zero hC0 ω a b
    have hw_lim : Tendsto w atTop (𝓝 0) := by
      rw [hw_eq]; exact tendsto_exp_neg_mul_trig_zero hC0 ω (-C * a + ω * b) (-ω * a - C * b)
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact hu_lim
    · simpa [y] using (tendsto_const_nhds (x := -((γ / c) * V_inf))).mul
        (hw_lim.add ((tendsto_const_nhds (x := 2 * C)).mul hu_lim))
    · exact hw_lim

/-- Two-mode linearized asymptotic profile near the `V`-axis for `V_c < V_∞ < 1`
(`eq:nearVaxisExpansion`): `(0, V_∞, 0) + r₂ e^{λ₂' z} E₂' + r₃ e^{λ₃' z} E₃'`. -/
def nearVAxisLinearProfile (γ c V_inf r₂ r₃ z : ℝ) : Fin 3 → ℝ :=
  residentEquilibrium V_inf +
    (r₂ * Real.exp (residentEig2 c V_inf * z)) • residentEigvec2 γ c V_inf +
    (r₃ * Real.exp (residentEig3 c V_inf * z)) • residentEigvec3 γ c V_inf

theorem nearVAxisLinearProfile_def (γ c V_inf r₂ r₃ z : ℝ) :
    nearVAxisLinearProfile γ c V_inf r₂ r₃ z = residentEquilibrium V_inf +
      (r₂ * Real.exp (residentEig2 c V_inf * z)) • residentEigvec2 γ c V_inf +
      (r₃ * Real.exp (residentEig3 c V_inf * z)) • residentEigvec3 γ c V_inf := by rfl

private lemma hasDerivAt_smul_exp_vec (r lam z : ℝ) (v : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ (r * Real.exp (lam * s)) • v)
      ((r * lam * Real.exp (lam * z)) • v) z :=
  HasDerivAt.smul_const (by simpa [mul_comm, mul_assoc] using
    (((hasDerivAt_id z).const_mul lam).exp).const_mul r) v

private lemma tendsto_smul_exp_vec_zero {lam : ℝ} (hlam : lam < 0) (r : ℝ) (v : Fin 3 → ℝ) :
    Tendsto (fun z : ℝ ↦ (r * Real.exp (lam * z)) • v) atTop (𝓝 0) := by
  have hs : Tendsto (fun z : ℝ ↦ r * Real.exp (lam * z)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam))
  simpa using hs.smul (tendsto_const_nhds (x := v))

/-- `nearVAxisLinearProfile γ c V_inf r₂ r₃` solves the exact linearized ODE
`y' = residentJacobian γ c V_inf *ᵥ (y - residentEquilibrium V_inf)` on `ℝ`. -/
theorem hasDerivAt_nearVAxisLinearProfile (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1)
    (hC : 1 ≤ residentSpeedRatio c V_inf) (r₂ r₃ z : ℝ) :
    HasDerivAt (nearVAxisLinearProfile γ c V_inf r₂ r₃)
      (residentJacobian γ c V_inf *ᵥ
        (nearVAxisLinearProfile γ c V_inf r₂ r₃ z - residentEquilibrium V_inf)) z := by
  have hsum := ((hasDerivAt_const z (residentEquilibrium V_inf)).add
    (hasDerivAt_smul_exp_vec r₂ (residentEig2 c V_inf) z (residentEigvec2 γ c V_inf))).add
    (hasDerivAt_smul_exp_vec r₃ (residentEig3 c V_inf) z (residentEigvec3 γ c V_inf))
  have hm2 := residentJacobian_mulVec_eigvec2 γ c hV hC
  have hm3 := residentJacobian_mulVec_eigvec3 γ c hV hC
  rwa [show 0 +
      (r₂ * residentEig2 c V_inf * Real.exp (residentEig2 c V_inf * z)) •
        residentEigvec2 γ c V_inf +
      (r₃ * residentEig3 c V_inf * Real.exp (residentEig3 c V_inf * z)) •
        residentEigvec3 γ c V_inf =
      residentJacobian γ c V_inf *ᵥ
        (nearVAxisLinearProfile γ c V_inf r₂ r₃ z - residentEquilibrium V_inf) by
    dsimp only [nearVAxisLinearProfile]
    rw [show residentEquilibrium V_inf +
        (r₂ * Real.exp (residentEig2 c V_inf * z)) • residentEigvec2 γ c V_inf +
        (r₃ * Real.exp (residentEig3 c V_inf * z)) • residentEigvec3 γ c V_inf -
        residentEquilibrium V_inf =
        (r₂ * Real.exp (residentEig2 c V_inf * z)) • residentEigvec2 γ c V_inf +
        (r₃ * Real.exp (residentEig3 c V_inf * z)) • residentEigvec3 γ c V_inf by abel,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hm2, hm3, smul_smul, smul_smul,
      zero_add]; module] at hsum

/-- Convergence of `nearVAxisLinearProfile γ c V_inf r₂ r₃` to `residentEquilibrium V_inf` as
`z → +∞` for `V_c(c) ≤ V_∞ < 1`. -/
theorem tendsto_nearVAxisLinearProfile_atTop (γ : ℝ) {c V_inf : ℝ} (_hc : 0 < c) (hV : V_inf < 1)
    (hVc : criticalResidentThreshold c ≤ V_inf) (r₂ r₃ : ℝ) :
    Tendsto (nearVAxisLinearProfile γ c V_inf r₂ r₃) atTop (𝓝 (residentEquilibrium V_inf)) := by
  have hC : 1 ≤ residentSpeedRatio c V_inf := by
    rcases eq_or_lt_of_le hVc with rfl | hgt
    · exact ((residentSpeedRatio_eq_one_iff hV).mpr rfl).symm.le
    · exact ((one_lt_residentSpeedRatio_iff hV).mpr hgt).le
  have hlim : Tendsto
      (fun z ↦ residentEquilibrium V_inf +
        (r₂ * Real.exp (residentEig2 c V_inf * z)) • residentEigvec2 γ c V_inf +
        (r₃ * Real.exp (residentEig3 c V_inf * z)) • residentEigvec3 γ c V_inf)
      atTop (𝓝 (residentEquilibrium V_inf)) := by
    simpa using ((tendsto_const_nhds (x := residentEquilibrium V_inf)).add
      (tendsto_smul_exp_vec_zero (residentEig2_neg hC) r₂ (residentEigvec2 γ c V_inf))).add
      (tendsto_smul_exp_vec_zero (residentEig3_neg hC) r₃ (residentEigvec3 γ c V_inf))
  exact hlim.congr fun z ↦ (nearVAxisLinearProfile_def γ c V_inf r₂ r₃ z).symm

private theorem tendsto_div_exp_nearVAxisAsymp {c V_inf r₂ r₃ : ℝ} {U : ℝ → ℝ}
    (hV : V_inf < 1) (hVc : criticalResidentThreshold c < V_inf)
    (hasymp : (fun z ↦ U z -
        (r₂ * residentEig2 c V_inf * Real.exp (residentEig2 c V_inf * z) +
          r₃ * residentEig3 c V_inf * Real.exp (residentEig3 c V_inf * z))) =o[atTop]
      fun z ↦ Real.exp (residentEig2 c V_inf * z)) :
    Tendsto (fun z ↦ U z / Real.exp (residentEig2 c V_inf * z)) atTop
      (𝓝 (r₂ * residentEig2 c V_inf)) := by
  have hC : 1 < residentSpeedRatio c V_inf := (one_lt_residentSpeedRatio_iff hV).mpr hVc
  have hfast : Tendsto (fun z ↦ (r₃ * residentEig3 c V_inf) *
      Real.exp ((residentEig3 c V_inf - residentEig2 c V_inf) * z)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r₃ * residentEig3 c V_inf)).mul
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (residentEig3_lt_residentEig2 hC))))
  have hsum := ((tendsto_const_nhds (x := r₂ * residentEig2 c V_inf)).add hfast).add
    hasymp.tendsto_div_nhds_zero
  simp only [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun z ↦ ?_)
  rw [show Real.exp ((residentEig3 c V_inf - residentEig2 c V_inf) * z) =
    Real.exp (residentEig3 c V_inf * z) / Real.exp (residentEig2 c V_inf * z) from by
      rw [← Real.exp_sub]; ring_nf]
  field_simp [(Real.exp_pos (residentEig2 c V_inf * z)).ne']; ring

/-- **Sign-Violation Threshold (`r₂ > 0`, `article.tex:294--295`)**: for `V_c < V_∞ < 1`, if
`r₂ > 0` in `eq:nearVaxisExpansion`, then `U z < 0` eventually. -/
theorem eventually_neg_of_nearVAxisAsymp_pos_r2 {c V_inf r₂ r₃ : ℝ} {U : ℝ → ℝ}
    (_hc : 0 < c) (hV : V_inf < 1) (hVc : criticalResidentThreshold c < V_inf)
    (hasymp : (fun z ↦ U z -
        (r₂ * residentEig2 c V_inf * Real.exp (residentEig2 c V_inf * z) +
          r₃ * residentEig3 c V_inf * Real.exp (residentEig3 c V_inf * z))) =o[atTop]
      fun z ↦ Real.exp (residentEig2 c V_inf * z))
    (hr2 : 0 < r₂) : ∀ᶠ z in atTop, U z < 0 := by
  have hC : 1 < residentSpeedRatio c V_inf := (one_lt_residentSpeedRatio_iff hV).mpr hVc
  filter_upwards [(tendsto_div_exp_nearVAxisAsymp hV hVc hasymp).eventually
    (gt_mem_nhds (mul_neg_of_pos_of_neg hr2 (residentEig2_neg hC.le)))] with z hz
  have hmul := mul_neg_of_neg_of_pos hz (Real.exp_pos (residentEig2 c V_inf * z))
  rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul

/-- **Slow Positive Tail (`r₂ < 0`)**: for `V_c < V_∞ < 1`, if `r₂ < 0`, then `U z > 0`
eventually with exact slow exponential decay `-λ₂'`. -/
theorem eventually_pos_slow_of_nearVAxisAsymp_neg_r2 {c V_inf r₂ r₃ : ℝ} {U : ℝ → ℝ}
    (_hc : 0 < c) (hV : V_inf < 1) (hVc : criticalResidentThreshold c < V_inf)
    (hasymp : (fun z ↦ U z -
        (r₂ * residentEig2 c V_inf * Real.exp (residentEig2 c V_inf * z) +
          r₃ * residentEig3 c V_inf * Real.exp (residentEig3 c V_inf * z))) =o[atTop]
      fun z ↦ Real.exp (residentEig2 c V_inf * z))
    (hr2 : r₂ < 0) :
    (∀ᶠ z in atTop, 0 < U z) ∧
      Tendsto (fun z ↦ U z / Real.exp (residentEig2 c V_inf * z)) atTop
        (𝓝 (r₂ * residentEig2 c V_inf)) := by
  have hC : 1 < residentSpeedRatio c V_inf := (one_lt_residentSpeedRatio_iff hV).mpr hVc
  have hlim := tendsto_div_exp_nearVAxisAsymp hV hVc hasymp
  refine ⟨?_, hlim⟩
  filter_upwards [hlim.eventually
    (lt_mem_nhds (mul_pos_of_neg_of_neg hr2 (residentEig2_neg hC.le)))] with z hz
  exact (div_pos_iff_of_pos_right (Real.exp_pos _)).mp hz

/-- **Fast Positive Tail at `V_∞ = V_s` (`r₂ = 0`, `r₃ < 0`, `article.tex:296--297`)**: when
`r₂ = 0` and `r₃ < 0` in `U(z) = r₃ λ₃' e^{λ₃' z} + o(e^{λ₃' z})`, `U(z) > 0` eventually with
faster decay `-λ₃' > -λ₂'`. -/
theorem eventually_pos_fast_of_nearVAxisAsymp_zero_r2 {c V_inf r₃ : ℝ} {U : ℝ → ℝ}
    (_hc : 0 < c) (hV : V_inf < 1) (hVc : criticalResidentThreshold c < V_inf)
    (hasymp : (fun z ↦ U z - r₃ * residentEig3 c V_inf * Real.exp (residentEig3 c V_inf * z))
      =o[atTop] fun z ↦ Real.exp (residentEig3 c V_inf * z))
    (hr3 : r₃ < 0) :
    (∀ᶠ z in atTop, 0 < U z) ∧
      Tendsto (fun z ↦ U z / Real.exp (residentEig3 c V_inf * z)) atTop
        (𝓝 (r₃ * residentEig3 c V_inf)) ∧
      U =o[atTop] fun z ↦ Real.exp (residentEig2 c V_inf * z) := by
  have hC : 1 < residentSpeedRatio c V_inf := (one_lt_residentSpeedRatio_iff hV).mpr hVc
  have hlim : Tendsto (fun z ↦ U z / Real.exp (residentEig3 c V_inf * z)) atTop
      (𝓝 (r₃ * residentEig3 c V_inf)) := by
    have hsum := (tendsto_const_nhds (x := r₃ * residentEig3 c V_inf)).add
      hasymp.tendsto_div_nhds_zero
    simp only [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun z ↦ ?_)
    field_simp [(Real.exp_pos (residentEig3 c V_inf * z)).ne']; ring
  have hratio_exp : (fun z : ℝ ↦ Real.exp (residentEig3 c V_inf * z)) =o[atTop]
      fun z ↦ Real.exp (residentEig2 c V_inf * z) := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z hz ↦ False.elim ((Real.exp_pos _).ne' hz))]
    rw [show (fun z : ℝ ↦ Real.exp (residentEig3 c V_inf * z) /
        Real.exp (residentEig2 c V_inf * z)) =
        fun z ↦ Real.exp ((residentEig3 c V_inf - residentEig2 c V_inf) * z) from
      funext fun z ↦ by rw [← Real.exp_sub]; ring_nf]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (residentEig3_lt_residentEig2 hC)))
  have hU3 : U =O[atTop] fun z ↦ Real.exp (residentEig3 c V_inf * z) := by
    simpa [mul_assoc] using hasymp.isBigO.add (Asymptotics.isBigO_const_mul_self
      (r₃ * residentEig3 c V_inf) (fun z : ℝ ↦ Real.exp (residentEig3 c V_inf * z)) atTop)
  refine ⟨?_, hlim, hU3.trans_isLittleO hratio_exp⟩
  filter_upwards [hlim.eventually
    (lt_mem_nhds (mul_pos_of_neg_of_neg hr3 (residentEig3_neg hC.le)))] with z hz
  exact (div_pos_iff_of_pos_right (Real.exp_pos _)).mp hz

/-! ### 3. Degenerate-Diffusion Algebraic Expansion at `V_∞ = 1` -/

/-- Algebraic far-field profile (`article.tex:520`) for `V_∞ = 1`:
`U_alg(z) = (2 c² / γ) z⁻²`, `V_alg(z) = 1 - 2 c z⁻¹`, `W_alg(z) = -(4 c² / γ) z⁻³`. -/
def degenerateAlgebraicProfile (γ c z : ℝ) : Fin 3 → ℝ :=
  ![(2 * c ^ 2 / γ) * z ^ (-2 : ℤ), 1 - 2 * c * z ^ (-1 : ℤ), -(4 * c ^ 2 / γ) * z ^ (-3 : ℤ)]

theorem degenerateAlgebraicProfile_def (γ c z : ℝ) :
    degenerateAlgebraicProfile γ c z = ![(2 * c ^ 2 / γ) * z ^ (-2 : ℤ),
      1 - 2 * c * z ^ (-1 : ℤ), -(4 * c ^ 2 / γ) * z ^ (-3 : ℤ)] := by rfl

@[simp, grind =] theorem degenerateAlgebraicProfile_zero (γ c z : ℝ) :
    degenerateAlgebraicProfile γ c z 0 = (2 * c ^ 2 / γ) * z ^ (-2 : ℤ) := by rfl

@[simp, grind =] theorem degenerateAlgebraicProfile_one (γ c z : ℝ) :
    degenerateAlgebraicProfile γ c z 1 = 1 - 2 * c * z ^ (-1 : ℤ) := by rfl

@[simp, grind =] theorem degenerateAlgebraicProfile_two (γ c z : ℝ) :
    degenerateAlgebraicProfile γ c z 2 = -(4 * c ^ 2 / γ) * z ^ (-3 : ℤ) := by rfl

/-- Physical positivity and diffusivity bounds `0 < U_alg`, `0 < V_alg < 1`, `W_alg < 0` on
`(2 c, ∞)`. -/
theorem degenerateAlgebraicProfile_bounds {γ c z : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hz : 2 * c < z) :
    0 < degenerateAlgebraicProfile γ c z 0 ∧ 0 < degenerateAlgebraicProfile γ c z 1 ∧
      degenerateAlgebraicProfile γ c z 1 < 1 ∧ degenerateAlgebraicProfile γ c z 2 < 0 := by
  have hz0 : 0 < z := by linarith
  have hinv : 0 < z ^ (-1 : ℤ) := zpow_pos hz0 _
  have h2c : 2 * c * z ^ (-1 : ℤ) < 1 := by
    rwa [_root_.zpow_neg_one, ← div_eq_mul_inv, div_lt_one hz0]
  refine ⟨mul_pos (div_pos (by positivity) hγ) (zpow_pos hz0 _), ?_, ?_, ?_⟩
  · rw [degenerateAlgebraicProfile_one]; linarith
  · rw [degenerateAlgebraicProfile_one]; linarith [mul_pos (by positivity : 0 < 2 * c) hinv]
  · rw [degenerateAlgebraicProfile_two, neg_mul, neg_lt_zero]
    exact mul_pos (div_pos (by positivity) hγ) (zpow_pos hz0 (-3 : ℤ))

private theorem tendsto_zpow_neg_atTop {k : ℤ} (hk : k < 0) :
    Tendsto (fun z : ℝ ↦ z ^ k) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < ((-k : ℤ) : ℝ) := by exact_mod_cast neg_pos.mpr hk
  refine (tendsto_rpow_neg_atTop hpos).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [← Real.rpow_intCast z k, show z ^ (k : ℝ) = z ^ (-((-k : ℤ) : ℝ)) by simp]

/-- Convergence of the algebraic tail profile to `(0, 1, 0)` as `z → +∞`. -/
theorem tendsto_degenerateAlgebraicProfile_atTop (γ c : ℝ) :
    Tendsto (degenerateAlgebraicProfile γ c) atTop (𝓝 (residentEquilibrium 1)) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simpa [degenerateAlgebraicProfile_zero] using
      (tendsto_const_nhds (x := 2 * c ^ 2 / γ)).mul
        (tendsto_zpow_neg_atTop (k := -2) (by norm_num))
  · simpa [degenerateAlgebraicProfile_one] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 * c)).mul (tendsto_zpow_neg_atTop (k := -1) (by norm_num)))
  · simpa [degenerateAlgebraicProfile_two] using (tendsto_const_nhds (x := -(4 * c ^ 2 / γ))).mul
      (tendsto_zpow_neg_atTop (k := -3) (by norm_num))

/-- Exact derivatives of the three components of `degenerateAlgebraicProfile γ c` for `z ≠ 0`. -/
theorem hasDerivAt_degenerateAlgebraicProfile (γ c : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun s ↦ degenerateAlgebraicProfile γ c s 0) (degenerateAlgebraicProfile γ c z 2) z ∧
      HasDerivAt (fun s ↦ degenerateAlgebraicProfile γ c s 1) (2 * c * z ^ (-2 : ℤ)) z ∧
      HasDerivAt (fun s ↦ degenerateAlgebraicProfile γ c s 2)
        ((12 * c ^ 2 / γ) * z ^ (-4 : ℤ)) z := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (hasDerivAt_zpow (-2) z (Or.inl hz)).const_mul (2 * c ^ 2 / γ)
    rwa [show 2 * c ^ 2 / γ * ((-2 : ℤ) * z ^ (-2 - 1 : ℤ)) =
        degenerateAlgebraicProfile γ c z 2 by simp [degenerateAlgebraicProfile_two]; ring] at h0
  · have h1 := ((hasDerivAt_zpow (-1) z (Or.inl hz)).const_mul (2 * c)).const_sub 1
    rwa [show -(2 * c * ((-1 : ℤ) * z ^ (-1 - 1 : ℤ))) = 2 * c * z ^ (-2 : ℤ) by norm_num] at h1
  · have h2 := (hasDerivAt_zpow (-3) z (Or.inl hz)).const_mul (-(4 * c ^ 2 / γ))
    rwa [show -(4 * c ^ 2 / γ) * ((-3 : ℤ) * z ^ (-3 - 1 : ℤ)) =
        (12 * c ^ 2 / γ) * z ^ (-4 : ℤ) by norm_num; ring] at h2

private theorem isLittleO_zpow_atTop {k m : ℤ} (hkm : k < m) :
    (fun z : ℝ ↦ z ^ k) =o[atTop] fun z : ℝ ↦ z ^ m := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_zpow_neg_atTop (sub_neg.mpr hkm)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; rw [zpow_sub₀ hz.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz hz0
    exact False.elim ((zpow_ne_zero m hz.ne') hz0)

/-- Exact cancellation in `U'` and exact residual in `V'` (`4 c² z⁻³ = o(z⁻²)`) for
`degenerateAlgebraicProfile`. -/
theorem degenerateAlgebraicProfile_residual_zero_one {γ c : ℝ} (hγ : γ ≠ 0) (hc : c ≠ 0) :
    (∀ z : ℝ, z ≠ 0 →
      deriv (fun s ↦ degenerateAlgebraicProfile γ c s 0) z -
        degenerateAlgebraicProfile γ c z 2 = 0) ∧
    (∀ z : ℝ, z ≠ 0 →
      deriv (fun s ↦ degenerateAlgebraicProfile γ c s 1) z -
        (γ / c) * degenerateAlgebraicProfile γ c z 0 * degenerateAlgebraicProfile γ c z 1 =
        4 * c ^ 2 * z ^ (-3 : ℤ)) ∧
    (fun z : ℝ ↦
      deriv (fun s ↦ degenerateAlgebraicProfile γ c s 1) z -
        (γ / c) * degenerateAlgebraicProfile γ c z 0 * degenerateAlgebraicProfile γ c z 1)
      =o[atTop] fun z : ℝ ↦ z ^ (-2 : ℤ) := by
  have hres_V : ∀ z : ℝ, z ≠ 0 →
      deriv (fun s ↦ degenerateAlgebraicProfile γ c s 1) z -
        (γ / c) * degenerateAlgebraicProfile γ c z 0 * degenerateAlgebraicProfile γ c z 1 =
        4 * c ^ 2 * z ^ (-3 : ℤ) := fun z hz ↦ by
    rw [(hasDerivAt_degenerateAlgebraicProfile γ c hz).2.1.deriv]
    simp only [degenerateAlgebraicProfile_zero, degenerateAlgebraicProfile_one, _root_.zpow_neg]
    field_simp [hγ, hc, hz]; ring
  refine ⟨fun z hz ↦ by rw [(hasDerivAt_degenerateAlgebraicProfile γ c hz).1.deriv, sub_self],
    hres_V, ?_⟩
  refine ((isLittleO_zpow_atTop (by norm_num : (-3 : ℤ) < -2)).const_mul_left (4 * c ^ 2)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with z hz using (hres_V z hz).symm

/-- **Leading-Order Cancellation and Residual in the `W'` Equation at `V_∞ = 1`
(`article.tex:518--522`)**: `-c W - U (1 - V) = 0` identically, leaving numerator residual
`O(z⁻⁴)` and divided ODE residual `W' - F₂(U, V, W) = O(z⁻³) = o(z⁻²)`. -/
theorem degenerateAlgebraicProfile_residual_two {γ c : ℝ} (hγ : γ ≠ 0) (hc : c ≠ 0) :
    let U := fun z ↦ degenerateAlgebraicProfile γ c z 0
    let V := fun z ↦ degenerateAlgebraicProfile γ c z 1
    let W := fun z ↦ degenerateAlgebraicProfile γ c z 2
    (∀ z : ℝ, z ≠ 0 → -c * W z - U z * (1 - V z) = 0) ∧
      (fun z : ℝ ↦ (1 - V z) * deriv W z -
          ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z)))
        =O[atTop] (fun z : ℝ ↦ z ^ (-4 : ℤ)) ∧
      (fun z : ℝ ↦ deriv W z - invasionODEField γ c (degenerateAlgebraicProfile γ c z) 2)
        =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) ∧
      (fun z : ℝ ↦ deriv W z - invasionODEField γ c (degenerateAlgebraicProfile γ c z) 2)
        =o[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
  intro U V W
  have hlead : ∀ z : ℝ, z ≠ 0 → -c * W z - U z * (1 - V z) = 0 := fun z hz ↦ by
    simp only [U, V, W, degenerateAlgebraicProfile_zero, degenerateAlgebraicProfile_one,
      degenerateAlgebraicProfile_two, _root_.zpow_neg]; field_simp [hγ, hz]; ring
  have hnum_eq : ∀ z : ℝ, z ≠ 0 →
      (1 - V z) * deriv W z - ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z)) =
        (-4 * c ^ 4 / γ ^ 2) * z ^ (-4 : ℤ) + (32 * c ^ 3 / γ) * z ^ (-5 : ℤ) -
          (16 * c ^ 4 / γ) * z ^ (-6 : ℤ) := fun z hz ↦ by
    rw [(hasDerivAt_degenerateAlgebraicProfile γ c hz).2.2.deriv]
    simp only [U, V, W, degenerateAlgebraicProfile_zero, degenerateAlgebraicProfile_one,
      degenerateAlgebraicProfile_two, _root_.zpow_neg]; field_simp [hγ, hc, hz]; ring
  have hO4 : (fun z : ℝ ↦ (1 - V z) * deriv W z -
      ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z)))
      =O[atTop] (fun z : ℝ ↦ z ^ (-4 : ℤ)) := by
    have h5 := (isLittleO_zpow_atTop (by norm_num : (-5 : ℤ) < -4)).isBigO.const_mul_left
      (32 * c ^ 3 / γ)
    have h6 := (isLittleO_zpow_atTop (by norm_num : (-6 : ℤ) < -4)).isBigO.const_mul_left
      (16 * c ^ 4 / γ)
    have h4 := Asymptotics.isBigO_const_mul_self (-4 * c ^ 4 / γ ^ 2)
      (fun z : ℝ ↦ z ^ (-4 : ℤ)) atTop
    refine ((h4.add h5).sub h6).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with z hz using (hnum_eq z hz).symm
  have hO3 : (fun z : ℝ ↦ deriv W z - invasionODEField γ c (degenerateAlgebraicProfile γ c z) 2)
      =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
    have hdiv_eq : (fun z : ℝ ↦ deriv W z -
          invasionODEField γ c (degenerateAlgebraicProfile γ c z) 2) =ᶠ[atTop]
        fun z ↦ ((1 - V z) * deriv W z -
          ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z))) * ((2 * c)⁻¹ * z) := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with z hz
      have h1V : 1 - V z = 2 * c * z ^ (-1 : ℤ) := by
        simp only [V, degenerateAlgebraicProfile_one]; ring
      have h1V_ne : 1 - V z ≠ 0 := by
        rw [h1V]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (zpow_ne_zero _ hz)
      have hinv : (1 - V z)⁻¹ = (2 * c)⁻¹ * z := by rw [h1V, _root_.zpow_neg_one, mul_inv, inv_inv]
      rw [invasionODEField_apply_two]
      change deriv W z -
          (1 / (1 - V z)) * ((γ / c) * U z * V z * W z - c * W z - U z * (1 - U z - V z)) = _
      rw [one_div, ← hinv]; field_simp [h1V_ne]
    have hprod := hO4.mul (Asymptotics.isBigO_const_mul_self (2 * c)⁻¹ (fun z : ℝ ↦ z) atTop)
    have hpow3 : (fun z : ℝ ↦ z ^ (-4 : ℤ) * z) =ᶠ[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with z hz
      rw [← zpow_add_one₀ hz]; norm_num
    exact hprod.congr' hdiv_eq.symm hpow3
  exact ⟨hlead, hO4, hO3, hO3.trans_isLittleO (isLittleO_zpow_atTop (by norm_num : (-3 : ℤ) < -2))⟩

end Papers.arxiv_2411_12232
