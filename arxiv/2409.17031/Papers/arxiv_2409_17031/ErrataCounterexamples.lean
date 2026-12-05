module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v1), https://arxiv.org/abs/2409.17031v1, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import Papers.arxiv_2409_17031.Horizons
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LauricellaD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Errata Counterexamples for arXiv:2409.17031v1

Formal counterexamples on genuine `MonopoleBHParams` carriers refuting printed errors and
misprints in `arXiv:2409.17031v1` (`Article_main.tex`) under standard Lean axioms:

1. **Eq. (282) (`angroot`) spurious `|·|`**: negative inner argument for `M = 1, Δ = 0.3`,
   `α = -1.5`, causing the `|·|`-clamped `r_2` formula to miss the horizon root of `horizonCubic`.
2. **Line 299 (`α = 0` horizon formula)**: `r_s / (1 - δ)` fails to annihilate `invMetricA` for
   `M = 1, Δ = 0.3, α = 0`, whereas `r_s / δ` is the true root.
3. **Line 299 (`α ≥ 0` single-real-root claim)**: at `M = 1, Δ = 0.9, α = 0.8 = α_* > 0`,
   `horizonCubic` has positive discriminant and three distinct positive real horizons.
4. **Line 434 (`t(r) → ∞` as `r → r_+`) and Eqs. (408), (416)**: missing `z`-scaling in the
   incomplete `F_D` identity, `+3` vs `-3` sign flip in `t(u)`, and finite coordinate infall time
   `∫_{r_+}^{10} √(A / B) dr` on `typicalMonopoleParams` (`r_5 < r_+`).
5. **Eq. (466) (`\bar{a}_3` in `P_4(r)`)**: `paperPolyFourBad` disagrees with `orbitalPolyFour`
   on Schwarzschild (`25600 ≠ 12800`) and with `b^2 r^4 B(r)` on `typicalMonopoleParams`.
6. **Eq. (513) (`2M = 3 r_s / 2`) and Eq. (498) real `arccos` breakdown**: `2 M ≠ 3 (2 M) / 2` for
   all `M > 0`, and on `typicalMonopoleParams` the `arccos` argument falls below `-1`, clamping
   the Eq. (498) formula to a non-root of `photonCubic`.
7. **Lines 540 and 659 (`P_8(r)` positive roots)**: `eventHorizon` is a positive root of
   `orbitalPolyEight b` for every `p : MonopoleBHParams` and every `b : ℝ`.
8. **Eqs. (544), (601), and (617)**: for Schwarzschild with `b = 10`, `3 < r_d < 10 = b`, so
   `X = 1 - r / r_d < 0` on `(r_d, ∞)` (zeroing `√(X \tilde{\ell}_{-4})`),
   `4 b^2 / r_d^2 ≠ b / r_d`, and Eq. (617)'s Gamma prefactor equals `2` instead of `1 / 2`.

## Main declarations

- `angrootBadParams`, `paperAngRootPhi`, `paperHorizonTwoAbs`,
  `erratum_angroot_abs_counterexample`: Eq. (282) spurious `|·|` counterexample.
- `zeroCouplingErrataParams`, `erratum_alpha_zero_horizon_formula`: line 299 `α = 0` horizon
  formula counterexample.
- `posCouplingThreeRootParams`, `erratum_pos_coupling_three_positive_horizons`: line 299
  `α ≥ 0` three-positive-horizon counterexample.
- `erratum_incomplete_lauricella_missing_z_factor`, `erratum_coordTime_plus_three_vs_minus_three`,
  `erratum_finite_coordTime_to_eventHorizon`: Eqs. (408), (416), and line 434 finite infall time.
- `paperPolyFourBad`, `erratum_orbitalPolyFour_a3_bar_counterexample`: Eq. (466) `\bar{a}_3` typo.
- `erratum_schwarzschild_photonSphere_twoM_ne`, `paperChi2`, `paperChi3`,
  `paperPhotonSphereVieta`, `erratum_photonSphere_vieta_arccos_breakdown`: Eqs. (498) and (513).
- `erratum_orbitalPolyEight_always_has_eventHorizon_root`: lines 540 and 659 positive root.
- `erratum_ofk_and_deflection_schwarzschild_counterexample`, `erratum_tFD_gamma_normalization`:
  Eqs. (544), (601), and (617).

## Source correspondence

Formalized from `arXiv:2409.17031v1` (`Article_main.tex`, Section 2, Section 3.1, and
Section 3.2).

## Formalization Notes

Each theorem in this file witnesses an exact discrepancy in `arXiv:2409.17031v1` as documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_17031

open MeasureTheory Polynomial
open scoped Interval

noncomputable section

/-! ### 1. Eq. (282) (`angroot`) Spurious Absolute Value -/

/-- Monopole parameters (`M = 1`, `Δ = 3/10`, `α = -3/2`) where the inner `angroot` factor
`1 + 3 r_c^2 / (2 r_s^2) (1 - δ / δ_c)` is strictly negative. -/
def angrootBadParams : MonopoleBHParams where
  mass := 1
  deficit := 3 / 10
  coupling := -3 / 2
  mass_pos := one_pos
  deficit_nonneg := by norm_num
  deficit_lt_one := by norm_num

theorem angrootBadParams_def :
    angrootBadParams = ⟨1, 3 / 10, -3 / 2, one_pos, by norm_num, by norm_num⟩ := by rfl
@[simp] theorem angrootBadParams_mass : angrootBadParams.mass = 1 := by rfl
@[simp] theorem angrootBadParams_deficit : angrootBadParams.deficit = 3 / 10 := by rfl
@[simp] theorem angrootBadParams_coupling : angrootBadParams.coupling = -3 / 2 := by rfl

/-- The `|·|`-clamped Vieta angle printed in Eq. (282) for `α ≤ 0`. -/
def paperAngRootPhi (p : MonopoleBHParams) : ℝ :=
  (1 / 3 : ℝ) * Real.arccos
    (|1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
      (1 - p.delta / MonopoleBHParams.deltaCrit)| * p.schwarzschildRadius ^ 3 /
      (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2))

theorem paperAngRootPhi_def :
    paperAngRootPhi = fun p ↦ (1 / 3 : ℝ) * Real.arccos
      (|1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
        (1 - p.delta / MonopoleBHParams.deltaCrit)| * p.schwarzschildRadius ^ 3 /
        (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

@[simp] theorem paperAngRootPhi_apply (p : MonopoleBHParams) :
    paperAngRootPhi p = (1 / 3 : ℝ) * Real.arccos
      (|1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
        (1 - p.delta / MonopoleBHParams.deltaCrit)| * p.schwarzschildRadius ^ 3 /
        (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- The paper's `r₂` horizon formula (Eq. (272)) evaluated with the `|·|`-clamped angle
`paperAngRootPhi`. -/
def paperHorizonTwoAbs (p : MonopoleBHParams) : ℝ :=
  p.schwarzschildRadius / (3 * p.delta) *
    (1 + 2 * Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2) *
      Real.cos (paperAngRootPhi p))

theorem paperHorizonTwoAbs_def :
    paperHorizonTwoAbs = fun p ↦ p.schwarzschildRadius / (3 * p.delta) *
      (1 + 2 * Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2) *
        Real.cos (paperAngRootPhi p)) := by rfl

@[simp] theorem paperHorizonTwoAbs_apply (p : MonopoleBHParams) :
    paperHorizonTwoAbs p = p.schwarzschildRadius / (3 * p.delta) *
      (1 + 2 * Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2) *
        Real.cos (paperAngRootPhi p)) := by rfl

/-- Counterexample to Eq. (282): on `angrootBadParams`, the inner factor inside `|·|` is
strictly negative (`-11783 / 16000 < 0`), and plugging `paperAngRootPhi` into the `r₂` formula
yields a value strictly exceeding `eventHorizon` at which `horizonCubic` is strictly positive. -/
theorem erratum_angroot_abs_counterexample :
    let p := angrootBadParams
    1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
        (1 - p.delta / MonopoleBHParams.deltaCrit) < 0 ∧
      p.eventHorizon < paperHorizonTwoAbs p ∧
      0 < p.horizonCubic.toPoly.eval (paperHorizonTwoAbs p) ∧
      p.horizonCubic.toPoly.eval (paperHorizonTwoAbs p) ≠ 0 := by
  dsimp only
  let p := angrootBadParams
  have hα : p.coupling ≤ 0 := by
    dsimp only [p]; simp only [angrootBadParams_coupling]; norm_num
  have hαneg : p.coupling < 0 := by
    dsimp only [p]; simp only [angrootBadParams_coupling]; norm_num
  have hΔ : 0 < p.deficit := by
    dsimp only [p]; simp only [angrootBadParams_deficit]; norm_num
  have hrc : p.charRadius ^ 2 = 1323 / 100 := by
    rw [p.charRadius_sq, p.one_sub_delta]
    dsimp only [p]
    simp only [angrootBadParams_deficit, angrootBadParams_coupling, MonopoleBHParams.delta_apply]
    norm_num
  have hinner_eq : 1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
      (1 - p.delta / MonopoleBHParams.deltaCrit) = -11783 / 16000 := by
    rw [hrc, p.schwarzschildRadius_apply, p.delta_apply, MonopoleBHParams.deltaCrit_eq]
    dsimp only [p]
    simp only [angrootBadParams_mass, angrootBadParams_deficit]
    norm_num
  have hinner_neg : 1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
      (1 - p.delta / MonopoleBHParams.deltaCrit) < 0 := by
    rw [hinner_eq]; norm_num
  have hdisc := p.horizonCubic_discr_pos_of_coupling_neg hΔ hαneg
  have ha_pos : 0 < p.horizonCubic.a := by
    rw [MonopoleBHParams.horizonCubic_a]; exact p.delta_pos
  have hphi_signed := p.horizonCubic_vietaAngle_of_coupling_nonpos hα
  set u : ℝ := (1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
      (1 - p.delta / MonopoleBHParams.deltaCrit)) * p.schwarzschildRadius ^ 3 /
      (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2)
  have hu_eq_ratio : u = p.horizonCubic.vietaRatio := by
    have hrpow : (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2) =
        Real.sqrt p.horizonCubic.deltaZero ^ 3 := by
      have hd0 : p.horizonCubic.deltaZero = p.schwarzschildRadius ^ 2 + p.charRadius ^ 2 := by
        have hrc_gen : p.charRadius ^ 2 = -42 * p.coupling * p.deficit * p.delta := by
          rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]; ring
        rw [p.horizonCubic_deltaZero_eq, hrc_gen]; ring
      have hnn : 0 ≤ p.schwarzschildRadius ^ 2 + p.charRadius ^ 2 := by positivity
      rw [hd0, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
    have hrc_gen : p.charRadius ^ 2 = -42 * p.coupling * p.deficit * p.delta := by
      rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]; ring
    dsimp only [u]
    rw [Cubic.vietaRatio_def, p.horizonCubic_deltaOne_eq, ← hrpow,
      MonopoleBHParams.deltaCrit_eq, hrc_gen]
    have hrs := p.schwarzschildRadius_ne_zero
    field_simp; ring
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [hu_eq_ratio]; exact Cubic.vietaRatio_mem_Ioo_of_discr_pos ha_pos.ne' hdisc
  have hu_neg : u < 0 := by
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hinner_neg
      (pow_pos p.schwarzschildRadius_pos 3)) ?_
    exact Real.rpow_pos_of_pos (by positivity) _
  have hphi_abs_eq : paperAngRootPhi p = (1 / 3 : ℝ) * Real.arccos (-u) := by
    rw [paperAngRootPhi_apply, abs_of_neg hinner_neg]
    congr 2; dsimp only [u]; ring
  have hcos_lt : Real.cos p.horizonCubic.vietaAngle < Real.cos (paperAngRootPhi p) := by
    have harc_lt : Real.arccos (-u) < Real.arccos u := by
      refine Real.strictAntiOn_arccos ?_ ?_ (by linarith)
      · exact ⟨hu_mem.1.le, hu_mem.2.le⟩
      · exact ⟨by linarith [hu_mem.2], by linarith [hu_mem.1]⟩
    have hphi_lt : paperAngRootPhi p < p.horizonCubic.vietaAngle := by
      rw [hphi_abs_eq, hphi_signed]; linarith
    have hphi_abs_mem : paperAngRootPhi p ∈ Set.Icc 0 Real.pi := by
      rw [hphi_abs_eq]
      exact ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _),
        by linarith [Real.arccos_le_pi (-u), Real.pi_pos]⟩
    have hphi_sig_mem : p.horizonCubic.vietaAngle ∈ Set.Icc 0 Real.pi := by
      rw [hphi_signed]
      exact ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _),
        by linarith [Real.arccos_le_pi u, Real.pi_pos]⟩
    exact Real.strictAntiOn_cos hphi_abs_mem hphi_sig_mem hphi_lt
  have htrig := (p.horizonCubic_realRoots_eq_trig_of_coupling_nonpos hα).2.1
  have hroot_lt : p.eventHorizon < paperHorizonTwoAbs p := by
    rw [p.eventHorizon_of_discr_nonneg hdisc.le, htrig, paperHorizonTwoAbs_apply]
    have hcoeff_pos : 0 < p.schwarzschildRadius / (3 * p.delta) :=
      div_pos p.schwarzschildRadius_pos (mul_pos (by norm_num) p.delta_pos)
    have hs_pos : 0 < Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    gcongr
  have hposA : 0 < p.invMetricA (paperHorizonTwoAbs p) :=
    p.invMetricA_pos_of_gt_eventHorizon hroot_lt
  have hr_pos : 0 < paperHorizonTwoAbs p := p.eventHorizon_pos.trans hroot_lt
  have hpoly_pos : 0 < p.horizonCubic.toPoly.eval (paperHorizonTwoAbs p) := by
    rw [p.horizonCubic_toPoly_eval hr_pos.ne']
    exact mul_pos (pow_pos hr_pos 3) hposA
  exact ⟨hinner_neg, hroot_lt, hpoly_pos, hpoly_pos.ne'⟩

/-! ### 2. Line 299 (`α = 0` Horizon Formula `r_s / (1 - δ)`) -/

/-- Zero-coupling parameters (`M = 1`, `Δ = 3/10`, `δ = 7/10`, `α = 0`). -/
def zeroCouplingErrataParams : MonopoleBHParams where
  mass := 1
  deficit := 3 / 10
  coupling := 0
  mass_pos := one_pos
  deficit_nonneg := by norm_num
  deficit_lt_one := by norm_num

theorem zeroCouplingErrataParams_def :
    zeroCouplingErrataParams = ⟨1, 3 / 10, 0, one_pos, by norm_num, by norm_num⟩ := by rfl
@[simp] theorem zeroCouplingErrataParams_mass : zeroCouplingErrataParams.mass = 1 := by rfl
@[simp] theorem zeroCouplingErrataParams_deficit :
    zeroCouplingErrataParams.deficit = 3 / 10 := by rfl
@[simp] theorem zeroCouplingErrataParams_coupling :
    zeroCouplingErrataParams.coupling = 0 := by rfl

/-- Counterexample to the printed `α = 0` horizon formula `r_+ = r_s / (1 - δ)`: on
`zeroCouplingErrataParams`, `invMetricA (r_s / (1 - δ)) ≠ 0`, while `invMetricA (r_s / δ) = 0`. -/
theorem erratum_alpha_zero_horizon_formula :
    let p := zeroCouplingErrataParams
    p.invMetricA (p.schwarzschildRadius / (1 - p.delta)) ≠ 0 ∧
      p.invMetricA (p.schwarzschildRadius / p.delta) = 0 := by
  dsimp only
  let p := zeroCouplingErrataParams
  have h1 : 0 < p.schwarzschildRadius / (1 - p.delta) := by
    rw [p.schwarzschildRadius_apply, p.delta_apply]
    dsimp only [p]
    simp only [zeroCouplingErrataParams_mass, zeroCouplingErrataParams_deficit]
    norm_num
  have h2 : 0 < p.schwarzschildRadius / p.delta := by
    rw [p.schwarzschildRadius_apply, p.delta_apply]
    dsimp only [p]
    simp only [zeroCouplingErrataParams_mass, zeroCouplingErrataParams_deficit]
    norm_num
  constructor
  · rw [ne_eq, p.invMetricA_eq_zero_iff_of_coupling_zero rfl h1, p.schwarzschildRadius_apply,
      p.delta_apply]
    dsimp only [p]
    simp only [zeroCouplingErrataParams_mass, zeroCouplingErrataParams_deficit]
    norm_num
  · exact (p.invMetricA_eq_zero_iff_of_coupling_zero rfl h2).mpr rfl

/-! ### 3. Line 299 (`α ≥ 0` Single-Real-Root Claim) -/

/-- Positive-coupling parameters (`M = 1`, `Δ = 9/10`, `δ = 1/10`, `α = 4/5 = α_* > 0`) exhibiting
three distinct positive real horizons. -/
def posCouplingThreeRootParams : MonopoleBHParams where
  mass := 1
  deficit := 9 / 10
  coupling := 4 / 5
  mass_pos := one_pos
  deficit_nonneg := by norm_num
  deficit_lt_one := by norm_num

theorem posCouplingThreeRootParams_def :
    posCouplingThreeRootParams = ⟨1, 9 / 10, 4 / 5, one_pos, by norm_num, by norm_num⟩ := by rfl
@[simp] theorem posCouplingThreeRootParams_mass : posCouplingThreeRootParams.mass = 1 := by rfl
@[simp] theorem posCouplingThreeRootParams_deficit :
    posCouplingThreeRootParams.deficit = 9 / 10 := by rfl
@[simp] theorem posCouplingThreeRootParams_coupling :
    posCouplingThreeRootParams.coupling = 4 / 5 := by rfl

/-- Counterexample to the claim that `α ≥ 0` always yields a single real horizon: on
`posCouplingThreeRootParams`, `0 < horizonCubic.discr` and `0 < r₁ < r₂ < r₃` (with `r₁ = 2`). -/
theorem erratum_pos_coupling_three_positive_horizons :
    let p := posCouplingThreeRootParams
    0 < p.horizonCubic.discr ∧
      0 < p.horizonCubic.realRoot1 ∧
      p.horizonCubic.realRoot1 < p.horizonCubic.realRoot2 ∧
      p.horizonCubic.realRoot2 < p.horizonCubic.realRoot3 := by
  dsimp only
  let p := posCouplingThreeRootParams
  have ha : 0 < p.horizonCubic.a := by rw [MonopoleBHParams.horizonCubic_a]; exact p.delta_pos
  have hdisc : 0 < p.horizonCubic.discr := by
    rw [p.horizonCubic_discr_eq, p.delta_apply, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [posCouplingThreeRootParams_mass, posCouplingThreeRootParams_deficit,
      posCouplingThreeRootParams_coupling]
    norm_num
  have hΔ₀ : 0 < p.horizonCubic.deltaZero := Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc
  have h12 : p.horizonCubic.realRoot1 < p.horizonCubic.realRoot2 :=
    Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc
  have h23 : p.horizonCubic.realRoot2 < p.horizonCubic.realRoot3 :=
    Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc
  have hev2 : p.horizonCubic.toPoly.eval 2 = 0 := by
    rw [Cubic.eval_toPoly, MonopoleBHParams.horizonCubic_a, MonopoleBHParams.horizonCubic_b,
      MonopoleBHParams.horizonCubic_c, MonopoleBHParams.horizonCubic_d,
      p.delta_apply, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [posCouplingThreeRootParams_mass, posCouplingThreeRootParams_deficit,
      posCouplingThreeRootParams_coupling]
    norm_num
  have hev3 : 0 < p.horizonCubic.toPoly.eval 3 := by
    rw [Cubic.eval_toPoly, MonopoleBHParams.horizonCubic_a, MonopoleBHParams.horizonCubic_b,
      MonopoleBHParams.horizonCubic_c, MonopoleBHParams.horizonCubic_d,
      p.delta_apply, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [posCouplingThreeRootParams_mass, posCouplingThreeRootParams_deficit,
      posCouplingThreeRootParams_coupling]
    norm_num
  have hev10 : p.horizonCubic.toPoly.eval 10 < 0 := by
    rw [Cubic.eval_toPoly, MonopoleBHParams.horizonCubic_a, MonopoleBHParams.horizonCubic_b,
      MonopoleBHParams.horizonCubic_c, MonopoleBHParams.horizonCubic_d,
      p.delta_apply, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [posCouplingThreeRootParams_mass, posCouplingThreeRootParams_deficit,
      posCouplingThreeRootParams_coupling]
    norm_num
  have h3_mem : (3 : ℝ) ∈ Set.Ioo p.horizonCubic.realRoot1 p.horizonCubic.realRoot2 := by
    rcases (Cubic.eval_toPoly_pos_iff ha hdisc).mp hev3 with h3 | h3
    · exact h3
    · exfalso
      rcases (Cubic.eval_toPoly_neg_iff ha hdisc).mp hev10 with h10 | h10
      · linarith
      · linarith [h10.2]
  have hr1_eq_2 : p.horizonCubic.realRoot1 = 2 := by
    rcases (Cubic.eval_toPoly_eq_zero_iff ha hdisc.le hΔ₀).mp hev2 with h | h | h
    · exact h.symm
    · exfalso; linarith [h3_mem.2]
    · exfalso; linarith [h3_mem.2]
  exact ⟨hdisc, by linarith, h12, h23⟩

/-! ### 4. Line 434 (`t(r) → ∞`) and Eqs. (408), (416) -/

/-- Counterexample to Eq. (408): omitting the `z`-factor on `ξ` yields a strictly larger
`lauricellaDEulerReal` value than the true `[0, z]` incomplete Euler integral. -/
theorem erratum_incomplete_lauricella_missing_z_factor :
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1 / 2 - 1) *
        (1 - (![1 / 2] : Fin 1 → ℝ) 0 * t) ^ (-(![1 / 2] : Fin 1 → ℝ) 0)) <
      ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) *
        Hypergeometric.lauricellaDEulerReal (1 / 2) ![1 / 2, 1 + 1 / 2 - 3 / 2]
          (1 / 2 + 1) ![1 / 2, 1 / 2] := by
  have h_id := Hypergeometric.integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal_snoc
    (n := 1) (a := (1 / 2 : ℝ)) ![1 / 2] (3 / 2) (w := (1 / 2 : ℝ)) ![1 / 2]
    (by norm_num) (by norm_num)
  let ξ₁ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let b₁ : Fin 2 → ℝ := ![1 / 2, 0]
  have hξ₁ : Fin.snoc (fun i : Fin 1 ↦ (1 / 2 : ℝ) * (![1 / 2] : Fin 1 → ℝ) i)
      (1 / 2 : ℝ) = ξ₁ := by
    ext i
    fin_cases i
    · change (1 / 2 : ℝ) * (1 / 2) = 1 / 4; norm_num
    · rfl
  have hb₁ : Fin.snoc (![1 / 2] : Fin 1 → ℝ) (1 + (1 / 2 : ℝ) - 3 / 2) = b₁ := by
    ext i
    fin_cases i
    · rfl
    · change 1 + (1 / 2 : ℝ) - 3 / 2 = 0; norm_num
  have h_lhs_eq :
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1 / 2 - 1) *
          (1 - (![1 / 2] : Fin 1 → ℝ) 0 * t) ^ (-(![1 / 2] : Fin 1 → ℝ) 0)) =
      ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) *
        Hypergeometric.lauricellaDEulerReal (1 / 2) b₁ (1 / 2 + 1) ξ₁ := by
    rw [← hξ₁, ← hb₁]
    simpa [Fin.prod_univ_one] using h_id
  rw [h_lhs_eq]
  have hpre_pos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hpre_pos
  rw [Hypergeometric.lauricellaDEulerReal_def, Hypergeometric.lauricellaDEulerReal_def]
  have hgam_pos : 0 < Real.Gamma ((1 / 2 : ℝ) + 1) /
      (Real.Gamma (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 1 - 1 / 2)) := by
    have h1 : 0 < Real.Gamma ((1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have h3 : 0 < Real.Gamma ((1 / 2 : ℝ) + 1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine mul_lt_mul_of_pos_left ?_ hgam_pos
  let f₁ : ℝ → ℝ := fun s ↦ s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((1 / 2 : ℝ) + 1 - 1 / 2 - 1) *
    ∏ i : Fin 2, (1 - ξ₁ i * s) ^ (-(b₁ i))
  let f₂ : ℝ → ℝ := fun s ↦ s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((1 / 2 : ℝ) + 1 - 1 / 2 - 1) *
    ∏ i : Fin 2, (1 - (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * s) ^
      (-(![1 / 2, 1 + 1 / 2 - 3 / 2] : Fin 2 → ℝ) i)
  have hf1_int : IntervalIntegrable f₁ volume 0 1 := by
    refine Hypergeometric.intervalIntegrable_lauricellaDEulerRealIntegrand _ (by norm_num)
      (by norm_num) (fun i ↦ ?_)
    fin_cases i <;> norm_num [ξ₁]
  have hf2_int : IntervalIntegrable f₂ volume 0 1 := by
    refine Hypergeometric.intervalIntegrable_lauricellaDEulerRealIntegrand _ (by norm_num)
      (by norm_num) (fun i ↦ ?_)
    fin_cases i <;> norm_num
  have hf1_simp : ∀ s : ℝ, f₁ s = s ^ (-(1 / 2 : ℝ)) * (1 - 1 / 4 * s) ^ (-(1 / 2 : ℝ)) := by
    intro s
    dsimp only [f₁]
    rw [Fin.prod_univ_two,
      show ξ₁ 0 = 1 / 4 from rfl, show ξ₁ 1 = 1 / 2 from rfl,
      show b₁ 0 = 1 / 2 from rfl, show b₁ 1 = 0 from rfl,
      show (1 / 2 : ℝ) + 1 - 1 / 2 - 1 = 0 by norm_num, neg_zero]
    simp only [Real.rpow_zero, mul_one]
    ring_nf
  have hf2_simp : ∀ s : ℝ, f₂ s = s ^ (-(1 / 2 : ℝ)) * (1 - 1 / 2 * s) ^ (-(1 / 2 : ℝ)) := by
    intro s
    dsimp only [f₂]
    rw [Fin.prod_univ_two,
      show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 1 / 2 from rfl,
      show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 1 / 2 from rfl,
      show (![1 / 2, 1 + 1 / 2 - 3 / 2] : Fin 2 → ℝ) 0 = 1 / 2 from rfl,
      show (![1 / 2, 1 + 1 / 2 - 3 / 2] : Fin 2 → ℝ) 1 = 0 by norm_num,
      show (1 / 2 : ℝ) + 1 - 1 / 2 - 1 = 0 by norm_num, neg_zero]
    simp only [Real.rpow_zero, mul_one]
    ring_nf
  have hle : ∀ s ∈ Set.Ioo (0 : ℝ) 1, f₁ s ≤ f₂ s := by
    intro s hs
    rw [hf1_simp s, hf2_simp s]
    have hs_pow : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs.1 _
    refine mul_le_mul_of_nonneg_left ?_ hs_pow.le
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by linarith [hs.1]) (by norm_num)
  have hsub_int : IntervalIntegrable (fun s ↦ f₂ s - f₁ s) volume 0 1 := hf2_int.sub hf1_int
  have h0_14 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4 : ℝ), (f₂ s - f₁ s) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact sub_nonneg.mpr (hle (1 / 4) (by constructor <;> norm_num))
    · exact sub_nonneg.mpr (hle s ⟨hs.1, by linarith [hs.2]⟩)
  have h34_1 : 0 ≤ ∫ s in (3 / 4 : ℝ)..(1 : ℝ), (f₂ s - f₁ s) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [hf1_simp 1, hf2_simp 1, sub_nonneg, Real.one_rpow, one_mul, one_mul]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
    · exact sub_nonneg.mpr (hle s ⟨by linarith [hs.1], hlt⟩)
  have h14_34 : 0 < ∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), (f₂ s - f₁ s) := by
    have hcont_sub : ContinuousOn (fun s ↦ f₂ s - f₁ s) (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
      refine ContinuousOn.sub ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun s hs ↦ ?_
        rw [show f₂ = fun t ↦ t ^ (-(1 / 2 : ℝ)) * (1 - 1 / 2 * t) ^ (-(1 / 2 : ℝ)) from
          funext hf2_simp]
        exact ContinuousAt.mul
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (by linarith [hs.1])))
          (ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by linarith [hs.2])))
      · refine continuousOn_of_forall_continuousAt fun s hs ↦ ?_
        rw [show f₁ = fun t ↦ t ^ (-(1 / 2 : ℝ)) * (1 - 1 / 4 * t) ^ (-(1 / 2 : ℝ)) from
          funext hf1_simp]
        exact ContinuousAt.mul
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (by linarith [hs.1])))
          (ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by linarith [hs.2])))
    have hpt_pos : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), 0 < f₂ s - f₁ s := by
      intro s hs
      rw [sub_pos, hf1_simp s, hf2_simp s]
      have hs0 : 0 < s := by linarith [hs.1]
      refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hs0 _)
      exact Real.rpow_lt_rpow_of_neg (by linarith [hs.2]) (by linarith [hs.1]) (by norm_num)
    exact intervalIntegral.integral_pos (by norm_num) hcont_sub
      (fun s hs ↦ (hpt_pos s ⟨hs.1.le, hs.2⟩).le)
      ⟨1 / 2, by constructor <;> norm_num, hpt_pos (1 / 2) (by constructor <;> norm_num)⟩
  have hsplit : (∫ s in (0 : ℝ)..1, (f₂ s - f₁ s)) =
      (∫ s in (0 : ℝ)..(1 / 4 : ℝ), (f₂ s - f₁ s)) +
        (∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), (f₂ s - f₁ s)) +
        (∫ s in (3 / 4 : ℝ)..1, (f₂ s - f₁ s)) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (c := (1 : ℝ))
      (hsub_int.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))
      (hsub_int.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (c := (1 : ℝ))
      (hsub_int.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))
      (hsub_int.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))
    linarith
  have hpos_diff : 0 < ∫ s in (0 : ℝ)..1, (f₂ s - f₁ s) := by linarith
  rw [intervalIntegral.integral_sub hf2_int hf1_int] at hpos_diff
  change ∫ s in (0 : ℝ)..1, f₁ s < ∫ s in (0 : ℝ)..1, f₂ s
  linarith

/-- Counterexample to Eq. (416)'s `+3` parameter in `t(u)`: at `u = 1 / 2`, `(1 - u)^(-3) ≠
(1 - u)^3`, so the parameter `b_6` in `F_D^{(6)}` must be `-3` rather than `+3`. -/
theorem erratum_coordTime_plus_three_vs_minus_three :
    (1 - (1 / 2 : ℝ)) ^ (-3 : ℝ) ≠ (1 - (1 / 2 : ℝ)) ^ (3 : ℝ) := by
  norm_num

/-- Counterexample to the Line 434 claim that `t(r) → ∞` as `r → r_+`: on `typicalMonopoleParams`,
`r_5 < r_+ < 10`, `0 < B(r_+)`, and `√(A(r) / B(r))` is interval integrable on `[r_+, 10]`, so
the coordinate infall time to the event horizon is finite. -/
theorem erratum_finite_coordTime_to_eventHorizon :
    let p := typicalMonopoleParams
    p.outerRedshiftRadius < p.eventHorizon ∧
      0 < p.lapseB p.eventHorizon ∧
      p.eventHorizon < 10 ∧
      IntervalIntegrable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r)) volume
        p.eventHorizon 10 := by
  dsimp only
  let p := typicalMonopoleParams
  have hord := MonopoleBHParams.typicalMonopoleParams_horizon_ordering
  have hr5_lt : p.outerRedshiftRadius < p.eventHorizon := hord.2.2.2
  have hrs_lt : p.schwarzschildRadius < p.eventHorizon := hord.2.2.1.trans hr5_lt
  have hrs2_eh : 2 < p.eventHorizon := by
    have h := hrs_lt
    rw [p.schwarzschildRadius_apply] at h
    dsimp only [p] at h
    rw [typicalMonopoleParams_mass] at h
    linarith
  have hB_pos_eh : 0 < p.lapseB p.eventHorizon :=
    p.lapseB_pos_of_gt_outerRedshiftRadius hr5_lt
  have h3_gt : p.eventHorizon < 3 := by
    refine (p.invMetricA_pos_iff_of_discr_neg hord.1 (by norm_num)).mp ?_
    rw [p.invMetricA_apply, p.delta_apply, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    norm_num
  have hrp_lt_10 : p.eventHorizon < 10 := by linarith
  have hB_strictMono : StrictMonoOn p.lapseB (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (p.hasDerivAt_lapseB (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [(p.hasDerivAt_lapseB hx0.ne').deriv, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    have hnum : 0 < 2 * x ^ 2 - 12 / 5 * x + 27 / 5 := by
      nlinarith [sq_nonneg (x - 3 / 5)]
    have heq : 2 * 1 / x ^ 2 - 40 * (1 / 5) * (3 / 10) / x ^ 3 +
        90 * (1 / 5) * (3 / 10) * 1 / x ^ 4 =
        (2 * x ^ 2 - 12 / 5 * x + 27 / 5) / x ^ 4 := by
      field_simp [hx0.ne']; ring
    rw [heq]
    exact div_pos hnum (pow_pos hx0 4)
  have hB_ge : ∀ r, p.eventHorizon ≤ r → p.lapseB p.eventHorizon ≤ p.lapseB r :=
    fun r hr ↦ hB_strictMono.monotoneOn p.eventHorizon_pos (p.eventHorizon_pos.trans_le hr) hr
  have hq_lb : ∀ r : ℝ,
      137 / 175 ≤ p.delta * (r ^ 2 + r * p.eventHorizon + p.eventHorizon ^ 2) -
        p.schwarzschildRadius * (r + p.eventHorizon) + 14 * p.coupling * p.deficit ∨
      r < 2 := by
    intro r
    by_cases hr2 : r < 2
    · exact Or.inr hr2
    · left
      push Not at hr2
      have hid : p.delta * (r ^ 2 + r * p.eventHorizon + p.eventHorizon ^ 2) -
          p.schwarzschildRadius * (r + p.eventHorizon) + 14 * p.coupling * p.deficit =
          (7 / 10) * (r - 10 / 7) ^ 2 + (7 / 10) * (p.eventHorizon - 10 / 7) ^ 2 +
            (7 / 10) * r * p.eventHorizon - 20 / 7 + 21 / 25 := by
        rw [p.delta_apply, p.schwarzschildRadius_apply]
        dsimp only [p]
        simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
          typicalMonopoleParams_coupling]
        ring
      rw [hid]
      nlinarith [sq_nonneg (r - 10 / 7), sq_nonneg (p.eventHorizon - 10 / 7)]
  have hpoly_fac : ∀ r : ℝ, p.horizonCubic.toPoly.eval r = (r - p.eventHorizon) *
      (p.delta * (r ^ 2 + r * p.eventHorizon + p.eventHorizon ^ 2) -
        p.schwarzschildRadius * (r + p.eventHorizon) + 14 * p.coupling * p.deficit) := by
    intro r
    have hev := p.horizonCubic_eval_eventHorizon
    rw [Cubic.eval_toPoly, MonopoleBHParams.horizonCubic_a, MonopoleBHParams.horizonCubic_b,
      MonopoleBHParams.horizonCubic_c, MonopoleBHParams.horizonCubic_d] at hev ⊢
    linear_combination hev
  let C : ℝ := Real.sqrt (1000 * 175 / (137 * p.lapseB p.eventHorizon))
  have hbound : ∀ r ∈ Set.Ioo p.eventHorizon 10,
      ‖Real.sqrt (p.metricA r / p.lapseB r)‖ ≤ C * (r - p.eventHorizon) ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hr_pos : 0 < r := p.eventHorizon_pos.trans hr.1
    have hrrp : 0 < r - p.eventHorizon := sub_pos.mpr hr.1
    have hrs2 : 2 < r := hrs2_eh.trans hr.1
    have hq : 137 / 175 ≤ p.delta * (r ^ 2 + r * p.eventHorizon + p.eventHorizon ^ 2) -
        p.schwarzschildRadius * (r + p.eventHorizon) + 14 * p.coupling * p.deficit :=
      (hq_lb r).resolve_right (not_lt.mpr hrs2.le)
    have hinvA_lb : (r - p.eventHorizon) * (137 / 175) / 1000 ≤ p.invMetricA r := by
      have hevA : p.invMetricA r = (r - p.eventHorizon) *
          (p.delta * (r ^ 2 + r * p.eventHorizon + p.eventHorizon ^ 2) -
            p.schwarzschildRadius * (r + p.eventHorizon) + 14 * p.coupling * p.deficit) /
          r ^ 3 := by
        rw [← hpoly_fac r, p.horizonCubic_toPoly_eval hr_pos.ne']
        field_simp [hr_pos.ne']
      rw [hevA]
      have hr3_le : r ^ 3 ≤ 1000 := by
        have := pow_le_pow_left₀ hr_pos.le hr.2.le 3; norm_num at this; exact this
      have hnum : (r - p.eventHorizon) * (137 / 175) ≤ (r - p.eventHorizon) *
          (p.delta * (r ^ 2 + r * p.eventHorizon + p.eventHorizon ^ 2) -
            p.schwarzschildRadius * (r + p.eventHorizon) + 14 * p.coupling * p.deficit) :=
        mul_le_mul_of_nonneg_left hq hrrp.le
      exact div_le_div₀ (by positivity) hnum (pow_pos hr_pos 3) hr3_le
    have hinvA_pos : 0 < p.invMetricA r := p.invMetricA_pos_of_gt_eventHorizon hr.1
    have hB_r : p.lapseB p.eventHorizon ≤ p.lapseB r := hB_ge r hr.1.le
    have hprod_lb : ((r - p.eventHorizon) * (137 / 175) / 1000) * p.lapseB p.eventHorizon ≤
        p.invMetricA r * p.lapseB r :=
      mul_le_mul hinvA_lb hB_r hB_pos_eh.le hinvA_pos.le
    have hAB_ub : p.metricA r / p.lapseB r ≤
        (1000 * 175 / (137 * p.lapseB p.eventHorizon)) * (r - p.eventHorizon)⁻¹ := by
      rw [p.metricA_apply, div_eq_mul_inv, ← mul_inv]
      have hlhs_pos : 0 < ((r - p.eventHorizon) * (137 / 175) / 1000) * p.lapseB p.eventHorizon :=
        mul_pos (div_pos (mul_pos hrrp (by norm_num)) (by norm_num)) hB_pos_eh
      calc (p.invMetricA r * p.lapseB r)⁻¹
          ≤ (((r - p.eventHorizon) * (137 / 175) / 1000) * p.lapseB p.eventHorizon)⁻¹ :=
            inv_anti₀ hlhs_pos hprod_lb
        _ = (1000 * 175 / (137 * p.lapseB p.eventHorizon)) * (r - p.eventHorizon)⁻¹ := by
            field_simp [hrrp.ne', hB_pos_eh.ne']
    have hsqrt_ub := Real.sqrt_le_sqrt hAB_ub
    rw [Real.sqrt_mul (by positivity)] at hsqrt_ub
    have hsq_inv : Real.sqrt (r - p.eventHorizon)⁻¹ = (r - p.eventHorizon) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hrrp.le]
    rwa [← hsq_inv]
  have h_rpow_int : IntegrableOn (fun r ↦ C * (r - p.eventHorizon) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo p.eventHorizon 10) volume := by
    have h0 : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 (10 - p.eventHorizon))
        volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hrp_lt_10)]
      norm_num
    have hshift : IntegrableOn (fun r : ℝ ↦ (r - p.eventHorizon) ^ (-(1 / 2 : ℝ)))
        (Set.Ioo p.eventHorizon 10) volume := by
      have hII := ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        (sub_nonneg.mpr hrp_lt_10.le)).mpr h0).comp_sub_right p.eventHorizon
      rw [zero_add, sub_add_cancel] at hII
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hrp_lt_10.le).mp hII
    exact hshift.const_mul C
  have hmeas : AEStronglyMeasurable (fun r ↦ Real.sqrt (p.metricA r / p.lapseB r))
      (volume.restrict (Set.Ioo p.eventHorizon 10)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine continuousOn_of_forall_continuousAt fun r hr ↦ ?_
    have hr_pos : 0 < r := p.eventHorizon_pos.trans hr.1
    have hcontA_inv : ContinuousAt p.invMetricA r := by
      have hfn : p.invMetricA = fun x : ℝ ↦ p.delta - p.schwarzschildRadius / x +
          14 * p.coupling * p.deficit / x ^ 2 - 18 * p.coupling * p.deficit * p.mass / x ^ 3 :=
        funext p.invMetricA_apply
      rw [hfn]
      exact (((continuousAt_const.sub (continuousAt_const.div continuousAt_id hr_pos.ne')).add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr_pos.ne'))).sub
        (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hr_pos.ne')))
    have hcontA : ContinuousAt p.metricA r := by
      have hfn : p.metricA = fun x : ℝ ↦ (p.invMetricA x)⁻¹ := funext p.metricA_apply
      rw [hfn]
      exact hcontA_inv.inv₀ (p.invMetricA_pos_of_gt_eventHorizon hr.1).ne'
    have hcontB : ContinuousAt p.lapseB r := by
      have hfn : p.lapseB = fun x : ℝ ↦ p.delta - p.schwarzschildRadius / x +
          20 * p.coupling * p.deficit / x ^ 2 - 30 * p.coupling * p.deficit * p.mass / x ^ 3 :=
        funext p.lapseB_apply
      rw [hfn]
      exact (((continuousAt_const.sub (continuousAt_const.div continuousAt_id hr_pos.ne')).add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr_pos.ne'))).sub
        (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hr_pos.ne')))
    have hB_pos : 0 < p.lapseB r := hB_pos_eh.trans_le (hB_ge r hr.1.le)
    exact (hcontA.div hcontB hB_pos.ne').sqrt
  refine ⟨hr5_lt, hB_pos_eh, hrp_lt_10, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrp_lt_10.le]
  exact h_rpow_int.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo hbound)

/-! ### 5. Eq. (466) (`\bar{a}_3` Typo in `P_4(r)`) -/

/-- The paper's printed degree-4 orbital polynomial `P_4(r)` containing the erroneous `\bar{a}_3`
coefficient `15 r_s α (1 - δ) b^2` instead of `-r_s b^2` (Eq. (466)). -/
def paperPolyFourBad (p : MonopoleBHParams) (b r : ℝ) : ℝ :=
  -15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * r +
    20 * p.coupling * b ^ 2 * p.deficit * r ^ 2 +
    15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * r ^ 3 +
    b ^ 2 * p.delta * r ^ 4

theorem paperPolyFourBad_def :
    paperPolyFourBad = fun p b r ↦
      -15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * r +
        20 * p.coupling * b ^ 2 * p.deficit * r ^ 2 +
        15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * r ^ 3 +
        b ^ 2 * p.delta * r ^ 4 := by rfl

@[simp] theorem paperPolyFourBad_apply (p : MonopoleBHParams) (b r : ℝ) :
    paperPolyFourBad p b r =
      -15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * r +
        20 * p.coupling * b ^ 2 * p.deficit * r ^ 2 +
        15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * r ^ 3 +
        b ^ 2 * p.delta * r ^ 4 := by rfl

/-- Counterexample to Eq. (466): `paperPolyFourBad` fails to match `orbitalPolyFour` on
Schwarzschild (`25600 ≠ 12800`) and fails to match `b^2 r^4 B(r)` on `typicalMonopoleParams`
(`30640 ≠ 6320`). -/
theorem erratum_orbitalPolyFour_a3_bar_counterexample :
    (let p := schwarzschildParams 1 one_pos
     paperPolyFourBad p 10 4 = 25600 ∧
       (p.orbitalPolyFour 10).eval 4 = 12800 ∧
       paperPolyFourBad p 10 4 ≠ (p.orbitalPolyFour 10).eval 4) ∧
      paperPolyFourBad typicalMonopoleParams 10 4 ≠
        (10 : ℝ) ^ 2 * 4 ^ 4 * typicalMonopoleParams.lapseB 4 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [paperPolyFourBad_apply, MonopoleBHParams.schwarzschildRadius_apply,
      MonopoleBHParams.delta_apply, schwarzschildParams_mass, schwarzschildParams_deficit,
      schwarzschildParams_coupling]
    norm_num
  · rw [(schwarzschildParams 1 one_pos).eval_orbitalPolyFour_eq 10 (by norm_num)]
    simp only [MonopoleBHParams.lapseB_apply, MonopoleBHParams.delta_apply,
      MonopoleBHParams.schwarzschildRadius_apply, schwarzschildParams_mass,
      schwarzschildParams_deficit, schwarzschildParams_coupling]
    norm_num
  · rw [(schwarzschildParams 1 one_pos).eval_orbitalPolyFour_eq 10 (by norm_num)]
    simp only [paperPolyFourBad_apply, MonopoleBHParams.lapseB_apply,
      MonopoleBHParams.delta_apply, MonopoleBHParams.schwarzschildRadius_apply,
      schwarzschildParams_mass, schwarzschildParams_deficit, schwarzschildParams_coupling]
    norm_num
  · rw [paperPolyFourBad_apply, MonopoleBHParams.lapseB_apply,
      MonopoleBHParams.delta_apply, MonopoleBHParams.schwarzschildRadius_apply]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    norm_num

/-! ### 6. Eq. (513) (`2M = 3 r_s / 2`) and Eq. (498) Real `arccos` Breakdown -/

/-- Counterexample to the Schwarzschild photon sphere misprint `r_p = 2M = 3 r_s / 2` (line 513):
for every `M > 0`, `2 M ≠ 3 (2 M) / 2`. -/
theorem erratum_schwarzschild_photonSphere_twoM_ne (M : ℝ) (hM : 0 < M) :
    2 * M ≠ 3 * (2 * M) / 2 := by
  linarith

/-- Depressed quadratic covariant `χ₂` from Eq. (509). -/
def paperChi2 (p : MonopoleBHParams) : ℝ :=
  3 * p.schwarzschildRadius ^ 2 / 4 - 40 * p.coupling * (1 - p.delta) * p.delta

theorem paperChi2_def : paperChi2 = fun p ↦
    3 * p.schwarzschildRadius ^ 2 / 4 - 40 * p.coupling * (1 - p.delta) * p.delta := by rfl

@[simp] theorem paperChi2_apply (p : MonopoleBHParams) :
    paperChi2 p =
      3 * p.schwarzschildRadius ^ 2 / 4 - 40 * p.coupling * (1 - p.delta) * p.delta := by rfl

/-- Depressed constant covariant `χ₃` from Eq. (510). -/
def paperChi3 (p : MonopoleBHParams) : ℝ :=
  5 / 4 * p.coupling * p.delta * (15 * p.delta ^ 2 - 23 * p.delta + 8) *
    p.schwarzschildRadius - p.schwarzschildRadius ^ 3 / 8

theorem paperChi3_def : paperChi3 = fun p ↦
    5 / 4 * p.coupling * p.delta * (15 * p.delta ^ 2 - 23 * p.delta + 8) *
      p.schwarzschildRadius - p.schwarzschildRadius ^ 3 / 8 := by rfl

@[simp] theorem paperChi3_apply (p : MonopoleBHParams) :
    paperChi3 p = 5 / 4 * p.coupling * p.delta * (15 * p.delta ^ 2 - 23 * p.delta + 8) *
      p.schwarzschildRadius - p.schwarzschildRadius ^ 3 / 8 := by rfl

/-- The paper's real trigonometric `r_p` formula from Eq. (498). -/
def paperPhotonSphereVieta (p : MonopoleBHParams) : ℝ :=
  -(2 / p.delta) * Real.sqrt (paperChi2 p / 3) *
    Real.cos (Real.arccos (3 * paperChi3 p / paperChi2 p * Real.sqrt (3 / paperChi2 p)) / 3 -
      4 * Real.pi / 3) + p.schwarzschildRadius / (2 * p.delta)

theorem paperPhotonSphereVieta_def : paperPhotonSphereVieta = fun p ↦
    -(2 / p.delta) * Real.sqrt (paperChi2 p / 3) *
      Real.cos (Real.arccos (3 * paperChi3 p / paperChi2 p * Real.sqrt (3 / paperChi2 p)) / 3 -
        4 * Real.pi / 3) + p.schwarzschildRadius / (2 * p.delta) := by rfl

@[simp] theorem paperPhotonSphereVieta_apply (p : MonopoleBHParams) :
    paperPhotonSphereVieta p = -(2 / p.delta) * Real.sqrt (paperChi2 p / 3) *
      Real.cos (Real.arccos (3 * paperChi3 p / paperChi2 p * Real.sqrt (3 / paperChi2 p)) / 3 -
        4 * Real.pi / 3) + p.schwarzschildRadius / (2 * p.delta) := by rfl

/-- Counterexample to Eq. (498) on `typicalMonopoleParams`: `χ₂ = 33/25 > 0`, `χ₃ = -101/80`, the
real `arccos` argument is strictly less than `-1`, and Lean's saturated `Real.arccos` produces a
value that is not a root of `photonCubic`. -/
theorem erratum_photonSphere_vieta_arccos_breakdown :
    let p := typicalMonopoleParams
    paperChi2 p = 33 / 25 ∧
      0 < paperChi2 p ∧
      paperChi3 p = -101 / 80 ∧
      3 * paperChi3 p / paperChi2 p * Real.sqrt (3 / paperChi2 p) < -1 ∧
      p.photonCubic.toPoly.eval (paperPhotonSphereVieta p) ≠ 0 := by
  dsimp only
  let p := typicalMonopoleParams
  have hchi2 : paperChi2 p = 33 / 25 := by
    rw [paperChi2_apply, p.schwarzschildRadius_apply, p.delta_apply]
    dsimp only [p]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    norm_num
  have hchi2_pos : 0 < paperChi2 p := by rw [hchi2]; norm_num
  have hchi3 : paperChi3 p = -101 / 80 := by
    rw [paperChi3_apply, p.schwarzschildRadius_apply, p.delta_apply]
    dsimp only [p]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    norm_num
  have harg_lt : 3 * paperChi3 p / paperChi2 p * Real.sqrt (3 / paperChi2 p) < -1 := by
    rw [hchi2, hchi3]
    have hs : Real.sqrt (3 / (33 / 25 : ℝ)) = 5 / Real.sqrt 11 := by
      rw [show (3 / (33 / 25 : ℝ)) = 5 ^ 2 / 11 by norm_num, Real.sqrt_div (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hs]
    have h11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
    have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    rw [show 3 * (-101 / 80 : ℝ) / (33 / 25) * (5 / Real.sqrt 11) =
      -(2525 / 176) / Real.sqrt 11 by ring, div_lt_iff₀ h11]
    nlinarith
  have hev_ne : p.photonCubic.toPoly.eval (paperPhotonSphereVieta p) ≠ 0 := by
    have harc : Real.arccos
        (3 * paperChi3 p / paperChi2 p * Real.sqrt (3 / paperChi2 p)) = Real.pi :=
      Real.arccos_of_le_neg_one harg_lt.le
    have hcos : Real.cos (Real.pi / 3 - 4 * Real.pi / 3) = -1 := by
      rw [show Real.pi / 3 - 4 * Real.pi / 3 = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    have hrp_eq : paperPhotonSphereVieta p = (4 * Real.sqrt 11 + 10) / 7 := by
      rw [paperPhotonSphereVieta_apply, harc, hcos, hchi2, p.delta_apply,
        p.schwarzschildRadius_apply]
      have hs : Real.sqrt (33 / 25 / 3 : ℝ) = Real.sqrt 11 / 5 := by
        rw [show (33 / 25 / 3 : ℝ) = 11 / 5 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hs]
      dsimp only [p]
      simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit]
      ring
    rw [hrp_eq, Cubic.eval_toPoly, MonopoleBHParams.photonCubic_a, MonopoleBHParams.photonCubic_b,
      MonopoleBHParams.photonCubic_c, MonopoleBHParams.photonCubic_d,
      p.delta_apply, p.schwarzschildRadius_apply]
    dsimp only [p]
    simp only [typicalMonopoleParams_mass, typicalMonopoleParams_deficit,
      typicalMonopoleParams_coupling]
    have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have h_calc : 2 * (1 - 3 / 10) * ((4 * Real.sqrt 11 + 10) / 7) ^ 3 +
        -3 * (2 * 1) * ((4 * Real.sqrt 11 + 10) / 7) ^ 2 +
        80 * (1 / 5) * (3 / 10) * ((4 * Real.sqrt 11 + 10) / 7) +
        -75 * (1 / 5) * (3 / 10) * (2 * 1) =
        (176 * Real.sqrt 11 - 2525) / 245 := by
      calc 2 * (1 - 3 / 10) * ((4 * Real.sqrt 11 + 10) / 7) ^ 3 +
            -3 * (2 * 1) * ((4 * Real.sqrt 11 + 10) / 7) ^ 2 +
            80 * (1 / 5) * (3 / 10) * ((4 * Real.sqrt 11 + 10) / 7) +
            -75 * (1 / 5) * (3 / 10) * (2 * 1)
          = -505 / 49 + Real.sqrt 11 * (-528 / 245) +
              (Real.sqrt 11 ^ 2 * Real.sqrt 11) * (64 / 245) := by ring
        _ = (176 * Real.sqrt 11 - 2525) / 245 := by rw [hsq11]; ring
    rw [h_calc]
    have hlt11 : Real.sqrt 11 < 4 := by
      have : Real.sqrt 11 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  exact ⟨hchi2, hchi2_pos, hchi3, harg_lt, hev_ne⟩

/-! ### 7. Lines 540 and 659 (`P_8(r)` Positive Roots) -/

/-- Counterexample to the claims on lines 540 and 659 that `P_8(r)` has only two positive roots
for `b > b_p` and no positive roots for `b < b_p`: `eventHorizon` is strictly positive and always
a root of `orbitalPolyEight b` for every `p : MonopoleBHParams` and `b : ℝ`. -/
theorem erratum_orbitalPolyEight_always_has_eventHorizon_root (p : MonopoleBHParams) (b : ℝ) :
    0 < p.eventHorizon ∧ (p.orbitalPolyEight b).eval p.eventHorizon = 0 := by
  refine ⟨p.eventHorizon_pos, ?_⟩
  rw [p.orbitalPolyEight_eq b]
  simp [p.horizonCubic_eval_eventHorizon]

/-! ### 8. Eqs. (544), (601), and (617) (`X = 1 - r / r_d`, `4 b^2 / r_d^2`, and `\tilde{F}_D`) -/

/-- Counterexample to Eqs. (544) and (601) on Schwarzschild (`M = 1`, `b = 10`): `3 < r_d < 10`,
so `X = 1 - r / r_d < 0` on `(r_d, ∞)` (making `√(X * l) = 0` for all `l ≥ 0`) and
`4 b^2 / r_d^2 ≠ b / r_d`. -/
theorem erratum_ofk_and_deflection_schwarzschild_counterexample :
    let p := schwarzschildParams 1 one_pos
    p.nullEffectivePotential 10 < 1 / (10 : ℝ) ^ 2 ∧
      (1 / (10 : ℝ) ^ 2 < p.nullEffectivePotential 3) ∧
      (∃ r_d ∈ Set.Ioo (3 : ℝ) 10, p.nullEffectivePotential r_d = 1 / (10 : ℝ) ^ 2) ∧
      (∀ r_d : ℝ, 3 < r_d → p.nullEffectivePotential r_d = 1 / (10 : ℝ) ^ 2 →
        3 < r_d ∧ r_d < 10 ∧
          (∀ r : ℝ, r_d < r → ∀ l : ℝ, 0 ≤ l →
            1 - r / r_d < 0 ∧ Real.sqrt ((1 - r / r_d) * l) = 0) ∧
          1 < 10 / r_d ∧
          (10 : ℝ) ^ 2 ≠ 10 * r_d ∧
          4 * (10 : ℝ) ^ 2 / r_d ^ 2 ≠ 10 / r_d) := by
  dsimp only
  let p := schwarzschildParams 1 one_pos
  have hV10 : p.nullEffectivePotential 10 < 1 / (10 : ℝ) ^ 2 := by
    rw [p.nullEffectivePotential_apply, MonopoleBHParams.lapseB_schwarzschildParams]
    norm_num
  have hV3 : 1 / (10 : ℝ) ^ 2 < p.nullEffectivePotential 3 := by
    rw [p.nullEffectivePotential_apply, MonopoleBHParams.lapseB_schwarzschildParams]
    norm_num
  have hanti : StrictAntiOn p.nullEffectivePotential (Set.Ici 3) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 3) ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := by
        have h3x : (3 : ℝ) ≤ x := Set.mem_Ici.mp hx
        linarith
      exact (p.hasDerivAt_nullEffectivePotential hx0).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      rw [p.deriv_nullEffectivePotential hx0.ne', p.photonCubic_toPoly_eval,
        p.delta_apply, p.schwarzschildRadius_apply]
      dsimp only [p]
      simp only [schwarzschildParams_mass, schwarzschildParams_deficit,
        schwarzschildParams_coupling]
      have hnum : 0 < 2 * (1 - 0) * x ^ 3 - 3 * (2 * 1) * x ^ 2 +
          80 * 0 * 0 * x - 75 * 0 * 0 * (2 * 1) := by
        have h3x : 3 < x := Set.mem_Ioi.mp hx
        nlinarith [sq_pos_of_pos hx0]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (pow_pos hx0 6)
  have hcont : ContinuousOn p.nullEffectivePotential (Set.Icc 3 10) := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (p.hasDerivAt_nullEffectivePotential hx0).continuousAt.continuousWithinAt
  have hex : ∃ r_d ∈ Set.Ioo (3 : ℝ) 10, p.nullEffectivePotential r_d = 1 / (10 : ℝ) ^ 2 := by
    obtain ⟨r_d, hrd_mem, hrd_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 10) hcont
      ⟨hV10.le, hV3.le⟩
    refine ⟨r_d, ⟨?_, ?_⟩, hrd_eq⟩
    · exact hrd_mem.1.lt_of_ne fun h ↦ absurd hrd_eq (h ▸ hV3.ne')
    · exact hrd_mem.2.lt_of_ne fun h ↦ absurd hrd_eq (h ▸ hV10.ne)
  refine ⟨hV10, hV3, hex, fun r_d hr3 hrd_eq ↦ ?_⟩
  have hrd_lt10 : r_d < 10 := by
    by_contra! hle
    have hV_le := hanti.antitoneOn (Set.mem_Ici.mpr (by norm_num : (3 : ℝ) ≤ 10))
      (Set.mem_Ici.mpr hr3.le) hle
    linarith
  have hrd_pos : 0 < r_d := by linarith
  have h1_lt : 1 < 10 / r_d := (one_lt_div hrd_pos).mpr hrd_lt10
  refine ⟨hr3, hrd_lt10, fun r hr l hl ↦ ?_, h1_lt, ?_, ?_⟩
  · have hX : 1 - r / r_d < 0 := sub_neg.mpr ((one_lt_div hrd_pos).mpr hr)
    exact ⟨hX, Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonpos_of_nonneg hX.le hl)⟩
  · intro h; nlinarith
  · intro h
    have hmul : 4 * (10 : ℝ) ^ 2 = 10 * r_d := by
      have h' : 4 * (10 : ℝ) ^ 2 / r_d ^ 2 * r_d ^ 2 = 10 / r_d * r_d ^ 2 :=
        congrArg (· * r_d ^ 2) h
      field_simp [hrd_pos.ne'] at h'
      linarith
    linarith

/-- Counterexample to Eq. (617)'s Gamma prefactor: at `a = 1`, `c = 3 / 2`, the printed prefactor
`Γ(a) Γ(c - a) / Γ(c)` equals `2` rather than the standard Beta normalization `1 / 2`. -/
theorem erratum_tFD_gamma_normalization :
    Real.Gamma 1 * Real.Gamma (3 / 2 - 1) / Real.Gamma (3 / 2) = 2 ∧
      Real.Gamma (3 / 2) / (Real.Gamma 1 * Real.Gamma (3 / 2 - 1)) = 1 / 2 := by
  have hG12_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one, one_mul, hG32]
  constructor <;> field_simp [hG12_pos.ne']

end

end Papers.arxiv_2409_17031
