module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison M. Carson, Jeffrey W. Banks,
   William D. Henshaw, Donald W. Schwendeman, "High-order Accurate Implicit-Explicit
   Time-Stepping Schemes for Wave Equations on Overset Grids", arXiv:2404.14592,
   https://arxiv.org/abs/2404.14592. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.SchurVonNeumann
public import Papers.arxiv_2404_14592.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability of Implicit and Explicit Modified Equation Wave Schemes

This module formalizes the periodic von Neumann Fourier stability theory for the second-order and
fourth-order modified equation (ME) wave schemes in `arXiv:2404.14592v1`, proved under standard
Lean axioms:

1. **Amplification cosine symbols and Fourier mode reduction**: `imeAmplificationNum`,
   `imeAmplificationDenom`, single-step predictor mode diagonalization, trajectory recurrence
   reduction `satisfiesMEPredictor_fourierMode_iff`, and the Dahlquist stability characterization
   `isPeriodicWaveStable_mePredictor_iff`.
2. **Unconditional stability and sharpness of IME2**: `ime2_num_abs_lt_denom`,
   `ime2_unconditionally_stable` for $\alpha_2 \ge 1 / 4$, and the sharpness converse
   `not_ime2_unconditionally_stable_of_lt_quarter` for $\alpha_2 < 1 / 4$.
3. **Unconditional stability of IME4**: equivalence of the piecewise parameter region with
   $\alpha_2 \ge 1 / 12 \land \mathrm{ime4Alpha4Bound}(\alpha_2) \le \alpha_4$, symbol inequality
   `ime4_num_abs_lt_denom`, and `ime4_unconditionally_stable`.
4. **Explicit CFL-one stability of EME2 and EME4**: `eme2_cfl_one_stable` and
   `eme4_cfl_one_stable` under $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$.
5. **Intended-domain 2D and 3D periodic grid witnesses**: concrete $4 \times 4$ and
   $4 \times 4 \times 4$ periodic grid instantiations at default ($\alpha_2 = 1 / 4$,
   $\alpha_4 = 1 / 12$) and trapezoidal ($\alpha_2 = 1 / 2$, $\alpha_4 = 5 / 24$) parameters,
   together with explicit CFL-one and sub-threshold instability witnesses.

## Main declarations

* `Papers.arxiv_2404_14592.imeAmplificationNum`,
  `Papers.arxiv_2404_14592.imeAmplificationDenom`,
  `Papers.arxiv_2404_14592.satisfiesMEPredictor_fourierMode_iff`,
  `Papers.arxiv_2404_14592.isPeriodicWaveStable_mePredictor_iff`.
* `Papers.arxiv_2404_14592.ime2_num_abs_lt_denom`,
  `Papers.arxiv_2404_14592.ime2_unconditionally_stable`,
  `Papers.arxiv_2404_14592.not_ime2_unconditionally_stable_of_lt_quarter`.
* `Papers.arxiv_2404_14592.ime4_stability_condition_iff`,
  `Papers.arxiv_2404_14592.ime4_num_abs_lt_denom`,
  `Papers.arxiv_2404_14592.ime4_unconditionally_stable`.
* `Papers.arxiv_2404_14592.eme2_cfl_one_stable`,
  `Papers.arxiv_2404_14592.eme4_cfl_one_stable`.

## Source correspondence

`modifiedEquationSchemes.tex` and `stabilityProofs.tex`
(`arXiv:2404.14592v1`):
* `modifiedEquationSchemes.tex:181-185`: `eme2_num_abs_lt_one_of_cfl`,
  `eme4_num_abs_lt_one_of_cfl`, `eme2_cfl_one_stable`, `eme4_cfl_one_stable`.
* `\label{thm:stabilityIME2}`, `\label{thm:stabilityIME2A}`: `ime2_num_abs_lt_denom`,
  `ime2_unconditionally_stable`, `not_ime2_unconditionally_stable_of_lt_quarter`.
* `\label{thm:stabilityIME4}`, `\label{eq:stabilityConditionIME4}`:
  `ime4_stability_condition_iff`, `ime4_num_abs_lt_denom`, `ime4_unconditionally_stable`.
* `numericalResults.tex:16`, `matrixStability.tex:197`: 2D and 3D default and trapezoidal
  stability witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14592

/-! ### 1. Amplification Cosine Symbols & Mode Recurrence Reduction -/

section ModeReduction

/-- Numerator of the modified-equation cosine amplification parameter $b$ on Fourier mode $k$:
$1 - \frac{1}{2}(1 - 2\alpha_2)(-\widehat{\mathcal{L}}_{2,h}(k))\Delta t^2$ for $p = 2$, and
$1 - \frac{1}{2}(1 - 2\alpha_2)(-\widehat{\mathcal{L}}_{4,h}(k))\Delta t^2 -
\frac{1}{2}(\alpha_2 - 2\alpha_4 - \frac{1}{12})(-\widehat{\mathcal{L}}_{2,h}(k))^2\Delta t^4$
for $p = 4$ (defaulting to $1$ for other orders). -/
noncomputable def imeAmplificationNum {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ : ℝ) (k : PeriodicGrid nd N) : ℝ :=
  if p = 2 then
    1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 2 k * dt ^ 2
  else if p = 4 then
    1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 4 k * dt ^ 2 -
      (1 / 2) * (α₂ - 2 * α₄ - 1 / 12) * waveSymbolNeg N c 2 k ^ 2 * dt ^ 4
  else 1

/-- Definitional unfolding of `imeAmplificationNum`. -/
theorem imeAmplificationNum_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ : ℝ) (k : PeriodicGrid nd N) :
    imeAmplificationNum N c dt p α₂ α₄ k =
      if p = 2 then
        1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 2 k * dt ^ 2
      else if p = 4 then
        1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 4 k * dt ^ 2 -
          (1 / 2) * (α₂ - 2 * α₄ - 1 / 12) * waveSymbolNeg N c 2 k ^ 2 * dt ^ 4
      else 1 := by rfl

/-- Second-order ($p = 2$) evaluation of `imeAmplificationNum`. -/
@[simp, grind =]
theorem imeAmplificationNum_two {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (k : PeriodicGrid nd N) :
    imeAmplificationNum N c dt 2 α₂ α₄ k =
      1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 2 k * dt ^ 2 := by
  simp [imeAmplificationNum_def]

/-- Fourth-order ($p = 4$) evaluation of `imeAmplificationNum`. -/
@[simp, grind =]
theorem imeAmplificationNum_four {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (k : PeriodicGrid nd N) :
    imeAmplificationNum N c dt 4 α₂ α₄ k =
      1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 4 k * dt ^ 2 -
        (1 / 2) * (α₂ - 2 * α₄ - 1 / 12) * waveSymbolNeg N c 2 k ^ 2 * dt ^ 4 := by
  simp [imeAmplificationNum_def]

/-- At zero wave-number $k = 0$, `imeAmplificationNum` equals $1$. -/
@[simp]
theorem imeAmplificationNum_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ) :
    imeAmplificationNum N c dt p α₂ α₄ 0 = 1 := by
  rw [imeAmplificationNum_def]
  split_ifs <;> simp

/-- Denominator of the modified-equation cosine amplification parameter $b$ on Fourier mode $k$:
$1 + \alpha_2(-\widehat{\mathcal{L}}_{2,h}(k))\Delta t^2$ for $p = 2$, and
$1 + \alpha_2(-\widehat{\mathcal{L}}_{4,h}(k))\Delta t^2 +
\alpha_4(-\widehat{\mathcal{L}}_{2,h}(k))^2\Delta t^4$ for $p = 4$ (defaulting to $1$ for other
orders). -/
noncomputable def imeAmplificationDenom {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ : ℝ) (k : PeriodicGrid nd N) : ℝ :=
  if p = 2 then
    1 + α₂ * waveSymbolNeg N c 2 k * dt ^ 2
  else if p = 4 then
    1 + α₂ * waveSymbolNeg N c 4 k * dt ^ 2 + α₄ * waveSymbolNeg N c 2 k ^ 2 * dt ^ 4
  else 1

/-- Definitional unfolding of `imeAmplificationDenom`. -/
theorem imeAmplificationDenom_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ : ℝ) (k : PeriodicGrid nd N) :
    imeAmplificationDenom N c dt p α₂ α₄ k =
      if p = 2 then
        1 + α₂ * waveSymbolNeg N c 2 k * dt ^ 2
      else if p = 4 then
        1 + α₂ * waveSymbolNeg N c 4 k * dt ^ 2 + α₄ * waveSymbolNeg N c 2 k ^ 2 * dt ^ 4
      else 1 := by rfl

/-- Second-order ($p = 2$) evaluation of `imeAmplificationDenom`. -/
@[simp, grind =]
theorem imeAmplificationDenom_two {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (k : PeriodicGrid nd N) :
    imeAmplificationDenom N c dt 2 α₂ α₄ k = 1 + α₂ * waveSymbolNeg N c 2 k * dt ^ 2 := by
  simp [imeAmplificationDenom_def]

/-- Fourth-order ($p = 4$) evaluation of `imeAmplificationDenom`. -/
@[simp, grind =]
theorem imeAmplificationDenom_four {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (k : PeriodicGrid nd N) :
    imeAmplificationDenom N c dt 4 α₂ α₄ k =
      1 + α₂ * waveSymbolNeg N c 4 k * dt ^ 2 + α₄ * waveSymbolNeg N c 2 k ^ 2 * dt ^ 4 := by
  simp [imeAmplificationDenom_def]

/-- At zero wave-number $k = 0$, `imeAmplificationDenom` equals $1$. -/
@[simp]
theorem imeAmplificationDenom_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ) :
    imeAmplificationDenom N c dt p α₂ α₄ 0 = 1 := by
  rw [imeAmplificationDenom_def]
  split_ifs <;> simp

/-- Unified Fourier mode action of `imeSpatialRHS` for $p \in \{2, 4\}$ and $\Delta t \ne 0$
expressed directly in terms of `imeAmplificationNum` and `imeAmplificationDenom`. -/
theorem imeSpatialRHS_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) {dt : ℝ} (hdt : dt ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 4) (α₂ α₄ : ℝ)
    (z₁ z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    imeSpatialRHS N c dt p α₂ α₄ (fun j ↦ z₁ * fourierMode N k j)
        (fun j ↦ z₂ * fourierMode N k j) (fun j ↦ z₃ * fourierMode N k j) =
      (((dt ^ 2 : ℝ) : ℂ)⁻¹ *
        (((1 - imeAmplificationDenom N c dt p α₂ α₄ k : ℝ) : ℂ) * z₁ +
          ((2 * imeAmplificationNum N c dt p α₂ α₄ k - 2 : ℝ) : ℂ) * z₂ +
          ((1 - imeAmplificationDenom N c dt p α₂ α₄ k : ℝ) : ℂ) * z₃)) •
        fourierMode N k := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  rcases hp with rfl | rfl
  · rw [imeSpatialRHS_two, ime2SpatialRHS_fourierMode, imeAmplificationDenom_two,
      imeAmplificationNum_two]
    congr 1; push_cast; field_simp [hdtC]; ring
  · rw [imeSpatialRHS_four, ime4SpatialRHS_fourierMode, imeAmplificationDenom_four,
      imeAmplificationNum_four]
    congr 1; push_cast; field_simp [hdtC]; ring

/-- Single-step Fourier mode equivalence for the three-level modified-equation predictor equation
with $\Delta t \ne 0$ and $p \in \{2, 4\}$. -/
theorem imePredictorStep_fourierMode_iff {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) {dt : ℝ} (hdt : dt ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 4) (α₂ α₄ : ℝ)
    (z₁ z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    (dt ^ 2)⁻¹ • ((fun j ↦ z₁ * fourierMode N k j) -
        (2 : ℝ) • (fun j ↦ z₂ * fourierMode N k j) +
        (fun j ↦ z₃ * fourierMode N k j)) =
      imeSpatialRHS N c dt p α₂ α₄ (fun j ↦ z₁ * fourierMode N k j)
        (fun j ↦ z₂ * fourierMode N k j) (fun j ↦ z₃ * fourierMode N k j) ↔
      (imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) * z₁ -
        2 * (imeAmplificationNum N c dt p α₂ α₄ k : ℂ) * z₂ +
        (imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) * z₃ = 0 := by
  have hdt2 : ((dt ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hdt)
  have hlhs : (dt ^ 2)⁻¹ • ((fun j ↦ z₁ * fourierMode N k j) -
        (2 : ℝ) • (fun j ↦ z₂ * fourierMode N k j) +
        (fun j ↦ z₃ * fourierMode N k j)) =
      (((dt ^ 2 : ℝ) : ℂ)⁻¹ * (z₁ - 2 * z₂ + z₃)) • fourierMode N k := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  rw [hlhs, imeSpatialRHS_fourierMode N c hdt hp α₂ α₄ z₁ z₂ z₃ k, fourierMode_module_smul_eq_iff,
    inv_mul_eq_iff_eq_mul₀ hdt2, ← mul_assoc, mul_inv_cancel₀ hdt2, one_mul]
  push_cast
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Trajectory mode recurrence equivalence: for $\Delta t \ne 0$ and $p \in \{2, 4\}$, a single
Fourier mode trajectory $\hat{u}_n e^{i k \cdot x_j}$ satisfies `SatisfiesMEPredictor` if and only
if $\hat{u}$ satisfies the symmetric two-step scalar recurrence with coefficients
`imeAmplificationDenom` and `imeAmplificationNum`. -/
theorem satisfiesMEPredictor_fourierMode_iff {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hdt : dt ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 4) {α₂ α₄ : ℝ}
    (uHat : ℕ → ℂ) (k : PeriodicGrid nd N) :
    SatisfiesMEPredictor N c dt p α₂ α₄ (fun n j ↦ uHat n * fourierMode N k j) ↔
      ∀ n : ℕ, (imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) * uHat (n + 2) -
        2 * (imeAmplificationNum N c dt p α₂ α₄ k : ℂ) * uHat (n + 1) +
        (imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) * uHat n = 0 := by
  rw [satisfiesMEPredictor_iff]
  refine forall_congr' fun n ↦ ?_
  rw [timeSecondDiff_def]
  exact imePredictorStep_fourierMode_iff N c hdt hp α₂ α₄ (uHat (n + 2)) (uHat (n + 1)) (uHat n) k

private def twoStepPair (b c u₀ u₁ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (u₀, u₁)
  | n + 1 =>
    let p := twoStepPair b c u₀ u₁ n
    (p.2, 2 * b * p.2 - c * p.1)

/-- Existence of a complex sequence solving any monic two-step linear recurrence
$u_{n + 2} - 2 b u_{n + 1} + c u_n = 0$ from prescribed initial values $(u_0, u_1)$. -/
theorem exists_twoStep_solution (b c u₀ u₁ : ℂ) :
    ∃ uHat : ℕ → ℂ, uHat 0 = u₀ ∧ uHat 1 = u₁ ∧
      ∀ n : ℕ, uHat (n + 2) - 2 * b * uHat (n + 1) + c * uHat n = 0 := by
  refine ⟨fun n ↦ (twoStepPair b c u₀ u₁ n).1, rfl, rfl, fun n ↦ ?_⟩
  change (2 * b * (twoStepPair b c u₀ u₁ n).2 - c * (twoStepPair b c u₀ u₁ n).1) -
    2 * b * (twoStepPair b c u₀ u₁ n).2 + c * (twoStepPair b c u₀ u₁ n).1 = 0
  ring

/-- Master von Neumann stability characterization for `SatisfiesMEPredictor`: for $\Delta t > 0$
and $p \in \{2, 4\}$, `SatisfiesMEPredictor N c dt p α₂ α₄` is periodic-wave stable if and only if
every nonzero wave-number $k \ne 0$ has nonvanishing denominator and amplification cosine strictly
bounded by $1$ in magnitude. -/
theorem isPeriodicWaveStable_mePredictor_iff {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hdt : 0 < dt) {p : ℕ} (hp : p = 2 ∨ p = 4) {α₂ α₄ : ℝ} :
    IsPeriodicWaveStable dt (SatisfiesMEPredictor N c dt p α₂ α₄) ↔
      ∀ k : PeriodicGrid nd N, k ≠ 0 →
        imeAmplificationDenom N c dt p α₂ α₄ k ≠ 0 ∧
          |imeAmplificationNum N c dt p α₂ α₄ k /
            imeAmplificationDenom N c dt p α₂ α₄ k| < 1 := by
  rw [isPeriodicWaveStable_iff]
  constructor
  · rintro ⟨hsolv, hbdd, _⟩ k hk
    set D : ℝ := imeAmplificationDenom N c dt p α₂ α₄ k
    set B : ℝ := imeAmplificationNum N c dt p α₂ α₄ k
    have hD : D ≠ 0 := by
      intro hD0
      by_cases hB0 : B = 0
      · have hgrow : SatisfiesMEPredictor N c dt p α₂ α₄
            (fun n j ↦ (n : ℂ) * fourierMode N k j) := by
          rw [satisfiesMEPredictor_fourierMode_iff N hdt.ne' hp]
          intro n; simp [D, B, hD0, hB0]
        rcases hbdd k hk (fun n ↦ (n : ℂ)) hgrow with ⟨M, hM⟩
        rcases exists_nat_gt M with ⟨m, hm⟩
        have hm_le : (m : ℝ) ≤ M := by simpa [Complex.norm_natCast] using hM m
        linarith
      · rcases hsolv k 0 1 with ⟨uHat, hu0, hu1, hu⟩
        have hrec0 := (satisfiesMEPredictor_fourierMode_iff N hdt.ne' hp uHat k).mp hu 0
        simp only [D, hD0, Complex.ofReal_zero, zero_mul, hu0, hu1, mul_one, zero_sub,
          add_zero, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
          Complex.ofReal_eq_zero] at hrec0
        exact hB0 hrec0
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    refine ⟨hD, (LinearMultistep.satisfiesDahlquistRootCondition_quadraticStabilityPoly_one_iff
      (B / D)).mp ((LinearMultistep.bounded_twoStep_iff_satisfiesDahlquistRootCondition
      (B / D) 1).mp fun uHat huHat ↦ hbdd k hk uHat ?_)⟩
    rw [satisfiesMEPredictor_fourierMode_iff N hdt.ne' hp]
    intro n
    have hstep := huHat n
    push_cast at hstep
    have hmul : (D : ℂ) * (uHat (n + 2) - 2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) +
        1 * uHat n) = 0 := by rw [hstep, mul_zero]
    calc (D : ℂ) * uHat (n + 2) - 2 * (B : ℂ) * uHat (n + 1) + (D : ℂ) * uHat n
        = (D : ℂ) * (uHat (n + 2) - 2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) + 1 * uHat n) := by
            field_simp [hDC]
      _ = 0 := hmul
  · intro hmode
    refine ⟨fun k u₀ u₁ ↦ ?_, fun k hk uHat hu ↦ ?_, fun c₀ c₁ ↦ ?_⟩
    · set D : ℝ := imeAmplificationDenom N c dt p α₂ α₄ k
      set B : ℝ := imeAmplificationNum N c dt p α₂ α₄ k
      have hD : D ≠ 0 := by
        by_cases hk : k = 0
        · subst hk; simp [D]
        · exact (hmode k hk).1
      have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
      rcases exists_twoStep_solution ((B / D : ℝ) : ℂ) 1 u₀ u₁ with ⟨uHat, hu0, hu1, hrec⟩
      refine ⟨uHat, hu0, hu1, (satisfiesMEPredictor_fourierMode_iff N hdt.ne' hp uHat k).mpr
        fun n ↦ ?_⟩
      have hstep := hrec n
      push_cast at hstep
      calc (D : ℂ) * uHat (n + 2) - 2 * (B : ℂ) * uHat (n + 1) + (D : ℂ) * uHat n
          = (D : ℂ) * (uHat (n + 2) - 2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) + 1 * uHat n) := by
              field_simp [hDC]
        _ = 0 := by rw [hstep, mul_zero]
    · obtain ⟨hD, habs⟩ := hmode k hk
      set D : ℝ := imeAmplificationDenom N c dt p α₂ α₄ k
      set B : ℝ := imeAmplificationNum N c dt p α₂ α₄ k
      have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
      have hDahl : LinearMultistep.SatisfiesDahlquistRootCondition
          (LinearMultistep.quadraticStabilityPoly (B / D) 1) :=
        (LinearMultistep.satisfiesDahlquistRootCondition_quadraticStabilityPoly_one_iff
          (B / D)).mpr habs
      refine (LinearMultistep.bounded_twoStep_iff_satisfiesDahlquistRootCondition (B / D) 1).mpr
        hDahl uHat fun n ↦ ?_
      have hstep := (satisfiesMEPredictor_fourierMode_iff N hdt.ne' hp uHat k).mp hu n
      push_cast
      have hdiv : ((D : ℂ) * uHat (n + 2) - 2 * (B : ℂ) * uHat (n + 1) + (D : ℂ) * uHat n) /
          (D : ℂ) = 0 := by rw [hstep, zero_div]
      calc uHat (n + 2) - 2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) + 1 * uHat n
          = ((D : ℂ) * uHat (n + 2) - 2 * (B : ℂ) * uHat (n + 1) + (D : ℂ) * uHat n) /
              (D : ℂ) := by field_simp [hDC]
        _ = 0 := hdiv
    · rw [satisfiesMEPredictor_iff]
      intro n
      rw [timeSecondDiff_affine_const, imeSpatialRHS_const]

end ModeReduction

/-! ### 2. Unconditional Stability & Sharpness of IME2 -/

section IME2Stability

/-- For $c > 0$, $\alpha_2 \ge 1 / 4$, $\Delta t > 0$, and any nonzero wave-number $k \ne 0$, the
IME2 denominator strictly exceeds $1$ and strictly dominates the magnitude of the numerator. -/
theorem ime2_num_abs_lt_denom {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c α₂ : ℝ} (hc : 0 < c) (hα₂ : 1 / 4 ≤ α₂) {dt : ℝ} (hdt : 0 < dt)
    {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    1 < imeAmplificationDenom N c dt 2 α₂ 0 k ∧
      |imeAmplificationNum N c dt 2 α₂ 0 k| < imeAmplificationDenom N c dt 2 α₂ 0 k := by
  rw [imeAmplificationDenom_two, imeAmplificationNum_two]
  have hL₂ : 0 < waveSymbolNeg N c 2 k := waveSymbolNeg_two_pos N hc hk
  have hz : 0 < dt ^ 2 := sq_pos_of_pos hdt
  have hprod : 0 < waveSymbolNeg N c 2 k * dt ^ 2 := mul_pos hL₂ hz
  refine ⟨by nlinarith, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Unconditional periodic von Neumann stability of the second-order implicit modified-equation
scheme `SatisfiesIME2` when $\alpha_2 \ge 1 / 4$. -/
theorem ime2_unconditionally_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c α₂ : ℝ} (hc : 0 < c) (hα₂ : 1 / 4 ≤ α₂) {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIME2 N c dt α₂) := by
  rw [← satisfiesMEPredictor_two N c dt α₂ 0,
    isPeriodicWaveStable_mePredictor_iff N hdt (Or.inl rfl)]
  intro k hk
  obtain ⟨hden, hnum⟩ := ime2_num_abs_lt_denom N hc hα₂ hdt hk
  have hden_pos : 0 < imeAmplificationDenom N c dt 2 α₂ 0 k := by linarith
  refine ⟨hden_pos.ne', ?_⟩
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  exact hnum

/-- Sharpness of the threshold $\alpha_2 \ge 1 / 4$ for IME2: on any periodic grid with at least
one coordinate of size $N_d \ge 2$, if $c > 0$ and $\alpha_2 < 1 / 4$, then `SatisfiesIME2` is not
unconditionally stable for all $\Delta t > 0$. -/
theorem not_ime2_unconditionally_stable_of_lt_quarter {nd : ℕ} (N : Fin nd → ℕ)
    [∀ d, NeZero (N d)] (hN : ∃ d : Fin nd, 2 ≤ N d) {c α₂ : ℝ} (hc : 0 < c)
    (hα₂ : α₂ < 1 / 4) :
    ¬ (∀ dt : ℝ, 0 < dt → IsPeriodicWaveStable dt (SatisfiesIME2 N c dt α₂)) := by
  obtain ⟨d₀, hd₀⟩ := hN
  let k : PeriodicGrid nd N := periodicUnitVec N d₀
  have hk : k ≠ 0 := by
    intro hk0
    have h10 : (1 : ZMod (N d₀)) = 0 := by
      simpa [k, periodicUnitVec_apply] using congr_fun hk0 d₀
    let _ : Fact (1 < N d₀) := ⟨by omega⟩
    exact one_ne_zero h10
  have hL₂ : 0 < waveSymbolNeg N c 2 k := waveSymbolNeg_two_pos N hc hk
  set δ : ℝ := (1 / 2 - 2 * α₂) * waveSymbolNeg N c 2 k
  have hδ : 0 < δ := mul_pos (by linarith) hL₂
  let dt : ℝ := 1 + 1 / δ
  have hdt : 0 < dt := by positivity
  intro hstab
  have hpred : IsPeriodicWaveStable dt (SatisfiesMEPredictor N c dt 2 α₂ 0) := by
    simpa only [satisfiesMEPredictor_two] using hstab dt hdt
  rcases (isPeriodicWaveStable_mePredictor_iff N hdt (Or.inl rfl)).mp hpred k hk with ⟨hD0, habs⟩
  set D : ℝ := imeAmplificationDenom N c dt 2 α₂ 0 k
  set B : ℝ := imeAmplificationNum N c dt 2 α₂ 0 k
  have hD_abs : 0 < |D| := abs_pos.mpr hD0
  have hB_lt_D : |B| < |D| := (div_lt_one hD_abs).mp (by rwa [abs_div] at habs)
  have hsq : B ^ 2 < D ^ 2 := sq_lt_sq.mpr hB_lt_D
  have hdiff_pos : 0 < D - B := by
    change 0 < (1 + α₂ * waveSymbolNeg N c 2 k * dt ^ 2) -
      (1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 2 k * dt ^ 2)
    have hdt2 : 0 < waveSymbolNeg N c 2 k * dt ^ 2 := mul_pos hL₂ (sq_pos_of_pos hdt)
    linarith
  have hsum_neg : D + B < 0 := by
    have hsum_eq : D + B = 2 - δ * dt ^ 2 := by
      change (1 + α₂ * waveSymbolNeg N c 2 k * dt ^ 2) +
        (1 - (1 / 2) * (1 - 2 * α₂) * waveSymbolNeg N c 2 k * dt ^ 2) =
        2 - (1 / 2 - 2 * α₂) * waveSymbolNeg N c 2 k * dt ^ 2
      ring
    have hδ_dt : 2 < δ * dt ^ 2 := by
      have hexp : δ * dt ^ 2 = δ + 2 + 1 / δ := by
        simp only [dt]
        field_simp [hδ.ne']
        ring
      have hinv : 0 < 1 / δ := one_div_pos.mpr hδ
      linarith
    linarith
  have hmul : (D - B) * (D + B) < 0 := mul_neg_of_pos_of_neg hdiff_pos hsum_neg
  have hprod_eq : (D - B) * (D + B) = D ^ 2 - B ^ 2 := by ring
  linarith

end IME2Stability

/-! ### 3. Unconditional Stability of IME4 -/

section IME4Stability

/-- Equivalence between the compact bound $\frac{1}{12} \le \alpha_2 \land
\mathrm{ime4Alpha4Bound}(\alpha_2) \le \alpha_4$ and the two-branch piecewise stability region for
IME4. -/
theorem ime4_stability_condition_iff (α₂ α₄ : ℝ) :
    (1 / 12 ≤ α₂ ∧ ime4Alpha4Bound α₂ ≤ α₄) ↔
      (1 / 4 ≤ α₂ ∧ (1 / 4) * α₂ - 1 / 48 ≤ α₄) ∨
        (1 / 12 ≤ α₂ ∧ α₂ ≤ 1 / 4 ∧
          (1 / 4) * α₂ - 1 / 48 + (8 / 9) * (1 / 4 - α₂) ^ 2 ≤ α₄) := by
  constructor
  · rintro ⟨hα₂, hα₄⟩
    rcases le_or_gt (1 / 4) α₂ with hq | hq
    · rw [ime4Alpha4Bound_of_quarter_le hq] at hα₄
      exact Or.inl ⟨hq, hα₄⟩
    · rw [ime4Alpha4Bound_of_le_quarter hq.le] at hα₄
      exact Or.inr ⟨hα₂, hq.le, hα₄⟩
  · rintro (⟨hq, hα₄⟩ | ⟨hα₂, hq, hα₄⟩)
    · exact ⟨by linarith, by rwa [ime4Alpha4Bound_of_quarter_le hq]⟩
    · exact ⟨hα₂, by rwa [ime4Alpha4Bound_of_le_quarter hq]⟩

/-- For $c > 0$, $\alpha_2 \ge 1 / 12$, $\alpha_4 \ge \mathrm{ime4Alpha4Bound}(\alpha_2)$,
$\Delta t > 0$, and any nonzero wave-number $k \ne 0$, the IME4 denominator strictly exceeds $1$
and strictly dominates the magnitude of the numerator. -/
theorem ime4_num_abs_lt_denom {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c α₂ α₄ : ℝ} (hc : 0 < c) (hα₂ : 1 / 12 ≤ α₂) (hα₄ : ime4Alpha4Bound α₂ ≤ α₄)
    {dt : ℝ} (hdt : 0 < dt) {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    1 < imeAmplificationDenom N c dt 4 α₂ α₄ k ∧
      |imeAmplificationNum N c dt 4 α₂ α₄ k| < imeAmplificationDenom N c dt 4 α₂ α₄ k := by
  rw [imeAmplificationDenom_four, imeAmplificationNum_four]
  set L₂ : ℝ := waveSymbolNeg N c 2 k
  set L₄ : ℝ := waveSymbolNeg N c 4 k
  set z : ℝ := dt ^ 2
  have hL₂ : 0 < L₂ := waveSymbolNeg_two_pos N hc hk
  have hL₄ : 0 < L₄ := waveSymbolNeg_four_pos N hc hk
  have hL₄_le : L₄ ≤ (4 / 3) * L₂ := waveSymbolNeg_four_le_four_thirds N c k
  have hz : 0 < z := sq_pos_of_pos hdt
  have hα₄_nn : 0 ≤ α₄ := le_trans (ime4Alpha4Bound_nonneg hα₂) hα₄
  have hLz4 : 0 < L₄ * z := mul_pos hL₄ hz
  have hLz2_sq : 0 < L₂ ^ 2 * z ^ 2 := mul_pos (sq_pos_of_pos hL₂) (sq_pos_of_pos hz)
  refine ⟨by nlinarith, abs_lt.mpr ⟨?_, by nlinarith⟩⟩
  rcases le_or_gt (1 / 4) α₂ with hq | hq
  · rw [ime4Alpha4Bound_of_quarter_le hq] at hα₄
    nlinarith
  · rw [ime4Alpha4Bound_of_le_quarter hq.le] at hα₄
    have hlin : (2 * α₂ - 1 / 2) * (L₄ * z) ≥ -(8 / 3) * (1 / 4 - α₂) * (L₂ * z) := by
      have h43 : L₄ * z ≤ (4 / 3) * (L₂ * z) := by nlinarith
      nlinarith
    have hsq : 0 ≤ ((4 / 3) * (1 / 4 - α₂) * (L₂ * z) - 1) ^ 2 := sq_nonneg _
    nlinarith

/-- Unified strict denominator and cosine bound for both $p = 2$ ($\alpha_2 \ge 1 / 4$) and
$p = 4$ ($\alpha_2 \ge 1 / 12$, $\alpha_4 \ge \mathrm{ime4Alpha4Bound}(\alpha_2)$). -/
theorem ime_num_abs_lt_denom {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c : ℝ} (hc : 0 < c) {p : ℕ} {α₂ α₄ : ℝ}
    (hp : (p = 2 ∧ 1 / 4 ≤ α₂) ∨ (p = 4 ∧ 1 / 12 ≤ α₂ ∧ ime4Alpha4Bound α₂ ≤ α₄))
    {dt : ℝ} (hdt : 0 < dt) {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    1 < imeAmplificationDenom N c dt p α₂ α₄ k ∧
      |imeAmplificationNum N c dt p α₂ α₄ k| < imeAmplificationDenom N c dt p α₂ α₄ k := by
  rcases hp with ⟨rfl, hα₂⟩ | ⟨rfl, hα₂, hα₄⟩
  · simpa only [imeAmplificationDenom_two, imeAmplificationNum_two] using
      ime2_num_abs_lt_denom N hc hα₂ hdt hk
  · exact ime4_num_abs_lt_denom N hc hα₂ hα₄ hdt hk

/-- Unconditional periodic von Neumann stability of the fourth-order implicit modified-equation
scheme `SatisfiesIME4` when $\alpha_2 \ge 1 / 12$ and
$\alpha_4 \ge \mathrm{ime4Alpha4Bound}(\alpha_2)$. -/
theorem ime4_unconditionally_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c α₂ α₄ : ℝ} (hc : 0 < c) (hα₂ : 1 / 12 ≤ α₂) (hα₄ : ime4Alpha4Bound α₂ ≤ α₄)
    {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIME4 N c dt α₂ α₄) := by
  rw [← satisfiesMEPredictor_four N c dt α₂ α₄,
    isPeriodicWaveStable_mePredictor_iff N hdt (Or.inr rfl)]
  intro k hk
  obtain ⟨hden, hnum⟩ := ime4_num_abs_lt_denom N hc hα₂ hα₄ hdt hk
  have hden_pos : 0 < imeAmplificationDenom N c dt 4 α₂ α₄ k := by linarith
  refine ⟨hden_pos.ne', ?_⟩
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  exact hnum

end IME4Stability

/-! ### 4. Explicit CFL-One Stability of EME2 & EME4 -/

section ExplicitCFLStability

/-- Under the CFL-one bound $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$, every nonzero wave-number
$k \ne 0$ of the explicit second-order scheme EME2 ($\alpha_2 = 0$) has amplification cosine
strictly inside $(-1, 1)$. -/
theorem eme2_num_abs_lt_one_of_cfl {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (hcfl : c ^ 2 * dt ^ 2 * ∑ d : Fin nd, (1 / periodicGridSpacing N d ^ 2) < 1)
    {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    |imeAmplificationNum N c dt 2 0 0 k| < 1 := by
  rw [imeAmplificationNum_two]
  have hpos : 0 < waveSymbolNeg N c 2 k * dt ^ 2 :=
    mul_pos (waveSymbolNeg_two_pos N hc hk) (sq_pos_of_pos hdt)
  have hnyq : waveSymbolNeg N c 2 k * dt ^ 2 < 4 := by
    have hle := mul_le_mul_of_nonneg_right (waveSymbolNeg_two_le_four_mul_sum N c k)
      (sq_nonneg dt)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- CFL-one periodic von Neumann stability of the explicit second-order modified-equation scheme
EME2 (`SatisfiesIME2 N c dt 0`) when $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$. -/
theorem eme2_cfl_one_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (hcfl : c ^ 2 * dt ^ 2 * ∑ d : Fin nd, (1 / periodicGridSpacing N d ^ 2) < 1) :
    IsPeriodicWaveStable dt (SatisfiesIME2 N c dt 0) := by
  rw [← satisfiesMEPredictor_two N c dt 0 0,
    isPeriodicWaveStable_mePredictor_iff N hdt (Or.inl rfl)]
  intro k hk
  have hden : imeAmplificationDenom N c dt 2 0 0 k = 1 := by simp
  rw [hden, div_one]
  exact ⟨one_ne_zero, eme2_num_abs_lt_one_of_cfl N hc hdt hcfl hk⟩

/-- Under the CFL-one bound $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$, every nonzero wave-number
$k \ne 0$ of the explicit fourth-order scheme EME4 ($\alpha_2 = \alpha_4 = 0$) has amplification
cosine strictly inside $(-1, 1)$. -/
theorem eme4_num_abs_lt_one_of_cfl {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (hcfl : c ^ 2 * dt ^ 2 * ∑ d : Fin nd, (1 / periodicGridSpacing N d ^ 2) < 1)
    {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    |imeAmplificationNum N c dt 4 0 0 k| < 1 := by
  rw [imeAmplificationNum_four]
  set L₂ : ℝ := waveSymbolNeg N c 2 k
  set L₄ : ℝ := waveSymbolNeg N c 4 k
  set z : ℝ := dt ^ 2
  set w : ℝ := L₂ * z
  have hz : 0 < z := sq_pos_of_pos hdt
  have hw_pos : 0 < w := mul_pos (waveSymbolNeg_two_pos N hc hk) hz
  have hw_lt : w < 4 := by
    have hle := mul_le_mul_of_nonneg_right (waveSymbolNeg_two_le_four_mul_sum N c k) (sq_nonneg dt)
    linarith
  have hL_lo : w ≤ L₄ * z := mul_le_mul_of_nonneg_right (waveSymbolNeg_two_le_four N c k) hz.le
  have hL_hi : L₄ * z ≤ (4 / 3) * w := by
    have h43 := mul_le_mul_of_nonneg_right (waveSymbolNeg_four_le_four_thirds N c k) hz.le
    linarith
  have hrew : 1 - 1 / 2 * (1 - 2 * 0) * L₄ * z -
      1 / 2 * (0 - 2 * 0 - 1 / 12) * L₂ ^ 2 * dt ^ 4 =
      1 - (1 / 2) * (L₄ * z) + (1 / 24) * w ^ 2 := by simp only [w, z]; ring
  rw [hrew]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · have hfac : 0 < (4 - w) * (12 - w) := mul_pos (by linarith) (by linarith)
    nlinarith
  · have hfac : 0 < w * (12 - w) := mul_pos hw_pos (by linarith)
    nlinarith

/-- CFL-one periodic von Neumann stability of the explicit fourth-order modified-equation scheme
EME4 (`SatisfiesIME4 N c dt 0 0`) when $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$. -/
theorem eme4_cfl_one_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (hcfl : c ^ 2 * dt ^ 2 * ∑ d : Fin nd, (1 / periodicGridSpacing N d ^ 2) < 1) :
    IsPeriodicWaveStable dt (SatisfiesIME4 N c dt 0 0) := by
  rw [← satisfiesMEPredictor_four N c dt 0 0,
    isPeriodicWaveStable_mePredictor_iff N hdt (Or.inr rfl)]
  intro k hk
  have hden : imeAmplificationDenom N c dt 4 0 0 k = 1 := by simp
  rw [hden, div_one]
  exact ⟨one_ne_zero, eme4_num_abs_lt_one_of_cfl N hc hdt hcfl hk⟩

end ExplicitCFLStability

/-! ### 5. Concrete 2D and 3D Periodic Grid Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma neZero_grid2d : ∀ d : Fin 2, NeZero (![4, 4] d) :=
  fun d ↦ ⟨by fin_cases d <;> decide⟩

private lemma neZero_grid3d : ∀ d : Fin 3, NeZero (![4, 4, 4] d) :=
  fun d ↦ ⟨by fin_cases d <;> decide⟩

/-- Concrete 2D ($4 \times 4$ periodic grid, $c = 1$) unconditional stability witness for IME2 and
IME4 at the default implicit weights $(\alpha_2, \alpha_4) = (1 / 4, 1 / 12)$. -/
theorem ime_default_2d_stable_witness {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIME2 ![4, 4] 1 dt (1 / 4)) ∧
      IsPeriodicWaveStable dt (SatisfiesIME4 ![4, 4] 1 dt (1 / 4) (1 / 12)) := by
  let _ := neZero_grid2d
  refine ⟨ime2_unconditionally_stable ![4, 4] zero_lt_one le_rfl hdt,
    ime4_unconditionally_stable ![4, 4] zero_lt_one (by norm_num) ?_ hdt⟩
  rw [ime4Alpha4Bound_of_quarter_le le_rfl]
  norm_num

/-- Concrete 3D ($4 \times 4 \times 4$ periodic grid, $c = 1$) unconditional stability witness for
IME2 and IME4 at the default implicit weights $(\alpha_2, \alpha_4) = (1 / 4, 1 / 12)$. -/
theorem ime_default_3d_stable_witness {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIME2 ![4, 4, 4] 1 dt (1 / 4)) ∧
      IsPeriodicWaveStable dt (SatisfiesIME4 ![4, 4, 4] 1 dt (1 / 4) (1 / 12)) := by
  let _ := neZero_grid3d
  refine ⟨ime2_unconditionally_stable ![4, 4, 4] zero_lt_one le_rfl hdt,
    ime4_unconditionally_stable ![4, 4, 4] zero_lt_one (by norm_num) ?_ hdt⟩
  rw [ime4Alpha4Bound_of_quarter_le le_rfl]
  norm_num

/-- Concrete 2D ($4 \times 4$ periodic grid, $c = 1$) unconditional stability witness for IME2 and
IME4 at the trapezoidal implicit weights $(\alpha_2, \alpha_4) = (1 / 2, 5 / 24)$. -/
theorem ime_trapezoidal_2d_stable_witness {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIME2 ![4, 4] 1 dt (1 / 2)) ∧
      IsPeriodicWaveStable dt (SatisfiesIME4 ![4, 4] 1 dt (1 / 2) (5 / 24)) := by
  let _ := neZero_grid2d
  refine ⟨ime2_unconditionally_stable ![4, 4] zero_lt_one (by norm_num) hdt,
    ime4_unconditionally_stable ![4, 4] zero_lt_one (by norm_num) ?_ hdt⟩
  rw [ime4Alpha4Bound_of_quarter_le (by norm_num)]
  norm_num

/-- Concrete 3D ($4 \times 4 \times 4$ periodic grid, $c = 1$) unconditional stability witness for
IME2 and IME4 at the trapezoidal implicit weights $(\alpha_2, \alpha_4) = (1 / 2, 5 / 24)$. -/
theorem ime_trapezoidal_3d_stable_witness {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIME2 ![4, 4, 4] 1 dt (1 / 2)) ∧
      IsPeriodicWaveStable dt (SatisfiesIME4 ![4, 4, 4] 1 dt (1 / 2) (5 / 24)) := by
  let _ := neZero_grid3d
  refine ⟨ime2_unconditionally_stable ![4, 4, 4] zero_lt_one (by norm_num) hdt,
    ime4_unconditionally_stable ![4, 4, 4] zero_lt_one (by norm_num) ?_ hdt⟩
  rw [ime4Alpha4Bound_of_quarter_le (by norm_num)]
  norm_num

/-- Concrete 2D ($4 \times 4$ periodic grid, $c = 1$, $\Delta t = 1 / 2$) CFL-one stability
witness for both explicit schemes EME2 and EME4, together with unconditional instability of EME2
for arbitrary $\Delta t > 0$. -/
theorem eme_2d_cfl_stable_and_not_unconditional_witness :
    IsPeriodicWaveStable (1 / 2) (SatisfiesIME2 ![4, 4] 1 (1 / 2) 0) ∧
      IsPeriodicWaveStable (1 / 2) (SatisfiesIME4 ![4, 4] 1 (1 / 2) 0 0) ∧
      ¬ (∀ dt : ℝ, 0 < dt → IsPeriodicWaveStable dt (SatisfiesIME2 ![4, 4] 1 dt 0)) := by
  let _ := neZero_grid2d
  have hcfl : (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 *
      ∑ d : Fin 2, (1 / periodicGridSpacing ![4, 4] d ^ 2) < 1 := by
    rw [Fin.sum_univ_two, periodicGridSpacing_def, periodicGridSpacing_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have heq : (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 *
        (1 / (2 * Real.pi / 4) ^ 2 + 1 / (2 * Real.pi / 4) ^ 2) = 2 / Real.pi ^ 2 := by
      field_simp [hpi_pos.ne']
      ring
    rw [heq, div_lt_one (sq_pos_of_pos hpi_pos)]
    linarith
  exact ⟨eme2_cfl_one_stable ![4, 4] zero_lt_one (by norm_num) hcfl,
    eme4_cfl_one_stable ![4, 4] zero_lt_one (by norm_num) hcfl,
    not_ime2_unconditionally_stable_of_lt_quarter ![4, 4] ⟨0, by decide⟩ zero_lt_one (by norm_num)⟩

end ConcreteWitnesses

end Papers.arxiv_2404_14592
