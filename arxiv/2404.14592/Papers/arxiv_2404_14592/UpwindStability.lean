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

public import Papers.arxiv_2404_14592.IMEStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upwind Dissipation and Stability of Monolithic and Predictor-Corrector Wave Schemes

This module formalizes the monolithic upwind (`IME-UW`) and multi-stage predictor-corrector upwind
(`IME-UW-PC` and `EME-UW`) time-stepping schemes and their periodic von Neumann stability theory in
`arXiv:2404.14592v1`, proved under standard Lean axioms:

1. **Monolithic upwind schemes (`IME-UW`) and unconditional stability**: amplification symbols
   `imeuwAmplificationDenom`, `imeuwAmplificationCosine`, and `imeuwAmplificationProd`, exact
   Fourier mode reduction `satisfiesIMEUW_fourierMode_iff`, strict Schur polynomial decay
   `isSchurPolynomial_imeuw_of_ne_zero` on every nonzero wave-number for $\nu > 0$, and
   unconditional stability `ime_uw_unconditionally_stable`, `ime2_uw_unconditionally_stable`, and
   `ime4_uw_unconditionally_stable`.
2. **Multi-stage predictor-corrector operator compression and explicit single-stage upwind**:
   telescoping compression `upwindCorrectorStep_iterate` via powers of `upwindAmplificationOp`,
   Fourier symbol action `upwindAmplificationOp_fourierMode` and
   `upwindAmplificationOp_pow_fourierMode`, and explicit single-stage characterization
   `satisfiesIMEUWPC_explicit_one_iff`.
3. **Stability of predictor-corrector upwind schemes (`IME-UW-PC`)**: bidirectional Fourier mode
   reduction `satisfiesIMEUWPC_fourierMode_iff` across arbitrary grid predictors, Dahlquist root
   verification across all dissipation and stage-parity regimes ($\nu = 0$, $n_u = 0$, odd $n_u$,
   and even $n_u$ including complete Nyquist damping $\widehat{R}_p = 0$), headline stability
   `ime_uw_pc_stable`, end-to-end corollaries `ime2_uw_pc_stable`, `ime4_uw_pc_stable`,
   `eme2_uw_pc_stable`, and `eme4_uw_pc_stable`, and safety-factor step `recommendedUpwindCoeff`.
4. **Concrete 2D and 3D periodic grid witnesses**: non-vacuity instantiations on $4 \times 4$ and
   $4 \times 4 \times 4$ periodic grids for monolithic and predictor-corrector implicit and explicit
   upwind schemes.

## Main declarations

* `Papers.arxiv_2404_14592.imeuwAmplificationDenom`,
  `Papers.arxiv_2404_14592.imeuwAmplificationCosine`,
  `Papers.arxiv_2404_14592.imeuwAmplificationProd`,
  `Papers.arxiv_2404_14592.satisfiesIMEUW_fourierMode_iff`,
  `Papers.arxiv_2404_14592.isSchurPolynomial_imeuw_of_ne_zero`.
* `Papers.arxiv_2404_14592.ime_uw_unconditionally_stable`,
  `Papers.arxiv_2404_14592.ime2_uw_unconditionally_stable`,
  `Papers.arxiv_2404_14592.ime4_uw_unconditionally_stable`.
* `Papers.arxiv_2404_14592.upwindCorrectorStep_iterate`,
  `Papers.arxiv_2404_14592.upwindAmplificationOp_fourierMode`,
  `Papers.arxiv_2404_14592.upwindAmplificationOp_pow_fourierMode`,
  `Papers.arxiv_2404_14592.satisfiesIMEUWPC_explicit_one_iff`.
* `Papers.arxiv_2404_14592.ime_uw_pc_stable`,
  `Papers.arxiv_2404_14592.ime2_uw_pc_stable`,
  `Papers.arxiv_2404_14592.ime4_uw_pc_stable`,
  `Papers.arxiv_2404_14592.eme2_uw_pc_stable`,
  `Papers.arxiv_2404_14592.eme4_uw_pc_stable`,
  `Papers.arxiv_2404_14592.recommendedUpwindCoeff`,
  `Papers.arxiv_2404_14592.ime_uw_pc_stable_recommended`.

## Source correspondence

`modifiedEquationSchemes.tex` and `stabilityProofs.tex`
(`arXiv:2404.14592v1`):
* `\label{eq:EME-UW}`, `\label{eq:upwindStep}`: `ime2SpatialRHS_zero`, `ime4SpatialRHS_zero`,
  `satisfiesIMEUWPC_explicit_one_iff`.
* `\label{eq:IME-UW}`, `\label{sec:stabilityIME-UW}`:
  `imeuwAmplificationDenom`, `imeuwAmplificationCosine`, `imeuwAmplificationProd`,
  `satisfiesIMEUW_fourierMode_iff`, `isSchurPolynomial_imeuw_of_ne_zero`,
  `ime_uw_unconditionally_stable`, `ime2_uw_unconditionally_stable`,
  `ime4_uw_unconditionally_stable`.
* `\label{eq:IME-UW-PC-MUSTA}`, `modifiedEquationSchemes.tex:283-299`:
  `upwindCorrectorStep_eq_amplification`, `upwindCorrectorStep_iterate`,
  `upwindAmplificationOp_fourierMode`, `upwindAmplificationOp_pow_fourierMode`.
* `\label{th:IME-UW-PC-MUSTA}`, `\label{sec:stabilityIME-UW-PC}`:
  `satisfiesIMEUWPC_fourierMode_iff`, `ime_uw_pc_stable`, `ime2_uw_pc_stable`,
  `ime4_uw_pc_stable`, `eme2_uw_pc_stable`, `eme4_uw_pc_stable`.
* `\label{eq:nuprecommended}`: `recommendedUpwindCoeff`, `recommendedUpwindCoeff_bounds`,
  `ime_uw_pc_stable_recommended`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14592

private lemma real_smul_eq_coe_smul {ι : Type*} (r : ℝ) (f : ι → ℂ) :
    r • f = (r : ℂ) • f := by
  ext j; simp [Complex.real_smul]

/-! ### 1. Monolithic Upwind Schemes (`IME-UW`) and Unconditional Stability -/

section MonolithicIMEUW

/-- Denominator $1 + \widehat{\Lambda} + \frac{\nu \Delta t}{2} \widehat{Q}_p(k)$ of the monolithic
upwind quadratic characteristic equation on Fourier mode $k$. -/
noncomputable def imeuwAmplificationDenom {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (k : PeriodicGrid nd N) : ℝ :=
  imeAmplificationDenom N c dt p α₂ α₄ k + (ν * dt / 2) * upwindSymbol N c p k

/-- Definitional unfolding of `imeuwAmplificationDenom`. -/
theorem imeuwAmplificationDenom_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (k : PeriodicGrid nd N) :
    imeuwAmplificationDenom N c dt p α₂ α₄ ν k =
      imeAmplificationDenom N c dt p α₂ α₄ k + (ν * dt / 2) * upwindSymbol N c p k := by rfl

/-- At zero wave-number $k = 0$, `imeuwAmplificationDenom` equals $1$. -/
@[simp]
theorem imeuwAmplificationDenom_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) :
    imeuwAmplificationDenom N c dt p α₂ α₄ ν 0 = 1 := by
  simp [imeuwAmplificationDenom_def]

/-- Linear coefficient parameter $b$ of the monolithic upwind characteristic quadratic
$a^2 - 2 b a + c_{\mathrm{quad}} = 0$ on Fourier mode $k$. -/
noncomputable def imeuwAmplificationCosine {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (k : PeriodicGrid nd N) : ℝ :=
  imeAmplificationNum N c dt p α₂ α₄ k / imeuwAmplificationDenom N c dt p α₂ α₄ ν k

/-- Definitional unfolding of `imeuwAmplificationCosine`. -/
theorem imeuwAmplificationCosine_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (k : PeriodicGrid nd N) :
    imeuwAmplificationCosine N c dt p α₂ α₄ ν k =
      imeAmplificationNum N c dt p α₂ α₄ k / imeuwAmplificationDenom N c dt p α₂ α₄ ν k := by rfl

/-- At zero wave-number $k = 0$, `imeuwAmplificationCosine` equals $1$. -/
@[simp]
theorem imeuwAmplificationCosine_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) :
    imeuwAmplificationCosine N c dt p α₂ α₄ ν 0 = 1 := by
  simp [imeuwAmplificationCosine_def]

/-- Root-product parameter $c_{\mathrm{quad}}$ of the monolithic upwind characteristic quadratic
$a^2 - 2 b a + c_{\mathrm{quad}} = 0$ on Fourier mode $k$. -/
noncomputable def imeuwAmplificationProd {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (k : PeriodicGrid nd N) : ℝ :=
  (imeAmplificationDenom N c dt p α₂ α₄ k - (ν * dt / 2) * upwindSymbol N c p k) /
    imeuwAmplificationDenom N c dt p α₂ α₄ ν k

/-- Definitional unfolding of `imeuwAmplificationProd`. -/
theorem imeuwAmplificationProd_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (k : PeriodicGrid nd N) :
    imeuwAmplificationProd N c dt p α₂ α₄ ν k =
      (imeAmplificationDenom N c dt p α₂ α₄ k - (ν * dt / 2) * upwindSymbol N c p k) /
        imeuwAmplificationDenom N c dt p α₂ α₄ ν k := by rfl

/-- At zero wave-number $k = 0$, `imeuwAmplificationProd` equals $1$. -/
@[simp]
theorem imeuwAmplificationProd_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) :
    imeuwAmplificationProd N c dt p α₂ α₄ ν 0 = 1 := by
  simp [imeuwAmplificationProd_def]

/-- Exact Fourier mode recurrence reduction for `SatisfiesIMEUW` when $\Delta t \ne 0$ and
$p \in \{2, 4\}$. -/
theorem satisfiesIMEUW_fourierMode_iff {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hdt : dt ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 4) {α₂ α₄ ν : ℝ}
    (uHat : ℕ → ℂ) (k : PeriodicGrid nd N) :
    SatisfiesIMEUW N c dt p α₂ α₄ ν (fun n j ↦ uHat n * fourierMode N k j) ↔
      ∀ n : ℕ, (imeuwAmplificationDenom N c dt p α₂ α₄ ν k : ℂ) * uHat (n + 2) -
        2 * (imeAmplificationNum N c dt p α₂ α₄ k : ℂ) * uHat (n + 1) +
        ((imeAmplificationDenom N c dt p α₂ α₄ k -
          (ν * dt / 2) * upwindSymbol N c p k : ℝ) : ℂ) * uHat n = 0 := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hdt2 : ((dt ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hdt)
  rw [satisfiesIMEUW_iff]
  refine forall_congr' fun n ↦ ?_
  rw [timeSecondDiff_fourierMode, imeSpatialRHS_fourierMode N c hdt hp α₂ α₄
    (uHat (n + 2)) (uHat (n + 1)) (uHat n) k, timeCentralDiff_fourierMode, map_smul,
    periodicUpwindOp_fourierMode, real_smul_eq_coe_smul, smul_smul, smul_smul, ← sub_smul,
    fourierMode_module_smul_eq_iff, imeuwAmplificationDenom_def]
  push_cast
  constructor
  · intro h
    have hmul := congr_arg ((dt : ℂ) ^ 2 * ·) h
    field_simp [hdtC] at hmul
    linear_combination (1 / 2 : ℂ) * hmul
  · intro h
    field_simp [hdtC]
    linear_combination 2 * h

/-- Strict Schur decay of the monolithic upwind characteristic quadratic on every nonzero Fourier
mode $k \ne 0$ when $c > 0$, $\nu > 0$, $\Delta t > 0$, and the implicit modified-equation weights
lie in the unconditional stability region. -/
theorem isSchurPolynomial_imeuw_of_ne_zero {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c : ℝ} (hc : 0 < c) {p : ℕ} {α₂ α₄ : ℝ}
    (hp : (p = 2 ∧ 1 / 4 ≤ α₂) ∨ (p = 4 ∧ 1 / 12 ≤ α₂ ∧ ime4Alpha4Bound α₂ ≤ α₄))
    {ν dt : ℝ} (hν : 0 < ν) (hdt : 0 < dt) {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    1 < imeuwAmplificationDenom N c dt p α₂ α₄ ν k ∧
      LinearMultistep.IsSchurPolynomial (LinearMultistep.quadraticStabilityPoly
        (imeuwAmplificationCosine N c dt p α₂ α₄ ν k)
        (imeuwAmplificationProd N c dt p α₂ α₄ ν k)) := by
  obtain ⟨hD, hB⟩ := ime_num_abs_lt_denom N hc hp hdt hk
  have hQ : 0 < upwindSymbol N c p k := upwindSymbol_pos N hc p hk
  rw [imeuwAmplificationCosine_def, imeuwAmplificationProd_def, imeuwAmplificationDenom_def,
    LinearMultistep.isSchurPolynomial_quadraticStabilityPoly_iff]
  set D : ℝ := imeAmplificationDenom N c dt p α₂ α₄ k
  set B : ℝ := imeAmplificationNum N c dt p α₂ α₄ k
  set δ : ℝ := (ν * dt / 2) * upwindSymbol N c p k
  have hδ : 0 < δ := by positivity
  have hden1 : 1 < D + δ := by linarith
  have hden_pos : 0 < D + δ := by linarith
  refine ⟨hden1, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have havg : (1 + (D - δ) / (D + δ)) / 2 = D / (D + δ) := by
      field_simp [hden_pos.ne']; ring
    rw [havg, abs_div, abs_of_pos hden_pos]
    exact div_lt_div_of_pos_right hB hden_pos

/-- Unified unconditional periodic von Neumann stability of the monolithic upwind scheme
`SatisfiesIMEUW` for $p \in \{2, 4\}$ when $\nu > 0$, $\Delta t > 0$, and $(\alpha_2, \alpha_4)$
satisfies the corresponding implicit modified-equation stability condition. -/
theorem ime_uw_unconditionally_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c : ℝ} (hc : 0 < c) {p : ℕ} {α₂ α₄ : ℝ}
    (hp : (p = 2 ∧ 1 / 4 ≤ α₂) ∨ (p = 4 ∧ 1 / 12 ≤ α₂ ∧ ime4Alpha4Bound α₂ ≤ α₄))
    {ν dt : ℝ} (hν : 0 < ν) (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIMEUW N c dt p α₂ α₄ ν) := by
  have hp24 : p = 2 ∨ p = 4 := hp.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  rw [isPeriodicWaveStable_iff]
  refine ⟨fun k u₀ u₁ ↦ ?_, fun k hk uHat hu ↦ ?_, fun c₀ c₁ ↦ ?_⟩
  · set Den : ℝ := imeuwAmplificationDenom N c dt p α₂ α₄ ν k
    set b : ℝ := imeuwAmplificationCosine N c dt p α₂ α₄ ν k
    set cq : ℝ := imeuwAmplificationProd N c dt p α₂ α₄ ν k
    have hDen : Den ≠ 0 := by
      by_cases hk : k = 0
      · subst hk; simp [Den]
      · linarith [(isSchurPolynomial_imeuw_of_ne_zero N hc hp hν hdt hk).1]
    have hDenC : (Den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDen
    rcases exists_twoStep_solution (b : ℂ) (cq : ℂ) u₀ u₁ with ⟨uHat, hu0, hu1, hrec⟩
    refine ⟨uHat, hu0, hu1, (satisfiesIMEUW_fourierMode_iff N hdt.ne' hp24 uHat k).mpr fun n ↦ ?_⟩
    have hstep := congr_arg ((Den : ℂ) * ·) (hrec n)
    simp only [mul_zero, b, cq, imeuwAmplificationCosine_def, imeuwAmplificationProd_def] at hstep
    push_cast at hstep
    calc (Den : ℂ) * uHat (n + 2) - 2 * (imeAmplificationNum N c dt p α₂ α₄ k : ℂ) * uHat (n + 1) +
          ((imeAmplificationDenom N c dt p α₂ α₄ k -
            (ν * dt / 2) * upwindSymbol N c p k : ℝ) : ℂ) * uHat n
        = (Den : ℂ) * (uHat (n + 2) -
            2 * ((imeAmplificationNum N c dt p α₂ α₄ k : ℂ) / (Den : ℂ)) * uHat (n + 1) +
            (((imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) -
              (ν : ℂ) * (dt : ℂ) / 2 * (upwindSymbol N c p k : ℂ)) / (Den : ℂ)) * uHat n) := by
            push_cast; field_simp [hDenC]
      _ = 0 := hstep
  · obtain ⟨hDen1, hSchur⟩ := isSchurPolynomial_imeuw_of_ne_zero N hc hp hν hdt hk
    set Den : ℝ := imeuwAmplificationDenom N c dt p α₂ α₄ ν k
    set b : ℝ := imeuwAmplificationCosine N c dt p α₂ α₄ ν k
    set cq : ℝ := imeuwAmplificationProd N c dt p α₂ α₄ ν k
    have hDenC : (Den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    refine (LinearMultistep.bounded_twoStep_iff_satisfiesDahlquistRootCondition b cq).mpr
      hSchur.satisfiesDahlquistRootCondition uHat fun n ↦ ?_
    have hstep := (satisfiesIMEUW_fourierMode_iff N hdt.ne' hp24 uHat k).mp hu n
    have hdiv : ((Den : ℂ) * uHat (n + 2) -
        2 * (imeAmplificationNum N c dt p α₂ α₄ k : ℂ) * uHat (n + 1) +
        ((imeAmplificationDenom N c dt p α₂ α₄ k -
          (ν * dt / 2) * upwindSymbol N c p k : ℝ) : ℂ) * uHat n) / (Den : ℂ) = 0 := by
      rw [hstep, zero_div]
    simp only [b, cq, imeuwAmplificationCosine_def, imeuwAmplificationProd_def]
    push_cast at hdiv ⊢
    calc uHat (n + 2) -
          2 * ((imeAmplificationNum N c dt p α₂ α₄ k : ℂ) / (Den : ℂ)) * uHat (n + 1) +
          (((imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) -
            (ν : ℂ) * (dt : ℂ) / 2 * (upwindSymbol N c p k : ℂ)) / (Den : ℂ)) * uHat n
        = ((Den : ℂ) * uHat (n + 2) -
            2 * (imeAmplificationNum N c dt p α₂ α₄ k : ℂ) * uHat (n + 1) +
            ((imeAmplificationDenom N c dt p α₂ α₄ k : ℂ) -
              (ν : ℂ) * (dt : ℂ) / 2 * (upwindSymbol N c p k : ℂ)) * uHat n) / (Den : ℂ) := by
            field_simp [hDenC]
      _ = 0 := hdiv
  · rw [satisfiesIMEUW_iff]
    intro n
    have hcd : timeCentralDiff dt (fun m (_ : PeriodicGrid nd N) ↦ c₀ + c₁ * ((m : ℝ) * dt)) n =
        fun _ ↦ (2 * dt)⁻¹ • ((c₀ + c₁ * (((n + 2 : ℕ) : ℝ) * dt)) -
          (c₀ + c₁ * ((n : ℝ) * dt))) := by
      ext j; rw [timeCentralDiff_pi_apply]
    rw [timeSecondDiff_affine_const, imeSpatialRHS_const, hcd, periodicUpwindOp_const, smul_zero,
      sub_zero]

/-- Unconditional periodic von Neumann stability of the second-order monolithic upwind scheme
`SatisfiesIMEUW N c dt 2 α₂ α₄ ν` when $c > 0$, $\alpha_2 \ge 1 / 4$, $\nu > 0$, and
$\Delta t > 0$. -/
theorem ime2_uw_unconditionally_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c α₂ α₄ ν dt : ℝ} (hc : 0 < c) (hα₂ : 1 / 4 ≤ α₂) (hν : 0 < ν) (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIMEUW N c dt 2 α₂ α₄ ν) :=
  ime_uw_unconditionally_stable N hc (Or.inl ⟨rfl, hα₂⟩) hν hdt

/-- Unconditional periodic von Neumann stability of the fourth-order monolithic upwind scheme
`SatisfiesIMEUW N c dt 4 α₂ α₄ ν` when $c > 0$, $\alpha_2 \ge 1 / 12$,
$\alpha_4 \ge \mathrm{ime4Alpha4Bound}(\alpha_2)$, $\nu > 0$, and $\Delta t > 0$. -/
theorem ime4_uw_unconditionally_stable {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c α₂ α₄ ν dt : ℝ} (hc : 0 < c) (hα₂ : 1 / 12 ≤ α₂) (hα₄ : ime4Alpha4Bound α₂ ≤ α₄)
    (hν : 0 < ν) (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIMEUW N c dt 4 α₂ α₄ ν) :=
  ime_uw_unconditionally_stable N hc (Or.inr ⟨rfl, hα₂, hα₄⟩) hν hdt

end MonolithicIMEUW

/-! ### 2. Predictor-Corrector Operator Compression & Explicit Upwind (`EME-UW`) -/

section PredictorCorrectorCompression

/-- Single-step operator identity expressing `upwindCorrectorStep` via `upwindAmplificationOp`
when $\Delta t \ne 0$. -/
theorem upwindCorrectorStep_eq_amplification {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) {dt : ℝ}
    (hdt : dt ≠ 0) (p : ℕ) (ν : ℝ) (uPrev uStage : PeriodicGrid nd N → ℂ) :
    upwindCorrectorStep N c dt p ν uPrev uStage =
      uPrev + upwindAmplificationOp N c dt p ν (uStage - uPrev) := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  rw [upwindCorrectorStep_def, real_smul_eq_coe_smul (2 * dt)⁻¹, map_smul,
    real_smul_eq_coe_smul (ν * dt ^ 2), smul_smul, upwindAmplificationOp_apply]
  have hcoeff : ((ν * dt ^ 2 : ℝ) : ℂ) * (((2 * dt)⁻¹ : ℝ) : ℂ) = ((ν * dt / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hdtC]
  rw [hcoeff]
  abel

/-- Multi-stage predictor-corrector compression: for $\Delta t \ne 0$ and any stage count
$n_u \in \mathbb{N}$, iterating `upwindCorrectorStep` $n_u$ times compresses to
$\mathbf{R}_p^{n_u} U^{(0)} + (I - \mathbf{R}_p^{n_u}) U^{n - 1}$. -/
theorem upwindCorrectorStep_iterate {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (p : ℕ) (ν : ℝ) (n_u : ℕ) (uPrev uPred : PeriodicGrid nd N → ℂ) :
    (upwindCorrectorStep N c dt p ν uPrev)^[n_u] uPred =
      (upwindAmplificationOp N c dt p ν ^ n_u) uPred +
        (LinearMap.id (R := ℂ) (M := PeriodicGrid nd N → ℂ) -
          upwindAmplificationOp N c dt p ν ^ n_u) uPrev := by
  set R := upwindAmplificationOp N c dt p ν
  have hsub : ∀ m : ℕ, (upwindCorrectorStep N c dt p ν uPrev)^[m] uPred =
      uPrev + (R ^ m) (uPred - uPrev) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, upwindCorrectorStep_eq_amplification N c hdt,
        add_sub_cancel_left, pow_succ', mul_apply_eq_comp]
  rw [hsub n_u, map_sub, LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- Exact Fourier symbol action of `upwindAmplificationOp`:
$\mathbf{R}_p e^{i k \cdot x_j} = (1 - \frac{\nu \Delta t}{2} \widehat{Q}_p(k))
e^{i k \cdot x_j}$. -/
theorem upwindAmplificationOp_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) (p : ℕ) (ν : ℝ) (k : PeriodicGrid nd N) :
    upwindAmplificationOp N c dt p ν (fourierMode N k) =
      ((1 - (ν * dt / 2) * upwindSymbol N c p k : ℝ) : ℂ) • fourierMode N k := by
  rw [upwindAmplificationOp_apply, periodicUpwindOp_fourierMode, smul_smul]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Exact Fourier symbol action of the $n_u$-th power `(upwindAmplificationOp N c dt p ν) ^ n_u` on
`fourierMode N k`. -/
theorem upwindAmplificationOp_pow_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) (p : ℕ) (ν : ℝ) (n_u : ℕ) (k : PeriodicGrid nd N) :
    (upwindAmplificationOp N c dt p ν ^ n_u) (fourierMode N k) =
      (((1 - (ν * dt / 2) * upwindSymbol N c p k) ^ n_u : ℝ) : ℂ) • fourierMode N k := by
  induction n_u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, upwindAmplificationOp_fourierMode, smul_smul]
    congr 1
    push_cast
    ring

/-- Explicit second-order evaluation of `ime2SpatialRHS` at $\alpha_2 = 0$. -/
@[simp]
theorem ime2SpatialRHS_zero {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) :
    ime2SpatialRHS N c 0 uNext uCurr uPrev = periodicWaveOp N c 2 uCurr := by
  rw [ime2SpatialRHS_def, threeLevelAvg_def]
  simp

/-- Explicit fourth-order evaluation of `ime4SpatialRHS` at $\alpha_2 = \alpha_4 = 0$. -/
@[simp]
theorem ime4SpatialRHS_zero {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) :
    ime4SpatialRHS N c dt 0 0 uNext uCurr uPrev =
      periodicWaveOp N c 4 uCurr + (dt ^ 2 / 12) • ((periodicWaveOp N c 2 ^ 2) uCurr) := by
  rw [ime4SpatialRHS_def, threeLevelAvg_def, threeLevelAvg_def]
  simp only [zero_smul, zero_add, add_zero]
  have h1 : (1 - 2 * (0 : ℝ)) = 1 := by norm_num
  have h2 : ((0 : ℝ) - 2 * 0 - 1 / 12) = -(1 / 12 : ℝ) := by norm_num
  rw [h1, one_smul, h2, real_smul_eq_coe_smul (-(1 / 12 : ℝ)), map_smul,
    real_smul_eq_coe_smul (dt ^ 2), real_smul_eq_coe_smul (dt ^ 2 / 12), smul_smul]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- At explicit weights $\alpha_2 = \alpha_4 = 0$, `imeSpatialRHS` depends only on `uCurr`. -/
theorem imeSpatialRHS_explicit_eq {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) :
    imeSpatialRHS N c dt p 0 0 uNext uCurr uPrev = imeSpatialRHS N c dt p 0 0 0 uCurr 0 := by
  rw [imeSpatialRHS_def, imeSpatialRHS_def]
  split_ifs <;> simp

/-- Explicit single-stage upwind predictor-corrector characterization (`EME-UW`): for
$\Delta t \ne 0$, `SatisfiesIMEUWPC N c dt p 0 0 ν 1` reduces to the explicit predictor
$U^{(0)} = 2 U^{n + 1} - U^n + \Delta t^2 \mathbf{L}_p U^{n + 1}$ followed by one explicit upwind
correction step. -/
theorem satisfiesIMEUWPC_explicit_one_iff {nd : ℕ} (N : Fin nd → ℕ) {c dt : ℝ} (hdt : dt ≠ 0)
    (p : ℕ) (ν : ℝ) (U : ℕ → PeriodicGrid nd N → ℂ) :
    SatisfiesIMEUWPC N c dt p 0 0 ν 1 U ↔
      ∀ n : ℕ, U (n + 2) = upwindCorrectorStep N c dt p ν (U n)
        ((2 : ℝ) • U (n + 1) - U n + (dt ^ 2) • imeSpatialRHS N c dt p 0 0 0 (U (n + 1)) 0) := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  rw [satisfiesIMEUWPC_iff]
  refine forall_congr' fun n ↦ ?_
  have hpred_eq : ∀ uPred : PeriodicGrid nd N → ℂ,
      ((dt ^ 2)⁻¹ • (uPred - (2 : ℝ) • U (n + 1) + U n) =
        imeSpatialRHS N c dt p 0 0 uPred (U (n + 1)) (U n)) ↔
      uPred = (2 : ℝ) • U (n + 1) - U n +
        (dt ^ 2) • imeSpatialRHS N c dt p 0 0 0 (U (n + 1)) 0 := by
    intro uPred
    rw [imeSpatialRHS_explicit_eq N c dt p uPred (U (n + 1)) (U n),
      inv_smul_eq_iff₀ hdt2]
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  simp only [Function.iterate_one, hpred_eq, exists_eq_left]

end PredictorCorrectorCompression

/-! ### 3. Stability of Predictor-Corrector Upwind Schemes (`IME-UW-PC`) -/

section PredictorCorrectorStability

private def IsGridSymmetric {G : Type*} [Fintype G] (T : (G → ℂ) →ₗ[ℂ] (G → ℂ)) : Prop :=
  ∀ f g : G → ℂ, ∑ j : G, T f j * g j = ∑ j : G, f j * T g j

private lemma isGridSymmetric_id {G : Type*} [Fintype G] :
    IsGridSymmetric (LinearMap.id : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :=
  fun _ _ ↦ rfl

private lemma IsGridSymmetric.sub {G : Type*} [Fintype G]
    {S T : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (hS : IsGridSymmetric S) (hT : IsGridSymmetric T) :
    IsGridSymmetric (S - T) := by
  intro f g
  simp only [LinearMap.sub_apply, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    hS f g, hT f g]

private lemma IsGridSymmetric.neg {G : Type*} [Fintype G]
    {T : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (hT : IsGridSymmetric T) :
    IsGridSymmetric (-T) := by
  intro f g
  simp only [LinearMap.neg_apply, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, hT f g]

private lemma IsGridSymmetric.smul {G : Type*} [Fintype G] (z : ℂ)
    {T : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (hT : IsGridSymmetric T) :
    IsGridSymmetric (z • T) := by
  intro f g
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [hT f g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isGridSymmetric_sum {ι G : Type*} [Fintype G] (s : Finset ι)
    (T : ι → (G → ℂ) →ₗ[ℂ] (G → ℂ)) (hT : ∀ i ∈ s, IsGridSymmetric (T i)) :
    IsGridSymmetric (∑ i ∈ s, T i) := by
  intro f g
  have hlhs : ∀ j : G, (∑ i ∈ s, T i) f j = ∑ i ∈ s, T i f j := fun j ↦ by
    rw [LinearMap.sum_apply, Finset.sum_apply]
  have hrhs : ∀ j : G, (∑ i ∈ s, T i) g j = ∑ i ∈ s, T i g j := fun j ↦ by
    rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [hlhs, hrhs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun i hi ↦ hT i hi f g).trans Finset.sum_comm

private lemma IsGridSymmetric.pow {G : Type*} [Fintype G]
    {T : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (hT : IsGridSymmetric T) (m : ℕ) :
    IsGridSymmetric (T ^ m) := by
  induction m with
  | zero => exact isGridSymmetric_id
  | succ m ih =>
    intro f g
    rw [pow_succ', mul_apply_eq_comp, hT, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']

private lemma sum_evenCenteredDiff_one_mul {G : Type*} [Fintype G] [AddCommGroup G]
    (e : G) (f g : G → ℂ) :
    ∑ j : G, NumericalAnalysis.evenCenteredDiff 1 e f j * g j =
      ∑ j : G, f j * NumericalAnalysis.evenCenteredDiff 1 e g j := by
  have hplus : ∑ j : G, f (j + e) * g j = ∑ j : G, f j * g (j - e) := by
    simpa [add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight e) (fun j ↦ f j * g (j - e)))
  have hminus : ∑ j : G, f (j - e) * g j = ∑ j : G, f j * g (j + e) := by
    simpa [sub_add_cancel] using
      (Equiv.sum_comp (Equiv.subRight e) (fun j ↦ f j * g (j + e)))
  simp only [NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat, sub_mul,
    add_mul, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hplus, hminus]
  have hmid : ∑ x : G, 2 * f x * g x = ∑ x : G, f x * (2 * g x) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmid]
  abel

private lemma isGridSymmetric_fwd_mul_bwd {G : Type*} [Fintype G] [AddCommGroup G]
    (h : ℝ) (e : G) : IsGridSymmetric (fwdSpaceDiff h e * bwdSpaceDiff h e) := by
  intro f g
  simp only [fwdSpaceDiff_mul_bwdSpaceDiff_apply, mul_assoc, ← Finset.mul_sum]
  rw [sum_evenCenteredDiff_one_mul e f g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isGridSymmetric_undivFwd_mul_undivBwd {G : Type*} [Fintype G] [AddCommGroup G]
    (e : G) : IsGridSymmetric (undivFwdDiff e * undivBwdDiff e) := by
  intro f g
  simp only [undivFwdDiff_mul_undivBwdDiff_apply]
  exact sum_evenCenteredDiff_one_mul e f g

private lemma isGridSymmetric_periodicWaveOp {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) : IsGridSymmetric (periodicWaveOp N c p) := by
  rw [periodicWaveOp_def, compactWaveOp_def]
  refine isGridSymmetric_sum _ _ fun m _ ↦ IsGridSymmetric.smul _
    (isGridSymmetric_sum _ _ fun d _ ↦ IsGridSymmetric.smul _ ?_)
  exact (isGridSymmetric_fwd_mul_bwd _ _).pow (m + 1)

private lemma isGridSymmetric_periodicUpwindOp {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) : IsGridSymmetric (periodicUpwindOp N c p) := by
  rw [periodicUpwindOp_def, upwindDissOp_def]
  refine isGridSymmetric_sum _ _ fun d _ ↦ IsGridSymmetric.smul _ ?_
  exact (isGridSymmetric_undivFwd_mul_undivBwd _).neg.pow (p / 2 + 1)

private lemma isGridSymmetric_upwindAmplificationOp {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) (p : ℕ) (ν : ℝ) :
    IsGridSymmetric (upwindAmplificationOp N c dt p ν) := by
  rw [upwindAmplificationOp_def]
  exact isGridSymmetric_id.sub ((isGridSymmetric_periodicUpwindOp N c p).smul _)

private lemma modeFactor_neg {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) (d : Fin nd) :
    modeFactor N (-k) d = modeFactor N k d := by
  have hflip : ∀ x : PeriodicGrid nd N, fourierMode N (-k) x = fourierMode N k (-x) := by
    intro x
    rw [fourierMode_apply, fourierMode_apply]
    exact Finset.prod_congr rfl fun d' _ ↦ congr_arg ZMod.stdAddChar (by simp [mul_neg, neg_mul])
  have hev1 := evenCenteredDiff_fourierMode N 1 d (-k) 0
  have hev2 := evenCenteredDiff_fourierMode N 1 d k 0
  rw [pow_one, fourierMode_zero_right, mul_one] at hev1 hev2
  have hlhs : NumericalAnalysis.evenCenteredDiff 1 (periodicUnitVec N d) (fourierMode N (-k)) 0 =
      NumericalAnalysis.evenCenteredDiff 1 (periodicUnitVec N d) (fourierMode N k) 0 := by
    simp only [NumericalAnalysis.evenCenteredDiff_one, zero_add, zero_sub, hflip, neg_neg,
      neg_zero, fourierMode_zero_right, nsmul_eq_mul]
    ring
  have hneg : ((-modeFactor N (-k) d : ℝ) : ℂ) = ((-modeFactor N k d : ℝ) : ℂ) :=
    hev1.symm.trans (hlhs.trans hev2)
  linarith [Complex.ofReal_injective hneg]

private lemma waveSymbolNeg_neg {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    waveSymbolNeg N c p (-k) = waveSymbolNeg N c p k := by
  simp only [waveSymbolNeg_def, modeFactor_neg]

private lemma upwindSymbol_neg {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    upwindSymbol N c p (-k) = upwindSymbol N c p k := by
  simp only [upwindSymbol_def, modeFactor_neg]

private noncomputable def fourierCoeff {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) : (PeriodicGrid nd N → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∏ d : Fin nd, (N d : ℂ))⁻¹ * ∑ j : PeriodicGrid nd N, f j * fourierMode N (-k) j
  map_add' f g := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' z f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

private lemma fourierCoeff_apply {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) (f : PeriodicGrid nd N → ℂ) :
    fourierCoeff N k f =
      (∏ d : Fin nd, (N d : ℂ))⁻¹ * ∑ j : PeriodicGrid nd N, f j * fourierMode N (-k) j := rfl

private lemma fourierCoeff_fourierMode_self {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) :
    fourierCoeff N k (fourierMode N k) = 1 := by
  rw [fourierCoeff_apply]
  have hmul : ∀ j : PeriodicGrid nd N,
      fourierMode N k j * fourierMode N (-k) j = fourierMode N 0 j := fun j ↦ by
    rw [← fourierMode_add_left, add_neg_cancel]
  simp_rw [hmul, sum_fourierMode N 0, ite_true]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun d _ ↦
    Nat.cast_ne_zero.mpr (NeZero.ne (N d)))

private lemma fourierCoeff_smul_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) (z : ℂ) :
    fourierCoeff N k (fun j ↦ z * fourierMode N k j) = z := by
  change fourierCoeff N k (z • fourierMode N k) = z
  rw [map_smul, fourierCoeff_fourierMode_self, smul_eq_mul, mul_one]

private lemma fourierCoeff_symm_eigen {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {T : (PeriodicGrid nd N → ℂ) →ₗ[ℂ] (PeriodicGrid nd N → ℂ)} (hT : IsGridSymmetric T)
    (k : PeriodicGrid nd N) (μ : ℂ) (heig : T (fourierMode N (-k)) = μ • fourierMode N (-k))
    (f : PeriodicGrid nd N → ℂ) :
    fourierCoeff N k (T f) = μ * fourierCoeff N k f := by
  rw [fourierCoeff_apply, fourierCoeff_apply, hT f (fourierMode N (-k)), heig]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j : PeriodicGrid nd N, f j * (μ * fourierMode N (-k) j)) =
      μ * ∑ j : PeriodicGrid nd N, f j * fourierMode N (-k) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

private lemma fourierCoeff_threeLevelAvg {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (α β γ : ℝ) (uPred : PeriodicGrid nd N → ℂ) (z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    fourierCoeff N k (threeLevelAvg α β γ uPred
        (fun j ↦ z₂ * fourierMode N k j) (fun j ↦ z₃ * fourierMode N k j)) =
      (α : ℂ) * fourierCoeff N k uPred + (β : ℂ) * z₂ + (γ : ℂ) * z₃ := by
  have havg : threeLevelAvg α β γ uPred
        (fun j ↦ z₂ * fourierMode N k j) (fun j ↦ z₃ * fourierMode N k j) =
      (α : ℂ) • uPred + (fun j ↦ ((β : ℂ) * z₂ + (γ : ℂ) * z₃) * fourierMode N k j) := by
    ext j
    simp only [threeLevelAvg_def, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [havg, map_add, map_smul, fourierCoeff_smul_fourierMode, smul_eq_mul, add_assoc]

private lemma fourierCoeff_imeSpatialRHS {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) {dt : ℝ} (hdt : dt ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 4) (α₂ α₄ : ℝ)
    (uPred : PeriodicGrid nd N → ℂ) (z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    fourierCoeff N k (imeSpatialRHS N c dt p α₂ α₄ uPred
        (fun j ↦ z₂ * fourierMode N k j) (fun j ↦ z₃ * fourierMode N k j)) =
      ((dt ^ 2 : ℝ) : ℂ)⁻¹ *
        (((1 - imeAmplificationDenom N c dt p α₂ α₄ k : ℝ) : ℂ) * fourierCoeff N k uPred +
          ((2 * imeAmplificationNum N c dt p α₂ α₄ k - 2 : ℝ) : ℂ) * z₂ +
          ((1 - imeAmplificationDenom N c dt p α₂ α₄ k : ℝ) : ℂ) * z₃) := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hW : ∀ (q : ℕ) (f : PeriodicGrid nd N → ℂ), fourierCoeff N k (periodicWaveOp N c q f) =
      -(waveSymbolNeg N c q k : ℂ) * fourierCoeff N k f := fun q f ↦ by
    refine fourierCoeff_symm_eigen N (isGridSymmetric_periodicWaveOp N c q) k _ ?_ f
    rw [periodicWaveOp_fourierMode, waveSymbolNeg_neg]
  have hW2_sq : ∀ f : PeriodicGrid nd N → ℂ,
      fourierCoeff N k ((periodicWaveOp N c 2 ^ 2) f) =
        ((waveSymbolNeg N c 2 k ^ 2 : ℝ) : ℂ) * fourierCoeff N k f := fun f ↦ by
    refine fourierCoeff_symm_eigen N ((isGridSymmetric_periodicWaveOp N c 2).pow 2) k _ ?_ f
    rw [periodicWaveOp_sq_fourierMode, waveSymbolNeg_neg]
  rcases hp with rfl | rfl
  · rw [imeSpatialRHS_two, ime2SpatialRHS_def, hW 2, fourierCoeff_threeLevelAvg,
      imeAmplificationDenom_two, imeAmplificationNum_two]
    push_cast
    field_simp [hdtC]
    ring
  · rw [imeSpatialRHS_four, ime4SpatialRHS_def, real_smul_eq_coe_smul (dt ^ 2), map_sub,
      map_smul, smul_eq_mul, hW 4, hW2_sq, fourierCoeff_threeLevelAvg, fourierCoeff_threeLevelAvg,
      imeAmplificationDenom_four, imeAmplificationNum_four]
    push_cast
    field_simp [hdtC]
    ring

/-- Bidirectional Fourier mode reduction for `SatisfiesIMEUWPC`: when $\Delta t \ne 0$,
$p \in \{2, 4\}$, and `imeAmplificationDenom N c dt p α₂ α₄ k ≠ 0`, a Fourier mode trajectory
$\hat{u}_n e^{i k \cdot x_j}$ satisfies `SatisfiesIMEUWPC` if and only if $\hat{u}$ satisfies the
two-step recurrence with parameters $\widehat{R}_p^{n_u} b_0$ and $-1 + 2 \widehat{R}_p^{n_u}$. -/
theorem satisfiesIMEUWPC_fourierMode_iff {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hdt : dt ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 4) {α₂ α₄ ν : ℝ} {n_u : ℕ}
    {k : PeriodicGrid nd N} (hD : imeAmplificationDenom N c dt p α₂ α₄ k ≠ 0)
    (uHat : ℕ → ℂ) :
    SatisfiesIMEUWPC N c dt p α₂ α₄ ν n_u (fun n j ↦ uHat n * fourierMode N k j) ↔
      ∀ n : ℕ, uHat (n + 2) -
        2 * (((1 - (ν * dt / 2) * upwindSymbol N c p k) ^ n_u *
          (imeAmplificationNum N c dt p α₂ α₄ k /
            imeAmplificationDenom N c dt p α₂ α₄ k) : ℝ) : ℂ) * uHat (n + 1) +
        ((-1 + 2 * (1 - (ν * dt / 2) * upwindSymbol N c p k) ^ n_u : ℝ) : ℂ) * uHat n = 0 := by
  set D : ℝ := imeAmplificationDenom N c dt p α₂ α₄ k
  set B : ℝ := imeAmplificationNum N c dt p α₂ α₄ k
  set rHat : ℝ := 1 - (ν * dt / 2) * upwindSymbol N c p k
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  rw [satisfiesIMEUWPC_iff]
  refine forall_congr' fun n ↦ ?_
  constructor
  · rintro ⟨uPred, hpred_eq, hcorr_eq⟩
    set zPred : ℂ := fourierCoeff N k uPred
    have hcoeff_pred := congr_arg (fourierCoeff N k) hpred_eq
    have hlhs : fourierCoeff N k ((dt ^ 2)⁻¹ •
        (uPred - (2 : ℝ) • (fun j ↦ uHat (n + 1) * fourierMode N k j) +
          (fun j ↦ uHat n * fourierMode N k j))) =
        ((dt ^ 2 : ℝ) : ℂ)⁻¹ * (zPred - 2 * uHat (n + 1) + uHat n) := by
      rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul, map_smul, map_add, map_sub, map_smul,
        fourierCoeff_smul_fourierMode, fourierCoeff_smul_fourierMode]
      simp only [smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, zPred]
    rw [hlhs, fourierCoeff_imeSpatialRHS N c hdt hp α₂ α₄ uPred (uHat (n + 1)) (uHat n) k]
      at hcoeff_pred
    have hzPred_lin : (D : ℂ) * zPred = 2 * (B : ℂ) * uHat (n + 1) - (D : ℂ) * uHat n := by
      have hmul := congr_arg ((dt : ℂ) ^ 2 * ·) hcoeff_pred
      simp only [D, B] at hmul ⊢
      push_cast at hmul
      field_simp [hdtC] at hmul
      linear_combination hmul
    have hzPred : zPred = 2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) - uHat n := by
      apply mul_left_cancel₀ hDC
      calc (D : ℂ) * zPred = 2 * (B : ℂ) * uHat (n + 1) - (D : ℂ) * uHat n := hzPred_lin
        _ = (D : ℂ) * (2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) - uHat n) := by field_simp [hDC]
    rw [upwindCorrectorStep_iterate N c hdt p ν n_u _ uPred] at hcorr_eq
    have hcoeff_corr := congr_arg (fourierCoeff N k) hcorr_eq
    have hRpow : fourierCoeff N k ((upwindAmplificationOp N c dt p ν ^ n_u) uPred) =
        ((rHat ^ n_u : ℝ) : ℂ) * zPred := by
      refine fourierCoeff_symm_eigen N
        ((isGridSymmetric_upwindAmplificationOp N c dt p ν).pow n_u) k _ ?_ uPred
      rw [upwindAmplificationOp_pow_fourierMode, upwindSymbol_neg]
    rw [fourierCoeff_smul_fourierMode, map_add, hRpow, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, fourierCoeff_smul_fourierMode,
      show (fun j ↦ uHat n * fourierMode N k j) = uHat n • fourierMode N k from rfl,
      map_smul, upwindAmplificationOp_pow_fourierMode, smul_smul,
      show ∀ (w : ℂ), w • fourierMode N k = fun j ↦ w * fourierMode N k j from fun _ ↦ rfl,
      fourierCoeff_smul_fourierMode, hzPred] at hcoeff_corr
    simp only [rHat, B, D] at hcoeff_corr ⊢
    push_cast at hcoeff_corr ⊢
    linear_combination hcoeff_corr
  · intro hrec
    let zPred : ℂ := 2 * ((B : ℂ) / (D : ℂ)) * uHat (n + 1) - uHat n
    refine ⟨fun j ↦ zPred * fourierMode N k j, ?_, ?_⟩
    · rw [imePredictorStep_fourierMode_iff N c hdt hp α₂ α₄ zPred (uHat (n + 1)) (uHat n) k]
      change (D : ℂ) * zPred - 2 * (B : ℂ) * uHat (n + 1) + (D : ℂ) * uHat n = 0
      simp only [zPred]
      field_simp [hDC]
      ring
    · rw [upwindCorrectorStep_iterate N c hdt p ν n_u,
        show (fun j ↦ zPred * fourierMode N k j) = zPred • fourierMode N k from rfl,
        show (fun j ↦ uHat n * fourierMode N k j) = uHat n • fourierMode N k from rfl,
        map_smul, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
        upwindAmplificationOp_pow_fourierMode, smul_smul, smul_smul, ← sub_smul, ← add_smul]
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have hcoef : uHat (n + 2) =
          zPred * ((rHat ^ n_u : ℝ) : ℂ) +
            (uHat n - uHat n * ((rHat ^ n_u : ℝ) : ℂ)) := by
        simp only [zPred]
        push_cast at hrec ⊢
        linear_combination hrec
      rw [hcoef]

/-- Dahlquist root-condition verification for the predictor-corrector characteristic quadratic
across all stage-count parities and edge regimes ($\nu = 0$, $n_u = 0$, odd $n_u$, and even $n_u$
including complete Nyquist damping $\widehat{R}_p = 0$). -/
theorem satisfiesDahlquist_imeuwpc_mode {b₀ rHat : ℝ} (hb₀ : |b₀| < 1) {n_u : ℕ}
    (hr : rHat = 1 ∨ 1 - rHat < upwindStageFactor n_u ∧ 0 < 1 - rHat) :
    LinearMultistep.SatisfiesDahlquistRootCondition
      (LinearMultistep.quadraticStabilityPoly (rHat ^ n_u * b₀) (-1 + 2 * rHat ^ n_u)) := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_quadraticStabilityPoly_iff]
  rcases eq_or_ne n_u 0 with rfl | hn_u
  · exact Or.inr (Or.inl ⟨by norm_num, by simpa using hb₀⟩)
  · rcases hr with rfl | ⟨hup, hpos⟩
    · exact Or.inr (Or.inl ⟨by norm_num, by simpa using hb₀⟩)
    · rcases Nat.even_or_odd n_u with heven | hodd
      · rw [upwindStageFactor_of_even heven] at hup
        have hr_abs : |rHat| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        rcases eq_or_ne rHat 0 with rfl | hr0
        · rw [zero_pow hn_u, zero_mul, mul_zero, add_zero]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · obtain ⟨m, hm⟩ := heven
          have hr_pow_eq : rHat ^ n_u = |rHat| ^ n_u := by
            rw [hm, ← two_mul, pow_mul, pow_mul, sq_abs]
          have hr_pow_pos : 0 < rHat ^ n_u := by
            rw [hr_pow_eq]; exact pow_pos (abs_pos.mpr hr0) n_u
          have hr_pow_lt1 : rHat ^ n_u < 1 := by
            rw [hr_pow_eq]; exact pow_lt_one₀ (abs_nonneg rHat) hr_abs hn_u
          refine Or.inl ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
          rw [abs_mul, abs_of_pos hr_pow_pos]
          have hmul : rHat ^ n_u * |b₀| ≤ rHat ^ n_u * 1 :=
            mul_le_mul_of_nonneg_left hb₀.le hr_pow_pos.le
          linarith
      · rw [upwindStageFactor_of_odd hodd] at hup
        have hr_pos : 0 < rHat := by linarith
        have hr_lt1 : rHat < 1 := by linarith
        have hr_pow_pos : 0 < rHat ^ n_u := pow_pos hr_pos n_u
        have hr_pow_lt1 : rHat ^ n_u < 1 := pow_lt_one₀ hr_pos.le hr_lt1 hn_u
        refine Or.inl ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
        rw [abs_mul, abs_of_pos hr_pow_pos]
        have hmul : rHat ^ n_u * |b₀| ≤ rHat ^ n_u * 1 :=
          mul_le_mul_of_nonneg_left hb₀.le hr_pow_pos.le
        linarith

/-- Periodic von Neumann stability of the multi-stage upwind predictor-corrector scheme
`SatisfiesIMEUWPC` for $p \in \{2, 4\}$ whenever the non-dissipative modified-equation predictor is
stable and $0 \le \nu < \sigma_{n_u} / (2^{p + 1} \sum_d \lambda_{x_d})$. -/
theorem ime_uw_pc_stable {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt) {p : ℕ} (hp : p = 2 ∨ p = 4)
    {α₂ α₄ ν : ℝ} {n_u : ℕ}
    (hpred : IsPeriodicWaveStable dt (SatisfiesMEPredictor N c dt p α₂ α₄))
    (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < upwindStageFactor n_u / (2 ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d)) :
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC N c dt p α₂ α₄ ν n_u) := by
  have hmode := (isPeriodicWaveStable_mePredictor_iff N hdt hp).mp hpred
  have hp_even : Even p := by rcases hp with rfl | rfl <;> decide
  have hcfl_sum_pos : 0 < ∑ d : Fin nd, cflCoord N c dt d :=
    Finset.sum_pos' (fun d _ ↦ cflCoord_nonneg N d hc.le hdt.le)
      ⟨⟨0, hnd⟩, Finset.mem_univ _, cflCoord_pos N ⟨0, hnd⟩ hc hdt⟩
  have hden_cfl_pos : 0 < (2 : ℝ) ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d := by positivity
  rw [isPeriodicWaveStable_iff]
  refine ⟨fun k u₀ u₁ ↦ ?_, fun k hk uHat hu ↦ ?_, fun c₀ c₁ ↦ ?_⟩
  · have hD : imeAmplificationDenom N c dt p α₂ α₄ k ≠ 0 := by
      by_cases hk : k = 0
      · subst hk; simp
      · exact (hmode k hk).1
    set rHat : ℝ := 1 - (ν * dt / 2) * upwindSymbol N c p k
    set b₀ : ℝ := imeAmplificationNum N c dt p α₂ α₄ k / imeAmplificationDenom N c dt p α₂ α₄ k
    rcases exists_twoStep_solution ((rHat ^ n_u * b₀ : ℝ) : ℂ)
        ((-1 + 2 * rHat ^ n_u : ℝ) : ℂ) u₀ u₁ with ⟨uHat, hu0, hu1, hrec⟩
    exact ⟨uHat, hu0, hu1,
      (satisfiesIMEUWPC_fourierMode_iff N hdt.ne' hp hD uHat).mpr hrec⟩
  · obtain ⟨hD, hb₀⟩ := hmode k hk
    set rHat : ℝ := 1 - (ν * dt / 2) * upwindSymbol N c p k
    set b₀ : ℝ := imeAmplificationNum N c dt p α₂ α₄ k / imeAmplificationDenom N c dt p α₂ α₄ k
    have hr_cond : rHat = 1 ∨ 1 - rHat < upwindStageFactor n_u ∧ 0 < 1 - rHat := by
      rcases eq_or_lt_of_le hν_nonneg with rfl | hν_pos
      · exact Or.inl (by simp [rHat])
      · refine Or.inr ⟨?_, ?_⟩
        · have hQ_le := half_dt_mul_upwindSymbol_le N hc.le hdt.le hp_even k
          have hmul_le := mul_le_mul_of_nonneg_left hQ_le hν_pos.le
          have hν_mul : ν * ((2 : ℝ) ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d) <
              upwindStageFactor n_u := (lt_div_iff₀ hden_cfl_pos).mp hν_lt
          have h1r : 1 - rHat = ν * (dt / 2 * upwindSymbol N c p k) := by simp [rHat]; ring
          linarith
        · have hQ_pos : 0 < upwindSymbol N c p k := upwindSymbol_pos N hc p hk
          have h1r : 1 - rHat = (ν * dt / 2) * upwindSymbol N c p k := by simp [rHat]
          rw [h1r]
          positivity
    exact (LinearMultistep.bounded_twoStep_iff_satisfiesDahlquistRootCondition
      (rHat ^ n_u * b₀) (-1 + 2 * rHat ^ n_u)).mpr
      (satisfiesDahlquist_imeuwpc_mode hb₀ hr_cond) uHat
      ((satisfiesIMEUWPC_fourierMode_iff N hdt.ne' hp hD uHat).mp hu)
  · rw [satisfiesIMEUWPC_iff]
    intro n
    refine ⟨fun _ ↦ c₀ + c₁ * (((n + 2 : ℕ) : ℝ) * dt), ?_, ?_⟩
    · rw [← timeSecondDiff_def dt (fun m (_ : PeriodicGrid nd N) ↦ c₀ + c₁ * ((m : ℝ) * dt)) n,
        timeSecondDiff_affine_const, imeSpatialRHS_const]
    · have hiter : ∀ m : ℕ,
          (upwindCorrectorStep N c dt p ν (fun _ ↦ c₀ + c₁ * ((n : ℝ) * dt)))^[m]
            (fun _ ↦ c₀ + c₁ * (((n + 2 : ℕ) : ℝ) * dt)) =
            (fun _ ↦ c₀ + c₁ * (((n + 2 : ℕ) : ℝ) * dt)) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, upwindCorrectorStep_const]
      exact (hiter n_u).symm

/-- End-to-end periodic stability of the second-order implicit upwind predictor-corrector scheme
`IME2-UW-PC` for $\alpha_2 \ge 1 / 4$ and arbitrary $\Delta t > 0$. -/
theorem ime2_uw_pc_stable {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt α₂ α₄ ν : ℝ} {n_u : ℕ} (hc : 0 < c) (hdt : 0 < dt) (hα₂ : 1 / 4 ≤ α₂)
    (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < upwindStageFactor n_u / (2 ^ (2 + 1) * ∑ d : Fin nd, cflCoord N c dt d)) :
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC N c dt 2 α₂ α₄ ν n_u) := by
  refine ime_uw_pc_stable hnd N hc hdt (Or.inl rfl) ?_ hν_nonneg hν_lt
  rw [satisfiesMEPredictor_two]
  exact ime2_unconditionally_stable N hc hα₂ hdt

/-- End-to-end periodic stability of the fourth-order implicit upwind predictor-corrector scheme
`IME4-UW-PC` for $\alpha_2 \ge 1 / 12$, $\alpha_4 \ge \mathrm{ime4Alpha4Bound}(\alpha_2)$, and
arbitrary $\Delta t > 0$. -/
theorem ime4_uw_pc_stable {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt α₂ α₄ ν : ℝ} {n_u : ℕ} (hc : 0 < c) (hdt : 0 < dt)
    (hα₂ : 1 / 12 ≤ α₂) (hα₄ : ime4Alpha4Bound α₂ ≤ α₄)
    (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < upwindStageFactor n_u / (2 ^ (4 + 1) * ∑ d : Fin nd, cflCoord N c dt d)) :
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC N c dt 4 α₂ α₄ ν n_u) := by
  refine ime_uw_pc_stable hnd N hc hdt (Or.inr rfl) ?_ hν_nonneg hν_lt
  rw [satisfiesMEPredictor_four]
  exact ime4_unconditionally_stable N hc hα₂ hα₄ hdt

/-- End-to-end periodic stability of the second-order explicit upwind predictor-corrector scheme
`EME2-UW-PC` under the CFL-one bound $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$. -/
theorem eme2_uw_pc_stable {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt ν : ℝ} {n_u : ℕ} (hc : 0 < c) (hdt : 0 < dt)
    (hcfl : c ^ 2 * dt ^ 2 * ∑ d : Fin nd, (1 / periodicGridSpacing N d ^ 2) < 1)
    (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < upwindStageFactor n_u / (2 ^ (2 + 1) * ∑ d : Fin nd, cflCoord N c dt d)) :
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC N c dt 2 0 0 ν n_u) := by
  refine ime_uw_pc_stable hnd N hc hdt (Or.inl rfl) ?_ hν_nonneg hν_lt
  rw [satisfiesMEPredictor_two]
  exact eme2_cfl_one_stable N hc hdt hcfl

/-- End-to-end periodic stability of the fourth-order explicit upwind predictor-corrector scheme
`EME4-UW-PC` under the CFL-one bound $c^2 \Delta t^2 \sum_d h_d^{-2} < 1$. -/
theorem eme4_uw_pc_stable {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt ν : ℝ} {n_u : ℕ} (hc : 0 < c) (hdt : 0 < dt)
    (hcfl : c ^ 2 * dt ^ 2 * ∑ d : Fin nd, (1 / periodicGridSpacing N d ^ 2) < 1)
    (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < upwindStageFactor n_u / (2 ^ (4 + 1) * ∑ d : Fin nd, cflCoord N c dt d)) :
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC N c dt 4 0 0 ν n_u) := by
  refine ime_uw_pc_stable hnd N hc hdt (Or.inr rfl) ?_ hν_nonneg hν_lt
  rw [satisfiesMEPredictor_four]
  exact eme4_cfl_one_stable N hc hdt hcfl

/-- Recommended upwind dissipation parameter
$\nu_p = s_f \sigma_{n_u} / (2^{p + 1} \sum_d \lambda_{x_d})$ parameterized by a safety factor
$s_f \in (0, 1)$. -/
noncomputable def recommendedUpwindCoeff {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ)
    (p n_u : ℕ) (s_f : ℝ) : ℝ :=
  s_f * upwindStageFactor n_u / (2 ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d)

/-- Definitional unfolding of `recommendedUpwindCoeff`. -/
theorem recommendedUpwindCoeff_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ)
    (p n_u : ℕ) (s_f : ℝ) :
    recommendedUpwindCoeff N c dt p n_u s_f =
      s_f * upwindStageFactor n_u / (2 ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d) := by rfl

/-- For every safety factor $s_f \in (0, 1)$, `recommendedUpwindCoeff` is strictly positive and
strictly below the predictor-corrector stability threshold. -/
theorem recommendedUpwindCoeff_bounds {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ)
    [∀ d, NeZero (N d)] {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt) (p n_u : ℕ)
    {s_f : ℝ} (hs_f : s_f ∈ Set.Ioo (0 : ℝ) 1) :
    0 < recommendedUpwindCoeff N c dt p n_u s_f ∧
      recommendedUpwindCoeff N c dt p n_u s_f <
        upwindStageFactor n_u / (2 ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d) := by
  obtain ⟨hs0, hs1⟩ := hs_f
  have hσ : 0 < upwindStageFactor n_u := upwindStageFactor_pos n_u
  have hcfl_pos : 0 < ∑ d : Fin nd, cflCoord N c dt d :=
    Finset.sum_pos' (fun d _ ↦ cflCoord_nonneg N d hc.le hdt.le)
      ⟨⟨0, hnd⟩, Finset.mem_univ _, cflCoord_pos N ⟨0, hnd⟩ hc hdt⟩
  have hden : 0 < (2 : ℝ) ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d := by positivity
  rw [recommendedUpwindCoeff_def]
  refine ⟨div_pos (mul_pos hs0 hσ) hden, div_lt_div_of_pos_right ?_ hden⟩
  nlinarith

/-- Any stable modified-equation predictor ($p \in \{2, 4\}$) paired with `recommendedUpwindCoeff`
for $s_f \in (0, 1)$ yields a periodic-wave stable `IME-UW-PC` scheme. -/
theorem ime_uw_pc_stable_recommended {nd : ℕ} (hnd : 0 < nd) (N : Fin nd → ℕ)
    [∀ d, NeZero (N d)] {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt) {p : ℕ} (hp : p = 2 ∨ p = 4)
    {α₂ α₄ : ℝ} (n_u : ℕ) {s_f : ℝ} (hs_f : s_f ∈ Set.Ioo (0 : ℝ) 1)
    (hpred : IsPeriodicWaveStable dt (SatisfiesMEPredictor N c dt p α₂ α₄)) :
    IsPeriodicWaveStable dt
      (SatisfiesIMEUWPC N c dt p α₂ α₄ (recommendedUpwindCoeff N c dt p n_u s_f) n_u) := by
  obtain ⟨hpos, hlt⟩ := recommendedUpwindCoeff_bounds hnd N hc hdt p n_u hs_f
  exact ime_uw_pc_stable hnd N hc hdt hp hpred hpos.le hlt

end PredictorCorrectorStability

/-! ### 4. Concrete 2D and 3D Periodic Grid Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma neZero_grid2d : ∀ d : Fin 2, NeZero (![4, 4] d) :=
  fun d ↦ ⟨by fin_cases d <;> decide⟩

private lemma neZero_grid3d : ∀ d : Fin 3, NeZero (![4, 4, 4] d) :=
  fun d ↦ ⟨by fin_cases d <;> decide⟩

/-- Concrete 2D ($4 \times 4$ periodic grid, $c = 1$) unconditional stability witness for
monolithic `IME2-UW` and `IME4-UW` at both default $(1 / 4, 1 / 12)$ and trapezoidal
$(1 / 2, 5 / 24)$ weights for all $\nu > 0$ and $\Delta t > 0$. -/
theorem ime_uw_2d_stable_witness {ν dt : ℝ} (hν : 0 < ν) (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4] 1 dt 2 (1 / 4) 0 ν) ∧
      IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4] 1 dt 4 (1 / 4) (1 / 12) ν) ∧
      IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4] 1 dt 2 (1 / 2) 0 ν) ∧
      IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4] 1 dt 4 (1 / 2) (5 / 24) ν) := by
  let _ := neZero_grid2d
  refine ⟨ime2_uw_unconditionally_stable ![4, 4] zero_lt_one le_rfl hν hdt,
    ime4_uw_unconditionally_stable ![4, 4] zero_lt_one (by norm_num) ?_ hν hdt,
    ime2_uw_unconditionally_stable ![4, 4] zero_lt_one (by norm_num) hν hdt,
    ime4_uw_unconditionally_stable ![4, 4] zero_lt_one (by norm_num) ?_ hν hdt⟩
  · rw [ime4Alpha4Bound_of_quarter_le le_rfl]; norm_num
  · rw [ime4Alpha4Bound_of_quarter_le (by norm_num)]; norm_num

/-- Concrete 3D ($4 \times 4 \times 4$ periodic grid, $c = 1$) unconditional stability witness for
monolithic `IME2-UW` and `IME4-UW` at default $(1 / 4, 1 / 12)$ and trapezoidal $(1 / 2, 5 / 24)$
weights for all $\nu > 0$ and $\Delta t > 0$. -/
theorem ime_uw_3d_stable_witness {ν dt : ℝ} (hν : 0 < ν) (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4, 4] 1 dt 2 (1 / 4) 0 ν) ∧
      IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4, 4] 1 dt 4 (1 / 4) (1 / 12) ν) ∧
      IsPeriodicWaveStable dt (SatisfiesIMEUW ![4, 4, 4] 1 dt 4 (1 / 2) (5 / 24) ν) := by
  let _ := neZero_grid3d
  refine ⟨ime2_uw_unconditionally_stable ![4, 4, 4] zero_lt_one le_rfl hν hdt,
    ime4_uw_unconditionally_stable ![4, 4, 4] zero_lt_one (by norm_num) ?_ hν hdt,
    ime4_uw_unconditionally_stable ![4, 4, 4] zero_lt_one (by norm_num) ?_ hν hdt⟩
  · rw [ime4Alpha4Bound_of_quarter_le le_rfl]; norm_num
  · rw [ime4Alpha4Bound_of_quarter_le (by norm_num)]; norm_num

/-- Concrete 2D and 3D stability witnesses for predictor-corrector `IME2-UW-PC` and `IME4-UW-PC`
at both odd ($n_u = 1$) and even ($n_u = 2$) correction stage counts with safety factor
$s_f = 4 / 5$ and arbitrary $\Delta t > 0$. -/
theorem ime_uw_pc_2d_3d_stable_witness {dt : ℝ} (hdt : 0 < dt) :
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC ![4, 4] 1 dt 2 (1 / 4) 0
      (recommendedUpwindCoeff ![4, 4] 1 dt 2 1 (4 / 5)) 1) ∧
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC ![4, 4] 1 dt 4 (1 / 4) (1 / 12)
      (recommendedUpwindCoeff ![4, 4] 1 dt 4 2 (4 / 5)) 2) ∧
    IsPeriodicWaveStable dt (SatisfiesIMEUWPC ![4, 4, 4] 1 dt 4 (1 / 4) (1 / 12)
      (recommendedUpwindCoeff ![4, 4, 4] 1 dt 4 2 (4 / 5)) 2) := by
  let _ := neZero_grid2d
  let _ := neZero_grid3d
  have hs : (4 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h2d_2, h2d_4⟩ := ime_default_2d_stable_witness hdt
  obtain ⟨_, h3d_4⟩ := ime_default_3d_stable_witness hdt
  refine ⟨ime_uw_pc_stable_recommended (by decide) ![4, 4] zero_lt_one hdt (Or.inl rfl) 1 hs ?_,
    ime_uw_pc_stable_recommended (by decide) ![4, 4] zero_lt_one hdt (Or.inr rfl) 2 hs ?_,
    ime_uw_pc_stable_recommended (by decide) ![4, 4, 4] zero_lt_one hdt (Or.inr rfl) 2 hs ?_⟩
  · rwa [satisfiesMEPredictor_two]
  · rwa [satisfiesMEPredictor_four]
  · rwa [satisfiesMEPredictor_four]

/-- Concrete 2D ($4 \times 4$ periodic grid, $c = 1$, $\Delta t = 1 / 2$) CFL-one stability
witness for single-stage explicit upwind predictor-corrector schemes `EME2-UW` and `EME4-UW` with
safety factor $s_f = 4 / 5$. -/
theorem eme_uw_pc_2d_cfl_stable_witness :
    IsPeriodicWaveStable (1 / 2) (SatisfiesIMEUWPC ![4, 4] 1 (1 / 2) 2 0 0
      (recommendedUpwindCoeff ![4, 4] 1 (1 / 2) 2 1 (4 / 5)) 1) ∧
    IsPeriodicWaveStable (1 / 2) (SatisfiesIMEUWPC ![4, 4] 1 (1 / 2) 4 0 0
      (recommendedUpwindCoeff ![4, 4] 1 (1 / 2) 4 1 (4 / 5)) 1) := by
  let _ := neZero_grid2d
  have hs : (4 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨heme2, heme4, _⟩ := eme_2d_cfl_stable_and_not_unconditional_witness
  refine ⟨ime_uw_pc_stable_recommended (by decide) ![4, 4] zero_lt_one (by norm_num)
      (Or.inl rfl) 1 hs ?_,
    ime_uw_pc_stable_recommended (by decide) ![4, 4] zero_lt_one (by norm_num)
      (Or.inr rfl) 1 hs ?_⟩
  · rwa [satisfiesMEPredictor_two]
  · rwa [satisfiesMEPredictor_four]

end ConcreteWitnesses

end Papers.arxiv_2404_14592
