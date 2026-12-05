/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Agaoglou, M. Feckan, M. Pospisil, V. M.
   Rothos, H. Susanto, "Travelling waves in nonlinear magneto-inductive lattices",
   arXiv:2401.14108v1, https://arxiv.org/abs/2401.14108, DOI:
   https://doi.org/10.1016/j.jde.2015.09.043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14108/README.md.
-/

public import Papers.arxiv_2401_14108.SimpleResonance
public import Papers.arxiv_2401_14108.SpectralExamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Resonant Benchmark Examples and Multiplicity Regimes

This module formalizes Example 2 (`\label{ex2}`, `\eqref{eqex2}`–`\eqref{exp2}`), Example 3
(`\label{ex3}`, `\eqref{eqex3}`–`\eqref{exp3}`), and Example 4 (`\label{ex4}`,
`\eqref{eqex4}`–`\eqref{mu0_2}`) of `arXiv:2401.14108v1`.

## Main declarations

* `exampleGamma`, `thmFourUpsilon_example`: canonical damping parameter $\gamma = 1/10$
  (`\eqref{par2}`) and cubic coefficient $\upsilon = -296/123$ at $k_0 = \pm 1$.
* `example_two_fourier_and_cubic_root`, `example_two_pairMode_eq`, `example_two`,
  `example_two_smooth_branch`:
  Example 2 (`\label{ex2}`, `\eqref{eqex2}`, `\eqref{exp2}`), yielding the
  $O(|\varepsilon|^{1/3})$ branch and real-analytic rescaled amplitude curve with leading profile
  $\sqrt[3]{123\varepsilon/74}\cos z + O(|\varepsilon|^{2/3})$.
* `example_three_linear_root_and_pairMode`, `example_three`:
  Example 3 (`\label{ex3}`, `\eqref{eqex3}`, `\eqref{par2}`, `\eqref{exp3}`), yielding the
  $O(|\varepsilon|)$ branch with leading profile
  $(50\varepsilon/\sqrt{37})\sin z + O(\varepsilon^2)$.
* `exampleFourDrive`, `exampleFourCritMu0`, `exampleFourSmallestProfile`,
  `exampleFourDrive_coeffs`, `exampleFour_discriminant_eq`, `exampleFour_discriminant_iff`:
  driving profile $h(z) = \mu_0 + 2(\cos 2z - \sin 2z)$, critical threshold
  $\sqrt{11940227}/12300$ (`\eqref{mu0_1}`), and exact discriminant characterizations.
* `exampleFour_bifQuadSum_and_firstOrderRoot`, `resRightInvCLM_exampleFourDrive`,
  `example_four_smallest_branch`: smallest $O(|\varepsilon|)$ solution branch
  `\eqref{eqUsmallest}`.
* `example_four_saddle_jacDet`, `example_four_con2`: exact Jacobian determinant formulas
  `\eqref{R2_est1}`–`\eqref{R2_est2}`, three-solution multiplicity, and
  $\Theta(|\varepsilon|^{1/2})$ leading expansion `\eqref{exp4}` for
  $|\mu_0| < \sqrt{11940227}/12300$.
* `example_four_repaired_con3_holds`, `example_four_literal_con3_iff_mu0_2`,
  `example_four_con3`, `erratum_example_four_mu0_2_five_solutions_at_one`: five-solution /
  single-leading-root dichotomy for all $|\mu_0| > \sqrt{11940227}/12300$, algebraic equivalence
  of literal `\eqref{con3}` with `\eqref{mu0_2}`, and concrete five-solution witness at
  $\mu_0 = 1$ above the `\eqref{mu0_2}` upper cutoff.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Example 2 (`\label{ex2}`, lines 928–953): `example_two_fourier_and_cubic_root`,
    `example_two_pairMode_eq`, `example_two`, `example_two_smooth_branch`.
  * Example 3 (`\label{ex3}`, lines 955–978): `exampleGamma`,
    `example_three_linear_root_and_pairMode`, `example_three`.
  * Example 4 (`\label{ex4}`, lines 980–1059): `exampleFourDrive`, `exampleFourCritMu0`,
    `exampleFourSmallestProfile`, `exampleFourDrive_coeffs`, `exampleFour_discriminant_eq`,
    `exampleFour_discriminant_iff`, `example_four_smallest_branch`, `example_four_saddle_jacDet`,
    `example_four_con2`, `example_four_literal_con3_iff_mu0_2`, `example_four_con3`,
    `erratum_example_four_mu0_2_five_solutions_at_one`.

## Formalization Notes

* In `P3.tex` (`arXiv:2401.14108v1`, `\eqref{mu0_2}`, lines 1038–1043), substituting the
  Example 4 parameters into the unscaled inequality $< 4\mu_0^2$ of literal `\eqref{con3}`
  restricts $|\mu_0|$ to $\sqrt{11940227}/12300 < |\mu_0| < \sqrt{11940227/74}/1400$
  (`example_four_literal_con3_iff_mu0_2`). Under the scaled condition
  $4(\mu_{2k_0}^2 + \nu_{2k_0}^2)/\delta_{2k_0}^2 > \gamma^2 \omega^2 k_0^2$
  (`5000 / 15129 > 37 / 2500`, `example_four_repaired_con3_holds`), the five-branch / single-root
  dichotomy holds for every $|\mu_0| > \sqrt{11940227}/12300$ without upper bound
  (`example_four_con3`), as witnessed explicitly at $\mu_0 = 1$
  (`erratum_example_four_mu0_2_five_solutions_at_one`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Benchmark damping parameter and shared mode helpers -/

section ParametersAndHelpers

/-- Canonical damping parameter $\gamma = 1/10$ for the forced resonant lattice benchmarks. -/
def exampleGamma : ℝ := 1 / 10

/-- Definitional equation for `exampleGamma`. -/
theorem exampleGamma_def : exampleGamma = 1 / 10 := by rfl

/-- Positivity of `exampleGamma`. -/
theorem exampleGamma_pos : 0 < exampleGamma := by rw [exampleGamma_def]; norm_num

/-- Nonvanishing of `exampleGamma`. -/
theorem exampleGamma_ne_zero : exampleGamma ≠ 0 := exampleGamma_pos.ne'

/-- Square of `exampleGamma`. -/
@[simp] theorem exampleGamma_sq : exampleGamma ^ 2 = 1 / 100 := by rw [exampleGamma_def]; norm_num

private theorem realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective <| by
    rw [realCbrt_pow_three, mul_pow, realCbrt_pow_three, realCbrt_pow_three]

private theorem isSimpleResonance_example_pm_one {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    IsSimpleResonance exampleLambda exampleOmega examplePhase k₀ := by
  rcases hk₀ with rfl | rfl
  · exact remark_two_2_simple.2.1
  · exact remark_two_2_simple.2.2.1

private theorem resMultiplier_example_two_mul {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    resMultiplier exampleLambda exampleOmega examplePhase (2 * k₀) = -123 / 25 := by
  rcases hk₀ with rfl | rfl
  · simpa using remark_two_2_simple.2.2.2.1
  · rw [show (2 * (-1) : ℤ) = -(2 : ℤ) by omega, resMultiplier_neg]
    exact remark_two_2_simple.2.2.2.1

/-- Evaluation of `thmFourUpsilon` at the simple-resonance parameters for $k_0 \in \{1, -1\}$. -/
theorem thmFourUpsilon_example {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    thmFourUpsilon exampleLambda exampleOmega examplePhase k₀ = -296 / 123 := by
  rw [thmFourUpsilon_def, resMultiplier_example_two_mul hk₀]; norm_num

private theorem pairMode_pm_one_eq {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) (hk₀_ne : k₀ ≠ 0)
    (x y : ℝ) :
    PeriodicWiener.pairMode 2 k₀ hk₀_ne ((x : ℂ) + (y : ℂ) * Complex.I) =
      (2 * x) • PeriodicWiener.cosMode 2 1 one_ne_zero -
        (2 * (k₀ : ℝ) * y) • PeriodicWiener.sinMode 2 1 one_ne_zero := by
  refine PeriodicWiener.ext_apply fun z ↦ ?_
  rw [PeriodicWiener.pairMode_apply, PeriodicWiener.coe_sub, PeriodicWiener.coe_smul,
    PeriodicWiener.coe_smul, PeriodicWiener.cosMode_apply, PeriodicWiener.sinMode_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add,
    Int.cast_one, one_mul]
  rcases hk₀ with rfl | rfl
  · simp; ring
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.cos_neg, Real.sin_neg]; ring

private theorem muCoeff_nuCoeff_cosMode_pm_one {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    muCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) k₀ = 1 / 2 ∧
      nuCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) k₀ = 0 := by
  rw [muCoeff_def, nuCoeff_def, PeriodicWiener.coeff_cosMode]
  rcases hk₀ with rfl | rfl <;> norm_num

private theorem cosMode_one_mode_ne_zero :
    muCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) 1 = 1 / 2 ∧
      nuCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) 1 = 0 ∧
      (muCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) 1,
        nuCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) 1) ≠ (0, 0) := by
  obtain ⟨hμ, hν⟩ := muCoeff_nuCoeff_cosMode_pm_one (Or.inl rfl)
  refine ⟨hμ, hν, ?_⟩
  rw [hμ, hν]; intro h; norm_num [Prod.ext_iff] at h

end ParametersAndHelpers

/-! ### Cube-root resonant branch under fundamental cosine forcing -/

section ExampleTwo

/-- Resonant Fourier coefficients, closed-form isotropic cubic root, and tight rational bounds for
fundamental cosine forcing $h(z) = \cos z$ at $\upsilon = -296/123$. -/
theorem example_two_fourier_and_cubic_root {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    muCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) k₀ = 1 / 2 ∧
      nuCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) k₀ = 0 ∧
      cubicRootThm2 (1 / 2) 0 (-296 / 123) = (realCbrt (123 / 74) / 2, 0) ∧
      (592280 / 1000000 : ℝ) < realCbrt (123 / 74) / 2 ∧
      realCbrt (123 / 74) / 2 < 592282 / 1000000 ∧
      (118456 / 100000 : ℝ) < realCbrt (123 / 74) ∧
      realCbrt (123 / 74) < 118457 / 100000 := by
  obtain ⟨hμ, hν⟩ := muCoeff_nuCoeff_cosMode_pm_one hk₀
  have hroot : cubicRootThm2 (1 / 2) 0 (-296 / 123) = (realCbrt (123 / 74) / 2, 0) := by
    rw [cubicRootThm2_def,
      show (1 : ℝ) / ((-296 / 123) * ((1 / 2) ^ 2 + 0 ^ 2)) = -(123 / 74) by norm_num,
      realCbrt_neg]
    ext <;> dsimp only <;> ring
  have hm := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  refine ⟨hμ, hν, hroot, ?_, ?_, ?_, ?_⟩
  · rw [← hm.lt_iff_lt, div_pow, div_pow, realCbrt_pow_three]; norm_num
  · rw [← hm.lt_iff_lt, div_pow, div_pow, realCbrt_pow_three]; norm_num
  · rw [← hm.lt_iff_lt, realCbrt_pow_three]; norm_num
  · rw [← hm.lt_iff_lt, realCbrt_pow_three]; norm_num

/-- Identification of the leading Hermitian mode pair for $h(z) = \cos z$ with
$\sqrt[3]{123\varepsilon/74}\cos z$ at both $k_0 = 1$ and $k_0 = -1$. -/
theorem example_two_pairMode_eq {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) (hk₀_ne : k₀ ≠ 0) (ε : ℝ) :
    let w₀ := cubicRootThm2 (1 / 2) 0 (-296 / 123)
    PeriodicWiener.pairMode 2 k₀ hk₀_ne
      (((realCbrt ε * w₀.1 : ℝ) : ℂ) + ((realCbrt ε * w₀.2 : ℝ) : ℂ) * Complex.I) =
      realCbrt (123 * ε / 74) • PeriodicWiener.cosMode 2 1 one_ne_zero := by
  dsimp only
  rw [(example_two_fourier_and_cubic_root hk₀).2.2.1, pairMode_pm_one_eq hk₀ hk₀_ne]
  have hmul : 2 * (realCbrt ε * (realCbrt (123 / 74) / 2)) = realCbrt (123 * ε / 74) := by
    rw [show 2 * (realCbrt ε * (realCbrt (123 / 74) / 2)) =
      realCbrt ε * realCbrt (123 / 74) by ring, ← realCbrt_mul,
      show ε * (123 / 74) = 123 * ε / 74 by ring]
  rw [hmul, mul_zero, mul_zero, zero_smul, sub_zero]

/-- Cube-root resonant periodic travelling-wave and lattice branch driven by $\varepsilon \cos z$
at the simple-resonance parameters for any real damping coefficient $\gamma$. -/
theorem example_two (γ : ℝ) :
    ∃ δ > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2, U 0 = 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp γ exampleLambda exampleOmega examplePhase
          (PeriodicWiener.cosMode 0 1 one_ne_zero) (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) exampleLambda exampleOmega examplePhase
          (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) (U ε) ∧
        IsLatticeSolution (ε * γ) exampleLambda exampleOmega examplePhase
          (ε • PeriodicWiener.cosMode 0 1 one_ne_zero)
          (fun n t ↦ U ε (exampleOmega * t + examplePhase * n)) ∧
        ‖U ε‖ ≤ C * |ε| ^ ((1 : ℝ) / 3) ∧
        ‖U ε - realCbrt (123 * ε / 74) • PeriodicWiener.cosMode 2 1 one_ne_zero‖ ≤
          C * |ε| ^ ((2 : ℝ) / 3)) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hμ, hν, hmode⟩ := cosMode_one_mode_ne_zero
  obtain ⟨δ, hδ, C, hC, U, hU0, hprop, htend⟩ := theorem_two γ exampleLambda exampleOmega
    examplePhase (PeriodicWiener.cosMode 0 1 one_ne_zero) exampleSimpleResonanceOne hmode
  refine ⟨δ, hδ, C, hC, U, hU0, fun ε hε0 hε ↦ ?_, htend⟩
  obtain ⟨hfull, htw, hlat, hnorm, hasymp⟩ := hprop ε hε0 hε
  have hυ : 2 * (1 - resMultiplier exampleLambda exampleOmega examplePhase (2 * (1 : ℤ))) /
      resMultiplier exampleLambda exampleOmega examplePhase (2 * (1 : ℤ)) = -296 / 123 := by
    simpa using remark_two_2_simple.2.2.2.2
  rw [hμ, hν, hυ,
    example_two_pairMode_eq (Or.inl rfl) exampleSimpleResonanceOne.k₀_ne_zero ε] at hasymp
  exact ⟨hfull, htw, hlat, hnorm, hasymp⟩

/-- Real-analytic rescaled amplitude parametrization (`ε = s ^ 3`) at the benchmark simple-resonance
parameters under cosine forcing: there exists a real-analytic curve `w : ℝ → ℝ × ℝ` with
`w 0 = (realCbrt (123 / 74) / 2, 0)` and `ContDiffAt ℝ (⊤ : WithTop ℕ∞) w 0` such that
`U_s = lyapunovSchmidtTotal ... ((s * (w s).1, s * (w s).2), s ^ 3)` solves the travelling-wave
and lattice equations with `‖U_s - realCbrt (123 * s ^ 3 / 74) • cosMode 2 1‖ ≤ C * s ^ 2` for
`0 < |s| < δ`. -/
theorem example_two_smooth_branch (γ : ℝ) :
    ∃ δ > 0, ∃ C > 0, ∃ w : ℝ → ℝ × ℝ,
      w 0 = (realCbrt (123 / 74) / 2, 0) ∧
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) w 0 ∧
      ∀ s : ℝ, s ≠ 0 → |s| < δ →
        let U_s := lyapunovSchmidtTotal γ exampleLambda exampleOmega examplePhase
          (PeriodicWiener.cosMode 0 1 one_ne_zero) exampleSimpleResonanceOne
          ((s * (w s).1, s * (w s).2), s ^ 3)
        resFullOp γ exampleLambda exampleOmega examplePhase
          (PeriodicWiener.cosMode 0 1 one_ne_zero) U_s (s ^ 3) = 0 ∧
        IsTravellingWaveSolution (s ^ 3 * γ) exampleLambda exampleOmega examplePhase
          ((s ^ 3) • PeriodicWiener.cosMode 0 1 one_ne_zero) U_s ∧
        IsLatticeSolution (s ^ 3 * γ) exampleLambda exampleOmega examplePhase
          ((s ^ 3) • PeriodicWiener.cosMode 0 1 one_ne_zero)
          (fun n t ↦ U_s (exampleOmega * t + examplePhase * n)) ∧
        ‖U_s - realCbrt (123 * s ^ 3 / 74) • PeriodicWiener.cosMode 2 1 one_ne_zero‖ ≤
          C * s ^ 2 := by
  obtain ⟨hμ, hν, hmode⟩ := cosMode_one_mode_ne_zero
  obtain ⟨_, _, _, δ, hδ, C, hC, w, hw0, hw_cd, _, _, hprop⟩ :=
    theorem_two_smooth_branch γ exampleLambda exampleOmega examplePhase
      (PeriodicWiener.cosMode 0 1 one_ne_zero) exampleSimpleResonanceOne hmode
  have hυ : 2 * (1 - resMultiplier exampleLambda exampleOmega examplePhase (2 * (1 : ℤ))) /
      resMultiplier exampleLambda exampleOmega examplePhase (2 * (1 : ℤ)) = -296 / 123 := by
    simpa using remark_two_2_simple.2.2.2.2
  have hw0_eq : w 0 = (realCbrt (123 / 74) / 2, 0) := by
    rw [hw0, hμ, hν, hυ, (example_two_fourier_and_cubic_root (Or.inl rfl)).2.2.1]
  refine ⟨δ, hδ, C, hC, w, hw0_eq, hw_cd, fun s hs0 hs ↦ ?_⟩
  obtain ⟨hfull, htw, hlat, hasymp⟩ := hprop s hs0 hs
  have hcbrt : realCbrt (s ^ 3) = s := by
    refine (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective ?_
    rw [realCbrt_pow_three]
  have hpm := example_two_pairMode_eq (Or.inl rfl) exampleSimpleResonanceOne.k₀_ne_zero (s ^ 3)
  dsimp only at hpm
  rw [hcbrt] at hpm
  rw [hμ, hν, hυ, hpm] at hasymp
  exact ⟨hfull, htw, hlat, hasymp⟩

end ExampleTwo

/-! ### Linear-order resonant branch under quadratic cosine forcing -/

section ExampleThree

/-- Skew-damping root, tight rational bounds, and mode-pair identification with
$(50\varepsilon/\sqrt{37})\sin z$ at both $k_0 = 1$ and $k_0 = -1$. -/
theorem example_three_linear_root_and_pairMode {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1)
    (hk₀_ne : k₀ ≠ 0) (ε : ℝ) :
    muCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) k₀ = 1 / 2 ∧
      nuCoeff (PeriodicWiener.cosMode 0 1 one_ne_zero) k₀ = 0 ∧
      linearRootThm3 (exampleGamma * exampleOmega * (k₀ : ℝ)) (1 / 2) 0 =
        (0, -(25 / Real.sqrt 37) * (k₀ : ℝ)) ∧
      (821994 / 100000 : ℝ) < 50 / Real.sqrt 37 ∧
      50 / Real.sqrt 37 < 821996 / 100000 ∧
      let w₀ := linearRootThm3 (exampleGamma * exampleOmega * (k₀ : ℝ)) (1 / 2) 0
      PeriodicWiener.pairMode 2 k₀ hk₀_ne
        (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I) =
        (50 * ε / Real.sqrt 37) • PeriodicWiener.sinMode 2 1 one_ne_zero := by
  obtain ⟨hμ, hν⟩ := muCoeff_nuCoeff_cosMode_pm_one hk₀
  have hs37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hsq37 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hk_sq : (k₀ : ℝ) ^ 2 = 1 := by rcases hk₀ with rfl | rfl <;> norm_num
  have hroot : linearRootThm3 (exampleGamma * exampleOmega * (k₀ : ℝ)) (1 / 2) 0 =
      (0, -(25 / Real.sqrt 37) * (k₀ : ℝ)) := by
    rw [linearRootThm3_def, exampleGamma_def, exampleOmega_def, zero_div]
    refine Prod.ext rfl ?_
    field_simp [hs37_pos.ne', Int.cast_ne_zero.mpr hk₀_ne]; nlinarith [hk_sq]
  have hlo : (821994 / 100000 : ℝ) < 50 / Real.sqrt 37 := by
    rw [lt_div_iff₀ hs37_pos]
    have : ((821994 / 100000 : ℝ) * Real.sqrt 37) ^ 2 < 50 ^ 2 := by rw [mul_pow, hsq37]; norm_num
    nlinarith [hs37_pos]
  have hhi : 50 / Real.sqrt 37 < 821996 / 100000 := by
    rw [div_lt_iff₀ hs37_pos]
    have : (50 : ℝ) ^ 2 < ((821996 / 100000 : ℝ) * Real.sqrt 37) ^ 2 := by
      rw [mul_pow, hsq37]; norm_num
    nlinarith [hs37_pos]
  refine ⟨hμ, hν, hroot, hlo, hhi, ?_⟩
  dsimp only
  rw [hroot, pairMode_pm_one_eq hk₀ hk₀_ne, mul_zero, mul_zero, zero_smul, zero_sub, ← neg_smul]
  congr 1; linear_combination (50 * ε / Real.sqrt 37) * hk_sq

/-- Linear-order resonant periodic travelling-wave and lattice branch driven by
$\varepsilon^2 \cos z$ at the benchmark parameters with $\gamma = 1/10$. -/
theorem example_three :
    ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
      U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp exampleGamma exampleLambda exampleOmega examplePhase
          (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
          (ε ^ 2 • PeriodicWiener.cosMode 0 1 one_ne_zero) (U ε) ∧
        IsLatticeSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
          (ε ^ 2 • PeriodicWiener.cosMode 0 1 one_ne_zero)
          (fun n t ↦ U ε (exampleOmega * t + examplePhase * n)) ∧
        c * |ε| ≤ ‖U ε‖ ∧ ‖U ε‖ ≤ C * |ε| ∧
        ‖U ε - (50 * ε / Real.sqrt 37) • PeriodicWiener.sinMode 2 1 one_ne_zero‖ ≤
          C * ε ^ 2) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hμ, hν, hmode⟩ := cosMode_one_mode_ne_zero
  obtain ⟨δ, hδ, c, hc, C, hC, U, hU0, hU_cd, hprop, htend⟩ :=
    theorem_three exampleGamma exampleLambda exampleOmega examplePhase
      (PeriodicWiener.cosMode 0 1 one_ne_zero) exampleSimpleResonanceOne exampleGamma_ne_zero hmode
  refine ⟨δ, hδ, c, hc, C, hC, U, hU0, hU_cd, fun ε hε0 hε ↦ ?_, htend⟩
  obtain ⟨hfull, htw, hlat, hlo, hnorm, hasymp⟩ := hprop ε hε0 hε
  have hpm := (example_three_linear_root_and_pairMode (Or.inl rfl)
    exampleSimpleResonanceOne.k₀_ne_zero ε).2.2.2.2.2
  dsimp only at hpm
  rw [hμ, hν, hpm] at hasymp
  exact ⟨hfull, htw, hlat, hlo, hnorm, hasymp⟩

end ExampleThree

/-! ### Second-harmonic plus constant forcing: 1-, 3-, and 5-branch regimes -/

section ExampleFour

/-- Driving profile $h(z) = \mu_0 + 2(\cos 2z - \sin 2z)$ in `PeriodicWiener 0` with vanishing
fundamental resonant modes and nonvanishing constant and second-harmonic modes. -/
def exampleFourDrive (μ₀ : ℝ) : PeriodicWiener 0 :=
  PeriodicWiener.constMode 0 μ₀ +
    (2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero -
    (2 : ℝ) • PeriodicWiener.sinMode 0 2 two_ne_zero

/-- Definitional equation for `exampleFourDrive`. -/
theorem exampleFourDrive_def (μ₀ : ℝ) :
    exampleFourDrive μ₀ =
      PeriodicWiener.constMode 0 μ₀ +
        (2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero -
        (2 : ℝ) • PeriodicWiener.sinMode 0 2 two_ne_zero := by rfl

/-- Pointwise evaluation of `exampleFourDrive`. -/
@[simp, grind =] theorem exampleFourDrive_apply (μ₀ z : ℝ) :
    exampleFourDrive μ₀ z = μ₀ + 2 * (Real.cos (2 * z) - Real.sin (2 * z)) := by
  rw [exampleFourDrive_def]
  simp only [PeriodicWiener.coe_sub, PeriodicWiener.coe_add, PeriodicWiener.constMode_apply,
    PeriodicWiener.coe_smul, PeriodicWiener.cosMode_apply, PeriodicWiener.sinMode_apply,
    Int.cast_ofNat]
  ring

/-- Critical constant-forcing magnitude $\sqrt{11940227} / 12300$ where the planar linear-part
determinant vanishes. -/
def exampleFourCritMu0 : ℝ := Real.sqrt 11940227 / 12300

/-- Definitional equation for `exampleFourCritMu0`. -/
theorem exampleFourCritMu0_def : exampleFourCritMu0 = Real.sqrt 11940227 / 12300 := by rfl

/-- Positivity of `exampleFourCritMu0`. -/
theorem exampleFourCritMu0_pos : 0 < exampleFourCritMu0 := by
  rw [exampleFourCritMu0_def]; positivity

/-- Square of `exampleFourCritMu0`. -/
theorem exampleFourCritMu0_sq : exampleFourCritMu0 ^ 2 = 11940227 / 151290000 := by
  rw [exampleFourCritMu0_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Leading first-order profile $\mu_0 - \frac{50}{123}\cos 2z + \frac{50}{123}\sin 2z$ of the
$O(|\varepsilon|)$ resonant solution branch for `exampleFourDrive μ₀`. -/
def exampleFourSmallestProfile (μ₀ : ℝ) : PeriodicWiener 2 :=
  PeriodicWiener.constMode 2 μ₀ -
    (50 / 123 : ℝ) • PeriodicWiener.cosMode 2 2 two_ne_zero +
    (50 / 123 : ℝ) • PeriodicWiener.sinMode 2 2 two_ne_zero

/-- Definitional equation for `exampleFourSmallestProfile`. -/
theorem exampleFourSmallestProfile_def (μ₀ : ℝ) :
    exampleFourSmallestProfile μ₀ =
      PeriodicWiener.constMode 2 μ₀ -
        (50 / 123 : ℝ) • PeriodicWiener.cosMode 2 2 two_ne_zero +
        (50 / 123 : ℝ) • PeriodicWiener.sinMode 2 2 two_ne_zero := by rfl

/-- Pointwise evaluation of `exampleFourSmallestProfile`. -/
@[simp, grind =] theorem exampleFourSmallestProfile_apply (μ₀ z : ℝ) :
    exampleFourSmallestProfile μ₀ z =
      μ₀ - 50 / 123 * Real.cos (2 * z) + 50 / 123 * Real.sin (2 * z) := by
  rw [exampleFourSmallestProfile_def]
  simp only [PeriodicWiener.coe_add, PeriodicWiener.coe_sub, PeriodicWiener.constMode_apply,
    PeriodicWiener.coe_smul, PeriodicWiener.cosMode_apply, PeriodicWiener.sinMode_apply,
    Int.cast_ofNat]

private theorem coeff_exampleFourDrive (μ₀ : ℝ) (k : ℤ) :
    PeriodicWiener.coeff (exampleFourDrive μ₀) k =
      if k = 0 then (μ₀ : ℂ) else if k = 2 then 1 + Complex.I
      else if k = -2 then 1 - Complex.I else 0 := by
  rw [exampleFourDrive_def, PeriodicWiener.coeff_sub, PeriodicWiener.coeff_add,
    PeriodicWiener.coeff_constMode, PeriodicWiener.coeff_smul, PeriodicWiener.coeff_smul,
    PeriodicWiener.coeff_cosMode, PeriodicWiener.coeff_sinMode]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h2 : k = 2
    · subst h2; simp; ring
    · by_cases hm2 : k = -2
      · subst hm2; simp; ring
      · simp [h0, h2, hm2]

/-- Exact real and imaginary Fourier coefficients and finite Fourier support `{0, 2, -2}` of
`exampleFourDrive μ₀`. -/
theorem exampleFourDrive_coeffs (μ₀ : ℝ) :
    muCoeff (exampleFourDrive μ₀) 0 = μ₀ ∧
      muCoeff (exampleFourDrive μ₀) 1 = 0 ∧ nuCoeff (exampleFourDrive μ₀) 1 = 0 ∧
      muCoeff (exampleFourDrive μ₀) (-1) = 0 ∧ nuCoeff (exampleFourDrive μ₀) (-1) = 0 ∧
      muCoeff (exampleFourDrive μ₀) 2 = 1 ∧ nuCoeff (exampleFourDrive μ₀) 2 = 1 ∧
      muCoeff (exampleFourDrive μ₀) (-2) = 1 ∧ nuCoeff (exampleFourDrive μ₀) (-2) = -1 ∧
      ∀ k : ℤ, k ∉ ({0, 2, -2} : Finset ℤ) →
        PeriodicWiener.coeff (exampleFourDrive μ₀) k = 0 := by
  refine ⟨by rw [muCoeff_def, coeff_exampleFourDrive]; simp,
    by rw [muCoeff_def, coeff_exampleFourDrive]; norm_num,
    by rw [nuCoeff_def, coeff_exampleFourDrive]; norm_num,
    by rw [muCoeff_def, coeff_exampleFourDrive]; norm_num,
    by rw [nuCoeff_def, coeff_exampleFourDrive]; norm_num,
    by rw [muCoeff_def, coeff_exampleFourDrive]; simp,
    by rw [nuCoeff_def, coeff_exampleFourDrive]; simp,
    by rw [muCoeff_def, coeff_exampleFourDrive]; simp,
    by rw [nuCoeff_def, coeff_exampleFourDrive]; simp, fun k hk ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [coeff_exampleFourDrive]; simp [hk.1, hk.2.1, hk.2.2]

private theorem exampleFourDrive_mode_zero (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    (muCoeff (exampleFourDrive μ₀) k₀, nuCoeff (exampleFourDrive μ₀) k₀) = (0, 0) := by
  obtain ⟨_, hμ1, hν1, hμm1, hνm1, _⟩ := exampleFourDrive_coeffs μ₀
  rcases hk₀ with rfl | rfl
  · exact Prod.ext hμ1 hν1
  · exact Prod.ext hμm1 hνm1

/-- Exact polynomial formula for `thmFourDiscriminant` on `exampleFourDrive μ₀` at $k_0 = \pm 1$. -/
theorem exampleFour_discriminant_eq (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
        (exampleFourDrive μ₀) =
      -8 + (15129 / 625) * (37 / 2500 + 4 * μ₀ ^ 2) := by
  obtain ⟨hμ0, _, _, _, _, hμ2, hν2, hμm2, hνm2, _⟩ := exampleFourDrive_coeffs μ₀
  rw [thmFourDiscriminant_def, resMultiplier_example_two_mul hk₀, hμ0, exampleGamma_sq,
    exampleOmega_sq]
  rcases hk₀ with rfl | rfl
  · simp only [Int.cast_one, one_pow, mul_one, hμ2, hν2]; ring
  · simp only [Int.cast_neg, Int.cast_one, neg_sq, one_pow, mul_one]
    rw [show (2 * (-1) : ℤ) = -2 by omega, hμm2, hνm2]; ring

/-- Nonvanishing, negativity, positivity, and tight rational bounds for `exampleFourCritMu0`
characterizing the sign of `thmFourDiscriminant` on `exampleFourDrive μ₀`. -/
theorem exampleFour_discriminant_iff (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    ((280931 / 1000000 : ℝ) < exampleFourCritMu0 ∧ exampleFourCritMu0 < 280933 / 1000000) ∧
      (thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
          (exampleFourDrive μ₀) ≠ 0 ↔ |μ₀| ≠ exampleFourCritMu0) ∧
      (thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
          (exampleFourDrive μ₀) < 0 ↔ |μ₀| < exampleFourCritMu0) ∧
      (0 < thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
          (exampleFourDrive μ₀) ↔ exampleFourCritMu0 < |μ₀|) := by
  have hfac : thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
      (exampleFourDrive μ₀) = (60516 / 625) * (μ₀ ^ 2 - exampleFourCritMu0 ^ 2) := by
    rw [exampleFour_discriminant_eq μ₀ hk₀, exampleFourCritMu0_sq]; ring
  have hpos_c : 0 < exampleFourCritMu0 := exampleFourCritMu0_pos
  have hsq_lt : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ^ 2 < b ^ 2 ↔ a < b) := fun ha hb ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlo : (280931 / 1000000 : ℝ) < exampleFourCritMu0 := by
    rw [← hsq_lt (by norm_num) hpos_c.le, exampleFourCritMu0_sq]; norm_num
  have hhi : exampleFourCritMu0 < 280933 / 1000000 := by
    rw [← hsq_lt hpos_c.le (by norm_num), exampleFourCritMu0_sq]; norm_num
  have hlt_iff : μ₀ ^ 2 < exampleFourCritMu0 ^ 2 ↔ |μ₀| < exampleFourCritMu0 := by
    rw [← sq_abs μ₀]; exact hsq_lt (abs_nonneg μ₀) hpos_c.le
  have hgt_iff : exampleFourCritMu0 ^ 2 < μ₀ ^ 2 ↔ exampleFourCritMu0 < |μ₀| := by
    rw [← sq_abs μ₀]; exact hsq_lt hpos_c.le (abs_nonneg μ₀)
  have heq_iff : μ₀ ^ 2 = exampleFourCritMu0 ^ 2 ↔ |μ₀| = exampleFourCritMu0 :=
    ⟨fun h ↦ le_antisymm (not_lt.mp fun hg ↦ by have := hgt_iff.mpr hg; linarith)
      (not_lt.mp fun hl ↦ by have := hlt_iff.mpr hl; linarith),
     fun h ↦ by rw [← sq_abs μ₀, h]⟩
  rw [hfac]
  refine ⟨⟨hlo, hhi⟩, ⟨fun hne heq ↦ hne (by rw [heq_iff.mpr heq]; ring),
      fun hne hz ↦ hne (heq_iff.mp (by linarith))⟩,
    ⟨fun h ↦ hlt_iff.mp (by linarith), fun h ↦ by have := hlt_iff.mpr h; linarith⟩,
    ⟨fun h ↦ hgt_iff.mp (by linarith), fun h ↦ by have := hgt_iff.mpr h; linarith⟩⟩

/-- Vanishing of the quadratic series `bifQuadSumRe` and `bifQuadSumIm` and of the first-order
resonant root `thmFourFirstOrderRoot` for `exampleFourDrive μ₀` at $k_0 = \pm 1$. -/
theorem exampleFour_bifQuadSum_and_firstOrderRoot (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    bifQuadSumRe exampleLambda exampleOmega examplePhase k₀ (exampleFourDrive μ₀) = 0 ∧
      bifQuadSumIm exampleLambda exampleOmega examplePhase k₀ (exampleFourDrive μ₀) = 0 ∧
      thmFourFirstOrderRoot exampleGamma exampleLambda exampleOmega examplePhase k₀
        (exampleFourDrive μ₀) = (0, 0) := by
  have hzero_pair : ∀ k : ℤ, ¬(k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀) →
      (muCoeff (exampleFourDrive μ₀) k = 0 ∧ nuCoeff (exampleFourDrive μ₀) k = 0) ∨
        (muCoeff (exampleFourDrive μ₀) (k - k₀) = 0 ∧
          nuCoeff (exampleFourDrive μ₀) (k - k₀) = 0) := by
    intro k hk
    have hsupp := (exampleFourDrive_coeffs μ₀).2.2.2.2.2.2.2.2.2
    by_cases hk_supp : k ∈ ({0, 2, -2} : Finset ℤ)
    · right
      refine (coeff_eq_zero_iff_muCoeff_nuCoeff _ _).mp (hsupp (k - k₀) ?_)
      rcases hk₀ with rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk_supp ⊢ <;> omega
    · exact Or.inl ((coeff_eq_zero_iff_muCoeff_nuCoeff _ _).mp (hsupp k hk_supp))
  have hRe : bifQuadSumRe exampleLambda exampleOmega examplePhase k₀ (exampleFourDrive μ₀) = 0 := by
    rw [bifQuadSumRe_def]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    split_ifs with hk; · rfl
    rcases hzero_pair k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hIm : bifQuadSumIm exampleLambda exampleOmega examplePhase k₀ (exampleFourDrive μ₀) = 0 := by
    rw [bifQuadSumIm_def]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    split_ifs with hk; · rfl
    rcases hzero_pair k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine ⟨hRe, hIm, ?_⟩
  rw [thmFourFirstOrderRoot_def, hRe, hIm, solvePlanarLinear_def]; simp

/-- Action of the bounded partial inverse `resRightInvCLM` on `exampleFourDrive μ₀`. -/
theorem resRightInvCLM_exampleFourDrive (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1)
    (hR : IsSimpleResonance exampleLambda exampleOmega examplePhase k₀) :
    resRightInvCLM hR (exampleFourDrive μ₀) = exampleFourSmallestProfile μ₀ := by
  have hδ2 : resMultiplier exampleLambda exampleOmega examplePhase 2 = -123 / 25 :=
    remark_two_2_simple.2.2.2.1
  have hδm2 : resMultiplier exampleLambda exampleOmega examplePhase (-2) = -123 / 25 := by
    rw [resMultiplier_neg, hδ2]
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  rw [coeff_resRightInvCLM, coeff_exampleFourDrive, exampleFourSmallestProfile_def]
  simp only [PeriodicWiener.coeff_add, PeriodicWiener.coeff_sub, PeriodicWiener.coeff_constMode,
    PeriodicWiener.coeff_smul, PeriodicWiener.coeff_cosMode, PeriodicWiener.coeff_sinMode]
  by_cases h0 : k = 0
  · subst h0
    rw [ite_eq_right_iff.mpr fun h ↦ by rcases hk₀ with rfl | rfl <;> omega]; simp
  · by_cases h2 : k = 2
    · subst h2
      rw [ite_eq_right_iff.mpr fun h ↦ by rcases hk₀ with rfl | rfl <;> omega, hδ2]
      simp; ring
    · by_cases hm2 : k = -2
      · subst hm2
        rw [ite_eq_right_iff.mpr fun h ↦ by rcases hk₀ with rfl | rfl <;> omega, hδm2]
        simp; ring
      · simp [h0, h2, hm2]

/-- Smallest $O(|\varepsilon|)$ resonant periodic travelling-wave and lattice branch for
`exampleFourDrive μ₀` whenever $|\mu_0| \ne \sqrt{11940227} / 12300$. -/
theorem example_four_smallest_branch (μ₀ : ℝ) (hμ₀ : |μ₀| ≠ exampleFourCritMu0) :
    ∃ δ > 0, ∃ C > 0, ∃ U₀ : ℝ → PeriodicWiener 2,
      U₀ 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U₀ 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp exampleGamma exampleLambda exampleOmega examplePhase
          (exampleFourDrive μ₀) (U₀ ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
          (ε • exampleFourDrive μ₀) (U₀ ε) ∧
        IsLatticeSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
          (ε • exampleFourDrive μ₀)
          (fun n t ↦ U₀ ε (exampleOmega * t + examplePhase * n)) ∧
        ‖U₀ ε‖ ≤ C * |ε| ∧
        ‖U₀ ε - ε • exampleFourSmallestProfile μ₀‖ ≤ C * ε ^ 2) ∧
      Tendsto U₀ (𝓝[≠] 0) (𝓝 0) := by
  have hk₀ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hcon1 := (exampleFour_discriminant_iff μ₀ hk₀).2.1.mpr hμ₀
  obtain ⟨δ, hδ, C, hC, U₀, hU0, hU_cd, hprop, htend⟩ :=
    theorem_four_first_order_expansion exampleGamma exampleLambda exampleOmega examplePhase
      (exampleFourDrive μ₀) exampleSimpleResonanceOne (exampleFourDrive_mode_zero μ₀ hk₀) hcon1
  refine ⟨δ, hδ, C, hC, U₀, hU0, hU_cd, fun ε hε0 hε ↦ ?_, htend⟩
  obtain ⟨hfull, htw, hlat, hnorm, hasymp⟩ := hprop ε hε0 hε
  rw [(exampleFour_bifQuadSum_and_firstOrderRoot μ₀ hk₀).2.2,
    show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 by simp,
    pairMode_zero_eq_zero, zero_add,
    resRightInvCLM_exampleFourDrive μ₀ hk₀ exampleSimpleResonanceOne] at hasymp
  exact ⟨hfull, htw, hlat, hnorm, hasymp⟩

private theorem exampleFour_norm_invariants (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let υ := thmFourUpsilon exampleLambda exampleOmega examplePhase k₀
    let abcd := thmFourCoeffs exampleGamma exampleLambda exampleOmega examplePhase k₀
      (exampleFourDrive μ₀)
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    ct ≠ 0 ∧ at_ + dt = -(123 / 74) * σ * μ₀ ∧
      (at_ - dt) ^ 2 + 4 * bt * ct = 11940227 / 54760000 ∧
      Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct) = Real.sqrt 11940227 / 7400 := by
  intro υ abcd at_ bt ct dt
  obtain ⟨hμ0, _, _, _, _, hμ2, hν2, hμm2, hνm2, _⟩ := exampleFourDrive_coeffs μ₀
  have hυ : υ = -296 / 123 := thmFourUpsilon_example hk₀
  have hδ2 := resMultiplier_example_two_mul hk₀
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hsq37 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hct_ne : ct ≠ 0 := by
    dsimp only [ct, abcd]; rw [thmFourCoeffs_def, hδ2, hυ, exampleGamma_def, exampleOmega_def]
    refine div_ne_zero (mul_ne_zero hσ_ne ?_) (by norm_num)
    rcases hk₀ with rfl | rfl
    · simp only [mul_one, Int.cast_one, hν2]; linarith
    · rw [show (2 * (-1) : ℤ) = -2 by omega, hνm2]; simp only [Int.cast_neg, Int.cast_one]; linarith
  have hdisc : (at_ - dt) ^ 2 + 4 * bt * ct = 11940227 / 54760000 := by
    dsimp only [at_, bt, ct, dt, abcd]
    rw [thmFourCoeffs_def, hδ2, hυ, exampleGamma_def, exampleOmega_def]
    rcases hk₀ with rfl | rfl
    · simp only [mul_one, Int.cast_one, hμ2, hν2]; field_simp; nlinarith [hσ_sq, hsq37]
    · rw [show (2 * (-1) : ℤ) = -2 by omega, hμm2, hνm2]
      simp only [Int.cast_neg, Int.cast_one]; field_simp; nlinarith [hσ_sq, hsq37]
  refine ⟨hct_ne, by dsimp only [at_, dt, abcd]; rw [thmFourCoeffs_def, hμ0, hυ]; ring, hdisc, ?_⟩
  rw [hdisc, show (54760000 : ℝ) = 7400 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

private theorem slope_root_sq_sum {ct dt q : ℝ} (hpos : 0 ≤ -(ct * q + dt)) :
    (q * remarkTwoY1 ct dt q) ^ 2 + (remarkTwoY1 ct dt q) ^ 2 = -(ct * q + dt) := by
  have h1q : 0 < 1 + q ^ 2 := by positivity
  rw [remarkTwoY1_def]
  calc (q * Real.sqrt (-(ct * q + dt) / (1 + q ^ 2))) ^ 2 +
        (Real.sqrt (-(ct * q + dt) / (1 + q ^ 2))) ^ 2
      = (1 + q ^ 2) * (Real.sqrt (-(ct * q + dt) / (1 + q ^ 2))) ^ 2 := by ring
    _ = -(ct * q + dt) := by
        rw [Real.sq_sqrt (div_nonneg hpos h1q.le), mul_div_cancel₀ _ h1q.ne']

/-- Exact affine Jacobian determinant formula, slope coordinates, and sharp bounds at
`saddleCubicRoot` in the negative-discriminant regime $|\mu_0| < \sqrt{11940227}/12300$. -/
theorem example_four_saddle_jacDet {μ₀ : ℝ} (hμ₀ : |μ₀| < exampleFourCritMu0)
    {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let υ := thmFourUpsilon exampleLambda exampleOmega examplePhase k₀
    let abcd := thmFourCoeffs exampleGamma exampleLambda exampleOmega examplePhase k₀
      (exampleFourDrive μ₀)
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    let q₂ := remarkTwoQ2 at_ bt ct dt; let w := saddleCubicRoot at_ bt ct dt
    ct ≠ 0 ∧ w = (q₂ * remarkTwoY1 ct dt q₂, remarkTwoY1 ct dt q₂) ∧
      -w = (q₂ * remarkTwoY2 ct dt q₂, remarkTwoY2 ct dt q₂) ∧
      planarCubicJacDet at_ bt ct dt w =
        11940227 / 54760000 + σ * (123 * Real.sqrt 11940227 / 547600) * μ₀ ∧
      0 < planarCubicJacDet at_ bt ct dt w ∧
      planarCubicJacDet at_ bt ct dt w < 11940227 / 27380000 ∧
      (11940227 / 27380000 : ℝ) < 436094 / 1000000 ∧
      υ ^ 2 * planarCubicJacDet at_ bt ct dt w < (296 / 123) ^ 2 * (11940227 / 27380000) ∧
      (296 / 123 : ℝ) ^ 2 * (11940227 / 27380000) < 252553 / 100000 := by
  intro υ abcd at_ bt ct dt q₂ w
  have hR := isSimpleResonance_example_pm_one hk₀
  have hcon2 := (exampleFour_discriminant_iff μ₀ hk₀).2.2.1.mpr hμ₀
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hdet_neg : at_ * dt - bt * ct < 0 := thmFour_con2_sign hR hcon2 σ hσ_ne
  obtain ⟨hct_ne, htr, _, hsqrt⟩ := exampleFour_norm_invariants μ₀ hk₀ hσ
  have hct0 : ct ≠ 0 := hct_ne
  have hsqrt0 : Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct) = Real.sqrt 11940227 / 7400 := hsqrt
  obtain ⟨hw_q, hnw_q⟩ := saddleCubicRoot_eq_remarkTwo hdet_neg hct_ne
  have habs_σμ : |σ * μ₀| = |μ₀| := by
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  have hσμ_bd := abs_lt.mp (exampleFourCritMu0_def ▸ habs_σμ ▸ hμ₀)
  have hnum_q2 : -(ct * q₂ + dt) = (-(at_ + dt) + Real.sqrt 11940227 / 7400) / 2 := by
    dsimp only [q₂]; rw [remarkTwoQ2_def, hsqrt0]; field_simp [hct0]; ring
  have hr2 : w.1 ^ 2 + w.2 ^ 2 = (-(at_ + dt) + Real.sqrt 11940227 / 7400) / 2 := by
    dsimp only [w]
    rw [hw_q, slope_root_sq_sum (by rw [hnum_q2, htr]; linarith [hσμ_bd.1]), hnum_q2]
  have hsq_num : (Real.sqrt 11940227) ^ 2 = 11940227 := Real.sq_sqrt (by norm_num)
  have htr0 : at_ + dt = -(123 / 74) * σ * μ₀ := htr
  have hjac_formula : planarCubicJacDet at_ bt ct dt w =
      11940227 / 54760000 + σ * (123 * Real.sqrt 11940227 / 547600) * μ₀ := by
    rw [planarCubicJacDet_eq_of_root (saddleCubicRoot_ne_zero hdet_neg)
      (planarCubicMap_saddleCubicRoot hdet_neg), hr2, htr0]
    linear_combination (1 / 54760000) * hsq_num
  have hjac_lt : planarCubicJacDet at_ bt ct dt w < 11940227 / 27380000 := by
    rw [hjac_formula]
    have hs_pos : 0 < Real.sqrt 11940227 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_lt_mul_of_pos_left hσμ_bd.2 (by positivity :
      0 < 123 * Real.sqrt 11940227 / 547600)
    nlinarith [hsq_num, hmul]
  have hυ_jac_lt : υ ^ 2 * planarCubicJacDet at_ bt ct dt w <
      (296 / 123) ^ 2 * (11940227 / 27380000) := by
    rw [show υ = -296 / 123 from thmFourUpsilon_example hk₀,
      show (-296 / 123 : ℝ) ^ 2 = (296 / 123 : ℝ) ^ 2 by ring]
    exact mul_lt_mul_of_pos_left hjac_lt (by positivity)
  exact ⟨hct_ne, hw_q, hnw_q, hjac_formula, planarCubicJacDet_saddleCubicRoot_pos hdet_neg,
    hjac_lt, by norm_num, hυ_jac_lt, by norm_num⟩

/-- Three-branch multiplicity and $\Theta(|\varepsilon|^{1/2})$ cosine-sine asymptotic expansion
for `exampleFourDrive μ₀` when $|\mu_0| < \sqrt{11940227}/12300$ and $\sigma \in \{1, -1\}$. -/
theorem example_four_con2 {μ₀ : ℝ} (hμ₀ : |μ₀| < exampleFourCritMu0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let h := exampleFourDrive μ₀
    let υ := thmFourUpsilon exampleLambda exampleOmega examplePhase 1
    let abcd := thmFourCoeffs exampleGamma exampleLambda exampleOmega examplePhase 1 h
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    let q₂ := remarkTwoQ2 at_ bt ct dt; let y₁ := remarkTwoY1 ct dt q₂
    (∃ δ > 0, ∃ U : Fin 3 → ℝ → PeriodicWiener 2,
      (∀ i : Fin 3, U i 0 = 0 ∧ Tendsto (U i) (𝓝[≠] 0) (𝓝 0)) ∧
      ∀ s : ℝ, s ≠ 0 → |s| < δ →
        let ε := σ * s ^ 2
        Function.Injective (fun i : Fin 3 ↦ U i s) ∧
        ∀ i : Fin 3,
          resFullOp exampleGamma exampleLambda exampleOmega examplePhase h (U i s) ε = 0 ∧
          IsTravellingWaveSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
            (ε • h) (U i s) ∧
          IsLatticeSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase (ε • h)
            (fun n t ↦ U i s (exampleOmega * t + examplePhase * n))) ∧
    (∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
      U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
      (∀ s : ℝ, s ≠ 0 → |s| < δ →
        let ε := σ * s ^ 2
        resFullOp exampleGamma exampleLambda exampleOmega examplePhase h (U s) ε = 0 ∧
        IsTravellingWaveSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
          (ε • h) (U s) ∧
        IsLatticeSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase (ε • h)
          (fun n t ↦ U s (exampleOmega * t + examplePhase * n)) ∧
        c * |s| ≤ ‖U s‖ ∧ ‖U s‖ ≤ C * |s| ∧
        ‖U s - (2 * s * y₁) • (q₂ • PeriodicWiener.cosMode 2 1 one_ne_zero -
          PeriodicWiener.sinMode 2 1 one_ne_zero)‖ ≤ C * s ^ 2) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0)) := by
  intro h υ abcd at_ bt ct dt q₂ y₁
  have hk₀ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hmode := exampleFourDrive_mode_zero μ₀ hk₀
  have hcon2 := (exampleFour_discriminant_iff μ₀ hk₀).2.2.1.mpr hμ₀
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, c, hc, C, hC, U₀, U₁, U₂, h00, h10, h20, ht0, ht1, ht2, hsol⟩ :=
      remark_two_1_con2 exampleGamma exampleLambda exampleOmega examplePhase h
        exampleSimpleResonanceOne hmode hcon2 σ hσ
    let U : Fin 3 → ℝ → PeriodicWiener 2 :=
      fun i ↦ match i with
        | ⟨0, _⟩ => U₀
        | ⟨1, _⟩ => U₁
        | ⟨2, _⟩ => U₂
    refine ⟨δ, hδ, U,
      fun i ↦ by fin_cases i <;> dsimp [U] <;> exact ⟨‹_›, ‹_›⟩,
      fun s hs0 hs ↦ ?_⟩
    obtain ⟨hf0, hf1, hf2, htw0, htw1, htw2, hl0, hl1, hl2, _, _, _, _, _, _, _, h01, h02, h12⟩ :=
      hsol s hs0 hs
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> dsimp [U] <;> exact ⟨‹_›, ‹_›, ‹_›⟩⟩
    fin_cases i <;> fin_cases j <;> dsimp [U] at hij <;>
      (first | rfl | exact False.elim (‹_ ≠ _› hij) | exact False.elim (‹_ ≠ _› hij.symm))
  · obtain ⟨δ, hδ, c, hc, C, hC, U, hU0, hU_cd, hprop, htend⟩ :=
      (theorem_four exampleGamma exampleLambda exampleOmega examplePhase h
        exampleSimpleResonanceOne hmode).2 hcon2 σ hσ
    obtain ⟨_, hw_q, _⟩ := example_four_saddle_jacDet hμ₀ hk₀ hσ
    refine ⟨δ, hδ, c, hc, C, hC, U, hU0, hU_cd, fun s hs0 hs ↦ ?_, htend⟩
    obtain ⟨hfull, htw, hlat, hlo, hhi, hasymp⟩ := hprop s hs0 hs
    have hpm : PeriodicWiener.pairMode 2 1 exampleSimpleResonanceOne.k₀_ne_zero
        (((s * (saddleCubicRoot at_ bt ct dt).1 : ℝ) : ℂ) +
          ((s * (saddleCubicRoot at_ bt ct dt).2 : ℝ) : ℂ) * Complex.I) =
        (2 * s * y₁) • (q₂ • PeriodicWiener.cosMode 2 1 one_ne_zero -
          PeriodicWiener.sinMode 2 1 one_ne_zero) := by
      rw [hw_q, pairMode_pm_one_eq hk₀ exampleSimpleResonanceOne.k₀_ne_zero]
      refine PeriodicWiener.ext_apply fun z ↦ ?_
      simp only [PeriodicWiener.coe_sub, PeriodicWiener.coe_smul, Int.cast_one]
      dsimp only [q₂, y₁]; ring
    rw [hpm] at hasymp
    exact ⟨hfull, htw, hlat, hlo, hhi, hasymp⟩

/-- The scaled slope-discriminant condition
$4(\mu_{2k_0}^2 + \nu_{2k_0}^2)/\delta_{2k_0}^2 > \gamma^2 \omega^2 k_0^2$
reduces to $5000 / 15129 > 37 / 2500$ and holds unconditionally for every $\mu_0 \in \mathbb{R}$. -/
theorem example_four_repaired_con3_holds (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    4 * (muCoeff (exampleFourDrive μ₀) (2 * k₀) ^ 2 +
        nuCoeff (exampleFourDrive μ₀) (2 * k₀) ^ 2) /
      resMultiplier exampleLambda exampleOmega examplePhase (2 * k₀) ^ 2 = 5000 / 15129 ∧
    exampleGamma ^ 2 * exampleOmega ^ 2 * (k₀ : ℝ) ^ 2 = 37 / 2500 ∧
    4 * (muCoeff (exampleFourDrive μ₀) (2 * k₀) ^ 2 +
        nuCoeff (exampleFourDrive μ₀) (2 * k₀) ^ 2) /
      resMultiplier exampleLambda exampleOmega examplePhase (2 * k₀) ^ 2 >
      exampleGamma ^ 2 * exampleOmega ^ 2 * (k₀ : ℝ) ^ 2 := by
  obtain ⟨_, _, _, _, _, hμ2, hν2, hμm2, hνm2, _⟩ := exampleFourDrive_coeffs μ₀
  have h1 : 4 * (muCoeff (exampleFourDrive μ₀) (2 * k₀) ^ 2 +
      nuCoeff (exampleFourDrive μ₀) (2 * k₀) ^ 2) /
      resMultiplier exampleLambda exampleOmega examplePhase (2 * k₀) ^ 2 = 5000 / 15129 := by
    rw [resMultiplier_example_two_mul hk₀]
    rcases hk₀ with rfl | rfl
    · simp only [mul_one, hμ2, hν2]; norm_num
    · rw [show (2 * (-1) : ℤ) = -2 by omega, hμm2, hνm2]; norm_num
  have h2 : exampleGamma ^ 2 * exampleOmega ^ 2 * (k₀ : ℝ) ^ 2 = 37 / 2500 := by
    rw [exampleGamma_sq, exampleOmega_sq]; rcases hk₀ with rfl | rfl <;> norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Exact algebraic equivalence between the unscaled upper inequality `< 4 * μ₀ ^ 2` on
`thmFourDiscriminant` and the bounded interval
`exampleFourCritMu0 < |μ₀| ∧ |μ₀| < Real.sqrt (11940227 / 74) / 1400`. -/
theorem example_four_literal_con3_iff_mu0_2 (μ₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ = 1 ∨ k₀ = -1) :
    0 < thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
        (exampleFourDrive μ₀) ∧
      thmFourDiscriminant exampleGamma exampleLambda exampleOmega examplePhase k₀
        (exampleFourDrive μ₀) < 4 * μ₀ ^ 2 ↔
      exampleFourCritMu0 < |μ₀| ∧ |μ₀| < Real.sqrt (11940227 / 74) / 1400 := by
  rw [(exampleFour_discriminant_iff μ₀ hk₀).2.2.2]
  refine and_congr_right fun _ ↦ ?_
  rw [exampleFour_discriminant_eq μ₀ hk₀]
  set c2 : ℝ := Real.sqrt (11940227 / 74) / 1400
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  have hc2_sq : c2 ^ 2 = (11940227 / 74) / 1960000 := by
    dsimp only [c2]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlin : -8 + (15129 / 625) * (37 / 2500 + 4 * μ₀ ^ 2) < 4 * μ₀ ^ 2 ↔ μ₀ ^ 2 < c2 ^ 2 := by
    rw [hc2_sq]; constructor <;> intro h <;> linarith
  rw [hlin, ← sq_abs μ₀]
  exact ⟨fun h ↦ by nlinarith [abs_nonneg μ₀, hc2_pos],
    fun h ↦ by nlinarith [abs_nonneg μ₀, hc2_pos]⟩

private theorem exampleFour_slopes_eq_and_bounds (μ₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let υ := thmFourUpsilon exampleLambda exampleOmega examplePhase 1
    let abcd := thmFourCoeffs exampleGamma exampleLambda exampleOmega examplePhase 1
      (exampleFourDrive μ₀)
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    let q₁ := remarkTwoQ1 at_ bt ct dt; let q₂ := remarkTwoQ2 at_ bt ct dt
    q₁ = (2500 * σ + Real.sqrt 11940227) / (σ * (2500 + 123 * Real.sqrt 37)) ∧
      q₂ = (2500 * σ - Real.sqrt 11940227) / (σ * (2500 + 123 * Real.sqrt 37)) ∧
      (σ = 1 → (183347 / 100000 : ℝ) < q₁ ∧ q₁ < 183349 / 100000 ∧
        (-294154 / 1000000 : ℝ) < q₂ ∧ q₂ < -294152 / 1000000) := by
  intro υ abcd at_ bt ct dt q₁ q₂
  have hk₀ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  obtain ⟨_, _, _, _, _, hμ2, hν2, _⟩ := exampleFourDrive_coeffs μ₀
  obtain ⟨hct_ne, _, _, hsqrt⟩ := exampleFour_norm_invariants μ₀ hk₀ hσ
  have hυ : υ = -296 / 123 := thmFourUpsilon_example hk₀
  have hδ2 := resMultiplier_example_two_mul hk₀
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hs37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hsq37 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hsN_pos : 0 < Real.sqrt 11940227 := Real.sqrt_pos.mpr (by norm_num)
  have hsqN : Real.sqrt 11940227 ^ 2 = 11940227 := Real.sq_sqrt (by norm_num)
  have hden_pos : 0 < 2500 + 123 * Real.sqrt 37 := by positivity
  have hat_sub : at_ - dt = 25 * σ / 74 := by
    dsimp only [at_, dt, abcd]; rw [thmFourCoeffs_def, hδ2, hυ]; simp only [mul_one, hμ2]; ring
  have hct_val : 2 * ct = σ * (2500 + 123 * Real.sqrt 37) / 7400 := by
    dsimp only [ct, abcd]; rw [thmFourCoeffs_def, hδ2, hυ, exampleGamma_def, exampleOmega_def]
    simp only [mul_one, Int.cast_one, hν2]; ring
  have hsqrt0 : Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct) = Real.sqrt 11940227 / 7400 := hsqrt
  have hq1 : q₁ = (2500 * σ + Real.sqrt 11940227) / (σ * (2500 + 123 * Real.sqrt 37)) := by
    dsimp only [q₁]; rw [remarkTwoQ1_def, hsqrt0, hat_sub, hct_val]
    field_simp [hσ_ne, hden_pos.ne']; ring
  have hq2 : q₂ = (2500 * σ - Real.sqrt 11940227) / (σ * (2500 + 123 * Real.sqrt 37)) := by
    dsimp only [q₂]; rw [remarkTwoQ2_def, hsqrt0, hat_sub, hct_val]
    field_simp [hσ_ne, hden_pos.ne']; ring
  refine ⟨hq1, hq2, fun hσ1 ↦ ?_⟩
  have hq1_1 : q₁ = (2500 + Real.sqrt 11940227) / (2500 + 123 * Real.sqrt 37) := by
    rw [hq1, hσ1, mul_one, one_mul]
  have hq2_1 : q₂ = (2500 - Real.sqrt 11940227) / (2500 + 123 * Real.sqrt 37) := by
    rw [hq2, hσ1, mul_one, one_mul]
  have hs37_lo : (6082762 / 1000000 : ℝ) < Real.sqrt 37 := by
    have : (6082762 / 1000000 : ℝ) ^ 2 < Real.sqrt 37 ^ 2 := by rw [hsq37]; norm_num
    nlinarith [hs37_pos]
  have hs37_hi : Real.sqrt 37 < 6082763 / 1000000 := by
    have : Real.sqrt 37 ^ 2 < (6082763 / 1000000 : ℝ) ^ 2 := by rw [hsq37]; norm_num
    nlinarith [hs37_pos]
  have hsN_lo : (3455463 / 1000 : ℝ) < Real.sqrt 11940227 := by
    have : (3455463 / 1000 : ℝ) ^ 2 < Real.sqrt 11940227 ^ 2 := by rw [hsqN]; norm_num
    nlinarith [hsN_pos]
  have hsN_hi : Real.sqrt 11940227 < 3455464 / 1000 := by
    have : Real.sqrt 11940227 ^ 2 < (3455464 / 1000 : ℝ) ^ 2 := by rw [hsqN]; norm_num
    nlinarith [hsN_pos]
  rw [hq1_1, hq2_1]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith),
    (lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

/-- Five-branch / single-branch dichotomy, trigonometric asymptotic expansions, and $O(|s|)$-ball
uniqueness for `exampleFourDrive μ₀` across the entire supercritical regime
$|\mu_0| > \sqrt{11940227}/12300$ without upper bound:
1. When $0 < \sigma \mu_0$, the four nontrivial roots coincide with $(q_i y_j(q_i), y_j(q_i))$
   with exact nonvanishing Jacobian determinants and rational slope enclosures, and there exist
   five pairwise distinct small travelling-wave and lattice branches `U 0..4` for
   $\varepsilon = \sigma s^2$, consisting of the $O(\varepsilon)$ branch `U 0` matching
   `exampleFourSmallestProfile μ₀` up to $O(s^4)$ and four $\Theta(|s|)$ branches `U 1..4` matching
   `(2 * s * y_j(q_i)) • (q_i • cosMode 2 1 - sinMode 2 1)` up to $O(s^2)$.
2. When $\sigma \mu_0 \le 0$, $(0, 0)$ is the unique root of `planarCubicMap`, and the
   real-analytic $O(\varepsilon)$ branch `U₀` matching `exampleFourSmallestProfile μ₀` is the
   unique travelling-wave solution of order $O(\sqrt{|\varepsilon|})$ (`‖U‖ ≤ M * |s|`). -/
theorem example_four_con3 {μ₀ : ℝ} (hμ₀ : exampleFourCritMu0 < |μ₀|)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let h := exampleFourDrive μ₀
    let υ := thmFourUpsilon exampleLambda exampleOmega examplePhase 1
    let abcd := thmFourCoeffs exampleGamma exampleLambda exampleOmega examplePhase 1 h
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    let q₁ := remarkTwoQ1 at_ bt ct dt; let q₂ := remarkTwoQ2 at_ bt ct dt
    (0 < σ * μ₀ →
      (fourCubicRoot1 at_ bt ct dt = (q₁ * remarkTwoY1 ct dt q₁, remarkTwoY1 ct dt q₁) ∧
        fourCubicRoot2 at_ bt ct dt = (q₁ * remarkTwoY2 ct dt q₁, remarkTwoY2 ct dt q₁) ∧
        fourCubicRoot3 at_ bt ct dt = (q₂ * remarkTwoY1 ct dt q₂, remarkTwoY1 ct dt q₂) ∧
        fourCubicRoot4 at_ bt ct dt = (q₂ * remarkTwoY2 ct dt q₂, remarkTwoY2 ct dt q₂) ∧
        planarCubicJacDet at_ bt ct dt (fourCubicRoot1 at_ bt ct dt) =
          11940227 / 54760000 - σ * (123 * Real.sqrt 11940227 / 547600) * μ₀ ∧
        planarCubicJacDet at_ bt ct dt (fourCubicRoot3 at_ bt ct dt) =
          11940227 / 54760000 + σ * (123 * Real.sqrt 11940227 / 547600) * μ₀ ∧
        (σ = 1 → (183347 / 100000 : ℝ) < q₁ ∧ q₁ < 183349 / 100000 ∧
          (-294154 / 1000000 : ℝ) < q₂ ∧ q₂ < -294152 / 1000000)) ∧
      ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U : Fin 5 → ℝ → PeriodicWiener 2,
        (∀ i : Fin 5, U i 0 = 0 ∧ Tendsto (U i) (𝓝[≠] 0) (𝓝 0)) ∧
        ∀ s : ℝ, s ≠ 0 → |s| < δ →
          let ε := σ * s ^ 2
          Function.Injective (fun i : Fin 5 ↦ U i s) ∧
          (∀ i : Fin 5,
            resFullOp exampleGamma exampleLambda exampleOmega examplePhase h (U i s) ε = 0 ∧
            IsTravellingWaveSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
              (ε • h) (U i s) ∧
            IsLatticeSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase (ε • h)
              (fun n t ↦ U i s (exampleOmega * t + examplePhase * n))) ∧
          ‖U 0 s‖ ≤ C * s ^ 2 ∧
          ‖U 0 s - ε • exampleFourSmallestProfile μ₀‖ ≤ C * s ^ 4 ∧
          (∀ i : Fin 5, i ≠ 0 → c * |s| ≤ ‖U i s‖ ∧ ‖U i s‖ ≤ C * |s|) ∧
          ‖U 1 s - (2 * s * remarkTwoY1 ct dt q₁) •
            (q₁ • PeriodicWiener.cosMode 2 1 one_ne_zero -
              PeriodicWiener.sinMode 2 1 one_ne_zero)‖ ≤ C * s ^ 2 ∧
          ‖U 2 s - (2 * s * remarkTwoY2 ct dt q₁) •
            (q₁ • PeriodicWiener.cosMode 2 1 one_ne_zero -
              PeriodicWiener.sinMode 2 1 one_ne_zero)‖ ≤ C * s ^ 2 ∧
          ‖U 3 s - (2 * s * remarkTwoY1 ct dt q₂) •
            (q₂ • PeriodicWiener.cosMode 2 1 one_ne_zero -
              PeriodicWiener.sinMode 2 1 one_ne_zero)‖ ≤ C * s ^ 2 ∧
          ‖U 4 s - (2 * s * remarkTwoY2 ct dt q₂) •
            (q₂ • PeriodicWiener.cosMode 2 1 one_ne_zero -
              PeriodicWiener.sinMode 2 1 one_ne_zero)‖ ≤ C * s ^ 2) ∧
    (σ * μ₀ ≤ 0 →
      (∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0)) ∧
      ∃ δ₀ > 0, ∃ C₀ > 0, ∃ U₀ : ℝ → PeriodicWiener 2,
        U₀ 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U₀ 0 ∧
        (∀ ε : ℝ, ε ≠ 0 → |ε| < δ₀ →
          resFullOp exampleGamma exampleLambda exampleOmega examplePhase h (U₀ ε) ε = 0 ∧
          IsTravellingWaveSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase
            (ε • h) (U₀ ε) ∧
          IsLatticeSolution (ε * exampleGamma) exampleLambda exampleOmega examplePhase (ε • h)
            (fun n t ↦ U₀ ε (exampleOmega * t + examplePhase * n)) ∧
          ‖U₀ ε‖ ≤ C₀ * |ε| ∧
          ‖U₀ ε - ε • exampleFourSmallestProfile μ₀‖ ≤ C₀ * ε ^ 2) ∧
        Tendsto U₀ (𝓝[≠] 0) (𝓝 0) ∧
        ∀ M > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ U : PeriodicWiener 2, ‖U‖ ≤ M * |s| →
          (IsTravellingWaveSolution ((σ * s ^ 2) * exampleGamma) exampleLambda exampleOmega
            examplePhase ((σ * s ^ 2) • h) U ↔ U = U₀ (σ * s ^ 2))) := by
  intro h υ abcd at_ bt ct dt q₁ q₂
  have hk₀ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hmode := exampleFourDrive_mode_zero μ₀ hk₀
  have hdet_pos := (exampleFour_discriminant_iff μ₀ hk₀).2.2.2.mpr hμ₀
  have hcon3 := (example_four_repaired_con3_holds μ₀ hk₀).2.2
  have hμ0_eq : muCoeff h 0 = μ₀ := (exampleFourDrive_coeffs μ₀).1
  have hυ_eq : υ = -296 / 123 := thmFourUpsilon_example hk₀
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hlin0 : PeriodicWiener.pairMode 2 1 exampleSimpleResonanceOne.k₀_ne_zero
      (((thmFourFirstOrderRoot exampleGamma exampleLambda exampleOmega examplePhase 1 h).1 : ℂ) +
        ((thmFourFirstOrderRoot exampleGamma exampleLambda exampleOmega examplePhase 1 h).2 : ℂ) *
          Complex.I) + resRightInvCLM exampleSimpleResonanceOne h =
      exampleFourSmallestProfile μ₀ := by
    rw [(exampleFour_bifQuadSum_and_firstOrderRoot μ₀ hk₀).2.2,
      show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 by simp,
      pairMode_zero_eq_zero, zero_add,
      resRightInvCLM_exampleFourDrive μ₀ hk₀ exampleSimpleResonanceOne]
  obtain ⟨hdich_pos, hdich_nonneg⟩ := remark_two_1_con3 exampleGamma exampleLambda exampleOmega
    examplePhase h exampleSimpleResonanceOne hmode hdet_pos hcon3 σ hσ
  refine ⟨fun hσμ_pos ↦ ?_, fun hσμ_le ↦ ?_⟩
  · have hdiv_neg : σ * muCoeff h 0 / υ < 0 := by rw [hμ0_eq, hυ_eq]; linarith
    obtain ⟨hpos1, hpos2, htr_lt, _⟩ :=
      thmFour_con3_signs exampleSimpleResonanceOne hcon3 hdet_pos hσ_ne
    obtain ⟨hct_ne, htr, _, hsqrt⟩ := exampleFour_norm_invariants μ₀ hk₀ hσ
    have hct0 : ct ≠ 0 := hct_ne
    have htr0 : at_ + dt = -(123 / 74) * σ * μ₀ := htr
    have hsqrt0 : Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct) = Real.sqrt 11940227 / 7400 := hsqrt
    have htrace_neg : at_ + dt < 0 := htr_lt.mpr hdiv_neg
    obtain ⟨hr1_q, hr2_q, hr3_q, hr4_q⟩ :=
      fourCubicRoots_eq_remarkTwo hpos1 hpos2 htrace_neg hct_ne
    obtain ⟨_, _, hw1_ne, _, hw3_ne, _, _, _, _, _, _, _, hroot1, _, hroot3, _, _⟩ :=
      fourCubicRoots_spec hpos1 hpos2 htrace_neg
    have hsq_num : (Real.sqrt 11940227) ^ 2 = 11940227 := Real.sq_sqrt (by norm_num)
    have hσμ_gt : Real.sqrt 11940227 / 12300 < σ * μ₀ := by
      have habs : |σ * μ₀| = |μ₀| := by
        rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
      have h1 := hμ₀; rwa [exampleFourCritMu0_def, ← habs, abs_of_pos hσμ_pos] at h1
    have hnum_q1 : -(ct * q₁ + dt) = (-(at_ + dt) - Real.sqrt 11940227 / 7400) / 2 := by
      dsimp only [q₁]; rw [remarkTwoQ1_def, hsqrt0]; field_simp [hct0]; ring
    have hnum_q2 : -(ct * q₂ + dt) = (-(at_ + dt) + Real.sqrt 11940227 / 7400) / 2 := by
      dsimp only [q₂]; rw [remarkTwoQ2_def, hsqrt0]; field_simp [hct0]; ring
    have hjac1 : planarCubicJacDet at_ bt ct dt (fourCubicRoot1 at_ bt ct dt) =
        11940227 / 54760000 - σ * (123 * Real.sqrt 11940227 / 547600) * μ₀ := by
      have hr2 : (fourCubicRoot1 at_ bt ct dt).1 ^ 2 + (fourCubicRoot1 at_ bt ct dt).2 ^ 2 =
          (-(at_ + dt) - Real.sqrt 11940227 / 7400) / 2 := by
        rw [hr1_q, slope_root_sq_sum (by rw [hnum_q1, htr0]; linarith), hnum_q1]
      rw [planarCubicJacDet_eq_of_root hw1_ne hroot1, hr2, htr0]
      linear_combination (1 / 54760000) * hsq_num
    have hjac3 : planarCubicJacDet at_ bt ct dt (fourCubicRoot3 at_ bt ct dt) =
        11940227 / 54760000 + σ * (123 * Real.sqrt 11940227 / 547600) * μ₀ := by
      have hr2 : (fourCubicRoot3 at_ bt ct dt).1 ^ 2 + (fourCubicRoot3 at_ bt ct dt).2 ^ 2 =
          (-(at_ + dt) + Real.sqrt 11940227 / 7400) / 2 := by
        rw [hr3_q, slope_root_sq_sum (by rw [hnum_q2, htr0]; linarith [Real.sqrt_nonneg 11940227]),
          hnum_q2]
      rw [planarCubicJacDet_eq_of_root hw3_ne hroot3, hr2, htr0]
      linear_combination (1 / 54760000) * hsq_num
    have hq_bds := (exampleFour_slopes_eq_and_bounds μ₀ hσ).2.2
    obtain ⟨δ, hδ, c, hc, C, hC, U₀, U₁, U₂, U₃, U₄, h00, h10, h20, h30, h40,
      ht0, ht1, ht2, ht3, ht4, hsol⟩ := hdich_pos hdiv_neg
    let U : Fin 5 → ℝ → PeriodicWiener 2 :=
      fun i ↦ match i with
        | ⟨0, _⟩ => U₀
        | ⟨1, _⟩ => U₁
        | ⟨2, _⟩ => U₂
        | ⟨3, _⟩ => U₃
        | ⟨4, _⟩ => U₄
    have hpm_slope : ∀ {w : ℝ × ℝ} {q y s : ℝ}, w = (q * y, y) →
        PeriodicWiener.pairMode 2 1 exampleSimpleResonanceOne.k₀_ne_zero
          (((s * w.1 : ℝ) : ℂ) + ((s * w.2 : ℝ) : ℂ) * Complex.I) =
        (2 * s * y) • (q • PeriodicWiener.cosMode 2 1 one_ne_zero -
          PeriodicWiener.sinMode 2 1 one_ne_zero) := fun hw ↦ by
      rw [hw, pairMode_pm_one_eq hk₀ exampleSimpleResonanceOne.k₀_ne_zero]
      refine PeriodicWiener.ext_apply fun z ↦ ?_
      simp only [PeriodicWiener.coe_sub, PeriodicWiener.coe_smul, Int.cast_one]; ring
    refine ⟨⟨hr1_q, hr2_q, hr3_q, hr4_q, hjac1, hjac3, hq_bds⟩, δ, hδ, c, hc, C, hC, U,
      fun i ↦ by fin_cases i <;> dsimp [U] <;> exact ⟨‹_›, ‹_›⟩, fun s hs0 hs ↦ ?_⟩
    obtain ⟨hf0, hf1, hf2, hf3, hf4, htw0, htw1, htw2, htw3, htw4, hl0, hl1, hl2, hl3, hl4,
      h0_sq, h0_as, h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi, h4_lo, h4_hi,
      h1_as, h2_as, h3_as, h4_as,
      hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ := hsol s hs0 hs
    rw [hlin0] at h0_as
    rw [hpm_slope hr1_q] at h1_as
    rw [hpm_slope hr2_q] at h2_as
    rw [hpm_slope hr3_q] at h3_as
    rw [hpm_slope hr4_q] at h4_as
    refine ⟨fun i j hij ↦ ?_,
      fun i ↦ by fin_cases i <;> dsimp [U] <;> exact ⟨‹_›, ‹_›, ‹_›⟩,
      h0_sq, h0_as,
      fun i hi ↦ by fin_cases i <;> [exact absurd rfl hi; exact ⟨h1_lo, h1_hi⟩;
        exact ⟨h2_lo, h2_hi⟩; exact ⟨h3_lo, h3_hi⟩; exact ⟨h4_lo, h4_hi⟩],
      h1_as, h2_as, h3_as, h4_as⟩
    fin_cases i <;> fin_cases j <;> dsimp [U] at hij <;>
      (first | rfl | exact False.elim (‹_ ≠ _› hij) | exact False.elim (‹_ ≠ _› hij.symm))
  · obtain ⟨hroot0, δ₀, hδ₀, C₀, hC₀, U₀, hU₀_0, hU₀_cd, hU₀_prop, hU₀_tend, huniq⟩ :=
      hdich_nonneg (by rw [hμ0_eq, thmFourUpsilon_example hk₀]; linarith)
    refine ⟨hroot0, δ₀, hδ₀, C₀, hC₀, U₀, hU₀_0, hU₀_cd, fun ε hε0 hε ↦ ?_, hU₀_tend, huniq⟩
    obtain ⟨hfull, htw, hlat, hbd, hasymp⟩ := hU₀_prop ε hε0 hε
    rw [hlin0] at hasymp
    exact ⟨hfull, htw, hlat, hbd, hasymp⟩

/-- Non-degenerate standing-assumption witness at $\mu_0 = 1$ and $\sigma = 1$ ($\varepsilon = s^2
> 0$) verifying that five pairwise distinct small resonant periodic travelling-wave and lattice
solutions exist strictly above the unscaled upper cutoff $\sqrt{11940227 / 74} / 1400 < 0.286922$.
-/
theorem erratum_example_four_mu0_2_five_solutions_at_one :
    let h := exampleFourDrive 1
    0 < exampleGamma ∧ 0 < exampleLambda ∧ 0 < exampleOmega ∧ examplePhase ≠ 0 ∧
      IsSimpleResonance exampleLambda exampleOmega examplePhase 1 ∧
      Real.sqrt (11940227 / 74) / 1400 < 286922 / 1000000 ∧
      Real.sqrt (11940227 / 74) / 1400 < |(1 : ℝ)| ∧
      ∃ δ > 0, ∃ U : Fin 5 → ℝ → PeriodicWiener 2,
        (∀ i : Fin 5, U i 0 = 0 ∧ Tendsto (U i) (𝓝[≠] 0) (𝓝 0)) ∧
        ∀ s : ℝ, s ≠ 0 → |s| < δ →
          Function.Injective (fun i : Fin 5 ↦ U i s) ∧
          ∀ i : Fin 5,
            resFullOp exampleGamma exampleLambda exampleOmega examplePhase h (U i s) (s ^ 2) = 0 ∧
            IsTravellingWaveSolution (s ^ 2 * exampleGamma) exampleLambda exampleOmega examplePhase
              ((s ^ 2) • h) (U i s) ∧
            IsLatticeSolution (s ^ 2 * exampleGamma) exampleLambda exampleOmega examplePhase
              ((s ^ 2) • h) (fun n t ↦ U i s (exampleOmega * t + examplePhase * n)) := by
  intro h
  have hcut : Real.sqrt (11940227 / 74) / 1400 < 286922 / 1000000 := by
    have hpos : 0 ≤ Real.sqrt (11940227 / 74) / 1400 := by positivity
    have hsq : (Real.sqrt (11940227 / 74) / 1400) ^ 2 < (286922 / 1000000 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hcrit_lt_one : exampleFourCritMu0 < |(1 : ℝ)| := by
    have hhi := (exampleFour_discriminant_iff 1 (Or.inl rfl)).1.2; rw [abs_one]; linarith
  obtain ⟨_, δ, hδ, _, _, _, _, U, hU0_tend, hsol⟩ :=
    (example_four_con3 hcrit_lt_one (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).1 (by norm_num)
  refine ⟨exampleGamma_pos, exampleLambda_pos, exampleOmega_pos, examplePhase_ne_zero,
    exampleSimpleResonanceOne, hcut, by rw [abs_one]; linarith,
    δ, hδ, U, hU0_tend, fun s hs0 hs ↦ ?_⟩
  obtain ⟨hinj, hprops, _⟩ := hsol s hs0 hs
  exact ⟨hinj, fun i ↦ by simpa [one_mul] using hprops i⟩

end ExampleFour

end Papers.arxiv_2401_14108
