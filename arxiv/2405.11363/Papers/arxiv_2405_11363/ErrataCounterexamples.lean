module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.FourierSobolev
public import Papers.arxiv_2405_11363.HeatEquation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formalization Notes Counterexamples

Compiling disproofs and counterexamples for all source discrepancies in K. Yu. Osipenko's
*Optimal recovery of linear operators from information of random functions*
(`main.tex`).

## Main declarations

* **Note 1 (linear variance bound $\mathbb{D} y_\xi \le \delta$ vs $\delta^2$)**:
  `Papers.arxiv_2405_11363.admissibleRandomL2FunsLinearVar`,
  `Papers.arxiv_2405_11363.admissibleRandomL2FunsLinearVar_def`,
  `Papers.arxiv_2405_11363.mem_admissibleRandomL2FunsLinearVar_iff`,
  `Papers.arxiv_2405_11363.sobolevMethodErrorSqLinearVar`,
  `Papers.arxiv_2405_11363.sobolevMethodErrorSqLinearVar_def`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorSqLinearVar`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorSqLinearVar_def`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorLinearVar`,
  `Papers.arxiv_2405_11363.sobolevOptimalRecoveryErrorLinearVar_def`,
  `Papers.arxiv_2405_11363.erratum1_linear_variance_bound_disproof`.
* **Note 2a (ratio monotonicity domain $[0, +\infty)$ vs $(0, +\infty)$)**:
  `Papers.arxiv_2405_11363.erratum2a_ratio_not_antitoneOn_Ici`,
  `Papers.arxiv_2405_11363.erratum2a_ratio_unbounded_near_zero`.
* **Note 2b (non-uniqueness of cutoff threshold $t_\delta$)**:
  `Papers.arxiv_2405_11363.erratum2b_nonunique_threshold`.
* **Note 3 (Section 3 missing $(2\pi)^{-1}$, wrong exponent, and $t^{r-k}$ sign)**:
  `Papers.arxiv_2405_11363.erratum3_cutoffObjective_formula_disproof`,
  `Papers.arxiv_2405_11363.erratum3_cutoff_threshold_disproof`,
  `Papers.arxiv_2405_11363.erratum3_optimal_error_formula_disproof`,
  `Papers.arxiv_2405_11363.erratum3_optimal_weight_sign_disproof`.
* **Note 4 (Section 4 missing $(2\pi)^{-1}$, missing factor $2$, and $t^r$ sign)**:
  `Papers.arxiv_2405_11363.paperHeatCutoffObjective`,
  `Papers.arxiv_2405_11363.paperHeatCutoffObjective_def`,
  `Papers.arxiv_2405_11363.paperHeatOptimalWeight`,
  `Papers.arxiv_2405_11363.paperHeatOptimalWeight_def`,
  `Papers.arxiv_2405_11363.erratum4_cutoffObjective_formula_disproof`,
  `Papers.arxiv_2405_11363.erratum4_optimal_weight_sign_disproof`,
  `Papers.arxiv_2405_11363.erratum4_optimal_error_formula_disproof`.

## Source correspondence

Read against `main.tex`:

* **Erratum 1** (lines 72, 423, 471): `admissibleRandomL2FunsLinearVar`,
  `sobolevMethodErrorSqLinearVar`, `sobolevOptimalRecoveryErrorSqLinearVar`,
  `sobolevOptimalRecoveryErrorLinearVar`, `erratum1_linear_variance_bound_disproof`.
* **Erratum 2a** (line 92): `erratum2a_ratio_not_antitoneOn_Ici`,
  `erratum2a_ratio_unbounded_near_zero`.
* **Erratum 2b** (line 97, relative to `\eqref{fs}` and `\label{T1}`):
  `erratum2b_nonunique_threshold`.
* **Erratum 3** (lines 438, 441, 443, 449, 453):
  `erratum3_cutoffObjective_formula_disproof`, `erratum3_cutoff_threshold_disproof`,
  `erratum3_optimal_error_formula_disproof`, `erratum3_optimal_weight_sign_disproof`.
* **Erratum 4** (lines 465, 485, 487–488, 495, 497): `paperHeatCutoffObjective`,
  `paperHeatOptimalWeight`, `erratum4_cutoffObjective_formula_disproof`,
  `erratum4_optimal_weight_sign_disproof`, `erratum4_optimal_error_formula_disproof`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem volume_Icc_ne_top (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private theorem exp_one_gt_seven_thirds : (7 / 3 : ℝ) < Real.exp 1 := by
  have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
  have hpow : (4 / 3 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1 3
  have hexp : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith [show (7 / 3 : ℝ) < (4 / 3 : ℝ) ^ 3 by norm_num, hpow, hexp]

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv : (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    have hneg : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [hneg]
    linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  have hexp : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith

private theorem exp_sixteen_div_twentyfive_lt_nine_fourths :
    Real.exp (16 / 25 : ℝ) < 9 / 4 := by
  have h1 : (17 / 25 : ℝ) ≤ Real.exp (-8 / 25 : ℝ) := by
    linarith [Real.add_one_le_exp (-8 / 25 : ℝ)]
  have h2 : Real.exp (8 / 25 : ℝ) ≤ 25 / 17 := by
    have hinv : (Real.exp (-8 / 25 : ℝ))⁻¹ ≤ (17 / 25 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    have hneg : Real.exp (8 / 25 : ℝ) = (Real.exp (-8 / 25 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [hneg]
    linarith [show (17 / 25 : ℝ)⁻¹ = 25 / 17 by norm_num]
  have hsq : (Real.exp (8 / 25 : ℝ)) ^ 2 ≤ (25 / 17 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  have hexp : (Real.exp (8 / 25 : ℝ)) ^ 2 = Real.exp (16 / 25 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith [show (25 / 17 : ℝ) ^ 2 < 9 / 4 by norm_num, hsq, hexp]

private theorem integral_mul_exp_neg_sq (s : ℝ) :
    ∫ t in (0 : ℝ)..s, t * Real.exp (-(t ^ 2)) = (1 - Real.exp (-(s ^ 2))) / 2 := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-(t ^ 2))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt F (t * Real.exp (-(t ^ 2))) t := by
    intro t _
    have hsq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).fun_neg
    have hcomp := (hsq.exp).const_mul (-(1 / 2 : ℝ))
    refine hcomp.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-(t ^ 2))) volume 0 s :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-(t ^ 2))).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  norm_num
  ring

end Helpers

section Erratum1

/-- Admissible random $L_2(\mathbb{R})$ observations under the literal source typo
$\mathbb{D} y_\xi(\cdot) \le \delta$ (`main.tex` lines 72, 423, 471), replacing
`ENNReal.ofReal (δ ^ 2)` by `ENNReal.ofReal δ`. -/
def admissibleRandomL2FunsLinearVar (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) :
    Set RandomL2Fun :=
  {y |
    (∀ᵐ t ∂volume, Integrable (fun ω ↦ y.eval ω t) y.prob ∧
      (∫ ω, y.eval ω t ∂y.prob) = (x : ℝ → ℂ) t) ∧
    (∀ᵐ t ∂volume, (∫⁻ ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob) ≤
      ENNReal.ofReal δ) ∧
    (∀ p : Lp ℂ 2 (volume : Measure ℝ),
      Integrable (fun ω ↦ ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) y.prob ∧
      (∫ ω, ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume ∂y.prob) =
        ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) ∧
    ((∫⁻ ω, ∫⁻ t : ℝ, ‖y.eval ω t‖ₑ ^ 2 ∂volume ∂y.prob) =
      ∫⁻ t : ℝ, ∫⁻ ω, ‖y.eval ω t‖ₑ ^ 2 ∂y.prob ∂volume)}

/-- Definitional unfolding of `admissibleRandomL2FunsLinearVar`. -/
theorem admissibleRandomL2FunsLinearVar_def (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) :
    admissibleRandomL2FunsLinearVar x δ =
      {y |
        (∀ᵐ t ∂volume, Integrable (fun ω ↦ y.eval ω t) y.prob ∧
          (∫ ω, y.eval ω t ∂y.prob) = (x : ℝ → ℂ) t) ∧
        (∀ᵐ t ∂volume, (∫⁻ ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob) ≤
          ENNReal.ofReal δ) ∧
        (∀ p : Lp ℂ 2 (volume : Measure ℝ),
          Integrable (fun ω ↦ ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) y.prob ∧
          (∫ ω, ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume ∂y.prob) =
            ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) ∧
        ((∫⁻ ω, ∫⁻ t : ℝ, ‖y.eval ω t‖ₑ ^ 2 ∂volume ∂y.prob) =
          ∫⁻ t : ℝ, ∫⁻ ω, ‖y.eval ω t‖ₑ ^ 2 ∂y.prob ∂volume)} := rfl

/-- Membership characterization for `admissibleRandomL2FunsLinearVar`. -/
@[simp, grind =] theorem mem_admissibleRandomL2FunsLinearVar_iff
    (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) (y : RandomL2Fun) :
    y ∈ admissibleRandomL2FunsLinearVar x δ ↔
      (∀ᵐ t ∂volume, Integrable (fun ω ↦ y.eval ω t) y.prob ∧
        (∫ ω, y.eval ω t ∂y.prob) = (x : ℝ → ℂ) t) ∧
      (∀ᵐ t ∂volume, (∫⁻ ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob) ≤
        ENNReal.ofReal δ) ∧
      (∀ p : Lp ℂ 2 (volume : Measure ℝ),
        Integrable (fun ω ↦ ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) y.prob ∧
        (∫ ω, ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume ∂y.prob) =
          ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) ∧
      ((∫⁻ ω, ∫⁻ t : ℝ, ‖y.eval ω t‖ₑ ^ 2 ∂volume ∂y.prob) =
        ∫⁻ t : ℝ, ∫⁻ ω, ‖y.eval ω t‖ₑ ^ 2 ∂y.prob ∂volume) := Iff.rfl

/-- Squared recovery error in `ℝ≥0∞` for Sobolev derivative recovery under the linear variance
bound `admissibleRandomL2FunsLinearVar`. -/
def sobolevMethodErrorSqLinearVar (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ⨆ (x : sobolevBallW2 r) (y : admissibleRandomL2FunsLinearVar (fourierL2 x.1) δ),
    ∫⁻ ω : y.1.Ω, ‖sobolevDerivLp k x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob

/-- Definitional unfolding of `sobolevMethodErrorSqLinearVar`. -/
theorem sobolevMethodErrorSqLinearVar_def (k r : ℕ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevMethodErrorSqLinearVar k r δ φ =
      ⨆ (x : sobolevBallW2 r) (y : admissibleRandomL2FunsLinearVar (fourierL2 x.1) δ),
        ∫⁻ ω : y.1.Ω, ‖sobolevDerivLp k x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob := rfl

/-- Squared optimal recovery error in `ℝ≥0∞` for Sobolev derivative recovery under the linear
variance bound `admissibleRandomL2FunsLinearVar`. -/
def sobolevOptimalRecoveryErrorSqLinearVar (k r : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
    sobolevMethodErrorSqLinearVar k r δ φ

/-- Definitional unfolding of `sobolevOptimalRecoveryErrorSqLinearVar`. -/
theorem sobolevOptimalRecoveryErrorSqLinearVar_def (k r : ℕ) (δ : ℝ) :
    sobolevOptimalRecoveryErrorSqLinearVar k r δ =
      ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
        sobolevMethodErrorSqLinearVar k r δ φ := rfl

/-- Real-valued optimal recovery error for Sobolev derivative recovery under the linear variance
bound `admissibleRandomL2FunsLinearVar`. -/
def sobolevOptimalRecoveryErrorLinearVar (k r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (sobolevOptimalRecoveryErrorSqLinearVar k r δ).toReal

/-- Definitional unfolding of `sobolevOptimalRecoveryErrorLinearVar`. -/
theorem sobolevOptimalRecoveryErrorLinearVar_def (k r : ℕ) (δ : ℝ) :
    sobolevOptimalRecoveryErrorLinearVar k r δ =
      Real.sqrt (sobolevOptimalRecoveryErrorSqLinearVar k r δ).toReal := rfl

/-- Disproof of Erratum 1 (`main.tex` lines 72, 423, 471): under the literal variance bound
$\mathbb{D} y_\xi \le \delta$, at `k = 0`, `r = 1`, `δ = 4` the optimal recovery error equals the
quadratic-variance formula at `δ = 2` and is strictly smaller than (hence distinct from) the
formula evaluated at `δ = 4`. -/
theorem erratum1_linear_variance_bound_disproof :
    sobolevOptimalRecoveryErrorLinearVar 0 1 4 = derivOptimalErrorFormula 0 1 2 ∧
      sobolevOptimalRecoveryErrorLinearVar 0 1 4 < derivOptimalErrorFormula 0 1 4 ∧
      sobolevOptimalRecoveryErrorLinearVar 0 1 4 ≠ derivOptimalErrorFormula 0 1 4 := by
  have hadm : ∀ z : Lp ℂ 2 (volume : Measure ℝ), ∀ y : RandomL2Fun,
      y ∈ admissibleRandomL2FunsLinearVar z 4 ↔ y ∈ admissibleRandomL2Funs z 2 := fun z y ↦ by
    rw [mem_admissibleRandomL2FunsLinearVar_iff, mem_admissibleRandomL2Funs_iff,
      show (4 : ℝ) = 2 ^ 2 by norm_num]
  have hmeth : ∀ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
      sobolevMethodErrorSqLinearVar 0 1 4 φ = sobolevMethodErrorSq 0 1 2 φ := fun φ ↦ by
    rw [sobolevMethodErrorSqLinearVar_def, sobolevMethodErrorSq_def]
    refine iSup_congr fun x ↦ le_antisymm ?_ ?_
    · refine iSup_le fun y ↦ ?_
      exact le_iSup_of_le ⟨y.1, (hadm (fourierL2 x.1) y.1).mp y.2⟩ le_rfl
    · refine iSup_le fun y ↦ ?_
      exact le_iSup_of_le ⟨y.1, (hadm (fourierL2 x.1) y.1).mpr y.2⟩ le_rfl
  have hopt_sq : sobolevOptimalRecoveryErrorSqLinearVar 0 1 4 =
      sobolevOptimalRecoveryErrorSq 0 1 2 := by
    rw [sobolevOptimalRecoveryErrorSqLinearVar_def, sobolevOptimalRecoveryErrorSq_def]
    exact iInf_congr hmeth
  have hopt : sobolevOptimalRecoveryErrorLinearVar 0 1 4 = sobolevOptimalRecoveryError 0 1 2 := by
    rw [sobolevOptimalRecoveryErrorLinearVar_def, sobolevOptimalRecoveryError_def, hopt_sq]
  obtain ⟨hE2, _⟩ :=
    derivative_optimalRecovery_theorem (by omega : 0 < 1) (by norm_num : (0 : ℝ) < 2)
  have h_eq : sobolevOptimalRecoveryErrorLinearVar 0 1 4 = derivOptimalErrorFormula 0 1 2 :=
    hopt.trans hE2
  have h_lt : derivOptimalErrorFormula 0 1 2 < derivOptimalErrorFormula 0 1 4 := by
    rw [derivOptimalErrorFormula_def, derivOptimalErrorFormula_def]
    have hfront : 0 < ((2 * 1 + 1 : ℕ) : ℝ) ^ (((2 * 0 + 1 : ℕ) : ℝ) /
        (2 * ((2 * 1 + 1 : ℕ) : ℝ))) / Real.sqrt (2 * 0 + 1 : ℕ) := by positivity
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ?_ ?_ ?_) hfront
    · positivity
    · have hbase2 : (2 : ℝ) ^ 2 / Real.pi * ((1 - 0 : ℕ) : ℝ) / ((1 + 0 + 1 : ℕ) : ℝ) =
          2 / Real.pi := by norm_num; ring
      have hbase4 : (4 : ℝ) ^ 2 / Real.pi * ((1 - 0 : ℕ) : ℝ) / ((1 + 0 + 1 : ℕ) : ℝ) =
          8 / Real.pi := by norm_num; ring
      rw [hbase2, hbase4]
      exact div_lt_div_of_pos_right (by norm_num) Real.pi_pos
    · norm_num
  exact ⟨h_eq, h_eq ▸ h_lt, (h_eq ▸ h_lt).ne⟩

end Erratum1

section Erratum2a

/-- Disproof of Erratum 2a (`main.tex` line 92): neither the Section 3 ratio
`‖derivMultiplierMu 0 t‖ / √(sobolevWeightNu 1 t)` nor the Section 4 ratio
`‖heatMultiplierMu 1 t‖ / √(heatWeightNu 1 t)` is antitone on `Set.Ici 0 = [0, +∞)`,
because `ν(0) = 0` sends the ratio to `0` at `t = 0` while it is strictly positive at `t = 1`. -/
theorem erratum2a_ratio_not_antitoneOn_Ici :
    ¬ AntitoneOn (fun t ↦ ‖derivMultiplierMu 0 t‖ / Real.sqrt (sobolevWeightNu 1 t))
        (Set.Ici 0) ∧
      ¬ AntitoneOn (fun t ↦ ‖heatMultiplierMu 1 t‖ / Real.sqrt (heatWeightNu 1 t))
        (Set.Ici 0) := by
  constructor
  · intro hanti
    have hle := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      zero_le_one
    dsimp only at hle
    have h0 : ‖derivMultiplierMu 0 0‖ / Real.sqrt (sobolevWeightNu 1 0) = 0 := by
      rw [sobolevWeightNu_def]
      simp
    have h1 : ‖derivMultiplierMu 0 1‖ / Real.sqrt (sobolevWeightNu 1 1) = 1 := by
      rw [deriv_ratio_eq (by omega : 0 ≤ 1) one_ne_zero]
      norm_num
    linarith
  · intro hanti
    have hle := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      zero_le_one
    dsimp only at hle
    have h0 : ‖heatMultiplierMu 1 0‖ / Real.sqrt (heatWeightNu 1 0) = 0 := by
      rw [heatWeightNu_def]
      simp
    have h1_pos : 0 < ‖heatMultiplierMu 1 1‖ / Real.sqrt (heatWeightNu 1 1) := by
      rw [heatMultiplierMu_def, heatWeightNu_def]
      have hexp : Complex.exp (-((1 ^ 2 * (1 : ℝ) : ℝ) : ℂ)) = ((Real.exp (-1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]
        norm_num
      rw [hexp, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      positivity
    linarith

/-- Disproof of Erratum 2a (`main.tex` line 92): the Section 3 ratio
`‖derivMultiplierMu 0 t‖ / √(sobolevWeightNu 1 t) = t⁻¹` is unbounded above on `Set.Ioi 0`,
so no finite reassignment at `t = 0` can make it antitone on `[0, +∞)`. -/
theorem erratum2a_ratio_unbounded_near_zero :
    ¬ BddAbove
        ((fun t ↦ ‖derivMultiplierMu 0 t‖ / Real.sqrt (sobolevWeightNu 1 t)) '' Set.Ioi 0) := by
  rintro ⟨M, hM⟩
  let t : ℝ := (max M 0 + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have hmem : ‖derivMultiplierMu 0 t‖ / Real.sqrt (sobolevWeightNu 1 t) ∈
      (fun t ↦ ‖derivMultiplierMu 0 t‖ / Real.sqrt (sobolevWeightNu 1 t)) '' Set.Ioi 0 :=
    ⟨t, ht_pos, rfl⟩
  have hle : ‖derivMultiplierMu 0 t‖ / Real.sqrt (sobolevWeightNu 1 t) ≤ M := hM hmem
  rw [deriv_ratio_eq (by omega : 0 ≤ 1) ht_pos.ne', abs_of_pos ht_pos, pow_one] at hle
  have htinv : t⁻¹ = max M 0 + 1 := inv_inv _
  linarith [le_max_left M 0]

end Erratum2a

section Erratum2b

private def plateauReal (u : ℝ) : ℝ :=
  if u ≤ 1 then 2 - u else if u ≤ 2 then 1 else 2 / u

private theorem continuous_plateauReal : Continuous plateauReal := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_ge u 2 with hu2 | hu2
  · have hev : plateauReal =ᶠ[𝓝 u] fun x : ℝ ↦ max (2 - x) 1 := by
      filter_upwards [Iio_mem_nhds hu2] with x (hx : x < 2)
      dsimp [plateauReal]
      split_ifs with h1 h2
      · exact (max_eq_left (by linarith)).symm
      · exact (max_eq_right (by linarith)).symm
      · exact (h2 hx.le).elim
    exact ((continuous_const.sub continuous_id).max continuous_const).continuousAt.congr hev.symm
  · have hu1 : 1 < u := by linarith
    have hev : plateauReal =ᶠ[𝓝 u] fun x : ℝ ↦ min 1 (2 / x) := by
      filter_upwards [Ioi_mem_nhds hu1] with x (hx : 1 < x)
      dsimp [plateauReal]
      split_ifs with h1 h2
      · exact (not_le_of_gt hx h1).elim
      · have hdiv : 1 ≤ 2 / x := (one_le_div (by linarith)).mpr h2
        exact (min_eq_left hdiv).symm
      · have hdiv : 2 / x ≤ 1 := (div_le_one (by linarith)).mpr (not_le.mp h2).le
        exact (min_eq_right hdiv).symm
    have hcont_at : ContinuousAt (fun x : ℝ ↦ min 1 (2 / x)) u :=
      continuousAt_const.min (continuousAt_const.div continuousAt_id (by linarith))
    exact hcont_at.congr hev.symm

private theorem plateauReal_pos (u : ℝ) : 0 < plateauReal u := by
  dsimp [plateauReal]
  split_ifs with h1 h2
  · linarith
  · norm_num
  · exact div_pos two_pos (by linarith [not_le.mp h2])

private theorem plateauReal_antitoneOn : AntitoneOn plateauReal (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only [plateauReal]
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  by_cases ha1 : a ≤ 1
  · simp only [ha1, ↓reduceIte]
    by_cases hb1 : b ≤ 1
    · simp only [hb1, ↓reduceIte]; linarith
    · simp only [hb1, ↓reduceIte]
      by_cases hb2 : b ≤ 2
      · simp only [hb2, ↓reduceIte]; linarith
      · simp only [hb2, ↓reduceIte]
        have hdiv : 2 / b ≤ 1 := (div_le_one hb0).mpr (not_le.mp hb2).le
        linarith
  · have hb1 : ¬ b ≤ 1 := fun h ↦ ha1 (hab.trans h)
    simp only [ha1, hb1, ↓reduceIte]
    by_cases ha2 : a ≤ 2
    · simp only [ha2, ↓reduceIte]
      by_cases hb2 : b ≤ 2
      · simp only [hb2, ↓reduceIte]; exact le_rfl
      · simp only [hb2, ↓reduceIte]
        exact (div_le_one hb0).mpr (not_le.mp hb2).le
    · have hb2 : ¬ b ≤ 2 := fun h ↦ ha2 (hab.trans h)
      simp only [ha2, hb2, ↓reduceIte]
      exact div_le_div_of_nonneg_left zero_le_two ha0 hab

private theorem setIntegral_one_sub_abs_Icc_one :
    ∫ t in Set.Icc (-1 : ℝ) 1, (1 - |t|) = 1 := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) - |t|) := continuous_const.sub continuous_abs
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hneg : ∫ t in (-1 : ℝ)..0, (1 - |t|) = ∫ t in (0 : ℝ)..1, (1 - |t|) := by
    have hev : (fun t : ℝ ↦ (1 : ℝ) - |t|) = fun t : ℝ ↦ 1 - |-t| := by ext t; simp [abs_neg]
    conv_lhs => rw [hev]
    simpa only [neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ (1 : ℝ) - |t|) (a := -1) (b := 0))
  have hpos : ∫ t in (0 : ℝ)..1, (1 - |t|) = ∫ t in (0 : ℝ)..1, (1 - t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [abs_of_nonneg ht.1]
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    have hlin : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hlin,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  rw [hneg, hpos, hint]
  norm_num

/-- Disproof of Erratum 2b (`main.tex` line 97): even when all Section 2 regularity, symmetry,
positivity, ratio-monotonicity, and divergence hypotheses of `optimalRecovery_theorem` hold, a
flat plateau in `t ↦ ‖μ t‖ / √(ν t)` produces a whole interval `Set.Icc 1 2` of solutions to
`cutoffObjective μ ν s = (δ ^ 2)⁻¹`, refuting uniqueness `∃! t_δ`. -/
theorem erratum2b_nonunique_threshold :
    let ν : ℝ → ℝ := fun _ ↦ 1
    let μ : ℝ → ℂ := fun t ↦
      ((if |t| ≤ 1 then 2 - |t| else if |t| ≤ 2 then 1 else 2 / |t| : ℝ) : ℂ)
    let δ : ℝ := 1
    Continuous ν ∧ (∀ᵐ t ∂volume, 0 < ν t) ∧ Function.Even ν ∧
      Continuous μ ∧ (∀ᵐ t ∂volume, 0 < ‖μ t‖) ∧ Function.Even (fun t ↦ ‖μ t‖) ∧
      AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0) ∧
      Tendsto (cutoffObjective μ ν) atTop atTop ∧ 0 < δ ∧
      (∀ s ∈ Set.Icc (1 : ℝ) 2, 0 < s ∧ cutoffObjective μ ν s = (δ ^ 2)⁻¹) ∧
      ¬ (∃! t_δ : ℝ, 0 < t_δ ∧ cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) := by
  let ν : ℝ → ℝ := fun _ ↦ 1
  let μ : ℝ → ℂ := fun t ↦
    ((if |t| ≤ 1 then 2 - |t| else if |t| ≤ 2 then 1 else 2 / |t| : ℝ) : ℂ)
  let δ : ℝ := 1
  have hμ_eq : ∀ t : ℝ, μ t = (plateauReal |t| : ℂ) := fun _ ↦ rfl
  have hμ_norm : ∀ t : ℝ, ‖μ t‖ = plateauReal |t| := fun t ↦ by
    rw [hμ_eq, Complex.norm_real, Real.norm_of_nonneg (plateauReal_pos |t|).le]
  have hν_cont : Continuous ν := continuous_const
  have hν_pos : ∀ᵐ t ∂volume, 0 < ν t := .of_forall fun _ ↦ zero_lt_one
  have hν_even : Function.Even ν := fun _ ↦ rfl
  have hμ_cont : Continuous μ := by
    have heq : μ = fun t : ℝ ↦ (plateauReal |t| : ℂ) := funext hμ_eq
    rw [heq]
    exact Complex.continuous_ofReal.comp (continuous_plateauReal.comp continuous_abs)
  have hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖ := .of_forall fun t ↦ by
    rw [hμ_norm]; exact plateauReal_pos |t|
  have hμ_even : Function.Even (fun t ↦ ‖μ t‖) := fun t ↦ by
    simp only [hμ_norm, abs_neg]
  have hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0) := by
    intro a ha b hb hab
    dsimp only
    have ha_pos : 0 < a := ha
    have hb_pos : 0 < b := hb
    rw [Real.sqrt_one, div_one, div_one, hμ_norm, hμ_norm, abs_of_pos ha_pos, abs_of_pos hb_pos]
    exact plateauReal_antitoneOn ha hb hab
  have htend : Tendsto (cutoffObjective μ ν) atTop atTop := by
    have hbound : ∀ᶠ s in atTop, s - 2 ≤ cutoffObjective μ ν s := by
      refine eventually_atTop.mpr ⟨2, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := by linarith
      have hμs : ‖μ s‖ = 2 / s := by
        rw [hμ_norm, abs_of_pos hs_pos]
        dsimp [plateauReal]
        by_cases hs2 : s = 2
        · subst hs2; norm_num
        · have hs1 : ¬ s ≤ 1 := by linarith
          have hs2' : ¬ s ≤ 2 := not_le_of_gt (lt_of_le_of_ne hs (Ne.symm hs2))
          simp only [hs1, hs2', ↓reduceIte]
      have hnonneg : ∀ t ∈ Set.Icc (-s) s, 0 ≤ cutoffIntegrand μ ν s t := by
        intro t ht
        rw [cutoffIntegrand_def]
        dsimp only [ν]
        rw [Real.sqrt_one, div_one, mul_one]
        have hle : ‖μ s‖ ≤ ‖μ t‖ := by
          rcases eq_or_ne t 0 with rfl | ht0
          · rw [hμs, hμ_norm, abs_zero]; dsimp [plateauReal]
            simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, sub_zero]
            have : 2 / s ≤ 1 := (div_le_one hs_pos).mpr hs
            linarith
          · have hratio := hratio_anti (abs_pos.mpr ht0) hs_pos (abs_le.mpr ht)
            dsimp only [ν] at hratio
            simpa [Real.sqrt_one, hμ_norm, abs_neg] using hratio
        have hmul : 1 ≤ 1 / ‖μ s‖ * ‖μ t‖ := by
          have hμs_pos : 0 < ‖μ s‖ := by rw [hμs]; positivity
          rw [one_div, ← div_eq_inv_mul, one_le_div hμs_pos]
          exact hle
        linarith
      have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-s) s :=
        Set.Icc_subset_Icc (by linarith) (by linarith)
      have hmono : ∫ t in Set.Icc (-1 : ℝ) 1, cutoffIntegrand μ ν s t ≤
          cutoffObjective μ ν s := by
        rw [cutoffObjective_def]
        exact setIntegral_mono_set
          (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s (-s) s)
          ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hnonneg))
          (.of_forall hsub)
      have hconst_le : ∫ _ in Set.Icc (-1 : ℝ) 1, (s / 2 - 1) ≤
          ∫ t in Set.Icc (-1 : ℝ) 1, cutoffIntegrand μ ν s t := by
        refine setIntegral_mono_on (integrableOn_const (hs := volume_Icc_ne_top (-1) 1))
          (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s (-1) 1) measurableSet_Icc
          fun t ht ↦ ?_
        rw [cutoffIntegrand_def]
        dsimp only [ν]
        rw [Real.sqrt_one, div_one, mul_one, hμs, hμ_norm]
        have ht1 : 1 ≤ plateauReal |t| := by
          dsimp [plateauReal]
          simp only [abs_le.mpr ht, ↓reduceIte]
          linarith [abs_le.mpr ht]
        have hinv : 1 / (2 / s) = s / 2 := one_div_div 2 s
        rw [hinv]
        nlinarith [show 0 ≤ s / 2 by linarith]
      have hvol : ∫ _ in Set.Icc (-1 : ℝ) 1, (s / 2 - 1) = s - 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]
        ring
      exact hvol.symm.trans_le (hconst_le.trans hmono)
    exact tendsto_atTop_mono' atTop hbound
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
  have hplateau : ∀ s ∈ Set.Icc (1 : ℝ) 2, 0 < s ∧ cutoffObjective μ ν s = (δ ^ 2)⁻¹ := by
    intro s hs
    refine ⟨by linarith [hs.1], ?_⟩
    have hμs : ‖μ s‖ = 1 := by
      rw [hμ_norm, abs_of_nonneg (by linarith [hs.1])]
      dsimp [plateauReal]
      by_cases hs1 : s ≤ 1
      · have hs_eq : s = 1 := le_antisymm hs1 hs.1
        subst hs_eq; norm_num
      · simp only [hs1, hs.2, ↓reduceIte]
    have heq_on : Set.EqOn (cutoffIntegrand μ ν s)
        ((Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ 1 - |u|)) (Set.Icc (-s) s) := by
      intro t ht
      rw [cutoffIntegrand_def]
      dsimp only [ν]
      rw [Real.sqrt_one, hμs, div_one, div_one, one_mul, mul_one, hμ_norm]
      by_cases ht1 : t ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem ht1]
        dsimp [plateauReal]
        simp only [abs_le.mpr ht1, ↓reduceIte]
        ring
      · rw [Set.indicator_of_notMem ht1]
        have habs1 : ¬ |t| ≤ 1 := fun h ↦ ht1 (abs_le.mp h)
        have habs2 : |t| ≤ 2 := (abs_le.mpr ht).trans hs.2
        dsimp [plateauReal]
        simp only [habs1, habs2, ↓reduceIte, sub_self]
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-s) s :=
      Set.Icc_subset_Icc (by linarith [hs.1]) hs.1
    rw [cutoffObjective_def, setIntegral_congr_fun measurableSet_Icc heq_on,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_one_sub_abs_Icc_one]
    simp [δ]
  have hnot_uniq : ¬ (∃! t_δ : ℝ, 0 < t_δ ∧ cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) := by
    rintro ⟨t, _, huniq⟩
    have ht1 : (1 : ℝ) = t := huniq 1 (hplateau 1 (by norm_num))
    have ht2 : (2 : ℝ) = t := huniq 2 (hplateau 2 (by norm_num))
    linarith
  exact ⟨hν_cont, hν_pos, hν_even, hμ_cont, hμ_pos, hμ_even, hratio_anti, htend,
    zero_lt_one, hplateau, hnot_uniq⟩

end Erratum2b

section Erratum3

/-- Disproof of Erratum 3 (`main.tex` lines 438, 441): at `k = 0, r = 1, s = 1`, the true
cutoff objective `(6π)⁻¹` is strictly less than (hence distinct from) the paper's printed value
`2 * 1 ^ 3 * 1 / (3 * 2) = 1 / 3`. -/
theorem erratum3_cutoffObjective_formula_disproof :
    cutoffObjective (derivMultiplierMu 0) (sobolevWeightNu 1) 1 < (1 / 3 : ℝ) ∧
      cutoffObjective (derivMultiplierMu 0) (sobolevWeightNu 1) 1 ≠ (1 / 3 : ℝ) := by
  rw [cutoffObjective_deriv_eq (by omega : 0 < 1) zero_le_one, derivCutoffObjective_def]
  have hval : Real.pi⁻¹ * (((1 - 0 : ℕ) : ℝ) / (((2 * 1 + 1 : ℕ) : ℝ) * ((1 + 0 + 1 : ℕ) : ℝ))) *
      (1 : ℝ) ^ (2 * 1 + 1) = (6 * Real.pi)⁻¹ := by
    norm_num
  have hlt : (6 * Real.pi)⁻¹ < (1 / 3 : ℝ) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  rw [hval]
  exact ⟨hlt, hlt.ne⟩

/-- Disproof of Erratum 3 (`main.tex` line 443): evaluating `cutoffObjective` at the paper's
printed threshold `t_δ_paper = 3 ^ (1 / 3 : ℝ)` (for `k = 0, r = 1, δ = 1`) yields `(2π)⁻¹ < 1`,
not `δ⁻² = 1`. -/
theorem erratum3_cutoff_threshold_disproof :
    cutoffObjective (derivMultiplierMu 0) (sobolevWeightNu 1) ((3 : ℝ) ^ (1 / 3 : ℝ)) < 1 ∧
      cutoffObjective (derivMultiplierMu 0) (sobolevWeightNu 1) ((3 : ℝ) ^ (1 / 3 : ℝ)) ≠ 1 := by
  rw [cutoffObjective_deriv_eq (by omega : 0 < 1) (Real.rpow_nonneg (by norm_num) _),
    derivCutoffObjective_def]
  have hpow : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (2 * 1 + 1) = 3 := by
    rw [show 2 * 1 + 1 = 3 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hval : Real.pi⁻¹ * (((1 - 0 : ℕ) : ℝ) / (((2 * 1 + 1 : ℕ) : ℝ) * ((1 + 0 + 1 : ℕ) : ℝ))) *
      ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (2 * 1 + 1) = (2 * Real.pi)⁻¹ := by
    rw [hpow]
    norm_num
    ring
  have hlt : (2 * Real.pi)⁻¹ < 1 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact inv_lt_one_of_one_lt₀ (by linarith)
  rw [hval]
  exact ⟨hlt, hlt.ne⟩

/-- Disproof of Erratum 3 (`main.tex` line 449): at `k = 0, r = 1`, the true optimal recovery
error at `δ = 1` is strictly less than the paper's printed `3 ^ (1 / 6 : ℝ)`, and the scaling
ratio `E(δ = 2) / E(δ = 1)` equals `2 ^ (2 / 3 : ℝ)` rather than `2 ^ (1 / 3 : ℝ)`. -/
theorem erratum3_optimal_error_formula_disproof :
    sobolevOptimalRecoveryError 0 1 1 < (3 : ℝ) ^ (1 / 6 : ℝ) ∧
      sobolevOptimalRecoveryError 0 1 2 / sobolevOptimalRecoveryError 0 1 1 =
        (2 : ℝ) ^ (2 / 3 : ℝ) ∧
      (2 : ℝ) ^ (2 / 3 : ℝ) ≠ (2 : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨hE1, _⟩ :=
    derivative_optimalRecovery_theorem (by omega : 0 < 1) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨hE2, _⟩ :=
    derivative_optimalRecovery_theorem (by omega : 0 < 1) (by norm_num : (0 : ℝ) < 2)
  rw [hE1, hE2, derivOptimalErrorFormula_def, derivOptimalErrorFormula_def]
  have hc : ((2 * 1 + 1 : ℕ) : ℝ) ^ (((2 * 0 + 1 : ℕ) : ℝ) /
      (2 * ((2 * 1 + 1 : ℕ) : ℝ))) / Real.sqrt (2 * 0 + 1 : ℕ) = (3 : ℝ) ^ (1 / 6 : ℝ) := by
    norm_num
  have hb1 : (1 : ℝ) ^ 2 / Real.pi * ((1 - 0 : ℕ) : ℝ) / ((1 + 0 + 1 : ℕ) : ℝ) =
      (2 * Real.pi)⁻¹ := by
    norm_num; ring
  have hb2 : (2 : ℝ) ^ 2 / Real.pi * ((1 - 0 : ℕ) : ℝ) / ((1 + 0 + 1 : ℕ) : ℝ) =
      2 / Real.pi := by
    norm_num; ring
  have hexp : (((1 - 0 : ℕ) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)) = 1 / 3 := by norm_num
  rw [hc, hb1, hb2, hexp]
  refine ⟨?_, ?_, ?_⟩
  · have hpi : 3 < Real.pi := Real.pi_gt_three
    have hlt1 : ((2 * Real.pi)⁻¹) ^ (1 / 3 : ℝ) < 1 :=
      Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)
    simpa using mul_lt_mul_of_pos_left hlt1 (Real.rpow_pos_of_pos (by norm_num) _)
  · have h3pos : (3 : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hfrac : (3 : ℝ) ^ (1 / 6 : ℝ) * (2 / Real.pi) ^ (1 / 3 : ℝ) /
        ((3 : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.pi)⁻¹ ^ (1 / 3 : ℝ)) =
        ((2 / Real.pi) / (2 * Real.pi)⁻¹) ^ (1 / 3 : ℝ) := by
      rw [mul_div_mul_left _ _ h3pos, ← Real.div_rpow (by positivity) (by positivity)]
    have harg : (2 / Real.pi) / (2 * Real.pi)⁻¹ = 4 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      norm_num
    rw [hfrac, harg]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 / 3 : ℝ) < 2 / 3)).ne'

/-- Disproof of Erratum 3 (`main.tex` line 453): at `k = 0, r = 1, δ = 1, t = -3`, the true
cutoff weight `derivMultiplierWeight 0 1 1 (-3)` vanishes (`|-3| > t_δ`), whereas the paper's
printed weight with `t` instead of `|t|` exceeds `1`. -/
theorem erratum3_optimal_weight_sign_disproof :
    derivMultiplierWeight 0 1 1 (-3) = 0 ∧
      1 < max (1 - (-3 : ℝ) * (2 / 6 : ℝ) ^ (1 / 3 : ℝ)) 0 := by
  constructor
  · refine derivMultiplierWeight_eq_zero_of_abs_ge (by omega : 0 < 1) zero_lt_one ?_
    rw [derivCutoff_def]
    have hval : Real.pi * ((2 * 1 + 1 : ℕ) : ℝ) * ((1 + 0 + 1 : ℕ) : ℝ) /
        ((1 : ℝ) ^ 2 * ((1 - 0 : ℕ) : ℝ)) = 6 * Real.pi := by
      norm_num; ring
    have hlt_pi : 6 * Real.pi ≤ (3 : ℝ) ^ (3 : ℝ) := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      norm_num
      linarith
    have hrpow : (6 * Real.pi) ^ ((1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)) ≤
        ((3 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [show ((1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)) = 1 / 3 by norm_num]
      exact Real.rpow_le_rpow (by positivity) hlt_pi (by norm_num)
    have h3 : ((3 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = |(-3 : ℝ)| := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hval]
    exact hrpow.trans_eq h3
  · have hpos : 0 < (2 / 6 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact lt_max_of_lt_left (by linarith)

end Erratum3

section Erratum4

/-- Literal printed Section 4 cutoff objective from `main.tex` lines 487–488 (omitting `(2π)⁻¹`
and omitting the factor `2` in the second term `s ^ (2 * r + 1) / (2 * r + 1)`). -/
def paperHeatCutoffObjective (r : ℕ) (T s : ℝ) : ℝ :=
  2 * s ^ r * Real.exp (s ^ 2 * T) * (∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T))) -
    s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `paperHeatCutoffObjective`. -/
theorem paperHeatCutoffObjective_def (r : ℕ) (T s : ℝ) :
    paperHeatCutoffObjective r T s =
      2 * s ^ r * Real.exp (s ^ 2 * T) * (∫ t in (0 : ℝ)..s, t ^ r * Real.exp (-(t ^ 2 * T))) -
        s ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ) := rfl

/-- Literal printed Section 4 weight `α(t)` from `main.tex` line 495 (writing `t ^ r` instead of
`|t| ^ r`). -/
def paperHeatOptimalWeight (r : ℕ) (T t_δ t : ℝ) : ℝ :=
  max (1 - t ^ r * Real.exp (t ^ 2 * T) / (t_δ ^ r * Real.exp (t_δ ^ 2 * T))) 0

/-- Definitional unfolding of `paperHeatOptimalWeight`. -/
theorem paperHeatOptimalWeight_def (r : ℕ) (T t_δ t : ℝ) :
    paperHeatOptimalWeight r T t_δ t =
      max (1 - t ^ r * Real.exp (t ^ 2 * T) / (t_δ ^ r * Real.exp (t_δ ^ 2 * T))) 0 := rfl

private theorem paperHeatCutoffObjective_one_one_eq (s : ℝ) :
    paperHeatCutoffObjective 1 1 s = s * Real.exp (s ^ 2) - s - s ^ 3 / 3 := by
  rw [paperHeatCutoffObjective_def]
  have hint : ∫ t in (0 : ℝ)..s, t ^ 1 * Real.exp (-(t ^ 2 * 1)) =
      (1 - Real.exp (-(s ^ 2))) / 2 := by
    simpa [pow_one, mul_one] using integral_mul_exp_neg_sq s
  rw [hint]
  have hexp : Real.exp (s ^ 2) * Real.exp (-(s ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcast : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hcast]
  calc
    2 * s ^ 1 * Real.exp (s ^ 2 * 1) * ((1 - Real.exp (-(s ^ 2))) / 2) - s ^ (2 * 1 + 1) / 3
      = s * Real.exp (s ^ 2) - s * (Real.exp (s ^ 2) * Real.exp (-(s ^ 2))) - s ^ 3 / 3 := by
          norm_num; ring
    _ = s * Real.exp (s ^ 2) - s - s ^ 3 / 3 := by rw [hexp, mul_one]

private theorem heatCutoffObjective_one_one_eq (s : ℝ) :
    heatCutoffObjective 1 1 s = Real.pi⁻¹ * (s * Real.exp (s ^ 2) / 2 - s / 2 - s ^ 3 / 3) := by
  rw [heatCutoffObjective_def]
  have hint : ∫ t in (0 : ℝ)..s, t ^ 1 * Real.exp (-(t ^ 2 * 1)) =
      (1 - Real.exp (-(s ^ 2))) / 2 := by
    simpa [pow_one, mul_one] using integral_mul_exp_neg_sq s
  rw [hint]
  have hexp : Real.exp (s ^ 2) * Real.exp (-(s ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcast : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hcast]
  calc
    Real.pi⁻¹ * (s ^ 1 * Real.exp (s ^ 2 * 1) * ((1 - Real.exp (-(s ^ 2))) / 2) -
        s ^ (2 * 1 + 1) / 3)
      = Real.pi⁻¹ * (s * Real.exp (s ^ 2) / 2 -
          s * (Real.exp (s ^ 2) * Real.exp (-(s ^ 2))) / 2 - s ^ 3 / 3) := by norm_num; ring
    _ = Real.pi⁻¹ * (s * Real.exp (s ^ 2) / 2 - s / 2 - s ^ 3 / 3) := by rw [hexp, mul_one]

/-- Disproof of Erratum 4 (`main.tex` lines 487–488): at `r = 1, T = 1, s = 1`, the true cutoff
objective is `< 1` whereas the printed `paperHeatCutoffObjective 1 1 1 = exp 1 - 4 / 3` is `> 1`. -/
theorem erratum4_cutoffObjective_formula_disproof :
    cutoffObjective (heatMultiplierMu 1) (heatWeightNu 1) 1 < 1 ∧
      1 < paperHeatCutoffObjective 1 1 1 := by
  constructor
  · rw [cutoffObjective_heat_eq 1 1 zero_le_one, heatCutoffObjective_one_one_eq]
    have hnum : (1 : ℝ) * Real.exp (1 ^ 2) / 2 - 1 / 2 - 1 ^ 3 / 3 ≤ 7 / 6 := by
      have hexp : Real.exp (1 ^ 2) ≤ 4 := by simpa using exp_one_le_four
      norm_num at hexp ⊢
      linarith
    have hpi : Real.pi⁻¹ < 1 / 3 := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) Real.pi_gt_three
    have hpos_pi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    calc
      Real.pi⁻¹ * (1 * Real.exp (1 ^ 2) / 2 - 1 / 2 - 1 ^ 3 / 3)
        ≤ Real.pi⁻¹ * (7 / 6) := mul_le_mul_of_nonneg_left hnum hpos_pi.le
      _ < (1 / 3) * (7 / 6) := mul_lt_mul_of_pos_right hpi (by norm_num)
      _ < 1 := by norm_num
  · rw [paperHeatCutoffObjective_one_one_eq]
    have hexp : (7 / 3 : ℝ) < Real.exp (1 ^ 2) := by simpa using exp_one_gt_seven_thirds
    norm_num at hexp ⊢
    linarith

/-- Disproof of Erratum 4 (`main.tex` line 495): for any `t_δ > 0`, the paper's printed weight
`paperHeatOptimalWeight 1 1 t_δ t` exceeds `1` for all `t ≤ -1` because `t ^ 1` is negative. -/
theorem erratum4_optimal_weight_sign_disproof {t_δ : ℝ} (ht_δ : 0 < t_δ) :
    ∀ t ≤ (-1 : ℝ), 1 < paperHeatOptimalWeight 1 1 t_δ t := by
  intro t ht
  rw [paperHeatOptimalWeight_def]
  have hnum : t ^ 1 * Real.exp (t ^ 2 * 1) < 0 := by
    rw [pow_one]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have hden : 0 < t_δ ^ 1 * Real.exp (t_δ ^ 2 * 1) := by positivity
  have hdiv : t ^ 1 * Real.exp (t ^ 2 * 1) / (t_δ ^ 1 * Real.exp (t_δ ^ 2 * 1)) < 0 :=
    div_neg_of_neg_of_pos hnum hden
  exact lt_max_of_lt_left (by linarith)

/-- Disproof of Erratum 4 (`main.tex` lines 487–488, 495, 497): for `r = 1, T = 1, δ = 1`,
the printed cutoff equation `paperHeatCutoffObjective 1 1 t_p = 1` has a root
`t_p ∈ Set.Ioo (4 / 5) 1`, and for any positive root `t_p` the true optimal recovery error
`heatOptimalRecoveryError 1 1 1 < 1 / 2` whereas the printed error integral satisfies `1 / 2 ≤ ...`.
-/
theorem erratum4_optimal_error_formula_disproof :
    (∃ t_p ∈ Set.Ioo (4 / 5 : ℝ) 1, paperHeatCutoffObjective 1 1 t_p = 1) ∧
      ∀ t_p > 0, paperHeatCutoffObjective 1 1 t_p = 1 →
        heatOptimalRecoveryError 1 1 1 < 1 / 2 ∧
          1 / 2 ≤ Real.sqrt (∫ t in Set.Icc (-t_p) t_p,
            Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t) := by
  have hcont : Continuous (paperHeatCutoffObjective 1 1) := by
    have heq : paperHeatCutoffObjective 1 1 =
        fun s : ℝ ↦ s * Real.exp (s ^ 2) - s - s ^ 3 / 3 :=
      funext paperHeatCutoffObjective_one_one_eq
    rw [heq]
    fun_prop
  have h45 : paperHeatCutoffObjective 1 1 (4 / 5 : ℝ) < 1 := by
    rw [paperHeatCutoffObjective_one_one_eq]
    have hexp : Real.exp ((4 / 5 : ℝ) ^ 2) < 9 / 4 := by
      simpa [show (4 / 5 : ℝ) ^ 2 = 16 / 25 by norm_num] using
        exp_sixteen_div_twentyfive_lt_nine_fourths
    nlinarith
  have h1 : 1 < paperHeatCutoffObjective 1 1 1 :=
    erratum4_cutoffObjective_formula_disproof.2
  have hex : ∃ t_p ∈ Set.Ioo (4 / 5 : ℝ) 1, paperHeatCutoffObjective 1 1 t_p = 1 :=
    intermediate_value_Ioo (by norm_num : (4 / 5 : ℝ) ≤ 1) hcont.continuousOn ⟨h45, h1⟩
  refine ⟨hex, fun t_p ht_p_pos ht_p_eq ↦ ?_⟩
  have ht_p_gt : 4 / 5 < t_p := by
    by_contra hle
    push Not at hle
    have hsq : t_p ^ 2 ≤ 16 / 25 := by nlinarith
    have hexp : Real.exp (t_p ^ 2) < 9 / 4 :=
      (Real.exp_le_exp.mpr hsq).trans_lt exp_sixteen_div_twentyfive_lt_nine_fourths
    rw [paperHeatCutoffObjective_one_one_eq] at ht_p_eq
    have hmul : t_p * Real.exp (t_p ^ 2) < t_p * (9 / 4) :=
      mul_lt_mul_of_pos_left hexp ht_p_pos
    have hcube : 0 < t_p ^ 3 / 3 := by positivity
    nlinarith
  have hsqrt_half : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hE_true : heatOptimalRecoveryError 1 1 1 < 1 / 2 := by
    obtain ⟨t_δ, ⟨ht_δ_pos, _, hE_eq, _⟩, _⟩ :=
      heatEquation_optimalRecovery_theorem le_rfl zero_le_one zero_lt_one
    rw [hE_eq, heatOptimalErrorFormula_def, one_mul]
    have hcont_w : Continuous (fun t : ℝ ↦
        Real.exp (-(2 * t ^ 2 * 1)) * heatOptimalWeight 1 1 t_δ t) := by
      have heq : (fun t : ℝ ↦ Real.exp (-(2 * t ^ 2 * 1)) * heatOptimalWeight 1 1 t_δ t) =
          fun t : ℝ ↦ Real.exp (-(2 * t ^ 2 * 1)) *
            max (1 - |t| ^ 1 * Real.exp (t ^ 2 * 1) / (t_δ ^ 1 * Real.exp (t_δ ^ 2 * 1))) 0 := by
        ext t; rw [heatOptimalWeight_def]
      rw [heq]
      fun_prop
    have hint_le : ∫ t in Set.Icc (-t_δ) t_δ,
        Real.exp (-(2 * t ^ 2 * 1)) * heatOptimalWeight 1 1 t_δ t ≤
        ∫ t in Set.Icc (-t_δ) t_δ, Real.exp (-2 * t ^ 2) := by
      refine setIntegral_mono_on hcont_w.integrableOn_Icc
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * t ^ 2)).integrableOn_Icc
        measurableSet_Icc fun t _ ↦ ?_
      have heq_exp : Real.exp (-(2 * t ^ 2 * 1)) = Real.exp (-2 * t ^ 2) := by ring_nf
      rw [heq_exp]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (heatOptimalWeight_le_one ht_δ_pos.le t)
    have hint_all : ∫ t in Set.Icc (-t_δ) t_δ, Real.exp (-2 * t ^ 2) ≤
        ∫ t : ℝ, Real.exp (-2 * t ^ 2) :=
      setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2))
        (.of_forall fun t ↦ (Real.exp_pos _).le)
    have hgauss : ∫ t : ℝ, Real.exp (-2 * t ^ 2) = Real.sqrt (Real.pi / 2) := by
      simpa [neg_mul] using integral_gaussian (2 : ℝ)
    have hsqrt_lt : Real.sqrt (Real.pi / 2) < Real.pi / 2 := by
      have hgt1 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have hprod_lt : (2 * Real.pi)⁻¹ *
        ∫ t in Set.Icc (-t_δ) t_δ, Real.exp (-(2 * t ^ 2 * 1)) * heatOptimalWeight 1 1 t_δ t <
        1 / 4 := by
      have hle_gauss := (hint_le.trans hint_all).trans_eq hgauss
      have h1 : (2 * Real.pi)⁻¹ *
          ∫ t in Set.Icc (-t_δ) t_δ, Real.exp (-(2 * t ^ 2 * 1)) * heatOptimalWeight 1 1 t_δ t ≤
          (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hle_gauss (by positivity)
      have h2 : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 2) < (2 * Real.pi)⁻¹ * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      have h3 : (2 * Real.pi)⁻¹ * (Real.pi / 2) = 1 / 4 := by
        field_simp [Real.pi_ne_zero]
        norm_num
      linarith
    rw [hsqrt_half]
    exact Real.sqrt_lt_sqrt (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (heatOptimalWeight_nonneg _ _ _ _))) hprod_lt
  have hE_paper : 1 / 2 ≤ Real.sqrt (∫ t in Set.Icc (-t_p) t_p,
      Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t) := by
    have hcont_p : Continuous (fun t : ℝ ↦
        Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t) := by
      have heq : (fun t : ℝ ↦ Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t) =
          fun t : ℝ ↦ Real.exp (-(2 * t ^ 2)) *
            max (1 - t ^ 1 * Real.exp (t ^ 2 * 1) / (t_p ^ 1 * Real.exp (t_p ^ 2 * 1))) 0 := by
        ext t; rw [paperHeatOptimalWeight_def]
      rw [heq]
      fun_prop
    have hsub : Set.Icc (-1 / 2 : ℝ) 0 ⊆ Set.Icc (-t_p) t_p :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    have hnonneg : ∀ t ∈ Set.Icc (-t_p) t_p,
        0 ≤ Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t := fun t _ ↦ by
      rw [paperHeatOptimalWeight_def]
      exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hmono_set : ∫ t in Set.Icc (-1 / 2 : ℝ) 0,
        Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t ≤
        ∫ t in Set.Icc (-t_p) t_p,
          Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t :=
      setIntegral_mono_set hcont_p.integrableOn_Icc
        ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hnonneg)) (.of_forall hsub)
    have hconst_le : ∫ _ in Set.Icc (-1 / 2 : ℝ) 0, Real.exp (-1 / 2) ≤
        ∫ t in Set.Icc (-1 / 2 : ℝ) 0,
          Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t := by
      refine setIntegral_mono_on (integrableOn_const (hs := volume_Icc_ne_top (-1 / 2) 0))
        hcont_p.integrableOn_Icc measurableSet_Icc fun t ht ↦ ?_
      have hw_ge : 1 ≤ paperHeatOptimalWeight 1 1 t_p t := by
        rw [paperHeatOptimalWeight_def]
        have hnum : t ^ 1 * Real.exp (t ^ 2 * 1) ≤ 0 := by
          rw [pow_one]
          exact mul_nonpos_of_nonpos_of_nonneg ht.2 (Real.exp_pos _).le
        have hden : 0 < t_p ^ 1 * Real.exp (t_p ^ 2 * 1) := by positivity
        exact le_max_of_le_left (by linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le])
      have hexp_ge : Real.exp (-1 / 2) ≤ Real.exp (-(2 * t ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
        linarith
      calc
        Real.exp (-1 / 2) = Real.exp (-1 / 2) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t :=
            mul_le_mul hexp_ge hw_ge zero_le_one (Real.exp_pos _).le
    have hvol : ∫ _ in Set.Icc (-1 / 2 : ℝ) 0, Real.exp (-1 / 2) = (1 / 2) * Real.exp (-1 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hquarter : (1 / 4 : ℝ) ≤ ∫ t in Set.Icc (-t_p) t_p,
        Real.exp (-(2 * t ^ 2)) * paperHeatOptimalWeight 1 1 t_p t := by
      linarith [hvol, hconst_le, hmono_set, hexp_half]
    rw [hsqrt_half]
    exact Real.sqrt_le_sqrt hquarter
  exact ⟨hE_true, hE_paper⟩

end Erratum4

end Papers.arxiv_2405_11363
