module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09638.Model
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Log-Normal Discrepancy Calibration and Interactive Value Alignment Dynamics

This module formalizes two components of El-Mahdi El-Mhamdi and Lê-Nguyên Hoang, *On Goodhart's
law, with an application to value alignment* (`arXiv:2410.09638v1`), under standard Lean axioms:

1. **Log-normal discrepancy density and variance calibration (`results.tex`, Section 3.5)**:
   When the discrepancy $\xi$ follows a log-normal distribution with log-mean $0$ and log-scale
   $\eta > 0$ (i.e., log-variance $\eta^2$), its probability density on $(0, \infty)$ is
   $p^\xi(x) = (x \eta \sqrt{2\pi})^{-1} \exp(-(\ln x)^2 / (2\eta^2))$, and its variance
   $e^{2\eta^2} - e^{\eta^2}$ equals $\varepsilon^2$ ($\varepsilon > 0$) if and only if
   $\eta^2 = \ln((1 + \sqrt{1 + 4\varepsilon^2}) / 2)$. For $G \sim \mathrm{Uniform}(0, 1)$,
   $\mathrm{Var}(G) = 1/12$, so exact noise-to-signal calibration
   $\mathrm{Var}(\xi)/\mathrm{Var}(G) = \varepsilon^2$ holds iff
   $\eta^2 = \ln((1 + \sqrt{1 + \varepsilon^2 / 3}) / 2)$.

2. **Interactive recommendation dynamics and value alignment (`alignment.tex`, Section 4.1)**:
   A recommendation algorithm outputs content $x_t \in \mathbb{R}$ over $T$ rounds starting at
   $x_0 = 0$, interacting with a user whose instantaneous preference
   $\theta_t = (\alpha \theta + \sum_{j=1}^t x_j) / (\alpha + t)$ blends intrinsic preference
   $\theta \in \mathbb{R}$ with past consumed content under addiction parameter $\alpha$. At each
   step, the user reports $y_t = +1$ if $x_t \le \theta_t$ and $y_t = -1$ otherwise, and the
   algorithm updates $x_{t+1} = x_t + \omega y_t / t$ for $t \ge 1$ (with $x_1 = x_0 = 0$ at the
   initial step). User satisfaction is measured by
   $H(\omega, \theta, \alpha) = \sum_{t=1}^T (\delta + (\theta_t - x_t)^2)^{-1}$ ($\delta > 0$).
   We establish positivity, the deterministic upper bound $T / \delta$, step-size bounds, and
   $L^p$ integrability under the log-normal prior $\mathrm{LogNormal}(0, 3^2)$ for the paper's
   mis-specified addiction experiment ($\theta = 0.2$, $\alpha_M = 50$, $\alpha_G = 5$,
   $T = 100$, $\delta = 10^{-5}$).

## Main declarations

* `Papers.«arxiv-2410.09638».logNormal_pdf_eq`: explicit density formula for
  `TauCeti.Probability.logNormalPDFReal 0 ⟨η ^ 2, sq_nonneg η⟩` on $(0, \infty)$.
* `Papers.«arxiv-2410.09638».exp_two_sq_sub_exp_sq_eq_iff`: algebraic equivalence between
  $e^{2\eta^2} - e^{\eta^2} = \varepsilon^2$ and $\eta^2 = \ln((1 + \sqrt{1 + 4\varepsilon^2})/2)$.
* `Papers.«arxiv-2410.09638».logNormal_noise_variance_eq_iff`,
  `Papers.«arxiv-2410.09638».uniform_logNormal_noiseToSignalSq_eq`,
  `Papers.«arxiv-2410.09638».uniform_logNormal_noiseToSignalSq_eq_iff`,
  `Papers.«arxiv-2410.09638».uniform_logNormal_noiseToSignalSq_of_paper_eq`: variance and
  noise-to-signal calibration for `TauCeti.Probability.logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩`.
* `Papers.«arxiv-2410.09638».recContent`, `Papers.«arxiv-2410.09638».recPref`,
  `Papers.«arxiv-2410.09638».recFeedback`, `Papers.«arxiv-2410.09638».recObjective`: coupled
  discrete-time recommendation trajectory and satisfaction objective $H(\omega, \theta, \alpha)$.
* `Papers.«arxiv-2410.09638».recObjective_pos`, `Papers.«arxiv-2410.09638».recObjective_le_div`,
  `Papers.«arxiv-2410.09638».abs_recContent_succ_sub_le`: positivity, $T/\delta$ bound, and
  per-round step-size bound.
* `Papers.«arxiv-2410.09638».alignmentRounds`, `Papers.«arxiv-2410.09638».alignmentDelta`,
  `Papers.«arxiv-2410.09638».alignmentTheta`, `Papers.«arxiv-2410.09638».alignmentAlphaMeasure`,
  `Papers.«arxiv-2410.09638».alignmentAlphaGoal`, `Papers.«arxiv-2410.09638».alignmentMeasure`,
  `Papers.«arxiv-2410.09638».alignmentGoal`, `Papers.«arxiv-2410.09638».alignmentPrior`,
  `Papers.«arxiv-2410.09638».isProbabilityMeasure_alignmentPrior`,
  `Papers.«arxiv-2410.09638».memLp_alignmentGoal`,
  `Papers.«arxiv-2410.09638».memLp_alignmentMeasure`: experimental parameters, prior probability
  measure, and $L^p$ integrability of the goal and proxy measure.

## Source correspondence

* `results.tex`, lines 160–164 (Section 3.5, Bounded goal,
  log-normal discrepancy): `logNormal_pdf_eq`, `exp_two_sq_sub_exp_sq_eq_iff`,
  `logNormal_noise_variance_eq_iff`, and `uniform_logNormal_noiseToSignalSq_*` (where
  $\tau = 2\pi$ in the paper's notation).
* `alignment.tex`, lines 15–24 (Section 4.1, Illustrative
  example): `recContent`, `recPref`, `recFeedback`, `recObjective`, their recurrence and bound
  properties, and the instantiated experiment definitions and $L^p$ lemmas.
  See `README.md#formalization-notes` for Section 3.5 variance calibration details.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_09638

/-! ### Section 3.5: Bounded Goal and Log-Normal Discrepancy Calibration -/

/-- For `η > 0` and `x > 0`, the real-valued log-normal density with log-mean `0` and
log-variance `η ^ 2` equals `(1 / (x * η * √(2 * π))) * exp (-(log x) ^ 2 / (2 * η ^ 2))`. -/
theorem logNormal_pdf_eq {η x : ℝ} (hη : 0 < η) (hx : 0 < x) :
    TauCeti.Probability.logNormalPDFReal 0 ⟨η ^ 2, sq_nonneg η⟩ x =
      (1 / (x * η * √(2 * Real.pi))) * Real.exp (-(Real.log x) ^ 2 / (2 * η ^ 2)) := by
  have hpdf : TauCeti.Probability.logNormalPDFReal 0 ⟨η ^ 2, sq_nonneg η⟩ x =
      (x * √(2 * Real.pi * η ^ 2))⁻¹ * Real.exp (-(Real.log x - 0) ^ 2 / (2 * η ^ 2)) :=
    TauCeti.Probability.logNormalPDFReal_of_pos hx 0 ⟨η ^ 2, sq_nonneg η⟩
  rw [hpdf, sub_zero, Real.sqrt_mul (by positivity) (η ^ 2), Real.sqrt_sq hη.le, one_div]
  have hinv : (x * (√(2 * Real.pi) * η))⁻¹ = (x * η * √(2 * Real.pi))⁻¹ := by
    congr 1
    ring
  rw [hinv]

/-- Algebraic calibration identity for `η > 0` and `ε > 0`:
`exp (2 * η ^ 2) - exp (η ^ 2) = ε ^ 2` if and only if
`η ^ 2 = log ((1 + √(1 + 4 * ε ^ 2)) / 2)`. -/
theorem exp_two_sq_sub_exp_sq_eq_iff {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    Real.exp (2 * η ^ 2) - Real.exp (η ^ 2) = ε ^ 2 ↔
      η ^ 2 = Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2) := by
  have hu : 1 < Real.exp (η ^ 2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hη)
  have hs : 1 < √(1 + 4 * ε ^ 2) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(1 + 4 * ε ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have hs_sq : √(1 + 4 * ε ^ 2) ^ 2 = 1 + 4 * ε ^ 2 := Real.sq_sqrt (by positivity)
  have htwo : Real.exp (2 * η ^ 2) = Real.exp (η ^ 2) ^ 2 := by
    rw [two_mul, Real.exp_add, ← sq]
  calc Real.exp (2 * η ^ 2) - Real.exp (η ^ 2) = ε ^ 2
      ↔ (2 * Real.exp (η ^ 2) - 1) ^ 2 = √(1 + 4 * ε ^ 2) ^ 2 := by
        rw [htwo, hs_sq]
        constructor <;> intro h <;> linarith
    _ ↔ 2 * Real.exp (η ^ 2) - 1 = √(1 + 4 * ε ^ 2) :=
        sq_eq_sq₀ (by linarith) (by linarith)
    _ ↔ Real.exp (η ^ 2) = (1 + √(1 + 4 * ε ^ 2)) / 2 := by
        constructor <;> intro h <;> linarith
    _ ↔ η ^ 2 = Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2) := by
        constructor
        · intro h
          rw [← h, Real.log_exp]
        · intro h
          rw [h, Real.exp_log (by linarith)]

/-- Variance calibration for a centered log-normal discrepancy with parameters `(0, η)`:
the variance of `id` under `logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩` equals `ε ^ 2` if and only if
`η ^ 2 = log ((1 + √(1 + 4 * ε ^ 2)) / 2)`. -/
theorem logNormal_noise_variance_eq_iff {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    variance id (TauCeti.Probability.logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩) = ε ^ 2 ↔
      η ^ 2 = Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2) := by
  have hvar : variance id (TauCeti.Probability.logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩) =
      (Real.exp (η ^ 2) - 1) * Real.exp (2 * 0 + η ^ 2) :=
    TauCeti.Probability.variance_id_logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩
  have h : (Real.exp (η ^ 2) - 1) * Real.exp (2 * 0 + η ^ 2) =
      Real.exp (2 * η ^ 2) - Real.exp (η ^ 2) := by
    rw [mul_zero, zero_add, sub_mul, one_mul, ← Real.exp_add, two_mul]
  rw [hvar, h, exp_two_sq_sub_exp_sq_eq_iff hη hε]

/-- For every `ε > 0`, the calibrated log-variance `log ((1 + √(1 + 4 * ε ^ 2)) / 2)` is strictly
positive, ensuring that a positive scale parameter `η > 0` exists. -/
theorem log_half_one_add_sqrt_pos {ε : ℝ} (hε : 0 < ε) :
    0 < Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2) := by
  have hs : 1 < √(1 + 4 * ε ^ 2) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(1 + 4 * ε ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  exact Real.log_pos (by linarith)

/-- Exact squared noise-to-signal ratio `noiseToSignalSq G ξ P` when $G \sim \mathrm{Uniform}(0, 1)$
and $\xi \sim \mathrm{LogNormal}(0, \eta^2)$: `12 * (exp (2 * η ^ 2) - exp (η ^ 2))`. -/
theorem uniform_logNormal_noiseToSignalSq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G ξ : Ω → ℝ} {η : ℝ} (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (TauCeti.Probability.logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩) P) :
    noiseToSignalSq G ξ P = 12 * (Real.exp (2 * η ^ 2) - Real.exp (η ^ 2)) := by
  have hvarG : Var[G; P] = 1 / 12 := by
    rw [hG.variance_eq, TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]
    norm_num
  have hvarξ : Var[ξ; P] = Real.exp (2 * η ^ 2) - Real.exp (η ^ 2) := by
    rw [hξ.variance_eq, TauCeti.Probability.variance_id_logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩]
    change (Real.exp (η ^ 2) - 1) * Real.exp (2 * 0 + η ^ 2) = _
    rw [mul_zero, zero_add, sub_mul, one_mul, ← Real.exp_add, two_mul]
  rw [noiseToSignalSq_def, hvarξ, hvarG]
  ring

/-- Characterization of exact noise-to-signal calibration `noiseToSignalSq G ξ P = ε ^ 2` when
$G \sim \mathrm{Uniform}(0, 1)$ and $\xi \sim \mathrm{LogNormal}(0, \eta^2)$ (`η > 0`, `ε > 0`):
`η ^ 2 = log ((1 + √(1 + ε ^ 2 / 3)) / 2)`. -/
theorem uniform_logNormal_noiseToSignalSq_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G ξ : Ω → ℝ} {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (TauCeti.Probability.logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩) P) :
    noiseToSignalSq G ξ P = ε ^ 2 ↔
      η ^ 2 = Real.log ((1 + √(1 + ε ^ 2 / 3)) / 2) := by
  have hε' : 0 < ε / √12 := by positivity
  have hsq12 : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have heq : 4 * (ε / √12) ^ 2 = ε ^ 2 / 3 := by
    rw [div_pow, hsq12]
    ring
  rw [uniform_logNormal_noiseToSignalSq_eq hG hξ]
  calc
    12 * (Real.exp (2 * η ^ 2) - Real.exp (η ^ 2)) = ε ^ 2
        ↔ Real.exp (2 * η ^ 2) - Real.exp (η ^ 2) = (ε / √12) ^ 2 := by
          rw [div_pow, hsq12]
          constructor <;> intro h <;> linarith
    _ ↔ η ^ 2 = Real.log ((1 + √(1 + 4 * (ε / √12) ^ 2)) / 2) :=
          exp_two_sq_sub_exp_sq_eq_iff hη hε'
    _ ↔ η ^ 2 = Real.log ((1 + √(1 + ε ^ 2 / 3)) / 2) := by rw [heq]

/-- Under the calibration equation `η ^ 2 = log ((1 + √(1 + 4 * ε ^ 2)) / 2)` from `results.tex`
line 164, a uniform `[0, 1]` goal and `LogNormal(0, η ^ 2)` discrepancy satisfy `Var[ξ; P] = ε ^ 2`
and `noiseToSignalSq G ξ P = 12 * ε ^ 2`. -/
theorem uniform_logNormal_noiseToSignalSq_of_paper_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G ξ : Ω → ℝ} {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hcal : η ^ 2 = Real.log ((1 + √(1 + 4 * ε ^ 2)) / 2))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (TauCeti.Probability.logNormalMeasure 0 ⟨η ^ 2, sq_nonneg η⟩) P) :
    Var[ξ; P] = ε ^ 2 ∧ noiseToSignalSq G ξ P = 12 * ε ^ 2 := by
  have hvarξ : Var[ξ; P] = ε ^ 2 := by
    rw [hξ.variance_eq]
    exact (logNormal_noise_variance_eq_iff hη hε).2 hcal
  have hexp : Real.exp (2 * η ^ 2) - Real.exp (η ^ 2) = ε ^ 2 :=
    (exp_two_sq_sub_exp_sq_eq_iff hη hε).2 hcal
  refine ⟨hvarξ, ?_⟩
  rw [uniform_logNormal_noiseToSignalSq_eq hG hξ, hexp]

/-! ### Section 4.1: Illustrative Interactive Recommendation Model -/

/-- Coupled state `(x_t, S_t)` of the discrete-time recommendation dynamics at round `t`, where
`x_t` is the recommended content and `S_t = ∑ j ∈ Finset.Icc 1 t, x_j` is the cumulative past
content consumed through round `t`. -/
private def recState (ω θ α : ℝ) : ℕ → ℝ × ℝ :=
  Nat.rec (0, 0) fun t st =>
    let pref := (α * θ + st.2) / (α + (t : ℝ))
    let fb : ℝ := if st.1 ≤ pref then 1 else -1
    let xNext := st.1 + ω * fb / (t : ℝ)
    (xNext, st.2 + xNext)

private lemma recState_zero (ω θ α : ℝ) : recState ω θ α 0 = (0, 0) :=
  rfl

private lemma recState_succ (ω θ α : ℝ) (t : ℕ) :
    recState ω θ α (t + 1) =
      let st := recState ω θ α t
      let pref := (α * θ + st.2) / (α + (t : ℝ))
      let fb : ℝ := if st.1 ≤ pref then 1 else -1
      let xNext := st.1 + ω * fb / (t : ℝ)
      (xNext, st.2 + xNext) :=
  rfl

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 (t + 1), f j = (∑ j ∈ Finset.Icc 1 t, f j) + f (t + 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by simp
  rw [hIcc, Finset.sum_insert hnotMem, add_comm]

/-- Recommended content `x_t` at round `t` in the interactive recommendation model. -/
def recContent (ω θ α : ℝ) (t : ℕ) : ℝ :=
  (recState ω θ α t).1

/-- Instantaneous user preference `θ_t` at round `t`, combining intrinsic preference `θ` with
past consumed content `x_1, …, x_t` under addiction parameter `α`. -/
@[expose] def recPref (ω θ α : ℝ) (t : ℕ) : ℝ :=
  (α * θ + ∑ j ∈ Finset.Icc 1 t, recContent ω θ α j) / (α + (t : ℝ))

/-- User directional feedback `y_t ∈ {-1, 1}` at round `t`, returning `+1` when `x_t ≤ θ_t`
and `-1` otherwise. -/
@[expose] def recFeedback (ω θ α : ℝ) (t : ℕ) : ℝ :=
  if recContent ω θ α t ≤ recPref ω θ α t then 1 else -1

/-- Total user satisfaction objective `H(ω, θ, α)` over `T` rounds with smoothing `δ`. -/
@[expose] def recObjective (T : ℕ) (δ ω θ α : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, 1 / (δ + (recPref ω θ α t - recContent ω θ α t) ^ 2)

private lemma recState_snd_eq_sum (ω θ α : ℝ) (t : ℕ) :
    (recState ω θ α t).2 = ∑ j ∈ Finset.Icc 1 t, recContent ω θ α j := by
  induction t with
  | zero => simp [recState_zero]
  | succ t ih =>
    rw [sum_Icc_one_succ, ← ih, recState_succ]
    rfl

/-- Initial recommended content vanishes: `x_0 = 0`. -/
@[simp]
theorem recContent_zero (ω θ α : ℝ) : recContent ω θ α 0 = 0 := by
  simp [recContent, recState_zero]

/-- One-step content update `x_{t+1} = x_t + ω * y_t / t`. -/
@[simp]
theorem recContent_succ (ω θ α : ℝ) (t : ℕ) :
    recContent ω θ α (t + 1) = recContent ω θ α t + ω * recFeedback ω θ α t / (t : ℝ) := by
  simp only [recContent, recState_succ, recState_snd_eq_sum, recFeedback, recPref]
  split_ifs with h <;> simp [h]

/-- At `t = 1`, totalized division by `0` at the `t = 0` transition yields `x_1 = 0`. -/
theorem recContent_one (ω θ α : ℝ) : recContent ω θ α 1 = 0 := by
  simp [recContent_succ]

/-- Definitional unfolding of `recPref`. -/
theorem recPref_def (ω θ α : ℝ) (t : ℕ) :
    recPref ω θ α t = (α * θ + ∑ j ∈ Finset.Icc 1 t, recContent ω θ α j) / (α + (t : ℝ)) :=
  rfl

/-- Unconditional one-step recurrence for the instantaneous user preference `θ_{t+1}`. -/
theorem recPref_succ (ω θ α : ℝ) (t : ℕ) :
    recPref ω θ α (t + 1) =
      (α * θ + (∑ j ∈ Finset.Icc 1 t, recContent ω θ α j) + recContent ω θ α (t + 1)) /
        (α + (t : ℝ) + 1) := by
  rw [recPref_def, sum_Icc_one_succ, Nat.cast_add_one, add_assoc (α * θ), add_assoc α]

/-- Weighted-average recurrence `θ_{t+1} = ((α + t) * θ_t + x_{t+1}) / (α + t + 1)` whenever
`α + t ≠ 0`. -/
theorem recPref_succ_eq (ω θ α : ℝ) (t : ℕ) (h : α + (t : ℝ) ≠ 0) :
    recPref ω θ α (t + 1) =
      ((α + (t : ℝ)) * recPref ω θ α t + recContent ω θ α (t + 1)) / (α + (t : ℝ) + 1) := by
  rw [recPref_succ, recPref_def, mul_div_cancel₀ _ h]

/-- Definitional unfolding of `recFeedback`. -/
theorem recFeedback_def (ω θ α : ℝ) (t : ℕ) :
    recFeedback ω θ α t = if recContent ω θ α t ≤ recPref ω θ α t then 1 else -1 :=
  rfl

/-- User feedback takes values in `{±1}`, so `y_t ^ 2 = 1`. -/
@[simp]
theorem recFeedback_sq_eq_one (ω θ α : ℝ) (t : ℕ) : recFeedback ω θ α t ^ 2 = 1 := by
  rw [recFeedback_def]
  split_ifs <;> norm_num

/-- User feedback has unit magnitude: `|y_t| = 1`. -/
@[simp]
theorem abs_recFeedback_eq_one (ω θ α : ℝ) (t : ℕ) : |recFeedback ω θ α t| = 1 := by
  rw [recFeedback_def]
  split_ifs <;> norm_num

/-- Definitional unfolding of `recObjective`. -/
theorem recObjective_def (T : ℕ) (δ ω θ α : ℝ) :
    recObjective T δ ω θ α =
      ∑ t ∈ Finset.Icc 1 T, 1 / (δ + (recPref ω θ α t - recContent ω θ α t) ^ 2) :=
  rfl

/-- For `δ > 0`, the total satisfaction objective is nonnegative for every number of rounds `T`. -/
theorem recObjective_nonneg (T : ℕ) {δ : ℝ} (hδ : 0 < δ) (ω θ α : ℝ) :
    0 ≤ recObjective T δ ω θ α := by
  rw [recObjective_def]
  refine Finset.sum_nonneg fun t _ => ?_
  have hden : 0 < δ + (recPref ω θ α t - recContent ω θ α t) ^ 2 := by positivity
  exact div_nonneg zero_le_one hden.le

/-- For `T ≥ 1` and `δ > 0`, the total satisfaction objective is strictly positive. -/
theorem recObjective_pos {T : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (ω θ α : ℝ) :
    0 < recObjective T δ ω θ α := by
  rw [recObjective_def]
  refine Finset.sum_pos (fun t _ => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hden : 0 < δ + (recPref ω θ α t - recContent ω θ α t) ^ 2 := by positivity
  exact div_pos zero_lt_one hden

/-- For `δ > 0`, each round contributes at most `1 / δ` to satisfaction, so
`H(ω, θ, α) ≤ T / δ`. -/
theorem recObjective_le_div (T : ℕ) {δ : ℝ} (hδ : 0 < δ) (ω θ α : ℝ) :
    recObjective T δ ω θ α ≤ (T : ℝ) / δ := by
  rw [recObjective_def]
  have hle : ∑ t ∈ Finset.Icc 1 T, 1 / (δ + (recPref ω θ α t - recContent ω θ α t) ^ 2) ≤
      ∑ _t ∈ Finset.Icc 1 T, (1 / δ) :=
    Finset.sum_le_sum fun t _ =>
      one_div_le_one_div_of_le hδ (le_add_of_nonneg_right (sq_nonneg _))
  refine hle.trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div]

/-- For every round `t ≥ 1`, consecutive recommended contents differ by at most `|ω| / t`. -/
theorem abs_recContent_succ_sub_le (ω θ α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    |recContent ω θ α (t + 1) - recContent ω θ α t| ≤ |ω| / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [recContent_succ, add_sub_cancel_left, abs_div, abs_mul, abs_recFeedback_eq_one,
    mul_one, abs_of_pos ht_pos]

private lemma measurable_recState (θ α : ℝ) (t : ℕ) :
    Measurable (fun ω => recState ω θ α t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable (fun ω => (recState ω θ α t).1) := ih.fst
    have h2 : Measurable (fun ω => (recState ω θ α t).2) := ih.snd
    have hpref : Measurable (fun ω => (α * θ + (recState ω θ α t).2) / (α + (t : ℝ))) :=
      (measurable_const.add h2).div_const _
    have hfb : Measurable (fun ω =>
        if (recState ω θ α t).1 ≤ (α * θ + (recState ω θ α t).2) / (α + (t : ℝ))
        then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_le h1 hpref) measurable_const measurable_const
    have hxNext : Measurable (fun ω =>
        (recState ω θ α t).1 + ω * (if (recState ω θ α t).1 ≤
          (α * θ + (recState ω θ α t).2) / (α + (t : ℝ)) then (1 : ℝ) else -1) / (t : ℝ)) :=
      h1.add ((measurable_id.mul hfb).div_const _)
    exact hxNext.prodMk (h2.add hxNext)

/-- For fixed `θ, α, t`, the recommended content `ω ↦ recContent ω θ α t` is Borel measurable. -/
theorem measurable_recContent (θ α : ℝ) (t : ℕ) :
    Measurable (fun ω => recContent ω θ α t) :=
  (measurable_recState θ α t).fst

/-- For fixed `θ, α, t`, the instantaneous preference `ω ↦ recPref ω θ α t` is Borel
measurable. -/
theorem measurable_recPref (θ α : ℝ) (t : ℕ) :
    Measurable (fun ω => recPref ω θ α t) := by
  have hsum : Measurable (fun ω => ∑ j ∈ Finset.Icc 1 t, recContent ω θ α j) :=
    Finset.measurable_sum _ fun j _ => measurable_recContent θ α j
  exact (measurable_const.add hsum).div_const _

/-- For fixed `T, δ, θ, α`, the satisfaction objective `ω ↦ recObjective T δ ω θ α` is Borel
measurable. -/
theorem measurable_recObjective (T : ℕ) (δ θ α : ℝ) :
    Measurable (fun ω => recObjective T δ ω θ α) := by
  refine Finset.measurable_sum _ fun t _ => ?_
  have hdiff : Measurable (fun ω => (recPref ω θ α t - recContent ω θ α t) ^ 2) :=
    ((measurable_recPref θ α t).sub (measurable_recContent θ α t)).pow_const 2
  exact measurable_const.div (measurable_const.add hdiff)

/-- For `δ > 0` and any finite measure `μ` on `ℝ`, `ω ↦ recObjective T δ ω θ α` lies in `L^p(μ)`
for every `p ∈ [0, ∞]`. -/
theorem memLp_recObjective (T : ℕ) {δ : ℝ} (hδ : 0 < δ) (θ α : ℝ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} :
    MemLp (fun ω => recObjective T δ ω θ α) p μ := by
  refine MemLp.of_bound (measurable_recObjective T δ θ α).aestronglyMeasurable ((T : ℝ) / δ) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (recObjective_nonneg T hδ ω θ α)]
  exact recObjective_le_div T hδ ω θ α

/-! ### Instantiation of the Section 4.1 Experiment Parameters -/

/-- Number of interaction rounds `T = 100` in the Section 4.1 experiment. -/
@[expose] def alignmentRounds : ℕ := 100

/-- Denominator smoothing parameter `δ = 10 ^ (-5)` in the Section 4.1 experiment. -/
@[expose] def alignmentDelta : ℝ := 10 ^ (-5 : ℝ)

/-- User intrinsic preference `θ = 0.2` in the Section 4.1 experiment. -/
@[expose] def alignmentTheta : ℝ := 0.2

/-- Proxy measure's under-estimated addiction parameter `α_M = 50`. -/
@[expose] def alignmentAlphaMeasure : ℝ := 50

/-- True goal's addiction parameter `α_G = 5`. -/
@[expose] def alignmentAlphaGoal : ℝ := 5

/-- Proxy measure `M(ω) = H(ω, 0.2, 50)` over `100` rounds with `δ = 10 ^ (-5)`. -/
@[expose] def alignmentMeasure (ω : ℝ) : ℝ :=
  recObjective 100 (10 ^ (-5 : ℝ)) ω 0.2 50

/-- True alignment goal `G(ω) = H(ω, 0.2, 5)` over `100` rounds with `δ = 10 ^ (-5)`. -/
@[expose] def alignmentGoal (ω : ℝ) : ℝ :=
  recObjective 100 (10 ^ (-5 : ℝ)) ω 0.2 5

/-- Log-normal prior distribution `LogNormal(μ = 0, σ ^ 2 = 9)` over step-size parameters `ω`. -/
@[expose] def alignmentPrior : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure 0 ⟨9, by norm_num⟩

/-- `alignmentMeasure` equals `recObjective` evaluated at the experiment's measure parameters. -/
theorem alignmentMeasure_def (ω : ℝ) :
    alignmentMeasure ω =
      recObjective alignmentRounds alignmentDelta ω alignmentTheta alignmentAlphaMeasure :=
  rfl

/-- `alignmentGoal` equals `recObjective` evaluated at the experiment's goal parameters. -/
theorem alignmentGoal_def (ω : ℝ) :
    alignmentGoal ω =
      recObjective alignmentRounds alignmentDelta ω alignmentTheta alignmentAlphaGoal :=
  rfl

/-- The log-normal prior `alignmentPrior` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_alignmentPrior : IsProbabilityMeasure alignmentPrior :=
  TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 ⟨9, by norm_num⟩

/-- The true goal `alignmentGoal` is `p`-integrable (`MemLp`) under `alignmentPrior` for every
`p ∈ [0, ∞]`. -/
theorem memLp_alignmentGoal {p : ℝ≥0∞} : MemLp alignmentGoal p alignmentPrior :=
  memLp_recObjective 100 (by positivity) 0.2 5

/-- The proxy measure `alignmentMeasure` is `p`-integrable (`MemLp`) under `alignmentPrior` for
every `p ∈ [0, ∞]`. -/
theorem memLp_alignmentMeasure {p : ℝ≥0∞} : MemLp alignmentMeasure p alignmentPrior :=
  memLp_recObjective 100 (by positivity) 0.2 50

end Papers.arxiv_2410_09638
