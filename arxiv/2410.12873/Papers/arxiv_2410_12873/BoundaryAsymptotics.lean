module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Kogan, "The exact travelling wave
   solutions of a KPP equation", arXiv:2410.12873 (v1), https://arxiv.org/abs/2410.12873, DOI:
   https://doi.org/10.3390/sym1010000. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Boundary Asymptotics and Linearized Tail Analysis

Formalizes Section 3 (`\label{corr}`, lines 256–400) of Eugene Kogan, "The exact travelling wave
solutions of a KPP equation" (`arXiv:2410.12873v1`):

1. **Linearized ODE at `ξ → +∞` (`\ref{vv}`, `\ref{ss}`–`\ref{an2}`)**: characteristic roots
   `rightRootPlus` (`s₃`), `rightRootMinus` (`s₄`); overdamped, critically damped, and
   underdamped solutions solving `u'' + c u' + f0 u = 0` and decaying as `ξ → +∞`; underdamped
   sign-change oscillation; counterexample to `\ref{an2}` line 330 (`α` missing square root).
2. **Linearized ODE at `ξ → -∞` (`\ref{vvv}`, `\ref{can}`, `\ref{12}`, `\ref{cand}`)**:
   characteristic roots `leftRootPos` (`s₁ > 0`), `leftRootNeg` (`s₂ < 0`) of
   `s^2 + c s - absF1 = 0`; solution `leftLinearTail` solving `v'' + c v' - absF1 v = 0`;
   `Tendsto (leftLinearTail c absF1 A B) atBot (𝓝 0) ↔ B = 0`; counterexample to `\ref{12}`.
3. **Asymptotic Abel equations near `u = 1` and `u = 0` (`\ref{pp7}`–`\ref{tw}`)**: linear ansatz
   characterizations `abelNearOne_linear_iff` and `abelNearZero_linear_iff`, and exact slope
   matching for `exactAbelPhase` (`p₀`) at `u = 1` and `u = 0`.

## Main declarations

* `Papers.arxiv_2410_12873.rightRootPlus`, `Papers.arxiv_2410_12873.rightRootMinus`,
  `Papers.arxiv_2410_12873.underdampedFreq`, `Papers.arxiv_2410_12873.overdampedTail`,
  `Papers.arxiv_2410_12873.criticallyDampedTail`, `Papers.arxiv_2410_12873.underdampedTail`
* `Papers.arxiv_2410_12873.overdampedTail_ode`,
  `Papers.arxiv_2410_12873.criticallyDampedTail_ode`,
  `Papers.arxiv_2410_12873.underdampedTail_ode`,
  `Papers.arxiv_2410_12873.underdampedTail_sign_change`,
  `Papers.arxiv_2410_12873.underdampedPaperFreq_counterexample`
* `Papers.arxiv_2410_12873.leftRootPos`, `Papers.arxiv_2410_12873.leftRootNeg`,
  `Papers.arxiv_2410_12873.leftLinearTail`,
  `Papers.arxiv_2410_12873.leftLinearTail_tendsto_atBot_iff`,
  `Papers.arxiv_2410_12873.leftPaperRoot_counterexample`
* `Papers.arxiv_2410_12873.exactAbelPhase`, `Papers.arxiv_2410_12873.abelNearOne_linear_iff`,
  `Papers.arxiv_2410_12873.abelNearZero_linear_iff`,
  `Papers.arxiv_2410_12873.exactAbelPhase_deriv_one_eq_leftRootPos`,
  `Papers.arxiv_2410_12873.exactAbelPhase_deriv_zero`,
  `Papers.arxiv_2410_12873.exactAbelPhase_derivWithin_zero`

## Source correspondence

* Section 3 (`\label{corr}`, lines 256–400): `\ref{vv}`–`\ref{tw}`.
-/

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2410_12873

public section

noncomputable section

/-! ### Characteristic roots and linearized ODE solutions as `ξ → +∞` -/

/-- Larger characteristic root `s₃ = (-c + √(c^2 - 4 f0)) / 2` of `s^2 + c s + f0 = 0`
(`\ref{34}`, line 311). -/
def rightRootPlus (c f0 : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 - 4 * f0)) / 2

theorem rightRootPlus_def (c f0 : ℝ) :
    rightRootPlus c f0 = (-c + Real.sqrt (c ^ 2 - 4 * f0)) / 2 := by rfl

@[simp]
theorem rightRootPlus_apply (c f0 : ℝ) :
    rightRootPlus c f0 = (-c + Real.sqrt (c ^ 2 - 4 * f0)) / 2 := by rfl

/-- Smaller characteristic root `s₄ = (-c - √(c^2 - 4 f0)) / 2` of `s^2 + c s + f0 = 0`
(`\ref{34}`, line 311). -/
def rightRootMinus (c f0 : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 - 4 * f0)) / 2

theorem rightRootMinus_def (c f0 : ℝ) :
    rightRootMinus c f0 = (-c - Real.sqrt (c ^ 2 - 4 * f0)) / 2 := by rfl

@[simp]
theorem rightRootMinus_apply (c f0 : ℝ) :
    rightRootMinus c f0 = (-c - Real.sqrt (c ^ 2 - 4 * f0)) / 2 := by rfl

/-- Corrected underdamped frequency `α = √(4 f0 - c^2) / 2` (repairing line 330 of `\ref{an2}`,
where the square root was omitted). -/
def underdampedFreq (c f0 : ℝ) : ℝ := Real.sqrt (4 * f0 - c ^ 2) / 2

theorem underdampedFreq_def (c f0 : ℝ) :
    underdampedFreq c f0 = Real.sqrt (4 * f0 - c ^ 2) / 2 := by rfl

@[simp] theorem underdampedFreq_apply (c f0 : ℝ) :
    underdampedFreq c f0 = Real.sqrt (4 * f0 - c ^ 2) / 2 := by rfl

/-- Overdamped linearized tail (`\ref{can2}`, line 318):
`u(ξ) = A exp(s₃ ξ) + B exp(s₄ ξ)`. -/
def overdampedTail (c f0 A B ξ : ℝ) : ℝ :=
  A * Real.exp (rightRootPlus c f0 * ξ) + B * Real.exp (rightRootMinus c f0 * ξ)

theorem overdampedTail_def (c f0 A B : ℝ) :
    overdampedTail c f0 A B =
      fun ξ ↦ A * Real.exp (rightRootPlus c f0 * ξ) +
        B * Real.exp (rightRootMinus c f0 * ξ) := by rfl

@[simp] theorem overdampedTail_apply (c f0 A B ξ : ℝ) :
    overdampedTail c f0 A B ξ =
      A * Real.exp (rightRootPlus c f0 * ξ) + B * Real.exp (rightRootMinus c f0 * ξ) := by rfl

/-- Critically damped linearized tail (`\ref{n2}`, line 323):
`u(ξ) = exp(-c ξ / 2) * (A + B ξ)`. -/
def criticallyDampedTail (c A B ξ : ℝ) : ℝ := Real.exp (-c * ξ / 2) * (A + B * ξ)

theorem criticallyDampedTail_def (c A B : ℝ) :
    criticallyDampedTail c A B = fun ξ ↦ Real.exp (-c * ξ / 2) * (A + B * ξ) := by rfl

@[simp] theorem criticallyDampedTail_apply (c A B ξ : ℝ) :
    criticallyDampedTail c A B ξ = Real.exp (-c * ξ / 2) * (A + B * ξ) := by rfl

/-- Underdamped linearized tail (`\ref{an2}`, line 328) with the corrected frequency
`α = underdampedFreq c f0`: `u(ξ) = exp(-c ξ / 2) * (A cos(α ξ) + B sin(α ξ))`. -/
def underdampedTail (c f0 A B ξ : ℝ) : ℝ :=
  Real.exp (-c * ξ / 2) *
    (A * Real.cos (underdampedFreq c f0 * ξ) + B * Real.sin (underdampedFreq c f0 * ξ))

theorem underdampedTail_def (c f0 A B : ℝ) :
    underdampedTail c f0 A B = fun ξ ↦
      Real.exp (-c * ξ / 2) *
        (A * Real.cos (underdampedFreq c f0 * ξ) + B * Real.sin (underdampedFreq c f0 * ξ)) := by
  rfl

@[simp] theorem underdampedTail_apply (c f0 A B ξ : ℝ) :
    underdampedTail c f0 A B ξ =
      Real.exp (-c * ξ / 2) *
        (A * Real.cos (underdampedFreq c f0 * ξ) + B * Real.sin (underdampedFreq c f0 * ξ)) := by
  rfl

/-- `rightRootPlus c f0` solves `s^2 + c s + f0 = 0` whenever `4 f0 ≤ c^2`. -/
theorem rightRootPlus_charEq {c f0 : ℝ} (hdisc : 4 * f0 ≤ c ^ 2) :
    rightRootPlus c f0 ^ 2 + c * rightRootPlus c f0 + f0 = 0 := by
  rw [rightRootPlus_apply]
  have hsq : Real.sqrt (c ^ 2 - 4 * f0) ^ 2 = c ^ 2 - 4 * f0 := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  calc
    ((-c + Real.sqrt (c ^ 2 - 4 * f0)) / 2) ^ 2 +
        c * ((-c + Real.sqrt (c ^ 2 - 4 * f0)) / 2) + f0
      = (Real.sqrt (c ^ 2 - 4 * f0) ^ 2 - (c ^ 2 - 4 * f0)) / 4 := by ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- `rightRootMinus c f0` solves `s^2 + c s + f0 = 0` whenever `4 f0 ≤ c^2`. -/
theorem rightRootMinus_charEq {c f0 : ℝ} (hdisc : 4 * f0 ≤ c ^ 2) :
    rightRootMinus c f0 ^ 2 + c * rightRootMinus c f0 + f0 = 0 := by
  rw [rightRootMinus_apply]
  have hsq : Real.sqrt (c ^ 2 - 4 * f0) ^ 2 = c ^ 2 - 4 * f0 := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  calc
    ((-c - Real.sqrt (c ^ 2 - 4 * f0)) / 2) ^ 2 +
        c * ((-c - Real.sqrt (c ^ 2 - 4 * f0)) / 2) + f0
      = (Real.sqrt (c ^ 2 - 4 * f0) ^ 2 - (c ^ 2 - 4 * f0)) / 4 := by ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- In the overdamped regime `c > 0`, `f0 > 0`, `c^2 > 4 f0`, both characteristic roots are
strictly negative and satisfy `s₄ < s₃ < 0`. -/
theorem rightRootMinus_lt_rightRootPlus_lt_zero {c f0 : ℝ} (hc : 0 < c) (hf0 : 0 < f0)
    (hdisc : 4 * f0 < c ^ 2) :
    rightRootMinus c f0 < rightRootPlus c f0 ∧ rightRootPlus c f0 < 0 := by
  have hsqrt_pos : 0 < Real.sqrt (c ^ 2 - 4 * f0) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4 * f0) < c :=
    (Real.sqrt_lt (sub_nonneg.mpr hdisc.le) hc.le).mpr (by linarith)
  rw [rightRootMinus_apply, rightRootPlus_apply]
  constructor <;> linarith

private lemma hasDerivAt_exp_mul (r ξ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (r * x)) (r * Real.exp (r * ξ)) ξ :=
  (hasDerivAt_const_mul r).exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_half_mul (c ξ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x / 2)) ((-c / 2) * Real.exp (-c * ξ / 2)) ξ := by
  have hfun : (fun x : ℝ ↦ Real.exp (-c * x / 2)) = fun x : ℝ ↦ Real.exp ((-c / 2) * x) :=
    funext fun x ↦ by ring_nf
  rw [hfun, show -c * ξ / 2 = (-c / 2) * ξ by ring]
  exact hasDerivAt_exp_mul (-c / 2) ξ

private lemma overdampedTail_hasDerivAt (c f0 A B ξ : ℝ) :
    HasDerivAt (overdampedTail c f0 A B)
      (A * rightRootPlus c f0 * Real.exp (rightRootPlus c f0 * ξ) +
        B * rightRootMinus c f0 * Real.exp (rightRootMinus c f0 * ξ)) ξ := by
  rw [overdampedTail_def]
  have h1 := (hasDerivAt_exp_mul (rightRootPlus c f0) ξ).const_mul A
  have h2 := (hasDerivAt_exp_mul (rightRootMinus c f0) ξ).const_mul B
  exact (h1.add h2).congr_deriv (by ring)

/-- Every overdamped linear combination `\ref{can2}` solves the linearized ODE `\ref{vv}`:
`u''(ξ) + c u'(ξ) + f0 u(ξ) = 0`. -/
theorem overdampedTail_ode {c f0 : ℝ} (hdisc : 4 * f0 ≤ c ^ 2) (A B ξ : ℝ) :
    deriv (deriv (overdampedTail c f0 A B)) ξ +
        c * deriv (overdampedTail c f0 A B) ξ + f0 * overdampedTail c f0 A B ξ = 0 := by
  set s3 := rightRootPlus c f0
  set s4 := rightRootMinus c f0
  have hd1 : deriv (overdampedTail c f0 A B) =
      fun x ↦ A * s3 * Real.exp (s3 * x) + B * s4 * Real.exp (s4 * x) :=
    funext fun x ↦ (overdampedTail_hasDerivAt c f0 A B x).deriv
  have hd2 : HasDerivAt (deriv (overdampedTail c f0 A B))
      (A * s3 * (s3 * Real.exp (s3 * ξ)) + B * s4 * (s4 * Real.exp (s4 * ξ))) ξ := by
    rw [hd1]
    exact ((hasDerivAt_exp_mul s3 ξ).const_mul (A * s3)).add
      ((hasDerivAt_exp_mul s4 ξ).const_mul (B * s4))
  rw [hd2.deriv, (overdampedTail_hasDerivAt c f0 A B ξ).deriv, overdampedTail_apply]
  have hr3 := rightRootPlus_charEq hdisc
  have hr4 := rightRootMinus_charEq hdisc
  calc
    A * s3 * (s3 * Real.exp (s3 * ξ)) + B * s4 * (s4 * Real.exp (s4 * ξ)) +
        c * (A * s3 * Real.exp (s3 * ξ) + B * s4 * Real.exp (s4 * ξ)) +
        f0 * (A * Real.exp (s3 * ξ) + B * Real.exp (s4 * ξ))
      = A * Real.exp (s3 * ξ) * (s3 ^ 2 + c * s3 + f0) +
          B * Real.exp (s4 * ξ) * (s4 ^ 2 + c * s4 + f0) := by ring
    _ = 0 := by
      change A * Real.exp (s3 * ξ) * (rightRootPlus c f0 ^ 2 + c * rightRootPlus c f0 + f0) +
        B * Real.exp (s4 * ξ) * (rightRootMinus c f0 ^ 2 + c * rightRootMinus c f0 + f0) = 0
      rw [hr3, hr4]; ring

private lemma tendsto_exp_mul_atTop_of_neg {r : ℝ} (hr : r < 0) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (r * ξ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun ξ : ℝ ↦ (-r) * ξ) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop (neg_pos.mpr hr)
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun ξ ↦ by simp

/-- In the overdamped regime (`c > 0`, `f0 > 0`, `c^2 > 4 f0`), every solution `\ref{can2}`
decays to `0` as `ξ → +∞` regardless of `A` and `B`. -/
theorem overdampedTail_tendsto_atTop {c f0 : ℝ} (hc : 0 < c) (hf0 : 0 < f0)
    (hdisc : 4 * f0 < c ^ 2) (A B : ℝ) :
    Tendsto (overdampedTail c f0 A B) atTop (𝓝 0) := by
  obtain ⟨hs43, hs3⟩ := rightRootMinus_lt_rightRootPlus_lt_zero hc hf0 hdisc
  rw [overdampedTail_def]
  have h1 := (tendsto_exp_mul_atTop_of_neg hs3).const_mul A
  have h2 := (tendsto_exp_mul_atTop_of_neg (hs43.trans hs3)).const_mul B
  simpa using h1.add h2

private lemma criticallyDampedTail_hasDerivAt (c A B ξ : ℝ) :
    HasDerivAt (criticallyDampedTail c A B)
      (Real.exp (-c * ξ / 2) * (B - (c / 2) * (A + B * ξ))) ξ := by
  rw [criticallyDampedTail_def]
  have haff : HasDerivAt (fun x : ℝ ↦ A + B * x) B ξ := (hasDerivAt_const_mul B).const_add A
  exact ((hasDerivAt_exp_neg_half_mul c ξ).mul haff).congr_deriv (by ring)

/-- In the critically damped case `c^2 = 4 f0`, `u(ξ) = exp(-c ξ / 2) (A + B ξ)` (`\ref{n2}`)
solves `u''(ξ) + c u'(ξ) + f0 u(ξ) = 0` for all `ξ`. -/
theorem criticallyDampedTail_ode {c f0 : ℝ} (hdisc : c ^ 2 = 4 * f0) (A B ξ : ℝ) :
    deriv (deriv (criticallyDampedTail c A B)) ξ +
        c * deriv (criticallyDampedTail c A B) ξ + f0 * criticallyDampedTail c A B ξ = 0 := by
  have hd1 : deriv (criticallyDampedTail c A B) =
      fun x ↦ Real.exp (-c * x / 2) * (B - (c / 2) * (A + B * x)) :=
    funext fun x ↦ (criticallyDampedTail_hasDerivAt c A B x).deriv
  have hlin2 : HasDerivAt (fun x : ℝ ↦ B - (c / 2) * (A + B * x)) (-(c / 2 * B)) ξ :=
    (((hasDerivAt_const_mul B).const_add A).const_mul (c / 2)).const_sub B
  have hd2 : HasDerivAt (deriv (criticallyDampedTail c A B))
      ((-c / 2) * Real.exp (-c * ξ / 2) * (B - (c / 2) * (A + B * ξ)) +
        Real.exp (-c * ξ / 2) * (-(c / 2 * B))) ξ := by
    rw [hd1]; exact (hasDerivAt_exp_neg_half_mul c ξ).mul hlin2
  rw [hd2.deriv, (criticallyDampedTail_hasDerivAt c A B ξ).deriv, criticallyDampedTail_apply]
  rw [show f0 = c ^ 2 / 4 by linarith]
  ring

/-- For `c > 0`, the critically damped solution `\ref{n2}` satisfies `u(ξ) → 0` as `ξ → +∞`
for any `A, B`. -/
theorem criticallyDampedTail_tendsto_atTop {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    Tendsto (criticallyDampedTail c A B) atTop (𝓝 0) := by
  rw [criticallyDampedTail_def]
  have hc2 : 0 < c / 2 := half_pos hc
  have hexp0 : Tendsto (fun ξ : ℝ ↦ Real.exp (-(c / 2) * ξ)) atTop (𝓝 0) :=
    tendsto_exp_mul_atTop_of_neg (neg_lt_zero.mpr hc2)
  have h1 : Tendsto (fun ξ : ℝ ↦ Real.exp (-c * ξ / 2) * A) atTop (𝓝 0) := by
    simpa [show ∀ ξ : ℝ, -(c / 2) * ξ = -c * ξ / 2 by intro ξ; ring] using hexp0.mul_const A
  have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlin : Tendsto (fun ξ : ℝ ↦ (c / 2) * ξ) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop hc2
  have hcomp : Tendsto (fun ξ : ℝ ↦ ((c / 2) * ξ) * Real.exp (-((c / 2) * ξ))) atTop (𝓝 0) :=
    (hpow.comp hlin).congr fun ξ ↦ by simp
  have h2 : Tendsto (fun ξ : ℝ ↦ Real.exp (-c * ξ / 2) * (B * ξ)) atTop (𝓝 0) := by
    have h := hcomp.const_mul (2 * B / c)
    rw [mul_zero] at h
    refine h.congr fun ξ ↦ ?_
    have hc_ne : c ≠ 0 := hc.ne'
    calc
      (2 * B / c) * ((c / 2) * ξ * Real.exp (-((c / 2) * ξ)))
        = B * ξ * Real.exp (-((c / 2) * ξ)) := by field_simp [hc_ne]
      _ = Real.exp (-c * ξ / 2) * (B * ξ) := by
        rw [show -((c / 2) * ξ) = -c * ξ / 2 by ring, mul_comm (Real.exp (-c * ξ / 2))]
  simpa [mul_add] using h1.add h2

private lemma underdampedTail_hasDerivAt (c f0 A B ξ : ℝ) :
    HasDerivAt (underdampedTail c f0 A B)
      (Real.exp (-c * ξ / 2) *
        ((-(c / 2) * A + underdampedFreq c f0 * B) * Real.cos (underdampedFreq c f0 * ξ) +
          (-(c / 2) * B - underdampedFreq c f0 * A) *
            Real.sin (underdampedFreq c f0 * ξ))) ξ := by
  set α := underdampedFreq c f0
  rw [underdampedTail_def]
  have hα : HasDerivAt (fun x : ℝ ↦ α * x) α ξ := hasDerivAt_const_mul α
  have hosc : HasDerivAt (fun x : ℝ ↦ A * Real.cos (α * x) + B * Real.sin (α * x))
      (A * (-Real.sin (α * ξ) * α) + B * (Real.cos (α * ξ) * α)) ξ :=
    (hα.cos.const_mul A).add (hα.sin.const_mul B)
  exact ((hasDerivAt_exp_neg_half_mul c ξ).mul hosc).congr_deriv (by ring)

/-- In the underdamped case `c^2 ≤ 4 f0`, `underdampedTail` (with the corrected frequency
`α = √(4 f0 - c^2) / 2`) solves `u''(ξ) + c u'(ξ) + f0 u(ξ) = 0` everywhere. -/
theorem underdampedTail_ode {c f0 : ℝ} (hdisc : c ^ 2 ≤ 4 * f0) (A B ξ : ℝ) :
    deriv (deriv (underdampedTail c f0 A B)) ξ +
        c * deriv (underdampedTail c f0 A B) ξ + f0 * underdampedTail c f0 A B ξ = 0 := by
  set α := underdampedFreq c f0
  set A1 := -(c / 2) * A + α * B
  set B1 := -(c / 2) * B - α * A
  have hd1 : deriv (underdampedTail c f0 A B) =
      fun x ↦ Real.exp (-c * x / 2) * (A1 * Real.cos (α * x) + B1 * Real.sin (α * x)) :=
    funext fun x ↦ (underdampedTail_hasDerivAt c f0 A B x).deriv
  have hα : HasDerivAt (fun x : ℝ ↦ α * x) α ξ := hasDerivAt_const_mul α
  have hosc : HasDerivAt (fun x : ℝ ↦ A1 * Real.cos (α * x) + B1 * Real.sin (α * x))
      (A1 * (-Real.sin (α * ξ) * α) + B1 * (Real.cos (α * ξ) * α)) ξ :=
    (hα.cos.const_mul A1).add (hα.sin.const_mul B1)
  have hd2 : HasDerivAt (deriv (underdampedTail c f0 A B))
      ((-c / 2) * Real.exp (-c * ξ / 2) * (A1 * Real.cos (α * ξ) + B1 * Real.sin (α * ξ)) +
        Real.exp (-c * ξ / 2) *
          (A1 * (-Real.sin (α * ξ) * α) + B1 * (Real.cos (α * ξ) * α))) ξ := by
    rw [hd1]; exact (hasDerivAt_exp_neg_half_mul c ξ).mul hosc
  rw [hd2.deriv, (underdampedTail_hasDerivAt c f0 A B ξ).deriv, underdampedTail_apply]
  have hα_sq : α ^ 2 = (4 * f0 - c ^ 2) / 4 := by
    dsimp only [α]
    rw [underdampedFreq_apply, div_pow, Real.sq_sqrt (sub_nonneg.mpr hdisc)]
    ring
  have hcoeff : c ^ 2 / 4 + α ^ 2 = f0 := by linarith [hα_sq]
  calc
    (-c / 2) * Real.exp (-c * ξ / 2) * (A1 * Real.cos (α * ξ) + B1 * Real.sin (α * ξ)) +
        Real.exp (-c * ξ / 2) * (A1 * (-Real.sin (α * ξ) * α) + B1 * (Real.cos (α * ξ) * α)) +
        c * (Real.exp (-c * ξ / 2) * (A1 * Real.cos (α * ξ) + B1 * Real.sin (α * ξ))) +
        f0 * (Real.exp (-c * ξ / 2) * (A * Real.cos (α * ξ) + B * Real.sin (α * ξ)))
      = Real.exp (-c * ξ / 2) * (f0 - (c ^ 2 / 4 + α ^ 2)) *
          (A * Real.cos (α * ξ) + B * Real.sin (α * ξ)) := by dsimp only [A1, B1]; ring
    _ = 0 := by rw [hcoeff, sub_self, mul_zero, zero_mul]

/-- For `c > 0`, the underdamped solution `\ref{an2}` tends to `0` as `ξ → +∞`
for any constants `A` and `B`. -/
theorem underdampedTail_tendsto_atTop {c : ℝ} (hc : 0 < c) (f0 A B : ℝ) :
    Tendsto (underdampedTail c f0 A B) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun ξ : ℝ ↦ Real.exp (-c * ξ / 2)) atTop (𝓝 0) := by
    refine (tendsto_exp_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc))).congr fun ξ ↦ ?_
    ring_nf
  have hbound : ∀ ξ : ℝ,
      -(Real.exp (-c * ξ / 2) * (|A| + |B|)) ≤ underdampedTail c f0 A B ξ ∧
        underdampedTail c f0 A B ξ ≤ Real.exp (-c * ξ / 2) * (|A| + |B|) := fun ξ ↦ by
    have hexp_pos : 0 ≤ Real.exp (-c * ξ / 2) := (Real.exp_pos _).le
    have hosc :
        |A * Real.cos (underdampedFreq c f0 * ξ) + B * Real.sin (underdampedFreq c f0 * ξ)| ≤
          |A| + |B| := by
      calc
        |A * Real.cos (underdampedFreq c f0 * ξ) + B * Real.sin (underdampedFreq c f0 * ξ)|
          ≤ |A * Real.cos (underdampedFreq c f0 * ξ)| +
              |B * Real.sin (underdampedFreq c f0 * ξ)| := abs_add_le _ _
        _ = |A| * |Real.cos (underdampedFreq c f0 * ξ)| +
              |B| * |Real.sin (underdampedFreq c f0 * ξ)| := by rw [abs_mul, abs_mul]
        _ ≤ |A| * 1 + |B| * 1 := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
        _ = |A| + |B| := by ring
    have habs : |underdampedTail c f0 A B ξ| ≤ Real.exp (-c * ξ / 2) * (|A| + |B|) := by
      rw [underdampedTail_apply, abs_mul, abs_of_nonneg hexp_pos]
      exact mul_le_mul_of_nonneg_left hosc hexp_pos
    exact abs_le.mp habs
  have hup : Tendsto (fun ξ : ℝ ↦ Real.exp (-c * ξ / 2) * (|A| + |B|)) atTop (𝓝 0) := by
    simpa using hexp0.mul_const (|A| + |B|)
  have hlo : Tendsto (fun ξ : ℝ ↦ -(Real.exp (-c * ξ / 2) * (|A| + |B|))) atTop (𝓝 0) := by
    simpa using hup.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
    (fun ξ ↦ (hbound ξ).1) (fun ξ ↦ (hbound ξ).2)

/-- Sign-change oscillation theorem (lines 395–397): in the underdamped regime `c^2 < 4 f0`,
every nontrivial solution (`(A, B) ≠ (0, 0)`) takes strictly negative values at arbitrarily large
`ξ`. -/
theorem underdampedTail_sign_change {c f0 A B : ℝ} (hdisc : c ^ 2 < 4 * f0)
    (hAB : A ≠ 0 ∨ B ≠ 0) (M : ℝ) :
    ∃ ξ > M, underdampedTail c f0 A B ξ < 0 := by
  set α := underdampedFreq c f0
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hdisc)) two_pos
  have htarget_exists : ∃ θ : ℝ, A * Real.cos θ + B * Real.sin θ < 0 := by
    by_cases hA : A ≠ 0
    · rcases lt_or_gt_of_ne hA with hAn | hAp
      · exact ⟨0, by simpa [Real.cos_zero, Real.sin_zero] using hAn⟩
      · exact ⟨Real.pi, by simpa [Real.cos_pi, Real.sin_pi] using neg_lt_zero.mpr hAp⟩
    · have hB : B ≠ 0 := hAB.resolve_left hA
      rcases lt_or_gt_of_ne hB with hBn | hBp
      · exact ⟨Real.pi / 2, by simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hBn⟩
      · exact ⟨-(Real.pi / 2), by
          simpa [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] using
            neg_lt_zero.mpr hBp⟩
  obtain ⟨θ, hθ⟩ := htarget_exists
  obtain ⟨k, hk⟩ := exists_nat_gt ((α * M - θ) / (2 * Real.pi))
  set ξ : ℝ := (θ + (k : ℝ) * (2 * Real.pi)) / α
  have hξ_gt : M < ξ := by
    have hk_mul : α * M - θ < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hk
    exact (lt_div_iff₀ hα_pos).mpr (by linarith)
  refine ⟨ξ, hξ_gt, ?_⟩
  rw [underdampedTail_apply]
  have hαξ : α * ξ = θ + (k : ℝ) * (2 * Real.pi) := mul_div_cancel₀ _ hα_pos.ne'
  have hosc : A * Real.cos (α * ξ) + B * Real.sin (α * ξ) = A * Real.cos θ + B * Real.sin θ := by
    rw [hαξ, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  change Real.exp (-c * ξ / 2) * (A * Real.cos (α * ξ) + B * Real.sin (α * ξ)) < 0
  rw [hosc]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hθ

/-- Compiling counterexample to line 330 (`\ref{an2}`), where the paper omitted the square root
and wrote `α = (4 F'(0) - c^2) / 2`. At `f0 = 1`, `c = 0`, `A = 1`, `B = 0`, the paper's
formula gives `u(ξ) = cos(2 ξ)` which fails `u''(0) + 0 u'(0) + 1 u(0) = 0`. -/
theorem underdampedPaperFreq_counterexample :
    let f0 : ℝ := 1
    let c : ℝ := 0
    let α_paper : ℝ := (4 * f0 - c ^ 2) / 2
    let u : ℝ → ℝ := fun ξ ↦ Real.exp (-c * ξ / 2) * (1 * Real.cos (α_paper * ξ) +
      0 * Real.sin (α_paper * ξ))
    deriv (deriv u) 0 + c * deriv u 0 + f0 * u 0 ≠ 0 := by
  intro f0 c α_paper u
  have hα : α_paper = 2 := by dsimp only [α_paper, f0, c]; norm_num
  have hu_eq : u = fun ξ ↦ Real.cos (2 * ξ) := by ext ξ; simp [u, hα, c]
  rw [hu_eq]
  have hd1 : deriv (fun ξ : ℝ ↦ Real.cos (2 * ξ)) = fun ξ ↦ -2 * Real.sin (2 * ξ) := by
    ext ξ; exact ((hasDerivAt_const_mul (2 : ℝ)).cos.congr_deriv (by ring)).deriv
  have hd2 : HasDerivAt (deriv (fun ξ : ℝ ↦ Real.cos (2 * ξ))) (-4 * Real.cos (2 * (0 : ℝ))) 0 := by
    rw [hd1]; exact ((hasDerivAt_const_mul (2 : ℝ)).sin.const_mul (-2 : ℝ)).congr_deriv (by ring)
  rw [hd2.deriv, hd1]
  simp only [c, f0, mul_zero, Real.cos_zero, Real.sin_zero]
  norm_num

/-! ### Characteristic roots and linearized ODE solutions as `ξ → -∞` -/

/-- Positive characteristic root `s₁ = (-c + √(c^2 + 4 |F'(1)|)) / 2` of
`s^2 + c s - |F'(1)| = 0` (correcting the sign error in `\ref{12}`, line 292). -/
def leftRootPos (c absF1 : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2

theorem leftRootPos_def (c absF1 : ℝ) :
    leftRootPos c absF1 = (-c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2 := by rfl

@[simp] theorem leftRootPos_apply (c absF1 : ℝ) :
    leftRootPos c absF1 = (-c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2 := by rfl

/-- Negative characteristic root `s₂ = (-c - √(c^2 + 4 |F'(1)|)) / 2` of
`s^2 + c s - |F'(1)| = 0` (correcting the sign error in `\ref{12}`, line 293). -/
def leftRootNeg (c absF1 : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 + 4 * absF1)) / 2

theorem leftRootNeg_def (c absF1 : ℝ) :
    leftRootNeg c absF1 = (-c - Real.sqrt (c ^ 2 + 4 * absF1)) / 2 := by rfl

@[simp] theorem leftRootNeg_apply (c absF1 : ℝ) :
    leftRootNeg c absF1 = (-c - Real.sqrt (c ^ 2 + 4 * absF1)) / 2 := by rfl

/-- General solution (`\ref{can}`, line 282) of `v''(ξ) + c v'(ξ) - absF1 v(ξ) = 0`:
`v(ξ) = A exp(s₁ ξ) + B exp(s₂ ξ)`. -/
def leftLinearTail (c absF1 A B ξ : ℝ) : ℝ :=
  A * Real.exp (leftRootPos c absF1 * ξ) + B * Real.exp (leftRootNeg c absF1 * ξ)

theorem leftLinearTail_def (c absF1 A B : ℝ) :
    leftLinearTail c absF1 A B = fun ξ ↦
      A * Real.exp (leftRootPos c absF1 * ξ) + B * Real.exp (leftRootNeg c absF1 * ξ) := by rfl

@[simp] theorem leftLinearTail_apply (c absF1 A B ξ : ℝ) :
    leftLinearTail c absF1 A B ξ =
      A * Real.exp (leftRootPos c absF1 * ξ) + B * Real.exp (leftRootNeg c absF1 * ξ) := by rfl

/-- `leftRootPos c absF1` solves `s^2 + c s - absF1 = 0` whenever `0 ≤ c^2 + 4 absF1`. -/
theorem leftRootPos_charEq {c absF1 : ℝ} (hnonneg : 0 ≤ c ^ 2 + 4 * absF1) :
    leftRootPos c absF1 ^ 2 + c * leftRootPos c absF1 - absF1 = 0 := by
  rw [leftRootPos_apply]
  have hsq : Real.sqrt (c ^ 2 + 4 * absF1) ^ 2 = c ^ 2 + 4 * absF1 := Real.sq_sqrt hnonneg
  calc
    ((-c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2) ^ 2 +
        c * ((-c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2) - absF1
      = (Real.sqrt (c ^ 2 + 4 * absF1) ^ 2 - (c ^ 2 + 4 * absF1)) / 4 := by ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- `leftRootNeg c absF1` solves `s^2 + c s - absF1 = 0` whenever `0 ≤ c^2 + 4 absF1`. -/
theorem leftRootNeg_charEq {c absF1 : ℝ} (hnonneg : 0 ≤ c ^ 2 + 4 * absF1) :
    leftRootNeg c absF1 ^ 2 + c * leftRootNeg c absF1 - absF1 = 0 := by
  rw [leftRootNeg_apply]
  have hsq : Real.sqrt (c ^ 2 + 4 * absF1) ^ 2 = c ^ 2 + 4 * absF1 := Real.sq_sqrt hnonneg
  calc
    ((-c - Real.sqrt (c ^ 2 + 4 * absF1)) / 2) ^ 2 +
        c * ((-c - Real.sqrt (c ^ 2 + 4 * absF1)) / 2) - absF1
      = (Real.sqrt (c ^ 2 + 4 * absF1) ^ 2 - (c ^ 2 + 4 * absF1)) / 4 := by ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- For `absF1 > 0` (and any `c`, in particular `c > 0`), `leftRootNeg < 0 < leftRootPos`. -/
theorem leftRootNeg_lt_zero_lt_leftRootPos (c : ℝ) {absF1 : ℝ} (habs : 0 < absF1) :
    leftRootNeg c absF1 < 0 ∧ 0 < leftRootPos c absF1 := by
  have hlt : |c| < Real.sqrt (c ^ 2 + 4 * absF1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  have hle1 : c ≤ |c| := le_abs_self c
  have hle2 : -c ≤ |c| := neg_le_abs c
  rw [leftRootNeg_apply, leftRootPos_apply]
  constructor <;> linarith

private lemma leftLinearTail_hasDerivAt (c absF1 A B ξ : ℝ) :
    HasDerivAt (leftLinearTail c absF1 A B)
      (A * leftRootPos c absF1 * Real.exp (leftRootPos c absF1 * ξ) +
        B * leftRootNeg c absF1 * Real.exp (leftRootNeg c absF1 * ξ)) ξ := by
  rw [leftLinearTail_def]
  have h1 := (hasDerivAt_exp_mul (leftRootPos c absF1) ξ).const_mul A
  have h2 := (hasDerivAt_exp_mul (leftRootNeg c absF1) ξ).const_mul B
  exact (h1.add h2).congr_deriv (by ring)

/-- `leftLinearTail` solves the linearized ODE `\ref{vvv}`:
`v''(ξ) + c v'(ξ) - absF1 v(ξ) = 0`. -/
theorem leftLinearTail_ode (c : ℝ) {absF1 : ℝ} (habs : 0 ≤ absF1) (A B ξ : ℝ) :
    deriv (deriv (leftLinearTail c absF1 A B)) ξ +
        c * deriv (leftLinearTail c absF1 A B) ξ - absF1 * leftLinearTail c absF1 A B ξ = 0 := by
  set s1 := leftRootPos c absF1
  set s2 := leftRootNeg c absF1
  have hd1 : deriv (leftLinearTail c absF1 A B) =
      fun x ↦ A * s1 * Real.exp (s1 * x) + B * s2 * Real.exp (s2 * x) :=
    funext fun x ↦ (leftLinearTail_hasDerivAt c absF1 A B x).deriv
  have hd2 : HasDerivAt (deriv (leftLinearTail c absF1 A B))
      (A * s1 * (s1 * Real.exp (s1 * ξ)) + B * s2 * (s2 * Real.exp (s2 * ξ))) ξ := by
    rw [hd1]
    exact ((hasDerivAt_exp_mul s1 ξ).const_mul (A * s1)).add
      ((hasDerivAt_exp_mul s2 ξ).const_mul (B * s2))
  rw [hd2.deriv, (leftLinearTail_hasDerivAt c absF1 A B ξ).deriv, leftLinearTail_apply]
  have hnonneg : 0 ≤ c ^ 2 + 4 * absF1 := by positivity
  have hr1 := leftRootPos_charEq hnonneg
  have hr2 := leftRootNeg_charEq hnonneg
  calc
    A * s1 * (s1 * Real.exp (s1 * ξ)) + B * s2 * (s2 * Real.exp (s2 * ξ)) +
        c * (A * s1 * Real.exp (s1 * ξ) + B * s2 * Real.exp (s2 * ξ)) -
        absF1 * (A * Real.exp (s1 * ξ) + B * Real.exp (s2 * ξ))
      = A * Real.exp (s1 * ξ) * (s1 ^ 2 + c * s1 - absF1) +
          B * Real.exp (s2 * ξ) * (s2 ^ 2 + c * s2 - absF1) := by ring
    _ = 0 := by
      change A * Real.exp (s1 * ξ) * (leftRootPos c absF1 ^ 2 + c * leftRootPos c absF1 - absF1) +
        B * Real.exp (s2 * ξ) *
          (leftRootNeg c absF1 ^ 2 + c * leftRootNeg c absF1 - absF1) = 0
      rw [hr1, hr2]; ring

private lemma tendsto_exp_mul_atBot_of_pos {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (r * ξ)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hr Filter.tendsto_id)

private lemma tendsto_exp_mul_atBot_of_neg {r : ℝ} (hr : r < 0) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (r * ξ)) atBot atTop :=
  Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atBot_of_neg hr Filter.tendsto_id)

/-- Justification of `\ref{cand}` (line 296–300): for `absF1 > 0`, `leftLinearTail c absF1 A B`
tends to `0` as `ξ → -∞` if and only if `B = 0`. -/
theorem leftLinearTail_tendsto_atBot_iff (c : ℝ) {absF1 : ℝ} (habs : 0 < absF1) (A B : ℝ) :
    Tendsto (leftLinearTail c absF1 A B) atBot (𝓝 0) ↔ B = 0 := by
  obtain ⟨hs2, hs1⟩ := leftRootNeg_lt_zero_lt_leftRootPos c habs
  have hA : Tendsto (fun ξ : ℝ ↦ A * Real.exp (leftRootPos c absF1 * ξ)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_mul_atBot_of_pos hs1).const_mul A
  constructor
  · intro hlim
    by_contra hB
    have hdiff : Tendsto (fun ξ : ℝ ↦ B * Real.exp (leftRootNeg c absF1 * ξ)) atBot (𝓝 0) := by
      have h := hlim.sub hA
      simp only [sub_zero, leftLinearTail_apply] at h
      exact h.congr fun ξ ↦ by ring
    have hexp2 : Tendsto (fun ξ : ℝ ↦ Real.exp (leftRootNeg c absF1 * ξ)) atBot (𝓝 0) := by
      have h := hdiff.const_mul B⁻¹
      simp only [mul_zero] at h
      exact h.congr fun ξ ↦ by field_simp [hB]
    exact not_tendsto_atTop_of_tendsto_nhds hexp2 (tendsto_exp_mul_atBot_of_neg hs2)
  · rintro rfl; rw [leftLinearTail_def]; simpa using hA

/-- Exact algebraic phase function from Section 2 (`\ref{pmx}`, line 220):
`p₀(u) = (1 / √(n + 1)) u (u^n - 1)`. -/
def exactAbelPhase (n u : ℝ) : ℝ := (1 / Real.sqrt (n + 1)) * u * (u ^ n - 1)

theorem exactAbelPhase_def (n : ℝ) :
    exactAbelPhase n = fun u ↦ (1 / Real.sqrt (n + 1)) * u * (u ^ n - 1) := by rfl

@[simp] theorem exactAbelPhase_apply (n u : ℝ) :
    exactAbelPhase n u = (1 / Real.sqrt (n + 1)) * u * (u ^ n - 1) := by rfl

/-- Compiling counterexample to lines 286 and 292 (`\ref{12}`): the paper wrote the
characteristic equation for `v'' + c v' - |F'(1)| v = 0` with `-c s` instead of `+c s`, giving
`s₁_paper = (c + √(c^2 + 4 |F'(1)|)) / 2`. For `n = 1`, `a = 1`, `c = 3 / √2`, `|F'(1)| = 2`,
`s₁_paper = 4 / √2 ≠ 1 / √2 = p₀'(1)`. -/
theorem leftPaperRoot_counterexample :
    let n : ℝ := 1
    let a : ℝ := 1
    let c : ℝ := 1 / Real.sqrt (n + 1) + a * Real.sqrt (n + 1)
    let absF1 : ℝ := n * (1 + a)
    let s1_paper : ℝ := (c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2
    s1_paper ≠ deriv (exactAbelPhase n) 1 := by
  intro n a c absF1 s1_paper
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hderiv : deriv (exactAbelPhase 1) 1 = 1 / Real.sqrt 2 := by
    have hfun : exactAbelPhase 1 = fun u : ℝ ↦ (1 / Real.sqrt 2) * (u ^ 2 - u) := by
      ext u; rw [exactAbelPhase_apply]; norm_num; ring
    rw [hfun]
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    exact ((hsq.sub (hasDerivAt_id (1 : ℝ))).const_mul (1 / Real.sqrt 2)).deriv.trans (by ring)
  have hc_val : c = 3 / Real.sqrt 2 := by
    dsimp only [c, n, a]; rw [show (1 : ℝ) + 1 = 2 by norm_num]
    field_simp [hsqrt2_pos.ne']; rw [hsqrt2_sq]; ring
  have habs_val : absF1 = 2 := by dsimp only [absF1, n, a]; norm_num
  have hdisc_val : c ^ 2 + 4 * absF1 = (5 / Real.sqrt 2) ^ 2 := by
    rw [hc_val, habs_val, div_pow, div_pow, hsqrt2_sq]; ring
  have hs1_val : s1_paper = 4 / Real.sqrt 2 := by
    change (c + Real.sqrt (c ^ 2 + 4 * absF1)) / 2 = 4 / Real.sqrt 2
    rw [hdisc_val, Real.sqrt_sq (by positivity), hc_val]; ring
  change s1_paper ≠ deriv (exactAbelPhase 1) 1
  rw [hs1_val, hderiv]
  exact fun heq ↦ (by norm_num : (4 : ℝ) ≠ 1) ((div_left_inj₀ hsqrt2_pos.ne').mp heq)

/-! ### Asymptotic Abel equations near `u = 1` and `u = 0` -/

/-- Linear ansatz near `u = 1` (`\ref{pp7}`–`\ref{coco22}`, lines 340–359): `p(u) = s (u - 1)`
solves `p(u) p'(u) + c p(u) = absF1 (u - 1)` (since `-F(u) ≈ -F'(1)(u - 1) = |F'(1)|(u - 1)`) for
all `u` if and only if `s^2 + c s - absF1 = 0`. -/
theorem abelNearOne_linear_iff (s c absF1 : ℝ) :
    (∀ u : ℝ,
        (s * (u - 1)) * deriv (fun x : ℝ ↦ s * (x - 1)) u + c * (s * (u - 1)) =
          absF1 * (u - 1)) ↔ s ^ 2 + c * s - absF1 = 0 := by
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ s * (x - 1)) u = s := fun u ↦
    (by simpa using ((hasDerivAt_id u).sub_const 1).const_mul s :
      HasDerivAt (fun x : ℝ ↦ s * (x - 1)) s u).deriv
  constructor
  · intro h; have h2 := h 2; rw [hderiv 2] at h2
    calc
      s ^ 2 + c * s - absF1 = s * (2 - 1) * s + c * (s * (2 - 1)) - absF1 * (2 - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h2
  · intro hroot u; rw [hderiv u]
    have hmul : s ^ 2 + c * s = absF1 := sub_eq_zero.mp hroot
    calc s * (u - 1) * s + c * (s * (u - 1)) = (s ^ 2 + c * s) * (u - 1) := by ring
      _ = absF1 * (u - 1) := by rw [hmul]

/-- Linear ansatz near `u = 0` (`\ref{pp8}`, `\ref{tw}`, lines 364–375): `p(u) = s u` solves
`p(u) p'(u) + c p(u) = -f0 u` for all `u` if and only if `s^2 + c s + f0 = 0`. -/
theorem abelNearZero_linear_iff (s c f0 : ℝ) :
    (∀ u : ℝ, (s * u) * deriv (fun x : ℝ ↦ s * x) u + c * (s * u) = -f0 * u) ↔
      s ^ 2 + c * s + f0 = 0 := by
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ s * x) u = s := fun u ↦ (hasDerivAt_const_mul s).deriv
  constructor
  · intro h; have h1 := h 1; rw [hderiv 1] at h1; linarith
  · intro hroot u; rw [hderiv u]
    have hmul : s ^ 2 + c * s = -f0 := eq_neg_of_add_eq_zero_left hroot
    calc s * u * s + c * (s * u) = (s ^ 2 + c * s) * u := by ring
      _ = -f0 * u := by rw [hmul]

/-- Derivative of `exactAbelPhase n` at `u = 1`: `p₀'(1) = n / √(n + 1)`. -/
theorem exactAbelPhase_deriv_one {n : ℝ} (_hn : 0 < n) :
    deriv (exactAbelPhase n) 1 = n / Real.sqrt (n + 1) := by
  rw [exactAbelPhase_def]
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ n - 1) (n * (1 : ℝ) ^ (n - 1)) 1 :=
    (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := n) (Or.inl one_ne_zero)).sub_const 1
  have hlin : HasDerivAt (fun u : ℝ ↦ (1 / Real.sqrt (n + 1)) * u) (1 / Real.sqrt (n + 1)) 1 :=
    hasDerivAt_const_mul _
  have hmul : HasDerivAt (fun u : ℝ ↦ (1 / Real.sqrt (n + 1)) * u * (u ^ n - 1))
      ((1 / Real.sqrt (n + 1)) * ((1 : ℝ) ^ n - 1) +
        (1 / Real.sqrt (n + 1)) * 1 * (n * (1 : ℝ) ^ (n - 1))) 1 :=
    (hlin.mul hrpow).congr_deriv (by ring)
  rw [hmul.deriv, Real.one_rpow, Real.one_rpow]; ring

/-- Slope matching at `u = 1` (`\ref{coco22}`, line 361): for `n > 0`, `a ≥ 0`,
`c₀ = 1 / √(n + 1) + a √(n + 1)`, and `absF1 = n (1 + a)`, `p₀'(1)` equals the positive root
`leftRootPos c₀ absF1`. -/
theorem exactAbelPhase_deriv_one_eq_leftRootPos {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    let c0 := 1 / Real.sqrt (n + 1) + a * Real.sqrt (n + 1)
    let absF1 := n * (1 + a)
    deriv (exactAbelPhase n) 1 = leftRootPos c0 absF1 := by
  intro c0 absF1
  rw [exactAbelPhase_deriv_one hn, leftRootPos_apply]
  have hnp1 : 0 < n + 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr hnp1
  have hsqrt_sq : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt hnp1.le
  set S := Real.sqrt (n + 1)
  have htarget_nonneg : 0 ≤ (2 * n + 1) / S + a * S := by positivity
  have hdisc : c0 ^ 2 + 4 * absF1 = ((2 * n + 1) / S + a * S) ^ 2 := by
    dsimp only [c0, absF1]
    change (1 / S + a * S) ^ 2 + 4 * (n * (1 + a)) = ((2 * n + 1) / S + a * S) ^ 2
    field_simp [hsqrt_pos.ne']; rw [show S ^ 2 = n + 1 from hsqrt_sq]; ring
  rw [hdisc, Real.sqrt_sq htarget_nonneg]; dsimp only [c0]
  change n / S = (-(1 / S + a * S) + ((2 * n + 1) / S + a * S)) / 2; ring

/-- The exact roots (`\ref{tw}`, lines 382–383) at `u = 0` for `f0 = a` and
`c₀ = 1 / √(n + 1) + a √(n + 1)` when `n > 0` and `a ≥ 0`, noting that
`a √(n + 1) ≥ 1 / √(n + 1)` determines which of `s₃, s₄` equals `-1 / √(n + 1)` vs
`-a √(n + 1)`. -/
theorem abelNearZero_exact_roots {n a : ℝ} (hn : 0 < n) (_ha : 0 ≤ a) :
    let c0 := 1 / Real.sqrt (n + 1) + a * Real.sqrt (n + 1)
    let r1 := -1 / Real.sqrt (n + 1)
    let r2 := -a * Real.sqrt (n + 1)
    (r1 ^ 2 + c0 * r1 + a = 0 ∧ r2 ^ 2 + c0 * r2 + a = 0) ∧
      ((1 ≤ a * (n + 1) → rightRootPlus c0 a = r1 ∧ rightRootMinus c0 a = r2) ∧
        (a * (n + 1) ≤ 1 → rightRootPlus c0 a = r2 ∧ rightRootMinus c0 a = r1)) := by
  intro c0 r1 r2
  have hnp1 : 0 < n + 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr hnp1
  have hne : Real.sqrt (n + 1) ≠ 0 := hsqrt_pos.ne'
  set S := Real.sqrt (n + 1)
  have hquad1 : r1 ^ 2 + c0 * r1 + a = 0 := by
    dsimp only [r1, c0]; change (-1 / S) ^ 2 + (1 / S + a * S) * (-1 / S) + a = 0
    field_simp [hne]; ring
  have hquad2 : r2 ^ 2 + c0 * r2 + a = 0 := by
    dsimp only [r2, c0]; change (-a * S) ^ 2 + (1 / S + a * S) * (-a * S) + a = 0
    field_simp [hne]; ring
  have hdisc : c0 ^ 2 - 4 * a = (a * S - 1 / S) ^ 2 := by
    dsimp only [c0]; change (1 / S + a * S) ^ 2 - 4 * a = (a * S - 1 / S) ^ 2
    field_simp [hne]; ring
  refine ⟨⟨hquad1, hquad2⟩, ?_, ?_⟩
  · intro hge
    have hdiff_nonneg : 0 ≤ a * S - 1 / S := by
      have hmul : 1 ≤ a * (S * S) := by rwa [Real.mul_self_sqrt hnp1.le]
      have hdiv : 1 / S ≤ a * S := by rw [div_le_iff₀ hsqrt_pos]; linarith
      linarith
    rw [rightRootPlus_apply, rightRootMinus_apply, hdisc, Real.sqrt_sq hdiff_nonneg]
    dsimp only [c0, r1, r2]
    change (-(1 / S + a * S) + (a * S - 1 / S)) / 2 = -1 / S ∧
      (-(1 / S + a * S) - (a * S - 1 / S)) / 2 = -a * S
    constructor <;> ring
  · intro hle
    have hdiff_nonneg : 0 ≤ 1 / S - a * S := by
      have hmul : a * (S * S) ≤ 1 := by rwa [Real.mul_self_sqrt hnp1.le]
      have hdiv : a * S ≤ 1 / S := by rw [le_div_iff₀ hsqrt_pos]; linarith
      linarith
    have hdisc' : c0 ^ 2 - 4 * a = (1 / S - a * S) ^ 2 := by rw [hdisc]; ring
    rw [rightRootPlus_apply, rightRootMinus_apply, hdisc', Real.sqrt_sq hdiff_nonneg]
    dsimp only [c0, r1, r2]
    change (-(1 / S + a * S) + (1 / S - a * S)) / 2 = -a * S ∧
      (-(1 / S + a * S) - (1 / S - a * S)) / 2 = -1 / S
    constructor <;> ring

/-- Derivative of `exactAbelPhase n` at `u = 0` (`\ref{333}`, line 386):
`HasDerivWithinAt (exactAbelPhase n) (-1 / √(n + 1)) (Ici 0) 0` for every `n > 0`. -/
theorem exactAbelPhase_hasDerivWithinAt_zero {n : ℝ} (hn : 0 < n) :
    HasDerivWithinAt (exactAbelPhase n) (-1 / Real.sqrt (n + 1)) (Ici 0) 0 := by
  rw [exactAbelPhase_def, hasDerivWithinAt_iff_tendsto_slope]
  have hset : (Ici (0 : ℝ) \ {0}) = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hset]
  have hslope_eq : (fun u : ℝ ↦
      slope (fun x ↦ 1 / Real.sqrt (n + 1) * x * (x ^ n - 1)) 0 u) =ᶠ[𝓝[>] 0]
      fun u ↦ (1 / Real.sqrt (n + 1)) * (u ^ n - 1) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    simp only [slope_def_field, sub_zero, mul_zero, zero_mul, Real.zero_rpow hn.ne', zero_sub]
    field_simp [hu.ne']
  have ht : Tendsto (fun u : ℝ ↦ u ^ n) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero hn
  have hrpow : Tendsto (fun u : ℝ ↦ (1 / Real.sqrt (n + 1)) * (u ^ n - 1)) (𝓝[>] 0)
      (𝓝 (-1 / Real.sqrt (n + 1))) := by
    convert (ht.sub tendsto_const_nhds).const_mul (1 / Real.sqrt (n + 1)) using 2; ring
  exact hrpow.congr' hslope_eq.symm

/-- Two-sided derivative of `exactAbelPhase n` at `u = 0` when `1 ≤ n`:
`deriv (exactAbelPhase n) 0 = -1 / √(n + 1)`. -/
theorem exactAbelPhase_deriv_zero {n : ℝ} (hn : 1 ≤ n) :
    deriv (exactAbelPhase n) 0 = -1 / Real.sqrt (n + 1) := by
  rw [exactAbelPhase_def]
  have hlin : HasDerivAt (fun u : ℝ ↦ (1 / Real.sqrt (n + 1)) * u) (1 / Real.sqrt (n + 1)) 0 :=
    hasDerivAt_const_mul _
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ n - 1) (n * (0 : ℝ) ^ (n - 1)) 0 :=
    (Real.hasDerivAt_rpow_const (Or.inr hn)).sub_const 1
  have hmul : HasDerivAt (fun u : ℝ ↦ (1 / Real.sqrt (n + 1)) * u * (u ^ n - 1))
      ((1 / Real.sqrt (n + 1)) * ((0 : ℝ) ^ n - 1) +
        (1 / Real.sqrt (n + 1)) * 0 * (n * (0 : ℝ) ^ (n - 1))) 0 :=
    (hlin.mul hrpow).congr_deriv (by ring)
  rw [hmul.deriv, Real.zero_rpow (by linarith)]; ring

/-- Right-hand derivative of `exactAbelPhase n` at `u = 0` within `[0, ∞)` for every `n > 0`:
`derivWithin (exactAbelPhase n) (Ici 0) 0 = -1 / √(n + 1)`. -/
theorem exactAbelPhase_derivWithin_zero {n : ℝ} (hn : 0 < n) :
    derivWithin (exactAbelPhase n) (Ici 0) 0 = -1 / Real.sqrt (n + 1) :=
  (exactAbelPhase_hasDerivWithinAt_zero hn).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))

end
end
end Papers.arxiv_2410_12873
