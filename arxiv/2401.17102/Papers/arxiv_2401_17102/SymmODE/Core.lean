module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.BoundedVariation.PolynomialSign
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetrized $2 \times 2$ Linear ODE Energy Core

Core parameter records, sheared strip symbol `stripAlpha`, general symmetrized $2 \times 2$
non-autonomous linear ODE energy theory, propagator bounds, and polynomial-sign $L^1$ variation
helpers for the linearized 2D Euler–Poisson system near Couette flow.

## Main declarations

* `Papers.«arxiv-2401.17102».IonParams`, `Papers.«arxiv-2401.17102».ElectronParams`,
  `Papers.«arxiv-2401.17102».ionParamsUnit`, `Papers.«arxiv-2401.17102».electronParamsUnit`:
  positive physical parameter records and canonical unit witnesses.
* `Papers.«arxiv-2401.17102».stripAlpha`, `Papers.«arxiv-2401.17102».stripAlphaPoly`:
  sheared Laplacian symbol $\alpha(t, k, \xi) = k^2 + (\xi - k t)^2$ and its polynomial form.
* `Papers.«arxiv-2401.17102».symmGeneratorCLM`, `Papers.«arxiv-2401.17102».symmPropagator`,
  `Papers.«arxiv-2401.17102».symmEnergy`, `Papers.«arxiv-2401.17102».symmTildeEnergy`,
  `Papers.«arxiv-2401.17102».symmEnergy_propagator_bounds`,
  `Papers.«arxiv-2401.17102».symmPropagator_normSq_bounds`:
  general symmetrized $2 \times 2$ energy coercivity, logarithmic derivative Grönwall-type bounds,
  and uniform norm-squared propagator bounds.
* `Papers.«arxiv-2401.17102».intervalIntegral_abs_deriv_alpha_mul_sqrt_div_sqrt_le`,
  `Papers.«arxiv-2401.17102».intervalIntegral_abs_deriv_log_sqrt_inv_alpha_le`:
  polynomial-sign $L^1$ variation bounds on compact intervals.

## Source correspondence

* Section 2 (`\label{se:2}`), eqs. `\eqref{eq:kt2}`–`\eqref{eq:pta}` ↔ `stripAlpha` and its API.
* Section 3 (`\label{se:3}`), symmetrized $2 \times 2$ energy method ↔
  `symmEnergy_propagator_bounds` and `symmPropagator_normSq_bounds`.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology

/-! ### Physical Parameters and Sheared Strip Symbol -/

section ParamsAndAlpha

/-- Physical parameters `(T_pos, T_neg, m_pos, e)` for the linearized ion Euler–Poisson
dynamics, with positivity constraints on temperatures and ion mass. -/
structure IonParams where
  /-- Ion temperature `T_+ > 0`. -/
  T_pos : ℝ
  /-- Electron background temperature `T_- > 0`. -/
  T_neg : ℝ
  /-- Ion mass `m_+ > 0`. -/
  m_pos : ℝ
  /-- Charge parameter `e`. -/
  e : ℝ
  hT_pos : 0 < T_pos
  hT_neg : 0 < T_neg
  hm_pos : 0 < m_pos

/-- Canonical unit-parameter witness for `IonParams`. -/
def ionParamsUnit : IonParams where
  T_pos := 1
  T_neg := 1
  m_pos := 1
  e := 1
  hT_pos := zero_lt_one
  hT_neg := zero_lt_one
  hm_pos := zero_lt_one

instance : Inhabited IonParams := ⟨ionParamsUnit⟩

/-- Physical parameters `(m_neg, e)` for the linearized electron Euler–Poisson dynamics, with
positivity constraint on electron mass. -/
structure ElectronParams where
  /-- Electron mass `m_- > 0`. -/
  m_neg : ℝ
  /-- Charge parameter `e`. -/
  e : ℝ
  hm_neg : 0 < m_neg

/-- Canonical unit-parameter witness for `ElectronParams`. -/
def electronParamsUnit : ElectronParams where
  m_neg := 1
  e := 1
  hm_neg := zero_lt_one

instance : Inhabited ElectronParams := ⟨electronParamsUnit⟩

/-- Sheared Laplacian Fourier symbol `k ^ 2 + (ξ - k * t) ^ 2` in sheared coordinates. -/
def stripAlpha (t : ℝ) (k : ℤ) (ξ : ℝ) : ℝ :=
  (k : ℝ) ^ 2 + (ξ - (k : ℝ) * t) ^ 2

/-- Definitional unfolding of `stripAlpha`. -/
theorem stripAlpha_def (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripAlpha t k ξ = (k : ℝ) ^ 2 + (ξ - (k : ℝ) * t) ^ 2 := by rfl

/-- Pointwise evaluation of `stripAlpha`. -/
@[simp, grind =]
theorem stripAlpha_apply (t : ℝ) (k : ℤ) (ξ : ℝ) :
    stripAlpha t k ξ = (k : ℝ) ^ 2 + (ξ - (k : ℝ) * t) ^ 2 := by rfl

/-- Nonnegativity of `stripAlpha`. -/
theorem stripAlpha_nonneg (t : ℝ) (k : ℤ) (ξ : ℝ) : 0 ≤ stripAlpha t k ξ := by
  rw [stripAlpha_apply]
  positivity

/-- Lower bound `(k : ℝ) ^ 2 ≤ stripAlpha t k ξ`. -/
theorem sq_le_stripAlpha (t : ℝ) (k : ℤ) (ξ : ℝ) : (k : ℝ) ^ 2 ≤ stripAlpha t k ξ := by
  rw [stripAlpha_apply]
  linarith [sq_nonneg (ξ - (k : ℝ) * t)]

/-- Uniform lower bound `1 ≤ stripAlpha t k ξ` for nonzero horizontal frequencies `k ≠ 0`. -/
theorem stripAlpha_ge_one (t : ℝ) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) : 1 ≤ stripAlpha t k ξ := by
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  exact hk_sq.trans (sq_le_stripAlpha t k ξ)

/-- Strict positivity `0 < stripAlpha t k ξ` for `k ≠ 0`. -/
theorem stripAlpha_pos (t : ℝ) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) : 0 < stripAlpha t k ξ :=
  zero_lt_one.trans_le (stripAlpha_ge_one t hk ξ)

/-- Continuity of `t ↦ stripAlpha t k ξ`. -/
theorem continuous_stripAlpha (k : ℤ) (ξ : ℝ) : Continuous (fun t ↦ stripAlpha t k ξ) := by
  unfold stripAlpha
  fun_prop

/-- Smoothness (`C¹`) of `t ↦ stripAlpha t k ξ`. -/
theorem contDiff_stripAlpha (k : ℤ) (ξ : ℝ) : ContDiff ℝ 1 (fun t ↦ stripAlpha t k ξ) := by
  unfold stripAlpha
  fun_prop

/-- Exact time derivative of `stripAlpha`: `∂_t α = -2 * k * (ξ - k * t)`. -/
theorem hasDerivAt_stripAlpha (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ stripAlpha τ k ξ) (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) t := by
  have h1 : HasDerivAt (fun τ ↦ ξ - (k : ℝ) * τ) (-(k : ℝ)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (k : ℝ)).const_sub ξ
  refine ((h1.pow 2).const_add ((k : ℝ) ^ 2)).congr_deriv ?_
  ring

/-- Derivative magnitude bound `|∂_t α| ≤ 2 * |k| * √α`. -/
theorem abs_deriv_stripAlpha_le (t : ℝ) (k : ℤ) (ξ : ℝ) :
    |-2 * (k : ℝ) * (ξ - (k : ℝ) * t)| ≤ 2 * |(k : ℝ)| * Real.sqrt (stripAlpha t k ξ) := by
  have hsq : (ξ - (k : ℝ) * t) ^ 2 ≤ stripAlpha t k ξ := by
    rw [stripAlpha_apply]
    linarith [sq_nonneg (k : ℝ)]
  have habs : |ξ - (k : ℝ) * t| ≤ Real.sqrt (stripAlpha t k ξ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  calc |-2 * (k : ℝ) * (ξ - (k : ℝ) * t)|
      = 2 * |(k : ℝ)| * |ξ - (k : ℝ) * t| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |(k : ℝ)| * Real.sqrt (stripAlpha t k ξ) := by
          gcongr

end ParamsAndAlpha

/-! ### General 2×2 Symmetrized Energy Propagator Bounds -/

section GeneralSymmODE

/-- Euclidean norm squared `‖v.1‖ ^ 2 + ‖v.2‖ ^ 2` on `ℂ × ℂ`. -/
def symmNormSq (v : ℂ × ℂ) : ℝ :=
  ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

/-- Unfolded formula for `symmNormSq`. -/
theorem symmNormSq_def (v : ℂ × ℂ) : symmNormSq v = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by rfl

/-- Pointwise evaluation of `symmNormSq`. -/
@[simp, grind =]
theorem symmNormSq_apply (v : ℂ × ℂ) : symmNormSq v = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by rfl

/-- Nonnegativity of `symmNormSq`. -/
theorem symmNormSq_nonneg (v : ℂ × ℂ) : 0 ≤ symmNormSq v := by
  rw [symmNormSq_apply]
  positivity

/-- Vanishing characterization `symmNormSq v = 0 ↔ v = 0`. -/
theorem symmNormSq_eq_zero_iff (v : ℂ × ℂ) : symmNormSq v = 0 ↔ v = 0 := by
  rw [symmNormSq_apply]
  constructor
  · intro hv
    have h1 : ‖v.1‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖v.2‖]
    have h2 : ‖v.2‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖v.1‖]
    have hv1 : v.1 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _)))
    have hv2 : v.2 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h2 (sq_nonneg _)))
    exact Prod.ext hv1 hv2
  · rintro rfl
    simp

/-- Strict positivity of `symmNormSq v` for `v ≠ 0`. -/
theorem symmNormSq_pos {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < symmNormSq v :=
  lt_of_le_of_ne (symmNormSq_nonneg v) (fun h ↦ hv ((symmNormSq_eq_zero_iff v).1 h.symm))

/-- The `2 × 2` real-linear generator operator on `ℂ × ℂ` sending `(v₁, v₂)` to
`(-(h t : ℂ) * v₁ - (m t : ℂ) * v₂, (p t : ℂ) * v₁ + (h t : ℂ) * v₂)`. -/
def symmGeneratorCLM (h m p : ℝ → ℝ) (t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inl ℝ ℂ ℂ).comp
      ((-(h t)) • ContinuousLinearMap.fst ℝ ℂ ℂ - (m t) • ContinuousLinearMap.snd ℝ ℂ ℂ) +
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      ((p t) • ContinuousLinearMap.fst ℝ ℂ ℂ + (h t) • ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- Pointwise evaluation of `symmGeneratorCLM`. -/
@[simp, grind =]
theorem symmGeneratorCLM_apply (h m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) :
    symmGeneratorCLM h m p t v =
      (-(h t : ℂ) * v.1 - (m t : ℂ) * v.2, (p t : ℂ) * v.1 + (h t : ℂ) * v.2) := by
  ext <;> simp [symmGeneratorCLM, Complex.real_smul, neg_mul]

/-- Continuity of `t ↦ symmGeneratorCLM h m p t` for continuous coefficients `h, m, p`. -/
theorem continuous_symmGeneratorCLM {h m p : ℝ → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p) :
    Continuous (symmGeneratorCLM h m p) := by
  unfold symmGeneratorCLM
  have hf : Continuous (fun _ : ℝ ↦ ContinuousLinearMap.fst ℝ ℂ ℂ) := continuous_const
  have hs : Continuous (fun _ : ℝ ↦ ContinuousLinearMap.snd ℝ ℂ ℂ) := continuous_const
  have hinl : Continuous (fun _ : ℝ ↦ ContinuousLinearMap.inl ℝ ℂ ℂ) := continuous_const
  have hinr : Continuous (fun _ : ℝ ↦ ContinuousLinearMap.inr ℝ ℂ ℂ) := continuous_const
  exact (hinl.clm_comp ((hh.neg.smul hf).sub (hm.smul hs))).add
    (hinr.clm_comp ((hp.smul hf).add (hh.smul hs)))

/-- Two-parameter linear propagator associated to `symmGeneratorCLM h m p`. -/
def symmPropagator (h m p : ℝ → ℝ) (t s : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  TauCeti.linearPropagator (symmGeneratorCLM h m p) t s

/-- Definitional unfolding of `symmPropagator`. -/
theorem symmPropagator_def (h m p : ℝ → ℝ) (t s : ℝ) :
    symmPropagator h m p t s = TauCeti.linearPropagator (symmGeneratorCLM h m p) t s := by rfl

/-- Joint continuity of the two-parameter propagator `symmPropagator`. -/
theorem continuous_symmPropagator {h m p : ℝ → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p) :
    Continuous (fun q : ℝ × ℝ ↦ symmPropagator h m p q.1 q.2) := by
  simpa only [symmPropagator_def] using
    TauCeti.continuous_linearPropagator (continuous_symmGeneratorCLM hh hm hp)

/-- Right-variable derivative of `symmPropagator`. -/
theorem hasDerivAt_symmPropagator_right {h m p : ℝ → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p) (t s : ℝ) :
    HasDerivAt (fun σ ↦ symmPropagator h m p t σ)
      (-(symmPropagator h m p t s * symmGeneratorCLM h m p s)) s := by
  simpa only [symmPropagator_def] using
    TauCeti.hasDerivAt_linearPropagator_right (continuous_symmGeneratorCLM hh hm hp) t s

/-- Identity property `symmPropagator h m p t t = 1` on the diagonal. -/
theorem symmPropagator_self {h m p : ℝ → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p) (t : ℝ) :
    symmPropagator h m p t t = 1 := by
  rw [symmPropagator_def, TauCeti.linearPropagator_self (continuous_symmGeneratorCLM hh hm hp) t]

/-- Symmetrizing weight `λ = √(p / m)`. -/
def symmLambda (m p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (p t / m t)

/-- Definitional unfolding of `symmLambda`. -/
theorem symmLambda_def (m p : ℝ → ℝ) (t : ℝ) :
    symmLambda m p t = Real.sqrt (p t / m t) := by rfl

/-- Pointwise evaluation of `symmLambda`. -/
@[simp, grind =]
theorem symmLambda_apply (m p : ℝ → ℝ) (t : ℝ) :
    symmLambda m p t = Real.sqrt (p t / m t) := by rfl

/-- Frequency-scale coupling `γ = √(m * p)`. -/
def symmGamma (m p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (m t * p t)

/-- Definitional unfolding of `symmGamma`. -/
theorem symmGamma_def (m p : ℝ → ℝ) (t : ℝ) :
    symmGamma m p t = Real.sqrt (m t * p t) := by rfl

/-- Pointwise evaluation of `symmGamma`. -/
@[simp, grind =]
theorem symmGamma_apply (m p : ℝ → ℝ) (t : ℝ) :
    symmGamma m p t = Real.sqrt (m t * p t) := by rfl

/-- Symmetrized quadratic energy `λ |v₁|² + 2 (h / γ) Re(v₁ v₂*) + λ⁻¹ |v₂|²`. -/
def symmEnergy (h m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) : ℝ :=
  symmLambda m p t * ‖v.1‖ ^ 2 + 2 * (h t / symmGamma m p t) * (v.1 * star v.2).re +
    (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2

/-- Definitional unfolding of `symmEnergy`. -/
theorem symmEnergy_def (h m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) :
    symmEnergy h m p t v =
      symmLambda m p t * ‖v.1‖ ^ 2 + 2 * (h t / symmGamma m p t) * (v.1 * star v.2).re +
        (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 := by rfl

/-- Pointwise evaluation of `symmEnergy`. -/
@[simp, grind =]
theorem symmEnergy_apply (h m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) :
    symmEnergy h m p t v =
      symmLambda m p t * ‖v.1‖ ^ 2 + 2 * (h t / symmGamma m p t) * (v.1 * star v.2).re +
        (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 := by rfl

/-- Diagonalized comparison energy `λ |v₁|² + λ⁻¹ |v₂|²`. -/
def symmTildeEnergy (m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) : ℝ :=
  symmLambda m p t * ‖v.1‖ ^ 2 + (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2

/-- Definitional unfolding of `symmTildeEnergy`. -/
theorem symmTildeEnergy_def (m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) :
    symmTildeEnergy m p t v =
      symmLambda m p t * ‖v.1‖ ^ 2 + (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 := by rfl

/-- Pointwise evaluation of `symmTildeEnergy`. -/
@[simp, grind =]
theorem symmTildeEnergy_apply (m p : ℝ → ℝ) (t : ℝ) (v : ℂ × ℂ) :
    symmTildeEnergy m p t v =
      symmLambda m p t * ‖v.1‖ ^ 2 + (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 := by rfl

/-- Strict positivity of `symmLambda m p t` when `0 < m t` and `0 < p t`. -/
theorem symmLambda_pos {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t) :
    0 < symmLambda m p t :=
  Real.sqrt_pos.2 (div_pos hp hm)

/-- Strict positivity of `symmGamma m p t` when `0 < m t` and `0 < p t`. -/
theorem symmGamma_pos {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t) :
    0 < symmGamma m p t :=
  Real.sqrt_pos.2 (mul_pos hm hp)

/-- Factorization `symmLambda * symmGamma = p`. -/
theorem symmLambda_mul_symmGamma {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t) :
    symmLambda m p t * symmGamma m p t = p t := by
  rw [symmLambda_apply, symmGamma_apply, ← Real.sqrt_mul (div_pos hp hm).le]
  have heq : (p t / m t) * (m t * p t) = (p t) ^ 2 := by field_simp [hm.ne']
  rw [heq, Real.sqrt_sq hp.le]

/-- Factorization `symmGamma / symmLambda = m`. -/
theorem symmGamma_div_symmLambda {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t) :
    symmGamma m p t / symmLambda m p t = m t := by
  rw [symmLambda_apply, symmGamma_apply, ← Real.sqrt_div (mul_pos hm hp).le]
  have heq : (m t * p t) / (p t / m t) = (m t) ^ 2 := by field_simp [hm.ne', hp.ne']
  rw [heq, Real.sqrt_sq hm.le]

/-- Nonnegativity of `symmTildeEnergy` when `0 < m t` and `0 < p t`. -/
theorem symmTildeEnergy_nonneg {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t) (v : ℂ × ℂ) :
    0 ≤ symmTildeEnergy m p t v := by
  rw [symmTildeEnergy_apply]
  have hlam : 0 < symmLambda m p t := symmLambda_pos hm hp
  positivity

/-- Strict positivity of `symmTildeEnergy` on nonzero vectors when `0 < m t` and `0 < p t`. -/
theorem symmTildeEnergy_pos {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t) {v : ℂ × ℂ}
    (hv : v ≠ 0) : 0 < symmTildeEnergy m p t v := by
  have hlam : 0 < symmLambda m p t := symmLambda_pos hm hp
  rw [symmTildeEnergy_apply]
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h ↦ hv (Prod.ext hv1 h)
    have h2 : 0 < (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 :=
      mul_pos (inv_pos.2 hlam) (sq_pos_of_pos (norm_pos_iff.2 hv2))
    linarith [mul_nonneg hlam.le (sq_nonneg ‖v.1‖)]
  · have h1 : 0 < symmLambda m p t * ‖v.1‖ ^ 2 :=
      mul_pos hlam (sq_pos_of_pos (norm_pos_iff.2 hv1))
    linarith [mul_nonneg (inv_nonneg.2 hlam.le) (sq_nonneg ‖v.2‖)]

private lemma two_mul_abs_re_mul_star_le_symmTildeEnergy {m p : ℝ → ℝ} {t : ℝ}
    (hm : 0 < m t) (hp : 0 < p t) (v : ℂ × ℂ) :
    2 * |(v.1 * star v.2).re| ≤ symmTildeEnergy m p t v := by
  have hlam : 0 < symmLambda m p t := symmLambda_pos hm hp
  have hre : |(v.1 * star v.2).re| ≤ ‖v.1‖ * ‖v.2‖ := by
    calc |(v.1 * star v.2).re| ≤ ‖v.1 * star v.2‖ := Complex.abs_re_le_norm _
      _ = ‖v.1‖ * ‖v.2‖ := by rw [norm_mul, norm_star]
  have hsq : 0 ≤ (symmLambda m p t * ‖v.1‖ - ‖v.2‖) ^ 2 := sq_nonneg _
  have hdiv : 2 * (‖v.1‖ * ‖v.2‖) ≤
      symmLambda m p t * ‖v.1‖ ^ 2 + (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hlam
    calc 2 * (‖v.1‖ * ‖v.2‖) * symmLambda m p t
        ≤ symmLambda m p t ^ 2 * ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by nlinarith
      _ = (symmLambda m p t * ‖v.1‖ ^ 2 +
            (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2) * symmLambda m p t := by
          field_simp [hlam.ne']
  rw [symmTildeEnergy_apply]
  linarith

/-- Lower coercivity `(1 - θ) * symmTildeEnergy ≤ symmEnergy` under `|h t| / γ t ≤ θ`. -/
theorem symmTildeEnergy_le_symmEnergy {h m p : ℝ → ℝ} {t θ : ℝ} (hm : 0 < m t) (hp : 0 < p t)
    (hθ : |h t| / symmGamma m p t ≤ θ) (v : ℂ × ℂ) :
    (1 - θ) * symmTildeEnergy m p t v ≤ symmEnergy h m p t v := by
  have hgam : 0 < symmGamma m p t := symmGamma_pos hm hp
  have h2 : 2 * |(v.1 * star v.2).re| ≤ symmTildeEnergy m p t v :=
    two_mul_abs_re_mul_star_le_symmTildeEnergy hm hp v
  have hcross : |2 * (h t / symmGamma m p t) * (v.1 * star v.2).re| ≤
      θ * symmTildeEnergy m p t v := by
    calc |2 * (h t / symmGamma m p t) * (v.1 * star v.2).re|
        = (|h t| / symmGamma m p t) * (2 * |(v.1 * star v.2).re|) := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hgam,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ θ * symmTildeEnergy m p t v := by
          refine mul_le_mul hθ h2 (by positivity) ?_
          exact le_trans (div_nonneg (abs_nonneg _) hgam.le) hθ
  have hneg : -(θ * symmTildeEnergy m p t v) ≤
      2 * (h t / symmGamma m p t) * (v.1 * star v.2).re := (abs_le.1 hcross).1
  have heq : symmEnergy h m p t v =
      symmTildeEnergy m p t v + 2 * (h t / symmGamma m p t) * (v.1 * star v.2).re := by
    rw [symmEnergy_apply, symmTildeEnergy_apply]; ring
  linarith

/-- Upper coercivity `symmEnergy ≤ (1 + θ) * symmTildeEnergy` under `|h t| / γ t ≤ θ`. -/
theorem symmEnergy_le_symmTildeEnergy {h m p : ℝ → ℝ} {t θ : ℝ} (hm : 0 < m t) (hp : 0 < p t)
    (hθ : |h t| / symmGamma m p t ≤ θ) (v : ℂ × ℂ) :
    symmEnergy h m p t v ≤ (1 + θ) * symmTildeEnergy m p t v := by
  have hgam : 0 < symmGamma m p t := symmGamma_pos hm hp
  have h2 : 2 * |(v.1 * star v.2).re| ≤ symmTildeEnergy m p t v :=
    two_mul_abs_re_mul_star_le_symmTildeEnergy hm hp v
  have hcross : 2 * (h t / symmGamma m p t) * (v.1 * star v.2).re ≤
      θ * symmTildeEnergy m p t v := by
    refine (le_abs_self _).trans ?_
    calc |2 * (h t / symmGamma m p t) * (v.1 * star v.2).re|
        = (|h t| / symmGamma m p t) * (2 * |(v.1 * star v.2).re|) := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hgam,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ θ * symmTildeEnergy m p t v := by
          refine mul_le_mul hθ h2 (by positivity) ?_
          exact le_trans (div_nonneg (abs_nonneg _) hgam.le) hθ
  have heq : symmEnergy h m p t v =
      symmTildeEnergy m p t v + 2 * (h t / symmGamma m p t) * (v.1 * star v.2).re := by
    rw [symmEnergy_apply, symmTildeEnergy_apply]; ring
  linarith

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_mul_star_comm (z w : ℂ) : (z * star w).re = (w * star z).re := by
  rw [← Complex.conj_re (w * star z)]
  simp [mul_comm]

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * (f' * star (f t)).re) t := by
  have hstar : HasDerivAt (fun τ ↦ star (f τ)) (star f') t := by
    simpa using (hasDerivAt_const t (Complex.conjCLE : ℂ →L[ℝ] ℂ)).clm_apply hf
  have hre : HasDerivAt (fun τ ↦ (f τ * star (f τ)).re) (f' * star (f t) + f t * star f').re t := by
    simpa using (hasDerivAt_const t (Complex.reCLM : ℂ →L[ℝ] ℝ)).clm_apply (hf.mul hstar)
  have hfun : (fun τ ↦ (f τ * star (f τ)).re) = (fun τ ↦ ‖f τ‖ ^ 2) := by
    ext τ
    exact re_mul_star_self (f τ)
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  rw [Complex.add_re, re_mul_star_comm (f t) f', two_mul]

private lemma hasDerivAt_symmLambda {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t)
    (hm_d : DifferentiableAt ℝ m t) (hp_d : DifferentiableAt ℝ p t) :
    HasDerivAt (symmLambda m p)
      ((deriv p t * m t - p t * deriv m t) / (2 * (m t) ^ 2 * symmLambda m p t)) t := by
  have hdiv : HasDerivAt (fun τ ↦ p τ / m τ)
      ((deriv p t * m t - p t * deriv m t) / (m t) ^ 2) t :=
    (hp_d.hasDerivAt).div (hm_d.hasDerivAt) hm.ne'
  refine (hdiv.sqrt (div_pos hp hm).ne').congr_deriv ?_
  rw [symmLambda_apply, div_div]
  ring

private lemma hasDerivAt_symmGamma {m p : ℝ → ℝ} {t : ℝ} (hm : 0 < m t) (hp : 0 < p t)
    (hm_d : DifferentiableAt ℝ m t) (hp_d : DifferentiableAt ℝ p t) :
    HasDerivAt (symmGamma m p)
      ((deriv m t * p t + m t * deriv p t) / (2 * symmGamma m p t)) t :=
  ((hm_d.hasDerivAt).mul (hp_d.hasDerivAt)).sqrt (mul_pos hm hp).ne'

/-- Exact derivative formula for `τ ↦ symmEnergy h m p τ (symmPropagator h m p τ s v₀)` along
a homogeneous propagator trajectory. -/
theorem hasDerivAt_symmEnergy_propagator {h m p : ℝ → ℝ}
    (hh_c : Continuous h) (hm_c : Continuous m) (hp_c : Continuous p)
    (hm_pos : ∀ τ, 0 < m τ) (hp_pos : ∀ τ, 0 < p τ)
    (hh_d : Differentiable ℝ h) (hm_d : Differentiable ℝ m) (hp_d : Differentiable ℝ p)
    (s t : ℝ) (v₀ : ℂ × ℂ) :
    HasDerivAt (fun τ ↦ symmEnergy h m p τ (symmPropagator h m p τ s v₀))
      (deriv (Real.log ∘ symmLambda m p) t *
          (symmLambda m p t * ‖(symmPropagator h m p t s v₀).1‖ ^ 2 -
            (symmLambda m p t)⁻¹ * ‖(symmPropagator h m p t s v₀).2‖ ^ 2) +
        2 * deriv (fun τ ↦ h τ / symmGamma m p τ) t *
          ((symmPropagator h m p t s v₀).1 * star (symmPropagator h m p t s v₀).2).re) t := by
  set v : ℝ → ℂ × ℂ := fun τ ↦ symmPropagator h m p τ s v₀
  have hcont : Continuous (symmGeneratorCLM h m p) := continuous_symmGeneratorCLM hh_c hm_c hp_c
  have hv : HasDerivAt v (symmGeneratorCLM h m p t (v t)) t :=
    TauCeti.hasDerivAt_linearPropagator_apply hcont s v₀ t
  have hv1 : HasDerivAt (fun τ ↦ (v τ).1) (-(h t : ℂ) * (v t).1 - (m t : ℂ) * (v t).2) t := by
    simpa [symmGeneratorCLM_apply] using
      (hasDerivAt_const t (ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_apply hv
  have hv2 : HasDerivAt (fun τ ↦ (v τ).2) ((p t : ℂ) * (v t).1 + (h t : ℂ) * (v t).2) t := by
    simpa [symmGeneratorCLM_apply] using
      (hasDerivAt_const t (ContinuousLinearMap.snd ℝ ℂ ℂ)).clm_apply hv
  have hnorm1 : HasDerivAt (fun τ ↦ ‖(v τ).1‖ ^ 2)
      (-2 * h t * ‖(v t).1‖ ^ 2 - 2 * m t * ((v t).1 * star (v t).2).re) t := by
    refine (hasDerivAt_norm_sq_complex hv1).congr_deriv ?_
    simp only [sub_mul, neg_mul, Complex.sub_re, Complex.neg_re, mul_assoc,
      Complex.re_ofReal_mul, re_mul_star_self, re_mul_star_comm (v t).2 (v t).1]
    ring
  have hnorm2 : HasDerivAt (fun τ ↦ ‖(v τ).2‖ ^ 2)
      (2 * p t * ((v t).1 * star (v t).2).re + 2 * h t * ‖(v t).2‖ ^ 2) t := by
    refine (hasDerivAt_norm_sq_complex hv2).congr_deriv ?_
    simp only [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul, re_mul_star_self]
    ring
  have hcross_re : HasDerivAt (fun τ ↦ ((v τ).1 * star (v τ).2).re)
      (p t * ‖(v t).1‖ ^ 2 - m t * ‖(v t).2‖ ^ 2) t := by
    have hstar2 : HasDerivAt (fun τ ↦ star (v τ).2) (star ((p t : ℂ) * (v t).1 +
        (h t : ℂ) * (v t).2)) t := by
      simpa using (hasDerivAt_const t (Complex.conjCLE : ℂ →L[ℝ] ℂ)).clm_apply hv2
    have hmul := hv1.mul hstar2
    have hre : HasDerivAt (fun τ ↦ ((v τ).1 * star (v τ).2).re)
        (((-(h t : ℂ) * (v t).1 - (m t : ℂ) * (v t).2) * star (v t).2 +
          (v t).1 * star ((p t : ℂ) * (v t).1 + (h t : ℂ) * (v t).2)).re) t := by
      simpa using (hasDerivAt_const t (Complex.reCLM : ℂ →L[ℝ] ℝ)).clm_apply hmul
    refine hre.congr_deriv ?_
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, sub_mul, mul_add,
      neg_mul, Complex.add_re, Complex.sub_re, Complex.neg_re]
    rw [mul_assoc, Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul]
    have hc1 : ((v t).1 * ((starRingEnd ℂ) (v t).1 * (p t : ℂ))).re = p t * ‖(v t).1‖ ^ 2 := by
      rw [mul_comm ((starRingEnd ℂ) (v t).1) (p t : ℂ), mul_left_comm, Complex.re_ofReal_mul,
        ← Complex.star_def, re_mul_star_self]
    have hc2 : ((v t).1 * ((starRingEnd ℂ) (v t).2 * (h t : ℂ))).re =
        h t * ((v t).1 * star (v t).2).re := by
      rw [mul_comm ((starRingEnd ℂ) (v t).2) (h t : ℂ), mul_left_comm, Complex.re_ofReal_mul,
        Complex.star_def]
    rw [hc1, hc2, ← Complex.star_def, re_mul_star_self]
    ring
  have hlam_pos : 0 < symmLambda m p t := symmLambda_pos (hm_pos t) (hp_pos t)
  have hgam_pos : 0 < symmGamma m p t := symmGamma_pos (hm_pos t) (hp_pos t)
  have hlam_d0 := hasDerivAt_symmLambda (hm_pos t) (hp_pos t) (hm_d t) (hp_d t)
  have hlam_d : HasDerivAt (symmLambda m p) (deriv (symmLambda m p) t) t :=
    hlam_d0.differentiableAt.hasDerivAt
  have hlam_eq : deriv (symmLambda m p) t =
      symmLambda m p t * deriv (Real.log ∘ symmLambda m p) t := by
    have hl : HasDerivAt (Real.log ∘ symmLambda m p) (deriv (symmLambda m p) t / symmLambda m p t)
        t := hlam_d.log hlam_pos.ne'
    rw [hl.deriv]
    field_simp [hlam_pos.ne']
  have hinv_d : HasDerivAt (fun τ ↦ (symmLambda m p τ)⁻¹)
      (-(symmLambda m p t)⁻¹ * deriv (Real.log ∘ symmLambda m p) t) t := by
    refine (hlam_d.inv hlam_pos.ne').congr_deriv ?_
    rw [hlam_eq]
    field_simp [hlam_pos.ne']
  have hgam_d := hasDerivAt_symmGamma (hm_pos t) (hp_pos t) (hm_d t) (hp_d t)
  have hrat_d : HasDerivAt (fun τ ↦ h τ / symmGamma m p τ)
      (deriv (fun τ ↦ h τ / symmGamma m p τ) t) t :=
    ((hh_d t).hasDerivAt.div hgam_d hgam_pos.ne').differentiableAt.hasDerivAt
  have hs := ((hlam_d.mul hnorm1).add ((hrat_d.const_mul 2).mul hcross_re)).add
    (hinv_d.mul hnorm2)
  have hfun : ((symmLambda m p * (fun τ ↦ ‖(v τ).1‖ ^ 2)) +
        ((fun y ↦ 2 * (h y / symmGamma m p y)) * (fun τ ↦ ((v τ).1 * star (v τ).2).re))) +
        ((fun τ ↦ (symmLambda m p τ)⁻¹) * (fun τ ↦ ‖(v τ).2‖ ^ 2)) =
      fun τ ↦ symmEnergy h m p τ (v τ) := by
    ext τ; simp [symmEnergy_apply]
  rw [hfun] at hs
  refine hs.congr_deriv ?_
  have hmul_gam := symmLambda_mul_symmGamma (hm_pos t) (hp_pos t)
  have hdiv_gam := symmGamma_div_symmLambda (hm_pos t) (hp_pos t)
  have hmg : symmLambda m p t * m t = symmGamma m p t := by
    rw [← hdiv_gam]; field_simp [hlam_pos.ne']
  have hpg : (symmLambda m p t)⁻¹ * p t = symmGamma m p t := by
    rw [← hmul_gam]; field_simp [hlam_pos.ne']
  have hpm : (h t / symmGamma m p t) * p t = h t * symmLambda m p t := by
    rw [← hmul_gam]; field_simp [hgam_pos.ne']
  have hmm : (h t / symmGamma m p t) * m t = h t * (symmLambda m p t)⁻¹ := by
    rw [← hdiv_gam]; field_simp [hgam_pos.ne', hlam_pos.ne']
  rw [hlam_eq]
  calc symmLambda m p t * deriv (Real.log ∘ symmLambda m p) t * ‖(v t).1‖ ^ 2 +
        symmLambda m p t * (-2 * h t * ‖(v t).1‖ ^ 2 - 2 * m t * ((v t).1 * star (v t).2).re) +
        (2 * deriv (fun τ ↦ h τ / symmGamma m p τ) t * ((v t).1 * star (v t).2).re +
          2 * (h t / symmGamma m p t) * (p t * ‖(v t).1‖ ^ 2 - m t * ‖(v t).2‖ ^ 2)) +
        (-(symmLambda m p t)⁻¹ * deriv (Real.log ∘ symmLambda m p) t * ‖(v t).2‖ ^ 2 +
          (symmLambda m p t)⁻¹ *
            (2 * p t * ((v t).1 * star (v t).2).re + 2 * h t * ‖(v t).2‖ ^ 2))
      = deriv (Real.log ∘ symmLambda m p) t *
          (symmLambda m p t * ‖(v t).1‖ ^ 2 - (symmLambda m p t)⁻¹ * ‖(v t).2‖ ^ 2) +
        2 * deriv (fun τ ↦ h τ / symmGamma m p τ) t * ((v t).1 * star (v t).2).re -
        2 * (symmLambda m p t * m t - (symmLambda m p t)⁻¹ * p t) *
          ((v t).1 * star (v t).2).re +
        2 * ((h t / symmGamma m p t) * p t - h t * symmLambda m p t) * ‖(v t).1‖ ^ 2 -
        2 * ((h t / symmGamma m p t) * m t - h t * (symmLambda m p t)⁻¹) * ‖(v t).2‖ ^ 2 := by ring
    _ = deriv (Real.log ∘ symmLambda m p) t *
          (symmLambda m p t * ‖(v t).1‖ ^ 2 - (symmLambda m p t)⁻¹ * ‖(v t).2‖ ^ 2) +
        2 * deriv (fun τ ↦ h τ / symmGamma m p τ) t * ((v t).1 * star (v t).2).re := by
        rw [hmg, hpg, hpm, hmm]; ring

/-- Differential energy inequality along a homogeneous propagator trajectory:
`|(symmEnergy)'| ≤ (1 - θ)⁻¹ * (|(h/γ)'| + |(log λ)'|) * symmEnergy`. -/
theorem abs_deriv_symmEnergy_propagator_le {h m p : ℝ → ℝ} {θ : ℝ}
    (hh_c : Continuous h) (hm_c : Continuous m) (hp_c : Continuous p)
    (hm_pos : ∀ τ, 0 < m τ) (hp_pos : ∀ τ, 0 < p τ)
    (hh_d : Differentiable ℝ h) (hm_d : Differentiable ℝ m) (hp_d : Differentiable ℝ p)
    (hθ_lt : θ < 1) (hθ_bd : ∀ τ, |h τ| / symmGamma m p τ ≤ θ)
    (s t : ℝ) (v₀ : ℂ × ℂ) :
    |deriv (fun τ ↦ symmEnergy h m p τ (symmPropagator h m p τ s v₀)) t| ≤
      (1 - θ)⁻¹ * (|deriv (fun τ ↦ h τ / symmGamma m p τ) t| +
        |deriv (Real.log ∘ symmLambda m p) t|) *
        symmEnergy h m p t (symmPropagator h m p t s v₀) := by
  set v := symmPropagator h m p t s v₀
  have hd := hasDerivAt_symmEnergy_propagator hh_c hm_c hp_c hm_pos hp_pos hh_d hm_d hp_d s t v₀
  rw [hd.deriv]
  have hlam : 0 < symmLambda m p t := symmLambda_pos (hm_pos t) (hp_pos t)
  have hdiff : |symmLambda m p t * ‖v.1‖ ^ 2 - (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2| ≤
      symmTildeEnergy m p t v := by
    rw [symmTildeEnergy_apply]
    have h1 : 0 ≤ symmLambda m p t * ‖v.1‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    have h2 : 0 ≤ (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2 :=
      mul_nonneg (inv_nonneg.2 hlam.le) (sq_nonneg _)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
  have hcross : 2 * |(v.1 * star v.2).re| ≤ symmTildeEnergy m p t v :=
    two_mul_abs_re_mul_star_le_symmTildeEnergy (hm_pos t) (hp_pos t) v
  have hcoerc : symmTildeEnergy m p t v ≤ (1 - θ)⁻¹ * symmEnergy h m p t v := by
    have hc := symmTildeEnergy_le_symmEnergy (hm_pos t) (hp_pos t) (hθ_bd t) v
    have hpos : 0 < 1 - θ := sub_pos.2 hθ_lt
    calc symmTildeEnergy m p t v
        = (1 - θ)⁻¹ * ((1 - θ) * symmTildeEnergy m p t v) := by field_simp [hpos.ne']
      _ ≤ (1 - θ)⁻¹ * symmEnergy h m p t v :=
          mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hpos.le)
  calc |deriv (Real.log ∘ symmLambda m p) t *
          (symmLambda m p t * ‖v.1‖ ^ 2 - (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2) +
        2 * deriv (fun τ ↦ h τ / symmGamma m p τ) t * (v.1 * star v.2).re|
      ≤ |deriv (Real.log ∘ symmLambda m p) t| *
          |symmLambda m p t * ‖v.1‖ ^ 2 - (symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2| +
        |deriv (fun τ ↦ h τ / symmGamma m p τ) t| * (2 * |(v.1 * star v.2).re|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
    _ ≤ |deriv (Real.log ∘ symmLambda m p) t| * symmTildeEnergy m p t v +
        |deriv (fun τ ↦ h τ / symmGamma m p τ) t| * symmTildeEnergy m p t v := by
          gcongr
    _ = (|deriv (fun τ ↦ h τ / symmGamma m p τ) t| + |deriv (Real.log ∘ symmLambda m p) t|) *
          symmTildeEnergy m p t v := by ring
    _ ≤ (|deriv (fun τ ↦ h τ / symmGamma m p τ) t| + |deriv (Real.log ∘ symmLambda m p) t|) *
          ((1 - θ)⁻¹ * symmEnergy h m p t v) := by
          gcongr
    _ = (1 - θ)⁻¹ * (|deriv (fun τ ↦ h τ / symmGamma m p τ) t| +
          |deriv (Real.log ∘ symmLambda m p) t|) * symmEnergy h m p t v := by ring

/-- Nonvanishing of `symmPropagator h m p t s v₀` for nonzero `v₀`. -/
theorem symmPropagator_ne_zero {h m p : ℝ → ℝ}
    (hh_c : Continuous h) (hm_c : Continuous m) (hp_c : Continuous p)
    {t s : ℝ} {v₀ : ℂ × ℂ} (hv₀ : v₀ ≠ 0) :
    symmPropagator h m p t s v₀ ≠ 0 := by
  intro hzero
  have hcont : Continuous (symmGeneratorCLM h m p) := continuous_symmGeneratorCLM hh_c hm_c hp_c
  have hback : symmPropagator h m p s t (symmPropagator h m p t s v₀) = v₀ := by
    rw [symmPropagator_def, symmPropagator_def, ← _root_.mul_apply_eq_comp,
      TauCeti.linearPropagator_mul_swap hcont s t, _root_.one_apply_eq_self]
  rw [hzero, map_zero] at hback
  exact hv₀ hback.symm

/-- Global two-sided energy growth/decay bound for `symmPropagator`:
for all `t, s : ℝ` and all `v₀ : ℂ × ℂ`,
`exp (-K) * E s v₀ ≤ E t (symmPropagator h m p t s v₀) ≤ exp K * E s v₀`
where `K = (1 - θ)⁻¹ * (V₁ + V₂)`. -/
theorem symmEnergy_propagator_bounds {h m p : ℝ → ℝ} {θ V₁ V₂ : ℝ}
    (hh : ContDiff ℝ 1 h) (hm : ContDiff ℝ 1 m) (hp : ContDiff ℝ 1 p)
    (hm_pos : ∀ τ, 0 < m τ) (hp_pos : ∀ τ, 0 < p τ)
    (hθ_lt : θ < 1) (hθ_bd : ∀ τ, |h τ| / symmGamma m p τ ≤ θ)
    (hV₁ : ∀ a b, a ≤ b → ∫ τ in a..b, |deriv (fun τ ↦ h τ / symmGamma m p τ) τ| ≤ V₁)
    (hV₂ : ∀ a b, a ≤ b → ∫ τ in a..b, |deriv (Real.log ∘ symmLambda m p) τ| ≤ V₂)
    (t s : ℝ) (v₀ : ℂ × ℂ) :
    Real.exp (-((1 - θ)⁻¹ * (V₁ + V₂))) * symmEnergy h m p s v₀ ≤
        symmEnergy h m p t (symmPropagator h m p t s v₀) ∧
      symmEnergy h m p t (symmPropagator h m p t s v₀) ≤
        Real.exp ((1 - θ)⁻¹ * (V₁ + V₂)) * symmEnergy h m p s v₀ := by
  have hh_c : Continuous h := hh.continuous
  have hm_c : Continuous m := hm.continuous
  have hp_c : Continuous p := hp.continuous
  have hh_d : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hm_d : Differentiable ℝ m := hm.differentiable one_ne_zero
  have hp_d : Differentiable ℝ p := hp.differentiable one_ne_zero
  have hcont_gen : Continuous (symmGeneratorCLM h m p) :=
    continuous_symmGeneratorCLM hh_c hm_c hp_c
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    simp [symmPropagator_def, symmEnergy_apply]
  set E : ℝ → ℝ := fun τ ↦ symmEnergy h m p τ (symmPropagator h m p τ s v₀)
  have hE_pos : ∀ τ, 0 < E τ := by
    intro τ
    have hv_ne : symmPropagator h m p τ s v₀ ≠ 0 :=
      symmPropagator_ne_zero hh_c hm_c hp_c hv₀
    have htilde_pos : 0 < symmTildeEnergy m p τ (symmPropagator h m p τ s v₀) :=
      symmTildeEnergy_pos (hm_pos τ) (hp_pos τ) hv_ne
    exact (mul_pos (sub_pos.2 hθ_lt) htilde_pos).trans_le
      (symmTildeEnergy_le_symmEnergy (hm_pos τ) (hp_pos τ) (hθ_bd τ) _)
  have hEs_eq : E s = symmEnergy h m p s v₀ := by
    dsimp [E]
    rw [symmPropagator_def, TauCeti.linearPropagator_self hcont_gen s, _root_.one_apply_eq_self]
  have hlam_c1 : ContDiff ℝ 1 (symmLambda m p) :=
    (hp.div hm (fun τ ↦ (hm_pos τ).ne')).sqrt (fun τ ↦ (div_pos (hp_pos τ) (hm_pos τ)).ne')
  have hgam_c1 : ContDiff ℝ 1 (symmGamma m p) :=
    (hm.mul hp).sqrt (fun τ ↦ (mul_pos (hm_pos τ) (hp_pos τ)).ne')
  have hloglam_c1 : ContDiff ℝ 1 (Real.log ∘ symmLambda m p) :=
    hlam_c1.log (fun τ ↦ (symmLambda_pos (hm_pos τ) (hp_pos τ)).ne')
  have hhg_c1 : ContDiff ℝ 1 (fun τ ↦ h τ / symmGamma m p τ) :=
    hh.div hgam_c1 (fun τ ↦ (symmGamma_pos (hm_pos τ) (hp_pos τ)).ne')
  have hv_c : Continuous (fun τ ↦ symmPropagator h m p τ s v₀) :=
    ((TauCeti.continuous_linearPropagator hcont_gen).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hv1_c : Continuous (fun τ ↦ (symmPropagator h m p τ s v₀).1) := continuous_fst.comp hv_c
  have hv2_c : Continuous (fun τ ↦ (symmPropagator h m p τ s v₀).2) := continuous_snd.comp hv_c
  have hlam_c : Continuous (symmLambda m p) := hlam_c1.continuous
  have hlaminv_c : Continuous (fun τ ↦ (symmLambda m p τ)⁻¹) :=
    hlam_c.inv₀ (fun τ ↦ (symmLambda_pos (hm_pos τ) (hp_pos τ)).ne')
  have hstar2 : Continuous (fun τ ↦ star (symmPropagator h m p τ s v₀).2) :=
    continuous_star.comp hv2_c
  have hre : Continuous (fun τ ↦
      ((symmPropagator h m p τ s v₀).1 * star (symmPropagator h m p τ s v₀).2).re) :=
    Complex.continuous_re.comp (hv1_c.mul hstar2)
  have hE'_cont : Continuous (deriv E) := by
    have hderiv_eq : deriv E = fun τ ↦
        deriv (Real.log ∘ symmLambda m p) τ *
          (symmLambda m p τ * ‖(symmPropagator h m p τ s v₀).1‖ ^ 2 -
            (symmLambda m p τ)⁻¹ * ‖(symmPropagator h m p τ s v₀).2‖ ^ 2) +
        2 * deriv (fun u ↦ h u / symmGamma m p u) τ *
          ((symmPropagator h m p τ s v₀).1 * star (symmPropagator h m p τ s v₀).2).re := by
      ext τ
      exact (hasDerivAt_symmEnergy_propagator hh_c hm_c hp_c hm_pos hp_pos hh_d hm_d hp_d
        s τ v₀).deriv
    rw [hderiv_eq]
    have hd1 := hloglam_c1.continuous_deriv_one
    have hd2 := hhg_c1.continuous_deriv_one
    exact (hd1.mul ((hlam_c.mul (hv1_c.norm.pow 2)).sub (hlaminv_c.mul (hv2_c.norm.pow 2)))).add
      ((continuous_const.mul hd2).mul hre)
  have hE_cont : Continuous E := by
    change Continuous (fun τ ↦ symmLambda m p τ * ‖(symmPropagator h m p τ s v₀).1‖ ^ 2 +
      2 * (h τ / symmGamma m p τ) *
        ((symmPropagator h m p τ s v₀).1 * star (symmPropagator h m p τ s v₀).2).re +
      (symmLambda m p τ)⁻¹ * ‖(symmPropagator h m p τ s v₀).2‖ ^ 2)
    exact ((hlam_c.mul (hv1_c.norm.pow 2)).add
      ((continuous_const.mul hhg_c1.continuous).mul hre)).add (hlaminv_c.mul (hv2_c.norm.pow 2))
  have hlogE_deriv : ∀ τ, HasDerivAt (fun u ↦ Real.log (E u)) (deriv E τ / E τ) τ := fun τ ↦
    ((hasDerivAt_symmEnergy_propagator hh_c hm_c hp_c hm_pos hp_pos hh_d hm_d hp_d
      s τ v₀).differentiableAt.hasDerivAt).log (hE_pos τ).ne'
  have hlogE_int : ∀ a b, IntervalIntegrable (fun τ ↦ deriv E τ / E τ) volume a b := fun a b ↦
    (hE'_cont.div hE_cont (fun τ ↦ (hE_pos τ).ne')).intervalIntegrable a b
  have hlog_bound : ∀ a b, a ≤ b →
      |Real.log (E b) - Real.log (E a)| ≤ (1 - θ)⁻¹ * (V₁ + V₂) := by
    intro a b hab
    have hint_eq : ∫ τ in a..b, deriv E τ / E τ = Real.log (E b) - Real.log (E a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hlogE_deriv τ) (hlogE_int a b)
    rw [← hint_eq]
    have hnorm_le : |∫ τ in a..b, deriv E τ / E τ| ≤ ∫ τ in a..b, |deriv E τ / E τ| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun τ ↦ deriv E τ / E τ) hab
    have hpt_le : ∀ τ, |deriv E τ / E τ| ≤
        (1 - θ)⁻¹ * (|deriv (fun u ↦ h u / symmGamma m p u) τ| +
          |deriv (Real.log ∘ symmLambda m p) τ|) := by
      intro τ
      rw [abs_div, abs_of_pos (hE_pos τ)]
      exact (div_le_iff₀ (hE_pos τ)).2
        (abs_deriv_symmEnergy_propagator_le hh_c hm_c hp_c hm_pos hp_pos hh_d hm_d hp_d
          hθ_lt hθ_bd s τ v₀)
    have h1_c := hhg_c1.continuous_deriv_one.abs
    have h2_c := hloglam_c1.continuous_deriv_one.abs
    have hmono : ∫ τ in a..b, |deriv E τ / E τ| ≤
        ∫ τ in a..b, (1 - θ)⁻¹ * (|deriv (fun u ↦ h u / symmGamma m p u) τ| +
          |deriv (Real.log ∘ symmLambda m p) τ|) :=
      intervalIntegral.integral_mono_on hab (hlogE_int a b).abs
        ((continuous_const.mul (h1_c.add h2_c)).intervalIntegrable a b) (fun τ _ ↦ hpt_le τ)
    have hlin : ∫ τ in a..b, (1 - θ)⁻¹ * (|deriv (fun u ↦ h u / symmGamma m p u) τ| +
          |deriv (Real.log ∘ symmLambda m p) τ|) =
        (1 - θ)⁻¹ * ((∫ τ in a..b, |deriv (fun u ↦ h u / symmGamma m p u) τ|) +
          (∫ τ in a..b, |deriv (Real.log ∘ symmLambda m p) τ|)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (h1_c.intervalIntegrable a b) (h2_c.intervalIntegrable a b)]
    refine hnorm_le.trans (hmono.trans ?_)
    rw [hlin]
    refine mul_le_mul_of_nonneg_left (add_le_add (hV₁ a b hab) (hV₂ a b hab))
      (inv_nonneg.2 (sub_pos.2 hθ_lt).le)
  have hlog_ts : |Real.log (E t) - Real.log (E s)| ≤ (1 - θ)⁻¹ * (V₁ + V₂) := by
    rcases le_total s t with hst | hts
    · exact hlog_bound s t hst
    · rw [abs_sub_comm]; exact hlog_bound t s hts
  have hK := abs_le.1 hlog_ts
  rw [← Real.log_div (hE_pos t).ne' (hE_pos s).ne'] at hK
  have hexp1 : Real.exp (-((1 - θ)⁻¹ * (V₁ + V₂))) ≤ E t / E s := by
    calc Real.exp (-((1 - θ)⁻¹ * (V₁ + V₂)))
        ≤ Real.exp (Real.log (E t / E s)) := Real.exp_le_exp.2 hK.1
      _ = E t / E s := Real.exp_log (div_pos (hE_pos t) (hE_pos s))
  have hexp2 : E t / E s ≤ Real.exp ((1 - θ)⁻¹ * (V₁ + V₂)) := by
    calc E t / E s
        = Real.exp (Real.log (E t / E s)) := (Real.exp_log (div_pos (hE_pos t) (hE_pos s))).symm
      _ ≤ Real.exp ((1 - θ)⁻¹ * (V₁ + V₂)) := Real.exp_le_exp.2 hK.2
  rw [← hEs_eq]
  exact ⟨(le_div_iff₀ (hE_pos s)).1 hexp1, (div_le_iff₀ (hE_pos s)).1 hexp2⟩

/-- Comparison `symmNormSq v ≤ √Λ * symmTildeEnergy m p t v` when
`1 ≤ (symmLambda m p t) ^ 2 ≤ Λ`. -/
theorem symmNormSq_le_sqrt_mul_symmTildeEnergy {m p : ℝ → ℝ} {t Λ : ℝ}
    (hm : 0 < m t) (hp : 0 < p t) (hlam_lo : 1 ≤ (symmLambda m p t) ^ 2)
    (hlam_hi : (symmLambda m p t) ^ 2 ≤ Λ) (v : ℂ × ℂ) :
    symmNormSq v ≤ Real.sqrt Λ * symmTildeEnergy m p t v := by
  have hlam : 0 < symmLambda m p t := symmLambda_pos hm hp
  have h1_le_lam : 1 ≤ symmLambda m p t := by nlinarith
  have hlam_le_sq : symmLambda m p t ≤ Real.sqrt Λ := by
    simpa [Real.sqrt_sq hlam.le] using Real.sqrt_le_sqrt hlam_hi
  have h1_le_sq : 1 ≤ Real.sqrt Λ := h1_le_lam.trans hlam_le_sq
  have h2 : 1 ≤ Real.sqrt Λ * (symmLambda m p t)⁻¹ := by
    rw [inv_eq_one_div, mul_one_div, one_le_div hlam]
    exact hlam_le_sq
  rw [symmNormSq_apply, symmTildeEnergy_apply, mul_add]
  have h1_le : ‖v.1‖ ^ 2 ≤ Real.sqrt Λ * (symmLambda m p t * ‖v.1‖ ^ 2) := by
    calc ‖v.1‖ ^ 2 = 1 * ‖v.1‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.sqrt Λ * symmLambda m p t) * ‖v.1‖ ^ 2 := by gcongr; nlinarith
      _ = Real.sqrt Λ * (symmLambda m p t * ‖v.1‖ ^ 2) := by ring
  have h2_le : ‖v.2‖ ^ 2 ≤ Real.sqrt Λ * ((symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2) := by
    calc ‖v.2‖ ^ 2 = 1 * ‖v.2‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.sqrt Λ * (symmLambda m p t)⁻¹) * ‖v.2‖ ^ 2 := by gcongr
      _ = Real.sqrt Λ * ((symmLambda m p t)⁻¹ * ‖v.2‖ ^ 2) := by ring
  exact add_le_add h1_le h2_le

/-- Comparison `symmTildeEnergy m p t v ≤ √Λ * symmNormSq v` when
`1 ≤ (symmLambda m p t) ^ 2 ≤ Λ`. -/
theorem symmTildeEnergy_le_sqrt_mul_symmNormSq {m p : ℝ → ℝ} {t Λ : ℝ}
    (hm : 0 < m t) (hp : 0 < p t) (hlam_lo : 1 ≤ (symmLambda m p t) ^ 2)
    (hlam_hi : (symmLambda m p t) ^ 2 ≤ Λ) (v : ℂ × ℂ) :
    symmTildeEnergy m p t v ≤ Real.sqrt Λ * symmNormSq v := by
  have hlam : 0 < symmLambda m p t := symmLambda_pos hm hp
  have h1_le_lam : 1 ≤ symmLambda m p t := by nlinarith
  have hlam_le_sq : symmLambda m p t ≤ Real.sqrt Λ := by
    simpa [Real.sqrt_sq hlam.le] using Real.sqrt_le_sqrt hlam_hi
  have h1_le_sq : 1 ≤ Real.sqrt Λ := h1_le_lam.trans hlam_le_sq
  have hinv_le : (symmLambda m p t)⁻¹ ≤ Real.sqrt Λ :=
    (inv_le_one_of_one_le₀ h1_le_lam).trans h1_le_sq
  rw [symmTildeEnergy_apply, symmNormSq_apply, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hlam_le_sq (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))

/-- Uniform Euclidean norm-squared bounds for `symmPropagator` with explicit positive constants
depending only on `θ, Λ, V₁, V₂`. -/
theorem symmPropagator_normSq_bounds {h m p : ℝ → ℝ} {θ Λ V₁ V₂ : ℝ}
    (hh : ContDiff ℝ 1 h) (hm : ContDiff ℝ 1 m) (hp : ContDiff ℝ 1 p)
    (hm_pos : ∀ τ, 0 < m τ) (hp_pos : ∀ τ, 0 < p τ)
    (_hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1) (hθ_bd : ∀ τ, |h τ| / symmGamma m p τ ≤ θ)
    (hlam_lo : ∀ τ, 1 ≤ (symmLambda m p τ) ^ 2)
    (hlam_hi : ∀ τ, (symmLambda m p τ) ^ 2 ≤ Λ)
    (hV₁ : ∀ a b, a ≤ b → ∫ τ in a..b, |deriv (fun τ ↦ h τ / symmGamma m p τ) τ| ≤ V₁)
    (hV₂ : ∀ a b, a ≤ b → ∫ τ in a..b, |deriv (Real.log ∘ symmLambda m p) τ| ≤ V₂)
    (t s : ℝ) (v₀ : ℂ × ℂ) :
    Λ⁻¹ * ((1 - θ) / (1 + θ)) * Real.exp (-((1 - θ)⁻¹ * (V₁ + V₂))) * symmNormSq v₀ ≤
        symmNormSq (symmPropagator h m p t s v₀) ∧
      symmNormSq (symmPropagator h m p t s v₀) ≤
        Λ * ((1 + θ) / (1 - θ)) * Real.exp ((1 - θ)⁻¹ * (V₁ + V₂)) * symmNormSq v₀ := by
  have hE := symmEnergy_propagator_bounds hh hm hp hm_pos hp_pos hθ_lt hθ_bd hV₁ hV₂ t s v₀
  set K : ℝ := (1 - θ)⁻¹ * (V₁ + V₂)
  set v := symmPropagator h m p t s v₀
  have hE1 : Real.exp (-K) * symmEnergy h m p s v₀ ≤ symmEnergy h m p t v := hE.1
  have hE2 : symmEnergy h m p t v ≤ Real.exp K * symmEnergy h m p s v₀ := hE.2
  have hΛ_ge1 : 1 ≤ Λ := (hlam_lo 0).trans (hlam_hi 0)
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge1
  have hsqΛ_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ_pos
  have h1m_pos : 0 < 1 - θ := sub_pos.2 hθ_lt
  have h1p_pos : 0 < 1 + θ := by linarith
  have hnorm_t_hi : symmNormSq v ≤ Real.sqrt Λ * symmTildeEnergy m p t v :=
    symmNormSq_le_sqrt_mul_symmTildeEnergy (hm_pos t) (hp_pos t) (hlam_lo t) (hlam_hi t) v
  have hnorm_t_lo : (Real.sqrt Λ)⁻¹ * symmTildeEnergy m p t v ≤ symmNormSq v := by
    rw [inv_mul_le_iff₀ hsqΛ_pos]
    exact symmTildeEnergy_le_sqrt_mul_symmNormSq (hm_pos t) (hp_pos t) (hlam_lo t) (hlam_hi t) v
  have hnorm_s_hi : symmTildeEnergy m p s v₀ ≤ Real.sqrt Λ * symmNormSq v₀ :=
    symmTildeEnergy_le_sqrt_mul_symmNormSq (hm_pos s) (hp_pos s) (hlam_lo s) (hlam_hi s) v₀
  have hnorm_s_lo : (Real.sqrt Λ)⁻¹ * symmNormSq v₀ ≤ symmTildeEnergy m p s v₀ := by
    rw [inv_mul_le_iff₀ hsqΛ_pos]
    exact symmNormSq_le_sqrt_mul_symmTildeEnergy (hm_pos s) (hp_pos s) (hlam_lo s) (hlam_hi s) v₀
  have hc_t_hi : (1 + θ)⁻¹ * symmEnergy h m p t v ≤ symmTildeEnergy m p t v := by
    rw [inv_mul_le_iff₀ h1p_pos]
    exact symmEnergy_le_symmTildeEnergy (hm_pos t) (hp_pos t) (hθ_bd t) v
  have hc_s_lo : (1 - θ) * symmTildeEnergy m p s v₀ ≤ symmEnergy h m p s v₀ :=
    symmTildeEnergy_le_symmEnergy (hm_pos s) (hp_pos s) (hθ_bd s) v₀
  have hc_s_hi : symmEnergy h m p s v₀ ≤ (1 + θ) * symmTildeEnergy m p s v₀ :=
    symmEnergy_le_symmTildeEnergy (hm_pos s) (hp_pos s) (hθ_bd s) v₀
  have hsq_mul : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ_pos.le
  have hsq_inv : (Real.sqrt Λ)⁻¹ * (Real.sqrt Λ)⁻¹ = Λ⁻¹ := by
    rw [← mul_inv, hsq_mul]
  constructor
  · calc Λ⁻¹ * ((1 - θ) / (1 + θ)) * Real.exp (-K) * symmNormSq v₀
        = (Real.sqrt Λ)⁻¹ * (1 + θ)⁻¹ * Real.exp (-K) * (1 - θ) *
            ((Real.sqrt Λ)⁻¹ * symmNormSq v₀) := by
          rw [← hsq_inv]; ring
      _ ≤ (Real.sqrt Λ)⁻¹ * (1 + θ)⁻¹ * Real.exp (-K) * (1 - θ) * symmTildeEnergy m p s v₀ := by
          gcongr
      _ = (Real.sqrt Λ)⁻¹ * (1 + θ)⁻¹ * Real.exp (-K) * ((1 - θ) * symmTildeEnergy m p s v₀) := by
          ring
      _ ≤ (Real.sqrt Λ)⁻¹ * (1 + θ)⁻¹ * Real.exp (-K) * symmEnergy h m p s v₀ := by
          gcongr
      _ = (Real.sqrt Λ)⁻¹ * (1 + θ)⁻¹ * (Real.exp (-K) * symmEnergy h m p s v₀) := by ring
      _ ≤ (Real.sqrt Λ)⁻¹ * (1 + θ)⁻¹ * symmEnergy h m p t v := by gcongr
      _ = (Real.sqrt Λ)⁻¹ * ((1 + θ)⁻¹ * symmEnergy h m p t v) := by ring
      _ ≤ (Real.sqrt Λ)⁻¹ * symmTildeEnergy m p t v := by gcongr
      _ ≤ symmNormSq v := hnorm_t_lo
  · calc symmNormSq v
        ≤ Real.sqrt Λ * symmTildeEnergy m p t v := hnorm_t_hi
      _ ≤ Real.sqrt Λ * ((1 - θ)⁻¹ * symmEnergy h m p t v) := by
          gcongr
          rw [le_inv_mul_iff₀ h1m_pos]
          exact symmTildeEnergy_le_symmEnergy (hm_pos t) (hp_pos t) (hθ_bd t) v
      _ ≤ Real.sqrt Λ * ((1 - θ)⁻¹ * (Real.exp K * symmEnergy h m p s v₀)) := by gcongr
      _ ≤ Real.sqrt Λ * ((1 - θ)⁻¹ * (Real.exp K * ((1 + θ) * symmTildeEnergy m p s v₀))) := by
          gcongr
      _ ≤ Real.sqrt Λ * ((1 - θ)⁻¹ * (Real.exp K * ((1 + θ) * (Real.sqrt Λ * symmNormSq v₀)))) := by
          gcongr
      _ = (Real.sqrt Λ * Real.sqrt Λ) * ((1 + θ) / (1 - θ)) * Real.exp K * symmNormSq v₀ := by
          ring
      _ = Λ * ((1 + θ) / (1 - θ)) * Real.exp K * symmNormSq v₀ := by rw [hsq_mul]

end GeneralSymmODE

/-! ### Polynomial-Sign $L^1$ Variation Helpers -/

section PolynomialSignHelpers

/-- Quadratic polynomial representing `stripAlpha t k ξ`. -/
def stripAlphaPoly (k : ℤ) (ξ : ℝ) : Polynomial ℝ :=
  Polynomial.C ((k : ℝ) ^ 2) + (Polynomial.C ξ - Polynomial.C (k : ℝ) * Polynomial.X) ^ 2

/-- Evaluation of `stripAlphaPoly` recovers `stripAlpha`. -/
@[simp, grind =]
theorem stripAlphaPoly_eval (k : ℤ) (ξ t : ℝ) :
    (stripAlphaPoly k ξ).eval t = stripAlpha t k ξ := by
  simp [stripAlphaPoly, stripAlpha_apply]

/-- Derivative evaluation of `stripAlphaPoly`. -/
theorem stripAlphaPoly_deriv_eval (k : ℤ) (ξ t : ℝ) :
    (Polynomial.derivative (stripAlphaPoly k ξ)).eval t = -2 * (k : ℝ) * (ξ - (k : ℝ) * t) := by
  have hfun : (fun τ ↦ (stripAlphaPoly k ξ).eval τ) = (fun τ ↦ stripAlpha τ k ξ) :=
    funext (stripAlphaPoly_eval k ξ)
  have hd : HasDerivAt (fun τ ↦ (stripAlphaPoly k ξ).eval τ)
      (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) t := by
    rw [hfun]; exact hasDerivAt_stripAlpha t k ξ
  exact ((stripAlphaPoly k ξ).hasDerivAt t).unique hd

/-- Degree bound `(stripAlphaPoly k ξ).natDegree ≤ 2`. -/
theorem stripAlphaPoly_natDegree_le (k : ℤ) (ξ : ℝ) :
    (stripAlphaPoly k ξ).natDegree ≤ 2 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · simp
  · refine le_trans Polynomial.natDegree_pow_le ?_
    have h1 : (Polynomial.C ξ - Polynomial.C (k : ℝ) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp
    omega

private lemma natDegree_mul_derivative_le {A Q : Polynomial ℝ} {d : ℕ}
    (hA : A.natDegree ≤ 1) (hQ : Q.natDegree ≤ d) :
    (A * Polynomial.derivative Q).natDegree ≤ d := by
  by_cases hQ0 : Q.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 hQ0
    simp
  · refine le_trans Polynomial.natDegree_mul_le ?_
    have hQd := Polynomial.natDegree_derivative_le (p := Q)
    omega

private lemma polynomial_continuous_eval (p : Polynomial ℝ) :
    Continuous (fun t ↦ p.eval t) :=
  continuous_iff_continuousAt.2 fun t ↦ (p.hasDerivAt t).continuousAt

/-- Compact-interval $L^1$ derivative bound for ratios `(A' / 4) * √R / √S` where `A` has degree
`≤ 2` and `R, S` are strictly positive real polynomials of degrees at most `dR, dS`. -/
theorem intervalIntegral_abs_deriv_alpha_mul_sqrt_div_sqrt_le
    {A R S : Polynomial ℝ} {dR dS : ℕ} {θ a b : ℝ}
    (hA : A.natDegree ≤ 2) (hR : R.natDegree ≤ dR) (hS : S.natDegree ≤ dS)
    (hR_pos : ∀ t, 0 < R.eval t) (hS_pos : ∀ t, 0 < S.eval t)
    (hθ_nn : 0 ≤ θ) (hab : a ≤ b)
    (hf_bd : ∀ t,
      |((Polynomial.derivative A).eval t / 4) * Real.sqrt (R.eval t) / Real.sqrt (S.eval t)| ≤ θ) :
    ∫ t in a..b, |deriv (fun τ ↦
        ((Polynomial.derivative A).eval τ / 4) * Real.sqrt (R.eval τ) /
          Real.sqrt (S.eval τ)) t| ≤
      2 * ((dR + dS : ℝ) + 1) * θ := by
  set A' := Polynomial.derivative A
  set A'' := Polynomial.derivative A'
  set R' := Polynomial.derivative R
  set S' := Polynomial.derivative S
  set f : ℝ → ℝ := fun τ ↦ (A'.eval τ / 4) * Real.sqrt (R.eval τ) / Real.sqrt (S.eval τ)
  set P : Polynomial ℝ := Polynomial.C 2 * A'' * R * S + A' * R' * S - A' * R * S'
  set w : ℝ → ℝ := fun τ ↦ (8 * Real.sqrt (R.eval τ) * S.eval τ * Real.sqrt (S.eval τ))⁻¹
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦ by
    have := (Real.sqrt_pos.2 (hR_pos t)).le
    have := (hS_pos t).le
    have := (Real.sqrt_pos.2 (hS_pos t)).le
    dsimp [w]; positivity
  have hf_deriv : ∀ t, HasDerivAt f (w t * P.eval t) t := by
    intro t
    have hnum := ((A'.hasDerivAt t).div_const 4).mul ((R.hasDerivAt t).sqrt (hR_pos t).ne')
    have hquot := hnum.div ((S.hasDerivAt t).sqrt (hS_pos t).ne') (Real.sqrt_pos.2 (hS_pos t)).ne'
    refine hquot.congr_deriv ?_
    have hr_ne : Real.sqrt (R.eval t) ≠ 0 := (Real.sqrt_pos.2 (hR_pos t)).ne'
    have hs_ne : Real.sqrt (S.eval t) ≠ 0 := (Real.sqrt_pos.2 (hS_pos t)).ne'
    dsimp [w, P]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hr_ne, hs_ne, (hR_pos t).ne', (hS_pos t).ne']
    rw [Real.sq_sqrt (hR_pos t).le, Real.sq_sqrt (hS_pos t).le]
    ring
  have hf_cont : Continuous f :=
    (((polynomial_continuous_eval A').div_const 4).mul (polynomial_continuous_eval R).sqrt).div
      (polynomial_continuous_eval S).sqrt (fun t ↦ (Real.sqrt_pos.2 (hS_pos t)).ne')
  have hf'_cont : Continuous (fun t ↦ w t * P.eval t) := by
    have hw_c : Continuous w := Continuous.inv₀
      (((continuous_const.mul (polynomial_continuous_eval R).sqrt).mul
        (polynomial_continuous_eval S)).mul (polynomial_continuous_eval S).sqrt)
      (fun t ↦ by
        have := Real.sqrt_pos.2 (hR_pos t)
        have := hS_pos t
        have := Real.sqrt_pos.2 (hS_pos t)
        positivity)
    exact hw_c.mul (polynomial_continuous_eval P)
  have hA'_deg : A'.natDegree ≤ 1 := (Polynomial.natDegree_derivative_le (p := A)).trans (by omega)
  have hA''_deg : A''.natDegree ≤ 0 :=
    (Polynomial.natDegree_derivative_le (p := A')).trans (by omega)
  have hP_deg : P.natDegree ≤ dR + dS := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have h2A'' : (Polynomial.C 2 * A'').natDegree ≤ 0 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C]; omega
        have h2A''R : (Polynomial.C 2 * A'' * R).natDegree ≤ dR :=
          le_trans Polynomial.natDegree_mul_le (by omega)
        exact add_le_add h2A''R hS
      · exact le_trans Polynomial.natDegree_mul_le
          (add_le_add (natDegree_mul_derivative_le hA'_deg hR) hS)
    · have h_mul : (A' * R * S').natDegree = ((A' * S') * R).natDegree := by ring_nf
      rw [h_mul]
      have h1 : (A' * S').natDegree ≤ dS := natDegree_mul_derivative_le hA'_deg hS
      exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hint_eq : ∫ t in a..b, |deriv f t| = ∫ t in a..b, |w t * P.eval t| := by
    congr 1 with t; rw [(hf_deriv t).deriv]
  rw [hint_eq]
  have hd_cast : ((dR + dS : ℕ) : ℝ) = (dR + dS : ℝ) := by push_cast; rfl
  rw [← hd_cast]
  exact MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le hab hθ_nn
    hf_cont.continuousOn (fun t _ ↦ hf_bd t) (fun t _ ↦ hf_deriv t)
    (hf'_cont.intervalIntegrable a b) (fun t _ ↦ hw_nonneg t) (fun _ _ ↦ rfl) hP_deg

/-- Compact-interval $L^1$ derivative bound `∫ t in a..b, |deriv (Real.log ∘ √F) t| ≤ Real.log Λ`
for functions of the form `F t = 1 + a₁ / α(t)² + a₂ / (α(t) + a₃)` bounded by `Λ`. -/
theorem intervalIntegral_abs_deriv_log_sqrt_inv_alpha_le
    {k : ℤ} (hk : k ≠ 0) (ξ a₁ a₂ a₃ Λ a b : ℝ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hΛ : ∀ t, 1 + a₁ / (stripAlpha t k ξ) ^ 2 + a₂ / (stripAlpha t k ξ + a₃) ≤ Λ)
    (hab : a ≤ b) :
    ∫ t in a..b, |deriv (fun τ ↦ Real.log (Real.sqrt
        (1 + a₁ / (stripAlpha τ k ξ) ^ 2 + a₂ / (stripAlpha τ k ξ + a₃)))) t| ≤
      Real.log Λ := by
  set F : ℝ → ℝ := fun τ ↦ 1 + a₁ / (stripAlpha τ k ξ) ^ 2 + a₂ / (stripAlpha τ k ξ + a₃)
  have hF_ge1 : ∀ t, 1 ≤ F t := fun t ↦ by
    have hα : 0 < stripAlpha t k ξ := stripAlpha_pos t hk ξ
    have h1 : 0 ≤ a₁ / (stripAlpha t k ξ) ^ 2 := by positivity
    have h2 : 0 ≤ a₂ / (stripAlpha t k ξ + a₃) := by positivity
    dsimp [F]; linarith
  have hΛ_ge1 : 1 ≤ Λ := (hF_ge1 0).trans (hΛ 0)
  have hM_nn : 0 ≤ (1 / 4 : ℝ) * Real.log Λ :=
    mul_nonneg (by norm_num) (Real.log_nonneg hΛ_ge1)
  set f : ℝ → ℝ := fun τ ↦ Real.log (Real.sqrt (F τ)) - (1 / 4 : ℝ) * Real.log Λ
  set P : Polynomial ℝ :=
    Polynomial.C (2 * (k : ℝ)) * (Polynomial.C ξ - Polynomial.C (k : ℝ) * Polynomial.X)
  set w : ℝ → ℝ := fun τ ↦
    (2 * a₁ / (stripAlpha τ k ξ) ^ 3 + a₂ / (stripAlpha τ k ξ + a₃) ^ 2) / (2 * F τ)
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦ by
    have hα : 0 < stripAlpha t k ξ := stripAlpha_pos t hk ξ
    have hF : 0 < F t := zero_lt_one.trans_le (hF_ge1 t)
    dsimp [w]; positivity
  have hf_bound : ∀ t, |f t| ≤ (1 / 4 : ℝ) * Real.log Λ := fun t ↦ by
    have hF_pos : 0 < F t := zero_lt_one.trans_le (hF_ge1 t)
    have hlog_lo : 0 ≤ Real.log (F t) := Real.log_nonneg (hF_ge1 t)
    have hlog_hi : Real.log (F t) ≤ Real.log Λ := Real.log_le_log hF_pos (hΛ t)
    have hsq : Real.log (Real.sqrt (F t)) = (1 / 2 : ℝ) * Real.log (F t) := by
      rw [Real.log_sqrt hF_pos.le]; ring
    rw [abs_le]; dsimp [f]; rw [hsq]; constructor <;> linarith
  have hF_deriv : ∀ t, HasDerivAt F
      (-(2 * a₁ / (stripAlpha t k ξ) ^ 3 + a₂ / (stripAlpha t k ξ + a₃) ^ 2) *
        (-2 * (k : ℝ) * (ξ - (k : ℝ) * t))) t := fun t ↦ by
    have hα := hasDerivAt_stripAlpha t k ξ
    have hα_pos : 0 < stripAlpha t k ξ := stripAlpha_pos t hk ξ
    have hα_sq : HasDerivAt (fun τ ↦ (stripAlpha τ k ξ) ^ 2)
        (2 * stripAlpha t k ξ * (-2 * (k : ℝ) * (ξ - (k : ℝ) * t))) t := by
      convert hα.pow 2 using 1
      ring
    have h1 := (hasDerivAt_const t a₁).div hα_sq (pow_ne_zero 2 hα_pos.ne')
    have h2 := (hasDerivAt_const t a₂).div (hα.add_const a₃)
      (add_pos_of_pos_of_nonneg hα_pos ha₃).ne'
    refine (((hasDerivAt_const t (1 : ℝ)).add h1).add h2).congr_deriv ?_
    field_simp [hα_pos.ne', (add_pos_of_pos_of_nonneg hα_pos ha₃).ne']
    ring
  have hf_deriv : ∀ t, HasDerivAt f (w t * P.eval t) t := fun t ↦ by
    have hF_pos : 0 < F t := zero_lt_one.trans_le (hF_ge1 t)
    have hsq_pos : 0 < Real.sqrt (F t) := Real.sqrt_pos.2 hF_pos
    have hlog_d := (((hF_deriv t).sqrt hF_pos.ne').log hsq_pos.ne').sub_const
      ((1 / 4 : ℝ) * Real.log Λ)
    refine hlog_d.congr_deriv ?_
    dsimp [w, P]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hsq_pos.ne', hF_pos.ne']
    rw [Real.sq_sqrt hF_pos.le]
  have hα_c := continuous_stripAlpha k ξ
  have hF_c : Continuous F :=
    (continuous_const.add (continuous_const.div (hα_c.pow 2)
      (fun t ↦ pow_ne_zero 2 (stripAlpha_pos t hk ξ).ne'))).add
      (continuous_const.div (hα_c.add continuous_const)
        (fun t ↦ (add_pos_of_pos_of_nonneg (stripAlpha_pos t hk ξ) ha₃).ne'))
  have hf_cont : Continuous f :=
    ((hF_c.sqrt.log (fun t ↦ (Real.sqrt_pos.2
      (zero_lt_one.trans_le (hF_ge1 t))).ne'))).sub continuous_const
  have hw_c : Continuous w :=
    ((continuous_const.div (hα_c.pow 3)
      (fun t ↦ pow_ne_zero 3 (stripAlpha_pos t hk ξ).ne')).add
      (continuous_const.div ((hα_c.add continuous_const).pow 2)
        (fun t ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg
          (stripAlpha_pos t hk ξ) ha₃).ne'))).div
      (continuous_const.mul hF_c)
      (fun t ↦ mul_ne_zero two_ne_zero (zero_lt_one.trans_le (hF_ge1 t)).ne')
  have hP_deg : P.natDegree ≤ 1 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_le
  have hint_eq : ∫ t in a..b, |deriv (fun τ ↦ Real.log (Real.sqrt (F τ))) t| =
      ∫ t in a..b, |w t * P.eval t| := by
    congr 1 with t
    have hfd : deriv f t = deriv (fun τ ↦ Real.log (Real.sqrt (F τ))) t :=
      deriv_sub_const ((1 / 4 : ℝ) * Real.log Λ)
    rw [← hfd, (hf_deriv t).deriv]
  rw [hint_eq]
  have hbound := MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le hab hM_nn
    hf_cont.continuousOn (fun t _ ↦ hf_bound t) (fun t _ ↦ hf_deriv t)
    ((hw_c.mul (polynomial_continuous_eval P)).intervalIntegrable a b) (fun t _ ↦ hw_nonneg t)
    (fun _ _ ↦ rfl) hP_deg
  have hcalc : (2 : ℝ) * ((1 : ℝ) + 1) * ((1 / 4 : ℝ) * Real.log Λ) = Real.log Λ := by ring
  simpa only [Nat.cast_one, hcalc] using hbound

end PolynomialSignHelpers

end Papers.arxiv_2401_17102

end
