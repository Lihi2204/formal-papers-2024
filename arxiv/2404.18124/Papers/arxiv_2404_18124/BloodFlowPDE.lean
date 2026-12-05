module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Liu, Wasilij Barsukow, "An
   Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a
   One-dimensional Blood Flow Model", arXiv:2404.18124, https://arxiv.org/abs/2404.18124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Blood Flow PDE Model

This module formalizes the one-dimensional blood flow PDE model in thin-walled deformable elastic
tubes, its constitutive tube laws, conservative and primitive variable formulations, flux Jacobian
diagonalization and strict hyperbolicity, smooth PDE equivalences, and steady-state
characterizations.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18124

open scoped Matrix

/-! ## Constitutive Tube Law -/

/-- Constitutive parameters of the collapsible-tube pressure law: fluid density `ρ > 0` and
real exponents `m > 0`, `n ∈ (-2, 0]`. -/
@[ext]
structure TubeLaw where
  /-- Constant blood density `ρ > 0`. -/
  ρ : ℝ
  /-- Positive upper exponent `m > 0` in the transmural pressure law. -/
  m : ℝ
  /-- Nonpositive lower exponent `n ∈ (-2, 0]` in the transmural pressure law. -/
  n : ℝ
  /-- Positivity of the fluid density. -/
  ρ_pos : 0 < ρ
  /-- Positivity of the upper exponent. -/
  m_pos : 0 < m
  /-- Strict lower bound `-2 < n`. -/
  n_gt : -2 < n
  /-- Nonpositivity `n ≤ 0`. -/
  n_le : n ≤ 0

namespace TubeLaw

/-- Fluid density is nonzero. -/
theorem ρ_ne_zero (tl : TubeLaw) : tl.ρ ≠ 0 := tl.ρ_pos.ne'

/-- `m + 1` is strictly positive. -/
theorem m_add_one_pos (tl : TubeLaw) : 0 < tl.m + 1 := by linarith [tl.m_pos]

/-- `m + 1` is nonzero. -/
theorem m_add_one_ne_zero (tl : TubeLaw) : tl.m + 1 ≠ 0 := tl.m_add_one_pos.ne'

/-- `n + 1` is nonzero whenever `n ≠ -1`. -/
theorem n_add_one_ne_zero (tl : TubeLaw) (hn : tl.n ≠ -1) : tl.n + 1 ≠ 0 := by
  intro h; apply hn; linarith

end TubeLaw

/-- Standard arterial tube law with exponents `m = 1 / 2` and `n = 0`. -/
def arteryTubeLaw (ρ : ℝ) (hρ : 0 < ρ) : TubeLaw :=
  { ρ := ρ, m := 1 / 2, n := 0, ρ_pos := hρ,
    m_pos := by norm_num, n_gt := by norm_num, n_le := by norm_num }

/-- Fluid density of `arteryTubeLaw`. -/
@[simp, grind =] theorem arteryTubeLaw_ρ (ρ : ℝ) (hρ : 0 < ρ) :
    (arteryTubeLaw ρ hρ).ρ = ρ := by rfl

/-- Upper exponent of `arteryTubeLaw`. -/
@[simp, grind =] theorem arteryTubeLaw_m (ρ : ℝ) (hρ : 0 < ρ) :
    (arteryTubeLaw ρ hρ).m = 1 / 2 := by rfl

/-- Lower exponent of `arteryTubeLaw`. -/
@[simp, grind =] theorem arteryTubeLaw_n (ρ : ℝ) (hρ : 0 < ρ) :
    (arteryTubeLaw ρ hρ).n = 0 := by rfl

/-- The arterial lower exponent `n = 0` avoids the logarithmic singularity `n = -1`. -/
theorem arteryTubeLaw_n_ne_neg_one (ρ : ℝ) (hρ : 0 < ρ) : (arteryTubeLaw ρ hρ).n ≠ -1 := by simp

/-- Standard venous tube law with exponents `m = 10` and `n = -3 / 2`. -/
def veinTubeLaw (ρ : ℝ) (hρ : 0 < ρ) : TubeLaw :=
  { ρ := ρ, m := 10, n := -3 / 2, ρ_pos := hρ,
    m_pos := by norm_num, n_gt := by norm_num, n_le := by norm_num }

/-- Fluid density of `veinTubeLaw`. -/
@[simp, grind =] theorem veinTubeLaw_ρ (ρ : ℝ) (hρ : 0 < ρ) :
    (veinTubeLaw ρ hρ).ρ = ρ := by rfl

/-- Upper exponent of `veinTubeLaw`. -/
@[simp, grind =] theorem veinTubeLaw_m (ρ : ℝ) (hρ : 0 < ρ) :
    (veinTubeLaw ρ hρ).m = 10 := by rfl

/-- Lower exponent of `veinTubeLaw`. -/
@[simp, grind =] theorem veinTubeLaw_n (ρ : ℝ) (hρ : 0 < ρ) :
    (veinTubeLaw ρ hρ).n = -3 / 2 := by rfl

/-- The venous lower exponent `n = -3 / 2` avoids the logarithmic singularity `n = -1`. -/
theorem veinTubeLaw_n_ne_neg_one (ρ : ℝ) (hρ : 0 < ρ) : (veinTubeLaw ρ hρ).n ≠ -1 := by
  rw [veinTubeLaw_n]; norm_num

/-- Critical-exponent tube law with `m = 1 / 2` and `n = -1`, witnessing the logarithmic
singularity in the power-law antiderivative formula. -/
def criticalExponentTubeLaw (ρ : ℝ) (hρ : 0 < ρ) : TubeLaw :=
  { ρ := ρ, m := 1 / 2, n := -1, ρ_pos := hρ,
    m_pos := by norm_num, n_gt := by norm_num, n_le := by norm_num }

/-- Fluid density of `criticalExponentTubeLaw`. -/
@[simp, grind =] theorem criticalExponentTubeLaw_ρ (ρ : ℝ) (hρ : 0 < ρ) :
    (criticalExponentTubeLaw ρ hρ).ρ = ρ := by rfl

/-- Upper exponent of `criticalExponentTubeLaw`. -/
@[simp, grind =] theorem criticalExponentTubeLaw_m (ρ : ℝ) (hρ : 0 < ρ) :
    (criticalExponentTubeLaw ρ hρ).m = 1 / 2 := by rfl

/-- Lower exponent of `criticalExponentTubeLaw`. -/
@[simp, grind =] theorem criticalExponentTubeLaw_n (ρ : ℝ) (hρ : 0 < ρ) :
    (criticalExponentTubeLaw ρ hρ).n = -1 := by rfl

/-! ## Transmural Pressure and Antiderivatives -/

namespace TubeLaw

/-- Dimensionless transmural pressure `ϕ(a) = a ^ m - a ^ n`. -/
def transmuralPressure (tl : TubeLaw) (a : ℝ) : ℝ := a ^ tl.m - a ^ tl.n

/-- Derivative `ϕ'(a) = m * a ^ (m - 1) - n * a ^ (n - 1)` of the transmural pressure. -/
def transmuralPressureDeriv (tl : TubeLaw) (a : ℝ) : ℝ :=
  tl.m * a ^ (tl.m - 1) - tl.n * a ^ (tl.n - 1)

/-- Power-law antiderivative `Φ(a) = a ^ (m + 1) / (m + 1) - a ^ (n + 1) / (n + 1)` of `ϕ`
(valid for `n ≠ -1`). -/
def transmuralAntideriv (tl : TubeLaw) (a : ℝ) : ℝ :=
  a ^ (tl.m + 1) / (tl.m + 1) - a ^ (tl.n + 1) / (tl.n + 1)

/-- Power-law flux potential
`Φ̃(a) = (m / (m + 1)) * a ^ (m + 1) - (n / (n + 1)) * a ^ (n + 1)` (valid for `n ≠ -1`). -/
def transmuralFluxPotential (tl : TubeLaw) (a : ℝ) : ℝ :=
  tl.m / (tl.m + 1) * a ^ (tl.m + 1) - tl.n / (tl.n + 1) * a ^ (tl.n + 1)

end TubeLaw

/-- Logarithmic antiderivative `Φ_log(a) = a ^ (m + 1) / (m + 1) - log a` for `n = -1`. -/
def transmuralAntiderivLog (m a : ℝ) : ℝ := a ^ (m + 1) / (m + 1) - Real.log a

/-- Logarithmic flux potential `Φ̃_log(a) = (m / (m + 1)) * a ^ (m + 1) + log a - 1` for
`n = -1`. -/
def transmuralFluxPotentialLog (m a : ℝ) : ℝ := m / (m + 1) * a ^ (m + 1) + Real.log a - 1

/-- Definitional expansion of `TubeLaw.transmuralPressure`. -/
theorem transmuralPressure_def (tl : TubeLaw) (a : ℝ) :
    tl.transmuralPressure a = a ^ tl.m - a ^ tl.n := by rfl

/-- Definitional expansion of `TubeLaw.transmuralPressureDeriv`. -/
theorem transmuralPressureDeriv_def (tl : TubeLaw) (a : ℝ) :
    tl.transmuralPressureDeriv a = tl.m * a ^ (tl.m - 1) - tl.n * a ^ (tl.n - 1) := by rfl

/-- Definitional expansion of `TubeLaw.transmuralAntideriv`. -/
theorem transmuralAntideriv_def (tl : TubeLaw) (a : ℝ) :
    tl.transmuralAntideriv a = a ^ (tl.m + 1) / (tl.m + 1) - a ^ (tl.n + 1) / (tl.n + 1) := by rfl

/-- Definitional expansion of `TubeLaw.transmuralFluxPotential`. -/
theorem transmuralFluxPotential_def (tl : TubeLaw) (a : ℝ) :
    tl.transmuralFluxPotential a =
      tl.m / (tl.m + 1) * a ^ (tl.m + 1) - tl.n / (tl.n + 1) * a ^ (tl.n + 1) := by rfl

/-- Definitional expansion of `transmuralAntiderivLog`. -/
theorem transmuralAntiderivLog_def (m a : ℝ) :
    transmuralAntiderivLog m a = a ^ (m + 1) / (m + 1) - Real.log a := by rfl

/-- Definitional expansion of `transmuralFluxPotentialLog`. -/
theorem transmuralFluxPotentialLog_def (m a : ℝ) :
    transmuralFluxPotentialLog m a = m / (m + 1) * a ^ (m + 1) + Real.log a - 1 := by rfl

/-- The transmural pressure vanishes in the unloaded configuration `a = 1`. -/
@[simp, grind =] theorem transmuralPressure_one (tl : TubeLaw) : tl.transmuralPressure 1 = 0 := by
  rw [transmuralPressure_def, Real.one_rpow, Real.one_rpow, sub_self]

/-- Arterial transmural pressure simplifies to `√a - 1`. -/
theorem arteryTubeLaw_transmuralPressure (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) :
    (arteryTubeLaw ρ hρ).transmuralPressure a = Real.sqrt a - 1 := by
  rw [transmuralPressure_def, arteryTubeLaw_m, arteryTubeLaw_n, Real.rpow_zero,
    Real.sqrt_eq_rpow]

/-- Arterial flux potential simplifies to `a ^ (3 / 2) / 3`. -/
theorem arteryTubeLaw_transmuralFluxPotential (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) :
    (arteryTubeLaw ρ hρ).transmuralFluxPotential a = a ^ (3 / 2 : ℝ) / 3 := by
  rw [transmuralFluxPotential_def, arteryTubeLaw_m, arteryTubeLaw_n]
  norm_num; ring

/-- The transmural pressure derivative is strictly positive on `(0, ∞)`. -/
theorem transmuralPressureDeriv_pos (tl : TubeLaw) {a : ℝ} (ha : 0 < a) :
    0 < tl.transmuralPressureDeriv a := by
  rw [transmuralPressureDeriv_def]
  have hm_term : 0 < tl.m * a ^ (tl.m - 1) := mul_pos tl.m_pos (Real.rpow_pos_of_pos ha _)
  have hn_term : 0 ≤ -tl.n * a ^ (tl.n - 1) :=
    mul_nonneg (neg_nonneg.mpr tl.n_le) (Real.rpow_pos_of_pos ha _).le
  linarith

/-- Derivative of `tl.transmuralPressure` at any `a > 0`. -/
theorem hasDerivAt_transmuralPressure (tl : TubeLaw) {a : ℝ} (ha : 0 < a) :
    HasDerivAt tl.transmuralPressure (tl.transmuralPressureDeriv a) a := by
  have hm := Real.hasDerivAt_rpow_const (p := tl.m) (Or.inl ha.ne')
  have hn := Real.hasDerivAt_rpow_const (p := tl.n) (Or.inl ha.ne')
  convert hm.sub hn using 1
  · funext x; exact transmuralPressure_def tl x
  · exact transmuralPressureDeriv_def tl a

/-- The transmural pressure is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_transmuralPressure (tl : TubeLaw) :
    StrictMonoOn tl.transmuralPressure (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (hasDerivAt_transmuralPressure tl hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_transmuralPressure tl hx).deriv]
  exact transmuralPressureDeriv_pos tl hx

/-- The transmural pressure is injective on `(0, ∞)`. -/
theorem transmuralPressure_injOn (tl : TubeLaw) : Set.InjOn tl.transmuralPressure (Set.Ioi 0) :=
  (strictMonoOn_transmuralPressure tl).injOn

/-- Legendre-type identity `Φ̃(a) = a * ϕ(a) - Φ(a)` for `a > 0` and `n ≠ -1`. -/
theorem transmuralFluxPotential_eq_mul_sub (tl : TubeLaw) {a : ℝ} (ha : 0 < a) (hn : tl.n ≠ -1) :
    tl.transmuralFluxPotential a = a * tl.transmuralPressure a - tl.transmuralAntideriv a := by
  rw [transmuralFluxPotential_def, transmuralPressure_def, transmuralAntideriv_def]
  have hm1 : tl.m + 1 ≠ 0 := tl.m_add_one_ne_zero
  have hn1 : tl.n + 1 ≠ 0 := tl.n_add_one_ne_zero hn
  rw [Real.rpow_add_one ha.ne' tl.m, Real.rpow_add_one ha.ne' tl.n]
  field_simp; ring

/-- Derivative of `tl.transmuralAntideriv` equals `tl.transmuralPressure` for `a > 0`, `n ≠ -1`. -/
theorem hasDerivAt_transmuralAntideriv (tl : TubeLaw) {a : ℝ} (ha : 0 < a) (hn : tl.n ≠ -1) :
    HasDerivAt tl.transmuralAntideriv (tl.transmuralPressure a) a := by
  have hm1 : tl.m + 1 ≠ 0 := tl.m_add_one_ne_zero
  have hn1 : tl.n + 1 ≠ 0 := tl.n_add_one_ne_zero hn
  have hm := (Real.hasDerivAt_rpow_const (p := tl.m + 1) (Or.inl ha.ne')).div_const (tl.m + 1)
  have hnd := (Real.hasDerivAt_rpow_const (p := tl.n + 1) (Or.inl ha.ne')).div_const (tl.n + 1)
  convert hm.sub hnd using 1
  · funext x; exact transmuralAntideriv_def tl x
  · rw [transmuralPressure_def, show tl.m + 1 - 1 = tl.m by ring, show tl.n + 1 - 1 = tl.n by ring]
    field_simp

/-- Derivative of `tl.transmuralFluxPotential` equals `a * ϕ'(a)` for `a > 0`, `n ≠ -1`. -/
theorem hasDerivAt_transmuralFluxPotential (tl : TubeLaw) {a : ℝ} (ha : 0 < a) (hn : tl.n ≠ -1) :
    HasDerivAt tl.transmuralFluxPotential (a * tl.transmuralPressureDeriv a) a := by
  have hm1 : tl.m + 1 ≠ 0 := tl.m_add_one_ne_zero
  have hn1 : tl.n + 1 ≠ 0 := tl.n_add_one_ne_zero hn
  have hm :=
    (Real.hasDerivAt_rpow_const (p := tl.m + 1) (Or.inl ha.ne')).const_mul (tl.m / (tl.m + 1))
  have hnd :=
    (Real.hasDerivAt_rpow_const (p := tl.n + 1) (Or.inl ha.ne')).const_mul (tl.n / (tl.n + 1))
  convert hm.sub hnd using 1
  · funext x; exact transmuralFluxPotential_def tl x
  · rw [transmuralPressureDeriv_def, show tl.m + 1 - 1 = tl.m by ring,
      show tl.n + 1 - 1 = tl.n by ring, Real.rpow_sub_one ha.ne' tl.m,
      Real.rpow_sub_one ha.ne' tl.n]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp

/-- Legendre-type identity for the logarithmic repair at `n = -1`. -/
theorem transmuralFluxPotentialLog_eq_mul_sub {m a : ℝ} (hm : m ≠ -1) (ha : 0 < a) :
    transmuralFluxPotentialLog m a = a * (a ^ m - a⁻¹) - transmuralAntiderivLog m a := by
  rw [transmuralFluxPotentialLog_def, transmuralAntiderivLog_def]
  have hm1 : m + 1 ≠ 0 := by intro h; apply hm; linarith
  have ha0 : a ≠ 0 := ha.ne'
  rw [Real.rpow_add_one ha0 m]; field_simp; ring

/-- Derivative of `transmuralAntiderivLog` at any `a > 0` for `m ≠ -1`. -/
theorem hasDerivAt_transmuralAntiderivLog {m a : ℝ} (hm : m ≠ -1) (ha : 0 < a) :
    HasDerivAt (transmuralAntiderivLog m) (a ^ m - a⁻¹) a := by
  have hm1 : m + 1 ≠ 0 := by intro h; apply hm; linarith
  have hpow := (Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl ha.ne')).div_const (m + 1)
  convert hpow.sub (Real.hasDerivAt_log ha.ne') using 1
  · funext x; exact transmuralAntiderivLog_def m x
  · rw [show m + 1 - 1 = m by ring]; field_simp

/-- Derivative of `transmuralFluxPotentialLog` at any `a > 0` for `m ≠ -1`. -/
theorem hasDerivAt_transmuralFluxPotentialLog {m a : ℝ} (hm : m ≠ -1) (ha : 0 < a) :
    HasDerivAt (transmuralFluxPotentialLog m) (m * a ^ m + a⁻¹) a := by
  have hm1 : m + 1 ≠ 0 := by intro h; apply hm; linarith
  have hpow :=
    (Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl ha.ne')).const_mul (m / (m + 1))
  convert (hpow.add (Real.hasDerivAt_log ha.ne')).sub_const (1 : ℝ) using 1
  · funext x; exact transmuralFluxPotentialLog_def m x
  · rw [show m + 1 - 1 = m by ring]; field_simp

/-- Tube-law form of the logarithmic Legendre identity when `tl.n = -1`. -/
theorem transmuralFluxPotentialLog_eq_mul_sub_of_n_eq (tl : TubeLaw) (hn : tl.n = -1)
    {a : ℝ} (ha : 0 < a) :
    transmuralFluxPotentialLog tl.m a =
      a * tl.transmuralPressure a - transmuralAntiderivLog tl.m a := by
  rw [transmuralFluxPotentialLog_eq_mul_sub (by linarith [tl.m_pos]) ha,
    transmuralPressure_def, hn, Real.rpow_neg_one]

/-- Tube-law form of the derivative of `transmuralAntiderivLog` when `tl.n = -1`. -/
theorem hasDerivAt_transmuralAntiderivLog_of_n_eq (tl : TubeLaw) (hn : tl.n = -1)
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (transmuralAntiderivLog tl.m) (tl.transmuralPressure a) a := by
  simpa [transmuralPressure_def, hn, Real.rpow_neg_one] using
    hasDerivAt_transmuralAntiderivLog (by linarith [tl.m_pos]) ha

/-- Tube-law form of the derivative of `transmuralFluxPotentialLog` when `tl.n = -1`. -/
theorem hasDerivAt_transmuralFluxPotentialLog_of_n_eq (tl : TubeLaw) (hn : tl.n = -1)
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (transmuralFluxPotentialLog tl.m) (a * tl.transmuralPressureDeriv a) a := by
  have hm : tl.m ≠ -1 := by linarith [tl.m_pos]
  convert hasDerivAt_transmuralFluxPotentialLog hm ha using 1
  rw [transmuralPressureDeriv_def, hn]
  have ha0 : a ≠ 0 := ha.ne'
  rw [Real.rpow_sub_one ha0 tl.m, Real.rpow_sub_one ha0 (-1), Real.rpow_neg_one]
  field_simp; ring

/-- At `n = -1`, the power-law formula `TubeLaw.transmuralAntideriv` fails to differentiate to
`TubeLaw.transmuralPressure` at every `a > 0`. -/
theorem criticalExponentTubeLaw_not_hasDerivAt_transmuralAntideriv (ρ : ℝ) (hρ : 0 < ρ)
    {a : ℝ} (ha : 0 < a) :
    ¬ HasDerivAt (criticalExponentTubeLaw ρ hρ).transmuralAntideriv
        ((criticalExponentTubeLaw ρ hρ).transmuralPressure a) a := by
  intro h
  have hfun : (criticalExponentTubeLaw ρ hρ).transmuralAntideriv =
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) + 1) := by
    funext x; simp [transmuralAntideriv_def]
  have hactual : HasDerivAt (criticalExponentTubeLaw ρ hρ).transmuralAntideriv
      (a ^ (1 / 2 : ℝ)) a := by
    rw [hfun]
    convert (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ) + 1) (Or.inl ha.ne')).div_const
      ((1 / 2 : ℝ) + 1) using 1
    rw [show (1 / 2 : ℝ) + 1 - 1 = 1 / 2 by ring]; ring
  have heq := h.unique hactual
  rw [transmuralPressure_def, criticalExponentTubeLaw_m, criticalExponentTubeLaw_n,
    Real.rpow_neg_one] at heq
  exact inv_ne_zero ha.ne' (by linarith)

/-- At `n = -1`, the power-law formula `TubeLaw.transmuralFluxPotential` fails to differentiate to
`a * ϕ'(a)` at every `a > 0`. -/
theorem criticalExponentTubeLaw_not_hasDerivAt_transmuralFluxPotential (ρ : ℝ) (hρ : 0 < ρ)
    {a : ℝ} (ha : 0 < a) :
    ¬ HasDerivAt (criticalExponentTubeLaw ρ hρ).transmuralFluxPotential
        (a * (criticalExponentTubeLaw ρ hρ).transmuralPressureDeriv a) a := by
  intro h
  have hfun : (criticalExponentTubeLaw ρ hρ).transmuralFluxPotential =
      fun x : ℝ ↦ (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1) * x ^ ((1 / 2 : ℝ) + 1) := by
    funext x; simp [transmuralFluxPotential_def]
  have hactual : HasDerivAt (criticalExponentTubeLaw ρ hρ).transmuralFluxPotential
      ((1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) a := by
    rw [hfun]
    convert (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ) + 1) (Or.inl ha.ne')).const_mul
      ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) using 1
    rw [show (1 / 2 : ℝ) + 1 - 1 = 1 / 2 by ring]; ring
  have heq := h.unique hactual
  rw [transmuralPressureDeriv_def, criticalExponentTubeLaw_m, criticalExponentTubeLaw_n,
    Real.rpow_sub_one ha.ne' (1 / 2), Real.rpow_sub_one ha.ne' (-1), Real.rpow_neg_one] at heq
  have ha0 : a ≠ 0 := ha.ne'
  have hsimp : a * (1 / 2 * (a ^ (1 / 2 : ℝ) / a) - -1 * (a⁻¹ / a)) =
      1 / 2 * a ^ (1 / 2 : ℝ) + a⁻¹ := by field_simp; ring
  rw [hsimp] at heq
  exact inv_ne_zero ha0 (by linarith)

/-! ## Internal Pressure, Variables, Flux, and Source Term -/

/-- Averaged internal pressure `p = K * ϕ(A / A₀) + pExt`. -/
def internalPressure (tl : TubeLaw) (K A₀ pExt A : ℝ) : ℝ :=
  K * tl.transmuralPressure (A / A₀) + pExt

/-- Definitional expansion of `internalPressure`. -/
theorem internalPressure_def (tl : TubeLaw) (K A₀ pExt A : ℝ) :
    internalPressure tl K A₀ pExt A = K * tl.transmuralPressure (A / A₀) + pExt := by rfl

/-- Conservative flux `F(U) = ![Q, Q^2 / A + (K * A₀ / ρ) * Φ̃(A / A₀)]` for `U = ![A, Q]`. -/
def conservativeFlux (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 1, (U 1) ^ 2 / U 0 + K * A₀ / tl.ρ * tl.transmuralFluxPotential (U 0 / A₀)]

/-- Definitional expansion of `conservativeFlux`. -/
theorem conservativeFlux_def (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    conservativeFlux tl K A₀ U =
      ![U 1, (U 1) ^ 2 / U 0 + K * A₀ / tl.ρ * tl.transmuralFluxPotential (U 0 / A₀)] := by rfl

/-- Mass component of `conservativeFlux`. -/
@[simp, grind =] theorem conservativeFlux_zero (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    conservativeFlux tl K A₀ U 0 = U 1 := by rfl

/-- Momentum component of `conservativeFlux`. -/
@[simp, grind =] theorem conservativeFlux_one (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    conservativeFlux tl K A₀ U 1 =
      (U 1) ^ 2 / U 0 + K * A₀ / tl.ρ * tl.transmuralFluxPotential (U 0 / A₀) := by rfl

/-- Geometric and mechanical source term `S(U, x) = ![0, S^(2)]` of the balance-law system. -/
def sourceTerm (tl : TubeLaw) (K A₀ Kx A₀x pExtX : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -(A₀ / tl.ρ) * tl.transmuralAntideriv (U 0 / A₀) * Kx +
    (K / tl.ρ) * tl.transmuralFluxPotential (U 0 / A₀) * A₀x - (U 0 / tl.ρ) * pExtX]

/-- Definitional expansion of `sourceTerm`. -/
theorem sourceTerm_def (tl : TubeLaw) (K A₀ Kx A₀x pExtX : ℝ) (U : Fin 2 → ℝ) :
    sourceTerm tl K A₀ Kx A₀x pExtX U =
      ![0, -(A₀ / tl.ρ) * tl.transmuralAntideriv (U 0 / A₀) * Kx +
        (K / tl.ρ) * tl.transmuralFluxPotential (U 0 / A₀) * A₀x - (U 0 / tl.ρ) * pExtX] := by rfl

/-- Mass component of `sourceTerm` vanishes identically. -/
@[simp, grind =] theorem sourceTerm_zero (tl : TubeLaw) (K A₀ Kx A₀x pExtX : ℝ) (U : Fin 2 → ℝ) :
    sourceTerm tl K A₀ Kx A₀x pExtX U 0 = 0 := by rfl

/-- Momentum component of `sourceTerm`. -/
@[simp, grind =] theorem sourceTerm_one (tl : TubeLaw) (K A₀ Kx A₀x pExtX : ℝ) (U : Fin 2 → ℝ) :
    sourceTerm tl K A₀ Kx A₀x pExtX U 1 =
      -(A₀ / tl.ρ) * tl.transmuralAntideriv (U 0 / A₀) * Kx +
        (K / tl.ρ) * tl.transmuralFluxPotential (U 0 / A₀) * A₀x - (U 0 / tl.ρ) * pExtX := by rfl

/-- Spatially constant parameters yield a vanishing source term. -/
theorem sourceTerm_zero_of_const_params (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    sourceTerm tl K A₀ 0 0 0 U = 0 := by
  ext i; fin_cases i <;> simp

/-- Equilibrium variables `E(V) = ![A * u, u^2 / 2 + (K * ϕ(A / A₀) + pExt) / ρ]`. -/
def equilibriumVars (tl : TubeLaw) (K A₀ pExt : ℝ) (V : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![V 0 * V 1, (V 1) ^ 2 / 2 + (K * tl.transmuralPressure (V 0 / A₀) + pExt) / tl.ρ]

/-- Definitional expansion of `equilibriumVars`. -/
theorem equilibriumVars_def (tl : TubeLaw) (K A₀ pExt : ℝ) (V : Fin 2 → ℝ) :
    equilibriumVars tl K A₀ pExt V =
      ![V 0 * V 1, (V 1) ^ 2 / 2 + (K * tl.transmuralPressure (V 0 / A₀) + pExt) / tl.ρ] := by
  rfl

/-- Discharge component of `equilibriumVars`. -/
@[simp, grind =] theorem equilibriumVars_zero (tl : TubeLaw) (K A₀ pExt : ℝ) (V : Fin 2 → ℝ) :
    equilibriumVars tl K A₀ pExt V 0 = V 0 * V 1 := by rfl

/-- Total-energy component of `equilibriumVars`. -/
@[simp, grind =] theorem equilibriumVars_one (tl : TubeLaw) (K A₀ pExt : ℝ) (V : Fin 2 → ℝ) :
    equilibriumVars tl K A₀ pExt V 1 =
      (V 1) ^ 2 / 2 + (K * tl.transmuralPressure (V 0 / A₀) + pExt) / tl.ρ := by rfl

/-- Relation between the energy component of `equilibriumVars` and `internalPressure`. -/
theorem equilibriumVars_one_eq_internalPressure (tl : TubeLaw) (K A₀ pExt : ℝ) (V : Fin 2 → ℝ) :
    equilibriumVars tl K A₀ pExt V 1 =
      (V 1) ^ 2 / 2 + internalPressure tl K A₀ pExt (V 0) / tl.ρ := by rfl

/-- Transformation `Ψ(A, Q) = (A, Q / A)` from conservative to primitive variables. -/
def consToPrim (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![U 0, U 1 / U 0]

/-- Definitional expansion of `consToPrim`. -/
theorem consToPrim_def (U : Fin 2 → ℝ) : consToPrim U = ![U 0, U 1 / U 0] := by rfl

/-- Area component of `consToPrim`. -/
@[simp, grind =] theorem consToPrim_zero (U : Fin 2 → ℝ) : consToPrim U 0 = U 0 := by rfl

/-- Velocity component of `consToPrim`. -/
@[simp, grind =] theorem consToPrim_one (U : Fin 2 → ℝ) : consToPrim U 1 = U 1 / U 0 := by rfl

/-- Inverse transformation `Ψ⁻¹(A, u) = (A, A * u)` from primitive to conservative variables. -/
def primToCons (V : Fin 2 → ℝ) : Fin 2 → ℝ := ![V 0, V 0 * V 1]

/-- Definitional expansion of `primToCons`. -/
theorem primToCons_def (V : Fin 2 → ℝ) : primToCons V = ![V 0, V 0 * V 1] := by rfl

/-- Area component of `primToCons`. -/
@[simp, grind =] theorem primToCons_zero (V : Fin 2 → ℝ) : primToCons V 0 = V 0 := by rfl

/-- Discharge component of `primToCons`. -/
@[simp, grind =] theorem primToCons_one (V : Fin 2 → ℝ) : primToCons V 1 = V 0 * V 1 := by rfl

/-- Equilibrium variables evaluated on conservative variables `U` via `consToPrim`. -/
def equilibriumVarsOfCons (tl : TubeLaw) (K A₀ pExt : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  equilibriumVars tl K A₀ pExt (consToPrim U)

/-- Definitional expansion of `equilibriumVarsOfCons`. -/
theorem equilibriumVarsOfCons_def (tl : TubeLaw) (K A₀ pExt : ℝ) (U : Fin 2 → ℝ) :
    equilibriumVarsOfCons tl K A₀ pExt U = equilibriumVars tl K A₀ pExt (consToPrim U) := by rfl

/-- Discharge component of `equilibriumVarsOfCons`. -/
@[simp, grind =] theorem equilibriumVarsOfCons_zero (tl : TubeLaw) (K A₀ pExt : ℝ)
    (U : Fin 2 → ℝ) : equilibriumVarsOfCons tl K A₀ pExt U 0 = U 0 * (U 1 / U 0) := by rfl

/-- Total-energy component of `equilibriumVarsOfCons`. -/
@[simp, grind =] theorem equilibriumVarsOfCons_one (tl : TubeLaw) (K A₀ pExt : ℝ)
    (U : Fin 2 → ℝ) :
    equilibriumVarsOfCons tl K A₀ pExt U 1 =
      (U 1 / U 0) ^ 2 / 2 + (K * tl.transmuralPressure (U 0 / A₀) + pExt) / tl.ρ := by rfl

/-- For positive area, the first equilibrium variable equals the discharge `U 1`. -/
theorem equilibriumVarsOfCons_zero_of_pos (tl : TubeLaw) (K A₀ pExt : ℝ) {U : Fin 2 → ℝ}
    (hA : 0 < U 0) : equilibriumVarsOfCons tl K A₀ pExt U 0 = U 1 := by
  simp [mul_div_cancel₀ _ hA.ne']

/-- Physical state domain `D_U = {U ∈ ℝ² | 0 < U 0}` of conservative variables. -/
def admissibleConsSet : Set (Fin 2 → ℝ) := {U | 0 < U 0}

/-- Physical state domain `D_V = {V ∈ ℝ² | 0 < V 0}` of primitive variables. -/
def admissiblePrimSet : Set (Fin 2 → ℝ) := {V | 0 < V 0}

/-- Membership characterization for `admissibleConsSet`. -/
@[simp] theorem mem_admissibleConsSet (U : Fin 2 → ℝ) : U ∈ admissibleConsSet ↔ 0 < U 0 := by rfl

/-- Membership characterization for `admissiblePrimSet`. -/
@[simp] theorem mem_admissiblePrimSet (V : Fin 2 → ℝ) : V ∈ admissiblePrimSet ↔ 0 < V 0 := by rfl

/-- `primToCons` is left-inverse to `consToPrim` on states with positive area. -/
theorem primToCons_consToPrim {U : Fin 2 → ℝ} (hA : 0 < U 0) :
    primToCons (consToPrim U) = U := by
  ext i; fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ hA.ne']

/-- `consToPrim` is left-inverse to `primToCons` on states with positive area. -/
theorem consToPrim_primToCons {V : Fin 2 → ℝ} (hA : 0 < V 0) :
    consToPrim (primToCons V) = V := by
  ext i; fin_cases i
  · simp
  · simp [mul_div_cancel_left₀ _ hA.ne']

/-- `consToPrim` is a bijection between the admissible conservative and primitive domains. -/
theorem bijOn_consToPrim : Set.BijOn consToPrim admissibleConsSet admissiblePrimSet := by
  refine ⟨fun _ hU ↦ hU, ?_, fun V hV ↦ ⟨primToCons V, hV, consToPrim_primToCons hV⟩⟩
  intro U₁ hU₁ U₂ hU₂ h
  rw [← primToCons_consToPrim hU₁, h, primToCons_consToPrim hU₂]

/-- `primToCons` is a bijection between the admissible primitive and conservative domains. -/
theorem bijOn_primToCons : Set.BijOn primToCons admissiblePrimSet admissibleConsSet := by
  refine ⟨fun _ hV ↦ hV, ?_, fun U hU ↦ ⟨consToPrim U, hU, primToCons_consToPrim hU⟩⟩
  intro V₁ hV₁ V₂ hV₂ h
  rw [← consToPrim_primToCons hV₁, h, consToPrim_primToCons hV₂]

/-! ## Wave Speed, Shapiro Number, Flux Jacobian, and Strict Hyperbolicity -/

/-- Squared pulse-wave speed `c² = (K / ρ) * (A / A₀) * ϕ'(A / A₀)`. -/
def waveSpeedSq (tl : TubeLaw) (K A₀ A : ℝ) : ℝ :=
  K / tl.ρ * (A / A₀) * tl.transmuralPressureDeriv (A / A₀)

/-- Definitional expansion of `waveSpeedSq`. -/
theorem waveSpeedSq_def (tl : TubeLaw) (K A₀ A : ℝ) :
    waveSpeedSq tl K A₀ A = K / tl.ρ * (A / A₀) * tl.transmuralPressureDeriv (A / A₀) := by rfl

/-- Pulse-wave speed `c = √(c²)`. -/
def waveSpeed (tl : TubeLaw) (K A₀ A : ℝ) : ℝ := Real.sqrt (waveSpeedSq tl K A₀ A)

/-- Definitional expansion of `waveSpeed`. -/
theorem waveSpeed_def (tl : TubeLaw) (K A₀ A : ℝ) :
    waveSpeed tl K A₀ A = Real.sqrt (waveSpeedSq tl K A₀ A) := by rfl

/-- Squared wave speed is strictly positive for positive `K, A₀, A`. -/
theorem waveSpeedSq_pos (tl : TubeLaw) {K A₀ A : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < waveSpeedSq tl K A₀ A := by
  rw [waveSpeedSq_def]
  exact mul_pos (mul_pos (div_pos hK tl.ρ_pos) (div_pos hA hA₀))
    (transmuralPressureDeriv_pos tl (div_pos hA hA₀))

/-- Pulse-wave speed is strictly positive for positive `K, A₀, A`. -/
theorem waveSpeed_pos (tl : TubeLaw) {K A₀ A : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < waveSpeed tl K A₀ A :=
  Real.sqrt_pos.mpr (waveSpeedSq_pos tl hK hA₀ hA)

/-- Square of the pulse-wave speed recovers `waveSpeedSq`. -/
theorem waveSpeed_sq (tl : TubeLaw) {K A₀ A : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    (waveSpeed tl K A₀ A) ^ 2 = waveSpeedSq tl K A₀ A :=
  Real.sq_sqrt (waveSpeedSq_pos tl hK hA₀ hA).le

/-- Shapiro number `S_h = |u| / c`. -/
def shapiroNumber (tl : TubeLaw) (K A₀ A u : ℝ) : ℝ := |u| / waveSpeed tl K A₀ A

/-- Definitional expansion of `shapiroNumber`. -/
theorem shapiroNumber_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    shapiroNumber tl K A₀ A u = |u| / waveSpeed tl K A₀ A := by rfl

/-- Subcritical flow regime `S_h < 1`. -/
def IsSubcritical (tl : TubeLaw) (K A₀ A u : ℝ) : Prop := shapiroNumber tl K A₀ A u < 1

/-- Critical flow regime `S_h = 1`. -/
def IsCritical (tl : TubeLaw) (K A₀ A u : ℝ) : Prop := shapiroNumber tl K A₀ A u = 1

/-- Supercritical flow regime `S_h > 1`. -/
def IsSupercritical (tl : TubeLaw) (K A₀ A u : ℝ) : Prop := 1 < shapiroNumber tl K A₀ A u

/-- Characterization of `IsSubcritical`. -/
@[simp] theorem isSubcritical_iff (tl : TubeLaw) (K A₀ A u : ℝ) :
    IsSubcritical tl K A₀ A u ↔ shapiroNumber tl K A₀ A u < 1 := by rfl

/-- Characterization of `IsCritical`. -/
@[simp] theorem isCritical_iff (tl : TubeLaw) (K A₀ A u : ℝ) :
    IsCritical tl K A₀ A u ↔ shapiroNumber tl K A₀ A u = 1 := by rfl

/-- Characterization of `IsSupercritical`. -/
@[simp] theorem isSupercritical_iff (tl : TubeLaw) (K A₀ A u : ℝ) :
    IsSupercritical tl K A₀ A u ↔ 1 < shapiroNumber tl K A₀ A u := by rfl

/-- Flux Jacobian matrix `J_U = ∂F / ∂U`. -/
def fluxJacobian (tl : TubeLaw) (K A₀ A u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-u ^ 2 + waveSpeedSq tl K A₀ A, 2 * u]]

/-- Definitional expansion of `fluxJacobian`. -/
theorem fluxJacobian_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxJacobian tl K A₀ A u =
      Matrix.of ![![0, 1], ![-u ^ 2 + waveSpeedSq tl K A₀ A, 2 * u]] := by rfl

/-- `(0, 0)` entry of `fluxJacobian`. -/
@[simp, grind =] theorem fluxJacobian_00 (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxJacobian tl K A₀ A u 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `fluxJacobian`. -/
@[simp, grind =] theorem fluxJacobian_01 (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxJacobian tl K A₀ A u 0 1 = 1 := by rfl

/-- `(1, 0)` entry of `fluxJacobian`. -/
@[simp, grind =] theorem fluxJacobian_10 (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxJacobian tl K A₀ A u 1 0 = -u ^ 2 + waveSpeedSq tl K A₀ A := by rfl

/-- `(1, 1)` entry of `fluxJacobian`. -/
@[simp, grind =] theorem fluxJacobian_11 (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxJacobian tl K A₀ A u 1 1 = 2 * u := by rfl

/-- Partial derivative of the momentum flux with respect to area matches `fluxJacobian 1 0`. -/
theorem hasDerivAt_conservativeFlux_one_area (tl : TubeLaw) {K A₀ A Q : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) (hn : tl.n ≠ -1) :
    HasDerivAt (fun a ↦ conservativeFlux tl K A₀ ![a, Q] 1)
      (fluxJacobian tl K A₀ A (Q / A) 1 0) A := by
  have hkin : HasDerivAt (fun a ↦ Q ^ 2 / a) (-(Q / A) ^ 2) A := by
    convert (hasDerivAt_inv hA.ne').const_mul (Q ^ 2) using 1
    · funext a; simp [div_eq_mul_inv]
    · field_simp
  have hpot := (hasDerivAt_transmuralFluxPotential tl (div_pos hA hA₀) hn).comp A
    ((hasDerivAt_id A).div_const A₀)
  convert hkin.add (hpot.const_mul (K * A₀ / tl.ρ)) using 1
  · funext a; simp
  · rw [fluxJacobian_10, waveSpeedSq_def]
    have hA₀0 : A₀ ≠ 0 := hA₀.ne'
    have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
    field_simp

/-- Partial derivative of the momentum flux with respect to discharge matches
`fluxJacobian 1 1`. -/
theorem hasDerivAt_conservativeFlux_one_flow (tl : TubeLaw) {K A₀ A Q : ℝ} (hA : 0 < A) :
    HasDerivAt (fun q ↦ conservativeFlux tl K A₀ ![A, q] 1)
      (fluxJacobian tl K A₀ A (Q / A) 1 1) Q := by
  have hkin : HasDerivAt (fun q ↦ q ^ 2 / A) (2 * (Q / A)) Q := by
    convert ((hasDerivAt_pow 2 Q).div_const A) using 1
    have hA0 : A ≠ 0 := hA.ne'
    field_simp; ring
  convert hkin.add_const (K * A₀ / tl.ρ * tl.transmuralFluxPotential (A / A₀)) using 1
  · funext q; simp
  · simp

/-- Faster characteristic speed `λ₁ = u + c`. -/
def eigenvaluePlus (tl : TubeLaw) (K A₀ A u : ℝ) : ℝ := u + waveSpeed tl K A₀ A

/-- Slower characteristic speed `λ₂ = u - c`. -/
def eigenvalueMinus (tl : TubeLaw) (K A₀ A u : ℝ) : ℝ := u - waveSpeed tl K A₀ A

/-- Definitional expansion of `eigenvaluePlus`. -/
theorem eigenvaluePlus_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    eigenvaluePlus tl K A₀ A u = u + waveSpeed tl K A₀ A := by rfl

/-- Definitional expansion of `eigenvalueMinus`. -/
theorem eigenvalueMinus_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    eigenvalueMinus tl K A₀ A u = u - waveSpeed tl K A₀ A := by rfl

/-- Strict hyperbolicity: the two real characteristic speeds are distinct (`u - c < u + c`). -/
theorem eigenvalueMinus_lt_eigenvaluePlus (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    eigenvalueMinus tl K A₀ A u < eigenvaluePlus tl K A₀ A u := by
  rw [eigenvalueMinus_def, eigenvaluePlus_def]; linarith [waveSpeed_pos tl hK hA₀ hA]

/-- Right eigenvector identity for the eigenvalue `u + c`. -/
theorem fluxJacobian_mulVec_eigenvectorPlus (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    fluxJacobian tl K A₀ A u *ᵥ ![1, eigenvaluePlus tl K A₀ A u] =
      eigenvaluePlus tl K A₀ A u • ![1, eigenvaluePlus tl K A₀ A u] := by
  have hc2 := waveSpeed_sq tl hK hA₀ hA
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      fluxJacobian_10, fluxJacobian_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, eigenvaluePlus_def]
    rw [← hc2]; ring

/-- Right eigenvector identity for the eigenvalue `u - c`. -/
theorem fluxJacobian_mulVec_eigenvectorMinus (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    fluxJacobian tl K A₀ A u *ᵥ ![1, eigenvalueMinus tl K A₀ A u] =
      eigenvalueMinus tl K A₀ A u • ![1, eigenvalueMinus tl K A₀ A u] := by
  have hc2 := waveSpeed_sq tl hK hA₀ hA
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      fluxJacobian_10, fluxJacobian_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, eigenvalueMinus_def]
    rw [← hc2]; ring

/-- Right eigenvector matrix `R = [[1, 1], [u + c, u - c]]` of `fluxJacobian`. -/
def fluxEigenvectorMatrix (tl : TubeLaw) (K A₀ A u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![eigenvaluePlus tl K A₀ A u, eigenvalueMinus tl K A₀ A u]]

/-- Inverse eigenvector matrix `R⁻¹` of `fluxJacobian`. -/
def fluxEigenvectorMatrixInv (tl : TubeLaw) (K A₀ A u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![(waveSpeed tl K A₀ A - u) / (2 * waveSpeed tl K A₀ A), 1 / (2 * waveSpeed tl K A₀ A)],
      ![(waveSpeed tl K A₀ A + u) / (2 * waveSpeed tl K A₀ A), -(1 / (2 * waveSpeed tl K A₀ A))]]

/-- Definitional expansion of `fluxEigenvectorMatrix`. -/
theorem fluxEigenvectorMatrix_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxEigenvectorMatrix tl K A₀ A u =
      Matrix.of ![![1, 1], ![eigenvaluePlus tl K A₀ A u, eigenvalueMinus tl K A₀ A u]] := by rfl

/-- Definitional expansion of `fluxEigenvectorMatrixInv`. -/
theorem fluxEigenvectorMatrixInv_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    fluxEigenvectorMatrixInv tl K A₀ A u =
      Matrix.of
        ![![(waveSpeed tl K A₀ A - u) / (2 * waveSpeed tl K A₀ A), 1 / (2 * waveSpeed tl K A₀ A)],
          ![(waveSpeed tl K A₀ A + u) / (2 * waveSpeed tl K A₀ A),
            -(1 / (2 * waveSpeed tl K A₀ A))]] := by rfl

/-- Right-inverse identity `R * R⁻¹ = 1` for the flux Jacobian eigenvector matrix. -/
theorem fluxEigenvectorMatrix_mul_inv (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    fluxEigenvectorMatrix tl K A₀ A u * fluxEigenvectorMatrixInv tl K A₀ A u = 1 := by
  have hc : waveSpeed tl K A₀ A ≠ 0 := (waveSpeed_pos tl hK hA₀ hA).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, fluxEigenvectorMatrix_def,
      fluxEigenvectorMatrixInv_def, eigenvaluePlus_def, eigenvalueMinus_def] <;>
    field_simp <;> ring

/-- Left-inverse identity `R⁻¹ * R = 1` for the flux Jacobian eigenvector matrix. -/
theorem fluxEigenvectorMatrix_inv_mul (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    fluxEigenvectorMatrixInv tl K A₀ A u * fluxEigenvectorMatrix tl K A₀ A u = 1 := by
  have hc : waveSpeed tl K A₀ A ≠ 0 := (waveSpeed_pos tl hK hA₀ hA).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, fluxEigenvectorMatrix_def,
      fluxEigenvectorMatrixInv_def, eigenvaluePlus_def, eigenvalueMinus_def] <;>
    field_simp <;> ring

/-- Explicit diagonalization `J_U = R * diag(u + c, u - c) * R⁻¹` of the flux Jacobian. -/
theorem fluxJacobian_eq_conj_diag (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    fluxJacobian tl K A₀ A u =
      fluxEigenvectorMatrix tl K A₀ A u *
        Matrix.diagonal ![eigenvaluePlus tl K A₀ A u, eigenvalueMinus tl K A₀ A u] *
        fluxEigenvectorMatrixInv tl K A₀ A u := by
  have hc : waveSpeed tl K A₀ A ≠ 0 := (waveSpeed_pos tl hK hA₀ hA).ne'
  have hc2 : (waveSpeed tl K A₀ A) ^ 2 = waveSpeedSq tl K A₀ A := waveSpeed_sq tl hK hA₀ hA
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      fluxEigenvectorMatrix_def, fluxEigenvectorMatrixInv_def,
      eigenvaluePlus_def, eigenvalueMinus_def] <;>
    field_simp <;> (try rw [← hc2]) <;> ring

/-- In the classical arterial case (`m = 1 / 2`, `n = 0`, `K = (κ / √π) * √A₀`), the pulse-wave
speed simplifies to `√(β / 2) * A ^ (1 / 4)` where `β = κ / (ρ * √π)`. -/
theorem artery_waveSpeed_eq {ρ κ A₀ A : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hA₀ : 0 < A₀)
    (hA : 0 < A) :
    waveSpeed (arteryTubeLaw ρ hρ) (κ / Real.sqrt Real.pi * Real.sqrt A₀) A₀ A =
      Real.sqrt (κ / (ρ * Real.sqrt Real.pi) / 2) * A ^ (1 / 4 : ℝ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hβ2 : 0 ≤ κ / (ρ * Real.sqrt Real.pi) / 2 := by positivity
  have hsq : waveSpeedSq (arteryTubeLaw ρ hρ) (κ / Real.sqrt Real.pi * Real.sqrt A₀) A₀ A =
      κ / (ρ * Real.sqrt Real.pi) / 2 * Real.sqrt A := by
    rw [waveSpeedSq_def, transmuralPressureDeriv_def, arteryTubeLaw_ρ, arteryTubeLaw_m,
      arteryTubeLaw_n]
    have hdiv_pos : 0 < A / A₀ := div_pos hA hA₀
    have hrpow : (A / A₀) * (A / A₀) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt A / Real.sqrt A₀ := by
      rw [Real.rpow_sub_one hdiv_pos.ne' (1 / 2), mul_div_cancel₀ _ hdiv_pos.ne',
        ← Real.sqrt_eq_rpow, Real.sqrt_div hA.le]
    have hA₀_sq : Real.sqrt A₀ ≠ 0 := (Real.sqrt_pos.mpr hA₀).ne'
    calc κ / Real.sqrt Real.pi * Real.sqrt A₀ / ρ * (A / A₀) *
          (1 / 2 * (A / A₀) ^ ((1 / 2 : ℝ) - 1) - 0 * (A / A₀) ^ ((0 : ℝ) - 1))
        = κ / Real.sqrt Real.pi * Real.sqrt A₀ / ρ * (1 / 2) *
          ((A / A₀) * (A / A₀) ^ ((1 / 2 : ℝ) - 1)) := by ring
      _ = κ / Real.sqrt Real.pi * Real.sqrt A₀ / ρ * (1 / 2) *
          (Real.sqrt A / Real.sqrt A₀) := by rw [hrpow]
      _ = κ / (ρ * Real.sqrt Real.pi) / 2 * Real.sqrt A := by field_simp
  rw [waveSpeed_def, hsq, Real.sqrt_mul hβ2]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]
  norm_num

/-! ## Smooth PDE Equivalences and Steady-State Characterization -/

/-- Spatial derivative of the internal pressure `p = K * ϕ(A / A₀) + pExt`. -/
theorem hasDerivAt_internalPressure (tl : TubeLaw) {A K A₀ pExt : ℝ → ℝ}
    {x A' K' A₀' pExt' : ℝ} (hA : HasDerivAt A A' x) (hK : HasDerivAt K K' x)
    (hA₀ : HasDerivAt A₀ A₀' x) (hpExt : HasDerivAt pExt pExt' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < A₀ x) :
    HasDerivAt (fun y ↦ internalPressure tl (K y) (A₀ y) (pExt y) (A y))
      (K' * tl.transmuralPressure (A x / A₀ x) +
        K x * (tl.transmuralPressureDeriv (A x / A₀ x) *
          ((A' * A₀ x - A x * A₀') / (A₀ x) ^ 2)) + pExt') x := by
  have hϕ := (hasDerivAt_transmuralPressure tl (div_pos hA_pos hA₀_pos)).comp x
    (hA.div hA₀ hA₀_pos.ne')
  convert (hK.mul hϕ).add hpExt using 1
  · funext y; simp [internalPressure_def]
  · rfl

/-- Exact spatial balance identity linking the conservative pressure flux, the nonconservative
pressure gradient `(A / ρ) * p_x`, and the balance-law source term `S^(2)`. -/
theorem hasDerivAt_pressureFlux_sub_source (tl : TubeLaw) {A K A₀ pExt : ℝ → ℝ}
    {x A' K' A₀' pExt' p' Q : ℝ} (hA : HasDerivAt A A' x) (hK : HasDerivAt K K' x)
    (hA₀ : HasDerivAt A₀ A₀' x) (hpExt : HasDerivAt pExt pExt' x)
    (hp : HasDerivAt (fun y ↦ internalPressure tl (K y) (A₀ y) (pExt y) (A y)) p' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < A₀ x) (hn : tl.n ≠ -1) :
    HasDerivAt (fun y ↦ K y * A₀ y / tl.ρ * tl.transmuralFluxPotential (A y / A₀ y))
      (A x / tl.ρ * p' + sourceTerm tl (K x) (A₀ x) K' A₀' pExt' ![A x, Q] 1) x := by
  have hp_eq := hp.unique (hasDerivAt_internalPressure tl hA hK hA₀ hpExt hA_pos hA₀_pos)
  have hΦt := (hasDerivAt_transmuralFluxPotential tl (div_pos hA_pos hA₀_pos) hn).comp x
    (hA.div hA₀ hA₀_pos.ne')
  convert ((hK.mul hA₀).div_const tl.ρ).mul hΦt using 1
  · funext y; simp
  · rw [hp_eq, sourceTerm_one]
    simp only [Matrix.cons_val_zero, Function.comp_apply, Pi.mul_apply]
    rw [show (A / A₀) x = A x / A₀ x from rfl]
    have hleg := transmuralFluxPotential_eq_mul_sub tl (div_pos hA_pos hA₀_pos) hn
    have hA₀0 : A₀ x ≠ 0 := hA₀_pos.ne'
    have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
    have hphi_sub : A₀ x * tl.transmuralFluxPotential (A x / A₀ x) =
        A x * tl.transmuralPressure (A x / A₀ x) - A₀ x * tl.transmuralAntideriv (A x / A₀ x) := by
      rw [hleg]; field_simp
    field_simp
    linear_combination -K' * A₀ x ^ 2 * hphi_sub

/-- Derivative of the kinetic momentum flux `Q² / A`. -/
theorem hasDerivAt_kineticFlux {A Q : ℝ → ℝ} {x A' Q' : ℝ}
    (hA : HasDerivAt A A' x) (hQ : HasDerivAt Q Q' x) (hA_pos : 0 < A x) :
    HasDerivAt (fun y ↦ (Q y) ^ 2 / A y)
      ((2 * Q x * Q' * A x - (Q x) ^ 2 * A') / (A x) ^ 2) x := by
  have hQ2 : HasDerivAt (fun y ↦ (Q y) ^ 2) (2 * Q x * Q') x := by
    convert hQ.pow 2 using 1; ring
  exact hQ2.div hA hA_pos.ne'

/-- Derivative of the velocity `u = Q / A`. -/
theorem hasDerivAt_velocity {A Q : ℝ → ℝ} {x A' Q' : ℝ}
    (hA : HasDerivAt A A' x) (hQ : HasDerivAt Q Q' x) (hA_pos : 0 < A x) :
    HasDerivAt (fun y ↦ Q y / A y) ((Q' * A x - Q x * A') / (A x) ^ 2) x :=
  hQ.div hA hA_pos.ne'

/-- Spatial derivative of the total-energy equilibrium variable `E = (Q / A)² / 2 + p / ρ`. -/
theorem hasDerivAt_equilibriumEnergy (tl : TubeLaw) {A Q K A₀ pExt : ℝ → ℝ} {x A' Q' p' : ℝ}
    (hA : HasDerivAt A A' x) (hQ : HasDerivAt Q Q' x)
    (hp : HasDerivAt (fun y ↦ internalPressure tl (K y) (A₀ y) (pExt y) (A y)) p' x)
    (hA_pos : 0 < A x) :
    HasDerivAt (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y, Q y] 1)
      ((Q x / A x) * ((Q' * A x - Q x * A') / (A x) ^ 2) + p' / tl.ρ) x := by
  have hu2 : HasDerivAt (fun y ↦ (Q y / A y) ^ 2 / 2)
      ((Q x / A x) * ((Q' * A x - Q x * A') / (A x) ^ 2)) x := by
    convert ((hasDerivAt_velocity hA hQ hA_pos).pow 2).div_const 2 using 1; ring
  convert hu2.add (hp.div_const tl.ρ) using 1
  funext y; simp [internalPressure_def]

/-- Master spatial derivative identity connecting the conservative momentum flux, total-energy
derivative, discharge derivative, and balance-law source term:
`(F(U) 1)' = (Q / A) * Q' + A * E' + S^(2)`. -/
theorem hasDerivAt_conservativeFlux_one_spatial (tl : TubeLaw) {A Q K A₀ pExt : ℝ → ℝ}
    {x A' Q' K' A₀' pExt' E' : ℝ} (hA : HasDerivAt A A' x) (hQ : HasDerivAt Q Q' x)
    (hK : HasDerivAt K K' x) (hA₀ : HasDerivAt A₀ A₀' x) (hpExt : HasDerivAt pExt pExt' x)
    (hE : HasDerivAt (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y, Q y] 1) E' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < A₀ x) (hn : tl.n ≠ -1) :
    HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y, Q y] 1)
      ((Q x / A x) * Q' + A x * E' +
        sourceTerm tl (K x) (A₀ x) K' A₀' pExt' ![A x, Q x] 1) x := by
  have hp := hasDerivAt_internalPressure tl hA hK hA₀ hpExt hA_pos hA₀_pos
  have hE_eq := hE.unique (hasDerivAt_equilibriumEnergy tl hA hQ hp hA_pos)
  have hkin := hasDerivAt_kineticFlux hA hQ hA_pos
  have hpress := hasDerivAt_pressureFlux_sub_source tl (Q := Q x) hA hK hA₀ hpExt hp hA_pos
    hA₀_pos hn
  convert hkin.add hpress using 1
  · funext y; simp
  · rw [hE_eq]
    have hA0 : A x ≠ 0 := hA_pos.ne'
    have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
    field_simp; ring

/-- Pointwise steady-state equivalence: when `Q'(x) = 0`, the conservative momentum balance
`(F(U) 1)' = S^(2)` holds iff the total-energy derivative `E'(x)` vanishes. -/
theorem momentum_balance_iff_primitive_energy_deriv (tl : TubeLaw) {A Q K A₀ pExt : ℝ → ℝ}
    {x A' K' A₀' pExt' F' E' : ℝ} (hA : HasDerivAt A A' x) (hQ : HasDerivAt Q 0 x)
    (hK : HasDerivAt K K' x) (hA₀ : HasDerivAt A₀ A₀' x) (hpExt : HasDerivAt pExt pExt' x)
    (hF : HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y, Q y] 1) F' x)
    (hE : HasDerivAt (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y, Q y] 1) E' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < A₀ x) (hn : tl.n ≠ -1) :
    F' = sourceTerm tl (K x) (A₀ x) K' A₀' pExt' ![A x, Q x] 1 ↔ E' = 0 := by
  have hF_eq : F' = A x * E' + sourceTerm tl (K x) (A₀ x) K' A₀' pExt' ![A x, Q x] 1 := by
    simpa using hF.unique
      (hasDerivAt_conservativeFlux_one_spatial tl hA hQ hK hA₀ hpExt hE hA_pos hA₀_pos hn)
  rw [hF_eq]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_left hA_pos.ne', fun h ↦ by simp [h]⟩

private theorem eq_of_hasDerivAt_zero_on_convex {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have hle : ∀ {u v : ℝ}, u ∈ s → v ∈ s → u < v → f u = f v := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ s := hs.ordConnected.out hu hv
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) huv
      (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hf z (hsub (Set.Ioo_subset_Icc_self hz)))
    have h0 : f v - f u = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr huv.ne')
    linarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hle hx hy hxy
  · rfl
  · exact (hle hy hx hyx).symm

private theorem steadyState_const_on_convex (tl : TubeLaw) {s : Set ℝ} (hs : Convex ℝ s)
    {A Q K A₀ pExt A' K' A₀' pExt' : ℝ → ℝ}
    (hA : ∀ x ∈ s, HasDerivAt A (A' x) x) (hK : ∀ x ∈ s, HasDerivAt K (K' x) x)
    (hA₀ : ∀ x ∈ s, HasDerivAt A₀ (A₀' x) x) (hpExt : ∀ x ∈ s, HasDerivAt pExt (pExt' x) x)
    (hA_pos : ∀ x ∈ s, 0 < A x) (hA₀_pos : ∀ x ∈ s, 0 < A₀ x) (hn : tl.n ≠ -1)
    (hss : ∀ x ∈ s, HasDerivAt Q 0 x ∧
      HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y, Q y] 1)
        (sourceTerm tl (K x) (A₀ x) (K' x) (A₀' x) (pExt' x) ![A x, Q x] 1) x) :
    ∃ cQ cE : ℝ, ∀ x ∈ s,
      Q x = cQ ∧ equilibriumVarsOfCons tl (K x) (A₀ x) (pExt x) ![A x, Q x] 1 = cE := by
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hQ0 : ∀ x ∈ s, HasDerivAt Q 0 x := fun x hx ↦ (hss x hx).1
    have hE0 : ∀ x ∈ s,
        HasDerivAt (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y, Q y] 1)
          0 x := by
      intro x hx
      have hp := hasDerivAt_internalPressure tl (hA x hx) (hK x hx) (hA₀ x hx) (hpExt x hx)
        (hA_pos x hx) (hA₀_pos x hx)
      have hE := hasDerivAt_equilibriumEnergy tl (hA x hx) (hQ0 x hx) hp (hA_pos x hx)
      have hzero := (momentum_balance_iff_primitive_energy_deriv tl (hA x hx) (hQ0 x hx) (hK x hx)
        (hA₀ x hx) (hpExt x hx) (hss x hx).2 hE (hA_pos x hx) (hA₀_pos x hx) hn).mp rfl
      rwa [hzero] at hE
    exact ⟨Q x₀, equilibriumVarsOfCons tl (K x₀) (A₀ x₀) (pExt x₀) ![A x₀, Q x₀] 1,
      fun x hx ↦ ⟨eq_of_hasDerivAt_zero_on_convex hs hQ0 hx hx₀,
        eq_of_hasDerivAt_zero_on_convex hs hE0 hx hx₀⟩⟩
  · exact ⟨0, 0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-- On an open interval `(a, b)`, a smooth state `(A, Q)` satisfies the conservative steady-state
balance laws iff the discharge `Q` and total energy `E` are constant on `(a, b)`
(moving-blood steady states). -/
theorem steadyState_iff_const_on_Ioo (tl : TubeLaw) {a b : ℝ}
    {A Q K A₀ pExt A' K' A₀' pExt' : ℝ → ℝ}
    (hA : ∀ x ∈ Set.Ioo a b, HasDerivAt A (A' x) x) (hK : ∀ x ∈ Set.Ioo a b, HasDerivAt K (K' x) x)
    (hA₀ : ∀ x ∈ Set.Ioo a b, HasDerivAt A₀ (A₀' x) x)
    (hpExt : ∀ x ∈ Set.Ioo a b, HasDerivAt pExt (pExt' x) x)
    (hA_pos : ∀ x ∈ Set.Ioo a b, 0 < A x) (hA₀_pos : ∀ x ∈ Set.Ioo a b, 0 < A₀ x)
    (hn : tl.n ≠ -1) :
    (∀ x ∈ Set.Ioo a b, HasDerivAt Q 0 x ∧
      HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y, Q y] 1)
        (sourceTerm tl (K x) (A₀ x) (K' x) (A₀' x) (pExt' x) ![A x, Q x] 1) x) ↔
    (∃ cQ cE : ℝ, ∀ x ∈ Set.Ioo a b,
      Q x = cQ ∧ equilibriumVarsOfCons tl (K x) (A₀ x) (pExt x) ![A x, Q x] 1 = cE) := by
  refine ⟨steadyState_const_on_convex tl (convex_Ioo a b) hA hK hA₀ hpExt hA_pos hA₀_pos hn, ?_⟩
  rintro ⟨cQ, cE, hconst⟩ x hx
  have hQ0 : HasDerivAt Q 0 x := (hasDerivAt_const x cQ).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy ↦ (hconst y hy).1))
  have hE0 : HasDerivAt
      (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y, Q y] 1) 0 x :=
    (hasDerivAt_const x cE).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy ↦ (hconst y hy).2))
  refine ⟨hQ0, ?_⟩
  simpa using hasDerivAt_conservativeFlux_one_spatial tl (hA x hx) hQ0 (hK x hx)
    (hA₀ x hx) (hpExt x hx) hE0 (hA_pos x hx) (hA₀_pos x hx) hn

/-- On a closed interval `[a, b]`, any smooth conservative steady-state solution has constant
discharge `Q` and constant total energy `E`. -/
theorem steadyState_const_on_Icc (tl : TubeLaw) {a b : ℝ}
    {A Q K A₀ pExt A' K' A₀' pExt' : ℝ → ℝ}
    (hA : ∀ x ∈ Set.Icc a b, HasDerivAt A (A' x) x) (hK : ∀ x ∈ Set.Icc a b, HasDerivAt K (K' x) x)
    (hA₀ : ∀ x ∈ Set.Icc a b, HasDerivAt A₀ (A₀' x) x)
    (hpExt : ∀ x ∈ Set.Icc a b, HasDerivAt pExt (pExt' x) x)
    (hA_pos : ∀ x ∈ Set.Icc a b, 0 < A x) (hA₀_pos : ∀ x ∈ Set.Icc a b, 0 < A₀ x) (hn : tl.n ≠ -1)
    (hss : ∀ x ∈ Set.Icc a b, HasDerivAt Q 0 x ∧
      HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y, Q y] 1)
        (sourceTerm tl (K x) (A₀ x) (K' x) (A₀' x) (pExt' x) ![A x, Q x] 1) x) :
    ∃ cQ cE : ℝ, ∀ x ∈ Set.Icc a b,
      Q x = cQ ∧ equilibriumVarsOfCons tl (K x) (A₀ x) (pExt x) ![A x, Q x] 1 = cE :=
  steadyState_const_on_convex tl (convex_Icc a b) hA hK hA₀ hpExt hA_pos hA₀_pos hn hss

/-- Blood-at-rest steady-state characterization: when velocity vanishes (`Q ≡ 0`) on `(a, b)`,
the conservative steady-state equations hold iff `(K * ϕ(A / A₀) + pExt) / ρ` is constant. -/
theorem bloodAtRest_iff_const_pressure_on_Ioo (tl : TubeLaw) {a b : ℝ}
    {A Q K A₀ pExt A' K' A₀' pExt' : ℝ → ℝ} (hQ0 : ∀ x ∈ Set.Ioo a b, Q x = 0)
    (hA : ∀ x ∈ Set.Ioo a b, HasDerivAt A (A' x) x) (hK : ∀ x ∈ Set.Ioo a b, HasDerivAt K (K' x) x)
    (hA₀ : ∀ x ∈ Set.Ioo a b, HasDerivAt A₀ (A₀' x) x)
    (hpExt : ∀ x ∈ Set.Ioo a b, HasDerivAt pExt (pExt' x) x)
    (hA_pos : ∀ x ∈ Set.Ioo a b, 0 < A x) (hA₀_pos : ∀ x ∈ Set.Ioo a b, 0 < A₀ x)
    (hn : tl.n ≠ -1) :
    (∀ x ∈ Set.Ioo a b, HasDerivAt Q 0 x ∧
      HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y, Q y] 1)
        (sourceTerm tl (K x) (A₀ x) (K' x) (A₀' x) (pExt' x) ![A x, Q x] 1) x) ↔
    (∃ cE : ℝ, ∀ x ∈ Set.Ioo a b,
      internalPressure tl (K x) (A₀ x) (pExt x) (A x) / tl.ρ = cE) := by
  rw [steadyState_iff_const_on_Ioo tl hA hK hA₀ hpExt hA_pos hA₀_pos hn]
  constructor
  · rintro ⟨_, cE, h⟩
    exact ⟨cE, fun x hx ↦ by
      simpa [equilibriumVarsOfCons_one, internalPressure_def, hQ0 x hx] using (h x hx).2⟩
  · rintro ⟨cE, h⟩
    exact ⟨0, cE, fun x hx ↦ ⟨hQ0 x hx, by
      simpa [equilibriumVarsOfCons_one, internalPressure_def, hQ0 x hx] using h x hx⟩⟩

/-- Smooth equivalence between the nonconservative momentum PDE and the hyperbolic balance-law
momentum PDE at `(x, t)`. -/
theorem pde_nonconservative_iff_balanceLaw (tl : TubeLaw) {A Q : ℝ → ℝ → ℝ} {K A₀ pExt : ℝ → ℝ}
    {x t Ax Kx A₀x pExtX Qt px q2Ax Fx : ℝ}
    (hAx : HasDerivAt (fun y ↦ A y t) Ax x) (hKx : HasDerivAt K Kx x)
    (hA₀x : HasDerivAt A₀ A₀x x) (hpExtX : HasDerivAt pExt pExtX x)
    (hpx : HasDerivAt (fun y ↦ internalPressure tl (K y) (A₀ y) (pExt y) (A y t)) px x)
    (hq2Ax : HasDerivAt (fun y ↦ (Q y t) ^ 2 / A y t) q2Ax x)
    (hFx : HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y t, Q y t] 1) Fx x)
    (hA_pos : 0 < A x t) (hA₀_pos : 0 < A₀ x) (hn : tl.n ≠ -1) :
    Qt + q2Ax + A x t / tl.ρ * px = 0 ↔
      Qt + Fx = sourceTerm tl (K x) (A₀ x) Kx A₀x pExtX ![A x t, Q x t] 1 := by
  have hpress := hasDerivAt_pressureFlux_sub_source tl (Q := Q x t) hAx hKx hA₀x hpExtX hpx
    hA_pos hA₀_pos hn
  have hsum : HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y t, Q y t] 1)
      (q2Ax + (A x t / tl.ρ * px +
        sourceTerm tl (K x) (A₀ x) Kx A₀x pExtX ![A x t, Q x t] 1)) x := by
    convert hq2Ax.add hpress using 1; funext y; simp
  rw [hFx.unique hsum]
  constructor <;> intro h <;> linarith

/-- Smooth equivalence between the conservative balance-law momentum PDE and the primitive
velocity PDE `u_t + E_x = 0` at `(x, t)`, assuming continuity `A_t + Q_x = 0`. -/
theorem pde_balanceLaw_iff_primitive (tl : TubeLaw) {A Q : ℝ → ℝ → ℝ} {K A₀ pExt : ℝ → ℝ}
    {x t Ax Qx Kx A₀x pExtX At Qt Fx ut Ex : ℝ}
    (hAx : HasDerivAt (fun y ↦ A y t) Ax x) (hQx : HasDerivAt (fun y ↦ Q y t) Qx x)
    (hKx : HasDerivAt K Kx x) (hA₀x : HasDerivAt A₀ A₀x x) (hpExtX : HasDerivAt pExt pExtX x)
    (hAt : HasDerivAt (fun τ ↦ A x τ) At t) (hQt : HasDerivAt (fun τ ↦ Q x τ) Qt t)
    (hFx : HasDerivAt (fun y ↦ conservativeFlux tl (K y) (A₀ y) ![A y t, Q y t] 1) Fx x)
    (hut : HasDerivAt (fun τ ↦ Q x τ / A x τ) ut t)
    (hEx : HasDerivAt
      (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y t, Q y t] 1) Ex x)
    (hA_pos : 0 < A x t) (hA₀_pos : 0 < A₀ x) (hn : tl.n ≠ -1) (hcont : At + Qx = 0) :
    Qt + Fx = sourceTerm tl (K x) (A₀ x) Kx A₀x pExtX ![A x t, Q x t] 1 ↔ ut + Ex = 0 := by
  have hFx_eq := hFx.unique (hasDerivAt_conservativeFlux_one_spatial tl hAx hQx hKx hA₀x hpExtX
    hEx hA_pos hA₀_pos hn)
  have hut_eq := hut.unique (hasDerivAt_velocity hAt hQt hA_pos)
  have hA0 : A x t ≠ 0 := hA_pos.ne'
  have hrel : Qt + Fx - sourceTerm tl (K x) (A₀ x) Kx A₀x pExtX ![A x t, Q x t] 1 =
      A x t * (ut + Ex) := by
    rw [hFx_eq, hut_eq, show At = -Qx by linarith]; field_simp; ring
  refine ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_left hA0, fun h ↦ ?_⟩
  rw [h, mul_zero] at hrel
  linarith

/-- Smooth equivalence between the nonconservative momentum PDE and the primitive velocity PDE
`u_t + E_x = 0` at `(x, t)`, assuming continuity `A_t + Q_x = 0`. -/
theorem pde_nonconservative_iff_primitive (tl : TubeLaw) {A Q : ℝ → ℝ → ℝ} {K A₀ pExt : ℝ → ℝ}
    {x t Ax Qx Kx A₀x pExtX At Qt px q2Ax ut Ex : ℝ}
    (hAx : HasDerivAt (fun y ↦ A y t) Ax x) (hQx : HasDerivAt (fun y ↦ Q y t) Qx x)
    (hKx : HasDerivAt K Kx x) (hA₀x : HasDerivAt A₀ A₀x x) (hpExtX : HasDerivAt pExt pExtX x)
    (hAt : HasDerivAt (fun τ ↦ A x τ) At t) (hQt : HasDerivAt (fun τ ↦ Q x τ) Qt t)
    (hpx : HasDerivAt (fun y ↦ internalPressure tl (K y) (A₀ y) (pExt y) (A y t)) px x)
    (hq2Ax : HasDerivAt (fun y ↦ (Q y t) ^ 2 / A y t) q2Ax x)
    (hut : HasDerivAt (fun τ ↦ Q x τ / A x τ) ut t)
    (hEx : HasDerivAt
      (fun y ↦ equilibriumVarsOfCons tl (K y) (A₀ y) (pExt y) ![A y t, Q y t] 1) Ex x)
    (hA_pos : 0 < A x t) (hA₀_pos : 0 < A₀ x) (hn : tl.n ≠ -1) (hcont : At + Qx = 0) :
    Qt + q2Ax + A x t / tl.ρ * px = 0 ↔ ut + Ex = 0 := by
  have hFx := hasDerivAt_conservativeFlux_one_spatial tl hAx hQx hKx hA₀x hpExtX hEx
    hA_pos hA₀_pos hn
  exact (pde_nonconservative_iff_balanceLaw tl hAx hKx hA₀x hpExtX hpx hq2Ax hFx
    hA_pos hA₀_pos hn).trans
    (pde_balanceLaw_iff_primitive tl hAx hQx hKx hA₀x hpExtX hAt hQt hFx hut hEx
      hA_pos hA₀_pos hn hcont)

end Papers.arxiv_2404_18124

end

end
