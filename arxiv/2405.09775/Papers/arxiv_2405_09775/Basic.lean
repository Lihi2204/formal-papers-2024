module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interpolation.ApproxBilateral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Parameter Dictionary, Exact vs. Printed Constants, and McLean Quadratic Normalization

This module formalizes the basic parameter dictionary, constant comparisons, and explicit
normalization integrals underlying Oleh Lopushansky's paper on bilateral Bernstein–Jackson
approximations in quasi-normed Abelian groups:

1. **Parameter dictionary** (`s + 1 = 1 / θ`, `τ = θ q`): conversions `sOfTheta`, `tauOfThetaQ`,
   `thetaOfS`, and `qOfSTau`, with roundtrip, positivity, range, and Lebesgue-exponent lemmas.
2. **Printed vs. sharp constants**: the printed `c_{s,τ}`, `C_{θ,q}`, Bergh–Löfström `N_{θ,q}`,
   McLean kernel `N(t) = t / √(1 + t²)`, `mcleanNormFactor`, and `printedBerghLofstromKappa`,
   together with comparisons against `sharpJacksonConst`, `sharpBernsteinConst`, and
   `sharpBigCConst` (explaining both why the printed right-hand Bernstein bound holds for `1 ≤ q`
   and fails for small `q < 1`, and why the printed Jackson constant is strictly smaller than the
   sharp constant whenever `1 < q`).
3. **Bergh–Löfström and McLean integrals**: exact evaluation of the `min 1 (t / r)` integral
   against `TauCeti.multHaar`, the weighted quadratic minimization on `ℂ` and `ℝ`, identification
   of `kTwoFunctional` on `(ℝ, ℝ)` at `1` with `mcleanKernel`, and McLean's exact evaluation
   `mcleanNormFactor θ 2 = √(2 sin(π θ) / π)`, showing in particular `mcleanNormFactor (1 / 2) 2 ≠
   printedNormFactorBL (1 / 2) 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_09775

/-! ### 1. Parameter conversion dictionary -/

/-- Approximation smoothness exponent `s = (1 - θ) / θ` corresponding to `θ ∈ (0, 1)`. -/
def sOfTheta (θ : ℝ) : ℝ := (1 - θ) / θ

theorem sOfTheta_def : sOfTheta = fun θ : ℝ ↦ (1 - θ) / θ := by rfl

@[simp]
theorem sOfTheta_apply (θ : ℝ) : sOfTheta θ = (1 - θ) / θ := by rfl

/-- Approximation integrability exponent `τ = θ q` corresponding to `(θ, q)`. -/
def tauOfThetaQ (θ : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)

theorem tauOfThetaQ_def :
    tauOfThetaQ = fun (θ : ℝ) (q : ℝ≥0∞) ↦ if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal) := by
  rfl

@[simp]
theorem tauOfThetaQ_apply (θ : ℝ) (q : ℝ≥0∞) :
    tauOfThetaQ θ q = if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal) := by rfl

/-- Real-interpolation exponent `θ = (s + 1)⁻¹` corresponding to `s > 0`. -/
def thetaOfS (s : ℝ) : ℝ := (s + 1)⁻¹

theorem thetaOfS_def : thetaOfS = fun s : ℝ ↦ (s + 1)⁻¹ := by rfl

@[simp]
theorem thetaOfS_apply (s : ℝ) : thetaOfS s = (s + 1)⁻¹ := by rfl

/-- Real-interpolation integrability exponent `q = τ (s + 1)` corresponding to `(s, τ)`. -/
def qOfSTau (s : ℝ) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  if τ = ∞ then ∞ else ENNReal.ofReal (τ.toReal * (s + 1))

theorem qOfSTau_def :
    qOfSTau = fun (s : ℝ) (τ : ℝ≥0∞) ↦ if τ = ∞ then ∞ else ENNReal.ofReal (τ.toReal * (s + 1)) :=
  by rfl

@[simp]
theorem qOfSTau_apply (s : ℝ) (τ : ℝ≥0∞) :
    qOfSTau s τ = if τ = ∞ then ∞ else ENNReal.ofReal (τ.toReal * (s + 1)) := by rfl

theorem sOfTheta_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 0 < sOfTheta θ :=
  div_pos (sub_pos.mpr hθ1) hθ0

theorem sOfTheta_add_one {θ : ℝ} (hθ : θ ≠ 0) : sOfTheta θ + 1 = θ⁻¹ := by
  rw [sOfTheta_apply]
  field_simp [hθ]
  ring

theorem one_sub_thetaOfS {s : ℝ} (hs : 0 < s) : 1 - thetaOfS s = s / (s + 1) := by
  rw [thetaOfS_apply]
  field_simp [(by linarith : s + 1 ≠ 0)]
  ring

theorem thetaOfS_pos {s : ℝ} (hs : 0 < s) : 0 < thetaOfS s :=
  inv_pos.mpr (by linarith)

theorem thetaOfS_lt_one {s : ℝ} (hs : 0 < s) : thetaOfS s < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith)

theorem sOfTheta_thetaOfS {s : ℝ} (hs : 0 < s) : sOfTheta (thetaOfS s) = s := by
  rw [sOfTheta_apply, thetaOfS_apply]
  field_simp [(by linarith : s + 1 ≠ 0)]
  ring

theorem thetaOfS_sOfTheta {θ : ℝ} (hθ0 : 0 < θ) : thetaOfS (sOfTheta θ) = θ := by
  rw [thetaOfS_apply, sOfTheta_apply]
  field_simp [hθ0.ne']
  ring

theorem tauOfThetaQ_top (θ : ℝ) : tauOfThetaQ θ ∞ = ∞ := by
  simp [tauOfThetaQ_apply]

theorem qOfSTau_top (s : ℝ) : qOfSTau s ∞ = ∞ := by
  simp [qOfSTau_apply]

theorem tauOfThetaQ_ne_top {θ : ℝ} {q : ℝ≥0∞} (hqtop : q ≠ ∞) : tauOfThetaQ θ q ≠ ∞ := by
  rw [tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqtop]
  exact ENNReal.ofReal_ne_top

theorem qOfSTau_ne_top {s : ℝ} {τ : ℝ≥0∞} (hτtop : τ ≠ ∞) : qOfSTau s τ ≠ ∞ := by
  rw [qOfSTau_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop]
  exact ENNReal.ofReal_ne_top

theorem tauOfThetaQ_toReal {θ : ℝ} (hθ0 : 0 ≤ θ) {q : ℝ≥0∞} (hqtop : q ≠ ∞) :
    (tauOfThetaQ θ q).toReal = θ * q.toReal := by
  rw [tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqtop,
    ENNReal.toReal_ofReal (mul_nonneg hθ0 ENNReal.toReal_nonneg)]

theorem qOfSTau_toReal {s : ℝ} (hs : 0 ≤ s) {τ : ℝ≥0∞} (hτtop : τ ≠ ∞) :
    (qOfSTau s τ).toReal = τ.toReal * (s + 1) := by
  rw [qOfSTau_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop,
    ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (by linarith))]

theorem tauOfThetaQ_qOfSTau {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞) :
    tauOfThetaQ (thetaOfS s) (qOfSTau s τ) = τ := by
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp [qOfSTau_apply, tauOfThetaQ_apply]
  · have hqtop : qOfSTau s τ ≠ ∞ := qOfSTau_ne_top hτtop
    rw [tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqtop,
      qOfSTau_toReal hs.le hτtop, thetaOfS_apply, ← mul_assoc, mul_comm (s + 1)⁻¹ τ.toReal,
      mul_assoc, inv_mul_cancel₀ (by linarith : s + 1 ≠ 0), mul_one, ENNReal.ofReal_toReal hτtop]

theorem qOfSTau_tauOfThetaQ {θ : ℝ} (hθ0 : 0 < θ) (q : ℝ≥0∞) :
    qOfSTau (sOfTheta θ) (tauOfThetaQ θ q) = q := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp [tauOfThetaQ_apply, qOfSTau_apply]
  · have hτtop : tauOfThetaQ θ q ≠ ∞ := tauOfThetaQ_ne_top hqtop
    rw [qOfSTau_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop,
      tauOfThetaQ_toReal hθ0.le hqtop, sOfTheta_add_one hθ0.ne', mul_comm θ q.toReal, mul_assoc,
      mul_inv_cancel₀ hθ0.ne', mul_one, ENNReal.ofReal_toReal hqtop]

theorem tauOfThetaQ_ne_zero {θ : ℝ} (hθ0 : 0 < θ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    tauOfThetaQ θ q ≠ 0 := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [tauOfThetaQ_top]
    exact ENNReal.top_ne_zero
  · rw [tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqtop]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hθ0 (ENNReal.toReal_pos hq hqtop))).ne'

theorem qOfSTau_ne_zero {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) : qOfSTau s τ ≠ 0 := by
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · rw [qOfSTau_top]
    exact ENNReal.top_ne_zero
  · rw [qOfSTau_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop]
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (ENNReal.toReal_pos hτ hτtop) (by linarith))).ne'

theorem tauOfThetaQ_div_sOfTheta {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hqtop : q ≠ ∞) :
    (tauOfThetaQ θ q).toReal / sOfTheta θ = q.toReal * θ ^ 2 / (1 - θ) := by
  rw [tauOfThetaQ_toReal hθ0.le hqtop, sOfTheta_apply]
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  field_simp [hθ0.ne', h1θ]

theorem mul_sq_div_one_sub_eq_div_sOfTheta {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (q : ℝ≥0∞) :
    q.toReal * θ ^ 2 / (1 - θ) = q.toReal * θ / sOfTheta θ := by
  rw [sOfTheta_apply]
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  field_simp [hθ0.ne', h1θ]

theorem qOfSTau_mul_sq_div_one_sub {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτtop : τ ≠ ∞) :
    (qOfSTau s τ).toReal * thetaOfS s ^ 2 / (1 - thetaOfS s) = τ.toReal / s := by
  rw [qOfSTau_toReal hs.le hτtop, thetaOfS_apply]
  have hs1 : s + 1 ≠ 0 := by linarith
  field_simp [hs.ne', hs1]
  ring

/-! ### 2. Exact & printed constants -/

/-- The printed bilateral approximation constant `c_{s,τ} = (s / (τ (s + 1)²))^{1/τ}` for
`τ < ∞` and `1` for `τ = ∞`. -/
def printedCConst (s : ℝ) (τ : ℝ≥0∞) : ℝ :=
  if τ = ∞ then 1 else (s / (τ.toReal * (s + 1) ^ 2)) ^ τ.toReal⁻¹

theorem printedCConst_def :
    printedCConst = fun (s : ℝ) (τ : ℝ≥0∞) ↦
      if τ = ∞ then 1 else (s / (τ.toReal * (s + 1) ^ 2)) ^ τ.toReal⁻¹ := by rfl

@[simp]
theorem printedCConst_apply (s : ℝ) (τ : ℝ≥0∞) :
    printedCConst s τ = if τ = ∞ then 1 else (s / (τ.toReal * (s + 1) ^ 2)) ^ τ.toReal⁻¹ := by
  rfl

/-- The sharp Jackson constant `(τ s)^{1/τ}` (`1` for `τ = ∞`) in the bilateral approximation
inequality on `GroupCouple`. -/
def sharpJacksonConst (s : ℝ) (τ : ℝ≥0∞) : ℝ :=
  if τ = ∞ then 1 else (τ.toReal * s) ^ τ.toReal⁻¹

theorem sharpJacksonConst_def :
    sharpJacksonConst = fun (s : ℝ) (τ : ℝ≥0∞) ↦
      if τ = ∞ then 1 else (τ.toReal * s) ^ τ.toReal⁻¹ := by rfl

@[simp]
theorem sharpJacksonConst_apply (s : ℝ) (τ : ℝ≥0∞) :
    sharpJacksonConst s τ = if τ = ∞ then 1 else (τ.toReal * s) ^ τ.toReal⁻¹ := by rfl

/-- The sharp Bernstein constant `(τ s)^{-1/τ}` (`1` for `τ = ∞`) in the bilateral approximation
inequality on `GroupCouple`. -/
def sharpBernsteinConst (s : ℝ) (τ : ℝ≥0∞) : ℝ :=
  if τ = ∞ then 1 else (τ.toReal * s) ^ (-τ.toReal⁻¹)

theorem sharpBernsteinConst_def :
    sharpBernsteinConst = fun (s : ℝ) (τ : ℝ≥0∞) ↦
      if τ = ∞ then 1 else (τ.toReal * s) ^ (-τ.toReal⁻¹) := by rfl

@[simp]
theorem sharpBernsteinConst_apply (s : ℝ) (τ : ℝ≥0∞) :
    sharpBernsteinConst s τ = if τ = ∞ then 1 else (τ.toReal * s) ^ (-τ.toReal⁻¹) := by rfl

/-- Bergh–Löfström's `K_∞`-type normalization factor `N_{θ,q} = [q θ (1 - θ)]^{1/q}` (`1` for
`q = ∞`). -/
def printedNormFactorBL (θ : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ q.toReal⁻¹

theorem printedNormFactorBL_def :
    printedNormFactorBL = fun (θ : ℝ) (q : ℝ≥0∞) ↦
      if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ q.toReal⁻¹ := by rfl

@[simp]
theorem printedNormFactorBL_apply (θ : ℝ) (q : ℝ≥0∞) :
    printedNormFactorBL θ q = if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ q.toReal⁻¹ := by
  rfl

/-- McLean's quadratic kernel `t / √(1 + t²)`. -/
def mcleanKernel (t : ℝ) : ℝ := t / Real.sqrt (1 + t ^ 2)

theorem mcleanKernel_def : mcleanKernel = fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2) := by rfl

@[simp]
theorem mcleanKernel_apply (t : ℝ) : mcleanKernel t = t / Real.sqrt (1 + t ^ 2) := by rfl

/-- McLean's `K_2`-normalized factor `‖t ↦ t^{-θ} mcleanKernel t‖_{L^q(dt/t)}^{-1}`. -/
def mcleanNormFactor (θ : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = ∞ then (⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-θ) * mcleanKernel t))⁻¹.toReal
  else ((∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * mcleanKernel t)) ^ q.toReal
    ∂TauCeti.multHaar) ^ (-(1 / q.toReal))).toReal

theorem mcleanNormFactor_def :
    mcleanNormFactor = fun (θ : ℝ) (q : ℝ≥0∞) ↦
      if q = ∞ then (⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-θ) * mcleanKernel t))⁻¹.toReal
      else ((∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * mcleanKernel t)) ^ q.toReal
        ∂TauCeti.multHaar) ^ (-(1 / q.toReal))).toReal := by rfl

@[simp]
theorem mcleanNormFactor_apply (θ : ℝ) (q : ℝ≥0∞) :
    mcleanNormFactor θ q =
      if q = ∞ then (⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-θ) * mcleanKernel t))⁻¹.toReal
      else ((∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * mcleanKernel t)) ^ q.toReal
        ∂TauCeti.multHaar) ^ (-(1 / q.toReal))).toReal := by rfl

/-- The printed rearrangement constant `C_{θ,q} = 2^{1/(2θ)} c_{s,τ}`. -/
def printedBigCConst (θ : ℝ) (q : ℝ≥0∞) : ℝ :=
  2 ^ (1 / (2 * θ)) * printedCConst (sOfTheta θ) (tauOfThetaQ θ q)

theorem printedBigCConst_def :
    printedBigCConst = fun (θ : ℝ) (q : ℝ≥0∞) ↦
      2 ^ (1 / (2 * θ)) * printedCConst (sOfTheta θ) (tauOfThetaQ θ q) := by rfl

@[simp]
theorem printedBigCConst_apply (θ : ℝ) (q : ℝ≥0∞) :
    printedBigCConst θ q = 2 ^ (1 / (2 * θ)) * printedCConst (sOfTheta θ) (tauOfThetaQ θ q) := by
  rfl

/-- The `2^{1/(2θ)}`-scaled sharp approximation constant using `sharpJacksonConst`. -/
def sharpBigCConst (θ : ℝ) (q : ℝ≥0∞) : ℝ :=
  2 ^ (1 / (2 * θ)) * sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q)

theorem sharpBigCConst_def :
    sharpBigCConst = fun (θ : ℝ) (q : ℝ≥0∞) ↦
      2 ^ (1 / (2 * θ)) * sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q) := by rfl

@[simp]
theorem sharpBigCConst_apply (θ : ℝ) (q : ℝ≥0∞) :
    sharpBigCConst θ q =
      2 ^ (1 / (2 * θ)) * sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q) := by rfl

/-- The sharp `K_2`-routed Jackson constant appearing in
`Interpolation.GroupCouple.eFunctionalStrict_le_kTwoMethodENorm`. -/
def sharpKTwoBigCConst (θ : ℝ) (q : ℝ≥0∞) : ℝ :=
  2 ^ (1 / (2 * θ)) * (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ (q.toReal * θ)⁻¹)

theorem sharpKTwoBigCConst_def :
    sharpKTwoBigCConst = fun (θ : ℝ) (q : ℝ≥0∞) ↦
      2 ^ (1 / (2 * θ)) * (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ (q.toReal * θ)⁻¹) := by
  rfl

@[simp]
theorem sharpKTwoBigCConst_apply (θ : ℝ) (q : ℝ≥0∞) :
    sharpKTwoBigCConst θ q =
      2 ^ (1 / (2 * θ)) * (if q = ∞ then 1 else (q.toReal * θ * (1 - θ)) ^ (q.toReal * θ)⁻¹) := by
  rfl

/-- The printed Bergh–Löfström quasi-triangle modulus on `ℬ_τ^s(A₀, A₁)`. -/
def printedBerghLofstromKappa (K₀ K₁ s : ℝ) (q : ℝ≥0∞) : ℝ :=
  2 * K₁ * max (K₀ ^ s) (K₁ ^ s) * max 1 ((2 : ℝ) ^ (-(1 - q.toReal⁻¹))) *
    max 1 ((2 : ℝ) ^ (s - 1))

theorem printedBerghLofstromKappa_def :
    printedBerghLofstromKappa = fun (K₀ K₁ s : ℝ) (q : ℝ≥0∞) ↦
      2 * K₁ * max (K₀ ^ s) (K₁ ^ s) * max 1 ((2 : ℝ) ^ (-(1 - q.toReal⁻¹))) *
        max 1 ((2 : ℝ) ^ (s - 1)) := by rfl

@[simp]
theorem printedBerghLofstromKappa_apply (K₀ K₁ s : ℝ) (q : ℝ≥0∞) :
    printedBerghLofstromKappa K₀ K₁ s q =
      2 * K₁ * max (K₀ ^ s) (K₁ ^ s) * max 1 ((2 : ℝ) ^ (-(1 - q.toReal⁻¹))) *
        max 1 ((2 : ℝ) ^ (s - 1)) := by rfl

theorem mcleanKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mcleanKernel t := by
  rw [mcleanKernel_apply]
  exact div_nonneg ht (Real.sqrt_nonneg _)

theorem mcleanKernel_pos {t : ℝ} (ht : 0 < t) : 0 < mcleanKernel t := by
  rw [mcleanKernel_apply]
  exact div_pos ht (Real.sqrt_pos.mpr (by positivity))

theorem printedCConst_pos {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    0 < printedCConst s τ := by
  rw [printedCConst_apply]
  split_ifs with htop
  · exact one_pos
  · have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ htop
    exact Real.rpow_pos_of_pos (div_pos hs (by positivity)) _

theorem sharpJacksonConst_pos {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    0 < sharpJacksonConst s τ := by
  rw [sharpJacksonConst_apply]
  split_ifs with htop
  · exact one_pos
  · have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ htop
    exact Real.rpow_pos_of_pos (mul_pos hp hs) _

theorem sharpBernsteinConst_pos {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    0 < sharpBernsteinConst s τ := by
  rw [sharpBernsteinConst_apply]
  split_ifs with htop
  · exact one_pos
  · have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ htop
    exact Real.rpow_pos_of_pos (mul_pos hp hs) _

theorem printedNormFactorBL_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) :
    0 < printedNormFactorBL θ q := by
  rw [printedNormFactorBL_apply]
  split_ifs with htop
  · exact one_pos
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq htop
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos hp hθ0) (sub_pos.mpr hθ1)) _

theorem printedBigCConst_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) :
    0 < printedBigCConst θ q := by
  rw [printedBigCConst_apply]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _)
    (printedCConst_pos (sOfTheta_pos hθ0 hθ1) (tauOfThetaQ_ne_zero hθ0 hq))

theorem sharpBigCConst_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) :
    0 < sharpBigCConst θ q := by
  rw [sharpBigCConst_apply]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _)
    (sharpJacksonConst_pos (sOfTheta_pos hθ0 hθ1) (tauOfThetaQ_ne_zero hθ0 hq))

theorem sharpKTwoBigCConst_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) :
    0 < sharpKTwoBigCConst θ q := by
  rw [sharpKTwoBigCConst_apply]
  refine mul_pos (Real.rpow_pos_of_pos two_pos _) ?_
  split_ifs with htop
  · exact one_pos
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq htop
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos hp hθ0) (sub_pos.mpr hθ1)) _

theorem printedBerghLofstromKappa_pos {K₀ K₁ s : ℝ} (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) (q : ℝ≥0∞) :
    0 < printedBerghLofstromKappa K₀ K₁ s q := by
  rw [printedBerghLofstromKappa_apply]
  have hmaxK : 0 < max (K₀ ^ s) (K₁ ^ s) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hK₀ s) (le_max_left _ _)
  have hmax1 : (0 : ℝ) < max 1 ((2 : ℝ) ^ (-(1 - q.toReal⁻¹))) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax2 : (0 : ℝ) < max 1 ((2 : ℝ) ^ (s - 1)) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

theorem sharpJacksonConst_mul_sharpBernsteinConst {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ : τ ≠ 0) :
    sharpJacksonConst s τ * sharpBernsteinConst s τ = 1 := by
  rw [sharpJacksonConst_apply, sharpBernsteinConst_apply]
  split_ifs with htop
  · exact mul_one 1
  · have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ htop
    rw [← Real.rpow_add (mul_pos hp hs), add_neg_cancel, Real.rpow_zero]

theorem printedCConst_eq_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    printedCConst (sOfTheta θ) (tauOfThetaQ θ q) =
      ((1 - θ) / q.toReal) ^ (θ * q.toReal)⁻¹ := by
  have hτtop : tauOfThetaQ θ q ≠ ∞ := tauOfThetaQ_ne_top hqtop
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [printedCConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop,
    tauOfThetaQ_toReal hθ0.le hqtop, sOfTheta_add_one hθ0.ne', sOfTheta_apply]
  congr 1
  field_simp [hθ0.ne', hp.ne']

theorem printedCConst_eq_printedNormFactorBL {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    printedCConst (sOfTheta θ) (tauOfThetaQ θ q) =
      printedNormFactorBL θ q ^ θ⁻¹ * (θ * q.toReal ^ 2) ^ (-(θ * q.toReal)⁻¹) := by
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [printedCConst_eq_rpow hθ0 hθ1 hq0 hqtop, printedNormFactorBL_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hqtop, ← Real.rpow_mul (by positivity),
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_comm q.toReal⁻¹ θ⁻¹,
    ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp [hθ0.ne', hp.ne']

theorem printedCConst_mul_sharpJacksonConst {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ * sharpJacksonConst s τ = (s / (s + 1)) ^ (2 / τ.toReal) := by
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have hs1 : 0 < s + 1 := by linarith
  simp only [printedCConst_apply, sharpJacksonConst_apply, hτtop, ↓reduceIte]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hbase : s / (τ.toReal * (s + 1) ^ 2) * (τ.toReal * s) = (s / (s + 1)) ^ 2 := by
    field_simp [hp.ne', hs1.ne']
  rw [hbase, ← Real.rpow_natCast (s / (s + 1)) 2, ← Real.rpow_mul (by positivity)]
  congr 1

theorem printedCConst_mul_sharpJacksonConst_lt_one {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ * sharpJacksonConst s τ < 1 := by
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  rw [printedCConst_mul_sharpJacksonConst hs hτ0 hτtop]
  exact Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
    (div_pos two_pos hp)

theorem printedCConst_div_sharpBernsteinConst {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ / sharpBernsteinConst s τ = (s / (s + 1)) ^ (2 / τ.toReal) := by
  have hinv : (sharpBernsteinConst s τ)⁻¹ = sharpJacksonConst s τ :=
    inv_eq_of_mul_eq_one_left (sharpJacksonConst_mul_sharpBernsteinConst hs hτ0)
  rw [div_eq_mul_inv, hinv, printedCConst_mul_sharpJacksonConst hs hτ0 hτtop]

theorem printedCConst_div_sharpBernsteinConst_lt_one {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ / sharpBernsteinConst s τ < 1 := by
  rw [printedCConst_div_sharpBernsteinConst hs hτ0 hτtop]
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  exact Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
    (div_pos two_pos hp)

/-- Exact product of `printedCConst s τ` and `sharpBernsteinConst s τ`:
`c_{s,τ} · (τ s)^{-1/τ} = (τ (s + 1))^{-2/τ}`. Thus the right-hand Bernstein bound with
`c_{s,τ}` holds whenever `1 ≤ τ (s + 1)` (`1 ≤ q`), whereas it exceeds `1` (and can exceed `√2`)
when `τ (s + 1) < 1` (`q < 1`). -/
theorem printedCConst_mul_sharpBernsteinConst {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ * sharpBernsteinConst s τ = (τ.toReal * (s + 1)) ^ (-(2 / τ.toReal)) := by
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have hs1 : 0 < s + 1 := by linarith
  simp only [printedCConst_apply, sharpBernsteinConst_apply, hτtop, ↓reduceIte]
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  have hbase : s / (τ.toReal * (s + 1) ^ 2) * (τ.toReal * s)⁻¹ = (τ.toReal * (s + 1))⁻¹ ^ 2 := by
    field_simp [hs.ne', hp.ne', hs1.ne']
  rw [hbase, ← Real.rpow_natCast (τ.toReal * (s + 1))⁻¹ 2, ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1

theorem printedCConst_mul_sharpBernsteinConst_le_one {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) (hq : 1 ≤ τ.toReal * (s + 1)) :
    printedCConst s τ * sharpBernsteinConst s τ ≤ 1 := by
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  rw [printedCConst_mul_sharpBernsteinConst hs hτ0 hτtop, Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq (div_pos two_pos hp).le)

theorem printedCConst_mul_sharpBernsteinConst_lt_one_iff {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ * sharpBernsteinConst s τ < 1 ↔ 1 < τ.toReal * (s + 1) := by
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have hs1 : 0 < s + 1 := by linarith
  rw [printedCConst_mul_sharpBernsteinConst hs hτ0 hτtop, Real.rpow_neg (by positivity),
    inv_lt_one_iff₀]
  constructor
  · rintro (hneg | hgt)
    · exfalso
      exact (Real.rpow_pos_of_pos (by positivity) _).not_ge hneg
    · by_contra! hle
      exact hgt.not_ge (Real.rpow_le_one (by positivity) hle (div_pos two_pos hp).le)
  · intro hgt
    exact Or.inr (Real.one_lt_rpow hgt (div_pos two_pos hp))

theorem printedCConst_lt_sharpJacksonConst_iff {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    printedCConst s τ < sharpJacksonConst s τ ↔ 1 < τ.toReal * (s + 1) := by
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have hs1 : 0 < s + 1 := by linarith
  simp only [printedCConst_apply, sharpJacksonConst_apply, hτtop, ↓reduceIte]
  rw [Real.rpow_lt_rpow_iff (by positivity) (by positivity) (inv_pos.mpr hp),
    div_lt_iff₀ (by positivity)]
  have hiff : s < τ.toReal * s * (τ.toReal * (s + 1) ^ 2) ↔ 1 < (τ.toReal * (s + 1)) ^ 2 := by
    have heq : τ.toReal * s * (τ.toReal * (s + 1) ^ 2) = s * (τ.toReal * (s + 1)) ^ 2 := by ring
    rw [heq, ← mul_one s, mul_assoc, one_mul, mul_lt_mul_iff_right₀ hs]
  rw [hiff]
  constructor
  · intro hsq
    nlinarith [mul_pos hp hs1]
  · intro hgt
    nlinarith [mul_pos hp hs1]

theorem printedBigCConst_eq {θ : ℝ} (hθ0 : 0 < θ) (q : ℝ≥0∞) :
    printedBigCConst θ q =
      2 ^ ((sOfTheta θ + 1) / 2) * printedCConst (sOfTheta θ) (tauOfThetaQ θ q) := by
  rw [printedBigCConst_apply, sOfTheta_add_one hθ0.ne']
  congr 2
  ring

theorem sharpBigCConst_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    sharpBigCConst θ q =
      2 ^ (1 / (2 * θ)) * (if q = ∞ then 1 else (q.toReal * (1 - θ)) ^ (q.toReal * θ)⁻¹) := by
  rw [sharpBigCConst_apply]
  congr 1
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp [tauOfThetaQ_apply, sharpJacksonConst_apply]
  · have hτtop : tauOfThetaQ θ q ≠ ∞ := tauOfThetaQ_ne_top hqtop
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    simp only [sharpJacksonConst_apply, hτtop, hqtop, ↓reduceIte]
    rw [tauOfThetaQ_toReal hθ0.le hqtop, sOfTheta_apply]
    have hmul : θ * q.toReal * ((1 - θ) / θ) = q.toReal * (1 - θ) := by
      field_simp [hθ0.ne']
    rw [hmul, mul_comm θ q.toReal]

theorem sharpKTwoBigCConst_eq_sharpBigCConst_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    sharpKTwoBigCConst θ q =
      sharpBigCConst θ q * (if q = ∞ then 1 else θ ^ (q.toReal * θ)⁻¹) := by
  rw [sharpKTwoBigCConst_apply, sharpBigCConst_eq hθ0 hθ1 hq0]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    simp only [hqtop, ↓reduceIte]
    rw [show q.toReal * θ * (1 - θ) = (q.toReal * (1 - θ)) * θ by ring,
      Real.mul_rpow (by positivity) hθ0.le, mul_assoc]

theorem sharpKTwoBigCConst_le_sharpBigCConst {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    sharpKTwoBigCConst θ q ≤ sharpBigCConst θ q := by
  rw [sharpKTwoBigCConst_eq_sharpBigCConst_mul hθ0 hθ1 hq0]
  have hnonneg : 0 ≤ sharpBigCConst θ q := by
    rw [sharpBigCConst_apply]
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp only [tauOfThetaQ_top, sharpJacksonConst_apply, ↓reduceIte, mul_one]
      positivity
    · exact mul_nonneg (by positivity)
        (sharpJacksonConst_pos (sOfTheta_pos hθ0 hθ1) (tauOfThetaQ_ne_zero hθ0 hq0)).le
  refine mul_le_of_le_one_right hnonneg ?_
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    simp only [hqtop, ↓reduceIte]
    exact Real.rpow_le_one hθ0.le hθ1.le (by positivity)

/-! ### 3. Bergh–Löfström `N_{θ,q}` integral & McLean quadratic `q = 2` evaluation -/

private lemma lintegral_Iic_rpow_multHaar_local {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iic a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  have h1 : ∫⁻ u in Iic (1 : ℝ), ENNReal.ofReal (u ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 := by ext x; simp [Real.exp_le_one_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ α) =
        ENNReal.ofReal (Real.exp (α * x)) := fun x ↦ by rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Iic_ofReal_exp_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Iic a = Iic 1 := by ext u; simp [mul_le_iff_le_one_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Iic 1),
      ENNReal.ofReal ((a * u) ^ α) = ENNReal.ofReal (a ^ α) * ENNReal.ofReal (u ^ α) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_Ioi_rpow_neg_multHaar_local {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) * α⁻¹) := by
  have h1 : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Ioi (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext x; simp [Real.one_lt_exp_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ (-α)) =
        ENNReal.ofReal (Real.exp (-α * x)) := fun x ↦ by rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Ioi_ofReal_exp_neg_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Ioi (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Ioi a = Ioi 1 := by ext u; simp [lt_mul_iff_one_lt_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Ioi 1),
      ENNReal.ofReal ((a * u) ^ (-α)) =
        ENNReal.ofReal (a ^ (-α)) * ENNReal.ofReal (u ^ (-α)) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Exact Bergh–Löfström `L^q(dt/t)` integral of `t^{-θ} min(1, t / r)` for `0 < θ < 1`,
`0 < q`, and `0 < r`. -/
theorem lintegral_rpow_neg_theta_min_one_div {θ q r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hq : 0 < q) (hr : 0 < r) :
    ∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q ∂TauCeti.multHaar =
      ENNReal.ofReal (r ^ (-θ * q) * (q * θ * (1 - θ))⁻¹) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsplit :
      ∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q ∂TauCeti.multHaar =
        (∫⁻ t in Iic r, (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q ∂TauCeti.multHaar) +
          ∫⁻ t in Ioi r, (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q ∂TauCeti.multHaar := by
    rw [← lintegral_add_compl
      (fun t ↦ (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q) measurableSet_Iic, compl_Iic]
  have hleft :
      ∫⁻ t in Iic r, (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q ∂TauCeti.multHaar =
        ENNReal.ofReal (r ^ (-θ * q) * (q * (1 - θ))⁻¹) := by
    have hcongr : ∀ᵐ t ∂TauCeti.multHaar.restrict (Iic r),
        (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q =
          ENNReal.ofReal (r ^ (-q)) * ENNReal.ofReal (t ^ (q * (1 - θ))) := by
      filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar,
        ae_restrict_mem measurableSet_Iic] with t ht (htr : t ≤ r)
      have hmin : min 1 (t / r) = t / r := min_eq_right ((div_le_one hr).mpr htr)
      rw [hmin, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (div_nonneg ht.le hr.le),
        Real.div_rpow ht.le hr.le, ← Real.rpow_mul ht.le]
      have hpow : t ^ (-θ * q) * t ^ q = t ^ (q * (1 - θ)) := by
        rw [← Real.rpow_add ht]
        congr 1
        ring
      calc t ^ (-θ * q) * (t ^ q / r ^ q)
          = (r ^ q)⁻¹ * (t ^ (-θ * q) * t ^ q) := by rw [div_eq_mul_inv]; ring
        _ = r ^ (-q) * t ^ (q * (1 - θ)) := by rw [hpow, ← Real.rpow_neg hr.le]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop),
      lintegral_Iic_rpow_multHaar_local hr (mul_pos hq h1θ), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hrpow : r ^ (-q) * r ^ (q * (1 - θ)) = r ^ (-θ * q) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc r ^ (-q) * (r ^ (q * (1 - θ)) * (q * (1 - θ))⁻¹)
        = (r ^ (-q) * r ^ (q * (1 - θ))) * (q * (1 - θ))⁻¹ := by ring
      _ = r ^ (-θ * q) * (q * (1 - θ))⁻¹ := by rw [hrpow]
  have hright :
      ∫⁻ t in Ioi r, (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q ∂TauCeti.multHaar =
        ENNReal.ofReal (r ^ (-θ * q) * (q * θ)⁻¹) := by
    have hcongr : ∀ᵐ t ∂TauCeti.multHaar.restrict (Ioi r),
        (ENNReal.ofReal (t ^ (-θ) * min 1 (t / r))) ^ q =
          ENNReal.ofReal (t ^ (-(q * θ))) := by
      filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar,
        ae_restrict_mem measurableSet_Ioi] with t ht (hrt : r < t)
      have hmin : min 1 (t / r) = 1 := min_eq_left ((one_le_div hr).mpr hrt.le)
      rw [hmin, mul_one, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) hq.le,
        ← Real.rpow_mul ht.le, show (-θ * q : ℝ) = -(q * θ) by ring]
    rw [lintegral_congr_ae hcongr, lintegral_Ioi_rpow_neg_multHaar_local hr (mul_pos hq hθ0),
      show -(q * θ) = -θ * q by ring]
  rw [hsplit, hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hq.ne', hθ0.ne', h1θ.ne']
  ring

theorem printedNormFactorBL_eq_lintegral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    ENNReal.ofReal (printedNormFactorBL θ q) =
      (∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * min 1 t)) ^ q.toReal ∂TauCeti.multHaar) ^
        (-(1 / q.toReal)) := by
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hlin := lintegral_rpow_neg_theta_min_one_div hθ0 hθ1 hp one_pos
  simp only [div_one, Real.one_rpow, one_mul] at hlin
  have hB : 0 < q.toReal * θ * (1 - θ) := by positivity
  rw [hlin, ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hB),
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hB) _),
    Real.inv_rpow hB.le, inv_inv, printedNormFactorBL_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hqtop, one_div]

/-- Weighted quadratic minimization over `z₀ + z₁ = z` in `ℂ`. -/
theorem min_weighted_sq_add_sq {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) {z z₀ z₁ : ℂ}
    (hz : z₀ + z₁ = z) :
    α₀ * α₁ / (α₀ + α₁) * ‖z‖ ^ 2 ≤ α₀ * ‖z₀‖ ^ 2 + α₁ * ‖z₁‖ ^ 2 := by
  have hsum : 0 < α₀ + α₁ := add_pos h₀ h₁
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum]
  subst hz
  have hid :
      (α₀ * ‖z₀‖ ^ 2 + α₁ * ‖z₁‖ ^ 2) * (α₀ + α₁) - α₀ * α₁ * ‖z₀ + z₁‖ ^ 2 =
        (α₀ * z₀.re - α₁ * z₁.re) ^ 2 + (α₀ * z₀.im - α₁ * z₁.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.add_re,
      Complex.add_im]
    ring
  linarith [sq_nonneg (α₀ * z₀.re - α₁ * z₁.re), sq_nonneg (α₀ * z₀.im - α₁ * z₁.im)]

/-- Equality is achieved in `min_weighted_sq_add_sq` at
`z₀ = (α₁ / (α₀ + α₁)) * z`, `z₁ = (α₀ / (α₀ + α₁)) * z`. -/
theorem weighted_sq_add_sq_eq {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) (z : ℂ) :
    α₀ * ‖((α₁ / (α₀ + α₁)) : ℂ) * z‖ ^ 2 + α₁ * ‖((α₀ / (α₀ + α₁)) : ℂ) * z‖ ^ 2 =
      α₀ * α₁ / (α₀ + α₁) * ‖z‖ ^ 2 := by
  have hsum : α₀ + α₁ ≠ 0 := (add_pos h₀ h₁).ne'
  have hc₀ : ‖((α₁ / (α₀ + α₁)) : ℂ) * z‖ = (α₁ / (α₀ + α₁)) * ‖z‖ := by
    have heq : ((α₁ / (α₀ + α₁)) : ℂ) = (((α₁ / (α₀ + α₁) : ℝ) : ℂ)) := by push_cast; rfl
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc₁ : ‖((α₀ / (α₀ + α₁)) : ℂ) * z‖ = (α₀ / (α₀ + α₁)) * ‖z‖ := by
    have heq : ((α₀ / (α₀ + α₁)) : ℂ) = (((α₀ / (α₀ + α₁) : ℝ) : ℂ)) := by push_cast; rfl
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hc₀, hc₁]
  field_simp [hsum]
  ring

/-- Weighted quadratic minimization over `x₀ + x₁ = x` in `ℝ`. -/
theorem min_weighted_sq_add_sq_real {α₀ α₁ x x₀ x₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁)
    (hx : x₀ + x₁ = x) :
    α₀ * α₁ / (α₀ + α₁) * ‖x‖ ^ 2 ≤ α₀ * ‖x₀‖ ^ 2 + α₁ * ‖x₁‖ ^ 2 := by
  have hsum : 0 < α₀ + α₁ := add_pos h₀ h₁
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum]
  subst hx
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (α₀ * x₀ - α₁ * x₁)]

/-- Equality is achieved in `min_weighted_sq_add_sq_real` at
`x₀ = (α₁ / (α₀ + α₁)) * x`, `x₁ = (α₀ / (α₀ + α₁)) * x`. -/
theorem weighted_sq_add_sq_eq_real {α₀ α₁ x : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    α₀ * ‖(α₁ / (α₀ + α₁)) * x‖ ^ 2 + α₁ * ‖(α₀ / (α₀ + α₁)) * x‖ ^ 2 =
      α₀ * α₁ / (α₀ + α₁) * ‖x‖ ^ 2 := by
  have hsum : α₀ + α₁ ≠ 0 := (add_pos h₀ h₁).ne'
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp [hsum]
  ring

/-- Explicit reflexive group couple `(ℝ, ℝ)` inside `ℝ` with identity embeddings. -/
def realReflCouple : Interpolation.GroupCouple ℝ ℝ ℝ where
  embed₀ := AddMonoidHom.id ℝ
  embed₁ := AddMonoidHom.id ℝ
  embed₀_injective := injective_id
  embed₁_injective := injective_id
  K₀ := 1
  K₁ := 1
  quasi₀ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
  quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ

theorem realReflCouple_embed₀_eq_embed₁ : realReflCouple.embed₀ = realReflCouple.embed₁ := by rfl

@[simp]
theorem realReflCouple_embed₀_apply (x : ℝ) : realReflCouple.embed₀ x = x := by rfl

@[simp]
theorem realReflCouple_embed₁_apply (x : ℝ) : realReflCouple.embed₁ x = x := by rfl

@[simp]
theorem realReflCouple_K₀ : realReflCouple.K₀ = 1 := by rfl

@[simp]
theorem realReflCouple_K₁ : realReflCouple.K₁ = 1 := by rfl

theorem isSeparated_realReflCouple : realReflCouple.IsSeparated := by
  refine Interpolation.GroupCouple.IsSeparated.of_t2_tendsto realReflCouple ?_ ?_
  · intro a₀ ht₀
    simpa only [realReflCouple_embed₀_apply, ← tendsto_zero_iff_norm_tendsto_zero] using ht₀
  · intro a₁ ht₁
    simpa only [realReflCouple_embed₁_apply, ← tendsto_zero_iff_norm_tendsto_zero] using ht₁

/-- For any diagonal couple `(ℝ, ℝ)` inside `ℝ` with `embed₀ = embed₁`, `K_2(t, 1)` equals
McLean's kernel `t / √(1 + t²)`. -/
theorem kTwoFunctional_real_one_of_embed_eq (C : Interpolation.GroupCouple ℝ ℝ ℝ)
    (hC : C.embed₀ = C.embed₁) {t : ℝ} (ht : 0 < t) :
    C.kTwoFunctional t (C.fstToSum 1) = ENNReal.ofReal (mcleanKernel t) := by
  have hkern_sq : (mcleanKernel t) ^ 2 = 1 * t ^ 2 / (1 + t ^ 2) := by
    rw [mcleanKernel_apply, div_pow, Real.sq_sqrt (by positivity), one_mul]
  refine le_antisymm ?_ ?_
  · set a₀ : ℝ := t ^ 2 / (1 + t ^ 2)
    set a₁ : ℝ := 1 / (1 + t ^ 2)
    have hsum : C.fstToSum a₀ + C.sndToSum a₁ = C.fstToSum 1 := by
      ext
      simp only [AddSubgroup.coe_add, Interpolation.GroupCouple.coe_fstToSum,
        Interpolation.GroupCouple.coe_sndToSum, ← hC, ← map_add]
      congr 1
      dsimp [a₀, a₁]
      field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]
      ring
    refine (C.kTwoFunctional_le_of_decomp hsum).trans ?_
    rw [max_eq_left ht.le]
    have hsq : ‖a₀‖ ^ 2 + (t * ‖a₁‖) ^ 2 = (mcleanKernel t) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [a₀, a₁]
      rw [hkern_sq]
      field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]
      ring
    rw [hsq, Real.sqrt_sq (mcleanKernel_nonneg ht.le)]
  · rw [C.kTwoFunctional_of_nonneg ht.le]
    refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hsum ↦ ENNReal.ofReal_le_ofReal ?_
    have ha : a₀ + a₁ = 1 := by
      have hval := congrArg Subtype.val hsum
      simp only [AddSubgroup.coe_add, Interpolation.GroupCouple.coe_fstToSum,
        Interpolation.GroupCouple.coe_sndToSum, ← hC, ← map_add] at hval
      exact C.embed₀_injective hval
    have hmin := min_weighted_sq_add_sq_real zero_lt_one (sq_pos_of_pos ht) ha
    have hsq : (mcleanKernel t) ^ 2 ≤ ‖a₀‖ ^ 2 + (t * ‖a₁‖) ^ 2 := by
      rw [hkern_sq]
      simpa [mul_pow] using hmin
    exact Real.le_sqrt_of_sq_le hsq

/-- On `realReflCouple`, `K_2(t, 1)` equals McLean's kernel `t / √(1 + t²)` for `t > 0`. -/
theorem kTwoFunctional_refl_real_one {t : ℝ} (ht : 0 < t) :
    realReflCouple.kTwoFunctional t (realReflCouple.fstToSum 1) =
      ENNReal.ofReal (mcleanKernel t) :=
  kTwoFunctional_real_one_of_embed_eq realReflCouple realReflCouple_embed₀_eq_embed₁ ht

private lemma lintegral_mcleanKernel_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫⁻ t, (ENNReal.ofReal (t ^ (-θ) * mcleanKernel t)) ^ (2 : ℝ) ∂TauCeti.multHaar =
      ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * θ))) := by
  set s : ℝ := 2 * (1 - θ)
  have hs : 0 < s := by dsimp [s]; linarith
  have hs2 : s < 2 := by dsimp [s]; linarith
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ s / (1 + t ^ 2) else 0
  have hg_nn : 0 ≤ᵐ[TauCeti.multHaar] g := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    dsimp [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    positivity
  have hg_ae : ∀ᵐ t ∂TauCeti.multHaar,
      (ENNReal.ofReal (t ^ (-θ) * mcleanKernel t)) ^ (2 : ℝ) = ENNReal.ofReal (g t) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    have hnn : 0 ≤ t ^ (-θ) * mcleanKernel t :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (mcleanKernel_nonneg ht.le)
    rw [ENNReal.ofReal_rpow_of_nonneg hnn zero_le_two, Real.rpow_two]
    congr 1
    dsimp [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, mcleanKernel_apply, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), ← Real.rpow_natCast (t ^ (-θ)) 2, ← Real.rpow_mul ht.le]
    have hexp : t ^ (-θ * ((2 : ℕ) : ℝ)) * t ^ (2 : ℕ) = t ^ s := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
      congr 1
      dsimp [s]
      ring
    calc t ^ (-θ * ((2 : ℕ) : ℝ)) * (t ^ 2 / (1 + t ^ 2))
        = (t ^ (-θ * ((2 : ℕ) : ℝ)) * t ^ 2) / (1 + t ^ 2) := by ring
      _ = t ^ s / (1 + t ^ 2) := by rw [hexp]
  have hg_intOn : IntegrableOn (fun t : ℝ ↦ t⁻¹ • g t) (Ioi 0) := by
    have hbeta := TauCeti.integrableOn_rpow_div_sq_add_sq hs hs2 (t := 1) one_ne_zero
    refine (integrableOn_congr_fun (fun {t} (ht : t ∈ Ioi 0) ↦ ?_) measurableSet_Ioi).mp hbeta
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [smul_eq_mul]
    dsimp [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, one_pow, add_comm (t ^ 2) 1,
      Real.rpow_sub ht0, Real.rpow_one]
    ring
  have hg_int : Integrable g TauCeti.multHaar :=
    TauCeti.integrable_multHaar_iff.mpr hg_intOn
  have hint_eq : ∫ t, g t ∂TauCeti.multHaar = Real.pi / (2 * Real.sin (Real.pi * θ)) := by
    rw [TauCeti.integral_multHaar_eq_setIntegral g]
    have hfun : ∀ t ∈ Ioi (0 : ℝ), t⁻¹ • g t = t ^ (s - 1) / (1 + t ^ 2) := fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [smul_eq_mul]
      dsimp [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, Real.rpow_sub ht0, Real.rpow_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      TauCeti.integral_rpow_div_one_add_sq hs hs2]
    congr 2
    have harg : Real.pi * s / 2 = Real.pi - Real.pi * θ := by
      dsimp [s]
      ring
    rw [harg, Real.sin_pi_sub]
  rw [lintegral_congr_ae hg_ae, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    hint_eq]

/-- McLean's exact `q = 2` evaluation: `N_{θ, 2} = √(2 sin(π θ) / π)` for `0 < θ < 1`. -/
theorem mcleanNormFactor_two_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    mcleanNormFactor θ 2 = Real.sqrt (2 * Real.sin (Real.pi * θ) / Real.pi) := by
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0) (by nlinarith [Real.pi_pos])
  have hA : 0 < Real.pi / (2 * Real.sin (Real.pi * θ)) := by positivity
  rw [mcleanNormFactor_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h2top, h2real,
    lintegral_mcleanKernel_sq hθ0 hθ1, ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hA,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hA _),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.rpow_nonneg hA.le _)),
    ← Real.inv_rpow hA.le, inv_div, Real.sqrt_eq_rpow, one_div]

/-- Exact value of `‖1‖_{(ℝ, ℝ)_{θ, 2}}` for any diagonal couple `(ℝ, ℝ)` with
`embed₀ = embed₁`. -/
theorem kTwoMethodENorm_real_one_two_of_embed_eq (C : Interpolation.GroupCouple ℝ ℝ ℝ)
    (hC : C.embed₀ = C.embed₁) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    C.kTwoMethodENorm θ 2 (C.fstToSum 1) =
      ENNReal.ofReal (Real.sqrt (Real.pi / (2 * Real.sin (Real.pi * θ)))) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0) (by nlinarith [Real.pi_pos])
  have hA : 0 < Real.pi / (2 * Real.sin (Real.pi * θ)) := by positivity
  rw [C.kTwoMethodENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h h20,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2top, h2real]
  have hae : ∀ᵐ t ∂TauCeti.multHaar,
      (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (C.fstToSum 1)) ^ (2 : ℝ) =
        (ENNReal.ofReal (t ^ (-θ) * mcleanKernel t)) ^ (2 : ℝ) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [kTwoFunctional_real_one_of_embed_eq C hC ht,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  rw [lintegral_congr_ae hae, lintegral_mcleanKernel_sq hθ0 hθ1,
    ENNReal.ofReal_rpow_of_pos hA, Real.sqrt_eq_rpow, one_div]

/-- Exact value of the `K_2` interpolation norm `‖1‖_{(ℝ, ℝ)_{θ, 2}}` on `realReflCouple` for
`0 < θ < 1`. -/
theorem kTwoMethodENorm_refl_real_one_two {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    realReflCouple.kTwoMethodENorm θ 2 (realReflCouple.fstToSum 1) =
      ENNReal.ofReal (Real.sqrt (Real.pi / (2 * Real.sin (Real.pi * θ)))) :=
  kTwoMethodENorm_real_one_two_of_embed_eq realReflCouple realReflCouple_embed₀_eq_embed₁ hθ0 hθ1

/-- McLean's `K_2` normalization factor at `(θ, q) = (1/2, 2)` is strictly different from
Bergh–Löfström's `K_∞` normalization factor (`√(2/π) ≠ 1/√2`, since `π ≠ 4`). -/
theorem mcleanNormFactor_two_ne_printedNormFactorBL :
    mcleanNormFactor (1 / 2) 2 ≠ printedNormFactorBL (1 / 2) 2 := by
  have hm := mcleanNormFactor_two_eq (θ := 1 / 2) (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  rw [hsin, mul_one] at hm
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hb : printedNormFactorBL (1 / 2) 2 = Real.sqrt (1 / 2) := by
    rw [printedNormFactorBL_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h2top, h2real]
    norm_num [Real.sqrt_eq_rpow]
  rw [hm, hb]
  intro heq
  have hsq : Real.sqrt (2 / Real.pi) ^ 2 = Real.sqrt (1 / 2) ^ 2 := by rw [heq]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hsq
  have hpi4 : Real.pi = 4 := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0] at hsq
    linarith
  linarith [Real.pi_lt_four]

/-- Witness at `s = 1`, `τ = 1/4` (`q = 1/2`) showing `√2 < c_{s,τ} · (τ s)^{-1/τ}`. -/
theorem sqrt_two_lt_printedCConst_mul_sharpBernsteinConst_witness :
    Real.sqrt 2 <
      printedCConst 1 (ENNReal.ofReal (1 / 4)) *
        sharpBernsteinConst 1 (ENNReal.ofReal (1 / 4)) := by
  have hτ0 : ENNReal.ofReal (1 / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hτtop : ENNReal.ofReal (1 / 4) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [printedCConst_mul_sharpBernsteinConst one_pos hτ0 hτtop,
    ENNReal.toReal_ofReal (by norm_num)]
  have hval : ((1 / 4 : ℝ) * (1 + 1)) ^ (-(2 / (1 / 4 : ℝ))) = 256 := by norm_num
  rw [hval]
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  linarith

/-- Substituting McLean's `N_{θ, 2}` into `2^{1/(2θ)} (4θ)^{-1/(2θ)} N_{θ, 2}^{1/θ}` gives
`(sin(π θ) / (π θ))^{1/(2θ)}` for `0 < θ < 1`. -/
theorem mcleanBigCConst_two_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 ^ (1 / (2 * θ)) * (4 * θ) ^ (-(2 * θ)⁻¹) * mcleanNormFactor θ 2 ^ θ⁻¹ =
      (Real.sin (Real.pi * θ) / (Real.pi * θ)) ^ (1 / (2 * θ)) := by
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0) (by nlinarith [Real.pi_pos])
  rw [mcleanNormFactor_two_eq hθ0 hθ1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), one_div,
    show (1 / 2 : ℝ) * θ⁻¹ = (2 * θ)⁻¹ by ring, ← Real.mul_rpow two_pos.le (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp [hθ0.ne', Real.pi_ne_zero]
  ring

/-- At `θ = 1 / 2`, the `q = 2` McLean constant `(sin(π θ) / (π θ))^{1/(2θ)}` simplifies to
`2 / π`. -/
theorem mcleanBigCConst_two_half_eq :
    (Real.sin (Real.pi * (1 / 2)) / (Real.pi * (1 / 2))) ^ (1 / (2 * (1 / 2 : ℝ))) =
      2 / Real.pi := by
  rw [mul_one_div, Real.sin_pi_div_two]
  norm_num [div_div_eq_mul_div]

end Papers.arxiv_2405_09775
