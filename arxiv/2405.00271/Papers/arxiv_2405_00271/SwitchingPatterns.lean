module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, "Exact solution of the
   propagation of ON-OFF signals by dispersive waves", arXiv:2405.00271,
   https://arxiv.org/abs/2405.00271v1, DOI: https://doi.org/10.1088/1402-4896/ad478b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00271.QuadraticWave

import PaperLib.Analysis.SpecialFunctions.FresnelSineTransform

/-!
# ON-to-OFF and Finite-Cycle Switching Patterns for Dispersive Waves

Formalization with standard Lean axioms of Sections 6 and 7 of Ken Yamamoto, *Exact solution of
the propagation of ON--OFF signals by dispersive waves*, Physica Scripta 99, 065234 (2024),
`arXiv:2405.00271v1` (`manuscript.tex`, lines 471--611).

## Main declarations

* `onToOffWave`, `onToOffWave_def`,
  `onToOffWave_zero_right`, `hasDerivAt_onToOffWave_time_zero`,
  `deriv_onToOffWave_time_zero`, `onToOffWave_zero_left`,
  `onToOffWave_generalWave_of_nonneg`:
  general ON-to-OFF wave construction
  $A \sin(\Omega t - K x) - u_{\mathrm{OFF}\to\mathrm{ON}}(x, t)$, initial and boundary
  identities at $t = 0$ and $x = 0$, and Cauchy principal-value formula for $t \ge 0$.
* `onToOffNondispersiveWave`, `onToOffNondispersiveWave_def`,
  `onToOffNondispersiveWave_eq_sign`, `onToOffNondispersiveWave_eq_ite`:
  nondispersive ON-to-OFF wave profile for $\omega(k) = c k$ in both `Real.sign` and piecewise
  sharp-front forms.
* `onToOffQuadraticWave`, `onToOffQuadraticWave_def`,
  `onToOffQuadraticWave_eq_explicit`, `onToOffQuadraticWave_pde`,
  `onToOffQuadraticWave_eulerBernoulli`, `tendsto_onToOffQuadraticWave_atTop`:
  closed-form Euler--Fresnel ON-to-OFF solution for $\omega(k) = D k^2$, fourth-order
  Euler--Bernoulli beam PDE for $t > 0$, and large-time decay $u(x, t) \to 0$ as $t \to +\infty$.
* `approxEnvelopeOnToOff`, `approxEnvelopeOnToOff_def`,
  `approxEnvelopeOnToOff_groupVelocity_ray`,
  `hasDerivAt_onToOffQuadraticWave_space_zero`,
  `deriv_onToOffQuadraticWave_space_zero`,
  `onToOffQuadraticWave_space_deriv_zero_asymptotic`,
  `tendsto_deriv_onToOffQuadraticWave_space_zero_atTop`:
  approximate ON-to-OFF envelope taking value $A / 2$ along $x = 2 D K t$, exact boundary slope
  $\partial_x u(0, t)$, explicit $O(t^{-3/2})$ asymptotic expansion around $-A / \sqrt{2 \pi D t}$,
  and convergence $\partial_x u(0, t) \to 0$ as $t \to +\infty$.
* `oscillationPeriod`, `oscillationPeriod_def`,
  `finiteCycleSource`, `finiteCycleSource_def`,
  `finiteCycleWave`, `finiteCycleWave_def`,
  `finiteCycleWave_zero_left`, `finiteCycleWave_zero_right`,
  `hasDerivAt_finiteCycleWave_time_zero`, `deriv_finiteCycleWave_time_zero`:
  finite-$n$-cycle source waveform of period $T = 2 \pi / \Omega$, linear superposition
  $u_n(x, t) = u_\infty(x, t) - u_\infty(x, t - n T)$, exact boundary matching at $x = 0$, and
  quiescent initial conditions at $t = 0$ for $n \ge 1$.
* `finiteCycleNondispersiveWave`, `finiteCycleNondispersiveWave_def`,
  `finiteCycleNondispersiveWave_eq_ite`, `finiteCycleNondispersiveWave_eq_dalembert`,
  `finiteCycleQuadraticWave`, `finiteCycleQuadraticWave_def`,
  `finiteCycleQuadraticWave_pde`, `finiteCycleQuadraticWave_eulerBernoulli`:
  nondispersive $n$-cycle d'Alembert traveling-packet solution and quadratic dispersive
  Euler--Bernoulli beam solution away from the switching instants $t = 0$ and $t = n T$.

## Source correspondence

* `manuscript.tex` (`arXiv:2405.00271v1`):
  - Section 6 (lines 471--562):
    - Line 483: `onToOffWave`, `onToOffWave_def`.
    - Lines 475--477: `onToOffWave_zero_right`,
      `hasDerivAt_onToOffWave_time_zero`, `deriv_onToOffWave_time_zero`,
      `onToOffWave_zero_left`.
    - Line 481: `onToOffWave_generalWave_of_nonneg`.
    - Lines 486--492: `onToOffNondispersiveWave`,
      `onToOffNondispersiveWave_def`, `onToOffNondispersiveWave_eq_sign`,
      `onToOffNondispersiveWave_eq_ite`.
    - `\label{eq:solution_Dk2_ONtoOFF}` (lines 513--520):
      `onToOffQuadraticWave`, `onToOffQuadraticWave_def`,
      `onToOffQuadraticWave_eq_explicit`, `onToOffQuadraticWave_pde`,
      `onToOffQuadraticWave_eulerBernoulli`.
    - Line 523: `tendsto_onToOffQuadraticWave_atTop`.
    - `\label{eq:approximate_envelope_ONtoOFF}` (lines 530--535):
      `approxEnvelopeOnToOff`, `approxEnvelopeOnToOff_def`,
      `approxEnvelopeOnToOff_groupVelocity_ray`.
    - Lines 539--546: `hasDerivAt_onToOffQuadraticWave_space_zero`,
      `deriv_onToOffQuadraticWave_space_zero`,
      `onToOffQuadraticWave_space_deriv_zero_asymptotic`,
      `tendsto_deriv_onToOffQuadraticWave_space_zero_atTop`.
  - Section 7 (`\label{sec7}`, lines 564--611):
    - Line 568: `oscillationPeriod`, `oscillationPeriod_def`,
      `oscillationPeriod_pos`, `mul_oscillationPeriod`.
    - `\label{eq:u_n0}` (lines 570--576): `finiteCycleSource`,
      `finiteCycleSource_def`.
    - Lines 588--591: `finiteCycleWave`, `finiteCycleWave_def`,
      `finiteCycleWave_zero_left`, `finiteCycleWave_zero_right`,
      `hasDerivAt_finiteCycleWave_time_zero`, `deriv_finiteCycleWave_time_zero`.
    - Line 609: `finiteCycleNondispersiveWave`,
      `finiteCycleNondispersiveWave_def`, `finiteCycleNondispersiveWave_eq_ite`,
      `finiteCycleNondispersiveWave_eq_dalembert`.
    - Line 593 & `\eqref{eq:EulerBernoulli}`: `finiteCycleQuadraticWave`,
      `finiteCycleQuadraticWave_def`, `finiteCycleQuadraticWave_pde`,
      `finiteCycleQuadraticWave_eulerBernoulli`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2405_00271

/-! ### Section 6: Switching from the ON to the OFF State -/

/-- Wave field `u(x, t) = A sin(Ω t - K x) - uOffOn(x, t)` corresponding to switching a harmonic
source off at `t = 0`, obtained by subtracting the OFF-to-ON solution `uOffOn` from the steady
carrier wave `A sin(Ω t - K x)`. -/
def onToOffWave (uOffOn : ℝ → ℝ → ℝ) (A Ω K x t : ℝ) : ℝ :=
  A * Real.sin (Ω * t - K * x) - uOffOn x t

/-- Defining formula for `onToOffWave`. -/
theorem onToOffWave_def (uOffOn : ℝ → ℝ → ℝ) (A Ω K x t : ℝ) :
    onToOffWave uOffOn A Ω K x t = A * Real.sin (Ω * t - K * x) - uOffOn x t := by rfl

/-- Initial displacement condition at `t = 0` for ON-to-OFF switching: if `uOffOn x 0 = 0`, then
`onToOffWave uOffOn A Ω K x 0 = -A * sin(K x)`. -/
theorem onToOffWave_zero_right {uOffOn : ℝ → ℝ → ℝ} {x : ℝ} (h0 : uOffOn x 0 = 0)
    (A Ω K : ℝ) :
    onToOffWave uOffOn A Ω K x 0 = -A * Real.sin (K * x) := by
  rw [onToOffWave_def, h0, mul_zero, zero_sub, Real.sin_neg]
  ring

/-- Initial velocity condition at `t = 0` for ON-to-OFF switching: if
`HasDerivAt (fun t ↦ uOffOn x t) 0 0`, then
`HasDerivAt (fun t ↦ onToOffWave uOffOn A Ω K x t) (A * Ω * cos(K x)) 0`. -/
theorem hasDerivAt_onToOffWave_time_zero {uOffOn : ℝ → ℝ → ℝ} {x : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ uOffOn x t) 0 0) (A Ω K : ℝ) :
    HasDerivAt (fun t : ℝ ↦ onToOffWave uOffOn A Ω K x t) (A * Ω * Real.cos (K * x)) 0 := by
  have hsin : HasDerivAt (fun t : ℝ ↦ A * Real.sin (Ω * t - K * x))
      (A * (Real.cos (Ω * 0 - K * x) * Ω)) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul Ω).sub_const (K * x)).sin).const_mul A
  refine (hsin.sub hd).congr_deriv ?_
  rw [mul_zero, zero_sub, Real.cos_neg]
  ring

/-- `deriv` form of the initial velocity condition at `t = 0` for ON-to-OFF switching. -/
theorem deriv_onToOffWave_time_zero {uOffOn : ℝ → ℝ → ℝ} {x : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ uOffOn x t) 0 0) (A Ω K : ℝ) :
    deriv (fun t : ℝ ↦ onToOffWave uOffOn A Ω K x t) 0 = A * Ω * Real.cos (K * x) :=
  (hasDerivAt_onToOffWave_time_zero hd A Ω K).deriv

/-- Source boundary condition at `x = 0` for ON-to-OFF switching: if `uOffOn 0 t = A * sin(Ω t)`,
then `onToOffWave uOffOn A Ω K 0 t = 0`. -/
theorem onToOffWave_zero_left {uOffOn : ℝ → ℝ → ℝ} {A Ω t : ℝ}
    (h0 : uOffOn 0 t = A * Real.sin (Ω * t)) (K : ℝ) :
    onToOffWave uOffOn A Ω K 0 t = 0 := by
  rw [onToOffWave_def, h0, mul_zero, sub_zero, sub_self]

/-- General Cauchy principal-value representation of `onToOffWave (generalWave ω A Ω K)` for
`0 ≤ t`. -/
theorem onToOffWave_generalWave_of_nonneg (ω : ℝ → ℝ) (A Ω K x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    onToOffWave (generalWave ω A Ω K) A Ω K x t =
      A / 2 * Real.sin (Ω * t - K * x) - A / 2 * Real.sin (Ω * t + K * x) +
        A / π * Ω *
          MeasureTheory.improperCauchyPV
            (fun k : ℝ ↦
              k / (k ^ 2 - K ^ 2) * (1 / ω k) *
                (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)))
            K := by
  rw [onToOffWave_def, generalWave_of_nonneg ω A Ω K x ht]
  ring

/-! #### Nondispersive ON-to-OFF Wave ($\omega(k) = c k$) -/

/-- Exact ON-to-OFF wave solution for the nondispersive dispersion relation $\omega(k) = c k$. -/
def onToOffNondispersiveWave (A c Ω K x t : ℝ) : ℝ :=
  onToOffWave (nondispersiveWave A c Ω K) A Ω K x t

/-- Defining formula for `onToOffNondispersiveWave`. -/
theorem onToOffNondispersiveWave_def (A c Ω K x t : ℝ) :
    onToOffNondispersiveWave A c Ω K x t =
      onToOffWave (nondispersiveWave A c Ω K) A Ω K x t := by rfl

/-- Piecewise sharp-front representation of `onToOffNondispersiveWave` for `0 ≤ t` and `Ω = c * K`:
the wave equals `A * sin(Ω t - K x)` ahead of the receding front (`c * t ≤ x`) and `0` behind it
(`x < c * t`). -/
theorem onToOffNondispersiveWave_eq_ite (A c : ℝ) {Ω K : ℝ} (hΩ : Ω = c * K) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    onToOffNondispersiveWave A c Ω K x t =
      if c * t ≤ x then A * Real.sin (Ω * t - K * x) else 0 := by
  rw [onToOffNondispersiveWave_def, onToOffWave_def, nondispersiveWave_eq_ite A c hΩ x ht]
  rcases lt_trichotomy x (c * t) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, ite_eq_right (not_le.mpr hlt), sub_self]
  · rw [ite_eq_left le_rfl, hΩ, show c * K * t - K * (c * t) = 0 by ring,
      Real.sin_zero, mul_zero, sub_zero]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hgt.le, sub_zero]

/-- `Real.sign` representation of `onToOffNondispersiveWave` for `0 ≤ t` and `Ω = c * K`. -/
theorem onToOffNondispersiveWave_eq_sign (A c : ℝ) {Ω K : ℝ} (hΩ : Ω = c * K) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    onToOffNondispersiveWave A c Ω K x t =
      A / 2 * (1 - Real.sign (c * t - x)) * Real.sin (Ω * t - K * x) := by
  rw [onToOffNondispersiveWave_eq_ite A c hΩ x ht]
  rcases lt_trichotomy x (c * t) with hlt | rfl | hgt
  · rw [ite_eq_right (not_le.mpr hlt), Real.sign_of_pos (sub_pos.mpr hlt)]
    ring
  · rw [ite_eq_left le_rfl, hΩ, show c * K * t - K * (c * t) = 0 by ring,
      Real.sin_zero, mul_zero, mul_zero]
  · rw [ite_eq_left hgt.le, Real.sign_of_neg (sub_neg.mpr hgt)]
    ring

/-! #### Quadratic Dispersive ON-to-OFF Wave ($\omega(k) = D k^2$) -/

/-- Exact closed-form ON-to-OFF wave solution for the quadratic dispersion relation
$\omega(k) = D k^2$. -/
def onToOffQuadraticWave (A D Ω K x t : ℝ) : ℝ :=
  onToOffWave (quadraticWave A D Ω K) A Ω K x t

/-- Defining formula for `onToOffQuadraticWave`. -/
theorem onToOffQuadraticWave_def (A D Ω K x t : ℝ) :
    onToOffQuadraticWave A D Ω K x t =
      onToOffWave (quadraticWave A D Ω K) A Ω K x t := by rfl

/-- Explicit Euler--Fresnel expansion of `onToOffQuadraticWave` for `0 < t`. -/
theorem onToOffQuadraticWave_eq_explicit (A D Ω K x : ℝ) {t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    let zZero := x / s
    onToOffQuadraticWave A D Ω K x t =
      A / 2 * (1 - Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) -
        A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) -
        A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) +
        A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) -
        A * (Real.fresnelC zZero - Real.fresnelS zZero) := by
  dsimp only
  rw [onToOffQuadraticWave_def, onToOffWave_def, quadraticWave_of_pos ht]
  dsimp only
  ring

private lemma contDiffAt_quadraticWave_time {D : ℝ} (hD : 0 < D) (A Ω K x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun τ : ℝ ↦ quadraticWave A D Ω K x τ) t := by
  let g : ℝ → ℝ := fun τ ↦
    let s := √(2 * π * D * τ)
    let zMinus := (2 * D * K * τ - x) / s
    let zPlus := (2 * D * K * τ + x) / s
    let zZero := x / s
    A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * τ - K * x) +
      A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * τ - K * x) +
      A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * τ + K * x) -
      A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * τ + K * x) +
      A * (Real.fresnelC zZero - Real.fresnelS zZero)
  have hs_ne : 2 * π * D * t ≠ 0 := by positivity
  have hs_cd : ContDiffAt ℝ 2 (fun τ : ℝ ↦ √(2 * π * D * τ)) t :=
    ContDiffAt.sqrt (by fun_prop) hs_ne
  have hs_pos_ne : √(2 * π * D * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hzm : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (2 * D * K * τ - x) / √(2 * π * D * τ)) t :=
    ContDiffAt.div (by fun_prop) hs_cd hs_pos_ne
  have hzp : ContDiffAt ℝ 2 (fun τ : ℝ ↦ (2 * D * K * τ + x) / √(2 * π * D * τ)) t :=
    ContDiffAt.div (by fun_prop) hs_cd hs_pos_ne
  have hz0 : ContDiffAt ℝ 2 (fun τ : ℝ ↦ x / √(2 * π * D * τ)) t :=
    ContDiffAt.div contDiffAt_const hs_cd hs_pos_ne
  have h2top : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCm : ContDiffAt ℝ 2
      (fun τ : ℝ ↦ Real.fresnelC ((2 * D * K * τ - x) / √(2 * π * D * τ))) t :=
    (Real.contDiff_fresnelC.contDiffAt.of_le h2top).comp t hzm
  have hSm : ContDiffAt ℝ 2
      (fun τ : ℝ ↦ Real.fresnelS ((2 * D * K * τ - x) / √(2 * π * D * τ))) t :=
    (Real.contDiff_fresnelS.contDiffAt.of_le h2top).comp t hzm
  have hCp : ContDiffAt ℝ 2
      (fun τ : ℝ ↦ Real.fresnelC ((2 * D * K * τ + x) / √(2 * π * D * τ))) t :=
    (Real.contDiff_fresnelC.contDiffAt.of_le h2top).comp t hzp
  have hSp : ContDiffAt ℝ 2
      (fun τ : ℝ ↦ Real.fresnelS ((2 * D * K * τ + x) / √(2 * π * D * τ))) t :=
    (Real.contDiff_fresnelS.contDiffAt.of_le h2top).comp t hzp
  have hC0 : ContDiffAt ℝ 2 (fun τ : ℝ ↦ Real.fresnelC (x / √(2 * π * D * τ))) t :=
    (Real.contDiff_fresnelC.contDiffAt.of_le h2top).comp t hz0
  have hS0 : ContDiffAt ℝ 2 (fun τ : ℝ ↦ Real.fresnelS (x / √(2 * π * D * τ))) t :=
    (Real.contDiff_fresnelS.contDiffAt.of_le h2top).comp t hz0
  have hg_cd : ContDiffAt ℝ 2 g t := by
    dsimp only [g]
    fun_prop
  refine hg_cd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact quadraticWave_of_pos hτ

private lemma contDiff_quadraticWave_space (A D Ω K : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 4 (fun y : ℝ ↦ quadraticWave A D Ω K y t) := by
  have hfn : (fun y : ℝ ↦ quadraticWave A D Ω K y t) = fun y : ℝ ↦
      let s := √(2 * π * D * t)
      let zMinus := (2 * D * K * t - y) / s
      let zPlus := (2 * D * K * t + y) / s
      let zZero := y / s
      A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * y) +
        A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * y) +
        A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * y) -
        A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * y) +
        A * (Real.fresnelC zZero - Real.fresnelS zZero) :=
    funext fun _ ↦ quadraticWave_of_pos ht
  rw [hfn]
  dsimp only
  have h4top : (4 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hCm : ContDiff ℝ 4 (fun y : ℝ ↦ Real.fresnelC ((2 * D * K * t - y) / √(2 * π * D * t))) :=
    (Real.contDiff_fresnelC.of_le h4top).comp (by fun_prop)
  have hSm : ContDiff ℝ 4 (fun y : ℝ ↦ Real.fresnelS ((2 * D * K * t - y) / √(2 * π * D * t))) :=
    (Real.contDiff_fresnelS.of_le h4top).comp (by fun_prop)
  have hCp : ContDiff ℝ 4 (fun y : ℝ ↦ Real.fresnelC ((2 * D * K * t + y) / √(2 * π * D * t))) :=
    (Real.contDiff_fresnelC.of_le h4top).comp (by fun_prop)
  have hSp : ContDiff ℝ 4 (fun y : ℝ ↦ Real.fresnelS ((2 * D * K * t + y) / √(2 * π * D * t))) :=
    (Real.contDiff_fresnelS.of_le h4top).comp (by fun_prop)
  have hC0 : ContDiff ℝ 4 (fun y : ℝ ↦ Real.fresnelC (y / √(2 * π * D * t))) :=
    (Real.contDiff_fresnelC.of_le h4top).comp (by fun_prop)
  have hS0 : ContDiff ℝ 4 (fun y : ℝ ↦ Real.fresnelS (y / √(2 * π * D * t))) :=
    (Real.contDiff_fresnelS.of_le h4top).comp (by fun_prop)
  fun_prop

private lemma iteratedDeriv_two_sin_carrier (A Ω K x t : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦ A * Real.sin (Ω * τ - K * x)) t =
      -Ω ^ 2 * (A * Real.sin (Ω * t - K * x)) := by
  have hd1 : deriv (fun τ : ℝ ↦ A * Real.sin (Ω * τ - K * x)) =
      fun τ : ℝ ↦ A * Ω * Real.cos (Ω * τ - K * x) := funext fun τ ↦
    (((((hasDerivAt_id' τ).const_mul Ω).sub_const (K * x)).sin).const_mul A).congr_deriv
      (by ring) |>.deriv
  have hd2 : HasDerivAt (fun τ : ℝ ↦ A * Ω * Real.cos (Ω * τ - K * x))
      (-Ω ^ 2 * (A * Real.sin (Ω * t - K * x))) t :=
    (((((hasDerivAt_id' t).const_mul Ω).sub_const (K * x)).cos).const_mul (A * Ω)).congr_deriv
      (by ring)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1]
  exact hd2.deriv

private lemma iteratedDeriv_four_sin_carrier (A Ω K x t : ℝ) :
    iteratedDeriv 4 (fun y : ℝ ↦ A * Real.sin (Ω * t - K * y)) x =
      K ^ 4 * (A * Real.sin (Ω * t - K * x)) := by
  have hd1 : deriv (fun y : ℝ ↦ A * Real.sin (Ω * t - K * y)) =
      fun y : ℝ ↦ -A * K * Real.cos (Ω * t - K * y) := funext fun y ↦
    (((((hasDerivAt_id' y).const_mul K).const_sub (Ω * t)).sin).const_mul A).congr_deriv
      (by ring) |>.deriv
  have hd2 : deriv (fun y : ℝ ↦ -A * K * Real.cos (Ω * t - K * y)) =
      fun y : ℝ ↦ -A * K ^ 2 * Real.sin (Ω * t - K * y) := funext fun y ↦
    (((((hasDerivAt_id' y).const_mul K).const_sub (Ω * t)).cos).const_mul (-A * K)).congr_deriv
      (by ring) |>.deriv
  have hd3 : deriv (fun y : ℝ ↦ -A * K ^ 2 * Real.sin (Ω * t - K * y)) =
      fun y : ℝ ↦ A * K ^ 3 * Real.cos (Ω * t - K * y) := funext fun y ↦
    (((((hasDerivAt_id' y).const_mul K).const_sub (Ω * t)).sin).const_mul (-A * K ^ 2)).congr_deriv
      (by ring) |>.deriv
  have hd4 : HasDerivAt (fun y : ℝ ↦ A * K ^ 3 * Real.cos (Ω * t - K * y))
      (K ^ 4 * (A * Real.sin (Ω * t - K * x))) x :=
    (((((hasDerivAt_id' x).const_mul K).const_sub (Ω * t)).cos).const_mul (A * K ^ 3)).congr_deriv
      (by ring)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2, hd3]
  exact hd4.deriv

/-- Fourth-order dispersive PDE $\partial_t^2 u = -D^2 \partial_x^4 u$ for `onToOffQuadraticWave`
when `0 < D`, `Ω = D * K ^ 2`, and `0 < t`. -/
theorem onToOffQuadraticWave_pde {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun τ : ℝ ↦ onToOffQuadraticWave A D Ω K x τ) t =
      -D ^ 2 * iteratedDeriv 4 (fun y : ℝ ↦ onToOffQuadraticWave A D Ω K y t) x := by
  have hfn_t : (fun τ : ℝ ↦ onToOffQuadraticWave A D Ω K x τ) =
      (fun τ : ℝ ↦ A * Real.sin (Ω * τ - K * x)) -
        (fun τ : ℝ ↦ quadraticWave A D Ω K x τ) := rfl
  have hfn_x : (fun y : ℝ ↦ onToOffQuadraticWave A D Ω K y t) =
      (fun y : ℝ ↦ A * Real.sin (Ω * t - K * y)) -
        (fun y : ℝ ↦ quadraticWave A D Ω K y t) := rfl
  rw [hfn_t, hfn_x,
    iteratedDeriv_sub (by fun_prop) (contDiffAt_quadraticWave_time hD A Ω K x ht),
    iteratedDeriv_sub (by fun_prop) (contDiff_quadraticWave_space A D Ω K ht).contDiffAt,
    iteratedDeriv_two_sin_carrier, iteratedDeriv_four_sin_carrier,
    quadraticWave_pde hD hΩ A x ht, hΩ]
  ring

/-- Uniform Euler--Bernoulli beam PDE $\mu \partial_t^2 u = -EI \partial_x^4 u$ for
`onToOffQuadraticWave` when `0 < D`, `μ ≠ 0`, `D ^ 2 = EI / μ`, `Ω = D * K ^ 2`, and `0 < t`. -/
theorem onToOffQuadraticWave_eulerBernoulli {D K Ω μ EI : ℝ} (hD : 0 < D) (hμ : μ ≠ 0)
    (hDEI : D ^ 2 = EI / μ) (hΩ : Ω = D * K ^ 2) (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    μ * iteratedDeriv 2 (fun τ : ℝ ↦ onToOffQuadraticWave A D Ω K x τ) t =
      -EI * iteratedDeriv 4 (fun y : ℝ ↦ onToOffQuadraticWave A D Ω K y t) x := by
  rw [onToOffQuadraticWave_pde hD hΩ A x ht, hDEI]
  field_simp [hμ]

/-- Large-time convergence to the complete OFF state at any fixed position `x`:
`onToOffQuadraticWave A D Ω K x t → 0` as `t → +∞` for `0 < D` and `0 < K`. -/
theorem tendsto_onToOffQuadraticWave_atTop {D K : ℝ} (hD : 0 < D) (hK : 0 < K) (A Ω x : ℝ) :
    Tendsto (fun t : ℝ ↦ onToOffQuadraticWave A D Ω K x t) atTop (𝓝 0) := by
  have hlim := (tendsto_quadraticWave_sub_sin_atTop hD hK A Ω x).neg
  rw [neg_zero] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [onToOffQuadraticWave_def, onToOffWave_def]
  ring

/-! #### Approximate ON-to-OFF Envelope and Boundary Slope at $x = 0$ -/

/-- Approximate envelope $\tilde{A}(x, t)$ near the group-velocity front $x = 2 D K t$ for
ON-to-OFF switching under $\omega(k) = D k^2$. -/
def approxEnvelopeOnToOff (A D K x t : ℝ) : ℝ :=
  let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
  A / √2 * √((Real.fresnelC zMinus - 1 / 2) ^ 2 + (Real.fresnelS zMinus - 1 / 2) ^ 2)

/-- Defining formula for `approxEnvelopeOnToOff`. -/
theorem approxEnvelopeOnToOff_def (A D K x t : ℝ) :
    approxEnvelopeOnToOff A D K x t =
      let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
      A / √2 *
        √((Real.fresnelC zMinus - 1 / 2) ^ 2 + (Real.fresnelS zMinus - 1 / 2) ^ 2) := by rfl

/-- Along the group-velocity ray $x = 2 D K t$, the approximate ON-to-OFF envelope takes the
midpoint amplitude `A / 2`. -/
theorem approxEnvelopeOnToOff_groupVelocity_ray (A D K t : ℝ) :
    approxEnvelopeOnToOff A D K (2 * D * K * t) t = A / 2 := by
  rw [approxEnvelopeOnToOff_def]
  dsimp only
  rw [sub_self, zero_div, fresnelC_zero, fresnelS_zero]
  have hsq : (0 - 1 / 2 : ℝ) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2 = (1 / √2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2]
  rw [Real.sq_sqrt (by norm_num)]

private lemma two_mul_group_front_div_sqrt_eq {D K Ω t : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (ht : 0 < t) :
    (2 * D * K * t - 0) / √(2 * π * D * t) = √(2 * Ω * t / π) ∧
      (2 * D * K * t + 0) / √(2 * π * D * t) = √(2 * Ω * t / π) := by
  have hlhs_nonneg : 0 ≤ (2 * D * K * t) / √(2 * π * D * t) := by positivity
  have hsq : ((2 * D * K * t) / √(2 * π * D * t)) ^ 2 = 2 * Ω * t / π := by
    rw [div_pow, Real.sq_sqrt (by positivity), hΩ]
    field_simp [Real.pi_ne_zero, hD.ne', ht.ne']
  have heq : (2 * D * K * t) / √(2 * π * D * t) = √(2 * Ω * t / π) := by
    rw [← hsq, Real.sqrt_sq hlhs_nonneg]
  exact ⟨by simpa only [sub_zero] using heq, by simpa only [add_zero] using heq⟩

/-- Exact spatial slope $\partial_x u(0, t)$ of `onToOffQuadraticWave` at the wave source $x = 0$
for `0 < D`, `0 < K`, `Ω = D * K ^ 2`, and `0 < t`. -/
theorem hasDerivAt_onToOffQuadraticWave_space_zero {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t)
      (-A * K *
        ((1 - Real.fresnelC (√(2 * Ω * t / π)) - Real.fresnelS (√(2 * Ω * t / π))) *
            Real.cos (Ω * t) +
          (Real.fresnelC (√(2 * Ω * t / π)) - Real.fresnelS (√(2 * Ω * t / π))) *
            Real.sin (Ω * t))) 0 := by
  have hsin : HasDerivAt (fun x : ℝ ↦ A * Real.sin (Ω * t - K * x))
      (-A * K * Real.cos (Ω * t)) 0 := by
    refine (((((hasDerivAt_id' (0 : ℝ)).const_mul K).const_sub (Ω * t)).sin).const_mul
      A).congr_deriv ?_
    rw [mul_zero, sub_zero]
    ring
  have hquad := hasDerivAt_quadraticWave_space hD hΩ A 0 ht
  dsimp only at hquad
  obtain ⟨hzm, hzp⟩ := two_mul_group_front_div_sqrt_eq hD hK hΩ ht
  rw [hzm, hzp, mul_zero, sub_zero, add_zero] at hquad
  refine (hsin.sub hquad).congr_deriv ?_
  ring

/-- `deriv` form of the spatial slope of `onToOffQuadraticWave` at `x = 0`. -/
theorem deriv_onToOffQuadraticWave_space_zero {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t) 0 =
      -A * K *
        ((1 - Real.fresnelC (√(2 * Ω * t / π)) - Real.fresnelS (√(2 * Ω * t / π))) *
            Real.cos (Ω * t) +
          (Real.fresnelC (√(2 * Ω * t / π)) - Real.fresnelS (√(2 * Ω * t / π))) *
            Real.sin (Ω * t)) :=
  (hasDerivAt_onToOffQuadraticWave_space_zero hD hK hΩ A ht).deriv

/-- Quantitative $O(t^{-3/2})$ large-time asymptotic bound for the spatial slope at $x = 0$:
`∂_x u(0, t) = -A / √(2 * π * D * t) + O(t ^ (-3 / 2))`. -/
theorem onToOffQuadraticWave_space_deriv_zero_asymptotic {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    |deriv (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t) 0 -
        (-A / √(2 * π * D * t))| ≤
      4 * |A| / (Ω * t * √(2 * π * D * t)) := by
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  set z : ℝ := √(2 * Ω * t / π)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hz_sq : z ^ 2 = 2 * Ω * t / π := Real.sq_sqrt (by positivity)
  have hphase : π / 2 * z ^ 2 = Ω * t := by
    rw [hz_sq]
    field_simp [Real.pi_ne_zero]
  have hpiz : π * z = K * √(2 * π * D * t) := by
    have hnonneg_l : 0 ≤ π * z := by positivity
    have hnonneg_r : 0 ≤ K * √(2 * π * D * t) := by positivity
    rw [← Real.sqrt_sq hnonneg_l, ← Real.sqrt_sq hnonneg_r]
    congr 1
    rw [mul_pow, hz_sq, mul_pow, Real.sq_sqrt (by positivity), hΩ]
    field_simp [Real.pi_ne_zero]
  have hpiz3 : π ^ 2 * z ^ 3 = 2 * K * Ω * t * √(2 * π * D * t) := by
    calc
      π ^ 2 * z ^ 3 = (π * z ^ 2) * (π * z) := by ring
      _ = (2 * Ω * t) * (K * √(2 * π * D * t)) := by
          rw [hz_sq, hpiz]
          field_simp [Real.pi_ne_zero]
      _ = 2 * K * Ω * t * √(2 * π * D * t) := by ring
  set rC : ℝ := Real.fresnelC z - (1 / 2 + Real.sin (Ω * t) / (π * z))
  set rS : ℝ := Real.fresnelS z - (1 / 2 - Real.cos (Ω * t) / (π * z))
  have hrC_le : |rC| ≤ 2 / (π ^ 2 * z ^ 3) := by
    simpa only [rC, hphase] using Real.abs_fresnelC_sub_asymptotic_le hz_pos
  have hrS_le : |rS| ≤ 2 / (π ^ 2 * z ^ 3) := by
    simpa only [rS, hphase] using Real.abs_fresnelS_sub_asymptotic_le hz_pos
  have hlead : -A * K * (1 / (π * z)) = -A / √(2 * π * D * t) := by
    have hs_ne : √(2 * π * D * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hpiz]
    field_simp [hK.ne', hs_ne]
  have htrig :
      (1 - Real.fresnelC z - Real.fresnelS z) * Real.cos (Ω * t) +
          (Real.fresnelC z - Real.fresnelS z) * Real.sin (Ω * t) -
        1 / (π * z) =
      -(rC + rS) * Real.cos (Ω * t) + (rC - rS) * Real.sin (Ω * t) := by
    have hC_eq : Real.fresnelC z = 1 / 2 + Real.sin (Ω * t) / (π * z) + rC := by
      dsimp only [rC]; ring
    have hS_eq : Real.fresnelS z = 1 / 2 - Real.cos (Ω * t) / (π * z) + rS := by
      dsimp only [rS]; ring
    rw [hC_eq, hS_eq]
    have hpyth := Real.sin_sq_add_cos_sq (Ω * t)
    have hne : π * z ≠ 0 := by positivity
    field_simp [hne]
    linarith [hpyth]
  rw [deriv_onToOffQuadraticWave_space_zero hD hK hΩ A ht, ← hlead]
  have hfac :
      -A * K *
          ((1 - Real.fresnelC z - Real.fresnelS z) * Real.cos (Ω * t) +
            (Real.fresnelC z - Real.fresnelS z) * Real.sin (Ω * t)) -
        -A * K * (1 / (π * z)) =
      (-A * K) * (-(rC + rS) * Real.cos (Ω * t) + (rC - rS) * Real.sin (Ω * t)) := by
    linear_combination (-A * K) * htrig
  rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos hK]
  have hrem_trig :
      |-(rC + rS) * Real.cos (Ω * t) + (rC - rS) * Real.sin (Ω * t)| ≤ 8 / (π ^ 2 * z ^ 3) := by
    have h8 : (8 : ℝ) / (π ^ 2 * z ^ 3) = 4 * (2 / (π ^ 2 * z ^ 3)) := by ring
    calc
      |-(rC + rS) * Real.cos (Ω * t) + (rC - rS) * Real.sin (Ω * t)|
          ≤ |-(rC + rS) * Real.cos (Ω * t)| + |(rC - rS) * Real.sin (Ω * t)| := abs_add_le _ _
      _ = |rC + rS| * |Real.cos (Ω * t)| + |rC - rS| * |Real.sin (Ω * t)| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ |rC + rS| * 1 + |rC - rS| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ ≤ (|rC| + |rS|) + (|rC| + |rS|) := by
          rw [mul_one, mul_one]
          exact add_le_add (abs_add_le rC rS) (abs_sub rC rS)
      _ ≤ 8 / (π ^ 2 * z ^ 3) := by linarith [h8]
  calc
    |A| * K * |-(rC + rS) * Real.cos (Ω * t) + (rC - rS) * Real.sin (Ω * t)|
        ≤ |A| * K * (8 / (π ^ 2 * z ^ 3)) := by gcongr
    _ = 4 * |A| / (Ω * t * √(2 * π * D * t)) := by
        rw [hpiz3]
        have hs_ne : √(2 * π * D * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hK.ne', hΩ_pos.ne', ht.ne', hs_ne]
        ring

/-- Convergence of the spatial slope at the boundary $x = 0$ to `0` as `t → +∞` for
`0 < D`, `0 < K`, and `Ω = D * K ^ 2`. -/
theorem tendsto_deriv_onToOffQuadraticWave_space_zero_atTop {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) :
    Tendsto (fun t : ℝ ↦ deriv (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t) 0)
      atTop (𝓝 0) := by
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun t ht ↦
      (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm ▸ Real.sqrt_le_sqrt ht)⟩
  have hid_top : Tendsto (fun t : ℝ ↦ t) atTop atTop := tendsto_id
  have hs_top : Tendsto (fun t : ℝ ↦ √(2 * π * D * t)) atTop atTop :=
    hsqrt_top.comp
      ((tendsto_const_nhds (x := (2 * π * D : ℝ))).pos_mul_atTop (by positivity) hid_top)
  have h1 : Tendsto (fun t : ℝ ↦ |A| / √(2 * π * D * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs_top
  have hlin_top : Tendsto (fun t : ℝ ↦ Ω * √(2 * π * D) * t) atTop atTop :=
    (tendsto_const_nhds (x := Ω * √(2 * π * D))).pos_mul_atTop (by positivity) hid_top
  have h2_dom : Tendsto (fun t : ℝ ↦ 4 * |A| / (Ω * √(2 * π * D) * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin_top
  refine squeeze_zero_norm' ?_ (by simpa using h1.add h2_dom)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht : 0 < t := zero_lt_one.trans_le ht1
  rw [Real.norm_eq_abs]
  have hasym := onToOffQuadraticWave_space_deriv_zero_asymptotic hD hK hΩ A ht
  have habs_lead : |-A / √(2 * π * D * t)| = |A| / √(2 * π * D * t) := by
    rw [abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have htri : |deriv (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t) 0| ≤
      |deriv (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t) 0 - (-A / √(2 * π * D * t))| +
        |-A / √(2 * π * D * t)| := by
    simpa using abs_add_le
      (deriv (fun x : ℝ ↦ onToOffQuadraticWave A D Ω K x t) 0 - (-A / √(2 * π * D * t)))
      (-A / √(2 * π * D * t))
  have hden_le : Ω * √(2 * π * D) * t ≤ Ω * t * √(2 * π * D * t) := by
    have hsqrt_le : √(2 * π * D) ≤ √(2 * π * D * t) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht1)
    calc
      Ω * √(2 * π * D) * t = Ω * t * √(2 * π * D) := by ring
      _ ≤ Ω * t * √(2 * π * D * t) := by gcongr
  have hrem_le : 4 * |A| / (Ω * t * √(2 * π * D * t)) ≤
      4 * |A| / (Ω * √(2 * π * D) * t) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  linarith

/-! ### Section 7: Higher-Complexity ON--OFF Switching -/

/-- Oscillation period $T = 2 \pi / \Omega$ of a harmonic wave source with angular frequency
$\Omega$. -/
def oscillationPeriod (Ω : ℝ) : ℝ :=
  2 * π / Ω

/-- Defining formula for `oscillationPeriod`. -/
theorem oscillationPeriod_def (Ω : ℝ) : oscillationPeriod Ω = 2 * π / Ω := by rfl

/-- Positivity of `oscillationPeriod Ω` for `0 < Ω`. -/
theorem oscillationPeriod_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < oscillationPeriod Ω :=
  div_pos (by positivity) hΩ

/-- Fundamental frequency--period relation `Ω * oscillationPeriod Ω = 2 * π` for `Ω ≠ 0`. -/
theorem mul_oscillationPeriod {Ω : ℝ} (hΩ : Ω ≠ 0) : Ω * oscillationPeriod Ω = 2 * π := by
  rw [oscillationPeriod_def, mul_div_cancel₀ _ hΩ]

/-- Finite-$n$-cycle source waveform $u_n(0, t)$ emitting `n` full cycles of `A * sin(Ω t)` on
`0 ≤ t ≤ n * T` and vanishing otherwise. -/
def finiteCycleSource (A Ω : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t ≤ n * oscillationPeriod Ω then A * Real.sin (Ω * t) else 0

/-- Defining formula for `finiteCycleSource`. -/
theorem finiteCycleSource_def (A Ω : ℝ) (n : ℕ) (t : ℝ) :
    finiteCycleSource A Ω n t =
      if t < 0 then 0 else if t ≤ n * oscillationPeriod Ω then A * Real.sin (Ω * t) else 0 := by
  rfl

/-- Finite-$n$-cycle wave solution $u_n(x, t) = u_\infty(x, t) - u_\infty(x, t - n T)$ obtained by
linear superposition of an OFF-to-ON solution at $t = 0$ and its delayed copy shifted by $n T$. -/
def finiteCycleWave (uInf : ℝ → ℝ → ℝ) (Ω : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  uInf x t - uInf x (t - n * oscillationPeriod Ω)

/-- Defining formula for `finiteCycleWave`. -/
theorem finiteCycleWave_def (uInf : ℝ → ℝ → ℝ) (Ω : ℝ) (n : ℕ) (x t : ℝ) :
    finiteCycleWave uInf Ω n x t = uInf x t - uInf x (t - n * oscillationPeriod Ω) := by rfl

/-- Boundary identity at the wave source $x = 0$: if `0 < Ω`, `uInf 0 t = 0` for `t < 0`, and
`uInf 0 t = A * sin(Ω t)` for `t ≥ 0`, then
`finiteCycleWave uInf Ω n 0 t = finiteCycleSource A Ω n t` for every `t : ℝ`. -/
theorem finiteCycleWave_zero_left {uInf : ℝ → ℝ → ℝ} {A Ω : ℝ} (hΩ : 0 < Ω) (n : ℕ)
    (hneg : ∀ t : ℝ, t < 0 → uInf 0 t = 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → uInf 0 t = A * Real.sin (Ω * t)) (t : ℝ) :
    finiteCycleWave uInf Ω n 0 t = finiteCycleSource A Ω n t := by
  have hT_nonneg : 0 ≤ (n : ℝ) * oscillationPeriod Ω :=
    mul_nonneg (Nat.cast_nonneg n) (oscillationPeriod_pos hΩ).le
  rw [finiteCycleWave_def, finiteCycleSource_def]
  rcases lt_or_ge t 0 with ht_neg | ht_nonneg
  · rw [ite_eq_left ht_neg, hneg t ht_neg, hneg (t - n * oscillationPeriod Ω) (by linarith),
      sub_zero]
  · rw [ite_eq_right (not_lt.mpr ht_nonneg), hnonneg t ht_nonneg]
    rcases lt_trichotomy t (n * oscillationPeriod Ω) with ht_lt | rfl | ht_gt
    · rw [ite_eq_left ht_lt.le, hneg (t - n * oscillationPeriod Ω) (sub_neg.mpr ht_lt), sub_zero]
    · rw [ite_eq_left le_rfl, sub_self, hnonneg 0 le_rfl, mul_zero, Real.sin_zero, mul_zero,
        sub_zero]
    · rw [ite_eq_right (not_le.mpr ht_gt), hnonneg (t - n * oscillationPeriod Ω) (by linarith)]
      have harg : Ω * (t - (n : ℝ) * oscillationPeriod Ω) = Ω * t - (n : ℝ) * (2 * π) := by
        calc
          Ω * (t - (n : ℝ) * oscillationPeriod Ω)
              = Ω * t - (n : ℝ) * (Ω * oscillationPeriod Ω) := by ring
          _ = Ω * t - (n : ℝ) * (2 * π) := by rw [mul_oscillationPeriod hΩ.ne']
      rw [harg, (Real.sin_periodic.nat_mul n).sub_eq (Ω * t), sub_self]

/-- Initial displacement condition at `t = 0` for `finiteCycleWave` when `0 < Ω` and `1 ≤ n`. -/
theorem finiteCycleWave_zero_right {uInf : ℝ → ℝ → ℝ} {Ω : ℝ} (hΩ : 0 < Ω) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (h0 : uInf x 0 = 0) (hneg : ∀ t : ℝ, t < 0 → uInf x t = 0) :
    finiteCycleWave uInf Ω n x 0 = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hshift_neg : 0 - (n : ℝ) * oscillationPeriod Ω < 0 := by
    have := mul_pos hn_pos (oscillationPeriod_pos hΩ)
    linarith
  rw [finiteCycleWave_def, h0, hneg _ hshift_neg, sub_zero]

/-- Initial velocity condition at `t = 0` for `finiteCycleWave` when `0 < Ω` and `1 ≤ n`. -/
theorem hasDerivAt_finiteCycleWave_time_zero {uInf : ℝ → ℝ → ℝ} {Ω : ℝ} (hΩ : 0 < Ω)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ uInf x t) 0 0)
    (hneg : ∀ t : ℝ, t < 0 → uInf x t = 0) :
    HasDerivAt (fun t : ℝ ↦ finiteCycleWave uInf Ω n x t) 0 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hT_pos : 0 < (n : ℝ) * oscillationPeriod Ω := mul_pos hn_pos (oscillationPeriod_pos hΩ)
  have hshift_zero : HasDerivAt (fun t : ℝ ↦ uInf x (t - (n : ℝ) * oscillationPeriod Ω)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hT_pos] with t (ht : t < (n : ℝ) * oscillationPeriod Ω)
    exact hneg _ (sub_neg.mpr ht)
  exact (hd.sub hshift_zero).congr_deriv (sub_zero 0)

/-- `deriv` form of the initial velocity condition at `t = 0` for `finiteCycleWave`. -/
theorem deriv_finiteCycleWave_time_zero {uInf : ℝ → ℝ → ℝ} {Ω : ℝ} (hΩ : 0 < Ω)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ uInf x t) 0 0)
    (hneg : ∀ t : ℝ, t < 0 → uInf x t = 0) :
    deriv (fun t : ℝ ↦ finiteCycleWave uInf Ω n x t) 0 = 0 :=
  (hasDerivAt_finiteCycleWave_time_zero hΩ hn hd hneg).deriv

/-! #### Nondispersive Finite-$n$-Cycle Wave ($\omega(k) = c k$) -/

/-- Finite-$n$-cycle wave solution for the nondispersive dispersion relation $\omega(k) = c k$. -/
def finiteCycleNondispersiveWave (A c Ω K : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  finiteCycleWave (nondispersiveWave A c Ω K) Ω n x t

/-- Defining formula for `finiteCycleNondispersiveWave`. -/
theorem finiteCycleNondispersiveWave_def (A c Ω K : ℝ) (n : ℕ) (x t : ℝ) :
    finiteCycleNondispersiveWave A c Ω K n x t =
      finiteCycleWave (nondispersiveWave A c Ω K) Ω n x t := by rfl

/-- Compactly supported $n$-cycle wave-packet representation of `finiteCycleNondispersiveWave`
for `0 < c`, `0 < Ω`, `Ω = c * K`, `0 ≤ x`, and `0 ≤ t`: the pulse equals `A * sin(Ω t - K x)` on
`c * (t - n * oscillationPeriod Ω) ≤ x ≤ c * t` and vanishes outside. -/
theorem finiteCycleNondispersiveWave_eq_ite (A : ℝ) {c Ω K : ℝ} (hc : 0 < c) (hΩ_pos : 0 < Ω)
    (hΩ : Ω = c * K) (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    finiteCycleNondispersiveWave A c Ω K n x t =
      if c * (t - n * oscillationPeriod Ω) ≤ x ∧ x ≤ c * t then
        A * Real.sin (Ω * t - K * x)
      else 0 := by
  have hT_pos : 0 < oscillationPeriod Ω := oscillationPeriod_pos hΩ_pos
  rw [finiteCycleNondispersiveWave_def, finiteCycleWave_def,
    nondispersiveWave_eq_ite A c hΩ x ht]
  rcases lt_or_ge t ((n : ℝ) * oscillationPeriod Ω) with ht_lt | ht_ge
  · have hshift_neg : t - (n : ℝ) * oscillationPeriod Ω < 0 := sub_neg.mpr ht_lt
    have hfront_neg : c * (t - (n : ℝ) * oscillationPeriod Ω) < 0 :=
      mul_neg_of_pos_of_neg hc hshift_neg
    rw [nondispersiveWave_of_neg _ _ _ _ _ hshift_neg, sub_zero]
    by_cases hxt : x ≤ c * t
    · rw [ite_eq_left hxt, ite_eq_left ⟨hfront_neg.le.trans hx, hxt⟩]
    · rw [ite_eq_right hxt, ite_eq_right (fun h ↦ hxt h.2)]
  · have hshift_nonneg : 0 ≤ t - (n : ℝ) * oscillationPeriod Ω := sub_nonneg.mpr ht_ge
    rw [nondispersiveWave_eq_ite A c hΩ x hshift_nonneg]
    have harg : Ω * (t - (n : ℝ) * oscillationPeriod Ω) - K * x =
        Ω * t - K * x - (n : ℝ) * (2 * π) := by
      calc
        Ω * (t - (n : ℝ) * oscillationPeriod Ω) - K * x
            = Ω * t - K * x - (n : ℝ) * (Ω * oscillationPeriod Ω) := by ring
        _ = Ω * t - K * x - (n : ℝ) * (2 * π) := by rw [mul_oscillationPeriod hΩ_pos.ne']
    rw [harg, (Real.sin_periodic.nat_mul n).sub_eq (Ω * t - K * x)]
    have hfront_le : c * (t - (n : ℝ) * oscillationPeriod Ω) ≤ c * t :=
      mul_le_mul_of_nonneg_left (sub_le_self t (mul_nonneg (Nat.cast_nonneg n) hT_pos.le)) hc.le
    rcases lt_trichotomy x (c * (t - (n : ℝ) * oscillationPeriod Ω)) with hlt | rfl | hgt
    · rw [ite_eq_left (hlt.le.trans hfront_le), ite_eq_left hlt.le, sub_self,
        ite_eq_right (fun h ↦ not_lt_of_ge h.1 hlt)]
    · rw [ite_eq_left hfront_le, ite_eq_left le_rfl, sub_self, ite_eq_left ⟨le_rfl, hfront_le⟩]
      have hsin0 : Ω * t - K * (c * (t - (n : ℝ) * oscillationPeriod Ω)) =
          0 + (n : ℝ) * (2 * π) := by
        calc
          Ω * t - K * (c * (t - (n : ℝ) * oscillationPeriod Ω))
              = (Ω - c * K) * t + (n : ℝ) * (c * K * oscillationPeriod Ω) := by ring
          _ = 0 + (n : ℝ) * (Ω * oscillationPeriod Ω) := by rw [hΩ]; ring
          _ = 0 + (n : ℝ) * (2 * π) := by rw [mul_oscillationPeriod hΩ_pos.ne']
      rw [hsin0, (Real.sin_periodic.nat_mul n) 0, Real.sin_zero, mul_zero]
    · by_cases hxt : x ≤ c * t
      · rw [ite_eq_left hxt, ite_eq_right (not_le.mpr hgt), sub_zero,
          ite_eq_left ⟨hgt.le, hxt⟩]
      · rw [ite_eq_right hxt, ite_eq_right (not_le.mpr hgt), sub_zero,
          ite_eq_right (fun h ↦ hxt h.2)]

/-- Single-variable d'Alembert traveling-packet representation of `finiteCycleNondispersiveWave`
as a rigid function of `x - c * t` moving with velocity `c` without distortion. -/
theorem finiteCycleNondispersiveWave_eq_dalembert (A : ℝ) {c Ω K : ℝ} (hc : 0 < c)
    (hΩ_pos : 0 < Ω) (hΩ : Ω = c * K) (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    finiteCycleNondispersiveWave A c Ω K n x t =
      if -c * ((n : ℝ) * oscillationPeriod Ω) ≤ x - c * t ∧ x - c * t ≤ 0 then
        -A * Real.sin (K * (x - c * t))
      else 0 := by
  rw [finiteCycleNondispersiveWave_eq_ite A hc hΩ_pos hΩ n hx ht]
  have hiff : c * (t - (n : ℝ) * oscillationPeriod Ω) ≤ x ∧ x ≤ c * t ↔
      -c * ((n : ℝ) * oscillationPeriod Ω) ≤ x - c * t ∧ x - c * t ≤ 0 := by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases h1 : c * (t - (n : ℝ) * oscillationPeriod Ω) ≤ x ∧ x ≤ c * t
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), hΩ,
      show c * K * t - K * x = -(K * (x - c * t)) by ring, Real.sin_neg]
    ring
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

/-! #### Quadratic Dispersive Finite-$n$-Cycle Wave ($\omega(k) = D k^2$) -/

/-- Finite-$n$-cycle wave solution for the quadratic dispersion relation $\omega(k) = D k^2$. -/
def finiteCycleQuadraticWave (A D Ω K : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  finiteCycleWave (quadraticWave A D Ω K) Ω n x t

/-- Defining formula for `finiteCycleQuadraticWave`. -/
theorem finiteCycleQuadraticWave_def (A D Ω K : ℝ) (n : ℕ) (x t : ℝ) :
    finiteCycleQuadraticWave A D Ω K n x t =
      finiteCycleWave (quadraticWave A D Ω K) Ω n x t := by rfl

private lemma iteratedDeriv_two_shift_sub (f : ℝ → ℝ) (c t : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦ f (τ - c)) t = iteratedDeriv 2 f (t - c) := by
  have hd1 : deriv (fun τ : ℝ ↦ f (τ - c)) = fun τ : ℝ ↦ deriv f (τ - c) :=
    funext fun τ ↦ deriv_comp_sub_const f c τ
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1]
  exact deriv_comp_sub_const (deriv f) c t

/-- Fourth-order dispersive PDE $\partial_t^2 u_n = -D^2 \partial_x^4 u_n$ for
`finiteCycleQuadraticWave` away from the switching instants `t = 0` and
`t = n * oscillationPeriod Ω`. -/
theorem finiteCycleQuadraticWave_pde {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (hΩ_pos : 0 < Ω) (A : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (htn : t ≠ (n : ℝ) * oscillationPeriod Ω) :
    iteratedDeriv 2 (fun τ : ℝ ↦ finiteCycleQuadraticWave A D Ω K n x τ) t =
      -D ^ 2 * iteratedDeriv 4 (fun y : ℝ ↦ finiteCycleQuadraticWave A D Ω K n y t) x := by
  set T : ℝ := (n : ℝ) * oscillationPeriod Ω
  have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg n) (oscillationPeriod_pos hΩ_pos).le
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have hev_t : (fun τ : ℝ ↦ finiteCycleQuadraticWave A D Ω K n x τ) =ᶠ[𝓝 t]
        fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with τ (hτ : τ < 0)
      rw [finiteCycleQuadraticWave_def, finiteCycleWave_def,
        quadraticWave_of_nonpos hτ.le, quadraticWave_of_nonpos (by linarith), sub_self]
    have hfn_x : (fun y : ℝ ↦ finiteCycleQuadraticWave A D Ω K n y t) = fun _ : ℝ ↦ (0 : ℝ) := by
      funext y
      rw [finiteCycleQuadraticWave_def, finiteCycleWave_def,
        quadraticWave_of_nonpos ht_neg.le, quadraticWave_of_nonpos (by linarith), sub_self]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hev_t.deriv.deriv_eq, hfn_x]
    simp
  · rcases lt_or_gt_of_ne htn with ht_lt | ht_gt
    · have hev_t : (fun τ : ℝ ↦ finiteCycleQuadraticWave A D Ω K n x τ) =ᶠ[𝓝 t]
          fun τ : ℝ ↦ quadraticWave A D Ω K x τ := by
        filter_upwards [Iio_mem_nhds ht_lt] with τ (hτ : τ < T)
        rw [finiteCycleQuadraticWave_def, finiteCycleWave_def,
          quadraticWave_of_nonpos (sub_nonpos.mpr hτ.le), sub_zero]
      have hfn_x : (fun y : ℝ ↦ finiteCycleQuadraticWave A D Ω K n y t) =
          fun y : ℝ ↦ quadraticWave A D Ω K y t := by
        funext y
        rw [finiteCycleQuadraticWave_def, finiteCycleWave_def,
          quadraticWave_of_nonpos (sub_nonpos.mpr ht_lt.le), sub_zero]
      have hd2 : iteratedDeriv 2 (fun τ : ℝ ↦ finiteCycleQuadraticWave A D Ω K n x τ) t =
          iteratedDeriv 2 (fun τ : ℝ ↦ quadraticWave A D Ω K x τ) t := by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero, hev_t.deriv.deriv_eq]
      rw [hd2, hfn_x, quadraticWave_pde hD hΩ A x ht_pos]
    · have hshift_pos : 0 < t - T := sub_pos.mpr ht_gt
      have hfn_t : (fun τ : ℝ ↦ finiteCycleQuadraticWave A D Ω K n x τ) =
          (fun τ : ℝ ↦ quadraticWave A D Ω K x τ) -
            (fun τ : ℝ ↦ quadraticWave A D Ω K x (τ - T)) := rfl
      have hfn_x : (fun y : ℝ ↦ finiteCycleQuadraticWave A D Ω K n y t) =
          (fun y : ℝ ↦ quadraticWave A D Ω K y t) -
            (fun y : ℝ ↦ quadraticWave A D Ω K y (t - T)) := rfl
      have hcd_shift : ContDiffAt ℝ 2 (fun τ : ℝ ↦ quadraticWave A D Ω K x (τ - T)) t :=
        (contDiffAt_quadraticWave_time hD A Ω K x hshift_pos).comp t (by fun_prop)
      rw [hfn_t, hfn_x,
        iteratedDeriv_sub (contDiffAt_quadraticWave_time hD A Ω K x ht_pos) hcd_shift,
        iteratedDeriv_sub (contDiff_quadraticWave_space A D Ω K ht_pos).contDiffAt
          (contDiff_quadraticWave_space A D Ω K hshift_pos).contDiffAt,
        iteratedDeriv_two_shift_sub (fun s : ℝ ↦ quadraticWave A D Ω K x s) T t,
        quadraticWave_pde hD hΩ A x ht_pos, quadraticWave_pde hD hΩ A x hshift_pos]
      ring

/-- Uniform Euler--Bernoulli beam PDE $\mu \partial_t^2 u_n = -EI \partial_x^4 u_n$ for
`finiteCycleQuadraticWave` away from `t = 0` and `t = n * oscillationPeriod Ω`. -/
theorem finiteCycleQuadraticWave_eulerBernoulli {D K Ω μ EI : ℝ} (hD : 0 < D) (hμ : μ ≠ 0)
    (hDEI : D ^ 2 = EI / μ) (hΩ : Ω = D * K ^ 2) (hΩ_pos : 0 < Ω) (A : ℝ) (n : ℕ) (x : ℝ)
    {t : ℝ} (ht0 : t ≠ 0) (htn : t ≠ (n : ℝ) * oscillationPeriod Ω) :
    μ * iteratedDeriv 2 (fun τ : ℝ ↦ finiteCycleQuadraticWave A D Ω K n x τ) t =
      -EI * iteratedDeriv 4 (fun y : ℝ ↦ finiteCycleQuadraticWave A D Ω K n y t) x := by
  rw [finiteCycleQuadraticWave_pde hD hΩ hΩ_pos A n x ht0 htn, hDEI]
  field_simp [hμ]

end Papers.arxiv_2405_00271

end

end
