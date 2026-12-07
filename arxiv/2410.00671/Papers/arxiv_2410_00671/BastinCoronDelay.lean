module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671v1, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Destabilizing Effect of Large Boundary Feedback Delay in the Bastin--Coron System

This module formalizes Section 6 (`main.tex:1144-1553`, Eq. (10), Eq. (15), and Proposition 5)
of Martin Gugat, *New Lyapunov functions for systems with source terms* (`arXiv:2410.00671v1`).

When the instantaneous boundary feedback Eq. (3) is replaced by the delayed
feedback law $\delta_+(t, 0) = k\,\delta_-(t - \tau, 0)$ for $t \ge 2\tau$ (with a compatible
smooth starting delay phase on $[0, 2\tau]$), Proposition 5 proves that for any $\hat{k} > 0$,
whenever $\mathcal{M} L \in (\frac{3}{4}\pi, \pi)$ and $\tau > 0$ is sufficiently large, no
feedback gain $k \in (-\hat{k}, \hat{k})$ can exponentially stabilize the closed-loop system:
there exists an unstable mode $\delta_\pm(t, x) = e^{\sigma t} f/g(x)$
with $\sigma \ge \sigma_0 > 0$.

## Main declarations

- `Papers.arxiv_2410_00671.HyperbolicBalance.IsDelayedBastinCoronSol`:
  classical $C^1$ solution predicate for the closed-loop Bastin--Coron system with time delay
  $\tau > 0$ (Eqs. (1)--(2), Eq. (10), Eq. (4)).
- `Papers.arxiv_2410_00671.HyperbolicBalance.IsExponentiallyStableDelayedBastinCoron`,
  `Papers.arxiv_2410_00671.HyperbolicBalance.isExponentiallyStableDelayedBastinCoron_def`:
  exponential $L^2$ stability predicate for the delayed closed-loop system (bounding the energy
  for $t \ge 2\tau$ by the delayed-system history energy at $t = 2\tau$) and its defining
  equality.
- `Papers.arxiv_2410_00671.HyperbolicBalance.compatibleStartingDelay`,
  `Papers.arxiv_2410_00671.HyperbolicBalance.compatibleStartingDelay_props`:
  smooth starting phase $\zeta(t) = \frac{t^2}{4\tau}(3 - t/\tau)$ on $[0, 2\tau]$ satisfying
  $\zeta(0) = 0$, $\zeta(2\tau) = \tau$, $\zeta'(2\tau) = 0$, and $\zeta(t) \le t$.
- `Papers.arxiv_2410_00671.HyperbolicBalance.delayEigenmodeF`,
  `Papers.arxiv_2410_00671.HyperbolicBalance.delayEigenmodeG`,
  `Papers.arxiv_2410_00671.HyperbolicBalance.delayCharFun`:
  spatial eigenmode profiles $f(x), g(x)$ and characteristic function $H(\sigma, k, \tau)$
  (Eq. (15)).
- `Papers.arxiv_2410_00671.HyperbolicBalance.isDelayedBastinCoronSol_of_delayCharFun_eq_zero`:
  verification that every root $\sigma \in (0, \mathcal{M})$ of $H(\sigma, k, \tau) = 0$ with
  $\cos(\sqrt{\mathcal{M}^2 - \sigma^2}\,L) \ne 0$ and $k e^{-\sigma \tau} + 1 \ne 0$ generates a
  non-zero $C^\infty$ exponentially growing solution of the delayed closed-loop system.
- `Papers.arxiv_2410_00671.HyperbolicBalance.bastinCoron_delay_destabilization`:
  **Proposition 5**: for every $\hat{k} > 0$ and
  $\mathcal{M} L \in (\frac{3}{4}\pi, \pi)$, there exist $\sigma_0 > 0$ and $\tau_0 > 0$ such
  that for all $\tau \ge \tau_0$ and all $k \in (-\hat{k}, \hat{k})$, there exists
  $\sigma \ge \sigma_0$ producing a non-zero exponentially growing classical solution of the
  delayed Bastin--Coron system.
- `Papers.arxiv_2410_00671.HyperbolicBalance.bastinCoron_delay_not_exponentiallyStable`:
  direct non-stabilizability consequence of Proposition 5: for all
  $\tau \ge \tau_0$ and $k \in (-\hat{k}, \hat{k})$, the delayed closed-loop system is not
  exponentially $L^2$-stable.
- `HyperbolicBalance.bastinCoron_delay_exponentiallyStable_of_zero_source`:
  Lyapunov--Krasovskii exponential stability witness for `IsExponentiallyStableDelayedBastinCoron`
  when $\mathcal{M} = 0$, $L > 0$, $\tau > 0$, and $|k| < 1$.

## Source correspondence

- `main.tex`, Section 6 (`main.tex:1144-1553`):
  - Delayed boundary condition Eq. (10) (`main.tex:1189`) and compatible starting phase:
    `Papers.arxiv_2410_00671.HyperbolicBalance.IsDelayedBastinCoronSol`,
    `Papers.arxiv_2410_00671.HyperbolicBalance.IsExponentiallyStableDelayedBastinCoron`,
    `Papers.arxiv_2410_00671.HyperbolicBalance.compatibleStartingDelay`.
  - Separation ansatz and characteristic equation Eq. (15) (`main.tex:1400`):
    `Papers.arxiv_2410_00671.HyperbolicBalance.delayEigenmodeF`,
    `Papers.arxiv_2410_00671.HyperbolicBalance.delayEigenmodeG`,
    `Papers.arxiv_2410_00671.HyperbolicBalance.delayCharFun`,
    `Papers.arxiv_2410_00671.HyperbolicBalance.isDelayedBastinCoronSol_of_delayCharFun_eq_zero`.
  - Proposition 5 (`main.tex:1213-1230`), Eq. (11):
    `Papers.arxiv_2410_00671.HyperbolicBalance.bastinCoron_delay_destabilization`,
    `Papers.arxiv_2410_00671.HyperbolicBalance.bastinCoron_delay_not_exponentiallyStable`,
    `HyperbolicBalance.bastinCoron_delay_exponentiallyStable_of_zero_source`.

## Formalization notes

- In `main.tex` (line 1536, proof of Proposition 5), the inequality
  $e^{\sigma_0 \tau} < \hat{k}$ for sufficiently large $\tau > 0$ has a minor direction typo and
  should read $e^{\sigma_0 \tau} > \hat{k}$ (equivalently $\hat{k} e^{-\sigma_0 \tau} < 1$,
  ensuring the denominator $k e^{-\sigma \tau} + 1 > 0$ for $|k| < \hat{k}$ and
  $\sigma \ge \sigma_0$).
- `IsDelayedBastinCoronSol` enforces Eq. (10) ($\delta_+(t, 0) = k\,\delta_-(t - \tau, 0)$) for
  $t \ge 2\tau$, matching Proposition 5's equation list (1), (2), (10), (4) (`main.tex:1226-1228`)
  and separation ansatz on $t \ge 2\tau$, while the smooth cubic starting-phase delay $\zeta(t)$
  on $[0, 2\tau]$ (`main.tex:1199-1209`) is verified separately in `compatibleStartingDelay_props`.
-/

public section

namespace Papers.arxiv_2410_00671.HyperbolicBalance

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Delayed Bastin--Coron System and Compatible Starting Phase -/

/-- Classical $C^1$ solution predicate on $[0, \infty) \times [0, L]$ for the delayed Bastin--Coron
system (Eqs. (1)--(2), Eq. (10), Eq. (4)):
- $(\delta_+)_t + (\delta_+)_x + \mathcal{M}\delta_- = 0$ and
  $(\delta_-)_t - (\delta_-)_x + \mathcal{M}\delta_+ = 0$ on $[0, \infty) \times [0, L]$,
- $\delta_+(t, 0) = k\,\delta_-(t - \tau, 0)$ for all $t \ge 2\tau$,
- $\delta_-(t, L) = \delta_+(t, L)$ for all $t \ge 0$. -/
@[expose]
def IsDelayedBastinCoronSol (L M k τ : ℝ) (δPos δNeg : ℝ → ℝ → ℝ) : Prop :=
  (0 < L ∧ 0 < τ) ∧
    ContDiffOn ℝ 1 (Function.uncurry δPos) (Ici 0 ×ˢ Icc 0 L) ∧
    ContDiffOn ℝ 1 (Function.uncurry δNeg) (Ici 0 ×ˢ Icc 0 L) ∧
    (∀ t ∈ Ici 0, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun s ↦ δPos s x)
        (-derivWithin (fun y ↦ δPos t y) (Icc 0 L) x - M * δNeg t x) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ δNeg s x)
        (derivWithin (fun y ↦ δNeg t y) (Icc 0 L) x - M * δPos t x) (Ici 0) t) ∧
    (∀ t : ℝ, 2 * τ ≤ t → δPos t 0 = k * δNeg (t - τ) 0) ∧
    (∀ t ∈ Ici 0, δNeg t L = δPos t L)

/-- Exponential $L^2$ stability of the delayed Bastin--Coron closed-loop system: there exist
constants $C > 0$ and $\gamma > 0$ such that every classical solution of
`IsDelayedBastinCoronSol L M k τ` decays exponentially in $L^2(0, L)^2$ energy for $t \ge 2\tau$
relative to its delayed-system history energy at $t = 2\tau$. -/
def IsExponentiallyStableDelayedBastinCoron (L M k τ : ℝ) : Prop :=
  ∃ (C γ : ℝ), 0 < C ∧ 0 < γ ∧
    ∀ (δPos δNeg : ℝ → ℝ → ℝ), IsDelayedBastinCoronSol L M k τ δPos δNeg →
      ∀ t : ℝ, 2 * τ ≤ t →
        (1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos t x) ^ 2 + (δNeg t x) ^ 2) ≤
          C * Real.exp (-γ * (t - 2 * τ)) *
            (((1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos (2 * τ) x) ^ 2 + (δNeg (2 * τ) x) ^ 2)) +
              (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2)

/-- Defining equality for `IsExponentiallyStableDelayedBastinCoron`. -/
theorem isExponentiallyStableDelayedBastinCoron_def (L M k τ : ℝ) :
    IsExponentiallyStableDelayedBastinCoron L M k τ =
      ∃ (C γ : ℝ), 0 < C ∧ 0 < γ ∧
        ∀ (δPos δNeg : ℝ → ℝ → ℝ), IsDelayedBastinCoronSol L M k τ δPos δNeg →
          ∀ t : ℝ, 2 * τ ≤ t →
            (1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos t x) ^ 2 + (δNeg t x) ^ 2) ≤
              C * Real.exp (-γ * (t - 2 * τ)) *
                (((1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos (2 * τ) x) ^ 2 + (δNeg (2 * τ) x) ^ 2)) +
                  (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2) :=
  by rw [IsExponentiallyStableDelayedBastinCoron]

/-- Smooth cubic starting-phase delay function $\zeta(t) = \frac{t^2}{4\tau}(3 - t/\tau)$ on
$[0, 2\tau]$ used in Section 6 to glue $t = 0$ to the delayed feedback
$\delta_+(t, 0) = k\,\delta_-(t - \tau, 0)$ at $t = 2\tau$. -/
noncomputable def compatibleStartingDelay (τ t : ℝ) : ℝ :=
  (t ^ 2 / (4 * τ)) * (3 - t / τ)

/-- The starting-phase function `compatibleStartingDelay τ` is smooth on $\mathbb{R}$ and
satisfies $\zeta(0) = 0$, $\zeta(2\tau) = \tau$, $\zeta'(2\tau) = 0$, and $0 \le \zeta(t) \le t$
for all $t \in [0, 2\tau]$ when $\tau > 0$. -/
theorem compatibleStartingDelay_props {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ⊤ (compatibleStartingDelay τ) ∧
      compatibleStartingDelay τ 0 = 0 ∧
      compatibleStartingDelay τ (2 * τ) = τ ∧
      deriv (compatibleStartingDelay τ) (2 * τ) = 0 ∧
      ∀ t ∈ Icc 0 (2 * τ), 0 ≤ compatibleStartingDelay τ t ∧ compatibleStartingDelay τ t ≤ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold compatibleStartingDelay
    fun_prop
  · simp [compatibleStartingDelay]
  · unfold compatibleStartingDelay
    field_simp [hτ.ne']
    ring
  · have hd : HasDerivAt (compatibleStartingDelay τ)
        (((2 * (2 * τ)) / (4 * τ)) * (3 - (2 * τ) / τ) +
          ((2 * τ) ^ 2 / (4 * τ)) * (-(1 / τ))) (2 * τ) := by
      unfold compatibleStartingDelay
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (4 * τ)) ((2 * (2 * τ)) / (4 * τ)) (2 * τ) := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (2 * τ)) (2 * τ) := by
          have hmul : HasDerivAt (fun s : ℝ ↦ s * s) (1 * (2 * τ) + 2 * τ * 1) (2 * τ) :=
            (hasDerivAt_id (2 * τ)).mul (hasDerivAt_id (2 * τ))
          simpa only [sq, two_mul, one_mul, mul_one] using hmul
        exact hsq.div_const (4 * τ)
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 - s / τ) (-(1 / τ)) (2 * τ) :=
        ((hasDerivAt_id (2 * τ)).div_const τ).neg.const_add 3
      exact h1.mul h2
    rw [hd.deriv]
    field_simp [hτ.ne']
    ring
  · intro t ht
    unfold compatibleStartingDelay
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ t ^ 2 / (4 * τ) := div_nonneg (sq_nonneg t) (by positivity)
      have h2 : 0 ≤ 3 - t / τ := by
        have : t / τ ≤ 2 := (div_le_iff₀ hτ).mpr ht.2
        linarith
      exact mul_nonneg h1 h2
    · have hnonneg : 0 ≤ t * ((2 * τ - t) ^ 2 + τ * t) :=
        mul_nonneg ht.1 (add_nonneg (sq_nonneg _) (mul_nonneg hτ.le ht.1))
      have hdiff : t - (t ^ 2 / (4 * τ)) * (3 - t / τ) =
          (t * ((2 * τ - t) ^ 2 + τ * t)) / (4 * τ ^ 2) := by
        field_simp [hτ.ne']
        ring
      have hdiv : 0 ≤ (t * ((2 * τ - t) ^ 2 + τ * t)) / (4 * τ ^ 2) :=
        div_nonneg hnonneg (by positivity)
      linarith

/-! ### 2. Separation-of-Variables Eigenmodes and Characteristic Equation (Eq. (15)) -/

/-- Forward spatial eigenmode profile
$$f(x) = (\mathcal{M} + k e^{-\sigma \tau}\sigma)\sin(\omega x)
  - k e^{-\sigma \tau}\omega \cos(\omega x), \qquad \omega = \sqrt{\mathcal{M}^2 - \sigma^2}.$$ -/
noncomputable def delayEigenmodeF (M k τ σ x : ℝ) : ℝ :=
  let ω := Real.sqrt (M ^ 2 - σ ^ 2);
  (M + k * Real.exp (-σ * τ) * σ) * Real.sin (ω * x) -
    k * Real.exp (-σ * τ) * ω * Real.cos (ω * x)

/-- Backward spatial eigenmode profile
$$g(x) = -(\sigma + k e^{-\sigma \tau}\mathcal{M})\sin(\omega x)
  - \omega \cos(\omega x), \qquad \omega = \sqrt{\mathcal{M}^2 - \sigma^2}.$$ -/
noncomputable def delayEigenmodeG (M k τ σ x : ℝ) : ℝ :=
  let ω := Real.sqrt (M ^ 2 - σ ^ 2);
  -(σ + k * Real.exp (-σ * τ) * M) * Real.sin (ω * x) -
    ω * Real.cos (ω * x)

/-- Characteristic function Eq. (15) (`main.tex:1400`) for the delayed Bastin--Coron system:
$$H(\sigma, k, \tau) = (\sigma + \mathcal{M})\frac{\tan(\sqrt{\mathcal{M}^2 - \sigma^2}\,L)}
  {\sqrt{\mathcal{M}^2 - \sigma^2}} - \frac{k e^{-\sigma \tau} - 1}{k e^{-\sigma \tau} + 1}.$$ -/
noncomputable def delayCharFun (L M k τ σ : ℝ) : ℝ :=
  let ω := Real.sqrt (M ^ 2 - σ ^ 2);
  (σ + M) * (Real.tan (ω * L) / ω) -
    (k * Real.exp (-σ * τ) - 1) / (k * Real.exp (-σ * τ) + 1)

/-- At $x = 0$, the spatial eigenmodes satisfy $f(0) = k e^{-\sigma \tau} g(0)$ and
$g(0) = -\sqrt{\mathcal{M}^2 - \sigma^2}$. -/
theorem delayEigenmode_zero (M k τ σ : ℝ) :
    delayEigenmodeF M k τ σ 0 = k * Real.exp (-σ * τ) * delayEigenmodeG M k τ σ 0 ∧
      delayEigenmodeG M k τ σ 0 = -Real.sqrt (M ^ 2 - σ ^ 2) := by
  unfold delayEigenmodeF delayEigenmodeG
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
  refine ⟨by ring, trivial⟩

/-- At $x = L$, when $\omega = \sqrt{\mathcal{M}^2 - \sigma^2} \ne 0$,
$\cos(\omega L) \ne 0$, and $k e^{-\sigma \tau} + 1 \ne 0$, the right-boundary condition
$f(L) = g(L)$ holds if and only if $H(\sigma, k, \tau) = 0$ (Eq. (15)). -/
theorem delayEigenmode_eq_at_L_iff {L M k τ σ : ℝ}
    (hω : Real.sqrt (M ^ 2 - σ ^ 2) ≠ 0)
    (hcos : Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * L) ≠ 0)
    (hden : k * Real.exp (-σ * τ) + 1 ≠ 0) :
    delayEigenmodeF M k τ σ L = delayEigenmodeG M k τ σ L ↔ delayCharFun L M k τ σ = 0 := by
  unfold delayEigenmodeF delayEigenmodeG delayCharFun
  set ω := Real.sqrt (M ^ 2 - σ ^ 2)
  set r := k * Real.exp (-σ * τ)
  have hdiff :
      ((M + r * σ) * Real.sin (ω * L) - r * ω * Real.cos (ω * L)) -
      (-(σ + r * M) * Real.sin (ω * L) - ω * Real.cos (ω * L)) =
      (r + 1) * (σ + M) * Real.sin (ω * L) - (r - 1) * ω * Real.cos (ω * L) := by
    ring
  rw [← sub_eq_zero, hdiff, sub_eq_zero]
  dsimp only [ω, r]
  rw [Real.tan_eq_sin_div_cos, sub_eq_zero, div_div, ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero hcos hω) hden]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- Every root $\sigma \in (0, \mathcal{M})$ of $H(\sigma, k, \tau) = 0$ (with
$\cos(\sqrt{\mathcal{M}^2 - \sigma^2}\,L) \ne 0$ and $k e^{-\sigma \tau} + 1 \ne 0$) generates
a smooth non-zero solution $\delta_+(t,x) = e^{\sigma t} f(x)$, $\delta_-(t,x) = e^{\sigma t} g(x)$
of the delayed Bastin--Coron system whose $L^2(0, L)^2$ energy grows like $e^{2\sigma t}$. -/
theorem isDelayedBastinCoronSol_of_delayCharFun_eq_zero
    {L M k τ σ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hσ_pos : 0 < σ) (hσ_lt : σ < M)
    (hcos : Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * L) ≠ 0)
    (hden : k * Real.exp (-σ * τ) + 1 ≠ 0)
    (hchar : delayCharFun L M k τ σ = 0) :
    let δPos : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (σ * t) * delayEigenmodeF M k τ σ x
    let δNeg : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (σ * t) * delayEigenmodeG M k τ σ x
    IsDelayedBastinCoronSol L M k τ δPos δNeg ∧
      δNeg 0 0 ≠ 0 ∧
      ∃ E₀ : ℝ, 0 < E₀ ∧
        ∀ t : ℝ,
          (1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos t x) ^ 2 + (δNeg t x) ^ 2) =
            E₀ * Real.exp (2 * σ * t) := by
  dsimp only
  set ω := Real.sqrt (M ^ 2 - σ ^ 2)
  have hM_pos : 0 < M := lt_trans hσ_pos hσ_lt
  have hω_sq : ω ^ 2 = M ^ 2 - σ ^ 2 := by
    dsimp only [ω]
    exact Real.sq_sqrt (by nlinarith)
  have hω_pos : 0 < ω := by
    dsimp only [ω]
    exact Real.sqrt_pos.mpr (by nlinarith)
  set r := k * Real.exp (-σ * τ)
  have hf_deriv : ∀ x : ℝ, HasDerivAt (delayEigenmodeF M k τ σ)
      ((M + r * σ) * ω * Real.cos (ω * x) + r * ω ^ 2 * Real.sin (ω * x)) x := by
    intro x
    have hfn : delayEigenmodeF M k τ σ = fun y ↦
        (M + r * σ) * Real.sin (ω * y) - r * ω * Real.cos (ω * y) := by
      ext y; dsimp only [delayEigenmodeF, ω, r]
    rw [hfn]
    have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
      (Real.hasDerivAt_sin (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    have hcos' : HasDerivAt (fun y ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
      (Real.hasDerivAt_cos (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    exact ((hsin.const_mul (M + r * σ)).sub (hcos'.const_mul (r * ω))).congr_deriv
      (by dsimp only [ω, r]; ring)
  have hg_deriv : ∀ x : ℝ, HasDerivAt (delayEigenmodeG M k τ σ)
      (-(σ + r * M) * ω * Real.cos (ω * x) + ω ^ 2 * Real.sin (ω * x)) x := by
    intro x
    have hfn : delayEigenmodeG M k τ σ = fun y ↦
        -(σ + r * M) * Real.sin (ω * y) - ω * Real.cos (ω * y) := by
      ext y; dsimp only [delayEigenmodeG, ω, r]
    rw [hfn]
    have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
      (Real.hasDerivAt_sin (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    have hcos' : HasDerivAt (fun y ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
      (Real.hasDerivAt_cos (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    exact ((hsin.const_mul (-(σ + r * M))).sub (hcos'.const_mul ω)).congr_deriv
      (by dsimp only [ω, r]; ring)
  have hode_fg : ∀ x : ℝ,
      deriv (delayEigenmodeF M k τ σ) x + σ * delayEigenmodeF M k τ σ x +
        M * delayEigenmodeG M k τ σ x = 0 ∧
      -deriv (delayEigenmodeG M k τ σ) x + σ * delayEigenmodeG M k τ σ x +
        M * delayEigenmodeF M k τ σ x = 0 := by
    intro x
    rw [(hf_deriv x).deriv, (hg_deriv x).deriv]
    unfold delayEigenmodeF delayEigenmodeG
    dsimp only [ω, r]
    refine ⟨?_, ?_⟩
    · calc ((M + k * Real.exp (-σ * τ) * σ) * Real.sqrt (M ^ 2 - σ ^ 2) *
              Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x) +
            k * Real.exp (-σ * τ) * Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 *
              Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
          σ * ((M + k * Real.exp (-σ * τ) * σ) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
            k * Real.exp (-σ * τ) * Real.sqrt (M ^ 2 - σ ^ 2) *
              Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
          M * (-(σ + k * Real.exp (-σ * τ) * M) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
            Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x))
          = (Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 - (M ^ 2 - σ ^ 2)) *
              (k * Real.exp (-σ * τ) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x)) := by ring
        _ = 0 := by rw [hω_sq]; ring
    · calc -(-(σ + k * Real.exp (-σ * τ) * M) * Real.sqrt (M ^ 2 - σ ^ 2) *
              Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x) +
            Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
          σ * (-(σ + k * Real.exp (-σ * τ) * M) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
            Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
          M * ((M + k * Real.exp (-σ * τ) * σ) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
            k * Real.exp (-σ * τ) * Real.sqrt (M ^ 2 - σ ^ 2) *
              Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x))
          = -(Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 - (M ^ 2 - σ ^ 2)) *
              Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) := by ring
        _ = 0 := by rw [hω_sq]; ring
  have hf_smooth : ContDiff ℝ 1 (delayEigenmodeF M k τ σ) := by
    unfold delayEigenmodeF
    fun_prop
  have hg_smooth : ContDiff ℝ 1 (delayEigenmodeG M k τ σ) := by
    unfold delayEigenmodeG
    fun_prop
  have hbcL : delayEigenmodeF M k τ σ L = delayEigenmodeG M k τ σ L :=
    (delayEigenmode_eq_at_L_iff hω_pos.ne' hcos hden).mpr hchar
  refine ⟨⟨⟨hL, hτ⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (hf_smooth.comp contDiff_snd)).contDiffOn
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (hg_smooth.comp contDiff_snd)).contDiffOn
  · intro t _ x hx
    refine ⟨?_, ?_⟩
    · have hdt : HasDerivAt (fun s ↦ Real.exp (σ * s) * delayEigenmodeF M k τ σ x)
          (σ * Real.exp (σ * t) * delayEigenmodeF M k τ σ x) t := by
        simpa using (((hasDerivAt_id t).const_mul σ).exp.mul_const
          (delayEigenmodeF M k τ σ x)).congr_deriv (by dsimp; ring)
      have hdx : HasDerivAt (fun y ↦ Real.exp (σ * t) * delayEigenmodeF M k τ σ y)
          (Real.exp (σ * t) * deriv (delayEigenmodeF M k τ σ) x) x := by
        rw [(hf_deriv x).deriv]
        exact (hf_deriv x).const_mul (Real.exp (σ * t))
      rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
      refine hdt.hasDerivWithinAt.congr_deriv ?_
      rw [← sub_eq_zero]
      linear_combination Real.exp (σ * t) * (hode_fg x).1
    · have hdt : HasDerivAt (fun s ↦ Real.exp (σ * s) * delayEigenmodeG M k τ σ x)
          (σ * Real.exp (σ * t) * delayEigenmodeG M k τ σ x) t := by
        simpa using (((hasDerivAt_id t).const_mul σ).exp.mul_const
          (delayEigenmodeG M k τ σ x)).congr_deriv (by dsimp; ring)
      have hdx : HasDerivAt (fun y ↦ Real.exp (σ * t) * delayEigenmodeG M k τ σ y)
          (Real.exp (σ * t) * deriv (delayEigenmodeG M k τ σ) x) x := by
        rw [(hg_deriv x).deriv]
        exact (hg_deriv x).const_mul (Real.exp (σ * t))
      rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
      refine hdt.hasDerivWithinAt.congr_deriv ?_
      rw [← sub_eq_zero]
      linear_combination Real.exp (σ * t) * (hode_fg x).2
  · intro t _
    dsimp only
    rw [(delayEigenmode_zero M k τ σ).1]
    have hexp : Real.exp (σ * t) * Real.exp (-σ * τ) = Real.exp (σ * (t - τ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc Real.exp (σ * t) * (k * Real.exp (-σ * τ) * delayEigenmodeG M k τ σ 0)
        = k * (Real.exp (σ * t) * Real.exp (-σ * τ)) * delayEigenmodeG M k τ σ 0 := by ring
      _ = k * (Real.exp (σ * (t - τ)) * delayEigenmodeG M k τ σ 0) := by rw [hexp, mul_assoc]
  · intro t _
    exact congrArg (Real.exp (σ * t) * ·) hbcL.symm
  · rw [mul_zero, Real.exp_zero, one_mul, (delayEigenmode_zero M k τ σ).2]
    exact neg_ne_zero.mpr hω_pos.ne'
  · refine ⟨(1 / 2) * ∫ x in (0 : ℝ)..L,
        ((delayEigenmodeF M k τ σ x) ^ 2 + (delayEigenmodeG M k τ σ x) ^ 2), ?_, ?_⟩
    · refine mul_pos (by norm_num) ?_
      refine intervalIntegral.integral_pos hL
        ((hf_smooth.continuous.pow 2).add (hg_smooth.continuous.pow 2)).continuousOn
        (fun x _ ↦ by positivity)
        ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
      have hg0 : delayEigenmodeG M k τ σ 0 ≠ 0 := by
        rw [(delayEigenmode_zero M k τ σ).2]
        exact neg_ne_zero.mpr hω_pos.ne'
      positivity
    · intro t
      have hfactor :
          (∫ x in (0 : ℝ)..L,
            ((Real.exp (σ * t) * delayEigenmodeF M k τ σ x) ^ 2 +
              (Real.exp (σ * t) * delayEigenmodeG M k τ σ x) ^ 2)) =
          Real.exp (2 * σ * t) *
            ∫ x in (0 : ℝ)..L,
              ((delayEigenmodeF M k τ σ x) ^ 2 + (delayEigenmodeG M k τ σ x) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hexp2 : Real.exp (σ * t) ^ 2 = Real.exp (2 * σ * t) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
        rw [mul_pow, mul_pow, hexp2]
        ring
      rw [hfactor]
      ring

/-! ### 3. Proposition 5: Instability for Large Delay $\tau$ -/

private lemma neg_one_lt_tan_of_mem_Ioo {θ : ℝ}
    (hlo : (3 / 4) * Real.pi < θ) (hhi : θ < Real.pi) :
    -1 < Real.tan θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_neg : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  set φ := Real.pi - θ
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have hφ_lt : φ < Real.pi / 4 := by dsimp [φ]; linarith
  have hsin_lt : Real.sin φ < Real.sin (Real.pi / 4) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hφ_lt
  have hcos_gt : Real.cos (Real.pi / 4) < Real.cos φ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hφ_pos.le (by linarith) hφ_lt
  have hθ_eq : θ = Real.pi - φ := by dsimp [φ]; ring
  have hsum_neg : Real.cos θ + Real.sin θ < 0 := by
    rw [Real.sin_pi_div_four] at hsin_lt
    rw [Real.cos_pi_div_four] at hcos_gt
    rw [hθ_eq, Real.sin_pi_sub, Real.cos_pi_sub]
    linarith
  rw [Real.tan_eq_sin_div_cos, lt_div_iff_of_neg hcos_neg]
  linarith

private lemma tan_lt_neg_three_of_mem_Icc {θ : ℝ}
    (hlo : Real.pi / 2 < θ) (hhi : θ ≤ Real.pi / 2 + Real.pi / 12) :
    Real.tan θ < -3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set u := θ - Real.pi / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_le : u ≤ Real.pi / 12 := by dsimp [u]; linarith
  have hθ : θ = u + Real.pi / 2 := by dsimp [u]; ring
  have htan : Real.tan θ = -Real.cos u / Real.sin u := by
    rw [hθ, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  rw [htan]
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith)
  have hsqrt3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsin_pi12_lt : Real.sin (Real.pi / 12) < 11 / 40 := by
    have hcos_eq : Real.cos (Real.pi / 6) = 1 - 2 * Real.sin (Real.pi / 12) ^ 2 := by
      have h2 : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
      rw [h2, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.pi / 12)]
      ring
    rw [Real.cos_pi_div_six] at hcos_eq
    have hsq : Real.sin (Real.pi / 12) ^ 2 < (11 / 40) ^ 2 := by linarith
    have hsin12_nonneg : 0 ≤ Real.sin (Real.pi / 12) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith
  have hsin_lt : Real.sin u < 11 / 40 :=
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hu_le).trans_lt hsin_pi12_lt
  have hcos_gt : (17 : ℝ) / 20 < Real.cos u := by
    have hle : Real.cos (Real.pi / 6) ≤ Real.cos u :=
      Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (by linarith) (by linarith)
    rw [Real.cos_pi_div_six] at hle
    linarith
  rw [div_lt_iff₀ hsin_pos]
  linarith

private lemma delayCharFun_rew {L M k τ s : ℝ} (hs_pos : 0 < s) (hs_lt : s < M) :
    delayCharFun L M k τ s =
      Real.sqrt ((M + s) / (M - s)) * Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L) -
        (k * Real.exp (-s * τ) - 1) / (k * Real.exp (-s * τ) + 1) := by
  unfold delayCharFun
  dsimp only
  congr 1
  have hsq1 : (s + M) / Real.sqrt (M ^ 2 - s ^ 2) = Real.sqrt ((M + s) / (M - s)) := by
    have hfac : M ^ 2 - s ^ 2 = (M + s) * (M - s) := by ring
    rw [hfac, Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith)]
    have hms_pos : 0 < Real.sqrt (M + s) := Real.sqrt_pos.mpr (by linarith)
    have hms_sq : Real.sqrt (M + s) ^ 2 = M + s := Real.sq_sqrt (by linarith)
    field_simp [hms_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < M - s)).ne']
    linarith
  calc (s + M) * (Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L) / Real.sqrt (M ^ 2 - s ^ 2))
      = ((s + M) / Real.sqrt (M ^ 2 - s ^ 2)) * Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L) := by
          ring
    _ = Real.sqrt ((M + s) / (M - s)) * Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L) := by
          rw [hsq1]

private lemma delayCharFun_neg_at_sigma2 {L M k τ θ₂ : ℝ}
    (hL : 0 < L) (hM : 0 < M)
    (hθ₂_gt : Real.pi / 2 < θ₂) (hθ₂_le : θ₂ ≤ Real.pi / 2 + Real.pi / 12)
    (hθ₂L_lt_M : θ₂ / L < M)
    (hden : 1 / 2 ≤ k * Real.exp (-Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2) * τ) + 1) :
    delayCharFun L M k τ (Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2)) < 0 := by
  have hθ₂L_pos : 0 < θ₂ / L := div_pos (by linarith [Real.pi_pos]) hL
  have hsub_pos : 0 < M ^ 2 - (θ₂ / L) ^ 2 := by nlinarith
  set σ₂ := Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2)
  have hσ₂_pos : 0 < σ₂ := Real.sqrt_pos.mpr hsub_pos
  have hσ₂_sq : σ₂ ^ 2 = M ^ 2 - (θ₂ / L) ^ 2 := Real.sq_sqrt hsub_pos.le
  have hσ₂_lt : σ₂ < M := by
    rw [Real.sqrt_lt' hM]
    nlinarith
  rw [delayCharFun_rew hσ₂_pos hσ₂_lt]
  have hω₂_eq : Real.sqrt (M ^ 2 - σ₂ ^ 2) * L = θ₂ := by
    have hsub : M ^ 2 - σ₂ ^ 2 = (θ₂ / L) ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq hθ₂L_pos.le]
    exact div_mul_cancel₀ θ₂ hL.ne'
  have htan₂ : Real.tan (Real.sqrt (M ^ 2 - σ₂ ^ 2) * L) < -3 := by
    rw [hω₂_eq]
    exact tan_lt_neg_three_of_mem_Icc hθ₂_gt hθ₂_le
  have hsqrt_ge : 1 ≤ Real.sqrt ((M + σ₂) / (M - σ₂)) := by
    rw [Real.one_le_sqrt, le_div_iff₀ (by linarith)]
    linarith
  have hFσ₂ : Real.sqrt ((M + σ₂) / (M - σ₂)) *
      Real.tan (Real.sqrt (M ^ 2 - σ₂ ^ 2) * L) < -3 := by
    nlinarith
  set x := k * Real.exp (-σ₂ * τ)
  have hx_den : 0 < x + 1 := by linarith
  have hfrac : -3 ≤ (x - 1) / (x + 1) := by
    rw [le_div_iff₀ hx_den]
    linarith
  linarith

private lemma cos_sqrt_sub_sq_mul_ne_zero_of_mem_Icc {L M σ₀ θ₀ θ₂ s : ℝ}
    (hL : 0 < L) (hσ₀_nonneg : 0 ≤ σ₀)
    (hθ₂_gt : Real.pi / 2 < θ₂) (hθ₀_lt : θ₀ < Real.pi)
    (hω₀_eq : Real.sqrt (M ^ 2 - σ₀ ^ 2) * L = θ₀)
    (hω₂_eq : Real.sqrt (M ^ 2 - (Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2)) ^ 2) * L = θ₂)
    (hs_lo : σ₀ ≤ s) (hs_hi : s ≤ Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2)) :
    Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L) ≠ 0 := by
  have hσ₂_nonneg : 0 ≤ Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2) := Real.sqrt_nonneg _
  have hω_hi : Real.sqrt (M ^ 2 - s ^ 2) * L ≤ θ₀ := by
    rw [← hω₀_eq]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hL.le
  have hω_lo : θ₂ ≤ Real.sqrt (M ^ 2 - s ^ 2) * L := by
    rw [← hω₂_eq]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hL.le
  exact (Real.cos_neg_of_pi_div_two_lt_of_lt
    (lt_of_lt_of_le hθ₂_gt hω_lo) (by linarith [hω_hi, hθ₀_lt, Real.pi_pos])).ne

private lemma continuousOn_delayCharFun {L M k τ σ₀ σ₂ : ℝ}
    (hσ₀_pos : 0 < σ₀) (hσ₂_lt_M : σ₂ < M)
    (hcos_ne : ∀ s ∈ Icc σ₀ σ₂, Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L) ≠ 0)
    (hden_ne : ∀ s ∈ Icc σ₀ σ₂, k * Real.exp (-s * τ) + 1 ≠ 0) :
    ContinuousOn (delayCharFun L M k τ) (Icc σ₀ σ₂) := by
  intro s hs
  unfold delayCharFun
  have hs_pos : 0 < s := lt_of_lt_of_le hσ₀_pos hs.1
  have hs_lt : s < M := lt_of_le_of_lt hs.2 hσ₂_lt_M
  have hω_ne : Real.sqrt (M ^ 2 - s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hω_cont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (M ^ 2 - r ^ 2)) s :=
    ((continuous_const.sub (continuous_id.pow 2)).sqrt).continuousAt
  have harg_cont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (M ^ 2 - r ^ 2) * L) s :=
    hω_cont.mul continuousAt_const
  have htan_cont : ContinuousAt (fun r : ℝ ↦ Real.tan (Real.sqrt (M ^ 2 - r ^ 2) * L)) s := by
    have htan_eq : (fun r : ℝ ↦ Real.tan (Real.sqrt (M ^ 2 - r ^ 2) * L)) =
        fun r ↦ Real.sin (Real.sqrt (M ^ 2 - r ^ 2) * L) /
          Real.cos (Real.sqrt (M ^ 2 - r ^ 2) * L) :=
      funext fun r ↦ Real.tan_eq_sin_div_cos _
    rw [htan_eq]
    exact (Real.continuous_sin.continuousAt.comp harg_cont).div
      (Real.continuous_cos.continuousAt.comp harg_cont) (hcos_ne s hs)
  have hrat_cont : ContinuousAt
      (fun r : ℝ ↦ (k * Real.exp (-r * τ) - 1) / (k * Real.exp (-r * τ) + 1)) s := by
    have he : ContinuousAt (fun r : ℝ ↦ k * Real.exp (-r * τ)) s :=
      continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (continuous_id.neg.mul continuous_const).continuousAt)
    exact (he.sub continuousAt_const).div (he.add continuousAt_const) (hden_ne s hs)
  exact ((continuousAt_id.add continuousAt_const).mul (htan_cont.div hω_cont hω_ne)).sub
    hrat_cont |>.continuousWithinAt

/-- **Proposition 5 (`main.tex:1213-1230`)**: let $\hat{k} > 0$ and suppose
$\mathcal{M} L \in (\frac{3}{4}\pi, \pi)$ (Eq. (11), with $\mathcal{M} > 0$,
$L > 0$). Then there exist $\sigma_0 > 0$ and $\tau_0 > 0$ such that for every time delay
$\tau \ge \tau_0$ and every feedback gain $k \in (-\hat{k}, \hat{k})$, there exists
$\sigma \ge \sigma_0$ producing a non-zero $C^\infty$ eigenmode solution $(\delta_+, \delta_-)$
of the delayed Bastin--Coron system (Eqs. (1)--(2), Eq. (10), Eq. (4)) whose $L^2(0, L)^2$
energy grows exponentially with rate $2\sigma > 0$. -/
theorem bastinCoron_delay_destabilization
    {L M kHat : ℝ} (hL : 0 < L) (hM : 0 < M) (hkHat : 0 < kHat)
    (hML_lo : (3 / 4) * Real.pi < M * L) (hML_hi : M * L < Real.pi) :
    ∃ (σ₀ τ₀ : ℝ), 0 < σ₀ ∧ 0 < τ₀ ∧
      ∀ {τ k : ℝ}, τ₀ ≤ τ → k ∈ Ioo (-kHat) kHat →
        ∃ (σ : ℝ) (δPos δNeg : ℝ → ℝ → ℝ),
          σ₀ ≤ σ ∧
          IsDelayedBastinCoronSol L M k τ δPos δNeg ∧
          δNeg 0 0 ≠ 0 ∧
          ∃ E₀ : ℝ, 0 < E₀ ∧
            ∀ t : ℝ,
              (1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos t x) ^ 2 + (δNeg t x) ^ 2) =
                E₀ * Real.exp (2 * σ * t) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2L_lt_M : Real.pi / (2 * L) < M := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set σMax := Real.sqrt (M ^ 2 - (Real.pi / (2 * L)) ^ 2)
  have hσMax_pos : 0 < σMax :=
    Real.sqrt_pos.mpr (by nlinarith [div_pos hpi_pos (by positivity : 0 < 2 * L)])
  have hσMax_lt_M : σMax < M := by
    rw [Real.sqrt_lt' hM]
    have : 0 < (Real.pi / (2 * L)) ^ 2 := sq_pos_of_pos (div_pos hpi_pos (by positivity))
    linarith
  -- Step 1: Choose σ₀ ∈ (0, σMax) such that F(σ₀) + 1 > 0 by continuity of F at 0
  set F : ℝ → ℝ := fun s ↦
    Real.sqrt ((M + s) / (M - s)) * Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L)
  have hF0 : F 0 = Real.tan (M * L) := by
    dsimp only [F]
    simp [div_self hM.ne', Real.sqrt_sq hM.le]
  have hF0_pos : 0 < F 0 + 1 := by
    rw [hF0]
    linarith [neg_one_lt_tan_of_mem_Ioo hML_lo hML_hi]
  have hF_cont0 : ContinuousAt (fun s ↦ F s + 1) 0 := by
    dsimp only [F]
    have h1 : ContinuousAt (fun s : ℝ ↦ (M + s) / (M - s)) 0 :=
      (continuous_const.add continuous_id).continuousAt.div
        (continuous_const.sub continuous_id).continuousAt (by simp [hM.ne'])
    have h2 : ContinuousAt (fun s : ℝ ↦ Real.sqrt (M ^ 2 - s ^ 2) * L) 0 :=
      (((continuous_const.sub (continuous_id.pow 2)).sqrt).mul continuous_const).continuousAt
    have hcos0 : Real.cos (Real.sqrt (M ^ 2 - (0 : ℝ) ^ 2) * L) ≠ 0 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.sqrt_sq hM.le]
      exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne
    have htan2 :
        ContinuousAt (fun s : ℝ ↦ Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L)) 0 := by
      have htan_eq : (fun s : ℝ ↦ Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L)) =
          fun s ↦ Real.sin (Real.sqrt (M ^ 2 - s ^ 2) * L) /
            Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L) :=
        funext fun s ↦ Real.tan_eq_sin_div_cos _
      rw [htan_eq]
      exact (Real.continuous_sin.continuousAt.comp h2).div
        (Real.continuous_cos.continuousAt.comp h2) hcos0
    exact (h1.sqrt.mul htan2).add continuousAt_const
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hF_cont0 ((F 0 + 1) / 2)
    (half_pos hF0_pos)
  set σ₀ := min (σMax / 2) (δ₁ / 2)
  have hσ₀_pos : 0 < σ₀ := lt_min (half_pos hσMax_pos) (half_pos hδ₁_pos)
  have hσ₀_lt_σMax : σ₀ < σMax := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hσMax_pos)
  have hσ₀_lt_M : σ₀ < M := lt_trans hσ₀_lt_σMax hσMax_lt_M
  have hFσ₀_pos : 0 < F σ₀ + 1 := by
    have hdist : dist σ₀ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
    have hmem := hδ₁_ball hdist
    rw [Real.dist_eq, abs_lt] at hmem
    linarith [hmem.1]
  -- Step 2: Choose τ₀ > 0 large enough so that kHat * exp(-σ₀ * τ₀) ≤ min (1/2) ((F σ₀ + 1) / 2)
  set η₀ := min (1 / 2) ((F σ₀ + 1) / 2)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (half_pos hFσ₀_pos)
  set τ₀ := max 1 (Real.log (kHat / η₀) / σ₀)
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨σ₀, τ₀, hσ₀_pos, hτ₀_pos, fun {τ k} hτ hk ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₀_pos hτ
  have hexp_bound : kHat * Real.exp (-σ₀ * τ) ≤ η₀ := by
    have hlog : Real.log (kHat / η₀) ≤ σ₀ * τ := by
      have hdiv : Real.log (kHat / η₀) / σ₀ ≤ τ := (le_max_right 1 _).trans hτ
      have := (div_le_iff₀ hσ₀_pos).mp hdiv
      linarith
    have hdiv_exp : kHat / η₀ ≤ Real.exp (σ₀ * τ) :=
      (Real.log_le_iff_le_exp (div_pos hkHat hη₀_pos)).mp hlog
    rw [neg_mul, Real.exp_neg]
    calc kHat * (Real.exp (σ₀ * τ))⁻¹
        ≤ kHat * (kHat / η₀)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (div_pos hkHat hη₀_pos) hdiv_exp) hkHat.le
      _ = η₀ := by field_simp [hkHat.ne', hη₀_pos.ne']
  -- Step 3: Choose explicit σ₂ ∈ (σ₀, σMax) where tan(√(M² - σ₂²) * L) < -3
  set θ₀ := Real.sqrt (M ^ 2 - σ₀ ^ 2) * L
  have hθ₀_gt : Real.pi / 2 < θ₀ := by
    have hsq : (Real.pi / (2 * L)) ^ 2 < M ^ 2 - σ₀ ^ 2 := by
      have h1 : σ₀ ^ 2 < σMax ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hσ₀_pos, abs_of_pos hσMax_pos]; exact hσ₀_lt_σMax)
      have h2 : σMax ^ 2 = M ^ 2 - (Real.pi / (2 * L)) ^ 2 :=
        Real.sq_sqrt (by nlinarith [div_pos hpi_pos (by positivity : 0 < 2 * L)])
      linarith
    have hlt : Real.pi / (2 * L) < Real.sqrt (M ^ 2 - σ₀ ^ 2) :=
      (Real.lt_sqrt (div_nonneg hpi_pos.le (by positivity))).mpr hsq
    calc Real.pi / 2 = (Real.pi / (2 * L)) * L := by field_simp [hL.ne']
      _ < θ₀ := mul_lt_mul_of_pos_right hlt hL
  have hθ₀_lt : θ₀ < Real.pi := by
    have hlt : Real.sqrt (M ^ 2 - σ₀ ^ 2) < M := by
      rw [Real.sqrt_lt' hM]
      nlinarith
    calc θ₀ < M * L := mul_lt_mul_of_pos_right hlt hL
      _ < Real.pi := hML_hi
  set θ₂ := min ((θ₀ + Real.pi / 2) / 2) (Real.pi / 2 + Real.pi / 12)
  have hθ₂_gt : Real.pi / 2 < θ₂ :=
    lt_min (by linarith) (by linarith)
  have hθ₂_lt_θ₀ : θ₂ < θ₀ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ₂_le : θ₂ ≤ Real.pi / 2 + Real.pi / 12 := min_le_right _ _
  have hθ₂L_pos : 0 < θ₂ / L := div_pos (by linarith [hpi_pos]) hL
  have hθ₂L_lt_M : θ₂ / L < M := by
    rw [div_lt_iff₀ hL]
    linarith [hpi_pos]
  have hsub₂_pos : 0 < M ^ 2 - (θ₂ / L) ^ 2 := by nlinarith
  set σ₂ := Real.sqrt (M ^ 2 - (θ₂ / L) ^ 2)
  have hσ₂_gt_σ₀ : σ₀ < σ₂ := by
    rw [Real.lt_sqrt hσ₀_pos.le]
    have hθ₂L_lt : θ₂ / L < Real.sqrt (M ^ 2 - σ₀ ^ 2) := by
      rw [div_lt_iff₀ hL]; exact hθ₂_lt_θ₀
    have hsq1 : (θ₂ / L) ^ 2 < M ^ 2 - σ₀ ^ 2 :=
      (Real.lt_sqrt hθ₂L_pos.le).mp hθ₂L_lt
    linarith
  have hσ₂_lt_σMax : σ₂ < σMax := by
    rw [Real.sqrt_lt' hσMax_pos]
    have hσMax_sq : σMax ^ 2 = M ^ 2 - (Real.pi / (2 * L)) ^ 2 :=
      Real.sq_sqrt (by nlinarith [div_pos hpi_pos (by positivity : 0 < 2 * L)])
    have h1 : Real.pi / (2 * L) < θ₂ / L := by
      calc Real.pi / (2 * L) = (Real.pi / 2) / L := by ring
        _ < θ₂ / L := div_lt_div_of_pos_right hθ₂_gt hL
    have h2 : (Real.pi / (2 * L)) ^ 2 < (θ₂ / L) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (div_pos hpi_pos (by positivity)), abs_of_pos hθ₂L_pos]
        exact h1)
    linarith
  have hσ₂_lt_M : σ₂ < M := lt_trans hσ₂_lt_σMax hσMax_lt_M
  -- Step 4: Sign check at σ₀ (H > 0) and at σ₂ (H < 0), plus continuity on [σ₀, σ₂]
  have hk_abs : |k| < kHat := abs_lt.mpr hk
  have hden_pos : ∀ s ∈ Icc σ₀ σ₂, 1 / 2 ≤ k * Real.exp (-s * τ) + 1 := by
    intro s hs
    have hexp_le : Real.exp (-s * τ) ≤ Real.exp (-σ₀ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have habs : |k * Real.exp (-s * τ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |k| * Real.exp (-s * τ) ≤ kHat * Real.exp (-σ₀ * τ) :=
            mul_le_mul hk_abs.le hexp_le (Real.exp_pos _).le hkHat.le
        _ ≤ η₀ := hexp_bound
        _ ≤ 1 / 2 := min_le_left _ _
    linarith [(abs_le.mp habs).1]
  have hHσ₀_pos : 0 < delayCharFun L M k τ σ₀ := by
    rw [delayCharFun_rew hσ₀_pos hσ₀_lt_M]
    set x := k * Real.exp (-σ₀ * τ)
    have hx_le : x ≤ η₀ := by
      calc x ≤ |x| := le_abs_self x
        _ = |k| * Real.exp (-σ₀ * τ) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ kHat * Real.exp (-σ₀ * τ) :=
            mul_le_mul_of_nonneg_right hk_abs.le (Real.exp_pos _).le
        _ ≤ η₀ := hexp_bound
    have hx_den : 0 < x + 1 := by linarith [hden_pos σ₀ ⟨le_rfl, hσ₂_gt_σ₀.le⟩]
    have hη_den : 0 < η₀ + 1 := by linarith
    have hfrac1 : (x - 1) / (x + 1) ≤ (η₀ - 1) / (η₀ + 1) := by
      rw [div_le_div_iff₀ hx_den hη_den]
      linarith
    have hfrac2 : (η₀ - 1) / (η₀ + 1) < F σ₀ := by
      rw [div_lt_iff₀ hη_den]
      have h1 : η₀ ≤ (F σ₀ + 1) / 2 := min_le_right _ _
      nlinarith
    dsimp only [F] at hfrac2
    linarith
  have hHσ₂_neg : delayCharFun L M k τ σ₂ < 0 :=
    delayCharFun_neg_at_sigma2 hL hM hθ₂_gt hθ₂_le hθ₂L_lt_M
      (hden_pos σ₂ ⟨hσ₂_gt_σ₀.le, le_rfl⟩)
  -- Step 5: Continuity on [σ₀, σ₂] and Intermediate Value Theorem
  have hω₂_eq : Real.sqrt (M ^ 2 - σ₂ ^ 2) * L = θ₂ := by
    have hsq : σ₂ ^ 2 = M ^ 2 - (θ₂ / L) ^ 2 := Real.sq_sqrt hsub₂_pos.le
    have hsub : M ^ 2 - σ₂ ^ 2 = (θ₂ / L) ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq hθ₂L_pos.le]
    exact div_mul_cancel₀ θ₂ hL.ne'
  have hcos_ne : ∀ s ∈ Icc σ₀ σ₂, Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L) ≠ 0 :=
    fun s hs ↦ cos_sqrt_sub_sq_mul_ne_zero_of_mem_Icc hL hσ₀_pos.le
      hθ₂_gt hθ₀_lt rfl hω₂_eq hs.1 hs.2
  have hH_cont : ContinuousOn (delayCharFun L M k τ) (Icc σ₀ σ₂) :=
    continuousOn_delayCharFun hσ₀_pos hσ₂_lt_M hcos_ne fun s hs ↦ by linarith [hden_pos s hs]
  obtain ⟨σ, hσ_mem, hσ_root⟩ := intermediate_value_Icc' hσ₂_gt_σ₀.le hH_cont
    ⟨hHσ₂_neg.le, hHσ₀_pos.le⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ₀_pos hσ_mem.1
  have hσ_lt : σ < M := lt_of_le_of_lt hσ_mem.2 hσ₂_lt_M
  have hden_σ : k * Real.exp (-σ * τ) + 1 ≠ 0 := by linarith [hden_pos σ hσ_mem]
  obtain ⟨hsol, hg0, E₀, hE₀_pos, hE_growth⟩ :=
    isDelayedBastinCoronSol_of_delayCharFun_eq_zero hL hτ_pos hσ_pos hσ_lt
      (hcos_ne σ hσ_mem) hden_σ hσ_root
  exact ⟨σ, _, _, hσ_mem.1, hsol, hg0, E₀, hE₀_pos, hE_growth⟩

/-- **Proposition 5 (`main.tex:1213-1230`, non-stabilizability form)**: for any
$\hat{k} > 0$ and $\mathcal{M} L \in (\frac{3}{4}\pi, \pi)$ (Eq. (11)),
there exists $\tau_0 > 0$ such that for all time delays $\tau \ge \tau_0$ and all feedback gains
$k \in (-\hat{k}, \hat{k})$, the delayed Bastin--Coron closed-loop system is not exponentially
$L^2$-stable. -/
theorem bastinCoron_delay_not_exponentiallyStable
    {L M kHat : ℝ} (hL : 0 < L) (hM : 0 < M) (hkHat : 0 < kHat)
    (hML_lo : (3 / 4) * Real.pi < M * L) (hML_hi : M * L < Real.pi) :
    ∃ τ₀ > 0, ∀ {τ k : ℝ}, τ₀ ≤ τ → k ∈ Ioo (-kHat) kHat →
      ¬ IsExponentiallyStableDelayedBastinCoron L M k τ := by
  obtain ⟨σ₀, τ₀, hσ₀_pos, hτ₀_pos, hdestab⟩ :=
    bastinCoron_delay_destabilization hL hM hkHat hML_lo hML_hi
  refine ⟨τ₀, hτ₀_pos, fun {τ k} hτ hk hstab ↦ ?_⟩
  obtain ⟨σ, δPos, δNeg, hσ_ge, hsol, _, E₀, hE₀_pos, hE_growth⟩ := hdestab hτ hk
  obtain ⟨C, γ, hC_pos, hγ_pos, hdecay⟩ := hstab
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ₀_pos hσ_ge
  have hrate_pos : 0 < 2 * σ + γ := by linarith
  set H₀ : ℝ :=
    ((1 / 2) * ∫ x in (0 : ℝ)..L, ((δPos (2 * τ) x) ^ 2 + (δNeg (2 * τ) x) ^ 2)) +
      (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2
  set K : ℝ := C * Real.exp (2 * γ * τ) * (|H₀| + 1) / E₀
  have hK_pos : 0 < K := by positivity
  set t := max (2 * τ) ((Real.log K + 1) / (2 * σ + γ))
  have ht_ge : 2 * τ ≤ t := le_max_left _ _
  have hineq := hdecay δPos δNeg hsol t ht_ge
  rw [hE_growth t] at hineq
  change E₀ * Real.exp (2 * σ * t) ≤ C * Real.exp (-γ * (t - 2 * τ)) * H₀ at hineq
  have hH₀_le : H₀ ≤ |H₀| + 1 := by linarith [le_abs_self H₀]
  have hbound : Real.exp (2 * σ * t) * E₀ ≤ K * Real.exp (-γ * t) * E₀ := by
    have hmul : C * Real.exp (-γ * (t - 2 * τ)) * H₀ ≤
        C * Real.exp (-γ * (t - 2 * τ)) * (|H₀| + 1) :=
      mul_le_mul_of_nonneg_left hH₀_le (by positivity)
    have hrew : C * Real.exp (-γ * (t - 2 * τ)) * (|H₀| + 1) = K * Real.exp (-γ * t) * E₀ := by
      have hexp : Real.exp (-γ * (t - 2 * τ)) = Real.exp (-γ * t) * Real.exp (2 * γ * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      dsimp only [K]
      field_simp [hE₀_pos.ne']
    linarith [mul_comm E₀ (Real.exp (2 * σ * t))]
  have hexp_le : Real.exp (2 * σ * t) ≤ K * Real.exp (-γ * t) :=
    le_of_mul_le_mul_right hbound hE₀_pos
  have hprod_le : Real.exp ((2 * σ + γ) * t) ≤ K := by
    have h1 : Real.exp (2 * σ * t) * Real.exp (γ * t) ≤
        (K * Real.exp (-γ * t)) * Real.exp (γ * t) :=
      mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    have hLhs : Real.exp (2 * σ * t) * Real.exp (γ * t) = Real.exp ((2 * σ + γ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hRhs : (K * Real.exp (-γ * t)) * Real.exp (γ * t) = K := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hK_lt : K < Real.exp ((2 * σ + γ) * t) := by
    have ht_log : Real.log K + 1 ≤ (2 * σ + γ) * t := by
      have hle : (Real.log K + 1) / (2 * σ + γ) ≤ t := le_max_right _ _
      have := (div_le_iff₀ hrate_pos).mp hle
      linarith
    have hlt : Real.log K < (2 * σ + γ) * t := by linarith
    exact (Real.log_lt_iff_lt_exp hK_pos).mp hlt
  linarith

/-! ### 5. Lyapunov--Krasovskii Stability Witness for Zero Source Term -/

private lemma continuousOn_spatial_derivWithin_of_contDiffOn {L : ℝ} (hL : 0 < L)
    {δ : ℝ → ℝ → ℝ} (hδ : ContDiffOn ℝ 1 (Function.uncurry δ) (Ici 0 ×ˢ Icc 0 L)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ δ p.1 y) (Icc 0 L) p.2)
      (Ici 0 ×ˢ Icc 0 L) := by
  have hU : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) L) :=
    (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc hL)
  have hfderiv : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry δ) (Ici 0 ×ˢ Icc 0 L) p (0, 1))
      (Ici 0 ×ˢ Icc 0 L) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hδ.continuousOn_fderivWithin hU le_rfl)
  refine hfderiv.congr fun p hp ↦ ?_
  rcases p with ⟨s, x⟩
  have hhasf : HasFDerivWithinAt (Function.uncurry δ)
      (fderivWithin ℝ (Function.uncurry δ) (Ici 0 ×ˢ Icc 0 L) (s, x))
      (Ici 0 ×ˢ Icc 0 L) (s, x) :=
    (hδ.differentiableOn one_ne_zero (s, x) hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (s, y)) ((0 : ℝ), (1 : ℝ)) (Icc 0 L) x :=
    (HasDerivAt.prodMk (hasDerivAt_const x s) (hasDerivAt_id x)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun y : ℝ ↦ δ s y)
      ((fderivWithin ℝ (Function.uncurry δ) (Ici 0 ×ˢ Icc 0 L) (s, x)) (0, 1)) (Icc 0 L) x :=
    hhasf.comp_hasDerivWithinAt_of_eq x hline (fun _ hy ↦ ⟨hp.1, hy⟩) rfl
  exact hcomp.derivWithin (uniqueDiffOn_Icc hL x hp.2)

private lemma hasDerivWithinAt_intervalIntegral_Icc {L a b : ℝ} (hL : 0 < L)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 L))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc 0 L))
    (hF_deriv : ∀ s ∈ Icc a b, ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun r ↦ F r x) (F' s x) (Icc a b) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ x in (0 : ℝ)..L, F r x) (∫ x in (0 : ℝ)..L, F' t x)
      (Icc a b) t := by
  have hK_comp : IsCompact (Icc a b ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
  have hlip : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc a b, |F s x - F t x| ≤ C * |s - t| := by
    intro x hx s hs
    have hd : ∀ r ∈ Icc a b, HasDerivWithinAt (fun u ↦ F u x) (F' r x) (Icc a b) r :=
      fun r hr ↦ hF_deriv r hr x hx
    have hbd : ∀ r ∈ Icc a b, ‖F' r x‖ ≤ C := fun r hr ↦ hC (r, x) ⟨hr, hx⟩
    simpa [Real.norm_eq_abs, Real.dist_eq, dist_eq_norm] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd ht hs
  have hslice_cont : ∀ s ∈ Icc a b, ContinuousOn (fun x ↦ F s x) (Icc 0 L) := fun s hs ↦
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hs, hx⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIoc_eq : ∀ s ∈ Icc a b, (∫ x in (0 : ℝ)..L, F s x) = ∫ x in Ioc 0 L, F s x :=
    fun s _ ↦ intervalIntegral.integral_of_le hL.le
  rw [intervalIntegral.integral_of_le hL.le]
  have hslope_eq : ∀ s ∈ Icc a b \ {t},
      slope (fun u ↦ ∫ x in (0 : ℝ)..L, F u x) t s =
        ∫ x in Ioc 0 L, (s - t)⁻¹ * (F s x - F t x) := by
    intro s hs
    have hFs_int : IntegrableOn (fun x ↦ F s x) (Ioc 0 L) volume :=
      (hslice_cont s hs.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hFt_int : IntegrableOn (fun x ↦ F t x) (Ioc 0 L) volume :=
      (hslice_cont t ht).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [slope_def_field, hIoc_eq s hs.1, hIoc_eq t ht, ← integral_sub hFs_int hFt_int,
      div_eq_inv_mul, ← smul_eq_mul, ← integral_smul]
    simp only [smul_eq_mul]
  refine (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 L))
    (F := fun s x ↦ (s - t)⁻¹ * (F s x - F t x)) (f := fun x ↦ F' t x) (bound := fun _ ↦ C)
    (l := 𝓝[Icc a b \ {t}] t) ?_ ?_ ?_ ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((continuousOn_const.mul ((hslice_cont s hs.1).sub (hslice_cont t ht))).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs.2)
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    calc |s - t|⁻¹ * |F s x - F t x|
        ≤ |s - t|⁻¹ * (C * |s - t|) :=
          mul_le_mul_of_nonneg_left (hlip x (Ioc_subset_Icc_self hx) s hs.1) (by positivity)
      _ = C := by field_simp [hne]
  · exact integrableOn_const (C := C) measure_Ioc_lt_top.ne eNorm_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hF_deriv t ht x (Ioc_subset_Icc_self hx))
    refine hd.congr fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul, mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hslope_eq s hs).symm

private lemma hasDerivWithinAt_delayWeightedSpatial {L k τ α T : ℝ}
    {δPos δNeg : ℝ → ℝ → ℝ} (hsol : IsDelayedBastinCoronSol L 0 k τ δPos δNeg)
    {s : ℝ} (hs : s ∈ Icc (2 * τ) T) :
    HasDerivWithinAt
      (fun r ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
        (Real.exp (-α * x) * (δPos r x) ^ 2 + Real.exp (α * (x - 2 * L)) * (δNeg r x) ^ 2))
      (-α * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
          (Real.exp (-α * x) * (δPos s x) ^ 2 + Real.exp (α * (x - 2 * L)) * (δNeg s x) ^ 2)) +
        (1 / 2) * (δPos s 0) ^ 2 - (1 / 2) * Real.exp (-2 * α * L) * (δNeg s 0) ^ 2)
      (Icc (2 * τ) T) s := by
  rcases hsol with ⟨⟨hL, hτ⟩, hC1Pos, hC1Neg, hpde, _, hbcL⟩
  have hsub_Ici : Icc (2 * τ) T ⊆ Ici (0 : ℝ) := fun r hr ↦ show (0 : ℝ) ≤ r by linarith [hr.1]
  have hsub_prod : Icc (2 * τ) T ×ˢ Icc 0 L ⊆ Ici 0 ×ˢ Icc 0 L :=
    prod_mono hsub_Ici subset_rfl
  let F : ℝ → ℝ → ℝ := fun r x ↦
    Real.exp (-α * x) * (δPos r x) ^ 2 + Real.exp (α * (x - 2 * L)) * (δNeg r x) ^ 2
  let dPos : ℝ → ℝ → ℝ := fun r x ↦ derivWithin (fun y ↦ δPos r y) (Icc 0 L) x
  let dNeg : ℝ → ℝ → ℝ := fun r x ↦ derivWithin (fun y ↦ δNeg r y) (Icc 0 L) x
  let F' : ℝ → ℝ → ℝ := fun r x ↦
    2 * Real.exp (-α * x) * δPos r x * (-dPos r x) +
      2 * Real.exp (α * (x - 2 * L)) * δNeg r x * dNeg r x
  have hPos_cont : ContinuousOn (Function.uncurry δPos) (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    hC1Pos.continuousOn.mono hsub_prod
  have hNeg_cont : ContinuousOn (Function.uncurry δNeg) (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    hC1Neg.continuousOn.mono hsub_prod
  have hdPos_cont : ContinuousOn (Function.uncurry dPos) (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    (continuousOn_spatial_derivWithin_of_contDiffOn hL hC1Pos).mono hsub_prod
  have hdNeg_cont : ContinuousOn (Function.uncurry dNeg) (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    (continuousOn_spatial_derivWithin_of_contDiffOn hL hC1Neg).mono hsub_prod
  have hw1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-α * p.2)) (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    by fun_prop
  have hw2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (α * (p.2 - 2 * L)))
      (Icc (2 * τ) T ×ˢ Icc 0 L) := by fun_prop
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    (hw1_cont.mul (hPos_cont.pow 2)).add (hw2_cont.mul (hNeg_cont.pow 2))
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc (2 * τ) T ×ˢ Icc 0 L) :=
    (((continuousOn_const.mul hw1_cont).mul hPos_cont).mul hdPos_cont.neg).add
      (((continuousOn_const.mul hw2_cont).mul hNeg_cont).mul hdNeg_cont)
  have hF_deriv : ∀ r ∈ Icc (2 * τ) T, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun u ↦ F u x) (F' r x) (Icc (2 * τ) T) r := by
    intro r hr x hx
    have h1 : HasDerivWithinAt (fun u ↦ δPos u x) (-dPos r x) (Icc (2 * τ) T) r :=
      ((hpde r (hsub_Ici hr) x hx).1.mono hsub_Ici).congr_deriv (by dsimp only [dPos]; ring)
    have h2 : HasDerivWithinAt (fun u ↦ δNeg u x) (dNeg r x) (Icc (2 * τ) T) r :=
      ((hpde r (hsub_Ici hr) x hx).2.mono hsub_Ici).congr_deriv (by dsimp only [dNeg]; ring)
    have hsq1 : HasDerivWithinAt (fun u ↦ (δPos u x) ^ 2) (2 * δPos r x * (-dPos r x))
        (Icc (2 * τ) T) r :=
      (h1.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
    have hsq2 : HasDerivWithinAt (fun u ↦ (δNeg u x) ^ 2) (2 * δNeg r x * dNeg r x)
        (Icc (2 * τ) T) r :=
      (h2.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
    exact ((hsq1.const_mul (Real.exp (-α * x))).add
      (hsq2.const_mul (Real.exp (α * (x - 2 * L))))).congr_deriv (by dsimp only [F']; ring)
  have hleib : HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, F r x)
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, F' s x) (Icc (2 * τ) T) s :=
    (hasDerivWithinAt_intervalIntegral_Icc hL hF_cont hF'_cont hF_deriv hs).const_mul (1 / 2)
  -- Evaluate `∫ x in 0..L, F' s x` via FTC on `g x = -e^{-αx} δ₊(s, x)^2 + e^{α(x-2L)} δ₋(s, x)^2`
  let g : ℝ → ℝ := fun x ↦
    -Real.exp (-α * x) * (δPos s x) ^ 2 + Real.exp (α * (x - 2 * L)) * (δNeg s x) ^ 2
  have hg_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt g (α * F s x + F' s x) (Icc 0 L) x := by
    intro x hx
    have hs0 : s ∈ Ici (0 : ℝ) := hsub_Ici hs
    have hPos_x : HasDerivWithinAt (fun y ↦ δPos s y) (dPos s x) (Icc 0 L) x :=
      ((hC1Pos.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy ↦ ⟨hs0, hy⟩)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hNeg_x : HasDerivWithinAt (fun y ↦ δNeg s y) (dNeg s x) (Icc 0 L) x :=
      ((hC1Neg.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy ↦ ⟨hs0, hy⟩)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hexp1 : HasDerivWithinAt (fun y ↦ -Real.exp (-α * y)) (α * Real.exp (-α * x))
        (Icc 0 L) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -α * y) (-α) x := by
        simpa using (hasDerivAt_id x).const_mul (-α)
      exact hlin.exp.fun_neg.hasDerivWithinAt.congr_deriv (by ring)
    have hexp2 : HasDerivWithinAt (fun y ↦ Real.exp (α * (y - 2 * L)))
        (α * Real.exp (α * (x - 2 * L))) (Icc 0 L) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ α * (y - 2 * L)) α x := by
        simpa using ((hasDerivAt_id x).sub_const (2 * L)).const_mul α
      exact hlin.exp.hasDerivWithinAt.congr_deriv (by ring)
    have hsq1 : HasDerivWithinAt (fun y ↦ (δPos s y) ^ 2) (2 * δPos s x * dPos s x)
        (Icc 0 L) x :=
      (hPos_x.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
    have hsq2 : HasDerivWithinAt (fun y ↦ (δNeg s y) ^ 2) (2 * δNeg s x * dNeg s x)
        (Icc 0 L) x :=
      (hNeg_x.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
    exact ((hexp1.mul hsq1).add (hexp2.mul hsq2)).congr_deriv (by dsimp only [F, F']; ring)
  have hF_int : IntervalIntegrable (fun x ↦ F s x) volume 0 L :=
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨hs, hx⟩).intervalIntegrable_of_Icc hL.le
  have hF'_int : IntervalIntegrable (fun x ↦ F' s x) volume 0 L :=
    (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨hs, hx⟩).intervalIntegrable_of_Icc hL.le
  have hftc : ∫ x in (0 : ℝ)..L, (α * F s x + F' s x) = g L - g 0 := by
    have hcont_g : ContinuousOn g (Icc 0 L) := fun x hx ↦ (hg_deriv x hx).continuousWithinAt
    have hderiv_Ioo : ∀ x ∈ Ioo 0 L, HasDerivAt g (α * F s x + F' s x) x := fun x hx ↦
      (hg_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hcont_g hderiv_Ioo
      ((hF_int.const_mul α).add hF'_int)
  have hgL_eq : g L = 0 := by
    dsimp only [g]
    rw [hbcL s (hsub_Ici hs)]
    have hexp_eq : α * (L - 2 * L) = -α * L := by ring
    rw [hexp_eq]; ring
  have hg0_eq : g 0 = -(δPos s 0) ^ 2 + Real.exp (-2 * α * L) * (δNeg s 0) ^ 2 := by
    dsimp only [g]
    have hexp_eq : α * (0 - 2 * L) = -2 * α * L := by ring
    rw [mul_zero, Real.exp_zero, hexp_eq]; ring
  have hadd_eq : ∫ x in (0 : ℝ)..L, (α * F s x + F' s x) =
      α * (∫ x in (0 : ℝ)..L, F s x) + ∫ x in (0 : ℝ)..L, F' s x := by
    rw [intervalIntegral.integral_add (hF_int.const_mul α) hF'_int,
      intervalIntegral.integral_const_mul]
  have hint_F' : ∫ x in (0 : ℝ)..L, F' s x =
      -α * (∫ x in (0 : ℝ)..L, F s x) + (δPos s 0) ^ 2 -
        Real.exp (-2 * α * L) * (δNeg s 0) ^ 2 := by
    linarith [hftc, hadd_eq, hgL_eq, hg0_eq]
  refine hleib.congr_deriv ?_
  rw [hint_F']
  ring

private lemma hasDerivAt_delayWindowIntegral {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) {s : ℝ} (hs : 2 * τ ≤ s) :
    HasDerivAt (fun r ↦ ∫ u in (r - τ)..r, φ u) (φ s - φ (s - τ)) s := by
  have hs_pos : 0 < s := by linarith
  have hsτ_pos : 0 < s - τ := by linarith
  have hφ_Ioi : ContinuousOn φ (Ioi 0) := hφ.mono Ioi_subset_Ici_self
  have hcont_s : ContinuousAt φ s := hφ.continuousAt (Ici_mem_nhds hs_pos)
  have hcont_sτ : ContinuousAt φ (s - τ) := hφ.continuousAt (Ici_mem_nhds hsτ_pos)
  have hint_s : IntervalIntegrable φ volume 0 s :=
    (hφ.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs_pos.le
  have hint_sτ : IntervalIntegrable φ volume 0 (s - τ) :=
    (hφ.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hsτ_pos.le
  have hd1 : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, φ u) (φ s) s :=
    intervalIntegral.integral_hasDerivAt_right hint_s
      (hφ_Ioi.stronglyMeasurableAtFilter isOpen_Ioi s hs_pos) hcont_s
  have hd2_base : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, φ u) (φ (s - τ)) (s - τ) :=
    intervalIntegral.integral_hasDerivAt_right hint_sτ
      (hφ_Ioi.stronglyMeasurableAtFilter isOpen_Ioi (s - τ) hsτ_pos) hcont_sτ
  have hd2 : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..(r - τ), φ u) (φ (s - τ)) s := by
    have hcomp := hd2_base.comp s ((hasDerivAt_id s).sub_const τ)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hdiff := hd1.fun_sub hd2
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : τ < s)] with r hr
  have hrτ_pos : 0 ≤ r - τ := by linarith [mem_Ioi.mp hr]
  have h1 : IntervalIntegrable φ volume 0 (r - τ) :=
    (hφ.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hrτ_pos
  have h2 : IntervalIntegrable φ volume (r - τ) r :=
    (hφ.mono (t := Icc (r - τ) r) fun _ hu ↦ le_trans hrτ_pos hu.1).intervalIntegrable_of_Icc
      (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

private lemma le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc_shifted {f f' : ℝ → ℝ} {γ a b : ℝ}
    (hab : a ≤ b) (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hle : ∀ s ∈ Icc a b, f' s ≤ -γ * f s) :
    f b ≤ Real.exp (-γ * (b - a)) * f a := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (γ * (s - a))
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun s hs ↦ (hf s hs).continuousWithinAt.mul (by fun_prop)
  have hg_deriv : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt g ((f' s + γ * f s) * Real.exp (γ * (s - a))) (interior (Icc a b)) s := by
    intro s hs
    have hsIcc : s ∈ Icc a b := interior_subset hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (γ * (r - a)))
        (γ * Real.exp (γ * (s - a))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ γ * (r - a)) γ s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul γ
      exact hlin.exp.congr_deriv (by ring)
    exact (((hf s hsIcc).mono interior_subset).mul hexp.hasDerivWithinAt).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hle s (interior_subset hs)])
        (Real.exp_pos _).le
  have hgb : g b ≤ g a := hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hmul : g b * Real.exp (-γ * (b - a)) ≤ g a * Real.exp (-γ * (b - a)) :=
    mul_le_mul_of_nonneg_right hgb (Real.exp_pos _).le
  have hexp_cancel : Real.exp (γ * (b - a)) * Real.exp (-γ * (b - a)) = 1 := by
    rw [← Real.exp_add]
    have hzero : γ * (b - a) + -γ * (b - a) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hga : g a = f a := by simp [g]
  have hgb_eq : g b * Real.exp (-γ * (b - a)) = f b := by
    dsimp only [g]
    rw [mul_assoc, hexp_cancel, mul_one]
  rw [hga, hgb_eq, mul_comm] at hmul
  exact hmul

/-- Non-vacuity witness for `IsExponentiallyStableDelayedBastinCoron`: with zero source term
$\mathcal{M} = 0$, every delayed Bastin--Coron system with $L > 0$, $\tau > 0$, and contractive
boundary feedback gain $|k| < 1$ is exponentially $L^2$-stable (via a weighted
Lyapunov--Krasovskii functional). -/
theorem bastinCoron_delay_exponentiallyStable_of_zero_source {L k τ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hk : |k| < 1) :
    IsExponentiallyStableDelayedBastinCoron L 0 k τ := by
  -- Step 1: Choose decay rate α > 0 with k^2 ≤ exp (-α * (2 * L + τ))
  have hα_ex : ∃ α : ℝ, 0 < α ∧ k ^ 2 ≤ Real.exp (-α * (2 * L + τ)) := by
    by_cases hk0 : k = 0
    · refine ⟨1, one_pos, ?_⟩
      subst hk0
      simpa using (Real.exp_pos _).le
    · have hk_pos : 0 < |k| := abs_pos.mpr hk0
      have hlog_neg : Real.log |k| < 0 := Real.log_neg hk_pos hk
      have hden_pos : 0 < 2 * L + τ := by linarith
      refine ⟨(-2 * Real.log |k|) / (2 * L + τ), div_pos (by linarith) hden_pos, ?_⟩
      have hexp_arg : -((-2 * Real.log |k|) / (2 * L + τ)) * (2 * L + τ) =
          Real.log |k| + Real.log |k| := by
        field_simp [hden_pos.ne']
        ring
      rw [hexp_arg, Real.exp_add, Real.exp_log hk_pos, ← sq, sq_abs]
  obtain ⟨α, hα_pos, hk_le⟩ := hα_ex
  refine ⟨Real.exp (2 * α * L), α, Real.exp_pos _, hα_pos, fun δPos δNeg hsol t ht ↦ ?_⟩
  rcases hsol with ⟨_, hC1Pos, hC1Neg, hpde, hbc0, hbcL⟩
  have hsol' : IsDelayedBastinCoronSol L 0 k τ δPos δNeg :=
    ⟨⟨hL, hτ⟩, hC1Pos, hC1Neg, hpde, hbc0, hbcL⟩
  -- Define weighted spatial energy V, delay history functional W, and unweighted energy E
  let E : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, ((δPos r x) ^ 2 + (δNeg r x) ^ 2)
  let V : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
    (Real.exp (-α * x) * (δPos r x) ^ 2 + Real.exp (α * (x - 2 * L)) * (δNeg r x) ^ 2)
  let φ : ℝ → ℝ := fun u ↦ Real.exp (α * u) * (δNeg u 0) ^ 2
  let W : ℝ → ℝ := fun r ↦
    (1 / 2 : ℝ) * Real.exp (-2 * α * L) * Real.exp (-α * r) * ∫ u in (r - τ)..r, φ u
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    have hNeg0 : ContinuousOn (fun u ↦ δNeg u 0) (Ici 0) :=
      hC1Neg.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun u hu ↦ ⟨hu, ⟨le_rfl, hL.le⟩⟩
    exact (Continuous.continuousOn (by fun_prop)).mul (hNeg0.pow 2)
  -- Step 2: Differentiate V + W on [2τ, t] and apply exponential Grönwall comparison
  have hV_deriv : ∀ s ∈ Icc (2 * τ) t,
      HasDerivWithinAt V
        (-α * V s + (1 / 2) * (δPos s 0) ^ 2 - (1 / 2) * Real.exp (-2 * α * L) * (δNeg s 0) ^ 2)
        (Icc (2 * τ) t) s :=
    fun s hs ↦ hasDerivWithinAt_delayWeightedSpatial hsol' hs
  have hW_deriv : ∀ s ∈ Icc (2 * τ) t,
      HasDerivWithinAt W
        (-α * W s + (1 / 2) * Real.exp (-2 * α * L) * (δNeg s 0) ^ 2 -
          (1 / 2) * Real.exp (-α * (2 * L + τ)) * (δNeg (s - τ) 0) ^ 2)
        (Icc (2 * τ) t) s := by
    intro s hs
    have hwin := hasDerivAt_delayWindowIntegral hτ hφ_cont hs.1
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      exact hlin.exp.congr_deriv (by ring)
    have hprod := (hexp.fun_mul hwin).const_mul ((1 / 2 : ℝ) * Real.exp (-2 * α * L))
    have hW_eq : (fun r ↦ (1 / 2 : ℝ) * Real.exp (-2 * α * L) *
        (Real.exp (-α * r) * ∫ u in (r - τ)..r, φ u)) = W := by
      funext r; dsimp only [W]; ring
    rw [hW_eq] at hprod
    refine hprod.hasDerivWithinAt.congr_deriv ?_
    have he1 : Real.exp (-α * s) * Real.exp (α * s) = 1 := by
      rw [← Real.exp_add]; simp
    have he2 : Real.exp (-2 * α * L) * (Real.exp (-α * s) * Real.exp (α * (s - τ))) =
        Real.exp (-α * (2 * L + τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [W, φ]
    calc (1 / 2 : ℝ) * Real.exp (-2 * α * L) *
          ((-α * Real.exp (-α * s)) * (∫ u in (s - τ)..s, Real.exp (α * u) * (δNeg u 0) ^ 2) +
            Real.exp (-α * s) *
              (Real.exp (α * s) * (δNeg s 0) ^ 2 - Real.exp (α * (s - τ)) * (δNeg (s - τ) 0) ^ 2))
        = -α * ((1 / 2 : ℝ) * Real.exp (-2 * α * L) * Real.exp (-α * s) *
            ∫ u in (s - τ)..s, Real.exp (α * u) * (δNeg u 0) ^ 2) +
          (1 / 2 : ℝ) * Real.exp (-2 * α * L) * (Real.exp (-α * s) * Real.exp (α * s)) *
            (δNeg s 0) ^ 2 -
          (1 / 2 : ℝ) * (Real.exp (-2 * α * L) * (Real.exp (-α * s) * Real.exp (α * (s - τ)))) *
            (δNeg (s - τ) 0) ^ 2 := by ring
      _ = _ := by rw [he1, mul_one, he2]
  have hVW_decay : V t + W t ≤ Real.exp (-α * (t - 2 * τ)) * (V (2 * τ) + W (2 * τ)) := by
    refine le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc_shifted ht
      (fun s hs ↦ (hV_deriv s hs).add (hW_deriv s hs)) (fun s hs ↦ ?_)
    have hbc : δPos s 0 = k * δNeg (s - τ) 0 := hbc0 s hs.1
    have hbd : (δPos s 0) ^ 2 ≤ Real.exp (-α * (2 * L + τ)) * (δNeg (s - τ) 0) ^ 2 := by
      rw [hbc, mul_pow]
      exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
    dsimp only [Pi.add_apply]
    linarith
  -- Step 3: Compare V and W against unweighted L^2 energy E and history integral
  have hslice_int : ∀ r ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun x ↦ (δPos r x) ^ 2 + (δNeg r x) ^ 2) volume 0 L ∧
      IntervalIntegrable
        (fun x ↦ Real.exp (-α * x) * (δPos r x) ^ 2 +
          Real.exp (α * (x - 2 * L)) * (δNeg r x) ^ 2) volume 0 L := by
    intro r hr
    have hP : ContinuousOn (fun x ↦ δPos r x) (Icc 0 L) :=
      hC1Pos.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hr, hx⟩
    have hN : ContinuousOn (fun x ↦ δNeg r x) (Icc 0 L) :=
      hC1Neg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hr, hx⟩
    refine ⟨((hP.pow 2).add (hN.pow 2)).intervalIntegrable_of_Icc hL.le, ?_⟩
    exact (((Continuous.continuousOn (by fun_prop)).mul (hP.pow 2)).add
      ((Continuous.continuousOn (by fun_prop)).mul (hN.pow 2))).intervalIntegrable_of_Icc hL.le
  have hE_le_V : Real.exp (-2 * α * L) * E t ≤ V t := by
    have ht0 : t ∈ Ici (0 : ℝ) := show (0 : ℝ) ≤ t by linarith
    have ⟨hIntE, hIntV⟩ := hslice_int t ht0
    have hint : ∫ x in (0 : ℝ)..L, Real.exp (-2 * α * L) * ((δPos t x) ^ 2 + (δNeg t x) ^ 2) ≤
        ∫ x in (0 : ℝ)..L, (Real.exp (-α * x) * (δPos t x) ^ 2 +
          Real.exp (α * (x - 2 * L)) * (δNeg t x) ^ 2) := by
      refine intervalIntegral.integral_mono_on hL.le (hIntE.const_mul _) hIntV fun x hx ↦ ?_
      have h1 : Real.exp (-2 * α * L) ≤ Real.exp (-α * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
      have h2 : Real.exp (-2 * α * L) ≤ Real.exp (α * (x - 2 * L)) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
      nlinarith [sq_nonneg (δPos t x), sq_nonneg (δNeg t x)]
    rw [intervalIntegral.integral_const_mul] at hint
    dsimp only [E, V]
    linarith
  have hWt_nonneg : 0 ≤ W t := by
    have hint : 0 ≤ ∫ u in (t - τ)..t, φ u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    exact mul_nonneg (by positivity) hint
  have hV2τ_le : V (2 * τ) ≤ E (2 * τ) := by
    have h2τ0 : 2 * τ ∈ Ici (0 : ℝ) := show (0 : ℝ) ≤ 2 * τ by linarith
    have ⟨hIntE, hIntV⟩ := hslice_int (2 * τ) h2τ0
    have hint : ∫ x in (0 : ℝ)..L, (Real.exp (-α * x) * (δPos (2 * τ) x) ^ 2 +
          Real.exp (α * (x - 2 * L)) * (δNeg (2 * τ) x) ^ 2) ≤
        ∫ x in (0 : ℝ)..L, ((δPos (2 * τ) x) ^ 2 + (δNeg (2 * τ) x) ^ 2) := by
      refine intervalIntegral.integral_mono_on hL.le hIntV hIntE fun x hx ↦ ?_
      have h1 : Real.exp (-α * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
      have h2 : Real.exp (α * (x - 2 * L)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hx.2])
      nlinarith [sq_nonneg (δPos (2 * τ) x), sq_nonneg (δNeg (2 * τ) x)]
    dsimp only [V, E]
    linarith
  have hW2τ_le : W (2 * τ) ≤ (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2 := by
    have hNeg0_sq : IntervalIntegrable (fun u ↦ (δNeg u 0) ^ 2) volume τ (2 * τ) := by
      have hNeg0 : ContinuousOn (fun u ↦ δNeg u 0) (Icc τ (2 * τ)) :=
        hC1Neg.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun u hu ↦ ⟨show (0 : ℝ) ≤ u by linarith [hu.1], ⟨le_rfl, hL.le⟩⟩
      exact (hNeg0.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hφ_int : IntervalIntegrable φ volume τ (2 * τ) :=
      (hφ_cont.mono (t := Icc τ (2 * τ)) fun u hu ↦
        show (0 : ℝ) ≤ u by linarith [hu.1]).intervalIntegrable_of_Icc (by linarith)
    have hint : ∫ u in τ..(2 * τ), φ u ≤
        ∫ u in τ..(2 * τ), Real.exp (α * (2 * τ)) * (δNeg u 0) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) hφ_int (hNeg0_sq.const_mul _)
        fun u hu ↦ ?_
      have he : Real.exp (α * u) ≤ Real.exp (α * (2 * τ)) :=
        Real.exp_le_exp.mpr (by nlinarith [hu.2])
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hint
    have hsub_eq : 2 * τ - τ = τ := by ring
    have he_cancel : Real.exp (-α * (2 * τ)) * Real.exp (α * (2 * τ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : W (2 * τ) ≤ (1 / 2) * Real.exp (-2 * α * L) *
        ∫ u in τ..(2 * τ), (δNeg u 0) ^ 2 := by
      dsimp only [W]
      rw [hsub_eq]
      calc (1 / 2 : ℝ) * Real.exp (-2 * α * L) * Real.exp (-α * (2 * τ)) *
            ∫ u in τ..(2 * τ), φ u
          ≤ (1 / 2 : ℝ) * Real.exp (-2 * α * L) * Real.exp (-α * (2 * τ)) *
              (Real.exp (α * (2 * τ)) * ∫ u in τ..(2 * τ), (δNeg u 0) ^ 2) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = (1 / 2 : ℝ) * Real.exp (-2 * α * L) *
              (Real.exp (-α * (2 * τ)) * Real.exp (α * (2 * τ))) *
              ∫ u in τ..(2 * τ), (δNeg u 0) ^ 2 := by ring
        _ = (1 / 2 : ℝ) * Real.exp (-2 * α * L) * ∫ u in τ..(2 * τ), (δNeg u 0) ^ 2 := by
            rw [he_cancel, mul_one]
    have hInt_nonneg : 0 ≤ ∫ u in τ..(2 * τ), (δNeg u 0) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hexpL_le : Real.exp (-2 * α * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hchain : Real.exp (-2 * α * L) * E t ≤
      Real.exp (-α * (t - 2 * τ)) *
        (E (2 * τ) + (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2) := by
    calc Real.exp (-2 * α * L) * E t ≤ V t := hE_le_V
      _ ≤ V t + W t := le_add_of_nonneg_right hWt_nonneg
      _ ≤ Real.exp (-α * (t - 2 * τ)) * (V (2 * τ) + W (2 * τ)) := hVW_decay
      _ ≤ Real.exp (-α * (t - 2 * τ)) *
            (E (2 * τ) + (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hV2τ_le hW2τ_le) (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hchain (Real.exp_pos (2 * α * L)).le
  have hcancel : Real.exp (2 * α * L) * Real.exp (-2 * α * L) = 1 := by
    rw [← Real.exp_add]; simp
  have hfinal : E t ≤ Real.exp (2 * α * L) * Real.exp (-α * (t - 2 * τ)) *
      (E (2 * τ) + (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2) := by
    calc E t = (Real.exp (2 * α * L) * Real.exp (-2 * α * L)) * E t := by rw [hcancel, one_mul]
      _ = Real.exp (2 * α * L) * (Real.exp (-2 * α * L) * E t) := by ring
      _ ≤ Real.exp (2 * α * L) * (Real.exp (-α * (t - 2 * τ)) *
            (E (2 * τ) + (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2)) := hmul
      _ = Real.exp (2 * α * L) * Real.exp (-α * (t - 2 * τ)) *
            (E (2 * τ) + (1 / 2) * ∫ s in τ..(2 * τ), (δNeg s 0) ^ 2) := by ring
  simpa only [E] using hfinal

end HyperbolicBalance

end arxiv_2410_00671

end Papers
