module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A Mailybaev, "RG approach to the
   inviscid limit for shell models of turbulence", arXiv:2408.04659,
   https://arxiv.org/abs/2408.04659v2, DOI: https://doi.org/10.1088/1361-6544/adf407. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Five-Neighbor Shell Models, Symmetries, and Two-Boundary Renormalization Group

This module formalizes under standard Lean axioms the five-neighbor shell-model couplings,
symmetry groups, initial-boundary value problems, and two-boundary renormalization group (RG)
operator for the Gledzer shell model (real shell variables, closed-invariant-curve RG attractor
regime) and the Sabra shell model (complex shell variables, Fibonacci phase symmetry, and chaotic
RG regime) from Sections 6, 7, and the Appendix (Sections 9.1--9.2) of Mailybaev, *RG approach to
the inviscid limit for shell models of turbulence* (`arXiv:2408.04659v2`).

## Main declarations

- **Five-neighbor indexing, scaling, and couplings**: `twoBoundaryPrev2`, `twoBoundaryPrev1`,
  `twoBoundaryShell`, `twoBoundaryWavenumber`, `twoBoundaryScaleUp`, `twoBoundaryScaleDown`,
  `twoBoundaryShift`, `twoBoundaryTimeScale`, `twoBoundarySpaceScale`, `gledzerCoupling`,
  `gledzerCoupling_smul`, `gledzerCoupling_energy_sum`, `gledzerCoupling_energy_sum_zero_boundary`,
  `sabraCoupling`, `sabraCoupling_smul`, `sabraCoupling_phase`, `sabraCoupling_energy_sum`,
  `sabraCoupling_energy_sum_zero_boundary`.
- **Ideal and viscous IBVPs and symmetries**: `IsFibonacciPhaseSeq`, `IsFibonacciPhaseSeq.shift`,
  `phaseTransformInit`, `phaseTransformBoundary`, `phaseTransformTraj`, `IsIdealGledzerSolution`,
  `IsViscousGledzerSolution`, `IsIdealSabraSolution`, `IsViscousSabraSolution`, space/time scaling
  theorems, Fibonacci phase-invariance theorems, and broken viscous time-scaling witnesses
  (`viscousGledzer_not_timeScaleInvariant`, `viscousSabra_not_timeScaleInvariant`).
- **Two-boundary flow maps, RG operator, and closed invariant curve**: `HasFiniteTwoBoundaryEnergy`,
  `TwoBoundaryFlowMap`, `IsTwoBoundaryTimeScaleInvariant`, `IsPhaseInvariantFlowMap`,
  `IsTwoBoundaryNLevelRegularization`, `IsTwoBoundaryRgShell1Sol`, `IsTwoBoundaryRenormalizable`,
  `twoBoundaryRgOp`, `IsTwoBoundaryRgOrbit`, `IsTwoBoundaryCanonicalRegularization`,
  `twoBoundaryRgIter`, `twoBoundaryAttractorFamily_isIdealGledzerSolution`,
  `gledzerClosedCurve_isIdealGledzerSolution`.

## Source correspondence

- Section 6: Eq. (6.1) (`IsIdealGledzerSolution`), Eqs. (6.2)--(6.5) (`TwoBoundaryFlowMap`,
  `twoBoundaryRgOp`, `twoBoundaryRgShell1`), and closed invariant curve Eqs. (6.6)--(6.7)
  (`gledzerClosedCurve_isIdealGledzerSolution`); note that $f(b_1, b_0, u_1, u_2, u_3)$ in
  Eq. (6.4) is a minor subscript slip for $f(b_{-1}, b_0, u_1, u_2, u_3)$ matching $b = (b_{-1},
  b_0)$ in Eq. (6.2).
- Section 7 and Appendix (Sections 9.1--9.2): Eqs. (7.1)--(7.6) (`IsIdealSabraSolution`,
  `IsViscousSabraSolution`, Fibonacci phase invariance) and Sections 9.1--9.2 (canonical
  regularizations and RG asymptotics).

## Formalization Notes

`HasFiniteTwoBoundaryEnergy` enforces $\ell^2$ initial sequences and `ContDiffOn ℝ 1 · (Ici 0)`
enforces $C^1$ boundary pairs matching Sections 6 and 9.1.
-/

public section

open Filter Function Metric Real Set Topology

namespace Papers.arxiv_2408_04659

/-! ## 1. Five-Neighbor Shell Indexing, Scaling Operators, and Couplings -/

/-- Second-lower-neighbor shell value $u_{n-2}$ at 0-based index $k = n - 1$, using boundary
values $b_{-1}$ at $k = 0$ and $b_0$ at $k = 1$. -/
@[expose] def twoBoundaryPrev2 {𝕂 : Type*} (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) : ℕ → 𝕂
  | 0 => b_m1
  | 1 => b_0
  | k + 2 => u k

/-- First-lower-neighbor shell value $u_{n-1}$ at 0-based index $k = n - 1$, using boundary
value $b_0$ at $k = 0$. -/
@[expose] def twoBoundaryPrev1 {𝕂 : Type*} (b_0 : 𝕂) (u : ℕ → 𝕂) : ℕ → 𝕂
  | 0 => b_0
  | k + 1 => u k

@[simp, grind =] theorem twoBoundaryPrev2_zero {𝕂 : Type*} (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) :
    twoBoundaryPrev2 b_m1 b_0 u 0 = b_m1 := rfl

@[simp, grind =] theorem twoBoundaryPrev2_one {𝕂 : Type*} (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) :
    twoBoundaryPrev2 b_m1 b_0 u 1 = b_0 := rfl

@[simp, grind =] theorem twoBoundaryPrev2_add_two {𝕂 : Type*} (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) (k : ℕ) :
    twoBoundaryPrev2 b_m1 b_0 u (k + 2) = u k := rfl

@[simp, grind =] theorem twoBoundaryPrev1_zero {𝕂 : Type*} (b_0 : 𝕂) (u : ℕ → 𝕂) :
    twoBoundaryPrev1 b_0 u 0 = b_0 := rfl

@[simp, grind =] theorem twoBoundaryPrev1_succ {𝕂 : Type*} (b_0 : 𝕂) (u : ℕ → 𝕂) (k : ℕ) :
    twoBoundaryPrev1 b_0 u (k + 1) = u k := rfl

/-- Extended integer-indexed shell profile $n \mapsto u_n$ combining boundary values
$(b_{-1}, b_0)$ at $n = -1, 0$ with active shells $u_n = u(n - 1)$ for $n \ge 1$. -/
@[expose] def twoBoundaryShell {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) (n : ℤ) : 𝕂 :=
  if n = -1 then b_m1 else if n = 0 then b_0 else if 1 ≤ n then u (Int.toNat (n - 1)) else 0

theorem twoBoundaryShell_def {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) (n : ℤ) :
    twoBoundaryShell b_m1 b_0 u n =
      if n = -1 then b_m1 else if n = 0 then b_0 else if 1 ≤ n then u (Int.toNat (n - 1)) else 0 :=
  rfl

@[simp, grind =] theorem twoBoundaryShell_neg_one {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) :
    twoBoundaryShell b_m1 b_0 u (-1) = b_m1 := rfl

@[simp, grind =] theorem twoBoundaryShell_zero {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂) :
    twoBoundaryShell b_m1 b_0 u 0 = b_0 := rfl

@[simp, grind =] theorem twoBoundaryShell_nat_succ {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂)
    (u : ℕ → 𝕂) (k : ℕ) : twoBoundaryShell b_m1 b_0 u ((k : ℤ) + 1) = u k := by
  simp [twoBoundaryShell, show ((k : ℤ) + 1) ≠ -1 by omega, show ((k : ℤ) + 1) ≠ 0 by omega,
    show (1 : ℤ) ≤ (k : ℤ) + 1 by omega]

@[simp, grind =] theorem twoBoundaryShell_sub_two {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂)
    (u : ℕ → 𝕂) (k : ℕ) :
    twoBoundaryShell b_m1 b_0 u ((k : ℤ) + 1 - 2) = twoBoundaryPrev2 b_m1 b_0 u k := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · rw [show ((k + 2 : ℕ) : ℤ) + 1 - 2 = (k : ℤ) + 1 by omega, twoBoundaryShell_nat_succ,
      twoBoundaryPrev2_add_two]

@[simp, grind =] theorem twoBoundaryShell_natCast {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂)
    (u : ℕ → 𝕂) (k : ℕ) :
    twoBoundaryShell b_m1 b_0 u (k : ℤ) = twoBoundaryPrev1 b_0 u k := by
  rcases k with _ | k
  · rfl
  · rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, twoBoundaryShell_nat_succ,
      twoBoundaryPrev1_succ]

theorem twoBoundaryShell_sub_one {𝕂 : Type*} [Zero 𝕂] (b_m1 b_0 : 𝕂)
    (u : ℕ → 𝕂) (k : ℕ) :
    twoBoundaryShell b_m1 b_0 u ((k : ℤ) + 1 - 1) = twoBoundaryPrev1 b_0 u k := by
  simp

/-- Dyadic shell wavenumber $k_n = 2^n = 2^{k+1}$ for 0-based shell index $k = n - 1$. -/
@[expose] noncomputable def twoBoundaryWavenumber (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 1)

theorem twoBoundaryWavenumber_def (k : ℕ) : twoBoundaryWavenumber k = (2 : ℝ) ^ (k + 1) := rfl

@[simp, grind =] theorem twoBoundaryWavenumber_zero : twoBoundaryWavenumber 0 = 2 := by
  norm_num [twoBoundaryWavenumber]

@[simp, grind =] theorem twoBoundaryWavenumber_succ (k : ℕ) :
    twoBoundaryWavenumber (k + 1) = 2 * twoBoundaryWavenumber k := by
  simp [twoBoundaryWavenumber, pow_succ']

/-- Upward shell-scaling operator $(S^+ a)_k = \lambda \cdot a_{k+1}$. -/
@[expose] def twoBoundaryScaleUp {𝕂 : Type*} [SMul ℝ 𝕂] (lam : ℝ) (a : ℕ → 𝕂) (k : ℕ) : 𝕂 :=
  lam • a (k + 1)

/-- Downward shell-scaling operator $S^- a = (0, a_0 / \lambda, a_1 / \lambda, \ldots)$. -/
@[expose] noncomputable def twoBoundaryScaleDown {𝕂 : Type*} [Zero 𝕂] [SMul ℝ 𝕂] (lam : ℝ)
    (a : ℕ → 𝕂) : ℕ → 𝕂
  | 0 => 0
  | k + 1 => (1 / lam) • a k

@[simp, grind =] theorem twoBoundaryScaleUp_apply {𝕂 : Type*} [SMul ℝ 𝕂] (lam : ℝ) (a : ℕ → 𝕂)
    (k : ℕ) : twoBoundaryScaleUp lam a k = lam • a (k + 1) := rfl

@[simp, grind =] theorem twoBoundaryScaleDown_zero {𝕂 : Type*} [Zero 𝕂] [SMul ℝ 𝕂] (lam : ℝ)
    (a : ℕ → 𝕂) : twoBoundaryScaleDown lam a 0 = 0 := rfl

@[simp, grind =] theorem twoBoundaryScaleDown_succ {𝕂 : Type*} [Zero 𝕂] [SMul ℝ 𝕂] (lam : ℝ)
    (a : ℕ → 𝕂) (k : ℕ) : twoBoundaryScaleDown lam a (k + 1) = (1 / lam) • a k := rfl

theorem twoBoundaryPrev2_scaleUp {𝕂 : Type*} [SMul ℝ 𝕂] (lam : ℝ) (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂)
    (k : ℕ) :
    twoBoundaryPrev2 (lam • b_0) (lam • u 0) (twoBoundaryScaleUp lam u) k =
      lam • twoBoundaryPrev2 b_m1 b_0 u (k + 1) := by
  rcases k with _ | _ | k <;> rfl

theorem twoBoundaryPrev1_scaleUp {𝕂 : Type*} [SMul ℝ 𝕂] (lam : ℝ) (b_0 : 𝕂) (u : ℕ → 𝕂) (k : ℕ) :
    twoBoundaryPrev1 (lam • u 0) (twoBoundaryScaleUp lam u) k =
      lam • twoBoundaryPrev1 b_0 u (k + 1) := by
  rcases k with _ | k <;> rfl

/-- Time-shifted two-component boundary pair $b'(s) = b(t + s)$. -/
@[expose] def twoBoundaryShift {𝕂 : Type*} (t : ℝ) (b : ℝ → 𝕂 × 𝕂) (s : ℝ) : 𝕂 × 𝕂 := b (t + s)

@[simp, grind =] theorem twoBoundaryShift_apply {𝕂 : Type*} (t : ℝ) (b : ℝ → 𝕂 × 𝕂) (s : ℝ) :
    twoBoundaryShift t b s = b (t + s) := rfl

@[simp, grind =] theorem twoBoundaryShift_zero {𝕂 : Type*} (b : ℝ → 𝕂 × 𝕂) :
    twoBoundaryShift 0 b = b := by ext s <;> simp [twoBoundaryShift]

theorem twoBoundaryShift_add {𝕂 : Type*} (t₁ t₂ : ℝ) (b : ℝ → 𝕂 × 𝕂) :
    twoBoundaryShift t₂ (twoBoundaryShift t₁ b) = twoBoundaryShift (t₁ + t₂) b := by
  ext s <;> simp [twoBoundaryShift, add_assoc]

/-- Time-scaled two-component boundary pair $\tilde{b}(t) = \alpha \cdot b(\alpha t)$. -/
@[expose] def twoBoundaryTimeScale {𝕂 : Type*} [SMul ℝ 𝕂] (α : ℝ) (b : ℝ → 𝕂 × 𝕂) (t : ℝ) :
    𝕂 × 𝕂 :=
  (α • (b (α * t)).1, α • (b (α * t)).2)

@[simp, grind =] theorem twoBoundaryTimeScale_apply {𝕂 : Type*} [SMul ℝ 𝕂] (α : ℝ)
    (b : ℝ → 𝕂 × 𝕂) (t : ℝ) :
    twoBoundaryTimeScale α b t = (α • (b (α * t)).1, α • (b (α * t)).2) := rfl

/-- Space-scaled two-component boundary pair $\tilde{b}(t) = (\lambda b_0(t), \lambda u_1(t))$. -/
@[expose] def twoBoundarySpaceScale {𝕂 : Type*} [SMul ℝ 𝕂] (lam : ℝ) (b : ℝ → 𝕂 × 𝕂)
    (u₁ : ℝ → 𝕂) (t : ℝ) : 𝕂 × 𝕂 :=
  (lam • (b t).2, lam • u₁ t)

@[simp, grind =] theorem twoBoundarySpaceScale_apply {𝕂 : Type*} [SMul ℝ 𝕂] (lam : ℝ)
    (b : ℝ → 𝕂 × 𝕂) (u₁ : ℝ → 𝕂) (t : ℝ) :
    twoBoundarySpaceScale lam b u₁ t = (lam • (b t).2, lam • u₁ t) := rfl

/-- Five-neighbor real Gledzer shell coupling
$f(u_{n-2}, u_{n-1}, u_n, u_{n+1}, u_{n+2}) =
\frac{9}{40} u_{n-1} u_{n-2} + \frac{11}{20} u_{n+1} u_{n-1} - 2 u_{n+2} u_{n+1} +
2 u_{n+1}^2 - u_n u_{n-1}$ at $\lambda = 2$. -/
@[expose] noncomputable def gledzerCoupling (u_m2 u_m1 u_0 u_p1 u_p2 : ℝ) : ℝ :=
  (9 / 40 : ℝ) * u_m1 * u_m2 + (11 / 20 : ℝ) * u_p1 * u_m1 -
    2 * u_p2 * u_p1 + 2 * u_p1 ^ 2 - u_0 * u_m1

theorem gledzerCoupling_def (u_m2 u_m1 u_0 u_p1 u_p2 : ℝ) :
    gledzerCoupling u_m2 u_m1 u_0 u_p1 u_p2 =
      (9 / 40 : ℝ) * u_m1 * u_m2 + (11 / 20 : ℝ) * u_p1 * u_m1 -
        2 * u_p2 * u_p1 + 2 * u_p1 ^ 2 - u_0 * u_m1 := rfl

@[simp, grind =] theorem gledzerCoupling_zero : gledzerCoupling 0 0 0 0 0 = 0 := by
  norm_num [gledzerCoupling]

/-- Quadratic homogeneity of `gledzerCoupling`. -/
theorem gledzerCoupling_smul (α u_m2 u_m1 u_0 u_p1 u_p2 : ℝ) :
    gledzerCoupling (α * u_m2) (α * u_m1) (α * u_0) (α * u_p1) (α * u_p2) =
      α ^ 2 * gledzerCoupling u_m2 u_m1 u_0 u_p1 u_p2 := by
  unfold gledzerCoupling; ring

private noncomputable def gledzerEnergyFlux (b_m1 b_0 : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) *
    ((9 / 40 : ℝ) * u k * twoBoundaryPrev1 b_0 u k * twoBoundaryPrev2 b_m1 b_0 u k +
      u (k + 1) * u k * twoBoundaryPrev1 b_0 u k - (u k) ^ 2 * twoBoundaryPrev1 b_0 u k)

private theorem gledzerEnergyFlux_sub (b_m1 b_0 : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    (2 : ℝ) ^ (k + 1) * u k *
        gledzerCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
          (u k) (u (k + 1)) (u (k + 2)) =
      gledzerEnergyFlux b_m1 b_0 u k - gledzerEnergyFlux b_m1 b_0 u (k + 1) := by
  have hp2 : twoBoundaryPrev2 b_m1 b_0 u (k + 1) = twoBoundaryPrev1 b_0 u k := by
    rcases k with _ | k <;> rfl
  simp only [gledzerEnergyFlux, gledzerCoupling, twoBoundaryPrev1_succ, hp2, pow_succ']
  ring

/-- **Energy-conserving nonlinearity identity for `gledzerCoupling`**. -/
theorem gledzerCoupling_energy_sum (M : ℕ) (b_m1 b_0 : ℝ) (u : ℕ → ℝ)
    (hu : ∀ k, M ≤ k → u k = 0) :
    ∑ k ∈ Finset.range M,
        (2 : ℝ) ^ (k + 1) * u k *
          gledzerCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
            (u k) (u (k + 1)) (u (k + 2)) =
      (9 / 20 : ℝ) * b_0 * b_m1 * u 0 - 2 * b_0 * (u 0) ^ 2 + 2 * b_0 * u 0 * u 1 := by
  have htel := Finset.sum_range_sub' (gledzerEnergyFlux b_m1 b_0 u) M
  simp_rw [← gledzerEnergyFlux_sub] at htel
  rw [htel, show gledzerEnergyFlux b_m1 b_0 u M = 0 by simp [gledzerEnergyFlux, hu M le_rfl],
    sub_zero]
  simp only [gledzerEnergyFlux, zero_add, pow_one, twoBoundaryPrev1_zero, twoBoundaryPrev2_zero]
  ring

/-- Homogeneous-boundary energy conservation for `gledzerCoupling`. -/
theorem gledzerCoupling_energy_sum_zero_boundary (M : ℕ) (u : ℕ → ℝ)
    (hu : ∀ k, M ≤ k → u k = 0) :
    ∑ k ∈ Finset.range M,
        (2 : ℝ) ^ (k + 1) * u k *
          gledzerCoupling (twoBoundaryPrev2 0 0 u k) (twoBoundaryPrev1 0 u k)
            (u k) (u (k + 1)) (u (k + 2)) = 0 := by
  rw [gledzerCoupling_energy_sum M 0 0 u hu]; ring

/-- Five-neighbor complex Sabra shell coupling
$f(u_{n-2}, u_{n-1}, u_n, u_{n+1}, u_{n+2}) =
i \left(\frac{1}{4} u_{n-1} u_{n-2} - \frac{1}{2} u_{n+1} u_{n-1}^* + 2 u_{n+2} u_{n+1}^*\right)$
at $\lambda = 2$. -/
@[expose] noncomputable def sabraCoupling : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ
  | u_m2, u_m1, _, u_p1, u_p2 =>
      Complex.I * (u_m1 * u_m2 / 4 - u_p1 * starRingEnd ℂ u_m1 / 2 +
        2 * u_p2 * starRingEnd ℂ u_p1)

theorem sabraCoupling_def (u_m2 u_m1 u_0 u_p1 u_p2 : ℂ) :
    sabraCoupling u_m2 u_m1 u_0 u_p1 u_p2 =
      Complex.I * (u_m1 * u_m2 / 4 - u_p1 * starRingEnd ℂ u_m1 / 2 +
        2 * u_p2 * starRingEnd ℂ u_p1) := rfl

@[simp, grind =] theorem sabraCoupling_zero : sabraCoupling 0 0 0 0 0 = 0 := by
  simp [sabraCoupling]

/-- Real-scalar quadratic homogeneity of `sabraCoupling`. -/
theorem sabraCoupling_smul (α : ℝ) (u_m2 u_m1 u_0 u_p1 u_p2 : ℂ) :
    sabraCoupling (α • u_m2) (α • u_m1) (α • u_0) (α • u_p1) (α • u_p2) =
      (α ^ 2 : ℝ) • sabraCoupling u_m2 u_m1 u_0 u_p1 u_p2 := by
  simp only [sabraCoupling, Complex.real_smul, map_mul, Complex.conj_ofReal]; push_cast; ring

private lemma conj_cexp_I_mul_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [← Complex.exp_conj]; simp

/-- **Fibonacci phase equivariance of `sabraCoupling`**. -/
theorem sabraCoupling_phase {θ_m2 θ_m1 θ_0 θ_p1 θ_p2 : ℝ}
    (h0 : θ_0 = θ_m1 + θ_m2) (hp1 : θ_p1 = θ_0 + θ_m1) (hp2 : θ_p2 = θ_p1 + θ_0)
    (u_m2 u_m1 u_0 u_p1 u_p2 : ℂ) :
    sabraCoupling
        (Complex.exp (Complex.I * θ_m2) * u_m2) (Complex.exp (Complex.I * θ_m1) * u_m1)
        (Complex.exp (Complex.I * θ_0) * u_0) (Complex.exp (Complex.I * θ_p1) * u_p1)
        (Complex.exp (Complex.I * θ_p2) * u_p2) =
      Complex.exp (Complex.I * θ_0) * sabraCoupling u_m2 u_m1 u_0 u_p1 u_p2 := by
  have he1 : Complex.exp (Complex.I * θ_m1) * Complex.exp (Complex.I * θ_m2) =
      Complex.exp (Complex.I * θ_0) := by rw [← Complex.exp_add, h0]; push_cast; ring_nf
  have he2 : Complex.exp (Complex.I * θ_p1) * starRingEnd ℂ (Complex.exp (Complex.I * θ_m1)) =
      Complex.exp (Complex.I * θ_0) := by
    rw [conj_cexp_I_mul_ofReal, ← Complex.exp_add, hp1]; push_cast; ring_nf
  have he3 : Complex.exp (Complex.I * θ_p2) * starRingEnd ℂ (Complex.exp (Complex.I * θ_p1)) =
      Complex.exp (Complex.I * θ_0) := by
    rw [conj_cexp_I_mul_ofReal, ← Complex.exp_add, hp2]; push_cast; ring_nf
  simp only [sabraCoupling, map_mul]
  linear_combination
    Complex.I * (u_m1 * u_m2 / 4) * he1 -
      Complex.I * (u_p1 * starRingEnd ℂ u_m1 / 2) * he2 +
      2 * Complex.I * (u_p2 * starRingEnd ℂ u_p1) * he3

private noncomputable def sabraTriadTerm (b_m1 b_0 : ℂ) (u : ℕ → ℂ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) *
    (Complex.I * starRingEnd ℂ (u k) * twoBoundaryPrev1 b_0 u k *
      twoBoundaryPrev2 b_m1 b_0 u k).re

private noncomputable def sabraEnergyFlux (b_m1 b_0 : ℂ) (u : ℕ → ℂ) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) * sabraTriadTerm b_m1 b_0 u k + (1 / 2 : ℝ) * sabraTriadTerm b_m1 b_0 u (k + 1)

private lemma re_I_mul_conj_swap (x y z : ℂ) :
    (-(Complex.I * (starRingEnd ℂ x * (y * starRingEnd ℂ z)))).re =
      (Complex.I * starRingEnd ℂ y * x * z).re := by
  rw [← Complex.conj_re (-(Complex.I * (starRingEnd ℂ x * (y * starRingEnd ℂ z))))]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private theorem sabraEnergyFlux_sub (b_m1 b_0 : ℂ) (u : ℕ → ℂ) (k : ℕ) :
    (2 : ℝ) ^ (k + 1) *
        (starRingEnd ℂ (u k) *
          sabraCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
            (u k) (u (k + 1)) (u (k + 2))).re =
      sabraEnergyFlux b_m1 b_0 u k - sabraEnergyFlux b_m1 b_0 u (k + 1) := by
  have hp2_1 : twoBoundaryPrev2 b_m1 b_0 u (k + 1) = twoBoundaryPrev1 b_0 u k := by
    rcases k with _ | k <;> rfl
  have hp2_2 : twoBoundaryPrev2 b_m1 b_0 u (k + 2) = u k := rfl
  have hdecomp :
      starRingEnd ℂ (u k) *
        sabraCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
          (u k) (u (k + 1)) (u (k + 2)) =
        ((1 / 4 : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ (u k) *
            twoBoundaryPrev1 b_0 u k * twoBoundaryPrev2 b_m1 b_0 u k) +
          ((1 / 2 : ℝ) : ℂ) * (-(Complex.I * (starRingEnd ℂ (u k) *
            (u (k + 1) * starRingEnd ℂ (twoBoundaryPrev1 b_0 u k))))) -
          ((2 : ℝ) : ℂ) * (-(Complex.I * (starRingEnd ℂ (u k) *
            (u (k + 2) * starRingEnd ℂ (u (k + 1)))))) := by
    simp only [sabraCoupling]; push_cast; ring
  let t0 := (Complex.I * starRingEnd ℂ (u k) *
    twoBoundaryPrev1 b_0 u k * twoBoundaryPrev2 b_m1 b_0 u k).re
  let t1 := (Complex.I * starRingEnd ℂ (u (k + 1)) * u k * twoBoundaryPrev1 b_0 u k).re
  let t2 := (Complex.I * starRingEnd ℂ (u (k + 2)) * u (k + 1) * u k).re
  have hlhs : (2 : ℝ) ^ (k + 1) *
      (starRingEnd ℂ (u k) *
        sabraCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
          (u k) (u (k + 1)) (u (k + 2))).re =
      (2 : ℝ) ^ (k + 1) * ((1 / 4 : ℝ) * t0 + (1 / 2 : ℝ) * t1 - 2 * t2) := by
    rw [hdecomp, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, re_I_mul_conj_swap, re_I_mul_conj_swap]
    have hcomm : Complex.I * starRingEnd ℂ (u (k + 2)) * u k * u (k + 1) =
        Complex.I * starRingEnd ℂ (u (k + 2)) * u (k + 1) * u k := by ring
    rw [hcomm]
  have hs0 : sabraTriadTerm b_m1 b_0 u k = (2 : ℝ) ^ (k + 1) * t0 := rfl
  have hs1 : sabraTriadTerm b_m1 b_0 u (k + 1) = 2 * (2 : ℝ) ^ (k + 1) * t1 := by
    rw [sabraTriadTerm, twoBoundaryPrev1_succ, hp2_1, pow_succ']
  have hs2 : sabraTriadTerm b_m1 b_0 u (k + 1 + 1) = 4 * (2 : ℝ) ^ (k + 1) * t2 := by
    change sabraTriadTerm b_m1 b_0 u (k + 2) = _
    rw [sabraTriadTerm, twoBoundaryPrev1_succ, hp2_2, show k + 2 + 1 = k + 1 + 1 + 1 from rfl,
      pow_succ', pow_succ']
    ring
  rw [hlhs, sabraEnergyFlux, sabraEnergyFlux, hs0, hs1, hs2]
  ring

/-- **Energy-conserving nonlinearity identity for `sabraCoupling`**. -/
theorem sabraCoupling_energy_sum (M : ℕ) (b_m1 b_0 : ℂ) (u : ℕ → ℂ)
    (hu : ∀ k, M ≤ k → u k = 0) :
    ∑ k ∈ Finset.range M,
        (2 : ℝ) ^ (k + 1) *
          (starRingEnd ℂ (u k) *
            sabraCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
              (u k) (u (k + 1)) (u (k + 2))).re =
      ((1 / 2 : ℂ) * Complex.I * starRingEnd ℂ (u 0) * b_0 * b_m1).re +
        (2 * Complex.I * starRingEnd ℂ (u 1) * u 0 * b_0).re := by
  have htel := Finset.sum_range_sub' (sabraEnergyFlux b_m1 b_0 u) M
  simp_rw [← sabraEnergyFlux_sub] at htel
  have hM : sabraEnergyFlux b_m1 b_0 u M = 0 := by
    simp [sabraEnergyFlux, sabraTriadTerm, hu M le_rfl, hu (M + 1) (Nat.le_succ M)]
  rw [htel, hM, sub_zero]
  have hp2_1 : twoBoundaryPrev2 b_m1 b_0 u 1 = b_0 := rfl
  simp only [sabraEnergyFlux, sabraTriadTerm, zero_add, twoBoundaryPrev1_zero,
    twoBoundaryPrev2_zero, twoBoundaryPrev1_succ, hp2_1]
  have h1 : ((1 / 2 : ℂ) * Complex.I * starRingEnd ℂ (u 0) * b_0 * b_m1).re =
      (1 / 2 : ℝ) * (Complex.I * starRingEnd ℂ (u 0) * b_0 * b_m1).re := by
    rw [show (1 / 2 : ℂ) * Complex.I * starRingEnd ℂ (u 0) * b_0 * b_m1 =
      ((1 / 2 : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ (u 0) * b_0 * b_m1) by push_cast; ring,
      Complex.re_ofReal_mul]
  have h2 : (2 * Complex.I * starRingEnd ℂ (u 1) * u 0 * b_0).re =
      (2 : ℝ) * (Complex.I * starRingEnd ℂ (u 1) * u 0 * b_0).re := by
    rw [show 2 * Complex.I * starRingEnd ℂ (u 1) * u 0 * b_0 =
      ((2 : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ (u 1) * u 0 * b_0) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [h1, h2]; ring

/-- Homogeneous-boundary energy conservation for `sabraCoupling`. -/
theorem sabraCoupling_energy_sum_zero_boundary (M : ℕ) (u : ℕ → ℂ)
    (hu : ∀ k, M ≤ k → u k = 0) :
    ∑ k ∈ Finset.range M,
        (2 : ℝ) ^ (k + 1) *
          (starRingEnd ℂ (u k) *
            sabraCoupling (twoBoundaryPrev2 0 0 u k) (twoBoundaryPrev1 0 u k)
              (u k) (u (k + 1)) (u (k + 2))).re = 0 := by
  rw [sabraCoupling_energy_sum M 0 0 u hu]; simp

/-! ## 2. Ideal and Viscous IBVPs and Symmetries -/

/-- A sequence $F : \mathbb{Z} \to \mathbb{R}$ is a **Fibonacci phase sequence** if
$F_n = F_{n-1} + F_{n-2}$ for all integers $n \ge 1$. -/
@[expose] def IsFibonacciPhaseSeq (F : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, 1 ≤ n → F n = F (n - 1) + F (n - 2)

theorem isFibonacciPhaseSeq_def (F : ℤ → ℝ) :
    IsFibonacciPhaseSeq F = (∀ n : ℤ, 1 ≤ n → F n = F (n - 1) + F (n - 2)) := rfl

@[simp] theorem isFibonacciPhaseSeq_zero : IsFibonacciPhaseSeq (fun _ ↦ 0) :=
  fun _ _ ↦ by simp

/-- Shifting a Fibonacci phase sequence upward ($n \mapsto F_{n+1}$) preserves the recurrence. -/
theorem IsFibonacciPhaseSeq.shift {F : ℤ → ℝ} (hF : IsFibonacciPhaseSeq F) :
    IsFibonacciPhaseSeq (fun n ↦ F (n + 1)) := by
  intro n hn
  have h := hF (n + 1) (by omega)
  rwa [show n + 1 - 1 = n - 1 + 1 by omega, show n + 1 - 2 = n - 2 + 1 by omega] at h

/-- Fibonacci phase transformation $\tilde{a}_k = e^{i F_{k+1}} a_k$ on shell states. -/
@[expose] noncomputable def phaseTransformInit (F : ℤ → ℝ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * F ((k : ℤ) + 1)) * a k

/-- Fibonacci phase transformation $\tilde{b}(t) = (e^{i F_{-1}} b_{-1}(t), e^{i F_0} b_0(t))$. -/
@[expose] noncomputable def phaseTransformBoundary (F : ℤ → ℝ) (b : ℝ → ℂ × ℂ) (t : ℝ) :
    ℂ × ℂ :=
  (Complex.exp (Complex.I * F (-1)) * (b t).1, Complex.exp (Complex.I * F 0) * (b t).2)

/-- Fibonacci phase transformation $\tilde{u}_k(t) = e^{i F_{k+1}} u_k(t)$ on trajectories. -/
@[expose] noncomputable def phaseTransformTraj (F : ℤ → ℝ) (u : ℝ → ℕ → ℂ) (t : ℝ) (k : ℕ) : ℂ :=
  phaseTransformInit F (u t) k

@[simp, grind =] theorem phaseTransformInit_apply (F : ℤ → ℝ) (a : ℕ → ℂ) (k : ℕ) :
    phaseTransformInit F a k = Complex.exp (Complex.I * F ((k : ℤ) + 1)) * a k := rfl

@[simp, grind =] theorem phaseTransformBoundary_apply (F : ℤ → ℝ) (b : ℝ → ℂ × ℂ) (t : ℝ) :
    phaseTransformBoundary F b t =
      (Complex.exp (Complex.I * F (-1)) * (b t).1, Complex.exp (Complex.I * F 0) * (b t).2) := rfl

@[simp, grind =] theorem phaseTransformTraj_apply (F : ℤ → ℝ) (u : ℝ → ℕ → ℂ) (t : ℝ) (k : ℕ) :
    phaseTransformTraj F u t k = Complex.exp (Complex.I * F ((k : ℤ) + 1)) * u t k := rfl

theorem twoBoundaryPrev2_phaseTransform (F : ℤ → ℝ) (b_m1 b_0 : ℂ) (u : ℕ → ℂ) (k : ℕ) :
    twoBoundaryPrev2 (Complex.exp (Complex.I * F (-1)) * b_m1)
        (Complex.exp (Complex.I * F 0) * b_0) (phaseTransformInit F u) k =
      Complex.exp (Complex.I * F ((k : ℤ) + 1 - 2)) * twoBoundaryPrev2 b_m1 b_0 u k := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · rw [show ((k + 2 : ℕ) : ℤ) + 1 - 2 = (k : ℤ) + 1 by omega]; rfl

theorem twoBoundaryPrev1_phaseTransform (F : ℤ → ℝ) (b_0 : ℂ) (u : ℕ → ℂ) (k : ℕ) :
    twoBoundaryPrev1 (Complex.exp (Complex.I * F 0) * b_0) (phaseTransformInit F u) k =
      Complex.exp (Complex.I * F ((k : ℤ) + 1 - 1)) * twoBoundaryPrev1 b_0 u k := by
  rcases k with _ | k
  · rfl
  · rw [show ((k + 1 : ℕ) : ℤ) + 1 - 1 = (k : ℤ) + 1 by omega]; rfl

/-- Solution predicate on $[0, \infty)$ for the ideal Gledzer five-neighbor IBVP. -/
@[expose] def IsIdealGledzerSolution (a : ℕ → ℝ) (b : ℝ → ℝ × ℝ) (u : ℝ → ℕ → ℝ) : Prop :=
  (∀ k : ℕ, ContinuousOn (fun t ↦ u t k) (Ici 0)) ∧ u 0 = a ∧
    ∀ (k : ℕ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ k)
        ((2 : ℝ) ^ (k + 1) * gledzerCoupling (twoBoundaryPrev2 (b t).1 (b t).2 (u t) k)
          (twoBoundaryPrev1 (b t).2 (u t) k) (u t k) (u t (k + 1)) (u t (k + 2))) (Ici 0) t

/-- Solution predicate on $[0, \infty)$ for the viscous Gledzer five-neighbor IBVP. -/
@[expose] def IsViscousGledzerSolution (ν : ℝ) (a : ℕ → ℝ) (b : ℝ → ℝ × ℝ)
    (u : ℝ → ℕ → ℝ) : Prop :=
  (∀ k : ℕ, ContinuousOn (fun t ↦ u t k) (Ici 0)) ∧ u 0 = a ∧
    ∀ (k : ℕ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ k)
        ((2 : ℝ) ^ (k + 1) * gledzerCoupling (twoBoundaryPrev2 (b t).1 (b t).2 (u t) k)
          (twoBoundaryPrev1 (b t).2 (u t) k) (u t k) (u t (k + 1)) (u t (k + 2)) -
          ν * ((2 : ℝ) ^ (k + 1)) ^ 2 * u t k) (Ici 0) t

/-- Solution predicate on $[0, \infty)$ for the ideal Sabra five-neighbor IBVP. -/
@[expose] def IsIdealSabraSolution (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (u : ℝ → ℕ → ℂ) : Prop :=
  (∀ k : ℕ, ContinuousOn (fun t ↦ u t k) (Ici 0)) ∧ u 0 = a ∧
    ∀ (k : ℕ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ k)
        (((2 : ℝ) ^ (k + 1)) • sabraCoupling (twoBoundaryPrev2 (b t).1 (b t).2 (u t) k)
          (twoBoundaryPrev1 (b t).2 (u t) k) (u t k) (u t (k + 1)) (u t (k + 2))) (Ici 0) t

/-- Solution predicate on $[0, \infty)$ for the viscous Sabra five-neighbor IBVP. -/
@[expose] def IsViscousSabraSolution (ν : ℝ) (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ)
    (u : ℝ → ℕ → ℂ) : Prop :=
  (∀ k : ℕ, ContinuousOn (fun t ↦ u t k) (Ici 0)) ∧ u 0 = a ∧
    ∀ (k : ℕ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ k)
        (((2 : ℝ) ^ (k + 1)) • sabraCoupling (twoBoundaryPrev2 (b t).1 (b t).2 (u t) k)
          (twoBoundaryPrev1 (b t).2 (u t) k) (u t k) (u t (k + 1)) (u t (k + 2)) -
          (ν * ((2 : ℝ) ^ (k + 1)) ^ 2) • u t k) (Ici 0) t

theorem isIdealGledzerSolution_iff_viscous_zero {a : ℕ → ℝ} {b : ℝ → ℝ × ℝ} {u : ℝ → ℕ → ℝ} :
    IsIdealGledzerSolution a b u ↔ IsViscousGledzerSolution 0 a b u := by
  simp [IsIdealGledzerSolution, IsViscousGledzerSolution]

theorem isIdealSabraSolution_iff_viscous_zero {a : ℕ → ℂ} {b : ℝ → ℂ × ℂ} {u : ℝ → ℕ → ℂ} :
    IsIdealSabraSolution a b u ↔ IsViscousSabraSolution 0 a b u := by
  simp [IsIdealSabraSolution, IsViscousSabraSolution]

/-- **Space-scaling symmetry of the ideal Gledzer IBVP**. -/
theorem IsIdealGledzerSolution.spaceScale {a : ℕ → ℝ} {b : ℝ → ℝ × ℝ} {u : ℝ → ℕ → ℝ}
    (hu : IsIdealGledzerSolution a b u) :
    IsIdealGledzerSolution (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b (fun t ↦ u t 0))
      (fun t ↦ twoBoundaryScaleUp 2 (u t)) := by
  rcases hu with ⟨hcont, hinit, hderiv⟩
  refine ⟨fun k ↦ (hcont (k + 1)).const_smul (2 : ℝ), by ext k; simp [twoBoundaryScaleUp, hinit],
    fun k t ht ↦ ((hderiv (k + 1) t ht).const_smul (2 : ℝ)).congr_deriv ?_⟩
  have hp2 := twoBoundaryPrev2_scaleUp 2 (b t).1 (b t).2 (u t) k
  have hp1 := twoBoundaryPrev1_scaleUp 2 (b t).2 (u t) k
  simp only [twoBoundarySpaceScale_apply, smul_eq_mul] at hp2 hp1 ⊢
  rw [hp2, hp1, twoBoundaryScaleUp_apply, twoBoundaryScaleUp_apply, twoBoundaryScaleUp_apply]
  simp only [smul_eq_mul, gledzerCoupling_smul, pow_succ']; ring

/-- **Space-scaling symmetry of the ideal Sabra IBVP**. -/
theorem IsIdealSabraSolution.spaceScale {a : ℕ → ℂ} {b : ℝ → ℂ × ℂ} {u : ℝ → ℕ → ℂ}
    (hu : IsIdealSabraSolution a b u) :
    IsIdealSabraSolution (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b (fun t ↦ u t 0))
      (fun t ↦ twoBoundaryScaleUp 2 (u t)) := by
  rcases hu with ⟨hcont, hinit, hderiv⟩
  refine ⟨fun k ↦ (hcont (k + 1)).const_smul (2 : ℝ), by ext k; simp [twoBoundaryScaleUp, hinit],
    fun k t ht ↦ ((hderiv (k + 1) t ht).const_smul (2 : ℝ)).congr_deriv ?_⟩
  have hp2 := twoBoundaryPrev2_scaleUp 2 (b t).1 (b t).2 (u t) k
  have hp1 := twoBoundaryPrev1_scaleUp 2 (b t).2 (u t) k
  simp only [twoBoundarySpaceScale_apply] at hp2 hp1 ⊢
  rw [hp2, hp1, twoBoundaryScaleUp_apply, twoBoundaryScaleUp_apply, twoBoundaryScaleUp_apply,
    sabraCoupling_smul, smul_smul, smul_smul, pow_succ']
  congr 1; ring

private lemma hasDerivWithinAt_timeScale {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {f : ℝ → 𝕂} {d : 𝕂} {α t : ℝ} (hα : 0 < α) (hf : HasDerivWithinAt f d (Ici 0) (α * t)) :
    HasDerivWithinAt (fun τ ↦ α • f (α * τ)) ((α ^ 2) • d) (Ici 0) t := by
  have hlin : HasDerivWithinAt (fun τ : ℝ ↦ α * τ) α (Ici 0) t := by
    simpa using ((hasDerivAt_id t).const_mul α).hasDerivWithinAt
  exact ((hf.scomp t hlin (fun τ (hτ : 0 ≤ τ) ↦ mul_nonneg hα.le hτ)).const_smul α).congr_deriv
    (by rw [smul_smul, sq])

theorem twoBoundaryPrev2_smul {𝕂 : Type*} [SMul ℝ 𝕂] (α : ℝ) (b_m1 b_0 : 𝕂) (u : ℕ → 𝕂)
    (k : ℕ) :
    twoBoundaryPrev2 (α • b_m1) (α • b_0) (α • u) k = α • twoBoundaryPrev2 b_m1 b_0 u k := by
  rcases k with _ | _ | k <;> rfl

theorem twoBoundaryPrev1_smul {𝕂 : Type*} [SMul ℝ 𝕂] (α : ℝ) (b_0 : 𝕂) (u : ℕ → 𝕂)
    (k : ℕ) :
    twoBoundaryPrev1 (α • b_0) (α • u) k = α • twoBoundaryPrev1 b_0 u k := by
  rcases k with _ | k <;> rfl

/-- **Viscous Gledzer time-scaling law**: rescaling time by $\alpha > 0$ sends $\nu \mapsto
\alpha \nu$. -/
theorem IsViscousGledzerSolution.timeScale {ν α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} {b : ℝ → ℝ × ℝ}
    {u : ℝ → ℕ → ℝ} (hu : IsViscousGledzerSolution ν a b u) :
    IsViscousGledzerSolution (α * ν) (α • a) (twoBoundaryTimeScale α b)
      (fun t ↦ α • u (α * t)) := by
  rcases hu with ⟨hcont, hinit, hderiv⟩
  have hmaps : MapsTo (fun τ : ℝ ↦ α * τ) (Ici 0) (Ici 0) := fun τ hτ ↦ mul_nonneg hα.le hτ
  refine ⟨fun k ↦
      ((hcont k).comp (continuous_const.mul continuous_id).continuousOn hmaps).const_smul α,
    by ext k; simp [hinit], fun k t ht ↦ ?_⟩
  refine (hasDerivWithinAt_timeScale hα (hderiv k (α * t) (hmaps ht))).congr_deriv ?_
  have hp2 := twoBoundaryPrev2_smul α (b (α * t)).1 (b (α * t)).2 (u (α * t)) k
  have hp1 := twoBoundaryPrev1_smul α (b (α * t)).2 (u (α * t)) k
  simp only [twoBoundaryTimeScale_apply] at hp2 hp1 ⊢
  rw [hp2, hp1]; simp only [Pi.smul_apply, smul_eq_mul, gledzerCoupling_smul]; ring

/-- **Time-scaling symmetry of the ideal Gledzer IBVP** for $\alpha > 0$. -/
theorem IsIdealGledzerSolution.timeScale {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} {b : ℝ → ℝ × ℝ}
    {u : ℝ → ℕ → ℝ} (hu : IsIdealGledzerSolution a b u) :
    IsIdealGledzerSolution (α • a) (twoBoundaryTimeScale α b) (fun t ↦ α • u (α * t)) := by
  rw [isIdealGledzerSolution_iff_viscous_zero] at hu ⊢; simpa using hu.timeScale hα

/-- **Viscous Sabra time-scaling law**: rescaling time by $\alpha > 0$ sends $\nu \mapsto
\alpha \nu$. -/
theorem IsViscousSabraSolution.timeScale {ν α : ℝ} (hα : 0 < α) {a : ℕ → ℂ} {b : ℝ → ℂ × ℂ}
    {u : ℝ → ℕ → ℂ} (hu : IsViscousSabraSolution ν a b u) :
    IsViscousSabraSolution (α * ν) (α • a) (twoBoundaryTimeScale α b)
      (fun t ↦ α • u (α * t)) := by
  rcases hu with ⟨hcont, hinit, hderiv⟩
  have hmaps : MapsTo (fun τ : ℝ ↦ α * τ) (Ici 0) (Ici 0) := fun τ hτ ↦ mul_nonneg hα.le hτ
  refine ⟨fun k ↦
      ((hcont k).comp (continuous_const.mul continuous_id).continuousOn hmaps).const_smul α,
    by ext k; simp [hinit], fun k t ht ↦ ?_⟩
  refine (hasDerivWithinAt_timeScale hα (hderiv k (α * t) (hmaps ht))).congr_deriv ?_
  have hp2 := twoBoundaryPrev2_smul α (b (α * t)).1 (b (α * t)).2 (u (α * t)) k
  have hp1 := twoBoundaryPrev1_smul α (b (α * t)).2 (u (α * t)) k
  simp only [twoBoundaryTimeScale_apply] at hp2 hp1 ⊢
  rw [hp2, hp1]; simp only [Pi.smul_apply, sabraCoupling_smul, smul_sub, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- **Time-scaling symmetry of the ideal Sabra IBVP** for $\alpha > 0$. -/
theorem IsIdealSabraSolution.timeScale {α : ℝ} (hα : 0 < α) {a : ℕ → ℂ} {b : ℝ → ℂ × ℂ}
    {u : ℝ → ℕ → ℂ} (hu : IsIdealSabraSolution a b u) :
    IsIdealSabraSolution (α • a) (twoBoundaryTimeScale α b) (fun t ↦ α • u (α * t)) := by
  rw [isIdealSabraSolution_iff_viscous_zero] at hu ⊢; simpa using hu.timeScale hα

/-- **Fibonacci phase invariance of the viscous Sabra IBVP** (viscosity $\nu$ unchanged). -/
theorem IsViscousSabraSolution.phaseTransform {ν : ℝ} {F : ℤ → ℝ} (hF : IsFibonacciPhaseSeq F)
    {a : ℕ → ℂ} {b : ℝ → ℂ × ℂ} {u : ℝ → ℕ → ℂ} (hu : IsViscousSabraSolution ν a b u) :
    IsViscousSabraSolution ν (phaseTransformInit F a) (phaseTransformBoundary F b)
      (phaseTransformTraj F u) := by
  rcases hu with ⟨hcont, hinit, hderiv⟩
  refine ⟨fun k ↦ continuousOn_const.mul (hcont k),
    by ext k; simp [phaseTransformTraj, phaseTransformInit, hinit], fun k t ht ↦ ?_⟩
  refine ((hderiv k t ht).const_mul (Complex.exp (Complex.I * F ((k : ℤ) + 1)))).congr_deriv ?_
  have hp2 := twoBoundaryPrev2_phaseTransform F (b t).1 (b t).2 (u t) k
  have hp1 := twoBoundaryPrev1_phaseTransform F (b t).2 (u t) k
  have hF0 : F ((k : ℤ) + 1) = F ((k : ℤ) + 1 - 1) + F ((k : ℤ) + 1 - 2) :=
    hF ((k : ℤ) + 1) (by omega)
  have hF1 : F (((k + 1 : ℕ) : ℤ) + 1) = F ((k : ℤ) + 1) + F ((k : ℤ) + 1 - 1) := by
    rw [show (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 by omega,
      show (k : ℤ) + 1 - 1 = (k : ℤ) + 2 - 2 by omega,
      show (k : ℤ) + 1 = (k : ℤ) + 2 - 1 by omega]
    exact hF ((k : ℤ) + 2) (by omega)
  have hF2 : F (((k + 2 : ℕ) : ℤ) + 1) = F (((k + 1 : ℕ) : ℤ) + 1) + F ((k : ℤ) + 1) := by
    rw [show (((k + 2 : ℕ) : ℤ) + 1) = (k : ℤ) + 3 by omega,
      show (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 3 - 1 by omega,
      show (k : ℤ) + 1 = (k : ℤ) + 3 - 2 by omega]
    exact hF ((k : ℤ) + 3) (by omega)
  change Complex.exp (Complex.I * F ((k : ℤ) + 1)) * _ =
    ((2 : ℝ) ^ (k + 1)) • sabraCoupling
      (twoBoundaryPrev2 (Complex.exp (Complex.I * F (-1)) * (b t).1)
        (Complex.exp (Complex.I * F 0) * (b t).2) (phaseTransformInit F (u t)) k)
      (twoBoundaryPrev1 (Complex.exp (Complex.I * F 0) * (b t).2) (phaseTransformInit F (u t)) k)
      (phaseTransformInit F (u t) k) (phaseTransformInit F (u t) (k + 1))
      (phaseTransformInit F (u t) (k + 2)) -
    (ν * ((2 : ℝ) ^ (k + 1)) ^ 2) • phaseTransformInit F (u t) k
  rw [hp2, hp1]
  simp only [phaseTransformInit_apply]
  rw [sabraCoupling_phase hF0 hF1 hF2]
  simp only [Complex.real_smul]; ring

/-- **Fibonacci phase invariance of the ideal Sabra IBVP**. -/
theorem IsIdealSabraSolution.phaseTransform {F : ℤ → ℝ} (hF : IsFibonacciPhaseSeq F)
    {a : ℕ → ℂ} {b : ℝ → ℂ × ℂ} {u : ℝ → ℕ → ℂ} (hu : IsIdealSabraSolution a b u) :
    IsIdealSabraSolution (phaseTransformInit F a) (phaseTransformBoundary F b)
      (phaseTransformTraj F u) := by
  rw [isIdealSabraSolution_iff_viscous_zero] at hu ⊢; exact hu.phaseTransform hF

/-- Exact single-shell viscous Gledzer solution $u_0(t) = e^{-4\nu t}$, $u_k(t) = 0$ ($k \ge 1$). -/
theorem isViscousGledzerSolution_singleShell (ν : ℝ) :
    IsViscousGledzerSolution ν (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ (0, 0))
      (fun t k ↦ if k = 0 then Real.exp (-4 * ν * t) else 0) := by
  refine ⟨fun k ↦ ?_, by ext k; by_cases hk : k = 0 <;> simp [hk], fun k t _ ↦ ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · simp only [hk, ↓reduceIte]; exact continuousOn_const
  · rcases k with _ | _ | _ | k
    · have hd : HasDerivAt (fun τ ↦ Real.exp (-4 * ν * τ)) (-4 * ν * Real.exp (-4 * ν * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-4 * ν)).exp
      exact hd.hasDerivWithinAt.congr_deriv (by simp [gledzerCoupling]; ring)
    · exact (hasDerivWithinAt_const t (Ici 0) 0).congr_deriv (by simp [gledzerCoupling])
    · exact (hasDerivWithinAt_const t (Ici 0) 0).congr_deriv (by simp [gledzerCoupling])
    · exact (hasDerivWithinAt_const t (Ici 0) 0).congr_deriv (by simp [gledzerCoupling])

/-- Exact single-shell viscous Sabra solution $u_0(t) = e^{-4\nu t}$, $u_k(t) = 0$ ($k \ge 1$). -/
theorem isViscousSabraSolution_singleShell (ν : ℝ) :
    IsViscousSabraSolution ν (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ (0, 0))
      (fun t k ↦ if k = 0 then (Real.exp (-4 * ν * t) : ℂ) else 0) := by
  refine ⟨fun k ↦ ?_, by ext k; by_cases hk : k = 0 <;> simp [hk], fun k t _ ↦ ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]
      exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · simp only [hk, ↓reduceIte]; exact continuousOn_const
  · rcases k with _ | _ | k
    · have hr : HasDerivAt (fun τ ↦ Real.exp (-4 * ν * τ)) (-4 * ν * Real.exp (-4 * ν * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-4 * ν)).exp
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).hasDerivWithinAt
        (s := Ici 0)).congr_deriv (by simp [sabraCoupling, Complex.real_smul]; ring)
    · exact (hasDerivWithinAt_const t (Ici 0) 0).congr_deriv (by simp [sabraCoupling])
    · exact (hasDerivWithinAt_const t (Ici 0) 0).congr_deriv (by simp [sabraCoupling])

/-- **Broken time-scaling symmetry in the viscous Gledzer model** for $\nu > 0$, $\alpha \ne 1$. -/
theorem viscousGledzer_not_timeScaleInvariant {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (hne : α ≠ 1) :
    ∃ (a : ℕ → ℝ) (b : ℝ → ℝ × ℝ) (u : ℝ → ℕ → ℝ),
      IsViscousGledzerSolution ν a b u ∧
        ¬ IsViscousGledzerSolution ν (α • a) (twoBoundaryTimeScale α b)
          (fun t ↦ α • u (α * t)) := by
  refine ⟨fun k ↦ if k = 0 then 1 else 0, fun _ ↦ (0, 0),
    fun t k ↦ if k = 0 then Real.exp (-4 * ν * t) else 0,
    isViscousGledzerSolution_singleShell ν, fun hbad ↦ hne ?_⟩
  have h1 := ((isViscousGledzerSolution_singleShell ν).timeScale hα).2.2 0 0 le_rfl
  have h2 := hbad.2.2 0 0 le_rfl
  have heq := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ h1 h2
  norm_num [twoBoundaryTimeScale, gledzerCoupling] at heq
  rcases heq with h | h <;> nlinarith

/-- **Broken time-scaling symmetry in the viscous Sabra model** for $\nu > 0$, $\alpha \ne 1$. -/
theorem viscousSabra_not_timeScaleInvariant {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (hne : α ≠ 1) :
    ∃ (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (u : ℝ → ℕ → ℂ),
      IsViscousSabraSolution ν a b u ∧
        ¬ IsViscousSabraSolution ν (α • a) (twoBoundaryTimeScale α b)
          (fun t ↦ α • u (α * t)) := by
  refine ⟨fun k ↦ if k = 0 then 1 else 0, fun _ ↦ (0, 0),
    fun t k ↦ if k = 0 then (Real.exp (-4 * ν * t) : ℂ) else 0,
    isViscousSabraSolution_singleShell ν, fun hbad ↦ hne ?_⟩
  have h1 := ((isViscousSabraSolution_singleShell ν).timeScale hα).2.2 0 0 le_rfl
  have h2 := hbad.2.2 0 0 le_rfl
  have heq := congrArg Complex.re ((uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ h1 h2)
  norm_num [twoBoundaryTimeScale, sabraCoupling, Complex.real_smul] at heq
  rcases heq with h | h <;> nlinarith

/-! ## 3. Five-Neighbor Two-Boundary Flow Maps, RG Operator, and Closed Invariant Curve -/

/-- Finite shell kinetic energy condition $\sum_{n \ge 1} \|a_n\|^2 < \infty$ (`a ∈ ℓ²`). -/
@[expose] def HasFiniteTwoBoundaryEnergy {𝕂 : Type*} [NormedAddCommGroup 𝕂] (a : ℕ → 𝕂) : Prop :=
  Summable fun k : ℕ ↦ ‖a k‖ ^ 2

theorem hasFiniteTwoBoundaryEnergy_iff {𝕂 : Type*} [NormedAddCommGroup 𝕂] (a : ℕ → 𝕂) :
    HasFiniteTwoBoundaryEnergy a ↔ Summable fun k : ℕ ↦ ‖a k‖ ^ 2 := Iff.rfl

theorem HasFiniteTwoBoundaryEnergy.smul {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {a : ℕ → 𝕂} (ha : HasFiniteTwoBoundaryEnergy a) (c : ℝ) :
    HasFiniteTwoBoundaryEnergy (c • a) := by
  simpa only [HasFiniteTwoBoundaryEnergy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow]
    using ha.mul_left (|c| ^ 2)

theorem HasFiniteTwoBoundaryEnergy.scaleUp {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {a : ℕ → 𝕂} (ha : HasFiniteTwoBoundaryEnergy a) (lam : ℝ) :
    HasFiniteTwoBoundaryEnergy (twoBoundaryScaleUp lam a) := by
  have hshift : Summable (fun k : ℕ ↦ ‖a (k + 1)‖ ^ 2) := (summable_nat_add_iff 1).mpr ha
  simpa only [HasFiniteTwoBoundaryEnergy, twoBoundaryScaleUp_apply, norm_smul, Real.norm_eq_abs,
    mul_pow] using hshift.mul_left (|lam| ^ 2)

theorem HasFiniteTwoBoundaryEnergy.phaseTransformInit {F : ℤ → ℝ} {a : ℕ → ℂ}
    (ha : HasFiniteTwoBoundaryEnergy a) :
    HasFiniteTwoBoundaryEnergy (phaseTransformInit F a) := by
  simpa [HasFiniteTwoBoundaryEnergy, phaseTransformInit_apply, mul_comm Complex.I] using ha

theorem contDiffOn_twoBoundaryShift {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {t : ℝ} (ht : 0 ≤ t) {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ContDiffOn ℝ 1 (twoBoundaryShift t b) (Ici 0) :=
  hb.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hs ↦ add_nonneg ht hs)

theorem contDiffOn_twoBoundaryTimeScale {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {α : ℝ} (hα : 0 ≤ α) {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ContDiffOn ℝ 1 (twoBoundaryTimeScale α b) (Ici 0) := by
  have hcb : ContDiffOn ℝ 1 (fun τ ↦ b (α * τ)) (Ici 0) :=
    hb.comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ hs ↦ mul_nonneg hα hs)
  exact ((contDiff_fst.comp_contDiffOn hcb).const_smul α).prodMk
    ((contDiff_snd.comp_contDiffOn hcb).const_smul α)

theorem continuousOn_twoBoundarySpaceScale {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {b : ℝ → 𝕂 × 𝕂} {u₁ : ℝ → 𝕂} (hb : ContinuousOn b (Ici 0)) (hu₁ : ContinuousOn u₁ (Ici 0)) :
    ContinuousOn (twoBoundarySpaceScale 2 b u₁) (Ici 0) :=
  (continuousOn_const.smul (continuous_snd.comp_continuousOn hb)).prodMk
    (continuousOn_const.smul hu₁)

theorem contDiffOn_twoBoundarySpaceScale {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {b : ℝ → 𝕂 × 𝕂} {u₁ : ℝ → 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Ici 0)) :
    ContDiffOn ℝ 1 (twoBoundarySpaceScale 2 b u₁) (Ici 0) :=
  ((contDiff_snd.comp_contDiffOn hb).const_smul (2 : ℝ)).prodMk (hu₁.const_smul (2 : ℝ))

theorem contDiffOn_phaseTransformBoundary {F : ℤ → ℝ} {b : ℝ → ℂ × ℂ}
    (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ContDiffOn ℝ 1 (phaseTransformBoundary F b) (Ici 0) :=
  (contDiffOn_const.mul (contDiff_fst.comp_contDiffOn hb)).prodMk
    (contDiffOn_const.mul (contDiff_snd.comp_contDiffOn hb))

theorem contDiffOn_one_of_hasDerivWithinAt_vec {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {f df : ℝ → 𝕂}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (df t) (Ici 0) t)
    (hdf : ContinuousOn df (Ici 0)) : ContDiffOn ℝ 1 f (Ici 0) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
    ⟨fun t ht ↦ (hf t ht).differentiableWithinAt,
      hdf.congr (fun t ht ↦ (hf t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))⟩

private lemma Icc_mem_nhdsWithin_Ici_of_lt {T t : ℝ} (ht : t < T) : Icc 0 T ∈ 𝓝[Ici 0] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht)) (fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
private lemma Ici_mem_nhdsWithin_Ici_of_gt {T t : ℝ} (ht : T < t) : Ici T ∈ 𝓝[Ici 0] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Ioi_mem_nhds ht)) (fun _ hs ↦ hs.2.le)
private lemma Icc_union_Ici_eq_Ici {T : ℝ} (hT : 0 ≤ T) : Icc 0 T ∪ Ici T = Ici 0 := by
  ext s; simp only [mem_union, mem_Icc, mem_Ici]
  exact ⟨fun h ↦ h.elim And.left (hT.trans ·), fun hs ↦ (le_total s T).imp (fun hle ↦ ⟨hs, hle⟩) id⟩

private lemma continuousOn_ite_le {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    {f g : ℝ → 𝕂} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Ici T)) (heq : f T = g T) :
    ContinuousOn (fun t ↦ if t ≤ T then f t else g t) (Ici 0) := by
  let v : ℝ → 𝕂 := fun t ↦ if t ≤ T then f t else g t
  have hvl : EqOn v f (Icc 0 T) := fun τ hτ ↦ ite_eq_left hτ.2
  have hvr : EqOn v g (Ici T) := fun τ hτ ↦ hτ.eq_or_lt.elim
    (fun h ↦ by dsimp only [v]; rw [← h, ite_eq_left le_rfl, heq])
    (fun h ↦ ite_eq_right (not_le.mpr h))
  intro t ht; rcases lt_trichotomy t T with hlt | rfl | hgt
  · exact ((hf t ⟨ht, hlt.le⟩).congr hvl (hvl ⟨ht, hlt.le⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt hlt)
  · rw [← Icc_union_Ici_eq_Ici hT]
    exact continuousWithinAt_union.mpr ⟨(hf t ⟨hT, le_rfl⟩).congr hvl (hvl ⟨hT, le_rfl⟩),
      (hg t le_rfl).congr hvr (hvr le_rfl)⟩
  · exact ((hg t hgt.le).congr hvr (hvr hgt.le)).mono_of_mem_nhdsWithin
      (Ici_mem_nhdsWithin_Ici_of_gt hgt)

private lemma hasDerivWithinAt_ite_le {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {f g k : ℝ → 𝕂} {T : ℝ} (hT : 0 ≤ T) (heq : f T = g T)
    (hf : ∀ τ ∈ Icc 0 T, HasDerivWithinAt f (k τ) (Icc 0 T) τ)
    (hg : ∀ τ ∈ Ici T, HasDerivWithinAt g (k τ) (Ici T) τ) :
    ∀ t ∈ Ici 0, HasDerivWithinAt (fun τ ↦ if τ ≤ T then f τ else g τ) (k t) (Ici 0) t := by
  let v : ℝ → 𝕂 := fun t ↦ if t ≤ T then f t else g t
  have hvl : EqOn v f (Icc 0 T) := fun τ hτ ↦ ite_eq_left hτ.2
  have hvr : EqOn v g (Ici T) := fun τ hτ ↦ hτ.eq_or_lt.elim
    (fun h ↦ by dsimp only [v]; rw [← h, ite_eq_left le_rfl, heq])
    (fun h ↦ ite_eq_right (not_le.mpr h))
  intro t ht; rcases lt_trichotomy t T with hlt | rfl | hgt
  · exact ((hf t ⟨ht, hlt.le⟩).congr hvl (hvl ⟨ht, hlt.le⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt hlt)
  · rw [← Icc_union_Ici_eq_Ici hT]
    exact ((hf t ⟨hT, le_rfl⟩).congr hvl (hvl ⟨hT, le_rfl⟩)).union
      ((hg t le_rfl).congr hvr (hvr le_rfl))
  · exact ((hg t hgt.le).congr hvr (hvr hgt.le)).mono_of_mem_nhdsWithin
      (Ici_mem_nhdsWithin_Ici_of_gt hgt)

/-- A **two-boundary shell flow map** $\Phi = \{\Phi_t\}_{t \ge 0}$ over $\mathbb{K}$ mapping a
finite-energy initial state $a \in \ell^2(\mathbb{N}, \mathbb{K})$ and a $C^1$ boundary pair
$b = (b_{-1}, b_0)$ on $[0, \infty)$ to $\Phi_t(a, b) \in \ell^2$, canonically normalized to `a`
outside $t \ge 0$ or outside the energy/$C^1$ domain. -/
structure TwoBoundaryFlowMap (𝕂 : Type*) [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂] where
  /-- Evolution map $(t, a, b) \mapsto \Phi_t(a, b)$. -/
  flow : ℝ → (ℕ → 𝕂) → (ℝ → 𝕂 × 𝕂) → (ℕ → 𝕂)
  /-- Initial condition $\Phi_0(a, b) = a$. -/
  init : ∀ (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂), flow 0 a b = a
  /-- Energy finiteness: $\Phi_t(a, b) \in \ell^2$ for $t \ge 0$, $a \in \ell^2$, $b \in C^1$. -/
  energy : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a →
    ∀ ⦃b : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b (Ici 0) → HasFiniteTwoBoundaryEnergy (flow t a b)
  /-- Causality on $[0, t]$. -/
  causal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a →
    ∀ ⦃b₁ b₂ : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b₁ (Ici 0) → ContDiffOn ℝ 1 b₂ (Ici 0) →
    EqOn b₁ b₂ (Icc 0 t) → flow t a b₁ = flow t a b₂
  /-- Non-autonomous semigroup law $\Phi_{t+s}(a, b) = \Phi_s(\Phi_t(a, b), b(t + \cdot))$. -/
  semigroup : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a →
    ∀ ⦃b : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b (Ici 0) →
    flow (t + s) a b = flow s (flow t a b) (twoBoundaryShift t b)
  /-- Canonical normalization for $t < 0$. -/
  flow_of_neg : ∀ ⦃t : ℝ⦄, t < 0 → ∀ (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂), flow t a b = a
  /-- Canonical normalization when $a$ does not have finite shell energy. -/
  flow_of_not_energy : ∀ (t : ℝ) ⦃a : ℕ → 𝕂⦄ (b : ℝ → 𝕂 × 𝕂),
    ¬ HasFiniteTwoBoundaryEnergy a → flow t a b = a
  /-- Canonical normalization when $b$ is not $C^1$ on $[0, \infty)$. -/
  flow_of_not_contDiffOn : ∀ (t : ℝ) (a : ℕ → 𝕂) ⦃b : ℝ → 𝕂 × 𝕂⦄,
    ¬ ContDiffOn ℝ 1 b (Ici 0) → flow t a b = a

@[ext]
theorem TwoBoundaryFlowMap.ext {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {Φ₁ Φ₂ : TwoBoundaryFlowMap 𝕂} (h : ∀ t a b, Φ₁.flow t a b = Φ₂.flow t a b) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; congr; ext t a b k; exact congrFun (h t a b) k

theorem TwoBoundaryFlowMap.ext_nonneg {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {Φ₁ Φ₂ : TwoBoundaryFlowMap 𝕂}
    (h : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a →
      ∀ ⦃b : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b (Ici 0) → Φ₁.flow t a b = Φ₂.flow t a b) :
    Φ₁ = Φ₂ := by
  ext t a b k
  by_cases ha : HasFiniteTwoBoundaryEnergy a
  · by_cases hb : ContDiffOn ℝ 1 b (Ici 0)
    · rcases lt_or_ge t 0 with ht | ht
      · rw [Φ₁.flow_of_neg ht, Φ₂.flow_of_neg ht]
      · exact congrFun (h ht ha hb) k
    · rw [Φ₁.flow_of_not_contDiffOn t a hb, Φ₂.flow_of_not_contDiffOn t a hb]
  · rw [Φ₁.flow_of_not_energy t b ha, Φ₂.flow_of_not_energy t b ha]

/-- Time-scale invariance of a `TwoBoundaryFlowMap`. -/
@[expose] def IsTwoBoundaryTimeScaleInvariant {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] (Φ : TwoBoundaryFlowMap 𝕂) : Prop :=
  ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a →
    ∀ ⦃b : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b (Ici 0) →
    Φ.flow t a b = (1 / α) • Φ.flow (t / α) (α • a) (twoBoundaryTimeScale α b)

/-- Fibonacci phase invariance of a complex `TwoBoundaryFlowMap`. -/
@[expose] def IsPhaseInvariantFlowMap (Φ : TwoBoundaryFlowMap ℂ) : Prop :=
  ∀ ⦃F : ℤ → ℝ⦄, IsFibonacciPhaseSeq F → ∀ ⦃t : ℝ⦄, 0 ≤ t →
    ∀ ⦃a : ℕ → ℂ⦄, HasFiniteTwoBoundaryEnergy a → ∀ ⦃b : ℝ → ℂ × ℂ⦄, ContDiffOn ℝ 1 b (Ici 0) →
    Φ.flow t (phaseTransformInit F a) (phaseTransformBoundary F b) =
      phaseTransformInit F (Φ.flow t a b)

/-- $N$-level regularization predicate for a five-neighbor coupling `cpl`. -/
@[expose] def IsTwoBoundaryNLevelRegularization {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (N : ℕ) (Φ : TwoBoundaryFlowMap 𝕂) :
    Prop :=
  ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a → ∀ ⦃b : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b (Ici 0) →
    ∀ ⦃k : ℕ⦄, k < N →
      ContinuousOn (fun t ↦ Φ.flow t a b k) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ Φ.flow τ a b k)
          (((2 : ℝ) ^ (k + 1)) •
            cpl (twoBoundaryPrev2 (b t).1 (b t).2 (Φ.flow t a b) k)
              (twoBoundaryPrev1 (b t).2 (Φ.flow t a b) k)
              (Φ.flow t a b k) (Φ.flow t a b (k + 1)) (Φ.flow t a b (k + 2))) (Ici 0) t

@[simp] theorem isTwoBoundaryNLevelRegularization_zero {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (Φ : TwoBoundaryFlowMap 𝕂) :
    IsTwoBoundaryNLevelRegularization cpl 0 Φ :=
  fun {_} _ {_} _ {_} hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Largest-scale $C^1$ functional IVP solution predicate for $\mathcal{R}[\Phi]$. -/
@[expose] def IsTwoBoundaryRgShell1Sol {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (Φ : TwoBoundaryFlowMap 𝕂)
    (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂) (u₁ : ℝ → 𝕂) : Prop :=
  ContDiffOn ℝ 1 u₁ (Ici 0) ∧ u₁ 0 = a 0 ∧
    ∀ t ∈ Ici (0 : ℝ),
      let uTilde := Φ.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁)
      HasDerivWithinAt u₁
        ((2 : ℝ) • cpl (b t).1 (b t).2 (u₁ t) ((1 / 2 : ℝ) • uTilde 0) ((1 / 2 : ℝ) • uTilde 1))
        (Ici 0) t

/-- Renormalizability of a `TwoBoundaryFlowMap` with respect to `cpl`. -/
@[expose] def IsTwoBoundaryRenormalizable {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (Φ : TwoBoundaryFlowMap 𝕂) : Prop :=
  ∀ ⦃a : ℕ → 𝕂⦄, HasFiniteTwoBoundaryEnergy a → ∀ ⦃b : ℝ → 𝕂 × 𝕂⦄, ContDiffOn ℝ 1 b (Ici 0) →
    ∃ u₁ : ℝ → 𝕂, IsTwoBoundaryRgShell1Sol cpl Φ a b u₁ ∧
      ∀ v₁ : ℝ → 𝕂, IsTwoBoundaryRgShell1Sol cpl Φ a b v₁ → EqOn v₁ u₁ (Ici 0)

/-- Canonical shell-1 trajectory $u_1$ of a renormalizable flow map $\Phi$. -/
@[expose] noncomputable def twoBoundaryRgShell1 {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    (hΦ : IsTwoBoundaryRenormalizable cpl Φ) (a : ℕ → 𝕂) (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0)) : ℝ → 𝕂 :=
  (hΦ ha hb).choose

theorem twoBoundaryRgShell1_spec {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    (hΦ : IsTwoBoundaryRenormalizable cpl Φ) (a : ℕ → 𝕂) (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsTwoBoundaryRgShell1Sol cpl Φ a b (twoBoundaryRgShell1 hΦ a ha hb) ∧
      ∀ v₁ : ℝ → 𝕂, IsTwoBoundaryRgShell1Sol cpl Φ a b v₁ →
        EqOn v₁ (twoBoundaryRgShell1 hΦ a ha hb) (Ici 0) :=
  (hΦ ha hb).choose_spec

/-- Assembly $S^- \tilde{u}(t) + (u_1(t), 0, 0, \ldots)$ for $\mathcal{R}[\Phi]$. -/
@[expose] noncomputable def twoBoundaryRgAssemble {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] (Φ : TwoBoundaryFlowMap 𝕂) (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂) (u₁ : ℝ → 𝕂)
    (t : ℝ) : ℕ → 𝕂
  | 0 => u₁ t
  | k + 1 => (1 / 2 : ℝ) • Φ.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁) k

theorem HasFiniteTwoBoundaryEnergy.twoBoundaryRgAssemble {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {Φ : TwoBoundaryFlowMap 𝕂} {t : ℝ} (ht : 0 ≤ t) {a : ℕ → 𝕂}
    (ha : HasFiniteTwoBoundaryEnergy a) {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0))
    {u₁ : ℝ → 𝕂} (hu₁ : ContDiffOn ℝ 1 u₁ (Ici 0)) :
    HasFiniteTwoBoundaryEnergy (Papers.arxiv_2408_04659.twoBoundaryRgAssemble Φ a b u₁ t) := by
  have htail : Summable fun k : ℕ ↦
      ‖Papers.arxiv_2408_04659.twoBoundaryRgAssemble Φ a b u₁ t (k + 1)‖ ^ 2 :=
    (Φ.energy ht (ha.scaleUp 2) (contDiffOn_twoBoundarySpaceScale hb hu₁)).smul (1 / 2)
  exact (summable_nat_add_iff 1).mp htail

private lemma scaleUp_twoBoundaryRgAssemble {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    (Φ : TwoBoundaryFlowMap 𝕂) (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂) (u₁ : ℝ → 𝕂) (t : ℝ) :
    twoBoundaryScaleUp 2 (twoBoundaryRgAssemble Φ a b u₁ t) =
      Φ.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁) := by
  ext k; simp [twoBoundaryScaleUp, twoBoundaryRgAssemble, smul_smul]

private lemma isTwoBoundaryRgShell1Sol_shift {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    {a : ℕ → 𝕂} {b : ℝ → 𝕂 × 𝕂} {u₁ : ℝ → 𝕂} {t : ℝ}
    (ht : 0 ≤ t) (ha : HasFiniteTwoBoundaryEnergy a) (hb : ContDiffOn ℝ 1 b (Ici 0))
    (hu₁ : IsTwoBoundaryRgShell1Sol cpl Φ a b u₁) :
    IsTwoBoundaryRgShell1Sol cpl Φ (twoBoundaryRgAssemble Φ a b u₁ t) (twoBoundaryShift t b)
      (fun τ ↦ u₁ (t + τ)) := by
  have hmaps : MapsTo (fun τ : ℝ ↦ t + τ) (Ici 0) (Ici 0) := fun τ hτ ↦ add_nonneg ht hτ
  have hcd_bTilde := contDiffOn_twoBoundarySpaceScale hb hu₁.1
  refine ⟨hu₁.1.comp (contDiff_const.add contDiff_id).contDiffOn hmaps,
    by simp [twoBoundaryRgAssemble], fun τ hτ ↦ ?_⟩
  have hb_eq : twoBoundarySpaceScale 2 (twoBoundaryShift t b) (fun r ↦ u₁ (t + r)) =
      twoBoundaryShift t (twoBoundarySpaceScale 2 b u₁) := by ext r <;> rfl
  have hflow_eq :
      Φ.flow τ (twoBoundaryScaleUp 2 (twoBoundaryRgAssemble Φ a b u₁ t))
          (twoBoundarySpaceScale 2 (twoBoundaryShift t b) (fun r ↦ u₁ (t + r))) =
        Φ.flow (t + τ) (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁) := by
    rw [scaleUp_twoBoundaryRgAssemble, hb_eq, ← Φ.semigroup ht hτ (ha.scaleUp 2) hcd_bTilde]
  have hlin : HasDerivWithinAt (fun r : ℝ ↦ t + r) 1 (Ici 0) τ := by
    simpa using ((hasDerivAt_id τ).const_add t).hasDerivWithinAt
  have hd_shift := (hu₁.2.2 (t + τ) (add_nonneg ht hτ)).scomp τ hlin hmaps
  simpa only [Function.comp_def, one_smul, hflow_eq, twoBoundaryShift_apply] using hd_shift

private lemma rgShell1_eqOn_Icc_of_eqOn {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    (hΦ : IsTwoBoundaryRenormalizable cpl Φ) {T : ℝ} (hT : 0 < T) {a : ℕ → 𝕂}
    (ha : HasFiniteTwoBoundaryEnergy a) {b₁ b₂ : ℝ → 𝕂 × 𝕂}
    (hb₁ : ContDiffOn ℝ 1 b₁ (Ici 0)) (hb₂ : ContDiffOn ℝ 1 b₂ (Ici 0))
    (hbeq : EqOn b₁ b₂ (Icc 0 T)) :
    EqOn (twoBoundaryRgShell1 hΦ a ha hb₁) (twoBoundaryRgShell1 hΦ a ha hb₂) (Icc 0 T) := by
  let v₁ := twoBoundaryRgShell1 hΦ a ha hb₂
  have hv₁ : IsTwoBoundaryRgShell1Sol cpl Φ a b₂ v₁ := (twoBoundaryRgShell1_spec hΦ a ha hb₂).1
  let a' := twoBoundaryRgAssemble Φ a b₂ v₁ T
  have ha' : HasFiniteTwoBoundaryEnergy a' := ha.twoBoundaryRgAssemble hT.le hb₂ hv₁.1
  have hb₁_shift : ContDiffOn ℝ 1 (twoBoundaryShift T b₁) (Ici 0) :=
    contDiffOn_twoBoundaryShift hT.le hb₁
  let z₁ := twoBoundaryRgShell1 hΦ a' ha' hb₁_shift
  have hz₁ : IsTwoBoundaryRgShell1Sol cpl Φ a' (twoBoundaryShift T b₁) z₁ :=
    (twoBoundaryRgShell1_spec hΦ a' ha' hb₁_shift).1
  let g : ℝ → 𝕂 := fun t ↦ if t ≤ T then v₁ t else z₁ (t - T)
  have hg_T : v₁ T = z₁ 0 := by rw [hz₁.2.1]; rfl
  have hg_Icc : EqOn g v₁ (Icc 0 T) := fun t ht ↦ ite_eq_left ht.2
  have hg_IciT : ∀ r ≥ 0, g (T + r) = z₁ r := fun r hr ↦ hr.eq_or_lt.elim
    (fun h ↦ by dsimp only [g]; rw [← h, add_zero, ite_eq_left le_rfl, hg_T])
    (fun h ↦ by dsimp only [g]; rw [ite_eq_right (not_le.mpr (by linarith)), add_sub_cancel_left])
  have hg_subT : EqOn g (fun r ↦ z₁ (r - T)) (Ici T) := fun r (hr : T ≤ r) ↦ by
    simpa [add_sub_cancel] using hg_IciT (r - T) (sub_nonneg.mpr hr)
  have hm_T : MapsTo (fun r : ℝ ↦ r - T) (Ici T) (Ici 0) := fun r (hr : T ≤ r) ↦ sub_nonneg.mpr hr
  have hg_cd : ContDiffOn ℝ 1 g (Ici 0) := by
    have hmatch_deriv : derivWithin v₁ (Ici 0) T = derivWithin z₁ (Ici 0) (T - T) := by
      rw [(hv₁.2.2 T hT.le).derivWithin (uniqueDiffOn_Ici 0 T hT.le), sub_self,
        (hz₁.2.2 0 self_mem_Ici).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici),
        Φ.init, scaleUp_twoBoundaryRgAssemble]
      simp only [twoBoundaryShift, add_zero, hbeq ⟨hT.le, le_rfl⟩, hg_T]
    refine contDiffOn_one_of_hasDerivWithinAt_vec
      (hasDerivWithinAt_ite_le hT.le (by rw [sub_self]; exact hg_T)
        (k := fun t ↦ if t ≤ T then derivWithin v₁ (Ici 0) t else derivWithin z₁ (Ici 0) (t - T))
        (fun τ hτ ↦ by rw [ite_eq_left hτ.2]; exact
          ((hv₁.1.differentiableOn (by simp) τ hτ.1).hasDerivWithinAt).mono Icc_subset_Ici_self)
        (fun τ (hτ : T ≤ τ) ↦ by
          rw [hτ.eq_or_lt.elim (fun h ↦ by rw [← h, ite_eq_left le_rfl, hmatch_deriv])
            (fun hgt ↦ ite_eq_right (not_le.mpr hgt))]
          have hdz := (hz₁.1.differentiableOn (by simp) (τ - T)
            (sub_nonneg.mpr hτ)).hasDerivWithinAt
          simpa [Function.comp_def, one_smul] using
            hdz.scomp τ ((hasDerivAt_id' τ).sub_const T).hasDerivWithinAt hm_T))
      (continuousOn_ite_le hT.le
        ((hv₁.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self)
        ((hz₁.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
          (continuousOn_id.sub continuousOn_const) hm_T) hmatch_deriv)
  have hg_sol : IsTwoBoundaryRgShell1Sol cpl Φ a b₁ g := by
    refine ⟨hg_cd, by simp [g, hT.le, hv₁.2.1], fun t ht ↦ ?_⟩
    have ha_up := ha.scaleUp 2
    have ha'_up := ha'.scaleUp 2
    have hcd_bg := contDiffOn_twoBoundarySpaceScale hb₁ hg_cd
    have hcd_bv := contDiffOn_twoBoundarySpaceScale hb₂ hv₁.1
    have hbT_eq : EqOn (twoBoundarySpaceScale 2 b₁ g) (twoBoundarySpaceScale 2 b₂ v₁) (Icc 0 T) :=
      fun s hs ↦ by simp [twoBoundarySpaceScale, hbeq hs, hg_Icc hs]
    have hflow_T := Φ.causal hT.le ha_up hcd_bg hcd_bv hbT_eq
    rcases lt_trichotomy t T with hlt | heq | hgt
    · have hflow_t := Φ.causal ht ha_up hcd_bg hcd_bv (hbT_eq.mono (Icc_subset_Icc_right hlt.le))
      have hd_vT := ((hv₁.2.2 t ht).mono Icc_subset_Ici_self).congr hg_Icc (hg_Icc ⟨ht, hlt.le⟩)
      exact (hd_vT.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hlt)).congr_deriv
        (by rw [hflow_t, hbeq ⟨ht, hlt.le⟩, hg_Icc ⟨ht, hlt.le⟩])
    · rw [heq]
      have hd_left : HasDerivWithinAt g
          ((2 : ℝ) • cpl (b₁ T).1 (b₁ T).2 (g T)
            ((1 / 2 : ℝ) • Φ.flow T (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b₁ g) 0)
            ((1 / 2 : ℝ) • Φ.flow T (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b₁ g) 1))
          (Iic T) T := by
        have hd_vT := ((hv₁.2.2 T hT.le).mono Icc_subset_Ici_self).congr hg_Icc
          (hg_Icc ⟨hT.le, le_rfl⟩)
        have hmem_left : Icc 0 T ∈ 𝓝[Iic T] T :=
          mem_of_superset (inter_mem_nhdsWithin (Iic T) (Ioi_mem_nhds hT))
            fun _ hs ↦ ⟨hs.2.le, hs.1⟩
        exact (hd_vT.mono_of_mem_nhdsWithin hmem_left).congr_deriv
          (by rw [hflow_T, hbeq ⟨hT.le, le_rfl⟩, hg_Icc ⟨hT.le, le_rfl⟩])
      have hd_right : HasDerivWithinAt g
          ((2 : ℝ) • cpl (b₁ T).1 (b₁ T).2 (g T)
            ((1 / 2 : ℝ) • Φ.flow T (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b₁ g) 0)
            ((1 / 2 : ℝ) • Φ.flow T (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b₁ g) 1))
          (Ici T) T := by
        have hlin : HasDerivWithinAt (fun r : ℝ ↦ r - T) 1 (Ici T) T := by
          simpa using ((hasDerivAt_id T).sub_const T).hasDerivWithinAt
        have hz0 : HasDerivWithinAt z₁
            ((2 : ℝ) • cpl (twoBoundaryShift T b₁ 0).1 (twoBoundaryShift T b₁ 0).2 (z₁ 0)
              ((1 / 2 : ℝ) • Φ.flow 0 (twoBoundaryScaleUp 2 a')
                (twoBoundarySpaceScale 2 (twoBoundaryShift T b₁) z₁) 0)
              ((1 / 2 : ℝ) • Φ.flow 0 (twoBoundaryScaleUp 2 a')
                (twoBoundarySpaceScale 2 (twoBoundaryShift T b₁) z₁) 1))
            (Ici 0) (T - T) := by rw [sub_self]; exact hz₁.2.2 0 le_rfl
        have hcomp := HasDerivWithinAt.scomp (h := fun r : ℝ ↦ r - T) T hz0 hlin hm_T
        simp only [Function.comp_def, one_smul] at hcomp
        refine (hcomp.congr hg_subT (hg_subT le_rfl)).congr_deriv ?_
        have hfa' : Φ.flow 0 (twoBoundaryScaleUp 2 a')
            (twoBoundarySpaceScale 2 (twoBoundaryShift T b₁) z₁) =
            Φ.flow T (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b₂ v₁) := by
          rw [Φ.init, scaleUp_twoBoundaryRgAssemble]
        rw [hfa', ← hflow_T]; simp [twoBoundaryShift, g, hg_T]
      have hu := hd_left.union hd_right
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      exact hu.hasDerivWithinAt
    · set τ := t - T
      have hτ : 0 < τ := sub_pos.mpr hgt
      have hflow_gt :
          Φ.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b₁ g) =
            Φ.flow τ (twoBoundaryScaleUp 2 a')
              (twoBoundarySpaceScale 2 (twoBoundaryShift T b₁) z₁) := by
        rw [show t = T + τ by simp [τ], Φ.semigroup hT.le hτ.le ha_up hcd_bg, hflow_T,
          ← scaleUp_twoBoundaryRgAssemble]
        refine Φ.causal hτ.le ha'_up (contDiffOn_twoBoundaryShift hT.le hcd_bg)
          (contDiffOn_twoBoundarySpaceScale hb₁_shift hz₁.1) fun r hr ↦ ?_
        simp [twoBoundaryShift, twoBoundarySpaceScale, hg_IciT r hr.1]
      have hlin : HasDerivWithinAt (fun r : ℝ ↦ r - T) 1 (Ici T) t := by
        simpa using ((hasDerivAt_id t).sub_const T).hasDerivWithinAt
      have hcomp := (hz₁.2.2 τ hτ.le).scomp t hlin hm_T
      simp only [Function.comp_def, one_smul] at hcomp
      refine ((hcomp.congr hg_subT (hg_subT hgt.le)).mono_of_mem_nhdsWithin
        (Ici_mem_nhdsWithin_Ici_of_gt hgt)).congr_deriv ?_
      rw [hflow_gt]; simp [twoBoundaryShift, τ, add_sub_cancel, hg_subT hgt.le]
  have hgu := (twoBoundaryRgShell1_spec hΦ a ha hb₁).2 g hg_sol
  exact fun t ht ↦ (hgu ht.1).symm.trans (hg_Icc ht)

/-- **Five-neighbor renormalization group (RG) operator** $\mathcal{R}[\Phi]$. -/
@[expose] noncomputable def twoBoundaryRgOp {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (Φ : TwoBoundaryFlowMap 𝕂)
    (hΦ : IsTwoBoundaryRenormalizable cpl Φ) : TwoBoundaryFlowMap 𝕂 where
  flow t a b :=
    @dite _ (0 < t ∧ HasFiniteTwoBoundaryEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0))
      (Classical.propDecidable _)
      (fun h ↦ twoBoundaryRgAssemble Φ a b (twoBoundaryRgShell1 hΦ a h.2.1 h.2.2) t)
      (fun _ ↦ a)
  init _ _ := dite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim)
  energy {t} ht {a} ha {b} hb := by
    rcases ht.eq_or_lt with rfl | hgt
    · rw [dite_eq_right (fun h : 0 < (0 : ℝ) ∧ _ ↦ (lt_irrefl 0 h.1).elim)]; exact ha
    · rw [dite_eq_left ⟨hgt, ha, hb⟩]
      exact ha.twoBoundaryRgAssemble ht hb (twoBoundaryRgShell1_spec hΦ a ha hb).1.1
  causal {t} ht {a} ha {b₁ b₂} hb₁ hb₂ hbeq := by
    rcases ht.eq_or_lt with rfl | hpos
    · rw [dite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim),
        dite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim)]
    · rw [dite_eq_left ⟨hpos, ha, hb₁⟩, dite_eq_left ⟨hpos, ha, hb₂⟩]
      have hu_eq := rgShell1_eqOn_Icc_of_eqOn hΦ hpos ha hb₁ hb₂ hbeq
      ext k; rcases k with _ | k
      · exact hu_eq ⟨ht, le_rfl⟩
      · simp only [twoBoundaryRgAssemble]; congr 1
        refine congrFun (Φ.causal ht (ha.scaleUp 2)
          (contDiffOn_twoBoundarySpaceScale hb₁ (twoBoundaryRgShell1_spec hΦ a ha hb₁).1.1)
          (contDiffOn_twoBoundarySpaceScale hb₂ (twoBoundaryRgShell1_spec hΦ a ha hb₂).1.1)
          fun s hs ↦ ?_) k
        simp [twoBoundarySpaceScale, hbeq hs, hu_eq hs]
  semigroup {t s} ht hs {a} ha {b} hb := by
    have hagree : ∀ {τ : ℝ}, 0 ≤ τ → ∀ {x : ℕ → 𝕂} (hx : HasFiniteTwoBoundaryEnergy x)
        {c : ℝ → 𝕂 × 𝕂} (hc : ContDiffOn ℝ 1 c (Ici 0)),
        (@dite _ (0 < τ ∧ HasFiniteTwoBoundaryEnergy x ∧ ContDiffOn ℝ 1 c (Ici 0))
          (Classical.propDecidable _)
          (fun h ↦ twoBoundaryRgAssemble Φ x c (twoBoundaryRgShell1 hΦ x h.2.1 h.2.2) τ)
          (fun _ ↦ x)) =
          twoBoundaryRgAssemble Φ x c (twoBoundaryRgShell1 hΦ x hx hc) τ := by
      intro τ hτ x hx c hc
      rcases hτ.eq_or_lt with rfl | hpos
      · rw [dite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim)]
        ext k; rcases k with _ | k
        · exact (twoBoundaryRgShell1_spec hΦ x hx hc).1.2.1.symm
        · simp [twoBoundaryRgAssemble, Φ.init, smul_smul]
      · exact dite_eq_left ⟨hpos, hx, hc⟩
    have hb_sh := contDiffOn_twoBoundaryShift ht hb
    let u₁ := twoBoundaryRgShell1 hΦ a ha hb
    have hu₁ := (twoBoundaryRgShell1_spec hΦ a ha hb).1
    let a' := twoBoundaryRgAssemble Φ a b u₁ t
    have ha' : HasFiniteTwoBoundaryEnergy a' :=
      HasFiniteTwoBoundaryEnergy.twoBoundaryRgAssemble (Φ := Φ) ht ha hb hu₁.1
    rw [hagree (add_nonneg ht hs) ha hb, hagree ht ha hb, hagree hs ha' hb_sh]
    have hu_sh_eq : EqOn (fun τ ↦ u₁ (t + τ)) (twoBoundaryRgShell1 hΦ a' ha' hb_sh) (Ici 0) :=
      (twoBoundaryRgShell1_spec hΦ a' ha' hb_sh).2 _ (isTwoBoundaryRgShell1Sol_shift ht ha hb hu₁)
    ext k; rcases k with _ | k
    · exact hu_sh_eq hs
    · simp only [twoBoundaryRgAssemble]; congr 1
      have hcd_bu := contDiffOn_twoBoundarySpaceScale hb hu₁.1
      rw [Φ.semigroup ht hs (ha.scaleUp 2) hcd_bu, ← scaleUp_twoBoundaryRgAssemble]
      refine congrFun (Φ.causal hs (ha'.scaleUp 2) (contDiffOn_twoBoundaryShift ht hcd_bu)
        (contDiffOn_twoBoundarySpaceScale hb_sh (twoBoundaryRgShell1_spec hΦ a' ha' hb_sh).1.1)
        fun r hr ↦ ?_) k
      simp only [twoBoundaryShift, twoBoundarySpaceScale]
      exact congrArg (fun z ↦ ((2 : ℝ) • (b (t + r)).2, (2 : ℝ) • z)) (hu_sh_eq hr.1)
  flow_of_neg {_} ht _ _ := dite_eq_right (fun h ↦ (not_lt_of_gt ht h.1).elim)
  flow_of_not_energy _ {_} _ ha := dite_eq_right (fun h ↦ ha h.2.1)
  flow_of_not_contDiffOn _ _ {_} hb := dite_eq_right (fun h ↦ hb h.2.2)

theorem twoBoundaryRgOp_flow_eq {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    (hΦ : IsTwoBoundaryRenormalizable cpl Φ) {t : ℝ} (ht : 0 ≤ t) {a : ℕ → 𝕂}
    (ha : HasFiniteTwoBoundaryEnergy a) {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    (twoBoundaryRgOp cpl Φ hΦ).flow t a b 0 = twoBoundaryRgShell1 hΦ a ha hb t ∧
      ∀ k : ℕ, (twoBoundaryRgOp cpl Φ hΦ).flow t a b (k + 1) =
        (1 / 2 : ℝ) • Φ.flow t (twoBoundaryScaleUp 2 a)
          (twoBoundarySpaceScale 2 b (twoBoundaryRgShell1 hΦ a ha hb)) k := by
  rcases ht.eq_or_lt with rfl | hpos
  · refine ⟨?_, fun k ↦ ?_⟩
    · rw [(twoBoundaryRgOp cpl Φ hΦ).init, (twoBoundaryRgShell1_spec hΦ a ha hb).1.2.1]
    · rw [(twoBoundaryRgOp cpl Φ hΦ).init, Φ.init, twoBoundaryScaleUp_apply, smul_smul]; norm_num
  · refine ⟨?_, fun k ↦ ?_⟩ <;>
    · dsimp only [twoBoundaryRgOp]; rw [dite_eq_left ⟨hpos, ha, hb⟩]; rfl

/-- **Lifting of $N$-level regularizations to $(N + 1)$-level regularizations by $\mathcal{R}$**. -/
theorem twoBoundaryRgOp_isNLevelRegularization {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂}
    (hcpl_hom : ∀ (α : ℝ) (x₁ x₂ x₃ x₄ x₅ : 𝕂),
      cpl (α • x₁) (α • x₂) (α • x₃) (α • x₄) (α • x₅) = (α ^ 2) • cpl x₁ x₂ x₃ x₄ x₅)
    {N : ℕ} {Φ : TwoBoundaryFlowMap 𝕂} (hΦ : IsTwoBoundaryRenormalizable cpl Φ)
    (hN : IsTwoBoundaryNLevelRegularization cpl N Φ) :
    IsTwoBoundaryNLevelRegularization cpl (N + 1) (twoBoundaryRgOp cpl Φ hΦ) := by
  intro a ha b hb k hk
  let Ψ := twoBoundaryRgOp cpl Φ hΦ
  let u₁ := twoBoundaryRgShell1 hΦ a ha hb
  have hu₁ := (twoBoundaryRgShell1_spec hΦ a ha hb).1
  have hcd_bu := contDiffOn_twoBoundarySpaceScale hb hu₁.1
  rcases k with _ | m
  · have heq0 : EqOn (fun t ↦ Ψ.flow t a b 0) u₁ (Ici 0) :=
      fun t ht ↦ (twoBoundaryRgOp_flow_eq hΦ ht ha hb).1
    refine ⟨hu₁.1.continuousOn.congr heq0, fun t ht ↦ ?_⟩
    refine ((hu₁.2.2 t ht).congr heq0 (heq0 ht)).congr_deriv ?_
    have h0 := (twoBoundaryRgOp_flow_eq hΦ ht ha hb).1
    have h1 := (twoBoundaryRgOp_flow_eq hΦ ht ha hb).2 0
    have h2 := (twoBoundaryRgOp_flow_eq hΦ ht ha hb).2 1
    change _ = ((2 : ℝ) ^ (0 + 1)) • cpl (b t).1 (b t).2 (Ψ.flow t a b 0)
      (Ψ.flow t a b 1) (Ψ.flow t a b 2)
    rw [pow_one, h0, h1, h2]
  · obtain ⟨hm_cont, hm_deriv⟩ := hN (ha.scaleUp 2) hcd_bu (Nat.lt_of_succ_lt_succ hk)
    have heqm : EqOn (fun t ↦ Ψ.flow t a b (m + 1))
        (fun t ↦ (1 / 2 : ℝ) •
          Φ.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁) m) (Ici 0) :=
      fun t ht ↦ (twoBoundaryRgOp_flow_eq hΦ ht ha hb).2 m
    refine ⟨(hm_cont.const_smul (1 / 2 : ℝ)).congr heqm, fun t ht ↦ ?_⟩
    refine (((hm_deriv t ht).const_smul (1 / 2 : ℝ)).congr heqm (heqm ht)).congr_deriv ?_
    let uT := Φ.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁)
    have hpsi_eq : uT = twoBoundaryScaleUp 2 (Ψ.flow t a b) := by
      ext j
      change uT j = (2 : ℝ) • (twoBoundaryRgOp cpl Φ hΦ).flow t a b (j + 1)
      rw [(twoBoundaryRgOp_flow_eq hΦ ht ha hb).2 j, smul_smul]; norm_num; rfl
    have hb_eq :
        twoBoundarySpaceScale 2 b u₁ t = ((2 : ℝ) • (b t).2, (2 : ℝ) • Ψ.flow t a b 0) := by
      simp [twoBoundarySpaceScale, Ψ, u₁, (twoBoundaryRgOp_flow_eq hΦ ht ha hb).1]
    have hp2 : twoBoundaryPrev2 (twoBoundarySpaceScale 2 b u₁ t).1
        (twoBoundarySpaceScale 2 b u₁ t).2 uT m =
        (2 : ℝ) • twoBoundaryPrev2 (b t).1 (b t).2 (Ψ.flow t a b) (m + 1) := by
      rw [hb_eq, hpsi_eq]; exact twoBoundaryPrev2_scaleUp 2 (b t).1 (b t).2 (Ψ.flow t a b) m
    have hp1 : twoBoundaryPrev1 (twoBoundarySpaceScale 2 b u₁ t).2 uT m =
        (2 : ℝ) • twoBoundaryPrev1 (b t).2 (Ψ.flow t a b) (m + 1) := by
      rw [hb_eq, hpsi_eq]; exact twoBoundaryPrev1_scaleUp 2 (b t).2 (Ψ.flow t a b) m
    change (1 / 2 : ℝ) • ((2 : ℝ) ^ (m + 1)) • cpl
      (twoBoundaryPrev2 (twoBoundarySpaceScale 2 b u₁ t).1 (twoBoundarySpaceScale 2 b u₁ t).2 uT m)
      (twoBoundaryPrev1 (twoBoundarySpaceScale 2 b u₁ t).2 uT m)
      (uT m) (uT (m + 1)) (uT (m + 2)) = _
    rw [hp2, hp1, congrFun hpsi_eq m, congrFun hpsi_eq (m + 1), congrFun hpsi_eq (m + 2),
      twoBoundaryScaleUp_apply, twoBoundaryScaleUp_apply, twoBoundaryScaleUp_apply,
      hcpl_hom, smul_smul, smul_smul]
    congr 1; simp only [pow_succ']; ring

/-- **Preservation of time-scale invariance by $\mathcal{R}$**. -/
theorem twoBoundaryRgOp_timeScaleInvariant {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂}
    (hcpl_hom : ∀ (α : ℝ) (x₁ x₂ x₃ x₄ x₅ : 𝕂),
      cpl (α • x₁) (α • x₂) (α • x₃) (α • x₄) (α • x₅) = (α ^ 2) • cpl x₁ x₂ x₃ x₄ x₅)
    {Φ : TwoBoundaryFlowMap 𝕂} (hΦ : IsTwoBoundaryRenormalizable cpl Φ)
    (hts : IsTwoBoundaryTimeScaleInvariant Φ) :
    IsTwoBoundaryTimeScaleInvariant (twoBoundaryRgOp cpl Φ hΦ) := by
  intro α hα t ht a ha b hb
  have hbα := contDiffOn_twoBoundaryTimeScale hα.le hb
  let u₁α := twoBoundaryRgShell1 hΦ (α • a) (ha.smul α) hbα
  have hu₁α := (twoBoundaryRgShell1_spec hΦ (α • a) (ha.smul α) hbα).1
  let w₁ : ℝ → 𝕂 := fun τ ↦ (1 / α) • u₁α (τ / α)
  have hw₁_cd : ContDiffOn ℝ 1 w₁ (Ici 0) :=
    (hu₁α.1.comp (contDiff_id.div_const α).contDiffOn
      fun τ hτ ↦ div_nonneg hτ hα.le).const_smul (1 / α)
  have hbT_scale : twoBoundaryTimeScale α (twoBoundarySpaceScale 2 b w₁) =
      twoBoundarySpaceScale 2 (twoBoundaryTimeScale α b) u₁α := by
    ext τ
    · simp only [twoBoundaryTimeScale_apply, twoBoundarySpaceScale_apply, smul_smul]; congr 1; ring
    · simp only [twoBoundaryTimeScale_apply, twoBoundarySpaceScale_apply, w₁, smul_smul]
      rw [mul_div_cancel_left₀ τ hα.ne']; congr 1; field_simp [hα.ne']
  have ha_scale : α • twoBoundaryScaleUp 2 a = twoBoundaryScaleUp 2 (α • a) := by
    ext k; simp only [Pi.smul_apply, twoBoundaryScaleUp_apply, smul_smul]; congr 1; ring
  have hflow_w : ∀ ⦃τ : ℝ⦄, 0 ≤ τ →
      Φ.flow τ (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b w₁) =
        (1 / α) • Φ.flow (τ / α) (twoBoundaryScaleUp 2 (α • a))
          (twoBoundarySpaceScale 2 (twoBoundaryTimeScale α b) u₁α) := fun τ hτ ↦ by
    rw [hts hα hτ (ha.scaleUp 2) (contDiffOn_twoBoundarySpaceScale hb hw₁_cd), ha_scale, hbT_scale]
  have hw₁_sol : IsTwoBoundaryRgShell1Sol cpl Φ a b w₁ := by
    refine ⟨hw₁_cd, ?_, fun τ hτ ↦ ?_⟩
    · dsimp only [w₁]; rw [zero_div, show u₁α 0 = (α • a) 0 from hu₁α.2.1,
        Pi.smul_apply, smul_smul, one_div_mul_cancel hα.ne', one_smul]
    · have hlin : HasDerivWithinAt (fun r : ℝ ↦ r / α) (1 / α) (Ici 0) τ := by
        simpa [one_div] using ((hasDerivAt_id τ).div_const α).hasDerivWithinAt
      have hd_w := ((hu₁α.2.2 (τ / α) (div_nonneg hτ hα.le)).scomp τ hlin
        fun r hr ↦ div_nonneg hr hα.le).const_smul (1 / α)
      refine hd_w.congr_deriv ?_
      rw [hflow_w hτ]
      let uTα := Φ.flow (τ / α) (twoBoundaryScaleUp 2 (α • a))
        (twoBoundarySpaceScale 2 (twoBoundaryTimeScale α b) u₁α)
      have hb12 : (twoBoundaryTimeScale α b (τ / α)).1 = α • (b τ).1 ∧
          (twoBoundaryTimeScale α b (τ / α)).2 = α • (b τ).2 := by
        simp [twoBoundaryTimeScale, mul_div_cancel₀ _ hα.ne']
      have hu1_eq : u₁α (τ / α) = α • w₁ τ := by
        simp only [w₁, smul_smul]; field_simp [hα.ne']; exact (one_smul ℝ _).symm
      have hhalf : ∀ j, (1 / 2 : ℝ) • uTα j = α • ((1 / 2 : ℝ) • ((1 / α) • uTα) j) := fun j ↦ by
        simp only [Pi.smul_apply, smul_smul]
        rw [show α * (1 / 2 * (1 / α)) = 1 / 2 by field_simp [hα.ne']]
      change (1 / α) • (1 / α) • (2 : ℝ) • cpl (twoBoundaryTimeScale α b (τ / α)).1
        (twoBoundaryTimeScale α b (τ / α)).2 (u₁α (τ / α))
        ((1 / 2 : ℝ) • uTα 0) ((1 / 2 : ℝ) • uTα 1) = _
      rw [hb12.1, hb12.2, hu1_eq, hhalf 0, hhalf 1, hcpl_hom]
      simp only [smul_smul]; congr 1; field_simp [hα.ne']
  have hw_eq := (twoBoundaryRgShell1_spec hΦ a ha hb).2 w₁ hw₁_sol
  have htα : 0 ≤ t / α := div_nonneg ht hα.le
  ext k; rcases k with _ | m
  · rw [(twoBoundaryRgOp_flow_eq hΦ ht ha hb).1, Pi.smul_apply,
      (twoBoundaryRgOp_flow_eq hΦ htα (ha.smul α) hbα).1, ← hw_eq ht]
  · rw [(twoBoundaryRgOp_flow_eq hΦ ht ha hb).2 m, Pi.smul_apply,
      (twoBoundaryRgOp_flow_eq hΦ htα (ha.smul α) hbα).2 m]
    have hc_eq := Φ.causal ht (ha.scaleUp 2)
      (contDiffOn_twoBoundarySpaceScale hb hw₁_cd)
      (contDiffOn_twoBoundarySpaceScale hb (twoBoundaryRgShell1_spec hΦ a ha hb).1.1)
      fun s hs ↦ by simp [twoBoundarySpaceScale, hw_eq hs.1]
    rw [← hc_eq, hflow_w ht]; simp only [Pi.smul_apply, smul_smul]; congr 1; ring

/-- **Preservation of Fibonacci phase invariance by the Sabra RG operator**. -/
theorem sabraRgOp_phaseInvariant {Φ : TwoBoundaryFlowMap ℂ}
    (hΦ : IsTwoBoundaryRenormalizable sabraCoupling Φ) (hph : IsPhaseInvariantFlowMap Φ) :
    IsPhaseInvariantFlowMap (twoBoundaryRgOp sabraCoupling Φ hΦ) := by
  intro F hF t ht a ha b hb
  have hbF := contDiffOn_phaseTransformBoundary (F := F) hb
  let u₁ := twoBoundaryRgShell1 hΦ a ha hb
  have hu₁ := (twoBoundaryRgShell1_spec hΦ a ha hb).1
  let w₁ : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * F 1) * u₁ τ
  have hw₁_cd : ContDiffOn ℝ 1 w₁ (Ici 0) := contDiffOn_const.mul hu₁.1
  let F' : ℤ → ℝ := fun m ↦ F (m + 1)
  have ha_F : twoBoundaryScaleUp 2 (phaseTransformInit F a) =
      phaseTransformInit F' (twoBoundaryScaleUp 2 a) := by
    ext k
    simp only [twoBoundaryScaleUp_apply, phaseTransformInit_apply, F', Complex.real_smul]
    rw [show (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 1 + 1 by omega]; ring
  have hb_F : twoBoundarySpaceScale 2 (phaseTransformBoundary F b) w₁ =
      phaseTransformBoundary F' (twoBoundarySpaceScale 2 b u₁) := by
    ext τ <;>
      (simp [twoBoundarySpaceScale, phaseTransformBoundary, F', w₁, Complex.real_smul]; ring)
  have hflow_F : ∀ ⦃τ : ℝ⦄, 0 ≤ τ →
      Φ.flow τ (twoBoundaryScaleUp 2 (phaseTransformInit F a))
          (twoBoundarySpaceScale 2 (phaseTransformBoundary F b) w₁) =
        phaseTransformInit F'
          (Φ.flow τ (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁)) := fun τ hτ ↦ by
    rw [ha_F, hb_F]
    exact hph hF.shift hτ (ha.scaleUp 2) (contDiffOn_twoBoundarySpaceScale hb hu₁.1)
  have hw₁_sol : IsTwoBoundaryRgShell1Sol sabraCoupling Φ (phaseTransformInit F a)
      (phaseTransformBoundary F b) w₁ := by
    refine ⟨hw₁_cd, ?_, fun τ hτ ↦ ?_⟩
    · dsimp only [w₁]; rw [show u₁ 0 = a 0 from hu₁.2.1]; simp [phaseTransformInit]
    · refine ((hu₁.2.2 τ hτ).const_mul (Complex.exp (Complex.I * F 1))).congr_deriv ?_
      rw [hflow_F hτ]
      let uT := Φ.flow τ (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁)
      have h01 (j : ℕ) : (1 / 2 : ℝ) • phaseTransformInit F' uT j =
          Complex.exp (Complex.I * F ↑(j + 2)) * ((1 / 2 : ℝ) • uT j) := by
        simp only [phaseTransformInit_apply, F', Complex.real_smul,
          show (j : ℤ) + 1 + 1 = ↑(j + 2) by omega]
        norm_num; ring
      change Complex.exp (Complex.I * F 1) * _ = _
      simp only [phaseTransformBoundary_apply]
      rw [h01 0, h01 1]
      change _ = (2 : ℝ) • sabraCoupling _ _ (Complex.exp (Complex.I * F 1) * u₁ τ) _ _
      rw [sabraCoupling_phase (by simpa using hF 1 le_rfl) (by simpa using hF 2 (by omega))
        (by simpa using hF 3 (by omega))]
      simp only [Complex.real_smul]; ring
  have hw_eq := (twoBoundaryRgShell1_spec hΦ (phaseTransformInit F a)
    ha.phaseTransformInit hbF).2 w₁ hw₁_sol
  ext k; rcases k with _ | m
  · rw [(twoBoundaryRgOp_flow_eq hΦ ht ha.phaseTransformInit hbF).1,
      phaseTransformInit_apply, (twoBoundaryRgOp_flow_eq hΦ ht ha hb).1, ← hw_eq ht]
    simp [w₁, u₁]
  · rw [(twoBoundaryRgOp_flow_eq hΦ ht ha.phaseTransformInit hbF).2 m,
      phaseTransformInit_apply, (twoBoundaryRgOp_flow_eq hΦ ht ha hb).2 m]
    have hc_eq := Φ.causal ht ((ha.phaseTransformInit (F := F)).scaleUp 2)
      (contDiffOn_twoBoundarySpaceScale hbF hw₁_cd)
      (contDiffOn_twoBoundarySpaceScale hbF
        (twoBoundaryRgShell1_spec hΦ (phaseTransformInit F a) ha.phaseTransformInit hbF).1.1)
      fun s hs ↦ by simp [twoBoundarySpaceScale, hw_eq hs.1]
    rw [← hc_eq, hflow_F ht, phaseTransformInit_apply]
    simp only [F', show (m : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) + 1 by omega, Complex.real_smul, u₁]
    ring

/-- Forward RG orbit $\Phi = \Phi^{(0)}, \Phi^{(1)}, \ldots$ generated by `twoBoundaryRgOp`. -/
@[expose] def IsTwoBoundaryRgOrbit {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (Φ : TwoBoundaryFlowMap 𝕂)
    (seq : ℕ → TwoBoundaryFlowMap 𝕂) : Prop :=
  seq 0 = Φ ∧ ∀ n : ℕ, ∃ hn : IsTwoBoundaryRenormalizable cpl (seq n),
    seq (n + 1) = twoBoundaryRgOp cpl (seq n) hn

private lemma twoBoundaryRgOp_congr {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Ψ₁ Ψ₂ : TwoBoundaryFlowMap 𝕂} (hΨ : Ψ₁ = Ψ₂)
    (hr₁ : IsTwoBoundaryRenormalizable cpl Ψ₁) (hr₂ : IsTwoBoundaryRenormalizable cpl Ψ₂) :
    twoBoundaryRgOp cpl Ψ₁ hr₁ = twoBoundaryRgOp cpl Ψ₂ hr₂ := by subst hΨ; rfl

theorem IsTwoBoundaryRgOrbit.unique {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    {seq₁ seq₂ : ℕ → TwoBoundaryFlowMap 𝕂}
    (h₁ : IsTwoBoundaryRgOrbit cpl Φ seq₁) (h₂ : IsTwoBoundaryRgOrbit cpl Φ seq₂) (n : ℕ) :
    seq₁ n = seq₂ n := by
  induction n with
  | zero => rw [h₁.1, h₂.1]
  | succ n ih =>
    obtain ⟨hn₁, heq₁⟩ := h₁.2 n; obtain ⟨hn₂, heq₂⟩ := h₂.2 n
    rw [heq₁, heq₂]; exact twoBoundaryRgOp_congr ih hn₁ hn₂

/-- Canonical regularization predicate for a `TwoBoundaryFlowMap`. -/
@[expose] def IsTwoBoundaryCanonicalRegularization {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (Φ : TwoBoundaryFlowMap 𝕂) : Prop :=
  ∃ seq : ℕ → TwoBoundaryFlowMap 𝕂, IsTwoBoundaryRgOrbit cpl Φ seq ∧
    ∀ n : ℕ, IsTwoBoundaryTimeScaleInvariant (seq n) ∧ IsTwoBoundaryRenormalizable cpl (seq n)

/-- The $n$-th RG iterate $\mathcal{R}^n[\Phi]$ of a canonical regularization $\Phi$. -/
@[expose] noncomputable def twoBoundaryRgIter {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    (hΦ : IsTwoBoundaryCanonicalRegularization cpl Φ) (n : ℕ) : TwoBoundaryFlowMap 𝕂 :=
  hΦ.choose n

@[simp, grind =] theorem twoBoundaryRgIter_zero {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} {Φ : TwoBoundaryFlowMap 𝕂}
    (hΦ : IsTwoBoundaryCanonicalRegularization cpl Φ) : twoBoundaryRgIter hΦ 0 = Φ :=
  hΦ.choose_spec.1.1

theorem twoBoundaryRgIter_isNLevelRegularization {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂}
    (hcpl_hom : ∀ (α : ℝ) (x₁ x₂ x₃ x₄ x₅ : 𝕂),
      cpl (α • x₁) (α • x₂) (α • x₃) (α • x₄) (α • x₅) = (α ^ 2) • cpl x₁ x₂ x₃ x₄ x₅)
    {Φ : TwoBoundaryFlowMap 𝕂} (hΦ : IsTwoBoundaryCanonicalRegularization cpl Φ) (N : ℕ) :
    IsTwoBoundaryNLevelRegularization cpl N (twoBoundaryRgIter hΦ N) := by
  induction N with
  | zero => exact isTwoBoundaryNLevelRegularization_zero cpl _
  | succ N ih =>
    obtain ⟨hN_ren, heq⟩ := hΦ.choose_spec.1.2 N
    change IsTwoBoundaryNLevelRegularization cpl (N + 1) (hΦ.choose (N + 1))
    rw [heq]; exact twoBoundaryRgOp_isNLevelRegularization hcpl_hom hN_ren ih

/-- **RG invariant family theorem for the Gledzer model**: any family of renormalizable flow maps
mapped onto itself by $\mathcal{R}$ via a surjective phase map solves the ideal Gledzer IBVP at
all shells $n \ge 1$ for finite-energy initial states and $C^1$ boundary pairs. -/
theorem twoBoundaryAttractorFamily_isIdealGledzerSolution {Θ : Type*}
    (Φ_curve : Θ → TwoBoundaryFlowMap ℝ) (rMap : Θ → Θ) (hsurj : Surjective rMap)
    (hRen : ∀ θ : Θ, IsTwoBoundaryRenormalizable gledzerCoupling (Φ_curve θ))
    (hInv : ∀ θ : Θ, Φ_curve (rMap θ) = twoBoundaryRgOp gledzerCoupling (Φ_curve θ) (hRen θ))
    (θ : Θ) {a : ℕ → ℝ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℝ × ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsIdealGledzerSolution a b (fun t ↦ (Φ_curve θ).flow t a b) := by
  have hall : ∀ (m : ℕ) (ϑ : Θ),
      IsTwoBoundaryNLevelRegularization gledzerCoupling m (Φ_curve ϑ) := by
    intro m; induction m with
    | zero => intro ϑ; exact isTwoBoundaryNLevelRegularization_zero gledzerCoupling _
    | succ m ih =>
      intro ϑ; obtain ⟨ϑ₀, rfl⟩ := hsurj ϑ; rw [hInv ϑ₀]
      exact twoBoundaryRgOp_isNLevelRegularization gledzerCoupling_smul (hRen ϑ₀) (ih ϑ₀)
  refine ⟨fun k ↦ (hall (k + 1) θ ha hb (Nat.lt_succ_self k)).1, (Φ_curve θ).init a b,
    fun k t ht ↦ ?_⟩
  simpa [smul_eq_mul] using (hall (k + 1) θ ha hb (Nat.lt_succ_self k)).2 t ht

/-- **Closed invariant curve theorem on $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$**: every flow map on a
surjective RG-invariant circle curve `Φ_curve : AddCircle (2 * Real.pi) → TwoBoundaryFlowMap ℝ`
generates exact global solutions of the ideal Gledzer IBVP on the $\ell^2 \times C^1$ domain. -/
theorem gledzerClosedCurve_isIdealGledzerSolution
    (Φ_curve : AddCircle (2 * Real.pi) → TwoBoundaryFlowMap ℝ)
    (rMap : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) (hsurj : Surjective rMap)
    (hRen : ∀ θ, IsTwoBoundaryRenormalizable gledzerCoupling (Φ_curve θ))
    (hInv : ∀ θ, Φ_curve (rMap θ) = twoBoundaryRgOp gledzerCoupling (Φ_curve θ) (hRen θ))
    (θ : AddCircle (2 * Real.pi)) {a : ℕ → ℝ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℝ × ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsIdealGledzerSolution a b (fun t ↦ (Φ_curve θ).flow t a b) :=
  twoBoundaryAttractorFamily_isIdealGledzerSolution Φ_curve rMap hsurj hRen hInv θ ha hb

end Papers.arxiv_2408_04659
