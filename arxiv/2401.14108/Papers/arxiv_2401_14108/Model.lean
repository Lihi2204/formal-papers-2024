/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2401_14108.Calculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Magneto-Inductive Lattice Model, Linear Inversion, and Theorem 1

This module formalizes Sections 1–2 of `arXiv:2401.14108v1`: the forced nonlinear
magneto-inductive lattice system `\eqref{eq1}`, the travelling-wave advance-delay differential
equation `\eqref{eq2}` on weighted periodic Wiener spaces $X, Y, Z$, the linear operator
$\mathcal{K}$ (`\eqref{lin}`) and nonlinear operator $\mathcal{F}$ with Lipschitz bounds
(Lemma 2), the spectral resolvent lower bound $\Theta$ (`\eqref{eq7}`), bounded inversion
$\mathcal{K}^{-1} : X \to Z$ (`\eqref{eq8}`), and Banach fixed-point existence, uniqueness,
Picard iteration, and Lipschitz dependence (Theorem 1).

## Main declarations

* `IsLatticeSolution`, `IsTravellingWaveODE`,
  `IsTravellingWaveSolution`: pointwise $C^2$ solutions of `\eqref{eq1}` and
  `\eqref{eq2}`, proved equivalent via `isTravellingWaveODE_iff_isLatticeSolution`.
* `linOp`, `linSymbol`, `nonlinOp`,
  `quadLinear`: linear and nonlinear Wiener-space operators `\eqref{lin}`.
* `lemma_two`: quadratic growth and Lipschitz bounds `\eqref{eq3}`–`\eqref{eq5}`
  (Lemma 2).
* `linSymbolWeight`, `theta`, `linOpInv`:
  spectral lower bound `\eqref{eq7}` and continuous inverse `\eqref{eq8}`.
* `smallSolution`, `theorem_one`,
  `theorem_one_lipschitz`: existence, uniqueness, Picard convergence, and
  Lipschitz dependence `\eqref{eq9}`–`\eqref{eq10}` (Theorem 1).

## Source correspondence

* `P3.tex`:
  * `\eqref{eq1}` and `\eqref{eq2}`: `IsLatticeSolution`,
    `IsTravellingWaveODE`, `IsTravellingWaveSolution`,
    `isTravellingWaveODE_iff_isLatticeSolution`.
  * Operators $\mathcal{K}, \mathcal{F}$ and `\eqref{lin}`: `linOp`,
    `linSymbol`, `nonlinOp`,
    `opNorm_linOp_le`,
    `isTravellingWaveSolution_iff_linOp_eq_nonlinOp`.
  * Lemma 2 (`\label{Lem2}`, `\eqref{eq3}`–`\eqref{eq5}`): `lemma_two`.
  * Resolvent `\eqref{eq7}`–`\eqref{eq8}`: `theta`, `linOpInv`,
    `opNorm_linOpInv_le`.
  * Theorem 1 (`\label{Th1}`, `\eqref{eq9}`–`\eqref{eq10}`): `smallSolution`,
    `theorem_one`, `theorem_one_lipschitz`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2401_14108

open PeriodicWiener

/-! ### Travelling-wave and lattice differential equations -/

section Equations

/-- Pointwise $C^2$ solution $u : \mathbb{Z} \to \mathbb{R} \to \mathbb{R}$ of the forced
nonlinear magneto-inductive lattice differential-difference system. -/
def IsLatticeSolution (γ la ω p : ℝ) (h : ℝ → ℝ) (u : ℤ → ℝ → ℝ) : Prop :=
  (∀ n : ℤ, ContDiff ℝ 2 (u n)) ∧
    ∀ (n : ℤ) (t : ℝ),
      deriv (deriv (fun s ↦ u n s - la * u (n - 1) s - la * u (n + 1) s)) t +
        γ * deriv (u n) t + u n t +
        deriv (deriv (fun s ↦ (u n s) ^ 2 - la * (u (n - 1) s) ^ 2 - la * (u (n + 1) s) ^ 2))
          t +
        γ * deriv (fun s ↦ (u n s) ^ 2) t - h (ω * t + p * n) = 0

/-- Definitional equation for `IsLatticeSolution`. -/
theorem isLatticeSolution_def (γ la ω p : ℝ) (h : ℝ → ℝ) (u : ℤ → ℝ → ℝ) :
    IsLatticeSolution γ la ω p h u =
      ((∀ n : ℤ, ContDiff ℝ 2 (u n)) ∧
        ∀ (n : ℤ) (t : ℝ),
          deriv (deriv (fun s ↦ u n s - la * u (n - 1) s - la * u (n + 1) s)) t +
            γ * deriv (u n) t + u n t +
            deriv (deriv (fun s ↦
              (u n s) ^ 2 - la * (u (n - 1) s) ^ 2 - la * (u (n + 1) s) ^ 2)) t +
            γ * deriv (fun s ↦ (u n s) ^ 2) t - h (ω * t + p * n) = 0) := (rfl)

/-- Pointwise $C^2$ solution $U : \mathbb{R} \to \mathbb{R}$ of the advance-delay travelling-wave
differential equation. -/
def IsTravellingWaveODE (γ la ω p : ℝ) (h U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧
    ∀ z : ℝ,
      ω ^ 2 * deriv (deriv (fun s ↦ U s - la * U (s - p) - la * U (s + p))) z +
        γ * ω * deriv U z + U z +
        ω ^ 2 *
          deriv (deriv (fun s ↦ (U s) ^ 2 - la * (U (s - p)) ^ 2 - la * (U (s + p)) ^ 2)) z +
        γ * ω * deriv (fun s ↦ (U s) ^ 2) z - h z = 0

/-- Definitional equation for `IsTravellingWaveODE`. -/
theorem isTravellingWaveODE_def (γ la ω p : ℝ) (h U : ℝ → ℝ) :
    IsTravellingWaveODE γ la ω p h U =
      (ContDiff ℝ 2 U ∧
        ∀ z : ℝ,
          ω ^ 2 * deriv (deriv (fun s ↦ U s - la * U (s - p) - la * U (s + p))) z +
            γ * ω * deriv U z + U z +
            ω ^ 2 *
              deriv (deriv (fun s ↦
                (U s) ^ 2 - la * (U (s - p)) ^ 2 - la * (U (s + p)) ^ 2)) z +
            γ * ω * deriv (fun s ↦ (U s) ^ 2) z - h z = 0) := (rfl)

/-- Travelling-wave solution `U : PeriodicWiener 2` of the advance-delay equation driven by
`h : PeriodicWiener 0`. -/
def IsTravellingWaveSolution (γ la ω p : ℝ) (h : PeriodicWiener 0)
    (U : PeriodicWiener 2) : Prop :=
  IsTravellingWaveODE γ la ω p h U

/-- Pointwise characterization of `IsTravellingWaveSolution` without redundant regularity. -/
theorem isTravellingWaveSolution_iff (γ la ω p : ℝ) (h : PeriodicWiener 0)
    (U : PeriodicWiener 2) :
    IsTravellingWaveSolution γ la ω p h U ↔
      ∀ z : ℝ,
        ω ^ 2 * deriv (deriv (fun s ↦ U s - la * U (s - p) - la * U (s + p))) z +
          γ * ω * deriv U z + U z +
          ω ^ 2 *
            deriv (deriv (fun s ↦ (U s) ^ 2 - la * (U (s - p)) ^ 2 - la * (U (s + p)) ^ 2)) z +
          γ * ω * deriv (fun s ↦ (U s) ^ 2) z - h z = 0 :=
  ⟨fun hsol ↦ hsol.2, fun heq ↦ ⟨U.contDiff_two, heq⟩⟩

private theorem deriv_affine_comp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (a b t : ℝ) :
    deriv (fun s ↦ g (a * s + b)) t = a * deriv g (a * t + b) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  exact ((hg (a * t + b)).hasDerivAt.comp t hlin).deriv.trans (mul_comm _ _)

private theorem deriv_deriv_affine_comp {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b t : ℝ) :
    deriv (deriv (fun s ↦ g (a * s + b))) t = a ^ 2 * deriv (deriv g) (a * t + b) := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg' : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp (hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 2))).2.2.differentiable
      one_ne_zero
  rw [show deriv (fun s ↦ g (a * s + b)) = fun s ↦ a * deriv g (a * s + b) from
    funext fun s ↦ deriv_affine_comp hg1 a b s]
  have hcomp : DifferentiableAt ℝ (fun s ↦ deriv g (a * s + b)) t :=
    (hg' (a * t + b)).comp t ((differentiableAt_id.const_mul a).add_const b)
  rw [deriv_const_mul a hcomp, deriv_affine_comp hg' a b t, pow_two, mul_assoc]

private theorem contDiff_combo {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (la p : ℝ) :
    ContDiff ℝ 2 (fun s ↦ U s - la * U (s - p) - la * U (s + p)) :=
  (hU.sub (contDiff_const.mul (hU.comp (contDiff_id.sub contDiff_const)))).sub
    (contDiff_const.mul (hU.comp (contDiff_id.add contDiff_const)))

private theorem contDiff_combo_sq {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (la p : ℝ) :
    ContDiff ℝ 2 (fun s ↦ (U s) ^ 2 - la * (U (s - p)) ^ 2 - la * (U (s + p)) ^ 2) :=
  contDiff_combo (hU.pow 2) la p

/-- A $C^2$ travelling-wave ansatz $u_n(t) = U(\omega t + p n)$ solves the lattice system
if and only if $U$ solves the advance-delay travelling-wave ODE (for $\omega \ne 0$). -/
theorem isTravellingWaveODE_iff_isLatticeSolution (γ la ω p : ℝ) (hω : ω ≠ 0) (h U : ℝ → ℝ) :
    IsTravellingWaveODE γ la ω p h U ↔
      IsLatticeSolution γ la ω p h (fun n t ↦ U (ω * t + p * n)) := by
  constructor
  · rintro ⟨hU, heq⟩
    have hlin := contDiff_combo hU la p
    have hsq := contDiff_combo_sq hU la p
    have hU2 := hU.pow 2
    refine ⟨fun n ↦ hU.comp ((contDiff_const.mul contDiff_id).add contDiff_const), fun n t ↦ ?_⟩
    have hf1 :
        (fun s ↦ U (ω * s + p * n) - la * U (ω * s + p * (n - 1 : ℤ)) -
          la * U (ω * s + p * (n + 1 : ℤ))) =
        fun s ↦ (fun z ↦ U z - la * U (z - p) - la * U (z + p)) (ω * s + p * n) := by
      funext s
      simp only [Int.cast_sub, Int.cast_add, Int.cast_one]
      rw [show ω * s + p * ((n : ℝ) - 1) = ω * s + p * n - p by ring,
        show ω * s + p * ((n : ℝ) + 1) = ω * s + p * n + p by ring]
    have hf2 :
        (fun s ↦ (U (ω * s + p * n)) ^ 2 - la * (U (ω * s + p * (n - 1 : ℤ))) ^ 2 -
          la * (U (ω * s + p * (n + 1 : ℤ))) ^ 2) =
        fun s ↦ (fun z ↦ (U z) ^ 2 - la * (U (z - p)) ^ 2 - la * (U (z + p)) ^ 2)
          (ω * s + p * n) := by
      funext s
      simp only [Int.cast_sub, Int.cast_add, Int.cast_one]
      rw [show ω * s + p * ((n : ℝ) - 1) = ω * s + p * n - p by ring,
        show ω * s + p * ((n : ℝ) + 1) = ω * s + p * n + p by ring]
    rw [hf1, deriv_deriv_affine_comp hlin ω (p * n) t,
      deriv_affine_comp (hU.differentiable (by norm_num)) ω (p * n) t,
      hf2, deriv_deriv_affine_comp hsq ω (p * n) t,
      deriv_affine_comp (hU2.differentiable (by norm_num)) ω (p * n) t]
    linarith [heq (ω * t + p * n)]
  · rintro ⟨hu, heq⟩
    have hu0 : ContDiff ℝ 2 (fun t ↦ U (ω * t)) := by simpa using hu 0
    have hU : ContDiff ℝ 2 U := by
      rw [show U = fun z ↦ U (ω * (ω⁻¹ * z)) from funext fun z ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ hω, one_mul]]
      exact hu0.comp (contDiff_const.mul contDiff_id)
    have hlin := contDiff_combo hU la p
    have hsq := contDiff_combo_sq hU la p
    have hU2 := hU.pow 2
    refine ⟨hU, fun z ↦ ?_⟩
    have hz := heq 0 (ω⁻¹ * z)
    dsimp only at hz
    have hf1 :
        (fun s ↦ U (ω * s + p * ((0 : ℤ) : ℝ)) - la * U (ω * s + p * ((0 - 1 : ℤ) : ℝ)) -
          la * U (ω * s + p * ((0 + 1 : ℤ) : ℝ))) =
        fun s ↦ (fun w ↦ U w - la * U (w - p) - la * U (w + p)) (ω * s + 0) := by
      funext s
      simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_one, mul_zero, add_zero]
      rw [show ω * s + p * (0 - 1) = ω * s - p by ring,
        show ω * s + p * (0 + 1) = ω * s + p by ring]
    have hf2 :
        (fun s ↦ (U (ω * s + p * ((0 : ℤ) : ℝ))) ^ 2 -
          la * (U (ω * s + p * ((0 - 1 : ℤ) : ℝ))) ^ 2 -
          la * (U (ω * s + p * ((0 + 1 : ℤ) : ℝ))) ^ 2) =
        fun s ↦ (fun w ↦ (U w) ^ 2 - la * (U (w - p)) ^ 2 - la * (U (w + p)) ^ 2) (ω * s + 0) := by
      funext s
      simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_one, mul_zero, add_zero]
      rw [show ω * s + p * (0 - 1) = ω * s - p by ring,
        show ω * s + p * (0 + 1) = ω * s + p by ring]
    have hfn0 : (fun s ↦ U (ω * s + p * ((0 : ℤ) : ℝ))) = fun s ↦ U (ω * s + 0) :=
      funext fun s ↦ by simp
    have hfn0sq : (fun s ↦ (U (ω * s + p * ((0 : ℤ) : ℝ))) ^ 2) = fun s ↦ (U (ω * s + 0)) ^ 2 :=
      funext fun s ↦ by simp
    rw [hf1, hf2, hfn0, hfn0sq] at hz
    rw [deriv_deriv_affine_comp hlin ω 0 (ω⁻¹ * z),
      deriv_affine_comp (hU.differentiable (by norm_num)) ω 0 (ω⁻¹ * z),
      deriv_deriv_affine_comp hsq ω 0 (ω⁻¹ * z),
      deriv_affine_comp (hU2.differentiable (by norm_num)) ω 0 (ω⁻¹ * z)] at hz
    have hmul : ω * (ω⁻¹ * z) + 0 = z := by
      rw [add_zero, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]
    have hw0 : ω * (ω⁻¹ * z) + p * ((0 : ℤ) : ℝ) = z := by
      simp [← mul_assoc, mul_inv_cancel₀ hω]
    rw [hmul, hw0] at hz
    linarith [hz]

end Equations

/-! ### Linear and nonlinear Wiener-space operators -/

section Operators

/-- Advance-delay difference operator $V \mapsto V(\cdot) - \lambda V(\cdot - p) -
\lambda V(\cdot + p)$ on `PeriodicWiener 0`. -/
def shiftDiffZeroCLM (la p : ℝ) : PeriodicWiener 0 →L[ℝ] PeriodicWiener 0 :=
  ContinuousLinearMap.id ℝ _ - la • shiftCLM 0 (-p) - la • shiftCLM 0 p

/-- Definitional equation for `shiftDiffZeroCLM`. -/
theorem shiftDiffZeroCLM_def (la p : ℝ) :
    shiftDiffZeroCLM la p =
      ContinuousLinearMap.id ℝ _ - la • shiftCLM 0 (-p) - la • shiftCLM 0 p := (rfl)

@[simp, grind =] theorem shiftDiffZeroCLM_apply (la p : ℝ) (V : PeriodicWiener 0) (z : ℝ) :
    shiftDiffZeroCLM la p V z = V z - la * V (z - p) - la * V (z + p) := by
  rw [shiftDiffZeroCLM_def]
  simp [sub_eq_add_neg]

@[simp] theorem coeff_shiftDiffZeroCLM (la p : ℝ) (V : PeriodicWiener 0) (k : ℤ) :
    coeff (shiftDiffZeroCLM la p V) k =
      (1 - 2 * (la : ℂ) * Complex.cos ((k : ℝ) * p)) * coeff V k := by
  rw [shiftDiffZeroCLM_def]
  simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, coeff_sub, coeff_smul,
    coeff_shiftCLM]
  have hcos : Complex.exp ((k : ℂ) * Complex.I * ((-p : ℝ) : ℂ)) +
      Complex.exp ((k : ℂ) * Complex.I * (p : ℂ)) =
      2 * Complex.cos (((k : ℝ) * p : ℝ) : ℂ) := by
    rw [Complex.cos]
    have ha : (k : ℂ) * Complex.I * ((-p : ℝ) : ℂ) = -(((k : ℝ) * p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : (k : ℂ) * Complex.I * (p : ℂ) = (((k : ℝ) * p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, neg_mul]
    ring
  calc
    coeff V k - (la : ℂ) * (Complex.exp ((k : ℂ) * Complex.I * ((-p : ℝ) : ℂ)) * coeff V k) -
        (la : ℂ) * (Complex.exp ((k : ℂ) * Complex.I * (p : ℂ)) * coeff V k)
        = (1 - (la : ℂ) * (Complex.exp ((k : ℂ) * Complex.I * ((-p : ℝ) : ℂ)) +
            Complex.exp ((k : ℂ) * Complex.I * (p : ℂ)))) * coeff V k := by ring
    _ = (1 - 2 * (la : ℂ) * Complex.cos ((k : ℝ) * p)) * coeff V k := by
        rw [hcos, Complex.ofReal_mul, Complex.ofReal_intCast]
        ring

theorem norm_shiftDiffZeroCLM_le (la p : ℝ) (V : PeriodicWiener 0) :
    ‖shiftDiffZeroCLM la p V‖ ≤ (1 + 2 * |la|) * ‖V‖ := by
  rw [shiftDiffZeroCLM_def]
  simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply]
  calc
    ‖V - la • shiftCLM 0 (-p) V - la • shiftCLM 0 p V‖
        ≤ ‖V - la • shiftCLM 0 (-p) V‖ + ‖la • shiftCLM 0 p V‖ := norm_sub_le _ _
    _ ≤ (‖V‖ + ‖la • shiftCLM 0 (-p) V‖) + ‖la • shiftCLM 0 p V‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ = ‖V‖ + |la| * ‖V‖ + |la| * ‖V‖ := by
        rw [norm_smul, norm_smul, norm_shiftCLM, norm_shiftCLM, Real.norm_eq_abs]
    _ = (1 + 2 * |la|) * ‖V‖ := by ring

/-- Linear differential-difference operator $\mathcal{K} : Z \to X$ with
$\mathcal{K} U(z) = \omega^2(U''(z) - \lambda U''(z-p) - \lambda U''(z+p)) +
\gamma\omega U'(z) + U(z)$. -/
def linOp (γ la ω p : ℝ) : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 :=
  ω ^ 2 • (shiftDiffZeroCLM la p).comp deriv2CLM +
    (γ * ω) • deriv1CLM.comp (inclCLM (Nat.le_succ 1)) +
    inclCLM (Nat.zero_le 2)

/-- Definitional equation for `linOp`. -/
theorem linOp_def (γ la ω p : ℝ) :
    linOp γ la ω p =
      ω ^ 2 • (shiftDiffZeroCLM la p).comp deriv2CLM +
        (γ * ω) • deriv1CLM.comp (inclCLM (Nat.le_succ 1)) +
        inclCLM (Nat.zero_le 2) := (rfl)

/-- Fourier multiplier symbol of `linOp γ la ω p`:
$1 - \omega^2 k^2 + 2\lambda\omega^2 k^2\cos(kp) + i\gamma\omega k$. -/
def linSymbol (γ la ω p : ℝ) (k : ℤ) : ℂ :=
  1 - (ω : ℂ) ^ 2 * (k : ℂ) ^ 2 +
    2 * (la : ℂ) * (ω : ℂ) ^ 2 * (k : ℂ) ^ 2 * Complex.cos ((k : ℝ) * p) +
    Complex.I * (γ : ℂ) * (ω : ℂ) * (k : ℂ)

/-- Definitional equation for `linSymbol`. -/
theorem linSymbol_def (γ la ω p : ℝ) (k : ℤ) :
    linSymbol γ la ω p k =
      1 - (ω : ℂ) ^ 2 * (k : ℂ) ^ 2 +
        2 * (la : ℂ) * (ω : ℂ) ^ 2 * (k : ℂ) ^ 2 * Complex.cos ((k : ℝ) * p) +
        Complex.I * (γ : ℂ) * (ω : ℂ) * (k : ℂ) := (rfl)

@[simp] theorem linSymbol_zero_mode (γ la ω p : ℝ) : linSymbol γ la ω p 0 = 1 := by
  simp [linSymbol_def]

@[simp] theorem linSymbol_neg_mode (γ la ω p : ℝ) (k : ℤ) :
    linSymbol γ la ω p (-k) = star (linSymbol γ la ω p k) := by
  rw [linSymbol_def, linSymbol_def]
  have hcos : Complex.cos ((((-k : ℤ) : ℝ) : ℂ) * (p : ℂ)) =
      ((Real.cos ((k : ℝ) * p) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Int.cast_neg, neg_mul, Real.cos_neg]
  have hcos' : Complex.cos (((k : ℝ) : ℂ) * (p : ℂ)) = ((Real.cos ((k : ℝ) * p) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [hcos, hcos']
  simp only [star_add, star_sub, star_one, star_mul', star_pow, RCLike.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

/-- Spectral multiplier formula for `linOp` on Fourier coefficients. -/
@[simp] theorem coeff_linOp (γ la ω p : ℝ) (U : PeriodicWiener 2) (k : ℤ) :
    coeff (linOp γ la ω p U) k = linSymbol γ la ω p k * coeff U k := by
  rw [linOp_def, linSymbol_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, coeff_add, coeff_smul,
    coeff_shiftDiffZeroCLM, coeff_deriv2CLM, coeff_deriv1CLM, coeff_inclCLM]
  push_cast
  ring

/-- Operator norm bound on `linOp`:
$\|\mathcal{K}\|_{L(Z,X)} \le 1 + \omega^2(1 + 2\lambda) + \gamma\omega$. -/
theorem opNorm_linOp_le (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 ≤ ω) :
    ‖linOp γ la ω p‖ ≤ 1 + ω ^ 2 * (1 + 2 * la) + γ * ω := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U ↦ ?_
  rw [linOp_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  have h1 : ‖ω ^ 2 • shiftDiffZeroCLM la p (deriv2CLM U)‖ ≤
      ω ^ 2 * (1 + 2 * la) * ‖U‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ω)]
    have hsd := norm_shiftDiffZeroCLM_le la p (deriv2CLM U)
    rw [abs_of_nonneg hla] at hsd
    calc
      ω ^ 2 * ‖shiftDiffZeroCLM la p (deriv2CLM U)‖
          ≤ ω ^ 2 * ((1 + 2 * la) * ‖deriv2CLM U‖) :=
            mul_le_mul_of_nonneg_left hsd (sq_nonneg ω)
      _ ≤ ω ^ 2 * ((1 + 2 * la) * ‖U‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_deriv2CLM_le U) (by positivity)) (sq_nonneg ω)
      _ = ω ^ 2 * (1 + 2 * la) * ‖U‖ := by ring
  have h2 : ‖(γ * ω) • deriv1CLM (inclCLM (Nat.le_succ 1) U)‖ ≤ γ * ω * ‖U‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hγ hω)]
    exact mul_le_mul_of_nonneg_left
      ((norm_deriv1CLM_le _).trans (norm_inclCLM_le (Nat.le_succ 1) U)) (mul_nonneg hγ hω)
  have h3 : ‖inclCLM (Nat.zero_le 2) U‖ ≤ ‖U‖ := norm_inclCLM_le (Nat.zero_le 2) U
  calc
    ‖ω ^ 2 • shiftDiffZeroCLM la p (deriv2CLM U) +
        (γ * ω) • deriv1CLM (inclCLM (Nat.le_succ 1) U) +
        inclCLM (Nat.zero_le 2) U‖
        ≤ ‖ω ^ 2 • shiftDiffZeroCLM la p (deriv2CLM U)‖ +
            ‖(γ * ω) • deriv1CLM (inclCLM (Nat.le_succ 1) U)‖ +
          ‖inclCLM (Nat.zero_le 2) U‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ω ^ 2 * (1 + 2 * la) * ‖U‖ + γ * ω * ‖U‖) + ‖U‖ :=
        add_le_add (add_le_add h1 h2) h3
    _ = (1 + ω ^ 2 * (1 + 2 * la) + γ * ω) * ‖U‖ := by ring

/-- Linear map $W \mapsto -\omega^2(W'' - \lambda W''(\cdot - p) - \lambda W''(\cdot + p)) -
\gamma\omega W'$ forming the quadratic part of `\mathcal{F}` on $W = U^2$. -/
def quadLinear (γ la ω p : ℝ) : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 :=
  -(ω ^ 2 • (shiftDiffZeroCLM la p).comp deriv2CLM +
    (γ * ω) • deriv1CLM.comp (inclCLM (Nat.le_succ 1)))

/-- Definitional equation for `quadLinear`. -/
theorem quadLinear_def (γ la ω p : ℝ) :
    quadLinear γ la ω p =
      -(ω ^ 2 • (shiftDiffZeroCLM la p).comp deriv2CLM +
        (γ * ω) • deriv1CLM.comp (inclCLM (Nat.le_succ 1))) := (rfl)

/-- Nonlinear operator $\mathcal{F}(U, h) = -\omega^2((U^2)'' - \lambda(U^2(\cdot - p))'' -
\lambda(U^2(\cdot + p))'') - \gamma\omega(U^2)' + h$ mapping $Z \times X \to X$. -/
def nonlinOp (γ la ω p : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) : PeriodicWiener 0 :=
  quadLinear γ la ω p (mulWeighted U U) + h

/-- Definitional equation for `nonlinOp`. -/
theorem nonlinOp_def (γ la ω p : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) :
    nonlinOp γ la ω p h U = quadLinear γ la ω p (mulWeighted U U) + h := (rfl)

private theorem deriv_deriv_shift_combo (U : PeriodicWiener 2) (la p z : ℝ) :
    deriv (deriv (fun s ↦ U s - la * U (s - p) - la * U (s + p))) z =
      shiftDiffZeroCLM la p (deriv2CLM U) z := by
  let V : PeriodicWiener 2 := U - la • shiftCLM 2 (-p) U - la • shiftCLM 2 p U
  have hfun : (fun s ↦ U s - la * U (s - p) - la * U (s + p)) = ⇑V :=
    funext fun s ↦ by simp [V, sub_eq_add_neg]
  have hcomm : deriv2CLM V = shiftDiffZeroCLM la p (deriv2CLM U) := by
    rw [shiftDiffZeroCLM_def]
    simp only [V, map_sub, map_smul, deriv2CLM_shiftCLM]
    rfl
  rw [hfun, deriv_deriv_eq_deriv2CLM, hcomm]

private theorem deriv_deriv_shift_combo_sq (U : PeriodicWiener 2) (la p z : ℝ) :
    deriv (deriv (fun s ↦ (U s) ^ 2 - la * (U (s - p)) ^ 2 - la * (U (s + p)) ^ 2)) z =
      shiftDiffZeroCLM la p (deriv2CLM (mulWeighted U U)) z := by
  have hsq : (fun s ↦ (U s) ^ 2 - la * (U (s - p)) ^ 2 - la * (U (s + p)) ^ 2) =
      fun s ↦ mulWeighted U U s - la * mulWeighted U U (s - p) -
        la * mulWeighted U U (s + p) :=
    funext fun s ↦ by simp [mulWeighted_apply, sq]
  rw [hsq]
  exact deriv_deriv_shift_combo (mulWeighted U U) la p z

/-- Equivalence between pointwise $C^2$ travelling-wave solutions in `PeriodicWiener 2` and the
functional equation `linOp γ la ω p U = nonlinOp γ la ω p h U` in `PeriodicWiener 0`. -/
theorem isTravellingWaveSolution_iff_linOp_eq_nonlinOp (γ la ω p : ℝ)
    (h : PeriodicWiener 0) (U : PeriodicWiener 2) :
    IsTravellingWaveSolution γ la ω p h U ↔ linOp γ la ω p U = nonlinOp γ la ω p h U := by
  rw [isTravellingWaveSolution_iff]
  have hderivU (z : ℝ) : deriv (U : ℝ → ℝ) z = deriv1CLM (inclCLM (Nat.le_succ 1) U) z := by
    rw [deriv_eq_derivCLM (m := 1), ← inclCLM_derivToOneCLM U, inclCLM_apply, derivToOneCLM_def]
  have hderivU2 (z : ℝ) :
      deriv (fun s ↦ (U s) ^ 2) z =
        deriv1CLM (inclCLM (Nat.le_succ 1) (mulWeighted U U)) z := by
    have hsq : (fun s ↦ (U s) ^ 2) = ⇑(mulWeighted U U) :=
      funext fun s ↦ by simp [mulWeighted_apply, sq]
    rw [hsq, deriv_eq_derivCLM (m := 1), ← inclCLM_derivToOneCLM, inclCLM_apply, derivToOneCLM_def]
  constructor
  · intro heq
    refine ext_apply fun z ↦ ?_
    have hz := heq z
    rw [deriv_deriv_shift_combo, hderivU, deriv_deriv_shift_combo_sq, hderivU2] at hz
    rw [linOp_def, nonlinOp_def, quadLinear_def]
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_add,
      coe_neg, coe_smul, inclCLM_apply]
    linarith
  · intro heq z
    have hz := congrArg (fun V : PeriodicWiener 0 ↦ V z) heq
    rw [linOp_def, nonlinOp_def, quadLinear_def] at hz
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_add,
      coe_neg, coe_smul, inclCLM_apply] at hz
    rw [deriv_deriv_shift_combo, hderivU, deriv_deriv_shift_combo_sq, hderivU2]
    linarith

/-- Smoothness (`ContDiff ℝ ⊤`) of `U ↦ nonlinOp γ la ω p h U`. -/
theorem contDiff_nonlinOp (γ la ω p : ℝ) (h : PeriodicWiener 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (nonlinOp γ la ω p h) := by
  have hfun : nonlinOp γ la ω p h = fun U ↦ quadLinear γ la ω p (mulWeighted U U) + h :=
    funext fun U ↦ nonlinOp_def γ la ω p h U
  rw [hfun]
  exact (contDiff_clm_mulSelf (quadLinear γ la ω p)).add contDiff_const

end Operators

/-! ### Lemma 2: quadratic growth and Lipschitz bounds -/

section LemmaTwo

private theorem inclCLM_mulWeighted {m n : ℕ} (h : m ≤ n) (U V : PeriodicWiener n) :
    inclCLM h (mulWeighted U V) = mulWeighted (inclCLM h U) (inclCLM h V) :=
  ext_apply fun _ ↦ by simp

private theorem norm_deriv2CLM_mulWeighted_le (U V : PeriodicWiener 2) :
    ‖deriv2CLM (mulWeighted U V)‖ ≤ 4 * ‖U‖ * ‖V‖ := by
  rw [deriv2CLM_mulWeighted]
  have h1 : ‖mulWeighted (inclCLM (Nat.zero_le 2) U) (deriv2CLM V)‖ ≤ ‖U‖ * ‖V‖ :=
    (lemma_one _ _).trans <|
      mul_le_mul (norm_inclCLM_le _ _) (norm_deriv2CLM_le _) (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖(2 : ℝ) • mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
      (deriv1CLM (inclCLM (Nat.le_succ 1) V))‖ ≤ 2 * (‖U‖ * ‖V‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((lemma_one _ _).trans ?_) (by norm_num)
    exact mul_le_mul ((norm_deriv1CLM_le _).trans (norm_inclCLM_le _ _))
      ((norm_deriv1CLM_le _).trans (norm_inclCLM_le _ _)) (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖mulWeighted (deriv2CLM U) (inclCLM (Nat.zero_le 2) V)‖ ≤ ‖U‖ * ‖V‖ :=
    (lemma_one _ _).trans <|
      mul_le_mul (norm_deriv2CLM_le _) (norm_inclCLM_le _ _) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖mulWeighted (inclCLM (Nat.zero_le 2) U) (deriv2CLM V) +
        (2 : ℝ) • mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
            (deriv1CLM (inclCLM (Nat.le_succ 1) V)) +
        mulWeighted (deriv2CLM U) (inclCLM (Nat.zero_le 2) V)‖
        ≤ ‖mulWeighted (inclCLM (Nat.zero_le 2) U) (deriv2CLM V)‖ +
            ‖(2 : ℝ) • mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
                (deriv1CLM (inclCLM (Nat.le_succ 1) V))‖ +
            ‖mulWeighted (deriv2CLM U) (inclCLM (Nat.zero_le 2) V)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖U‖ * ‖V‖ + 2 * (‖U‖ * ‖V‖)) + ‖U‖ * ‖V‖ := add_le_add (add_le_add h1 h2) h3
    _ = 4 * ‖U‖ * ‖V‖ := by ring

private theorem norm_deriv1CLM_incl_mulWeighted_le (U V : PeriodicWiener 2) :
    ‖deriv1CLM (inclCLM (Nat.le_succ 1) (mulWeighted U V))‖ ≤ 2 * ‖U‖ * ‖V‖ := by
  rw [inclCLM_mulWeighted, deriv1CLM_mulWeighted]
  have h1 : ‖mulWeighted (inclCLM (Nat.zero_le 1) (inclCLM (Nat.le_succ 1) U))
      (deriv1CLM (inclCLM (Nat.le_succ 1) V))‖ ≤ ‖U‖ * ‖V‖ :=
    (lemma_one _ _).trans <|
      mul_le_mul ((norm_inclCLM_le _ _).trans (norm_inclCLM_le _ _))
        ((norm_deriv1CLM_le _).trans (norm_inclCLM_le _ _)) (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
      (inclCLM (Nat.zero_le 1) (inclCLM (Nat.le_succ 1) V))‖ ≤ ‖U‖ * ‖V‖ :=
    (lemma_one _ _).trans <|
      mul_le_mul ((norm_deriv1CLM_le _).trans (norm_inclCLM_le _ _))
        ((norm_inclCLM_le _ _).trans (norm_inclCLM_le _ _)) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖mulWeighted (inclCLM (Nat.zero_le 1) (inclCLM (Nat.le_succ 1) U))
          (deriv1CLM (inclCLM (Nat.le_succ 1) V)) +
        mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
          (inclCLM (Nat.zero_le 1) (inclCLM (Nat.le_succ 1) V))‖
        ≤ ‖U‖ * ‖V‖ + ‖U‖ * ‖V‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * ‖U‖ * ‖V‖ := by ring

/-- Exact sharp bilinear norm bound for `quadLinear`:
`‖quadLinear γ la ω p (mulWeighted U V)‖ ≤ 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ * ‖V‖`. -/
theorem norm_quadLinear_mulWeighted_le (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 ≤ ω)
    (U V : PeriodicWiener 2) :
    ‖quadLinear γ la ω p (mulWeighted U V)‖ ≤
      2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ * ‖V‖ := by
  rw [quadLinear_def, neg_apply, norm_neg, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h1 : ‖ω ^ 2 • shiftDiffZeroCLM la p (deriv2CLM (mulWeighted U V))‖ ≤
      ω ^ 2 * (1 + 2 * la) * (4 * ‖U‖ * ‖V‖) := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ω)]
    have hsd := norm_shiftDiffZeroCLM_le la p (deriv2CLM (mulWeighted U V))
    rw [abs_of_nonneg hla] at hsd
    calc
      ω ^ 2 * ‖shiftDiffZeroCLM la p (deriv2CLM (mulWeighted U V))‖
          ≤ ω ^ 2 * ((1 + 2 * la) * ‖deriv2CLM (mulWeighted U V)‖) :=
            mul_le_mul_of_nonneg_left hsd (sq_nonneg ω)
      _ ≤ ω ^ 2 * ((1 + 2 * la) * (4 * ‖U‖ * ‖V‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_deriv2CLM_mulWeighted_le U V) (by positivity))
              (sq_nonneg ω)
      _ = ω ^ 2 * (1 + 2 * la) * (4 * ‖U‖ * ‖V‖) := by ring
  have h2 : ‖(γ * ω) • deriv1CLM (inclCLM (Nat.le_succ 1) (mulWeighted U V))‖ ≤
      γ * ω * (2 * ‖U‖ * ‖V‖) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hγ hω)]
    exact mul_le_mul_of_nonneg_left (norm_deriv1CLM_incl_mulWeighted_le U V) (mul_nonneg hγ hω)
  calc
    ‖ω ^ 2 • shiftDiffZeroCLM la p (deriv2CLM (mulWeighted U V)) +
        (γ * ω) • deriv1CLM (inclCLM (Nat.le_succ 1) (mulWeighted U V))‖
        ≤ ω ^ 2 * (1 + 2 * la) * (4 * ‖U‖ * ‖V‖) + γ * ω * (2 * ‖U‖ * ‖V‖) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ * ‖V‖ := by ring

private theorem mulWeighted_self_sub (U₁ U₂ : PeriodicWiener 2) :
    mulWeighted U₁ U₁ - mulWeighted U₂ U₂ = mulWeighted (U₁ - U₂) (U₁ + U₂) :=
  ext_apply fun _ ↦ by simp; ring

/-- Quadratic growth estimate for `nonlinOp`:
`‖nonlinOp γ la ω p h U‖ ≤ 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ ^ 2 + ‖h‖`. -/
theorem lemma_two_eq3 (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 ≤ ω)
    (U : PeriodicWiener 2) (h : PeriodicWiener 0) :
    ‖nonlinOp γ la ω p h U‖ ≤ 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ ^ 2 + ‖h‖ := by
  rw [nonlinOp_def]
  calc
    ‖quadLinear γ la ω p (mulWeighted U U) + h‖
        ≤ ‖quadLinear γ la ω p (mulWeighted U U)‖ + ‖h‖ := norm_add_le _ _
    _ ≤ 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ * ‖U‖ + ‖h‖ :=
        add_le_add (norm_quadLinear_mulWeighted_le γ la ω p hγ hla hω U U) le_rfl
    _ = 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ ^ 2 + ‖h‖ := by ring

/-- Local Lipschitz estimate in the profile argument for `nonlinOp`:
`‖nonlinOp γ la ω p h U₁ - nonlinOp γ la ω p h U₂‖` is bounded by
`2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖)`. -/
theorem lemma_two_eq4 (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 ≤ ω)
    (U₁ U₂ : PeriodicWiener 2) (h : PeriodicWiener 0) :
    ‖nonlinOp γ la ω p h U₁ - nonlinOp γ la ω p h U₂‖ ≤
      2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖) := by
  rw [nonlinOp_def, nonlinOp_def, add_sub_add_right_eq_sub, ← map_sub, mulWeighted_self_sub]
  have h1 := norm_quadLinear_mulWeighted_le γ la ω p hγ hla hω (U₁ - U₂) (U₁ + U₂)
  have h2 : 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * ‖U₁ + U₂‖ ≤
      2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le U₁ U₂) (by positivity)
  exact h1.trans h2

/-- Lipschitz estimate in the forcing argument for `nonlinOp`:
`‖nonlinOp γ la ω p h₁ U - nonlinOp γ la ω p h₂ U‖ ≤ ‖h₁ - h₂‖`. -/
theorem lemma_two_eq5 (γ la ω p : ℝ) (U : PeriodicWiener 2) (h₁ h₂ : PeriodicWiener 0) :
    ‖nonlinOp γ la ω p h₁ U - nonlinOp γ la ω p h₂ U‖ ≤ ‖h₁ - h₂‖ := by
  rw [nonlinOp_def, nonlinOp_def, add_sub_add_left_eq_sub]

/-- Combined quadratic growth, profile Lipschitz, and forcing Lipschitz bounds for
`nonlinOp : PeriodicWiener 2 → PeriodicWiener 0`. -/
theorem lemma_two (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 ≤ ω) :
    (∀ (U : PeriodicWiener 2) (h : PeriodicWiener 0),
      ‖nonlinOp γ la ω p h U‖ ≤ 2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U‖ ^ 2 + ‖h‖) ∧
    (∀ (U₁ U₂ : PeriodicWiener 2) (h : PeriodicWiener 0),
      ‖nonlinOp γ la ω p h U₁ - nonlinOp γ la ω p h U₂‖ ≤
        2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖)) ∧
    (∀ (U : PeriodicWiener 2) (h₁ h₂ : PeriodicWiener 0),
      ‖nonlinOp γ la ω p h₁ U - nonlinOp γ la ω p h₂ U‖ ≤ ‖h₁ - h₂‖) :=
  ⟨fun U h ↦ lemma_two_eq3 γ la ω p hγ hla hω U h,
    fun U₁ U₂ h ↦ lemma_two_eq4 γ la ω p hγ hla hω U₁ U₂ h,
    fun U h₁ h₂ ↦ lemma_two_eq5 γ la ω p U h₁ h₂⟩

end LemmaTwo

/-! ### Spectral lower bound `\Theta` and bounded inverse `\mathcal{K}^{-1}` -/

section Resolvent

/-- Normalized modulus `‖linSymbol γ la ω p k‖ / wienerWeight 2 k` of the linear symbol. -/
def linSymbolWeight (γ la ω p : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1
  else Real.sqrt ((1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
    γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2)

/-- Definitional equation for `linSymbolWeight`. -/
theorem linSymbolWeight_def (γ la ω p : ℝ) (k : ℤ) :
    linSymbolWeight γ la ω p k =
      if k = 0 then 1
      else Real.sqrt ((1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
        γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2) := (rfl)

@[simp] theorem linSymbolWeight_zero_mode (γ la ω p : ℝ) : linSymbolWeight γ la ω p 0 = 1 := by
  simp [linSymbolWeight_def]

theorem linSymbolWeight_of_ne_zero (γ la ω p : ℝ) {k : ℤ} (hk : k ≠ 0) :
    linSymbolWeight γ la ω p k =
      Real.sqrt ((1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
        γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2) := by
  simp [linSymbolWeight_def, hk]

theorem linSymbolWeight_nonneg (γ la ω p : ℝ) (k : ℤ) : 0 ≤ linSymbolWeight γ la ω p k := by
  rw [linSymbolWeight_def]
  split_ifs
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem norm_linSymbol_eq (γ la ω p : ℝ) (k : ℤ) :
    ‖linSymbol γ la ω p k‖ = wienerWeight 2 k * linSymbolWeight γ la ω p k := by
  by_cases hk : k = 0
  · subst hk; simp [linSymbol_def]
  · rw [linSymbolWeight_of_ne_zero γ la ω p hk, wienerWeight_of_ne_zero 2 hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hnat : ((k.natAbs : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
      have h : (k.natAbs : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h, sq_abs]
    rw [hnat]
    have hcomplex : linSymbol γ la ω p k =
        ((1 - ω ^ 2 * (k : ℝ) ^ 2 + 2 * la * ω ^ 2 * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * p) : ℝ) :
          ℂ) + ((γ * ω * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      have hcos : Complex.cos (((k : ℝ) : ℂ) * (p : ℂ)) =
          ((Real.cos ((k : ℝ) * p) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
      rw [linSymbol_def, hcos]
      push_cast; ring
    have hrhs : (k : ℝ) ^ 2 * Real.sqrt ((1 / (k : ℝ) ^ 2 +
          ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
          γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2) =
        Real.sqrt (((k : ℝ) ^ 2) ^ 2 * ((1 / (k : ℝ) ^ 2 +
          ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
          γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg ((k : ℝ) ^ 2)), Real.sqrt_sq (sq_nonneg (k : ℝ))]
    rw [hcomplex, Complex.norm_add_mul_I, hrhs]
    congr 1
    field_simp [hkR]
    ring

/-- Spectral infimum $\Theta = \inf_{k \in \mathbb{Z}} \mathrm{linSymbolWeight}(k)$ controlling
the inverse of `linOp`. -/
def theta (γ la ω p : ℝ) : ℝ :=
  sInf (Set.range (linSymbolWeight γ la ω p))

/-- Definitional equation for `theta`. -/
theorem theta_def (γ la ω p : ℝ) :
    theta γ la ω p = sInf (Set.range (linSymbolWeight γ la ω p)) := (rfl)

theorem theta_nonneg (γ la ω p : ℝ) : 0 ≤ theta γ la ω p :=
  le_csInf (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ linSymbolWeight_nonneg γ la ω p k

theorem theta_le (γ la ω p : ℝ) (k : ℤ) :
    theta γ la ω p ≤ linSymbolWeight γ la ω p k :=
  csInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ linSymbolWeight_nonneg γ la ω p j⟩ ⟨k, rfl⟩

theorem theta_le_one (γ la ω p : ℝ) : theta γ la ω p ≤ 1 := by
  simpa using theta_le γ la ω p 0

/-- Exact identification of `theta γ la ω p` with `min 1` of the infimum over nonzero
frequencies. -/
theorem theta_eq_min_one_sInf_ne_zero (γ la ω p : ℝ) :
    theta γ la ω p =
      min 1 (sInf ((linSymbolWeight γ la ω p) '' {k : ℤ | k ≠ 0})) := by
  have hne : ((linSymbolWeight γ la ω p) '' {k : ℤ | k ≠ 0}).Nonempty :=
    ⟨linSymbolWeight γ la ω p 1, 1, one_ne_zero, rfl⟩
  have hbdd : BddBelow ((linSymbolWeight γ la ω p) '' {k : ℤ | k ≠ 0}) :=
    ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ linSymbolWeight_nonneg γ la ω p k⟩
  have hrange : Set.range (linSymbolWeight γ la ω p) =
      insert (1 : ℝ) ((linSymbolWeight γ la ω p) '' {k : ℤ | k ≠ 0}) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k = 0
      · subst hk; left; simp
      · right; exact ⟨k, hk, rfl⟩
    · rintro (rfl | ⟨k, _, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨k, rfl⟩
  rw [theta_def, hrange, csInf_insert hbdd hne]

private theorem linSymbol_ne_zero_of_theta_pos {γ la ω p : ℝ}
    (hΘ : 0 < theta γ la ω p) (k : ℤ) : linSymbol γ la ω p k ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_linSymbol_eq]
  exact mul_ne_zero (wienerWeight_pos 2 k).ne' (hΘ.trans_le (theta_le γ la ω p k)).ne'

private theorem inv_linSymbol_symm {γ la ω p : ℝ} (k : ℤ) :
    (linSymbol γ la ω p (-k))⁻¹ = star ((linSymbol γ la ω p k)⁻¹) := by
  rw [linSymbol_neg_mode, star_inv₀]

private theorem inv_linSymbol_bound {γ la ω p : ℝ} (hΘ : 0 < theta γ la ω p)
    (f : PeriodicWiener 0) (k : ℤ) :
    wienerWeight 2 k * ‖(linSymbol γ la ω p k)⁻¹ * coeff f k‖ ≤
      (theta γ la ω p)⁻¹ * ‖coeff f k‖ := by
  have hdiv : (linSymbolWeight γ la ω p k)⁻¹ ≤ (theta γ la ω p)⁻¹ :=
    inv_anti₀ hΘ (theta_le γ la ω p k)
  rw [norm_mul, norm_inv, norm_linSymbol_eq, mul_inv]
  calc
    wienerWeight 2 k * ((wienerWeight 2 k)⁻¹ * (linSymbolWeight γ la ω p k)⁻¹ * ‖coeff f k‖)
        = (wienerWeight 2 k * (wienerWeight 2 k)⁻¹) *
            ((linSymbolWeight γ la ω p k)⁻¹ * ‖coeff f k‖) := by ring
    _ = (linSymbolWeight γ la ω p k)⁻¹ * ‖coeff f k‖ := by
          rw [mul_inv_cancel₀ (wienerWeight_pos 2 k).ne', one_mul]
    _ ≤ (theta γ la ω p)⁻¹ * ‖coeff f k‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)

private theorem inv_linSymbol_summable {γ la ω p : ℝ} (hΘ : 0 < theta γ la ω p)
    (f : PeriodicWiener 0) :
    Summable fun k : ℤ ↦ wienerWeight 2 k * ‖(linSymbol γ la ω p k)⁻¹ * coeff f k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (wienerWeight_nonneg 2 _) (norm_nonneg _))
    (inv_linSymbol_bound hΘ f) (f.summable_norm_coeff.mul_left _)

/-- Bounded inverse `PeriodicWiener 0 →L[ℝ] PeriodicWiener 2` of `linOp` when `0 < theta`. -/
def linOpInv (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p) :
    PeriodicWiener 0 →L[ℝ] PeriodicWiener 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ofRealCoeff 2 (fun k ↦ (linSymbol γ la ω p k)⁻¹ * coeff f k)
          (fun k ↦ by rw [inv_linSymbol_symm, coeff_neg_mode, star_mul'])
          (inv_linSymbol_summable hΘ f)
      map_add' := fun f g ↦ ext_coeff fun k ↦ by
        simp only [coeff_ofRealCoeff, coeff_add, mul_add]
      map_smul' := fun r f ↦ ext_coeff fun k ↦ by
        simp only [coeff_ofRealCoeff, RingHom.id_apply, coeff_smul]; ring }
    ((theta γ la ω p)⁻¹)
    (fun f ↦ by
      rw [norm_def, norm_def]
      change (∑' k : ℤ, wienerWeight 2 k *
        ‖coeff (ofRealCoeff 2 (fun k ↦ (linSymbol γ la ω p k)⁻¹ * coeff f k) _ _) k‖) ≤ _
      simp_rw [coeff_ofRealCoeff]
      have hs := f.summable_norm_coeff.mul_left (theta γ la ω p)⁻¹
      refine ((inv_linSymbol_summable hΘ f).tsum_le_tsum (inv_linSymbol_bound hΘ f) hs).trans_eq ?_
      rw [tsum_mul_left]
      simp [wienerWeight_zero_order])

@[simp] theorem coeff_linOpInv (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p)
    (f : PeriodicWiener 0) (k : ℤ) :
    coeff (linOpInv γ la ω p hΘ f) k = (linSymbol γ la ω p k)⁻¹ * coeff f k := by
  change coeff (ofRealCoeff 2 (fun j ↦ (linSymbol γ la ω p j)⁻¹ * coeff f j) _ _) k = _
  rw [coeff_ofRealCoeff]

@[simp] theorem linOp_linOpInv (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p)
    (f : PeriodicWiener 0) : linOp γ la ω p (linOpInv γ la ω p hΘ f) = f := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_linOp, coeff_linOpInv, ← mul_assoc,
    mul_inv_cancel₀ (linSymbol_ne_zero_of_theta_pos hΘ k), one_mul]

@[simp] theorem linOpInv_linOp (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p)
    (U : PeriodicWiener 2) : linOpInv γ la ω p hΘ (linOp γ la ω p U) = U := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_linOpInv, coeff_linOp, ← mul_assoc,
    inv_mul_cancel₀ (linSymbol_ne_zero_of_theta_pos hΘ k), one_mul]

theorem norm_linOpInv_le (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p) (f : PeriodicWiener 0) :
    ‖linOpInv γ la ω p hΘ f‖ ≤ (theta γ la ω p)⁻¹ * ‖f‖ := by
  rw [norm_def, norm_def]
  simp_rw [coeff_linOpInv]
  have hs := f.summable_norm_coeff.mul_left (theta γ la ω p)⁻¹
  refine ((inv_linSymbol_summable hΘ f).tsum_le_tsum (inv_linSymbol_bound hΘ f) hs).trans_eq ?_
  rw [tsum_mul_left]
  simp [wienerWeight_zero_order]

/-- Operator norm bound `‖linOpInv γ la ω p hΘ‖ ≤ (theta γ la ω p)⁻¹`. -/
theorem opNorm_linOpInv_le (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p) :
    ‖linOpInv γ la ω p hΘ‖ ≤ (theta γ la ω p)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hΘ.le) (norm_linOpInv_le γ la ω p hΘ)

/-- Contractive fixed-point operator $\mathcal{R}(U, h) := \mathcal{K}^{-1} \mathcal{F}(U, h)$
on $Z$. -/
def picardMap (γ la ω p : ℝ) (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (U : PeriodicWiener 2) : PeriodicWiener 2 :=
  linOpInv γ la ω p hΘ (nonlinOp γ la ω p h U)

/-- Definitional equation for `picardMap`. -/
theorem picardMap_def (γ la ω p : ℝ) (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (U : PeriodicWiener 2) :
    picardMap γ la ω p h hΘ U = linOpInv γ la ω p hΘ (nonlinOp γ la ω p h U) := (rfl)

theorem isFixedPt_picardMap_iff (γ la ω p : ℝ) (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (U : PeriodicWiener 2) :
    Function.IsFixedPt (picardMap γ la ω p h hΘ) U ↔
      IsTravellingWaveSolution γ la ω p h U := by
  rw [Function.IsFixedPt, picardMap_def, isTravellingWaveSolution_iff_linOp_eq_nonlinOp]
  constructor
  · intro hfp
    simpa [linOp_linOpInv] using congrArg (linOp γ la ω p) hfp.symm
  · intro heq
    rw [← heq, linOpInv_linOp]

end Resolvent

/-! ### Theorem 1: Banach contraction, Picard iteration, and Lipschitz continuity -/

section TheoremOne

/-- Contraction ball radius `rhoBound` in `PeriodicWiener 2` for small periodic forcing `h`. -/
def rhoBound (γ la ω p : ℝ) (h : PeriodicWiener 0) : ℝ :=
  (theta γ la ω p -
    Real.sqrt (theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖)) /
    (4 * ω * (2 * ω + 4 * la * ω + γ))

/-- Definitional equation for `rhoBound`. -/
theorem rhoBound_def (γ la ω p : ℝ) (h : PeriodicWiener 0) :
    rhoBound γ la ω p h =
      (theta γ la ω p -
        Real.sqrt (theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖)) /
        (4 * ω * (2 * ω + 4 * la * ω + γ)) := (rfl)

theorem rhoBound_nonneg {γ la ω p : ℝ} (hla : 0 ≤ la) (hω : 0 < ω) (hγ : 0 ≤ γ)
    {h : PeriodicWiener 0} (hΘ : 0 < theta γ la ω p) : 0 ≤ rhoBound γ la ω p h := by
  rw [rhoBound_def]
  have hden : 0 < 4 * ω * (2 * ω + 4 * la * ω + γ) := by positivity
  refine div_nonneg (sub_nonneg.mpr ?_) hden.le
  rw [Real.sqrt_le_left hΘ.le]
  have hnonneg : 0 ≤ 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖ := by positivity
  linarith

theorem rhoBound_pos {γ la ω p : ℝ} (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    {h : PeriodicWiener 0} (hh0 : 0 < ‖h‖) (hΘ : 0 < theta γ la ω p) :
    0 < rhoBound γ la ω p h := by
  rw [rhoBound_def]
  have hden : 0 < 4 * ω * (2 * ω + 4 * la * ω + γ) := by positivity
  refine div_pos (sub_pos.mpr ?_) hden
  rw [Real.sqrt_lt' hΘ]
  have hmul_pos : 0 < 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖ := by positivity
  linarith

private theorem quadratic_rhoBound {γ la ω p : ℝ} (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    {h : PeriodicWiener 0}
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    2 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h ^ 2 + ‖h‖ =
      theta γ la ω p * rhoBound γ la ω p h := by
  set c := 2 * ω * (2 * ω + 4 * la * ω + γ)
  have hc : 0 < c := by positivity
  have h8 : 8 * ω * (2 * ω + 4 * la * ω + γ) = 4 * c := by ring
  have h4 : 4 * ω * (2 * ω + 4 * la * ω + γ) = 2 * c := by ring
  have hdisc : 0 < theta γ la ω p ^ 2 - 4 * c * ‖h‖ := by
    rw [lt_div_iff₀ (by positivity), h8] at hh
    linarith
  have hsq : Real.sqrt (theta γ la ω p ^ 2 - 4 * c * ‖h‖) ^ 2 =
      theta γ la ω p ^ 2 - 4 * c * ‖h‖ :=
    Real.sq_sqrt hdisc.le
  rw [rhoBound_def, h8, h4]
  field_simp [hc.ne']
  have hsq' : Real.sqrt (theta γ la ω p ^ 2 - c * 4 * ‖h‖) ^ 2 =
      theta γ la ω p ^ 2 - 4 * c * ‖h‖ := by
    rwa [show theta γ la ω p ^ 2 - c * 4 * ‖h‖ = theta γ la ω p ^ 2 - 4 * c * ‖h‖ by ring]
  nlinarith [hsq']

private theorem contractionConst_eq {γ la ω p : ℝ} (hγ : 0 ≤ γ) (hla : 0 ≤ la)
    (hω : 0 < ω) (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p) :
    4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h / theta γ la ω p =
      1 - Real.sqrt (theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖) /
        theta γ la ω p := by
  have hden : 0 < 4 * ω * (2 * ω + 4 * la * ω + γ) := by positivity
  rw [rhoBound_def, mul_div_cancel₀ _ hden.ne']
  field_simp [hΘ.ne']

private theorem picardMap_mapsTo_closedBall {γ la ω p : ℝ} (hγ : 0 ≤ γ) (hla : 0 ≤ la)
    (hω : 0 < ω) {h : PeriodicWiener 0} (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    MapsTo (picardMap γ la ω p h hΘ)
      (Metric.closedBall 0 (rhoBound γ la ω p h))
      (Metric.closedBall 0 (rhoBound γ la ω p h)) := by
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right] at hU ⊢
  rw [picardMap_def]
  have hnorm : ‖nonlinOp γ la ω p h U‖ ≤
      2 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h ^ 2 + ‖h‖ :=
    (lemma_two_eq3 γ la ω p hγ hla hω.le U h).trans <|
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg U) hU 2) (by positivity))
        le_rfl
  calc
    ‖linOpInv γ la ω p hΘ (nonlinOp γ la ω p h U)‖
        ≤ (theta γ la ω p)⁻¹ * ‖nonlinOp γ la ω p h U‖ :=
          norm_linOpInv_le γ la ω p hΘ _
    _ ≤ (theta γ la ω p)⁻¹ *
          (2 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h ^ 2 + ‖h‖) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hΘ.le)
    _ = (theta γ la ω p)⁻¹ * (theta γ la ω p * rhoBound γ la ω p h) := by
          rw [quadratic_rhoBound hγ hla hω hh]
    _ = rhoBound γ la ω p h := by
          rw [← mul_assoc, inv_mul_cancel₀ hΘ.ne', one_mul]

private theorem contractingWith_picardMap {γ la ω p : ℝ} (hγ : 0 ≤ γ) (hla : 0 ≤ la)
    (hω : 0 < ω) {h : PeriodicWiener 0} (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    let K : ℝ≥0 :=
      ⟨4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h / theta γ la ω p,
        div_nonneg (mul_nonneg (by positivity) (rhoBound_nonneg hla hω hγ hΘ)) hΘ.le⟩
    ContractingWith K
      ((picardMap_mapsTo_closedBall hγ hla hω hΘ hh).restrict
        (picardMap γ la ω p h hΘ)
        (Metric.closedBall 0 (rhoBound γ la ω p h))
        (Metric.closedBall 0 (rhoBound γ la ω p h))) := by
  intro K
  have h8 : 0 < 8 * ω * (2 * ω + 4 * la * ω + γ) := by positivity
  have hdisc : 0 < theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖ := by
    rw [lt_div_iff₀ h8] at hh
    linarith
  have hKlt : (K : ℝ) < 1 := by
    change 4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h / theta γ la ω p < 1
    rw [contractionConst_eq hγ hla hω h hΘ]
    have hpos : 0 < Real.sqrt (theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * ‖h‖) /
        theta γ la ω p :=
      div_pos (Real.sqrt_pos.mpr hdisc) hΘ
    linarith
  refine ⟨hKlt, LipschitzWith.of_dist_le_mul fun U₁ U₂ ↦ ?_⟩
  change dist (picardMap γ la ω p h hΘ U₁.1) (picardMap γ la ω p h hΘ U₂.1) ≤
    (K : ℝ) * dist U₁.1 U₂.1
  rw [dist_eq_norm, dist_eq_norm, picardMap_def, picardMap_def, ← map_sub]
  have hU₁ : ‖U₁.1‖ ≤ rhoBound γ la ω p h := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp U₁.2
  have hU₂ : ‖U₂.1‖ ≤ rhoBound γ la ω p h := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp U₂.2
  have hnonlin := lemma_two_eq4 γ la ω p hγ hla hω.le U₁.1 U₂.1 h
  calc
    ‖linOpInv γ la ω p hΘ (nonlinOp γ la ω p h U₁.1 - nonlinOp γ la ω p h U₂.1)‖
        ≤ (theta γ la ω p)⁻¹ * ‖nonlinOp γ la ω p h U₁.1 - nonlinOp γ la ω p h U₂.1‖ :=
          norm_linOpInv_le γ la ω p hΘ _
    _ ≤ (theta γ la ω p)⁻¹ *
          (2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁.1 - U₂.1‖ * (‖U₁.1‖ + ‖U₂.1‖)) :=
          mul_le_mul_of_nonneg_left hnonlin (inv_nonneg.mpr hΘ.le)
    _ ≤ (theta γ la ω p)⁻¹ *
          (2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁.1 - U₂.1‖ * (2 * rhoBound γ la ω p h)) := by
          gcongr; linarith
    _ = (K : ℝ) * ‖U₁.1 - U₂.1‖ := by
          change _ =
            (4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p h / theta γ la ω p) *
              ‖U₁.1 - U₂.1‖
          ring

/-- Unique small travelling-wave solution $U(h) \in B(\rho_h)$ constructed via Banach fixed-point
iteration on the closed ball of radius `rhoBound`. -/
noncomputable def smallSolution (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    PeriodicWiener 2 :=
  ContractingWith.efixedPoint' (picardMap γ la ω p h hΘ)
    Metric.isClosed_closedBall.isComplete
    (picardMap_mapsTo_closedBall hγ hla hω hΘ hh)
    (contractingWith_picardMap hγ hla hω hΘ hh)
    0
    (Metric.mem_closedBall_self (rhoBound_nonneg hla hω hγ hΘ))
    (edist_ne_top _ _)

private theorem smallSolution_efixedPoint_spec (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la)
    (hω : 0 < ω) (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    smallSolution γ la ω p hγ hla hω h hΘ hh ∈
        Metric.closedBall 0 (rhoBound γ la ω p h) ∧
      IsTravellingWaveSolution γ la ω p h (smallSolution γ la ω p hγ hla hω h hΘ hh) ∧
      Tendsto (fun n ↦ (picardMap γ la ω p h hΘ)^[n] 0) atTop
        (𝓝 (smallSolution γ la ω p hγ hla hω h hΘ hh)) := by
  have hc := (Metric.isClosed_closedBall (x := (0 : PeriodicWiener 2))
    (ε := rhoBound γ la ω p h)).isComplete
  have hm := picardMap_mapsTo_closedBall hγ hla hω hΘ hh
  have hcw := contractingWith_picardMap hγ hla hω hΘ hh
  have h0 : (0 : PeriodicWiener 2) ∈ Metric.closedBall 0 (rhoBound γ la ω p h) :=
    Metric.mem_closedBall_self (rhoBound_nonneg hla hω hγ hΘ)
  have hed : edist (0 : PeriodicWiener 2) (picardMap γ la ω p h hΘ 0) ≠ ⊤ := edist_ne_top _ _
  refine ⟨ContractingWith.efixedPoint_mem' hc hm hcw h0 hed, ?_,
    ContractingWith.tendsto_iterate_efixedPoint' hc hm hcw h0 hed⟩
  rw [← isFixedPt_picardMap_iff γ la ω p h hΘ]
  exact ContractingWith.efixedPoint_isFixedPt' hc hm hcw h0 hed

theorem smallSolution_mem_closedBall (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    smallSolution γ la ω p hγ hla hω h hΘ hh ∈
      Metric.closedBall 0 (rhoBound γ la ω p h) :=
  (smallSolution_efixedPoint_spec γ la ω p hγ hla hω h hΘ hh).1

theorem smallSolution_norm_le (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    ‖smallSolution γ la ω p hγ hla hω h hΘ hh‖ ≤ rhoBound γ la ω p h := by
  simpa [dist_zero_right] using smallSolution_mem_closedBall γ la ω p hγ hla hω h hΘ hh

theorem smallSolution_isTravellingWaveSolution (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la)
    (hω : 0 < ω) (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    IsTravellingWaveSolution γ la ω p h (smallSolution γ la ω p hγ hla hω h hΘ hh) :=
  (smallSolution_efixedPoint_spec γ la ω p hγ hla hω h hΘ hh).2.1

theorem smallSolution_unique (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)))
    {U : PeriodicWiener 2} (hU_ball : U ∈ Metric.closedBall 0 (rhoBound γ la ω p h))
    (hU_sol : IsTravellingWaveSolution γ la ω p h U) :
    U = smallSolution γ la ω p hγ hla hω h hΘ hh := by
  have hcw := contractingWith_picardMap hγ hla hω hΘ hh
  have hfp₁ : Function.IsFixedPt
      ((picardMap_mapsTo_closedBall hγ hla hω hΘ hh).restrict (picardMap γ la ω p h hΘ)
        (Metric.closedBall 0 (rhoBound γ la ω p h))
        (Metric.closedBall 0 (rhoBound γ la ω p h)))
      ⟨U, hU_ball⟩ :=
    Subtype.ext ((isFixedPt_picardMap_iff γ la ω p h hΘ U).mpr hU_sol)
  have hfp₂ : Function.IsFixedPt
      ((picardMap_mapsTo_closedBall hγ hla hω hΘ hh).restrict (picardMap γ la ω p h hΘ)
        (Metric.closedBall 0 (rhoBound γ la ω p h))
        (Metric.closedBall 0 (rhoBound γ la ω p h)))
      ⟨smallSolution γ la ω p hγ hla hω h hΘ hh,
        smallSolution_mem_closedBall γ la ω p hγ hla hω h hΘ hh⟩ :=
    Subtype.ext ((isFixedPt_picardMap_iff γ la ω p h hΘ _).mpr
      (smallSolution_isTravellingWaveSolution γ la ω p hγ hla hω h hΘ hh))
  exact congrArg Subtype.val (hcw.fixedPoint_unique' hfp₁ hfp₂)

/-- Convergence of Picard iterates starting from $0$ to `smallSolution`. -/
theorem tendsto_iterate_smallSolution (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (h : PeriodicWiener 0) (hΘ : 0 < theta γ la ω p)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    Tendsto (fun n ↦ (picardMap γ la ω p h hΘ)^[n] 0) atTop
      (𝓝 (smallSolution γ la ω p hγ hla hω h hΘ hh)) :=
  (smallSolution_efixedPoint_spec γ la ω p hγ hla hω h hΘ hh).2.2

private theorem norm_solution_sub_le_aux {γ la ω p : ℝ} (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (hΘ : 0 < theta γ la ω p) {h₁ h₂ : PeriodicWiener 0}
    (hh₁ : ‖h₁‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)))
    (hh₂ : ‖h₂‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)))
    {U₁ U₂ : PeriodicWiener 2}
    (hU₁_ball : U₁ ∈ Metric.closedBall 0 (rhoBound γ la ω p h₁))
    (hU₁_sol : IsTravellingWaveSolution γ la ω p h₁ U₁)
    (hU₂_ball : U₂ ∈ Metric.closedBall 0 (rhoBound γ la ω p h₂))
    (hU₂_sol : IsTravellingWaveSolution γ la ω p h₂ U₂) :
    ‖U₁ - U₂‖ ≤
      ‖h₁ - h₂‖ / Real.sqrt (theta γ la ω p ^ 2 -
        8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖) := by
  have hρ_mono {a b : PeriodicWiener 0} (hab : ‖a‖ ≤ ‖b‖) :
      rhoBound γ la ω p a ≤ rhoBound γ la ω p b := by
    rw [rhoBound_def, rhoBound_def]
    refine div_le_div_of_nonneg_right (sub_le_sub_left (Real.sqrt_le_sqrt ?_) _) (by positivity)
    gcongr
  let hmax := if ‖h₁‖ ≤ ‖h₂‖ then h₂ else h₁
  have hmax_norm : ‖hmax‖ = max ‖h₁‖ ‖h₂‖ := by
    dsimp [hmax]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  have hhmax : ‖hmax‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)) := by
    dsimp [hmax]; split_ifs <;> assumption
  have hU₁_norm : ‖U₁‖ ≤ rhoBound γ la ω p hmax := by
    have h1 : ‖U₁‖ ≤ rhoBound γ la ω p h₁ := by simpa [dist_zero_right] using hU₁_ball
    exact h1.trans (hρ_mono (by dsimp [hmax]; split_ifs with h <;> simp [h]))
  have hU₂_norm : ‖U₂‖ ≤ rhoBound γ la ω p hmax := by
    have h2 : ‖U₂‖ ≤ rhoBound γ la ω p h₂ := by simpa [dist_zero_right] using hU₂_ball
    exact h2.trans (hρ_mono (by
      dsimp [hmax]; split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h))
  have hfp₁ := (isFixedPt_picardMap_iff γ la ω p h₁ hΘ U₁).mpr hU₁_sol
  have hfp₂ := (isFixedPt_picardMap_iff γ la ω p h₂ hΘ U₂).mpr hU₂_sol
  have hdiff : U₁ - U₂ =
      (picardMap γ la ω p h₁ hΘ U₁ - picardMap γ la ω p h₁ hΘ U₂) +
      (picardMap γ la ω p h₁ hΘ U₂ - picardMap γ la ω p h₂ hΘ U₂) := by
    rw [hfp₁.eq, hfp₂.eq]; abel
  have hpart1 :
      ‖picardMap γ la ω p h₁ hΘ U₁ - picardMap γ la ω p h₁ hΘ U₂‖ ≤
        (4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p hmax / theta γ la ω p) *
          ‖U₁ - U₂‖ := by
    rw [picardMap_def, picardMap_def, ← map_sub]
    calc
      ‖linOpInv γ la ω p hΘ (nonlinOp γ la ω p h₁ U₁ - nonlinOp γ la ω p h₁ U₂)‖
          ≤ (theta γ la ω p)⁻¹ * ‖nonlinOp γ la ω p h₁ U₁ - nonlinOp γ la ω p h₁ U₂‖ :=
            norm_linOpInv_le γ la ω p hΘ _
      _ ≤ (theta γ la ω p)⁻¹ *
            (2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖)) :=
            mul_le_mul_of_nonneg_left (lemma_two_eq4 γ la ω p hγ hla hω.le U₁ U₂ h₁)
              (inv_nonneg.mpr hΘ.le)
      _ ≤ (theta γ la ω p)⁻¹ *
            (2 * ω * (2 * ω + 4 * la * ω + γ) * ‖U₁ - U₂‖ * (2 * rhoBound γ la ω p hmax)) := by
            gcongr; linarith
      _ = (4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p hmax / theta γ la ω p) *
            ‖U₁ - U₂‖ := by ring
  have hpart2 :
      ‖picardMap γ la ω p h₁ hΘ U₂ - picardMap γ la ω p h₂ hΘ U₂‖ ≤
        (theta γ la ω p)⁻¹ * ‖h₁ - h₂‖ := by
    rw [picardMap_def, picardMap_def, ← map_sub]
    exact (norm_linOpInv_le γ la ω p hΘ _).trans
      (mul_le_mul_of_nonneg_left (lemma_two_eq5 γ la ω p U₂ h₁ h₂) (inv_nonneg.mpr hΘ.le))
  set K := 4 * ω * (2 * ω + 4 * la * ω + γ) * rhoBound γ la ω p hmax / theta γ la ω p
  have hnorm_le : ‖U₁ - U₂‖ ≤ K * ‖U₁ - U₂‖ + (theta γ la ω p)⁻¹ * ‖h₁ - h₂‖ := by
    calc
      ‖U₁ - U₂‖ =
          ‖(picardMap γ la ω p h₁ hΘ U₁ - picardMap γ la ω p h₁ hΘ U₂) +
            (picardMap γ la ω p h₁ hΘ U₂ - picardMap γ la ω p h₂ hΘ U₂)‖ := by
          rw [← hdiff]
      _ ≤ ‖picardMap γ la ω p h₁ hΘ U₁ - picardMap γ la ω p h₁ hΘ U₂‖ +
            ‖picardMap γ la ω p h₁ hΘ U₂ - picardMap γ la ω p h₂ hΘ U₂‖ := norm_add_le _ _
      _ ≤ K * ‖U₁ - U₂‖ + (theta γ la ω p)⁻¹ * ‖h₁ - h₂‖ := add_le_add hpart1 hpart2
  have h1subK : 1 - K =
      Real.sqrt (theta γ la ω p ^ 2 -
        8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖) / theta γ la ω p := by
    dsimp [K]
    rw [contractionConst_eq hγ hla hω hmax hΘ, hmax_norm]
    ring
  have h8 : 0 < 8 * ω * (2 * ω + 4 * la * ω + γ) := by positivity
  have hdisc : 0 < theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖ := by
    rw [lt_div_iff₀ h8] at hhmax
    rw [← hmax_norm]
    linarith
  have hsqrt_pos :
      0 < Real.sqrt (theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖) :=
    Real.sqrt_pos.mpr hdisc
  have hmul : (1 - K) * ‖U₁ - U₂‖ ≤ (theta γ la ω p)⁻¹ * ‖h₁ - h₂‖ := by linarith
  rw [h1subK] at hmul
  rw [le_div_iff₀ hsqrt_pos]
  calc
    ‖U₁ - U₂‖ *
        Real.sqrt (theta γ la ω p ^ 2 - 8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖)
        = theta γ la ω p *
            ((Real.sqrt (theta γ la ω p ^ 2 -
              8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖) / theta γ la ω p) *
              ‖U₁ - U₂‖) := by field_simp [hΘ.ne']
    _ ≤ theta γ la ω p * ((theta γ la ω p)⁻¹ * ‖h₁ - h₂‖) :=
        mul_le_mul_of_nonneg_left hmul hΘ.le
    _ = ‖h₁ - h₂‖ := by rw [← mul_assoc, mul_inv_cancel₀ hΘ.ne', one_mul]

/-- Quantitative Lipschitz continuity of `smallSolution` with respect to the forcing `h`. -/
theorem smallSolution_sub_le (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (hΘ : 0 < theta γ la ω p) {h₁ h₂ : PeriodicWiener 0}
    (hh₁ : ‖h₁‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)))
    (hh₂ : ‖h₂‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    ‖smallSolution γ la ω p hγ hla hω h₁ hΘ hh₁ -
        smallSolution γ la ω p hγ hla hω h₂ hΘ hh₂‖ ≤
      ‖h₁ - h₂‖ / Real.sqrt (theta γ la ω p ^ 2 -
        8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖) :=
  norm_solution_sub_le_aux hγ hla hω hΘ hh₁ hh₂
    (smallSolution_mem_closedBall γ la ω p hγ hla hω h₁ hΘ hh₁)
    (smallSolution_isTravellingWaveSolution γ la ω p hγ hla hω h₁ hΘ hh₁)
    (smallSolution_mem_closedBall γ la ω p hγ hla hω h₂ hΘ hh₂)
    (smallSolution_isTravellingWaveSolution γ la ω p hγ hla hω h₂ hΘ hh₂)

/-- For small periodic forcing `h : PeriodicWiener 0` below the spectral threshold, there exists a
unique travelling-wave solution `U ∈ closedBall 0 (rhoBound γ la ω p h)` (yielding a $C^2$ lattice
solution), approximated in `PeriodicWiener 2` by Picard iteration from `0`. -/
theorem theorem_one (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (hΘ : 0 < theta γ la ω p) (h : PeriodicWiener 0)
    (hh : ‖h‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))) :
    (∃! U : PeriodicWiener 2,
      U ∈ Metric.closedBall 0 (rhoBound γ la ω p h) ∧
        IsTravellingWaveSolution γ la ω p h U) ∧
      ∀ U ∈ Metric.closedBall 0 (rhoBound γ la ω p h),
        IsTravellingWaveSolution γ la ω p h U →
        IsLatticeSolution γ la ω p h (fun n t ↦ U (ω * t + p * n)) ∧
        Tendsto (fun n ↦ (picardMap γ la ω p h hΘ)^[n] 0) atTop (𝓝 U) := by
  refine ⟨⟨smallSolution γ la ω p hγ hla hω h hΘ hh,
    ⟨smallSolution_mem_closedBall γ la ω p hγ hla hω h hΘ hh,
      smallSolution_isTravellingWaveSolution γ la ω p hγ hla hω h hΘ hh⟩,
    fun U ⟨hball, hsol⟩ ↦ smallSolution_unique γ la ω p hγ hla hω h hΘ hh hball hsol⟩, ?_⟩
  intro U hball hsol
  have hUeq : U = smallSolution γ la ω p hγ hla hω h hΘ hh :=
    smallSolution_unique γ la ω p hγ hla hω h hΘ hh hball hsol
  refine ⟨(isTravellingWaveODE_iff_isLatticeSolution γ la ω p hω.ne' h U).mp hsol, ?_⟩
  rw [hUeq]
  exact tendsto_iterate_smallSolution γ la ω p hγ hla hω h hΘ hh

/-- Quantitative Lipschitz dependence in `PeriodicWiener 2` of small travelling-wave solutions in
`closedBall 0 (rhoBound ...)` with respect to periodic forcings `h₁, h₂ : PeriodicWiener 0`. -/
theorem theorem_one_lipschitz (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hla : 0 ≤ la) (hω : 0 < ω)
    (hΘ : 0 < theta γ la ω p) {h₁ h₂ : PeriodicWiener 0}
    (hh₁ : ‖h₁‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)))
    (hh₂ : ‖h₂‖ < theta γ la ω p ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)))
    {U₁ U₂ : PeriodicWiener 2}
    (hU₁_ball : U₁ ∈ Metric.closedBall 0 (rhoBound γ la ω p h₁))
    (hU₁_sol : IsTravellingWaveSolution γ la ω p h₁ U₁)
    (hU₂_ball : U₂ ∈ Metric.closedBall 0 (rhoBound γ la ω p h₂))
    (hU₂_sol : IsTravellingWaveSolution γ la ω p h₂ U₂) :
    ‖U₁ - U₂‖ ≤
      ‖h₁ - h₂‖ / Real.sqrt (theta γ la ω p ^ 2 -
        8 * ω * (2 * ω + 4 * la * ω + γ) * max ‖h₁‖ ‖h₂‖) :=
  norm_solution_sub_le_aux hγ hla hω hΘ hh₁ hh₂ hU₁_ball hU₁_sol hU₂_ball hU₂_sol

end TheoremOne

end Papers.arxiv_2401_14108
