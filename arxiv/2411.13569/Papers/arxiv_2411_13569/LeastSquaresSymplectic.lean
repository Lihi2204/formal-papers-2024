module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutthikiat Sungkeetanon, Joseph S.
   Gaglione, Robert L. Chapman, Tyler M. Kelly, Howard A. Cushman, Blakeley H. Odom, Bryan
   MacGavin, Gafar A. Elamin, Nathan J. Washuta, Jonathan E. Crosmer, Adam C. DeVoria, John W.
   Sanders, "Unconditionally stable symplectic integrators for the Navier-Stokes equations and
   other dissipative systems", arXiv:2411.13569, https://arxiv.org/abs/2411.13569v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Variational Mechanics, MacKay's Method, and Least-Squares Variational Principle

Formalization of Sections 1 and 2 of Sungkeetanon et al. (`arXiv:2411.13569`), establishing:
1. The discrete Hamilton–Jacobi differential identity $dS_h = p_N\,dq_N - p_0\,dq_0$ along
   solutions of the discrete Euler–Lagrange equations, MacKay's trapezoidal-forward-difference
   discrete Lagrangian, and exact recovery of the Störmer–Verlet method for classical mechanical
   Lagrangians $L(q, \dot{q}) = \frac{1}{2} m \dot{q}^2 - V(q)$.
2. The time-averaged principle of least squares $\mathcal{S}^*[v] = \int_0^\tau \frac{1}{2}
   (\dot{v} - f(t, v))^2\,dt$ for generic first-order dissipative systems $\dot{v} = f(t, v)$:
   global non-negativity and minimality of exact solutions, first variation and integration by
   parts, strict positivity of the second variation under vanishing initial perturbation,
   equivalence between the first-order initial-value problem and the second-order Euler–Lagrange
   initial-value problem via Grönwall's inequality, equality of the conjugate momentum with the
   residual $p(t) = \dot{v} - f(t, v)$, and confinement to the invariant plane $p = 0$.

## Main declarations
- Discrete Hamilton–Jacobi and MacKay's method:
  `hasDerivAt_discreteActionSum_of_isDiscreteEulerLagrange`, `discreteHamiltonJacobi_differential`,
  `discreteHamiltonJacobi_differential_real`, `mackayDiscreteLagrangian`,
  `mackayAutonomousDiscreteLagrangian`, `classicalLagrangian`,
  `mackayClassical_scalarDiscreteMomentumMinus`, `mackayClassical_scalarDiscreteMomentumPlus`,
  `isScalarDiscreteEulerLagrange_mackayClassical_iff`,
  `isScalarDiscreteEulerLagrange_mackayClassical_threePoint_iff`,
  `mackayClassical_stormerVerlet_position_update`,
  `mackayClassical_stormerVerlet_momentum_update`.
- Least-squares residual, Lagrangian, action, and global optimality:
  `firstOrderResidual`, `leastSquaresLagrangian`, `leastSquaresAction`,
  `leastSquaresAction_nonneg`, `leastSquaresAction_eq_zero_of_eqOn`,
  `leastSquaresAction_le_of_eqOn`, `eqOn_of_leastSquaresAction_eq_zero`.
- First variation, integration by parts, and second variation:
  `leastSquaresFirstVariation`, `leastSquares_firstVariation_integrand_identity`,
  `hasDerivAt_firstOrderResidual_mul_variation`, `leastSquares_firstVariation_ibp`,
  `leastSquares_firstVariation_eq_zero_of_eqOn`, `leastSquaresSecondVariation`,
  `leastSquaresSecondVariation_nonneg`, `leastSquaresSecondVariation_pos`.
- Equivalence of first-order and second-order initial-value problems:
  `secondOrderEOM_of_firstOrderIVP`, `firstOrderIVP_of_secondOrderEOM`,
  `firstOrderIVP_of_secondOrderEOM_continuousOn`.
- Conjugate momentum, Hamiltonian, and phase-space confinement:
  `leastSquaresConjugateMomentum`, `leastSquaresConjugateMomentum_eq`,
  `leastSquaresConjugateMomentum_along_eq_firstOrderResidual`, `leastSquaresHamiltonian`,
  `leastSquaresHamiltonian_eq_legendre`, `phaseSpace_momentum_confinement`,
  `phaseSpace_firstOrder_recovery`.

## Source correspondence
- `Sandersetal2024arXiv.tex` (`arXiv:2411.13569v1`):
  Section 1 (`\label{eq:discreteEL}`, eqs. 7 and 9),
  Section 2 (`\label{sec:general}`, eqs. 11–12).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2411_13569

open VariationalIntegrator

/-! ### 1. Discrete Hamilton–Jacobi Identity and MacKay's Method -/

/-- Along any discrete Euler–Lagrange trajectory `q : Fin (N + 2) → E`, all interior variation
terms vanish and the first variation of `discreteActionSum Ld` reduces to the boundary momentum
pairing $p^+(q_N, q_{N+1})(\delta q_{N+1}) - p^-(q_0, q_1)(\delta q_0)$. -/
theorem hasDerivAt_discreteActionSum_of_isDiscreteEulerLagrange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ld : E → E → ℝ} {N : ℕ} {q : Fin (N + 2) → E} (δq : Fin (N + 2) → E)
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hEL : IsDiscreteEulerLagrange Ld q) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (discreteMomentumPlus Ld (q (Fin.last N).castSucc) (q (Fin.last (N + 1)))
          (δq (Fin.last (N + 1))) -
        discreteMomentumMinus Ld (q 0) (q 1) (δq 0)) 0 := by
  have h := hasDerivAt_discreteActionSum q δq hLd
  have hint :
      (∑ k : Fin N,
        (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
          fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ))
          (δq k.castSucc.succ)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hEL k.castSucc (Nat.add_lt_add_right k.isLt 1)
    have hidx :
        (⟨k.castSucc.1 + 2, Nat.add_lt_add_right k.isLt 2⟩ : Fin (N + 2)) = k.succ.succ :=
      Fin.ext rfl
    rw [hidx] at hk
    rw [hk, zero_apply]
  rw [hint, add_zero, neg_add_eq_sub] at h
  exact h

/-- Discrete Hamilton–Jacobi differential identity $dS_h = p_{N+1}\,dq_{N+1} - p_0\,dq_0$ for a
discrete Euler–Lagrange trajectory with boundary discrete momenta `p₀` and `pN`. -/
theorem discreteHamiltonJacobi_differential
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ld : E → E → ℝ} {N : ℕ} {q : Fin (N + 2) → E} (δq : Fin (N + 2) → E)
    {p₀ pN : StrongDual ℝ E}
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hEL : IsDiscreteEulerLagrange Ld q)
    (hp₀ : p₀ = discreteMomentumMinus Ld (q 0) (q 1))
    (hpN : pN = discreteMomentumPlus Ld (q (Fin.last N).castSucc) (q (Fin.last (N + 1)))) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (pN (δq (Fin.last (N + 1))) - p₀ (δq 0)) 0 := by
  rw [hp₀, hpN]
  exact hasDerivAt_discreteActionSum_of_isDiscreteEulerLagrange δq hLd hEL

/-- Scalar specialization of the discrete Hamilton–Jacobi differential identity on `ℝ`. -/
theorem discreteHamiltonJacobi_differential_real
    {Ld : ℝ → ℝ → ℝ} {N : ℕ} {q : Fin (N + 2) → ℝ} (δq : Fin (N + 2) → ℝ)
    {p₀ pN : ℝ}
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hEL : IsScalarDiscreteEulerLagrange Ld q)
    (hp₀ : p₀ = scalarDiscreteMomentumMinus Ld (q 0) (q 1))
    (hpN : pN = scalarDiscreteMomentumPlus Ld (q (Fin.last N).castSucc) (q (Fin.last (N + 1)))) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (pN * δq (Fin.last (N + 1)) - p₀ * δq 0) 0 := by
  have h := hasDerivAt_discreteActionSum_of_isDiscreteEulerLagrange δq hLd
    ((isDiscreteEulerLagrange_iff_isScalarDiscreteEulerLagrange Ld q).mpr hEL)
  refine h.congr_deriv ?_
  rw [hp₀, hpN, ← discreteMomentumMinus_apply_one, ← discreteMomentumPlus_apply_one]
  simp [smul_eq_mul, mul_comm]

/-- MacKay's trapezoidal-forward-difference discrete Lagrangian
$L_h(t_0, t_0 + h, q_0, q_1) = \frac{h}{2} L(t_0, q_0, \frac{q_1 - q_0}{h})
+ \frac{h}{2} L(t_0 + h, q_1, \frac{q_1 - q_0}{h})$ with constant step size `h`. -/
noncomputable def mackayDiscreteLagrangian {E : Type*} [Sub E] [SMul ℝ E]
    (L : ℝ → E → E → ℝ) (h t₀ : ℝ) (q₀ q₁ : E) : ℝ :=
  (h / 2) * L t₀ q₀ ((1 / h) • (q₁ - q₀)) +
    (h / 2) * L (t₀ + h) q₁ ((1 / h) • (q₁ - q₀))

lemma mackayDiscreteLagrangian_def {E : Type*} [Sub E] [SMul ℝ E]
    (L : ℝ → E → E → ℝ) (h t₀ : ℝ) (q₀ q₁ : E) :
    mackayDiscreteLagrangian L h t₀ q₀ q₁ =
      (h / 2) * L t₀ q₀ ((1 / h) • (q₁ - q₀)) +
        (h / 2) * L (t₀ + h) q₁ ((1 / h) • (q₁ - q₀)) := by rfl

/-- Autonomous specialization of MacKay's discrete Lagrangian for time-independent `L(q, w)`. -/
noncomputable def mackayAutonomousDiscreteLagrangian {E : Type*} [Sub E] [SMul ℝ E]
    (L : E → E → ℝ) (h : ℝ) (q₀ q₁ : E) : ℝ :=
  mackayDiscreteLagrangian (fun _ q w ↦ L q w) h 0 q₀ q₁

lemma mackayAutonomousDiscreteLagrangian_def {E : Type*} [Sub E] [SMul ℝ E]
    (L : E → E → ℝ) (h : ℝ) (q₀ q₁ : E) :
    mackayAutonomousDiscreteLagrangian L h q₀ q₁ =
      mackayDiscreteLagrangian (fun _ q w ↦ L q w) h 0 q₀ q₁ := by rfl

/-- Expanded formula for `mackayAutonomousDiscreteLagrangian`. -/
theorem mackayAutonomousDiscreteLagrangian_eq {E : Type*} [Sub E] [SMul ℝ E]
    (L : E → E → ℝ) (h : ℝ) (q₀ q₁ : E) :
    mackayAutonomousDiscreteLagrangian L h q₀ q₁ =
      (h / 2) * L q₀ ((1 / h) • (q₁ - q₀)) +
        (h / 2) * L q₁ ((1 / h) • (q₁ - q₀)) := by rfl

/-- Classical mechanical Lagrangian $L(q, w) = \frac{1}{2} m w^2 - V(q)$ on `ℝ`. -/
noncomputable def classicalLagrangian (m : ℝ) (V : ℝ → ℝ) (q w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * w ^ 2 - V q

lemma classicalLagrangian_def (m : ℝ) (V : ℝ → ℝ) (q w : ℝ) :
    classicalLagrangian m V q w = (1 / 2 : ℝ) * m * w ^ 2 - V q := by rfl

private lemma hasDerivAt_mackayClassical_left {m h : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ} {q₀ q₁ : ℝ}
    (hV : DifferentiableAt ℝ V q₀) :
    HasDerivAt (fun x ↦ mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h x q₁)
      (-(m * ((q₁ - q₀) / h) + (h / 2) * deriv V q₀)) q₀ := by
  have hd : HasDerivAt (fun x ↦ (1 / h) * (q₁ - x)) (-1 / h) q₀ := by
    simpa [neg_div] using ((hasDerivAt_id q₀).const_sub q₁).const_mul (1 / h)
  have h1 := ((hd.fun_pow 2).const_mul ((1 / 2 : ℝ) * m)).sub hV.hasDerivAt
  have h2 := ((hd.fun_pow 2).const_mul ((1 / 2 : ℝ) * m)).sub_const (V q₁)
  have hsum := (h1.const_mul (h / 2)).add (h2.const_mul (h / 2))
  refine hsum.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hh]
  ring

private lemma hasDerivAt_mackayClassical_right {m h : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ} {q₀ q₁ : ℝ}
    (hV : DifferentiableAt ℝ V q₁) :
    HasDerivAt (fun y ↦ mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h q₀ y)
      (m * ((q₁ - q₀) / h) - (h / 2) * deriv V q₁) q₁ := by
  have hd : HasDerivAt (fun y ↦ (1 / h) * (y - q₀)) (1 / h) q₁ := by
    simpa using ((hasDerivAt_id q₁).sub_const q₀).const_mul (1 / h)
  have h1 := ((hd.fun_pow 2).const_mul ((1 / 2 : ℝ) * m)).sub_const (V q₀)
  have h2 := ((hd.fun_pow 2).const_mul ((1 / 2 : ℝ) * m)).sub hV.hasDerivAt
  have hsum := (h1.const_mul (h / 2)).add (h2.const_mul (h / 2))
  refine hsum.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hh]
  ring

/-- Left discrete momentum of MacKay's discrete Lagrangian applied to `classicalLagrangian m V`:
$p^-(q_0, q_1) = m \frac{q_1 - q_0}{h} + \frac{h}{2} V'(q_0)$. -/
theorem mackayClassical_scalarDiscreteMomentumMinus {m h : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ}
    {q₀ : ℝ} (q₁ : ℝ) (hV : DifferentiableAt ℝ V q₀) :
    scalarDiscreteMomentumMinus (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h)
      q₀ q₁ = m * ((q₁ - q₀) / h) + (h / 2) * deriv V q₀ := by
  rw [scalarDiscreteMomentumMinus_def, (hasDerivAt_mackayClassical_left hh hV).deriv, neg_neg]

/-- Right discrete momentum of MacKay's discrete Lagrangian applied to `classicalLagrangian m V`:
$p^+(q_0, q_1) = m \frac{q_1 - q_0}{h} - \frac{h}{2} V'(q_1)$. -/
theorem mackayClassical_scalarDiscreteMomentumPlus {m h : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ}
    (q₀ : ℝ) {q₁ : ℝ} (hV : DifferentiableAt ℝ V q₁) :
    scalarDiscreteMomentumPlus (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h)
      q₀ q₁ = m * ((q₁ - q₀) / h) - (h / 2) * deriv V q₁ := by
  rw [scalarDiscreteMomentumPlus_def, (hasDerivAt_mackayClassical_right hh hV).deriv]

/-- For `h ≠ 0` and differentiable `V`, the discrete Euler–Lagrange equations of MacKay's
discrete Lagrangian for `classicalLagrangian m V` are equivalent to the Störmer–Verlet update
$m \frac{q_{j+2} - 2 q_{j+1} + q_j}{h^2} = -V'(q_{j+1})$. -/
theorem isScalarDiscreteEulerLagrange_mackayClassical_iff {m h : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ}
    {N : ℕ} {q : Fin (N + 1) → ℝ} (hV : ∀ i : Fin (N + 1), DifferentiableAt ℝ V (q i)) :
    IsScalarDiscreteEulerLagrange
        (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h) q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) =
          -deriv V (q j.succ) := by
  simp only [isScalarDiscreteEulerLagrange_iff]
  refine forall₂_congr fun j hj ↦ ?_
  rw [(hasDerivAt_mackayClassical_right hh (hV j.succ)).deriv,
    (hasDerivAt_mackayClassical_left hh (hV j.succ)).deriv]
  constructor
  · intro heq
    have hmul :
        h * ((m * ((q j.succ - q j.castSucc) / h) - (h / 2) * deriv V (q j.succ)) +
          -(m * ((q ⟨j.1 + 2, by omega⟩ - q j.succ) / h) + (h / 2) * deriv V (q j.succ))) =
          h * 0 := congrArg (h * ·) heq
    have hlin :
        -h ^ 2 * (m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) +
          deriv V (q j.succ)) = 0 := by
      calc
        -h ^ 2 * (m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) +
            deriv V (q j.succ))
          = h * ((m * ((q j.succ - q j.castSucc) / h) - (h / 2) * deriv V (q j.succ)) +
              -(m * ((q ⟨j.1 + 2, by omega⟩ - q j.succ) / h) + (h / 2) * deriv V (q j.succ))) := by
            field_simp [hh]
            ring
        _ = 0 := by simpa using hmul
    have hh2 : -h ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hh)
    have hzero :
        m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) +
          deriv V (q j.succ) = 0 := (mul_eq_zero.mp hlin).resolve_left hh2
    exact eq_neg_of_add_eq_zero_left hzero
  · intro hsv
    have hadd :
        m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) +
          deriv V (q j.succ) = 0 := add_eq_zero_iff_eq_neg.mpr hsv
    have hmul :
        -h * (m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) +
          deriv V (q j.succ)) = 0 := by
      rw [hadd, mul_zero]
    calc
      (m * ((q j.succ - q j.castSucc) / h) - (h / 2) * deriv V (q j.succ)) +
          -(m * ((q ⟨j.1 + 2, by omega⟩ - q j.succ) / h) + (h / 2) * deriv V (q j.succ))
        = -h * (m * ((q ⟨j.1 + 2, by omega⟩ - 2 * q j.succ + q j.castSucc) / h ^ 2) +
            deriv V (q j.succ)) := by
          field_simp [hh]
          ring
      _ = 0 := hmul

/-- Three-point stencil equivalence of MacKay's discrete Euler–Lagrange equation and the
Störmer–Verlet update $m \frac{q_2 - 2 q_1 + q_0}{h^2} = -V'(q_1)$. -/
theorem isScalarDiscreteEulerLagrange_mackayClassical_threePoint_iff
    {m h : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ} {q₀ q₁ q₂ : ℝ}
    (hV₀ : DifferentiableAt ℝ V q₀) (hV₁ : DifferentiableAt ℝ V q₁)
    (hV₂ : DifferentiableAt ℝ V q₂) :
    IsScalarDiscreteEulerLagrange
        (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h) ![q₀, q₁, q₂] ↔
      m * ((q₂ - 2 * q₁ + q₀) / h ^ 2) = -deriv V q₁ := by
  have hV : ∀ i : Fin 3, DifferentiableAt ℝ V ((![q₀, q₁, q₂] : Fin 3 → ℝ) i) := by
    intro i
    fin_cases i <;> assumption
  rw [isScalarDiscreteEulerLagrange_mackayClassical_iff hh hV]
  constructor
  · intro hall
    simpa using hall 0 (by omega)
  · intro hsv j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simpa using hsv

/-- Position step of the velocity Störmer–Verlet method deduced from $p_0 = p^-(q_0, q_1)$:
$q_1 = q_0 + h \frac{p_0}{m} - \frac{h^2}{2 m} V'(q_0)$. -/
theorem mackayClassical_stormerVerlet_position_update
    {m h p₀ : ℝ} (hm : m ≠ 0) (hh : h ≠ 0) {V : ℝ → ℝ} {q₀ q₁ : ℝ}
    (hV₀ : DifferentiableAt ℝ V q₀)
    (hp₀ : p₀ = scalarDiscreteMomentumMinus
      (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h) q₀ q₁) :
    q₁ = q₀ + h * (p₀ / m) - (h ^ 2 / (2 * m)) * deriv V q₀ := by
  rw [mackayClassical_scalarDiscreteMomentumMinus hh q₁ hV₀] at hp₀
  rw [hp₀]
  field_simp [hm, hh]
  ring

/-- Momentum step of the velocity Störmer–Verlet method deduced from $p_0 = p^-(q_0, q_1)$ and
$p_1 = p^+(q_0, q_1)$: $p_1 = p_0 - \frac{h}{2}(V'(q_0) + V'(q_1))$. -/
theorem mackayClassical_stormerVerlet_momentum_update
    {m h p₀ p₁ : ℝ} (hh : h ≠ 0) {V : ℝ → ℝ} {q₀ q₁ : ℝ}
    (hV₀ : DifferentiableAt ℝ V q₀) (hV₁ : DifferentiableAt ℝ V q₁)
    (hp₀ : p₀ = scalarDiscreteMomentumMinus
      (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h) q₀ q₁)
    (hp₁ : p₁ = scalarDiscreteMomentumPlus
      (mackayAutonomousDiscreteLagrangian (classicalLagrangian m V) h) q₀ q₁) :
    p₁ = p₀ - (h / 2) * (deriv V q₀ + deriv V q₁) := by
  rw [mackayClassical_scalarDiscreteMomentumMinus hh q₁ hV₀] at hp₀
  rw [mackayClassical_scalarDiscreteMomentumPlus hh q₀ hV₁] at hp₁
  rw [hp₀, hp₁]
  ring

/-! ### 2. Least-Squares Residual, Lagrangian, Action, and Global Optimality -/

/-- First-order residual $\mathcal{R}(t) = \dot{v}(t) - f(t, v(t))$ for $\dot{v} = f(t, v)$. -/
noncomputable def firstOrderResidual (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv v t - f t (v t)

lemma firstOrderResidual_def (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    firstOrderResidual f v t = deriv v t - f t (v t) := by rfl

/-- Second-order least-squares Lagrangian $L(t, v, w) = \frac{1}{2}(w - f(t, v))^2$
associated with the first-order system $\dot{v} = f(t, v)$. -/
noncomputable def leastSquaresLagrangian (f : ℝ → ℝ → ℝ) (t v w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w - f t v) ^ 2

lemma leastSquaresLagrangian_def (f : ℝ → ℝ → ℝ) (t v w : ℝ) :
    leastSquaresLagrangian f t v w = (1 / 2 : ℝ) * (w - f t v) ^ 2 := by rfl

/-- Along a trajectory `v`, the least-squares Lagrangian evaluates to half the squared residual. -/
theorem leastSquaresLagrangian_eq_half_sq_firstOrderResidual
    (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    leastSquaresLagrangian f t (v t) (deriv v t) =
      (1 / 2 : ℝ) * firstOrderResidual f v t ^ 2 := by rfl

/-- Time-averaged least-squares action functional
$\mathcal{S}^*[v] = \int_0^\tau \frac{1}{2}(\dot{v}(t) - f(t, v(t)))^2\,dt$. -/
noncomputable def leastSquaresAction (f : ℝ → ℝ → ℝ) (τ : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, leastSquaresLagrangian f t (v t) (deriv v t)

lemma leastSquaresAction_def (f : ℝ → ℝ → ℝ) (τ : ℝ) (v : ℝ → ℝ) :
    leastSquaresAction f τ v =
      ∫ t in (0 : ℝ)..τ, leastSquaresLagrangian f t (v t) (deriv v t) := by rfl

/-- Global non-negativity of the least-squares action for `0 ≤ τ`. -/
theorem leastSquaresAction_nonneg (f : ℝ → ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ → ℝ) :
    0 ≤ leastSquaresAction f τ v := by
  rw [leastSquaresAction_def]
  refine intervalIntegral.integral_nonneg hτ fun t _ ↦ ?_
  rw [leastSquaresLagrangian_def]
  positivity

/-- The least-squares action vanishes along any trajectory satisfying $\dot{v}(t) = f(t, v(t))$
on `[0, τ]` for `0 ≤ τ`. -/
theorem leastSquaresAction_eq_zero_of_eqOn {f : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Icc 0 τ, deriv v t = f t (v t)) :
    leastSquaresAction f τ v = 0 := by
  rw [leastSquaresAction_def]
  have hcongr :
      (∫ t in (0 : ℝ)..τ, leastSquaresLagrangian f t (v t) (deriv v t)) =
        ∫ _t in (0 : ℝ)..τ, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hτ] at ht
    simp [leastSquaresLagrangian_def, hv t ht]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Global minimality: any exact solution of $\dot{v}(t) = f(t, v(t))$ on `[0, τ]` minimizes
`leastSquaresAction f τ` among all competitors `w : ℝ → ℝ`. -/
theorem leastSquaresAction_le_of_eqOn {f : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {v : ℝ → ℝ} (hv : ∀ t ∈ Set.Icc 0 τ, deriv v t = f t (v t)) (w : ℝ → ℝ) :
    leastSquaresAction f τ v ≤ leastSquaresAction f τ w := by
  rw [leastSquaresAction_eq_zero_of_eqOn hτ hv]
  exact leastSquaresAction_nonneg f hτ w

/-- Converse optimality: if `0 < τ`, the residual `firstOrderResidual f v` is continuous on
`[0, τ]`, and `leastSquaresAction f τ v = 0`, then $\dot{v}(t) = f(t, v(t))$ for all
$t \in [0, \tau]$. -/
theorem eqOn_of_leastSquaresAction_eq_zero {f : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {v : ℝ → ℝ} (hcont : ContinuousOn (firstOrderResidual f v) (Set.Icc 0 τ))
    (hzero : leastSquaresAction f τ v = 0) :
    ∀ t ∈ Set.Icc 0 τ, deriv v t = f t (v t) := by
  intro t ht
  by_contra hne
  have hr_ne : firstOrderResidual f v t ≠ 0 := sub_ne_zero.mpr hne
  have hg_cont :
      ContinuousOn (fun s ↦ leastSquaresLagrangian f s (v s) (deriv v s)) (Set.Icc 0 τ) :=
    continuousOn_const.mul (hcont.pow 2)
  have hg_nonneg :
      ∀ s ∈ Set.Ioc 0 τ, 0 ≤ leastSquaresLagrangian f s (v s) (deriv v s) := by
    intro s _
    rw [leastSquaresLagrangian_def]
    positivity
  have hg_pos : 0 < leastSquaresLagrangian f t (v t) (deriv v t) := by
    rw [leastSquaresLagrangian_eq_half_sq_firstOrderResidual]
    positivity
  have hpos := intervalIntegral.integral_pos hτ hg_cont hg_nonneg ⟨t, ht, hg_pos⟩
  rw [← leastSquaresAction_def, hzero] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. First Variation, Integration by Parts, and Second Variation -/

/-- First variation $\delta\mathcal{S}^*[v; \delta v] = \int_0^\tau (\dot{v}(t) - f(t, v(t)))
(\delta\dot{v}(t) - f_v(t)\delta v(t))\,dt$ along the trajectory `v` with partial derivative
`fv t = ∂_v f(t, v(t))`. -/
noncomputable def leastSquaresFirstVariation
    (f : ℝ → ℝ → ℝ) (fv : ℝ → ℝ) (τ : ℝ) (v δv : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, firstOrderResidual f v t * (deriv δv t - fv t * δv t)

lemma leastSquaresFirstVariation_def
    (f : ℝ → ℝ → ℝ) (fv : ℝ → ℝ) (τ : ℝ) (v δv : ℝ → ℝ) :
    leastSquaresFirstVariation f fv τ v δv =
      ∫ t in (0 : ℝ)..τ, firstOrderResidual f v t * (deriv δv t - fv t * δv t) := by rfl

/-- Pointwise algebraic identity separating the first-variation integrand into the total
derivative of `(v' - f) * δv` and the second-order Euler–Lagrange residual. -/
theorem leastSquares_firstVariation_integrand_identity
    (v' f fv ft v'' δv δv' : ℝ) :
    (v' - f) * (δv' - fv * δv) =
      (v'' - ft - fv * v') * δv + (v' - f) * δv' + (-v'' + ft + fv * f) * δv := by
  ring

/-- Exact derivative of the product $\mathcal{R}(t)\,\delta v(t)$ along a twice-differentiable
trajectory `v` and differentiable variation `δv`. -/
theorem hasDerivAt_firstOrderResidual_mul_variation
    {f : ℝ → ℝ → ℝ} {v δv : ℝ → ℝ} {t ft fv : ℝ}
    (hv' : HasDerivAt (deriv v) (deriv (deriv v) t) t)
    (hδv : HasDerivAt δv (deriv δv t) t)
    (hf : HasDerivAt (fun s ↦ f s (v s)) (ft + fv * deriv v t) t) :
    HasDerivAt (fun s ↦ firstOrderResidual f v s * δv s)
      ((deriv (deriv v) t - ft - fv * deriv v t) * δv t +
        firstOrderResidual f v t * deriv δv t) t := by
  have hr : HasDerivAt (firstOrderResidual f v) (deriv (deriv v) t - (ft + fv * deriv v t)) t :=
    hv'.sub hf
  refine (hr.mul hδv).congr_deriv ?_
  ring

/-- Integration-by-parts formula for the first variation (`eq. 13`):
$\int_0^\tau (\dot{v} - f(t, v))(\delta\dot{v} - f_v \delta v)\,dt =
\int_0^\tau (-\ddot{v} + f_t + f_v f(t, v))\delta v\,dt + [(\dot{v} - f(t, v))\delta v]_0^\tau$. -/
theorem leastSquares_firstVariation_ibp
    {f : ℝ → ℝ → ℝ} {ft fv : ℝ → ℝ} {τ : ℝ} {v δv : ℝ → ℝ}
    (hv' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt (deriv v) (deriv (deriv v) t) t)
    (hδv : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt δv (deriv δv t) t)
    (hf : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt (fun s ↦ f s (v s)) (ft t + fv t * deriv v t) t)
    (hint₁ : IntervalIntegrable
      (fun t ↦ (-deriv (deriv v) t + ft t + fv t * f t (v t)) * δv t)
      MeasureTheory.volume 0 τ)
    (hint₂ : IntervalIntegrable
      (fun t ↦ (deriv (deriv v) t - ft t - fv t * deriv v t) * δv t +
        firstOrderResidual f v t * deriv δv t)
      MeasureTheory.volume 0 τ) :
    ∫ t in (0 : ℝ)..τ, (deriv v t - f t (v t)) * (deriv δv t - fv t * δv t) =
      (∫ t in (0 : ℝ)..τ, (-deriv (deriv v) t + ft t + fv t * f t (v t)) * δv t) +
        ((deriv v τ - f τ (v τ)) * δv τ - (deriv v 0 - f 0 (v 0)) * δv 0) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_firstOrderResidual_mul_variation (hv' t ht) (hδv t ht) (hf t ht)) hint₂
  have hsplit :
      (∫ t in (0 : ℝ)..τ, (deriv v t - f t (v t)) * (deriv δv t - fv t * δv t)) =
        (∫ t in (0 : ℝ)..τ, (-deriv (deriv v) t + ft t + fv t * f t (v t)) * δv t) +
          ∫ t in (0 : ℝ)..τ, ((deriv (deriv v) t - ft t - fv t * deriv v t) * δv t +
            firstOrderResidual f v t * deriv δv t) := by
    rw [← intervalIntegral.integral_add hint₁ hint₂]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [firstOrderResidual_def]
    ring
  rw [hsplit, hftc, firstOrderResidual_def, firstOrderResidual_def]

/-- The first variation vanishes identically along any solution of $\dot{v}(t) = f(t, v(t))$
on `[0, τ]` for `0 ≤ τ`, even without fixed endpoint conditions on `δv`. -/
theorem leastSquares_firstVariation_eq_zero_of_eqOn
    {f : ℝ → ℝ → ℝ} {fv : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {v δv : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Icc 0 τ, deriv v t = f t (v t)) :
    leastSquaresFirstVariation f fv τ v δv = 0 := by
  rw [leastSquaresFirstVariation_def]
  have hcongr :
      (∫ t in (0 : ℝ)..τ, firstOrderResidual f v t * (deriv δv t - fv t * δv t)) =
        ∫ _t in (0 : ℝ)..τ, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hτ] at ht
    simp [firstOrderResidual_def, hv t ht]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Second variation $\delta^2\mathcal{S}^*[\delta v] =
\int_0^\tau (\delta\dot{v}(t) - f_v(t)\delta v(t))^2\,dt$ along a trajectory. -/
noncomputable def leastSquaresSecondVariation (fv : ℝ → ℝ) (τ : ℝ) (δv : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, (deriv δv t - fv t * δv t) ^ 2

lemma leastSquaresSecondVariation_def (fv : ℝ → ℝ) (τ : ℝ) (δv : ℝ → ℝ) :
    leastSquaresSecondVariation fv τ δv =
      ∫ t in (0 : ℝ)..τ, (deriv δv t - fv t * δv t) ^ 2 := by rfl

/-- Non-negativity of the second variation for `0 ≤ τ`. -/
theorem leastSquaresSecondVariation_nonneg (fv : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (δv : ℝ → ℝ) :
    0 ≤ leastSquaresSecondVariation fv τ δv := by
  rw [leastSquaresSecondVariation_def]
  exact intervalIntegral.integral_nonneg hτ fun t _ ↦ sq_nonneg _

/-- Strict positivity of the second variation: if `0 < τ`, `fv` and `δv` and `deriv δv` are
continuous on `[0, τ]`, `δv` is right-differentiable with derivative `deriv δv` on `[0, τ)`,
`δv 0 = 0`, and `δv` does not vanish identically on `[0, τ]`, then
$0 < \int_0^\tau (\delta\dot{v}(t) - f_v(t)\delta v(t))^2\,dt$. -/
theorem leastSquaresSecondVariation_pos {fv : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) {δv : ℝ → ℝ}
    (hfv_cont : ContinuousOn fv (Set.Icc 0 τ))
    (hδv_cont : ContinuousOn δv (Set.Icc 0 τ))
    (hδv'_cont : ContinuousOn (deriv δv) (Set.Icc 0 τ))
    (hδv_deriv : ∀ t ∈ Set.Ico 0 τ, HasDerivWithinAt δv (deriv δv t) (Set.Ici t) t)
    (hδv0 : δv 0 = 0)
    (hδv_nontriv : ∃ t ∈ Set.Icc 0 τ, δv t ≠ 0) :
    0 < leastSquaresSecondVariation fv τ δv := by
  by_contra hnotpos
  have hzero : leastSquaresSecondVariation fv τ δv = 0 :=
    le_antisymm (not_lt.mp hnotpos) (leastSquaresSecondVariation_nonneg fv hτ.le δv)
  have hg_cont : ContinuousOn (fun t ↦ (deriv δv t - fv t * δv t) ^ 2) (Set.Icc 0 τ) :=
    (hδv'_cont.sub (hfv_cont.mul hδv_cont)).pow 2
  have hg_nonneg : ∀ t ∈ Set.Ioc 0 τ, 0 ≤ (deriv δv t - fv t * δv t) ^ 2 :=
    fun t _ ↦ sq_nonneg _
  have hode : ∀ t ∈ Set.Icc 0 τ, deriv δv t = fv t * δv t := by
    intro t ht
    by_contra hne
    have hgt : 0 < (deriv δv t - fv t * δv t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos := intervalIntegral.integral_pos hτ hg_cont hg_nonneg ⟨t, ht, hgt⟩
    rw [← leastSquaresSecondVariation_def, hzero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hfv_cont
  have hbound : ∀ t ∈ Set.Ico 0 τ, ‖deriv δv t‖ ≤ K * ‖δv t‖ := by
    intro t ht
    rw [hode t (Set.Ico_subset_Icc_self ht), norm_mul]
    exact mul_le_mul_of_nonneg_right (hK t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _)
  have hall0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hδv_cont hδv_deriv hδv0 hbound
  obtain ⟨t₀, ht₀, hne₀⟩ := hδv_nontriv
  exact hne₀ (hall0 t₀ ht₀)

/-! ### 4. Equivalence of First-Order IVP and Second-Order Euler–Lagrange IVP -/

/-- Forward implication (`eq. 10` $\Rightarrow$ `eq. 14`): any smooth solution `v` of the
first-order initial-value problem $\dot{v} = f(t, v)$, $v(0) = v_0$ satisfies the second-order
Euler–Lagrange equation $\ddot{v} = f_t(t, v) + f_v(t, v) f(t, v)$ with initial conditions
$v(0) = v_0$ and $\dot{v}(0) = f(0, v_0)$. -/
theorem secondOrderEOM_of_firstOrderIVP
    {f : ℝ → ℝ → ℝ} {ft fv : ℝ → ℝ} {v : ℝ → ℝ} {v₀ : ℝ}
    (hv0 : v 0 = v₀)
    (hv : ∀ t : ℝ, HasDerivAt v (f t (v t)) t)
    (hf : ∀ t : ℝ, HasDerivAt (fun s ↦ f s (v s)) (ft t + fv t * deriv v t) t) :
    v 0 = v₀ ∧ deriv v 0 = f 0 v₀ ∧
      ∀ t : ℝ, deriv (deriv v) t = ft t + fv t * f t (v t) := by
  have hderiv : deriv v = fun s ↦ f s (v s) := funext fun s ↦ (hv s).deriv
  refine ⟨hv0, ?_, fun t ↦ ?_⟩
  · rw [hderiv]
    dsimp only
    rw [hv0]
  · have hd2 : HasDerivAt (deriv v) (ft t + fv t * deriv v t) t := by
      simpa [hderiv] using hf t
    rw [hd2.deriv, hderiv]

/-- Reverse implication (`eq. 14` $\Rightarrow$ `eq. 10`): on `[0, T]`, if `v` satisfies the
second-order Euler–Lagrange equation $\ddot{v} = f_t + f_v f(t, v)$ with initial conditions
$v(0) = v_0$ and $\dot{v}(0) = f(0, v_0)$, and $|f_v(t)| \le K$ on `[0, T]`, then the residual
$r(t) = \dot{v}(t) - f(t, v(t))$ vanishes on `[0, T]` by Grönwall's inequality, so
$\dot{v}(t) = f(t, v(t))$ on `[0, T]`. -/
theorem firstOrderIVP_of_secondOrderEOM
    {f : ℝ → ℝ → ℝ} {ft fv : ℝ → ℝ} {v : ℝ → ℝ} {v₀ T K : ℝ}
    (hv0 : v 0 = v₀)
    (hdv0 : deriv v 0 = f 0 v₀)
    (hv' : ∀ t ∈ Set.Icc 0 T, HasDerivAt (deriv v) (deriv (deriv v) t) t)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ f s (v s)) (ft t + fv t * deriv v t) t)
    (heom : ∀ t ∈ Set.Icc 0 T, deriv (deriv v) t = ft t + fv t * f t (v t))
    (hK : ∀ t ∈ Set.Icc 0 T, |fv t| ≤ K) :
    ∀ t ∈ Set.Icc 0 T, deriv v t = f t (v t) := by
  let r : ℝ → ℝ := firstOrderResidual f v
  have hr_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt r (-fv t * r t) t := by
    intro t ht
    have hd : HasDerivAt r (deriv (deriv v) t - (ft t + fv t * deriv v t)) t :=
      (hv' t ht).sub (hf t ht)
    refine hd.congr_deriv ?_
    rw [heom t ht]
    simp only [r, firstOrderResidual_def]
    ring
  have hr_cont : ContinuousOn r (Set.Icc 0 T) :=
    fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt
  have hr0 : r 0 = 0 := by
    simp [r, firstOrderResidual_def, hv0, hdv0]
  have hbound : ∀ t ∈ Set.Ico 0 T, ‖-fv t * r t‖ ≤ K * ‖r t‖ := by
    intro t ht
    rw [norm_mul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hr_cont (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) hr0 hbound
  intro t ht
  exact sub_eq_zero.mp (hzero t ht)

/-- Corollary of `firstOrderIVP_of_secondOrderEOM` when `fv` is continuous on `[0, T]`. -/
theorem firstOrderIVP_of_secondOrderEOM_continuousOn
    {f : ℝ → ℝ → ℝ} {ft fv : ℝ → ℝ} {v : ℝ → ℝ} {v₀ T : ℝ}
    (hv0 : v 0 = v₀)
    (hdv0 : deriv v 0 = f 0 v₀)
    (hv' : ∀ t ∈ Set.Icc 0 T, HasDerivAt (deriv v) (deriv (deriv v) t) t)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ f s (v s)) (ft t + fv t * deriv v t) t)
    (heom : ∀ t ∈ Set.Icc 0 T, deriv (deriv v) t = ft t + fv t * f t (v t))
    (hfv_cont : ContinuousOn fv (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, deriv v t = f t (v t) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hfv_cont
  have habs : ∀ t ∈ Set.Icc 0 T, |fv t| ≤ K := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hK t ht
  exact firstOrderIVP_of_secondOrderEOM hv0 hdv0 hv' hf heom habs

/-! ### 5. Conjugate Momentum, Hamiltonian, and Phase-Space Confinement -/

/-- Momentum $p = \partial L / \partial w$ conjugate to the velocity in the second-order
least-squares formulation. -/
noncomputable def leastSquaresConjugateMomentum (f : ℝ → ℝ → ℝ) (t v w : ℝ) : ℝ :=
  deriv (fun u ↦ leastSquaresLagrangian f t v u) w

lemma leastSquaresConjugateMomentum_def (f : ℝ → ℝ → ℝ) (t v w : ℝ) :
    leastSquaresConjugateMomentum f t v w =
      deriv (fun u ↦ leastSquaresLagrangian f t v u) w := by rfl

/-- Velocity derivative of `leastSquaresLagrangian`:
$\frac{\partial}{\partial w}\left[\frac{1}{2}(w - f(t, v))^2\right] = w - f(t, v)$. -/
theorem hasDerivAt_leastSquaresLagrangian_vel (f : ℝ → ℝ → ℝ) (t v w : ℝ) :
    HasDerivAt (fun u ↦ leastSquaresLagrangian f t v u) (w - f t v) w := by
  have hd : HasDerivAt (fun u ↦ u - f t v) 1 w := (hasDerivAt_id w).sub_const (f t v)
  have hsq :
      HasDerivAt (fun u ↦ leastSquaresLagrangian f t v u)
        ((1 / 2 : ℝ) * (2 * (w - f t v) ^ (2 - 1) * 1)) w :=
    (hd.fun_pow 2).const_mul (1 / 2 : ℝ)
  refine hsq.congr_deriv ?_
  ring

/-- Closed form of the conjugate momentum: $p = w - f(t, v)$. -/
theorem leastSquaresConjugateMomentum_eq (f : ℝ → ℝ → ℝ) (t v w : ℝ) :
    leastSquaresConjugateMomentum f t v w = w - f t v :=
  (hasDerivAt_leastSquaresLagrangian_vel f t v w).deriv

/-- Along any curve `v`, the conjugate momentum $p(t) = (\partial L / \partial \dot{v})
(t, v(t), \dot{v}(t))$ coincides identically with the first-order residual $\mathcal{R}(t)$. -/
theorem leastSquaresConjugateMomentum_along_eq_firstOrderResidual
    (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    leastSquaresConjugateMomentum f t (v t) (deriv v t) = firstOrderResidual f v t :=
  leastSquaresConjugateMomentum_eq f t (v t) (deriv v t)

/-- Least-squares Hamiltonian $H(t, v, p) = \frac{1}{2} p^2 + p f(t, v)$ obtained via Legendre
transformation of `leastSquaresLagrangian`. -/
noncomputable def leastSquaresHamiltonian (f : ℝ → ℝ → ℝ) (t v p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p ^ 2 + p * f t v

lemma leastSquaresHamiltonian_def (f : ℝ → ℝ → ℝ) (t v p : ℝ) :
    leastSquaresHamiltonian f t v p = (1 / 2 : ℝ) * p ^ 2 + p * f t v := by rfl

/-- Legendre-transform identity $H(t, v, p) = p w - L(t, v, w)$ at $w = f(t, v) + p$. -/
theorem leastSquaresHamiltonian_eq_legendre (f : ℝ → ℝ → ℝ) (t v p : ℝ) :
    leastSquaresHamiltonian f t v p =
      p * (f t v + p) - leastSquaresLagrangian f t v (f t v + p) := by
  rw [leastSquaresHamiltonian_def, leastSquaresLagrangian_def]
  ring

/-- Hamilton's velocity equation $\partial H / \partial p = f(t, v) + p$. -/
theorem hasDerivAt_leastSquaresHamiltonian_momentum (f : ℝ → ℝ → ℝ) (t v p : ℝ) :
    HasDerivAt (fun q ↦ leastSquaresHamiltonian f t v q) (f t v + p) p := by
  have hd :
      HasDerivAt (fun q ↦ leastSquaresHamiltonian f t v q)
        ((1 / 2 : ℝ) * (2 * p ^ (2 - 1) * 1) + 1 * f t v) p :=
    (((hasDerivAt_id p).fun_pow 2).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_id p).mul_const (f t v))
  refine hd.congr_deriv ?_
  ring

/-- Hamilton's momentum equation $-\partial H / \partial v = -f_v p$. -/
theorem hasDerivAt_leastSquaresHamiltonian_vel {f : ℝ → ℝ → ℝ} {t v p fv : ℝ}
    (hf : HasDerivAt (fun u ↦ f t u) fv v) :
    HasDerivAt (fun u ↦ leastSquaresHamiltonian f t u p) (fv * p) v := by
  have hd :
      HasDerivAt (fun u ↦ leastSquaresHamiltonian f t u p) (0 + p * fv) v :=
    (hasDerivAt_const v ((1 / 2 : ℝ) * p ^ 2)).add (hf.const_mul p)
  refine hd.congr_deriv ?_
  ring

/-- Phase-space confinement to the invariant plane $p = 0$: if $\dot{p}(t) = -f_v(t) p(t)$ on
`[0, T]` with continuous $f_v$ and $p(0) = 0$, then $p(t) = 0$ for all $t \in [0, T]$. -/
theorem phaseSpace_momentum_confinement
    {fv p : ℝ → ℝ} {T : ℝ}
    (hp0 : p 0 = 0)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt p (-fv t * p t) t)
    (hfv_cont : ContinuousOn fv (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, p t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hfv_cont
  have hp_cont : ContinuousOn p (Set.Icc 0 T) :=
    fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 T, ‖-fv t * p t‖ ≤ K * ‖p t‖ := by
    intro t ht
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hK t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _)
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hp_cont (fun t ht ↦ (hp t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) hp0 hbound

/-- Along any phase-space trajectory `(v, p)` satisfying $\dot{v} = f(t, v) + p$,
$\dot{p} = -f_v(t) p$, and $p(0) = 0$, the velocity recovers $\dot{v}(t) = f(t, v(t))$ on
`[0, T]`. -/
theorem phaseSpace_firstOrder_recovery
    {f : ℝ → ℝ → ℝ} {fv v p : ℝ → ℝ} {T : ℝ}
    (hp0 : p 0 = 0)
    (hv : ∀ t ∈ Set.Icc 0 T, deriv v t = f t (v t) + p t)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt p (-fv t * p t) t)
    (hfv_cont : ContinuousOn fv (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, deriv v t = f t (v t) := by
  have hp_zero := phaseSpace_momentum_confinement hp0 hp hfv_cont
  intro t ht
  rw [hv t ht, hp_zero t ht, add_zero]

end Papers.arxiv_2411_13569
