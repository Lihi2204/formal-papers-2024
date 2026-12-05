module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Chiara Segala, and Giuseppe
Visconti, "Controllability of continuous networks and a kernel-based learning approximation",
arXiv:2403.08690 (v1), https://arxiv.org/abs/2403.08690v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2403_08690/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Static Control Example and Closed-Form Weight Trajectories

This module formalizes Subsection 3.1 ("Explicit example of Controllability") of Michael Herty,
Chiara Segala, and Giuseppe Visconti, *Controllability of continuous networks and a kernel-based
learning approximation* (`arXiv:2403.08690v1`), in Lean with standard axioms.

For the scalar inhomogeneous linear mean-field characteristic Cauchy problem
$$\dot{\Phi}(t) = w(t) \Phi(t) + b, \qquad \Phi(t_0) = x^0,$$
with time-dependent weight $w$ and constant-in-time (static) control bias $b$, we formalize:

1. The integrating factors $c_1(t) = \exp\bigl(\int_{t_0}^t w(s)\,\mathrm{d}s\bigr)$ and
   $c_2(t) = \int_{t_0}^t \exp\bigl(-\int_{t_0}^s w(r)\,\mathrm{d}r\bigr)\,\mathrm{d}s$, the
   variation-of-constants trajectory $\Phi(t) = c_1(t)\bigl(x^0 + c_2(t) b\bigr)$, strict
   positivity of $c_1(T)$, $c_2(T)$, and $c_1(T)c_2(T)$ for $t_0 < T$, and both existence and
   Cauchy uniqueness on $[t_0, T]$ (and on all of $\mathbb{R}$ when $w$ is continuous).
2. The explicit static control bias
   $$b(x^0, y) = \frac{y - x^0 c_1(T)}{c_1(T) c_2(T)},$$
   exact steering $\Phi(T) = y$, uniqueness of the steering constant $b \in \mathbb{R}$, and
   terminal decay $|\Phi(t) - y| \to 0$ as $t \to T$ within $[t_0, T]$.
3. Closed-form trajectories for power-law weights $w(t) = \omega t^\alpha$ (both natural exponents
   $\alpha \in \mathbb{N}$ on all of $\mathbb{R}$ and real exponents $\alpha > -1$ on $[0, \infty)$,
   together with the elementary constant-weight case $\alpha = 0$, $\omega \neq 0$) and exponential
   weights $w(t) = \omega e^{\alpha t}$ ($\alpha \neq 0$).
4. Nonnegativity and strict decay on $[t_0, T]$ when steering $x^0 > 0$ to $y = 0$ under
   nonpositive weights $w \le 0$, instantiated on all three benchmark trajectories (a), (b), (c) of
   Figure 1 ($t_0 = 0$, $T = 1$, $x^0 = 2$, $y = 0$, $\omega = -3$).

## Main declarations

- `Dynamics.staticControlC1`, `Dynamics.staticControlC2`, `Dynamics.staticControlFlow`:
  integrating factors $c_1$, $c_2$ and explicit flow formula $\Phi(t) = c_1(t)(x^0 + c_2(t) b)$.
- `Dynamics.staticControlC1_pos`, `Dynamics.staticControlC2_pos`,
  `Dynamics.staticControlC1_mul_staticControlC2_pos`: strict positivity of the integrating factors
  and denominator $c_1(T) c_2(T)$ on nontrivial horizons $t_0 < T$.
- `Dynamics.IsStaticControlFlowSolOn`, `Dynamics.IsStaticControlFlowSol`,
  `Dynamics.isStaticControlFlowSolOn_staticControlFlow`,
  `Dynamics.eq_staticControlFlow_of_isStaticControlFlowSolOn`,
  `Dynamics.isStaticControlFlowSol_staticControlFlow`,
  `Dynamics.eq_staticControlFlow_of_isStaticControlFlowSol`: existence and Cauchy uniqueness for the
  characteristic ODE on $[t_0, T]$ and on $\mathbb{R}$.
- `Dynamics.staticControlBias`, `Dynamics.staticControlFlow_staticControlBias_terminal`,
  `Dynamics.staticControlFlow_eq_target_iff_eq_staticControlBias`,
  `Dynamics.isStaticControlFlowSolOn_terminal_eq_iff`,
  `Dynamics.existsUnique_staticControlBias`,
  `Dynamics.tendsto_abs_staticControlFlow_sub_target`: explicit static control steering law,
  uniqueness of the constant control $b$, and terminal decay $|\Phi(t) - y| \to 0$ as $t \to T$.
- `Dynamics.staticControlFlow_power_nat`, `Dynamics.staticControlFlow_power_rpow`,
  `Dynamics.staticControlFlow_const`, `Dynamics.staticControlFlow_exp`: closed-form formulas for
  Case (1) ($w(t) = \omega t^\alpha$), constant weights ($w(t) = \omega$), and Case (2)
  ($w(t) = \omega e^{\alpha t}$).
- `Dynamics.staticControlFlow_staticControlBias_zero_nonneg`,
  `Dynamics.strictAntiOn_staticControlFlow_staticControlBias_zero`,
  `Dynamics.figure1WeightA`, `Dynamics.figure1WeightB`, `Dynamics.figure1WeightC`,
  `Dynamics.figure1BiasA`, `Dynamics.figure1BiasB`, `Dynamics.figure1BiasC`,
  `Dynamics.figure1FlowA`, `Dynamics.figure1FlowB`, `Dynamics.figure1FlowC`,
  `Dynamics.figure1_staticControl_benchmark`: general zero-target decay theorems and concrete
  instantiation of all three curves of Figure 1.

## Source correspondence

- `Sections/Control_problem.tex`, lines 248–260 (`\eqref{eq:flow_time_indep}`, $c_1$, $c_2$):
  `Dynamics.staticControlC1`, `Dynamics.staticControlC2`, `Dynamics.staticControlFlow`,
  `Dynamics.IsStaticControlFlowSolOn`, `Dynamics.isStaticControlFlowSolOn_staticControlFlow`,
  `Dynamics.eq_staticControlFlow_of_isStaticControlFlowSolOn`.
- `Sections/Control_problem.tex`, lines 261–264 (`\eqref{eq:static_control}`):
  `Dynamics.staticControlC2_pos`, `Dynamics.staticControlC1_mul_staticControlC2_pos`,
  `Dynamics.staticControlBias`, `Dynamics.staticControlFlow_staticControlBias_terminal`,
  `Dynamics.staticControlFlow_eq_target_iff_eq_staticControlBias`.
- `Sections/Control_problem.tex`, lines 269–272 (**Case (1)**, $w(t) = \omega t^\alpha$):
  `Dynamics.staticControlFlow_power_nat`, `Dynamics.staticControlFlow_power_rpow`,
  `Dynamics.staticControlFlow_const`.
- `Sections/Control_problem.tex`, lines 273–277 (**Case (2)**, $w(t) = \omega e^{\alpha t}$):
  `Dynamics.staticControlFlow_exp`.
- `Sections/Control_problem.tex`, lines 278–285 (Figure 1 `\label{fig:decay}` and terminal decay):
  `Dynamics.tendsto_abs_staticControlFlow_sub_target`, `Dynamics.figure1_staticControl_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_08690.Dynamics

/-! ### Integrating factors and variation-of-constants flow -/

/-- Homogeneous integrating factor $c_1(t) = \exp\bigl(\int_{t_0}^t w(s)\,\mathrm{d}s\bigr)$ for the
scalar linear characteristic ODE $\dot{\Phi}(t) = w(t)\Phi(t) + b$. -/
noncomputable def staticControlC1 (w : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (∫ s in t₀..t, w s)

/-- Unfolding equation for `staticControlC1`. -/
theorem staticControlC1_def (w : ℝ → ℝ) (t₀ t : ℝ) :
    staticControlC1 w t₀ t = Real.exp (∫ s in t₀..t, w s) := by
  rfl

@[simp, grind =]
theorem staticControlC1_self (w : ℝ → ℝ) (t₀ : ℝ) : staticControlC1 w t₀ t₀ = 1 := by
  simp [staticControlC1_def]

/-- The homogeneous integrating factor $c_1(t)$ is strictly positive for all
$t_0, t \in \mathbb{R}$. -/
theorem staticControlC1_pos (w : ℝ → ℝ) (t₀ t : ℝ) : 0 < staticControlC1 w t₀ t :=
  Real.exp_pos _

/-- The homogeneous integrating factor $c_1(t)$ never vanishes. -/
theorem staticControlC1_ne_zero (w : ℝ → ℝ) (t₀ t : ℝ) : staticControlC1 w t₀ t ≠ 0 :=
  (staticControlC1_pos w t₀ t).ne'

/-- Reciprocal identity $c_1(t)^{-1} = \exp\bigl(-\int_{t_0}^t w(s)\,\mathrm{d}s\bigr)$. -/
theorem inv_staticControlC1 (w : ℝ → ℝ) (t₀ t : ℝ) :
    (staticControlC1 w t₀ t)⁻¹ = Real.exp (-(∫ s in t₀..t, w s)) :=
  (Real.exp_neg _).symm

/-- Inhomogeneous integrating factor
$c_2(t) = \int_{t_0}^t \exp\bigl(-\int_{t_0}^s w(r)\,\mathrm{d}r\bigr)\,\mathrm{d}s$ for the
scalar linear characteristic ODE $\dot{\Phi}(t) = w(t)\Phi(t) + b$. -/
noncomputable def staticControlC2 (w : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, Real.exp (-(∫ r in t₀..s, w r))

/-- Unfolding equation for `staticControlC2`. -/
theorem staticControlC2_def (w : ℝ → ℝ) (t₀ t : ℝ) :
    staticControlC2 w t₀ t = ∫ s in t₀..t, Real.exp (-(∫ r in t₀..s, w r)) := by
  rfl

@[simp, grind =]
theorem staticControlC2_self (w : ℝ → ℝ) (t₀ : ℝ) : staticControlC2 w t₀ t₀ = 0 := by
  simp [staticControlC2_def]

/-- For $t_0 \le t$, the inhomogeneous integrating factor $c_2(t)$ is nonnegative. -/
theorem staticControlC2_nonneg (w : ℝ → ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ staticControlC2 w t₀ t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le

/-- Explicit variation-of-constants solution
$\Phi(t) = c_1(t)\bigl(x^0 + c_2(t) b\bigr)$ of the scalar inhomogeneous linear Cauchy problem
$\dot{\Phi}(t) = w(t)\Phi(t) + b$, $\Phi(t_0) = x^0$. -/
noncomputable def staticControlFlow (w : ℝ → ℝ) (t₀ x₀ b t : ℝ) : ℝ :=
  staticControlC1 w t₀ t * (x₀ + staticControlC2 w t₀ t * b)

/-- Unfolding equation for `staticControlFlow`. -/
theorem staticControlFlow_def (w : ℝ → ℝ) (t₀ x₀ b t : ℝ) :
    staticControlFlow w t₀ x₀ b t =
      staticControlC1 w t₀ t * (x₀ + staticControlC2 w t₀ t * b) := by
  rfl

@[simp, grind =]
theorem staticControlFlow_self (w : ℝ → ℝ) (t₀ x₀ b : ℝ) :
    staticControlFlow w t₀ x₀ b t₀ = x₀ := by
  simp [staticControlFlow_def]

/-! ### Differentiability on $[t_0, T]$ and strict positivity of $c_2(T)$ -/

private lemma hasDerivWithinAt_intervalIntegral_Icc {g : ℝ → ℝ} {t₀ T t : ℝ}
    (ht₀T : t₀ ≤ T) (hg : ContinuousOn g (Set.Icc t₀ T)) (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Set.Icc t₀ T) t := by
  let : Fact (t ∈ Set.Icc t₀ T) := ⟨ht⟩
  have ht₀ : t₀ ∈ Set.Icc t₀ T := Set.left_mem_Icc.mpr ht₀T
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hg.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hg t ht)

private lemma continuousOn_exp_neg_integral {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hw : ContinuousOn w (Set.Icc t₀ T)) :
    ContinuousOn (fun s ↦ Real.exp (-(∫ r in t₀..s, w r))) (Set.Icc t₀ T) := by
  have hint_cont : ContinuousOn (fun s ↦ ∫ r in t₀..s, w r) (Set.Icc t₀ T) :=
    HasDerivWithinAt.continuousOn fun s hs ↦ hasDerivWithinAt_intervalIntegral_Icc ht₀T hw hs
  exact (Real.continuous_exp.comp continuous_neg).comp_continuousOn hint_cont

/-- When $t_0 < T$ and $w$ is continuous on $[t_0, T]$, the inhomogeneous integrating factor
$c_2(T)$ is strictly positive. -/
theorem staticControlC2_pos {w : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hw : ContinuousOn w (Set.Icc t₀ T)) :
    0 < staticControlC2 w t₀ T := by
  rw [staticControlC2_def]
  exact intervalIntegral.integral_pos ht₀T (continuousOn_exp_neg_integral ht₀T.le hw)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨t₀, Set.left_mem_Icc.mpr ht₀T.le, Real.exp_pos _⟩

/-- When $t_0 < T$ and $w$ is continuous on $[t_0, T]$, the product $c_1(T) c_2(T)$ appearing in
the denominator of the static control law is strictly positive. -/
theorem staticControlC1_mul_staticControlC2_pos {w : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hw : ContinuousOn w (Set.Icc t₀ T)) :
    0 < staticControlC1 w t₀ T * staticControlC2 w t₀ T :=
  mul_pos (staticControlC1_pos w t₀ T) (staticControlC2_pos ht₀T hw)

/-- Derivative of $c_1$ within $[t_0, T]$ for $w$ continuous on $[t_0, T]$:
$\dot{c}_1(t) = w(t) c_1(t)$. -/
theorem hasDerivWithinAt_staticControlC1 {w : ℝ → ℝ} {t₀ T t : ℝ}
    (ht₀T : t₀ ≤ T) (hw : ContinuousOn w (Set.Icc t₀ T)) (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (staticControlC1 w t₀) (w t * staticControlC1 w t₀ t) (Set.Icc t₀ T) t := by
  have hd := (hasDerivWithinAt_intervalIntegral_Icc ht₀T hw ht).exp
  rw [← staticControlC1_def, mul_comm] at hd
  exact hd

private lemma hasDerivWithinAt_inv_staticControlC1 {w : ℝ → ℝ} {t₀ T t : ℝ}
    (ht₀T : t₀ ≤ T) (hw : ContinuousOn w (Set.Icc t₀ T)) (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (fun s ↦ (staticControlC1 w t₀ s)⁻¹)
      (-(w t * (staticControlC1 w t₀ t)⁻¹)) (Set.Icc t₀ T) t := by
  have hd := (hasDerivWithinAt_intervalIntegral_Icc ht₀T hw ht).fun_neg.exp
  have hfn : (fun s ↦ (staticControlC1 w t₀ s)⁻¹) =
      fun s ↦ Real.exp (-(∫ r in t₀..s, w r)) := by
    ext s
    exact inv_staticControlC1 w t₀ s
  rw [hfn]
  convert hd using 1
  rw [inv_staticControlC1]
  ring

/-- Derivative of $c_2$ within $[t_0, T]$ for $w$ continuous on $[t_0, T]$:
$\dot{c}_2(t) = c_1(t)^{-1}$. -/
theorem hasDerivWithinAt_staticControlC2 {w : ℝ → ℝ} {t₀ T t : ℝ}
    (ht₀T : t₀ ≤ T) (hw : ContinuousOn w (Set.Icc t₀ T)) (ht : t ∈ Set.Icc t₀ T) :
    HasDerivWithinAt (staticControlC2 w t₀) ((staticControlC1 w t₀ t)⁻¹) (Set.Icc t₀ T) t := by
  rw [inv_staticControlC1]
  exact hasDerivWithinAt_intervalIntegral_Icc ht₀T (continuousOn_exp_neg_integral ht₀T hw) ht

/-! ### Exact ODE solution and Cauchy uniqueness -/

/-- Predicate asserting that $\Phi$ solves the scalar static-control Cauchy problem
$\dot{\Phi}(t) = w(t)\Phi(t) + b$, $\Phi(t_0) = x^0$ on the compact time interval $[t_0, T]$. -/
def IsStaticControlFlowSolOn (w : ℝ → ℝ) (t₀ T x₀ b : ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt Φ (w t * Φ t + b) (Set.Icc t₀ T) t

/-- Unfolding equation for `IsStaticControlFlowSolOn`. -/
theorem isStaticControlFlowSolOn_def (w : ℝ → ℝ) (t₀ T x₀ b : ℝ) (Φ : ℝ → ℝ) :
    IsStaticControlFlowSolOn w t₀ T x₀ b Φ =
      (Φ t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt Φ (w t * Φ t + b) (Set.Icc t₀ T) t) := by
  rfl

@[simp, grind =]
theorem isStaticControlFlowSolOn_iff (w : ℝ → ℝ) (t₀ T x₀ b : ℝ) (Φ : ℝ → ℝ) :
    IsStaticControlFlowSolOn w t₀ T x₀ b Φ ↔
      Φ t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt Φ (w t * Φ t + b) (Set.Icc t₀ T) t :=
  Iff.rfl

/-- Predicate asserting that $\Phi$ solves the scalar static-control Cauchy problem
$\dot{\Phi}(t) = w(t)\Phi(t) + b$, $\Phi(t_0) = x^0$ on the entire real line $\mathbb{R}$. -/
def IsStaticControlFlowSol (w : ℝ → ℝ) (t₀ x₀ b : ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ t₀ = x₀ ∧ ∀ t, HasDerivAt Φ (w t * Φ t + b) t

/-- Unfolding equation for `IsStaticControlFlowSol`. -/
theorem isStaticControlFlowSol_def (w : ℝ → ℝ) (t₀ x₀ b : ℝ) (Φ : ℝ → ℝ) :
    IsStaticControlFlowSol w t₀ x₀ b Φ =
      (Φ t₀ = x₀ ∧ ∀ t, HasDerivAt Φ (w t * Φ t + b) t) := by
  rfl

@[simp, grind =]
theorem isStaticControlFlowSol_iff (w : ℝ → ℝ) (t₀ x₀ b : ℝ) (Φ : ℝ → ℝ) :
    IsStaticControlFlowSol w t₀ x₀ b Φ ↔
      Φ t₀ = x₀ ∧ ∀ t, HasDerivAt Φ (w t * Φ t + b) t :=
  Iff.rfl

/-- Every global solution of $\dot{\Phi}(t) = w(t)\Phi(t) + b$ with $\Phi(t_0) = x^0$ restricts to
a solution on $[t_0, T]$. -/
theorem IsStaticControlFlowSol.isStaticControlFlowSolOn {w : ℝ → ℝ} {t₀ x₀ b : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsStaticControlFlowSol w t₀ x₀ b Φ) (T : ℝ) :
    IsStaticControlFlowSolOn w t₀ T x₀ b Φ :=
  ⟨hΦ.1, fun t _ ↦ (hΦ.2 t).hasDerivWithinAt⟩

/-- For $t_0 \le T$ and $w$ continuous on $[t_0, T]$, the variation-of-constants formula
`staticControlFlow w t₀ x₀ b` solves the Cauchy problem $\dot{\Phi}(t) = w(t)\Phi(t) + b$,
$\Phi(t_0) = x^0$ on $[t_0, T]$. -/
theorem isStaticControlFlowSolOn_staticControlFlow {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hw : ContinuousOn w (Set.Icc t₀ T)) (x₀ b : ℝ) :
    IsStaticControlFlowSolOn w t₀ T x₀ b (staticControlFlow w t₀ x₀ b) := by
  refine ⟨staticControlFlow_self w t₀ x₀ b, fun t ht ↦ ?_⟩
  have hc1 := hasDerivWithinAt_staticControlC1 ht₀T hw ht
  have hc2 := ((hasDerivWithinAt_staticControlC2 ht₀T hw ht).mul_const b).const_add x₀
  have hmul := hc1.fun_mul hc2
  have hc1_ne : staticControlC1 w t₀ t ≠ 0 := staticControlC1_ne_zero w t₀ t
  convert! hmul using 1
  rw [staticControlFlow_def]
  field_simp [hc1_ne]

/-- Cauchy uniqueness on $[t_0, T]$: if $t_0 \le T$, $w$ is continuous on $[t_0, T]$, and $\Phi$
solves $\dot{\Phi}(t) = w(t)\Phi(t) + b$ on $[t_0, T]$ with $\Phi(t_0) = x^0$, then
$\Phi(t) = c_1(t)(x^0 + c_2(t) b)$ for all $t \in [t_0, T]$. -/
theorem eq_staticControlFlow_of_isStaticControlFlowSolOn {w : ℝ → ℝ} {t₀ T x₀ b : ℝ}
    {Φ : ℝ → ℝ} (ht₀T : t₀ ≤ T) (hw : ContinuousOn w (Set.Icc t₀ T))
    (hΦ : IsStaticControlFlowSolOn w t₀ T x₀ b Φ) :
    ∀ t ∈ Set.Icc t₀ T, Φ t = staticControlFlow w t₀ x₀ b t := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ (staticControlC1 w t₀ s)⁻¹ * Φ s - staticControlC2 w t₀ s * b
  have hg_deriv : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt g 0 (Set.Icc t₀ T) s := by
    intro s hs
    have h1 := (hasDerivWithinAt_inv_staticControlC1 ht₀T hw hs).fun_mul (hΦ.2 s hs)
    have h2 := (hasDerivWithinAt_staticControlC2 ht₀T hw hs).mul_const b
    convert h1.fun_sub h2 using 1
    ring
  have ht₀ : t₀ ∈ Set.Icc t₀ T := Set.left_mem_Icc.mpr ht₀T
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ)) hg_deriv
    (fun _ _ ↦ by simp) (convex_Icc t₀ T) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hg₀ : g t₀ = x₀ := by simp [g, hΦ.1]
  have hgt : (staticControlC1 w t₀ t)⁻¹ * Φ t = x₀ + staticControlC2 w t₀ t * b := by
    linarith [hnorm, hg₀]
  calc
    Φ t = staticControlC1 w t₀ t * ((staticControlC1 w t₀ t)⁻¹ * Φ t) := by
      rw [← mul_assoc, mul_inv_cancel₀ (staticControlC1_ne_zero w t₀ t), one_mul]
    _ = staticControlFlow w t₀ x₀ b t := by
      rw [hgt, staticControlFlow_def]

/-- When $w : \mathbb{R} \to \mathbb{R}$ is continuous everywhere, `staticControlFlow w t₀ x₀ b`
solves $\dot{\Phi}(t) = w(t)\Phi(t) + b$, $\Phi(t_0) = x^0$ on the entire real line $\mathbb{R}$. -/
theorem isStaticControlFlowSol_staticControlFlow {w : ℝ → ℝ} (hw : Continuous w)
    (t₀ x₀ b : ℝ) :
    IsStaticControlFlowSol w t₀ x₀ b (staticControlFlow w t₀ x₀ b) := by
  refine ⟨staticControlFlow_self w t₀ x₀ b, fun t ↦ ?_⟩
  have hint_w : ∀ u, HasDerivAt (fun s ↦ ∫ r in t₀..s, w r) (w u) u := fun u ↦
    (hw.integral_hasStrictDerivAt t₀ u).hasDerivAt
  have hc1 : HasDerivAt (staticControlC1 w t₀) (w t * staticControlC1 w t₀ t) t := by
    have hd := (hint_w t).exp
    rw [← staticControlC1_def, mul_comm] at hd
    exact hd
  have hdiff_int : Differentiable ℝ (fun s ↦ ∫ r in t₀..s, w r) := fun u ↦
    (hint_w u).differentiableAt
  have hcont_inv : Continuous (fun s ↦ Real.exp (-(∫ r in t₀..s, w r))) :=
    Real.continuous_exp.comp hdiff_int.continuous.neg
  have hc2 : HasDerivAt (staticControlC2 w t₀) ((staticControlC1 w t₀ t)⁻¹) t := by
    rw [inv_staticControlC1]
    exact (hcont_inv.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hmul := hc1.fun_mul ((hc2.mul_const b).const_add x₀)
  have hc1_ne : staticControlC1 w t₀ t ≠ 0 := staticControlC1_ne_zero w t₀ t
  convert! hmul using 1
  rw [staticControlFlow_def]
  field_simp [hc1_ne]

/-- Global Cauchy uniqueness on $\mathbb{R}$: when $w$ is continuous everywhere, any global
solution $\Phi$ of $\dot{\Phi}(t) = w(t)\Phi(t) + b$ with $\Phi(t_0) = x^0$ equals
`staticControlFlow w t₀ x₀ b` at every $t \in \mathbb{R}$. -/
theorem eq_staticControlFlow_of_isStaticControlFlowSol {w : ℝ → ℝ} (hw : Continuous w)
    {t₀ x₀ b : ℝ} {Φ : ℝ → ℝ} (hΦ : IsStaticControlFlowSol w t₀ x₀ b Φ) (t : ℝ) :
    Φ t = staticControlFlow w t₀ x₀ b t := by
  have hint_w : ∀ u, HasDerivAt (fun s ↦ ∫ r in t₀..s, w r) (w u) u := fun u ↦
    (hw.integral_hasStrictDerivAt t₀ u).hasDerivAt
  have hdiff_int : Differentiable ℝ (fun s ↦ ∫ r in t₀..s, w r) := fun u ↦
    (hint_w u).differentiableAt
  have hcont_inv : Continuous (fun s ↦ Real.exp (-(∫ r in t₀..s, w r))) :=
    Real.continuous_exp.comp hdiff_int.continuous.neg
  let g : ℝ → ℝ := fun s ↦ (staticControlC1 w t₀ s)⁻¹ * Φ s - staticControlC2 w t₀ s * b
  have hg_deriv : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hinv : HasDerivAt (fun u ↦ (staticControlC1 w t₀ u)⁻¹)
        (-(w s * (staticControlC1 w t₀ s)⁻¹)) s := by
      have hd := (hint_w s).fun_neg.exp
      have hfn : (fun u ↦ (staticControlC1 w t₀ u)⁻¹) =
          fun u ↦ Real.exp (-(∫ r in t₀..u, w r)) := by
        ext u
        exact inv_staticControlC1 w t₀ u
      rw [hfn]
      convert hd using 1
      rw [inv_staticControlC1]
      ring
    have hc2 : HasDerivAt (staticControlC2 w t₀) ((staticControlC1 w t₀ s)⁻¹) s := by
      rw [inv_staticControlC1]
      exact (hcont_inv.integral_hasStrictDerivAt t₀ s).hasDerivAt
    convert (hinv.fun_mul (hΦ.2 s)).fun_sub (hc2.mul_const b) using 1
    ring
  have hconst : g t = g t₀ := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t t₀
  have hg₀ : g t₀ = x₀ := by simp [g, hΦ.1]
  have hgt : (staticControlC1 w t₀ t)⁻¹ * Φ t = x₀ + staticControlC2 w t₀ t * b := by
    linarith [hconst, hg₀]
  calc
    Φ t = staticControlC1 w t₀ t * ((staticControlC1 w t₀ t)⁻¹ * Φ t) := by
      rw [← mul_assoc, mul_inv_cancel₀ (staticControlC1_ne_zero w t₀ t), one_mul]
    _ = staticControlFlow w t₀ x₀ b t := by
      rw [hgt, staticControlFlow_def]

/-! ### Explicit static control steering law and terminal decay -/

/-- Explicit constant-in-time control bias
$$b(x^0, y) = \frac{y - x^0 c_1(T)}{c_1(T) c_2(T)}$$
steering the characteristic flow from $\Phi(t_0) = x^0$ to the target state $\Phi(T) = y$. -/
noncomputable def staticControlBias (w : ℝ → ℝ) (t₀ T x₀ y : ℝ) : ℝ :=
  (y - x₀ * staticControlC1 w t₀ T) / (staticControlC1 w t₀ T * staticControlC2 w t₀ T)

/-- Unfolding equation for `staticControlBias`. -/
theorem staticControlBias_def (w : ℝ → ℝ) (t₀ T x₀ y : ℝ) :
    staticControlBias w t₀ T x₀ y =
      (y - x₀ * staticControlC1 w t₀ T) /
        (staticControlC1 w t₀ T * staticControlC2 w t₀ T) := by
  rfl

@[simp, grind =]
theorem staticControlBias_zero_right (w : ℝ → ℝ) (t₀ T x₀ : ℝ) :
    staticControlBias w t₀ T x₀ 0 = -x₀ / staticControlC2 w t₀ T := by
  rw [staticControlBias_def, zero_sub,
    show -(x₀ * staticControlC1 w t₀ T) = staticControlC1 w t₀ T * (-x₀) by ring,
    mul_div_mul_left (-x₀) _ (staticControlC1_ne_zero w t₀ T), neg_div]

/-- For $t_0 < T$ and $w$ continuous on $[t_0, T]$, choosing the constant control bias
`staticControlBias w t₀ T x₀ y` steers the flow exactly to $\Phi(T) = y$. -/
theorem staticControlFlow_staticControlBias_terminal {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T)) (x₀ y : ℝ) :
    staticControlFlow w t₀ x₀ (staticControlBias w t₀ T x₀ y) T = y := by
  have hc12 : staticControlC1 w t₀ T * staticControlC2 w t₀ T ≠ 0 :=
    (staticControlC1_mul_staticControlC2_pos ht₀T hw).ne'
  rw [staticControlFlow_def, staticControlBias_def, mul_add, ← mul_assoc,
    mul_div_cancel₀ _ hc12]
  ring

/-- For $t_0 < T$ and $w$ continuous on $[t_0, T]$, a constant control bias $b \in \mathbb{R}$
steers `staticControlFlow w t₀ x₀ b` to $y$ at time $T$ if and only if
$b = \mathrm{staticControlBias}\,w\,t_0\,T\,x^0\,y$. -/
theorem staticControlFlow_eq_target_iff_eq_staticControlBias {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T)) (x₀ y b : ℝ) :
    staticControlFlow w t₀ x₀ b T = y ↔ b = staticControlBias w t₀ T x₀ y := by
  have hc12 : staticControlC1 w t₀ T * staticControlC2 w t₀ T ≠ 0 :=
    (staticControlC1_mul_staticControlC2_pos ht₀T hw).ne'
  rw [staticControlFlow_def, staticControlBias_def]
  constructor
  · intro h
    apply eq_div_of_mul_eq hc12
    linarith
  · rintro rfl
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc12]
    ring

/-- Any solution $\Phi$ of the Cauchy problem $\dot{\Phi}(t) = w(t)\Phi(t) + b$, $\Phi(t_0) = x^0$
on $[t_0, T]$ ($t_0 < T$, $w$ continuous on $[t_0, T]$) satisfies $\Phi(T) = y$ if and only if
$b = \mathrm{staticControlBias}\,w\,t_0\,T\,x^0\,y$. -/
theorem isStaticControlFlowSolOn_terminal_eq_iff {w : ℝ → ℝ} {t₀ T x₀ y b : ℝ} {Φ : ℝ → ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T))
    (hΦ : IsStaticControlFlowSolOn w t₀ T x₀ b Φ) :
    Φ T = y ↔ b = staticControlBias w t₀ T x₀ y := by
  rw [eq_staticControlFlow_of_isStaticControlFlowSolOn ht₀T.le hw hΦ T
    (Set.right_mem_Icc.mpr ht₀T.le)]
  exact staticControlFlow_eq_target_iff_eq_staticControlBias ht₀T hw x₀ y b

/-- Existence and uniqueness of the constant control bias $b \in \mathbb{R}$ steering the
characteristic flow from $(t_0, x^0)$ to $(T, y)$ for $t_0 < T$ and $w$ continuous on $[t_0, T]$. -/
theorem existsUnique_staticControlBias {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T)) (x₀ y : ℝ) :
    ∃! b : ℝ, staticControlFlow w t₀ x₀ b T = y :=
  ⟨staticControlBias w t₀ T x₀ y,
    staticControlFlow_staticControlBias_terminal ht₀T hw x₀ y,
    fun b hb ↦ (staticControlFlow_eq_target_iff_eq_staticControlBias ht₀T hw x₀ y b).mp hb⟩

/-- Terminal decay property $|\Phi(t) - y| \to 0$ as $t \to T$ within $[t_0, T]$ under the static
control bias `staticControlBias w t₀ T x₀ y`. -/
theorem tendsto_abs_staticControlFlow_sub_target {w : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T)) (x₀ y : ℝ) :
    Filter.Tendsto
      (fun t ↦ |staticControlFlow w t₀ x₀ (staticControlBias w t₀ T x₀ y) t - y|)
      (nhdsWithin T (Set.Icc t₀ T)) (nhds 0) := by
  let b := staticControlBias w t₀ T x₀ y
  have hsol := isStaticControlFlowSolOn_staticControlFlow ht₀T.le hw x₀ b
  have hcont : ContinuousOn (staticControlFlow w t₀ x₀ b) (Set.Icc t₀ T) :=
    HasDerivWithinAt.continuousOn hsol.2
  have htend : Filter.Tendsto (staticControlFlow w t₀ x₀ b)
      (nhdsWithin T (Set.Icc t₀ T)) (nhds y) := by
    simpa only [b, staticControlFlow_staticControlBias_terminal ht₀T hw x₀ y] using
      (hcont T (Set.right_mem_Icc.mpr ht₀T.le)).tendsto
  simpa only [b, sub_self, abs_zero] using (htend.sub (tendsto_const_nhds (x := y))).abs

/-! ### Closed-form weight scenarios (Cases (1) and (2)) -/

private lemma staticControlFlow_of_integral_eq {w F : ℝ → ℝ} {t₀ t : ℝ}
    (hF : ∀ s ∈ Set.uIcc t₀ t, ∫ r in t₀..s, w r = F s - F t₀) (x₀ b : ℝ) :
    staticControlFlow w t₀ x₀ b t =
      x₀ * Real.exp (F t - F t₀) +
        b * Real.exp (F t) * ∫ s in t₀..t, Real.exp (-F s) := by
  have hc1 : staticControlC1 w t₀ t = Real.exp (F t - F t₀) := by
    rw [staticControlC1_def, hF t Set.right_mem_uIcc]
  have hc2 : staticControlC2 w t₀ t = Real.exp (F t₀) * ∫ s in t₀..t, Real.exp (-F s) := by
    rw [staticControlC2_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hF s hs, neg_sub, sub_eq_add_neg, Real.exp_add]
  have hexp_split : Real.exp (F t - F t₀) = Real.exp (F t) * Real.exp (-F t₀) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_cancel : Real.exp (-F t₀) * Real.exp (F t₀) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    staticControlFlow w t₀ x₀ b t
      = (Real.exp (F t) * Real.exp (-F t₀)) *
          (x₀ + (Real.exp (F t₀) * ∫ s in t₀..t, Real.exp (-F s)) * b) := by
        rw [staticControlFlow_def, hc1, hc2, hexp_split]
    _ = x₀ * (Real.exp (F t) * Real.exp (-F t₀)) +
          b * Real.exp (F t) * (Real.exp (-F t₀) * Real.exp (F t₀)) *
            ∫ s in t₀..t, Real.exp (-F s) := by ring
    _ = x₀ * Real.exp (F t - F t₀) +
          b * Real.exp (F t) * ∫ s in t₀..t, Real.exp (-F s) := by
        rw [hexp_cancel, mul_one, ← hexp_split]

/-- **Case (1)** (natural exponents): closed-form characteristic trajectory for power-law weights
$w(t) = \omega t^\alpha$ with $\alpha \in \mathbb{N}$ and arbitrary $t_0, t \in \mathbb{R}$. -/
theorem staticControlFlow_power_nat (ω : ℝ) (α : ℕ) (t₀ x₀ b t : ℝ) :
    staticControlFlow (fun s ↦ ω * s ^ α) t₀ x₀ b t =
      x₀ * Real.exp (ω / (α + 1 : ℝ) * (t ^ (α + 1) - t₀ ^ (α + 1))) +
        b * Real.exp (ω / (α + 1 : ℝ) * t ^ (α + 1)) *
          ∫ s in t₀..t, Real.exp (-(ω / (α + 1 : ℝ) * s ^ (α + 1))) := by
  have hα1 : (α + 1 : ℝ) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun s ↦ ω / (α + 1 : ℝ) * s ^ (α + 1)
  have hderiv : ∀ s, HasDerivAt F (ω * s ^ α) s := by
    intro s
    have hd := (hasDerivAt_pow (α + 1) s).const_mul (ω / (α + 1 : ℝ))
    convert hd using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp [hα1]
  have hint : ∀ s ∈ Set.uIcc t₀ t, ∫ r in t₀..s, ω * r ^ α = F s - F t₀ := by
    intro s _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      ((continuous_const.mul (continuous_pow α)).intervalIntegrable t₀ s)
  simpa only [F, mul_sub] using staticControlFlow_of_integral_eq hint x₀ b

/-- **Case (1)** (real exponents): closed-form characteristic trajectory for power-law weights
$w(t) = \omega t^\alpha$ with real exponent $\alpha > -1$ on nonnegative times $0 \le t_0$,
$0 \le t$. -/
theorem staticControlFlow_power_rpow (ω : ℝ) {α t₀ t : ℝ}
    (hα : -1 < α) (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) (x₀ b : ℝ) :
    staticControlFlow (fun s ↦ ω * s ^ α) t₀ x₀ b t =
      x₀ * Real.exp (ω / (α + 1) * (t ^ (α + 1) - t₀ ^ (α + 1))) +
        b * Real.exp (ω / (α + 1) * t ^ (α + 1)) *
          ∫ s in t₀..t, Real.exp (-(ω / (α + 1) * s ^ (α + 1))) := by
  have hα_pos : 0 < α + 1 := by linarith
  have hα_ne : α + 1 ≠ 0 := hα_pos.ne'
  let P : ℝ → ℝ := fun s ↦ s ^ (α + 1) / (α + 1)
  have hP_cont : Continuous P :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le).div_const (α + 1)
  have hP_deriv : ∀ r, 0 < r → HasDerivAt P (r ^ α) r := by
    intro r hr
    have hd := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hr.ne')).div_const (α + 1)
    convert hd using 1
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα_ne]
  have hrpow_int : ∀ s ∈ Set.uIcc t₀ t, ∫ r in t₀..s, ω * r ^ α =
      ω / (α + 1) * s ^ (α + 1) - ω / (α + 1) * t₀ ^ (α + 1) := by
    intro s hs
    have hs_nonneg : 0 ≤ s := le_trans (le_min ht₀ ht) hs.1
    have hpos_Ioo : ∀ r ∈ Set.Ioo (min t₀ s) (max t₀ s), 0 < r := fun r hr ↦
      lt_of_le_of_lt (le_min ht₀ hs_nonneg) hr.1
    have hint_rpow : IntervalIntegrable (fun r ↦ r ^ α) MeasureTheory.volume t₀ s :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg hP_cont.continuousOn
        (fun r hr ↦ hP_deriv r (hpos_Ioo r hr))
        (fun r hr ↦ Real.rpow_nonneg (hpos_Ioo r hr).le α)
    have hval : ∫ r in t₀..s, r ^ α = P s - P t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right hP_cont.continuousOn
        (fun r hr ↦ (hP_deriv r (hpos_Ioo r hr)).hasDerivWithinAt) hint_rpow
    rw [intervalIntegral.integral_const_mul, hval]
    dsimp [P]
    ring
  simpa only [mul_sub] using staticControlFlow_of_integral_eq hrpow_int x₀ b

/-- Closed-form homogeneous integrating factor $c_1(t) = e^{\omega(t - t_0)}$ for a constant weight
$w(t) = \omega$. -/
theorem staticControlC1_const (ω t₀ t : ℝ) :
    staticControlC1 (fun _ ↦ ω) t₀ t = Real.exp (ω * (t - t₀)) := by
  simp [staticControlC1_def, mul_comm]

/-- Closed-form inhomogeneous integrating factor
$c_2(t) = \frac{1 - e^{-\omega(t - t_0)}}{\omega}$ for a nonzero constant weight
$w(t) = \omega \neq 0$. -/
theorem staticControlC2_const {ω : ℝ} (hω : ω ≠ 0) (t₀ t : ℝ) :
    staticControlC2 (fun _ ↦ ω) t₀ t = (1 - Real.exp (-(ω * (t - t₀)))) / ω := by
  rw [staticControlC2_def]
  have hcongr : (fun s ↦ Real.exp (-(∫ _ in t₀..s, ω))) =
      fun s ↦ Real.exp (-(ω * (s - t₀))) := by
    ext s
    simp [mul_comm]
  rw [hcongr]
  let G : ℝ → ℝ := fun s ↦ -Real.exp (-(ω * (s - t₀))) / ω
  have hG_deriv : ∀ s, HasDerivAt G (Real.exp (-(ω * (s - t₀)))) s := by
    intro s
    have lin : HasDerivAt (fun u ↦ -(ω * (u - t₀))) (-ω) s := by
      convert! (((hasDerivAt_id' s).sub_const t₀).const_mul ω).fun_neg using 1
      ring
    convert! lin.exp.fun_neg.div_const ω using 1
    field_simp [hω]
  have hcont : Continuous (fun s ↦ Real.exp (-(ω * (s - t₀)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
    (hcont.intervalIntegrable t₀ t)]
  dsimp [G]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Elementary closed-form trajectory for constant weights $w(t) = \omega \neq 0$
(Case (1) with $\alpha = 0$):
$$\Phi(t) = x^0 e^{\omega(t - t_0)} + \frac{b}{\omega}\bigl(e^{\omega(t - t_0)} - 1\bigr).$$ -/
theorem staticControlFlow_const {ω : ℝ} (hω : ω ≠ 0) (t₀ x₀ b t : ℝ) :
    staticControlFlow (fun _ ↦ ω) t₀ x₀ b t =
      x₀ * Real.exp (ω * (t - t₀)) + b / ω * (Real.exp (ω * (t - t₀)) - 1) := by
  rw [staticControlFlow_def, staticControlC1_const, staticControlC2_const hω]
  have hexp : Real.exp (ω * (t - t₀)) * Real.exp (-(ω * (t - t₀))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (ω * (t - t₀)) * (x₀ + (1 - Real.exp (-(ω * (t - t₀)))) / ω * b)
      = x₀ * Real.exp (ω * (t - t₀)) +
          b / ω * (Real.exp (ω * (t - t₀)) -
            Real.exp (ω * (t - t₀)) * Real.exp (-(ω * (t - t₀)))) := by ring
    _ = x₀ * Real.exp (ω * (t - t₀)) + b / ω * (Real.exp (ω * (t - t₀)) - 1) := by
      rw [hexp]

/-- **Case (2)**: closed-form characteristic trajectory for exponential weights
$w(t) = \omega e^{\alpha t}$ with $\alpha \neq 0$ and arbitrary $t_0, t \in \mathbb{R}$. -/
theorem staticControlFlow_exp (ω : ℝ) {α : ℝ} (hα : α ≠ 0) (t₀ x₀ b t : ℝ) :
    staticControlFlow (fun s ↦ ω * Real.exp (α * s)) t₀ x₀ b t =
      x₀ * Real.exp (ω / α * (Real.exp (α * t) - Real.exp (α * t₀))) +
        b * Real.exp (ω / α * Real.exp (α * t)) *
          ∫ s in t₀..t, Real.exp (-(ω / α * Real.exp (α * s))) := by
  let F : ℝ → ℝ := fun s ↦ ω / α * Real.exp (α * s)
  have hderiv : ∀ s, HasDerivAt F (ω * Real.exp (α * s)) s := by
    intro s
    have hlin : HasDerivAt (fun u ↦ α * u) α s := by
      convert! (hasDerivAt_id' s).const_mul α using 1
      ring
    convert! hlin.exp.const_mul (ω / α) using 1
    field_simp [hα]
  have hcont : Continuous (fun s ↦ ω * Real.exp (α * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint : ∀ s ∈ Set.uIcc t₀ t, ∫ r in t₀..s, ω * Real.exp (α * r) = F s - F t₀ := by
    intro s _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hcont.intervalIntegrable t₀ s)
  simpa only [F, mul_sub] using staticControlFlow_of_integral_eq hint x₀ b

/-! ### Nonnegativity, strict decay to zero, and Figure 1 benchmark instantiation -/

/-- When $t_0 < T$, $w$ is continuous on $[t_0, T]$, and $x^0 \ge 0$, the static-control trajectory
steering $(t_0, x^0)$ to the zero target $(T, 0)$ remains nonnegative on all of $[t_0, T]$. -/
theorem staticControlFlow_staticControlBias_zero_nonneg {w : ℝ → ℝ} {t₀ T x₀ : ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T)) (hx₀ : 0 ≤ x₀) :
    ∀ t ∈ Set.Icc t₀ T, 0 ≤ staticControlFlow w t₀ x₀ (staticControlBias w t₀ T x₀ 0) t := by
  intro t ht
  have hcont := continuousOn_exp_neg_integral ht₀T.le hw
  have ht₀_mem : t₀ ∈ Set.Icc t₀ T := Set.left_mem_Icc.mpr ht₀T.le
  have hT_mem : T ∈ Set.Icc t₀ T := Set.right_mem_Icc.mpr ht₀T.le
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(∫ r in t₀..s, w r)))
      MeasureTheory.volume t₀ t :=
    (hcont.mono (Set.uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ Real.exp (-(∫ r in t₀..s, w r)))
      MeasureTheory.volume t T :=
    (hcont.mono (Set.uIcc_subset_Icc ht hT_mem)).intervalIntegrable
  have hadj : staticControlC2 w t₀ t + ∫ s in t..T, Real.exp (-(∫ r in t₀..s, w r)) =
      staticControlC2 w t₀ T := by
    rw [staticControlC2_def, staticControlC2_def]
    exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hrem_nonneg : 0 ≤ staticControlC2 w t₀ T - staticControlC2 w t₀ t := by
    rw [← hadj, add_sub_cancel_left]
    exact intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ (Real.exp_pos _).le
  have hc2_pos : 0 < staticControlC2 w t₀ T := staticControlC2_pos ht₀T hw
  rw [staticControlFlow_def, staticControlBias_zero_right]
  have hinner : x₀ + staticControlC2 w t₀ t * (-x₀ / staticControlC2 w t₀ T) =
      x₀ * (staticControlC2 w t₀ T - staticControlC2 w t₀ t) / staticControlC2 w t₀ T := by
    field_simp [hc2_pos.ne']
    ring
  rw [hinner]
  exact mul_nonneg (staticControlC1_pos w t₀ t).le
    (div_nonneg (mul_nonneg hx₀ hrem_nonneg) hc2_pos.le)

/-- When $t_0 < T$, $w$ is continuous and nonpositive on $[t_0, T]$, and $x^0 > 0$, the
static-control trajectory steering $(t_0, x^0)$ to $(T, 0)$ is strictly decreasing on $[t_0, T]$. -/
theorem strictAntiOn_staticControlFlow_staticControlBias_zero {w : ℝ → ℝ} {t₀ T x₀ : ℝ}
    (ht₀T : t₀ < T) (hw : ContinuousOn w (Set.Icc t₀ T))
    (hw_nonpos : ∀ t ∈ Set.Icc t₀ T, w t ≤ 0) (hx₀ : 0 < x₀) :
    StrictAntiOn (staticControlFlow w t₀ x₀ (staticControlBias w t₀ T x₀ 0)) (Set.Icc t₀ T) := by
  let b := staticControlBias w t₀ T x₀ 0
  let Φ := staticControlFlow w t₀ x₀ b
  have hsol := isStaticControlFlowSolOn_staticControlFlow ht₀T.le hw x₀ b
  have hb_neg : b < 0 := by
    dsimp [b]
    rw [staticControlBias_zero_right]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hx₀) (staticControlC2_pos ht₀T hw)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₀ T)
    (HasDerivWithinAt.continuousOn hsol.2)
    (fun t ht ↦ (hsol.2 t (interior_subset ht)).mono interior_subset) ?_
  intro t ht
  have ht_mem : t ∈ Set.Icc t₀ T := interior_subset ht
  have hΦ_nonneg : 0 ≤ Φ t :=
    staticControlFlow_staticControlBias_zero_nonneg ht₀T hw hx₀.le t ht_mem
  have hwΦ_nonpos : w t * Φ t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hw_nonpos t ht_mem) hΦ_nonneg
  linarith

/-- Weight configuration for Figure 1 curve (a): Case (1) with $\omega = -3$ and $\alpha = 0$,
giving the constant weight $w(t) = -3$. -/
def figure1WeightA : ℝ → ℝ := fun _ ↦ -3

/-- Unfolding equation for `figure1WeightA`. -/
theorem figure1WeightA_def : figure1WeightA = fun _ ↦ -3 := by
  rfl

@[simp, grind =]
theorem figure1WeightA_apply (t : ℝ) : figure1WeightA t = -3 := by
  rfl

/-- Curve (a) coincides with the power-law weight $w(t) = -3 t^0$ (Case (1), $\alpha = 0$). -/
theorem figure1WeightA_eq_power_zero : figure1WeightA = fun t ↦ -3 * t ^ (0 : ℕ) := by
  ext t
  simp [figure1WeightA]

/-- Weight configuration for Figure 1 curve (b): Case (1) with $\omega = -3$ and $\alpha = 4$,
giving $w(t) = -3 t^4$. -/
def figure1WeightB : ℝ → ℝ := fun t ↦ -3 * t ^ 4

/-- Unfolding equation for `figure1WeightB`. -/
theorem figure1WeightB_def : figure1WeightB = fun t ↦ -3 * t ^ 4 := by
  rfl

@[simp, grind =]
theorem figure1WeightB_apply (t : ℝ) : figure1WeightB t = -3 * t ^ 4 := by
  rfl

/-- Weight configuration for Figure 1 curve (c): Case (2) with $\omega = -3$ and $\alpha = 4$,
giving $w(t) = -3 e^{4t}$. -/
noncomputable def figure1WeightC : ℝ → ℝ := fun t ↦ -3 * Real.exp (4 * t)

/-- Unfolding equation for `figure1WeightC`. -/
theorem figure1WeightC_def : figure1WeightC = fun t ↦ -3 * Real.exp (4 * t) := by
  rfl

@[simp, grind =]
theorem figure1WeightC_apply (t : ℝ) : figure1WeightC t = -3 * Real.exp (4 * t) := by
  rfl

/-- Static control bias for Figure 1 curve (a) ($t_0 = 0$, $T = 1$, $x^0 = 2$, $y = 0$). -/
noncomputable def figure1BiasA : ℝ := staticControlBias figure1WeightA 0 1 2 0

/-- Unfolding equation for `figure1BiasA`. -/
theorem figure1BiasA_def : figure1BiasA = staticControlBias figure1WeightA 0 1 2 0 := by
  rfl

/-- Static control bias for Figure 1 curve (b) ($t_0 = 0$, $T = 1$, $x^0 = 2$, $y = 0$). -/
noncomputable def figure1BiasB : ℝ := staticControlBias figure1WeightB 0 1 2 0

/-- Unfolding equation for `figure1BiasB`. -/
theorem figure1BiasB_def : figure1BiasB = staticControlBias figure1WeightB 0 1 2 0 := by
  rfl

/-- Static control bias for Figure 1 curve (c) ($t_0 = 0$, $T = 1$, $x^0 = 2$, $y = 0$). -/
noncomputable def figure1BiasC : ℝ := staticControlBias figure1WeightC 0 1 2 0

/-- Unfolding equation for `figure1BiasC`. -/
theorem figure1BiasC_def : figure1BiasC = staticControlBias figure1WeightC 0 1 2 0 := by
  rfl

/-- Characteristic trajectory for Figure 1 curve (a) ($w(t) = -3$, $x^0 = 2$, $y = 0$). -/
noncomputable def figure1FlowA : ℝ → ℝ := staticControlFlow figure1WeightA 0 2 figure1BiasA

/-- Unfolding equation for `figure1FlowA`. -/
theorem figure1FlowA_def : figure1FlowA = staticControlFlow figure1WeightA 0 2 figure1BiasA := by
  rfl

@[simp, grind =]
theorem figure1FlowA_apply (t : ℝ) :
    figure1FlowA t = staticControlFlow figure1WeightA 0 2 figure1BiasA t := by
  rfl

/-- Characteristic trajectory for Figure 1 curve (b) ($w(t) = -3 t^4$, $x^0 = 2$, $y = 0$). -/
noncomputable def figure1FlowB : ℝ → ℝ := staticControlFlow figure1WeightB 0 2 figure1BiasB

/-- Unfolding equation for `figure1FlowB`. -/
theorem figure1FlowB_def : figure1FlowB = staticControlFlow figure1WeightB 0 2 figure1BiasB := by
  rfl

@[simp, grind =]
theorem figure1FlowB_apply (t : ℝ) :
    figure1FlowB t = staticControlFlow figure1WeightB 0 2 figure1BiasB t := by
  rfl

/-- Characteristic trajectory for Figure 1 curve (c) ($w(t) = -3 e^{4t}$, $x^0 = 2$, $y = 0$). -/
noncomputable def figure1FlowC : ℝ → ℝ := staticControlFlow figure1WeightC 0 2 figure1BiasC

/-- Unfolding equation for `figure1FlowC`. -/
theorem figure1FlowC_def : figure1FlowC = staticControlFlow figure1WeightC 0 2 figure1BiasC := by
  rfl

@[simp, grind =]
theorem figure1FlowC_apply (t : ℝ) :
    figure1FlowC t = staticControlFlow figure1WeightC 0 2 figure1BiasC t := by
  rfl

private lemma staticControl_benchmark_package {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (hw_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≤ 0) :
    let b := staticControlBias w 0 1 2 0
    let Φ := staticControlFlow w 0 2 b
    IsStaticControlFlowSolOn w 0 1 2 b Φ ∧
      Φ 0 = 2 ∧
      Φ 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Φ t) ∧
      StrictAntiOn Φ (Set.Icc 0 1) := by
  refine ⟨isStaticControlFlowSolOn_staticControlFlow zero_le_one hw 2 _,
    staticControlFlow_self w 0 2 _,
    staticControlFlow_staticControlBias_terminal zero_lt_one hw 2 0,
    staticControlFlow_staticControlBias_zero_nonneg zero_lt_one hw (by norm_num),
    strictAntiOn_staticControlFlow_staticControlBias_zero zero_lt_one hw hw_nonpos (by norm_num)⟩

/-- Concrete Figure 1 benchmark theorem (`t₀ = 0`, `T = 1`, `x₀ = 2`, `y = 0`, `ω = -3`):
all three weight configurations — curve (a) $w(t) = -3$, curve (b) $w(t) = -3 t^4$, and curve (c)
$w(t) = -3 e^{4t}$ — yield solutions of $\dot{\Phi}(t) = w(t)\Phi(t) + b$ on $[0, 1]$ that start
at $\Phi(0) = 2$, remain nonnegative and strictly decreasing on $[0, 1]$, and reach the target
state $\Phi(1) = 0$ at $T = 1$. -/
theorem figure1_staticControl_benchmark :
    (IsStaticControlFlowSolOn figure1WeightA 0 1 2 figure1BiasA figure1FlowA ∧
      figure1FlowA 0 = 2 ∧
      figure1FlowA 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ figure1FlowA t) ∧
      StrictAntiOn figure1FlowA (Set.Icc 0 1)) ∧
    (IsStaticControlFlowSolOn figure1WeightB 0 1 2 figure1BiasB figure1FlowB ∧
      figure1FlowB 0 = 2 ∧
      figure1FlowB 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ figure1FlowB t) ∧
      StrictAntiOn figure1FlowB (Set.Icc 0 1)) ∧
    (IsStaticControlFlowSolOn figure1WeightC 0 1 2 figure1BiasC figure1FlowC ∧
      figure1FlowC 0 = 2 ∧
      figure1FlowC 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ figure1FlowC t) ∧
      StrictAntiOn figure1FlowC (Set.Icc 0 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact staticControl_benchmark_package continuousOn_const fun _ _ ↦ by norm_num [figure1WeightA]
  · refine staticControl_benchmark_package
      (continuous_const.mul (continuous_pow 4)).continuousOn fun t _ ↦ ?_
    simp only [figure1WeightB_apply]
    nlinarith [sq_nonneg (t ^ 2)]
  · refine staticControl_benchmark_package
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn fun t _ ↦ ?_
    simp only [figure1WeightC_apply]
    linarith [Real.exp_pos (4 * t)]

end Papers.arxiv_2403_08690.Dynamics

end
