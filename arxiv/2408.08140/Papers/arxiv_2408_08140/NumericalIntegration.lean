module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamical behaviors of the
   special fractional-order Chen-Lee system", arXiv:2408.08140,
   https://arxiv.org/abs/2408.08140v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08140.ChenLeeSystem
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Numerical Integration of the Special Fractional-Order Chen–Lee System

Formalizes Section 5 ("Numerical integration of the special fractional system (15)", lines 395–520
of `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`) for
Mihai Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"*,
`arXiv:2408.08140`:

1. **Weighted Riemann integral and tempered El-Nabulsi fractional integral**: defines
   `weightedRiemannIntegral`, the exponentially tempered kernel `elNabulsiKernel`, and the
   El-Nabulsi fractional integral `elNabulsiIntegral`, and proves that at zero damping $\rho = 0$
   it reduces to the left-sided Riemann–Liouville fractional integral
   (`elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral`).
2. **Weighted Volterra equations and Caputo–Volterra equivalence**: defines
   `IsWeightedVolterraSolOn` and the shifted classical Caputo initial value problem
   `IsShiftedCaputoClassicalSolOn` anchored at $t_0$, proves their equivalence at $\rho = 0$
   (`isShiftedCaputoClassicalSolOn_iff_isWeightedVolterraSolOn_zero`) as well as the
   finite-dimensional locally Lipschitz Volterra-to-classical upgrade
   (`IsWeightedVolterraSolOn.exists_eqOn_isShiftedCaputoClassicalSolOn_zero`), and defines the
   controlled special Chen–Lee vector field `controlledSystemVec`.
3. **First fractional Euler scheme and numerical simulation**: defines
   `firstFractionalEulerStep`, `firstFractionalEulerIter`, and the tempered Chen–Lee Euler
   iteration `elNabulsiEulerIter`, proves its componentwise recurrences
   (`elNabulsiEulerIter_succ_zero`, `elNabulsiEulerIter_succ_one`,
   `elNabulsiEulerIter_succ_two`), and evaluates the initial state and first iteration step
   (`example3_step_zero`, `example3_step_one`) for the parameter regime near $e_1 = (0, 1, 0)$.

## Main declarations

- `Papers.arxiv_2408_08140.weightedRiemannIntegral`,
  `Papers.arxiv_2408_08140.elNabulsiKernel`,
  `Papers.arxiv_2408_08140.elNabulsiIntegral`,
  `Papers.arxiv_2408_08140.elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral`: weighted Riemann
  integral, exponentially tempered fractional kernel, and Riemann–Liouville reduction at
  $\rho = 0$.
- `Papers.arxiv_2408_08140.IsWeightedVolterraSolOn`,
  `Papers.arxiv_2408_08140.IsShiftedCaputoClassicalSolOn`,
  `Papers.arxiv_2408_08140.isShiftedCaputoClassicalSolOn_iff_isWeightedVolterraSolOn_zero`,
  `Papers.arxiv_2408_08140.IsWeightedVolterraSolOn.exists_eqOn_isShiftedCaputoClassicalSolOn_zero`,
  `Papers.arxiv_2408_08140.controlledSystemVec`: Volterra integral formulation, Caputo–Volterra
  equivalence on $[t_0, \tau]$ at $\rho = 0$, and controlled special Chen–Lee vector field.
- `Papers.arxiv_2408_08140.firstFractionalEulerStep`,
  `Papers.arxiv_2408_08140.firstFractionalEulerIter`,
  `Papers.arxiv_2408_08140.elNabulsiEulerIter`,
  `Papers.arxiv_2408_08140.elNabulsiEulerIter_succ_zero`,
  `Papers.arxiv_2408_08140.elNabulsiEulerIter_succ_one`,
  `Papers.arxiv_2408_08140.elNabulsiEulerIter_succ_two`,
  `Papers.arxiv_2408_08140.example3_step_zero`,
  `Papers.arxiv_2408_08140.example3_step_one`: first fractional Euler discretization and
  explicit evaluation for the numerical simulation parameters.

## Source correspondence

* `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`
  (Section 5):
  - Equations `(16)`–`(17)` and Remark 2: `Papers.arxiv_2408_08140.weightedRiemannIntegral`,
    `Papers.arxiv_2408_08140.elNabulsiKernel`, `Papers.arxiv_2408_08140.elNabulsiIntegral`,
    `Papers.arxiv_2408_08140.elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral`.
  - Equations `(18)` and `(20)`–`(22)`: `Papers.arxiv_2408_08140.IsWeightedVolterraSolOn`,
    `Papers.arxiv_2408_08140.IsShiftedCaputoClassicalSolOn`,
    `Papers.arxiv_2408_08140.isShiftedCaputoClassicalSolOn_iff_isWeightedVolterraSolOn_zero`,
    `IsWeightedVolterraSolOn.exists_eqOn_isShiftedCaputoClassicalSolOn_zero` (in
    `Papers.arxiv_2408_08140`),
    `Papers.arxiv_2408_08140.controlledSystemVec`.
  - Equations `(23)`–`(24)`: `Papers.arxiv_2408_08140.firstFractionalEulerStep`,
    `Papers.arxiv_2408_08140.firstFractionalEulerIter`,
    `Papers.arxiv_2408_08140.elNabulsiEulerIter`,
    `Papers.arxiv_2408_08140.elNabulsiEulerIter_zero`,
    `Papers.arxiv_2408_08140.elNabulsiEulerIter_succ_zero`,
    `Papers.arxiv_2408_08140.elNabulsiEulerIter_succ_one`,
    `Papers.arxiv_2408_08140.elNabulsiEulerIter_succ_two`.
  - Example 3: `Papers.arxiv_2408_08140.example3_step_zero`,
    `Papers.arxiv_2408_08140.example3_step_one`.

## Formalization Notes

* Section 5 in `arXiv:2408.08140v1` (lines 457–463) states equivalence between the classical
  Caputo IVP `(20)` and the Volterra integral equation `(21)` using the tempered kernel $g_t^q$.
  Exact equivalence with the standard Caputo derivative $D_{t_0^+}^q$ holds at zero damping
  $\rho = 0$ (Remark 2), formalized in
  `isShiftedCaputoClassicalSolOn_iff_isWeightedVolterraSolOn_zero` and
  `IsWeightedVolterraSolOn.exists_eqOn_isShiftedCaputoClassicalSolOn_zero`.
* Equations `(20)` and `(24)` in `arXiv:2408.08140v1` (lines 455 and 488–497) omit the target
  equilibrium shift $-m$ (`- x_e^2`) from `(15)` (even though `(24)` and Example 3 initialize at
  $x(0) = x_e + \varepsilon$ around $e_1 = (0, 1, 0)$), and `(24)` misprints
  $\varepsilon^{-\rho(t-j)}$ in place of the exponential factor $e^{-\rho(t-j)}$ from `(16)`–`(17)`.
  The formalization uses `controlledSystemVec` with the shift $k(x^2 - m)$ from `(15)`
  (recovering `(20)` at $m = 0$) and `Real.exp (-ρ * (t - j))` from `elNabulsiKernel`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2408_08140

/-! ### 1. Weighted Riemann Integral and Tempered El-Nabulsi Fractional Integral -/

section TemperedIntegral

/-- Weighted Riemann integral of $f : \mathbb{R} \to E$ on $(t_0, t)$ with respect to a kernel
$g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
$${}_{t_0} I_{t, g} f(t) = \int_{(t_0, t)} g(t, s)\,f(s)\,\mathrm{d}s.$$ -/
@[expose] noncomputable def weightedRiemannIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → ℝ → ℝ) (t₀ : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in Set.Ioo t₀ t, g t s • f s

/-- Definitional unfolding of `weightedRiemannIntegral`. -/
lemma weightedRiemannIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → ℝ) (t₀ : ℝ) (f : ℝ → E) (t : ℝ) :
    weightedRiemannIntegral g t₀ f t = ∫ s in Set.Ioo t₀ t, g t s • f s := rfl

/-- Whenever $t \le t_0$, `weightedRiemannIntegral g t₀ f t = 0`. -/
@[grind =] theorem weightedRiemannIntegral_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → ℝ → ℝ) {t₀ t : ℝ} (h : t ≤ t₀) (f : ℝ → E) :
    weightedRiemannIntegral g t₀ f t = 0 := by
  rw [weightedRiemannIntegral_def, Set.Ioo_eq_empty_of_le h, MeasureTheory.setIntegral_empty]

/-- At the basepoint $t = t_0$, `weightedRiemannIntegral g t₀ f t₀ = 0`. -/
@[simp, grind =] theorem weightedRiemannIntegral_same {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → ℝ → ℝ) (t₀ : ℝ) (f : ℝ → E) :
    weightedRiemannIntegral g t₀ f t₀ = 0 :=
  weightedRiemannIntegral_of_le g le_rfl f

/-- `weightedRiemannIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem weightedRiemannIntegral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → ℝ → ℝ) (t₀ t : ℝ) :
    weightedRiemannIntegral g t₀ (0 : ℝ → E) t = 0 := by
  simp [weightedRiemannIntegral_def]

/-- Exponentially tempered (El-Nabulsi) fractional kernel of order $q$ and damping $\rho$:
$$g_t^q(s) = \frac{1}{\Gamma(q)}(t - s)^{q - 1} e^{-\rho(t - s)}.$$ -/
@[expose] noncomputable def elNabulsiKernel (q ρ t s : ℝ) : ℝ :=
  (1 / Real.Gamma q) * (t - s) ^ (q - 1) * Real.exp (-ρ * (t - s))

/-- Definitional unfolding of `elNabulsiKernel`. -/
lemma elNabulsiKernel_def (q ρ t s : ℝ) :
    elNabulsiKernel q ρ t s =
      (1 / Real.Gamma q) * (t - s) ^ (q - 1) * Real.exp (-ρ * (t - s)) := rfl

/-- At zero damping $\rho = 0$, `elNabulsiKernel q 0 t s` reduces to the Riemann–Liouville
kernel $(t - s)^{q - 1} / \Gamma(q)$. -/
@[simp, grind =] theorem elNabulsiKernel_zero_damping (q t s : ℝ) :
    elNabulsiKernel q 0 t s = (t - s) ^ (q - 1) / Real.Gamma q := by
  simp [elNabulsiKernel_def, div_eq_mul_inv, mul_comm]

/-- Exponentially tempered (El-Nabulsi) fractional integral of order $q$ and damping $\rho$
anchored at $t_0$:
$${}_{t_0} I_t^q f(t) = \frac{1}{\Gamma(q)} \int_{(t_0, t)} (t - s)^{q - 1} e^{-\rho(t - s)}
f(s)\,\mathrm{d}s.$$ -/
@[expose] noncomputable def elNabulsiIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q ρ t₀ : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  weightedRiemannIntegral (elNabulsiKernel q ρ) t₀ f t

/-- Definitional unfolding of `elNabulsiIntegral`. -/
lemma elNabulsiIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q ρ t₀ : ℝ) (f : ℝ → E) (t : ℝ) :
    elNabulsiIntegral q ρ t₀ f t = weightedRiemannIntegral (elNabulsiKernel q ρ) t₀ f t := rfl

/-- At zero damping $\rho = 0$, the exponentially tempered fractional integral
`elNabulsiIntegral q 0 t₀ f t` coincides with the left-sided Riemann–Liouville fractional
integral `MeasureTheory.riemannLiouvilleIntegral q t₀ f t` for all $q, t_0, t \in \mathbb{R}$
and $f : \mathbb{R} \to E$. -/
@[simp, grind =] theorem elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q t₀ : ℝ) (f : ℝ → E) (t : ℝ) :
    elNabulsiIntegral q 0 t₀ f t = MeasureTheory.riemannLiouvilleIntegral q t₀ f t := by
  rw [elNabulsiIntegral_def, weightedRiemannIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp [elNabulsiKernel_zero_damping]

end TemperedIntegral

/-! ### 2. Volterra Integral Equations and Caputo–Volterra Equivalence at $\rho = 0$ -/

section VolterraEquivalence

/-- A function $x : \mathbb{R} \to E$ solves the weighted Volterra integral equation
$$x(t) = x(t_0) + {}_{t_0} I_{t, g} \varphi(\cdot, x(\cdot))(t)$$
on $[t_0, \tau]$ if $x$ is continuous on $[t_0, \tau]$ and satisfies the integral equation at
every $t \in [t_0, \tau]$. -/
def IsWeightedVolterraSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → ℝ) (φ : ℝ → E → E) (t₀ τ : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Set.Icc t₀ τ) ∧
    ∀ t ∈ Set.Icc t₀ τ, x t = x t₀ + weightedRiemannIntegral g t₀ (fun s ↦ φ s (x s)) t

/-- Unfolding equivalence for `IsWeightedVolterraSolOn`. -/
@[grind =] theorem isWeightedVolterraSolOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ → ℝ} {φ : ℝ → E → E} {t₀ τ : ℝ} {x : ℝ → E} :
    IsWeightedVolterraSolOn g φ t₀ τ x ↔
      ContinuousOn x (Set.Icc t₀ τ) ∧
        ∀ t ∈ Set.Icc t₀ τ,
          x t = x t₀ + weightedRiemannIntegral g t₀ (fun s ↦ φ s (x s)) t :=
  Iff.rfl

/-- A function $x : \mathbb{R} \to E$ is a classical Caputo solution anchored at $t_0$ on
$[t_0, \tau]$ for order $q$, vector field $f : E \to E$, and initial value $x_0 \in E$ if $x$
is continuous on $[t_0, \tau]$, $x(t_0) = x_0$, $x$ is differentiable on $(t_0, \tau]$ with
$(1 - q)$-Riemann–Liouville integrable derivative, and $({}^C D_{t_0^+}^q x)(t) = f(x(t))$ for
all $t \in (t_0, \tau]$. -/
def IsShiftedCaputoClassicalSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : E → E) (x₀ : E) (t₀ τ : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Set.Icc t₀ τ) ∧ x t₀ = x₀ ∧
    (∀ t ∈ Set.Ioc t₀ τ, DifferentiableAt ℝ x t) ∧
    (∀ t ∈ Set.Ioc t₀ τ, MeasureTheory.RiemannLiouvilleIntegrable (1 - q) t₀ (deriv x) t) ∧
    (∀ t ∈ Set.Ioc t₀ τ, MeasureTheory.caputoDeriv q t₀ x t = f (x t))

/-- Unfolding equivalence for `IsShiftedCaputoClassicalSolOn`. -/
@[grind =] theorem isShiftedCaputoClassicalSolOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} {f : E → E} {x₀ : E} {t₀ τ : ℝ} {x : ℝ → E} :
    IsShiftedCaputoClassicalSolOn q f x₀ t₀ τ x ↔
      ContinuousOn x (Set.Icc t₀ τ) ∧ x t₀ = x₀ ∧
        (∀ t ∈ Set.Ioc t₀ τ, DifferentiableAt ℝ x t) ∧
        (∀ t ∈ Set.Ioc t₀ τ, MeasureTheory.RiemannLiouvilleIntegrable (1 - q) t₀ (deriv x) t) ∧
        (∀ t ∈ Set.Ioc t₀ τ, MeasureTheory.caputoDeriv q t₀ x t = f (x t)) :=
  Iff.rfl

private lemma riemannLiouvilleIntegral_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α t₀ : ℝ) (g : ℝ → E) (u : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α t₀ g (t₀ + u) =
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun v ↦ g (t₀ + v)) u := by
  have h := MeasureTheory.riemannLiouvilleIntegral_comp_sub_right
    α 0 t₀ (fun v ↦ g (t₀ + v)) u
  simpa [add_comm u t₀] using h

private lemma deriv_shift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ τ : ℝ} {x : ℝ → E}
    (hxdiff : ∀ t ∈ Set.Ioc t₀ τ, DifferentiableAt ℝ x t)
    {u : ℝ} (hu : u ∈ Set.Ioc 0 (τ - t₀)) :
    deriv (fun v ↦ x (t₀ + v)) u = deriv x (t₀ + u) := by
  have hmem : t₀ + u ∈ Set.Ioc t₀ τ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcomp := (hxdiff (t₀ + u) hmem).hasDerivAt.scomp u ((hasDerivAt_id u).const_add t₀)
  simpa [Function.comp_def] using hcomp.deriv

private lemma caputoDeriv_shift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q t₀ τ : ℝ} {x : ℝ → E}
    (hxdiff : ∀ t ∈ Set.Ioc t₀ τ, DifferentiableAt ℝ x t)
    {u : ℝ} (hu : u ∈ Set.Ioc 0 (τ - t₀)) :
    MeasureTheory.caputoDeriv q 0 (fun v ↦ x (t₀ + v)) u =
      MeasureTheory.caputoDeriv q t₀ x (t₀ + u) := by
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
    riemannLiouvilleIntegral_shift]
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun v hv ↦ ?_
  exact deriv_shift_eq hxdiff ⟨hv.1, hv.2.le.trans hu.2⟩

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b r : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Set.Icc a b)) (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (fun y ↦ ∫ s in Set.Ioo a y, g s) (g r) r := by
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hmem : ∀ s, clamp s ∈ Set.Icc a b := fun s ↦
    ⟨le_max_left _ _, max_le (hr.1.le.trans hr.2.le) (min_le_left _ _)⟩
  have hgext_cont : Continuous (fun s ↦ g (clamp s)) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hgext_eq : ∀ s ∈ Set.Icc a b, g (clamp s) = g s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hderiv : HasDerivAt (fun y ↦ ∫ s in a..y, g (clamp s)) (g (clamp r)) r :=
    intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable a r)
      hgext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgext_cont.continuousAt
  rw [hgext_eq r (Set.Ioo_subset_Icc_self hr)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    (hgext_eq s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩).symm

/-- Equivalence on $[t_0, \tau]$ between the classical Caputo initial value problem anchored at
$t_0$ and the weighted Volterra integral equation at zero damping $\rho = 0$, for $0 < q < 1$,
continuous vector field $f : E \to E$, and continuously differentiable trajectories on
$[t_0, \tau]$ in a real Banach space $E$. -/
theorem isShiftedCaputoClassicalSolOn_iff_isWeightedVolterraSolOn_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q t₀ τ : ℝ} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hq0 : 0 < q) (hq1 : q < 1) (ht₀τ : t₀ ≤ τ) (hf : Continuous f)
    (hxdiff : ∀ t ∈ Set.Ioc t₀ τ, DifferentiableAt ℝ x t)
    (hxderiv : ContinuousOn (deriv x) (Set.Icc t₀ τ)) :
    IsShiftedCaputoClassicalSolOn q f x₀ t₀ τ x ↔
      x t₀ = x₀ ∧ IsWeightedVolterraSolOn (elNabulsiKernel q 0) (fun _ v ↦ f v) t₀ τ x := by
  let y : ℝ → E := fun v ↦ x (t₀ + v)
  have hy_rl : ∀ u ∈ Set.Ioc 0 (τ - t₀),
      MeasureTheory.RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) u := by
    intro u hu
    have hcont_shift : ContinuousOn (fun v ↦ deriv x (t₀ + v)) (Set.Icc 0 u) :=
      hxderiv.comp (continuous_const.add continuous_id).continuousOn fun v hv ↦
        ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
    have hint := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable
      (by linarith : 0 < 1 - q) hcont_shift
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint ⊢
    refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
    rw [deriv_shift_eq hxdiff ⟨hv.1, hv.2.le.trans hu.2⟩]
  constructor
  · intro hx
    have hy_cont : ContinuousOn y (Set.Icc 0 (τ - t₀)) :=
      hx.1.comp (continuous_const.add continuous_id).continuousOn fun v hv ↦
        ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hy_class : IsCaputoClassicalSolOn q f x₀ (τ - t₀) y := by
      rw [isCaputoClassicalSolOn_iff]
      refine ⟨hy_cont, by simpa [y] using hx.2.1, fun u hu ↦ ?_, hy_rl, fun u hu ↦ ?_⟩
      · have hmem : t₀ + u ∈ Set.Ioc t₀ τ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact (hx.2.2.1 (t₀ + u) hmem).comp u ((differentiableAt_id).const_add t₀)
      · rw [caputoDeriv_shift_eq hx.2.2.1 hu]
        exact hx.2.2.2.2 (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hy_vol := hy_class.isCaputoVolterraSolOn hq0 hq1 (hf.comp_continuousOn hy_cont)
    refine ⟨hx.2.1, hx.1, fun t ht ↦ ?_⟩
    have htu : t - t₀ ∈ Set.Icc 0 (τ - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hxt : x t = y (t - t₀) := by simp [y]
    rw [hxt, (isCaputoVolterraSolOn_iff.mp hy_vol).2 (t - t₀) htu, ← hx.2.1]
    congr 1
    have hshift_rl := riemannLiouvilleIntegral_shift q t₀ (fun s ↦ f (x s)) (t - t₀)
    rw [add_sub_cancel] at hshift_rl
    rw [← hshift_rl, ← elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral, elNabulsiIntegral_def]
  · rintro ⟨hx_init, hx_vol⟩
    refine ⟨hx_vol.1, hx_init, hxdiff, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith : 0 < 1 - q)
        (hxderiv.mono (Set.Icc_subset_Icc_right ht.2))
    · have ht₀τ_lt : t₀ < τ := ht.1.trans_le ht.2
      have hy_cont : ContinuousOn y (Set.Icc 0 (τ - t₀)) :=
        hx_vol.1.comp (continuous_const.add continuous_id).continuousOn fun v hv ↦
          ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hy_diff : ∀ u ∈ Set.Ioc 0 (τ - t₀), DifferentiableAt ℝ y u := fun u hu ↦
        (hxdiff (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).comp u
          ((differentiableAt_id).const_add t₀)
      have hcap_inv :=
        PaperLib.MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc
          hq0 hq1 hy_cont hy_diff hy_rl
      let g₁ : ℝ → E := MeasureTheory.caputoDeriv q t₀ x
      let g₂ : ℝ → E := fun s ↦ f (x s)
      have hg₁_eq : g₁ = MeasureTheory.riemannLiouvilleIntegral (1 - q) t₀ (deriv x) :=
        funext (MeasureTheory.caputoDeriv_def q t₀ x)
      have hg₁_cont : ContinuousOn g₁ (Set.Icc t₀ τ) := by
        rw [hg₁_eq]
        exact MeasureTheory.continuousOn_riemannLiouvilleIntegral
          (by linarith : 0 < 1 - q) ht₀τ hxderiv
      have hg₂_cont : ContinuousOn g₂ (Set.Icc t₀ τ) := hf.comp_continuousOn hx_vol.1
      have hrl_eq : ∀ s ∈ Set.Icc t₀ τ,
          MeasureTheory.riemannLiouvilleIntegral q t₀ g₁ s =
            MeasureTheory.riemannLiouvilleIntegral q t₀ g₂ s := by
        intro s hs
        have hsu : s - t₀ ∈ Set.Icc 0 (τ - t₀) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h1 : MeasureTheory.riemannLiouvilleIntegral q t₀ g₁ s = x s - x t₀ := by
          have hsh := riemannLiouvilleIntegral_shift q t₀ g₁ (s - t₀)
          rw [add_sub_cancel t₀ s] at hsh
          have hcongr : MeasureTheory.riemannLiouvilleIntegral q 0 (fun v ↦ g₁ (t₀ + v)) (s - t₀) =
              MeasureTheory.riemannLiouvilleIntegral q 0 (MeasureTheory.caputoDeriv q 0 y)
                (s - t₀) :=
            MeasureTheory.riemannLiouvilleIntegral_congr fun v hv ↦
              (caputoDeriv_shift_eq hxdiff ⟨hv.1, hv.2.le.trans hsu.2⟩).symm
          rw [hsh, hcongr, hcap_inv (s - t₀) hsu]
          simp [y]
        have h2 : MeasureTheory.riemannLiouvilleIntegral q t₀ g₂ s = x s - x t₀ := by
          have hvs := hx_vol.2 s hs
          rw [← elNabulsiIntegral_def, elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral] at hvs
          exact eq_sub_of_add_eq' hvs.symm
        rw [h1, h2]
      have hint_eq : ∀ s ∈ Set.Icc t₀ τ,
          (∫ r in Set.Ioo t₀ s, g₁ r) = ∫ r in Set.Ioo t₀ s, g₂ r := by
        intro s hs
        have hcongr :
            MeasureTheory.riemannLiouvilleIntegral (1 - q) t₀
                (MeasureTheory.riemannLiouvilleIntegral q t₀ g₁) s =
              MeasureTheory.riemannLiouvilleIntegral (1 - q) t₀
                (MeasureTheory.riemannLiouvilleIntegral q t₀ g₂) s :=
          MeasureTheory.riemannLiouvilleIntegral_congr fun r hr ↦
            hrl_eq r ⟨hr.1.le, hr.2.le.trans hs.2⟩
        rw [MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
              (by linarith : 0 < 1 - q) hq0 hg₁_cont hs,
            MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
              (by linarith : 0 < 1 - q) hq0 hg₂_cont hs,
            sub_add_cancel, MeasureTheory.riemannLiouvilleIntegral_one,
            MeasureTheory.riemannLiouvilleIntegral_one] at hcongr
        exact hcongr
      have heq_Ioo : Set.EqOn g₁ g₂ (Set.Ioo t₀ τ) := by
        intro r hr
        have hev : (fun s ↦ ∫ u in Set.Ioo t₀ s, g₁ u) =ᶠ[𝓝 r]
            fun s ↦ ∫ u in Set.Ioo t₀ s, g₂ u := by
          filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
          exact hint_eq s hs
        have hd1 :=
          (hasDerivAt_setIntegral_Ioo_of_continuousOn hg₁_cont hr).congr_of_eventuallyEq hev.symm
        have hd2 := hasDerivAt_setIntegral_Ioo_of_continuousOn hg₂_cont hr
        exact hd1.unique hd2
      have hclos : Set.Icc t₀ τ ⊆ closure (Set.Ioo t₀ τ) := by
        rw [closure_Ioo ht₀τ_lt.ne]
      exact heq_Ioo.of_subset_closure hg₁_cont hg₂_cont Set.Ioo_subset_Icc_self hclos
        ⟨ht.1.le, ht.2⟩

/-- **Finite-dimensional shifted Volterra-to-classical upgrade at $\rho = 0$**: on a
finite-dimensional real normed space $E$, every weighted Volterra solution `x` on $[t_0, \tau]$
($t_0 < \tau$, $0 < q < 1$, $\rho = 0$) with $x(t_0) = x_0$ remaining in a set $D$ on which $f$
is Lipschitz admits a trajectory `x'` agreeing with `x` on $[t_0, \tau]$ that is a shifted
classical differentiable Caputo solution (`IsShiftedCaputoClassicalSolOn`) on $(t_0, \tau]$. -/
theorem IsWeightedVolterraSolOn.exists_eqOn_isShiftedCaputoClassicalSolOn_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {q t₀ τ L : ℝ} {f : E → E} {x₀ : E} {D : Set E} {x : ℝ → E}
    (hq0 : 0 < q) (hq1 : q < 1) (ht₀τ : t₀ < τ)
    (hLip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hx : IsWeightedVolterraSolOn (elNabulsiKernel q 0) (fun _ v ↦ f v) t₀ τ x)
    (hx0 : x t₀ = x₀) (hxD : ∀ t ∈ Set.Icc t₀ τ, x t ∈ D) :
    ∃ x' : ℝ → E, Set.EqOn x' x (Set.Icc t₀ τ) ∧
      IsShiftedCaputoClassicalSolOn q f x₀ t₀ τ x' := by
  let T : ℝ := τ - t₀
  have hT : 0 < T := sub_pos.mpr ht₀τ
  let y : ℝ → E := fun u ↦ x (t₀ + u)
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    hx.1.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hy_vol : IsCaputoVolterraSolOn q f x₀ T y := by
    rw [isCaputoVolterraSolOn_iff]
    refine ⟨hy_cont, fun u hu ↦ ?_⟩
    have hmem : t₀ + u ∈ Set.Icc t₀ τ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have heq := hx.2 (t₀ + u) hmem
    rw [hx0, ← elNabulsiIntegral_def, elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral,
      riemannLiouvilleIntegral_shift] at heq
    exact heq
  have hyD : ∀ u ∈ Set.Icc 0 T, y u ∈ D := fun u hu ↦
    hxD (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨y', hy'_eq, hy'_class⟩ :=
    hy_vol.exists_eqOn_isCaputoClassicalSolOn hq0 hq1 hT hLip hyD
  rw [isCaputoClassicalSolOn_iff] at hy'_class
  let x' : ℝ → E := fun t ↦ y' (t - t₀)
  have hx'_eq : Set.EqOn x' x (Set.Icc t₀ τ) := fun t ht ↦ by
    have htu : t - t₀ ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [x']
    rw [hy'_eq htu]
    simp [y]
  have hx'_cont : ContinuousOn x' (Set.Icc t₀ τ) :=
    hy'_class.1.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx'_init : x' t₀ = x₀ := by
    dsimp only [x']
    rw [sub_self, hy'_class.2.1]
  have hx'_diff : ∀ t ∈ Set.Ioc t₀ τ, DifferentiableAt ℝ x' t := fun t ht ↦
    (hy'_class.2.2.1 (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t
      ((differentiableAt_id).sub_const t₀)
  have hderiv_eq : ∀ u : ℝ, u ∈ Set.Ioc 0 T → deriv x' (t₀ + u) = deriv y' u := by
    intro u hu
    have hdy' : HasDerivAt y' (deriv y' u) (id (t₀ + u) - t₀) := by
      simpa using (hy'_class.2.2.1 u hu).hasDerivAt
    have hcomp := hdy'.scomp (t₀ + u) ((hasDerivAt_id (t₀ + u)).sub_const t₀)
    simpa [x', Function.comp_def] using hcomp.deriv
  refine ⟨x', hx'_eq, hx'_cont, hx'_init, hx'_diff, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htu : t - t₀ ∈ Set.Ioc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrl := hy'_class.2.2.2.1 (t - t₀) htu
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl ⊢
    have hemb : MeasureTheory.MeasurePreserving (fun u : ℝ ↦ t₀ + u)
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_add_left MeasureTheory.volume t₀
    have himg : (fun u : ℝ ↦ t₀ + u) ⁻¹' Set.Ioo t₀ t = Set.Ioo 0 (t - t₀) := by
      ext u; simp [sub_eq_add_neg, add_comm]
    refine (hemb.integrableOn_comp_preimage
      (MeasurableEquiv.addLeft t₀).measurableEmbedding (s := Set.Ioo t₀ t)).mp ?_
    rw [himg]
    refine hrl.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hu' : u ∈ Set.Ioc 0 T := ⟨hu.1, hu.2.le.trans htu.2⟩
    have hsub : t - (t₀ + u) = (t - t₀) - u := by ring
    simp [hsub, hderiv_eq u hu']
  · have htu : t - t₀ ∈ Set.Ioc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcap_sh : MeasureTheory.caputoDeriv q t₀ x' t =
        MeasureTheory.caputoDeriv q 0 y' (t - t₀) := by
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
      have hsh := riemannLiouvilleIntegral_shift (1 - q) t₀ (deriv x') (t - t₀)
      rw [add_sub_cancel] at hsh
      rw [hsh]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      exact hderiv_eq u ⟨hu.1, hu.2.le.trans htu.2⟩
    rw [hcap_sh, hy'_class.2.2.2.2 (t - t₀) htu]

end VolterraEquivalence

/-! ### 3. Controlled Vector Field, First Fractional Euler Scheme, and Numerical Simulation -/

section FractionalEuler

/-- Vector field of the special fractional-order Chen–Lee system with linear feedback control
$u_2(x) = k(x^2 - m)$ at the equilibrium state $e_2^m = (0, m, 0)$:
$$F(x^1, x^2, x^3) = \bigl(-x^2 x^3 + a x^1,\; x^1 x^3 + k(x^2 - m),\;
\tfrac{1}{3} x^1 x^2 - c x^3\bigr).$$ -/
noncomputable def controlledSystemVec (a c k m : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  specialChenLeeVec a c x + ![0, k * (x 1 - m), 0]

/-- First component of `controlledSystemVec`. -/
@[simp, grind =] theorem controlledSystemVec_zero (a c k m : ℝ) (x : Fin 3 → ℝ) :
    controlledSystemVec a c k m x 0 = -x 1 * x 2 + a * x 0 := by
  simp [controlledSystemVec]

/-- Second component of `controlledSystemVec`. -/
@[simp, grind =] theorem controlledSystemVec_one (a c k m : ℝ) (x : Fin 3 → ℝ) :
    controlledSystemVec a c k m x 1 = x 0 * x 2 + k * (x 1 - m) := by
  simp [controlledSystemVec]

/-- Third component of `controlledSystemVec`. -/
@[simp, grind =] theorem controlledSystemVec_two (a c k m : ℝ) (x : Fin 3 → ℝ) :
    controlledSystemVec a c k m x 2 = (1 / 3) * x 0 * x 1 - c * x 2 := by
  simp [controlledSystemVec]

/-- Specialization of `controlledSystemVec` at $m = 0$ (around the origin equilibrium
$e_0 = (0, 0, 0)$). -/
@[simp, grind =] theorem controlledSystemVec_zero_eq (a c k : ℝ) (x : Fin 3 → ℝ) :
    controlledSystemVec a c k 0 x =
      ![-x 1 * x 2 + a * x 0, x 0 * x 2 + k * x 1, (1 / 3) * x 0 * x 1 - c * x 2] := by
  ext i
  fin_cases i <;> simp

/-- Every equilibrium state $e_2^m = (0, m, 0)$ vanishes under `controlledSystemVec a c k m`. -/
@[simp, grind =] theorem controlledSystemVec_equilibrium (a c k m : ℝ) :
    controlledSystemVec a c k m (specialChenLeeEquilibrium m) = 0 := by
  have he0 : specialChenLeeEquilibrium m 0 = 0 := rfl
  have he1 : specialChenLeeEquilibrium m 1 = m := rfl
  have he2 : specialChenLeeEquilibrium m 2 = 0 := rfl
  ext i
  fin_cases i
  · change controlledSystemVec a c k m (specialChenLeeEquilibrium m) 0 = 0
    simp [controlledSystemVec_zero, he0, he1, he2]
  · change controlledSystemVec a c k m (specialChenLeeEquilibrium m) 1 = 0
    simp [controlledSystemVec_one, he0, he1, he2]
  · change controlledSystemVec a c k m (specialChenLeeEquilibrium m) 2 = 0
    simp [controlledSystemVec_two, he0, he1, he2]

/-- One step of the first fractional Euler scheme with kernel $g$, vector field $F$, step size
$h$, evaluation time $t$, and step index $j \in \mathbb{N}$:
$$x(j + 1) = x(j) + h\,g_t(j)\,F(x(j)).$$ -/
@[expose] noncomputable def firstFractionalEulerStep (g : ℝ → ℝ → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h t : ℝ) (j : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x + (h * g t j) • F x

/-- Definitional unfolding of `firstFractionalEulerStep`. -/
lemma firstFractionalEulerStep_def (g : ℝ → ℝ → ℝ) (F : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h t : ℝ) (j : ℕ) (x : Fin 3 → ℝ) :
    firstFractionalEulerStep g F h t j x = x + (h * g t j) • F x := rfl

/-- Sequence of iterates $j \mapsto x(j)$ produced by the first fractional Euler scheme
starting from `xInit` at $j = 0$. -/
@[expose] noncomputable def firstFractionalEulerIter (g : ℝ → ℝ → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h t : ℝ) (xInit : Fin 3 → ℝ) : ℕ → (Fin 3 → ℝ)
  | 0 => xInit
  | j + 1 => firstFractionalEulerStep g F h t j (firstFractionalEulerIter g F h t xInit j)

/-- Base step $j = 0$ of `firstFractionalEulerIter`. -/
@[simp, grind =] theorem firstFractionalEulerIter_zero (g : ℝ → ℝ → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h t : ℝ) (xInit : Fin 3 → ℝ) :
    firstFractionalEulerIter g F h t xInit 0 = xInit := rfl

/-- Inductive step $j \mapsto j + 1$ of `firstFractionalEulerIter`. -/
@[simp, grind =] theorem firstFractionalEulerIter_succ (g : ℝ → ℝ → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h t : ℝ) (xInit : Fin 3 → ℝ) (j : ℕ) :
    firstFractionalEulerIter g F h t xInit (j + 1) =
      firstFractionalEulerStep g F h t j (firstFractionalEulerIter g F h t xInit j) := rfl

/-- Fractional Euler iteration for the controlled special Chen–Lee system near the equilibrium
$e_2^m = (0, m, 0)$ with exponentially tempered kernel `elNabulsiKernel q ρ`, step size $h$,
evaluation time $t$, and initial perturbation $(\varepsilon, \varepsilon, \varepsilon)$ at
$t_0 = 0$. -/
@[expose] noncomputable def elNabulsiEulerIter (q ρ a c k m h t ε : ℝ) : ℕ → (Fin 3 → ℝ) :=
  firstFractionalEulerIter (elNabulsiKernel q ρ) (controlledSystemVec a c k m) h t
    (specialChenLeeEquilibrium m + ![ε, ε, ε])

/-- Initial state $x(0) = e_2^m + (\varepsilon, \varepsilon, \varepsilon)$ of
`elNabulsiEulerIter`. -/
@[simp, grind =] theorem elNabulsiEulerIter_zero (q ρ a c k m h t ε : ℝ) :
    elNabulsiEulerIter q ρ a c k m h t ε 0 = specialChenLeeEquilibrium m + ![ε, ε, ε] := rfl

/-- First-component recurrence of `elNabulsiEulerIter`. -/
theorem elNabulsiEulerIter_succ_zero (q ρ a c k m h t ε : ℝ) (j : ℕ) :
    let x := elNabulsiEulerIter q ρ a c k m h t ε
    x (j + 1) 0 = x j 0 + h * (1 / Real.Gamma q) * (t - j) ^ (q - 1) *
      Real.exp (-ρ * (t - j)) * (-x j 1 * x j 2 + a * x j 0) := by
  simp only [elNabulsiEulerIter, firstFractionalEulerIter_succ,
    firstFractionalEulerStep_def, elNabulsiKernel_def, controlledSystemVec_zero,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Second-component recurrence of `elNabulsiEulerIter`. -/
theorem elNabulsiEulerIter_succ_one (q ρ a c k m h t ε : ℝ) (j : ℕ) :
    let x := elNabulsiEulerIter q ρ a c k m h t ε
    x (j + 1) 1 = x j 1 + h * (1 / Real.Gamma q) * (t - j) ^ (q - 1) *
      Real.exp (-ρ * (t - j)) * (x j 0 * x j 2 + k * (x j 1 - m)) := by
  simp only [elNabulsiEulerIter, firstFractionalEulerIter_succ,
    firstFractionalEulerStep_def, elNabulsiKernel_def, controlledSystemVec_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Third-component recurrence of `elNabulsiEulerIter`. -/
theorem elNabulsiEulerIter_succ_two (q ρ a c k m h t ε : ℝ) (j : ℕ) :
    let x := elNabulsiEulerIter q ρ a c k m h t ε
    x (j + 1) 2 = x j 2 + h * (1 / Real.Gamma q) * (t - j) ^ (q - 1) *
      Real.exp (-ρ * (t - j)) * ((1 / 3) * x j 0 * x j 1 - c * x j 2) := by
  simp only [elNabulsiEulerIter, firstFractionalEulerIter_succ,
    firstFractionalEulerStep_def, elNabulsiKernel_def, controlledSystemVec_two,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Initial state $x(0) = (0.01, 1.01, 0.01)$ for the numerical simulation of the controlled
special Chen–Lee system near $e_1 = (0, 1, 0)$ with parameters $a = -2$, $c = 1$, $k = -0.8$,
$\rho = 0.01$, $h = 0.01$, $t = 502$, and $\varepsilon = 0.01$. -/
theorem example3_step_zero (q : ℝ) :
    elNabulsiEulerIter q 0.01 (-2) 1 (-0.8) 1 0.01 502 0.01 0 = ![0.01, 1.01, 0.01] := by
  have he0 : specialChenLeeEquilibrium 1 0 = 0 := rfl
  have he1 : specialChenLeeEquilibrium 1 1 = 1 := rfl
  have he2 : specialChenLeeEquilibrium 1 2 = 0 := rfl
  ext i
  fin_cases i
  · change specialChenLeeEquilibrium 1 0 + 0.01 = 0.01
    norm_num [he0]
  · change specialChenLeeEquilibrium 1 1 + 0.01 = 1.01
    norm_num [he1]
  · change specialChenLeeEquilibrium 1 2 + 0.01 = 0.01
    norm_num [he2]

/-- First iteration step $x(1)$ for the numerical simulation with parameters $a = -2$, $c = 1$,
$k = -0.8$, $\rho = 0.01$, $h = 0.01$, $t = 502$, and $\varepsilon = 0.01$ near
$e_1 = (0, 1, 0)$. -/
theorem example3_step_one (q : ℝ) :
    let w := (0.01 / Real.Gamma q) * (502 : ℝ) ^ (q - 1) * Real.exp (-5.02)
    elNabulsiEulerIter q 0.01 (-2) 1 (-0.8) 1 0.01 502 0.01 1 =
      ![0.01 - 0.0301 * w, 1.01 - 0.0079 * w, 0.01 - (0.0199 / 3) * w] := by
  ext i
  fin_cases i
  · change elNabulsiEulerIter q 0.01 (-2) 1 (-0.8) 1 0.01 502 0.01 1 0 = _
    rw [elNabulsiEulerIter_succ_zero, example3_step_zero]
    norm_num
    ring
  · change elNabulsiEulerIter q 0.01 (-2) 1 (-0.8) 1 0.01 502 0.01 1 1 = _
    rw [elNabulsiEulerIter_succ_one, example3_step_zero]
    norm_num
    ring
  · change elNabulsiEulerIter q 0.01 (-2) 1 (-0.8) 1 0.01 502 0.01 1 2 = _
    rw [elNabulsiEulerIter_succ_two, example3_step_zero]
    norm_num
    ring

end FractionalEuler

end Papers.arxiv_2408_08140
