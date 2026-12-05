module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.IntegralEquation.VolterraDeconv
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Andrade Creep Compliance, Laplace-Domain Reciprocity, and Volterra Integral Equations

Formalizes Section 1, the Volterra small-time asymptotics of Section 4.2, and Section 5.1 of
`arXiv:2408.06369v1`:
1. The four-parameter Andrade creep compliance $J_\alpha(t) = J_U + \beta t^\alpha + t/\eta$,
   Castillo's two-parameter reduction $(J_U, \beta, \eta) = (1/\mu, 1/(\mu \tau^\alpha), \mu \tau)$,
   the reduced creep compliance
   $J_\alpha(t) = \frac{1}{\mu}\bigl(1 + (t/\tau)^\alpha + t/\tau\bigr)$, and its time derivative
   on $(0, \infty)$.
2. The unilateral Laplace transforms of $J_\alpha(t)$ and $J_\alpha'(t)$ on $(0, \infty)$, the
   viscoelastic Laplace-domain reciprocity identity
   $\tilde{J}_\alpha(s) \tilde{G}_\alpha(s) = 1/s^2$, and the resulting Laplace-domain relaxation
   modulus
   $\tilde{G}_\alpha(s) = \frac{\mu \tau}{s \tau + \Gamma(\alpha + 1)(s \tau)^{1 - \alpha} + 1}$.
3. The three equivalent forms of the Volterra integral equation of the second kind governing the
   relaxation modulus $G_\alpha(t)$ (standard integral form, causal half-line convolution form, and
   explicit power-law kernel form) together with the direct derivation of $\tilde{G}_\alpha(s)$ from
   the causal convolution equation via exponential tilting.
4. The Volterra initial value $G_\alpha(0) = \mu$, the general and Andrade Volterra successive
   approximation schemes $u^{(j)}$, the exact first successive approximation
   $G_\alpha^{(1)}(t) = \mu\bigl(1 - t/\tau - (t/\tau)^\alpha\bigr)$, the rigorous first-order
   small-time asymptotic limit $\lim_{t \to 0^+} \frac{G_\alpha(t) - \mu}{\mu (t/\tau)^\alpha} = -1$
   for continuous solutions of the Volterra equation when $\alpha \in (0, 1)$, and the initial slope
   divergence $\lim_{t \to 0^+} \frac{G_\alpha(t) - G_\alpha(0)}{t} = -\infty$.

## Main declarations

- `andradeCreepComplianceGen`, `castilloJU`, `castilloBeta`,
  `castilloEta`, `andradeCreepCompliance`,
  `andradeCreepComplianceGen_castillo_eq`, `andradeCreepDeriv`,
  `hasDerivAt_andradeCreepCompliance`, `deriv_andradeCreepCompliance`:
  Andrade creep compliance, parameter reduction, and time derivative.
- `andradeCreepLaplace`, `realLaplaceTransform_andradeCreepCompliance`,
  `realLaplaceTransform_andradeCreepDeriv`, `andradeRelaxationLaplace`,
  `andradeCreepLaplace_mul_andradeRelaxationLaplace`,
  `eq_andradeRelaxationLaplace_iff`,
  `complexAndradeRelaxationLaplace`,
  `complexAndradeRelaxationLaplace_ofReal`: Laplace transforms and viscoelastic
  reciprocity.
- `SatisfiesAndradeVolterraEq`, `SatisfiesAndradeVolterraConv`,
  `SatisfiesAndradeVolterraKernel`,
  `satisfiesAndradeVolterraEq_iff_conv`,
  `satisfiesAndradeVolterraEq_iff_kernel`,
  `realLaplaceTransform_eq_andradeRelaxationLaplace_of_volterraConv`: Volterra integral
  equations and Laplace-convolution derivation of $\tilde{G}_\alpha(s)$.
- `volterraSuccessiveApprox`, `andradeVolterraKernel`,
  `andradeSuccessiveApprox`, `andradeSuccessiveApprox_one`,
  `tendsto_nhdsWithin_zero_of_satisfiesAndradeVolterraKernel`,
  `tendsto_sub_div_rpow_of_satisfiesAndradeVolterraKernel`,
  `tendsto_volterra_first_order_error`,
  `tendsto_slope_zero_atBot_of_satisfiesAndradeVolterraKernel`: Volterra successive
  approximations and small-time asymptotics.

## Source correspondence

In `ANDRADE_ARXIV.tex`:
- `\label{J(t)_Andrade}` (Eq. 1): `andradeCreepComplianceGen`,
  `andradeCreepComplianceGen_def`, `andradeCreepComplianceGen_zero`,
  `monotoneOn_andradeCreepComplianceGen`,
  `hasDerivAt_andradeCreepComplianceGen`,
  `deriv_andradeCreepComplianceGen`
- `\label{change_variables}` (Eq. 2): `castilloJU`, `castilloBeta`,
  `castilloEta`
- `\label{J(t)_Spada}` (Eq. 3): `andradeCreepCompliance`,
  `andradeCreepCompliance_def`, `andradeCreepCompliance_zero`,
  `andradeCreepCompliance_self`, `andradeCreepComplianceGen_castillo_eq`,
  `andradeCreepDeriv`, `hasDerivAt_andradeCreepCompliance`,
  `deriv_andradeCreepCompliance`
- `\label{Volterra_eq}` (Eq. 4): `SatisfiesAndradeVolterraEq`
- `\label{L[J(t)]}` (Eq. 5): `andradeCreepLaplace`,
  `integrableOn_exp_neg_mul_andradeCreepCompliance`,
  `realLaplaceTransform_andradeCreepCompliance`,
  `integrableOn_exp_neg_mul_andradeCreepDeriv`,
  `realLaplaceTransform_andradeCreepDeriv`
- `\label{J(s)*G(s)=1/s^2}` (Eq. 6):
  `andradeCreepLaplace_mul_andradeRelaxationLaplace`,
  `eq_andradeRelaxationLaplace_iff`
- `\label{G_alfa_def}` (Eq. 7): `andradeRelaxationLaplace`,
  `andradeRelaxationLaplace_pos`,
  `complexAndradeRelaxationLaplace`,
  `complexAndradeRelaxationLaplace_ofReal`
- `\label{Volterra_convolution}` (Eq. 8): `SatisfiesAndradeVolterraConv`,
  `satisfiesAndradeVolterraEq_iff_conv`,
  `realLaplaceTransform_eq_andradeRelaxationLaplace_of_volterraConv`
- `\label{Volterra_Ga(t)}` (Eq. 81): `SatisfiesAndradeVolterraKernel`,
  `satisfiesAndradeVolterraEq_iff_kernel`
- `\label{G(0) = mu}` (Eq. 82): `satisfiesAndradeVolterraKernel_eval_zero`,
  `tendsto_nhdsWithin_zero_of_satisfiesAndradeVolterraKernel`
- `\label{G_Volterra_int}` (Eq. 83): `andradeSuccessiveApprox_one`
- `\label{G(t)_t->0_Volterra}` (Eq. 84):
  `tendsto_sub_div_rpow_of_satisfiesAndradeVolterraKernel`,
  `tendsto_volterra_first_order_error`
- `\label{Derivative_inf}` (Eq. 85):
  `tendsto_slope_zero_atBot_of_satisfiesAndradeVolterraKernel`
- `\label{Volterra_general}`, `\label{Volterra_initial_approx}`,
  `\label{Volterra_succesive_approx}` (Eqs. 86–88): `volterraSuccessiveApprox`,
  `andradeVolterraKernel`, `andradeSuccessiveApprox`
-/

@[expose] public section

namespace Papers.arxiv_2408_06369

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Creep Compliance, Parameter Reduction, and Time Derivative -/

/-- General four-parameter Andrade creep compliance
$J_\alpha(t) = J_U + \beta t^\alpha + t / \eta$, where $J_U$ is the unrelaxed compliance,
$\beta$ is the inelastic transient magnitude, $\eta$ is the steady-state Newtonian viscosity,
and $\alpha$ is the fractional creep exponent. -/
noncomputable def andradeCreepComplianceGen (J_U β η α t : ℝ) : ℝ :=
  J_U + β * t ^ α + t / η

/-- Definitional unfolding of `andradeCreepComplianceGen`. -/
theorem andradeCreepComplianceGen_def (J_U β η α t : ℝ) :
    andradeCreepComplianceGen J_U β η α t = J_U + β * t ^ α + t / η := rfl

/-- At $t = 0$, the general Andrade creep compliance equals the unrelaxed compliance $J_U$
whenever $\alpha > 0$. -/
@[simp] theorem andradeCreepComplianceGen_zero (J_U β η : ℝ) {α : ℝ} (hα : 0 < α) :
    andradeCreepComplianceGen J_U β η α 0 = J_U := by
  simp [andradeCreepComplianceGen_def, Real.zero_rpow hα.ne']

/-- Nonnegativity of the general Andrade creep compliance on $[0, \infty)$ for
$J_U \ge 0$, $\beta \ge 0$, and $\eta > 0$. -/
theorem andradeCreepComplianceGen_nonneg {J_U β η : ℝ} (hJ : 0 ≤ J_U) (hβ : 0 ≤ β) (hη : 0 < η)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ andradeCreepComplianceGen J_U β η α t := by
  rw [andradeCreepComplianceGen_def]; positivity

/-- Strict positivity of the general Andrade creep compliance on $[0, \infty)$ for
$J_U > 0$, $\beta \ge 0$, and $\eta > 0$. -/
theorem andradeCreepComplianceGen_pos {J_U β η : ℝ} (hJ : 0 < J_U) (hβ : 0 ≤ β) (hη : 0 < η)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < andradeCreepComplianceGen J_U β η α t := by
  rw [andradeCreepComplianceGen_def]; positivity

/-- The general Andrade creep compliance is monotone nondecreasing on $[0, \infty)$ for
$\beta \ge 0$, $\eta > 0$, and $\alpha \ge 0$. -/
theorem monotoneOn_andradeCreepComplianceGen (J_U : ℝ) {β η α : ℝ}
    (hβ : 0 ≤ β) (hη : 0 < η) (hα : 0 ≤ α) :
    MonotoneOn (andradeCreepComplianceGen J_U β η α) (Ici 0) := fun _ ht₁ _ _ h12 ↦ by
  simp only [andradeCreepComplianceGen_def]
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₁ h12 hα) hβ,
    div_le_div_of_nonneg_right h12 hη.le]

/-- Pointwise derivative of the general Andrade creep compliance at $t > 0$. -/
theorem hasDerivAt_andradeCreepComplianceGen (J_U β η α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (andradeCreepComplianceGen J_U β η α) (β * (α * t ^ (α - 1)) + 1 / η) t := by
  unfold andradeCreepComplianceGen
  have h1 : HasDerivAt (fun x : ℝ ↦ J_U + β * x ^ α) (0 + β * (1 * α * t ^ (α - 1))) t :=
    (hasDerivAt_const t J_U).add (((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul β)
  have h2 : HasDerivAt (fun x : ℝ ↦ x / η) (1 / η) t := (hasDerivAt_id t).div_const η
  convert h1.add h2 using 1
  ring

/-- `deriv` of the general Andrade creep compliance at $t > 0$. -/
theorem deriv_andradeCreepComplianceGen (J_U β η α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (andradeCreepComplianceGen J_U β η α) t = β * (α * t ^ (α - 1)) + 1 / η :=
  (hasDerivAt_andradeCreepComplianceGen J_U β η α ht).deriv

/-- Unrelaxed compliance $J_U = 1 / \mu$ in Castillo's two-parameter reduction. -/
noncomputable def castilloJU (μ : ℝ) : ℝ := 1 / μ

/-- Definitional unfolding of `castilloJU`. -/
theorem castilloJU_def (μ : ℝ) : castilloJU μ = 1 / μ := rfl

/-- Transient magnitude $\beta = 1 / (\mu \tau^\alpha)$ in Castillo's two-parameter reduction. -/
noncomputable def castilloBeta (μ τ α : ℝ) : ℝ := 1 / (μ * τ ^ α)

/-- Definitional unfolding of `castilloBeta`. -/
theorem castilloBeta_def (μ τ α : ℝ) : castilloBeta μ τ α = 1 / (μ * τ ^ α) := rfl

/-- Steady-state viscosity $\eta = \mu \tau$ in Castillo's two-parameter reduction. -/
noncomputable def castilloEta (μ τ : ℝ) : ℝ := μ * τ

/-- Definitional unfolding of `castilloEta`. -/
theorem castilloEta_def (μ τ : ℝ) : castilloEta μ τ = μ * τ := rfl

/-- Reduced two-parameter Andrade creep compliance
$J_\alpha(t) = \frac{1}{\mu}\bigl(1 + (t / \tau)^\alpha + t / \tau\bigr)$. -/
noncomputable def andradeCreepCompliance (μ τ α t : ℝ) : ℝ :=
  (1 / μ) * (1 + (t / τ) ^ α + t / τ)

/-- Definitional unfolding of `andradeCreepCompliance`. -/
theorem andradeCreepCompliance_def (μ τ α t : ℝ) :
    andradeCreepCompliance μ τ α t = (1 / μ) * (1 + (t / τ) ^ α + t / τ) := rfl

/-- At $t = 0$, the reduced Andrade creep compliance equals $1 / \mu$ whenever $\alpha > 0$. -/
@[simp] theorem andradeCreepCompliance_zero (μ τ : ℝ) {α : ℝ} (hα : 0 < α) :
    andradeCreepCompliance μ τ α 0 = 1 / μ := by
  simp [andradeCreepCompliance_def, Real.zero_rpow hα.ne']

/-- At the characteristic time $t = \tau > 0$, the reduced Andrade creep compliance equals
$3 / \mu$. -/
theorem andradeCreepCompliance_self (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α : ℝ) :
    andradeCreepCompliance μ τ α τ = 3 / μ := by
  rw [andradeCreepCompliance_def, div_self hτ.ne', Real.one_rpow]
  ring

/-- Nonnegativity of the reduced Andrade creep compliance on $[0, \infty)$ for
$\mu \ge 0$ and $\tau > 0$. -/
theorem andradeCreepCompliance_nonneg {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ) (α : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ andradeCreepCompliance μ τ α t := by
  rw [andradeCreepCompliance_def]; positivity

/-- Strict positivity of the reduced Andrade creep compliance on $[0, \infty)$ for
$\mu > 0$ and $\tau > 0$. -/
theorem andradeCreepCompliance_pos {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (α : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : 0 < andradeCreepCompliance μ τ α t := by
  rw [andradeCreepCompliance_def]; positivity

/-- Substituting Castillo's change of variables into `andradeCreepComplianceGen` yields
`andradeCreepCompliance` for all $\tau > 0$ and $t \ge 0$. -/
theorem andradeCreepComplianceGen_castillo_eq (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    andradeCreepComplianceGen (castilloJU μ) (castilloBeta μ τ α) (castilloEta μ τ) α t =
      andradeCreepCompliance μ τ α t := by
  rw [andradeCreepComplianceGen_def, castilloJU_def, castilloBeta_def, castilloEta_def,
    andradeCreepCompliance_def, Real.div_rpow ht hτ.le]
  ring

/-- Time derivative
$J_\alpha'(t) = \frac{1}{\mu \tau}\bigl(1 + \alpha (t / \tau)^{\alpha - 1}\bigr)$
of the reduced Andrade creep compliance on $(0, \infty)$. -/
noncomputable def andradeCreepDeriv (μ τ α t : ℝ) : ℝ :=
  (1 / (μ * τ)) * (1 + α * (t / τ) ^ (α - 1))

/-- Definitional unfolding of `andradeCreepDeriv`. -/
theorem andradeCreepDeriv_def (μ τ α t : ℝ) :
    andradeCreepDeriv μ τ α t = (1 / (μ * τ)) * (1 + α * (t / τ) ^ (α - 1)) := rfl

/-- Borel measurability of `andradeCreepDeriv`. -/
theorem measurable_andradeCreepDeriv (μ τ α : ℝ) :
    Measurable (andradeCreepDeriv μ τ α) := by
  unfold andradeCreepDeriv; fun_prop

/-- Nonnegativity of `andradeCreepDeriv` on $[0, \infty)$ for $\mu \ge 0$, $\tau > 0$,
and $\alpha \ge 0$. -/
theorem andradeCreepDeriv_nonneg {μ τ α : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ) (hα : 0 ≤ α)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ andradeCreepDeriv μ τ α t := by
  rw [andradeCreepDeriv_def]; positivity

/-- Strict positivity of `andradeCreepDeriv` on $(0, \infty)$ for $\mu > 0$, $\tau > 0$,
and $\alpha \ge 0$. -/
theorem andradeCreepDeriv_pos {μ τ α : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα : 0 ≤ α)
    {t : ℝ} (ht : 0 < t) : 0 < andradeCreepDeriv μ τ α t := by
  rw [andradeCreepDeriv_def]; positivity

/-- Pointwise derivative of `andradeCreepCompliance` at $t > 0$ for $\tau > 0$. -/
theorem hasDerivAt_andradeCreepCompliance (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (andradeCreepCompliance μ τ α) (andradeCreepDeriv μ τ α t) t := by
  unfold andradeCreepCompliance
  have hdiv_pos : 0 < t / τ := div_pos ht hτ
  have h1 : HasDerivAt (fun x : ℝ ↦ x / τ) (1 / τ) t := (hasDerivAt_id t).div_const τ
  have h2 : HasDerivAt (fun x : ℝ ↦ (x / τ) ^ α) ((1 / τ) * α * (t / τ) ^ (α - 1)) t :=
    h1.rpow_const (Or.inl hdiv_pos.ne')
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 + (x / τ) ^ α + x / τ)
      (0 + (1 / τ) * α * (t / τ) ^ (α - 1) + 1 / τ) t :=
    ((hasDerivAt_const t (1 : ℝ)).add h2).add h1
  convert h3.const_mul (1 / μ) using 1
  rw [andradeCreepDeriv_def]
  ring

/-- `deriv` of `andradeCreepCompliance` at $t > 0$ for $\tau > 0$. -/
theorem deriv_andradeCreepCompliance (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α : ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (andradeCreepCompliance μ τ α) t = andradeCreepDeriv μ τ α t :=
  (hasDerivAt_andradeCreepCompliance μ hτ α ht).deriv

/-! ### 2. Laplace Transform of $J_\alpha(t)$ and Viscoelastic Reciprocity -/

private lemma integrableOn_exp_neg_mul_rpow_Ioi {a s : ℝ} (ha : -1 < a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ a) (Ioi 0) := by
  have ha1 : 0 < a + 1 := by linarith
  have hγ : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ a) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent ha1
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * (s * t) ^ a) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ a) 0 hs).mpr
      (by simpa only [mul_zero] using hγ)
  have hmul : IntegrableOn
      (fun t : ℝ ↦ s ^ (-a) * (Real.exp (-(s * t)) * (s * t) ^ a)) (Ioi 0) :=
    hcomp.const_mul (s ^ (-a))
  refine IntegrableOn.congr_fun hmul (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le, neg_mul]
  calc
    s ^ (-a) * (Real.exp (-(s * t)) * (s ^ a * t ^ a)) =
        (s ^ (-a) * s ^ a) * (Real.exp (-(s * t)) * t ^ a) := by ring
    _ = Real.exp (-(s * t)) * t ^ a := by
        rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma integral_exp_neg_mul_rpow_Ioi {a s : ℝ} (ha : -1 < a) (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t ^ a = Real.Gamma (1 + a) * s ^ (-(1 + a)) := by
  have ha1 : 0 < 1 + a := by linarith
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha1 hs
  have hcongr : (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t ^ a) =
      ∫ t : ℝ in Ioi 0, t ^ (1 + a - 1) * Real.exp (-(s * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_left, neg_mul, mul_comm]
  rw [hcongr, h, one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, mul_comm]

private lemma integral_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, Real.exp (-s * t) = 1 / s := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integral_exp_neg_mul_id_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t = 1 / s ^ 2 := by
  have h := integral_exp_neg_mul_rpow_Ioi (a := 1) (by norm_num) hs
  have hcongr : (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t) =
      ∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t ^ (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]
  rw [hcongr, h, show (1 : ℝ) + 1 = (2 : ℝ) by norm_num]
  have hγ : Real.Gamma 2 = 1 := by simp
  rw [hγ, one_mul, Real.rpow_neg hs.le, ← Real.rpow_natCast s 2, Nat.cast_ofNat, one_div]

/-- Closed-form Laplace transform
$\tilde{J}_\alpha(s) = \frac{1}{\mu s^2}\bigl(s + \Gamma(1 + \alpha)\tau^{-\alpha} s^{1 - \alpha} +
1 / \tau\bigr)$ of the reduced Andrade creep compliance. -/
noncomputable def andradeCreepLaplace (μ τ α s : ℝ) : ℝ :=
  (1 / (μ * s ^ 2)) * (s + Real.Gamma (1 + α) * τ ^ (-α) * s ^ (1 - α) + 1 / τ)

/-- Definitional unfolding of `andradeCreepLaplace`. -/
theorem andradeCreepLaplace_def (μ τ α s : ℝ) :
    andradeCreepLaplace μ τ α s =
      (1 / (μ * s ^ 2)) * (s + Real.Gamma (1 + α) * τ ^ (-α) * s ^ (1 - α) + 1 / τ) := rfl

/-- Half-line integrability of $t \mapsto e^{-s t} J_\alpha(t)$ on $(0, \infty)$ for
$\tau > 0$, $\alpha > -1$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_andradeCreepCompliance (μ : ℝ) {τ α s : ℝ}
    (hτ : 0 < τ) (hα : -1 < α) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * andradeCreepCompliance μ τ α t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t / τ) ^ α) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_Ioi hα hs).mul_const (τ ^ (-α)))
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Real.div_rpow (mem_Ioi.mp ht).le hτ.le, Real.rpow_neg hτ.le, div_eq_mul_inv, mul_assoc]
  have h3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t / τ)) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_Ioi (a := 1) (by norm_num) hs).mul_const (1 / τ))
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Real.rpow_one]
    ring
  refine IntegrableOn.congr_fun (((h1.add h2).add h3).const_mul (1 / μ))
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, andradeCreepCompliance_def]
  ring

/-- The unilateral real Laplace transform of `andradeCreepCompliance` on $(0, \infty)$ equals
`andradeCreepLaplace` for $\tau > 0$, $\alpha > -1$, and $s > 0$. -/
theorem realLaplaceTransform_andradeCreepCompliance (μ : ℝ) {τ α s : ℝ}
    (hτ : 0 < τ) (hα : -1 < α) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (andradeCreepCompliance μ τ α) s =
      andradeCreepLaplace μ τ α s := by
  rw [LaplaceTransform.realLaplaceTransform_def, andradeCreepLaplace_def]
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have h2 : IntegrableOn (fun t : ℝ ↦ τ ^ (-α) * (Real.exp (-s * t) * t ^ α)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi hα hs).const_mul (τ ^ (-α))
  have h12 : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) + τ ^ (-α) * (Real.exp (-s * t) * t ^ α)) (Ioi 0) :=
    h1.add h2
  have h3 : IntegrableOn (fun t : ℝ ↦ (1 / τ) * (Real.exp (-s * t) * t)) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_Ioi (a := 1) (by norm_num) hs).const_mul (1 / τ))
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Real.rpow_one]
  have hcongr : (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * andradeCreepCompliance μ τ α t) =
      ∫ t : ℝ in Ioi 0, (1 / μ) * (Real.exp (-s * t) +
        τ ^ (-α) * (Real.exp (-s * t) * t ^ α) + (1 / τ) * (Real.exp (-s * t) * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [andradeCreepCompliance_def, Real.div_rpow (mem_Ioi.mp ht).le hτ.le,
        Real.rpow_neg hτ.le, div_eq_mul_inv]
      ring
  rw [hcongr, integral_const_mul, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_exp_neg_mul_Ioi hs,
    integral_exp_neg_mul_rpow_Ioi hα hs, integral_exp_neg_mul_id_Ioi hs]
  have hs_pow : s ^ (-(1 + α)) = s ^ (1 - α) / s ^ 2 := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast s 2, Nat.cast_ofNat, ← Real.rpow_neg hs.le,
      ← Real.rpow_add hs]
    congr 1
    ring
  rw [hs_pow]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- Half-line integrability of $t \mapsto e^{-s t} J_\alpha'(t)$ on $(0, \infty)$ for
$\tau > 0$, $\alpha > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_andradeCreepDeriv (μ : ℝ) {τ α s : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * andradeCreepDeriv μ τ α t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have h2 : IntegrableOn
      (fun t : ℝ ↦ α * τ ^ (1 - α) * (Real.exp (-s * t) * t ^ (α - 1))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < α - 1) hs).const_mul
      (α * τ ^ (1 - α))
  refine IntegrableOn.congr_fun ((h1.add h2).const_mul (1 / (μ * τ)))
    (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, andradeCreepDeriv_def]
  rw [Real.div_rpow (mem_Ioi.mp ht).le hτ.le, show 1 - α = -(α - 1) by ring,
    Real.rpow_neg hτ.le, div_eq_mul_inv]
  ring

/-- The unilateral real Laplace transform of `andradeCreepDeriv` on $(0, \infty)$ for
$\tau > 0$, $\alpha > 0$, and $s > 0$. -/
theorem realLaplaceTransform_andradeCreepDeriv (μ : ℝ) {τ α s : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (andradeCreepDeriv μ τ α) s =
      (1 / (μ * s * τ)) * (1 + Real.Gamma (1 + α) * (s * τ) ^ (1 - α)) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have h2 : IntegrableOn
      (fun t : ℝ ↦ α * τ ^ (1 - α) * (Real.exp (-s * t) * t ^ (α - 1))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < α - 1) hs).const_mul
      (α * τ ^ (1 - α))
  have hcongr : (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * andradeCreepDeriv μ τ α t) =
      ∫ t : ℝ in Ioi 0, (1 / (μ * τ)) * (Real.exp (-s * t) +
        α * τ ^ (1 - α) * (Real.exp (-s * t) * t ^ (α - 1))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [andradeCreepDeriv_def, Real.div_rpow (mem_Ioi.mp ht).le hτ.le,
        show 1 - α = -(α - 1) by ring, Real.rpow_neg hτ.le, div_eq_mul_inv]
      ring
  rw [hcongr, integral_const_mul, integral_add h1 h2, integral_const_mul,
    integral_exp_neg_mul_Ioi hs,
    integral_exp_neg_mul_rpow_Ioi (by linarith : -1 < α - 1) hs]
  have hγ : α * Real.Gamma (1 + (α - 1)) = Real.Gamma (1 + α) := by
    rw [show 1 + (α - 1) = α by ring, add_comm 1 α, ← Real.Gamma_add_one hα.ne']
  have hspow : s ^ (-(1 + (α - 1))) = s⁻¹ * s ^ (1 - α) := by
    rw [show -(1 + (α - 1)) = (-1 : ℝ) + (1 - α) by ring, Real.rpow_add hs, Real.rpow_neg_one]
  calc
    1 / (μ * τ) * (1 / s + α * τ ^ (1 - α) * (Real.Gamma (1 + (α - 1)) * s ^ (-(1 + (α - 1))))) =
        1 / (μ * τ) * (1 / s + (α * Real.Gamma (1 + (α - 1))) *
          (s ^ (-(1 + (α - 1))) * τ ^ (1 - α))) := by ring
    _ = 1 / (μ * τ) * (1 / s + Real.Gamma (1 + α) * (s⁻¹ * (s ^ (1 - α) * τ ^ (1 - α)))) := by
        rw [hγ, hspow, mul_assoc]
    _ = (1 / (μ * s * τ)) * (1 + Real.Gamma (1 + α) * (s * τ) ^ (1 - α)) := by
        rw [← Real.mul_rpow hs.le hτ.le]
        have hs_ne : s ≠ 0 := hs.ne'
        field_simp [hs_ne]

/-- Laplace-domain relaxation modulus
$\tilde{G}_\alpha(s) = \frac{\mu \tau}{s \tau + \Gamma(\alpha + 1)(s \tau)^{1 - \alpha} + 1}$
of the Andrade model. -/
noncomputable def andradeRelaxationLaplace (μ τ α s : ℝ) : ℝ :=
  (μ * τ) / (s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1)

/-- Definitional unfolding of `andradeRelaxationLaplace`. -/
theorem andradeRelaxationLaplace_def (μ τ α s : ℝ) :
    andradeRelaxationLaplace μ τ α s =
      (μ * τ) / (s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1) := rfl

/-- Strict positivity of `andradeRelaxationLaplace` for $\mu > 0$, $\tau > 0$, $\alpha > -1$,
and $s > 0$. -/
theorem andradeRelaxationLaplace_pos {μ τ α s : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα : -1 < α) (hs : 0 < s) :
    0 < andradeRelaxationLaplace μ τ α s := by
  rw [andradeRelaxationLaplace_def]
  have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Strict positivity of `andradeCreepLaplace` for $\mu > 0$, $\tau > 0$, $\alpha > -1$,
and $s > 0$. -/
theorem andradeCreepLaplace_pos {μ τ α s : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα : -1 < α) (hs : 0 < s) :
    0 < andradeCreepLaplace μ τ α s := by
  rw [andradeCreepLaplace_def]
  have hγ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Viscoelastic Laplace-domain reciprocity identity
$\tilde{J}_\alpha(s) \tilde{G}_\alpha(s) = 1 / s^2$ for $\mu > 0$, $\tau > 0$, $\alpha > -1$,
and $s > 0$. -/
theorem andradeCreepLaplace_mul_andradeRelaxationLaplace {μ τ α s : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα : -1 < α) (hs : 0 < s) :
    andradeCreepLaplace μ τ α s * andradeRelaxationLaplace μ τ α s = 1 / s ^ 2 := by
  rw [andradeCreepLaplace_def, andradeRelaxationLaplace_def]
  have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hdenom_pos : 0 < s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by positivity
  have hτ_pow : τ ^ (-α) * s ^ (1 - α) * τ = (s * τ) ^ (1 - α) := by
    rw [Real.mul_rpow hs.le hτ.le]
    calc
      τ ^ (-α) * s ^ (1 - α) * τ = s ^ (1 - α) * (τ ^ (-α) * τ ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = s ^ (1 - α) * τ ^ (1 - α) := by
        rw [← Real.rpow_add hτ, show -α + 1 = 1 - α by ring]
  have hnum : (s + Real.Gamma (1 + α) * τ ^ (-α) * s ^ (1 - α) + 1 / τ) * τ =
      s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by
    calc
      (s + Real.Gamma (1 + α) * τ ^ (-α) * s ^ (1 - α) + 1 / τ) * τ =
          s * τ + Real.Gamma (1 + α) * (τ ^ (-α) * s ^ (1 - α) * τ) + (1 / τ) * τ := by ring
      _ = s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by
          rw [hτ_pow, one_div_mul_cancel hτ.ne', add_comm 1 α]
  calc
    1 / (μ * s ^ 2) * (s + Real.Gamma (1 + α) * τ ^ (-α) * s ^ (1 - α) + 1 / τ) *
        (μ * τ / (s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1)) =
        (1 / s ^ 2) * ((μ / μ) *
          (((s + Real.Gamma (1 + α) * τ ^ (-α) * s ^ (1 - α) + 1 / τ) * τ) /
            (s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1))) := by ring
    _ = 1 / s ^ 2 := by rw [hnum, div_self hμ.ne', div_self hdenom_pos.ne', mul_one, mul_one]

/-- Uniqueness of the Laplace-domain relaxation modulus satisfying the viscoelastic reciprocity
relation $\tilde{J}_\alpha(s) \tilde{G}_\alpha(s) = 1 / s^2$. -/
theorem eq_andradeRelaxationLaplace_iff {μ τ α s g : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα : -1 < α) (hs : 0 < s) :
    andradeCreepLaplace μ τ α s * g = 1 / s ^ 2 ↔ g = andradeRelaxationLaplace μ τ α s := by
  have hJ : 0 < andradeCreepLaplace μ τ α s := andradeCreepLaplace_pos hμ hτ hα hs
  refine ⟨fun hg ↦ mul_left_cancel₀ hJ.ne' ?_, ?_⟩
  · rw [hg, andradeCreepLaplace_mul_andradeRelaxationLaplace hμ hτ hα hs]
  · rintro rfl; exact andradeCreepLaplace_mul_andradeRelaxationLaplace hμ hτ hα hs

/-- Complex Laplace-domain relaxation modulus
$\tilde{G}_\alpha(s) = \frac{\mu \tau}{s \tau + \Gamma(\alpha + 1)(s \tau)^{1 - \alpha} + 1}$
for $s \in \mathbb{C}$. -/
noncomputable def complexAndradeRelaxationLaplace (μ τ α : ℝ) (s : ℂ) : ℂ :=
  ((μ * τ : ℝ) : ℂ) /
    (s * (τ : ℂ) + (Real.Gamma (α + 1) : ℂ) * (s * (τ : ℂ)) ^ (1 - (α : ℂ)) + 1)

/-- Definitional unfolding of `complexAndradeRelaxationLaplace`. -/
theorem complexAndradeRelaxationLaplace_def (μ τ α : ℝ) (s : ℂ) :
    complexAndradeRelaxationLaplace μ τ α s =
      ((μ * τ : ℝ) : ℂ) /
        (s * (τ : ℂ) + (Real.Gamma (α + 1) : ℂ) * (s * (τ : ℂ)) ^ (1 - (α : ℂ)) + 1) := rfl

/-- On the positive real axis $s > 0$ (with $\tau > 0$), `complexAndradeRelaxationLaplace`
agrees with the complex coercion of `andradeRelaxationLaplace`. -/
theorem complexAndradeRelaxationLaplace_ofReal (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α : ℝ)
    {s : ℝ} (hs : 0 < s) :
    complexAndradeRelaxationLaplace μ τ α (s : ℂ) = (andradeRelaxationLaplace μ τ α s : ℂ) := by
  rw [complexAndradeRelaxationLaplace_def, andradeRelaxationLaplace_def]
  have hcpow : ((s : ℂ) * (τ : ℂ)) ^ (1 - (α : ℂ)) = (((s * τ) ^ (1 - α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (mul_nonneg hs.le hτ.le)]
  rw [hcpow]; push_cast; rfl

/-! ### 3. Volterra Integral Equations and Laplace-Convolution Derivation -/

/-- Standard Volterra integral equation of the second kind for the Andrade relaxation modulus:
$G_\alpha(t) = \mu\bigl(1 - \int_0^t J_\alpha'(t') G_\alpha(t - t')\,dt'\bigr)$ for all
$t \ge 0$. -/
def SatisfiesAndradeVolterraEq (μ τ α : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, G t = μ * (1 - ∫ t' in (0 : ℝ)..t, andradeCreepDeriv μ τ α t' * G (t - t'))

/-- Definitional unfolding of `SatisfiesAndradeVolterraEq`. -/
theorem satisfiesAndradeVolterraEq_def (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraEq μ τ α G =
      (∀ t ≥ 0, G t = μ * (1 - ∫ t' in (0 : ℝ)..t, andradeCreepDeriv μ τ α t' * G (t - t'))) :=
  rfl

@[simp, grind =] theorem satisfiesAndradeVolterraEq_iff (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraEq μ τ α G ↔
      ∀ t ≥ 0, G t = μ * (1 - ∫ t' in (0 : ℝ)..t, andradeCreepDeriv μ τ α t' * G (t - t')) :=
  Iff.rfl

/-- Causal half-line convolution form of the Andrade Volterra integral equation:
$G_\alpha(t) = \mu\bigl(1 - (G_\alpha * J_\alpha')(t)\bigr)$ for all $t \ge 0$. -/
def SatisfiesAndradeVolterraConv (μ τ α : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, G t = μ * (1 - halfLineConv G (andradeCreepDeriv μ τ α) t)

/-- Definitional unfolding of `SatisfiesAndradeVolterraConv`. -/
theorem satisfiesAndradeVolterraConv_def (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraConv μ τ α G =
      (∀ t ≥ 0, G t = μ * (1 - halfLineConv G (andradeCreepDeriv μ τ α) t)) := rfl

@[simp, grind =] theorem satisfiesAndradeVolterraConv_iff (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraConv μ τ α G ↔
      ∀ t ≥ 0, G t = μ * (1 - halfLineConv G (andradeCreepDeriv μ τ α) t) := Iff.rfl

/-- Explicit power-law kernel form of the Andrade Volterra integral equation:
$G_\alpha(t) = \mu - \frac{1}{\tau} \int_0^t \bigl(1 + \alpha ((t - x)/\tau)^{\alpha - 1}\bigr)
G_\alpha(x)\,dx$ for all $t \ge 0$. -/
def SatisfiesAndradeVolterraKernel (μ τ α : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, G t = μ - (1 / τ) * ∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1)) * G x

/-- Definitional unfolding of `SatisfiesAndradeVolterraKernel`. -/
theorem satisfiesAndradeVolterraKernel_def (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraKernel μ τ α G =
      (∀ t ≥ 0, G t =
        μ - (1 / τ) * ∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1)) * G x) := rfl

@[simp, grind =] theorem satisfiesAndradeVolterraKernel_iff (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraKernel μ τ α G ↔
      ∀ t ≥ 0, G t =
        μ - (1 / τ) * ∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1)) * G x := Iff.rfl

/-- Equivalence between the interval-integral Volterra equation `SatisfiesAndradeVolterraEq` and
the causal half-line convolution equation `SatisfiesAndradeVolterraConv`. -/
theorem satisfiesAndradeVolterraEq_iff_conv (μ τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraEq μ τ α G ↔ SatisfiesAndradeVolterraConv μ τ α G := by
  simp only [satisfiesAndradeVolterraEq_iff, satisfiesAndradeVolterraConv_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [halfLineConv_comm G (andradeCreepDeriv μ τ α) t, halfLineConv_eq_intervalIntegral _ _ ht]

/-- Equivalence between the standard Volterra equation `SatisfiesAndradeVolterraEq` and the
reflected power-law kernel form `SatisfiesAndradeVolterraKernel` when $\mu \ne 0$. -/
theorem satisfiesAndradeVolterraEq_iff_kernel {μ : ℝ} (hμ : μ ≠ 0) (τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraEq μ τ α G ↔ SatisfiesAndradeVolterraKernel μ τ α G := by
  simp only [satisfiesAndradeVolterraEq_iff, satisfiesAndradeVolterraKernel_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hint : (∫ t' in (0 : ℝ)..t, andradeCreepDeriv μ τ α t' * G (t - t')) =
      (1 / (μ * τ)) * ∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1)) * G x := by
    have hpull : (∫ t' in (0 : ℝ)..t, andradeCreepDeriv μ τ α t' * G (t - t')) =
        (1 / (μ * τ)) * ∫ t' in (0 : ℝ)..t, (1 + α * (t' / τ) ^ (α - 1)) * G (t - t') := by
      simp_rw [andradeCreepDeriv_def, mul_assoc]
      exact intervalIntegral.integral_const_mul (1 / (μ * τ)) _
    rw [hpull]
    congr 1
    let f : ℝ → ℝ := fun x ↦ (1 + α * ((t - x) / τ) ^ (α - 1)) * G x
    have hsub := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at hsub
    exact (intervalIntegral.integral_congr fun t' _ ↦ by
      dsimp only [f]
      rw [sub_sub_cancel]).trans hsub
  rw [hint, mul_sub, mul_one, ← mul_assoc]
  have hcancel : μ * (1 / (μ * τ)) = 1 / τ := by
    field_simp [hμ]
  rw [hcancel]

/-- Equivalence between the causal convolution Volterra equation `SatisfiesAndradeVolterraConv`
and the power-law kernel form `SatisfiesAndradeVolterraKernel` when $\mu \ne 0$. -/
theorem satisfiesAndradeVolterraConv_iff_kernel {μ : ℝ} (hμ : μ ≠ 0) (τ α : ℝ) (G : ℝ → ℝ) :
    SatisfiesAndradeVolterraConv μ τ α G ↔ SatisfiesAndradeVolterraKernel μ τ α G :=
  (satisfiesAndradeVolterraEq_iff_conv μ τ α G).symm.trans
    (satisfiesAndradeVolterraEq_iff_kernel hμ τ α G)

/-- Taking the unilateral real Laplace transform of the Volterra convolution equation
$G_\alpha(t) = \mu\bigl(1 - (G_\alpha * J_\alpha')(t)\bigr)$ and solving for
$\mathcal{L}_{\mathbb{R}}\{G_\alpha\}(s)$ yields `andradeRelaxationLaplace` for any measurable
solution $G$ whose exponentially tilted profile $t \mapsto e^{-s t} G(t)$ is integrable on
$[0, \infty)$. -/
theorem realLaplaceTransform_eq_andradeRelaxationLaplace_of_volterraConv
    {μ τ α s : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα : 0 < α) (hs : 0 < s)
    (hvol : SatisfiesAndradeVolterraConv μ τ α G) (hGm : Measurable G)
    (hGi : IntegrableOn (fun t ↦ Real.exp (-s * t) * G t) (Ici 0)) :
    LaplaceTransform.realLaplaceTransform G s = andradeRelaxationLaplace μ τ α s := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * G t
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * andradeCreepDeriv μ τ α t
  have hfm : Measurable f := by unfold f; fun_prop
  have hgm : Measurable g := by
    have := measurable_andradeCreepDeriv μ τ α; unfold g; fun_prop
  have hgi : IntegrableOn g (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_neg_mul_andradeCreepDeriv μ hτ hα hs)
  have hexp_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0)
  have hconv_i : IntegrableOn (halfLineConv f g) (Ici 0) :=
    integrableOn_halfLineConv_Ici_of_signed hfm hgm hGi hgi
  have hLG_eq : LaplaceTransform.realLaplaceTransform G s = ∫ t in Ici 0, f t := by
    rw [LaplaceTransform.realLaplaceTransform_def, setIntegral_congr_set Ioi_ae_eq_Ici]
  have hLJ_eq : LaplaceTransform.realLaplaceTransform (andradeCreepDeriv μ τ α) s =
      ∫ t in Ici 0, g t := by
    rw [LaplaceTransform.realLaplaceTransform_def, setIntegral_congr_set Ioi_ae_eq_Ici]
  have hpt : EqOn f (fun t ↦ μ * Real.exp (-s * t) - μ * halfLineConv f g t) (Ici 0) :=
    fun t ht ↦ by
      dsimp only [f]; rw [hvol t ht, ← exp_mul_halfLineConv G (andradeCreepDeriv μ τ α) s t]; ring
  have hint_eq : (∫ t in Ici 0, f t) =
      μ * (1 / s) - μ * ((∫ t in Ici 0, f t) * (∫ t in Ici 0, g t)) := by
    calc
      (∫ t in Ici 0, f t) = ∫ t in Ici 0, (μ * Real.exp (-s * t) - μ * halfLineConv f g t) :=
        setIntegral_congr_fun measurableSet_Ici hpt
      _ = μ * (1 / s) - μ * ((∫ t in Ici 0, f t) * (∫ t in Ici 0, g t)) := by
        rw [integral_sub (hexp_Ici.const_mul μ) (hconv_i.const_mul μ),
          integral_const_mul, integral_const_mul,
          setIntegral_Ici_halfLineConv_of_signed hfm hgm hGi hgi,
          ← setIntegral_congr_set Ioi_ae_eq_Ici, integral_exp_neg_mul_Ioi hs]
  rw [← hLG_eq, ← hLJ_eq, realLaplaceTransform_andradeCreepDeriv μ hτ hα hs] at hint_eq
  set L := LaplaceTransform.realLaplaceTransform G s
  have hγ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hdenom_pos : 0 < s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by
    rw [add_comm α 1]; positivity
  rw [andradeRelaxationLaplace_def, eq_div_iff hdenom_pos.ne', add_comm α 1]
  have h1 : L + μ * (L * (1 / (μ * s * τ) * (1 + Real.Gamma (1 + α) * (s * τ) ^ (1 - α)))) =
      μ * (1 / s) := by linarith [hint_eq]
  calc
    L * (s * τ + Real.Gamma (1 + α) * (s * τ) ^ (1 - α) + 1) =
        (L + μ * (L * (1 / (μ * s * τ) * (1 + Real.Gamma (1 + α) * (s * τ) ^ (1 - α))))) *
          (s * τ) := by field_simp [hμ.ne', hs.ne', hτ.ne']; ring
    _ = (μ * (1 / s)) * (s * τ) := by rw [h1]
    _ = μ * τ := by field_simp [hs.ne']

/-! ### 4. Volterra Small-Time Asymptotics and Section 5.1 Successive Approximations -/

/-- Any solution $G$ of `SatisfiesAndradeVolterraKernel` satisfies the initial condition
$G(0) = \mu$. -/
theorem satisfiesAndradeVolterraKernel_eval_zero {μ τ α : ℝ} {G : ℝ → ℝ}
    (hG : SatisfiesAndradeVolterraKernel μ τ α G) : G 0 = μ := by
  simpa using hG 0 le_rfl

/-- Any solution $G$ of `SatisfiesAndradeVolterraEq` satisfies the initial condition
$G(0) = \mu$. -/
theorem satisfiesAndradeVolterraEq_eval_zero {μ τ α : ℝ} {G : ℝ → ℝ}
    (hG : SatisfiesAndradeVolterraEq μ τ α G) : G 0 = μ := by
  simpa using hG 0 le_rfl

/-- Any solution $G$ of `SatisfiesAndradeVolterraConv` satisfies the initial condition
$G(0) = \mu$. -/
theorem satisfiesAndradeVolterraConv_eval_zero {μ τ α : ℝ} {G : ℝ → ℝ}
    (hG : SatisfiesAndradeVolterraConv μ τ α G) : G 0 = μ := by
  simpa [halfLineConv_eq_zero_of_nonpos le_rfl] using hG 0 le_rfl

/-- For any solution $G$ of `SatisfiesAndradeVolterraKernel` that is continuous on $[0, T]$ with
$T > 0$, $\lim_{t \to 0^+} G(t) = \mu$. -/
theorem tendsto_nhdsWithin_zero_of_satisfiesAndradeVolterraKernel
    {μ τ α T : ℝ} {G : ℝ → ℝ} (hT : 0 < T)
    (hG : SatisfiesAndradeVolterraKernel μ τ α G) (hcont : ContinuousOn G (Icc 0 T)) :
    Tendsto G (𝓝[>] 0) (𝓝 μ) := by
  rw [← satisfiesAndradeVolterraKernel_eval_zero hG]
  exact (hcont 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset (Ioc_mem_nhdsGT hT) fun _ hx ↦ ⟨hx.1.le, hx.2⟩))

/-- General Volterra successive approximation sequence $u^{(j)}$ for the Volterra integral equation
of the second kind $u(t) = f(t) + \int_0^t K(x, t) u(x)\,dx$:
$u^{(0)}(t) = f(t)$ and $u^{(j + 1)}(t) = f(t) + \int_0^t K(x, t) u^{(j)}(x)\,dx$. -/
noncomputable def volterraSuccessiveApprox (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | j + 1 => fun t ↦ f t + ∫ x in (0 : ℝ)..t, K x t * volterraSuccessiveApprox f K j x

/-- Definitional unfolding of `volterraSuccessiveApprox`. -/
theorem volterraSuccessiveApprox_def (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (j : ℕ) :
    volterraSuccessiveApprox f K j =
      match j with
      | 0 => f
      | j + 1 => fun t ↦ f t + ∫ x in (0 : ℝ)..t, K x t * volterraSuccessiveApprox f K j x := by
  cases j <;> rfl

/-- Zeroth Volterra successive approximation $u^{(0)}(t) = f(t)$. -/
@[simp, grind =] theorem volterraSuccessiveApprox_zero (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :
    volterraSuccessiveApprox f K 0 t = f t := rfl

/-- Recurrence step $u^{(j + 1)}(t) = f(t) + \int_0^t K(x, t) u^{(j)}(x)\,dx$ for Volterra
successive approximations. -/
@[simp, grind =] theorem volterraSuccessiveApprox_succ
    (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    volterraSuccessiveApprox f K (j + 1) t =
      f t + ∫ x in (0 : ℝ)..t, K x t * volterraSuccessiveApprox f K j x := rfl

/-- Kernel $K(x, t) = -\frac{1}{\tau}\bigl(1 + \alpha ((t - x)/\tau)^{\alpha - 1}\bigr)$ of the
Andrade Volterra integral equation (`\label{Volterra_Ga(t)}`, Eq. 81). -/
noncomputable def andradeVolterraKernel (τ α x t : ℝ) : ℝ :=
  -(1 / τ) * (1 + α * ((t - x) / τ) ^ (α - 1))

/-- Definitional unfolding of `andradeVolterraKernel`. -/
theorem andradeVolterraKernel_def (τ α x t : ℝ) :
    andradeVolterraKernel τ α x t = -(1 / τ) * (1 + α * ((t - x) / τ) ^ (α - 1)) := rfl

/-- Andrade Volterra successive approximations $G_\alpha^{(j)}(t)$ with constant initial profile
$f(t) = \mu$ and kernel `andradeVolterraKernel`. -/
noncomputable def andradeSuccessiveApprox (μ τ α : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  volterraSuccessiveApprox (fun _ ↦ μ) (andradeVolterraKernel τ α) j t

/-- Definitional unfolding of `andradeSuccessiveApprox`. -/
theorem andradeSuccessiveApprox_def (μ τ α : ℝ) (j : ℕ) (t : ℝ) :
    andradeSuccessiveApprox μ τ α j t =
      volterraSuccessiveApprox (fun _ ↦ μ) (andradeVolterraKernel τ α) j t := rfl

/-- Zeroth Andrade Volterra successive approximation $G_\alpha^{(0)}(t) = \mu$. -/
@[simp, grind =] theorem andradeSuccessiveApprox_zero (μ τ α t : ℝ) :
    andradeSuccessiveApprox μ τ α 0 t = μ := rfl

/-- Recurrence step for `andradeSuccessiveApprox`. -/
@[simp, grind =] theorem andradeSuccessiveApprox_succ (μ τ α : ℝ) (j : ℕ) (t : ℝ) :
    andradeSuccessiveApprox μ τ α (j + 1) t =
      μ + ∫ x in (0 : ℝ)..t, andradeVolterraKernel τ α x t * andradeSuccessiveApprox μ τ α j x :=
  rfl

private lemma intervalIntegrable_andradeKernel_weight {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (t : ℝ) :
    IntervalIntegrable (fun x ↦ 1 + α * ((t - x) / τ) ^ (α - 1)) volume 0 t := by
  have hbase : IntervalIntegrable (fun u : ℝ ↦ 1 + α * u ^ (α - 1)) volume 0 (t / τ) :=
    intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul α)
  have hdiv : IntervalIntegrable (fun u : ℝ ↦ 1 + α * (u / τ) ^ (α - 1)) volume 0 t := by
    simpa only [div_inv_eq_mul, zero_mul, div_mul_cancel₀ _ hτ.ne', ← div_eq_mul_inv] using
      hbase.comp_mul_right (c := τ⁻¹)
  simpa only [sub_self, sub_zero] using (hdiv.comp_sub_left t).symm

/-- Exact integral of the positive Andrade Volterra weight
$\frac{1}{\tau} \int_0^t \bigl(1 + \alpha ((t - x)/\tau)^{\alpha - 1}\bigr)\,dx =
\frac{t}{\tau} + \bigl(\frac{t}{\tau}\bigr)^\alpha$ for $\alpha > 0$. -/
theorem integral_andradeKernel_weight (τ : ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (1 / τ) * (∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1))) =
      t / τ + (t / τ) ^ α := by
  have hsub : (∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1))) =
      ∫ u in (0 : ℝ)..t, (1 + α * (u / τ) ^ (α - 1)) := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ 1 + α * (u / τ) ^ (α - 1)) t (a := 0)
        (b := t)
  rw [hsub, one_div,
    intervalIntegral.inv_mul_integral_comp_div (f := fun u ↦ 1 + α * u ^ (α - 1)) τ, zero_div,
    intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul α),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  simp only [sub_zero, smul_eq_mul, mul_one, sub_add_cancel, Real.zero_rpow hα.ne',
    mul_div_cancel₀ _ hα.ne']

/-- First Andrade Volterra successive approximation:
$G_\alpha^{(1)}(t) = \mu\bigl(1 - t / \tau - (t / \tau)^\alpha\bigr)$ for $\alpha > 0$. -/
theorem andradeSuccessiveApprox_one (μ τ : ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    andradeSuccessiveApprox μ τ α 1 t = μ * (1 - t / τ - (t / τ) ^ α) := by
  rw [andradeSuccessiveApprox_succ]
  simp only [andradeSuccessiveApprox_zero, andradeVolterraKernel_def]
  have hpull : (∫ x in (0 : ℝ)..t, -(1 / τ) * (1 + α * ((t - x) / τ) ^ (α - 1)) * μ) =
      -μ * ((1 / τ) * ∫ x in (0 : ℝ)..t, (1 + α * ((t - x) / τ) ^ (α - 1))) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦
      (-μ * (1 / τ)) * (1 + α * ((t - x) / τ) ^ (α - 1))) (fun _ _ ↦ by ring),
      intervalIntegral.integral_const_mul]
    ring
  rw [hpull, integral_andradeKernel_weight τ hα t]; ring

private lemma tendsto_div_rpow_sub_nhdsGT_zero {τ α : ℝ} (h1mα : 0 < 1 - α) :
    Tendsto (fun t : ℝ ↦ (t / τ) ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ t / τ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_div] using
      ((continuous_id.div_const τ).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hpow0 : Tendsto (fun u : ℝ ↦ u ^ (1 - α)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow h1mα.ne'] using
      (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1mα.le)).tendsto
  exact hpow0.comp hdiv

/-- Exact first-order small-time asymptotic limit from the Volterra integral equation:
for $\mu > 0$, $\tau > 0$, $\alpha \in (0, 1)$, and any solution $G$ of
`SatisfiesAndradeVolterraKernel` that is continuous on $[0, T]$ ($T > 0$),
$\lim_{t \to 0^+} \frac{G(t) - \mu}{\mu (t / \tau)^\alpha} = -1$. -/
theorem tendsto_sub_div_rpow_of_satisfiesAndradeVolterraKernel
    {μ τ α T : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα : α ∈ Ioo 0 1) (hT : 0 < T)
    (hG : SatisfiesAndradeVolterraKernel μ τ α G) (hcont : ContinuousOn G (Icc 0 T)) :
    Tendsto (fun t ↦ (G t - μ) / (μ * (t / τ) ^ α)) (𝓝[>] 0) (𝓝 (-1)) := by
  rcases hα with ⟨hα0, hα1⟩
  have hbase_tendsto : Tendsto (fun t : ℝ ↦ -1 - (t / τ) ^ (1 - α)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_div_rpow_sub_nhdsGT_zero (sub_pos.mpr hα1))
  suffices hdiff : Tendsto
      (fun t : ℝ ↦ (G t - μ) / (μ * (t / τ) ^ α) - (-1 - (t / τ) ^ (1 - α)))
      (𝓝[>] 0) (𝓝 0) by
    simpa only [add_sub_cancel, add_zero] using hbase_tendsto.add hdiff
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hG0 := Metric.tendsto_nhds.mp
    (tendsto_nhdsWithin_zero_of_satisfiesAndradeVolterraKernel hT hG hcont)
  have hT_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  have hδ_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (G t) μ < (ε * μ / 4) ∧ t ∈ Ioc 0 T ∧ t / τ ≤ 1 :=
    (hG0 (ε * μ / 4) (by positivity)).and (hT_ev.and
      (Filter.mem_of_superset (Ioc_mem_nhdsGT hτ) fun _ ht ↦ (div_le_one hτ).mpr ht.2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hδ_mem ⊢
  rcases hδ_mem with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun t ht_dist ht_pos ↦ ?_⟩
  rw [mem_Ioi] at ht_pos
  rcases hδ ht_dist ht_pos with ⟨_, ⟨_, ht_le_T⟩, ht_div_le⟩
  have hbound_x : ∀ x ∈ Icc 0 t, |G x - μ| ≤ ε * μ / 4 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [satisfiesAndradeVolterraKernel_eval_zero hG, sub_self, abs_zero]; positivity
    · have hx_dist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
        exact hx.2.trans_lt ht_dist
      exact (Real.dist_eq (G x) μ ▸ (hδ hx_dist hx_pos).1).le
  let w : ℝ → ℝ := fun x ↦ 1 + α * ((t - x) / τ) ^ (α - 1)
  have hw_int : IntervalIntegrable w volume 0 t :=
    intervalIntegrable_andradeKernel_weight hτ hα0 t
  have hG_cont_t : ContinuousOn G (uIcc 0 t) := by
    rw [uIcc_of_le ht_pos.le]; exact hcont.mono (Icc_subset_Icc_right ht_le_T)
  have hsub_int : (∫ x in (0 : ℝ)..t, w x * G x) - (∫ x in (0 : ℝ)..t, w x * μ) =
      ∫ x in (0 : ℝ)..t, w x * (G x - μ) := by
    rw [← intervalIntegral.integral_sub (hw_int.mul_continuousOn hG_cont_t) (hw_int.mul_const μ)]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hwμ_eval : (1 / τ) * (∫ x in (0 : ℝ)..t, w x * μ) = μ * (t / τ + (t / τ) ^ α) := by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc,
      integral_andradeKernel_weight τ hα0 t, mul_comm]
  have hrem_id : G t - μ + μ * (t / τ + (t / τ) ^ α) =
      -(1 / τ) * ∫ x in (0 : ℝ)..t, w x * (G x - μ) := by
    rw [← hwμ_eval, hG t ht_pos.le, ← hsub_int]; ring
  have htτ_pos : 0 < t / τ := div_pos ht_pos hτ
  have hrpow_pos : 0 < (t / τ) ^ α := Real.rpow_pos_of_pos htτ_pos α
  have hquot_id : (G t - μ) / (μ * (t / τ) ^ α) - (-1 - (t / τ) ^ (1 - α)) =
      (G t - μ + μ * (t / τ + (t / τ) ^ α)) / (μ * (t / τ) ^ α) := by
    have hpow_mul : (t / τ) ^ (1 - α) * (t / τ) ^ α = t / τ := by
      rw [← Real.rpow_add htτ_pos, sub_add_cancel, Real.rpow_one]
    calc
      (G t - μ) / (μ * (t / τ) ^ α) - (-1 - (t / τ) ^ (1 - α)) =
          (G t - μ + μ * ((t / τ) ^ (1 - α) * (t / τ) ^ α + (t / τ) ^ α)) /
            (μ * (t / τ) ^ α) := by field_simp [hμ.ne', hrpow_pos.ne']; ring
      _ = (G t - μ + μ * (t / τ + (t / τ) ^ α)) / (μ * (t / τ) ^ α) := by rw [hpow_mul]
  have hint_le : ‖∫ x in (0 : ℝ)..t, w x * (G x - μ)‖ ≤
      (∫ x in (0 : ℝ)..t, w x) * (ε * μ / 4) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le ht_pos.le
      (Filter.Eventually.of_forall fun x hx ↦ ?_) (hw_int.mul_const (ε * μ / 4))
    have hw_nonneg : 0 ≤ w x := by
      dsimp only [w]; have : 0 ≤ (t - x) / τ := div_nonneg (sub_nonneg.mpr hx.2) hτ.le; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nonneg]
    exact mul_le_mul_of_nonneg_left (hbound_x x ⟨hx.1.le, hx.2⟩) hw_nonneg
  have htτ_le_rpow : t / τ ≤ (t / τ) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge htτ_pos ht_div_le hα1.le
  have hnum_le : |G t - μ + μ * (t / τ + (t / τ) ^ α)| ≤ (2 * (t / τ) ^ α) * (ε * μ / 4) := by
    rw [hrem_id, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hτ), ← Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left hint_le (one_div_pos.mpr hτ).le
    rw [← mul_assoc, integral_andradeKernel_weight τ hα0 t] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [Real.dist_eq, sub_zero, hquot_id, abs_div, abs_of_pos (mul_pos hμ hrpow_pos)]
  have hdiv_le := div_le_div_of_nonneg_right hnum_le (mul_pos hμ hrpow_pos).le
  have hhalf : ((2 * (t / τ) ^ α) * (ε * μ / 4)) / (μ * (t / τ) ^ α) = ε / 2 := by
    field_simp [hμ.ne', hrpow_pos.ne']; ring
  linarith

/-- The relative error between any continuous solution $G$ of `SatisfiesAndradeVolterraKernel` and
its first-order small-time asymptotic approximation $\mu\bigl(1 - (t / \tau)^\alpha\bigr)$ vanishes
at order $(t / \tau)^\alpha$ as $t \to 0^+$ when $\mu > 0$, $\tau > 0$, and $\alpha \in (0, 1)$. -/
theorem tendsto_volterra_first_order_error
    {μ τ α T : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα : α ∈ Ioo 0 1) (hT : 0 < T)
    (hG : SatisfiesAndradeVolterraKernel μ τ α G) (hcont : ContinuousOn G (Icc 0 T)) :
    Tendsto (fun t ↦ (G t - μ * (1 - (t / τ) ^ α)) / (t / τ) ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_sub_div_rpow_of_satisfiesAndradeVolterraKernel hμ hτ hα hT hG hcont
  have hcomb : Tendsto (fun t ↦ μ * ((G t - μ) / (μ * (t / τ) ^ α) + 1)) (𝓝[>] 0)
      (𝓝 (μ * (-1 + 1))) := (hlim.add tendsto_const_nhds).const_mul μ
  simp only [neg_add_cancel, mul_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hrpow_pos : 0 < (t / τ) ^ α := Real.rpow_pos_of_pos (div_pos ht hτ) α
  field_simp [hμ.ne', hrpow_pos.ne']; ring

/-- For $\mu > 0$, $\tau > 0$, $\alpha \in (0, 1)$, and any solution $G$ of
`SatisfiesAndradeVolterraKernel` that is continuous on $[0, T]$ ($T > 0$), the initial difference
quotient $(G(t) - G(0)) / t$ diverges to $-\infty$ as $t \to 0^+$. -/
theorem tendsto_slope_zero_atBot_of_satisfiesAndradeVolterraKernel
    {μ τ α T : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα : α ∈ Ioo 0 1) (hT : 0 < T)
    (hG : SatisfiesAndradeVolterraKernel μ τ α G) (hcont : ContinuousOn G (Icc 0 T)) :
    Tendsto (fun t ↦ (G t - G 0) / t) (𝓝[>] 0) atBot := by
  rcases hα with ⟨hα0, hα1⟩
  have hlim := tendsto_sub_div_rpow_of_satisfiesAndradeVolterraKernel hμ hτ ⟨hα0, hα1⟩ hT hG hcont
  have hfac1 : Tendsto (fun t ↦ (μ / τ) * ((G t - μ) / (μ * (t / τ) ^ α)))
      (𝓝[>] 0) (𝓝 (-(μ / τ))) := by
    simpa only [mul_neg, mul_one] using hlim.const_mul (μ / τ)
  have hrpow_zero : Tendsto (fun t : ℝ ↦ (t / τ) ^ (1 - α)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_div_rpow_sub_nhdsGT_zero (sub_pos.mpr hα1))
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact
        Real.rpow_pos_of_pos (div_pos ht hτ) (1 - α))
  have hprod : Tendsto
      (fun t ↦ ((μ / τ) * ((G t - μ) / (μ * (t / τ) ^ α))) * ((t / τ) ^ (1 - α))⁻¹)
      (𝓝[>] 0) atBot :=
    Tendsto.neg_mul_atTop (neg_lt_zero.mpr (div_pos hμ hτ)) hfac1
      (tendsto_inv_nhdsGT_zero.comp hrpow_zero)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htτ_pos : 0 < t / τ := div_pos ht hτ
  have hrpow1 : 0 < (t / τ) ^ α := Real.rpow_pos_of_pos htτ_pos α
  have hrpow2 : 0 < (t / τ) ^ (1 - α) := Real.rpow_pos_of_pos htτ_pos (1 - α)
  have hpow_mul : (t / τ) ^ α * (t / τ) ^ (1 - α) = t / τ := by
    rw [← Real.rpow_add htτ_pos, add_sub_cancel, Real.rpow_one]
  rw [satisfiesAndradeVolterraKernel_eval_zero hG]
  calc
    μ / τ * ((G t - μ) / (μ * (t / τ) ^ α)) * ((t / τ) ^ (1 - α))⁻¹ =
        (μ * (G t - μ)) / (μ * τ * ((t / τ) ^ α * (t / τ) ^ (1 - α))) := by
      field_simp [hμ.ne', hτ.ne', hrpow1.ne', hrpow2.ne']
    _ = (μ * (G t - μ)) / (μ * (τ * (t / τ))) := by rw [hpow_mul, mul_assoc]
    _ = (G t - μ) / t := by rw [mul_div_cancel₀ _ hτ.ne', mul_div_mul_left _ _ hμ.ne']

end Papers.arxiv_2408_06369
