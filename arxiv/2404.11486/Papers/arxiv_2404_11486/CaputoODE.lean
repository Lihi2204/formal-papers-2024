module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "On the non-local problem for Boussinesq type fractional equation",
   arXiv:2404.11486 (v1), https://arxiv.org/abs/2404.11486. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Caputo Fractional Differential Equation Calculus and Uniqueness

Formalizes the left-sided Caputo fractional derivative $D_t^\alpha$ of order $\alpha \in (1, 2)$ on
Banach spaces, its commutation with continuous linear operators, the fractional calculus of the
Mittag-Leffler fundamental modes $E_{\alpha, 1}(w t^\alpha)$ and $t E_{\alpha, 2}(w t^\alpha)$, and
the general representation and uniqueness theory (both $C^1([0, T]; E)$ and endpoint-free
$C([0, T]; E)$ formulations) for the homogeneous fractional differential equation
$D_t^\alpha h(t) = w \cdot h(t)$ under standard Lean axioms for R. Ashurov, Y. Fayziev, and
M. Khudoykulova, *On the non-local problem for Boussinesq type fractional equation*
(`arXiv:2404.11486v1`).

## Main declarations

- **Order-$\alpha$ Caputo derivative ($\alpha \in (1, 2)$) and continuous linear map commutation**:
  `caputoDerivBoussinesq`, `caputoDerivBoussinesq_def`, `caputoDerivBoussinesq_of_nonpos`,
  `caputoDerivBoussinesq_eq_integral`, `ContinuousLinearMap.iteratedDeriv_two_comp_of_Ioo`,
  `ContinuousLinearMap.riemannLiouvilleIntegrable_iteratedDeriv_two_comp`,
  `ContinuousLinearMap.map_caputoDerivBoussinesq`.
- **Integrals, derivatives, and Riemann-Liouville action on Mittag-Leffler modes**:
  `integral_mittagLeffler_one`, `integral_mul_mittagLeffler_two`,
  `contDiffOn_mittagLeffler_one_rpow`, `contDiffOn_mul_mittagLeffler_two_rpow`,
  `iteratedDeriv_two_mittagLeffler_one_rpow`, `iteratedDeriv_two_mul_mittagLeffler_two_rpow`,
  `riemannLiouvilleIntegrable_rpow_mul_mittagLeffler`,
  `riemannLiouvilleIntegral_rpow_mul_mittagLeffler`,
  `riemannLiouvilleIntegrable_iteratedDeriv_two_mittagLeffler_one`,
  `riemannLiouvilleIntegrable_iteratedDeriv_two_mul_mittagLeffler_two`.
- **Forward eigenmode identities and homogeneous Caputo ODE uniqueness on $[0, T]$**:
  `caputoDerivBoussinesq_mittagLeffler_one`, `caputoDerivBoussinesq_mul_mittagLeffler_two`,
  `caputoDerivBoussinesq_mittagLeffler_linear_comb`,
  `eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq`,
  `exists_eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq_Ioo`.

## Source correspondence

* `main.tex` (`arXiv:2404.11486v1`):
  - Section 1 (`\label{def0}`, lines 103–111):
    `caputoDerivBoussinesq`, `caputoDerivBoussinesq_def`, `caputoDerivBoussinesq_eq_integral`,
    `ContinuousLinearMap.map_caputoDerivBoussinesq`.
  - Section 3 (`\label{yorm}`, `\label{sol1}`, `\label{eq3}`, lines 340–367):
    `integral_mittagLeffler_one`, `integral_mul_mittagLeffler_two`,
    `caputoDerivBoussinesq_mittagLeffler_one`, `caputoDerivBoussinesq_mul_mittagLeffler_two`,
    `caputoDerivBoussinesq_mittagLeffler_linear_comb`,
    `eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq`,
    `exists_eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq_Ioo`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2404_11486

/-! ### Order-$\alpha$ Caputo Derivative ($\alpha \in (1, 2)$) and Linear Operator Commutation -/

section CaputoDefAndLinear

/-- Left-sided Caputo fractional derivative $D_t^\alpha h(t)$ of order $\alpha \in (1, 2)$ anchored
at $0$, defined as `MeasureTheory.caputoDerivOrder 2 α 0 h t`. -/
noncomputable def caputoDerivBoussinesq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  MeasureTheory.caputoDerivOrder 2 α 0 h t

/-- Definitional unfolding of `caputoDerivBoussinesq`. -/
theorem caputoDerivBoussinesq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (h : ℝ → E) (t : ℝ) :
    caputoDerivBoussinesq α h t = MeasureTheory.caputoDerivOrder 2 α 0 h t :=
  rfl

/-- Whenever $t \le 0$, `caputoDerivBoussinesq α h t` vanishes. -/
@[simp, grind =]
theorem caputoDerivBoussinesq_of_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (h : ℝ → E) {t : ℝ} (ht : t ≤ 0) :
    caputoDerivBoussinesq α h t = 0 :=
  MeasureTheory.caputoDerivOrder_of_le ht h

/-- Explicit Bochner integral representation of `caputoDerivBoussinesq`:
$D_t^\alpha h(t) = \Gamma(2 - \alpha)^{-1} \int_{(0, t)} (t - \xi)^{1 - \alpha} h''(\xi)\,
\mathrm{d}\xi$. -/
theorem caputoDerivBoussinesq_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (h : ℝ → E) (t : ℝ) :
    caputoDerivBoussinesq α h t =
      (Real.Gamma (2 - α))⁻¹ • ∫ ξ in Ioo 0 t, (t - ξ) ^ (1 - α) • iteratedDeriv 2 h ξ := by
  rw [caputoDerivBoussinesq_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat,
    MeasureTheory.riemannLiouvilleIntegral_def, ← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
  rw [smul_smul, show (2 : ℝ) - α - 1 = 1 - α by ring, div_eq_inv_mul]

/-- If $h : \mathbb{R} \to E$ and `deriv h` are differentiable on an open interval $(a, b)$ and
$L : E \to_L[\mathbb{R}] F$ is a continuous $\mathbb{R}$-linear map, then $L \circ h$ and
`deriv (L ∘ h)` are differentiable on $(a, b)$ with
`iteratedDeriv 2 (L ∘ h) ξ = L (iteratedDeriv 2 h ξ)` for all $\xi \in (a, b)$. -/
theorem ContinuousLinearMap.iteratedDeriv_two_comp_of_Ioo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {h : ℝ → E} {a b : ℝ}
    (hDiff : ∀ ξ ∈ Ioo a b, DifferentiableAt ℝ h ξ ∧ DifferentiableAt ℝ (deriv h) ξ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo a b) :
    (DifferentiableAt ℝ (L ∘ h) ξ ∧ DifferentiableAt ℝ (deriv (L ∘ h)) ξ) ∧
      iteratedDeriv 2 (L ∘ h) ξ = L (iteratedDeriv 2 h ξ) := by
  have hd1_at : ∀ s ∈ Ioo a b, HasDerivAt (L ∘ h) (L (deriv h s)) s :=
    fun s hs ↦ L.hasFDerivAt.comp_hasDerivAt s (hDiff s hs).1.hasDerivAt
  have hd1_ev : deriv (L ∘ h) =ᶠ[𝓝 ξ] (L ∘ deriv h) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with s hs using (hd1_at s hs).deriv
  have hd2 : HasDerivAt (deriv (L ∘ h)) (L (deriv (deriv h) ξ)) ξ :=
    (L.hasFDerivAt.comp_hasDerivAt ξ (hDiff ξ hξ).2.hasDerivAt).congr_of_eventuallyEq hd1_ev
  refine ⟨⟨(hd1_at ξ hξ).differentiableAt, hd2.differentiableAt⟩, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]

/-- Continuous $\mathbb{R}$-linear maps preserve `MeasureTheory.RiemannLiouvilleIntegrable` of
order $2 - \alpha$ for second derivatives on $(0, t)$. -/
theorem ContinuousLinearMap.riemannLiouvilleIntegrable_iteratedDeriv_two_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {h : ℝ → E} {α t : ℝ}
    (hDiff : ∀ ξ ∈ Ioo 0 t, DifferentiableAt ℝ h ξ ∧ DifferentiableAt ℝ (deriv h) ξ)
    (hRL : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 h) t) :
    MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 (L ∘ h)) t := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hRL ⊢
  have hcomp : IntegrableOn
      (fun ξ ↦ L (((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 h ξ))
      (Ioo 0 t) := L.integrable_comp hRL
  refine hcomp.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [L.map_smul, (ContinuousLinearMap.iteratedDeriv_two_comp_of_Ioo L hDiff hξ).2]

/-- Commutation of a continuous $\mathbb{R}$-linear map $L : E \to_L[\mathbb{R}] F$ between real
Banach spaces with `caputoDerivBoussinesq`: if $h$ and `deriv h` are differentiable on $(0, t)$
and `iteratedDeriv 2 h` is Riemann-Liouville integrable of order $2 - \alpha$ at $t$, then
$D_t^\alpha (L \circ h)(t) = L (D_t^\alpha h(t))$. -/
theorem ContinuousLinearMap.map_caputoDerivBoussinesq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {h : ℝ → E} {α t : ℝ}
    (hDiff : ∀ ξ ∈ Ioo 0 t, DifferentiableAt ℝ h ξ ∧ DifferentiableAt ℝ (deriv h) ξ)
    (hRL : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 h) t) :
    caputoDerivBoussinesq α (L ∘ h) t = L (caputoDerivBoussinesq α h t) := by
  rw [caputoDerivBoussinesq_def, caputoDerivBoussinesq_def, MeasureTheory.caputoDerivOrder_def,
    MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat, MeasureTheory.riemannLiouvilleIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hRL
  have hcongr : (∫ ξ in Ioo 0 t,
      ((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 (L ∘ h) ξ) =
      ∫ ξ in Ioo 0 t,
        L (((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 h ξ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
    rw [L.map_smul, (ContinuousLinearMap.iteratedDeriv_two_comp_of_Ioo L hDiff hξ).2]
  rw [hcongr, L.integral_comp_comm hRL]

end CaputoDefAndLinear

/-! ### Fractional Calculus of Mittag-Leffler Modes -/

section MittagLefflerModes

/-- Interval integral of the first Mittag-Leffler mode:
$\int_0^T E_{\alpha, 1}(w t^\alpha)\,\mathrm{d}t = T E_{\alpha, 2}(w T^\alpha)$ for $\alpha > 0$
and $T \ge 0$. -/
theorem integral_mittagLeffler_one {α : ℝ} (hα : 0 < α) (w : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.mittagLeffler α 1 (w * t ^ α) =
      T * Real.mittagLeffler α 2 (w * T ^ α) := by
  let F : ℝ → ℝ := fun t ↦ t * Real.mittagLeffler α 2 (w * t ^ α)
  have hcont_F : ContinuousOn F (Icc 0 T) :=
    continuousOn_id.mul
      ((Real.contDiff_mittagLeffler hα 2).continuous.continuousOn.comp
        (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn)
        fun _ _ ↦ mem_univ _)
  have hcont_f : ContinuousOn (fun t : ℝ ↦ Real.mittagLeffler α 1 (w * t ^ α)) (Icc 0 T) :=
    (Real.contDiff_mittagLeffler hα 1).continuous.continuousOn.comp
      (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn)
      fun _ _ ↦ mem_univ _
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt F (Real.mittagLeffler α 1 (w * t ^ α)) t := by
    intro t ht
    have hd := Real.hasDerivAt_rpow_mul_prabhakar hα 2 1 w ht.1
    have hfun : (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 1 (w * s ^ α)) =ᶠ[𝓝 t] F := by
      filter_upwards [Ioi_mem_nhds ht.1] with s _
      dsimp only [F]
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.prabhakar_one_gamma]
    refine (hd.congr_of_eventuallyEq hfun.symm).congr_deriv ?_
    rw [show (2 : ℝ) - 2 = 0 by ring, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_zero, one_mul,
      Real.prabhakar_one_gamma]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_F hderiv
    (hcont_f.intervalIntegrable_of_Icc hT)]
  simp [F]

/-- Interval integral of the second Mittag-Leffler mode:
$\int_0^T t E_{\alpha, 2}(w t^\alpha)\,\mathrm{d}t = T^2 E_{\alpha, 3}(w T^\alpha)$ for $\alpha > 0$
and $T \ge 0$. -/
theorem integral_mul_mittagLeffler_two {α : ℝ} (hα : 0 < α) (w : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t * Real.mittagLeffler α 2 (w * t ^ α) =
      T ^ 2 * Real.mittagLeffler α 3 (w * T ^ α) := by
  let F : ℝ → ℝ := fun t ↦ t ^ 2 * Real.mittagLeffler α 3 (w * t ^ α)
  have hcont_F : ContinuousOn F (Icc 0 T) :=
    (continuousOn_id.pow 2).mul
      ((Real.contDiff_mittagLeffler hα 3).continuous.continuousOn.comp
        (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn)
        fun _ _ ↦ mem_univ _)
  have hcont_f : ContinuousOn (fun t : ℝ ↦ t * Real.mittagLeffler α 2 (w * t ^ α)) (Icc 0 T) :=
    continuousOn_id.mul
      ((Real.contDiff_mittagLeffler hα 2).continuous.continuousOn.comp
        (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn)
        fun _ _ ↦ mem_univ _)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt F (t * Real.mittagLeffler α 2 (w * t ^ α)) t := by
    intro t ht
    have hd := Real.hasDerivAt_rpow_mul_prabhakar hα 3 1 w ht.1
    have hfun : (fun s : ℝ ↦ s ^ ((3 : ℝ) - 1) * Real.prabhakar α 3 1 (w * s ^ α)) =ᶠ[𝓝 t] F := by
      filter_upwards [Ioi_mem_nhds ht.1] with s _
      dsimp only [F]
      rw [show (3 : ℝ) - 1 = 2 by ring, Real.rpow_two, Real.prabhakar_one_gamma]
    refine (hd.congr_of_eventuallyEq hfun.symm).congr_deriv ?_
    rw [show (3 : ℝ) - 2 = 1 by ring, show (3 : ℝ) - 1 = 2 by ring, Real.rpow_one,
      Real.prabhakar_one_gamma]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_F hderiv
    (hcont_f.intervalIntegrable_of_Icc hT)]
  simp [F]

/-- Smoothness of $s \mapsto E_{\alpha, 1}(w s^\alpha)$ on $(0, \infty)$ for $\alpha > 0$. -/
theorem contDiffOn_mittagLeffler_one_rpow {α : ℝ} (hα : 0 < α) (w : ℝ) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ Real.mittagLeffler α 1 (w * s ^ α)) (Ioi 0) := by
  refine (Real.contDiff_mittagLeffler hα 1).comp_contDiffOn ?_
  exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun s hs ↦ (mem_Ioi.mp hs).ne')

/-- Smoothness of $s \mapsto s E_{\alpha, 2}(w s^\alpha)$ on $(0, \infty)$ for $\alpha > 0$. -/
theorem contDiffOn_mul_mittagLeffler_two_rpow {α : ℝ} (hα : 0 < α) (w : ℝ) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (w * s ^ α)) (Ioi 0) := by
  refine contDiffOn_id.mul ((Real.contDiff_mittagLeffler hα 2).comp_contDiffOn ?_)
  exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun s hs ↦ (mem_Ioi.mp hs).ne')

/-- Second derivative of $s \mapsto E_{\alpha, 1}(w s^\alpha)$ on $(0, \infty)$:
$\frac{\mathrm{d}^2}{\mathrm{d}\xi^2} E_{\alpha, 1}(w \xi^\alpha) =
w \xi^{\alpha - 2} E_{\alpha, \alpha - 1}(w \xi^\alpha)$. -/
theorem iteratedDeriv_two_mittagLeffler_one_rpow {α : ℝ} (hα : 0 < α) (w : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.mittagLeffler α 1 (w * s ^ α)) ξ =
      w * ξ ^ (α - 2) * Real.mittagLeffler α (α - 1) (w * ξ ^ α) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun s : ℝ ↦ Real.mittagLeffler α 1 (w * s ^ α)) =ᶠ[𝓝 ξ]
      fun s : ℝ ↦ w * (s ^ (α - 1) * Real.prabhakar α α 1 (w * s ^ α)) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα w hs
    have hfun : (fun r : ℝ ↦ Real.mittagLefflerOne α (w * r ^ α)) =
        fun r : ℝ ↦ Real.mittagLeffler α 1 (w * r ^ α) :=
      funext fun r ↦ Real.mittagLefflerOne_def α (w * r ^ α)
    rw [hfun] at hd
    rw [hd.deriv, Real.prabhakar_one_gamma, mul_assoc]
  have hd2 : HasDerivAt (fun s : ℝ ↦ w * (s ^ (α - 1) * Real.prabhakar α α 1 (w * s ^ α)))
      (w * (ξ ^ (α - 2) * Real.prabhakar α (α - 1) 1 (w * ξ ^ α))) ξ :=
    (Real.hasDerivAt_rpow_mul_prabhakar hα α 1 w hξ).const_mul w
  rw [(hd2.congr_of_eventuallyEq hd1).deriv, Real.prabhakar_one_gamma, mul_assoc]

/-- Second derivative of $s \mapsto s E_{\alpha, 2}(w s^\alpha)$ on $(0, \infty)$:
$\frac{\mathrm{d}^2}{\mathrm{d}\xi^2} (\xi E_{\alpha, 2}(w \xi^\alpha)) =
w \xi^{\alpha - 1} E_{\alpha, \alpha}(w \xi^\alpha)$. -/
theorem iteratedDeriv_two_mul_mittagLeffler_two_rpow {α : ℝ} (hα : 0 < α) (w : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) :
    iteratedDeriv 2 (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (w * s ^ α)) ξ =
      w * ξ ^ (α - 1) * Real.mittagLeffler α α (w * ξ ^ α) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (w * s ^ α)) =ᶠ[𝓝 ξ]
      fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    have hd := Real.hasDerivAt_rpow_mul_prabhakar hα 2 1 w hs
    have hfun : (fun r : ℝ ↦ r ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 1 (w * r ^ α)) =ᶠ[𝓝 s]
        fun r : ℝ ↦ r * Real.mittagLeffler α 2 (w * r ^ α) := by
      filter_upwards [Ioi_mem_nhds hs] with r _
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.prabhakar_one_gamma]
    have hderiv_s := (hd.congr_of_eventuallyEq hfun.symm).deriv
    rw [hderiv_s, show (2 : ℝ) - 2 = 0 by ring, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_zero,
      one_mul, Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
  exact ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα w hξ).congr_of_eventuallyEq hd1).deriv

private lemma integrableOn_rpow_sub_rpow_Ioo {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    IntegrableOn (fun ξ : ℝ ↦ (t - ξ) ^ a * ξ ^ b) (Ioo 0 t) := by
  have h0 : IntervalIntegrable (fun ξ : ℝ ↦ |ξ - 0| ^ b * |ξ - t| ^ a) volume 0 t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hb ha
  have h1 : IntegrableOn (fun ξ : ℝ ↦ |ξ - 0| ^ b * |ξ - t| ^ a) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h0
  refine h1.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_zero, abs_of_pos hξ.1, abs_of_neg (sub_neg.mpr hξ.2), neg_sub, mul_comm]

private lemma integral_rpow_sub_rpow_Ioo {a b t : ℝ} (ha : 0 < a) (hb : -1 < b) (ht : 0 < t) :
    ∫ ξ in Ioo 0 t, ((t - ξ) ^ (a - 1) / Real.Gamma a) * ξ ^ b =
      Real.Gamma (b + 1) / Real.Gamma (a + b + 1) * t ^ (a + b) := by
  have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow ha hb ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at h
  simpa only [sub_zero, smul_eq_mul] using h

/-- Riemann-Liouville integrability of order $\gamma > 0$ for the weighted Mittag-Leffler kernel
$\xi \mapsto \xi^{\beta - 1} E_{\alpha, \beta}(w \xi^\alpha)$ on $(0, t)$ when $\alpha > 0$,
$\beta > 0$, and $t > 0$. -/
theorem riemannLiouvilleIntegrable_rpow_mul_mittagLeffler {α γ β : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable γ 0
      (fun ξ : ℝ ↦ ξ ^ (β - 1) * Real.mittagLeffler α β (w * ξ ^ α)) t := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hcont : ContinuousOn (fun ξ : ℝ ↦ Real.mittagLeffler α β (w * ξ ^ α)) (Icc 0 t) :=
    (Real.contDiff_mittagLeffler hα β).continuous.continuousOn.comp
      (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn)
      fun _ _ ↦ mem_univ _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hker : IntegrableOn
      (fun ξ : ℝ ↦ (|M| / Real.Gamma γ) * ((t - ξ) ^ (γ - 1) * ξ ^ (β - 1))) (Ioo 0 t) :=
    (integrableOn_rpow_sub_rpow_Ioo (a := γ - 1) (b := β - 1)
      (by linarith) (by linarith) ht).const_mul (|M| / Real.Gamma γ)
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((t - ξ) ^ (γ - 1) / Real.Gamma γ) • (ξ ^ (β - 1) * Real.mittagLeffler α β (w * ξ ^ α)))
      (volume.restrict (Ioo 0 t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hc1 : ContinuousOn (fun ξ : ℝ ↦ (t - ξ) ^ (γ - 1) / Real.Gamma γ) (Ioo 0 t) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun ξ (hξ : ξ ∈ Ioo 0 t) ↦ Or.inl (sub_pos.mpr hξ.2).ne').div_const _
    have hc2 : ContinuousOn (fun ξ : ℝ ↦ ξ ^ (β - 1)) (Ioo 0 t) :=
      continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Ioo 0 t) ↦ Or.inl hξ.1.ne'
    exact hc1.smul (hc2.mul (hcont.mono Ioo_subset_Icc_self))
  refine hker.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  have hMξ : ‖Real.mittagLeffler α β (w * ξ ^ α)‖ ≤ |M| :=
    (hM ξ (Ioo_subset_Icc_self hξ)).trans (le_abs_self M)
  have htξ_pos : 0 < (t - ξ) ^ (γ - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hξ.2) _
  have hξ_pos : 0 < ξ ^ (β - 1) := Real.rpow_pos_of_pos hξ.1 _
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos htξ_pos,
    abs_of_pos hGγ, abs_mul, abs_of_pos hξ_pos, ← Real.norm_eq_abs]
  calc (t - ξ) ^ (γ - 1) / Real.Gamma γ * (ξ ^ (β - 1) * ‖Real.mittagLeffler α β (w * ξ ^ α)‖)
      ≤ (t - ξ) ^ (γ - 1) / Real.Gamma γ * (ξ ^ (β - 1) * |M|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMξ hξ_pos.le)
          (div_nonneg htξ_pos.le hGγ.le)
    _ = (|M| / Real.Gamma γ) * ((t - ξ) ^ (γ - 1) * ξ ^ (β - 1)) := by ring

/-- Exact Riemann-Liouville fractional integral of order $\gamma > 0$ of the weighted Mittag-Leffler
function $\xi \mapsto \xi^{\beta - 1} E_{\alpha, \beta}(w \xi^\alpha)$ for $\alpha > 0$,
$\beta > 0$, and $t > 0$:
$(I_{0^+}^\gamma [\xi \mapsto \xi^{\beta - 1} E_{\alpha, \beta}(w \xi^\alpha)])(t) =
t^{\gamma + \beta - 1} E_{\alpha, \gamma + \beta}(w t^\alpha)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler {α γ β : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral γ 0
      (fun ξ : ℝ ↦ ξ ^ (β - 1) * Real.mittagLeffler α β (w * ξ ^ α)) t =
      t ^ (γ + β - 1) * Real.mittagLeffler α (γ + β) (w * t ^ α) := by
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F : ℕ → ℝ → ℝ := fun n ξ ↦
    (w ^ n / Real.Gamma (α * (n : ℝ) + β)) *
      (((t - ξ) ^ (γ - 1) / Real.Gamma γ) * ξ ^ (α * (n : ℝ) + β - 1))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hexp : -1 < α * (n : ℝ) + β - 1 := by
      have hnn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg n)
      linarith
    have hker : IntegrableOn (fun ξ : ℝ ↦
        (Real.Gamma γ)⁻¹ * ((t - ξ) ^ (γ - 1) * ξ ^ (α * (n : ℝ) + β - 1))) (Ioo 0 t) :=
      (integrableOn_rpow_sub_rpow_Ioo (a := γ - 1) (b := α * (n : ℝ) + β - 1)
        (by linarith) hexp ht).const_mul (Real.Gamma γ)⁻¹
    have hdiv : IntegrableOn (fun ξ : ℝ ↦
        ((t - ξ) ^ (γ - 1) / Real.Gamma γ) * ξ ^ (α * (n : ℝ) + β - 1)) (Ioo 0 t) := by
      refine hker.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioo
      dsimp only; ring
    exact hdiv.const_mul (w ^ n / Real.Gamma (α * (n : ℝ) + β))
  have hF_eval : ∀ n : ℕ, ∫ ξ, F n ξ ∂μ =
      t ^ (γ + β - 1) * ((w * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (γ + β))) := by
    intro n
    have hpos_G : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    have hexp : -1 < α * (n : ℝ) + β - 1 := by
      have hnn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg n)
      linarith
    dsimp only [F, μ]
    rw [integral_const_mul, integral_rpow_sub_rpow_Ioo hγ hexp ht,
      show α * (n : ℝ) + β - 1 + 1 = α * (n : ℝ) + β by ring,
      show γ + (α * (n : ℝ) + β - 1) + 1 = α * (n : ℝ) + (γ + β) by ring,
      show γ + (α * (n : ℝ) + β - 1) = (γ + β - 1) + α * (n : ℝ) by ring,
      Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast, mul_pow]
    field_simp [hpos_G.ne']
  have hF_norm : ∀ n : ℕ, ∫ ξ, ‖F n ξ‖ ∂μ =
      (|w| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (γ + β)) * t ^ (γ + β - 1) := by
    intro n
    have hpos_G : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    have hexp : -1 < α * (n : ℝ) + β - 1 := by
      have hnn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg n)
      linarith
    have hcongr : ∫ ξ, ‖F n ξ‖ ∂μ =
        (|w| ^ n / Real.Gamma (α * (n : ℝ) + β)) *
          ∫ ξ in Ioo 0 t, ((t - ξ) ^ (γ - 1) / Real.Gamma γ) * ξ ^ (α * (n : ℝ) + β - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hpos_G,
        abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hξ.2) _),
        abs_of_pos hGγ, abs_of_pos (Real.rpow_pos_of_pos hξ.1 _)]
    rw [hcongr, integral_rpow_sub_rpow_Ioo hγ hexp ht,
      show α * (n : ℝ) + β - 1 + 1 = α * (n : ℝ) + β by ring,
      show γ + (α * (n : ℝ) + β - 1) + 1 = α * (n : ℝ) + (γ + β) by ring,
      show γ + (α * (n : ℝ) + β - 1) = α * (n : ℝ) + (γ + β - 1) by ring,
      Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast, mul_pow]
    field_simp [hpos_G.ne']
  have hF_sum : Summable fun n : ℕ ↦ ∫ ξ, ‖F n ξ‖ ∂μ := by
    simp_rw [hF_norm]
    have hs := Real.summable_norm_prabhakar_term hα (γ + β) 1 (|w| * t ^ α)
    refine (hs.mul_right (t ^ (γ + β - 1))).congr fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + (γ + β)) := Real.Gamma_pos_of_pos (by positivity)
    rw [ascPochhammer_eval_one, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity),
      abs_mul, abs_of_pos (by positivity), abs_of_pos hG_pos, abs_pow,
      abs_of_nonneg (by positivity)]
    field_simp [hfac, hG_pos.ne']
  have htsum_eq : ∀ ξ ∈ Ioo 0 t, (∑' n : ℕ, F n ξ) =
      ((t - ξ) ^ (γ - 1) / Real.Gamma γ) • (ξ ^ (β - 1) * Real.mittagLeffler α β (w * ξ ^ α)) := by
    intro ξ hξ
    have hml := (Real.hasSum_mittagLeffler hα β (w * ξ ^ α)).mul_left
      (((t - ξ) ^ (γ - 1) / Real.Gamma γ) * ξ ^ (β - 1))
    rw [smul_eq_mul, ← mul_assoc]
    refine (hml.congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [F]
    rw [mul_pow, ← Real.rpow_natCast (ξ ^ α) n, ← Real.rpow_mul hξ.1.le]
    have hpow : ξ ^ (β - 1) * ξ ^ (α * (n : ℝ)) = ξ ^ (α * (n : ℝ) + β - 1) := by
      rw [← Real.rpow_add hξ.1]; congr 1; ring
    rw [← hpow]; ring
  have hdom := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hcongr_rhs : (∫ ξ, (∑' n : ℕ, F n ξ) ∂μ) =
      MeasureTheory.riemannLiouvilleIntegral γ 0
        (fun ξ : ℝ ↦ ξ ^ (β - 1) * Real.mittagLeffler α β (w * ξ ^ α)) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ by
      simpa only [sub_zero] using htsum_eq ξ hξ
  rw [hcongr_rhs] at hdom
  simp_rw [hF_eval] at hdom
  exact hdom.unique
    ((Real.hasSum_mittagLeffler hα (γ + β) (w * t ^ α)).mul_left (t ^ (γ + β - 1)))

/-- Riemann-Liouville integrability of order $2 - \alpha$ of
$\xi \mapsto \frac{\mathrm{d}^2}{\mathrm{d}\xi^2} E_{\alpha, 1}(w \xi^\alpha)$ on $(0, t)$ for
$\alpha \in (1, 2)$ and $t > 0$. -/
theorem riemannLiouvilleIntegrable_iteratedDeriv_two_mittagLeffler_one {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0
      (iteratedDeriv 2 (fun s : ℝ ↦ Real.mittagLeffler α 1 (w * s ^ α))) t := by
  have hα0 : 0 < α := by linarith
  have hint := (riemannLiouvilleIntegrable_rpow_mul_mittagLeffler hα0
    (by linarith : 0 < 2 - α) (sub_pos.mpr hα1) w ht).smul w
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint ⊢
  refine hint.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
  dsimp only [Pi.smul_apply]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, iteratedDeriv_two_mittagLeffler_one_rpow hα0 w hξ.1,
    show α - 1 - 1 = α - 2 by ring]
  ring

/-- Riemann-Liouville integrability of order $2 - \alpha$ of
$\xi \mapsto \frac{\mathrm{d}^2}{\mathrm{d}\xi^2} (\xi E_{\alpha, 2}(w \xi^\alpha))$ on $(0, t)$
for $\alpha \in (1, 2)$ and $t > 0$. -/
theorem riemannLiouvilleIntegrable_iteratedDeriv_two_mul_mittagLeffler_two {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0
      (iteratedDeriv 2 (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (w * s ^ α))) t := by
  have hα0 : 0 < α := by linarith
  have hint := (riemannLiouvilleIntegrable_rpow_mul_mittagLeffler hα0
    (by linarith : 0 < 2 - α) hα0 w ht).smul w
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint ⊢
  refine hint.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
  dsimp only [Pi.smul_apply]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul,
    iteratedDeriv_two_mul_mittagLeffler_two_rpow hα0 w hξ.1]
  ring

/-- Caputo eigenmode identity for the first Mittag-Leffler solution: for $\alpha \in (1, 2)$,
$w \in \mathbb{R}$, and $t > 0$,
$D_t^\alpha [s \mapsto E_{\alpha, 1}(w s^\alpha)](t) = w E_{\alpha, 1}(w t^\alpha)$. -/
theorem caputoDerivBoussinesq_mittagLeffler_one {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (w : ℝ)
    {t : ℝ} (ht : 0 < t) :
    caputoDerivBoussinesq α (fun s : ℝ ↦ Real.mittagLeffler α 1 (w * s ^ α)) t =
      w * Real.mittagLeffler α 1 (w * t ^ α) := by
  have hα0 : 0 < α := by linarith
  rw [caputoDerivBoussinesq_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
      (iteratedDeriv 2 (fun s : ℝ ↦ Real.mittagLeffler α 1 (w * s ^ α))) t =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (w • fun ξ : ℝ ↦ ξ ^ ((α - 1) - 1) * Real.mittagLeffler α (α - 1) (w * ξ ^ α)) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun ξ hξ ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [smul_eq_mul, iteratedDeriv_two_mittagLeffler_one_rpow hα0 w hξ.1,
      show α - 1 - 1 = α - 2 by ring, mul_assoc]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 (by linarith) (sub_pos.mpr hα1) w ht,
    show 2 - α + (α - 1) - 1 = 0 by ring, show 2 - α + (α - 1) = 1 by ring, Real.rpow_zero,
    one_mul]

/-- Caputo eigenmode identity for the second Mittag-Leffler solution: for $\alpha \in (1, 2)$,
$w \in \mathbb{R}$, and $t > 0$,
$D_t^\alpha [s \mapsto s E_{\alpha, 2}(w s^\alpha)](t) = w t E_{\alpha, 2}(w t^\alpha)$. -/
theorem caputoDerivBoussinesq_mul_mittagLeffler_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (w : ℝ)
    {t : ℝ} (ht : 0 < t) :
    caputoDerivBoussinesq α (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (w * s ^ α)) t =
      w * t * Real.mittagLeffler α 2 (w * t ^ α) := by
  have hα0 : 0 < α := by linarith
  rw [caputoDerivBoussinesq_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
      (iteratedDeriv 2 (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (w * s ^ α))) t =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (w • fun ξ : ℝ ↦ ξ ^ (α - 1) * Real.mittagLeffler α α (w * ξ ^ α)) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun ξ hξ ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [smul_eq_mul, iteratedDeriv_two_mul_mittagLeffler_two_rpow hα0 w hξ.1, mul_assoc]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 (by linarith) hα0 w ht,
    show 2 - α + α - 1 = 1 by ring, show 2 - α + α = 2 by ring, Real.rpow_one, mul_assoc]

/-- General homogeneous Caputo ODE forward theorem: for $\alpha \in (1, 2)$, $w \in \mathbb{R}$,
any real Banach space $E$, and vectors $a, b \in E$, the linear combination
$h(s) = E_{\alpha, 1}(w s^\alpha) \cdot a + (s E_{\alpha, 2}(w s^\alpha)) \cdot b$ satisfies
$D_t^\alpha h(t) = w \cdot h(t)$ for all $t > 0$. -/
theorem caputoDerivBoussinesq_mittagLeffler_linear_comb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (w : ℝ) (a b : E)
    {t : ℝ} (ht : 0 < t) :
    caputoDerivBoussinesq α
      (fun s : ℝ ↦
        Real.mittagLeffler α 1 (w * s ^ α) • a +
          (s * Real.mittagLeffler α 2 (w * s ^ α)) • b) t =
      w • (Real.mittagLeffler α 1 (w * t ^ α) • a +
        (t * Real.mittagLeffler α 2 (w * t ^ α)) • b) := by
  let f₁ : ℝ → ℝ := fun s ↦ Real.mittagLeffler α 1 (w * s ^ α)
  let f₂ : ℝ → ℝ := fun s ↦ s * Real.mittagLeffler α 2 (w * s ^ α)
  have hα0 : 0 < α := by linarith
  have hf₁ : ContDiffOn ℝ ∞ f₁ (Ioi 0) := contDiffOn_mittagLeffler_one_rpow hα0 w
  have hf₂ : ContDiffOn ℝ ∞ f₂ (Ioi 0) := contDiffOn_mul_mittagLeffler_two_rpow hα0 w
  have hdf₁ : ContDiffOn ℝ ∞ (deriv f₁) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf₁).2
  have hdf₂ : ContDiffOn ℝ ∞ (deriv f₂) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf₂).2
  have hiter : ∀ ξ > (0 : ℝ),
      iteratedDeriv 2 (fun s : ℝ ↦ f₁ s • a + f₂ s • b) ξ =
        iteratedDeriv 2 f₁ ξ • a + iteratedDeriv 2 f₂ ξ • b := by
    intro ξ hξ
    have hd1 : deriv (fun s : ℝ ↦ f₁ s • a + f₂ s • b) =ᶠ[𝓝 ξ]
        fun s : ℝ ↦ deriv f₁ s • a + deriv f₂ s • b := by
      filter_upwards [Ioi_mem_nhds hξ] with s hs
      have h1 := ((hf₁.differentiableOn (by simp)) s hs).differentiableAt (Ioi_mem_nhds hs)
      have h2 := ((hf₂.differentiableOn (by simp)) s hs).differentiableAt (Ioi_mem_nhds hs)
      exact ((h1.hasDerivAt.smul_const a).add (h2.hasDerivAt.smul_const b)).deriv
    have h1' : DifferentiableAt ℝ (deriv f₁) ξ :=
      ((hdf₁.differentiableOn (by simp)) ξ hξ).differentiableAt (Ioi_mem_nhds hξ)
    have h2' : DifferentiableAt ℝ (deriv f₂) ξ :=
      ((hdf₂.differentiableOn (by simp)) ξ hξ).differentiableAt (Ioi_mem_nhds hξ)
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (((h1'.hasDerivAt.smul_const a).add (h2'.hasDerivAt.smul_const b)).congr_of_eventuallyEq
      hd1).deriv
  have hint₁ := riemannLiouvilleIntegrable_iteratedDeriv_two_mittagLeffler_one hα1 hα2 w ht
  have hint₂ := riemannLiouvilleIntegrable_iteratedDeriv_two_mul_mittagLeffler_two hα1 hα2 w ht
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint₁ hint₂
  rw [caputoDerivBoussinesq_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat,
    MeasureTheory.riemannLiouvilleIntegral_def]
  have hcongr : (∫ ξ in Ioo 0 t,
      ((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) •
        iteratedDeriv 2 (fun s : ℝ ↦ f₁ s • a + f₂ s • b) ξ) =
      (∫ ξ in Ioo 0 t,
        (((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 f₁ ξ) • a +
          (((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 f₂ ξ) • b) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
    rw [hiter ξ hξ.1, smul_add, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
  rw [hcongr, integral_add (hint₁.smul_const a) (hint₂.smul_const b), integral_smul_const,
    integral_smul_const]
  have hc₁ := caputoDerivBoussinesq_mittagLeffler_one hα1 hα2 w ht
  have hc₂ := caputoDerivBoussinesq_mul_mittagLeffler_two hα1 hα2 w ht
  rw [caputoDerivBoussinesq_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat,
    MeasureTheory.riemannLiouvilleIntegral_def] at hc₁ hc₂
  change (∫ ξ in Ioo 0 t, ((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 f₁ ξ) •
      a + (∫ ξ in Ioo 0 t, ((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 f₂ ξ) •
        b = _
  rw [hc₁, hc₂, smul_add, smul_smul, smul_smul, mul_assoc]

end MittagLefflerModes

/-! ### Volterra Inversion and Uniqueness of Homogeneous Caputo ODE Solutions -/

section CaputoUniqueness

/-- Semigroup identity $I_{0^+}^\alpha I_{0^+}^{2 - \alpha} f(t) = I_{0^+}^2 f(t)$ on $(0, t)$ for
any $f : \mathbb{R} \to E$ integrable on $(0, t)$ when $\alpha \in (1, 2)$. -/
private lemma riemannLiouvilleIntegral_comp_two_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α t : ℝ} {f : ℝ → E} (hα1 : 1 < α) (hα2 : α < 2)
    (hf : IntegrableOn f (Ioo 0 t)) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 f) t =
      MeasureTheory.riemannLiouvilleIntegral 2 0 f t := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 - α := by linarith
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → E := S.indicator fun p ↦
    (((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (1 - α) / Real.Gamma (2 - α))) • f p.2
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (1 - α) / Real.Gamma (2 - α) :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    have hf_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (hm1.mul hm2).aestronglyMeasurable.smul hf_snd
  have hK_swap_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) :=
    hK_meas.comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hpull : ∀ ξ ∈ Ioo 0 t,
      ∫ s in Ioo ξ t, ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α)) = t - ξ := by
    intro ξ hξ
    have hp : ∫ s in Ioo ξ t,
        ((t - s) ^ (α - 1) / Real.Gamma α) * ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α)) =
        (Real.Gamma (2 - α))⁻¹ *
          MeasureTheory.riemannLiouvilleIntegral α ξ (fun s ↦ (s - ξ) ^ ((2 - α) - 1)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, show (2 : ℝ) - α - 1 = 1 - α by ring]; ring
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [hp, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) hξ.2,
      show 2 - α - 1 + 1 = 2 - α by ring, show α + (2 - α - 1) + 1 = 2 by ring,
      show α + (2 - α - 1) = 1 by ring, hG2, div_one, Real.rpow_one]
    field_simp [hG2α.ne']
  have hK_swap_int : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_swap_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have hsub : Ioo ξ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hξ.1.le
      have hker : IntegrableOn (fun s : ℝ ↦
          ((t - s) ^ (α - 1) / Real.Gamma α) * ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α)))
          (Ioo ξ t) := by
        have h0 : IntervalIntegrable (fun s : ℝ ↦ |s - ξ| ^ (1 - α) * |s - t| ^ (α - 1))
            volume ξ t :=
          TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
        have h1 : IntegrableOn
            (fun s : ℝ ↦ (Real.Gamma α * Real.Gamma (2 - α))⁻¹ *
              (|s - ξ| ^ (1 - α) * |s - t| ^ (α - 1))) (Ioo ξ t) :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hξ.2.le).mp h0).const_mul
            ((Real.Gamma α * Real.Gamma (2 - α))⁻¹)
        refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
        dsimp only
        rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_neg (sub_neg.mpr hs.2), neg_sub]
        ring
      have hind : Integrable ((Ioo ξ t).indicator fun s ↦
          (((t - s) ^ (α - 1) / Real.Gamma α) * ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α))) • f ξ)
          μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact hker.smul_const (f ξ)
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hξs : ξ < s
      · have hmem : s ∈ Ioo ξ t := ⟨hξs, hs.2⟩
        simp [K, S, hξs, indicator_of_mem hmem]
      · simp [K, S, hξs]
    · have hdom : Integrable (fun ξ : ℝ ↦ t * ‖f ξ‖) μ := hf.norm.const_mul t
      refine hdom.mono' hK_swap_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have hsub : Ioo ξ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hξ.1.le
      dsimp only [Prod.swap]
      have hnn : 0 ≤ ∫ s, ‖K (s, ξ)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have heq_norm : ∫ s, ‖K (s, ξ)‖ ∂μ =
          (∫ s in Ioo ξ t,
            ((t - s) ^ (α - 1) / Real.Gamma α) * ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α))) *
            ‖f ξ‖ := by
        calc ∫ s, ‖K (s, ξ)‖ ∂μ
            = ∫ s, (Ioo ξ t).indicator (fun s ↦
                (((t - s) ^ (α - 1) / Real.Gamma α) *
                  ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α))) * ‖f ξ‖) s ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              by_cases hξs : ξ < s
              · have hmem : s ∈ Ioo ξ t := ⟨hξs, hs.2⟩
                have hts : 0 < t - s := sub_pos.mpr hs.2
                have hsξ : 0 < s - ξ := sub_pos.mpr hξs
                simp [K, S, hξs, indicator_of_mem hmem, norm_smul,
                  abs_of_pos (Real.rpow_pos_of_pos hts _),
                  abs_of_pos (Real.rpow_pos_of_pos hsξ _), abs_of_pos hGα, abs_of_pos hG2α]
              · simp [K, S, hξs]
          _ = _ := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
              integral_mul_const]
      rw [heq_norm, hpull ξ hξ]
      exact mul_le_mul_of_nonneg_right (by linarith [hξ.1]) (norm_nonneg _)
  have hK_int : Integrable K (μ.prod μ) := by
    have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable
      hK_swap_int
    simpa [Function.comp_def] using h
  have hlhs : MeasureTheory.riemannLiouvilleIntegral α 0
      (MeasureTheory.riemannLiouvilleIntegral (2 - α) 0 f) t =
      ∫ s, ∫ ξ, K (s, ξ) ∂μ ∂μ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
    have hslice : ∫ ξ, K (s, ξ) ∂μ = ∫ ξ, (Ioo 0 s).indicator
        (fun ξ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) •
          (((s - ξ) ^ (1 - α) / Real.Gamma (2 - α)) • f ξ)) ξ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      by_cases hξs : ξ < s
      · have hmem : ξ ∈ Ioo 0 s := ⟨hξ.1, hξs⟩
        simp [K, S, hξs, indicator_of_mem hmem, smul_smul]
      · simp [K, S, hξs]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_smul, MeasureTheory.riemannLiouvilleIntegral_def]
    simp only [show (2 : ℝ) - α - 1 = 1 - α by ring]
  have hrhs : ∫ ξ, ∫ s, K (s, ξ) ∂μ ∂μ = MeasureTheory.riemannLiouvilleIntegral 2 0 f t := by
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
    have hsub : Ioo ξ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hξ.1.le
    have hslice : ∫ s, K (s, ξ) ∂μ = ∫ s, (Ioo ξ t).indicator
        (fun s ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
          ((s - ξ) ^ (1 - α) / Real.Gamma (2 - α))) • f ξ) s ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hξs : ξ < s
      · have hmem : s ∈ Ioo ξ t := ⟨hξs, hs.2⟩
        simp [K, S, hξs, indicator_of_mem hmem]
      · simp [K, S, hξs]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_smul_const, hpull ξ hξ, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one,
      hG2, div_one]
  have hOn : IntegrableOn K (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
    rwa [IntegrableOn, ← Measure.prod_restrict]
  have hOn_swap : IntegrableOn (fun p : ℝ × ℝ ↦ K p.swap) (Ioo 0 t ×ˢ Ioo 0 t)
      (volume.prod volume) := by
    rwa [IntegrableOn, ← Measure.prod_restrict]
  rw [hlhs]
  change ∫ s in Ioo 0 t, ∫ ξ in Ioo 0 t, K (s, ξ) = _
  rw [← setIntegral_prod K hOn, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hOn_swap]
  exact hrhs

/-- Second-order Taylor remainder in Riemann-Liouville form: for $h \in C^1([0, T]; E)$ twice
differentiable on $(0, T)$ with $h'' \in L^1(0, T; E)$,
$I_{0^+}^2 h''(t) = h(t) - h(0) - t \cdot h'(0^+)$ for all $t \in (0, T)$. -/
private lemma riemannLiouvilleIntegral_two_iteratedDeriv_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {h : ℝ → E}
    (hC1 : ContDiffOn ℝ 1 h (Icc 0 T))
    (hDiff2 : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (deriv h) s)
    (hInt2 : IntegrableOn (iteratedDeriv 2 h) (Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MeasureTheory.riemannLiouvilleIntegral 2 0 (iteratedDeriv 2 h) t =
      h t - h 0 - t • derivWithin h (Icc 0 T) 0 := by
  let g : ℝ → E := derivWithin h (Icc 0 T)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    hC1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hg_eq : ∀ s ∈ Ioo 0 T, g s = deriv h s :=
    fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hg_int : ∫ s in Ioo 0 t, g s = h t - h 0 := by
    have hderiv_h : ∀ s ∈ Ioo 0 t, HasDerivAt h (g s) s := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [hg_eq s hsT]
      exact (((hC1.differentiableOn one_ne_zero) s (Ioo_subset_Icc_self hsT)).differentiableAt
        (Icc_mem_nhds hsT.1 hsT.2)).hasDerivAt
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hC1.continuousOn.mono (Icc_subset_Icc_right ht.2.le)) hderiv_h
      ((hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
  have hg'_int : ∀ s ∈ Ioo 0 T, ∫ ξ in Ioo 0 s, iteratedDeriv 2 h ξ = g s - g 0 := by
    intro s hs
    have hf_int_s : IntegrableOn (iteratedDeriv 2 h) (Ioo 0 s) :=
      hInt2.mono_set (Ioo_subset_Ioo_right hs.2.le)
    have hcover : AECover (volume.restrict (Ioo 0 s)) (𝓝[>] (0 : ℝ)) (fun ε ↦ Ioo ε s) :=
      aecover_Ioo_of_Ioo (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ ξ in Ioo ε s, iteratedDeriv 2 h ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ in Ioo 0 s, iteratedDeriv 2 h ξ)) := by
      refine (hcover.integral_tendsto_of_countably_generated hf_int_s).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hε.1.le)]
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ g s - g ε) (𝓝[>] (0 : ℝ)) (𝓝 (g s - g 0)) := by
      have hc0 : ContinuousWithinAt g (Icc 0 T) 0 := hg_cont 0 ⟨le_rfl, hT.le⟩
      have hnhds : Icc 0 T ∈ 𝓝[>] (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsGT hT] with ε hε using Ioo_subset_Icc_self hε
      exact tendsto_const_nhds.sub (hc0.tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds))
    refine tendsto_nhds_unique hlim_int (hlim_rhs.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
    have hεs : ε ≤ s := hε.2.le
    have hderiv_ε : ∀ ξ ∈ Ioo ε s, HasDerivAt g (iteratedDeriv 2 h ξ) ξ := by
      intro ξ hξ
      have hξT : ξ ∈ Ioo 0 T := ⟨hε.1.trans hξ.1, hξ.2.trans hs.2⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      refine (hDiff2 ξ hξT).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hξT.1 hξT.2] with r hr using hg_eq r hr
    have hint_ε : IntervalIntegrable (iteratedDeriv 2 h) volume ε s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hεs).mpr
        (hf_int_s.mono_set (Ioo_subset_Ioo_left hε.1.le))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεs
        (hg_cont.mono (Icc_subset_Icc hε.1.le hs.2.le)) hderiv_ε hint_ε]
  let f : ℝ → E := iteratedDeriv 2 h
  have hf : IntegrableOn f (Ioo 0 t) := hInt2.mono_set (Ioo_subset_Ioo_right ht.2.le)
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → E := S.indicator fun p ↦ f p.2
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).indicator hS
  have hK_swap_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) :=
    hK_meas.comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hK_swap_int : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_swap_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have hsub : Ioo ξ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hξ.1.le
      have hind : Integrable ((Ioo ξ t).indicator fun _ ↦ f ξ) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact integrableOn_const (by simp)
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hξs : ξ < s
      · have hmem : s ∈ Ioo ξ t := ⟨hξs, hs.2⟩
        simp [K, S, hξs, indicator_of_mem hmem]
      · simp [K, S, hξs]
    · have hdom : Integrable (fun ξ : ℝ ↦ t * ‖f ξ‖) μ := hf.norm.const_mul t
      refine hdom.mono' hK_swap_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have hsub : Ioo ξ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hξ.1.le
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_norm : ∫ s, ‖K (s, ξ)‖ ∂μ = (t - ξ) * ‖f ξ‖ := by
        calc ∫ s, ‖K (s, ξ)‖ ∂μ
            = ∫ s, (Ioo ξ t).indicator (fun _ ↦ ‖f ξ‖) s ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              by_cases hξs : ξ < s
              · have hmem : s ∈ Ioo ξ t := ⟨hξs, hs.2⟩
                simp [K, S, hξs, indicator_of_mem hmem]
              · simp [K, S, hξs]
          _ = (t - ξ) * ‖f ξ‖ := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
              setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_pos.mpr hξ.2).le, smul_eq_mul]
      rw [heq_norm]
      exact mul_le_mul_of_nonneg_right (by linarith [hξ.1]) (norm_nonneg _)
  have hK_int : Integrable K (μ.prod μ) := by
    have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable
      hK_swap_int
    simpa [Function.comp_def] using h
  have hOn : IntegrableOn K (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
    rwa [IntegrableOn, ← Measure.prod_restrict]
  have hOn_swap : IntegrableOn (fun p : ℝ × ℝ ↦ K p.swap) (Ioo 0 t ×ˢ Ioo 0 t)
      (volume.prod volume) := by
    rwa [IntegrableOn, ← Measure.prod_restrict]
  have hlhs : ∫ ξ in Ioo 0 t, ∫ s in Ioo 0 t, K (s, ξ) =
      MeasureTheory.riemannLiouvilleIntegral 2 0 f t := by
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
    have hsub : Ioo ξ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hξ.1.le
    have hslice : ∫ s in Ioo 0 t, K (s, ξ) =
        ∫ s in Ioo 0 t, (Ioo ξ t).indicator (fun _ ↦ f ξ) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hξs : ξ < s
      · have hmem : s ∈ Ioo ξ t := ⟨hξs, hs.2⟩
        simp [K, S, hξs, indicator_of_mem hmem]
      · simp [K, S, hξs]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hξ.2).le, show (2 : ℝ) - 1 = 1 by ring,
      Real.rpow_one, hG2, div_one]
  have hrhs : ∫ s in Ioo 0 t, ∫ ξ in Ioo 0 t, K (s, ξ) = h t - h 0 - t • g 0 := by
    have hcongr : ∫ s in Ioo 0 t, ∫ ξ in Ioo 0 t, K (s, ξ) = ∫ s in Ioo 0 t, (g s - g 0) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hslice : ∫ ξ in Ioo 0 t, K (s, ξ) = ∫ ξ in Ioo 0 t, (Ioo 0 s).indicator f ξ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        by_cases hξs : ξ < s
        · have hmem : ξ ∈ Ioo 0 s := ⟨hξ.1, hξs⟩
          simp [K, S, hξs, indicator_of_mem hmem]
        · simp [K, S, hξs]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      exact hg'_int s ⟨hs.1, hs.2.trans ht.2⟩
    have hg_int_t : IntegrableOn g (Ioo 0 t) :=
      (hg_cont.mono (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hcongr, integral_sub hg_int_t (integrableOn_const (by simp)),
      hg_int, setIntegral_const, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal ht.1.le]
  have hswap : ∫ s in Ioo 0 t, ∫ ξ in Ioo 0 t, K (s, ξ) =
      ∫ ξ in Ioo 0 t, ∫ s in Ioo 0 t, K (s, ξ) := by
    rw [← setIntegral_prod K hOn, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hOn_swap]
    rfl
  rw [← hlhs, ← hswap, hrhs]

/-- Homogeneous Volterra uniqueness via Bielecki's exponentially weighted supremum estimate: if
$d \in C([0, T]; E)$ satisfies $d(0) = 0$ and $d(t) = I_{0^+}^\alpha (w \cdot d)(t)$ on $(0, T)$
for $\alpha > 1$ and $T > 0$, then $d$ vanishes identically on $[0, T]$. -/
private lemma eq_zero_of_volterra_riemannLiouvilleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} (hα1 : 1 < α) (hT : 0 < T) (w : ℝ) {d : ℝ → E}
    (hd_cont : ContinuousOn d (Icc 0 T)) (hd0 : d 0 = 0)
    (hvolt_d : ∀ t ∈ Ioo 0 T,
      d t = MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ w • d s) t) :
    ∀ t ∈ Icc 0 T, d t = 0 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (d 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  let L : ℝ := |w| * T ^ (α - 1) / Real.Gamma α
  have hL_nn : 0 ≤ L := by
    dsimp only [L]
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    positivity
  let K : ℝ := L + 1
  have hK_pos : 0 < K := by linarith
  have hiter_bound : ∀ (n : ℕ), ∀ t ∈ Icc 0 T,
      ‖d t‖ ≤ M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, mul_one]
      have hexp : 1 ≤ Real.exp (2 * K * t) := Real.one_le_exp (by nlinarith [ht.1])
      calc ‖d t‖ ≤ M := hM t ht
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * Real.exp (2 * K * t) := mul_le_mul_of_nonneg_left hexp hM_nn
    | succ n ih =>
      have hopen : ∀ t ∈ Ioo 0 T,
          ‖d t‖ ≤ M * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * K * t) := by
        intro t ht
        have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
        rw [hvolt_d t ht, MeasureTheory.riemannLiouvilleIntegral_def]
        have hint_norm : IntegrableOn
            (fun s : ℝ ↦ ‖((t - s) ^ (α - 1) / Real.Gamma α) • (w • d s)‖) (Ioo 0 t) :=
          (ContinuousOn.riemannLiouvilleIntegrable hα0
            (continuousOn_const.smul (hd_cont.mono (Icc_subset_Icc_right ht.2.le)))).norm
        have hint_exp : IntegrableOn
            (fun s : ℝ ↦ L * M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * s)) (Ioo 0 t) :=
          ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
        have hle_int : ∫ s in Ioo 0 t, ‖((t - s) ^ (α - 1) / Real.Gamma α) • (w • d s)‖ ≤
            ∫ s in Ioo 0 t, L * M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * s) := by
          refine setIntegral_mono_on hint_norm hint_exp measurableSet_Ioo fun s hs ↦ ?_
          have hts_pos : 0 < t - s := sub_pos.mpr hs.2
          have hts_le : (t - s) ^ (α - 1) ≤ T ^ (α - 1) :=
            Real.rpow_le_rpow hts_pos.le (by linarith [hs.1, ht.2]) (by linarith)
          have hker_le : (t - s) ^ (α - 1) / Real.Gamma α * |w| ≤ L := by
            dsimp only [L]
            calc (t - s) ^ (α - 1) / Real.Gamma α * |w|
                = |w| * (t - s) ^ (α - 1) / Real.Gamma α := by ring
              _ ≤ |w| * T ^ (α - 1) / Real.Gamma α :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hts_le (abs_nonneg w)) hGα.le
          have hds := ih s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (div_pos (Real.rpow_pos_of_pos hts_pos _) hGα), ← mul_assoc]
          calc (t - s) ^ (α - 1) / Real.Gamma α * |w| * ‖d s‖
              ≤ L * (M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * s)) :=
                mul_le_mul hker_le hds (norm_nonneg _) hL_nn
            _ = L * M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * s) := by ring
        have heval_exp : ∫ s in Ioo 0 t, Real.exp (2 * K * s) =
            (Real.exp (2 * K * t) - 1) / (2 * K) := by
          let Fexp : ℝ → ℝ := fun s ↦ Real.exp (2 * K * s) / (2 * K)
          have hderiv_exp : ∀ s ∈ uIcc 0 t, HasDerivAt Fexp (Real.exp (2 * K * s)) s := by
            intro s _
            have hd := ((hasDerivAt_id' s).const_mul (2 * K)).exp.div_const (2 * K)
            refine hd.congr_deriv ?_
            have h2K : 2 * K ≠ 0 := by positivity
            field_simp [h2K]
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exp
              ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
            show Fexp t - Fexp 0 = (Real.exp (2 * K * t) - 1) / (2 * K) by
              dsimp only [Fexp]; rw [mul_zero, Real.exp_zero, sub_div]]
        have hexp_le : (Real.exp (2 * K * t) - 1) / (2 * K) ≤
            Real.exp (2 * K * t) / (2 * K) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hL_2K : L / (2 * K) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          dsimp only [K]; linarith
        calc ‖∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (w • d s)‖
            ≤ ∫ s in Ioo 0 t, ‖((t - s) ^ (α - 1) / Real.Gamma α) • (w • d s)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioo 0 t, L * M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * s) := hle_int
          _ = (L * M * (1 / 2 : ℝ) ^ n) * ∫ s in Ioo 0 t, Real.exp (2 * K * s) := by
              rw [integral_const_mul]
          _ = (L * M * (1 / 2 : ℝ) ^ n) * ((Real.exp (2 * K * t) - 1) / (2 * K)) := by
              rw [heval_exp]
          _ ≤ (L * M * (1 / 2 : ℝ) ^ n) * (Real.exp (2 * K * t) / (2 * K)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * t)) * (L / (2 * K)) := by ring
          _ ≤ (M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * t)) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hL_2K (by positivity)
          _ = M * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * K * t) := by rw [pow_succ]; ring
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hd0, norm_zero]; positivity
      · rcases eq_or_lt_of_le ht.2 with ht_eq | htT
        · rw [ht_eq]
          have hlim_lhs : Tendsto (fun s : ℝ ↦ ‖d s‖) (𝓝[<] T) (𝓝 ‖d T‖) := by
            have hcT : ContinuousWithinAt d (Icc 0 T) T := hd_cont T ⟨hT.le, le_rfl⟩
            have hnhds : Icc 0 T ∈ 𝓝[<] T := by
              filter_upwards [Ioo_mem_nhdsLT hT] with s hs using Ioo_subset_Icc_self hs
            exact (hcT.tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds)).norm
          have hlim_rhs : Tendsto (fun s : ℝ ↦ M * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * K * s))
              (𝓝[<] T) (𝓝 (M * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * K * T))) :=
            ((Continuous.continuousAt (by fun_prop)).tendsto).mono_left nhdsWithin_le_nhds
          refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
          filter_upwards [Ioo_mem_nhdsLT hT] with s hs using hopen s hs
        · exact hopen t ⟨ht0, htT⟩
  intro t ht
  refine norm_le_zero_iff.mp ?_
  have hlim : Tendsto (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n * Real.exp (2 * K * t)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using (hp.const_mul M).mul_const (Real.exp (2 * K * t))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hiter_bound n t ht)

/-- Uniqueness and representation of $C^1([0, T]; E)$ solutions to the homogeneous Caputo
fractional ODE $D_t^\alpha h(t) = w \cdot h(t)$ on $[0, T]$ ($T > 0$, $\alpha \in (1, 2)$,
$w \in \mathbb{R}$) in any real Banach space $E$: if $h \in C^1([0, T]; E)$ is twice
differentiable on $(0, T)$ with $h'' \in L^1(0, T; E)$ and $D_t^\alpha h(t) = w \cdot h(t)$ on
$(0, T)$, then
$h(t) = E_{\alpha, 1}(w t^\alpha) \cdot h(0) + (t E_{\alpha, 2}(w t^\alpha)) \cdot h'(0^+)$ for
all $t \in [0, T]$. -/
theorem eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T w : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T) {h : ℝ → E}
    (hC1 : ContDiffOn ℝ 1 h (Icc 0 T))
    (hDiff2 : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (deriv h) s)
    (hInt2 : IntegrableOn (iteratedDeriv 2 h) (Ioo 0 T))
    (hEq : ∀ t ∈ Ioo 0 T, caputoDerivBoussinesq α h t = w • h t) :
    ∀ t ∈ Icc 0 T,
      h t = Real.mittagLeffler α 1 (w * t ^ α) • h 0 +
        (t * Real.mittagLeffler α 2 (w * t ^ α)) • derivWithin h (Icc 0 T) 0 := by
  have hα0 : 0 < α := by linarith
  let g0 : E := derivWithin h (Icc 0 T) 0
  let m : ℝ → E := fun t ↦
    Real.mittagLeffler α 1 (w * t ^ α) • h 0 +
      (t * Real.mittagLeffler α 2 (w * t ^ α)) • g0
  have hm_cont : ContinuousOn m (Icc 0 T) := by
    refine ((Real.contDiff_mittagLeffler hα0 1).continuous.continuousOn.comp
      (continuousOn_const.mul (Real.continuous_rpow_const hα0.le).continuousOn)
      (fun _ _ ↦ mem_univ _)).smul continuousOn_const |>.add ?_
    exact (continuousOn_id.mul
      ((Real.contDiff_mittagLeffler hα0 2).continuous.continuousOn.comp
        (continuousOn_const.mul (Real.continuous_rpow_const hα0.le).continuousOn)
        (fun _ _ ↦ mem_univ _))).smul continuousOn_const
  have hm0 : m 0 = h 0 := by
    dsimp only [m]
    rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLeffler_zero, Real.Gamma_one, inv_one,
      one_smul, zero_mul, zero_smul, add_zero]
  have hvolt_h : ∀ t ∈ Ioo 0 T,
      h t - h 0 - t • g0 = MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ w • h s) t := by
    intro t ht
    have hf : IntegrableOn (iteratedDeriv 2 h) (Ioo 0 t) :=
      hInt2.mono_set (Ioo_subset_Ioo_right ht.2.le)
    rw [← riemannLiouvilleIntegral_two_iteratedDeriv_two hT hC1 hDiff2 hInt2 ht,
      ← riemannLiouvilleIntegral_comp_two_sub hα1 hα2 hf]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [← hEq s ⟨hs.1, hs.2.trans ht.2⟩, caputoDerivBoussinesq_def,
      MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
  have hvolt_ml1 : ∀ t > (0 : ℝ),
      Real.mittagLeffler α 1 (w * t ^ α) - 1 =
        MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s ↦ w * Real.mittagLeffler α 1 (w * s ^ α)) t := by
    intro t ht
    have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ w * Real.mittagLeffler α 1 (w * s ^ α)) t =
        MeasureTheory.riemannLiouvilleIntegral α 0
          (w • fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler α 1 (w * s ^ α)) t := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      dsimp only [Pi.smul_apply]
      rw [sub_self, Real.rpow_zero, one_mul, smul_eq_mul]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 hα0 one_pos w ht,
      show α + 1 - 1 = α by ring, ← mul_assoc, Real.mul_mittagLeffler_add_left hα0 1 (w * t ^ α),
      Real.Gamma_one, inv_one]
  have hvolt_ml2 : ∀ t > (0 : ℝ),
      t * Real.mittagLeffler α 2 (w * t ^ α) - t =
        MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s ↦ w * (s * Real.mittagLeffler α 2 (w * s ^ α))) t := by
    intro t ht
    have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ w * (s * Real.mittagLeffler α 2 (w * s ^ α))) t =
        MeasureTheory.riemannLiouvilleIntegral α 0
          (w • fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * Real.mittagLeffler α 2 (w * s ^ α)) t := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      dsimp only [Pi.smul_apply]
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, smul_eq_mul]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 hα0 two_pos w ht,
      show α + 2 - 1 = 1 + α by ring, Real.rpow_add ht, Real.rpow_one,
      show w * (t * t ^ α * Real.mittagLeffler α (α + 2) (w * t ^ α)) =
        t * ((w * t ^ α) * Real.mittagLeffler α (α + 2) (w * t ^ α)) by ring,
      Real.mul_mittagLeffler_add_left hα0 2 (w * t ^ α), hG2, inv_one, mul_sub, mul_one]
  let d : ℝ → E := fun t ↦ h t - m t
  have hd_cont : ContinuousOn d (Icc 0 T) := hC1.continuousOn.sub hm_cont
  have hd0 : d 0 = 0 := by dsimp only [d]; rw [hm0, sub_self]
  have hvolt_d : ∀ t ∈ Ioo 0 T,
      d t = MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ w • d s) t := by
    intro t ht
    have hcont1 : ContinuousOn (fun s : ℝ ↦ w * Real.mittagLeffler α 1 (w * s ^ α)) (Icc 0 t) :=
      continuousOn_const.mul
        ((Real.contDiff_mittagLeffler hα0 1).continuous.continuousOn.comp
          (continuousOn_const.mul (Real.continuous_rpow_const hα0.le).continuousOn)
          fun _ _ ↦ mem_univ _)
    have hcont2 : ContinuousOn (fun s : ℝ ↦ w * (s * Real.mittagLeffler α 2 (w * s ^ α)))
        (Icc 0 t) :=
      continuousOn_const.mul
        (continuousOn_id.mul
          ((Real.contDiff_mittagLeffler hα0 2).continuous.continuousOn.comp
            (continuousOn_const.mul (Real.continuous_rpow_const hα0.le).continuousOn)
            fun _ _ ↦ mem_univ _))
    have hint1 : MeasureTheory.RiemannLiouvilleIntegrable α 0
        (fun s : ℝ ↦ (w * Real.mittagLeffler α 1 (w * s ^ α)) • h 0) t := by
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
      have hi : IntegrableOn
          (fun s : ℝ ↦ (((t - s) ^ (α - 1) / Real.Gamma α) •
            (w * Real.mittagLeffler α 1 (w * s ^ α))) • h 0) (Ioo 0 t) :=
        (ContinuousOn.riemannLiouvilleIntegrable hα0 hcont1).smul_const (h 0)
      refine hi.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only; rw [smul_smul, smul_eq_mul]
    have hint2 : MeasureTheory.RiemannLiouvilleIntegrable α 0
        (fun s : ℝ ↦ (w * (s * Real.mittagLeffler α 2 (w * s ^ α))) • g0) t := by
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
      have hi : IntegrableOn
          (fun s : ℝ ↦ (((t - s) ^ (α - 1) / Real.Gamma α) •
            (w * (s * Real.mittagLeffler α 2 (w * s ^ α)))) • g0) (Ioo 0 t) :=
        (ContinuousOn.riemannLiouvilleIntegrable hα0 hcont2).smul_const g0
      refine hi.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only; rw [smul_smul, smul_eq_mul]
    have hvolt_m : m t - h 0 - t • g0 =
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ w • m s) t := by
      have hm_lhs : m t - h 0 - t • g0 =
          (Real.mittagLeffler α 1 (w * t ^ α) - 1) • h 0 +
            (t * Real.mittagLeffler α 2 (w * t ^ α) - t) • g0 := by
        dsimp only [m]
        rw [sub_smul, one_smul, sub_smul]
        abel
      rw [hm_lhs, hvolt_ml1 t ht.1, hvolt_ml2 t ht.1]
      have hpull1 : MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s ↦ w * Real.mittagLeffler α 1 (w * s ^ α)) t • h 0 =
          MeasureTheory.riemannLiouvilleIntegral α 0
            (fun s ↦ (w * Real.mittagLeffler α 1 (w * s ^ α)) • h 0) t := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
          ← integral_smul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [smul_smul, smul_eq_mul]
      have hpull2 : MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s ↦ w * (s * Real.mittagLeffler α 2 (w * s ^ α))) t • g0 =
          MeasureTheory.riemannLiouvilleIntegral α 0
            (fun s ↦ (w * (s * Real.mittagLeffler α 2 (w * s ^ α))) • g0) t := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
          ← integral_smul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [smul_smul, smul_eq_mul]
      rw [hpull1, hpull2, ← MeasureTheory.riemannLiouvilleIntegral_add hint1 hint2]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      dsimp only [Pi.add_apply, m]
      rw [smul_add, smul_smul, smul_smul]
    have hint_h : MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun s ↦ w • h s) t :=
      ContinuousOn.riemannLiouvilleIntegrable hα0
        (continuousOn_const.smul (hC1.continuousOn.mono (Icc_subset_Icc_right ht.2.le)))
    have hint_m : MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun s ↦ w • m s) t :=
      ContinuousOn.riemannLiouvilleIntegrable hα0
        (continuousOn_const.smul (hm_cont.mono (Icc_subset_Icc_right ht.2.le)))
    have hdiff := congrArg₂ (· - ·) (hvolt_h t ht) hvolt_m
    have hlhs : (h t - h 0 - t • g0) - (m t - h 0 - t • g0) = d t := by
      dsimp only [d]; abel
    rw [hlhs, ← MeasureTheory.riemannLiouvilleIntegral_sub hint_h hint_m] at hdiff
    refine hdiff.trans (MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_)
    dsimp only [Pi.sub_apply, d]
    rw [smul_sub]
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_volterra_riemannLiouvilleIntegral hα1 hT w hd_cont hd0 hvolt_d
    t ht)

/-- Pointwise Riemann-Liouville integrability of order $2 - \alpha$ on $(0, T)$ implies $L^1$
integrability of `iteratedDeriv 2 h` on every strict subinterval $(0, T')$ ($0 < T' < T$). -/
private lemma integrableOn_iteratedDeriv_two_of_riemannLiouvilleIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {h : ℝ → E}
    (hRL : ∀ t ∈ Ioo 0 T, MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 h) t)
    {T' : ℝ} (hT' : T' ∈ Ioo 0 T) :
    IntegrableOn (iteratedDeriv 2 h) (Ioo 0 T') := by
  let T'' : ℝ := (T' + T) / 2
  have hT'' : T'' ∈ Ioo 0 T :=
    ⟨by dsimp only [T'']; linarith [hT'.1, hT'.2], by dsimp only [T'']; linarith [hT'.1, hT'.2]⟩
  have hlt : T' < T'' := by dsimp only [T'']; linarith [hT'.2]
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hg₀ : IntegrableOn
      (fun ξ ↦ ((T'' - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 h ξ)
      (Ioo 0 T') := by
    have h := hRL T'' hT''
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h
    exact h.mono_set (Ioo_subset_Ioo_right hlt.le)
  let φ : ℝ → ℝ := fun ξ ↦ Real.Gamma (2 - α) * (T'' - ξ) ^ (α - 1)
  have hφ_cont : Continuous φ :=
    continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr (by linarith))
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ φ ξ • (((T'' - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 h ξ))
      (volume.restrict (Ioo 0 T')) :=
    (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Ioo).smul hg₀.aestronglyMeasurable
  have hdom : IntegrableOn
      (fun ξ ↦ (Real.Gamma (2 - α) * T'' ^ (α - 1)) *
        ‖((T'' - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 h ξ‖)
      (Ioo 0 T') :=
    hg₀.norm.const_mul (Real.Gamma (2 - α) * T'' ^ (α - 1))
  have hint_prod : IntegrableOn
      (fun ξ ↦ φ ξ • (((T'' - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) • iteratedDeriv 2 h ξ))
      (Ioo 0 T') := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have hsub_pos : 0 < T'' - ξ := by linarith [hξ.2, hlt]
    have hrpow_le : (T'' - ξ) ^ (α - 1) ≤ T'' ^ (α - 1) :=
      Real.rpow_le_rpow hsub_pos.le (by linarith [hξ.1]) (by linarith)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hG (Real.rpow_pos_of_pos hsub_pos _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le hG.le) (norm_nonneg _)
  refine hint_prod.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
  dsimp only [φ]
  have hsub_pos : 0 < T'' - ξ := by linarith [hξ.2, hlt]
  rw [smul_smul]
  have hone : Real.Gamma (2 - α) * (T'' - ξ) ^ (α - 1) *
      ((T'' - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) = 1 := by
    have hrp : (T'' - ξ) ^ (α - 1) * (T'' - ξ) ^ (2 - α - 1) = 1 := by
      rw [← Real.rpow_add hsub_pos, show α - 1 + (2 - α - 1) = 0 by ring, Real.rpow_zero]
    calc Real.Gamma (2 - α) * (T'' - ξ) ^ (α - 1) *
            ((T'' - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α))
        = (Real.Gamma (2 - α) / Real.Gamma (2 - α)) *
            ((T'' - ξ) ^ (α - 1) * (T'' - ξ) ^ (2 - α - 1)) := by ring
      _ = 1 := by rw [div_self hG.ne', hrp, one_mul]
  rw [hone, one_smul]

/-- Endpoint-free representation of solutions to the homogeneous Caputo fractional ODE
$D_t^\alpha h(t) = w \cdot h(t)$ on $[0, T]$ ($T > 0$, $\alpha \in (1, 2)$, $w \in \mathbb{R}$) in
any real Banach space $E$: assuming only $h \in C([0, T]; E)$, interior differentiability of $h$
and `deriv h` on $(0, T)$, pointwise Riemann-Liouville integrability of order $2 - \alpha$ of
`iteratedDeriv 2 h` on $(0, T)$, and $D_t^\alpha h(t) = w \cdot h(t)$ on $(0, T)$, there exists
$b \in E$ (equal to $\lim_{s \to 0^+} h'(s)$) such that
$h(t) = E_{\alpha, 1}(w t^\alpha) \cdot h(0) + (t E_{\alpha, 2}(w t^\alpha)) \cdot b$ for all
$t \in [0, T]$. -/
theorem exists_eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T w : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T) {h : ℝ → E}
    (hCont : ContinuousOn h (Icc 0 T))
    (hDiff1 : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h t)
    (hDiff2 : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv h) t)
    (hRL : ∀ t ∈ Ioo 0 T, MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 h) t)
    (hEq : ∀ t ∈ Ioo 0 T, caputoDerivBoussinesq α h t = w • h t) :
    ∃ b : E, ∀ t ∈ Icc 0 T,
      h t = Real.mittagLeffler α 1 (w * t ^ α) • h 0 +
        (t * Real.mittagLeffler α 2 (w * t ^ α)) • b := by
  have hα0 : 0 < α := by linarith
  have hInt2 : ∀ T' ∈ Ioo 0 T, IntegrableOn (iteratedDeriv 2 h) (Ioo 0 T') :=
    fun _ hT' ↦ integrableOn_iteratedDeriv_two_of_riemannLiouvilleIntegrable hα1 hα2 hRL hT'
  let t₀ : ℝ := T / 2
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hf_t₀ : IntegrableOn (iteratedDeriv 2 h) (Ioo 0 t₀) := hInt2 t₀ ht₀
  let b : E := deriv h t₀ - ∫ ξ in Ioo 0 t₀, iteratedDeriv 2 h ξ
  have hb_lim : Tendsto (deriv h) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have hcover : AECover (volume.restrict (Ioo 0 t₀)) (𝓝[>] (0 : ℝ)) (fun s ↦ Ioo s t₀) :=
      aecover_Ioo_of_Ioo (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    have hint_lim : Tendsto (fun s : ℝ ↦ ∫ ξ in Ioo s t₀, iteratedDeriv 2 h ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ in Ioo 0 t₀, iteratedDeriv 2 h ξ)) := by
      refine (hcover.integral_tendsto_of_countably_generated hf_t₀).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀.1] with s hs
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
    have hlim_int : Tendsto (fun s : ℝ ↦ deriv h t₀ - ∫ ξ in Ioo s t₀, iteratedDeriv 2 h ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 b) :=
      tendsto_const_nhds.sub hint_lim
    refine hlim_int.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with s hs
    have hcont_dh : ContinuousOn (deriv h) (Icc s t₀) := fun ξ hξ ↦
      (hDiff2 ξ ⟨lt_of_lt_of_le hs.1 hξ.1, lt_of_le_of_lt hξ.2 ht₀.2⟩).continuousAt
        |>.continuousWithinAt
    have hderiv_dh : ∀ ξ ∈ Ioo s t₀, HasDerivAt (deriv h) (iteratedDeriv 2 h ξ) ξ := by
      intro ξ hξ
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hDiff2 ξ ⟨hs.1.trans hξ.1, hξ.2.trans ht₀.2⟩).hasDerivAt
    have hint_dh : IntervalIntegrable (iteratedDeriv 2 h) volume s t₀ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr
        (hf_t₀.mono_set (Ioo_subset_Ioo_left hs.1.le))
    have hftc : ∫ ξ in Ioo s t₀, iteratedDeriv 2 h ξ = deriv h t₀ - deriv h s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hcont_dh hderiv_dh hint_dh
    rw [hftc, sub_sub_cancel]
  have hDeriv0_Ici : HasDerivWithinAt h b (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun x hx ↦ (hDiff1 x hx).differentiableWithinAt)
      ((hCont 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hT)
      hb_lim
  have hopen_formula : ∀ t ∈ Ico 0 T,
      h t = Real.mittagLeffler α 1 (w * t ^ α) • h 0 +
        (t * Real.mittagLeffler α 2 (w * t ^ α)) • b := by
    intro t ht
    let T' : ℝ := (t + T) / 2
    have hT' : T' ∈ Ioo 0 T :=
      ⟨by dsimp only [T']; linarith [ht.1, ht.2], by dsimp only [T']; linarith [ht.1, ht.2]⟩
    have htT' : t ∈ Icc 0 T' := ⟨ht.1, by dsimp only [T']; linarith [ht.2]⟩
    have huniq : UniqueDiffOn ℝ (Icc 0 T') := uniqueDiffOn_Icc hT'.1
    have hDeriv0_T' : HasDerivWithinAt h b (Icc 0 T') 0 :=
      hDeriv0_Ici.mono Icc_subset_Ici_self
    have hg0_eq : derivWithin h (Icc 0 T') 0 = b :=
      hDeriv0_T'.derivWithin (huniq 0 ⟨le_rfl, hT'.1.le⟩)
    have hg_pos_eq : ∀ x ∈ Ioc 0 T', derivWithin h (Icc 0 T') x = deriv h x := fun x hx ↦
      (hDiff1 x ⟨hx.1, lt_of_le_of_lt hx.2 hT'.2⟩).hasDerivAt.hasDerivWithinAt.derivWithin
        (huniq x ⟨hx.1.le, hx.2⟩)
    have hC1_T' : ContDiffOn ℝ 1 h (Icc 0 T') := by
      rw [contDiffOn_one_iff_derivWithin huniq]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases eq_or_lt_of_le hx.1 with rfl | hx0
        · exact hDeriv0_T'.differentiableWithinAt
        · exact (hDiff1 x ⟨hx0, lt_of_le_of_lt hx.2 hT'.2⟩).differentiableWithinAt
      · rcases eq_or_lt_of_le hx.1 with rfl | hx0
        · have hins : insert (0 : ℝ) (Ioc 0 T') = Icc 0 T' := by
            ext y
            simp only [mem_insert_iff, mem_Ioc, mem_Icc]
            exact ⟨fun hy ↦ hy.elim (fun hy0 ↦ ⟨hy0.ge, hy0 ▸ hT'.1.le⟩)
              fun hy1 ↦ ⟨hy1.1.le, hy1.2⟩,
              fun hy ↦ (eq_or_lt_of_le hy.1).elim (Or.inl ∘ Eq.symm)
                fun hy0 ↦ Or.inr ⟨hy0, hy.2⟩⟩
          have hc_ioc : ContinuousWithinAt (derivWithin h (Icc 0 T')) (Ioc 0 T') 0 := by
            rw [ContinuousWithinAt, hg0_eq]
            refine (hb_lim.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with y hy using (hg_pos_eq y hy).symm
          rwa [← continuousWithinAt_insert_self, hins] at hc_ioc
        · have hc_at : ContinuousWithinAt (deriv h) (Icc 0 T') x :=
            (hDiff2 x ⟨hx0, lt_of_le_of_lt hx.2 hT'.2⟩).continuousAt.continuousWithinAt
          refine hc_at.congr_of_eventuallyEq ?_ (hg_pos_eq x ⟨hx0, hx.2⟩)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0), self_mem_nhdsWithin]
            with y hy0 hyIcc using hg_pos_eq y ⟨hy0, hyIcc.2⟩
    have hrep := eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq hα1 hα2 hT'.1 hC1_T'
      (fun s hs ↦ hDiff2 s ⟨hs.1, hs.2.trans hT'.2⟩) (hInt2 T' hT')
      (fun s hs ↦ hEq s ⟨hs.1, hs.2.trans hT'.2⟩) t htT'
    rwa [hg0_eq] at hrep
  refine ⟨b, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with ht_eq | htT
  · rw [ht_eq]
    let m : ℝ → E := fun s ↦
      Real.mittagLeffler α 1 (w * s ^ α) • h 0 +
        (s * Real.mittagLeffler α 2 (w * s ^ α)) • b
    have hm_cont : ContinuousOn m (Icc 0 T) := by
      refine ((Real.contDiff_mittagLeffler hα0 1).continuous.continuousOn.comp
        (continuousOn_const.mul (Real.continuous_rpow_const hα0.le).continuousOn)
        (fun _ _ ↦ mem_univ _)).smul continuousOn_const |>.add ?_
      exact (continuousOn_id.mul
        ((Real.contDiff_mittagLeffler hα0 2).continuous.continuousOn.comp
          (continuousOn_const.mul (Real.continuous_rpow_const hα0.le).continuousOn)
          (fun _ _ ↦ mem_univ _))).smul continuousOn_const
    have hnhds : Icc 0 T ∈ 𝓝[<] T := by
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs using Ioo_subset_Icc_self hs
    have hlim_h : Tendsto h (𝓝[<] T) (𝓝 (h T)) :=
      (hCont T ⟨hT.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds)
    have hlim_m : Tendsto m (𝓝[<] T) (𝓝 (m T)) :=
      (hm_cont T ⟨hT.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds)
    refine tendsto_nhds_unique hlim_h (hlim_m.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs using (hopen_formula s ⟨hs.1.le, hs.2⟩).symm
  · exact hopen_formula t ⟨ht.1, htT⟩

end CaputoUniqueness

end Papers.arxiv_2404_11486
