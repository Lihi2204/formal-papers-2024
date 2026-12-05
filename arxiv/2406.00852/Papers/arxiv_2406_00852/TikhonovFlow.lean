module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_00852.Defs

import PaperLib.Analysis.ODE.SquareRootGronwall
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First-Order Monotone Operator Flow with Tikhonov Regularization

Convergence analysis and pre-asymptotic rates for the first-order monotone operator dynamical
system with Tikhonov regularization
$$\dot{x}(t) + M(x(t)) + \varepsilon(t) x(t) = 0, \qquad x(t_0) = x_0,$$
on arbitrary infinite-dimensional real Hilbert spaces (`arXiv:2406.00852`,
`main.tex`, Section 2.1: Lemma `lem:bnd`, Proposition
`prop:Tikh:converge`, Theorems `thm:Tikh:q=1:alpha=1`, `thm:Tikh:pre`, and `thm:Tikh`). Explicit
extended-real index rate regimes, power-law/log corollaries, and the non-vacuity witness live in
`Papers.«arxiv-2406.00852».TikhonovRates`.

## Main declarations

- **Lyapunov differential estimates and trajectory boundedness**:
  `tikhonov_ac_phi`, `tikhonov_ae_deriv_phi_le`, `tikhonov_norm_sub_sq_le`,
  `tikhonov_norm_sub_le_initAnchorBound`, `tikhonov_norm_le_two_mul_initAnchorBound`,
  `tikhonov_isBounded_image_Ici`, `tikhonov_ac_psi`, `tikhonov_ae_deriv_psi_le`,
  `tikhonov_ac_gamma_sq_mul_psi`, `tikhonov_ae_deriv_gamma_sq_mul_psi_le`.
- **Strong convergence to the minimum-norm zero**:
  `tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero`,
  `tikhonov_tendsto_zero_and_nearestPointProj`, `tikhonov_tendsto_abs_derivWithin_div_of_sq`,
  `tikhonov_abs_derivWithin_div_alpha_div_rpow`, `not_tendsto_abs_deriv_div_sq_alpha_div_t`,
  `tikhonov_const_reg_tendsto_unique_zero`.
- **Critical schedule and Brézis–Grönwall pre-rates**:
  `tikhonov_norm_le_of_derivWithin_add_sq_eq_zero`, `tikhonov_inv_t_rates_and_tendsto`,
  `tikhonov_inv_t_add_const_rates_and_tendsto`, `tikhonov_pointwise_vel_and_op_le`,
  `tikhonov_pre_rates`.

## Source correspondence

Anchored to `main.tex` (`\label{subsec21}`):

- `\label{remark21}` (part 1): `tikhonov_const_reg_tendsto_unique_zero`.
- `\label{lem:bnd}`, `\label{lem:bnd:dphi}`, `\label{d:dphi}`, `\label{lem:bnd:traj-bnd}`,
  `\label{Tikh:traj-bnd}`, `\label{Tikh:est}`, `\label{Tikh:crit}`:
  `tikhonov_ac_phi` through `tikhonov_ae_deriv_gamma_sq_mul_psi_le`.
- `\label{prop:Tikh:converge}`: `tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero`.
- `\label{gamma:eq}`, `\label{Tikh:crit:est}`, `\label{thm:Tikh:q=1:alpha=1}`:
  `tikhonov_norm_le_of_derivWithin_add_sq_eq_zero`, `tikhonov_inv_t_rates_and_tendsto`, and
  `tikhonov_inv_t_add_const_rates_and_tendsto`.
- `\label{thm:Tikh:pre}`: `tikhonov_pointwise_vel_and_op_le` and `tikhonov_pre_rates`.
- `\label{thm:Tikh}`, `\label{eps:BV}`, `\label{eps:lim}`, `\label{rem:strongconvergence}`,
  `\label{eps:lim-2}`: `tikhonov_tendsto_zero_and_nearestPointProj`,
  `tikhonov_tendsto_abs_derivWithin_div_of_sq`, `tikhonov_abs_derivWithin_div_alpha_div_rpow`,
  and `not_tendsto_abs_deriv_div_sq_alpha_div_t`.

-/

@[expose] public section

namespace Papers.arxiv_2406_00852

open Asymptotics Filter MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal

/-! ### Section 1: Lyapunov Differential Estimates and Trajectory Boundedness -/

section LyapunovBounds

private lemma ae_restrict_Ici_of_forall_Ioo {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ T > t₀, ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), P t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), P t := by
  rw [← MeasureTheory.restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
  have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ∈ Set.Ioo t₀ (t₀ + (n : ℝ) + 1) → P t :=
    ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Ioo).mp
      (h (t₀ + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  filter_upwards [hall] with t ht ht_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀)
  exact ht n ⟨ht_pos, by linarith⟩

private lemma ac_tikhonovGamma {t₀ T : ℝ} {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) (hT : t₀ ≤ T) :
    AbsolutelyContinuousOnInterval (tikhonovGamma t₀ ε) t₀ T := by
  have hint : IntervalIntegrable ε volume t₀ T :=
    (hε.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hI_ac : AbsolutelyContinuousOnInterval (fun u ↦ ∫ s in t₀..u, ε s) t₀ T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  exact (hI_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦
    Real.contDiff_exp.contDiffAt).congr fun u _ ↦ (tikhonovGamma_apply t₀ ε u).symm

section ACNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local absolute continuity on $[t_0, T]$ of the anchor distance energy
$\varphi_\xi(t) = \frac{1}{2}\|x(t) - \xi\|^2$ along a Tikhonov flow trajectory. -/
theorem tikhonov_ac_phi {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) (ξ : H) {T : ℝ} (hT : t₀ ≤ T) :
    AbsolutelyContinuousOnInterval (tikhonovPhi x ξ) t₀ T := by
  have hx_ac := (isTikhonovFlowSol_iff.mp hx).2.1 T hT
  have hsub_ac : AbsolutelyContinuousOnInterval (fun u ↦ x u - ξ) t₀ T :=
    hx_ac.sub ((LipschitzWith.const ξ).lipschitzOnWith (s := uIcc t₀ T)
      ).absolutelyContinuousOnInterval
  exact (AbsolutelyContinuousOnInterval.norm_sq_div_two hsub_ac).congr
    fun u _ ↦ (tikhonovPhi_apply x ξ u).symm

/-- Local absolute continuity on $[t_0, T]$ of the regularized residual energy
$\psi(t) = \frac{1}{2}\|M(x(t)) + \varepsilon(t)x(t)\|^2$ when $\varepsilon$ is $C^1$ on
$[t_0, +\infty)$. -/
theorem tikhonov_ac_psi {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀)) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    {T : ℝ} (hT : t₀ ≤ T) :
    AbsolutelyContinuousOnInterval (tikhonovPsi M ε x) t₀ T := by
  obtain ⟨_, hx_ac, hMx_ac, _⟩ := isTikhonovFlowSol_iff.mp hx
  have hε_ac : AbsolutelyContinuousOnInterval ε t₀ T :=
    (hε.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
  have hw_ac : AbsolutelyContinuousOnInterval (fun u ↦ M (x u) + ε u • x u) t₀ T :=
    (hMx_ac T hT).add (hε_ac.smul (hx_ac T hT))
  exact (AbsolutelyContinuousOnInterval.norm_sq_div_two hw_ac).congr
    fun u _ ↦ (tikhonovPsi_apply M ε x u).symm

/-- Local absolute continuity on $[t_0, T]$ of the scaled residual energy
$\gamma_\varepsilon(u)^2 \psi(u)$ when $\varepsilon$ is $C^1$ on $[t_0, +\infty)$. -/
theorem tikhonov_ac_gamma_sq_mul_psi {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀)) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    {T : ℝ} (hT : t₀ ≤ T) :
    AbsolutelyContinuousOnInterval
      (fun u ↦ tikhonovGamma t₀ ε u ^ 2 * tikhonovPsi M ε x u) t₀ T := by
  have hγ_ac := ac_tikhonovGamma hε.continuousOn hT
  have hγ2_ac : AbsolutelyContinuousOnInterval (fun u ↦ tikhonovGamma t₀ ε u ^ 2) t₀ T :=
    (hγ_ac.mul hγ_ac).congr fun u _ ↦ (sq (tikhonovGamma t₀ ε u)).symm
  exact hγ2_ac.mul (tikhonov_ac_psi hε hx hT)

end ACNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Almost-everywhere differential inequalities for $\varphi_\xi(t) = \frac{1}{2}\|x(t) - \xi\|^2$
along a Tikhonov trajectory for $\xi \in \mathrm{zer}\,M$:
$\dot{\varphi}_\xi(t) + 2\varepsilon(t)\varphi_\xi(t) \le -\varepsilon(t)\langle x(t) - \xi, \xi
\rangle \le \varepsilon(t)\varphi_\xi(t) + \frac{\varepsilon(t)}{2}\|\xi\|^2$. -/
theorem tikhonov_ae_deriv_phi_le {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ ξ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hξ : ξ ∈ MonotoneEquation.zeroSet M)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
      deriv (tikhonovPhi x ξ) t + 2 * ε t * tikhonovPhi x ξ t ≤ -ε t * ⟪x t - ξ, ξ⟫_ℝ ∧
        -ε t * ⟪x t - ξ, ξ⟫_ℝ ≤ ε t * tikhonovPhi x ξ t + (ε t / 2) * ‖ξ‖ ^ 2 := by
  have hMξ : M ξ = 0 := MonotoneEquation.mem_zeroSet_iff.mp hξ
  obtain ⟨_, hx_ac, _, hx_ode⟩ := isTikhonovFlowSol_iff.mp hx
  refine ae_restrict_Ici_of_forall_Ioo fun T hT ↦ ?_
  have hsub_ac : AbsolutelyContinuousOnInterval (fun u ↦ x u - ξ) t₀ T :=
    (hx_ac T hT.le).sub ((LipschitzWith.const ξ).lipschitzOnWith (s := uIcc t₀ T)
      ).absolutelyContinuousOnInterval
  have hd_phi : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T),
      deriv (tikhonovPhi x ξ) t = ⟪x t - ξ, deriv x t⟫_ℝ := by
    rw [restrict_Ioo_eq_restrict_Icc]
    filter_upwards [AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two hsub_ac] with t ht
    have hfun : (fun s ↦ ‖x s - ξ‖ ^ 2 / 2) = tikhonovPhi x ξ :=
      funext fun s ↦ (tikhonovPhi_apply x ξ s).symm
    rw [← hfun, ht, deriv_sub_const]
  have hode_Ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T),
      deriv x t + M (x t) + ε t • x t = 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1.le) hx_ode
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hd_phi, hode_Ioo] with t ht hd hode
  have hdx : deriv x t = -M (x t) - ε t • x t := by
    have h1 := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hode)
    rw [h1, neg_add, sub_eq_add_neg]
  have hmono : 0 ≤ ⟪x t - ξ, M (x t)⟫_ℝ := by
    have hm := isMonotoneOperator_iff.mp hM (x t) ξ
    rwa [hMξ, sub_zero, real_inner_comm] at hm
  have hx_split : ⟪x t - ξ, x t⟫_ℝ = 2 * tikhonovPhi x ξ t + ⟪x t - ξ, ξ⟫_ℝ := by
    have h1 : x t = (x t - ξ) + ξ := (sub_add_cancel (x t) ξ).symm
    nth_rw 2 [h1]
    rw [inner_add_right, real_inner_self_eq_norm_sq, tikhonovPhi_apply]
    ring
  refine ⟨?_, ?_⟩
  · rw [hd, hdx, inner_sub_right, inner_neg_right, real_inner_smul_right, hx_split]
    linarith
  · have hnorm_id : -2 * ⟪x t - ξ, ξ⟫_ℝ = 2 * tikhonovPhi x ξ t + ‖ξ‖ ^ 2 - ‖x t‖ ^ 2 := by
      have hsq : ‖(x t - ξ) + ξ‖ ^ 2 = ‖x t - ξ‖ ^ 2 + 2 * ⟪x t - ξ, ξ⟫_ℝ + ‖ξ‖ ^ 2 :=
        norm_add_sq_real (x t - ξ) ξ
      rw [sub_add_cancel] at hsq
      rw [tikhonovPhi_apply]
      linarith
    have hε0 : 0 ≤ ε t := hε_nn t ht.1.le
    have hxt_sq : 0 ≤ ‖x t‖ ^ 2 := sq_nonneg (‖x t‖)
    nlinarith

/-- Explicit convex-combination bound on $\|x(t) - \xi\|^2$ along a Tikhonov trajectory:
$\|x(t) - \xi\|^2 \le \gamma_\varepsilon(t)^{-1}\|x_0 - \xi\|^2 +
(1 - \gamma_\varepsilon(t)^{-1})\|\xi\|^2$. -/
theorem tikhonov_norm_sub_sq_le {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ ξ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hξ : ξ ∈ MonotoneEquation.zeroSet M)
    (hε_cont : ContinuousOn ε (Set.Ici t₀)) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - ξ‖ ^ 2 ≤ (tikhonovGamma t₀ ε t)⁻¹ * ‖x₀ - ξ‖ ^ 2 +
      (1 - (tikhonovGamma t₀ ε t)⁻¹) * ‖ξ‖ ^ 2 := by
  have hx0 : x t₀ = x₀ := (isTikhonovFlowSol_iff.mp hx).1
  rcases ht.eq_or_lt with rfl | ht_lt
  · rw [tikhonovGamma_self, inv_one, one_mul, sub_self, zero_mul, add_zero, hx0]
  have hγ_ac : AbsolutelyContinuousOnInterval (tikhonovGamma t₀ ε) t₀ t :=
    ac_tikhonovGamma hε_cont ht
  have hφ_ac : AbsolutelyContinuousOnInterval (tikhonovPhi x ξ) t₀ t :=
    tikhonov_ac_phi hx ξ ht
  have hprod_ac : AbsolutelyContinuousOnInterval
      (fun u ↦ tikhonovGamma t₀ ε u * tikhonovPhi x ξ u) t₀ t := hγ_ac.mul hφ_ac
  have hrhs_ac : AbsolutelyContinuousOnInterval
      (fun u ↦ tikhonovGamma t₀ ε u * (‖ξ‖ ^ 2 / 2)) t₀ t :=
    (hγ_ac.const_mul (‖ξ‖ ^ 2 / 2)).congr fun u _ ↦ mul_comm _ _
  have hd_le : (deriv fun u ↦ tikhonovGamma t₀ ε u * tikhonovPhi x ξ u) ≤ᵐ[
      volume.restrict (Set.Icc t₀ t)]
      deriv (fun u ↦ tikhonovGamma t₀ ε u * (‖ξ‖ ^ 2 / 2)) := by
    have hineq_ioo := ae_restrict_of_ae_restrict_of_subset
      (fun _ (hu : _ ∈ Set.Ioo t₀ t) ↦ hu.1.le) (tikhonov_ae_deriv_phi_le hM hξ hx hε_nn)
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hφ_ac,
      hineq_ioo] with u hu hφ_d hphi_le
    have hγ_d := hasDerivAt_tikhonovGamma hε_cont hu.1
    have hp_d : HasDerivAt (fun u ↦ tikhonovGamma t₀ ε u * tikhonovPhi x ξ u)
        (ε u * tikhonovGamma t₀ ε u * tikhonovPhi x ξ u +
          tikhonovGamma t₀ ε u * deriv (tikhonovPhi x ξ) u) u :=
      hγ_d.mul hφ_d.hasDerivAt
    have hr_d := hγ_d.mul_const (‖ξ‖ ^ 2 / 2)
    rw [hp_d.deriv, hr_d.deriv]
    have hstep : deriv (tikhonovPhi x ξ) u + ε u * tikhonovPhi x ξ u ≤ (ε u / 2) * ‖ξ‖ ^ 2 := by
      have hnn_phi : 0 ≤ ε u * tikhonovPhi x ξ u :=
        mul_nonneg (hε_nn u hu.1.le) (tikhonovPhi_nonneg x ξ u)
      linarith [hphi_le.1, hphi_le.2]
    have hγ_pos : 0 < tikhonovGamma t₀ ε u := tikhonovGamma_pos t₀ ε u
    nlinarith
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht
    hprod_ac.intervalIntegrable_deriv hrhs_ac.intervalIntegrable_deriv hd_le
  rw [hprod_ac.integral_deriv_eq_sub, hrhs_ac.integral_deriv_eq_sub, tikhonovGamma_self,
    one_mul, one_mul, tikhonovPhi_apply, tikhonovPhi_apply, hx0] at hint_le
  have hγt_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 2 * (tikhonovGamma t₀ ε t)⁻¹)
  have hne : tikhonovGamma t₀ ε t ≠ 0 := hγt_pos.ne'
  have hlhs : 2 * (tikhonovGamma t₀ ε t)⁻¹ *
      (tikhonovGamma t₀ ε t * (‖x t - ξ‖ ^ 2 / 2) - ‖x₀ - ξ‖ ^ 2 / 2) =
      ‖x t - ξ‖ ^ 2 - (tikhonovGamma t₀ ε t)⁻¹ * ‖x₀ - ξ‖ ^ 2 := by
    field_simp [hne]
  have hrhs : 2 * (tikhonovGamma t₀ ε t)⁻¹ *
      (tikhonovGamma t₀ ε t * (‖ξ‖ ^ 2 / 2) - ‖ξ‖ ^ 2 / 2) =
      (1 - (tikhonovGamma t₀ ε t)⁻¹) * ‖ξ‖ ^ 2 := by
    field_simp [hne]
  linarith

/-- Uniform anchor-distance bound $\|x(t) - \xi\| \le D_0(x_0, 0, \xi)$ along a Tikhonov flow
trajectory for $\xi \in \mathrm{zer}\,M$. -/
theorem tikhonov_norm_sub_le_initAnchorBound {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ ξ : H}
    {x : ℝ → H} (hM : IsMonotoneOperator M) (hξ : ξ ∈ MonotoneEquation.zeroSet M)
    (hε_cont : ContinuousOn ε (Set.Ici t₀)) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - ξ‖ ≤ initAnchorBound x₀ 0 ξ := by
  have hsq := tikhonov_norm_sub_sq_le hM hξ hε_cont hε_nn hx ht
  set θ : ℝ := (tikhonovGamma t₀ ε t)⁻¹
  have hθ_nn : 0 ≤ θ := inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le
  have hθ_le : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_tikhonovGamma hε_nn ht)
  have hd1 : ‖x₀ - ξ‖ ≤ initAnchorBound x₀ 0 ξ := norm_sub_left_le_initAnchorBound x₀ 0 ξ
  have hd2 : ‖ξ‖ ≤ initAnchorBound x₀ 0 ξ := by
    simpa only [zero_sub, norm_neg] using norm_sub_right_le_initAnchorBound x₀ 0 ξ
  have hD_nn : 0 ≤ initAnchorBound x₀ 0 ξ := initAnchorBound_nonneg x₀ 0 ξ
  have hsq_D : ‖x t - ξ‖ ^ 2 ≤ initAnchorBound x₀ 0 ξ ^ 2 := by
    have h1 : ‖x₀ - ξ‖ ^ 2 ≤ initAnchorBound x₀ 0 ξ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd1 2
    have h2 : ‖ξ‖ ^ 2 ≤ initAnchorBound x₀ 0 ξ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd2 2
    calc ‖x t - ξ‖ ^ 2 ≤ θ * ‖x₀ - ξ‖ ^ 2 + (1 - θ) * ‖ξ‖ ^ 2 := hsq
      _ ≤ θ * initAnchorBound x₀ 0 ξ ^ 2 + (1 - θ) * initAnchorBound x₀ 0 ξ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hθ_nn)
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ_le))
      _ = initAnchorBound x₀ 0 ξ ^ 2 := by ring
  nlinarith [norm_nonneg (x t - ξ)]

/-- Uniform norm bound $\|x(t)\| \le 2 D_0(x_0, 0, \xi)$ along a Tikhonov flow trajectory for
$\xi \in \mathrm{zer}\,M$. -/
theorem tikhonov_norm_le_two_mul_initAnchorBound {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ ξ : H}
    {x : ℝ → H} (hM : IsMonotoneOperator M) (hξ : ξ ∈ MonotoneEquation.zeroSet M)
    (hε_cont : ContinuousOn ε (Set.Ici t₀)) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t‖ ≤ 2 * initAnchorBound x₀ 0 ξ := by
  have hd1 := tikhonov_norm_sub_le_initAnchorBound hM hξ hε_cont hε_nn hx ht
  have hd2 : ‖ξ‖ ≤ initAnchorBound x₀ 0 ξ := by
    simpa only [zero_sub, norm_neg] using norm_sub_right_le_initAnchorBound x₀ 0 ξ
  calc ‖x t‖ = ‖(x t - ξ) + ξ‖ := by rw [sub_add_cancel]
    _ ≤ ‖x t - ξ‖ + ‖ξ‖ := norm_add_le _ _
    _ ≤ 2 * initAnchorBound x₀ 0 ξ := by linarith

/-- Trajectory boundedness on $[t_0, +\infty)$ for a Tikhonov flow solution when
$\mathrm{zer}\,M \ne \emptyset$. -/
theorem tikhonov_isBounded_image_Ici {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε_cont : ContinuousOn ε (Set.Ici t₀)) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) :
    Bornology.IsBounded (x '' Set.Ici t₀) := by
  obtain ⟨ξ, hξ⟩ := hne
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * initAnchorBound x₀ 0 ξ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx ht

/-- Almost-everywhere differential inequality for $\psi(t) = \frac{1}{2}\|M(x(t)) + \varepsilon(t)
x(t)\|^2$ along a Tikhonov trajectory:
$\dot{\psi}(t) + 2\varepsilon(t)\psi(t) \le -\frac{1}{2}\dot{\varepsilon}(t)\frac{d}{dt}\|x(t)\|^2 =
-\dot{\varepsilon}(t)\langle \dot{x}(t), x(t) \rangle$. -/
theorem tikhonov_ae_deriv_psi_le {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀))
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
      deriv (tikhonovPsi M ε x) t + 2 * ε t * tikhonovPsi M ε x t ≤
          -(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * deriv (fun u ↦ ‖x u‖ ^ 2) t ∧
        -(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * deriv (fun u ↦ ‖x u‖ ^ 2) t =
          -derivWithin ε (Set.Ici t₀) t * ⟪deriv x t, x t⟫_ℝ := by
  obtain ⟨_, hx_ac, hMx_ac, _⟩ := isTikhonovFlowSol_iff.mp hx
  refine ae_restrict_Ici_of_forall_Ioo fun T hT ↦ ?_
  let w : ℝ → H := fun u ↦ M (x u) + ε u • x u
  have hε_ac : AbsolutelyContinuousOnInterval ε t₀ T :=
    (hε.mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
  have hw_ac : AbsolutelyContinuousOnInterval w t₀ T :=
    (hMx_ac T hT.le).add (hε_ac.smul (hx_ac T hT.le))
  have hd_psi : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T),
      deriv (tikhonovPsi M ε x) t = ⟪w t, deriv w t⟫_ℝ := by
    rw [restrict_Ioo_eq_restrict_Icc]
    filter_upwards [AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two hw_ac] with t ht
    have hfun : (fun s ↦ ‖w s‖ ^ 2 / 2) = tikhonovPsi M ε x :=
      funext fun s ↦ (tikhonovPsi_apply M ε x s).symm
    change deriv (tikhonovPsi M ε x) t = ⟪w t, deriv w t⟫_ℝ
    rwa [← hfun]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hd_psi,
    AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo (hMx_ac T hT.le)] with t ht hdp hMx_d
  have hnhds : Set.Ici t₀ ∈ 𝓝 t := Ici_mem_nhds ht.1
  have hx_d : HasDerivAt x (-w t) t := hx.hasDerivAt hε.continuousOn ht.1
  have hdx_eq : deriv x t = -w t := hx_d.deriv
  have hw_eq : w t = -deriv x t := by rw [hdx_eq, neg_neg]
  have hε_d : HasDerivAt ε (derivWithin ε (Set.Ici t₀) t) t :=
    ((hε.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt).hasDerivAt hnhds
  have hw_d : HasDerivAt w
      (deriv (fun u ↦ M (x u)) t + (ε t • deriv x t + derivWithin ε (Set.Ici t₀) t • x t)) t :=
    hMx_d.hasDerivAt.add (hε_d.smul hx_d.differentiableAt.hasDerivAt)
  have hmono : 0 ≤ ⟪deriv x t, deriv (fun u ↦ M (x u)) t⟫_ℝ :=
    MonotoneEquation.inner_deriv_nonneg_of_isMonotoneOperator hM hx_d.differentiableAt hMx_d
  have hnorm_sq_d : HasDerivAt (fun u ↦ ‖x u‖ ^ 2) (2 * ⟪deriv x t, x t⟫_ℝ) t := by
    have hin := hx_d.differentiableAt.hasDerivAt.inner ℝ hx_d.differentiableAt.hasDerivAt
    have h2 : ⟪x t, deriv x t⟫_ℝ + ⟪deriv x t, x t⟫_ℝ = 2 * ⟪deriv x t, x t⟫_ℝ := by
      rw [real_inner_comm (x t) (deriv x t)]; ring
    rw [h2] at hin
    exact hin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
      (real_inner_self_eq_norm_sq (x u)).symm)
  have hrhs_eq : -(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * deriv (fun u ↦ ‖x u‖ ^ 2) t =
      -derivWithin ε (Set.Ici t₀) t * ⟪deriv x t, x t⟫_ℝ := by
    rw [hnorm_sq_d.deriv]; ring
  refine ⟨?_, hrhs_eq⟩
  rw [hrhs_eq, hdp, hw_d.deriv, hw_eq, inner_neg_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpsi_eq : ‖deriv x t‖ ^ 2 = 2 * tikhonovPsi M ε x t := by
    rw [hdx_eq, norm_neg, tikhonovPsi_apply]
    dsimp only [w]; ring
  rw [hpsi_eq]
  linarith

/-- Almost-everywhere derivative expansion and differential inequality for
$\gamma_\varepsilon(t)^2 \psi(t)$ along a Tikhonov trajectory:
$\frac{d}{dt}(\gamma_\varepsilon(t)^2 \psi(t)) = \gamma_\varepsilon(t)^2 \dot{\psi}(t) +
2\varepsilon(t)\gamma_\varepsilon(t)^2\psi(t) \le
-\frac{1}{2}\dot{\varepsilon}(t)\gamma_\varepsilon(t)^2\frac{d}{dt}\|x(t)\|^2 =
-\dot{\varepsilon}(t)\gamma_\varepsilon(t)^2\langle \dot{x}(t), x(t) \rangle$. -/
theorem tikhonov_ae_deriv_gamma_sq_mul_psi_le {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hM : IsMonotoneOperator M) (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀))
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
      deriv (fun u ↦ tikhonovGamma t₀ ε u ^ 2 * tikhonovPsi M ε x u) t =
          tikhonovGamma t₀ ε t ^ 2 * deriv (tikhonovPsi M ε x) t +
            2 * ε t * tikhonovGamma t₀ ε t ^ 2 * tikhonovPsi M ε x t ∧
        tikhonovGamma t₀ ε t ^ 2 * deriv (tikhonovPsi M ε x) t +
            2 * ε t * tikhonovGamma t₀ ε t ^ 2 * tikhonovPsi M ε x t ≤
          -(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * tikhonovGamma t₀ ε t ^ 2 *
            deriv (fun u ↦ ‖x u‖ ^ 2) t ∧
        -(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * tikhonovGamma t₀ ε t ^ 2 *
            deriv (fun u ↦ ‖x u‖ ^ 2) t =
          -derivWithin ε (Set.Ici t₀) t * tikhonovGamma t₀ ε t ^ 2 * ⟪deriv x t, x t⟫_ℝ := by
  refine ae_restrict_Ici_of_forall_Ioo fun T hT ↦ ?_
  have hpsi_ioo := ae_restrict_of_ae_restrict_of_subset
    (fun _ (ht : _ ∈ Set.Ioo t₀ T) ↦ ht.1.le) (tikhonov_ae_deriv_psi_le hM hε hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo (tikhonov_ac_psi hε hx hT.le),
    hpsi_ioo] with t ht hpsi_d hpsi_le
  have hγ_d := hasDerivAt_tikhonovGamma hε.continuousOn ht.1
  have hγ2_d : HasDerivAt (fun u ↦ tikhonovGamma t₀ ε u ^ 2)
      (2 * ε t * tikhonovGamma t₀ ε t ^ 2) t := by
    convert hγ_d.pow 2 using 1; ring
  have hprod_d : HasDerivAt (fun u ↦ tikhonovGamma t₀ ε u ^ 2 * tikhonovPsi M ε x u)
      (2 * ε t * tikhonovGamma t₀ ε t ^ 2 * tikhonovPsi M ε x t +
        tikhonovGamma t₀ ε t ^ 2 * deriv (tikhonovPsi M ε x) t) t :=
    hγ2_d.mul hpsi_d.hasDerivAt
  refine ⟨by rw [hprod_d.deriv]; ring, ?_, ?_⟩
  · have hγ2_nn : 0 ≤ tikhonovGamma t₀ ε t ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hpsi_le.1 hγ2_nn
    linarith
  · calc -(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * tikhonovGamma t₀ ε t ^ 2 *
          deriv (fun u ↦ ‖x u‖ ^ 2) t
        = tikhonovGamma t₀ ε t ^ 2 *
            (-(1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * deriv (fun u ↦ ‖x u‖ ^ 2) t) := by ring
      _ = tikhonovGamma t₀ ε t ^ 2 * (-derivWithin ε (Set.Ici t₀) t * ⟪deriv x t, x t⟫_ℝ) := by
          rw [hpsi_le.2]
      _ = -derivWithin ε (Set.Ici t₀) t * tikhonovGamma t₀ ε t ^ 2 * ⟪deriv x t, x t⟫_ℝ := by ring

end LyapunovBounds

/-! ### Section 2: Strong Convergence to the Minimum-Norm Zero -/

section StrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $M$ is monotone and continuous on a real Hilbert space with $\mathrm{zer}\,M \ne \emptyset$,
$\varepsilon$ satisfies `IsTikhonovReg t₀ ε`, and $\|M(x(t))\| \to 0$ as $t \to +\infty$ along a
Tikhonov trajectory $x$, then $x(t)$ converges strongly to $\pi_{\mathrm{zer}\,M}(0)$. -/
theorem tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε : IsTikhonovReg t₀ ε) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hε_cd, hε_pos, _, hε_div⟩ := isTikhonovReg_iff.mp hε
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε_cd.continuousOn
  have hε_nn : ∀ t ≥ t₀, 0 ≤ ε t := fun t ht ↦ (hε_pos t ht).le
  set ξs : H := Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0
  have hξs : ξs ∈ MonotoneEquation.zeroSet M := nearestPointProj_zeroSet_mem hM hcont hne 0
  let g : ℝ → ℝ := fun t ↦ ⟪x t - ξs, -ξs⟫_ℝ
  have hg_bdd : Bornology.IsBounded (g '' Set.Ici t₀) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨initAnchorBound x₀ 0 ξs * ‖ξs‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Real.norm_eq_abs]
    calc |⟪x t - ξs, -ξs⟫_ℝ| ≤ ‖x t - ξs‖ * ‖-ξs‖ := abs_real_inner_le_norm _ _
      _ = ‖x t - ξs‖ * ‖ξs‖ := by rw [norm_neg]
      _ ≤ initAnchorBound x₀ 0 ξs * ‖ξs‖ := mul_le_mul_of_nonneg_right
          (tikhonov_norm_sub_le_initAnchorBound hM hξs hε_cont hε_nn hx ht) (norm_nonneg _)
  have hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T := fun T hT ↦
    (hε_cont.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hineq : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (tikhonovPhi x ξs) t + ε t * tikhonovPhi x ξs t ≤ ε t * g t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ici,
      tikhonov_ae_deriv_phi_le hM hξs hx hε_nn] with t ht hphi
    have hnn : 0 ≤ ε t * tikhonovPhi x ξs t := mul_nonneg (hε_nn t ht) (tikhonovPhi_nonneg x ξs t)
    have hinner : ε t * g t = -ε t * ⟪x t - ξs, ξs⟫_ℝ := by
      dsimp only [g]; rw [inner_neg_right]; ring
    linarith [hphi.1]
  have hphi_below : BddBelow (tikhonovPhi x ξs '' Set.Ici t₀) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact tikhonovPhi_nonneg x ξs t⟩
  have hlimsup_le : Filter.limsup (tikhonovPhi x ξs) atTop ≤ Filter.limsup g atTop :=
    MonotoneEquation.limsup_le_of_deriv_add_mul_le_of_isBounded
      (fun _ hT ↦ tikhonov_ac_phi hx ξs hT) hε_nn hε_int hineq hε_div hg_bdd hphi_below
  have hg_ev_le : ∀ δ > 0, ∀ᶠ t in atTop, g t ≤ δ := by
    intro δ hδ
    by_contra! hfreq
    have hex_seq : ∀ n : ℕ, ∃ t ≥ max t₀ (n : ℝ), δ < g t :=
      fun n ↦ Filter.frequently_atTop.mp hfreq (max t₀ (n : ℝ))
    let u : ℕ → ℝ := fun n ↦ Classical.choose (hex_seq n)
    have hu_ge_t₀ : ∀ n : ℕ, t₀ ≤ u n :=
      fun n ↦ (le_max_left t₀ (n : ℝ)).trans (Classical.choose_spec (hex_seq n)).1
    have hu_top : Tendsto u atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (le_max_right t₀ (n : ℝ)).trans
        (Classical.choose_spec (hex_seq n)).1) tendsto_natCast_atTop_atTop
    have hu_gt : ∀ n : ℕ, δ < g (u n) := fun n ↦ (Classical.choose_spec (hex_seq n)).2
    have hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀) :=
      tikhonov_isBounded_image_Ici hM hne hε_cont hε_nn hx
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' (x '' Set.Ici t₀))) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hx_bdd
    obtain ⟨x_hat, φ, hφ, hw⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (u := fun n ↦ x (u n))
        fun n ↦ ⟨u n, hu_ge_t₀ n, rfl⟩
    have hx_hat_mem : x_hat ∈ MonotoneEquation.zeroSet M :=
      mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_norm_zero hM hcont hw
        (hM_zero.comp (hu_top.comp hφ.tendsto_atTop))
    have hvi : ⟪x_hat - ξs, -ξs⟫_ℝ ≤ 0 := by
      simpa only [zero_sub] using inner_sub_nearestPointProj_zeroSet_le_zero hM hcont hne 0
        hx_hat_mem
    have hg_sub_tend : Tendsto (fun k ↦ g (u (φ k))) atTop (𝓝 ⟪x_hat - ξs, -ξs⟫_ℝ) := by
      have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ (-ξs))
      have hcongr : (fun k ↦ g (u (φ k))) = fun k ↦ ⟪-ξs, x (u (φ k))⟫_ℝ - ⟪-ξs, ξs⟫_ℝ := by
        ext k; dsimp only [g]; rw [real_inner_comm, inner_sub_right]
      rw [hcongr, show ⟪x_hat - ξs, -ξs⟫_ℝ = ⟪-ξs, x_hat⟫_ℝ - ⟪-ξs, ξs⟫_ℝ by
        rw [real_inner_comm, inner_sub_right]]
      exact hev.sub tendsto_const_nhds
    have hδ_le : δ ≤ ⟪x_hat - ξs, -ξs⟫_ℝ :=
      ge_of_tendsto hg_sub_tend (Eventually.of_forall fun k ↦ (hu_gt (φ k)).le)
    linarith
  have hg_cobdd : IsCoboundedUnder (· ≤ ·) atTop g := by
    obtain ⟨A, hA⟩ := hg_bdd.bddBelow
    exact isCoboundedUnder_le_of_eventually_le atTop (x := A)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht using hA ⟨t, ht, rfl⟩)
  have hlimsup_g_nonpos : Filter.limsup g atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    exact limsup_le_of_le hg_cobdd (hg_ev_le δ hδ)
  have hphi_above : BddAbove (tikhonovPhi x ξs '' Set.Ici t₀) :=
    MonotoneEquation.bddAbove_image_Ici_of_deriv_add_mul_le
      (fun _ hT ↦ tikhonov_ac_phi hx ξs hT) hε_nn hε_int hineq hg_bdd.bddAbove
  have hphi_bdd_atTop : IsBoundedUnder (· ≤ ·) atTop (tikhonovPhi x ξs) := by
    obtain ⟨B, hB⟩ := hphi_above
    exact isBoundedUnder_of_eventually_le (a := B)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht using hB ⟨t, ht, rfl⟩)
  have hphi_zero : Tendsto (tikhonovPhi x ξs) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hlt : Filter.limsup (tikhonovPhi x ξs) atTop < η :=
      (hlimsup_le.trans hlimsup_g_nonpos).trans_lt hη
    filter_upwards [eventually_lt_of_limsup_lt hlt hphi_bdd_atTop] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tikhonovPhi_nonneg x ξs t)]
    exact ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 * tikhonovPhi x ξs t)) atTop (𝓝 0) := by
    have hs : Tendsto (fun t ↦ Real.sqrt (2 * tikhonovPhi x ξs t)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp
        (by simpa only [mul_zero] using hphi_zero.const_mul 2)
    simpa only [Real.sqrt_zero] using hs
  refine hsqrt.congr fun t ↦ ?_
  rw [tikhonovPhi_apply, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (norm_nonneg _)]

end StrongConvergence

/-! ### Section 3: Exact Critical Equation and Inverse-Time Regularization -/

section CriticalSchedule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When $\dot{\varepsilon}(t) + \varepsilon(t)^2 = 0$ on $[t_0, +\infty)$ with $\varepsilon > 0$,
$\varepsilon(t) \gamma_\varepsilon(t) = \varepsilon(t_0)$ is constant and the velocity and operator
residuals satisfy explicit $O(\varepsilon(t))$ bounds on $[t_0, +\infty)$. -/
theorem tikhonov_norm_le_of_derivWithin_add_sq_eq_zero
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ ξ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hξ : ξ ∈ MonotoneEquation.zeroSet M)
    (hε_cd : ContDiffOn ℝ 1 ε (Set.Ici t₀)) (hε_pos : ∀ t ≥ t₀, 0 < ε t)
    (hε_eq : ∀ t ≥ t₀, derivWithin ε (Set.Ici t₀) t + ε t ^ 2 = 0)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ε t * tikhonovGamma t₀ ε t = ε t₀ ∧
      ‖derivWithin x (Set.Ici t₀) t‖ ≤
        (‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ) * ε t ∧
      ‖M (x t)‖ ≤ (‖M x₀‖ / ε t₀ + 4 * initAnchorBound x₀ 0 ξ) * ε t := by
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε_cd.continuousOn
  have hε_nn : ∀ u ≥ t₀, 0 ≤ ε u := fun u hu ↦ (hε_pos u hu).le
  have hconst_prod : ∀ u ≥ t₀, ε u * tikhonovGamma t₀ ε u = ε t₀ := by
    intro u hu
    let P : ℝ → ℝ := derivWithin (tikhonovGamma t₀ ε) (Set.Ici t₀)
    have hP_eq : ∀ r ≥ t₀, P r = ε r * tikhonovGamma t₀ ε r :=
      fun r hr ↦ derivWithin_tikhonovGamma hε_cont hr
    have hP_d : ∀ r ≥ t₀, HasDerivWithinAt P 0 (Set.Ici t₀) r := fun r hr ↦ by
      have hd := hasDerivWithinAt_derivWithin_tikhonovGamma hε_cd hr
      rwa [hε_eq r hr, zero_mul] at hd
    have hP_cont : ContinuousOn P (Set.Ici t₀) := fun r hr ↦ (hP_d r hr).continuousWithinAt
    have hP_mono : MonotoneOn P (Set.Ici t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) hP_cont ?_ ?_
      · rw [interior_Ici]
        exact fun r (hr : t₀ < r) ↦
          ((hP_d r hr.le).hasDerivAt (Ici_mem_nhds hr)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro r (hr : t₀ < r)
        rw [((hP_d r hr.le).hasDerivAt (Ici_mem_nhds hr)).deriv]
    have hP_anti : AntitoneOn P (Set.Ici t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hP_cont ?_ ?_
      · rw [interior_Ici]
        exact fun r (hr : t₀ < r) ↦
          ((hP_d r hr.le).hasDerivAt (Ici_mem_nhds hr)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro r (hr : t₀ < r)
        rw [((hP_d r hr.le).hasDerivAt (Ici_mem_nhds hr)).deriv]
    have heq := le_antisymm (hP_anti le_rfl hu hu) (hP_mono le_rfl hu hu)
    rwa [hP_eq u hu, hP_eq t₀ le_rfl, tikhonovGamma_self, mul_one] at heq
  have hprod_t := hconst_prod t ht
  obtain ⟨hx0, hx_ac, _, _⟩ := isTikhonovFlowSol_iff.mp hx
  have hvel_le : ‖derivWithin x (Set.Ici t₀) t‖ ≤
      (‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ) * ε t := by
    have hsq_le : tikhonovGamma t₀ ε t ^ 2 * ‖M (x t) + ε t • x t‖ ^ 2 ≤
        (‖M x₀‖ + 2 * ε t₀ * initAnchorBound x₀ 0 ξ) ^ 2 := by
      have hint_ineq : tikhonovGamma t₀ ε t ^ 2 * tikhonovPsi M ε x t -
          tikhonovGamma t₀ ε t₀ ^ 2 * tikhonovPsi M ε x t₀ ≤
          ε t₀ ^ 2 * (‖x t‖ ^ 2 / 2 - ‖x t₀‖ ^ 2 / 2) := by
        rcases ht.eq_or_lt with rfl | ht_lt
        · simp
        have hL_ac := tikhonov_ac_gamma_sq_mul_psi hε_cd hx ht
        have hR_ac : AbsolutelyContinuousOnInterval
            (fun u ↦ ε t₀ ^ 2 * (‖x u‖ ^ 2 / 2)) t₀ t :=
          (AbsolutelyContinuousOnInterval.norm_sq_div_two (hx_ac t ht)).const_mul (ε t₀ ^ 2)
        have hd_le : (deriv fun u ↦ tikhonovGamma t₀ ε u ^ 2 * tikhonovPsi M ε x u) ≤ᵐ[
            volume.restrict (Set.Icc t₀ t)]
            deriv (fun u ↦ ε t₀ ^ 2 * (‖x u‖ ^ 2 / 2)) := by
          have hcrit := ae_restrict_of_ae_restrict_of_subset
            (fun _ (hu : _ ∈ Set.Ioo t₀ t) ↦ hu.1.le)
            (tikhonov_ae_deriv_gamma_sq_mul_psi_le hM hε_cd hx)
          rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
          have hnsq := (restrict_Ioo_eq_restrict_Icc (μ := volume) (a := t₀) (b := t)).symm ▸
            AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two (hx_ac t ht)
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hcrit, hnsq] with u hu hcr _
          have hx_d := hx.hasDerivAt hε_cont hu.1
          have hr_d : HasDerivAt (fun r ↦ ε t₀ ^ 2 * (‖x r‖ ^ 2 / 2))
              (ε t₀ ^ 2 * ⟪x u, deriv x u⟫_ℝ) u := by
            have hin := hx_d.differentiableAt.hasDerivAt.inner ℝ hx_d.differentiableAt.hasDerivAt
            have h1 := (hin.const_mul (1 / 2 : ℝ)).const_mul (ε t₀ ^ 2)
            have h2 : ε t₀ ^ 2 * ((1 / 2 : ℝ) * (⟪x u, deriv x u⟫_ℝ + ⟪deriv x u, x u⟫_ℝ)) =
                ε t₀ ^ 2 * ⟪x u, deriv x u⟫_ℝ := by
              rw [real_inner_comm (deriv x u) (x u)]; ring
            rw [h2] at h1
            exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
              dsimp only; rw [real_inner_self_eq_norm_sq]; ring)
          rw [hcr.1, hr_d.deriv]
          have hdu_eps : -derivWithin ε (Set.Ici t₀) u = ε u ^ 2 := by
            linarith [hε_eq u hu.1.le]
          have hpu := hconst_prod u hu.1.le
          have hrhs_rew : -derivWithin ε (Set.Ici t₀) u * tikhonovGamma t₀ ε u ^ 2 *
              ⟪deriv x u, x u⟫_ℝ = ε t₀ ^ 2 * ⟪x u, deriv x u⟫_ℝ := by
            rw [hdu_eps, real_inner_comm (deriv x u) (x u),
              show ε u ^ 2 * tikhonovGamma t₀ ε u ^ 2 = (ε u * tikhonovGamma t₀ ε u) ^ 2 by ring,
              hpu]
          linarith [hcr.2.1, hcr.2.2]
        have hm := intervalIntegral.integral_mono_ae_restrict ht
          hL_ac.intervalIntegrable_deriv hR_ac.intervalIntegrable_deriv hd_le
        rwa [hL_ac.integral_deriv_eq_sub, hR_ac.integral_deriv_eq_sub, ← mul_sub] at hm
      rw [tikhonovGamma_self, one_pow, one_mul, tikhonovPsi_apply, tikhonovPsi_apply, hx0]
        at hint_ineq
      have hexp0 : ‖M x₀ + ε t₀ • x₀‖ ^ 2 + ε t₀ ^ 2 * (‖x t‖ ^ 2 - ‖x₀‖ ^ 2) =
          ‖M x₀‖ ^ 2 + 2 * ε t₀ * ⟪M x₀, x₀⟫_ℝ + ε t₀ ^ 2 * ‖x t‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (hε_pos t₀ le_rfl).le, mul_pow]
        ring
      have hcs : ⟪M x₀, x₀⟫_ℝ ≤ ‖M x₀‖ * ‖x₀‖ := real_inner_le_norm _ _
      have hx0_bd : ‖x₀‖ ≤ 2 * initAnchorBound x₀ 0 ξ := by
        simpa only [hx0] using
          tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx le_rfl
      have hxt_bd : ‖x t‖ ≤ 2 * initAnchorBound x₀ 0 ξ :=
        tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx ht
      have hε0_pos : 0 < ε t₀ := hε_pos t₀ le_rfl
      have hxt_sq : ‖x t‖ ^ 2 ≤ (2 * initAnchorBound x₀ 0 ξ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxt_bd 2
      have hsub_le : tikhonovGamma t₀ ε t ^ 2 * ‖M (x t) + ε t • x t‖ ^ 2 ≤
          ‖M x₀ + ε t₀ • x₀‖ ^ 2 + ε t₀ ^ 2 * (‖x t‖ ^ 2 - ‖x₀‖ ^ 2) := by linarith
      have h2_le : 2 * ε t₀ * ⟪M x₀, x₀⟫_ℝ ≤ 2 * ε t₀ * (‖M x₀‖ * (2 * initAnchorBound x₀ 0 ξ)) :=
        mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul_of_nonneg_left hx0_bd (norm_nonneg _))) (by positivity)
      have h3_le : ε t₀ ^ 2 * ‖x t‖ ^ 2 ≤ ε t₀ ^ 2 * (2 * initAnchorBound x₀ 0 ξ) ^ 2 :=
        mul_le_mul_of_nonneg_left hxt_sq (sq_nonneg _)
      calc tikhonovGamma t₀ ε t ^ 2 * ‖M (x t) + ε t • x t‖ ^ 2
          ≤ ‖M x₀‖ ^ 2 + 2 * ε t₀ * ⟪M x₀, x₀⟫_ℝ + ε t₀ ^ 2 * ‖x t‖ ^ 2 := by linarith
        _ ≤ ‖M x₀‖ ^ 2 + 2 * ε t₀ * (‖M x₀‖ * (2 * initAnchorBound x₀ 0 ξ)) +
              ε t₀ ^ 2 * (2 * initAnchorBound x₀ 0 ξ) ^ 2 := by linarith
        _ = (‖M x₀‖ + 2 * ε t₀ * initAnchorBound x₀ 0 ξ) ^ 2 := by ring
    have hB_nn : 0 ≤ ‖M x₀‖ + 2 * ε t₀ * initAnchorBound x₀ 0 ξ := by
      have := hε_pos t₀ le_rfl
      have := initAnchorBound_nonneg x₀ 0 ξ
      positivity
    have hA_nn : 0 ≤ tikhonovGamma t₀ ε t * ‖M (x t) + ε t • x t‖ :=
      mul_nonneg (tikhonovGamma_pos t₀ ε t).le (norm_nonneg _)
    have hroot : tikhonovGamma t₀ ε t * ‖M (x t) + ε t • x t‖ ≤
        ‖M x₀‖ + 2 * ε t₀ * initAnchorBound x₀ 0 ξ := by
      nlinarith [show (tikhonovGamma t₀ ε t * ‖M (x t) + ε t • x t‖) ^ 2 =
        tikhonovGamma t₀ ε t ^ 2 * ‖M (x t) + ε t • x t‖ ^ 2 by ring]
    rw [hx.derivWithin_Ici hε_cont ht, norm_neg]
    have hε0_pos : 0 < ε t₀ := hε_pos t₀ le_rfl
    have hγt_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
    have hdiv := mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hγt_pos.le)
    rw [inv_mul_cancel_left₀ hγt_pos.ne'] at hdiv
    have hinv_eq : (tikhonovGamma t₀ ε t)⁻¹ = ε t / ε t₀ := by
      rw [eq_div_iff hε0_pos.ne', inv_mul_eq_div, div_eq_iff hγt_pos.ne', hprod_t]
    rw [hinv_eq] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hε0_pos.ne']
  refine ⟨hprod_t, hvel_le, ?_⟩
  have hxt_bd := tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx ht
  have hvel_eq : ‖M (x t) + ε t • x t‖ = ‖derivWithin x (Set.Ici t₀) t‖ := by
    rw [hx.derivWithin_Ici hε_cont ht, norm_neg]
  calc ‖M (x t)‖ = ‖(M (x t) + ε t • x t) - ε t • x t‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖M (x t) + ε t • x t‖ + ‖ε t • x t‖ := norm_sub_le _ _
    _ = ‖derivWithin x (Set.Ici t₀) t‖ + ε t * ‖x t‖ := by
        rw [hvel_eq, norm_smul, Real.norm_of_nonneg (hε_pos t ht).le]
    _ ≤ (‖M x₀‖ / ε t₀ + 2 * initAnchorBound x₀ 0 ξ) * ε t +
          ε t * (2 * initAnchorBound x₀ 0 ξ) :=
        add_le_add hvel_le (mul_le_mul_of_nonneg_left hxt_bd (hε_pos t ht).le)
    _ = (‖M x₀‖ / ε t₀ + 4 * initAnchorBound x₀ 0 ξ) * ε t := by ring

private lemma isTikhonovReg_and_eq_of_inv_add {t₀ c : ℝ} (htc : 0 < t₀ + c) :
    IsTikhonovReg t₀ (fun t ↦ 1 / (t + c)) ∧
      ∀ t ≥ t₀, derivWithin (fun u ↦ 1 / (u + c)) (Set.Ici t₀) t + (1 / (t + c)) ^ 2 = 0 := by
  have hpos_den : ∀ t ≥ t₀, 0 < t + c := fun t ht ↦ by linarith
  have hcd : ContDiffOn ℝ 1 (fun t ↦ 1 / (t + c)) (Set.Ici t₀) :=
    contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) fun t ht ↦ (hpos_den t ht).ne'
  have hd_within : ∀ t ≥ t₀,
      HasDerivWithinAt (fun u ↦ 1 / (u + c)) (-1 / (t + c) ^ 2) (Set.Ici t₀) t := fun t ht ↦ by
    have hd1 : HasDerivWithinAt (fun u ↦ u + c) 1 (Set.Ici t₀) t :=
      (HasDerivAt.add_const c (hasDerivAt_id t)).hasDerivWithinAt
    have hd2 := (hasDerivWithinAt_const t (Set.Ici t₀) (1 : ℝ)).div hd1 (hpos_den t ht).ne'
    exact hd2.congr_deriv (by ring)
  have hzero : Tendsto (fun t ↦ 1 / (t + c)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))
    exact h.congr fun t ↦ (one_div (t + c)).symm
  have hdiv : Tendsto (fun t ↦ ∫ u in t₀..t, 1 / (u + c)) atTop atTop := by
    have hint_eq : ∀ᶠ t in atTop, ∫ u in t₀..t, 1 / (u + c) =
        Real.log (t + c) - Real.log (t₀ + c) := by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hcont_log : ContinuousOn (fun u ↦ Real.log (u + c)) (uIcc t₀ t) := by
        rw [uIcc_of_le ht]
        exact Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
          fun u hu ↦ (hpos_den u hu.1).ne'
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_log (fun u hu ↦ ?_)
        ((hcd.continuousOn.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
          ).intervalIntegrable)
      rw [min_eq_left ht] at hu
      have hd_log : HasDerivAt (fun r ↦ Real.log (r + c)) (1 / (u + c)) u := by
        have hd := (HasDerivAt.add_const c (hasDerivAt_id u)).log (hpos_den u hu.1.le).ne'
        exact hd.congr_deriv (by simp [one_div])
      exact hd_log.hasDerivWithinAt
    rw [tendsto_congr' hint_eq]
    exact (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)).atTop_add
      tendsto_const_nhds
  refine ⟨isTikhonovReg_iff.mpr ⟨hcd, fun t ht ↦ div_pos one_pos (hpos_den t ht), hzero, hdiv⟩,
    fun t ht ↦ ?_⟩
  rw [(hd_within t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)]
  have htc_ne : t + c ≠ 0 := (hpos_den t ht).ne'
  field_simp [htc_ne]
  ring

/-- Shifted inverse-time Tikhonov schedule $\varepsilon(t) = \frac{1}{t + c}$ ($t_0 \ge 0$,
$c > 0$): $\|\dot{x}(t)\| = O(\frac{1}{t + c})$, $\|M(x(t))\| = O(\frac{1}{t + c})$, and $x(t)
\to \pi_{\mathrm{zer}\,M}(0)$ strongly as $t \to +\infty$. -/
theorem tikhonov_inv_t_add_const_rates_and_tendsto
    {M : H → H} {t₀ c : ℝ} {x₀ : H} {x : ℝ → H}
    (ht₀ : 0 ≤ t₀) (hc : 0 < c) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsTikhonovFlowSol M (fun t ↦ 1 / (t + c)) t₀ x₀ x) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / (t + c)) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / (t + c)) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hreg, heq⟩ := isTikhonovReg_and_eq_of_inv_add (by linarith : 0 < t₀ + c)
  obtain ⟨hε_cd, hε_pos, hε_zero, _⟩ := isTikhonovReg_iff.mp hreg
  obtain ⟨ξ, hξ⟩ := hne
  have hvel_O : (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / (t + c)) := by
    refine IsBigO.of_bound (‖M x₀‖ / (1 / (t₀ + c)) + 2 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hε_pos t ht).le]
    exact (tikhonov_norm_le_of_derivWithin_add_sq_eq_zero hM hξ hε_cd hε_pos heq hx ht).2.1
  have hop_O : (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / (t + c)) := by
    refine IsBigO.of_bound (‖M x₀‖ / (1 / (t₀ + c)) + 4 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hε_pos t ht).le]
    exact (tikhonov_norm_le_of_derivWithin_add_sq_eq_zero hM hξ hε_cd hε_pos heq hx ht).2.2
  have hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0) := hop_O.trans_tendsto hε_zero
  exact ⟨hvel_O, hop_O,
    tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero hM hcont ⟨ξ, hξ⟩ hreg hx hM_zero⟩

/-- Inverse-time Tikhonov schedule $\varepsilon(t) = \frac{1}{t}$ ($t_0 > 0$):
$\|\dot{x}(t)\| = O(\frac{1}{t})$, $\|M(x(t))\| = O(\frac{1}{t})$, and $x(t)$ converges strongly
to $\pi_{\mathrm{zer}\,M}(0)$ as $t \to +\infty$. -/
theorem tikhonov_inv_t_rates_and_tendsto
    {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsTikhonovFlowSol M (fun t ↦ 1 / t) t₀ x₀ x) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / t) ∧
      (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / t) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hreg, heq⟩ := isTikhonovReg_and_eq_of_inv_add (c := 0) (by linarith)
  simp only [add_zero] at hreg heq
  obtain ⟨hε_cd, hε_pos, hε_zero, _⟩ := isTikhonovReg_iff.mp hreg
  obtain ⟨ξ, hξ⟩ := hne
  have hvel_O : (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / t) := by
    refine IsBigO.of_bound (‖M x₀‖ / (1 / t₀) + 2 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hε_pos t ht).le]
    exact (tikhonov_norm_le_of_derivWithin_add_sq_eq_zero hM hξ hε_cd hε_pos heq hx ht).2.1
  have hop_O : (fun t ↦ ‖M (x t)‖) =O[atTop] (fun t ↦ 1 / t) := by
    refine IsBigO.of_bound (‖M x₀‖ / (1 / t₀) + 4 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hε_pos t ht).le]
    exact (tikhonov_norm_le_of_derivWithin_add_sq_eq_zero hM hξ hε_cd hε_pos heq hx ht).2.2
  have hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0) := hop_O.trans_tendsto hε_zero
  exact ⟨hvel_O, hop_O,
    tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero hM hcont ⟨ξ, hξ⟩ hreg hx hM_zero⟩

end CriticalSchedule

/-! ### Section 4: Brézis–Grönwall Pre-Rates and General Strong Convergence -/

section PreRatesAndStrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise Brézis–Grönwall upper bounds for $\|\dot{x}(t)\|$ and $\|M(x(t))\|$ along a
Tikhonov trajectory when $\varepsilon$ is $C^1$ on $[t_0, +\infty)$:
$\|\dot{x}(t)\| \le \gamma_\varepsilon(t)^{-1}(\|M x_0\| + 2 D_0(x_0, 0, \xi)(\varepsilon(t_0) +
\int_{t_0}^t |\dot{\varepsilon}(u)| \gamma_\varepsilon(u)\,du))$,
and $\|M(x(t))\|$ obeys the same bound plus $2 D_0(x_0, 0, \xi) \varepsilon(t)$. -/
theorem tikhonov_pointwise_vel_and_op_le
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ ξ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hξ : ξ ∈ MonotoneEquation.zeroSet M)
    (hε_cd : ContDiffOn ℝ 1 ε (Set.Ici t₀)) (hε_pos : ∀ t ≥ t₀, 0 < ε t)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ‖derivWithin x (Set.Ici t₀) t‖ ≤
        (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
          (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) ∧
      ‖M (x t)‖ ≤
        (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
          (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) +
          2 * initAnchorBound x₀ 0 ξ * ε t := by
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε_cd.continuousOn
  have hε_nn : ∀ u ≥ t₀, 0 ≤ ε u := fun u hu ↦ (hε_pos u hu).le
  obtain ⟨hx0, _, hMx_ac, _⟩ := isTikhonovFlowSol_iff.mp hx
  let w : ℝ → H := fun u ↦ M (x u) + ε u • x u
  have hε_d_cont : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
    hε_cd.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
  let φ : ℝ → ℝ := fun u ↦ tikhonovGamma t₀ ε u * ‖w u‖
  let g : ℝ → ℝ := fun u ↦ 2 * initAnchorBound x₀ 0 ξ *
    (|derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)
  let c : ℝ := ‖M x₀ + ε t₀ • x₀‖
  have hx_cont : ContinuousOn x (Set.Ici t₀) := hx.continuousOn
  have hMx_cont : ContinuousOn (fun u ↦ M (x u)) (Set.Ici t₀) := hx.continuousOn_comp
  have hw_cont : ContinuousOn w (Set.Ici t₀) :=
    hMx_cont.add (hε_cont.smul hx_cont)
  have hγ_cont : ContinuousOn (tikhonovGamma t₀ ε) (Set.Ici t₀) := fun s hs ↦
    (hasDerivWithinAt_tikhonovGamma hε_cont hs).continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ t) :=
    (hγ_cont.mono Icc_subset_Ici_self).mul (hw_cont.norm.mono Icc_subset_Ici_self)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
    continuousOn_const.mul ((hε_d_cont.abs.mono Icc_subset_Ici_self).mul
      (hγ_cont.mono Icc_subset_Ici_self))
  have hφ_int : ∀ s ∈ Set.Icc t₀ t,
      φ s ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ u in t₀..s, g u * φ u := by
    intro s hs
    have hL_eq : φ s ^ 2 / 2 = tikhonovGamma t₀ ε s ^ 2 * tikhonovPsi M ε x s := by
      dsimp only [φ, w]; rw [tikhonovPsi_apply]; ring
    have hc_eq : c ^ 2 / 2 = tikhonovGamma t₀ ε t₀ ^ 2 * tikhonovPsi M ε x t₀ := by
      rw [tikhonovGamma_self, one_pow, one_mul, tikhonovPsi_apply, hx0]
    rw [hL_eq, hc_eq]
    rcases hs.1.eq_or_lt with rfl | hs_lt
    · simp
    have hL_ac := tikhonov_ac_gamma_sq_mul_psi hε_cd hx hs.1
    have hgφ_int : IntervalIntegrable (fun u ↦ g u * φ u) volume t₀ s :=
      ((hg_cont.mono (Icc_subset_Icc_right hs.2)).mul
        (hφ_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
    have hR_ac : AbsolutelyContinuousOnInterval
        (fun r ↦ tikhonovGamma t₀ ε t₀ ^ 2 * tikhonovPsi M ε x t₀ + ∫ u in t₀..r, g u * φ u)
        t₀ s :=
      ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hgφ_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hd_le : (deriv fun u ↦ tikhonovGamma t₀ ε u ^ 2 * tikhonovPsi M ε x u) ≤ᵐ[
        volume.restrict (Set.Icc t₀ s)]
        deriv (fun r ↦ tikhonovGamma t₀ ε t₀ ^ 2 * tikhonovPsi M ε x t₀ +
          ∫ u in t₀..r, g u * φ u) := by
      have hcrit := ae_restrict_of_ae_restrict_of_subset
        (fun _ (hu : _ ∈ Set.Ioo t₀ s) ↦ hu.1.le)
        (tikhonov_ae_deriv_gamma_sq_mul_psi_le hM hε_cd hx)
      rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hcrit] with u hu hcr
      have hcont_gφ : ContinuousAt (fun r ↦ g r * φ r) u :=
        ((hg_cont.mul hφ_cont) u ⟨hu.1.le, hu.2.le.trans hs.2⟩).continuousAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))
      have hsm_gφ : StronglyMeasurableAtFilter (fun r ↦ g r * φ r) (𝓝 u) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          ((hg_cont.mul hφ_cont).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
          u hu
      have hgφ_int_u : IntervalIntegrable (fun r ↦ g r * φ r) volume t₀ u :=
        hgφ_int.mono_set (by
          rw [uIcc_of_le hu.1.le, uIcc_of_le hs_lt.le]; exact Icc_subset_Icc_right hu.2.le)
      have hint_d : HasDerivAt (fun r ↦ tikhonovGamma t₀ ε t₀ ^ 2 * tikhonovPsi M ε x t₀ +
          ∫ v in t₀..r, g v * φ v) (g u * φ u) u :=
        (intervalIntegral.integral_hasDerivAt_right (a := t₀) (b := u) (f := fun r ↦ g r * φ r)
          hgφ_int_u hsm_gφ hcont_gφ).const_add _
      rw [hcr.1, hint_d.deriv]
      have hdx_eq : deriv x u = -w u := (hx.hasDerivAt hε_cont hu.1).deriv
      have hcs_in : -derivWithin ε (Set.Ici t₀) u * ⟪deriv x u, x u⟫_ℝ ≤
          |derivWithin ε (Set.Ici t₀) u| * (‖deriv x u‖ * ‖x u‖) := by
        calc -derivWithin ε (Set.Ici t₀) u * ⟪deriv x u, x u⟫_ℝ
            ≤ |-derivWithin ε (Set.Ici t₀) u * ⟪deriv x u, x u⟫_ℝ| := le_abs_self _
          _ = |derivWithin ε (Set.Ici t₀) u| * |⟪deriv x u, x u⟫_ℝ| := by
              rw [abs_mul, abs_neg]
          _ ≤ |derivWithin ε (Set.Ici t₀) u| * (‖deriv x u‖ * ‖x u‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      have hxu_bd : ‖x u‖ ≤ 2 * initAnchorBound x₀ 0 ξ :=
        tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx hu.1.le
      have hdx_nm : ‖deriv x u‖ = ‖w u‖ := by rw [hdx_eq, norm_neg]
      have hmul_cs : -derivWithin ε (Set.Ici t₀) u * tikhonovGamma t₀ ε u ^ 2 *
          ⟪deriv x u, x u⟫_ℝ ≤ g u * φ u := by
        rw [show -derivWithin ε (Set.Ici t₀) u * tikhonovGamma t₀ ε u ^ 2 * ⟪deriv x u, x u⟫_ℝ =
          tikhonovGamma t₀ ε u ^ 2 * (-derivWithin ε (Set.Ici t₀) u * ⟪deriv x u, x u⟫_ℝ) by
          ring]
        have h2 : tikhonovGamma t₀ ε u ^ 2 * (-derivWithin ε (Set.Ici t₀) u * ⟪deriv x u, x u⟫_ℝ) ≤
            tikhonovGamma t₀ ε u ^ 2 *
              (|derivWithin ε (Set.Ici t₀) u| * (‖w u‖ * (2 * initAnchorBound x₀ 0 ξ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine hcs_in.trans ?_
          rw [hdx_nm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxu_bd (norm_nonneg _)) (abs_nonneg _)
        exact h2.trans_eq (by dsimp only [g, φ]; ring)
      linarith [hcr.2.1, hcr.2.2, hmul_cs]
    have hm := intervalIntegral.integral_mono_ae_restrict hs.1
      hL_ac.intervalIntegrable_deriv hR_ac.intervalIntegrable_deriv hd_le
    rw [hL_ac.integral_deriv_eq_sub, hR_ac.integral_deriv_eq_sub] at hm
    simp only [intervalIntegral.integral_same, add_zero] at hm
    linarith
  have hbrez := TauCeti.brezis_gronwall_le hφ_cont
    (fun s _ ↦ mul_nonneg (tikhonovGamma_pos t₀ ε s).le (norm_nonneg _))
    (norm_nonneg _) (hg_cont.integrableOn_Icc)
    (ae_restrict_of_ae (Eventually.of_forall fun u ↦
      mul_nonneg (mul_nonneg zero_le_two (initAnchorBound_nonneg x₀ 0 ξ))
        (mul_nonneg (abs_nonneg _) (tikhonovGamma_pos t₀ ε u).le)))
    hφ_int t ⟨ht, le_rfl⟩
  have hinit_bd : c ≤ ‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ * ε t₀ := by
    have hx0_bd : ‖x₀‖ ≤ 2 * initAnchorBound x₀ 0 ξ := by
      simpa only [hx0] using tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx le_rfl
    have hε0_nn : 0 ≤ ε t₀ := (hε_pos t₀ le_rfl).le
    calc c ≤ ‖M x₀‖ + ‖ε t₀ • x₀‖ := norm_add_le _ _
      _ = ‖M x₀‖ + ε t₀ * ‖x₀‖ := by rw [norm_smul, Real.norm_of_nonneg hε0_nn]
      _ ≤ ‖M x₀‖ + ε t₀ * (2 * initAnchorBound x₀ 0 ξ) := by gcongr
      _ = ‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ * ε t₀ := by ring
  have hγt_pos : 0 < tikhonovGamma t₀ ε t := tikhonovGamma_pos t₀ ε t
  have hvel_le : ‖derivWithin x (Set.Ici t₀) t‖ ≤
      (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
        (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)) := by
    have hint_g : ∫ u in t₀..t, g u = 2 * initAnchorBound x₀ 0 ξ *
        ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u :=
      intervalIntegral.integral_const_mul _ _
    have hφ_le : tikhonovGamma t₀ ε t * ‖w t‖ ≤
        ‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ *
          (ε t₀ + ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) := by
      change φ t ≤ _
      linarith [hbrez, hint_g]
    have hdiv := mul_le_mul_of_nonneg_left hφ_le (inv_nonneg.mpr hγt_pos.le)
    rw [inv_mul_cancel_left₀ hγt_pos.ne'] at hdiv
    rwa [hx.derivWithin_Ici hε_cont ht, norm_neg]
  refine ⟨hvel_le, ?_⟩
  have hxt_bd := tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx ht
  have hvel_eq : ‖w t‖ = ‖derivWithin x (Set.Ici t₀) t‖ := by
    rw [hx.derivWithin_Ici hε_cont ht, norm_neg]
  have hD_nn : 0 ≤ 2 * initAnchorBound x₀ 0 ξ := by
    linarith [initAnchorBound_nonneg x₀ 0 ξ]
  calc ‖M (x t)‖ = ‖w t - ε t • x t‖ := by simp only [w, add_sub_cancel_right]
    _ ≤ ‖w t‖ + ‖ε t • x t‖ := norm_sub_le _ _
    _ = ‖derivWithin x (Set.Ici t₀) t‖ + ε t * ‖x t‖ := by
        rw [hvel_eq, norm_smul, Real.norm_of_nonneg (hε_pos t ht).le]
    _ ≤ _ + 2 * initAnchorBound x₀ 0 ξ * ε t := by
        linarith [hvel_le, mul_le_mul_of_nonneg_left hxt_bd (hε_pos t ht).le]

/-- General Brézis–Grönwall pre-rate theorem:
$\|\dot{x}(t)\| = O(\gamma_\varepsilon(t)^{-1}) + O(\gamma_\varepsilon(t)^{-1}\int_{t_0}^t
|\dot{\varepsilon}(u)|\gamma_\varepsilon(u)\,du)$ and $\|M(x(t))\|$ satisfies the same
bound plus $O(\varepsilon(t))$. -/
theorem tikhonov_pre_rates
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε_cd : ContDiffOn ℝ 1 ε (Set.Ici t₀)) (hε_pos : ∀ t ≥ t₀, 0 < ε t)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) :
    ∃ (v₁ v₂ : ℝ → ℝ),
      (∀ t ≥ t₀, ‖derivWithin x (Set.Ici t₀) t‖ = v₁ t + v₂ t) ∧
      v₁ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) ∧
      v₂ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ *
        ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) ∧
      ∃ (m₁ m₂ m₃ : ℝ → ℝ),
        (∀ t ≥ t₀, ‖M (x t)‖ = m₁ t + m₂ t + m₃ t) ∧
        m₁ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) ∧
        m₂ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ *
          ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) ∧
        m₃ =O[atTop] ε := by
  obtain ⟨ξ, hξ⟩ := hne
  have hD_nn : 0 ≤ 2 * initAnchorBound x₀ 0 ξ := by linarith [initAnchorBound_nonneg x₀ 0 ξ]
  let A : ℝ → ℝ := fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ * (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ * ε t₀)
  let B : ℝ → ℝ := fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ * (2 * initAnchorBound x₀ 0 ξ *
    ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u)
  let C : ℝ → ℝ := fun t ↦ 2 * initAnchorBound x₀ 0 ξ * ε t
  have hA_nn : ∀ t ≥ t₀, 0 ≤ A t := fun t _ ↦ mul_nonneg
    (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)
    (add_nonneg (norm_nonneg _) (mul_nonneg hD_nn (hε_pos t₀ le_rfl).le))
  have hB_nn : ∀ t ≥ t₀, 0 ≤ B t := fun t ht ↦ mul_nonneg
    (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)
    (mul_nonneg hD_nn (intervalIntegral.integral_nonneg ht fun u _ ↦
      mul_nonneg (abs_nonneg _) (tikhonovGamma_pos t₀ ε u).le))
  have hC_nn : ∀ t ≥ t₀, 0 ≤ C t := fun t ht ↦ mul_nonneg hD_nn (hε_pos t ht).le
  have h_vel_le : ∀ t ≥ t₀, ‖derivWithin x (Set.Ici t₀) t‖ ≤ A t + B t := fun t ht ↦ by
    have hp := (tikhonov_pointwise_vel_and_op_le hM hξ hε_cd hε_pos hx ht).1
    dsimp only [A, B]; linarith
  have h_op_le : ∀ t ≥ t₀, ‖M (x t)‖ ≤ A t + B t + C t := fun t ht ↦ by
    have hp := (tikhonov_pointwise_vel_and_op_le hM hξ hε_cd hε_pos hx ht).2
    dsimp only [A, B, C]; linarith
  let v₁ : ℝ → ℝ := fun t ↦ min ‖derivWithin x (Set.Ici t₀) t‖ (A t)
  let v₂ : ℝ → ℝ := fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖ - v₁ t
  have hv₁_O : v₁ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
    refine IsBigO.of_bound (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ * ε t₀) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (hA_nn t ht)),
      Real.norm_of_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)]
    exact (min_le_right _ _).trans_eq (mul_comm _ _)
  have hv₂_O : v₂ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ *
      ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) := by
    refine IsBigO.of_bound (2 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hint_nn : 0 ≤ (tikhonovGamma t₀ ε t)⁻¹ *
        ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u :=
      mul_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)
        (intervalIntegral.integral_nonneg ht fun u _ ↦
          mul_nonneg (abs_nonneg _) (tikhonovGamma_pos t₀ ε u).le)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), Real.norm_of_nonneg hint_nn]
    have hle_B : v₂ t ≤ B t := by
      dsimp only [v₂, v₁]
      rcases le_total ‖derivWithin x (Set.Ici t₀) t‖ (A t) with h | h
      · rw [min_eq_left h, sub_self]; exact hB_nn t ht
      · rw [min_eq_right h]; linarith [h_vel_le t ht]
    exact hle_B.trans_eq (by dsimp only [B]; ring)
  let m₁ : ℝ → ℝ := fun t ↦ min ‖M (x t)‖ (A t)
  let r₁ : ℝ → ℝ := fun t ↦ ‖M (x t)‖ - m₁ t
  let m₂ : ℝ → ℝ := fun t ↦ min (r₁ t) (B t)
  let m₃ : ℝ → ℝ := fun t ↦ r₁ t - m₂ t
  have hm₁_O : m₁ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) := by
    refine IsBigO.of_bound (‖M x₀‖ + 2 * initAnchorBound x₀ 0 ξ * ε t₀) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (hA_nn t ht)),
      Real.norm_of_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)]
    exact (min_le_right _ _).trans_eq (mul_comm _ _)
  have hm₂_O : m₂ =O[atTop] (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ *
      ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) := by
    refine IsBigO.of_bound (2 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hint_nn : 0 ≤ (tikhonovGamma t₀ ε t)⁻¹ *
        ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u :=
      mul_nonneg (inv_nonneg.mpr (tikhonovGamma_pos t₀ ε t).le)
        (intervalIntegral.integral_nonneg ht fun u _ ↦
          mul_nonneg (abs_nonneg _) (tikhonovGamma_pos t₀ ε u).le)
    rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr (min_le_left _ _)) (hB_nn t ht)),
      Real.norm_of_nonneg hint_nn]
    exact (min_le_right _ _).trans_eq (by dsimp only [B]; ring)
  have hm₃_O : m₃ =O[atTop] ε := by
    refine IsBigO.of_bound (2 * initAnchorBound x₀ 0 ξ) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),
      Real.norm_of_nonneg (hε_pos t ht).le]
    have hle_C : m₃ t ≤ C t := by
      dsimp only [m₃, r₁, m₁, m₂]
      rcases le_total ‖M (x t)‖ (A t) with h1 | h1
      · rw [min_eq_left h1, sub_self, min_eq_left (hB_nn t ht), sub_self]; exact hC_nn t ht
      · rw [min_eq_right h1]
        rcases le_total (‖M (x t)‖ - A t) (B t) with h2 | h2
        · rw [min_eq_left h2, sub_self]; exact hC_nn t ht
        · rw [min_eq_right h2]; linarith [h_op_le t ht]
    exact hle_C
  exact ⟨v₁, v₂, fun t _ ↦ by dsimp only [v₂]; ring, hv₁_O, hv₂_O,
    m₁, m₂, m₃, fun t _ ↦ by dsimp only [m₃, r₁]; ring, hm₁_O, hm₂_O, hm₃_O⟩

/-- Strong convergence theorem (`thm:Tikh`): if $M$ is monotone and continuous with
$\mathrm{zer}\,M \ne \emptyset$, $\varepsilon$ satisfies `IsTikhonovReg t₀ ε`, and either
$\int_{t_0}^{+\infty} |\dot{\varepsilon}(t)|\,dt < +\infty$ or
$|\dot{\varepsilon}(t)| / \varepsilon(t) \to 0$, then $\|M(x(t))\| \to 0$ and $x(t)$ converges
strongly to $\pi_{\mathrm{zer}\,M}(0)$ as $t \to +\infty$. -/
theorem tikhonov_tendsto_zero_and_nearestPointProj
    {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hε : IsTikhonovReg t₀ ε) (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hreg_cond : IntegrableOn (fun t ↦ |derivWithin ε (Set.Ici t₀) t|) (Set.Ici t₀) volume ∨
      Tendsto (fun t ↦ |derivWithin ε (Set.Ici t₀) t| / ε t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hε_cd, hε_pos, hε_zero, hε_div⟩ := isTikhonovReg_iff.mp hε
  have hε_cont : ContinuousOn ε (Set.Ici t₀) := hε_cd.continuousOn
  have hε_nn : ∀ t ≥ t₀, 0 ≤ ε t := fun t ht ↦ (hε_pos t ht).le
  have hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0) := by
    rcases hreg_cond with hBV | hlim
    · obtain ⟨_, _, _, _, _, m₁, m₂, m₃, hm_eq, hm₁_O, hm₂_O, hm₃_O⟩ :=
        tikhonov_pre_rates hM hne hε_cd hε_pos hx
      have hγ_top : Tendsto (tikhonovGamma t₀ ε) atTop atTop := tendsto_tikhonovGamma_atTop hε_div
      have hγ_inv_zero : Tendsto (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hγ_top
      have hm₁_zero : Tendsto m₁ atTop (𝓝 0) := hm₁_O.trans_tendsto hγ_inv_zero
      have hces : Tendsto (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ *
          ∫ u in t₀..t, tikhonovGamma t₀ ε u * |derivWithin ε (Set.Ici t₀) u|) atTop (𝓝 0) :=
        MonotoneEquation.tendsto_inv_mul_integral_mul_zero
          (fun _ _ ↦ abs_nonneg _) hBV (fun t _ ↦ (tikhonovGamma_pos t₀ ε t).le)
          (strictMonoOn_tikhonovGamma hε_cont hε_pos).monotoneOn hγ_top
      have hces' : Tendsto (fun t ↦ (tikhonovGamma t₀ ε t)⁻¹ *
          ∫ u in t₀..t, |derivWithin ε (Set.Ici t₀) u| * tikhonovGamma t₀ ε u) atTop (𝓝 0) :=
        hces.congr fun t ↦ by
          congr 1; exact intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
      have hm₂_zero : Tendsto m₂ atTop (𝓝 0) := hm₂_O.trans_tendsto hces'
      have hm₃_zero : Tendsto m₃ atTop (𝓝 0) := hm₃_O.trans_tendsto hε_zero
      have hsum : Tendsto (fun t ↦ m₁ t + m₂ t + m₃ t) atTop (𝓝 0) := by
        simpa only [add_zero] using (hm₁_zero.add hm₂_zero).add hm₃_zero
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht using (hm_eq t ht).symm
    · obtain ⟨ξ, hξ⟩ := hne
      let g : ℝ → ℝ := fun t ↦ 2 * initAnchorBound x₀ 0 ξ ^ 2 *
        (|derivWithin ε (Set.Ici t₀) t| / ε t) ^ 2
      have hg_zero : Tendsto g atTop (𝓝 0) := by
        have hsq : Tendsto (fun t ↦ (|derivWithin ε (Set.Ici t₀) t| / ε t) ^ 2) atTop (𝓝 0) := by
          simpa only [sq, mul_zero] using hlim.pow 2
        simpa only [mul_zero] using hsq.const_mul (2 * initAnchorBound x₀ 0 ξ ^ 2)
      have hg_bdd : Bornology.IsBounded (g '' Set.Ici t₀) := by
        have hcont_g : ContinuousOn g (Set.Ici t₀) := by
          have hd_cont : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
            hε_cd.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
          exact continuousOn_const.mul
            (((hd_cont.abs.div hε_cont fun t ht ↦ (hε_pos t ht).ne').pow 2))
        obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hg_zero 1 zero_lt_one
        let K : ℝ := max t₀ T₁
        have hcmp : IsCompact (g '' Set.Icc t₀ K) :=
          isCompact_Icc.image_of_continuousOn (hcont_g.mono Icc_subset_Ici_self)
        obtain ⟨B, hB⟩ := hcmp.isBounded.exists_norm_le
        refine isBounded_iff_forall_norm_le.mpr ⟨max B 1, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t K with hle | hgt
        · exact (hB (g t) ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
        · have h1 := hT₁ t ((le_max_right t₀ T₁).trans hgt.le)
          rw [Real.dist_eq, sub_zero] at h1
          exact h1.le.trans (le_max_right _ _)
      have hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T := fun T hT ↦
        (hε_cont.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hineq : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
          deriv (tikhonovPsi M ε x) t + ε t * tikhonovPsi M ε x t ≤ ε t * g t := by
        rw [← restrict_Ioi_eq_restrict_Ici]
        have hpsi_ioi := ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
          (tikhonov_ae_deriv_psi_le hM hε_cd hx)
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hpsi_ioi] with t (ht : t₀ < t) hpsi
        have hεt_pos : 0 < ε t := hε_pos t ht.le
        have hdx_eq : deriv x t = -(M (x t) + ε t • x t) :=
          (hx.hasDerivAt hε_cont ht).deriv
        have hpsi_val : 2 * tikhonovPsi M ε x t = ‖deriv x t‖ ^ 2 := by
          rw [hdx_eq, norm_neg, tikhonovPsi_apply]; ring
        have hxt_bd : ‖x t‖ ≤ 2 * initAnchorBound x₀ 0 ξ :=
          tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx ht.le
        have hcs : -derivWithin ε (Set.Ici t₀) t * ⟪deriv x t, x t⟫_ℝ ≤
            |derivWithin ε (Set.Ici t₀) t| * ‖deriv x t‖ * ‖x t‖ := by
          calc -derivWithin ε (Set.Ici t₀) t * ⟪deriv x t, x t⟫_ℝ
              ≤ |-derivWithin ε (Set.Ici t₀) t * ⟪deriv x t, x t⟫_ℝ| := le_abs_self _
            _ = |derivWithin ε (Set.Ici t₀) t| * |⟪deriv x t, x t⟫_ℝ| := by
                rw [abs_mul, abs_neg]
            _ ≤ |derivWithin ε (Set.Ici t₀) t| * (‖deriv x t‖ * ‖x t‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ = _ := by ring
        have hsq_comp : |derivWithin ε (Set.Ici t₀) t| * ‖deriv x t‖ * ‖x t‖ -
            (1 / 2 : ℝ) * ε t * ‖deriv x t‖ ^ 2 ≤
            (1 / 2 : ℝ) * (|derivWithin ε (Set.Ici t₀) t| ^ 2 / ε t) * ‖x t‖ ^ 2 := by
          have hcomp : 0 ≤ (1 / 2 : ℝ) * ε t *
              (‖deriv x t‖ - (|derivWithin ε (Set.Ici t₀) t| / ε t) * ‖x t‖) ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) hεt_pos.le) (sq_nonneg _)
          have hid : (1 / 2 : ℝ) * ε t *
              (‖deriv x t‖ - (|derivWithin ε (Set.Ici t₀) t| / ε t) * ‖x t‖) ^ 2 =
              (1 / 2 : ℝ) * ε t * ‖deriv x t‖ ^ 2 -
                |derivWithin ε (Set.Ici t₀) t| * ‖deriv x t‖ * ‖x t‖ +
                (1 / 2 : ℝ) * (|derivWithin ε (Set.Ici t₀) t| ^ 2 / ε t) * ‖x t‖ ^ 2 := by
            field_simp [hεt_pos.ne']
            ring
          linarith
        have hxt_sq : ‖x t‖ ^ 2 ≤ (2 * initAnchorBound x₀ 0 ξ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hxt_bd 2
        have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (|derivWithin ε (Set.Ici t₀) t| ^ 2 / ε t) :=
          mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hεt_pos.le)
        have hbd_g : (1 / 2 : ℝ) * (|derivWithin ε (Set.Ici t₀) t| ^ 2 / ε t) * ‖x t‖ ^ 2 ≤
            ε t * g t := by
          calc (1 / 2 : ℝ) * (|derivWithin ε (Set.Ici t₀) t| ^ 2 / ε t) * ‖x t‖ ^ 2
              ≤ (1 / 2 : ℝ) * (|derivWithin ε (Set.Ici t₀) t| ^ 2 / ε t) *
                  (2 * initAnchorBound x₀ 0 ξ) ^ 2 :=
                mul_le_mul_of_nonneg_left hxt_sq hcoeff_nn
            _ = ε t * g t := by
                dsimp only [g]; field_simp [hεt_pos.ne']
        have hsplit : ε t * tikhonovPsi M ε x t = (1 / 2 : ℝ) * ε t * ‖deriv x t‖ ^ 2 := by
          calc ε t * tikhonovPsi M ε x t
              = (1 / 2 : ℝ) * ε t * (2 * tikhonovPsi M ε x t) := by ring
            _ = (1 / 2 : ℝ) * ε t * ‖deriv x t‖ ^ 2 := by rw [hpsi_val]
        linarith [hpsi.1, hpsi.2, hcs, hsq_comp, hbd_g, hsplit]
      have hpsi_below : BddBelow (tikhonovPsi M ε x '' Set.Ici t₀) :=
        ⟨0, by rintro _ ⟨t, _, rfl⟩; exact tikhonovPsi_nonneg M ε x t⟩
      have hlimsup_le : Filter.limsup (tikhonovPsi M ε x) atTop ≤ Filter.limsup g atTop :=
        MonotoneEquation.limsup_le_of_deriv_add_mul_le_of_isBounded
          (fun _ hT ↦ tikhonov_ac_psi hε_cd hx hT) hε_nn hε_int hineq hε_div hg_bdd hpsi_below
      have hlimsup_g : Filter.limsup g atTop = 0 := hg_zero.limsup_eq
      have hpsi_above : BddAbove (tikhonovPsi M ε x '' Set.Ici t₀) :=
        MonotoneEquation.bddAbove_image_Ici_of_deriv_add_mul_le
          (fun _ hT ↦ tikhonov_ac_psi hε_cd hx hT) hε_nn hε_int hineq hg_bdd.bddAbove
      have hpsi_bdd : IsBoundedUnder (· ≤ ·) atTop (tikhonovPsi M ε x) := by
        obtain ⟨B, hB⟩ := hpsi_above
        exact isBoundedUnder_of_eventually_le (a := B)
          (by filter_upwards [eventually_ge_atTop t₀] with t ht using hB ⟨t, ht, rfl⟩)
      have hpsi_zero : Tendsto (tikhonovPsi M ε x) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        have hlt : Filter.limsup (tikhonovPsi M ε x) atTop < η :=
          hlimsup_le.trans_lt (hlimsup_g ▸ hη)
        filter_upwards [eventually_lt_of_limsup_lt hlt hpsi_bdd] with t ht
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tikhonovPsi_nonneg M ε x t)]
        exact ht
      have hres_zero : Tendsto (fun t ↦ ‖M (x t) + ε t • x t‖) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 * tikhonovPsi M ε x t)) atTop (𝓝 0) := by
          have hs : Tendsto (fun t ↦ Real.sqrt (2 * tikhonovPsi M ε x t)) atTop
              (𝓝 (Real.sqrt 0)) :=
            (Real.continuous_sqrt.continuousAt.tendsto).comp
              (by simpa only [mul_zero] using hpsi_zero.const_mul 2)
          simpa only [Real.sqrt_zero] using hs
        refine hsqrt.congr fun t ↦ ?_
        rw [tikhonovPsi_apply, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (norm_nonneg _)]
      have hεx_zero : Tendsto (fun t ↦ ε t * ‖x t‖) atTop (𝓝 0) := by
        have hbound : Tendsto (fun t ↦ ε t * (2 * initAnchorBound x₀ 0 ξ)) atTop (𝓝 0) := by
          simpa only [zero_mul] using hε_zero.mul_const (2 * initAnchorBound x₀ 0 ξ)
        refine squeeze_zero' ?_ ?_ hbound
        · filter_upwards [eventually_ge_atTop t₀] with t ht
          exact mul_nonneg (hε_nn t ht) (norm_nonneg _)
        · filter_upwards [eventually_ge_atTop t₀] with t ht
          exact mul_le_mul_of_nonneg_left
            (tikhonov_norm_le_two_mul_initAnchorBound hM hξ hε_cont hε_nn hx ht) (hε_nn t ht)
      have hM_le : ∀ t ≥ t₀, ‖M (x t)‖ ≤ ‖M (x t) + ε t • x t‖ + ε t * ‖x t‖ := fun t ht ↦ by
        calc ‖M (x t)‖ = ‖(M (x t) + ε t • x t) - ε t • x t‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖M (x t) + ε t • x t‖ + ‖ε t • x t‖ := norm_sub_le _ _
          _ = ‖M (x t) + ε t • x t‖ + ε t * ‖x t‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hε_nn t ht)]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [add_zero] using hres_zero.add hεx_zero)
      filter_upwards [eventually_ge_atTop t₀] with t ht using hM_le t ht
  exact ⟨hM_zero, tikhonov_tendsto_nearestPointProj_of_tendsto_norm_zero hM hcont hne hε hx hM_zero⟩

omit [CompleteSpace H] in
/-- Whenever $|\dot{\varepsilon}(t)| / \varepsilon(t)^2 \to 0$ as $t \to +\infty$ and
$\varepsilon(t) \to 0$, the weaker condition $|\dot{\varepsilon}(t)| / \varepsilon(t) \to 0$
automatically holds (`rem:strongconvergence`). -/
theorem tikhonov_tendsto_abs_derivWithin_div_of_sq {ε : ℝ → ℝ} {t₀ : ℝ}
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hsq : Tendsto (fun t ↦ |derivWithin ε (Set.Ici t₀) t| / ε t ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t ↦ |derivWithin ε (Set.Ici t₀) t| / ε t) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t ↦ (|derivWithin ε (Set.Ici t₀) t| / ε t ^ 2) * ε t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsq.mul hε_zero
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t _
  by_cases h0 : ε t = 0
  · simp [h0]
  · field_simp [h0]

omit [CompleteSpace H] in
/-- For $\varepsilon(t) = \alpha / t^q$ ($0 < q \le 1$, $\alpha > 0$, $t_0 > 0$),
$|\dot{\varepsilon}(t)| / \varepsilon(t) = q / t \to 0$ as $t \to +\infty$. -/
theorem tikhonov_abs_derivWithin_div_alpha_div_rpow
    {t₀ α q : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) :
    (∀ t ≥ t₀, |derivWithin (fun u ↦ α / u ^ q) (Set.Ici t₀) t| / (α / t ^ q) = |q| / t) ∧
      Tendsto (fun t ↦ |derivWithin (fun u ↦ α / u ^ q) (Set.Ici t₀) t| / (α / t ^ q))
        atTop (𝓝 0) := by
  have heq : ∀ t ≥ t₀,
      |derivWithin (fun u ↦ α / u ^ q) (Set.Ici t₀) t| / (α / t ^ q) = |q| / t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hpow_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
    have hd_rpow : HasDerivAt (fun u ↦ u ^ q) (q * t ^ (q - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hd_div : HasDerivWithinAt (fun u ↦ α / u ^ q)
        (-(α * (q * t ^ (q - 1))) / (t ^ q) ^ 2) (Set.Ici t₀) t :=
      (((hasDerivAt_const t α).div hd_rpow hpow_pos.ne').congr_deriv (by ring)).hasDerivWithinAt
    rw [hd_div.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    have hsub : t ^ (q - 1) = t ^ q / t := by
      rw [Real.rpow_sub ht_pos, Real.rpow_one]
    have hval : -(α * (q * t ^ (q - 1))) / (t ^ q) ^ 2 = -(α / t ^ q) * (q / t) := by
      rw [hsub]; field_simp [hpow_pos.ne', ht_pos.ne']
    rw [hval, abs_mul, abs_neg, abs_of_pos (div_pos hα hpow_pos), abs_div, abs_of_pos ht_pos]
    field_simp [hα.ne', hpow_pos.ne']
  have htend : Tendsto (fun t ↦ |q| / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul |q|
  exact ⟨heq, htend.congr'
    (by filter_upwards [eventually_ge_atTop t₀] with t ht using (heq t ht).symm)⟩

omit [CompleteSpace H] in
/-- For the critical inverse-time schedule $\varepsilon(t) = \alpha / t$ ($\alpha > 0$, $t_0 > 0$),
$|\dot{\varepsilon}(t)| / \varepsilon(t)^2 = 1 / \alpha$ does not tend to $0$, witnessing the strict
separation between `eps:lim` and `eps:lim-2` (`rem:strongconvergence`). -/
theorem not_tendsto_abs_deriv_div_sq_alpha_div_t {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) :
    (∀ t ≥ t₀, |derivWithin (fun u ↦ α / u) (Set.Ici t₀) t| / (α / t) ^ 2 = 1 / α) ∧
      ¬ Tendsto (fun t ↦ |derivWithin (fun u ↦ α / u) (Set.Ici t₀) t| / (α / t) ^ 2)
        atTop (𝓝 0) := by
  have heq : ∀ t ≥ t₀, |derivWithin (fun u ↦ α / u) (Set.Ici t₀) t| / (α / t) ^ 2 = 1 / α := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hd : HasDerivWithinAt (fun u ↦ α / u) (-α / t ^ 2) (Set.Ici t₀) t :=
      (((hasDerivAt_const t α).div (hasDerivAt_id t) ht_pos.ne').congr_deriv
        (by simp)).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici t₀ t ht), abs_div, abs_neg, abs_of_pos hα,
      abs_of_nonneg (sq_nonneg t)]
    field_simp [hα.ne', ht_pos.ne']
  refine ⟨heq, fun htend ↦ ?_⟩
  have hconst : Tendsto (fun _ : ℝ ↦ 1 / α) atTop (𝓝 0) :=
    htend.congr' (by filter_upwards [eventually_ge_atTop t₀] with t ht using heq t ht)
  have hconst' : Tendsto (fun _ : ℝ ↦ 1 / α) atTop (𝓝 (1 / α)) := tendsto_const_nhds
  have h0 : (1 / α : ℝ) = 0 := tendsto_nhds_unique hconst' hconst
  exact (one_div_pos.mpr hα).ne' h0

/-- For constant positive regularization $\varepsilon(t) \equiv \varepsilon_0 > 0$ on a real
Hilbert space with $M$ monotone and continuous, $M + \varepsilon_0 \mathrm{Id}$ admits a unique
zero $\xi_0$, and every solution of $\dot{x}(t) + M(x(t)) + \varepsilon_0 x(t) = 0$ satisfies
$\|x(t) - \xi_0\| \le e^{-\varepsilon_0 (t - t_0)} \|x_0 - \xi_0\|$ for all $t \ge t_0$ and
converges strongly to $\xi_0$ as $t \to +\infty$ (`remark21`, part 1). -/
theorem tikhonov_const_reg_tendsto_unique_zero
    {M : H → H} {ε₀ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hε₀ : 0 < ε₀) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hx : IsTikhonovFlowSol M (fun _ ↦ ε₀) t₀ x₀ x) :
    (∃! ξ₀ : H, ξ₀ ∈ MonotoneEquation.zeroSet (fun z ↦ M z + ε₀ • z)) ∧
      ∀ ξ₀ ∈ MonotoneEquation.zeroSet (fun z ↦ M z + ε₀ • z),
        (∀ t ≥ t₀, ‖x t - ξ₀‖ ≤ Real.exp (-ε₀ * (t - t₀)) * ‖x₀ - ξ₀‖) ∧
        Tendsto x atTop (𝓝 ξ₀) := by
  have hA := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hM hcont
  obtain ⟨ξs, hξs_mem, hξs_uniq⟩ := hA.existsUnique_resolvent_eq (inv_pos.mpr hε₀) (0 : H)
  have heqv : ∀ ξ : H,
      (∃ u ∈ MonotoneOperator.ofFun M ξ, ξ + ε₀⁻¹ • u = 0) ↔
        ξ ∈ MonotoneEquation.zeroSet (fun z ↦ M z + ε₀ • z) := fun ξ ↦ by
    rw [MonotoneEquation.mem_zeroSet_iff]
    constructor
    · rintro ⟨u, hu, heq⟩
      rw [MonotoneOperator.mem_ofFun_iff] at hu
      subst hu
      have hs := congrArg (ε₀ • ·) heq
      rw [smul_add, smul_smul, mul_inv_cancel₀ hε₀.ne', one_smul, smul_zero, add_comm] at hs
      exact hs
    · intro hzero
      refine ⟨M ξ, MonotoneOperator.mem_ofFun_iff.mpr rfl, ?_⟩
      have hs := congrArg (ε₀⁻¹ • ·) hzero
      rw [smul_add, smul_smul, inv_mul_cancel₀ hε₀.ne', one_smul, smul_zero, add_comm] at hs
      exact hs
  refine ⟨⟨ξs, (heqv ξs).mp hξs_mem, fun ξ hξ ↦ hξs_uniq ξ ((heqv ξ).mpr hξ)⟩, fun ξ₀ hξ₀ ↦ ?_⟩
  have hMξ₀ : M ξ₀ = -(ε₀ • ξ₀) :=
    eq_neg_of_add_eq_zero_left (MonotoneEquation.mem_zeroSet_iff.mp hξ₀)
  obtain ⟨hx0, hx_ac, _, _⟩ := isTikhonovFlowSol_iff.mp hx
  have hdec : ∀ t ≥ t₀, ‖x t - ξ₀‖ ≤ Real.exp (-ε₀ * (t - t₀)) * ‖x₀ - ξ₀‖ := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_lt
    · simp [hx0]
    let E : ℝ → ℝ := fun u ↦ Real.exp (2 * ε₀ * u)
    have hE_cd : ContDiff ℝ 1 E := (contDiff_const.mul contDiff_id).exp
    have hE_ac : AbsolutelyContinuousOnInterval E t₀ t :=
      hE_cd.contDiffOn.absolutelyContinuousOnInterval
    have hφ_ac := tikhonov_ac_phi hx ξ₀ ht
    have hprod_ac : AbsolutelyContinuousOnInterval (fun u ↦ E u * tikhonovPhi x ξ₀ u) t₀ t :=
      hE_ac.mul hφ_ac
    have hsub_ac : AbsolutelyContinuousOnInterval (fun u ↦ x u - ξ₀) t₀ t :=
      (hx_ac t ht).sub
        ((LipschitzWith.const ξ₀).lipschitzOnWith (s := uIcc t₀ t)).absolutelyContinuousOnInterval
    have hd_nonpos : (deriv fun u ↦ E u * tikhonovPhi x ξ₀ u) ≤ᵐ[volume.restrict (Set.Icc t₀ t)]
        fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
      have hnsq := (restrict_Ioo_eq_restrict_Icc (μ := volume) (a := t₀) (b := t)).symm ▸
        AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two hsub_ac
      have hφ_d_ioo := AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hφ_ac
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_d_ioo, hnsq] with u hu hφ_d hnsq_u
      have hE_d : HasDerivAt E (2 * ε₀ * E u) u := by
        simpa [E, mul_comm] using ((hasDerivAt_id u).const_mul (2 * ε₀)).exp
      have hprod_d : HasDerivAt (fun r ↦ E r * tikhonovPhi x ξ₀ r)
          ((2 * ε₀ * E u) * tikhonovPhi x ξ₀ u + E u * deriv (tikhonovPhi x ξ₀) u) u :=
        hE_d.mul hφ_d.hasDerivAt
      have hfun : (fun s ↦ ‖x s - ξ₀‖ ^ 2 / 2) = tikhonovPhi x ξ₀ :=
        funext fun s ↦ (tikhonovPhi_apply x ξ₀ s).symm
      rw [hfun] at hnsq_u
      have hdx : deriv x u = -(M (x u) + ε₀ • x u) := (hx.hasDerivAt continuousOn_const hu.1).deriv
      have hmono : 0 ≤ ⟪x u - ξ₀, M (x u) - M ξ₀⟫_ℝ := by
        rw [real_inner_comm]; exact isMonotoneOperator_iff.mp hM (x u) ξ₀
      have hsplit : M (x u) + ε₀ • x u = (M (x u) - M ξ₀) + ε₀ • (x u - ξ₀) := by
        rw [hMξ₀, smul_sub]; abel
      have hd_phi_eq : deriv (tikhonovPhi x ξ₀) u = ⟪x u - ξ₀, deriv x u⟫_ℝ := by
        simpa only [deriv_sub_const] using hnsq_u
      have hd_phi_le : deriv (tikhonovPhi x ξ₀) u ≤ -(2 * ε₀) * tikhonovPhi x ξ₀ u := by
        rw [hd_phi_eq, hdx, hsplit, inner_neg_right, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, tikhonovPhi_apply]
        linarith
      rw [hprod_d.deriv]
      have hE_nn : 0 ≤ E u := (Real.exp_pos _).le
      nlinarith
    have hint := intervalIntegral.integral_mono_ae_restrict ht hprod_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
    rw [hprod_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
    have hE_t_pos : 0 < E t := Real.exp_pos _
    have hEt_le : E t * (‖x t - ξ₀‖ ^ 2 / 2) ≤ E t₀ * (‖x₀ - ξ₀‖ ^ 2 / 2) := by
      simpa only [tikhonovPhi_apply, hx0, sub_nonpos] using hint
    have hdiv := mul_le_mul_of_nonneg_left hEt_le (by positivity : 0 ≤ 2 * (E t)⁻¹)
    have hE_ratio : (E t)⁻¹ * E t₀ = Real.exp (-ε₀ * (t - t₀)) ^ 2 := by
      dsimp only [E]
      rw [← Real.exp_neg, ← Real.exp_add, sq, ← Real.exp_add]
      congr 1; ring
    have hsq_le : ‖x t - ξ₀‖ ^ 2 ≤ (Real.exp (-ε₀ * (t - t₀)) * ‖x₀ - ξ₀‖) ^ 2 := by
      calc ‖x t - ξ₀‖ ^ 2 = (2 * (E t)⁻¹) * (E t * (‖x t - ξ₀‖ ^ 2 / 2)) := by
            field_simp [hE_t_pos.ne']
        _ ≤ (2 * (E t)⁻¹) * (E t₀ * (‖x₀ - ξ₀‖ ^ 2 / 2)) := hdiv
        _ = ((E t)⁻¹ * E t₀) * ‖x₀ - ξ₀‖ ^ 2 := by ring
        _ = (Real.exp (-ε₀ * (t - t₀)) * ‖x₀ - ξ₀‖) ^ 2 := by rw [hE_ratio]; ring
    nlinarith [norm_nonneg (x t - ξ₀), mul_nonneg (Real.exp_pos (-ε₀ * (t - t₀))).le
      (norm_nonneg (x₀ - ξ₀))]
  refine ⟨hdec, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop t₀] with t ht using hdec t ht) ?_)⟩
  have harg : Tendsto (fun t ↦ -ε₀ * (t - t₀)) atTop atBot := by
    have hsub : Tendsto (fun t ↦ t - t₀) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀))).congr fun t ↦
        (sub_eq_add_neg t t₀).symm
    exact hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr hε₀)
  simpa only [Function.comp_def, zero_mul] using
    (Real.tendsto_exp_atBot.comp harg).mul_const ‖x₀ - ξ₀‖

end PreRatesAndStrongConvergence

end Papers.arxiv_2406_00852
