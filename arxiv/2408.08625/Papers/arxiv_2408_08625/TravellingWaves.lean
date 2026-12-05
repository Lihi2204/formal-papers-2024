module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v1), https://arxiv.org/abs/2408.08625v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Travelling Waves: Solitary Waves and Composite Periodic–Shock Waves

Formalizes Section 3.4 (travelling-wave reduction, solitary-wave potential, first-integral
conservation, supercritical Froude condition, peak amplitude–celerity relation, and reduced
first-order ODE) and Section 3.5 (periodic waves, second-order integration equivalence, trough
curvature, generalized Rankine–Hugoniot cubic, root localization, and composite-wave benchmark)
of `arXiv:2408.08625v1` (*A geometrical Green-Naghdi type system for dispersive-like waves in
prismatic channels*, Sergey Gavrilyuk and Mario Ricchiuto) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.travellingWave_mass_eq`,
  `Papers.arxiv_2408_08625.travellingWave_vel_of_flux`,
  `Papers.arxiv_2408_08625.materialDeriv1D_invDepth_travellingWave`,
  `Papers.arxiv_2408_08625.materialDeriv1D_sq_invDepth_travellingWave`,
  `Papers.arxiv_2408_08625.travellingWave_momentum_eq`,
  `Papers.arxiv_2408_08625.isSimplifiedGGNSolution_travellingWave_iff`,
  `Papers.arxiv_2408_08625.solitary_ode2_of_asymptotic_flat`
* `Papers.arxiv_2408_08625.solitaryPotentialF`,
  `Papers.arxiv_2408_08625.deriv_solitary_first_integral_eq_zero`,
  `Papers.arxiv_2408_08625.solitary_first_integral_of_tendsto`,
  `Papers.arxiv_2408_08625.solitaryPotentialF_unique_root`,
  `Papers.arxiv_2408_08625.solitary_celerity_iff`,
  `Papers.arxiv_2408_08625.solitary_first_order_ode_iff`
* `Papers.arxiv_2408_08625.periodicSecondOrderRHS`,
  `Papers.arxiv_2408_08625.periodic_ode_first_integral_and_momentum`,
  `Papers.arxiv_2408_08625.periodic_trough_second_deriv`
* `Papers.arxiv_2408_08625.IsGenRankineHugoniot`, `Papers.arxiv_2408_08625.rhCubic`,
  `Papers.arxiv_2408_08625.isGenRankineHugoniot_iff_rhCubic`,
  `Papers.arxiv_2408_08625.rhCubic_root_localization`,
  `Papers.arxiv_2408_08625.genRankineHugoniot_pos_gt_tau1`,
  `Papers.arxiv_2408_08625.composite_wave_tau_star_counterexample`

## Source correspondence

* Section 3.4, lines 687–744 (`\eqref{eq:u_sol_h}`, `\eqref{generic_equation0}`–
  `\eqref{eq:ODE}`): `travellingWave_mass_eq` through `solitary_first_order_ode_iff`.
* Section 3.5, lines 772–827 (`\eqref{eq:ODE_periodic}`, `\eqref{eq:ODE_periodic1}`, eqs. (799),
  (806), `\eqref{eq:ODE2_periodic}`): `periodic_ode_solitary_specialization` through
  `composite_wave_tau_star_counterexample`.

## Formalization Notes

* Line 826 of `JFM_GavrilyukRicchiuto.tex` prints $\tau_\star = 1.30050031985595\,\mathrm{m}^{-1}
  < \tau_1$ for $(\tau_1, \tau_2, \tau_3) = (1, 1.3, 1.301)\,\mathrm{m}^{-1}$ and
  $\chi = 0.4\,\mathrm{m}^4$. In fact $1 = \tau_1 < \tau_\star \in (\tau_2, \tau_3)$, as proved
  in `genRankineHugoniot_pos_gt_tau1` and `composite_wave_tau_star_counterexample`.
-/

public section

namespace Papers.arxiv_2408_08625

open Filter Set

/-! ### 1. Travelling-Wave Reduction and Solitary Waves -/

private lemma hasDerivAt_travellingWave_t {F : ℝ → ℝ} {C t x : ℝ}
    (hF : DifferentiableAt ℝ F (x - C * t)) :
    HasDerivAt (fun s ↦ F (x - C * s)) (-C * deriv F (x - C * t)) t := by
  have harg : HasDerivAt (fun s ↦ x - C * s) (-C) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul C)
  have hcomp :=
    (hF.hasDerivAt.comp t harg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rwa [mul_comm] at hcomp

private lemma hasDerivAt_travellingWave_x {F : ℝ → ℝ} {C t x : ℝ}
    (hF : DifferentiableAt ℝ F (x - C * t)) :
    HasDerivAt (fun y ↦ F (y - C * t)) (deriv F (x - C * t)) x := by
  have harg : HasDerivAt (fun y ↦ y - C * t) 1 x := by
    simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_const x (C * t))
  have hcomp :=
    (hF.hasDerivAt.comp x harg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rwa [mul_one] at hcomp

/-- Time derivative of a travelling wave $f(t, x) = F(x - C t)$:
$\partial_t f(t, x) = -C F'(x - C t)$. -/
theorem partialT_travellingWave {F : ℝ → ℝ} {C t x : ℝ}
    (hF : DifferentiableAt ℝ F (x - C * t)) :
    partialT (fun s y ↦ F (y - C * s)) t x = -C * deriv F (x - C * t) := by
  rw [partialT_apply]; exact (hasDerivAt_travellingWave_t hF).deriv

/-- Spatial derivative of a travelling wave $f(t, x) = F(x - C t)$:
$\partial_x f(t, x) = F'(x - C t)$. -/
theorem partialX_travellingWave {F : ℝ → ℝ} {C t x : ℝ}
    (hF : DifferentiableAt ℝ F (x - C * t)) :
    partialX (fun s y ↦ F (y - C * s)) t x = deriv F (x - C * t) := by
  rw [partialX_apply]; exact (hasDerivAt_travellingWave_x hF).deriv

/-- Material derivative of a travelling-wave scalar field $f(t, x) = F(x - C t)$ along
$u(t, x) = U(x - C t)$: $\dot{f}(t, x) = (U(x - C t) - C) F'(x - C t)$. -/
theorem materialDeriv1D_travellingWave {F U : ℝ → ℝ} {C t x : ℝ}
    (hF : DifferentiableAt ℝ F (x - C * t)) :
    materialDeriv1D (fun s y ↦ U (y - C * s)) (fun s y ↦ F (y - C * s)) t x =
      (U (x - C * t) - C) * deriv F (x - C * t) := by
  rw [materialDeriv1D_apply, partialT_travellingWave hF, partialX_travellingWave hF]; ring

/-- Travelling-wave reduction of the 1D mass conservation law:
$\partial_t h + \partial_x(h u) = \frac{d}{d\xi}(H(\xi)(U(\xi) - C))$ at $\xi = x - C t$. -/
theorem travellingWave_mass_eq (H U : ℝ → ℝ) (C t x : ℝ)
    (hH : DifferentiableAt ℝ H (x - C * t)) (hU : DifferentiableAt ℝ U (x - C * t)) :
    partialT (fun s y ↦ H (y - C * s)) t x +
      partialX (fun s y ↦ H (y - C * s) * U (y - C * s)) t x =
        deriv (fun ξ ↦ H ξ * (U ξ - C)) (x - C * t) := by
  have hHU := hH.mul hU
  have hflux : HasDerivAt (fun ξ ↦ H ξ * (U ξ - C))
      (deriv (fun ξ ↦ H ξ * U ξ) (x - C * t) - C * deriv H (x - C * t)) (x - C * t) := by
    rw [show (fun ξ ↦ H ξ * (U ξ - C)) = fun ξ ↦ H ξ * U ξ - C * H ξ from by ext ξ; ring]
    exact hHU.hasDerivAt.fun_sub (hH.hasDerivAt.const_mul C)
  rw [partialT_travellingWave hH, partialX_travellingWave (F := fun ξ ↦ H ξ * U ξ) hHU,
    hflux.deriv]; ring

/-- Velocity and mass-flux relations for a travelling wave approaching rest $(h_\infty, 0)$:
if $H(\xi)(U(\xi) - C) = m$ and $h_\infty (0 - C) = m$ with $H(\xi) \neq 0$, then
$m = -h_\infty C$ and $U(\xi) = (1 - h_\infty / H(\xi)) C$. -/
theorem travellingWave_vel_of_flux {H U : ℝ → ℝ} {C m h_inf ξ : ℝ}
    (hm_flux : H ξ * (U ξ - C) = m) (hm_inf : h_inf * (0 - C) = m) (hH : H ξ ≠ 0) :
    m = -h_inf * C ∧ U ξ = (1 - h_inf / H ξ) * C := by
  have hm : m = -h_inf * C := by linarith
  refine ⟨hm, mul_left_cancel₀ hH ?_⟩
  calc H ξ * U ξ = H ξ * (U ξ - C) + H ξ * C := by ring
    _ = -h_inf * C + H ξ * C := by rw [hm_flux, hm]
    _ = H ξ * ((1 - h_inf / H ξ) * C) := by field_simp; ring

private lemma contDiff_mul_deriv {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) :
    ContDiff ℝ 1 (fun s ↦ τ s * deriv τ s) :=
  (hτ.of_le (by norm_num)).mul ((contDiff_succ_iff_deriv (n := 1)).mp hτ).2.2

private lemma contDiff_mul_deriv_of_three {τ : ℝ → ℝ} (hτ : ContDiff ℝ 3 τ) :
    ContDiff ℝ 2 (fun s ↦ τ s * deriv τ s) :=
  (hτ.of_le (by norm_num)).mul ((contDiff_succ_iff_deriv (n := 2)).mp hτ).2.2

/-- First material derivative of $\tau = 1 / h$ along a travelling wave
$h(t, x) = (\tau(x - C t))^{-1}$ satisfying $\tau(\xi)^{-1}(U(\xi) - C) = m$:
$\dot{\tau} = m \tau \tau'$. -/
theorem materialDeriv1D_invDepth_travellingWave {C m : ℝ} {τ U : ℝ → ℝ} {t x : ℝ}
    (hτ : DifferentiableAt ℝ τ (x - C * t)) (hτ_pos : 0 < τ (x - C * t))
    (hm : (τ (x - C * t))⁻¹ * (U (x - C * t) - C) = m) :
    materialDeriv1D (fun s y ↦ U (y - C * s))
      (invDepth (fun s y ↦ (τ (y - C * s))⁻¹)) t x =
        m * τ (x - C * t) * deriv τ (x - C * t) := by
  have hinv : invDepth (fun s y ↦ (τ (y - C * s))⁻¹) = fun s y ↦ τ (y - C * s) := by
    ext s y; simp [invDepth_apply]
  have hUC : U (x - C * t) - C = m * τ (x - C * t) := by
    calc U (x - C * t) - C = τ (x - C * t) * ((τ (x - C * t))⁻¹ * (U (x - C * t) - C)) := by
          field_simp [hτ_pos.ne']
      _ = m * τ (x - C * t) := by rw [hm]; ring
  rw [hinv, materialDeriv1D_travellingWave hτ, hUC]

/-- Second material derivative of $\tau = 1 / h$ along a $C^2$ travelling wave
$h(t, x) = (\tau(x - C t))^{-1}$ satisfying $\tau(\xi)^{-1}(U(\xi) - C) = m$:
$\ddot{\tau} = m^2 \tau (\tau \tau')'$. -/
theorem materialDeriv1D_sq_invDepth_travellingWave {C m : ℝ} {τ U : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ_pos : ∀ ξ, 0 < τ ξ)
    (hm : ∀ ξ, (τ ξ)⁻¹ * (U ξ - C) = m) (t x : ℝ) :
    materialDeriv1D (fun s y ↦ U (y - C * s))
      (materialDeriv1D (fun s y ↦ U (y - C * s))
        (invDepth (fun s y ↦ (τ (y - C * s))⁻¹))) t x =
        m ^ 2 * τ (x - C * t) * deriv (fun s ↦ τ s * deriv τ s) (x - C * t) := by
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hfirst : materialDeriv1D (fun s y ↦ U (y - C * s))
      (invDepth (fun s y ↦ (τ (y - C * s))⁻¹)) =
      fun s y ↦ m * (τ (y - C * s) * deriv τ (y - C * s)) := by
    ext s y
    rw [materialDeriv1D_invDepth_travellingWave (hτ_diff (y - C * s)) (hτ_pos _) (hm _),
      mul_assoc]
  have hg_diff : Differentiable ℝ (fun s ↦ τ s * deriv τ s) :=
    (contDiff_mul_deriv hτ).differentiable (by norm_num)
  have hUC : U (x - C * t) - C = m * τ (x - C * t) := by
    calc U (x - C * t) - C = τ (x - C * t) * ((τ (x - C * t))⁻¹ * (U (x - C * t) - C)) := by
          field_simp [(hτ_pos _).ne']
      _ = m * τ (x - C * t) := by rw [hm]; ring
  rw [hfirst, materialDeriv1D_travellingWave ((hg_diff (x - C * t)).const_mul m), hUC,
    deriv_const_mul m (hg_diff (x - C * t))]; ring

/-- Travelling-wave reduction of the simplified geometrical Green-Naghdi momentum equation
along $h = \tau^{-1} > 0$ with $\tau^{-1}(U - C) = m$: the PDE residual equals the
$\xi$-derivative of $m^2 \tau + \frac{g}{2\tau^2} - \chi m^2 \tau (\tau \tau')'$. -/
theorem travellingWave_momentum_eq {g χ C m : ℝ} {τ U : ℝ → ℝ}
    (hτ : ContDiff ℝ 3 τ) (hτ_pos : ∀ ξ, 0 < τ ξ)
    (hm : ∀ ξ, (τ ξ)⁻¹ * (U ξ - C) = m) (t x : ℝ) :
    partialT (fun s y ↦ (τ (y - C * s))⁻¹ * U (y - C * s)) t x +
      partialX (fun s y ↦
        (τ (y - C * s))⁻¹ * (U (y - C * s)) ^ 2 +
          g * ((τ (y - C * s))⁻¹) ^ 2 / 2 -
          χ * materialDeriv1D (fun s' y' ↦ U (y' - C * s'))
            (materialDeriv1D (fun s' y' ↦ U (y' - C * s'))
              (invDepth (fun s' y' ↦ (τ (y' - C * s'))⁻¹))) s y) t x =
      deriv (fun ξ ↦ m ^ 2 * τ ξ + g / (2 * (τ ξ) ^ 2) -
        χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ) (x - C * t) := by
  have hτ2 : ContDiff ℝ 2 τ := hτ.of_le (by norm_num)
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hU_eq : ∀ ξ, U ξ = C + m * τ ξ := fun ξ ↦ by
    calc U ξ = C + τ ξ * ((τ ξ)⁻¹ * (U ξ - C)) := by field_simp [(hτ_pos ξ).ne']; ring
      _ = C + m * τ ξ := by rw [hm ξ]; ring
  have hU_diff : Differentiable ℝ U := by
    rw [show U = fun ξ ↦ C + m * τ ξ from funext hU_eq]
    exact (differentiable_const C).add (hτ_diff.const_mul m)
  have hH_diff : Differentiable ℝ (fun ξ ↦ (τ ξ)⁻¹) := fun ξ ↦ (hτ_diff ξ).inv (hτ_pos ξ).ne'
  have hHU_diff : DifferentiableAt ℝ (fun ξ ↦ (τ ξ)⁻¹ * U ξ) (x - C * t) :=
    (hH_diff _).mul (hU_diff _)
  have hd_tau_dτ : ContDiff ℝ 1 (deriv (fun s ↦ τ s * deriv τ s)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_mul_deriv_of_three hτ)).2.2
  have hdisp_diff : Differentiable ℝ
      (fun ξ ↦ m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ) :=
    (hτ_diff.const_mul (m ^ 2)).mul (hd_tau_dτ.differentiable (by norm_num))
  have hP_diff : DifferentiableAt ℝ
      (fun ξ ↦ (τ ξ)⁻¹ * (U ξ) ^ 2 + g * ((τ ξ)⁻¹) ^ 2 / 2 -
        χ * (m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ)) (x - C * t) :=
    (((hH_diff _).mul ((hU_diff _).pow 2)).add
      ((((hH_diff _).pow 2).const_mul g).div_const 2)).sub ((hdisp_diff _).const_mul χ)
  have hpx : (fun s y ↦ (τ (y - C * s))⁻¹ * (U (y - C * s)) ^ 2 +
      g * ((τ (y - C * s))⁻¹) ^ 2 / 2 -
      χ * materialDeriv1D (fun s' y' ↦ U (y' - C * s'))
        (materialDeriv1D (fun s' y' ↦ U (y' - C * s'))
          (invDepth (fun s' y' ↦ (τ (y' - C * s'))⁻¹))) s y) =
      fun s y ↦ (τ (y - C * s))⁻¹ * (U (y - C * s)) ^ 2 +
        g * ((τ (y - C * s))⁻¹) ^ 2 / 2 -
        χ * (m ^ 2 * τ (y - C * s) * deriv (fun r ↦ τ r * deriv τ r) (y - C * s)) := by
    ext s y; rw [materialDeriv1D_sq_invDepth_travellingWave hτ2 hτ_pos hm s y]
  have hcombine : (fun ξ ↦ ((τ ξ)⁻¹ * (U ξ) ^ 2 + g * ((τ ξ)⁻¹) ^ 2 / 2 -
      χ * (m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ)) - C * ((τ ξ)⁻¹ * U ξ)) =
      fun ξ ↦ (m ^ 2 * τ ξ + g / (2 * (τ ξ) ^ 2) -
        χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ) + m * C := by
    ext ξ; rw [hU_eq ξ]; field_simp [(hτ_pos ξ).ne']; ring
  have hR_diff : DifferentiableAt ℝ
      (fun ξ ↦ m ^ 2 * τ ξ + g / (2 * (τ ξ) ^ 2) -
        χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ) (x - C * t) :=
    (((hτ_diff _).const_mul (m ^ 2)).add ((differentiableAt_const g).div
      (((hτ_diff _).pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hτ_pos _).ne')))).sub
      (by simpa [mul_assoc] using (hdisp_diff _).const_mul χ)
  have hder : HasDerivAt
      (fun ξ ↦ (m ^ 2 * τ ξ + g / (2 * (τ ξ) ^ 2) -
        χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ) + m * C)
      (deriv (fun ξ ↦ m ^ 2 * τ ξ + g / (2 * (τ ξ) ^ 2) -
        χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ) (x - C * t)) (x - C * t) := by
    simpa only [add_zero] using hR_diff.hasDerivAt.fun_add (hasDerivAt_const (x - C * t) (m * C))
  rw [hpx, partialT_travellingWave hHU_diff, partialX_travellingWave hP_diff]
  have hsub := hP_diff.hasDerivAt.fun_sub (hHU_diff.hasDerivAt.const_mul C)
  rw [hcombine] at hsub; linarith [hsub.unique hder]

/-- Equivalence between the simplified geometrical Green-Naghdi PDE system and the reduced
travelling-wave momentum ODE along $h(t, x) = (\tau(x - C t))^{-1}$ with
$\tau(\xi)^{-1}(U(\xi) - C) = m$. -/
theorem isSimplifiedGGNSolution_travellingWave_iff {g χ C m : ℝ} {τ U : ℝ → ℝ}
    (hτ : ContDiff ℝ 3 τ) (hτ_pos : ∀ ξ, 0 < τ ξ)
    (hm : ∀ ξ, (τ ξ)⁻¹ * (U ξ - C) = m) :
    IsSimplifiedGGNSolution g χ (fun s y ↦ (τ (y - C * s))⁻¹) (fun s y ↦ U (y - C * s)) ↔
      ∀ ξ, deriv (fun s ↦ m ^ 2 * τ s + g / (2 * (τ s) ^ 2) -
        χ * m ^ 2 * τ s * deriv (fun r ↦ τ r * deriv τ r) s) ξ = 0 := by
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hH_diff : Differentiable ℝ (fun ξ ↦ (τ ξ)⁻¹) := fun ξ ↦ (hτ_diff ξ).inv (hτ_pos ξ).ne'
  have hU_diff : Differentiable ℝ U := by
    rw [show U = fun ξ ↦ C + m * τ ξ from funext fun ξ ↦ by
      calc U ξ = C + τ ξ * ((τ ξ)⁻¹ * (U ξ - C)) := by field_simp [(hτ_pos ξ).ne']; ring
        _ = C + m * τ ξ := by rw [hm ξ]; ring]
    exact (differentiable_const C).add (hτ_diff.const_mul m)
  rw [isSimplifiedGGNSolution_iff]
  refine ⟨fun ⟨_, _, hmom⟩ ξ ↦ ?_, fun hode ↦ ⟨fun t x ↦ inv_pos.mpr (hτ_pos _), ?_, ?_⟩⟩
  · have h0 := hmom 0 ξ; rw [travellingWave_momentum_eq hτ hτ_pos hm 0 ξ] at h0; simpa using h0
  · intro t x
    rw [travellingWave_mass_eq (fun ξ ↦ (τ ξ)⁻¹) U C t x (hH_diff _) (hU_diff _),
      show (fun ξ ↦ (τ ξ)⁻¹ * (U ξ - C)) = fun _ ↦ m from funext hm, deriv_const]
  · intro t x; rw [travellingWave_momentum_eq hτ hτ_pos hm t x]; exact hode (x - C * t)

/-- Evaluation of the momentum integration constant $q$ at asymptotic flat water
$\tau_\infty > 0$ ($\tau(\xi) \to \tau_\infty$, $\tau'(\xi) \to 0$, $\tau''(\xi) \to 0$ as
$\xi \to +\infty$) yields the second-order solitary-wave ODE. -/
theorem solitary_ode2_of_asymptotic_flat {g χ m τ_inf : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 3 τ) (hτ_pos : ∀ ξ, 0 < τ ξ) (hτ_inf : τ_inf ≠ 0)
    (hderiv : ∀ ξ, deriv (fun s ↦ m ^ 2 * τ s + g / (2 * (τ s) ^ 2) -
      χ * m ^ 2 * τ s * deriv (fun r ↦ τ r * deriv τ r) s) ξ = 0)
    (htend : Tendsto τ atTop (nhds τ_inf))
    (htend1 : Tendsto (deriv τ) atTop (nhds 0))
    (htend2 : Tendsto (deriv (deriv τ)) atTop (nhds 0)) (ξ : ℝ) :
    m ^ 2 * (τ ξ - τ_inf) + (g / 2) * (1 / (τ ξ) ^ 2 - 1 / τ_inf ^ 2) -
      χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ = 0 := by
  let q : ℝ → ℝ := fun s ↦ m ^ 2 * τ s + g / (2 * (τ s) ^ 2) -
    χ * m ^ 2 * τ s * deriv (fun r ↦ τ r * deriv τ r) s
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hdτ_diff : Differentiable ℝ (deriv τ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hτ.of_le (by norm_num))).2.2.differentiable
      (by norm_num)
  have hd_tau_dτ : ContDiff ℝ 1 (deriv (fun s ↦ τ s * deriv τ s)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_mul_deriv_of_three hτ)).2.2
  have hq_diff : Differentiable ℝ q := fun s ↦
    (((hτ_diff s).const_mul (m ^ 2)).add ((differentiableAt_const g).div
      (((hτ_diff s).pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hτ_pos s).ne')))).sub
      (((hτ_diff s).const_mul (χ * m ^ 2)).mul ((hd_tau_dτ.differentiable (by norm_num)) s))
  have htend_prod : Tendsto (fun s ↦ deriv (fun r ↦ τ r * deriv τ r) s) atTop (nhds 0) := by
    rw [show (fun s ↦ deriv (fun r ↦ τ r * deriv τ r) s) =
      fun s ↦ (deriv τ s) ^ 2 + τ s * deriv (deriv τ) s from funext fun s ↦ by
      simpa [sq] using ((hτ_diff s).hasDerivAt.fun_mul (hdτ_diff s).hasDerivAt).deriv]
    simpa using ((htend1.pow 2).add (htend.mul htend2))
  have htend_q : Tendsto q atTop (nhds (m ^ 2 * τ_inf + g / (2 * τ_inf ^ 2))) := by
    have h1 := htend.const_mul (m ^ 2)
    have h2 : Tendsto (fun s ↦ g / (2 * (τ s) ^ 2)) atTop (nhds (g / (2 * τ_inf ^ 2))) :=
      tendsto_const_nhds.div ((htend.pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ_inf))
    have h3 : Tendsto (fun s ↦ χ * m ^ 2 * τ s * deriv (fun r ↦ τ r * deriv τ r) s)
        atTop (nhds 0) := by simpa using ((htend.const_mul (χ * m ^ 2)).mul htend_prod)
    simpa [q] using (h1.add h2).sub h3
  have hq_val : q ξ = m ^ 2 * τ_inf + g / (2 * τ_inf ^ 2) :=
    tendsto_const_nhds_iff.mp (htend_q.congr fun s ↦ is_const_of_deriv_eq_zero hq_diff hderiv s ξ)
  dsimp [q] at hq_val; linear_combination hq_val

/-- Solitary-wave potential
$F(\tau) = m^2(\tau - \tau_\infty)^2 - \frac{g}{\tau \tau_\infty^2}(\tau - \tau_\infty)^2$. -/
noncomputable def solitaryPotentialF (g m τ_inf τ : ℝ) : ℝ :=
  m ^ 2 * (τ - τ_inf) ^ 2 - g / (τ * τ_inf ^ 2) * (τ - τ_inf) ^ 2

theorem solitaryPotentialF_def (g m τ_inf : ℝ) :
    solitaryPotentialF g m τ_inf =
      fun τ ↦ m ^ 2 * (τ - τ_inf) ^ 2 - g / (τ * τ_inf ^ 2) * (τ - τ_inf) ^ 2 := by rfl

@[simp]
theorem solitaryPotentialF_apply (g m τ_inf τ : ℝ) :
    solitaryPotentialF g m τ_inf τ =
      m ^ 2 * (τ - τ_inf) ^ 2 - g / (τ * τ_inf ^ 2) * (τ - τ_inf) ^ 2 := by rfl

private lemma hasDerivAt_solitaryPotentialF {g m τ_inf τ : ℝ}
    (hτ : τ ≠ 0) (hτ_inf : τ_inf ≠ 0) :
    HasDerivAt (solitaryPotentialF g m τ_inf)
      (2 * m ^ 2 * (τ - τ_inf) + g * (1 / τ ^ 2 - 1 / τ_inf ^ 2)) τ := by
  have heq : ∀ᶠ r in nhds τ, solitaryPotentialF g m τ_inf r =
      m ^ 2 * (r - τ_inf) ^ 2 + g * (-r⁻¹ - r / τ_inf ^ 2 + 2 / τ_inf) := by
    filter_upwards [isOpen_ne.mem_nhds hτ] with r hr
    rw [solitaryPotentialF_apply]; field_simp [hr, hτ_inf]; ring
  have hd1 : HasDerivAt (fun r ↦ m ^ 2 * (r - τ_inf) ^ 2) (2 * m ^ 2 * (τ - τ_inf)) τ := by
    have hlin : HasDerivAt (fun r ↦ r - τ_inf) 1 τ := by
      simpa using (hasDerivAt_id' τ).fun_sub (hasDerivAt_const τ τ_inf)
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.fun_pow 2).const_mul (m ^ 2)
  have hd2 : HasDerivAt (fun r ↦ g * (-r⁻¹ - r / τ_inf ^ 2 + 2 / τ_inf))
      (g * (1 / τ ^ 2 - 1 / τ_inf ^ 2)) τ := by
    have hinv : HasDerivAt (fun r : ℝ ↦ -r⁻¹) (1 / τ ^ 2) τ := by
      convert (hasDerivAt_inv hτ).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        using 1
      simp [one_div]
    have hlin : HasDerivAt (fun r ↦ r / τ_inf ^ 2) (1 / τ_inf ^ 2) τ := by
      simpa using (hasDerivAt_id' τ).div_const (τ_inf ^ 2)
    simpa using (((hinv.fun_sub hlin).fun_add (hasDerivAt_const τ (2 / τ_inf))).const_mul g)
  exact (hd1.fun_add hd2).congr_of_eventuallyEq heq

private lemma solitaryEnergy_differentiable {g χ m τ_inf : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ_pos : ∀ ξ, 0 < τ ξ) (hτ_inf : τ_inf ≠ 0) :
    Differentiable ℝ (fun s ↦ χ * m ^ 2 * (τ s) ^ 2 * (deriv τ s) ^ 2 -
      solitaryPotentialF g m τ_inf (τ s)) := fun s ↦ by
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hmul_diff : Differentiable ℝ (fun s ↦ τ s * deriv τ s) :=
    (contDiff_mul_deriv hτ).differentiable (by norm_num)
  have hkin : DifferentiableAt ℝ (fun r ↦ χ * m ^ 2 * (τ r * deriv τ r) ^ 2) s :=
    ((hmul_diff s).pow 2).const_mul (χ * m ^ 2)
  have hpot : DifferentiableAt ℝ (fun r ↦ solitaryPotentialF g m τ_inf (τ r)) s :=
    ((hasDerivAt_solitaryPotentialF (g := g) (m := m) (hτ_pos s).ne' hτ_inf).comp s
      (hτ_diff s).hasDerivAt).differentiableAt
  rw [show (fun r ↦ χ * m ^ 2 * (τ r) ^ 2 * (deriv τ r) ^ 2 -
      solitaryPotentialF g m τ_inf (τ r)) =
    fun r ↦ χ * m ^ 2 * (τ r * deriv τ r) ^ 2 -
      solitaryPotentialF g m τ_inf (τ r) from by ext r; ring]
  exact hkin.fun_sub hpot

/-- Derivative of the solitary-wave first-integral energy
$\chi m^2 \tau^2 (\tau')^2 - F(\tau)$ along a $C^2$ profile $\tau$. -/
theorem deriv_solitary_first_integral_eq_zero {g χ m τ_inf : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ_pos : ∀ ξ, 0 < τ ξ) (hτ_inf : τ_inf ≠ 0)
    (hode : ∀ ξ, m ^ 2 * (τ ξ - τ_inf) + (g / 2) * (1 / (τ ξ) ^ 2 - 1 / τ_inf ^ 2) -
      χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ = 0) (ξ : ℝ) :
    deriv (fun s ↦ χ * m ^ 2 * (τ s) ^ 2 * (deriv τ s) ^ 2 -
      solitaryPotentialF g m τ_inf (τ s)) ξ = 0 := by
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hmul_diff : Differentiable ℝ (fun s ↦ τ s * deriv τ s) :=
    (contDiff_mul_deriv hτ).differentiable (by norm_num)
  have hkin : HasDerivAt (fun s ↦ χ * m ^ 2 * (τ s) ^ 2 * (deriv τ s) ^ 2)
      (2 * deriv τ ξ * (χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ)) ξ := by
    rw [show (fun s ↦ χ * m ^ 2 * (τ s) ^ 2 * (deriv τ s) ^ 2) =
      fun s ↦ χ * m ^ 2 * (τ s * deriv τ s) ^ 2 from by ext s; ring]
    convert (((hmul_diff ξ).hasDerivAt.fun_pow 2).const_mul (χ * m ^ 2)) using 1; ring
  have hpot : HasDerivAt (fun s ↦ solitaryPotentialF g m τ_inf (τ s))
      ((2 * m ^ 2 * (τ ξ - τ_inf) + g * (1 / (τ ξ) ^ 2 - 1 / τ_inf ^ 2)) * deriv τ ξ) ξ :=
    (hasDerivAt_solitaryPotentialF (hτ_pos ξ).ne' hτ_inf).comp ξ (hτ_diff ξ).hasDerivAt
  rw [(hkin.fun_sub hpot).deriv]; linear_combination (-2 * deriv τ ξ) * hode ξ

/-- If a $C^2$ profile $\tau > 0$ solves the second-order solitary-wave ODE and satisfies the
first-integral balance at one point $\xi_0$, it satisfies
$\chi m^2 \tau^2 (\tau')^2 = F(\tau)$ everywhere. -/
theorem solitary_first_integral_of_point {g χ m τ_inf : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ_pos : ∀ ξ, 0 < τ ξ) (hτ_inf : τ_inf ≠ 0)
    (hode : ∀ ξ, m ^ 2 * (τ ξ - τ_inf) + (g / 2) * (1 / (τ ξ) ^ 2 - 1 / τ_inf ^ 2) -
      χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ = 0)
    {ξ₀ : ℝ} (hzero : χ * m ^ 2 * (τ ξ₀) ^ 2 * (deriv τ ξ₀) ^ 2 -
      solitaryPotentialF g m τ_inf (τ ξ₀) = 0) (ξ : ℝ) :
    χ * m ^ 2 * (τ ξ) ^ 2 * (deriv τ ξ) ^ 2 = solitaryPotentialF g m τ_inf (τ ξ) := by
  have hE := is_const_of_deriv_eq_zero (solitaryEnergy_differentiable hτ hτ_pos hτ_inf)
    (deriv_solitary_first_integral_eq_zero hτ hτ_pos hτ_inf hode) ξ ξ₀
  linarith

/-- If a $C^2$ profile $\tau > 0$ solves the second-order solitary-wave ODE and satisfies
$(\tau(\xi), \tau'(\xi)) \to (\tau_\infty, 0)$ as $\xi \to +\infty$, then
$\chi m^2 \tau(\xi)^2 \tau'(\xi)^2 = F(\tau(\xi))$ for all $\xi$. -/
theorem solitary_first_integral_of_tendsto {g χ m τ_inf : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ_pos : ∀ ξ, 0 < τ ξ) (hτ_inf : τ_inf ≠ 0)
    (hode : ∀ ξ, m ^ 2 * (τ ξ - τ_inf) + (g / 2) * (1 / (τ ξ) ^ 2 - 1 / τ_inf ^ 2) -
      χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ = 0)
    (htend : Tendsto τ atTop (nhds τ_inf)) (htend1 : Tendsto (deriv τ) atTop (nhds 0)) (ξ : ℝ) :
    χ * m ^ 2 * (τ ξ) ^ 2 * (deriv τ ξ) ^ 2 = solitaryPotentialF g m τ_inf (τ ξ) := by
  let E : ℝ → ℝ := fun s ↦ χ * m ^ 2 * (τ s) ^ 2 * (deriv τ s) ^ 2 -
    solitaryPotentialF g m τ_inf (τ s)
  have hE_tend : Tendsto E atTop (nhds 0) := by
    have hkin : Tendsto (fun s ↦ χ * m ^ 2 * (τ s) ^ 2 * (deriv τ s) ^ 2) atTop (nhds 0) := by
      simpa using (((htend.pow 2).const_mul (χ * m ^ 2)).mul (htend1.pow 2))
    have hsub : Tendsto (fun s ↦ τ s - τ_inf) atTop (nhds 0) := by
      simpa using htend.sub (tendsto_const_nhds (x := τ_inf))
    have hcoef : Tendsto (fun s ↦ m ^ 2 - g / (τ s * τ_inf ^ 2)) atTop
        (nhds (m ^ 2 - g / (τ_inf * τ_inf ^ 2))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div (htend.mul tendsto_const_nhds)
        (mul_ne_zero hτ_inf (pow_ne_zero 2 hτ_inf)))
    have hpot : Tendsto (fun s ↦ solitaryPotentialF g m τ_inf (τ s)) atTop (nhds 0) := by
      rw [show (fun s ↦ solitaryPotentialF g m τ_inf (τ s)) =
        fun s ↦ (m ^ 2 - g / (τ s * τ_inf ^ 2)) * (τ s - τ_inf) ^ 2 from by
        ext s; rw [solitaryPotentialF_apply]; ring]
      simpa using hcoef.mul (hsub.pow 2)
    simpa [E] using hkin.sub hpot
  have hE_val : E ξ = 0 := tendsto_const_nhds_iff.mp (hE_tend.congr fun s ↦
    is_const_of_deriv_eq_zero (solitaryEnergy_differentiable hτ hτ_pos hτ_inf)
      (deriv_solitary_first_integral_eq_zero hτ hτ_pos hτ_inf hode) s ξ)
  dsimp [E] at hE_val; linarith

/-- Vanishing of the solitary-wave potential at $\tau = \tau_\infty$: $F(\tau_\infty) = 0$. -/
theorem solitaryPotentialF_self (g m τ_inf : ℝ) :
    solitaryPotentialF g m τ_inf τ_inf = 0 := by simp [solitaryPotentialF_apply]

/-- Vanishing first derivative of the solitary-wave potential at $\tau = \tau_\infty$:
$F'(\tau_\infty) = 0$. -/
theorem deriv_solitaryPotentialF_self {g m τ_inf : ℝ} (hτ_inf : τ_inf ≠ 0) :
    deriv (solitaryPotentialF g m τ_inf) τ_inf = 0 := by
  simpa using (hasDerivAt_solitaryPotentialF (g := g) (m := m) hτ_inf hτ_inf).deriv

/-- Second derivative of the solitary-wave potential at $\tau = \tau_\infty$:
$F''(\tau_\infty) = 2(m^2 - g / \tau_\infty^3)$. -/
theorem deriv_deriv_solitaryPotentialF_self {g m τ_inf : ℝ} (hτ_inf : τ_inf ≠ 0) :
    deriv (deriv (solitaryPotentialF g m τ_inf)) τ_inf = 2 * (m ^ 2 - g / τ_inf ^ 3) := by
  have heq : ∀ᶠ τ in nhds τ_inf, deriv (solitaryPotentialF g m τ_inf) τ =
      2 * m ^ 2 * (τ - τ_inf) + g * ((τ ^ 2)⁻¹ - (τ_inf ^ 2)⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hτ_inf] with τ hτ
    simpa [one_div] using (hasDerivAt_solitaryPotentialF (g := g) (m := m) hτ hτ_inf).deriv
  have hd1 : HasDerivAt (fun τ ↦ 2 * m ^ 2 * (τ - τ_inf)) (2 * m ^ 2) τ_inf := by
    have hlin : HasDerivAt (fun τ ↦ τ - τ_inf) 1 τ_inf := by
      simpa using (hasDerivAt_id' τ_inf).fun_sub (hasDerivAt_const τ_inf τ_inf)
    simpa using hlin.const_mul (2 * m ^ 2)
  have hd2 : HasDerivAt (fun τ ↦ g * ((τ ^ 2)⁻¹ - (τ_inf ^ 2)⁻¹))
      (g * (-(2 * τ_inf) / (τ_inf ^ 2) ^ 2)) τ_inf := by
    have hpow : HasDerivAt (fun τ ↦ τ ^ 2) (2 * τ_inf) τ_inf := by
      simpa using hasDerivAt_pow 2 τ_inf
    simpa using ((hpow.fun_inv (pow_ne_zero 2 hτ_inf)).fun_sub
      (hasDerivAt_const τ_inf (τ_inf ^ 2)⁻¹)).const_mul g
  rw [((hd1.fun_add hd2).congr_of_eventuallyEq heq).deriv]; field_simp [hτ_inf]; ring

/-- Positivity of $F''(\tau_\infty)$ is equivalent to $g / \tau_\infty^3 < m^2$. -/
theorem deriv_deriv_solitaryPotentialF_pos_iff {g m τ_inf : ℝ} (hτ_inf : τ_inf ≠ 0) :
    0 < deriv (deriv (solitaryPotentialF g m τ_inf)) τ_inf ↔ g / τ_inf ^ 3 < m ^ 2 := by
  rw [deriv_deriv_solitaryPotentialF_self hτ_inf]; constructor <;> intro h <;> linarith

/-- Supercritical Froude condition for solitary wave existence around rest state
$(h_\infty, 0)$: $g / \tau_\infty^3 < m^2 \iff 1 < C^2 / (g h_\infty)$. -/
theorem solitary_supercritical_froude_iff {g h_inf C τ_inf m : ℝ}
    (hg : 0 < g) (hh : 0 < h_inf) (hτ : τ_inf = h_inf⁻¹) (hm : m = -h_inf * C) :
    g / τ_inf ^ 3 < m ^ 2 ↔ 1 < C ^ 2 / (g * h_inf) := by
  subst hτ hm
  rw [one_lt_div (mul_pos hg hh),
    show g / (h_inf⁻¹) ^ 3 = (g * h_inf) * h_inf ^ 2 by field_simp [hh.ne'],
    show (-h_inf * C) ^ 2 = C ^ 2 * h_inf ^ 2 by ring]
  exact mul_lt_mul_iff_left₀ (sq_pos_of_pos hh)

/-- Singular limit $F(\tau) \to -\infty$ as $\tau \to 0^+$. -/
theorem tendsto_solitaryPotentialF_nhdsGT_zero {g m τ_inf : ℝ}
    (hg : 0 < g) (hτ_inf : 0 < τ_inf) :
    Tendsto (solitaryPotentialF g m τ_inf) (nhdsWithin 0 (Ioi 0)) atBot := by
  have htend_inv : Tendsto (fun τ : ℝ ↦ (g / τ_inf ^ 2) * τ⁻¹)
      (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hg (sq_pos_of_pos hτ_inf))
  have htend_sub : Tendsto (fun τ : ℝ ↦ m ^ 2 - (g / τ_inf ^ 2) * τ⁻¹)
      (nhdsWithin 0 (Ioi 0)) atBot := by
    rw [show (fun τ : ℝ ↦ m ^ 2 - (g / τ_inf ^ 2) * τ⁻¹) =
      fun τ ↦ -(g / τ_inf ^ 2 * τ⁻¹ + -m ^ 2) from by ext τ; ring, tendsto_neg_atBot_iff]
    exact htend_inv.atTop_add tendsto_const_nhds
  have htend_sq : Tendsto (fun τ : ℝ ↦ (τ - τ_inf) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (τ_inf ^ 2)) := by
    have hcont : Continuous (fun τ : ℝ ↦ (τ - τ_inf) ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := htend_sub.atBot_mul_pos (sq_pos_of_pos hτ_inf) htend_sq
  rwa [show (fun τ ↦ (m ^ 2 - g / τ_inf ^ 2 * τ⁻¹) * (τ - τ_inf) ^ 2) =
    solitaryPotentialF g m τ_inf from by ext τ; rw [solitaryPotentialF_apply]; ring] at hprod

/-- Explicit peak inverse depth $\tau_0 = g / (m^2 \tau_\infty^2) \in (0, \tau_\infty)$ and
positivity of the solitary-wave amplitude $a = \tau_0^{-1} - \tau_\infty^{-1} > 0$. -/
theorem solitaryPotentialF_peak_root {g m τ_inf : ℝ}
    (hg : 0 < g) (hτ_inf : 0 < τ_inf) (hsuper : g / τ_inf ^ 3 < m ^ 2) :
    let τ₀ := g / (m ^ 2 * τ_inf ^ 2)
    τ₀ ∈ Ioo 0 τ_inf ∧ solitaryPotentialF g m τ_inf τ₀ = 0 ∧ 0 < τ₀⁻¹ - τ_inf⁻¹ := by
  have hm2 : 0 < m ^ 2 := lt_trans (div_pos hg (pow_pos hτ_inf 3)) hsuper
  have hτ₀_pos : 0 < g / (m ^ 2 * τ_inf ^ 2) := div_pos hg (mul_pos hm2 (sq_pos_of_pos hτ_inf))
  have hτ₀_lt : g / (m ^ 2 * τ_inf ^ 2) < τ_inf := by
    rw [div_lt_iff₀ (mul_pos hm2 (sq_pos_of_pos hτ_inf))]
    have h : g < m ^ 2 * τ_inf ^ 3 := by simpa [div_lt_iff₀ (pow_pos hτ_inf 3)] using hsuper
    linarith [show τ_inf * (m ^ 2 * τ_inf ^ 2) = m ^ 2 * τ_inf ^ 3 by ring]
  have hF0 : solitaryPotentialF g m τ_inf (g / (m ^ 2 * τ_inf ^ 2)) = 0 := by
    rw [solitaryPotentialF_apply]
    have h : m ^ 2 - g / (g / (m ^ 2 * τ_inf ^ 2) * τ_inf ^ 2) = 0 := by
      field_simp [hm2.ne', hτ_inf.ne', hg.ne']; ring
    linear_combination (g / (m ^ 2 * τ_inf ^ 2) - τ_inf) ^ 2 * h
  exact ⟨⟨hτ₀_pos, hτ₀_lt⟩, hF0, sub_pos.mpr ((inv_lt_inv₀ hτ_inf hτ₀_pos).mpr hτ₀_lt)⟩

/-- Unique supercritical peak root $\tau_0 \in (0, \tau_\infty)$ of $F(\tau) = 0$. -/
theorem solitaryPotentialF_unique_root {g m τ_inf : ℝ}
    (hg : 0 < g) (hτ_inf : 0 < τ_inf) (hsuper : g / τ_inf ^ 3 < m ^ 2) :
    ∃! τ₀, τ₀ ∈ Ioo 0 τ_inf ∧ solitaryPotentialF g m τ_inf τ₀ = 0 := by
  obtain ⟨hmem, hF0, _⟩ := solitaryPotentialF_peak_root hg hτ_inf hsuper
  have hm2 : 0 < m ^ 2 := lt_trans (div_pos hg (pow_pos hτ_inf 3)) hsuper
  refine ⟨g / (m ^ 2 * τ_inf ^ 2), ⟨hmem, hF0⟩, fun τ ⟨⟨hτ_pos, hτ_lt⟩, hF⟩ ↦ ?_⟩
  rw [solitaryPotentialF_apply] at hF
  have hzero : m ^ 2 - g / (τ * τ_inf ^ 2) = 0 :=
    (mul_eq_zero.mp (by linarith :
      (m ^ 2 - g / (τ * τ_inf ^ 2)) * (τ - τ_inf) ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 (sub_ne_zero.mpr hτ_lt.ne))
  have hmul : τ * (m ^ 2 * τ_inf ^ 2) = g := by
    field_simp [hτ_pos.ne', hτ_inf.ne'] at hzero; linarith
  exact eq_div_of_mul_eq (mul_ne_zero hm2.ne' (pow_ne_zero 2 hτ_inf.ne')) hmul

/-- Amplitude–celerity relation for solitary waves: for $a > 0$, $h_\infty > 0$,
$\tau_0 = (h_\infty + a)^{-1}$, and $m = -h_\infty C$, $F(\tau_0) = 0$ holds if and only if
$C^2 = g (h_\infty + a)$. -/
theorem solitary_celerity_iff {g h_inf a C τ_inf τ₀ m : ℝ}
    (hh : 0 < h_inf) (ha : 0 < a) (hτ_inf : τ_inf = h_inf⁻¹) (hτ₀ : τ₀ = (h_inf + a)⁻¹)
    (hm : m = -h_inf * C) :
    solitaryPotentialF g m τ_inf τ₀ = 0 ↔ C ^ 2 = g * (h_inf + a) := by
  subst hτ_inf hτ₀ hm
  have hha : 0 < h_inf + a := add_pos hh ha
  have hne : (h_inf + a)⁻¹ - h_inf⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (inv_strictAnti₀ hh (by linarith)).ne
  rw [solitaryPotentialF_apply,
    show (-h_inf * C) ^ 2 * ((h_inf + a)⁻¹ - h_inf⁻¹) ^ 2 -
      g / ((h_inf + a)⁻¹ * (h_inf⁻¹) ^ 2) * ((h_inf + a)⁻¹ - h_inf⁻¹) ^ 2 =
      ((h_inf + a)⁻¹ - h_inf⁻¹) ^ 2 * h_inf ^ 2 * (C ^ 2 - g * (h_inf + a))
      from by field_simp [hh.ne', hha.ne']]
  refine ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (pow_ne_zero 2 hne) (pow_ne_zero 2 hh.ne'))),
    fun h ↦ by rw [h, sub_self, mul_zero]⟩

/-- Mass-flux square identities under the solitary-wave celerity relation $C^2 = g(h_\infty + a)$:
$m^2 = g(h_\infty + a) h_\infty^2 = g / (\tau_0 \tau_\infty^2)$. -/
theorem solitary_massFluxSq_of_celerity {g h_inf a C τ_inf τ₀ m : ℝ}
    (hh : 0 < h_inf) (ha : 0 < a) (hτ_inf : τ_inf = h_inf⁻¹) (hτ₀ : τ₀ = (h_inf + a)⁻¹)
    (hm : m = -h_inf * C) (hC : C ^ 2 = g * (h_inf + a)) :
    m ^ 2 = g * (h_inf + a) * h_inf ^ 2 ∧ m ^ 2 = g / (τ₀ * τ_inf ^ 2) := by
  subst hτ_inf hτ₀ hm
  have hha : 0 < h_inf + a := add_pos hh ha
  refine ⟨by rw [← hC]; ring, ?_⟩
  calc (-h_inf * C) ^ 2 = g * (h_inf + a) * h_inf ^ 2 := by rw [← hC]; ring
    _ = g / ((h_inf + a)⁻¹ * (h_inf⁻¹) ^ 2) := by field_simp [hh.ne', hha.ne']

/-- Reduction of the first-integral equation $\chi m^2 \tau^2 (\tau')^2 = F(\tau)$ to the
solitary-wave ODE $(\tau')^2 = \frac{(\tau - \tau_\infty)^2(\tau - \tau_0)}{\chi \tau^3}$
under $m^2 = g / (\tau_0 \tau_\infty^2)$. -/
theorem solitary_first_order_ode_iff {g χ m τ_inf τ₀ τ dτ : ℝ}
    (hm2 : m ^ 2 = g / (τ₀ * τ_inf ^ 2)) (hm : m ≠ 0) (hχ : χ ≠ 0) (hτ : τ ≠ 0) :
    χ * m ^ 2 * τ ^ 2 * dτ ^ 2 = solitaryPotentialF g m τ_inf τ ↔
      dτ ^ 2 = (τ - τ_inf) ^ 2 * (τ - τ₀) / (χ * τ ^ 3) := by
  have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hden_ne : τ₀ * τ_inf ^ 2 ≠ 0 := fun h ↦ (hm2 ▸ hm2_ne) (by simp [h])
  have hτ₀ : τ₀ ≠ 0 := left_ne_zero_of_mul hden_ne
  have hτ_inf : τ_inf ≠ 0 := (pow_ne_zero_iff (by norm_num)).mp (right_ne_zero_of_mul hden_ne)
  have hg : g = m ^ 2 * τ₀ * τ_inf ^ 2 := by rw [hm2]; field_simp [hτ₀, hτ_inf]
  rw [solitaryPotentialF_apply, hg,
    show m ^ 2 * (τ - τ_inf) ^ 2 -
      m ^ 2 * τ₀ * τ_inf ^ 2 / (τ * τ_inf ^ 2) * (τ - τ_inf) ^ 2 =
      m ^ 2 * ((τ - τ_inf) ^ 2 * (τ - τ₀) / τ) from by field_simp [hτ, hτ_inf],
    eq_div_iff (mul_ne_zero hχ (pow_ne_zero 3 hτ))]
  constructor <;> intro h
  · apply mul_left_cancel₀ hm2_ne
    calc m ^ 2 * (dτ ^ 2 * (χ * τ ^ 3)) = τ * (χ * m ^ 2 * τ ^ 2 * dτ ^ 2) := by ring
      _ = τ * (m ^ 2 * ((τ - τ_inf) ^ 2 * (τ - τ₀) / τ)) := by rw [h]
      _ = m ^ 2 * ((τ - τ_inf) ^ 2 * (τ - τ₀)) := by field_simp [hτ]
  · calc χ * m ^ 2 * τ ^ 2 * dτ ^ 2 = m ^ 2 * (dτ ^ 2 * (χ * τ ^ 3)) / τ := by field_simp [hτ]
      _ = m ^ 2 * ((τ - τ_inf) ^ 2 * (τ - τ₀) / τ) := by rw [h]; ring

/-! ### 2. Periodic Waves, Generalized Rankine–Hugoniot Cubic, and Composite Waves -/

/-- Recovering the solitary-wave first-order ODE from the periodic cubic ODE by setting
$\tau_2 = \tau_3 = \tau_\infty$ and $\tau_1 = \tau_0$. -/
theorem periodic_ode_solitary_specialization (χ τ₀ τ_inf τ dτ : ℝ) (hχ : χ ≠ 0) (hτ : τ ≠ 0) :
    χ * τ ^ 3 * dτ ^ 2 = (τ - τ₀) * (τ - τ_inf) * (τ - τ_inf) ↔
      dτ ^ 2 = (τ - τ_inf) ^ 2 * (τ - τ₀) / (χ * τ ^ 3) := by
  rw [show (τ - τ₀) * (τ - τ_inf) * (τ - τ_inf) = (τ - τ_inf) ^ 2 * (τ - τ₀) by ring,
    eq_div_iff (mul_ne_zero hχ (pow_ne_zero 3 hτ))]
  constructor <;> intro h <;> linarith

/-- Right-hand side of the second-order periodic travelling-wave ODE. -/
noncomputable def periodicSecondOrderRHS (τ₁ τ₂ τ₃ τ : ℝ) : ℝ :=
  (1 - τ₂ / τ) * (1 - τ₃ / τ) + (1 - τ₁ / τ) * (1 - τ₃ / τ) +
    (1 - τ₁ / τ) * (1 - τ₂ / τ) - (1 - τ₁ / τ) * (1 - τ₂ / τ) * (1 - τ₃ / τ)

theorem periodicSecondOrderRHS_def (τ₁ τ₂ τ₃ : ℝ) :
    periodicSecondOrderRHS τ₁ τ₂ τ₃ = fun τ ↦
      (1 - τ₂ / τ) * (1 - τ₃ / τ) + (1 - τ₁ / τ) * (1 - τ₃ / τ) +
        (1 - τ₁ / τ) * (1 - τ₂ / τ) - (1 - τ₁ / τ) * (1 - τ₂ / τ) * (1 - τ₃ / τ) := by rfl

@[simp]
theorem periodicSecondOrderRHS_apply (τ₁ τ₂ τ₃ τ : ℝ) :
    periodicSecondOrderRHS τ₁ τ₂ τ₃ τ =
      (1 - τ₂ / τ) * (1 - τ₃ / τ) + (1 - τ₁ / τ) * (1 - τ₃ / τ) +
        (1 - τ₁ / τ) * (1 - τ₂ / τ) - (1 - τ₁ / τ) * (1 - τ₂ / τ) * (1 - τ₃ / τ) := by rfl

/-- Generalized Rankine–Hugoniot cubic polynomial
$2\tau^3 - (\tau_1 + \tau_2 + \tau_3)\tau^2 + \tau_1\tau_2\tau_3$. -/
noncomputable def rhCubic (τ₁ τ₂ τ₃ τ : ℝ) : ℝ :=
  2 * τ ^ 3 - (τ₁ + τ₂ + τ₃) * τ ^ 2 + τ₁ * τ₂ * τ₃

theorem rhCubic_def (τ₁ τ₂ τ₃ : ℝ) :
    rhCubic τ₁ τ₂ τ₃ = fun τ ↦ 2 * τ ^ 3 - (τ₁ + τ₂ + τ₃) * τ ^ 2 + τ₁ * τ₂ * τ₃ := by rfl

@[simp]
theorem rhCubic_apply (τ₁ τ₂ τ₃ τ : ℝ) :
    rhCubic τ₁ τ₂ τ₃ τ = 2 * τ ^ 3 - (τ₁ + τ₂ + τ₃) * τ ^ 2 + τ₁ * τ₂ * τ₃ := by rfl

/-- Exact algebraic reduction of the second-order periodic ODE right-hand side to
$\frac{2\tau^3 - (\tau_1 + \tau_2 + \tau_3)\tau^2 + \tau_1\tau_2\tau_3}{\tau^3}$. -/
theorem periodicSecondOrderRHS_eq_rhCubic_div (τ₁ τ₂ τ₃ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    periodicSecondOrderRHS τ₁ τ₂ τ₃ τ = rhCubic τ₁ τ₂ τ₃ τ / τ ^ 3 := by
  rw [periodicSecondOrderRHS_apply, rhCubic_apply]; field_simp [hτ]; ring

/-- Bridge from the second-order periodic ODE with initial condition
$(\tau(0), \tau'(0)) = (\tau_1, 0)$ and root constraint $m^2 \tau_1 \tau_2 \tau_3 = g$ to both the
first-order periodic cubic ODE and the momentum conservation constant
$q = m^2 (\tau_1 + \tau_2 + \tau_3) / 2$. -/
theorem periodic_ode_first_integral_and_momentum {g χ m τ₁ τ₂ τ₃ : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ_pos : ∀ ξ, 0 < τ ξ)
    (hinit0 : τ 0 = τ₁) (hinit1 : deriv τ 0 = 0)
    (hode : ∀ ξ, 2 * χ * deriv (fun s ↦ τ s * deriv τ s) ξ =
      periodicSecondOrderRHS τ₁ τ₂ τ₃ (τ ξ))
    (hm_root : m ^ 2 * τ₁ * τ₂ * τ₃ = g) (ξ : ℝ) :
    χ * (τ ξ) ^ 3 * (deriv τ ξ) ^ 2 = (τ ξ - τ₁) * (τ ξ - τ₂) * (τ ξ - τ₃) ∧
      m ^ 2 * τ ξ + g / (2 * (τ ξ) ^ 2) -
        χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ =
          m ^ 2 * (τ₁ + τ₂ + τ₃) / 2 := by
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hmul_diff : Differentiable ℝ (fun s ↦ τ s * deriv τ s) :=
    (contDiff_mul_deriv hτ).differentiable (by norm_num)
  let s₁ := τ₁ + τ₂ + τ₃
  let s₂ := τ₁ * τ₂ + τ₂ * τ₃ + τ₃ * τ₁
  let s₃ := τ₁ * τ₂ * τ₃
  let p : ℝ → ℝ := fun r ↦ (r - τ₁) * (r - τ₂) * (r - τ₃)
  let E : ℝ → ℝ := fun s ↦ χ * (τ s) ^ 2 * (deriv τ s) ^ 2 - p (τ s) / τ s
  have hp_div : ∀ {r : ℝ}, r ≠ 0 → p r / r = r ^ 2 - s₁ * r + s₂ - s₃ * r⁻¹ := by
    intro r hr; dsimp [p, s₁, s₂, s₃]; field_simp [hr]; ring
  have hE_diff : Differentiable ℝ E := fun s ↦ by
    have hkin : DifferentiableAt ℝ (fun u ↦ χ * (τ u * deriv τ u) ^ 2) s :=
      ((hmul_diff s).pow 2).const_mul χ
    have hrat : DifferentiableAt ℝ (fun u ↦ p (τ u) / τ u) s :=
      ((((hτ_diff s).sub_const τ₁).mul ((hτ_diff s).sub_const τ₂)).mul
        ((hτ_diff s).sub_const τ₃)).div (hτ_diff s) (hτ_pos s).ne'
    rw [show E = fun u ↦ χ * (τ u * deriv τ u) ^ 2 - p (τ u) / τ u from by ext u; dsimp [E]; ring]
    exact hkin.fun_sub hrat
  have hE_deriv : ∀ s, deriv E s = 0 := fun s ↦ by
    have hkin : HasDerivAt (fun u ↦ χ * (τ u) ^ 2 * (deriv τ u) ^ 2)
        (2 * χ * τ s * deriv τ s * deriv (fun u ↦ τ u * deriv τ u) s) s := by
      rw [show (fun u ↦ χ * (τ u) ^ 2 * (deriv τ u) ^ 2) =
        fun u ↦ χ * (τ u * deriv τ u) ^ 2 from by ext u; ring]
      convert (((hmul_diff s).hasDerivAt.fun_pow 2).const_mul χ) using 1; ring
    have hpot_r : HasDerivAt (fun r ↦ p r / r) (2 * τ s - s₁ + s₃ / (τ s) ^ 2) (τ s) := by
      have hd_poly : HasDerivAt (fun r ↦ r ^ 2 - s₁ * r + s₂ - s₃ * r⁻¹)
          (2 * τ s - s₁ + s₃ / (τ s) ^ 2) (τ s) := by
        have h1 : HasDerivAt (fun r ↦ r ^ 2) (2 * τ s) (τ s) := by
          simpa using hasDerivAt_pow 2 (τ s)
        have h2 : HasDerivAt (fun r ↦ s₁ * r) s₁ (τ s) := by
          simpa using (hasDerivAt_id' (τ s)).const_mul s₁
        have h3 : HasDerivAt (fun r ↦ s₃ * r⁻¹) (-(s₃ / (τ s) ^ 2)) (τ s) := by
          convert (hasDerivAt_inv (hτ_pos s).ne').const_mul s₃ using 1; ring
        convert ((h1.fun_sub h2).fun_add (hasDerivAt_const (τ s) s₂)).fun_sub h3 using 1; ring
      exact hd_poly.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds (hτ_pos s).ne'] with r hr; exact hp_div hr)
    have hpot : HasDerivAt (fun u ↦ p (τ u) / τ u)
        ((2 * τ s - s₁ + s₃ / (τ s) ^ 2) * deriv τ s) s :=
      (hpot_r.comp s (hτ_diff s).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [show deriv E s = deriv (fun u ↦ χ * (τ u) ^ 2 * (deriv τ u) ^ 2 - p (τ u) / τ u) s
        from rfl, (hkin.fun_sub hpot).deriv]
    have hode_s := hode s
    rw [periodicSecondOrderRHS_eq_rhCubic_div τ₁ τ₂ τ₃ (hτ_pos s).ne', rhCubic_apply] at hode_s
    have hquad : 2 * τ s - s₁ + s₃ / (τ s) ^ 2 =
        τ s * ((2 * (τ s) ^ 3 - (τ₁ + τ₂ + τ₃) * (τ s) ^ 2 + τ₁ * τ₂ * τ₃) / (τ s) ^ 3) := by
      dsimp [s₁, s₃]; field_simp [(hτ_pos s).ne']
    rw [hquad, ← hode_s]; ring
  have hE_const : E ξ = E 0 := is_const_of_deriv_eq_zero hE_diff hE_deriv ξ 0
  rw [show E 0 = 0 from by simp [E, p, hinit0, hinit1]] at hE_const
  refine ⟨?_, ?_⟩
  · have hE_eq : χ * (τ ξ) ^ 2 * (deriv τ ξ) ^ 2 =
        (τ ξ - τ₁) * (τ ξ - τ₂) * (τ ξ - τ₃) / τ ξ := by dsimp [E, p] at hE_const; linarith
    calc χ * (τ ξ) ^ 3 * (deriv τ ξ) ^ 2 = τ ξ * (χ * (τ ξ) ^ 2 * (deriv τ ξ) ^ 2) := by ring
      _ = τ ξ * ((τ ξ - τ₁) * (τ ξ - τ₂) * (τ ξ - τ₃) / τ ξ) := by rw [hE_eq]
      _ = (τ ξ - τ₁) * (τ ξ - τ₂) * (τ ξ - τ₃) := mul_div_cancel₀ _ (hτ_pos ξ).ne'
  · have hode_ξ := hode ξ
    rw [periodicSecondOrderRHS_eq_rhCubic_div τ₁ τ₂ τ₃ (hτ_pos ξ).ne', rhCubic_apply] at hode_ξ
    rw [show χ * m ^ 2 * τ ξ * deriv (fun s ↦ τ s * deriv τ s) ξ =
      (m ^ 2 * τ ξ / 2) * (2 * χ * deriv (fun s ↦ τ s * deriv τ s) ξ) by ring,
      hode_ξ, ← hm_root]; field_simp [(hτ_pos ξ).ne']; ring

/-- Trough curvature relation at $\tau(\xi_1) = \tau_1$, $\tau'(\xi_1) = 0$:
$2 \chi \tau_1^3 \tau''(\xi_1) = (\tau_1 - \tau_2)(\tau_1 - \tau_3) > 0$ for
$\tau_1 < \tau_2 < \tau_3$. -/
theorem periodic_trough_second_deriv {χ τ₁ τ₂ τ₃ ξ₁ : ℝ} {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ 2 τ) (hτ₁_pos : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃)
    (hval : τ ξ₁ = τ₁) (hderiv : deriv τ ξ₁ = 0)
    (hode : 2 * χ * deriv (fun s ↦ τ s * deriv τ s) ξ₁ =
      periodicSecondOrderRHS τ₁ τ₂ τ₃ (τ ξ₁)) :
    2 * χ * τ₁ ^ 3 * deriv (deriv τ) ξ₁ = (τ₁ - τ₂) * (τ₁ - τ₃) ∧
      0 < (τ₁ - τ₂) * (τ₁ - τ₃) := by
  have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hdτ_diff : Differentiable ℝ (deriv τ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hτ).2.2.differentiable (by norm_num)
  have hprod : deriv (fun s ↦ τ s * deriv τ s) ξ₁ =
      deriv τ ξ₁ * deriv τ ξ₁ + τ ξ₁ * deriv (deriv τ) ξ₁ :=
    ((hτ_diff ξ₁).hasDerivAt.fun_mul (hdτ_diff ξ₁).hasDerivAt).deriv
  rw [hval, hderiv, zero_mul, zero_add] at hprod
  rw [hval, periodicSecondOrderRHS_apply] at hode
  have hrhs : (1 - τ₂ / τ₁) * (1 - τ₃ / τ₁) + (1 - τ₁ / τ₁) * (1 - τ₃ / τ₁) +
      (1 - τ₁ / τ₁) * (1 - τ₂ / τ₁) - (1 - τ₁ / τ₁) * (1 - τ₂ / τ₁) * (1 - τ₃ / τ₁) =
      (τ₁ - τ₂) * (τ₁ - τ₃) / τ₁ ^ 2 := by field_simp [hτ₁_pos.ne']; ring
  rw [hrhs, hprod] at hode
  refine ⟨?_, mul_pos_of_neg_of_neg (sub_neg.mpr h12) (sub_neg.mpr (h12.trans h23))⟩
  calc 2 * χ * τ₁ ^ 3 * deriv (deriv τ) ξ₁
      = τ₁ ^ 2 * (2 * χ * (τ₁ * deriv (deriv τ) ξ₁)) := by ring
    _ = τ₁ ^ 2 * ((τ₁ - τ₂) * (τ₁ - τ₃) / τ₁ ^ 2) := by rw [hode]
    _ = (τ₁ - τ₂) * (τ₁ - τ₃) := mul_div_cancel₀ _ (pow_ne_zero 2 hτ₁_pos.ne')

/-- Generalized Rankine–Hugoniot momentum jump condition connecting the periodic trough state
$\tau_1$ (with curvature $\tau''(\xi_1) = d_2\tau_1$) to the conjugate state $\tau_\star$:
$m^2 \tau_1 + \frac{g}{2\tau_1^2} - \chi m^2 \tau_1^2 d_2\tau_1 =
m^2 \tau_\star + \frac{g}{2\tau_\star^2}$. -/
def IsGenRankineHugoniot (g χ m τ₁ d2τ₁ τ_star : ℝ) : Prop :=
  m ^ 2 * τ₁ + g / (2 * τ₁ ^ 2) - χ * m ^ 2 * τ₁ ^ 2 * d2τ₁ =
    m ^ 2 * τ_star + g / (2 * τ_star ^ 2)

@[simp]
theorem isGenRankineHugoniot_iff (g χ m τ₁ d2τ₁ τ_star : ℝ) :
    IsGenRankineHugoniot g χ m τ₁ d2τ₁ τ_star ↔
      m ^ 2 * τ₁ + g / (2 * τ₁ ^ 2) - χ * m ^ 2 * τ₁ ^ 2 * d2τ₁ =
        m ^ 2 * τ_star + g / (2 * τ_star ^ 2) := by rfl

/-- Equivalence between the generalized Rankine–Hugoniot momentum relation and the cubic
equation `rhCubic τ₁ τ₂ τ₃ τ_star = 0`. -/
theorem isGenRankineHugoniot_iff_rhCubic {g χ m τ₁ τ₂ τ₃ d2τ₁ τ_star : ℝ}
    (hg : 0 < g) (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃)
    (hm_root : m ^ 2 * τ₁ * τ₂ * τ₃ = g)
    (hd2 : 2 * χ * τ₁ ^ 3 * d2τ₁ = (τ₁ - τ₂) * (τ₁ - τ₃)) (hτ_star : τ_star ≠ 0) :
    IsGenRankineHugoniot g χ m τ₁ d2τ₁ τ_star ↔ rhCubic τ₁ τ₂ τ₃ τ_star = 0 := by
  have hprod : 0 < τ₁ * τ₂ * τ₃ :=
    mul_pos (mul_pos hτ₁ (hτ₁.trans h12)) (hτ₁.trans (h12.trans h23))
  have hm2_eq : m ^ 2 = g / (τ₁ * τ₂ * τ₃) :=
    eq_div_of_mul_eq hprod.ne' (by linear_combination hm_root)
  have hm2 : 0 < m ^ 2 := hm2_eq ▸ div_pos hg hprod
  have hlhs : m ^ 2 * τ₁ + g / (2 * τ₁ ^ 2) - χ * m ^ 2 * τ₁ ^ 2 * d2τ₁ =
      m ^ 2 * (τ₁ + τ₂ + τ₃) / 2 := by
    have hd2' : χ * τ₁ ^ 2 * d2τ₁ = (τ₁ - τ₂) * (τ₁ - τ₃) / (2 * τ₁) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hτ₁.ne')]; linear_combination hd2
    calc m ^ 2 * τ₁ + g / (2 * τ₁ ^ 2) - χ * m ^ 2 * τ₁ ^ 2 * d2τ₁
        = m ^ 2 * τ₁ + (m ^ 2 * τ₁ * τ₂ * τ₃) / (2 * τ₁ ^ 2) -
            m ^ 2 * (χ * τ₁ ^ 2 * d2τ₁) := by rw [hm_root]; ring
      _ = m ^ 2 * (τ₁ + τ₂ + τ₃) / 2 := by rw [hd2']; field_simp [hτ₁.ne']; ring
  rw [isGenRankineHugoniot_iff, hlhs, ← hm_root, rhCubic_apply]
  have hdiff : m ^ 2 * (τ₁ + τ₂ + τ₃) / 2 -
      (m ^ 2 * τ_star + m ^ 2 * τ₁ * τ₂ * τ₃ / (2 * τ_star ^ 2)) =
      -(m ^ 2 / (2 * τ_star ^ 2)) *
        (2 * τ_star ^ 3 - (τ₁ + τ₂ + τ₃) * τ_star ^ 2 + τ₁ * τ₂ * τ₃) := by
    field_simp [hτ_star]; ring
  have hcoef : -(m ^ 2 / (2 * τ_star ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hm2.ne' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ_star)))
  refine ⟨fun h ↦ (mul_eq_zero.mp (by linarith [h, hdiff])).resolve_left hcoef, fun h ↦ by
    have hzero : m ^ 2 * (τ₁ + τ₂ + τ₃) / 2 -
        (m ^ 2 * τ_star + m ^ 2 * τ₁ * τ₂ * τ₃ / (2 * τ_star ^ 2)) = 0 := by
      rw [hdiff, h, mul_zero]
    linarith⟩

/-- Sign evaluations of `rhCubic τ₁ τ₂ τ₃` at $\tau_1, \tau_2, \tau_3$ for
$0 < \tau_1 < \tau_2 < \tau_3$. -/
theorem rhCubic_signs {τ₁ τ₂ τ₃ : ℝ} (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    (rhCubic τ₁ τ₂ τ₃ τ₁ = τ₁ * (τ₁ - τ₂) * (τ₁ - τ₃) ∧ 0 < rhCubic τ₁ τ₂ τ₃ τ₁) ∧
      (rhCubic τ₁ τ₂ τ₃ τ₂ = τ₂ * (τ₂ - τ₁) * (τ₂ - τ₃) ∧ rhCubic τ₁ τ₂ τ₃ τ₂ < 0) ∧
      (rhCubic τ₁ τ₂ τ₃ τ₃ = τ₃ * (τ₃ - τ₁) * (τ₃ - τ₂) ∧ 0 < rhCubic τ₁ τ₂ τ₃ τ₃) := by
  have h1 : rhCubic τ₁ τ₂ τ₃ τ₁ = τ₁ * (τ₁ - τ₂) * (τ₁ - τ₃) := by rw [rhCubic_apply]; ring
  have h2 : rhCubic τ₁ τ₂ τ₃ τ₂ = τ₂ * (τ₂ - τ₁) * (τ₂ - τ₃) := by rw [rhCubic_apply]; ring
  have h3 : rhCubic τ₁ τ₂ τ₃ τ₃ = τ₃ * (τ₃ - τ₁) * (τ₃ - τ₂) := by rw [rhCubic_apply]; ring
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩⟩
  · rw [h1]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hτ₁ (sub_neg.mpr h12))
      (sub_neg.mpr (h12.trans h23))
  · rw [h2]; exact mul_neg_of_pos_of_neg
      (mul_pos (hτ₁.trans h12) (sub_pos.mpr h12)) (sub_neg.mpr h23)
  · rw [h3]; exact mul_pos
      (mul_pos (hτ₁.trans (h12.trans h23)) (sub_pos.mpr (h12.trans h23))) (sub_pos.mpr h23)

private lemma rhCubic_factor_of_three_roots {τ₁ τ₂ τ₃ r₁ r₂ r₃ : ℝ}
    (hr1 : rhCubic τ₁ τ₂ τ₃ r₁ = 0) (hr2 : rhCubic τ₁ τ₂ τ₃ r₂ = 0)
    (hr3 : rhCubic τ₁ τ₂ τ₃ r₃ = 0) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (τ : ℝ) :
    rhCubic τ₁ τ₂ τ₃ τ = 2 * (τ - r₁) * (τ - r₂) * (τ - r₃) := by
  let s₁ := τ₁ + τ₂ + τ₃
  have hdiff1 : ∀ x, rhCubic τ₁ τ₂ τ₃ x =
      (x - r₁) * (2 * (x ^ 2 + x * r₁ + r₁ ^ 2) - s₁ * (x + r₁)) := fun x ↦ by
    have hsub := congrArg (fun z ↦ rhCubic τ₁ τ₂ τ₃ x - z) hr1
    rw [sub_zero] at hsub; rw [← hsub, rhCubic_apply, rhCubic_apply]; dsimp [s₁]; ring
  have hq2 : 2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) - s₁ * (r₂ + r₁) = 0 :=
    (mul_eq_zero.mp (hr2 ▸ (hdiff1 r₂).symm)).resolve_left (sub_ne_zero.mpr h12.symm)
  have hdiff2 : ∀ x, 2 * (x ^ 2 + x * r₁ + r₁ ^ 2) - s₁ * (x + r₁) =
      (x - r₂) * (2 * (x + r₁ + r₂) - s₁) := fun x ↦ by
    calc 2 * (x ^ 2 + x * r₁ + r₁ ^ 2) - s₁ * (x + r₁)
        = (2 * (x ^ 2 + x * r₁ + r₁ ^ 2) - s₁ * (x + r₁)) -
            (2 * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) - s₁ * (r₂ + r₁)) := by rw [hq2, sub_zero]
      _ = (x - r₂) * (2 * (x + r₁ + r₂) - s₁) := by ring
  have hs1 : s₁ = 2 * (r₁ + r₂ + r₃) := by
    have h3 := hdiff1 r₃; rw [hr3, hdiff2 r₃] at h3
    have hne : (r₃ - r₁) * (r₃ - r₂) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
    linarith [(mul_eq_zero.mp (by linear_combination -h3 :
      (r₃ - r₁) * (r₃ - r₂) * (2 * (r₃ + r₁ + r₂) - s₁) = 0)).resolve_left hne]
  rw [hdiff1 τ, hdiff2 τ, hs1]; ring

/-- Universal root localization and exhaustion for `rhCubic τ₁ τ₂ τ₃`: for any
$0 < \tau_1 < \tau_2 < \tau_3$, there exist roots $r_{\mathrm{neg}} \in (-\infty, 0)$,
$r_{\mathrm{mid}} \in (\tau_1, \tau_2)$, and $r_{\mathrm{hi}} \in (\tau_2, \tau_3)$ factoring
`rhCubic τ₁ τ₂ τ₃` completely and exhausting all its real roots. -/
theorem rhCubic_root_localization {τ₁ τ₂ τ₃ : ℝ}
    (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    ∃ r_neg ∈ Iio 0, ∃ r_mid ∈ Ioo τ₁ τ₂, ∃ r_hi ∈ Ioo τ₂ τ₃,
      (∀ τ, rhCubic τ₁ τ₂ τ₃ τ = 2 * (τ - r_neg) * (τ - r_mid) * (τ - r_hi)) ∧
      (∀ τ, rhCubic τ₁ τ₂ τ₃ τ = 0 ↔ τ = r_neg ∨ τ = r_mid ∨ τ = r_hi) := by
  have hcont : Continuous (rhCubic τ₁ τ₂ τ₃) := by rw [rhCubic_def]; fun_prop
  obtain ⟨⟨_, hp1⟩, ⟨_, hp2⟩, ⟨_, hp3⟩⟩ := rhCubic_signs hτ₁ h12 h23
  have hp0 : 0 < rhCubic τ₁ τ₂ τ₃ 0 := by
    rw [rhCubic_apply]; norm_num
    exact mul_pos (mul_pos hτ₁ (hτ₁.trans h12)) (hτ₁.trans (h12.trans h23))
  let a : ℝ := -(τ₃ + 1)
  have hτ₃ : 0 < τ₃ := hτ₁.trans (h12.trans h23)
  have ha_lt : a < 0 := by dsimp [a]; linarith
  have hpa : rhCubic τ₁ τ₂ τ₃ a < 0 := by
    rw [rhCubic_apply]
    have h1 : τ₁ * τ₂ < τ₃ * τ₃ := mul_lt_mul (h12.trans h23) h23.le (hτ₁.trans h12) hτ₃.le
    have hprod : τ₁ * τ₂ * τ₃ < τ₃ ^ 3 := by nlinarith
    have hcub : τ₃ ^ 3 < (τ₃ + 1) ^ 3 := by nlinarith
    have hquad : 0 < (τ₁ + τ₂ + τ₃) * (τ₃ + 1) ^ 2 :=
      mul_pos (by linarith) (pow_pos (by linarith) 2)
    dsimp [a]
    nlinarith [show 2 * (-(τ₃ + 1)) ^ 3 - (τ₁ + τ₂ + τ₃) * (-(τ₃ + 1)) ^ 2 + τ₁ * τ₂ * τ₃ =
      -2 * (τ₃ + 1) ^ 3 - (τ₁ + τ₂ + τ₃) * (τ₃ + 1) ^ 2 + τ₁ * τ₂ * τ₃ by ring]
  obtain ⟨r_neg, hr_neg_mem, hr_neg⟩ := intermediate_value_Icc ha_lt.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (rhCubic τ₁ τ₂ τ₃ a) (rhCubic τ₁ τ₂ τ₃ 0) from ⟨hpa.le, hp0.le⟩)
  obtain ⟨r_mid, hr_mid_mem, hr_mid⟩ := intermediate_value_Icc' h12.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (rhCubic τ₁ τ₂ τ₃ τ₂) (rhCubic τ₁ τ₂ τ₃ τ₁) from ⟨hp2.le, hp1.le⟩)
  obtain ⟨r_hi, hr_hi_mem, hr_hi⟩ := intermediate_value_Icc h23.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (rhCubic τ₁ τ₂ τ₃ τ₂) (rhCubic τ₁ τ₂ τ₃ τ₃) from ⟨hp2.le, hp3.le⟩)
  have hr_neg_lt : r_neg < 0 :=
    lt_of_le_of_ne hr_neg_mem.2 (fun h ↦ by rw [h] at hr_neg; linarith)
  have hr_mid_Ioo : r_mid ∈ Ioo τ₁ τ₂ :=
    ⟨lt_of_le_of_ne hr_mid_mem.1 (fun h ↦ by rw [← h] at hr_mid; linarith),
     lt_of_le_of_ne hr_mid_mem.2 (fun h ↦ by rw [h] at hr_mid; linarith)⟩
  have hr_hi_Ioo : r_hi ∈ Ioo τ₂ τ₃ :=
    ⟨lt_of_le_of_ne hr_hi_mem.1 (fun h ↦ by rw [← h] at hr_hi; linarith),
     lt_of_le_of_ne hr_hi_mem.2 (fun h ↦ by rw [h] at hr_hi; linarith)⟩
  have hfac := rhCubic_factor_of_three_roots hr_neg hr_mid hr_hi
    (by linarith [hr_mid_Ioo.1]) (by linarith [hr_hi_Ioo.1])
    (by linarith [hr_mid_Ioo.2, hr_hi_Ioo.1])
  refine ⟨r_neg, hr_neg_lt, r_mid, hr_mid_Ioo, r_hi, hr_hi_Ioo, hfac, fun τ ↦ ?_⟩
  rw [hfac τ]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> simp⟩
  rcases mul_eq_zero.mp h with h123 | h3
  · rcases mul_eq_zero.mp h123 with h12' | h2
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h12').resolve_left (by norm_num)))
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- Unique negative root of `rhCubic τ₁ τ₂ τ₃` in $(-\infty, 0)$. -/
theorem rhCubic_existsUnique_neg {τ₁ τ₂ τ₃ : ℝ}
    (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    ∃! r, r ∈ Iio 0 ∧ rhCubic τ₁ τ₂ τ₃ r = 0 := by
  obtain ⟨r_neg, hr_neg, r_mid, hr_mid, r_hi, hr_hi, _, hiff⟩ :=
    rhCubic_root_localization hτ₁ h12 h23
  refine ⟨r_neg, ⟨hr_neg, (hiff r_neg).mpr (Or.inl rfl)⟩, fun r ⟨hr_lt, hr_zero⟩ ↦ ?_⟩
  simp only [mem_Iio, mem_Ioo] at hr_lt hr_neg hr_mid hr_hi
  rcases (hiff r).mp hr_zero with rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- Unique middle positive root of `rhCubic τ₁ τ₂ τ₃` in $(\tau_1, \tau_2)$. -/
theorem rhCubic_existsUnique_mid {τ₁ τ₂ τ₃ : ℝ}
    (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    ∃! r, r ∈ Ioo τ₁ τ₂ ∧ rhCubic τ₁ τ₂ τ₃ r = 0 := by
  obtain ⟨r_neg, hr_neg, r_mid, hr_mid, r_hi, hr_hi, _, hiff⟩ :=
    rhCubic_root_localization hτ₁ h12 h23
  refine ⟨r_mid, ⟨hr_mid, (hiff r_mid).mpr (Or.inr (Or.inl rfl))⟩, fun r ⟨hr_Ioo, hr_zero⟩ ↦ ?_⟩
  simp only [mem_Iio, mem_Ioo] at hr_Ioo hr_neg hr_mid hr_hi
  rcases (hiff r).mp hr_zero with rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- Unique upper positive root of `rhCubic τ₁ τ₂ τ₃` in $(\tau_2, \tau_3)$. -/
theorem rhCubic_existsUnique_hi {τ₁ τ₂ τ₃ : ℝ}
    (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    ∃! r, r ∈ Ioo τ₂ τ₃ ∧ rhCubic τ₁ τ₂ τ₃ r = 0 := by
  obtain ⟨r_neg, hr_neg, r_mid, hr_mid, r_hi, hr_hi, _, hiff⟩ :=
    rhCubic_root_localization hτ₁ h12 h23
  refine ⟨r_hi, ⟨hr_hi, (hiff r_hi).mpr (Or.inr (Or.inr rfl))⟩, fun r ⟨hr_Ioo, hr_zero⟩ ↦ ?_⟩
  simp only [mem_Iio, mem_Ioo] at hr_Ioo hr_neg hr_mid hr_hi
  rcases (hiff r).mp hr_zero with rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- Every positive root $\tau_\star > 0$ of the generalized Rankine–Hugoniot relation satisfies
$\tau_1 < \tau_\star$ (equivalently $h_\star < h_1$, never $\tau_\star < \tau_1$). -/
theorem genRankineHugoniot_pos_gt_tau1 {g χ m τ₁ τ₂ τ₃ d2τ₁ τ_star : ℝ}
    (hg : 0 < g) (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃)
    (hm_root : m ^ 2 * τ₁ * τ₂ * τ₃ = g)
    (hd2 : 2 * χ * τ₁ ^ 3 * d2τ₁ = (τ₁ - τ₂) * (τ₁ - τ₃))
    (hpos : 0 < τ_star) (hrh : IsGenRankineHugoniot g χ m τ₁ d2τ₁ τ_star) :
    τ₁ < τ_star ∧ τ_star⁻¹ < τ₁⁻¹ ∧ (τ_star ∈ Ioo τ₁ τ₂ ∨ τ_star ∈ Ioo τ₂ τ₃) := by
  have hcubic := (isGenRankineHugoniot_iff_rhCubic hg hτ₁ h12 h23 hm_root hd2 hpos.ne').mp hrh
  obtain ⟨r_neg, hr_neg, r_mid, hr_mid, r_hi, hr_hi, _, hiff⟩ :=
    rhCubic_root_localization hτ₁ h12 h23
  simp only [mem_Iio] at hr_neg
  rcases (hiff τ_star).mp hcubic with rfl | rfl | rfl
  · exfalso; linarith
  · exact ⟨hr_mid.1, (inv_lt_inv₀ hpos hτ₁).mpr hr_mid.1, Or.inl hr_mid⟩
  · exact ⟨h12.trans hr_hi.1, (inv_lt_inv₀ hpos hτ₁).mpr (h12.trans hr_hi.1), Or.inr hr_hi⟩

/-- Concrete composite-wave benchmark and errata counterexample for
$(\tau_1, \tau_2, \tau_3) = (1, 1.3, 1.301)$ and $\chi = 0.4$: the conjugate root
$\tau_\star \in (1.3, 1.301)$ satisfies the generalized Rankine–Hugoniot equation, approximates
$1.30050031985595$ to within $10^{-13}$, is strictly closer to $\tau_2 = 1.3$ than the other
positive root $\tau_{\mathrm{mid}} \in (1, 1.3)$, and satisfies $1 < \tau_\star$ (refuting
the printed `< \tau_1` inequality). -/
theorem composite_wave_tau_star_counterexample {g m d2τ₁ : ℝ}
    (hg : 0 < g) (hm : m ^ 2 * 1 * (13 / 10) * (1301 / 1000) = g)
    (hd2 : 2 * (2 / 5 : ℝ) * 1 ^ 3 * d2τ₁ = (1 - 13 / 10) * (1 - 1301 / 1000)) :
    ∃ τ_star ∈ Ioo (13 / 10 : ℝ) (1301 / 1000),
      (∀ τ ∈ Ioo (13 / 10 : ℝ) (1301 / 1000),
        rhCubic 1 (13 / 10) (1301 / 1000) τ = 0 ↔ τ = τ_star) ∧
      IsGenRankineHugoniot g (2 / 5) m 1 d2τ₁ τ_star ∧
      |τ_star - (130050031985595 : ℝ) / 100000000000000| < (10 : ℝ) ^ (-13 : ℤ) ∧
      (∀ τ_mid ∈ Ioo (1 : ℝ) (13 / 10),
        rhCubic 1 (13 / 10) (1301 / 1000) τ_mid = 0 →
          |τ_star - 13 / 10| < |τ_mid - 13 / 10|) ∧
      (1 : ℝ) < τ_star ∧ ¬ (τ_star < 1) := by
  have hτ₁ : (0 : ℝ) < 1 := by norm_num
  have h12 : (1 : ℝ) < 13 / 10 := by norm_num
  have h23 : (13 / 10 : ℝ) < 1301 / 1000 := by norm_num
  obtain ⟨r_neg, hr_neg, r_mid, hr_mid, τ_star, hτ_star, hfac, hiff⟩ :=
    rhCubic_root_localization hτ₁ h12 h23
  simp only [mem_Iio, mem_Ioo] at hr_neg hr_mid hτ_star
  rcases hr_mid with ⟨hr_mid1, hr_mid2⟩
  rcases hτ_star with ⟨hτ_star1, hτ_star2⟩
  have hτ_star_zero : rhCubic 1 (13 / 10) (1301 / 1000) τ_star = 0 :=
    (hiff τ_star).mpr (Or.inr (Or.inr rfl))
  have hrh := (isGenRankineHugoniot_iff_rhCubic hg hτ₁ h12 h23 hm hd2
    (by linarith)).mpr hτ_star_zero
  let c : ℝ := 130050031985595 / 100000000000000
  let δ : ℝ := (10 : ℝ) ^ (-13 : ℤ)
  have hc_lo_lt : rhCubic 1 (13 / 10) (1301 / 1000) (c - δ) < 0 := by
    rw [rhCubic_apply]; dsimp [c, δ]; norm_num
  have hc_hi_gt : 0 < rhCubic 1 (13 / 10) (1301 / 1000) (c + δ) := by
    rw [rhCubic_apply]; dsimp [c, δ]; norm_num
  have hlo1 : (13 / 10 : ℝ) < c - δ := by dsimp [c, δ]; norm_num
  have hhi1 : (13 / 10 : ℝ) < c + δ := by dsimp [c, δ]; norm_num
  have hτ_gt_lo : c - δ < τ_star := by
    rw [hfac] at hc_lo_lt
    have hpos : 0 < 2 * (c - δ - r_neg) * (c - δ - r_mid) :=
      mul_pos
        (mul_pos (by norm_num) (sub_pos.mpr (lt_trans hr_neg (lt_trans (by norm_num) hlo1))))
        (sub_pos.mpr (lt_trans hr_mid2 hlo1))
    nlinarith
  have hτ_lt_hi : τ_star < c + δ := by
    rw [hfac] at hc_hi_gt
    have hpos : 0 < 2 * (c + δ - r_neg) * (c + δ - r_mid) :=
      mul_pos
        (mul_pos (by norm_num) (sub_pos.mpr (lt_trans hr_neg (lt_trans (by norm_num) hhi1))))
        (sub_pos.mpr (lt_trans hr_mid2 hhi1))
    nlinarith
  have habs : |τ_star - 130050031985595 / 100000000000000| < (10 : ℝ) ^ (-13 : ℤ) := by
    dsimp [c, δ] at hτ_gt_lo hτ_lt_hi
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hp1299 : rhCubic 1 (13 / 10) (1301 / 1000) (1299 / 1000) < 0 := by
    rw [rhCubic_apply]; norm_num
  have hmid_lt : r_mid < 1299 / 1000 := by
    rw [hfac] at hp1299
    by_contra hle
    have hge : 1299 / 1000 ≤ r_mid := not_lt.mp hle
    have h1 : 0 ≤ 2 * (1299 / 1000 - r_neg) := by linarith
    have h2 : 0 ≤ (1299 / 1000 - r_mid) * (1299 / 1000 - τ_star) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith
  refine ⟨τ_star, ⟨hτ_star1, hτ_star2⟩, ?_, hrh, habs, ?_, by linarith, by linarith⟩
  · intro τ hτ_mem
    simp only [mem_Ioo] at hτ_mem
    refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ hτ_star_zero⟩
    rcases (hiff τ).mp hzero with rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
  · intro τ_mid hτ_mid_mem hτ_mid_zero
    simp only [mem_Ioo] at hτ_mid_mem
    have hτ_mid_eq : τ_mid = r_mid := by
      rcases (hiff τ_mid).mp hτ_mid_zero with rfl | rfl | rfl <;>
        first | rfl | (exfalso; linarith)
    rw [hτ_mid_eq, abs_of_pos (sub_pos.mpr hτ_star1), abs_of_neg (sub_neg.mpr hr_mid2)]
    linarith

/-- Concrete parameter witness confirming joint satisfiability of the composite-wave benchmark
hypotheses. -/
theorem composite_wave_tau_star_witness :
    ∃ τ_star ∈ Ioo (13 / 10 : ℝ) (1301 / 1000),
      IsGenRankineHugoniot (16913 / 10000) (2 / 5) 1 1 (903 / 8000) τ_star ∧
      |τ_star - (130050031985595 : ℝ) / 100000000000000| < (10 : ℝ) ^ (-13 : ℤ) ∧
      (1 : ℝ) < τ_star := by
  obtain ⟨τ_star, hmem, _, hrh, habs, _, hgt, _⟩ :=
    composite_wave_tau_star_counterexample (g := 16913 / 10000) (m := 1) (d2τ₁ := 903 / 8000)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨τ_star, hmem, hrh, habs, hgt⟩

end Papers.arxiv_2408_08625
