module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah M. MacKay, "Non-Equilibrium Noise in
   V-Shape Linear Well Profiles", arXiv:2406.16117 (v1), https://arxiv.org/abs/2406.16117.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# V-Shaped Linear Well Langevin Dynamics, Diffusion Kernel, and Euler Schemes

Formalizes Section 2.1 ("The Langevin Equation") and Section 2.2 ("Numerics and Kick Generating")
of Noah M. MacKay, *Non-Equilibrium Noise in V-Shape Linear Well Profiles* (`arXiv:2406.16117v1`).

## Main declarations

- `vPotential`, `vWellForce`: V-shaped linear potential well $V(x) = F|x|$ and restoring force
  $-F\,\mathrm{sgn}(x)$ (`\label{methods}`, `\label{fig:well}`).
- `IsVWellLangevinSol`, `detVWellSol`, `relaxationTime`: Langevin equation
  $\dot{x}(t) = -F\,\mathrm{sgn}(x(t)) + \sigma \xi_\alpha(t)$ (`\label{langeq}`) and deterministic
  down-slide trajectory with relaxation time $\tau = |x_0|/F \propto F^{-1}$.
- `gaussianHeatKernel`, `paperGaussianDist`: Gaussian diffusion kernel (`\label{gaussdist}`),
  its partial differential equation $\partial_t \rho = D\,\partial_x^2 \rho$, unit spatial integral,
  zero mean, variance $2Dt$, and discrepancy of the paper's $-x^2/(2Dt)$ exponent.
- `gaussianEulerStep`, `nonEqEulerStep`, `eulerOrbit`: discretized Euler schemes (`\label{scheme}`,
  `\label{noneqscheme}`), exact coincidence at $\alpha = 2$, unrolled trajectory expansion,
  small-timestep increment bound, and time-reversal reflection properties (`\label{fig:vgauss}`,
  `\label{fig:vlevy}`).

## Source correspondence

- `main.tex` (`\label{methods}`, `\label{fig:well}`,
  `\label{langeq}`, `\label{gaussdist}`, `\label{scheme}`, `\label{noneqscheme}`,
  `\label{fig:vgauss}`, `\label{fig:vlevy}`).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2406_16117

/-! ### Even Integrals on $\mathbb{R}$ -/

private lemma integral_eq_two_mul_Ioi_of_even {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hf
  rw [compl_Iic] at hsplit
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x
  linarith

private lemma integrable_of_even_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (heven : ∀ x : ℝ, f (-x) = f x) : Integrable f := by
  have hcomp : IntegrableOn (fun x : ℝ ↦ f (-x)) (Ioi (0 : ℝ)) :=
    hf.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi
  have hIic : IntegrableOn f (Iic (0 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
      ext x
      simp
    have hcomp' : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Iic (0 : ℝ)) := by
      rw [hpre]
      exact hcomp.congr_set_ae Ioi_ae_eq_Ici.symm
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp'
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hf

/-! ### V-Shaped Linear Potential Well and Langevin Equation -/

/-- V-shaped linear potential well $V(x) = F |x|$ with slope magnitude $F$. -/
def vPotential (F x : ℝ) : ℝ := F * |x|

/-- Definitional unfolding of `vPotential`. -/
lemma vPotential_def (F x : ℝ) : vPotential F x = F * |x| := by rw [vPotential]

/-- Constant restoring force $F(x) = -F\,\mathrm{sgn}(x)$ driving particles back toward the node
$x_0 = 0$. -/
noncomputable def vWellForce (F x : ℝ) : ℝ := -F * Real.sign x

/-- Definitional unfolding of `vWellForce`. -/
lemma vWellForce_def (F x : ℝ) : vWellForce F x = -F * Real.sign x := by rw [vWellForce]

/-- Away from the sharp corner $x = 0$, the derivative of $V(x) = F|x|$ is $F\,\mathrm{sgn}(x)$,
so $-V'(x) = -F\,\mathrm{sgn}(x)$. -/
theorem hasDerivAt_vPotential {F x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (vPotential F) (F * Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hsign : Real.sign x = -1 := Real.sign_of_neg hneg
    rw [hsign, mul_neg_one]
    have hev : vPotential F =ᶠ[𝓝 x] fun y ↦ -F * y := by
      filter_upwards [eventually_lt_nhds hneg] with y hy
      rw [vPotential_def, abs_of_neg hy]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ -F * y) (-F) x := by
      simpa using (hasDerivAt_id x).const_mul (-F)
    exact hd.congr_of_eventuallyEq hev
  · have hsign : Real.sign x = 1 := Real.sign_of_pos hpos
    rw [hsign, mul_one]
    have hev : vPotential F =ᶠ[𝓝 x] fun y ↦ F * y := by
      filter_upwards [eventually_gt_nhds hpos] with y hy
      rw [vPotential_def, abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ F * y) F x := by
      simpa using (hasDerivAt_id x).const_mul F
    exact hd.congr_of_eventuallyEq hev

/-- Away from the sharp corner $x = 0$, the negative gradient of $V(x) = F|x|$ equals the
restoring force $F(x) = -F\,\mathrm{sgn}(x)$. -/
theorem hasDerivAt_neg_vPotential {F x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ -vPotential F y) (vWellForce F x) x := by
  rw [vWellForce_def]
  have hd : HasDerivAt (-vPotential F) (-(F * Real.sign x)) x :=
    (hasDerivAt_vPotential hx).neg
  refine hd.congr_deriv ?_
  ring

/-- Predicate stating that $x : \mathbb{R} \to \mathbb{R}$ solves the V-well Langevin equation
$\dot{x}(t) = -F\,\mathrm{sgn}(x(t)) + \sigma \xi(t)$ (`\label{langeq}`). -/
def IsVWellLangevinSol (F σ : ℝ) (ξ x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (vWellForce F (x t) + σ * ξ t) t

/-- Definitional unfolding of `IsVWellLangevinSol`. -/
lemma isVWellLangevinSol_iff (F σ : ℝ) (ξ x : ℝ → ℝ) :
    IsVWellLangevinSol F σ ξ x ↔
      ∀ t : ℝ, HasDerivAt x (vWellForce F (x t) + σ * ξ t) t := by
  rw [IsVWellLangevinSol]

/-- The constant equilibrium trajectory $x \equiv 0$ solves the noiseless V-well Langevin
equation (`\label{langeq}` at $x_0 = 0, \xi \equiv 0$). -/
theorem isVWellLangevinSol_zero (F σ : ℝ) :
    IsVWellLangevinSol F σ (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isVWellLangevinSol_iff]
  intro t
  simpa [vWellForce_def] using hasDerivAt_const t (0 : ℝ)

/-- Non-zero smooth witness for `IsVWellLangevinSol`: for any `F : ℝ` and `σ ≠ 0`, the
exponential trajectory `x(t) = exp(t)` solves the V-well Langevin equation (`\label{langeq}`)
with balancing noise `ξ(t) = (exp(t) + F) / σ`. -/
theorem isVWellLangevinSol_exp (F : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsVWellLangevinSol F σ (fun t : ℝ ↦ (Real.exp t + F) / σ) Real.exp := by
  rw [isVWellLangevinSol_iff]
  intro t
  have hval : vWellForce F (Real.exp t) + σ * ((Real.exp t + F) / σ) = Real.exp t := by
    rw [vWellForce_def, Real.sign_of_pos (Real.exp_pos t), mul_one, mul_div_cancel₀ _ hσ]
    ring
  rw [hval]
  exact Real.hasDerivAt_exp t

/-- Odd spatial reflection symmetry of Eq. (`\label{langeq}`): if $x$ solves the Langevin equation
for noise $\xi$, then $-x$ solves it for $-\xi$. -/
theorem IsVWellLangevinSol.neg {F σ : ℝ} {ξ x : ℝ → ℝ}
    (hsol : IsVWellLangevinSol F σ ξ x) :
    IsVWellLangevinSol F σ (fun t ↦ -ξ t) (fun t ↦ -x t) := by
  rw [isVWellLangevinSol_iff] at hsol ⊢
  intro t
  refine (hsol t).neg.congr_deriv ?_
  rw [vWellForce_def, vWellForce_def, Real.sign_neg]
  ring

/-- Potential-energy dissipation rate along any Langevin solution away from the corner $x(t) = 0$:
$\frac{d}{dt} V(x(t)) = -F^2 + F\,\mathrm{sgn}(x(t))\,\sigma \xi(t)$. -/
theorem IsVWellLangevinSol.hasDerivAt_potential {F σ : ℝ} {ξ x : ℝ → ℝ}
    (hsol : IsVWellLangevinSol F σ ξ x) {t : ℝ} (hxt : x t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ vPotential F (x s))
      (-F ^ 2 + F * Real.sign (x t) * (σ * ξ t)) t := by
  rw [isVWellLangevinSol_iff] at hsol
  have hd := (hasDerivAt_vPotential (F := F) hxt).comp t (hsol t)
  refine hd.congr_deriv ?_
  have hsq : Real.sign (x t) * Real.sign (x t) = 1 := by
    rcases lt_or_gt_of_ne hxt with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  rw [vWellForce_def]
  calc F * Real.sign (x t) * (-F * Real.sign (x t) + σ * ξ t)
      = -F ^ 2 * (Real.sign (x t) * Real.sign (x t)) +
          F * Real.sign (x t) * (σ * ξ t) := by ring
    _ = -F ^ 2 + F * Real.sign (x t) * (σ * ξ t) := by rw [hsq, mul_one]

/-- Characteristic down-slide relaxation time $\tau = |x_0| / F$ from initial displacement $x_0$
under restoring force $F > 0$, exhibiting $\tau \propto F^{-1}$. -/
noncomputable def relaxationTime (x₀ F : ℝ) : ℝ := |x₀| / F

/-- Definitional unfolding of `relaxationTime`. -/
lemma relaxationTime_def (x₀ F : ℝ) : relaxationTime x₀ F = |x₀| / F := by rw [relaxationTime]

/-- Deterministic down-slide trajectory
$x_{\mathrm{det}}(t) = \mathrm{sgn}(x_0)\max(|x_0| - F t, 0)$ in the V-shaped linear potential well
($\xi \equiv 0$). -/
noncomputable def detVWellSol (x₀ F t : ℝ) : ℝ := Real.sign x₀ * max (|x₀| - F * t) 0

/-- Definitional unfolding of `detVWellSol`. -/
lemma detVWellSol_def (x₀ F t : ℝ) :
    detVWellSol x₀ F t = Real.sign x₀ * max (|x₀| - F * t) 0 := by rw [detVWellSol]

/-- At $t = 0$, the deterministic trajectory starts at $x_0$. -/
@[simp] theorem detVWellSol_zero (x₀ F : ℝ) : detVWellSol x₀ F 0 = x₀ := by
  rw [detVWellSol_def, mul_zero, sub_zero, max_eq_left (abs_nonneg x₀)]
  rcases lt_trichotomy x₀ 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring

/-- For $t \ge |x_0|/F$ with $F > 0$, the deterministic particle has reached and remains at the
equilibrium node $x_0 = 0$. -/
theorem detVWellSol_eq_zero_of_relaxationTime_le {x₀ F t : ℝ} (hF : 0 < F)
    (ht : relaxationTime x₀ F ≤ t) : detVWellSol x₀ F t = 0 := by
  rw [relaxationTime_def, div_le_iff₀ hF] at ht
  rw [detVWellSol_def, max_eq_right (by linarith), mul_zero]

/-- Prior to hitting the equilibrium node ($0 < t < |x_0|/F$, $F > 0$), the deterministic trajectory
solves the noiseless Langevin equation $\dot{x}(t) = -F\,\mathrm{sgn}(x(t))$. -/
theorem hasDerivAt_detVWellSol {x₀ F t : ℝ} (hF : 0 < F) (ht0 : 0 < t)
    (ht : t < relaxationTime x₀ F) :
    HasDerivAt (detVWellSol x₀ F) (vWellForce F (detVWellSol x₀ F t)) t := by
  rw [relaxationTime_def, lt_div_iff₀ hF] at ht
  have ht' : t < |x₀| / F := (lt_div_iff₀ hF).mpr ht
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    simp [h0] at ht
    linarith [mul_pos hF ht0]
  have hrem : 0 < |x₀| - F * t := by linarith
  have hev : detVWellSol x₀ F =ᶠ[𝓝 t] fun s ↦ Real.sign x₀ * (|x₀| - F * s) := by
    filter_upwards [eventually_lt_nhds ht'] with s hs
    have hs' : s * F < |x₀| := (lt_div_iff₀ hF).mp hs
    rw [detVWellSol_def, max_eq_left (by linarith)]
  have hval : detVWellSol x₀ F t = Real.sign x₀ * (|x₀| - F * t) := by
    rw [detVWellSol_def, max_eq_left hrem.le]
  have hsign_val : Real.sign (detVWellSol x₀ F t) = Real.sign x₀ := by
    rw [hval]
    rcases lt_or_gt_of_ne hx₀_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul, Real.sign_of_neg (by linarith)]
    · rw [Real.sign_of_pos hpos, one_mul, Real.sign_of_pos (by linarith)]
  rw [vWellForce_def, hsign_val]
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sign x₀ * (|x₀| - F * s)) (-F * Real.sign x₀) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ |x₀| - F * s) (-F) t := by
      simpa using ((hasDerivAt_id t).const_mul F).const_sub |x₀|
    simpa [mul_comm] using hd1.const_mul (Real.sign x₀)
  exact hd.congr_of_eventuallyEq hev

/-- After reaching the equilibrium node ($t > |x_0|/F$, $F > 0$), the deterministic trajectory
remains stationary at $0$ and satisfies the noiseless Langevin equation. -/
theorem hasDerivAt_detVWellSol_gt {x₀ F t : ℝ} (hF : 0 < F)
    (ht : relaxationTime x₀ F < t) :
    HasDerivAt (detVWellSol x₀ F) (vWellForce F (detVWellSol x₀ F t)) t := by
  have hev : detVWellSol x₀ F =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact detVWellSol_eq_zero_of_relaxationTime_le hF hs.le
  rw [detVWellSol_eq_zero_of_relaxationTime_le hF ht.le, vWellForce_def, Real.sign_zero, mul_zero]
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-! ### Gaussian Diffusion Kernel (`\label{gaussdist}`) -/

/-- Exact 1D Gaussian heat kernel $\rho(x, t) = (4\pi D t)^{-1/2} \exp(-x^2 / (4 D t))$ solving
$\partial_t \rho = D\,\partial_x^2 \rho$ with spatial integral $1$ and variance $2Dt$. -/
noncomputable def gaussianHeatKernel (D x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D * t))

/-- Definitional unfolding of `gaussianHeatKernel`. -/
lemma gaussianHeatKernel_def (D x t : ℝ) :
    gaussianHeatKernel D x t =
      (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D * t)) := by
  rw [gaussianHeatKernel]

/-- Paper's literal formula in `\label{gaussdist}` (Eq. 2), which has $-x^2/(2Dt)$ in the
exponent alongside the $(4\pi D t)^{-1/2}$ prefactor. -/
noncomputable def paperGaussianDist (D x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-x ^ 2 / (2 * D * t))

/-- Definitional unfolding of `paperGaussianDist`. -/
lemma paperGaussianDist_def (D x t : ℝ) :
    paperGaussianDist D x t =
      (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-x ^ 2 / (2 * D * t)) := by
  rw [paperGaussianDist]

/-- Spatial derivative of `gaussianHeatKernel D · t` for $D > 0, t > 0$. -/
theorem hasDerivAt_gaussianHeatKernel_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gaussianHeatKernel D y t)
      ((-x / (2 * D * t)) * gaussianHeatKernel D x t) x := by
  have hden : 4 * D * t ≠ 0 := by positivity
  have hd_arg : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * D * t)) (-x / (2 * D * t)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_id x).pow 2).fun_neg
    convert h1.div_const (4 * D * t) using 1
    field_simp [hden]
    ring
  have hd_exp := (Real.hasDerivAt_exp _).comp x hd_arg
  refine (hd_exp.const_mul (Real.sqrt (4 * Real.pi * D * t))⁻¹).congr_deriv ?_
  rw [gaussianHeatKernel_def]
  ring

/-- Second spatial derivative of `gaussianHeatKernel D · t` for $D > 0, t > 0$. -/
theorem hasDerivAt_second_gaussianHeatKernel_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (-y / (2 * D * t)) * gaussianHeatKernel D y t)
      (((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * gaussianHeatKernel D x t) x := by
  have hden : 2 * D * t ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun y : ℝ ↦ -y / (2 * D * t)) (-1 / (2 * D * t)) x :=
    (hasDerivAt_id x).neg.div_const (2 * D * t)
  have hd2 := hasDerivAt_gaussianHeatKernel_x hD ht x
  refine (hd1.mul hd2).congr_deriv ?_
  field_simp [hden]
  ring

/-- Time derivative of `gaussianHeatKernel D x ·` for $D > 0, t > 0$. -/
theorem hasDerivAt_gaussianHeatKernel_t {D x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ gaussianHeatKernel D x s)
      (D * (((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * gaussianHeatKernel D x t)) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : 0 < 4 * Real.pi * D * t := by positivity
  have hsq : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := (Real.sqrt_pos.mpr h4).ne'
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * D * s) (4 * Real.pi * D) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (4 * Real.pi * D * s))
      ((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) t :=
    hd_lin.sqrt h4.ne'
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * D * s))⁻¹)
      (-((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) /
        (Real.sqrt (4 * Real.pi * D * t)) ^ 2) t :=
    hd_sqrt.inv hsq
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -x ^ 2 / (4 * D * s)) (x ^ 2 / (4 * D * t ^ 2)) t := by
    have hd_den : HasDerivAt (fun s : ℝ ↦ 4 * D * s) (4 * D) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * D)
    have hd_inv_den := hd_den.inv (by positivity : 4 * D * t ≠ 0)
    have hrewrite : (fun s : ℝ ↦ -x ^ 2 / (4 * D * s)) =
        fun s : ℝ ↦ (-x ^ 2) * (4 * D * s)⁻¹ := by
      ext s; rw [div_eq_mul_inv]
    rw [hrewrite]
    refine (hd_inv_den.const_mul (-x ^ 2)).congr_deriv ?_
    field_simp [hD.ne', ht.ne']
  have hd_exp := (Real.hasDerivAt_exp _).comp t hd_arg
  refine (hd_inv.mul hd_exp).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [gaussianHeatKernel_def, Real.sq_sqrt h4.le]
  field_simp [hpi.ne', hD.ne', ht.ne', hsq]
  ring

/-- `gaussianHeatKernel` solves the 1D diffusion equation
$\partial_t \rho = D\,\partial_x^2 \rho$. -/
theorem gaussianHeatKernel_solves_diffusion {D x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (fun s : ℝ ↦ gaussianHeatKernel D x s) t =
      D * deriv (deriv (fun y : ℝ ↦ gaussianHeatKernel D y t)) x := by
  have hdt := (hasDerivAt_gaussianHeatKernel_t (x := x) hD ht).deriv
  have hdx2 : deriv (deriv (fun y : ℝ ↦ gaussianHeatKernel D y t)) x =
      ((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2)) * gaussianHeatKernel D x t := by
    have h1 : deriv (fun y : ℝ ↦ gaussianHeatKernel D y t) =
        fun y : ℝ ↦ (-y / (2 * D * t)) * gaussianHeatKernel D y t :=
      funext fun y ↦ (hasDerivAt_gaussianHeatKernel_x hD ht y).deriv
    rw [h1]
    exact (hasDerivAt_second_gaussianHeatKernel_x hD ht x).deriv
  rw [hdt, hdx2]

/-- Spatial normalization of the Gaussian heat kernel: $\int_{-\infty}^\infty \rho(x, t)\,dx = 1$
for all $D > 0, t > 0$. -/
theorem integral_gaussianHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, gaussianHeatKernel D x t = 1 := by
  have hrewrite : (fun x : ℝ ↦ gaussianHeatKernel D x t) =
      fun x : ℝ ↦ (Real.sqrt (4 * Real.pi * D * t))⁻¹ *
        Real.exp (-(1 / (4 * D * t)) * x ^ 2) := by
    ext x
    rw [gaussianHeatKernel_def]
    congr 2
    ring
  rw [hrewrite, integral_const_mul, integral_gaussian (1 / (4 * D * t))]
  have hdiv : Real.pi / (1 / (4 * D * t)) = 4 * Real.pi * D * t := by
    field_simp [hD.ne', ht.ne']
  rw [hdiv]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Integrability of the first moment integrand $x\,\rho(x, t)$ for $D > 0, t > 0$. -/
theorem integrable_mul_gaussianHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ x * gaussianHeatKernel D x t) := by
  have hb : 0 < 1 / (4 * D * t) := by positivity
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-(1 / (4 * D * t)) * x ^ 2))
      (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by norm_num)
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * gaussianHeatKernel D x t) := by
    have hrewrite : (fun x : ℝ ↦ |x| * gaussianHeatKernel D x t) =
        fun x : ℝ ↦ (Real.sqrt (4 * Real.pi * D * t))⁻¹ *
          (|x| * Real.exp (-(1 / (4 * D * t)) * x ^ 2)) := by
      ext x
      rw [gaussianHeatKernel_def]
      ring_nf
    rw [hrewrite]
    refine (integrable_of_even_Ioi ?_ fun x ↦ by rw [abs_neg, neg_sq]).const_mul _
    exact hint_pos.congr_fun (fun x hx ↦ by
      dsimp only
      rw [Real.rpow_one, abs_of_pos hx]) measurableSet_Ioi
  refine hint_abs.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · simp only [gaussianHeatKernel_def]
    fun_prop
  · filter_upwards with x
    have hnn : 0 ≤ gaussianHeatKernel D x t := by
      rw [gaussianHeatKernel_def]
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]

/-- Mean position under the Gaussian heat kernel vanishes: $\langle x \rangle = 0$. -/
theorem integral_mul_gaussianHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, x * gaussianHeatKernel D x t = 0 := by
  have hint := integrable_mul_gaussianHeatKernel hD ht
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hint
  rw [compl_Iic] at hsplit
  have hneg : ∫ x in Iic (0 : ℝ), x * gaussianHeatKernel D x t =
      -(∫ x in Ioi (0 : ℝ), x * gaussianHeatKernel D x t) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [gaussianHeatKernel_def, gaussianHeatKernel_def, neg_sq]
    ring
  linarith

/-- Variance under the Gaussian heat kernel equals $\sigma^2 = 2Dt$. -/
theorem integral_sq_mul_gaussianHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * gaussianHeatKernel D x t = 2 * D * t := by
  have hb : 0 < 1 / (4 * D * t) := by positivity
  have hrewrite : (fun x : ℝ ↦ x ^ 2 * gaussianHeatKernel D x t) =
      fun x : ℝ ↦ (Real.sqrt (4 * Real.pi * D * t))⁻¹ *
        (x ^ (2 : ℝ) * Real.exp (-(1 / (4 * D * t)) * x ^ 2)) := by
    ext x
    rw [gaussianHeatKernel_def, Real.rpow_two]
    ring_nf
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ (2 : ℝ) * Real.exp (-(1 / (4 * D * t)) * x ^ 2))
      (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by norm_num)
  have hint_all : Integrable fun x : ℝ ↦ x ^ 2 * gaussianHeatKernel D x t := by
    rw [hrewrite]
    exact (integrable_of_even_Ioi hint_pos fun x ↦ by
      rw [Real.rpow_two, Real.rpow_two, neg_sq]).const_mul _
  rw [integral_eq_two_mul_Ioi_of_even hint_all fun x ↦ by
    rw [gaussianHeatKernel_def, gaussianHeatKernel_def, neg_sq]]
  rw [hrewrite, integral_const_mul]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / (4 * D * t))
    (by norm_num) (by norm_num) hb
  have hgam' : ∫ x : ℝ in Ioi 0, x ^ (2 : ℝ) * Real.exp (-(1 / (4 * D * t)) * x ^ 2) =
      (1 / (4 * D * t)) ^ (-((2 : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma ((2 + 1) / 2) := by
    simpa [Real.rpow_two] using hgam
  have houter : 2 * ((Real.sqrt (4 * Real.pi * D * t))⁻¹ *
      ∫ x : ℝ in Ioi 0, x ^ (2 : ℝ) * Real.exp (-(1 / (4 * D * t)) * x ^ 2)) =
      2 * ((Real.sqrt (4 * Real.pi * D * t))⁻¹ *
        ((1 / (4 * D * t)) ^ (-((2 : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma ((2 + 1) / 2))) := by
    rw [hgam']
  refine houter.trans ?_
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpow : (1 / (4 * D * t)) ^ (-((2 : ℝ) + 1) / 2) =
      (4 * D * t) * Real.sqrt (4 * D * t) := by
    have h4dt : 0 < 4 * D * t := by positivity
    rw [one_div, Real.inv_rpow h4dt.le, neg_div, Real.rpow_neg h4dt.le, inv_inv]
    have hsplit : ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add h4dt, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi * D) t,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi) D,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) Real.pi,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * D) t,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) D]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq4]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqd : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsqpi, hsqd, hsqt, hD.ne', ht.ne']
  ring

/-- Root-mean-square displacement under the Gaussian heat kernel equals the noise amplitude
$x_{\mathrm{rms}} = \sigma = \sqrt{2Dt}$ (Section 2.1). -/
theorem rms_gaussianHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Real.sqrt (∫ x : ℝ, x ^ 2 * gaussianHeatKernel D x t) = Real.sqrt (2 * D * t) := by
  rw [integral_sq_mul_gaussianHeatKernel hD ht]

/-- Replacing $t$ by the deterministic down-slide relaxation time $\tau = |x_0|/F$ in
$\sigma = \sqrt{2Dt}$ yields $\sigma = \sqrt{2 D |x_0| / F}$ (Section 2.1). -/
theorem nonEqNoiseAmplitude_scaling (D x₀ F : ℝ) :
    Real.sqrt (2 * D * relaxationTime x₀ F) = Real.sqrt (2 * D * |x₀| / F) := by
  rw [relaxationTime_def]
  ring_nf

/-- Explicit proportionality $\sigma = \sqrt{2|x_0|} \cdot \sqrt{D/F}$ (Section 2.1). -/
theorem nonEqNoiseAmplitude_proportional (D F x₀ : ℝ) :
    Real.sqrt (2 * D * relaxationTime x₀ F) = Real.sqrt (2 * |x₀|) * Real.sqrt (D / F) := by
  rw [relaxationTime_def, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Exact spatial integral of the paper's formula `paperGaussianDist` in `\label{gaussdist}`
(Eq. 2): $\int_{-\infty}^\infty (4\pi D t)^{-1/2} \exp(-x^2/(2Dt))\,dx = 1/\sqrt{2}$. -/
theorem integral_paperGaussianDist {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, paperGaussianDist D x t = (Real.sqrt 2)⁻¹ := by
  have hrewrite : (fun x : ℝ ↦ paperGaussianDist D x t) =
      fun x : ℝ ↦ (Real.sqrt (4 * Real.pi * D * t))⁻¹ *
        Real.exp (-(1 / (2 * D * t)) * x ^ 2) := by
    ext x
    rw [paperGaussianDist_def]
    congr 2
    ring
  rw [hrewrite, integral_const_mul, integral_gaussian (1 / (2 * D * t))]
  have hdiv : Real.pi / (1 / (2 * D * t)) = 2 * Real.pi * D * t := by
    field_simp [hD.ne', ht.ne']
  rw [hdiv, show 4 * Real.pi * D * t = 2 * (2 * Real.pi * D * t) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : (Real.sqrt (2 * Real.pi * D * t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hpos, mul_one]

/-- Source discrepancy in `\label{gaussdist}` (Eq. 2): the paper's literal formula with
$-x^2/(2Dt)$ integrates over $x \in \mathbb{R}$ to $1/\sqrt{2} \ne 1$. -/
theorem integral_paperGaussianDist_ne_one {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, paperGaussianDist D x t ≠ 1 := by
  rw [integral_paperGaussianDist hD ht]
  have hsq2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  intro heq
  have := inv_eq_one.mp heq
  linarith

/-- Source discrepancy in `\label{gaussdist}` (Eq. 2): `paperGaussianDist` fails to solve
$\partial_t \rho = D\,\partial_x^2 \rho$ at $x = 0$ for every $D > 0, t > 0$ (it satisfies
$\partial_t \rho = \frac{D}{2}\partial_x^2 \rho$ instead). -/
theorem paperGaussianDist_not_solves_diffusion {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (fun s : ℝ ↦ paperGaussianDist D 0 s) t ≠
      D * deriv (deriv (fun y : ℝ ↦ paperGaussianDist D y t)) 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : 0 < 4 * Real.pi * D * t := by positivity
  have hsq : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := (Real.sqrt_pos.mpr h4).ne'
  have hdt : deriv (fun s : ℝ ↦ paperGaussianDist D 0 s) t =
      -(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * D * t))⁻¹ := by
    have hfun : (fun s : ℝ ↦ paperGaussianDist D 0 s) =
        fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * D * s))⁻¹ := by
      ext s
      rw [paperGaussianDist_def]
      simp
    rw [hfun]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * D * s) (4 * Real.pi * D) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * D * s))⁻¹)
        (-((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) /
          (Real.sqrt (4 * Real.pi * D * t)) ^ 2) t :=
      (hd_lin.sqrt h4.ne').inv hsq
    rw [hd_inv.deriv, Real.sq_sqrt h4.le]
    field_simp [hpi.ne', hD.ne', ht.ne', hsq]
  have hasDeriv_x : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ paperGaussianDist D z t)
      ((-y / (D * t)) * paperGaussianDist D y t) y := by
    intro y
    have hden : 2 * D * t ≠ 0 := by positivity
    have h1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_id y).pow 2).fun_neg
    have hd_arg : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (2 * D * t)) (-y / (D * t)) y := by
      convert h1.div_const (2 * D * t) using 1
      field_simp [hden]
    have hd_exp := (Real.hasDerivAt_exp _).comp y hd_arg
    refine (hd_exp.const_mul (Real.sqrt (4 * Real.pi * D * t))⁻¹).congr_deriv ?_
    rw [paperGaussianDist_def]
    ring
  have hdx1 : deriv (fun y : ℝ ↦ paperGaussianDist D y t) =
      fun y : ℝ ↦ (-y / (D * t)) * paperGaussianDist D y t :=
    funext fun y ↦ (hasDeriv_x y).deriv
  have hdx2 : deriv (deriv (fun y : ℝ ↦ paperGaussianDist D y t)) 0 =
      -(1 / (D * t)) * (Real.sqrt (4 * Real.pi * D * t))⁻¹ := by
    rw [hdx1]
    have hd1 : HasDerivAt (fun y : ℝ ↦ -y / (D * t)) (-1 / (D * t)) 0 :=
      (hasDerivAt_id 0).neg.div_const (D * t)
    have hd2 : HasDerivAt (fun y : ℝ ↦ paperGaussianDist D y t) 0 0 := by
      simpa using hasDeriv_x 0
    have hmul : HasDerivAt (fun y : ℝ ↦ (-y / (D * t)) * paperGaussianDist D y t)
        ((-1 / (D * t)) * paperGaussianDist D 0 t + (-0 / (D * t)) * 0) 0 :=
      hd1.mul hd2
    rw [hmul.deriv, paperGaussianDist_def]
    simp only [neg_zero, zero_div, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.exp_zero, mul_one]
    ring
  rw [hdt, hdx2]
  intro heq
  have hnorm : -(1 / (2 * t)) = -(1 / t) := by
    have hinv_ne : (Real.sqrt (4 * Real.pi * D * t))⁻¹ ≠ 0 := inv_ne_zero hsq
    have h1 : -(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * D * t))⁻¹ =
        -(1 / t) * (Real.sqrt (4 * Real.pi * D * t))⁻¹ := by
      calc -(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * D * t))⁻¹
          = D * (-(1 / (D * t)) * (Real.sqrt (4 * Real.pi * D * t))⁻¹) := heq
        _ = -(1 / t) * (Real.sqrt (4 * Real.pi * D * t))⁻¹ := by
            field_simp [hD.ne', ht.ne']
    exact mul_right_cancel₀ hinv_ne h1
  have htwice : (1 : ℝ) / t = 2 * (1 / (2 * t)) := by ring
  have hpos : 0 < 1 / (2 * t) := by positivity
  linarith

/-! ### Euler Discretization Schemes (`\label{scheme}`, `\label{noneqscheme}`) -/

/-- Canonical symmetric $\alpha$-stable noise distribution
`TauCeti.Probability.stableMeasure α 0 1 0` governing the kick draws $\theta_{i,\alpha}$ in the
Euler discretization (`\label{noneqscheme}`). -/
noncomputable def alphaStableNoiseLaw (α : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure α 0 1 0

/-- Definitional unfolding of `alphaStableNoiseLaw`. -/
lemma alphaStableNoiseLaw_def (α : ℝ) :
    alphaStableNoiseLaw α = TauCeti.Probability.stableMeasure α 0 1 0 := by
  rw [alphaStableNoiseLaw]

/-- For every stability exponent $1 < \alpha \le 2$, `alphaStableNoiseLaw α` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_alphaStableNoiseLaw {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    IsProbabilityMeasure (alphaStableNoiseLaw α) := by
  rw [alphaStableNoiseLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure
    ⟨by linarith, hα2⟩ (by norm_num) 1 0

/-- At $\alpha = 2$, `alphaStableNoiseLaw 2` coincides with the centered Gaussian law
`ProbabilityTheory.gaussianReal 0 2` (recovering Gaussian kicks $\theta_{i,2}$ in
`\label{scheme}`). -/
theorem alphaStableNoiseLaw_two :
    alphaStableNoiseLaw 2 = ProbabilityTheory.gaussianReal 0 2 := by
  rw [alphaStableNoiseLaw_def, TauCeti.Probability.stableMeasure_two (by norm_num)]
  norm_num

/-- Real part of the characteristic function of `alphaStableNoiseLaw α`:
$\mathrm{Re}\,\varphi_{\alpha}(t) = \exp(-|t|^\alpha)$ for $\alpha \in (0, 2]$. -/
theorem charFun_alphaStableNoiseLaw_re {α : ℝ} (hα : α ∈ Ioc 0 2) (t : ℝ) :
    (MeasureTheory.charFun (alphaStableNoiseLaw α) t).re = Real.exp (-|t| ^ α) := by
  rw [alphaStableNoiseLaw_def]
  simpa using TauCeti.Probability.charFun_stableMeasure_zero_skew_zero_location_re hα 1 t

/-- Characteristic-function scaling identity justifying the $(\Delta t)^{1/\alpha}$ Euler kick
exponent (`\label{noneqscheme}`): $n$ independent symmetric $\alpha$-stable increments of scale
$(\Delta t)^{1/\alpha}$ have combined characteristic function $\exp(-n \Delta t\,|t|^\alpha)$. -/
theorem charFun_scaledStableKick_pow {α : ℝ} (hα : α ∈ Ioc 0 2) {dt : ℝ} (hdt : 0 ≤ dt)
    (n : ℕ) (t : ℝ) :
    (MeasureTheory.charFun
      (TauCeti.Probability.stableMeasure α 0
        (Real.toNNReal (dt ^ (1 / α))) 0) t).re ^ n =
      Real.exp (-((n : ℝ) * dt) * |t| ^ α) := by
  rw [TauCeti.Probability.charFun_stableMeasure_zero_skew_zero_location_re hα,
    Real.coe_toNNReal _ (Real.rpow_nonneg hdt _)]
  have hpow : |dt ^ (1 / α) * t| ^ α = dt * |t| ^ α := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hdt _), Real.mul_rpow (Real.rpow_nonneg hdt _)
      (abs_nonneg t), ← Real.rpow_mul hdt, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  rw [hpow, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Gaussian Euler step ($\alpha = 2$) for Eq. (`\label{scheme}`):
$x_{i+1} = x_i + (-F\,\mathrm{sgn}(x_i) + \sigma \theta / \sqrt{\Delta t})\Delta t$. -/
noncomputable def gaussianEulerStep (F σ dt θ x : ℝ) : ℝ :=
  x + (vWellForce F x + σ * (θ / Real.sqrt dt)) * dt

/-- Definitional unfolding of `gaussianEulerStep`. -/
lemma gaussianEulerStep_def (F σ dt θ x : ℝ) :
    gaussianEulerStep F σ dt θ x =
      x + (vWellForce F x + σ * (θ / Real.sqrt dt)) * dt := by
  rw [gaussianEulerStep]

/-- Non-equilibrium $\alpha$-stable Euler step (`\label{noneqscheme}`):
$x_{i+1} = x_i - F\,\mathrm{sgn}(x_i)\Delta t + \sigma \theta (\Delta t)^{1/\alpha}$. -/
noncomputable def nonEqEulerStep (F σ α dt θ x : ℝ) : ℝ :=
  x + vWellForce F x * dt + σ * θ * dt ^ (1 / α)

/-- Definitional unfolding of `nonEqEulerStep`. -/
lemma nonEqEulerStep_def (F σ α dt θ x : ℝ) :
    nonEqEulerStep F σ α dt θ x = x + vWellForce F x * dt + σ * θ * dt ^ (1 / α) := by
  rw [nonEqEulerStep]

/-- At $\alpha = 2$ and $\Delta t \ge 0$, the non-equilibrium Euler step coincides identically with
the Gaussian Euler step (`\label{scheme}` = `\label{noneqscheme}` at $\alpha = 2$). -/
theorem nonEqEulerStep_two_eq_gaussianEulerStep (F σ θ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    nonEqEulerStep F σ 2 dt θ x = gaussianEulerStep F σ dt θ x := by
  rw [nonEqEulerStep_def, gaussianEulerStep_def, ← Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hdt with rfl | hpos
  · simp
  · have hsq : Real.sqrt dt ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hmul : Real.sqrt dt * Real.sqrt dt = dt := Real.mul_self_sqrt hpos.le
    calc x + vWellForce F x * dt + σ * θ * Real.sqrt dt
        = x + vWellForce F x * dt + σ * (θ / Real.sqrt dt) * (Real.sqrt dt * Real.sqrt dt) := by
          field_simp [hsq]
      _ = x + (vWellForce F x + σ * (θ / Real.sqrt dt)) * dt := by rw [hmul]; ring

/-- Trajectory generated by iterating `nonEqEulerStep` on a noise sequence `θ : ℕ → ℝ` starting
from initial state `x₀`. -/
noncomputable def eulerOrbit (F σ α dt : ℝ) (θ : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => nonEqEulerStep F σ α dt (θ n) (eulerOrbit F σ α dt θ x₀ n)

/-- Base value of `eulerOrbit`. -/
@[simp] theorem eulerOrbit_zero (F σ α dt : ℝ) (θ : ℕ → ℝ) (x₀ : ℝ) :
    eulerOrbit F σ α dt θ x₀ 0 = x₀ := by rw [eulerOrbit]

/-- Step recurrence of `eulerOrbit`. -/
@[simp] theorem eulerOrbit_succ (F σ α dt : ℝ) (θ : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    eulerOrbit F σ α dt θ x₀ (n + 1) =
      nonEqEulerStep F σ α dt (θ n) (eulerOrbit F σ α dt θ x₀ n) := by
  rw [eulerOrbit]

/-- Odd spatial reflection symmetry of the V-well restoring force: $F(-x) = -F(x)$. -/
theorem vWellForce_neg (F x : ℝ) : vWellForce F (-x) = -vWellForce F x := by
  rw [vWellForce_def, vWellForce_def, Real.sign_neg]
  ring

/-- Spatial sign-reflection equivariance of `eulerOrbit` (`\label{fig:vgauss}`). -/
theorem eulerOrbit_neg (F σ α dt : ℝ) (θ : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    eulerOrbit F σ α dt (fun i ↦ -θ i) (-x₀) n = -eulerOrbit F σ α dt θ x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerOrbit_succ, eulerOrbit_succ, ih, nonEqEulerStep_def, nonEqEulerStep_def,
      vWellForce_neg]
    ring

/-- Unrolled finite-sum representation of the $n$-step non-equilibrium Euler trajectory. -/
theorem eulerOrbit_eq_sum (F σ α dt : ℝ) (θ : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    eulerOrbit F σ α dt θ x₀ n =
      x₀ + (∑ i ∈ Finset.range n, vWellForce F (eulerOrbit F σ α dt θ x₀ i)) * dt +
        σ * dt ^ (1 / α) * ∑ i ∈ Finset.range n, θ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerOrbit_succ, nonEqEulerStep_def, Finset.sum_range_succ, Finset.sum_range_succ]
    nth_rw 1 [ih]
    ring

/-- Single-step increment bound
$|\Delta x_i| \le |F|\Delta t + |\sigma||\theta_i|(\Delta t)^{1/\alpha}$ for $\Delta t \ge 0$,
formalizing small-timestep accuracy (`\label{scheme}`). -/
theorem abs_nonEqEulerStep_sub_le (F σ α : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (θ x : ℝ) :
    |nonEqEulerStep F σ α dt θ x - x| ≤ |F| * dt + |σ| * |θ| * dt ^ (1 / α) := by
  rw [nonEqEulerStep_def]
  have h1 : x + vWellForce F x * dt + σ * θ * dt ^ (1 / α) - x =
      vWellForce F x * dt + σ * θ * dt ^ (1 / α) := by ring
  rw [h1]
  have hsign : |Real.sign x| ≤ 1 := by
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · simp
    · rw [Real.sign_of_pos hpos]; norm_num
  calc |vWellForce F x * dt + σ * θ * dt ^ (1 / α)|
      ≤ |vWellForce F x * dt| + |σ * θ * dt ^ (1 / α)| := abs_add_le _ _
    _ = |F| * |Real.sign x| * dt + |σ| * |θ| * dt ^ (1 / α) := by
        rw [vWellForce_def, abs_mul, abs_mul, abs_neg, abs_of_nonneg hdt, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hdt _)]
    _ ≤ |F| * 1 * dt + |σ| * |θ| * dt ^ (1 / α) := by gcongr
    _ = |F| * dt + |σ| * |θ| * dt ^ (1 / α) := by ring

/-- Time-reversal anti-symmetry of a deterministic down-slide excursion from kick height
$\lambda > 0$ (`\label{fig:vlevy}`): under $t \mapsto \lambda/F - t$ for $t \ge 0$,
`detVWellSol lam F` reverses into steady linear growth $F t$. -/
theorem detVWellSol_timeReversal {lam F t : ℝ} (hlam : 0 < lam) (hF : 0 < F) (ht0 : 0 ≤ t) :
    detVWellSol lam F (lam / F - t) = F * t := by
  have hrem : 0 ≤ F * t := mul_nonneg hF.le ht0
  have hcalc : |lam| - F * (lam / F - t) = F * t := by
    rw [abs_of_pos hlam]
    field_simp [hF.ne']
    ring
  rw [detVWellSol_def, Real.sign_of_pos hlam, one_mul, hcalc, max_eq_left hrem]

/-- Forward-backward step asymmetry ratio $r = (N_f - N_b) / (N_f + N_b)$ used to extract the
stability factor $\alpha$ from simulated Euler trajectories (Section 4). -/
noncomputable def stepAsymmetryRatio (Nf Nb : ℕ) : ℝ :=
  ((Nf : ℝ) - (Nb : ℝ)) / ((Nf : ℝ) + (Nb : ℝ))

/-- Definitional unfolding of `stepAsymmetryRatio`. -/
lemma stepAsymmetryRatio_def (Nf Nb : ℕ) :
    stepAsymmetryRatio Nf Nb = ((Nf : ℝ) - (Nb : ℝ)) / ((Nf : ℝ) + (Nb : ℝ)) := by
  rw [stepAsymmetryRatio]

/-- For any positive total step count $N_f + N_b > 0$, the step asymmetry ratio satisfies
$|r| \le 1$. -/
theorem abs_stepAsymmetryRatio_le_one {Nf Nb : ℕ} (hpos : 0 < Nf + Nb) :
    |stepAsymmetryRatio Nf Nb| ≤ 1 := by
  have hden : (0 : ℝ) < (Nf : ℝ) + (Nb : ℝ) := by exact_mod_cast hpos
  rw [stepAsymmetryRatio_def, abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ Nf by positivity, show (0 : ℝ) ≤ Nb by positivity]

/-- Swapping forward and backward step counts negates `stepAsymmetryRatio`. -/
theorem stepAsymmetryRatio_swap (Nf Nb : ℕ) :
    stepAsymmetryRatio Nb Nf = -stepAsymmetryRatio Nf Nb := by
  rw [stepAsymmetryRatio_def, stepAsymmetryRatio_def]
  ring

/-- For $N_f + N_b > 0$, time-reversal symmetry $r = 0$ holds if and only if $N_f = N_b$. -/
theorem stepAsymmetryRatio_eq_zero_iff {Nf Nb : ℕ} (hpos : 0 < Nf + Nb) :
    stepAsymmetryRatio Nf Nb = 0 ↔ Nf = Nb := by
  have hden : (Nf : ℝ) + (Nb : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Nf : ℝ) + (Nb : ℝ) := by exact_mod_cast hpos
    exact this.ne'
  rw [stepAsymmetryRatio_def, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, Nat.cast_inj]

end Papers.arxiv_2406_16117

end
