module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v3), https://arxiv.org/abs/2408.08625v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

/-!
# Variational Derivation of Geometrical Green-Naghdi Channel Models

Small-scale transverse bathymetric effects, non-hydrostatic pressure expansion, and Lagrangian
potentials for symmetric, quasi-symmetric, and wide prismatic channels in `arXiv:2408.08625v3`
(*A geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels*, Sergey
Gavrilyuk and Mario Ricchiuto), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.materialDeriv1D_invDepth_eq`,
  `Papers.arxiv_2408_08625.transverseDischarge_eq_bathySigma_mul`,
  `Papers.arxiv_2408_08625.transverseVelApprox`,
  `Papers.arxiv_2408_08625.materialDeriv1D_transverseVelApprox`: leading-order transverse
  discharge, velocity approximation, and longitudinal material derivative.
* `Papers.arxiv_2408_08625.hydrodynamicM`,
  `Papers.arxiv_2408_08625.transverseAvg_depth_sq_expansion`: non-hydrostatic pressure profile
  $M$ and transverse mean-square depth expansion $\overline{h^2}$.
* `Papers.arxiv_2408_08625.symmetricKernelN`, `Papers.arxiv_2408_08625.symmetricLagrangianL`,
  `Papers.arxiv_2408_08625.transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary`,
  `Papers.arxiv_2408_08625.hydrodynamicM_avg_eq_neg_variationalDeriv_of_zero_avgS`,
  `Papers.arxiv_2408_08625.quasiSymmetric_hydrodynamicM_avg_isBigO`: symmetric and
  quasi-symmetric variational structure.
* `Papers.arxiv_2408_08625.wideChannelM0`,
  `Papers.arxiv_2408_08625.transverseAvg_deriv_bathySigma_mul_wideChannelM0`,
  `Papers.arxiv_2408_08625.simplifiedLagrangianL`,
  `Papers.arxiv_2408_08625.wideChannel_variational_remainder_bound`,
  `Papers.arxiv_2408_08625.wideChannel_hydrodynamicM_avg_isBigO`: wide-channel reduction
  $\overline{\sigma' M_0} = -\chi \ddot{\tau}$ and simplified Lagrangian structure.

## Source correspondence

* Section 2.1–2.2, lines 302–403: `materialDeriv1D_invDepth_eq`,
  `partialX_eq_mul_materialDeriv1D_invDepth`, `transverseDischarge_eq_bathySigma_mul`,
  `transverseDischarge_endpoints_eq_zero`, `transverseVelApprox`,
  `one_sub_inv_mul_deriv_bathySigma_pos`, `transverseVelApprox_eq_discharge_div_depth`,
  `materialDeriv1D_transverseVelApprox`, `hydrodynamicM`,
  `hydrodynamicM_eq_integral_materialDeriv_add_half_sq`, `transverseAvg_depth_sq_expansion`.
* Section 2.2 Proposition 1 (`\label{prop1}`, lines 409–435) and Appendix B (`\label{app.prop1}`,
  lines 1819–1856): `symmetricKernelN`, `symmetricLagrangianL`,
  `hasDerivAt_symmetricKernelN_tau`, `hasDerivAt_symmetricKernelN_dτ`,
  `hydrodynamicM_mul_deriv_bathySigma_pointwise`,
  `transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary`,
  `hydrodynamicM_avg_eq_neg_variationalDeriv_of_zero_avgS`,
  `hydrodynamicM_avg_eq_neg_variationalDeriv_of_symmetric`,
  `quasiSymmetric_hydrodynamicM_avg_isBigO`.
* Section 2.2 Proposition 2 (`\label{prop2}`, lines 441–503): `wideChannelM0`, `wideChannelM0_eq`,
  `transverseAvg_deriv_bathySigma_mul_wideChannelM0`, `simplifiedLagrangianL`,
  `neg_variationalDerivTau_simplifiedLagrangianL`, `wideChannel_variational_remainder_bound`,
  `wideChannel_hydrodynamicM_avg_isBigO`.

## Formalization Notes

* In Appendix B (`\label{app.prop1}`, line 1842 of `arXiv:2408.08625v3`), averaging
  $M \sigma' = -(\partial_\tau N - D_t \partial_{\dot{\tau}} N) \sigma' + \partial_y (\sigma
  \partial_\tau N)$ across $[0, l]$ via $\overline{f} = l^{-1} \int_0^l f(y)\,dy$ introduces a
  factor $l^{-1}$ before $[\sigma(y) \partial_\tau N]_0^l = \overline{S} \partial_\tau N(l)$,
  omitted in the printed display (Proposition 1 is unaffected since $\overline{S} = 0$ when
  symmetric and $l^{-1} \mathcal{O}(\varepsilon^\beta) = \mathcal{O}(\varepsilon^\beta)$ for
  fixed $l > 0$). `appendix_b_boundary_factor_counterexample` proves a smooth positive-depth
  counterexample on $[0, 2]$, and
  `transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary` proves the exact identity.
-/

public section

namespace Papers.arxiv_2408_08625

open MeasureTheory Set Filter Asymptotics

private theorem continuous_bathySigma {l : ℝ} {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (bathySigma l b) := by
  rw [bathySigma_def]; exact continuous_const.sub (continuous_bathyPrimitiveS hb)

private theorem continuous_deriv_bathySigma {l : ℝ} {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (deriv (bathySigma l b)) := by
  rw [show deriv (bathySigma l b) = fun s ↦ b s - transverseAvg l b from
    funext (deriv_bathySigma hb)]
  exact hb.sub continuous_const

/-! ### 1. Leading-Order Transverse Discharge and Velocity -/

/-- Under 1D section-averaged mass conservation
$\overline{h}_t + (\overline{h} \overline{u})_x = 0$ with $\overline{h}(t, x) \neq 0$, inverse
depth $\tau = \overline{h}^{-1}$ satisfies $\dot{\tau} = \tau \partial_x \overline{u}$. -/
theorem materialDeriv1D_invDepth_eq {hbar ubar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh_ne : hbar t x ≠ 0) (hh_t : DifferentiableAt ℝ (fun s ↦ hbar s x) t)
    (hh_x : DifferentiableAt ℝ (fun ξ ↦ hbar t ξ) x)
    (hu_x : DifferentiableAt ℝ (fun ξ ↦ ubar t ξ) x)
    (hmass : partialT hbar t x + partialX (fun s ξ ↦ hbar s ξ * ubar s ξ) t x = 0) :
    materialDeriv1D ubar (invDepth hbar) t x = invDepth hbar t x * partialX ubar t x := by
  have hprod : partialX (fun s ξ ↦ hbar s ξ * ubar s ξ) t x =
      partialX hbar t x * ubar t x + hbar t x * partialX ubar t x := by
    rw [partialX_apply, partialX_apply, partialX_apply]
    exact (hh_x.hasDerivAt.mul hu_x.hasDerivAt).deriv
  have hinv_t : partialT (invDepth hbar) t x = -partialT hbar t x / (hbar t x) ^ 2 := by
    rw [partialT_apply, partialT_apply, invDepth_def]; exact (hh_t.hasDerivAt.inv hh_ne).deriv
  have hinv_x : partialX (invDepth hbar) t x = -partialX hbar t x / (hbar t x) ^ 2 := by
    rw [partialX_apply, partialX_apply, invDepth_def]; exact (hh_x.hasDerivAt.inv hh_ne).deriv
  rw [materialDeriv1D_apply, hinv_t, hinv_x, invDepth_apply]; rw [hprod] at hmass
  field_simp [hh_ne]; linarith

/-- Velocity-gradient form $\partial_x \overline{u} = \overline{h} \dot{\tau}$ of 1D mass
conservation. -/
theorem partialX_eq_mul_materialDeriv1D_invDepth {hbar ubar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh_ne : hbar t x ≠ 0) (hh_t : DifferentiableAt ℝ (fun s ↦ hbar s x) t)
    (hh_x : DifferentiableAt ℝ (fun ξ ↦ hbar t ξ) x)
    (hu_x : DifferentiableAt ℝ (fun ξ ↦ ubar t ξ) x)
    (hmass : partialT hbar t x + partialX (fun s ξ ↦ hbar s ξ * ubar s ξ) t x = 0) :
    partialX ubar t x = hbar t x * materialDeriv1D ubar (invDepth hbar) t x := by
  rw [materialDeriv1D_invDepth_eq hh_ne hh_t hh_x hu_x hmass, invDepth_apply, ← mul_assoc,
    mul_inv_cancel₀ hh_ne, one_mul]

/-- If $q_y'(y) = -(\overline{b} - b(y)) u_x$ across $[0, l]$ and $\overline{q_y} = 0$, then
$q_y(y) = \sigma(y) u_x$ for every $y \in [0, l]$. -/
theorem transverseDischarge_eq_bathySigma_mul {l ux : ℝ} {b q_y : ℝ → ℝ}
    (hl : 0 < l) (hb : Continuous b)
    (hq : ∀ y ∈ Icc 0 l, HasDerivAt q_y (-(transverseAvg l b - b y) * ux) y)
    (havg : transverseAvg l q_y = 0) {y : ℝ} (hy : y ∈ Icc 0 l) :
    q_y y = bathySigma l b y * ux := by
  have hconst_on : ∀ z ∈ Icc 0 l, q_y z = q_y 0 - ux * bathyPrimitiveS l b z := fun z hz ↦ by
    have hg : ∀ s ∈ uIcc 0 z, HasDerivAt (fun s ↦ q_y s + ux * bathyPrimitiveS l b s) 0 s := by
      intro s hs; rw [uIcc_of_le hz.1] at hs
      convert (hq s ⟨hs.1, hs.2.trans hz.2⟩).add
        ((hasDerivAt_bathyPrimitiveS (l := l) hb s).const_mul ux) using 1; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hg intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, bathyPrimitiveS_zero, mul_zero, add_zero] at hint
    linarith
  have hS_int := (continuous_bathyPrimitiveS (l := l) hb).intervalIntegrable (μ := volume) 0 l
  have havg' : transverseAvg l (fun z ↦ q_y 0 - ux * bathyPrimitiveS l b z) = 0 := by
    rw [transverseAvg_def, ← intervalIntegral.integral_congr fun z hz ↦
      hconst_on z (by rwa [uIcc_of_le hl.le] at hz), ← transverseAvg_def, havg]
  rw [transverseAvg_sub intervalIntegrable_const (hS_int.const_mul ux),
    transverseAvg_const hl.ne', transverseAvg_smul] at havg'
  rw [hconst_on y hy, show q_y 0 = ux * transverseAvg l (bathyPrimitiveS l b) by linarith,
    bathySigma_apply]; ring

/-- When $\overline{S} = 0$, a zero-mean transverse discharge satisfying
$q_y'(y) = -(\overline{b} - b(y)) u_x$ vanishes at $y = 0$ and $y = l$. -/
theorem transverseDischarge_endpoints_eq_zero {l ux : ℝ} {b q_y : ℝ → ℝ}
    (hl : 0 < l) (hb : Continuous b)
    (hq : ∀ y ∈ Icc 0 l, HasDerivAt q_y (-(transverseAvg l b - b y) * ux) y)
    (havg : transverseAvg l q_y = 0) (hSbar : transverseAvg l (bathyPrimitiveS l b) = 0) :
    q_y 0 = 0 ∧ q_y l = 0 := by
  have h0 := transverseDischarge_eq_bathySigma_mul hl hb hq havg ⟨le_rfl, hl.le⟩
  have hl' := transverseDischarge_eq_bathySigma_mul hl hb hq havg ⟨hl.le, le_rfl⟩
  rw [bathySigma_zero, hSbar, zero_mul] at h0
  rw [bathySigma_self hl.ne' (hb.intervalIntegrable 0 l), hSbar, zero_mul] at hl'
  exact ⟨h0, hl'⟩

/-- Leading-order transverse velocity approximation
$v(t, x, y) = \frac{\sigma(y) \dot{\tau}}{1 - \tau \sigma'(y)}$. -/
noncomputable def transverseVelApprox (l : ℝ) (b : ℝ → ℝ) (τ dτ y : ℝ) : ℝ :=
  bathySigma l b y * dτ / (1 - τ * deriv (bathySigma l b) y)

theorem transverseVelApprox_def (l : ℝ) (b : ℝ → ℝ) :
    transverseVelApprox l b =
      fun τ dτ y ↦ bathySigma l b y * dτ / (1 - τ * deriv (bathySigma l b) y) := by rfl

@[simp]
theorem transverseVelApprox_apply (l : ℝ) (b : ℝ → ℝ) (τ dτ y : ℝ) :
    transverseVelApprox l b τ dτ y =
      bathySigma l b y * dτ / (1 - τ * deriv (bathySigma l b) y) := by rfl

/-- Strict positivity of $1 - \overline{h}^{-1} \sigma'(y)$ whenever $\overline{h} > 0$ and
$b(y) - \overline{b} < \overline{h}$. -/
theorem one_sub_inv_mul_deriv_bathySigma_pos {l hbar y : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hhbar : 0 < hbar) (hb_lt : b y - transverseAvg l b < hbar) :
    0 < 1 - hbar⁻¹ * deriv (bathySigma l b) y := by
  rw [deriv_bathySigma hb y]
  linarith [(inv_mul_lt_iff₀ hhbar).mpr (by linarith : b y - transverseAvg l b < hbar * 1)]

/-- Equivalence between $\frac{\sigma(y) \dot{\tau}}{1 - \tau \sigma'(y)}$ and
$\frac{(\overline{S} - S(y)) u_x}{\overline{h} + S'(y)}$ when $\tau = \overline{h}^{-1}$ and
$\dot{\tau} = \tau u_x$. -/
theorem transverseVelApprox_eq_discharge_div_depth {l hbar ux y : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hhbar : hbar ≠ 0) (hdepth : hbar + (transverseAvg l b - b y) ≠ 0) :
    transverseVelApprox l b hbar⁻¹ (hbar⁻¹ * ux) y =
      (transverseAvg l (bathyPrimitiveS l b) - bathyPrimitiveS l b y) * ux /
        (hbar + deriv (bathyPrimitiveS l b) y) := by
  rw [transverseVelApprox_apply, bathySigma_apply, deriv_bathySigma hb y,
    (hasDerivAt_bathyPrimitiveS hb y).deriv]
  have hden1 : 1 - hbar⁻¹ * (b y - transverseAvg l b) ≠ 0 := fun h0 ↦ hdepth (by
    have hm : hbar * (1 - hbar⁻¹ * (b y - transverseAvg l b)) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hhbar, one_mul] at hm; linarith)
  rw [div_eq_div_iff hden1 hdepth]; field_simp [hhbar]; ring

/-- Longitudinal material derivative of the leading-order transverse velocity:
$\dot{v} = \frac{\sigma(y) \ddot{\tau}}{1 - \tau \sigma'(y)}
+ \frac{\sigma(y) \sigma'(y) \dot{\tau}^2}{(1 - \tau \sigma'(y))^2}$. -/
theorem materialDeriv1D_transverseVelApprox {l y : ℝ} {b : ℝ → ℝ} {u τ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hden : 1 - τ t x * deriv (bathySigma l b) y ≠ 0) :
    materialDeriv1D u
        (fun s ξ ↦ transverseVelApprox l b (τ s ξ) (materialDeriv1D u τ s ξ) y) t x =
      bathySigma l b y * materialDeriv1D u (materialDeriv1D u τ) t x /
          (1 - τ t x * deriv (bathySigma l b) y) +
        bathySigma l b y * deriv (bathySigma l b) y * (materialDeriv1D u τ t x) ^ 2 /
          (1 - τ t x * deriv (bathySigma l b) y) ^ 2 := by
  set σy := bathySigma l b y; set σ'y := deriv (bathySigma l b) y
  set dτ := materialDeriv1D u τ
  have hvt : deriv (fun s ↦ transverseVelApprox l b (τ s x) (dτ s x) y) t =
      (σy * deriv (fun s ↦ dτ s x) t * (1 - τ t x * σ'y) -
        σy * dτ t x * (0 - deriv (fun s ↦ τ s x) t * σ'y)) / (1 - τ t x * σ'y) ^ 2 :=
    ((hdτ_t.hasDerivAt.const_mul σy).fun_div
      ((hasDerivAt_const t (1 : ℝ)).sub (hτ_t.hasDerivAt.mul_const σ'y)) hden).deriv
  have hvx : deriv (fun ξ ↦ transverseVelApprox l b (τ t ξ) (dτ t ξ) y) x =
      (σy * deriv (fun ξ ↦ dτ t ξ) x * (1 - τ t x * σ'y) -
        σy * dτ t x * (0 - deriv (fun ξ ↦ τ t ξ) x * σ'y)) / (1 - τ t x * σ'y) ^ 2 :=
    ((hdτ_x.hasDerivAt.const_mul σy).fun_div
      ((hasDerivAt_const x (1 : ℝ)).sub (hτ_x.hasDerivAt.mul_const σ'y)) hden).deriv
  have hdτ_eq : dτ t x = deriv (fun s ↦ τ s x) t + u t x * deriv (fun ξ ↦ τ t ξ) x := by
    dsimp [dτ]; rw [materialDeriv1D_apply, partialT_apply, partialX_apply]
  rw [materialDeriv1D_apply, partialT_apply, partialX_apply, hvt, hvx,
    materialDeriv1D_apply u dτ, partialT_apply, partialX_apply]
  field_simp [hden]; rw [hdτ_eq]; ring

/-! ### 2. Hydrodynamic Pressure Function $M$ and Mean-Square Depth Expansion -/

/-- Non-hydrostatic pressure profile
$M(\tau, \dot{\tau}, \ddot{\tau}, y) = \int_0^y \left(
\frac{\sigma(s)\ddot{\tau}}{1 - \tau\sigma'(s)}
+ \frac{\sigma(s)\sigma'(s)\dot{\tau}^2}{(1 - \tau\sigma'(s))^2}\right)ds
+ \frac{\sigma(y)^2 \dot{\tau}^2}{2(1 - \tau\sigma'(y))^2}$. -/
noncomputable def hydrodynamicM (l : ℝ) (b : ℝ → ℝ) (τ dτ ddτ y : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..y,
    (bathySigma l b s * ddτ / (1 - τ * deriv (bathySigma l b) s) +
      bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2 /
        (1 - τ * deriv (bathySigma l b) s) ^ 2)) +
    (bathySigma l b y) ^ 2 * dτ ^ 2 / (2 * (1 - τ * deriv (bathySigma l b) y) ^ 2)

theorem hydrodynamicM_def (l : ℝ) (b : ℝ → ℝ) :
    hydrodynamicM l b = fun τ dτ ddτ y ↦
      (∫ s in (0 : ℝ)..y,
        (bathySigma l b s * ddτ / (1 - τ * deriv (bathySigma l b) s) +
          bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2 /
            (1 - τ * deriv (bathySigma l b) s) ^ 2)) +
        (bathySigma l b y) ^ 2 * dτ ^ 2 / (2 * (1 - τ * deriv (bathySigma l b) y) ^ 2) := by rfl

@[simp]
theorem hydrodynamicM_apply (l : ℝ) (b : ℝ → ℝ) (τ dτ ddτ y : ℝ) :
    hydrodynamicM l b τ dτ ddτ y =
      (∫ s in (0 : ℝ)..y,
        (bathySigma l b s * ddτ / (1 - τ * deriv (bathySigma l b) s) +
          bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2 /
            (1 - τ * deriv (bathySigma l b) s) ^ 2)) +
        (bathySigma l b y) ^ 2 * dτ ^ 2 / (2 * (1 - τ * deriv (bathySigma l b) y) ^ 2) := by rfl

/-- Representation $M(t, x, y) = \int_0^y \dot{v}(t, x, s)\,ds + \frac{1}{2} v(t, x, y)^2$. -/
theorem hydrodynamicM_eq_integral_materialDeriv_add_half_sq {l y : ℝ} {b : ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hden : ∀ s ∈ uIcc 0 y, 1 - τ t x * deriv (bathySigma l b) s ≠ 0) :
    hydrodynamicM l b (τ t x) (materialDeriv1D u τ t x)
        (materialDeriv1D u (materialDeriv1D u τ) t x) y =
      (∫ s in (0 : ℝ)..y, materialDeriv1D u
        (fun r ξ ↦ transverseVelApprox l b (τ r ξ) (materialDeriv1D u τ r ξ) s) t x) +
        (transverseVelApprox l b (τ t x) (materialDeriv1D u τ t x) y) ^ 2 / 2 := by
  rw [hydrodynamicM_apply, transverseVelApprox_apply]
  refine congrArg₂ (· + ·) (intervalIntegral.integral_congr fun s hs ↦
    (materialDeriv1D_transverseVelApprox hτ_t hτ_x hdτ_t hdτ_x (hden s hs)).symm) ?_
  have hne := hden y right_mem_uIcc; field_simp [hne]

/-- Exact transverse average of $h^2$ for
$h(y) = \overline{h} - \sigma'(y) - \varepsilon^2 (M(y) - \overline{M})$. -/
theorem transverseAvg_depth_sq_expansion {l hbar ε : ℝ} {b M : ℝ → ℝ}
    (hl : 0 < l) (hb : Continuous b) (hM : IntervalIntegrable M volume 0 l)
    (hM2 : IntervalIntegrable (fun y ↦ (M y) ^ 2) volume 0 l) :
    transverseAvg l
        (fun y ↦ (hbar - deriv (bathySigma l b) y - ε ^ 2 * (M y - transverseAvg l M)) ^ 2) =
      hbar ^ 2 + transverseAvg l (fun y ↦ (deriv (bathySigma l b) y) ^ 2) +
        2 * ε ^ 2 * transverseAvg l (fun y ↦ M y * deriv (bathySigma l b) y) +
        ε ^ 4 * transverseAvg l (fun y ↦ (M y - transverseAvg l M) ^ 2) := by
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  have hσ'_int := hσ'_cont.intervalIntegrable (μ := volume) 0 l
  have hσ'2_int := (hσ'_cont.fun_pow 2).intervalIntegrable (μ := volume) 0 l
  have hMσ'_int := hM.mul_continuousOn hσ'_cont.continuousOn
  have hMc_int := hM.sub (intervalIntegrable_const (c := transverseAvg l M))
  have hMc2_int : IntervalIntegrable (fun y ↦ (M y - transverseAvg l M) ^ 2) volume 0 l := by
    rw [show (fun y ↦ (M y - transverseAvg l M) ^ 2) = fun y ↦
      (M y) ^ 2 - 2 * transverseAvg l M * M y + (transverseAvg l M) ^ 2 by ext y; ring]
    exact (hM2.sub (hM.const_mul _)).add intervalIntegrable_const
  have hexp :
      (fun y ↦ (hbar - deriv (bathySigma l b) y - ε ^ 2 * (M y - transverseAvg l M)) ^ 2) =
        fun y ↦ (((hbar ^ 2 + (deriv (bathySigma l b) y) ^ 2) +
          2 * ε ^ 2 * (M y * deriv (bathySigma l b) y) +
          ε ^ 4 * (M y - transverseAvg l M) ^ 2) -
          (2 * hbar + 2 * ε ^ 2 * transverseAvg l M) * deriv (bathySigma l b) y) -
          2 * ε ^ 2 * hbar * (M y - transverseAvg l M) := by ext y; ring
  have hc0 : IntervalIntegrable (fun _ ↦ hbar ^ 2) volume 0 l := intervalIntegrable_const
  have hcore := ((hc0.add hσ'2_int).add (hMσ'_int.const_mul (2 * ε ^ 2))).add
    (hMc2_int.const_mul (ε ^ 4))
  rw [hexp, transverseAvg_sub (hcore.sub (hσ'_int.const_mul _)) (hMc_int.const_mul _),
    transverseAvg_sub hcore (hσ'_int.const_mul _), transverseAvg_smul, transverseAvg_smul,
    transverseAvg_deriv_bathySigma hl.ne' hb, transverseAvg_sub_self hl.ne' hM,
    mul_zero, mul_zero, sub_zero, sub_zero,
    transverseAvg_add ((hc0.add hσ'2_int).add (hMσ'_int.const_mul _)) (hMc2_int.const_mul _),
    transverseAvg_add (hc0.add hσ'2_int) (hMσ'_int.const_mul _),
    transverseAvg_add hc0 hσ'2_int, transverseAvg_const hl.ne', transverseAvg_smul,
    transverseAvg_smul]

/-! ### 3. Symmetric and Quasi-Symmetric Variational Structure -/

/-- Variational kernel
$N(\tau, \dot{\tau}, y) = \frac{\dot{\tau}^2}{2} \int_0^y
\frac{\sigma(s)}{1 - \tau\sigma'(s)}\,ds$ for symmetric and quasi-symmetric channels. -/
noncomputable def symmetricKernelN (l : ℝ) (b : ℝ → ℝ) (τ dτ y : ℝ) : ℝ :=
  dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - τ * deriv (bathySigma l b) s)

theorem symmetricKernelN_def (l : ℝ) (b : ℝ → ℝ) :
    symmetricKernelN l b = fun τ dτ y ↦
      dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - τ * deriv (bathySigma l b) s) := by
  rfl

@[simp]
theorem symmetricKernelN_apply (l : ℝ) (b : ℝ → ℝ) (τ dτ y : ℝ) :
    symmetricKernelN l b τ dτ y =
      dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - τ * deriv (bathySigma l b) s) := by
  rfl

/-- Symmetric geometrical Green-Naghdi Lagrangian potential
$\mathcal{L}(\tau, \dot{\tau}) = \overline{N(\tau, \dot{\tau}, \cdot) \sigma'}$. -/
noncomputable def symmetricLagrangianL (l : ℝ) (b : ℝ → ℝ) (τ dτ : ℝ) : ℝ :=
  transverseAvg l (fun y ↦ symmetricKernelN l b τ dτ y * deriv (bathySigma l b) y)

theorem symmetricLagrangianL_def (l : ℝ) (b : ℝ → ℝ) :
    symmetricLagrangianL l b = fun τ dτ ↦
      transverseAvg l (fun y ↦ symmetricKernelN l b τ dτ y * deriv (bathySigma l b) y) := by rfl

@[simp]
theorem symmetricLagrangianL_apply (l : ℝ) (b : ℝ → ℝ) (τ dτ : ℝ) :
    symmetricLagrangianL l b τ dτ =
      transverseAvg l (fun y ↦ symmetricKernelN l b τ dτ y * deriv (bathySigma l b) y) := by rfl

private theorem exists_uniform_denom_lower_bound {l τ₀ a c : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hden : ∀ s ∈ uIcc a c, 1 - τ₀ * (b s - transverseAvg l b) ≠ 0) :
    ∃ δ > 0, ∃ m > 0, ∀ r ∈ Icc (τ₀ - δ) (τ₀ + δ), ∀ s ∈ uIcc a c,
      m ≤ |1 - r * deriv (bathySigma l b) s| := by
  have hg_cont := continuous_deriv_bathySigma (l := l) hb
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (continuous_const.fun_sub (continuous_const.fun_mul hg_cont)).abs.continuousOn
  set m₀ := |1 - τ₀ * deriv (bathySigma l b) s₀|
  have hm₀ : 0 < m₀ := abs_pos.mpr (by simpa [deriv_bathySigma hb s₀] using hden s₀ hs₀)
  obtain ⟨s₁, _, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hg_cont.abs.continuousOn
  set M := max (|deriv (bathySigma l b) s₁|) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨m₀ / (2 * M), by positivity, m₀ / 2, by positivity, fun r hr s hs ↦ ?_⟩
  have hr_abs : |r - τ₀| ≤ m₀ / (2 * M) :=
    abs_sub_le_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hg_le : |deriv (bathySigma l b) s| ≤ M :=
    (hmax hs).trans (le_max_left (|deriv (bathySigma l b) s₁|) 1)
  have hdiff : |(1 - τ₀ * deriv (bathySigma l b) s) - (1 - r * deriv (bathySigma l b) s)| ≤
      m₀ / 2 := by
    rw [show (1 - τ₀ * deriv (bathySigma l b) s) - (1 - r * deriv (bathySigma l b) s) =
      (r - τ₀) * deriv (bathySigma l b) s by ring, abs_mul]
    exact (mul_le_mul hr_abs hg_le (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
  have hlow_s : m₀ ≤ |1 - τ₀ * deriv (bathySigma l b) s| := hmin hs
  linarith [hlow_s,
    abs_sub_abs_le_abs_sub (1 - τ₀ * deriv (bathySigma l b) s) (1 - r * deriv (bathySigma l b) s)]

private theorem hasDerivAt_parametric_uIcc (F F' : ℝ → ℝ → ℝ) {τ₀ δ C a c : ℝ} (hδ : 0 < δ)
    (hcontF : ∀ r ∈ Icc (τ₀ - δ) (τ₀ + δ), ContinuousOn (F r) (uIcc a c))
    (hcontF' : ContinuousOn (F' τ₀) (uIcc a c))
    (hbnd : ∀ r ∈ Icc (τ₀ - δ) (τ₀ + δ), ∀ s ∈ uIcc a c, |F' r s| ≤ C)
    (hdiff : ∀ r ∈ Icc (τ₀ - δ) (τ₀ + δ), ∀ s ∈ uIcc a c, HasDerivAt (fun z ↦ F z s) (F' r s) r) :
    HasDerivAt (fun r ↦ ∫ s in a..c, F r s) (∫ s in a..c, F' τ₀ s) τ₀ := by
  have hU : Icc (τ₀ - δ) (τ₀ + δ) ∈ nhds τ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ r in nhds τ₀, AEStronglyMeasurable (F r) (volume.restrict (uIoc a c)) := by
    filter_upwards [hU] with r hr
    exact ((hcontF r hr).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas
    ((hcontF τ₀ ⟨by linarith, by linarith⟩).intervalIntegrable (μ := volume))
    ((hcontF'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s hs r hr ↦ by
      rw [Real.norm_eq_abs]; exact hbnd r hr s (uIoc_subset_uIcc hs))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs r hr ↦ hdiff r hr s (uIoc_subset_uIcc hs))).2

private theorem continuousOn_sigma_div {l r : ℝ} {b : ℝ → ℝ} {S : Set ℝ} (hb : Continuous b)
    (hne : ∀ s ∈ S, 1 - r * deriv (bathySigma l b) s ≠ 0) :
    ContinuousOn (fun s ↦ bathySigma l b s / (1 - r * deriv (bathySigma l b) s)) S :=
  (continuous_bathySigma hb).continuousOn.div
    (continuous_const.fun_sub
      (continuous_const.fun_mul (continuous_deriv_bathySigma hb))).continuousOn hne

private theorem continuousOn_sigma_mul_div_sq {l r : ℝ} {b : ℝ → ℝ} {S : Set ℝ}
    (hb : Continuous b) (hne : ∀ s ∈ S, 1 - r * deriv (bathySigma l b) s ≠ 0) :
    ContinuousOn (fun s ↦ bathySigma l b s * deriv (bathySigma l b) s /
      (1 - r * deriv (bathySigma l b) s) ^ 2) S :=
  ((continuous_bathySigma hb).fun_mul (continuous_deriv_bathySigma hb)).continuousOn.div
    ((continuous_const.fun_sub
      (continuous_const.fun_mul (continuous_deriv_bathySigma hb))).fun_pow 2).continuousOn
    fun s hs ↦ pow_ne_zero 2 (hne s hs)

private theorem hasDerivAt_integral_bathySigma_div {l τ₀ y : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hden : ∀ s ∈ uIcc 0 y, 1 - τ₀ * (b s - transverseAvg l b) ≠ 0) :
    HasDerivAt
      (fun r ↦ ∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - r * deriv (bathySigma l b) s))
      (∫ s in (0 : ℝ)..y,
        bathySigma l b s * deriv (bathySigma l b) s / (1 - τ₀ * deriv (bathySigma l b) s) ^ 2)
      τ₀ := by
  obtain ⟨δ, hδ, m, hm, hlow⟩ := exists_uniform_denom_lower_bound hb hden
  obtain ⟨ym, _, hmax⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := (0 : ℝ)) (b := y))
    ((continuous_bathySigma (l := l) hb).fun_mul
      (continuous_deriv_bathySigma hb)).abs.continuousOn
  refine hasDerivAt_parametric_uIcc
    (fun r s ↦ bathySigma l b s / (1 - r * deriv (bathySigma l b) s))
    (fun r s ↦ bathySigma l b s * deriv (bathySigma l b) s /
      (1 - r * deriv (bathySigma l b) s) ^ 2)
    (C := |bathySigma l b ym * deriv (bathySigma l b) ym| / m ^ 2) hδ
    (fun r hr ↦ continuousOn_sigma_div hb fun s hs ↦
      abs_pos.mp (lt_of_lt_of_le hm (hlow r hr s hs)))
    (continuousOn_sigma_mul_div_sq hb fun s hs ↦
      abs_pos.mp (lt_of_lt_of_le hm (hlow τ₀ ⟨by linarith, by linarith⟩ s hs)))
    (fun r hr s hs ↦ by
      rw [abs_div, abs_pow]
      exact div_le_div₀ (abs_nonneg _) (hmax hs) (pow_pos hm 2)
        (pow_le_pow_left₀ hm.le (hlow r hr s hs) 2))
    (fun r hr s hs ↦ ?_)
  have hne : 1 - r * deriv (bathySigma l b) s ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hm (hlow r hr s hs))
  convert (hasDerivAt_const r (bathySigma l b s)).fun_div
    ((hasDerivAt_const r (1 : ℝ)).fun_sub
      ((hasDerivAt_id' r).mul_const (deriv (bathySigma l b) s))) hne using 1; ring

private theorem variationalDerivTau_quad_mul {f : ℝ → ℝ} {f' : ℝ} {u τ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : HasDerivAt f f' (τ t x))
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x) :
    variationalDerivTau (fun r w ↦ w ^ 2 / 2 * f r) u τ t x =
      -(materialDeriv1D u (materialDeriv1D u τ) t x * f (τ t x) +
        (materialDeriv1D u τ t x) ^ 2 / 2 * f') := by
  set dτ := materialDeriv1D u τ
  have hp_tau : lagrangianPartialTau (fun r w ↦ w ^ 2 / 2 * f r) (τ t x) (dτ t x) =
      (dτ t x) ^ 2 / 2 * f' := by
    rw [lagrangianPartialTau_apply]; exact (hf.const_mul ((dτ t x) ^ 2 / 2)).deriv
  have hp_dtau : (fun s ξ ↦
      lagrangianPartialDotTau (fun r w ↦ w ^ 2 / 2 * f r) (τ s ξ) (dτ s ξ)) =
      fun s ξ ↦ dτ s ξ * f (τ s ξ) := funext₂ fun s ξ ↦ by
    rw [lagrangianPartialDotTau_apply]; refine HasDerivAt.deriv ?_
    convert (((hasDerivAt_pow 2 (dτ s ξ)).div_const 2).mul_const (f (τ s ξ))) using 1; ring
  have hft : HasDerivAt (fun s ↦ f (τ s x)) (f' * deriv (fun s ↦ τ s x) t) t :=
    hf.comp t hτ_t.hasDerivAt
  have hfx : HasDerivAt (fun ξ ↦ f (τ t ξ)) (f' * deriv (fun ξ ↦ τ t ξ) x) x :=
    hf.comp x hτ_x.hasDerivAt
  have hdτ_eq : dτ t x = deriv (fun s ↦ τ s x) t + u t x * deriv (fun ξ ↦ τ t ξ) x := by
    dsimp [dτ]; rw [materialDeriv1D_apply, partialT_apply, partialX_apply]
  rw [variationalDerivTau_apply, hp_tau, hp_dtau, materialDeriv1D_apply, partialT_apply,
    partialX_apply, (hdτ_t.hasDerivAt.fun_mul hft).deriv, (hdτ_x.hasDerivAt.fun_mul hfx).deriv,
    materialDeriv1D_apply u dτ, partialT_apply, partialX_apply, hdτ_eq]
  ring

/-- Parametric derivative $\partial_\tau N = \frac{\dot{\tau}^2}{2} \int_0^y
\frac{\sigma(s)\sigma'(s)}{(1 - \tau\sigma'(s))^2}\,ds$. -/
theorem hasDerivAt_symmetricKernelN_tau {l τ dτ y : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hden : ∀ s ∈ uIcc 0 y, 1 - τ * (b s - transverseAvg l b) ≠ 0) :
    HasDerivAt (fun r ↦ symmetricKernelN l b r dτ y)
      (dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..y,
        bathySigma l b s * deriv (bathySigma l b) s / (1 - τ * deriv (bathySigma l b) s) ^ 2)
      τ :=
  (hasDerivAt_integral_bathySigma_div hb hden).const_mul (dτ ^ 2 / 2)

/-- Parametric derivative $\partial_{\dot{\tau}} N = \dot{\tau} \int_0^y
\frac{\sigma(s)}{1 - \tau\sigma'(s)}\,ds$. -/
theorem hasDerivAt_symmetricKernelN_dτ (l : ℝ) (b : ℝ → ℝ) (τ dτ y : ℝ) :
    HasDerivAt (fun w ↦ symmetricKernelN l b τ w y)
      (dτ * ∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - τ * deriv (bathySigma l b) s)) dτ := by
  rw [symmetricKernelN_def]
  convert (((hasDerivAt_pow 2 dτ).div_const 2).mul_const
    (∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - τ * deriv (bathySigma l b) s))) using 1; ring

private theorem hasDerivAt_bathySigma_mul_partialTau_N {l τ dτ y : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hden : ∀ s ∈ uIcc 0 y, 1 - τ * (b s - transverseAvg l b) ≠ 0) :
    HasDerivAt
      (fun η ↦ bathySigma l b η *
        lagrangianPartialTau (fun r w ↦ symmetricKernelN l b r w η) τ dτ)
      (deriv (bathySigma l b) y * (dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..y,
          bathySigma l b s * deriv (bathySigma l b) s / (1 - τ * deriv (bathySigma l b) s) ^ 2) +
        deriv (bathySigma l b) y * ((bathySigma l b y) ^ 2 * dτ ^ 2 /
          (2 * (1 - τ * deriv (bathySigma l b) y) ^ 2))) y := by
  have hσ_cont := continuous_bathySigma (l := l) hb
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  have hy_ne : 1 - τ * deriv (bathySigma l b) y ≠ 0 := by
    simpa [deriv_bathySigma hb y] using hden y right_mem_uIcc
  have hnhd_ne := (continuous_const.fun_sub
    (continuous_const.fun_mul (hb.fun_sub continuous_const))).continuousAt.eventually_ne
      (hden y right_mem_uIcc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhd_ne
  let g : ℝ → ℝ := fun s ↦
    bathySigma l b s * deriv (bathySigma l b) s / (1 - τ * deriv (bathySigma l b) s) ^ 2
  have hev_eq : (fun η ↦ lagrangianPartialTau (fun r w ↦ symmetricKernelN l b r w η) τ dτ)
      =ᶠ[nhds y] fun η ↦ dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..η, g s := by
    filter_upwards [Metric.ball_mem_nhds y hε] with η hη
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hη; rw [lagrangianPartialTau_apply]
    refine (hasDerivAt_symmetricKernelN_tau hb fun s hs ↦ ?_).deriv
    rcases uIcc_subset_uIcc_union_uIcc hs with hs1 | hs2
    · exact hden s hs1
    · refine hball ?_
      rw [Real.dist_eq, abs_lt]
      have hlo : y - ε < min y η := lt_min (by linarith [hε]) (by linarith [hη.1])
      have hhi : max y η < y + ε := max_lt (by linarith [hε]) (by linarith [hη.2])
      exact ⟨by linarith [hs2.1], by linarith [hs2.2]⟩
  have hopen : IsOpen {s : ℝ | 1 - τ * deriv (bathySigma l b) s ≠ 0} :=
    isOpen_ne.preimage (continuous_const.fun_sub (continuous_const.fun_mul hσ'_cont))
  have hg_on := continuousOn_sigma_mul_div_sq (S := {s | 1 - τ * deriv (bathySigma l b) s ≠ 0})
    hb fun _ hs ↦ hs
  have hg_meas : StronglyMeasurable g := ((hσ_cont.fun_mul hσ'_cont).measurable.div
    ((continuous_const.fun_sub
      (continuous_const.fun_mul hσ'_cont)).fun_pow 2).measurable).stronglyMeasurable
  have hg_uIcc := continuousOn_sigma_mul_div_sq (S := uIcc 0 y) hb fun s hs ↦ by
    simpa [deriv_bathySigma hb s] using hden s hs
  have hN_deriv := ((intervalIntegral.integral_hasDerivAt_right
    (hg_uIcc.intervalIntegrable (μ := volume))
    (hg_meas.stronglyMeasurableAtFilter) (hg_on.continuousAt (hopen.mem_nhds hy_ne))).const_mul
    (dτ ^ 2 / 2)).congr_of_eventuallyEq hev_eq
  have hprod := (hasDerivAt_bathySigma (l := l) hb y).fun_mul hN_deriv
  rw [lagrangianPartialTau_apply, (hasDerivAt_symmetricKernelN_tau hb hden).deriv,
    ← deriv_bathySigma hb y] at hprod
  convert hprod using 1; congr 1; field_simp [hy_ne]

/-- Pointwise variational decomposition
$M \sigma'(y) = -\left(\partial_\tau N - \frac{D}{Dt}(\partial_{\dot{\tau}} N)\right)\sigma'(y)
+ \partial_y (\sigma(y) \partial_\tau N)$. -/
theorem hydrodynamicM_mul_deriv_bathySigma_pointwise {l y : ℝ} {b : ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ} (hb : Continuous b)
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hden : ∀ s ∈ uIcc 0 y, 1 - τ t x * (b s - transverseAvg l b) ≠ 0) :
    hydrodynamicM l b (τ t x) (materialDeriv1D u τ t x)
        (materialDeriv1D u (materialDeriv1D u τ) t x) y * deriv (bathySigma l b) y =
      -variationalDerivTau (fun r w ↦ symmetricKernelN l b r w y) u τ t x *
          deriv (bathySigma l b) y +
        deriv (fun η ↦ bathySigma l b η *
          lagrangianPartialTau (fun r w ↦ symmetricKernelN l b r w η)
            (τ t x) (materialDeriv1D u τ t x)) y := by
  have hden' : ∀ s ∈ uIcc 0 y, 1 - τ t x * deriv (bathySigma l b) s ≠ 0 := fun s hs ↦ by
    simpa [deriv_bathySigma hb s] using hden s hs
  have hv := variationalDerivTau_quad_mul (hasDerivAt_integral_bathySigma_div hb hden)
    hτ_t hτ_x hdτ_t hdτ_x
  have hy :=
    (hasDerivAt_bathySigma_mul_partialTau_N (dτ := materialDeriv1D u τ t x) hb hden).deriv
  set ddτ := materialDeriv1D u (materialDeriv1D u τ) t x
  set dτ := materialDeriv1D u τ t x
  have hcongr : (fun s ↦ bathySigma l b s * ddτ / (1 - τ t x * deriv (bathySigma l b) s) +
      bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2 /
        (1 - τ t x * deriv (bathySigma l b) s) ^ 2) =
      fun s ↦ ddτ * (bathySigma l b s / (1 - τ t x * deriv (bathySigma l b) s)) +
        dτ ^ 2 * (bathySigma l b s * deriv (bathySigma l b) s /
          (1 - τ t x * deriv (bathySigma l b) s) ^ 2) := by ext s; ring
  rw [hydrodynamicM_apply, hy, symmetricKernelN_def, hv, hcongr,
    intervalIntegral.integral_add
      (((continuousOn_sigma_div hb hden').intervalIntegrable (μ := volume)).const_mul _)
      (((continuousOn_sigma_mul_div_sq hb hden').intervalIntegrable (μ := volume)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem hasDerivAt_transverseAvg_kernel {l τ₀ : ℝ} {b : ℝ → ℝ}
    (hl : 0 < l) (hb : Continuous b)
    (hden : ∀ s ∈ Icc 0 l, 1 - τ₀ * (b s - transverseAvg l b) ≠ 0) :
    HasDerivAt
      (fun r ↦ transverseAvg l
        (fun y ↦ (∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - r * deriv (bathySigma l b) s)) *
          deriv (bathySigma l b) y))
      (transverseAvg l
        (fun y ↦ (∫ s in (0 : ℝ)..y,
          bathySigma l b s * deriv (bathySigma l b) s / (1 - τ₀ * deriv (bathySigma l b) s) ^ 2) *
          deriv (bathySigma l b) y)) τ₀ := by
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  obtain ⟨δ, hδ, m, hm, hlow⟩ := exists_uniform_denom_lower_bound hb (by rwa [uIcc_of_le hl.le])
  obtain ⟨sm, _, hnum_max⟩ := isCompact_uIcc.exists_isMaxOn
    (nonempty_uIcc (a := (0 : ℝ)) (b := l))
    ((continuous_bathySigma (l := l) hb).fun_mul hσ'_cont).abs.continuousOn
  obtain ⟨ym, _, hσ'_max⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := (0 : ℝ)) (b := l))
    hσ'_cont.abs.continuousOn
  set K := |bathySigma l b sm * deriv (bathySigma l b) sm| / m ^ 2
  have hd := hasDerivAt_parametric_uIcc
    (fun r y ↦ (∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - r * deriv (bathySigma l b) s)) *
      deriv (bathySigma l b) y)
    (fun r y ↦ (∫ s in (0 : ℝ)..y, bathySigma l b s * deriv (bathySigma l b) s /
      (1 - r * deriv (bathySigma l b) s) ^ 2) * deriv (bathySigma l b) y)
    (a := 0) (c := l) (C := l * K * |deriv (bathySigma l b) ym|) hδ
    (fun r hr ↦ (intervalIntegral.continuousOn_primitive_interval'
      ((continuousOn_sigma_div hb fun s hs ↦
        abs_pos.mp (lt_of_lt_of_le hm (hlow r hr s hs))).intervalIntegrable (μ := volume))
      left_mem_uIcc).mul hσ'_cont.continuousOn)
    ((intervalIntegral.continuousOn_primitive_interval'
      ((continuousOn_sigma_mul_div_sq hb fun s hs ↦
        abs_pos.mp (lt_of_lt_of_le hm
          (hlow τ₀ ⟨by linarith, by linarith⟩ s hs))).intervalIntegrable (μ := volume))
      left_mem_uIcc).mul hσ'_cont.continuousOn)
    (fun r hr y hy ↦ ?_) (fun r hr y hy ↦ ?_)
  · simpa only [transverseAvg_def] using hd.const_mul l⁻¹
  · have hy' : y ∈ Icc 0 l := by rwa [uIcc_of_le hl.le] at hy
    rw [abs_mul]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ bathySigma l b s * deriv (bathySigma l b) s /
        (1 - r * deriv (bathySigma l b) s) ^ 2) (a := 0) (b := y) (C := K) fun s hs ↦ by
      have hs_u : s ∈ uIcc 0 l := by
        rw [uIcc_of_le hl.le]; have h := uIoc_subset_uIcc hs; rw [uIcc_of_le hy'.1] at h
        exact ⟨h.1, h.2.trans hy'.2⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow]
      exact div_le_div₀ (abs_nonneg _) (hnum_max hs_u) (pow_pos hm 2)
        (pow_le_pow_left₀ hm.le (hlow r hr s hs_u) 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy'.1), sub_zero] at hn
    exact mul_le_mul (hn.trans (by nlinarith [hy'.2, show 0 ≤ K by positivity])) (hσ'_max hy)
      (abs_nonneg _) (by positivity)
  · have hy' : y ∈ Icc 0 l := by rwa [uIcc_of_le hl.le] at hy
    refine (hasDerivAt_integral_bathySigma_div hb fun s hs ↦ ?_).mul_const _
    rw [← deriv_bathySigma hb s]; rw [uIcc_of_le hy'.1] at hs
    exact abs_pos.mp (lt_of_lt_of_le hm (hlow r hr s
      (by rw [uIcc_of_le hl.le]; exact ⟨hs.1, hs.2.trans hy'.2⟩)))

/-- Exact transverse-averaged variational identity across $[0, l]$:
$\overline{M \sigma'} = -\frac{\delta \mathcal{L}}{\delta \tau}
+ l^{-1} \overline{S} \, \partial_\tau N(\tau, \dot{\tau}, l)$. -/
theorem transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary {l : ℝ} {b : ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ} (hl : 0 < l) (hb : Continuous b)
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hden : ∀ s ∈ Icc 0 l, 1 - τ t x * (b s - transverseAvg l b) ≠ 0) :
    transverseAvg l
        (fun y ↦ hydrodynamicM l b (τ t x) (materialDeriv1D u τ t x)
          (materialDeriv1D u (materialDeriv1D u τ) t x) y * deriv (bathySigma l b) y) =
      -variationalDerivTau (symmetricLagrangianL l b) u τ t x +
        l⁻¹ * (transverseAvg l (bathyPrimitiveS l b) *
          deriv (fun r ↦ symmetricKernelN l b r (materialDeriv1D u τ t x) l) (τ t x)) := by
  have hσ_cont := continuous_bathySigma (l := l) hb
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  have hden_sub : ∀ y ∈ uIcc 0 l, ∀ s ∈ uIcc 0 y,
      1 - τ t x * (b s - transverseAvg l b) ≠ 0 := fun y hy s hs ↦ by
    rw [uIcc_of_le hl.le] at hy; rw [uIcc_of_le hy.1] at hs; exact hden s ⟨hs.1, hs.2.trans hy.2⟩
  have hden' : ∀ s ∈ uIcc 0 l, 1 - τ t x * deriv (bathySigma l b) s ≠ 0 := fun s hs ↦ by
    rw [uIcc_of_le hl.le] at hs; simpa [deriv_bathySigma hb s] using hden s hs
  let J : ℝ → ℝ := fun r ↦ transverseAvg l
    (fun y ↦ (∫ s in (0 : ℝ)..y, bathySigma l b s / (1 - r * deriv (bathySigma l b) s)) *
      deriv (bathySigma l b) y)
  have hL_eq : symmetricLagrangianL l b = fun r w ↦ w ^ 2 / 2 * J r := funext₂ fun r w ↦ by
    rw [symmetricLagrangianL_apply, ← transverseAvg_smul]
    exact congrArg (transverseAvg l) (funext fun y ↦ by rw [symmetricKernelN_apply]; ring)
  have hv_L := hL_eq ▸ variationalDerivTau_quad_mul (hasDerivAt_transverseAvg_kernel hl hb hden)
    hτ_t hτ_x hdτ_t hdτ_x
  set dτ := materialDeriv1D u τ t x; set ddτ := materialDeriv1D u (materialDeriv1D u τ) t x
  let B : ℝ → ℝ := fun η ↦ bathySigma l b η *
    lagrangianPartialTau (fun r w ↦ symmetricKernelN l b r w η) (τ t x) dτ
  let B' : ℝ → ℝ := fun y ↦
    deriv (bathySigma l b) y * (dτ ^ 2 / 2 * ∫ s in (0 : ℝ)..y,
      bathySigma l b s * deriv (bathySigma l b) s / (1 - τ t x * deriv (bathySigma l b) s) ^ 2) +
    deriv (bathySigma l b) y * ((bathySigma l b y) ^ 2 * dτ ^ 2 /
      (2 * (1 - τ t x * deriv (bathySigma l b) y) ^ 2))
  have hB_deriv : ∀ y ∈ uIcc 0 l, HasDerivAt B (B' y) y :=
    fun y hy ↦ hasDerivAt_bathySigma_mul_partialTau_N hb (hden_sub y hy)
  have hg1_int := (continuousOn_sigma_div hb hden').intervalIntegrable (μ := volume)
  have hg2_int := (continuousOn_sigma_mul_div_sq hb hden').intervalIntegrable (μ := volume)
  have hp1 : ContinuousOn (fun y ↦ (∫ s in (0 : ℝ)..y,
      bathySigma l b s / (1 - τ t x * deriv (bathySigma l b) s)) *
      deriv (bathySigma l b) y) (uIcc 0 l) :=
    (intervalIntegral.continuousOn_primitive_interval' hg1_int left_mem_uIcc).mul
      hσ'_cont.continuousOn
  have hp2 : ContinuousOn (fun y ↦ (∫ s in (0 : ℝ)..y,
      bathySigma l b s * deriv (bathySigma l b) s / (1 - τ t x * deriv (bathySigma l b) s) ^ 2) *
      deriv (bathySigma l b) y) (uIcc 0 l) :=
    (intervalIntegral.continuousOn_primitive_interval' hg2_int left_mem_uIcc).mul
      hσ'_cont.continuousOn
  have hB'_cont : ContinuousOn B' (uIcc 0 l) :=
    (hσ'_cont.continuousOn.mul (continuous_const.continuousOn.mul
      (intervalIntegral.continuousOn_primitive_interval' hg2_int left_mem_uIcc))).add
    (hσ'_cont.continuousOn.mul ((((hσ_cont.fun_pow 2).fun_mul continuous_const).continuousOn).div
      (continuous_const.fun_mul ((continuous_const.fun_sub
        (continuous_const.fun_mul hσ'_cont)).fun_pow 2)).continuousOn
      fun s hs ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hden' s hs))))
  have hV_eq : EqOn
      (fun y ↦ -variationalDerivTau (fun r w ↦ symmetricKernelN l b r w y) u τ t x *
        deriv (bathySigma l b) y)
      (fun y ↦ ddτ * ((∫ s in (0 : ℝ)..y, bathySigma l b s /
          (1 - τ t x * deriv (bathySigma l b) s)) * deriv (bathySigma l b) y) +
        dτ ^ 2 / 2 * ((∫ s in (0 : ℝ)..y, bathySigma l b s * deriv (bathySigma l b) s /
          (1 - τ t x * deriv (bathySigma l b) s) ^ 2) *
          deriv (bathySigma l b) y)) (uIcc 0 l) := by
    intro y hy; dsimp only; rw [symmetricKernelN_def,
      variationalDerivTau_quad_mul (hasDerivAt_integral_bathySigma_div hb (hden_sub y hy))
        hτ_t hτ_x hdτ_t hdτ_x]; ring
  have hV_int := (((continuous_const.continuousOn.mul hp1).add
    (continuous_const.continuousOn.mul hp2)).congr hV_eq).intervalIntegrable (μ := volume)
  have hB0 : B 0 = 0 := by
    dsimp [B]; rw [lagrangianPartialTau_apply,
      show (fun r ↦ symmetricKernelN l b r dτ 0) = fun _ ↦ 0 by ext r; simp,
      deriv_const, mul_zero]
  rw [transverseAvg_def, intervalIntegral.integral_congr fun y hy ↦ by
      rw [hydrodynamicM_mul_deriv_bathySigma_pointwise hb hτ_t hτ_x hdτ_t hdτ_x (hden_sub y hy),
        (hB_deriv y hy).deriv],
    ← transverseAvg_def, transverseAvg_add hV_int (hB'_cont.intervalIntegrable (μ := volume)),
    transverseAvg_def l (fun y ↦ -variationalDerivTau _ u τ t x * _),
    intervalIntegral.integral_congr hV_eq, ← transverseAvg_def,
    transverseAvg_add ((hp1.intervalIntegrable (μ := volume)).const_mul _)
      ((hp2.intervalIntegrable (μ := volume)).const_mul _),
    transverseAvg_smul, transverseAvg_smul, hv_L, transverseAvg_def l B',
    intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv
      (hB'_cont.intervalIntegrable (μ := volume)), hB0, sub_zero]
  dsimp [B, J]
  rw [bathySigma_self hl.ne' (hb.intervalIntegrable 0 l), lagrangianPartialTau_apply]
  ring

/-- Smooth positive-depth mass-conserving channel counterexample on $[0, 2]$ with $b(y) = y$,
$\overline{h}(t, x) = 20 + t$, and $u(t, x) = -x / (20 + t)$ at $(t, x) = (0, 0)$ showing that the
un-divided boundary expression $[\sigma(y) \partial_\tau N]_0^l$ does not equal
$\overline{M \sigma'} + \frac{\delta \mathcal{L}}{\delta \tau}$ when $l \neq 1$. -/
theorem appendix_b_boundary_factor_counterexample :
    let l : ℝ := 2
    let b : ℝ → ℝ := fun y ↦ y
    let hbar : ℝ → ℝ → ℝ := fun t _ ↦ 20 + t
    let u : ℝ → ℝ → ℝ := fun t x ↦ -x / (20 + t)
    let τ : ℝ → ℝ → ℝ := invDepth hbar
    0 < l ∧ Continuous b ∧ 0 < hbar 0 0 ∧
      (∀ y ∈ Icc 0 l, 0 < hbar 0 0 + (transverseAvg l b - b y)) ∧
      (∀ y ∈ Icc 0 l, 0 < 1 - τ 0 0 * deriv (bathySigma l b) y) ∧
      partialT hbar 0 0 + partialX (fun s ξ ↦ hbar s ξ * u s ξ) 0 0 = 0 ∧
      transverseAvg l
          (fun y ↦ hydrodynamicM l b (τ 0 0) (materialDeriv1D u τ 0 0)
            (materialDeriv1D u (materialDeriv1D u τ) 0 0) y * deriv (bathySigma l b) y) ≠
        -variationalDerivTau (symmetricLagrangianL l b) u τ 0 0 +
          (bathySigma l b l *
              lagrangianPartialTau (fun r w ↦ symmetricKernelN l b r w l)
                (τ 0 0) (materialDeriv1D u τ 0 0) -
            bathySigma l b 0 *
              lagrangianPartialTau (fun r w ↦ symmetricKernelN l b r w 0)
                (τ 0 0) (materialDeriv1D u τ 0 0)) := by
  dsimp only
  have hb_cont : Continuous (fun y : ℝ ↦ y) := continuous_id'
  have hid_iv : ∀ y : ℝ, ∫ s in (0 : ℝ)..y, s = y ^ 2 / 2 := fun y ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ ↦ z ^ 2 / 2) (f' := fun z ↦ z)
      (fun z _ ↦ by convert ((hasDerivAt_pow 2 z).div_const 2) using 1; ring)
      (hb_cont.intervalIntegrable (μ := volume) 0 y)]; ring
  have hbbar : transverseAvg 2 (fun y : ℝ ↦ y) = 1 := by
    rw [transverseAvg_def, hid_iv 2]; norm_num
  have hS_eq : ∀ y : ℝ, bathyPrimitiveS 2 (fun s ↦ s) y = y - y ^ 2 / 2 := fun y ↦ by
    rw [bathyPrimitiveS_apply, hbbar,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hb_cont.intervalIntegrable (μ := volume) 0 y),
      intervalIntegral.integral_const, smul_eq_mul, hid_iv y]; ring
  have hSbar : transverseAvg 2 (bathyPrimitiveS 2 (fun s ↦ s)) = 1 / 3 := by
    rw [transverseAvg_def, intervalIntegral.integral_congr fun y _ ↦ hS_eq y,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ ↦ z ^ 2 / 2 - z ^ 3 / 6) (f' := fun z ↦ z - z ^ 2 / 2)
        (fun z _ ↦ by
          convert ((hasDerivAt_pow 2 z).div_const 2).fun_sub ((hasDerivAt_pow 3 z).div_const 6)
            using 1; ring)
        ((hb_cont.fun_sub ((hb_cont.fun_pow 2).div_const 2)).intervalIntegrable
          (μ := volume) 0 2)]
    norm_num
  have hden_pos : ∀ y ∈ Icc (0 : ℝ) 2,
      0 < 1 - invDepth (fun t _ ↦ 20 + t) 0 0 * deriv (bathySigma 2 (fun s ↦ s)) y := by
    intro y hy; rw [invDepth_apply, deriv_bathySigma hb_cont y, hbbar]; linarith [hy.2]
  have hmass : partialT (fun t _ ↦ 20 + t) 0 0 +
      partialX (fun s ξ ↦ (20 + s) * (-ξ / (20 + s))) 0 0 = 0 := by
    rw [partialT_apply, partialX_apply,
      show (fun ξ : ℝ ↦ ((20 : ℝ) + 0) * (-ξ / (20 + 0))) = fun ξ ↦ -ξ by ext ξ; ring,
      ((hasDerivAt_const (0 : ℝ) (20 : ℝ)).fun_add (hasDerivAt_id' 0)).deriv,
      (hasDerivAt_id' (0 : ℝ)).fun_neg.deriv]; ring
  refine ⟨by norm_num, hb_cont, by norm_num,
    fun y hy ↦ by rw [hbbar]; linarith [hy.2], hden_pos, hmass, ?_⟩
  let u : ℝ → ℝ → ℝ := fun t x ↦ -x / (20 + t)
  let τ : ℝ → ℝ → ℝ := invDepth (fun t _ ↦ 20 + t)
  have hτ_val : ∀ t x, τ t x = (20 + t)⁻¹ := fun t x ↦ invDepth_apply _ t x
  have hτ_t : DifferentiableAt ℝ (fun s ↦ τ s 0) 0 := by
    rw [show (fun s ↦ τ s 0) = fun s : ℝ ↦ (20 + s)⁻¹ from funext fun s ↦ hτ_val s 0]
    exact ((differentiableAt_const (20 : ℝ)).fun_add differentiableAt_id).fun_inv (by norm_num)
  have hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ 0 ξ) 0 := by
    rw [show (fun ξ ↦ τ 0 ξ) = fun _ ↦ (20 : ℝ)⁻¹ from funext fun ξ ↦ by rw [hτ_val]; norm_num]
    exact differentiableAt_const _
  have hdτ_all : ∀ s > (-20 : ℝ), ∀ ξ, materialDeriv1D u τ s ξ = -((20 + s)⁻¹ ^ 2) := by
    intro s hs ξ
    have hne : (20 : ℝ) + s ≠ 0 := by linarith
    rw [materialDeriv1D_apply, partialT_apply, partialX_apply,
      show (fun r ↦ τ r ξ) = fun r : ℝ ↦ (20 + r)⁻¹ from funext fun r ↦ hτ_val r ξ,
      show (fun z ↦ τ s z) = fun _ ↦ (20 + s)⁻¹ from funext fun z ↦ hτ_val s z,
      deriv_const, mul_zero, add_zero,
      (((hasDerivAt_const s (20 : ℝ)).fun_add (hasDerivAt_id' s)).fun_inv hne).deriv]
    field_simp [hne]; ring
  have hdτ_ev : (fun s ↦ materialDeriv1D u τ s 0) =ᶠ[nhds 0] fun s : ℝ ↦ -((20 + s)⁻¹ ^ 2) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-20 : ℝ) < 0)] with s hs using hdτ_all s hs 0
  have hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s 0) 0 :=
    (((((differentiableAt_const (20 : ℝ)).fun_add differentiableAt_id).fun_inv
      (by norm_num)).fun_pow 2).fun_neg).congr_of_eventuallyEq hdτ_ev
  have hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ 0 ξ) 0 := by
    rw [show (fun ξ ↦ materialDeriv1D u τ 0 ξ) = fun _ ↦ -((20 : ℝ)⁻¹ ^ 2) from
      funext fun ξ ↦ by simpa using hdτ_all 0 (by norm_num) ξ]
    exact differentiableAt_const _
  have hden_ne : ∀ s ∈ Icc (0 : ℝ) 2, 1 - τ 0 0 * (s - transverseAvg 2 (fun z ↦ z)) ≠ 0 := by
    intro s hs; have hp := hden_pos s hs; rw [deriv_bathySigma hb_cont s] at hp; exact hp.ne'
  change transverseAvg 2
      (fun y ↦ hydrodynamicM 2 (fun z ↦ z) (τ 0 0) (materialDeriv1D u τ 0 0)
        (materialDeriv1D u (materialDeriv1D u τ) 0 0) y * deriv (bathySigma 2 (fun z ↦ z)) y) ≠
    -variationalDerivTau (symmetricLagrangianL 2 (fun z ↦ z)) u τ 0 0 +
      (bathySigma 2 (fun z ↦ z) 2 *
          lagrangianPartialTau (fun r w ↦ symmetricKernelN 2 (fun z ↦ z) r w 2)
            (τ 0 0) (materialDeriv1D u τ 0 0) -
        bathySigma 2 (fun z ↦ z) 0 *
          lagrangianPartialTau (fun r w ↦ symmetricKernelN 2 (fun z ↦ z) r w 0)
            (τ 0 0) (materialDeriv1D u τ 0 0))
  rw [transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary (by norm_num) hb_cont
    hτ_t hτ_x hdτ_t hdτ_x hden_ne,
    bathySigma_self (by norm_num) (hb_cont.intervalIntegrable (μ := volume) 0 2),
    lagrangianPartialTau_apply, lagrangianPartialTau_apply,
    show (fun r ↦ symmetricKernelN 2 (fun y ↦ y) r (materialDeriv1D u τ 0 0) 0) = fun _ ↦ 0 by
      ext r; simp, deriv_const, mul_zero, sub_zero, hSbar]
  intro hfalse
  have hdN_zero : deriv (fun r ↦ symmetricKernelN 2 (fun y ↦ y) r (materialDeriv1D u τ 0 0) 2)
      (τ 0 0) = 0 := by linarith
  have hdτ0 : materialDeriv1D u τ 0 0 = -(1 / 400 : ℝ) := by
    rw [hdτ_all 0 (by norm_num) 0]; norm_num
  rw [(hasDerivAt_symmetricKernelN_tau hb_cont (by rwa [uIcc_of_le (by norm_num)])).deriv,
    hdτ0, show τ 0 0 = 1 / 20 by rw [hτ_val]; norm_num] at hdN_zero
  have hint_zero : ∫ s in (0 : ℝ)..2,
      bathySigma 2 (fun y ↦ y) s * deriv (bathySigma 2 (fun y ↦ y)) s /
        (1 - (1 / 20 : ℝ) * deriv (bathySigma 2 (fun y ↦ y)) s) ^ 2 = 0 := by linarith
  let P : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ((s - 1) ^ 3 - (s - 1) / 3) +
    (1 / 20 : ℝ) * ((s - 1) ^ 4 - (s - 1) ^ 2 / 3) - 1 / 300
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hg_int := (continuousOn_sigma_mul_div_sq (l := 2) (r := 1 / 20) (S := uIcc 0 2) hb_cont
    fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; rw [deriv_bathySigma hb_cont s, hbbar]
      linarith [hs.2]).intervalIntegrable (μ := volume)
  have hle : ∀ s ∈ Icc (0 : ℝ) 2, P s ≤
      bathySigma 2 (fun y ↦ y) s * deriv (bathySigma 2 (fun y ↦ y)) s /
        (1 - (1 / 20 : ℝ) * deriv (bathySigma 2 (fun y ↦ y)) s) ^ 2 := by
    intro s hs; dsimp [P]; rw [bathySigma_apply, hSbar, hS_eq, deriv_bathySigma hb_cont, hbbar]
    set w := s - 1
    have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw_abs]
    have hd1 : (1 : ℝ) - 1 / 20 * w ≠ 0 := by linarith [hs.2]
    have hd2 : (20 : ℝ) - w ≠ 0 := by linarith [hs.2]
    have hrem : (1 / 3 - (s - s ^ 2 / 2)) * w / (1 - 1 / 20 * w) ^ 2 -
        ((1 / 2 : ℝ) * (w ^ 3 - w / 3) + (1 / 20 : ℝ) * (w ^ 4 - w ^ 2 / 3)) =
        (w ^ 2 - 1 / 3) * w ^ 3 * (30 - w) / (20 * (20 - w) ^ 2) := by
      have hs_w : s = w + 1 := by dsimp [w]; ring
      rw [hs_w]; field_simp [hd1, hd2]; ring
    have hnum_abs : |(w ^ 2 - 1 / 3) * w ^ 3 * (30 - w)| ≤ 62 / 3 := by
      rw [abs_mul, abs_mul, abs_pow]
      have h1 : |w ^ 2 - 1 / 3| ≤ 2 / 3 := abs_le.mpr ⟨by nlinarith, by linarith⟩
      have h2 : |w| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg w) hw_abs
      have h3 : |30 - w| ≤ 31 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
        (by positivity) (by positivity)).trans_eq (by norm_num)
    have hden_ge : (7220 : ℝ) ≤ 20 * (20 - w) ^ 2 := by nlinarith [hs.2]
    have habs_div : |(w ^ 2 - 1 / 3) * w ^ 3 * (30 - w) / (20 * (20 - w) ^ 2)| ≤ 1 / 300 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 20 * (20 - w) ^ 2)]
      exact (div_le_div₀ (by positivity) hnum_abs (by norm_num) hden_ge).trans (by norm_num)
    linarith [hrem, (abs_le.mp habs_div).1]
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
    (hP_cont.intervalIntegrable (μ := volume) 0 2) hg_int hle
  have hP_int : ∫ s in (0 : ℝ)..2, P s = 1 / 450 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 2, HasDerivAt
        (fun z ↦ (1 / 8 : ℝ) * (z - 1) ^ 4 - (1 / 12 : ℝ) * (z - 1) ^ 2 +
          (1 / 100 : ℝ) * (z - 1) ^ 5 - (1 / 180 : ℝ) * (z - 1) ^ 3 - z / 300) (P s) s := by
      intro s _
      have hw : HasDerivAt (fun z : ℝ ↦ z - 1) 1 s := by
        simpa using (hasDerivAt_id' s).fun_sub (hasDerivAt_const s (1 : ℝ))
      convert ((((((hw.fun_pow 4).const_mul (1 / 8 : ℝ)).fun_sub
        ((hw.fun_pow 2).const_mul (1 / 12 : ℝ))).fun_add
        ((hw.fun_pow 5).const_mul (1 / 100 : ℝ))).fun_sub
        ((hw.fun_pow 3).const_mul (1 / 180 : ℝ))).fun_sub
        ((hasDerivAt_id' s).div_const 300)) using 1
      dsimp [P]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hP_cont.intervalIntegrable (μ := volume) 0 2)]; norm_num
  linarith

/-- Exact variational formulation for channel cross-sections with $\overline{S} = 0$:
$\overline{M \sigma'} = -\frac{\delta \mathcal{L}}{\delta \tau}$. -/
theorem hydrodynamicM_avg_eq_neg_variationalDeriv_of_zero_avgS {l : ℝ} {b : ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hl : 0 < l) (hb : Continuous b) (hSbar : transverseAvg l (bathyPrimitiveS l b) = 0)
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hden : ∀ s ∈ Icc 0 l, 1 - τ t x * (b s - transverseAvg l b) ≠ 0) :
    transverseAvg l
        (fun y ↦ hydrodynamicM l b (τ t x) (materialDeriv1D u τ t x)
          (materialDeriv1D u (materialDeriv1D u τ) t x) y * deriv (bathySigma l b) y) =
      -variationalDerivTau (symmetricLagrangianL l b) u τ t x := by
  rw [transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary hl hb hτ_t hτ_x
    hdτ_t hdτ_x hden, hSbar, zero_mul, mul_zero, add_zero]

/-- Exact variational formulation for symmetric channel cross-sections satisfying
$b(y) = b(l - y)$ across $[0, l]$. -/
theorem hydrodynamicM_avg_eq_neg_variationalDeriv_of_symmetric {l : ℝ} {b : ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hl : 0 < l) (hb : Continuous b) (hsym : IsSymmetricBathymetry l b)
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hden : ∀ s ∈ Icc 0 l, 1 - τ t x * (b s - transverseAvg l b) ≠ 0) :
    transverseAvg l
        (fun y ↦ hydrodynamicM l b (τ t x) (materialDeriv1D u τ t x)
          (materialDeriv1D u (materialDeriv1D u τ) t x) y * deriv (bathySigma l b) y) =
      -variationalDerivTau (symmetricLagrangianL l b) u τ t x :=
  hydrodynamicM_avg_eq_neg_variationalDeriv_of_zero_avgS hl hb
    (transverseAvg_bathyPrimitiveS_eq_zero_of_symmetric hl (hb.intervalIntegrable 0 l) hsym)
    hτ_t hτ_x hdτ_t hdτ_x hden

/-- Quasi-symmetric variational asymptotic theorem: when $|b_\varepsilon(y) -
\overline{b_\varepsilon}| \le B$ on $[0, l]$ with $|\tau(t, x)| B < 1$ and
$\overline{S_\varepsilon} = \mathcal{O}(\varepsilon^\beta)$ as $\varepsilon \to 0^+$
($\beta > 0$), $\overline{M_\varepsilon \sigma_\varepsilon'} -
(-\delta \mathcal{L}_\varepsilon / \delta \tau)$ is $\mathcal{O}(\varepsilon^\beta)$ and tends to
$0$. -/
theorem quasiSymmetric_hydrodynamicM_avg_isBigO {l B β : ℝ} {b_ε : ℝ → ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ} (hl : 0 < l) (hβ : 0 < β)
    (hb_cont : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), Continuous (b_ε ε))
    (hB : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ∀ y ∈ Icc 0 l, |b_ε ε y - transverseAvg l (b_ε ε)| ≤ B)
    (hτB : |τ t x| * B < 1)
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hτ_x : DifferentiableAt ℝ (fun ξ ↦ τ t ξ) x)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hSbar : (fun ε ↦ transverseAvg l (bathyPrimitiveS l (b_ε ε))) =O[nhdsWithin 0 (Ioi 0)]
      (fun ε ↦ ε ^ β)) :
    ((fun ε ↦ transverseAvg l
        (fun y ↦ hydrodynamicM l (b_ε ε) (τ t x) (materialDeriv1D u τ t x)
          (materialDeriv1D u (materialDeriv1D u τ) t x) y *
          deriv (bathySigma l (b_ε ε)) y) -
        (-variationalDerivTau (symmetricLagrangianL l (b_ε ε)) u τ t x)) =O[nhdsWithin 0 (Ioi 0)]
      (fun ε ↦ ε ^ β)) ∧
      Tendsto
        (fun ε ↦ transverseAvg l
          (fun y ↦ hydrodynamicM l (b_ε ε) (τ t x) (materialDeriv1D u τ t x)
            (materialDeriv1D u (materialDeriv1D u τ) t x) y *
            deriv (bathySigma l (b_ε ε)) y) -
          (-variationalDerivTau (symmetricLagrangianL l (b_ε ε)) u τ t x))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  set dτ := materialDeriv1D u τ t x; set c₀ := 1 - |τ t x| * B
  have hc₀ : 0 < c₀ := sub_pos.mpr hτB
  set K := l⁻¹ * (dτ ^ 2 * l ^ 2 * max B 0 ^ 2 / c₀ ^ 2)
  have hev_bound : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ‖transverseAvg l
          (fun y ↦ hydrodynamicM l (b_ε ε) (τ t x) dτ
            (materialDeriv1D u (materialDeriv1D u τ) t x) y *
            deriv (bathySigma l (b_ε ε)) y) -
        (-variationalDerivTau (symmetricLagrangianL l (b_ε ε)) u τ t x)‖ ≤
      K * ‖transverseAvg l (bathyPrimitiveS l (b_ε ε))‖ := by
    filter_upwards [hb_cont, hB] with ε hbc hBb
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hBb 0 ⟨le_rfl, hl.le⟩)
    have hden_pos : ∀ s ∈ Icc 0 l, c₀ ≤ 1 - τ t x * (b_ε ε s - transverseAvg l (b_ε ε)) :=
      fun s hs ↦ by
        have := (le_abs_self (τ t x * (b_ε ε s - transverseAvg l (b_ε ε)))).trans
          ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hBb s hs) (abs_nonneg _)))
        linarith
    have hden_ne : ∀ s ∈ Icc 0 l, 1 - τ t x * (b_ε ε s - transverseAvg l (b_ε ε)) ≠ 0 :=
      fun s hs ↦ (lt_of_lt_of_le hc₀ (hden_pos s hs)).ne'
    rw [transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary hl hbc hτ_t hτ_x
      hdτ_t hdτ_x hden_ne, add_sub_cancel_left,
      (hasDerivAt_symmetricKernelN_tau (dτ := dτ) hbc (by rwa [uIcc_of_le hl.le])).deriv]
    have hS_le : ∀ y ∈ Icc 0 l, |bathyPrimitiveS l (b_ε ε) y| ≤ l * B := fun y hy ↦ by
      rw [bathyPrimitiveS_apply]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ transverseAvg l (b_ε ε) - b_ε ε s) (a := 0) (b := y) (C := B) fun s hs ↦ by
          have hs' : s ∈ Icc 0 y := by have h := uIoc_subset_uIcc hs; rwa [uIcc_of_le hy.1] at h
          rw [Real.norm_eq_abs, abs_sub_comm]; exact hBb s ⟨hs'.1, hs'.2.trans hy.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1), sub_zero] at hn
      exact hn.trans (by nlinarith [hy.2, hB_nn])
    have hSbar_le : |transverseAvg l (bathyPrimitiveS l (b_ε ε))| ≤ l * B := by
      rw [transverseAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hl)]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := bathyPrimitiveS l (b_ε ε)) (a := 0) (b := l) (C := l * B) fun y hy ↦ by
          rw [Real.norm_eq_abs]
          exact hS_le y (by have h := uIoc_subset_uIcc hy; rwa [uIcc_of_le hl.le] at h)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl.le), sub_zero] at hn
      exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hl.le)).trans_eq
        (by field_simp [hl.ne'])
    have hint_le : |∫ s in (0 : ℝ)..l, bathySigma l (b_ε ε) s * deriv (bathySigma l (b_ε ε)) s /
        (1 - τ t x * deriv (bathySigma l (b_ε ε)) s) ^ 2| ≤ (2 * l * B * B / c₀ ^ 2) * l := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ bathySigma l (b_ε ε) s * deriv (bathySigma l (b_ε ε)) s /
          (1 - τ t x * deriv (bathySigma l (b_ε ε)) s) ^ 2)
        (a := 0) (b := l) (C := 2 * l * B * B / c₀ ^ 2) fun s hs ↦ by
          have hs' : s ∈ Icc 0 l := by have h := uIoc_subset_uIcc hs; rwa [uIcc_of_le hl.le] at h
          rw [Real.norm_eq_abs, deriv_bathySigma hbc s, abs_div, abs_mul, abs_pow]
          have hσ : |bathySigma l (b_ε ε) s| ≤ 2 * l * B := by
            rw [bathySigma_apply]; exact (abs_sub _ _).trans (by linarith [hSbar_le, hS_le s hs'])
          exact div_le_div₀ (by positivity)
            (mul_le_mul hσ (hBb s hs') (abs_nonneg _) (by positivity)) (pow_pos hc₀ 2)
            (pow_le_pow_left₀ hc₀.le ((hden_pos s hs').trans (le_abs_self _)) 2)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl.le), sub_zero] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hl), abs_of_nonneg (by positivity : 0 ≤ dτ ^ 2 / 2)]
    dsimp [K]; rw [max_eq_left hB_nn]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hint_le (by positivity)) (abs_nonneg _))
      (inv_nonneg.mpr hl.le)).trans_eq (by ring)
  have hbigO := (IsBigO.of_bound K hev_bound).trans hSbar
  exact ⟨hbigO, hbigO.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa [Real.zero_rpow hβ.ne'] using
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto))⟩

/-! ### 4. Wide-Channel Approximation and Simplified Lagrangian Potential -/

/-- Wide-channel leading-order pressure profile
$M_0(\dot{\tau}, \ddot{\tau}, y) = \int_0^y (\sigma(s)\ddot{\tau}
+ \sigma(s)\sigma'(s)\dot{\tau}^2)\,ds + \frac{\sigma(y)^2 \dot{\tau}^2}{2}$. -/
noncomputable def wideChannelM0 (l : ℝ) (b : ℝ → ℝ) (dτ ddτ y : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..y,
    (bathySigma l b s * ddτ + bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2)) +
    (bathySigma l b y) ^ 2 * dτ ^ 2 / 2

theorem wideChannelM0_def (l : ℝ) (b : ℝ → ℝ) :
    wideChannelM0 l b = fun dτ ddτ y ↦
      (∫ s in (0 : ℝ)..y,
        (bathySigma l b s * ddτ + bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2)) +
        (bathySigma l b y) ^ 2 * dτ ^ 2 / 2 := by rfl

@[simp]
theorem wideChannelM0_apply (l : ℝ) (b : ℝ → ℝ) (dτ ddτ y : ℝ) :
    wideChannelM0 l b dτ ddτ y =
      (∫ s in (0 : ℝ)..y,
        (bathySigma l b s * ddτ + bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2)) +
        (bathySigma l b y) ^ 2 * dτ ^ 2 / 2 := by rfl

/-- Explicit primitive reduction
$M_0(\dot{\tau}, \ddot{\tau}, y) = \ddot{\tau} \int_0^y \sigma(s)\,ds + \sigma(y)^2 \dot{\tau}^2
- \dot{\tau}^2 \frac{\sigma(0)^2}{2}$. -/
theorem wideChannelM0_eq {l dτ ddτ y : ℝ} {b : ℝ → ℝ} (hb : Continuous b) :
    wideChannelM0 l b dτ ddτ y =
      ddτ * (∫ s in (0 : ℝ)..y, bathySigma l b s) +
        (bathySigma l b y) ^ 2 * dτ ^ 2 - dτ ^ 2 * (bathySigma l b 0) ^ 2 / 2 := by
  have hσ_cont := continuous_bathySigma (l := l) hb
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  have hd : ∀ s ∈ uIcc 0 y, HasDerivAt (fun z ↦ (bathySigma l b z) ^ 2 / 2)
      (bathySigma l b s * deriv (bathySigma l b) s) s := fun s _ ↦ by
    convert (((hasDerivAt_bathySigma (l := l) hb s).fun_pow 2).div_const 2) using 1
    rw [deriv_bathySigma hb s]; ring
  rw [wideChannelM0_apply, (show (fun s ↦ bathySigma l b s * ddτ +
      bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2) = fun s ↦ ddτ * bathySigma l b s +
        dτ ^ 2 * (bathySigma l b s * deriv (bathySigma l b) s) by ext s; ring),
    intervalIntegral.integral_add ((hσ_cont.intervalIntegrable (μ := volume) 0 y).const_mul ddτ)
      (((hσ_cont.fun_mul hσ'_cont).intervalIntegrable (μ := volume) 0 y).const_mul (dτ ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hσ_cont.fun_mul hσ'_cont).intervalIntegrable (μ := volume) 0 y)]
  ring

/-- Exact transverse average $\overline{\sigma' M_0} = -\chi \ddot{\tau}$ for any continuous
bathymetry $b$ across $[0, l]$. -/
theorem transverseAvg_deriv_bathySigma_mul_wideChannelM0 {l dτ ddτ : ℝ} {b : ℝ → ℝ}
    (hl : 0 < l) (hb : Continuous b) :
    transverseAvg l (fun y ↦ deriv (bathySigma l b) y * wideChannelM0 l b dτ ddτ y) =
      -dispersionChi l b * ddτ := by
  have hσ_cont := continuous_bathySigma (l := l) hb
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  let P : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, bathySigma l b s
  have hP_cont : Continuous P := intervalIntegral.continuous_primitive
    (fun a c ↦ hσ_cont.intervalIntegrable (μ := volume) a c) 0
  have hPl : P l = 0 := by
    have havg := transverseAvg_bathySigma hl (hb.intervalIntegrable 0 l)
    rw [transverseAvg_def] at havg; exact (mul_eq_zero.mp havg).resolve_left (inv_ne_zero hl.ne')
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := P) (u' := bathySigma l b) (v := bathySigma l b) (v' := deriv (bathySigma l b))
    (a := 0) (b := l)
    (fun y _ ↦ intervalIntegral.integral_hasDerivAt_right
      (hσ_cont.intervalIntegrable (μ := volume) 0 y)
      (hσ_cont.stronglyMeasurableAtFilter volume (nhds y)) hσ_cont.continuousAt)
    (fun y _ ↦ by rw [deriv_bathySigma hb y]; exact hasDerivAt_bathySigma hb y)
    (hσ_cont.intervalIntegrable (μ := volume) 0 l) (hσ'_cont.intervalIntegrable (μ := volume) 0 l)
  rw [hPl, show P 0 = 0 from intervalIntegral.integral_same, zero_mul, zero_mul, sub_zero,
    zero_sub] at hibp
  have hcube_int : ∫ y in (0 : ℝ)..l, deriv (bathySigma l b) y * (bathySigma l b y) ^ 2 = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ (bathySigma l b z) ^ 3 / 3)
      (fun y _ ↦ by
        convert (((hasDerivAt_bathySigma (l := l) hb y).fun_pow 3).div_const 3) using 1
        rw [deriv_bathySigma hb y]; ring)
      ((hσ'_cont.fun_mul (hσ_cont.fun_pow 2)).intervalIntegrable (μ := volume) 0 l),
      bathySigma_zero, bathySigma_self hl.ne' (hb.intervalIntegrable 0 l), sub_self]
  have hint1 := ((hP_cont.fun_mul hσ'_cont).intervalIntegrable (μ := volume) 0 l).const_mul ddτ
  have hint2 := ((hσ'_cont.fun_mul (hσ_cont.fun_pow 2)).intervalIntegrable
    (μ := volume) 0 l).const_mul (dτ ^ 2)
  have hint3 := (hσ'_cont.intervalIntegrable (μ := volume) 0 l).const_mul
    (dτ ^ 2 * (bathySigma l b 0) ^ 2 / 2)
  rw [(show (fun y ↦ deriv (bathySigma l b) y * wideChannelM0 l b dτ ddτ y) = fun y ↦
      (ddτ * (P y * deriv (bathySigma l b) y) +
        dτ ^ 2 * (deriv (bathySigma l b) y * (bathySigma l b y) ^ 2)) -
        (dτ ^ 2 * (bathySigma l b 0) ^ 2 / 2) * deriv (bathySigma l b) y by
      ext y; rw [wideChannelM0_eq hb]; dsimp [P]; ring),
    transverseAvg_sub (hint1.add hint2) hint3, transverseAvg_add hint1 hint2,
    transverseAvg_smul, transverseAvg_smul, transverseAvg_smul,
    transverseAvg_deriv_bathySigma hl.ne' hb, mul_zero, sub_zero,
    transverseAvg_def l (fun y ↦ P y * deriv (bathySigma l b) y), hibp,
    transverseAvg_def l (fun y ↦ deriv (bathySigma l b) y * (bathySigma l b y) ^ 2), hcube_int,
    mul_zero, mul_zero, add_zero, mul_neg, ← transverseAvg_def]
  simp only [← sq]
  rw [transverseAvg_bathySigma_sq hl (hb.intervalIntegrable 0 l)]; ring

/-- Simplified wide-channel geometrical Green-Naghdi Lagrangian potential
$\mathcal{L}(\tau, \dot{\tau}) = -\chi \frac{\dot{\tau}^2}{2}$. -/
noncomputable def simplifiedLagrangianL (χ : ℝ) : ℝ → ℝ → ℝ :=
  fun _ dτ ↦ -χ * dτ ^ 2 / 2

theorem simplifiedLagrangianL_def (χ : ℝ) :
    simplifiedLagrangianL χ = fun _ dτ ↦ -χ * dτ ^ 2 / 2 := by rfl

@[simp]
theorem simplifiedLagrangianL_apply (χ τ dτ : ℝ) :
    simplifiedLagrangianL χ τ dτ = -χ * dτ ^ 2 / 2 := by rfl

/-- Negative variational derivative of the simplified wide-channel Lagrangian potential:
$-\frac{\delta \mathcal{L}}{\delta \tau} = -\chi \ddot{\tau}$. -/
theorem neg_variationalDerivTau_simplifiedLagrangianL {χ : ℝ} {u τ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x) :
    -variationalDerivTau (simplifiedLagrangianL χ) u τ t x =
      -χ * materialDeriv1D u (materialDeriv1D u τ) t x := by
  have hp_tau : lagrangianPartialTau (simplifiedLagrangianL χ) (τ t x) (materialDeriv1D u τ t x) =
      0 := by rw [lagrangianPartialTau_apply, simplifiedLagrangianL_def, deriv_const]
  have hp_dtau : (fun s ξ ↦ lagrangianPartialDotTau (simplifiedLagrangianL χ) (τ s ξ)
      (materialDeriv1D u τ s ξ)) = fun s ξ ↦ -χ * materialDeriv1D u τ s ξ := funext₂ fun s ξ ↦ by
    rw [lagrangianPartialDotTau_apply, simplifiedLagrangianL_def]; refine HasDerivAt.deriv ?_
    convert (((hasDerivAt_pow 2 (materialDeriv1D u τ s ξ)).const_mul (-χ)).div_const 2) using 1
    ring
  rw [variationalDerivTau_apply, hp_tau, hp_dtau, materialDeriv1D_apply, partialT_apply,
    partialX_apply, (hdτ_t.hasDerivAt.const_mul (-χ)).deriv,
    (hdτ_x.hasDerivAt.const_mul (-χ)).deriv, materialDeriv1D_apply, partialT_apply,
    partialX_apply]
  ring

private theorem abs_integral_subinterval_le {f g : ℝ → ℝ} {y l : ℝ}
    (hy : y ∈ Icc 0 l) (hf : ContinuousOn f (Icc 0 l)) (hg : Continuous g)
    (hle : ∀ s ∈ Icc 0 l, |f s| ≤ g s) (hg0 : ∀ s ∈ Icc 0 l, 0 ≤ g s) :
    |∫ s in (0 : ℝ)..y, f s| ≤ ∫ s in (0 : ℝ)..l, g s := by
  have hf_y : ContinuousOn f (uIcc 0 y) := by
    rw [uIcc_of_le hy.1]; exact hf.mono (Icc_subset_Icc_right hy.2)
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hy.1 (f := f)
  rw [Real.norm_eq_abs] at h1
  have h2 := intervalIntegral.integral_mono_on hy.1 (hf_y.norm.intervalIntegrable (μ := volume))
    (hg.intervalIntegrable (μ := volume) 0 y) fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hle s ⟨hs.1, hs.2.trans hy.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 y) (hg.intervalIntegrable (μ := volume) y l)
  have hrem : 0 ≤ ∫ s in y..l, g s :=
    intervalIntegral.integral_nonneg hy.2 fun s hs ↦ hg0 s ⟨hy.1.trans hs.1, hs.2⟩
  linarith

/-- Quantitative wide-channel remainder bound when $|\tau(t, x) \sigma'(y)| \le \delta < 1$
across $[0, l]$. -/
theorem wideChannel_variational_remainder_bound {l δ : ℝ} {b : ℝ → ℝ}
    {u τ : ℝ → ℝ → ℝ} {t x : ℝ} (hl : 0 < l) (hb : Continuous b)
    (hdτ_t : DifferentiableAt ℝ (fun s ↦ materialDeriv1D u τ s x) t)
    (hdτ_x : DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D u τ t ξ) x)
    (hδ_lt : δ < 1) (hδ : ∀ y ∈ Icc 0 l, |τ t x * deriv (bathySigma l b) y| ≤ δ) :
    |transverseAvg l
        (fun y ↦ hydrodynamicM l b (τ t x) (materialDeriv1D u τ t x)
          (materialDeriv1D u (materialDeriv1D u τ) t x) y * deriv (bathySigma l b) y) -
      (-variationalDerivTau (simplifiedLagrangianL (dispersionChi l b)) u τ t x)| ≤
      δ / (1 - δ) ^ 2 *
        (|materialDeriv1D u (materialDeriv1D u τ) t x| *
            (∫ s in (0 : ℝ)..l, |bathySigma l b s|) *
            transverseAvg l (fun y ↦ |deriv (bathySigma l b) y|) +
          3 * (materialDeriv1D u τ t x) ^ 2 *
            (∫ s in (0 : ℝ)..l, |bathySigma l b s * deriv (bathySigma l b) s|) *
            transverseAvg l (fun y ↦ |deriv (bathySigma l b) y|) +
          (3 / 2) * (materialDeriv1D u τ t x) ^ 2 *
            transverseAvg l (fun y ↦ (bathySigma l b y) ^ 2 * |deriv (bathySigma l b) y|)) := by
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 ⟨le_rfl, hl.le⟩)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hσ_cont := continuous_bathySigma (l := l) hb
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  set dτ := materialDeriv1D u τ t x; set ddτ := materialDeriv1D u (materialDeriv1D u τ) t x
  have hden_ge : ∀ s ∈ Icc 0 l, 1 - δ ≤ |1 - τ t x * deriv (bathySigma l b) s| := fun s hs ↦ by
    have ht := abs_sub_abs_le_abs_sub (1 : ℝ) (τ t x * deriv (bathySigma l b) s)
    rw [abs_one] at ht; linarith [hδ s hs]
  have hden_ne : ∀ s ∈ Icc 0 l, 1 - τ t x * deriv (bathySigma l b) s ≠ 0 :=
    fun s hs ↦ abs_pos.mp (lt_of_lt_of_le h1δ (hden_ge s hs))
  have hden_u : ∀ s ∈ uIcc 0 l, 1 - τ t x * deriv (bathySigma l b) s ≠ 0 := by
    rwa [uIcc_of_le hl.le]
  have hq1 : ∀ s ∈ Icc 0 l, |1 / (1 - τ t x * deriv (bathySigma l b) s) - 1| ≤
      δ / (1 - δ) ^ 2 := fun s hs ↦ by
    rw [show 1 / (1 - τ t x * deriv (bathySigma l b) s) - 1 =
      (τ t x * deriv (bathySigma l b) s) / (1 - τ t x * deriv (bathySigma l b) s) by
      field_simp [hden_ne s hs]; ring, abs_div]
    exact (div_le_div₀ hδ_nn (hδ s hs) h1δ (hden_ge s hs)).trans
      (div_le_div_of_nonneg_left hδ_nn (pow_pos h1δ 2) (by nlinarith))
  have hq2 : ∀ s ∈ Icc 0 l, |1 / (1 - τ t x * deriv (bathySigma l b) s) ^ 2 - 1| ≤
      3 * (δ / (1 - δ) ^ 2) := fun s hs ↦ by
    rw [show 1 / (1 - τ t x * deriv (bathySigma l b) s) ^ 2 - 1 =
      (τ t x * deriv (bathySigma l b) s) * (2 - τ t x * deriv (bathySigma l b) s) /
        (1 - τ t x * deriv (bathySigma l b) s) ^ 2 by field_simp [hden_ne s hs]; ring,
      abs_div, abs_mul, abs_pow]
    have h2le : |2 - τ t x * deriv (bathySigma l b) s| ≤ 3 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp (hδ s hs)).2], by linarith [(abs_le.mp (hδ s hs)).1]⟩
    have hnum : |τ t x * deriv (bathySigma l b) s| * |2 - τ t x * deriv (bathySigma l b) s| ≤
        3 * δ := by nlinarith [hδ s hs, h2le, abs_nonneg (τ t x * deriv (bathySigma l b) s)]
    exact (div_le_div₀ (by positivity) hnum
      (pow_pos h1δ 2) (pow_le_pow_left₀ h1δ.le (hden_ge s hs) 2)).trans_eq (by ring)
  let m1 : ℝ → ℝ := fun s ↦ bathySigma l b s * ddτ / (1 - τ t x * deriv (bathySigma l b) s) +
    bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2 /
      (1 - τ t x * deriv (bathySigma l b) s) ^ 2
  let m0 : ℝ → ℝ := fun s ↦ bathySigma l b s * ddτ +
    bathySigma l b s * deriv (bathySigma l b) s * dτ ^ 2
  have hm0_cont : Continuous m0 :=
    (hσ_cont.fun_mul continuous_const).fun_add
      ((hσ_cont.fun_mul hσ'_cont).fun_mul continuous_const)
  have hm1_on : ContinuousOn m1 (uIcc 0 l) :=
    (((hσ_cont.fun_mul continuous_const).continuousOn.div
      (continuous_const.fun_sub (continuous_const.fun_mul hσ'_cont)).continuousOn hden_u).add
    ((((hσ_cont.fun_mul hσ'_cont).fun_mul continuous_const).continuousOn).div
      ((continuous_const.fun_sub (continuous_const.fun_mul hσ'_cont)).fun_pow 2).continuousOn
      fun s hs ↦ pow_ne_zero 2 (hden_u s hs)))
  have hr_cont : ContinuousOn (fun s ↦ m1 s - m0 s) (Icc 0 l) :=
    (by rwa [uIcc_of_le hl.le] at hm1_on : ContinuousOn m1 (Icc 0 l)).sub hm0_cont.continuousOn
  have hM_pt : ∀ y ∈ Icc 0 l, |hydrodynamicM l b (τ t x) dτ ddτ y - wideChannelM0 l b dτ ddτ y| ≤
      δ / (1 - δ) ^ 2 * (|ddτ| * (∫ s in (0 : ℝ)..l, |bathySigma l b s|) +
        3 * dτ ^ 2 * (∫ s in (0 : ℝ)..l, |bathySigma l b s * deriv (bathySigma l b) s|) +
        (3 / 2) * dτ ^ 2 * (bathySigma l b y) ^ 2) := fun y hy ↦ by
    have hsub : uIcc 0 y ⊆ uIcc 0 l := by
      rw [uIcc_of_le hy.1, uIcc_of_le hl.le]; exact Icc_subset_Icc_right hy.2
    have hdiff_eq : hydrodynamicM l b (τ t x) dτ ddτ y - wideChannelM0 l b dτ ddτ y =
        (∫ s in (0 : ℝ)..y, (m1 s - m0 s)) +
          (1 / (1 - τ t x * deriv (bathySigma l b) y) ^ 2 - 1) *
            ((bathySigma l b y) ^ 2 * dτ ^ 2 / 2) := by
      rw [hydrodynamicM_apply, wideChannelM0_apply]
      have hs := intervalIntegral.integral_sub
        ((hm1_on.mono hsub).intervalIntegrable (μ := volume))
        (hm0_cont.intervalIntegrable (μ := volume) 0 y)
      have ht : (bathySigma l b y) ^ 2 * dτ ^ 2 /
          (2 * (1 - τ t x * deriv (bathySigma l b) y) ^ 2) -
          (bathySigma l b y) ^ 2 * dτ ^ 2 / 2 =
          (1 / (1 - τ t x * deriv (bathySigma l b) y) ^ 2 - 1) *
            ((bathySigma l b y) ^ 2 * dτ ^ 2 / 2) := by
        have h2ne := pow_ne_zero 2 (hden_ne y hy); field_simp [h2ne]
      dsimp [m1, m0] at hs; linarith
    have hib := abs_integral_subinterval_le hy hr_cont
      ((hσ_cont.abs.const_mul (δ / (1 - δ) ^ 2 * |ddτ|)).fun_add
        ((hσ_cont.fun_mul hσ'_cont).abs.const_mul (3 * (δ / (1 - δ) ^ 2) * dτ ^ 2)))
      (fun s hs ↦ by
        rw [(show m1 s - m0 s =
          (1 / (1 - τ t x * deriv (bathySigma l b) s) - 1) * (ddτ * bathySigma l b s) +
          (1 / (1 - τ t x * deriv (bathySigma l b) s) ^ 2 - 1) *
            (dτ ^ 2 * (bathySigma l b s * deriv (bathySigma l b) s)) by dsimp [m1, m0]; ring)]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dτ)]
        have hm1 := mul_le_mul_of_nonneg_right (hq1 s hs)
          (mul_nonneg (abs_nonneg ddτ) (abs_nonneg (bathySigma l b s)))
        have hm2 := mul_le_mul_of_nonneg_right (hq2 s hs)
          (mul_nonneg (sq_nonneg dτ) (abs_nonneg (bathySigma l b s * deriv (bathySigma l b) s)))
        exact add_le_add (by linarith) (by linarith))
      (fun _ _ ↦ by positivity)
    rw [intervalIntegral.integral_add
      ((hσ_cont.abs.intervalIntegrable (μ := volume) 0 l).const_mul _)
      (((hσ_cont.fun_mul hσ'_cont).abs.intervalIntegrable (μ := volume) 0 l).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hib
    have htail : |(1 / (1 - τ t x * deriv (bathySigma l b) y) ^ 2 - 1) *
        ((bathySigma l b y) ^ 2 * dτ ^ 2 / 2)| ≤
        δ / (1 - δ) ^ 2 * ((3 / 2) * dτ ^ 2 * (bathySigma l b y) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (bathySigma l b y) ^ 2 * dτ ^ 2 / 2)]
      have hm3 := mul_le_mul_of_nonneg_right (hq2 y hy)
        (by positivity : 0 ≤ (bathySigma l b y) ^ 2 * dτ ^ 2 / 2)
      linarith
    rw [hdiff_eq]; exact (abs_add_le _ _).trans (by linarith)
  have hM_contOn : ContinuousOn (fun y ↦ hydrodynamicM l b (τ t x) dτ ddτ y) (uIcc 0 l) :=
    (intervalIntegral.continuousOn_primitive_interval'
      (hm1_on.intervalIntegrable (μ := volume)) left_mem_uIcc).add
      ((((hσ_cont.fun_pow 2).fun_mul continuous_const).continuousOn).div
        (continuous_const.fun_mul ((continuous_const.fun_sub
          (continuous_const.fun_mul hσ'_cont)).fun_pow 2)).continuousOn
        fun s hs ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hden_u s hs)))
  have hM0_cont : Continuous (fun y ↦ wideChannelM0 l b dτ ddτ y) :=
    (intervalIntegral.continuous_primitive
      (fun a c ↦ hm0_cont.intervalIntegrable (μ := volume) a c) 0).fun_add
      (((hσ_cont.fun_pow 2).fun_mul continuous_const).div_const 2)
  have hMσ'_int : IntervalIntegrable
      (fun y ↦ hydrodynamicM l b (τ t x) dτ ddτ y * deriv (bathySigma l b) y) volume 0 l :=
    (hM_contOn.mul hσ'_cont.continuousOn).intervalIntegrable
  rw [neg_variationalDerivTau_simplifiedLagrangianL hdτ_t hdτ_x,
    show materialDeriv1D u (materialDeriv1D u τ) t x = ddτ from rfl,
    ← transverseAvg_deriv_bathySigma_mul_wideChannelM0 hl hb (dτ := dτ),
    ← transverseAvg_sub hMσ'_int
      ((hσ'_cont.fun_mul hM0_cont).intervalIntegrable (μ := volume) 0 l),
    transverseAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hl)]
  set A := |ddτ| * (∫ s in (0 : ℝ)..l, |bathySigma l b s|) +
    3 * dτ ^ 2 * (∫ s in (0 : ℝ)..l, |bathySigma l b s * deriv (bathySigma l b) s|)
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hl.le
    (f := fun y ↦ hydrodynamicM l b (τ t x) dτ ddτ y * deriv (bathySigma l b) y -
      deriv (bathySigma l b) y * wideChannelM0 l b dτ ddτ y)
  rw [Real.norm_eq_abs] at h1
  have hmono := intervalIntegral.integral_mono_on hl.le
    ((((hM_contOn.mul hσ'_cont.continuousOn).sub
      (hσ'_cont.fun_mul hM0_cont).continuousOn).norm).intervalIntegrable (μ := volume))
    ((((hσ'_cont.abs.const_mul A).fun_add
      (((hσ_cont.fun_pow 2).fun_mul hσ'_cont.abs).const_mul ((3 / 2) * dτ ^ 2))).const_mul
        (δ / (1 - δ) ^ 2)).intervalIntegrable (μ := volume) 0 l)
    fun y hy ↦ by
      simp only [Real.norm_eq_abs, Pi.sub_apply, Pi.mul_apply]
      rw [(show hydrodynamicM l b (τ t x) dτ ddτ y * deriv (bathySigma l b) y -
          deriv (bathySigma l b) y * wideChannelM0 l b dτ ddτ y =
          (hydrodynamicM l b (τ t x) dτ ddτ y - wideChannelM0 l b dτ ddτ y) *
            deriv (bathySigma l b) y by ring), abs_mul]
      exact (mul_le_mul_of_nonneg_right (hM_pt y hy) (abs_nonneg _)).trans_eq (by dsimp [A]; ring)
  refine (mul_le_mul_of_nonneg_left (h1.trans hmono) (inv_nonneg.mpr hl.le)).trans_eq ?_
  rw [← transverseAvg_def, transverseAvg_smul,
    transverseAvg_add ((hσ'_cont.abs.intervalIntegrable (μ := volume) 0 l).const_mul A)
      ((((hσ_cont.fun_pow 2).fun_mul hσ'_cont.abs).intervalIntegrable (μ := volume) 0 l).const_mul
        _),
    transverseAvg_smul, transverseAvg_smul]
  dsimp [A]; ring

/-- Wide-channel variational asymptotic theorem: when $\dot{\tau}_\varepsilon$ and
$\ddot{\tau}_\varepsilon$ are bounded and $\sup_{y \in [0, l]} |\tau_\varepsilon(t, x) \sigma'(y)|
= \mathcal{O}(\varepsilon^\gamma)$ as $\varepsilon \to 0^+$ ($\gamma > 0$), the remainder
$\overline{M_\varepsilon \sigma'} - (-\delta \mathcal{L} / \delta \tau)$ is
$\mathcal{O}(\varepsilon^\gamma)$ and tends to $0$. -/
theorem wideChannel_hydrodynamicM_avg_isBigO {l γ : ℝ} {b : ℝ → ℝ}
    {u_ε τ_ε : ℝ → ℝ → ℝ → ℝ} {t x : ℝ} (hl : 0 < l) (hb : Continuous b) (hγ : 0 < γ)
    (hdτ_t : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      DifferentiableAt ℝ (fun s ↦ materialDeriv1D (u_ε ε) (τ_ε ε) s x) t)
    (hdτ_x : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      DifferentiableAt ℝ (fun ξ ↦ materialDeriv1D (u_ε ε) (τ_ε ε) t ξ) x)
    (hdτ_bdd : (fun ε ↦ materialDeriv1D (u_ε ε) (τ_ε ε) t x) =O[nhdsWithin 0 (Ioi 0)]
      (fun _ ↦ (1 : ℝ)))
    (hddτ_bdd : (fun ε ↦ materialDeriv1D (u_ε ε) (materialDeriv1D (u_ε ε) (τ_ε ε)) t x)
      =O[nhdsWithin 0 (Ioi 0)] (fun _ ↦ (1 : ℝ)))
    (hwide : (fun ε ↦ sSup ((fun y ↦ |τ_ε ε t x * deriv (bathySigma l b) y|) '' Icc 0 l))
      =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ γ)) :
    ((fun ε ↦ transverseAvg l
        (fun y ↦ hydrodynamicM l b (τ_ε ε t x) (materialDeriv1D (u_ε ε) (τ_ε ε) t x)
          (materialDeriv1D (u_ε ε) (materialDeriv1D (u_ε ε) (τ_ε ε)) t x) y *
          deriv (bathySigma l b) y) -
        (-variationalDerivTau (simplifiedLagrangianL (dispersionChi l b))
          (u_ε ε) (τ_ε ε) t x)) =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ γ)) ∧
      Tendsto
        (fun ε ↦ transverseAvg l
          (fun y ↦ hydrodynamicM l b (τ_ε ε t x) (materialDeriv1D (u_ε ε) (τ_ε ε) t x)
            (materialDeriv1D (u_ε ε) (materialDeriv1D (u_ε ε) (τ_ε ε)) t x) y *
            deriv (bathySigma l b) y) -
          (-variationalDerivTau (simplifiedLagrangianL (dispersionChi l b))
            (u_ε ε) (τ_ε ε) t x))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let δ_ε : ℝ → ℝ := fun ε ↦ sSup ((fun y ↦ |τ_ε ε t x * deriv (bathySigma l b) y|) '' Icc 0 l)
  have hrpow_zero : Tendsto (fun ε : ℝ ↦ ε ^ γ) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa [Real.zero_rpow hγ.ne'] using
        (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto)
  have hδ_half : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), δ_ε ε ≤ 1 / 2 :=
    (hwide.trans_tendsto hrpow_zero).eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := isBigO_iff'.mp hdτ_bdd
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := isBigO_iff'.mp hddτ_bdd
  have hσ'_cont := continuous_deriv_bathySigma (l := l) hb
  set I1 := ∫ s in (0 : ℝ)..l, |bathySigma l b s|
  set I2 := ∫ s in (0 : ℝ)..l, |bathySigma l b s * deriv (bathySigma l b) s|
  set A1 := transverseAvg l (fun y ↦ |deriv (bathySigma l b) y|)
  set A2 := transverseAvg l (fun y ↦ (bathySigma l b y) ^ 2 * |deriv (bathySigma l b) y|)
  have hI1 : 0 ≤ I1 := intervalIntegral.integral_nonneg hl.le fun _ _ ↦ abs_nonneg _
  have hI2 : 0 ≤ I2 := intervalIntegral.integral_nonneg hl.le fun _ _ ↦ abs_nonneg _
  have hA1 : 0 ≤ A1 := by
    rw [show A1 = l⁻¹ * ∫ y in (0 : ℝ)..l, |deriv (bathySigma l b) y| from transverseAvg_def _ _]
    exact mul_nonneg (inv_nonneg.mpr hl.le)
      (intervalIntegral.integral_nonneg hl.le fun _ _ ↦ abs_nonneg _)
  have hA2 : 0 ≤ A2 := by
    rw [show A2 = l⁻¹ * ∫ y in (0 : ℝ)..l, (bathySigma l b y) ^ 2 * |deriv (bathySigma l b) y|
      from transverseAvg_def _ _]
    exact mul_nonneg (inv_nonneg.mpr hl.le)
      (intervalIntegral.integral_nonneg hl.le fun _ _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))
  set M_const := 4 * (C₂ * I1 * A1 + 3 * C₁ ^ 2 * I2 * A1 + (3 / 2) * C₁ ^ 2 * A2)
  have hev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ‖transverseAvg l
          (fun y ↦ hydrodynamicM l b (τ_ε ε t x) (materialDeriv1D (u_ε ε) (τ_ε ε) t x)
            (materialDeriv1D (u_ε ε) (materialDeriv1D (u_ε ε) (τ_ε ε)) t x) y *
            deriv (bathySigma l b) y) -
        (-variationalDerivTau (simplifiedLagrangianL (dispersionChi l b))
          (u_ε ε) (τ_ε ε) t x)‖ ≤ M_const * ‖δ_ε ε‖ := by
    filter_upwards [hdτ_t, hdτ_x, hδ_half, hC₁, hC₂] with ε hdt hdx hdh hc1 hc2
    have hbdd := isCompact_Icc.bddAbove_image (continuous_const.mul hσ'_cont).abs.continuousOn
      (K := Icc 0 l) (f := fun y ↦ |τ_ε ε t x * deriv (bathySigma l b) y|)
    have hle_sup : ∀ y ∈ Icc 0 l, |τ_ε ε t x * deriv (bathySigma l b) y| ≤ δ_ε ε :=
      fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
    have hδ_nn : 0 ≤ δ_ε ε := (abs_nonneg _).trans (hle_sup 0 ⟨le_rfl, hl.le⟩)
    have hrem := wideChannel_variational_remainder_bound hl hb hdt hdx (by linarith) hle_sup
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ_nn]
    rw [Real.norm_eq_abs, norm_one, mul_one] at hc1 hc2
    have hdτ_sq : (materialDeriv1D (u_ε ε) (τ_ε ε) t x) ^ 2 ≤ C₁ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have hfrac : δ_ε ε / (1 - δ_ε ε) ^ 2 ≤ 4 * δ_ε ε := by
      rw [div_le_iff₀ (by nlinarith [hdh] : 0 < (1 - δ_ε ε) ^ 2)]
      nlinarith [hδ_nn, show (1 / 4 : ℝ) ≤ (1 - δ_ε ε) ^ 2 by nlinarith [hdh]]
    have hbrack : |materialDeriv1D (u_ε ε) (materialDeriv1D (u_ε ε) (τ_ε ε)) t x| * I1 * A1 +
        3 * (materialDeriv1D (u_ε ε) (τ_ε ε) t x) ^ 2 * I2 * A1 +
        (3 / 2) * (materialDeriv1D (u_ε ε) (τ_ε ε) t x) ^ 2 * A2 ≤
        C₂ * I1 * A1 + 3 * C₁ ^ 2 * I2 * A1 + (3 / 2) * C₁ ^ 2 * A2 := by gcongr
    exact hrem.trans ((mul_le_mul hfrac hbrack (by positivity) (by positivity)).trans_eq
      (by dsimp [M_const]; ring))
  have hbigO := (IsBigO.of_bound M_const hev).trans hwide
  exact ⟨hbigO, hbigO.trans_tendsto hrpow_zero⟩

end Papers.arxiv_2408_08625
