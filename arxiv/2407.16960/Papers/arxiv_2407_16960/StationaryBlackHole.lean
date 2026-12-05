module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16960.EllipticMinimumPrinciple
public import Papers.arxiv_2407_16960.GammaAxisBounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Periodic Stationary and Axisymmetric Vacuum 3+1 Black Holes

This module formalizes the Weyl--Papapetrou representation (`\label{MWPC}`), the full closed
elliptic system of reduced vacuum Einstein equations (`\label{REE1}`--`\label{REE3}`), metric
completeness at spatial infinity of the quotient 2-metric $q = e^{2\gamma}(dz^2 + d\rho^2)$, the
auxiliary potential $x = \ln(\eta/\rho)$ (`\label{xEQ}`), monotonicity of the radial flux
$\Phi(\rho) = \rho \int_{-L/2}^{L/2} \partial_\rho x\,dz$, boundary limit
$\lim_{\rho \to 0^+} \Phi(\rho) = L - 4m$ (`\label{int_after_bdy_cond}`), and asymptotic divergence
$\underline{x}(\rho) \to -\infty$ as $\rho \to \infty$ when $L/m < 4$ (`\label{CRU}`) of
Javier Peraza and Mart\'in Reiris (`arXiv:2407.16960v1`, Sections 1.2 and 2.1).

## Source correspondence

- `\label{MWPC}`, `\label{REE1}`--`\label{REE3}` (Sections 1.2 & 2.1):
  `conformalArcLength`,
  `PeriodicStationaryAxisymmetricBlackHole`,
  `PeriodicStationaryAxisymmetricBlackHole.angularMomentum_eq`,
  `PeriodicStationaryAxisymmetricBlackHole.gaussianCurvature`,
  `PeriodicStationaryAxisymmetricBlackHole.gaussianCurvature_nonneg`.
- `\label{xEQ}` (Section 2.1, eqs. (16)--(17)):
  `PeriodicStationaryAxisymmetricBlackHole.xPotential`,
  `PeriodicStationaryAxisymmetricBlackHole.cylindricalDriftLaplacian_xPotential`,
  `PeriodicStationaryAxisymmetricBlackHole.radialFlux`,
  `PeriodicStationaryAxisymmetricBlackHole.radialFlux_antitone`.
- `\label{int_after_bdy_cond}`, `\label{CRU}` (Section 2.1, eqs. (18)--(20)):
  `PeriodicStationaryAxisymmetricBlackHole.tendsto_radialFlux_zero`,
  `PeriodicStationaryAxisymmetricBlackHole.radialFlux_le_period_sub_four_mass`,
  `PeriodicStationaryAxisymmetricBlackHole.xCircleInf_le_log_bound`,
  `PeriodicStationaryAxisymmetricBlackHole.tendsto_xCircleInf_atBot_of_periodMassRatio_lt_four`.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2407_16960

/-- First partial derivative in the axial variable $z$. -/
noncomputable def partialZ (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  deriv (fun t ↦ u t ρ) z

theorem partialZ_def (u : ℝ → ℝ → ℝ) (z ρ : ℝ) :
    partialZ u z ρ = deriv (fun t ↦ u t ρ) z := rfl

/-- Mixed partial derivative $\partial_\rho(\partial_z u)(z, \rho)$. -/
noncomputable def partialZR (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  deriv (fun r ↦ partialZ u z r) ρ

/-- Mixed partial derivative $\partial_z(\partial_\rho u)(z, \rho)$. -/
noncomputable def partialRZ (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  deriv (fun t ↦ partialR u t ρ) z

/-! ### Smoothness calculus on the open half-plane $\mathbb{R} \times (0, \infty)$ -/
section SmoothHalfPlane

theorem hasDerivAt_z_fderiv_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ u t ρ) (fderiv ℝ (Function.uncurry u) (z, ρ) (1, 0)) z := by
  have hca : ContDiffAt ℝ ∞ (Function.uncurry u) (z, ρ) :=
    hu.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hρ⟩)
  have hd : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (z, ρ)) (z, ρ) :=
    (hca.differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_id z) (hasDerivAt_const z ρ))

theorem hasDerivAt_r_fderiv_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ u z r) (fderiv ℝ (Function.uncurry u) (z, ρ) (0, 1)) ρ := by
  have hca : ContDiffAt ℝ ∞ (Function.uncurry u) (z, ρ) :=
    hu.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hρ⟩)
  have hd : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (z, ρ)) (z, ρ) :=
    (hca.differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt ρ (HasDerivAt.prodMk (hasDerivAt_const ρ z) (hasDerivAt_id ρ))

theorem partialZ_eq_fderiv_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZ u z ρ = fderiv ℝ (Function.uncurry u) (z, ρ) (1, 0) :=
  (hasDerivAt_z_fderiv_of_contDiffOn hu hρ).deriv

theorem partialR_eq_fderiv_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    partialR u z ρ = fderiv ℝ (Function.uncurry u) (z, ρ) (0, 1) :=
  (hasDerivAt_r_fderiv_of_contDiffOn hu hρ).deriv

theorem contDiffOn_partialZ {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (partialZ u)) (univ ×ˢ Ioi 0) := by
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry u)) (univ ×ˢ Ioi 0) :=
    hu.fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) (by simp)
  have hg : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (univ ×ˢ Ioi 0) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn hf1
  exact hg.congr fun p hp ↦ partialZ_eq_fderiv_of_contDiffOn hu hp.2

theorem contDiffOn_partialR {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (partialR u)) (univ ×ˢ Ioi 0) := by
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry u)) (univ ×ˢ Ioi 0) :=
    hu.fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) (by simp)
  have hg : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) (univ ×ˢ Ioi 0) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn hf1
  exact hg.congr fun p hp ↦ partialR_eq_fderiv_of_contDiffOn hu hp.2

theorem contDiffOn_partialZZ {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (partialZZ u)) (univ ×ˢ Ioi 0) :=
  contDiffOn_partialZ (contDiffOn_partialZ hu)

theorem contDiffOn_partialRR {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (partialRR u)) (univ ×ˢ Ioi 0) := by
  have h1 := contDiffOn_partialR (contDiffOn_partialR hu)
  refine h1.congr fun p hp ↦ ?_
  change partialRR u p.1 p.2 = deriv (fun r ↦ partialR u p.1 r) p.2
  rfl

/-- **Schwarz's mixed-partial symmetry** $\partial_\rho(\partial_z u) = \partial_z(\partial_\rho u)$
on $\mathbb{R} \times (0, \infty)$. -/
theorem partialZR_eq_partialRZ_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZR u z ρ = partialRZ u z ρ := by
  let F := Function.uncurry u
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (isOpen_univ (X := ℝ)).prod isOpen_Ioi
  have hca : ContDiffAt ℝ ∞ F (z, ρ) := hu.contDiffAt (hopen.mem_nhds ⟨trivial, hρ⟩)
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ F) (univ ×ˢ Ioi 0) :=
    hu.fderiv_of_isOpen hopen (by simp)
  have hf1_at : ContDiffAt ℝ ∞ (fderiv ℝ F) (z, ρ) :=
    hf1.contDiffAt (hopen.mem_nhds ⟨trivial, hρ⟩)
  have hd_f1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (z, ρ)) (z, ρ) :=
    (hf1_at.differentiableAt (by simp)).hasFDerivAt
  have hzr_eq : (fun r ↦ partialZ u z r) =ᶠ[𝓝 ρ] (fun r ↦ fderiv ℝ F (z, r) (1, 0)) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact partialZ_eq_fderiv_of_contDiffOn hu hr
  have hrz_eq : (fun t ↦ partialR u t ρ) = (fun t ↦ fderiv ℝ F (t, ρ) (0, 1)) :=
    funext fun t ↦ partialR_eq_fderiv_of_contDiffOn hu hρ
  have hc_r : HasDerivAt (fun r ↦ fderiv ℝ F (z, r))
      (fderiv ℝ (fderiv ℝ F) (z, ρ) (0, 1)) ρ :=
    hd_f1.comp_hasDerivAt ρ (HasDerivAt.prodMk (hasDerivAt_const ρ z) (hasDerivAt_id ρ))
  have hd_zr : HasDerivAt (fun r ↦ fderiv ℝ F (z, r) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (z, ρ) (0, 1) (1, 0)) ρ := by
    simpa using hc_r.clm_apply (hasDerivAt_const ρ ((1, 0) : ℝ × ℝ))
  have hc_z : HasDerivAt (fun t ↦ fderiv ℝ F (t, ρ))
      (fderiv ℝ (fderiv ℝ F) (z, ρ) (1, 0)) z :=
    hd_f1.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_id z) (hasDerivAt_const z ρ))
  have hd_rz : HasDerivAt (fun t ↦ fderiv ℝ F (t, ρ) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (z, ρ) (1, 0) (0, 1)) z := by
    simpa using hc_z.clm_apply (hasDerivAt_const z ((0, 1) : ℝ × ℝ))
  have hsymm : IsSymmSndFDerivAt ℝ F (z, ρ) := hca.isSymmSndFDerivAt (by simp)
  unfold partialZR partialRZ
  rw [(hd_zr.congr_of_eventuallyEq hzr_eq).deriv, hrz_eq, hd_rz.deriv]
  exact hsymm.eq (0, 1) (1, 0)

theorem ray_differentiableAt_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0))
    (z_c ρ_c dz dρ s : ℝ) (hpos : 0 < ρ_c + s * dρ) :
    DifferentiableAt ℝ (fun t ↦ u (z_c + t * dz) (ρ_c + t * dρ)) s := by
  have hca : ContDiffAt ℝ ∞ (Function.uncurry u) (z_c + s * dz, ρ_c + s * dρ) :=
    hu.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hpos⟩)
  have hray : DifferentiableAt ℝ (fun t : ℝ ↦ (z_c + t * dz, ρ_c + t * dρ)) s := by fun_prop
  exact (hca.differentiableAt (by simp)).comp s hray

end SmoothHalfPlane

/-- Riemannian arc length $L_q(\sigma) = \int_0^1 e^{\gamma(\sigma(t))} |\sigma'(t)|\,dt$
of a curve $\sigma : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ on $[0, 1]$ with respect to
the conformal quotient 2-metric $q = e^{2\gamma}(dz^2 + d\rho^2)$. -/
noncomputable def conformalArcLength (gamma : ℝ → ℝ → ℝ) (σ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    exp (gamma (σ t).1 (σ t).2) *
      Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2)

theorem conformalArcLength_def (gamma : ℝ → ℝ → ℝ) (σ : ℝ → ℝ × ℝ) :
    conformalArcLength gamma σ =
      ∫ t in (0 : ℝ)..1,
        exp (gamma (σ t).1 (σ t).2) *
          Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) := rfl

theorem conformalArcLength_nonneg (gamma : ℝ → ℝ → ℝ) (σ : ℝ → ℝ × ℝ) :
    0 ≤ conformalArcLength gamma σ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)

private lemma hasDerivAt_intervalIntegral_of_dominated {a b x₀ δ C : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioc a b)))
    (hF_int : IntervalIntegrable (F x₀) volume a b)
    (hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioc a b)))
    (h_bound : ∀ z ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ δ, ‖F' x z‖ ≤ C)
    (h_diff : ∀ z ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ δ, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a..b, F x z) (∫ z in a..b, F' x₀ z) x₀ := by
  have heq : (fun x ↦ ∫ z in a..b, F x z) =
      (fun x ↦ ∫ z, F x z ∂(volume.restrict (Ioc a b))) :=
    funext fun x ↦ intervalIntegral.integral_of_le hab
  rw [heq, intervalIntegral.integral_of_le hab]
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hδ)
    hF_meas ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF_int)
    hF'_meas (by rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall h_bound)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall h_diff)
  exact h1.2

/-- A periodic stationary and axisymmetric vacuum $3+1$ black hole in Weyl--Papapetrou
coordinates (`\label{MWPC}`) on the quotient cylinder $S = S^1_L \times \mathbb{R}^+$ with
metric
$$\mathfrak{g} = -V\,dt^2 + 2W\,d\varphi\,dt + \eta\,d\varphi^2 +
\frac{e^{2\gamma}}{\eta}(d\rho^2 + dz^2),$$
the full closed elliptic system of reduced vacuum Einstein equations
(`\label{REE1}`--`\label{REE3}`),
metric completeness at spatial infinity of the quotient 2-metric
$q = e^{2\gamma}(dz^2 + d\rho^2)$, black-hole axis/horizon rod asymptotics as $\rho \to 0^+$
(Weinstein 1992, Section 5), and non-zero Komar angular momentum $J \ne 0$. -/
structure PeriodicStationaryAxisymmetricBlackHole where
  /-- Spatial Weyl--Papapetrou period $L > 0$. -/
  period : ℝ
  /-- Horizon rod half-length $m > 0$. -/
  horizonHalfLength : ℝ
  /-- Norm $\eta = \mathfrak{g}(\partial_\varphi, \partial_\varphi)$ of the axial Killing field. -/
  eta : ℝ → ℝ → ℝ
  /-- Ernst twist potential $\omega(z, \rho)$ on the universal cover $\mathbb{R} \times (0, \infty)$
  whose exterior derivative $d\omega$ descends to $S^1_L \times (0, \infty)$ with period $8J$. -/
  omega : ℝ → ℝ → ℝ
  /-- Conformal factor $\gamma(z, \rho)$ of the quotient 2-metric
  $q = e^{2\gamma}(dz^2 + d\rho^2)$. -/
  gamma : ℝ → ℝ → ℝ
  /-- Metric cross-term $W(z, \rho) = \mathfrak{g}(\partial_t, \partial_\varphi)$. -/
  shiftW : ℝ → ℝ → ℝ
  /-- Metric coefficient $V(z, \rho) = -\mathfrak{g}(\partial_t, \partial_t)$. -/
  lapseV : ℝ → ℝ → ℝ
  /-- Komar angular momentum $J = \frac{1}{8}\int_{-L/2}^{L/2} \partial_z \omega(z, \rho)\,dz$. -/
  angularMomentum : ℝ
  /-- Positivity of the period $L$. -/
  period_pos : 0 < period
  /-- Positivity of the horizon half-length $m$. -/
  horizonHalfLength_pos : 0 < horizonHalfLength
  /-- Non-overlapping horizon condition $2m < L$. -/
  two_mul_horizonHalfLength_lt_period : 2 * horizonHalfLength < period
  /-- Positivity of $\eta(z, \rho)$ on $\{\rho > 0\}$. -/
  eta_pos : ∀ z ρ, 0 < ρ → 0 < eta z ρ
  /-- Algebraic Weyl--Papapetrou relation $V = (\rho^2 - W^2) / \eta$ (Section 2.1). -/
  lapseV_eq : ∀ z ρ, 0 < ρ → lapseV z ρ = (ρ ^ 2 - shiftW z ρ ^ 2) / eta z ρ
  /-- Radial twist equation $\partial_\rho(W/\eta) = -(\rho/\eta)\partial_z\omega$. -/
  twist_rho : ∀ z ρ, 0 < ρ →
    partialR (fun z' ρ' ↦ shiftW z' ρ' / eta z' ρ') z ρ = -(ρ / eta z ρ) * partialZ omega z ρ
  /-- Axial twist equation $\partial_z(W/\eta) = (\rho/\eta)\partial_\rho\omega$. -/
  twist_z : ∀ z ρ, 0 < ρ →
    partialZ (fun z' ρ' ↦ shiftW z' ρ' / eta z' ρ') z ρ = (ρ / eta z ρ) * partialR omega z ρ
  /-- $L$-periodicity of $\eta$ in $z$. -/
  eta_periodic : ∀ z ρ, eta (z + period) ρ = eta z ρ
  /-- Twist potential monodromy $\omega(z + L, \rho) = \omega(z, \rho) + 8J$ around $S^1_L$,
  encoding $L$-periodicity of the twist 1-form $d\omega$ and Komar period $\oint d\omega = 8J$. -/
  omega_shift_period : ∀ z ρ, omega (z + period) ρ = omega z ρ + 8 * angularMomentum
  /-- $L$-periodicity of $\gamma$ in $z$. -/
  gamma_periodic : ∀ z ρ, gamma (z + period) ρ = gamma z ρ
  /-- Smoothness ($C^\infty$) of $\eta$ on the exterior $\mathbb{R} \times (0, \infty)$. -/
  eta_smooth : ContDiffOn ℝ ∞ (Function.uncurry eta) (univ ×ˢ Ioi 0)
  /-- Smoothness ($C^\infty$) of $\omega$ on the exterior $\mathbb{R} \times (0, \infty)$. -/
  omega_smooth : ContDiffOn ℝ ∞ (Function.uncurry omega) (univ ×ˢ Ioi 0)
  /-- Smoothness ($C^\infty$) of $\gamma$ on the exterior $\mathbb{R} \times (0, \infty)$. -/
  gamma_smooth : ContDiffOn ℝ ∞ (Function.uncurry gamma) (univ ×ˢ Ioi 0)
  /-- Reduced vacuum Einstein equation (`\label{REE1}`) for $\eta$:
  $\eta_{zz} + \eta_{\rho\rho} + \rho^{-1}\eta_\rho =
  ((\eta_z^2 + \eta_\rho^2) - (\omega_z^2 + \omega_\rho^2)) / \eta$. -/
  reduced_einstein_eta : ∀ z ρ, 0 < ρ →
    cylindricalDriftLaplacian eta z ρ =
      ((partialZ eta z ρ ^ 2 + partialR eta z ρ ^ 2) -
        (partialZ omega z ρ ^ 2 + partialR omega z ρ ^ 2)) / eta z ρ
  /-- Reduced vacuum Einstein equation (`\label{REE2}`) for $\omega$:
  $\omega_{zz} + \omega_{\rho\rho} + \rho^{-1}\omega_\rho =
  2(\omega_z \eta_z + \omega_\rho \eta_\rho) / \eta$. -/
  reduced_einstein_omega : ∀ z ρ, 0 < ρ →
    cylindricalDriftLaplacian omega z ρ =
      2 * (partialZ omega z ρ * partialZ eta z ρ +
        partialR omega z ρ * partialR eta z ρ) / eta z ρ
  /-- Reduced vacuum Einstein equation (`\label{REE3}`, off-diagonal Bakry--\'Emery Ricci /
  axial Weyl quadrature) coupling $\partial_z \gamma$ to $(\eta, \omega)$:
  $\gamma_z = \frac{\rho}{2}(\eta_z \eta_\rho + \omega_z \omega_\rho) / \eta^2$. -/
  reduced_einstein_gamma_z : ∀ z ρ, 0 < ρ →
    partialZ gamma z ρ =
      (ρ / 2) * (partialZ eta z ρ * partialR eta z ρ +
        partialZ omega z ρ * partialR omega z ρ) / eta z ρ ^ 2
  /-- Reduced vacuum Einstein equation (`\label{REE3}`, normal Bakry--\'Emery Ricci /
  radial Weyl quadrature) coupling $\partial_\rho \gamma$ to $(\eta, \omega)$:
  $\gamma_\rho = \frac{\rho}{4}((\eta_\rho^2 - \eta_z^2) +
  (\omega_\rho^2 - \omega_z^2)) / \eta^2$. -/
  reduced_einstein_gamma_r : ∀ z ρ, 0 < ρ →
    partialR gamma z ρ =
      (ρ / 4) * ((partialR eta z ρ ^ 2 - partialZ eta z ρ ^ 2) +
        (partialR omega z ρ ^ 2 - partialZ omega z ρ ^ 2)) / eta z ρ ^ 2
  /-- Axis rod asymptotic $\lim_{\rho \to 0^+} \rho \partial_\rho \eta(z, \rho) / \eta(z, \rho)
  = 2$ along the symmetry axis $z \in (-L/2, -m) \cup (m, L/2)$ (Weinstein 1992, Section 5). -/
  axis_rod_asymptotics : ∀ z,
    z ∈ Ioo (-period / 2) (-horizonHalfLength) ∪ Ioo horizonHalfLength (period / 2) →
      Tendsto (fun ρ ↦ ρ * (partialR eta z ρ / eta z ρ)) (𝓝[>] 0) (𝓝 2)
  /-- Horizon rod asymptotic $\lim_{\rho \to 0^+} \rho \partial_\rho \eta(z, \rho) / \eta(z, \rho)
  = 0$ along the horizon rod $z \in (-m, m)$ (Weinstein 1992, Section 5). -/
  horizon_rod_asymptotics : ∀ z ∈ Ioo (-horizonHalfLength) horizonHalfLength,
    Tendsto (fun ρ ↦ ρ * (partialR eta z ρ / eta z ρ)) (𝓝[>] 0) (𝓝 0)
  /-- Uniform bound on $|\rho \partial_\rho \eta / \eta|$ near $\rho = 0^+$ for dominated
  convergence. -/
  rod_asymptotics_uniform_bound : ∃ ρ_b > 0, ∃ C_b ≥ 0,
    ∀ ρ ∈ Ioo 0 ρ_b, ∀ z ∈ Icc (-period / 2) (period / 2),
      |ρ * (partialR eta z ρ / eta z ρ)| ≤ C_b
  /-- Finite $q$-distance to the inner boundary $\partial S = S^1_L \times \{0\}$ along a radial
  ray $\rho \in (0, 1)$. -/
  bdy_integrable : ∃ z₀, IntegrableOn (fun ρ ↦ exp (gamma z₀ ρ)) (Ioo 0 1)
  /-- Metric completeness at infinity of the quotient 2-metric
  $q = e^{2\gamma}(dz^2 + d\rho^2)$ (Theorem 1, `SBHNST_revised.tex:301`): every $C^1$ path in
  $S$ from a base circle $\{\rho = \rho_0\}$ reaching $\{\rho \ge R\}$ has $q$-length tending to
  $+\infty$ as $R \to +\infty$. -/
  q_complete_at_infinity : ∀ ρ₀ > 0, ∀ M > 0, ∃ R > ρ₀, ∀ σ : ℝ → ℝ × ℝ,
    ContDiffOn ℝ 1 σ (Icc 0 1) → (∀ t ∈ Icc 0 1, 0 < (σ t).2) →
      (σ 0).2 = ρ₀ → R ≤ (σ 1).2 → M ≤ conformalArcLength gamma σ
  /-- Non-zero Komar angular momentum $J \ne 0$. -/
  angularMomentum_ne_zero : angularMomentum ≠ 0

namespace PeriodicStationaryAxisymmetricBlackHole

variable (bh : PeriodicStationaryAxisymmetricBlackHole)

theorem eta_continuous : ContinuousOn (Function.uncurry bh.eta) (univ ×ˢ Ioi 0) :=
  bh.eta_smooth.continuousOn

theorem omega_continuous : ContinuousOn (Function.uncurry bh.omega) (univ ×ˢ Ioi 0) :=
  bh.omega_smooth.continuousOn

theorem gamma_continuous : ContinuousOn (Function.uncurry bh.gamma) (univ ×ˢ Ioi 0) :=
  bh.gamma_smooth.continuousOn

theorem eta_continuous_z {ρ : ℝ} (hρ : 0 < ρ) : Continuous (fun z ↦ bh.eta z ρ) :=
  bh.eta_continuous.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ ↦ ⟨trivial, hρ⟩)

theorem omega_continuous_z {ρ : ℝ} (hρ : 0 < ρ) : Continuous (fun z ↦ bh.omega z ρ) :=
  bh.omega_continuous.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ ↦ ⟨trivial, hρ⟩)

theorem gamma_continuous_z {ρ : ℝ} (hρ : 0 < ρ) : Continuous (fun z ↦ bh.gamma z ρ) :=
  bh.gamma_continuous.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ ↦ ⟨trivial, hρ⟩)

theorem eta_diff_z (z ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ (fun t ↦ bh.eta t ρ) z :=
  (hasDerivAt_z_fderiv_of_contDiffOn bh.eta_smooth hρ).differentiableAt

theorem eta_diff_zz (z ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (deriv (fun t ↦ bh.eta t ρ)) z :=
  (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ bh.eta_smooth) hρ).differentiableAt

theorem eta_diff_r (z ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ (fun r ↦ bh.eta z r) ρ :=
  (hasDerivAt_r_fderiv_of_contDiffOn bh.eta_smooth hρ).differentiableAt

theorem eta_diff_rr (z ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (deriv (fun r ↦ bh.eta z r)) ρ :=
  (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR bh.eta_smooth) hρ).differentiableAt

theorem eta_ray_diff (z_c ρ_c dz dρ s : ℝ) (hpos : 0 < ρ_c + s * dρ) :
    DifferentiableAt ℝ (fun t ↦ bh.eta (z_c + t * dz) (ρ_c + t * dρ)) s :=
  ray_differentiableAt_of_contDiffOn bh.eta_smooth z_c ρ_c dz dρ s hpos

theorem partialZ_eta_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialZ bh.eta z ρ) :=
  (contDiffOn_partialZ bh.eta_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem partialR_eta_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialR bh.eta z ρ) :=
  (contDiffOn_partialR bh.eta_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem partialRR_eta_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialRR bh.eta z ρ) :=
  (contDiffOn_partialRR bh.eta_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem omega_diff_z (z ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ (fun t ↦ bh.omega t ρ) z :=
  (hasDerivAt_z_fderiv_of_contDiffOn bh.omega_smooth hρ).differentiableAt

theorem omega_diff_zz (z ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (deriv (fun t ↦ bh.omega t ρ)) z :=
  (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ bh.omega_smooth) hρ).differentiableAt

theorem omega_diff_r (z ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ (fun r ↦ bh.omega z r) ρ :=
  (hasDerivAt_r_fderiv_of_contDiffOn bh.omega_smooth hρ).differentiableAt

theorem omega_diff_rr (z ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (deriv (fun r ↦ bh.omega z r)) ρ :=
  (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR bh.omega_smooth) hρ).differentiableAt

theorem partialZ_omega_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialZ bh.omega z ρ) :=
  (contDiffOn_partialZ bh.omega_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem partialR_omega_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialR bh.omega z ρ) :=
  (contDiffOn_partialR bh.omega_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem gamma_diff_z (z ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ (fun t ↦ bh.gamma t ρ) z :=
  (hasDerivAt_z_fderiv_of_contDiffOn bh.gamma_smooth hρ).differentiableAt

theorem gamma_diff_zz (z ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (deriv (fun t ↦ bh.gamma t ρ)) z :=
  (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ bh.gamma_smooth) hρ).differentiableAt

theorem gamma_diff_r (z ρ : ℝ) (hρ : 0 < ρ) : DifferentiableAt ℝ (fun r ↦ bh.gamma z r) ρ :=
  (hasDerivAt_r_fderiv_of_contDiffOn bh.gamma_smooth hρ).differentiableAt

theorem gamma_diff_rr (z ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (deriv (fun r ↦ bh.gamma z r)) ρ :=
  (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR bh.gamma_smooth) hρ).differentiableAt

theorem partialZ_gamma_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialZ bh.gamma z ρ) :=
  (contDiffOn_partialZ bh.gamma_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem partialR_gamma_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialR bh.gamma z ρ) :=
  (contDiffOn_partialR bh.gamma_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

theorem partialRR_gamma_continuous_z (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialRR bh.gamma z ρ) :=
  (contDiffOn_partialRR bh.gamma_smooth).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hρ⟩)

/-- Local uniform bound on $|\partial_\rho \eta|$, $|\partial_{\rho\rho} \eta|$, and $\eta^{-1}$ on
compact strips $[-L/2, L/2] \times [\rho - \delta, \rho + \delta]$, derived from smoothness and
positivity of $\eta$. -/
theorem eta_deriv_loc_bdd (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∃ M > 0,
      ∀ r ∈ Ioo (ρ - δ) (ρ + δ), 0 < r → ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
        |partialR bh.eta z r| ≤ M ∧ |partialRR bh.eta z r| ≤ M ∧ M⁻¹ ≤ bh.eta z r := by
  have hL : 0 < bh.period := bh.period_pos
  set δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  set K : Set (ℝ × ℝ) := Icc (-bh.period / 2) (bh.period / 2) ×ˢ Icc (ρ - δ) (ρ + δ)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ univ ×ˢ Ioi 0 := fun p hp ↦ by
    refine ⟨trivial, ?_⟩
    rw [mem_Ioi]
    have hp2 : ρ - δ ≤ p.2 := hp.2.1
    dsimp only [δ] at hp2
    linarith
  have hK_ne : K.Nonempty := ⟨(0, ρ), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ |partialR bh.eta p.1 p.2|) K :=
    continuous_abs.comp_continuousOn ((contDiffOn_partialR bh.eta_smooth).continuousOn.mono hK_sub)
  have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ |partialRR bh.eta p.1 p.2|) K :=
    continuous_abs.comp_continuousOn
      ((contDiffOn_partialRR bh.eta_smooth).continuousOn.mono hK_sub)
  have hc3 : ContinuousOn (fun p : ℝ × ℝ ↦ (bh.eta p.1 p.2)⁻¹) K :=
    (bh.eta_continuous.mono hK_sub).inv₀ fun p hp ↦ (bh.eta_pos p.1 p.2 (hK_sub hp).2).ne'
  obtain ⟨p₁, _, hp₁⟩ := hK_comp.exists_isMaxOn hK_ne hc1
  obtain ⟨p₂, _, hp₂⟩ := hK_comp.exists_isMaxOn hK_ne hc2
  obtain ⟨p₃, _, hp₃⟩ := hK_comp.exists_isMaxOn hK_ne hc3
  set M : ℝ := max 1 (max (|partialR bh.eta p₁.1 p₁.2|)
    (max (|partialRR bh.eta p₂.1 p₂.2|) ((bh.eta p₃.1 p₃.2)⁻¹)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ, hδ, M, hM_pos, fun r hr hr_pos z hz ↦ ?_⟩
  have hmem : (z, r) ∈ K := ⟨hz, Ioo_subset_Icc_self hr⟩
  have hb1 : |partialR bh.eta z r| ≤ M :=
    (hp₁ hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb2 : |partialRR bh.eta z r| ≤ M :=
    (hp₂ hmem).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb3_inv : (bh.eta z r)⁻¹ ≤ M :=
    (hp₃ hmem).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have heta_pos : 0 < bh.eta z r := bh.eta_pos z r hr_pos
  have hb3 : M⁻¹ ≤ bh.eta z r := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr heta_pos) hb3_inv
  exact ⟨hb1, hb2, hb3⟩

/-- $L$-periodicity of $\partial_z \omega$ in $z$. -/
theorem partialZ_omega_periodic (z ρ : ℝ) (hρ : 0 < ρ) :
    partialZ bh.omega (z + bh.period) ρ = partialZ bh.omega z ρ := by
  have hd1 := ((bh.omega_diff_z (z + bh.period) ρ hρ).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const bh.period)).deriv
  rw [mul_one] at hd1
  have hfun : (fun t ↦ bh.omega (t + bh.period) ρ) =
      (fun t ↦ bh.omega t ρ + 8 * bh.angularMomentum) :=
    funext fun t ↦ bh.omega_shift_period t ρ
  change deriv (fun t ↦ bh.omega (t + bh.period) ρ) z = _ at hd1
  rw [hfun, deriv_add_const] at hd1
  exact hd1.symm

/-- $L$-periodicity of $\partial_\rho \omega$ in $z$. -/
theorem partialR_omega_periodic (z ρ : ℝ) :
    partialR bh.omega (z + bh.period) ρ = partialR bh.omega z ρ := by
  rw [partialR_def, partialR_def]
  have hfun : (fun r ↦ bh.omega (z + bh.period) r) =
      (fun r ↦ bh.omega z r + 8 * bh.angularMomentum) :=
    funext fun r ↦ bh.omega_shift_period z r
  rw [hfun, deriv_add_const]

/-- **Komar angular momentum integral identity** (Section 2.1, eq. (27)):
$J = \frac{1}{8} \int_{-L/2}^{L/2} \partial_z \omega(z, \rho)\,dz$ for every $\rho > 0$. -/
theorem angularMomentum_eq {ρ : ℝ} (hρ : 0 < ρ) :
    bh.angularMomentum =
      (1 / 8) * ∫ z in (-bh.period / 2)..(bh.period / 2), partialZ bh.omega z ρ := by
  have hint : IntervalIntegrable (fun z ↦ partialZ bh.omega z ρ)
      volume (-bh.period / 2) (bh.period / 2) :=
    (bh.partialZ_omega_continuous_z ρ hρ).intervalIntegrable _ _
  unfold partialZ at hint ⊢
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ (bh.omega_diff_z z ρ hρ).hasDerivAt) hint]
  have hper := bh.omega_shift_period (-bh.period / 2) ρ
  have harg : -bh.period / 2 + bh.period = bh.period / 2 := by ring
  rw [harg] at hper
  linarith

/-- Scale-invariant period-to-mass ratio $L / m > 2$. -/
noncomputable def periodMassRatio : ℝ := bh.period / bh.horizonHalfLength

theorem periodMassRatio_def : bh.periodMassRatio = bh.period / bh.horizonHalfLength := rfl

theorem two_lt_periodMassRatio : 2 < bh.periodMassRatio :=
  (lt_div_iff₀ bh.horizonHalfLength_pos).mpr bh.two_mul_horizonHalfLength_lt_period

/-- Harmonic-map energy / rescaled Gaussian curvature density
$\kappa = e^{-2\gamma} (|\nabla\omega|^2 + |\nabla\eta|^2) / \eta^2 \ge 0$
of the quotient 2-metric $q = e^{2\gamma}(dz^2 + d\rho^2)$ (`\label{REE3}`, eq. (15)). -/
noncomputable def gaussianCurvature (z ρ : ℝ) : ℝ :=
  exp (-2 * bh.gamma z ρ) *
    ((partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2 +
      partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) / bh.eta z ρ ^ 2)

theorem gaussianCurvature_def (z ρ : ℝ) :
    bh.gaussianCurvature z ρ =
      exp (-2 * bh.gamma z ρ) *
        ((partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2 +
          partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) / bh.eta z ρ ^ 2) := rfl

theorem gaussianCurvature_nonneg {z ρ : ℝ} : 0 ≤ bh.gaussianCurvature z ρ := by
  unfold gaussianCurvature
  positivity

/-- Auxiliary Weyl--Papapetrou potential $x(z, \rho) := \ln(\eta(z, \rho) / \rho)$ for $\rho > 0$
(Section 2.1, eq. (17)). -/
noncomputable def xPotential (z ρ : ℝ) : ℝ :=
  log (bh.eta z ρ / ρ)

theorem xPotential_def (z ρ : ℝ) : bh.xPotential z ρ = log (bh.eta z ρ / ρ) := rfl

/-- Circle infimum profile $\underline{x}(\rho) := \inf_{z \in [-L/2, L/2]} x(z, \rho)$
(Section 2.1, eq. (18)). -/
noncomputable def xCircleInf (ρ : ℝ) : ℝ :=
  sInf ((fun z ↦ bh.xPotential z ρ) '' Icc (-bh.period / 2) (bh.period / 2))

/-- Algebraic identity $V(z, \rho) = (\rho - \rho^{-1} W(z, \rho)^2) e^{-x(z, \rho)}$
(Section 2.1, line 488). -/
theorem lapseV_eq_xPotential {z ρ : ℝ} (hρ : 0 < ρ) :
    bh.lapseV z ρ = (ρ - ρ⁻¹ * bh.shiftW z ρ ^ 2) * exp (-bh.xPotential z ρ) := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  unfold xPotential
  rw [exp_neg, exp_log (div_pos heta hρ), inv_div, bh.lapseV_eq z ρ hρ]
  field_simp [hρ.ne', heta.ne']

theorem xPotential_periodic (z ρ : ℝ) :
    bh.xPotential (z + bh.period) ρ = bh.xPotential z ρ := by
  unfold xPotential
  rw [bh.eta_periodic]

theorem xPotential_continuousOn :
    ContinuousOn (Function.uncurry bh.xPotential) (univ ×ˢ Ioi 0) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ bh.eta p.1 p.2 / p.2) (univ ×ˢ Ioi 0) :=
    bh.eta_continuous.div continuous_snd.continuousOn (fun p hp ↦ hp.2.ne')
  refine ContinuousOn.log hnum (fun p hp ↦ ?_)
  exact (div_pos (bh.eta_pos p.1 p.2 hp.2) hp.2).ne'

theorem xPotential_continuous_z {ρ : ℝ} (hρ : 0 < ρ) : Continuous (fun z ↦ bh.xPotential z ρ) :=
  bh.xPotential_continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ ↦ ⟨trivial, hρ⟩)

theorem hasDerivAt_xPotential_z {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ bh.xPotential t ρ) (partialZ bh.eta z ρ / bh.eta z ρ) z := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have h1 : HasDerivAt (fun t ↦ bh.eta t ρ / ρ) (partialZ bh.eta z ρ / ρ) z :=
    (bh.eta_diff_z z ρ hρ).hasDerivAt.div_const ρ
  have h2 := h1.log (div_pos heta hρ).ne'
  convert h2 using 1
  · rfl
  · field_simp [hρ.ne', heta.ne']

theorem partialZ_xPotential_eq {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZ bh.xPotential z ρ = partialZ bh.eta z ρ / bh.eta z ρ :=
  (bh.hasDerivAt_xPotential_z hρ).deriv

theorem hasDerivAt_partialZ_xPotential_z {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ partialZ bh.xPotential t ρ)
      (partialZZ bh.eta z ρ / bh.eta z ρ - (partialZ bh.eta z ρ / bh.eta z ρ) ^ 2) z := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have h_eq : (fun t ↦ partialZ bh.xPotential t ρ) =
      (fun t ↦ partialZ bh.eta t ρ / bh.eta t ρ) :=
    funext fun t ↦ bh.partialZ_xPotential_eq hρ
  rw [h_eq]
  have hd := (bh.eta_diff_zz z ρ hρ).hasDerivAt.div (bh.eta_diff_z z ρ hρ).hasDerivAt heta.ne'
  have hpz : partialZ bh.eta z ρ = deriv (fun t ↦ bh.eta t ρ) z := rfl
  have hpzz : partialZZ bh.eta z ρ = deriv (deriv (fun t ↦ bh.eta t ρ)) z := rfl
  convert hd using 1
  · ext t; rfl
  · rw [hpz, hpzz]
    field_simp [heta.ne']

theorem partialZZ_xPotential_eq {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZZ bh.xPotential z ρ =
      partialZZ bh.eta z ρ / bh.eta z ρ - (partialZ bh.eta z ρ / bh.eta z ρ) ^ 2 :=
  (bh.hasDerivAt_partialZ_xPotential_z hρ).deriv

theorem hasDerivAt_xPotential_r {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ bh.xPotential z r) (partialR bh.eta z ρ / bh.eta z ρ - ρ⁻¹) ρ := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have h1 : HasDerivAt (fun r ↦ bh.eta z r / r)
      ((partialR bh.eta z ρ * ρ - bh.eta z ρ * 1) / ρ ^ 2) ρ :=
    (bh.eta_diff_r z ρ hρ).hasDerivAt.div (hasDerivAt_id ρ) hρ.ne'
  have h2 := h1.log (div_pos heta hρ).ne'
  convert h2 using 1
  · rfl
  · field_simp [hρ.ne', heta.ne']

theorem partialR_xPotential_eq {z ρ : ℝ} (hρ : 0 < ρ) :
    partialR bh.xPotential z ρ = partialR bh.eta z ρ / bh.eta z ρ - ρ⁻¹ :=
  (bh.hasDerivAt_xPotential_r hρ).deriv

theorem hasDerivAt_partialR_xPotential_r {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ partialR bh.xPotential z r)
      (partialRR bh.eta z ρ / bh.eta z ρ - (partialR bh.eta z ρ / bh.eta z ρ) ^ 2 +
        ρ⁻¹ ^ 2) ρ := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have h_pos_nhds : ∀ᶠ r in 𝓝 ρ, 0 < r :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hρ
  have h_eq : (fun r ↦ partialR bh.xPotential z r) =ᶠ[𝓝 ρ]
      (fun r ↦ partialR bh.eta z r / bh.eta z r - r⁻¹) := by
    filter_upwards [h_pos_nhds] with r hr
    exact bh.partialR_xPotential_eq hr
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hd1 := (bh.eta_diff_rr z ρ hρ).hasDerivAt.div (bh.eta_diff_r z ρ hρ).hasDerivAt heta.ne'
  have hd2 := hasDerivAt_inv hρ.ne'
  have hpr : partialR bh.eta z ρ = deriv (fun r ↦ bh.eta z r) ρ := rfl
  have hprr : partialRR bh.eta z ρ = deriv (deriv (fun r ↦ bh.eta z r)) ρ := rfl
  convert hd1.sub hd2 using 1
  · ext r; rfl
  · rw [hpr, hprr]
    field_simp [heta.ne', hρ.ne']
    ring

theorem partialRR_xPotential_eq {z ρ : ℝ} (hρ : 0 < ρ) :
    partialRR bh.xPotential z ρ =
      partialRR bh.eta z ρ / bh.eta z ρ - (partialR bh.eta z ρ / bh.eta z ρ) ^ 2 + ρ⁻¹ ^ 2 :=
  (bh.hasDerivAt_partialR_xPotential_r hρ).deriv

/-- **Reduced PDE for $x = \ln(\eta/\rho)$ (`\label{xEQ}`, eq. (16))**:
$$x_{zz} + x_{\rho\rho} + \frac{1}{\rho} x_\rho =
-\frac{(\omega_z^2 + \omega_\rho^2) e^{-2x}}{\rho^2} \le 0.$$ -/
theorem cylindricalDriftLaplacian_xPotential {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.xPotential z ρ =
      -((partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2) *
        exp (-2 * bh.xPotential z ρ)) / ρ ^ 2 := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hexp : exp (-2 * bh.xPotential z ρ) = ρ ^ 2 / bh.eta z ρ ^ 2 := by
    unfold xPotential
    have h1 : -2 * log (bh.eta z ρ / ρ) = log ((ρ / bh.eta z ρ) ^ 2) := by
      rw [log_pow, log_div hρ.ne' heta.ne', log_div heta.ne' hρ.ne']
      ring
    rw [h1, exp_log (sq_pos_of_pos (div_pos hρ heta)), div_pow]
  have hree := bh.reduced_einstein_eta z ρ hρ
  rw [cylindricalDriftLaplacian_def] at hree ⊢
  rw [bh.partialZZ_xPotential_eq hρ, bh.partialRR_xPotential_eq hρ,
    bh.partialR_xPotential_eq hρ, hexp]
  have hlin : partialZZ bh.eta z ρ + partialRR bh.eta z ρ + ρ⁻¹ * partialR bh.eta z ρ =
      ((partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) -
        (partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2)) / bh.eta z ρ := hree
  calc partialZZ bh.eta z ρ / bh.eta z ρ - (partialZ bh.eta z ρ / bh.eta z ρ) ^ 2 +
        (partialRR bh.eta z ρ / bh.eta z ρ - (partialR bh.eta z ρ / bh.eta z ρ) ^ 2 + ρ⁻¹ ^ 2) +
        ρ⁻¹ * (partialR bh.eta z ρ / bh.eta z ρ - ρ⁻¹)
      = (partialZZ bh.eta z ρ + partialRR bh.eta z ρ + ρ⁻¹ * partialR bh.eta z ρ) / bh.eta z ρ -
          (partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) / bh.eta z ρ ^ 2 := by
        field_simp [heta.ne', hρ.ne']
        ring
    _ = -((partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2) *
          (ρ ^ 2 / bh.eta z ρ ^ 2)) / ρ ^ 2 := by
        rw [hlin]
        field_simp [heta.ne', hρ.ne']
        ring

theorem cylindricalDriftLaplacian_xPotential_nonpos {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.xPotential z ρ ≤ 0 := by
  rw [bh.cylindricalDriftLaplacian_xPotential hρ]
  have hnum : 0 ≤ (partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2) *
      exp (-2 * bh.xPotential z ρ) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg ρ)

/-- Radial flux $\Phi(\rho) := \rho \int_{-L/2}^{L/2} \partial_\rho x(z, \rho)\,dz$
(Section 2.1, eq. (17)). -/
noncomputable def radialFlux (ρ : ℝ) : ℝ :=
  ρ * ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z ρ

private lemma hasDerivAt_integral_partialR_xPotential {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt
      (fun r ↦ ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z r)
      (∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.xPotential z ρ) ρ := by
  obtain ⟨δ, hδ, M, hM_pos, hM⟩ := bh.eta_deriv_loc_bdd ρ hρ
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hδ' : 0 < min δ (ρ / 2) := lt_min hδ (half_pos hρ)
  have hc_dR : ∀ r, 0 < r → Continuous (fun z ↦ partialR bh.xPotential z r) := by
    intro r hr
    have heq : (fun z ↦ partialR bh.xPotential z r) =
        (fun z ↦ partialR bh.eta z r / bh.eta z r - r⁻¹) :=
      funext fun z ↦ bh.partialR_xPotential_eq hr
    rw [heq]
    exact ((bh.partialR_eta_continuous_z r hr).div
      (bh.eta_continuous_z hr) (fun z ↦ (bh.eta_pos z r hr).ne')).sub continuous_const
  refine hasDerivAt_intervalIntegral_of_dominated
    (F := fun r z ↦ partialR bh.xPotential z r) (F' := fun r z ↦ partialRR bh.xPotential z r)
    (a := -bh.period / 2) (b := bh.period / 2) (C := M * M + (M * M) ^ 2 + (2 / ρ) ^ 2)
    (by linarith [bh.period_pos]) hδ'
    (by filter_upwards [Ioi_mem_nhds hρ] with r hr; exact (hc_dR r hr).aestronglyMeasurable)
    ((hc_dR ρ hρ).intervalIntegrable _ _) ?_ ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have heq : (fun z ↦ partialRR bh.xPotential z ρ) =
        (fun z ↦ partialRR bh.eta z ρ / bh.eta z ρ -
          (partialR bh.eta z ρ / bh.eta z ρ) ^ 2 + ρ⁻¹ ^ 2) :=
      funext fun z ↦ bh.partialRR_xPotential_eq hρ
    rw [heq]
    have hc1 := (bh.partialRR_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')
    have hc2 := ((bh.partialR_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')).pow 2
    exact (hc1.sub hc2).add continuous_const
  · intro z hz r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hr_pos : 0 < r := by linarith [min_le_right δ (ρ / 2)]
    have hr_mem : r ∈ Ioo (ρ - δ) (ρ + δ) :=
      ⟨by linarith [min_le_left δ (ρ / 2)], by linarith [min_le_left δ (ρ / 2)]⟩
    obtain ⟨hR1, hR2, hE⟩ := hM r hr_mem hr_pos z (Ioc_subset_Icc_self hz)
    have heta_pos : 0 < bh.eta z r := bh.eta_pos z r hr_pos
    have hinv_eta : (bh.eta z r)⁻¹ ≤ M := by
      simpa only [inv_inv] using inv_anti₀ hMinv_pos hE
    have hinv_r : r⁻¹ ≤ 2 / ρ := by
      rw [inv_le_comm₀ hr_pos (by positivity)]
      have hinv2 : (2 / ρ)⁻¹ = ρ / 2 := by field_simp
      linarith [min_le_right δ (ρ / 2)]
    rw [Real.norm_eq_abs, bh.partialRR_xPotential_eq hr_pos]
    have hterm1 : |partialRR bh.eta z r / bh.eta z r| ≤ M * M := by
      rw [abs_div, abs_of_pos heta_pos, div_eq_mul_inv]
      exact mul_le_mul hR2 hinv_eta (inv_nonneg.mpr heta_pos.le) hM_pos.le
    have hterm2 : |(partialR bh.eta z r / bh.eta z r) ^ 2| ≤ (M * M) ^ 2 := by
      rw [abs_pow, abs_div, abs_of_pos heta_pos, div_eq_mul_inv]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr heta_pos.le))
        (mul_le_mul hR1 hinv_eta (inv_nonneg.mpr heta_pos.le) hM_pos.le) 2
    have hterm3 : |r⁻¹ ^ 2| ≤ (2 / ρ) ^ 2 := by
      rw [abs_pow, abs_of_pos (inv_pos.mpr hr_pos)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hinv_r 2
    have habs1 := abs_add_le
      (partialRR bh.eta z r / bh.eta z r - (partialR bh.eta z r / bh.eta z r) ^ 2) (r⁻¹ ^ 2)
    have habs2 := abs_sub
      (partialRR bh.eta z r / bh.eta z r) ((partialR bh.eta z r / bh.eta z r) ^ 2)
    linarith
  · intro z _ r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hr_pos : 0 < r := by linarith [min_le_right δ (ρ / 2)]
    rw [bh.partialRR_xPotential_eq hr_pos]
    exact bh.hasDerivAt_partialR_xPotential_r hr_pos

/-- Monotonicity of the radial flux $\Phi(\rho) = \rho \int_{-L/2}^{L/2} \partial_\rho x\,dz$:
because $\Delta_{\ln\rho} x \le 0$ and $x$ is $L$-periodic in $z$, $\Phi'(\rho) \le 0$, so
$\Phi(\rho_2) \le \Phi(\rho_1)$ for $0 < \rho_1 \le \rho_2$. -/
theorem radialFlux_antitone : AntitoneOn bh.radialFlux (Ioi 0) := by
  have hdiff : DifferentiableOn ℝ bh.radialFlux (Ioi 0) := fun ρ hρ ↦
    ((hasDerivAt_id ρ).mul
      (bh.hasDerivAt_integral_partialR_xPotential hρ)).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff.continuousOn
    (hdiff.mono interior_subset) ?_
  intro ρ hρ
  rw [interior_Ioi] at hρ
  have hmul : HasDerivAt bh.radialFlux
      (1 * (∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z ρ) +
        ρ * ∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.xPotential z ρ) ρ :=
    (hasDerivAt_id ρ).mul (bh.hasDerivAt_integral_partialR_xPotential hρ)
  rw [hmul.deriv]
  simp only [one_mul]
  have hint_r : IntervalIntegrable (fun z ↦ partialR bh.xPotential z ρ)
      volume (-bh.period / 2) (bh.period / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    have heq : (fun z ↦ partialR bh.xPotential z ρ) =
        (fun z ↦ partialR bh.eta z ρ / bh.eta z ρ - ρ⁻¹) :=
      funext fun z ↦ bh.partialR_xPotential_eq hρ
    rw [heq]
    exact ((bh.partialR_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')).sub continuous_const
  have hint_rr : IntervalIntegrable (fun z ↦ partialRR bh.xPotential z ρ)
      volume (-bh.period / 2) (bh.period / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    have heq : (fun z ↦ partialRR bh.xPotential z ρ) =
        (fun z ↦ partialRR bh.eta z ρ / bh.eta z ρ -
          (partialR bh.eta z ρ / bh.eta z ρ) ^ 2 + ρ⁻¹ ^ 2) :=
      funext fun z ↦ bh.partialRR_xPotential_eq hρ
    rw [heq]
    have hc1 := (bh.partialRR_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')
    have hc2 := ((bh.partialR_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')).pow 2
    exact (hc1.sub hc2).add continuous_const
  have hint_zz : IntervalIntegrable (fun z ↦ partialZZ bh.xPotential z ρ)
      volume (-bh.period / 2) (bh.period / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    have heq : (fun z ↦ partialZZ bh.xPotential z ρ) =
        (fun z ↦ partialZZ bh.eta z ρ / bh.eta z ρ -
          (partialZ bh.eta z ρ / bh.eta z ρ) ^ 2) :=
      funext fun z ↦ bh.partialZZ_xPotential_eq hρ
    rw [heq]
    have hzz_cont : Continuous (fun z ↦ partialZZ bh.eta z ρ) := by
      have h_eq2 : (fun z ↦ partialZZ bh.eta z ρ) =
          (fun z ↦ ((partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) -
            (partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2)) / bh.eta z ρ -
            partialRR bh.eta z ρ - ρ⁻¹ * partialR bh.eta z ρ) := by
        ext z
        have hree := bh.reduced_einstein_eta z ρ hρ
        rw [cylindricalDriftLaplacian_def] at hree
        linarith
      rw [h_eq2]
      have hc_num := (((bh.partialZ_eta_continuous_z ρ hρ).pow 2).add
        ((bh.partialR_eta_continuous_z ρ hρ).pow 2)).sub
        (((bh.partialZ_omega_continuous_z ρ hρ).pow 2).add
          ((bh.partialR_omega_continuous_z ρ hρ).pow 2))
      exact ((hc_num.div (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')).sub
        (bh.partialRR_eta_continuous_z ρ hρ)).sub
        (continuous_const.mul (bh.partialR_eta_continuous_z ρ hρ))
    have hc_z := (bh.partialZ_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')
    exact (hzz_cont.div (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')).sub
      (hc_z.pow 2)
  have hzz_zero :
      (∫ z in (-bh.period / 2)..(bh.period / 2), partialZZ bh.xPotential z ρ) = 0 := by
    have h_eq_zz : (fun z ↦ partialZZ bh.xPotential z ρ) =
        (fun z ↦ partialZZ bh.eta z ρ / bh.eta z ρ - (partialZ bh.eta z ρ / bh.eta z ρ) ^ 2) :=
      funext fun z ↦ bh.partialZZ_xPotential_eq hρ
    rw [h_eq_zz, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ bh.hasDerivAt_partialZ_xPotential_z hρ) (h_eq_zz ▸ hint_zz)]
    have hper_dz : partialZ bh.xPotential (bh.period / 2) ρ =
        partialZ bh.xPotential (-bh.period / 2) ρ := by
      have h1 := ((bh.hasDerivAt_xPotential_z (z := -bh.period / 2 + bh.period) hρ).comp
        (-bh.period / 2) ((hasDerivAt_id (-bh.period / 2)).add_const bh.period)).deriv
      have h2 : (-bh.period / 2 : ℝ) + bh.period = bh.period / 2 := by ring
      rw [h2, mul_one] at h1
      have h3 : (fun t ↦ bh.xPotential (t + bh.period) ρ) = (fun t ↦ bh.xPotential t ρ) :=
        funext fun t ↦ bh.xPotential_periodic t ρ
      change deriv (fun t ↦ bh.xPotential (t + bh.period) ρ) (-bh.period / 2) = _ at h1
      rw [h3, ← partialZ_def, ← bh.partialZ_xPotential_eq hρ] at h1
      exact h1.symm
    rw [hper_dz, sub_self]
  have hsum_nonpos : (∫ z in (-bh.period / 2)..(bh.period / 2),
      (partialR bh.xPotential z ρ + ρ * partialRR bh.xPotential z ρ)) ≤ 0 := by
    have hle_pt : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
        partialR bh.xPotential z ρ + ρ * partialRR bh.xPotential z ρ ≤
          -ρ * partialZZ bh.xPotential z ρ := by
      intro z _
      have hL := bh.cylindricalDriftLaplacian_xPotential_nonpos (z := z) hρ
      rw [cylindricalDriftLaplacian_def] at hL
      have hmul_L := mul_le_mul_of_nonneg_left hL hρ.le
      rw [mul_zero] at hmul_L
      have hsimp : ρ * (partialZZ bh.xPotential z ρ + partialRR bh.xPotential z ρ +
          ρ⁻¹ * partialR bh.xPotential z ρ) =
          ρ * partialZZ bh.xPotential z ρ +
            (partialR bh.xPotential z ρ + ρ * partialRR bh.xPotential z ρ) := by
        field_simp [hρ.ne']
        ring
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith [bh.period_pos])
      (hint_r.add (hint_rr.const_mul ρ)) (hint_zz.const_mul (-ρ)) hle_pt
    rw [intervalIntegral.integral_const_mul, hzz_zero, mul_zero] at hmono
    exact hmono
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_r (hint_rr.const_mul ρ)]
  exact hsum_nonpos

/-- Boundary limit $\lim_{\rho \to 0^+} \Phi(\rho) = L - 4m$ derived from the axis and horizon
rod asymptotics via Lebesgue's Dominated Convergence Theorem (Section 2.1, eq. (18)). -/
theorem tendsto_radialFlux_zero :
    Tendsto bh.radialFlux (𝓝[>] 0) (𝓝 (bh.period - 4 * bh.horizonHalfLength)) := by
  obtain ⟨ρ_b, hρ_b, C_b, hC_b, hbound⟩ := bh.rod_asymptotics_uniform_bound
  let g_lim : ℝ → ℝ := fun z ↦ if |z| < bh.horizonHalfLength then -1 else 1
  have h_eq_int : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      bh.radialFlux ρ = ∫ z in (-bh.period / 2)..(bh.period / 2),
        (ρ * (partialR bh.eta z ρ / bh.eta z ρ) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    unfold radialFlux
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [bh.partialR_xPotential_eq hρ]
    field_simp [hρ.ne']
  have h_tendsto_int : Tendsto
      (fun ρ ↦ ∫ z in (-bh.period / 2)..(bh.period / 2),
        (ρ * (partialR bh.eta z ρ / bh.eta z ρ) - 1))
      (𝓝[>] 0)
      (𝓝 (∫ z in (-bh.period / 2)..(bh.period / 2), g_lim z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_b + 1) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.mul ((bh.partialR_eta_continuous_z ρ hρ).div
        (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne'))).sub continuous_const
    · filter_upwards [Ioo_mem_nhdsGT hρ_b] with ρ hρ
      rw [uIoc_of_le (by linarith [bh.period_pos])]
      refine Eventually.of_forall fun z hz ↦ ?_
      rw [Real.norm_eq_abs]
      have hb := hbound ρ hρ z (Ioc_subset_Icc_self hz)
      linarith [abs_sub (ρ * (partialR bh.eta z ρ / bh.eta z ρ)) 1, (abs_one : |(1 : ℝ)| = 1)]
    · rw [uIoc_of_le (by linarith [bh.period_pos])]
      have hne_pts : ∀ᵐ z ∂volume, z ≠ -bh.period / 2 ∧ z ≠ -bh.horizonHalfLength ∧
          z ≠ bh.horizonHalfLength ∧ z ≠ bh.period / 2 := by
        refine Eventually.and (ae_iff.mpr (by simp))
          (Eventually.and (ae_iff.mpr (by simp))
            (Eventually.and (ae_iff.mpr (by simp)) (ae_iff.mpr (by simp))))
      filter_upwards [hne_pts] with z hne hz
      rcases hne with ⟨_, hne2, hne3, hne4⟩
      by_cases h_in_hor : |z| < bh.horizonHalfLength
      · have hz_hor : z ∈ Ioo (-bh.horizonHalfLength) bh.horizonHalfLength := abs_lt.mp h_in_hor
        have hlim := (bh.horizon_rod_asymptotics z hz_hor).sub_const (1 : ℝ)
        simp only [g_lim, h_in_hor, ↓reduceIte]
        convert hlim using 2
        ring
      · have hz_axis : z ∈ Ioo (-bh.period / 2) (-bh.horizonHalfLength) ∪
            Ioo bh.horizonHalfLength (bh.period / 2) := by
          rw [not_lt, le_abs] at h_in_hor
          rcases h_in_hor with hge | hle
          · right; exact ⟨lt_of_le_of_ne hge hne3.symm, lt_of_le_of_ne hz.2 hne4⟩
          · left; exact ⟨hz.1, lt_of_le_of_ne (by linarith) hne2⟩
        have hlim := (bh.axis_rod_asymptotics z hz_axis).sub_const (1 : ℝ)
        simp only [g_lim, h_in_hor, ↓reduceIte]
        convert hlim using 2
        ring
  have h_eval : (∫ z in (-bh.period / 2)..(bh.period / 2), g_lim z) =
      bh.period - 4 * bh.horizonHalfLength := by
    have hm : 0 < bh.horizonHalfLength := bh.horizonHalfLength_pos
    have hmL : bh.horizonHalfLength < bh.period / 2 := by
      linarith [bh.two_mul_horizonHalfLength_lt_period]
    have hg_meas : Measurable g_lim :=
      Measurable.ite (measurableSet_lt measurable_norm measurable_const)
        measurable_const measurable_const
    have hg_norm : ∀ z : ℝ, ‖g_lim z‖ ≤ 1 := fun z ↦ by
      dsimp only [g_lim]; split_ifs <;> norm_num
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g_lim volume a b := fun a b ↦ by
      rw [intervalIntegrable_iff]
      exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hg_meas.aestronglyMeasurable (Eventually.of_forall hg_norm)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := -bh.period / 2) (b := -bh.horizonHalfLength) (c := bh.period / 2)
      (hg_int _ _) (hg_int _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := -bh.horizonHalfLength) (b := bh.horizonHalfLength) (c := bh.period / 2)
      (hg_int _ _) (hg_int _ _)
    have hi1 : (∫ z in (-bh.period / 2)..(-bh.horizonHalfLength), g_lim z) =
        (∫ _ in (-bh.period / 2)..(-bh.horizonHalfLength), (1 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz ↦ ?_)
      rw [uIoc_of_le (by linarith)] at hz
      have hnot : ¬ |z| < bh.horizonHalfLength := by rw [not_lt, le_abs]; right; linarith [hz.2]
      simp only [g_lim, hnot, ↓reduceIte]
    have hi2 : (∫ z in (-bh.horizonHalfLength)..(bh.horizonHalfLength), g_lim z) =
        (∫ _ in (-bh.horizonHalfLength)..(bh.horizonHalfLength), (-1 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ z ∂volume, z ≠ bh.horizonHalfLength := ae_iff.mpr (by simp)
      filter_upwards [hne] with z hne hz
      rw [uIoc_of_le (by linarith)] at hz
      have hlt_z : |z| < bh.horizonHalfLength := abs_lt.mpr ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩
      simp only [g_lim, hlt_z, ↓reduceIte]
    have hi3 : (∫ z in (bh.horizonHalfLength)..(bh.period / 2), g_lim z) =
        (∫ _ in (bh.horizonHalfLength)..(bh.period / 2), (1 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz ↦ ?_)
      rw [uIoc_of_le (by linarith)] at hz
      have hnot : ¬ |z| < bh.horizonHalfLength := by rw [not_lt, le_abs]; left; linarith [hz.1]
      simp only [g_lim, hnot, ↓reduceIte]
    rw [← hsplit1, ← hsplit2, hi1, hi2, hi3, intervalIntegral.integral_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one, mul_neg_one]
    ring
  rw [h_eval] at h_tendsto_int
  exact h_tendsto_int.congr' (h_eq_int.mono fun _ h ↦ h.symm)

/-- **Monotonicity + horizon/axis boundary inequality (`\label{int_after_bdy_cond}`, eq. (18))**:
$$\rho \int_{-L/2}^{L/2} \partial_\rho x(z, \rho)\,dz \le L - 4m \qquad \forall \rho > 0.$$ -/
theorem radialFlux_le_period_sub_four_mass {ρ : ℝ} (hρ : 0 < ρ) :
    bh.radialFlux ρ ≤ bh.period - 4 * bh.horizonHalfLength := by
  refine ge_of_tendsto bh.tendsto_radialFlux_zero ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  exact bh.radialFlux_antitone hr.1 hρ hr.2.le

private lemma hasDerivAt_integral_xPotential {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun s ↦ ∫ z in (-bh.period / 2)..(bh.period / 2), bh.xPotential z s)
      (∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z r) r := by
  obtain ⟨δ, hδ, M, hM_pos, hM⟩ := bh.eta_deriv_loc_bdd r hr
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hδ' : 0 < min δ (r / 2) := lt_min hδ (half_pos hr)
  refine hasDerivAt_intervalIntegral_of_dominated
    (F := fun s z ↦ bh.xPotential z s) (F' := fun s z ↦ partialR bh.xPotential z s)
    (a := -bh.period / 2) (b := bh.period / 2) (C := M * M + 2 / r)
    (by linarith [bh.period_pos]) hδ'
    (by filter_upwards [Ioi_mem_nhds hr] with s hs
        exact (bh.xPotential_continuous_z hs).aestronglyMeasurable)
    ((bh.xPotential_continuous_z hr).intervalIntegrable _ _)
    ?_ ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have heq : (fun z ↦ partialR bh.xPotential z r) =
        (fun z ↦ partialR bh.eta z r / bh.eta z r - r⁻¹) :=
      funext fun z ↦ bh.partialR_xPotential_eq hr
    rw [heq]
    exact ((bh.partialR_eta_continuous_z r hr).div
      (bh.eta_continuous_z hr) (fun z ↦ (bh.eta_pos z r hr).ne')).sub continuous_const
  · intro z hz s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith [min_le_right δ (r / 2)]
    have hs_mem : s ∈ Ioo (r - δ) (r + δ) :=
      ⟨by linarith [min_le_left δ (r / 2)], by linarith [min_le_left δ (r / 2)]⟩
    obtain ⟨hR1, _, hE⟩ := hM s hs_mem hs_pos z (Ioc_subset_Icc_self hz)
    have heta_pos : 0 < bh.eta z s := bh.eta_pos z s hs_pos
    have hinv_eta : (bh.eta z s)⁻¹ ≤ M := by
      simpa only [inv_inv] using inv_anti₀ hMinv_pos hE
    have hinv_s : s⁻¹ ≤ 2 / r := by
      rw [inv_le_comm₀ hs_pos (by positivity)]
      have hinv2 : (2 / r)⁻¹ = r / 2 := by field_simp
      linarith [min_le_right δ (r / 2)]
    rw [Real.norm_eq_abs, bh.partialR_xPotential_eq hs_pos]
    have hterm1 : |partialR bh.eta z s / bh.eta z s| ≤ M * M := by
      rw [abs_div, abs_of_pos heta_pos, div_eq_mul_inv]
      exact mul_le_mul hR1 hinv_eta (inv_nonneg.mpr heta_pos.le) hM_pos.le
    have hterm2 : |s⁻¹| ≤ 2 / r := by rwa [abs_of_pos (inv_pos.mpr hs_pos)]
    linarith [abs_sub (partialR bh.eta z s / bh.eta z s) s⁻¹]
  · intro z _ s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith [min_le_right δ (r / 2)]
    rw [bh.partialR_xPotential_eq hs_pos]
    exact bh.hasDerivAt_xPotential_r hs_pos

/-- **Logarithmic upper bound on $\underline{x}(\rho)$ (Section 2.1, eq. (19))**:
for $0 < \rho_1 \le \rho$,
$$\underline{x}(\rho) \le \frac{1}{L}\int_{-L/2}^{L/2} x(z, \rho)\,dz \le
\left(1 - \frac{4m}{L}\right)\ln\left(\frac{\rho}{\rho_1}\right) +
\frac{1}{L}\int_{-L/2}^{L/2} x(z, \rho_1)\,dz.$$ -/
theorem xCircleInf_le_log_bound {ρ₁ ρ : ℝ} (hρ₁ : 0 < ρ₁) (h12 : ρ₁ ≤ ρ) :
    bh.xCircleInf ρ ≤
      (1 - 4 * bh.horizonHalfLength / bh.period) * log (ρ / ρ₁) +
        (1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), bh.xPotential z ρ₁ := by
  have hL : 0 < bh.period := bh.period_pos
  have hρ : 0 < ρ := lt_of_lt_of_le hρ₁ h12
  let meanX : ℝ → ℝ := fun r ↦
    (1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), bh.xPotential z r
  let ψ : ℝ → ℝ := fun r ↦ meanX r - (1 - 4 * bh.horizonHalfLength / bh.period) * log r
  have hψ_diff : DifferentiableOn ℝ ψ (Ioi 0) := fun r hr ↦
    (((bh.hasDerivAt_integral_xPotential hr).const_mul (1 / bh.period)).sub
      ((Real.hasDerivAt_log hr.ne').const_mul _)).differentiableAt.differentiableWithinAt
  have hψ_anti : AntitoneOn ψ (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hψ_diff.continuousOn
      (hψ_diff.mono interior_subset) ?_
    intro r hr
    rw [interior_Ioi] at hr
    have hd_ψ : HasDerivAt ψ
        ((1 / bh.period) * (∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z r) -
          (1 - 4 * bh.horizonHalfLength / bh.period) * r⁻¹) r :=
      ((bh.hasDerivAt_integral_xPotential hr).const_mul (1 / bh.period)).sub
        ((Real.hasDerivAt_log hr.ne').const_mul (1 - 4 * bh.horizonHalfLength / bh.period))
    rw [hd_ψ.deriv]
    have hflux := bh.radialFlux_le_period_sub_four_mass hr
    unfold radialFlux at hflux
    have h1 : (1 / bh.period) *
        (∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z r) =
        (r * ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.xPotential z r) /
          (bh.period * r) := by
      field_simp [hL.ne', hr.ne']
    have h2 : (1 - 4 * bh.horizonHalfLength / bh.period) * r⁻¹ =
        (bh.period - 4 * bh.horizonHalfLength) / (bh.period * r) := by
      field_simp [hL.ne', hr.ne']
    rw [h1, h2, sub_nonpos]
    exact div_le_div_of_nonneg_right hflux (mul_pos hL hr).le
  have hψ_le := hψ_anti hρ₁ hρ h12
  have hinf_le_mean : bh.xCircleInf ρ ≤ meanX ρ := by
    have hcont_z : Continuous (fun z ↦ bh.xPotential z ρ) := bh.xPotential_continuous_z hρ
    have hI_comp : IsCompact (Icc (-bh.period / 2) (bh.period / 2)) := isCompact_Icc
    have hle_pt : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
        bh.xCircleInf ρ ≤ bh.xPotential z ρ := fun z hz ↦
      csInf_le (hI_comp.image hcont_z).bddBelow (mem_image_of_mem _ hz)
    have hmono := intervalIntegral.integral_mono_on (by linarith [bh.period_pos])
      (intervalIntegrable_const (μ := volume)) (hcont_z.intervalIntegrable _ _) hle_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : bh.period / 2 - -bh.period / 2 = bh.period := by ring
    rw [hlen] at hmono
    dsimp only [meanX]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hL]
    linarith
  dsimp only [ψ, meanX] at hψ_le
  rw [log_div hρ.ne' hρ₁.ne']
  linarith

/-- **Divergence $\underline{x}(\rho) \to -\infty$ as $\rho \to \infty$ when $L/m < 4$
(Section 2.1, eq. (20))**. -/
theorem tendsto_xCircleInf_atBot_of_periodMassRatio_lt_four
    (hlt4 : bh.periodMassRatio < 4) :
    Tendsto bh.xCircleInf atTop atBot := by
  have hL : 0 < bh.period := bh.period_pos
  have hLm_neg : 1 - 4 * bh.horizonHalfLength / bh.period < 0 := by
    have h1 : bh.period < 4 * bh.horizonHalfLength :=
      (div_lt_iff₀ bh.horizonHalfLength_pos).mp hlt4
    rw [sub_neg, lt_div_iff₀ hL]
    linarith
  set c₀ : ℝ := (1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), bh.xPotential z 1
  rw [tendsto_atBot]
  intro M
  have hlog_tend : Tendsto (fun ρ : ℝ ↦
      (1 - 4 * bh.horizonHalfLength / bh.period) * log (ρ / 1) + c₀) atTop atBot := by
    have h1 : Tendsto (fun ρ : ℝ ↦ log (ρ / 1)) atTop atTop := by
      simpa only [div_one] using Real.tendsto_log_atTop
    exact (Tendsto.const_mul_atTop_of_neg hLm_neg h1).atBot_add tendsto_const_nhds
  rw [tendsto_atBot] at hlog_tend
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlog_tend M)
  filter_upwards [eventually_ge_atTop (max 1 R)] with ρ hρ
  have h1_le : 1 ≤ ρ := le_trans (le_max_left 1 R) hρ
  have hR_le : R ≤ ρ := le_trans (le_max_right 1 R) hρ
  exact le_trans (bh.xCircleInf_le_log_bound zero_lt_one h1_le) (hR ρ hR_le)

end PeriodicStationaryAxisymmetricBlackHole

end Papers.arxiv_2407_16960
