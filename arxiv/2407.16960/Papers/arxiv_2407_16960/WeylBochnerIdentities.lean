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

public import Papers.arxiv_2407_16960.StationaryBlackHole

/-!
# Weyl Quadrature Integrability, Bakry--\'Emery Ricci Identity, and Bochner Inequalities

This module derives from the reduced vacuum Einstein equations (`\label{REE1}`--`\label{REE3}`) on
`PeriodicStationaryAxisymmetricBlackHole`:

1. **Gaussian curvature / Liouville PDE (`\label{REE3}` trace)**:
   $$\gamma_{zz} + \gamma_{\rho\rho} =
   -\frac{1}{4}\frac{\eta_z^2 + \eta_\rho^2 + \omega_z^2 + \omega_\rho^2}{\eta^2} \le 0, \qquad
   \gamma_{zz} + \gamma_{\rho\rho} + \frac{1}{\rho}\gamma_\rho =
   -\frac{1}{2}\frac{\eta_z^2 + \omega_z^2}{\eta^2} \le 0.$$
2. **Bakry--\'Emery Ricci quadratic form (`\label{REE3}`)**:
   For every tangent vector $(v_1, v_2) \in \mathbb{R}^2$,
   $$(\mathrm{Ric}_q - \nabla^2_q \ln\rho)((v_1, v_2), (v_1, v_2)) =
   \frac{1}{2}\frac{(v_1\eta_z + v_2\eta_\rho)^2 + (v_1\omega_z + v_2\omega_\rho)^2}{\eta^2}
   + \frac{v_2^2}{\rho^2} \ge \left(\frac{v_2}{\rho}\right)^2.$$
3. **Bochner differential inequalities (Section 2.1, line 387)**:
   $$\Delta_f\left(\frac{|\nabla\rho|_q^2}{\rho^2}\right) \ge
   3 \left(\frac{|\nabla\rho|_q^2}{\rho^2}\right)^2, \qquad
   \Delta_f \kappa \ge \kappa^2,$$
   where $\Delta_f u = e^{-2\gamma}(u_{zz} + u_{\rho\rho} + \rho^{-1} u_\rho)$ and
   $\kappa = e^{-2\gamma}(\omega_z^2 + \omega_\rho^2 + \eta_z^2 + \eta_\rho^2)/\eta^2$.
-/

@[expose] public section

open Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2407_16960

namespace PeriodicStationaryAxisymmetricBlackHole

variable (bh : PeriodicStationaryAxisymmetricBlackHole)

/-- Normalized axial logarithmic derivative $A = \eta_z / \eta$. -/
noncomputable def logEtaZ (z ρ : ℝ) : ℝ :=
  partialZ bh.eta z ρ / bh.eta z ρ

theorem logEtaZ_def (z ρ : ℝ) : bh.logEtaZ z ρ = partialZ bh.eta z ρ / bh.eta z ρ := rfl

/-- Normalized radial logarithmic derivative $B = \eta_\rho / \eta$. -/
noncomputable def logEtaR (z ρ : ℝ) : ℝ :=
  partialR bh.eta z ρ / bh.eta z ρ

theorem logEtaR_def (z ρ : ℝ) : bh.logEtaR z ρ = partialR bh.eta z ρ / bh.eta z ρ := rfl

/-- Normalized axial twist component $C = \omega_z / \eta$. -/
noncomputable def normOmegaZ (z ρ : ℝ) : ℝ :=
  partialZ bh.omega z ρ / bh.eta z ρ

theorem normOmegaZ_def (z ρ : ℝ) : bh.normOmegaZ z ρ = partialZ bh.omega z ρ / bh.eta z ρ := rfl

/-- Normalized radial twist component $D = \omega_\rho / \eta$. -/
noncomputable def normOmegaR (z ρ : ℝ) : ℝ :=
  partialR bh.omega z ρ / bh.eta z ρ

theorem normOmegaR_def (z ρ : ℝ) : bh.normOmegaR z ρ = partialR bh.omega z ρ / bh.eta z ρ := rfl

/-- Scaled squared gradient norm $\psi_\rho = |\nabla\rho|_q^2 / \rho^2 = e^{-2\gamma} / \rho^2$. -/
noncomputable def rhoGradSq (z ρ : ℝ) : ℝ :=
  exp (-2 * bh.gamma z ρ) / ρ ^ 2

theorem rhoGradSq_def (z ρ : ℝ) : bh.rhoGradSq z ρ = exp (-2 * bh.gamma z ρ) / ρ ^ 2 := rfl

theorem rhoGradSq_nonneg (z ρ : ℝ) : 0 ≤ bh.rhoGradSq z ρ := by
  unfold rhoGradSq; positivity

theorem contDiffOn_logEtaZ : ContDiffOn ℝ ∞ (Function.uncurry bh.logEtaZ) (univ ×ˢ Ioi 0) :=
  (contDiffOn_partialZ bh.eta_smooth).div bh.eta_smooth fun p hp ↦ (bh.eta_pos p.1 p.2 hp.2).ne'

theorem contDiffOn_logEtaR : ContDiffOn ℝ ∞ (Function.uncurry bh.logEtaR) (univ ×ˢ Ioi 0) :=
  (contDiffOn_partialR bh.eta_smooth).div bh.eta_smooth fun p hp ↦ (bh.eta_pos p.1 p.2 hp.2).ne'

theorem contDiffOn_normOmegaZ :
    ContDiffOn ℝ ∞ (Function.uncurry bh.normOmegaZ) (univ ×ˢ Ioi 0) :=
  (contDiffOn_partialZ bh.omega_smooth).div bh.eta_smooth fun p hp ↦ (bh.eta_pos p.1 p.2 hp.2).ne'

theorem contDiffOn_normOmegaR :
    ContDiffOn ℝ ∞ (Function.uncurry bh.normOmegaR) (univ ×ˢ Ioi 0) :=
  (contDiffOn_partialR bh.omega_smooth).div bh.eta_smooth fun p hp ↦ (bh.eta_pos p.1 p.2 hp.2).ne'

theorem contDiffOn_rhoGradSq : ContDiffOn ℝ ∞ (Function.uncurry bh.rhoGradSq) (univ ×ˢ Ioi 0) := by
  have hexp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ exp (-2 * bh.gamma p.1 p.2)) (univ ×ˢ Ioi 0) :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul bh.gamma_smooth)
  have hden : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 ^ 2) (univ ×ˢ Ioi 0) :=
    contDiff_snd.contDiffOn.pow 2
  exact hexp.div hden fun p hp ↦ sq_pos_of_pos hp.2 |>.ne'

theorem contDiffOn_gaussianCurvature :
    ContDiffOn ℝ ∞ (Function.uncurry bh.gaussianCurvature) (univ ×ˢ Ioi 0) := by
  have hexp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ exp (-2 * bh.gamma p.1 p.2)) (univ ×ˢ Ioi 0) :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul bh.gamma_smooth)
  have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      bh.normOmegaZ p.1 p.2 ^ 2 + bh.normOmegaR p.1 p.2 ^ 2 +
        bh.logEtaZ p.1 p.2 ^ 2 + bh.logEtaR p.1 p.2 ^ 2) (univ ×ˢ Ioi 0) :=
    (((bh.contDiffOn_normOmegaZ.pow 2).add (bh.contDiffOn_normOmegaR.pow 2)).add
      (bh.contDiffOn_logEtaZ.pow 2)).add (bh.contDiffOn_logEtaR.pow 2)
  refine (hexp.mul hsum).congr fun p hp ↦ ?_
  have heta : bh.eta p.1 p.2 ≠ 0 := (bh.eta_pos p.1 p.2 hp.2).ne'
  change bh.gaussianCurvature p.1 p.2 = _
  rw [bh.gaussianCurvature_def]
  unfold normOmegaZ normOmegaR logEtaZ logEtaR
  field_simp [heta]

/-! ### 1. First-order system for $(A, B, C, D)$ -/

theorem partialR_logEtaZ_eq_partialZ_logEtaR {z ρ : ℝ} (hρ : 0 < ρ) :
    partialR bh.logEtaZ z ρ = partialZ bh.logEtaR z ρ := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hd_zr : HasDerivAt (fun r ↦ partialZ bh.eta z r) (partialZR bh.eta z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialZ bh.eta_smooth) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialZ bh.eta_smooth) hρ).symm
  have hd_rz : HasDerivAt (fun t ↦ partialR bh.eta t ρ) (partialRZ bh.eta z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialR bh.eta_smooth) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialR bh.eta_smooth) hρ).symm
  have h1 := (hd_zr.div (bh.eta_diff_r z ρ hρ).hasDerivAt heta.ne').deriv
  have h2 := (hd_rz.div (bh.eta_diff_z z ρ hρ).hasDerivAt heta.ne').deriv
  change partialR bh.logEtaZ z ρ = _ at h1
  change partialZ bh.logEtaR z ρ = _ at h2
  rw [h1, h2, partialZR_eq_partialRZ_of_contDiffOn bh.eta_smooth hρ]
  change (partialRZ bh.eta z ρ * bh.eta z ρ - partialZ bh.eta z ρ * partialR bh.eta z ρ) /
      bh.eta z ρ ^ 2 =
    (partialRZ bh.eta z ρ * bh.eta z ρ - partialR bh.eta z ρ * partialZ bh.eta z ρ) /
      bh.eta z ρ ^ 2
  ring

theorem partialZ_logEtaZ_add_partialR_logEtaR {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZ bh.logEtaZ z ρ + partialR bh.logEtaR z ρ =
      -ρ⁻¹ * bh.logEtaR z ρ - (bh.normOmegaZ z ρ ^ 2 + bh.normOmegaR z ρ ^ 2) := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hd_z := ((bh.eta_diff_zz z ρ hρ).hasDerivAt.div
    (bh.eta_diff_z z ρ hρ).hasDerivAt heta.ne').deriv
  have hd_r := ((bh.eta_diff_rr z ρ hρ).hasDerivAt.div
    (bh.eta_diff_r z ρ hρ).hasDerivAt heta.ne').deriv
  change partialZ bh.logEtaZ z ρ =
    (partialZZ bh.eta z ρ * bh.eta z ρ - partialZ bh.eta z ρ * partialZ bh.eta z ρ) /
      bh.eta z ρ ^ 2 at hd_z
  change partialR bh.logEtaR z ρ =
    (partialRR bh.eta z ρ * bh.eta z ρ - partialR bh.eta z ρ * partialR bh.eta z ρ) /
      bh.eta z ρ ^ 2 at hd_r
  have hree := bh.reduced_einstein_eta z ρ hρ
  rw [cylindricalDriftLaplacian_def] at hree
  rw [hd_z, hd_r]
  unfold logEtaR normOmegaZ normOmegaR
  have hree' : partialZZ bh.eta z ρ + partialRR bh.eta z ρ =
      ((partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) -
        (partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2)) / bh.eta z ρ -
        ρ⁻¹ * partialR bh.eta z ρ := by linarith
  calc (partialZZ bh.eta z ρ * bh.eta z ρ - partialZ bh.eta z ρ * partialZ bh.eta z ρ) /
          bh.eta z ρ ^ 2 +
        (partialRR bh.eta z ρ * bh.eta z ρ - partialR bh.eta z ρ * partialR bh.eta z ρ) /
          bh.eta z ρ ^ 2
      = (partialZZ bh.eta z ρ + partialRR bh.eta z ρ) / bh.eta z ρ -
          (partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) / bh.eta z ρ ^ 2 := by
        field_simp [heta.ne']; ring
    _ = -ρ⁻¹ * (partialR bh.eta z ρ / bh.eta z ρ) -
          ((partialZ bh.omega z ρ / bh.eta z ρ) ^ 2 +
            (partialR bh.omega z ρ / bh.eta z ρ) ^ 2) := by
        rw [hree']; field_simp [heta.ne']; ring

theorem partialR_normOmegaZ_sub_partialZ_normOmegaR {z ρ : ℝ} (hρ : 0 < ρ) :
    partialR bh.normOmegaZ z ρ - partialZ bh.normOmegaR z ρ =
      bh.logEtaZ z ρ * bh.normOmegaR z ρ - bh.logEtaR z ρ * bh.normOmegaZ z ρ := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hd_zr : HasDerivAt (fun r ↦ partialZ bh.omega z r) (partialZR bh.omega z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialZ bh.omega_smooth) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialZ bh.omega_smooth) hρ).symm
  have hd_rz : HasDerivAt (fun t ↦ partialR bh.omega t ρ) (partialRZ bh.omega z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialR bh.omega_smooth) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialR bh.omega_smooth) hρ).symm
  have h1 := (hd_zr.div (bh.eta_diff_r z ρ hρ).hasDerivAt heta.ne').deriv
  have h2 := (hd_rz.div (bh.eta_diff_z z ρ hρ).hasDerivAt heta.ne').deriv
  change partialR bh.normOmegaZ z ρ =
    (partialZR bh.omega z ρ * bh.eta z ρ - partialZ bh.omega z ρ * partialR bh.eta z ρ) /
      bh.eta z ρ ^ 2 at h1
  change partialZ bh.normOmegaR z ρ =
    (partialRZ bh.omega z ρ * bh.eta z ρ - partialR bh.omega z ρ * partialZ bh.eta z ρ) /
      bh.eta z ρ ^ 2 at h2
  rw [h1, h2, partialZR_eq_partialRZ_of_contDiffOn bh.omega_smooth hρ]
  unfold logEtaZ logEtaR normOmegaZ normOmegaR
  field_simp [heta.ne']; ring

theorem partialZ_normOmegaZ_add_partialR_normOmegaR {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZ bh.normOmegaZ z ρ + partialR bh.normOmegaR z ρ =
      -ρ⁻¹ * bh.normOmegaR z ρ +
        bh.logEtaZ z ρ * bh.normOmegaZ z ρ + bh.logEtaR z ρ * bh.normOmegaR z ρ := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hd_z := ((bh.omega_diff_zz z ρ hρ).hasDerivAt.div
    (bh.eta_diff_z z ρ hρ).hasDerivAt heta.ne').deriv
  have hd_r := ((bh.omega_diff_rr z ρ hρ).hasDerivAt.div
    (bh.eta_diff_r z ρ hρ).hasDerivAt heta.ne').deriv
  change partialZ bh.normOmegaZ z ρ =
    (partialZZ bh.omega z ρ * bh.eta z ρ - partialZ bh.omega z ρ * partialZ bh.eta z ρ) /
      bh.eta z ρ ^ 2 at hd_z
  change partialR bh.normOmegaR z ρ =
    (partialRR bh.omega z ρ * bh.eta z ρ - partialR bh.omega z ρ * partialR bh.eta z ρ) /
      bh.eta z ρ ^ 2 at hd_r
  have hree := bh.reduced_einstein_omega z ρ hρ
  rw [cylindricalDriftLaplacian_def] at hree
  have hree' : partialZZ bh.omega z ρ + partialRR bh.omega z ρ =
      2 * (partialZ bh.omega z ρ * partialZ bh.eta z ρ +
        partialR bh.omega z ρ * partialR bh.eta z ρ) / bh.eta z ρ -
        ρ⁻¹ * partialR bh.omega z ρ := by linarith
  rw [hd_z, hd_r]
  unfold logEtaZ logEtaR normOmegaZ normOmegaR
  calc (partialZZ bh.omega z ρ * bh.eta z ρ - partialZ bh.omega z ρ * partialZ bh.eta z ρ) /
          bh.eta z ρ ^ 2 +
        (partialRR bh.omega z ρ * bh.eta z ρ - partialR bh.omega z ρ * partialR bh.eta z ρ) /
          bh.eta z ρ ^ 2
      = (partialZZ bh.omega z ρ + partialRR bh.omega z ρ) / bh.eta z ρ -
          (partialZ bh.omega z ρ * partialZ bh.eta z ρ +
            partialR bh.omega z ρ * partialR bh.eta z ρ) / bh.eta z ρ ^ 2 := by
        field_simp [heta.ne']; ring
    _ = -ρ⁻¹ * (partialR bh.omega z ρ / bh.eta z ρ) +
          (partialZ bh.eta z ρ / bh.eta z ρ) * (partialZ bh.omega z ρ / bh.eta z ρ) +
          (partialR bh.eta z ρ / bh.eta z ρ) * (partialR bh.omega z ρ / bh.eta z ρ) := by
        rw [hree']; field_simp [heta.ne']; ring

/-! ### 2. Liouville Gaussian curvature equation and Bakry--\'Emery Ricci tensor (`\label{REE3}`) -/

theorem partialZ_gamma_eq_norm {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZ bh.gamma z ρ =
      (ρ / 2) * (bh.logEtaZ z ρ * bh.logEtaR z ρ + bh.normOmegaZ z ρ * bh.normOmegaR z ρ) := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  rw [bh.reduced_einstein_gamma_z z ρ hρ]
  unfold logEtaZ logEtaR normOmegaZ normOmegaR
  field_simp [heta.ne']

theorem partialR_gamma_eq_norm {z ρ : ℝ} (hρ : 0 < ρ) :
    partialR bh.gamma z ρ =
      (ρ / 4) * ((bh.logEtaR z ρ ^ 2 - bh.logEtaZ z ρ ^ 2) +
        (bh.normOmegaR z ρ ^ 2 - bh.normOmegaZ z ρ ^ 2)) := by
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  rw [bh.reduced_einstein_gamma_r z ρ hρ]
  unfold logEtaZ logEtaR normOmegaZ normOmegaR
  field_simp [heta.ne']

private lemma hasDerivAt_norm_fields {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ bh.logEtaZ t ρ) (partialZ bh.logEtaZ z ρ) z ∧
    HasDerivAt (fun t ↦ bh.logEtaR t ρ) (partialZ bh.logEtaR z ρ) z ∧
    HasDerivAt (fun t ↦ bh.normOmegaZ t ρ) (partialZ bh.normOmegaZ z ρ) z ∧
    HasDerivAt (fun t ↦ bh.normOmegaR t ρ) (partialZ bh.normOmegaR z ρ) z ∧
    HasDerivAt (fun r ↦ bh.logEtaZ z r) (partialR bh.logEtaZ z ρ) ρ ∧
    HasDerivAt (fun r ↦ bh.logEtaR z r) (partialR bh.logEtaR z ρ) ρ ∧
    HasDerivAt (fun r ↦ bh.normOmegaZ z r) (partialR bh.normOmegaZ z ρ) ρ ∧
    HasDerivAt (fun r ↦ bh.normOmegaR z r) (partialR bh.normOmegaR z ρ) ρ :=
  ⟨(hasDerivAt_z_fderiv_of_contDiffOn bh.contDiffOn_logEtaZ hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn bh.contDiffOn_logEtaZ hρ).symm,
    (hasDerivAt_z_fderiv_of_contDiffOn bh.contDiffOn_logEtaR hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn bh.contDiffOn_logEtaR hρ).symm,
    (hasDerivAt_z_fderiv_of_contDiffOn bh.contDiffOn_normOmegaZ hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn bh.contDiffOn_normOmegaZ hρ).symm,
    (hasDerivAt_z_fderiv_of_contDiffOn bh.contDiffOn_normOmegaR hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn bh.contDiffOn_normOmegaR hρ).symm,
    (hasDerivAt_r_fderiv_of_contDiffOn bh.contDiffOn_logEtaZ hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn bh.contDiffOn_logEtaZ hρ).symm,
    (hasDerivAt_r_fderiv_of_contDiffOn bh.contDiffOn_logEtaR hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn bh.contDiffOn_logEtaR hρ).symm,
    (hasDerivAt_r_fderiv_of_contDiffOn bh.contDiffOn_normOmegaZ hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn bh.contDiffOn_normOmegaZ hρ).symm,
    (hasDerivAt_r_fderiv_of_contDiffOn bh.contDiffOn_normOmegaR hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn bh.contDiffOn_normOmegaR hρ).symm⟩

/-- **Liouville / Gaussian curvature PDE (`\label{REE3}` trace)**:
$$\gamma_{zz} + \gamma_{\rho\rho} =
-\frac{1}{4}\frac{\eta_z^2 + \eta_\rho^2 + \omega_z^2 + \omega_\rho^2}{\eta^2} \le 0.$$ -/
theorem laplacian_gamma_eq {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZZ bh.gamma z ρ + partialRR bh.gamma z ρ =
      -(1 / 4) * (bh.logEtaZ z ρ ^ 2 + bh.logEtaR z ρ ^ 2 +
        bh.normOmegaZ z ρ ^ 2 + bh.normOmegaR z ρ ^ 2) := by
  obtain ⟨hdAz, hdBz, hdCz, hdDz, hdAr, hdBr, hdCr, hdDr⟩ := bh.hasDerivAt_norm_fields hρ
  have hgz_fun : (fun t ↦ partialZ bh.gamma t ρ) =
      (fun t ↦ (ρ / 2) * (bh.logEtaZ t ρ * bh.logEtaR t ρ +
        bh.normOmegaZ t ρ * bh.normOmegaR t ρ)) :=
    funext fun t ↦ bh.partialZ_gamma_eq_norm hρ
  have hgzz : partialZZ bh.gamma z ρ =
      (ρ / 2) * ((partialZ bh.logEtaZ z ρ * bh.logEtaR z ρ +
        bh.logEtaZ z ρ * partialZ bh.logEtaR z ρ) +
        (partialZ bh.normOmegaZ z ρ * bh.normOmegaR z ρ +
          bh.normOmegaZ z ρ * partialZ bh.normOmegaR z ρ)) := by
    change deriv (fun t ↦ partialZ bh.gamma t ρ) z = _
    rw [hgz_fun]
    exact (((hdAz.mul hdBz).add (hdCz.mul hdDz)).const_mul (ρ / 2)).deriv
  have hgr_ev : (fun r ↦ partialR bh.gamma z r) =ᶠ[𝓝 ρ]
      (fun r ↦ (r / 4) * ((bh.logEtaR z r ^ 2 - bh.logEtaZ z r ^ 2) +
        (bh.normOmegaR z r ^ 2 - bh.normOmegaZ z r ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact bh.partialR_gamma_eq_norm hr
  have hgrr : partialRR bh.gamma z ρ =
      (1 / 4) * ((bh.logEtaR z ρ ^ 2 - bh.logEtaZ z ρ ^ 2) +
        (bh.normOmegaR z ρ ^ 2 - bh.normOmegaZ z ρ ^ 2)) +
      (ρ / 4) * (((2 * bh.logEtaR z ρ * partialR bh.logEtaR z ρ) -
        (2 * bh.logEtaZ z ρ * partialR bh.logEtaZ z ρ)) +
        ((2 * bh.normOmegaR z ρ * partialR bh.normOmegaR z ρ) -
          (2 * bh.normOmegaZ z ρ * partialR bh.normOmegaZ z ρ))) := by
    change deriv (fun r ↦ partialR bh.gamma z r) ρ = _
    have hd_quad := (((hdBr.fun_pow 2).sub (hdAr.fun_pow 2)).add
      ((hdDr.fun_pow 2).sub (hdCr.fun_pow 2)))
    have hd_prod := ((hasDerivAt_id ρ).div_const 4).mul hd_quad
    rw [(hd_prod.congr_of_eventuallyEq hgr_ev).deriv]
    dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have eAr := bh.partialR_logEtaZ_eq_partialZ_logEtaR (z := z) hρ
  have eBr : partialR bh.logEtaR z ρ = -ρ⁻¹ * bh.logEtaR z ρ -
      (bh.normOmegaZ z ρ ^ 2 + bh.normOmegaR z ρ ^ 2) - partialZ bh.logEtaZ z ρ := by
    linarith [bh.partialZ_logEtaZ_add_partialR_logEtaR (z := z) hρ]
  have eCr : partialR bh.normOmegaZ z ρ = partialZ bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * bh.normOmegaR z ρ - bh.logEtaR z ρ * bh.normOmegaZ z ρ := by
    linarith [bh.partialR_normOmegaZ_sub_partialZ_normOmegaR (z := z) hρ]
  have eDr : partialR bh.normOmegaR z ρ = -ρ⁻¹ * bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * bh.normOmegaZ z ρ + bh.logEtaR z ρ * bh.normOmegaR z ρ -
        partialZ bh.normOmegaZ z ρ := by
    linarith [bh.partialZ_normOmegaZ_add_partialR_normOmegaR (z := z) hρ]
  rw [hgzz, hgrr, eAr, eBr, eCr, eDr]
  field_simp [hρ.ne']
  ring

theorem laplacian_gamma_nonpos {z ρ : ℝ} (hρ : 0 < ρ) :
    partialZZ bh.gamma z ρ + partialRR bh.gamma z ρ ≤ 0 := by
  rw [bh.laplacian_gamma_eq hρ]
  have hsum : 0 ≤ bh.logEtaZ z ρ ^ 2 + bh.logEtaR z ρ ^ 2 +
      bh.normOmegaZ z ρ ^ 2 + bh.normOmegaR z ρ ^ 2 := by positivity
  linarith

/-- **Axisymmetric drift Laplacian of $\gamma$**:
$$\gamma_{zz} + \gamma_{\rho\rho} + \frac{1}{\rho}\gamma_\rho =
-\frac{1}{2}\frac{\eta_z^2 + \omega_z^2}{\eta^2} \le 0.$$ -/
theorem cylindricalDriftLaplacian_gamma_eq {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.gamma z ρ =
      -(1 / 2) * (bh.logEtaZ z ρ ^ 2 + bh.normOmegaZ z ρ ^ 2) := by
  rw [cylindricalDriftLaplacian_def, bh.laplacian_gamma_eq hρ,
    bh.partialR_gamma_eq_norm hρ]
  field_simp [hρ.ne']
  ring

/-- **Full Bakry--\'Emery Ricci quadratic form (`\label{REE3}`)**: in coordinate components on
$(\mathbb{R} \times (0, \infty), q = e^{2\gamma}(dz^2 + d\rho^2))$ with $f = \ln\rho$,
$(-\Delta_0 \gamma)(v_1^2 + v_2^2) - \nabla^2_q f(v, v) =
\frac{1}{2}((v_1 A + v_2 B)^2 + (v_1 C + v_2 D)^2) + (v_2 / \rho)^2 \ge (v_2 / \rho)^2$. -/
theorem bakryEmeryRicci_coord_eq {z ρ : ℝ} (hρ : 0 < ρ) (v₁ v₂ : ℝ) :
    (-(partialZZ bh.gamma z ρ + partialRR bh.gamma z ρ)) * (v₁ ^ 2 + v₂ ^ 2) -
      ((partialR bh.gamma z ρ / ρ) * v₁ ^ 2 - (2 * partialZ bh.gamma z ρ / ρ) * v₁ * v₂ +
        (-1 / ρ ^ 2 - partialR bh.gamma z ρ / ρ) * v₂ ^ 2) =
      (1 / 2) * ((v₁ * bh.logEtaZ z ρ + v₂ * bh.logEtaR z ρ) ^ 2 +
        (v₁ * bh.normOmegaZ z ρ + v₂ * bh.normOmegaR z ρ) ^ 2) + (v₂ / ρ) ^ 2 := by
  rw [bh.laplacian_gamma_eq hρ, bh.partialZ_gamma_eq_norm hρ, bh.partialR_gamma_eq_norm hρ]
  field_simp [hρ.ne']
  ring

/-! ### 3. Bochner Differential Inequalities for $|\nabla\rho|_q^2 / \rho^2$ and $\kappa$ -/

private lemma cylindricalDriftLaplacian_exp_neg_two_mul {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian (fun t r ↦ exp (-2 * u t r)) z ρ =
      exp (-2 * u z ρ) * (-2 * cylindricalDriftLaplacian u z ρ +
        4 * (partialZ u z ρ ^ 2 + partialR u z ρ ^ 2)) := by
  have hdz1 : ∀ t, HasDerivAt (fun s ↦ exp (-2 * u s ρ))
      (exp (-2 * u t ρ) * (-2 * partialZ u t ρ)) t := fun t ↦
    ((hasDerivAt_z_fderiv_of_contDiffOn hu hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn hu hρ).symm |>.const_mul (-2)).exp
  have hdz_fun : (fun t ↦ deriv (fun s ↦ exp (-2 * u s ρ)) t) =
      (fun t ↦ exp (-2 * u t ρ) * (-2 * partialZ u t ρ)) := funext fun t ↦ (hdz1 t).deriv
  have hd_uz : HasDerivAt (fun t ↦ partialZ u t ρ) (partialZZ u z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ hu) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialZ hu) hρ).symm
  have hzz : partialZZ (fun t r ↦ exp (-2 * u t r)) z ρ =
      exp (-2 * u z ρ) * (-2 * partialZ u z ρ) * (-2 * partialZ u z ρ) +
        exp (-2 * u z ρ) * (-2 * partialZZ u z ρ) := by
    change deriv (fun t ↦ deriv (fun s ↦ exp (-2 * u s ρ)) t) z = _
    rw [hdz_fun]
    exact ((hdz1 z).mul (hd_uz.const_mul (-2))).deriv
  have hdr1 : ∀ r > 0, HasDerivAt (fun s ↦ exp (-2 * u z s))
      (exp (-2 * u z r) * (-2 * partialR u z r)) r := fun r hr ↦
    ((hasDerivAt_r_fderiv_of_contDiffOn hu hr).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn hu hr).symm |>.const_mul (-2)).exp
  have hdr_ev : (fun r ↦ deriv (fun s ↦ exp (-2 * u z s)) r) =ᶠ[𝓝 ρ]
      (fun r ↦ exp (-2 * u z r) * (-2 * partialR u z r)) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr; exact (hdr1 r hr).deriv
  have hd_ur : HasDerivAt (fun r ↦ partialR u z r) (partialRR u z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR hu) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialR hu) hρ).symm
  have hrr : partialRR (fun t r ↦ exp (-2 * u t r)) z ρ =
      exp (-2 * u z ρ) * (-2 * partialR u z ρ) * (-2 * partialR u z ρ) +
        exp (-2 * u z ρ) * (-2 * partialRR u z ρ) := by
    change deriv (fun r ↦ deriv (fun s ↦ exp (-2 * u z s)) r) ρ = _
    exact (((hdr1 ρ hρ).mul (hd_ur.const_mul (-2))).congr_of_eventuallyEq hdr_ev).deriv
  have hr : partialR (fun t r ↦ exp (-2 * u t r)) z ρ =
      exp (-2 * u z ρ) * (-2 * partialR u z ρ) := (hdr1 ρ hρ).deriv
  rw [cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def, hzz, hrr, hr]
  ring

/-- **Bochner differential inequality for $\psi_\rho = |\nabla\rho|_q^2 / \rho^2$
(Section 2.1, line 387)**:
$$e^{-2\gamma}\left(\partial_{zz}\psi_\rho + \partial_{\rho\rho}\psi_\rho +
\frac{1}{\rho}\partial_\rho\psi_\rho\right) \ge 3 \psi_\rho^2.$$ -/
theorem driftLaplacian_rhoGradSq_ge {z ρ : ℝ} (hρ : 0 < ρ) :
    3 * bh.rhoGradSq z ρ ^ 2 ≤
      exp (-2 * bh.gamma z ρ) * cylindricalDriftLaplacian bh.rhoGradSq z ρ := by
  let h : ℝ → ℝ → ℝ := fun t r ↦ bh.gamma t r + log r
  have hh_smooth : ContDiffOn ℝ ∞ (Function.uncurry h) (univ ×ˢ Ioi 0) :=
    bh.gamma_smooth.add (ContDiffOn.log contDiff_snd.contDiffOn fun p hp ↦ hp.2.ne')
  have h_eq : ∀ t r, 0 < r → bh.rhoGradSq t r = exp (-2 * h t r) := fun t r hr ↦ by
    unfold rhoGradSq h
    have hexp_log : exp (-2 * log r) = (r ^ 2)⁻¹ := by
      have : -2 * log r = log ((r ^ 2)⁻¹) := by
        rw [log_inv, log_pow]; ring
      rw [this, exp_log (inv_pos.mpr (sq_pos_of_pos hr))]
    rw [mul_add, exp_add, hexp_log, div_eq_mul_inv]
  have hzz_eq : partialZZ bh.rhoGradSq z ρ = partialZZ (fun t r ↦ exp (-2 * h t r)) z ρ := by
    change deriv (fun t ↦ deriv (fun s ↦ bh.rhoGradSq s ρ) t) z =
      deriv (fun t ↦ deriv (fun s ↦ exp (-2 * h s ρ)) t) z
    have heq1 : (fun t ↦ deriv (fun s ↦ bh.rhoGradSq s ρ) t) =
        (fun t ↦ deriv (fun s ↦ exp (-2 * h s ρ)) t) := by
      ext t; congr 1; ext s; exact h_eq s ρ hρ
    rw [heq1]
  have hrr_eq : partialRR bh.rhoGradSq z ρ = partialRR (fun t r ↦ exp (-2 * h t r)) z ρ := by
    change deriv (fun r ↦ deriv (fun s ↦ bh.rhoGradSq z s) r) ρ =
      deriv (fun r ↦ deriv (fun s ↦ exp (-2 * h z s)) r) ρ
    have hev2 : (fun r ↦ deriv (fun s ↦ bh.rhoGradSq z s) r) =ᶠ[𝓝 ρ]
        (fun r ↦ deriv (fun s ↦ exp (-2 * h z s)) r) := by
      filter_upwards [Ioi_mem_nhds hρ] with r hr
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds hr] with s hs; exact h_eq z s hs)
    exact Filter.EventuallyEq.deriv_eq hev2
  have hr_eq : partialR bh.rhoGradSq z ρ = partialR (fun t r ↦ exp (-2 * h t r)) z ρ := by
    rw [partialR_def, partialR_def]
    exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds hρ] with r hr; exact h_eq z r hr)
  have hL_rho : cylindricalDriftLaplacian bh.rhoGradSq z ρ =
      cylindricalDriftLaplacian (fun t r ↦ exp (-2 * h t r)) z ρ := by
    rw [cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def, hzz_eq, hrr_eq, hr_eq]
  have hz_h : partialZ h z ρ = partialZ bh.gamma z ρ := by
    rw [partialZ_def, partialZ_def]; dsimp only [h]; rw [deriv_add_const]
  have hr_h : ∀ r > 0, partialR h z r = partialR bh.gamma z r + r⁻¹ := fun r hr ↦
    ((bh.gamma_diff_r z r hr).hasDerivAt.add (Real.hasDerivAt_log hr.ne')).deriv
  have hzz_h : partialZZ h z ρ = partialZZ bh.gamma z ρ := by
    change deriv (fun t ↦ deriv (fun s ↦ bh.gamma s ρ + log ρ) t) z =
      deriv (fun t ↦ deriv (fun s ↦ bh.gamma s ρ) t) z
    have : (fun t ↦ deriv (fun s ↦ bh.gamma s ρ + log ρ) t) =
        (fun t ↦ deriv (fun s ↦ bh.gamma s ρ) t) := funext fun t ↦ deriv_add_const _
    rw [this]
  have hrr_h : partialRR h z ρ = partialRR bh.gamma z ρ - (ρ ^ 2)⁻¹ := by
    change deriv (fun r ↦ partialR h z r) ρ = _
    have hev : (fun r ↦ partialR h z r) =ᶠ[𝓝 ρ] (fun r ↦ partialR bh.gamma z r + r⁻¹) := by
      filter_upwards [Ioi_mem_nhds hρ] with r hr; exact hr_h r hr
    have hd := (bh.gamma_diff_rr z ρ hρ).hasDerivAt.add (hasDerivAt_inv hρ.ne')
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hrr_def : deriv (deriv fun r ↦ bh.gamma z r) ρ = partialRR bh.gamma z ρ := rfl
    rw [hrr_def]
    ring
  have hLh : cylindricalDriftLaplacian h z ρ = cylindricalDriftLaplacian bh.gamma z ρ := by
    rw [cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def, hzz_h, hrr_h, hr_h ρ hρ]
    field_simp [hρ.ne']; ring
  rw [hL_rho, cylindricalDriftLaplacian_exp_neg_two_mul hh_smooth hρ, ← h_eq z ρ hρ, hLh,
    bh.cylindricalDriftLaplacian_gamma_eq hρ, hz_h, hr_h ρ hρ, bh.partialZ_gamma_eq_norm hρ,
    bh.partialR_gamma_eq_norm hρ]
  set A := bh.logEtaZ z ρ
  set B := bh.logEtaR z ρ
  set C := bh.normOmegaZ z ρ
  set D := bh.normOmegaR z ρ
  have hexp_rho : exp (-2 * bh.gamma z ρ) / ρ ^ 2 = bh.rhoGradSq z ρ := rfl
  have hid : exp (-2 * bh.gamma z ρ) * (bh.rhoGradSq z ρ *
      (-2 * (-(1 / 2) * (A ^ 2 + C ^ 2)) +
        4 * (((ρ / 2) * (A * B + C * D)) ^ 2 +
          ((ρ / 4) * ((B ^ 2 - A ^ 2) + (D ^ 2 - C ^ 2)) + ρ⁻¹) ^ 2))) =
      bh.rhoGradSq z ρ ^ 2 *
        (3 + (1 - ρ ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2 - D ^ 2) / 2) ^ 2 +
          ρ ^ 2 * (B ^ 2 + D ^ 2) + ρ ^ 4 * (A * B + C * D) ^ 2) := by
    rw [← hexp_rho]
    field_simp [hρ.ne']
    ring
  rw [hid]
  have hge : 3 ≤ 3 + (1 - ρ ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2 - D ^ 2) / 2) ^ 2 +
      ρ ^ 2 * (B ^ 2 + D ^ 2) + ρ ^ 4 * (A * B + C * D) ^ 2 := by
    have h1 : 0 ≤ (1 - ρ ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2 - D ^ 2) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ρ ^ 2 * (B ^ 2 + D ^ 2) := by positivity
    have h3 : 0 ≤ ρ ^ 4 * (A * B + C * D) ^ 2 := by positivity
    linarith
  nlinarith [sq_nonneg (bh.rhoGradSq z ρ)]

/-! ### 4. Second-order drift Laplacians of $(A, B, C, D)$ and Bochner inequality for $\kappa$ -/

private lemma cylindricalDriftLaplacian_mul_smooth {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian (fun t r ↦ u t r * v t r) z ρ =
      u z ρ * cylindricalDriftLaplacian v z ρ + v z ρ * cylindricalDriftLaplacian u z ρ +
        2 * (partialZ u z ρ * partialZ v z ρ + partialR u z ρ * partialR v z ρ) := by
  have huz : ∀ t, HasDerivAt (fun s ↦ u s ρ) (partialZ u t ρ) t := fun t ↦
    (hasDerivAt_z_fderiv_of_contDiffOn hu hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn hu hρ).symm
  have hvz : ∀ t, HasDerivAt (fun s ↦ v s ρ) (partialZ v t ρ) t := fun t ↦
    (hasDerivAt_z_fderiv_of_contDiffOn hv hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn hv hρ).symm
  have huzz : HasDerivAt (fun t ↦ partialZ u t ρ) (partialZZ u z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ hu) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialZ hu) hρ).symm
  have hvzz : HasDerivAt (fun t ↦ partialZ v t ρ) (partialZZ v z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ hv) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialZ hv) hρ).symm
  have hdz_eq : (fun t ↦ deriv (fun s ↦ u s ρ * v s ρ) t) =
      (fun t ↦ partialZ u t ρ * v t ρ + u t ρ * partialZ v t ρ) :=
    funext fun t ↦ ((huz t).mul (hvz t)).deriv
  have hzz : partialZZ (fun t r ↦ u t r * v t r) z ρ =
      (partialZZ u z ρ * v z ρ + partialZ u z ρ * partialZ v z ρ) +
        (partialZ u z ρ * partialZ v z ρ + u z ρ * partialZZ v z ρ) := by
    change deriv (fun t ↦ deriv (fun s ↦ u s ρ * v s ρ) t) z = _
    rw [hdz_eq]
    exact ((huzz.mul (hvz z)).add ((huz z).mul hvzz)).deriv
  have hur : ∀ r > 0, HasDerivAt (fun s ↦ u z s) (partialR u z r) r := fun r hr ↦
    (hasDerivAt_r_fderiv_of_contDiffOn hu hr).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn hu hr).symm
  have hvr : ∀ r > 0, HasDerivAt (fun s ↦ v z s) (partialR v z r) r := fun r hr ↦
    (hasDerivAt_r_fderiv_of_contDiffOn hv hr).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn hv hr).symm
  have hurr : HasDerivAt (fun r ↦ partialR u z r) (partialRR u z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR hu) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialR hu) hρ).symm
  have hvrr : HasDerivAt (fun r ↦ partialR v z r) (partialRR v z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR hv) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialR hv) hρ).symm
  have hdr_ev : (fun r ↦ deriv (fun s ↦ u z s * v z s) r) =ᶠ[𝓝 ρ]
      (fun r ↦ partialR u z r * v z r + u z r * partialR v z r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr; exact ((hur r hr).mul (hvr r hr)).deriv
  have hrr : partialRR (fun t r ↦ u t r * v t r) z ρ =
      (partialRR u z ρ * v z ρ + partialR u z ρ * partialR v z ρ) +
        (partialR u z ρ * partialR v z ρ + u z ρ * partialRR v z ρ) := by
    change deriv (fun r ↦ deriv (fun s ↦ u z s * v z s) r) ρ = _
    exact (((hurr.mul (hvr ρ hρ)).add ((hur ρ hρ).mul hvrr)).congr_of_eventuallyEq hdr_ev).deriv
  have hr : partialR (fun t r ↦ u t r * v t r) z ρ =
      partialR u z ρ * v z ρ + u z ρ * partialR v z ρ := ((hur ρ hρ).mul (hvr ρ hρ)).deriv
  rw [cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def,
    hzz, hrr, hr]
  ring

private lemma cylindricalDriftLaplacian_add_smooth {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ioi 0)) {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian (fun t r ↦ u t r + v t r) z ρ =
      cylindricalDriftLaplacian u z ρ + cylindricalDriftLaplacian v z ρ := by
  have huz : ∀ t, HasDerivAt (fun s ↦ u s ρ) (partialZ u t ρ) t := fun t ↦
    (hasDerivAt_z_fderiv_of_contDiffOn hu hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn hu hρ).symm
  have hvz : ∀ t, HasDerivAt (fun s ↦ v s ρ) (partialZ v t ρ) t := fun t ↦
    (hasDerivAt_z_fderiv_of_contDiffOn hv hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn hv hρ).symm
  have huzz : HasDerivAt (fun t ↦ partialZ u t ρ) (partialZZ u z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ hu) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialZ hu) hρ).symm
  have hvzz : HasDerivAt (fun t ↦ partialZ v t ρ) (partialZZ v z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ hv) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialZ hv) hρ).symm
  have hdz_eq : (fun t ↦ deriv (fun s ↦ u s ρ + v s ρ) t) =
      (fun t ↦ partialZ u t ρ + partialZ v t ρ) := funext fun t ↦ ((huz t).add (hvz t)).deriv
  have hzz : partialZZ (fun t r ↦ u t r + v t r) z ρ = partialZZ u z ρ + partialZZ v z ρ := by
    change deriv (fun t ↦ deriv (fun s ↦ u s ρ + v s ρ) t) z = _
    rw [hdz_eq]; exact (huzz.add hvzz).deriv
  have hur : ∀ r > 0, HasDerivAt (fun s ↦ u z s) (partialR u z r) r := fun r hr ↦
    (hasDerivAt_r_fderiv_of_contDiffOn hu hr).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn hu hr).symm
  have hvr : ∀ r > 0, HasDerivAt (fun s ↦ v z s) (partialR v z r) r := fun r hr ↦
    (hasDerivAt_r_fderiv_of_contDiffOn hv hr).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn hv hr).symm
  have hurr : HasDerivAt (fun r ↦ partialR u z r) (partialRR u z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR hu) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialR hu) hρ).symm
  have hvrr : HasDerivAt (fun r ↦ partialR v z r) (partialRR v z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialR hv) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialR hv) hρ).symm
  have hdr_ev : (fun r ↦ deriv (fun s ↦ u z s + v z s) r) =ᶠ[𝓝 ρ]
      (fun r ↦ partialR u z r + partialR v z r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr; exact ((hur r hr).add (hvr r hr)).deriv
  have hrr : partialRR (fun t r ↦ u t r + v t r) z ρ = partialRR u z ρ + partialRR v z ρ := by
    change deriv (fun r ↦ deriv (fun s ↦ u z s + v z s) r) ρ = _
    exact ((hurr.add hvrr).congr_of_eventuallyEq hdr_ev).deriv
  have hr : partialR (fun t r ↦ u t r + v t r) z ρ = partialR u z ρ + partialR v z ρ :=
    ((hur ρ hρ).add (hvr ρ hρ)).deriv
  rw [cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def,
    hzz, hrr, hr]
  ring

private lemma driftLap_logEtaZ {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.logEtaZ z ρ =
      -2 * (bh.normOmegaZ z ρ * partialZ bh.normOmegaZ z ρ +
        bh.normOmegaR z ρ * partialZ bh.normOmegaR z ρ) := by
  obtain ⟨_, hdBz, hdCz, hdDz, _, _, _, _⟩ := bh.hasDerivAt_norm_fields hρ
  have hdBr_z : HasDerivAt (fun t ↦ partialR bh.logEtaR t ρ) (partialRZ bh.logEtaR z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialR bh.contDiffOn_logEtaR) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialR bh.contDiffOn_logEtaR) hρ).symm
  have heq_z : (fun t ↦ partialZ bh.logEtaZ t ρ) =
      (fun t ↦ -ρ⁻¹ * bh.logEtaR t ρ - (bh.normOmegaZ t ρ ^ 2 + bh.normOmegaR t ρ ^ 2) -
        partialR bh.logEtaR t ρ) := funext fun t ↦ by
    linarith [bh.partialZ_logEtaZ_add_partialR_logEtaR (z := t) hρ]
  have hzz : partialZZ bh.logEtaZ z ρ =
      -ρ⁻¹ * partialZ bh.logEtaR z ρ -
        (2 * bh.normOmegaZ z ρ * partialZ bh.normOmegaZ z ρ +
          2 * bh.normOmegaR z ρ * partialZ bh.normOmegaR z ρ) - partialRZ bh.logEtaR z ρ := by
    change deriv (fun t ↦ partialZ bh.logEtaZ t ρ) z = _
    rw [heq_z]
    have hd : HasDerivAt (fun t ↦ -ρ⁻¹ * bh.logEtaR t ρ -
        (bh.normOmegaZ t ρ ^ 2 + bh.normOmegaR t ρ ^ 2) - partialR bh.logEtaR t ρ) _ z :=
      ((hdBz.const_mul (-ρ⁻¹)).sub ((hdCz.fun_pow 2).add (hdDz.fun_pow 2))).sub hdBr_z
    rw [hd.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hev_r : (fun r ↦ partialR bh.logEtaZ z r) =ᶠ[𝓝 ρ] (fun r ↦ partialZ bh.logEtaR z r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact bh.partialR_logEtaZ_eq_partialZ_logEtaR hr
  have hrr : partialRR bh.logEtaZ z ρ = partialZR bh.logEtaR z ρ := by
    change deriv (fun r ↦ partialR bh.logEtaZ z r) ρ = deriv (fun r ↦ partialZ bh.logEtaR z r) ρ
    exact Filter.EventuallyEq.deriv_eq hev_r
  rw [cylindricalDriftLaplacian_def, hzz, hrr,
    partialZR_eq_partialRZ_of_contDiffOn bh.contDiffOn_logEtaR hρ,
    bh.partialR_logEtaZ_eq_partialZ_logEtaR hρ]
  ring

private lemma driftLap_logEtaR {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.logEtaR z ρ =
      ρ⁻¹ ^ 2 * bh.logEtaR z ρ -
        2 * (bh.normOmegaZ z ρ * partialR bh.normOmegaZ z ρ +
          bh.normOmegaR z ρ * partialR bh.normOmegaR z ρ) := by
  obtain ⟨_, _, _, _, _, hdBr, hdCr, hdDr⟩ := bh.hasDerivAt_norm_fields hρ
  have hdAz_r : HasDerivAt (fun r ↦ partialZ bh.logEtaZ z r) (partialZR bh.logEtaZ z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn (contDiffOn_partialZ bh.contDiffOn_logEtaZ) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialZ bh.contDiffOn_logEtaZ) hρ).symm
  have hev_r : (fun r ↦ partialR bh.logEtaR z r) =ᶠ[𝓝 ρ]
      (fun r ↦ -r⁻¹ * bh.logEtaR z r - (bh.normOmegaZ z r ^ 2 + bh.normOmegaR z r ^ 2) -
        partialZ bh.logEtaZ z r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    linarith [bh.partialZ_logEtaZ_add_partialR_logEtaR (z := z) hr]
  have hrr : partialRR bh.logEtaR z ρ =
      (ρ ^ 2)⁻¹ * bh.logEtaR z ρ - ρ⁻¹ * partialR bh.logEtaR z ρ -
        (2 * bh.normOmegaZ z ρ * partialR bh.normOmegaZ z ρ +
          2 * bh.normOmegaR z ρ * partialR bh.normOmegaR z ρ) - partialZR bh.logEtaZ z ρ := by
    change deriv (fun r ↦ partialR bh.logEtaR z r) ρ = _
    have hd := ((((hasDerivAt_inv hρ.ne').neg).mul hdBr).sub
      ((hdCr.fun_pow 2).add (hdDr.fun_pow 2))).sub hdAz_r
    rw [(hd.congr_of_eventuallyEq hev_r).deriv]
    dsimp only [Pi.neg_apply]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, neg_neg]; ring
  have heq_z : (fun t ↦ partialZ bh.logEtaR t ρ) = (fun t ↦ partialR bh.logEtaZ t ρ) :=
    funext fun t ↦ (bh.partialR_logEtaZ_eq_partialZ_logEtaR hρ).symm
  have hzz : partialZZ bh.logEtaR z ρ = partialRZ bh.logEtaZ z ρ := by
    change deriv (fun t ↦ partialZ bh.logEtaR t ρ) z = partialRZ bh.logEtaZ z ρ
    rw [heq_z]; rfl
  rw [cylindricalDriftLaplacian_def, hzz, hrr,
    partialZR_eq_partialRZ_of_contDiffOn bh.contDiffOn_logEtaZ hρ]
  field_simp [hρ.ne']; ring

private lemma driftLap_normOmegaZ {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.normOmegaZ z ρ =
      (partialZ bh.logEtaZ z ρ * bh.normOmegaZ z ρ + bh.logEtaZ z ρ * partialZ bh.normOmegaZ z ρ +
        partialZ bh.logEtaR z ρ * bh.normOmegaR z ρ +
          bh.logEtaR z ρ * partialZ bh.normOmegaR z ρ) +
      (partialR bh.logEtaZ z ρ * bh.normOmegaR z ρ + bh.logEtaZ z ρ * partialR bh.normOmegaR z ρ -
        partialR bh.logEtaR z ρ * bh.normOmegaZ z ρ -
          bh.logEtaR z ρ * partialR bh.normOmegaZ z ρ) +
      ρ⁻¹ * (bh.logEtaZ z ρ * bh.normOmegaR z ρ - bh.logEtaR z ρ * bh.normOmegaZ z ρ) := by
  obtain ⟨hdAz, hdBz, hdCz, hdDz, hdAr, hdBr, hdCr, hdDr⟩ := bh.hasDerivAt_norm_fields hρ
  have hdDr_z : HasDerivAt (fun t ↦ partialR bh.normOmegaR t ρ) (partialRZ bh.normOmegaR z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn
      (contDiffOn_partialR bh.contDiffOn_normOmegaR) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialR bh.contDiffOn_normOmegaR) hρ).symm
  have hdDz_r : HasDerivAt (fun r ↦ partialZ bh.normOmegaR z r) (partialZR bh.normOmegaR z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn
      (contDiffOn_partialZ bh.contDiffOn_normOmegaR) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialZ bh.contDiffOn_normOmegaR) hρ).symm
  have heq_z : (fun t ↦ partialZ bh.normOmegaZ t ρ) =
      (fun t ↦ -ρ⁻¹ * bh.normOmegaR t ρ +
        (bh.logEtaZ t ρ * bh.normOmegaZ t ρ + bh.logEtaR t ρ * bh.normOmegaR t ρ) -
        partialR bh.normOmegaR t ρ) := funext fun t ↦ by
    linarith [bh.partialZ_normOmegaZ_add_partialR_normOmegaR (z := t) hρ]
  have hzz : partialZZ bh.normOmegaZ z ρ =
      -ρ⁻¹ * partialZ bh.normOmegaR z ρ +
        ((partialZ bh.logEtaZ z ρ * bh.normOmegaZ z ρ +
          bh.logEtaZ z ρ * partialZ bh.normOmegaZ z ρ) +
          (partialZ bh.logEtaR z ρ * bh.normOmegaR z ρ +
            bh.logEtaR z ρ * partialZ bh.normOmegaR z ρ)) - partialRZ bh.normOmegaR z ρ := by
    change deriv (fun t ↦ partialZ bh.normOmegaZ t ρ) z = _
    rw [heq_z]
    exact (((hdDz.const_mul (-ρ⁻¹)).add ((hdAz.mul hdCz).add (hdBz.mul hdDz))).sub hdDr_z).deriv
  have hev_r : (fun r ↦ partialR bh.normOmegaZ z r) =ᶠ[𝓝 ρ]
      (fun r ↦ partialZ bh.normOmegaR z r +
        (bh.logEtaZ z r * bh.normOmegaR z r - bh.logEtaR z r * bh.normOmegaZ z r)) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    linarith [bh.partialR_normOmegaZ_sub_partialZ_normOmegaR (z := z) hr]
  have hrr : partialRR bh.normOmegaZ z ρ =
      partialZR bh.normOmegaR z ρ +
        ((partialR bh.logEtaZ z ρ * bh.normOmegaR z ρ +
          bh.logEtaZ z ρ * partialR bh.normOmegaR z ρ) -
          (partialR bh.logEtaR z ρ * bh.normOmegaZ z ρ +
            bh.logEtaR z ρ * partialR bh.normOmegaZ z ρ)) := by
    change deriv (fun r ↦ partialR bh.normOmegaZ z r) ρ = _
    exact ((hdDz_r.add ((hdAr.mul hdDr).sub (hdBr.mul hdCr))).congr_of_eventuallyEq hev_r).deriv
  have hr_eq : partialR bh.normOmegaZ z ρ = partialZ bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * bh.normOmegaR z ρ - bh.logEtaR z ρ * bh.normOmegaZ z ρ := by
    linarith [bh.partialR_normOmegaZ_sub_partialZ_normOmegaR (z := z) hρ]
  rw [cylindricalDriftLaplacian_def, hzz, hrr, hr_eq,
    partialZR_eq_partialRZ_of_contDiffOn bh.contDiffOn_normOmegaR hρ]
  ring

private lemma driftLap_normOmegaR {z ρ : ℝ} (hρ : 0 < ρ) :
    cylindricalDriftLaplacian bh.normOmegaR z ρ =
      ρ⁻¹ ^ 2 * bh.normOmegaR z ρ +
      (partialR bh.logEtaZ z ρ * bh.normOmegaZ z ρ + bh.logEtaZ z ρ * partialR bh.normOmegaZ z ρ +
        partialR bh.logEtaR z ρ * bh.normOmegaR z ρ +
          bh.logEtaR z ρ * partialR bh.normOmegaR z ρ) -
      (partialZ bh.logEtaZ z ρ * bh.normOmegaR z ρ + bh.logEtaZ z ρ * partialZ bh.normOmegaR z ρ -
        partialZ bh.logEtaR z ρ * bh.normOmegaZ z ρ -
          bh.logEtaR z ρ * partialZ bh.normOmegaZ z ρ) := by
  obtain ⟨hdAz, hdBz, hdCz, hdDz, hdAr, hdBr, hdCr, hdDr⟩ := bh.hasDerivAt_norm_fields hρ
  have hdCr_z : HasDerivAt (fun t ↦ partialR bh.normOmegaZ t ρ) (partialRZ bh.normOmegaZ z ρ) z :=
    (hasDerivAt_z_fderiv_of_contDiffOn
      (contDiffOn_partialR bh.contDiffOn_normOmegaZ) hρ).congr_deriv
      (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialR bh.contDiffOn_normOmegaZ) hρ).symm
  have hdCz_r : HasDerivAt (fun r ↦ partialZ bh.normOmegaZ z r) (partialZR bh.normOmegaZ z ρ) ρ :=
    (hasDerivAt_r_fderiv_of_contDiffOn
      (contDiffOn_partialZ bh.contDiffOn_normOmegaZ) hρ).congr_deriv
      (partialR_eq_fderiv_of_contDiffOn (contDiffOn_partialZ bh.contDiffOn_normOmegaZ) hρ).symm
  have heq_z : (fun t ↦ partialZ bh.normOmegaR t ρ) =
      (fun t ↦ partialR bh.normOmegaZ t ρ -
        (bh.logEtaZ t ρ * bh.normOmegaR t ρ - bh.logEtaR t ρ * bh.normOmegaZ t ρ)) :=
    funext fun t ↦ by linarith [bh.partialR_normOmegaZ_sub_partialZ_normOmegaR (z := t) hρ]
  have hzz : partialZZ bh.normOmegaR z ρ =
      partialRZ bh.normOmegaZ z ρ -
        ((partialZ bh.logEtaZ z ρ * bh.normOmegaR z ρ +
          bh.logEtaZ z ρ * partialZ bh.normOmegaR z ρ) -
          (partialZ bh.logEtaR z ρ * bh.normOmegaZ z ρ +
            bh.logEtaR z ρ * partialZ bh.normOmegaZ z ρ)) := by
    change deriv (fun t ↦ partialZ bh.normOmegaR t ρ) z = _
    rw [heq_z]
    exact (hdCr_z.sub ((hdAz.mul hdDz).sub (hdBz.mul hdCz))).deriv
  have hev_r : (fun r ↦ partialR bh.normOmegaR z r) =ᶠ[𝓝 ρ]
      (fun r ↦ -r⁻¹ * bh.normOmegaR z r +
        (bh.logEtaZ z r * bh.normOmegaZ z r + bh.logEtaR z r * bh.normOmegaR z r) -
        partialZ bh.normOmegaZ z r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    linarith [bh.partialZ_normOmegaZ_add_partialR_normOmegaR (z := z) hr]
  have hrr : partialRR bh.normOmegaR z ρ =
      (ρ ^ 2)⁻¹ * bh.normOmegaR z ρ - ρ⁻¹ * partialR bh.normOmegaR z ρ +
        ((partialR bh.logEtaZ z ρ * bh.normOmegaZ z ρ +
          bh.logEtaZ z ρ * partialR bh.normOmegaZ z ρ) +
          (partialR bh.logEtaR z ρ * bh.normOmegaR z ρ +
            bh.logEtaR z ρ * partialR bh.normOmegaR z ρ)) - partialZR bh.normOmegaZ z ρ := by
    change deriv (fun r ↦ partialR bh.normOmegaR z r) ρ = _
    have hd := ((((hasDerivAt_inv hρ.ne').neg).mul hdDr).add
      ((hdAr.mul hdCr).add (hdBr.mul hdDr))).sub hdCz_r
    rw [(hd.congr_of_eventuallyEq hev_r).deriv]
    dsimp only [Pi.neg_apply]
    simp only [neg_neg]; ring
  rw [cylindricalDriftLaplacian_def, hzz, hrr,
    partialZR_eq_partialRZ_of_contDiffOn bh.contDiffOn_normOmegaZ hρ]
  field_simp [hρ.ne']; ring

/-- **Bochner differential inequality for $\kappa = (|\nabla\omega|_q^2 + |\nabla\eta|_q^2)/\eta^2$
(Section 2.1, line 387)**:
$$e^{-2\gamma}\left(\partial_{zz}\kappa + \partial_{\rho\rho}\kappa +
\frac{1}{\rho}\partial_\rho\kappa\right) \ge \kappa^2.$$ -/
theorem driftLaplacian_gaussianCurvature_ge {z ρ : ℝ} (hρ : 0 < ρ) :
    bh.gaussianCurvature z ρ ^ 2 ≤
      exp (-2 * bh.gamma z ρ) * cylindricalDriftLaplacian bh.gaussianCurvature z ρ := by
  let S0 : ℝ → ℝ → ℝ := fun t r ↦
    bh.normOmegaZ t r ^ 2 + bh.normOmegaR t r ^ 2 + bh.logEtaZ t r ^ 2 + bh.logEtaR t r ^ 2
  let E2g : ℝ → ℝ → ℝ := fun t r ↦ exp (-2 * bh.gamma t r)
  have hE2g_s : ContDiffOn ℝ ∞ (Function.uncurry E2g) (univ ×ˢ Ioi 0) :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul bh.gamma_smooth)
  have hS0_s : ContDiffOn ℝ ∞ (Function.uncurry S0) (univ ×ˢ Ioi 0) :=
    (((bh.contDiffOn_normOmegaZ.pow 2).add (bh.contDiffOn_normOmegaR.pow 2)).add
      (bh.contDiffOn_logEtaZ.pow 2)).add (bh.contDiffOn_logEtaR.pow 2)
  have hgc_eq : ∀ t r, 0 < r → bh.gaussianCurvature t r = E2g t r * S0 t r := fun t r hr ↦ by
    have heta : bh.eta t r ≠ 0 := (bh.eta_pos t r hr).ne'
    rw [bh.gaussianCurvature_def]
    dsimp only [E2g, S0, normOmegaZ, normOmegaR, logEtaZ, logEtaR]
    field_simp [heta]
  have hL_gc : cylindricalDriftLaplacian bh.gaussianCurvature z ρ =
      cylindricalDriftLaplacian (fun t r ↦ E2g t r * S0 t r) z ρ := by
    have hzz_eq : partialZZ bh.gaussianCurvature z ρ =
        partialZZ (fun t r ↦ E2g t r * S0 t r) z ρ := by
      change deriv (fun t ↦ deriv (fun s ↦ bh.gaussianCurvature s ρ) t) z =
        deriv (fun t ↦ deriv (fun s ↦ E2g s ρ * S0 s ρ) t) z
      have : (fun t ↦ deriv (fun s ↦ bh.gaussianCurvature s ρ) t) =
          (fun t ↦ deriv (fun s ↦ E2g s ρ * S0 s ρ) t) := by
        ext t; congr 1; ext s; exact hgc_eq s ρ hρ
      rw [this]
    have hrr_eq : partialRR bh.gaussianCurvature z ρ =
        partialRR (fun t r ↦ E2g t r * S0 t r) z ρ := by
      change deriv (fun r ↦ deriv (fun s ↦ bh.gaussianCurvature z s) r) ρ =
        deriv (fun r ↦ deriv (fun s ↦ E2g z s * S0 z s) r) ρ
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds hρ] with r hr
        exact Filter.EventuallyEq.deriv_eq (by
          filter_upwards [Ioi_mem_nhds hr] with s hs; exact hgc_eq z s hs))
    have hr_eq : partialR bh.gaussianCurvature z ρ =
        partialR (fun t r ↦ E2g t r * S0 t r) z ρ := by
      rw [partialR_def, partialR_def]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds hρ] with r hr; exact hgc_eq z r hr)
    rw [cylindricalDriftLaplacian_def, cylindricalDriftLaplacian_def, hzz_eq, hrr_eq, hr_eq]
  obtain ⟨hdAz, hdBz, hdCz, hdDz, hdAr, hdBr, hdCr, hdDr⟩ := bh.hasDerivAt_norm_fields hρ
  have hdS0_z : partialZ S0 z ρ = 2 * (bh.normOmegaZ z ρ * partialZ bh.normOmegaZ z ρ +
      bh.normOmegaR z ρ * partialZ bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * partialZ bh.logEtaZ z ρ +
      bh.logEtaR z ρ * partialZ bh.logEtaR z ρ) := by
    have hd : HasDerivAt (fun t ↦ S0 t ρ) _ z :=
      (((hdCz.fun_pow 2).add (hdDz.fun_pow 2)).add (hdAz.fun_pow 2)).add (hdBz.fun_pow 2)
    change deriv (fun t ↦ S0 t ρ) z = _
    rw [hd.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hdS0_r : partialR S0 z ρ = 2 * (bh.normOmegaZ z ρ * partialR bh.normOmegaZ z ρ +
      bh.normOmegaR z ρ * partialR bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * partialR bh.logEtaZ z ρ +
      bh.logEtaR z ρ * partialR bh.logEtaR z ρ) := by
    have hd : HasDerivAt (fun r ↦ S0 z r) _ ρ :=
      (((hdCr.fun_pow 2).add (hdDr.fun_pow 2)).add (hdAr.fun_pow 2)).add (hdBr.fun_pow 2)
    change deriv (fun r ↦ S0 z r) ρ = _
    rw [hd.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hsq_lap : ∀ {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)),
      cylindricalDriftLaplacian (fun t r ↦ u t r ^ 2) z ρ =
        2 * u z ρ * cylindricalDriftLaplacian u z ρ +
          2 * (partialZ u z ρ ^ 2 + partialR u z ρ ^ 2) := fun {u} hu ↦ by
    have heq : (fun t r ↦ u t r ^ 2) = (fun t r ↦ u t r * u t r) := by ext t r; ring
    rw [heq, cylindricalDriftLaplacian_mul_smooth hu hu hρ]; ring
  have hLS0 : cylindricalDriftLaplacian S0 z ρ =
      2 * (bh.normOmegaZ z ρ * cylindricalDriftLaplacian bh.normOmegaZ z ρ +
        partialZ bh.normOmegaZ z ρ ^ 2 + partialR bh.normOmegaZ z ρ ^ 2 +
        bh.normOmegaR z ρ * cylindricalDriftLaplacian bh.normOmegaR z ρ +
        partialZ bh.normOmegaR z ρ ^ 2 + partialR bh.normOmegaR z ρ ^ 2 +
        bh.logEtaZ z ρ * cylindricalDriftLaplacian bh.logEtaZ z ρ +
        partialZ bh.logEtaZ z ρ ^ 2 + partialR bh.logEtaZ z ρ ^ 2 +
        bh.logEtaR z ρ * cylindricalDriftLaplacian bh.logEtaR z ρ +
        partialZ bh.logEtaR z ρ ^ 2 + partialR bh.logEtaR z ρ ^ 2) := by
    have h1 := cylindricalDriftLaplacian_add_smooth (z := z)
      (u := fun t r ↦ bh.normOmegaZ t r ^ 2 + bh.normOmegaR t r ^ 2 + bh.logEtaZ t r ^ 2)
      (v := fun t r ↦ bh.logEtaR t r ^ 2)
      (((bh.contDiffOn_normOmegaZ.pow 2).add (bh.contDiffOn_normOmegaR.pow 2)).add
        (bh.contDiffOn_logEtaZ.pow 2)) (bh.contDiffOn_logEtaR.pow 2) hρ
    have h2 := cylindricalDriftLaplacian_add_smooth (z := z)
      (u := fun t r ↦ bh.normOmegaZ t r ^ 2 + bh.normOmegaR t r ^ 2)
      (v := fun t r ↦ bh.logEtaZ t r ^ 2)
      ((bh.contDiffOn_normOmegaZ.pow 2).add (bh.contDiffOn_normOmegaR.pow 2))
      (bh.contDiffOn_logEtaZ.pow 2) hρ
    have h3 := cylindricalDriftLaplacian_add_smooth (z := z)
      (u := fun t r ↦ bh.normOmegaZ t r ^ 2)
      (v := fun t r ↦ bh.normOmegaR t r ^ 2)
      (bh.contDiffOn_normOmegaZ.pow 2) (bh.contDiffOn_normOmegaR.pow 2) hρ
    dsimp only [S0]
    rw [h1, h2, h3, hsq_lap bh.contDiffOn_normOmegaZ, hsq_lap bh.contDiffOn_normOmegaR,
      hsq_lap bh.contDiffOn_logEtaZ, hsq_lap bh.contDiffOn_logEtaR]
    ring
  have hdE2g_z : partialZ E2g z ρ = E2g z ρ * (-2 * partialZ bh.gamma z ρ) :=
    (((bh.gamma_diff_z z ρ hρ).hasDerivAt.const_mul (-2)).exp).deriv
  have hdE2g_r : partialR E2g z ρ = E2g z ρ * (-2 * partialR bh.gamma z ρ) :=
    (((bh.gamma_diff_r z ρ hρ).hasDerivAt.const_mul (-2)).exp).deriv
  have eAr := bh.partialR_logEtaZ_eq_partialZ_logEtaR (z := z) hρ
  have eBr : partialR bh.logEtaR z ρ = -ρ⁻¹ * bh.logEtaR z ρ -
      (bh.normOmegaZ z ρ ^ 2 + bh.normOmegaR z ρ ^ 2) - partialZ bh.logEtaZ z ρ := by
    linarith [bh.partialZ_logEtaZ_add_partialR_logEtaR (z := z) hρ]
  have eCr : partialR bh.normOmegaZ z ρ = partialZ bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * bh.normOmegaR z ρ - bh.logEtaR z ρ * bh.normOmegaZ z ρ := by
    linarith [bh.partialR_normOmegaZ_sub_partialZ_normOmegaR (z := z) hρ]
  have eDr : partialR bh.normOmegaR z ρ = -ρ⁻¹ * bh.normOmegaR z ρ +
      bh.logEtaZ z ρ * bh.normOmegaZ z ρ + bh.logEtaR z ρ * bh.normOmegaR z ρ -
        partialZ bh.normOmegaZ z ρ := by
    linarith [bh.partialZ_normOmegaZ_add_partialR_normOmegaR (z := z) hρ]
  rw [hL_gc, cylindricalDriftLaplacian_mul_smooth hE2g_s hS0_s hρ,
    cylindricalDriftLaplacian_exp_neg_two_mul bh.gamma_smooth hρ,
    bh.cylindricalDriftLaplacian_gamma_eq hρ, hdE2g_z, hdE2g_r, hdS0_z, hdS0_r, hLS0,
    bh.driftLap_logEtaZ hρ, bh.driftLap_logEtaR hρ, bh.driftLap_normOmegaZ hρ,
    bh.driftLap_normOmegaR hρ, eAr, eBr, eCr, eDr, bh.partialZ_gamma_eq_norm hρ,
    bh.partialR_gamma_eq_norm hρ, hgc_eq z ρ hρ]
  set A := bh.logEtaZ z ρ
  set B := bh.logEtaR z ρ
  set C := bh.normOmegaZ z ρ
  set D := bh.normOmegaR z ρ
  set Az := partialZ bh.logEtaZ z ρ
  set Bz := partialZ bh.logEtaR z ρ
  set Cz := partialZ bh.normOmegaZ z ρ
  set Dz := partialZ bh.normOmegaR z ρ
  set gz := (ρ / 2) * (A * B + C * D)
  set gr := (ρ / 4) * ((B ^ 2 - A ^ 2) + (D ^ 2 - C ^ 2))
  set P1 := -gz * A + gr * B + B / (2 * ρ) + C ^ 2
  set P2 := -gr * A - gz * B + C * D
  set P3 := -gz * C + gr * D + D / (2 * ρ) - A * C
  set P4 := -gr * C - gz * D - B * C
  have hE_pos : 0 ≤ E2g z ρ ^ 2 := sq_nonneg _
  have hrem_nn : 0 ≤ 4 * ((Az + P1) ^ 2 + (Bz + P2) ^ 2 + (Cz + P3) ^ 2 + (Dz + P4) ^ 2) +
      3 * (B ^ 2 + D ^ 2) / ρ ^ 2 + 2 * (A * D - B * C) ^ 2 := by positivity
  have hid : exp (-2 * bh.gamma z ρ) *
      (E2g z ρ * (2 * (C * (Az * C + A * Cz + Bz * D + B * Dz +
          (Bz * D + A * (-ρ⁻¹ * D + A * C + B * D - Cz) -
            (-ρ⁻¹ * B - (C ^ 2 + D ^ 2) - Az) * C - B * (Dz + A * D - B * C)) +
          ρ⁻¹ * (A * D - B * C)) + Cz ^ 2 + (Dz + A * D - B * C) ^ 2 +
        D * (ρ⁻¹ ^ 2 * D +
          (Bz * C + A * (Dz + A * D - B * C) +
            (-ρ⁻¹ * B - (C ^ 2 + D ^ 2) - Az) * D + B * (-ρ⁻¹ * D + A * C + B * D - Cz)) -
          (Az * D + A * Dz - Bz * C - B * Cz)) +
        Dz ^ 2 + (-ρ⁻¹ * D + A * C + B * D - Cz) ^ 2 +
        A * (-2 * (C * Cz + D * Dz)) + Az ^ 2 + Bz ^ 2 +
        B * (ρ⁻¹ ^ 2 * B -
          2 * (C * (Dz + A * D - B * C) + D * (-ρ⁻¹ * D + A * C + B * D - Cz))) +
        Bz ^ 2 + (-ρ⁻¹ * B - (C ^ 2 + D ^ 2) - Az) ^ 2)) +
      S0 z ρ * (exp (-2 * bh.gamma z ρ) * (-2 * (-(1 / 2) * (A ^ 2 + C ^ 2)) +
        4 * (gz ^ 2 + gr ^ 2))) +
      2 * (E2g z ρ * (-2 * gz) * (2 * (C * Cz + D * Dz + A * Az + B * Bz)) +
        E2g z ρ * (-2 * gr) * (2 * (C * (Dz + A * D - B * C) +
          D * (-ρ⁻¹ * D + A * C + B * D - Cz) + A * Bz +
          B * (-ρ⁻¹ * B - (C ^ 2 + D ^ 2) - Az))))) =
      (E2g z ρ * S0 z ρ) ^ 2 + E2g z ρ ^ 2 *
        (4 * ((Az + P1) ^ 2 + (Bz + P2) ^ 2 + (Cz + P3) ^ 2 + (Dz + P4) ^ 2) +
          3 * (B ^ 2 + D ^ 2) / ρ ^ 2 + 2 * (A * D - B * C) ^ 2) := by
    dsimp only [E2g, S0, P1, P2, P3, P4, gz, gr]
    field_simp [hρ.ne']
    ring
  rw [hid]
  linarith [mul_nonneg hE_pos hrem_nn]

end PeriodicStationaryAxisymmetricBlackHole

end Papers.arxiv_2407_16960
