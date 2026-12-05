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

public import Papers.arxiv_2407_16960.ConformalGradientEstimate
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Static Rigidity of Periodic Vacuum 3+1 Black Holes

This module proves the asymptotic gradient, Hessian, non-conicality, and sub-quadratic circle-length
estimates on $(S = S^1_L \times \mathbb{R}^+, q = e^{2\gamma}(dz^2 + d\rho^2))$ together with the
three main non-existence / static rigidity theorems of Javier Peraza and Mart\'in Reiris
(`arXiv:2407.16960v1`, Sections 1.2, 1.3, 2.1, and 2.3):

- **Gradient and Hessian estimates (`\label{EST1}`, `\label{HGE}`)**: Derived from
  `WeylBochnerIdentities` and the interior Cheng--Yau estimate (`ConformalGradientEstimate`).
- **Divergent non-conicality and sub-quadratic circle-length decay (`\label{EST2}`,
  `\label{ELLSD}`)**: Derived from the Weyl quadrature equations (`\label{REE3}`), concavity and
  monotonicity of the circle-averaged conformal factor $\bar\gamma(\rho)$, and finite axial energy.
- **Theorems 1--3 (`\label{MAIN1}`, `\label{MAIN2}`, `\label{MAIN3}`)**: Unconditional $L/m \ge 4$
  rigidity for rotating periodic black holes (`four_le_periodMassRatio`) and non-existence of
  stationary rotating deformations of MKN black holes with $L/m < 4$ or $D/\sqrt{A} < 1/12$.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2407_16960

namespace PeriodicStationaryAxisymmetricBlackHole

variable (bh : PeriodicStationaryAxisymmetricBlackHole)

/-! ### 1. Cheng--Yau gradient and axial derivative estimates (`\label{EST1}`, `\label{HGE}`) -/

/-- **Curvature / harmonic-energy decay (`\label{EST1}`)**:
$$\kappa(z, \rho) = e^{-2\gamma(z, \rho)}
\frac{\omega_z^2 + \omega_\rho^2 + \eta_z^2 + \eta_\rho^2}{\eta^2}
\le \frac{32}{\mathrm{distBdy}(z, \rho)^2}.$$ -/
theorem gaussianCurvature_le_div_distBdy_sq {z ρ : ℝ} (hρ : 0 < ρ) :
    bh.gaussianCurvature z ρ ≤ 32 / bh.distBdy z ρ ^ 2 := by
  simpa only [div_one] using
    bh.le_const_div_distBdy_sq_of_driftLaplacian_ge_sq
      bh.contDiffOn_gaussianCurvature (fun _ _ _ ↦ bh.gaussianCurvature_nonneg)
      zero_lt_one
      (fun _ _ hρ' ↦ by simpa only [one_mul] using bh.driftLaplacian_gaussianCurvature_ge hρ')
      hρ

/-- **Radial gradient-squared decay (`\label{EST1}`)**:
$$\frac{|\nabla\rho|_q^2}{\rho^2} = \frac{e^{-2\gamma(z, \rho)}}{\rho^2}
\le \frac{32 / 3}{\mathrm{distBdy}(z, \rho)^2}.$$ -/
theorem rhoGradSq_le_div_distBdy_sq {z ρ : ℝ} (hρ : 0 < ρ) :
    bh.rhoGradSq z ρ ≤ (32 / 3) / bh.distBdy z ρ ^ 2 :=
  bh.le_const_div_distBdy_sq_of_driftLaplacian_ge_sq
    bh.contDiffOn_rhoGradSq (fun z' ρ' _ ↦ bh.rhoGradSq_nonneg z' ρ')
    (by norm_num : (0 : ℝ) < 3) (fun _ _ hρ' ↦ bh.driftLaplacian_rhoGradSq_ge hρ') hρ

/-- **Pointwise radial gradient decay (`\label{EST1}`)**:
$$\frac{e^{-\gamma(z, \rho)}}{\rho} \le \frac{4}{\mathrm{distBdy}(z, \rho)}.$$ -/
theorem exp_neg_gamma_div_rho_le {z ρ : ℝ} (hρ : 0 < ρ) :
    exp (-bh.gamma z ρ) / ρ ≤ 4 / bh.distBdy z ρ := by
  have hd : 0 < bh.distBdy z ρ := bh.distBdy_pos hρ
  have hsq : (exp (-bh.gamma z ρ) / ρ) ^ 2 ≤ (4 / bh.distBdy z ρ) ^ 2 := by
    have h1 : (exp (-bh.gamma z ρ) / ρ) ^ 2 = bh.rhoGradSq z ρ := by
      rw [bh.rhoGradSq_def, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; ring_nf
    rw [h1, div_pow]
    exact (bh.rhoGradSq_le_div_distBdy_sq hρ).trans
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_pos (div_pos (exp_pos _) hρ), abs_of_pos (div_pos (by norm_num) hd)] at habs

/-- **Twist potential gradient estimate (`\label{EST1}`)**:
$$|\partial_z \omega(z, \rho)| \le \frac{6 \, e^{\gamma(z, \rho)} \eta(z, \rho)}
{\mathrm{distBdy}(z, \rho)}.$$ -/
theorem abs_partialZ_omega_le {z ρ : ℝ} (hρ : 0 < ρ) :
    |partialZ bh.omega z ρ| ≤ 6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ := by
  have hd : 0 < bh.distBdy z ρ := bh.distBdy_pos hρ
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hgc := bh.gaussianCurvature_le_div_distBdy_sq (z := z) hρ
  rw [bh.gaussianCurvature_def] at hgc
  have hterm : exp (-2 * bh.gamma z ρ) * (partialZ bh.omega z ρ ^ 2 / bh.eta z ρ ^ 2) ≤
      36 / bh.distBdy z ρ ^ 2 := by
    have hle1 : partialZ bh.omega z ρ ^ 2 ≤
        partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2 +
          partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2 := by
      nlinarith [sq_nonneg (partialR bh.omega z ρ), sq_nonneg (partialZ bh.eta z ρ),
        sq_nonneg (partialR bh.eta z ρ)]
    calc exp (-2 * bh.gamma z ρ) * (partialZ bh.omega z ρ ^ 2 / bh.eta z ρ ^ 2)
        ≤ exp (-2 * bh.gamma z ρ) *
            ((partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2 +
              partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) / bh.eta z ρ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hle1 (sq_nonneg _)) (exp_pos _).le
      _ ≤ 32 / bh.distBdy z ρ ^ 2 := hgc
      _ ≤ 36 / bh.distBdy z ρ ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hexp_id : exp (2 * bh.gamma z ρ) * exp (-2 * bh.gamma z ρ) = 1 := by
    rw [← Real.exp_add, show 2 * bh.gamma z ρ + -2 * bh.gamma z ρ = 0 by ring, Real.exp_zero]
  have hsq : partialZ bh.omega z ρ ^ 2 ≤
      (6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hterm
      (mul_nonneg (exp_pos (2 * bh.gamma z ρ)).le (sq_nonneg (bh.eta z ρ)))
    have hlhs : exp (2 * bh.gamma z ρ) * bh.eta z ρ ^ 2 *
        (exp (-2 * bh.gamma z ρ) * (partialZ bh.omega z ρ ^ 2 / bh.eta z ρ ^ 2)) =
        partialZ bh.omega z ρ ^ 2 := by
      calc exp (2 * bh.gamma z ρ) * bh.eta z ρ ^ 2 *
            (exp (-2 * bh.gamma z ρ) * (partialZ bh.omega z ρ ^ 2 / bh.eta z ρ ^ 2))
          = (exp (2 * bh.gamma z ρ) * exp (-2 * bh.gamma z ρ)) *
              (bh.eta z ρ ^ 2 * (partialZ bh.omega z ρ ^ 2 / bh.eta z ρ ^ 2)) := by ring
        _ = 1 * partialZ bh.omega z ρ ^ 2 := by
              rw [hexp_id, mul_div_cancel₀ _ (pow_ne_zero 2 heta.ne')]
        _ = partialZ bh.omega z ρ ^ 2 := one_mul _
    have hrhs : exp (2 * bh.gamma z ρ) * bh.eta z ρ ^ 2 * (36 / bh.distBdy z ρ ^ 2) =
        (6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ) ^ 2 := by
      have h2g : exp (bh.gamma z ρ) ^ 2 = exp (2 * bh.gamma z ρ) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      field_simp [hd.ne']
      rw [h2g]; ring
    rwa [hlhs, hrhs] at hm
  have habs : |partialZ bh.omega z ρ| ≤
      |6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ| := sq_le_sq.mp hsq
  exact habs.trans_eq
    (abs_of_pos (div_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) heta) hd))

/-- **Killing norm gradient estimate (`\label{EST1}`)**:
$$|\partial_z \eta(z, \rho)| \le \frac{6 \, e^{\gamma(z, \rho)} \eta(z, \rho)}
{\mathrm{distBdy}(z, \rho)}.$$ -/
theorem abs_partialZ_eta_le {z ρ : ℝ} (hρ : 0 < ρ) :
    |partialZ bh.eta z ρ| ≤ 6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ := by
  have hd : 0 < bh.distBdy z ρ := bh.distBdy_pos hρ
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hgc := bh.gaussianCurvature_le_div_distBdy_sq (z := z) hρ
  rw [bh.gaussianCurvature_def] at hgc
  have hterm : exp (-2 * bh.gamma z ρ) * (partialZ bh.eta z ρ ^ 2 / bh.eta z ρ ^ 2) ≤
      36 / bh.distBdy z ρ ^ 2 := by
    have hle1 : partialZ bh.eta z ρ ^ 2 ≤
        partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2 +
          partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2 := by
      nlinarith [sq_nonneg (partialZ bh.omega z ρ), sq_nonneg (partialR bh.omega z ρ),
        sq_nonneg (partialR bh.eta z ρ)]
    calc exp (-2 * bh.gamma z ρ) * (partialZ bh.eta z ρ ^ 2 / bh.eta z ρ ^ 2)
        ≤ exp (-2 * bh.gamma z ρ) *
            ((partialZ bh.omega z ρ ^ 2 + partialR bh.omega z ρ ^ 2 +
              partialZ bh.eta z ρ ^ 2 + partialR bh.eta z ρ ^ 2) / bh.eta z ρ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hle1 (sq_nonneg _)) (exp_pos _).le
      _ ≤ 32 / bh.distBdy z ρ ^ 2 := hgc
      _ ≤ 36 / bh.distBdy z ρ ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hexp_id : exp (2 * bh.gamma z ρ) * exp (-2 * bh.gamma z ρ) = 1 := by
    rw [← Real.exp_add, show 2 * bh.gamma z ρ + -2 * bh.gamma z ρ = 0 by ring, Real.exp_zero]
  have hsq : partialZ bh.eta z ρ ^ 2 ≤
      (6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hterm
      (mul_nonneg (exp_pos (2 * bh.gamma z ρ)).le (sq_nonneg (bh.eta z ρ)))
    have hlhs : exp (2 * bh.gamma z ρ) * bh.eta z ρ ^ 2 *
        (exp (-2 * bh.gamma z ρ) * (partialZ bh.eta z ρ ^ 2 / bh.eta z ρ ^ 2)) =
        partialZ bh.eta z ρ ^ 2 := by
      calc exp (2 * bh.gamma z ρ) * bh.eta z ρ ^ 2 *
            (exp (-2 * bh.gamma z ρ) * (partialZ bh.eta z ρ ^ 2 / bh.eta z ρ ^ 2))
          = (exp (2 * bh.gamma z ρ) * exp (-2 * bh.gamma z ρ)) *
              (bh.eta z ρ ^ 2 * (partialZ bh.eta z ρ ^ 2 / bh.eta z ρ ^ 2)) := by ring
        _ = 1 * partialZ bh.eta z ρ ^ 2 := by
              rw [hexp_id, mul_div_cancel₀ _ (pow_ne_zero 2 heta.ne')]
        _ = partialZ bh.eta z ρ ^ 2 := one_mul _
    have hrhs : exp (2 * bh.gamma z ρ) * bh.eta z ρ ^ 2 * (36 / bh.distBdy z ρ ^ 2) =
        (6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ) ^ 2 := by
      have h2g : exp (bh.gamma z ρ) ^ 2 = exp (2 * bh.gamma z ρ) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      field_simp [hd.ne']
      rw [h2g]; ring
    rwa [hlhs, hrhs] at hm
  have habs : |partialZ bh.eta z ρ| ≤
      |6 * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ| := sq_le_sq.mp hsq
  exact habs.trans_eq
    (abs_of_pos (div_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) heta) hd))

/-- Axial derivative formula for $|\nabla\rho|_q^2 / \rho^2 = e^{-2\gamma}/\rho^2$. -/
theorem hasDerivAt_rhoGradSq_z {z ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ exp (-2 * bh.gamma t ρ) / ρ ^ 2)
      ((exp (-2 * bh.gamma z ρ) * (-2 * partialZ bh.gamma z ρ)) / ρ ^ 2) z :=
  (((bh.gamma_diff_z z ρ hρ).hasDerivAt.const_mul (-2)).exp).div_const (ρ ^ 2)

/-- Continuity in $z$ of $\partial_z(e^{-2\gamma(z, \rho)} / \rho^2)$ for fixed $\rho > 0$. -/
theorem continuous_partialZ_rhoGradSq_z {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun z ↦ partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ) := by
  have heq : (fun z ↦ partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ) =
      fun z ↦ (exp (-2 * bh.gamma z ρ) * (-2 * partialZ bh.gamma z ρ)) / ρ ^ 2 :=
    funext fun z ↦ (bh.hasDerivAt_rhoGradSq_z hρ).deriv
  rw [heq]
  exact (((Real.continuous_exp.comp (continuous_const.mul (bh.gamma_continuous_z hρ))).mul
    (continuous_const.mul (bh.partialZ_gamma_continuous_z ρ hρ)))).div_const (ρ ^ 2)

/-- **Axial derivative / Hessian estimate for $|\nabla\rho|_q^2 / \rho^2$ (`\label{HGE}`)**:
$$\left|\partial_z\left(\frac{e^{-2\gamma(z, \rho)}}{\rho^2}\right)\right| \le
\frac{64 \, e^{\gamma(z, \rho)}}{\mathrm{distBdy}(z, \rho)^3}.$$ -/
theorem abs_partialZ_rhoGradSq_le {z ρ : ℝ} (hρ : 0 < ρ) :
    |partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ| ≤
      64 * exp (bh.gamma z ρ) / bh.distBdy z ρ ^ 3 := by
  have hd : 0 < bh.distBdy z ρ := bh.distBdy_pos hρ
  have heta : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
  have hderiv : partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ =
      -2 * partialZ bh.gamma z ρ * (exp (-2 * bh.gamma z ρ) / ρ ^ 2) := by
    rw [partialZ_def, (bh.hasDerivAt_rhoGradSq_z hρ).deriv]; ring
  have hgz_bound : 2 * |partialZ bh.gamma z ρ| ≤
      (ρ / 2) * exp (2 * bh.gamma z ρ) * bh.gaussianCurvature z ρ := by
    rw [bh.partialZ_gamma_eq_norm hρ]
    set A := bh.logEtaZ z ρ
    set B := bh.logEtaR z ρ
    set C := bh.normOmegaZ z ρ
    set D := bh.normOmegaR z ρ
    have habs_abcd : 2 * |A * B + C * D| ≤ C ^ 2 + D ^ 2 + A ^ 2 + B ^ 2 := by
      rw [ ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (A + B), sq_nonneg (C + D)]
      · nlinarith [sq_nonneg (A - B), sq_nonneg (C - D)]
    have hgc_id : exp (2 * bh.gamma z ρ) * bh.gaussianCurvature z ρ =
        C ^ 2 + D ^ 2 + A ^ 2 + B ^ 2 := by
      rw [bh.gaussianCurvature_def, ← mul_assoc, ← Real.exp_add,
        show 2 * bh.gamma z ρ + -2 * bh.gamma z ρ = 0 by ring, Real.exp_zero, one_mul]
      dsimp only [A, B, C, D]
      rw [bh.normOmegaZ_def, bh.normOmegaR_def, bh.logEtaZ_def, bh.logEtaR_def]
      field_simp [heta.ne']
    rw [abs_mul, abs_of_pos (half_pos hρ), ← mul_assoc,
      show (2 : ℝ) * (ρ / 2) = ρ by ring, show ρ * |A * B + C * D| =
        (ρ / 2) * (2 * |A * B + C * D|) by ring, mul_assoc, hgc_id]
    exact mul_le_mul_of_nonneg_left habs_abcd (half_pos hρ).le
  have hexp_id2 : exp (2 * bh.gamma z ρ) * exp (-2 * bh.gamma z ρ) = 1 := by
    rw [← Real.exp_add, show 2 * bh.gamma z ρ + -2 * bh.gamma z ρ = 0 by ring, Real.exp_zero]
  have hexp_id1 : exp (-bh.gamma z ρ) * exp (bh.gamma z ρ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hderiv, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
    abs_of_pos (div_pos (exp_pos _) (sq_pos_of_pos hρ))]
  calc 2 * |partialZ bh.gamma z ρ| * (exp (-2 * bh.gamma z ρ) / ρ ^ 2)
      ≤ ((ρ / 2) * exp (2 * bh.gamma z ρ) * bh.gaussianCurvature z ρ) *
          (exp (-2 * bh.gamma z ρ) / ρ ^ 2) :=
        mul_le_mul_of_nonneg_right hgz_bound (by positivity)
    _ = (1 / 2) * bh.gaussianCurvature z ρ * (exp (-bh.gamma z ρ) / ρ) *
          exp (bh.gamma z ρ) := by
        have hρ_div : ρ / ρ ^ 2 = 1 / ρ := by field_simp [hρ.ne']
        calc ((ρ / 2) * exp (2 * bh.gamma z ρ) * bh.gaussianCurvature z ρ) *
              (exp (-2 * bh.gamma z ρ) / ρ ^ 2)
            = (1 / 2) * bh.gaussianCurvature z ρ *
                (exp (2 * bh.gamma z ρ) * exp (-2 * bh.gamma z ρ)) * (ρ / ρ ^ 2) := by ring
          _ = (1 / 2) * bh.gaussianCurvature z ρ * 1 * (1 / ρ) := by rw [hexp_id2, hρ_div]
          _ = (1 / 2) * bh.gaussianCurvature z ρ * (1 / ρ) *
                (exp (-bh.gamma z ρ) * exp (bh.gamma z ρ)) := by rw [hexp_id1]; ring
          _ = (1 / 2) * bh.gaussianCurvature z ρ * (exp (-bh.gamma z ρ) / ρ) *
                exp (bh.gamma z ρ) := by ring
    _ ≤ (1 / 2) * (32 / bh.distBdy z ρ ^ 2) * (4 / bh.distBdy z ρ) *
          exp (bh.gamma z ρ) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have h1 := bh.gaussianCurvature_le_div_distBdy_sq (z := z) hρ
        have h2 := bh.exp_neg_gamma_div_rho_le (z := z) hρ
        have h1' : (1 / 2) * bh.gaussianCurvature z ρ ≤ (1 / 2) * (32 / bh.distBdy z ρ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        exact mul_le_mul h1' h2 (by positivity) (by positivity)
    _ = 64 * exp (bh.gamma z ρ) / bh.distBdy z ρ ^ 3 := by
        field_simp [hd.ne']; ring

/-! ### 2. Concavity of circle-averaged $\bar\gamma(\rho)$ and divergent circle estimates
(`\label{EST2}`, `\label{ELLSD}`) -/

private lemma hasDerivAt_circleIntegral_of_contDiffOn {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioi 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ ∫ z in (-bh.period / 2)..(bh.period / 2), u z r)
      (∫ z in (-bh.period / 2)..(bh.period / 2), partialR u z ρ) ρ := by
  have hL : 0 < bh.period := bh.period_pos
  have hab : -bh.period / 2 ≤ bh.period / 2 := by linarith
  have hdu : ContDiffOn ℝ ∞ (Function.uncurry (partialR u)) (univ ×ˢ Ioi 0) :=
    contDiffOn_partialR hu
  let K : Set (ℝ × ℝ) := Icc (-bh.period / 2) (bh.period / 2) ×ˢ Icc (ρ / 2) (3 * ρ / 2)
  have hK_sub : K ⊆ univ ×ˢ Ioi 0 := fun p hp ↦
    ⟨trivial, Set.mem_Ioi.mpr (by linarith [hp.2.1])⟩
  have hK_ne : K.Nonempty :=
    ⟨(0, ρ), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨pm, _, hpm⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_isMaxOn hK_ne
    (hdu.continuousOn.mono hK_sub).norm
  have heq : (fun r ↦ ∫ z in (-bh.period / 2)..(bh.period / 2), u z r) =
      fun r ↦ ∫ z, u z r ∂(volume.restrict (Ioc (-bh.period / 2) (bh.period / 2))) :=
    funext fun _ ↦ intervalIntegral.integral_of_le hab
  rw [heq, intervalIntegral.integral_of_le hab]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z ↦ u z r)
    (F' := fun r z ↦ partialR u z r)
    (μ := volume.restrict (Ioc (-bh.period / 2) (bh.period / 2)))
    (bound := fun _ ↦ ‖Function.uncurry (partialR u) pm‖)
    (Metric.ball_mem_nhds ρ (half_pos hρ))
    (by
      filter_upwards [Ioi_mem_nhds hρ] with r hr
      have hc : Continuous (fun z ↦ u z r) :=
        hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, hr⟩
      exact hc.aestronglyMeasurable)
    (by
      have hc : Continuous (fun z ↦ u z ρ) :=
        hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, hρ⟩
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (by
      have hc : Continuous (fun z ↦ partialR u z ρ) :=
        hdu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, hρ⟩
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      intro r hr
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      exact hpm (a := (z, r)) ⟨⟨hz.1.le, hz.2⟩, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z _
      intro r hr
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      have hr_pos : 0 < r := by linarith [hr.1]
      exact (hasDerivAt_r_fderiv_of_contDiffOn (z := z) hu hr_pos).congr_deriv
        (partialR_eq_fderiv_of_contDiffOn (z := z) hu hr_pos).symm)).2

private lemma partialZ_gamma_periodic (z ρ : ℝ) (hρ : 0 < ρ) :
    partialZ bh.gamma (z + bh.period) ρ = partialZ bh.gamma z ρ := by
  have hd1 := ((bh.gamma_diff_z (z + bh.period) ρ hρ).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const bh.period)).deriv
  rw [mul_one] at hd1
  have hfun : (fun t ↦ bh.gamma (t + bh.period) ρ) = fun t ↦ bh.gamma t ρ :=
    funext fun t ↦ bh.gamma_periodic t ρ
  change deriv (fun t ↦ bh.gamma (t + bh.period) ρ) z = _ at hd1
  rw [hfun] at hd1
  exact hd1.symm

private lemma integral_partialZZ_gamma_eq_zero {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ z in (-bh.period / 2)..(bh.period / 2), partialZZ bh.gamma z ρ) = 0 := by
  have hint : IntervalIntegrable (fun z ↦ partialZZ bh.gamma z ρ)
      volume (-bh.period / 2) (bh.period / 2) :=
    ((contDiffOn_partialZZ bh.gamma_smooth).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hρ⟩).intervalIntegrable _ _
  have hftc : (∫ z in (-bh.period / 2)..(bh.period / 2), partialZZ bh.gamma z ρ) =
      partialZ bh.gamma (bh.period / 2) ρ - partialZ bh.gamma (-bh.period / 2) ρ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hasDerivAt_z_fderiv_of_contDiffOn (contDiffOn_partialZ bh.gamma_smooth)
        hρ).congr_deriv
        (partialZ_eq_fderiv_of_contDiffOn (contDiffOn_partialZ bh.gamma_smooth) hρ).symm)
      hint
  have hper := bh.partialZ_gamma_periodic (-bh.period / 2) ρ hρ
  rw [show -bh.period / 2 + bh.period = bh.period / 2 by ring] at hper
  rw [hftc, hper, sub_self]

/-- Circle-averaged conformal factor
$\bar\gamma(\rho) := \frac{1}{L}\int_{-L/2}^{L/2} \gamma(z, \rho)\,dz$. -/
noncomputable def gammaAvg (ρ : ℝ) : ℝ :=
  (1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), bh.gamma z ρ

/-- Radial derivative
$\bar\gamma'(\rho) = \frac{1}{L}\int_{-L/2}^{L/2} \partial_\rho\gamma(z, \rho)\,dz$
of the circle-averaged conformal factor. -/
noncomputable def gammaAvgDeriv (ρ : ℝ) : ℝ :=
  (1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.gamma z ρ

/-- Circle axial harmonic-map energy
$J_z(\rho) := \int_{-L/2}^{L/2} (A(z, \rho)^2 + C(z, \rho)^2)\,dz \ge 0$. -/
noncomputable def axialEnergy (ρ : ℝ) : ℝ :=
  ∫ z in (-bh.period / 2)..(bh.period / 2), (bh.logEtaZ z ρ ^ 2 + bh.normOmegaZ z ρ ^ 2)

private lemma axialEnergy_nonneg (ρ : ℝ) : 0 ≤ bh.axialEnergy ρ :=
  intervalIntegral.integral_nonneg (by linarith [bh.period_pos]) fun _ _ ↦ by positivity

private lemma continuousOn_axialEnergy : ContinuousOn bh.axialEnergy (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro ρ hρ
  exact (bh.hasDerivAt_circleIntegral_of_contDiffOn
    (u := fun z r ↦ bh.logEtaZ z r ^ 2 + bh.normOmegaZ z r ^ 2)
    ((bh.contDiffOn_logEtaZ.pow 2).add (bh.contDiffOn_normOmegaZ.pow 2)) hρ).continuousAt

private lemma hasDerivAt_gammaAvg {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt bh.gammaAvg (bh.gammaAvgDeriv ρ) ρ :=
  (bh.hasDerivAt_circleIntegral_of_contDiffOn bh.gamma_smooth hρ).const_mul (1 / bh.period)

private lemma hasDerivAt_gammaAvgDeriv {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt bh.gammaAvgDeriv
      ((1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.gamma z ρ) ρ :=
  (bh.hasDerivAt_circleIntegral_of_contDiffOn
    (contDiffOn_partialR bh.gamma_smooth) hρ).const_mul (1 / bh.period)

private lemma gammaAvgDeriv_antitone {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) :
    bh.gammaAvgDeriv ρ₂ ≤ bh.gammaAvgDeriv ρ₁ := by
  let g2 : ℝ → ℝ := fun r ↦
    (1 / bh.period) * ∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.gamma z r
  have hg2_cont : ContinuousOn g2 (Icc ρ₁ ρ₂) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hρ₁ hr.1
    exact ((bh.hasDerivAt_circleIntegral_of_contDiffOn
      (contDiffOn_partialRR bh.gamma_smooth) hr_pos).const_mul
      (1 / bh.period)).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := bh.gammaAvgDeriv) (f' := g2) (a := ρ₁) (b := ρ₂)
    (fun r hr ↦ by
      rw [uIcc_of_le hle] at hr
      exact bh.hasDerivAt_gammaAvgDeriv (lt_of_lt_of_le hρ₁ hr.1))
    (hg2_cont.intervalIntegrable_of_Icc hle)
  have hg2_np : ∀ r ∈ Icc ρ₁ ρ₂, g2 r ≤ 0 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hρ₁ hr.1
    have hint_zz : IntervalIntegrable (fun z ↦ partialZZ bh.gamma z r)
        volume (-bh.period / 2) (bh.period / 2) :=
      ((contDiffOn_partialZZ bh.gamma_smooth).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hr_pos⟩).intervalIntegrable _ _
    have hint_rr : IntervalIntegrable (fun z ↦ partialRR bh.gamma z r)
        volume (-bh.period / 2) (bh.period / 2) :=
      (bh.partialRR_gamma_continuous_z r hr_pos).intervalIntegrable _ _
    have hsum : (∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.gamma z r) =
        ∫ z in (-bh.period / 2)..(bh.period / 2),
          (partialZZ bh.gamma z r + partialRR bh.gamma z r) := by
      rw [intervalIntegral.integral_add hint_zz hint_rr,
        bh.integral_partialZZ_gamma_eq_zero hr_pos, zero_add]
    have hint_le : (∫ z in (-bh.period / 2)..(bh.period / 2),
        (partialZZ bh.gamma z r + partialRR bh.gamma z r)) ≤ 0 := by
      simpa only [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_on (by linarith [bh.period_pos])
          (hint_zz.add hint_rr) intervalIntegrable_const
          fun z _ ↦ bh.laplacian_gamma_nonpos hr_pos
    dsimp only [g2]
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity [bh.period_pos]) hint_le
  have hint_np : (∫ r in ρ₁..ρ₂, g2 r) ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on hle (hg2_cont.intervalIntegrable_of_Icc hle)
        intervalIntegrable_const hg2_np
  linarith

private lemma hasDerivAt_mul_gammaAvgDeriv {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ r * bh.gammaAvgDeriv r)
      (-(ρ / (2 * bh.period)) * bh.axialEnergy ρ) ρ := by
  have hL : 0 < bh.period := bh.period_pos
  have hd := (hasDerivAt_id ρ).fun_mul (bh.hasDerivAt_gammaAvgDeriv hρ)
  refine hd.congr_deriv ?_
  dsimp only [id_eq, gammaAvgDeriv, axialEnergy]
  have hint_zz : IntervalIntegrable (fun z ↦ partialZZ bh.gamma z ρ)
      volume (-bh.period / 2) (bh.period / 2) :=
    ((contDiffOn_partialZZ bh.gamma_smooth).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hρ⟩).intervalIntegrable _ _
  have hint_rr : IntervalIntegrable (fun z ↦ partialRR bh.gamma z ρ)
      volume (-bh.period / 2) (bh.period / 2) :=
    (bh.partialRR_gamma_continuous_z ρ hρ).intervalIntegrable _ _
  have hint_r : IntervalIntegrable (fun z ↦ partialR bh.gamma z ρ)
      volume (-bh.period / 2) (bh.period / 2) :=
    (bh.partialR_gamma_continuous_z ρ hρ).intervalIntegrable _ _
  have hdrift : (∫ z in (-bh.period / 2)..(bh.period / 2),
      cylindricalDriftLaplacian bh.gamma z ρ) =
      -(1 / 2) * ∫ z in (-bh.period / 2)..(bh.period / 2),
        (bh.logEtaZ z ρ ^ 2 + bh.normOmegaZ z ρ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ bh.cylindricalDriftLaplacian_gamma_eq hρ
  have hsplit : (∫ z in (-bh.period / 2)..(bh.period / 2),
      cylindricalDriftLaplacian bh.gamma z ρ) =
      (∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.gamma z ρ) +
        ρ⁻¹ * ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.gamma z ρ := by
    have h1 : (fun z ↦ cylindricalDriftLaplacian bh.gamma z ρ) =
        fun z ↦ (partialZZ bh.gamma z ρ + partialRR bh.gamma z ρ) +
          ρ⁻¹ * partialR bh.gamma z ρ :=
      funext fun z ↦ cylindricalDriftLaplacian_def bh.gamma z ρ
    rw [h1, intervalIntegral.integral_add (hint_zz.add hint_rr) (hint_r.const_mul ρ⁻¹),
      intervalIntegral.integral_add hint_zz hint_rr,
      bh.integral_partialZZ_gamma_eq_zero hρ, zero_add,
      intervalIntegral.integral_const_mul]
  have hcomb : ρ * (∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.gamma z ρ) +
      (∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.gamma z ρ) =
      ρ * (-(1 / 2) * ∫ z in (-bh.period / 2)..(bh.period / 2),
        (bh.logEtaZ z ρ ^ 2 + bh.normOmegaZ z ρ ^ 2)) := by
    rw [← hdrift, hsplit]
    field_simp [hρ.ne']
  calc 1 * (1 / bh.period * ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.gamma z ρ) +
        ρ * (1 / bh.period * ∫ z in (-bh.period / 2)..(bh.period / 2), partialRR bh.gamma z ρ)
      = (1 / bh.period) * (ρ * (∫ z in (-bh.period / 2)..(bh.period / 2),
          partialRR bh.gamma z ρ) +
          ∫ z in (-bh.period / 2)..(bh.period / 2), partialR bh.gamma z ρ) := by ring
    _ = -(ρ / (2 * bh.period)) *
          ∫ z in (-bh.period / 2)..(bh.period / 2),
            (bh.logEtaZ z ρ ^ 2 + bh.normOmegaZ z ρ ^ 2) := by
        rw [hcomb]; field_simp [hL.ne']

private lemma gammaAvg_ge_sub_log_of_one_le :
    ∃ c_low_g : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → c_low_g - log ρ ≤ bh.gammaAvg ρ := by
  have hL : 0 < bh.period := bh.period_pos
  have h_half_lt : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h_half_lt.le)
    (bh.continuousOn_circleMinExpGamma.mono fun u hu ↦
      show 0 < u by linarith [(mem_Icc.mp hu).1])
  set c_half := (1 / 2 : ℝ) * bh.circleMinExpGamma u₀
  have hc_half_pos : 0 < c_half :=
    mul_pos (by norm_num) (bh.circleMinExpGamma_pos (by linarith [(mem_Icc.mp hu₀).1]))
  refine ⟨log (c_half / 4), fun ρ hρ1 ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  have hd_ge : ∀ z : ℝ, c_half ≤ bh.distBdy z ρ := fun z ↦ by
    have hint1 : c_half ≤ ∫ u in (1 / 2 : ℝ)..1, bh.circleMinExpGamma u := by
      have hconst : c_half = ∫ _ in (1 / 2 : ℝ)..1, bh.circleMinExpGamma u₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [c_half]; ring
      rw [hconst]
      exact intervalIntegral.integral_mono_on h_half_lt.le intervalIntegrable_const
        ((bh.continuousOn_circleMinExpGamma.mono fun u hu ↦
          show 0 < u by linarith [(mem_Icc.mp hu).1]).intervalIntegrable_of_Icc h_half_lt.le)
        fun u hu ↦ hmin hu
    have hint2 : (∫ u in (1 / 2 : ℝ)..1, bh.circleMinExpGamma u) ≤
        ∫ u in (1 / 2 : ℝ)..ρ, bh.circleMinExpGamma u := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((bh.continuousOn_circleMinExpGamma.mono fun u hu ↦
          show 0 < u by rw [uIcc_of_le h_half_lt.le] at hu; linarith [hu.1]).intervalIntegrable
            (μ := volume))
        ((bh.continuousOn_circleMinExpGamma.mono fun u hu ↦
          show 0 < u by rw [uIcc_of_le hρ1] at hu; linarith [hu.1]).intervalIntegrable
            (μ := volume))
      have hrem : 0 ≤ ∫ u in (1 : ℝ)..ρ, bh.circleMinExpGamma u :=
        intervalIntegral.integral_nonneg hρ1 fun u hu ↦
          (bh.circleMinExpGamma_pos (by linarith [hu.1])).le
      linarith
    exact (hint1.trans hint2).trans
      ((bh.integral_circleMinExpGamma_le_distToCircle (by norm_num) (by linarith)).trans
        (bh.distToCircle_le_distBdy (by norm_num) (by linarith)))
  have hpt : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      log (c_half / 4) - log ρ ≤ bh.gamma z ρ := fun z _ ↦ by
    have h1 := bh.exp_neg_gamma_div_rho_le (z := z) hρ_pos
    have h2 : exp (-bh.gamma z ρ) / ρ ≤ 4 / c_half :=
      h1.trans (div_le_div_of_nonneg_left (by norm_num) hc_half_pos (hd_ge z))
    have h3 : c_half / (4 * ρ) ≤ exp (bh.gamma z ρ) := by
      have hm := (div_le_div_iff₀ hρ_pos hc_half_pos).mp h2
      rw [div_le_iff₀ (by positivity)]
      calc c_half = exp (bh.gamma z ρ) * (exp (-bh.gamma z ρ) * c_half) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ exp (bh.gamma z ρ) * (4 * ρ) :=
            mul_le_mul_of_nonneg_left hm (exp_pos _).le
    have hlog := Real.log_le_log (by positivity) h3
    rwa [Real.log_exp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hρ_pos.ne',
      show log c_half - (log 4 + log ρ) = log (c_half / 4) - log ρ by
        rw [Real.log_div hc_half_pos.ne' (by norm_num)]; ring] at hlog
  have hab_per : -bh.period / 2 ≤ bh.period / 2 := by linarith
  have hint_mono := intervalIntegral.integral_mono_on hab_per
    (intervalIntegrable_const (μ := volume) (c := log (c_half / 4) - log ρ))
    ((bh.gamma_continuous_z hρ_pos).intervalIntegrable
      (μ := volume) (-bh.period / 2) (bh.period / 2)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show bh.period / 2 - -bh.period / 2 = bh.period by ring] at hint_mono
  have hmul := mul_le_mul_of_nonneg_left hint_mono (by positivity : (0 : ℝ) ≤ 1 / bh.period)
  rwa [← mul_assoc, one_div_mul_cancel hL.ne', one_mul] at hmul

private lemma gammaAvgDeriv_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ bh.gammaAvgDeriv ρ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c_low_g, hc_low_g⟩ := bh.gammaAvg_ge_sub_log_of_one_le
  set s := -bh.gammaAvgDeriv ρ
  have hs_pos : 0 < s := neg_pos.mpr hlt
  set ρ₁ := max ρ 1
  have hρ₁_ge1 : 1 ≤ ρ₁ := le_max_right ρ 1
  have hρ₁_pos : 0 < ρ₁ := by linarith
  set C₀ := max 0 (bh.gammaAvg ρ₁ - c_low_g)
  have hC₀_nn : 0 ≤ C₀ := le_max_left _ _
  set u := ρ₁ + s * ρ₁ + C₀ / s + 4 / s + 2
  have hsρ₁_nn : 0 ≤ s * ρ₁ := mul_nonneg hs_pos.le hρ₁_pos.le
  have h_pos_terms : 0 ≤ s * ρ₁ + C₀ / s + 4 / s := by positivity
  have hu_ge3 : 3 ≤ u := by dsimp only [u]; linarith
  have hu_ge_ρ1 : ρ₁ ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  set R := u ^ 2
  have hR_ge_ρ1 : ρ₁ ≤ R := by dsimp only [R]; nlinarith [hu_ge3, hu_ge_ρ1]
  have hR_ge1 : 1 ≤ R := hρ₁_ge1.trans hR_ge_ρ1
  have hcont_d : ContinuousOn bh.gammaAvgDeriv (Icc ρ₁ R) := by
    intro r hr
    exact (bh.hasDerivAt_gammaAvgDeriv (lt_of_lt_of_le hρ₁_pos hr.1)).continuousAt
      |>.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := bh.gammaAvg) (f' := bh.gammaAvgDeriv) (a := ρ₁) (b := R)
    (fun r hr ↦ by
      rw [uIcc_of_le hR_ge_ρ1] at hr
      exact bh.hasDerivAt_gammaAvg (lt_of_lt_of_le hρ₁_pos hr.1))
    (hcont_d.intervalIntegrable_of_Icc hR_ge_ρ1)
  have hd_le_neg_s : ∀ r ∈ Icc ρ₁ R, bh.gammaAvgDeriv r ≤ -s := fun r hr ↦ by
    have h1 := bh.gammaAvgDeriv_antitone hρ ((le_max_left ρ 1).trans hr.1)
    linarith
  have hint_le : (∫ r in ρ₁..R, bh.gammaAvgDeriv r) ≤ -s * (R - ρ₁) := by
    have hm := intervalIntegral.integral_mono_on hR_ge_ρ1
      (hcont_d.intervalIntegrable_of_Icc (μ := volume) hR_ge_ρ1)
      (intervalIntegrable_const (μ := volume) (c := -s)) hd_le_neg_s
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hupper : bh.gammaAvg R ≤ bh.gammaAvg ρ₁ - s * (R - ρ₁) := by linarith
  have hlower : c_low_g - log R ≤ bh.gammaAvg R := hc_low_g R hR_ge1
  have hlog_R : log R < 2 * u := by
    have h1 : log R = 2 * log u := by dsimp only [R]; rw [Real.log_pow]; norm_num
    have h2 : log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hsu : C₀ + s * ρ₁ + 4 ≤ s * u := by
    have h1 : s * u = s * ρ₁ + s ^ 2 * ρ₁ + C₀ + 4 + 2 * s := by
      dsimp only [u]; field_simp [hs_pos.ne']
    nlinarith
  have hquad : C₀ + 2 ≤ s * (R - ρ₁) - 2 * u := by
    have h1 : C₀ + s * ρ₁ + 2 ≤ (s * u - 2) * 1 := by linarith
    have h2 : (s * u - 2) * 1 ≤ (s * u - 2) * u :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hsu, hC₀_nn, hsρ₁_nn])
    have h3 : (s * u - 2) * u = s * R - 2 * u := by dsimp only [R]; ring
    linarith
  have hC₀_ge : bh.gammaAvg ρ₁ - c_low_g ≤ C₀ := le_max_right _ _
  linarith

private lemma mul_gammaAvgDeriv_and_integral_axialEnergy {R₁ R₂ : ℝ}
    (hR₁ : 1 ≤ R₁) (hle : R₁ ≤ R₂) :
    R₂ * bh.gammaAvgDeriv R₂ ≤ R₁ * bh.gammaAvgDeriv R₁ ∧
      (∫ r in R₁..R₂, r * bh.axialEnergy r) ≤
        2 * bh.period * (R₁ * bh.gammaAvgDeriv R₁) := by
  have hL : 0 < bh.period := bh.period_pos
  let f' : ℝ → ℝ := fun r ↦ -(r / (2 * bh.period)) * bh.axialEnergy r
  have hf'_cont : ContinuousOn f' (Icc R₁ R₂) :=
    ((continuousOn_id.div_const (2 * bh.period)).neg).mul
      (bh.continuousOn_axialEnergy.mono fun r hr ↦
        Set.mem_Ioi.mpr (by linarith [hR₁, hr.1]))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ r * bh.gammaAvgDeriv r) (f' := f') (a := R₁) (b := R₂)
    (fun r hr ↦ by
      rw [uIcc_of_le hle] at hr
      exact bh.hasDerivAt_mul_gammaAvgDeriv (by linarith [hR₁, hr.1]))
    (hf'_cont.intervalIntegrable_of_Icc hle)
  have hint_eq : ∫ r in R₁..R₂, f' r =
      -(1 / (2 * bh.period)) * ∫ r in R₁..R₂, r * bh.axialEnergy r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [f']; ring
  rw [hint_eq] at hftc
  have hint_nn : 0 ≤ ∫ r in R₁..R₂, r * bh.axialEnergy r :=
    intervalIntegral.integral_nonneg hle fun r hr ↦
      mul_nonneg (by linarith [hR₁, hr.1]) (bh.axialEnergy_nonneg r)
  have hR₂_nn : 0 ≤ R₂ * bh.gammaAvgDeriv R₂ :=
    mul_nonneg (by linarith) (bh.gammaAvgDeriv_nonneg (by linarith))
  have hprod_eq : ∫ r in R₁..R₂, r * bh.axialEnergy r =
      2 * bh.period * (R₁ * bh.gammaAvgDeriv R₁ - R₂ * bh.gammaAvgDeriv R₂) := by
    have hm := congrArg (fun x ↦ -2 * bh.period * x) hftc
    field_simp [hL.ne'] at hm
    linarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ 2 * bh.period * (R₁ * bh.gammaAvgDeriv R₁ - R₂ * bh.gammaAvgDeriv R₂) :=
      hprod_eq ▸ hint_nn
    nlinarith
  · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * bh.period) hR₂_nn]

/-- Pointwise circle oscillation bound around the circle average $\bar\gamma(r)$:
$$|\gamma(z, r) - \bar\gamma(r)| \le \frac{1}{2} r \, J_z(r) + L \, \bar\gamma'(r)$$
for all $z \in [-L/2, L/2]$ and $r > 0$. -/
private lemma abs_gamma_sub_gammaAvg_le {z r : ℝ}
    (hz : z ∈ Icc (-bh.period / 2) (bh.period / 2)) (hr : 0 < r) :
    |bh.gamma z r - bh.gammaAvg r| ≤
      (1 / 2) * (r * bh.axialEnergy r) + bh.period * bh.gammaAvgDeriv r := by
  have hL : 0 < bh.period := bh.period_pos
  have hab : -bh.period / 2 ≤ bh.period / 2 := by linarith
  -- Pointwise sum-of-squares bound `|partialZ γ| ≤ (r / 2) * (A^2 + C^2) + partialR γ`
  have hgz_pt : ∀ u, |partialZ bh.gamma u r| ≤
      (r / 2) * (bh.logEtaZ u r ^ 2 + bh.normOmegaZ u r ^ 2) + partialR bh.gamma u r := fun u ↦ by
    rw [bh.partialZ_gamma_eq_norm hr, bh.partialR_gamma_eq_norm hr]
    set A := bh.logEtaZ u r
    set B := bh.logEtaR u r
    set C := bh.normOmegaZ u r
    set D := bh.normOmegaR u r
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hsq : 0 ≤ (r / 4) * ((A + B) ^ 2 + (C + D) ^ 2) := by positivity
      linarith
    · have hsq : 0 ≤ (r / 4) * ((A - B) ^ 2 + (C - D) ^ 2) := by positivity
      linarith
  have hint_gz : IntervalIntegrable (fun u ↦ partialZ bh.gamma u r)
      volume (-bh.period / 2) (bh.period / 2) :=
    (bh.partialZ_gamma_continuous_z r hr).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun u ↦ (r / 2) * (bh.logEtaZ u r ^ 2 + bh.normOmegaZ u r ^ 2) + partialR bh.gamma u r)
      volume (-bh.period / 2) (bh.period / 2) := by
    have hcAC : Continuous (fun u ↦ bh.logEtaZ u r ^ 2 + bh.normOmegaZ u r ^ 2) :=
      (((bh.contDiffOn_logEtaZ.pow 2).add (bh.contDiffOn_normOmegaZ.pow 2)).continuousOn)
        |>.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hr⟩
    exact ((continuous_const.mul hcAC).add
      (bh.partialR_gamma_continuous_z r hr)).intervalIntegrable _ _
  have hint_abs_le : (∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r|) ≤
      (1 / 2) * (r * bh.axialEnergy r) + bh.period * bh.gammaAvgDeriv r := by
    have hm := intervalIntegral.integral_mono_on hab hint_gz.abs hint_rhs fun u _ ↦ hgz_pt u
    have hcAC : IntervalIntegrable (fun u ↦ bh.logEtaZ u r ^ 2 + bh.normOmegaZ u r ^ 2)
        volume (-bh.period / 2) (bh.period / 2) :=
      ((((bh.contDiffOn_logEtaZ.pow 2).add (bh.contDiffOn_normOmegaZ.pow 2)).continuousOn)
        |>.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, hr⟩).intervalIntegrable _ _
    have hpr : IntervalIntegrable (fun u ↦ partialR bh.gamma u r)
        volume (-bh.period / 2) (bh.period / 2) :=
      (bh.partialR_gamma_continuous_z r hr).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hcAC.const_mul (r / 2)) hpr,
      intervalIntegral.integral_const_mul] at hm
    have hrhs_eq : (r / 2) * bh.axialEnergy r +
        (∫ u in (-bh.period / 2)..(bh.period / 2), partialR bh.gamma u r) =
        (1 / 2) * (r * bh.axialEnergy r) + bh.period * bh.gammaAvgDeriv r := by
      dsimp only [gammaAvgDeriv, axialEnergy]
      field_simp [hL.ne']
    exact hm.trans_eq hrhs_eq
  -- Pairwise oscillation `|γ(z, r) - γ(w, r)| ≤ ∫_{-L/2}^{L/2} |partialZ γ|`
  have hosc_pair : ∀ w ∈ Icc (-bh.period / 2) (bh.period / 2),
      |bh.gamma z r - bh.gamma w r| ≤
        ∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r| := fun w hw ↦ by
    have hftc : bh.gamma z r - bh.gamma w r = ∫ u in w..z, partialZ bh.gamma u r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (bh.gamma_diff_z u r hr).hasDerivAt)
        (hint_gz.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab])
          (by rwa [uIcc_of_le hab])))).symm
    rw [hftc]
    rcases le_total w z with hwz | hzw
    · exact (intervalIntegral.abs_integral_le_integral_abs hwz).trans
        (intervalIntegral.integral_mono_interval hw.1 hwz hz.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_gz.abs)
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact (intervalIntegral.abs_integral_le_integral_abs hzw).trans
        (intervalIntegral.integral_mono_interval hz.1 hzw hw.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_gz.abs)
  -- Average over `w ∈ [-L/2, L/2]`
  have havg_diff : bh.gamma z r - bh.gammaAvg r =
      (1 / bh.period) * ∫ w in (-bh.period / 2)..(bh.period / 2),
        (bh.gamma z r - bh.gamma w r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((bh.gamma_continuous_z hr).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      show bh.period / 2 - -bh.period / 2 = bh.period by ring]
    dsimp only [gammaAvg]
    field_simp [hL.ne']
  rw [havg_diff, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
  have hint_sub_le : |∫ w in (-bh.period / 2)..(bh.period / 2), (bh.gamma z r - bh.gamma w r)| ≤
      bh.period * ∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r| := by
    calc |∫ w in (-bh.period / 2)..(bh.period / 2), (bh.gamma z r - bh.gamma w r)|
        ≤ ∫ w in (-bh.period / 2)..(bh.period / 2), |bh.gamma z r - bh.gamma w r| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in (-bh.period / 2)..(bh.period / 2),
            (∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r|) :=
          intervalIntegral.integral_mono_on hab
            ((continuous_const.sub (bh.gamma_continuous_z hr)).abs.intervalIntegrable _ _)
            intervalIntegrable_const hosc_pair
      _ = bh.period * ∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r| := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show bh.period / 2 - -bh.period / 2 = bh.period by ring]
  calc (1 / bh.period) * |∫ w in (-bh.period / 2)..(bh.period / 2), (bh.gamma z r - bh.gamma w r)|
      ≤ (1 / bh.period) *
          (bh.period * ∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r|) :=
        mul_le_mul_of_nonneg_left hint_sub_le (one_div_nonneg.mpr hL.le)
    _ = ∫ u in (-bh.period / 2)..(bh.period / 2), |partialZ bh.gamma u r| := by
        field_simp [hL.ne']
    _ ≤ (1 / 2) * (r * bh.axialEnergy r) + bh.period * bh.gammaAvgDeriv r := hint_abs_le

/-- **Existence of divergent level circles with uniform non-conicality and sub-quadratic length
growth (`\label{EST2}`, `\label{ELLSD}`)**:
there exist a constant $c_{\mathrm{low}} > 0$ and a sequence $\rho_i \to \infty$ ($\rho_i > 0$)
such that along $(0, \rho_i)$:
1. $\mathrm{distBdy}(0, \rho_i) \cdot \frac{e^{-\gamma(0, \rho_i)}}{\rho_i} \ge c_{\mathrm{low}}$,
   and
2. $\frac{\ell(S_{\rho_i})}{\mathrm{distBdy}(0, \rho_i)} \to 0$ as $i \to \infty$. -/
theorem exists_divergent_circle_estimates :
    ∃ (c_low : ℝ) (ρSeq : ℕ → ℝ),
      0 < c_low ∧
      (∀ i, 0 < ρSeq i) ∧
      Tendsto ρSeq atTop atTop ∧
      (∀ i, c_low ≤ bh.distBdy 0 (ρSeq i) * (exp (-bh.gamma 0 (ρSeq i)) / ρSeq i)) ∧
      Tendsto (fun i ↦
        (∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i))) /
          bh.distBdy 0 (ρSeq i)) atTop (𝓝 0) := by
  have hL : 0 < bh.period := bh.period_pos
  set B₀ := 1 * bh.gammaAvgDeriv 1
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]; rw [one_mul]; exact bh.gammaAvgDeriv_nonneg zero_lt_one
  set R₀ := max 2 (8 * bh.period * B₀ + 1)
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left _ _
  have hR₀_b : 8 * bh.period * B₀ + 1 ≤ R₀ := le_max_right _ _
  -- Step 1: Uniform lower bound `d(0, ρ) ≥ c_dist * ρ * exp (gammaAvg ρ)` for all `ρ ≥ R₀`
  set c_dist := (1 / 8 : ℝ) * exp (-(B₀ + bh.period * B₀))
  have hc_dist_pos : 0 < c_dist := by positivity
  have hd_lower : ∀ ρ : ℝ, R₀ ≤ ρ → c_dist * ρ * exp (bh.gammaAvg ρ) ≤ bh.distBdy 0 ρ := by
    intro ρ hρ_R0
    have hρ_ge2 : 2 ≤ ρ := hR₀_ge2.trans hρ_R0
    have hρ_half_ge1 : 1 ≤ ρ / 2 := by linarith
    have h_half_le : ρ / 2 ≤ ρ := by linarith
    -- For every `r ∈ [ρ / 2, ρ]`, `gammaAvg ρ - gammaAvg r ≤ B₀`
    have hgavg_sub : ∀ r ∈ Icc (ρ / 2) ρ, bh.gammaAvg ρ - bh.gammaAvg r ≤ B₀ := fun r hr ↦ by
      have hr_ge1 : 1 ≤ r := hρ_half_ge1.trans hr.1
      have hcont_d : ContinuousOn bh.gammaAvgDeriv (Icc r ρ) := fun τ hτ ↦
        (bh.hasDerivAt_gammaAvgDeriv (by linarith [hr_ge1, hτ.1])).continuousAt.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := bh.gammaAvg) (f' := bh.gammaAvgDeriv) (a := r) (b := ρ)
        (fun τ hτ ↦ by
          rw [uIcc_of_le hr.2] at hτ
          exact bh.hasDerivAt_gammaAvg (by linarith [hr_ge1, hτ.1]))
        (hcont_d.intervalIntegrable_of_Icc hr.2)
      have hd_ub : ∀ τ ∈ Icc r ρ, bh.gammaAvgDeriv τ ≤ 2 * B₀ / ρ := fun τ hτ ↦ by
        have hτ_ge1 : 1 ≤ τ := hr_ge1.trans hτ.1
        have hm := (bh.mul_gammaAvgDeriv_and_integral_axialEnergy le_rfl hτ_ge1).1
        have hτ_pos : 0 < τ := by linarith
        have h1 : bh.gammaAvgDeriv τ ≤ B₀ / τ := (le_div_iff₀' hτ_pos).mpr hm
        exact h1.trans (by
          rw [div_le_div_iff₀ hτ_pos (by linarith)]
          nlinarith [hr.1, hτ.1, hB₀_nn])
      have hint_ub := intervalIntegral.integral_mono_on hr.2
        (hcont_d.intervalIntegrable_of_Icc (μ := volume) hr.2)
        (intervalIntegrable_const (μ := volume)) hd_ub
      rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hint_ub
      have hcalc : (ρ - r) * (2 * B₀ / ρ) ≤ B₀ := by
        have h1 : ρ - r ≤ ρ / 2 := by linarith [hr.1]
        calc (ρ - r) * (2 * B₀ / ρ)
            ≤ (ρ / 2) * (2 * B₀ / ρ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = B₀ := by field_simp [(by linarith : ρ ≠ 0)]
      linarith
    -- Pointwise lower bound on `circleMinExpGamma r` for `r ∈ [ρ / 2, ρ]`
    have hm_pt : ∀ r ∈ Icc (ρ / 2) ρ,
        exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀)) *
          ((1 / 2 : ℝ) - (1 / 2) * (r * bh.axialEnergy r)) ≤
          bh.circleMinExpGamma r := fun r hr ↦ by
      have hr_ge1 : 1 ≤ r := hρ_half_ge1.trans hr.1
      have hr_pos : 0 < r := by linarith
      have hex_m : ∃ z_m ∈ Icc (-bh.period / 2) (bh.period / 2),
          bh.circleMinExpGamma r = exp (bh.gamma z_m r) := by
        have hne_I : (Icc (-bh.period / 2) (bh.period / 2)).Nonempty :=
          nonempty_Icc.mpr (by linarith [bh.period_pos])
        obtain ⟨z_m, hz_m, hmin_m⟩ := isCompact_Icc.exists_isMinOn hne_I
          (Real.continuous_exp.comp (bh.gamma_continuous_z hr_pos)).continuousOn
        refine ⟨z_m, hz_m, le_antisymm ?_ ?_⟩
        · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact (exp_pos _).le⟩ ⟨z_m, hz_m, rfl⟩
        · refine le_csInf (hne_I.image _) ?_
          rintro _ ⟨z, hz, rfl⟩
          exact hmin_m hz
      obtain ⟨z_m, hz_m, heq_m⟩ := hex_m
      rw [heq_m]
      have hosc := bh.abs_gamma_sub_gammaAvg_le hz_m hr_pos
      have hd_r_le : bh.period * bh.gammaAvgDeriv r ≤ bh.period * B₀ := by
        have hm := (bh.mul_gammaAvgDeriv_and_integral_axialEnergy le_rfl hr_ge1).1
        have h1 : bh.gammaAvgDeriv r ≤ B₀ := by
          nlinarith [bh.gammaAvgDeriv_nonneg hr_pos, hr_ge1]
        exact mul_le_mul_of_nonneg_left h1 hL.le
      have hg_ge : bh.gammaAvg ρ - (B₀ + bh.period * B₀) -
          (1 / 2) * (r * bh.axialEnergy r) ≤ bh.gamma z_m r := by
        have h1 := (abs_le.mp hosc).1
        have h2 := hgavg_sub r hr
        linarith
      set x_val := (1 / 2 : ℝ) * (r * bh.axialEnergy r)
      have hx_nn : 0 ≤ x_val := mul_nonneg (by norm_num)
        (mul_nonneg hr_pos.le (bh.axialEnergy_nonneg r))
      have hexp_half : (1 / 2 : ℝ) - x_val ≤ exp (-x_val) := by
        by_cases hx_le : x_val ≤ 1 / 2
        · have h1 := Real.add_one_le_exp (-x_val)
          linarith
        · linarith [exp_pos (-x_val)]
      calc exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀)) * ((1 / 2 : ℝ) - x_val)
          ≤ exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀)) * exp (-x_val) :=
            mul_le_mul_of_nonneg_left hexp_half (exp_pos _).le
        _ = exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀) - x_val) := by
            rw [← Real.exp_add, ← sub_eq_add_neg]
        _ ≤ exp (bh.gamma z_m r) := Real.exp_le_exp.mpr hg_ge
    -- Integrate `hm_pt` over `[ρ / 2, ρ]`
    have hint_rJ : IntervalIntegrable (fun r ↦ r * bh.axialEnergy r) volume (ρ / 2) ρ :=
      ((continuousOn_id.mul (bh.continuousOn_axialEnergy.mono fun r hr ↦
        Set.mem_Ioi.mpr (by linarith [hρ_half_ge1, hr.1]))).intervalIntegrable_of_Icc h_half_le)
    have hint_lhs : IntervalIntegrable
        (fun r ↦ exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀)) *
          ((1 / 2 : ℝ) - (1 / 2) * (r * bh.axialEnergy r))) volume (ρ / 2) ρ :=
      (intervalIntegrable_const.sub (hint_rJ.const_mul (1 / 2))).const_mul _
    have hint_rhs : IntervalIntegrable bh.circleMinExpGamma volume (ρ / 2) ρ :=
      (bh.continuousOn_circleMinExpGamma.mono fun r hr ↦
        show 0 < r by linarith [hρ_half_ge1, hr.1]).intervalIntegrable_of_Icc h_half_le
    have hint_mono := intervalIntegral.integral_mono_on h_half_le hint_lhs hint_rhs hm_pt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (hint_rJ.const_mul (1 / 2)),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      at hint_mono
    have hrJ_ub : (∫ r in (ρ / 2)..ρ, r * bh.axialEnergy r) ≤ 2 * bh.period * B₀ :=
      ((bh.mul_gammaAvgDeriv_and_integral_axialEnergy hρ_half_ge1 h_half_le).2).trans
        (mul_le_mul_of_nonneg_left
          ((bh.mul_gammaAvgDeriv_and_integral_axialEnergy le_rfl hρ_half_ge1).1)
          (by positivity))
    have hfactor : ρ / 8 ≤
        (ρ - ρ / 2) * (1 / 2 : ℝ) - (1 / 2) * ∫ r in (ρ / 2)..ρ, r * bh.axialEnergy r := by
      linarith [hR₀_b, hρ_R0, hrJ_ub]
    have h1 : c_dist * ρ * exp (bh.gammaAvg ρ) ≤
        exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀)) *
          ((ρ - ρ / 2) * (1 / 2 : ℝ) - (1 / 2) * ∫ r in (ρ / 2)..ρ, r * bh.axialEnergy r) := by
      have hid : c_dist * ρ * exp (bh.gammaAvg ρ) =
          exp (bh.gammaAvg ρ - (B₀ + bh.period * B₀)) * (ρ / 8) := by
        dsimp only [c_dist]
        rw [sub_eq_add_neg, Real.exp_add]; ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hfactor (exp_pos _).le
    exact (h1.trans hint_mono).trans
      ((bh.integral_circleMinExpGamma_le_distToCircle (by linarith) h_half_le).trans
        (bh.distToCircle_le_distBdy (by linarith) (by linarith)))
  -- Step 2: Select `ρSeq i ∈ [R₀ + i, 2 * (R₀ + i)]` minimizing `r * axialEnergy r`
  have hex_seq : ∀ i : ℕ, ∃ ρ_i ∈ Icc (R₀ + (i : ℝ)) (2 * (R₀ + (i : ℝ))),
      ρ_i * bh.axialEnergy ρ_i ≤ 2 * bh.period * B₀ := fun i ↦ by
    set a_i := R₀ + (i : ℝ)
    have ha_ge2 : 2 ≤ a_i := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hai_le : a_i ≤ 2 * a_i := by linarith
    have hcont_f : ContinuousOn (fun r ↦ r * bh.axialEnergy r) (Icc a_i (2 * a_i)) :=
      continuousOn_id.mul (bh.continuousOn_axialEnergy.mono fun r hr ↦
        Set.mem_Ioi.mpr (by linarith [ha_ge2, hr.1]))
    obtain ⟨ρ_i, hρ_mem, hρ_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hai_le) hcont_f
    have hint_ge : a_i * (ρ_i * bh.axialEnergy ρ_i) ≤
        ∫ r in a_i..(2 * a_i), r * bh.axialEnergy r := by
      have hc : a_i * (ρ_i * bh.axialEnergy ρ_i) =
          ∫ _ in a_i..(2 * a_i), (ρ_i * bh.axialEnergy ρ_i) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      exact intervalIntegral.integral_mono_on hai_le intervalIntegrable_const
        (hcont_f.intervalIntegrable_of_Icc hai_le) fun r hr ↦ hρ_min hr
    have hint_le : (∫ r in a_i..(2 * a_i), r * bh.axialEnergy r) ≤ 2 * bh.period * B₀ :=
      ((bh.mul_gammaAvgDeriv_and_integral_axialEnergy (by linarith) hai_le).2).trans
        (mul_le_mul_of_nonneg_left
          ((bh.mul_gammaAvgDeriv_and_integral_axialEnergy le_rfl (by linarith)).1)
          (by positivity))
    refine ⟨ρ_i, hρ_mem, ?_⟩
    have hprod_le : a_i * (ρ_i * bh.axialEnergy ρ_i) ≤ 2 * bh.period * B₀ :=
      hint_ge.trans hint_le
    have hρi_nn : 0 ≤ ρ_i * bh.axialEnergy ρ_i :=
      mul_nonneg (by linarith [ha_ge2, hρ_mem.1]) (bh.axialEnergy_nonneg ρ_i)
    calc ρ_i * bh.axialEnergy ρ_i
        ≤ a_i * (ρ_i * bh.axialEnergy ρ_i) :=
          le_mul_of_one_le_left hρi_nn (by linarith [ha_ge2])
      _ ≤ 2 * bh.period * B₀ := hprod_le
  choose ρSeq hρ_mem hρ_energy using hex_seq
  set M₀ := 2 * bh.period * B₀
  have hM₀_nn : 0 ≤ M₀ := by positivity
  set c_low := c_dist * exp (-M₀)
  have hc_low_pos : 0 < c_low := by positivity
  have hρ_ge_R0 : ∀ i : ℕ, R₀ + (i : ℝ) ≤ ρSeq i := fun i ↦ (hρ_mem i).1
  have hρ_pos : ∀ i : ℕ, 0 < ρSeq i := fun i ↦ by
    linarith [hR₀_ge2, hρ_ge_R0 i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hγ_osc_seq : ∀ i : ℕ, ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      |bh.gamma z (ρSeq i) - bh.gammaAvg (ρSeq i)| ≤ M₀ := fun i z hz ↦ by
    have hρ_ge1 : 1 ≤ ρSeq i := by
      linarith [hR₀_ge2, hρ_ge_R0 i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h1 := bh.abs_gamma_sub_gammaAvg_le hz (hρ_pos i)
    have hm := (bh.mul_gammaAvgDeriv_and_integral_axialEnergy le_rfl hρ_ge1).1
    have hd_le : bh.gammaAvgDeriv (ρSeq i) ≤ B₀ := by
      nlinarith [bh.gammaAvgDeriv_nonneg (hρ_pos i), hρ_ge1]
    have h2 : bh.period * bh.gammaAvgDeriv (ρSeq i) ≤ bh.period * B₀ :=
      mul_le_mul_of_nonneg_left hd_le hL.le
    have h3 := hρ_energy i
    dsimp only [M₀]
    linarith
  refine ⟨c_low, ρSeq, hc_low_pos, hρ_pos, ?_, fun i ↦ ?_, ?_⟩
  · exact tendsto_atTop_mono hρ_ge_R0
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  · -- `\label{EST2}`: `c_low ≤ distBdy 0 (ρSeq i) * (exp (-gamma 0 (ρSeq i)) / ρSeq i)`
    have h0_mem : (0 : ℝ) ∈ Icc (-bh.period / 2) (bh.period / 2) := ⟨by linarith, by linarith⟩
    have hg0_le : bh.gamma 0 (ρSeq i) ≤ bh.gammaAvg (ρSeq i) + M₀ := by
      linarith [(abs_le.mp (hγ_osc_seq i 0 h0_mem)).2]
    have hexp_ge : exp (-bh.gammaAvg (ρSeq i) - M₀) ≤ exp (-bh.gamma 0 (ρSeq i)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hd_ge := hd_lower (ρSeq i)
      (by linarith [hρ_ge_R0 i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hρi_pos := hρ_pos i
    calc c_low
        = (c_dist * ρSeq i * exp (bh.gammaAvg (ρSeq i))) *
            (exp (-bh.gammaAvg (ρSeq i) - M₀) / ρSeq i) := by
          dsimp only [c_low]
          have hid : exp (bh.gammaAvg (ρSeq i)) * exp (-bh.gammaAvg (ρSeq i)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [sub_eq_add_neg, Real.exp_add]
          calc c_dist * exp (-M₀)
              = c_dist * exp (-M₀) *
                  (exp (bh.gammaAvg (ρSeq i)) * exp (-bh.gammaAvg (ρSeq i))) *
                  (ρSeq i / ρSeq i) := by
                rw [hid, div_self hρi_pos.ne']; ring
            _ = (c_dist * ρSeq i * exp (bh.gammaAvg (ρSeq i))) *
                  (exp (-bh.gammaAvg (ρSeq i)) * exp (-M₀) / ρSeq i) := by ring
      _ ≤ bh.distBdy 0 (ρSeq i) * (exp (-bh.gamma 0 (ρSeq i)) / ρSeq i) :=
          mul_le_mul hd_ge (div_le_div_of_nonneg_right hexp_ge hρi_pos.le)
            (by positivity) (bh.distBdy_pos hρi_pos).le
  · -- `\label{ELLSD}`: `circleLength (ρSeq i) / distBdy 0 (ρSeq i) → 0`
    have hbound : ∀ i : ℕ,
        0 ≤ (∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i))) /
            bh.distBdy 0 (ρSeq i) ∧
          (∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i))) /
            bh.distBdy 0 (ρSeq i) ≤
            (bh.period * exp M₀ / c_dist) / (R₀ + (i : ℝ)) := by
      intro i
      have hρi_pos := hρ_pos i
      have hd_pos := bh.distBdy_pos (z := 0) hρi_pos
      have hlen_nn : 0 ≤ ∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i)) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (exp_pos _).le
      refine ⟨div_nonneg hlen_nn hd_pos.le, ?_⟩
      have hlen_ub : (∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i))) ≤
          bh.period * exp (bh.gammaAvg (ρSeq i) + M₀) := by
        have hab_per : -bh.period / 2 ≤ bh.period / 2 := by linarith
        have hm := intervalIntegral.integral_mono_on hab_per
          ((Real.continuous_exp.comp (bh.gamma_continuous_z hρi_pos)).intervalIntegrable
            (μ := volume) (-bh.period / 2) (bh.period / 2))
          (intervalIntegrable_const (μ := volume) (c := exp (bh.gammaAvg (ρSeq i) + M₀)))
          (fun z hz ↦ Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hγ_osc_seq i z hz)).2]))
        rwa [intervalIntegral.integral_const, smul_eq_mul,
          show bh.period / 2 - -bh.period / 2 = bh.period by ring] at hm
      have hd_ge := hd_lower (ρSeq i)
        (by linarith [hρ_ge_R0 i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      calc (∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i))) /
            bh.distBdy 0 (ρSeq i)
          ≤ (bh.period * exp (bh.gammaAvg (ρSeq i) + M₀)) /
              (c_dist * ρSeq i * exp (bh.gammaAvg (ρSeq i))) :=
            div_le_div₀ (by positivity) hlen_ub (by positivity) hd_ge
        _ = (bh.period * exp M₀ / c_dist) / ρSeq i := by
            rw [Real.exp_add]
            field_simp [hc_dist_pos.ne', hρi_pos.ne', (exp_pos (bh.gammaAvg (ρSeq i))).ne']
        _ ≤ (bh.period * exp M₀ / c_dist) / (R₀ + (i : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity)
              (by linarith [hR₀_ge2, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (hρ_ge_R0 i)
    have htend_ub : Tendsto (fun i : ℕ ↦ (bh.period * exp M₀ / c_dist) / (R₀ + (i : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_ub
      (fun i ↦ (hbound i).1) (fun i ↦ (hbound i).2)

/-! ### 3. Harnack oscillation, length-distance bound, and static rigidity
(`\label{MEME}`, `\label{DB}`, `\label{MAIN1}`) -/

/-- **Harnack oscillation bound along $\mathcal{C}_i$ (`\label{MEME}`, eq. (22))**:
when $\ell_i \le d_i / 2$, $\eta(z_2, \rho_i) \le e^{2 C_{\mathrm{grad}}} \eta(z_1, \rho_i)$
for all $z_1, z_2 \in [-L/2, L/2]$. -/
theorem eta_circle_ratio_bdd_of_osc_le
    {distBdy : ℝ → ℝ → ℝ} {C_grad ρ z_ref z₁ z₂ : ℝ}
    (hC : 0 < C_grad) (hρ : 0 < ρ)
    (hz₁ : z₁ ∈ Icc (-bh.period / 2) (bh.period / 2))
    (hz₂ : z₂ ∈ Icc (-bh.period / 2) (bh.period / 2))
    (hd_pos : ∀ z, 0 < distBdy z ρ)
    (hd_osc : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      |distBdy z ρ - distBdy z_ref ρ| ≤
        ∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ))
    (hgrad_eta : ∀ z, |partialZ bh.eta z ρ| ≤
      C_grad * exp (bh.gamma z ρ) * bh.eta z ρ / distBdy z ρ)
    (hlen_half : (∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ)) ≤
      distBdy z_ref ρ / 2) :
    bh.eta z₂ ρ ≤ exp (2 * C_grad) * bh.eta z₁ ρ := by
  have hL : 0 < bh.period := bh.period_pos
  have hd_ref : 0 < distBdy z_ref ρ := hd_pos z_ref
  let ℓ : ℝ := ∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ)
  have hlog_deriv : ∀ z, HasDerivAt (fun t ↦ log (bh.eta t ρ))
      (partialZ bh.eta z ρ / bh.eta z ρ) z :=
    fun z ↦ (bh.eta_diff_z z ρ hρ).hasDerivAt.log (bh.eta_pos z ρ hρ).ne'
  have hint_log : IntervalIntegrable (fun z ↦ partialZ bh.eta z ρ / bh.eta z ρ)
      volume (-bh.period / 2) (bh.period / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (bh.partialZ_eta_continuous_z ρ hρ).div
      (bh.eta_continuous_z hρ) (fun z ↦ (bh.eta_pos z ρ hρ).ne')
  have hftc : log (bh.eta z₂ ρ) - log (bh.eta z₁ ρ) =
      ∫ z in z₁..z₂, partialZ bh.eta z ρ / bh.eta z ρ := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hlog_deriv z)
      (hint_log.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le (by linarith)])
        (by rwa [uIcc_of_le (by linarith)])))
  have habs_int : |∫ z in z₁..z₂, partialZ bh.eta z ρ / bh.eta z ρ| ≤
      ∫ z in (-bh.period / 2)..(bh.period / 2),
        (2 * C_grad / distBdy z_ref ρ) * exp (bh.gamma z ρ) := by
    have hpt : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
        |partialZ bh.eta z ρ / bh.eta z ρ| ≤
          (2 * C_grad / distBdy z_ref ρ) * exp (bh.gamma z ρ) := by
      intro z hz
      have heta_pos : 0 < bh.eta z ρ := bh.eta_pos z ρ hρ
      have hd_ge : distBdy z_ref ρ / 2 ≤ distBdy z ρ := by
        have hosc := hd_osc z hz
        rw [abs_le] at hosc
        linarith
      rw [abs_div, abs_of_pos heta_pos, div_le_iff₀ heta_pos]
      calc |partialZ bh.eta z ρ|
          ≤ C_grad * exp (bh.gamma z ρ) * bh.eta z ρ / distBdy z ρ := hgrad_eta z
        _ ≤ C_grad * exp (bh.gamma z ρ) * bh.eta z ρ / (distBdy z_ref ρ / 2) :=
            div_le_div_of_nonneg_left (by positivity) (half_pos hd_ref) hd_ge
        _ = (2 * C_grad / distBdy z_ref ρ) * exp (bh.gamma z ρ) * bh.eta z ρ := by
            field_simp [hd_ref.ne']
    have hint_g : IntervalIntegrable
        (fun z ↦ (2 * C_grad / distBdy z_ref ρ) * exp (bh.gamma z ρ))
        volume (-bh.period / 2) (bh.period / 2) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (bh.gamma_continuous_z hρ))).intervalIntegrable _ _
    have habs_sub : |∫ z in z₁..z₂, partialZ bh.eta z ρ / bh.eta z ρ| ≤
        ∫ z in (-bh.period / 2)..(bh.period / 2), |partialZ bh.eta z ρ / bh.eta z ρ| := by
      rcases le_total z₁ z₂ with h12 | h21
      · calc |∫ z in z₁..z₂, partialZ bh.eta z ρ / bh.eta z ρ|
            ≤ ∫ z in z₁..z₂, |partialZ bh.eta z ρ / bh.eta z ρ| :=
              intervalIntegral.abs_integral_le_integral_abs h12
          _ ≤ ∫ z in (-bh.period / 2)..(bh.period / 2), |partialZ bh.eta z ρ / bh.eta z ρ| :=
              intervalIntegral.integral_mono_interval hz₁.1 h12 hz₂.2
                (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_log.abs
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ z in z₂..z₁, partialZ bh.eta z ρ / bh.eta z ρ|
            ≤ ∫ z in z₂..z₁, |partialZ bh.eta z ρ / bh.eta z ρ| :=
              intervalIntegral.abs_integral_le_integral_abs h21
          _ ≤ ∫ z in (-bh.period / 2)..(bh.period / 2), |partialZ bh.eta z ρ / bh.eta z ρ| :=
              intervalIntegral.integral_mono_interval hz₂.1 h21 hz₁.2
                (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_log.abs
    exact le_trans habs_sub (intervalIntegral.integral_mono_on (by linarith)
      hint_log.abs hint_g hpt)
  rw [intervalIntegral.integral_const_mul] at habs_int
  have hlog_le : log (bh.eta z₂ ρ) - log (bh.eta z₁ ρ) ≤ 2 * C_grad := by
    have h1 := le_trans (le_abs_self _) (hftc ▸ habs_int)
    have h2 : (2 * C_grad / distBdy z_ref ρ) * ℓ ≤ 2 * C_grad := by
      calc (2 * C_grad / distBdy z_ref ρ) * ℓ
          ≤ (2 * C_grad / distBdy z_ref ρ) * (distBdy z_ref ρ / 2) :=
            mul_le_mul_of_nonneg_left hlen_half (by positivity)
        _ = C_grad := by field_simp [hd_ref.ne']
        _ ≤ 2 * C_grad := by linarith
    exact le_trans h1 h2
  have heta1 := bh.eta_pos z₁ ρ hρ
  have heta2 := bh.eta_pos z₂ ρ hρ
  calc bh.eta z₂ ρ = exp (log (bh.eta z₂ ρ)) := (exp_log heta2).symm
    _ ≤ exp (2 * C_grad + log (bh.eta z₁ ρ)) := exp_le_exp.mpr (by linarith)
    _ = exp (2 * C_grad) * bh.eta z₁ ρ := by rw [exp_add, exp_log heta1]

/-- **Length-distance product bound along $\mathcal{C}_i$ (`\label{DB}`, eq. (23))**:
when $\ell_i \le d_i / 2$ and
$8 C_{\mathrm{hess}} (\ell_i / d_i) \le \frac{3}{4} c_{\mathrm{low}}^2$,
we have $\ell_i \rho_i / d_i \le 2 L / c_{\mathrm{low}}$. -/
theorem length_mul_rho_div_dist_le_of_osc_le
    {distBdy : ℝ → ℝ → ℝ} {C_hess c_low ρ z_ref : ℝ}
    (hC_hess : 0 ≤ C_hess) (hc_low : 0 < c_low) (hρ : 0 < ρ)
    (hz_ref : z_ref ∈ Icc (-bh.period / 2) (bh.period / 2))
    (hd_pos : ∀ z, 0 < distBdy z ρ)
    (hd_osc : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      |distBdy z ρ - distBdy z_ref ρ| ≤
        ∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ))
    (hhess : ∀ z, |partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ| ≤
      C_hess * exp (bh.gamma z ρ) / distBdy z ρ ^ 3)
    (hdiff_f : ∀ z, DifferentiableAt ℝ (fun t ↦ exp (-2 * bh.gamma t ρ) / ρ ^ 2) z)
    (hcont_df : Continuous (fun z ↦ partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ))
    (hgrad_low : c_low ≤ distBdy z_ref ρ * (exp (-bh.gamma z_ref ρ) / ρ))
    (_hlen_half : (∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ)) ≤
      distBdy z_ref ρ / 2)
    (hosc_small : 8 * C_hess *
      ((∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ)) / distBdy z_ref ρ) ≤
      (3 / 4 : ℝ) * c_low ^ 2) :
    (∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ)) * ρ / distBdy z_ref ρ ≤
      2 * bh.period / c_low := by
  have hL : 0 < bh.period := bh.period_pos
  have hd_ref : 0 < distBdy z_ref ρ := hd_pos z_ref
  let ℓ : ℝ := ∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ)
  let f : ℝ → ℝ := fun z ↦ exp (-2 * bh.gamma z ρ) / ρ ^ 2
  have hint_df : IntervalIntegrable
      (fun z ↦ partialZ (fun t r ↦ exp (-2 * bh.gamma t r) / r ^ 2) z ρ)
      volume (-bh.period / 2) (bh.period / 2) :=
    hcont_df.intervalIntegrable _ _
  have hpt_low : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      c_low / 2 ≤ distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ) := by
    intro z hz
    have hftc : f z_ref - f z =
        ∫ t in z..z_ref, partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hdiff_f t).hasDerivAt)
        (hint_df.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le (by linarith)])
          (by rwa [uIcc_of_le (by linarith)])))
    have hpt_b : ∀ t ∈ Icc (-bh.period / 2) (bh.period / 2),
        |partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ| ≤
          (8 * C_hess / distBdy z_ref ρ ^ 3) * exp (bh.gamma t ρ) := by
      intro t ht
      have hd_ge : distBdy z_ref ρ / 2 ≤ distBdy t ρ := by
        have hosc := hd_osc t ht
        rw [abs_le] at hosc
        linarith
      calc |partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ|
          ≤ C_hess * exp (bh.gamma t ρ) / distBdy t ρ ^ 3 := hhess t
        _ ≤ C_hess * exp (bh.gamma t ρ) / (distBdy z_ref ρ / 2) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (half_pos hd_ref).le hd_ge 3)
        _ = (8 * C_hess / distBdy z_ref ρ ^ 3) * exp (bh.gamma t ρ) := by
            field_simp [hd_ref.ne']
            ring
    have hint_g : IntervalIntegrable
        (fun t ↦ (8 * C_hess / distBdy z_ref ρ ^ 3) * exp (bh.gamma t ρ))
        volume (-bh.period / 2) (bh.period / 2) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (bh.gamma_continuous_z hρ))).intervalIntegrable _ _
    have habs_int : |∫ t in z..z_ref,
        partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ| ≤
        (8 * C_hess / distBdy z_ref ρ ^ 3) * ℓ := by
      rw [← intervalIntegral.integral_const_mul]
      have habs_sub : |∫ t in z..z_ref,
          partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ| ≤
          ∫ t in (-bh.period / 2)..(bh.period / 2),
            |partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ| := by
        rcases le_total z z_ref with h12 | h21
        · calc _ ≤ ∫ t in z..z_ref,
                  |partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ| :=
                intervalIntegral.abs_integral_le_integral_abs h12
            _ ≤ _ := intervalIntegral.integral_mono_interval
                hz.1 h12 hz_ref.2
                (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_df.abs
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc _ ≤ ∫ t in z_ref..z,
                  |partialZ (fun s r ↦ exp (-2 * bh.gamma s r) / r ^ 2) t ρ| :=
                intervalIntegral.abs_integral_le_integral_abs h21
            _ ≤ _ := intervalIntegral.integral_mono_interval
                hz_ref.1 h21 hz.2
                (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_df.abs
      exact le_trans habs_sub (intervalIntegral.integral_mono_on (by linarith)
        hint_df.abs hint_g hpt_b)
    have hf_diff : f z_ref - f z ≤ (8 * C_hess / distBdy z_ref ρ ^ 3) * ℓ :=
      le_trans (le_abs_self _) (hftc ▸ habs_int)
    have hsq_diff : (distBdy z_ref ρ * (exp (-bh.gamma z_ref ρ) / ρ)) ^ 2 -
        (distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ)) ^ 2 ≤
        8 * C_hess * (ℓ / distBdy z_ref ρ) := by
      have hid1 : (distBdy z_ref ρ * (exp (-bh.gamma z_ref ρ) / ρ)) ^ 2 =
          distBdy z_ref ρ ^ 2 * f z_ref := by
        dsimp only [f]
        have : (exp (-bh.gamma z_ref ρ)) ^ 2 = exp (-2 * bh.gamma z_ref ρ) := by
          rw [← exp_nsmul]; congr 1; ring
        rw [mul_pow, div_pow, this]
      have hid2 : (distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ)) ^ 2 =
          distBdy z_ref ρ ^ 2 * f z := by
        dsimp only [f]
        have : (exp (-bh.gamma z ρ)) ^ 2 = exp (-2 * bh.gamma z ρ) := by
          rw [← exp_nsmul]; congr 1; ring
        rw [mul_pow, div_pow, this]
      rw [hid1, hid2, ← mul_sub]
      calc distBdy z_ref ρ ^ 2 * (f z_ref - f z)
          ≤ distBdy z_ref ρ ^ 2 * ((8 * C_hess / distBdy z_ref ρ ^ 3) * ℓ) :=
            mul_le_mul_of_nonneg_left hf_diff (sq_nonneg _)
        _ = 8 * C_hess * (ℓ / distBdy z_ref ρ) := by
            field_simp [hd_ref.ne']
    have hsq_ref : c_low ^ 2 ≤ (distBdy z_ref ρ * (exp (-bh.gamma z_ref ρ) / ρ)) ^ 2 :=
      pow_le_pow_left₀ hc_low.le hgrad_low 2
    have hsq_z : (c_low / 2) ^ 2 ≤ (distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ)) ^ 2 := by
      linarith
    have hpos_z : 0 ≤ distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ) := by positivity
    nlinarith
  have hint_exp : IntervalIntegrable (fun t ↦ exp (bh.gamma t ρ))
      volume (-bh.period / 2) (bh.period / 2) :=
    (Real.continuous_exp.comp (bh.gamma_continuous_z hρ)).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_on (by linarith)
    (hint_exp.const_mul (c_low * ρ / (2 * distBdy z_ref ρ))) intervalIntegrable_const
    (fun z hz ↦ by
      have h1 := hpt_low z hz
      have hexp_id : exp (-bh.gamma z ρ) * exp (bh.gamma z ρ) = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      calc (c_low * ρ / (2 * distBdy z_ref ρ)) * exp (bh.gamma z ρ)
          = (c_low / 2) * ((ρ / distBdy z_ref ρ) * exp (bh.gamma z ρ)) := by ring
        _ ≤ (distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ)) *
              ((ρ / distBdy z_ref ρ) * exp (bh.gamma z ρ)) :=
            mul_le_mul_of_nonneg_right h1
              (mul_nonneg (div_nonneg hρ.le hd_ref.le) (exp_pos _).le)
        _ = 1 := by
            have h1' : distBdy z_ref ρ * (exp (-bh.gamma z ρ) / ρ) *
                ((ρ / distBdy z_ref ρ) * exp (bh.gamma z ρ)) =
                (distBdy z_ref ρ / distBdy z_ref ρ) * (ρ / ρ) *
                  (exp (-bh.gamma z ρ) * exp (bh.gamma z ρ)) := by ring
            rw [h1', div_self hd_ref.ne', div_self hρ.ne', hexp_id]
            ring)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at hint_mono
  have hlen_per : bh.period / 2 - -bh.period / 2 = bh.period := by ring
  rw [hlen_per] at hint_mono
  rw [div_le_div_iff₀ hd_ref hc_low]
  have hmul_c := mul_le_mul_of_nonneg_right hint_mono (mul_nonneg zero_le_two hd_ref.le)
  have hrew : (c_low * ρ / (2 * distBdy z_ref ρ)) * ℓ * (2 * distBdy z_ref ρ) =
      ℓ * ρ * c_low := by
    field_simp [hd_ref.ne']
  linarith

/-- **Theorem 1 (`\label{MAIN1}`)**: Every periodic stationary and axisymmetric vacuum $3+1$
black hole with period $L$, horizon half-length $m$, non-zero Komar angular momentum $J \ne 0$,
and 2-metric $q = e^{2\gamma}(dz^2 + d\rho^2)$ metrically complete at infinity satisfies
$$\frac{L}{m} \ge 4.$$ -/
theorem four_le_periodMassRatio : 4 ≤ bh.periodMassRatio := by
  by_contra hlt4
  push Not at hlt4
  have hL : 0 < bh.period := bh.period_pos
  have hx_tend : Tendsto bh.xCircleInf atTop atBot :=
    bh.tendsto_xCircleInf_atBot_of_periodMassRatio_lt_four hlt4
  obtain ⟨c_low, ρSeq, hc_low, hρ_pos, hρ_tend, hgrad_low, hlen_tend⟩ :=
    bh.exists_divergent_circle_estimates
  let C_grad : ℝ := 6
  let C_hess : ℝ := 64
  have hC_grad : 0 < C_grad := by norm_num
  have hC_hess : 0 ≤ C_hess := by norm_num
  have hz0_mem : (0 : ℝ) ∈ Icc (-bh.period / 2) (bh.period / 2) := ⟨by linarith, by linarith⟩
  let ℓSeq : ℕ → ℝ := fun i ↦ ∫ z in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma z (ρSeq i))
  have hev_half : ∀ᶠ i in atTop, ℓSeq i ≤ bh.distBdy 0 (ρSeq i) / 2 := by
    have hlt := (tendsto_order.1 hlen_tend).2 (1 / 2) (by norm_num)
    filter_upwards [hlt] with i hi
    have hd := bh.distBdy_pos (z := 0) (hρ_pos i)
    have h1 := (div_lt_iff₀ hd).mp hi
    linarith
  have hev_osc : ∀ᶠ i in atTop,
      8 * C_hess * (ℓSeq i / bh.distBdy 0 (ρSeq i)) ≤ (3 / 4 : ℝ) * c_low ^ 2 := by
    have hC_pos : 0 < C_hess := by norm_num
    have htarget : 0 < (3 / 4 : ℝ) * c_low ^ 2 / (8 * C_hess) := by positivity
    have hlt := (tendsto_order.1 hlen_tend).2 _ htarget
    filter_upwards [hlt] with i hi
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_hess)).mp hi
    linarith
  let M_const : ℝ := 2 * C_grad * exp (2 * C_grad) * (2 * bh.period / c_low)
  have hM_pos : 0 < M_const := by positivity
  have hev_x : ∀ᶠ i in atTop,
      exp (bh.xCircleInf (ρSeq i)) < (8 * |bh.angularMomentum|) / M_const := by
    have hlog_bound := tendsto_atBot.mp (hx_tend.comp hρ_tend)
      (log ((4 * |bh.angularMomentum|) / M_const))
    have h4_pos : 0 < (4 * |bh.angularMomentum|) / M_const :=
      div_pos (mul_pos (by norm_num) (abs_pos.mpr bh.angularMomentum_ne_zero)) hM_pos
    filter_upwards [hlog_bound] with i hi
    have hle : exp (bh.xCircleInf (ρSeq i)) ≤ (4 * |bh.angularMomentum|) / M_const :=
      (exp_le_exp.mpr hi).trans_eq (exp_log h4_pos)
    exact lt_of_le_of_lt hle
      (div_lt_div_of_pos_right (by linarith [abs_pos.mpr bh.angularMomentum_ne_zero]) hM_pos)
  obtain ⟨i, hhalf_i, hosc_i, hx_i⟩ := (hev_half.and (hev_osc.and hev_x)).exists
  set ρ := ρSeq i
  have hρ : 0 < ρ := hρ_pos i
  have hd_ref : 0 < bh.distBdy 0 ρ := bh.distBdy_pos hρ
  have hI_comp : IsCompact (Icc (-bh.period / 2) (bh.period / 2)) := isCompact_Icc
  have hI_ne : (Icc (-bh.period / 2) (bh.period / 2)).Nonempty := ⟨0, by linarith, by linarith⟩
  have hcont_x : Continuous (fun z ↦ bh.xPotential z ρ) := bh.xPotential_continuous_z hρ
  obtain ⟨z', hz'_mem, hz'_min⟩ := hI_comp.exists_isMinOn hI_ne hcont_x.continuousOn
  have hx_inf_eq : bh.xCircleInf ρ = bh.xPotential z' ρ :=
    le_antisymm
      (csInf_le (hI_comp.image hcont_x).bddBelow (mem_image_of_mem _ hz'_mem))
      (le_csInf (hI_ne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hz'_min hz))
  have heta_min_ratio : bh.eta z' ρ / ρ = exp (bh.xCircleInf ρ) := by
    rw [hx_inf_eq, xPotential_def]
    exact (exp_log (div_pos (bh.eta_pos z' ρ hρ) hρ)).symm
  have hd_osc_0 : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      |bh.distBdy z ρ - bh.distBdy 0 ρ| ≤
        ∫ t in (-bh.period / 2)..(bh.period / 2), exp (bh.gamma t ρ) :=
    fun z _ ↦ bh.circleLength_def ρ ▸ bh.distBdy_osc_le_circleLength (z₁ := z) (z₂ := 0) hρ
  have hdb_i := bh.length_mul_rho_div_dist_le_of_osc_le hC_hess hc_low hρ hz0_mem
    (fun _ ↦ bh.distBdy_pos hρ) hd_osc_0
    (fun _ ↦ bh.abs_partialZ_rhoGradSq_le hρ)
    (fun _ ↦ (bh.hasDerivAt_rhoGradSq_z hρ).differentiableAt)
    (bh.continuous_partialZ_rhoGradSq_z hρ)
    (hgrad_low i) hhalf_i hosc_i
  have hJ_bound : 8 * |bh.angularMomentum| ≤ M_const * exp (bh.xCircleInf ρ) := by
    have hJ_eq := bh.angularMomentum_eq hρ
    have hJ_abs : 8 * |bh.angularMomentum| =
        |∫ z in (-bh.period / 2)..(bh.period / 2), partialZ bh.omega z ρ| := by
      rw [hJ_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      ring
    rw [hJ_abs]
    have hint_om : IntervalIntegrable (fun z ↦ partialZ bh.omega z ρ)
        volume (-bh.period / 2) (bh.period / 2) :=
      (bh.partialZ_omega_continuous_z ρ hρ).intervalIntegrable _ _
    have hint_g : IntervalIntegrable (fun z ↦ exp (bh.gamma z ρ))
        volume (-bh.period / 2) (bh.period / 2) :=
      (Real.continuous_exp.comp (bh.gamma_continuous_z hρ)).intervalIntegrable _ _
    have hpt_om : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
        |partialZ bh.omega z ρ| ≤
          (2 * C_grad * exp (2 * C_grad) * (bh.eta z' ρ / bh.distBdy 0 ρ)) *
            exp (bh.gamma z ρ) := by
      intro z hz
      have hd_ge : bh.distBdy 0 ρ / 2 ≤ bh.distBdy z ρ := by
        have hosc := hd_osc_0 z hz
        rw [abs_le] at hosc
        linarith
      have heta_z := bh.eta_circle_ratio_bdd_of_osc_le hC_grad hρ hz'_mem hz
        (fun _ ↦ bh.distBdy_pos hρ) hd_osc_0 (fun _ ↦ bh.abs_partialZ_eta_le hρ) hhalf_i
      have hnum_nonneg : 0 ≤ C_grad * exp (bh.gamma z ρ) * bh.eta z ρ :=
        mul_nonneg (mul_nonneg hC_grad.le (exp_pos _).le) (bh.eta_pos z ρ hρ).le
      calc |partialZ bh.omega z ρ|
          ≤ C_grad * exp (bh.gamma z ρ) * bh.eta z ρ / bh.distBdy z ρ :=
            bh.abs_partialZ_omega_le hρ
        _ ≤ C_grad * exp (bh.gamma z ρ) * bh.eta z ρ / (bh.distBdy 0 ρ / 2) :=
            div_le_div_of_nonneg_left hnum_nonneg (half_pos hd_ref) hd_ge
        _ ≤ C_grad * exp (bh.gamma z ρ) * (exp (2 * C_grad) * bh.eta z' ρ) /
              (bh.distBdy 0 ρ / 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left heta_z (by positivity)) (half_pos hd_ref).le
        _ = (2 * C_grad * exp (2 * C_grad) * (bh.eta z' ρ / bh.distBdy 0 ρ)) *
              exp (bh.gamma z ρ) := by
            field_simp [hd_ref.ne']
    have habs_le := le_trans (intervalIntegral.abs_integral_le_integral_abs (by linarith))
      (intervalIntegral.integral_mono_on (by linarith) hint_om.abs
        (hint_g.const_mul _) hpt_om)
    rw [intervalIntegral.integral_const_mul] at habs_le
    have hprod_eq : (2 * C_grad * exp (2 * C_grad) * (bh.eta z' ρ / bh.distBdy 0 ρ)) * ℓSeq i =
        (2 * C_grad * exp (2 * C_grad) * (ℓSeq i * ρ / bh.distBdy 0 ρ)) *
          (bh.eta z' ρ / ρ) := by
      dsimp only [ℓSeq]
      field_simp [hd_ref.ne', hρ.ne']
    rw [hprod_eq, heta_min_ratio] at habs_le
    refine le_trans habs_le (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    dsimp only [M_const]
    exact mul_le_mul_of_nonneg_left hdb_i (by positivity)
  have hx_mul := (lt_div_iff₀ hM_pos).mp hx_i
  linarith

end PeriodicStationaryAxisymmetricBlackHole

/-- A 1-parameter stationary rotating deformation family (`\label{MWPC}`, Section 1.2) of an MKN
static black hole `bh₀`: over an open interval `(-ε, ε)` (`ε > 0`), the period-to-mass ratio
$r(\lambda) = L_\lambda / m_\lambda$ varies continuously at $\lambda = 0$ with
$r(0) = L_0 / m_0$, and for every $\lambda \ne 0$ in `(-ε, ε)` the deformed spacetime is a
periodic stationary and axisymmetric vacuum black hole with non-zero Komar angular momentum
$J_\lambda \ne 0$ and 2-metric $q_\lambda = e^{2\gamma_\lambda}(dz^2 + d\rho^2)$ metrically
complete at infinity. -/
structure StationaryRotationDeformation (bh₀ : MKNBlackHole) where
  /-- Radius $\varepsilon > 0$ of the deformation parameter interval
  $(-\varepsilon, \varepsilon)$. -/
  radius : ℝ
  /-- Positivity of $\varepsilon$. -/
  radius_pos : 0 < radius
  /-- Scale-invariant period-to-mass ratio $r(\lambda) = L_\lambda / m_\lambda$. -/
  ratio : ℝ → ℝ
  /-- Continuity of $\lambda \mapsto L_\lambda / m_\lambda$ at $\lambda = 0$. -/
  continuousAt_ratio : ContinuousAt ratio 0
  /-- Initial condition $r(0) = L_{\mathrm{MKN}} / m_{\mathrm{MKN}}$. -/
  ratio_zero : ratio 0 = bh₀.periodMassRatio
  /-- Rotating periodic stationary axisymmetric black hole for each $\lambda \in (-\varepsilon,
  \varepsilon) \setminus \{0\}$. -/
  solution : ∀ lam, lam ∈ Ioo (-radius) radius → lam ≠ 0 → PeriodicStationaryAxisymmetricBlackHole
  /-- Consistency of the ratio $L_\lambda / m_\lambda = r(\lambda)$ for $\lambda \ne 0$. -/
  solution_ratio : ∀ lam hlam hne, (solution lam hlam hne).periodMassRatio = ratio lam

/-- **Theorem 2 (`\label{MAIN2}`)**: Myers / Korotkin--Nicolai static periodic black holes with
$L / m < 4$ cannot be put into stationary rotation along any deformation family with $L / m$
varying continuously and $q = e^{2\gamma}(dz^2 + d\rho^2)$ metrically complete at infinity. -/
theorem not_exists_stationaryRotationDeformation_of_periodMassRatio_lt_four
    (bh₀ : MKNBlackHole) (hlt4 : bh₀.periodMassRatio < 4) :
    IsEmpty (StationaryRotationDeformation bh₀) := by
  refine ⟨fun defm ↦ ?_⟩
  have hcont := defm.continuousAt_ratio
  rw [Metric.continuousAt_iff] at hcont
  have heps : 0 < 4 - bh₀.periodMassRatio := sub_pos.mpr hlt4
  obtain ⟨δ, hδ, hball⟩ := hcont (4 - bh₀.periodMassRatio) heps
  set lam₁ : ℝ := min (defm.radius / 2) (δ / 2)
  have hlam₁_pos : 0 < lam₁ := lt_min (half_pos defm.radius_pos) (half_pos hδ)
  have hlam₁_mem : lam₁ ∈ Ioo (-defm.radius) defm.radius :=
    ⟨by linarith [defm.radius_pos], lt_of_le_of_lt (min_le_left _ _) (half_lt_self defm.radius_pos)⟩
  have hlam₁_dist : dist lam₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam₁_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hratio_lt4 : defm.ratio lam₁ < 4 := by
    have h1 := hball hlam₁_dist
    rw [Real.dist_eq, defm.ratio_zero, abs_lt] at h1
    linarith
  have hge4 : 4 ≤ (defm.solution lam₁ hlam₁_mem hlam₁_pos.ne').periodMassRatio :=
    (defm.solution lam₁ hlam₁_mem hlam₁_pos.ne').four_le_periodMassRatio
  rw [defm.solution_ratio] at hge4
  linarith

/-- **Theorem 3 (`\label{MAIN3}`)**: Myers / Korotkin--Nicolai static periodic black holes
whose pole-to-pole axis distance $D$ and horizon area $A$ satisfy $D / \sqrt{A} < 1 / 12$
cannot be put into stationary rotation. -/
theorem not_exists_stationaryRotationDeformation_of_distance_ratio_lt
    (bh₀ : MKNBlackHole)
    (hD : bh₀.poleAxisDistance / Real.sqrt bh₀.horizonArea < 1 / 12) :
    IsEmpty (StationaryRotationDeformation bh₀) :=
  not_exists_stationaryRotationDeformation_of_periodMassRatio_lt_four bh₀
    (bh₀.periodMassRatio_lt_four_of_distance_ratio_lt hD)

/-- Non-vacuity witness for Proposition 1 (`\label{P1}`) and Theorem 2 (`\label{MAIN2}`):
there exists a genuine MKN static periodic black hole (with period $L = 3$ and horizon
half-length $m = 1$) satisfying $L / m < 4$ and $D^2 / A \ge 1 / 260$, for which no stationary
rotating deformation exists. -/
theorem exists_mknBlackHole_rigid_witness :
    ∃ bh : MKNBlackHole,
      bh.periodMassRatio < 4 ∧
      (1 / 260 : ℝ) ≤ bh.poleAxisDistance ^ 2 / bh.horizonArea ∧
      IsEmpty (StationaryRotationDeformation bh) := by
  let bh : MKNBlackHole := {
    period := 3
    horizonHalfLength := 1
    period_pos := by norm_num
    horizonHalfLength_pos := by norm_num
    two_mul_horizonHalfLength_lt_period := by norm_num
  }
  have hlt4 : bh.periodMassRatio < 4 := by
    rw [MKNBlackHole.periodMassRatio_def]
    dsimp only [bh]
    norm_num
  have hP1 : (1 / 260 : ℝ) ≤ bh.poleAxisDistance ^ 2 / bh.horizonArea := by
    have h1 := bh.poleAxisDistance_sq_div_horizonArea_ge
    dsimp only [bh] at h1
    linarith
  exact ⟨bh, hlt4, hP1, not_exists_stationaryRotationDeformation_of_periodMassRatio_lt_four bh hlt4⟩

end Papers.arxiv_2407_16960
