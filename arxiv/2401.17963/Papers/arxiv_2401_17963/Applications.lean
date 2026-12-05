module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo estimation from many short
Markov chains", arXiv:2401.17963, https://arxiv.org/abs/2401.17963. Original paper copyright (c)
2024 Austin Brown, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2401_17963.LogConcaveProposal
public import Papers.arxiv_2401_17963.MeanSquaredError
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Applications of the MSC Estimator to AR(1) and Pólya–Gamma Gibbs Sampling

Formalization of Sections 5 and 6 (and Appendix C) of Austin Brown, "A non-asymptotic error
analysis for parallel Monte Carlo estimation from many short Markov chains" (`arXiv:2401.17963v1`):
autoregressive AR(1) mean squared error and high-probability sample complexity bounds
(`ar_msc_mse_bound`, `ar_msc_prob_bound`) and Bayesian logistic regression Pólya–Gamma Gibbs
sampler MSE bound (`pg_msc_mse_bound`, Proposition 6).

## Main declarations

* Section 5 (Equation (4)): `ar_msc_mse_bound` and `ar_msc_prob_bound`.
* Section 6, Proposition 6: `pg_msc_mse_bound`.

## Formalization notes

* **Proposition 6 (Section 6 vs. Appendix C)**:
  Appendix C establishes the one-step geometric drift constant
  $K_{\mathrm{pg}} = 1 + L + \mathrm{tr}(\Sigma)$, whereas Section 6 omits $+\mathrm{tr}(\Sigma)$
  from $\gamma_r = \gamma + (1 + L + \mathrm{tr}(\Sigma)) / (r L + 1)$ and the numerator
  constants $(r + 1)L + 2 + \mathrm{tr}(\Sigma)$ and
  $2(\gamma(r L + 1) + 2 L + 1 + 2\,\mathrm{tr}(\Sigma))$, writes $W_d$ in place of $\sqrt{W_d}$,
  and inherits Theorem 1's $(1 - \sqrt{\gamma_r})^{-2}$ variance denominator.
-/

@[expose] public section
noncomputable section

attribute [local instance 10] Classical.propDecidable

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Real Set TauCeti
open TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2401_17963

/-! ### 1. Section 5: Autoregressive AR(1) MSC MSE and high-probability sample complexity -/
section AutoRegressiveMSC

private lemma le_half_mul_sqrt_of_sq_le {a ε δ : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hδ : 0 < δ)
    (hsq : 4 * a ^ 2 ≤ δ * ε ^ 2) : a ≤ ε * Real.sqrt δ / 2 := by
  have h2 : a ^ 2 ≤ (ε * Real.sqrt δ / 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, le_div_iff₀ (by norm_num)]; linarith
  exact (sq_le_sq₀ ha (by positivity)).mp h2

private lemma integrable_ar_w (d : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussianPDFReal 0 1 x /
        multivariateGaussianPDFReal 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  by_contra hnot; have h0 := integral_undef hnot
  rw [(ar_proposal_weight_integral d hh).2] at h0; exact (pow_pos (by positivity) d).ne' h0

private lemma prob_ge_of_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω ↦ f ω ^ 2) μ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmse : ∫ ω, f ω ^ 2 ∂μ ≤ δ * ε ^ 2) :
    μ.real {ω | ε ≤ |f ω|} ≤ δ := by
  have hsub : {ω | ε ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (f ω ^ 2)} :=
    fun _ hω ↦ ENNReal.ofReal_le_ofReal
      (((sq_le_sq₀ hε.le (abs_nonneg _)).mpr hω).trans_eq (sq_abs _))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) (hf.pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (ε ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hmarkov
  have hmeas_le : ENNReal.ofReal (ε ^ 2) * μ {ω | ε ≤ |f ω|} ≤ ENNReal.ofReal (δ * ε ^ 2) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans
      (hmarkov.trans (ENNReal.ofReal_le_ofReal hmse))
  rw [Measure.real]
  have h1 := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) ENNReal.ofReal_ne_top).mpr
    hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ε),
    ENNReal.toReal_ofReal (mul_nonneg hδ.le (sq_nonneg ε))] at h1
  nlinarith [sq_pos_of_pos hε]

/-- **Section 5 AR(1) MSE bound**: for the Gaussian AR(1) chain
$X_t = \rho X_{t-1} + \sqrt{1 - \rho^2}\xi_t$ on $\mathbb{R}^d$ ($d \ge 1$) with stationary law
$\Gamma = N(0, I_d)$, Gaussian proposal $\Gamma_h = N(0, (1/2 + h) I_d)$ ($h > 0$), and return set
$C_r = \{x : \|x\|_2^2 \le r d\}$ ($r > 1$), every measurable $\varphi$ with
$|\varphi(x)| \le \sqrt{1 + \|x\|_2^2}$ satisfies
$$\mathbb{E}\left[\left|\frac{1}{M}\sum_{m=1}^M S_{\tau_{C_r}}^m(\varphi) -
\int \varphi\,\mathrm{d}\Gamma\right|^2\right]
\le \left(\frac{\sqrt{\rho_r (r d + 1 + (1 - \rho^2)(1 + d))}}{\sqrt{M}(1 - \sqrt{\rho_r})} +
\frac{2(\rho^2 (r d + 1) + 2(1 - \rho^2)(1 + d) - 1)\sqrt{W_h}}{\sqrt{N}(1 - \rho_r)}\right)^2.$$ -/
theorem ar_msc_mse_bound (d : ℕ) [NeZero d] {ρ h r : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hh : 0 < h) (hr : 1 < r)
    {N M : ℕ} [NeZero N] [NeZero M]
    (huniq : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ → (arTransitionKernel d ρ).Invariant μ →
        μ = stdGaussian (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ)
    (hφV : ∀ x, |φ x| ≤ Real.sqrt (1 + ‖x‖ ^ 2)) :
    let Γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let Γ_h := multivariateGaussian 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ))
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      multivariateGaussianPDFReal 0 1 x /
        multivariateGaussianPDFReal 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x
    have hw_meas : Measurable w :=
      (measurable_multivariateGaussianPDFReal 0 1).div (measurable_multivariateGaussianPDFReal 0 _)
    let C_r : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ^ 2 ≤ r * d}
    let ρ_r : ℝ := ρ ^ 2 + (1 - ρ ^ 2) * (d + 1) / (r * d + 1)
    let W_h : ℝ := (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt h / Real.sqrt 2) ^ d
    ∫ ω, (mscJointEstimator C_r φ N M ω - ∫ x, φ x ∂Γ) ^ 2
      ∂mscJointMeasure Γ_h (arTransitionKernel d ρ) hw_meas N M ≤
      (Real.sqrt (ρ_r * (r * d + 1 + (1 - ρ ^ 2) * (1 + d))) /
          (Real.sqrt M * (1 - Real.sqrt ρ_r)) +
        2 * (ρ ^ 2 * (r * d + 1) + 2 * ((1 - ρ ^ 2) * (1 + d)) - 1) * Real.sqrt W_h /
          (Real.sqrt N * (1 - ρ_r))) ^ 2 := by
  intro Γ Γ_h w hw_meas C_r ρ_r W_h
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hR_pos : 0 < r * d + 1 := by positivity
  have hR : ((1 - ρ ^ 2) * (1 + d)) / (1 - ρ ^ 2) < r * d + 1 := by
    rw [mul_div_cancel_left₀ _ h1ρ.ne']; nlinarith
  have hne : (driftSublevelSet (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2)
      (r * d + 1)).Nonempty :=
    ⟨0, by
      simp only [mem_driftSublevelSet_iff, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hd_pos.le]⟩
  dsimp only [C_r]; rw [ar_driftSublevelSet_eq]
  have h_bound := msc_mse_bound_geom (ar_driftCondition d hρ0 hρ1) hR_pos hR (N := N) (M := M)
    (arTransitionKernel_invariant d (abs_le.mpr ⟨by linarith, by linarith⟩))
    huniq hw_meas (fun x ↦ div_nonneg (multivariateGaussianPDFReal_nonneg _ _ x)
      (multivariateGaussianPDFReal_nonneg _ _ x))
    (ar_proposal_weight_integral d hh).1 (integrable_ar_w d hh) hne hφ hφV
  rw [ar_gammaR_eq d ρ r, (ar_proposal_weight_integral d hh).2] at h_bound; exact h_bound

/-- **Section 5 high-probability sample complexity (Equation (4))**:
under the hypotheses of `ar_msc_mse_bound`, for any $\varepsilon, \delta > 0$, if
$$M \ge \frac{4 \rho_r (r d + 1 + (1 - \rho^2)(1 + d))}{\delta \varepsilon^2 (1 - \sqrt{\rho_r})^2},
\qquad
N \ge \frac{16 (\rho^2 (r d + 1) + 2(1 - \rho^2)(1 + d) - 1)^2 W_h}
{\delta \varepsilon^2 (1 - \rho_r)^2},$$
then $\mathbb{P}\bigl(\lvert M^{-1}\sum_{m=1}^M S_{\tau_{C_r}}^m(\varphi) -
\int \varphi\,\mathrm{d}\Gamma \rvert \ge \varepsilon\bigr) \le \delta$. -/
theorem ar_msc_prob_bound (d : ℕ) [NeZero d] {ρ h r ε δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hh : 0 < h) (hr : 1 < r) (hε : 0 < ε) (hδ : 0 < δ)
    {N M : ℕ} [NeZero N] [NeZero M]
    (huniq : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ → (arTransitionKernel d ρ).Invariant μ →
        μ = stdGaussian (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ)
    (hφV : ∀ x, |φ x| ≤ Real.sqrt (1 + ‖x‖ ^ 2))
    (hM_lb : let ρ_r : ℝ := ρ ^ 2 + (1 - ρ ^ 2) * (d + 1) / (r * d + 1)
      4 * (ρ_r * (r * d + 1 + (1 - ρ ^ 2) * (1 + d))) / (δ * ε ^ 2 * (1 - Real.sqrt ρ_r) ^ 2) ≤ M)
    (hN_lb : let ρ_r : ℝ := ρ ^ 2 + (1 - ρ ^ 2) * (d + 1) / (r * d + 1)
      let W_h : ℝ := (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt h / Real.sqrt 2) ^ d
      16 * (ρ ^ 2 * (r * d + 1) + 2 * ((1 - ρ ^ 2) * (1 + d)) - 1) ^ 2 * W_h /
        (δ * ε ^ 2 * (1 - ρ_r) ^ 2) ≤ N) :
    let Γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let Γ_h := multivariateGaussian 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ))
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      multivariateGaussianPDFReal 0 1 x /
        multivariateGaussianPDFReal 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x
    have hw_meas : Measurable w :=
      (measurable_multivariateGaussianPDFReal 0 1).div (measurable_multivariateGaussianPDFReal 0 _)
    let C_r : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ^ 2 ≤ r * d}
    (mscJointMeasure Γ_h (arTransitionKernel d ρ) hw_meas N M).real
      {ω | ε ≤ |mscJointEstimator C_r φ N M ω - ∫ x, φ x ∂Γ|} ≤ δ := by
  intro Γ Γ_h w hw_meas C_r
  let μJ := mscJointMeasure Γ_h (arTransitionKernel d ρ) hw_meas N M
  let ρ_r : ℝ := ρ ^ 2 + (1 - ρ ^ 2) * (d + 1) / (r * d + 1)
  let W_h : ℝ := (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt h / Real.sqrt 2) ^ d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hR_pos : 0 < r * d + 1 := by positivity
  have hR : ((1 - ρ ^ 2) * (1 + d)) / (1 - ρ ^ 2) < r * d + 1 := by
    rw [mul_div_cancel_left₀ _ h1ρ.ne']; nlinarith
  have hρr_eq : ρ_r = gammaR (ρ ^ 2) ((1 - ρ ^ 2) * (1 + d)) (r * d + 1) :=
    (ar_gammaR_eq d ρ r).symm
  obtain ⟨hρr_pos, _, _, h1ρr, h1sρr⟩ := hρr_eq ▸
    gammaR_props (sq_pos_of_pos hρ0) (by nlinarith) (by positivity) hR_pos hR
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hWh_nn : 0 ≤ W_h := by dsimp only [W_h]; positivity
  have hc_pos : 0 < ρ ^ 2 * (r * d + 1) + 2 * ((1 - ρ ^ 2) * (1 + d)) - 1 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < r) hd_pos,
      mul_pos h1ρ (by linarith : (0 : ℝ) < 1 + d)]
  let T1 : ℝ := Real.sqrt (ρ_r * (r * d + 1 + (1 - ρ ^ 2) * (1 + d))) /
    (Real.sqrt M * (1 - Real.sqrt ρ_r))
  let T2 : ℝ := 2 * (ρ ^ 2 * (r * d + 1) + 2 * ((1 - ρ ^ 2) * (1 + d)) - 1) * Real.sqrt W_h /
    (Real.sqrt N * (1 - ρ_r))
  have hT1_le : T1 ≤ ε * Real.sqrt δ / 2 := by
    refine le_half_mul_sqrt_of_sq_le (by dsimp only [T1]; positivity) hε hδ ?_
    have h1 := (div_le_iff₀ (by positivity)).mp hM_lb
    dsimp only [T1]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM_pos.le,
      ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have hT2_le : T2 ≤ ε * Real.sqrt δ / 2 := by
    refine le_half_mul_sqrt_of_sq_le (by dsimp only [T2]; positivity) hε hδ ?_
    have h1 := (div_le_iff₀ (by positivity)).mp hN_lb
    have hnum_sq : (2 * (ρ ^ 2 * (r * d + 1) + 2 * ((1 - ρ ^ 2) * (1 + d)) - 1) *
        Real.sqrt W_h) ^ 2 =
        4 * (ρ ^ 2 * (r * d + 1) + 2 * ((1 - ρ ^ 2) * (1 + d)) - 1) ^ 2 * W_h := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hWh_nn]; ring
    dsimp only [T2]; rw [div_pow, hnum_sq, mul_pow, Real.sq_sqrt hN_pos.le,
      ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have h_mse_le : (T1 + T2) ^ 2 ≤ δ * ε ^ 2 := by
    calc (T1 + T2) ^ 2 ≤ (ε * Real.sqrt δ) ^ 2 :=
          (sq_le_sq₀ (by dsimp only [T1, T2]; positivity) (by positivity)).mpr (by linarith)
      _ = δ * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]; ring
  have hCr_meas : MeasurableSet C_r := by
    dsimp only [C_r]; rw [ar_driftSublevelSet_eq]
    exact measurableSet_driftSublevelSet (by fun_prop) _
  have hne : (driftSublevelSet (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2)
      (r * d + 1)).Nonempty :=
    ⟨0, by
      simp only [mem_driftSublevelSet_iff, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hd_pos.le]⟩
  have hint_g : Integrable (fun ω ↦ (mscJointEstimator C_r φ N M ω - ∫ x, φ x ∂Γ) ^ 2) μJ := by
    dsimp only [C_r]; rw [ar_driftSublevelSet_eq]
    exact integrable_msc_mse_of_geom_drift (ar_driftCondition d hρ0 hρ1) hR_pos hR
      (arTransitionKernel_invariant d (abs_le.mpr ⟨by linarith, by linarith⟩))
      huniq hw_meas (fun x ↦ div_nonneg (multivariateGaussianPDFReal_nonneg _ _ x)
        (multivariateGaussianPDFReal_nonneg _ _ x))
      (ar_proposal_weight_integral d hh).1 (integrable_ar_w d hh) hne hφ hφV
  exact prob_ge_of_sq_integral_le μJ
    ((measurable_mscJointEstimator hCr_meas hφ N M).sub measurable_const) hint_g hε hδ
    ((ar_msc_mse_bound d hρ0 hρ1 hh hr (N := N) (M := M) huniq hφ hφV).trans h_mse_le)

end AutoRegressiveMSC

/-! ### 2. Section 6: Pólya–Gamma Gibbs sampler MSC MSE (`pg_msc_mse_bound`) -/
section PolyaGammaMSC

private lemma integrable_gaussian_ratio_of_quad_lower {d : ℕ}
    {f_pot : EuclideanSpace ℝ (Fin d) → ℝ} {Z h : ℝ} (hZ : 0 < Z) (hh : 0 < h)
    {βStar : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hf_cont : Continuous f_pot)
    (hquad : ∀ β, f_pot βStar + (1 / 2) * ⟪β - βStar, Matrix.toEuclideanLin S⁻¹ (β - βStar)⟫_ℝ ≤
      f_pot β) :
    let π_dens : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦ Real.exp (-f_pot β) / Z
    Integrable (fun β ↦ π_dens β / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β)
      (volume.withDensity fun β ↦ ENNReal.ofReal (π_dens β)) := by
  intro π_dens
  have ha_pos : 0 < 1 / 2 + h := by linarith
  let c : ℝ := (1 / 2 + h) / (2 * h)
  have hc_pos : 0 < c := by positivity
  let T : Matrix (Fin d) (Fin d) ℝ := c • S
  have hT : T.PosDef := hS.smul hc_pos
  have hQh_cov : ((1 / 2 + h) • S).PosDef := hS.smul ha_pos
  have hS_unit : IsUnit S.det := IsUnit.mk0 S.det hS.det_pos.ne'
  have hinv_sm : ∀ (a : ℝ) (ha : 0 < a), (a • S)⁻¹ = a⁻¹ • S⁻¹ := fun a ha ↦ by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv S hS_unit, smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul]
  have hπ_meas : Measurable π_dens :=
    ((Real.continuous_exp.comp hf_cont.neg).div_const Z).measurable
  have hπ_nn : ∀ β, 0 ≤ π_dens β := fun β ↦ div_nonneg (Real.exp_nonneg _) hZ.le
  let M_const : ℝ := ((2 * Real.pi) ^ (d : ℝ) * (Real.exp (-2 * f_pot βStar) / Z ^ 2)) *
    ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) * T.det ^ ((1 : ℝ) / 2)
  have hM_nn : 0 ≤ M_const := by
    have := hQh_cov.det_pos.le; have := hT.det_pos.le; positivity
  have hT_univ : ∫⁻ β, ENNReal.ofReal (multivariateGaussianPDFReal βStar T β) ∂volume = 1 := by
    have h1 : (multivariateGaussian βStar T) Set.univ = 1 := measure_univ
    rw [multivariateGaussian_eq_withDensity hT βStar, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
    simpa [multivariateGaussianPDF_def] using h1
  refine ⟨(hπ_meas.div (measurable_multivariateGaussianPDFReal βStar _)).aestronglyMeasurable, ?_⟩
  have habs : ∀ β, ‖π_dens β / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β‖ₑ =
      ENNReal.ofReal (π_dens β / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β) :=
    fun β ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg (hπ_nn β)
        (multivariateGaussianPDFReal_nonneg _ _ β))]
  simp_rw [HasFiniteIntegral, habs]
  change ∫⁻ β, ENNReal.ofReal
      ((π_dens / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S)) β)
      ∂(volume.withDensity fun β ↦ ENNReal.ofReal (π_dens β)) < ⊤
  rw [lintegral_withDensity_eq_lintegral_mul volume hπ_meas.ennreal_ofReal
    ((hπ_meas.div (measurable_multivariateGaussianPDFReal βStar _)).ennreal_ofReal)]
  have h_prod : (fun β ↦ ENNReal.ofReal (π_dens β) *
        ENNReal.ofReal (π_dens β / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β)) =
      fun β ↦ ENNReal.ofReal
        (π_dens β ^ 2 / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β) := by
    ext β; rw [← ENNReal.ofReal_mul (hπ_nn β)]; ring_nf
  simp_rw [Pi.mul_apply, Pi.div_apply, congr_fun h_prod]
  have hpt : ∀ β, π_dens β ^ 2 / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β ≤
      M_const * multivariateGaussianPDFReal βStar T β := fun β ↦ by
    let Q_val := ⟪β - βStar, Matrix.toEuclideanLin S⁻¹ (β - βStar)⟫_ℝ
    have hπ_sq : π_dens β ^ 2 ≤ (Real.exp (-2 * f_pot βStar) / Z ^ 2) * Real.exp (-Q_val) := by
      dsimp only [π_dens]; rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg Z)
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      dsimp only [Q_val] at hquad ⊢; linarith [hquad β]
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only; rw [Fintype.card_fin, hinv_sm (1 / 2 + h) ha_pos, hinv_sm c hc_pos,
      map_smul, LinearMap.smul_apply, inner_smul_right,
      map_smul, LinearMap.smul_apply, inner_smul_right]
    have hden_nn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2) * Real.exp (-((1 / 2 + h)⁻¹ * Q_val) / 2) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hQh_cov.det_pos.le _))
        (Real.exp_nonneg _)
    refine (div_le_div_of_nonneg_right hπ_sq hden_nn).trans_eq ?_
    have hexp : Real.exp (-Q_val) / Real.exp (-((1 / 2 + h)⁻¹ * Q_val) / 2) =
        Real.exp (-(c⁻¹ * Q_val) / 2) := by
      rw [← Real.exp_sub]; congr 1; dsimp only [c]; field_simp [ha_pos.ne', hh.ne']; ring
    have hQd : (((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2))⁻¹ =
        ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_neg hQh_cov.det_pos.le]; ring_nf
    have hTd : T.det ^ ((1 : ℝ) / 2) * T.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hT.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hpid : ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ =
        (2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
    have h1 : ((Real.exp (-2 * f_pot βStar) / Z ^ 2) * Real.exp (-Q_val)) /
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-((1 / 2 + h)⁻¹ * Q_val) / 2)) =
        (Real.exp (-2 * f_pot βStar) / Z ^ 2) * ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ *
          ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) *
          (Real.exp (-Q_val) / Real.exp (-((1 / 2 + h)⁻¹ * Q_val) / 2)) := by
      rw [← hQd]; field_simp [(Real.rpow_pos_of_pos (by positivity) _).ne',
        (Real.rpow_pos_of_pos hQh_cov.det_pos _).ne']
    calc (Real.exp (-2 * f_pot βStar) / Z ^ 2 * Real.exp (-Q_val)) /
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-((1 / 2 + h)⁻¹ * Q_val) / 2))
        = ((Real.exp (-2 * f_pot βStar) / Z ^ 2) * ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ *
            ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) *
            (Real.exp (-Q_val) / Real.exp (-((1 / 2 + h)⁻¹ * Q_val) / 2))) * 1 := by
          rw [h1, mul_one]
      _ = ((Real.exp (-2 * f_pot βStar) / Z ^ 2) *
            ((2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
            ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) *
            Real.exp (-(c⁻¹ * Q_val) / 2)) *
            (T.det ^ ((1 : ℝ) / 2) * T.det ^ (-(1 : ℝ) / 2)) := by
          rw [hexp, hpid, hTd]
      _ = M_const * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * T.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-(c⁻¹ * ⟪β - βStar, Matrix.toEuclideanLin S⁻¹ (β - βStar)⟫_ℝ) / 2)) := by
          dsimp only [M_const, Q_val]; ring
  calc ∫⁻ β, ENNReal.ofReal (π_dens β ^ 2 /
          multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β) ∂volume
      ≤ ∫⁻ β, ENNReal.ofReal (M_const * multivariateGaussianPDFReal βStar T β) ∂volume :=
        lintegral_mono fun β ↦ ENNReal.ofReal_le_ofReal (hpt β)
    _ = ENNReal.ofReal M_const *
          ∫⁻ β, ENNReal.ofReal (multivariateGaussianPDFReal βStar T β) ∂volume := by
        simp_rw [ENNReal.ofReal_mul hM_nn]
        exact lintegral_const_mul _ (measurable_multivariateGaussianPDFReal βStar T).ennreal_ofReal
    _ = ENNReal.ofReal M_const := by rw [hT_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Section 6, Proposition 6 (Pólya–Gamma Gibbs MSE bound)**:
for Bayesian logistic regression with design $X \neq 0$, responses $Y \in \mathbb{R}^n$, prior
covariance $\Sigma \succ 0$, MAP/mode minimizer $\beta^*$, Gaussian proposal
$Q_h = N(\beta^*, (1/2 + h)\Sigma)$ ($h > 0$),
$L = \|\Sigma\|_2^2 \|X^\top (Y - \tfrac{1}{2} 1_n)\|_2^2$,
one-step drift constant $K_{\mathrm{pg}} = 1 + L + \mathrm{tr}(\Sigma)$, and return set
$C_r = \{\beta : \|\beta\|_2^2 \le r L\}$ ($r > 1$) with
$K_{\mathrm{pg}} / (1 - \gamma) < r L + 1$,
every measurable $\varphi$ with $|\varphi(\beta)| \le \sqrt{1 + \|\beta\|_2^2}$ satisfies
$$\mathbb{E}\left[\left|\frac{1}{M}\sum_{m=1}^M S_{\tau_{C_r}}^m(\varphi) -
\int \varphi\,\mathrm{d}\Pi_n\right|^2\right]
\le \left(\frac{\sqrt{\gamma_r ((r + 1) L + 2 + \mathrm{tr}(\Sigma))}}
{\sqrt{M}(1 - \sqrt{\gamma_r})}
+ \frac{2(\gamma(r L + 1) + 2 L + 1 + 2\,\mathrm{tr}(\Sigma))\sqrt{W_d}}{\sqrt{N}(1 - \gamma_r)}
\right)^2,$$
where $\gamma_r = \gamma + (1 + L + \mathrm{tr}(\Sigma)) / (r L + 1)$ and
$W_d = \det(\|X\|_2^2 \Sigma / 4 + I_d) \bigl((2\sqrt{2h})^{-1} + \sqrt{h/2}\bigr)^d$. -/
theorem pg_msc_mse_bound {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ≠ 0)
    (Y : Fin n → ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {βStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ β, logisticNegLogLik X Y βStar +
        (1 / 2) * ⟪βStar, Matrix.toEuclideanLin S⁻¹ βStar⟫_ℝ ≤
      logisticNegLogLik X Y β + (1 / 2) * ⟪β, Matrix.toEuclideanLin S⁻¹ β⟫_ℝ)
    {h γ r : ℝ} (hh : 0 < h) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 1 < r)
    (hR : let L := ‖S‖ ^ 2 *
        ‖WithLp.toLp 2 (Matrix.mulVec X.transpose (fun i : Fin n ↦ Y i - 1 / 2))‖ ^ 2
      (1 + L + Matrix.trace S) / (1 - γ) < r * L + 1)
    {N M : ℕ} [NeZero N] [NeZero M]
    (hinv : let f_pot : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦
        logisticNegLogLik X Y β + (1 / 2) * ⟪β, Matrix.toEuclideanLin S⁻¹ β⟫_ℝ
      let Z : ℝ := ∫ β, Real.exp (-f_pot β) ∂volume
      (pgGibbsKernel X Y S).Invariant
        (volume.withDensity fun β ↦ ENNReal.ofReal (Real.exp (-f_pot β) / Z)))
    (huniq : let f_pot : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦
        logisticNegLogLik X Y β + (1 / 2) * ⟪β, Matrix.toEuclideanLin S⁻¹ β⟫_ℝ
      let Z : ℝ := ∫ β, Real.exp (-f_pot β) ∂volume
      let P_inv := volume.withDensity fun β ↦ ENNReal.ofReal (Real.exp (-f_pot β) / Z)
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ → (pgGibbsKernel X Y S).Invariant μ → μ = P_inv)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ)
    (hφV : ∀ β, |φ β| ≤ Real.sqrt (1 + ‖β‖ ^ 2)) :
    let f_pot : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦
      logisticNegLogLik X Y β + (1 / 2) * ⟪β, Matrix.toEuclideanLin S⁻¹ β⟫_ℝ
    let Z : ℝ := ∫ β, Real.exp (-f_pot β) ∂volume
    let π_dens : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦ Real.exp (-f_pot β) / Z
    let P_inv : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.withDensity fun β ↦ ENNReal.ofReal (π_dens β)
    let Q_h : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian βStar ((1 / 2 + h) • S)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦
      π_dens β / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β
    have hw_meas : Measurable w := by
      have hf_cont : Continuous f_pot :=
        (logisticNegLogLik_contDiff X Y).continuous.add (continuous_const.mul
          (by simpa [Matrix.toEuclideanCLM_apply] using
            continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous))
      exact (((Real.continuous_exp.comp hf_cont.neg).div_const Z).measurable).div
        (measurable_multivariateGaussianPDFReal βStar _)
    let L : ℝ := ‖S‖ ^ 2 *
      ‖WithLp.toLp 2 (Matrix.mulVec X.transpose (fun i : Fin n ↦ Y i - 1 / 2))‖ ^ 2
    let C_r : Set (EuclideanSpace ℝ (Fin d)) := {β | ‖β‖ ^ 2 ≤ r * L}
    let γ_r : ℝ := γ + (1 + L + Matrix.trace S) / (r * L + 1)
    let W_d : ℝ := ((‖X‖ ^ 2 / 4) • S + 1).det *
      (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt (h / 2)) ^ d
    ∫ ω, (mscJointEstimator C_r φ N M ω - ∫ β, φ β ∂P_inv) ^ 2
      ∂mscJointMeasure Q_h (pgGibbsKernel X Y S) hw_meas N M ≤
      (Real.sqrt (γ_r * ((r + 1) * L + 2 + Matrix.trace S)) /
          (Real.sqrt M * (1 - Real.sqrt γ_r)) +
        2 * (γ * (r * L + 1) + 2 * L + 1 + 2 * Matrix.trace S) * Real.sqrt W_d /
          (Real.sqrt N * (1 - γ_r))) ^ 2 := by
  intro f_pot Z π_dens P_inv Q_h w hw_meas L C_r γ_r W_d
  have hlam_pos : 0 < ‖X‖ ^ 2 / 4 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hX)) (by norm_num)
  have hZ_lo := logConcave_normalizingConst_ge (logisticNegLogLik_contDiff X Y)
    (logisticNegLogLik_convexOn X Y) hlam_pos (fun β ↦ (logisticNegLogLik_hessian_bound X Y β).2)
    hS hmin
  have hP_hess : ((‖X‖ ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) + S⁻¹).PosDef :=
    (Matrix.PosDef.one.smul hlam_pos).add hS.inv
  have hZ_pos : 0 < Z := lt_of_lt_of_le
    (mul_pos (mul_pos (Real.exp_pos _) (by positivity)) (Real.rpow_pos_of_pos hP_hess.det_pos _))
    hZ_lo
  have hexp_int : Integrable (fun β ↦ Real.exp (-f_pot β)) volume := by
    by_contra hnot; exact hZ_pos.ne' (integral_undef hnot)
  have hf_cont : Continuous f_pot :=
    (logisticNegLogLik_contDiff X Y).continuous.add (continuous_const.mul
      (by simpa [Matrix.toEuclideanCLM_apply] using
        continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous))
  have hπ_dens_meas : Measurable π_dens :=
    ((Real.continuous_exp.comp hf_cont.neg).div_const Z).measurable
  have hπ_dens_nn : ∀ β, 0 ≤ π_dens β := fun β ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le
  have hP_prob : IsProbabilityMeasure P_inv := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hexp_int.div_const Z)
        (Eventually.of_forall hπ_dens_nn),
      show ∫ β, π_dens β ∂volume = 1 by dsimp only [π_dens]; rw [integral_div, div_self hZ_pos.ne'],
      ENNReal.ofReal_one]⟩
  have hQh_cov : ((1 / 2 + h) • S).PosDef := hS.smul (by linarith)
  have hP_eq : P_inv = Q_h.withDensity (fun β ↦ ENNReal.ofReal (w β)) := by
    dsimp only [P_inv, Q_h]; rw [multivariateGaussian_eq_withDensity hQh_cov βStar,
      ← withDensity_mul volume (measurable_multivariateGaussianPDF βStar _) hw_meas.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun β ↦ ?_)
    have hq_pos : 0 < multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β :=
      multivariateGaussianPDFReal_pos hQh_cov.det_pos βStar β
    simp only [Pi.mul_apply, multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ β),
      mul_div_cancel₀ _ hq_pos.ne']
  have hw_nonneg : ∀ β, 0 ≤ w β := fun β ↦
    div_nonneg (hπ_dens_nn β) (multivariateGaussianPDFReal_nonneg _ _ β)
  have hw_bound := logConcave_proposal_weight_bound (logisticNegLogLik_contDiff X Y)
    (logisticNegLogLik_convexOn X Y) hlam_pos (fun β ↦ (logisticNegLogLik_hessian_bound X Y β).2)
    hS hmin hh
  have hw_int_eq : ∫ β, w β ∂P_inv =
      ∫ β, π_dens β ^ 2 / multivariateGaussianPDFReal βStar ((1 / 2 + h) • S) β ∂volume := by
    have hcoe : (fun β ↦ ENNReal.ofReal (π_dens β)) = fun β ↦ ↑((Real.toNNReal ∘ π_dens) β) := rfl
    dsimp only [P_inv]; rw [hcoe, integral_withDensity_eq_integral_smul
      (continuous_real_toNNReal.measurable.comp hπ_dens_meas)]
    congr 1; ext β; simp only [Function.comp_apply, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (hπ_dens_nn β), w]; ring
  have hw_int_P : Integrable w P_inv := integrable_gaussian_ratio_of_quad_lower hZ_pos hh hS hf_cont
    fun β ↦ by
      have h1 := logConcave_quadratic_lower (logisticNegLogLik_contDiff X Y)
        (logisticNegLogLik_convexOn X Y) hS hmin β
      dsimp only [f_pot] at h1 ⊢; linarith
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have htr_nn : 0 ≤ Matrix.trace S := hS.posSemidef.trace_nonneg
  have hK_pos : 0 < 1 + L + Matrix.trace S := by linarith
  have hR_pos : 0 < r * L + 1 := lt_trans (div_pos hK_pos (sub_pos.mpr hγ1)) hR
  have hC_eq : C_r =
      driftSublevelSet (fun β : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖β‖ ^ 2) (r * L + 1) := by
    ext β; simp only [C_r, Set.mem_ofPred_eq, mem_driftSublevelSet_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hne : (driftSublevelSet (fun β : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖β‖ ^ 2)
      (r * L + 1)).Nonempty :=
    ⟨0, by
      simp only [mem_driftSublevelSet_iff, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hL_nn]⟩
  rw [hC_eq]
  have h_bound := msc_mse_bound_geom (pgGibbsKernel_driftCondition X Y hS hγ0 hγ1) hR_pos hR
    (N := N) (M := M) hinv huniq hw_meas hw_nonneg hP_eq hw_int_P hne hφ hφV
  have hγr_eq : gammaR γ (1 + L + Matrix.trace S) (r * L + 1) = γ_r := rfl
  rw [hγr_eq,
    show (r * L + 1) + (1 + L + Matrix.trace S) = (r + 1) * L + 2 + Matrix.trace S by ring,
    show γ * (r * L + 1) + 2 * (1 + L + Matrix.trace S) - 1 =
      γ * (r * L + 1) + 2 * L + 1 + 2 * Matrix.trace S by ring] at h_bound
  change _ ≤ (Real.sqrt (γ_r * ((r + 1) * L + 2 + Matrix.trace S)) /
      (Real.sqrt M * (1 - Real.sqrt γ_r)) +
    2 * (γ * (r * L + 1) + 2 * L + 1 + 2 * Matrix.trace S) * Real.sqrt (∫ β, w β ∂P_inv) /
      (Real.sqrt N * (1 - γ_r))) ^ 2 at h_bound
  refine h_bound.trans ?_
  obtain ⟨hγr_pos, hγr_lt, _, h1γr, h1sγr⟩ := hγr_eq ▸ gammaR_props hγ0 hγ1 hK_pos hR_pos hR
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hcoeff_nn : 0 ≤ γ * (r * L + 1) + 2 * L + 1 + 2 * Matrix.trace S := by nlinarith
  have h_w_le : Real.sqrt (∫ β, w β ∂P_inv) ≤ Real.sqrt W_d :=
    Real.sqrt_le_sqrt (hw_int_eq ▸ hw_bound)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (by gcongr)

end PolyaGammaMSC

end Papers.arxiv_2401_17963
end
