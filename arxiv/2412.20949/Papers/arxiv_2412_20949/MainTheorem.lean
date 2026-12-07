module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "A Vector Bernstein
   Inequality for Self-Normalized Martingales", arXiv:2412.20949 (v1, 2024-12-30),
   https://arxiv.org/abs/2412.20949v2. Original paper copyright (c) 2024 Ingvar Ziemann, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2412_20949.Ellipsoid
public import Papers.arxiv_2412_20949.ExponentialMartingale
public import Papers.arxiv_2412_20949.SubGaussian

/-!
# Vector Bernstein Inequality for Self-Normalized Martingales

This file combines the stopped Bernstein exponential supermartingale bound with the uniform
ellipsoidal PAC-Bayesian calculus to establish the unit-scale and general-scale vector Bernstein
inequalities for self-normalized martingales, their algebraic and ridge-regression corollaries, and
a genuine two-dimensional Rademacher ordinary-least-squares witness under standard Lean axioms
for arXiv:2412.20949v2.

## Main declarations

* `Papers.arxiv_2412_20949.pacBayes_ellipsoid_selfNormalized_unit_event`: unit-scale uniform
  ellipsoidal PAC-Bayesian deviation inequality for stopped self-normalized martingales.
* `Papers.arxiv_2412_20949.selfNormalized_bernstein_unit_on_event`,
  `Papers.arxiv_2412_20949.selfNormalized_bernstein_unit`: unit-scale
  ($\sigma_{\mathrm{var},\varepsilon}^2 = 1$) self-normalized vector Bernstein inequalities on the
  posterior-in-prior containment locus and under almost-sure covariance excitation.
* `Papers.arxiv_2412_20949.bernsteinAlphaScaled`: variance-rescaled adaptive weight factor
  $\alpha$ governing posterior ellipsoid containment at general variance scale
  $\sigma_{\mathrm{var},\varepsilon}^2 > 0$.
* `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_on_event`,
  `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein`,
  `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_nat`: general-scale self-normalized
  vector Bernstein inequalities for `WithTop ℕ`-valued and `ℕ`-valued stopping times.
* `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_of_condVarSup_eq_zero`,
  `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_unrescaled_alpha`: degenerate
  zero-variance bound and unrescaled-$\alpha$ specialization when
  $\sigma_{\mathrm{var},\varepsilon}^2 \ge 1$.
* `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_one_add_sq`,
  `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_one_add_half`: simplified quadratic
  ($1 + \alpha^2$) and linear ($1 + \alpha / 2$) multiplier bounds.
* `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_ridge`,
  `Papers.arxiv_2412_20949.selfNormalized_vector_bernstein_ridge_subGaussian`: ridge-regularized
  corollaries eliminating empirical design-excitation assumptions and controlling $\alpha$ via the
  sub-Gaussian self-normalized bound at failure probability $2\delta$.
* `Papers.arxiv_2412_20949.exists_intended_domain_bernstein_witness`: explicit two-dimensional
  ($d = 2$) unregularized ($\Gamma = 0$) Rademacher regression model jointly inhabiting all
  hypotheses of `selfNormalized_vector_bernstein` and
  `selfNormalized_vector_bernstein_unrescaled_alpha`.

## Source correspondence

* Main self-normalized vector Bernstein inequality: Section 1.1, Theorem 1, lines 33–40.
* Least-squares burn-in, ridge-regression specialization, and simplified $(1 + \alpha^2)$ and
  $(1 + \alpha / 2)$ multipliers: Section 1.1, Remarks items 1, 2, and 4, lines 47–58.
* Ellipsoidal PAC-Bayesian bound, prior/posterior covariance
  substitution, and variance-rescaling argument: Section 2.2, lines 163–207.

## Formalization Notes

In Section 1.1, Theorem 1 (`\label{thm:selfnormalizedbernstein}`, arXiv:2412.20949v2, lines 33–40),
comparing the stated theorem against the Section 2.2 proof (`\label{proof:selfnormalizedbernstein}`,
lines 166 and 186) and Section 3, Lemma 2 (`\label{lem:emartingale}`, line 219) shows two scaling
adjustments needed beyond the unit-scale regime $\sigma_{\mathrm{var},\varepsilon}^2 = 1$:

1. Containment of the prior ellipsoid $\{x \in \mathbb{R}^d : x^\top V x \le e^{-1}(d + 2)\}$ in
   the Bernstein MGF domain $\{\lambda : \|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2\}$ at unit
   scale requires $e(1 + \nu)^2 V \succeq (1 + \nu)^2 \varepsilon^{-2} (d + 2) B_W^2 B_X^2$ (with
   $\varepsilon^{-2}$ rather than $\varepsilon^{-1}$), and after rescaling
   $W_k \mapsto \sigma_{\mathrm{var},\varepsilon}^{-1} W_k$ for $\sigma_{\mathrm{var}}^2 > 0$
   requires $e(1 + \nu)^2 V \succeq (1 + \nu)^2 \varepsilon^{-2} (d + 2)
   (B_W^2 / \sigma_{\mathrm{var},\varepsilon}^2) B_X^2$.
2. Rescaling $S_\tau \mapsto \sigma_{\mathrm{var},\varepsilon}^{-1} S_\tau$ scales the Mahalanobis
   seminorm inside $\alpha$ by $\sigma_{\mathrm{var},\varepsilon}^{-1}$, yielding
   `bernsteinAlphaScaled` (which is bounded above by the unrescaled `bernsteinAlpha` whenever
   $\sigma_{\mathrm{var},\varepsilon}^2 \ge 1$, as shown in
   `selfNormalized_vector_bernstein_unrescaled_alpha`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped MatrixOrder RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2412_20949

/-! ### 1. Measure-theoretic and matrix helpers -/

section Helpers

private lemma stoppedValue_coe {Ω β : Type*} (u : ℕ → Ω → β) (τ : Ω → ℕ) :
    stoppedValue u (fun ω ↦ (τ ω : WithTop ℕ)) = fun ω ↦ u (τ ω) ω := rfl

private lemma posSemidef_stoppedValue_designCov {Ω : Type*} {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℕ) (ω : Ω) :
    (stoppedValue (designCov X) τ ω).PosSemidef := by
  simp only [stoppedValue]
  exact posSemidef_designCov X _ ω

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) : μ.real A ≤ μ.real B := by
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hdiff : μ.real (A \ N) = μ.real A := by
    simp [measureReal_def, measure_sdiff_null hN_zero]
  rw [← hdiff]
  refine measureReal_mono fun ω ⟨hωA, hωN⟩ ↦ ?_
  by_contra hωB
  exact hωN (hN_sub fun himp ↦ hωB (himp hωA))

private lemma one_sub_two_mul_le_measureReal_inter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω} {δ : ℝ}
    (hE₁_meas : MeasurableSet E₁) (hE₁ : 1 - δ ≤ μ.real E₁) (hE₂ : 1 - δ ≤ μ.real E₂) :
    1 - 2 * δ ≤ μ.real (E₁ ∩ E₂) := by
  have hsplit : μ (E₂ ∩ E₁) + μ (E₂ \ E₁) = μ E₂ := measure_inter_add_sdiff E₂ hE₁_meas
  have hreal_split : μ.real (E₂ ∩ E₁) + μ.real (E₂ \ E₁) = μ.real E₂ := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← hsplit,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  have hdiff_le : μ.real (E₂ \ E₁) ≤ μ.real E₁ᶜ := measureReal_mono fun _ hω ↦ hω.2
  have hcompl : μ.real E₁ + μ.real E₁ᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hE₁_meas
  rw [Set.inter_comm]; linarith

private lemma prior_burnIn_le_of_burnIn {d : ℕ} {ν ε : ℝ} (hν : 0 < ν)
    {B_M V : Matrix (Fin d) (Fin d) ℝ}
    (hburn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2)) • B_M ≤ (Real.exp 1 * (1 + ν) ^ 2) • V) :
    (Real.exp (-1) * ((d : ℝ) + 2) / ε ^ 2) • B_M ≤ V := by
  have h1ν : 0 < (1 + ν) ^ 2 := by positivity
  have hc_pos : 0 < Real.exp (-1) * ((1 + ν) ^ 2)⁻¹ := by positivity
  have hscaled := (Matrix.le_iff.mp hburn).smul hc_pos.le
  rw [smul_sub, smul_smul, smul_smul] at hscaled
  have hc1 : Real.exp (-1) * ((1 + ν) ^ 2)⁻¹ * (Real.exp 1 * (1 + ν) ^ 2) = 1 := by
    calc Real.exp (-1) * ((1 + ν) ^ 2)⁻¹ * (Real.exp 1 * (1 + ν) ^ 2)
        = (Real.exp (-1) * Real.exp 1) * (((1 + ν) ^ 2)⁻¹ * (1 + ν) ^ 2) := by ring
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, inv_mul_cancel₀ h1ν.ne',
        mul_one]
  have hc2 : Real.exp (-1) * ((1 + ν) ^ 2)⁻¹ * ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2)) =
      Real.exp (-1) * ((d : ℝ) + 2) / ε ^ 2 := by
    rw [inv_pow, div_eq_mul_inv]
    calc Real.exp (-1) * ((1 + ν) ^ 2)⁻¹ * ((1 + ν) ^ 2 * (ε ^ 2)⁻¹ * ((d : ℝ) + 2))
        = (((1 + ν) ^ 2)⁻¹ * (1 + ν) ^ 2) * (Real.exp (-1) * ((d : ℝ) + 2) * (ε ^ 2)⁻¹) := by ring
      _ = Real.exp (-1) * ((d : ℝ) + 2) * (ε ^ 2)⁻¹ := by rw [inv_mul_cancel₀ h1ν.ne', one_mul]
  rw [hc1, one_smul, hc2] at hscaled
  exact Matrix.le_iff.mpr hscaled

private lemma log_det_div_add_two_log_nonneg {d : ℕ} {M V : Matrix (Fin d) (Fin d) ℝ}
    {ν δ : ℝ} (hν : 0 < ν) (hδ : δ ∈ Set.Ioo 0 1) (hV : V.PosDef)
    (hM_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ M) :
    0 ≤ Real.log (M.det / V.det) + 2 * Real.log (1 / δ) := by
  have h1_le : 1 ≤ Real.exp 1 * (1 + ν) ^ 2 := by
    nlinarith [Real.one_le_exp zero_le_one, show 1 ≤ (1 + ν) ^ 2 by nlinarith]
  have hV_le : V ≤ (Real.exp 1 * (1 + ν) ^ 2) • V := by
    rw [Matrix.le_iff, show (Real.exp 1 * (1 + ν) ^ 2) • V - V =
      (Real.exp 1 * (1 + ν) ^ 2 - 1) • V by rw [sub_smul, one_smul]]
    exact hV.posSemidef.smul (sub_nonneg.mpr h1_le)
  have hlog1 : 0 ≤ Real.log (M.det / V.det) :=
    Real.log_nonneg ((one_le_div (det_pos_of_posDef hV)).mpr
      (det_le_det_of_posDef_le hV (hV_le.trans hM_ge)))
  have hlog2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ.1 hδ.2.le)
  linarith

private lemma bernstein_rhs_mono {d : ℕ} {M V : Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ ε σ_var ν δ : ℝ} (hc : c₁ ≤ c₂) (hε : ε < 1) (hσ : 0 ≤ σ_var)
    (hν : 0 < ν) (hδ : δ ∈ Set.Ioo 0 1) (hV : V.PosDef)
    (hM_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ M) :
    (c₁ * (1 / (1 - ε))) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ)) ≤
      (c₂ * (1 / (1 - ε))) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ)) := by
  have hfac : 0 ≤ (1 / (1 - ε)) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ)) :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hε).le) hσ)
      (log_det_div_add_two_log_nonneg hν hδ hV hM_ge)
  calc (c₁ * (1 / (1 - ε))) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ))
      = c₁ * ((1 / (1 - ε)) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ))) := by ring
    _ ≤ c₂ * ((1 / (1 - ε)) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_right hc hfac
    _ = (c₂ * (1 / (1 - ε))) * σ_var * (Real.log (M.det / V.det) + 2 * Real.log (1 / δ)) := by ring

private lemma essSup_const_mul_ennreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (g : Ω → ℝ≥0∞) :
    essSup (fun ω ↦ a * g ω) μ = a * essSup g μ := by
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ENNReal.ae_le_essSup g] with ω hω
    exact mul_le_mul_of_nonneg_left hω zero_le
  · have hinv : essSup g μ ≤ a⁻¹ * essSup (fun ω ↦ a * g ω) μ := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ENNReal.ae_le_essSup (fun ω ↦ a * g ω)] with ω hω
      calc g ω = a⁻¹ * (a * g ω) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]
        _ ≤ a⁻¹ * essSup (fun ω' ↦ a * g ω') μ := mul_le_mul_of_nonneg_left hω zero_le
    calc a * essSup g μ
        ≤ a * (a⁻¹ * essSup (fun ω ↦ a * g ω) μ) := mul_le_mul_of_nonneg_left hinv zero_le
      _ = essSup (fun ω ↦ a * g ω) μ := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]

private lemma condVarSup_const_mul {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) (c : ℝ) :
    condVarSup ℱ μ (fun k ω ↦ c * W k ω) = c ^ 2 * condVarSup ℱ μ W := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_pow two_ne_zero, zero_mul]
    refine le_antisymm (condVarSup_le_of_forall_ae_le le_rfl fun k _ ↦ ?_)
      (condVarSup_nonneg ℱ μ _)
    have hfn : (fun ω : Ω ↦ ((0 : ℝ) * W k ω) ^ 2) = 0 := by ext ω; simp
    rw [hfn, condExp_zero]
    exact Eventually.of_forall fun _ ↦ le_rfl
  · let a : ℝ≥0∞ := ENNReal.ofReal (c ^ 2)
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hc2_pos).ne'
    have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hterm : ∀ k : {k : ℕ // 1 ≤ k},
        essSup (fun ω ↦ ENNReal.ofReal
          (μ[fun ω' ↦ (c * W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω)) μ =
        a * essSup (fun ω ↦ ENNReal.ofReal
          (μ[fun ω' ↦ (W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω)) μ := fun k ↦ by
      have hpow : (fun ω' ↦ (c * W k.1 ω') ^ 2) = (c ^ 2) • fun ω' ↦ (W k.1 ω') ^ 2 := by
        ext ω'; simp [mul_pow]
      have hce := condExp_smul (c ^ 2) (fun ω' ↦ (W k.1 ω') ^ 2) (ℱ (k.1 - 1)) (μ := μ)
      have hae : (fun ω ↦ ENNReal.ofReal
            (μ[fun ω' ↦ (c * W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω)) =ᵐ[μ]
          fun ω ↦ a * ENNReal.ofReal (μ[fun ω' ↦ (W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω) := by
        rw [hpow]
        filter_upwards [hce] with ω hω
        rw [hω, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc2_pos.le]
      rw [essSup_congr_ae hae, essSup_const_mul_ennreal μ ha0 hatop]
    rw [condVarSup_def, condVarSup_def]
    simp_rw [hterm]
    rw [← ENNReal.mul_iSup, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc2_pos.le]

private lemma tiltedCondVarSup_const_mul {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) (ε c : ℝ) :
    tiltedCondVarSup ℱ μ (fun k ω ↦ c * W k ω) ε = c ^ 2 * tiltedCondVarSup ℱ μ W ε := by
  rw [tiltedCondVarSup_def, tiltedCondVarSup_def, condVarSup_const_mul]
  ring

private lemma isBoundedMartingaleProcess_const_mul {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) {c : ℝ} (hc : 0 < c) :
    IsBoundedMartingaleProcess ℱ μ X (fun k ω ↦ c * W k ω) (c * B_W) B_X := by
  rw [isBoundedMartingaleProcess_iff]
  refine ⟨mul_pos hc h.B_W_pos, h.posDef_B_X, h.stronglyMeasurable_X,
    fun k hk ↦ (h.stronglyMeasurable_W k hk).const_mul c, fun k hk ↦ ?_, fun k hk ↦ ?_,
    h.ae_vecOuter_X_le⟩
  · have hsmul : (fun ω ↦ c * W k ω) = c • W k := rfl
    rw [hsmul]
    filter_upwards [condExp_smul c (W k) (ℱ (k - 1)) (μ := μ), h.condExp_W k hk] with ω h1 h2
    simp [h1, h2]
  · filter_upwards [h.ae_abs_W_le k hk] with ω hω
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hω hc.le

private lemma stoppedValue_martingaleSum_const_mul {Ω : Type*} {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (c : ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppedValue (martingaleSum X (fun k ω' ↦ c * W k ω')) τ ω =
      c • stoppedValue (martingaleSum X W) τ ω := by
  simp only [stoppedValue, martingaleSum_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_smul c (W k ω) (X k ω)

end Helpers

/-! ### 2. Unit-scale ellipsoidal PAC-Bayesian inequalities -/

section UnitScale

/-- Unit-scale ellipsoidal PAC-Bayesian deviation inequality for stopped self-normalized
martingales: when $\sigma_{\mathrm{var},\varepsilon}^2 = 1$ and the prior ellipsoid
`ellipsoid S_π` lies inside the Bernstein MGF domain
$\{\lambda : \|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2\}$, there exists a measurable event of
probability at least $1 - e^{-u}$ on which every shifted posterior ellipsoid
`shiftedEllipsoid c S_ρ ⊆ ellipsoid S_π` centered at
$c = (1 + \alpha)^{-1} (V_\tau + \Gamma)^{-1} S_\tau$ satisfies the self-normalized trace-log-det
bound. -/
theorem pacBayes_ellipsoid_selfNormalized_unit_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ S_π : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {ε u : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hε : ε ∈ Set.Ioo 0 1) (htilted : tiltedCondVarSup ℱ μ W ε = 1)
    (hΓ : Γ.PosSemidef) (hSπ : S_π.PosDef)
    (hSπ_dom : ∀ lam ∈ ellipsoid S_π, mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2)
    (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ S_ρ : Matrix (Fin d) (Fin d) ℝ, S_ρ.PosDef → ∀ α : ℝ, 0 ≤ α →
        (stoppedValue (designCov X) τ ω + Γ).PosDef →
        shiftedEllipsoid
          ((1 + α)⁻¹ • (stoppedValue (designCov X) τ ω + Γ)⁻¹.toEuclideanLin
            (stoppedValue (martingaleSum X W) τ ω)) S_ρ ⊆ ellipsoid S_π →
        (1 + 2 * α) / (1 + α) ^ 2 *
          mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          2 * u + ((d : ℝ) + 2)⁻¹ * (stoppedValue (designCov X) τ ω * S_ρ).trace +
            Real.log (S_π.det / S_ρ.det) := by
  let π := volume[|ellipsoid S_π]
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_cond_ellipsoid hSπ
  obtain ⟨E, hE_meas, hE_prob, hE⟩ :=
    pacBayes_bernstein_stopped_event μ h hτ hτ_fin hε (measurableSet_ellipsoid S_π) hSπ_dom
      π (cond_ellipsoid_compl_eq_zero S_π) hu
  refine ⟨E, hE_meas, hE_prob, fun ω hω S_ρ hSρ α hα hVΓ hsub ↦ ?_⟩
  let V_τ := stoppedValue (designCov X) τ ω
  let S_τ := stoppedValue (martingaleSum X W) τ ω
  let c := (1 + α)⁻¹ • (V_τ + Γ)⁻¹.toEuclideanLin S_τ
  let ρ := volume[|shiftedEllipsoid c S_ρ]
  have _ : IsProbabilityMeasure ρ := isProbabilityMeasure_cond_shiftedEllipsoid c hSρ
  have hkl : klDiv ρ π ≠ ⊤ := klDiv_cond_shiftedEllipsoid_ne_top hSπ hSρ hsub
  have hquad_eq : (fun lam ↦ ⟪lam, S_τ⟫ -
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq V_τ lam / 2) =
      selfNormQuadForm S_τ V_τ := by
    ext lam
    rw [htilted, selfNormQuadForm_def]
    ring
  have hint : Integrable (fun lam ↦ ⟪lam, S_τ⟫ -
      tiltedCondVarSup ℱ μ W ε * mahalanobisSq V_τ lam / 2) ρ := by
    rw [hquad_eq]
    exact integrable_selfNormQuadForm_cond_shiftedEllipsoid S_τ c V_τ hSρ
  have hbound := (hE ω hω ρ hkl hint).2
  change ∫ lam, (⟪lam, S_τ⟫ - tiltedCondVarSup ℱ μ W ε * mahalanobisSq V_τ lam / 2) ∂ρ ≤
    (klDiv ρ π).toReal + u at hbound
  rw [hquad_eq,
    integral_selfNormQuadForm_cond_shiftedEllipsoid (posSemidef_stoppedValue_designCov X τ ω)
      hΓ hVΓ hSρ hα S_τ,
    toReal_klDiv_cond_shiftedEllipsoid hSπ hSρ hsub] at hbound
  have hinv_herm : (V_τ + Γ)⁻¹.IsHermitian := hVΓ.inv.isHermitian
  have hreg_psd : ((V_τ + Γ)⁻¹ * Γ * (V_τ + Γ)⁻¹).PosSemidef := by
    have hpsd := hΓ.mul_mul_conjTranspose_same (V_τ + Γ)⁻¹
    rwa [hinv_herm.eq] at hpsd
  have hreg_nonneg : 0 ≤ (1 + α)⁻¹ ^ 2 * mahalanobisSq ((V_τ + Γ)⁻¹ * Γ * (V_τ + Γ)⁻¹) S_τ :=
    mul_nonneg (sq_nonneg _) (mahalanobisSq_nonneg hreg_psd S_τ)
  linarith

/-- Event-localized unit-scale self-normalized vector Bernstein inequality: when
$\sigma_{\mathrm{var},\varepsilon}^2 = 1$ and the prior matrix $V \succ 0$ satisfies the burn-in
bound $((1 + \nu)^2 \varepsilon^{-2} (d + 2)) B_W^2 B_X^2 \preceq e(1 + \nu)^2 V$, there exists a
measurable event $E$ of probability at least $1 - e^{-u}$ such that on every sample path in $E$
satisfying $e(1 + \nu)^2 V \preceq V_\tau + \Gamma$,
$\frac{1 + 2\alpha}{(1 + \alpha)^2} \|S_\tau\|_{(V_\tau + \Gamma)^{-1}}^2 \le 2u +
\log(\det(V_\tau + \Gamma) / \det V)$ with $\alpha = \mathrm{bernsteinAlpha}(\nu, V_\tau + \Gamma,
V, S_\tau)$. -/
theorem selfNormalized_bernstein_unit_on_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {ε ν u : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (htilted : tiltedCondVarSup ℱ μ W ε = 1)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤
      (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ →
        let α := bernsteinAlpha ν (stoppedValue (designCov X) τ ω + Γ) V
          (stoppedValue (martingaleSum X W) τ ω)
        (1 + 2 * α) / (1 + α) ^ 2 *
          mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          2 * u + Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) := by
  let S_π : Matrix (Fin d) (Fin d) ℝ := (Real.exp (-1) * ((d : ℝ) + 2)) • V⁻¹
  have hSπ : S_π.PosDef := hV.inv.smul (by positivity)
  have hBM_le : (Real.exp (-1) * ((d : ℝ) + 2) / ε ^ 2) • (B_W ^ 2 • B_X ^ 2) ≤ V :=
    prior_burnIn_le_of_burnIn hν.1 hV_burn
  have hSπ_dom : ∀ lam ∈ ellipsoid S_π, mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2 :=
    fun _ hlam ↦ mahalanobisSq_le_sq_of_mem_ellipsoid_prior hV hε.1 hBM_le hlam
  obtain ⟨E, hE_meas, hE_prob, hE⟩ :=
    pacBayes_ellipsoid_selfNormalized_unit_event h hτ hτ_fin hε htilted hΓ hSπ hSπ_dom hu
  refine ⟨E, hE_meas, hE_prob, fun ω hω hM_ge ↦ ?_⟩
  let V_τ := stoppedValue (designCov X) τ ω
  let S_τ := stoppedValue (martingaleSum X W) τ ω
  let M := V_τ + Γ
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have hM_pos : M.PosDef := posDef_of_posDef_le (hV.smul (by positivity)) hM_ge
  obtain ⟨hSρ, _, hsub⟩ := shiftedEllipsoid_subset_ellipsoid_of_bernsteinAlpha hν.1 hV hM_ge S_τ
  have hpac := hE ω hω (((d : ℝ) + 2) • M⁻¹) hSρ (bernsteinAlpha ν M V S_τ)
    (bernsteinAlpha_nonneg ν M V S_τ) hM_pos hsub
  have htr_log := trace_add_log_det_prior_posterior_le hΓ hM_pos hV
  linarith

/-- Unit-scale self-normalized vector Bernstein inequality: under
$\sigma_{\mathrm{var},\varepsilon}^2 = 1$, the prior burn-in condition, and almost-sure covariance
excitation $e(1 + \nu)^2 V \preceq V_\tau + \Gamma$, with probability at least $1 - \delta$,
$\|S_\tau\|_{(V_\tau + \Gamma)^{-1}}^2 \le \frac{(1 + \alpha)^2}{1 + 2\alpha}
\frac{\sigma_{\mathrm{var}}^2}{1 - \varepsilon}
(\log(\det(V_\tau + \Gamma) / \det V) + 2 \log(1 / \delta))$ where
$\alpha = \mathrm{bernsteinAlpha}(\nu, V_\tau + \Gamma, V, S_\tau)$. -/
theorem selfNormalized_bernstein_unit {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (htilted : tiltedCondVarSup ℱ μ W ε = 1)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤
      (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlpha ν (stoppedValue (designCov X) τ ω + Γ) V
        (stoppedValue (martingaleSum X W) τ ω)
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  let u : ℝ := Real.log (1 / δ)
  have hu : 0 ≤ u := Real.log_nonneg (one_le_one_div hδ.1 hδ.2.le)
  have hexp_u : Real.exp (-u) = δ := by
    dsimp [u]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]
  obtain ⟨E, _, hE_prob, hE⟩ :=
    selfNormalized_bernstein_unit_on_event h hτ hτ_fin hε hν hΓ hV htilted hV_burn hu
  rw [hexp_u] at hE_prob
  refine hE_prob.trans (measureReal_mono_ae ?_)
  filter_upwards [hVτ_ge] with ω hM_ge hωE
  let M := stoppedValue (designCov X) τ ω + Γ
  let S_τ := stoppedValue (martingaleSum X W) τ ω
  let α := bernsteinAlpha ν M V S_τ
  have hbound : (1 + 2 * α) / (1 + α) ^ 2 * mahalanobisSq M⁻¹ S_τ ≤
      2 * u + Real.log (M.det / V.det) := hE ω hωE hM_ge
  have hα_nonneg : 0 ≤ α := bernsteinAlpha_nonneg ν M V S_τ
  have h1α : 0 < (1 + α) ^ 2 := by positivity
  have h12α : 0 < 1 + 2 * α := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound (div_pos h1α h12α).le
  have hcancel : (1 + α) ^ 2 / (1 + 2 * α) * ((1 + 2 * α) / (1 + α) ^ 2 * mahalanobisSq M⁻¹ S_τ) =
      mahalanobisSq M⁻¹ S_τ := by
    field_simp [h1α.ne', h12α.ne']
  have hvar : (1 / (1 - ε)) * condVarSup ℱ μ W = 1 := by
    rw [one_div, ← tiltedCondVarSup_def, htilted]
  rw [hcancel] at hmul
  calc mahalanobisSq M⁻¹ S_τ
      ≤ (1 + α) ^ 2 / (1 + 2 * α) * (2 * u + Real.log (M.det / V.det)) := hmul
    _ = ((1 + α) ^ 2 / (1 + 2 * α) * ((1 / (1 - ε)) * condVarSup ℱ μ W)) *
          (Real.log (M.det / V.det) + 2 * u) := by
        rw [hvar, mul_one, add_comm (2 * u)]
    _ = ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log (M.det / V.det) + 2 * Real.log (1 / δ)) := by
        dsimp [u]; ring

end UnitScale

/-! ### 3. Rescaled weight `bernsteinAlphaScaled` and general-scale vector Bernstein bounds -/

section GeneralScale

/-- Variance-rescaled adaptive weight factor
$\alpha = \max\!\left(\frac{\sqrt{e}(1 + \nu)\|s\|_{M^{-1} V M^{-1}}}{\nu
\sqrt{\sigma_\varepsilon^2} \sqrt{d + 2}} - 1, 0\right)$
governing ellipsoid containment at tilted variance scale $\sigma_\varepsilon^2$. -/
noncomputable def bernsteinAlphaScaled {d : ℕ} (ν σ_ε_sq : ℝ)
    (M V : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (√(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
    (ν * √σ_ε_sq * √((d : ℝ) + 2)) - 1) 0

lemma bernsteinAlphaScaled_def {d : ℕ} (ν σ_ε_sq : ℝ)
    (M V : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    bernsteinAlphaScaled ν σ_ε_sq M V s =
      max (√(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
        (ν * √σ_ε_sq * √((d : ℝ) + 2)) - 1) 0 := by rfl

/-- Nonnegativity $\alpha \ge 0$ of `bernsteinAlphaScaled`. -/
lemma bernsteinAlphaScaled_nonneg {d : ℕ} (ν σ_ε_sq : ℝ)
    (M V : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bernsteinAlphaScaled ν σ_ε_sq M V s :=
  le_max_right _ _

@[simp, grind =]
lemma bernsteinAlphaScaled_zero_right {d : ℕ} (ν σ_ε_sq : ℝ)
    (M V : Matrix (Fin d) (Fin d) ℝ) :
    bernsteinAlphaScaled ν σ_ε_sq M V 0 = 0 := by
  simp [bernsteinAlphaScaled_def]

@[simp, grind =]
lemma bernsteinAlphaScaled_one {d : ℕ} (ν : ℝ)
    (M V : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    bernsteinAlphaScaled ν 1 M V s = bernsteinAlpha ν M V s := by
  rw [bernsteinAlphaScaled_def, bernsteinAlpha_def, Real.sqrt_one, mul_one]

/-- Rescaling identity expressing `bernsteinAlphaScaled` as `bernsteinAlpha` evaluated at the
rescaled vector $(\sqrt{\sigma_\varepsilon^2})^{-1} s$. -/
lemma bernsteinAlphaScaled_eq_bernsteinAlpha_smul {d : ℕ} (ν σ_ε_sq : ℝ)
    (M V : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    bernsteinAlphaScaled ν σ_ε_sq M V s = bernsteinAlpha ν M V ((√σ_ε_sq)⁻¹ • s) := by
  rw [bernsteinAlphaScaled_def, bernsteinAlpha_def,
    mahalanobisNorm_smul_right_of_nonneg _ (inv_nonneg.mpr (Real.sqrt_nonneg σ_ε_sq))]
  congr 2
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- When $\nu > 0$ and $\sigma_\varepsilon^2 \ge 1$, the rescaled weight `bernsteinAlphaScaled` is
at most the unrescaled weight `bernsteinAlpha`. -/
lemma bernsteinAlphaScaled_le_bernsteinAlpha {d : ℕ} {ν σ_ε_sq : ℝ} (hν : 0 < ν)
    (hσ : 1 ≤ σ_ε_sq) (M V : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    bernsteinAlphaScaled ν σ_ε_sq M V s ≤ bernsteinAlpha ν M V s := by
  rw [bernsteinAlphaScaled_def, bernsteinAlpha_def]
  refine max_le_max_right 0 (sub_le_sub_right ?_ 1)
  have h1ν : 0 ≤ 1 + ν := by linarith
  have hnum : 0 ≤ √(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1ν) (mahalanobisNorm_nonneg _ _)
  have hden_pos : 0 < ν * √((d : ℝ) + 2) := by positivity
  have hsqrt_ge : 1 ≤ √σ_ε_sq := Real.one_le_sqrt.mpr hσ
  have hden_le : ν * √((d : ℝ) + 2) ≤ ν * √σ_ε_sq * √((d : ℝ) + 2) := by
    calc ν * √((d : ℝ) + 2) = 1 * (ν * √((d : ℝ) + 2)) := (one_mul _).symm
      _ ≤ √σ_ε_sq * (ν * √((d : ℝ) + 2)) := mul_le_mul_of_nonneg_right hsqrt_ge hden_pos.le
      _ = ν * √σ_ε_sq * √((d : ℝ) + 2) := by ring
  exact div_le_div_of_nonneg_left hnum hden_pos hden_le

/-- Event-localized general-scale self-normalized vector Bernstein inequality: for
$\sigma_{\mathrm{var}}^2 > 0$ and $V \succ 0$ satisfying the variance-scaled prior burn-in bound,
there exists a measurable event $E$ of probability at least $1 - \delta$ such that every sample
path in $E$ satisfying $e(1 + \nu)^2 V \preceq V_\tau + \Gamma$ obeys the self-normalized Bernstein
bound with $\alpha = \mathrm{bernsteinAlphaScaled}(\nu, \sigma_{\mathrm{var},\varepsilon}^2,
V_\tau + \Gamma, V, S_\tau)$. -/
theorem selfNormalized_vector_bernstein_on_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ →
        let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
          (stoppedValue (designCov X) τ ω + Γ) V (stoppedValue (martingaleSum X W) τ ω)
        mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
            (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
              2 * Real.log (1 / δ)) := by
  let σ_ε_sq := tiltedCondVarSup ℱ μ W ε
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hσ_ε_pos : 0 < σ_ε_sq := by
    dsimp [σ_ε_sq]
    rw [tiltedCondVarSup_def]
    exact mul_pos (inv_pos.mpr h1ε_pos) hσ
  let c : ℝ := (√σ_ε_sq)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hσ_ε_pos)
  have hc_sq : c ^ 2 = σ_ε_sq⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hσ_ε_pos.le]
  let W' : ℕ → Ω → ℝ := fun k ω ↦ c * W k ω
  let B_W' : ℝ := c * B_W
  have h' : IsBoundedMartingaleProcess ℱ μ X W' B_W' B_X :=
    isBoundedMartingaleProcess_const_mul h hc_pos
  have htilted' : tiltedCondVarSup ℱ μ W' ε = 1 := by
    dsimp [W']
    rw [tiltedCondVarSup_const_mul, hc_sq, inv_mul_cancel₀ hσ_ε_pos.ne']
  have hV_burn' : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2)) • (B_W' ^ 2 • B_X ^ 2) ≤
      (Real.exp 1 * (1 + ν) ^ 2) • V := by
    have heq : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2)) • (B_W' ^ 2 • B_X ^ 2) =
        ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) * (B_W ^ 2 / σ_ε_sq)) • B_X ^ 2 := by
      rw [smul_smul]
      congr 1
      dsimp [B_W']
      rw [mul_pow, hc_sq, div_eq_mul_inv]
      ring
    rw [heq]
    exact hV_burn
  let u : ℝ := Real.log (1 / δ)
  have hu : 0 ≤ u := Real.log_nonneg (one_le_one_div hδ.1 hδ.2.le)
  have hexp_u : Real.exp (-u) = δ := by
    dsimp [u]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]
  obtain ⟨E, hE_meas, hE_prob, hE⟩ :=
    selfNormalized_bernstein_unit_on_event h' hτ hτ_fin hε hν hΓ hV htilted' hV_burn' hu
  rw [hexp_u] at hE_prob
  refine ⟨E, hE_meas, hE_prob, fun ω hω hM_ge ↦ ?_⟩
  let M := stoppedValue (designCov X) τ ω + Γ
  let S_τ := stoppedValue (martingaleSum X W) τ ω
  let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε) M V S_τ
  have hS_scale : stoppedValue (martingaleSum X W') τ ω = c • S_τ :=
    stoppedValue_martingaleSum_const_mul X W c τ ω
  have hα_eq : bernsteinAlpha ν M V (stoppedValue (martingaleSum X W') τ ω) = α := by
    rw [hS_scale]
    exact (bernsteinAlphaScaled_eq_bernsteinAlpha_smul ν
      (tiltedCondVarSup ℱ μ W ε) M V S_τ).symm
  have hunit := hE ω hω hM_ge
  dsimp only at hunit
  rw [hα_eq, hS_scale, mahalanobisSq_smul_right, hc_sq] at hunit
  have hα_nonneg : 0 ≤ α := bernsteinAlphaScaled_nonneg ν (tiltedCondVarSup ℱ μ W ε) M V S_τ
  have h1α : 0 < (1 + α) ^ 2 := by positivity
  have h12α : 0 < 1 + 2 * α := by positivity
  have hfactor_pos : 0 < (1 + α) ^ 2 / (1 + 2 * α) * σ_ε_sq :=
    mul_pos (div_pos h1α h12α) hσ_ε_pos
  have hmul := mul_le_mul_of_nonneg_left hunit hfactor_pos.le
  have hcancel : (1 + α) ^ 2 / (1 + 2 * α) * σ_ε_sq *
      ((1 + 2 * α) / (1 + α) ^ 2 * (σ_ε_sq⁻¹ * mahalanobisSq M⁻¹ S_τ)) =
      mahalanobisSq M⁻¹ S_τ := by
    field_simp [h1α.ne', h12α.ne', hσ_ε_pos.ne']
  rw [hcancel] at hmul
  have hσ_def : σ_ε_sq = (1 / (1 - ε)) * condVarSup ℱ μ W := by
    dsimp [σ_ε_sq]
    rw [tiltedCondVarSup_def, one_div]
  calc mahalanobisSq M⁻¹ S_τ
      ≤ (1 + α) ^ 2 / (1 + 2 * α) * σ_ε_sq * (2 * u + Real.log (M.det / V.det)) := hmul
    _ = ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log (M.det / V.det) + 2 * Real.log (1 / δ)) := by
        rw [hσ_def]
        dsimp [u]
        ring

/-- Vector Bernstein inequality for self-normalized martingales: for a bounded predictable/adapted
martingale difference pair $(X, W)$ with $\sigma_{\mathrm{var}}^2 > 0$, any almost-surely finite
stopping time $\tau$, $\delta, \varepsilon, \nu \in (0, 1)$, $\Gamma \succeq 0$, and $V \succ 0$
satisfying the variance-scaled prior burn-in bound and almost-sure covariance excitation
$e(1 + \nu)^2 V \preceq V_\tau + \Gamma$, with probability at least $1 - \delta$,
$\|S_\tau\|_{(V_\tau + \Gamma)^{-1}}^2 \le \left(\frac{(1 + \alpha)^2}{1 + 2\alpha}
\frac{1}{1 - \varepsilon}\right) \sigma_{\mathrm{var}}^2
\left(\log \frac{\det(V_\tau + \Gamma)}{\det V} + 2 \log \frac{1}{\delta}\right)$
where $\alpha = \mathrm{bernsteinAlphaScaled}(\nu, \sigma_{\mathrm{var},\varepsilon}^2,
V_\tau + \Gamma, V, S_\tau)$. -/
theorem selfNormalized_vector_bernstein {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
        (stoppedValue (designCov X) τ ω + Γ) V (stoppedValue (martingaleSum X W) τ ω)
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  obtain ⟨E, _, hE_prob, hE⟩ :=
    selfNormalized_vector_bernstein_on_event h hτ hτ_fin hδ hε hν hΓ hV hσ hV_burn
  exact hE_prob.trans (measureReal_mono_ae (hVτ_ge.mono fun ω hM_ge hωE ↦ hE ω hωE hM_ge))

/-- Specialization of `selfNormalized_vector_bernstein` to $\mathbb{N}$-valued stopping times
$\tau : \Omega \to \mathbb{N}$. -/
theorem selfNormalized_vector_bernstein_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ)))
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ designCov X (τ ω) ω + Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
        (designCov X (τ ω) ω + Γ) V (martingaleSum X W (τ ω) ω)
      mahalanobisSq (designCov X (τ ω) ω + Γ)⁻¹ (martingaleSum X W (τ ω) ω) ≤
        ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((designCov X (τ ω) ω + Γ).det / V.det) + 2 * Real.log (1 / δ))} := by
  simpa only [stoppedValue_coe] using
    selfNormalized_vector_bernstein h hτ (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)
      hδ hε hν hΓ hV hσ hV_burn (by simpa only [stoppedValue_coe] using hVτ_ge)

/-- Degenerate-variance self-normalized vector Bernstein bound: when $\sigma_{\mathrm{var}}^2 = 0$,
$S_\tau = 0$ almost surely and the self-normalized inequality holds with probability at least
$1 - \delta$ for any weight $\alpha : \Omega \to \mathbb{R}$, parameter $\varepsilon$, and matrices
$\Gamma, V$. -/
theorem selfNormalized_vector_bernstein_of_condVarSup_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hδ : δ ∈ Set.Ioo 0 1) (hzero : condVarSup ℱ μ W = 0)
    (ε : ℝ) (Γ V : Matrix (Fin d) (Fin d) ℝ) (α : Ω → ℝ) :
    1 - δ ≤ μ.real {ω |
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α ω) ^ 2 / (1 + 2 * α ω) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  have hS0 : stoppedValue (martingaleSum X W) τ =ᵐ[μ] 0 :=
    stoppedValue_martingaleSum_ae_eq_zero_of_condVarSup_eq_zero X τ
      (fun _ hk ↦ h.memLp_W hk)
      ⟨condVarSup ℱ μ W, condVarSup_nonneg ℱ μ W, fun _ hk ↦ h.condExp_sq_ae_le hk⟩ hzero
  let E₀ : Set Ω := {ω | stoppedValue (martingaleSum X W) τ ω = 0}
  have hE₀_meas : MeasurableSet E₀ :=
    (stronglyMeasurable_stoppedValue_martingaleSum h.stronglyMeasurable_X
      h.stronglyMeasurable_W hτ).measurable (measurableSet_singleton 0)
  have hE₀_compl : μ E₀ᶜ = 0 := ae_iff.mp hS0
  have hE₀_prob : μ.real E₀ = 1 := by
    have hsum := measureReal_add_measureReal_compl (μ := μ) hE₀_meas
    have hc : μ.real E₀ᶜ = 0 := by simp [measureReal_def, hE₀_compl]
    rw [probReal_univ] at hsum; linarith
  have hsub : E₀ ⊆ {ω |
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α ω) ^ 2 / (1 + 2 * α ω) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := fun ω hω ↦ by
    simp only [E₀, Set.mem_ofPred_eq] at hω ⊢
    rw [hω, mahalanobisSq_zero_right, hzero, mul_zero, zero_mul]
  exact (by linarith [hδ.1] : 1 - δ ≤ 1).trans (hE₀_prob.symm.trans_le (measureReal_mono hsub))

/-- Unrescaled-weight self-normalized vector Bernstein inequality: whenever
$\sigma_{\mathrm{var},\varepsilon}^2 \ge 1$, the self-normalized vector Bernstein inequality holds
directly with the unrescaled weight $\alpha = \mathrm{bernsteinAlpha}(\nu, V_\tau + \Gamma, V,
S_\tau)$. -/
theorem selfNormalized_vector_bernstein_unrescaled_alpha {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef)
    (htilted_ge : 1 ≤ tiltedCondVarSup ℱ μ W ε)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlpha ν (stoppedValue (designCov X) τ ω + Γ) V
        (stoppedValue (martingaleSum X W) τ ω)
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  have hσ : 0 < condVarSup ℱ μ W := by
    have hpos : 0 < tiltedCondVarSup ℱ μ W ε := lt_of_lt_of_le zero_lt_one htilted_ge
    rw [tiltedCondVarSup_def] at hpos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (sub_pos.mpr hε.2))).mp hpos
  refine (selfNormalized_vector_bernstein h hτ hτ_fin hδ hε hν hΓ hV hσ hV_burn hVτ_ge).trans
    (measureReal_mono_ae ?_)
  filter_upwards [hVτ_ge] with ω hM_ge hω
  exact hω.trans (bernstein_rhs_mono (monotoneOn_div_one_add_two_mul
    (bernsteinAlphaScaled_nonneg _ _ _ _ _) (bernsteinAlpha_nonneg _ _ _ _)
    (bernsteinAlphaScaled_le_bernsteinAlpha hν.1 htilted_ge _ _ _)) hε.2 hσ.le hν.1 hδ hV hM_ge)

/-! ### 4. Simplified multiplier and ridge-regression corollaries -/

/-- Simplified quadratic-multiplier form of the self-normalized vector Bernstein inequality using
$(1 + \alpha)^2 / (1 + 2\alpha) \le 1 + \alpha^2$. -/
theorem selfNormalized_vector_bernstein_one_add_sq {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
        (stoppedValue (designCov X) τ ω + Γ) V (stoppedValue (martingaleSum X W) τ ω)
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α ^ 2) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  refine (selfNormalized_vector_bernstein h hτ hτ_fin hδ hε hν hΓ hV hσ hV_burn hVτ_ge).trans
    (measureReal_mono_ae ?_)
  filter_upwards [hVτ_ge] with ω hM_ge hω
  exact hω.trans (bernstein_rhs_mono
    (div_one_add_two_mul_le_one_add_sq (bernsteinAlphaScaled_nonneg _ _ _ _ _))
    hε.2 hσ.le hν.1 hδ hV hM_ge)

/-- Simplified linear-multiplier form of the self-normalized vector Bernstein inequality using
$(1 + \alpha)^2 / (1 + 2\alpha) \le 1 + \alpha / 2$. -/
theorem selfNormalized_vector_bernstein_one_add_half {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hΓ : Γ.PosSemidef) (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
        (stoppedValue (designCov X) τ ω + Γ) V (stoppedValue (martingaleSum X W) τ ω)
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α / 2) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  refine (selfNormalized_vector_bernstein h hτ hτ_fin hδ hε hν hΓ hV hσ hV_burn hVτ_ge).trans
    (measureReal_mono_ae ?_)
  filter_upwards [hVτ_ge] with ω hM_ge hω
  exact hω.trans (bernstein_rhs_mono
    (div_one_add_two_mul_le_one_add_half (bernsteinAlphaScaled_nonneg _ _ _ _ _))
    hε.2 hσ.le hν.1 hδ hV hM_ge)

/-- Ridge-regression specialization of the self-normalized vector Bernstein inequality: when the
regularization matrix $\Gamma$ satisfies $e(1 + \nu)^2 V \preceq \Gamma$, the empirical covariance
lower bound $e(1 + \nu)^2 V \preceq V_\tau + \Gamma$ holds deterministically for all sample paths
without any excitation condition on $V_\tau$. -/
theorem selfNormalized_vector_bernstein_ridge {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hΓ_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ Γ) :
    1 - δ ≤ μ.real {ω |
      let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
        (stoppedValue (designCov X) τ ω + Γ) V (stoppedValue (martingaleSum X W) τ ω)
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
            2 * Real.log (1 / δ))} := by
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have hΓ_pos : Γ.PosDef := posDef_of_posDef_le (hV.smul (by positivity)) hΓ_ge
  have hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ := by
    refine Eventually.of_forall fun ω ↦ hΓ_ge.trans ?_
    rw [Matrix.le_iff, add_sub_cancel_right]
    exact posSemidef_stoppedValue_designCov X τ ω
  exact selfNormalized_vector_bernstein h hτ hτ_fin hδ hε hν hΓ_pos.posSemidef hV hσ hV_burn hVτ_ge

private lemma bernsteinAlphaScaled_le_of_mahalanobisSq_inv_le {d : ℕ}
    {ν σ_ε_sq B : ℝ} (hν : 0 < ν)
    {M V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hM_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ M)
    {s : EuclideanSpace ℝ (Fin d)} (hs : mahalanobisSq M⁻¹ s ≤ B) :
    bernsteinAlphaScaled ν σ_ε_sq M V s ≤
      max (√B / (ν * √σ_ε_sq * √((d : ℝ) + 2)) - 1) 0 := by
  have h1ν : 0 < 1 + ν := by linarith
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hM_pos : M.PosDef := posDef_of_posDef_le (hV.smul (by positivity)) hM_ge
  have hM_unit : IsUnit M.det := (det_pos_of_posDef hM_pos).ne'.isUnit
  have hMinv_herm : M⁻¹.IsHermitian := hM_pos.inv.isHermitian
  have hV_le_M : V ≤ (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M := by
    rw [Matrix.le_iff] at hM_ge ⊢
    have heq : (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M - V =
        (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • (M - (Real.exp 1 * (1 + ν) ^ 2) • V) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [heq]
    exact hM_ge.smul (by positivity)
  have hconj_le : M⁻¹ * V * M⁻¹ ≤ (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M⁻¹ := by
    rw [Matrix.le_iff]
    have heq : (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M⁻¹ - M⁻¹ * V * M⁻¹ =
        M⁻¹ * ((Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M - V) * (M⁻¹)ᴴ := by
      rw [hMinv_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        M.nonsing_inv_mul hM_unit, Matrix.one_mul]
    rw [heq]
    exact (Matrix.le_iff.mp hV_le_M).mul_mul_conjTranspose_same M⁻¹
  have hsq_le : (√(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s) ^ 2 ≤ B := by
    have hquad_le := mahalanobisSq_mono hconj_le s
    rw [mahalanobisSq_smul_left] at hquad_le
    have hpsd_conj : (M⁻¹ * V * M⁻¹).PosSemidef := by
      have hpsd := hV.posSemidef.mul_mul_conjTranspose_same M⁻¹
      rwa [hMinv_herm.eq] at hpsd
    rw [mul_pow, mul_pow, Real.sq_sqrt hexp.le, sq_mahalanobisNorm hpsd_conj s]
    calc Real.exp 1 * (1 + ν) ^ 2 * mahalanobisSq (M⁻¹ * V * M⁻¹) s
        ≤ Real.exp 1 * (1 + ν) ^ 2 * ((Real.exp 1 * (1 + ν) ^ 2)⁻¹ * mahalanobisSq M⁻¹ s) :=
          mul_le_mul_of_nonneg_left hquad_le (by positivity)
      _ = mahalanobisSq M⁻¹ s := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ B := hs
  have hnorm_le : √(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s ≤ √B := by
    rw [← Real.sqrt_sq (mul_nonneg (by positivity) (mahalanobisNorm_nonneg _ _))]
    exact Real.sqrt_le_sqrt hsq_le
  rw [bernsteinAlphaScaled_def]
  exact max_le_max_right 0
    (sub_le_sub_right (div_le_div_of_nonneg_right hnorm_le (by positivity)) 1)

/-- Combined ridge-regression and sub-Gaussian self-normalized Bernstein inequality: when $W$ is
conditionally $\sigma_{\mathrm{subG}}^2$-sub-Gaussian and $e(1 + \nu)^2 V \preceq \Gamma$, a union
bound with `abbasi_yadkori_selfNormalized_bound_of_ae_ne_top` eliminates the random walk $S_\tau$
from $\alpha$ at failure probability $2\delta$, yielding a bound depending only on
$\sigma_{\mathrm{var}}^2$ in the leading term and on $\sigma_{\mathrm{subG}}$ inside the
lower-order weight $\bar{\alpha}$. -/
theorem selfNormalized_vector_bernstein_ridge_subGaussian {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W σ : ℝ} {B_X Γ V : Matrix (Fin d) (Fin d) ℝ} {τ : Ω → WithTop ℕ} {δ ε ν : ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (hσ_subG : 0 ≤ σ) (hW_subG : IsCondSubGaussian ℱ μ W σ)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hV : V.PosDef) (hσ : 0 < condVarSup ℱ μ W)
    (hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((d : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V)
    (hΓ_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ Γ) :
    1 - 2 * δ ≤ μ.real {ω |
      let M := stoppedValue (designCov X) τ ω + Γ
      let α_bar := max (σ * √(Real.log (M.det / Γ.det) + 2 * Real.log (1 / δ)) /
        (ν * √(tiltedCondVarSup ℱ μ W ε) * √((d : ℝ) + 2)) - 1) 0
      mahalanobisSq M⁻¹ (stoppedValue (martingaleSum X W) τ ω) ≤
        ((1 + α_bar) ^ 2 / (1 + 2 * α_bar) * (1 / (1 - ε))) * condVarSup ℱ μ W *
          (Real.log (M.det / V.det) + 2 * Real.log (1 / δ))} := by
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have hΓ_pos : Γ.PosDef := posDef_of_posDef_le (hV.smul (by positivity)) hΓ_ge
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁⟩ :=
    selfNormalized_vector_bernstein_on_event h hτ hτ_fin hδ hε hν hΓ_pos.posSemidef hV hσ hV_burn
  have hE₂_prob := abbasi_yadkori_selfNormalized_bound_of_ae_ne_top hσ_subG hδ.1 hδ.2.le hΓ_pos
    h.stronglyMeasurable_X hW_subG hτ hτ_fin
  refine (one_sub_two_mul_le_measureReal_inter hE₁_meas hE₁_prob hE₂_prob).trans
    (measureReal_mono fun ω ⟨hω₁, hω₂⟩ ↦ ?_)
  let M := stoppedValue (designCov X) τ ω + Γ
  have hΓ_le_M : Γ ≤ M := by
    rw [Matrix.le_iff]; dsimp [M]; rw [add_sub_cancel_right]
    exact posSemidef_stoppedValue_designCov X τ ω
  have hM_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ M := hΓ_ge.trans hΓ_le_M
  let B := σ ^ 2 * (Real.log (M.det / Γ.det) + 2 * Real.log (1 / δ))
  have hle := bernsteinAlphaScaled_le_of_mahalanobisSq_inv_le (σ_ε_sq := tiltedCondVarSup ℱ μ W ε)
    hν.1 hV hM_ge hω₂
  rw [show √B = σ * √(Real.log (M.det / Γ.det) + 2 * Real.log (1 / δ)) by
    dsimp [B]; rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_subG]] at hle
  exact (hE₁ ω hω₁ hM_ge).trans (bernstein_rhs_mono
    (monotoneOn_div_one_add_two_mul (bernsteinAlphaScaled_nonneg _ _ _ _ _) (le_max_right _ _) hle)
    hε.2 hσ.le hν.1 hδ hV hM_ge)

end GeneralScale

/-! ### 5. Concrete 2D Rademacher least-squares inhabitation witness -/

section Witness

private abbrev rademacherSpace (N : ℕ) : Type := Fin N → Bool

private noncomputable def rademacherMeasure (N : ℕ) : Measure (rademacherSpace N) :=
  ((Fintype.card (rademacherSpace N) : ℝ≥0)⁻¹ : ℝ≥0) • Measure.count

private instance isProbabilityMeasure_rademacherMeasure (N : ℕ) :
    IsProbabilityMeasure (rademacherMeasure N) where
  measure_univ := by
    have hcard : (Fintype.card (rademacherSpace N) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [rademacherMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_natCast,
      ← ENNReal.coe_mul, inv_mul_cancel₀ hcard, ENNReal.coe_one]

private lemma measureReal_singleton_rademacherMeasure (N : ℕ) (ω : rademacherSpace N) :
    (rademacherMeasure N).real {ω} = (Fintype.card (rademacherSpace N) : ℝ)⁻¹ := by
  simp [rademacherMeasure, measureReal_def]

private def prefixMap (N t : ℕ) (ω : rademacherSpace N) : rademacherSpace N :=
  fun i ↦ if (i : ℕ) < t then ω i else false

private def rademacherFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (rademacherSpace N)) where
  seq t := MeasurableSpace.comap (prefixMap N t) inferInstance
  mono' s t hst := by
    dsimp only
    have hcomp : prefixMap N s =
        (fun p (i : Fin N) ↦ if (i : ℕ) < s then p i else false) ∘ prefixMap N t := by
      ext ω i
      simp only [prefixMap, Function.comp_apply]
      by_cases his : (i : ℕ) < s
      · have hit : (i : ℕ) < t := lt_of_lt_of_le his hst
        simp [his, hit]
      · simp [his]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
  le' t := (measurable_of_finite (prefixMap N t)).comap_le

private def flipCoord {N : ℕ} (j : Fin N) : rademacherSpace N ≃ rademacherSpace N where
  toFun ω := Function.update ω j (!ω j)
  invFun ω := Function.update ω j (!ω j)
  left_inv ω := by ext i; by_cases hij : i = j <;> simp [hij]
  right_inv ω := by ext i; by_cases hij : i = j <;> simp [hij]

private noncomputable def rademacherNoise (N : ℕ) (k : ℕ) (ω : rademacherSpace N) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ N then
    if ω ⟨k - 1, by omega⟩ then 1 else -1
  else 0

private lemma stronglyMeasurable_rademacherNoise (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[rademacherFiltration N k] (rademacherNoise N k) := by
  by_cases hkN : k ≤ N
  · let j : Fin N := ⟨k - 1, by omega⟩
    let g : rademacherSpace N → ℝ := fun p ↦ if p j then 1 else -1
    have heq : rademacherNoise N k = g ∘ prefixMap N k := by
      ext ω
      have hj : (j : ℕ) < k := by dsimp [j]; omega
      simp [rademacherNoise, hk, hkN, g, prefixMap, j, hj]
    rw [heq]
    exact ((measurable_of_finite g).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  · have heq : rademacherNoise N k = fun _ ↦ 0 := by
      ext ω; simp [rademacherNoise, hk, hkN]
    rw [heq]
    exact stronglyMeasurable_const

private lemma condExp_rademacherNoise (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (rademacherMeasure N)[rademacherNoise N k |
      rademacherFiltration N (k - 1)] =ᵐ[rademacherMeasure N] 0 := by
  by_cases hkN : k ≤ N
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq ((rademacherFiltration N).le (k - 1))
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    obtain ⟨B, hB, rfl⟩ := hs
    let j : Fin N := ⟨k - 1, by omega⟩
    have hpre_inv : ∀ ω : rademacherSpace N,
        prefixMap N (k - 1) (flipCoord j ω) = prefixMap N (k - 1) ω := fun ω ↦ by
      ext i
      simp only [prefixMap, flipCoord, Equiv.coe_fn_mk]
      split_ifs with hi
      · have hij : i ≠ j := by intro h; subst h; dsimp [j] at hi; omega
        simp [hij]
      · rfl
    let F : rademacherSpace N → ℝ := (prefixMap N (k - 1) ⁻¹' B).indicator (rademacherNoise N k)
    have hnoise : ∀ u : rademacherSpace N, rademacherNoise N k u = if u j then 1 else -1 :=
      fun u ↦ by simp [rademacherNoise, hk, hkN, j]
    have hF_neg : ∀ ω, F (flipCoord j ω) = -F ω := fun ω ↦ by
      by_cases hmem : ω ∈ prefixMap N (k - 1) ⁻¹' B
      · have hmem' : flipCoord j ω ∈ prefixMap N (k - 1) ⁻¹' B := by
          simpa [Set.mem_preimage, hpre_inv ω] using hmem
        dsimp only [F]
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, hnoise, hnoise]
        change (if Function.update ω j (!ω j) j then (1 : ℝ) else -1) =
          -(if ω j then (1 : ℝ) else -1)
        rw [Function.update_self]
        cases ω j <;> norm_num
      · have hmem' : flipCoord j ω ∉ prefixMap N (k - 1) ⁻¹' B := by
          simpa [Set.mem_preimage, hpre_inv ω] using hmem
        simp [F, hmem, hmem']
    have hint_eq : ∫ ω in prefixMap N (k - 1) ⁻¹' B, rademacherNoise N k ω ∂rademacherMeasure N =
        (Fintype.card (rademacherSpace N) : ℝ)⁻¹ * ∑ ω : rademacherSpace N, F ω := by
      rw [← integral_indicator ((rademacherFiltration N).le (k - 1) _ ⟨B, hB, rfl⟩),
        integral_fintype (Integrable.of_finite (f := F))]
      simp_rw [measureReal_singleton_rademacherMeasure, smul_eq_mul, ← Finset.mul_sum]
    have hsum_zero : ∑ ω : rademacherSpace N, F ω = 0 := by
      have hcomp := Equiv.sum_comp (flipCoord j) F
      simp_rw [hF_neg, Finset.sum_neg_distrib] at hcomp
      linarith
    simp [hint_eq, hsum_zero]
  · have heq : rademacherNoise N k = 0 := by ext ω; simp [rademacherNoise, hk, hkN]
    rw [heq, condExp_zero]

private lemma abs_rademacherNoise_le_one (N k : ℕ) (ω : rademacherSpace N) :
    |rademacherNoise N k ω| ≤ 1 := by
  dsimp [rademacherNoise]
  split_ifs <;> norm_num

private lemma condVarSup_rademacherNoise {N : ℕ} (hN : 1 ≤ N) :
    condVarSup (rademacherFiltration N) (rademacherMeasure N) (rademacherNoise N) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using condVarSup_le_sq_of_ae_abs_le (ℱ := rademacherFiltration N)
      (μ := rademacherMeasure N) zero_le_one
      (fun k _ ↦ Eventually.of_forall (abs_rademacherNoise_le_one N k))
  · have hle := condExp_sq_ae_le_condVarSup_of_ae_abs_le (ℱ := rademacherFiltration N)
      (μ := rademacherMeasure N) (W := rademacherNoise N) zero_le_one
      (fun k _ ↦ Eventually.of_forall (abs_rademacherNoise_le_one N k)) 1 le_rfl
    have hsq1 : (fun ω ↦ (rademacherNoise N 1 ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp only [rademacherNoise, le_rfl, hN, and_self, dite_true]
      split_ifs <;> norm_num
    rw [hsq1, Nat.sub_self, condExp_const ((rademacherFiltration N).le 0)] at hle
    exact hle.exists.choose_spec

private noncomputable def alternatingCovariates (N : ℕ) (k : ℕ) (_ : rademacherSpace N) :
    EuclideanSpace ℝ (Fin 2) :=
  if 1 ≤ k ∧ k ≤ N then
    if Even k then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  else 0

private lemma vecOuter_single_le_one (i : Fin 2) :
    vecOuter (EuclideanSpace.single i (1 : ℝ)) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  rw [one_pow, Matrix.le_iff]
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) - vecOuter (EuclideanSpace.single i 1) =
      Matrix.diagonal (fun l : Fin 2 ↦ if l = i then 0 else 1) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      by_cases hri : r = i <;> simp [vecOuter_apply, EuclideanSpace.single, hri]
    · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc,
        vecOuter_apply]
      by_cases hri : r = i
      · subst hri; simp [EuclideanSpace.single, Ne.symm hrc]
      · simp [EuclideanSpace.single, hri]
  rw [heq]
  exact PosSemidef.diagonal fun l ↦ by split_ifs <;> norm_num

private lemma vecOuter_alternatingCovariates_le_one (N k : ℕ) (ω : rademacherSpace N) :
    vecOuter (alternatingCovariates N k ω) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  dsimp [alternatingCovariates]
  split_ifs with h1 h2
  · exact vecOuter_single_le_one 0
  · exact vecOuter_single_le_one 1
  · rw [vecOuter_zero, one_pow]
    exact Matrix.le_iff.mpr (by simpa using PosDef.one.posSemidef)

private lemma vecOuter_single_add_single_fin2 :
    vecOuter (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      vecOuter (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [vecOuter_apply, EuclideanSpace.single]

private lemma designCov_alternatingCovariates_two_mul {N m : ℕ} (hm : 2 * m ≤ N)
    (ω : rademacherSpace N) :
    designCov (alternatingCovariates N) (2 * m) ω =
      (m : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, designCov_succ, designCov_succ, ih (by omega)]
    have hodd : alternatingCovariates N (2 * m + 1) ω = EuclideanSpace.single 1 1 := by
      have h1 : 1 ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ N := ⟨by omega, by omega⟩
      have hnot_even : ¬Even (2 * m + 1) := by simp
      simp [alternatingCovariates, h1, hnot_even]
    have heven : alternatingCovariates N (2 * m + 1 + 1) ω = EuclideanSpace.single 0 1 := by
      have h1 : 1 ≤ 2 * m + 1 + 1 ∧ 2 * m + 1 + 1 ≤ N := ⟨by omega, by omega⟩
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp [alternatingCovariates, h1, hev]
    rw [hodd, heven, add_assoc, add_comm (vecOuter (EuclideanSpace.single 1 1)),
      vecOuter_single_add_single_fin2, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Concrete two-dimensional ($d = 2$) ordinary-least-squares ($\Gamma = 0$) Rademacher martingale
regression model simultaneously satisfying all hypotheses of `selfNormalized_vector_bernstein` and
`selfNormalized_vector_bernstein_unrescaled_alpha` with strictly positive conditional variance
$\sigma_{\mathrm{var}}^2 = 1$. -/
theorem exists_intended_domain_bernstein_witness :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (W : ℕ → Ω → ℝ)
      (B_W δ ε ν : ℝ) (B_X V : Matrix (Fin 2) (Fin 2) ℝ) (τ : Ω → WithTop ℕ),
      IsBoundedMartingaleProcess ℱ μ X W B_W B_X ∧
      IsStoppingTime ℱ τ ∧
      (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧
      δ ∈ Set.Ioo 0 1 ∧
      ε ∈ Set.Ioo 0 1 ∧
      ν ∈ Set.Ioo 0 1 ∧
      V.PosDef ∧
      condVarSup ℱ μ W = 1 ∧
      1 ≤ tiltedCondVarSup ℱ μ W ε ∧
      ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((2 : ℝ) + 2) *
        (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤
        (Real.exp 1 * (1 + ν) ^ 2) • V ∧
      (∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤
        stoppedValue (designCov X) τ ω + (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      1 - δ ≤ μ.real {ω |
        let α := bernsteinAlphaScaled ν (tiltedCondVarSup ℱ μ W ε)
          (stoppedValue (designCov X) τ ω) V (stoppedValue (martingaleSum X W) τ ω)
        mahalanobisSq (stoppedValue (designCov X) τ ω)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
            (Real.log ((stoppedValue (designCov X) τ ω).det / V.det) +
              2 * Real.log (1 / δ))} ∧
      1 - δ ≤ μ.real {ω |
        let α := bernsteinAlpha ν
          (stoppedValue (designCov X) τ ω) V (stoppedValue (martingaleSum X W) τ ω)
        mahalanobisSq (stoppedValue (designCov X) τ ω)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          ((1 + α) ^ 2 / (1 + 2 * α) * (1 / (1 - ε))) * condVarSup ℱ μ W *
            (Real.log ((stoppedValue (designCov X) τ ω).det / V.det) +
              2 * Real.log (1 / δ))} := by
  let N : ℕ := 2000
  let μ := rademacherMeasure N
  let ℱ := rademacherFiltration N
  let X := alternatingCovariates N
  let W := rademacherNoise N
  let B_W : ℝ := 1
  let B_X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let δ : ℝ := 4⁻¹
  let ε : ℝ := 2⁻¹
  let ν : ℝ := 2⁻¹
  let V : Matrix (Fin 2) (Fin 2) ℝ := (8 * Real.exp (-1)) • 1
  let τ : rademacherSpace N → WithTop ℕ := fun _ ↦ (N : WithTop ℕ)
  have hproc : IsBoundedMartingaleProcess ℱ μ X W B_W B_X := by
    rw [isBoundedMartingaleProcess_iff]
    refine ⟨zero_lt_one, PosDef.one, fun _ _ ↦ stronglyMeasurable_const,
      fun _ hk ↦ stronglyMeasurable_rademacherNoise N hk,
      fun _ hk ↦ condExp_rademacherNoise N hk,
      fun k _ ↦ Eventually.of_forall (abs_rademacherNoise_le_one N k),
      fun k _ ↦ Eventually.of_forall (vecOuter_alternatingCovariates_le_one N k)⟩
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ N
  have hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := Eventually.of_forall fun _ ↦ WithTop.coe_ne_top
  have hδ : δ ∈ Set.Ioo 0 1 := by dsimp [δ]; constructor <;> norm_num
  have hε : ε ∈ Set.Ioo 0 1 := by dsimp [ε]; constructor <;> norm_num
  have hν : ν ∈ Set.Ioo 0 1 := by dsimp [ν]; constructor <;> norm_num
  have hV : V.PosDef := PosDef.one.smul (by positivity)
  have hσ_eq : condVarSup ℱ μ W = 1 := condVarSup_rademacherNoise (by decide : 1 ≤ 2000)
  have htilted_eq : tiltedCondVarSup ℱ μ W ε = 2 := by
    rw [tiltedCondVarSup_def, hσ_eq]
    dsimp [ε]
    norm_num
  have htilted_ge : 1 ≤ tiltedCondVarSup ℱ μ W ε := by linarith
  have hmid_eq : (Real.exp 1 * (1 + ν) ^ 2) • V = (18 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [V, ν]
    rw [smul_smul]
    congr 1
    calc Real.exp 1 * (1 + 2⁻¹) ^ 2 * (8 * Real.exp (-1))
        = (Real.exp 1 * Real.exp (-1)) * ((1 + 2⁻¹) ^ 2 * 8) := by ring
      _ = 18 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num
  have hV_burn : ((1 + ν) ^ 2 * ε⁻¹ ^ 2 * ((2 : ℝ) + 2) *
      (B_W ^ 2 / tiltedCondVarSup ℱ μ W ε)) • B_X ^ 2 ≤ (Real.exp 1 * (1 + ν) ^ 2) • V := by
    rw [htilted_eq, hmid_eq]
    dsimp [ν, ε, B_W, B_X]
    have hnum : (1 + (2⁻¹ : ℝ)) ^ 2 * (2⁻¹ : ℝ)⁻¹ ^ 2 * ((2 : ℝ) + 2) * ((1 : ℝ) ^ 2 / 2) = 18 :=
      by norm_num
    rw [hnum, one_pow]
  have hVτ_ge : ∀ᵐ ω ∂μ, (Real.exp 1 * (1 + ν) ^ 2) • V ≤
      stoppedValue (designCov X) τ ω + (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hcov : stoppedValue (designCov X) τ ω =
        (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      change designCov (alternatingCovariates 2000) 2000 ω =
        (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      exact designCov_alternatingCovariates_two_mul (N := 2000) (m := 1000) le_rfl ω
    rw [hmid_eq, hcov, add_zero, Matrix.le_iff, ← sub_smul]
    exact PosDef.one.posSemidef.smul (by norm_num)
  have hσ_pos : 0 < condVarSup ℱ μ W := by linarith
  have hbern_scaled := selfNormalized_vector_bernstein hproc hτ hτ_fin hδ hε hν
    PosSemidef.zero hV hσ_pos hV_burn hVτ_ge
  have hbern_unrescaled := selfNormalized_vector_bernstein_unrescaled_alpha hproc hτ hτ_fin
    hδ hε hν PosSemidef.zero hV htilted_ge hV_burn hVτ_ge
  simp only [add_zero] at hbern_scaled hbern_unrescaled
  exact ⟨rademacherSpace N, inferInstance, μ, inferInstance, ℱ, X, W, B_W, δ, ε, ν, B_X, V, τ,
    hproc, hτ, hτ_fin, hδ, hε, hν, hV, hσ_eq, htilted_ge, hV_burn, hVτ_ge,
    hbern_scaled, hbern_unrescaled⟩

end Witness

end Papers.arxiv_2412_20949
