module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Ram Iyer, A. Alexandre
   Trindade, "On the use of the M-quantiles for outlier detection in multivariate data",
   arXiv:2401.01628, https://arxiv.org/abs/2401.01628. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01628.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singular Kernel Integrals and Derivatives of the K-Function

Formalization of Remark 3.1 and Lemmas 3.2–3.4 of Sajal Chakroborty, Ram Iyer, and A. Alexandre
Trindade, *On the use of the M-quantiles for outlier detection in multivariate data*
(`arXiv:2401.01628`), together with Laplacian formulas for `f_μ` and `G_k`.

## Main declarations

- `Papers.arxiv_2401_01628.integrable_singularKernel`,
  `Papers.arxiv_2401_01628.setIntegral_ball_singularKernel_le`,
  `Papers.arxiv_2401_01628.setIntegral_ball_singularKernel_sub_le` (Lemma 3.2).
- `Papers.arxiv_2401_01628.hasFDerivAt_kFunction`, `Papers.arxiv_2401_01628.fderiv_kFunction`,
  `Papers.arxiv_2401_01628.gradient_kFunction`,
  `Papers.arxiv_2401_01628.hessianOpKFunction`,
  `Papers.arxiv_2401_01628.hasFDerivAt_fderiv_kFunction`,
  `Papers.arxiv_2401_01628.laplacian_kFunction` (Remark 3.1 & Laplacian).
- `Papers.arxiv_2401_01628.hasFDerivAt_singularKernelIntegral`,
  `Papers.arxiv_2401_01628.fderiv_singularKernelIntegral`,
  `Papers.arxiv_2401_01628.gradient_singularKernelIntegral`,
  `Papers.arxiv_2401_01628.hessianOpSingularKernel`,
  `Papers.arxiv_2401_01628.hasFDerivAt_fderiv_singularKernelIntegral`,
  `Papers.arxiv_2401_01628.laplacian_singularKernelIntegral` (Lemmas 3.3–3.4 & Laplacian).

## Source correspondence

- `Main.tex` (`arXiv:2401.01628`), Section 3 (Remark 3.1,
  Lemmas 3.2–3.4 / `\label{Lemma 1}`–`\label{Lemma 3}`, `\ref{eq: F(s)}`,
  `\ref{eqn: Jacobian of F(s)}`), and Section 5 (`\ref{eqn: Proof 2.1}`–`\ref{eqn: Proof 2.6}`).
-/

public section

namespace Papers.arxiv_2401_01628

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology InnerProductSpace BigOperators Laplacian Gradient

/-! ### Auxiliary Norm-Power & Cutoff Helpers -/

private noncomputable def innerBilinL {d : ℕ} :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) where
  toFun := innerSL ℝ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := (innerSL ℝ).continuous

private theorem inv_norm_pow_eq_norm_rpow {E : Type*} [SeminormedAddCommGroup E]
    (x : E) (k : ℕ) : (‖x‖ ^ k)⁻¹ = ‖x‖ ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]

private theorem rpow_neg_sub_two_eq_inv_pow {E : Type*} [SeminormedAddCommGroup E]
    (x : E) (k : ℕ) : ‖x‖ ^ (-(k : ℝ) - 2) = (‖x‖ ^ (k + 2))⁻¹ := by
  rw [show -(k : ℝ) - 2 = -((k + 2 : ℕ) : ℝ) by push_cast; ring, inv_norm_pow_eq_norm_rpow]

private theorem inv_norm_pow_mul_norm {E : Type*} [NormedAddCommGroup E]
    {x : E} (hx : x ≠ 0) (k : ℕ) : (‖x‖ ^ (k + 1))⁻¹ * ‖x‖ = (‖x‖ ^ k)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

private theorem ae_ne_point {d : ℕ} (hd : 1 ≤ d) (s : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d), s ≠ x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with x hx hsx
  exact hx (Set.mem_singleton_iff.mpr hsx.symm)

private noncomputable def smoothCutoffPhi (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

private theorem contDiff_smoothCutoffPhi : ContDiff ℝ 1 smoothCutoffPhi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem exists_deriv_smoothCutoffPhi_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv smoothCutoffPhi t| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv smoothCutoffPhi)
    (contDiff_smoothCutoffPhi.continuous_deriv le_rfl).continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hev : smoothCutoffPhi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht0] with u hu
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact (Real.norm_eq_abs _ ▸ hC₀ t ⟨ht0, ht1⟩).trans (le_max_left _ _)
    · have hev : smoothCutoffPhi =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds ht1] with u hu
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

private noncomputable def radialCutoff {d : ℕ} (R : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothCutoffPhi (‖z‖ ^ 2 / R ^ 2)

private noncomputable def radialCutoffFDeriv {d : ℕ} (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (deriv smoothCutoffPhi (‖z‖ ^ 2 / R ^ 2) * (2 / R ^ 2)) • innerSL ℝ z

private theorem radialCutoff_eq_zero_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ R / 2) : radialCutoff R z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : ‖z‖ ^ 2 ≤ (R / 2) ^ 2 := by gcongr
  have hdiv : ‖z‖ ^ 2 / R ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (sq_pos_of_pos hR)]; linarith
  linarith

private theorem radialCutoff_eq_one_of_le_norm {d : ℕ} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : R ≤ ‖z‖) : radialCutoff R z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : R ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
  have hdiv : 1 ≤ ‖z‖ ^ 2 / R ^ 2 := (one_le_div (sq_pos_of_pos hR)).mpr hsq
  linarith

private theorem radialCutoff_nonneg {d : ℕ} (R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialCutoff R z :=
  Real.smoothTransition.nonneg _

private theorem radialCutoff_le_one {d : ℕ} (R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    radialCutoff R z ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem radialCutoffFDeriv_eq_zero_of_norm_lt {d : ℕ} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ < R / 2) : radialCutoffFDeriv R z = 0 := by
  have hev : smoothCutoffPhi =ᶠ[𝓝 (‖z‖ ^ 2 / R ^ 2)] fun _ ↦ (0 : ℝ) := by
    have hlt : ‖z‖ ^ 2 / R ^ 2 < 1 / 4 := by
      have hsq : ‖z‖ ^ 2 < (R / 2) ^ 2 := by gcongr
      rw [div_lt_iff₀ (sq_pos_of_pos hR)]; linarith
    filter_upwards [gt_mem_nhds hlt] with u hu
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [radialCutoffFDeriv, hev.deriv_eq]

private theorem radialCutoffFDeriv_eq_zero_of_le_norm {d : ℕ} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : R ≤ ‖z‖) : radialCutoffFDeriv R z = 0 := by
  have hev : smoothCutoffPhi =ᶠ[𝓝 (‖z‖ ^ 2 / R ^ 2)] fun _ ↦ (1 : ℝ) := by
    have hgt : 1 / 2 < ‖z‖ ^ 2 / R ^ 2 := by
      have hsq : R ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
      rw [lt_div_iff₀ (sq_pos_of_pos hR)]; nlinarith [sq_pos_of_pos hR]
    filter_upwards [lt_mem_nhds hgt] with u hu
    exact Real.smoothTransition.one_of_one_le (by linarith)
  simp [radialCutoffFDeriv, hev.deriv_eq]

private theorem hasFDerivAt_radialCutoff_sub {d : ℕ} (R : ℝ) (s x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ radialCutoff R (y - x)) (radialCutoffFDeriv R (s - x)) s := by
  have hφ : DifferentiableAt ℝ smoothCutoffPhi (‖s - x‖ ^ 2 / R ^ 2) :=
    (contDiff_smoothCutoffPhi.differentiable one_ne_zero) _
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (s - x)) s := by
    convert (hasStrictFDerivAt_norm_sq (s - x)).hasFDerivAt.comp s
      ((hasFDerivAt_id s).sub_const x) using 1
    · funext y; rfl
    · ext v; simp [ContinuousLinearMap.comp_id]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2 / R ^ 2)
      (((2 : ℝ) / R ^ 2) • innerSL ℝ (s - x)) s := by
    convert h1.mul_const (R ^ 2)⁻¹ using 1
    · funext y; exact div_eq_mul_inv _ _
    · ext v; simp [div_eq_inv_mul]; ring
  convert hφ.hasDerivAt.comp_hasFDerivAt s hsq using 1
  · funext y; simp [radialCutoff, div_eq_mul_inv]
  · ext v; dsimp [radialCutoffFDeriv]; simp; ring

private theorem norm_radialCutoffFDeriv_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {Cφ : ℝ} (hCφ0 : 0 ≤ Cφ) (hCφ : ∀ t : ℝ, |deriv smoothCutoffPhi t| ≤ Cφ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖radialCutoffFDeriv R z‖ ≤ if R / 2 ≤ ‖z‖ then 2 * Cφ * ‖z‖⁻¹ else 0 := by
  split_ifs with hz
  · rcases lt_or_ge ‖z‖ R with hzR | hzR
    · have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
      have h1 : ‖radialCutoffFDeriv R z‖ ≤ Cφ * (2 / R ^ 2) * ‖z‖ := by
        rw [radialCutoffFDeriv, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos two_pos (sq_pos_of_pos hR))]
        gcongr
        · exact hCφ _
        · exact (innerSL_apply_norm ℝ z).le
      have hdiv1 : ‖z‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr (by gcongr)
      calc ‖radialCutoffFDeriv R z‖ ≤ Cφ * (2 / R ^ 2) * ‖z‖ := h1
        _ = 2 * Cφ * (‖z‖ ^ 2 / R ^ 2) * ‖z‖⁻¹ := by field_simp [hzpos.ne', hR.ne']
        _ ≤ 2 * Cφ * 1 * ‖z‖⁻¹ := by gcongr
        _ = 2 * Cφ * ‖z‖⁻¹ := by ring
    · rw [radialCutoffFDeriv_eq_zero_of_le_norm hR hzR, norm_zero]; positivity
  · push Not at hz; rw [radialCutoffFDeriv_eq_zero_of_norm_lt hR hz, norm_zero]

/-! ### Lemma 3.2: Integrability and Ball Bounds for Singular Kernels -/

/-- **Lemma 3.2**: For an essentially bounded probability density `ρ` on `ℝ^d`
(`d ≥ 1`) and every integer `0 ≤ k ≤ d - 1`, the singular kernel `x ↦ ‖s - x‖⁻ᵏ ρ(x)` is
Lebesgue-integrable on `ℝ^d` for every `s ∈ ℝ^d`. -/
theorem integrable_singularKernel {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 1) (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ (‖s - x‖ ^ k)⁻¹ * ρ x) volume := by
  obtain ⟨M, _, hρM⟩ := hρ.bdd
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖s - x‖ ^ k)⁻¹ * ρ x) volume :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const k).inv.aestronglyMeasurable.mul
      hρ.aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (ball s 1)]
  refine IntegrableOn.union ?_ ?_
  · have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -(k : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      have hkd : (k : ℝ) ≤ (d : ℝ) - 1 := by exact_mod_cast (by omega : (k : ℤ) ≤ (d : ℤ) - 1)
      linarith
    refine ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hdim s (R := 1)).const_mul
      M).mono' hmeas.restrict (ae_restrict_of_ae ?_)
    filter_upwards [hρ.nonneg, hρM] with x hx0 hxM
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
      abs_of_nonneg hx0, inv_norm_pow_eq_norm_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hxM (Real.rpow_nonneg (norm_nonneg (s - x)) _)
  · refine hρ.integrable.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_of_ae hρ.nonneg,
      ae_restrict_of_forall_mem measurableSet_ball.compl fun x hx ↦ hx] with x hx0 hx
    rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
      abs_of_nonneg hx0]
    exact mul_le_of_le_one_left hx0 (inv_le_one_of_one_le₀ (one_le_pow₀ hx))

/-- Uniform ball integral bound for the singular kernel `x ↦ ‖s - x‖⁻ᵏ ρ(x)` over `ball s R`. -/
theorem setIntegral_ball_singularKernel_le {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 1) {M : ℝ} (hM : ∀ᵐ x, ρ x ≤ M)
    {R : ℝ} (hR : 0 ≤ R) (s : EuclideanSpace ℝ (Fin d)) :
    ‖∫ x in ball s R, (‖s - x‖ ^ k)⁻¹ * ρ x‖ ≤
      max M 0 * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) - (k : ℝ)) / ((d : ℝ) - (k : ℝ)))) := by
  have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -(k : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    have hkd : (k : ℝ) ≤ (d : ℝ) - 1 := by exact_mod_cast (by omega : (k : ℤ) ≤ (d : ℤ) - 1)
    linarith
  have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ max M 0 * ‖s - x‖ ^ (-(k : ℝ)))
      (ball s R) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hdim s (R := R)).const_mul (max M 0)
  calc ‖∫ x in ball s R, (‖s - x‖ ^ k)⁻¹ * ρ x‖
      ≤ ∫ x in ball s R, max M 0 * ‖s - x‖ ^ (-(k : ℝ)) := by
        refine norm_integral_le_of_norm_le hdom (ae_restrict_of_ae ?_)
        filter_upwards [hρ.nonneg, hM] with x hx0 hxM
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
          abs_of_nonneg hx0, inv_norm_pow_eq_norm_rpow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hxM.trans (le_max_left _ _))
          (Real.rpow_nonneg (norm_nonneg (s - x)) _)
    _ = max M 0 * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (R ^ ((d : ℝ) - (k : ℝ)) / ((d : ℝ) - (k : ℝ)))) := by
        rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball (mu := volume) hdim hR s,
          finrank_euclideanSpace_fin]; ring_nf

/-- Uniform ball integral bound for `x ↦ ‖s - x‖⁻ᵏ ρ(x)` over `ball s₀ R` when
`s ∈ closedBall s₀ R`. -/
theorem setIntegral_ball_singularKernel_sub_le {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 1) {M : ℝ} (hM : ∀ᵐ x, ρ x ≤ M)
    {R : ℝ} (hR : 0 ≤ R) {s₀ s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ closedBall s₀ R) :
    ‖∫ x in ball s₀ R, (‖s - x‖ ^ k)⁻¹ * ρ x‖ ≤
      max M 0 * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((2 * R) ^ ((d : ℝ) - (k : ℝ)) / ((d : ℝ) - (k : ℝ)))) := by
  have hsub : ball s₀ R ⊆ ball s (2 * R) := fun x hx ↦ by
    rw [mem_ball] at hx ⊢; rw [mem_closedBall, dist_comm] at hs; linarith [dist_triangle x s₀ s]
  have hnonneg : ∀ᵐ x, 0 ≤ (‖s - x‖ ^ k)⁻¹ * ρ x := by
    filter_upwards [hρ.nonneg] with x hx0
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) hx0
  calc ‖∫ x in ball s₀ R, (‖s - x‖ ^ k)⁻¹ * ρ x‖
      ≤ ∫ x in ball s₀ R, (‖s - x‖ ^ k)⁻¹ * ρ x := by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hnonneg))]
    _ ≤ ∫ x in ball s (2 * R), (‖s - x‖ ^ k)⁻¹ * ρ x :=
        setIntegral_mono_set (integrable_singularKernel hd hρ hk s).integrableOn
          (ae_restrict_of_ae hnonneg) hsub.eventuallySubset
    _ = ‖∫ x in ball s (2 * R), (‖s - x‖ ^ k)⁻¹ * ρ x‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hnonneg))]
    _ ≤ _ := setIntegral_ball_singularKernel_le hd hρ hk hM (by positivity) s

/-! ### Generic Smoothed Parametric Integral Differentiation -/

private theorem tendsto_rpow_div_const_atTop {A c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ A * ((((n : ℝ) + 1)⁻¹) ^ c / c)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ c) atTop (𝓝 ((0 : ℝ) ^ c)) :=
    (Real.continuousAt_rpow_const (0 : ℝ) c (Or.inr hc.le)).tendsto.comp hr
  rw [Real.zero_rpow hc.ne'] at h1; simpa using (h1.div_const c).const_mul A

private theorem hasFDerivAt_integral_singular {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ d - 1)
    {C_g C_g' : ℝ} (hCg : 0 ≤ C_g) (hCg' : 0 ≤ C_g')
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F)
    (g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] F))
    (h_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (h'_meas : ∀ s, AEStronglyMeasurable (g' s) volume)
    (h_diff : ∀ s x, s ≠ x → HasFDerivAt (fun y ↦ g y x) (g' s x) s)
    (h_bound_g : ∀ s x, 0 ≤ ρ x → s ≠ x → ‖g s x‖ ≤ C_g * (‖s - x‖ ^ (m - 1))⁻¹ * ρ x)
    (h_bound_g' : ∀ s x, 0 ≤ ρ x → s ≠ x → ‖g' s x‖ ≤ C_g' * (‖s - x‖ ^ m)⁻¹ * ρ x)
    (s₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun s ↦ ∫ x, g s x) (∫ x, g' s₀ x) s₀ := by
  obtain ⟨M, _, hρM⟩ := hρ.bdd
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_deriv_smoothCutoffPhi_bound
  have hm_sub : m - 1 ≤ d - 1 := by omega
  have hint_g : ∀ s, Integrable (g s) volume := fun s ↦
    ((integrable_singularKernel hd hρ hm_sub s).const_mul C_g).mono' (h_meas s) (by
      filter_upwards [ae_ne_point hd s, hρ.nonneg] with x hsx hx0
      simpa [mul_assoc] using h_bound_g s x hx0 hsx)
  have hint_g' : ∀ s, Integrable (g' s) volume := fun s ↦
    ((integrable_singularKernel hd hρ hm s).const_mul C_g').mono' (h'_meas s) (by
      filter_upwards [ae_ne_point hd s, hρ.nonneg] with x hsx hx0
      simpa [mul_assoc] using h_bound_g' s x hx0 hsx)
  let R : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by dsimp [R]; positivity
  let gR : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F :=
    fun n s x ↦ radialCutoff (R n) (s - x) • g s x
  let g'R : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] F) := fun n s x ↦
    radialCutoff (R n) (s - x) • g' s x + (radialCutoffFDeriv (R n) (s - x)).smulRight (g s x)
  have hc_sub : ∀ s : EuclideanSpace ℝ (Fin d), Continuous (fun x ↦ s - x) :=
    fun _ ↦ continuous_const.sub continuous_id
  have hmeas_cut : ∀ n s, AEStronglyMeasurable (fun x ↦ radialCutoff (R n) (s - x)) volume :=
    fun n s ↦ (contDiff_smoothCutoffPhi.continuous.comp
      (((hc_sub s).norm.pow 2).div_const _)).aestronglyMeasurable
  have hmeas_cutD : ∀ n s,
      AEStronglyMeasurable (fun x ↦ radialCutoffFDeriv (R n) (s - x)) volume := fun n s ↦
    ((((contDiff_smoothCutoffPhi.continuous_deriv le_rfl).comp
      (((hc_sub s).norm.pow 2).div_const _)).mul continuous_const).smul
      ((innerSL ℝ).continuous.comp (hc_sub s))).aestronglyMeasurable
  have hmeas_gR : ∀ n s, AEStronglyMeasurable (gR n s) volume :=
    fun n s ↦ (hmeas_cut n s).smul (h_meas s)
  have hmeas_g'R : ∀ n s, AEStronglyMeasurable (g'R n s) volume := fun n s ↦
    ((hmeas_cut n s).smul (h'_meas s)).add
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        F).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable₂
        (hmeas_cutD n s) (h_meas s))
  have hint_gR : ∀ n s, Integrable (gR n s) volume := fun n s ↦
    (hint_g s).norm.mono' (hmeas_gR n s) (ae_of_all _ fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _))
  have h_pt_bound : ∀ n s x, 0 ≤ ρ x → ‖g'R n s x‖ ≤ if ‖s - x‖ < R n / 2 then 0
      else (C_g' + 2 * C_g * Cφ) * (‖s - x‖ ^ m)⁻¹ * ρ x := fun n s x hx0 ↦ by
    have hRn := hR_pos n
    split_ifs with hlt
    · simp [g'R, radialCutoff_eq_zero_of_norm_le hRn hlt.le,
        radialCutoffFDeriv_eq_zero_of_norm_lt hRn hlt]
    · push Not at hlt
      have hsx : s ≠ x := fun h ↦ by simp [h] at hlt; linarith
      have hpow : (‖s - x‖ ^ (m - 1))⁻¹ * ‖s - x‖⁻¹ = (‖s - x‖ ^ m)⁻¹ := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_inv]
      have hcut : ‖radialCutoffFDeriv (R n) (s - x)‖ ≤ 2 * Cφ * ‖s - x‖⁻¹ := by
        simpa [hlt] using norm_radialCutoffFDeriv_le hRn hCφ0 hCφ (s - x)
      calc ‖g'R n s x‖ ≤ ‖radialCutoff (R n) (s - x) • g' s x‖ +
              ‖(radialCutoffFDeriv (R n) (s - x)).smulRight (g s x)‖ := norm_add_le _ _
        _ ≤ 1 * (C_g' * (‖s - x‖ ^ m)⁻¹ * ρ x) +
            (2 * Cφ * ‖s - x‖⁻¹) * (C_g * (‖s - x‖ ^ (m - 1))⁻¹ * ρ x) := by
              refine add_le_add ?_ ?_
              · rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg _ _)]
                exact mul_le_mul (radialCutoff_le_one _ _) (h_bound_g' s x hx0 hsx)
                  (norm_nonneg _) zero_le_one
              · rw [ContinuousLinearMap.norm_smulRight_apply]
                exact mul_le_mul hcut (h_bound_g s x hx0 hsx) (norm_nonneg _) (by positivity)
        _ = (C_g' + 2 * C_g * Cφ) * (‖s - x‖ ^ m)⁻¹ * ρ x := by rw [← hpow]; ring
  have h_deriv_R : ∀ (n : ℕ), ∀ s₁ ∈ ball s₀ 1,
      HasFDerivAt (fun s ↦ ∫ x, gR n s x) (∫ x, g'R n s₁ x) s₁ := fun n s₁ _ ↦ by
    have hRn := hR_pos n
    let B : ℝ := (C_g' + 2 * C_g * Cφ) * ((R n / 2) ^ m)⁻¹
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun x ↦ B * ρ x)
      (ball_mem_nhds s₁ (div_pos hRn zero_lt_four))
      (Eventually.of_forall fun s ↦ hmeas_gR n s) (hint_gR n s₁) (hmeas_g'R n s₁)
      ?_ (hρ.integrable.const_mul B) ?_
    · filter_upwards [hρ.nonneg] with x hx0 s _
      refine (h_pt_bound n s x hx0).trans ?_
      split_ifs with hlt
      · exact mul_nonneg (by dsimp [B]; positivity) hx0
      · push Not at hlt
        have hpow_m : (‖s - x‖ ^ m)⁻¹ ≤ ((R n / 2) ^ m)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlt m)
        dsimp [B]; gcongr
    · refine ae_of_all _ fun x s _ ↦ ?_
      rcases lt_or_ge ‖s - x‖ (R n / 2) with hlt | hge
      · rw [show g'R n s x = 0 by simp [g'R, radialCutoff_eq_zero_of_norm_le hRn hlt.le,
          radialCutoffFDeriv_eq_zero_of_norm_lt hRn hlt]]
        refine (hasFDerivAt_const (0 : F) s).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
          continuous_const).mem_nhds hlt] with y hy
        dsimp only [gR]
        rw [radialCutoff_eq_zero_of_norm_le hRn (by simpa using hy.le), zero_smul]
      · exact (hasFDerivAt_radialCutoff_sub (R n) s x).smul
          (h_diff s x fun h ↦ by simp [h] at hge; linarith)
  have h_unif_g : TendstoUniformlyOn (fun n s ↦ ∫ x, gR n s x) (fun s ↦ ∫ x, g s x)
      atTop (ball s₀ 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let A : ℝ := C_g * max M 0 * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    have hc : 0 < (d : ℝ) - ((m - 1 : ℕ) : ℝ) := by
      have hcast : (((m - 1 : ℕ) + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by omega : m - 1 + 1 ≤ d)
      push_cast at hcast; linarith
    filter_upwards [(tendsto_rpow_div_const_atTop (A := A) hc).eventually (gt_mem_nhds hε)]
      with n hAn s _
    have hRn := hR_pos n
    have hdiff_eq : (∫ x, g s x) - (∫ x, gR n s x) =
        ∫ x in ball s (R n), (1 - radialCutoff (R n) (s - x)) • g s x := by
      rw [← integral_sub (hint_g s) (hint_gR n s), ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ ball s (R n)
      · simp [hx, gR, sub_smul]
      · simp only [hx, indicator_of_notMem, not_false_eq_true, gR]
        rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hx
        simp [radialCutoff_eq_one_of_le_norm hRn hx]
    rw [dist_eq_norm, hdiff_eq]
    have hdom : IntegrableOn (fun x ↦ C_g * ((‖s - x‖ ^ (m - 1))⁻¹ * ρ x)) (ball s (R n)) volume :=
      ((integrable_singularKernel hd hρ hm_sub s).const_mul C_g).integrableOn
    calc ‖∫ x in ball s (R n), (1 - radialCutoff (R n) (s - x)) • g s x‖
        ≤ ∫ x in ball s (R n), C_g * ((‖s - x‖ ^ (m - 1))⁻¹ * ρ x) := by
          refine norm_integral_le_of_norm_le hdom (ae_restrict_of_ae ?_)
          filter_upwards [ae_ne_point hd s, hρ.nonneg] with x hsx hx0
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ _))]
          calc (1 - radialCutoff (R n) (s - x)) * ‖g s x‖
              ≤ 1 * (C_g * (‖s - x‖ ^ (m - 1))⁻¹ * ρ x) :=
                mul_le_mul (sub_le_self 1 (radialCutoff_nonneg _ _))
                  (h_bound_g s x hx0 hsx) (norm_nonneg _) zero_le_one
            _ = C_g * ((‖s - x‖ ^ (m - 1))⁻¹ * ρ x) := by ring
      _ = C_g * ∫ x in ball s (R n), (‖s - x‖ ^ (m - 1))⁻¹ * ρ x := integral_const_mul _ _
      _ ≤ C_g * ‖∫ x in ball s (R n), (‖s - x‖ ^ (m - 1))⁻¹ * ρ x‖ :=
            mul_le_mul_of_nonneg_left (Real.le_norm_self _) hCg
      _ ≤ A * ((R n) ^ ((d : ℝ) - ((m - 1 : ℕ) : ℝ)) / ((d : ℝ) - ((m - 1 : ℕ) : ℝ))) := by
            have hb := setIntegral_ball_singularKernel_le hd hρ hm_sub hρM hRn.le s
            calc C_g * ‖∫ x in ball s (R n), (‖s - x‖ ^ (m - 1))⁻¹ * ρ x‖
                ≤ C_g * _ := mul_le_mul_of_nonneg_left hb hCg
              _ = _ := by dsimp [A]; ring
      _ < ε := hAn
  have h_unif_g' : TendstoUniformlyOn (fun n s ↦ ∫ x, g'R n s x) (fun s ↦ ∫ x, g' s x)
      atTop (ball s₀ 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let A' : ℝ := (C_g' + 2 * C_g * Cφ) * max M 0 *
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    have hc' : 0 < (d : ℝ) - (m : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ d)
      push_cast at hcast; linarith
    filter_upwards [(tendsto_rpow_div_const_atTop (A := A') hc').eventually (gt_mem_nhds hε)]
      with n hAn s _
    have hRn := hR_pos n
    have hint_g'R : Integrable (g'R n s) volume :=
      ((integrable_singularKernel hd hρ hm s).const_mul (C_g' + 2 * C_g * Cφ)).mono'
        (hmeas_g'R n s) (by
          filter_upwards [hρ.nonneg] with x hx0
          refine (h_pt_bound n s x hx0).trans ?_
          split_ifs
          · exact mul_nonneg (by positivity)
              (mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) hx0)
          · ring_nf; exact le_rfl)
    have hdiff_eq' : (∫ x, g' s x) - (∫ x, g'R n s x) =
        ∫ x in ball s (R n), (g' s x - g'R n s x) := by
      rw [← integral_sub (hint_g' s) hint_g'R, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ ball s (R n)
      · simp [hx]
      · simp only [hx, indicator_of_notMem, not_false_eq_true, g'R]
        rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hx
        simp [radialCutoff_eq_one_of_le_norm hRn hx, radialCutoffFDeriv_eq_zero_of_le_norm hRn hx]
    rw [dist_eq_norm, hdiff_eq']
    have hdom : IntegrableOn (fun x ↦ (C_g' + 2 * C_g * Cφ) * ((‖s - x‖ ^ m)⁻¹ * ρ x))
        (ball s (R n)) volume :=
      ((integrable_singularKernel hd hρ hm s).const_mul (C_g' + 2 * C_g * Cφ)).integrableOn
    calc ‖∫ x in ball s (R n), (g' s x - g'R n s x)‖
        ≤ ∫ x in ball s (R n), (C_g' + 2 * C_g * Cφ) * ((‖s - x‖ ^ m)⁻¹ * ρ x) := by
          refine norm_integral_le_of_norm_le hdom (ae_restrict_of_ae ?_)
          filter_upwards [ae_ne_point hd s, hρ.nonneg] with x hsx hx0
          rw [show g' s x - g'R n s x = (1 - radialCutoff (R n) (s - x)) • g' s x -
            (radialCutoffFDeriv (R n) (s - x)).smulRight (g s x) by simp [g'R, sub_smul, sub_sub]]
          refine (norm_sub_le _ _).trans ?_
          have ha : ‖(1 - radialCutoff (R n) (s - x)) • g' s x‖ ≤ C_g' * (‖s - x‖ ^ m)⁻¹ * ρ x := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ _))]
            exact (mul_le_mul (sub_le_self 1 (radialCutoff_nonneg _ _))
              (h_bound_g' s x hx0 hsx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hb : ‖(radialCutoffFDeriv (R n) (s - x)).smulRight (g s x)‖ ≤
              2 * C_g * Cφ * (‖s - x‖ ^ m)⁻¹ * ρ x := by
            rcases lt_or_ge ‖s - x‖ (R n / 2) with hlt | hge
            · rw [radialCutoffFDeriv_eq_zero_of_norm_lt hRn hlt]
              rw [show (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (g s x) = 0 by ext; simp,
                norm_zero]; positivity
            · have hpow : (‖s - x‖ ^ (m - 1))⁻¹ * ‖s - x‖⁻¹ = (‖s - x‖ ^ m)⁻¹ := by
                conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_inv]
              have hcut : ‖radialCutoffFDeriv (R n) (s - x)‖ ≤ 2 * Cφ * ‖s - x‖⁻¹ := by
                simpa [hge] using norm_radialCutoffFDeriv_le hRn hCφ0 hCφ (s - x)
              rw [ContinuousLinearMap.norm_smulRight_apply]
              calc ‖radialCutoffFDeriv (R n) (s - x)‖ * ‖g s x‖
                  ≤ (2 * Cφ * ‖s - x‖⁻¹) * (C_g * (‖s - x‖ ^ (m - 1))⁻¹ * ρ x) :=
                    mul_le_mul hcut (h_bound_g s x hx0 hsx) (norm_nonneg _) (by positivity)
                _ = 2 * C_g * Cφ * ((‖s - x‖ ^ (m - 1))⁻¹ * ‖s - x‖⁻¹) * ρ x := by ring
                _ = 2 * C_g * Cφ * (‖s - x‖ ^ m)⁻¹ * ρ x := by rw [hpow]
          exact (add_le_add ha hb).trans_eq (by ring)
      _ = (C_g' + 2 * C_g * Cφ) * ∫ x in ball s (R n), (‖s - x‖ ^ m)⁻¹ * ρ x :=
            integral_const_mul _ _
      _ ≤ (C_g' + 2 * C_g * Cφ) * ‖∫ x in ball s (R n), (‖s - x‖ ^ m)⁻¹ * ρ x‖ :=
            mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)
      _ ≤ A' * ((R n) ^ ((d : ℝ) - (m : ℝ)) / ((d : ℝ) - (m : ℝ))) := by
            have hb := setIntegral_ball_singularKernel_le hd hρ hm hρM hRn.le s
            calc (C_g' + 2 * C_g * Cφ) * ‖∫ x in ball s (R n), (‖s - x‖ ^ m)⁻¹ * ρ x‖
                ≤ (C_g' + 2 * C_g * Cφ) * _ := mul_le_mul_of_nonneg_left hb (by positivity)
              _ = _ := by dsimp [A']; ring
      _ < ε := hAn
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball
    h_unif_g'.tendstoLocallyUniformlyOn h_deriv_R
    (fun s hs ↦ h_unif_g.tendsto_at hs) (mem_ball_self zero_lt_one)

/-! ### Unified Radial-Power Pointwise Gradient & Coordinate Hessian -/

private noncomputable def radialRpowGrad {d : ℕ} (p : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (p * ‖z‖ ^ (p - 2)) • z

private noncomputable def radialRpowHessianMat {d : ℕ} (p : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Fin d → Fin d → ℝ :=
  fun i j ↦ (if i = j then p * ‖z‖ ^ (p - 2) else 0) +
    p * (p - 2) * ‖z‖ ^ (p - 4) * z.ofLp i * z.ofLp j

private theorem abs_sum_mat_mul_le {d : ℕ} (A : Fin d → Fin d → ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    |∑ i : Fin d, ∑ j : Fin d, A i j * v.ofLp i * w.ofLp j| ≤
      (d : ℝ) ^ 2 * ‖A‖ * ‖v‖ * ‖w‖ := by
  calc |∑ i : Fin d, ∑ j : Fin d, A i j * v.ofLp i * w.ofLp j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| * |v.ofLp i| * |w.ofLp j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          simp only [abs_mul]; exact le_rfl)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A‖ * ‖v‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hA : |A i j| ≤ ‖A‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
        have hv : |v.ofLp i| ≤ ‖v‖ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans (by simp)
        have hw : |w.ofLp j| ≤ ‖w‖ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w j).trans (by simp)
        gcongr
    _ = (d : ℝ) ^ 2 * ‖A‖ * ‖v‖ * ‖w‖ := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private noncomputable def bilinOfMat {d : ℕ} (A : Fin d → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * v.ofLp i * w.ofLp j
          map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply,
          mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
    ((d : ℝ) ^ 2 * ‖A‖) fun v w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact abs_sum_mat_mul_le A v w

private theorem bilinOfMat_apply {d : ℕ} (A : Fin d → Fin d → ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    bilinOfMat A v w = ∑ i : Fin d, ∑ j : Fin d, A i j * v.ofLp i * w.ofLp j := rfl

private theorem norm_bilinOfMat_le {d : ℕ} (A : Fin d → Fin d → ℝ) :
    ‖bilinOfMat A‖ ≤ (d : ℝ) ^ 2 * ‖A‖ :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

private noncomputable def bilinOfMatL {d : ℕ} :
    (Fin d → Fin d → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :=
  LinearMap.mkContinuous
    { toFun := bilinOfMat
      map_add' := fun _ _ ↦ by
        ext; simp only [bilinOfMat_apply, add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext; simp only [bilinOfMat_apply, smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    ((d : ℝ) ^ 2) fun A ↦ by
      simpa [mul_comm] using norm_bilinOfMat_le A

private theorem bilinOfMat_smul {d : ℕ} (c : ℝ) (A : Fin d → Fin d → ℝ) :
    bilinOfMat (c • A) = c • bilinOfMat A := by
  ext v w; simp [bilinOfMat_apply, mul_assoc, Finset.mul_sum]

private theorem bilinOfMat_radialRpowHessianMat_apply {d : ℕ} (p : ℝ)
    (z v w : EuclideanSpace ℝ (Fin d)) :
    bilinOfMat (radialRpowHessianMat p z) v w =
      p * ‖z‖ ^ (p - 2) * ⟪v, w⟫_ℝ +
        p * (p - 2) * ‖z‖ ^ (p - 4) * ⟪z, v⟫_ℝ * ⟪z, w⟫_ℝ := by
  rw [bilinOfMat_apply]
  simp only [radialRpowHessianMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem bilinOfMat_eq_sum {d : ℕ} (A : Fin d → Fin d → ℝ) :
    bilinOfMat A = ∑ i : Fin d, ∑ j : Fin d,
      A i j • ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))) := by
  ext v w
  simp [bilinOfMat_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, mul_assoc]

private noncomputable def matEntryL {d : ℕ} (i j : Fin d) : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)

private theorem integral_bilinOfMat {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → (Fin d → Fin d → ℝ)} (hf : Integrable f volume) :
    (∫ x, bilinOfMat (f x)) = bilinOfMat (∫ x, f x) := by
  let B := fun i j : Fin d ↦
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))
  have hint_ij : ∀ i j : Fin d, Integrable (fun x ↦ f x i j • B i j) volume :=
    fun i j ↦ ((matEntryL i j).integrable_comp hf).smul_const (B i j)
  simp_rw [bilinOfMat_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_const]
  exact congrArg (· • B i j) ((matEntryL i j).integral_comp_comm hf)

private theorem traceL_bilinOfMat {d : ℕ} (A : Fin d → Fin d → ℝ) :
    TauCeti.traceL (bilinOfMat A) = ∑ i : Fin d, A i i := by
  rw [TauCeti.traceL_apply]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  simp_rw [bilinOfMat_apply, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have horth : ∀ j : Fin d, ∑ k, (b k).ofLp i * (b k).ofLp j = if i = j then 1 else 0 := fun j ↦ by
    have h1 := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))
    have hs : ∀ l : Fin d, ∀ k,
        ⟪EuclideanSpace.single l (1 : ℝ), b k⟫_ℝ = (b k).ofLp l := fun l k ↦ by
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    have hsr : ∀ l : Fin d, ∀ k,
        ⟪b k, EuclideanSpace.single l (1 : ℝ)⟫_ℝ = (b k).ofLp l := fun l k ↦ by
      rw [real_inner_comm, hs l k]
    simp_rw [hs, hsr] at h1
    rw [h1, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    by_cases hij : i = j <;> simp [hij]
  simp_rw [← Finset.mul_sum, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private theorem traceL_integral_bilinOfMat_radialRpowHessianMat {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (p : ℝ) (s : EuclideanSpace ℝ (Fin d))
    (hf : Integrable (fun x ↦ ρ x • radialRpowHessianMat p (s - x)) volume) :
    TauCeti.traceL (bilinOfMat (∫ x, ρ x • radialRpowHessianMat p (s - x))) =
      ∫ x, p * (p + (d : ℝ) - 2) * ‖s - x‖ ^ (p - 2) * ρ x := by
  have htr : TauCeti.traceL (bilinOfMat (∫ x, ρ x • radialRpowHessianMat p (s - x))) =
      ∫ x, ∑ i : Fin d, (matEntryL i i) (ρ x • radialRpowHessianMat p (s - x)) := by
    rw [traceL_bilinOfMat,
      integral_finsetSum Finset.univ fun i _ ↦ (matEntryL i i).integrable_comp hf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ((matEntryL i i).integral_comp_comm hf).symm
  rw [htr]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_point (by omega) s] with x hsx
  have hN : 0 < ‖s - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsx)
  change ∑ i : Fin d, ρ x * radialRpowHessianMat p (s - x) i i = _
  rw [← Finset.mul_sum]
  simp only [radialRpowHessianMat, ite_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ i : Fin d, (s - x).ofLp i * (s - x).ofLp i = ‖s - x‖ ^ 2 := by
    simpa [sq] using (EuclideanSpace.real_norm_sq_eq (s - x)).symm
  have h42 : ‖s - x‖ ^ (p - 4) * ‖s - x‖ ^ 2 = ‖s - x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hN]; ring_nf
  have hsum_term : ∑ i : Fin d, p * (p - 2) * ‖s - x‖ ^ (p - 4) * (s - x).ofLp i * (s - x).ofLp i =
      p * (p - 2) * ‖s - x‖ ^ (p - 4) * ‖s - x‖ ^ 2 := by
    rw [← hsum_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_term, mul_assoc (p * (p - 2)), h42]; ring

private theorem hasFDerivAt_radialRpowGrad_sub {d : ℕ} (p : ℝ)
    {s x : EuclideanSpace ℝ (Fin d)} (hsx : s ≠ x) :
    HasFDerivAt (fun y ↦ innerBilinL (radialRpowGrad p (y - x)))
      (bilinOfMat (radialRpowHessianMat p (s - x))) s := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖ ^ (p - 2))
      (((p - 2) * ‖s - x‖ ^ (p - 2 - 2)) • innerSL ℝ (s - x)) s := by
    convert (TauCeti.hasFDerivAt_norm_rpow_of_ne (p - 2) (sub_ne_zero.mpr hsx)).comp s
      ((hasFDerivAt_id s).sub_const x) using 1
    · funext z; rfl
    · ext v; simp
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ p * ‖z - x‖ ^ (p - 2))
      ((p * (p - 2) * ‖s - x‖ ^ (p - 4)) • innerSL ℝ (s - x)) s := by
    convert h1.const_mul p using 1; ext v; simp [show p - 2 - 2 = p - 4 by ring]; ring
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ innerBilinL (z - x))
      innerBilinL s := by
    refine (innerBilinL.hasFDerivAt.comp s ((hasFDerivAt_id s).sub_const x)).congr_fderiv ?_
    ext v w; simp
  convert hnorm.smul hlin using 1
  · funext z; simp [radialRpowGrad]
  · ext v w
    rw [bilinOfMat_radialRpowHessianMat_apply]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      innerBilinL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      innerSL_apply_apply]

private theorem norm_radialRpowHessianMat_le {d : ℕ} (p : ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖radialRpowHessianMat p z‖ ≤ |p| * (|p - 2| + 1) * ‖z‖ ^ (p - 2) := by
  have hN : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h42 : ‖z‖ ^ (p - 4) * (‖z‖ * ‖z‖) = ‖z‖ ^ (p - 2) := by
    rw [← sq, ← Real.rpow_two, ← Real.rpow_add hN]; ring_nf
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  have hzi : |z.ofLp i| ≤ ‖z‖ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans (by simp)
  have hzj : |z.ofLp j| ≤ ‖z‖ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z j).trans (by simp)
  rw [radialRpowHessianMat, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  have ha : |if i = j then p * ‖z‖ ^ (p - 2) else 0| ≤ |p| * ‖z‖ ^ (p - 2) := by
    split_ifs
    · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN _)]
    · rw [abs_zero]; positivity
  have hb : |p * (p - 2) * ‖z‖ ^ (p - 4) * z.ofLp i * z.ofLp j| ≤
      |p| * |p - 2| * ‖z‖ ^ (p - 2) := by
    simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN _)]
    calc |p| * |p - 2| * ‖z‖ ^ (p - 4) * |z.ofLp i| * |z.ofLp j|
        ≤ |p| * |p - 2| * ‖z‖ ^ (p - 4) * ‖z‖ * ‖z‖ := by gcongr
      _ = |p| * |p - 2| * (‖z‖ ^ (p - 4) * (‖z‖ * ‖z‖)) := by ring
      _ = |p| * |p - 2| * ‖z‖ ^ (p - 2) := by rw [h42]
  exact (add_le_add ha hb).trans_eq (by ring)

private theorem norm_radialRpowHessianMat_neg_nat {d : ℕ} (k : ℕ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖radialRpowHessianMat (-(k : ℝ)) z‖ ≤ (k : ℝ) * ((k : ℝ) + 3) * (‖z‖ ^ (k + 2))⁻¹ := by
  have hb := norm_radialRpowHessianMat_le (-(k : ℝ)) hz
  have h2 : |-(k : ℝ) - 2| = (k : ℝ) + 2 := by
    rw [show -(k : ℝ) - 2 = -((k : ℝ) + 2) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [abs_neg, Nat.abs_cast, h2, rpow_neg_sub_two_eq_inv_pow] at hb; linarith

private theorem aestronglyMeasurable_norm_sub_rpow {d : ℕ} (q : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖ ^ q) volume := by
  by_cases hd : 1 ≤ d
  · have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖ ^ q) ({s}ᶜ) :=
      ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun x hx ↦
        Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hx)))
    refine ((aestronglyMeasurable_indicator_iff (measurableSet_singleton s).compl).mpr
      (hcont.aestronglyMeasurable (measurableSet_singleton s).compl)).congr ?_
    filter_upwards [ae_ne_point hd s] with x hx; exact Set.indicator_of_mem (Ne.symm hx) _
  · rw [not_le, Nat.lt_one_iff] at hd; subst hd
    rw [show (fun x : EuclideanSpace ℝ (Fin 0) ↦ ‖s - x‖ ^ q) = fun _ ↦ ‖s - s‖ ^ q from
      funext fun x ↦ by rw [show x = s by ext i; exact Fin.elim0 i]]
    exact aestronglyMeasurable_const

private theorem aestronglyMeasurable_radialRpowHessianMat {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      radialRpowHessianMat p (s - x)) volume := by
  let diagMat : Fin d → Fin d → ℝ := fun i j ↦ if i = j then 1 else 0
  let outerMat : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ := fun z i j ↦ z.ofLp i * z.ofLp j
  have houter : Continuous outerMat := continuous_pi fun i ↦ continuous_pi fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ radialRpowHessianMat p (s - x)) =
      fun x ↦ (p * ‖s - x‖ ^ (p - 2)) • diagMat +
        (p * (p - 2) * ‖s - x‖ ^ (p - 4)) • outerMat (s - x) := by
    funext x; ext i j
    simp only [radialRpowHessianMat, diagMat, outerMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, mul_assoc]
  rw [heq]
  exact ((aestronglyMeasurable_const.mul (aestronglyMeasurable_norm_sub_rpow (p - 2) s)).smul
      aestronglyMeasurable_const).add
    ((aestronglyMeasurable_const.mul (aestronglyMeasurable_norm_sub_rpow (p - 4) s)).smul
      (houter.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)

private theorem integrable_smul_radialRpowHessianMat {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {p : ℝ} {k : ℕ} (hk : k ≤ d - 1) {C : ℝ}
    (hb : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ‖radialRpowHessianMat p z‖ ≤ C * (‖z‖ ^ k)⁻¹)
    (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ρ x • radialRpowHessianMat p (s - x)) volume := by
  refine ((integrable_singularKernel (by omega) hρ hk s).const_mul C).mono'
    (hρ.aestronglyMeasurable.smul (aestronglyMeasurable_radialRpowHessianMat p s)) ?_
  filter_upwards [ae_ne_point (by omega) s, hρ.nonneg] with x hsx hx0
  rw [norm_smul, Real.norm_of_nonneg hx0]
  calc ρ x * ‖radialRpowHessianMat p (s - x)‖ ≤ ρ x * (C * (‖s - x‖ ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left (hb (s - x) (sub_ne_zero.mpr hsx)) hx0
    _ = C * ((‖s - x‖ ^ k)⁻¹ * ρ x) := by ring

private theorem aestronglyMeasurable_smul_radialRpowGrad {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (p : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      innerBilinL (ρ x • radialRpowGrad p (s - x))) volume :=
  innerBilinL.continuous.comp_aestronglyMeasurable (hρ.aestronglyMeasurable.smul
    ((aestronglyMeasurable_const.mul (aestronglyMeasurable_norm_sub_rpow (p - 2) s)).smul
      (continuous_const.sub continuous_id).aestronglyMeasurable))

private theorem norm_innerBilinL_smul_radialRpowGrad_le {d : ℕ} (p : ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {s x : EuclideanSpace ℝ (Fin d)} (hx0 : 0 ≤ ρ x) :
    ‖innerBilinL (ρ x • radialRpowGrad p (s - x))‖ ≤ |p| * (‖s - x‖ ^ (p - 2) * ‖s - x‖) * ρ x := by
  rw [map_smul, norm_smul, Real.norm_of_nonneg hx0, mul_comm (ρ x)]
  refine (mul_le_mul_of_nonneg_right (innerSL_apply_norm ℝ _).le hx0).trans ?_
  simp only [radialRpowGrad, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (s - x)) _)]; ring_nf; exact le_rfl

private theorem integral_innerBilinL_radialRpowGrad_neg_nat {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 2) (s : EuclideanSpace ℝ (Fin d)) :
    (∫ x, innerBilinL (ρ x • radialRpowGrad (-(k : ℝ)) (s - x))) =
      innerSL ℝ (-(k : ℝ) • ∫ x, ((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) • (s - x)) := by
  have hint_vec : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) • (s - x)) volume := by
    refine (integrable_singularKernel (by omega) hρ (k := k + 1) (by omega) s).mono' ?_ ?_
    · exact (((continuous_const.sub continuous_id).norm.measurable.pow_const
        (k + 2)).inv.aestronglyMeasurable.mul hρ.aestronglyMeasurable).smul
        (continuous_const.sub continuous_id).aestronglyMeasurable
    · filter_upwards [ae_ne_point (by omega) s, hρ.nonneg] with x hsx hx0
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) hx0)]
      calc ((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) * ‖s - x‖
          = ((‖s - x‖ ^ (k + 2))⁻¹ * ‖s - x‖) * ρ x := by ring
        _ ≤ (‖s - x‖ ^ (k + 1))⁻¹ * ρ x := by
            rw [inv_norm_pow_mul_norm (sub_ne_zero.mpr hsx) (k + 1)]
  have hsmul_fn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      innerBilinL (ρ x • radialRpowGrad (-(k : ℝ)) (s - x))) =
      fun x ↦ innerBilinL ((-(k : ℝ)) • (((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) • (s - x))) := by
    funext x; congr 1; simp only [radialRpowGrad, rpow_neg_sub_two_eq_inv_pow, smul_smul]; ring_nf
  have hcomm := innerBilinL.integral_comp_comm (hint_vec.smul (-(k : ℝ)))
  simp only [Pi.smul_apply] at hcomm
  rw [hsmul_fn, hcomm, integral_smul]; rfl

/-! ### Remark 3.1: First and Second Derivatives and Laplacian of the K-Function -/

/-- **Remark 3.1**: For an essentially bounded probability density `ρ` on `ℝ^d` (`d ≥ 1`) with
measure `μ(dx) = ρ(x) dx`, the Fréchet derivative of the K-function `f_μ(s)` at every `s ∈ ℝ^d`
is `v ↦ ⟪T_μ(s), v⟫`, where `T_μ(s)` is the K-transform. -/
theorem hasFDerivAt_kFunction {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (kFunction (pdfMeasure d ρ))
      (innerSL ℝ (kTransform (pdfMeasure d ρ) s)) s := by
  let μ := pdfMeasure d ρ
  have : IsProbabilityMeasure μ := hρ.isProbabilityMeasure
  rw [hasFDerivAt_iff_tendsto, tendsto_iff_seq_tendsto]; intro u hu
  have hmeas_dir : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖⁻¹ • (s - x)) μ :=
    ((continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable).smul
      (continuous_const.sub continuous_id).aestronglyMeasurable
  have hnorm_dir : ∀ x : EuclideanSpace ℝ (Fin d), ‖‖s - x‖⁻¹ • (s - x)‖ ≤ 1 := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    by_cases h : ‖s - x‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hint_T : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖⁻¹ • (s - x)) μ :=
    (integrable_const (1 : ℝ)).mono' hmeas_dir (ae_of_all _ hnorm_dir)
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    if u n = s then 0
    else ‖u n - s‖⁻¹ * ‖(‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖) -
      ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ‖
  have hmeas_φ : ∀ n : ℕ, AEStronglyMeasurable (φ n) μ := fun n ↦ by
    by_cases hun : u n = s
    · simp only [φ, hun, ite_true]; exact aestronglyMeasurable_const
    · simp only [φ, hun, ite_false]
      exact (((((continuous_id.sub continuous_const).norm.sub continuous_norm).sub
        ((continuous_id.sub continuous_const).norm.sub continuous_norm)).aestronglyMeasurable.sub
        (continuous_inner.comp_aestronglyMeasurable₂ hmeas_dir
          aestronglyMeasurable_const)).norm.const_mul _)
  have hbdd_φ : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖φ n x‖ ≤ 2 := fun n x ↦ by
    by_cases hun : u n = s
    · simp [φ, hun]
    · simp only [φ, hun, ite_false]
      have h1 : ‖(‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖)‖ ≤ ‖u n - s‖ := by
        rw [show (‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖) = ‖x - u n‖ - ‖x - s‖ by ring,
          Real.norm_eq_abs]
        simpa [sub_sub_sub_cancel_left, norm_sub_rev] using abs_norm_sub_norm_le (x - u n) (x - s)
      have h2 : ‖⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ‖ ≤ ‖u n - s‖ := by
        rw [Real.norm_eq_abs]
        calc |⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ| ≤ ‖‖s - x‖⁻¹ • (s - x)‖ * ‖u n - s‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖u n - s‖ := by gcongr; exact hnorm_dir x
          _ = ‖u n - s‖ := one_mul _
      have hpos : 0 < ‖u n - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hun)
      rw [norm_mul, norm_inv, norm_norm, norm_norm]
      calc ‖u n - s‖⁻¹ * ‖(‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖) - ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ‖
          ≤ ‖u n - s‖⁻¹ * (‖u n - s‖ + ‖u n - s‖) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
              (inv_nonneg.mpr (norm_nonneg _))
        _ = 2 := by field_simp [hpos.ne']; norm_num
  have hle : ∀ n : ℕ,
      ‖u n - s‖⁻¹ * ‖kFunction μ (u n) - kFunction μ s - innerSL ℝ (kTransform μ s) (u n - s)‖ ≤
        ∫ x, φ n x ∂μ := fun n ↦ by
    by_cases hun : u n = s
    · simp [hun, φ]
    · have hint_in : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ) μ :=
        ((innerSL ℝ) (u n - s)).integrable_comp hint_T |>.congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
      have h_inner : innerSL ℝ (kTransform μ s) (u n - s) =
          ∫ x, ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ ∂μ := by
        rw [innerSL_apply_apply, real_inner_comm, ← innerSL_apply_apply ℝ (u n - s),
          kTransform_def, ← ((innerSL ℝ) (u n - s)).integral_comp_comm hint_T]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [innerSL_apply_apply, real_inner_comm]
      have hsub : kFunction μ (u n) - kFunction μ s - innerSL ℝ (kTransform μ s) (u n - s) =
          ∫ x, ((‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖) -
            ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ) ∂μ := by
        rw [kFunction_def, kFunction_def, h_inner,
          ← integral_sub (integrable_kFunction_integrand μ (u n))
            (integrable_kFunction_integrand μ s)]
        exact (integral_sub ((integrable_kFunction_integrand μ (u n)).sub
          (integrable_kFunction_integrand μ s)) hint_in).symm
      rw [hsub]
      calc ‖u n - s‖⁻¹ * ‖∫ x, ((‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖) -
              ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ) ∂μ‖
          ≤ ‖u n - s‖⁻¹ * ∫ x, ‖(‖x - u n‖ - ‖x‖) - (‖x - s‖ - ‖x‖) -
              ⟪‖s - x‖⁻¹ • (s - x), u n - s⟫_ℝ‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr (norm_nonneg _))
        _ = ∫ x, φ n x ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [φ, hun])
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x, φ n x ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hmeas_φ
      (integrable_const 2) (fun n ↦ ae_of_all _ (hbdd_φ n)) ?_
    have hae_μ : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂μ, s ≠ x := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [ae_iff, show {x : EuclideanSpace ℝ (Fin d) | ¬s ≠ x} = {s} by ext x; simp [eq_comm]]
      dsimp [μ]
      rw [pdfMeasure_def, withDensity_apply _ (measurableSet_singleton s)]; simp
    filter_upwards [hae_μ] with x hsx
    have hd_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖)
        (innerSL ℝ (‖s - x‖⁻¹ • (s - x))) s := by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖) = fun y ↦ ‖y - x‖ from
        funext fun y ↦ norm_sub_rev x y]
      convert (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hsx)).comp s
        ((hasFDerivAt_id s).sub_const x) using 1
      · funext v; rfl
      · ext v; simp [smul_apply, innerSL_apply_apply]
    refine ((hasFDerivAt_iff_tendsto.mp hd_norm).comp hu).congr fun n ↦ ?_
    by_cases hun : u n = s
    · simp [φ, hun]
    · simp only [φ, hun, ite_false, Function.comp_apply, innerSL_apply_apply]; congr 2; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_int
    (fun n ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hle

/-- **Remark 3.1**: The Fréchet derivative of `f_μ` at `s` is `innerSL ℝ (T_μ(s))`. -/
theorem fderiv_kFunction {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (kFunction (pdfMeasure d ρ)) s =
      innerSL ℝ (kTransform (pdfMeasure d ρ) s) :=
  (hasFDerivAt_kFunction hd hρ s).fderiv

/-- **Remark 3.1 (`\eqref{eqn: Koltchinskii transform}`)**: The gradient of `f_μ` at `s` equals
the K-transform `∇ f_μ(s) = T_μ(s)`. -/
theorem gradient_kFunction {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) :
    ∇ (kFunction (pdfMeasure d ρ)) s = kTransform (pdfMeasure d ρ) s :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_kFunction hd hρ s)).gradient

/-- The Hessian bilinear operator `D² f_μ(s)` of the K-function for `μ(dx) = ρ(x) dx`. -/
noncomputable def hessianOpKFunction {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  bilinOfMat (∫ x, ρ x • radialRpowHessianMat 1 (s - x))

private theorem integrable_kFunctionHessianMat {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ρ x • radialRpowHessianMat 1 (s - x)) volume :=
  integrable_smul_radialRpowHessianMat hd hρ (k := 1) (by omega) (fun z hz ↦ by
    have hb := norm_radialRpowHessianMat_le (1 : ℝ) hz
    norm_num only [Real.rpow_neg_one] at hb; simpa [pow_one] using hb) s

/-- Evaluation of `hessianOpKFunction ρ s` on two tangent vectors `v, w ∈ ℝ^d`. -/
@[simp]
theorem hessianOpKFunction_apply {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s v w : EuclideanSpace ℝ (Fin d)) :
    hessianOpKFunction ρ s v w =
      ∫ x, (‖s - x‖⁻¹ * ⟪v, w⟫_ℝ -
        (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, w⟫_ℝ) * ρ x := by
  have hint := integrable_kFunctionHessianMat hd hρ s
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ v)
  have h1 : hessianOpKFunction ρ s v w =
      ev (bilinOfMatL (∫ x, ρ x • radialRpowHessianMat 1 (s - x))) := rfl
  rw [h1, ← (bilinOfMatL (d := d)).integral_comp_comm hint, ← ev.integral_comp_comm
    ((bilinOfMatL (d := d)).integrable_comp hint)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hexp3 : ‖s - x‖ ^ (1 - 4 : ℝ) = (‖s - x‖ ^ 3)⁻¹ := by
    rw [show (1 - 4 : ℝ) = -(3 : ℕ) by norm_num, inv_norm_pow_eq_norm_rpow]
  have hexp1 : ‖s - x‖ ^ (1 - 2 : ℝ) = ‖s - x‖⁻¹ := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  dsimp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [map_smul, smul_apply, smul_apply, smul_eq_mul,
    show bilinOfMatL (radialRpowHessianMat 1 (s - x)) =
      bilinOfMat (radialRpowHessianMat 1 (s - x)) from rfl,
    bilinOfMat_radialRpowHessianMat_apply, hexp1, hexp3]
  ring

/-- Evaluation of `hessianOpKFunction ρ s` on a single tangent vector `v ∈ ℝ^d`. -/
theorem hessianOpKFunction_apply_vec {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s v : EuclideanSpace ℝ (Fin d)) :
    hessianOpKFunction ρ s v =
      innerSL ℝ (∫ x, ρ x • (‖s - x‖⁻¹ • v -
        (‖s - x‖ ^ 3)⁻¹ • (⟪s - x, v⟫_ℝ • (s - x)))) := by
  ext w; symm
  rw [hessianOpKFunction_apply hd hρ s v w, innerSL_apply_apply,
    real_inner_comm, ← innerSL_apply_apply ℝ w]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ρ x • (‖s - x‖⁻¹ • v - (‖s - x‖ ^ 3)⁻¹ • (⟪s - x, v⟫_ℝ • (s - x)))) volume := by
    refine ((integrable_singularKernel (by omega) hρ (k := 1) (by omega) s).const_mul
      (2 * ‖v‖)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖⁻¹) volume :=
        (continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖s - x‖ ^ 3)⁻¹) volume :=
        ((continuous_const.sub continuous_id).norm.measurable.pow_const 3).inv.aestronglyMeasurable
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪s - x, v⟫_ℝ • (s - x)) :=
        (Continuous.inner (𝕜 := ℝ) (continuous_const.sub continuous_id) continuous_const).smul
          (continuous_const.sub continuous_id)
      exact hρ.aestronglyMeasurable.smul
        ((hm1.smul aestronglyMeasurable_const).sub (hm3.smul hc.aestronglyMeasurable))
    · filter_upwards [ae_ne_point (by omega) s, hρ.nonneg] with x hsx hx0
      rw [norm_smul, Real.norm_of_nonneg hx0, pow_one]
      have h1 : ‖‖s - x‖⁻¹ • v‖ ≤ ‖s - x‖⁻¹ * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have h2 : ‖(‖s - x‖ ^ 3)⁻¹ • (⟪s - x, v⟫_ℝ • (s - x))‖ ≤ ‖s - x‖⁻¹ * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
          norm_smul, Real.norm_eq_abs]
        calc (‖s - x‖ ^ 3)⁻¹ * (|⟪s - x, v⟫_ℝ| * ‖s - x‖)
            ≤ (‖s - x‖ ^ 3)⁻¹ * ((‖s - x‖ * ‖v‖) * ‖s - x‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = (((‖s - x‖ ^ (2 + 1))⁻¹ * ‖s - x‖) * ‖s - x‖) * ‖v‖ := by ring
          _ = ‖s - x‖⁻¹ * ‖v‖ := by
              rw [inv_norm_pow_mul_norm (sub_ne_zero.mpr hsx) 2,
                inv_norm_pow_mul_norm (sub_ne_zero.mpr hsx) 1, pow_one]
      calc ρ x * ‖‖s - x‖⁻¹ • v - (‖s - x‖ ^ 3)⁻¹ • (⟪s - x, v⟫_ℝ • (s - x))‖
          ≤ ρ x * (‖s - x‖⁻¹ * ‖v‖ + ‖s - x‖⁻¹ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) hx0
        _ = 2 * ‖v‖ * (‖s - x‖⁻¹ * ρ x) := by ring
  rw [← ((innerSL ℝ) w).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [innerSL_apply_apply, inner_smul_right, inner_sub_right, real_inner_comm w]; ring

/-- Second Fréchet derivative of `kFunction (pdfMeasure d ρ)` in dimension `d ≥ 3`
(`Main.tex:1212`, eq. `\ref{eqn: Proof 2.2}`). -/
theorem hasFDerivAt_fderiv_kFunction {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fderiv ℝ (kFunction (pdfMeasure d ρ))) (hessianOpKFunction ρ s) s := by
  have hpt_eq : ∀ y x : EuclideanSpace ℝ (Fin d),
      ρ x • radialRpowGrad 1 (y - x) = ρ x • (‖y - x‖⁻¹ • (y - x)) := fun y x ↦ by
    simp [radialRpowGrad, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have heq : fderiv ℝ (kFunction (pdfMeasure d ρ)) = fun y ↦
      ∫ x, innerBilinL (ρ x • radialRpowGrad 1 (y - x)) := by
    funext y
    rw [fderiv_kFunction (by omega) hρ y, kTransform_def, hρ.integral_pdfMeasure]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ρ x • radialRpowGrad 1 (y - x)) volume := by
      simp_rw [hpt_eq y]
      refine hρ.integrable.norm.mono' (hρ.aestronglyMeasurable.smul
        (((continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable).smul
          (continuous_const.sub continuous_id).aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_norm]
      by_cases h : ‖y - x‖ = 0; · simp [h]
      · rw [inv_mul_cancel₀ h, mul_one]
    change innerBilinL (∫ x, ρ x • (‖y - x‖⁻¹ • (y - x))) = _
    simp_rw [← hpt_eq y]; exact (innerBilinL.integral_comp_comm hint).symm
  rw [heq, hessianOpKFunction, ← integral_bilinOfMat (integrable_kFunctionHessianMat hd hρ s)]
  refine hasFDerivAt_integral_singular (by omega) hρ (m := 1) le_rfl (by omega)
    (C_g := 1) (C_g' := (d : ℝ) ^ 2 * 2) zero_le_one (by positivity)
    (fun y x ↦ innerBilinL (ρ x • radialRpowGrad 1 (y - x)))
    (fun y x ↦ bilinOfMat (ρ x • radialRpowHessianMat 1 (y - x)))
    (aestronglyMeasurable_smul_radialRpowGrad hρ 1)
    (fun y ↦ (bilinOfMatL (d := d)).continuous.comp_aestronglyMeasurable
      (hρ.aestronglyMeasurable.smul (aestronglyMeasurable_radialRpowHessianMat 1 y)))
    ?_ ?_ ?_ s
  · intro y x hyx
    convert (hasFDerivAt_radialRpowGrad_sub 1 hyx).const_smul (ρ x) using 1
    · funext z; simp [map_smul]
    · rw [bilinOfMat_smul]
  · intro y x hx0 hyx
    have hb := norm_innerBilinL_smul_radialRpowGrad_le (1 : ℝ) (s := y) hx0
    norm_num only [Real.rpow_neg_one] at hb
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)), one_mul] at hb
    rw [pow_zero, inv_one, mul_one, one_mul]; simpa using hb
  · intro y x hx0 hyx
    have hb := norm_radialRpowHessianMat_le (1 : ℝ) (sub_ne_zero.mpr hyx)
    norm_num only [Real.rpow_neg_one] at hb
    rw [bilinOfMat_smul, norm_smul, Real.norm_of_nonneg hx0, pow_one]
    calc ρ x * ‖bilinOfMat (radialRpowHessianMat 1 (y - x))‖
        ≤ ρ x * ((d : ℝ) ^ 2 * ‖radialRpowHessianMat 1 (y - x)‖) :=
          mul_le_mul_of_nonneg_left (norm_bilinOfMat_le _) hx0
      _ ≤ ρ x * ((d : ℝ) ^ 2 * (2 * ‖y - x‖⁻¹)) := by gcongr
      _ = (d : ℝ) ^ 2 * 2 * ‖y - x‖⁻¹ * ρ x := by ring

/-- **Equation `\ref{eqn: Proof 2.3}`**: The Laplacian of the K-function `f_μ` for
`μ(dx) = ρ(x) dx` in dimension `d ≥ 3` equals `(d - 1) G_1(ρ, s)`. -/
theorem laplacian_kFunction {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) :
    Δ (kFunction (pdfMeasure d ρ)) s = ((d : ℝ) - 1) * singularKernelIntegral ρ 1 s := by
  have hint := integrable_kFunctionHessianMat hd hρ s
  rw [TauCeti.laplacian_eq_traceL, (hasFDerivAt_fderiv_kFunction hd hρ s).fderiv,
    hessianOpKFunction, traceL_integral_bilinOfMat_radialRpowHessianMat hd 1 s hint,
    singularKernelIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hexp : ‖s - x‖ ^ ((1 : ℝ) - 2) = ‖s - x‖⁻¹ := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [hexp, pow_one]; ring

/-! ### Lemma 3.3: First Derivative and Gradient of Singular Kernel Integrals -/

/-- **Lemma 3.3**: For an essentially bounded probability density `ρ` on `ℝ^d`
(`d ≥ 3`) and `0 ≤ k ≤ d - 2`, the singular kernel integral `G_k(ρ, s)` is Fréchet
differentiable at every `s ∈ ℝ^d` with gradient `-k ∫ (‖s - x‖^{-(k+2)} ρ(x)) (s - x) dx`. -/
theorem hasFDerivAt_singularKernelIntegral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 2) (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (singularKernelIntegral ρ k)
      (innerSL ℝ (-(k : ℝ) • ∫ x, ((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) • (s - x))) s := by
  rw [show singularKernelIntegral ρ k = fun y ↦ ∫ x, (‖y - x‖ ^ k)⁻¹ * ρ x from
    funext (singularKernelIntegral_def ρ k)]
  rw [← integral_innerBilinL_radialRpowGrad_neg_nat hd hρ hk s]
  refine hasFDerivAt_integral_singular (by omega) hρ (m := k + 1) (by omega) (by omega)
    (C_g := 1) (C_g' := (k : ℝ)) zero_le_one (Nat.cast_nonneg k)
    (fun y x ↦ (‖y - x‖ ^ k)⁻¹ * ρ x)
    (fun y x ↦ innerBilinL (ρ x • radialRpowGrad (-(k : ℝ)) (y - x)))
    (fun y ↦ (((continuous_const.sub continuous_id).norm.measurable.pow_const
      k).inv.aestronglyMeasurable).mul hρ.aestronglyMeasurable)
    (aestronglyMeasurable_smul_radialRpowGrad hρ (-(k : ℝ)))
    ?_ ?_ ?_ s
  · intro y x hyx
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖ ^ (-(k : ℝ)) * ρ x)
        (ρ x • ((-(k : ℝ) * ‖y - x‖ ^ (-(k : ℝ) - 2)) • innerSL ℝ (y - x))) y := by
      convert ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-(k : ℝ)) (sub_ne_zero.mpr hyx)).comp y
        ((hasFDerivAt_id y).sub_const x)).mul_const (ρ x) using 1
      · funext z; rfl
      · ext v; simp
    convert h1 using 1
    · funext z; simp only [inv_norm_pow_eq_norm_rpow]
    · ext v; simp [radialRpowGrad, innerBilinL, innerSL_apply_apply]
  · intro y x hx0 _
    rw [Nat.add_sub_cancel, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) hx0), one_mul]
  · intro y x hx0 hyx
    have hb := norm_innerBilinL_smul_radialRpowGrad_le (-(k : ℝ)) (s := y) hx0
    rw [abs_neg, Nat.abs_cast, rpow_neg_sub_two_eq_inv_pow,
      inv_norm_pow_mul_norm (sub_ne_zero.mpr hyx) (k + 1)] at hb; exact hb

/-- **Lemma 3.3**: Explicit formula for
`fderiv ℝ (singularKernelIntegral ρ k) s`. -/
theorem fderiv_singularKernelIntegral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 2) (s : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (singularKernelIntegral ρ k) s =
      innerSL ℝ (-(k : ℝ) • ∫ x, ((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) • (s - x)) :=
  (hasFDerivAt_singularKernelIntegral hd hρ hk s).fderiv

/-- **Lemma 3.3**: Gradient `∇_s G_k(ρ, s)`. -/
theorem gradient_singularKernelIntegral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 2) (s : EuclideanSpace ℝ (Fin d)) :
    ∇ (singularKernelIntegral ρ k) s =
      -(k : ℝ) • ∫ x, ((‖s - x‖ ^ (k + 2))⁻¹ * ρ x) • (s - x) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_singularKernelIntegral hd hρ hk s)).gradient

/-! ### Lemma 3.4: Second Derivative (Hessian) and Laplacian of Singular Kernel Integrals -/

/-- The Hessian bilinear operator `D²_s G_k(ρ, s)` of the singular kernel integral
(`\ref{eqn: Jacobian of F(s)}`). -/
noncomputable def hessianOpSingularKernel {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  bilinOfMat (∫ x, ρ x • radialRpowHessianMat (-(k : ℝ)) (s - x))

private theorem integrable_singularKernelHessianMat {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 3) (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ρ x • radialRpowHessianMat (-(k : ℝ)) (s - x)) volume :=
  integrable_smul_radialRpowHessianMat hd hρ (k := k + 2) (by omega)
    (fun _ hz ↦ norm_radialRpowHessianMat_neg_nat k hz) s

/-- **Equation `\ref{eqn: Jacobian of F(s)}`**: Bilinear evaluation of
`hessianOpSingularKernel ρ k s` on `v, w ∈ ℝ^d`. -/
@[simp]
theorem hessianOpSingularKernel_apply {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 3) (s v w : EuclideanSpace ℝ (Fin d)) :
    hessianOpSingularKernel ρ k s v w =
      -(k : ℝ) * ∫ x, ((‖s - x‖ ^ (k + 2))⁻¹ * ⟪v, w⟫_ℝ -
        ((k : ℝ) + 2) * (‖s - x‖ ^ (k + 4))⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, w⟫_ℝ) * ρ x := by
  have hint := integrable_singularKernelHessianMat hd hρ hk s
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ v)
  have h1 : hessianOpSingularKernel ρ k s v w =
      ev (bilinOfMatL (∫ x, ρ x • radialRpowHessianMat (-(k : ℝ)) (s - x))) := rfl
  rw [h1, ← (bilinOfMatL (d := d)).integral_comp_comm hint, ← ev.integral_comp_comm
    ((bilinOfMatL (d := d)).integrable_comp hint), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hexp4 : ‖s - x‖ ^ (-(k : ℝ) - 4) = (‖s - x‖ ^ (k + 4))⁻¹ := by
    rw [show -(k : ℝ) - 4 = -((k + 4 : ℕ) : ℝ) by push_cast; ring, inv_norm_pow_eq_norm_rpow]
  dsimp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [map_smul, smul_apply, smul_apply, smul_eq_mul,
    show bilinOfMatL (radialRpowHessianMat (-(k : ℝ)) (s - x)) =
      bilinOfMat (radialRpowHessianMat (-(k : ℝ)) (s - x)) from rfl,
    bilinOfMat_radialRpowHessianMat_apply, rpow_neg_sub_two_eq_inv_pow, hexp4]
  ring

/-- **Lemma 3.4**: For an essentially bounded probability density `ρ` on `ℝ^d`
(`d ≥ 3`) and `0 ≤ k ≤ d - 3`, the second Fréchet derivative of `G_k(ρ, s)` at every `s ∈ ℝ^d`
exists and equals `hessianOpSingularKernel ρ k s`. -/
theorem hasFDerivAt_fderiv_singularKernelIntegral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 3) (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fderiv ℝ (singularKernelIntegral ρ k)) (hessianOpSingularKernel ρ k s) s := by
  have heq : fderiv ℝ (singularKernelIntegral ρ k) = fun y ↦
      ∫ x, innerBilinL (ρ x • radialRpowGrad (-(k : ℝ)) (y - x)) := by
    funext y
    rw [fderiv_singularKernelIntegral hd hρ (by omega) y,
      integral_innerBilinL_radialRpowGrad_neg_nat hd hρ (by omega) y]
  rw [heq, hessianOpSingularKernel,
    ← integral_bilinOfMat (integrable_singularKernelHessianMat hd hρ hk s)]
  refine hasFDerivAt_integral_singular (by omega) hρ (m := k + 2) (by omega) (by omega)
    (C_g := (k : ℝ)) (C_g' := (d : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) + 3)))
    (Nat.cast_nonneg k) (by positivity)
    (fun y x ↦ innerBilinL (ρ x • radialRpowGrad (-(k : ℝ)) (y - x)))
    (fun y x ↦ bilinOfMat (ρ x • radialRpowHessianMat (-(k : ℝ)) (y - x)))
    (aestronglyMeasurable_smul_radialRpowGrad hρ (-(k : ℝ)))
    (fun y ↦ (bilinOfMatL (d := d)).continuous.comp_aestronglyMeasurable
      (hρ.aestronglyMeasurable.smul (aestronglyMeasurable_radialRpowHessianMat (-(k : ℝ)) y)))
    ?_ ?_ ?_ s
  · intro y x hyx
    convert (hasFDerivAt_radialRpowGrad_sub (-(k : ℝ)) hyx).const_smul (ρ x) using 1
    · funext z; simp [map_smul]
    · rw [bilinOfMat_smul]
  · intro y x hx0 hyx
    have hb := norm_innerBilinL_smul_radialRpowGrad_le (-(k : ℝ)) (s := y) hx0
    rw [abs_neg, Nat.abs_cast, rpow_neg_sub_two_eq_inv_pow,
      inv_norm_pow_mul_norm (sub_ne_zero.mpr hyx) (k + 1)] at hb
    rw [show k + 2 - 1 = k + 1 by omega]; exact hb
  · intro y x hx0 hyx
    rw [bilinOfMat_smul, norm_smul, Real.norm_of_nonneg hx0]
    calc ρ x * ‖bilinOfMat (radialRpowHessianMat (-(k : ℝ)) (y - x))‖
        ≤ ρ x * ((d : ℝ) ^ 2 * ‖radialRpowHessianMat (-(k : ℝ)) (y - x)‖) :=
          mul_le_mul_of_nonneg_left (norm_bilinOfMat_le _) hx0
      _ ≤ ρ x * ((d : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) + 3) * (‖y - x‖ ^ (k + 2))⁻¹)) := by
          gcongr; exact norm_radialRpowHessianMat_neg_nat k (sub_ne_zero.mpr hyx)
      _ = (d : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) + 3)) * (‖y - x‖ ^ (k + 2))⁻¹ * ρ x := by ring

/-- **Equation `\ref{eqn: Proof 2.6}`**: The Laplacian of `G_k(ρ, s)` for `0 ≤ k ≤ d - 3` in
dimension `d ≥ 3` satisfies `Δ G_k(ρ, s) = -k (d - k - 2) G_{k+2}(ρ, s)`. -/
theorem laplacian_singularKernelIntegral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {k : ℕ} (hk : k ≤ d - 3) (s : EuclideanSpace ℝ (Fin d)) :
    Δ (singularKernelIntegral ρ k) s =
      -(k : ℝ) * ((d : ℝ) - (k : ℝ) - 2) * singularKernelIntegral ρ (k + 2) s := by
  have hint := integrable_singularKernelHessianMat hd hρ hk s
  rw [TauCeti.laplacian_eq_traceL, (hasFDerivAt_fderiv_singularKernelIntegral hd hρ hk s).fderiv,
    hessianOpSingularKernel, traceL_integral_bilinOfMat_radialRpowHessianMat hd (-(k : ℝ)) s hint,
    singularKernelIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hexp : ‖s - x‖ ^ (-(k : ℝ) - 2) = (‖s - x‖ ^ (k + 2))⁻¹ :=
    rpow_neg_sub_two_eq_inv_pow (s - x) k
  rw [hexp]; ring

end Papers.arxiv_2401_01628
