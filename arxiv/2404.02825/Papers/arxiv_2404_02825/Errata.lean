module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_02825.BinaryDynamics
public import Papers.arxiv_2404_02825.GrazingLimit
public import Papers.arxiv_2404_02825.MonteCarloNanbu
public import Papers.arxiv_2404_02825.NeuralFeedback
public import Papers.arxiv_2404_02825.BinaryOptimalControl
public import Papers.arxiv_2404_02825.ConsensusDARE
public import Papers.arxiv_2404_02825.NumericalModels

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Formalization Notes: Genuine-Carrier Counterexamples and Sharp Repairs (`arXiv:2404.02825v2`)

Formal verification of compiled-source statement discrepancies in Albi, Bicego, and Kalise,
*Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
modelling* (`arXiv:2404.02825v2`, `2025-07-14`), under standard Lean axioms.

## Main declarations

- **Appendix A transport & Taylor remainders**: `errataInitDensity`, `errataTransportSol`,
  `errataTransportTest`, `errata_weak_form_sign_counterexample`, `errataQuadBumpTest`,
  `errata_taylor_remainder_counterexample`.
- **Sections 4.3 & 5.3 DSDRE / Algorithm 1–2**: `errata_alg1_double_euler_counterexample`,
  `errata_dsdre_consensus_not_posDef_not_stabilizing`.
- **Sections 6.1 & 6.3 literal integrands & block matrix indexing**:
  `sznajdLiteralLine840Op`, `sznajdLiteralLine834Cost`, `sznajd_line834_line840_counterexample`,
  `stackedPairEquiv`, `quasiMorseAxLiteralStacked`, `quasiMorse_ax_literal_counterexample`.

## Source correspondence

In `main.tex`:
- Appendix A, Step 1 (`line 1217`, `\eqref{weak_form}`): `errata_weak_form_sign_counterexample`.
- Appendix A, Step 2 (`lines 1237–1238`, `\eqref{eq:app_reminder1}`) & Remark (`line 1289`,
  `\eqref{eq:app_reminder4}`): `errata_taylor_remainder_counterexample`.
- Sections 4.3 & 5.3 (`lines 610, 778`, `alg1`, `alg_data`) and Section 4.3 (`line 598`,
  consensus DARE `Π ≻ 0` & non-Schur discrepancy): `errata_alg1_double_euler_counterexample`,
  `errata_dsdre_consensus_not_posDef_not_stabilizing`.
- Section 6.1 (`lines 834, 840`) & Section 6.3 (`lines 1096–1101`):
  `sznajd_line834_line840_counterexample`, `quasiMorse_ax_literal_counterexample` (complementing
  `sznajd_line856_counterexample` and `consensus_cost_operators_counterexample` in
  `NumericalModels.lean`).

## Formalization Notes

All declarations in this module provide compiling genuine-carrier counterexamples and sharp
repairs for compiled-source discrepancies catalogued in `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace Interval

namespace Papers.arxiv_2404_02825

/-! ### 1. Appendix A, Step 1 (`\eqref{weak_form}`): Transport Sign Counterexample -/

section WeakFormSignErratum

private noncomputable abbrev errataBumpPos : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩
private noncomputable abbrev errataBumpVel :
    ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) :=
  ⟨2⁻¹, 1, by norm_num, by norm_num⟩
private noncomputable abbrev errataBumpBig : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨3, 4, by norm_num, by norm_num⟩

/-- Initial $C_c^\infty$ density on `PhaseSpace 1` supported in `ball 0 2 ×ˢ ball ![2] 1`. -/
noncomputable def errataInitDensity (z : PhaseSpace 1) : ℝ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
    (⟨2⁻¹, 1, by norm_num, by norm_num⟩ :
      ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) z.2
/-- Function-level unfolding of `errataInitDensity`. -/
theorem errataInitDensity_def : errataInitDensity = fun z : PhaseSpace 1 ↦
    (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
      (⟨2⁻¹, 1, by norm_num, by norm_num⟩ :
        ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) z.2 := rfl
/-- Pointwise evaluation of `errataInitDensity`. -/
@[simp, grind =] lemma errataInitDensity_apply (z : PhaseSpace 1) : errataInitDensity z =
    (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
      (⟨2⁻¹, 1, by norm_num, by norm_num⟩ :
        ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) z.2 := rfl

/-- Free-transport $C_c^\infty$ solution solving $\partial_t f + v \cdot \nabla_x f = 0$. -/
noncomputable def errataTransportSol (t : ℝ) (z : PhaseSpace 1) : ℝ :=
  transportPushforward t errataInitDensity z
/-- Function-level unfolding of `errataTransportSol`. -/
theorem errataTransportSol_def (t : ℝ) :
    errataTransportSol t = transportPushforward t errataInitDensity := rfl
/-- Pointwise evaluation of `errataTransportSol`. -/
@[grind =] lemma errataTransportSol_apply (t : ℝ) (z : PhaseSpace 1) :
    errataTransportSol t z = transportPushforward t errataInitDensity z := rfl

/-- Compactly supported $C_c^\infty$ test function `x₀ * χ_big(x) * χ_v(v)` on `PhaseSpace 1`. -/
noncomputable def errataTransportTest (z : PhaseSpace 1) : ℝ :=
  z.1 0 *
    (⟨3, 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
    (⟨2⁻¹, 1, by norm_num, by norm_num⟩ :
      ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) z.2
/-- Function-level unfolding of `errataTransportTest`. -/
theorem errataTransportTest_def : errataTransportTest = fun z : PhaseSpace 1 ↦ z.1 0 *
    (⟨3, 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
    (⟨2⁻¹, 1, by norm_num, by norm_num⟩ :
      ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) z.2 := rfl
/-- Pointwise evaluation of `errataTransportTest`. -/
@[simp, grind =] lemma errataTransportTest_apply (z : PhaseSpace 1) : errataTransportTest z =
    z.1 0 *
      (⟨3, 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
      (⟨2⁻¹, 1, by norm_num, by norm_num⟩ :
        ContDiffBump (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) z.2 := rfl

private lemma contDiff_errataInitDensity : ContDiff ℝ ∞ errataInitDensity :=
  ((errataBumpPos.contDiff (n := ⊤)).comp contDiff_fst).mul
    ((errataBumpVel.contDiff (n := ⊤)).comp contDiff_snd)

private lemma hasCompactSupport_errataInitDensity : HasCompactSupport errataInitDensity := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).prod
      (isCompact_closedBall (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 1)) fun z hz ↦ ?_
  rw [Function.mem_support, errataInitDensity_apply, mul_ne_zero_iff] at hz
  exact ⟨Metric.ball_subset_closedBall (errataBumpPos.support_eq ▸ hz.1),
    Metric.ball_subset_closedBall (errataBumpVel.support_eq ▸ hz.2)⟩

private lemma contDiff_errataTransportTest : ContDiff ℝ ∞ errataTransportTest := by
  have h0 : ContDiff ℝ ∞ (fun z : PhaseSpace 1 ↦ z.1 0) :=
    ContinuousLinearMap.contDiff ((EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
  rw [errataTransportTest_def]
  exact (h0.mul ((errataBumpBig.contDiff (n := ⊤)).comp contDiff_fst)).mul
    ((errataBumpVel.contDiff (n := ⊤)).comp contDiff_snd)

private lemma hasCompactSupport_errataTransportTest : HasCompactSupport errataTransportTest := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4).prod
      (isCompact_closedBall (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 1)) fun z hz ↦ ?_
  rw [Function.mem_support, errataTransportTest_apply, mul_ne_zero_iff, mul_ne_zero_iff] at hz
  exact ⟨Metric.ball_subset_closedBall (errataBumpBig.support_eq ▸ hz.1.2),
    Metric.ball_subset_closedBall (errataBumpVel.support_eq ▸ hz.2)⟩

private lemma vel_coord_gt_one_of_bumpVel_ne_zero {v : EuclideanSpace ℝ (Fin 1)}
    (hv : errataBumpVel v ≠ 0) : 1 < v 0 := by
  have hball : v ∈ Metric.ball (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 1 :=
    errataBumpVel.support_eq ▸ hv
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hle := PiLp.norm_apply_le (v - WithLp.toLp 2 ![2]) 0
  simp only [Real.norm_eq_abs, PiLp.sub_apply, Matrix.cons_val_zero] at hle
  linarith [(abs_sub_lt_iff.mp (hle.trans_lt hball)).2]

private lemma fderiv_errataTransportTest_fst_of_init_ne_zero {z : PhaseSpace 1}
    (hz : errataInitDensity z ≠ 0) :
    fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2 = z.2 0 * errataBumpVel z.2 := by
  rw [errataInitDensity_apply, mul_ne_zero_iff] at hz
  have hb : z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 := errataBumpPos.support_eq ▸ hz.1
  rw [Metric.mem_ball, dist_zero_right] at hb
  have hball : z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) errataBumpBig.rIn := by
    rw [Metric.mem_ball, dist_zero_right]; exact hb.trans (by change (2 : ℝ) < 3; norm_num)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := errataBumpVel z.2 • EuclideanSpace.proj (0 : Fin 1)
  have hev : (fun x' ↦ errataTransportTest (x', z.2)) =ᶠ[𝓝 z.1] L := by
    filter_upwards [errataBumpBig.eventuallyEq_one_of_mem_ball hball] with x' hx'
    have hx'' : errataBumpBig x' = 1 := hx'
    change x' 0 * errataBumpBig x' * errataBumpVel z.2 = errataBumpVel z.2 * x' 0
    rw [hx'', mul_one, mul_comm]
  rw [hev.fderiv_eq, L.hasFDerivAt.fderiv]
  change errataBumpVel z.2 * z.2 0 = z.2 0 * errataBumpVel z.2; rw [mul_comm]

/-- **Appendix A (`\eqref{weak_form}`, line 1217) sign counterexample and sharp repair**:
`errataTransportSol` is a `C_c^∞` solution of `\eqref{boltzmann}` with `λ = 0`
(`∂_t f + v · ∇_x f = 0`) and `errataTransportTest ∈ C_c^∞` satisfies
`d/dt ⟨f, φ⟩ - ⟨f, v · ∇_x φ⟩ = 0`, whereas the literal `\eqref{weak_form}` sum
`d/dt ⟨f, φ⟩ + ⟨f, v · ∇_x φ⟩` is strictly positive (`≠ 0`). -/
theorem errata_weak_form_sign_counterexample :
    ContDiff ℝ ∞ (errataTransportSol 0) ∧
      HasCompactSupport (errataTransportSol 0) ∧
      ContDiff ℝ ∞ errataTransportTest ∧
      HasCompactSupport errataTransportTest ∧
      (∀ t : ℝ, ∀ z : PhaseSpace 1,
        HasDerivAt (fun τ ↦ errataTransportSol τ z)
          (-fderiv ℝ (fun x' ↦ errataTransportSol t (x', z.2)) z.1 z.2) t) ∧
      HasDerivAt (fun τ ↦ ∫ z : PhaseSpace 1, errataTransportSol τ z * errataTransportTest z)
        (∫ z : PhaseSpace 1, errataTransportSol 0 z *
          fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2) 0 ∧
      (deriv (fun τ ↦ ∫ z : PhaseSpace 1, errataTransportSol τ z * errataTransportTest z) 0 -
        ∫ z : PhaseSpace 1, errataTransportSol 0 z *
          fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2 = 0) ∧
      0 < deriv (fun τ ↦ ∫ z : PhaseSpace 1, errataTransportSol τ z * errataTransportTest z) 0 +
        ∫ z : PhaseSpace 1, errataTransportSol 0 z *
          fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2 ∧
      deriv (fun τ ↦ ∫ z : PhaseSpace 1, errataTransportSol τ z * errataTransportTest z) 0 +
        ∫ z : PhaseSpace 1, errataTransportSol 0 z *
          fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2 ≠ 0 := by
  have hsol0 : errataTransportSol 0 = errataInitDensity := by
    ext z; simp [errataTransportSol_apply, transportPushforward_apply]
  have hpde : ∀ t : ℝ, ∀ z : PhaseSpace 1,
      HasDerivAt (fun τ ↦ errataTransportSol τ z)
        (-fderiv ℝ (fun x' ↦ errataTransportSol t (x', z.2)) z.1 z.2) t := fun t z ↦ by
    have hdiff_s :
        DifferentiableAt ℝ errataInitDensity ((freeTransportEquiv t).symm (z.1, z.2)) :=
      (contDiff_errataInitDensity.differentiable (by simp)).differentiableAt
    have hraw := hasDerivAt_transportPushforward (d := 1) (f := errataInitDensity)
      (x := z.1) (v := z.2) (t := t) hdiff_s
    have hdiff_x : DifferentiableAt ℝ (fun x' ↦ errataInitDensity (x', z.2)) (z.1 - t • z.2) :=
      ((contDiff_errataInitDensity.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)) (z.1 - t • z.2)
    have hchain : fderiv ℝ (fun x' ↦ errataTransportSol t (x', z.2)) z.1 =
        fderiv ℝ (fun x' ↦ errataInitDensity (x', z.2)) (z.1 - t • z.2) := by
      rw [show (fun x' ↦ errataTransportSol t (x', z.2)) =
          (fun x' ↦ errataInitDensity (x', z.2)) ∘ fun x' ↦ id x' - t • z.2 from rfl]
      exact (hdiff_x.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).sub_const (t • z.2))).fderiv
    have hraw' : HasDerivAt (fun τ ↦ errataTransportSol τ z)
        (-fderiv ℝ (fun x' ↦ errataInitDensity (x', z.2)) (z.1 - t • z.2) z.2) t := hraw
    rwa [← hchain] at hraw'
  let I₀ : ℝ := ∫ w : PhaseSpace 1, errataInitDensity w * (w.1 0 * errataBumpVel w.2)
  let I₁ : ℝ := ∫ w : PhaseSpace 1, errataInitDensity w * (w.2 0 * errataBumpVel w.2)
  have hI₀_int : Integrable (fun w : PhaseSpace 1 ↦
      errataInitDensity w * (w.1 0 * errataBumpVel w.2)) :=
    (contDiff_errataInitDensity.continuous.mul (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      continuous_fst).mul (errataBumpVel.continuous.comp
        continuous_snd))).integrable_of_hasCompactSupport
      hasCompactSupport_errataInitDensity.mul_right
  have hI₁_int : Integrable (fun w : PhaseSpace 1 ↦
      errataInitDensity w * (w.2 0 * errataBumpVel w.2)) :=
    (contDiff_errataInitDensity.continuous.mul (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      continuous_snd).mul (errataBumpVel.continuous.comp
        continuous_snd))).integrable_of_hasCompactSupport
      hasCompactSupport_errataInitDensity.mul_right
  have hcov : ∀ τ ∈ Metric.ball (0 : ℝ) (1 / 4),
      (∫ z : PhaseSpace 1, errataTransportSol τ z * errataTransportTest z) = I₀ + τ * I₁ := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
    have htrans := (measurePreserving_freeTransportEquiv_symm (d := 1) τ).integral_comp
      (freeTransportEquiv τ).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun w ↦ errataInitDensity w * errataTransportTest (freeTransportEquiv τ w))
    have hpt : ∀ w : PhaseSpace 1,
        errataInitDensity w * errataTransportTest (freeTransportEquiv τ w) =
          errataInitDensity w * (w.1 0 * errataBumpVel w.2) +
            τ * (errataInitDensity w * (w.2 0 * errataBumpVel w.2)) := fun w ↦ by
      by_cases hw : errataInitDensity w = 0
      · rw [hw, zero_mul, zero_mul, zero_mul, mul_zero, add_zero]
      · have hw' : errataBumpPos w.1 * errataBumpVel w.2 ≠ 0 := by
          simpa only [ne_eq, errataInitDensity_apply] using hw
        rw [mul_ne_zero_iff] at hw'
        have hx : ‖w.1‖ < 2 := by
          have hb : w.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
            errataBumpPos.support_eq ▸ hw'.1
          rwa [Metric.mem_ball, dist_zero_right] at hb
        have hvc : ‖(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
          rw [EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
          rw [show (2 : ℝ) ^ 2 = 2 ^ 2 from rfl, Real.sqrt_sq (by norm_num)]
        have hv : ‖w.2‖ < 3 := by
          have hb : w.2 ∈ Metric.ball (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 1 :=
            errataBumpVel.support_eq ▸ hw'.2
          rw [Metric.mem_ball, dist_eq_norm] at hb
          calc ‖w.2‖ = ‖(w.2 - (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) +
                (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ := by abel_nf
            _ ≤ ‖w.2 - (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ +
                ‖(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ := norm_add_le _ _
            _ < 1 + 2 := by linarith [hvc]
            _ = 3 := by norm_num
        have hbig : w.1 + τ • w.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖w.1 + τ • w.2‖ ≤ ‖w.1‖ + ‖τ • w.2‖ := norm_add_le _ _
            _ = ‖w.1‖ + |τ| * ‖w.2‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ 2 + (1 / 4) * 3 := add_le_add hx.le (mul_le_mul hτ.le hv.le (norm_nonneg _)
              (by norm_num))
            _ ≤ 3 := by norm_num
        rw [errataTransportTest_apply, freeTransportEquiv_apply,
          errataBumpBig.one_of_mem_closedBall hbig]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]; ring
    rw [show (fun z : PhaseSpace 1 ↦ errataTransportSol τ z * errataTransportTest z) =
        fun z ↦ (fun w ↦ errataInitDensity w * errataTransportTest (freeTransportEquiv τ w))
          ((freeTransportEquiv τ).symm z) from funext fun z ↦ by
      simp [errataTransportSol_apply, transportPushforward_apply], htrans]
    simp_rw [hpt]; rw [integral_add hI₀_int (hI₁_int.const_mul τ), integral_const_mul]
  have hI₁_eq : I₁ = ∫ z : PhaseSpace 1, errataTransportSol 0 z *
      fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2 := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    have h0 : (freeTransportEquiv (d := 1) 0).symm z = z := by simp
    by_cases hz : errataInitDensity z = 0
    · rw [errataTransportSol_apply, transportPushforward_apply, h0, hz, zero_mul, zero_mul]
    · rw [errataTransportSol_apply, transportPushforward_apply, h0,
        fderiv_errataTransportTest_fst_of_init_ne_zero hz]
  have hderiv : HasDerivAt (fun τ ↦ ∫ z : PhaseSpace 1, errataTransportSol τ z *
      errataTransportTest z) (∫ z : PhaseSpace 1, errataTransportSol 0 z *
      fderiv ℝ (fun x' ↦ errataTransportTest (x', z.2)) z.1 z.2) 0 := by
    have haff : HasDerivAt (fun τ ↦ I₀ + τ * I₁) I₁ 0 := by
      simpa only [id_eq, zero_add, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add I₀
    rw [← hI₁_eq]
    exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.ball_mem_nhds 0 (by norm_num)) hcov)
  have hI₁_pos : 0 < I₁ := by
    let U : Set (PhaseSpace 1) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ
      Metric.ball (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 2⁻¹
    have hU_vol : (volume : Measure (PhaseSpace 1)) U =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) *
          volume (Metric.ball (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 2⁻¹) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hU_lt : (volume : Measure (PhaseSpace 1)) U ≠ ⊤ := by
      rw [hU_vol]; exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
    have hU_pos : 0 < (volume : Measure (PhaseSpace 1)).real U :=
      ENNReal.toReal_pos (by
        rw [hU_vol]
        exact mul_ne_zero
          (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 one_pos).ne'
          (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 1)))
            (WithLp.toLp 2 ![2]) (by norm_num : (0 : ℝ) < 2⁻¹)).ne') hU_lt
    have hnonneg : ∀ w : PhaseSpace 1, 0 ≤ errataInitDensity w * (w.2 0 * errataBumpVel w.2) :=
      fun w ↦ by
        by_cases hw : errataBumpVel w.2 = 0
        · simp [hw]
        · have hv := vel_coord_gt_one_of_bumpVel_ne_zero hw
          rw [show errataInitDensity w * (w.2 0 * errataBumpVel w.2) =
              errataBumpPos w.1 * (w.2 0 * errataBumpVel w.2 ^ 2) by
            rw [errataInitDensity_apply]; ring]
          exact mul_nonneg errataBumpPos.nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    have honU : ∀ w ∈ U, (1 : ℝ) ≤ errataInitDensity w * (w.2 0 * errataBumpVel w.2) := by
      intro w hw
      have h1 : errataBumpPos w.1 = 1 :=
        errataBumpPos.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.1)
      have h2 : errataBumpVel w.2 = 1 :=
        errataBumpVel.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.2)
      have hv : 1 < w.2 0 := vel_coord_gt_one_of_bumpVel_ne_zero (by simp [h2])
      rw [errataInitDensity_apply, h1, h2]; linarith
    have hset : (volume : Measure (PhaseSpace 1)).real U ≤
        ∫ w in U, errataInitDensity w * (w.2 0 * errataBumpVel w.2) := by
      rw [← mul_one ((volume : Measure (PhaseSpace 1)).real U), ← smul_eq_mul,
        ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := hU_lt)) hI₁_int.integrableOn
        (measurableSet_ball.prod measurableSet_ball) honU
    exact hU_pos.trans_le
      (hset.trans (setIntegral_le_integral hI₁_int (Eventually.of_forall hnonneg)))
  refine ⟨hsol0 ▸ contDiff_errataInitDensity, hsol0 ▸ hasCompactSupport_errataInitDensity,
    contDiff_errataTransportTest, hasCompactSupport_errataTransportTest, hpde, hderiv,
    by rw [hderiv.deriv, sub_self], ?_, ?_⟩
  · rw [hderiv.deriv, ← hI₁_eq]; linarith
  · rw [hderiv.deriv, ← hI₁_eq]; linarith

end WeakFormSignErratum

/-! ### 2. Appendix A, Step 2 (`\eqref{eq:app_reminder1}` & `\eqref{eq:app_reminder4}`): Taylor -/

section TaylorRemainderErratum

private noncomputable abbrev errataQuadBumpBig : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨2, 3, by norm_num, by norm_num⟩

/-- Smooth compactly supported quadratic-plateau test function `(1/2) ‖v‖² χ(x) χ(v)` on
`PhaseSpace 1` agreeing identically with `(1/2) ‖v‖²` on `ball 0 2 ×ˢ ball 0 2`. -/
noncomputable def errataQuadBumpTest (z : PhaseSpace 1) : ℝ :=
  (2⁻¹ : ℝ) * ‖z.2‖ ^ 2 *
    (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
    (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.2
/-- Function-level unfolding of `errataQuadBumpTest`. -/
theorem errataQuadBumpTest_def : errataQuadBumpTest = fun z : PhaseSpace 1 ↦
    (2⁻¹ : ℝ) * ‖z.2‖ ^ 2 *
      (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
      (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.2 := rfl
/-- Pointwise evaluation of `errataQuadBumpTest`. -/
@[simp, grind =] lemma errataQuadBumpTest_apply (z : PhaseSpace 1) : errataQuadBumpTest z =
    (2⁻¹ : ℝ) * ‖z.2‖ ^ 2 *
      (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.1 *
      (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) z.2 := rfl

private lemma contDiff_errataQuadBumpTest : ContDiff ℝ ∞ errataQuadBumpTest :=
  (((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).mul
    ((errataQuadBumpBig.contDiff (n := ⊤)).comp contDiff_fst)).mul
    ((errataQuadBumpBig.contDiff (n := ⊤)).comp contDiff_snd))

private lemma hasCompactSupport_errataQuadBumpTest : HasCompactSupport errataQuadBumpTest := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3)) fun z hz ↦ ?_
  rw [Function.mem_support, errataQuadBumpTest_apply, mul_ne_zero_iff, mul_ne_zero_iff] at hz
  exact ⟨Metric.ball_subset_closedBall (errataQuadBumpBig.support_eq ▸ hz.1.2),
    Metric.ball_subset_closedBall (errataQuadBumpBig.support_eq ▸ hz.2)⟩

private noncomputable def quadVelModel (v : EuclideanSpace ℝ (Fin 1)) : ℝ := (2⁻¹ : ℝ) * ‖v‖ ^ 2
private noncomputable def quadFullModel (s : PhaseSpace 1) : ℝ := (2⁻¹ : ℝ) * ‖s.2‖ ^ 2

private lemma fderiv_quadVelModel (v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ quadVelModel v = innerSL ℝ v := by
  have h1 : HasFDerivAt quadVelModel ((2⁻¹ : ℝ) • (2 • innerSL ℝ v)) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_smul (2⁻¹ : ℝ)
  rw [h1.fderiv, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; norm_num

private lemma fderiv_quadFullModel (s : PhaseSpace 1) :
    fderiv ℝ quadFullModel s =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 1)) s.2).comp (ContinuousLinearMap.snd ℝ _ _) := by
  have h1 : HasFDerivAt quadFullModel
      ((2⁻¹ : ℝ) • ((2 • innerSL ℝ s.2).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) s :=
    ((hasStrictFDerivAt_norm_sq s.2).hasFDerivAt.comp s
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).hasFDerivAt).const_smul (2⁻¹ : ℝ)
  rw [h1.fderiv]; apply ContinuousLinearMap.ext; intro z
  rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', two_smul, add_apply, smul_eq_mul]; ring

private lemma errataQuadBumpTest_slice_eventuallyEq {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) :
    (fun v' ↦ errataQuadBumpTest (0, v')) =ᶠ[𝓝 v] quadVelModel := by
  have hx : errataQuadBumpBig (0 : EuclideanSpace ℝ (Fin 1)) = 1 :=
    errataQuadBumpBig.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  filter_upwards [errataQuadBumpBig.eventuallyEq_one_of_mem_ball hv] with v' hv'
  have hv'' : errataQuadBumpBig v' = 1 := hv'
  change (2⁻¹ : ℝ) * ‖v'‖ ^ 2 * errataQuadBumpBig 0 * errataQuadBumpBig v' =
    (2⁻¹ : ℝ) * ‖v'‖ ^ 2
  rw [hx, hv'', mul_one, mul_one]

private lemma errataQuadBumpTest_eventuallyEq {s : PhaseSpace 1}
    (hs : s ∈ Metric.ball (0 : PhaseSpace 1) 2) :
    errataQuadBumpTest =ᶠ[𝓝 s] quadFullModel := by
  have hs_prod : s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hs
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hs.1,
      by simpa [Metric.mem_ball, dist_zero_right] using hs.2⟩
  filter_upwards [(errataQuadBumpBig.eventuallyEq_one_of_mem_ball hs_prod.1).prod_nhds
    (errataQuadBumpBig.eventuallyEq_one_of_mem_ball hs_prod.2)] with z hz
  have hz1 : errataQuadBumpBig z.1 = 1 := hz.1
  have hz2 : errataQuadBumpBig z.2 = 1 := hz.2
  change (2⁻¹ : ℝ) * ‖z.2‖ ^ 2 * errataQuadBumpBig z.1 * errataQuadBumpBig z.2 =
    (2⁻¹ : ℝ) * ‖z.2‖ ^ 2
  rw [hz1, hz2, mul_one, mul_one]

/-- **Appendix A (`\eqref{eq:app_reminder1}`, lines 1237–1238 & `\eqref{eq:app_reminder4}`,
line 1289) Taylor remainder counterexample and sharp repair**: for `errataQuadBumpTest ∈ C_c^∞`
and `w = toLp 2 ![1 / 2]`, the literal subtracted-Hessian remainder vanishes for every
`θ ∈ Set.Icc 0 1` in both velocity and full phase space, whereas `velTaylorRemainder` and
`fullStateVelTaylorRemainder` equal `1 / 8 ≠ 0`, matching the repaired `(1 / 2) * D²` Lagrange
formula. -/
theorem errata_taylor_remainder_counterexample :
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    ContDiff ℝ ∞ errataQuadBumpTest ∧
      HasCompactSupport errataQuadBumpTest ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (iteratedFDeriv ℝ 2 (fun v' ↦ errataQuadBumpTest (0, v')) 0 -
          iteratedFDeriv ℝ 2 (fun v' ↦ errataQuadBumpTest (0, v')) ((1 - θ) • w + θ • 0))
          ![w, w] = 0) ∧
      velTaylorRemainder errataQuadBumpTest 0 0 w = 1 / 8 ∧
      velTaylorRemainder errataQuadBumpTest 0 0 w ≠ 0 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fun v' ↦ errataQuadBumpTest (0, v')) ((1 - θ) • w)
          ![w, w] = velTaylorRemainder errataQuadBumpTest 0 0 w) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (iteratedFDeriv ℝ 2 errataQuadBumpTest (0, 0) -
          iteratedFDeriv ℝ 2 errataQuadBumpTest ((1 - θ) • (0, 0) + θ • (0, w)))
          ![(0, w), (0, w)] = 0) ∧
      fullStateVelTaylorRemainder errataQuadBumpTest (0, 0) (0, w) = 1 / 8 ∧
      fullStateVelTaylorRemainder errataQuadBumpTest (0, 0) (0, w) ≠ 0 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 errataQuadBumpTest ((1 - θ) • (0, 0) + θ • (0, w))
          ![(0, w), (0, w)] = fullStateVelTaylorRemainder errataQuadBumpTest (0, 0) (0, w)) := by
  intro w
  have hw_sq : ‖w‖ ^ 2 = 1 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [w, Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]; norm_num
  have hw_norm : ‖w‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [w, Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    rw [show (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 from rfl, Real.sqrt_sq (by norm_num)]
  have hw_ball : ∀ v : EuclideanSpace ℝ (Fin 1), v ∈ Metric.ball 0 2 →
      iteratedFDeriv ℝ 2 (fun v' ↦ errataQuadBumpTest (0, v')) v ![w, w] = 1 / 4 := fun v hv ↦ by
    rw [((errataQuadBumpTest_slice_eventuallyEq hv).iteratedFDeriv ℝ 2).eq_of_nhds,
      iteratedFDeriv_two_apply, show fderiv ℝ quadVelModel = innerSL ℝ from
        funext fderiv_quadVelModel,
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt.fderiv]
    change inner ℝ w w = 1 / 4; rw [real_inner_self_eq_norm_sq, hw_sq]
  have hs_ball : ∀ s : PhaseSpace 1, s ∈ Metric.ball 0 2 →
      iteratedFDeriv ℝ 2 errataQuadBumpTest s ![(0, w), (0, w)] = 1 / 4 := fun s hs ↦ by
    let L : PhaseSpace 1 →L[ℝ] (PhaseSpace 1 →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ (PhaseSpace 1) (EuclideanSpace ℝ (Fin 1)) ℝ).flip
        (ContinuousLinearMap.snd ℝ _ _)).comp
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))).comp (ContinuousLinearMap.snd ℝ _ _))
    have hfn : fderiv ℝ quadFullModel = L := funext fun z ↦ by rw [fderiv_quadFullModel z]; rfl
    rw [((errataQuadBumpTest_eventuallyEq hs).iteratedFDeriv ℝ 2).eq_of_nhds,
      iteratedFDeriv_two_apply, hfn, L.hasFDerivAt.fderiv]
    change inner ℝ w w = 1 / 4; rw [real_inner_self_eq_norm_sq, hw_sq]
  have hv_mem : ∀ c : ℝ, |c| ≤ 1 → c • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    fun c hc ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hw_norm]; linarith
  have hs_mem : ∀ c : ℝ, |c| ≤ 1 → c • (0, w) ∈ Metric.ball (0 : PhaseSpace 1) 2 :=
    fun c hc ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, Prod.norm_def,
        norm_zero, hw_norm, max_eq_right (by norm_num)]; linarith
  have hvel_rem : velTaylorRemainder errataQuadBumpTest 0 0 w = 1 / 8 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball 0 2 :=
      Metric.mem_ball_self (by norm_num)
    have hfd : fderiv ℝ (fun v' ↦ errataQuadBumpTest (0, v')) 0 = 0 := by
      rw [(errataQuadBumpTest_slice_eventuallyEq h0).fderiv_eq, fderiv_quadVelModel, map_zero]
    rw [velTaylorRemainder_apply, zero_add, hfd, zero_apply, sub_zero,
      (errataQuadBumpTest_slice_eventuallyEq h0).eq_of_nhds,
      (errataQuadBumpTest_slice_eventuallyEq (by simpa using hv_mem 1 (by norm_num))).eq_of_nhds,
      quadVelModel, quadVelModel, hw_sq]
    norm_num
  have hfull_rem : fullStateVelTaylorRemainder errataQuadBumpTest (0, 0) (0, w) = 1 / 8 := by
    have h0 : ((0, 0) : PhaseSpace 1) ∈ Metric.ball 0 2 := Metric.mem_ball_self (by norm_num)
    have hfd : fderiv ℝ errataQuadBumpTest (0, 0) = 0 := by
      rw [(errataQuadBumpTest_eventuallyEq h0).fderiv_eq, fderiv_quadFullModel]; simp
    rw [fullStateVelTaylorRemainder_apply,
      show ((0, 0) : PhaseSpace 1) + (0, w) = (0, w) by ext <;> simp, hfd, zero_apply, sub_zero,
      (errataQuadBumpTest_eventuallyEq h0).eq_of_nhds,
      (errataQuadBumpTest_eventuallyEq (by simpa using hs_mem 1 (by norm_num))).eq_of_nhds,
      quadFullModel, quadFullModel, hw_sq]
    norm_num
  refine ⟨contDiff_errataQuadBumpTest, hasCompactSupport_errataQuadBumpTest, ?_, hvel_rem,
    by rw [hvel_rem]; norm_num, ?_, ?_, hfull_rem, by rw [hfull_rem]; norm_num, ?_⟩
  · intro θ hθ
    have hθ1 : |1 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    simp only [smul_zero, add_zero, sub_apply]
    rw [hw_ball 0 (Metric.mem_ball_self (by norm_num)), hw_ball ((1 - θ) • w) (hv_mem _ hθ1),
      sub_self]
  · intro θ hθ
    have hθ1 : |1 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [hw_ball ((1 - θ) • w) (hv_mem _ hθ1), hvel_rem]; norm_num
  · intro θ hθ
    have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [sub_apply, show (1 - θ) • ((0, 0) : PhaseSpace 1) + θ • (0, w) = θ • (0, w) by
      ext <;> simp, hs_ball (0, 0) (Metric.mem_ball_self (by norm_num)),
      hs_ball (θ • (0, w)) (hs_mem _ hθ1), sub_self]
  · intro θ hθ
    have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [show (1 - θ) • ((0, 0) : PhaseSpace 1) + θ • (0, w) = θ • (0, w) by ext <;> simp,
      hs_ball (θ • (0, w)) (hs_mem _ hθ1), hfull_rem]
    norm_num

end TaylorRemainderErratum

/-! ### 3. Sections 4.3 & 5.3 (`alg1`, `alg_data`): Double Forward Euler Counterexample -/

section Alg1DoubleEulerErratum

/-- **Sections 4.3 `alg1` (line 610) & 5.3 `alg_data` (line 778) double Forward Euler
counterexample and sharp repair**: on the `d = 2` Cucker–Smale binary system with `Δt = 1 / 10`
and unique pointwise stabilizing DSDRE solution `P_fn`, `alg1Step` (`A s + B u`) reproduces the
exact `\eqref{tilde_din}` Forward Euler post-interaction state whereas `alg1LiteralStep`
(`s + Δt • (A s + B u)`) does not (`111 / 100 ≠ 11 / 10` in the first position coordinate). -/
theorem errata_alg1_double_euler_counterexample :
    let Δt : ℝ := 1 / 10
    let A_mat : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ) → _ := fun z ↦
      binaryFullStateMat (cuckerSmaleKernel (d := 2)) Δt
        (fun i ↦ z (Sum.inl (0, i))) (fun i ↦ z (Sum.inl (1, i)))
    let B_mat : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ) → _ := fun _ ↦
      binaryFullControlMat Δt
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let v₀ : Fin 2 → ℝ := fun _ ↦ 1
    let v_star₀ : Fin 2 → ℝ := fun _ ↦ -1
    let s₀ := Sum.elim (pairVec witnessPosA witnessPosB) (pairVec v₀ v_star₀)
    ∃ P_fn : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ) →
        Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ,
      IsPointwiseStabilizingDSDRE Set.univ A_mat B_mat 1 R P_fn ∧
      (∀ z, (P_fn z).PosDef) ∧
      (∀ P_fn', IsPointwiseStabilizingDSDRE Set.univ A_mat B_mat 1 R P_fn' →
        ∀ z, P_fn' z = P_fn z) ∧
      let u := sdreFeedback A_mat B_mat R P_fn s₀
      let u₀ : Fin 2 → ℝ := fun i ↦ u (0, i)
      let u_star₀ : Fin 2 → ℝ := fun i ↦ u (1, i)
      let eulerState := Sum.elim
        (pairVec (fun i ↦ witnessPosA i + Δt * v₀ i) (fun i ↦ witnessPosB i + Δt * v_star₀ i))
        (pairVec
          (fun i ↦ v₀ i + Δt * (cuckerSmaleKernel witnessPosA witnessPosB *
            (v_star₀ i - v₀ i) + u₀ i))
          (fun i ↦ v_star₀ i + Δt * (cuckerSmaleKernel witnessPosB witnessPosA *
            (v₀ i - v_star₀ i) + u_star₀ i)))
      alg1Step A_mat B_mat R P_fn s₀ = eulerState ∧
      alg1LiteralStep A_mat B_mat R P_fn Δt s₀ ≠ eulerState ∧
      alg1LiteralStep A_mat B_mat R P_fn Δt s₀ ≠ alg1Step A_mat B_mat R P_fn s₀ := by
  intro Δt A_mat B_mat R v₀ v_star₀ s₀
  obtain ⟨P_fn, hdsdre, hpd, huniq⟩ := existsUnique_sdre_of_posDef_smul_one
    (c := (1 : ℝ)) Set.univ A_mat B_mat one_pos
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100))
    (fun z _ ↦ isControllable_binaryFullStateMat (cuckerSmaleKernel (d := 2)) (by norm_num) _ _)
  refine ⟨P_fn, by simpa only [one_smul] using hdsdre, fun z ↦ hpd z (Set.mem_univ z),
    fun P_fn' hP' z ↦ huniq P_fn' (by simpa only [one_smul] using hP') z (Set.mem_univ z), ?_⟩
  intro u u₀ u_star₀ eulerState
  have hs_x0 : (fun i ↦ s₀ (Sum.inl (0, i))) = witnessPosA := funext fun _ ↦ rfl
  have hs_x1 : (fun i ↦ s₀ (Sum.inl (1, i))) = witnessPosB := funext fun _ ↦ rfl
  have hu_eq : u = pairVec u₀ u_star₀ := by ext ⟨a, i⟩; fin_cases a <;> rfl
  have halg1 : alg1Step A_mat B_mat R P_fn s₀ = eulerState := by
    change A_mat s₀ *ᵥ s₀ + B_mat s₀ *ᵥ u = eulerState
    dsimp only [A_mat, B_mat, s₀, eulerState]
    rw [hs_x0, hs_x1, hu_eq]
    exact binaryFullStateMat_mulVec_add_eq (cuckerSmaleKernel (d := 2)) Δt
      witnessPosA witnessPosB v₀ v_star₀ u₀ u_star₀
  have hne : alg1LiteralStep A_mat B_mat R P_fn Δt s₀ ≠ alg1Step A_mat B_mat R P_fn s₀ := by
    intro heq
    have hc := congrFun heq (Sum.inl (0, 0))
    rw [alg1LiteralStep_def] at hc
    dsimp only at hc
    rw [halg1] at hc
    have hwa : witnessPosA 0 = 1 := by change ((0 : Fin 2) : ℝ) + 1 = 1; norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s₀, eulerState, Sum.elim_inl,
      pairVec_zero, hwa, v₀, Δt] at hc
    norm_num at hc
  exact ⟨halg1, halg1 ▸ hne, hne⟩

end Alg1DoubleEulerErratum

/-! ### 4. Section 4.3 (`line 598`): Consensus DSDRE Non-`PosDef` / Non-Stabilizing Erratum -/

section ConsensusDSDREErratum

/-- **Section 4.3 (`line 598`) consensus DSDRE non-`PosDef` / non-stabilizing disproof**:
for the genuine `d = 2` Cucker–Smale binary system with velocity-consensus cost
`Q = fromBlocks 0 0 0 ((1 / 2) • (1 - pairAvgProjMat 2))` and `R = (1 / 200) • 1`,
1. No `P_mat : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) _ ℝ` satisfies
   `Matrix.IsStabilizingDARE A B Q R P_mat`;
2. No `PosSemidef` solution `P_mat` of `Matrix.riccatiStep A B Q R P_mat = P_mat` is `PosDef`;
3. Even on the reduced `2d` velocity subsystem, `Matrix.IsStabilizingDARE` is uninhabited;
4. The positive-semidefinite `consensusBinaryRiccatiSol` solves `Matrix.riccatiStep` and drives
   `v_k - v_*k → 0` while achieving the minimal infinite-horizon consensus cost. -/
theorem errata_dsdre_consensus_not_posDef_not_stabilizing :
    let d := 2; let Δt : ℝ := 1 / 10; let γ : ℝ := 1 / 100
    let P := cuckerSmaleKernel (d := d)
    let A := binaryFullStateMat P Δt witnessPosA witnessPosB
    let B := binaryFullControlMat (d := d) Δt
    let Q_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := (1 / 2 : ℝ) • (1 - pairAvgProjMat d)
    let Q := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) 0 0 Q_v
    let R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := (γ / 2 : ℝ) • 1
    let A_v := (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
      Δt • binaryInteractionBlock P witnessPosA witnessPosB
    let B_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Δt • 1
    (∀ P_mat, ¬ Matrix.IsStabilizingDARE A B Q R P_mat) ∧
      (∀ P_mat, P_mat.PosSemidef → Matrix.riccatiStep A B Q R P_mat = P_mat → ¬ P_mat.PosDef) ∧
      (∀ P_v, ¬ Matrix.IsStabilizingDARE A_v B_v Q_v R P_v) ∧
      let P_sol := consensusBinaryRiccatiSol (P witnessPosA witnessPosB) Δt γ d
      let v₀ : Fin d → ℝ := fun _ ↦ 1
      let v_star₀ : Fin d → ℝ := fun _ ↦ -1
      let s₀ := Sum.elim (pairVec witnessPosA witnessPosB) (pairVec v₀ v_star₀)
      P_sol ≠ 0 ∧ P_sol.PosSemidef ∧ Matrix.riccatiStep A B Q R P_sol = P_sol ∧
        Tendsto (fun k : ℕ ↦ fun i : Fin d ↦
          alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k (Sum.inr (0, i)) -
          alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k (Sum.inr (1, i)))
          atTop (𝓝 0) := by
  intro d Δt γ P A B Q_v Q R A_v B_v
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num [γ])
  obtain ⟨hne, hpsd, -, -, hdare, -, hdiff_lim, -⟩ := witness_binaryFull_consensus_dsdre_alg1
  refine ⟨fun P_mat ↦ binaryFull_not_isStabilizingDARE (by decide : 0 < d) P Δt _ _ Q_v hR P_mat,
    fun P_mat hP_psd hP_dare ↦
      binaryFull_not_posDef_of_riccatiStep (by decide : 0 < d) P (by norm_num : Δt ≠ 0)
        _ _ Q_v hR hP_psd hP_dare,
    fun P_v ↦ binaryVelocity_consensus_not_isStabilizingDARE (by decide : 0 < d) P Δt _ _ hR P_v,
    hne, hpsd, hdare, hdiff_lim⟩

end ConsensusDSDREErratum

/-! ### 5. Section 6.1 (`lines 834, 840`): Literal Sznajd Mean-Field Counterexamples -/

section SznajdMeanFieldErratum

/-- Literal line-840 mean-field interaction operator `\int_Ω P(x, x_*)(x_* - x) f(t, x) dx_*`
using `f(t, x)` instead of `f(t, x_*)`. -/
noncomputable def sznajdLiteralLine840Op (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ x_star in Ω, sznajdKernel β x x_star * (x_star - x) * f t x
theorem sznajdLiteralLine840Op_def (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) :
    sznajdLiteralLine840Op β Ω f =
      fun t x ↦ ∫ x_star in Ω, sznajdKernel β x x_star * (x_star - x) * f t x := rfl
@[simp, grind =] lemma sznajdLiteralLine840Op_apply (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ)
    (t x : ℝ) : sznajdLiteralLine840Op β Ω f t x =
      ∫ x_star in Ω, sznajdKernel β x x_star * (x_star - x) * f t x := rfl

/-- Literal `\eqref{test0mf}` cost integral (line 834) printing `f(t, x_*)` inside `dx`. -/
noncomputable def sznajdLiteralLine834Cost (T γ xBar : ℝ) (Ω : Set ℝ)
    (f u : ℝ → ℝ → ℝ) (t x_star : ℝ) : ℝ :=
  ∫ _τ in Set.Icc 0 T, ∫ x in Ω, ((x - xBar) ^ 2 + γ * u t x ^ 2) * f t x_star
theorem sznajdLiteralLine834Cost_def (T γ xBar : ℝ) (Ω : Set ℝ) (f u : ℝ → ℝ → ℝ) :
    sznajdLiteralLine834Cost T γ xBar Ω f u = fun t x_star ↦
      ∫ _τ in Set.Icc 0 T, ∫ x in Ω, ((x - xBar) ^ 2 + γ * u t x ^ 2) * f t x_star := rfl
@[simp, grind =] lemma sznajdLiteralLine834Cost_apply (T γ xBar : ℝ) (Ω : Set ℝ)
    (f u : ℝ → ℝ → ℝ) (t x_star : ℝ) : sznajdLiteralLine834Cost T γ xBar Ω f u t x_star =
      ∫ _τ in Set.Icc 0 T, ∫ x in Ω, ((x - xBar) ^ 2 + γ * u t x ^ 2) * f t x_star := rfl

private lemma intervalIntegral_Icc_eq {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Set.Icc a b, g x) = ∫ x in a..b, g x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- **Section 6.1 (`lines 834, 840`) Sznajd mean-field integrand counterexamples**:
on the probability density `f(t, x) = (x + 1) / 2` over `Ω = [-1, 1]` with `β = -1`:
1. Literal line 840 evaluates to `0` at `x = 0` and `9 / 16` at `x = 1 / 2`, differing from
   repaired `sznajdMeanFieldOp` (`-1 / 3` at `0` and `1 / 8` at `1 / 2`);
2. Literal `\eqref{test0mf}` (line 834) evaluates to `7 / 10` at free parameter `x_* = 1` vs `0`
   at `x_* = -1`, both distinct from `sznajdMeanFieldCost = 7 / 20`. -/
theorem sznajd_line834_line840_counterexample :
    let Ω : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f : ℝ → ℝ → ℝ := fun _ x ↦ (x + 1) / 2
    let u : ℝ → ℝ → ℝ := fun _ x ↦ x
    (∫ x in Ω, f 0 x = 1) ∧ (∀ x ∈ Ω, 0 ≤ f 0 x) ∧
      sznajdLiteralLine840Op (-1) Ω f 0 0 = 0 ∧
      sznajdMeanFieldOp (-1) Ω f 0 0 = -1 / 3 ∧
      sznajdLiteralLine840Op (-1) Ω f 0 0 ≠ sznajdMeanFieldOp (-1) Ω f 0 0 ∧
      sznajdLiteralLine840Op (-1) Ω f 0 (1 / 2) = 9 / 16 ∧
      sznajdMeanFieldOp (-1) Ω f 0 (1 / 2) = 1 / 8 ∧
      sznajdLiteralLine840Op (-1) Ω f 0 (1 / 2) ≠ sznajdMeanFieldOp (-1) Ω f 0 (1 / 2) ∧
      sznajdLiteralLine834Cost 1 (1 / 20) 0 Ω f u 0 1 ≠
        sznajdLiteralLine834Cost 1 (1 / 20) 0 Ω f u 0 (-1) ∧
      sznajdLiteralLine834Cost 1 (1 / 20) 0 Ω f u 0 (-1) ≠
        sznajdMeanFieldCost 1 (1 / 20) 0 Ω f u := by
  intro Ω f u
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hvol : ∫ _x in (-1 : ℝ)..1, (1 : ℝ) = 2 := by simp; norm_num
  have hx1 : ∫ x in (-1 : ℝ)..1, x = 0 := by simp
  have hx2 : ∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3 := by simp; norm_num
  have hx3 : ∫ x in (-1 : ℝ)..1, x ^ 3 = 0 := by simp; norm_num
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ x) volume (-1) 1 :=
    continuous_id.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume (-1) 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ x ^ 3) volume (-1) 1 :=
    (continuous_pow 3).intervalIntegrable _ _
  have hf_int : ∫ x in Ω, f 0 x = 1 := by
    rw [intervalIntegral_Icc_eq hab,
      show (fun x : ℝ ↦ f 0 x) = fun x ↦ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (1 : ℝ) by
        funext x; dsimp only [f]; ring,
      intervalIntegral.integral_add (hi1.const_mul _) (hi0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hx1, hvol]
    norm_num
  have hlit0 : sznajdLiteralLine840Op (-1) Ω f 0 0 = 0 := by
    rw [sznajdLiteralLine840Op_apply, intervalIntegral_Icc_eq hab]
    have hfun : (fun x_star : ℝ ↦ sznajdKernel (-1) 0 x_star * (x_star - 0) * f 0 0) =
        fun x_star ↦ (-1 / 2 : ℝ) * x_star := by
      funext x_star; simp [sznajdKernel_apply, f]; ring
    rw [hfun, intervalIntegral.integral_const_mul, hx1, mul_zero]
  have hrep0 : sznajdMeanFieldOp (-1) Ω f 0 0 = -1 / 3 := by
    rw [sznajdMeanFieldOp_apply, intervalIntegral_Icc_eq hab]
    have hfun : (fun x_star : ℝ ↦ sznajdKernel (-1) 0 x_star * (x_star - 0) * f 0 x_star) =
        fun x_star ↦ (-1 / 2 : ℝ) * x_star ^ 2 + (-1 / 2 : ℝ) * x_star := by
      funext x_star; simp [sznajdKernel_apply, f]; ring
    rw [hfun, intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hx2, hx1]
    norm_num
  have hlitHalf : sznajdLiteralLine840Op (-1) Ω f 0 (1 / 2) = 9 / 16 := by
    rw [sznajdLiteralLine840Op_apply, intervalIntegral_Icc_eq hab]
    have hfun : (fun x_star : ℝ ↦
        sznajdKernel (-1) (1 / 2) x_star * (x_star - 1 / 2) * f 0 (1 / 2)) =
        fun x_star ↦ (-9 / 16 : ℝ) * x_star + (9 / 32 : ℝ) * (1 : ℝ) := by
      funext x_star; simp [sznajdKernel_apply, f]; ring
    rw [hfun, intervalIntegral.integral_add (hi1.const_mul _) (hi0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hx1, hvol]
    norm_num
  have hrepHalf : sznajdMeanFieldOp (-1) Ω f 0 (1 / 2) = 1 / 8 := by
    rw [sznajdMeanFieldOp_apply, intervalIntegral_Icc_eq hab]
    have hfun : (fun x_star : ℝ ↦
        sznajdKernel (-1) (1 / 2) x_star * (x_star - 1 / 2) * f 0 x_star) =
        fun x_star ↦ (-3 / 8 : ℝ) * x_star ^ 2 + ((-3 / 16 : ℝ) * x_star +
          (3 / 16 : ℝ) * (1 : ℝ)) := by
      funext x_star; simp only [sznajdKernel_apply, f]; ring
    rw [hfun, intervalIntegral.integral_add (hi2.const_mul _)
        ((hi1.const_mul _).add (hi0.const_mul _)),
      intervalIntegral.integral_add (hi1.const_mul _) (hi0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hx2, hx1, hvol]
    norm_num
  have hcost1 : sznajdLiteralLine834Cost 1 (1 / 20) 0 Ω f u 0 1 = 7 / 10 := by
    rw [sznajdLiteralLine834Cost_apply, intervalIntegral_Icc_eq hab]
    have hfun : (fun x : ℝ ↦ ((x - 0) ^ 2 + (1 / 20 : ℝ) * u 0 x ^ 2) * f 0 1) =
        fun x ↦ (21 / 20 : ℝ) * x ^ 2 := by
      funext x; dsimp only [f, u]; ring
    rw [hfun, intervalIntegral.integral_const_mul, hx2, intervalIntegral_Icc_eq zero_le_one]
    simp; norm_num
  have hcostNeg1 : sznajdLiteralLine834Cost 1 (1 / 20) 0 Ω f u 0 (-1) = 0 := by
    simp [sznajdLiteralLine834Cost_apply, f]
  have hcostTrue : sznajdMeanFieldCost 1 (1 / 20) 0 Ω f u = 7 / 20 := by
    rw [sznajdMeanFieldCost_apply, intervalIntegral_Icc_eq zero_le_one]
    have hinner : ∫ x in Ω, ((x - 0) ^ 2 + (1 / 20 : ℝ) * u 0 x ^ 2) * f 0 x = 7 / 20 := by
      rw [intervalIntegral_Icc_eq hab]
      have hfun : (fun x : ℝ ↦ ((x - 0) ^ 2 + (1 / 20 : ℝ) * u 0 x ^ 2) * f 0 x) =
          fun x ↦ (21 / 40 : ℝ) * x ^ 3 + (21 / 40 : ℝ) * x ^ 2 := by
        funext x; dsimp only [f, u]; ring
      rw [hfun, intervalIntegral.integral_add (hi3.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hx3, hx2]
      norm_num
    have hconst : (fun t : ℝ ↦ ∫ x in Ω, ((x - 0) ^ 2 + (1 / 20 : ℝ) * u t x ^ 2) * f t x) =
        fun _ ↦ 7 / 20 := by
      funext t; simpa [f, u] using hinner
    rw [hconst]; simp
  refine ⟨hf_int, fun x hx ↦ by dsimp only [f]; linarith [hx.1],
    hlit0, hrep0, by rw [hlit0, hrep0]; norm_num,
    hlitHalf, hrepHalf, by rw [hlitHalf, hrepHalf]; norm_num,
    by rw [hcost1, hcostNeg1]; norm_num,
    by rw [hcostNeg1, hcostTrue]; norm_num⟩

end SznajdMeanFieldErratum

/-! ### 6. Section 6.3 (`lines 1096–1101`): Quasi-Morse `A_x` Block-Indexing Counterexample -/

section QuasiMorseIndexErratum

/-- Index equivalence identifying stacked agent pairs `(x, x_*)` on `Fin 2 × Fin d` with
`Fin (2 * d)`. -/
def stackedPairEquiv {d : ℕ} : Fin (2 * d) ≃ Fin 2 × Fin d where
  toFun i := if h : i.val < d then (0, ⟨i.val, h⟩) else (1, ⟨i.val - d, by omega⟩)
  invFun p := if p.1 = 0 then ⟨p.2.val, by omega⟩ else ⟨d + p.2.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < d
    · simp [h]
    · simp only [h, ↓reduceDIte, one_ne_zero, ↓reduceIte]
      ext; exact Nat.add_sub_cancel' (not_lt.mp h)
  right_inv := by
    rintro ⟨a, j⟩
    fin_cases a
    · simp [j.isLt]
    · simp [show ¬(d + j.val < d) by omega]
@[simp, grind =] lemma stackedPairEquiv_symm_zero {d : ℕ} (j : Fin d) :
    ((stackedPairEquiv (d := d)).symm (0, j) : ℕ) = (j : ℕ) := by
  simp [stackedPairEquiv]
@[simp, grind =] lemma stackedPairEquiv_symm_one {d : ℕ} (j : Fin d) :
    ((stackedPairEquiv (d := d)).symm (1, j) : ℕ) = d + (j : ℕ) := by
  simp [stackedPairEquiv]

/-- Literal tridiagonal `j = i ± 1` formula from `lines 1096–1101` transferred to stacked pairs
`Fin 2 × Fin d`. -/
def quasiMorseAxLiteralStacked {d : ℕ} (px : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun p q ↦
    let i := (stackedPairEquiv.symm p : ℕ)
    let j := (stackedPairEquiv.symm q : ℕ)
    if i = j then -px
    else if (i % 2 = 0 ∧ j = i + 1) ∨ (i % 2 = 1 ∧ i = j + 1) then px
    else 0
theorem quasiMorseAxLiteralStacked_def {d : ℕ} (px : ℝ) :
    quasiMorseAxLiteralStacked (d := d) px = Matrix.of fun p q ↦
      let i := (stackedPairEquiv.symm p : ℕ)
      let j := (stackedPairEquiv.symm q : ℕ)
      if i = j then -px
      else if (i % 2 = 0 ∧ j = i + 1) ∨ (i % 2 = 1 ∧ i = j + 1) then px
      else 0 := rfl
@[simp, grind =] lemma quasiMorseAxLiteralStacked_apply {d : ℕ} (px : ℝ) (p q : Fin 2 × Fin d) :
    quasiMorseAxLiteralStacked (d := d) px p q =
      let i := (stackedPairEquiv.symm p : ℕ)
      let j := (stackedPairEquiv.symm q : ℕ)
      if i = j then -px
      else if (i % 2 = 0 ∧ j = i + 1) ∨ (i % 2 = 1 ∧ i = j + 1) then px
      else 0 := rfl

/-- **Section 6.3 (`lines 1096–1101`) quasi-Morse `A_x` block-indexing counterexample**:
at the `d = 3` Test 3 parameters (`C = 3 / 5`, `p = 3 / 2`, `l = 1 / 2`) with `x = (1, 0, 0)`,
`x_* = 0` (`px < 0`), the true stacked interaction block annihilates equal positions `(e₀, e₀)`
(`A_rep *ᵥ pairVec e₀ e₀ = 0`), whereas the literal adjacent-index formula couples coordinate
`(0, 0)` of agent 1 to coordinate `(0, 1)` of agent 1, failing to annihilate `(e₀, e₀)`. -/
theorem quasiMorse_ax_literal_counterexample :
    let d := 3
    let C : ℝ := 3 / 5; let p : ℝ := 3 / 2; let l : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![1, 0, 0]
    let x_star : EuclideanSpace ℝ (Fin d) := 0
    let px := quasiMorsePosKernel C p l x x_star
    let A_rep := binaryInteractionBlock (fun a b ↦ quasiMorsePosKernel C p l
      (WithLp.toLp 2 a) (WithLp.toLp 2 b)) x.ofLp x_star.ofLp
    let A_lit := quasiMorseAxLiteralStacked (d := d) px
    let e0 : Fin d → ℝ := fun i ↦ if i = 0 then 1 else 0
    px < 0 ∧
      A_rep *ᵥ pairVec e0 e0 = 0 ∧
      (A_lit *ᵥ pairVec e0 e0) (0, 0) = -px ∧
      (A_lit *ᵥ pairVec e0 e0) (0, 0) ≠ 0 ∧
      (A_lit *ᵥ pairVec e0 e0) (0, 1) = px ∧
      A_lit ≠ A_rep := by
  intro d C p l x x_star px A_rep A_lit e0
  have hlt : px < 0 := witness_quasiMorse_test3.2.1
  have hrep : A_rep *ᵥ pairVec e0 e0 = 0 := by
    ext ⟨a, i⟩
    rw [show A_rep *ᵥ pairVec e0 e0 = pairVec _ _ from
      binaryInteractionBlock_mulVec_pairVec _ x.ofLp x_star.ofLp e0 e0]
    fin_cases a <;> simp
  have hs00 : ((stackedPairEquiv (d := 3)).symm (0, (0 : Fin 3)) : ℕ) = 0 :=
    stackedPairEquiv_symm_zero 0
  have hs01 : ((stackedPairEquiv (d := 3)).symm (0, (1 : Fin 3)) : ℕ) = 1 :=
    stackedPairEquiv_symm_zero 1
  have hs10 : ((stackedPairEquiv (d := 3)).symm (1, (0 : Fin 3)) : ℕ) = 3 :=
    stackedPairEquiv_symm_one 0
  have h00 : (A_lit *ᵥ pairVec e0 e0) (0, 0) = -px := by
    dsimp only [A_lit, e0, d]
    simp only [quasiMorseAxLiteralStacked_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      pairVec_zero, pairVec_one, Fin.isValue, mul_ite, mul_one, mul_zero,
      ↓reduceIte, hs00, hs10]
    norm_num
  have h01 : (A_lit *ᵥ pairVec e0 e0) (0, 1) = px := by
    dsimp only [A_lit, e0, d]
    simp only [quasiMorseAxLiteralStacked_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      pairVec_zero, pairVec_one, Fin.isValue, mul_ite, mul_one, mul_zero,
      ↓reduceIte, hs01, hs00, hs10]
    norm_num
  have hne : A_lit ≠ A_rep := fun h ↦ by
    have hv := congrArg (· *ᵥ pairVec e0 e0) h
    rw [hrep] at hv
    have hc := congrFun hv (0, 0)
    rw [h00] at hc
    simp only [Pi.zero_apply, neg_eq_zero] at hc
    exact hlt.ne hc
  exact ⟨hlt, hrep, h00, h00 ▸ neg_ne_zero.mpr hlt.ne, h01, hne⟩

end QuasiMorseIndexErratum

end Papers.arxiv_2404_02825
