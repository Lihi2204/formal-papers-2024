module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2408_06615.Defs
public import Papers.arxiv_2408_06615.TaylorMoments
public import TauCeti.Analysis.Calculus.Morse.Linearization
import PaperLib.Probability.Concentration.HilbertGaussianQF
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Hilbert-Space Quadratic Taylor Moments, Truncation Bounds, and Mixtures

Infinite-dimensional separable Hilbert-space (`hilbertGaussian`) counterparts of the Section 2.1
and Section 3 quadratic Taylor expectation/variance identities, third-derivative quadratic Taylor
truncation bound $O(\mathrm{Tr}(\mathcal{C})^{3/2})$, and closed-form Gaussian mixture Taylor
expectation and variance formulas for `arXiv:2408.06615v1`.

## Main declarations

* `Papers.«arxiv-2408.06615».exists_isPositive_sqrt_of_mem_traceClass`,
  `Papers.«arxiv-2408.06615».integral_quadTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».integral_quadTaylorApprox_hilbertGaussian_covPrecondHessian`,
  `Papers.«arxiv-2408.06615».variance_quadTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».variance_quadTaylorApprox_hilbertGaussian_covPrecondHessian`:
  operator square-root existence, Hilbert-space Gaussian quadratic Taylor expectation/variance, and
  covariance-preconditioned trace formulations.
* `Papers.«arxiv-2408.06615».integrable_abs_sub_quadTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».integral_abs_sub_quadTaylorApprox_hilbertGaussian_le`,
  `Papers.«arxiv-2408.06615».integral_abs_sub_quadTaylorApprox_hilbertGaussian_grad_hess_le`:
  separable Hilbert-space third-derivative quadratic truncation error bound
  $\mathbb{E}_{\nu}[|Q - Q_{\mathrm{quad}}|] \le \sqrt{3}\,K\,\mathrm{Tr}(\mathcal{C})^{3/2}$.
* `Papers.«arxiv-2408.06615».mixtureTaylorMean_linearTaylorApprox_hilbertGaussian_eq`,
  `Papers.«arxiv-2408.06615».mixtureTaylorMean_quadTaylorApprox_hilbertGaussian_eq`,
  `Papers.«arxiv-2408.06615».integral_sq_linearTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».integral_sq_quadTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».mixtureTaylorVar_linearTaylorApprox_hilbertGaussian_eq`,
  `Papers.«arxiv-2408.06615».mixtureTaylorVar_quadTaylorApprox_hilbertGaussian_eq`:
  Hilbert-space closed-form Gaussian mixture Taylor expectation, second-moment, and variance
  estimators.

## Source correspondence

* `taylorgm_main.tex` Sections 2.1 and 3 (lines 138–149, 171–177, and 250–288) of
  `arXiv:2408.06615v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Hilbert-space quadratic Taylor moments, truncation bounds, and mixture identities -/

section HilbertGaussianQuadraticAndMixtures

section HilbertQuadraticHelpers

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private lemma hilbertGaussian_eq_map_add (mBar : M) (C : M →L[ℝ] M) :
    hilbertGaussian mBar C = (hilbertGaussian 0 C).map (fun x : M ↦ mBar + x) := by
  have hm : Measurable (fun x : M ↦ mBar + x) := by fun_prop
  by_cases h : C.IsPositive ∧ C.nuclearENorm < ∞
  · have htc :
        C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact h.2
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_hilbertGaussian mBar h.1 htc]
    conv_rhs => rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    have hfactor (z : M) :
        Complex.exp ((⟪mBar + z, t⟫ : ℂ) * Complex.I) =
          Complex.exp ((⟪t, mBar⟫ : ℂ) * Complex.I) *
            Complex.exp ((⟪t, z⟫ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [inner_add_left, real_inner_comm mBar t, real_inner_comm z t, Complex.ofReal_add]
      ring
    simp_rw [hfactor]
    rw [integral_const_mul]
    have hcf0 : ∫ z : M, Complex.exp ((⟪t, z⟫ : ℂ) * Complex.I) ∂hilbertGaussian 0 C =
        charFun (hilbertGaussian 0 C) t := by
      rw [charFun_apply]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [real_inner_comm])
    rw [hcf0, charFun_hilbertGaussian 0 h.1 htc, ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    ring
  · rw [hilbertGaussian_of_not mBar h, hilbertGaussian_of_not 0 h, Measure.map_dirac' hm 0,
      add_zero]

private lemma memLp_two_quadTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    (C H2 : M →L[ℝ] M) :
    MemLp (quadTaylorApprox Q mBar g H2) 2 (hilbertGaussian mBar C) := by
  set ν := hilbertGaussian mBar C
  have hcont : Continuous (fun m : M ↦ (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫) :=
    continuous_const.mul ((H2.continuous.comp (continuous_id.sub continuous_const)).inner
      (continuous_id.sub continuous_const))
  have hquad : MemLp (fun m : M ↦ (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫) 2 ν := by
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have hnorm4 : Integrable (fun m : M ↦ ‖m - mBar‖ ^ 4) ν := by
      simpa using ((IsGaussian.memLp_id ν 4 (by simp)).sub (memLp_const mBar)).integrable_norm_pow
        (by norm_num : (4 : ℕ) ≠ 0)
    refine (hnorm4.const_mul (((1 / 2 : ℝ) * ‖H2‖) ^ 2)).mono'
      (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hinner : |⟪H2 (m - mBar), m - mBar⟫| ≤ ‖H2‖ * ‖m - mBar‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (H2.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
    have hprod : |(1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫| ≤
        ((1 / 2 : ℝ) * ‖H2‖) * ‖m - mBar‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left hinner (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) hprod 2).trans_eq (by ring)
  have hlin : MemLp (linearTaylorApprox Q mBar g) 2 ν := by
    have heq : linearTaylorApprox Q mBar g = fun m ↦ (Q mBar - ⟪g, mBar⟫) + (innerSL ℝ g) m := by
      ext m; simp only [linearTaylorApprox_apply, inner_sub_right, innerSL_apply_apply]; ring
    exact heq ▸ (memLp_const _).add (IsGaussian.memLp_dual ν (innerSL ℝ g) 2 (by norm_num))
  have heq : quadTaylorApprox Q mBar g H2 =
      fun m ↦ linearTaylorApprox Q mBar g m + (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫ := by
    ext m; simp [quadTaylorApprox_apply, linearTaylorApprox_apply]
  rw [heq]; exact hlin.add hquad

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma isHilbertSchmidt_of_isSelfAdjoint_sq_eq {C Csqrt : M →L[ℝ] M}
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hsa : IsSelfAdjoint Csqrt) (hsq : Csqrt ∘L Csqrt = C) :
    Csqrt.IsHilbertSchmidt := by
  let b := (exists_hilbertBasis ℝ M).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top Csqrt b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hdiag (i) : ⟪b i, C (b i)⟫ = ‖Csqrt (b i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, hsq]
  have hsum : Summable fun i ↦ ‖Csqrt (b i)‖ ^ 2 :=
    (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc b).congr hdiag
  have hterm (i) : ‖Csqrt (b i)‖ₑ ^ 2 = ENNReal.ofReal (‖Csqrt (b i)‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_ne_top

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma operatorTrace_covPrecondHessian_eq {C Csqrt : M →L[ℝ] M}
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hsa : IsSelfAdjoint Csqrt) (hsq : Csqrt ∘L Csqrt = C) (H2 : M →L[ℝ] M) :
    (covPrecondHessian Csqrt H2).operatorTrace = (H2 ∘L C).operatorTrace := by
  have hhs := isHilbertSchmidt_of_isSelfAdjoint_sq_eq htc hsa hsq
  rw [covPrecondHessian_def, ContinuousLinearMap.IsHilbertSchmidt.operatorTrace_comp_comm hhs
    (hhs.comp_left H2), ContinuousLinearMap.comp_assoc, hsq]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma operatorTrace_covPrecondHessian_sq_eq {C Csqrt : M →L[ℝ] M}
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hsa : IsSelfAdjoint Csqrt) (hsq : Csqrt ∘L Csqrt = C) (H2 : M →L[ℝ] M) :
    (covPrecondHessian Csqrt H2 ∘L covPrecondHessian Csqrt H2).operatorTrace =
      ((H2 ∘L C) ∘L (H2 ∘L C)).operatorTrace := by
  have hhs := isHilbertSchmidt_of_isSelfAdjoint_sq_eq htc hsa hsq
  have hcomp : covPrecondHessian Csqrt H2 ∘L covPrecondHessian Csqrt H2 =
      Csqrt ∘L (((H2 ∘L C) ∘L H2) ∘L Csqrt) := by
    ext x; simp [covPrecondHessian_def, ← hsq]
  rw [hcomp, ContinuousLinearMap.IsHilbertSchmidt.operatorTrace_comp_comm hhs
    (hhs.comp_left ((H2 ∘L C) ∘L H2))]
  congr 1; ext x; simp [← hsq]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- Under a separable Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ with
positive trace-class covariance $\mathcal{C}$, there exists a positive self-adjoint Hilbert–Schmidt
square-root operator $\mathcal{C}^{1/2}$ satisfying $\mathcal{C}^{1/2} \circ \mathcal{C}^{1/2} =
\mathcal{C}$. -/
theorem exists_isPositive_sqrt_of_mem_traceClass {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    ∃ Csqrt : M →L[ℝ] M, Csqrt.IsPositive ∧ IsSelfAdjoint Csqrt ∧ Csqrt ∘L Csqrt = C := by
  have hfin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
  obtain ⟨s, b, nu, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hpos.isSymmetric
  have hCe (i : s) : C (b i) = nu i • b i := by rw [hb_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have h := hpos.re_inner_nonneg_right (b i : M)
    rw [RCLike.re_to_real, hCe i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at h
    simpa using h
  have hnu_le (i : s) : nu i ≤ ‖C‖ := by
    have h := C.le_opNorm (b i)
    rwa [hCe i, norm_smul, Real.norm_of_nonneg (hnu_nn i), b.orthonormal.1 i, mul_one, mul_one]
      at h
  have hmem_sq : Memℓp (fun i : s ↦ √(nu i)) ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨√‖C‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hnu_le i)
  let Csqrt : M →L[ℝ] M := hilbertBasisDiagCLM b (fun i ↦ √(nu i))
  refine ⟨Csqrt, isPositive_hilbertBasisDiagCLM b (fun _ ↦ Real.sqrt_nonneg _),
    isSelfAdjoint_hilbertBasisDiagCLM b _, ?_⟩
  ext1 x
  have hx := b.hasSum_repr x
  have hstep (i : s) : Csqrt (Csqrt (b i)) = C (b i) := by
    rw [hilbertBasisDiagCLM_apply_basis b hmem_sq, map_smul,
      hilbertBasisDiagCLM_apply_basis b hmem_sq, smul_smul, Real.mul_self_sqrt (hnu_nn i), hCe i]
  have h1 : HasSum (fun i : s ↦ b.repr x i • C (b i)) ((Csqrt ∘L Csqrt) x) :=
    ((Csqrt ∘L Csqrt).hasSum hx).congr_fun fun i ↦ by
      dsimp only
      rw [map_smul, ContinuousLinearMap.comp_apply, hstep i]
  have h2 : HasSum (fun i : s ↦ b.repr x i • C (b i)) (C x) :=
    (C.hasSum hx).congr_fun fun i ↦ by rw [map_smul]
  exact h1.unique h2

/-- Under a separable Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ with
positive trace-class covariance operator $\mathcal{C}$, the expectation of the quadratic Taylor
approximation equals $Q(\bar{m}) + \frac{1}{2}\mathrm{Tr}(H_2 \mathcal{C})$. -/
theorem integral_quadTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (H2 : M →L[ℝ] M) :
    ∫ m, quadTaylorApprox Q mBar g H2 m ∂hilbertGaussian mBar C =
      Q mBar + (1 / 2 : ℝ) * (H2 ∘L C).operatorTrace := by
  set ν₀ := hilbertGaussian (0 : M) C
  have hcont_q : Continuous (quadTaylorApprox Q mBar g H2) := by
    rw [quadTaylorApprox_def]; fun_prop
  have h1 : Integrable (fun z : M ↦ Q mBar + ⟪g, z⟫) ν₀ :=
    (integrable_const _).add (IsGaussian.integrable_dual ν₀ (innerSL ℝ g))
  have h2 : Integrable (fun z : M ↦ (1 / 2 : ℝ) * ⟪z, H2 z⟫) ν₀ := by
    have hcont2 : Continuous (fun z : M ↦ (1 / 2 : ℝ) * ⟪z, H2 z⟫) :=
      continuous_const.mul (continuous_id.inner H2.continuous)
    have hdom : Integrable (fun z : M ↦ ((1 / 2 : ℝ) * ‖H2‖) * ‖z‖ ^ 2) ν₀ := by
      simpa only [id_eq] using
        ((IsGaussian.memLp_two_id (μ := ν₀)).integrable_norm_pow (by norm_num)).const_mul
          ((1 / 2 : ℝ) * ‖H2‖)
    refine hdom.mono' hcont2.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm z (H2 z)).trans ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left (H2.le_opNorm z) (norm_nonneg z)).trans_eq (by ring)
  rw [hilbertGaussian_eq_map_add mBar C,
    integral_map (by fun_prop : Continuous fun x : M ↦ mBar + x).aemeasurable
      hcont_q.aestronglyMeasurable]
  have hsplit : (fun z : M ↦ quadTaylorApprox Q mBar g H2 (mBar + z)) =
      fun z : M ↦ (Q mBar + ⟪g, z⟫) + (1 / 2 : ℝ) * ⟪z, H2 z⟫ := by
    ext z
    simp only [quadTaylorApprox_apply, add_sub_cancel_left, real_inner_comm (H2 z) z]
  have hlin_int : ∫ z : M, (Q mBar + ⟪g, z⟫) ∂ν₀ = Q mBar := by
    have hd : (fun z : M ↦ Q mBar + ⟪g, z⟫) = fun z ↦ Q mBar + (innerSL ℝ g) z := rfl
    rw [hd, integral_add (integrable_const _) (IsGaussian.integrable_dual ν₀ (innerSL ℝ g)),
      integral_const, probReal_univ, one_smul,
      (innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id,
      integral_hilbertGaussian, map_zero, add_zero]
  rw [hsplit, integral_add h1 h2, hlin_int, integral_const_mul,
    IsGaussian.integral_inner_apply ν₀ (integral_hilbertGaussian 0 C) H2,
    centeredCovarianceOperator_hilbertGaussian 0 hpos htc]

/-- Covariance-preconditioned trace formulation of `integral_quadTaylorApprox_hilbertGaussian`
using `covPrecondHessian Csqrt H2` for any self-adjoint square root satisfying
`Csqrt ∘L Csqrt = C`. -/
theorem integral_quadTaylorApprox_hilbertGaussian_covPrecondHessian (Q : M → ℝ) (mBar g : M)
    {C Csqrt : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hCsqrt_sa : IsSelfAdjoint Csqrt) (hCsqrt_sq : Csqrt ∘L Csqrt = C) (H2 : M →L[ℝ] M) :
    ∫ m, quadTaylorApprox Q mBar g H2 m ∂hilbertGaussian mBar C =
      Q mBar + (1 / 2 : ℝ) * (covPrecondHessian Csqrt H2).operatorTrace := by
  rw [integral_quadTaylorApprox_hilbertGaussian Q mBar g hpos htc H2,
    operatorTrace_covPrecondHessian_eq htc hCsqrt_sa hCsqrt_sq H2]

omit [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma countable_of_orthonormal {ι : Type*} [TopologicalSpace.SeparableSpace M]
    {v : ι → M} (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.inner_eq_zero hij]; norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

private lemma exists_nat_finset_exhaustion (s : Type*) [Countable s] :
    ∃ F : ℕ → Finset s, Tendsto F atTop atTop := by
  classical
  let _ : Encodable s := Encodable.ofCountable s
  let F : ℕ → Finset s :=
    fun n ↦ (Finset.range n).biUnion fun k ↦ (Encodable.decode₂ s k).toFinset
  have hF_mono : Monotone F :=
    fun _ _ h ↦ Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)
  refine ⟨F, tendsto_atTop_atTop.mpr fun A ↦ ?_⟩
  induction A using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | @insert a _ _ ih =>
    obtain ⟨n₁, hn₁⟩ := ih
    refine ⟨max n₁ (Encodable.encode a + 1), fun n hn ↦ Finset.insert_subset_iff.mpr
      ⟨hF_mono (le_trans (le_max_right _ _) hn) (Finset.mem_biUnion.mpr
        ⟨Encodable.encode a, Finset.mem_range.mpr (Nat.lt_succ_self _),
          by simp [Encodable.decode₂_encode]⟩), hn₁ n (le_trans (le_max_left _ _) hn)⟩⟩

private noncomputable def basisProj {s : Type*} (e : HilbertBasis s ℝ M) (A : Finset s) :
    M →L[ℝ] EuclideanSpace ℝ A :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (fun i : A ↦ ⟪e i.1, x⟫)
     map_add' := fun _ _ ↦ by ext; simp [inner_add_right]
     map_smul' := fun _ _ ↦ by ext; simp [inner_smul_right] } :
      M →ₗ[ℝ] EuclideanSpace ℝ A).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [Finset.sum_coe_sort A (fun i ↦ ‖⟪e i, x⟫‖ ^ 2)]
    exact e.orthonormal.sum_inner_products_le x

private lemma map_basisProj_hilbertGaussian_zero {s : Set M} [DecidableEq s]
    (e : HilbertBasis s ℝ M) {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {nu : s → ℝ} (hCe : ∀ i : s, C (e i) = nu i • e i) (hnu_nn : ∀ i : s, 0 ≤ nu i)
    (A : Finset s) :
    (hilbertGaussian (0 : M) C).map (basisProj e A) =
      multivariateGaussian 0 (Matrix.diagonal fun i : A ↦ nu i.1) := by
  let S : Matrix A A ℝ := Matrix.diagonal fun i : A ↦ nu i.1
  have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hnu_nn i.1
  refine Measure.ext_of_charFun (funext fun y ↦ ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_multivariateGaussian hS_psd]
  let u : M := ∑ i : A, y i • e i.1
  have hinner_u (x : M) : ⟪basisProj e A x, y⟫ = ⟪x, u⟫ := by
    simp only [u, inner_sum, real_inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, basisProj, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
  have hcov_u : ⟪C u, u⟫ = y.ofLp ⬝ᵥ S.mulVec y.ofLp := by
    have hCu : C u = ∑ i : A, (nu i.1 * y i) • e i.1 := by
      dsimp only [u]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hCe i.1, smul_smul, mul_comm]
    rw [hCu, sum_inner]
    simp only [u, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      dotProduct, S, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [e.orthonormal.inner_eq_zero (Subtype.coe_injective.ne hji.symm)]; ring)
      (fun hni ↦ absurd (Finset.mem_univ i) hni), real_inner_self_eq_norm_sq, e.orthonormal.1 i.1]
    ring
  have heq : ∫ x : M, Complex.exp ((⟪basisProj e A x, y⟫ : ℂ) * Complex.I)
        ∂hilbertGaussian 0 C =
      charFun (hilbertGaussian 0 C) u := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hinner_u]
  rw [heq, charFun_hilbertGaussian 0 hpos htc u, hcov_u]
  simp

private lemma variance_inner_apply_hilbertGaussian_zero {C B : M →L[ℝ] M}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hB : IsSelfAdjoint B) :
    Var[fun z : M ↦ ⟪B z, z⟫; hilbertGaussian 0 C] =
      2 * ((B ∘L C) ∘L (B ∘L C)).operatorTrace := by
  classical
  set ν₀ := hilbertGaussian (0 : M) C
  have hfin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
  obtain ⟨s, e, nu, he_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hpos.isSymmetric
  have hCe (i : s) : C (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have h := hpos.re_inner_nonneg_right (e i : M)
    rw [RCLike.re_to_real, hCe i, inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.1 i] at h
    simpa using h
  have hcount : Countable s := countable_of_orthonormal e.orthonormal
  obtain ⟨F, hF⟩ := exists_nat_finset_exhaustion s
  let projN : ℕ → M → M := fun n z ↦ ∑ i : F n, ⟪e i.1, z⟫ • e i.1
  let Yₙ : ℕ → M → ℝ := fun n z ↦ ⟪B (projN n z), projN n z⟫
  let Y : M → ℝ := fun z ↦ ⟪B z, z⟫
  have hB_sym : (B : M →ₗ[ℝ] M).IsSymmetric := hB.isSymmetric
  have hvar_proj (A : Finset s) :
      Var[fun z : M ↦ ⟪B (∑ i : A, ⟪e i.1, z⟫ • e i.1), ∑ i : A, ⟪e i.1, z⟫ • e i.1⟫; ν₀] =
        2 * ∑ i : A, ∑ j : A, nu i.1 * nu j.1 * ⟪e i.1, B (e j.1)⟫ ^ 2 := by
    let Θ : Matrix A A ℝ := Matrix.of fun i j ↦ ⟪e i.1, B (e j.1)⟫
    have hΘ_symm : Θ.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, Θ, Matrix.of_apply]
      rw [real_inner_comm]; exact hB_sym (e i.1) (e j.1)
    let S : Matrix A A ℝ := Matrix.diagonal fun i : A ↦ nu i.1
    have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hnu_nn i.1
    have hquad_fn : (fun z : M ↦
          ⟪B (∑ i : A, ⟪e i.1, z⟫ • e i.1), ∑ i : A, ⟪e i.1, z⟫ • e i.1⟫) =
        (quadTaylorApprox (fun _ ↦ 0) 0 0 (Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • Θ))) ∘
          basisProj e A := by
      ext z
      rw [Function.comp_apply, quadTaylorApprox_apply, sub_zero, inner_zero_left,
        zero_add, Matrix.toEuclideanCLM_apply, map_smul, LinearMap.smul_apply, inner_smul_left,
        RCLike.conj_to_real]
      have hinner : ⟪Matrix.toEuclideanLin Θ (basisProj e A z), basisProj e A z⟫ =
          ⟪B (∑ i : A, ⟪e i.1, z⟫ • e i.1), ∑ i : A, ⟪e i.1, z⟫ • e i.1⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Θ, Matrix.of_apply, basisProj,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm (B (e j.1)) (e i.1)]; ring
      rw [hinner]; ring
    have hcont_q :
        Continuous (quadTaylorApprox (fun _ ↦ 0) 0 0
          (Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • Θ))) := by
      rw [quadTaylorApprox_def]; fun_prop
    rw [hquad_fn, ← variance_map hcont_q.aemeasurable (basisProj e A).continuous.aemeasurable,
      map_basisProj_hilbertGaussian_zero e hpos htc hCe hnu_nn A,
      variance_quadTaylorApprox_multivariateGaussian _ 0 0 hS_psd (hΘ_symm.smul 2),
      map_zero, inner_zero_left, zero_add]
    have hprec : (matrixPrecondHessian S ((2 : ℝ) • Θ) ^ 2).trace =
        4 * (Θ * S * Θ * S).trace := by
      let R := CFC.sqrt S
      have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
      have hmat : matrixPrecondHessian S ((2 : ℝ) • Θ) = (2 : ℝ) • (R * Θ * R) := by
        simp [matrixPrecondHessian_def, R]
      rw [hmat, smul_pow, Matrix.trace_smul, smul_eq_mul]
      congr 1
      · norm_num
      · calc ((R * Θ * R) ^ 2).trace
            = (R * Θ * R * (R * Θ * R)).trace := by rw [sq]
          _ = (R * (Θ * S * Θ * R)).trace := by
              congr 1; simp only [Matrix.mul_assoc, ← hRR]
          _ = ((Θ * S * Θ * R) * R).trace := Matrix.trace_mul_comm _ _
          _ = (Θ * S * Θ * S).trace := by
              congr 1; simp only [Matrix.mul_assoc, hRR]
    have htr_ΘS : (Θ * S * Θ * S).trace =
        ∑ i : A, ∑ j : A, nu i.1 * nu j.1 * ⟪e i.1, B (e j.1)⟫ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, S, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Θ, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ⟪e j.1, B (e i.1)⟫ = ⟪e i.1, B (e j.1)⟫ by
        simpa [real_inner_comm] using (hB_sym (e j.1) (e i.1)).symm]
      ring
    rw [hprec, htr_ΘS]; ring
  have hpi_tendsto (z : M) : Tendsto (fun n ↦ projN n z) atTop (𝓝 z) := by
    have hsum := e.hasSum_repr z
    simp_rw [e.repr_apply_apply] at hsum
    exact (hsum.comp hF).congr' (Eventually.of_forall fun n ↦ (Finset.sum_coe_sort (F n) _).symm)
  have hY_tendsto (z : M) : Tendsto (fun n ↦ Yₙ n z) atTop (𝓝 (Y z)) :=
    (B.continuous.tendsto z |>.comp (hpi_tendsto z)).inner (hpi_tendsto z)
  have hpi_norm (n : ℕ) (z : M) : ‖projN n z‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    have hsq : ⟪projN n z, projN n z⟫ = ∑ i ∈ F n, ⟪e i, z⟫ ^ 2 := by
      simp only [projN, Finset.sum_coe_sort (F n) (fun i ↦ ⟪e i, z⟫ • e i), sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji ↦ by
          rw [e.orthonormal.inner_eq_zero hji, mul_zero, mul_zero])]
      have h1 : ⟪e i, e i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
      rw [h1, mul_one, sq]
    rw [hsq]
    simpa [Real.norm_eq_abs, sq_abs] using e.orthonormal.sum_inner_products_le (s := F n) z
  have hYₙ_bound (n : ℕ) (z : M) : ‖Yₙ n z‖ ≤ ‖B‖ * ‖z‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖B (projN n z)‖ * ‖projN n z‖
        ≤ (‖B‖ * ‖projN n z‖) * ‖projN n z‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _)
            (norm_nonneg _)
      _ = ‖B‖ * (‖projN n z‖ * ‖projN n z‖) := by ring
      _ ≤ ‖B‖ * (‖z‖ * ‖z‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hpi_norm n z) (hpi_norm n z) (norm_nonneg _) (norm_nonneg _))
          (norm_nonneg _)
      _ = ‖B‖ * ‖z‖ ^ 2 := by ring
  have hYₙ_cont (n : ℕ) : Continuous (Yₙ n) := by
    have hpi_cont : Continuous (projN n) := by dsimp [projN]; fun_prop
    exact (B.continuous.comp hpi_cont).inner hpi_cont
  have hY_cont : Continuous Y := B.continuous.inner continuous_id
  have hnorm2_int : Integrable (fun z : M ↦ ‖B‖ * ‖z‖ ^ 2) ν₀ :=
    ((IsGaussian.memLp_two_id (μ := ν₀)).integrable_norm_pow (by norm_num)).const_mul ‖B‖
  have hnorm4_int : Integrable (fun z : M ↦ (‖B‖ * ‖z‖ ^ 2) ^ 2) ν₀ := by
    have h4 : Integrable (fun z : M ↦ ‖z‖ ^ 4) ν₀ :=
      (IsGaussian.memLp_id ν₀ 4 (by simp)).integrable_norm_pow (by norm_num)
    simpa [mul_pow, ← pow_mul] using h4.const_mul (‖B‖ ^ 2)
  have hlim1 : Tendsto (fun n ↦ ∫ z, Yₙ n z ∂ν₀) atTop (𝓝 (∫ z, Y z ∂ν₀)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ ‖B‖ * ‖z‖ ^ 2)
      (fun n ↦ (hYₙ_cont n).aestronglyMeasurable) hnorm2_int (fun n ↦ ae_of_all _ (hYₙ_bound n))
      (ae_of_all _ hY_tendsto)
  have hlim2 : Tendsto (fun n ↦ ∫ z, Yₙ n z ^ 2 ∂ν₀) atTop (𝓝 (∫ z, Y z ^ 2 ∂ν₀)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ (‖B‖ * ‖z‖ ^ 2) ^ 2)
      (fun n ↦ ((hYₙ_cont n).pow 2).aestronglyMeasurable) hnorm4_int
      (fun n ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hYₙ_bound n z) 2)
      (ae_of_all _ fun z ↦ (hY_tendsto z).pow 2)
  have hY_mem : MemLp Y 2 ν₀ := by
    rw [memLp_two_iff_integrable_sq hY_cont.aestronglyMeasurable]
    refine hnorm4_int.mono' (hY_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle : |Y z| ≤ ‖B‖ * ‖z‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hYₙ_mem (n : ℕ) : MemLp (Yₙ n) 2 ν₀ := by
    rw [memLp_two_iff_integrable_sq (hYₙ_cont n).aestronglyMeasurable]
    refine hnorm4_int.mono' ((hYₙ_cont n).pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hYₙ_bound n z) 2
  have hvar_tendsto : Tendsto (fun n ↦ Var[Yₙ n; ν₀]) atTop (𝓝 Var[Y; ν₀]) := by
    have hsub : (fun n ↦ Var[Yₙ n; ν₀]) = fun n ↦ (∫ z, Yₙ n z ^ 2 ∂ν₀) - (∫ z, Yₙ n z ∂ν₀) ^ 2 :=
      funext fun n ↦ variance_eq_sub (hYₙ_mem n)
    rw [hsub, variance_eq_sub hY_mem]
    exact hlim2.sub (hlim1.pow 2)
  let g : s × s → ℝ := fun p ↦ nu p.1 * nu p.2 * ⟪e p.1, B (e p.2)⟫ ^ 2
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ mul_nonneg (mul_nonneg (hnu_nn p.1) (hnu_nn p.2))
    (sq_nonneg _)
  have hBCBC_mem :
      (B ∘L C) ∘L (B ∘L C) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule := by
    have hcomp : (B ∘L C) ∘L (B ∘L C) = (B ∘L C ∘L B) ∘L C := by ext x; simp
    rw [hcomp]
    exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin (B ∘L C ∘L B)
  have hrow_hasSum (i : s) :
      HasSum (fun j : s ↦ g (i, j)) ⟪e i, ((B ∘L C) ∘L (B ∘L C)) (e i)⟫ := by
    have hrepr := C.hasSum_smul_repr_of_apply_eq_smul e nu hCe (B (e i))
    have hin : HasSum (fun j : s ↦ nu j * ⟪e j, B (e i)⟫ * ⟪B (e i), e j⟫)
        ⟪B (e i), C (B (e i))⟫ := by
      simpa [e.repr_apply_apply, inner_smul_right, mul_assoc] using
        ((innerSL ℝ (B (e i))).hasSum hrepr)
    have hin_mul := hin.const_smul (nu i)
    have hval : nu i • ⟪B (e i), C (B (e i))⟫ = ⟪e i, ((B ∘L C) ∘L (B ∘L C)) (e i)⟫ := by
      simp only [smul_eq_mul, ContinuousLinearMap.comp_apply, hCe i, map_smul, inner_smul_right]
      congr 1
      simpa [real_inner_comm] using hB_sym (e i) (C (B (e i)))
    rw [hval] at hin_mul
    refine hin_mul.congr_fun fun j ↦ ?_
    have hsym1 : ⟪e j, B (e i)⟫ = ⟪e i, B (e j)⟫ := by
      simpa [real_inner_comm] using (hB_sym (e j) (e i)).symm
    have hsym2 : ⟪B (e i), e j⟫ = ⟪e i, B (e j)⟫ := hB_sym (e i) (e j)
    simp only [g, smul_eq_mul, hsym1, hsym2]; ring
  have hg_summable : Summable g := by
    rw [summable_prod_of_nonneg hg_nn]
    refine ⟨fun i ↦ (hrow_hasSum i).summable, ?_⟩
    have hdiag := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hBCBC_mem e
    exact hdiag.congr fun i ↦ (hrow_hasSum i).tsum_eq.symm
  have hF_prod : Tendsto (fun n ↦ F n ×ˢ F n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    rw [tendsto_atTop_atTop] at hF
    obtain ⟨n₁, hn₁⟩ := hF (K.image Prod.fst)
    obtain ⟨n₂, hn₂⟩ := hF (K.image Prod.snd)
    refine ⟨max n₁ n₂, fun n hn p hp ↦ ?_⟩
    rw [Finset.mem_product]
    exact ⟨hn₁ n (le_trans (le_max_left _ _) hn) (Finset.mem_image_of_mem Prod.fst hp),
      hn₂ n (le_trans (le_max_right _ _) hn) (Finset.mem_image_of_mem Prod.snd hp)⟩
  have hsum_tendsto :
      Tendsto (fun n ↦ 2 * ∑ i : F n, ∑ j : F n, nu i.1 * nu j.1 * ⟪e i.1, B (e j.1)⟫ ^ 2)
        atTop (𝓝 (2 * ((B ∘L C) ∘L (B ∘L C)).operatorTrace)) := by
    have hfn (n : ℕ) : (∑ i : F n, ∑ j : F n, nu i.1 * nu j.1 * ⟪e i.1, B (e j.1)⟫ ^ 2) =
        ∑ p ∈ F n ×ˢ F n, g p := by
      rw [Finset.sum_product]
      calc (∑ i : F n, ∑ j : F n, g (i.1, j.1))
          = ∑ i : F n, ∑ j ∈ F n, g (i.1, j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort (F n) (fun j ↦ g (i.1, j))
        _ = ∑ i ∈ F n, ∑ j ∈ F n, g (i, j) :=
            Finset.sum_coe_sort (F n) (fun i ↦ ∑ j ∈ F n, g (i, j))
    have hts : ∑' p : s × s, g p = ((B ∘L C) ∘L (B ∘L C)).operatorTrace := by
      rw [hg_summable.tsum_prod,
        ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hBCBC_mem e]
      exact tsum_congr fun i ↦ (hrow_hasSum i).tsum_eq
    have hlim : Tendsto (fun n ↦ 2 * ∑ p ∈ F n ×ˢ F n, g p) atTop
        (𝓝 (2 * ((B ∘L C) ∘L (B ∘L C)).operatorTrace)) := by
      rw [← hts]
      exact (hg_summable.hasSum.comp hF_prod).const_mul 2
    exact hlim.congr' (Eventually.of_forall fun n ↦ by dsimp only; rw [hfn n])
  have hvar_eq : (fun n ↦ Var[Yₙ n; ν₀]) =
      fun n ↦ 2 * ∑ i : F n, ∑ j : F n, nu i.1 * nu j.1 * ⟪e i.1, B (e j.1)⟫ ^ 2 :=
    funext fun n ↦ hvar_proj (F n)
  rw [hvar_eq] at hvar_tendsto
  exact tendsto_nhds_unique hvar_tendsto hsum_tendsto

private lemma covariance_inner_inner_apply_hilbertGaussian_zero {C H2 : M →L[ℝ] M} (g : M) :
    cov[fun z : M ↦ ⟪g, z⟫, fun z : M ↦ (1 / 2 : ℝ) * ⟪H2 z, z⟫; hilbertGaussian 0 C] = 0 := by
  set ν₀ := hilbertGaussian (0 : M) C
  have hX : MemLp (fun z : M ↦ ⟪g, z⟫) 2 ν₀ :=
    IsGaussian.memLp_dual ν₀ (innerSL ℝ g) 2 (by norm_num)
  have hY : MemLp (fun z : M ↦ (1 / 2 : ℝ) * ⟪H2 z, z⟫) 2 ν₀ := by
    have heq : (fun z : M ↦ (1 / 2 : ℝ) * ⟪H2 z, z⟫) =
        fun z ↦ quadTaylorApprox (fun _ ↦ 0) 0 0 H2 z := by
      ext z; simp [quadTaylorApprox_apply]
    exact heq ▸ memLp_two_quadTaylorApprox_hilbertGaussian _ 0 0 C H2
  have hmean_X : ∫ z : M, ⟪g, z⟫ ∂ν₀ = 0 := by
    change ∫ z : M, (innerSL ℝ g) z ∂ν₀ = 0
    rw [(innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id, integral_hilbertGaussian,
      map_zero]
  have hodd : ∫ z : M, ⟪g, z⟫ * ((1 / 2 : ℝ) * ⟪H2 z, z⟫) ∂ν₀ = 0 := by
    let f : M → ℝ := fun z ↦ ⟪g, z⟫ * ((1 / 2 : ℝ) * ⟪H2 z, z⟫)
    have hf_cont : Continuous f :=
      (continuous_const.inner continuous_id).mul
        (continuous_const.mul ((H2.continuous.inner continuous_id)))
    have hmap : ν₀.map (fun z : M ↦ -z) = ν₀ :=
      ProbabilityTheory.IsGaussian.map_neg_eq_self ν₀ (integral_hilbertGaussian 0 C)
    have heq : ∫ z : M, f z ∂ν₀ = ∫ z : M, -f z ∂ν₀ := by
      conv_lhs => rw [← hmap, integral_map measurable_neg.aemeasurable hf_cont.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        simp only [f, inner_neg_right, map_neg, inner_neg_left]; ring)
    rw [integral_neg] at heq
    linarith
  rw [ProbabilityTheory.covariance_eq_sub hX hY]
  change (∫ z : M, ⟪g, z⟫ * ((1 / 2 : ℝ) * ⟪H2 z, z⟫) ∂ν₀) -
      (∫ z : M, ⟪g, z⟫ ∂ν₀) * (∫ z : M, (1 / 2 : ℝ) * ⟪H2 z, z⟫ ∂ν₀) = 0
  rw [hodd, hmean_X, zero_mul, sub_zero]

/-- Under a separable Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ with
positive trace-class covariance $\mathcal{C}$ and self-adjoint Hessian operator $H_2$, the variance
of the quadratic Taylor approximation equals
$\langle g, \mathcal{C} g \rangle + \frac{1}{2}\mathrm{Tr}((H_2 \mathcal{C})^2)$. -/
theorem variance_quadTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    {C H2 : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hH2 : IsSelfAdjoint H2) :
    Var[quadTaylorApprox Q mBar g H2; hilbertGaussian mBar C] =
      ⟪g, C g⟫ + (1 / 2 : ℝ) * ((H2 ∘L C) ∘L (H2 ∘L C)).operatorTrace := by
  set ν₀ := hilbertGaussian (0 : M) C
  have hcont_q : Continuous (quadTaylorApprox Q mBar g H2) := by
    rw [quadTaylorApprox_def]; fun_prop
  rw [hilbertGaussian_eq_map_add mBar C,
    variance_map hcont_q.aemeasurable
      (by fun_prop : Continuous fun x : M ↦ mBar + x).aemeasurable]
  have hsplit : (quadTaylorApprox Q mBar g H2 ∘ fun z ↦ mBar + z) =
      fun z ↦ Q mBar + ((fun w ↦ ⟪g, w⟫) + fun w ↦ (1 / 2 : ℝ) * ⟪H2 w, w⟫) z := by
    ext z; simp [quadTaylorApprox_apply, add_assoc]
  have hX : MemLp (fun z : M ↦ ⟪g, z⟫) 2 ν₀ :=
    IsGaussian.memLp_dual ν₀ (innerSL ℝ g) 2 (by norm_num)
  have hY : MemLp (fun z : M ↦ (1 / 2 : ℝ) * ⟪H2 z, z⟫) 2 ν₀ := by
    have heq : (fun z : M ↦ (1 / 2 : ℝ) * ⟪H2 z, z⟫) =
        fun z ↦ quadTaylorApprox (fun _ ↦ 0) 0 0 H2 z := by
      ext z; simp [quadTaylorApprox_apply]
    exact heq ▸ memLp_two_quadTaylorApprox_hilbertGaussian _ 0 0 C H2
  rw [hsplit, variance_const_add (hX := (hX.add hY).aestronglyMeasurable),
    ProbabilityTheory.variance_add hX hY,
    covariance_inner_inner_apply_hilbertGaussian_zero g, mul_zero, add_zero]
  have hvar1 : Var[fun z : M ↦ ⟪g, z⟫; ν₀] = ⟪g, C g⟫ := by
    have hlin := variance_linearTaylorApprox_hilbertGaussian (fun _ : M ↦ (0 : ℝ)) 0 g hpos htc
    simpa [linearTaylorApprox_def] using hlin
  have hvar2 : Var[fun z : M ↦ (1 / 2 : ℝ) * ⟪H2 z, z⟫; ν₀] =
      (1 / 2 : ℝ) * ((H2 ∘L C) ∘L (H2 ∘L C)).operatorTrace := by
    rw [ProbabilityTheory.variance_const_mul,
      variance_inner_apply_hilbertGaussian_zero hpos htc hH2]
    ring
  rw [hvar1, hvar2]

/-- Covariance-preconditioned trace formulation of `variance_quadTaylorApprox_hilbertGaussian`
using `covPrecondHessian Csqrt H2` for any self-adjoint square root satisfying
`Csqrt ∘L Csqrt = C`. -/
theorem variance_quadTaylorApprox_hilbertGaussian_covPrecondHessian (Q : M → ℝ) (mBar g : M)
    {C Csqrt H2 : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hCsqrt_sa : IsSelfAdjoint Csqrt) (hCsqrt_sq : Csqrt ∘L Csqrt = C) (hH2 : IsSelfAdjoint H2) :
    Var[quadTaylorApprox Q mBar g H2; hilbertGaussian mBar C] =
      ⟪g, C g⟫ +
        (1 / 2 : ℝ) * (covPrecondHessian Csqrt H2 ∘L covPrecondHessian Csqrt H2).operatorTrace := by
  rw [variance_quadTaylorApprox_hilbertGaussian Q mBar g hpos htc hH2,
    operatorTrace_covPrecondHessian_sq_eq htc hCsqrt_sa hCsqrt_sq H2]

end HilbertQuadraticHelpers

section HilbertThirdOrderAndMixtures

variable {κ M : Type*} [Fintype κ] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private lemma fourth_moment_norm_sub_hilbertGaussian_le (mBar : M) {C : M →L[ℝ] M}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    ∫ m, ‖m - mBar‖ ^ 4 ∂hilbertGaussian mBar C ≤ 3 * C.operatorTrace ^ 2 := by
  set ν₀ := hilbertGaussian (0 : M) C
  have hfin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
  let H2 : M →L[ℝ] M := (2 : ℝ) • ContinuousLinearMap.id ℝ M
  have hH2 : IsSelfAdjoint H2 := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [H2, inner_smul_left, inner_smul_right]
  have hq : quadTaylorApprox (fun _ ↦ 0) 0 0 H2 = fun z : M ↦ ‖z‖ ^ 2 := by
    ext z
    simp [quadTaylorApprox_apply, H2, inner_smul_left]
  have htr1 : H2 ∘L C = (2 : ℝ) • C := by ext x; simp [H2]
  have htr2 : (H2 ∘L C) ∘L (H2 ∘L C) = (4 : ℝ) • (C ∘L C) := by
    ext x; simp [H2, smul_smul]; norm_num
  have hv := variance_eq_sub (memLp_two_quadTaylorApprox_hilbertGaussian (fun _ ↦ 0) 0 0 C H2)
  rw [integral_quadTaylorApprox_hilbertGaussian (fun _ ↦ 0) 0 0 hpos htc H2,
    variance_quadTaylorApprox_hilbertGaussian (fun _ ↦ 0) 0 0 hpos htc hH2,
    hq, htr2, htr1, ContinuousLinearMap.operatorTrace_smul,
    ContinuousLinearMap.operatorTrace_smul] at hv
  simp only [map_zero, inner_zero_left, zero_add] at hv
  have hCC_le : (C ∘L C).operatorTrace ≤ C.operatorTrace ^ 2 := by
    obtain ⟨s, e, nu, he_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hpos.isSymmetric
    have hCe (i : s) : C (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
    have hnu_nn (i : s) : 0 ≤ nu i := by
      have h := hpos.re_inner_nonneg_right (e i : M)
      rw [RCLike.re_to_real, hCe i, inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i] at h
      simpa using h
    have hsum_nu : Summable nu :=
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc e).congr fun i ↦ by
        rw [hCe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
          mul_one]
    have htr_C : C.operatorTrace = ∑' i : s, nu i := by
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc e]
      exact tsum_congr fun i ↦ by
        rw [hCe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
          mul_one]
    have hCC_mem :
        C ∘L C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
      ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin C
    have htr_CC : (C ∘L C).operatorTrace = ∑' i : s, nu i ^ 2 := by
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hCC_mem e]
      exact tsum_congr fun i ↦ by
        simp [ContinuousLinearMap.comp_apply, hCe i, map_smul, inner_smul_right,
          e.orthonormal.1 i, sq]
    have hsum_nu2 : Summable fun i : s ↦ nu i ^ 2 :=
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hCC_mem e).congr fun i ↦ by
        simp [ContinuousLinearMap.comp_apply, hCe i, map_smul, inner_smul_right,
          e.orthonormal.1 i, sq]
    rw [htr_CC, htr_C]
    refine hsum_nu2.tsum_le_of_sum_le fun A ↦ ?_
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hnu_nn i).trans ?_
    have hle := hsum_nu.sum_le_tsum A fun i _ ↦ hnu_nn i
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hnu_nn i) hle 2
  have hpow4 : ∫ m, ‖m - mBar‖ ^ 4 ∂hilbertGaussian mBar C = ∫ z : M, (‖z‖ ^ 2) ^ 2 ∂ν₀ := by
    rw [hilbertGaussian_eq_map_add mBar C,
      integral_map (by fun_prop : Continuous fun x : M ↦ mBar + x).aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp; ring)
  rw [hpow4]
  change (ν₀)[(fun z : M ↦ ‖z‖ ^ 2) ^ 2] ≤ _ at *
  dsimp [ν₀] at hv ⊢
  linarith

/-- Under a separable Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$, the
quadratic Taylor truncation error $|Q - Q_{\mathrm{quad}}|$ of any $C^3$ function $Q$ with bounded
third Fréchet derivative is integrable. -/
theorem integrable_abs_sub_quadTaylorApprox_hilbertGaussian {Q : M → ℝ} (hQ : ContDiff ℝ 3 Q)
    {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K) (mBar g : M) (C H2 : M →L[ℝ] M)
    (hg : ∀ y, ⟪g, y⟫ = fderiv ℝ Q mBar y)
    (hH2 : ∀ y, ⟪H2 y, y⟫ = fderiv ℝ (fderiv ℝ Q) mBar y y) :
    Integrable (fun m ↦ |Q m - quadTaylorApprox Q mBar g H2 m|) (hilbertGaussian mBar C) := by
  set ν := hilbertGaussian mBar C
  have hsub3 : MemLp (fun m : M ↦ m - mBar) (3 : ℕ) ν :=
    (IsGaussian.memLp_id ν 3 (by norm_num)).sub (memLp_const mBar)
  have hdom : Integrable (fun m : M ↦ (K / 6) * ‖m - mBar‖ ^ 3) ν :=
    (hsub3.integrable_norm_pow (by norm_num)).const_mul (K / 6)
  have hcont : Continuous (fun m ↦ |Q m - quadTaylorApprox Q mBar g H2 m|) := by
    have hQc : Continuous Q := hQ.continuous
    simp_rw [quadTaylorApprox_apply]; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact abs_sub_quadTaylorApprox_le hQ hK mBar g H2 hg hH2 m

/-- Global third-derivative Gaussian expectation bound on a separable Hilbert space $M$: if $Q$ is
$C^3$ with $\sup_m \|D^3 Q(m)\| \le K$ and $\mathcal{C}$ is positive trace-class, then
$\mathbb{E}_{\nu}[|Q - Q_{\mathrm{quad}}|] \le \sqrt{3}\, K\, \mathrm{Tr}(\mathcal{C})^{3/2}$.
-/
theorem integral_abs_sub_quadTaylorApprox_hilbertGaussian_le {Q : M → ℝ} (hQ : ContDiff ℝ 3 Q)
    {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K) (mBar g : M) {C : M →L[ℝ] M}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (H2 : M →L[ℝ] M) (hg : ∀ y, ⟪g, y⟫ = fderiv ℝ Q mBar y)
    (hH2 : ∀ y, ⟪H2 y, y⟫ = fderiv ℝ (fderiv ℝ Q) mBar y y) :
    ∫ m, |Q m - quadTaylorApprox Q mBar g H2 m| ∂hilbertGaussian mBar C ≤
      √3 * K * C.operatorTrace ^ ((3 : ℝ) / 2) := by
  set ν := hilbertGaussian mBar C
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK mBar)
  have htr0 : 0 ≤ C.operatorTrace := by
    let b := (exists_hilbertBasis ℝ M).choose_spec.choose
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
    exact tsum_nonneg fun i ↦ by simpa using hpos.re_inner_nonneg_right (b i)
  let f : M → M := fun m ↦ m - mBar
  have hf3 : MemLp f 3 ν := (IsGaussian.memLp_id ν 3 (by norm_num)).sub (memLp_const mBar)
  have hf4 : MemLp f 4 ν := (IsGaussian.memLp_id ν 4 (by norm_num)).sub (memLp_const mBar)
  have hstep1 : (∫ m, |Q m - quadTaylorApprox Q mBar g H2 m| ∂ν) ≤
      (K / 6) * ∫ m, ‖m - mBar‖ ^ 3 ∂ν :=
    (integral_mono (integrable_abs_sub_quadTaylorApprox_hilbertGaussian hQ hK mBar g C H2 hg hH2)
      ((hf3.integrable_norm_pow (by norm_num)).const_mul _) fun m ↦
      abs_sub_quadTaylorApprox_le hQ hK mBar g H2 hg hH2 m).trans_eq (integral_const_mul _ _)
  have hlp := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) (p := 3) (q := 4) (by norm_num)
  rw [hf3.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hf4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hlp
  simp only [ENNReal.toReal_ofNat, f, show ((3 : ℝ) : ℝ) = (3 : ℕ) by norm_num,
    show ((4 : ℝ) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hlp
  have hI3_nn : 0 ≤ ∫ m, ‖m - mBar‖ ^ 3 ∂ν :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have hI4_nn : 0 ≤ ∫ m, ‖m - mBar‖ ^ 4 ∂ν :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  rw [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI4_nn _)] at hlp
  have hcs : (∫ m, ‖m - mBar‖ ^ 3 ∂ν) ^ 4 ≤ (∫ m, ‖m - mBar‖ ^ 4 ∂ν) ^ 3 := by
    have h12 := pow_le_pow_left₀ (Real.rpow_nonneg hI3_nn _) hlp 12
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hI3_nn, ← Real.rpow_natCast, ← Real.rpow_mul hI4_nn,
      show ((3 : ℕ) : ℝ)⁻¹ * (12 : ℕ) = (4 : ℕ) by norm_num,
      show ((4 : ℕ) : ℝ)⁻¹ * (12 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast] at h12
  have hc3 : (∫ m, ‖m - mBar‖ ^ 3 ∂ν) ^ 4 ≤ 27 * C.operatorTrace ^ 6 :=
    hcs.trans ((pow_le_pow_left₀ hI4_nn
      (fourth_moment_norm_sub_hilbertGaussian_le mBar hpos htc) 3).trans_eq (by ring))
  have hrhs_nn : 0 ≤ √3 * K * C.operatorTrace ^ ((3 : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK0) (Real.rpow_nonneg htr0 _)
  refine hstep1.trans (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hrhs_nn ?_)
  have hrp : (C.operatorTrace ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) = C.operatorTrace ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htr0,
      show (3 : ℝ) / 2 * (4 : ℕ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq3 : (√3 : ℝ) ^ 4 = 9 := by
    rw [show (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, mul_pow, mul_pow, hsq3, hrp]
  have hmul := mul_le_mul_of_nonneg_left hc3
    (pow_nonneg (div_nonneg hK0 (by norm_num : (0 : ℝ) ≤ 6)) 4)
  have htr6_nn : 0 ≤ K ^ 4 * C.operatorTrace ^ 6 := by positivity
  nlinarith

/-- Parameter-free Hilbert-space specialization of
`integral_abs_sub_quadTaylorApprox_hilbertGaussian_le` using `gradient Q mBar` and
`TauCeti.hessianOperator Q mBar`. -/
theorem integral_abs_sub_quadTaylorApprox_hilbertGaussian_grad_hess_le {Q : M → ℝ}
    (hQ : ContDiff ℝ 3 Q) {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K) (mBar : M)
    {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    ∫ m, |Q m - quadTaylorApprox Q mBar (gradient Q mBar) (TauCeti.hessianOperator Q mBar) m|
        ∂hilbertGaussian mBar C ≤ √3 * K * C.operatorTrace ^ ((3 : ℝ) / 2) :=
  integral_abs_sub_quadTaylorApprox_hilbertGaussian_le hQ hK mBar (gradient Q mBar) hpos htc
    (TauCeti.hessianOperator Q mBar) (fun _ ↦ inner_gradient_left)
    (fun y ↦ TauCeti.inner_hessianOperator_left Q mBar y y)

/-- Hilbert-space closed-form identity for the linear Gaussian mixture Taylor expectation
estimator: $\sum_i w_i \mathbb{E}_{\nu_i}[Q_{\mathrm{lin},i}] = \sum_i w_i Q(\bar{m}_i)$. -/
theorem mixtureTaylorMean_linearTaylorApprox_hilbertGaussian_eq (w : StdSimplex ℝ≥0 κ)
    (Q : M → ℝ) (mBar g : κ → M) (C : κ → M →L[ℝ] M) :
    mixtureTaylorMean w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) = linearMixtureMean w Q mBar := by
  rw [mixtureTaylorMean_def, linearMixtureMean_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_linearTaylorApprox_hilbertGaussian]

/-- Hilbert-space closed-form identity for the quadratic Gaussian mixture Taylor expectation
estimator: $\sum_i w_i \mathbb{E}_{\nu_i}[Q_{\mathrm{quad},i}] =
\sum_i w_i (Q(\bar{m}_i) + \frac{1}{2}\mathrm{Tr}(H_{2,i}\mathcal{C}_i))$. -/
theorem mixtureTaylorMean_quadTaylorApprox_hilbertGaussian_eq (w : StdSimplex ℝ≥0 κ)
    (Q : M → ℝ) (mBar g : κ → M) {C H2 : κ → M →L[ℝ] M}
    (hpos : ∀ i, 0 < w.weights i → (C i).IsPositive)
    (htc : ∀ i, 0 < w.weights i →
      C i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    mixtureTaylorMean w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ quadTaylorApprox Q (mBar i) (g i) (H2 i)) =
      quadMixtureMean w Q mBar (fun i ↦ (H2 i ∘L C i).operatorTrace) := by
  rw [mixtureTaylorMean_def, quadMixtureMean_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · rw [integral_quadTaylorApprox_hilbertGaussian Q (mBar i) (g i) (hpos i hw_pos) (htc i hw_pos)]

/-- Exact Hilbert-space Gaussian second moment of the linear Taylor approximation:
$\mathbb{E}_{\nu}[Q_{\mathrm{lin}}^2] = Q(\bar{m})^2 + \langle g, \mathcal{C} g \rangle$. -/
theorem integral_sq_linearTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    ∫ m, (linearTaylorApprox Q mBar g m) ^ 2 ∂hilbertGaussian mBar C =
      (Q mBar) ^ 2 + ⟪g, C g⟫ := by
  have hmem : MemLp (linearTaylorApprox Q mBar g) 2 (hilbertGaussian mBar C) := by
    have heq : linearTaylorApprox Q mBar g = quadTaylorApprox Q mBar g 0 := by
      ext m; rw [quadTaylorApprox_zero_hessian]
    exact heq ▸ memLp_two_quadTaylorApprox_hilbertGaussian Q mBar g C 0
  have hv := variance_eq_sub hmem
  rw [integral_linearTaylorApprox_hilbertGaussian,
    variance_linearTaylorApprox_hilbertGaussian Q mBar g hpos htc] at hv
  simpa [Pi.pow_apply] using
    (by linarith : (hilbertGaussian mBar C)[linearTaylorApprox Q mBar g ^ 2] =
      (Q mBar) ^ 2 + ⟪g, C g⟫)

/-- Exact Hilbert-space Gaussian second moment of the quadratic Taylor approximation for
self-adjoint $H_2$:
$\mathbb{E}_{\nu}[Q_{\mathrm{quad}}^2] =
(Q(\bar{m}) + \frac{1}{2}\mathrm{Tr}(H_2 \mathcal{C}))^2 + \langle g, \mathcal{C} g \rangle +
\frac{1}{2}\mathrm{Tr}((H_2 \mathcal{C})^2)$. -/
theorem integral_sq_quadTaylorApprox_hilbertGaussian (Q : M → ℝ) (mBar g : M)
    {C H2 : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hH2 : IsSelfAdjoint H2) :
    ∫ m, (quadTaylorApprox Q mBar g H2 m) ^ 2 ∂hilbertGaussian mBar C =
      (Q mBar + (1 / 2 : ℝ) * (H2 ∘L C).operatorTrace) ^ 2 + ⟪g, C g⟫ +
        (1 / 2 : ℝ) * ((H2 ∘L C) ∘L (H2 ∘L C)).operatorTrace := by
  have hv := variance_eq_sub (memLp_two_quadTaylorApprox_hilbertGaussian Q mBar g C H2)
  rw [integral_quadTaylorApprox_hilbertGaussian Q mBar g hpos htc H2,
    variance_quadTaylorApprox_hilbertGaussian Q mBar g hpos htc hH2] at hv
  simpa [Pi.pow_apply] using
    (by linarith : (hilbertGaussian mBar C)[quadTaylorApprox Q mBar g H2 ^ 2] =
      (Q mBar + (1 / 2 : ℝ) * (H2 ∘L C).operatorTrace) ^ 2 + ⟪g, C g⟫ +
        (1 / 2 : ℝ) * ((H2 ∘L C) ∘L (H2 ∘L C)).operatorTrace)

/-- Hilbert-space closed-form identity for the linear Gaussian mixture Taylor variance estimator
$\widehat{V}_{\mathrm{lin},\mathrm{GM}}$. -/
theorem mixtureTaylorVar_linearTaylorApprox_hilbertGaussian_eq (w : StdSimplex ℝ≥0 κ)
    (Q : M → ℝ) (mBar g : κ → M) {C : κ → M →L[ℝ] M}
    (hpos : ∀ i, 0 < w.weights i → (C i).IsPositive)
    (htc : ∀ i, 0 < w.weights i →
      C i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    mixtureTaylorVar w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) =
      (∑ i, (w.weights i : ℝ) * ((Q (mBar i)) ^ 2 + ⟪g i, C i (g i)⟫)) -
        (linearMixtureMean w Q mBar) ^ 2 := by
  rw [mixtureTaylorVar_def, mixtureTaylorMean_linearTaylorApprox_hilbertGaussian_eq]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · rw [integral_sq_linearTaylorApprox_hilbertGaussian Q (mBar i) (g i)
      (hpos i hw_pos) (htc i hw_pos)]

/-- Hilbert-space closed-form identity for the quadratic Gaussian mixture Taylor variance estimator
$\widehat{V}_{\mathrm{quad},\mathrm{GM}}$. -/
theorem mixtureTaylorVar_quadTaylorApprox_hilbertGaussian_eq (w : StdSimplex ℝ≥0 κ)
    (Q : M → ℝ) (mBar g : κ → M) {C H2 : κ → M →L[ℝ] M}
    (hpos : ∀ i, 0 < w.weights i → (C i).IsPositive)
    (htc : ∀ i, 0 < w.weights i →
      C i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (hH2 : ∀ i, 0 < w.weights i → IsSelfAdjoint (H2 i)) :
    mixtureTaylorVar w (fun i ↦ hilbertGaussian (mBar i) (C i))
        (fun i ↦ quadTaylorApprox Q (mBar i) (g i) (H2 i)) =
      (∑ i, (w.weights i : ℝ) *
        ((Q (mBar i) + (1 / 2 : ℝ) * (H2 i ∘L C i).operatorTrace) ^ 2 +
          ⟪g i, C i (g i)⟫ +
          (1 / 2 : ℝ) * ((H2 i ∘L C i) ∘L (H2 i ∘L C i)).operatorTrace)) -
        (quadMixtureMean w Q mBar (fun i ↦ (H2 i ∘L C i).operatorTrace)) ^ 2 := by
  rw [mixtureTaylorVar_def,
    mixtureTaylorMean_quadTaylorApprox_hilbertGaussian_eq _ Q mBar g hpos htc]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · rw [integral_sq_quadTaylorApprox_hilbertGaussian Q (mBar i) (g i)
      (hpos i hw_pos) (htc i hw_pos) (hH2 i hw_pos)]

end HilbertThirdOrderAndMixtures

end HilbertGaussianQuadraticAndMixtures
end Papers.arxiv_2408_06615
