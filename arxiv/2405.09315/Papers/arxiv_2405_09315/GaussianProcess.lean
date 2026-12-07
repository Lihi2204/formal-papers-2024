module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian,
   "Operator-Valued Kernels, Machine Learning, and Dynamical Systems", arXiv:2405.09315,
   https://arxiv.org/abs/2405.09315. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_09315.UniversalFactorization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Hilbert Space-Valued Gaussian Processes and Operator-Valued Kernels

Formalizes the second half of Section 2 (Theorem 2.3, Definition 2.5, and Theorem 2.6) of
Palle E. T. Jorgensen and James Tian, *Operator-Valued Kernels, Machine Learning, and Dynamical
Systems* (`arXiv:2405.09315`):

1. **Canonical i.i.d. standard Gaussian probability space (`StdGaussianSpace`,
   `stdGaussianMeasure`, `stdNormalCoord`)**: constructs $\Omega = \mathbb{R}^\iota$ equipped with
   the infinite product measure $\mathbb{P} = \bigotimes_{i \in \iota} N(0, 1)$, proving that the
   coordinate projections $Z_i(\omega) = \omega(i)$ are independent $N(0, 1)$ random variables with
   $\mathbb{E}[Z_i] = 0$ and $\mathbb{E}[Z_i Z_j] = \delta_{i, j}$.
2. **Orthogonal $L^2(\Omega, \mathbb{P}; H)$ Gaussian series (`gaussianSeries`)**: for any
   square-summable family $(v_i)_{i \in \iota}$ in a complex Hilbert space $H$, proves
   convergence of $\sum_i Z_i v_i$ in $L^2(\Omega, \mathbb{P}; H)$ via Hilbert-space orthogonality
   (`OrthogonalFamily.summable_of_lp`), establishing zero mean, the Parseval covariance formula,
   and Gaussianity of finite-dimensional marginals via characteristic functions.
3. **Gaussian process realization of operator-valued kernels (`gaussianKernelProcess`)**: given
   an orthonormal basis $(\varphi_i)_{i \in \iota}$ of $H_{\tilde{K}}$, defines
   $W(t) = \sum_i (V(t)^* \varphi_i) Z_i$ (Eq. (2.8)), proves Theorem 2.6 (Eq. (2.9)) and the
   rank-one Bochner integral identity
   $K(s, t) = \int_\Omega |W(s)\rangle\langle W(t)| \, d\mathbb{P}$ (Eq. (2.6)), together
   with trace-class and finite-dimensional unconditional existence, the converse covariance kernel
   theorem, and unconditional cylindrical realization (`cylindricalGaussianKernelProcess`) for
   arbitrary Hilbert spaces.

## Main declarations

- `Papers.arxiv_2405_09315.StdGaussianSpace`: canonical sample space $\mathbb{R}^\iota$.
- `Papers.arxiv_2405_09315.stdGaussianMeasure`: product Gaussian measure
  $\bigotimes_{i \in \iota} N(0, 1)$.
- `Papers.arxiv_2405_09315.gaussianSeries`: $L^2$-convergent Gaussian series $\sum_i Z_i v_i$.
- `Papers.arxiv_2405_09315.gaussianKernelProcess`: kernel-induced $H$-valued Gaussian process
  $W(t) = \sum_i (V(t)^* \varphi_i) Z_i$.
- `Papers.arxiv_2405_09315.integral_inner_gaussianKernelProcess`: covariance identity
  $\mathbb{E}[\langle a, W(s) \rangle \langle W(t), c \rangle] = \langle a, K(s, t) c \rangle$
  (Theorem 2.6).
- `Papers.arxiv_2405_09315.integral_rankOne_gaussianKernelProcess`: Bochner integral identity
  $K(s, t) = \int_\Omega |W(s)\rangle\langle W(t)| \, d\mathbb{P}$ (Theorem 2.3, Eq. (2.6)).
- `Papers.arxiv_2405_09315.exists_gaussianKernelProcess_of_traceClass`: unconditional existence
  when $K(s, s)$ is trace-class.
- `Papers.arxiv_2405_09315.exists_gaussianKernelProcess_of_finiteDimensional`: unconditional
  existence for finite-dimensional $H$.
- `Papers.arxiv_2405_09315.isOpPosDefKernel_of_gaussianProcess`: converse of Theorem 2.3.
- `Papers.arxiv_2405_09315.cylindricalGaussianKernelProcess`: unconditional cylindrical
  Gaussian realization on $S \times H$ for general Hilbert spaces $H$.

## Source correspondence

- `cp.tex`:
  - Eq. (2.8): `StdGaussianSpace`, `stdGaussianMeasure`, `gaussianKernelProcess`.
  - Theorem 2.6 (Eq. (2.9)): `integral_inner_gaussianKernelProcess`,
    `isGaussianProcess_gaussianKernelProcess`, `integral_gaussianKernelProcess_eq_zero`.
  - Theorem 2.3 (Eq. (2.6)): `integral_rankOne_gaussianKernelProcess`,
    `exists_gaussianKernelProcess_of_traceClass`,
    `exists_gaussianKernelProcess_of_finiteDimensional`,
    `isOpPosDefKernel_of_gaussianProcess`.

## Formalization Notes

- For infinite-dimensional $H$, realizing $W(t) = \sum_i (V(t)^* \varphi_i) Z_i$ as an $H$-valued
  random variable in $L^2(\Omega, \mathbb{P}; H)$ requires $K(t, t)$ to be trace-class
  ($\sum_i \|V(t)^* \varphi_i\|_H^2 < \infty$, automatic when $\dim H < \infty$). Without the
  trace-class condition, $W$ is realized as a cylindrical Gaussian process on $S \times H$
  (`cylindricalGaussianKernelProcess`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2405_09315

section StdGaussian

universe w

/-- Canonical probability space `ℝ^ι` carrying an i.i.d. family of standard real Gaussian random
variables indexed by `ι`. -/
@[nolint defsWithUnderscore]
abbrev StdGaussianSpace (ι : Type w) : Type w := ι → ℝ

/-- Infinite product measure `⨂_{i : ι} N(0, 1)` on `StdGaussianSpace ι`. -/
@[nolint defsWithUnderscore]
def stdGaussianMeasure (ι : Type w) : Measure (StdGaussianSpace ι) :=
  Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

/-- The `i`-th standard normal coordinate `ω ↦ ω i` on `StdGaussianSpace ι`. -/
@[nolint defsWithUnderscore]
def stdNormalCoord {ι : Type w} (i : ι) (ω : StdGaussianSpace ι) : ℝ :=
  ω i

@[simp, grind =]
theorem stdNormalCoord_apply {ι : Type w} (i : ι) (ω : StdGaussianSpace ι) :
    stdNormalCoord i ω = ω i := by
  rfl

/-- `stdGaussianMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianMeasure (ι : Type w) :
    IsProbabilityMeasure (stdGaussianMeasure ι) := by
  rw [stdGaussianMeasure]
  infer_instance

/-- Each coordinate `stdNormalCoord i` is measurable. -/
@[fun_prop]
theorem measurable_stdNormalCoord {ι : Type w} (i : ι) :
    Measurable (stdNormalCoord i) :=
  measurable_pi_apply i

/-- Each coordinate `stdNormalCoord i` has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_stdNormalCoord {ι : Type w} (i : ι) :
    HasLaw (stdNormalCoord i) (gaussianReal 0 1) (stdGaussianMeasure ι) :=
  MeasurePreserving.hasLaw (measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) i)

/-- Each coordinate `stdNormalCoord i` has a Gaussian law. -/
theorem hasGaussianLaw_stdNormalCoord {ι : Type w} (i : ι) :
    HasGaussianLaw (stdNormalCoord i) (stdGaussianMeasure ι) :=
  (hasLaw_stdNormalCoord i).hasGaussianLaw

/-- The coordinates `(stdNormalCoord i)_{i : ι}` are mutually independent under
`stdGaussianMeasure ι`. -/
theorem iIndepFun_stdNormalCoord (ι : Type w) :
    iIndepFun (fun i : ι ↦ stdNormalCoord i) (stdGaussianMeasure ι) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_stdNormalCoord i)]
  have hfun : (fun (ω : StdGaussianSpace ι) (i : ι) ↦ stdNormalCoord i ω) = id := rfl
  rw [hfun, Measure.map_id, stdGaussianMeasure]
  congr 1
  funext i
  rw [← stdGaussianMeasure]
  exact ((hasLaw_stdNormalCoord i).map_eq).symm

/-- Each coordinate `stdNormalCoord i` belongs to `L²(stdGaussianMeasure ι)`. -/
theorem memLp_stdNormalCoord {ι : Type w} (i : ι) :
    MemLp (stdNormalCoord i) 2 (stdGaussianMeasure ι) :=
  (hasGaussianLaw_stdNormalCoord i).memLp_two

/-- Each coordinate `stdNormalCoord i` is integrable under `stdGaussianMeasure ι`. -/
theorem integrable_stdNormalCoord {ι : Type w} (i : ι) :
    Integrable (stdNormalCoord i) (stdGaussianMeasure ι) :=
  (hasGaussianLaw_stdNormalCoord i).integrable

/-- Each coordinate `stdNormalCoord i` has mean `0`. -/
theorem integral_stdNormalCoord {ι : Type w} (i : ι) :
    ∫ ω, stdNormalCoord i ω ∂stdGaussianMeasure ι = 0 := by
  rw [(hasLaw_stdNormalCoord i).integral_eq, integral_id_gaussianReal]

/-- Second moments of `stdNormalCoord`: `𝔼[Z_i Z_j] = δ_{i, j}`. -/
theorem integral_stdNormalCoord_mul {ι : Type w} [DecidableEq ι] (i j : ι) :
    ∫ ω, stdNormalCoord i ω * stdNormalCoord j ω ∂stdGaussianMeasure ι =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hvar := variance_eq_integral (measurable_stdNormalCoord i).aemeasurable
      (μ := stdGaussianMeasure ι)
    simp only [integral_stdNormalCoord, sub_zero, sq] at hvar
    rw [← hvar, (hasLaw_stdNormalCoord i).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  · simp only [hij, ↓reduceIte]
    have hind : IndepFun (stdNormalCoord i) (stdNormalCoord j) (stdGaussianMeasure ι) :=
      (iIndepFun_stdNormalCoord ι).indepFun hij
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      (integrable_stdNormalCoord i).aestronglyMeasurable
      (integrable_stdNormalCoord j).aestronglyMeasurable, integral_stdNormalCoord,
      integral_stdNormalCoord, zero_mul]

/-- Complexified second moments: `𝔼[conj (Z_i : ℂ) * (Z_j : ℂ)] = δ_{i, j}`. -/
theorem integral_stdNormalCoord_complex_mul {ι : Type w} [DecidableEq ι] (i j : ι) :
    ∫ ω, conj (stdNormalCoord i ω : ℂ) * (stdNormalCoord j ω : ℂ) ∂stdGaussianMeasure ι =
      if i = j then 1 else 0 := by
  have hfun :
      (fun ω ↦ conj (stdNormalCoord i ω : ℂ) * (stdNormalCoord j ω : ℂ)) =
        fun ω ↦ ((stdNormalCoord i ω * stdNormalCoord j ω : ℝ) : ℂ) := by
    ext ω
    simp
  rw [hfun, integral_complex_ofReal, integral_stdNormalCoord_mul]
  split_ifs <;> simp

/-- `stdNormalCoord i` embedded into `Lp ℝ 2 (stdGaussianMeasure ι)`. -/
@[nolint defsWithUnderscore]
def stdNormalCoordLp {ι : Type w} (i : ι) : Lp ℝ 2 (stdGaussianMeasure ι) :=
  (memLp_stdNormalCoord i).toLp (stdNormalCoord i)

/-- The family `(stdNormalCoordLp i)_{i : ι}` is orthonormal in `Lp ℝ 2 (stdGaussianMeasure ι)`. -/
theorem orthonormal_stdNormalCoordLp (ι : Type w) :
    Orthonormal ℝ (fun i : ι ↦ stdNormalCoordLp i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [MeasureTheory.L2.inner_def]
  have hae :
      (fun ω ↦ ⟪stdNormalCoordLp i ω, stdNormalCoordLp j ω⟫_ℝ) =ᵐ[stdGaussianMeasure ι]
        fun ω ↦ stdNormalCoord i ω * stdNormalCoord j ω := by
    filter_upwards [(memLp_stdNormalCoord i).coeFn_toLp,
      (memLp_stdNormalCoord j).coeFn_toLp] with ω hi hj
    rw [stdNormalCoordLp, stdNormalCoordLp, hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_stdNormalCoord_mul]

/-- Any real square-summable family `c : ι → ℝ` yields a summable orthogonal series in
`Lp ℝ 2 (stdGaussianMeasure ι)`. -/
theorem summable_smul_stdNormalCoordLp {ι : Type w} {c : ι → ℝ}
    (hc : Summable (fun i ↦ c i ^ 2)) :
    Summable (fun i ↦ c i • stdNormalCoordLp i) := by
  classical
  let S_i (i : ι) : Submodule ℝ (Lp ℝ 2 (stdGaussianMeasure ι)) :=
    Submodule.span ℝ ({stdNormalCoordLp i} : Set _)
  let G : ι → Type _ := fun i ↦ ↥(S_i i)
  let V : ∀ i, G i →ₗᵢ[ℝ] Lp ℝ 2 (stdGaussianMeasure ι) := fun i ↦ (S_i i).subtypeₗᵢ
  have horth : OrthogonalFamily ℝ G V := by
    intro i j hij ⟨u, hu⟩ ⟨w, hw⟩
    rw [Submodule.mem_span_singleton] at hu hw
    rcases hu with ⟨a, rfl⟩
    rcases hw with ⟨b, rfl⟩
    have hij_inner := (orthonormal_iff_ite.mp (orthonormal_stdNormalCoordLp ι)) i j
    simp only [hij, ↓reduceIte] at hij_inner
    change ⟪a • stdNormalCoordLp i, b • stdNormalCoordLp j⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, conj_trivial, hij_inner, mul_zero, mul_zero]
  let f : ∀ i, G i := fun i ↦ ⟨c i • stdNormalCoordLp i,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
  have hf : Memℓp f 2 := by
    refine memℓp_gen ?_
    have hnorm (i : ι) : ‖f i‖ ^ 2 = c i ^ 2 := by
      change ‖c i • stdNormalCoordLp i‖ ^ 2 = c i ^ 2
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        (orthonormal_stdNormalCoordLp ι).norm_eq_one i, one_pow, mul_one]
    simpa [hnorm] using hc
  exact horth.summable_of_lp ⟨f, hf⟩

end StdGaussian

section GaussianSeries

universe v w

variable {ι : Type w} {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def stdGaussianIntegralCLM (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    (ι : Type w) : Lp E 2 (stdGaussianMeasure ι) →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, f ω ∂stdGaussianMeasure ι
      map_add' := fun f g ↦ by
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        exact integral_add
          (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num)))
          (memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num)))
      map_smul' := fun c f ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul c f)]
        exact integral_smul c (f : StdGaussianSpace ι → E) }
    1 fun f ↦ by
      rw [one_mul]
      calc ‖∫ ω, f ω ∂stdGaussianMeasure ι‖
          ≤ ∫ ω, ‖f ω‖ ∂stdGaussianMeasure ι := norm_integral_le_integral_norm _
        _ ≤ ‖f‖ := by
          have h12 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
            (eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := stdGaussianMeasure ι)
              (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          rw [← Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
            ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)] at h12
          exact h12

omit [CompleteSpace H] in
/-- Each term `ω ↦ (Z_i(ω) : ℂ) • x` lies in `L²(stdGaussianMeasure ι; H)`. -/
theorem memLp_stdNormalCoord_smul (i : ι) (x : H) :
    MemLp (fun ω ↦ (stdNormalCoord i ω : ℂ) • x) 2 (stdGaussianMeasure ι) := by
  have hmul : MemLp (fun ω ↦ ‖stdNormalCoord i ω‖ * ‖x‖) 2 (stdGaussianMeasure ι) :=
    (memLp_stdNormalCoord i).norm.mul_const ‖x‖
  refine MemLp.mono' hmul ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact (Complex.continuous_ofReal.smul continuous_const).comp_aestronglyMeasurable
      (measurable_stdNormalCoord i).aestronglyMeasurable
  · rw [norm_smul, Complex.norm_real]

/-- The `i`-th term `ω ↦ (Z_i(ω) : ℂ) • x` embedded into `Lp H 2 (stdGaussianMeasure ι)`. -/
@[nolint defsWithUnderscore]
def gaussianTermLp (i : ι) (x : H) : Lp H 2 (stdGaussianMeasure ι) :=
  (memLp_stdNormalCoord_smul i x).toLp (fun ω ↦ (stdNormalCoord i ω : ℂ) • x)

omit [CompleteSpace H] in
/-- Inner product of two `gaussianTermLp` elements:
`⟪Z_i x, Z_j y⟫_{L²} = (if i = j then 1 else 0) * ⟪x, y⟫_H`. -/
theorem inner_gaussianTermLp [DecidableEq ι] (i j : ι) (x y : H) :
    ⟪gaussianTermLp i x, gaussianTermLp j y⟫_ℂ = (if i = j then 1 else 0) * ⟪x, y⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  have hae :
      (fun ω ↦ ⟪gaussianTermLp i x ω, gaussianTermLp j y ω⟫_ℂ) =ᵐ[stdGaussianMeasure ι]
        fun ω ↦ (conj (stdNormalCoord i ω : ℂ) * (stdNormalCoord j ω : ℂ)) * ⟪x, y⟫_ℂ := by
    filter_upwards [(memLp_stdNormalCoord_smul i x).coeFn_toLp,
      (memLp_stdNormalCoord_smul j y).coeFn_toLp] with ω h1 h2
    rw [gaussianTermLp, gaussianTermLp, h1, h2, inner_smul_left, inner_smul_right, mul_assoc]
  rw [integral_congr_ae hae, integral_mul_const, integral_stdNormalCoord_complex_mul]

omit [CompleteSpace H] in
/-- Squared `L²` norm of `gaussianTermLp i x` equals `‖x‖ ^ 2`. -/
@[simp]
theorem norm_gaussianTermLp_sq (i : ι) (x : H) :
    ‖gaussianTermLp i x‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  have h := inner_gaussianTermLp i i x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  simp only [↓reduceIte, one_mul] at h
  exact_mod_cast h

/-- Any square-summable family `v : ι → H` yields an unconditionally summable family
`i ↦ gaussianTermLp i (v i)` in `Lp H 2 (stdGaussianMeasure ι)`. -/
theorem summable_gaussianTermLp {v : ι → H} (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) :
    Summable (fun i ↦ gaussianTermLp i (v i)) := by
  classical
  let S_i (i : ι) : Submodule ℂ (Lp H 2 (stdGaussianMeasure ι)) :=
    Submodule.span ℂ ({gaussianTermLp i (v i)} : Set _)
  let G : ι → Type _ := fun i ↦ ↥(S_i i)
  let V : ∀ i, G i →ₗᵢ[ℂ] Lp H 2 (stdGaussianMeasure ι) := fun i ↦ (S_i i).subtypeₗᵢ
  have horth : OrthogonalFamily ℂ G V := by
    intro i j hij ⟨u, hu⟩ ⟨w, hw⟩
    rw [Submodule.mem_span_singleton] at hu hw
    rcases hu with ⟨c, rfl⟩
    rcases hw with ⟨d, rfl⟩
    have hij_inner := inner_gaussianTermLp i j (v i) (v j)
    simp only [hij, ↓reduceIte, zero_mul] at hij_inner
    change ⟪c • gaussianTermLp i (v i), d • gaussianTermLp j (v j)⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, hij_inner, mul_zero, mul_zero]
  let f : ∀ i, G i := fun i ↦ ⟨gaussianTermLp i (v i), Submodule.mem_span_singleton_self _⟩
  have hf : Memℓp f 2 := by
    refine memℓp_gen ?_
    have hnorm (i : ι) : ‖f i‖ ^ 2 = ‖v i‖ ^ 2 := by
      change ‖gaussianTermLp i (v i)‖ ^ 2 = ‖v i‖ ^ 2
      exact norm_gaussianTermLp_sq i (v i)
    simpa [hnorm] using hv
  exact horth.summable_of_lp ⟨f, hf⟩

/-- The `L²(stdGaussianMeasure ι; H)` sum `∑' i, Z_i v_i`. -/
@[nolint defsWithUnderscore]
def gaussianSeriesLp (v : ι → H) : Lp H 2 (stdGaussianMeasure ι) :=
  ∑' i, gaussianTermLp i (v i)

/-- A concrete measurable representative `StdGaussianSpace ι → H` of `gaussianSeriesLp v`. -/
@[nolint defsWithUnderscore]
def gaussianSeries (v : ι → H) : StdGaussianSpace ι → H :=
  gaussianSeriesLp v

omit [CompleteSpace H] in
/-- `gaussianSeries v` lies in `L²(stdGaussianMeasure ι; H)`. -/
theorem memLp_gaussianSeries (v : ι → H) :
    MemLp (gaussianSeries v) 2 (stdGaussianMeasure ι) :=
  Lp.memLp (gaussianSeriesLp v)

omit [CompleteSpace H] in
/-- `gaussianSeries v` is integrable under `stdGaussianMeasure ι`. -/
theorem integrable_gaussianSeries (v : ι → H) :
    Integrable (gaussianSeries v) (stdGaussianMeasure ι) :=
  memLp_one_iff_integrable.mp ((memLp_gaussianSeries v).mono_exponent (by norm_num))

/-- `gaussianSeries v` has zero Bochner expectation `𝔼[∑_i Z_i v_i] = 0`. -/
@[simp]
theorem integral_gaussianSeries_eq_zero {v : ι → H} (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) :
    ∫ ω, gaussianSeries v ω ∂stdGaussianMeasure ι = 0 := by
  let expCLM := stdGaussianIntegralCLM ℂ (E := H) ι
  have hexp_apply (f : Lp H 2 (stdGaussianMeasure ι)) :
      expCLM f = ∫ ω, f ω ∂stdGaussianMeasure ι := rfl
  rw [gaussianSeries, ← hexp_apply, gaussianSeriesLp,
    expCLM.map_tsum (summable_gaussianTermLp hv)]
  have hterm (i : ι) : expCLM (gaussianTermLp i (v i)) = 0 := by
    rw [hexp_apply, gaussianTermLp,
      integral_congr_ae (memLp_stdNormalCoord_smul i (v i)).coeFn_toLp,
      integral_smul_const, integral_complex_ofReal, integral_stdNormalCoord,
      Complex.ofReal_zero, zero_smul]
  simp [hterm]

/-- Covariance identity for `L²`-convergent Gaussian series:
`𝔼[⟪a, ∑_i Z_i v_i⟫ * ⟪∑_j Z_j u_j, b⟫] = ∑' i, ⟪a, v_i⟫ * ⟪u_i, b⟫`. -/
theorem integral_inner_gaussianSeries {v u : ι → H}
    (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) (hu : Summable (fun i ↦ ‖u i‖ ^ 2)) (a b : H) :
    ∫ ω, ⟪a, gaussianSeries v ω⟫_ℂ * ⟪gaussianSeries u ω, b⟫_ℂ ∂stdGaussianMeasure ι =
      ∑' i, ⟪a, v i⟫_ℂ * ⟪u i, b⟫_ℂ := by
  let pairA : Lp H 2 (stdGaussianMeasure ι) →L[ℂ] Lp ℂ 2 (stdGaussianMeasure ι) :=
    (innerSL ℂ a).compLpL 2 (stdGaussianMeasure ι)
  let pairB : Lp H 2 (stdGaussianMeasure ι) →L[ℂ] Lp ℂ 2 (stdGaussianMeasure ι) :=
    (innerSL ℂ b).compLpL 2 (stdGaussianMeasure ι)
  classical
  have hinner_eq :
      ⟪pairB (gaussianSeriesLp u), pairA (gaussianSeriesLp v)⟫_ℂ =
        ∫ ω, ⟪a, gaussianSeries v ω⟫_ℂ * ⟪gaussianSeries u ω, b⟫_ℂ ∂stdGaussianMeasure ι := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℂ b).coeFn_compLpL (gaussianSeriesLp u),
      (innerSL ℂ a).coeFn_compLpL (gaussianSeriesLp v)] with ω hB hA
    rw [hB, hA, RCLike.inner_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_conj_symm, mul_comm]
    rw [mul_comm]
    rfl
  have hA_eq : pairA (gaussianSeriesLp v) = ∑' i, pairA (gaussianTermLp i (v i)) :=
    pairA.map_tsum (summable_gaussianTermLp hv)
  have hB_eq : pairB (gaussianSeriesLp u) = ∑' j, pairB (gaussianTermLp j (u j)) :=
    pairB.map_tsum (summable_gaussianTermLp hu)
  rw [← hinner_eq, hB_eq, hA_eq]
  have hsumA : Summable (fun i ↦ pairA (gaussianTermLp i (v i))) :=
    pairA.summable (summable_gaussianTermLp hv)
  have hsumB : Summable (fun j ↦ pairB (gaussianTermLp j (u j))) :=
    pairB.summable (summable_gaussianTermLp hu)
  have hleft (j : ι) :
      ⟪∑' i, pairB (gaussianTermLp i (u i)), pairA (gaussianTermLp j (v j))⟫_ℂ =
        ∑' i, ⟪pairB (gaussianTermLp i (u i)), pairA (gaussianTermLp j (v j))⟫_ℂ := by
    rw [← innerSL_apply_apply, ← ContinuousLinearMap.flip_apply,
      ((innerSL ℂ).flip (pairA (gaussianTermLp j (v j)))).map_tsum hsumB]
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  rw [← innerSL_apply_apply,
    (innerSL ℂ (∑' i, pairB (gaussianTermLp i (u i)))).map_tsum hsumA]
  simp only [innerSL_apply_apply, hleft]
  have hsum_prod :
      Summable (fun p : ι × ι ↦
        ⟪pairB (gaussianTermLp p.1 (u p.1)), pairA (gaussianTermLp p.2 (v p.2))⟫_ℂ) := by
    have hnorm (p : ι × ι) :
        ‖⟪pairB (gaussianTermLp p.1 (u p.1)), pairA (gaussianTermLp p.2 (v p.2))⟫_ℂ‖ ≤
          if p.1 = p.2 then ‖a‖ * ‖v p.1‖ * (‖u p.1‖ * ‖b‖) else 0 := by
      rw [MeasureTheory.L2.inner_def]
      have hae :
          (fun ω ↦ ⟪pairB (gaussianTermLp p.1 (u p.1)) ω,
            pairA (gaussianTermLp p.2 (v p.2)) ω⟫_ℂ) =ᵐ[stdGaussianMeasure ι]
            fun ω ↦ (conj (stdNormalCoord p.1 ω : ℂ) * (stdNormalCoord p.2 ω : ℂ)) *
              (⟪a, v p.2⟫_ℂ * ⟪u p.1, b⟫_ℂ) := by
        filter_upwards
          [(innerSL ℂ b).coeFn_compLpL (gaussianTermLp p.1 (u p.1)),
          (innerSL ℂ a).coeFn_compLpL (gaussianTermLp p.2 (v p.2)),
          (memLp_stdNormalCoord_smul p.1 (u p.1)).coeFn_toLp,
          (memLp_stdNormalCoord_smul p.2 (v p.2)).coeFn_toLp] with ω hB hA h1 h2
        rw [hB, hA, gaussianTermLp, gaussianTermLp, h1, h2, innerSL_apply_apply,
          innerSL_apply_apply, RCLike.inner_apply, inner_smul_right, inner_smul_right,
          map_mul, Complex.conj_ofReal, inner_conj_symm]
        ring
      rw [integral_congr_ae hae, integral_mul_const, integral_stdNormalCoord_complex_mul]
      rcases p with ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, one_mul, norm_mul]
        exact mul_le_mul (norm_inner_le_norm a (v i)) (norm_inner_le_norm (u i) b)
          (norm_nonneg _) (by positivity)
      · simp [hij]
    let g : ι × ι → ℝ := fun p ↦ if p.1 = p.2 then ‖a‖ * ‖v p.1‖ * (‖u p.1‖ * ‖b‖) else 0
    have hdiag : Summable (fun i : ι ↦ g (i, i)) := by
      simp only [g, ↓reduceIte]
      have hsq : Summable (fun i : ι ↦ ‖a‖ * ‖b‖ * (‖v i‖ ^ 2 + ‖u i‖ ^ 2)) :=
        (hv.add hu).mul_left (‖a‖ * ‖b‖)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hsq
      calc ‖a‖ * ‖v i‖ * (‖u i‖ * ‖b‖)
          = ‖a‖ * ‖b‖ * (‖v i‖ * ‖u i‖) := by ring
        _ ≤ ‖a‖ * ‖b‖ * (‖v i‖ ^ 2 + ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith [two_mul_le_add_sq ‖v i‖ ‖u i‖,
              mul_nonneg (norm_nonneg (v i)) (norm_nonneg (u i))])
            (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    have hg_sum : Summable g := by
      refine (Function.Injective.summable_iff (g := fun i : ι ↦ (i, i))
        (fun _ _ h ↦ (Prod.mk.inj h).1) ?_).mp hdiag
      intro p hp
      simp only [Set.mem_range, not_exists] at hp
      have hne : p.1 ≠ p.2 := fun h ↦ hp p.1 (Prod.ext rfl h)
      simp [g, hne]
    exact Summable.of_norm_bounded hg_sum hnorm
  rw [Summable.tsum_comm hsum_prod]
  refine tsum_congr fun i ↦ ?_
  have hterm (j : ι) :
      ⟪pairB (gaussianTermLp i (u i)), pairA (gaussianTermLp j (v j))⟫_ℂ =
        if i = j then ⟪a, v i⟫_ℂ * ⟪u i, b⟫_ℂ else 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae :
        (fun ω ↦ ⟪pairB (gaussianTermLp i (u i)) ω, pairA (gaussianTermLp j (v j)) ω⟫_ℂ) =ᵐ[
            stdGaussianMeasure ι]
          fun ω ↦ (conj (stdNormalCoord i ω : ℂ) * (stdNormalCoord j ω : ℂ)) *
            (⟪a, v j⟫_ℂ * ⟪u i, b⟫_ℂ) := by
      filter_upwards
        [(innerSL ℂ b).coeFn_compLpL (gaussianTermLp i (u i)),
        (innerSL ℂ a).coeFn_compLpL (gaussianTermLp j (v j)),
        (memLp_stdNormalCoord_smul i (u i)).coeFn_toLp,
        (memLp_stdNormalCoord_smul j (v j)).coeFn_toLp] with ω hB hA h1 h2
      rw [hB, hA, gaussianTermLp, gaussianTermLp, h1, h2, innerSL_apply_apply,
        innerSL_apply_apply, RCLike.inner_apply, inner_smul_right, inner_smul_right,
        map_mul, Complex.conj_ofReal, inner_conj_symm]
      ring
    rw [integral_congr_ae hae, integral_mul_const, integral_stdNormalCoord_complex_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_mul]
      symm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hij
  rw [tsum_congr hterm, tsum_ite_eq']

private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ ‖x - y‖ := by
  have hfac :
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
        Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel, mul_one]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1).re = Real.cos (x - y) - 1 := by
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1).im = Real.sin (x - y) := by
    rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
  rw [hre, him, Real.norm_eq_abs, sq_abs]
  have htrig :
      (Real.cos (x - y) - 1) * (Real.cos (x - y) - 1) + Real.sin (x - y) * Real.sin (x - y) =
        (2 * Real.sin ((x - y) / 2)) ^ 2 := by
    have hcos : Real.cos (x - y) = 1 - 2 * Real.sin ((x - y) / 2) ^ 2 := by
      have := Real.cos_two_mul ((x - y) / 2)
      have h2 : 2 * ((x - y) / 2) = x - y := by ring
      rw [h2, Real.cos_sq'] at this
      linarith
    have hsc := Real.sin_sq_add_cos_sq (x - y)
    nlinarith
  rw [htrig]
  have hsin : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc (2 * Real.sin ((x - y) / 2)) ^ 2
      = (2 * |Real.sin ((x - y) / 2)|) ^ 2 := by rw [← sq_abs, abs_mul, Nat.abs_ofNat]
    _ ≤ (2 * |(x - y) / 2|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsin zero_le_two) 2
    _ = (x - y) ^ 2 := by
        rw [abs_div, Nat.abs_ofNat, mul_div_cancel₀ _ two_ne_zero, sq_abs]

private lemma eventuallyEq_finset_sum {α β ι' : Type*} [AddCommMonoid β]
    {m : MeasurableSpace α} {μ : Measure α} (s : Finset ι') {f g : ι' → α → β}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (fun x ↦ ∑ i ∈ s, f i x) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with x h1 h2
    simp [Finset.sum_insert ha, h1, h2]

private lemma lp_coeFn_finset_sum {α E ι' : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι') (f : ι' → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma integrable_finset_sum' {α E ι' : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι') {f : ι' → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α E ι' : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι') {f : ι' → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Any family of `L²`-convergent Gaussian series `s ↦ gaussianSeries (v s)` is a genuine
`H`-valued Gaussian process (`ProbabilityTheory.IsGaussianProcess`) over `ℝ`. -/
theorem isGaussianProcess_gaussianSeries [MeasurableSpace H] [BorelSpace H]
    {S : Type*} (v : S → ι → H)
    (hv : ∀ s, Summable (fun i ↦ ‖v s i‖ ^ 2)) :
    IsGaussianProcess (fun s ↦ gaussianSeries (v s)) (stdGaussianMeasure ι) := by
  classical
  let P := stdGaussianMeasure ι
  let : NormedSpace ℝ H := RestrictScalars.normedSpace ℝ ℂ H
  refine ⟨fun I ↦ ?_⟩
  let E := I → H
  let Y : StdGaussianSpace ι → E := fun ω ↦ I.restrict (fun x ↦ gaussianSeries (v x) ω)
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun s ↦ (Lp.stronglyMeasurable (gaussianSeriesLp (v s.1))).measurable
  have hL_meas (L : StrongDual ℝ E) : Measurable L := by
    let L_s (s : I) : H →L[ℝ] ℝ :=
      L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)
    have hL_eq : (L : E → ℝ) = fun x ↦ ∑ s : I, L_s s (x s) := by
      ext x
      have hx : x = ∑ s : I, Pi.single s (x s) := (Finset.univ_sum_single x).symm
      conv_lhs => rw [hx, map_sum]
      rfl
    rw [hL_eq]
    exact Finset.measurable_sum Finset.univ fun s _ ↦
      (L_s s).continuous.measurable.comp (measurable_pi_apply s)
  have hchar_one (L : StrongDual ℝ E) :
      charFun (P.map (fun ω ↦ L (Y ω))) 1 =
        Complex.exp (- ((∑' i, (∑ s : I,
          (L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s))
            (v s.1 i)) ^ 2 : ℝ) : ℂ) / 2) := by
    let L_s (s : I) : H →L[ℝ] ℝ :=
      L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)
    have hL_apply (x : E) : L x = ∑ s : I, L_s s (x s) := by
      have hx : x = ∑ s : I, Pi.single s (x s) := (Finset.univ_sum_single x).symm
      conv_lhs => rw [hx, map_sum]
      rfl
    let c : ι → ℝ := fun i ↦ ∑ s : I, L_s s (v s.1 i)
    have hc_summable : Summable (fun i ↦ c i ^ 2) := by
      have hbound (i : ι) : c i ^ 2 ≤ (I.card : ℝ) * ∑ s : I, ‖L_s s‖ ^ 2 * ‖v s.1 i‖ ^ 2 := by
        calc c i ^ 2 = (∑ s : I, L_s s (v s.1 i)) ^ 2 := rfl
          _ ≤ (I.card : ℝ) * ∑ s : I, L_s s (v s.1 i) ^ 2 := by
            simpa using
              sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s : I ↦ L_s s (v s.1 i))
          _ ≤ (I.card : ℝ) * ∑ s : I, ‖L_s s‖ ^ 2 * ‖v s.1 i‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (Nat.cast_nonneg _)
            rw [← mul_pow]
            have hnorm_le : |L_s s (v s.1 i)| ≤ ‖L_s s‖ * ‖v s.1 i‖ := by
              rw [← Real.norm_eq_abs]
              exact (L_s s).le_opNorm (v s.1 i)
            have hsq := (sq_le_sq₀ (abs_nonneg (L_s s (v s.1 i))) (by positivity)).mpr hnorm_le
            rwa [sq_abs] at hsq
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound ?_
      exact (summable_sum fun s _ ↦ (hv s.1).mul_left (‖L_s s‖ ^ 2)).mul_left (I.card : ℝ)
    let phiLp : Lp ℝ 2 P :=
      ∑ s : I, ((L_s s).compLpL 2 P) (gaussianSeriesLp (v s.1))
    have hphi_ae : (fun ω ↦ L (Y ω)) =ᵐ[P] phiLp := by
      have hterm_ae (s : I) :
          (fun ω ↦ L_s s (gaussianSeries (v s.1) ω)) =ᵐ[P]
            ((L_s s).compLpL 2 P) (gaussianSeriesLp (v s.1)) := by
        filter_upwards [(L_s s).coeFn_compLpL (gaussianSeriesLp (v s.1))] with ω hω
        rw [hω]
        rfl
      have hall :
          (fun ω ↦ ∑ s : I, L_s s (gaussianSeries (v s.1) ω)) =ᵐ[P]
            fun ω ↦ ∑ s : I, ((L_s s).compLpL 2 P) (gaussianSeriesLp (v s.1)) ω :=
        eventuallyEq_finset_sum (Finset.univ : Finset I) fun s _ ↦ hterm_ae s
      have hlp_sum := lp_coeFn_finset_sum (Finset.univ : Finset I)
        (fun s : I ↦ ((L_s s).compLpL 2 P) (gaussianSeriesLp (v s.1)))
      filter_upwards [hall, hlp_sum] with ω h1 h2
      rw [hL_apply]
      change ∑ s : I, L_s s (gaussianSeries (v s.1) ω) = phiLp ω
      rw [h1, h2]
    have hphiLp_eq : phiLp = ∑' i, c i • stdNormalCoordLp i := by
      have hterm_point (s : I) (i : ι) :
          ((L_s s).compLpL 2 P) (gaussianTermLp i (v s.1 i)) =
            L_s s (v s.1 i) • stdNormalCoordLp i := by
        ext1
        filter_upwards [(L_s s).coeFn_compLpL (gaussianTermLp i (v s.1 i)),
          (memLp_stdNormalCoord_smul i (v s.1 i)).coeFn_toLp,
          Lp.coeFn_smul (L_s s (v s.1 i)) (stdNormalCoordLp i),
          (memLp_stdNormalCoord i).coeFn_toLp] with ω h1 h2 hsmul h3
        rw [h1, gaussianTermLp, h2, hsmul, Pi.smul_apply, stdNormalCoordLp, h3]
        have hreal_smul : (stdNormalCoord i ω : ℂ) • v s.1 i = stdNormalCoord i ω • v s.1 i := by
          rw [Complex.coe_smul]
        rw [hreal_smul, map_smul, smul_eq_mul, mul_comm, smul_eq_mul]
      have hterm_s (s : I) :
          ((L_s s).compLpL 2 P) (gaussianSeriesLp (v s.1)) =
            ∑' i, L_s s (v s.1 i) • stdNormalCoordLp i := by
        rw [gaussianSeriesLp, (((L_s s).compLpL 2 P)).map_tsum
          (summable_gaussianTermLp (hv s.1))]
        simp_rw [hterm_point]
      have hsum_s (s : I) : Summable (fun i ↦ L_s s (v s.1 i) • stdNormalCoordLp i) := by
        simp_rw [← hterm_point s]
        exact (((L_s s).compLpL 2 P)).summable (summable_gaussianTermLp (hv s.1))
      simp_rw [phiLp, hterm_s]
      rw [← Summable.tsum_finsetSum (fun s _ ↦ hsum_s s)]
      refine tsum_congr fun i ↦ ?_
      rw [← Finset.sum_smul]
    let S_F (F : Finset ι) (ω : StdGaussianSpace ι) : ℝ := ∑ i ∈ F, c i * stdNormalCoord i ω
    have hSF_gauss (F : Finset ι) : HasGaussianLaw (S_F F) P := by
      have hind : iIndepFun (fun i : F ↦ stdNormalCoord i.1) P :=
        (iIndepFun_stdNormalCoord ι).precomp Subtype.val_injective
      have hjoint : HasGaussianLaw (fun ω (i : F) ↦ stdNormalCoord i.1 ω) P :=
        hind.hasGaussianLaw fun i ↦ hasGaussianLaw_stdNormalCoord i.1
      let linF : (F → ℝ) →L[ℝ] ℝ := ∑ i : F, (c i.1) • ContinuousLinearMap.proj i
      have heqF : S_F F = linF ∘ (fun ω (i : F) ↦ stdNormalCoord i.1 ω) := by
        ext ω
        simp only [S_F, linF, Function.comp_apply, sum_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          stdNormalCoord_apply]
        exact (Finset.sum_attach F (fun i ↦ c i * ω i)).symm
      rw [heqF]
      exact hjoint.map linF
    have hSF_mean (F : Finset ι) : ∫ ω, S_F F ω ∂P = 0 := by
      simp only [S_F]
      rw [integral_finset_sum' _ fun i _ ↦ (integrable_stdNormalCoord i).const_mul (c i)]
      simp_rw [integral_const_mul, integral_stdNormalCoord, mul_zero, Finset.sum_const_zero]
    have hSF_var (F : Finset ι) : Var[S_F F; P] = ∑ i ∈ F, c i ^ 2 := by
      have hmem : MemLp (S_F F) 2 P := (hSF_gauss F).memLp_two
      rw [variance_eq_integral hmem.aemeasurable, hSF_mean F]
      simp only [sub_zero, S_F, sq, Finset.sum_mul_sum]
      have hint1 :
          ∫ ω, (∑ i ∈ F, ∑ j ∈ F, (c i * stdNormalCoord i ω) * (c j * stdNormalCoord j ω)) ∂P =
            ∑ i ∈ F, ∑ j ∈ F, c i * c j * ∫ ω, stdNormalCoord i ω * stdNormalCoord j ω ∂P := by
        rw [integral_finset_sum' _ fun i _ ↦ ?_]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finset_sum' _ fun j _ ↦ ?_]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmul_eq :
                (fun ω ↦ (c i * stdNormalCoord i ω) * (c j * stdNormalCoord j ω)) =
                  fun ω ↦ (c i * c j) * (stdNormalCoord i ω * stdNormalCoord j ω) := by
              ext ω; ring
            rw [hmul_eq, integral_const_mul]
          · have hmul_eq :
                (fun ω ↦ (c i * stdNormalCoord i ω) * (c j * stdNormalCoord j ω)) =
                  fun ω ↦ (c i * c j) * (stdNormalCoord i ω * stdNormalCoord j ω) := by
              ext ω; ring
            rw [hmul_eq]
            exact ((memLp_stdNormalCoord i).integrable_mul (memLp_stdNormalCoord j)).const_mul _
        · refine integrable_finset_sum' _ fun j _ ↦ ?_
          have hmul_eq :
              (fun ω ↦ (c i * stdNormalCoord i ω) * (c j * stdNormalCoord j ω)) =
                fun ω ↦ (c i * c j) * (stdNormalCoord i ω * stdNormalCoord j ω) := by
            ext ω; ring
          rw [hmul_eq]
          exact ((memLp_stdNormalCoord i).integrable_mul (memLp_stdNormalCoord j)).const_mul _
      rw [hint1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.add_sum_erase F _ hi]
      have herase :
          (∑ j ∈ F.erase i, c i * c j * ∫ ω, stdNormalCoord i ω * stdNormalCoord j ω ∂P) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [integral_stdNormalCoord_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
      rw [herase, add_zero, integral_stdNormalCoord_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    have hSF_tendsto_lp :
        Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, c i • stdNormalCoordLp i) atTop (𝓝 phiLp) := by
      rw [hphiLp_eq]
      exact (summable_smul_stdNormalCoordLp hc_summable).hasSum
    have hchar_tendsto :
        Tendsto (fun F : Finset ι ↦ charFun (P.map (S_F F)) 1) atTop
          (𝓝 (charFun (P.map (fun ω ↦ L (Y ω))) 1)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hnorm_tendsto :
          Tendsto (fun F : Finset ι ↦ ‖phiLp - ∑ i ∈ F, c i • stdNormalCoordLp i‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hSF_tendsto_lp |>.congr fun F ↦ norm_sub_rev _ _
      obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hnorm_tendsto) ε hε
      refine ⟨F₀, fun F hF ↦ ?_⟩
      have hSF_ae : (S_F F : StdGaussianSpace ι → ℝ) =ᵐ[P]
          (∑ i ∈ F, c i • stdNormalCoordLp i : Lp ℝ 2 P) := by
        have hterm_ae (i : ι) :
            (fun ω ↦ c i * stdNormalCoord i ω) =ᵐ[P] (c i • stdNormalCoordLp i : Lp ℝ 2 P) := by
          filter_upwards [(memLp_stdNormalCoord i).coeFn_toLp,
            Lp.coeFn_smul (c i) (stdNormalCoordLp i)] with ω hω hsmul
          rw [hsmul, Pi.smul_apply, stdNormalCoordLp, hω, smul_eq_mul, mul_comm]
        have hall :
            (fun ω ↦ ∑ i ∈ F, c i * stdNormalCoord i ω) =ᵐ[P]
              fun ω ↦ ∑ i ∈ F, (c i • stdNormalCoordLp i : Lp ℝ 2 P) ω :=
          eventuallyEq_finset_sum F fun i _ ↦ hterm_ae i
        have hlp_sum := lp_coeFn_finset_sum F (fun i : ι ↦ c i • stdNormalCoordLp i)
        filter_upwards [hall, hlp_sum] with ω h1 h2
        rw [h2]
        exact h1
      have hLY_meas : AEMeasurable (fun ω ↦ L (Y ω)) P :=
        ((hL_meas L).comp hY_meas).aemeasurable
      have hchar_meas :
          AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I))
            (P.map (fun ω ↦ L (Y ω))) :=
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul Complex.measurable_ofReal).mul
            measurable_const)).aestronglyMeasurable
      have hchar_meas_SF :
          AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I))
            (P.map (S_F F)) :=
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul Complex.measurable_ofReal).mul
            measurable_const)).aestronglyMeasurable
      have hchar_Y :
          charFun (P.map (fun ω ↦ L (Y ω))) 1 =
            ∫ ω, Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P := by
        rw [charFun_apply_real, integral_map hLY_meas hchar_meas]
        simp
      have hchar_SF :
          charFun (P.map (S_F F)) 1 =
            ∫ ω, Complex.exp ((S_F F ω : ℂ) * Complex.I) ∂P := by
        rw [charFun_apply_real, integral_map (hSF_gauss F).aemeasurable hchar_meas_SF]
        simp
      have h_exp_meas (f : StdGaussianSpace ι → ℝ) (hf : AEMeasurable f P) :
          AEStronglyMeasurable (fun ω ↦ Complex.exp ((f ω : ℂ) * Complex.I)) P :=
        Complex.continuous_exp.measurable.comp_aemeasurable
          ((Complex.continuous_ofReal.measurable.comp_aemeasurable hf).mul_const Complex.I)
          |>.aestronglyMeasurable
      rw [dist_eq_norm, hchar_SF, hchar_Y, ← integral_sub]
      · calc ‖∫ ω, (Complex.exp ((S_F F ω : ℂ) * Complex.I) -
                Complex.exp ((L (Y ω) : ℂ) * Complex.I)) ∂P‖
            ≤ ∫ ω, ‖Complex.exp ((S_F F ω : ℂ) * Complex.I) -
                Complex.exp ((L (Y ω) : ℂ) * Complex.I)‖ ∂P :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω, ‖S_F F ω - L (Y ω)‖ ∂P := by
            refine integral_mono_ae ?_ ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
            · exact Integrable.of_bound
                ((h_exp_meas (S_F F) (hSF_gauss F).aemeasurable).sub
                  (h_exp_meas (fun ω ↦ L (Y ω)) hLY_meas)).norm 2
                (Filter.Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  calc ‖Complex.exp ((S_F F ω : ℂ) * Complex.I) -
                          Complex.exp ((L (Y ω) : ℂ) * Complex.I)‖
                      ≤ ‖Complex.exp ((S_F F ω : ℂ) * Complex.I)‖ +
                          ‖Complex.exp ((L (Y ω) : ℂ) * Complex.I)‖ := norm_sub_le _ _
                    _ = 1 + 1 := by simp [Complex.norm_exp_ofReal_mul_I]
                    _ = 2 := by norm_num)
            · exact (((hSF_gauss F).integrable).sub
                (memLp_one_iff_integrable.mp
                  (((Lp.memLp phiLp).ae_eq hphi_ae.symm).mono_exponent (by norm_num)))).norm
            · exact norm_exp_ofReal_mul_I_sub_le (S_F F ω) (L (Y ω))
          _ = ∫ ω, ‖(phiLp - ∑ i ∈ F, c i • stdNormalCoordLp i) ω‖ ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hphi_ae, hSF_ae,
              Lp.coeFn_sub phiLp (∑ i ∈ F, c i • stdNormalCoordLp i)] with ω h1 h2 h3
            rw [h3, Pi.sub_apply, norm_sub_rev, h1, h2]
          _ ≤ ‖phiLp - ∑ i ∈ F, c i • stdNormalCoordLp i‖ := by
            have h12 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
              (eLpNorm_le_eLpNorm_of_exponent_le
                (f := phiLp - ∑ i ∈ F, c i • stdNormalCoordLp i) (μ := P)
                (by norm_num : (1 : ℝ≥0∞) ≤ 2))
            rw [← Lp.norm_def,
              eLpNorm_one_eq_lintegral_eNorm
                (Lp.aestronglyMeasurable (phiLp - ∑ i ∈ F, c i • stdNormalCoordLp i)),
              ← integral_norm_eq_lintegral_eNorm
                (Lp.aestronglyMeasurable (phiLp - ∑ i ∈ F, c i • stdNormalCoordLp i))] at h12
            exact h12
          _ < ε := by
            simpa [dist_zero_right] using hF₀ F hF
      · exact Integrable.of_bound (h_exp_meas (S_F F) (hSF_gauss F).aemeasurable) 1
          (Filter.Eventually.of_forall fun ω ↦ by simp [Complex.norm_exp_ofReal_mul_I])
      · exact Integrable.of_bound (h_exp_meas (fun ω ↦ L (Y ω)) hLY_meas) 1
          (Filter.Eventually.of_forall fun ω ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    have hchar_limit :
        Tendsto (fun F : Finset ι ↦ charFun (P.map (S_F F)) 1) atTop
          (𝓝 (Complex.exp (- ((∑' i, c i ^ 2 : ℝ) : ℂ) / 2))) := by
      have hformula (F : Finset ι) :
          charFun (P.map (S_F F)) 1 = Complex.exp (- ((∑ i ∈ F, c i ^ 2 : ℝ) : ℂ) / 2) := by
        rw [(hSF_gauss F).charFun_map_eq]
        simp only [RCLike.inner_apply, conj_trivial, mul_one]
        rw [hSF_mean F, hSF_var F]
        simp [neg_div]
      simp_rw [hformula]
      have hsum_tendsto :
          Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, c i ^ 2) atTop (𝓝 (∑' i, c i ^ 2)) :=
        hc_summable.hasSum
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_tendsto).neg).div_const 2)
    exact tendsto_nhds_unique hchar_tendsto hchar_limit
  refine ⟨hY_meas.aemeasurable, ⟨fun L ↦ ?_⟩⟩
  let c : ι → ℝ :=
    fun i ↦ ∑ s : I, (L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)) (v s.1 i)
  let vVar : ℝ≥0 := ⟨∑' i, c i ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _⟩
  have hLY_meas : Measurable (fun ω ↦ L (Y ω)) := (hL_meas L).comp hY_meas
  have hmap_eq : (P.map Y).map L = P.map (fun ω ↦ L (Y ω)) :=
    Measure.map_map (hL_meas L) hY_meas
  have hlaw_eq : P.map (fun ω ↦ L (Y ω)) = gaussianReal 0 vVar := by
    have : IsProbabilityMeasure (P.map (fun ω ↦ L (Y ω))) :=
      (Measure.isProbabilityMeasure_map_iff hLY_meas.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hchar_t :
        charFun (P.map (fun ω ↦ L (Y ω))) t =
          charFun (P.map (fun ω ↦ (t • L) (Y ω))) 1 := by
      have hmeas_exp (r : ℝ) :
          AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I))
            (P.map (fun ω ↦ L (Y ω))) :=
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul Complex.measurable_ofReal).mul
            measurable_const)).aestronglyMeasurable
      have hmeas_exp1 :
          AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I))
            (P.map (fun ω ↦ (t • L) (Y ω))) :=
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul Complex.measurable_ofReal).mul
            measurable_const)).aestronglyMeasurable
      have htLY_meas : AEMeasurable (fun ω ↦ (t • L) (Y ω)) P :=
        ((hL_meas (t • L)).comp hY_meas).aemeasurable
      rw [charFun_apply_real, integral_map hLY_meas.aemeasurable (hmeas_exp t),
        charFun_apply_real, integral_map htLY_meas hmeas_exp1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [smul_apply, smul_eq_mul, mul_assoc]
    rw [hchar_t, hchar_one (t • L), charFun_gaussianReal]
    have hc_smul (i : ι) :
        (∑ s : I, ((t • L).comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)) (v s.1 i)) ^ 2 =
          t ^ 2 * c i ^ 2 := by
      simp only [c, ContinuousLinearMap.smul_comp, smul_apply, smul_eq_mul,
        ← Finset.mul_sum, mul_pow]
    simp_rw [hc_smul, tsum_mul_left]
    have hv_eq : ((t ^ 2 * ∑' i, c i ^ 2 : ℝ) : ℂ) = ((vVar : ℝ) : ℂ) * (t : ℂ) ^ 2 := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
      rfl
    congr 1
    simp only [hv_eq, Complex.ofReal_zero, mul_zero, zero_mul]
    ring
  have hmean_eq : (P.map Y)[L] = 0 := by
    have h1 : (P.map Y)[L] = ∫ x : ℝ, x ∂((P.map Y).map L) :=
      (integral_map (hL_meas L).aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [h1, hmap_eq, hlaw_eq, integral_id_gaussianReal]
  have hvar_eq : Var[L; P.map Y] = vVar := by
    rw [← variance_id_map (hL_meas L).aemeasurable, hmap_eq, hlaw_eq, variance_id_gaussianReal]
  rw [hmap_eq, hlaw_eq, hmean_eq, hvar_eq, Real.toNNReal_coe]

end GaussianSeries

private lemma continuous_rankOne (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Continuous (fun p : E × E ↦ rankOne ℂ p.1 p.2) :=
  IsBoundedBilinearMap.continuous (𝕜 := ℝ)
    { add_left := fun x₁ x₂ y ↦ by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        simp [rankOne_apply]
      smul_left := fun r x y ↦ by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        change rankOne ℂ (r • x) y z = (r • rankOne ℂ x y) z
        rw [rankOne_apply, smul_apply, rankOne_apply, smul_comm]
      add_right := fun x y₁ y₂ ↦ by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        simp [rankOne_apply]
      smul_right := fun r x y ↦ by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        change rankOne ℂ x (r • y) z = (r • rankOne ℂ x y) z
        rw [rankOne_apply, smul_apply, rankOne_apply, ← Complex.coe_smul, inner_smul_left,
          Complex.conj_ofReal, mul_smul, Complex.coe_smul]
      bound := ⟨1, zero_lt_one, fun x y ↦ by simp [norm_rankOne]⟩ }

private lemma aestronglyMeasurable_rankOne {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : Ω → E} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun ω ↦ rankOne ℂ (f ω) (g ω)) P := by
  have hcont : Continuous (Function.uncurry (fun x y : E ↦ rankOne ℂ x y)) :=
    continuous_rankOne E
  exact hcont.comp_aestronglyMeasurable₂ hf hg

section KernelRealization

universe u v w

variable {S : Type u} {H : Type v} {ι : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Gaussian Process Realization of an Operator-Valued Kernel** (Definition 2.5, Eq. (2.8)):
given a Hilbert basis `(b i)_{i : ι}` of the canonical factor space `KernelFactorSpace K`,
defines `W(s) = ∑' i, (V(s)^* (b i)) Z_i`. -/
@[nolint defsWithUnderscore]
def gaussianKernelProcess (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (s : S) :
    StdGaussianSpace ι → H :=
  gaussianSeries (fun i ↦ (factorOp K s).adjoint (b i))

/-- Definitional unfolding of `gaussianKernelProcess`. -/
theorem gaussianKernelProcess_def (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (s : S) :
    gaussianKernelProcess K b s = gaussianSeries (fun i ↦ (factorOp K s).adjoint (b i)) := by
  rfl

/-- Under the trace-class summability condition, `gaussianKernelProcess K b` is a genuine
`H`-valued Gaussian process (`ProbabilityTheory.IsGaussianProcess`). -/
theorem isGaussianProcess_gaussianKernelProcess
    [MeasurableSpace H] [BorelSpace H]
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K))
    (htr : ∀ s, Summable (fun i ↦ ‖(factorOp K s).adjoint (b i)‖ ^ 2)) :
    IsGaussianProcess (gaussianKernelProcess K b) (stdGaussianMeasure ι) :=
  isGaussianProcess_gaussianSeries _ htr

/-- `gaussianKernelProcess K b s` has zero Bochner expectation for every `s : S`. -/
@[simp]
theorem integral_gaussianKernelProcess_eq_zero
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K))
    (htr : ∀ s, Summable (fun i ↦ ‖(factorOp K s).adjoint (b i)‖ ^ 2)) (s : S) :
    ∫ ω, gaussianKernelProcess K b s ω ∂stdGaussianMeasure ι = 0 :=
  integral_gaussianSeries_eq_zero (htr s)

/-- **Covariance Identity** (Theorem 2.6, Eq. (2.9)):
`𝔼[⟪a, W(s)⟫_H * ⟪W(t), c⟫_H] = ⟪a, K(s, t) c⟫_H`. -/
theorem integral_inner_gaussianKernelProcess
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K))
    (htr : ∀ s, Summable (fun i ↦ ‖(factorOp K s).adjoint (b i)‖ ^ 2))
    (s t : S) (a c : H) :
    ∫ ω, ⟪a, gaussianKernelProcess K b s ω⟫_ℂ *
        ⟪gaussianKernelProcess K b t ω, c⟫_ℂ ∂stdGaussianMeasure ι =
      ⟪a, K s t c⟫_ℂ := by
  rw [gaussianKernelProcess, gaussianKernelProcess,
    integral_inner_gaussianSeries (htr s) (htr t) a c]
  have hterm (i : ι) :
      ⟪a, (factorOp K s).adjoint (b i)⟫_ℂ * ⟪(factorOp K t).adjoint (b i), c⟫_ℂ =
        ⟪factorOp K s a, b i⟫_ℂ * ⟪b i, factorOp K t c⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hterm]
  rw [b.tsum_inner_mul_inner (factorOp K s a) (factorOp K t c), inner_factorOp]

/-- **Rank-One Operator Integral Representation** (Theorem 2.3, Eq. (2.6)):
`∫_Ω |W(s)⟩⟨W(t)| dℙ = K(s, t)` as a Bochner integral in `H →L[ℂ] H`. -/
theorem integral_rankOne_gaussianKernelProcess
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K))
    (htr : ∀ s, Summable (fun i ↦ ‖(factorOp K s).adjoint (b i)‖ ^ 2))
    (s t : S) :
    ∫ ω, rankOne ℂ
        (gaussianKernelProcess K b s ω) (gaussianKernelProcess K b t ω)
        ∂stdGaussianMeasure ι =
      K s t := by
  let W := gaussianKernelProcess K b
  let φ : StdGaussianSpace ι → (H →L[ℂ] H) :=
    fun ω ↦ rankOne ℂ (W s ω) (W t ω)
  have hmem_s : MemLp (W s) 2 (stdGaussianMeasure ι) :=
    memLp_gaussianSeries (fun i ↦ (factorOp K s).adjoint (b i))
  have hmem_t : MemLp (W t) 2 (stdGaussianMeasure ι) :=
    memLp_gaussianSeries (fun i ↦ (factorOp K t).adjoint (b i))
  have hφ_int : Integrable φ (stdGaussianMeasure ι) := by
    have hmeas : AEStronglyMeasurable φ (stdGaussianMeasure ι) :=
      aestronglyMeasurable_rankOne hmem_s.aestronglyMeasurable hmem_t.aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ ‖W s ω‖ * ‖W t ω‖) (stdGaussianMeasure ι) :=
      hmem_s.norm.integrable_mul hmem_t.norm
    refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_rankOne]
  have hφc_int (c : H) : Integrable (fun ω ↦ φ ω c) (stdGaussianMeasure ι) :=
    (ContinuousLinearMap.apply ℂ H c).integrable_comp hφ_int
  refine ContinuousLinearMap.ext fun c ↦ ?_
  refine ext_inner_left ℂ fun a ↦ ?_
  have happ : (∫ ω, φ ω ∂stdGaussianMeasure ι) c = ∫ ω, φ ω c ∂stdGaussianMeasure ι :=
    ContinuousLinearMap.integral_apply hφ_int c
  rw [happ, ← integral_inner (hφc_int c)]
  have hpoint (ω : StdGaussianSpace ι) :
      ⟪a, φ ω c⟫_ℂ = ⟪a, W s ω⟫_ℂ * ⟪W t ω, c⟫_ℂ := by
    dsimp only [φ]
    rw [rankOne_apply, inner_smul_right, mul_comm]
  simp_rw [hpoint]
  exact integral_inner_gaussianKernelProcess K b htr s t a c

private lemma re_inner_mul_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) :
    (⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ).re = ‖⟪y, x⟫_ℂ‖ ^ 2 := by
  rw [← inner_conj_symm x y, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Parseval equivalence between trace-class diagonal `∑_j ⟪e_j, K(s, s) e_j⟫ < ∞` in `H` and
Hilbert-Schmidt square-summability `∑_i ‖V(s)^* b_i‖² < ∞` in `KernelFactorSpace K`. -/
theorem summable_adjoint_factorOp_of_traceClass {κ : Type*}
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (e : HilbertBasis κ ℂ H)
    (htr : ∀ s, Summable (fun j : κ ↦ (⟪e j, K s s (e j)⟫_ℂ).re))
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (s : S) :
    Summable (fun i : ι ↦ ‖(factorOp K s).adjoint (b i)‖ ^ 2) := by
  have hnorm_i (i : ι) :
      ‖(factorOp K s).adjoint (b i)‖ ^ 2 =
        ∑' j : κ, ‖⟪b i, factorOp K s (e j)⟫_ℂ‖ ^ 2 := by
    have hparseval := e.tsum_inner_mul_inner
      ((factorOp K s).adjoint (b i)) ((factorOp K s).adjoint (b i))
    have hparseval' :
        ∑' j : κ, ⟪(factorOp K s).adjoint (b i), e j⟫_ℂ * ⟪e j, (factorOp K s).adjoint (b i)⟫_ℂ =
          ((‖(factorOp K s).adjoint (b i)‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using hparseval
    have hre :
        (∑' j : κ, ⟪(factorOp K s).adjoint (b i), e j⟫_ℂ *
          ⟪e j, (factorOp K s).adjoint (b i)⟫_ℂ).re =
        ‖(factorOp K s).adjoint (b i)‖ ^ 2 :=
      congrArg Complex.re hparseval'
    rw [← hre, Complex.re_tsum (e.summable_inner_mul_inner _ _)]
    refine tsum_congr fun j ↦ ?_
    rw [re_inner_mul_inner_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have hnorm_j (j : κ) :
      ∑' i : ι, ‖⟪b i, factorOp K s (e j)⟫_ℂ‖ ^ 2 =
        (⟪e j, K s s (e j)⟫_ℂ).re := by
    have hparseval := b.tsum_inner_mul_inner (factorOp K s (e j)) (factorOp K s (e j))
    rw [inner_factorOp] at hparseval
    have hre := congrArg Complex.re hparseval
    rw [← hre, Complex.re_tsum (b.summable_inner_mul_inner _ _)]
    refine tsum_congr fun i ↦ ?_
    exact (re_inner_mul_inner_symm _ _).symm
  have henn :
      (∑' i : ι, ENNReal.ofReal (‖(factorOp K s).adjoint (b i)‖ ^ 2)) ≠ ⊤ := by
    have hstep1 :
        (∑' i : ι, ENNReal.ofReal (‖(factorOp K s).adjoint (b i)‖ ^ 2)) =
          ∑' i : ι, ∑' j : κ, ENNReal.ofReal (‖⟪b i, factorOp K s (e j)⟫_ℂ‖ ^ 2) := by
      refine tsum_congr fun i ↦ ?_
      rw [hnorm_i i, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      have hre_j := Complex.reCLM.summable (e.summable_inner_mul_inner
        ((factorOp K s).adjoint (b i)) ((factorOp K s).adjoint (b i)))
      refine hre_j.congr fun j ↦ ?_
      simp only [Complex.reCLM_apply]
      rw [re_inner_mul_inner_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    have hstep2 :
        (∑' j : κ, ∑' i : ι, ENNReal.ofReal (‖⟪b i, factorOp K s (e j)⟫_ℂ‖ ^ 2)) =
          ∑' j : κ, ENNReal.ofReal ((⟪e j, K s s (e j)⟫_ℂ).re) := by
      refine tsum_congr fun j ↦ ?_
      rw [← hnorm_j j, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      have hre_i := Complex.reCLM.summable
        (b.summable_inner_mul_inner (factorOp K s (e j)) (factorOp K s (e j)))
      refine hre_i.congr fun i ↦ ?_
      simp only [Complex.reCLM_apply]
      exact re_inner_mul_inner_symm _ _
    rw [hstep1, tsum_comm, hstep2]
    exact (htr s).tsum_ofReal_ne_top
  have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp henn
  refine (NNReal.summable_coe.mpr hnn).congr fun i ↦ ?_
  exact Real.coe_toNNReal _ (sq_nonneg _)

/-- **Existence of Gaussian Process Realization for Trace-Class Kernels** (Theorem 2.3):
if `K : S → S → (H →L[ℂ] H)` is positive definite and `K(s, s)` is trace-class with respect to
some Hilbert basis of `H`, there exists a canonical `H`-valued Gaussian process realizing `K`. -/
theorem exists_gaussianKernelProcess_of_traceClass {κ : Type*}
    [MeasurableSpace H] [BorelSpace H]
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (e : HilbertBasis κ ℂ H)
    (htr : ∀ s, Summable (fun j : κ ↦ (⟪e j, K s s (e j)⟫_ℂ).re)) :
    ∃ (ι : Type (max u v)) (b : HilbertBasis ι ℂ (KernelFactorSpace K)),
      IsGaussianProcess (gaussianKernelProcess K b) (stdGaussianMeasure ι) ∧
        (∀ s, ∫ ω, gaussianKernelProcess K b s ω ∂stdGaussianMeasure ι = 0) ∧
        (∀ s t, ∫ ω, rankOne ℂ
            (gaussianKernelProcess K b s ω) (gaussianKernelProcess K b t ω)
            ∂stdGaussianMeasure ι = K s t) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (KernelFactorSpace K)
  have hsum : ∀ s, Summable (fun i : w ↦ ‖(factorOp K s).adjoint (b i)‖ ^ 2) :=
    summable_adjoint_factorOp_of_traceClass K e htr b
  exact ⟨w, b,
    isGaussianProcess_gaussianKernelProcess K b hsum,
    integral_gaussianKernelProcess_eq_zero K b hsum,
    integral_rankOne_gaussianKernelProcess K b hsum⟩

/-- **Unconditional Existence in Finite Dimensions** (Theorem 2.3): when `H` is
finite-dimensional over `ℂ`, every operator-valued positive definite kernel `K` is realized by an
`H`-valued zero-mean Gaussian process. -/
theorem exists_gaussianKernelProcess_of_finiteDimensional [FiniteDimensional ℂ H]
    [MeasurableSpace H] [BorelSpace H]
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)] :
    ∃ (ι : Type (max u v)) (b : HilbertBasis ι ℂ (KernelFactorSpace K)),
      IsGaussianProcess (gaussianKernelProcess K b) (stdGaussianMeasure ι) ∧
        (∀ s, ∫ ω, gaussianKernelProcess K b s ω ∂stdGaussianMeasure ι = 0) ∧
        (∀ s t, ∫ ω, rankOne ℂ
            (gaussianKernelProcess K b s ω) (gaussianKernelProcess K b t ω)
            ∂stdGaussianMeasure ι = K s t) :=
  exists_gaussianKernelProcess_of_traceClass K (stdOrthonormalBasis ℂ H).toHilbertBasis
    (fun _ ↦ Summable.of_finite)

/-- **Converse of Theorem 2.3**: for any probability space `(Ω, P)` and any square-integrable
`H`-valued process `W : S → Ω → H`, its rank-one covariance kernel
`K(s, t) = ∫ ω, |W(s)(ω)⟩⟨W(t)(ω)| ∂P` is an operator-valued positive definite kernel. -/
theorem isOpPosDefKernel_of_gaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (W : S → Ω → H) (hW : ∀ s, MemLp (W s) 2 P) :
    IsOpPosDefKernel (fun s t ↦ ∫ ω, rankOne ℂ (W s ω) (W t ω) ∂P) := by
  let K : S → S → (H →L[ℂ] H) :=
    fun s t ↦ ∫ ω, rankOne ℂ (W s ω) (W t ω) ∂P
  have hφ_int (s t : S) :
      Integrable (fun ω ↦ rankOne ℂ (W s ω) (W t ω)) P := by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ rankOne ℂ (W s ω) (W t ω)) P :=
      aestronglyMeasurable_rankOne (hW s).aestronglyMeasurable (hW t).aestronglyMeasurable
    refine Integrable.mono' ((hW s).norm.integrable_mul (hW t).norm) hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_rankOne]
    rfl
  have hφb_int (s t : S) (b : H) : Integrable (fun ω ↦ (rankOne ℂ (W s ω) (W t ω)) b) P :=
    (ContinuousLinearMap.apply ℂ H b).integrable_comp (hφ_int s t)
  have hinner_K (s t : S) (a b : H) :
      ⟪a, K s t b⟫_ℂ = ∫ ω, ⟪a, W s ω⟫_ℂ * ⟪W t ω, b⟫_ℂ ∂P := by
    have happ : (∫ ω, rankOne ℂ (W s ω) (W t ω) ∂P) b =
        ∫ ω, (rankOne ℂ (W s ω) (W t ω)) b ∂P :=
      ContinuousLinearMap.integral_apply (hφ_int s t) b
    dsimp only [K]
    rw [happ, ← integral_inner (hφb_int s t b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [rankOne_apply, inner_smul_right, mul_comm]
  change IsOpPosDefKernel K
  refine (isOpPosDefKernel_iff _).mpr ⟨fun s t ↦ ?_, fun n s a ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun b ↦ ?_
    refine ext_inner_left ℂ fun a ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hinner_K s t b a,
      hinner_K t s a b, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [inner_conj_symm, mul_comm]
  · have hpair_int (i j : Fin n) :
        Integrable (fun ω ↦ ⟪a i, W (s i) ω⟫_ℂ * ⟪W (s j) ω, a j⟫_ℂ) P := by
      have hconj_meas : AEStronglyMeasurable (fun ω ↦ ⟪W (s j) ω, a j⟫_ℂ) P := by
        have hceq :
            (fun ω ↦ ⟪W (s j) ω, a j⟫_ℂ) =
              fun ω ↦ starRingEnd ℂ ((innerSL ℂ (a j)) (W (s j) ω)) := by
          ext ω; simp [inner_conj_symm]
        rw [hceq]
        exact Complex.continuous_conj.comp_aestronglyMeasurable
          ((innerSL ℂ (a j)).continuous.comp_aestronglyMeasurable
            (hW (s j)).aestronglyMeasurable)
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ ⟪a i, W (s i) ω⟫_ℂ * ⟪W (s j) ω, a j⟫_ℂ) P :=
        ((innerSL ℂ (a i)).continuous.comp_aestronglyMeasurable
          (hW (s i)).aestronglyMeasurable).mul hconj_meas
      have hdom : Integrable (fun ω ↦ (‖a i‖ * ‖a j‖) * (‖W (s i) ω‖ * ‖W (s j) ω‖)) P :=
        ((hW (s i)).norm.integrable_mul (hW (s j)).norm).const_mul (‖a i‖ * ‖a j‖)
      refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      calc ‖⟪a i, W (s i) ω⟫_ℂ‖ * ‖⟪W (s j) ω, a j⟫_ℂ‖
          ≤ (‖a i‖ * ‖W (s i) ω‖) * (‖W (s j) ω‖ * ‖a j‖) :=
            mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
              (norm_nonneg _) (by positivity)
        _ = (‖a i‖ * ‖a j‖) * (‖W (s i) ω‖ * ‖W (s j) ω‖) := by ring
    simp_rw [hinner_K]
    have hinner_sum (i : Fin n) :
        (∑ j : Fin n, ∫ ω, ⟪a i, W (s i) ω⟫_ℂ * ⟪W (s j) ω, a j⟫_ℂ ∂P) =
          ∫ ω, ∑ j : Fin n, ⟪a i, W (s i) ω⟫_ℂ * ⟪W (s j) ω, a j⟫_ℂ ∂P :=
      (integral_finset_sum' Finset.univ fun j _ ↦ hpair_int i j).symm
    simp_rw [hinner_sum]
    rw [← integral_finset_sum' Finset.univ fun i _ ↦
      integrable_finset_sum' Finset.univ fun j _ ↦ hpair_int i j]
    have hnonneg (ω : Ω) :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, W (s i) ω⟫_ℂ * ⟪W (s j) ω, a j⟫_ℂ) =
          (‖∑ j : Fin n, ⟪W (s j) ω, a j⟫_ℂ‖ ^ 2 : ℝ) := by
      have hprod :
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, W (s i) ω⟫_ℂ * ⟪W (s j) ω, a j⟫_ℂ) =
            (∑ i : Fin n, ⟪a i, W (s i) ω⟫_ℂ) * (∑ j : Fin n, ⟪W (s j) ω, a j⟫_ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hprod]
      have hconj :
          (∑ i : Fin n, ⟪a i, W (s i) ω⟫_ℂ) =
            conj (∑ j : Fin n, ⟪W (s j) ω, a j⟫_ℂ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_conj_symm]
      rw [hconj, Complex.conj_mul']
      push_cast
      rfl
    simp_rw [hnonneg]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun _ ↦ sq_nonneg _

end KernelRealization

section CylindricalRealization

universe u v w

variable {S : Type u} {H : Type v} {ι : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unconditional Cylindrical Gaussian Process Realization**: for an arbitrary complex Hilbert
space `H` (without separability, measurable structure on `H`, or trace-class hypotheses), defines
the scalar-valued Gaussian process `(s, a) ↦ ⟪a, W(s)⟫ = ∑' i, ⟪a, V(s)^* b_i⟫ Z_i` on `S × H`. -/
@[nolint defsWithUnderscore]
def cylindricalGaussianKernelProcess (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (p : S × H) :
    StdGaussianSpace ι → ℂ :=
  gaussianSeries (fun i ↦ ⟪p.2, (factorOp K p.1).adjoint (b i)⟫_ℂ)

/-- Square-summability of the cylindrical Fourier coefficients `i ↦ ⟪a, V(s)^* b_i⟫`. -/
theorem summable_cylindrical_coeff (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (s : S) (a : H) :
    Summable (fun i : ι ↦ ‖⟪a, (factorOp K s).adjoint (b i)⟫_ℂ‖ ^ 2) := by
  have hsum := Complex.reCLM.summable
    (b.summable_inner_mul_inner (factorOp K s a) (factorOp K s a))
  refine hsum.congr fun i ↦ ?_
  simp only [Complex.reCLM_apply]
  rw [re_inner_mul_inner_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]

/-- `cylindricalGaussianKernelProcess K b` is unconditionally a `ℂ`-valued Gaussian process
indexed by `S × H` for any complex Hilbert space `H`. -/
theorem isGaussianProcess_cylindricalGaussianKernelProcess
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) :
    IsGaussianProcess (cylindricalGaussianKernelProcess K b) (stdGaussianMeasure ι) :=
  isGaussianProcess_gaussianSeries _ fun p ↦ summable_cylindrical_coeff K b p.1 p.2

/-- `cylindricalGaussianKernelProcess K b (s, a)` has zero expectation for every `(s, a) : S × H`.
-/
@[simp]
theorem integral_cylindricalGaussianKernelProcess_eq_zero
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (s : S) (a : H) :
    ∫ ω, cylindricalGaussianKernelProcess K b (s, a) ω ∂stdGaussianMeasure ι = 0 :=
  integral_gaussianSeries_eq_zero (summable_cylindrical_coeff K b s a)

/-- **Cylindrical Covariance Identity** (Eq. (2.9) without trace-class assumptions):
`𝔼[⟪a, W(s)⟫ * conj ⟪c, W(t)⟫] = ⟪a, K(s, t) c⟫_H` for all `s, t : S` and `a, c : H`. -/
theorem integral_cylindricalGaussianKernelProcess_covariance
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (b : HilbertBasis ι ℂ (KernelFactorSpace K)) (s t : S) (a c : H) :
    ∫ ω, cylindricalGaussianKernelProcess K b (s, a) ω *
        conj (cylindricalGaussianKernelProcess K b (t, c) ω) ∂stdGaussianMeasure ι =
      ⟪a, K s t c⟫_ℂ := by
  have h1 :
      (fun ω ↦ cylindricalGaussianKernelProcess K b (s, a) ω *
        conj (cylindricalGaussianKernelProcess K b (t, c) ω)) =
      fun ω ↦ ⟪(1 : ℂ), cylindricalGaussianKernelProcess K b (s, a) ω⟫_ℂ *
        ⟪cylindricalGaussianKernelProcess K b (t, c) ω, (1 : ℂ)⟫_ℂ := by
    ext ω
    simp [RCLike.inner_apply, mul_comm]
  rw [h1, cylindricalGaussianKernelProcess, cylindricalGaussianKernelProcess,
    integral_inner_gaussianSeries (summable_cylindrical_coeff K b s a)
      (summable_cylindrical_coeff K b t c) (1 : ℂ) (1 : ℂ)]
  have hterm (i : ι) :
      ⟪(1 : ℂ), ⟪a, (factorOp K s).adjoint (b i)⟫_ℂ⟫_ℂ *
          ⟪⟪c, (factorOp K t).adjoint (b i)⟫_ℂ, (1 : ℂ)⟫_ℂ =
        ⟪factorOp K s a, b i⟫_ℂ * ⟪b i, factorOp K t c⟫_ℂ := by
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one]
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  simp_rw [hterm]
  rw [b.tsum_inner_mul_inner (factorOp K s a) (factorOp K t c), inner_factorOp]

/-- **Unconditional Existence of Cylindrical Gaussian Realization**: every operator-valued
positive definite kernel `K : S → S → (H →L[ℂ] H)` on an arbitrary complex Hilbert space `H`
admits a canonical cylindrical Gaussian process realization on `S × H`. -/
theorem exists_cylindricalGaussianKernelProcess
    (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)] :
    ∃ (ι : Type (max u v)) (b : HilbertBasis ι ℂ (KernelFactorSpace K)),
      IsGaussianProcess (cylindricalGaussianKernelProcess K b) (stdGaussianMeasure ι) ∧
        (∀ s a, ∫ ω, cylindricalGaussianKernelProcess K b (s, a) ω ∂stdGaussianMeasure ι = 0) ∧
        (∀ s t a c, ∫ ω, cylindricalGaussianKernelProcess K b (s, a) ω *
            conj (cylindricalGaussianKernelProcess K b (t, c) ω) ∂stdGaussianMeasure ι =
          ⟪a, K s t c⟫_ℂ) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (KernelFactorSpace K)
  exact ⟨w, b,
    isGaussianProcess_cylindricalGaussianKernelProcess K b,
    integral_cylindricalGaussianKernelProcess_eq_zero K b,
    integral_cylindricalGaussianKernelProcess_covariance K b⟩

end CylindricalRealization

end Papers.arxiv_2405_09315
