module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lamperski, Siddharth Salapaka,
   "Function Gradient Approximation with Random Shallow ReLU Networks with Control
   Applications", arXiv:2410.05071 (v1), https://arxiv.org/abs/2410.05071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Papers.arxiv_2410_05071.FunctionApproximation
public import Papers.arxiv_2410_05071.GradientApproximation
public import Papers.arxiv_2410_05071.IntegralRepresentation

/-!
# Main Approximation Theorem and Concrete Gaussian Witness (`arXiv:2410.05071v1`)

Formalizes the paper-binder forms of **Lemma 2** (`\label{lem:importance}`, Section II-B,
lines 358–377) and **Lemma 3** (`\label{lem:gradApprox}`, Section II-C, lines 460–478), the full
proof of **Theorem 1** (`\label{thm:main}`, Section II-B lines 267–309 and Subsection II-D
`\label{ss:pf}` lines 626–639), and a concrete intended-domain joint non-vacuity witness on the
standard Gaussian $f(x) = e^{-\pi \|x\|_2^2}$:

1. **Direct 1-to-1 Paper-Binder Forms of Lemma 2 and Lemma 3** (`lemma_importance`,
   `lemma_importance_lInfNormOnBall`, `lemma_gradApprox`, `lemma_gradApprox_frechet`): combines
   `isIntegralRepresentation_of_smoothness` from `IntegralRepresentation.lean` with
   `lemma_importance_of_rep` from `FunctionApproximation.lean` and
   `lemma3_importanceSamplingGrad_approx` / `lemma3_gradient_importanceSamplingNet_approx` from
   `GradientApproximation.lean`.
2. **Constant Comparison, Coefficient Bounds, and Theorem 1** (`gradL2Bound_half_le_zeta`,
   `abs_importanceCoeffs_le`, `lemma2ErrorBound_half_le_eq2a`, `theorem_main`): proves the
   comparison between the Lemma 3 $(2, L_\infty(\mathcal{B}))$ bound at $\delta / 2$ and the
   Theorem 1 $(\zeta_0, \zeta_1)$ bound, the output weight bound
   $|c_i| \le \frac{8\pi^2\rho}{m P_{\min}}$, and the union-bound proof of **Theorem 1**
   (`\label{thm:main}`, Equations (2a)–(2b)).
3. **Concrete Intended-Domain Gaussian Non-Vacuity Witness** (`gaussianWitnessFun`,
   `fourierTransform_gaussianWitnessFun`, `satisfiesSmoothnessAssumption_gaussianWitnessFun`,
   `exists_gaussian_main_theorem_witness`): proves that $f(x) = e^{-\pi \|x\|_2^2}$ is
   non-constant, strictly positive, continuous, integrable, and self-dual under the Fourier
   transform (`fourier_gaussian_innerProductSpace'`), satisfies Assumption 1 for all $k \ge n + 3$
   with $\rho = 1 + k!$, and jointly instantiates **Theorem 1** with the uniform sampling density
   on $\mathbb{S}^1 \times [-1, 1] \subset \mathbb{R}^2 \times \mathbb{R}$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace FourierTransform Gradient Topology

namespace Papers.arxiv_2410_05071

/-! ### 1. Direct 1-to-1 Paper-Binder Forms of Lemma 2 and Lemma 3 -/

/-- **Lemma 2** (`\label{lem:importance}`, Section II-B, lines 358–377): Under Assumption 1
(`SatisfiesSmoothnessAssumption f k ρ`) and Assumption 2
(`SatisfiesPositiveDensityAssumption R P Pmin`) with $n \ge 1$, for all $m \ge 1$ and
$\delta \in (0, 1)$, the importance sampling estimator $\mathbf{f}_I$ built from the Lemma 1
integral representation `(integralVecA f R, integralScalarB f R, integralKernelG f)` satisfies
$$
  \|\mathbf{f}_I - f\|_{L_\infty(\mathcal{B})} = \sup_{x \in \mathcal{B}} |\mathbf{f}_I(x) - f(x)|
  \le \frac{1}{\sqrt{m}}\left(1 + \kappa_1 \sqrt{\log(\delta^{-1})} +
    \kappa_2 \sqrt{\log(2(1 + 2RL\sqrt{m}))}\right)
$$
with probability at least $1 - \delta$ over i.i.d. samples $\theta \sim P^{\otimes m}$. -/
theorem lemma_importance {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hf : SatisfiesSmoothnessAssumption f k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ : Fin m → SampleParam n |
        lInfNormOnBall R (fun x ↦ importanceSamplingNet (integralVecA f R) (integralScalarB f R)
            (integralKernelG f) P θ x - f x) ≤
          (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) +
              kappa2Const n R ρ Pmin *
                Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) ∧
        sSup ((fun x ↦ |importanceSamplingNet (integralVecA f R) (integralScalarB f R)
            (integralKernelG f) P θ x - f x|) '' closedBallR n R) ≤
          (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) +
              kappa2Const n R ρ Pmin *
                Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))))} :=
  lemma_importance_of_rep hn hm hf.2.1 (isIntegralRepresentation_of_smoothness hn hP.1 hf) hP hδ

/-- Direct $L_\infty(\mathcal{B})$ projection of **Lemma 2** (`\label{lem:importance}`,
Section II-B, lines 358–377). -/
theorem lemma_importance_lInfNormOnBall {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hf : SatisfiesSmoothnessAssumption f k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ : Fin m → SampleParam n |
        lInfNormOnBall R (fun x ↦ importanceSamplingNet (integralVecA f R) (integralScalarB f R)
            (integralKernelG f) P θ x - f x) ≤
          (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) +
              kappa2Const n R ρ Pmin *
                Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))))} :=
  lemma_importance_lInfNormOnBall_of_rep hn hm hf.2.1
    (isIntegralRepresentation_of_smoothness hn hP.1 hf) hP hδ

/-- **Lemma 3** (`\label{lem:gradApprox}`, Section II-C, lines 460–478, formal gradient form):
Under Assumption 1 (`SatisfiesSmoothnessAssumption f k ρ`) and Assumption 2
(`SatisfiesPositiveDensityAssumption R P Pmin`) with $n \ge 1$, for all $m \ge n + 1$ and
$\delta \in (0, 1)$, the formal gradient
`importanceSamplingGrad (integralVecA f R) (integralKernelG f) P θ` satisfies both the
$(\infty, L_\infty(\mathcal{B}))$ and $(2, L_\infty(\mathcal{B}))$ gradient approximation bounds
with probability at least $1 - \delta$ over i.i.d. samples $\theta \sim P^{\otimes m}$. -/
theorem lemma_gradApprox {n m k : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hf : SatisfiesSmoothnessAssumption f k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ : Fin m → SampleParam n |
        vecLInfLInfNormOnBall R
          (fun x ↦ importanceSamplingGrad (integralVecA f R) (integralKernelG f) P θ x - ∇ f x) ≤
          gradLInfBound n m ρ Pmin δ ∧
        vecL2LInfNormOnBall R
          (fun x ↦ importanceSamplingGrad (integralVecA f R) (integralKernelG f) P θ x - ∇ f x) ≤
          gradL2Bound n m ρ Pmin δ} :=
  lemma3_importanceSamplingGrad_approx hn hm hf.2.1.le
    (isIntegralRepresentation_of_smoothness hn hP.1 hf) hP hδ

/-- **Lemma 3** (`\label{lem:gradApprox}`, Section II-C, lines 460–478, Fréchet gradient form):
Under Assumption 1 (`SatisfiesSmoothnessAssumption f k ρ`) and Assumption 2
(`SatisfiesPositiveDensityAssumption R P Pmin`) with $n \ge 1$, for all $m \ge n + 1$ and
$\delta \in (0, 1)$, the Fréchet gradient
$\nabla (\mathrm{importanceSamplingNet}\,(\mathrm{integralVecA}\,f\,R)\,
(\mathrm{integralScalarB}\,f\,R)\,(\mathrm{integralKernelG}\,f)\,P\,\theta)$ satisfies both the
$(\infty, L_\infty(\mathcal{B}))$ and $(2, L_\infty(\mathcal{B}))$ gradient approximation bounds
with probability at least $1 - \delta$ over i.i.d. samples $\theta \sim P^{\otimes m}$. -/
theorem lemma_gradApprox_frechet {n m k : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hf : SatisfiesSmoothnessAssumption f k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ : Fin m → SampleParam n |
        vecLInfLInfNormOnBall R
          (fun x ↦ ∇ (importanceSamplingNet (integralVecA f R) (integralScalarB f R)
            (integralKernelG f) P θ) x - ∇ f x) ≤ gradLInfBound n m ρ Pmin δ ∧
        vecL2LInfNormOnBall R
          (fun x ↦ ∇ (importanceSamplingNet (integralVecA f R) (integralScalarB f R)
            (integralKernelG f) P θ) x - ∇ f x) ≤ gradL2Bound n m ρ Pmin δ} :=
  lemma3_gradient_importanceSamplingNet_approx hn hm hf.2.1.le
    (isIntegralRepresentation_of_smoothness hn hP.1 hf) hP hδ

/-! ### 2. Constant Comparisons, Coefficient Bounds, and Proof of Theorem 1 -/

private lemma pos_of_sampleParam {n : ℕ} (p : SampleParam n) : 0 < n := by
  by_contra! hn
  obtain rfl : n = 0 := Nat.le_zero.mp hn
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_coe_unitSphere p.1
  have h0 : (p.1 : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
  simp [h0] at h1

/-- Comparison between the Lemma 3 $(2, L_\infty(\mathcal{B}))$ gradient bound evaluated at
$\delta / 2$ and the $(\zeta_0, \zeta_1)$ gradient bound in Equation (2b) of Theorem 1
(lines 287–290, 299–300, and 636): since $\sqrt{n}\sqrt{n+1} \le n + 1$ and
$\sqrt{n}\cdot \frac{8\pi^2\rho}{P_{\min}}\sqrt{2\log(n/(\delta/2))} =
\zeta_1 \sqrt{\log(2n/\delta)}$, `gradL2Bound n m ρ Pmin (δ / 2)` is bounded above by the right-hand
side of Equation (2b). -/
theorem gradL2Bound_half_le_zeta {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {ρ Pmin δ : ℝ} (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) (hδ : 0 < δ) :
    gradL2Bound n m ρ Pmin (δ / 2) ≤
      (1 / Real.sqrt (m : ℝ)) * (zeta0Const n ρ Pmin * Real.sqrt (Real.log ((m : ℝ) + 1)) +
          zeta1Const n ρ Pmin * Real.sqrt (Real.log (2 * (n : ℝ) / δ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ_pos : 0 < 2 * (n : ℝ) / δ := by positivity
  have hn1_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
  have hsqrt_n_le : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    calc Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1)
      _ ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      _ = (n : ℝ) + 1 := Real.mul_self_sqrt hn1_nonneg
  have hsqrt_n1_log : Real.sqrt (((n : ℝ) + 1) * Real.log ((m : ℝ) + 1)) =
      Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((m : ℝ) + 1)) := Real.sqrt_mul hn1_nonneg _
  have hdiv_half : (n : ℝ) / (δ / 2) = 2 * (n : ℝ) / δ := by ring
  have hsqrt_two_log : Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ)) =
      Real.sqrt (2 * (n : ℝ)) * Real.sqrt (Real.log (2 * (n : ℝ) / δ)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two (n : ℝ)]; ring
  rw [gradL2Bound_def, zeta0Const_def, zeta1Const_def, hsqrt_n1_log, hdiv_half]
  have hfactor_nonneg : 0 ≤ (1 / Real.sqrt (m : ℝ)) * (8 * Real.pi ^ 2 * ρ / Pmin) *
      (8 * Real.sqrt (Real.log ((m : ℝ) + 1))) := by positivity
  have hrew : (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) * (8 * Real.pi ^ 2 * ρ / Pmin) *
        (8 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((m : ℝ) + 1))) +
          Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))) =
      ((1 / Real.sqrt (m : ℝ)) * (8 * Real.pi ^ 2 * ρ / Pmin) *
        (8 * Real.sqrt (Real.log ((m : ℝ) + 1)))) *
        (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1)) +
      (1 / Real.sqrt (m : ℝ)) * (8 * Real.pi ^ 2 * ρ / Pmin) *
        (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))) := by ring
  rw [hrew, hsqrt_two_log]
  have hterm1 := mul_le_mul_of_nonneg_left hsqrt_n_le hfactor_nonneg
  exact (add_le_add hterm1 le_rfl).trans_eq (by ring)

/-- Output weight magnitude bound $|c_i| \le \frac{8\pi^2\rho}{m P_{\min}}$ for the importance
sampling coefficients $c_i = \frac{g(\alpha_i, t_i)}{m P(\alpha_i, t_i)}$ when
$t_i \in [-R, R]$ (Theorem 1, line 306, and Subsection II-D, lines 629–634). -/
theorem abs_importanceCoeffs_le {n m k : ℕ} (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hf : SatisfiesSmoothnessAssumption f k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {θ : Fin m → SampleParam n} (hθ : ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R) (i : Fin m) :
    |importanceCoeffs (integralKernelG f) P θ i| ≤ 8 * Real.pi ^ 2 * ρ / ((m : ℝ) * Pmin) := by
  have hn : 0 < n := pos_of_sampleParam (θ i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hPmin_pos : 0 < Pmin := hP.2.1
  have hPi_ge : Pmin ≤ P (θ i) := hP.2.2.2.1 (θ i) (hθ i)
  have hPi_pos : 0 < P (θ i) := hPmin_pos.trans_le hPi_ge
  rw [importanceCoeffs_apply, abs_div, abs_of_pos (mul_pos hm_pos hPi_pos)]
  exact div_le_div₀ (by have := hf.2.1; positivity) (abs_integralKernelG_le hn hf (θ i))
    (mul_pos hm_pos hPmin_pos) (mul_le_mul_of_nonneg_left hPi_ge hm_pos.le)

/-- Comparison between the sharp Lemma 2 function approximation bound at $\delta / 2$ (with
$1 / \sqrt{m}$ multiplying the entire parenthesis, line 365 & line 632) and the literal display
Equation (2a) of Theorem 1 (`\label{eq:fApprox}`, lines 283–285): since $m \ge 1$ implies
$1 / \sqrt{m} \le 1$ and $\kappa_2 \sqrt{\log(2(1 + 2RL\sqrt{m}))} \ge 0$, the sharp bound implies
display Equation (2a). -/
theorem lemma2ErrorBound_half_le_eq2a {n m : ℕ} (hm : 0 < m)
    {R ρ Pmin δ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) :
    (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (2 / δ)) +
          kappa2Const n R ρ Pmin *
            Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) ≤
      (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (2 / δ))) +
        kappa2Const n R ρ Pmin *
          Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))) := by
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hinv_le_one : 1 / Real.sqrt (m : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by simpa using Real.sqrt_le_sqrt hm_ge_one) (Real.sqrt_nonneg _)
  have hL_nonneg : 0 ≤ lipConst n ρ Pmin := lipConst_nonneg n hρ hPmin
  have hβ_nonneg : 0 ≤ betaConst n R ρ Pmin := betaConst_nonneg n hR hρ hPmin
  have hκ2_nonneg : 0 ≤ kappa2Const n R ρ Pmin *
      Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))) := by
    rw [kappa2Const_def]; positivity
  have hmul := mul_le_mul_of_nonneg_right hinv_le_one hκ2_nonneg
  linarith

/-- The $(2, L_\infty(\mathcal{B}))$-norm of $\nabla (\mathrm{shallowReluNet}\,a\,b\,c\,\theta) -
\nabla f$ agrees with that of $\mathrm{shallowReluGrad}\,a\,c\,\theta - \nabla f$. -/
theorem vecL2LInfNormOnBall_gradient_shallowReluNet_sub {n m : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) :
    vecL2LInfNormOnBall R (fun x ↦ ∇ (shallowReluNet a b c θ) x - ∇ f x) =
      vecL2LInfNormOnBall R (fun x ↦ shallowReluGrad a c θ x - ∇ f x) := by
  rw [vecL2LInfNormOnBall_def, vecL2LInfNormOnBall_def]; congr 1
  refine eLpNormEssSup_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_gradient_shallowReluNet_eq a b c θ)] with x hx
  rw [hx]

/-- **Theorem 1** (`\label{thm:main}`, Section II-B lines 267–309, proved in Subsection II-D
`\label{ss:pf}` lines 626–639):
Let Assumption 1 (`SatisfiesSmoothnessAssumption f k ρ`) and Assumption 2
(`SatisfiesPositiveDensityAssumption R P Pmin`) hold with $n \ge 1$. Then there exist a vector
$a \in \mathbb{R}^n$ and a scalar $b \in \mathbb{R}$ satisfying
$\|a\|_2 \le 4\pi A_{n-1}\rho$ (line 304) and $|b| \le (2 + 4\pi R)A_{n-1}\rho$ (line 305) such
that for all $m \ge n + 1$ and all $\delta \in (0, 1)$, with probability at least $1 - \delta$ over
i.i.d. samples $\theta = ((\alpha_1, t_1), \dots, (\alpha_m, t_m)) \sim P^{\otimes m}$, there exist
coefficients $c_1, \dots, c_m \in \mathbb{R}$ such that the shallow ReLU network
$\mathbf{f}_N(x) = a^\top x + b + \sum_{i=1}^m c_i \sigma(\alpha_i^\top x - t_i)$ simultaneously
satisfies:
- the coefficient bound $|c_i| \le \frac{8\pi^2\rho}{m P_{\min}}$ for all $i$ (line 306),
- the sharp function approximation bound (Lemma 2 at $\delta / 2$, line 632) in both
  $\|\cdot\|_{L_\infty(\mathcal{B})}$ and pointwise $\sup_{x \in \mathcal{B}}$,
- the literal display Equation (2a) (`\label{eq:fApprox}`, lines 283–285), and
- the gradient approximation bound Equation (2b) (`\label{eq:gradApprox}`, lines 287–290) for both
  the formal gradient `shallowReluGrad a c θ` and the Fréchet gradient
  `∇ (shallowReluNet a b c θ)`. -/
theorem theorem_main {n k : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hf : SatisfiesSmoothnessAssumption f k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) :
    ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      ‖a‖ ≤ 4 * Real.pi * sphereArea n * ρ ∧
      |b| ≤ (2 + 4 * Real.pi * R) * sphereArea n * ρ ∧
      ∀ ⦃m : ℕ⦄, n + 1 ≤ m → ∀ ⦃δ : ℝ⦄, δ ∈ Set.Ioo (0 : ℝ) 1 →
        1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
          {θ : Fin m → SampleParam n | ∃ c : Fin m → ℝ,
            (∀ i : Fin m, |c i| ≤ 8 * Real.pi ^ 2 * ρ / ((m : ℝ) * Pmin)) ∧
            lInfNormOnBall R (fun x ↦ shallowReluNet a b c θ x - f x) ≤
              (1 / Real.sqrt (m : ℝ)) *
                (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (2 / δ)) +
                  kappa2Const n R ρ Pmin *
                    Real.sqrt
                      (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) ∧
            sSup ((fun x ↦ |shallowReluNet a b c θ x - f x|) '' closedBallR n R) ≤
              (1 / Real.sqrt (m : ℝ)) *
                (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (2 / δ)) +
                  kappa2Const n R ρ Pmin *
                    Real.sqrt
                      (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) ∧
            lInfNormOnBall R (fun x ↦ shallowReluNet a b c θ x - f x) ≤
              (1 / Real.sqrt (m : ℝ)) *
                (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (2 / δ))) +
                kappa2Const n R ρ Pmin *
                  Real.sqrt
                    (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))) ∧
            vecL2LInfNormOnBall R (fun x ↦ shallowReluGrad a c θ x - ∇ f x) ≤
              (1 / Real.sqrt (m : ℝ)) *
                (zeta0Const n ρ Pmin * Real.sqrt (Real.log ((m : ℝ) + 1)) +
                  zeta1Const n ρ Pmin * Real.sqrt (Real.log (2 * (n : ℝ) / δ))) ∧
            vecL2LInfNormOnBall R (fun x ↦ ∇ (shallowReluNet a b c θ) x - ∇ f x) ≤
              (1 / Real.sqrt (m : ℝ)) *
                (zeta0Const n ρ Pmin * Real.sqrt (Real.log ((m : ℝ) + 1)) +
                  zeta1Const n ρ Pmin * Real.sqrt (Real.log (2 * (n : ℝ) / δ)))} := by
  have hrep := isIntegralRepresentation_of_smoothness hn hP.1 hf
  refine ⟨integralVecA f R, integralScalarB f R,
    by linarith [hrep.norm_a_le], by linarith [hrep.abs_b_le], fun m hm δ hδ ↦ ?_⟩
  have hm_pos : 0 < m := by omega
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ_m : Measure (Fin m → SampleParam n) := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  have hδ_half : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hinv_half : (δ / 2)⁻¹ = 2 / δ := inv_div δ 2
  set Bf : ℝ := (1 / Real.sqrt (m : ℝ)) *
    (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (2 / δ)) +
      kappa2Const n R ρ Pmin *
        Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))))
  set Bg : ℝ := (1 / Real.sqrt (m : ℝ)) *
    (zeta0Const n ρ Pmin * Real.sqrt (Real.log ((m : ℝ) + 1)) +
      zeta1Const n ρ Pmin * Real.sqrt (Real.log (2 * (n : ℝ) / δ)))
  let E_z : Set (Fin m → SampleParam n) :=
    {θ | zClamped f R (integralKernelG f) P (integralVecA f R) (integralScalarB f R) θ ≤ Bf}
  let E_supp : Set (Fin m → SampleParam n) := {θ | ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R}
  let A : Set (Fin m → SampleParam n) := E_z ∩ E_supp
  have hE_z_meas : MeasurableSet E_z :=
    measurableSet_Iic.preimage (measurable_zClamped hf.2.1.le hrep hP)
  have hE_supp_meas : MeasurableSet E_supp := by
    rw [show E_supp = ⋂ i : Fin m, {θ : Fin m → SampleParam n | (θ i).2 ∈ Set.Icc (-R) R} by
      ext θ; simp [E_supp]]
    exact MeasurableSet.iInter fun i ↦
      isClosed_Icc.measurableSet.preimage (measurable_snd.comp (measurable_pi_apply i))
  have hA_meas : MeasurableSet A := hE_z_meas.inter hE_supp_meas
  have hE_supp_compl_zero : μ_m.real E_suppᶜ = 0 := by
    have h0 : μ_m E_suppᶜ = 0 := ae_iff.mp (ae_forall_snd_mem_Icc_pi_sampleMeasure hP)
    simp [Measure.real, h0]
  have hlem2 := lemma_importance hn hm_pos hf hP hδ_half
  rw [hinv_half] at hlem2
  set E_f : Set (Fin m → SampleParam n) :=
    {θ | lInfNormOnBall R (fun x ↦ importanceSamplingNet (integralVecA f R) (integralScalarB f R)
          (integralKernelG f) P θ x - f x) ≤ Bf ∧
      sSup ((fun x ↦ |importanceSamplingNet (integralVecA f R) (integralScalarB f R)
          (integralKernelG f) P θ x - f x|) '' closedBallR n R) ≤ Bf}
  have hEf_sub : E_f ⊆ A ∪ E_suppᶜ := fun θ hθf ↦ by
    by_cases hθs : θ ∈ E_supp
    · refine Or.inl ⟨?_, hθs⟩
      change zClamped f R (integralKernelG f) P (integralVecA f R) (integralScalarB f R) θ ≤ Bf
      rw [zClamped_eq_lInfNormOnBall_of_forall_mem hm_pos hP.1 P hrep hθs]
      exact hθf.1
    · exact Or.inr hθs
  have hA_prob : 1 - δ / 2 ≤ μ_m.real A := by
    have h1 : μ_m.real E_f ≤ μ_m.real A + μ_m.real E_suppᶜ :=
      (measureReal_mono hEf_sub).trans (measureReal_union_le A E_suppᶜ)
    linarith
  have hAc_prob : μ_m.real Aᶜ ≤ δ / 2 := by
    rw [probReal_compl_eq_one_sub hA_meas]; linarith
  have hlem3 := lemma_gradApprox hn hm hf hP hδ_half
  set E_g : Set (Fin m → SampleParam n) :=
    {θ | vecLInfLInfNormOnBall R
        (fun x ↦ importanceSamplingGrad (integralVecA f R) (integralKernelG f) P θ x - ∇ f x) ≤
        gradLInfBound n m ρ Pmin (δ / 2) ∧
      vecL2LInfNormOnBall R
        (fun x ↦ importanceSamplingGrad (integralVecA f R) (integralKernelG f) P θ x - ∇ f x) ≤
        gradL2Bound n m ρ Pmin (δ / 2)}
  have hEg_sub : E_g ⊆ (A ∩ E_g) ∪ Aᶜ := fun θ hθg ↦
    (Classical.em (θ ∈ A)).imp (fun hθA ↦ ⟨hθA, hθg⟩) id
  have hAB_prob : 1 - δ ≤ μ_m.real (A ∩ E_g) := by
    have h1 : μ_m.real E_g ≤ μ_m.real (A ∩ E_g) + μ_m.real Aᶜ :=
      (measureReal_mono hEg_sub).trans (measureReal_union_le (A ∩ E_g) Aᶜ)
    linarith
  refine hAB_prob.trans (measureReal_mono fun θ ⟨⟨hθz, hθs⟩, hθg⟩ ↦ ?_)
  refine ⟨importanceCoeffs (integralKernelG f) P θ,
    fun i ↦ abs_importanceCoeffs_le hm_pos hf hP hθs i, ?_⟩
  have hnet_eq : shallowReluNet (integralVecA f R) (integralScalarB f R)
      (importanceCoeffs (integralKernelG f) P θ) θ =
      importanceSamplingNet (integralVecA f R) (integralScalarB f R) (integralKernelG f) P θ :=
    funext (shallowReluNet_importanceCoeffs _ _ _ _ _)
  have hgrad_eq : shallowReluGrad (integralVecA f R)
      (importanceCoeffs (integralKernelG f) P θ) θ =
      importanceSamplingGrad (integralVecA f R) (integralKernelG f) P θ :=
    funext (shallowReluGrad_importanceCoeffs _ _ _ _)
  have hlInf_le : lInfNormOnBall R
      (fun x ↦ shallowReluNet (integralVecA f R) (integralScalarB f R)
        (importanceCoeffs (integralKernelG f) P θ) θ x - f x) ≤ Bf := by
    rw [hnet_eq, ← zClamped_eq_lInfNormOnBall_of_forall_mem hm_pos hP.1 P hrep hθs]; exact hθz
  have hsup_le : sSup ((fun x ↦ |shallowReluNet (integralVecA f R) (integralScalarB f R)
      (importanceCoeffs (integralKernelG f) P θ) θ x - f x|) '' closedBallR n R) ≤ Bf := by
    rw [hnet_eq, ← zClamped_eq_csSup_importanceSamplingNet_sub_of_forall_mem
      hm_pos f R (integralKernelG f) P (integralVecA f R) (integralScalarB f R) hθs]; exact hθz
  have hgrad_le : vecL2LInfNormOnBall R
      (fun x ↦ shallowReluGrad (integralVecA f R)
        (importanceCoeffs (integralKernelG f) P θ) θ x - ∇ f x) ≤ Bg := by
    rw [hgrad_eq]
    exact hθg.2.trans (gradL2Bound_half_le_zeta hn hm_pos hf.2.1.le hP.2.1 hδ.1)
  refine ⟨hlInf_le, hsup_le,
    hlInf_le.trans (lemma2ErrorBound_half_le_eq2a hm_pos hP.1 hf.2.1.le hP.2.1), hgrad_le, ?_⟩
  rwa [vecL2LInfNormOnBall_gradient_shallowReluNet_sub]

/-! ### 3. Concrete Intended-Domain Gaussian Non-Vacuity Witness -/

/-- The standard normalized Gaussian function $f(x) = e^{-\pi \|x\|_2^2}$ on
`EuclideanSpace ℝ (Fin n)`. -/
def gaussianWitnessFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2)

lemma gaussianWitnessFun_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianWitnessFun n x = Real.exp (-Real.pi * ‖x‖ ^ 2) := rfl

/-- `gaussianWitnessFun n` is strictly positive everywhere on $\mathbb{R}^n$. -/
theorem gaussianWitnessFun_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianWitnessFun n x := Real.exp_pos _

/-- At the origin $0 \in \mathbb{R}^n$, `gaussianWitnessFun n 0 = 1`. -/
@[simp]
theorem gaussianWitnessFun_zero (n : ℕ) : gaussianWitnessFun n 0 = 1 := by
  simp [gaussianWitnessFun_def]

/-- For every dimension $n \ge 1$, `gaussianWitnessFun n` is non-constant on $\mathbb{R}^n$. -/
theorem gaussianWitnessFun_ne_const {n : ℕ} (hn : 0 < n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), gaussianWitnessFun n x ≠ gaussianWitnessFun n y := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  refine ⟨0, e₀, ?_⟩
  rw [gaussianWitnessFun_zero, gaussianWitnessFun_def]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [e₀, EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h)
  have hneg : -Real.pi * ‖e₀‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr he₀_ne))
  exact (Real.exp_lt_one_iff.mpr hneg).ne'

/-- `gaussianWitnessFun n` is continuous on $\mathbb{R}^n$. -/
theorem continuous_gaussianWitnessFun (n : ℕ) : Continuous (gaussianWitnessFun n) := by
  unfold gaussianWitnessFun; fun_prop

/-- `gaussianWitnessFun n` is Lebesgue-integrable on $\mathbb{R}^n$. -/
theorem integrable_gaussianWitnessFun (n : ℕ) : Integrable (gaussianWitnessFun n) volume := by
  have hb : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin n)) hb 0 0
  refine (Complex.reCLM.integrable_comp hc).congr (ae_of_all _ fun x ↦ ?_)
  dsimp [gaussianWitnessFun]
  have hcast : -↑Real.pi * (↑‖x‖ : ℂ) ^ 2 + 0 * ↑⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫ =
      ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.exp_ofReal_re]

/-- The Fourier transform of $f(x) = e^{-\pi \|x\|_2^2}$ on `EuclideanSpace ℝ (Fin n)` is
$\hat{f}(\omega) = e^{-\pi \|\omega\|_2^2}$ (via `fourier_gaussian_innerProductSpace'`). -/
theorem fourierTransform_gaussianWitnessFun (n : ℕ) (ω : EuclideanSpace ℝ (Fin n)) :
    fourierTransform (gaussianWitnessFun n) ω = (Real.exp (-Real.pi * ‖ω‖ ^ 2) : ℂ) := by
  rw [fourierTransform_def]
  have hb : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have hfg := fourier_gaussian_innerProductSpace' (V := EuclideanSpace ℝ (Fin n)) hb 0 ω
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianWitnessFun n x : ℂ)) =
      fun v : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2 +
          2 * ↑Real.pi * Complex.I * ↑⟪(0 : EuclideanSpace ℝ (Fin n)), v⟫) := by
    ext v; rw [gaussianWitnessFun_def, Complex.ofReal_exp]; congr 1; simp [inner_zero_left]
  rw [hfun, hfg]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hpi_ne, Complex.one_cpow, one_mul, zero_sub, norm_neg, Complex.ofReal_exp]
  congr 1; push_cast; field_simp [hpi_ne]

/-- For every $\omega \in \mathbb{R}^n$,
$\|\hat{f}(\omega)\| = e^{-\pi \|\omega\|_2^2} = f(\omega)$. -/
theorem norm_fourierTransform_gaussianWitnessFun (n : ℕ) (ω : EuclideanSpace ℝ (Fin n)) :
    ‖fourierTransform (gaussianWitnessFun n) ω‖ = gaussianWitnessFun n ω := by
  rw [fourierTransform_gaussianWitnessFun, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, gaussianWitnessFun_def]

/-- Explicit smoothness constant $\rho_k = 1 + k!$ for `gaussianWitnessFun n` in Assumption 1. -/
def gaussianWitnessRho (k : ℕ) : ℝ := 1 + (k.factorial : ℝ)

lemma gaussianWitnessRho_def (k : ℕ) : gaussianWitnessRho k = 1 + (k.factorial : ℝ) := rfl

theorem gaussianWitnessRho_pos (k : ℕ) : 0 < gaussianWitnessRho k := by
  rw [gaussianWitnessRho_def]; positivity

private lemma exp_neg_pi_sq_mul_one_add_pow_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-Real.pi * r ^ 2) * (1 + r ^ k) ≤ gaussianWitnessRho k := by
  rw [gaussianWitnessRho_def, show -Real.pi * r ^ 2 = -(Real.pi * r ^ 2) by ring, Real.exp_neg]
  have hexp_pos : 0 < Real.exp (Real.pi * r ^ 2) := Real.exp_pos _
  have hexp_ge_one : 1 ≤ Real.exp (Real.pi * r ^ 2) := Real.one_le_exp (by positivity)
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfact_ge_one : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hrk_le : r ^ k ≤ (k.factorial : ℝ) * Real.exp (Real.pi * r ^ 2) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · calc r ^ k
        _ ≤ 1 := pow_le_one₀ hr hr1
        _ ≤ (k.factorial : ℝ) * 1 := by linarith
        _ ≤ (k.factorial : ℝ) * Real.exp (Real.pi * r ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_ge_one hfact_pos.le
    · have hr_le_pi_sq : r ≤ Real.pi * r ^ 2 := by
        have : r ≤ r ^ 2 := by nlinarith
        have : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
        nlinarith
      have hpow_le : r ^ k ≤ (Real.pi * r ^ 2) ^ k := pow_le_pow_left₀ hr hr_le_pi_sq k
      have hdiv_le := Real.pow_div_factorial_le_exp (Real.pi * r ^ 2) (by positivity) k
      linarith [(div_le_iff₀ hfact_pos).mp hdiv_le]
  rw [inv_mul_eq_div, div_le_iff₀ hexp_pos]; linarith

/-- For every dimension $n$ and exponent $k \ge n + 3$, the Gaussian `gaussianWitnessFun n`
satisfies Assumption 1 (`SatisfiesSmoothnessAssumption`) with $\rho = 1 + k! > 0$. -/
theorem satisfiesSmoothnessAssumption_gaussianWitnessFun {n k : ℕ} (hk : n + 3 ≤ k) :
    SatisfiesSmoothnessAssumption (gaussianWitnessFun n) k (gaussianWitnessRho k) := by
  refine ⟨hk, gaussianWitnessRho_pos k, continuous_gaussianWitnessFun n,
    integrable_gaussianWitnessFun n, fun ω ↦ ?_⟩
  rw [norm_fourierTransform_gaussianWitnessFun, gaussianWitnessFun_def]
  exact exp_neg_pi_sq_mul_one_add_pow_le k (norm_nonneg ω)

/-- In particular, for any $n \in \mathbb{N}$, `gaussianWitnessFun n` satisfies Assumption 1 with
$k = n + 3$ and $\rho = 1 + (n + 3)!$. -/
theorem satisfiesSmoothnessAssumption_gaussianWitnessFun_add_three (n : ℕ) :
    SatisfiesSmoothnessAssumption (gaussianWitnessFun n) (n + 3)
      (gaussianWitnessRho (n + 3)) :=
  satisfiesSmoothnessAssumption_gaussianWitnessFun le_rfl

/-- **Concrete Intended-Domain Joint Non-Vacuity Theorem**:
Instantiates **Theorem 1** (`theorem_main`) on `EuclideanSpace ℝ (Fin 2)` ($n = 2$, $k = 5$,
$R = 1$, $m = 3 \ge n + 1$, $\delta = 1/2 \in (0, 1)$) with the non-constant smooth Gaussian target
$f(x) = e^{-\pi \|x\|_2^2}$ (`gaussianWitnessFun 2`) and the uniform sampling density
`uniformSampleDensity 2 1` on $\mathbb{S}^1 \times [-1, 1]$, proving that all assumptions of
Theorem 1 hold simultaneously and the high-probability event of shallow ReLU networks satisfying
Equations (2a)–(2b) and all parameter bounds has probability at least $1/2$ (and in particular is
nonempty). -/
theorem exists_gaussian_main_theorem_witness :
    (∃ x y : EuclideanSpace ℝ (Fin 2), gaussianWitnessFun 2 x ≠ gaussianWitnessFun 2 y) ∧
    SatisfiesSmoothnessAssumption (gaussianWitnessFun 2) 5 (gaussianWitnessRho 5) ∧
    SatisfiesPositiveDensityAssumption 1 (uniformSampleDensity 2 1)
      (1 / (2 * 1 * sphereArea 2)) ∧
    ∃ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      ‖a‖ ≤ 4 * Real.pi * sphereArea 2 * gaussianWitnessRho 5 ∧
      |b| ≤ (2 + 4 * Real.pi * 1) * sphereArea 2 * gaussianWitnessRho 5 ∧
      (1 : ℝ) / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ sampleMeasure 1 (uniformSampleDensity 2 1)).real
        {θ : Fin 3 → SampleParam 2 | ∃ c : Fin 3 → ℝ,
          (∀ i : Fin 3,
            |c i| ≤ 8 * Real.pi ^ 2 * gaussianWitnessRho 5 /
              ((3 : ℝ) * (1 / (2 * 1 * sphereArea 2)))) ∧
          lInfNormOnBall 1 (fun x ↦ shallowReluNet a b c θ x - gaussianWitnessFun 2 x) ≤
            (1 / Real.sqrt (3 : ℝ)) *
              (1 + kappa1Const 2 1 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                  Real.sqrt (Real.log (2 / (1 / 2 : ℝ))) +
                kappa2Const 2 1 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                  Real.sqrt (Real.log (2 * (1 + 2 * 1 *
                    lipConst 2 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                      Real.sqrt (3 : ℝ))))) ∧
          vecL2LInfNormOnBall 1
            (fun x ↦ shallowReluGrad a c θ x - ∇ (gaussianWitnessFun 2) x) ≤
            (1 / Real.sqrt (3 : ℝ)) *
              (zeta0Const 2 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                  Real.sqrt (Real.log ((3 : ℝ) + 1)) +
                zeta1Const 2 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                  Real.sqrt (Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)))) ∧
          vecL2LInfNormOnBall 1
            (fun x ↦ ∇ (shallowReluNet a b c θ) x - ∇ (gaussianWitnessFun 2) x) ≤
            (1 / Real.sqrt (3 : ℝ)) *
              (zeta0Const 2 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                  Real.sqrt (Real.log ((3 : ℝ) + 1)) +
                zeta1Const 2 (gaussianWitnessRho 5) (1 / (2 * 1 * sphereArea 2)) *
                  Real.sqrt (Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ))))} := by
  have hn : 0 < (2 : ℕ) := by decide
  have hf : SatisfiesSmoothnessAssumption (gaussianWitnessFun 2) 5 (gaussianWitnessRho 5) :=
    satisfiesSmoothnessAssumption_gaussianWitnessFun (by decide)
  have hP : SatisfiesPositiveDensityAssumption 1 (uniformSampleDensity 2 1)
      (1 / (2 * 1 * sphereArea 2)) :=
    satisfiesPositiveDensityAssumption_uniformSampleDensity hn zero_lt_one
  refine ⟨gaussianWitnessFun_ne_const hn, hf, hP, ?_⟩
  obtain ⟨a, b, ha, hb, hprob⟩ := theorem_main hn hf hP
  have : IsProbabilityMeasure (sampleMeasure 1 (uniformSampleDensity 2 1)) := hP.2.2.2.2
  refine ⟨a, b, ha, hb, ?_⟩
  have hm : 2 + 1 ≤ (3 : ℕ) := by decide
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmain := hprob hm hδ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmain
  refine hmain.trans (measureReal_mono fun θ ⟨c, hc, h1, _, _, h4, h5⟩ ↦ ⟨c, hc, ?_⟩)
  exact ⟨by simpa using h1, by simpa using h4, by simpa using h5⟩

end Papers.arxiv_2410_05071
