module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Belyaev and Pierre-Alain Fayolle, "Accuracy Improvements for Convolutional and
   Differential Distance Function Approximations", arXiv:2412.09200 (v1),
   https://arxiv.org/abs/2412.09200. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Asymptotics.MultivariateLaplace.Basic
public import PaperLib.Analysis.Asymptotics.MultivariateLaplace.PhaseExpansion
public import Papers.arxiv_2412_09200.ConvolutionalDistance

/-!
# Laplace's Method and Blended Laplace Distance Estimators

Formalization of Section II (*Laplace's method*) and the Section III blended convolutional distance
estimators of Alexander Belyaev and Pierre-Alain Fayolle, *Accuracy Improvements for Convolutional
and Differential Distance Function Approximations* (`arXiv:2412.09200v1`).

For a smooth phase $\varphi \colon \mathbb{R}^d \to \mathbb{R}$ attaining a global minimum
$\varphi^* = \varphi(p^*)$ with positive-definite Hessian $H_\varphi(p^*)$ and a continuous weight
$h \colon \mathbb{R}^d \to \mathbb{R}$, Section II contrasts two integral estimators of $\varphi^*$
as $\lambda \to \infty$:
- the logarithmic Laplace estimator (`Papers.arxiv_2412_09200.laplaceLogApprox`),
  $-\frac{1}{\lambda}\log\bigl(\lambda^d \int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda\varphi(p)}
  \,\mathrm{d}p\bigr) = \varphi^* - \frac{d}{2}\frac{\log\lambda}{\lambda} + O(\lambda^{-1})$,
  which eventually strictly underestimates $\varphi^*$ in dimension $d \ge 1$;
- the self-normalized Laplace ratio (`Papers.arxiv_2412_09200.selfNormalizedLaplace`),
  $\bigl(\int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p\bigr) /
  \bigl(\int_{\mathbb{R}^d} \mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p\bigr)$, which strictly
  exceeds $\min h$ for non-constant continuous $h$, converges to $h(p^*)$, and for $h = \varphi$
  satisfies the second-order expansion
  $\varphi^* + \frac{d / 2}{\lambda} + O(\lambda^{-2})$.

Combining the self-normalized phase ratio with the unweighted ($h \equiv 1$) logarithmic Laplace
estimator via the weights
$\alpha = \frac{d\log\lambda}{2K + d\log\lambda}$ and
$\beta = \frac{2K}{2K + d\log\lambda}$ (`Papers.arxiv_2412_09200.laplaceBlendAlpha`,
`Papers.arxiv_2412_09200.laplaceBlendBeta`, `Papers.arxiv_2412_09200.laplaceCombinedApprox`)
cancels the logarithmic
$O(\lambda^{-1}\log\lambda)$ bias for every $K$, strictly reduces the leading $O(\lambda^{-1})$
error relative to both unblended estimators whenever $0 < K < d$, and cancels the $O(\lambda^{-1})$
bias altogether at the exact analytical value $K = d / 2$, achieving error
$O\bigl((\lambda\log\lambda)^{-1}\bigr) = o(\lambda^{-1})$. Section III applies the same blending
weights to discrete and continuous boundary-integral convolutional distance estimators
(`Papers.arxiv_2412_09200.blendedDiscreteConvDist`,
`Papers.arxiv_2412_09200.blendedBoundaryConvDist`).

## Main declarations

- **Continuous Laplace estimators and blending weights (`Asymptotics`)**:
  - `Papers.arxiv_2412_09200.laplaceLogApprox`, `Papers.arxiv_2412_09200.laplaceLogApprox_def`,
    `Papers.arxiv_2412_09200.laplaceLogApprox_add_const`: logarithmic Laplace estimator and shift
    equivariance.
  - `Papers.arxiv_2412_09200.selfNormalizedLaplace`,
  `Papers.arxiv_2412_09200.selfNormalizedLaplace_def`,
    `Papers.arxiv_2412_09200.selfNormalizedLaplace_const`,
    `Papers.arxiv_2412_09200.selfNormalizedLaplace_add_const_phase`,
    `Papers.arxiv_2412_09200.selfNormalizedLaplace_self_add_const`: self-normalized Laplace
    estimator and shift
    identities.
  - `Papers.arxiv_2412_09200.laplaceBlendAlpha`, `Papers.arxiv_2412_09200.laplaceBlendBeta`,
    `Papers.arxiv_2412_09200.laplaceCombinedApprox`: blending weights and combined Laplace
    estimator.
  - `Papers.arxiv_2412_09200.laplaceBlendAlpha_add_laplaceBlendBeta`,
    `Papers.arxiv_2412_09200.laplaceBlendAlpha_pos_and_lt_one`,
    `Papers.arxiv_2412_09200.laplaceBlendBeta_pos_and_lt_one`,
    `Papers.arxiv_2412_09200.laplaceBlend_leading_bias_cancel`,
    `Papers.arxiv_2412_09200.laplaceBlend_affine_model_eq`,
    `Papers.arxiv_2412_09200.tendsto_laplaceBlendAlpha_atTop`,
    `Papers.arxiv_2412_09200.tendsto_laplaceBlendBeta_atTop`,
    `Papers.arxiv_2412_09200.isBigO_laplaceBlendBeta_one_div_log`: partition of unity, strict
    simplex bounds,
    exact leading-bias cancellation, and $\lambda \to \infty$ weight asymptotics.
- **Section II Laplace asymptotics and blending cancellation (`Asymptotics`)**:
  - `Papers.arxiv_2412_09200.isBigO_laplaceLogApprox_sub`,
  `Papers.arxiv_2412_09200.isBigO_laplaceLogApprox_one_sub`,
    `Papers.arxiv_2412_09200.eventually_laplaceLogApprox_lt`,
    `Papers.arxiv_2412_09200.eventually_laplaceLogApprox_one_lt`: logarithmic Laplace expansion
    and eventual
    strict underestimation.
  - `Papers.arxiv_2412_09200.le_selfNormalizedLaplace`,
  `Papers.arxiv_2412_09200.lt_selfNormalizedLaplace`,
    `Papers.arxiv_2412_09200.tendsto_selfNormalizedLaplace`,
    `Papers.arxiv_2412_09200.isEquivalent_selfNormalizedLaplace`,
    `Papers.arxiv_2412_09200.lt_selfNormalizedLaplace_and_tendsto`,
    `Papers.arxiv_2412_09200.lt_selfNormalizedLaplace_phase`: variational lower bounds and
    convergence of the
    self-normalized Laplace ratio.
  - `Papers.arxiv_2412_09200.isBigO_selfNormalizedLaplace_phase_sub`,
    `Papers.arxiv_2412_09200.eq_half_dim_of_isBigO_selfNormalizedLaplace_phase_sub`,
    `Papers.arxiv_2412_09200.eventually_lt_selfNormalizedLaplace_phase`: second-order
    $O(\lambda^{-2})$ phase
    ratio expansion and uniqueness of the universal $O(\lambda^{-1})$ coefficient $K = d / 2$.
  - `Papers.arxiv_2412_09200.isBigO_laplaceBlend_sub_lead`,
  `Papers.arxiv_2412_09200.isBigO_laplaceBlend_sub`,
    `Papers.arxiv_2412_09200.isBigO_laplaceBlend_exact_sub`,
    `Papers.arxiv_2412_09200.isLittleO_laplaceBlend_exact_sub`:
    abstract blending cancellation theorems.
  - `Papers.arxiv_2412_09200.tendsto_laplaceCombinedApprox_atTop`,
    `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_sub_lead`,
    `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_sub`,
    `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_exact_sub`,
    `Papers.arxiv_2412_09200.isLittleO_laplaceCombinedApprox_exact_sub`,
    `Papers.arxiv_2412_09200.eventually_abs_laplaceCombinedApprox_sub_lt`: convergence, concrete
    asymptotic
    error expansions, and strict simultaneous error improvement for `laplaceCombinedApprox`.
- **Section III blended discrete and boundary-integral estimators (`Asymptotics`)**:
  - `Papers.arxiv_2412_09200.blendedDiscreteConvDist`,
    `Papers.arxiv_2412_09200.logConvApprox_le_blendedDiscreteConvDist_le_softMinApprox`,
    `Papers.arxiv_2412_09200.logConvApprox_lt_blendedDiscreteConvDist_lt_softMinApprox`,
    `Papers.arxiv_2412_09200.tendsto_blendedDiscreteConvDist_atTop`.
  - `Papers.arxiv_2412_09200.blendedBoundaryConvDist`,
    `Papers.arxiv_2412_09200.tendsto_blendedBoundaryConvDist_atTop`,
    `Papers.arxiv_2412_09200.tendsto_blendedBoundaryConvDist_ball_atTop`.
- **Multi-dimensional quadratic and quartic benchmarks (`Asymptotics`)**:
  - `Papers.arxiv_2412_09200.selfNormalizedLaplace_const_add_half_quadForm`,
    `Papers.arxiv_2412_09200.selfNormalizedLaplace_quadForm_sub_min_eq`,
    `Papers.arxiv_2412_09200.laplaceLogApprox_const_add_half_quadForm`,
    `Papers.arxiv_2412_09200.laplaceCombinedApprox_scaled_id_quadForm`,
    `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_quadAddQuartic`,
    `Papers.arxiv_2412_09200.isLittleO_laplaceCombinedApprox_quadAddQuartic`.

## Source correspondence

- `\label{eq:Laplace}` and `\label{eq:underestimate}` (`distConv4arXiv.tex`, lines 104–116):
  `Papers.arxiv_2412_09200.laplaceLogApprox`,
  `Papers.arxiv_2412_09200.isBigO_laplaceLogApprox_sub`,
  `Papers.arxiv_2412_09200.isBigO_laplaceLogApprox_one_sub`,
  `Papers.arxiv_2412_09200.eventually_laplaceLogApprox_lt`,
  `Papers.arxiv_2412_09200.eventually_laplaceLogApprox_one_lt` (building on
  `Asymptotics.isEquivalent_laplace_euclidean`).
- `\label{eq:selfLaplace}` and `\label{eq:overestimateLaplace}` (`distConv4arXiv.tex`,
  lines 118–126): `Papers.arxiv_2412_09200.selfNormalizedLaplace`,
  `Papers.arxiv_2412_09200.lt_selfNormalizedLaplace_and_tendsto`,
  `Papers.arxiv_2412_09200.isEquivalent_selfNormalizedLaplace`,
  `Papers.arxiv_2412_09200.lt_selfNormalizedLaplace_phase`,
  `Papers.arxiv_2412_09200.isBigO_selfNormalizedLaplace_phase_sub`,
  `Papers.arxiv_2412_09200.eq_half_dim_of_isBigO_selfNormalizedLaplace_phase_sub`.
- `\label{eq:weights}` and blended Laplace approximation (`distConv4arXiv.tex`, lines 127–141):
  `Papers.arxiv_2412_09200.laplaceBlendAlpha`, `Papers.arxiv_2412_09200.laplaceBlendBeta`,
  `Papers.arxiv_2412_09200.laplaceCombinedApprox`,
  `Papers.arxiv_2412_09200.laplaceBlend_leading_bias_cancel`,
  `Papers.arxiv_2412_09200.tendsto_laplaceCombinedApprox_atTop`,
  `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_sub_lead`,
  `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_sub`,
  `Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_exact_sub`,
  `Papers.arxiv_2412_09200.isLittleO_laplaceCombinedApprox_exact_sub`,
  `Papers.arxiv_2412_09200.eventually_abs_laplaceCombinedApprox_sub_lt`.
- Blended convolutional distance estimators (`distConv4arXiv.tex`, lines 156–166):
  `Papers.arxiv_2412_09200.blendedDiscreteConvDist`,
  `Papers.arxiv_2412_09200.logConvApprox_le_blendedDiscreteConvDist_le_softMinApprox`,
  `Papers.arxiv_2412_09200.logConvApprox_lt_blendedDiscreteConvDist_lt_softMinApprox`,
  `Papers.arxiv_2412_09200.tendsto_blendedDiscreteConvDist_atTop`,
  `Papers.arxiv_2412_09200.blendedBoundaryConvDist`,
  `Papers.arxiv_2412_09200.tendsto_blendedBoundaryConvDist_atTop`,
  `Papers.arxiv_2412_09200.tendsto_blendedBoundaryConvDist_ball_atTop`.

## Formalization Notes

- **Statement note on lines 139–141 (`arXiv:2412.09200v1`, Section II)**: Following
  `\label{eq:weights}`, the prose remarks that the constant $K$ in `\label{eq:overestimateLaplace}`
  depends on the value of $\varphi(p)$ and its derivatives at $p^*$. In the smooth nondegenerate
  Euclidean Laplace regime of Section II (where `\label{eq:Laplace}` holds with $\lambda^{d/2}$
  scaling, i.e., $\varphi$ is $C^4$ at a separated global minimizer $p^*$ with positive-definite
  Hessian), `Papers.arxiv_2412_09200.isBigO_selfNormalizedLaplace_phase_sub` and
  `Papers.arxiv_2412_09200.eq_half_dim_of_isBigO_selfNormalizedLaplace_phase_sub` show that the
  $O(\lambda^{-1})$ coefficient in `\label{eq:overestimateLaplace}` is universally $K = d / 2$,
  independent of
  $\varphi(p^*)$ and all derivatives of $\varphi$ at $p^*$ (because in
  $-\frac{\mathrm{d}}{\mathrm{d}\lambda}\log\int \mathrm{e}^{-\lambda\varphi} = \varphi^* +
  \frac{d/2}{\lambda} + O(\lambda^{-2})$, the Hessian-determinant prefactor differentiates to zero
  and higher-derivative corrections enter only at $O(\lambda^{-2})$; see also
  `Papers.arxiv_2412_09200.selfNormalizedLaplace_const_add_half_quadForm` and
  `Papers.arxiv_2412_09200.selfNormalizedLaplace_quadForm_sub_min_eq`). By contrast, if the
  Hessian at $p^*$ is
  degenerate (such as $\varphi(x) = x_0^4$ on $\mathbb{R}^1$ in
  `Asymptotics.div_integral_quartic_mul_exp_eq`, where $K = 1 / 4$) or when blending finite
  discrete sums in Section III, heuristic choices of $K$ remain natural; this module therefore
  formalizes both general-$K$ results (`Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_sub`,
  `Papers.arxiv_2412_09200.eventually_abs_laplaceCombinedApprox_sub_lt` for $0 < K < d$) and the
  exact
  $K = d / 2$ cancellation (`Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_exact_sub`,
  `Papers.arxiv_2412_09200.isLittleO_laplaceCombinedApprox_exact_sub`).
-/
@[expose] public section

open Asymptotics Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2412_09200

/-! ### 1. Continuous Laplace Estimators and Blending Weights -/

section EstimatorsAndWeights

/-- Logarithmic Laplace minimum estimator
$-\frac{1}{\lambda}\log\bigl(\lambda^d \int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda\varphi(p)}
\,\mathrm{d}p\bigr)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def laplaceLogApprox {d : ℕ} (φ h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) : ℝ :=
  -(1 / lam) * Real.log (lam ^ d * ∫ p, h p * Real.exp (-lam * φ p))

/-- Definitional unfolding of `Asymptotics.laplaceLogApprox`. -/
theorem laplaceLogApprox_def {d : ℕ} (φ h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    laplaceLogApprox φ h lam =
      -(1 / lam) * Real.log (lam ^ d * ∫ p, h p * Real.exp (-lam * φ p)) :=
  rfl

@[simp, grind =]
theorem laplaceLogApprox_zero_weight {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    laplaceLogApprox φ 0 lam = 0 := by
  simp [laplaceLogApprox_def]

@[simp, grind =]
theorem laplaceLogApprox_zero_lam {d : ℕ} (φ h : EuclideanSpace ℝ (Fin d) → ℝ) :
    laplaceLogApprox φ h 0 = 0 := by
  simp [laplaceLogApprox_def]

/-- Shift equivariance of `Asymptotics.laplaceLogApprox` when $\lambda > 0$ and the weighted
Laplace integral is strictly positive. -/
theorem laplaceLogApprox_add_const {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hI : 0 < ∫ p, h p * Real.exp (-lam * φ p)) (c : ℝ) :
    laplaceLogApprox (fun p ↦ φ p + c) h lam = laplaceLogApprox φ h lam + c := by
  have hint_eq :
      (∫ p, h p * Real.exp (-lam * (φ p + c))) =
        (∫ p, h p * Real.exp (-lam * φ p)) * Real.exp (-lam * c) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hprod_pos : 0 < lam ^ d * ∫ p, h p * Real.exp (-lam * φ p) :=
    mul_pos (pow_pos hlam d) hI
  rw [laplaceLogApprox_def, laplaceLogApprox_def, hint_eq, ← mul_assoc,
    Real.log_mul hprod_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hlam.ne']
  ring

/-- Self-normalized Laplace estimator
$\bigl(\int_{\mathbb{R}^d} h(p)\mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p\bigr) /
\bigl(\int_{\mathbb{R}^d} \mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p\bigr)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def selfNormalizedLaplace {d : ℕ} (φ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) : ℝ :=
  (∫ p, h p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p))

/-- Definitional unfolding of `Asymptotics.selfNormalizedLaplace`. -/
theorem selfNormalizedLaplace_def {d : ℕ} (φ h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    selfNormalizedLaplace φ h lam =
      (∫ p, h p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p)) :=
  rfl

@[simp, grind =]
theorem selfNormalizedLaplace_zero_weight {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    selfNormalizedLaplace φ 0 lam = 0 := by
  simp [selfNormalizedLaplace_def]

/-- When $\mathrm{e}^{-\lambda\varphi}$ is integrable on $\mathbb{R}^d$,
`selfNormalizedLaplace` reproduces any constant function $c$. -/
theorem selfNormalizedLaplace_const {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p))) (c : ℝ) :
    selfNormalizedLaplace φ (fun _ ↦ c) lam = c := by
  have hZ : 0 < ∫ p, Real.exp (-lam * φ p) := integral_exp_neg_mul_pos hφ_int
  rw [selfNormalizedLaplace_def, integral_const_mul, mul_div_cancel_right₀ _ hZ.ne']

/-- Shifting the phase $\varphi$ by an additive constant leaves `selfNormalizedLaplace φ h lam`
unchanged for every weight $h$. -/
theorem selfNormalizedLaplace_add_const_phase {d : ℕ} (φ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam c : ℝ) :
    selfNormalizedLaplace (fun p ↦ φ p + c) h lam = selfNormalizedLaplace φ h lam := by
  have hnum :
      (∫ p, h p * Real.exp (-lam * (φ p + c))) =
        Real.exp (-lam * c) * ∫ p, h p * Real.exp (-lam * φ p) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [mul_comm (Real.exp (-lam * c)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hden :
      (∫ p, Real.exp (-lam * (φ p + c))) =
        Real.exp (-lam * c) * ∫ p, Real.exp (-lam * φ p) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [selfNormalizedLaplace_def, selfNormalizedLaplace_def, hnum, hden,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Shift equivariance of the self-normalized phase estimator `selfNormalizedLaplace φ φ lam`. -/
theorem selfNormalizedLaplace_self_add_const {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p)))
    (hh_int : Integrable (fun p ↦ φ p * Real.exp (-lam * φ p))) (c : ℝ) :
    selfNormalizedLaplace (fun p ↦ φ p + c) (fun p ↦ φ p + c) lam =
      selfNormalizedLaplace φ φ lam + c := by
  rw [selfNormalizedLaplace_add_const_phase]
  have hZ : 0 < ∫ p, Real.exp (-lam * φ p) := integral_exp_neg_mul_pos hφ_int
  have hnum :
      (∫ p, (φ p + c) * Real.exp (-lam * φ p)) =
        (∫ p, φ p * Real.exp (-lam * φ p)) + c * ∫ p, Real.exp (-lam * φ p) := by
    simp_rw [add_mul]
    rw [integral_add hh_int (hφ_int.const_mul c), integral_const_mul]
  rw [selfNormalizedLaplace_def, selfNormalizedLaplace_def, hnum, add_div,
    mul_div_cancel_right₀ _ hZ.ne']

/-- First blending weight $\alpha = \frac{d \log \lambda}{2 K + d \log \lambda}$ multiplying the
self-normalized overestimate. -/
noncomputable def laplaceBlendAlpha (d : ℕ) (K lam : ℝ) : ℝ :=
  (d : ℝ) * Real.log lam / (2 * K + (d : ℝ) * Real.log lam)

/-- Definitional unfolding of `Asymptotics.laplaceBlendAlpha`. -/
theorem laplaceBlendAlpha_def (d : ℕ) (K lam : ℝ) :
    laplaceBlendAlpha d K lam = (d : ℝ) * Real.log lam / (2 * K + (d : ℝ) * Real.log lam) :=
  rfl

@[simp, grind =]
theorem laplaceBlendAlpha_zero_dim (K lam : ℝ) : laplaceBlendAlpha 0 K lam = 0 := by
  simp [laplaceBlendAlpha_def]

@[simp, grind =]
theorem laplaceBlendAlpha_zero_lam (d : ℕ) (K : ℝ) : laplaceBlendAlpha d K 0 = 0 := by
  simp [laplaceBlendAlpha_def]

@[simp, grind =]
theorem laplaceBlendAlpha_one (d : ℕ) (K : ℝ) : laplaceBlendAlpha d K 1 = 0 := by
  simp [laplaceBlendAlpha_def]

/-- Second blending weight $\beta = \frac{2 K}{2 K + d \log \lambda}$ multiplying the logarithmic
underestimate. -/
noncomputable def laplaceBlendBeta (d : ℕ) (K lam : ℝ) : ℝ :=
  2 * K / (2 * K + (d : ℝ) * Real.log lam)

/-- Definitional unfolding of `Asymptotics.laplaceBlendBeta`. -/
theorem laplaceBlendBeta_def (d : ℕ) (K lam : ℝ) :
    laplaceBlendBeta d K lam = 2 * K / (2 * K + (d : ℝ) * Real.log lam) :=
  rfl

@[simp, grind =]
theorem laplaceBlendBeta_zero_param (d : ℕ) (lam : ℝ) : laplaceBlendBeta d 0 lam = 0 := by
  simp [laplaceBlendBeta_def]

/-- At $\lambda = 1$ with $K \ne 0$, `laplaceBlendBeta d K 1` equals $1$. -/
theorem laplaceBlendBeta_one (d : ℕ) {K : ℝ} (hK : K ≠ 0) : laplaceBlendBeta d K 1 = 1 := by
  rw [laplaceBlendBeta_def, Real.log_one, mul_zero, add_zero,
    div_self (mul_ne_zero two_ne_zero hK)]

/-- Combined Laplace minimum estimator blending `selfNormalizedLaplace φ φ lam` and
`laplaceLogApprox φ (fun _ ↦ 1) lam` with weights `laplaceBlendAlpha` and `laplaceBlendBeta`. -/
noncomputable def laplaceCombinedApprox {d : ℕ} (K : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) : ℝ :=
  laplaceBlendAlpha d K lam * selfNormalizedLaplace φ φ lam +
    laplaceBlendBeta d K lam * laplaceLogApprox φ (fun _ ↦ 1) lam

/-- Definitional unfolding of `Asymptotics.laplaceCombinedApprox`. -/
theorem laplaceCombinedApprox_def {d : ℕ} (K : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    laplaceCombinedApprox K φ lam =
      laplaceBlendAlpha d K lam * selfNormalizedLaplace φ φ lam +
        laplaceBlendBeta d K lam * laplaceLogApprox φ (fun _ ↦ 1) lam :=
  rfl

@[simp, grind =]
theorem laplaceCombinedApprox_zero_lam {d : ℕ} (K : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    laplaceCombinedApprox K φ 0 = 0 := by
  simp [laplaceCombinedApprox_def]

/-- Partition-of-unity identity $\alpha + \beta = 1$ whenever $2K + d\log\lambda \ne 0$. -/
theorem laplaceBlendAlpha_add_laplaceBlendBeta {d : ℕ} {K lam : ℝ}
    (hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0) :
    laplaceBlendAlpha d K lam + laplaceBlendBeta d K lam = 1 := by
  rw [laplaceBlendAlpha_def, laplaceBlendBeta_def, ← add_div, add_comm, div_self hden]

/-- For $d \ge 1$, $K > 0$, and $\lambda > 1$, the weight `laplaceBlendAlpha d K lam` lies strictly
in $(0, 1)$. -/
theorem laplaceBlendAlpha_pos_and_lt_one {d : ℕ} (hd : 1 ≤ d) {K lam : ℝ} (hK : 0 < K)
    (hlam : 1 < lam) :
    0 < laplaceBlendAlpha d K lam ∧ laplaceBlendAlpha d K lam < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hnum : 0 < (d : ℝ) * Real.log lam := mul_pos hd_pos hlog
  have hden : 0 < 2 * K + (d : ℝ) * Real.log lam := by linarith
  rw [laplaceBlendAlpha_def]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For $d \ge 1$, $K > 0$, and $\lambda > 1$, the weight `laplaceBlendBeta d K lam` lies strictly
in $(0, 1)$. -/
theorem laplaceBlendBeta_pos_and_lt_one {d : ℕ} (hd : 1 ≤ d) {K lam : ℝ} (hK : 0 < K)
    (hlam : 1 < lam) :
    0 < laplaceBlendBeta d K lam ∧ laplaceBlendBeta d K lam < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hnum : 0 < (d : ℝ) * Real.log lam := mul_pos hd_pos hlog
  have hden : 0 < 2 * K + (d : ℝ) * Real.log lam := by linarith
  rw [laplaceBlendBeta_def]
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- **Exact First-Order Leading-Bias Cancellation Identity.** The weights $\alpha$ and $\beta$
annihilate the weighted sum of the overestimate bias $K / \lambda$ and the logarithmic
underestimate bias $-\frac{d}{2}\frac{\log\lambda}{\lambda}$. -/
theorem laplaceBlend_leading_bias_cancel (d : ℕ) (K lam : ℝ) :
    laplaceBlendAlpha d K lam * (K / lam) +
      laplaceBlendBeta d K lam * (-((d : ℝ) / 2) * (Real.log lam / lam)) = 0 := by
  rw [laplaceBlendAlpha_def, laplaceBlendBeta_def]
  ring

/-- Whenever $2K + d\log\lambda \ne 0$, blending the ideal first-order overestimate
$\varphi^* + K / \lambda$ and underestimate $\varphi^* - \frac{d}{2}\frac{\log\lambda}{\lambda}$
recovers $\varphi^*$ identically. -/
theorem laplaceBlend_affine_model_eq {d : ℕ} {K lam : ℝ}
    (hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0) (φStar : ℝ) :
    laplaceBlendAlpha d K lam * (φStar + K / lam) +
      laplaceBlendBeta d K lam * (φStar - ((d : ℝ) / 2) * (Real.log lam / lam)) = φStar := by
  calc
    laplaceBlendAlpha d K lam * (φStar + K / lam) +
        laplaceBlendBeta d K lam * (φStar - ((d : ℝ) / 2) * (Real.log lam / lam))
      = (laplaceBlendAlpha d K lam + laplaceBlendBeta d K lam) * φStar +
          (laplaceBlendAlpha d K lam * (K / lam) +
            laplaceBlendBeta d K lam * (-((d : ℝ) / 2) * (Real.log lam / lam))) := by ring
    _ = φStar := by
          rw [laplaceBlendAlpha_add_laplaceBlendBeta hden, laplaceBlend_leading_bias_cancel]
          ring

/-- Shift equivariance of `Asymptotics.laplaceCombinedApprox` when $\lambda > 0$,
$2K + d\log\lambda \ne 0$, and $\mathrm{e}^{-\lambda\varphi}$ and
$\varphi\,\mathrm{e}^{-\lambda\varphi}$ are integrable. -/
theorem laplaceCombinedApprox_add_const {d : ℕ} {K lam : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0) (hlam : 0 < lam)
    (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p)))
    (hh_int : Integrable (fun p ↦ φ p * Real.exp (-lam * φ p))) (c : ℝ) :
    laplaceCombinedApprox K (fun p ↦ φ p + c) lam = laplaceCombinedApprox K φ lam + c := by
  have hI : 0 < ∫ p, (1 : ℝ) * Real.exp (-lam * φ p) := by
    simpa using integral_exp_neg_mul_pos hφ_int
  rw [laplaceCombinedApprox_def, laplaceCombinedApprox_def,
    selfNormalizedLaplace_self_add_const hφ_int hh_int c,
    laplaceLogApprox_add_const hlam hI c]
  calc
    laplaceBlendAlpha d K lam * (selfNormalizedLaplace φ φ lam + c) +
        laplaceBlendBeta d K lam * (laplaceLogApprox φ (fun _ ↦ 1) lam + c)
      = laplaceBlendAlpha d K lam * selfNormalizedLaplace φ φ lam +
          laplaceBlendBeta d K lam * laplaceLogApprox φ (fun _ ↦ 1) lam +
          (laplaceBlendAlpha d K lam + laplaceBlendBeta d K lam) * c := by ring
    _ = _ := by rw [laplaceBlendAlpha_add_laplaceBlendBeta hden, one_mul]

/-- In dimension $d \ge 1$, the denominator $2K + d\log\lambda$ tends to $+\infty$ as
$\lambda \to \infty$ for every $K \in \mathbb{R}$. -/
private lemma tendsto_two_mul_add_dim_mul_log_atTop {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    Tendsto (fun lam : ℝ ↦ 2 * K + (d : ℝ) * Real.log lam) atTop atTop := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  exact tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.const_mul_atTop hd_pos)

/-- For $d \ge 1$ and every $K \in \mathbb{R}$, `laplaceBlendBeta d K lam` converges to $0$ as
$\lambda \to \infty$. -/
theorem tendsto_laplaceBlendBeta_atTop {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    Tendsto (laplaceBlendBeta d K) atTop (𝓝 0) := by
  have hinv : Tendsto (fun lam : ℝ ↦ (2 * K + (d : ℝ) * Real.log lam)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_two_mul_add_dim_mul_log_atTop hd K)
  have hmul := hinv.const_mul (2 * K)
  rw [mul_zero] at hmul
  exact hmul.congr fun lam ↦ by rw [laplaceBlendBeta_def, div_eq_mul_inv]

/-- For $d \ge 1$ and every $K \in \mathbb{R}$, `laplaceBlendAlpha d K lam` converges to $1$ as
$\lambda \to \infty$. -/
theorem tendsto_laplaceBlendAlpha_atTop {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    Tendsto (laplaceBlendAlpha d K) atTop (𝓝 1) := by
  have hsub : Tendsto (fun lam : ℝ ↦ 1 - laplaceBlendBeta d K lam) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_laplaceBlendBeta_atTop hd K)
  refine hsub.congr' ?_
  filter_upwards [(tendsto_two_mul_add_dim_mul_log_atTop hd K).eventually
    (eventually_gt_atTop 0)] with lam hpos
  linarith [laplaceBlendAlpha_add_laplaceBlendBeta hpos.ne']

/-- For $d \ge 1$ and every $K \in \mathbb{R}$,
`laplaceBlendBeta d K lam * Real.log lam` converges to $2 K / d$ as $\lambda \to \infty$. -/
theorem tendsto_laplaceBlendBeta_mul_log_atTop {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    Tendsto (fun lam : ℝ ↦ laplaceBlendBeta d K lam * Real.log lam) atTop
      (𝓝 (2 * K / (d : ℝ))) := by
  have hd_ne : (d : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))).ne'
  have hden_lim :
      Tendsto (fun lam : ℝ ↦ 2 * K * (Real.log lam)⁻¹ + (d : ℝ)) atTop (𝓝 (d : ℝ)) := by
    have h0 : Tendsto (fun lam : ℝ ↦ 2 * K * (Real.log lam)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2 * K)
    simpa using h0.add_const (d : ℝ)
  have hdiv :
      Tendsto (fun lam : ℝ ↦ 2 * K / (2 * K * (Real.log lam)⁻¹ + (d : ℝ))) atTop
        (𝓝 (2 * K / (d : ℝ))) :=
    tendsto_const_nhds.div hden_lim hd_ne
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlog : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  rw [laplaceBlendBeta_def]
  field_simp [hlog]

/-- For $d \ge 1$ and every $K \in \mathbb{R}$,
`laplaceBlendBeta d K =O[atTop] (fun lam ↦ 1 / Real.log lam)`. -/
theorem isBigO_laplaceBlendBeta_one_div_log {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    laplaceBlendBeta d K =O[atTop] (fun lam : ℝ ↦ 1 / Real.log lam) := by
  have hprod := ((tendsto_laplaceBlendBeta_mul_log_atTop hd K).isBigO_one ℝ).mul
    (isBigO_refl (fun lam : ℝ ↦ 1 / Real.log lam) atTop)
  refine hprod.congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlog : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  field_simp [hlog]

end EstimatorsAndWeights

/-! ### 2. Section II Main Theorems on `EuclideanSpace ℝ (Fin d)` -/

section SectionIILaplace

/-- **Logarithmic Laplace Expansion (`laplaceLogApprox` form).** Let
$\varphi \colon \mathbb{R}^d \to \mathbb{R}$ be measurable and $C^2$ at a global minimizer $p_*$
separated away from $p_*$ with positive-definite Hessian $H_\varphi(p_*)$, and let $h$ be
continuous at $p_*$ with $h(p_*) > 0$ and $h\,\mathrm{e}^{-\sigma_0 \varphi}$ integrable. Then
`laplaceLogApprox φ h lam - (φ pStar - (d / 2) * (log lam / lam)) = O(1 / lam)` as
$\lambda \to \infty$. -/
theorem isBigO_laplaceLogApprox_sub {d : ℕ}
    {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh_pos : 0 < h pStar) :
    (fun lam : ℝ ↦ laplaceLogApprox φ h lam -
      (φ pStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop] (fun lam : ℝ ↦ 1 / lam) :=
  isBigO_neg_inv_mul_log_laplace_euclidean hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int hh_pos

/-- Specialization of `Asymptotics.isBigO_laplaceLogApprox_sub` to the unweighted ($h \equiv 1$)
logarithmic Laplace estimator. -/
theorem isBigO_laplaceLogApprox_one_sub {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ laplaceLogApprox φ (fun _ ↦ 1) lam -
      (φ pStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop] (fun lam : ℝ ↦ 1 / lam) :=
  isBigO_laplaceLogApprox_sub hφ_meas hφ_C2 hφ_min hφ_sep hH continuousAt_const
    (by simpa using hφ_int) one_pos

/-- **Eventual Strict Underestimation of `laplaceLogApprox` in Positive Dimension.** Under the
hypotheses of `Asymptotics.isBigO_laplaceLogApprox_sub` with $d \ge 1$, eventually
`laplaceLogApprox φ h lam < φ pStar` as $\lambda \to \infty$. -/
theorem eventually_laplaceLogApprox_lt {d : ℕ} (hd : 1 ≤ d)
    {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh_pos : 0 < h pStar) :
    ∀ᶠ lam : ℝ in atTop, laplaceLogApprox φ h lam < φ pStar :=
  eventually_neg_inv_mul_log_laplace_lt hd hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hh_int hh_pos

/-- Specialization of `Asymptotics.eventually_laplaceLogApprox_lt` to $h \equiv 1$. -/
theorem eventually_laplaceLogApprox_one_lt {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    ∀ᶠ lam : ℝ in atTop, laplaceLogApprox φ (fun _ ↦ 1) lam < φ pStar :=
  eventually_laplaceLogApprox_lt hd hφ_meas hφ_C2 hφ_min hφ_sep hH continuousAt_const
    (by simpa using hφ_int) one_pos

/-- Non-strict lower bound `m ≤ selfNormalizedLaplace φ h lam` when $h \ge m$ everywhere and both
integrals are integrable. -/
theorem le_selfNormalizedLaplace {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {m lam : ℝ}
    (hh_ge : ∀ p, m ≤ h p) (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-lam * φ p))) :
    m ≤ selfNormalizedLaplace φ h lam :=
  le_div_integral_exp_neg_mul hh_ge hφ_int hh_int

/-- Strict lower bound `m < selfNormalizedLaplace φ h lam` for any continuous weight $h \ge m$ that
strictly exceeds $m$ at some point $p_0 \in \mathbb{R}^d$. -/
theorem lt_selfNormalizedLaplace {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ} {m lam : ℝ}
    (hh_cont : Continuous h) (hh_ge : ∀ p, m ≤ h p) (hh_gt : ∃ p₀, m < h p₀)
    (hφ_int : Integrable (fun p ↦ Real.exp (-lam * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-lam * φ p))) :
    m < selfNormalizedLaplace φ h lam :=
  lt_div_integral_exp_neg_mul hh_cont hh_ge hh_gt hφ_int hh_int

/-- Unconditional convergence `selfNormalizedLaplace φ h lam → h pStar` as $\lambda \to \infty$. -/
theorem tendsto_selfNormalizedLaplace {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) :
    Tendsto (selfNormalizedLaplace φ h) atTop (𝓝 (h pStar)) :=
  tendsto_div_integral_exp_neg_mul hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hφ_int hh_int

/-- Asymptotic equivalence `selfNormalizedLaplace φ h ~[atTop] (fun _ ↦ h pStar)` when
$h(p_*) \ne 0$. -/
theorem isEquivalent_selfNormalizedLaplace {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : ContinuousAt h pStar)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) (hh0 : h pStar ≠ 0) :
    selfNormalizedLaplace φ h ~[atTop] (fun _ ↦ h pStar) :=
  isEquivalent_div_integral_exp_neg_mul hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont hφ_int hh_int hh0

/-- **Self-Normalized Laplace Variational Lower Bound and Limit.** For any continuous $h$ bounded
below by $m$ and strictly exceeding $m$ somewhere, `m < selfNormalizedLaplace φ h lam` for every
$\lambda \ge \sigma_0$ and `selfNormalizedLaplace φ h lam → h pStar` as $\lambda \to \infty$. -/
theorem lt_selfNormalizedLaplace_and_tendsto {d : ℕ} {φ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {m σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef) (hh_cont : Continuous h)
    (hh_ge : ∀ p, m ≤ h p) (hh_gt : ∃ p₀, m < h p₀)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)))
    (hh_int : Integrable (fun p ↦ h p * Real.exp (-σ₀ * φ p))) :
    (∀ lam ≥ σ₀, m < selfNormalizedLaplace φ h lam) ∧
      Tendsto (selfNormalizedLaplace φ h) atTop (𝓝 (h pStar)) :=
  ⟨fun _ hlam ↦ lt_selfNormalizedLaplace hh_cont hh_ge hh_gt
      (integrable_exp_neg_mul_of_ge hφ_meas hφ_min hφ_int hlam)
      (integrable_mul_exp_neg_mul_of_ge hφ_meas hφ_min hh_int hlam),
    tendsto_selfNormalizedLaplace hφ_meas hφ_C2 hφ_min hφ_sep hH hh_cont.continuousAt hφ_int
      hh_int⟩

/-- **Strict Phase Overestimation (`h = φ`).** In dimension $d \ge 1$, if $\varphi$ is continuous
with a separated global minimum at $p_*$ and $\mathrm{e}^{-\sigma_0\varphi}$ is integrable, then
$\varphi(p_*) < \mathrm{selfNormalizedLaplace}\,\varphi\,\varphi\,\lambda$ for every
$\lambda > \sigma_0$. -/
theorem lt_selfNormalizedLaplace_phase {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ lam : ℝ}
    (hφ_cont : Continuous φ) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) (hlam : σ₀ < lam) :
    φ pStar < selfNormalizedLaplace φ φ lam := by
  obtain ⟨η, hη, hsep⟩ := hφ_sep 1 one_pos
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    EuclideanGeometry.stdBasisVec ⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)⟩
  have he₀_norm : 1 ≤ ‖(pStar + e₀) - pStar‖ := by
    rw [add_sub_cancel_left, EuclideanGeometry.norm_stdBasisVec]
  exact lt_selfNormalizedLaplace hφ_cont hφ_min
    ⟨pStar + e₀, by linarith [hsep (pStar + e₀) he₀_norm]⟩
    (integrable_exp_neg_mul_of_ge hφ_cont.measurable hφ_min hφ_int hlam.le)
    (integrable_mul_exp_neg_mul_of_lt hφ_cont.measurable hφ_min hφ_int hlam)

/-- **Second-Order Self-Normalized Phase Expansion (`selfNormalizedLaplace` form).** If $\varphi$
is measurable and $C^4$ at a separated global minimizer $p_*$ with positive-definite Hessian
$H_\varphi(p_*)$ and $\mathrm{e}^{-\sigma_0\varphi}$ is integrable, then
`selfNormalizedLaplace φ φ lam - φ pStar - ((d : ℝ) / 2) / lam = O(1 / lam ^ 2)` as
$\lambda \to \infty$, with universal $O(\lambda^{-1})$ coefficient $K = d / 2$. -/
theorem isBigO_selfNormalizedLaplace_phase_sub {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ selfNormalizedLaplace φ φ lam - φ pStar - ((d : ℝ) / 2) / lam) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam ^ 2) :=
  isBigO_div_integral_mul_exp_neg_mul_sub hφ_meas hφ_C4 hφ_min hφ_sep hH hφ_int

/-- **Uniqueness and Non-Dependence of the Universal $O(\lambda^{-1})$ Constant $K = d / 2$.**
Under the hypotheses of `Asymptotics.isBigO_selfNormalizedLaplace_phase_sub`, any real constant $K$
satisfying `selfNormalizedLaplace φ φ lam - φ pStar - K / lam = O(1 / lam ^ 2)` necessarily equals
$d / 2$, independent of $\varphi(p_*)$ and all derivatives of $\varphi$ at $p_*$. -/
theorem eq_half_dim_of_isBigO_selfNormalizedLaplace_phase_sub {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ K : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p)))
    (hK : (fun lam : ℝ ↦ selfNormalizedLaplace φ φ lam - φ pStar - K / lam) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam ^ 2)) :
    K = (d : ℝ) / 2 := by
  have hdiff :
      (fun lam : ℝ ↦ (((d : ℝ) / 2 - K) / lam)) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2) := by
    refine ((hK.sub (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH
      hφ_int))).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun lam ↦ by ring
  by_contra hne
  have hgap : 0 < |(d : ℝ) / 2 - K| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨C, hC⟩ := isBigO_iff.mp hdiff
  obtain ⟨L, hL⟩ := eventually_atTop.mp hC
  let lam := max 1 (max L ((|C| + 1) / |(d : ℝ) / 2 - K|))
  have hlam_pos : 0 < lam := zero_lt_one.trans_le (le_max_left _ _)
  have hlam_ge_L : L ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlam_big : (|C| + 1) / |(d : ℝ) / 2 - K| ≤ lam :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hbd := hL lam hlam_ge_L
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam_pos,
    Real.norm_of_nonneg (show 0 ≤ 1 / lam ^ 2 by positivity), mul_one_div] at hbd
  have hmul := (div_le_div_iff₀ hlam_pos (by positivity)).mp
    (hbd.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)))
  nlinarith [(div_le_iff₀ hgap).mp hlam_big]

/-- Eventual strict overestimation `φ pStar < selfNormalizedLaplace φ φ lam` in dimension $d \ge 1$
under local $C^4$ regularity, without requiring global continuity of $\varphi$. -/
theorem eventually_lt_selfNormalizedLaplace_phase {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    ∀ᶠ lam : ℝ in atTop, φ pStar < selfNormalizedLaplace φ φ lam := by
  have hd_pos : 0 < (d : ℝ) / 2 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
    positivity
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH hφ_int)
  filter_upwards [eventually_gt_atTop (max 1 ((|C| + 1) / (((d : ℝ) / 2) / 2))), hC]
    with lam hlam hbd
  have hlam_pos : 0 < lam := zero_lt_one.trans ((le_max_left _ _).trans_lt hlam)
  have hlam_gt : (|C| + 1) / (((d : ℝ) / 2) / 2) < lam := (le_max_right _ _).trans_lt hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ 1 / lam ^ 2 by positivity),
    mul_one_div] at hbd
  have hC_lt : C / lam ^ 2 < (((d : ℝ) / 2) / 2) / lam := by
    have h1 : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have h2 : |C| + 1 < lam * (((d : ℝ) / 2) / 2) := (div_lt_iff₀ (half_pos hd_pos)).mp hlam_gt
    rw [div_lt_div_iff₀ (sq_pos_of_pos hlam_pos) hlam_pos]
    nlinarith
  have hhalf_pos : 0 < (((d : ℝ) / 2) / 2) / lam := div_pos (half_pos hd_pos) hlam_pos
  have hsplit : ((d : ℝ) / 2) / lam = 2 * ((((d : ℝ) / 2) / 2) / lam) := by ring
  linarith [(abs_le.mp hbd).1]

end SectionIILaplace

/-! ### 3. Abstract and Concrete Blended Laplace Cancellation Theorems -/

section BlendedCancellation

private lemma isBigO_one_div_sq_one_div_mul_log :
    (fun lam : ℝ ↦ 1 / lam ^ 2) =O[atTop] (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
  have hlog_le : Real.log lam ≤ lam := by
    have hexp := Real.add_one_le_exp (Real.log lam)
    rw [Real.exp_log hlam_pos] at hexp
    linarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (mul_pos hlam_pos hlog_pos)
    (by nlinarith [mul_le_mul_of_nonneg_left hlog_le hlam_pos.le])

private lemma isLittleO_one_div_mul_log_one_div :
    (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) =o[atTop] (fun lam : ℝ ↦ 1 / lam) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
    exact absurd h0 (one_div_pos.mpr hlam).ne'
  · refine (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    have hlam_ne : lam ≠ 0 := (zero_lt_one.trans hlam).ne'
    have hlog_ne : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
    dsimp only [Function.comp_apply]
    field_simp [hlam_ne, hlog_ne]

/-- **Abstract Blending Asymptotic Expansion.** Let $d \ge 1$ and suppose $O$ and $U$ satisfy
$O(\lambda) = \varphi^* + K_{\mathrm{true}} / \lambda + O(\lambda^{-2})$ and
$U(\lambda) = \varphi^* - \frac{d}{2}\frac{\log\lambda}{\lambda} + O(\lambda^{-1})$. Then for every
$K \in \mathbb{R}$,
$\alpha(K, \lambda) O(\lambda) + \beta(K, \lambda) U(\lambda) - \varphi^*
- \frac{K_{\mathrm{true}} - K}{\lambda} = O\bigl((\lambda\log\lambda)^{-1}\bigr)$. -/
theorem isBigO_laplaceBlend_sub_lead {d : ℕ} (hd : 1 ≤ d) {O U : ℝ → ℝ}
    {φStar K_true : ℝ} (K : ℝ)
    (hO : (fun lam : ℝ ↦ O lam - φStar - K_true / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2))
    (hU : (fun lam : ℝ ↦ U lam - (φStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam)) :
    (fun lam : ℝ ↦ laplaceBlendAlpha d K lam * O lam + laplaceBlendBeta d K lam * U lam -
      φStar - (K_true - K) / lam) =O[atTop] (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) := by
  let R_O : ℝ → ℝ := fun lam ↦ O lam - φStar - K_true / lam
  let R_U : ℝ → ℝ := fun lam ↦ U lam - (φStar - ((d : ℝ) / 2) * (Real.log lam / lam))
  have hterm1 :
      (fun lam : ℝ ↦ laplaceBlendAlpha d K lam * R_O lam) =O[atTop]
        (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) := by
    have hα_bdd : laplaceBlendAlpha d K =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (tendsto_laplaceBlendAlpha_atTop hd K).isBigO_one ℝ
    simpa using hα_bdd.mul (hO.trans isBigO_one_div_sq_one_div_mul_log)
  have hRU_shift :
      (fun lam : ℝ ↦ R_U lam - (K_true - K) / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam) := by
    have hc : (fun lam : ℝ ↦ (K_true - K) / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam) :=
      ((isBigO_refl (fun lam : ℝ ↦ 1 / lam) atTop).const_mul_left (K_true - K)).congr'
        (Eventually.of_forall fun _ ↦ (div_eq_mul_one_div _ _).symm) EventuallyEq.rfl
    exact hU.sub hc
  have hterm2 :
      (fun lam : ℝ ↦ laplaceBlendBeta d K lam * (R_U lam - (K_true - K) / lam)) =O[atTop]
        (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) := by
    refine ((isBigO_laplaceBlendBeta_one_div_log hd K).mul hRU_shift).congr'
      EventuallyEq.rfl ?_
    exact Eventually.of_forall fun lam ↦ by dsimp only; ring
  refine (hterm1.add hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [(tendsto_two_mul_add_dim_mul_log_atTop hd K).eventually
    (eventually_gt_atTop 0)] with lam hden_pos
  have hsum := laplaceBlendAlpha_add_laplaceBlendBeta hden_pos.ne'
  have hcancel := laplaceBlend_leading_bias_cancel d K lam
  have hβ_eq : laplaceBlendAlpha d K lam = 1 - laplaceBlendBeta d K lam := by linarith
  dsimp only [R_O, R_U]
  calc
    laplaceBlendAlpha d K lam * (O lam - φStar - K_true / lam) +
        laplaceBlendBeta d K lam *
          (U lam - (φStar - (d : ℝ) / 2 * (Real.log lam / lam)) - (K_true - K) / lam)
      = laplaceBlendAlpha d K lam * O lam + laplaceBlendBeta d K lam * U lam -
          (laplaceBlendAlpha d K lam + laplaceBlendBeta d K lam) * φStar -
          (laplaceBlendAlpha d K lam * (K / lam) +
            laplaceBlendBeta d K lam * (-((d : ℝ) / 2) * (Real.log lam / lam))) -
          (laplaceBlendAlpha d K lam + laplaceBlendBeta d K lam) * ((K_true - K) / lam) := by ring
    _ = laplaceBlendAlpha d K lam * O lam + laplaceBlendBeta d K lam * U lam -
          φStar - (K_true - K) / lam := by
          rw [hsum, hcancel]
          ring

/-- Under the hypotheses of `Asymptotics.isBigO_laplaceBlend_sub_lead`, the blended error is
$O(\lambda^{-1})$ for every choice of $K \in \mathbb{R}$, eliminating the logarithmic factor
$\log\lambda$ of $U(\lambda)$. -/
theorem isBigO_laplaceBlend_sub {d : ℕ} (hd : 1 ≤ d) {O U : ℝ → ℝ} {φStar K_true : ℝ} (K : ℝ)
    (hO : (fun lam : ℝ ↦ O lam - φStar - K_true / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2))
    (hU : (fun lam : ℝ ↦ U lam - (φStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam)) :
    (fun lam : ℝ ↦ laplaceBlendAlpha d K lam * O lam + laplaceBlendBeta d K lam * U lam - φStar)
      =O[atTop] (fun lam : ℝ ↦ 1 / lam) := by
  have hrem := (isBigO_laplaceBlend_sub_lead hd K hO hU).trans
    isLittleO_one_div_mul_log_one_div.isBigO
  have hlead : (fun lam : ℝ ↦ (K_true - K) / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam) :=
    ((isBigO_refl (fun lam : ℝ ↦ 1 / lam) atTop).const_mul_left (K_true - K)).congr'
      (Eventually.of_forall fun _ ↦ (div_eq_mul_one_div _ _).symm) EventuallyEq.rfl
  exact (hrem.add hlead).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- **Exact-Parameter Abstract Blending Rate ($K = K_{\mathrm{true}}$).** When
$K = K_{\mathrm{true}}$, both the $O(\lambda^{-1}\log\lambda)$ and $O(\lambda^{-1})$ biases cancel,
giving error $O\bigl((\lambda\log\lambda)^{-1}\bigr)$. -/
theorem isBigO_laplaceBlend_exact_sub {d : ℕ} (hd : 1 ≤ d) {O U : ℝ → ℝ} {φStar K_true : ℝ}
    (hO : (fun lam : ℝ ↦ O lam - φStar - K_true / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2))
    (hU : (fun lam : ℝ ↦ U lam - (φStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam)) :
    (fun lam : ℝ ↦
      laplaceBlendAlpha d K_true lam * O lam + laplaceBlendBeta d K_true lam * U lam - φStar)
      =O[atTop] (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) := by
  simpa using isBigO_laplaceBlend_sub_lead hd K_true hO hU

/-- When $K = K_{\mathrm{true}}$ in `Asymptotics.isBigO_laplaceBlend_exact_sub`, the blended error
is $o(\lambda^{-1})$ as $\lambda \to \infty$. -/
theorem isLittleO_laplaceBlend_exact_sub {d : ℕ} (hd : 1 ≤ d) {O U : ℝ → ℝ} {φStar K_true : ℝ}
    (hO : (fun lam : ℝ ↦ O lam - φStar - K_true / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2))
    (hU : (fun lam : ℝ ↦ U lam - (φStar - ((d : ℝ) / 2) * (Real.log lam / lam))) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam)) :
    (fun lam : ℝ ↦
      laplaceBlendAlpha d K_true lam * O lam + laplaceBlendBeta d K_true lam * U lam - φStar)
      =o[atTop] (fun lam : ℝ ↦ 1 / lam) :=
  (isBigO_laplaceBlend_exact_sub hd hO hU).trans_isLittleO isLittleO_one_div_mul_log_one_div

/-- **Convergence of `laplaceCombinedApprox` under Local $C^2$ Regularity.** In dimension
$d \ge 1$, for every $K \in \mathbb{R}$, `laplaceCombinedApprox K φ lam` converges to
$\varphi(p_*)$ as $\lambda \to \infty$ under local $C^2$ regularity at $p_*$. -/
theorem tendsto_laplaceCombinedApprox_atTop {d : ℕ} (hd : 1 ≤ d) (K : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C2 : ContDiffAt ℝ 2 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    Tendsto (laplaceCombinedApprox K φ) atTop (𝓝 (φ pStar)) := by
  have hS : Tendsto (selfNormalizedLaplace φ φ) atTop (𝓝 (φ pStar)) :=
    tendsto_selfNormalizedLaplace (σ₀ := σ₀ + 1) hφ_meas hφ_C2 hφ_min hφ_sep hH
      (hφ_C2.continuousAt)
      (integrable_exp_neg_mul_of_ge hφ_meas hφ_min hφ_int (by linarith))
      (integrable_mul_exp_neg_mul_of_lt hφ_meas hφ_min hφ_int (by linarith))
  have hL : Tendsto (laplaceLogApprox φ (fun _ ↦ 1)) atTop (𝓝 (φ pStar)) := by
    have hrem : Tendsto (fun lam : ℝ ↦
        laplaceLogApprox φ (fun _ ↦ 1) lam -
          (φ pStar - ((d : ℝ) / 2) * (Real.log lam / lam))) atTop (𝓝 0) :=
      (isBigO_laplaceLogApprox_one_sub hφ_meas hφ_C2 hφ_min hφ_sep hH hφ_int).trans_tendsto
        (tendsto_const_nhds.div_atTop tendsto_id)
    have hlog : Tendsto (fun lam : ℝ ↦ φ pStar - ((d : ℝ) / 2) * (Real.log lam / lam))
        atTop (𝓝 (φ pStar)) := by
      have h0 : Tendsto (fun lam : ℝ ↦ Real.log lam / lam) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using tendsto_const_nhds.sub (h0.const_mul ((d : ℝ) / 2))
    simpa using hrem.add hlog
  have h1 := (tendsto_laplaceBlendAlpha_atTop hd K).mul hS
  have h2 := (tendsto_laplaceBlendBeta_atTop hd K).mul hL
  change Tendsto (fun lam ↦ laplaceCombinedApprox K φ lam) atTop (𝓝 (φ pStar))
  simpa [laplaceCombinedApprox_def] using h1.add h2

/-- **Asymptotic Expansion of `laplaceCombinedApprox` for General $K$.** In dimension $d \ge 1$,
under local $C^4$ regularity of $\varphi$ at a separated global minimizer $p_*$ with
positive-definite Hessian $H_\varphi(p_*)$, for every $K \in \mathbb{R}$,
`laplaceCombinedApprox K φ lam - φ pStar - ((d : ℝ) / 2 - K) / lam = O(1 / (lam * log lam))`. -/
theorem isBigO_laplaceCombinedApprox_sub_lead {d : ℕ} (hd : 1 ≤ d) (K : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ laplaceCombinedApprox K φ lam - φ pStar - ((d : ℝ) / 2 - K) / lam) =O[atTop]
      (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) :=
  isBigO_laplaceBlend_sub_lead hd K
    (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH hφ_int)
    (isBigO_laplaceLogApprox_one_sub hφ_meas (hφ_C4.of_le (by norm_num)) hφ_min hφ_sep hH hφ_int)

/-- **General-$K$ $O(\lambda^{-1})$ Convergence Rate of `laplaceCombinedApprox`.** For every
$K \in \mathbb{R}$ and $d \ge 1$, `laplaceCombinedApprox K φ lam - φ pStar = O(1 / lam)` as
$\lambda \to \infty$. -/
theorem isBigO_laplaceCombinedApprox_sub {d : ℕ} (hd : 1 ≤ d) (K : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ laplaceCombinedApprox K φ lam - φ pStar) =O[atTop] (fun lam : ℝ ↦ 1 / lam) :=
  isBigO_laplaceBlend_sub hd K
    (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH hφ_int)
    (isBigO_laplaceLogApprox_one_sub hφ_meas (hφ_C4.of_le (by norm_num)) hφ_min hφ_sep hH hφ_int)

/-- **Exact-Constant $O\bigl((\lambda\log\lambda)^{-1}\bigr)$ Rate of `laplaceCombinedApprox`.**
With the universal analytical constant $K = d / 2$ ($d \ge 1$), both the logarithmic and
$O(\lambda^{-1})$ biases cancel:
`laplaceCombinedApprox ((d : ℝ) / 2) φ lam - φ pStar = O(1 / (lam * log lam))`. -/
theorem isBigO_laplaceCombinedApprox_exact_sub {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ laplaceCombinedApprox ((d : ℝ) / 2) φ lam - φ pStar) =O[atTop]
      (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) :=
  isBigO_laplaceBlend_exact_sub hd
    (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH hφ_int)
    (isBigO_laplaceLogApprox_one_sub hφ_meas (hφ_C4.of_le (by norm_num)) hφ_min hφ_sep hH hφ_int)

/-- **Sub-$O(\lambda^{-1})$ Rate at $K = d / 2$.** With $K = d / 2$ ($d \ge 1$),
`laplaceCombinedApprox ((d : ℝ) / 2) φ lam - φ pStar = o(1 / lam)` as $\lambda \to \infty$. -/
theorem isLittleO_laplaceCombinedApprox_exact_sub {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ laplaceCombinedApprox ((d : ℝ) / 2) φ lam - φ pStar) =o[atTop]
      (fun lam : ℝ ↦ 1 / lam) :=
  isLittleO_laplaceBlend_exact_sub hd
    (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH hφ_int)
    (isBigO_laplaceLogApprox_one_sub hφ_meas (hφ_C4.of_le (by norm_num)) hφ_min hφ_sep hH hφ_int)

/-- **Simultaneous Strict Accuracy Improvement for Heuristic $0 < K < d$.** Whenever
$0 < K < d$ (which covers, for instance, $K = 0.1$ in every dimension $d \ge 1$),
$|(d / 2) - K| < d / 2$ and eventually `laplaceCombinedApprox K φ lam` has strictly smaller
absolute error relative to $\varphi(p_*)$ than both `selfNormalizedLaplace φ φ lam` and
`laplaceLogApprox φ (fun _ ↦ 1) lam`. -/
theorem eventually_abs_laplaceCombinedApprox_sub_lt {d : ℕ} {K : ℝ} (hK_pos : 0 < K)
    (hK_lt : K < (d : ℝ)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    ∀ᶠ lam : ℝ in atTop,
      |laplaceCombinedApprox K φ lam - φ pStar| <
          |selfNormalizedLaplace φ φ lam - φ pStar| ∧
        |laplaceCombinedApprox K φ lam - φ pStar| <
          |laplaceLogApprox φ (fun _ ↦ 1) lam - φ pStar| := by
  have hd_pos : (0 : ℝ) < d := hK_pos.trans hK_lt
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp hd_pos).ne'
  let c₁ : ℝ := |(d : ℝ) / 2 - K|
  let c₂ : ℝ := (d : ℝ) / 2
  have hc₁_lt_c₂ : c₁ < c₂ := by
    dsimp only [c₁, c₂]
    rw [abs_lt]
    constructor <;> linarith
  let m : ℝ := (c₁ + c₂) / 2
  have hgap : 0 < c₂ - c₁ := sub_pos.mpr hc₁_lt_c₂
  have hlo_comb :
      (fun lam : ℝ ↦ laplaceCombinedApprox K φ lam - φ pStar - ((d : ℝ) / 2 - K) / lam) =o[atTop]
        (fun lam : ℝ ↦ 1 / lam) :=
    (isBigO_laplaceCombinedApprox_sub_lead hd K hφ_meas hφ_C4 hφ_min hφ_sep hH
      hφ_int).trans_isLittleO isLittleO_one_div_mul_log_one_div
  have hlo_self :
      (fun lam : ℝ ↦ selfNormalizedLaplace φ φ lam - φ pStar - c₂ / lam) =o[atTop]
        (fun lam : ℝ ↦ 1 / lam) := by
    refine (isBigO_selfNormalizedLaplace_phase_sub hφ_meas hφ_C4 hφ_min hφ_sep hH
      hφ_int).trans_isLittleO ?_
    exact (isBigO_one_div_sq_one_div_mul_log).trans_isLittleO isLittleO_one_div_mul_log_one_div
  obtain ⟨C_U, hC_U⟩ := isBigO_iff.mp
    (isBigO_laplaceLogApprox_one_sub hφ_meas (hφ_C4.of_le (by norm_num)) hφ_min hφ_sep hH hφ_int)
  have hlog_top : Tendsto (fun lam : ℝ ↦ c₂ * Real.log lam) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by dsimp [c₂]; positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlo_comb.bound (show 0 < (c₂ - c₁) / 4 by positivity),
    hlo_self.bound (show 0 < (c₂ - c₁) / 4 by positivity),
    hC_U,
    hlog_top.eventually (eventually_gt_atTop (|C_U| + m + 1))]
    with lam hlam hcomb hself hU_bd hlog_gt
  have hinv_pos : 0 < 1 / lam := one_div_pos.mpr hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hinv_pos.le] at hcomb hself hU_bd
  have hcomb_le : |laplaceCombinedApprox K φ lam - φ pStar| ≤
      (c₁ + (c₂ - c₁) / 4) / lam := by
    have htri := abs_add_le
      (laplaceCombinedApprox K φ lam - φ pStar - ((d : ℝ) / 2 - K) / lam)
      (((d : ℝ) / 2 - K) / lam)
    rw [sub_add_cancel, abs_div, abs_of_pos hlam] at htri
    calc
      |laplaceCombinedApprox K φ lam - φ pStar|
          ≤ |laplaceCombinedApprox K φ lam - φ pStar - ((d : ℝ) / 2 - K) / lam| + c₁ / lam := htri
      _ ≤ (c₂ - c₁) / 4 * (1 / lam) + c₁ / lam := add_le_add hcomb le_rfl
      _ = (c₁ + (c₂ - c₁) / 4) / lam := by ring
  have hself_ge : (c₂ - (c₂ - c₁) / 4) / lam ≤ |selfNormalizedLaplace φ φ lam - φ pStar| := by
    have htri := abs_sub_abs_le_abs_sub (c₂ / lam) (selfNormalizedLaplace φ φ lam - φ pStar)
    rw [abs_sub_comm (c₂ / lam), abs_div, abs_of_pos hlam,
      abs_of_pos (by dsimp [c₂]; positivity)] at htri
    have h1 : c₂ / lam - |selfNormalizedLaplace φ φ lam - φ pStar| ≤
        (c₂ - c₁) / 4 / lam := by
      calc
        c₂ / lam - |selfNormalizedLaplace φ φ lam - φ pStar|
            ≤ |selfNormalizedLaplace φ φ lam - φ pStar - c₂ / lam| := htri
        _ ≤ (c₂ - c₁) / 4 * (1 / lam) := hself
        _ = (c₂ - c₁) / 4 / lam := by ring
    linarith [show c₂ / lam - (c₂ - c₁) / 4 / lam = (c₂ - (c₂ - c₁) / 4) / lam by ring]
  have hU_ge : (m + 1) / lam < |laplaceLogApprox φ (fun _ ↦ 1) lam - φ pStar| := by
    have hrew :
        laplaceLogApprox φ (fun _ ↦ 1) lam - (φ pStar - c₂ * (Real.log lam / lam)) =
          (c₂ * Real.log lam) / lam - (φ pStar - laplaceLogApprox φ (fun _ ↦ 1) lam) := by ring
    rw [hrew] at hU_bd
    have htri := abs_sub_abs_le_abs_sub ((c₂ * Real.log lam) / lam)
      (φ pStar - laplaceLogApprox φ (fun _ ↦ 1) lam)
    have hpos_log : 0 < c₂ * Real.log lam := by
      have : 0 ≤ |C_U| + m := add_nonneg (abs_nonneg C_U) (by dsimp [m, c₁, c₂]; positivity)
      linarith
    rw [abs_div, abs_of_pos hpos_log, abs_of_pos hlam,
      abs_sub_comm (φ pStar) (laplaceLogApprox φ (fun _ ↦ 1) lam)] at htri
    have hC_le : C_U * (1 / lam) ≤ |C_U| / lam := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self C_U) hlam.le
    have hlow : (c₂ * Real.log lam - |C_U|) / lam ≤
        |laplaceLogApprox φ (fun _ ↦ 1) lam - φ pStar| := by
      rw [sub_div]
      linarith [htri.trans (hU_bd.trans hC_le)]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hlam) hlow
  have hlt1 : (c₁ + (c₂ - c₁) / 4) / lam < (c₂ - (c₂ - c₁) / 4) / lam :=
    div_lt_div_of_pos_right (by linarith) hlam
  have hlt2 : (c₁ + (c₂ - c₁) / 4) / lam < (m + 1) / lam :=
    div_lt_div_of_pos_right (by dsimp [m]; linarith) hlam
  exact ⟨(hcomb_le.trans_lt hlt1).trans_le hself_ge, (hcomb_le.trans_lt hlt2).trans hU_ge⟩

end BlendedCancellation

/-! ### 4. Section III Blended Discrete and Boundary-Integral Distance Estimators -/

section BlendedConvolutionalDistance

/-- Discrete blended convolutional minimum estimator combining `softMinApprox` and
`logConvApprox` with weights `laplaceBlendAlpha` and `laplaceBlendBeta`. -/
noncomputable def blendedDiscreteConvDist {ι : Type*} (d : ℕ) (K : ℝ) (S : Finset ι) (lam : ℝ)
    (φ : ι → ℝ) : ℝ :=
  laplaceBlendAlpha d K lam * softMinApprox S lam φ +
    laplaceBlendBeta d K lam * logConvApprox S lam φ

/-- Definitional unfolding of `blendedDiscreteConvDist`. -/
theorem blendedDiscreteConvDist_def {ι : Type*} (d : ℕ) (K : ℝ) (S : Finset ι) (lam : ℝ)
    (φ : ι → ℝ) :
    blendedDiscreteConvDist d K S lam φ =
      laplaceBlendAlpha d K lam * softMinApprox S lam φ +
        laplaceBlendBeta d K lam * logConvApprox S lam φ :=
  rfl

@[simp, grind =]
theorem blendedDiscreteConvDist_empty {ι : Type*} (d : ℕ) (K lam : ℝ) (φ : ι → ℝ) :
    blendedDiscreteConvDist d K (∅ : Finset ι) lam φ = 0 := by
  simp [blendedDiscreteConvDist_def]

/-- On a singleton `{i}` with $2K + d\log\lambda \ne 0$ and $\lambda \ne 0$,
`blendedDiscreteConvDist` recovers $\varphi_i$ exactly. -/
theorem blendedDiscreteConvDist_singleton {ι : Type*} (d : ℕ) {K lam : ℝ}
    (hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0) (hlam : lam ≠ 0) (i : ι) (φ : ι → ℝ) :
    blendedDiscreteConvDist d K {i} lam φ = φ i := by
  rw [blendedDiscreteConvDist_def, softMinApprox_singleton,
    logConvApprox_singleton i hlam, ← add_mul,
    laplaceBlendAlpha_add_laplaceBlendBeta hden, one_mul]

/-- Shift equivariance of `blendedDiscreteConvDist` on a nonempty finite set. -/
theorem blendedDiscreteConvDist_add_const {ι : Type*} (d : ℕ) {K lam : ℝ} {S : Finset ι}
    (hS : S.Nonempty) (hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0) (hlam : lam ≠ 0)
    (φ : ι → ℝ) (c : ℝ) :
    blendedDiscreteConvDist d K S lam (fun k ↦ φ k + c) =
      blendedDiscreteConvDist d K S lam φ + c := by
  rw [blendedDiscreteConvDist_def, blendedDiscreteConvDist_def,
    softMinApprox_add_const hS lam φ c, logConvApprox_add_const hS hlam φ c]
  calc
    laplaceBlendAlpha d K lam * (softMinApprox S lam φ + c) +
        laplaceBlendBeta d K lam * (logConvApprox S lam φ + c)
      = laplaceBlendAlpha d K lam * softMinApprox S lam φ +
          laplaceBlendBeta d K lam * logConvApprox S lam φ +
          (laplaceBlendAlpha d K lam + laplaceBlendBeta d K lam) * c := by ring
    _ = _ := by rw [laplaceBlendAlpha_add_laplaceBlendBeta hden, one_mul]

/-- **Sandwich Bound for `blendedDiscreteConvDist`.** For any nonempty finite set $S$, $d \ge 1$,
$K > 0$, and $\lambda > 1$, `blendedDiscreteConvDist` lies between the `logConvApprox`
underestimate and the `softMinApprox` overestimate. -/
theorem logConvApprox_le_blendedDiscreteConvDist_le_softMinApprox {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {d : ℕ} (hd : 1 ≤ d) {K lam : ℝ} (hK : 0 < K) (hlam : 1 < lam)
    (φ : ι → ℝ) :
    logConvApprox S lam φ ≤ blendedDiscreteConvDist d K S lam φ ∧
      blendedDiscreteConvDist d K S lam φ ≤ softMinApprox S lam φ := by
  have hα := laplaceBlendAlpha_pos_and_lt_one hd hK hlam
  have hβ := laplaceBlendBeta_pos_and_lt_one hd hK hlam
  have hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have : 0 < (d : ℝ) * Real.log lam := mul_pos hd_pos (Real.log_pos hlam)
    linarith
  exact logConvApprox_le_convex_comb_le_softMinApprox hS (zero_lt_one.trans hlam)
    hα.1.le hβ.1.le (laplaceBlendAlpha_add_laplaceBlendBeta hden) φ

/-- **Strict Sandwich Bound for `blendedDiscreteConvDist`.** When $|S| \ge 2$, $d \ge 1$, $K > 0$,
and $\lambda > 1$, `blendedDiscreteConvDist` lies strictly between `logConvApprox` and
`softMinApprox`. -/
theorem logConvApprox_lt_blendedDiscreteConvDist_lt_softMinApprox {ι : Type*} {S : Finset ι}
    (hcard : 2 ≤ S.card) {d : ℕ} (hd : 1 ≤ d) {K lam : ℝ} (hK : 0 < K) (hlam : 1 < lam)
    (φ : ι → ℝ) :
    logConvApprox S lam φ < blendedDiscreteConvDist d K S lam φ ∧
      blendedDiscreteConvDist d K S lam φ < softMinApprox S lam φ := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : logConvApprox S lam φ < softMinApprox S lam φ :=
    (logConvApprox_lt_inf' hS hcard (zero_lt_one.trans hlam) φ).trans_le
      (inf'_le_softMinApprox hS lam φ)
  have hα := (laplaceBlendAlpha_pos_and_lt_one hd hK hlam).1
  have hβ := (laplaceBlendBeta_pos_and_lt_one hd hK hlam).1
  have hden : 2 * K + (d : ℝ) * Real.log lam ≠ 0 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have : 0 < (d : ℝ) * Real.log lam := mul_pos hd_pos (Real.log_pos hlam)
    linarith
  have hsum := laplaceBlendAlpha_add_laplaceBlendBeta hden
  rw [blendedDiscreteConvDist_def]
  constructor
  · have hβ_eq : laplaceBlendBeta d K lam = 1 - laplaceBlendAlpha d K lam := by linarith
    rw [hβ_eq]
    nlinarith [mul_pos hα (sub_pos.mpr hlt)]
  · have hα_eq : laplaceBlendAlpha d K lam = 1 - laplaceBlendBeta d K lam := by linarith
    rw [hα_eq]
    nlinarith [mul_pos hβ (sub_pos.mpr hlt)]

/-- **Convergence of `blendedDiscreteConvDist` as $\lambda \to \infty$.** For any nonempty finite
set $S$, $d \ge 1$, and $K \in \mathbb{R}$, `blendedDiscreteConvDist d K S lam φ` converges to
`S.inf' hS φ` as $\lambda \to \infty$. -/
theorem tendsto_blendedDiscreteConvDist_atTop {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {d : ℕ} (hd : 1 ≤ d) (K : ℝ) (φ : ι → ℝ) :
    Tendsto (fun lam : ℝ ↦ blendedDiscreteConvDist d K S lam φ) atTop (𝓝 (S.inf' hS φ)) := by
  have h1 := (tendsto_laplaceBlendAlpha_atTop hd K).mul (tendsto_softMinApprox_atTop hS φ)
  have h2 := (tendsto_laplaceBlendBeta_atTop hd K).mul (tendsto_logConvApprox_atTop hS φ)
  simpa [blendedDiscreteConvDist_def] using h1.add h2

/-- Continuous boundary-integral blended convolutional distance estimator combining
`boundarySoftMinDist` and `boundaryLogConvDist` with weights
`laplaceBlendAlpha` and `laplaceBlendBeta`. -/
noncomputable def blendedBoundaryConvDist {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (K : ℝ) (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) : ℝ :=
  laplaceBlendAlpha d K lam * boundarySoftMinDist μ Ω lam x +
    laplaceBlendBeta d K lam * boundaryLogConvDist d μ Ω lam x

/-- Definitional unfolding of `blendedBoundaryConvDist`. -/
theorem blendedBoundaryConvDist_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (K : ℝ) (μ : Measure E) (Ω : Set E) (lam : ℝ) (x : E) :
    blendedBoundaryConvDist d K μ Ω lam x =
      laplaceBlendAlpha d K lam * boundarySoftMinDist μ Ω lam x +
        laplaceBlendBeta d K lam * boundaryLogConvDist d μ Ω lam x :=
  rfl

@[simp, grind =]
theorem blendedBoundaryConvDist_zero_measure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (K : ℝ) (Ω : Set E) (lam : ℝ) (x : E) :
    blendedBoundaryConvDist d K (0 : Measure E) Ω lam x = 0 := by
  simp [blendedBoundaryConvDist_def]

@[simp, grind =]
theorem blendedBoundaryConvDist_empty {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (K : ℝ) (μ : Measure E) (lam : ℝ) (x : E) :
    blendedBoundaryConvDist d K μ ∅ lam x = 0 := by
  simp [blendedBoundaryConvDist_def]

/-- **Convergence of `blendedBoundaryConvDist` as $\lambda \to \infty$.** For any nonempty bounded
domain $\Omega$ in a proper nontrivial real normed space $E$ whose boundary carries a finite
measure $\mu$ with full relative support, every $d \ge 1$, every $K \in \mathbb{R}$, and every
point $x \in E$, `blendedBoundaryConvDist d K μ Ω lam x` converges to
`Metric.infDist x (frontier Ω)` as $\lambda \to \infty$. -/
theorem tendsto_blendedBoundaryConvDist_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {d : ℕ} (hd : 1 ≤ d) (K : ℝ) {μ : Measure E} {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hμ_fin : μ (frontier Ω) < (∞ : ℝ≥0∞))
    (hμ_pos : HasRelOpenPosMeasure μ (frontier Ω)) (x : E) :
    Tendsto (fun lam : ℝ ↦ blendedBoundaryConvDist d K μ Ω lam x) atTop
      (𝓝 (Metric.infDist x (frontier Ω))) := by
  have h1 := (tendsto_laplaceBlendAlpha_atTop hd K).mul
    (tendsto_boundarySoftMinDist_atTop hΩ_ne hΩ_bdd hμ_fin hμ_pos x)
  have h2 := (tendsto_laplaceBlendBeta_atTop hd K).mul
    (tendsto_boundaryLogConvDist_atTop d hΩ_ne hΩ_bdd hμ_fin hμ_pos x)
  simpa [blendedBoundaryConvDist_def] using h1.add h2

/-- **Concrete Euclidean Ball Instantiation of `blendedBoundaryConvDist`.** On `Metric.ball c R`
in `EuclideanSpace ℝ (Fin (m + 2))` equipped with `sphereSurfaceProbMeasure c R`,
for every $d \ge 1$, $K \in \mathbb{R}$, and interior point $x \in \mathrm{ball}(c, R)$,
`blendedBoundaryConvDist` converges to $R - \|x - c\|$ as $\lambda \to \infty$. -/
theorem tendsto_blendedBoundaryConvDist_ball_atTop {m d : ℕ} (hd : 1 ≤ d) (K : ℝ)
    {c x : EuclideanSpace ℝ (Fin (m + 2))} {R : ℝ} (hx : x ∈ Metric.ball c R) :
    Tendsto (fun lam : ℝ ↦ blendedBoundaryConvDist d K
      (sphereSurfaceProbMeasure c R) (Metric.ball c R) lam x)
      atTop (𝓝 (R - ‖x - c‖)) := by
  have hR : 0 < R :=
    (norm_nonneg (x - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  rw [← infDist_frontier_ball hx]
  exact tendsto_blendedBoundaryConvDist_atTop hd K (Metric.nonempty_ball.mpr hR)
    Metric.isBounded_ball (sphereSurfaceProbMeasure_frontier_ball_lt_top c R)
    (hasRelOpenPosMeasure_sphereSurfaceProbMeasure_frontier_ball c hR) x

end BlendedConvolutionalDistance

/-! ### 5. Multi-Dimensional Quadratic and Quartic Benchmarks -/

section Benchmarks

/-- **Exact Shifted-Quadratic `selfNormalizedLaplace` Identity.** For every $c \in \mathbb{R}$,
every positive-definite matrix $H \in \mathrm{Mat}_{d \times d}(\mathbb{R})$, and every
$\lambda > 0$, the self-normalized Laplace estimator of
$\varphi(p) = c + \frac{1}{2}\langle p, H p\rangle$ equals $c + \frac{d / 2}{\lambda}$ identically,
manifestly independent of both $c = \varphi(0)$ and $H = H_\varphi(0)$. -/
theorem selfNormalizedLaplace_const_add_half_quadForm {d : ℕ} (c : ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    selfNormalizedLaplace
      (fun p : EuclideanSpace ℝ (Fin d) ↦
        c + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ)
      (fun p : EuclideanSpace ℝ (Fin d) ↦
        c + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ) lam =
      c + ((d : ℝ) / 2) / lam := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ
  have hq_meas : Measurable q :=
    (continuous_const.mul (continuous_id.inner
      (ContinuousLinearMap.continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) H)))).measurable
  obtain ⟨c_H, _, _, _, hH_bds⟩ := exists_pos_quadForm_bounds hH
  have hq_min : ∀ p : EuclideanSpace ℝ (Fin d), q 0 ≤ q p := fun p ↦ by
    dsimp only [q]
    simp only [EuclideanGeometry.matVecMul_zero, inner_zero_right, mul_zero]
    nlinarith [(hH_bds p).1, sq_nonneg ‖p‖]
  have hq_int : Integrable (fun p ↦ Real.exp (-lam * q p)) :=
    integrable_exp_neg_mul_quadForm hH hlam
  have hq_mul_int : Integrable (fun p ↦ q p * Real.exp (-lam * q p)) :=
    integrable_mul_exp_neg_mul_of_lt hq_meas hq_min
      (integrable_exp_neg_mul_quadForm hH (half_pos hlam)) (half_lt_self hlam)
  have hfn : (fun p : EuclideanSpace ℝ (Fin d) ↦ c + q p) = fun p ↦ q p + c :=
    funext fun p ↦ add_comm c (q p)
  change selfNormalizedLaplace (fun p ↦ c + q p) (fun p ↦ c + q p) lam = c + ((d : ℝ) / 2) / lam
  rw [hfn, selfNormalizedLaplace_self_add_const hq_int hq_mul_int c, selfNormalizedLaplace_def,
    div_integral_half_quadForm_mul_exp_eq hH hlam]
  ring

/-- **Explicit Non-Dependence of the Quadratic Self-Normalized Bias on $\varphi(0)$ and
$D^2\varphi(0)$.**
For any two constants $c_1, c_2 \in \mathbb{R}$, any two positive-definite $d \times d$ matrices
$H_1, H_2$, and every $\lambda > 0$, the excess over the global minimum
`selfNormalizedLaplace φᵢ φᵢ lam - cᵢ` takes the identical value $\frac{d / 2}{\lambda}$. -/
theorem selfNormalizedLaplace_quadForm_sub_min_eq {d : ℕ} (c₁ c₂ : ℝ)
    {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ} (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    selfNormalizedLaplace
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          c₁ + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H₁ p⟫_ℝ)
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          c₁ + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H₁ p⟫_ℝ) lam - c₁ =
      selfNormalizedLaplace
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          c₂ + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H₂ p⟫_ℝ)
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          c₂ + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H₂ p⟫_ℝ) lam - c₂ := by
  rw [selfNormalizedLaplace_const_add_half_quadForm c₁ hH₁ hlam,
    selfNormalizedLaplace_const_add_half_quadForm c₂ hH₂ hlam]
  ring

/-- **Exact Shifted-Quadratic `laplaceLogApprox` Identity.** For every $c \in \mathbb{R}$, every
positive-definite matrix $H \in \mathrm{Mat}_{d \times d}(\mathbb{R})$, and every $\lambda > 0$,
`laplaceLogApprox` with $h \equiv 1$ on $\varphi(p) = c + \frac{1}{2}\langle p, H p\rangle$ equals
$c - \frac{d}{2}\frac{\log\lambda}{\lambda} - \frac{1}{\lambda}\log\bigl((2\pi)^{d/2} /
\sqrt{\det H}\bigr)$ identically. -/
theorem laplaceLogApprox_const_add_half_quadForm {d : ℕ} (c : ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    laplaceLogApprox
      (fun p : EuclideanSpace ℝ (Fin d) ↦
        c + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ)
      (fun _ ↦ 1) lam =
      c - ((d : ℝ) / 2) * (Real.log lam / lam) -
        Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det) / lam := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ
  have hI_q :
      (∫ p, (1 : ℝ) * Real.exp (-lam * q p)) =
        (2 * Real.pi / lam) ^ ((d : ℝ) / 2) / Real.sqrt H.det := by
    simpa [q] using integral_exp_neg_mul_quadForm hH hlam
  have hC₀_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det :=
    div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hH.det_pos)
  have hI_pos : 0 < ∫ p, (1 : ℝ) * Real.exp (-lam * q p) := by
    rw [hI_q]
    exact div_pos (Real.rpow_pos_of_pos (div_pos (by positivity) hlam) _)
      (Real.sqrt_pos.mpr hH.det_pos)
  have hfn : (fun p : EuclideanSpace ℝ (Fin d) ↦ c + q p) = fun p ↦ q p + c :=
    funext fun p ↦ add_comm c (q p)
  change laplaceLogApprox (fun p ↦ c + q p) (fun _ ↦ 1) lam = _
  rw [hfn, laplaceLogApprox_add_const hlam hI_pos c, laplaceLogApprox_def, hI_q]
  have hprod :
      lam ^ d * ((2 * Real.pi / lam) ^ ((d : ℝ) / 2) / Real.sqrt H.det) =
        lam ^ ((d : ℝ) / 2) * ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det) := by
    have hpow : lam ^ d = lam ^ ((d : ℝ) / 2) * lam ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast lam d, ← Real.rpow_add hlam, add_halves]
    rw [Real.div_rpow (by positivity) hlam.le, hpow]
    have hrp_ne : lam ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    field_simp [hrp_ne]
  rw [hprod, Real.log_mul (Real.rpow_pos_of_pos hlam _).ne' hC₀_pos.ne', Real.log_rpow hlam]
  field_simp [hlam.ne']
  ring

/-- **Zero-Error Finite-$\lambda$ Recovery on $H = 2\pi I_d$.** In dimension $d \ge 1$, for
$H = 2\pi I_d$ (where $(2\pi)^{d/2} / \sqrt{\det H} = 1$), the combined estimator
`laplaceCombinedApprox ((d : ℝ) / 2) φ lam` on $\varphi(p) = c + \frac{1}{2}\langle p, H p\rangle$
recovers $c = \varphi(0)$ **identically** for every finite $\lambda > 1$. -/
theorem laplaceCombinedApprox_scaled_id_quadForm {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {lam : ℝ}
    (hlam : 1 < lam) :
    laplaceCombinedApprox ((d : ℝ) / 2)
      (fun p : EuclideanSpace ℝ (Fin d) ↦
        c + (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul
          ((2 * Real.pi) • (1 : Matrix (Fin d) (Fin d) ℝ)) p⟫_ℝ)
      lam = c := by
  let H : Matrix (Fin d) (Fin d) ℝ := (2 * Real.pi) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH : H.PosDef := (Matrix.PosDef.one (n := Fin d)).smul (by positivity : 0 < 2 * Real.pi)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hden : 2 * ((d : ℝ) / 2) + (d : ℝ) * Real.log lam ≠ 0 := by
    have : 0 < (d : ℝ) * Real.log lam := mul_pos hd_pos (Real.log_pos hlam)
    linarith
  have hsqrt_det : Real.sqrt H.det = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    dsimp only [H]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [laplaceCombinedApprox_def,
    selfNormalizedLaplace_const_add_half_quadForm c hH hlam_pos,
    laplaceLogApprox_const_add_half_quadForm c hH hlam_pos,
    hsqrt_det, div_self (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_one, zero_div,
    sub_zero]
  exact laplaceBlend_affine_model_eq hden c

private noncomputable def quadAddQuarticPhase (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖p‖ ^ 2 + (1 / 4 : ℝ) * ‖p‖ ^ 4

/-- Non-quadratic smooth benchmark phase $\varphi(p) = \frac{1}{2}\|p\|^2 + \frac{1}{4}\|p\|^4$ on
`EuclideanSpace ℝ (Fin d)`. -/
private lemma quadAddQuartic_hypotheses (d : ℕ) :
    Measurable (quadAddQuarticPhase d) ∧
      ContDiffAt ℝ 4 (quadAddQuarticPhase d) 0 ∧
      (∀ p, quadAddQuarticPhase d 0 ≤ quadAddQuarticPhase d p) ∧
      (∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - 0‖ → quadAddQuarticPhase d 0 + η ≤ quadAddQuarticPhase d p) ∧
      (EuclideanGeometry.euclideanHessian (quadAddQuarticPhase d) 0).PosDef ∧
      Integrable (fun p ↦ Real.exp (-(1 : ℝ) * quadAddQuarticPhase d p)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : E → ℝ := quadAddQuarticPhase d
  have hφ_eq : φ = fun p : E ↦ (1 / 2 : ℝ) * ⟪p, p⟫_ℝ + (1 / 4 : ℝ) * ⟪p, p⟫_ℝ ^ 2 := by
    ext p
    dsimp only [φ, quadAddQuarticPhase]
    have h4 : ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 := by ring
    rw [h4, ← real_inner_self_eq_norm_sq p]
  have hinner_smooth : ContDiff ℝ (∞ : ℕ∞ω) (fun p : E ↦ ⟪p, p⟫_ℝ) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
      (contDiff_id.prodMk contDiff_id)
  have hφ_smooth : ContDiff ℝ (∞ : ℕ∞ω) φ := by
    rw [hφ_eq]
    exact (contDiff_const.mul hinner_smooth).add (contDiff_const.mul (hinner_smooth.pow 2))
  have hgrad_φ : gradient φ = fun p : E ↦ (1 + ‖p‖ ^ 2) • p := by
    ext p i
    suffices gradient φ p = (1 + ‖p‖ ^ 2) • p by rw [this]
    refine ext_inner_right ℝ fun v ↦ ?_
    have hns : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ p) p := by
      simpa using (hasFDerivAt_id p).norm_sq
    have hfd : HasFDerivAt φ ((1 + ‖p‖ ^ 2) • innerSL ℝ p) p :=
      (((hns.const_mul (1 / 2 : ℝ)).add
        ((hns.pow 2).const_mul (1 / 4 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          dsimp only [φ, quadAddQuarticPhase, Pi.add_apply]; ring)).congr_fderiv
        (by ext u; simp; ring)
    rw [inner_gradient_left, hfd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  have hHess_eq : EuclideanGeometry.euclideanHessian φ 0 = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hcoef_diff : DifferentiableAt ℝ (fun y : E ↦ 1 + ‖y‖ ^ 2) 0 :=
      (differentiableAt_const (1 : ℝ)).add ((hasFDerivAt_id (0 : E)).norm_sq.differentiableAt)
    have hg_fd : HasFDerivAt (gradient φ) (ContinuousLinearMap.id ℝ E) 0 := by
      rw [hgrad_φ]
      exact (hcoef_diff.hasFDerivAt.smul (hasFDerivAt_id (0 : E))).congr_fderiv
        (by ext v; simp)
    ext i j
    rw [EuclideanGeometry.euclideanHessian_apply_eq_inner hg_fd.differentiableAt, hg_fd.fderiv,
      ContinuousLinearMap.id_apply, EuclideanGeometry.inner_stdBasisVec, Matrix.one_apply]
  have hφ0 : quadAddQuarticPhase d 0 = 0 := by simp [quadAddQuarticPhase]
  refine ⟨hφ_smooth.continuous.measurable, (hφ_smooth.of_le (by simp)).contDiffAt,
    fun p ↦ by rw [hφ0]; dsimp only [quadAddQuarticPhase]; positivity,
    fun δ hδ ↦ ⟨(1 / 2 : ℝ) * δ ^ 2, by positivity, fun p hp ↦ ?_⟩,
    hHess_eq ▸ Matrix.PosDef.one (n := Fin d), ?_⟩
  · rw [sub_zero] at hp
    rw [hφ0, zero_add]
    have hsq : δ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hδ.le hp 2
    dsimp only [quadAddQuarticPhase]
    nlinarith [pow_nonneg (norm_nonneg p) 4]
  · refine (integrable_exp_neg_mul_norm_sq (d := d) (c := (1 / 2 : ℝ)) (by positivity)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul hφ_smooth.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    dsimp only [quadAddQuarticPhase]
    nlinarith [pow_nonneg (norm_nonneg p) 4]

/-- **Joint Intended-Domain Non-Vacuity on a Non-Quadratic Quartic-Perturbed Smooth Phase.**
In every dimension $d \ge 1$, the smooth non-quadratic phase
$\varphi(p) = \frac{1}{2}\|p\|^2 + \frac{1}{4}\|p\|^4$ on $\mathbb{R}^d$ has global minimum
$\varphi(0) = 0$ and satisfies
`laplaceCombinedApprox ((d : ℝ) / 2) φ lam = O(1 / (lam * log lam))` as $\lambda \to \infty$. -/
theorem isBigO_laplaceCombinedApprox_quadAddQuartic {d : ℕ} (hd : 1 ≤ d) :
    (fun lam : ℝ ↦ laplaceCombinedApprox ((d : ℝ) / 2)
      (fun p : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 + (1 / 4 : ℝ) * ‖p‖ ^ 4) lam)
      =O[atTop] (fun lam : ℝ ↦ 1 / (lam * Real.log lam)) := by
  obtain ⟨hmeas, hC4, hmin, hsep, hH, hint⟩ := quadAddQuartic_hypotheses d
  have h0 : quadAddQuarticPhase d 0 = 0 := by simp [quadAddQuarticPhase]
  change (fun lam : ℝ ↦ laplaceCombinedApprox ((d : ℝ) / 2) (quadAddQuarticPhase d) lam) =O[atTop] _
  simpa only [h0, sub_zero] using
    isBigO_laplaceCombinedApprox_exact_sub hd hmeas hC4 hmin hsep hH hint

/-- For the non-quadratic phase $\varphi(p) = \frac{1}{2}\|p\|^2 + \frac{1}{4}\|p\|^4$ in dimension
$d \ge 1$, `laplaceCombinedApprox ((d : ℝ) / 2) φ lam = o(1 / lam)` as $\lambda \to \infty$. -/
theorem isLittleO_laplaceCombinedApprox_quadAddQuartic {d : ℕ} (hd : 1 ≤ d) :
    (fun lam : ℝ ↦ laplaceCombinedApprox ((d : ℝ) / 2)
      (fun p : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 + (1 / 4 : ℝ) * ‖p‖ ^ 4) lam)
      =o[atTop] (fun lam : ℝ ↦ 1 / lam) := by
  obtain ⟨hmeas, hC4, hmin, hsep, hH, hint⟩ := quadAddQuartic_hypotheses d
  have h0 : quadAddQuarticPhase d 0 = 0 := by simp [quadAddQuarticPhase]
  change (fun lam : ℝ ↦ laplaceCombinedApprox ((d : ℝ) / 2) (quadAddQuarticPhase d) lam) =o[atTop] _
  simpa only [h0, sub_zero] using
    isLittleO_laplaceCombinedApprox_exact_sub hd hmeas hC4 hmin hsep hH hint

end Benchmarks

end Papers.arxiv_2412_09200
