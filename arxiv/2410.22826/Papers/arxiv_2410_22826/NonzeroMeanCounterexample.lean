module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Schöbi, Nicolas Lanzetti, Florian
   Dörfler, Raffaello D'Andrea, Antonio Terpin, "Distributionally Robust Linear Quadratic
   Gaussian Regulator with Stationary Distributions", arXiv:2410.22826,
   https://arxiv.org/abs/2410.22826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GelbrichBall

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Nonzero-Mean Counterexample: Failure of Nash Equilibrium in
$\Pi_{\mathrm{aff}} \times \mathcal{W}_{\mathcal{N}}^\odot$

Formalization of the Section II.D counterexample of `arXiv:2410.22826` showing that dropping the
zero-mean restriction on the disturbance ambiguity set destroys the existence of a Nash
equilibrium between affine output-feedback policies $\Pi_{\mathrm{aff}}$ and stationary
unconstrained-mean Gaussian disturbance laws $\mathcal{W}_{\mathcal{N}}^\odot$.

## Main declarations

- **System & affine policies**: `AffinePolicy2`, `AffinePolicy2.eval0`, `AffinePolicy2.eval1`,
  `starPolicy`, `rolloutTrajectory`, `rolloutCost`, `rolloutCost_eq_expanded`.
- **Unconstrained-mean Gaussian ambiguity set & $W_2$ equivalence**: `gaussianMeasure1D`,
  `wassersteinEDist_gaussianMeasure1D_le_iff`, `UnconstrainedMeanNoiseLaw`,
  `mem_unconstrainedMeanAmbiguitySet_iff_wassersteinEDist`, `jointNoiseMeasure`,
  `affineExpectedCost`, `integral_rolloutCost_eq_affineExpectedCost`.
- **Maximin value and unique inner minimizer**: `starNoiseLaw`,
  `affineExpectedCost_starPolicy_starNoiseLaw`, `starPolicy_isLeast_starNoiseLaw`,
  `starPolicy_unique_minimizer_starNoiseLaw`, `meanCancelingPolicy`,
  `affineExpectedCost_meanCancelingPolicy_le_twentyEight`, `maximin_value_eq_twentyEight`.
- **Strict deviation & non-existence of Nash equilibrium**: `deviationNoiseLaw`,
  `affineExpectedCost_starPolicy_deviationNoiseLaw`, `IsAffineGaussianNashEquilibrium`,
  `no_nash_equilibrium_nonzero_mean`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22826

/-! ### 1. One-Dimensional System, Affine Output-Feedback Policies, and Rollout Cost -/

section SystemAndPolicies

/-- Causal affine output-feedback policy over horizon $T = 2$:
$\pi_0(y_0) = k_{0,0} y_0 + q_0$ and $\pi_1(y_0, y_1) = k_{1,0} y_0 + k_{1,1} y_1 + q_1$. -/
@[ext]
structure AffinePolicy2 where
  /-- Feedback gain from observation $y_0$ to control $u_0$. -/
  k00 : ℝ
  /-- Feedback gain from observation $y_0$ to control $u_1$. -/
  k10 : ℝ
  /-- Feedback gain from observation $y_1$ to control $u_1$. -/
  k11 : ℝ
  /-- Affine offset at time $t = 0$. -/
  q0 : ℝ
  /-- Affine offset at time $t = 1$. -/
  q1 : ℝ

/-- Control law $\pi_0(y_0) = k_{0,0} y_0 + q_0$ at time $t = 0$. -/
@[expose] def AffinePolicy2.eval0 (π : AffinePolicy2) (y0 : ℝ) : ℝ :=
  π.k00 * y0 + π.q0

theorem AffinePolicy2.eval0_def (π : AffinePolicy2) :
    π.eval0 = fun y0 ↦ π.k00 * y0 + π.q0 := rfl

@[simp]
theorem AffinePolicy2.eval0_apply (π : AffinePolicy2) (y0 : ℝ) :
    π.eval0 y0 = π.k00 * y0 + π.q0 := rfl

/-- Control law $\pi_1(y_0, y_1) = k_{1,0} y_0 + k_{1,1} y_1 + q_1$ at time $t = 1$. -/
@[expose] def AffinePolicy2.eval1 (π : AffinePolicy2) (y0 y1 : ℝ) : ℝ :=
  π.k10 * y0 + π.k11 * y1 + π.q1

theorem AffinePolicy2.eval1_def (π : AffinePolicy2) :
    π.eval1 = fun y0 y1 ↦ π.k10 * y0 + π.k11 * y1 + π.q1 := rfl

@[simp]
theorem AffinePolicy2.eval1_apply (π : AffinePolicy2) (y0 y1 : ℝ) :
    π.eval1 y0 y1 = π.k10 * y0 + π.k11 * y1 + π.q1 := rfl

/-- Zero-offset linear policy $\pi^\ast_0(y_0) = 0$, $\pi^\ast_1(y_0, y_1) = -\frac{1}{4} y_1$. -/
@[expose] def starPolicy : AffinePolicy2 where
  k00 := 0
  k10 := 0
  k11 := -(1 / 4)
  q0 := 0
  q1 := 0

@[simp] theorem starPolicy_k00 : starPolicy.k00 = 0 := rfl
@[simp] theorem starPolicy_k10 : starPolicy.k10 = 0 := rfl
@[simp] theorem starPolicy_k11 : starPolicy.k11 = -(1 / 4) := rfl
@[simp] theorem starPolicy_q0 : starPolicy.q0 = 0 := rfl
@[simp] theorem starPolicy_q1 : starPolicy.q1 = 0 := rfl

/-- Closed-loop rollout $(x_2, u_0, u_1)$ of the 1D system $x_{t+1} = x_t + u_t + v_t$,
$y_t = x_t + w_t$ from deterministic initial state $x_0 = 0$. -/
@[expose] def rolloutTrajectory (π : AffinePolicy2) (v0 v1 w0 w1 : ℝ) : ℝ × ℝ × ℝ :=
  let x0 : ℝ := 0
  let y0 := x0 + w0
  let u0 := π.eval0 y0
  let x1 := x0 + u0 + v0
  let y1 := x1 + w1
  let u1 := π.eval1 y0 y1
  let x2 := x1 + u1 + v1
  (x2, u0, u1)

theorem rolloutTrajectory_def (π : AffinePolicy2) (v0 v1 w0 w1 : ℝ) :
    rolloutTrajectory π v0 v1 w0 w1 =
      let y0 := w0
      let u0 := π.eval0 y0
      let x1 := u0 + v0
      let y1 := x1 + w1
      let u1 := π.eval1 y0 y1
      let x2 := x1 + u1 + v1
      (x2, u0, u1) := by
  simp [rolloutTrajectory]

/-- Pathwise quadratic cost $x_2^2 + u_0^2 + u_1^2$ under policy $\pi$ and disturbances
$(v_0, v_1, w_0, w_1)$. -/
@[expose] def rolloutCost (π : AffinePolicy2) (v0 v1 w0 w1 : ℝ) : ℝ :=
  let tr := rolloutTrajectory π v0 v1 w0 w1
  tr.1 ^ 2 + tr.2.1 ^ 2 + tr.2.2 ^ 2

theorem rolloutCost_def (π : AffinePolicy2) (v0 v1 w0 w1 : ℝ) :
    rolloutCost π v0 v1 w0 w1 =
      let tr := rolloutTrajectory π v0 v1 w0 w1
      tr.1 ^ 2 + tr.2.1 ^ 2 + tr.2.2 ^ 2 := rfl

/-- Exact expansion of `rolloutCost` into a sum of squares of three affine forms in
$(v_0, v_1, w_0, w_1)$. -/
theorem rolloutCost_eq_expanded (π : AffinePolicy2) (v0 v1 w0 w1 : ℝ) :
    rolloutCost π v0 v1 w0 w1 =
      ((1 + π.k11) * v0 + v1 + (π.k00 + π.k10 + π.k11 * π.k00) * w0 +
          π.k11 * w1 + ((1 + π.k11) * π.q0 + π.q1)) ^ 2 +
        (π.k00 * w0 + π.q0) ^ 2 +
        (π.k11 * v0 + (π.k10 + π.k11 * π.k00) * w0 + π.k11 * w1 +
          (π.k11 * π.q0 + π.q1)) ^ 2 := by
  simp only [rolloutCost_def, rolloutTrajectory_def, AffinePolicy2.eval0_apply,
    AffinePolicy2.eval1_apply]
  ring

end SystemAndPolicies

/-! ### 2. Unconstrained-Mean Gaussian Ambiguity Set and Exact Expected Cost -/

section AmbiguitySetAndExpectation

/-- One-dimensional Gaussian distribution $\mathcal{N}(\mu, \sigma^2)$ represented on
`EuclideanSpace ℝ (Fin 1)` for quadratic Wasserstein ($W_2$) comparison. -/
@[expose] def gaussianMeasure1D (μ σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  multivariateGaussian (WithLp.toLp 2 (fun _ : Fin 1 ↦ μ)) (fun _ _ : Fin 1 ↦ σ ^ 2)

theorem gaussianMeasure1D_def (μ σ : ℝ) :
    gaussianMeasure1D μ σ =
      multivariateGaussian (WithLp.toLp 2 (fun _ : Fin 1 ↦ μ)) (fun _ _ : Fin 1 ↦ σ ^ 2) :=
  rfl

private lemma finOne_const_posSemidef (σ : ℝ) :
    Matrix.PosSemidef ((fun _ _ : Fin 1 ↦ σ ^ 2) : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hdiag : ((fun _ _ : Fin 1 ↦ σ ^ 2) : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag]
  exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ sq_nonneg σ

private lemma finOne_norm_sub_sq (μ μhat : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ μ) - WithLp.toLp 2 (fun _ : Fin 1 ↦ μhat)‖ ^ 2 =
      (μ - μhat) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs]

/-- Exact 1D Gaussian $W_2$ ball membership equivalence via
`MeasureTheory.gaussianWassersteinSq_fin_one` and
`MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef`. -/
theorem wassersteinEDist_gaussianMeasure1D_le_iff {μ μhat σ σhat r : ℝ}
    (hσ : 0 ≤ σ) (hσhat : 0 ≤ σhat) (hr : 0 ≤ r) :
    TauCeti.wassersteinEDist 2 (gaussianMeasure1D μ σ) (gaussianMeasure1D μhat σhat) ≤
        ENNReal.ofReal r ↔
      (μ - μhat) ^ 2 + (σ - σhat) ^ 2 ≤ r ^ 2 := by
  let m := WithLp.toLp 2 (fun _ : Fin 1 ↦ μ)
  let mhat := WithLp.toLp 2 (fun _ : Fin 1 ↦ μhat)
  let S : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ σ ^ 2
  let Shat : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ σhat ^ 2
  have h0 : TauCeti.gaussianWassersteinSq 0 0 S Shat = (σ - σhat) ^ 2 :=
    (gaussianWassersteinSq_fin_one hσ hσhat).1
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h0
  have hbw : TauCeti.gaussianWassersteinSq m mhat S Shat = (μ - μhat) ^ 2 + (σ - σhat) ^ 2 := by
    rw [TauCeti.gaussianWassersteinSq_def, finOne_norm_sub_sq]
    linarith
  change TauCeti.wassersteinEDist 2 (multivariateGaussian m S) (multivariateGaussian mhat Shat) ≤
    ENNReal.ofReal r ↔ (μ - μhat) ^ 2 + (σ - σhat) ^ 2 ≤ r ^ 2
  rw [wassersteinEDist_two_multivariateGaussian_of_posSemidef
      (finOne_const_posSemidef σ) (finOne_const_posSemidef σhat) m mhat,
    hbw, ENNReal.ofReal_le_ofReal_iff hr]
  refine ⟨fun h ↦ ?_, fun h ↦ Real.sqrt_le_iff.mpr ⟨hr, h⟩⟩
  simpa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- Stationary i.i.d. unconstrained-mean Gaussian disturbance law in
$\mathcal{W}_{\mathcal{N}}^\odot$:
$v_0, v_1 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(\mu_v, \sigma_v^2)$ and
$w_0, w_1 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(\mu_w, \sigma_w^2)$ with
$W_2(\mathcal{N}(\mu_v, \sigma_v^2), \mathcal{N}(0, 1)) \le 3$ and
$W_2(\mathcal{N}(\mu_w, \sigma_w^2), \mathcal{N}(0, 9)) \le 1$. -/
@[ext]
structure UnconstrainedMeanNoiseLaw where
  /-- Process-noise mean $\mu_v$. -/
  μv : ℝ
  /-- Process-noise standard deviation $\sigma_v \ge 0$. -/
  σv : ℝ
  /-- Measurement-noise mean $\mu_w$. -/
  μw : ℝ
  /-- Measurement-noise standard deviation $\sigma_w \ge 0$. -/
  σw : ℝ
  /-- Nonnegativity of $\sigma_v$. -/
  hσv : 0 ≤ σv
  /-- Nonnegativity of $\sigma_w$. -/
  hσw : 0 ≤ σw
  /-- Process-noise $W_2$ ball constraint $\mu_v^2 + (\sigma_v - 1)^2 \le 3^2$. -/
  hv_ball : μv ^ 2 + (σv - 1) ^ 2 ≤ 9
  /-- Measurement-noise $W_2$ ball constraint $\mu_w^2 + (\sigma_w - 3)^2 \le 1^2$. -/
  hw_ball : μw ^ 2 + (σw - 3) ^ 2 ≤ 1

/-- Equivalence between the algebraic ball inequalities in `UnconstrainedMeanNoiseLaw` and
actual $W_2$-ball membership in `MeasureTheory.wassersteinEDist`. -/
theorem mem_unconstrainedMeanAmbiguitySet_iff_wassersteinEDist
    {μv σv μw σw : ℝ} (hσv : 0 ≤ σv) (hσw : 0 ≤ σw) :
    (μv ^ 2 + (σv - 1) ^ 2 ≤ 9 ∧ μw ^ 2 + (σw - 3) ^ 2 ≤ 1) ↔
      (TauCeti.wassersteinEDist 2 (gaussianMeasure1D μv σv) (gaussianMeasure1D 0 1) ≤
          ENNReal.ofReal 3 ∧
        TauCeti.wassersteinEDist 2 (gaussianMeasure1D μw σw) (gaussianMeasure1D 0 3) ≤
          ENNReal.ofReal 1) := by
  rw [wassersteinEDist_gaussianMeasure1D_le_iff hσv zero_le_one (by norm_num),
    wassersteinEDist_gaussianMeasure1D_le_iff hσw (by norm_num) zero_le_one]
  norm_num

/-- Joint product Gaussian probability measure of $(v_0, v_1, w_0, w_1)$ induced by
$P \in \mathcal{W}_{\mathcal{N}}^\odot$. -/
@[expose] def jointNoiseMeasure (P : UnconstrainedMeanNoiseLaw) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let pv := gaussianReal P.μv (Real.toNNReal (P.σv ^ 2))
  let pw := gaussianReal P.μw (Real.toNNReal (P.σw ^ 2))
  (pv.prod pv).prod (pw.prod pw)

theorem jointNoiseMeasure_def (P : UnconstrainedMeanNoiseLaw) :
    jointNoiseMeasure P =
      let pv := gaussianReal P.μv (Real.toNNReal (P.σv ^ 2))
      let pw := gaussianReal P.μw (Real.toNNReal (P.σw ^ 2))
      (pv.prod pv).prod (pw.prod pw) := rfl

/-- Closed-form expected cost $\mathcal{J}(\pi, P)$ for an affine policy
$\pi \in \Pi_{\mathrm{aff}}$ and Gaussian disturbance law
$P \in \mathcal{W}_{\mathcal{N}}^\odot$. -/
@[expose] def affineExpectedCost (π : AffinePolicy2) (P : UnconstrainedMeanNoiseLaw) : ℝ :=
  let m0 := π.k00 * P.μw + π.q0
  let m1 := π.k11 * P.μv + (π.k10 + π.k11 * π.k00 + π.k11) * P.μw + π.k11 * π.q0 + π.q1
  let m2 := (2 + π.k11) * P.μv + (π.k00 + π.k10 + π.k11 * π.k00 + π.k11) * P.μw +
    (1 + π.k11) * π.q0 + π.q1
  let vv := (1 + π.k11) ^ 2 + 1 + π.k11 ^ 2
  let vw := π.k00 ^ 2 + (π.k10 + π.k11 * π.k00) ^ 2 +
    (π.k00 + π.k10 + π.k11 * π.k00) ^ 2 + 2 * π.k11 ^ 2
  m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + vv * P.σv ^ 2 + vw * P.σw ^ 2

theorem affineExpectedCost_def (π : AffinePolicy2) (P : UnconstrainedMeanNoiseLaw) :
    affineExpectedCost π P =
      let m0 := π.k00 * P.μw + π.q0
      let m1 := π.k11 * P.μv + (π.k10 + π.k11 * π.k00 + π.k11) * P.μw + π.k11 * π.q0 + π.q1
      let m2 := (2 + π.k11) * P.μv + (π.k00 + π.k10 + π.k11 * π.k00 + π.k11) * P.μw +
        (1 + π.k11) * π.q0 + π.q1
      let vv := (1 + π.k11) ^ 2 + 1 + π.k11 ^ 2
      let vw := π.k00 ^ 2 + (π.k10 + π.k11 * π.k00) ^ 2 +
        (π.k00 + π.k10 + π.k11 * π.k00) ^ 2 + 2 * π.k11 ^ 2
      m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + vv * P.σv ^ 2 + vw * P.σw ^ 2 := rfl

private lemma integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) :=
  MemLp.integrable_sq (IsGaussian.memLp_two_id (μ := gaussianReal m v))

private lemma integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
  (IsGaussian.memLp_two_id (μ := gaussianReal m v)).integrable one_le_two

private lemma integrable_affine_sq_gaussianReal (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ (a * x + b) ^ 2) (gaussianReal m v) := by
  have heq : (fun x : ℝ ↦ (a * x + b) ^ 2) =
      fun x ↦ a ^ 2 * x ^ 2 + (2 * a * b * x + b ^ 2) := by
    ext x; ring
  rw [heq]
  exact ((integrable_sq_gaussianReal m v).const_mul (a ^ 2)).add
    (((integrable_id_gaussianReal m v).const_mul (2 * a * b)).add (integrable_const _))

private lemma integral_affine_sq_gaussianReal (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    ∫ x, (a * x + b) ^ 2 ∂(gaussianReal m v) = (a * m + b) ^ 2 + a ^ 2 * (v : ℝ) := by
  have heq : (fun x : ℝ ↦ (a * x + b) ^ 2) =
      fun x ↦ a ^ 2 * x ^ 2 + (2 * a * b * x + b ^ 2) := by
    ext x; ring
  rw [heq, integral_add (f := fun x ↦ a ^ 2 * x ^ 2) (g := fun x ↦ 2 * a * b * x + b ^ 2)
      ((integrable_sq_gaussianReal m v).const_mul _)
      (((integrable_id_gaussianReal m v).const_mul _).add (integrable_const _)),
    integral_add (f := fun x ↦ 2 * a * b * x) (g := fun _ ↦ b ^ 2)
      ((integrable_id_gaussianReal m v).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal,
    ProbabilityTheory.integral_id_gaussianReal, integral_const]
  simp only [probReal_univ, one_smul]
  ring

private lemma integrable_two_affine_sq (m : ℝ) (v : ℝ≥0) (a b c : ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ (a * x.1 + b * x.2 + c) ^ 2)
      ((gaussianReal m v).prod (gaussianReal m v)) := by
  have hcont : Continuous (fun x : ℝ × ℝ ↦ (a * x.1 + b * x.2 + c) ^ 2) := by fun_prop
  have h1 : Integrable (fun x : ℝ × ℝ ↦ a ^ 2 * x.1 ^ 2)
      ((gaussianReal m v).prod (gaussianReal m v)) :=
    ((integrable_sq_gaussianReal m v).const_mul (a ^ 2)).comp_fst _
  have h2 : Integrable (fun x : ℝ × ℝ ↦ b ^ 2 * x.2 ^ 2)
      ((gaussianReal m v).prod (gaussianReal m v)) :=
    ((integrable_sq_gaussianReal m v).const_mul (b ^ 2)).comp_snd _
  refine Integrable.mono' ((h1.add (h2.add (integrable_const (c ^ 2)))).const_mul 3)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (a * x.1 - b * x.2), sq_nonneg (a * x.1 - c), sq_nonneg (b * x.2 - c)]

private lemma integral_two_affine_sq (m : ℝ) (v : ℝ≥0) (a b c : ℝ) :
    ∫ x : ℝ × ℝ, (a * x.1 + b * x.2 + c) ^ 2 ∂((gaussianReal m v).prod (gaussianReal m v)) =
      (a * m + b * m + c) ^ 2 + (a ^ 2 + b ^ 2) * (v : ℝ) := by
  rw [integral_prod _ (integrable_two_affine_sq m v a b c)]
  simp_rw [show ∀ x1 x2 : ℝ, (a * x1 + b * x2 + c) ^ 2 = (b * x2 + (a * x1 + c)) ^ 2 by
      intro _ _; ring,
    integral_affine_sq_gaussianReal]
  rw [integral_add (f := fun x1 ↦ (b * m + (a * x1 + c)) ^ 2) (g := fun _ ↦ b ^ 2 * (v : ℝ))
      (by convert integrable_affine_sq_gaussianReal m v a (b * m + c) using 2 with x1; ring)
      (integrable_const _)]
  simp_rw [show ∀ x1 : ℝ, (b * m + (a * x1 + c)) ^ 2 = (a * x1 + (b * m + c)) ^ 2 by
      intro _; ring,
    integral_affine_sq_gaussianReal, integral_const]
  simp only [probReal_univ, one_smul]
  ring

private lemma integrable_four_affine_sq (P : UnconstrainedMeanNoiseLaw) (c1 c2 c3 c4 c0 : ℝ) :
    Integrable
      (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (c1 * ω.1.1 + c2 * ω.1.2 + c3 * ω.2.1 + c4 * ω.2.2 + c0) ^ 2)
      (jointNoiseMeasure P) := by
  rw [jointNoiseMeasure_def]
  dsimp only
  let pv := gaussianReal P.μv (Real.toNNReal (P.σv ^ 2))
  let pw := gaussianReal P.μw (Real.toNNReal (P.σw ^ 2))
  have hcont : Continuous (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (c1 * ω.1.1 + c2 * ω.1.2 + c3 * ω.2.1 + c4 * ω.2.2 + c0) ^ 2) := by fun_prop
  have hv1 : Integrable (fun v : ℝ × ℝ ↦ c1 ^ 2 * v.1 ^ 2) (pv.prod pv) :=
    ((integrable_sq_gaussianReal P.μv _).const_mul (c1 ^ 2)).comp_fst _
  have hv2 : Integrable (fun v : ℝ × ℝ ↦ c2 ^ 2 * v.2 ^ 2) (pv.prod pv) :=
    ((integrable_sq_gaussianReal P.μv _).const_mul (c2 ^ 2)).comp_snd _
  have hw1 : Integrable (fun w : ℝ × ℝ ↦ c3 ^ 2 * w.1 ^ 2) (pw.prod pw) :=
    ((integrable_sq_gaussianReal P.μw _).const_mul (c3 ^ 2)).comp_fst _
  have hw2 : Integrable (fun w : ℝ × ℝ ↦ c4 ^ 2 * w.2 ^ 2) (pw.prod pw) :=
    ((integrable_sq_gaussianReal P.μw _).const_mul (c4 ^ 2)).comp_snd _
  let hdom :=
    (((hv1.add hv2).comp_fst (pw.prod pw)).add
      (((hw1.add (hw2.add (integrable_const (c0 ^ 2))))).comp_snd (pv.prod pv))).const_mul 5
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  dsimp only [Pi.add_apply]
  rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  generalize c1 * ω.1.1 = a1, c2 * ω.1.2 = a2, c3 * ω.2.1 = a3, c4 * ω.2.2 = a4
  linarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4), sq_nonneg (a1 - c0),
    sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a2 - c0), sq_nonneg (a3 - a4),
    sq_nonneg (a3 - c0), sq_nonneg (a4 - c0)]

private lemma integral_four_affine_sq (P : UnconstrainedMeanNoiseLaw) (c1 c2 c3 c4 c0 : ℝ) :
    ∫ ω : (ℝ × ℝ) × (ℝ × ℝ), (c1 * ω.1.1 + c2 * ω.1.2 + c3 * ω.2.1 + c4 * ω.2.2 + c0) ^ 2
        ∂(jointNoiseMeasure P) =
      (c1 * P.μv + c2 * P.μv + c3 * P.μw + c4 * P.μw + c0) ^ 2 +
        (c1 ^ 2 + c2 ^ 2) * P.σv ^ 2 + (c3 ^ 2 + c4 ^ 2) * P.σw ^ 2 := by
  have hint_all := integrable_four_affine_sq P c1 c2 c3 c4 c0
  rw [jointNoiseMeasure_def] at hint_all ⊢
  dsimp only at hint_all ⊢
  let pv := gaussianReal P.μv (Real.toNNReal (P.σv ^ 2))
  let pw := gaussianReal P.μw (Real.toNNReal (P.σw ^ 2))
  have hv_val : ((Real.toNNReal (P.σv ^ 2) : ℝ≥0) : ℝ) = P.σv ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hw_val : ((Real.toNNReal (P.σw ^ 2) : ℝ≥0) : ℝ) = P.σw ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  rw [integral_prod _ hint_all]
  simp_rw [show ∀ (v w : ℝ × ℝ),
      (c1 * v.1 + c2 * v.2 + c3 * w.1 + c4 * w.2 + c0) ^ 2 =
        (c3 * w.1 + c4 * w.2 + (c1 * v.1 + c2 * v.2 + c0)) ^ 2 by intro _ _; ring,
    integral_two_affine_sq]
  rw [integral_add
      (f := fun v : ℝ × ℝ ↦ (c3 * P.μw + c4 * P.μw + (c1 * v.1 + c2 * v.2 + c0)) ^ 2)
      (g := fun _ ↦ (c3 ^ 2 + c4 ^ 2) * ((Real.toNNReal (P.σw ^ 2) : ℝ≥0) : ℝ))
      (by convert integrable_two_affine_sq P.μv _ c1 c2 (c3 * P.μw + c4 * P.μw + c0) using 2
            with v; ring)
      (integrable_const _)]
  simp_rw [show ∀ v : ℝ × ℝ,
      (c3 * P.μw + c4 * P.μw + (c1 * v.1 + c2 * v.2 + c0)) ^ 2 =
        (c1 * v.1 + c2 * v.2 + (c3 * P.μw + c4 * P.μw + c0)) ^ 2 by intro _; ring,
    integral_two_affine_sq, integral_const]
  rw [hv_val, hw_val]
  simp only [probReal_univ, one_smul]
  ring

/-- The Bochner integral of `rolloutCost` under the actual 4D product Gaussian law
`jointNoiseMeasure P` equals `affineExpectedCost π P`. -/
theorem integral_rolloutCost_eq_affineExpectedCost (π : AffinePolicy2)
    (P : UnconstrainedMeanNoiseLaw) :
    ∫ ω, rolloutCost π ω.1.1 ω.1.2 ω.2.1 ω.2.2 ∂(jointNoiseMeasure P) =
      affineExpectedCost π P := by
  simp_rw [rolloutCost_eq_expanded]
  have h1 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((1 + π.k11) * ω.1.1 + ω.1.2 + (π.k00 + π.k10 + π.k11 * π.k00) * ω.2.1 +
        π.k11 * ω.2.2 + ((1 + π.k11) * π.q0 + π.q1)) ^ 2) (jointNoiseMeasure P) := by
    simpa [one_mul] using integrable_four_affine_sq P (1 + π.k11) 1
      (π.k00 + π.k10 + π.k11 * π.k00) π.k11 ((1 + π.k11) * π.q0 + π.q1)
  have h2 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (π.k00 * ω.2.1 + π.q0) ^ 2) (jointNoiseMeasure P) := by
    simpa [zero_mul, zero_add] using integrable_four_affine_sq P 0 0 π.k00 0 π.q0
  have h3 : Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (π.k11 * ω.1.1 + (π.k10 + π.k11 * π.k00) * ω.2.1 + π.k11 * ω.2.2 +
        (π.k11 * π.q0 + π.q1)) ^ 2) (jointNoiseMeasure P) := by
    simpa [zero_mul, add_zero] using integrable_four_affine_sq P π.k11 0
      (π.k10 + π.k11 * π.k00) π.k11 (π.k11 * π.q0 + π.q1)
  rw [integral_add
        (f := fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ((1 + π.k11) * ω.1.1 + ω.1.2 + (π.k00 + π.k10 + π.k11 * π.k00) * ω.2.1 +
            π.k11 * ω.2.2 + ((1 + π.k11) * π.q0 + π.q1)) ^ 2 +
          (π.k00 * ω.2.1 + π.q0) ^ 2)
        (g := fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
          (π.k11 * ω.1.1 + (π.k10 + π.k11 * π.k00) * ω.2.1 + π.k11 * ω.2.2 +
            (π.k11 * π.q0 + π.q1)) ^ 2)
        (h1.add h2) h3,
      integral_add
        (f := fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ((1 + π.k11) * ω.1.1 + ω.1.2 + (π.k00 + π.k10 + π.k11 * π.k00) * ω.2.1 +
            π.k11 * ω.2.2 + ((1 + π.k11) * π.q0 + π.q1)) ^ 2)
        (g := fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (π.k00 * ω.2.1 + π.q0) ^ 2)
        h1 h2]
  have i1 := integral_four_affine_sq P (1 + π.k11) 1 (π.k00 + π.k10 + π.k11 * π.k00)
    π.k11 ((1 + π.k11) * π.q0 + π.q1)
  have i2 := integral_four_affine_sq P 0 0 π.k00 0 π.q0
  have i3 := integral_four_affine_sq P π.k11 0 (π.k10 + π.k11 * π.k00)
    π.k11 (π.k11 * π.q0 + π.q1)
  simp only [one_mul, zero_mul, zero_add, add_zero] at i1 i2 i3
  rw [i1, i2, i3, affineExpectedCost_def]
  dsimp only
  ring

end AmbiguitySetAndExpectation

/-! ### 3. Maximin Value Equals `28` and Unique Inner Minimizer $\pi^\ast$ -/

section MaximinValue

/-- The worst-case maximin disturbance law $\mathbb{P}^\ast \in \mathcal{W}_{\mathcal{N}}^\odot$
with $\mu_v = \mu_w = 0$ and $\sigma_v = \sigma_w = 4$. -/
@[expose] def starNoiseLaw : UnconstrainedMeanNoiseLaw where
  μv := 0
  σv := 4
  μw := 0
  σw := 4
  hσv := by norm_num
  hσw := by norm_num
  hv_ball := by norm_num
  hw_ball := by norm_num

@[simp] theorem starNoiseLaw_μv : starNoiseLaw.μv = 0 := rfl
@[simp] theorem starNoiseLaw_σv : starNoiseLaw.σv = 4 := rfl
@[simp] theorem starNoiseLaw_μw : starNoiseLaw.μw = 0 := rfl
@[simp] theorem starNoiseLaw_σw : starNoiseLaw.σw = 4 := rfl

/-- Closed-form expected cost at $\pi^\ast$ for an arbitrary law
$P \in \mathcal{W}_{\mathcal{N}}^\odot$. -/
theorem affineExpectedCost_starPolicy_eq (P : UnconstrainedMeanNoiseLaw) :
    affineExpectedCost starPolicy P =
      25 / 8 * P.μv ^ 2 - 3 / 4 * P.μv * P.μw + 1 / 8 * P.μw ^ 2 +
        13 / 8 * P.σv ^ 2 + 1 / 8 * P.σw ^ 2 := by
  simp only [affineExpectedCost_def, starPolicy_k00, starPolicy_k10, starPolicy_k11,
    starPolicy_q0, starPolicy_q1]
  ring

/-- At $(\pi^\ast, \mathbb{P}^\ast)$, the expected cost is
$\mathcal{J}(\pi^\ast, \mathbb{P}^\ast) = 28$. -/
theorem affineExpectedCost_starPolicy_starNoiseLaw :
    affineExpectedCost starPolicy starNoiseLaw = 28 := by
  rw [affineExpectedCost_starPolicy_eq]
  simp only [starNoiseLaw_μv, starNoiseLaw_σv, starNoiseLaw_μw, starNoiseLaw_σw]
  norm_num

/-- Sum-of-squares decomposition of $\mathcal{J}(\pi, \mathbb{P}^\ast)$ around $\pi^\ast$. -/
theorem affineExpectedCost_starNoiseLaw_sos (π : AffinePolicy2) :
    affineExpectedCost π starNoiseLaw =
      28 + 64 * (π.k11 + 1 / 4) ^ 2 + 16 * π.k00 ^ 2 +
        16 * (π.k10 + π.k11 * π.k00) ^ 2 +
        16 * (π.k00 + π.k10 + π.k11 * π.k00) ^ 2 +
        π.q0 ^ 2 + (π.k11 * π.q0 + π.q1) ^ 2 + ((1 + π.k11) * π.q0 + π.q1) ^ 2 := by
  simp only [affineExpectedCost_def, starNoiseLaw_μv, starNoiseLaw_σv, starNoiseLaw_μw,
    starNoiseLaw_σw]
  ring

/-- Every affine policy $\pi \in \Pi_{\mathrm{aff}}$ incurs expected cost at least `28` under
$\mathbb{P}^\ast$. -/
theorem starPolicy_isLeast_starNoiseLaw (π : AffinePolicy2) :
    28 ≤ affineExpectedCost π starNoiseLaw := by
  rw [affineExpectedCost_starNoiseLaw_sos]
  suffices 0 ≤ 64 * (π.k11 + 1 / 4) ^ 2 + 16 * π.k00 ^ 2 +
      16 * (π.k10 + π.k11 * π.k00) ^ 2 +
      16 * (π.k00 + π.k10 + π.k11 * π.k00) ^ 2 +
      π.q0 ^ 2 + (π.k11 * π.q0 + π.q1) ^ 2 + ((1 + π.k11) * π.q0 + π.q1) ^ 2 by
    linarith
  positivity

/-- $\pi^\ast$ is the **unique** minimizer of $\mathcal{J}(\cdot, \mathbb{P}^\ast)$ over
$\Pi_{\mathrm{aff}}$. -/
theorem starPolicy_unique_minimizer_starNoiseLaw (π : AffinePolicy2) :
    affineExpectedCost π starNoiseLaw = 28 ↔ π = starPolicy := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ affineExpectedCost_starPolicy_starNoiseLaw⟩
  rw [affineExpectedCost_starNoiseLaw_sos] at h
  have hk11 : π.k11 = -(1 / 4) := by
    nlinarith [sq_nonneg (π.k11 + 1 / 4), sq_nonneg π.k00,
      sq_nonneg (π.k10 + π.k11 * π.k00), sq_nonneg (π.k00 + π.k10 + π.k11 * π.k00),
      sq_nonneg π.q0, sq_nonneg (π.k11 * π.q0 + π.q1), sq_nonneg ((1 + π.k11) * π.q0 + π.q1)]
  have hk00 : π.k00 = 0 := by
    nlinarith [sq_nonneg (π.k11 + 1 / 4), sq_nonneg π.k00,
      sq_nonneg (π.k10 + π.k11 * π.k00), sq_nonneg (π.k00 + π.k10 + π.k11 * π.k00),
      sq_nonneg π.q0, sq_nonneg (π.k11 * π.q0 + π.q1), sq_nonneg ((1 + π.k11) * π.q0 + π.q1)]
  have hk10 : π.k10 = 0 := by
    have hprod : π.k10 + π.k11 * π.k00 = 0 := by
      nlinarith [sq_nonneg (π.k11 + 1 / 4), sq_nonneg π.k00,
        sq_nonneg (π.k10 + π.k11 * π.k00), sq_nonneg (π.k00 + π.k10 + π.k11 * π.k00),
        sq_nonneg π.q0, sq_nonneg (π.k11 * π.q0 + π.q1), sq_nonneg ((1 + π.k11) * π.q0 + π.q1)]
    rw [hk00, mul_zero, add_zero] at hprod
    exact hprod
  have hq0 : π.q0 = 0 := by
    nlinarith [sq_nonneg (π.k11 + 1 / 4), sq_nonneg π.k00,
      sq_nonneg (π.k10 + π.k11 * π.k00), sq_nonneg (π.k00 + π.k10 + π.k11 * π.k00),
      sq_nonneg π.q0, sq_nonneg (π.k11 * π.q0 + π.q1), sq_nonneg ((1 + π.k11) * π.q0 + π.q1)]
  have hq1 : π.q1 = 0 := by
    have hqprod : π.k11 * π.q0 + π.q1 = 0 := by
      nlinarith [sq_nonneg (π.k11 + 1 / 4), sq_nonneg π.k00,
        sq_nonneg (π.k10 + π.k11 * π.k00), sq_nonneg (π.k00 + π.k10 + π.k11 * π.k00),
        sq_nonneg π.q0, sq_nonneg (π.k11 * π.q0 + π.q1), sq_nonneg ((1 + π.k11) * π.q0 + π.q1)]
    rw [hq0, mul_zero, zero_add] at hqprod
    exact hqprod
  ext <;> simp [hk00, hk10, hk11, hq0, hq1]

/-- Mean-compensating affine policy with gains $(0, 0, -1/4)$ and offsets
$q_0 = -\frac{2}{3} \mu_v$, $q_1 = -\frac{7}{12} \mu_v + \frac{1}{4} \mu_w$. -/
@[expose] def meanCancelingPolicy (P : UnconstrainedMeanNoiseLaw) : AffinePolicy2 where
  k00 := 0
  k10 := 0
  k11 := -(1 / 4)
  q0 := -(2 / 3) * P.μv
  q1 := -(7 / 12) * P.μv + (1 / 4) * P.μw

/-- Exact expected cost of `meanCancelingPolicy P` under $P$. -/
theorem affineExpectedCost_meanCancelingPolicy_eq (P : UnconstrainedMeanNoiseLaw) :
    affineExpectedCost (meanCancelingPolicy P) P =
      4 / 3 * P.μv ^ 2 + 13 / 8 * P.σv ^ 2 + 1 / 8 * P.σw ^ 2 := by
  simp only [affineExpectedCost_def, meanCancelingPolicy]
  ring

/-- For every $P \in \mathcal{W}_{\mathcal{N}}^\odot$, the infimum over $\Pi_{\mathrm{aff}}$ is at
most `28`, witnessed by `meanCancelingPolicy P`. -/
theorem affineExpectedCost_meanCancelingPolicy_le_twentyEight (P : UnconstrainedMeanNoiseLaw) :
    affineExpectedCost (meanCancelingPolicy P) P ≤ 28 := by
  rw [affineExpectedCost_meanCancelingPolicy_eq]
  have hσv_le : P.σv ≤ 4 := by
    nlinarith [P.hv_ball, sq_nonneg P.μv]
  have hσw_le : P.σw ≤ 4 := by
    nlinarith [P.hw_ball, sq_nonneg P.μw]
  have hw_term : 1 / 8 * P.σw ^ 2 ≤ 2 := by
    nlinarith [P.hσw, hσw_le]
  have hv_term : 4 / 3 * P.μv ^ 2 + 13 / 8 * P.σv ^ 2 ≤ 26 := by
    nlinarith [P.hv_ball, P.hσv, hσv_le]
  linarith

/-- **Maximin value theorem**:
$\max_{P \in \mathcal{W}_{\mathcal{N}}^\odot} \inf_{\pi \in \Pi_{\mathrm{aff}}}
\mathcal{J}(\pi, P) = 28$, attained at $\mathbb{P}^\ast$. -/
theorem maximin_value_eq_twentyEight :
    IsGreatest
      {v : ℝ | ∃ P : UnconstrainedMeanNoiseLaw,
        IsGLB (Set.range fun π : AffinePolicy2 ↦ affineExpectedCost π P) v} 28 := by
  refine ⟨⟨starNoiseLaw, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨π, rfl⟩
      exact starPolicy_isLeast_starNoiseLaw π
    · intro b hb
      rw [← affineExpectedCost_starPolicy_starNoiseLaw]
      exact hb ⟨starPolicy, rfl⟩
  · rintro v ⟨P, hv⟩
    exact hv.1 ⟨meanCancelingPolicy P, rfl⟩ |>.trans
      (affineExpectedCost_meanCancelingPolicy_le_twentyEight P)

end MaximinValue

/-! ### 4. Strict Deviation at $\mathbb{P}'$ and Non-Existence of Nash Equilibrium -/

section NonExistenceOfNashEquilibrium

/-- The feasible nonzero-mean Gaussian disturbance law
$\mathbb{P}' \in \mathcal{W}_{\mathcal{N}}^\odot$ with
$\mu_v = 3$, $\mu_w = -1$, $\sigma_v = 1$, $\sigma_w = 3$. -/
@[expose] def deviationNoiseLaw : UnconstrainedMeanNoiseLaw where
  μv := 3
  σv := 1
  μw := -1
  σw := 3
  hσv := by norm_num
  hσw := by norm_num
  hv_ball := by norm_num
  hw_ball := by norm_num

@[simp] theorem deviationNoiseLaw_μv : deviationNoiseLaw.μv = 3 := rfl
@[simp] theorem deviationNoiseLaw_σv : deviationNoiseLaw.σv = 1 := rfl
@[simp] theorem deviationNoiseLaw_μw : deviationNoiseLaw.μw = -1 := rfl
@[simp] theorem deviationNoiseLaw_σw : deviationNoiseLaw.σw = 3 := rfl

/-- At $(\pi^\ast, \mathbb{P}')$, the expected cost is
$\mathcal{J}(\pi^\ast, \mathbb{P}') = 33.25 = 133 / 4 > 28$. -/
theorem affineExpectedCost_starPolicy_deviationNoiseLaw :
    affineExpectedCost starPolicy deviationNoiseLaw = 133 / 4 ∧
      (28 : ℝ) < affineExpectedCost starPolicy deviationNoiseLaw := by
  have heq : affineExpectedCost starPolicy deviationNoiseLaw = 133 / 4 := by
    rw [affineExpectedCost_starPolicy_eq]
    simp only [deviationNoiseLaw_μv, deviationNoiseLaw_σv, deviationNoiseLaw_μw,
      deviationNoiseLaw_σw]
    norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Saddle-point (Nash equilibrium) condition on
$\Pi_{\mathrm{aff}} \times \mathcal{W}_{\mathcal{N}}^\odot$:
$\mathcal{J}(\pi, P') \le \mathcal{J}(\pi, P) \le \mathcal{J}(\pi', P)$ for all
$(\pi', P') \in \Pi_{\mathrm{aff}} \times \mathcal{W}_{\mathcal{N}}^\odot$. -/
def IsAffineGaussianNashEquilibrium (π : AffinePolicy2) (P : UnconstrainedMeanNoiseLaw) : Prop :=
  (∀ π' : AffinePolicy2, affineExpectedCost π P ≤ affineExpectedCost π' P) ∧
    (∀ P' : UnconstrainedMeanNoiseLaw, affineExpectedCost π P' ≤ affineExpectedCost π P)

theorem isAffineGaussianNashEquilibrium_def (π : AffinePolicy2) (P : UnconstrainedMeanNoiseLaw) :
    IsAffineGaussianNashEquilibrium π P ↔
      (∀ π' : AffinePolicy2, affineExpectedCost π P ≤ affineExpectedCost π' P) ∧
        (∀ P' : UnconstrainedMeanNoiseLaw, affineExpectedCost π P' ≤ affineExpectedCost π P) :=
  Iff.rfl

/-- **Main Counterexample Theorem (Section II.D)**: No Nash equilibrium exists in
$\Pi_{\mathrm{aff}} \times \mathcal{W}_{\mathcal{N}}^\odot$. -/
theorem no_nash_equilibrium_nonzero_mean :
    ¬ ∃ (π : AffinePolicy2) (P : UnconstrainedMeanNoiseLaw),
      IsAffineGaussianNashEquilibrium π P := by
  rintro ⟨π, P, hmin, hmax⟩
  have hle_28 : affineExpectedCost π P ≤ 28 :=
    (hmin (meanCancelingPolicy P)).trans (affineExpectedCost_meanCancelingPolicy_le_twentyEight P)
  have hge_28 : 28 ≤ affineExpectedCost π starNoiseLaw :=
    starPolicy_isLeast_starNoiseLaw π
  have hstar_le : affineExpectedCost π starNoiseLaw ≤ affineExpectedCost π P :=
    hmax starNoiseLaw
  have hπ_star : π = starPolicy :=
    (starPolicy_unique_minimizer_starNoiseLaw π).mp (by linarith)
  have hP_val : affineExpectedCost starPolicy P = 28 := by
    rw [← hπ_star]
    linarith
  have hdev := affineExpectedCost_starPolicy_deviationNoiseLaw.2
  have hdev_le : affineExpectedCost starPolicy deviationNoiseLaw ≤
      affineExpectedCost starPolicy P := by
    rw [← hπ_star]
    exact hmax deviationNoiseLaw
  linarith

end NonExistenceOfNashEquilibrium

end Papers.arxiv_2410_22826
end
