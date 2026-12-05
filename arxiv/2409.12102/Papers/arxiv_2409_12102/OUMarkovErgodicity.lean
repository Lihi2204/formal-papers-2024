module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2409_12102.OUMatrixTheory

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Ornstein–Uhlenbeck Markov Transition Kernel, Stationary Uniqueness, and Foster–Lyapunov Drift

This module formalizes the Markov-semigroup and Foster–Lyapunov components of Chapter 3,
Theorem 3.6 (`\label{thm: OU Process Ergodicity}`) of Vivek Kaushik, *Cyclicity Analysis of the
Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`):

1. **Finite-horizon Gramian–stationary covariance identity**: for Hurwitz-stable `-B` and any
   `t : ℝ`,
   `ouGreen B t * ouStationaryCov B Σ * (ouGreen B t)ᵀ + continuousControllabilityGramian (-B) Σ t =
     ouStationaryCov B Σ`,
   together with asymptotic convergence `continuousControllabilityGramian (-B) Σ t →
   ouStationaryCov B Σ` as `t → ∞`.
2. **OU Markov transition kernel, stationary Gaussian invariance, and uniqueness**: defines
   `ouTransitionKernel B Σ t x` as `N(G(t) x, W_t)`, defines `IsOUInvariantMeasure B Σ μ`, proves
   that `multivariateGaussian 0 (ouStationaryCov B Σ)` is an invariant probability measure, and
   proves via characteristic functions (`charFun` and `Measure.ext_of_charFun`) that it is the
   *unique* invariant probability measure whenever `-B` is Hurwitz-stable.
3. **Fréchet-derivative OU generator and Foster–Lyapunov drift condition**: defines `ouHessian`,
   `ouGenerator`, and `fosterLyapunovFun`, computes the gradient and Hessian of the quadratic
   Lyapunov function `V(z) = zᵀ P z` via `fderiv`, and establishes the Foster–Lyapunov drift
   inequality (`fosterLyapunov_condition_ou`) outside `U = B(0, √(3 tr(P) tr(D)))`.

## Main declarations

- **Gramian identity**: `ouGreen_mul_ouStationaryCov_add_gramian`,
  `tendsto_continuousControllabilityGramian_atTop`.
- **OU Markov kernel & stationary uniqueness**: `ouTransitionKernel`, `ouTransitionKernel_def`,
  `ouStationaryLaw`, `ouStationaryLaw_def`, `IsOUInvariantMeasure`, `isOUInvariantMeasure_def`,
  `isOUInvariantMeasure_iff`, `isOUInvariantMeasure_iff_bind_eq`,
  `charFun_ouTransitionKernel`, `charFun_bind_ouTransitionKernel`,
  `isOUInvariantMeasure_ouStationaryLaw`, `eq_ouStationaryLaw_of_isOUInvariantMeasure`.
- **Generator & Foster–Lyapunov drift**: `ouHessian`, `ouHessian_def`, `ouHessian_apply`,
  `ouGenerator`, `ouGenerator_def`, `fosterLyapunovFun`, `fosterLyapunovFun_def`,
  `fosterLyapunovFun_nonneg`, `contDiff_fosterLyapunovFun`, `fderiv_fosterLyapunovFun`,
  `ouHessian_fosterLyapunovFun`, `fosterLyapunov_condition_ou`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.2, Theorem 3.6 `\label{thm: OU Process Ergodicity}`, eqs. (3.16)–(3.21)).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix MatrixOrder
open Complex Filter Matrix MeasureTheory ProbabilityTheory Topology

/-! ### 1. Finite-Horizon Gramian and Stationary Covariance Identity -/

section GramianIdentity

private lemma ouGreen_eq_exp_smul_neg {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    ouGreen B t = NormedSpace.exp (t • (-B)) := by
  rw [ouGreen_def, neg_smul, smul_neg]

private lemma commute_neg_ouGreen {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Commute (-B) (ouGreen B t) := by
  rw [ouGreen_eq_exp_smul_neg]
  exact ((Commute.refl (-B)).smul_right t).exp_right

/-- **Finite-horizon Gramian–stationary covariance identity**: for Hurwitz-stable `-B` and any
`t : ℝ`,
`ouGreen B t * ouStationaryCov B Σ * (ouGreen B t)ᵀ + continuousControllabilityGramian (-B) Σ t =
  ouStationaryCov B Σ`. -/
theorem ouGreen_mul_ouStationaryCov_add_gramian {N M : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) :
    ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ +
      Matrix.continuousControllabilityGramian (-B) S t = ouStationaryCov B S := by
  refine hB.eq_of_mul_add_mul_transpose_eq ?_
  have hcomm : (-B) * ouGreen B t = ouGreen B t * (-B) := (commute_neg_ouGreen B t).eq
  have hcommT : (ouGreen B t)ᵀ * (-B)ᵀ = (-B)ᵀ * (ouGreen B t)ᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hcomm
  have hlyap : (-B) * ouStationaryCov B S + ouStationaryCov B S * (-B)ᵀ = -(S * Sᵀ) := by
    have h1 := lyapunov_ouStationaryCov hB S
    have h2 : (2 : ℝ) • ouDiffusion S = S * Sᵀ := by
      rw [ouDiffusion_def, smul_smul]; norm_num
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, h1, h2]
  have hpart1 :
      (-B) * (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) +
        (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) * (-B)ᵀ =
        -(ouGreen B t * (S * Sᵀ) * (ouGreen B t)ᵀ) := by
    calc
      (-B) * (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) +
          (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) * (-B)ᵀ
        = ((-B) * ouGreen B t) * ouStationaryCov B S * (ouGreen B t)ᵀ +
            ouGreen B t * ouStationaryCov B S * ((ouGreen B t)ᵀ * (-B)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = ouGreen B t * ((-B) * ouStationaryCov B S + ouStationaryCov B S * (-B)ᵀ) *
            (ouGreen B t)ᵀ := by
          rw [hcomm, hcommT]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = -(ouGreen B t * (S * Sᵀ) * (ouGreen B t)ᵀ) := by
          rw [hlyap, Matrix.mul_neg, Matrix.neg_mul]
  have hpart2 :
      (-B) * Matrix.continuousControllabilityGramian (-B) S t +
        Matrix.continuousControllabilityGramian (-B) S t * (-B)ᵀ =
        ouGreen B t * (S * Sᵀ) * (ouGreen B t)ᵀ - S * Sᵀ := by
    rw [Matrix.mul_continuousControllabilityGramian_add_mul_transpose (-B) S t,
      ouGreen_eq_exp_smul_neg, ← Matrix.exp_transpose, Matrix.transpose_smul]
  calc
    (-B) * (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ +
        Matrix.continuousControllabilityGramian (-B) S t) +
      (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ +
        Matrix.continuousControllabilityGramian (-B) S t) * (-B)ᵀ
      = ((-B) * (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) +
          (ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) * (-B)ᵀ) +
        ((-B) * Matrix.continuousControllabilityGramian (-B) S t +
          Matrix.continuousControllabilityGramian (-B) S t * (-B)ᵀ) := by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
    _ = -(ouGreen B t * (S * Sᵀ) * (ouGreen B t)ᵀ) +
          (ouGreen B t * (S * Sᵀ) * (ouGreen B t)ᵀ - S * Sᵀ) := by rw [hpart1, hpart2]
    _ = (-B) * ouStationaryCov B S + ouStationaryCov B S * (-B)ᵀ := by
        rw [hlyap]
        abel

/-- As `t → +∞`, the finite-horizon controllability Gramian
`continuousControllabilityGramian (-B) Σ t` converges to `ouStationaryCov B Σ`. -/
theorem tendsto_continuousControllabilityGramian_atTop {N M : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    Tendsto (Matrix.continuousControllabilityGramian (-B) S) atTop
      (𝓝 (ouStationaryCov B S)) := by
  rw [ouStationaryCov_eq_infiniteControllabilityGramian]
  exact hB.tendsto_continuousControllabilityGramian S

end GramianIdentity

/-! ### 2. OU Markov Transition Kernel, Stationary Gaussian Invariance, and Uniqueness -/

section MarkovInvarianceAndUniqueness

/-- The Ornstein–Uhlenbeck Markov transition kernel `P_t(x, ·) = N(G(t) x, W_t)` on
`EuclideanSpace ℝ (Fin N)`. -/
@[expose] def ouTransitionKernel {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 (ouGreen B t *ᵥ x.ofLp))
    (Matrix.continuousControllabilityGramian (-B) S t)

/-- Definitional unfolding of `ouTransitionKernel`. -/
theorem ouTransitionKernel_def {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ouTransitionKernel B S t x =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (ouGreen B t *ᵥ x.ofLp))
        (Matrix.continuousControllabilityGramian (-B) S t) := rfl

instance instIsProbabilityMeasure_ouTransitionKernel {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsProbabilityMeasure (ouTransitionKernel B S t x) := by
  rw [ouTransitionKernel_def]
  infer_instance

/-- Measurability of the OU transition kernel `x ↦ ouTransitionKernel B Σ t x`. -/
theorem measurable_ouTransitionKernel {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) :
    Measurable (ouTransitionKernel B S t) := by
  have hmean : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦
      WithLp.toLp 2 (ouGreen B t *ᵥ x.ofLp) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      ((Matrix.mulVecLin (ouGreen B t)).toContinuousLinearMap.continuous.comp
        (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearEquiv.continuous)
  have hpair : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦
      (WithLp.toLp 2 (ouGreen B t *ᵥ x.ofLp),
        Matrix.continuousControllabilityGramian (-B) S t) :=
    (hmean.prodMk continuous_const).measurable
  exact ProbabilityTheory.measurable_multivariateGaussian.comp hpair

private lemma isFiniteMeasure_bind_ouTransitionKernel {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ] (t : ℝ) :
    IsFiniteMeasure (μ.bind (ouTransitionKernel B S t)) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ (measurable_ouTransitionKernel B S t).aemeasurable]
  simp only [measure_univ, lintegral_const, one_mul]
  exact measure_lt_top μ Set.univ

/-- The centered stationary Gaussian law `N(0, ouStationaryCov B Σ)` of the OU process. -/
@[expose] def ouStationaryLaw {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  ProbabilityTheory.multivariateGaussian 0 (ouStationaryCov B S)

/-- Definitional unfolding of `ouStationaryLaw`. -/
theorem ouStationaryLaw_def {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    ouStationaryLaw B S = ProbabilityTheory.multivariateGaussian 0 (ouStationaryCov B S) := rfl

instance instIsProbabilityMeasure_ouStationaryLaw {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) :
    IsProbabilityMeasure (ouStationaryLaw B S) := by
  rw [ouStationaryLaw_def]
  infer_instance

/-- A probability measure `μ` on `EuclideanSpace ℝ (Fin N)` is an invariant (stationary)
distribution for the Ornstein–Uhlenbeck semigroup `(ouTransitionKernel B Σ t)_{t ≥ 0}` if
`∫⁻ x, ouTransitionKernel B Σ t x s ∂μ = μ s` for all `t ≥ 0` and measurable sets `s`. -/
@[expose] def IsOUInvariantMeasure {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ t : ℝ, 0 ≤ t → ∀ s : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet s →
    ∫⁻ x, ouTransitionKernel B S t x s ∂μ = μ s

/-- Definitional equality for `IsOUInvariantMeasure`. -/
theorem isOUInvariantMeasure_def {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    IsOUInvariantMeasure B S μ =
      (IsProbabilityMeasure μ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ s : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet s →
          ∫⁻ x, ouTransitionKernel B S t x s ∂μ = μ s) := rfl

/-- Expanded equivalence for `IsOUInvariantMeasure`. -/
@[simp, grind =]
theorem isOUInvariantMeasure_iff {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    IsOUInvariantMeasure B S μ ↔
      IsProbabilityMeasure μ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet s →
        ∫⁻ x, ouTransitionKernel B S t x s ∂μ = μ s := Iff.rfl

/-- Characterization of `IsOUInvariantMeasure` via measure-kernel composition `μ.bind`. -/
theorem isOUInvariantMeasure_iff_bind_eq {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    IsOUInvariantMeasure B S μ ↔
      IsProbabilityMeasure μ ∧ ∀ t : ℝ, 0 ≤ t → μ.bind (ouTransitionKernel B S t) = μ := by
  refine ⟨fun ⟨hprob, hinv⟩ ↦ ⟨hprob, fun t ht ↦ ?_⟩,
    fun ⟨hprob, hbind⟩ ↦ ⟨hprob, fun t ht s hs ↦ ?_⟩⟩
  · refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs (measurable_ouTransitionKernel B S t).aemeasurable]
    exact hinv t ht s hs
  · rw [← Measure.bind_apply hs (measurable_ouTransitionKernel B S t).aemeasurable, hbind t ht]

/-- Characteristic function of the OU Markov transition kernel `ouTransitionKernel B Σ t x` for
`0 ≤ t`. -/
theorem charFun_ouTransitionKernel {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    charFun (ouTransitionKernel B S t x) ξ =
      Complex.exp (Complex.ofReal (inner ℝ ξ (WithLp.toLp 2 (ouGreen B t *ᵥ x.ofLp))) * Complex.I -
        (ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) / 2) := by
  rw [ouTransitionKernel_def,
    ProbabilityTheory.charFun_multivariateGaussian
      (Matrix.posSemidef_continuousControllabilityGramian (-B) S ht) ξ]

private lemma inner_ouGreen_mulVec_eq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    inner ℝ ξ (WithLp.toLp 2 (ouGreen B t *ᵥ x.ofLp)) =
      inner ℝ x (WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ i : Fin N, (ouGreen B t *ᵥ x.ofLp) i * ξ.ofLp i
      = ξ.ofLp ⬝ᵥ (ouGreen B t *ᵥ x.ofLp) := by
        simp only [dotProduct, mul_comm]
    _ = (ξ.ofLp ᵥ* ouGreen B t) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
    _ = ((ouGreen B t)ᵀ *ᵥ ξ.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_transpose]
    _ = ∑ i : Fin N, ((ouGreen B t)ᵀ *ᵥ ξ.ofLp) i * x.ofLp i := rfl

/-- Characteristic function of the one-step evolved law `μ.bind (ouTransitionKernel B Σ t)` for
any finite measure `μ` and `0 ≤ t`. -/
theorem charFun_bind_ouTransitionKernel {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin N)) :
    charFun (μ.bind (ouTransitionKernel B S t)) ξ =
      Complex.exp
        (-((ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) / 2)) *
        charFun μ (WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)) := by
  have hK : AEMeasurable (ouTransitionKernel B S t) μ :=
    (measurable_ouTransitionKernel B S t).aemeasurable
  have hfin : IsFiniteMeasure (μ.bind (ouTransitionKernel B S t)) :=
    isFiniteMeasure_bind_ouTransitionKernel B S μ t
  have hf_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (Complex.ofReal (inner ℝ y ξ) * Complex.I))
      (μ.bind (ouTransitionKernel B S t)) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun y ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp]
      simp [mul_comm]
  rw [charFun_apply, Measure.integral_bind hK hf_int]
  have h_inner (x : EuclideanSpace ℝ (Fin N)) :
      (∫ y, Complex.exp (Complex.ofReal (inner ℝ y ξ) * Complex.I)
        ∂ouTransitionKernel B S t x) =
        Complex.exp
          (-((ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) / 2)) *
          Complex.exp
            (Complex.ofReal (inner ℝ x (WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp))) *
              Complex.I) := by
    rw [← charFun_apply, charFun_ouTransitionKernel B S ht x ξ, inner_ouGreen_mulVec_eq,
      sub_eq_neg_add, Complex.exp_add]
  simp_rw [h_inner]
  rw [integral_const_mul, ← charFun_apply]

/-- **Existence of stationary Gaussian law (Chapter 3, Theorem 3.6)**: under `(-B).IsHurwitzStable`,
the centered Gaussian distribution `ouStationaryLaw B Σ = N(0, ouStationaryCov B Σ)` is an
invariant probability measure of the Ornstein–Uhlenbeck transition semigroup. -/
theorem isOUInvariantMeasure_ouStationaryLaw {N M : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    IsOUInvariantMeasure B S (ouStationaryLaw B S) := by
  rw [isOUInvariantMeasure_iff_bind_eq]
  refine ⟨inferInstance, fun t ht ↦ ?_⟩
  have hfin : IsFiniteMeasure (ouStationaryLaw B S) := inferInstance
  have hfin_bind : IsFiniteMeasure ((ouStationaryLaw B S).bind (ouTransitionKernel B S t)) :=
    isFiniteMeasure_bind_ouTransitionKernel B S (ouStationaryLaw B S) t
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_bind_ouTransitionKernel B S ht ξ, ouStationaryLaw_def,
    ProbabilityTheory.charFun_multivariateGaussian (posSemidef_ouStationaryCov B S),
    ProbabilityTheory.charFun_multivariateGaussian (posSemidef_ouStationaryCov B S)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  have hquad :
      (((ouGreen B t)ᵀ *ᵥ ξ.ofLp) ⬝ᵥ (ouStationaryCov B S *ᵥ ((ouGreen B t)ᵀ *ᵥ ξ.ofLp))) =
        ξ.ofLp ⬝ᵥ ((ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) *ᵥ ξ.ofLp) := by
    calc
      ((ouGreen B t)ᵀ *ᵥ ξ.ofLp) ⬝ᵥ (ouStationaryCov B S *ᵥ ((ouGreen B t)ᵀ *ᵥ ξ.ofLp))
        = (ξ.ofLp ᵥ* ouGreen B t) ⬝ᵥ (ouStationaryCov B S *ᵥ ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)) := by
            rw [← Matrix.mulVec_transpose]
      _ = ξ.ofLp ⬝ᵥ (ouGreen B t *ᵥ (ouStationaryCov B S *ᵥ ((ouGreen B t)ᵀ *ᵥ ξ.ofLp))) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
      _ = ξ.ofLp ⬝ᵥ ((ouGreen B t * ouStationaryCov B S * (ouGreen B t)ᵀ) *ᵥ ξ.ofLp) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsum :
      ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp +
        (((ouGreen B t)ᵀ *ᵥ ξ.ofLp) ⬝ᵥ (ouStationaryCov B S *ᵥ ((ouGreen B t)ᵀ *ᵥ ξ.ofLp))) =
        ξ.ofLp ⬝ᵥ ouStationaryCov B S *ᵥ ξ.ofLp := by
    rw [hquad, add_comm, ← dotProduct_add, ← Matrix.add_mulVec,
      ouGreen_mul_ouStationaryCov_add_gramian hB S t]
  have hsumC :
      ((ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) : ℂ) +
        ((((ouGreen B t)ᵀ *ᵥ ξ.ofLp) ⬝ᵥ
          (ouStationaryCov B S *ᵥ ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)) : ℝ) : ℂ) =
        ((ξ.ofLp ⬝ᵥ ouStationaryCov B S *ᵥ ξ.ofLp : ℝ) : ℂ) := by
    exact_mod_cast hsum
  linear_combination -hsumC / 2

/-- **Uniqueness of stationary Gaussian law (Chapter 3, Theorem 3.6)**: under
`(-B).IsHurwitzStable`, every invariant probability measure `μ` of the Ornstein–Uhlenbeck
transition semigroup coincides with `ouStationaryLaw B Σ = N(0, ouStationaryCov B Σ)`. -/
theorem eq_ouStationaryLaw_of_isOUInvariantMeasure {N M : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    (S : Matrix (Fin N) (Fin M) ℝ) {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : IsOUInvariantMeasure B S μ) :
    μ = ouStationaryLaw B S := by
  obtain ⟨hprob, hbind⟩ := (isOUInvariantMeasure_iff_bind_eq B S μ).mp hμ
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hconst : ∀ᶠ t : ℝ in atTop,
      Complex.exp
        (-((ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) / 2)) *
        charFun μ (WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)) = charFun μ ξ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← charFun_bind_ouTransitionKernel B S ht ξ, hbind t ht]
  have hgreen_lim :
      Tendsto (fun t : ℝ ↦ WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ouGreen B t) atTop (𝓝 0) := by
      simpa only [ouGreen_eq_exp_smul_neg] using hB.tendsto_exp_smul_atTop_zero
    let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
      { toFun := fun A ↦ WithLp.toLp 2 (Aᵀ *ᵥ ξ.ofLp)
        map_add' := fun A₁ A₂ ↦ by
          ext i; simp [Matrix.transpose_add, Matrix.add_mulVec]
        map_smul' := fun c A ↦ by
          ext i; simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
    have hL0 : L 0 = 0 := map_zero L
    have hcont : Continuous L := L.continuous_of_finiteDimensional
    have hcomp := (hcont.tendsto 0).comp h1
    rw [hL0] at hcomp
    exact hcomp
  have hcf_lim :
      Tendsto (fun t : ℝ ↦ charFun μ (WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp))) atTop (𝓝 1) := by
    have h0 : charFun μ 0 = 1 := by simp [charFun_zero]
    rw [← h0]
    exact (continuous_charFun.tendsto 0).comp hgreen_lim
  have hgram_lim :
      Tendsto (fun t : ℝ ↦
        Complex.exp
          (-((ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) / 2)))
        atTop
        (𝓝 (Complex.exp (-((ξ.ofLp ⬝ᵥ ouStationaryCov B S *ᵥ ξ.ofLp : ℝ) / 2)))) := by
    let Q : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun W ↦ ξ.ofLp ⬝ᵥ W *ᵥ ξ.ofLp
        map_add' := fun W₁ W₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c W ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hq_cont : Continuous fun W : Matrix (Fin N) (Fin N) ℝ ↦
        Complex.exp (-(((ξ.ofLp ⬝ᵥ W *ᵥ ξ.ofLp : ℝ) : ℂ) / 2)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp Q.continuous_of_finiteDimensional).div_const 2).neg)
    exact (hq_cont.tendsto (ouStationaryCov B S)).comp
      (tendsto_continuousControllabilityGramian_atTop hB S)
  have hlim :
      Tendsto (fun t : ℝ ↦
        Complex.exp
          (-((ξ.ofLp ⬝ᵥ Matrix.continuousControllabilityGramian (-B) S t *ᵥ ξ.ofLp : ℝ) / 2)) *
          charFun μ (WithLp.toLp 2 ((ouGreen B t)ᵀ *ᵥ ξ.ofLp)))
        atTop
        (𝓝 (Complex.exp (-((ξ.ofLp ⬝ᵥ ouStationaryCov B S *ᵥ ξ.ofLp : ℝ) / 2)))) := by
    simpa only [mul_one] using hgram_lim.mul hcf_lim
  rw [tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hconst)) hlim,
    ouStationaryLaw_def,
    ProbabilityTheory.charFun_multivariateGaussian (posSemidef_ouStationaryCov B S)]
  simp [sub_eq_neg_add]

end MarkovInvarianceAndUniqueness

/-! ### 3. Fréchet-Derivative OU Infinitesimal Generator and Foster–Lyapunov Drift -/

section GeneratorAndFosterLyapunov

/-- The Hessian matrix `∇²f(z)` of a scalar function `f : EuclideanSpace ℝ (Fin N) → ℝ`,
defined via the second Fréchet derivative `fderiv` along standard basis vectors. -/
@[expose] def ouHessian {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1)

/-- Definitional unfolding of `ouHessian`. -/
theorem ouHessian_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    ouHessian f z = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single i 1) := rfl

/-- Coordinate evaluation of `ouHessian`. -/
@[simp, grind =]
theorem ouHessian_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ouHessian f z i j =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single i 1) := rfl

/-- The Ornstein–Uhlenbeck infinitesimal generator (Chapter 3, Theorem 3.6, eq. (3.18)):
`(ℒ f)(z) = -(∇f(z))ᵀ (B z) + tr(∇²f(z) D)`. -/
@[expose] def ouGenerator {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(fderiv ℝ f z (WithLp.toLp 2 (B *ᵥ z.ofLp))) + (ouHessian f z * D).trace

/-- Definitional unfolding of `ouGenerator`. -/
theorem ouGenerator_def {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    ouGenerator B D f z =
      -(fderiv ℝ f z (WithLp.toLp 2 (B *ᵥ z.ofLp))) + (ouHessian f z * D).trace := rfl

/-- The quadratic Foster–Lyapunov function `V(z) = zᵀ P z` on `EuclideanSpace ℝ (Fin N)`. -/
@[expose] def fosterLyapunovFun {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  z.ofLp ⬝ᵥ (P *ᵥ z.ofLp)

/-- Definitional unfolding of `fosterLyapunovFun`. -/
theorem fosterLyapunovFun_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    fosterLyapunovFun P z = z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) := rfl

/-- Nonnegativity of `fosterLyapunovFun P` when `P` is positive semidefinite. -/
theorem fosterLyapunovFun_nonneg {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ fosterLyapunovFun P z := by
  rw [fosterLyapunovFun_def]
  simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 z.ofLp

private def fosterBilinear {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ u.ofLp ⬝ᵥ (P *ᵥ v.ofLp)
          map_add' := fun v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ by ext v; simp [smul_dotProduct] }
    (‖P.toEuclideanLin.toContinuousLinearMap‖)
    (fun u v ↦ by
      have hinner : u.ofLp ⬝ᵥ (P *ᵥ v.ofLp) =
          inner ℝ u (P.toEuclideanLin.toContinuousLinearMap v) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      change |u.ofLp ⬝ᵥ (P *ᵥ v.ofLp)| ≤ ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ * ‖v‖
      rw [hinner]
      calc
        |inner ℝ u (P.toEuclideanLin.toContinuousLinearMap v)| ≤
            ‖u‖ * ‖P.toEuclideanLin.toContinuousLinearMap v‖ :=
          abs_real_inner_le_norm u (P.toEuclideanLin.toContinuousLinearMap v)
        _ ≤ ‖u‖ * (‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (P.toEuclideanLin.toContinuousLinearMap.le_opNorm v)
            (norm_nonneg u)
        _ = ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ * ‖v‖ := by ring)

private lemma fosterBilinear_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    fosterBilinear P u v = u.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := rfl

private lemma dotProduct_symm_mulVec {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsSymm)
    (u v : Fin N → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  calc
    u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (P *ᵥ u) := by rw [hP.eq, dotProduct_comm]

/-- Smoothness (`ContDiff ℝ ⊤`) of the quadratic Foster–Lyapunov function. -/
theorem contDiff_fosterLyapunovFun {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    ContDiff ℝ ⊤ (fosterLyapunovFun P) := by
  have hbil : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      fosterBilinear P p.1 p.2) :=
    (fosterBilinear P).isBoundedBilinearMap.contDiff
  exact hbil.comp (contDiff_id.prodMk contDiff_id)

/-- Fréchet derivative of `fosterLyapunovFun P` for a symmetric matrix `P`:
`fderiv ℝ (fosterLyapunovFun P) z v = (2 • (P *ᵥ z.ofLp)) ⬝ᵥ v.ofLp`. -/
theorem fderiv_fosterLyapunovFun {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsSymm)
    (z v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fosterLyapunovFun P) z v = ((2 : ℝ) • (P *ᵥ z.ofLp)) ⬝ᵥ v.ofLp := by
  have h1 := (fosterBilinear P).isBoundedBilinearMap.hasFDerivAt (z, z)
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ (x, x))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_id z)
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ fosterBilinear P x x)
      (((fosterBilinear P).isBoundedBilinearMap.deriv (z, z)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) z :=
    HasFDerivAt.comp (g := fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      fosterBilinear P p.1 p.2) (f := fun x : EuclideanSpace ℝ (Fin N) ↦ (x, x)) z h1 h2
  change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ fosterBilinear P x x) z v = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, fosterBilinear_apply]
  rw [dotProduct_symm_mulVec hP z.ofLp v.ofLp, dotProduct_comm (v.ofLp) (P *ᵥ z.ofLp),
    smul_dotProduct, smul_eq_mul, two_mul]

/-- Hessian matrix of `fosterLyapunovFun P` for a symmetric matrix `P`:
`ouHessian (fosterLyapunovFun P) z = 2 • P`. -/
theorem ouHessian_fosterLyapunovFun {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsSymm)
    (z : EuclideanSpace ℝ (Fin N)) :
    ouHessian (fosterLyapunovFun P) z = (2 : ℝ) • P := by
  ext i j
  rw [ouHessian_apply, Matrix.smul_apply, smul_eq_mul]
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    (2 : ℝ) • (fosterBilinear P).flip (EuclideanSpace.single j 1)
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fosterLyapunovFun P) y (EuclideanSpace.single j 1)) = L := by
    ext y
    rw [fderiv_fosterLyapunovFun hP y (EuclideanSpace.single j 1)]
    simp only [L, smul_apply, ContinuousLinearMap.flip_apply,
      fosterBilinear_apply, smul_eq_mul]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm,
      dotProduct_symm_mulVec hP (EuclideanSpace.single j 1).ofLp y.ofLp]
  rw [hfn, L.hasFDerivAt.fderiv]
  simp only [L, smul_apply, ContinuousLinearMap.flip_apply,
    fosterBilinear_apply, smul_eq_mul]
  have hsingle (k : Fin N) : (EuclideanSpace.single k (1 : ℝ)).ofLp = Pi.single k 1 := by
    ext m; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsingle i, hsingle j, single_dotProduct, one_mul, Matrix.mulVec_apply]
  simp

/-- **Foster–Lyapunov drift condition for the Ornstein–Uhlenbeck generator (Chapter 3,
Theorem 3.6, eqs. (3.16)–(3.21))**: for `[NeZero N]`, Hurwitz-stable `-B`, and invertible
diffusion matrix `ouDiffusion Σ`, let `P` be the unique positive-definite solution to
`Bᵀ * P + P * B = 1` and let `U = Metric.ball 0 √(3 tr(P) tr(D))`. Then:
1. `U` is nonempty, open, and bounded;
2. `V(z) = zᵀ P z` is nonnegative and `C²`;
3. For every `z ∉ U`, `(ℒ V)(z) ≤ -(tr(P) tr(D)) < 0`. -/
theorem fosterLyapunov_condition_ou {N M : ℕ} [NeZero N]
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    (S : Matrix (Fin N) (Fin M) ℝ) (hD : IsUnit (ouDiffusion S)) :
    ∃ P : Matrix (Fin N) (Fin N) ℝ,
      Bᵀ * P + P * B = 1 ∧ P.PosDef ∧
      let U : Set (EuclideanSpace ℝ (Fin N)) :=
        Metric.ball 0 (Real.sqrt (3 * P.trace * (ouDiffusion S).trace))
      U.Nonempty ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      (∀ z, 0 ≤ fosterLyapunovFun P z) ∧
      ContDiff ℝ 2 (fosterLyapunovFun P) ∧
      -(P.trace * (ouDiffusion S).trace) < 0 ∧
      ∀ z ∉ U, ouGenerator B (ouDiffusion S) (fosterLyapunovFun P) z ≤
        -(P.trace * (ouDiffusion S).trace) := by
  obtain ⟨P, ⟨hP_eq, hP_pd, _⟩, _⟩ := existsUnique_fosterLyapunov_matrix hB
  obtain ⟨_, hP_tr, hD_tr, hneg, hdrift⟩ := fosterLyapunov_drift_le hB hP_eq S hD
  refine ⟨P, hP_eq, hP_pd, ?_⟩
  dsimp only
  have hPsymm : P.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hP_pd.isHermitian.eq
  have hrad_pos : 0 < Real.sqrt (3 * P.trace * (ouDiffusion S).trace) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨⟨0, Metric.mem_ball_self hrad_pos⟩, Metric.isOpen_ball, Metric.isBounded_ball,
    fun z ↦ fosterLyapunovFun_nonneg hP_pd.posSemidef z,
    (contDiff_fosterLyapunovFun P).of_le (by exact_mod_cast le_top), ?_, ?_⟩
  · linarith
  · intro z hzU
    have hnorm : Real.sqrt (3 * P.trace * (ouDiffusion S).trace) ≤ ‖z‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hzU
      exact hzU
    rw [ouGenerator_def, fderiv_fosterLyapunovFun hPsymm z _,
      ouHessian_fosterLyapunovFun hPsymm z]
    simpa only [WithLp.ofLp_toLp, neg_dotProduct, neg_mul] using hdrift z hnorm

end GeneratorAndFosterLyapunov

end Papers.arxiv_2409_12102
