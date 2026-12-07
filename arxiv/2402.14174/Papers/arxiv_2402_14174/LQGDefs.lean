module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2402_14174.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Linear–Quadratic Gaussian Regularized Dynamic Game Carriers

Canonical Linear–Quadratic Gaussian (*KL-LQG*) dynamic game structures, affine-Gaussian and
deterministic affine-Dirac Markov feedback kernels, and second-moment admissible policy classes for
Lidard et al., *Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.affineGaussianKernel`: affine-mean Gaussian Markov kernel
  $\pi(x) = \mathcal{N}(-K x - \kappa, \Sigma)$ on Euclidean spaces.
* `Papers.arxiv_2402_14174.constGaussianKernel`: state-independent Gaussian Markov kernel
  $\tilde{\pi}(x) = \mathcal{N}(\tilde{\mu}, \tilde{\Sigma})$.
* `Papers.arxiv_2402_14174.affineDiracKernel`: deterministic affine-feedback Dirac Markov kernel
  $\pi(x) = \delta_{-K x - \kappa}$.
* `Papers.arxiv_2402_14174.IsAdmissibleLQGPolicy`,
  `Papers.arxiv_2402_14174.admissibleLQGPolicies`: second-moment admissible stochastic feedback
  policies with quadratic state-norm growth, closed under single-stage updates and containing all
  affine-Gaussian, constant-Gaussian, and affine-Dirac policies.
* `Papers.arxiv_2402_14174.ClosedLoopKLLQGGame`,
  `Papers.arxiv_2402_14174.ClosedLoopKLLQGGame.WellPosed`: closed-loop reference KL-LQG dynamic
  games with state-feedback Gaussian priors $\mathcal{N}(-\tilde{K}_t^i x_t - \tilde{\kappa}_t^i,
  \tilde{\Sigma}_t^i)$ and canonical embedding `.toKLGame`.
* `Papers.arxiv_2402_14174.KLLQGGame`, `Papers.arxiv_2402_14174.KLLQGGame.WellPosed`:
  open-loop reference KL-LQG dynamic games with state-independent Gaussian priors
  $\mathcal{N}(\tilde{\mu}_t^i, \tilde{\Sigma}_t^i)$ and canonical embeddings `.toClosedLoop` and
  `.toKLGame`.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 404–461: `KLLQGGame`, `KLLQGGame.WellPosed`, `KLLQGGame.toKLGame`,
    `constGaussianKernel`, `IsAdmissibleLQGPolicy`.
  * Lines 538–540 (deterministic LQ reduction): `affineDiracKernel`,
    `isAdmissibleLQGPolicy_affineDiracKernel`.
  * Lines 556–567:
    `ClosedLoopKLLQGGame`, `ClosedLoopKLLQGGame.WellPosed`, `ClosedLoopKLLQGGame.toKLGame`,
    `affineGaussianKernel`.

## Formalization Notes

None in this module.
-/

public section

open InformationTheory MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_14174

/-! ### 1. Affine-Gaussian, Constant-Gaussian, and Deterministic Affine-Dirac Kernels -/

/-- Affine-mean Gaussian Markov kernel $\pi(x) = \mathcal{N}(-K x - \kappa, \Sigma)$ on Euclidean
state space `EuclideanSpace ℝ nx` and control space `EuclideanSpace ℝ mi`. -/
noncomputable def affineGaussianKernel {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] [DecidableEq mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) : Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi) where
  toFun x := multivariateGaussian (-K.toEuclideanLin x - κ) covMat
  measurable' := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ nx ↦ -K.toEuclideanLin x - κ) :=
      K.toEuclideanLin.toContinuousLinearMap.continuous.neg.sub continuous_const
    exact (measurable_multivariateGaussian (ι := mi)).comp
      (hcont.measurable.prodMk measurable_const)

lemma affineGaussianKernel_def {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] [DecidableEq mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) (x : EuclideanSpace ℝ nx) :
    affineGaussianKernel K κ covMat x =
      multivariateGaussian (-K.toEuclideanLin x - κ) covMat := by
  rfl

@[simp]
lemma affineGaussianKernel_apply {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] [DecidableEq mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) (x : EuclideanSpace ℝ nx) :
    affineGaussianKernel K κ covMat x =
      multivariateGaussian (-K.toEuclideanLin x - κ) covMat := by
  rfl

/-- Every `affineGaussianKernel K κ covMat` is a Markov kernel. -/
instance instIsMarkovKernelAffineGaussianKernel {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] [DecidableEq mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) :
    IsMarkovKernel (affineGaussianKernel K κ covMat) where
  isProbabilityMeasure x := by
    rw [affineGaussianKernel_apply]
    infer_instance

/-- State-independent Gaussian Markov kernel $\tilde{\pi}(x) = \mathcal{N}(\tilde{\mu},
\tilde{\Sigma})$. -/
noncomputable def constGaussianKernel {X mi : Type*} [MeasurableSpace X]
    [Fintype mi] [DecidableEq mi] (μref : EuclideanSpace ℝ mi) (covRef : Matrix mi mi ℝ) :
    Kernel X (EuclideanSpace ℝ mi) :=
  Kernel.const X (multivariateGaussian μref covRef)

lemma constGaussianKernel_def {X mi : Type*} [MeasurableSpace X]
    [Fintype mi] [DecidableEq mi] (μref : EuclideanSpace ℝ mi) (covRef : Matrix mi mi ℝ) :
    constGaussianKernel (X := X) μref covRef =
      Kernel.const X (multivariateGaussian μref covRef) := by
  rfl

@[simp]
lemma constGaussianKernel_apply {X mi : Type*} [MeasurableSpace X]
    [Fintype mi] [DecidableEq mi] (μref : EuclideanSpace ℝ mi) (covRef : Matrix mi mi ℝ)
    (x : X) :
    constGaussianKernel μref covRef x = multivariateGaussian μref covRef := by
  rfl

/-- Every `constGaussianKernel μref covRef` is a Markov kernel. -/
instance instIsMarkovKernelConstGaussianKernel {X mi : Type*} [MeasurableSpace X]
    [Fintype mi] [DecidableEq mi] (μref : EuclideanSpace ℝ mi) (covRef : Matrix mi mi ℝ) :
    IsMarkovKernel (constGaussianKernel (X := X) μref covRef) := by
  unfold constGaussianKernel
  infer_instance

/-- An `affineGaussianKernel` with zero gain `0` and offset `-μref` equals `constGaussianKernel`.
-/
theorem affineGaussianKernel_zero_neg {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] [DecidableEq mi] (μref : EuclideanSpace ℝ mi) (covRef : Matrix mi mi ℝ) :
    affineGaussianKernel (0 : Matrix mi nx ℝ) (-μref) covRef =
      constGaussianKernel μref covRef := by
  ext x s hs
  simp [affineGaussianKernel_apply]

/-- Deterministic affine-feedback Dirac Markov kernel $\pi(x) = \delta_{-K x - \kappa}$ on
Euclidean spaces. -/
noncomputable def affineDiracKernel {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi) :
    Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi) where
  toFun x := Measure.dirac (-K.toEuclideanLin x - κ)
  measurable' :=
    Measure.measurable_dirac.comp
      ((K.toEuclideanLin.toContinuousLinearMap.continuous.neg.sub continuous_const).measurable)

lemma affineDiracKernel_def {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (x : EuclideanSpace ℝ nx) :
    affineDiracKernel K κ x = Measure.dirac (-K.toEuclideanLin x - κ) := by
  rfl

@[simp]
lemma affineDiracKernel_apply {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (x : EuclideanSpace ℝ nx) :
    affineDiracKernel K κ x = Measure.dirac (-K.toEuclideanLin x - κ) := by
  rfl

/-- Every `affineDiracKernel K κ` is a Markov kernel. -/
instance instIsMarkovKernelAffineDiracKernel {nx mi : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype mi] (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi) :
    IsMarkovKernel (affineDiracKernel K κ) where
  isProbabilityMeasure x := by
    rw [affineDiracKernel_apply]
    infer_instance

/-! ### 2. Second-Moment Admissible Stochastic Feedback Policies -/

/-- Admissible stochastic feedback policy $\pi^i \in \Pi^i$ for an LQG dynamic game: a family of
stage Markov kernels with square-integrable actions and at-most-quadratic second-moment growth in
the state norm. Includes all affine-Gaussian kernels, constant-Gaussian kernels, deterministic
affine policies, bounded policies, and finite Gaussian mixture policies. -/
def IsAdmissibleLQGPolicy {T : ℕ} {nx mi : Type*} [Fintype nx] [Fintype mi]
    (pol : Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)) : Prop :=
  (∀ t, IsMarkovKernel (pol t)) ∧
    (∀ t x, MemLp id 2 (pol t x)) ∧
    ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∫ u, ‖u‖ ^ 2 ∂(pol t x) ≤ C * (1 + ‖x‖ ^ 2)

lemma isAdmissibleLQGPolicy_def {T : ℕ} {nx mi : Type*} [Fintype nx] [Fintype mi]
    (pol : Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)) :
    IsAdmissibleLQGPolicy pol =
      ((∀ t, IsMarkovKernel (pol t)) ∧
        (∀ t x, MemLp id 2 (pol t x)) ∧
        ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∫ u, ‖u‖ ^ 2 ∂(pol t x) ≤ C * (1 + ‖x‖ ^ 2)) := by
  rfl

@[simp]
lemma isAdmissibleLQGPolicy_iff {T : ℕ} {nx mi : Type*} [Fintype nx] [Fintype mi]
    {pol : Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)} :
    IsAdmissibleLQGPolicy pol ↔
      (∀ t, IsMarkovKernel (pol t)) ∧
        (∀ t x, MemLp id 2 (pol t x)) ∧
        ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∫ u, ‖u‖ ^ 2 ∂(pol t x) ≤ C * (1 + ‖x‖ ^ 2) := by
  rfl

/-- Set $\Pi^i$ of admissible LQG feedback policies for player `i`. -/
def admissibleLQGPolicies (T : ℕ) (nx : Type*) [Fintype nx]
    (mi : Type*) [Fintype mi] :
    Set (Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)) :=
  {pol | IsAdmissibleLQGPolicy pol}

@[simp]
lemma mem_admissibleLQGPolicies_iff {T : ℕ} {nx mi : Type*} [Fintype nx] [Fintype mi]
    {pol : Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)} :
    pol ∈ admissibleLQGPolicies T nx mi ↔ IsAdmissibleLQGPolicy pol := by
  rfl

/-- Updating stage `t` of an admissible LQG policy with stage `t` of another admissible LQG policy
preserves `IsAdmissibleLQGPolicy`. -/
theorem IsAdmissibleLQGPolicy.update {T : ℕ} {nx mi : Type*} [Fintype nx] [Fintype mi]
    {pol pol' : Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)}
    (hpol : IsAdmissibleLQGPolicy pol) (hpol' : IsAdmissibleLQGPolicy pol') (t : Fin (T + 1)) :
    IsAdmissibleLQGPolicy (Function.update pol t (pol' t)) := by
  refine ⟨fun r ↦ ?_, fun r x ↦ ?_, fun r ↦ ?_⟩
  · by_cases hr : r = t
    · subst hr; simpa using hpol'.1 r
    · simpa [hr] using hpol.1 r
  · by_cases hr : r = t
    · subst hr; simpa using hpol'.2.1 r x
    · simpa [hr] using hpol.2.1 r x
  · by_cases hr : r = t
    · subst hr; simpa using hpol'.2.2 r
    · simpa [hr] using hpol.2.2 r

/-- Every time-varying `affineGaussianKernel` policy with positive-semidefinite stage covariances
satisfies `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_affineGaussianKernel {T : ℕ} {nx mi : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype mi] [DecidableEq mi]
    (K : Fin (T + 1) → Matrix mi nx ℝ) (κ : Fin (T + 1) → EuclideanSpace ℝ mi)
    (covMat : Fin (T + 1) → Matrix mi mi ℝ) (hcov : ∀ t, (covMat t).PosSemidef) :
    IsAdmissibleLQGPolicy (fun t ↦ affineGaussianKernel (K t) (κ t) (covMat t)) := by
  refine ⟨fun t ↦ inferInstance, fun t x ↦ ?_, fun t ↦ ?_⟩
  · rw [affineGaussianKernel_apply]
    exact IsGaussian.memLp_two_id
  · let Kt : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ mi :=
      (K t).toEuclideanLin.toContinuousLinearMap
    refine ⟨(covMat t).trace + 2 * ‖Kt‖ ^ 2 + 2 * ‖κ t‖ ^ 2, ?_, fun x ↦ ?_⟩
    · have htr : 0 ≤ (covMat t).trace := (hcov t).trace_nonneg
      positivity
    · rw [affineGaussianKernel_apply]
      have hone : ∀ u : EuclideanSpace ℝ mi, (1 : Matrix mi mi ℝ).toEuclideanLin u = u := by
        intro u
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]
        rfl
      have hquad := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
        (P := multivariateGaussian (-(K t).toEuclideanLin x - κ t) (covMat t))
        IsGaussian.memLp_two_id Matrix.isHermitian_one 0
      simp only [sub_zero, hone, real_inner_self_eq_norm_sq, one_mul,
        integral_id_multivariateGaussian,
        TauCeti.Probability.covMatrix_multivariateGaussian _ (hcov t)] at hquad
      rw [hquad]
      have hnorm : ‖-(K t).toEuclideanLin x - κ t‖ ^ 2 ≤
          2 * ‖Kt‖ ^ 2 * ‖x‖ ^ 2 + 2 * ‖κ t‖ ^ 2 := by
        have htri : ‖-(K t).toEuclideanLin x - κ t‖ ≤ ‖Kt x‖ + ‖κ t‖ := by
          simpa [Kt, sub_eq_add_neg] using
            norm_add_le (-(K t).toEuclideanLin x) (-κ t)
        have hsq : ‖-(K t).toEuclideanLin x - κ t‖ ^ 2 ≤ (‖Kt x‖ + ‖κ t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2ab : (‖Kt x‖ + ‖κ t‖) ^ 2 ≤ 2 * ‖Kt x‖ ^ 2 + 2 * ‖κ t‖ ^ 2 := by
          nlinarith [sq_nonneg (‖Kt x‖ - ‖κ t‖)]
        have hK : ‖Kt x‖ ^ 2 ≤ ‖Kt‖ ^ 2 * ‖x‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (Kt.le_opNorm x) 2
        nlinarith
      have htr : 0 ≤ (covMat t).trace := (hcov t).trace_nonneg
      nlinarith [sq_nonneg ‖x‖]

/-- Every time-varying `constGaussianKernel` policy with positive-semidefinite stage covariances
satisfies `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_constGaussianKernel {T : ℕ} {nx mi : Type*}
    [Fintype nx] [Fintype mi] [DecidableEq mi]
    (μref : Fin (T + 1) → EuclideanSpace ℝ mi)
    (covRef : Fin (T + 1) → Matrix mi mi ℝ) (hcov : ∀ t, (covRef t).PosSemidef) :
    IsAdmissibleLQGPolicy
      (fun t ↦ constGaussianKernel (X := EuclideanSpace ℝ nx) (μref t) (covRef t)) := by
  classical
  have h := isAdmissibleLQGPolicy_affineGaussianKernel (fun _ ↦ (0 : Matrix mi nx ℝ))
    (fun t ↦ -μref t) covRef hcov
  simpa only [affineGaussianKernel_zero_neg (nx := nx)] using h

/-- Every time-varying deterministic `affineDiracKernel` policy satisfies `IsAdmissibleLQGPolicy`.
-/
theorem isAdmissibleLQGPolicy_affineDiracKernel {T : ℕ} {nx mi : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype mi]
    (K : Fin (T + 1) → Matrix mi nx ℝ) (κ : Fin (T + 1) → EuclideanSpace ℝ mi) :
    IsAdmissibleLQGPolicy (fun t ↦ affineDiracKernel (K t) (κ t)) := by
  refine ⟨fun t ↦ inferInstance, fun t x ↦ ?_, fun t ↦ ?_⟩
  · rw [affineDiracKernel_apply, memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    exact integrable_dirac (by simp)
  · let Kt : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ mi :=
      (K t).toEuclideanLin.toContinuousLinearMap
    refine ⟨2 * ‖Kt‖ ^ 2 + 2 * ‖κ t‖ ^ 2, by positivity, fun x ↦ ?_⟩
    rw [affineDiracKernel_apply, integral_dirac]
    have htri : ‖-(K t).toEuclideanLin x - κ t‖ ≤ ‖Kt x‖ + ‖κ t‖ := by
      simpa [Kt, sub_eq_add_neg] using norm_add_le (-(K t).toEuclideanLin x) (-κ t)
    have hsq : ‖-(K t).toEuclideanLin x - κ t‖ ^ 2 ≤ (‖Kt x‖ + ‖κ t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : (‖Kt x‖ + ‖κ t‖) ^ 2 ≤ 2 * ‖Kt x‖ ^ 2 + 2 * ‖κ t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖Kt x‖ - ‖κ t‖)]
    have hK : ‖Kt x‖ ^ 2 ≤ ‖Kt‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (Kt.le_opNorm x) 2
    nlinarith [sq_nonneg ‖x‖]

/-! ### 3. Closed-Loop and Open-Loop Reference KL-LQG Dynamic Games -/

/-- **Closed-Loop KL-LQG Dynamic Game**: an $N$-player discrete-time dynamic game with linear
Gaussian dynamics $x_{t+1} = A_t x_t + \sum_j B_t^j u_t^j + d_t$, quadratic stage costs
$\frac{1}{2}(x_t^\top Q_t^i x_t + \sum_j (u_t^j)^\top R_t^{ij} u_t^j)$, and state-feedback Gaussian
reference policies $\tilde{\pi}_t^i(\cdot \mid x_t) = \mathcal{N}(-\tilde{K}_t^i x_t -
\tilde{\kappa}_t^i, \tilde{\Sigma}_t^i)$. -/
@[ext]
structure ClosedLoopKLLQGGame (ι : Type*) (T : ℕ) (nx : Type*) [Fintype nx] [DecidableEq nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] where
  /-- Initial state mean $\mu_{x_0}$. -/
  initMean : EuclideanSpace ℝ nx
  /-- Initial state covariance $\Sigma_{x_0}$. -/
  initCov : Matrix nx nx ℝ
  /-- Disturbance covariance $\Sigma_d$. -/
  distCov : Matrix nx nx ℝ
  /-- State-transition matrix $A_t$ at stage $t$. -/
  A : Fin (T + 1) → Matrix nx nx ℝ
  /-- Control-input matrix $B_t^i$ of player $i$ at stage $t$. -/
  B : ∀ i, Fin (T + 1) → Matrix nx (m i) ℝ
  /-- State cost matrix $Q_t^i$ of player $i$ at stage $t$. -/
  Q : ι → Fin (T + 1) → Matrix nx nx ℝ
  /-- Control cost matrix $R_t^{ij}$ penalizing player $j$'s control in player $i$'s cost. -/
  R : ι → ∀ j, Fin (T + 1) → Matrix (m j) (m j) ℝ
  /-- KL regularization weight $\lambda^i$ of player $i$. -/
  regWeight : ι → ℝ
  /-- Reference state-feedback gain $\tilde{K}_t^i$ of player $i$ at stage $t$. -/
  refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ
  /-- Reference affine offset $\tilde{\kappa}_t^i$ of player $i$ at stage $t$. -/
  refOffset : ∀ i, Fin (T + 1) → EuclideanSpace ℝ (m i)
  /-- Reference covariance matrix $\tilde{\Sigma}_t^i$ of player $i$ at stage $t$. -/
  refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ

/-- Well-posedness conditions for a `ClosedLoopKLLQGGame`: positive-semidefinite initial and
disturbance covariances, $Q_t^i \succeq 0$, $R_t^{ij} \succeq 0$ for $j \neq i$, $R_t^{ii} \succ 0$,
$\lambda^i > 0$, and $\tilde{\Sigma}_t^i \succ 0$. -/
structure ClosedLoopKLLQGGame.WellPosed {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : Prop where
  /-- Initial state covariance $\Sigma_{x_0} \succeq 0$. -/
  initCov_psd : G.initCov.PosSemidef
  /-- Disturbance covariance $\Sigma_d \succeq 0$. -/
  distCov_psd : G.distCov.PosSemidef
  /-- State cost matrices $Q_t^i \succeq 0$. -/
  Q_psd : ∀ i t, (G.Q i t).PosSemidef
  /-- Cross-player control cost matrices $R_t^{ij} \succeq 0$ ($j \neq i$). -/
  R_offDiag_psd : ∀ i j, j ≠ i → ∀ t, (G.R i j t).PosSemidef
  /-- Self control cost matrices $R_t^{ii} \succ 0$. -/
  R_diag_pd : ∀ i t, (G.R i i t).PosDef
  /-- Positive KL regularization weights $\lambda^i > 0$. -/
  reg_pos : ∀ i, 0 < G.regWeight i
  /-- Nondegenerate Gaussian reference covariances $\tilde{\Sigma}_t^i \succ 0$. -/
  refCov_pd : ∀ i t, (G.refCov i t).PosDef

/-- Under `ClosedLoopKLLQGGame.WellPosed`, every control cost matrix `G.R i j t` is positive
semidefinite (both for `j = i` and `j ≠ i`). -/
theorem ClosedLoopKLLQGGame.WellPosed.R_psd {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i j : ι) (t : Fin (T + 1)) :
    (G.R i j t).PosSemidef := by
  classical
  by_cases hij : j = i
  · subst hij
    exact (hG.R_diag_pd j t).posSemidef
  · exact hG.R_offDiag_psd i j hij t

/-- Canonical embedding of a `ClosedLoopKLLQGGame` into a general `KLGame` on
`EuclideanSpace ℝ nx` and `EuclideanSpace ℝ (m i)`. -/
noncomputable def ClosedLoopKLLQGGame.toKLGame {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) :
    KLGame ι T (EuclideanSpace ℝ nx) (fun i ↦ EuclideanSpace ℝ (m i))
      (EuclideanSpace ℝ nx) where
  initLaw := multivariateGaussian G.initMean G.initCov
  dyn t x u d := (G.A t).toEuclideanLin x + ∑ j, (G.B j t).toEuclideanLin (u j) + d
  distLaw _ := multivariateGaussian 0 G.distCov
  stageCost i t x u :=
    2⁻¹ * (⟪x, (G.Q i t).toEuclideanLin x⟫ + ∑ j, ⟪u j, (G.R i j t).toEuclideanLin (u j)⟫)
  refPolicy i t := affineGaussianKernel (G.refGain i t) (G.refOffset i t) (G.refCov i t)
  regWeight := G.regWeight

@[simp]
lemma ClosedLoopKLLQGGame.toKLGame_initLaw {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) :
    G.toKLGame.initLaw = multivariateGaussian G.initMean G.initCov := by rfl

@[simp]
lemma ClosedLoopKLLQGGame.toKLGame_dyn {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) (x : EuclideanSpace ℝ nx)
    (u : ∀ j, EuclideanSpace ℝ (m j)) (d : EuclideanSpace ℝ nx) :
    G.toKLGame.dyn t x u d =
      (G.A t).toEuclideanLin x + ∑ j, (G.B j t).toEuclideanLin (u j) + d := by rfl

@[simp]
lemma ClosedLoopKLLQGGame.toKLGame_distLaw {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) :
    G.toKLGame.distLaw t = multivariateGaussian 0 G.distCov := by rfl

@[simp]
lemma ClosedLoopKLLQGGame.toKLGame_stageCost {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) (x : EuclideanSpace ℝ nx)
    (u : ∀ j, EuclideanSpace ℝ (m j)) :
    G.toKLGame.stageCost i t x u =
      2⁻¹ * (⟪x, (G.Q i t).toEuclideanLin x⟫ +
        ∑ j, ⟪u j, (G.R i j t).toEuclideanLin (u j)⟫) := by rfl

@[simp]
lemma ClosedLoopKLLQGGame.toKLGame_refPolicy {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    G.toKLGame.refPolicy i t =
      affineGaussianKernel (G.refGain i t) (G.refOffset i t) (G.refCov i t) := by rfl

@[simp]
lemma ClosedLoopKLLQGGame.toKLGame_regWeight {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) :
    G.toKLGame.regWeight = G.regWeight := by rfl

/-- **Open-Loop Reference KL-LQG Dynamic Game**: an $N$-player linear-quadratic dynamic game with
state-independent Gaussian reference policies
$\tilde{\pi}_t^i = \mathcal{N}(\tilde{\mu}_t^i, \tilde{\Sigma}_t^i)$. -/
@[ext]
structure KLLQGGame (ι : Type*) (T : ℕ) (nx : Type*) [Fintype nx] [DecidableEq nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] where
  /-- Initial state mean $\mu_{x_0}$. -/
  initMean : EuclideanSpace ℝ nx
  /-- Initial state covariance $\Sigma_{x_0}$. -/
  initCov : Matrix nx nx ℝ
  /-- Disturbance covariance $\Sigma_d$. -/
  distCov : Matrix nx nx ℝ
  /-- State-transition matrix $A_t$ at stage $t$. -/
  A : Fin (T + 1) → Matrix nx nx ℝ
  /-- Control-input matrix $B_t^i$ of player $i$ at stage $t$. -/
  B : ∀ i, Fin (T + 1) → Matrix nx (m i) ℝ
  /-- State cost matrix $Q_t^i$ of player $i$ at stage $t$. -/
  Q : ι → Fin (T + 1) → Matrix nx nx ℝ
  /-- Control cost matrix $R_t^{ij}$ penalizing player $j$'s control in player $i$'s cost. -/
  R : ι → ∀ j, Fin (T + 1) → Matrix (m j) (m j) ℝ
  /-- KL regularization weight $\lambda^i$ of player $i$. -/
  regWeight : ι → ℝ
  /-- State-independent reference policy mean $\tilde{\mu}_t^i$ at stage $t$. -/
  refMean : ∀ i, Fin (T + 1) → EuclideanSpace ℝ (m i)
  /-- Reference covariance matrix $\tilde{\Sigma}_t^i$ at stage $t$. -/
  refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ

/-- Well-posedness conditions for an open-loop `KLLQGGame`: positive-semidefinite initial and
disturbance covariances, $Q_t^i \succeq 0$, $R_t^{ij} \succeq 0$ ($j \neq i$), $R_t^{ii} \succ 0$,
$\lambda^i > 0$, and $\tilde{\Sigma}_t^i \succ 0$. -/
structure KLLQGGame.WellPosed {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) : Prop where
  /-- Initial state covariance $\Sigma_{x_0} \succeq 0$. -/
  initCov_psd : G.initCov.PosSemidef
  /-- Disturbance covariance $\Sigma_d \succeq 0$. -/
  distCov_psd : G.distCov.PosSemidef
  /-- State cost matrices $Q_t^i \succeq 0$. -/
  Q_psd : ∀ i t, (G.Q i t).PosSemidef
  /-- Cross-player control cost matrices $R_t^{ij} \succeq 0$ ($j \neq i$). -/
  R_offDiag_psd : ∀ i j, j ≠ i → ∀ t, (G.R i j t).PosSemidef
  /-- Self control cost matrices $R_t^{ii} \succ 0$. -/
  R_diag_pd : ∀ i t, (G.R i i t).PosDef
  /-- Positive KL regularization weights $\lambda^i > 0$. -/
  reg_pos : ∀ i, 0 < G.regWeight i
  /-- Nondegenerate Gaussian reference covariances $\tilde{\Sigma}_t^i \succ 0$. -/
  refCov_pd : ∀ i t, (G.refCov i t).PosDef

/-- Every open-loop `KLLQGGame` embeds as a `ClosedLoopKLLQGGame` with zero reference feedback gain
$\tilde{K}_t^i = 0$ and reference offset $\tilde{\kappa}_t^i = -\tilde{\mu}_t^i$. -/
def KLLQGGame.toClosedLoop {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) : ClosedLoopKLLQGGame ι T nx m where
  initMean := G.initMean
  initCov := G.initCov
  distCov := G.distCov
  A := G.A
  B := G.B
  Q := G.Q
  R := G.R
  regWeight := G.regWeight
  refGain _ _ := 0
  refOffset i t := -G.refMean i t
  refCov := G.refCov

@[simp]
lemma KLLQGGame.toClosedLoop_initMean {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.initMean = G.initMean := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_initCov {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.initCov = G.initCov := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_distCov {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.distCov = G.distCov := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_A {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.A = G.A := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_B {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.B = G.B := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_Q {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.Q = G.Q := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_R {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.R = G.R := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_regWeight {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.regWeight = G.regWeight := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_refGain {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    G.toClosedLoop.refGain i t = 0 := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_refOffset {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    G.toClosedLoop.refOffset i t = -G.refMean i t := by rfl

@[simp]
lemma KLLQGGame.toClosedLoop_refCov {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G : KLLQGGame ι T nx m) :
    G.toClosedLoop.refCov = G.refCov := by rfl

/-- `KLLQGGame.WellPosed` transfers to `G.toClosedLoop.WellPosed`. -/
theorem KLLQGGame.WellPosed.toClosedLoop {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {G : KLLQGGame ι T nx m} (hG : G.WellPosed) :
    G.toClosedLoop.WellPosed where
  initCov_psd := hG.initCov_psd
  distCov_psd := hG.distCov_psd
  Q_psd := hG.Q_psd
  R_offDiag_psd := hG.R_offDiag_psd
  R_diag_pd := hG.R_diag_pd
  reg_pos := hG.reg_pos
  refCov_pd := hG.refCov_pd

/-- Under `KLLQGGame.WellPosed`, every control cost matrix `G.R i j t` is positive semidefinite. -/
theorem KLLQGGame.WellPosed.R_psd {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {G : KLLQGGame ι T nx m} (hG : G.WellPosed) (i j : ι) (t : Fin (T + 1)) :
    (G.R i j t).PosSemidef :=
  hG.toClosedLoop.R_psd i j t

/-- Canonical embedding of an open-loop `KLLQGGame` into `KLGame`. -/
noncomputable def KLLQGGame.toKLGame {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) :
    KLGame ι T (EuclideanSpace ℝ nx) (fun i ↦ EuclideanSpace ℝ (m i))
      (EuclideanSpace ℝ nx) :=
  G.toClosedLoop.toKLGame

lemma KLLQGGame.toKLGame_def {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) :
    G.toKLGame = G.toClosedLoop.toKLGame := by rfl

@[simp]
lemma KLLQGGame.toKLGame_initLaw {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) :
    G.toKLGame.initLaw = multivariateGaussian G.initMean G.initCov := by rfl

@[simp]
lemma KLLQGGame.toKLGame_dyn {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) (t : Fin (T + 1)) (x : EuclideanSpace ℝ nx)
    (u : ∀ j, EuclideanSpace ℝ (m j)) (d : EuclideanSpace ℝ nx) :
    G.toKLGame.dyn t x u d =
      (G.A t).toEuclideanLin x + ∑ j, (G.B j t).toEuclideanLin (u j) + d := by rfl

@[simp]
lemma KLLQGGame.toKLGame_distLaw {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) (t : Fin (T + 1)) :
    G.toKLGame.distLaw t = multivariateGaussian 0 G.distCov := by rfl

@[simp]
lemma KLLQGGame.toKLGame_stageCost {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) (x : EuclideanSpace ℝ nx)
    (u : ∀ j, EuclideanSpace ℝ (m j)) :
    G.toKLGame.stageCost i t x u =
      2⁻¹ * (⟪x, (G.Q i t).toEuclideanLin x⟫ +
        ∑ j, ⟪u j, (G.R i j t).toEuclideanLin (u j)⟫) := by rfl

@[simp]
lemma KLLQGGame.toKLGame_refPolicy {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    G.toKLGame.refPolicy i t = constGaussianKernel (G.refMean i t) (G.refCov i t) := by
  simp [KLLQGGame.toKLGame, KLLQGGame.toClosedLoop, ClosedLoopKLLQGGame.toKLGame,
    affineGaussianKernel_zero_neg]

@[simp]
lemma KLLQGGame.toKLGame_regWeight {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : KLLQGGame ι T nx m) :
    G.toKLGame.regWeight = G.regWeight := by rfl

end Papers.arxiv_2402_14174
