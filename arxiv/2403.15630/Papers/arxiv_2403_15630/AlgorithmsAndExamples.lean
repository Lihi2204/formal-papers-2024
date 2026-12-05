module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Bamdad Hosseini,
   Amirhossein Taghvaei, "Data-Driven Approximation of Stationary Nonlinear Filters with Optimal
   Transport Maps", arXiv:2403.15630, https://arxiv.org/abs/2403.15630. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2403_15630.ErrorAnalysis

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Numerical Algorithm, Benchmark Models, and Non-Degenerate Filter Witness

Formalization of Step 4 (`OTDDF.tex:84-99`, `\eqref{eq:nu-hat}`, `\eqref{eq:numerical_eq}`) and
Section 4 (`numerics.tex`) of Al-Jarrah,
Hosseini, and Taghvaei (`arXiv:2403.15630`), together with an explicit non-degenerate stationary
Gaussian witness satisfying all model, geometric-stability, and algorithmic hypotheses jointly.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Empirical measures, Algorithm 1 losses, and online particle filter** (`\eqref{eq:nu-hat}`,
  `\eqref{eq:numerical_eq}`):
  `empiricalTargetMeasure`, `empiricalSourceMeasure`, `empiricalSourceMeasure_snd_eq`,
  `empiricalSourceMeasure_fst_eq`, `otObjective_empirical_eq`, `algInnerBatchLoss`,
  `algOuterBatchLoss`, `algOuterBatchLoss_add_otObjective_eq`,
  `onlineParticleFilter`, and `onlineParticleFilter_eq_map`.
- **Linear dynamics with linear and quadratic observations**:
  `rotMatrix`, `rotMatrix_transpose_mul_self`, `rotMatrix_mul_transpose_self`, `rotMatrix_det`,
  `rotMatrix_mulVec_norm`, `rotMatrix_mul_scalar_mul_transpose`, `linearObs`, `quadObs`,
  `quadObs_neg`, `quadGaussianLikelihood`, and `conditionOp_quadObs_neg_symm`.
- **Lorenz 63 dynamical system** (`numerics.tex:124-131`):
  `lorenz63Field`, `lorenz63EulerStep`, component evaluation lemmas, and `lorenz63Obs`.
- **Non-degenerate intended-domain witness**:
  `stdNormalState1`, `lazyGaussianKernel`, `uninformativeGaussianLik`, and
  `exists_nondegenerate_otddf_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Pointwise

namespace Papers.arxiv_2403_15630

/-! ### 1. Step 4 Empirical Approximation, Algorithm 1 Losses, and Online Particle Filter -/

section EmpiricalMeasures

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_dirac_of_measurable {α : Type*} [MeasurableSpace α]
    (a : α) {φ : α → ℝ} (hφ : Measurable φ) :
    Integrable φ (Measure.dirac a) :=
  ⟨hφ.aestronglyMeasurable,
    by rw [HasFiniteIntegral, lintegral_dirac' _ hφ.eNorm]; exact eNorm_lt_top⟩

private lemma integral_finset_sum_dirac {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (z : ι → α) {φ : α → ℝ} (hφ : Measurable φ) :
    ∫ x, φ x ∂(∑ i ∈ s, Measure.dirac (z i)) = ∑ i ∈ s, φ (z i) := by
  classical
  have hint : ∀ t : Finset ι, Integrable φ (∑ i ∈ t, Measure.dirac (z i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
        rw [Finset.sum_insert ha]
        exact (integrable_dirac_of_measurable (z a) hφ).add_measure ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (integrable_dirac_of_measurable (z a) hφ) (hint t),
        integral_dirac' φ _ hφ.stronglyMeasurable, ih]

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]

/-- Empirical target distribution
$\hat{\nu} := \frac{1}{J}\sum_{j=1}^J \delta_{(X_{t_0+w}^j, Y_{t_0+w, t_0}^j)}$ formed from
$J$ recorded state-observation pairs (`\eqref{eq:nu-hat}`). -/
def empiricalTargetMeasure {J : ℕ} (xEnd : Fin J → E) (ySample : Fin J → Y) :
    Measure (E × Y) :=
  ((J : ℝ≥0∞)⁻¹) • ∑ j : Fin J, Measure.dirac (xEnd j, ySample j)

/-- Definitional unfolding of `empiricalTargetMeasure`. -/
lemma empiricalTargetMeasure_def {J : ℕ} (xEnd : Fin J → E) (ySample : Fin J → Y) :
    empiricalTargetMeasure xEnd ySample =
      ((J : ℝ≥0∞)⁻¹) • ∑ j : Fin J, Measure.dirac (xEnd j, ySample j) :=
  rfl

/-- `empiricalTargetMeasure` is a probability measure on $E \times Y$. -/
instance isProbabilityMeasure_empiricalTargetMeasure {J : ℕ} [NeZero J]
    (xEnd : Fin J → E) (ySample : Fin J → Y) :
    IsProbabilityMeasure (empiricalTargetMeasure xEnd ySample) where
  measure_univ := by
    have hJ0 : (J : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
    have hJtop : (J : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top J
    rw [empiricalTargetMeasure_def, smul_apply, finset_sum_measure_apply]
    simp [ENNReal.inv_mul_cancel hJ0 hJtop]

/-- Integration against `empiricalTargetMeasure` equals the empirical average over $j \in
\mathrm{Fin}\ J$. -/
theorem integral_empiricalTargetMeasure {J : ℕ}
    (xEnd : Fin J → E) (ySample : Fin J → Y) {φ : E × Y → ℝ} (hφ : Measurable φ) :
    ∫ p, φ p ∂(empiricalTargetMeasure xEnd ySample) =
      (J : ℝ)⁻¹ * ∑ j : Fin J, φ (xEnd j, ySample j) := by
  rw [empiricalTargetMeasure_def, integral_smul_measure,
    integral_finset_sum_dirac Finset.univ (fun j ↦ (xEnd j, ySample j)) hφ]
  simp [smul_eq_mul]

/-- Empirical independent-coupling source distribution
$\hat{\eta} := \frac{1}{J}\sum_{j=1}^J \delta_{(X_{t_0}^{\sigma_j}, Y_{t_0+w, t_0}^j)}$
constructed using a permutation $\sigma : \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ J)$
(`\eqref{eq:nu-hat}`). -/
def empiricalSourceMeasure {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit : Fin J → E) (ySample : Fin J → Y) : Measure (E × Y) :=
  ((J : ℝ≥0∞)⁻¹) • ∑ j : Fin J, Measure.dirac (xInit (σ j), ySample j)

/-- Definitional unfolding of `empiricalSourceMeasure`. -/
lemma empiricalSourceMeasure_def {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit : Fin J → E) (ySample : Fin J → Y) :
    empiricalSourceMeasure σ xInit ySample =
      ((J : ℝ≥0∞)⁻¹) • ∑ j : Fin J, Measure.dirac (xInit (σ j), ySample j) :=
  rfl

/-- `empiricalSourceMeasure` is a probability measure on $E \times Y$. -/
instance isProbabilityMeasure_empiricalSourceMeasure {J : ℕ} [NeZero J]
    (σ : Equiv.Perm (Fin J)) (xInit : Fin J → E) (ySample : Fin J → Y) :
    IsProbabilityMeasure (empiricalSourceMeasure σ xInit ySample) where
  measure_univ := by
    have hJ0 : (J : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
    have hJtop : (J : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top J
    rw [empiricalSourceMeasure_def, smul_apply, finset_sum_measure_apply]
    simp [ENNReal.inv_mul_cancel hJ0 hJtop]

/-- Integration against `empiricalSourceMeasure` equals the permuted empirical average over
$j \in \mathrm{Fin}\ J$. -/
theorem integral_empiricalSourceMeasure {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit : Fin J → E) (ySample : Fin J → Y) {φ : E × Y → ℝ} (hφ : Measurable φ) :
    ∫ p, φ p ∂(empiricalSourceMeasure σ xInit ySample) =
      (J : ℝ)⁻¹ * ∑ j : Fin J, φ (xInit (σ j), ySample j) := by
  rw [empiricalSourceMeasure_def, integral_smul_measure,
    integral_finset_sum_dirac Finset.univ (fun j ↦ (xInit (σ j), ySample j)) hφ]
  simp [smul_eq_mul]

/-- Exact empirical observation-marginal equality
$\hat{\eta}_{\#} \mathrm{snd} = \hat{\nu}_{\#} \mathrm{snd}$. -/
theorem empiricalSourceMeasure_snd_eq {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit xEnd : Fin J → E) (ySample : Fin J → Y) :
    (empiricalSourceMeasure σ xInit ySample).map Prod.snd =
      (empiricalTargetMeasure xEnd ySample).map Prod.snd := by
  ext s hs
  rw [empiricalSourceMeasure_def, empiricalTargetMeasure_def,
    Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs,
    smul_apply, smul_apply, finset_sum_measure_apply, finset_sum_measure_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ (measurable_snd hs)]
  rfl

/-- Permutation invariance of the empirical initial-state marginal:
$\hat{\eta}_{\#} \mathrm{fst} = \frac{1}{J}\sum_{j=1}^J \delta_{X_{t_0}^j}$. -/
theorem empiricalSourceMeasure_fst_eq {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit : Fin J → E) (ySample : Fin J → Y) :
    (empiricalSourceMeasure σ xInit ySample).map Prod.fst =
      ((J : ℝ≥0∞)⁻¹) • ∑ j : Fin J, Measure.dirac (xInit j) := by
  ext s hs
  rw [empiricalSourceMeasure_def, Measure.map_apply measurable_fst hs, smul_apply, smul_apply,
    finset_sum_measure_apply, finset_sum_measure_apply]
  congr 1
  have hterm : ∀ j : Fin J,
      Measure.dirac (xInit (σ j), ySample j) (Prod.fst ⁻¹' s) =
        Measure.dirac (xInit (σ j)) s := fun j ↦ by
    rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp σ (fun j ↦ Measure.dirac (xInit j) s)

/-- Finite-sample expansion of the empirical minimax objective $J_{\hat{\eta}, \hat{\nu}}(f, T)$
(`\eqref{eq:numerical_eq}`, `OTDDF.tex:92`). -/
theorem otObjective_empirical_eq [NormedAddCommGroup E] [BorelSpace E] [MeasurableSub₂ E]
    {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit xEnd : Fin J → E) (ySample : Fin J → Y)
    {f : E × Y → ℝ} (hf : Measurable f) {T : E × Y → E} (hT : Measurable T) :
    otObjective (empiricalSourceMeasure σ xInit ySample)
        (empiricalTargetMeasure xEnd ySample) f T =
      (J : ℝ)⁻¹ * ∑ j : Fin J,
        (f (xEnd j, ySample j) +
          ((1 / 2 : ℝ) * ‖T (xInit (σ j), ySample j) - xInit (σ j)‖ ^ 2 -
            f (T (xInit (σ j), ySample j), ySample j))) := by
  have hΨ : Measurable (fun p : E × Y ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) := by
    have hnorm : Measurable (fun p : E × Y ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2) :=
      measurable_const.mul ((continuous_norm.measurable.comp (hT.sub measurable_fst)).pow_const 2)
    exact hnorm.sub (hf.comp (hT.prodMk measurable_snd))
  rw [otObjective_def, integral_empiricalTargetMeasure xEnd ySample hf,
    integral_empiricalSourceMeasure σ xInit ySample hΨ, ← mul_add, ← Finset.sum_add_distrib]

/-- Online empirical particle filter
$\hat{\pi}_t := \frac{1}{N}\sum_{i=1}^N \delta_{\hat{T}_{w,0}^\mu(X_{t_0}^i, Y_{t, t-w})}$
propagating $N$ prior particles through the trained transport map (`numerics.tex:11-15`). -/
def onlineParticleFilter {N : ℕ} (THat : E × Y → E)
    (xParticles : Fin N → E) (yHist : Y) : Measure E :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (THat (xParticles i, yHist))

omit [MeasurableSpace Y] in
/-- Definitional unfolding of `onlineParticleFilter`. -/
lemma onlineParticleFilter_def {N : ℕ} (THat : E × Y → E)
    (xParticles : Fin N → E) (yHist : Y) :
    onlineParticleFilter THat xParticles yHist =
      ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (THat (xParticles i, yHist)) :=
  rfl

/-- `onlineParticleFilter` is a probability measure on $E$. -/
instance isProbabilityMeasure_onlineParticleFilter {N : ℕ} [NeZero N]
    (THat : E × Y → E) (xParticles : Fin N → E) (yHist : Y) :
    IsProbabilityMeasure (onlineParticleFilter THat xParticles yHist) where
  measure_univ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [onlineParticleFilter_def, smul_apply, finset_sum_measure_apply]
    simp [ENNReal.inv_mul_cancel hN0 hNtop]

omit [MeasurableSpace Y] in
/-- Pushforward representation of `onlineParticleFilter`:
$\hat{\pi}_t = \hat{T}_{w,0}^\mu(\cdot, Y_{t,t-w})_\# \hat{\mu}_N$. -/
theorem onlineParticleFilter_eq_map {N : ℕ} {THat : E × Y → E}
    (xParticles : Fin N → E) (yHist : Y) (hTHat : Measurable (fun x ↦ THat (x, yHist))) :
    onlineParticleFilter THat xParticles yHist =
      (((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (xParticles i)).map
        (fun x ↦ THat (x, yHist)) := by
  ext s hs
  rw [onlineParticleFilter_def, Measure.map_apply hTHat hs, smul_apply, smul_apply,
    finset_sum_measure_apply, finset_sum_measure_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hTHat hs)]
  rfl

end EmpiricalMeasures

section AlgorithmBatchLosses

/-- Algorithm 1 inner-loop mini-batch loss for updating the transport map parameters $\theta_T$:
$\frac{1}{b_s}\sum_{i=1}^{b_s}
[\frac{1}{2}\|X_{t_0}^{\sigma_i} - T^i\|^2 - f(T^i, Y_{t_0+w, t_0}^i)]$
(`\label{alg:ot-ddf}`, `numerics.tex:32`). -/
def algInnerBatchLoss {E Y : Type*} [NormedAddCommGroup E] {b_s : ℕ}
    (xPermBatch : Fin b_s → E) (yBatch : Fin b_s → Y)
    (f : E × Y → ℝ) (T : E × Y → E) : ℝ :=
  (b_s : ℝ)⁻¹ * ∑ i : Fin b_s,
    ((1 / 2 : ℝ) * ‖xPermBatch i - T (xPermBatch i, yBatch i)‖ ^ 2 -
      f (T (xPermBatch i, yBatch i), yBatch i))

/-- Definitional unfolding of `algInnerBatchLoss`. -/
lemma algInnerBatchLoss_def {E Y : Type*} [NormedAddCommGroup E] {b_s : ℕ}
    (xPermBatch : Fin b_s → E) (yBatch : Fin b_s → Y)
    (f : E × Y → ℝ) (T : E × Y → E) :
    algInnerBatchLoss xPermBatch yBatch f T =
      (b_s : ℝ)⁻¹ * ∑ i : Fin b_s,
        ((1 / 2 : ℝ) * ‖xPermBatch i - T (xPermBatch i, yBatch i)‖ ^ 2 -
          f (T (xPermBatch i, yBatch i), yBatch i)) :=
  rfl

/-- Algorithm 1 outer-loop mini-batch loss for updating the dual potential parameters $\theta_f$:
$\frac{1}{b_s}\sum_{i=1}^{b_s} [-f(X_{t_0+w}^i, Y_{t_0+w, t_0}^i) + f(T^i, Y_{t_0+w, t_0}^i)]$
(`\label{alg:ot-ddf}`, `numerics.tex:34`). -/
def algOuterBatchLoss {E Y : Type*} {b_s : ℕ}
    (xPermBatch xEndBatch : Fin b_s → E) (yBatch : Fin b_s → Y)
    (f : E × Y → ℝ) (T : E × Y → E) : ℝ :=
  (b_s : ℝ)⁻¹ * ∑ i : Fin b_s,
    (-f (xEndBatch i, yBatch i) + f (T (xPermBatch i, yBatch i), yBatch i))

/-- Definitional unfolding of `algOuterBatchLoss`. -/
lemma algOuterBatchLoss_def {E Y : Type*} {b_s : ℕ}
    (xPermBatch xEndBatch : Fin b_s → E) (yBatch : Fin b_s → Y)
    (f : E × Y → ℝ) (T : E × Y → E) :
    algOuterBatchLoss xPermBatch xEndBatch yBatch f T =
      (b_s : ℝ)⁻¹ * ∑ i : Fin b_s,
        (-f (xEndBatch i, yBatch i) + f (T (xPermBatch i, yBatch i), yBatch i)) :=
  rfl

/-- Full-batch outer-loss identity: adding Algorithm 1's outer minimization objective to the
empirical minimax objective $J_{\hat{\eta}, \hat{\nu}}(f, T)$ cancels $f$ and leaves only the
$f$-independent quadratic transport cost (`\eqref{eq:numerical_eq}`, `numerics.tex:34`). -/
theorem algOuterBatchLoss_add_otObjective_eq
    {E Y : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSub₂ E] [MeasurableSpace Y] {J : ℕ} (σ : Equiv.Perm (Fin J))
    (xInit xEnd : Fin J → E) (ySample : Fin J → Y)
    {f : E × Y → ℝ} (hf : Measurable f) {T : E × Y → E} (hT : Measurable T) :
    algOuterBatchLoss (fun j ↦ xInit (σ j)) xEnd ySample f T +
        otObjective (empiricalSourceMeasure σ xInit ySample)
          (empiricalTargetMeasure xEnd ySample) f T =
      (J : ℝ)⁻¹ * ∑ j : Fin J,
        (1 / 2 : ℝ) * ‖T (xInit (σ j), ySample j) - xInit (σ j)‖ ^ 2 := by
  rw [algOuterBatchLoss_def, otObjective_empirical_eq σ xInit xEnd ySample hf hT,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end AlgorithmBatchLosses

/-! ### 2. Linear Dynamics with Linear and Quadratic Observation Models -/

section LinearDynamicsModel

/-- Two-dimensional rotation transition matrix
$R_\alpha = \begin{bmatrix} \alpha & \sqrt{1 - \alpha^2} \\ -\sqrt{1 - \alpha^2} & \alpha
\end{bmatrix}$ (`\eqref{eq:model-example}`, `numerics.tex:52-56`). -/
def rotMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α, Real.sqrt (1 - α ^ 2)], ![-Real.sqrt (1 - α ^ 2), α]]

/-- Definitional unfolding of `rotMatrix`. -/
lemma rotMatrix_def (α : ℝ) :
    rotMatrix α = Matrix.of ![![α, Real.sqrt (1 - α ^ 2)], ![-Real.sqrt (1 - α ^ 2), α]] :=
  rfl

/-- Orthogonality $R_\alpha^\top R_\alpha = I_2$ for $\alpha \in [-1, 1]$. -/
theorem rotMatrix_transpose_mul_self {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    (rotMatrix α)ᵀ * rotMatrix α = 1 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 :=
    Real.sq_sqrt (by nlinarith [hα.1, hα.2])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Orthogonality $R_\alpha R_\alpha^\top = I_2$ for $\alpha \in [-1, 1]$. -/
theorem rotMatrix_mul_transpose_self {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    rotMatrix α * (rotMatrix α)ᵀ = 1 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 :=
    Real.sq_sqrt (by nlinarith [hα.1, hα.2])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Unit determinant $\det(R_\alpha) = 1$ for $\alpha \in [-1, 1]$. -/
theorem rotMatrix_det {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    (rotMatrix α).det = 1 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 :=
    Real.sq_sqrt (by nlinarith [hα.1, hα.2])
  rw [rotMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith

/-- Euclidean norm preservation $\|R_\alpha x\|_2 = \|x\|_2$ on `StateSpace 2` for
$\alpha \in [-1, 1]$. -/
theorem rotMatrix_mulVec_norm {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (x : StateSpace 2) :
    ‖WithLp.toLp 2 ((rotMatrix α).mulVec x.ofLp)‖ = ‖x‖ := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 :=
    Real.sq_sqrt (by nlinarith [hα.1, hα.2])
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, rotMatrix_def,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith

/-- Isotropic covariance invariance $R_\alpha (c I_2) R_\alpha^\top = c I_2$ for
$\alpha \in [-1, 1]$ (`\eqref{eq:model-example}`). -/
theorem rotMatrix_mul_scalar_mul_transpose {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (c : ℝ) :
    rotMatrix α * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (rotMatrix α)ᵀ =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, rotMatrix_mul_transpose_self hα]

/-- Linear observation map $h(x) = x_0$ on `StateSpace 2` (`numerics.tex:63`). -/
def linearObs (x : StateSpace 2) : ObsSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0)

/-- Component evaluation of `linearObs`. -/
@[simp]
lemma linearObs_apply_zero (x : StateSpace 2) : (linearObs x) 0 = x 0 :=
  rfl

/-- Quadratic observation map $h(x) = x_0^2$ on `StateSpace 2` (`numerics.tex:63`). -/
def quadObs (x : StateSpace 2) : ObsSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0) ^ 2)

/-- Component evaluation of `quadObs`. -/
@[simp]
lemma quadObs_apply_zero (x : StateSpace 2) : (quadObs x) 0 = (x 0) ^ 2 :=
  rfl

/-- Antipodal reflection invariance $\mathrm{quadObs}(-x) = \mathrm{quadObs}(x)$
(`numerics.tex:105`). -/
@[simp]
theorem quadObs_neg (x : StateSpace 2) : quadObs (-x) = quadObs x := by
  ext i
  fin_cases i
  simp [quadObs]

/-- Gaussian observation likelihood $h_{\mathrm{quad}}(y \mid x) =
\mathcal{N}(y_0 \mid x_0^2, v)$ for the quadratic observation model (`\eqref{eq:model-example}`,
`numerics.tex:58, 63`). -/
def quadGaussianLikelihood (v : ℝ≥0) (y : ObsSpace 1) (x : StateSpace 2) : ℝ :=
  gaussianPDFReal ((quadObs x) 0) v (y 0)

/-- Antipodal reflection invariance of `quadGaussianLikelihood`:
$h_{\mathrm{quad}}(y \mid -x) = h_{\mathrm{quad}}(y \mid x)$. -/
@[simp]
theorem quadGaussianLikelihood_neg (v : ℝ≥0) (y : ObsSpace 1) (x : StateSpace 2) :
    quadGaussianLikelihood v y (-x) = quadGaussianLikelihood v y x := by
  simp [quadGaussianLikelihood]

/-- Exact Bayesian posterior antipodal symmetry for the quadratic observation model: if the prior
$\pi$ on `StateSpace 2` is symmetric under $x \mapsto -x$, then the conditioned measure
$\mathcal{B}(y)(\pi) = \mathrm{conditionOp}\ (h_{\mathrm{quad}})\ y\ \pi$ is also invariant
under $x \mapsto -x$, explaining the bimodal posterior geometry (`numerics.tex:105`). -/
theorem conditionOp_quadObs_neg_symm (v : ℝ≥0) (y : ObsSpace 1)
    {π : ProbabilityMeasure (StateSpace 2)}
    (hπ : (π : Measure (StateSpace 2)).map (fun x ↦ -x) = (π : Measure (StateSpace 2))) :
    (conditionOp (quadGaussianLikelihood v) y π).map (fun x ↦ -x) =
      conditionOp (quadGaussianLikelihood v) y π := by
  rw [conditionOp_def, boltzmannGibbs_def]
  split_ifs with hpos
  · ext s hs
    have hneg_meas : Measurable (fun x : StateSpace 2 ↦ -x) := measurable_neg
    have hpre_meas : MeasurableSet ((fun x : StateSpace 2 ↦ -x) ⁻¹' s) := hneg_meas hs
    have hw_meas : Measurable (fun x : StateSpace 2 ↦
        ENNReal.ofReal (quadGaussianLikelihood v y x)) := by
      unfold quadGaussianLikelihood quadObs
      fun_prop
    rw [Measure.map_apply hneg_meas hs, smul_apply, smul_apply,
      withDensity_apply _ hpre_meas, withDensity_apply _ hs, smul_eq_mul, smul_eq_mul]
    congr 1
    conv_rhs => rw [← hπ]
    rw [setLIntegral_map hs hw_meas hneg_meas]
    refine setLIntegral_congr_fun hpre_meas fun x _ ↦ ?_
    simp [quadGaussianLikelihood]
  · simp

end LinearDynamicsModel

/-! ### 3. Lorenz 63 Dynamical System (`numerics.tex:124-131`) -/

section Lorenz63Model

/-- Continuous-time Lorenz 1963 vector field
$f(x) = (\sigma_L (x_1 - x_0),\, x_0 (\rho_L - x_2) - x_1,\, x_0 x_1 - \beta_L x_2)$
on `StateSpace 3` (`\cite{lorenz1963deterministic}`, `numerics.tex:125`). -/
def lorenz63Field (σL ρL βL : ℝ) (x : StateSpace 3) : StateSpace 3 :=
  WithLp.toLp 2 ![σL * (x 1 - x 0), x 0 * (ρL - x 2) - x 1, x 0 * x 1 - βL * x 2]

/-- Definitional unfolding of `lorenz63Field`. -/
lemma lorenz63Field_def (σL ρL βL : ℝ) (x : StateSpace 3) :
    lorenz63Field σL ρL βL x =
      WithLp.toLp 2 ![σL * (x 1 - x 0), x 0 * (ρL - x 2) - x 1, x 0 * x 1 - βL * x 2] :=
  rfl

/-- First component of `lorenz63Field`. -/
@[simp]
lemma lorenz63Field_apply_zero (σL ρL βL : ℝ) (x : StateSpace 3) :
    (lorenz63Field σL ρL βL x) 0 = σL * (x 1 - x 0) :=
  rfl

/-- Second component of `lorenz63Field`. -/
@[simp]
lemma lorenz63Field_apply_one (σL ρL βL : ℝ) (x : StateSpace 3) :
    (lorenz63Field σL ρL βL x) 1 = x 0 * (ρL - x 2) - x 1 :=
  rfl

/-- Third component of `lorenz63Field`. -/
@[simp]
lemma lorenz63Field_apply_two (σL ρL βL : ℝ) (x : StateSpace 3) :
    (lorenz63Field σL ρL βL x) 2 = x 0 * x 1 - βL * x 2 :=
  rfl

/-- The origin $0 \in \mathbb{R}^3$ is an equilibrium of `lorenz63Field`. -/
@[simp]
theorem lorenz63Field_zero (σL ρL βL : ℝ) : lorenz63Field σL ρL βL 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Continuity of `lorenz63Field`. -/
theorem continuous_lorenz63Field (σL ρL βL : ℝ) : Continuous (lorenz63Field σL ρL βL) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp [lorenz63Field] <;> fun_prop

/-- Borel measurability of `lorenz63Field`. -/
@[fun_prop]
theorem measurable_lorenz63Field (σL ρL βL : ℝ) : Measurable (lorenz63Field σL ρL βL) :=
  (continuous_lorenz63Field σL ρL βL).measurable

/-- Forward-Euler time discretization $x \mapsto x + \Delta t \, f_{\mathrm{L63}}(x)$ of the
Lorenz 63 model with time step $\Delta t$ (`numerics.tex:125`). -/
def lorenz63EulerStep (σL ρL βL dt : ℝ) (x : StateSpace 3) : StateSpace 3 :=
  x + dt • lorenz63Field σL ρL βL x

/-- Definitional unfolding of `lorenz63EulerStep`. -/
lemma lorenz63EulerStep_def (σL ρL βL dt : ℝ) (x : StateSpace 3) :
    lorenz63EulerStep σL ρL βL dt x = x + dt • lorenz63Field σL ρL βL x :=
  rfl

/-- First component of `lorenz63EulerStep`. -/
@[simp]
lemma lorenz63EulerStep_apply_zero (σL ρL βL dt : ℝ) (x : StateSpace 3) :
    (lorenz63EulerStep σL ρL βL dt x) 0 = x 0 + dt * (σL * (x 1 - x 0)) :=
  rfl

/-- Second component of `lorenz63EulerStep`. -/
@[simp]
lemma lorenz63EulerStep_apply_one (σL ρL βL dt : ℝ) (x : StateSpace 3) :
    (lorenz63EulerStep σL ρL βL dt x) 1 = x 1 + dt * (x 0 * (ρL - x 2) - x 1) :=
  rfl

/-- Third component of `lorenz63EulerStep`. -/
@[simp]
lemma lorenz63EulerStep_apply_two (σL ρL βL dt : ℝ) (x : StateSpace 3) :
    (lorenz63EulerStep σL ρL βL dt x) 2 = x 2 + dt * (x 0 * x 1 - βL * x 2) :=
  rfl

/-- Any equilibrium of `lorenz63Field` is a fixed point of `lorenz63EulerStep`. -/
theorem lorenz63EulerStep_of_lorenz63Field_eq_zero {σL ρL βL : ℝ} {x : StateSpace 3}
    (hx : lorenz63Field σL ρL βL x = 0) (dt : ℝ) :
    lorenz63EulerStep σL ρL βL dt x = x := by
  simp [lorenz63EulerStep_def, hx]

/-- Continuity of `lorenz63EulerStep`. -/
theorem continuous_lorenz63EulerStep (σL ρL βL dt : ℝ) :
    Continuous (lorenz63EulerStep σL ρL βL dt) :=
  continuous_id.add ((continuous_const (y := dt)).smul (continuous_lorenz63Field σL ρL βL))

/-- Borel measurability of `lorenz63EulerStep`. -/
@[fun_prop]
theorem measurable_lorenz63EulerStep (σL ρL βL dt : ℝ) :
    Measurable (lorenz63EulerStep σL ρL βL dt) :=
  (continuous_lorenz63EulerStep σL ρL βL dt).measurable

/-- Lorenz 63 partial observation function $h(x) = x_0$ (`numerics.tex:125`). -/
def lorenz63Obs (x : StateSpace 3) : ObsSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0)

/-- Component evaluation of `lorenz63Obs`. -/
@[simp]
lemma lorenz63Obs_apply_zero (x : StateSpace 3) : (lorenz63Obs x) 0 = x 0 :=
  rfl

end Lorenz63Model

/-! ### 4. Concrete Non-Degenerate Intended-Domain Joint Witness -/

section NonDegenerateWitness

/-- Measurable equivalence between `ℝ` and `StateSpace 1`. -/
def stateEquiv1 : ℝ ≃ᵐ StateSpace 1 :=
  (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

/-- Measurable equivalence between `ℝ` and `ObsSpace 1`. -/
def obsEquiv1 : ℝ ≃ᵐ ObsSpace 1 :=
  (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurePreserving_stateEquiv1 :
    MeasurePreserving stateEquiv1 volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans
    (PiLp.volume_preserving_toLp (Fin 1))

private lemma measurePreserving_obsEquiv1 :
    MeasurePreserving obsEquiv1 volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans
    (PiLp.volume_preserving_toLp (Fin 1))

private lemma norm_stateEquiv1 (r : ℝ) : ‖stateEquiv1 r‖ = |r| := by
  have hsq : ‖stateEquiv1 r‖ ^ 2 = |r| ^ 2 := by
    simp [stateEquiv1, EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (stateEquiv1 r), abs_nonneg r]

/-- Standard one-dimensional Gaussian stationary state distribution $\pi_0 = \mathcal{N}(0, 1)$ on
`StateSpace 1`. -/
def stdNormalState1 : ProbabilityMeasure (StateSpace 1) :=
  ((gaussianReal 0 1).map stateEquiv1).toProbabilityMeasure

/-- Underlying measure of `stdNormalState1`. -/
lemma coe_stdNormalState1 :
    (stdNormalState1 : Measure (StateSpace 1)) = (gaussianReal 0 1).map stateEquiv1 :=
  Measure.coe_toProbabilityMeasure _

/-- `stdNormalState1` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_stdNormalState1 :
    MemLp (id : StateSpace 1 → StateSpace 1) 2 (stdNormalState1 : Measure (StateSpace 1)) := by
  rw [coe_stdNormalState1, memLp_map_measure_iff aestronglyMeasurable_id
    stateEquiv1.measurable.aemeasurable]
  refine (memLp_id_gaussianReal 2).mono (aestronglyMeasurable_id.comp_measurable
    stateEquiv1.measurable) (Eventually.of_forall fun r ↦ ?_)
  simp [norm_stateEquiv1]

/-- `stdNormalState1` is absolutely continuous with respect to Lebesgue measure `volume` on
`StateSpace 1`. -/
theorem absolutelyContinuous_stdNormalState1 :
    (stdNormalState1 : Measure (StateSpace 1)) ≪ volume := by
  rw [coe_stdNormalState1, ← measurePreserving_stateEquiv1.map_eq]
  exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).map stateEquiv1.measurable

/-- Symmetric lazy Gaussian renewal kernel
$a_1(x, \cdot) = \frac{1}{2}\delta_x + \frac{1}{2}\pi_0$ on `StateSpace 1`. -/
def lazyGaussianKernel : Kernel (StateSpace 1) (StateSpace 1) where
  toFun x := (1 / 2 : ℝ≥0∞) • Measure.dirac x +
    (1 / 2 : ℝ≥0∞) • (stdNormalState1 : Measure (StateSpace 1))
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((measurable_const.indicator hs).const_mul _).add measurable_const

/-- `lazyGaussianKernel` is a Markov kernel. -/
instance isMarkovKernel_lazyGaussianKernel : IsMarkovKernel lazyGaussianKernel where
  isProbabilityMeasure x := ⟨by
    simp [lazyGaussianKernel, ENNReal.inv_two_add_inv_two]⟩

/-- Action of `propagateOp lazyGaussianKernel` on any probability measure $\pi$ on
`StateSpace 1`: $\mathcal{A}_1(\pi) = \frac{1}{2}\pi + \frac{1}{2}\pi_0$. -/
theorem coe_propagateOp_lazyGaussianKernel (π : ProbabilityMeasure (StateSpace 1)) :
    ((propagateOp lazyGaussianKernel π : ProbabilityMeasure (StateSpace 1)) :
        Measure (StateSpace 1)) =
      (1 / 2 : ℝ≥0∞) • (π : Measure (StateSpace 1)) +
        (1 / 2 : ℝ≥0∞) • (stdNormalState1 : Measure (StateSpace 1)) := by
  ext s hs
  rw [propagateOp_apply lazyGaussianKernel π hs]
  have hterm : ∀ x : StateSpace 1, lazyGaussianKernel x s =
      (1 / 2 : ℝ≥0∞) * s.indicator 1 x +
        (1 / 2 : ℝ≥0∞) * (stdNormalState1 : Measure (StateSpace 1)) s := fun x ↦ by
    simp [lazyGaussianKernel, Measure.dirac_apply' x hs]
  simp_rw [hterm]
  rw [lintegral_add_left (f := fun x : StateSpace 1 ↦ (1 / 2 : ℝ≥0∞) * s.indicator 1 x)
      (measurable_const.mul (measurable_one.indicator hs)),
    lintegral_const_mul (1 / 2 : ℝ≥0∞) (measurable_one.indicator hs), lintegral_indicator_one hs,
    lintegral_const, measure_univ, mul_one]
  rfl

/-- Stationarity $\mathcal{A}_1(\pi_0) = \pi_0$ of `stdNormalState1` under
`lazyGaussianKernel`. -/
theorem propagateOp_lazyGaussianKernel_stdNormal :
    propagateOp lazyGaussianKernel stdNormalState1 = stdNormalState1 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_propagateOp_lazyGaussianKernel, ← two_smul ℝ≥0∞]
  ext s hs
  simp only [smul_apply, smul_eq_mul, one_div]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Uniqueness of `stdNormalState1` as the invariant distribution of `lazyGaussianKernel`. -/
theorem unique_stationary_lazyGaussianKernel (π : ProbabilityMeasure (StateSpace 1))
    (hπ : propagateOp lazyGaussianKernel π = π) : π = stdNormalState1 := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have heq : ((propagateOp lazyGaussianKernel π : ProbabilityMeasure (StateSpace 1)) :
      Measure (StateSpace 1)) s = (π : Measure (StateSpace 1)) s := by
    rw [hπ]
  rw [coe_propagateOp_lazyGaussianKernel, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul] at heq
  have hfin1 : (π : Measure (StateSpace 1)) s ≠ ⊤ := measure_ne_top _ s
  have hfin2 : (stdNormalState1 : Measure (StateSpace 1)) s ≠ ⊤ := measure_ne_top _ s
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hhalf hfin1) (ENNReal.mul_ne_top hhalf hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] at hreal
  have hsr : ((π : Measure (StateSpace 1)) s).toReal =
      ((stdNormalState1 : Measure (StateSpace 1)) s).toReal := by
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp hsr

/-- Normalized standard-Gaussian uninformative observation likelihood
$h_1(y \mid x) = \mathcal{N}(y_0 \mid 0, 1)$ on `ObsSpace 1 × StateSpace 1`. -/
def uninformativeGaussianLik (y : ObsSpace 1) (_ : StateSpace 1) : ℝ :=
  gaussianPDFReal 0 1 (y 0)

/-- Joint Borel measurability of `uninformativeGaussianLik`. -/
lemma measurable_uninformativeGaussianLik :
    Measurable (Function.uncurry uninformativeGaussianLik) :=
  (measurable_gaussianPDFReal 0 1).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst)

/-- Nonnegativity of `uninformativeGaussianLik`. -/
lemma nonneg_uninformativeGaussianLik (y : ObsSpace 1) (x : StateSpace 1) :
    0 ≤ uninformativeGaussianLik y x :=
  gaussianPDFReal_nonneg 0 1 (y 0)

/-- Unit normalization $\int h_1(y \mid x)\,\mathrm{d}y = 1$ of `uninformativeGaussianLik`. -/
lemma integral_uninformativeGaussianLik (x : StateSpace 1) :
    ∫ y : ObsSpace 1, uninformativeGaussianLik y x ∂volume = 1 := by
  have heq : (fun y : ObsSpace 1 ↦ uninformativeGaussianLik y x) =
      fun y ↦ gaussianPDFReal 0 1 (obsEquiv1.symm y) := by
    ext y
    rfl
  rw [heq, measurePreserving_obsEquiv1.symm.integral_comp' (gaussianPDFReal 0 1)]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma randomDualBLDist_propagateOp_lazyGaussianKernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ ν : Ω → ProbabilityMeasure (StateSpace 1)) :
    randomDualBLDist P (fun ω ↦ propagateOp lazyGaussianKernel (μ ω))
        (fun ω ↦ propagateOp lazyGaussianKernel (ν ω)) =
      (1 / 2 : ℝ) * randomDualBLDist P μ ν := by
  have hint_g : ∀ (ρ : ProbabilityMeasure (StateSpace 1)) {g : StateSpace 1 → ℝ},
      g ∈ Metric.lipschitzUnitSet (StateSpace 1) →
        ∫ x, g x ∂(propagateOp lazyGaussianKernel ρ : Measure (StateSpace 1)) =
          (1 / 2 : ℝ) * ∫ x, g x ∂(ρ : Measure (StateSpace 1)) +
            (1 / 2 : ℝ) * ∫ x, g x ∂(stdNormalState1 : Measure (StateSpace 1)) := by
    intro ρ g hg
    have hg_meas : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
    have hg_int : ∀ (τ : Measure (StateSpace 1)) [IsFiniteMeasure τ], Integrable g τ :=
      fun τ _ ↦ (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg.1 x)
    rw [coe_propagateOp_lazyGaussianKernel,
      integral_add_measure ((hg_int _).smul_measure (by simp))
        ((hg_int _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure]
    simp [smul_eq_mul]
  have hterm : ∀ g : Metric.lipschitzUnitSet (StateSpace 1),
      Real.sqrt (∫ ω,
        |∫ x, g.1 x ∂(propagateOp lazyGaussianKernel (μ ω) : Measure (StateSpace 1)) -
          ∫ x, g.1 x ∂(propagateOp lazyGaussianKernel (ν ω) : Measure (StateSpace 1))| ^ 2 ∂P) =
      (1 / 2 : ℝ) * Real.sqrt (∫ ω,
        |∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) -
          ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1))| ^ 2 ∂P) := by
    intro g
    have hdiff : ∀ ω,
        |∫ x, g.1 x ∂(propagateOp lazyGaussianKernel (μ ω) : Measure (StateSpace 1)) -
          ∫ x, g.1 x ∂(propagateOp lazyGaussianKernel (ν ω) : Measure (StateSpace 1))| ^ 2 =
        (1 / 4 : ℝ) *
          |∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) -
            ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1))| ^ 2 := fun ω ↦ by
      rw [hint_g (μ ω) g.2, hint_g (ν ω) g.2]
      have habs :
          |(1 / 2 : ℝ) * ∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) +
              (1 / 2 : ℝ) * ∫ x, g.1 x ∂(stdNormalState1 : Measure (StateSpace 1)) -
            ((1 / 2 : ℝ) * ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1)) +
              (1 / 2 : ℝ) * ∫ x, g.1 x ∂(stdNormalState1 : Measure (StateSpace 1)))| =
          (1 / 2 : ℝ) *
            |∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) -
              ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1))| := by
        rw [show (1 / 2 : ℝ) * ∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) +
              (1 / 2 : ℝ) * ∫ x, g.1 x ∂(stdNormalState1 : Measure (StateSpace 1)) -
            ((1 / 2 : ℝ) * ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1)) +
              (1 / 2 : ℝ) * ∫ x, g.1 x ∂(stdNormalState1 : Measure (StateSpace 1))) =
            (1 / 2 : ℝ) * (∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) -
              ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1))) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [habs, mul_pow]
      ring
    simp_rw [hdiff]
    rw [integral_const_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  change randomBoundedLipschitzDist P
      (fun ω ↦ propagateOp lazyGaussianKernel (μ ω))
      (fun ω ↦ propagateOp lazyGaussianKernel (ν ω)) =
    (1 / 2 : ℝ) * randomBoundedLipschitzDist P μ ν
  rw [randomBoundedLipschitzDist_def, randomBoundedLipschitzDist_def]
  have himg : (Set.range fun g : Metric.lipschitzUnitSet (StateSpace 1) ↦
      Real.sqrt (∫ ω,
        |∫ x, g.1 x ∂(propagateOp lazyGaussianKernel (μ ω) : Measure (StateSpace 1)) -
          ∫ x, g.1 x ∂(propagateOp lazyGaussianKernel (ν ω) : Measure (StateSpace 1))| ^ 2 ∂P)) =
      (1 / 2 : ℝ) • (Set.range fun g : Metric.lipschitzUnitSet (StateSpace 1) ↦
        Real.sqrt (∫ ω,
          |∫ x, g.1 x ∂(μ ω : Measure (StateSpace 1)) -
            ∫ x, g.1 x ∂(ν ω : Measure (StateSpace 1))| ^ 2 ∂P)) := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, ⟨g, rfl⟩, by rw [← hg, hterm g]⟩,
      fun ⟨_, ⟨g, rfl⟩, hy⟩ ↦ ⟨g, by rw [← hy, hterm g]⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]

/-- **Concrete non-degenerate intended-domain witness**: the one-dimensional stationary Gaussian
HMM with $\pi_0 = \mathcal{N}(0, 1)$, lazy Gaussian renewal kernel
$a_t(x, \cdot) = \frac{1}{2}\delta_x + \frac{1}{2}\pi_0$, and Gaussian observation density
$h_t(y \mid x) = \mathcal{N}(y_0 \mid 0, 1)$ jointly satisfies `IsStationaryHMM`,
`IsUniformlyGeometricallyStable` ($\lambda = 1/2$, $C = 1$), `AlgorithmAssumptions`
($\mu = \pi_0$, $\alpha = 1$, $\hat{f} = 0$, $M = 3$), and all transport admissibility and
optimality-gap hypotheses of `error_bound_deterministic` with $\hat{T}(x, y) = x$ and
$\varepsilon(\hat{f}, \hat{T}) = 0$. -/
theorem exists_nondegenerate_otddf_witness (w : ℕ) :
    let π₀ : ProbabilityMeasure (StateSpace 1) := stdNormalState1
    let y₀ : ObsSpace 1 := 0
    let a : ℕ → Kernel (StateSpace 1) (StateSpace 1) := fun _ ↦ lazyGaussianKernel
    let h : ℕ → ObsSpace 1 → StateSpace 1 → ℝ := fun _ ↦ uninformativeGaussianLik
    let hh_meas : ∀ t, Measurable (Function.uncurry (h t)) :=
      fun _ ↦ measurable_uninformativeGaussianLik
    let hh_nonneg : ∀ t y x, 0 ≤ h t y x := fun _ ↦ nonneg_uninformativeGaussianLik
    let hh_int : ∀ t x, ∫ y, h t y x ∂(volume : Measure (ObsSpace 1)) = 1 :=
      fun _ ↦ integral_uninformativeGaussianLik
    let P := hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int
    let fHat : StateSpace 1 × (Fin w → ObsSpace 1) → ℝ := 0
    let THat : StateSpace 1 × (Fin w → ObsSpace 1) → StateSpace 1 := fun p ↦ p.1
    IsStationaryHMM a h π₀ ∧
      IsUniformlyGeometricallyStable P obsProcess a h ∧
      AlgorithmAssumptions P a h π₀ π₀ 1 fHat ∧
      AdmissibleTransportMap
        (truncatedIndepSource π₀ y₀ a hh_meas hh_nonneg hh_int w 0) fHat THat ∧
      optGap (truncatedIndepSource π₀ y₀ a hh_meas hh_nonneg hh_int w 0)
        (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int w 0) fHat THat = 0 := by
  intro π₀ y₀ a h hh_meas hh_nonneg hh_int P fHat THat
  have hstep_eq : ∀ (k : ℕ) (y : ObsSpace 1) (ρ : ProbabilityMeasure (StateSpace 1)),
      filterStepProb a h k y ρ = propagateOp lazyGaussianKernel ρ := by
    intro k y ρ
    apply ProbabilityMeasure.toMeasure_injective
    have hpos : 0 < ∫ x', uninformativeGaussianLik y x' ∂(propagateOp lazyGaussianKernel ρ :
        Measure (StateSpace 1)) := by
      simp [uninformativeGaussianLik,
        gaussianPDFReal_pos 0 (1 : ℝ≥0) (y 0) one_ne_zero]
    change ((conditionProbOp (h k) y (propagateOp (a k) ρ) : ProbabilityMeasure (StateSpace 1)) :
        Measure (StateSpace 1)) = (propagateOp lazyGaussianKernel ρ : Measure (StateSpace 1))
    rw [coe_conditionProbOp (fun _ ↦ nonneg_uninformativeGaussianLik y _)
      (integrable_const _) hpos, conditionOp_def]
    exact boltzmannGibbs_const (gaussianPDFReal_pos 0 (1 : ℝ≥0) (y 0) one_ne_zero) _
  have hfilter_iter : ∀ (k s : ℕ) (ys : ℕ → ObsSpace 1) (ρ : ProbabilityMeasure (StateSpace 1)),
      filterOp a h (s + k) s ys ρ = (propagateOp lazyGaussianKernel)^[k] ρ := by
    intro k s ys ρ
    induction k with
    | zero => simp
    | succ m ih =>
        rw [show s + (m + 1) = (s + m) + 1 by omega,
          filterOp_succ a h (Nat.le_add_right s m), hstep_eq, ih, Function.iterate_succ_apply']
  have hwin_eq : ∀ (k : ℕ) (ys : Fin k → ObsSpace 1),
      windowFilterOp a h k ys π₀ = π₀ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
        intro ys
        rw [windowFilterOp_succ, ih (fun i ↦ ys (Fin.castSucc i)),
          hstep_eq (m + 1) (ys (Fin.last m)) π₀, propagateOp_lazyGaussianKernel_stdNormal]
  have hstat : IsStationaryHMM a h π₀ :=
    { transition_timeInvariant := fun _ _ ↦ rfl
      observation_timeInvariant := fun _ _ ↦ rfl
      stationary_prior := propagateOp_lazyGaussianKernel_stdNormal
      unique_stationary := unique_stationary_lazyGaussianKernel
      memLp_two := memLp_two_stdNormalState1
      absolutelyContinuous := absolutelyContinuous_stdNormalState1 }
  have hstab : IsUniformlyGeometricallyStable P obsProcess a h := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, fun t s hst μ ν ↦ ?_⟩
    have hts : s + (t - s) = t := Nat.add_sub_of_le (le_of_lt hst)
    have hiter : ∀ (k : ℕ) (μ' ν' : (ℕ → StateSpace 1 × ObsSpace 1) →
          ProbabilityMeasure (StateSpace 1)),
        randomDualBLDist P (fun ω ↦ (propagateOp lazyGaussianKernel)^[k] (μ' ω))
          (fun ω ↦ (propagateOp lazyGaussianKernel)^[k] (ν' ω)) =
        (1 / 2 : ℝ) ^ k * randomDualBLDist P μ' ν' := by
      intro k
      induction k with
      | zero => intro μ' ν'; simp
      | succ m ih =>
          intro μ' ν'
          simp_rw [Function.iterate_succ_apply']
          rw [randomDualBLDist_propagateOp_lazyGaussianKernel P
              (fun ω ↦ (propagateOp lazyGaussianKernel)^[m] (μ' ω))
              (fun ω ↦ (propagateOp lazyGaussianKernel)^[m] (ν' ω)),
            ih, pow_succ']
          ring
    have heq_f : ∀ ρ' : (ℕ → StateSpace 1 × ObsSpace 1) → ProbabilityMeasure (StateSpace 1),
        (fun ω ↦ filterOp a h t s (obsProcess ω) (ρ' ω)) =
          fun ω ↦ (propagateOp lazyGaussianKernel)^[t - s] (ρ' ω) := by
      intro ρ'
      ext ω : 1
      conv_lhs => rw [← hts]
      exact hfilter_iter (t - s) s (obsProcess ω) (ρ' ω)
    rw [heq_f μ, heq_f ν, hiter (t - s) μ ν, one_mul]
  have hexact : ∀ (t : ℕ) (ys : ℕ → ObsSpace 1), exactPosteriorFlow a h π₀ ys t = π₀ := by
    intro t ys
    change filterOp a h t 0 ys π₀ = π₀
    conv_lhs => rw [← Nat.zero_add t]
    rw [hfilter_iter t 0 ys π₀]
    induction t with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, propagateOp_lazyGaussianKernel_stdNormal]
  have halg : AlgorithmAssumptions P a h π₀ π₀ 1 fHat :=
    { prior_eq_stationary := rfl
      exists_uniform_bound := ⟨3, by norm_num, fun t ↦ by
        simp [hexact t]⟩
      alpha_pos := zero_lt_one
      stronglyConvexInX := fun _ ↦ by
        rw [strongConvexOn_iff_convex]
        simpa [fHat] using (convexOn_const (0 : ℝ) convex_univ) }
  let η_w := truncatedIndepSource π₀ y₀ a hh_meas hh_nonneg hh_int w 0
  let ν_w := truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int w 0
  have hTHat : AdmissibleTransportMap η_w fHat THat := by
    refine ⟨measurable_fst, ?_⟩
    have hzero : (fun p : StateSpace 1 × (Fin w → ObsSpace 1) ↦
        (1 / 2 : ℝ) * ‖THat p - p.1‖ ^ 2 - fHat (THat p, p.2)) = 0 := by
      ext p
      simp [THat, fHat]
    exact hzero ▸ integrable_zero _ _ _
  have hopt_zero : optGap η_w ν_w fHat THat = 0 := by
    have hobj0 : otObjective η_w ν_w fHat THat = 0 := by
      simp [otObjective_def, fHat, THat]
    have hinf0 : infMapObjective η_w ν_w fHat = 0 := by
      rw [infMapObjective_def]
      have hnonneg_set : ∀ r ∈ {r : ℝ | ∃ T, AdmissibleTransportMap η_w fHat T ∧
          otObjective η_w ν_w fHat T = r}, 0 ≤ r := by
        rintro r ⟨T, _, rfl⟩
        rw [otObjective_def]
        have h1 : ∫ p, fHat p ∂ν_w = 0 := by simp [fHat]
        have h2 : 0 ≤ ∫ p, ((1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - fHat (T p, p.2)) ∂η_w :=
          integral_nonneg fun p ↦ by simp [fHat]
        linarith
      exact le_antisymm (csInf_le ⟨0, hnonneg_set⟩ ⟨THat, hTHat, hobj0⟩)
        (le_csInf ⟨0, ⟨THat, hTHat, hobj0⟩⟩ hnonneg_set)
    have hν_mem : MemLp Prod.fst 2 ν_w := by
      dsimp only [ν_w]
      rw [← Function.id_comp Prod.fst,
        ← memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable,
        truncatedJointTarget_fst, hmmObsTrajLaw_def, hstat.map_stateProcess_eq]
      exact hstat.memLp_two
    obtain ⟨hsup_eq, _⟩ := conditioning_minimax_duality (ρ := volume) hν_mem π₀
      hstat.memLp_two hstat.absolutelyContinuous
    have hcd := condDistrib_truncatedJointTarget_eq_filterKernel
      π₀ y₀ a hh_meas hh_nonneg hh_int w 0
    have hsup0 : supDualInfMapObjective η_w ν_w = 0 := by
      have hae0 : (fun y : Fin (w - 0) → ObsSpace 1 ↦
          (TauCeti.wassersteinEDist 2 (π₀ : Measure (StateSpace 1))
            (condDistrib Prod.fst Prod.snd ν_w y)).toReal ^ 2) =ᵐ[ν_w.map Prod.snd] 0 := by
        filter_upwards [hcd] with y hy
        have hfk : filterKernel (fun k ↦ a (0 + k))
            (fun k ↦ hh_meas (0 + k)) (fun k ↦ hh_nonneg (0 + k)) π₀ (w - 0) y =
            (π₀ : Measure (StateSpace 1)) := by
          rw [filterKernel_apply]
          exact congrArg Subtype.val (hwin_eq (w - 0) y)
        dsimp only [Pi.zero_apply]
        rw [hy, hfk, TauCeti.wassersteinEDist_self]
        simp
      have hsup_w : supDualInfMapObjective η_w ν_w =
          (1 / 2 : ℝ) * ∫ y, (TauCeti.wassersteinEDist 2 (π₀ : Measure (StateSpace 1))
            (condDistrib Prod.fst Prod.snd ν_w y)).toReal ^ 2 ∂(ν_w.map Prod.snd) := hsup_eq
      rw [hsup_w, integral_congr_ae hae0]
      simp
    rw [optGap_def, hobj0, hinf0, hsup0]
    ring
  exact ⟨hstat, hstab, halg, hTHat, hopt_zero⟩

end NonDegenerateWitness

end Papers.arxiv_2403_15630
