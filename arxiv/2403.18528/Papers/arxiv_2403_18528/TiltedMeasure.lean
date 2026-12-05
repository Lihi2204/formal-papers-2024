module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.DynamicProgramming

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Radon–Nikodym Tilted Posterior Measure and Weighted Return Moments

Formalizes the equivalent change-of-measure construction $Q_{t+}(\bm{\lambda}_t)$ used in the
backward induction proof of Theorem 3.1 (`thm:opt`, Section 3 of Cui, Gao, and Kong,
`arXiv:2403.18528`): defines the Radon–Nikodym tilted posterior factor distribution
$dQ_{t+}/dP_{t+} = h_{t+1}/E_{t+}[h_{t+1}]$ and joint factor-shock law, proves probability
normalization and mutual absolute continuity $Q_{t+} \sim P_{t+}$, expresses weighted return
moments as expectations under $Q_{t+}$, establishes strict positive definiteness of the tilted
excess-return covariance $\bm{\Sigma}_{\bm{b},t+}^{Q_{t+}} \succ 0$ under Assumption 3.1
(`HasPosDefPostReturnCov`), and proves the weighted Bellman block-matrix decomposition and Schur
positivity.

## Main declarations

- `Papers.arxiv_2403_18528.AttentionLQProblem.tiltedPostFactorLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.tiltedPostJointLaw`: tilted posterior factor law
  and joint $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1})$ law under $Q_{t+}(\bm{\lambda}_t)$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.isProbabilityMeasure_tiltedPostFactorLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.tiltedPostFactorLaw_absolutelyContinuous`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.postFactorLaw_absolutelyContinuous_tilted`:
  probability normalization and equivalence $Q_{t+}(\bm{\lambda}_t) \sim P_{t+}$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.tiltedPostReturnMean`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.tiltedPostReturnSecondMoment`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.tiltedPostReturnCov`: tilted first and second
  excess-return moments and covariance matrix, with weighted moment identities and positive
  definiteness `posDef_tiltedPostReturnCov`.
- `Papers.arxiv_2403_18528.AttentionLQProblem.dpBlockCost_eq_tilted_add_stageCost`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.posDef_tiltedBlockMatrix`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpPostVal_pos_via_tilted`: exact block
  decomposition and positive-definiteness proof of the Bellman cost matrix and $h_{t+} > 0$.

## Source correspondence

- Section 3 (`MMV_learning_one_column.tex`, lines 226–254), proof of Theorem 3.1 (`thm:opt`):
  equivalent tilted probability measure $Q_{t+}(\bm{\lambda}_t^\star)$, tilted return moments,
  tilted covariance positive definiteness, and block-matrix decomposition.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2403_18528

section TiltedProbabilityMeasure

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Radon–Nikodym tilted posterior conditional factor distribution $Q_{t+}(\bm{\lambda}_t)$
for $\bm{f}_{t+1}$ given $(\bm{\lambda}_t, \bm{f}_t, \tilde{\bm{s}}_{t+})$ with density
$\frac{dQ_{t+}}{dP_{t+}}(\bm{f}') = \frac{h_{\mathrm{next}}(\Lambda', \bm{f}')}{
E_{t+}[h_{\mathrm{next}}(\Lambda', \bm{f}_{t+1})]}$. -/
noncomputable def tiltedPostFactorLaw (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  (P.postFactorLaw lam f sNorm).withDensity fun fVec ↦
    ENNReal.ofReal (hNext ΛNext fVec.ofLp / P.dpWeightExpectation hNext lam f sNorm ΛNext)

/-- Definitional unfolding of `tiltedPostFactorLaw`. -/
lemma tiltedPostFactorLaw_def (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostFactorLaw hNext lam f sNorm ΛNext =
      (P.postFactorLaw lam f sNorm).withDensity fun fVec ↦
        ENNReal.ofReal
          (hNext ΛNext fVec.ofLp / P.dpWeightExpectation hNext lam f sNorm ΛNext) := by
  rfl

/-- Tilted posterior joint distribution of $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1})$ under
$Q_{t+}(\bm{\lambda}_t)$, pairing `tiltedPostFactorLaw` with the independent idiosyncratic return
shock $\bm{\epsilon}_{t+1} \sim \mathcal{N}(\bm{0}, \bm{\Sigma}_{\bm{\epsilon}})$. -/
noncomputable def tiltedPostJointLaw (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
  (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext).prod (multivariateGaussian 0 P.sigmaEps)

/-- Definitional unfolding of `tiltedPostJointLaw`. -/
lemma tiltedPostJointLaw_def (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostJointLaw hNext lam f sNorm ΛNext =
      (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext).prod
        (multivariateGaussian 0 P.sigmaEps) := by
  rfl

/-- Conditional mean of $\bm{b}_{t+1} = \bm{c} + \bm{D}\bm{f}_{t+1} + \bm{\epsilon}_{t+1}$
under the tilted probability measure $Q_{t+}(\bm{\lambda}_t)$. -/
noncomputable def tiltedPostReturnMean (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Fin n → ℝ :=
  fun i ↦ ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
    (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i
    ∂(P.tiltedPostJointLaw hNext lam f sNorm ΛNext)

/-- Definitional unfolding of `tiltedPostReturnMean`. -/
lemma tiltedPostReturnMean_def (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostReturnMean hNext lam f sNorm ΛNext =
      fun i ↦ ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i
        ∂(P.tiltedPostJointLaw hNext lam f sNorm ΛNext) := by
  rfl

/-- Conditional second-moment matrix $E_{t+}^{Q_{t+}}[\bm{b}_{t+1}\bm{b}_{t+1}^\top]$ under the
tilted probability measure $Q_{t+}(\bm{\lambda}_t)$. -/
noncomputable def tiltedPostReturnSecondMoment (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
    (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) j
    ∂(P.tiltedPostJointLaw hNext lam f sNorm ΛNext)

/-- Definitional unfolding of `tiltedPostReturnSecondMoment`. -/
lemma tiltedPostReturnSecondMoment_def (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext =
      Matrix.of fun i j ↦ ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) j
        ∂(P.tiltedPostJointLaw hNext lam f sNorm ΛNext) := by
  rfl

/-- Conditional covariance matrix $\bm{\Sigma}_{\bm{b},t+}^{Q_{t+}}(\bm{\lambda}_t) =
E_{t+}^{Q_{t+}}[\bm{b}_{t+1}\bm{b}_{t+1}^\top] -
E_{t+}^{Q_{t+}}[\bm{b}_{t+1}] E_{t+}^{Q_{t+}}[\bm{b}_{t+1}]^\top$ under $Q_{t+}$. -/
noncomputable def tiltedPostReturnCov (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext -
    Matrix.vecMulVec (P.tiltedPostReturnMean hNext lam f sNorm ΛNext)
      (P.tiltedPostReturnMean hNext lam f sNorm ΛNext)

/-- Definitional unfolding of `tiltedPostReturnCov`. -/
lemma tiltedPostReturnCov_def (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostReturnCov hNext lam f sNorm ΛNext =
      P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext -
        Matrix.vecMulVec (P.tiltedPostReturnMean hNext lam f sNorm ΛNext)
          (P.tiltedPostReturnMean hNext lam f sNorm ΛNext) := by
  rfl

/-- Strict positivity of the normalizing denominator `dpWeightExpectation` when `hNext` is
continuous, bounded, and strictly positive on `[0, ∞) × ℝ^k`. -/
lemma dpWeightExpectation_pos {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    0 < P.dpWeightExpectation hNext lam f sNorm ΛNext := by
  let Ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
    hNext ΛNext (P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z.ofLp)
  have hcont_h : Continuous (fun v : Fin k → ℝ ↦ hNext ΛNext v) :=
    hh_cont.comp (continuous_const.prodMk continuous_id)
  have hΨ_cont : Continuous Ψ := hcont_h.comp
    (continuous_const.add ((continuous_const.matrix_mulVec continuous_id).comp (by fun_prop)))
  have hΨ_int : Integrable Ψ (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    refine (integrable_const C).mono' hΨ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext
      (P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z.ofLp) hΛNext
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hΨ_nn : ∀ z, 0 ≤ Ψ z := fun z ↦ (hh_pos ΛNext _ hΛNext).le
  have hΨ_0 : Ψ 0 ≠ 0 := (hh_pos ΛNext _ hΛNext).ne'
  rw [P.dpWeightExpectation_def, P.postFactorLaw_integral_eq_stdGaussian hcont_h lam f sNorm]
  let : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    stdGaussian_isOpenPosMeasure k
  exact integral_pos_of_integrable_nonneg_ne_zero hΨ_cont hΨ_int hΨ_nn hΨ_0

/-- The tilted posterior factor law `tiltedPostFactorLaw` is a probability measure. -/
lemma isProbabilityMeasure_tiltedPostFactorLaw {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    IsProbabilityMeasure (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) := by
  let m0 := P.dpWeightExpectation hNext lam f sNorm ΛNext
  have hm0_pos : 0 < m0 := P.dpWeightExpectation_pos hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  let ρ : EuclideanSpace ℝ (Fin k) → ℝ := fun fVec ↦ hNext ΛNext fVec.ofLp / m0
  have hρ_nn : ∀ fVec, 0 ≤ ρ fVec := fun fVec ↦
    div_nonneg (hh_pos ΛNext fVec.ofLp hΛNext).le hm0_pos.le
  have hint0 := (P.dpMoment_integrable_of_bound hC hh_cont hh_bound lam f sNorm hΛNext).1
  have hρ_int : Integrable ρ (P.postFactorLaw lam f sNorm) := hint0.div_const m0
  have hρ_one : ∫ fVec, ρ fVec ∂(P.postFactorLaw lam f sNorm) = 1 := by
    change (∫ fVec, hNext ΛNext fVec.ofLp / m0 ∂(P.postFactorLaw lam f sNorm)) = 1
    rw [integral_div, ← dpWeightExpectation_def]
    exact div_self hm0_pos.ne'
  refine ⟨?_⟩
  rw [tiltedPostFactorLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (Filter.Eventually.of_forall hρ_nn), hρ_one,
    ENNReal.ofReal_one]

/-- The tilted joint law `tiltedPostJointLaw` on $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1})$ is a
probability measure. -/
lemma isProbabilityMeasure_tiltedPostJointLaw {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    IsProbabilityMeasure (P.tiltedPostJointLaw hNext lam f sNorm ΛNext) := by
  have : IsProbabilityMeasure (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) :=
    P.isProbabilityMeasure_tiltedPostFactorLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  rw [tiltedPostJointLaw_def]
  infer_instance

/-- Absolute continuity $Q_{t+}(\bm{\lambda}_t) \ll P_{t+}$ on the factor space. -/
theorem tiltedPostFactorLaw_absolutelyContinuous (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostFactorLaw hNext lam f sNorm ΛNext ≪ P.postFactorLaw lam f sNorm := by
  rw [tiltedPostFactorLaw_def]
  exact withDensity_absolutelyContinuous _ _

/-- Absolute continuity $P_{t+} \ll Q_{t+}(\bm{\lambda}_t)$ on the factor space whenever
`hNext` is strictly positive, bounded, and continuous on `[0, ∞) × ℝ^k`. -/
theorem postFactorLaw_absolutelyContinuous_tilted {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    P.postFactorLaw lam f sNorm ≪ P.tiltedPostFactorLaw hNext lam f sNorm ΛNext := by
  have hm0_pos : 0 < P.dpWeightExpectation hNext lam f sNorm ΛNext :=
    P.dpWeightExpectation_pos hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  let w : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun fVec ↦ hNext ΛNext fVec.ofLp / P.dpWeightExpectation hNext lam f sNorm ΛNext
  have hw_cont : Continuous w :=
    ((hh_cont.comp (continuous_const.prodMk continuous_id)).comp (by fun_prop)).div_const _
  rw [tiltedPostFactorLaw_def]
  exact absolutelyContinuous_withDensity_ofReal hw_cont.measurable.aemeasurable
    (Filter.Eventually.of_forall fun fVec ↦ div_pos (hh_pos ΛNext fVec.ofLp hΛNext) hm0_pos)

/-- Joint absolute continuity $Q_{t+} \ll P_{t+}$ on $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1})$. -/
theorem tiltedPostJointLaw_absolutelyContinuous (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.tiltedPostJointLaw hNext lam f sNorm ΛNext ≪
      (P.postFactorLaw lam f sNorm).prod (multivariateGaussian 0 P.sigmaEps) := by
  rw [tiltedPostJointLaw_def]
  exact (P.tiltedPostFactorLaw_absolutelyContinuous hNext lam f sNorm ΛNext).prod
    Measure.AbsolutelyContinuous.rfl

/-- Joint absolute continuity $P_{t+} \ll Q_{t+}$ on $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1})$. -/
theorem postJointLaw_absolutelyContinuous_tilted {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (P.postFactorLaw lam f sNorm).prod (multivariateGaussian 0 P.sigmaEps) ≪
      P.tiltedPostJointLaw hNext lam f sNorm ΛNext := by
  have : IsProbabilityMeasure (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) :=
    P.isProbabilityMeasure_tiltedPostFactorLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  rw [tiltedPostJointLaw_def]
  exact (P.postFactorLaw_absolutelyContinuous_tilted hC hh_cont hh_bound hh_pos lam f sNorm
    hΛNext).prod Measure.AbsolutelyContinuous.rfl

private lemma tiltedDensity_spec {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    let m0 := P.dpWeightExpectation hNext lam f sNorm ΛNext
    let ρ : EuclideanSpace ℝ (Fin k) → ℝ := fun fVec ↦ hNext ΛNext fVec.ofLp / m0
    0 < m0 ∧ AEMeasurable ρ (P.postFactorLaw lam f sNorm) ∧
      (0 ≤ᵐ[P.postFactorLaw lam f sNorm] ρ) := by
  have hm0_pos : 0 < P.dpWeightExpectation hNext lam f sNorm ΛNext :=
    P.dpWeightExpectation_pos hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hρ_meas : AEMeasurable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
      hNext ΛNext fVec.ofLp / P.dpWeightExpectation hNext lam f sNorm ΛNext)
      (P.postFactorLaw lam f sNorm) :=
    (((hh_cont.comp (continuous_const.prodMk continuous_id)).comp
      (by fun_prop)).div_const _).measurable.aemeasurable
  have hρ_nn : 0 ≤ᵐ[P.postFactorLaw lam f sNorm] fun fVec : EuclideanSpace ℝ (Fin k) ↦
      hNext ΛNext fVec.ofLp / P.dpWeightExpectation hNext lam f sNorm ΛNext :=
    Filter.Eventually.of_forall fun fVec ↦
      div_nonneg (hh_pos ΛNext fVec.ofLp hΛNext).le hm0_pos.le
  exact ⟨hm0_pos, hρ_meas, hρ_nn⟩

private lemma tilted_factor_integrable {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    let μQ := P.tiltedPostFactorLaw hNext lam f sNorm ΛNext
    (∀ i, Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ fVec.ofLp) i) μQ) ∧
      (∀ i j, Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) μQ) := by
  intro μQ
  have : IsProbabilityMeasure μQ :=
    P.isProbabilityMeasure_tiltedPostFactorLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  obtain ⟨_, hρ_meas, hρ_nn⟩ :=
    P.tiltedDensity_spec hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  let m0 := P.dpWeightExpectation hNext lam f sNorm ΛNext
  let ρ : EuclideanSpace ℝ (Fin k) → ℝ := fun fVec ↦ hNext ΛNext fVec.ofLp / m0
  have hint := P.dpMoment_integrable_of_bound hC hh_cont hh_bound lam f sNorm hΛNext
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [show μQ = (P.postFactorLaw lam f sNorm).withDensity fun fVec ↦ ENNReal.ofReal (ρ fVec)
        from P.tiltedPostFactorLaw_def hNext lam f sNorm ΛNext,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_meas hρ_nn]
    exact ((hint.2.1 i).div_const m0).congr (Filter.Eventually.of_forall fun fVec ↦ by
      dsimp only [ρ, smul_eq_mul]; ring)
  · have hsum : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        hNext ΛNext fVec.ofLp * ((P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))
        (P.postFactorLaw lam f sNorm) := by
      have heq : (fun fVec : EuclideanSpace ℝ (Fin k) ↦
            hNext ΛNext fVec.ofLp * ((P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) =
          fun fVec ↦ hNext ΛNext fVec.ofLp * (P.sigmaEps i j +
            (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) -
            P.sigmaEps i j * hNext ΛNext fVec.ofLp := funext fun fVec ↦ by ring
      rw [heq]
      exact (hint.2.2 i j).sub (hint.1.const_mul _)
    rw [show μQ = (P.postFactorLaw lam f sNorm).withDensity fun fVec ↦ ENNReal.ofReal (ρ fVec)
        from P.tiltedPostFactorLaw_def hNext lam f sNorm ΛNext,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_meas hρ_nn]
    exact (hsum.div_const m0).congr (Filter.Eventually.of_forall fun fVec ↦ by
      dsimp only [ρ, smul_eq_mul]; ring)

private lemma eps_coord_integrable (i : Fin n) :
    Integrable (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i)
      (multivariateGaussian 0 P.sigmaEps) := by
  simpa using (IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    P.sigmaEps) (EuclideanSpace.proj i) 1 (by simp)).integrable le_rfl

private lemma eps_coord_integral (i : Fin n) :
    ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i ∂(multivariateGaussian 0 P.sigmaEps) = 0 := by
  simp [TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps i]

private lemma eps_coord_mul_integrable (i j : Fin n) :
    Integrable (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i * e.ofLp j)
      (multivariateGaussian 0 P.sigmaEps) :=
  (IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps)
    (EuclideanSpace.proj i) 2 (by simp)).integrable_mul
    (IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps)
      (EuclideanSpace.proj j) 2 (by simp))

private lemma eps_coord_mul_integral (i j : Fin n) :
    ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i * e.ofLp j ∂(multivariateGaussian 0 P.sigmaEps) =
      P.sigmaEps i j := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps
  have hmem (r : Fin n) : MemLp (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp r) 2 μ := by
    simpa using IsGaussian.memLp_dual μ (EuclideanSpace.proj r) 2 (by simp)
  have hcov := covariance_eq_sub (hmem i) (hmem j)
  have hcov_eval := covariance_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) P.sigmaEps_posSemidef i j
  have hi0 := P.eps_coord_integral i
  have hj0 := P.eps_coord_integral j
  change cov[fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i,
    fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp j; μ] = P.sigmaEps i j at hcov_eval
  dsimp only [Pi.mul_apply] at hcov
  rw [hcov_eval, hi0, hj0] at hcov
  linarith

private lemma tilted_joint_pieces_integrable {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) (i j : Fin n) :
    let ν := P.tiltedPostJointLaw hNext lam f sNorm ΛNext
    Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        (P.c + P.D *ᵥ p.1.ofLp) i * (1 : ℝ)) ν ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        (1 : ℝ) * p.2.ofLp i) ν ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        ((P.c + P.D *ᵥ p.1.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp) j) * (1 : ℝ)) ν ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        (P.c + P.D *ᵥ p.1.ofLp) i * p.2.ofLp j) ν ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        (P.c + P.D *ᵥ p.1.ofLp) j * p.2.ofLp i) ν ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        (1 : ℝ) * (p.2.ofLp i * p.2.ofLp j)) ν := by
  intro ν
  have : IsProbabilityMeasure (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) :=
    P.isProbabilityMeasure_tiltedPostFactorLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hf_int := P.tilted_factor_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  dsimp only [ν]
  rw [P.tiltedPostJointLaw_def]
  exact ⟨(hf_int.1 i).mul_prod (integrable_const (1 : ℝ)),
    (integrable_const (1 : ℝ)).mul_prod (P.eps_coord_integrable i),
    (hf_int.2 i j).mul_prod (integrable_const (1 : ℝ)),
    (hf_int.1 i).mul_prod (P.eps_coord_integrable j),
    (hf_int.1 j).mul_prod (P.eps_coord_integrable i),
    (integrable_const (1 : ℝ)).mul_prod (P.eps_coord_mul_integrable i j)⟩

private lemma tilted_joint_return_integrable {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    let ν := P.tiltedPostJointLaw hNext lam f sNorm ΛNext
    (∀ i, Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i) ν) ∧
    (∀ i j, Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) j) ν) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ :=
      P.tilted_joint_pieces_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext i i
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun p ↦ by simp)
  · obtain ⟨_, _, h1, h2, h3, h4⟩ :=
      P.tilted_joint_pieces_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext i j
    exact (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun p ↦ by
      simp only [Pi.add_apply]; ring)

/-- Reduction of `tiltedPostReturnMean` to an integral over `tiltedPostFactorLaw`. -/
lemma tiltedPostReturnMean_eq_factorIntegral {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) (i : Fin n) :
    P.tiltedPostReturnMean hNext lam f sNorm ΛNext i =
      ∫ fVec : EuclideanSpace ℝ (Fin k), (P.c + P.D *ᵥ fVec.ofLp) i
        ∂(P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) := by
  let μQ := P.tiltedPostFactorLaw hNext lam f sNorm ΛNext
  let μEps := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps
  have : IsProbabilityMeasure μQ :=
    P.isProbabilityMeasure_tiltedPostFactorLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  obtain ⟨h1, h2, _⟩ :=
    P.tilted_joint_pieces_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext i i
  rw [P.tiltedPostJointLaw_def] at h1 h2
  rw [tiltedPostReturnMean_def, tiltedPostJointLaw_def]
  have hsplit : (∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i ∂(μQ.prod μEps)) =
      (∫ p, (P.c + P.D *ᵥ p.1.ofLp) i * (1 : ℝ) ∂(μQ.prod μEps)) +
        (∫ p, (1 : ℝ) * p.2.ofLp i ∂(μQ.prod μEps)) := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp
  change ∫ p, (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i ∂(μQ.prod μEps) = _
  rw [hsplit,
    integral_prod_mul (fun x : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ x.ofLp) i)
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)),
    integral_prod_mul (fun _ : EuclideanSpace ℝ (Fin k) ↦ (1 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i)]
  have hμEps : (∫ _ : EuclideanSpace ℝ (Fin n), (1 : ℝ) ∂μEps) = 1 := by simp [μEps]
  rw [hμEps, mul_one, P.eps_coord_integral i, mul_zero, add_zero]

/-- Reduction of `tiltedPostReturnSecondMoment` to an integral over `tiltedPostFactorLaw`. -/
lemma tiltedPostReturnSecondMoment_eq_factorIntegral {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) (i j : Fin n) :
    P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext i j =
      ∫ fVec : EuclideanSpace ℝ (Fin k),
        (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)
        ∂(P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) := by
  let μQ := P.tiltedPostFactorLaw hNext lam f sNorm ΛNext
  let μEps := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps
  have : IsProbabilityMeasure μQ :=
    P.isProbabilityMeasure_tiltedPostFactorLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hf_int := P.tilted_factor_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  obtain ⟨_, _, h1, h2, h3, h4⟩ :=
    P.tilted_joint_pieces_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext i j
  rw [P.tiltedPostJointLaw_def] at h1 h2 h3 h4
  have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      ((P.c + P.D *ᵥ p.1.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp) j) * (1 : ℝ) +
        (P.c + P.D *ᵥ p.1.ofLp) i * p.2.ofLp j) (μQ.prod μEps) := h1.add h2
  have h123 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      (((P.c + P.D *ᵥ p.1.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp) j) * (1 : ℝ) +
        (P.c + P.D *ᵥ p.1.ofLp) i * p.2.ofLp j) +
        (P.c + P.D *ᵥ p.1.ofLp) j * p.2.ofLp i) (μQ.prod μEps) := h12.add h3
  rw [tiltedPostReturnSecondMoment_def, Matrix.of_apply, tiltedPostJointLaw_def]
  have hsplit : (∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i *
          (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) j ∂(μQ.prod μEps)) =
      (((∫ p, ((P.c + P.D *ᵥ p.1.ofLp) i * (P.c + P.D *ᵥ p.1.ofLp) j) * (1 : ℝ)
          ∂(μQ.prod μEps)) +
        (∫ p, (P.c + P.D *ᵥ p.1.ofLp) i * p.2.ofLp j ∂(μQ.prod μEps))) +
        (∫ p, (P.c + P.D *ᵥ p.1.ofLp) j * p.2.ofLp i ∂(μQ.prod μEps))) +
        (∫ p, (1 : ℝ) * (p.2.ofLp i * p.2.ofLp j) ∂(μQ.prod μEps)) := by
    rw [← integral_add h1 h2, ← integral_add h12 h3, ← integral_add h123 h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply]; ring
  change ∫ p, (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) i *
      (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) j ∂(μQ.prod μEps) = _
  rw [hsplit,
    integral_prod_mul (fun x : EuclideanSpace ℝ (Fin k) ↦
      (P.c + P.D *ᵥ x.ofLp) i * (P.c + P.D *ᵥ x.ofLp) j)
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)),
    integral_prod_mul (fun x : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ x.ofLp) i)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j),
    integral_prod_mul (fun x : EuclideanSpace ℝ (Fin k) ↦ (P.c + P.D *ᵥ x.ofLp) j)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i),
    integral_prod_mul (fun _ : EuclideanSpace ℝ (Fin k) ↦ (1 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i * y.ofLp j)]
  have hμEps : (∫ _ : EuclideanSpace ℝ (Fin n), (1 : ℝ) ∂μEps) = 1 := by simp [μEps]
  have hμQ : (∫ _ : EuclideanSpace ℝ (Fin k), (1 : ℝ) ∂μQ) = 1 := by simp
  have hμQr : μQ.real Set.univ = 1 := by simp
  rw [hμEps, hμQ, mul_one, one_mul, P.eps_coord_integral j, P.eps_coord_integral i,
    P.eps_coord_mul_integral i j, mul_zero, mul_zero, add_zero, add_zero,
    integral_add (integrable_const _) (hf_int.2 i j), integral_const, hμQr, smul_eq_mul,
    one_mul, add_comm]

private lemma dpWeightExpectation_mul_integral_tilted {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext)
    (g : (Fin k → ℝ) → ℝ) :
    P.dpWeightExpectation hNext lam f sNorm ΛNext *
        (∫ fVec : EuclideanSpace ℝ (Fin k), g fVec.ofLp
          ∂(P.tiltedPostFactorLaw hNext lam f sNorm ΛNext)) =
      ∫ fVec : EuclideanSpace ℝ (Fin k), hNext ΛNext fVec.ofLp * g fVec.ofLp
        ∂(P.postFactorLaw lam f sNorm) := by
  obtain ⟨hm0_pos, hρ_meas, hρ_nn⟩ :=
    P.tiltedDensity_spec hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  rw [tiltedPostFactorLaw_def, TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
  dsimp only [smul_eq_mul]
  change P.dpWeightExpectation hNext lam f sNorm ΛNext *
      (hNext ΛNext fVec.ofLp / P.dpWeightExpectation hNext lam f sNorm ΛNext * g fVec.ofLp) =
    hNext ΛNext fVec.ofLp * g fVec.ofLp
  rw [← mul_assoc, mul_div_cancel₀ _ hm0_pos.ne']

/-- Radon–Nikodym weighted first-moment identity:
$E_{t+}[h_{\mathrm{next}}] \cdot E_{t+}^{Q_{t+}}[\bm{b}_{t+1}] =
E_{t+}[h_{\mathrm{next}} \bm{b}_{t+1}]$. -/
theorem dpWeightExpectation_smul_tiltedPostReturnMean {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    P.dpWeightExpectation hNext lam f sNorm ΛNext •
        P.tiltedPostReturnMean hNext lam f sNorm ΛNext =
      P.dpReturnFirstMoment hNext lam f sNorm ΛNext := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul,
    P.tiltedPostReturnMean_eq_factorIntegral hC hh_cont hh_bound hh_pos lam f sNorm hΛNext i,
    dpReturnFirstMoment_def]
  exact P.dpWeightExpectation_mul_integral_tilted hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
    fun v ↦ (P.c + P.D *ᵥ v) i

/-- Radon–Nikodym weighted second-moment identity:
$E_{t+}[h_{\mathrm{next}}] \cdot E_{t+}^{Q_{t+}}[\bm{b}_{t+1}\bm{b}_{t+1}^\top] =
E_{t+}[h_{\mathrm{next}} \bm{b}_{t+1}\bm{b}_{t+1}^\top]$. -/
theorem dpWeightExpectation_smul_tiltedPostReturnSecondMoment {hNext : ℝ → (Fin k → ℝ) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    P.dpWeightExpectation hNext lam f sNorm ΛNext •
        P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext =
      P.dpReturnSecondMoment hNext lam f sNorm ΛNext := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul,
    P.tiltedPostReturnSecondMoment_eq_factorIntegral hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
      i j,
    dpReturnSecondMoment_def, Matrix.of_apply]
  exact P.dpWeightExpectation_mul_integral_tilted hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
    fun v ↦ P.sigmaEps i j + (P.c + P.D *ᵥ v) i * (P.c + P.D *ᵥ v) j

private lemma dotProduct_tiltedPostReturnCov_eq {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) (u : Fin n → ℝ) :
    let ν := P.tiltedPostJointLaw hNext lam f sNorm ΛNext
    let c0 := u ⬝ᵥ P.tiltedPostReturnMean hNext lam f sNorm ΛNext
    u ⬝ᵥ (P.tiltedPostReturnCov hNext lam f sNorm ΛNext *ᵥ u) =
      ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        (u ⬝ᵥ (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp) - c0) ^ 2 ∂ν := by
  intro ν c0
  have : IsProbabilityMeasure ν :=
    P.isProbabilityMeasure_tiltedPostJointLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hint := P.tilted_joint_return_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  let b : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun p ↦ P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp
  have hX_int : Integrable (fun p ↦ u ⬝ᵥ b p) ν := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun i _ ↦ (hint.1 i).const_mul (u i)
  have hX2_int : Integrable (fun p ↦ (u ⬝ᵥ b p) ^ 2) ν := by
    have heq : (fun p ↦ (u ⬝ᵥ b p) ^ 2) =
        fun p ↦ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (b p i * b p j) := funext fun p ↦ by
      simp only [dotProduct, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint.2 i j).const_mul _
  have hEX : ∫ p, u ⬝ᵥ b p ∂ν = c0 := by
    simp only [c0, dotProduct, tiltedPostReturnMean_def]
    rw [integral_finsetSum _ fun i _ ↦ (hint.1 i).const_mul (u i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  have hEX2 : ∫ p, (u ⬝ᵥ b p) ^ 2 ∂ν =
      u ⬝ᵥ (P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext *ᵥ u) := by
    have heq : (fun p ↦ (u ⬝ᵥ b p) ^ 2) =
        fun p ↦ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (b p i * b p j) := funext fun p ↦ by
      simp only [dotProduct, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hint.2 i j).const_mul _]
    simp only [dotProduct, Matrix.mulVec, tiltedPostReturnSecondMoment_def, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint.2 i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  have hvec : u ⬝ᵥ (Matrix.vecMulVec (P.tiltedPostReturnMean hNext lam f sNorm ΛNext)
      (P.tiltedPostReturnMean hNext lam f sNorm ΛNext) *ᵥ u) = c0 ^ 2 := by
    simp only [c0, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub_int : Integrable (fun p ↦ (u ⬝ᵥ b p) ^ 2 - 2 * c0 * (u ⬝ᵥ b p)) ν :=
    hX2_int.sub (hX_int.const_mul (2 * c0))
  have hexp : ∫ p, (u ⬝ᵥ b p - c0) ^ 2 ∂ν =
      ((∫ p, (u ⬝ᵥ b p) ^ 2 ∂ν) - 2 * c0 * ∫ p, u ⬝ᵥ b p ∂ν) +
        ∫ _ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n), c0 ^ 2 ∂ν := by
    rw [← integral_const_mul (2 * c0) (fun p ↦ u ⬝ᵥ b p), ← integral_sub hX2_int
        (hX_int.const_mul (2 * c0)), ← integral_add hsub_int (integrable_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    ring
  have hνr : ν.real Set.univ = 1 := by simp
  rw [tiltedPostReturnCov_def, Matrix.sub_mulVec, dotProduct_sub, hvec, hexp, hEX, hEX2,
    integral_const, hνr, smul_eq_mul, one_mul]
  ring

/-- Strict positive definiteness of the tilted excess-return covariance matrix
$\bm{\Sigma}_{\bm{b},t+}^{Q_{t+}}(\bm{\lambda}_t) \succ 0$ under `HasPosDefPostReturnCov P`,
proved directly from the equivalence $Q_{t+}(\bm{\lambda}_t) \sim P_{t+}$. -/
theorem posDef_tiltedPostReturnCov [HasPosDefPostReturnCov P]
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (P.tiltedPostReturnCov hNext lam f sNorm ΛNext).PosDef := by
  have hsymm : (P.tiltedPostReturnCov hNext lam f sNorm ΛNext).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, tiltedPostReturnCov_def,
      Matrix.sub_apply, tiltedPostReturnSecondMoment_def, Matrix.of_apply,
      Matrix.vecMulVec_apply]
    congr 1
    · congr 1; funext p; ring
    · ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun u hu ↦ ?_
  by_contra hle
  have hnonpos : u ⬝ᵥ (P.tiltedPostReturnCov hNext lam f sNorm ΛNext *ᵥ u) ≤ 0 := by
    simpa only [star_trivial] using not_lt.mp hle
  let ν := P.tiltedPostJointLaw hNext lam f sNorm ΛNext
  have : IsProbabilityMeasure ν :=
    P.isProbabilityMeasure_tiltedPostJointLaw hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  let c0 := u ⬝ᵥ P.tiltedPostReturnMean hNext lam f sNorm ΛNext
  let b : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun p ↦ P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp
  have hcov_eq := P.dotProduct_tiltedPostReturnCov_eq hC hh_cont hh_bound hh_pos lam f sNorm
    hΛNext u
  have hint_joint := P.tilted_joint_return_integrable hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hX_int : Integrable (fun p ↦ u ⬝ᵥ b p) ν := by
    simp only [dotProduct]; exact integrable_finsetSum _ fun i _ ↦ (hint_joint.1 i).const_mul (u i)
  have hX2_int : Integrable (fun p ↦ (u ⬝ᵥ b p) ^ 2) ν := by
    have heq : (fun p ↦ (u ⬝ᵥ b p) ^ 2) =
        fun p ↦ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (b p i * b p j) := funext fun p ↦ by
      simp only [dotProduct, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_joint.2 i j).const_mul _
  have hsq_int : Integrable (fun p ↦ (u ⬝ᵥ b p - c0) ^ 2) ν := by
    have heq : (fun p ↦ (u ⬝ᵥ b p - c0) ^ 2) =
        fun p ↦ (u ⬝ᵥ b p) ^ 2 - 2 * c0 * (u ⬝ᵥ b p) + c0 ^ 2 := funext fun _ ↦ by ring
    rw [heq]; exact (hX2_int.sub (hX_int.const_mul (2 * c0))).add (integrable_const _)
  have hzero_int : ∫ p, (u ⬝ᵥ b p - c0) ^ 2 ∂ν = 0 :=
    le_antisymm (by rw [← hcov_eq]; exact hnonpos)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_sq : (fun p ↦ (u ⬝ᵥ b p - c0) ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hzero_int
  have hae_ν : ∀ᵐ p ∂ν, u ⬝ᵥ b p = c0 := hae_sq.mono fun p hp ↦ by
    have hsub : u ⬝ᵥ b p - c0 = 0 := sq_eq_zero_iff.mp hp
    linarith
  have hae_JP : ∀ᵐ p ∂((P.postFactorLaw lam f sNorm).prod (multivariateGaussian 0 P.sigmaEps)),
      u ⬝ᵥ b p = c0 :=
    (P.postJointLaw_absolutelyContinuous_tilted hC hh_cont hh_bound hh_pos lam f sNorm hΛNext)
      hae_ν
  let φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ WithLp.toLp 2 (b p)
  have hφ_cont : Continuous φ := by
    have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        p.1.ofLp) := by fun_prop
    have hp2 : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
        p.2.ofLp) := by fun_prop
    have hb_cont : Continuous b :=
      (continuous_const.add (continuous_const.matrix_mulVec hp1)).add hp2
    have hto : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
      fun_prop
    exact hto.comp hb_cont
  have hae_R : ∀ᵐ y ∂(P.postReturnLaw lam f sNorm), u ⬝ᵥ y.ofLp = c0 := by
    have hof : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp) := by fun_prop
    have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | u ⬝ᵥ y.ofLp = c0} :=
      (isClosed_eq (continuous_const.dotProduct hof) continuous_const).measurableSet
    rw [← P.map_postReturnLaw lam f sNorm, ae_map_iff hφ_cont.measurable.aemeasurable hS]
    exact hae_JP
  let μR := multivariateGaussian (WithLp.toLp 2 (P.postReturnMean f sNorm lam))
    (P.postReturnCov lam)
  have hμR_eq : P.postReturnLaw lam f sNorm = μR := P.postReturnLaw_def lam f sNorm
  rw [hμR_eq] at hae_R
  have hmem (i : Fin n) : MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) 2 μR := by
    simpa using IsGaussian.memLp_dual μR (EuclideanSpace.proj i) 2 (by simp)
  have hμRr : μR.real Set.univ = 1 := by simp [μR]
  have hEg : ∫ y, u ⬝ᵥ y.ofLp ∂μR = c0 := by
    rw [integral_congr_ae hae_R, integral_const, hμRr, smul_eq_mul, one_mul]
  have hEg2 : ∫ y, (u ⬝ᵥ y.ofLp) ^ 2 ∂μR = c0 ^ 2 := by
    have hae2 : ∀ᵐ y ∂μR, (u ⬝ᵥ y.ofLp) ^ 2 = c0 ^ 2 := hae_R.mono fun y hy ↦ by rw [hy]
    rw [integral_congr_ae hae2, integral_const, hμRr, smul_eq_mul, one_mul]
  have hcov_coord (i j : Fin n) :
      ∫ y : EuclideanSpace ℝ (Fin n), y.ofLp i * y.ofLp j ∂μR -
        (∫ y : EuclideanSpace ℝ (Fin n), y.ofLp i ∂μR) *
          (∫ y : EuclideanSpace ℝ (Fin n), y.ofLp j ∂μR) =
        P.postReturnCov lam i j := by
    have hce := covariance_eq_sub (hmem i) (hmem j)
    have hce_eval := covariance_eval_multivariateGaussian
      (μ := WithLp.toLp 2 (P.postReturnMean f sNorm lam)) (P.posSemidef_postReturnCov lam) i j
    change cov[fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i,
      fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j; μR] = P.postReturnCov lam i j at hce_eval
    dsimp only [Pi.mul_apply] at hce
    linarith
  have hvar_eq : ∫ y, (u ⬝ᵥ y.ofLp) ^ 2 ∂μR - (∫ y, u ⬝ᵥ y.ofLp ∂μR) ^ 2 =
      u ⬝ᵥ (P.postReturnCov lam *ᵥ u) := by
    have h1 : ∫ y, (u ⬝ᵥ y.ofLp) ^ 2 ∂μR =
        ∑ i : Fin n, ∑ j : Fin n,
          (u i * u j) * ∫ y : EuclideanSpace ℝ (Fin n), y.ofLp i * y.ofLp j ∂μR := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (u ⬝ᵥ y.ofLp) ^ 2) =
          fun y ↦ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (y.ofLp i * y.ofLp j) := funext fun y ↦ by
        simp only [dotProduct, pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_ij (i j : Fin n) :
          Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (u i * u j) * (y.ofLp i * y.ofLp j))
            μR :=
        ((hmem i).integrable_mul (hmem j)).const_mul _
      rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have h2 : (∫ y, u ⬝ᵥ y.ofLp ∂μR) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (u i * u j) * ((∫ y : EuclideanSpace ℝ (Fin n), y.ofLp i ∂μR) *
            (∫ y : EuclideanSpace ℝ (Fin n), y.ofLp j ∂μR)) := by
      have hlin : ∫ y, u ⬝ᵥ y.ofLp ∂μR =
          ∑ i : Fin n, u i * ∫ y : EuclideanSpace ℝ (Fin n), y.ofLp i ∂μR := by
        simp only [dotProduct]
        rw [integral_finsetSum _ fun i _ ↦ ((hmem i).integrable one_le_two).const_mul (u i)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      rw [hlin, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, hcov_coord i j]; ring
  have hpos := (P.posDef_postReturnCov_all lam).dotProduct_mulVec_pos hu
  simp only [star_trivial] at hpos
  rw [hEg, hEg2, sub_self] at hvar_eq
  linarith

/-- Exact block-matrix decomposition from the proof of Theorem 3.1:
$\begin{pmatrix} \bm{A}_t + m_0 \bm{M}_{22}^Q & \bm{p}_t + m_0 a_{t+1} \bm{m}_1^Q \\
(\bm{p}_t + m_0 a_{t+1} \bm{m}_1^Q)^\top & q_t + m_0 a_{t+1}^2 \end{pmatrix} =
m_0 \begin{pmatrix} \bm{M}_{22}^Q & a_{t+1}\bm{m}_1^Q \\ a_{t+1}(\bm{m}_1^Q)^\top & a_{t+1}^2
\end{pmatrix} + \bm{B}_t$. -/
theorem dpBlockCost_eq_tilted_add_stageCost (t : Fin T) {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    let m0 := P.dpWeightExpectation hNext lam f sNorm ΛNext
    stageCostMatrix (P.dpGainMatrix t hNext lam f sNorm ΛNext)
      (P.dpCrossVec t hNext lam f sNorm ΛNext)
      (P.dpStateCoeff t hNext lam f sNorm ΛNext) =
      m0 • stageCostMatrix (P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext)
        (P.a t • P.tiltedPostReturnMean hNext lam f sNorm ΛNext) (P.a t ^ 2) +
        stageCostMatrix (P.A t) (P.p t) (P.q t) := by
  intro m0
  have h1 := P.dpWeightExpectation_smul_tiltedPostReturnMean hC hh_cont hh_bound hh_pos lam f sNorm
    hΛNext
  have h2 := P.dpWeightExpectation_smul_tiltedPostReturnSecondMoment hC hh_cont hh_bound hh_pos
    lam f sNorm hΛNext
  rw [dpGainMatrix_def, dpCrossVec_def, dpStateCoeff_def, ← h1, ← h2]
  ext (i | _) (j | _) <;>
    simp only [stageCostMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- Strict positive definiteness of the tilted moment block matrix
$\begin{pmatrix} E_{t+}^{Q_{t+}}[\bm{b}_{t+1}\bm{b}_{t+1}^\top] &
a_{t+1} E_{t+}^{Q_{t+}}[\bm{b}_{t+1}] \\
a_{t+1} E_{t+}^{Q_{t+}}[\bm{b}_{t+1}]^\top & a_{t+1}^2 \end{pmatrix}$ under
`HasPosDefPostReturnCov P`. -/
theorem posDef_tiltedBlockMatrix [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (stageCostMatrix (P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext)
      (P.a t • P.tiltedPostReturnMean hNext lam f sNorm ΛNext) (P.a t ^ 2)).PosDef := by
  have hCov := P.posDef_tiltedPostReturnCov hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  let M2 := P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext
  let m1 := P.tiltedPostReturnMean hNext lam f sNorm ΛNext
  let covQ := P.tiltedPostReturnCov hNext lam f sNorm ΛNext
  have hsymm_M2 : M2.IsSymm := by
    ext i j
    simp only [M2, Matrix.transpose_apply, tiltedPostReturnSecondMoment_def, Matrix.of_apply]
    congr 1; funext p; ring
  have hsymm_blk : (stageCostMatrix M2 (P.a t • m1) (P.a t ^ 2)).IsHermitian := by
    rw [stageCostMatrix_def, Matrix.isHermitian_fromBlocks_iff]
    refine ⟨hsymm_M2, ?_, ?_, ?_⟩ <;> ext i j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm_blk fun w hw ↦ ?_
  let u : Fin n → ℝ := w ∘ Sum.inl
  let v : ℝ := w (Sum.inr ())
  have hw_eq : w = Sum.elim u (fun _ ↦ v) := by ext (i | _) <;> rfl
  rw [hw_eq, star_trivial, dotProduct_stageCostMatrix_mulVec]
  have hsplit : u ⬝ᵥ (M2 *ᵥ u) = u ⬝ᵥ (covQ *ᵥ u) + (u ⬝ᵥ m1) ^ 2 := by
    have hM2 : M2 = covQ + Matrix.vecMulVec m1 m1 := by
      simp only [covQ, tiltedPostReturnCov_def]; abel
    have hvec : u ⬝ᵥ (Matrix.vecMulVec m1 m1 *ᵥ u) = (u ⬝ᵥ m1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hM2, Matrix.add_mulVec, dotProduct_add, hvec]
  have hquad : u ⬝ᵥ (M2 *ᵥ u) + 2 * (u ⬝ᵥ (P.a t • m1)) * v + P.a t ^ 2 * v ^ 2 =
      u ⬝ᵥ (covQ *ᵥ u) + (u ⬝ᵥ m1 + P.a t * v) ^ 2 := by
    rw [hsplit, dotProduct_smul, smul_eq_mul]; ring
  rw [hquad]
  by_cases hu0 : u = 0
  · have hv0 : v ≠ 0 := by
      intro hvv; apply hw; ext (i | _)
      · exact congrFun hu0 i
      · exact hvv
    have h1 : 0 ≤ u ⬝ᵥ (covQ *ᵥ u) := by
      simpa only [star_trivial] using hCov.posSemidef.dotProduct_mulVec_nonneg u
    have h2 : 0 < (u ⬝ᵥ m1 + P.a t * v) ^ 2 := by
      rw [hu0, zero_dotProduct, zero_add]
      exact sq_pos_iff.mpr (mul_ne_zero (P.a_pos t).ne' hv0)
    linarith
  · have h1 : 0 < u ⬝ᵥ (covQ *ᵥ u) := by
      simpa only [star_trivial] using hCov.dotProduct_mulVec_pos hu0
    linarith [sq_nonneg (u ⬝ᵥ m1 + P.a t * v)]

/-- Strict positivity of the post-signal Bellman value coefficient $h_{t+}(\Lambda, \bm{\lambda},
\bm{f}, \tilde{\bm{s}}) > 0$ via the tilted measure $Q_{t+}$ block-matrix decomposition and Schur
complement. -/
theorem dpPostVal_pos_via_tilted [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (Λ : ℝ) (lam f sNorm : Fin k → ℝ) :
    0 < P.dpPostVal t hNext Λ lam f sNorm := by
  let ΛNext := max 0 (Λ - ∑ j, lam j)
  have hΛNext : 0 ≤ ΛNext := le_max_left 0 _
  have hm0_pos : 0 < P.dpWeightExpectation hNext lam f sNorm ΛNext :=
    P.dpWeightExpectation_pos hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hblk := (P.posDef_tiltedBlockMatrix t hC hh_cont hh_bound hh_pos lam f sNorm
    hΛNext).smul hm0_pos
  have hpd := hblk.add_posSemidef (P.B_posSemidef t)
  rw [← P.dpBlockCost_eq_tilted_add_stageCost t hC hh_cont hh_bound hh_pos lam f sNorm hΛNext]
    at hpd
  exact schur_complement_pos hpd

/-- Specialization of the tilted-measure properties to the backward dynamic programming value
coefficient `P.dpValueCoeff (t.1 + 1)`. -/
theorem dpValueCoeff_tilted_properties [HasPosDefPostReturnCov P] (t : Fin T)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    let hNext := P.dpValueCoeff (t.1 + 1)
    IsProbabilityMeasure (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) ∧
      (P.tiltedPostFactorLaw hNext lam f sNorm ΛNext ≪ P.postFactorLaw lam f sNorm) ∧
      (P.postFactorLaw lam f sNorm ≪ P.tiltedPostFactorLaw hNext lam f sNorm ΛNext) ∧
      (P.tiltedPostReturnCov hNext lam f sNorm ΛNext).PosDef ∧
      P.dpWeightExpectation hNext lam f sNorm ΛNext •
          P.tiltedPostReturnMean hNext lam f sNorm ΛNext =
        P.dpReturnFirstMoment hNext lam f sNorm ΛNext ∧
      P.dpWeightExpectation hNext lam f sNorm ΛNext •
          P.tiltedPostReturnSecondMoment hNext lam f sNorm ΛNext =
        P.dpReturnSecondMoment hNext lam f sNorm ΛNext := by
  have ih := P.dpValueCoeff_properties (t.1 + 1)
  have hC := (P.dpUpperBound_pos (t.1 + 1)).le
  have hbd : ∀ Λ' f', 0 ≤ Λ' → 0 ≤ P.dpValueCoeff (t.1 + 1) Λ' f' ∧
      P.dpValueCoeff (t.1 + 1) Λ' f' ≤ P.dpUpperBound (t.1 + 1) :=
    fun Λ' f' _ ↦ ⟨(ih.2.1 Λ' f').le, ih.2.2 Λ' f'⟩
  have hpos : ∀ Λ' f', 0 ≤ Λ' → 0 < P.dpValueCoeff (t.1 + 1) Λ' f' :=
    fun Λ' f' _ ↦ ih.2.1 Λ' f'
  exact
    ⟨P.isProbabilityMeasure_tiltedPostFactorLaw hC ih.1 hbd hpos lam f sNorm hΛNext,
      P.tiltedPostFactorLaw_absolutelyContinuous _ lam f sNorm ΛNext,
      P.postFactorLaw_absolutelyContinuous_tilted hC ih.1 hbd hpos lam f sNorm hΛNext,
      P.posDef_tiltedPostReturnCov hC ih.1 hbd hpos lam f sNorm hΛNext,
      P.dpWeightExpectation_smul_tiltedPostReturnMean hC ih.1 hbd hpos lam f sNorm hΛNext,
      P.dpWeightExpectation_smul_tiltedPostReturnSecondMoment hC ih.1 hbd hpos lam f sNorm hΛNext⟩

end AttentionLQProblem

end TiltedProbabilityMeasure

end Papers.arxiv_2403_18528
