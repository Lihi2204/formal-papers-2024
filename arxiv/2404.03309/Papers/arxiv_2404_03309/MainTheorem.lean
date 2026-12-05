module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naram Mhaisen and George Iosifidis, "Optimistic Online Non-stochastic Control via FTRL",
arXiv:2404.03309 (v2), https://arxiv.org/abs/2404.03309. Original paper copyright (c) 2024
Naram Mhaisen and George Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_03309/README.md. -/

public import Papers.arxiv_2404_03309.DelayedFTRL
public import Papers.arxiv_2404_03309.Dynamics

/-!
# Policy Regret Guarantees for `OptFTRL-C` (Theorem 1 and Corollaries)

This module combines the LTI counterfactual state truncation (Lemma 1 in `Dynamics.lean`), the
separable OCO-M to OCO-D equivalence (Lemma 2 in `Equivalence.lean`), the hybrid hint partial
prediction-error decomposition (`Dynamics.lean`), and the delayed optimistic FTRL regret bound
(Theorem 2 in `DelayedFTRL.lean`) to prove the main policy regret bound of `OptFTRL-C` (Theorem 1)
together with its prediction-commensurate (`O(1)` best-case and `O(m √T)` worst-case) and
memory-commensurate (stateless `d = 0`) corollaries, as well as the Section V two-dimensional
system gradient bound and joint non-vacuity verification. See `README.md` for formalization notes
on the stage-gradient disturbance index and the counterexample
`Papers.arxiv_2404_03309.nscStageCost_sub_ne_inner_printed_grad`.

## Main declarations

* `Papers.arxiv_2404_03309.horizonTruncVec`, `Papers.arxiv_2404_03309.optFtrlControlPolicy`,
  `Papers.arxiv_2404_03309.optFtrlControlAction`,
  `Papers.arxiv_2404_03309.optFtrlControlPolicy_mem_closedBall`,
  `Papers.arxiv_2404_03309.optFtrlControlPolicy_isMinOn`: `OptFTRL-C` controller iterates and DAC
  actions (Algorithm 1, Section IV).
* `Papers.arxiv_2404_03309.partialPredError`, `Papers.arxiv_2404_03309.nscPolicyRegret`: partial
  gradient prediction error `\Delta_t^{(i)}` (Section IV) and DAC policy regret `\mathcal{R}_T`
  (Section I).
* `Papers.arxiv_2404_03309.optFtrlControl_regret_bound`,
  `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_sqrt`,
  `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_of_lipschitzWith`,
  `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_untruncated`: main optimistic policy regret
  bounds for `OptFTRL-C` (Theorem 1).
* `Papers.arxiv_2404_03309.optFtrlControl_regret_exact_predictions`: constant `2 l ε` (`O(1)`)
  policy regret when all cost predictions over `1 ≤ t ≤ T` are exact.
* `Papers.arxiv_2404_03309.sum_partialPredError_le_worst_case`,
  `Papers.arxiv_2404_03309.optFtrlControl_regret_worst_case`:
  worst-case `O(m √T)` policy regret bound with `m = 2 β p w + 2 (1 + δ) α κ_B p w / δ^2`.
* `Papers.arxiv_2404_03309.optFtrlControl_regret_stateless`: stateless
  (`d = 0, \vec{\alpha}_t = \vec{0}`) specialization recovering optimistic online linear
  optimization regret.
* `Papers.arxiv_2404_03309.section5_forwardGrad_norm_le`,
  `Papers.arxiv_2404_03309.section5_regime_non_vacuous`:
  verification of the Section V two-dimensional system gradient bound (`‖G_t‖ ≤ 200√2 ≤ 300`) and
  joint consistency of all Theorem 1 hypotheses on a non-degenerate two-dimensional system.
* `Papers.arxiv_2404_03309.nscStageCost_sub_ne_inner_printed_grad`: explicit one-dimensional
  counterexample showing that the disturbance index `t - i - 2` printed in the Section IV stage
  gradient formula for `i ≥ 1` does not match the gradient of `f_t^{(i)}`.

## Source correspondence

* `arXiv:2404.03309v2`:
  - Policy regret (Section I): `Papers.arxiv_2404_03309.nscPolicyRegret`.
  - Partial prediction error (Section IV): `Papers.arxiv_2404_03309.partialPredError`.
  - Update step, regularization schedule, and Algorithm 1 (`OptFTRL-C`, Section IV):
    `Papers.arxiv_2404_03309.optFtrlControlPolicy`,
    `Papers.arxiv_2404_03309.optFtrlControlAction`,
    `Papers.arxiv_2404_03309.optFtrlControlPolicy_mem_closedBall`,
    `Papers.arxiv_2404_03309.optFtrlControlPolicy_isMinOn`.
  - Theorem 1 (Section IV): `Papers.arxiv_2404_03309.optFtrlControl_regret_bound`,
    `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_sqrt`,
    `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_of_lipschitzWith`,
    `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_untruncated`.
  - Section IV discussion (prediction-commensurate and memory-commensurate bounds):
    `Papers.arxiv_2404_03309.optFtrlControl_regret_exact_predictions`,
    `Papers.arxiv_2404_03309.sum_partialPredError_le_worst_case`,
    `Papers.arxiv_2404_03309.optFtrlControl_regret_worst_case`,
    `Papers.arxiv_2404_03309.optFtrlControl_regret_stateless`.
  - Section V (numerical example): `Papers.arxiv_2404_03309.section5_forwardGrad_norm_le`,
    `Papers.arxiv_2404_03309.section5_regime_non_vacuous`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03309

section L2OpNormSection5

open scoped Matrix.Norms.L2Operator

private lemma l2OpNorm_smul_one {n : ℕ} (c : ℝ) :
    l2OpNorm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ |c| := by
  rw [l2OpNorm_def, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) Matrix.l2_opNorm_one_le

end L2OpNormSection5

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Horizon Truncation, `OptFTRL-C` Controller, and Policy Regret -/

section ControllerDefinitions

/-- Horizon-truncated vector sequence setting post-horizon slots `τ > T` to zero. -/
def horizonTruncVec {n : ℕ} (T : ℕ) (v : ℤ → EuclideanSpace ℝ (Fin n)) (τ : ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  if (T : ℤ) < τ then 0 else v τ

/-- Definitional unfolding of `horizonTruncVec`. -/
lemma horizonTruncVec_def {n : ℕ} (T : ℕ) (v : ℤ → EuclideanSpace ℝ (Fin n)) (τ : ℤ) :
    horizonTruncVec T v τ = if (T : ℤ) < τ then 0 else v τ := rfl

/-- Within the horizon `τ ≤ T`, `horizonTruncVec T v τ` agrees with `v τ`. -/
@[simp]
lemma horizonTruncVec_of_le {n : ℕ} (T : ℕ) (v : ℤ → EuclideanSpace ℝ (Fin n)) {τ : ℤ}
    (hτ : τ ≤ (T : ℤ)) :
    horizonTruncVec T v τ = v τ := by
  rw [horizonTruncVec_def, ite_eq_right (not_lt.mpr hτ)]

/-- Past the horizon `T < τ`, `horizonTruncVec T v τ` vanishes. -/
@[simp]
lemma horizonTruncVec_of_gt {n : ℕ} (T : ℕ) (v : ℤ → EuclideanSpace ℝ (Fin n)) {τ : ℤ}
    (hτ : (T : ℤ) < τ) :
    horizonTruncVec T v τ = 0 := by
  rw [horizonTruncVec_def, ite_eq_left hτ]

/-- Horizon truncation of the zero sequence is identically zero. -/
@[simp]
lemma horizonTruncVec_zero {n : ℕ} (T : ℕ) :
    horizonTruncVec T (0 : ℤ → EuclideanSpace ℝ (Fin n)) = 0 := by
  ext τ i
  rw [horizonTruncVec_def]
  split_ifs <;> rfl

/-- Horizon truncation preserves norm upper bounds `‖v τ‖ ≤ B` whenever `0 ≤ B`. -/
lemma norm_horizonTruncVec_le {n : ℕ} (T : ℕ) {v : ℤ → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hB : 0 ≤ B) {τ : ℤ} (hv : τ ≤ (T : ℤ) → ‖v τ‖ ≤ B) :
    ‖horizonTruncVec T v τ‖ ≤ B := by
  rw [horizonTruncVec_def]
  split_ifs with hlt
  · simpa using hB
  · exact hv (not_lt.mp hlt)

/-- `OptFTRL-C` policy parameter sequence `M_s ∈ \mathbb{R}^{d_u \times (p d_x)}` generated
from delayed forward gradients and hybrid hint matrices. -/
def optFtrlControlPolicy {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (κ_M : ℝ) (p d T : ℕ) : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ :=
  optFtrlIter κ_M
    (nscForwardGrad A B w (horizonTruncVec T α) (horizonTruncVec T β) p d)
    (nscHintMatrix A B w (horizonTruncVec T α) (horizonTruncVec T α_tilde)
      (horizonTruncVec T β) (horizonTruncVec T β_tilde) p d)
    d

/-- Definitional unfolding of `optFtrlControlPolicy`. -/
lemma optFtrlControlPolicy_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (κ_M : ℝ) (p d T : ℕ) :
    optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T =
      optFtrlIter κ_M
        (nscForwardGrad A B w (horizonTruncVec T α) (horizonTruncVec T β) p d)
        (nscHintMatrix A B w (horizonTruncVec T α) (horizonTruncVec T α_tilde)
          (horizonTruncVec T β) (horizonTruncVec T β_tilde) p d)
        d := rfl

/-- `OptFTRL-C` control action `\vec{u}_t = \sum_{j=1}^p M_t^{[j]} \vec{w}_{t-j}` at slot `t`. -/
def optFtrlControlAction {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (κ_M : ℝ) (p d T t : ℕ) : EuclideanSpace ℝ (Fin d_u) :=
  dacAction (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T (t : ℤ)) w (t : ℤ)

/-- Definitional unfolding of `optFtrlControlAction`. -/
lemma optFtrlControlAction_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (κ_M : ℝ) (p d T t : ℕ) :
    optFtrlControlAction A B w α α_tilde β β_tilde κ_M p d T t =
      dacAction (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T (t : ℤ)) w (t : ℤ) := rfl

/-- Every `OptFTRL-C` policy matrix lies in the Frobenius ball
`\mathcal{M} = \{M : \|M\| \le \kappa_M\}`. -/
theorem optFtrlControlPolicy_mem_closedBall {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_M : ℝ} (hκM : 0 ≤ κ_M) (p d T : ℕ) (s : ℤ) :
    ‖optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T s‖ ≤ κ_M := by
  have hmem := optFtrlIter_mem_closedBall hκM
    (nscForwardGrad A B w (horizonTruncVec T α) (horizonTruncVec T β) p d)
    (nscHintMatrix A B w (horizonTruncVec T α) (horizonTruncVec T α_tilde)
      (horizonTruncVec T β) (horizonTruncVec T β_tilde) p d)
    d s
  rw [optFtrlControlPolicy_def]
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- Global constrained optimality (`IsMinOn`) of the `OptFTRL-C` update `M_{t+1}` over
`Metric.closedBall 0 κ_M`. -/
theorem optFtrlControlPolicy_isMinOn {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_M : ℝ} (hκM : 0 ≤ κ_M) (p d T : ℕ) (t : ℤ) :
    IsMinOn
      (fun M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ ↦
        ⟪(∑ i ∈ Finset.Icc 1 (t - (d : ℤ)),
            nscForwardGrad A B w (horizonTruncVec T α) (horizonTruncVec T β) p d i) +
          nscHintMatrix A B w (horizonTruncVec T α) (horizonTruncVec T α_tilde)
            (horizonTruncVec T β) (horizonTruncVec T β_tilde) p d (t + 1), M⟫_ℝ +
          (optFtrlRegParam κ_M
            (fun τ ↦
              ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ,
                  nscForwardGrad A B w (horizonTruncVec T α) (horizonTruncVec T β) p d r) -
                nscHintMatrix A B w (horizonTruncVec T α) (horizonTruncVec T α_tilde)
                  (horizonTruncVec T β) (horizonTruncVec T β_tilde) p d τ‖)
            d (t + 1) / 2) * ‖M‖ ^ 2)
      (Metric.closedBall 0 κ_M)
      (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T (t + 1)) := by
  refine optFtrlIter_isMinOn hκM ?_ d t
  intro s hs
  exact ⟨nscForwardGrad_eq_zero_of_nonpos A B hw_init _ _ p d hs,
    nscHintMatrix_eq_zero_of_nonpos A B hw_init _ _ _ _ p d hs⟩

/-- Partial prediction error `\Delta_\tau^{(k)} = \|G_\tau^{(k)} - \tilde{G}_\tau^{(k)}\|`
at slot `\tau` and attenuation level `k`. -/
def partialPredError {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (τ : ℤ) (k : ℕ) : ℝ :=
  ‖nscStageGrad A B w α β p τ k - nscStageGrad A B w α_tilde β_tilde p τ k‖

/-- Definitional unfolding of `partialPredError`. -/
lemma partialPredError_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (τ : ℤ) (k : ℕ) :
    partialPredError A B w α α_tilde β β_tilde p τ k =
      ‖nscStageGrad A B w α β p τ k - nscStageGrad A B w α_tilde β_tilde p τ k‖ := rfl

/-- `partialPredError` is nonnegative. -/
@[simp]
lemma partialPredError_nonneg {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (τ : ℤ) (k : ℕ) :
    0 ≤ partialPredError A B w α α_tilde β β_tilde p τ k :=
  norm_nonneg _

/-- When the predicted cost parameters equal the true cost parameters at slot `\tau`,
`partialPredError` vanishes. -/
lemma partialPredError_eq_zero_of_eq {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    {α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u)}
    (p : ℕ) {τ : ℤ} (hα : α_tilde τ = α τ) (hβ : β_tilde τ = β τ) (k : ℕ) :
    partialPredError A B w α α_tilde β β_tilde p τ k = 0 := by
  rw [partialPredError_def]
  cases k with
  | zero =>
      rw [nscStageGrad_zero, nscStageGrad_zero, hβ, sub_self, norm_zero]
  | succ k' =>
      rw [nscStageGrad_succ, nscStageGrad_succ, hα, sub_self, norm_zero]

/-- Horizon-truncated partial prediction error equals `0` for `T < τ` and `partialPredError` for
`τ ≤ T`. -/
lemma partialPredError_horizonTruncVec_eq {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p T : ℕ) (τ : ℤ) (k : ℕ) :
    partialPredError A B w (horizonTruncVec T α) (horizonTruncVec T α_tilde)
        (horizonTruncVec T β) (horizonTruncVec T β_tilde) p τ k =
      if (T : ℤ) < τ then 0 else partialPredError A B w α α_tilde β β_tilde p τ k := by
  by_cases hlt : (T : ℤ) < τ
  · rw [ite_eq_left hlt, partialPredError_def]
    cases k with
    | zero =>
        rw [nscStageGrad_zero, nscStageGrad_zero, horizonTruncVec_of_gt T β hlt,
          horizonTruncVec_of_gt T β_tilde hlt, sub_self, norm_zero]
    | succ k' =>
        rw [nscStageGrad_succ, nscStageGrad_succ, horizonTruncVec_of_gt T α hlt,
          horizonTruncVec_of_gt T α_tilde hlt, sub_self, norm_zero]
  · have hle : τ ≤ (T : ℤ) := not_lt.mp hlt
    rw [ite_eq_right hlt, partialPredError_def, partialPredError_def]
    cases k with
    | zero =>
        rw [nscStageGrad_zero, nscStageGrad_zero, nscStageGrad_zero, nscStageGrad_zero,
          horizonTruncVec_of_le T β hle, horizonTruncVec_of_le T β_tilde hle]
    | succ k' =>
        rw [nscStageGrad_succ, nscStageGrad_succ, nscStageGrad_succ, nscStageGrad_succ,
          horizonTruncVec_of_le T α hle, horizonTruncVec_of_le T α_tilde hle]

/-- Policy regret `\mathcal{R}_T` of a time-varying DAC policy sequence `M_learn` against a
stationary benchmark DAC policy `M_star` over horizon `T`. -/
def nscPolicyRegret {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (M_learn : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T,
      nscLinearCost (α (t : ℤ)) (β (t : ℤ))
        (dacLtiState A B w p M_learn t) (dacAction (M_learn (t : ℤ)) w (t : ℤ))) -
    (∑ t ∈ Finset.Icc 1 T,
      nscLinearCost (α (t : ℤ)) (β (t : ℤ))
        (dacLtiState A B w p (fun _ ↦ M_star) t) (dacAction M_star w (t : ℤ)))

/-- Definitional unfolding of `nscPolicyRegret`. -/
lemma nscPolicyRegret_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (M_learn : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) (T : ℕ) :
    nscPolicyRegret A B w α β p M_learn M_star T =
      (∑ t ∈ Finset.Icc 1 T,
          nscLinearCost (α (t : ℤ)) (β (t : ℤ))
            (dacLtiState A B w p M_learn t) (dacAction (M_learn (t : ℤ)) w (t : ℤ))) -
        (∑ t ∈ Finset.Icc 1 T,
          nscLinearCost (α (t : ℤ)) (β (t : ℤ))
            (dacLtiState A B w p (fun _ ↦ M_star) t) (dacAction M_star w (t : ℤ))) := rfl

end ControllerDefinitions

/-! ### 2. Main Policy Regret Bound (Theorem 1) -/

section MainTheorem

private lemma nscStageCost_horizonTruncVec_tail {d_x d_u : ℕ}
    (A : Matrix (Fin d_x) (Fin d_x) ℝ) (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x)) (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p T : ℕ) {τ : ℤ} (hτ : (T : ℤ) < τ) (i : ℕ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStageCost A B w (horizonTruncVec T α) (horizonTruncVec T β) p τ i M = 0 := by
  cases i with
  | zero =>
      rw [nscStageCost_zero, horizonTruncVec_of_gt T β hτ, inner_zero_left]
  | succ i' =>
      rw [nscStageCost_succ, horizonTruncVec_of_gt T α hτ, inner_zero_left]

private lemma nscStageCost_horizonTruncVec_of_mem_Icc {d_x d_u : ℕ}
    (A : Matrix (Fin d_x) (Fin d_x) ℝ) (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x)) (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p T : ℕ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (i : ℕ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStageCost A B w (horizonTruncVec T α) (horizonTruncVec T β) p (t : ℤ) i M =
      nscStageCost A B w α β p (t : ℤ) i M := by
  have hle : (t : ℤ) ≤ (T : ℤ) := by
    rw [Finset.mem_Icc] at ht
    exact_mod_cast ht.2
  cases i with
  | zero =>
      rw [nscStageCost_zero, nscStageCost_zero, horizonTruncVec_of_le T β hle]
  | succ i' =>
      rw [nscStageCost_succ, nscStageCost_succ, horizonTruncVec_of_le T α hle]

/-- **Two-term optimistic policy regret bound**: under intrinsic stability (`l2OpNorm A ≤ 1 - δ`,
`‖B‖ ≤ κ_B`), linearized `l`-Lipschitz costs, and truncation horizon
`d ≥ (1 / δ) * Real.log (z * T / (δ * ε))` with `z = w * (κ_B * κ_M * p + 1)`, `OptFTRL-C`
achieves policy regret bounded by `2 l ε` plus the delayed optimistic FTRL regret in terms of the
partial prediction errors `\Delta_{t+i}^{(d-j+i)}`. -/
theorem optFtrlControl_regret_bound {d_x d_u p : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} (α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B κ_M δ ε l : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (hl : 0 ≤ l) (T d : ℕ)
    (hα : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ l)
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T ≤
      2 * l * ε +
        8 * κ_M *
          rangeMax
            (fun t : ℤ ↦
              ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1),
                ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                  (if (T : ℤ) < τ + (i : ℤ) then 0
                   else partialPredError A B w α α_tilde β β_tilde p (τ + (i : ℤ)) (d - j + i)))
            1 (T : ℤ) +
        2 * Real.sqrt 5 * κ_M *
          Real.sqrt
            (∑ t ∈ Finset.Icc 1 T,
              (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
                 else partialPredError A B w α α_tilde β β_tilde p
                   ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2) := by
  let M_learn := optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T
  let α_T := horizonTruncVec T α
  let β_T := horizonTruncVec T β
  let α_tilde_T := horizonTruncVec T α_tilde
  let β_tilde_T := horizonTruncVec T β_tilde
  let G := nscForwardGrad A B w α_T β_T p d
  let H := nscHintMatrix A B w α_T α_tilde_T β_T β_tilde_T p d
  let Δ : ℤ → ℝ := fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (d : ℤ)) τ, G r) - H τ‖
  let Δ_sum : ℤ → ℝ := fun τ ↦
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
      (if (T : ℤ) < τ + (i : ℤ) then 0
       else partialPredError A B w α α_tilde β β_tilde p (τ + (i : ℤ)) (d - j + i))
  have hM_learn_norm : ∀ s : ℤ, ‖M_learn s‖ ≤ κ_M :=
    optFtrlControlPolicy_mem_closedBall A B w α α_tilde β β_tilde hκM_nonneg p d T
  have happrox_learn := approx_cost_sum_le hw_init hw_nonneg hw p β hκB_nonneg hB
    hκM_nonneg hM_learn_norm hδ₀ hδ₁ hA hε hl T d hα hd
  have happrox_bench := approx_cost_sum_le hw_init hw_nonneg hw p β hκB_nonneg hB
    hκM_nonneg (fun _ ↦ hM_star) hδ₀ hδ₁ hA hε hl T d hα hd
  have hlearn_diff :
      (∑ t ∈ Finset.Icc 1 T,
          nscLinearCost (α (t : ℤ)) (β (t : ℤ))
            (dacLtiState A B w p M_learn t) (dacAction (M_learn (t : ℤ)) w (t : ℤ))) -
        (∑ t ∈ Finset.Icc 1 T,
          ∑ i ∈ Finset.range (d + 1),
            nscStageCost A B w α_T β_T p (t : ℤ) i (M_learn ((t : ℤ) - (i : ℤ)))) ≤ l * ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans happrox_learn
    rw [Finset.sum_congr rfl fun i _ ↦
      nscStageCost_horizonTruncVec_of_mem_Icc A B w α β p T ht i (M_learn ((t : ℤ) - (i : ℤ)))]
    exact le_abs_self _
  have hbench_diff :
      (∑ t ∈ Finset.Icc 1 T,
          ∑ i ∈ Finset.range (d + 1),
            nscStageCost A B w α_T β_T p (t : ℤ) i M_star) -
        (∑ t ∈ Finset.Icc 1 T,
          nscLinearCost (α (t : ℤ)) (β (t : ℤ))
            (dacLtiState A B w p (fun _ ↦ M_star) t) (dacAction M_star w (t : ℤ))) ≤ l * ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans happrox_bench
    rw [Finset.sum_congr rfl fun i _ ↦
      nscStageCost_horizonTruncVec_of_mem_Icc A B w α β p T ht i M_star]
    exact (neg_sub _ _).symm.trans_le (neg_le_abs _)
  have h_init_learn :
      ∀ τ ∈ Finset.Icc 1 T, ∀ i ∈ Finset.range (d + 1),
        τ ≤ i → nscStageCost A B w α_T β_T p (τ : ℤ) i (M_learn ((τ : ℤ) - (i : ℤ))) = 0 := by
    intro τ _ i _ hle
    exact nscStageCost_eq_zero_of_le A B hw_init α_T β_T p (by exact_mod_cast hle) _
  have h_init_bench :
      ∀ τ ∈ Finset.Icc 1 T, ∀ i ∈ Finset.range (d + 1),
        τ ≤ i → nscStageCost A B w α_T β_T p (τ : ℤ) i M_star = 0 := by
    intro τ _ i _ hle
    exact nscStageCost_eq_zero_of_le A B hw_init α_T β_T p (by exact_mod_cast hle) _
  have h_tail :
      ∀ τ : ℤ, (T : ℤ) < τ → ∀ i ∈ Finset.range (d + 1),
        ∀ M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ,
          nscStageCost A B w α_T β_T p τ i M = 0 :=
    fun τ hτ i _ M ↦ nscStageCost_horizonTruncVec_tail A B w α β p T hτ i M
  have hocom_learn :=
    ocom_sum_eq_ocod_sum_nat T d (nscStageCost A B w α_T β_T p) M_learn h_init_learn h_tail
  have hocom_bench :=
    ocom_sum_eq_ocod_sum_nat_const T d (nscStageCost A B w α_T β_T p) M_star h_init_bench
      (fun τ hτ i hi ↦ h_tail τ hτ i hi M_star)
  have hGH_init : ∀ s : ℤ, s ≤ 0 → G s = 0 ∧ H s = 0 := fun s hs ↦
    ⟨nscForwardGrad_eq_zero_of_nonpos A B hw_init α_T β_T p d hs,
      nscHintMatrix_eq_zero_of_nonpos A B hw_init α_T α_tilde_T β_T β_tilde_T p d hs⟩
  have hM_star_ball : M_star ∈ Metric.closedBall 0 κ_M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM_star
  have hoftrl := delayed_oftrl_regret_bound hκM_nonneg hGH_init d T hM_star_ball
  have hocod_eq :
      (∑ t ∈ Finset.Icc 1 T,
          forwardOcoCost (nscStageCost A B w α_T β_T p) d (t : ℤ) (M_learn (t : ℤ))) -
        (∑ t ∈ Finset.Icc 1 T,
          forwardOcoCost (nscStageCost A B w α_T β_T p) d (t : ℤ) M_star) =
      ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H d (t : ℤ) - M_star⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact forwardOcoCost_nscStageCost_sub_eq_inner A B w α_T β_T p d (t : ℤ)
      (M_learn (t : ℤ)) M_star
  have hΔ_le : ∀ τ : ℤ, Δ τ ≤ Δ_sum τ := by
    intro τ
    refine (norm_sum_forwardGrad_sub_hintMatrix_le A B w α_T α_tilde_T β_T β_tilde_T p d τ).trans_eq
      ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact partialPredError_horizonTruncVec_eq A B w α α_tilde β β_tilde p T (τ + (i : ℤ))
      (d - j + i)
  have hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ τ := fun _ ↦ norm_nonneg _
  have hΔ_sum_nonneg : ∀ τ : ℤ, 0 ≤ Δ_sum τ := fun τ ↦ (hΔ_nonneg τ).trans (hΔ_le τ)
  have hmax_le :
      rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) ≤
        rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ) 1 (T : ℤ) := by
    rcases Nat.eq_zero_or_pos T with rfl | hT_pos
    · rw [rangeMax_of_lt _ (by norm_num), rangeMax_of_lt _ (by norm_num)]
    · have h1T : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT_pos
      refine rangeMax_le _ h1T fun t ht ↦ ?_
      exact (Finset.sum_le_sum fun τ _ ↦ hΔ_le τ).trans
        (le_rangeMax (fun s : ℤ ↦ ∑ τ ∈ Finset.Icc (s - (d : ℤ)) (s - 1), Δ_sum τ) ht)
  have hsqrt_le :
      Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2) ≤
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ_sum (t : ℤ) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ ↦ ?_)
    exact pow_le_pow_left₀ (hΔ_nonneg (t : ℤ)) (hΔ_le (t : ℤ)) 2
  have hreg_decomp :
      nscPolicyRegret A B w α β p M_learn M_star T ≤
        2 * l * ε +
          ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H d (t : ℤ) - M_star⟫_ℝ := by
    rw [nscPolicyRegret_def, ← hocod_eq, ← hocom_learn, ← hocom_bench]
    linarith
  have h1 :
      8 * κ_M * rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) ≤
        8 * κ_M *
          rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ) 1 (T : ℤ) := by
    gcongr
  have h2 :
      2 * Real.sqrt 5 * κ_M * Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2) ≤
        2 * Real.sqrt 5 * κ_M * Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ_sum (t : ℤ) ^ 2) := by
    gcongr
  have hoftrl' :
      ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H d (t : ℤ) - M_star⟫_ℝ ≤
        8 * κ_M * rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ τ) 1 (T : ℤ) +
          2 * Real.sqrt 5 * κ_M * Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2) := hoftrl
  linarith

/-- **Single-square-root optimistic policy regret bound**: policy regret of `OptFTRL-C` bounded
by `2 l ε + (8 √d + 2 √5) κ_M √(∑_{t=1}^T (∑_{i=0}^d ∑_{j=i}^d \Delta_{t+i}^{(d-j+i)})^2)`. -/
theorem optFtrlControl_regret_bound_sqrt {d_x d_u p : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} (α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B κ_M δ ε l : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (hl : 0 ≤ l) (T d : ℕ)
    (hα : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ l)
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T ≤
      2 * l * ε +
        (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M *
          Real.sqrt
            (∑ t ∈ Finset.Icc 1 T,
              (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
                 else partialPredError A B w α α_tilde β β_tilde p
                   ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2) := by
  let Δ_sum : ℤ → ℝ := fun τ ↦
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
      (if (T : ℤ) < τ + (i : ℤ) then 0
       else partialPredError A B w α α_tilde β β_tilde p (τ + (i : ℤ)) (d - j + i))
  have hΔ_nonneg : ∀ τ : ℤ, 0 ≤ Δ_sum τ := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact le_rfl
      · exact partialPredError_nonneg _ _ _ _ _ _ _ _ _ _
  have hΔ_init : ∀ τ : ℤ, τ ≤ 0 → Δ_sum τ = 0 := by
    intro τ hτ
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    split_ifs with hlt
    · rfl
    · rw [partialPredError_def]
      rw [Finset.mem_Icc] at hj
      have hle : τ + (i : ℤ) ≤ ((d - j + i : ℕ) : ℤ) := by omega
      rw [nscStageGrad_eq_zero_of_le A B hw_init _ _ p hle,
        nscStageGrad_eq_zero_of_le A B hw_init _ _ p hle, sub_self, norm_zero]
  set S : ℝ := Real.sqrt (∑ t ∈ Finset.Icc 1 T, Δ_sum (t : ℤ) ^ 2)
  have hM_le :
      rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ) 1 (T : ℤ) ≤
        Real.sqrt (d : ℝ) * S := by
    rcases Nat.eq_zero_or_pos T with rfl | hT_pos
    · rw [rangeMax_of_lt _ (by norm_num)]
      positivity
    · refine rangeMax_le _ (by exact_mod_cast hT_pos) fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      let S_sub : Finset ℕ :=
        (Finset.Icc 1 T).filter (fun s : ℕ ↦ t - (d : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ t - 1)
      have hsum_eq :
          ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ = ∑ s ∈ S_sub, Δ_sum (s : ℤ) := by
        have hpos_part :
            ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ =
              ∑ τ ∈ (Finset.Icc (t - (d : ℤ)) (t - 1)).filter (fun τ : ℤ ↦ 1 ≤ τ), Δ_sum τ := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (t - (d : ℤ)) (t - 1))
            (fun τ : ℤ ↦ 1 ≤ τ) Δ_sum]
          have hzero :
              ∑ τ ∈ (Finset.Icc (t - (d : ℤ)) (t - 1)).filter (fun τ : ℤ ↦ ¬ (1 ≤ τ)),
                Δ_sum τ = 0 := by
            refine Finset.sum_eq_zero fun τ hτ ↦ ?_
            rw [Finset.mem_filter] at hτ
            exact hΔ_init τ (by omega)
          rw [hzero, add_zero]
        rw [hpos_part]
        refine Finset.sum_bij (fun τ _ ↦ τ.toNat) ?_ ?_ ?_ ?_
        · intro τ hτ
          rw [Finset.mem_filter, Finset.mem_Icc] at hτ
          simp only [S_sub, Finset.mem_filter, Finset.mem_Icc]
          omega
        · intro τ₁ hτ₁ τ₂ hτ₂ h
          rw [Finset.mem_filter] at hτ₁ hτ₂
          omega
        · intro s hs
          simp only [S_sub, Finset.mem_filter, Finset.mem_Icc] at hs
          refine ⟨(s : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.2.1, hs.2.2⟩, by omega⟩,
            by omega⟩
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          congr 1
          omega
      have hcard_le : S_sub.card ≤ d := by
        have hsub : S_sub ⊆ Finset.Icc (t - (d : ℤ)).toNat (t - 1).toNat := by
          intro s hs
          simp only [S_sub, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
          omega
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]
        omega
      have hcs :
          (∑ s ∈ S_sub, Δ_sum (s : ℤ)) ^ 2 ≤ (S_sub.card : ℝ) * ∑ s ∈ S_sub, Δ_sum (s : ℤ) ^ 2 := by
        have hid :
            (S_sub.card : ℝ) * ∑ s ∈ S_sub, Δ_sum (s : ℤ) ^ 2 -
              (∑ s ∈ S_sub, Δ_sum (s : ℤ)) ^ 2 =
            (1 / 2 : ℝ) * ∑ a ∈ S_sub, ∑ b ∈ S_sub, (Δ_sum (a : ℤ) - Δ_sum (b : ℤ)) ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        have hnonneg :
            0 ≤ (1 / 2 : ℝ) * ∑ a ∈ S_sub, ∑ b ∈ S_sub, (Δ_sum (a : ℤ) - Δ_sum (b : ℤ)) ^ 2 :=
          mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith
      have hsq :
          (∑ s ∈ S_sub, Δ_sum (s : ℤ)) ^ 2 ≤ (d : ℝ) * ∑ s ∈ Finset.Icc 1 T, Δ_sum (s : ℤ) ^ 2 := by
        have hsub_sum : ∑ s ∈ S_sub, Δ_sum (s : ℤ) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 T, Δ_sum (s : ℤ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ sq_nonneg _)
        have hcard_real : (S_sub.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard_le
        exact hcs.trans (mul_le_mul hcard_real hsub_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg d))
      have hsum_nonneg : 0 ≤ ∑ s ∈ S_sub, Δ_sum (s : ℤ) :=
        Finset.sum_nonneg fun s _ ↦ hΔ_nonneg (s : ℤ)
      rw [hsum_eq]
      calc
        ∑ s ∈ S_sub, Δ_sum (s : ℤ)
            = Real.sqrt ((∑ s ∈ S_sub, Δ_sum (s : ℤ)) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
        _ ≤ Real.sqrt ((d : ℝ) * ∑ s ∈ Finset.Icc 1 T, Δ_sum (s : ℤ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (d : ℝ) * S := Real.sqrt_mul (Nat.cast_nonneg d) _
  have hbase := optFtrlControl_regret_bound hw_init hw_nonneg hw α_tilde β β_tilde
    hκB_nonneg hB hκM_nonneg hM_star hδ₀ hδ₁ hA hε hl T d hα hd
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hmul :
      8 * κ_M *
          rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ) 1 (T : ℤ) ≤
        8 * κ_M * (Real.sqrt (d : ℝ) * S) := by
    gcongr
  calc
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T
        ≤ 2 * l * ε +
            8 * κ_M *
              rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (d : ℤ)) (t - 1), Δ_sum τ) 1 (T : ℤ) +
            2 * Real.sqrt 5 * κ_M * S := hbase
    _ ≤ 2 * l * ε + 8 * κ_M * (Real.sqrt (d : ℝ) * S) + 2 * Real.sqrt 5 * κ_M * S := by
          linarith
    _ = 2 * l * ε + (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M * S := by ring

/-- **Optimistic policy regret bound (`LipschitzWith` cost hypothesis)**: corollary deriving
`‖\vec{\alpha}_t‖ \le l` directly from `LipschitzWith l` on each linear stage cost `c_t`. -/
theorem optFtrlControl_regret_bound_of_lipschitzWith {d_x d_u p : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} (α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B κ_M δ ε : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) {l : NNReal} (T d : ℕ)
    (hlip : ∀ t ∈ Finset.Icc 1 T,
      LipschitzWith l
        (fun q : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_u) ↦
          nscLinearCost (α (t : ℤ)) (β (t : ℤ)) q.1 q.2))
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T ≤
      2 * (l : ℝ) * ε +
        (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M *
          Real.sqrt
            (∑ t ∈ Finset.Icc 1 T,
              (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
                 else partialPredError A B w α α_tilde β β_tilde p
                   ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2) :=
  optFtrlControl_regret_bound_sqrt hw_init hw_nonneg hw α_tilde β β_tilde hκB_nonneg hB
    hκM_nonneg hM_star hδ₀ hδ₁ hA hε (NNReal.coe_nonneg l) T d
    (fun t ht ↦ (norm_le_of_lipschitzWith_nscLinearCost (hlip t ht)).1) hd

/-- **Optimistic policy regret bound (untruncated partial prediction errors)**: upper bound
expressed directly in terms of raw `partialPredError` without post-horizon indicator truncation. -/
theorem optFtrlControl_regret_bound_untruncated {d_x d_u p : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} (α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B κ_M δ ε l : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (hl : 0 ≤ l) (T d : ℕ)
    (hα : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ l)
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T ≤
      2 * l * ε +
        (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M *
          Real.sqrt
            (∑ t ∈ Finset.Icc 1 T,
              (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                partialPredError A B w α α_tilde β β_tilde p
                  ((t : ℤ) + (i : ℤ)) (d - j + i)) ^ 2) := by
  refine (optFtrlControl_regret_bound_sqrt hw_init hw_nonneg hw α_tilde β β_tilde hκB_nonneg hB
    hκM_nonneg hM_star hδ₀ hδ₁ hA hε hl T d hα hd).trans ?_
  have hsqrt :
      Real.sqrt
          (∑ t ∈ Finset.Icc 1 T,
            (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
              (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
               else partialPredError A B w α α_tilde β β_tilde p
                 ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2) ≤
        Real.sqrt
          (∑ t ∈ Finset.Icc 1 T,
            (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
              partialPredError A B w α α_tilde β β_tilde p
                ((t : ℤ) + (i : ℤ)) (d - j + i)) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ ↦ ?_)
    have hnonneg :
        0 ≤ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
          (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
           else partialPredError A B w α α_tilde β β_tilde p
             ((t : ℤ) + (i : ℤ)) (d - j + i)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs
        · exact le_rfl
        · exact partialPredError_nonneg _ _ _ _ _ _ _ _ _ _
    refine pow_le_pow_left₀ hnonneg (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) 2
    split_ifs
    · exact partialPredError_nonneg _ _ _ _ _ _ _ _ _ _
    · exact le_rfl
  gcongr

end MainTheorem

/-! ### 3. Prediction-Commensurate and Memory-Commensurate Corollaries -/

section Corollaries

/-- **Best-case prediction corollary (`O(1)` policy regret)**: when the oracle's cost predictions
are exact on all slots `1 ≤ t ≤ T` (`\tilde{\vec{\alpha}}_t = \vec{\alpha}_t` and
`\tilde{\vec{\beta}}_t = \vec{\beta}_t`), the policy regret of `OptFTRL-C` collapses to at most
`2 l ε` (independent of `T`). -/
theorem optFtrlControl_regret_exact_predictions {d_x d_u p : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u)}
    {κ_B κ_M δ ε l : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (hl : 0 ≤ l) (T d : ℕ)
    (hα : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ l)
    (hexact : ∀ t ∈ Finset.Icc 1 T,
      α_tilde (t : ℤ) = α (t : ℤ) ∧ β_tilde (t : ℤ) = β (t : ℤ))
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T ≤
      2 * l * ε := by
  have hbase := optFtrlControl_regret_bound_sqrt hw_init hw_nonneg hw α_tilde β β_tilde
    hκB_nonneg hB hκM_nonneg hM_star hδ₀ hδ₁ hA hε hl T d hα hd
  have hzero :
      ∑ t ∈ Finset.Icc 1 T,
        (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
          (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
           else partialPredError A B w α α_tilde β β_tilde p
             ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have hinner :
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
          (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
           else partialPredError A B w α α_tilde β β_tilde p
             ((t : ℤ) + (i : ℤ)) (d - j + i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hlt
      · rfl
      · have hti_mem : ((t : ℤ) + (i : ℤ)).toNat ∈ Finset.Icc 1 T := by
          rw [Finset.mem_Icc]
          omega
        have hcast : (((t : ℤ) + (i : ℤ)).toNat : ℤ) = (t : ℤ) + (i : ℤ) := by omega
        obtain ⟨hα_eq, hβ_eq⟩ := hexact ((t : ℤ) + (i : ℤ)).toNat hti_mem
        rw [hcast] at hα_eq hβ_eq
        exact partialPredError_eq_zero_of_eq A B w p hα_eq hβ_eq (d - j + i)
    rw [hinner]
    ring
  rw [hzero, Real.sqrt_zero, mul_zero, add_zero] at hbase
  exact hbase

private lemma sum_Icc_sub_add_eq' {α : Type*} [AddCommMonoid α] (d i : ℕ) (g : ℕ → α) :
    ∑ j ∈ Finset.Icc i d, g (d - j + i) = ∑ k ∈ Finset.Icc i d, g k := by
  refine Finset.sum_bij (fun j _ ↦ d - j + i) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨d - k + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma double_sum_Icc_eq_weighted_sum (d : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d, g (d - j + i) =
      g 0 + ∑ r ∈ Finset.range d, ((r : ℝ) + 2) * g (r + 1) := by
  have h1 :
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d, g (d - j + i) =
        ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.Icc i d, g k :=
    Finset.sum_congr rfl fun i _ ↦ sum_Icc_sub_add_eq' d i g
  have hprod1 :
      ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.Icc i d, g k =
        ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun x ↦ x.1 ≤ x.2),
          g x.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  have hprod2 :
      ∑ k ∈ Finset.range (d + 1), ∑ _i ∈ Finset.range (k + 1), g k =
        ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun x ↦ x.1 ≤ x.2),
          g x.2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h2 :
      ∑ k ∈ Finset.range (d + 1), ∑ _i ∈ Finset.range (k + 1), g k =
        ∑ k ∈ Finset.range (d + 1), ((k : ℝ) + 1) * g k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, hprod1, ← hprod2, h2, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, one_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast
  ring

/-- Worst-case per-slot double-sum bound (`m = 2 β p w + 2 (1 + δ) α κ_B p w / δ^2`): even under
arbitrarily inaccurate bounded predictions, exponential attenuation of `G_t^{(i)}` caps
`\sum_{i=0}^d \sum_{j=i}^d \Delta_{t+i}^{(d-j+i)}` uniformly in `d` and `T`. -/
theorem sum_partialPredError_le_worst_case {d_x d_u : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u)}
    {κ_B δ α_bound β_bound : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hα_nonneg : 0 ≤ α_bound) (hβ_nonneg : 0 ≤ β_bound)
    (p T d : ℕ)
    (hα_bound : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ α_bound)
    (hα_tilde_bound : ∀ t ∈ Finset.Icc 1 T, ‖α_tilde (t : ℤ)‖ ≤ α_bound)
    (hβ_bound : ∀ t ∈ Finset.Icc 1 T, ‖β (t : ℤ)‖ ≤ β_bound)
    (hβ_tilde_bound : ∀ t ∈ Finset.Icc 1 T, ‖β_tilde (t : ℤ)‖ ≤ β_bound)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
      (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
       else partialPredError A B w α α_tilde β β_tilde p ((t : ℤ) + (i : ℤ)) (d - j + i)) ≤
      2 * β_bound * (p : ℝ) * w_bound +
        2 * (1 + δ) * α_bound * κ_B * (p : ℝ) * w_bound / δ ^ 2 := by
  let g : ℕ → ℝ := fun k ↦
    match k with
    | 0 => β_bound * (p : ℝ) * w_bound
    | r + 1 => α_bound * κ_B * (p : ℝ) * w_bound * (1 - δ) ^ r
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    cases k with
    | zero =>
        dsimp [g]
        positivity
    | succ r =>
        dsimp [g]
        have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
        positivity
  have hterm :
      ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.Icc i d,
        (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
         else partialPredError A B w α α_tilde β β_tilde p ((t : ℤ) + (i : ℤ)) (d - j + i)) ≤
          2 * g (d - j + i) := by
    intro i _ j _
    split_ifs with hlt
    · exact mul_nonneg (by norm_num) (hg_nonneg _)
    · rw [Finset.mem_Icc] at ht
      have hti_mem : ((t : ℤ) + (i : ℤ)).toNat ∈ Finset.Icc 1 T := by
        rw [Finset.mem_Icc]
        omega
      have hcast : (((t : ℤ) + (i : ℤ)).toNat : ℤ) = (t : ℤ) + (i : ℤ) := by omega
      have hα_ti : ‖α ((t : ℤ) + (i : ℤ))‖ ≤ α_bound := by
        simpa [hcast] using hα_bound _ hti_mem
      have hαt_ti : ‖α_tilde ((t : ℤ) + (i : ℤ))‖ ≤ α_bound := by
        simpa [hcast] using hα_tilde_bound _ hti_mem
      have hβ_ti : ‖β ((t : ℤ) + (i : ℤ))‖ ≤ β_bound := by
        simpa [hcast] using hβ_bound _ hti_mem
      have hβt_ti : ‖β_tilde ((t : ℤ) + (i : ℤ))‖ ≤ β_bound := by
        simpa [hcast] using hβ_tilde_bound _ hti_mem
      rw [partialPredError_def]
      refine (norm_sub_le _ _).trans ?_
      cases hk : d - j + i with
      | zero =>
          have h1 := norm_nscStageGrad_zero_le A B hw_nonneg hw α hβ_nonneg p
            ((t : ℤ) + (i : ℤ)) hβ_ti
          have h2 := norm_nscStageGrad_zero_le A B hw_nonneg hw α_tilde hβ_nonneg p
            ((t : ℤ) + (i : ℤ)) hβt_ti
          exact (add_le_add h1 h2).trans_eq (by dsimp [g]; ring)
      | succ r =>
          have h1 := norm_nscStageGrad_succ_le hw_nonneg hw hα_nonneg β hκB_nonneg hB hδ₁ hA p
            ((t : ℤ) + (i : ℤ)) hα_ti r
          have h2 := norm_nscStageGrad_succ_le hw_nonneg hw hα_nonneg β_tilde hκB_nonneg hB hδ₁ hA
            p ((t : ℤ) + (i : ℤ)) hαt_ti r
          exact (add_le_add h1 h2).trans_eq (by dsimp [g]; ring)
  have hsum_le :
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
        (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
         else partialPredError A B w α α_tilde β β_tilde p ((t : ℤ) + (i : ℤ)) (d - j + i)) ≤
      2 * (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d, g (d - j + i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
  rw [double_sum_Icc_eq_weighted_sum d g] at hsum_le
  have hgeom := sum_add_two_mul_one_sub_pow_le hδ₀ hδ₁ d
  have hcoeff_nonneg : 0 ≤ 2 * (α_bound * κ_B * (p : ℝ) * w_bound) := by positivity
  have htail :
      2 * ∑ r ∈ Finset.range d, ((r : ℝ) + 2) * g (r + 1) ≤
        2 * (1 + δ) * α_bound * κ_B * (p : ℝ) * w_bound / δ ^ 2 := by
    have hfactor :
        2 * ∑ r ∈ Finset.range d, ((r : ℝ) + 2) * g (r + 1) =
          (2 * (α_bound * κ_B * (p : ℝ) * w_bound)) *
            ∑ r ∈ Finset.range d, ((r : ℝ) + 2) * (1 - δ) ^ r := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [g]
      ring
    rw [hfactor]
    refine (mul_le_mul_of_nonneg_left hgeom hcoeff_nonneg).trans_eq ?_
    ring
  have hg0 : 2 * g 0 = 2 * β_bound * (p : ℝ) * w_bound := by
    dsimp [g]
    ring
  linarith

/-- **Worst-case prediction corollary (`O(m √T)` policy regret)**: under arbitrarily inaccurate
bounded cost predictions, `OptFTRL-C` still achieves order-optimal `O(m √T)` policy regret. -/
theorem optFtrlControl_regret_worst_case {d_x d_u p : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u)}
    {κ_B κ_M δ ε l α_bound β_bound : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (hl : 0 ≤ l)
    (hα_nonneg : 0 ≤ α_bound) (hβ_nonneg : 0 ≤ β_bound)
    (T d : ℕ)
    (hα : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ l)
    (hα_bound : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ α_bound)
    (hα_tilde_bound : ∀ t ∈ Finset.Icc 1 T, ‖α_tilde (t : ℤ)‖ ≤ α_bound)
    (hβ_bound : ∀ t ∈ Finset.Icc 1 T, ‖β (t : ℤ)‖ ≤ β_bound)
    (hβ_tilde_bound : ∀ t ∈ Finset.Icc 1 T, ‖β_tilde (t : ℤ)‖ ≤ β_bound)
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T ≤
      2 * l * ε +
        (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M *
          (2 * β_bound * (p : ℝ) * w_bound +
            2 * (1 + δ) * α_bound * κ_B * (p : ℝ) * w_bound / δ ^ 2) *
          Real.sqrt (T : ℝ) := by
  set m : ℝ :=
    2 * β_bound * (p : ℝ) * w_bound +
      2 * (1 + δ) * α_bound * κ_B * (p : ℝ) * w_bound / δ ^ 2
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]
    positivity
  have hbase := optFtrlControl_regret_bound_sqrt hw_init hw_nonneg hw α_tilde β β_tilde
    hκB_nonneg hB hκM_nonneg hM_star hδ₀ hδ₁ hA hε hl T d hα hd
  have hsqrt_le :
      Real.sqrt
          (∑ t ∈ Finset.Icc 1 T,
            (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
              (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
               else partialPredError A B w α α_tilde β β_tilde p
                 ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2) ≤
        m * Real.sqrt (T : ℝ) := by
    have hsum :
        ∑ t ∈ Finset.Icc 1 T,
          (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
            (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
             else partialPredError A B w α α_tilde β β_tilde p
               ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2 ≤
        (T : ℝ) * m ^ 2 := by
      calc
        ∑ t ∈ Finset.Icc 1 T,
            (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
              (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
               else partialPredError A B w α α_tilde β β_tilde p
                 ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2
            ≤ ∑ _t ∈ Finset.Icc 1 T, m ^ 2 := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have hnonneg :
                  0 ≤ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                    (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
                     else partialPredError A B w α α_tilde β β_tilde p
                       ((t : ℤ) + (i : ℤ)) (d - j + i)) :=
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                  split_ifs
                  · exact le_rfl
                  · exact partialPredError_nonneg _ _ _ _ _ _ _ _ _ _
              exact pow_le_pow_left₀ hnonneg
                (sum_partialPredError_le_worst_case hw_nonneg hw hκB_nonneg hB hδ₀ hδ₁ hA
                  hα_nonneg hβ_nonneg p T d hα_bound hα_tilde_bound hβ_bound hβ_tilde_bound ht) 2
        _ = (T : ℝ) * m ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc
      Real.sqrt
          (∑ t ∈ Finset.Icc 1 T,
            (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
              (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
               else partialPredError A B w α α_tilde β β_tilde p
                 ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2)
          ≤ Real.sqrt ((T : ℝ) * m ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (T : ℝ) * Real.sqrt (m ^ 2) := Real.sqrt_mul (Nat.cast_nonneg T) _
      _ = m * Real.sqrt (T : ℝ) := by rw [Real.sqrt_sq hm_nonneg, mul_comm]
  have hcoeff : 0 ≤ (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M := by positivity
  calc
    nscPolicyRegret A B w α β p
        (optFtrlControlPolicy A B w α α_tilde β β_tilde κ_M p d T) M_star T
        ≤ 2 * l * ε +
            (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M *
              Real.sqrt
                (∑ t ∈ Finset.Icc 1 T,
                  (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
                    (if (T : ℤ) < (t : ℤ) + (i : ℤ) then 0
                     else partialPredError A B w α α_tilde β β_tilde p
                       ((t : ℤ) + (i : ℤ)) (d - j + i))) ^ 2) := hbase
    _ ≤ 2 * l * ε +
          (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M * (m * Real.sqrt (T : ℝ)) := by
          gcongr
    _ = 2 * l * ε +
          (8 * Real.sqrt (d : ℝ) + 2 * Real.sqrt 5) * κ_M * m * Real.sqrt (T : ℝ) := by ring

/-- **Memory-commensurate stateless specialization (`d = 0, \vec{\alpha}_t = \vec{0}`)**: when
costs depend only on actions
(`c_t(\vec{x}_t, \vec{u}_t) = \langle \vec{\beta}_t, \vec{u}_t \rangle`) and `d = 0`,
the truncation error and `d`-step delay maximum both vanish identically, recovering
the stateless optimistic online linear optimization regret bound
`2 \sqrt{5} \kappa_M \sqrt{\sum_{t=1}^T (\Delta_t^{(0)})^2} \le
2 \sqrt{5} \kappa_M p w \sqrt{\sum_{t=1}^T \|\vec{\beta}_t - \tilde{\vec{\beta}}_t\|^2}`. -/
theorem optFtrlControl_regret_stateless {d_x d_u p : ℕ}
    (A : Matrix (Fin d_x) (Fin d_x) ℝ) (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_M : ℝ} (hκM_nonneg : 0 ≤ κ_M)
    {M_star : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ} (hM_star : ‖M_star‖ ≤ κ_M)
    (T : ℕ) :
    nscPolicyRegret A B w 0 β p
        (optFtrlControlPolicy A B w 0 0 β β_tilde κ_M p 0 T) M_star T ≤
      2 * Real.sqrt 5 * κ_M *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2) ∧
    nscPolicyRegret A B w 0 β p
        (optFtrlControlPolicy A B w 0 0 β β_tilde κ_M p 0 T) M_star T ≤
      2 * Real.sqrt 5 * κ_M * ((p : ℝ) * w_bound) *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2) := by
  let M_learn := optFtrlControlPolicy A B w 0 0 β β_tilde κ_M p 0 T
  let β_T := horizonTruncVec T β
  let β_tilde_T := horizonTruncVec T β_tilde
  let G := nscForwardGrad A B w 0 β_T p 0
  let H := nscHintMatrix A B w 0 0 β_T β_tilde_T p 0
  let Δ : ℤ → ℝ := fun τ ↦ ‖(∑ r ∈ Finset.Icc (τ - (0 : ℕ)) τ, G r) - H τ‖
  have hGH_init : ∀ s : ℤ, s ≤ 0 → G s = 0 ∧ H s = 0 := fun s hs ↦
    ⟨nscForwardGrad_eq_zero_of_nonpos A B hw_init 0 β_T p 0 hs,
      nscHintMatrix_eq_zero_of_nonpos A B hw_init 0 0 β_T β_tilde_T p 0 hs⟩
  have hM_star_ball : M_star ∈ Metric.closedBall 0 κ_M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM_star
  have hoftrl := delayed_oftrl_regret_bound hκM_nonneg hGH_init 0 T hM_star_ball
  have hmax_zero :
      rangeMax (fun t : ℤ ↦ ∑ τ ∈ Finset.Icc (t - (0 : ℕ)) (t - 1), Δ τ) 1 (T : ℤ) = 0 := by
    rcases Nat.eq_zero_or_pos T with rfl | hT_pos
    · rw [rangeMax_of_lt _ (by norm_num)]
    · refine le_antisymm ?_ ?_
      · refine rangeMax_le _ (by exact_mod_cast hT_pos) fun t _ ↦ ?_
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      · exact rangeMax_nonneg_of_nonneg _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (T : ℤ)
  have hM_learn_eq : M_learn = optFtrlIter κ_M G H 0 := by
    dsimp only [M_learn, G, H]
    rw [optFtrlControlPolicy_def, horizonTruncVec_zero]
  have hreg_eq :
      nscPolicyRegret A B w 0 β p M_learn M_star T =
        ∑ t ∈ Finset.Icc 1 T, ⟪G (t : ℤ), optFtrlIter κ_M G H 0 (t : ℤ) - M_star⟫_ℝ := by
    rw [nscPolicyRegret_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hle : (t : ℤ) ≤ (T : ℤ) := by
      rw [Finset.mem_Icc] at ht
      exact_mod_cast ht.2
    have hlearn_cost :
        nscLinearCost ((0 : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ)) (β (t : ℤ))
          (dacLtiState A B w p M_learn t) (dacAction (M_learn (t : ℤ)) w (t : ℤ)) =
        nscStageCost A B w 0 β_T p (t : ℤ) 0 (M_learn (t : ℤ)) := by
      dsimp only [β_T]
      rw [nscLinearCost_def, nscStageCost_zero, nscActionTrans_def, horizonTruncVec_of_le T β hle]
      simp
    have hbench_cost :
        nscLinearCost ((0 : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ)) (β (t : ℤ))
          (dacLtiState A B w p (fun _ ↦ M_star) t) (dacAction M_star w (t : ℤ)) =
        nscStageCost A B w 0 β_T p (t : ℤ) 0 M_star := by
      dsimp only [β_T]
      rw [nscLinearCost_def, nscStageCost_zero, nscActionTrans_def, horizonTruncVec_of_le T β hle]
      simp
    have hG_t : G (t : ℤ) = nscStageGrad A B w 0 β_T p (t : ℤ) 0 := by
      dsimp only [G]
      rw [nscForwardGrad_def]
      simp
    have hgrad_step :
        nscStageCost A B w 0 β_T p (t : ℤ) 0 (M_learn (t : ℤ)) -
          nscStageCost A B w 0 β_T p (t : ℤ) 0 M_star =
        ⟪G (t : ℤ), M_learn (t : ℤ) - M_star⟫_ℝ := by
      rw [hG_t]
      exact nscStageCost_sub_eq_inner_grad A B w 0 β_T p (t : ℤ) 0 (M_learn (t : ℤ)) M_star
    rw [hlearn_cost, hbench_cost, hgrad_step, hM_learn_eq]
  have hΔ_eq :
      ∀ t ∈ Finset.Icc 1 T,
        Δ (t : ℤ) = partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 := by
    intro t ht
    have hle : (t : ℤ) ≤ (T : ℤ) := by
      rw [Finset.mem_Icc] at ht
      exact_mod_cast ht.2
    have hIcc : Finset.Icc ((t : ℤ) - (0 : ℕ)) (t : ℤ) = {(t : ℤ)} := by
      simp
    have hG_t : G (t : ℤ) = nscStageGrad A B w 0 β_T p (t : ℤ) 0 := by
      dsimp only [G]
      rw [nscForwardGrad_def]
      simp
    have hH_t : H (t : ℤ) = nscStageGrad A B w 0 β_tilde_T p (t : ℤ) 0 := by
      dsimp only [H]
      rw [nscHintMatrix_def]
      simp [nscForwardGrad_def]
    dsimp only [Δ]
    rw [hIcc, Finset.sum_singleton, hG_t, hH_t, partialPredError_def]
    simp only [nscStageGrad_zero, β_T, β_tilde_T, horizonTruncVec_of_le T β hle,
      horizonTruncVec_of_le T β_tilde hle]
  have hfirst :
      nscPolicyRegret A B w 0 β p M_learn M_star T ≤
        2 * Real.sqrt 5 * κ_M *
          Real.sqrt
            (∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2) := by
    have hsum_eq :
        ∑ t ∈ Finset.Icc 1 T, Δ (t : ℤ) ^ 2 =
          ∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hΔ_eq t ht]
    rw [hreg_eq]
    refine hoftrl.trans_eq ?_
    rw [hmax_zero, mul_zero, zero_add, hsum_eq]
  refine ⟨hfirst, hfirst.trans ?_⟩
  have houter_sub :
      ∀ (u u' : EuclideanSpace ℝ (Fin d_u)) (v : EuclideanSpace ℝ (Fin p × Fin d_x)),
        outerProdMatrix u v - outerProdMatrix u' v = outerProdMatrix (u - u') v := by
    intro u u' v
    ext i j
    simp [outerProdMatrix_apply, sub_mul]
  have hsqrt_le :
      Real.sqrt (∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2) ≤
        ((p : ℝ) * w_bound) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2) := by
    have hsum_le :
        ∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2 ≤
          ((p : ℝ) * w_bound) ^ 2 *
            ∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hpt :
          partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ≤
            ((p : ℝ) * w_bound) * ‖β (t : ℤ) - β_tilde (t : ℤ)‖ := by
        rw [partialPredError_def, nscStageGrad_zero, nscStageGrad_zero, houter_sub,
          frobenius_norm_outerProdMatrix, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_stackedDisturbance_le hw_nonneg hw p ((t : ℤ) - 1)) (norm_nonneg _)
      calc
        partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2
            ≤ (((p : ℝ) * w_bound) * ‖β (t : ℤ) - β_tilde (t : ℤ)‖) ^ 2 :=
              pow_le_pow_left₀ (partialPredError_nonneg _ _ _ _ _ _ _ _ _ _) hpt 2
        _ = ((p : ℝ) * w_bound) ^ 2 * ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2 := by ring
    calc
      Real.sqrt (∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2)
          ≤ Real.sqrt (((p : ℝ) * w_bound) ^ 2 *
              ∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (((p : ℝ) * w_bound) ^ 2) *
            Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
      _ = ((p : ℝ) * w_bound) *
            Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
  have hcoeff : 0 ≤ 2 * Real.sqrt 5 * κ_M := by positivity
  calc
    2 * Real.sqrt 5 * κ_M *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, partialPredError A B w 0 0 β β_tilde p (t : ℤ) 0 ^ 2)
        ≤ 2 * Real.sqrt 5 * κ_M *
            (((p : ℝ) * w_bound) *
              Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hcoeff
    _ = 2 * Real.sqrt 5 * κ_M * ((p : ℝ) * w_bound) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖β (t : ℤ) - β_tilde (t : ℤ)‖ ^ 2) := by ring

end Corollaries

/-! ### 4. Section V Two-Dimensional Numerical Example and Non-Vacuity Witness -/

section Section5Example

/-- Two-dimensional dynamics matrix `A = 0.9 I_2` on `Fin 2`. -/
def section5MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  (9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Two-dimensional input matrix `B = I_2` on `Fin 2`. -/
def section5MatrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- All-ones vector `(1, 1) \in \mathbb{R}^2`. -/
def section5OnesVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Euclidean `ℓ²` norm of `section5OnesVec` equals `√2`. -/
lemma norm_section5OnesVec : ‖section5OnesVec‖ = Real.sqrt 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by norm_num)]
  simp [section5OnesVec]

/-- Euclidean `ℓ²` operator norm of `section5MatrixA = 0.9 I_2` is at most `1 - 0.1`. -/
lemma l2OpNorm_section5MatrixA :
    l2OpNorm section5MatrixA ≤ 1 - (1 / 10 : ℝ) := by
  refine (l2OpNorm_smul_one (9 / 10 : ℝ)).trans_eq ?_
  norm_num

/-- Frobenius norm of `section5MatrixB = I_2` equals `√2`. -/
lemma frobenius_norm_section5MatrixB : ‖section5MatrixB‖ = Real.sqrt 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Real.sq_sqrt (by norm_num)]
  simp only [section5MatrixB, Fin.sum_univ_two, Matrix.one_apply]
  norm_num

/-- **Two-dimensional forward-gradient bound**: for `A = 0.9 I_2`, `B = I_2`, `p = d = 10`,
`‖w_t‖ ≤ √2`, `‖α_t‖ ≤ √2`, and `β_t = 0`, the forward gradient satisfies
`‖G_t‖ ≤ 200 √2 ≤ 300`. -/
theorem section5_forwardGrad_norm_le
    {w : ℤ → EuclideanSpace ℝ (Fin 2)} (hw : ∀ τ : ℤ, ‖w τ‖ ≤ Real.sqrt 2)
    {α : ℤ → EuclideanSpace ℝ (Fin 2)} (hα : ∀ τ : ℤ, ‖α τ‖ ≤ Real.sqrt 2)
    (t : ℤ) :
    ‖nscForwardGrad section5MatrixA section5MatrixB w α 0 10 10 t‖ ≤ 200 * Real.sqrt 2 ∧
      (200 : ℝ) * Real.sqrt 2 ≤ 300 := by
  have h2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hB : ‖section5MatrixB‖ ≤ Real.sqrt 2 := frobenius_norm_section5MatrixB.le
  have hA : l2OpNorm section5MatrixA ≤ 1 - (1 / 10 : ℝ) := l2OpNorm_section5MatrixA
  have hsplit :
      ‖nscForwardGrad section5MatrixA section5MatrixB w α 0 10 10 t‖ ≤
        ∑ r ∈ Finset.range 10,
          ‖nscStageGrad section5MatrixA section5MatrixB w α 0 10 (t + ((r + 1 : ℕ) : ℤ))
            (r + 1)‖ := by
    rw [nscForwardGrad_def, Finset.sum_range_succ']
    have h0 : nscStageGrad section5MatrixA section5MatrixB w α 0 10 (t + (0 : ℕ)) 0 = 0 := by
      rw [nscStageGrad_zero]
      ext i jk
      simp
    rw [h0, add_zero]
    exact norm_sum_le _ _
  have hterm :
      ∀ r ∈ Finset.range 10,
        ‖nscStageGrad section5MatrixA section5MatrixB w α 0 10 (t + ((r + 1 : ℕ) : ℤ)) (r + 1)‖ ≤
          (20 * Real.sqrt 2) * (1 - (1 / 10 : ℝ)) ^ r := by
    intro r _
    have h := norm_nscStageGrad_succ_le h2_nonneg hw h2_nonneg (0 : ℤ → EuclideanSpace ℝ (Fin 2))
      h2_nonneg hB (by norm_num) hA 10 (t + ((r + 1 : ℕ) : ℤ)) (hα _) r
    refine h.trans_eq ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Real.sqrt 2 * Real.sqrt 2 * ((10 : ℕ) : ℝ) * Real.sqrt 2 * (1 - (1 / 10 : ℝ)) ^ r
          = (Real.sqrt 2 * Real.sqrt 2) * 10 * Real.sqrt 2 * (1 - (1 / 10 : ℝ)) ^ r := by
            norm_num
      _ = (20 * Real.sqrt 2) * (1 - (1 / 10 : ℝ)) ^ r := by
            rw [hsq]
            ring
  have hgeom := sum_one_sub_pow_le (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) 10
  have hnorm_le :
      ‖nscForwardGrad section5MatrixA section5MatrixB w α 0 10 10 t‖ ≤ 200 * Real.sqrt 2 := by
    refine hsplit.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_
    ring
  have h300 : (200 : ℝ) * Real.sqrt 2 ≤ 300 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      ((200 : ℝ) * Real.sqrt 2) ^ 2 = 40000 * (Real.sqrt 2 ^ 2) := by ring
      _ = 80000 := by rw [hsq2]; norm_num
      _ ≤ 300 ^ 2 := by norm_num
  exact ⟨hnorm_le, h300⟩

/-- **Joint non-vacuity witness on a two-dimensional LTI system**: verifies that all hypotheses of
`optFtrlControl_regret_bound` are jointly inhabited on the non-degenerate two-dimensional system
`A = 0.9 I_2`, `B = I_2`, `p = 10`, `T = 1000`, `d = 200`, `ε = 1`, `κ_M = 1`,
`w_t = α_t = (1, 1)` (`1 ≤ t ≤ 1000`), yielding explicit policy regret at most `2 √2` under exact
predictions. -/
theorem section5_regime_non_vacuous :
    let w : ℤ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ if τ < 1 then 0 else section5OnesVec
    let α : ℤ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ section5OnesVec
    let β : ℤ → EuclideanSpace ℝ (Fin 2) := 0
    (∀ τ : ℤ, τ < 1 → w τ = 0) ∧
    (∀ τ : ℤ, ‖w τ‖ ≤ Real.sqrt 2) ∧
    ‖section5MatrixB‖ ≤ Real.sqrt 2 ∧
    l2OpNorm section5MatrixA ≤ 1 - (1 / 10 : ℝ) ∧
    (∀ t ∈ Finset.Icc (1 : ℕ) 1000, ‖α (t : ℤ)‖ ≤ Real.sqrt 2) ∧
    (1 / (1 / 10 : ℝ)) *
        Real.log (Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) /
          ((1 / 10 : ℝ) * 1)) ≤ (200 : ℕ) ∧
    nscPolicyRegret section5MatrixA section5MatrixB w α β 10
        (optFtrlControlPolicy section5MatrixA section5MatrixB w α α β β 1 10 200 1000) 0 1000 ≤
      2 * Real.sqrt 2 := by
  let w : ℤ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ if τ < 1 then 0 else section5OnesVec
  let α : ℤ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ section5OnesVec
  let β : ℤ → EuclideanSpace ℝ (Fin 2) := 0
  have hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0 := by
    intro τ hτ
    dsimp [w]
    exact ite_eq_left hτ
  have hw : ∀ τ : ℤ, ‖w τ‖ ≤ Real.sqrt 2 := by
    intro τ
    dsimp [w]
    split_ifs
    · simp [Real.sqrt_nonneg 2]
    · exact norm_section5OnesVec.le
  have hB : ‖section5MatrixB‖ ≤ Real.sqrt 2 := frobenius_norm_section5MatrixB.le
  have hA : l2OpNorm section5MatrixA ≤ 1 - (1 / 10 : ℝ) := l2OpNorm_section5MatrixA
  have hα : ∀ t ∈ Finset.Icc (1 : ℕ) 1000, ‖α (t : ℤ)‖ ≤ Real.sqrt 2 := fun _ _ ↦
    norm_section5OnesVec.le
  have hd :
      (1 / (1 / 10 : ℝ)) *
          Real.log (Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) /
            ((1 / 10 : ℝ) * 1)) ≤ (200 : ℕ) := by
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      refine (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq ?_
      exact Real.sqrt_sq (by norm_num)
    have harg_pos :
        0 < Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) /
          ((1 / 10 : ℝ) * 1) := by positivity
    have harg_le :
        Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) /
          ((1 / 10 : ℝ) * 1) ≤ Real.exp 19 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp19 : (420000 : ℝ) ≤ Real.exp 19 := by
        calc
          (420000 : ℝ) ≤ (2 : ℝ) ^ 19 := by norm_num
          _ ≤ (Real.exp 1) ^ 19 := pow_le_pow_left₀ (by norm_num) hexp1 19
          _ = Real.exp 19 := by
                rw [← Real.exp_nat_mul]
                norm_num
      have hnum_le :
          Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) ≤ 42000 := by
        have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        push_cast
        nlinarith
      have hdiv_le :
          Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) /
            ((1 / 10 : ℝ) * 1) ≤ 420000 := by
        rw [div_le_iff₀ (by norm_num)]
        push_cast at hnum_le ⊢
        linarith
      exact hdiv_le.trans hexp19
    have hlog_le :
        Real.log (Real.sqrt 2 * (Real.sqrt 2 * 1 * (10 : ℕ) + 1) * (1000 : ℕ) /
          ((1 / 10 : ℝ) * 1)) ≤ 19 := by
      refine (Real.log_le_log harg_pos harg_le).trans_eq ?_
      exact Real.log_exp 19
    push_cast
    linarith
  have hreg := optFtrlControl_regret_exact_predictions (p := 10) hw_init (Real.sqrt_nonneg 2) hw
    (α := α) (α_tilde := α) (β := β) (β_tilde := β)
    (hκB_nonneg := Real.sqrt_nonneg 2) hB (hκM_nonneg := zero_le_one)
    (M_star := 0) (by simp) (by norm_num) (by norm_num) hA (hε := zero_lt_one)
    (hl := Real.sqrt_nonneg 2) 1000 200 hα (fun _ _ ↦ ⟨rfl, rfl⟩) hd
  have hreg' :
      nscPolicyRegret section5MatrixA section5MatrixB w α β 10
          (optFtrlControlPolicy section5MatrixA section5MatrixB w α α β β 1 10 200 1000) 0 1000 ≤
        2 * Real.sqrt 2 := by
    simpa only [mul_one] using hreg
  exact ⟨hw_init, hw, hB, hA, hα, hd, hreg'⟩

/-- **Counterexample to the shifted disturbance index `t - i - 2` in the stage gradient**:
on the one-dimensional system `A = (1 / 2) I_1`, `B = I_1`, `p = 1`, `w_τ = 0` for `τ < 1`,
`w_1 = (1)`, `α_3 = (1)`, `β = 0`, all standing stability and initialization assumptions hold, yet
at `(t, i) = (3, 1)` the matrix `Bᵀ (A^0)ᵀ α_3 w_0ᵀ` vanishes whereas
`f_3^{(1)}(I_1) - f_3^{(1)}(0) = 1`. -/
theorem nscStageCost_sub_ne_inner_printed_grad :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let w : ℤ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ if τ < 1 then 0 else e
    let α : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e
    let β : ℤ → EuclideanSpace ℝ (Fin 1) := 0
    let M : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let printedGrad : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ :=
      outerProdMatrix
        ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ((Bᵀ * (A ^ 0)ᵀ) *ᵥ (α 3).ofLp))
        (stackedDisturbance w 1 (3 - 1 - 2))
    (∀ τ : ℤ, τ < 1 → w τ = 0) ∧
    l2OpNorm A ≤ 1 - (1 / 2 : ℝ) ∧
    nscStageCost A B w α β 1 3 1 M - nscStageCost A B w α β 1 3 1 0 ≠
      ⟪printedGrad, M - 0⟫_ℝ := by
  intro A B e w α β M printedGrad
  have hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0 := fun τ hτ ↦ ite_eq_left hτ
  have hA : l2OpNorm A ≤ 1 - (1 / 2 : ℝ) := by
    refine (l2OpNorm_smul_one (1 / 2 : ℝ)).trans_eq ?_
    norm_num
  have hw0 : stackedDisturbance w 1 (3 - 1 - 2) = 0 := by
    ext ⟨j, k⟩
    simp [stackedDisturbance_apply, w]
  have hprinted : printedGrad = 0 := by
    dsimp only [printedGrad]
    rw [hw0]
    ext i jk
    simp [outerProdMatrix_apply]
  have htrue : nscStageCost A B w α β 1 3 1 M - nscStageCost A B w α β 1 3 1 0 = 1 := by
    rw [nscStageCost_sub_eq_inner_grad, nscStageGrad_succ, frobenius_inner_outerProdMatrix]
    simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, stackedDisturbance_apply, w, α, e, B, M]
  refine ⟨hw_init, hA, ?_⟩
  rw [hprinted, inner_zero_left, htrue]
  norm_num

end Section5Example

end Papers.arxiv_2404_03309
