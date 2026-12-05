module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Defs

/-!
# MicroAdamW Trajectory, Error-Feedback Bounds, and Iterate Contraction

Stochastic execution, Borel measurability, Appendix E.4 error-feedback and compressed-gradient
bounds (`arXiv:2405.15593v1`), and uniform iterate boundedness under positive decoupled weight
decay for MicroAdamW (Algorithm 4), formalized under standard Lean axioms on canonical
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Trajectory & preconditioner bounds**: `microAdamWCore`, `microAdamWTheta`,
  `microAdamWError`, `microAdamWM`, `microAdamWV`, `microAdamWGrad`, `microAdamWCompGrad`,
  `microAdamWV_nonneg`, `norm_adamPrecond_le_of_sqrt_ge`.
- **Stochastic oracle predicates & measurability**: `IsUnbiasedBoundedGradWOn`,
  `IsUnbiasedBoundedGradW`, `HasBoundedGradVarianceWOn`, `HasBoundedGradVarianceW`,
  `measurable_microAdamWCore`, `measurable_microAdamWTheta`, `measurable_microAdamWError`,
  `measurable_microAdamWM`, `measurable_microAdamWV`, `measurable_microAdamWGrad`,
  `measurable_microAdamWCompGrad`.
- **Error-feedback & iterate contraction bounds**: `microAdamW_norm_error_sq_le`,
  `microAdamW_expected_error_sq_le`, `microAdamW_expected_grad_sub_compGrad_sq_le`,
  `microAdamW_expected_compGrad_sq_le`, `microAdamW_norm_compGrad_le`, `microAdamW_norm_m_le`,
  `microAdamW_norm_v_le`, `microAdamW_trajectory_bounds`, `microAdamW_norm_theta_le`.

## Source correspondence

- Algorithm 4 (`MicroAdam_CameraReady.tex`, lines 1414–1428):
  `microAdamWCore` and component projections `microAdamWTheta`, `microAdamWError`, `microAdamWM`,
  `microAdamWV`, `microAdamWGrad`, `microAdamWCompGrad`.
- Assumptions 4 & 5 along Algorithm 4 (`MicroAdam_CameraReady.tex`): `IsUnbiasedBoundedGradWOn`,
  `IsUnbiasedBoundedGradW`,
  `HasBoundedGradVarianceWOn`, `HasBoundedGradVarianceW`.
- Appendix E.4 error-feedback lemma (`MicroAdam_CameraReady.tex`,
  lines 1498–1531): `microAdamW_norm_error_sq_le` and `microAdamW_expected_error_sq_le`.
- Appendix E.4 gradient-discrepancy and compressed-gradient bounds (`MicroAdam_CameraReady.tex`,
  lines 1472–1496 and 1535–1554): `microAdamW_expected_grad_sub_compGrad_sq_le`,
  `microAdamW_expected_compGrad_sq_le`, `microAdamW_norm_compGrad_le`, `microAdamW_norm_m_le`,
  `microAdamW_norm_v_le`, and `microAdamW_norm_theta_le`.

## Formalization Notes

Appendix E.4 (`MicroAdam_CameraReady.tex`, lines 1412–1647) adapts the AdamW analysis of Zhou et
al. (IEEE TPAMI 2024) to decoupled weight decay, where several auxiliary lemma statements and the
main display omit weight-decay terms or carry unstated preconditioner hypotheses; this module
proves the sound error-feedback, moment, and uniform iterate-contraction bounds, while the
repaired convergence theorems and counterexamples appear in `WeightDecayConvergence.lean` and
`WeightDecayCounterexamples.lean` (documented in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

/-! ### Algorithm 4 stochastic trajectory -/

section MicroAdamWTrajectory

variable {d : ℕ} {Ξ_g Ξ_q : Type*}

/-- Recursive state tuple $(\theta_{n+1}, e_{n+1}, m_n, v_n)$ of MicroAdamW after
$n$ completed steps, with decoupled weight decay $(1 - \eta_t \lambda)\theta_t$ and raw second
moment $v_t$ (without AMSGrad maximum). -/
noncomputable def microAdamWCore (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η lam : ℝ) (η_seq : ℕ → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    ℕ → MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (θ₁, 0, 0, 0)
  | n + 1, ω =>
    let (θ_t, e_t, m_prev, v_prev) := microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ n ω
    let g_t := gradOracle (n + 1) (ω n).1 θ_t
    let gTilde_t := C (g_t + e_t)
    let m_t := β₁ • m_prev + (1 - β₁) • gTilde_t
    let v_t := β₂ • v_prev + (1 - β₂) • vecSq gTilde_t
    ((1 - η_seq (n + 1) * lam) • θ_t - η • adamPrecond m_t v_t ε,
      Q (ω n).2 (e_t + g_t - gTilde_t), m_t, v_t)

section Components
variable (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (β₁ β₂ ε η lam : ℝ) (η_seq : ℕ → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))

/-- Parameter iterate $\theta_t$ ($t \ge 1$, $\theta_0 = \theta_1 = \theta_{\mathrm{init}}$). -/
noncomputable def microAdamWTheta (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    EuclideanSpace ℝ (Fin d) :=
  (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t - 1) ω).1
/-- Error feedback iterate $e_t$ ($t \ge 1$, $e_1 = 0$) of MicroAdamW. -/
noncomputable def microAdamWError (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    EuclideanSpace ℝ (Fin d) :=
  (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t - 1) ω).2.1
/-- First-order moment $m_t$ ($m_0 = 0$) of MicroAdamW. -/
noncomputable def microAdamWM (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω).2.2.1
/-- Second-order moment $v_t$ ($v_0 = 0$) of MicroAdamW. -/
noncomputable def microAdamWV (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω).2.2.2
/-- Uncompressed stochastic gradient $g_t = \widetilde{\nabla}_\theta f(\theta_t)$ ($0$ at $0$). -/
noncomputable def microAdamWGrad (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else
    gradOracle t (ω (t - 1)).1 (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)
/-- Compressed error-corrected gradient $\tilde{g}_t = \mathcal{C}(g_t + e_t)$ ($0$ at $0$). -/
noncomputable def microAdamWCompGrad (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else C (microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω +
    microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)
end Components

variable {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η lam : ℝ} {η_seq : ℕ → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}

private lemma microAdamWCore_congr : ∀ {n : ℕ} {ω₁ ω₂ : MicroAdamSample Ξ_g Ξ_q},
    (∀ k < n, ω₁ k = ω₂ k) → microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ n ω₁ =
      microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ n ω₂
  | 0, _, _, _ => rfl
  | n + 1, ω₁, ω₂, h => by
    have ih := microAdamWCore_congr (ω₁ := ω₁) (ω₂ := ω₂) fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    simp only [microAdamWCore, ih, h n (Nat.lt_succ_self n)]

/-- Definitional unfolding of `microAdamWTheta`. -/
theorem microAdamWTheta_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t - 1) ω).1 := rfl
/-- Definitional unfolding of `microAdamWError`. -/
theorem microAdamWError_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t - 1) ω).2.1 := rfl
/-- Definitional unfolding of `microAdamWM`. -/
theorem microAdamWM_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω).2.2.1 := rfl
/-- Definitional unfolding of `microAdamWV`. -/
theorem microAdamWV_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω).2.2.2 := rfl
/-- Definitional unfolding of `microAdamWGrad`. -/
theorem microAdamWGrad_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω = if t = 0 then 0 else
      gradOracle t (ω (t - 1)).1 (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := rfl
/-- Definitional unfolding of `microAdamWCompGrad`. -/
theorem microAdamWCompGrad_def (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω = if t = 0 then 0 else
      C (microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω +
        microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := rfl

/-- Initial convention $\theta_0 = \theta_1$. -/
@[simp] theorem microAdamWTheta_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 0 ω = θ₁ := rfl
/-- Initial parameter $\theta_1$ in MicroAdamW. -/
@[simp] theorem microAdamWTheta_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω = θ₁ := rfl
/-- Initial convention $e_0 = 0$. -/
@[simp] theorem microAdamWError_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 0 ω = 0 := rfl
/-- Initial error buffer $e_1 = 0$ in MicroAdamW. -/
@[simp] theorem microAdamWError_one (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω = 0 := rfl
/-- Initial first moment $m_0 = 0$ in MicroAdamW. -/
@[simp] theorem microAdamWM_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 0 ω = 0 := rfl
/-- Initial second moment $v_0 = 0$ in MicroAdamW. -/
@[simp] theorem microAdamWV_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 0 ω = 0 := rfl
/-- Convention $g_0 = 0$. -/
@[simp] theorem microAdamWGrad_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 0 ω = 0 := by simp [microAdamWGrad]
/-- Convention $\tilde{g}_0 = 0$. -/
@[simp] theorem microAdamWCompGrad_zero (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 0 ω = 0 := by simp [microAdamWCompGrad]

/-- Unfolding of $g_t$ for $t \ge 1$ in MicroAdamW. -/
theorem microAdamWGrad_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      gradOracle t (ω (t - 1)).1 (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := by
  rw [microAdamWGrad, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
/-- Unfolding of $\tilde{g}_t = \mathcal{C}(g_t + e_t)$ for $t \ge 1$ in MicroAdamW. -/
theorem microAdamWCompGrad_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      C (microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω +
          microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := by
  rw [microAdamWCompGrad, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
/-- Error update $e_{t+1} = \mathcal{Q}(e_t + g_t - \tilde{g}_t)$ for $t \ge 1$ in MicroAdamW. -/
theorem microAdamWError_succ {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t + 1) ω =
      Q (ω (t - 1)).2 (microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω +
        microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
        microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamWError, microAdamWCore, microAdamWCompGrad, microAdamWGrad, microAdamWTheta]
/-- First-moment update $m_t = \beta_1 m_{t-1} + (1 - \beta_1) \tilde{g}_t$ for $t \ge 1$. -/
theorem microAdamWM_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      β₁ • microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t - 1) ω +
        (1 - β₁) • microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamWM, microAdamWCore, microAdamWCompGrad, microAdamWGrad, microAdamWTheta,
    microAdamWError]
/-- Second-moment update $v_t = \beta_2 v_{t-1} + (1 - \beta_2) \tilde{g}_t^2$ for $t \ge 1$. -/
theorem microAdamWV_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω =
      β₂ • microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t - 1) ω +
        (1 - β₂) • vecSq (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamWV, microAdamWCore, microAdamWCompGrad, microAdamWGrad, microAdamWTheta,
    microAdamWError]
/-- Parameter update
$\theta_{t+1} = (1 - \eta_t \lambda) \theta_t - \eta \frac{m_t}{\sqrt{v_t + \epsilon}}$. -/
theorem microAdamWTheta_succ {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t + 1) ω =
      (1 - η_seq t * lam) • microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
        η • adamPrecond (microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)
          (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) ε := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [microAdamWTheta, microAdamWM, microAdamWV, microAdamWCore]

/-- Coordinatewise nonnegativity of $v_t$ in MicroAdamW for $\beta_2 \in [0, 1]$. -/
theorem microAdamWV_nonneg (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) :
    ∀ t (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d),
      0 ≤ microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω i
  | 0, _, _ => by simp
  | t + 1, ω, i => by
    have hv_prev := microAdamWV_nonneg hβ₂0 hβ₂1 t ω i
    have hrec := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i)
      (microAdamWV_of_pos (C := C) (Q := Q) (gradOracle := gradOracle) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (η := η) (lam := lam) (η_seq := η_seq) (θ₁ := θ₁) (t := t + 1) (Nat.succ_pos t) ω)
    rw [hrec, Nat.add_sub_cancel]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply]
    nlinarith [sq_nonneg (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t + 1) ω i)]

/-- Norm bound $\|u / \sqrt{v + \epsilon}\| \le \|u\| / c_1$ when $c_1 > 0$ and
$c_1 \le \sqrt{v_i + \epsilon}$ for every coordinate $i$. -/
theorem norm_adamPrecond_le_of_sqrt_ge {u v : EuclideanSpace ℝ (Fin d)} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hv : ∀ i, c₁ ≤ Real.sqrt (v i + ε)) : ‖adamPrecond u v ε‖ ≤ ‖u‖ / c₁ := by
  have hsq : ‖adamPrecond u v ε‖ ^ 2 ≤ (‖u‖ / c₁) ^ 2 := by
    rw [div_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [adamPrecond_apply, Real.norm_eq_abs, sq_abs, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hc₁)
      (pow_le_pow_left₀ hc₁.le (hv i) 2)
  have hnn : 0 ≤ ‖u‖ / c₁ := div_nonneg (norm_nonneg _) hc₁.le
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

end MicroAdamWTrajectory

/-! ### Assumptions 4 & 5 and measurability -/

section MicroAdamWAssumptions
variable {d : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g]
  (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure Ξ_g) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (β₁ β₂ ε η lam : ℝ) (η_seq : ℕ → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))

/-- Unbiasedness and uniform $G$-norm bound on the stochastic gradient oracle along MicroAdamW up
to horizon $N$. -/
def IsUnbiasedBoundedGradWOn (N : ℕ) (G : ℝ) : Prop :=
  0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
    (∀ t, 1 ≤ t → t ≤ N → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
      ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
    ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤ G
/-- Definitional unfolding of `IsUnbiasedBoundedGradWOn`. -/
theorem isUnbiasedBoundedGradWOn_def (N : ℕ) (G : ℝ) :
    IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G =
      (0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → t ≤ N → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t ∈ Finset.Icc 1 N, ∀ ω,
          ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤ G) := rfl
/-- Global-in-time unbiasedness and uniform $G$-norm bound on the stochastic gradient oracle along
MicroAdamW. -/
def IsUnbiasedBoundedGradW (G : ℝ) : Prop :=
  0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
    (∀ t, 1 ≤ t → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
      ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
    ∀ t, 1 ≤ t → ∀ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤ G
/-- Definitional unfolding of `IsUnbiasedBoundedGradW`. -/
theorem isUnbiasedBoundedGradW_def (G : ℝ) :
    IsUnbiasedBoundedGradW C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ G =
      (0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t, 1 ≤ t → ∀ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤ G) := rfl

variable {C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁}
/-- Equivalence characterization of `IsUnbiasedBoundedGradWOn`. -/
@[simp, grind =] theorem isUnbiasedBoundedGradWOn_iff {N : ℕ} {G : ℝ} :
    IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G ↔
      0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → t ≤ N → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t ∈ Finset.Icc 1 N, ∀ ω,
          ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤ G := Iff.rfl
/-- Equivalence characterization of `IsUnbiasedBoundedGradW`. -/
@[simp, grind =] theorem isUnbiasedBoundedGradW_iff {G : ℝ} :
    IsUnbiasedBoundedGradW C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ G ↔
      0 ≤ G ∧ (∀ t, Measurable (Function.uncurry (gradOracle t))) ∧
        (∀ t, 1 ≤ t → ∀ θ, Integrable (fun ξ ↦ gradOracle t ξ θ) μ_g ∧
          ∫ ξ, gradOracle t ξ θ ∂μ_g = gradient f θ) ∧
        ∀ t, 1 ≤ t → ∀ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤ G :=
  Iff.rfl
/-- Restriction of `IsUnbiasedBoundedGradW` to any finite horizon $N$. -/
theorem IsUnbiasedBoundedGradW.on_horizon {G : ℝ}
    (h : IsUnbiasedBoundedGradW C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ G) (N : ℕ) :
    IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G :=
  ⟨h.1, h.2.1, fun t ht _ ↦ h.2.2.1 t ht, fun t ht ↦ h.2.2.2 t (Finset.mem_Icc.mp ht).1⟩
end MicroAdamWAssumptions

section MicroAdamWVarianceAndBounds
variable {d : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]

section VarianceDefs
variable (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q)
  (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (β₁ β₂ ε η lam : ℝ) (η_seq : ℕ → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))

/-- Conditional variance bound $\mathbb{E}\|g_t - \nabla f(\theta_t)\|^2 \le \sigma^2$ along
MicroAdamW up to horizon $N$. -/
def HasBoundedGradVarianceWOn (N : ℕ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ t ∈ Finset.Icc 1 N,
    ∫ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
        gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2
      ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2
/-- Definitional unfolding of `HasBoundedGradVarianceWOn`. -/
theorem hasBoundedGradVarianceWOn_def (N : ℕ) (σ : ℝ) :
    HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ N σ =
      (0 ≤ σ ∧ ∀ t ∈ Finset.Icc 1 N,
        ∫ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
            gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2) := rfl
/-- Global-in-time conditional variance bound $\mathbb{E}\|g_t - \nabla f(\theta_t)\|^2 \le
\sigma^2$ along MicroAdamW. -/
def HasBoundedGradVarianceW (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ t, 1 ≤ t →
    ∫ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
        gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2
      ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2
/-- Definitional unfolding of `HasBoundedGradVarianceW`. -/
theorem hasBoundedGradVarianceW_def (σ : ℝ) :
    HasBoundedGradVarianceW C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ σ =
      (0 ≤ σ ∧ ∀ t, 1 ≤ t →
        ∫ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
            gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2) := rfl

variable {C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁}
/-- Equivalence characterization of `HasBoundedGradVarianceWOn`. -/
@[simp, grind =] theorem hasBoundedGradVarianceWOn_iff {N : ℕ} {σ : ℝ} :
    HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ N σ ↔
      0 ≤ σ ∧ ∀ t ∈ Finset.Icc 1 N,
        ∫ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
            gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2 := Iff.rfl
/-- Equivalence characterization of `HasBoundedGradVarianceW`. -/
@[simp, grind =] theorem hasBoundedGradVarianceW_iff {σ : ℝ} :
    HasBoundedGradVarianceW C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ σ ↔
      0 ≤ σ ∧ ∀ t, 1 ≤ t →
        ∫ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
            gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2
          ∂(microAdamMeasure μ_g μ_q) ≤ σ ^ 2 := Iff.rfl
/-- Restriction of `HasBoundedGradVarianceW` to any finite horizon $N$. -/
theorem HasBoundedGradVarianceW.on_horizon {σ : ℝ}
    (h : HasBoundedGradVarianceW C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ σ) (N : ℕ) :
    HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ N σ :=
  ⟨h.1, fun t ht ↦ h.2 t (Finset.mem_Icc.mp ht).1⟩
end VarianceDefs

variable {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η lam : ℝ} {η_seq : ℕ → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}

/-- Borel measurability of `microAdamWCore`. -/
theorem measurable_microAdamWCore (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) :
    ∀ n, Measurable (microAdamWCore C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ n)
  | 0 => measurable_const
  | n + 1 => by
    have hstate := measurable_microAdamWCore hC hQ hg n
    have hstep : Measurable (fun ω : MicroAdamSample Ξ_g Ξ_q ↦ ω n) := measurable_pi_apply n
    have hgt := (hg (n + 1)).comp (hstep.fst.prodMk hstate.fst)
    have hgTilde := hC.comp (hgt.add hstate.snd.fst)
    have heNext := hQ.comp (hstep.snd.prodMk ((hstate.snd.fst.add hgt).sub hgTilde))
    have hmNext := (hstate.snd.snd.fst.const_smul β₁).add (hgTilde.const_smul (1 - β₁))
    have hvNext := (hstate.snd.snd.snd.const_smul β₂).add
      ((continuous_vecSq.measurable.comp hgTilde).const_smul (1 - β₂))
    exact ((hstate.fst.const_smul (1 - η_seq (n + 1) * lam)).sub
      (((measurable_adamPrecond (ε := ε)).comp (hmNext.prodMk hvNext)).const_smul η)).prodMk
      (heNext.prodMk (hmNext.prodMk hvNext))

/-- Borel measurability of $\theta_t$ in MicroAdamW. -/
theorem measurable_microAdamWTheta (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t) :=
  (measurable_microAdamWCore hC hQ hg (t - 1)).fst
/-- Borel measurability of $e_t$ in MicroAdamW. -/
theorem measurable_microAdamWError (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t) :=
  (measurable_microAdamWCore hC hQ hg (t - 1)).snd.fst
/-- Borel measurability of $m_t$ in MicroAdamW. -/
theorem measurable_microAdamWM (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t) :=
  (measurable_microAdamWCore hC hQ hg t).snd.snd.fst
/-- Borel measurability of $v_t$ in MicroAdamW. -/
theorem measurable_microAdamWV (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t) :=
  (measurable_microAdamWCore hC hQ hg t).snd.snd.snd

/-- Borel measurability of $g_t$ in MicroAdamW. -/
theorem measurable_microAdamWGrad (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t) := by
  by_cases ht : t = 0
  · subst ht; rw [funext microAdamWGrad_zero]; exact measurable_const
  · rw [funext (microAdamWGrad_of_pos (Nat.pos_of_ne_zero ht))]
    exact (hg t).comp (((measurable_pi_apply (t - 1)).fst).prodMk
      (measurable_microAdamWTheta hC hQ hg t))

/-- Borel measurability of $\tilde{g}_t$ in MicroAdamW. -/
theorem measurable_microAdamWCompGrad (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    Measurable (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t) := by
  by_cases ht : t = 0
  · subst ht; rw [funext microAdamWCompGrad_zero]; exact measurable_const
  · rw [funext (microAdamWCompGrad_of_pos (Nat.pos_of_ne_zero ht))]
    exact hC.comp ((measurable_microAdamWGrad hC hQ hg t).add
      (measurable_microAdamWError hC hQ hg t))

/-! ### Sound Appendix E.4 error-feedback bounds and iterate contraction -/

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le (x + y) z).trans (add_le_add_left (norm_add_le x y) ‖z‖)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

private lemma integrable_norm_sq_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → EuclideanSpace ℝ (Fin d)}
    (hF : Measurable F) {B : ℝ} (hB : ∀ ω, ‖F ω‖ ^ 2 ≤ B) : Integrable (fun ω ↦ ‖F ω‖ ^ 2) μ :=
  Integrable.of_bound (hF.norm.pow_const 2).aestronglyMeasurable (max B 0) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hB ω).trans (le_max_left B 0))

/-- Pointwise squared norm bound on the quantized error-feedback buffer $e_t$ in MicroAdamW. -/
theorem microAdamW_norm_error_sq_le {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N + 1)
    (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ^ 2 ≤
      (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2 * G ^ 2 := by
  have hr_nn : 0 ≤ (1 + ω_q) * q := mul_nonneg (by linarith [hQ.1]) hC.2.1
  have h1r := sub_pos.mpr hqω; have hG := hGrad.1
  have hnorm_bound : ∀ k, k ≤ N →
      ‖microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (k + 1) ω‖ ≤
        (1 + ω_q) * q / (1 - (1 + ω_q) * q) * G := by
    intro k hk; induction k with
    | zero => simp only [Nat.zero_add, microAdamWError_one, norm_zero]; positivity
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      rw [microAdamWError_succ hk1, microAdamWCompGrad_of_pos hk1]
      set g_k := microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (k + 1) ω
      set e_k := microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (k + 1) ω
      have hstep : ‖Q (ω k).2 (e_k + g_k - C (g_k + e_k))‖ ≤ (1 + ω_q) * q * (‖e_k‖ + ‖g_k‖) := by
        have hq1 := hQ.norm_apply_le (ω k).2 (e_k + g_k - C (g_k + e_k))
        rw [show ‖e_k + g_k - C (g_k + e_k)‖ = ‖C (g_k + e_k) - (g_k + e_k)‖ by
          rw [← norm_neg]; congr 1; abel] at hq1
        have hq2 := hq1.trans (mul_le_mul_of_nonneg_left (hC.2.2.2 _) (by linarith [hQ.1]))
        rw [← mul_assoc] at hq2
        exact hq2.trans (mul_le_mul_of_nonneg_left ((norm_add_le g_k e_k).trans_eq (add_comm _ _))
          hr_nn)
      exact (hstep.trans (mul_le_mul_of_nonneg_left (add_le_add (ih (Nat.le_of_succ_le hk))
        (hGrad.2.2.2 (k + 1) (Finset.mem_Icc.mpr ⟨hk1, hk⟩) ω)) hr_nn)).trans_eq
        (by field_simp [h1r.ne']; ring)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_bound k (by omega)) 2
  have hrhs : ((1 + ω_q) * q / (1 - (1 + ω_q) * q) * G) ^ 2 =
      (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2 * G ^ 2 := by field_simp [h1r.ne']
  simpa only [hrhs, add_comm 1 k] using hsq
/-- Expected squared norm bound on the quantized error-feedback buffer $e_t$ in MicroAdamW. -/
theorem microAdamW_expected_error_sq_le
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N + 1) :
    ∫ ω, ‖microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ^ 2
        ∂(microAdamMeasure μ_g μ_q) ≤
      (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2 * G ^ 2 :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
    (ae_of_all _ fun ω ↦ microAdamW_norm_error_sq_le hC hQ hGrad hqω ht1 htN ω)).trans_eq (by simp)
/-- Expected squared discrepancy between $\nabla f(\theta_t)$ and $\tilde{g}_t$ in MicroAdamW. -/
theorem microAdamW_expected_grad_sub_compGrad_sq_le
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q fStar L G σ : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hVar : HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η lam η_seq θ₁ N σ)
    (hqω : (1 + ω_q) * q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, ‖gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) -
        microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ^ 2
        ∂(microAdamMeasure μ_g μ_q) ≤
      9 * ∫ ω, ‖microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ^ 2
        ∂(microAdamMeasure μ_g μ_q) + 6 * G ^ 2 + 3 * σ ^ 2 := by
  let P := microAdamMeasure μ_g μ_q
  let e := microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t
  let g := microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t
  let gT := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t
  let gf := fun ω ↦ gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)
  have hmem := Finset.mem_Icc.mpr ⟨ht1, htN⟩
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith [hC.2.1, hC.2.2.1]
  have hpt : ∀ ω, ‖gf ω - gT ω‖ ^ 2 ≤ 9 * ‖e ω‖ ^ 2 + 6 * G ^ 2 + 3 * ‖g ω - gf ω‖ ^ 2 := fun ω ↦ by
    have h1 := norm_add_three_sq_le (C (g ω + e ω) - (g ω + e ω)) (e ω) (g ω - gf ω)
    have hsum_eq : (C (g ω + e ω) - (g ω + e ω)) + e ω + (g ω - gf ω) = gT ω - gf ω := by
      dsimp only [gT, g, e]; rw [microAdamWCompGrad_of_pos ht1]; abel
    rw [hsum_eq, norm_sub_rev] at h1
    have h2 : ‖C (g ω + e ω) - (g ω + e ω)‖ ^ 2 ≤ q ^ 2 * ‖g ω + e ω‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hC.2.2.2 (g ω + e ω)) 2
    nlinarith [norm_add_sq_le_two (g ω) (e ω),
      pow_le_pow_left₀ (norm_nonneg _) (hGrad.2.2.2 t hmem ω) 2,
      sq_nonneg q, sq_nonneg ‖e ω‖, sq_nonneg ‖g ω‖]
  have hθ_m := measurable_microAdamWTheta (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam)
    (η_seq := η_seq) (θ₁ := θ₁) hC.1 hQ.2.1.measurable hGrad.2.1 t
  have he_m := measurable_microAdamWError (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam)
    (η_seq := η_seq) (θ₁ := θ₁) hC.1 hQ.2.1.measurable hGrad.2.1 t
  have hg_m := measurable_microAdamWGrad (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam)
    (η_seq := η_seq) (θ₁ := θ₁) hC.1 hQ.2.1.measurable hGrad.2.1 t
  have he_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P := integrable_norm_sq_of_bound he_m fun ω ↦
    microAdamW_norm_error_sq_le hC hQ hGrad hqω ht1 (Nat.le_succ_of_le htN) ω
  have hgf_bdd : ∀ ω, ‖gf ω‖ ≤ G := fun ω ↦ by
    change ‖gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ≤ G
    rw [← (hGrad.2.2.1 t ht1 htN _).2]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const G) (ae_of_all _ fun ξ ↦ ?_)).trans_eq
      (by simp)); dsimp only
    let ω' : MicroAdamSample Ξ_g Ξ_q := fun k ↦ if k < t - 1 then ω k else (ξ, (ω k).2)
    have hθ' := congrArg Prod.fst (microAdamWCore_congr (C := C) (Q := Q) (gradOracle := gradOracle)
      (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam) (η_seq := η_seq) (θ₁ := θ₁) (n := t - 1)
      (ω₁ := ω') (ω₂ := ω) fun k hk ↦ by simp [ω', hk])
    have hg' : microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω' =
        gradOracle t ξ (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) := by
      rw [microAdamWGrad_of_pos ht1]; dsimp only [microAdamWTheta]; rw [hθ']; simp [ω']
    rw [← hg']; exact hGrad.2.2.2 t hmem ω'
  have hvar_int : Integrable (fun ω ↦ ‖g ω - gf ω‖ ^ 2) P :=
    integrable_norm_sq_of_bound (hg_m.sub (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      hθ_m)) (B := 4 * G ^ 2) fun ω ↦ by
        have h1 : ‖g ω - gf ω‖ ≤ 2 * G :=
          (norm_sub_le _ _).trans (by linarith [hGrad.2.2.2 t hmem ω, hgf_bdd ω])
        linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have h1 : Integrable (fun ω ↦ 9 * ‖e ω‖ ^ 2) P := he_int.const_mul 9
  have h2 : Integrable (fun _ : MicroAdamSample Ξ_g Ξ_q ↦ 6 * G ^ 2) P := integrable_const _
  have h12 : Integrable (fun ω ↦ 9 * ‖e ω‖ ^ 2 + 6 * G ^ 2) P := h1.add h2
  have h3 : Integrable (fun ω ↦ 3 * ‖g ω - gf ω‖ ^ 2) P := hvar_int.const_mul 3
  have hstep : ∫ ω, ‖gf ω - gT ω‖ ^ 2 ∂P ≤
      ∫ ω, (9 * ‖e ω‖ ^ 2 + 6 * G ^ 2 + 3 * ‖g ω - gf ω‖ ^ 2) ∂P :=
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (h12.add h3 : Integrable (fun ω ↦ 9 * ‖e ω‖ ^ 2 + 6 * G ^ 2 + 3 * ‖g ω - gf ω‖ ^ 2) P)
      (ae_of_all _ hpt)
  have heval : ∫ ω, (9 * ‖e ω‖ ^ 2 + 6 * G ^ 2 + 3 * ‖g ω - gf ω‖ ^ 2) ∂P =
      9 * ∫ ω, ‖e ω‖ ^ 2 ∂P + 6 * G ^ 2 + 3 * ∫ ω, ‖g ω - gf ω‖ ^ 2 ∂P := by
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul 9, integral_const_mul 3]; simp
  change ∫ ω, ‖gf ω - gT ω‖ ^ 2 ∂P ≤ 9 * ∫ ω, ‖e ω‖ ^ 2 ∂P + 6 * G ^ 2 + 3 * σ ^ 2
  linarith [hVar.2 t hmem]
/-- Expected squared norm bound for the compressed gradient $\tilde{g}_t$ in MicroAdamW. -/
theorem microAdamW_expected_compGrad_sq_le
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, ‖microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ^ 2
        ∂(microAdamMeasure μ_g μ_q) ≤
      4 * (1 + q ^ 2) * (1 + (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 := by
  have hpt : ∀ ω, ‖microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ^ 2 ≤
      4 * (1 + q ^ 2) * (1 + (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 := fun ω ↦ by
    rw [microAdamWCompGrad_of_pos ht1]
    set g_t := microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω
    set e_t := microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω
    have h1 := norm_add_sq_le_two (C (g_t + e_t) - (g_t + e_t)) (g_t + e_t)
    rw [sub_add_cancel] at h1
    have h2 : ‖C (g_t + e_t) - (g_t + e_t)‖ ^ 2 ≤ q ^ 2 * ‖g_t + e_t‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hC.2.2.2 (g_t + e_t)) 2
    nlinarith [norm_add_sq_le_two g_t e_t, sq_nonneg q,
      pow_le_pow_left₀ (norm_nonneg _) (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω) 2,
      microAdamW_norm_error_sq_le hC hQ hGrad hqω ht1 (Nat.le_succ_of_le htN) ω]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
    (ae_of_all _ hpt)).trans_eq (by simp)
/-- Uniform pointwise norm bound on $\tilde{g}_t$ up to horizon $N$. -/
theorem microAdamW_norm_compGrad_le {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) {t : ℕ} (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤
      (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G := by
  have h1r := sub_pos.mpr hqω; have hG := hGrad.1; have hq := hC.2.1; have hω := hQ.1
  by_cases ht0 : t = 0
  · subst ht0; simp only [microAdamWCompGrad_zero, norm_zero]; positivity
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0; rw [microAdamWCompGrad_of_pos ht1]
    set g_t := microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω
    set e_t := microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω
    let B_e := (1 + ω_q) * q / (1 - (1 + ω_q) * q) * G
    have hBe_nn : 0 ≤ B_e := by positivity
    have he_sq : ‖e_t‖ ^ 2 ≤ B_e ^ 2 := by
      convert microAdamW_norm_error_sq_le hC hQ hGrad hqω ht1 (Nat.le_succ_of_le htN) ω using 1
      dsimp only [B_e]; field_simp [h1r.ne']
    have he_t : ‖e_t‖ ≤ B_e := by nlinarith [norm_nonneg e_t]
    have h1 : ‖C (g_t + e_t)‖ ≤ ‖g_t + e_t‖ + ‖C (g_t + e_t) - (g_t + e_t)‖ := norm_le_insert' _ _
    nlinarith [hC.2.2.2 (g_t + e_t), norm_add_le g_t e_t,
      hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω]

/-- Uniform pointwise norm bound on the first moment $m_t$ up to horizon $N$. -/
theorem microAdamW_norm_m_le {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    {t : ℕ} (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω‖ ≤
      (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G := by
  let B_m := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
  have h1r := sub_pos.mpr hqω; have hα_nn := sub_nonneg.mpr hβ₁1
  have hBm_nn : 0 ≤ B_m := by
    have hG := hGrad.1; have hq := hC.2.1; have hω := hQ.1; positivity
  induction t with
  | zero => simpa using hBm_nn
  | succ s ih =>
    rw [microAdamWM_of_pos (t := s + 1) (Nat.succ_pos s), Nat.add_sub_cancel]
    have htri := norm_add_le (β₁ • microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω)
      ((1 - β₁) • microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (s + 1) ω)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁0, Real.norm_of_nonneg hα_nn] at htri
    exact (htri.trans (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le htN)) hβ₁0)
      (mul_le_mul_of_nonneg_left (microAdamW_norm_compGrad_le hC hQ hGrad hqω htN ω)
        hα_nn))).trans_eq (by ring)

/-- Uniform coordinatewise upper bound on the second moment $v_t$ up to horizon $N$. -/
theorem microAdamW_norm_v_le {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {t : ℕ} (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d) :
    microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω i ≤
      ((1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G) ^ 2 := by
  let B_m := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
  have hα₂_nn := sub_nonneg.mpr hβ₂1
  induction t with
  | zero => simp only [microAdamWV_zero, PiLp.zero_apply]; exact sq_nonneg B_m
  | succ s ih =>
    have hrec := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i)
      (microAdamWV_of_pos (C := C) (Q := Q) (gradOracle := gradOracle) (β₁ := β₁) (β₂ := β₂)
        (ε := ε) (η := η) (lam := lam) (η_seq := η_seq) (θ₁ := θ₁) (t := s + 1) (Nat.succ_pos s) ω)
    rw [hrec, Nat.add_sub_cancel]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply]
    have hg_sq : (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (s + 1) ω i) ^ 2 ≤
        B_m ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((abs_apply_le_norm _ i).trans (microAdamW_norm_compGrad_le hC hQ hGrad hqω htN ω)) 2
    nlinarith [ih (Nat.le_of_succ_le htN)]

/-- Finite-horizon pointwise boundedness of $\tilde{g}_s$, $m_s$, $\theta_s$, and
$\nabla f(\theta_s)$ along the MicroAdamW trajectory. -/
theorem microAdamW_trajectory_bounds {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q fStar L G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    (∀ s ≤ N, ∃ B, ∀ ω, ‖microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω‖ ≤ B) ∧
    (∀ s ≤ N, ∃ B, ∀ ω, ‖microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω‖ ≤ B) ∧
    (∀ s ≤ N + 1, ∃ B, ∀ ω, ‖microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω‖ ≤ B) ∧
    (∀ s ≤ N + 1, ∃ B, ∀ ω,
      ‖gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω)‖ ≤ B) := by
  let B_m := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
  have hv_nn := microAdamWV_nonneg (C := C) (Q := Q) (gradOracle := gradOracle)
    (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam) (η_seq := η_seq) (θ₁ := θ₁) hβ₂0 hβ₂1
  have hθ_k : ∀ k ≤ N, ∃ B, ∀ ω,
      ‖microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (k + 1) ω‖ ≤ B := by
    intro k hk; induction k with
    | zero => exact ⟨‖θ₁‖, fun _ ↦ by simp⟩
    | succ s ih =>
      obtain ⟨Bθ, hBθ⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨|1 - η_seq (s + 1) * lam| * max Bθ 0 + |η| * (max B_m 0 / Real.sqrt ε), fun ω ↦ ?_⟩
      rw [microAdamWTheta_succ (Nat.succ_pos s)]
      have hpre := norm_adamPrecond_le
        (u := microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (s + 1) ω) (hv_nn (s + 1) ω) hε
      have htri := norm_sub_le
        ((1 - η_seq (s + 1) * lam) •
          microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (s + 1) ω)
        (η • adamPrecond (microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (s + 1) ω)
          (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (s + 1) ω) ε)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
      exact htri.trans (add_le_add
        (mul_le_mul_of_nonneg_left ((hBθ ω).trans (le_max_left _ _)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hpre.trans (div_le_div_of_nonneg_right
          ((microAdamW_norm_m_le hC hQ hGrad hqω hβ₁0 hβ₁1.le hk ω).trans (le_max_left _ _))
          (Real.sqrt_nonneg _))) (abs_nonneg _)))
  have hθ_bdd : ∀ s ≤ N + 1,
      ∃ B, ∀ ω, ‖microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω‖ ≤ B := by
    rintro (_ | k) hs
    · exact ⟨‖θ₁‖, fun _ ↦ by simp⟩
    · exact hθ_k k (Nat.le_of_succ_le_succ hs)
  refine ⟨fun s hs ↦ ⟨B_m, microAdamW_norm_compGrad_le hC hQ hGrad hqω hs⟩,
    fun s hs ↦ ⟨B_m, microAdamW_norm_m_le hC hQ hGrad hqω hβ₁0 hβ₁1.le hs⟩, hθ_bdd, fun s hs ↦ ?_⟩
  obtain ⟨Bθ, hBθ⟩ := hθ_bdd s hs
  refine ⟨‖gradient f 0‖ + L * max Bθ 0, fun ω ↦ ?_⟩
  set θ_s := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ s ω
  calc ‖gradient f θ_s‖ ≤ ‖gradient f 0‖ + ‖gradient f θ_s - gradient f 0‖ := norm_le_insert' _ _
    _ ≤ ‖gradient f 0‖ + L * ‖θ_s - 0‖ := add_le_add_right (hf.2.2.2 θ_s 0) _
    _ ≤ ‖gradient f 0‖ + L * max Bθ 0 := by
        rw [sub_zero]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left ((hBθ ω).trans (le_max_left _ _)) hf.1.le) _

/-- Uniform horizon-independent iterate bound for MicroAdamW under contractive error feedback with
positive decoupled weight decay ($0 < \lambda$, $0 < \eta$, $\eta \lambda \le 1$,
$c_1 \le \sqrt{v_{s,i} + \epsilon}$): for all $1 \le t \le N + 1$,
$\|\theta_t(\omega)\| \le \max(\|\theta_1\|, B_m / (\lambda c_1))$. -/
theorem microAdamW_norm_theta_le {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q G c₁ : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam (fun _ ↦ η) θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (hlam : 0 < lam) (hη : 0 < η) (hη_lam : η * lam ≤ 1) (hc₁ : 0 < c₁)
    (ω : MicroAdamSample Ξ_g Ξ_q) (hvHat : ∀ s ∈ Finset.Icc 1 N, ∀ i : Fin d,
      c₁ ≤ Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ s ω i + ε))
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N + 1) :
    let B_m := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
    ‖microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω‖ ≤
      max ‖θ₁‖ (B_m / (lam * c₁)) := by
  intro B_m; let R := max ‖θ₁‖ (B_m / (lam * c₁))
  have h1ηlam : 0 ≤ 1 - η * lam := sub_nonneg.mpr hη_lam
  have hBm_le : B_m / c₁ ≤ lam * R :=
    calc B_m / c₁ = lam * (B_m / (lam * c₁)) := by field_simp [hlam.ne', hc₁.ne']
      _ ≤ lam * R := mul_le_mul_of_nonneg_left (le_max_right ‖θ₁‖ _) hlam.le
  have hbound : ∀ k, k ≤ N →
      ‖microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (k + 1) ω‖ ≤ R := by
    intro k hk; induction k with
    | zero => simp only [Nat.zero_add, microAdamWTheta_one]; exact le_max_left _ _
    | succ s ih =>
      have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
      rw [microAdamWTheta_succ hs1]
      set θ_s := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (s + 1) ω
      set m_s := microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (s + 1) ω
      set v_s := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (s + 1) ω
      have htri := norm_sub_le ((1 - η * lam) • θ_s) (η • adamPrecond m_s v_s ε)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1ηlam, Real.norm_of_nonneg hη.le] at htri
      have hpre : ‖adamPrecond m_s v_s ε‖ ≤ B_m / c₁ :=
        (norm_adamPrecond_le_of_sqrt_ge hc₁ (hvHat (s + 1) (Finset.mem_Icc.mpr ⟨hs1, hk⟩))).trans
          (div_le_div_of_nonneg_right
            (microAdamW_norm_m_le hC hQ hGrad hqω hβ₁0 hβ₁1 hk ω) hc₁.le)
      exact (htri.trans (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) h1ηlam)
        (mul_le_mul_of_nonneg_left (hpre.trans hBm_le) hη.le))).trans_eq (by ring)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  simpa only [add_comm 1 k] using hbound k (by omega)
end MicroAdamWVarianceAndBounds
end Papers.arxiv_2405_15593
