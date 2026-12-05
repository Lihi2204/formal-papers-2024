module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaan Ozkara, Can Karakus, Parameswaran
   Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher, "MADA: Meta-Adaptive
   Optimizers through hyper-gradient Descent", arXiv:2401.08893 (v3),
   https://arxiv.org/abs/2401.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# AVGrad Soundness, Effective Learning Rate Monotonicity, and Adaptive Moment Sum Inequalities
This module formalizes the mathematical analysis of the AVGrad optimizer and its interpolation with
Adam from *MADA: Meta-Adaptive Optimizers through hyper-gradient Descent* (`arXiv:2401.08893v3`)
under standard Lean axioms, together with the deterministic adaptive-sum and finite
geometric-series inequalities used in the convergence proofs of the interpolated optimizer and
AVGrad with and without momentum. See `README.md` (`## Formalization Notes`) for notes on
Proposition 1.
## Main declarations
- `Papers.arxiv_2401_08893.avgradM`, `Papers.arxiv_2401_08893.avgradBarV`,
  `Papers.arxiv_2401_08893.avgradTildeV`, `Papers.arxiv_2401_08893.mul_avgradTildeV_eq_sum`,
  `Papers.arxiv_2401_08893.avgradTildeV_eq_sum_div`: AVGrad first- and second-moment recurrences
  and the closed-form identity $\tilde{v}_t = \frac{1}{t}\sum_{j=1}^t \bar{v}_j$.
- `Papers.arxiv_2401_08893.interpSecondMoment`, `Papers.arxiv_2401_08893.effectiveLRConst`,
  `Papers.arxiv_2401_08893.effectiveLRDecay`, `Papers.arxiv_2401_08893.effectiveLRDecay_eq`:
  interpolated Adam-AVGrad second moment $v_t = \rho_t \bar{v}_t + (1 - \rho_t)\tilde{v}_t$ and
  constant / $1/\sqrt{t}$-decaying effective learning rates.
- `Papers.arxiv_2401_08893.propAvgradBound`, `Papers.arxiv_2401_08893.le_propAvgradBound_iff`,
  `Papers.arxiv_2401_08893.exists_propAvgrad_effectiveLR_increase_counterexample`,
  `Papers.arxiv_2401_08893.mul_interpSecondMoment_mono_of_le`,
  `Papers.arxiv_2401_08893.effectiveLRDecay_anti_of_le`,
  `Papers.arxiv_2401_08893.mul_interpSecondMoment_mono_of_div_t`,
  `Papers.arxiv_2401_08893.effectiveLRDecay_anti_of_div_t`: algebraic characterization,
  counterexample, and sharp repair of the effective learning rate monotonicity condition, plus its
  specialization to $\rho_t = \rho / t$ for $0 \le \rho \le \beta_2 \le 1$.
- `Papers.arxiv_2401_08893.mul_le_half_mul_sq_add_div`,
  `Papers.arxiv_2401_08893.abs_mul_le_half_mul_sq_add_div`: weighted Young inequality.
- `Papers.arxiv_2401_08893.emaSum`, `Papers.arxiv_2401_08893.cumEmaSum`,
  `Papers.arxiv_2401_08893.interpNormSeq`, `Papers.arxiv_2401_08893.posLog`,
  `Papers.arxiv_2401_08893.thm3_lemma2`,
  `Papers.arxiv_2401_08893.sum_div_add_cumEmaSum_le_log`: logarithmic telescoping bounds for
  interpolated and pure-AVGrad adaptive second-moment denominators.
- `Papers.arxiv_2401_08893.avgradM_eq_mul_emaSum`,
  `Papers.arxiv_2401_08893.avgrad_interp_step_eq_absorbed_step`,
  `Papers.arxiv_2401_08893.interp_conv_bound_strict_min_at_beta2`: exact step equivalence under
  learning-rate absorption of $(1 - \beta_1) / \sqrt{1 - \beta_2}$ and $1/\sqrt{t}$ scaling, and
  strict optimality of $\rho = \beta_2$ over $[0, \beta_2)$ in the interpolated convergence bound.
- `Papers.arxiv_2401_08893.fact_sum_pow_mul_le`,
  `Papers.arxiv_2401_08893.fact_sum_pow_mul_sqrt_le`,
  `Papers.arxiv_2401_08893.fact_sum_pow_mul_sqrt_succ_le`,
  `Papers.arxiv_2401_08893.fact_sum_pow_mul_sqrt_mul_succ_le`,
  `Papers.arxiv_2401_08893.lemma4_sum_sq_div_le`,
  `Papers.arxiv_2401_08893.lemma4_sum_sq_div_le_of_abs_le`: finite weighted geometric-series
  bounds and squared first-moment EMA sum bounds.
## Source correspondence
- Section 4.1 (AVGrad definition and Proposition 1):
  `avgradM`, `avgradBarV`, `avgradTildeV`, `mul_avgradTildeV_eq_sum`, `avgradTildeV_eq_sum_div`,
  `interpSecondMoment`, `effectiveLRConst`, `effectiveLRDecay`, `effectiveLRDecay_eq`,
  `propAvgradBound`, `le_propAvgradBound_iff`,
  `exists_propAvgrad_effectiveLR_increase_counterexample`, `mul_interpSecondMoment_mono_of_le`,
  `effectiveLRDecay_anti_of_le`, `mul_interpSecondMoment_mono_of_div_t`,
  `effectiveLRDecay_anti_of_div_t`.
- Section 4.2 Remark & Figures 1–2:
  `interp_conv_bound_strict_min_at_beta2`.
- Appendix A (Setup, weighted Young inequality, and Lemma 2):
  `avgradM_eq_mul_emaSum`, `avgrad_interp_step_eq_absorbed_step`,
  `mul_le_half_mul_sq_add_div`, `emaSum`, `cumEmaSum`, `interpNormSeq`, `posLog`,
  `sum_div_add_interpNormSeq_le_log_bT`, `thm3_lemma2`, `sum_div_add_cumEmaSum_le_log`.
- Appendix B (Lemma 4 and Facts 1–3): `sum_pow_le`, `fact_sum_pow_mul_le`,
  `fact_sum_pow_mul_sqrt_le`, `fact_sum_pow_mul_sqrt_succ_le`,
  `fact_sum_pow_mul_sqrt_mul_succ_le`, `emaSum_sq_le`, `lemma4_sum_sq_div_le`,
  `lemma4_sum_sq_div_le_of_abs_le`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08893

/-! ### Section 4.1: AVGrad First and Second Moments -/

/-- The AVGrad first-moment exponential moving average $m_t$, initialized at $m_0 = 0$ and
  updated by $m_{t+1} = \beta_1 m_t + (1 - \beta_1) g_{t+1}$. -/
def avgradM (β₁ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β₁ * avgradM β₁ g t + (1 - β₁) * g (t + 1)
@[simp, grind =] theorem avgradM_zero (β₁ : ℝ) (g : ℕ → ℝ) : avgradM β₁ g 0 = 0 := rfl
@[simp, grind =] theorem avgradM_succ (β₁ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    avgradM β₁ g (t + 1) = β₁ * avgradM β₁ g t + (1 - β₁) * g (t + 1) := rfl
/-- The AVGrad second-moment exponential moving average $\bar{v}_t$, initialized at $\bar{v}_0 =
  0$ and updated by $\bar{v}_{t+1} = \beta_2 \bar{v}_t + (1 - \beta_2) g_{t+1}^2$. -/
def avgradBarV (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β₂ * avgradBarV β₂ g t + (1 - β₂) * (g (t + 1)) ^ 2
@[simp, grind =] theorem avgradBarV_zero (β₂ : ℝ) (g : ℕ → ℝ) : avgradBarV β₂ g 0 = 0 := rfl
@[simp, grind =] theorem avgradBarV_succ (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    avgradBarV β₂ g (t + 1) = β₂ * avgradBarV β₂ g t + (1 - β₂) * (g (t + 1)) ^ 2 := rfl
/-- The AVGrad running time-average second moment $\tilde{v}_t$, initialized at $\tilde{v}_0 = 0$
  and updated by $\tilde{v}_{t+1} = \frac{1}{t+1}(\bar{v}_{t+1} + t \tilde{v}_t)$. -/
noncomputable def avgradTildeV (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (avgradBarV β₂ g (t + 1) + (t : ℝ) * avgradTildeV β₂ g t) / ((t : ℝ) + 1)
@[simp, grind =] theorem avgradTildeV_zero (β₂ : ℝ) (g : ℕ → ℝ) : avgradTildeV β₂ g 0 = 0 := rfl
@[simp, grind =] theorem avgradTildeV_succ (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    avgradTildeV β₂ g (t + 1) =
      (avgradBarV β₂ g (t + 1) + (t : ℝ) * avgradTildeV β₂ g t) / ((t : ℝ) + 1) := rfl
/-- For $0 \le \beta_2 \le 1$, the second-moment EMA $\bar{v}_t$ is nonnegative at every step. -/
theorem avgradBarV_nonneg {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (g : ℕ → ℝ) (t : ℕ) :
    0 ≤ avgradBarV β₂ g t := by
  induction t with
  | zero => simp
  | succ t ih => rw [avgradBarV_succ]; have : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₁; positivity
/-- For $0 \le \beta_2 \le 1$, the running time-average second moment $\tilde{v}_t$ is
  nonnegative at every step. -/
theorem avgradTildeV_nonneg {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (g : ℕ → ℝ) (t : ℕ) :
    0 ≤ avgradTildeV β₂ g t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [avgradTildeV_succ]; have := avgradBarV_nonneg hβ₀ hβ₁ g (t + 1); positivity
/-- One-step cumulative recurrence $(t + 1)\tilde{v}_{t+1} = t \tilde{v}_t + \bar{v}_{t+1}$. -/
theorem mul_avgradTildeV_succ (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ((t + 1 : ℕ) : ℝ) * avgradTildeV β₂ g (t + 1) =
      (t : ℝ) * avgradTildeV β₂ g t + avgradBarV β₂ g (t + 1) := by
  rw [avgradTildeV_succ, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity : (t : ℝ) + 1 ≠ 0), add_comm]
/-- Closed-form identity $t \tilde{v}_t = \sum_{j=1}^t \bar{v}_j$. -/
theorem mul_avgradTildeV_eq_sum (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    (t : ℝ) * avgradTildeV β₂ g t = ∑ j ∈ Finset.Icc 1 t, avgradBarV β₂ g j := by
  induction t with
  | zero => simp
  | succ t ih => rw [mul_avgradTildeV_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos t)]
/-- For $t \ge 1$, $\tilde{v}_t = \frac{1}{t}\sum_{j=1}^t \bar{v}_j$ is the running average of
  past $\bar{v}_j$. -/
theorem avgradTildeV_eq_sum_div (β₂ : ℝ) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    avgradTildeV β₂ g t = (∑ j ∈ Finset.Icc 1 t, avgradBarV β₂ g j) / (t : ℝ) := by
  rw [← mul_avgradTildeV_eq_sum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
/-- For $0 \le \beta_2 \le 1$, the cumulative second moment $t \tilde{v}_t$ is non-decreasing. -/
theorem mul_avgradTildeV_le_succ {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (g : ℕ → ℝ) (t : ℕ) :
    (t : ℝ) * avgradTildeV β₂ g t ≤ ((t + 1 : ℕ) : ℝ) * avgradTildeV β₂ g (t + 1) := by
  rw [mul_avgradTildeV_succ]; linarith [avgradBarV_nonneg hβ₀ hβ₁ g (t + 1)]
/-- For $0 \le \beta_2 \le 1$, the sequence $t \mapsto t \tilde{v}_t$ is monotone on
  $\mathbb{N}$. -/
theorem mul_avgradTildeV_mono {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (g : ℕ → ℝ) :
    Monotone (fun t : ℕ => (t : ℝ) * avgradTildeV β₂ g t) :=
  monotone_nat_of_le_succ (mul_avgradTildeV_le_succ hβ₀ hβ₁ g)

/-! ### Interpolated Adam-AVGrad Second Moment and Effective Learning Rates -/

/-- The interpolated Adam-AVGrad second moment $v_t = \rho_t \bar{v}_t + (1 -
  \rho_t)\tilde{v}_t$. -/
noncomputable def interpSecondMoment (β₂ : ℝ) (g ρ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ρ t * avgradBarV β₂ g t + (1 - ρ t) * avgradTildeV β₂ g t
theorem interpSecondMoment_def (β₂ : ℝ) (g ρ : ℕ → ℝ) (t : ℕ) :
    interpSecondMoment β₂ g ρ t = ρ t * avgradBarV β₂ g t + (1 - ρ t) * avgradTildeV β₂ g t := rfl
@[simp, grind =]
theorem interpSecondMoment_zero (β₂ : ℝ) (g ρ : ℕ → ℝ) : interpSecondMoment β₂ g ρ 0 = 0 := by
  simp [interpSecondMoment]
@[simp, grind =] theorem interpSecondMoment_const_zero (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    interpSecondMoment β₂ g (fun _ => 0) t = avgradTildeV β₂ g t := by simp [interpSecondMoment]
@[simp, grind =] theorem interpSecondMoment_const_one (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    interpSecondMoment β₂ g (fun _ => 1) t = avgradBarV β₂ g t := by simp [interpSecondMoment]
/-- When $0 \le \beta_2 \le 1$ and $0 \le \rho_t \le 1$, the interpolated second moment $v_t$ is
  nonnegative. -/
theorem interpSecondMoment_nonneg {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1)
    (g ρ : ℕ → ℝ) {t : ℕ} (hρ₀ : 0 ≤ ρ t) (hρ₁ : ρ t ≤ 1) : 0 ≤ interpSecondMoment β₂ g ρ t := by
  rw [interpSecondMoment_def]; have : 0 ≤ 1 - ρ t := sub_nonneg.mpr hρ₁
  have := avgradBarV_nonneg hβ₀ hβ₁ g t; have := avgradTildeV_nonneg hβ₀ hβ₁ g t
  positivity
/-- Effective learning rate $\frac{\alpha}{\sqrt{v} + \epsilon}$ with constant step size $\alpha$
  and additive denominator stabilization $\epsilon$. -/
noncomputable def effectiveLRConst (α ε v : ℝ) : ℝ := α / (Real.sqrt v + ε)
theorem effectiveLRConst_def (α ε v : ℝ) : effectiveLRConst α ε v = α / (Real.sqrt v + ε) := rfl
/-- Effective learning rate $\frac{\alpha / \sqrt{t}}{\sqrt{\epsilon / t + v}}$ under the
  decaying schedule $\alpha_t = \alpha / \sqrt{t}$ and $\epsilon_t = \epsilon / t$. -/
noncomputable def effectiveLRDecay (α ε : ℝ) (t : ℕ) (v : ℝ) : ℝ :=
  (α / Real.sqrt (t : ℝ)) / Real.sqrt (ε / (t : ℝ) + v)
theorem effectiveLRDecay_def (α ε : ℝ) (t : ℕ) (v : ℝ) :
    effectiveLRDecay α ε t v = (α / Real.sqrt (t : ℝ)) / Real.sqrt (ε / (t : ℝ) + v) := rfl
/-- Equivalence of the $1/\sqrt{t}$-decaying effective learning rate with the cumulative-sum
  form: for $t \ge 1$, $\frac{\alpha / \sqrt{t}}{\sqrt{\epsilon / t + v}} =
  \frac{\alpha}{\sqrt{\epsilon + t v}}$. -/
theorem effectiveLRDecay_eq {α ε : ℝ} {t : ℕ} {v : ℝ} (ht : 1 ≤ t) :
    effectiveLRDecay α ε t v = α / Real.sqrt (ε + (t : ℝ) * v) := by
  rw [effectiveLRDecay_def, div_div]; have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.sqrt_mul (le_of_lt ht_pos)]
  congr 2; rw [mul_add, mul_div_cancel₀ ε (ne_of_gt ht_pos)]
/-- For $\alpha > 0$ and $\epsilon > 0$, `effectiveLRConst α ε` is strictly decreasing on $[0,
  \infty)$. -/
theorem effectiveLRConst_lt_effectiveLRConst {α ε v₁ v₂ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hv₁ : 0 ≤ v₁) (hv : v₁ < v₂) :
    effectiveLRConst α ε v₂ < effectiveLRConst α ε v₁ := by
  rw [effectiveLRConst_def, effectiveLRConst_def]
  have hsqrt : Real.sqrt v₁ < Real.sqrt v₂ := Real.sqrt_lt_sqrt hv₁ hv
  exact div_lt_div_of_pos_left hα (by positivity) (by linarith)
/-- For $\alpha \ge 0$ and $\epsilon > 0$, `effectiveLRConst α ε` is antitone on $[0, \infty)$. -/
theorem effectiveLRConst_le_effectiveLRConst {α ε v₁ v₂ : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hv : v₁ ≤ v₂) :
    effectiveLRConst α ε v₂ ≤ effectiveLRConst α ε v₁ := by
  rw [effectiveLRConst_def, effectiveLRConst_def]
  have hsqrt : Real.sqrt v₁ ≤ Real.sqrt v₂ := Real.sqrt_le_sqrt hv
  exact div_le_div_of_nonneg_left hα (by positivity) (by linarith)
/-- For $\alpha > 0$, $\epsilon > 0$, $t_1, t_2 \ge 1$, and $v_2 \ge 0$, if $t_2 v_2 < t_1 v_1$,
  then `effectiveLRDecay α ε t₁ v₁ < effectiveLRDecay α ε t₂ v₂`. -/
theorem effectiveLRDecay_lt_effectiveLRDecay {α ε : ℝ} {t₁ t₂ : ℕ} {v₁ v₂ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hv₂ : 0 ≤ v₂) (h : (t₂ : ℝ) * v₂ < (t₁ : ℝ) * v₁) :
    effectiveLRDecay α ε t₁ v₁ < effectiveLRDecay α ε t₂ v₂ := by
  rw [effectiveLRDecay_eq ht₁, effectiveLRDecay_eq ht₂]
  have hsqrt : Real.sqrt (ε + (t₂ : ℝ) * v₂) < Real.sqrt (ε + (t₁ : ℝ) * v₁) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left hα (Real.sqrt_pos.mpr (by positivity)) hsqrt
/-- For $\alpha \ge 0$, $\epsilon > 0$, $t_1, t_2 \ge 1$, and $v_1 \ge 0$, if $t_1 v_1 \le t_2
  v_2$, then `effectiveLRDecay α ε t₂ v₂ ≤ effectiveLRDecay α ε t₁ v₁`. -/
theorem effectiveLRDecay_le_effectiveLRDecay {α ε : ℝ} {t₁ t₂ : ℕ} {v₁ v₂ : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hv₁ : 0 ≤ v₁) (h : (t₁ : ℝ) * v₁ ≤ (t₂ : ℝ) * v₂) :
    effectiveLRDecay α ε t₂ v₂ ≤ effectiveLRDecay α ε t₁ v₁ := by
  rw [effectiveLRDecay_eq ht₁, effectiveLRDecay_eq ht₂]
  have hsqrt : Real.sqrt (ε + (t₁ : ℝ) * v₁) ≤ Real.sqrt (ε + (t₂ : ℝ) * v₂) :=
    Real.sqrt_le_sqrt (by linarith)
  exact div_le_div_of_nonneg_left hα (Real.sqrt_pos.mpr (by positivity)) hsqrt

/-! ### Exact Difference Identities for the Cumulative Interpolated Second Moment -/

/-- Exact expansion $(t + 1) v_{t+1} = (1 + t \rho_{t+1})\bar{v}_{t+1} + (1 - \rho_{t+1}) t
  \tilde{v}_t$. -/
theorem mul_interpSecondMoment_succ (β₂ : ℝ) (g ρ : ℕ → ℝ) (t : ℕ) :
    ((t + 1 : ℕ) : ℝ) * interpSecondMoment β₂ g ρ (t + 1) =
      (1 + (t : ℝ) * ρ (t + 1)) * avgradBarV β₂ g (t + 1) +
        (1 - ρ (t + 1)) * ((t : ℝ) * avgradTildeV β₂ g t) := by
  have htilde := mul_avgradTildeV_succ β₂ g t
  calc
    ((t + 1 : ℕ) : ℝ) * interpSecondMoment β₂ g ρ (t + 1)
      = ((t + 1 : ℕ) : ℝ) * ρ (t + 1) * avgradBarV β₂ g (t + 1) +
          (1 - ρ (t + 1)) * (((t + 1 : ℕ) : ℝ) * avgradTildeV β₂ g (t + 1)) := by
        rw [interpSecondMoment_def]; ring
    _ = (1 + (t : ℝ) * ρ (t + 1)) * avgradBarV β₂ g (t + 1) +
          (1 - ρ (t + 1)) * ((t : ℝ) * avgradTildeV β₂ g t) := by
        rw [htilde, Nat.cast_add, Nat.cast_one]; ring
/-- Exact algebraic difference identity for the cumulative interpolated second moment: $(t + 1)
  v_{t+1} - t v_t = (1 + t \rho_{t+1})\bar{v}_{t+1} - t \rho_t \bar{v}_t + (\rho_t - \rho_{t+1})
  t \tilde{v}_t$. -/
theorem mul_interpSecondMoment_sub (β₂ : ℝ) (g ρ : ℕ → ℝ) (t : ℕ) :
    ((t + 1 : ℕ) : ℝ) * interpSecondMoment β₂ g ρ (t + 1) - (t : ℝ) * interpSecondMoment β₂ g ρ t =
      (1 + (t : ℝ) * ρ (t + 1)) * avgradBarV β₂ g (t + 1) - (t : ℝ) * ρ t * avgradBarV β₂ g t +
        (ρ t - ρ (t + 1)) * ((t : ℝ) * avgradTildeV β₂ g t) := by
  rw [mul_interpSecondMoment_succ, interpSecondMoment_def]; ring
/-- Expanded difference identity substituting $\bar{v}_{t+1} = \beta_2 \bar{v}_t + (1 - \beta_2)
  g_{t+1}^2$ into $(t + 1) v_{t+1} - t v_t$. -/
theorem mul_interpSecondMoment_sub_expanded (β₂ : ℝ) (g ρ : ℕ → ℝ) (t : ℕ) :
    ((t + 1 : ℕ) : ℝ) * interpSecondMoment β₂ g ρ (t + 1) - (t : ℝ) * interpSecondMoment β₂ g ρ t =
      ((1 + (t : ℝ) * ρ (t + 1)) * β₂ - (t : ℝ) * ρ t) * avgradBarV β₂ g t +
        (1 + (t : ℝ) * ρ (t + 1)) * (1 - β₂) * (g (t + 1)) ^ 2 +
        (ρ t - ρ (t + 1)) * ((t : ℝ) * avgradTildeV β₂ g t) := by
  rw [mul_interpSecondMoment_sub, avgradBarV_succ]; ring

/-! ### Proposition 1: Algebraic Characterization, Counterexample, and Sharp Repair -/

/-- Harmonic interpolation threshold $\frac{1}{t(1-\beta_2)+1}$ for the second-moment weight
  $\rho_t$. -/
noncomputable def propAvgradBound (β₂ : ℝ) (t : ℕ) : ℝ := 1 / ((t : ℝ) * (1 - β₂) + 1)
theorem propAvgradBound_def (β₂ : ℝ) (t : ℕ) :
    propAvgradBound β₂ t = 1 / ((t : ℝ) * (1 - β₂) + 1) := rfl
/-- For $\beta_2 \le 1$, `propAvgradBound β₂ t` is strictly positive. -/
theorem propAvgradBound_pos {β₂ : ℝ} (hβ₁ : β₂ ≤ 1) (t : ℕ) : 0 < propAvgradBound β₂ t := by
  rw [propAvgradBound_def]; have : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₁; positivity
/-- For $\beta_2 \le 1$, `propAvgradBound β₂ t ≤ 1`. -/
theorem propAvgradBound_le_one {β₂ : ℝ} (hβ₁ : β₂ ≤ 1) (t : ℕ) : propAvgradBound β₂ t ≤ 1 := by
  rw [propAvgradBound_def]
  have h1 : 0 ≤ (t : ℝ) * (1 - β₂) := mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hβ₁)
  exact div_le_one_of_le₀ (by linarith) (by linarith)
/-- For $\beta_2 \le 1$, `propAvgradBound β₂` is antitone in $t$. -/
theorem propAvgradBound_anti {β₂ : ℝ} (hβ₁ : β₂ ≤ 1) : Antitone (propAvgradBound β₂) := by
  intro t₁ t₂ hle
  rw [propAvgradBound_def, propAvgradBound_def]; have h1 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₁
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle : (t₁ : ℝ) ≤ (t₂ : ℝ)) h1
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
/-- Exact algebraic equivalences characterizing $\rho \le \frac{1}{t(1-\beta_2)+1}$ for $\beta_2
  \le 1$ and $t \ge 1$: $\rho \le \frac{1}{t(1-\beta_2)+1} \iff t \rho \le t \rho \beta_2 + (1 -
  \rho) \iff \rho \le \rho \beta_2 + \frac{1 - \rho}{t}$. -/
theorem le_propAvgradBound_iff {β₂ ρ : ℝ} {t : ℕ} (hβ₁ : β₂ ≤ 1) (ht : 1 ≤ t) :
    (ρ ≤ propAvgradBound β₂ t ↔ (t : ℝ) * ρ ≤ (t : ℝ) * ρ * β₂ + (1 - ρ)) ∧
      (ρ ≤ propAvgradBound β₂ t ↔ ρ ≤ ρ * β₂ + (1 - ρ) / (t : ℝ)) := by
  have h1 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₁
  have hden : 0 < (t : ℝ) * (1 - β₂) + 1 := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_first : ρ ≤ propAvgradBound β₂ t ↔ (t : ℝ) * ρ ≤ (t : ℝ) * ρ * β₂ + (1 - ρ) := by
    rw [propAvgradBound_def, le_div_iff₀ hden]; constructor <;> intro h <;> nlinarith
  refine ⟨h_first, ?_⟩
  rw [h_first]
  constructor
  · intro h
    have h' := div_le_div_of_nonneg_right h (le_of_lt ht_pos)
    have h1' : (t : ℝ) * ρ / (t : ℝ) = ρ := mul_div_cancel_left₀ ρ (ne_of_gt ht_pos)
    have h2' : ((t : ℝ) * ρ * β₂ + (1 - ρ)) / (t : ℝ) = ρ * β₂ + (1 - ρ) / (t : ℝ) := by
      rw [add_div, mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt ht_pos)]
    linarith
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (le_of_lt ht_pos)
    have hcancel : (t : ℝ) * ((1 - ρ) / (t : ℝ)) = 1 - ρ :=
      mul_div_cancel₀ (1 - ρ) (ne_of_gt ht_pos)
    linarith
/-- Concrete gradient sequence $g_1 = 0, g_2 = 1, g_3 = 0$ used in the counterexample. -/
private def counterexampleGrad : ℕ → ℝ
  | 2 => 1
  | _ => 0
/-- Concrete counterexample showing that under $\rho_t \le \frac{1}{t(1-\beta_2)+1}$ (with
  $\beta_2 = 1/10 \in (0, 1)$, $\rho_t = \frac{1}{t(1-\beta_2)+1}$, and $g = (0, 1, 0, \dots)$),
  both $v_3 = 981/3700 < 171/280 = v_2$ and $3 v_3 = 2943/3700 < 171/140 = 2 v_2$, so both
  `effectiveLRConst` and `effectiveLRDecay` strictly increase from $t = 2$ to $t = 3$. -/
theorem exists_propAvgrad_effectiveLR_increase_counterexample : ∃ (β₂ : ℝ) (g ρ : ℕ → ℝ),
      0 < β₂ ∧ β₂ < 1 ∧ (∀ t, 0 < ρ t ∧ ρ t ≤ propAvgradBound β₂ t) ∧ Antitone ρ ∧
      interpSecondMoment β₂ g ρ 2 = 171 / 280 ∧ interpSecondMoment β₂ g ρ 3 = 981 / 3700 ∧
      interpSecondMoment β₂ g ρ 3 < interpSecondMoment β₂ g ρ 2 ∧
      (3 : ℝ) * interpSecondMoment β₂ g ρ 3 < (2 : ℝ) * interpSecondMoment β₂ g ρ 2 ∧
      (∀ α ε : ℝ, 0 < α → 0 < ε → effectiveLRConst α ε (interpSecondMoment β₂ g ρ 2) <
          effectiveLRConst α ε (interpSecondMoment β₂ g ρ 3) ∧
        effectiveLRDecay α ε 2 (interpSecondMoment β₂ g ρ 2) <
          effectiveLRDecay α ε 3 (interpSecondMoment β₂ g ρ 3)) := by
  refine ⟨1 / 10, counterexampleGrad, propAvgradBound (1 / 10), by norm_num, by norm_num,
    fun t => ⟨propAvgradBound_pos (by norm_num) t, le_rfl⟩, propAvgradBound_anti (by norm_num),
    ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [interpSecondMoment, avgradTildeV, avgradBarV, counterexampleGrad, propAvgradBound]
  · norm_num [interpSecondMoment, avgradTildeV, avgradBarV, counterexampleGrad, propAvgradBound]
  · norm_num [interpSecondMoment, avgradTildeV, avgradBarV, counterexampleGrad, propAvgradBound]
  · norm_num [interpSecondMoment, avgradTildeV, avgradBarV, counterexampleGrad, propAvgradBound]
  · intro α ε hα hε
    have hv₂ : interpSecondMoment (1 / 10) counterexampleGrad (propAvgradBound (1 / 10)) 2 =
        171 / 280 := by
      norm_num [interpSecondMoment, avgradTildeV, avgradBarV, counterexampleGrad, propAvgradBound]
    have hv₃ : interpSecondMoment (1 / 10) counterexampleGrad (propAvgradBound (1 / 10)) 3 =
        981 / 3700 := by
      norm_num [interpSecondMoment, avgradTildeV, avgradBarV, counterexampleGrad, propAvgradBound]
    rw [hv₂, hv₃]; exact ⟨effectiveLRConst_lt_effectiveLRConst hα hε (by norm_num) (by norm_num),
      effectiveLRDecay_lt_effectiveLRDecay hα hε (by decide) (by decide)
        (by norm_num) (by norm_num)⟩
/-- Sharp repaired sufficient condition for non-decreasing cumulative interpolated second moment:
  if $0 \le \beta_2 \le 1$, $\rho_{t+1} \le \rho_t$, $0 \le 1 + t \rho_{t+1}$, and $t \rho_t \le
  (1 + t \rho_{t+1})\beta_2$, then $t v_t \le (t + 1) v_{t+1}$ for every gradient sequence $g :
  \mathbb{N} \to \mathbb{R}$. -/
theorem mul_interpSecondMoment_mono_of_le {β₂ : ℝ} {ρ : ℕ → ℝ} {t : ℕ}
    (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (hρ_anti : ρ (t + 1) ≤ ρ t)
    (hρ_pos : 0 ≤ 1 + (t : ℝ) * ρ (t + 1))
    (hρ_bound : (t : ℝ) * ρ t ≤ (1 + (t : ℝ) * ρ (t + 1)) * β₂) (g : ℕ → ℝ) :
    (t : ℝ) * interpSecondMoment β₂ g ρ t ≤
      ((t + 1 : ℕ) : ℝ) * interpSecondMoment β₂ g ρ (t + 1) := by
  have hdiff := mul_interpSecondMoment_sub_expanded β₂ g ρ t
  have h1 := mul_nonneg (sub_nonneg.mpr hρ_bound) (avgradBarV_nonneg hβ₀ hβ₁ g t)
  have h2 : 0 ≤ (1 + (t : ℝ) * ρ (t + 1)) * (1 - β₂) * (g (t + 1)) ^ 2 := by
    have : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₁; positivity
  have h3 := mul_nonneg (sub_nonneg.mpr hρ_anti)
    (mul_nonneg (Nat.cast_nonneg t) (avgradTildeV_nonneg hβ₀ hβ₁ g t))
  linarith
/-- Under the repaired sufficient condition $t \rho_t \le (1 + t \rho_{t+1})\beta_2$ with $0 \le
  \rho_{t+1} \le \rho_t \le 1$, `effectiveLRDecay` is non-increasing from $t \ge 1$ to $t + 1$. -/
theorem effectiveLRDecay_anti_of_le {α ε β₂ : ℝ} {ρ : ℕ → ℝ} {t : ℕ}
    (hα : 0 ≤ α) (hε : 0 < ε) (ht : 1 ≤ t) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1)
    (hρt₀ : 0 ≤ ρ t) (hρt₁ : ρ t ≤ 1) (hρs₀ : 0 ≤ ρ (t + 1))
    (hρ_anti : ρ (t + 1) ≤ ρ t)
    (hρ_bound : (t : ℝ) * ρ t ≤ (1 + (t : ℝ) * ρ (t + 1)) * β₂) (g : ℕ → ℝ) :
    effectiveLRDecay α ε (t + 1) (interpSecondMoment β₂ g ρ (t + 1)) ≤
      effectiveLRDecay α ε t (interpSecondMoment β₂ g ρ t) :=
  effectiveLRDecay_le_effectiveLRDecay hα hε ht (by omega)
    (interpSecondMoment_nonneg hβ₀ hβ₁ g ρ hρt₀ hρt₁)
    (mul_interpSecondMoment_mono_of_le hβ₀ hβ₁ hρ_anti (by positivity) hρ_bound g)
/-- For the harmonic interpolation schedule $\rho_t = \rho / t$ with $0 \le \rho \le \beta_2 \le
  1$, the cumulative interpolated second moment $t v_t$ is non-decreasing at every step $t \ge
  1$. -/
theorem mul_interpSecondMoment_mono_of_div_t {β₂ ρ : ℝ} {t : ℕ}
    (hρ₀ : 0 ≤ ρ) (hρβ : ρ ≤ β₂) (hβ₁ : β₂ ≤ 1) (ht : 1 ≤ t) (g : ℕ → ℝ) :
    (t : ℝ) * interpSecondMoment β₂ g (fun k => ρ / (k : ℝ)) t ≤
      ((t + 1 : ℕ) : ℝ) * interpSecondMoment β₂ g (fun k => ρ / (k : ℝ)) (t + 1) := by
  have hβ₀ : 0 ≤ β₂ := le_trans hρ₀ hρβ
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_anti := div_le_div_of_nonneg_left hρ₀ ht_pos (Nat.cast_le.mpr (Nat.le_succ t))
  have hρ_bound : (t : ℝ) * (ρ / (t : ℝ)) ≤ (1 + (t : ℝ) * (ρ / ((t + 1 : ℕ) : ℝ))) * β₂ := by
    have hcancel : (t : ℝ) * (ρ / (t : ℝ)) = ρ := mul_div_cancel₀ ρ (ne_of_gt ht_pos)
    have hnonneg : 0 ≤ (t : ℝ) * (ρ / ((t + 1 : ℕ) : ℝ)) * β₂ := by positivity
    nlinarith
  exact mul_interpSecondMoment_mono_of_le hβ₀ hβ₁ hρ_anti (by positivity) hρ_bound g
/-- For the harmonic interpolation schedule $\rho_t = \rho / t$ with $0 \le \rho \le \beta_2 \le
  1$, `effectiveLRDecay` is non-increasing at every step $t \ge 1$. -/
theorem effectiveLRDecay_anti_of_div_t {α ε β₂ ρ : ℝ} {t : ℕ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρβ : ρ ≤ β₂) (hβ₁ : β₂ ≤ 1)
    (ht : 1 ≤ t) (g : ℕ → ℝ) :
    effectiveLRDecay α ε (t + 1) (interpSecondMoment β₂ g (fun k => ρ / (k : ℝ)) (t + 1)) ≤
      effectiveLRDecay α ε t (interpSecondMoment β₂ g (fun k => ρ / (k : ℝ)) t) := by
  have hβ₀ : 0 ≤ β₂ := le_trans hρ₀ hρβ; have ht_ge : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hρt₁ := div_le_one_of_le₀ (le_trans (le_trans hρβ hβ₁) ht_ge) (by positivity)
  exact effectiveLRDecay_le_effectiveLRDecay hα hε ht (by omega)
    (interpSecondMoment_nonneg hβ₀ hβ₁ g (fun k => ρ / (k : ℝ)) (by positivity) hρt₁)
    (mul_interpSecondMoment_mono_of_div_t hρ₀ hρβ hβ₁ ht g)

/-! ### Young's Inequality and Adaptive Second-Moment Sum Lemmas -/

/-- Weighted Young inequality: for $\lambda > 0$ and $x, y \in \mathbb{R}$, $x y \le
  \frac{\lambda x^2}{2} + \frac{y^2}{2\lambda}$. -/
theorem mul_le_half_mul_sq_add_div {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    x * y ≤ lam * x ^ 2 / 2 + y ^ 2 / (2 * lam) := by
  have hdiff : lam * x ^ 2 / 2 + y ^ 2 / (2 * lam) - x * y = (lam * x - y) ^ 2 / (2 * lam) := by
    field_simp; ring
  linarith [div_nonneg (sq_nonneg (lam * x - y)) (by positivity : (0 : ℝ) ≤ 2 * lam)]
/-- Absolute-value form of the weighted Young inequality: for $\lambda > 0$ and $x, y \in
  \mathbb{R}$, $|x y| \le \frac{\lambda x^2}{2} + \frac{y^2}{2\lambda}$. -/
theorem abs_mul_le_half_mul_sq_add_div {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    |x * y| ≤ lam * x ^ 2 / 2 + y ^ 2 / (2 * lam) := by
  have h := mul_le_half_mul_sq_add_div hlam |x| |y|
  rwa [← abs_mul, sq_abs, sq_abs] at h
/-- Unnormalized exponential moving average sum $\mathrm{emaSum}(\beta, a, t) = \sum_{j=1}^t
  \beta^{t-j} a_j$. -/
def emaSum (β : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * a j
theorem emaSum_def (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    emaSum β a t = ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * a j := rfl
@[simp, grind =] theorem emaSum_zero (β : ℝ) (a : ℕ → ℝ) : emaSum β a 0 = 0 := by simp [emaSum]
/-- One-step linear recurrence $\mathrm{emaSum}(\beta, a, t + 1) = \beta \cdot
  \mathrm{emaSum}(\beta, a, t) + a_{t+1}$. -/
theorem emaSum_succ (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    emaSum β a (t + 1) = β * emaSum β a t + a (t + 1) := by
  rw [emaSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero, one_mul,
    emaSum_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ']; ring
/-- The normalized second-moment EMA $\bar{v}_t$ equals $(1 - \beta_2)$ times `emaSum` applied to
  $g_j^2$. -/
theorem avgradBarV_eq_mul_emaSum (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    avgradBarV β₂ g t = (1 - β₂) * emaSum β₂ (fun j => (g j) ^ 2) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [avgradBarV_succ, ih, emaSum_succ]; ring
/-- Cumulative exponential moving average sum $\mathrm{cumEmaSum}(\beta, a, t) = \sum_{\tau=1}^t
  \sum_{j=1}^\tau \beta^{\tau-j} a_j$. -/
def cumEmaSum (β : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ := ∑ τ ∈ Finset.Icc 1 t, emaSum β a τ
theorem cumEmaSum_def (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    cumEmaSum β a t = ∑ τ ∈ Finset.Icc 1 t, emaSum β a τ := rfl
@[simp, grind =]
theorem cumEmaSum_zero (β : ℝ) (a : ℕ → ℝ) : cumEmaSum β a 0 = 0 := by simp [cumEmaSum]
/-- One-step additive recurrence for `cumEmaSum`. -/
theorem cumEmaSum_succ (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    cumEmaSum β a (t + 1) = cumEmaSum β a t + emaSum β a (t + 1) := by
  rw [cumEmaSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos t), ← cumEmaSum_def]
/-- The cumulative AVGrad second moment $t \tilde{v}_t$ equals $(1 - \beta_2)$ times `cumEmaSum`
  applied to $g_j^2$. -/
theorem mul_avgradTildeV_eq_mul_cumEmaSum (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    (t : ℝ) * avgradTildeV β₂ g t = (1 - β₂) * cumEmaSum β₂ (fun j => (g j) ^ 2) t := by
  rw [mul_avgradTildeV_eq_sum, cumEmaSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => avgradBarV_eq_mul_emaSum β₂ g j
/-- Exact telescoping identity $(1 - \beta)\,\mathrm{cumEmaSum}(\beta, a, T) +
  \beta\,\mathrm{emaSum}(\beta, a, T) = \sum_{\tau=1}^T a_\tau$. -/
theorem mul_cumEmaSum_add_mul_emaSum (β : ℝ) (a : ℕ → ℝ) (T : ℕ) :
    (1 - β) * cumEmaSum β a T + β * emaSum β a T = ∑ τ ∈ Finset.Icc 1 T, a τ := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [cumEmaSum_succ, Finset.sum_Icc_succ_top (Nat.succ_pos T), ← ih]
    linarith [emaSum_succ β a T]
/-- Nonnegativity of `emaSum` for $\beta \ge 0$ and nonnegative terms $a_j \ge 0$. -/
theorem emaSum_nonneg {β : ℝ} {a : ℕ → ℝ} (hβ : 0 ≤ β) (ha : ∀ j, 0 ≤ a j) (t : ℕ) :
    0 ≤ emaSum β a t := Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hβ _) (ha j)
/-- Nonnegativity of `cumEmaSum` for $\beta \ge 0$ and nonnegative terms $a_j \ge 0$. -/
theorem cumEmaSum_nonneg {β : ℝ} {a : ℕ → ℝ} (hβ : 0 ≤ β) (ha : ∀ j, 0 ≤ a j) (t : ℕ) :
    0 ≤ cumEmaSum β a t := Finset.sum_nonneg fun τ _ => emaSum_nonneg hβ ha τ
/-- Monotonicity of `cumEmaSum` in $t$ for $\beta \ge 0$ and nonnegative terms $a_j \ge 0$. -/
theorem cumEmaSum_mono {β : ℝ} {a : ℕ → ℝ} (hβ : 0 ≤ β) (ha : ∀ j, 0 ≤ a j) :
    Monotone (cumEmaSum β a) :=
  monotone_nat_of_le_succ fun t => by rw [cumEmaSum_succ]; linarith [emaSum_nonneg hβ ha (t + 1)]
/-- For $0 \le \beta < 1$ and $a_j \ge 0$, $\mathrm{cumEmaSum}(\beta, a, T) \le \frac{1}{1 -
  \beta} \sum_{\tau=1}^T a_\tau$. -/
theorem cumEmaSum_le_div_one_sub {β : ℝ} {a : ℕ → ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (ha : ∀ j, 0 ≤ a j) (T : ℕ) :
    cumEmaSum β a T ≤ (1 / (1 - β)) * ∑ τ ∈ Finset.Icc 1 T, a τ := by
  rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hβ₁), mul_comm]
  linarith [mul_cumEmaSum_add_mul_emaSum β a T, mul_nonneg hβ₀ (emaSum_nonneg hβ₀ ha T)]
/-- The interpolated adaptive normalization sequence $b_t = \rho \sum_{j=1}^t \beta_2^{t-j} a_j +
  (1 - \rho) \sum_{\tau=1}^t \sum_{j=1}^\tau \beta_2^{\tau-j} a_j$. -/
def interpNormSeq (ρ β₂ : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ρ * emaSum β₂ a t + (1 - ρ) * cumEmaSum β₂ a t
theorem interpNormSeq_def (ρ β₂ : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    interpNormSeq ρ β₂ a t = ρ * emaSum β₂ a t + (1 - ρ) * cumEmaSum β₂ a t := rfl
@[simp, grind =]
theorem interpNormSeq_zero (ρ β₂ : ℝ) (a : ℕ → ℝ) : interpNormSeq ρ β₂ a 0 = 0 := by
  simp [interpNormSeq]
@[simp, grind =] theorem interpNormSeq_zero_left (β₂ : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    interpNormSeq 0 β₂ a t = cumEmaSum β₂ a t := by simp [interpNormSeq]
/-- Nonnegativity of `interpNormSeq` for $0 \le \rho \le 1$, $\beta_2 \ge 0$, and $a_j \ge 0$. -/
theorem interpNormSeq_nonneg {ρ β₂ : ℝ} {a : ℕ → ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hβ : 0 ≤ β₂) (ha : ∀ j, 0 ≤ a j) (t : ℕ) :
    0 ≤ interpNormSeq ρ β₂ a t := by
  rw [interpNormSeq_def]; have : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have := emaSum_nonneg hβ ha t; have := cumEmaSum_nonneg hβ ha t; positivity
/-- Exact decomposition $\mathrm{interpNormSeq}(\rho, \beta_2, a, t + 1) - a_{t+1} =
  \beta_2\,\mathrm{emaSum}(\beta_2, a, t) + (1 - \rho)\,\mathrm{cumEmaSum}(\beta_2, a, t)$. -/
theorem interpNormSeq_succ_sub (ρ β₂ : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    interpNormSeq ρ β₂ a (t + 1) - a (t + 1) = β₂ * emaSum β₂ a t + (1 - ρ) * cumEmaSum β₂ a t := by
  rw [interpNormSeq_def, cumEmaSum_succ, emaSum_succ]; ring
/-- The positive part of the natural logarithm $[\ln x]_+ = \max(0, \ln x)$. -/
noncomputable def posLog (x : ℝ) : ℝ := max 0 (Real.log x)
theorem posLog_def (x : ℝ) : posLog x = max 0 (Real.log x) := rfl
theorem posLog_nonneg (x : ℝ) : 0 ≤ posLog x := le_max_left 0 (Real.log x)
theorem log_le_posLog (x : ℝ) : Real.log x ≤ posLog x := le_max_right 0 (Real.log x)
@[simp, grind =] theorem posLog_of_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : posLog x = 0 := by
  rw [posLog_def, max_eq_left (Real.log_nonpos hx₀ hx₁)]
private theorem div_le_log_sub_log {a d : ℝ} (hd : 0 < d) (hda : 0 < d - a) :
    a / d ≤ Real.log d - Real.log (d - a) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hda hd)
  rw [Real.log_div (ne_of_gt hda) (ne_of_gt hd)] at hlog
  have hquot : 1 - (d - a) / d = a / d := by rw [sub_div, div_self (ne_of_gt hd)]; ring
  linarith
/-- One-step logarithmic upper bound for the interpolated normalization sequence: for $\epsilon >
  0$, $\beta_2 > 0$, $0 \le \rho \le 1$, and $a_j \ge 0$, $\frac{a_{t+1}}{\epsilon + b_{t+1}} \le
  \ln(\epsilon + b_{t+1}) - \ln(\epsilon + b_t) + \mathrm{posLog}(\rho / \beta_2)$. -/
theorem div_add_interpNormSeq_succ_le {ε ρ β₂ : ℝ} {a : ℕ → ℝ}
    (hε : 0 < ε) (hβ : 0 < β₂) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (ha : ∀ j, 0 ≤ a j) (t : ℕ) :
    a (t + 1) / (ε + interpNormSeq ρ β₂ a (t + 1)) ≤ Real.log (ε + interpNormSeq ρ β₂ a (t + 1)) -
        Real.log (ε + interpNormSeq ρ β₂ a t) + posLog (ρ / β₂) := by
  have hβ₀ : 0 ≤ β₂ := le_of_lt hβ; have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hl := emaSum_nonneg hβ₀ ha t; have hr := cumEmaSum_nonneg hβ₀ ha t
  have hb_succ := interpNormSeq_nonneg hρ₀ hρ₁ hβ₀ ha (t + 1)
  have hb_t := interpNormSeq_nonneg hρ₀ hρ₁ hβ₀ ha t
  have hsub_eq : ε + interpNormSeq ρ β₂ a (t + 1) - a (t + 1) =
      ε + β₂ * emaSum β₂ a t + (1 - ρ) * cumEmaSum β₂ a t := by
    linarith [interpNormSeq_succ_sub ρ β₂ a t]
  have hrem_pos : 0 < ε + interpNormSeq ρ β₂ a (t + 1) - a (t + 1) := by rw [hsub_eq]; positivity
  have hbt_pos : 0 < ε + interpNormSeq ρ β₂ a t := by positivity
  have hstep1 := div_le_log_sub_log (by positivity) hrem_pos
  have hstep2 : Real.log (ε + interpNormSeq ρ β₂ a t) -
      Real.log (ε + interpNormSeq ρ β₂ a (t + 1) - a (t + 1)) ≤ posLog (ρ / β₂) := by
    rcases le_total ρ β₂ with hle | hge
    · have hcmp : ε + interpNormSeq ρ β₂ a t ≤
          ε + interpNormSeq ρ β₂ a (t + 1) - a (t + 1) := by
        rw [interpNormSeq_def, hsub_eq]; nlinarith
      linarith [Real.log_le_log hbt_pos hcmp, posLog_nonneg (ρ / β₂)]
    · have hρ_pos : 0 < ρ := lt_of_lt_of_le hβ hge
      have hcmp : ε + interpNormSeq ρ β₂ a t ≤
          (ρ / β₂) * (ε + interpNormSeq ρ β₂ a (t + 1) - a (t + 1)) := by
        rw [interpNormSeq_def, hsub_eq]
        have hmul_β : (ρ / β₂) * (β₂ * emaSum β₂ a t) = ρ * emaSum β₂ a t := by
          rw [← mul_assoc, div_mul_cancel₀ ρ (ne_of_gt hβ)]
        have hextra := le_mul_of_one_le_left (by positivity : 0 ≤ ε + (1 - ρ) * cumEmaSum β₂ a t)
          ((one_le_div hβ).mpr hge)
        linarith
      have hlog_le := Real.log_le_log hbt_pos hcmp
      rw [Real.log_mul (ne_of_gt (div_pos hρ_pos hβ)) (ne_of_gt hrem_pos)] at hlog_le
      linarith [log_le_posLog (ρ / β₂)]
  linarith
/-- Telescoping logarithmic bound for the interpolated normalization sequence: $\sum_{t=1}^T
  \frac{a_t}{\epsilon + b_t} \le \ln(1 + b_T / \epsilon) + T\,\mathrm{posLog}(\rho / \beta_2)$. -/
theorem sum_div_add_interpNormSeq_le_log_bT {ε ρ β₂ : ℝ} {a : ℕ → ℝ}
    (hε : 0 < ε) (hβ : 0 < β₂) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (ha : ∀ j, 0 ≤ a j) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (ε + interpNormSeq ρ β₂ a t) ≤
      Real.log (1 + interpNormSeq ρ β₂ a T / ε) + (T : ℝ) * posLog (ρ / β₂) := by
  have htele : ∑ t ∈ Finset.Icc 1 T, a t / (ε + interpNormSeq ρ β₂ a t) ≤
      Real.log (ε + interpNormSeq ρ β₂ a T) - Real.log ε + (T : ℝ) * posLog (ρ / β₂) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos T), Nat.cast_add, Nat.cast_one]
      linarith [div_add_interpNormSeq_succ_le hε hβ hρ₀ hρ₁ ha T]
  have hbT := interpNormSeq_nonneg hρ₀ hρ₁ (le_of_lt hβ) ha T
  rw [← div_self (ne_of_gt hε), ← add_div, Real.log_div (by positivity) (ne_of_gt hε)]; linarith
/-- Finite geometric series bound: for $0 \le a < 1$ and $Q \in \mathbb{N}$, $\sum_{q=0}^{Q-1}
  a^q \le \frac{1}{1 - a}$. -/
theorem sum_pow_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q ≤ 1 / (1 - a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha₁)]; linarith [geom_sum_mul_neg a Q, pow_nonneg ha₀ Q]
/-- Geometric series bound over `Finset.Icc 1 t`: for $0 \le \beta < 1$, $\sum_{j=1}^t
  \beta^{t-j} \le \frac{1}{1 - \beta}$. -/
theorem sum_Icc_pow_sub_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) ≤ 1 / (1 - β) := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ₁
  induction t with
  | zero => simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty]; positivity
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero]
    have hfactor : ∑ j ∈ Finset.Icc 1 t, β ^ (t + 1 - j) =
        β * ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ']
    rw [hfactor]; have hmul := mul_le_mul_of_nonneg_left ih hβ₀
    have hid_rhs : β * (1 / (1 - β)) + 1 = 1 / (1 - β) := by field_simp; ring
    linarith
/-- Upper bound on `emaSum`: if $0 \le \beta_2 < 1$ and $a_j \le R^2$ for all $1 \le j \le t$,
  then $\mathrm{emaSum}(\beta_2, a, t) \le \frac{R^2}{1 - \beta_2}$. -/
theorem emaSum_le_div {β₂ R : ℝ} {a : ℕ → ℝ}
    (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (t : ℕ) (ha_le : ∀ j ∈ Finset.Icc 1 t, a j ≤ R ^ 2) :
    emaSum β₂ a t ≤ R ^ 2 / (1 - β₂) := by
  calc
    emaSum β₂ a t ≤ ∑ j ∈ Finset.Icc 1 t, β₂ ^ (t - j) * R ^ 2 :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ha_le j hj) (pow_nonneg hβ₀ _)
    _ = (∑ j ∈ Finset.Icc 1 t, β₂ ^ (t - j)) * R ^ 2 := by rw [← Finset.sum_mul]
    _ ≤ (1 / (1 - β₂)) * R ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_le hβ₀ hβ₁ t) (sq_nonneg R)
    _ = R ^ 2 / (1 - β₂) := by ring
/-- Upper bound on `cumEmaSum`: if $0 \le \beta_2 < 1$ and $a_j \le R^2$ for all $1 \le j \le T$,
  then $\mathrm{cumEmaSum}(\beta_2, a, T) \le \frac{R^2 T}{1 - \beta_2}$. -/
theorem cumEmaSum_le_div {β₂ R : ℝ} {a : ℕ → ℝ}
    (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (T : ℕ) (ha_le : ∀ j ∈ Finset.Icc 1 T, a j ≤ R ^ 2) :
    cumEmaSum β₂ a T ≤ R ^ 2 * (T : ℝ) / (1 - β₂) := by
  calc
    cumEmaSum β₂ a T ≤ ∑ _τ ∈ Finset.Icc 1 T, (R ^ 2 / (1 - β₂)) :=
      Finset.sum_le_sum fun τ hτ => emaSum_le_div hβ₀ hβ₁ τ fun j hj =>
        ha_le j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hτ).2⟩)
    _ = R ^ 2 * (T : ℝ) / (1 - β₂) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
/-- Upper bound on the interpolated normalization sequence $b_T$: if $0 \le \beta_2 < 1$, $0 \le
  \rho \le 1$, and $a_j \le R^2$ for all $1 \le j \le T$, then $b_T \le \frac{R^2 (\rho + (1 -
  \rho) T)}{1 - \beta_2}$. -/
theorem interpNormSeq_le_div {ρ β₂ R : ℝ} {a : ℕ → ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (T : ℕ)
    (ha_le : ∀ j ∈ Finset.Icc 1 T, a j ≤ R ^ 2) :
    interpNormSeq ρ β₂ a T ≤ R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (1 - β₂) := by
  rw [interpNormSeq_def]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (emaSum_le_div hβ₀ hβ₁ T ha_le) hρ₀)
    (mul_le_mul_of_nonneg_left (cumEmaSum_le_div hβ₀ hβ₁ T ha_le) (sub_nonneg.mpr hρ₁))
  linarith [show ρ * (R ^ 2 / (1 - β₂)) + (1 - ρ) * (R ^ 2 * (T : ℝ) / (1 - β₂)) =
    R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (1 - β₂) by ring]
/-- Logarithmic telescoping bound for the interpolated adaptive denominator: for $\epsilon > 0$,
  $0 < \beta_2 < 1$, $0 \le \rho \le 1$, and $0 \le a_j \le R^2$, $\sum_{t=1}^T \frac{a_t}{\epsilon
  + b_t} \le \ln\left(1 + \frac{R^2(\rho + (1-\rho)T)}{\epsilon(1-\beta_2)}\right) +
  T\,\mathrm{posLog}\left(\frac{\rho}{\beta_2}\right)$. -/
theorem thm3_lemma2 {ε ρ β₂ R : ℝ} {a : ℕ → ℝ}
    (hε : 0 < ε) (hβ₀ : 0 < β₂) (hβ₁ : β₂ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ha₀ : ∀ j, 0 ≤ a j) (ha_le : ∀ j, a j ≤ R ^ 2) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (ε + interpNormSeq ρ β₂ a t) ≤
      Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) +
        (T : ℝ) * posLog (ρ / β₂) := by
  have htele := sum_div_add_interpNormSeq_le_log_bT hε hβ₀ hρ₀ hρ₁ ha₀ T
  have hbT := interpNormSeq_le_div hρ₀ hρ₁ (le_of_lt hβ₀) hβ₁ T (fun j _ => ha_le j)
  have hbT_nonneg := interpNormSeq_nonneg hρ₀ hρ₁ (le_of_lt hβ₀) ha₀ T
  have hdiv_le : interpNormSeq ρ β₂ a T / ε ≤ R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂)) := by
    rw [mul_comm ε (1 - β₂), ← div_div]; exact div_le_div_of_nonneg_right hbT (le_of_lt hε)
  linarith [Real.log_le_log (by positivity) (by linarith : 1 + interpNormSeq ρ β₂ a T / ε ≤
    1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂)))]
/-- One-step logarithmic bound at $\rho = 0$ (pure AVGrad cumulative denominator), valid for all
  $\beta_2 \ge 0$ (including $\beta_2 = 0$): $\frac{a_{t+1}}{\epsilon +
  \mathrm{cumEmaSum}(\beta_2, a, t+1)} \le \ln(\epsilon + \mathrm{cumEmaSum}(\beta_2, a, t+1)) -
  \ln(\epsilon + \mathrm{cumEmaSum}(\beta_2, a, t))$. -/
theorem div_add_cumEmaSum_succ_le {ε β₂ : ℝ} {a : ℕ → ℝ}
    (hε : 0 < ε) (hβ : 0 ≤ β₂) (ha : ∀ j, 0 ≤ a j) (t : ℕ) :
    a (t + 1) / (ε + cumEmaSum β₂ a (t + 1)) ≤
      Real.log (ε + cumEmaSum β₂ a (t + 1)) - Real.log (ε + cumEmaSum β₂ a t) := by
  have hl := emaSum_nonneg hβ ha t; have hr := cumEmaSum_nonneg hβ ha t
  have hr_succ := cumEmaSum_nonneg hβ ha (t + 1)
  have hsub_eq : ε + cumEmaSum β₂ a (t + 1) - a (t + 1) =
      ε + cumEmaSum β₂ a t + β₂ * emaSum β₂ a t := by rw [cumEmaSum_succ, emaSum_succ]; ring
  have hrem_pos : 0 < ε + cumEmaSum β₂ a (t + 1) - a (t + 1) := by rw [hsub_eq]; positivity
  have hstep1 := div_le_log_sub_log (by positivity) hrem_pos
  have hlog_mono : Real.log (ε + cumEmaSum β₂ a t) ≤
      Real.log (ε + cumEmaSum β₂ a (t + 1) - a (t + 1)) :=
    Real.log_le_log (by positivity) (by rw [hsub_eq]; linarith [mul_nonneg hβ hl])
  linarith
/-- Telescoping logarithmic bound for the pure-AVGrad cumulative denominator ($\rho = 0$), valid
  for all $\beta_2 \ge 0$: $\sum_{t=1}^T \frac{a_t}{\epsilon + \mathrm{cumEmaSum}(\beta_2, a, t)}
  \le \ln\left(1 + \frac{\mathrm{cumEmaSum}(\beta_2, a, T)}{\epsilon}\right)$. -/
theorem sum_div_add_cumEmaSum_le_log_bT {ε β₂ : ℝ} {a : ℕ → ℝ}
    (hε : 0 < ε) (hβ : 0 ≤ β₂) (ha : ∀ j, 0 ≤ a j) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (ε + cumEmaSum β₂ a t) ≤ Real.log (1 + cumEmaSum β₂ a T / ε) := by
  have htele : ∑ t ∈ Finset.Icc 1 T, a t / (ε + cumEmaSum β₂ a t) ≤
      Real.log (ε + cumEmaSum β₂ a T) - Real.log ε := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos T)]; linarith [div_add_cumEmaSum_succ_le hε hβ ha T]
  have hbT := cumEmaSum_nonneg hβ ha T
  rw [← div_self (ne_of_gt hε), ← add_div, Real.log_div (by positivity) (ne_of_gt hε)]; exact htele
/-- Pure-AVGrad ($\rho = 0$) logarithmic bound, valid for all $0 \le \beta_2 < 1$: if $0 \le a_j
  \le R^2$, then $\sum_{t=1}^T \frac{a_t}{\epsilon + \mathrm{cumEmaSum}(\beta_2, a, t)} \le
  \ln\left(1 + \frac{R^2 T}{\epsilon(1 - \beta_2)}\right)$. -/
theorem sum_div_add_cumEmaSum_le_log {ε β₂ R : ℝ} {a : ℕ → ℝ}
    (hε : 0 < ε) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1)
    (ha₀ : ∀ j, 0 ≤ a j) (ha_le : ∀ j, a j ≤ R ^ 2) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (ε + cumEmaSum β₂ a t) ≤
      Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) := by
  have htele := sum_div_add_cumEmaSum_le_log_bT hε hβ₀ ha₀ T
  have hbT := cumEmaSum_le_div hβ₀ hβ₁ T (fun j _ => ha_le j)
  have hbT_nonneg := cumEmaSum_nonneg hβ₀ ha₀ T
  have hdiv_le : cumEmaSum β₂ a T / ε ≤ R ^ 2 * (T : ℝ) / (ε * (1 - β₂)) := by
    rw [mul_comm ε (1 - β₂), ← div_div]; exact div_le_div_of_nonneg_right hbT (le_of_lt hε)
  exact le_trans htele (Real.log_le_log (by positivity) (by linarith))

/-! ### Finite Weighted Geometric Series Bounds -/

/-- Exact polynomial identity for $\sum_{q=0}^{Q-1} a^q q$. -/
private theorem one_sub_sq_mul_sum_pow_mul (a : ℝ) (Q : ℕ) :
    (1 - a) ^ 2 * ∑ q ∈ Finset.range Q, a ^ q * (q : ℝ) = a - a ^ Q * ((Q : ℝ) * (1 - a) + a) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one, pow_succ]; ring
/-- Arithmetico-geometric series bound: for $0 \le a < 1$ and $Q \in \mathbb{N}$,
  $\sum_{q=0}^{Q-1} a^q q \le \frac{a}{(1 - a)^2}$. -/
theorem fact_sum_pow_mul_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * (q : ℝ) ≤ a / (1 - a) ^ 2 := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha₁; rw [le_div_iff₀ (sq_pos_of_pos h1), mul_comm]
  have hrem : 0 ≤ a ^ Q * ((Q : ℝ) * (1 - a) + a) := by positivity
  linarith [one_sub_sq_mul_sum_pow_mul a Q]
/-- Exact polynomial identity for $\sum_{q=0}^{Q-1} a^q (q + 1)$. -/
private theorem one_sub_sq_mul_sum_pow_mul_succ (a : ℝ) (Q : ℕ) :
    (1 - a) ^ 2 * ∑ q ∈ Finset.range Q, a ^ q * ((q : ℝ) + 1) =
      1 - a ^ Q * ((Q : ℝ) * (1 - a) + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one, pow_succ]; ring
/-- For $0 \le a < 1$ and $Q \in \mathbb{N}$, $\sum_{q=0}^{Q-1} a^q (q + 1) \le \frac{1}{(1 -
  a)^2}$. -/
theorem sum_pow_mul_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * ((q : ℝ) + 1) ≤ 1 / (1 - a) ^ 2 := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha₁; rw [le_div_iff₀ (sq_pos_of_pos h1), mul_comm]
  have hrem : 0 ≤ a ^ Q * ((Q : ℝ) * (1 - a) + 1) := by positivity
  linarith [one_sub_sq_mul_sum_pow_mul_succ a Q]
/-- Exact polynomial identity for $\sum_{q=0}^{Q-1} a^q (q + 1)(q + 2)$. -/
private theorem one_sub_cube_mul_sum_pow_mul_succ_mul_add_two (a : ℝ) (Q : ℕ) :
    (1 - a) ^ 3 * ∑ q ∈ Finset.range Q, a ^ q * ((q : ℝ) + 1) * ((q : ℝ) + 2) =
      2 - a ^ Q * (((Q : ℝ) + 1) * ((Q : ℝ) + 2) * (1 - a) ^ 2 +
        2 * ((Q : ℝ) + 2) * a * (1 - a) + 2 * a ^ 2) := by
  induction Q with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.cast_zero]; ring
  | succ Q ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one, pow_succ]; ring
/-- For $0 \le a < 1$ and $Q \in \mathbb{N}$, $\sum_{q=0}^{Q-1} a^q (q + 1)(q + 2) \le
  \frac{2}{(1 - a)^3}$. -/
theorem sum_pow_mul_succ_mul_add_two_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * ((q : ℝ) + 1) * ((q : ℝ) + 2) ≤ 2 / (1 - a) ^ 3 := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha₁; rw [le_div_iff₀ (pow_pos h1 3), mul_comm]
  have hrem : 0 ≤ a ^ Q * (((Q : ℝ) + 1) * ((Q : ℝ) + 2) * (1 - a) ^ 2 +
      2 * ((Q : ℝ) + 2) * a * (1 - a) + 2 * a ^ 2) := by positivity
  linarith [one_sub_cube_mul_sum_pow_mul_succ_mul_add_two a Q]
/-- Cauchy-Schwarz helper for nonnegative sequences: $(\sum_{q \in s} u_q \sqrt{w_q})^2 \le
  (\sum_{q \in s} u_q)(\sum_{q \in s} u_q w_q)$. -/
private theorem sq_sum_mul_sqrt_le {ι : Type*} (s : Finset ι) {u w : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (hw : ∀ i ∈ s, 0 ≤ w i) : (∑ i ∈ s, u i * Real.sqrt (w i)) ^ 2 ≤
      (∑ i ∈ s, u i) * (∑ i ∈ s, u i * w i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (u i)) (fun i => Real.sqrt (u i * w i))
  have hl : (∑ i ∈ s, Real.sqrt (u i) * Real.sqrt (u i * w i)) =
      ∑ i ∈ s, u i * Real.sqrt (w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.sqrt_mul (hu i hi), ← mul_assoc, Real.mul_self_sqrt (hu i hi)]
  have hru : (∑ i ∈ s, Real.sqrt (u i) ^ 2) = ∑ i ∈ s, u i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hu i hi)
  have hrv : (∑ i ∈ s, Real.sqrt (u i * w i) ^ 2) = ∑ i ∈ s, u i * w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hu i hi) (hw i hi))
  rwa [hl, hru, hrv] at hcs
/-- Square-root-weighted geometric series bound: for $0 \le a < 1$ and $Q \in \mathbb{N}$,
  $\sum_{q=0}^{Q-1} a^q \sqrt{q} \le \frac{2}{(1 - a)\sqrt{1 - a}}$. -/
theorem fact_sum_pow_mul_sqrt_le_mul_sqrt {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * Real.sqrt (q : ℝ) ≤ 2 / ((1 - a) * Real.sqrt (1 - a)) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha₁
  have hcs := sq_sum_mul_sqrt_le (Finset.range Q) (u := fun q => a ^ q) (w := fun q => (q : ℝ))
    (fun q _ => pow_nonneg ha₀ q) (fun q _ => Nat.cast_nonneg q)
  have hprod : (∑ q ∈ Finset.range Q, a ^ q) * (∑ q ∈ Finset.range Q, a ^ q * (q : ℝ)) ≤
      (1 / (1 - a)) * (a / (1 - a) ^ 2) :=
    mul_le_mul (sum_pow_le ha₀ ha₁ Q) (fact_sum_pow_mul_le ha₀ ha₁ Q)
      (Finset.sum_nonneg fun q _ => by positivity) (by positivity)
  have hbound : (1 / (1 - a)) * (a / (1 - a) ^ 2) ≤ (2 / ((1 - a) * Real.sqrt (1 - a))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt h1), div_mul_div_comm, one_mul, ← pow_succ',
      ← pow_succ]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (pow_pos h1 3))
  exact le_of_sq_le_sq (le_trans hcs (le_trans hprod hbound)) (by positivity)
/-- Real-power form of the square-root-weighted geometric series bound: for $0 \le a < 1$ and
  $Q \in \mathbb{N}$, $\sum_{q=0}^{Q-1} a^q \sqrt{q} \le \frac{2}{(1 - a)^{3/2}}$. -/
theorem fact_sum_pow_mul_sqrt_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * Real.sqrt (q : ℝ) ≤ 2 / (1 - a) ^ ((3 : ℝ) / 2) := by
  have h1 : 0 ≤ 1 - a := sub_nonneg.mpr (le_of_lt ha₁)
  have hsplit : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add' h1 (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact fact_sum_pow_mul_sqrt_le_mul_sqrt ha₀ ha₁ Q
/-- Shifted square-root-weighted geometric series bound: for $0 \le a < 1$ and $Q \in \mathbb{N}$,
  $\sum_{q=0}^{Q-1} a^q \sqrt{q + 1} \le \frac{2}{(1 - a)\sqrt{1 - a}}$. -/
theorem fact_sum_pow_mul_sqrt_succ_le_mul_sqrt {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * Real.sqrt ((q : ℝ) + 1) ≤ 2 / ((1 - a) * Real.sqrt (1 - a)) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha₁; have hcs := sq_sum_mul_sqrt_le (Finset.range Q)
    (u := fun q => a ^ q) (w := fun q => (q : ℝ) + 1)
    (fun q _ => pow_nonneg ha₀ q) (fun q _ => by positivity)
  have hprod : (∑ q ∈ Finset.range Q, a ^ q) * (∑ q ∈ Finset.range Q, a ^ q * ((q : ℝ) + 1)) ≤
      (1 / (1 - a)) * (1 / (1 - a) ^ 2) :=
    mul_le_mul (sum_pow_le ha₀ ha₁ Q) (sum_pow_mul_succ_le ha₀ ha₁ Q)
      (Finset.sum_nonneg fun q _ => by positivity) (by positivity)
  have hbound : (1 / (1 - a)) * (1 / (1 - a) ^ 2) ≤ (2 / ((1 - a) * Real.sqrt (1 - a))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt h1), div_mul_div_comm, one_mul, ← pow_succ',
      ← pow_succ]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt (pow_pos h1 3))
  exact le_of_sq_le_sq (le_trans hcs (le_trans hprod hbound)) (by positivity)
/-- Real-power form of the shifted square-root-weighted geometric series bound: for $0 \le a < 1$
  and $Q \in \mathbb{N}$, $\sum_{q=0}^{Q-1} a^q \sqrt{q + 1} \le \frac{2}{(1 - a)^{3/2}}$. -/
theorem fact_sum_pow_mul_sqrt_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * Real.sqrt ((q : ℝ) + 1) ≤ 2 / (1 - a) ^ ((3 : ℝ) / 2) := by
  have h1 : 0 ≤ 1 - a := sub_nonneg.mpr (le_of_lt ha₁)
  have hsplit : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add' h1 (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact fact_sum_pow_mul_sqrt_succ_le_mul_sqrt ha₀ ha₁ Q
/-- Three-halves-power weighted geometric series bound: for $0 \le a < 1$ and $Q \in \mathbb{N}$,
  $\sum_{q=0}^{Q-1} a^q \sqrt{q}(q + 1) \le \frac{4 a}{(1 - a)^2 \sqrt{1 - a}}$. -/
theorem fact_sum_pow_mul_sqrt_mul_succ_le_mul_sqrt {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * Real.sqrt (q : ℝ) * ((q : ℝ) + 1) ≤
      4 * a / ((1 - a) ^ 2 * Real.sqrt (1 - a)) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha₁
  cases Q with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ K =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    have hfactor : (∑ r ∈ Finset.range K,
        a ^ (r + 1) * Real.sqrt ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) =
        a * ∑ r ∈ Finset.range K, (a ^ r * ((r : ℝ) + 2)) * Real.sqrt ((r : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ', Nat.cast_add, Nat.cast_one]; ring
    rw [hfactor]; have hcs := sq_sum_mul_sqrt_le (Finset.range K)
      (u := fun r => a ^ r * ((r : ℝ) + 2)) (w := fun r => (r : ℝ) + 1)
      (fun r _ => by positivity) (fun r _ => by positivity)
    have hu : ∑ r ∈ Finset.range K, a ^ r * ((r : ℝ) + 2) ≤ 2 / (1 - a) ^ 2 := by
      calc
        ∑ r ∈ Finset.range K, a ^ r * ((r : ℝ) + 2)
          ≤ ∑ r ∈ Finset.range K, 2 * (a ^ r * ((r : ℝ) + 1)) := Finset.sum_le_sum fun r _ => by
            have := pow_nonneg ha₀ r
            have : (r : ℝ) + 2 ≤ 2 * ((r : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) r]
            nlinarith
        _ = 2 * ∑ r ∈ Finset.range K, a ^ r * ((r : ℝ) + 1) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (1 / (1 - a) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_pow_mul_succ_le ha₀ ha₁ K) (by norm_num)
        _ = 2 / (1 - a) ^ 2 := by ring
    have hrew_v : (∑ r ∈ Finset.range K, a ^ r * ((r : ℝ) + 2) * ((r : ℝ) + 1)) =
        ∑ r ∈ Finset.range K, a ^ r * ((r : ℝ) + 1) * ((r : ℝ) + 2) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hrew_v] at hcs; have hprod := mul_le_mul hu (sum_pow_mul_succ_mul_add_two_le ha₀ ha₁ K)
      (Finset.sum_nonneg fun r _ => by positivity) (by positivity)
    have hbound : (2 / (1 - a) ^ 2) * (2 / (1 - a) ^ 3) ≤
        (4 / ((1 - a) ^ 2 * Real.sqrt (1 - a))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt h1), div_mul_div_comm, ← pow_add, ← pow_mul,
        ← pow_succ]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt (pow_pos h1 5))
    have hsum_le := le_of_sq_le_sq (le_trans hcs (le_trans hprod hbound)) (by positivity)
    calc
      a * ∑ r ∈ Finset.range K, (a ^ r * ((r : ℝ) + 2)) * Real.sqrt ((r : ℝ) + 1)
        ≤ a * (4 / ((1 - a) ^ 2 * Real.sqrt (1 - a))) := mul_le_mul_of_nonneg_left hsum_le ha₀
      _ = 4 * a / ((1 - a) ^ 2 * Real.sqrt (1 - a)) := by ring
/-- Real-power form of the three-halves-power weighted geometric series bound: for $0 \le a < 1$
  and $Q \in \mathbb{N}$, $\sum_{q=0}^{Q-1} a^q \sqrt{q}(q + 1) \le \frac{4 a}{(1 - a)^{5/2}}$. -/
theorem fact_sum_pow_mul_sqrt_mul_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, a ^ q * Real.sqrt (q : ℝ) * ((q : ℝ) + 1) ≤
      4 * a / (1 - a) ^ ((5 : ℝ) / 2) := by
  have h1 : 0 ≤ 1 - a := sub_nonneg.mpr (le_of_lt ha₁)
  have hsplit : ((5 : ℝ) / 2) = (2 : ℕ) + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add' h1 (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  exact fact_sum_pow_mul_sqrt_mul_succ_le_mul_sqrt ha₀ ha₁ Q

/-! ### Squared First-Moment Sum Divided by Cumulative Second Moment -/

/-- One-step Cauchy-Schwarz bound for the squared first-moment exponential moving average: for $0
  \le \beta_1 < 1$, $(\sum_{\tau=1}^t \beta_1^{t-\tau} a_\tau)^2 \le \frac{1}{1 - \beta_1}
  \sum_{\tau=1}^t \beta_1^{t-\tau} a_\tau^2$. -/
theorem emaSum_sq_le {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ < 1) (a : ℕ → ℝ) (t : ℕ) :
    (emaSum β₁ a t) ^ 2 ≤ (1 / (1 - β₁)) * emaSum β₁ (fun j => (a j) ^ 2) t := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 t)
    (fun τ => Real.sqrt (β₁ ^ (t - τ))) (fun τ => Real.sqrt (β₁ ^ (t - τ)) * a τ)
  have hrew_lhs : (∑ τ ∈ Finset.Icc 1 t,
      Real.sqrt (β₁ ^ (t - τ)) * (Real.sqrt (β₁ ^ (t - τ)) * a τ)) = emaSum β₁ a t := by
    rw [emaSum_def]
    exact Finset.sum_congr rfl fun τ _ => by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hβ₀ _)]
  have hrew_u : (∑ τ ∈ Finset.Icc 1 t, Real.sqrt (β₁ ^ (t - τ)) ^ 2) =
      ∑ τ ∈ Finset.Icc 1 t, β₁ ^ (t - τ) :=
    Finset.sum_congr rfl fun τ _ => Real.sq_sqrt (pow_nonneg hβ₀ _)
  have hrew_v : (∑ τ ∈ Finset.Icc 1 t, (Real.sqrt (β₁ ^ (t - τ)) * a τ) ^ 2) =
      emaSum β₁ (fun j => (a j) ^ 2) t := by
    rw [emaSum_def]
    exact Finset.sum_congr rfl fun τ _ => by rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ₀ _)]
  rw [hrew_lhs, hrew_u, hrew_v] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_le hβ₀ hβ₁ t)
    (emaSum_nonneg hβ₀ (fun j => sq_nonneg (a j)) t))
/-- Logarithmic upper bound on the sum of squared first-moment exponential moving averages divided
  by the cumulative second-moment denominator: for $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$,
  $\epsilon > 0$, and any sequence $a : \mathbb{N} \to \mathbb{R}$, with $c_t = \sum_{\tau=1}^t
  \beta_1^{t-\tau} a_\tau$ and $b_t = \sum_{\tau=1}^t \sum_{j=1}^\tau \beta_2^{\tau-j} a_j^2$,
  $\sum_{t=1}^T \frac{c_t^2}{\epsilon + b_t} \le \frac{1}{(1 - \beta_1)^2} \ln\left(1 +
  \frac{b_T}{\epsilon}\right)$. -/
theorem lemma4_sum_sq_div_le {β₁ β₂ ε : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hε : 0 < ε) (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (emaSum β₁ a t) ^ 2 / (ε + cumEmaSum β₂ (fun j => (a j) ^ 2) t) ≤
      (1 / (1 - β₁) ^ 2) * Real.log (1 + cumEmaSum β₂ (fun j => (a j) ^ 2) T / ε) := by
  let b : ℕ → ℝ := cumEmaSum β₂ (fun j => (a j) ^ 2)
  let w : ℕ → ℝ := fun τ => (a τ) ^ 2 / (ε + b τ)
  have hb_nonneg : ∀ t, 0 ≤ b t := cumEmaSum_nonneg hβ₂₀ (fun j => sq_nonneg (a j))
  have hb_mono : Monotone b := cumEmaSum_mono hβ₂₀ (fun j => sq_nonneg (a j))
  have hw_nonneg : ∀ τ, 0 ≤ w τ := fun τ => by dsimp [w]; have := hb_nonneg τ; positivity
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have hstep1 : ∀ t ∈ Finset.Icc 1 T,
      (emaSum β₁ a t) ^ 2 / (ε + b t) ≤ (1 / (1 - β₁)) * emaSum β₁ w t := by
    intro t _
    have hbt_pos : 0 < ε + b t := by have := hb_nonneg t; positivity
    have hcs_div := div_le_div_of_nonneg_right (emaSum_sq_le hβ₁₀ hβ₁₁ a t) (le_of_lt hbt_pos)
    rw [mul_div_assoc] at hcs_div
    refine le_trans hcs_div (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [emaSum_def, div_eq_mul_inv, Finset.sum_mul, emaSum_def]
    refine Finset.sum_le_sum fun τ hτ => ?_
    rw [← div_eq_mul_inv, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ₁₀ _)
    have hbτ_pos : 0 < ε + b τ := by have := hb_nonneg τ; positivity
    exact div_le_div_of_nonneg_left (sq_nonneg (a τ)) hbτ_pos
      (by linarith [hb_mono (Finset.mem_Icc.mp hτ).2])
  calc
    ∑ t ∈ Finset.Icc 1 T, (emaSum β₁ a t) ^ 2 / (ε + b t)
      ≤ ∑ t ∈ Finset.Icc 1 T, (1 / (1 - β₁)) * emaSum β₁ w t := Finset.sum_le_sum hstep1
    _ = (1 / (1 - β₁)) * cumEmaSum β₁ w T := by rw [← Finset.mul_sum, cumEmaSum_def]
    _ ≤ (1 / (1 - β₁)) * ((1 / (1 - β₁)) * ∑ τ ∈ Finset.Icc 1 T, w τ) :=
      mul_le_mul_of_nonneg_left (cumEmaSum_le_div_one_sub hβ₁₀ hβ₁₁ hw_nonneg T) (by positivity)
    _ = (1 / (1 - β₁) ^ 2) * ∑ τ ∈ Finset.Icc 1 T, w τ := by
      rw [← mul_assoc, div_mul_div_comm, one_mul, sq]
    _ ≤ (1 / (1 - β₁) ^ 2) * Real.log (1 + b T / ε) := mul_le_mul_of_nonneg_left
        (sum_div_add_cumEmaSum_le_log_bT hε hβ₂₀ (fun j => sq_nonneg (a j)) T) (by positivity)
/-- Bounded-term logarithmic upper bound for squared first-moment exponential moving averages: for
  $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$, $\epsilon > 0$, and $|a_j| \le R$,
  $\sum_{t=1}^T \frac{c_t^2}{\epsilon + b_t} \le \frac{1}{(1 - \beta_1)^2} \ln\left(1 + \frac{R^2
  T}{\epsilon(1 - \beta_2)}\right)$. -/
theorem lemma4_sum_sq_div_le_of_abs_le {β₁ β₂ ε R : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < ε) (a : ℕ → ℝ) (ha_le : ∀ j, |a j| ≤ R) (T : ℕ) : ∑ t ∈ Finset.Icc 1 T,
        (emaSum β₁ a t) ^ 2 / (ε + cumEmaSum β₂ (fun j => (a j) ^ 2) t) ≤
      (1 / (1 - β₁) ^ 2) * Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) := by
  have hsq_le : ∀ j, (a j) ^ 2 ≤ R ^ 2 := fun j => by
    rw [← sq_abs (a j), sq, sq]; exact mul_self_le_mul_self (abs_nonneg (a j)) (ha_le j)
  have hstep1 := lemma4_sum_sq_div_le hβ₁₀ hβ₁₁ hβ₂₀ hε a T
  have hbT := cumEmaSum_le_div hβ₂₀ hβ₂₁ T (a := fun j => (a j) ^ 2) (fun j _ => hsq_le j)
  have hbT_nonneg := cumEmaSum_nonneg hβ₂₀ (fun j => sq_nonneg (a j)) T
  have hdiv_le : cumEmaSum β₂ (fun j => (a j) ^ 2) T / ε ≤ R ^ 2 * (T : ℝ) / (ε * (1 - β₂)) := by
    rw [mul_comm ε (1 - β₂), ← div_div]; exact div_le_div_of_nonneg_right hbT (le_of_lt hε)
  have hlog_le : Real.log (1 + cumEmaSum β₂ (fun j => (a j) ^ 2) T / ε) ≤
      Real.log (1 + R ^ 2 * (T : ℝ) / (ε * (1 - β₂))) :=
    Real.log_le_log (by positivity) (by linarith)
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hlog_le (by positivity))

/-! ### Step Equivalence Under $(1 - \beta)$ Absorption and Optimality of $\rho = \beta_2$ -/

/-- The normalized first-moment EMA `avgradM` equals $(1 - \beta_1)$ times `emaSum`. -/
theorem avgradM_eq_mul_emaSum (β₁ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    avgradM β₁ g t = (1 - β₁) * emaSum β₁ g t := by
  induction t with
  | zero => simp
  | succ t ih => rw [avgradM_succ, ih, emaSum_succ]; ring

/-- Exact equivalence between the normalized interpolated step with decaying step size
  $\alpha_t = \alpha_{\mathrm{sec}} / \sqrt{t}$ and stabilization $\epsilon_t =
  \epsilon_{\mathrm{sec}} / t$ and the absorbed unnormalized step with
  $\alpha_{\mathrm{abs}} = \alpha_{\mathrm{sec}} (1 - \beta_1) / \sqrt{1 - \beta_2}$ and
  $\epsilon_{\mathrm{abs}} = \epsilon_{\mathrm{sec}} / (1 - \beta_2)$. -/
theorem avgrad_interp_step_eq_absorbed_step {α_sec ε_sec β₁ β₂ ρ : ℝ} {t : ℕ}
    (hε : 0 < ε_sec) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ht : 1 ≤ t) (g : ℕ → ℝ) :
    (α_sec / Real.sqrt (t : ℝ)) *
        (avgradM β₁ g t /
          Real.sqrt (ε_sec / (t : ℝ) + (ρ / (t : ℝ)) * avgradBarV β₂ g t +
            (1 - ρ) * avgradTildeV β₂ g t)) =
      (α_sec * (1 - β₁) / Real.sqrt (1 - β₂)) *
        (emaSum β₁ g t /
          Real.sqrt (ε_sec / (1 - β₂) + interpNormSeq ρ β₂ (fun j => (g j) ^ 2) t)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hb_nonneg := interpNormSeq_nonneg hρ₀ hρ₁ hβ₂₀ (fun j => sq_nonneg (g j)) t
  have hrad_eq : (t : ℝ) * (ε_sec / (t : ℝ) + (ρ / (t : ℝ)) * avgradBarV β₂ g t +
        (1 - ρ) * avgradTildeV β₂ g t) =
      (1 - β₂) * (ε_sec / (1 - β₂) + interpNormSeq ρ β₂ (fun j => (g j) ^ 2) t) := by
    have hmul_tilde := mul_avgradTildeV_eq_mul_cumEmaSum β₂ g t
    have hbar := avgradBarV_eq_mul_emaSum β₂ g t
    rw [interpNormSeq_def, hbar]
    have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
    have h1β₂_ne : 1 - β₂ ≠ 0 := ne_of_gt h1β₂
    calc
      (t : ℝ) * (ε_sec / (t : ℝ) + ρ / (t : ℝ) * ((1 - β₂) * emaSum β₂ (fun j => (g j) ^ 2) t) +
            (1 - ρ) * avgradTildeV β₂ g t)
        = (t : ℝ) * (ε_sec / (t : ℝ)) +
            ((t : ℝ) * (ρ / (t : ℝ))) * ((1 - β₂) * emaSum β₂ (fun j => (g j) ^ 2) t) +
            (1 - ρ) * ((t : ℝ) * avgradTildeV β₂ g t) := by ring
      _ = ε_sec + ρ * ((1 - β₂) * emaSum β₂ (fun j => (g j) ^ 2) t) +
            (1 - ρ) * ((1 - β₂) * cumEmaSum β₂ (fun j => (g j) ^ 2) t) := by
          rw [mul_div_cancel₀ _ ht_ne, mul_div_cancel₀ _ ht_ne, hmul_tilde]
      _ = (1 - β₂) * (ε_sec / (1 - β₂) + (ρ * emaSum β₂ (fun j => (g j) ^ 2) t +
            (1 - ρ) * cumEmaSum β₂ (fun j => (g j) ^ 2) t)) := by
          field_simp; ring
  have hrad1_pos : 0 < ε_sec / (t : ℝ) + (ρ / (t : ℝ)) * avgradBarV β₂ g t +
      (1 - ρ) * avgradTildeV β₂ g t := by
    have hbar0 := avgradBarV_nonneg hβ₂₀ hβ₂₁.le g t
    have htil0 := avgradTildeV_nonneg hβ₂₀ hβ₂₁.le g t
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
    positivity
  have hsqrt_prod : Real.sqrt (t : ℝ) *
      Real.sqrt (ε_sec / (t : ℝ) + (ρ / (t : ℝ)) * avgradBarV β₂ g t +
        (1 - ρ) * avgradTildeV β₂ g t) =
      Real.sqrt (1 - β₂) *
        Real.sqrt (ε_sec / (1 - β₂) + interpNormSeq ρ β₂ (fun j => (g j) ^ 2) t) := by
    rw [← Real.sqrt_mul ht_pos.le, hrad_eq, Real.sqrt_mul h1β₂.le]
  rw [avgradM_eq_mul_emaSum, div_mul_div_comm, hsqrt_prod, div_mul_div_comm]
  ring

/-- Over the bounded-rate regime $0 \le \rho \le \beta_2$ for any horizon $T \ge 2$, the
  interpolated convergence upper bound achieves its unique strict minimum at $\rho = \beta_2$
  (strictly improving upon pure AVGrad at $\rho = 0$ as well as all $0 < \rho < \beta_2$). -/
theorem interp_conv_bound_strict_min_at_beta2 {β₂ ρ C₁ C₂ C₃ R ε : ℝ} {T : ℕ}
    (hβ₀ : 0 < β₂) (hβ₁ : β₂ < 1) (hρ₀ : 0 ≤ ρ) (hρ_lt : ρ < β₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) (hT : 2 ≤ T) :
    Real.sqrt ((β₂ + (1 - β₂) * (T : ℝ)) / (1 - β₂)) *
        (C₁ / (T : ℝ) +
          C₂ / (T : ℝ) * Real.log (1 + R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂))) +
          C₃ * posLog (β₂ / β₂)) <
      Real.sqrt ((ρ + (1 - ρ) * (T : ℝ)) / (1 - β₂)) *
        (C₁ / (T : ℝ) +
          C₂ / (T : ℝ) * Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) +
          C₃ * posLog (ρ / β₂)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hpos_b2 : posLog (β₂ / β₂) = 0 := posLog_of_le_one (by positivity)
    (by rw [div_self (ne_of_gt hβ₀)])
  have hpos_rho : posLog (ρ / β₂) = 0 := posLog_of_le_one (by positivity)
    ((div_le_one hβ₀).mpr hρ_lt.le)
  rw [hpos_b2, hpos_rho, mul_zero, add_zero, add_zero]
  have hnum_b2_pos : 0 < β₂ + (1 - β₂) * (T : ℝ) := by nlinarith
  have hnum_lt : β₂ + (1 - β₂) * (T : ℝ) < ρ + (1 - ρ) * (T : ℝ) := by nlinarith
  have hsqrt_lt : Real.sqrt ((β₂ + (1 - β₂) * (T : ℝ)) / (1 - β₂)) <
      Real.sqrt ((ρ + (1 - ρ) * (T : ℝ)) / (1 - β₂)) :=
    Real.sqrt_lt_sqrt (by positivity) ((div_lt_div_iff_of_pos_right h1β).mpr hnum_lt)
  have hsqrt_pos : 0 < Real.sqrt ((β₂ + (1 - β₂) * (T : ℝ)) / (1 - β₂)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hlog_b2_nonneg : 0 ≤ Real.log (1 + R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂))) :=
    Real.log_nonneg (by
      have : 0 ≤ R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂)) := by positivity
      linarith)
  have hlog_le : Real.log (1 + R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂))) ≤
      Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) := by
    refine Real.log_le_log ?_ ?_
    · have : 0 ≤ R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂)) := by positivity
      linarith
    · have hmul : R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) ≤ R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hnum_lt.le (sq_nonneg R)
      linarith [div_le_div_of_nonneg_right hmul (mul_pos hε h1β).le]
  have hbrack_pos : 0 < C₁ / (T : ℝ) +
      C₂ / (T : ℝ) * Real.log (1 + R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂))) := by
    positivity
  have hbrack_le : C₁ / (T : ℝ) +
      C₂ / (T : ℝ) * Real.log (1 + R ^ 2 * (β₂ + (1 - β₂) * (T : ℝ)) / (ε * (1 - β₂))) ≤
      C₁ / (T : ℝ) +
      C₂ / (T : ℝ) * Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) := by
    linarith [mul_le_mul_of_nonneg_left hlog_le (div_nonneg hC₂ hT_pos.le)]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hsqrt_lt hbrack_pos)
    (mul_le_mul_of_nonneg_left hbrack_le (le_of_lt (lt_trans hsqrt_pos hsqrt_lt)))

end Papers.arxiv_2401_08893
