module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.Defs
public import PaperLib.Probability.Martingale.Azuma

/-!
# Error Decomposition, Uniform Iterate Bounds, and Two-Sided Azuma–Hoeffding

Formalizes the foundational error-decomposition, iterate-boundedness, and martingale-tail lemmas
from Section 5 (`\label{sec:proof}`) of Maity and Mitra (`arXiv:2409.03237v1`):

1. **Error Decomposition (`Lemma 1`, `\label{lemma:errordec}`)**: decomposes $Q_{t+1} - Q^*$ into
   geometric contraction, Bellman operator difference, stochastic transition noise
   $\mathcal{D}_t$, and reward estimation error $\mathcal{E}_t$, and unrolls into Eq. `(14)` and
   Eq. `(15)`.
2. **Uniform Iterate Boundedness (`Lemma 2`, `\label{lemma:uniformbnd}`)**: deterministic bound
   $\|Q_t\|_\infty \le 3 C \bar{r} / (1 - \gamma)$ enforced by dynamic reward thresholding.
3. **Two-Sided Azuma–Hoeffding (`Lemma 3`, `\label{lemma:AHinequality}`)**: two-sided tail bound
   for bounded martingale difference sequences.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_03237

/-! ### Section 1: Error Decomposition (`Lemma 1`, `\label{lemma:errordec}`) -/

section ErrorDecomp

/-- Reward estimation error vector $\mathcal{E}_t(s, a) = \tilde{r}_t(s, a) - R(s, a)$
(Eq. `(12)` of `arXiv:2409.03237v1`). -/
@[expose] def rewardErrVec {S A : Type*} (R : S → A → ℝ) (rEst : S → A → ℝ) (sa : S × A) : ℝ :=
  rEst sa.1 sa.2 - R sa.1 sa.2

/-- Definitional unfolding of `rewardErrVec`. -/
lemma rewardErrVec_def {S A : Type*} (R : S → A → ℝ) (rEst : S → A → ℝ) :
    rewardErrVec R rEst = fun sa ↦ rEst sa.1 sa.2 - R sa.1 sa.2 := rfl

/-- Pointwise evaluation of `rewardErrVec`. -/
@[simp] lemma rewardErrVec_apply {S A : Type*} (R : S → A → ℝ) (rEst : S → A → ℝ) (sa : S × A) :
    rewardErrVec R rEst sa = rEst sa.1 sa.2 - R sa.1 sa.2 := rfl

/-- Transition sampling noise vector
$\mathcal{D}_t(s, a) = \gamma \max_{a'} Q(s_t(s, a), a') - \gamma \mathbb{E}_{s' \sim P(\cdot|s,a)}
[\max_{a'} Q(s', a')]$ (Eq. `(12)` of `arXiv:2409.03237v1`). -/
@[expose] def noiseErrVec {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (γ : ℝ) (sNext : S → A → S) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext sa.1 sa.2, a')) -
    γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))

/-- Definitional unfolding of `noiseErrVec`. -/
lemma noiseErrVec_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (γ : ℝ) (sNext : S → A → S) (Q : S × A → ℝ) :
    noiseErrVec P γ sNext Q = fun sa ↦
      γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext sa.1 sa.2, a')) -
        γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) := rfl

/-- Pointwise evaluation of `noiseErrVec`. -/
@[simp] lemma noiseErrVec_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (γ : ℝ) (sNext : S → A → S) (Q : S × A → ℝ) (sa : S × A) :
    noiseErrVec P γ sNext Q sa =
      γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext sa.1 sa.2, a')) -
        γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) := rfl

/-- Cumulative discounted transition noise norm
$A_{1,t} = \|\sum_{k=0}^t \alpha (1 - \alpha)^{t - k} \mathcal{D}_k\|_\infty$
(Eq. `(16)` of `arXiv:2409.03237v1`). -/
@[expose] def noiseTermA1 {S A : Type*} [Fintype S] [Fintype A]
    (α : ℝ) (D : ℕ → S × A → ℝ) (t : ℕ) : ℝ :=
  ‖∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • D k‖

/-- Definitional unfolding of `noiseTermA1`. -/
lemma noiseTermA1_def {S A : Type*} [Fintype S] [Fintype A]
    (α : ℝ) (D : ℕ → S × A → ℝ) (t : ℕ) :
    noiseTermA1 α D t =
      ‖∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • D k‖ := rfl

/-- Cumulative discounted reward estimation error norm
$A_{2,t} = \|\sum_{k=0}^t \alpha (1 - \alpha)^{t - k} \mathcal{E}_k\|_\infty$
(Eq. `(16)` of `arXiv:2409.03237v1`). -/
@[expose] def advTermA2 {S A : Type*} [Fintype S] [Fintype A]
    (α : ℝ) (E : ℕ → S × A → ℝ) (t : ℕ) : ℝ :=
  ‖∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • E k‖

/-- Definitional unfolding of `advTermA2`. -/
lemma advTermA2_def {S A : Type*} [Fintype S] [Fintype A]
    (α : ℝ) (E : ℕ → S × A → ℝ) (t : ℕ) :
    advTermA2 α E t =
      ‖∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • E k‖ := rfl

/-- Single-step algebraic decomposition of `robustQStep` around $Q^*$
(Eq. `(13)` of `arXiv:2409.03237v1`). -/
lemma robustQStep_sub_optQValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α : ℝ) (sNext : S → A → S) (rEst : S → A → ℝ) (Q : S × A → ℝ) :
    robustQStep γ α sNext rEst Q - optQValue P R hγ₀ hγ₁ =
      (1 - α) • (Q - optQValue P R hγ₀ hγ₁) +
        α • (qBellmanOp P R γ Q - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁)) +
        α • rewardErrVec R rEst +
        α • noiseErrVec P γ sNext Q := by
  rw [qBellmanOp_optQValue]; ext sa
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, robustQStep_apply,
    empQBellmanOp_def, qBellmanOp_def, rewardErrVec_apply, noiseErrVec_apply]; ring

private lemma unroll_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α : ℝ) (X : ℕ → V) (t : ℕ) :
    (1 - α) • (∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • X k) +
      α • X (t + 1) =
    ∑ k ∈ Finset.range (t + 2), (α * (1 - α) ^ (t + 1 - k)) • X k := by
  conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  rw [Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : t + 1 - k = (t - k) + 1 := by omega
  rw [smul_smul, hsub, pow_succ']; congr 1; ring

/-- Unrolled error recurrence (Eq. `(14)`, `\label{eqn:unrolled}` of `arXiv:2409.03237v1`). -/
theorem unrolled_error_eq {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α : ℝ) (sNext : ℕ → S → A → S) (rEst : ℕ → S → A → ℝ)
    (Q : ℕ → S × A → ℝ)
    (hQ : ∀ t, Q (t + 1) = robustQStep γ α (sNext t) (rEst t) (Q t)) (t : ℕ) :
    Q (t + 1) - optQValue P R hγ₀ hγ₁ =
      (1 - α) ^ (t + 1) • (Q 0 - optQValue P R hγ₀ hγ₁) +
        ∑ k ∈ Finset.range (t + 1),
          (α * (1 - α) ^ (t - k)) •
            (qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁)) +
        ∑ k ∈ Finset.range (t + 1),
          (α * (1 - α) ^ (t - k)) • rewardErrVec R (rEst k) +
        ∑ k ∈ Finset.range (t + 1),
          (α * (1 - α) ^ (t - k)) • noiseErrVec P γ (sNext k) (Q k) := by
  induction t with
  | zero => simp [hQ 0, robustQStep_sub_optQValue]
  | succ t ih =>
    rw [hQ (t + 1), robustQStep_sub_optQValue P R hγ₀ hγ₁ α (sNext (t + 1)) (rEst (t + 1)), ih]
    simp only [smul_add]; rw [smul_smul, ← pow_succ']
    have hB := unroll_step α
      (fun k ↦ qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁)) t
    have hE := unroll_step α (fun k ↦ rewardErrVec R (rEst k)) t
    have hD := unroll_step α (fun k ↦ noiseErrVec P γ (sNext k) (Q k)) t
    rw [← hB, ← hE, ← hD]; abel

/-- **Lemma 1** (`\label{lemma:errordec}` of `arXiv:2409.03237v1`): $\ell_\infty$ error
decomposition for any synchronous Q-learning sequence $Q_{t+1} = \mathrm{robustQStep}(\dots)$. -/
theorem lemma_errordec {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (sNext : ℕ → S → A → S) (rEst : ℕ → S → A → ℝ) (Q : ℕ → S × A → ℝ)
    (hQ : ∀ t, Q (t + 1) = robustQStep γ α (sNext t) (rEst t) (Q t)) (t : ℕ) :
    let d := fun k ↦ ‖Q k - optQValue P R hγ₀ hγ₁‖
    let D := fun k ↦ noiseErrVec P γ (sNext k) (Q k)
    let E := fun k ↦ rewardErrVec R (rEst k)
    d (t + 1) ≤ (1 - α) ^ (t + 1) * d 0 +
      γ * ∑ k ∈ Finset.range (t + 1), α * (1 - α) ^ (t - k) * d k +
      noiseTermA1 α D t + advTermA2 α E t := by
  intro d D E
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have htri : d (t + 1) ≤
      ‖(1 - α) ^ (t + 1) • (Q 0 - optQValue P R hγ₀ hγ₁)‖ +
        ‖∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) •
          (qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁))‖ +
        advTermA2 α E t + noiseTermA1 α D t := by
    dsimp only [d, advTermA2, noiseTermA1, E, D]
    rw [unrolled_error_eq P R hγ₀ hγ₁ α sNext rEst Q hQ t]
    have h1 := norm_add_le
      ((1 - α) ^ (t + 1) • (Q 0 - optQValue P R hγ₀ hγ₁) +
        ∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) •
          (qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁)) +
        ∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • rewardErrVec R (rEst k))
      (∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • noiseErrVec P γ (sNext k) (Q k))
    have h2 := norm_add_le
      ((1 - α) ^ (t + 1) • (Q 0 - optQValue P R hγ₀ hγ₁) +
        ∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) •
          (qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁)))
      (∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • rewardErrVec R (rEst k))
    have h3 := norm_add_le
      ((1 - α) ^ (t + 1) • (Q 0 - optQValue P R hγ₀ hγ₁))
      (∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) •
        (qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁)))
    linarith
  have h0 : ‖(1 - α) ^ (t + 1) • (Q 0 - optQValue P R hγ₀ hγ₁)‖ =
      (1 - α) ^ (t + 1) * d 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1α _)]
  have hB : ‖∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) •
        (qBellmanOp P R γ (Q k) - qBellmanOp P R γ (optQValue P R hγ₀ hγ₁))‖ ≤
      γ * ∑ k ∈ Finset.range (t + 1), α * (1 - α) ^ (t - k) * d k := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hw : 0 ≤ α * (1 - α) ^ (t - k) := mul_nonneg hα₀ (pow_nonneg h1α _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (norm_qBellmanOp_sub_le P R hγ₀ _ _) hw).trans_eq (by ring)
  linarith

end ErrorDecomp

/-! ### Section 2: Deterministic Boundedness of Iterates (`Lemma 2`, `\label{lemma:uniformbnd}`) -/

section UniformBound

/-- Dynamic threshold $G_t$ satisfies $0 \le G_t \le 3 C \bar{r}$ for all $t \ge 0$
(`arXiv:2409.03237v1`, proof of Lemma 2). -/
lemma rewardThreshold_le {C rBar ε δ₁ : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ rBar) (hδ₀ : 0 < δ₁) (hδ₁ : δ₁ ≤ 4)
    (_hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (t : ℕ) :
    0 ≤ rewardThreshold C rBar ε δ₁ t ∧ rewardThreshold C rBar ε δ₁ t ≤ 3 * C * rBar := by
  rw [rewardThreshold_def]
  split_ifs with ht
  · exact ⟨by positivity, by nlinarith⟩
  · push Not at ht
    have hlog_nn : 0 ≤ Real.log (4 / δ₁) := Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁)
    have hceil : 2 * Real.log (4 / δ₁) ≤ (tLim δ₁ : ℝ) := by rw [tLim_def]; exact Nat.le_ceil _
    have ht_real : (tLim δ₁ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht
    have hdiv_le : Real.log (4 / δ₁) / (t : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hsqrt1 : Real.sqrt (Real.log (4 / δ₁) / (t : ℝ)) ≤ 1 :=
      (Real.sqrt_le_sqrt hdiv_le).trans_eq Real.sqrt_one
    have hsqrt2 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_sqrt hε₁).trans_eq Real.sqrt_one
    have hC0 : 0 ≤ C := by linarith
    exact ⟨by positivity, by nlinarith [mul_nonneg hC0 hr]⟩

/-- Deterministic bound $|\tilde{r}_t(s, a)| \le 3 C \bar{r}$ after dynamic thresholding. -/
lemma abs_robustRewardEst_le {C rBar ε δ₁ : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ rBar) (hδ₀ : 0 < δ₁) (hδ₁ : δ₁ ≤ 4)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (y : ℕ → ℝ) (t : ℕ) :
    |robustRewardEst C rBar ε δ₁ y t| ≤ 3 * C * rBar := by
  have ⟨hG₀, hG₁⟩ := rewardThreshold_le hC hr hδ₀ hδ₁ hε₀ hε₁ t
  rw [robustRewardEst_def]; exact (abs_thresholdReward_le hG₀ _).trans hG₁

/-- **Lemma 2** (`\label{lemma:uniformbnd}` of `arXiv:2409.03237v1`): starting from $Q_0 = 0$,
the iterates of `Algorithm 2` satisfy $\|Q_t\|_\infty \le 3 C \bar{r} / (1 - \gamma)$
deterministically for all $t \ge 0$. -/
theorem lemma_uniformbnd {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {γ α C rBar ε δ₁ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hC : 1 ≤ C) (hr : 0 ≤ rBar) (hδ₀ : 0 < δ₁) (hδ₁ : δ₁ ≤ 4)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (sNext : ℕ → S → A → S) (yObs : ℕ → S → A → ℝ) (t : ℕ) :
    ‖robustQIter γ α C rBar ε δ₁ sNext yObs 0 t‖ ≤ 3 * C * rBar / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have hC0 : 0 ≤ C := by linarith
  have hB_nn : 0 ≤ 3 * C * rBar / (1 - γ) := by positivity
  induction t with
  | zero => simp [hB_nn]
  | succ t ih =>
    rw [pi_norm_le_iff_of_nonneg hB_nn]
    intro sa
    rw [robustQIter_succ, robustQStep_apply, empQBellmanOp_apply]
    set Q := robustQIter γ α C rBar ε δ₁ sNext yObs 0 t
    have hr_est := abs_robustRewardEst_le hC hr hδ₀ hδ₁ hε₀ hε₁ (fun k ↦ yObs k sa.1 sa.2) t
    have hsup : |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext t sa.1 sa.2, a'))| ≤
        ‖Q‖ := by
      rw [abs_le]
      refine ⟨?_, Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
        (le_abs_self _).trans (norm_le_pi_norm Q _)⟩
      obtain ⟨a₀⟩ := ‹Nonempty A›
      exact (neg_le_of_abs_le (norm_le_pi_norm Q (sNext t sa.1 sa.2, a₀))).trans
        (Finset.le_sup' (fun a' ↦ Q (sNext t sa.1 sa.2, a')) (Finset.mem_univ a₀))
    have hQsa : |Q sa| ≤ ‖Q‖ := norm_le_pi_norm Q sa
    calc
      |(1 - α) * Q sa + α * (robustRewardEst C rBar ε δ₁ (fun k ↦ yObs k sa.1 sa.2) t +
          γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (sNext t sa.1 sa.2, a')))|
        ≤ (1 - α) * |Q sa| +
            α * (|robustRewardEst C rBar ε δ₁ (fun k ↦ yObs k sa.1 sa.2) t| +
              γ * |Finset.univ.sup' Finset.univ_nonempty
                (fun a' ↦ Q (sNext t sa.1 sa.2, a'))|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg h1α]
          · rw [abs_mul, abs_of_nonneg hα₀]
            exact mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hγ₀])) hα₀
      _ ≤ (1 - α) * (3 * C * rBar / (1 - γ)) +
            α * (3 * C * rBar + γ * (3 * C * rBar / (1 - γ))) := by
          gcongr
          · exact hQsa.trans ih
          · exact hsup.trans ih
      _ = 3 * C * rBar / (1 - γ) := by field_simp [h1γ.ne']; ring

end UniformBound

/-! ### Section 3: Two-Sided Azuma–Hoeffding (`Lemma 3`, `\label{lemma:AHinequality}`) -/

section AzumaTwoSided

/-- **Lemma 3** (`\label{lemma:AHinequality}` of `arXiv:2409.03237v1`): two-sided
Azuma–Hoeffding inequality for a bounded martingale difference sequence. -/
theorem lemma_AHinequality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Z i))
    (hZ_int : ∀ i, Integrable (Z i) μ)
    (hZ_cond : ∀ i, μ[Z i | ℱ i] =ᵐ[μ] 0)
    {c : ℕ → ℝ≥0} (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Z i ω| ≤ (c i : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ |∑ i ∈ Finset.range n, Z i ω|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2)) := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Z i ω
  have hS_adp : StronglyAdapted ℱ S := by
    intro k
    induction k with
    | zero =>
      simpa [S] using stronglyMeasurable_const
    | succ k ih =>
      have heq : S (k + 1) = S k + Z k := by
        ext ω
        simp [S, Finset.sum_range_succ]
      rw [heq]
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hZ_meas k)
  have hS_int : ∀ k, Integrable (S k) μ := by
    intro k
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have heq : S (k + 1) = S k + Z k := by
        ext ω
        simp [S, Finset.sum_range_succ]
      rw [heq]
      exact ih.add (hZ_int k)
  have hS_diff : ∀ k, S (k + 1) - S k = Z k := fun k ↦ by
    ext ω
    simp [S, Finset.sum_range_succ]
  have hS_mgle : Martingale S ℱ μ :=
    martingale_of_condExp_sub_eq_zero_nat hS_adp hS_int fun k ↦ by
      rw [hS_diff k]
      exact hZ_cond k
  have hbound' : ∀ k < n, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ (c k : ℝ) := fun k hk ↦ by
    have hdiff_ω : ∀ ω, S (k + 1) ω - S k ω = Z k ω := fun ω ↦ congr_fun (hS_diff k) ω
    simpa [hdiff_ω] using hbound k hk
  have hlow := hS_mgle.submartingale.measureReal_sub_le_neg_le_exp (b := c) n hbound' hlam
  have hhigh := hS_mgle.supermartingale.measureReal_sub_ge_le_exp (b := c) n hbound' hlam
  have hS0 : ∀ ω, S 0 ω = 0 := fun _ ↦ by simp [S]
  simp only [hS0, sub_zero] at hlow hhigh
  have hsub : {ω | lam ≤ |S n ω|} ⊆ {ω | S n ω ≤ -lam} ∪ {ω | lam ≤ S n ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inr h
    · exact Or.inl (le_neg.mp h)
  calc
    μ.real {ω | lam ≤ |S n ω|}
      ≤ μ.real ({ω | S n ω ≤ -lam} ∪ {ω | lam ≤ S n ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | S n ω ≤ -lam} + μ.real {ω | lam ≤ S n ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2)) +
          Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2)) :=
        add_le_add hlow hhigh
    _ = 2 * Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2)) := by ring

end AzumaTwoSided

end Papers.arxiv_2409_03237
