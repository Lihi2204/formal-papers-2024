module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.ProductDistributions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Separated Reward Evaluation for Partially Observable Markov Decision Processes

Decouples trajectory history rewards `rHist` (recorded in `ObsHistory` and driving history-dependent
policies) from evaluated rewards `rEval`:

1. **Separated trajectory evaluation**: `evalStepReward`, `evalTruncatedReturn`, and
   `evalPolicyReturn`, with absolute summability (`summable_evalStepReward`) and value-iteration
   convergence (`evalTruncatedReturn_tendsto`).
2. **Linearity, monotonicity, and bounds**:
   - `evalPolicyReturn_add` and `evalPolicyReturn_sum`: linearity in `rEval`.
   - `evalPolicyReturn_le_of_le`: monotonicity in `rEval`.
   - `evalPolicyReturn_le_const_div` and `evalPolicyReturn_le_gamma_mul_const_div`: uniform
     `C / (1 - γ)` and zero-step-vanishing `γ * C / (1 - γ)` discounted upper bounds.
3. **Mixture and one-step Bellman recursions**:
   - `evalTruncatedReturn_bind`, `evalTruncatedReturn_succ`, and `evalPolicyReturn_oneStep`.

## Main declarations

* `Papers.arxiv_2407_07310.evalStepReward`
* `Papers.arxiv_2407_07310.evalTruncatedReturn`
* `Papers.arxiv_2407_07310.evalPolicyReturn`
* `Papers.arxiv_2407_07310.evalPolicyReturn_add`
* `Papers.arxiv_2407_07310.evalPolicyReturn_sum`
* `Papers.arxiv_2407_07310.evalPolicyReturn_le_const_div`
* `Papers.arxiv_2407_07310.evalPolicyReturn_le_gamma_mul_const_div`
* `Papers.arxiv_2407_07310.evalTruncatedReturn_bind`
* `Papers.arxiv_2407_07310.evalTruncatedReturn_succ`
* `Papers.arxiv_2407_07310.evalPolicyReturn_oneStep`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1, Appendix B.2,
  and Appendix C.1):
  additive reward decomposition $V^\pi_\Gamma = \sum_i V^{\pi, r_i}_\Gamma$ across factored MDP
  components.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter

private lemma pmf_map_eq_bind_sep {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

private lemma toReal_bind_fintype_sep {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

private lemma tendsto_finset_sum_sep {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section SeparateRewardEvaluation

variable {S A O : Type*} [Fintype S] [Fintype A]

/-- Expected one-step reward of `rEval` under trajectories whose history reward is `rHist`. -/
noncomputable def evalStepReward (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) : ℝ :=
  ∑ sa : S × A, (stateActionPMF b₀ P rHist Z π t sa).toReal * rEval sa.1 sa.2

lemma evalStepReward_def (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    evalStepReward b₀ P rHist rEval Z π t =
      ∑ sa : S × A, (stateActionPMF b₀ P rHist Z π t sa).toReal * rEval sa.1 sa.2 := rfl

/-- Finite-horizon $n$-step discounted expected value of `rEval` under `rHist`-trajectories. -/
noncomputable def evalTruncatedReturn (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, γ ^ t * evalStepReward b₀ P rHist rEval Z π t

lemma evalTruncatedReturn_def (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) :
    evalTruncatedReturn b₀ P rHist rEval Z γ π n =
      ∑ t ∈ Finset.range n, γ ^ t * evalStepReward b₀ P rHist rEval Z π t := rfl

/-- Infinite-horizon discounted expected value of `rEval` under `rHist`-trajectories. -/
noncomputable def evalPolicyReturn (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) : ℝ :=
  ∑' t : ℕ, γ ^ t * evalStepReward b₀ P rHist rEval Z π t

lemma evalPolicyReturn_def (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) :
    evalPolicyReturn b₀ P rHist rEval Z γ π =
      ∑' t : ℕ, γ ^ t * evalStepReward b₀ P rHist rEval Z π t := rfl

@[simp, grind =]
lemma evalPolicyReturn_self (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) :
    evalPolicyReturn b₀ P r r Z γ π = policyReturn b₀ P r Z γ π := rfl

@[simp, grind =]
lemma evalTruncatedReturn_zero (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) :
    evalTruncatedReturn b₀ P rHist rEval Z γ π 0 = 0 := by
  simp [evalTruncatedReturn_def]

private lemma abs_evalStepReward_le (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    |evalStepReward b₀ P rHist rEval Z π t| ≤ ∑ sa : S × A, |rEval sa.1 sa.2| := by
  rw [evalStepReward_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sa _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle : (stateActionPMF b₀ P rHist Z π t sa).toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ sa)
  exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- Absolute summability of discounted `evalStepReward` for `0 ≤ γ < 1`. -/
theorem summable_evalStepReward (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) :
    Summable fun t : ℕ ↦ γ ^ t * evalStepReward b₀ P rHist rEval Z π t := by
  set M : ℝ := ∑ sa : S × A, |rEval sa.1 sa.2|
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_evalStepReward_le b₀ P rHist rEval Z π t)
    (pow_nonneg hγ₀ t)

/-- Finite-horizon convergence of `evalTruncatedReturn` to `evalPolicyReturn`. -/
theorem evalTruncatedReturn_tendsto (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) :
    Tendsto (evalTruncatedReturn b₀ P rHist rEval Z γ π) atTop
      (𝓝 (evalPolicyReturn b₀ P rHist rEval Z γ π)) :=
  (summable_evalStepReward b₀ P rHist rEval Z hγ₀ hγ₁ π).hasSum.tendsto_sum_nat

/-- Additivity of `evalPolicyReturn` in the evaluated reward function `rEval`. -/
theorem evalPolicyReturn_add (b₀ : PMF S) (P : S → A → PMF S)
    (rHist r₁ r₂ : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) :
    evalPolicyReturn b₀ P rHist (fun s a ↦ r₁ s a + r₂ s a) Z γ π =
      evalPolicyReturn b₀ P rHist r₁ Z γ π + evalPolicyReturn b₀ P rHist r₂ Z γ π := by
  have hstep : ∀ t : ℕ,
      γ ^ t * evalStepReward b₀ P rHist (fun s a ↦ r₁ s a + r₂ s a) Z π t =
        γ ^ t * evalStepReward b₀ P rHist r₁ Z π t +
          γ ^ t * evalStepReward b₀ P rHist r₂ Z π t := fun t ↦ by
    simp only [evalStepReward_def, mul_add, Finset.sum_add_distrib]
  rw [evalPolicyReturn_def, evalPolicyReturn_def, evalPolicyReturn_def,
    ← (summable_evalStepReward b₀ P rHist r₁ Z hγ₀ hγ₁ π).tsum_add
      (summable_evalStepReward b₀ P rHist r₂ Z hγ₀ hγ₁ π)]
  exact tsum_congr hstep

/-- Finite sum linearity of `evalPolicyReturn` in the evaluated reward family `rEval`. -/
theorem evalPolicyReturn_sum {ι : Type*} [Fintype ι]
    (b₀ : PMF S) (P : S → A → PMF S) (rHist : S → A → ℝ) (rEval : ι → S → A → ℝ)
    (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RandHistoryPolicy A O) :
    evalPolicyReturn b₀ P rHist (fun s a ↦ ∑ i : ι, rEval i s a) Z γ π =
      ∑ i : ι, evalPolicyReturn b₀ P rHist (rEval i) Z γ π := by
  simp_rw [evalPolicyReturn_def]
  rw [← Summable.tsum_finsetSum (f := fun i t ↦ γ ^ t * evalStepReward b₀ P rHist (rEval i) Z π t)
    (fun i _ ↦ summable_evalStepReward b₀ P rHist (rEval i) Z hγ₀ hγ₁ π)]
  refine tsum_congr fun t ↦ ?_
  simp only [evalStepReward_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Pointwise monotonicity of `evalPolicyReturn` in the evaluated reward function. -/
theorem evalPolicyReturn_le_of_le (b₀ : PMF S) (P : S → A → PMF S)
    (rHist r₁ r₂ : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) (hle : ∀ s a, r₁ s a ≤ r₂ s a) :
    evalPolicyReturn b₀ P rHist r₁ Z γ π ≤ evalPolicyReturn b₀ P rHist r₂ Z γ π := by
  refine Summable.tsum_le_tsum (fun t ↦ ?_)
    (summable_evalStepReward b₀ P rHist r₁ Z hγ₀ hγ₁ π)
    (summable_evalStepReward b₀ P rHist r₂ Z hγ₀ hγ₁ π)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left (hle sa.1 sa.2) ENNReal.toReal_nonneg)
    (pow_nonneg hγ₀ t)

/-- Uniform upper bound `C / (1 - γ)` whenever `rEval s a ≤ C`. -/
theorem evalPolicyReturn_le_const_div (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) {C : ℝ} (hle : ∀ s a, rEval s a ≤ C) :
    evalPolicyReturn b₀ P rHist rEval Z γ π ≤ C / (1 - γ) := by
  have hstep : ∀ t : ℕ, evalStepReward b₀ P rHist rEval Z π t ≤ C := fun t ↦
    calc
      ∑ sa : S × A, (stateActionPMF b₀ P rHist Z π t sa).toReal * rEval sa.1 sa.2
        ≤ ∑ sa : S × A, (stateActionPMF b₀ P rHist Z π t sa).toReal * C :=
          Finset.sum_le_sum fun sa _ ↦
            mul_le_mul_of_nonneg_left (hle sa.1 sa.2) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsum : Summable fun t : ℕ ↦ γ ^ t * C :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C
  calc
    evalPolicyReturn b₀ P rHist rEval Z γ π
      ≤ ∑' t : ℕ, γ ^ t * C :=
        Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg hγ₀ t))
          (summable_evalStepReward b₀ P rHist rEval Z hγ₀ hγ₁ π) hsum
    _ = C / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]
        ring

/-- Shifted geometric upper bound `γ * C / (1 - γ)` when `rEval s a = 0` on `b₀.support` and
`rEval s a ≤ C` everywhere. -/
theorem evalPolicyReturn_le_gamma_mul_const_div (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) {C : ℝ}
    (hz₀ : ∀ s ∈ b₀.support, ∀ a, rEval s a = 0)
    (hle : ∀ s a, rEval s a ≤ C) :
    evalPolicyReturn b₀ P rHist rEval Z γ π ≤ γ * C / (1 - γ) := by
  have hstep0 : evalStepReward b₀ P rHist rEval Z π 0 = 0 := by
    rw [evalStepReward_def, stateActionPMF_zero]
    refine Finset.sum_eq_zero fun sa _ ↦ ?_
    by_cases hs : sa.1 ∈ b₀.support
    · rw [hz₀ sa.1 hs sa.2, mul_zero]
    · have h0 : (b₀.bind fun s₀ ↦ (Z s₀).bind fun o₀ ↦
          (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa = 0 := by
        classical
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro s₀
        by_cases hs₀ : s₀ ∈ b₀.support
        · refine mul_eq_zero_of_right _ ?_
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro o
          refine mul_eq_zero_of_right _ ?_
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro a
          by_cases heq : sa = (s₀, a)
          · subst heq; exact absurd hs₀ hs
          · simp [heq]
        · exact mul_eq_zero_of_left (not_not.mp ((PMF.mem_support_iff b₀ s₀).not.mp hs₀)) _
      simp [h0]
  have hstep : ∀ t : ℕ, evalStepReward b₀ P rHist rEval Z π t ≤ C := fun t ↦
    calc
      ∑ sa : S × A, (stateActionPMF b₀ P rHist Z π t sa).toReal * rEval sa.1 sa.2
        ≤ ∑ sa : S × A, (stateActionPMF b₀ P rHist Z π t sa).toReal * C :=
          Finset.sum_le_sum fun sa _ ↦
            mul_le_mul_of_nonneg_left (hle sa.1 sa.2) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hle_seq : ∀ t : ℕ,
      γ ^ t * evalStepReward b₀ P rHist rEval Z π t ≤ if t = 0 then 0 else γ ^ t * C := by
    intro t
    cases t with
    | zero => simp [hstep0]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hstep (k + 1)) (pow_nonneg hγ₀ (k + 1))
  have hsum : Summable fun t : ℕ ↦ if t = 0 then (0 : ℝ) else γ ^ t * C :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right |C|) fun t ↦ by
      cases t with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hγ₀ (k + 1))]
        exact le_rfl
  calc
    evalPolicyReturn b₀ P rHist rEval Z γ π
      ≤ ∑' t : ℕ, if t = 0 then (0 : ℝ) else γ ^ t * C :=
        Summable.tsum_le_tsum hle_seq (summable_evalStepReward b₀ P rHist rEval Z hγ₀ hγ₁ π) hsum
    _ = ∑' k : ℕ, γ ^ (k + 1) * C := by
        rw [Summable.tsum_eq_zero_add hsum]
        simp
    _ = γ * C / (1 - γ) := by
        simp only [pow_succ', mul_assoc, tsum_mul_left, tsum_mul_right,
          tsum_geometric_of_lt_one hγ₀ hγ₁]
        ring

/-- Finite-horizon separated return distributes over `PMF.bind` in the initial distribution. -/
lemma evalTruncatedReturn_bind {ι : Type*} [Fintype ι]
    (p : PMF ι) (f : ι → PMF S) (P : S → A → PMF S) (rHist rEval : S → A → ℝ)
    (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) :
    evalTruncatedReturn (p.bind f) P rHist rEval Z γ π n =
      ∑ x : ι, (p x).toReal * evalTruncatedReturn (f x) P rHist rEval Z γ π n := by
  have hstep : ∀ t : ℕ,
      evalStepReward (p.bind f) P rHist rEval Z π t =
        ∑ x : ι, (p x).toReal * evalStepReward (f x) P rHist rEval Z π t := fun t ↦ by
    simp only [evalStepReward_def, stateActionPMF_bind, toReal_bind_fintype_sep,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun sa _ ↦ ?_
    ring
  simp only [evalTruncatedReturn_def, hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma evalStepReward_zero [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    evalStepReward b₀ P rHist rEval Z π 0 =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal * rEval s₀ a₀ := by
  classical
  rw [evalStepReward_def]
  simp only [stateActionPMF_zero, pmf_map_eq_bind_sep, toReal_bind_fintype_sep]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [Finset.sum_eq_single (s₀, a₀)]
  · simp [mul_assoc]
  · intro sa _ hsa
    simp [PMF.pure_apply, hsa]
  · intro hsa
    exact absurd (Finset.mem_univ (s₀, a₀)) hsa

private lemma evalStepReward_succ [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    evalStepReward b₀ P rHist rEval Z π (t + 1) =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
          evalStepReward (P s₀ a₀) P rHist rEval Z (tailPolicy o₀ a₀ (rHist s₀ a₀) π) t := by
  classical
  rw [evalStepReward_def]
  simp only [stateActionPMF_succ, toReal_bind_fintype_sep, evalStepReward_def]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
  rw [Finset.sum_comm]

/-- One-step Bellman recursion for finite-horizon separated return `evalTruncatedReturn`. -/
theorem evalTruncatedReturn_succ [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) :
    evalTruncatedReturn b₀ P rHist rEval Z γ π (n + 1) =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
          (rEval s₀ a₀ + γ * evalTruncatedReturn (P s₀ a₀) P rHist rEval Z γ
            (tailPolicy o₀ a₀ (rHist s₀ a₀) π) n) := by
  induction n with
  | zero =>
    simp [evalTruncatedReturn_def, evalStepReward_zero]
  | succ n ih =>
    rw [evalTruncatedReturn_def, Finset.sum_range_succ, ← evalTruncatedReturn_def, ih,
      evalStepReward_succ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun o₀ _ ↦
      Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [evalTruncatedReturn_def, evalTruncatedReturn_def, Finset.sum_range_succ]
    ring

/-- One-step Bellman recursion for infinite-horizon separated return `evalPolicyReturn`. -/
theorem evalPolicyReturn_oneStep [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (rHist rEval : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) :
    evalPolicyReturn b₀ P rHist rEval Z γ π =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
          (rEval s₀ a₀ + γ * evalPolicyReturn (P s₀ a₀) P rHist rEval Z γ
            (tailPolicy o₀ a₀ (rHist s₀ a₀) π)) := by
  have htend_l :=
    (evalTruncatedReturn_tendsto b₀ P rHist rEval Z hγ₀ hγ₁ π).comp (tendsto_add_atTop_nat 1)
  dsimp only [Function.comp_def] at htend_l
  simp_rw [evalTruncatedReturn_succ] at htend_l
  have htend_r :
      Tendsto (fun n : ℕ ↦
        ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
          ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
            (rEval s₀ a₀ + γ * evalTruncatedReturn (P s₀ a₀) P rHist rEval Z γ
              (tailPolicy o₀ a₀ (rHist s₀ a₀) π) n))
        atTop
        (𝓝 (∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
          ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
            (rEval s₀ a₀ + γ * evalPolicyReturn (P s₀ a₀) P rHist rEval Z γ
              (tailPolicy o₀ a₀ (rHist s₀ a₀) π)))) := by
    refine tendsto_finset_sum_sep Finset.univ fun s₀ _ ↦ ?_
    refine Tendsto.const_mul _ (tendsto_finset_sum_sep Finset.univ fun o₀ _ ↦ ?_)
    refine Tendsto.const_mul _ (tendsto_finset_sum_sep Finset.univ fun a₀ _ ↦ ?_)
    refine Tendsto.const_mul _ (Tendsto.const_add _ (Tendsto.const_mul _ ?_))
    exact evalTruncatedReturn_tendsto (P s₀ a₀) P rHist rEval Z hγ₀ hγ₁ _
  exact tendsto_nhds_unique htend_l htend_r

end SeparateRewardEvaluation

lemma sum_swap_coord_obs_act {S₁ A O : Type*} [Fintype S₁] [Fintype A] [Fintype O]
    (b : S₁ → ℝ) (z : O → ℝ) (p : O → A → ℝ) (g : S₁ → A → ℝ) :
    (∑ s₁ : S₁, b s₁ * ∑ o : O, z o * ∑ a : A, p o a * g s₁ a) =
      ∑ o : O, z o * ∑ a : A, p o a * ∑ s₁ : S₁, b s₁ * g s₁ a := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
  ring

lemma sum_swap_coord_obs_act_dep {S₁ A O : Type*} [Fintype S₁] [Fintype A] [Fintype O]
    (b : S₁ → ℝ) (z : O → ℝ) (p : O → A → ℝ) (g : S₁ → O → A → ℝ) :
    (∑ s₁ : S₁, b s₁ * ∑ o : O, z o * ∑ a : A, p o a * g s₁ o a) =
      ∑ o : O, z o * ∑ a : A, p o a * ∑ s₁ : S₁, b s₁ * g s₁ o a := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
  ring

end Papers.arxiv_2407_07310
