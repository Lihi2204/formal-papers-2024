module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2407_07310.HistoryPolicies

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Full-Observability Bellman Bounds, Decoder Optimality, and Bellman Gap

Connects history-dependent POMDP policy returns (`HistoryPolicies`) to full-observability Bellman
fixed points (`ProbabilityTheory.optValue` and `ProbabilityTheory.policyValue`) for
`arXiv:2407.07310v3`:

1. **Full-observability upper bound**: `policyReturn_le_optValue` proves that for any observation
   kernel $Z : S \to \mathrm{PMF}\,O$ and any randomized history-dependent policy $\pi$,
   $V^\pi(b_0) \le \sum_s b_0(s)\,V^*(s)$.
2. **State-decoder optimality**: `policyReturn_liftPolicy_eq_policyValue` and
   `optPolicyReturn_eq_optValue_of_decoder` show that whenever $Z$ admits a decoder `dec : O → S`
   on its support, $V^*(b_0) = \sum_s b_0(s)\,V^*(s)$ and is achieved by lifting a stationary
   deterministic policy.
3. **Bellman gap performance-difference identity**: `bellmanGap`,
   `truncatedReturn_add_bellmanGap`, and `bellmanActionVal_eq_optValue_of_policyReturn_eq` show
   that any history policy attaining $\sum_s b_0(s)\,V^*(s)$ visits only zero-Bellman-gap
   state–action pairs at every epoch.

## Main declarations

* `Papers.arxiv_2407_07310.policyReturn_le_optValue`
* `Papers.arxiv_2407_07310.policyReturn_liftPolicy_eq_policyValue`
* `Papers.arxiv_2407_07310.optPolicyReturn_eq_optValue_of_decoder`
* `Papers.arxiv_2407_07310.bellmanGap`
* `Papers.arxiv_2407_07310.truncatedReturn_add_bellmanGap`
* `Papers.arxiv_2407_07310.bellmanActionVal_eq_optValue_of_policyReturn_eq`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 2, Section 3.1, and
  Appendix B.2):
  equivalence of observable fMDPs to full-state Bellman optimality in `Lemma \ref{lma1}` (i) and
  `Lemma \ref{lma2}` (i).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

private lemma pmf_map_eq_bind_bd {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

private lemma toReal_bind_fintype_bd {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

private lemma tendsto_finset_sum_bd {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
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

section DecoderOptimality

variable {S A O : Type*} [Fintype S] [Fintype A]

private lemma truncatedReturn_le_optBellmanOp_iterate [Finite O] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    ∀ (n : ℕ) (b₀ : PMF S) (π : RandHistoryPolicy A O),
      truncatedReturn b₀ P r Z γ π n ≤
        ∑ s₀ : S, (b₀ s₀).toReal * ((optBellmanOp P r γ)^[n] 0 s₀)
  | 0, _, _ => by simp
  | n + 1, b₀, π => by
    classical
    let instFintypeO : Fintype O := Fintype.ofFinite O
    rw [truncatedReturn_succ, Function.iterate_succ_apply']
    refine Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have ho₀ : ∀ o₀ : O,
        (∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
          (r s₀ a₀ + γ * truncatedReturn (P s₀ a₀) P r Z γ
            (tailPolicy o₀ a₀ (r s₀ a₀) π) n)) ≤
        optBellmanOp P r γ ((optBellmanOp P r γ)^[n] 0) s₀ := by
      intro o₀
      calc
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
            (r s₀ a₀ + γ * truncatedReturn (P s₀ a₀) P r Z γ (tailPolicy o₀ a₀ (r s₀ a₀) π) n)
          ≤ ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
              bellmanActionVal P r γ ((optBellmanOp P r γ)^[n] 0) s₀ a₀ := by
            refine Finset.sum_le_sum fun a₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [bellmanActionVal_def]
            have hrec := truncatedReturn_le_optBellmanOp_iterate P r Z hγ₀ n (P s₀ a₀)
              (tailPolicy o₀ a₀ (r s₀ a₀) π)
            gcongr
        _ ≤ ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
              optBellmanOp P r γ ((optBellmanOp P r γ)^[n] 0) s₀ := by
            refine Finset.sum_le_sum fun a₀ _ ↦
              mul_le_mul_of_nonneg_left (bellmanActionVal_le_optBellmanOp _ _ _ _ _ _)
                ENNReal.toReal_nonneg
        _ = optBellmanOp P r γ ((optBellmanOp P r γ)^[n] 0) s₀ := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc
      ∑ o₀ : O, (Z s₀ o₀).toReal *
          ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
            (r s₀ a₀ + γ * truncatedReturn (P s₀ a₀) P r Z γ (tailPolicy o₀ a₀ (r s₀ a₀) π) n)
        ≤ ∑ o₀ : O, (Z s₀ o₀).toReal *
            optBellmanOp P r γ ((optBellmanOp P r γ)^[n] 0) s₀ :=
          Finset.sum_le_sum fun o₀ _ ↦ mul_le_mul_of_nonneg_left (ho₀ o₀) ENNReal.toReal_nonneg
      _ = optBellmanOp P r γ ((optBellmanOp P r γ)^[n] 0) s₀ := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Universal full-observability upper bound: for any observation kernel `Z : S → PMF O` and any
history policy `π`, the expected discounted return is at most `∑ s, b₀(s) * optValue(s)`. -/
theorem policyReturn_le_optValue [Finite O] [Nonempty A]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RandHistoryPolicy A O) :
    policyReturn b₀ P r Z γ π ≤
      ∑ s : S, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s := by
  let instFintypeO : Fintype O := Fintype.ofFinite O
  have htend_lhs := truncatedReturn_tendsto_policyReturn b₀ P r Z hγ₀ hγ₁ π
  have htend_iter :
      Tendsto (fun n ↦ (optBellmanOp P r γ)^[n] 0) atTop (𝓝 (optValue P r hγ₀ hγ₁)) := by
    rw [optValue_def]
    exact (contractingWith_optBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint 0
  have htend_rhs :
      Tendsto (fun n ↦ ∑ s : S, (b₀ s).toReal * ((optBellmanOp P r γ)^[n] 0 s))
        atTop (𝓝 (∑ s : S, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s)) := by
    refine tendsto_finset_sum_bd Finset.univ fun s _ ↦ ?_
    exact (continuous_apply s |>.tendsto _ |>.comp htend_iter).const_mul (b₀ s).toReal
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs
    fun n ↦ truncatedReturn_le_optBellmanOp_iterate P r Z hγ₀ n b₀ π

/-- If `dec : O → S` decodes observations on the support of `Z`, lifting a stationary deterministic
policy `d : S → A` achieves exact stationary policy return `∑ s, b₀(s) * policyValue d s`. -/
theorem policyReturn_liftPolicy_eq_policyValue [Finite O]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (dec : O → S)
    (hdec : ∀ s o, o ∈ (Z s).support → dec o = s) (d : S → A) :
    policyReturn b₀ P r Z γ (liftPolicy dec d) =
      ∑ s : S, (b₀ s).toReal * policyValue P r hγ₀ hγ₁ d s := by
  classical
  let instFintypeO : Fintype O := Fintype.ofFinite O
  have htrunc : ∀ (n : ℕ) (b : PMF S),
      truncatedReturn b P r Z γ (liftPolicy dec d) n =
        ∑ s : S, (b s).toReal * ((policyBellmanOp P r γ d)^[n] 0 s) := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      rw [truncatedReturn_succ, Function.iterate_succ_apply']
      refine Finset.sum_congr rfl fun s _ ↦ congrArg ((b s).toReal * ·) ?_
      have ho : ∀ o : O, (Z s o).toReal *
          (∑ a : A, (liftPolicy dec d 0 (initObs o) a).toReal *
            (r s a + γ * truncatedReturn (P s a) P r Z γ
              (tailPolicy o a (r s a) (liftPolicy dec d)) n)) =
          (Z s o).toReal * policyBellmanOp P r γ d ((policyBellmanOp P r γ d)^[n] 0) s := by
        intro o
        by_cases ho_supp : o ∈ (Z s).support
        · have hds : dec o = s := hdec s o ho_supp
          simp only [tailPolicy_liftPolicy, ih, policyBellmanOp_apply, bellmanActionVal_def]
          rw [Finset.sum_eq_single (d s)]
          · simp [liftPolicy_apply, hds]
          · intro a _ ha
            simp [liftPolicy_apply, hds, PMF.pure_apply, ha]
          · intro ha
            exact absurd (Finset.mem_univ (d s)) ha
        · have hzero : Z s o = 0 := by simpa [PMF.mem_support_iff] using ho_supp
          simp [hzero]
      rw [Finset.sum_congr rfl fun o _ ↦ ho o, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have htend_lhs := truncatedReturn_tendsto_policyReturn b₀ P r Z hγ₀ hγ₁ (liftPolicy dec d)
  have htend_iter :
      Tendsto (fun n ↦ (policyBellmanOp P r γ d)^[n] 0) atTop
        (𝓝 (policyValue P r hγ₀ hγ₁ d)) := by
    rw [policyValue_def]
    exact (contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).tendsto_iterate_fixedPoint 0
  have htend_rhs :
      Tendsto (fun n ↦ ∑ s : S, (b₀ s).toReal * ((policyBellmanOp P r γ d)^[n] 0 s))
        atTop (𝓝 (∑ s : S, (b₀ s).toReal * policyValue P r hγ₀ hγ₁ d s)) := by
    refine tendsto_finset_sum_bd Finset.univ fun s _ ↦ ?_
    exact (continuous_apply s |>.tendsto _ |>.comp htend_iter).const_mul (b₀ s).toReal
  have htrunc_b₀ : truncatedReturn b₀ P r Z γ (liftPolicy dec d) =
      fun n ↦ ∑ s : S, (b₀ s).toReal * ((policyBellmanOp P r γ d)^[n] 0 s) :=
    funext fun n ↦ htrunc n b₀
  rw [htrunc_b₀] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- If `Z` admits a state decoder on its support, the optimal history-policy return equals the
full-observability Bellman optimal value `∑ s, b₀(s) * optValue(s)` and is attained by a
deterministic history policy. -/
theorem optPolicyReturn_eq_optValue_of_decoder [Finite O] [Nonempty A]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (dec : O → S)
    (hdec : ∀ s o, o ∈ (Z s).support → dec o = s) :
    optPolicyReturn b₀ P r Z γ =
      ∑ s : S, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s := by
  rw [optPolicyReturn_def]
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P r hγ₀ hγ₁
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨π, rfl⟩
    exact policyReturn_le_optValue b₀ P r Z hγ₀ hγ₁ π
  · refine le_csSup ?_ ⟨liftPolicy dec d, ?_⟩
    · refine ⟨∑ s : S, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s, ?_⟩
      rintro _ ⟨π, rfl⟩
      exact policyReturn_le_optValue b₀ P r Z hγ₀ hγ₁ π
    · dsimp only
      rw [policyReturn_liftPolicy_eq_policyValue b₀ P r Z hγ₀ hγ₁ dec hdec d, hd]

end DecoderOptimality

section BellmanGapSection

variable {S A O : Type*} [Fintype S] [Fintype A]

private lemma sum_toReal_stateDist (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) (v : S → ℝ) :
    (∑ s : S, (stateDist b₀ P r Z π t s).toReal * v s) =
      ∑ sa : S × A, (stateActionPMF b₀ P r Z π t sa).toReal * v sa.1 := by
  classical
  rw [stateDist_def, pmf_map_eq_bind_bd]
  simp only [toReal_bind_fintype_bd, PMF.pure_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [Finset.sum_eq_single sa.1]
  · simp
  · intro s _ hs
    simp [hs]
  · intro h
    exact absurd (Finset.mem_univ sa.1) h

private lemma sum_toReal_stateDist_succ (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) (v : S → ℝ) :
    (∑ s' : S, (stateDist b₀ P r Z π (t + 1) s').toReal * v s') =
      ∑ sa : S × A, (stateActionPMF b₀ P r Z π t sa).toReal *
        ∑ s' : S, (P sa.1 sa.2 s').toReal * v s' := by
  rw [stateDist_succ]
  simp only [toReal_bind_fintype_bd, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Bellman optimality gap $V^*(s) - Q^*(s, a) \ge 0$ at state `s` and action `a`. -/
noncomputable def bellmanGap [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : ℝ :=
  optValue P r hγ₀ hγ₁ s - bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a

lemma bellmanGap_def [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    bellmanGap P r hγ₀ hγ₁ s a =
      optValue P r hγ₀ hγ₁ s - bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a := rfl

lemma bellmanGap_nonneg [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    0 ≤ bellmanGap P r hγ₀ hγ₁ s a := by
  rw [bellmanGap_def, sub_nonneg]
  calc
    bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a
      ≤ optBellmanOp P r γ (optValue P r hγ₀ hγ₁) s :=
        bellmanActionVal_le_optBellmanOp P r γ (optValue P r hγ₀ hγ₁) s a
    _ = optValue P r hγ₀ hγ₁ s := by rw [optBellmanOp_optValue]

/-- Finite-horizon performance-difference identity: the gap between full-observability optimal
return and $n$-step discounted return decomposes into the discounted sum of Bellman optimality gaps
plus the terminal discounted value. -/
theorem truncatedReturn_add_bellmanGap [Nonempty A]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RandHistoryPolicy A O) :
    ∀ n : ℕ,
      truncatedReturn b₀ P r Z γ π n +
        (∑ t ∈ Finset.range n, γ ^ t * ∑ sa : S × A,
          (stateActionPMF b₀ P r Z π t sa).toReal * bellmanGap P r hγ₀ hγ₁ sa.1 sa.2) +
        γ ^ n * (∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀ hγ₁ s) =
      ∑ s : S, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s
  | 0 => by simp
  | n + 1 => by
    have ih := truncatedReturn_add_bellmanGap b₀ P r Z hγ₀ hγ₁ π n
    rw [truncatedReturn_def, Finset.sum_range_succ, ← truncatedReturn_def,
      Finset.sum_range_succ]
    have hstep :
        stepExpectedReward b₀ P r Z π n +
          (∑ sa : S × A,
            (stateActionPMF b₀ P r Z π n sa).toReal * bellmanGap P r hγ₀ hγ₁ sa.1 sa.2) =
        (∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀ hγ₁ s) -
          γ * (∑ s' : S, (stateDist b₀ P r Z π (n + 1) s').toReal *
            optValue P r hγ₀ hγ₁ s') := by
      rw [stepExpectedReward_def, sum_toReal_stateDist, sum_toReal_stateDist_succ]
      simp only [bellmanGap_def, bellmanActionVal_def, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have hpull :
          (∑ x : S × A, ((stateActionPMF b₀ P r Z π n) x).toReal *
            (γ * ∑ x_1 : S, ((P x.1 x.2) x_1).toReal * optValue P r hγ₀ hγ₁ x_1)) =
          γ * ∑ x : S × A, ((stateActionPMF b₀ P r Z π n) x).toReal *
            ∑ x_1 : S, ((P x.1 x.2) x_1).toReal * optValue P r hγ₀ hγ₁ x_1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hpull]
      ring
    have hmul :
        γ ^ n * stepExpectedReward b₀ P r Z π n +
          γ ^ n * (∑ sa : S × A,
            (stateActionPMF b₀ P r Z π n sa).toReal * bellmanGap P r hγ₀ hγ₁ sa.1 sa.2) =
        γ ^ n * (∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀ hγ₁ s) -
          γ ^ (n + 1) * (∑ s' : S, (stateDist b₀ P r Z π (n + 1) s').toReal *
            optValue P r hγ₀ hγ₁ s') := by
      rw [← mul_add, hstep, pow_succ']
      ring
    linarith

/-- Any history-dependent policy attaining the full-observability optimal return (with `0 < γ < 1`)
only visits state-action pairs `(s, a)` with zero Bellman optimality gap. -/
theorem bellmanActionVal_eq_optValue_of_policyReturn_eq [Nonempty A]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (π : RandHistoryPolicy A O)
    (hopt : policyReturn b₀ P r Z γ π =
      ∑ s : S, (b₀ s).toReal * optValue P r hγ₀.le hγ₁ s)
    (t : ℕ) {s : S} {a : A} (hsa : (s, a) ∈ (stateActionPMF b₀ P r Z π t).support) :
    bellmanActionVal P r γ (optValue P r hγ₀.le hγ₁) s a =
      optValue P r hγ₀.le hγ₁ s := by
  let gapStep : ℕ → ℝ := fun k ↦
    γ ^ k * ∑ sa : S × A,
      (stateActionPMF b₀ P r Z π k sa).toReal * bellmanGap P r hγ₀.le hγ₁ sa.1 sa.2
  have hgapStep_nonneg : ∀ k : ℕ, 0 ≤ gapStep k := fun k ↦
    mul_nonneg (pow_nonneg hγ₀.le k) (Finset.sum_nonneg fun sa _ ↦
      mul_nonneg ENNReal.toReal_nonneg (bellmanGap_nonneg P r hγ₀.le hγ₁ sa.1 sa.2))
  have hbound_n : ∀ n : ℕ, t < n →
      gapStep t ≤ (∑ s : S, (b₀ s).toReal * optValue P r hγ₀.le hγ₁ s) -
        truncatedReturn b₀ P r Z γ π n -
        γ ^ n * (∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀.le hγ₁ s) := by
    intro n htn
    have hsingle : gapStep t ≤ ∑ k ∈ Finset.range n, gapStep k :=
      Finset.single_le_sum (fun k _ ↦ hgapStep_nonneg k) (Finset.mem_range.mpr htn)
    linarith [truncatedReturn_add_bellmanGap b₀ P r Z hγ₀.le hγ₁ π n]
  have hbound_tail : ∀ n : ℕ,
      |∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀.le hγ₁ s| ≤
        ∑ s : S, |optValue P r hγ₀.le hγ₁ s| := fun n ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have h1 : (stateDist b₀ P r Z π n s').toReal ≤ 1 := by
      simpa [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ s')
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  set M : ℝ := ∑ s : S, |optValue P r hγ₀.le hγ₁ s|
  have htend_zero : Tendsto (fun n : ℕ ↦ γ ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const M
  have htend_term :
      Tendsto (fun n : ℕ ↦
        γ ^ n * (∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀.le hγ₁ s))
        atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_zero
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le n)]
    exact mul_le_mul_of_nonneg_left (hbound_tail n) (pow_nonneg hγ₀.le n)
  have htend_rhs :
      Tendsto (fun n : ℕ ↦
        (∑ s : S, (b₀ s).toReal * optValue P r hγ₀.le hγ₁ s) -
          truncatedReturn b₀ P r Z γ π n -
          γ ^ n * (∑ s : S, (stateDist b₀ P r Z π n s).toReal * optValue P r hγ₀.le hγ₁ s))
        atTop (𝓝 ((∑ s : S, (b₀ s).toReal * optValue P r hγ₀.le hγ₁ s) -
          policyReturn b₀ P r Z γ π - 0)) :=
    (tendsto_const_nhds.sub (truncatedReturn_tendsto_policyReturn b₀ P r Z hγ₀.le hγ₁ π)).sub
      htend_term
  have hgap_nonpos : gapStep t ≤ 0 := by
    have hle := ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨t + 1, fun n hn ↦ hbound_n n hn⟩)
    linarith
  have hgap_zero : gapStep t = 0 := le_antisymm hgap_nonpos (hgapStep_nonneg t)
  have hsum_zero :
      (∑ sa : S × A,
        (stateActionPMF b₀ P r Z π t sa).toReal * bellmanGap P r hγ₀.le hγ₁ sa.1 sa.2) = 0 :=
    (mul_eq_zero.mp hgap_zero).resolve_left (pow_ne_zero t hγ₀.ne')
  have hterm_zero :
      (stateActionPMF b₀ P r Z π t (s, a)).toReal * bellmanGap P r hγ₀.le hγ₁ s a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun sa _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (bellmanGap_nonneg P r hγ₀.le hγ₁ sa.1 sa.2))).mp hsum_zero (s, a) (Finset.mem_univ _)
  have hpos : 0 < (stateActionPMF b₀ P r Z π t (s, a)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsa) (PMF.apply_ne_top _ _)
  have hbg : bellmanGap P r hγ₀.le hγ₁ s a = 0 :=
    (mul_eq_zero.mp hterm_zero).resolve_left hpos.ne'
  rw [bellmanGap_def] at hbg
  linarith

end BellmanGapSection

end Papers.arxiv_2407_07310
