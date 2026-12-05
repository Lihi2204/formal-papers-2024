module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operating Characteristics and Fisher's Exact Test for Two-Arm Clinical Trials

This module formalizes the predecessor path-weight recursion, history-level likelihood projection,
Fisher's exact test bridged to the canonical `TauCeti.Probability.hypergeometricWeight`
distribution, equal randomization (`equalRandomizationPolicy`), and the four clinical-trial
operating characteristics (patient benefit, rejection rate, bias, and mean squared error) studied
in `arXiv:2401.15694v1`, proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.pathWeight_succ_eq_sum_predecessors`: Predecessor-state recursion for
  policy path weights $g_t^\pi(\boldsymbol{x}_t)$.
* `Papers.arxiv_2401_15694.stepIncrement`, `Papers.arxiv_2401_15694.historyPolicyWeight`,
  `Papers.arxiv_2401_15694.historyProb`,
  `Papers.arxiv_2401_15694.sum_historyPolicyWeight_eq_pathWeight`,
  `Papers.arxiv_2401_15694.sum_historyProb_eq_stateProb`: Trial-history probability distribution
  and exact projection onto Markov state probabilities via summary counts.
* `Papers.arxiv_2401_15694.fisherProb`,
  `Papers.arxiv_2401_15694.fisherProb_eq_hypergeometricWeight_toReal`,
  `Papers.arxiv_2401_15694.fisherStatistic`, `Papers.arxiv_2401_15694.fisherStatisticLiteral`:
  Hypergeometric table probability, canonical `TauCeti` bridge, conditional Fisher $p$-value
  statistic, and literal unconditioned display.
* `Papers.arxiv_2401_15694.equalRandomizationPolicy`,
  `Papers.arxiv_2401_15694.pathWeight_equalRandomizationPolicy`: Equal randomization policy
  $\pi(\boldsymbol{x}) = 1/2$ and its binomial-product path weight.
* `Papers.arxiv_2401_15694.patientBenefit`, `Papers.arxiv_2401_15694.rejectionRate`,
  `Papers.arxiv_2401_15694.rejectionRate_equalRandomizationPolicy_le_of_eq`,
  `Papers.arxiv_2401_15694.thetaHat`, `Papers.arxiv_2401_15694.bias`,
  `Papers.arxiv_2401_15694.biasLiteral`, `Papers.arxiv_2401_15694.meanSquaredError`:
  Trial operating characteristics and exactness ($\le \alpha$) of Fisher's exact test under equal
  randomization and $H_0 : \theta_{\mathrm{C}} = \theta_{\mathrm{D}}$.

## Source correspondence

* Section 2.1 (`CMDP_for_RA_binary_arxiv.tex`, lines 237–258) and Section 3.2
  (`\label{eqn:defGcoefs}`, lines 450–461): `pathWeight_succ_eq_sum_predecessors`,
  `historyPolicyWeight`, `historyProb`, `sum_historyProb_eq_one`,
  `sum_historyPolicyWeight_eq_pathWeight`, `sum_historyProb_eq_stateProb`.
* Section 2.2 (`\label{sect:ocs}`, lines 263–286): `fisherProb`,
  `fisherProb_eq_hypergeometricWeight_toReal`, `fisherStatistic`, `fisherStatisticLiteral`,
  `equalRandomizationPolicy`, `patientBenefit`, `rejectionRate`,
  `rejectionRate_equalRandomizationPolicy_le_of_eq`, `thetaHat`, `bias`, `biasLiteral`,
  `meanSquaredError`.

## Formalization Notes

* In Section 2.2 (`CMDP_for_RA_binary_arxiv.tex`, line 266), the displayed formula for
  $\mathcal{T}$ sums $P(\boldsymbol{x}'_n)$ over all $\boldsymbol{x}'_n \in \mathcal{X}_n$ with
  $P(\boldsymbol{x}'_n) \le P(\boldsymbol{x}_n)$ without conditioning on the marginal totals
  $(n_{\mathrm{C}}(\boldsymbol{x}_n), s(\boldsymbol{x}_n))$ required by Fisher's exact test
  (Agresti 1992). Both `fisherStatistic` (conditioned) and `fisherStatisticLiteral`
  (unconditioned) are formalized, together with the $n = 1$ witness
  `fisherStatisticLiteral_one_deltaSuccess_C` showing the unconditioned sum equals $4 > 1$.
* In Section 2.2 (`CMDP_for_RA_binary_arxiv.tex`, line 277), the displayed bias formula writes
  $\mathbb{E}^\pi_{\boldsymbol{\theta}}[\hat{\theta}_{\mathrm{D}}(\boldsymbol{X}_n) -
  \hat{\theta}_{\mathrm{C}}(\boldsymbol{X}_n)] - \theta_{\mathrm{D}} - \theta_{\mathrm{C}}$
  without parentheses around $\theta_{\mathrm{D}} - \theta_{\mathrm{C}}$ (contrast lines 282 and
  284). Both `bias` (parenthesized) and `biasLiteral` (unparenthesized) are formalized, together
  with `bias_one_half_equalRandomizationPolicy` ($= 0$) and
  `biasLiteral_one_half_equalRandomizationPolicy` ($= -1$).
-/

public section

namespace Papers.arxiv_2401_15694

/-! ### 1. Predecessor Path-Weight Recursion and History Projection -/

private lemma eq_add_iff_le_and_eq_sub_armCounts (xNext x d : ArmCounts) :
    xNext = x + d ↔ d ≤ xNext ∧ x = xNext - d := by
  rw [le_def]
  simp only [ArmCounts.ext_iff, add_sC, add_sD, add_nC, add_nD, sub_sC, sub_sD, sub_nC, sub_nD]
  omega

private lemma sum_stateSpaceAt_ite_eq_add (π : MarkovPolicy) (t : ℕ) (xNext d : ArmCounts)
    (a : Arm) :
    ∑ x ∈ stateSpaceAt t,
      (if xNext = x + d then pathWeight π t x * actionAllocationProb π x a else 0) =
    if d ≤ xNext then
      pathWeight π t (xNext - d) * actionAllocationProb π (xNext - d) a
    else 0 := by
  by_cases hd : d ≤ xNext
  · simp only [hd, ↓reduceIte]
    have hcongr : ∀ x ∈ stateSpaceAt t,
        (if xNext = x + d then pathWeight π t x * actionAllocationProb π x a else 0) =
          if x = xNext - d then pathWeight π t x * actionAllocationProb π x a else 0 := by
      intro x _
      simp only [eq_add_iff_le_and_eq_sub_armCounts, hd, true_and]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    by_cases hmem : xNext - d ∈ stateSpaceAt t
    · simp [hmem]
    · simp [hmem, pathWeight_eq_zero_of_not_mem π hmem]
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero (fun x _ ↦ ?_)
    have hne : xNext ≠ x + d := fun h ↦ hd ((eq_add_iff_le_and_eq_sub_armCounts _ _ _).mp h).1
    simp [hne]

/-- Predecessor-state recursion for policy path weights: $g_{t+1}^\pi(\boldsymbol{x}_{t+1})$ sums
$g_t^\pi(\boldsymbol{x}_{t+1} - \partial\boldsymbol{x}_a)$ times the arm-$a$ allocation
probability over both arms $a \in \{\mathrm{C}, \mathrm{D}\}$ and step increments
$\partial\boldsymbol{x}_a \in \{\partial\boldsymbol{s}_a, \partial\boldsymbol{f}_a\}$ dominated by
$\boldsymbol{x}_{t+1}$. -/
theorem pathWeight_succ_eq_sum_predecessors (π : MarkovPolicy) (t : ℕ) (xNext : ArmCounts) :
    pathWeight π (t + 1) xNext =
      ∑ a : Arm,
        ((if deltaSuccess a ≤ xNext then
            pathWeight π t (xNext - deltaSuccess a) *
              actionAllocationProb π (xNext - deltaSuccess a) a
          else 0) +
         (if deltaFailure a ≤ xNext then
            pathWeight π t (xNext - deltaFailure a) *
              actionAllocationProb π (xNext - deltaFailure a) a
          else 0)) := by
  rw [pathWeight_succ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  have hsplit : ∀ x ∈ stateSpaceAt t,
      (if xNext = x + deltaSuccess a ∨ xNext = x + deltaFailure a then
        pathWeight π t x * actionAllocationProb π x a
      else 0) =
      (if xNext = x + deltaSuccess a then pathWeight π t x * actionAllocationProb π x a else 0) +
      (if xNext = x + deltaFailure a then pathWeight π t x * actionAllocationProb π x a else 0) :=
    fun x _ ↦ by
      have hne := add_deltaSuccess_ne_add_deltaFailure x a
      by_cases hs : xNext = x + deltaSuccess a
      · subst hs; simp [hne]
      · by_cases hf : xNext = x + deltaFailure a
        · subst hf; simp [hs]
        · simp [hs, hf]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    sum_stateSpaceAt_ite_eq_add, sum_stateSpaceAt_ite_eq_add]

/-- Summary-count increment associated with a single trial step $(a, y)$, equal to
$\partial\boldsymbol{s}_a$ on success (`y = true`) and $\partial\boldsymbol{f}_a$ on failure
(`y = false`). -/
def stepIncrement (s : TrialStep) : ArmCounts :=
  if s.2 then deltaSuccess s.1 else deltaFailure s.1

theorem stepIncrement_def (s : TrialStep) :
    stepIncrement s = if s.2 then deltaSuccess s.1 else deltaFailure s.1 := by rfl

@[simp, grind =]
theorem stepIncrement_true (a : Arm) : stepIncrement (a, true) = deltaSuccess a := by rfl

@[simp, grind =]
theorem stepIncrement_false (a : Arm) : stepIncrement (a, false) = deltaFailure a := by rfl

/-- Appending a participant step $s$ to history $h$ increments `historyToCounts` by
`stepIncrement s`. -/
@[simp]
theorem historyToCounts_cons (s : TrialStep) (h : History) :
    historyToCounts (s :: h) = historyToCounts h + stepIncrement s := by
  ext <;> rcases s with ⟨_ | _, _ | _⟩ <;> simp

/-- Product of sequential policy allocation probabilities along a trial history
$h \in \mathcal{H}$ under a history-dependent response-adaptive procedure
$\pi_{\mathrm{hist}}$. -/
def historyPolicyWeight (π_hist : HistoryPolicy) : History → ℝ
  | [] => 1
  | s :: h =>
    historyPolicyWeight π_hist h *
      ((π_hist h) ^ (armIndicator s.1) * (1 - π_hist h) ^ (1 - armIndicator s.1))

@[simp, grind =]
theorem historyPolicyWeight_nil (π_hist : HistoryPolicy) :
    historyPolicyWeight π_hist [] = 1 := by rfl

@[simp, grind =]
theorem historyPolicyWeight_cons (π_hist : HistoryPolicy) (s : TrialStep) (h : History) :
    historyPolicyWeight π_hist (s :: h) =
      historyPolicyWeight π_hist h *
        ((π_hist h) ^ (armIndicator s.1) * (1 - π_hist h) ^ (1 - armIndicator s.1)) := by rfl

/-- Nonnegativity of `historyPolicyWeight` for any admissible history policy with $p \le 1$. -/
theorem historyPolicyWeight_nonneg {p : ℝ} {π_hist : HistoryPolicy}
    (hp : p ≤ 1) (hπ : IsAdmissibleHistoryPolicy p π_hist) (h : History) :
    0 ≤ historyPolicyWeight π_hist h := by
  induction h with
  | nil => simp
  | cons s h ih =>
    have hh := (isAdmissibleHistoryPolicy_iff p π_hist).mp hπ h
    have h0 : 0 ≤ π_hist h := by linarith
    have h1 : 0 ≤ 1 - π_hist h := by linarith
    rw [historyPolicyWeight_cons]
    exact mul_nonneg ih (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h1 _))

/-- Probability of observing exact trial history $h \in \mathcal{H}_t$ under arm parameters
$\boldsymbol{\theta}$ and history-dependent policy $\pi_{\mathrm{hist}}$. -/
def historyProb (θ : Param) (π_hist : HistoryPolicy) (h : History) : ℝ :=
  historyPolicyWeight π_hist h * bernoulliLikelihood θ (historyToCounts h)

theorem historyProb_def (θ : Param) (π_hist : HistoryPolicy) (h : History) :
    historyProb θ π_hist h =
      historyPolicyWeight π_hist h * bernoulliLikelihood θ (historyToCounts h) := by rfl

@[simp]
theorem historyProb_nil (θ : Param) (π_hist : HistoryPolicy) :
    historyProb θ π_hist [] = 1 := by
  simp [historyProb_def]

/-- Nonnegativity of `historyProb` for $\boldsymbol{\theta} \in [0, 1]^2$ and admissible
$\pi_{\mathrm{hist}}$ with $p \le 1$. -/
theorem historyProb_nonneg {θ : Param} {p : ℝ} {π_hist : HistoryPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissibleHistoryPolicy p π_hist) (h : History) :
    0 ≤ historyProb θ π_hist h := by
  rw [historyProb_def]
  exact mul_nonneg (historyPolicyWeight_nonneg hp hπ h) (bernoulliLikelihood_nonneg hθ _)

private lemma sum_bool {M : Type*} [AddCommMonoid M] (g : Bool → M) :
    ∑ b : Bool, g b = g true + g false := by
  change ∑ b ∈ ({true, false} : Finset Bool), g b = g true + g false
  simp

private lemma sum_trialStep {M : Type*} [AddCommMonoid M] (f : TrialStep → M) :
    ∑ s : TrialStep, f s = f (.C, true) + f (.C, false) + (f (.D, true) + f (.D, false)) := by
  rw [Fintype.sum_prod_type, sum_arm, sum_bool, sum_bool]

private lemma sum_historySpaceAt_succ {M : Type*} [AddCommMonoid M] (t : ℕ) (f : History → M) :
    ∑ h ∈ historySpaceAt (t + 1), f h =
      ∑ h ∈ historySpaceAt t, ∑ s : TrialStep, f (s :: h) := by
  rw [historySpaceAt_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun h _ ↦ ?_)
    rw [Finset.sum_image]
    intro s₁ _ s₂ _ heq
    exact (List.cons.inj heq).1
  · intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr (fun x hx₁ hx₂ ↦ ?_)
    rcases Finset.mem_image.mp hx₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨s₂, _, heq⟩
    exact hne (List.cons.inj heq).2.symm

/-- At every decision epoch $t$, trial history probabilities sum to $1$ over $\mathcal{H}_t$. -/
theorem sum_historyProb_eq_one (θ : Param) (π_hist : HistoryPolicy) (t : ℕ) :
    ∑ h ∈ historySpaceAt t, historyProb θ π_hist h = 1 := by
  induction t with
  | zero => simp [historySpaceAt_zero]
  | succ t ih =>
    rw [sum_historySpaceAt_succ]
    have hstep : ∀ h ∈ historySpaceAt t,
        ∑ s : TrialStep, historyProb θ π_hist (s :: h) = historyProb θ π_hist h := by
      intro h _
      have hmem := mem_stateSpaceAt.mp (historyToCounts_mem_stateSpaceAt h)
      rw [sum_trialStep]
      simp only [historyProb_def, historyPolicyWeight_cons, historyToCounts_cons,
        stepIncrement_true, stepIncrement_false, armIndicator_C, armIndicator_D,
        bernoulliLikelihood_add_deltaSuccess,
        bernoulliLikelihood_add_deltaFailure θ _ hmem.1 hmem.2.1]
      ring
    rw [Finset.sum_congr rfl hstep, ih]

/-- Summing `historyPolicyWeight` over all length-$t$ histories mapping to summary state
$\boldsymbol{x}$ recovers `pathWeight π t x` for any Markov policy $\pi$. -/
theorem sum_historyPolicyWeight_eq_pathWeight (π : MarkovPolicy) (t : ℕ) (x : ArmCounts) :
    ∑ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = x),
      historyPolicyWeight (fun h ↦ π (historyToCounts h)) h =
    pathWeight π t x := by
  induction t generalizing x with
  | zero =>
    rw [historySpaceAt_zero, pathWeight_zero, Finset.filter_singleton]
    simp only [historyToCounts_nil, eq_comm (a := initialCounts)]
    split_ifs <;> simp
  | succ t ih =>
    rw [Finset.sum_filter, sum_historySpaceAt_succ]
    have hmaps : ∀ h ∈ historySpaceAt t, historyToCounts h ∈ stateSpaceAt t := by
      intro h hh
      rw [← mem_historySpaceAt.mp hh]
      exact historyToCounts_mem_stateSpaceAt h
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, pathWeight_succ]
    refine Finset.sum_congr rfl (fun xPrev _ ↦ ?_)
    have hinner : ∀ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = xPrev),
        (∑ s : TrialStep,
          if historyToCounts (s :: h) = x then
            historyPolicyWeight (fun h' ↦ π (historyToCounts h')) (s :: h)
          else 0) =
        historyPolicyWeight (fun h' ↦ π (historyToCounts h')) h *
          ∑ a : Arm,
            if x = xPrev + deltaSuccess a ∨ x = xPrev + deltaFailure a then
              actionAllocationProb π xPrev a
            else 0 := by
      intro h hh
      have hxPrev : historyToCounts h = xPrev := (Finset.mem_filter.mp hh).2
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ ↦ ?_)
      rw [sum_bool]
      simp only [historyToCounts_cons, hxPrev, historyPolicyWeight_cons,
        stepIncrement_true, stepIncrement_false, ← actionAllocationProb_def]
      have hne := add_deltaSuccess_ne_add_deltaFailure xPrev a
      by_cases hs : x = xPrev + deltaSuccess a
      · subst hs
        simp only [↓reduceIte, true_or, hne.symm, add_zero]
      · by_cases hf : x = xPrev + deltaFailure a
        · subst hf
          simp only [Ne.symm hs, hs, ↓reduceIte, or_true, zero_add]
        · simp only [Ne.symm hs, Ne.symm hf, hs, hf, or_self, ↓reduceIte, add_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ih xPrev, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    split_ifs <;> ring

/-- Under a Markov policy $\pi$, summing `historyProb` over all length-$t$ histories with summary
counts $\boldsymbol{x}$ yields `stateProb θ π t x`. -/
theorem sum_historyProb_eq_stateProb (θ : Param) (π : MarkovPolicy) (t : ℕ) (x : ArmCounts) :
    ∑ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = x),
      historyProb θ (fun h ↦ π (historyToCounts h)) h =
    stateProb θ π t x := by
  have hcongr : ∀ h ∈ (historySpaceAt t).filter (fun h ↦ historyToCounts h = x),
      historyProb θ (fun h' ↦ π (historyToCounts h')) h =
        historyPolicyWeight (fun h' ↦ π (historyToCounts h')) h * bernoulliLikelihood θ x := by
    intro h hh
    rw [historyProb_def, (Finset.mem_filter.mp hh).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
    sum_historyPolicyWeight_eq_pathWeight, stateProb_eq_pathWeight_mul_bernoulliLikelihood]

/-! ### 2. Fisher's Exact Test and Canonical Hypergeometric Bridge -/

/-- Hypergeometric table probability
$P(\boldsymbol{x}_n) = \binom{n_{\mathrm{C}}(\boldsymbol{x}_n)}{s_{\mathrm{C}}(\boldsymbol{x}_n)}
\binom{n_{\mathrm{D}}(\boldsymbol{x}_n)}{s_{\mathrm{D}}(\boldsymbol{x}_n)} /
\binom{n}{s(\boldsymbol{x}_n)}$ for Fisher's exact test at horizon $n$. -/
noncomputable def fisherProb (n : ℕ) (x : ArmCounts) : ℝ :=
  ((x.nC.choose x.sC * x.nD.choose x.sD : ℕ) : ℝ) / (n.choose x.totalSuccesses : ℝ)

theorem fisherProb_def (n : ℕ) (x : ArmCounts) :
    fisherProb n x =
      ((x.nC.choose x.sC * x.nD.choose x.sD : ℕ) : ℝ) / (n.choose x.totalSuccesses : ℝ) := by
  rfl

/-- Hypergeometric table probabilities `fisherProb n x` are nonnegative. -/
theorem fisherProb_nonneg (n : ℕ) (x : ArmCounts) : 0 ≤ fisherProb n x := by
  rw [fisherProb_def]
  positivity

/-- On the horizon-$n$ state space $\mathcal{X}_n$, `fisherProb n x` coincides with the real value
of `TauCeti.Probability.hypergeometricWeight n x.nC x.totalSuccesses x.sC`. -/
theorem fisherProb_eq_hypergeometricWeight_toReal {n : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt n) :
    fisherProb n x =
      (TauCeti.Probability.hypergeometricWeight n x.nC x.totalSuccesses x.sC).toReal := by
  rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
  have hs : x.sC ≤ x.totalSuccesses := by rw [ArmCounts.totalSuccesses_def]; omega
  have hnD : n - x.nC = x.nD := by omega
  have hsD : x.totalSuccesses - x.sC = x.sD := by rw [ArmCounts.totalSuccesses_def]; omega
  rw [fisherProb_def, TauCeti.Probability.hypergeometricWeight_of_le hs, hnD, hsD,
    ENNReal.toReal_div, ENNReal.toReal_mul]
  simp [Nat.cast_mul]

/-- Chu–Vandermonde convolution identity over `Finset.range (s + 1)`:
$\sum_{s_{\mathrm{C}} = 0}^s \binom{n_{\mathrm{C}}}{s_{\mathrm{C}}}
\binom{n_{\mathrm{D}}}{s - s_{\mathrm{C}}} = \binom{n_{\mathrm{C}} + n_{\mathrm{D}}}{s}$. -/
theorem sum_choose_mul_choose_eq_choose (nC nD s : ℕ) :
    ∑ sC ∈ Finset.range (s + 1), nC.choose sC * nD.choose (s - sC) =
      (nC + nD).choose s := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ nC.choose i * nD.choose j) s]

/-- Hypergeometric probabilities `fisherProb n x` sum to $1$ across any fixed marginal slice
$(n_{\mathrm{C}}, n_{\mathrm{D}}, s)$ with $n_{\mathrm{C}} + n_{\mathrm{D}} = n$ and $s \le n$. -/
theorem sum_fisherProb_eq_one {n nC nD s : ℕ} (hn : nC + nD = n) (hs : s ≤ n) :
    ∑ x ∈ (stateSpaceAt n).filter
      (fun x ↦ x.nC = nC ∧ x.nD = nD ∧ x.totalSuccesses = s),
      fisherProb n x = 1 := by
  let S := (stateSpaceAt n).filter (fun x ↦ x.nC = nC ∧ x.nD = nD ∧ x.totalSuccesses = s)
  have hbij : ∑ x ∈ S, fisherProb n x =
      ∑ sC ∈ Finset.range (s + 1),
        (((nC.choose sC * nD.choose (s - sC) : ℕ) : ℝ) / (n.choose s : ℝ)) := by
    have hsub : S = ((Finset.range (s + 1)).filter (fun sC ↦ sC ≤ nC ∧ s - sC ≤ nD)).image
        (fun sC ↦ (⟨sC, s - sC, nC, nD⟩ : ArmCounts)) := by
      ext x
      simp only [S, Finset.mem_filter, mem_stateSpaceAt, ArmCounts.totalSuccesses_def,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hxC, hxD, _⟩, rfl, rfl, htot⟩
        exact ⟨x.sC, ⟨by omega, hxC, by omega⟩, by ext <;> dsimp; omega⟩
      · rintro ⟨sC, ⟨hlt, hsC, hsD⟩, rfl⟩
        dsimp only
        exact ⟨⟨hsC, hsD, hn⟩, rfl, rfl, by omega⟩
    rw [hsub, Finset.sum_image (fun a _ b _ h ↦ by injection h), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun sC hsC ↦ ?_)
    have hsCle : sC ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsC)
    split_ifs with hvalid
    · simp only [fisherProb_def, ArmCounts.totalSuccesses_def, Nat.add_sub_of_le hsCle]
    · push Not at hvalid
      by_cases h1 : sC ≤ nC
      · have h2 : nD < s - sC := hvalid h1
        simp [Nat.choose_eq_zero_of_lt h2]
      · have h2 : nC < sC := Nat.lt_of_not_ge h1
        simp [Nat.choose_eq_zero_of_lt h2]
  rw [hbij, ← Finset.sum_div, ← Nat.cast_sum, sum_choose_mul_choose_eq_choose, hn]
  have hpos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  exact div_self (ne_of_gt hpos)

/-- Hypergeometric slice normalization on `(stateSpaceAt n).filter` conditioned on
$(n_{\mathrm{C}}, s)$ for $n_{\mathrm{C}} \le n$ and $s \le n$. -/
theorem sum_fisherProb_filter_nC_totalSuccesses_eq_one {n nC s : ℕ}
    (hnC : nC ≤ n) (hs : s ≤ n) :
    ∑ x ∈ (stateSpaceAt n).filter (fun x ↦ x.nC = nC ∧ x.totalSuccesses = s),
      fisherProb n x = 1 := by
  have heq : (stateSpaceAt n).filter (fun x ↦ x.nC = nC ∧ x.totalSuccesses = s) =
      (stateSpaceAt n).filter
        (fun x ↦ x.nC = nC ∧ x.nD = n - nC ∧ x.totalSuccesses = s) := by
    refine Finset.filter_congr (fun x hx ↦ ?_)
    have hnx := (mem_stateSpaceAt.mp hx).2.2
    omega
  rw [heq]
  exact sum_fisherProb_eq_one (Nat.add_sub_of_le hnC) hs

/-- Conditional two-sided Fisher's exact test $p$-value statistic $\mathcal{T}(\boldsymbol{x}_n)$,
summing $P(\boldsymbol{x}'_n)$ over all tables $\boldsymbol{x}'_n \in \mathcal{X}_n$ with matching
margins $(n_{\mathrm{C}}(\boldsymbol{x}_n), s(\boldsymbol{x}_n))$ and
$P(\boldsymbol{x}'_n) \le P(\boldsymbol{x}_n)$. -/
noncomputable def fisherStatistic (n : ℕ) (x : ArmCounts) : ℝ :=
  ∑ x' ∈ (stateSpaceAt n).filter (fun x' ↦
    x'.nC = x.nC ∧ x'.totalSuccesses = x.totalSuccesses ∧ fisherProb n x' ≤ fisherProb n x),
    fisherProb n x'

theorem fisherStatistic_def (n : ℕ) (x : ArmCounts) :
    fisherStatistic n x =
      ∑ x' ∈ (stateSpaceAt n).filter (fun x' ↦
        x'.nC = x.nC ∧ x'.totalSuccesses = x.totalSuccesses ∧ fisherProb n x' ≤ fisherProb n x),
        fisherProb n x' := by rfl

/-- Nonnegativity of the conditional Fisher statistic. -/
theorem fisherStatistic_nonneg (n : ℕ) (x : ArmCounts) : 0 ≤ fisherStatistic n x := by
  rw [fisherStatistic_def]
  exact Finset.sum_nonneg (fun x' _ ↦ fisherProb_nonneg n x')

/-- For every $\boldsymbol{x} \in \mathcal{X}_n$, the conditional Fisher $p$-value statistic
satisfies $\mathcal{T}(\boldsymbol{x}) \le 1$. -/
theorem fisherStatistic_le_one {n : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt n) :
    fisherStatistic n x ≤ 1 := by
  rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
  have hnC : x.nC ≤ n := by omega
  have hs : x.totalSuccesses ≤ n := by rw [ArmCounts.totalSuccesses_def]; omega
  rw [fisherStatistic_def, ← sum_fisherProb_filter_nC_totalSuccesses_eq_one hnC hs]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x' _ _ ↦ fisherProb_nonneg n x')
  intro x' hx'
  simp only [Finset.mem_filter] at hx' ⊢
  exact ⟨hx'.1, hx'.2.1, hx'.2.2.1⟩

/-- Literal unconditioned Fisher statistic summing $P(\boldsymbol{x}'_n)$ over all states
$\boldsymbol{x}'_n \in \mathcal{X}_n$ with $P(\boldsymbol{x}'_n) \le P(\boldsymbol{x}_n)$ without
fixing the marginal totals $(n_{\mathrm{C}}, s)$. -/
noncomputable def fisherStatisticLiteral (n : ℕ) (x : ArmCounts) : ℝ :=
  ∑ x' ∈ (stateSpaceAt n).filter (fun x' ↦ fisherProb n x' ≤ fisherProb n x),
    fisherProb n x'

theorem fisherStatisticLiteral_def (n : ℕ) (x : ArmCounts) :
    fisherStatisticLiteral n x =
      ∑ x' ∈ (stateSpaceAt n).filter (fun x' ↦ fisherProb n x' ≤ fisherProb n x),
        fisherProb n x' := by rfl

/-- Nonnegativity of `fisherStatisticLiteral`. -/
theorem fisherStatisticLiteral_nonneg (n : ℕ) (x : ArmCounts) :
    0 ≤ fisherStatisticLiteral n x := by
  rw [fisherStatisticLiteral_def]
  exact Finset.sum_nonneg (fun x' _ ↦ fisherProb_nonneg n x')

/-- The conditional Fisher statistic never exceeds the unconditioned literal display. -/
theorem fisherStatistic_le_fisherStatisticLiteral (n : ℕ) (x : ArmCounts) :
    fisherStatistic n x ≤ fisherStatisticLiteral n x := by
  rw [fisherStatistic_def, fisherStatisticLiteral_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x' _ _ ↦ fisherProb_nonneg n x')
  intro x' hx'
  simp only [Finset.mem_filter] at hx' ⊢
  exact ⟨hx'.1, hx'.2.2.2⟩

private lemma stateSpaceAt_one :
    stateSpaceAt 1 = {deltaSuccess .C, deltaFailure .C, deltaSuccess .D, deltaFailure .D} := by
  ext x
  simp only [mem_stateSpaceAt, Finset.mem_insert, Finset.mem_singleton,
    deltaSuccess_C, deltaFailure_C, deltaSuccess_D, deltaFailure_D, ArmCounts.ext_iff]
  omega

/-- At horizon $n = 1$ and state $\partial\boldsymbol{s}_{\mathrm{C}}$, the conditional Fisher
statistic equals $1$. -/
theorem fisherStatistic_one_deltaSuccess_C :
    fisherStatistic 1 (deltaSuccess .C) = 1 := by
  rw [fisherStatistic_def, stateSpaceAt_one]
  have hpSC : fisherProb 1 (deltaSuccess .C) = 1 := by
    simp [fisherProb_def, ArmCounts.totalSuccesses_def]
  have heq : ({deltaSuccess .C, deltaFailure .C, deltaSuccess .D, deltaFailure .D} :
      Finset ArmCounts).filter (fun x' ↦
        x'.nC = (deltaSuccess .C).nC ∧
        x'.totalSuccesses = (deltaSuccess .C).totalSuccesses ∧
        fisherProb 1 x' ≤ fisherProb 1 (deltaSuccess .C)) = {deltaSuccess .C} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnC, htot, _⟩
      · rfl
      · simp [ArmCounts.totalSuccesses_def] at htot
      · simp at hnC
      · simp at hnC
    · rintro rfl
      exact ⟨Or.inl rfl, rfl, rfl, le_rfl⟩
  rw [heq, Finset.sum_singleton, hpSC]

/-- Errata witness at horizon $n = 1$: the unconditioned literal display sums `fisherProb 1` over
all four single-participant states (each having $P(\boldsymbol{x}'_1) = 1$), yielding $4$. -/
theorem fisherStatisticLiteral_one_deltaSuccess_C :
    fisherStatisticLiteral 1 (deltaSuccess .C) = 4 := by
  rw [fisherStatisticLiteral_def, stateSpaceAt_one]
  have hpSC : fisherProb 1 (deltaSuccess .C) = 1 := by
    simp [fisherProb_def, ArmCounts.totalSuccesses_def]
  have hpFC : fisherProb 1 (deltaFailure .C) = 1 := by
    simp [fisherProb_def, ArmCounts.totalSuccesses_def]
  have hpSD : fisherProb 1 (deltaSuccess .D) = 1 := by
    simp [fisherProb_def, ArmCounts.totalSuccesses_def]
  have hpFD : fisherProb 1 (deltaFailure .D) = 1 := by
    simp [fisherProb_def, ArmCounts.totalSuccesses_def]
  have hfilt : ({deltaSuccess .C, deltaFailure .C, deltaSuccess .D, deltaFailure .D} :
      Finset ArmCounts).filter (fun x' ↦ fisherProb 1 x' ≤ fisherProb 1 (deltaSuccess .C)) =
      {deltaSuccess .C, deltaFailure .C, deltaSuccess .D, deltaFailure .D} := by
    refine Finset.filter_true_of_mem (fun x' hx' ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact le_rfl
    · rw [hpFC, hpSC]
    · rw [hpSD, hpSC]
    · rw [hpFD, hpSC]
  rw [hfilt]
  have h12 : deltaSuccess .C ≠ deltaFailure .C := by simp [ArmCounts.ext_iff]
  have h13 : deltaSuccess .C ≠ deltaSuccess .D := by simp [ArmCounts.ext_iff]
  have h14 : deltaSuccess .C ≠ deltaFailure .D := by simp [ArmCounts.ext_iff]
  have h23 : deltaFailure .C ≠ deltaSuccess .D := by simp [ArmCounts.ext_iff]
  have h24 : deltaFailure .C ≠ deltaFailure .D := by simp [ArmCounts.ext_iff]
  have h34 : deltaSuccess .D ≠ deltaFailure .D := by simp [ArmCounts.ext_iff]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.sum_singleton,
    hpSC, hpFC, hpSD, hpFD]
  norm_num

/-- Consequently, `fisherStatisticLiteral 1 (deltaSuccess .C)` strictly exceeds $1$, violating the
$[0, 1]$ range of a $p$-value. -/
theorem one_lt_fisherStatisticLiteral_one_deltaSuccess_C :
    1 < fisherStatisticLiteral 1 (deltaSuccess .C) := by
  rw [fisherStatisticLiteral_one_deltaSuccess_C]
  norm_num

/-! ### 3. Equal Randomization and Path-Weight Closed Form -/

/-- Equal randomization (ER) Markov policy $\pi_{\mathrm{ER}}(\boldsymbol{x}) = 1/2$ assigning
probability $1/2$ to each treatment arm at every summary state. -/
noncomputable def equalRandomizationPolicy : MarkovPolicy := fun _ ↦ 1 / 2

theorem equalRandomizationPolicy_def : equalRandomizationPolicy = fun _ ↦ 1 / 2 := by rfl

@[simp, grind =]
theorem equalRandomizationPolicy_apply (x : ArmCounts) :
    equalRandomizationPolicy x = 1 / 2 := by rfl

@[simp]
theorem actionAllocationProb_equalRandomizationPolicy (x : ArmCounts) (a : Arm) :
    actionAllocationProb equalRandomizationPolicy x a = 1 / 2 := by
  cases a
  · simp
  · simp; norm_num

/-- Equal randomization is $p$-admissible whenever $1/2 \le p$. -/
theorem isAdmissiblePolicy_equalRandomizationPolicy {p : ℝ} (hp : 1 / 2 ≤ p) :
    IsAdmissiblePolicy p equalRandomizationPolicy := by
  rw [isAdmissiblePolicy_iff]
  intro x
  simp only [equalRandomizationPolicy_apply]
  constructor <;> linarith

/-- Equal randomization on trial histories is a non-adaptive allocation procedure. -/
theorem isNonAdaptiveProcedure_equalRandomization :
    IsNonAdaptiveProcedure (fun _ ↦ 1 / 2) := by
  rw [isNonAdaptiveProcedure_def]
  exact ⟨fun _ ↦ 1 / 2, fun _ ↦ rfl⟩

private lemma er_pred_sum_C {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt (t + 1))
    (ih : ∀ y ∈ stateSpaceAt t, pathWeight equalRandomizationPolicy t y =
      (1 / 2 : ℝ) ^ t * ((t.choose y.nC * y.nC.choose y.sC * y.nD.choose y.sD : ℕ) : ℝ)) :
    (if deltaSuccess .C ≤ x then
        pathWeight equalRandomizationPolicy t (x - deltaSuccess .C) else 0) +
      (if deltaFailure .C ≤ x then
        pathWeight equalRandomizationPolicy t (x - deltaFailure .C) else 0) =
      (1 / 2 : ℝ) ^ t *
        (((if 0 < x.nC then t.choose (x.nC - 1) else 0) *
          x.nC.choose x.sC * x.nD.choose x.sD : ℕ) : ℝ) := by
  rcases x with ⟨sC, sD, _ | k, nD⟩
  · rcases mem_stateSpaceAt.mp hx with ⟨hsC, _, _⟩
    dsimp only at hsC
    have hsC0 : sC = 0 := by omega
    subst hsC0
    have h1 : ¬ (deltaSuccess .C ≤ ⟨0, sD, 0, nD⟩) := by simp [le_def]
    have h2 : ¬ (deltaFailure .C ≤ ⟨0, sD, 0, nD⟩) := by simp [le_def]
    simp only [h1, h2, ↓reduceIte, lt_self_iff_false, zero_mul, Nat.cast_zero, mul_zero, add_zero]
  · rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
    dsimp only at hsC hsD hn
    rcases sC with _ | j
    · have h1 : ¬ (deltaSuccess .C ≤ ⟨0, sD, k + 1, nD⟩) := by simp [le_def]
      have h2 : deltaFailure .C ≤ ⟨0, sD, k + 1, nD⟩ := by simp [le_def]
      have hmem : (⟨0, sD, k + 1, nD⟩ : ArmCounts) - deltaFailure .C ∈ stateSpaceAt t := by
        rw [mem_stateSpaceAt]; simp; omega
      simp only [h1, h2, ↓reduceIte, zero_add, ih _ hmem]
      simp only [deltaFailure_C, sub_sC, sub_sD, sub_nC, sub_nD, Nat.succ_pos', ↓reduceIte,
        Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_zero_right]
    · have h1 : deltaSuccess .C ≤ ⟨j + 1, sD, k + 1, nD⟩ := by simp [le_def]
      have h2 : deltaFailure .C ≤ ⟨j + 1, sD, k + 1, nD⟩ := by simp [le_def]
      have hmem1 : (⟨j + 1, sD, k + 1, nD⟩ : ArmCounts) - deltaSuccess .C ∈ stateSpaceAt t := by
        rw [mem_stateSpaceAt]; simp; omega
      by_cases hjk : j + 1 ≤ k
      · have hmem2 : (⟨j + 1, sD, k + 1, nD⟩ : ArmCounts) - deltaFailure .C ∈ stateSpaceAt t := by
          rw [mem_stateSpaceAt]; simp; omega
        simp only [h1, h2, ↓reduceIte, ih _ hmem1, ih _ hmem2]
        simp only [deltaSuccess_C, deltaFailure_C, sub_sC, sub_sD, sub_nC, sub_nD,
          Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_succ_succ k j]
        push_cast
        ring
      · have hjk_eq : j = k := by omega
        subst hjk_eq
        have hnmem2 :
            (⟨j + 1, sD, j + 1, nD⟩ : ArmCounts) - deltaFailure .C ∉ stateSpaceAt t := by
          rw [mem_stateSpaceAt]; simp
        simp only [h1, h2, ↓reduceIte, ih _ hmem1,
          pathWeight_eq_zero_of_not_mem _ hnmem2, add_zero]
        simp only [deltaSuccess_C, sub_sC, sub_sD, sub_nC, sub_nD, Nat.succ_pos', ↓reduceIte,
          Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_self]

private lemma er_pred_sum_D {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt (t + 1))
    (ih : ∀ y ∈ stateSpaceAt t, pathWeight equalRandomizationPolicy t y =
      (1 / 2 : ℝ) ^ t * ((t.choose y.nC * y.nC.choose y.sC * y.nD.choose y.sD : ℕ) : ℝ)) :
    (if deltaSuccess .D ≤ x then
        pathWeight equalRandomizationPolicy t (x - deltaSuccess .D) else 0) +
      (if deltaFailure .D ≤ x then
        pathWeight equalRandomizationPolicy t (x - deltaFailure .D) else 0) =
      (1 / 2 : ℝ) ^ t * ((t.choose x.nC * x.nC.choose x.sC * x.nD.choose x.sD : ℕ) : ℝ) := by
  rcases x with ⟨sC, sD, nC, _ | m⟩
  · rcases mem_stateSpaceAt.mp hx with ⟨_, hsD, hn⟩
    dsimp only at hsD hn
    have hsD0 : sD = 0 := by omega
    subst hsD0
    have hnC : nC = t + 1 := by omega
    subst hnC
    have h1 : ¬ (deltaSuccess .D ≤ ⟨sC, 0, t + 1, 0⟩) := by simp [le_def]
    have h2 : ¬ (deltaFailure .D ≤ ⟨sC, 0, t + 1, 0⟩) := by simp [le_def]
    simp only [h1, h2, ↓reduceIte, add_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t),
      zero_mul, Nat.cast_zero, mul_zero]
  · rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
    dsimp only at hsC hsD hn
    rcases sD with _ | j
    · have h1 : ¬ (deltaSuccess .D ≤ ⟨sC, 0, nC, m + 1⟩) := by simp [le_def]
      have h2 : deltaFailure .D ≤ ⟨sC, 0, nC, m + 1⟩ := by simp [le_def]
      have hmem : (⟨sC, 0, nC, m + 1⟩ : ArmCounts) - deltaFailure .D ∈ stateSpaceAt t := by
        rw [mem_stateSpaceAt]; simp; omega
      simp only [h1, h2, ↓reduceIte, zero_add, ih _ hmem]
      simp only [deltaFailure_D, sub_sC, sub_sD, sub_nC, sub_nD,
        Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_zero_right]
    · have h1 : deltaSuccess .D ≤ ⟨sC, j + 1, nC, m + 1⟩ := by simp [le_def]
      have h2 : deltaFailure .D ≤ ⟨sC, j + 1, nC, m + 1⟩ := by simp [le_def]
      have hmem1 : (⟨sC, j + 1, nC, m + 1⟩ : ArmCounts) - deltaSuccess .D ∈ stateSpaceAt t := by
        rw [mem_stateSpaceAt]; simp; omega
      by_cases hjm : j + 1 ≤ m
      · have hmem2 : (⟨sC, j + 1, nC, m + 1⟩ : ArmCounts) - deltaFailure .D ∈ stateSpaceAt t := by
          rw [mem_stateSpaceAt]; simp; omega
        simp only [h1, h2, ↓reduceIte, ih _ hmem1, ih _ hmem2]
        simp only [deltaSuccess_D, deltaFailure_D, sub_sC, sub_sD, sub_nC, sub_nD,
          Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_succ_succ m j]
        push_cast
        ring
      · have hjm_eq : j = m := by omega
        subst hjm_eq
        have hnmem2 :
            (⟨sC, j + 1, nC, j + 1⟩ : ArmCounts) - deltaFailure .D ∉ stateSpaceAt t := by
          rw [mem_stateSpaceAt]; simp
        simp only [h1, h2, ↓reduceIte, ih _ hmem1,
          pathWeight_eq_zero_of_not_mem _ hnmem2, add_zero]
        simp only [deltaSuccess_D, sub_sC, sub_sD, sub_nC, sub_nD,
          Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_self]

/-- Closed-form policy path weight under equal randomization: for every
$\boldsymbol{x} \in \mathcal{X}_t$,
$g_t^{\pi_{\mathrm{ER}}}(\boldsymbol{x}) = (1/2)^t \binom{t}{n_{\mathrm{C}}(\boldsymbol{x})}
\binom{n_{\mathrm{C}}(\boldsymbol{x})}{s_{\mathrm{C}}(\boldsymbol{x})}
\binom{n_{\mathrm{D}}(\boldsymbol{x})}{s_{\mathrm{D}}(\boldsymbol{x})}$. -/
theorem pathWeight_equalRandomizationPolicy {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) :
    pathWeight equalRandomizationPolicy t x =
      (1 / 2 : ℝ) ^ t * ((t.choose x.nC * x.nC.choose x.sC * x.nD.choose x.sD : ℕ) : ℝ) := by
  induction t generalizing x with
  | zero =>
    rw [stateSpaceAt_zero, Finset.mem_singleton] at hx
    subst hx
    simp
  | succ t ih =>
    rw [pathWeight_succ_eq_sum_predecessors, sum_arm]
    simp only [actionAllocationProb_equalRandomizationPolicy]
    have hfactor : ∀ (p : Prop) [Decidable p] (v : ℝ),
        (if p then v * (1 / 2) else 0) = (1 / 2) * (if p then v else 0) := by
      intro p _ v; split_ifs <;> ring
    rw [hfactor, hfactor, hfactor, hfactor, ← mul_add, ← mul_add,
      er_pred_sum_C hx (fun _ hy ↦ ih hy), er_pred_sum_D hx (fun _ hy ↦ ih hy)]
    have hpascal : (if 0 < x.nC then t.choose (x.nC - 1) else 0) + t.choose x.nC =
        (t + 1).choose x.nC := by
      cases x.nC with
      | zero => simp
      | succ k => simp [Nat.choose_succ_succ]
    rw [← hpascal]
    push_cast
    rw [pow_succ]
    ring

/-! ### 4. Operating Characteristics and Exactness of Fisher's Exact Test -/

/-- Patient benefit operating characteristic at horizon $n$: expected fraction of trial
participants allocated to the superior treatment arm (or $1/2$ when $\theta_{\mathrm{C}} =
\theta_{\mathrm{D}}$). -/
noncomputable def patientBenefit (n : ℕ) (θ : Param) (π : MarkovPolicy) : ℝ :=
  expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) * (if θ .C > θ .D then 1 else 0) +
    expectState θ π n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ)) * (if θ .D > θ .C then 1 else 0) +
    (1 / 2 : ℝ) * (if θ .C = θ .D then 1 else 0)

theorem patientBenefit_def (n : ℕ) (θ : Param) (π : MarkovPolicy) :
    patientBenefit n θ π =
      expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) * (if θ .C > θ .D then 1 else 0) +
        expectState θ π n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ)) * (if θ .D > θ .C then 1 else 0) +
        (1 / 2 : ℝ) * (if θ .C = θ .D then 1 else 0) := by rfl

/-- Nonnegativity of `patientBenefit` for $\boldsymbol{\theta} \in [0, 1]^2$ and admissible $\pi$
with $p \le 1$. -/
theorem patientBenefit_nonneg {n : ℕ} {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    0 ≤ patientBenefit n θ π := by
  rw [patientBenefit_def]
  have h1 : 0 ≤ expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) :=
    expectState_nonneg hθ hp hπ n (fun x _ ↦ by positivity)
  have h2 : 0 ≤ expectState θ π n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ)) := by
    refine expectState_nonneg hθ hp hπ n (fun x hx ↦ ?_)
    rcases n with _ | m
    · simp
    · have hle : (x.nC : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [(mem_stateSpaceAt.mp hx).2.2] : x.nC ≤ m + 1)
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact sub_nonneg.mpr ((div_le_one hpos).mpr hle)
  rcases lt_trichotomy (θ .C) (θ .D) with hlt | heq | hgt
  · have hng : ¬ (θ .C > θ .D) := not_lt.mpr (le_of_lt hlt)
    have hne : θ .C ≠ θ .D := ne_of_lt hlt
    simp [hlt, hng, hne, h2]
  · simp [heq]
  · have hnl : ¬ (θ .D > θ .C) := not_lt.mpr (le_of_lt hgt)
    have hne : θ .C ≠ θ .D := ne_of_gt hgt
    simp [hgt, hnl, hne, h1]

/-- `patientBenefit` never exceeds $1$ for $\boldsymbol{\theta} \in [0, 1]^2$ and admissible
$\pi$ with $p \le 1$. -/
theorem patientBenefit_le_one {n : ℕ} {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    patientBenefit n θ π ≤ 1 := by
  rw [patientBenefit_def]
  have h1 : expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) ≤ 1 := by
    have hd : 0 ≤ 1 - expectState θ π n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) := by
      rw [← expectState_const θ π n 1, ← expectState_sub]
      refine expectState_nonneg hθ hp hπ n (fun x hx ↦ ?_)
      rcases n with _ | m
      · simp
      · have hle : (x.nC : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by linarith [(mem_stateSpaceAt.mp hx).2.2] : x.nC ≤ m + 1)
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hle)
    linarith
  have h2 : expectState θ π n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [expectState_sub, expectState_const]
    have hnn := expectState_nonneg hθ hp hπ n
      (fun x _ ↦ (by positivity : 0 ≤ (x.nC : ℝ) / (n : ℝ)))
    linarith
  rcases lt_trichotomy (θ .C) (θ .D) with hlt | heq | hgt
  · have hng : ¬ (θ .C > θ .D) := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hng, ne_of_lt hlt, h2]
  · simp [heq]; norm_num
  · have hnl : ¬ (θ .D > θ .C) := not_lt.mpr (le_of_lt hgt)
    simp [hgt, hnl, ne_of_gt hgt, h1]

/-- Expected control-arm allocations under equal randomization equal $t/2$ at epoch $t$. -/
theorem expectState_nC_equalRandomizationPolicy (θ : Param) (t : ℕ) :
    expectState θ equalRandomizationPolicy t (fun x ↦ (x.nC : ℝ)) = (t : ℝ) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [expectState_succ]
    have hstep : (fun x : ArmCounts ↦
        ∑ a : Arm, actionAllocationProb equalRandomizationPolicy x a *
          (θ a * (((x + deltaSuccess a).nC : ℕ) : ℝ) +
            (1 - θ a) * (((x + deltaFailure a).nC : ℕ) : ℝ))) =
        fun x : ArmCounts ↦ (x.nC : ℝ) + 1 / 2 := by
      ext x
      rw [sum_arm]
      simp only [actionAllocationProb_equalRandomizationPolicy, deltaSuccess_C, deltaFailure_C,
        deltaSuccess_D, deltaFailure_D, add_nC, add_zero]
      push_cast
      ring
    rw [hstep, expectState_add, ih, expectState_const]
    push_cast
    ring

/-- Under equal randomization, patient benefit equals $1/2$ for every nonzero horizon $n$ and
every parameter vector $\boldsymbol{\theta}$. -/
theorem patientBenefit_equalRandomizationPolicy (θ : Param) {n : ℕ} (hn : n ≠ 0) :
    patientBenefit n θ equalRandomizationPolicy = 1 / 2 := by
  rw [patientBenefit_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hEC : expectState θ equalRandomizationPolicy n (fun x ↦ (x.nC : ℝ) / (n : ℝ)) = 1 / 2 := by
    have hdiv : (fun x : ArmCounts ↦ (x.nC : ℝ) / (n : ℝ)) =
        (fun x : ArmCounts ↦ (x.nC : ℝ) * (n : ℝ)⁻¹) := by ext x; rw [div_eq_mul_inv]
    rw [hdiv, expectState_mul_const, expectState_nC_equalRandomizationPolicy]
    field_simp
  have hED :
      expectState θ equalRandomizationPolicy n (fun x ↦ 1 - (x.nC : ℝ) / (n : ℝ)) = 1 / 2 := by
    rw [expectState_sub, expectState_const, hEC]
    norm_num
  rw [hEC, hED]
  rcases lt_trichotomy (θ .C) (θ .D) with hlt | heq | hgt
  · have hng : ¬ (θ .C > θ .D) := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hng, ne_of_lt hlt]
  · simp [heq]
  · have hnl : ¬ (θ .D > θ .C) := not_lt.mpr (le_of_lt hgt)
    simp [hgt, hnl, ne_of_gt hgt]

/-- Rejection rate operating characteristic $\mathbb{P}^\pi_{\boldsymbol{\theta}}(\mathcal{T}
(\boldsymbol{X}_n) \le \alpha)$ of the conditional Fisher's exact test at significance level
$\alpha$. -/
noncomputable def rejectionRate (n : ℕ) (α : ℝ) (θ : Param) (π : MarkovPolicy) : ℝ :=
  expectState θ π n (fun x ↦ if fisherStatistic n x ≤ α then 1 else 0)

theorem rejectionRate_def (n : ℕ) (α : ℝ) (θ : Param) (π : MarkovPolicy) :
    rejectionRate n α θ π =
      expectState θ π n (fun x ↦ if fisherStatistic n x ≤ α then 1 else 0) := by rfl

/-- Rejection rate defined using the literal unconditioned display `fisherStatisticLiteral`. -/
noncomputable def rejectionRateLiteral (n : ℕ) (α : ℝ) (θ : Param) (π : MarkovPolicy) : ℝ :=
  expectState θ π n (fun x ↦ if fisherStatisticLiteral n x ≤ α then 1 else 0)

theorem rejectionRateLiteral_def (n : ℕ) (α : ℝ) (θ : Param) (π : MarkovPolicy) :
    rejectionRateLiteral n α θ π =
      expectState θ π n (fun x ↦ if fisherStatisticLiteral n x ≤ α then 1 else 0) := by rfl

/-- Nonnegativity of `rejectionRate` for $\boldsymbol{\theta} \in [0, 1]^2$ and admissible $\pi$
with $p \le 1$. -/
theorem rejectionRate_nonneg {n : ℕ} {α : ℝ} {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    0 ≤ rejectionRate n α θ π := by
  rw [rejectionRate_def]
  exact expectState_nonneg hθ hp hπ n (fun _ _ ↦ by split_ifs <;> norm_num)

/-- `rejectionRate` never exceeds $1$ for $\boldsymbol{\theta} \in [0, 1]^2$ and admissible $\pi$
with $p \le 1$. -/
theorem rejectionRate_le_one {n : ℕ} {α : ℝ} {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    rejectionRate n α θ π ≤ 1 := by
  have hdiff : 0 ≤ 1 - rejectionRate n α θ π := by
    rw [rejectionRate_def, ← expectState_const θ π n 1, ← expectState_sub]
    exact expectState_nonneg hθ hp hπ n (fun _ _ ↦ by split_ifs <;> norm_num)
  linarith

/-- Because `fisherStatistic n x ≤ fisherStatisticLiteral n x`, the literal rejection rate never
exceeds the conditional rejection rate under any admissible policy with $p \le 1$. -/
theorem rejectionRateLiteral_le_rejectionRate {n : ℕ} {α : ℝ} {θ : Param} {p : ℝ}
    {π : MarkovPolicy} (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    rejectionRateLiteral n α θ π ≤ rejectionRate n α θ π := by
  have hdiff : 0 ≤ rejectionRate n α θ π - rejectionRateLiteral n α θ π := by
    rw [rejectionRate_def, rejectionRateLiteral_def, ← expectState_sub]
    refine expectState_nonneg hθ hp hπ n (fun x _ ↦ ?_)
    by_cases h2 : fisherStatisticLiteral n x ≤ α
    · have h1 : fisherStatistic n x ≤ α :=
        (fisherStatistic_le_fisherStatisticLiteral n x).trans h2
      simp only [h1, h2, ↓reduceIte, sub_self, le_rfl]
    · simp only [h2, ↓reduceIte, sub_zero]
      split_ifs <;> norm_num
  linarith

private lemma sum_filter_sublevel_le {ι : Type*} (S : Finset ι) (w : ι → ℝ) (α : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hα : 0 ≤ α) :
    ∑ x ∈ S.filter (fun x ↦ (∑ x' ∈ S.filter (fun x' ↦ w x' ≤ w x), w x') ≤ α), w x ≤ α := by
  let R := S.filter (fun x ↦ (∑ x' ∈ S.filter (fun x' ↦ w x' ≤ w x), w x') ≤ α)
  change ∑ x ∈ R, w x ≤ α
  by_cases hR : R.Nonempty
  · obtain ⟨xStar, hxStar, hmax⟩ := Finset.exists_max_image R w hR
    have hxStar_le : ∑ x' ∈ S.filter (fun x' ↦ w x' ≤ w xStar), w x' ≤ α :=
      (Finset.mem_filter.mp hxStar).2
    refine le_trans ?_ hxStar_le
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun x' hx' _ ↦ hw x' (Finset.mem_filter.mp hx').1)
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hmax x hx⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.sum_empty]
    exact hα

/-- Under equal randomization and the null hypothesis $H_0 : \theta_{\mathrm{C}} =
\theta_{\mathrm{D}}$, the state distribution at horizon $n$ factors into independent marginal
binomial weights for $n_{\mathrm{C}}(\boldsymbol{x})$ and $s(\boldsymbol{x})$ times the
conditional hypergeometric probability `fisherProb n x`. -/
theorem stateProb_equalRandomizationPolicy_of_eq {n : ℕ} {θ : Param}
    (hH0 : θ .C = θ .D) {x : ArmCounts} (hx : x ∈ stateSpaceAt n) :
    stateProb θ equalRandomizationPolicy n x =
      ((1 / 2 : ℝ) ^ n * (n.choose x.nC : ℝ)) *
        ((n.choose x.totalSuccesses : ℝ) *
          (θ .C) ^ x.totalSuccesses * (1 - θ .C) ^ (n - x.totalSuccesses)) *
        fisherProb n x := by
  rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
  have htot_le : x.totalSuccesses ≤ n := by rw [ArmCounts.totalSuccesses_def]; omega
  have hchoose_ne : (n.choose x.totalSuccesses : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos htot_le))
  have hfail : (x.nC - x.sC) + (x.nD - x.sD) = n - x.totalSuccesses := by
    rw [ArmCounts.totalSuccesses_def]; omega
  rw [stateProb_eq_pathWeight_mul_bernoulliLikelihood, pathWeight_equalRandomizationPolicy hx,
    bernoulliLikelihood_def, prod_arm]
  simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D, ← hH0]
  have hbern : (θ .C) ^ x.sC * (1 - θ .C) ^ (x.nC - x.sC) *
      ((θ .C) ^ x.sD * (1 - θ .C) ^ (x.nD - x.sD)) =
      (θ .C) ^ x.totalSuccesses * (1 - θ .C) ^ (n - x.totalSuccesses) := by
    calc (θ .C) ^ x.sC * (1 - θ .C) ^ (x.nC - x.sC) *
          ((θ .C) ^ x.sD * (1 - θ .C) ^ (x.nD - x.sD))
        = ((θ .C) ^ x.sC * (θ .C) ^ x.sD) *
            ((1 - θ .C) ^ (x.nC - x.sC) * (1 - θ .C) ^ (x.nD - x.sD)) := by ring
      _ = (θ .C) ^ (x.sC + x.sD) * (1 - θ .C) ^ ((x.nC - x.sC) + (x.nD - x.sD)) := by
            rw [← pow_add, ← pow_add]
      _ = (θ .C) ^ x.totalSuccesses * (1 - θ .C) ^ (n - x.totalSuccesses) := by
            rw [← ArmCounts.totalSuccesses_def, hfail]
  rw [hbern, fisherProb_def]
  push_cast
  field_simp

/-- Exactness of Fisher's exact test under equal randomization: for every trial horizon $n$,
significance level $\alpha \ge 0$, and null parameter $\boldsymbol{\theta} \in [0, 1]^2$ with
$\theta_{\mathrm{C}} = \theta_{\mathrm{D}}$, the type I error satisfies
$\mathbb{P}^{\pi_{\mathrm{ER}}}_{\boldsymbol{\theta}}(\mathcal{T}(\boldsymbol{X}_n) \le \alpha)
\le \alpha$. -/
theorem rejectionRate_equalRandomizationPolicy_le_of_eq {n : ℕ} {α : ℝ} {θ : Param}
    (hθ : IsArmProb θ) (hH0 : θ .C = θ .D) (hα : 0 ≤ α) :
    rejectionRate n α θ equalRandomizationPolicy ≤ α := by
  rw [rejectionRate_def, expectState_def]
  let M := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hmaps : ∀ x ∈ stateSpaceAt n, (x.nC, x.totalSuccesses) ∈ M := by
    intro x hx
    rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, hn⟩
    simp only [M, Finset.mem_product, Finset.mem_range, ArmCounts.totalSuccesses_def]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  let c : ℕ × ℕ → ℝ := fun p ↦
    ((1 / 2 : ℝ) ^ n * (n.choose p.1 : ℝ)) *
      ((n.choose p.2 : ℝ) * (θ .C) ^ p.2 * (1 - θ .C) ^ (n - p.2))
  have hfiber : ∀ p ∈ M,
      (∑ x ∈ (stateSpaceAt n).filter (fun x ↦ (x.nC, x.totalSuccesses) = p),
        stateProb θ equalRandomizationPolicy n x *
          (if fisherStatistic n x ≤ α then 1 else 0)) ≤ c p * α := by
    intro p _
    let S := (stateSpaceAt n).filter (fun x ↦ x.nC = p.1 ∧ x.totalSuccesses = p.2)
    have hS_eq : (stateSpaceAt n).filter (fun x ↦ (x.nC, x.totalSuccesses) = p) = S := by
      ext x; simp [S, Prod.ext_iff]
    rw [hS_eq]
    have hterm : ∀ x ∈ S,
        stateProb θ equalRandomizationPolicy n x * (if fisherStatistic n x ≤ α then 1 else 0) =
          c p * (if (∑ x' ∈ S.filter (fun x' ↦ fisherProb n x' ≤ fisherProb n x),
            fisherProb n x') ≤ α then fisherProb n x else 0) := by
      intro x hxS
      rcases Finset.mem_filter.mp hxS with ⟨hx, hxnC, hxs⟩
      have hstat : fisherStatistic n x =
          ∑ x' ∈ S.filter (fun x' ↦ fisherProb n x' ≤ fisherProb n x), fisherProb n x' := by
        rw [fisherStatistic_def]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext x'
        simp only [S, Finset.mem_filter, hxnC, hxs]
        tauto
      rw [stateProb_equalRandomizationPolicy_of_eq hH0 hx, hstat]
      simp only [c, hxnC, hxs]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_filter]
    have hc_nonneg : 0 ≤ c p := by
      have h0 := hθ.nonneg .C
      have h1 := hθ.one_sub_nonneg .C
      dsimp only [c]
      positivity
    exact mul_le_mul_of_nonneg_left
      (sum_filter_sublevel_le S (fisherProb n) α (fun x _ ↦ fisherProb_nonneg n x) hα) hc_nonneg
  calc ∑ p ∈ M, ∑ x ∈ (stateSpaceAt n).filter (fun x ↦ (x.nC, x.totalSuccesses) = p),
          stateProb θ equalRandomizationPolicy n x *
            (if fisherStatistic n x ≤ α then 1 else 0)
      ≤ ∑ p ∈ M, c p * α := Finset.sum_le_sum hfiber
    _ = (∑ p ∈ M, c p) * α := (Finset.sum_mul _ _ _).symm
    _ = α := by
      have hsum1 : ∑ nC ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ n * (n.choose nC : ℝ) = 1 := by
        calc ∑ nC ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ n * (n.choose nC : ℝ)
            = ∑ nC ∈ Finset.range (n + 1),
                (1 / 2 : ℝ) ^ nC * (1 / 2 : ℝ) ^ (n - nC) * (n.choose nC : ℝ) := by
              refine Finset.sum_congr rfl (fun nC hnC ↦ ?_)
              have hle : nC ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnC)
              rw [← pow_add, Nat.add_sub_of_le hle, mul_comm]
          _ = (1 / 2 + 1 / 2 : ℝ) ^ n := (add_pow (1 / 2 : ℝ) (1 / 2 : ℝ) n).symm
          _ = 1 := by norm_num
      have hsum2 : ∑ s ∈ Finset.range (n + 1),
          (n.choose s : ℝ) * (θ .C) ^ s * (1 - θ .C) ^ (n - s) = 1 := by
        calc ∑ s ∈ Finset.range (n + 1),
              (n.choose s : ℝ) * (θ .C) ^ s * (1 - θ .C) ^ (n - s)
            = ∑ s ∈ Finset.range (n + 1),
                (θ .C) ^ s * (1 - θ .C) ^ (n - s) * (n.choose s : ℝ) :=
              Finset.sum_congr rfl (fun _ _ ↦ by ring)
          _ = (θ .C + (1 - θ .C)) ^ n := (add_pow (θ .C) (1 - θ .C) n).symm
          _ = 1 := by ring
      have hprod : ∑ p ∈ M, c p =
          (∑ nC ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ n * (n.choose nC : ℝ)) *
          (∑ s ∈ Finset.range (n + 1),
            (n.choose s : ℝ) * (θ .C) ^ s * (1 - θ .C) ^ (n - s)) := by
        dsimp only [M, c]
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
        dsimp only
        exact (Finset.mul_sum _ _ _).symm
      rw [hprod, hsum1, hsum2, one_mul, one_mul]

/-- The unconditioned literal rejection rate also satisfies $\le \alpha$ under equal randomization
and $H_0 : \theta_{\mathrm{C}} = \theta_{\mathrm{D}}$. -/
theorem rejectionRateLiteral_equalRandomizationPolicy_le_of_eq {n : ℕ} {α : ℝ} {θ : Param}
    (hθ : IsArmProb θ) (hH0 : θ .C = θ .D) (hα : 0 ≤ α) :
    rejectionRateLiteral n α θ equalRandomizationPolicy ≤ α :=
  (rejectionRateLiteral_le_rejectionRate hθ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (isAdmissiblePolicy_equalRandomizationPolicy le_rfl)).trans
    (rejectionRate_equalRandomizationPolicy_le_of_eq hθ hH0 hα)

/-! ### 5. Arm Estimator, Bias (Intended vs. Literal), and Mean Squared Error -/

/-- Adjusted sample-proportion estimator $\hat{\theta}_a(\boldsymbol{x})$: equals
$s_a(\boldsymbol{x}) / n_a(\boldsymbol{x})$ when both treatment arms have at least one observation
($\min_a n_a(\boldsymbol{x}) > 0$), and $(s_a(\boldsymbol{x}) + 1) / (n_a(\boldsymbol{x}) + 2)$
otherwise. -/
noncomputable def thetaHat (x : ArmCounts) (a : Arm) : ℝ :=
  if 0 < min x.nC x.nD then
    (x.s a : ℝ) / (x.n a : ℝ)
  else
    ((x.s a : ℝ) + 1) / ((x.n a : ℝ) + 2)

theorem thetaHat_def (x : ArmCounts) (a : Arm) :
    thetaHat x a =
      if 0 < min x.nC x.nD then
        (x.s a : ℝ) / (x.n a : ℝ)
      else
        ((x.s a : ℝ) + 1) / ((x.n a : ℝ) + 2) := by rfl

theorem thetaHat_of_min_pos {x : ArmCounts} (h : 0 < min x.nC x.nD) (a : Arm) :
    thetaHat x a = (x.s a : ℝ) / (x.n a : ℝ) := by
  simp [thetaHat_def, h]

theorem thetaHat_of_min_eq_zero {x : ArmCounts} (h : min x.nC x.nD = 0) (a : Arm) :
    thetaHat x a = ((x.s a : ℝ) + 1) / ((x.n a : ℝ) + 2) := by
  simp [thetaHat_def, h]

/-- Nonnegativity of the estimator $\hat{\theta}_a(\boldsymbol{x})$. -/
theorem thetaHat_nonneg (x : ArmCounts) (a : Arm) : 0 ≤ thetaHat x a := by
  rw [thetaHat_def]
  split_ifs <;> positivity

/-- Whenever $s_a(\boldsymbol{x}) \le n_a(\boldsymbol{x})$, the estimator satisfies
$\hat{\theta}_a(\boldsymbol{x}) \le 1$. -/
theorem thetaHat_le_one {x : ArmCounts} {a : Arm} (h : x.s a ≤ x.n a) :
    thetaHat x a ≤ 1 := by
  have hcast : (x.s a : ℝ) ≤ (x.n a : ℝ) := by exact_mod_cast h
  rw [thetaHat_def]
  split_ifs with hmin
  · have hn_pos : 0 < x.n a := by
      rw [lt_min_iff] at hmin
      cases a <;> simp [hmin.1, hmin.2]
    exact (div_le_one (by exact_mod_cast hn_pos)).mpr hcast
  · exact (div_le_one (by positivity)).mpr (by linarith)

/-- Treatment-effect bias operating characteristic
$\mathbb{E}^\pi_{\boldsymbol{\theta}}[\hat{\theta}_{\mathrm{D}}(\boldsymbol{X}_n) -
\hat{\theta}_{\mathrm{C}}(\boldsymbol{X}_n)] - (\theta_{\mathrm{D}} - \theta_{\mathrm{C}})$. -/
noncomputable def bias (n : ℕ) (θ : Param) (π : MarkovPolicy) : ℝ :=
  expectState θ π n (fun x ↦ thetaHat x .D - thetaHat x .C) - (θ .D - θ .C)

theorem bias_def (n : ℕ) (θ : Param) (π : MarkovPolicy) :
    bias n θ π =
      expectState θ π n (fun x ↦ thetaHat x .D - thetaHat x .C) - (θ .D - θ .C) := by rfl

/-- Literal unparenthesized bias display
$\mathbb{E}^\pi_{\boldsymbol{\theta}}[\hat{\theta}_{\mathrm{D}}(\boldsymbol{X}_n) -
\hat{\theta}_{\mathrm{C}}(\boldsymbol{X}_n)] - \theta_{\mathrm{D}} - \theta_{\mathrm{C}}$. -/
noncomputable def biasLiteral (n : ℕ) (θ : Param) (π : MarkovPolicy) : ℝ :=
  expectState θ π n (fun x ↦ thetaHat x .D - thetaHat x .C) - θ .D - θ .C

theorem biasLiteral_def (n : ℕ) (θ : Param) (π : MarkovPolicy) :
    biasLiteral n θ π =
      expectState θ π n (fun x ↦ thetaHat x .D - thetaHat x .C) - θ .D - θ .C := by rfl

/-- Algebraic discrepancy between `biasLiteral` and `bias`: omitting parentheses subtracts
$2 \theta_{\mathrm{C}}$. -/
theorem biasLiteral_eq_bias_sub (n : ℕ) (θ : Param) (π : MarkovPolicy) :
    biasLiteral n θ π = bias n θ π - 2 * θ .C := by
  rw [biasLiteral_def, bias_def]
  ring

private def swapArms (x : ArmCounts) : ArmCounts := ⟨x.sD, x.sC, x.nD, x.nC⟩

private lemma swapArms_involutive (x : ArmCounts) : swapArms (swapArms x) = x := by
  cases x; rfl

private lemma mem_stateSpaceAt_swapArms {n : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt n) :
    swapArms x ∈ stateSpaceAt n := by
  rw [mem_stateSpaceAt] at hx ⊢
  dsimp [swapArms]
  omega

private lemma stateProb_equalRandomizationPolicy_swapArms {n : ℕ} {θ : Param}
    (hH0 : θ .C = θ .D) {x : ArmCounts} (hx : x ∈ stateSpaceAt n) :
    stateProb θ equalRandomizationPolicy n (swapArms x) =
      stateProb θ equalRandomizationPolicy n x := by
  have hswap := mem_stateSpaceAt_swapArms hx
  rcases mem_stateSpaceAt.mp hx with ⟨_, _, hn⟩
  have hchoose : n.choose x.nD = n.choose x.nC := by
    have hsub : x.nD = n - x.nC := by omega
    have hle : x.nC ≤ n := by omega
    rw [hsub, Nat.choose_symm hle]
  rw [stateProb_eq_pathWeight_mul_bernoulliLikelihood,
    stateProb_eq_pathWeight_mul_bernoulliLikelihood,
    pathWeight_equalRandomizationPolicy hswap, pathWeight_equalRandomizationPolicy hx,
    bernoulliLikelihood_def, bernoulliLikelihood_def, prod_arm, prod_arm]
  dsimp [swapArms]
  simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D, ← hH0, hchoose]
  push_cast
  ring

private lemma thetaHat_swapArms_diff (x : ArmCounts) :
    thetaHat (swapArms x) .D - thetaHat (swapArms x) .C = -(thetaHat x .D - thetaHat x .C) := by
  simp only [thetaHat_def, swapArms, min_comm x.nD x.nC,
    ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D]
  split_ifs <;> ring

/-- By arm-exchange symmetry, under equal randomization and $H_0 : \theta_{\mathrm{C}} =
\theta_{\mathrm{D}}$, the estimator $\hat{\theta}_{\mathrm{D}} - \hat{\theta}_{\mathrm{C}}$ has
zero bias at every trial horizon $n$. -/
theorem bias_equalRandomizationPolicy_of_eq (n : ℕ) {θ : Param} (hH0 : θ .C = θ .D) :
    bias n θ equalRandomizationPolicy = 0 := by
  rw [bias_def, expectState_def, hH0, sub_self, sub_zero]
  let f : ArmCounts → ℝ := fun x ↦
    stateProb θ equalRandomizationPolicy n x * (thetaHat x .D - thetaHat x .C)
  have hbij : ∑ x ∈ stateSpaceAt n, f x = ∑ x ∈ stateSpaceAt n, f (swapArms x) :=
    Finset.sum_equiv
      { toFun := swapArms
        invFun := swapArms
        left_inv := swapArms_involutive
        right_inv := swapArms_involutive }
      (fun x ↦ ⟨mem_stateSpaceAt_swapArms,
        fun hx ↦ swapArms_involutive x ▸ mem_stateSpaceAt_swapArms hx⟩)
      (fun _ _ ↦ by simp only [Equiv.coe_fn_mk, swapArms_involutive])
  have hneg : ∀ x ∈ stateSpaceAt n, f (swapArms x) = -f x := fun x hx ↦ by
    dsimp [f]
    rw [stateProb_equalRandomizationPolicy_swapArms hH0 hx, thetaHat_swapArms_diff]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hbij
  linarith

/-- At $\boldsymbol{\theta} = (1/2, 1/2)$ under equal randomization, the intended parenthesized
`bias` equals $0$ at every horizon $n$. -/
theorem bias_one_half_equalRandomizationPolicy (n : ℕ) :
    bias n (fun _ ↦ 1 / 2) equalRandomizationPolicy = 0 :=
  bias_equalRandomizationPolicy_of_eq n rfl

/-- Errata counterexample: at $\boldsymbol{\theta} = (1/2, 1/2)$ under equal randomization, the
literal unparenthesized display `biasLiteral` evaluates to $-1$ rather than $0$. -/
theorem biasLiteral_one_half_equalRandomizationPolicy (n : ℕ) :
    biasLiteral n (fun _ ↦ 1 / 2) equalRandomizationPolicy = -1 := by
  rw [biasLiteral_eq_bias_sub, bias_one_half_equalRandomizationPolicy]
  norm_num

/-- At $\boldsymbol{\theta} = (1/2, 1/2)$ under equal randomization, `biasLiteral` is nonzero. -/
theorem biasLiteral_one_half_equalRandomizationPolicy_ne_zero (n : ℕ) :
    biasLiteral n (fun _ ↦ 1 / 2) equalRandomizationPolicy ≠ 0 := by
  rw [biasLiteral_one_half_equalRandomizationPolicy]
  norm_num

/-- Mean squared error operating characteristic
$\mathbb{E}^\pi_{\boldsymbol{\theta}}[(\hat{\theta}_{\mathrm{D}}(\boldsymbol{X}_n) -
\hat{\theta}_{\mathrm{C}}(\boldsymbol{X}_n) - (\theta_{\mathrm{D}} - \theta_{\mathrm{C}}))^2]$. -/
noncomputable def meanSquaredError (n : ℕ) (θ : Param) (π : MarkovPolicy) : ℝ :=
  expectState θ π n (fun x ↦ (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2)

theorem meanSquaredError_def (n : ℕ) (θ : Param) (π : MarkovPolicy) :
    meanSquaredError n θ π =
      expectState θ π n (fun x ↦ (thetaHat x .D - thetaHat x .C - (θ .D - θ .C)) ^ 2) := by rfl

/-- Nonnegativity of `meanSquaredError` for $\boldsymbol{\theta} \in [0, 1]^2$ and admissible
$\pi$ with $p \le 1$. -/
theorem meanSquaredError_nonneg {n : ℕ} {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    0 ≤ meanSquaredError n θ π := by
  rw [meanSquaredError_def]
  exact expectState_nonneg hθ hp hπ n (fun _ _ ↦ sq_nonneg _)

/-- Squared bias never exceeds `meanSquaredError` for $\boldsymbol{\theta} \in [0, 1]^2$ and
admissible $\pi$ with $p \le 1$. -/
theorem sq_bias_le_meanSquaredError {n : ℕ} {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π) :
    (bias n θ π) ^ 2 ≤ meanSquaredError n θ π := by
  let b := bias n θ π
  let d : ArmCounts → ℝ := fun x ↦ thetaHat x .D - thetaHat x .C - (θ .D - θ .C)
  have hd : expectState θ π n d = b := by
    dsimp [d, b]
    rw [expectState_sub, expectState_const, ← bias_def]
  have hvar : 0 ≤ expectState θ π n (fun x ↦ (d x - b) ^ 2) :=
    expectState_nonneg hθ hp hπ n (fun _ _ ↦ sq_nonneg _)
  have hexp : (fun x ↦ (d x - b) ^ 2) =
      fun x ↦ d x ^ 2 - (2 * b) * d x + b ^ 2 := by ext x; ring
  rw [hexp, expectState_add, expectState_sub, expectState_const_mul, expectState_const, hd,
    ← meanSquaredError_def] at hvar
  nlinarith

end Papers.arxiv_2401_15694
