module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "The (n,k) game with
   heterogeneous agents", arXiv:2409.09364, https://arxiv.org/abs/2409.09364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.FiniteEntrance
public import TauCeti.Probability.MarkovChain.Reachability
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Combinatorial Identities for the $(n, k)$ Game

This module defines the binary opinion states, agent roles (rejectors, consentors, random
followers, majority followers, and minority followers), initial Bernoulli product distributions,
and asynchronous single-agent update kernels on the complete social graph `Fin n`, together with
initial expectation formulas and the pairwise disagreement difference identity.

## Main declarations

- `Papers.arxiv_2409_09364.AgentRole`: behavioral types of agents in the $(n, k)$ game.
- `Papers.arxiv_2409_09364.opinionCount` / `opinionSum`: total number of agents holding
  opinion `true` (`1`).
- `Papers.arxiv_2409_09364.disagreementCount` / `disagreementSum`: total ordered pairs of
  agents holding distinct opinions (`W_t`).
- `Papers.arxiv_2409_09364.initOpinionPMF`: independent initial opinion distribution.
- `Papers.arxiv_2409_09364.asyncStepPMF` / `asyncKernel`: asynchronous transition kernel.
- `Papers.arxiv_2409_09364.disagreementSum_sub_succ_eq`: single-step disagreement difference
  formula (Lemma 7).
- `Papers.arxiv_2409_09364.all_majorityFollowers_false_of_not_decided`: consensus at `false`
  among majority followers when no decision is reached (Lemma 9).

## Source correspondence

- `main.tex`, Section 1 (definitions of opinions, agent roles,
  complete social graph, decision threshold, synchronous/asynchronous updates).
- `main.tex`, Lemma 7 (lines 177–191).
- `main.tex`, Lemma 9 (lines 208–224).
- `main.tex`, initial expectations in Proofs of Theorem 1 (line 171) and Theorem 2
  (lines 236–239).
-/

namespace Papers.arxiv_2409_09364

open MeasureTheory PaperLib ProbabilityTheory ENNReal

public section

/-- Behavioral roles of agents in the $(n, k)$ opinion game. -/
inductive AgentRole : Type
  | rejector
  | consentor
  | randomFollower
  | majorityFollower
  | minorityFollower
  deriving DecidableEq, Repr

/-- Real-valued opinion indicator: `1` for `true` and `0` for `false`. -/
@[expose] def opinionVal (b : Bool) : ℝ :=
  if b then 1 else 0

theorem opinionVal_def (b : Bool) : opinionVal b = if b then 1 else 0 :=
  rfl

@[simp]
theorem opinionVal_true : opinionVal true = 1 :=
  rfl

@[simp]
theorem opinionVal_false : opinionVal false = 0 :=
  rfl

theorem opinionVal_nonneg (b : Bool) : 0 ≤ opinionVal b := by
  cases b <;> norm_num [opinionVal]

theorem opinionVal_le_one (b : Bool) : opinionVal b ≤ 1 := by
  cases b <;> norm_num [opinionVal]

/-- Number of agents holding opinion `true` (`1`) in a configuration `x : Fin n → Bool`. -/
@[expose] def opinionCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

theorem opinionCount_def {n : ℕ} (x : Fin n → Bool) :
    opinionCount x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card :=
  rfl

theorem opinionCount_le {n : ℕ} (x : Fin n → Bool) : opinionCount x ≤ n := by
  simpa [opinionCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i = true)

/-- Real-valued sum $Z(x) = \sum_{i \in [n]} x_i$ of opinions in configuration `x`. -/
@[expose] def opinionSum {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, opinionVal (x i)

theorem opinionSum_def {n : ℕ} (x : Fin n → Bool) :
    opinionSum x = ∑ i : Fin n, opinionVal (x i) :=
  rfl

@[simp]
theorem opinionSum_eq_natCast {n : ℕ} (x : Fin n → Bool) :
    opinionSum x = (opinionCount x : ℝ) := by
  rw [opinionSum_def, opinionCount_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [opinionVal]

theorem opinionSum_nonneg {n : ℕ} (x : Fin n → Bool) : 0 ≤ opinionSum x := by
  rw [opinionSum_eq_natCast]
  exact Nat.cast_nonneg _

theorem opinionSum_le {n : ℕ} (x : Fin n → Bool) : opinionSum x ≤ (n : ℝ) := by
  rw [opinionSum_eq_natCast]
  exact Nat.cast_le.mpr (opinionCount_le x)

theorem opinionSum_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    opinionSum (Function.update x i b) =
      opinionSum x + opinionVal b - opinionVal (x i) := by
  simp only [opinionSum_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ opinionVal (x j)) (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, opinionVal (Function.update x i b j) =
      ∑ j ∈ Finset.univ.erase i, opinionVal (x j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hsum]
  ring

/-- A decision is reached at configuration `x` when at least `k` agents hold opinion `true`. -/
@[expose] def decided {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Prop :=
  k ≤ opinionCount x

theorem decided_def {n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    decided k x = (k ≤ opinionCount x) :=
  rfl

@[simp]
theorem decided_iff {n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    decided k x ↔ k ≤ opinionCount x :=
  Iff.rfl

/-- A decision is reached in finite time along trajectory `ω` if `decided k (ω t)` holds for some
`t : ℕ`. -/
@[expose] def decidedInFiniteTime {n : ℕ} (k : ℕ) (ω : ℕ → Fin n → Bool) : Prop :=
  ∃ t : ℕ, decided k (ω t)

theorem decidedInFiniteTime_def {n : ℕ} (k : ℕ) (ω : ℕ → Fin n → Bool) :
    decidedInFiniteTime k ω = ∃ t : ℕ, decided k (ω t) :=
  rfl

@[simp]
theorem decidedInFiniteTime_iff {n : ℕ} (k : ℕ) (ω : ℕ → Fin n → Bool) :
    decidedInFiniteTime k ω ↔ ∃ t : ℕ, decided k (ω t) :=
  Iff.rfl

/-- Number of ordered pairs $(i, j) \in [n]^2$ with $x_i \neq x_j$. -/
@[expose] def disagreementCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if x i ≠ x j then 1 else 0

theorem disagreementCount_def {n : ℕ} (x : Fin n → Bool) :
    disagreementCount x = ∑ i : Fin n, ∑ j : Fin n, if x i ≠ x j then 1 else 0 :=
  rfl

/-- Real-valued pairwise disagreement total
$W(x) = \sum_{i, j \in [n]} \mathbbm{1}\{x_i \neq x_j\}$. -/
@[expose] def disagreementSum {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if x i ≠ x j then (1 : ℝ) else 0

theorem disagreementSum_def {n : ℕ} (x : Fin n → Bool) :
    disagreementSum x = ∑ i : Fin n, ∑ j : Fin n, if x i ≠ x j then (1 : ℝ) else 0 :=
  rfl

@[simp]
theorem disagreementSum_eq_natCast {n : ℕ} (x : Fin n → Bool) :
    disagreementSum x = (disagreementCount x : ℝ) := by
  simp only [disagreementSum_def, disagreementCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem disagreementSum_nonneg {n : ℕ} (x : Fin n → Bool) : 0 ≤ disagreementSum x := by
  rw [disagreementSum_eq_natCast]
  exact Nat.cast_nonneg _

theorem disagreementCount_eq_two_mul {n : ℕ} (x : Fin n → Bool) :
    disagreementCount x = 2 * opinionCount x * (n - opinionCount x) := by
  let S1 := Finset.univ.filter fun i : Fin n ↦ x i = true
  let S0 := Finset.univ.filter fun i : Fin n ↦ x i = false
  have hpart : S1.card + S0.card = n := by
    have hdisj : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun i _ h1 h0 ↦ by simp_all
    have hunion : S1 ∪ S0 = Finset.univ := by
      ext i
      simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS0 : S0.card = n - opinionCount x := by
    change S0.card = n - S1.card
    omega
  rw [disagreementCount_def]
  have hinner (i : Fin n) :
      (∑ j : Fin n, if x i ≠ x j then 1 else 0) =
        if x i = true then S0.card else S1.card := by
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, S1, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
    · simp only [↓reduceIte, ne_eq, S0, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ x i = true)]
  have h1 : (∑ i ∈ S1, if x i = true then S0.card else S1.card) = S1.card * S0.card := by
    have hcongr : (∑ i ∈ S1, if x i = true then S0.card else S1.card) = ∑ _i ∈ S1, S0.card :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have h0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬x i = true),
      if x i = true then S0.card else S1.card) = S0.card * S1.card := by
    have hfeq : Finset.univ.filter (fun i : Fin n ↦ ¬x i = true) = S0 := by
      ext i; simp [S0]
    rw [hfeq]
    have hcongr : (∑ i ∈ S0, if x i = true then S0.card else S1.card) = ∑ _i ∈ S0, S1.card :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  change (∑ i ∈ S1, _) + _ = _
  rw [h1, h0, hS0]
  change opinionCount x * (n - opinionCount x) + (n - opinionCount x) * opinionCount x = _
  ring

theorem disagreementSum_eq_two_mul {n : ℕ} (x : Fin n → Bool) :
    disagreementSum x = 2 * (opinionCount x : ℝ) * ((n - opinionCount x : ℕ) : ℝ) := by
  rw [disagreementSum_eq_natCast, disagreementCount_eq_two_mul]
  push_cast
  ring

theorem disagreementSum_le {n : ℕ} (x : Fin n → Bool) :
    disagreementSum x ≤ (n : ℝ) ^ 2 := by
  rw [disagreementSum_eq_two_mul]
  have h1 : (opinionCount x : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (opinionCount_le x)
  have h2 : ((n - opinionCount x : ℕ) : ℝ) = (n : ℝ) - (opinionCount x : ℝ) :=
    Nat.cast_sub (opinionCount_le x)
  rw [h2]
  nlinarith [sq_nonneg (2 * (opinionCount x : ℝ) - (n : ℝ))]

/-- **Single-step disagreement difference formula (Lemma `lemma:W_t`)**: when only agent `k`
updates from `x k` to `b`, the change `W(x) - W(Function.update x k b)` equals
`2 * ∑ j ∈ univ.erase k, (𝟙{x k ≠ x j} - 𝟙{x k = x j}) * 𝟙{x k ≠ b}`. -/
theorem disagreementSum_sub_succ_eq {n : ℕ} (x : Fin n → Bool) (k : Fin n) (b : Bool) :
    disagreementSum x - disagreementSum (Function.update x k b) =
      2 * ∑ j ∈ Finset.univ.erase k,
        ((if x k ≠ x j then (1 : ℝ) else 0) - (if x k = x j then (1 : ℝ) else 0)) *
          (if x k ≠ b then (1 : ℝ) else 0) := by
  let y := Function.update x k b
  have hy_ne (j : Fin n) (hj : j ≠ k) : y j = x j := Function.update_of_ne hj b x
  have hy_k : y k = b := Function.update_self k b x
  have hdecomp (z : Fin n → Bool) :
      disagreementSum z =
        (∑ j ∈ Finset.univ.erase k, if z k ≠ z j then (1 : ℝ) else 0) +
        (∑ i ∈ Finset.univ.erase k, if z i ≠ z k then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          if z i ≠ z j then (1 : ℝ) else 0 := by
    simp only [disagreementSum_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hrow : (∑ j : Fin n, if z k ≠ z j then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase k, if z k ≠ z j then (1 : ℝ) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp
    have hrest : (∑ i ∈ Finset.univ.erase k, ∑ j : Fin n, if z i ≠ z j then (1 : ℝ) else 0) =
        (∑ i ∈ Finset.univ.erase k, if z i ≠ z k then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
            if z i ≠ z j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    rw [hrow, hrest]
    ring
  rw [hdecomp x, hdecomp y]
  have hoff : (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
      if x i ≠ x j then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        if y i ≠ y j then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hy_ne i (Finset.ne_of_mem_erase hi), hy_ne j (Finset.ne_of_mem_erase hj)]
  have hsymm (z : Fin n → Bool) :
      (∑ i ∈ Finset.univ.erase k, if z i ≠ z k then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase k, if z k ≠ z j then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : z k = z j <;> simp [h, eq_comm]
  rw [hsymm x, hsymm y, hoff]
  have hdiff :
      2 * (∑ j ∈ Finset.univ.erase k, if x k ≠ x j then (1 : ℝ) else 0) -
        2 * (∑ j ∈ Finset.univ.erase k, if y k ≠ y j then (1 : ℝ) else 0) =
      2 * ∑ j ∈ Finset.univ.erase k,
        ((if x k ≠ x j then (1 : ℝ) else 0) - (if y k ≠ y j then (1 : ℝ) else 0)) := by
    rw [← mul_sub, Finset.sum_sub_distrib]
  calc
    (∑ j ∈ Finset.univ.erase k, if x k ≠ x j then (1 : ℝ) else 0) +
        (∑ j ∈ Finset.univ.erase k, if x k ≠ x j then (1 : ℝ) else 0) +
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          if y i ≠ y j then (1 : ℝ) else 0) -
      ((∑ j ∈ Finset.univ.erase k, if y k ≠ y j then (1 : ℝ) else 0) +
        (∑ j ∈ Finset.univ.erase k, if y k ≠ y j then (1 : ℝ) else 0) +
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          if y i ≠ y j then (1 : ℝ) else 0))
      = 2 * (∑ j ∈ Finset.univ.erase k, if x k ≠ x j then (1 : ℝ) else 0) -
          2 * (∑ j ∈ Finset.univ.erase k, if y k ≠ y j then (1 : ℝ) else 0) := by ring
    _ = 2 * ∑ j ∈ Finset.univ.erase k,
          ((if x k ≠ x j then (1 : ℝ) else 0) - (if y k ≠ y j then (1 : ℝ) else 0)) := hdiff
    _ = 2 * ∑ j ∈ Finset.univ.erase k,
          ((if x k ≠ x j then (1 : ℝ) else 0) - (if x k = x j then (1 : ℝ) else 0)) *
            (if x k ≠ b then (1 : ℝ) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hy_k, hy_ne j (Finset.ne_of_mem_erase hj)]
        cases hxk : x k <;> cases hxj : x j <;> cases hb : b <;> simp

/-- Number of agents with role `r`. -/
@[expose] def roleCount {n : ℕ} (roles : Fin n → AgentRole) (r : AgentRole) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ roles i = r).card

theorem roleCount_def {n : ℕ} (roles : Fin n → AgentRole) (r : AgentRole) :
    roleCount roles r = (Finset.univ.filter fun i : Fin n ↦ roles i = r).card :=
  rfl

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬p a).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a <;> simp [ha]

/-- Initial opinion PMF of a single agent with role `r`: rejectors start at `false`, consentors
start at `true`, and followers start at `Bernoulli(1/2)`. -/
@[expose] noncomputable def initAgentPMF (r : AgentRole) : PMF Bool :=
  match r with
  | .rejector => PMF.pure false
  | .consentor => PMF.pure true
  | .randomFollower | .majorityFollower | .minorityFollower =>
      InformationTheory.bernoulliPMF (1 / 2)

@[simp]
theorem initAgentPMF_rejector : initAgentPMF .rejector = PMF.pure false :=
  rfl

@[simp]
theorem initAgentPMF_consentor : initAgentPMF .consentor = PMF.pure true :=
  rfl

theorem initAgentPMF_apply_true_toReal (r : AgentRole) :
    (initAgentPMF r true).toReal =
      match r with
      | .rejector => 0
      | .consentor => 1
      | .randomFollower | .majorityFollower | .minorityFollower => 1 / 2 := by
  cases r
  · simp [initAgentPMF]
  · simp [initAgentPMF]
  all_goals
    simp only [initAgentPMF,
      InformationTheory.bernoulliPMF_apply_true (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num

theorem initAgentPMF_apply_false_toReal (r : AgentRole) :
    (initAgentPMF r false).toReal =
      match r with
      | .rejector => 1
      | .consentor => 0
      | .randomFollower | .majorityFollower | .minorityFollower => 1 / 2 := by
  cases r
  · simp [initAgentPMF]
  · simp [initAgentPMF]
  all_goals
    simp only [initAgentPMF,
      InformationTheory.bernoulliPMF_apply_false (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num

/-- Joint initial product PMF on `Fin n → Bool` induced by `roles`. -/
noncomputable def initOpinionPMF {n : ℕ} (roles : Fin n → AgentRole) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x : Fin n → Bool ↦ ∏ i : Fin n, initAgentPMF (roles i) (x i)) <| by
    classical
    have hprod := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ initAgentPMF (roles i) b)).symm
    rw [hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simpa [tsum_fintype] using (initAgentPMF (roles i)).tsum_coe

theorem initOpinionPMF_apply {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) :
    initOpinionPMF roles x = ∏ i : Fin n, initAgentPMF (roles i) (x i) :=
  PMF.ofFintype_apply _ _

theorem initOpinionPMF_prob_true {n : ℕ} (roles : Fin n → AgentRole) (i : Fin n) :
    (∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal * opinionVal (x i)) =
      (initAgentPMF (roles i) true).toReal := by
  classical
  simp only [initOpinionPMF_apply, ENNReal.toReal_prod]
  let g : Fin n → Bool → ℝ := fun r b ↦
    (initAgentPMF (roles r) b).toReal * (if r = i then opinionVal b else 1)
  have hsum : (∑ x : Fin n → Bool, (∏ r : Fin n, (initAgentPMF (roles r) (x r)).toReal) *
      opinionVal (x i)) = ∑ x : Fin n → Bool, ∏ r : Fin n, g r (x r) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [g, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ i (fun r ↦ opinionVal (x r)), Finset.mem_univ, ↓reduceIte]
  rw [hsum, ← Fintype.prod_sum g]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∑ b : Bool, g i b) = (initAgentPMF (roles i) true).toReal := by
    simp [g]
  have hrest : (∏ r ∈ Finset.univ.erase i, ∑ b : Bool, g r b) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hne : r ≠ i := Finset.ne_of_mem_erase hr
    simp only [g, hne, ↓reduceIte, mul_one, Fintype.sum_bool]
    cases roles r <;> simp [initAgentPMF_apply_true_toReal, initAgentPMF_apply_false_toReal] <;>
      norm_num
  rw [hi, hrest, mul_one]

theorem initOpinionPMF_prob_ne {n : ℕ} (roles : Fin n → AgentRole) {i j : Fin n} (hij : i ≠ j) :
    (∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal *
      (if x i ≠ x j then (1 : ℝ) else 0)) =
      (initAgentPMF (roles i) true).toReal * (initAgentPMF (roles j) false).toReal +
        (initAgentPMF (roles i) false).toReal * (initAgentPMF (roles j) true).toReal := by
  classical
  have hsplit (x : Fin n → Bool) :
      (if x i ≠ x j then (1 : ℝ) else 0) =
        (if x i = true then (1 : ℝ) else 0) * (if x j = false then (1 : ℝ) else 0) +
        (if x i = false then (1 : ℝ) else 0) * (if x j = true then (1 : ℝ) else 0) := by
    cases x i <;> cases x j <;> simp
  have hpair (bi bj : Bool) :
      (∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal *
        ((if x i = bi then (1 : ℝ) else 0) * (if x j = bj then (1 : ℝ) else 0))) =
        (initAgentPMF (roles i) bi).toReal * (initAgentPMF (roles j) bj).toReal := by
    simp only [initOpinionPMF_apply, ENNReal.toReal_prod]
    let f : Fin n → Bool → ℝ := fun r b ↦
      (initAgentPMF (roles r) b).toReal *
        ((if r = i then (if b = bi then 1 else 0) else 1) *
         (if r = j then (if b = bj then 1 else 0) else 1))
    have hterm (x : Fin n → Bool) :
        (∏ r : Fin n, (initAgentPMF (roles r) (x r)).toReal) *
          ((if x i = bi then (1 : ℝ) else 0) * (if x j = bj then (1 : ℝ) else 0)) =
          ∏ r : Fin n, f r (x r) := by
      simp only [f, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ i (fun r ↦ if x r = bi then (1 : ℝ) else 0),
        Finset.prod_ite_eq' Finset.univ j (fun r ↦ if x r = bj then (1 : ℝ) else 0),
        Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm]
    rw [← Fintype.prod_sum f]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hi_sum : (∑ b : Bool, f i b) = (initAgentPMF (roles i) bi).toReal := by
      cases bi <;> simp [f, hij]
    have hj_sum : (∑ b : Bool, f j b) = (initAgentPMF (roles j) bj).toReal := by
      cases bj <;> simp [f, hij.symm]
    have hrest : (∏ r ∈ (Finset.univ.erase i).erase j, ∑ b : Bool, f r b) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp only [f, hri, hrj, ↓reduceIte, mul_one, Fintype.sum_bool]
      cases roles r <;> simp [initAgentPMF_apply_true_toReal, initAgentPMF_apply_false_toReal] <;>
        norm_num
    rw [hi_sum, hj_sum, hrest, mul_one]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  rw [hpair true false, hpair false true]

/-- Initial expected opinion sum $\mathbb{E}[Z_0] = (n - n_r) / 2$ when all agents are rejectors
or random followers. -/
theorem initOpinionPMF_expected_opinionSum {n : ℕ} (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower) :
    (∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal * opinionSum x) =
      ((n - roleCount roles .rejector : ℕ) : ℝ) / 2 := by
  simp only [opinionSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [initOpinionPMF_prob_true]
  have hterm (i : Fin n) :
      (initAgentPMF (roles i) true).toReal =
        if roles i = .rejector then 0 else (1 / 2 : ℝ) := by
    rcases hroles i with h | h <;> simp [h, initAgentPMF_apply_true_toReal]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ roles i = .rejector)]
  have hrej : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ roles i = .rejector),
      if roles i = .rejector then (0 : ℝ) else 1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  have hfol : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector),
      if roles i = .rejector then (0 : ℝ) else 1 / 2) =
      ((n - roleCount roles .rejector : ℕ) : ℝ) * (1 / 2) := by
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector)).card =
        n - roleCount roles .rejector := by
      have htot := card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ roles i = .rejector)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      rw [roleCount_def]
      omega
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector),
        if roles i = .rejector then (0 : ℝ) else (1 / 2 : ℝ)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector), (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hrej, hfol]
  ring

/-- Initial expected disagreement total
$\mathbb{E}[W_0] = \frac{1}{2}[(n - n_c - n_r)(n + n_c + n_r - 1) + 4 n_c n_r]$ when all agents are
rejectors, consentors, or followers. -/
theorem initOpinionPMF_expected_disagreementSum {n : ℕ} (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨
        roles i = .randomFollower ∨ roles i = .majorityFollower ∨ roles i = .minorityFollower) :
    (∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal * disagreementSum x) =
      (((n - roleCount roles .consentor - roleCount roles .rejector : ℕ) : ℝ) *
        ((n + roleCount roles .consentor + roleCount roles .rejector - 1 : ℕ) : ℝ) +
        4 * (roleCount roles .consentor : ℝ) * (roleCount roles .rejector : ℝ)) / 2 := by
  by_cases hn : n = 0
  · subst hn; simp [disagreementCount_def, roleCount_def]
  let S_r := Finset.univ.filter fun i : Fin n ↦ roles i = .rejector
  let S_c := Finset.univ.filter fun i : Fin n ↦ roles i = .consentor
  let S_f := Finset.univ.filter fun i : Fin n ↦
    roles i ≠ .rejector ∧ roles i ≠ .consentor
  have hrc : roleCount roles .rejector + roleCount roles .consentor + S_f.card = n := by
    have h1 : S_r.card + (Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).card = n := by
      simpa [S_r] using card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ roles i = .rejector)
    have h2 : S_c.card + S_f.card =
        (Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).card := by
      have hsub : (Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).filter
          (fun i ↦ roles i = .consentor) = S_c := by
        ext i; simp only [S_c, Finset.mem_filter]; constructor
        · rintro ⟨⟨_, _⟩, hc⟩; exact ⟨Finset.mem_univ i, hc⟩
        · rintro ⟨_, hc⟩; exact ⟨⟨Finset.mem_univ i, by simp [hc]⟩, hc⟩
      have hsub2 : (Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).filter
          (fun i ↦ ¬roles i = .consentor) = S_f := by
        ext i; simp [S_f]
      rw [← hsub, ← hsub2]
      exact card_filter_add_card_filter_not _ _
    rw [roleCount_def, roleCount_def]
    change S_r.card + S_c.card + S_f.card = n
    omega
  have hSf_card : S_f.card = n - roleCount roles .consentor - roleCount roles .rejector := by
    omega
  have hbound : roleCount roles .consentor + roleCount roles .rejector ≤ n := by omega
  have h1_le : 1 ≤ n + roleCount roles .consentor + roleCount roles .rejector := by omega
  simp only [disagreementSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcomm3 : ∀ i : Fin n,
      (∑ x : Fin n → Bool, ∑ j : Fin n,
        (initOpinionPMF roles x).toReal * (if x i ≠ x j then (1 : ℝ) else 0)) =
      ∑ j : Fin n, ∑ x : Fin n → Bool,
        (initOpinionPMF roles x).toReal * (if x i ≠ x j then (1 : ℝ) else 0) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hcomm3]
  have hpair_val (i j : Fin n) :
      (∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal *
        (if x i ≠ x j then (1 : ℝ) else 0)) =
        if i = j then 0
        else if (roles i = .consentor ∧ roles j = .rejector) ∨
                (roles i = .rejector ∧ roles j = .consentor) then 1
        else if (roles i = .rejector ∧ roles j = .rejector) ∨
                (roles i = .consentor ∧ roles j = .consentor) then 0
        else (1 / 2 : ℝ) := by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, initOpinionPMF_prob_ne roles hij]
      rcases hroles i with hi | hi | hi | hi | hi <;>
        rcases hroles j with hj | hj | hj | hj | hj <;>
        simp [hi, hj, initAgentPMF_apply_true_toReal, initAgentPMF_apply_false_toReal] <;>
        norm_num
  simp_rw [hpair_val]
  have hrow (i : Fin n) :
      (∑ j : Fin n,
        if i = j then (0 : ℝ)
        else if (roles i = .consentor ∧ roles j = .rejector) ∨
                (roles i = .rejector ∧ roles j = .consentor) then 1
        else if (roles i = .rejector ∧ roles j = .rejector) ∨
                (roles i = .consentor ∧ roles j = .consentor) then 0
        else 1 / 2) =
        if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
          ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2) := by
    rcases hroles i with hi | hi | hi | hi | hi
    · simp only [hi, ↓reduceIte, reduceCtorEq, false_and, true_and, or_false, false_or]
      have hsum : (∑ j : Fin n, if i = j then (0 : ℝ)
          else if roles j = .consentor then 1
          else if roles j = .rejector then 0 else 1 / 2) =
          (∑ j ∈ S_c, (1 : ℝ)) + ∑ j ∈ S_f, (1 / 2 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin n ↦ roles j = .consentor)]
        have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ roles j = .consentor),
            if i = j then (0 : ℝ) else if roles j = .consentor then 1
            else if roles j = .rejector then 0 else 1 / 2) = ∑ j ∈ S_c, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjc := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h ↦ by subst h; simp [hi] at hjc
          simp [hne, hjc]
        have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .consentor),
            if i = j then (0 : ℝ) else if roles j = .consentor then 1
            else if roles j = .rejector then 0 else 1 / 2) = ∑ j ∈ S_f, (1 / 2 : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .consentor))
            (fun j : Fin n ↦ roles j = .rejector)]
          have h2a : (∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .consentor)).filter
              (fun j ↦ roles j = .rejector),
              if i = j then (0 : ℝ) else if roles j = .consentor then 1
              else if roles j = .rejector then 0 else 1 / 2) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjr := (Finset.mem_filter.mp hj).2
            split_ifs <;> simp_all
          have h2b : (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .consentor)).filter
              (fun j ↦ ¬roles j = .rejector) = S_f := by
            ext j; simp only [S_f, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [h2a, zero_add, h2b]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have ⟨hjr, hjc⟩ := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h ↦ by subst h; exact hjr hi
          simp [hne, hjc, hjr]
        rw [h1, h2]
      rw [hsum]
      simp [Finset.sum_const, nsmul_eq_mul]
    · simp only [hi, reduceCtorEq, ↓reduceIte, true_and, false_and, or_false, false_or]
      have hsum : (∑ j : Fin n, if i = j then (0 : ℝ)
          else if roles j = .rejector then 1
          else if roles j = .consentor then 0 else 1 / 2) =
          (∑ j ∈ S_r, (1 : ℝ)) + ∑ j ∈ S_f, (1 / 2 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin n ↦ roles j = .rejector)]
        have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ roles j = .rejector),
            if i = j then (0 : ℝ) else if roles j = .rejector then 1
            else if roles j = .consentor then 0 else 1 / 2) = ∑ j ∈ S_r, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h ↦ by subst h; simp [hi] at hjr
          simp [hne, hjr]
        have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector),
            if i = j then (0 : ℝ) else if roles j = .rejector then 1
            else if roles j = .consentor then 0 else 1 / 2) = ∑ j ∈ S_f, (1 / 2 : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector))
            (fun j : Fin n ↦ roles j = .consentor)]
          have h2a : (∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector)).filter
              (fun j ↦ roles j = .consentor),
              if i = j then (0 : ℝ) else if roles j = .rejector then 1
              else if roles j = .consentor then 0 else 1 / 2) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjc := (Finset.mem_filter.mp hj).2
            split_ifs <;> simp_all
          have h2b : (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector)).filter
              (fun j ↦ ¬roles j = .consentor) = S_f := by
            ext j; simp [S_f]
          rw [h2a, zero_add, h2b]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have ⟨hjr, hjc⟩ := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h ↦ by subst h; exact hjc hi
          simp [hne, hjr, hjc]
        rw [h1, h2]
      rw [hsum]
      simp [Finset.sum_const, nsmul_eq_mul]
    all_goals
      simp only [hi, reduceCtorEq, ↓reduceIte, false_and, or_self]
      have hif : i ∈ S_f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩
      have hsum : (∑ j : Fin n, if i = j then (0 : ℝ) else (1 / 2 : ℝ)) =
          (∑ j ∈ S_r, (1 / 2 : ℝ)) + (∑ j ∈ S_c, (1 / 2 : ℝ)) +
            ∑ j ∈ S_f.erase i, (1 / 2 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin n ↦ roles j = .rejector)]
        have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ roles j = .rejector),
            if i = j then (0 : ℝ) else (1 / 2 : ℝ)) = ∑ j ∈ S_r, (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h ↦ by subst h; simp [hi] at hjr
          simp [hne]
        have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector),
            if i = j then (0 : ℝ) else (1 / 2 : ℝ)) =
            (∑ j ∈ S_c, (1 / 2 : ℝ)) + ∑ j ∈ S_f.erase i, (1 / 2 : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector))
            (fun j : Fin n ↦ roles j = .consentor)]
          have h2a : (∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector)).filter
              (fun j ↦ roles j = .consentor),
              if i = j then (0 : ℝ) else (1 / 2 : ℝ)) = ∑ j ∈ S_c, (1 / 2 : ℝ) := by
            have hsc : (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector)).filter
                (fun j ↦ roles j = .consentor) = S_c := by
              ext j; simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
              · rintro ⟨_, hc⟩; exact hc
              · intro hc; exact ⟨by simp [hc], hc⟩
            rw [hsc]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjc := (Finset.mem_filter.mp hj).2
            have hne : i ≠ j := fun h ↦ by subst h; simp [hi] at hjc
            simp [hne]
          have h2b : (Finset.univ.filter (fun j : Fin n ↦ ¬roles j = .rejector)).filter
              (fun j ↦ ¬roles j = .consentor) = S_f := by
            ext j; simp [S_f]
          rw [h2a, h2b]
          congr 1
          rw [← Finset.add_sum_erase S_f _ hif]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [(Finset.ne_of_mem_erase hj).symm]
        rw [h1, h2, add_assoc]
      rw [hsum]
      simp [Finset.sum_const, Finset.card_erase_of_mem hif, nsmul_eq_mul]
  simp_rw [hrow]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ roles i = .rejector)]
  have hpart1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ roles i = .rejector),
      if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
      else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
      else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
        ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) =
      (S_r.card : ℝ) * ((S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)) := by
    have hcongr : (∑ i ∈ S_r,
        if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
          ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) =
        ∑ _i ∈ S_r, ((S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    change (∑ i ∈ S_r, _) = _
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart1, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector))
    (fun i : Fin n ↦ roles i = .consentor)]
  have hpart2 : (∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector)).filter
      (fun i ↦ roles i = .consentor),
      if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
      else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
      else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
        ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) =
      (S_c.card : ℝ) * ((S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)) := by
    have hsc : (Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector)).filter
        (fun i ↦ roles i = .consentor) = S_c := by
      ext i; simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨_, hc⟩; exact hc
      · intro hc; exact ⟨by simp [hc], hc⟩
    rw [hsc]
    have hcongr : (∑ i ∈ S_c,
        if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
          ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) =
        ∑ _i ∈ S_c, ((S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hic := (Finset.mem_filter.mp hi).2
        simp [hic]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hpart3 : (∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector)).filter
      (fun i ↦ ¬roles i = .consentor),
      if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
      else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
      else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
        ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) =
      (S_f.card : ℝ) * ((S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
        ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) := by
    have hsf : (Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector)).filter
        (fun i ↦ ¬roles i = .consentor) = S_f := by
      ext i; simp [S_f]
    rw [hsf]
    have hcongr : (∑ i ∈ S_f,
        if roles i = .rejector then (S_c.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else if roles i = .consentor then (S_r.card : ℝ) + (S_f.card : ℝ) * (1 / 2)
        else (S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
          ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) =
        ∑ _i ∈ S_f, ((S_r.card : ℝ) * (1 / 2) + (S_c.card : ℝ) * (1 / 2) +
          ((S_f.card - 1 : ℕ) : ℝ) * (1 / 2)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have ⟨hir, hic⟩ := (Finset.mem_filter.mp hi).2
        simp [hir, hic]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart2, hpart3, hSf_card]
  have hSr : (S_r.card : ℝ) = (roleCount roles .rejector : ℝ) := rfl
  have hSc : (S_c.card : ℝ) = (roleCount roles .consentor : ℝ) := rfl
  rw [hSr, hSc]
  by_cases hSf0 : n - roleCount roles .consentor - roleCount roles .rejector = 0
  · simp [hSf0]
    ring
  · have hSf1 : 1 ≤ n - roleCount roles .consentor - roleCount roles .rejector :=
      Nat.pos_of_ne_zero hSf0
    have hnc_le : roleCount roles .consentor ≤ n := le_trans (Nat.le_add_right _ _) hbound
    have hnr_le : roleCount roles .rejector ≤ n - roleCount roles .consentor := by omega
    rw [Nat.cast_sub hSf1, Nat.cast_sub h1_le, Nat.cast_sub hnr_le, Nat.cast_sub hnc_le]
    push_cast
    ring

/-- Majority opinion update for agent `i` on the complete graph `Fin n`: adopts `true` if strictly
more neighbors hold `true` than `false`, adopts `false` if strictly more neighbors hold `false` than
`true`, and retains `x i` on a tie. -/
@[expose] def majorityUpdate {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Bool :=
  let c1 := ((Finset.univ.erase i).filter fun j ↦ x j = true).card
  let c0 := ((Finset.univ.erase i).filter fun j ↦ x j = false).card
  if c0 < c1 then true else if c1 < c0 then false else x i

theorem majorityUpdate_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    majorityUpdate x i =
      let c1 := ((Finset.univ.erase i).filter fun j ↦ x j = true).card
      let c0 := ((Finset.univ.erase i).filter fun j ↦ x j = false).card
      if c0 < c1 then true else if c1 < c0 then false else x i :=
  rfl

/-- Minority opinion update for agent `i` on the complete graph `Fin n`: adopts `true` if strictly
fewer neighbors hold `true` than `false`, adopts `false` if strictly fewer neighbors hold `false`
than `true`, and retains `x i` on a tie. -/
@[expose] def minorityUpdate {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Bool :=
  let c1 := ((Finset.univ.erase i).filter fun j ↦ x j = true).card
  let c0 := ((Finset.univ.erase i).filter fun j ↦ x j = false).card
  if c1 < c0 then true else if c0 < c1 then false else x i

theorem minorityUpdate_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    minorityUpdate x i =
      let c1 := ((Finset.univ.erase i).filter fun j ↦ x j = true).card
      let c0 := ((Finset.univ.erase i).filter fun j ↦ x j = false).card
      if c1 < c0 then true else if c0 < c1 then false else x i :=
  rfl

theorem erase_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Single-agent asynchronous update PMF at configuration `x` when `2 ≤ n`. -/
@[expose] noncomputable def agentUpdatePMF {n : ℕ} (hn : 2 ≤ n) (r : AgentRole)
    (x : Fin n → Bool) (i : Fin n) : PMF Bool :=
  match r with
  | .rejector => PMF.pure false
  | .consentor => PMF.pure true
  | .randomFollower =>
      (PMF.uniformOfFinset (Finset.univ.erase i) (erase_nonempty_of_two_le hn i)).map x
  | .majorityFollower => PMF.pure (majorityUpdate x i)
  | .minorityFollower => PMF.pure (minorityUpdate x i)

theorem agentUpdatePMF_def {n : ℕ} (hn : 2 ≤ n) (r : AgentRole)
    (x : Fin n → Bool) (i : Fin n) :
    agentUpdatePMF hn r x i =
      match r with
      | .rejector => PMF.pure false
      | .consentor => PMF.pure true
      | .randomFollower =>
          (PMF.uniformOfFinset (Finset.univ.erase i) (erase_nonempty_of_two_le hn i)).map x
      | .majorityFollower => PMF.pure (majorityUpdate x i)
      | .minorityFollower => PMF.pure (minorityUpdate x i) :=
  rfl

@[simp]
theorem agentUpdatePMF_rejector {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) (i : Fin n) :
    agentUpdatePMF hn .rejector x i = PMF.pure false :=
  rfl

@[simp]
theorem agentUpdatePMF_consentor {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) (i : Fin n) :
    agentUpdatePMF hn .consentor x i = PMF.pure true :=
  rfl

@[simp]
theorem agentUpdatePMF_randomFollower {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) (i : Fin n) :
    agentUpdatePMF hn .randomFollower x i =
      (PMF.uniformOfFinset (Finset.univ.erase i) (erase_nonempty_of_two_le hn i)).map x :=
  rfl

@[simp]
theorem agentUpdatePMF_majorityFollower {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) (i : Fin n) :
    agentUpdatePMF hn .majorityFollower x i = PMF.pure (majorityUpdate x i) :=
  rfl

@[simp]
theorem agentUpdatePMF_minorityFollower {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) (i : Fin n) :
    agentUpdatePMF hn .minorityFollower x i = PMF.pure (minorityUpdate x i) :=
  rfl

/-- Asynchronous one-step transition PMF on `Fin n → Bool` when `2 ≤ n`. -/
@[expose] noncomputable def asyncStepPMF {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (x : Fin n → Bool) : PMF (Fin n → Bool) :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  (PMF.uniformFintype (Fin n)).bind fun i ↦
    (agentUpdatePMF hn (roles i) x i).map (Function.update x i)

theorem asyncStepPMF_def {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (x : Fin n → Bool) :
    asyncStepPMF hn roles x =
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (PMF.uniformFintype (Fin n)).bind fun i ↦
        (agentUpdatePMF hn (roles i) x i).map (Function.update x i) :=
  rfl

theorem asyncStepPMF_sum_mul {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (x : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    (∑ y : Fin n → Bool, (asyncStepPMF hn roles x y).toReal * f y) =
      ((n : ℝ))⁻¹ * ∑ i : Fin n, ∑ b : Bool,
        (agentUpdatePMF hn (roles i) x i b).toReal * f (Function.update x i b) := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hstep (y : Fin n → Bool) :
      (asyncStepPMF hn roles x y).toReal =
        ((n : ℝ))⁻¹ * ∑ i : Fin n, ∑ b : Bool,
          if y = Function.update x i b then (agentUpdatePMF hn (roles i) x i b).toReal else 0 := by
    rw [asyncStepPMF_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs <;> simp
      · intro b _
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact zero_ne_top
    · intro i _
      exact mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [hstep, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → Bool)) (t := Finset.univ (α := Fin n))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → Bool)) (t := Finset.univ (α := Bool))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp

/-- Asynchronous $(n, k)$ game transition kernel on `Fin n → Bool` when `2 ≤ n`. -/
@[expose] noncomputable def asyncKernel {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole) :
    Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.ofPMF (asyncStepPMF hn roles)

theorem asyncKernel_def {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole) :
    asyncKernel hn roles = Kernel.ofPMF (asyncStepPMF hn roles) :=
  rfl

@[simp]
theorem asyncKernel_apply {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (x : Fin n → Bool) :
    asyncKernel hn roles x = (asyncStepPMF hn roles x).toMeasure :=
  Kernel.ofPMF_apply _ _

instance {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole) :
    IsMarkovKernel (asyncKernel hn roles) := by
  unfold asyncKernel
  infer_instance

/-- **Consensus at `0` among majority followers when no decision is made (Lemma
`lemma:opinion 0 in MF`)**: at any absorbing state `x` of the asynchronous game with `n_r`
rejectors, `n_c` consentors, and majority followers (`k ≤ n - n_r`), if no decision is made
(`opinionCount x < k`) then all majority followers hold `false`. -/
theorem all_majorityFollowers_false_of_not_decided {n k : ℕ} (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower)
    (hk2 : k ≤ n - roleCount roles .rejector)
    {x : Fin n → Bool}
    (hcon : ∀ i : Fin n, roles i = .consentor → x i = true)
    (hfix : ∀ i : Fin n, roles i = .majorityFollower → majorityUpdate x i = x i)
    (hnodec : ¬decided k x) :
    ∀ i : Fin n, roles i = .majorityFollower → x i = false := by
  have hno_diff : ∀ i j : Fin n, roles i = .majorityFollower → roles j = .majorityFollower →
      x i = true → x j = false → False := by
    intro i j hri hrj hxi hxj
    have hij : i ≠ j := fun h ↦ by subst h; simp [hxi] at hxj
    have h1 : n - 1 ≤ 2 * ((Finset.univ.erase i).filter fun r ↦ x r = true).card := by
      have hsum : ((Finset.univ.erase i).filter fun r ↦ x r = true).card +
          ((Finset.univ.erase i).filter fun r ↦ x r = false).card = n - 1 := by
        have htot := card_filter_add_card_filter_not
          (s := Finset.univ.erase i) (p := fun r ↦ x r = true)
        have hf : (Finset.univ.erase i).filter (fun r ↦ ¬x r = true) =
            (Finset.univ.erase i).filter (fun r ↦ x r = false) := by
          ext r; simp
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin] at htot
        exact htot
      have hupd := hfix i hri
      simp only [majorityUpdate, hxi] at hupd
      split_ifs at hupd with hlt1 hlt2 <;> omega
    have h0 : n - 1 ≤ 2 * ((Finset.univ.erase j).filter fun r ↦ x r = false).card := by
      have hsum : ((Finset.univ.erase j).filter fun r ↦ x r = true).card +
          ((Finset.univ.erase j).filter fun r ↦ x r = false).card = n - 1 := by
        have htot := card_filter_add_card_filter_not
          (s := Finset.univ.erase j) (p := fun r ↦ x r = true)
        have hf : (Finset.univ.erase j).filter (fun r ↦ ¬x r = true) =
            (Finset.univ.erase j).filter (fun r ↦ x r = false) := by
          ext r; simp
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin] at htot
        exact htot
      have hupd := hfix j hrj
      simp only [majorityUpdate, hxj] at hupd
      split_ifs at hupd with hlt1 hlt2 <;> omega
    let A := (Finset.univ.erase i).erase j |>.filter fun r ↦ x r = true
    let B := (Finset.univ.erase i).erase j |>.filter fun r ↦ x r = false
    have hA_eq : A = (Finset.univ.erase i).filter fun r ↦ x r = true := by
      ext r
      simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨_, hri'⟩, hx⟩; exact ⟨hri', hx⟩
      · rintro ⟨hri', hx⟩
        refine ⟨⟨?_, hri'⟩, hx⟩
        rintro rfl; simp [hxj] at hx
    have hB_eq : B = (Finset.univ.erase j).filter fun r ↦ x r = false := by
      ext r
      simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨hrj', _⟩, hx⟩; exact ⟨hrj', hx⟩
      · rintro ⟨hrj', hx⟩
        refine ⟨⟨hrj', ?_⟩, hx⟩
        rintro rfl; simp [hxi] at hx
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun r _ hr1 hr0 ↦ by simp_all
    have hsub : A ∪ B ⊆ (Finset.univ.erase i).erase j := by
      intro r hr
      rcases Finset.mem_union.mp hr with hrA | hrB
      · exact (Finset.mem_filter.mp hrA).1
      · exact (Finset.mem_filter.mp hrB).1
    have hcard_le : A.card + B.card ≤ n - 2 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      refine (Finset.card_le_card hsub).trans ?_
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    have h1' : n - 1 ≤ 2 * A.card := by simpa [hA_eq] using h1
    have h0' : n - 1 ≤ 2 * B.card := by simpa [hB_eq] using h0
    have hn2 : 2 ≤ n := by
      have : roleCount roles .majorityFollower ≤ n := by
        simpa [roleCount_def] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun r ↦ roles r = .majorityFollower)
      omega
    omega
  by_contra hnot
  push Not at hnot
  obtain ⟨i, hri, hxi_ne⟩ := hnot
  have hxi : x i = true := Bool.eq_true_of_not_eq_false hxi_ne
  have hall_true : ∀ j : Fin n, roles j = .majorityFollower → x j = true := by
    intro j hrj
    cases hxj : x j
    · exfalso; exact hno_diff i j hri hrj hxi hxj
    · rfl
  have hsub :
      (Finset.univ.filter fun j : Fin n ↦ roles j = .consentor ∨ roles j = .majorityFollower) ⊆
      Finset.univ.filter fun j : Fin n ↦ x j = true := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with hjc | hjmf
    · exact hcon j hjc
    · exact hall_true j hjmf
  have hcard_cmf : roleCount roles .consentor + roleCount roles .majorityFollower =
      n - roleCount roles .rejector := by
    have h1 := card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j ↦ roles j = .rejector)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (Finset.univ.filter fun j : Fin n ↦ ¬roles j = .rejector) =
        (Finset.univ.filter fun j : Fin n ↦ roles j = .consentor) ∪
        (Finset.univ.filter fun j : Fin n ↦ roles j = .majorityFollower) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      rcases hroles j with hjr | hjc | hjmf
      · simp [hjr]
      · simp [hjc]
      · simp [hjmf]
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ roles j = .consentor)
        (Finset.univ.filter fun j : Fin n ↦ roles j = .majorityFollower) :=
      Finset.disjoint_filter.mpr fun j _ hc hm ↦ by simp_all
    rw [h2, Finset.card_union_of_disjoint hdisj] at h1
    rw [roleCount_def, roleCount_def, roleCount_def]
    omega
  have hunion : (Finset.univ.filter fun j : Fin n ↦
      roles j = .consentor ∨ roles j = .majorityFollower) =
      (Finset.univ.filter fun j : Fin n ↦ roles j = .consentor) ∪
      (Finset.univ.filter fun j : Fin n ↦ roles j = .majorityFollower) := by
    ext j; simp [Finset.mem_filter, Finset.mem_union]
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ roles j = .consentor)
      (Finset.univ.filter fun j : Fin n ↦ roles j = .majorityFollower) :=
    Finset.disjoint_filter.mpr fun j _ hc hm ↦ by simp_all
  have hge : n - roleCount roles .rejector ≤ opinionCount x := by
    rw [← hcard_cmf, roleCount_def, roleCount_def, ← Finset.card_union_of_disjoint hdisj,
      ← hunion, opinionCount_def]
    exact Finset.card_le_card hsub
  exact hnodec (le_trans hk2 hge)

end

end Papers.arxiv_2409_09364

namespace ProbabilityTheory.Kernel

open MeasureTheory ProbabilityTheory TauCeti.Probability

public section

/-- A state `x` is absorbing for a transition kernel `κ` if `κ x = Measure.dirac x`. -/
@[expose] def IsAbsorbingState {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (x : S) : Prop :=
  κ x = Measure.dirac x

theorem IsAbsorbingState.apply_eq {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {x : S}
    (hx : κ.IsAbsorbingState x) : κ x = Measure.dirac x :=
  hx

theorem isAbsorbingState_iff {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {x : S} :
    κ.IsAbsorbingState x ↔ κ x = Measure.dirac x :=
  Iff.rfl

theorem measurableSet_isAbsorbingState {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) :
    MeasurableSet {x : S | κ.IsAbsorbingState x} :=
  (Set.to_countable _).measurableSet

/-- A transition kernel `κ` is an absorbing Markov chain if every state can reach an absorbing
state with positive probability in finitely many steps. -/
@[expose] def IsAbsorbingChain {S : Type*} [MeasurableSpace S] (κ : Kernel S S) : Prop :=
  ∀ x : S, ∃ y : S, κ.IsAbsorbingState y ∧ κ.Reaches x y

private lemma pow_apply_of_isAbsorbingState {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {x : S} (hx : κ.IsAbsorbingState x) (n : ℕ) : (κ ^ n) x = Measure.dirac x := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add _ 1 n, pow_one, Kernel.comp_apply, ih,
      Measure.dirac_bind κ.measurable, hx]

private lemma eq_of_isAbsorbingState_of_reaches {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} {x y : S}
    (hx : κ.IsAbsorbingState x) (hxy : κ.Reaches x y) : y = x := by
  obtain ⟨n, hn⟩ := (reaches_def x y).mp hxy
  rw [pow_apply_of_isAbsorbingState hx n] at hn
  by_contra hne
  rw [Measure.dirac_apply' x (measurableSet_singleton y)] at hn
  simp [Ne.symm hne] at hn

theorem ae_hittingAfter_ne_top_of_isAbsorbingChain {S : Type*} [MeasurableSpace S] [Finite S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : κ.IsAbsorbingChain) (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      hittingAfter (fun n ω ↦ ω n) {x : S | κ.IsAbsorbingState x} 0 ω ≠ ⊤ := by
  refine ae_hittingAfter_ne_top_of_finite κ κ.measurableSet_isAbsorbingState (fun x ↦ ?_) ν
  obtain ⟨y, hy, hxy⟩ := hκ x
  obtain ⟨n, hn⟩ := (reaches_def x y).mp hxy
  exact ⟨n, hn.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy))⟩

theorem ae_eventually_isAbsorbingState_of_isAbsorbingChain {S : Type*} [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : κ.IsAbsorbingChain) (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      ∃ t : ℕ, κ.IsAbsorbingState (ω t) ∧ ∀ s : ℕ, t ≤ s → ω s = ω t := by
  filter_upwards [ae_hittingAfter_ne_top_of_isAbsorbingChain hκ ν,
    κ.ae_forall_reaches ν] with ω hhit hreach
  have habs : κ.IsAbsorbingState
      (ω (hittingAfter (fun n ω ↦ ω n) {x : S | κ.IsAbsorbingState x} 0 ω).untopA) :=
    hittingAfter_mem_set_of_ne_top hhit
  exact ⟨_, habs, fun s hs ↦ eq_of_isAbsorbingState_of_reaches habs (hreach _ s hs)⟩

end

end ProbabilityTheory.Kernel
