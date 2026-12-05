module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Can a rudderless
   species survive?", arXiv:2403.13874, https://arxiv.org/abs/2403.13874. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.MarkovChain.Visits

/-!
# Branching Markov Chains with Birth-Site Reproduction and Geometric Killing

This module formalizes the killed transition kernel, single-particle return probability,
Ulam–Harris birth-time recursion, and survival/extinction events for the branching Markov
chain $\mathbf{Y}$ introduced in Section 1 of Rinaldo B. Schinazi, *Can a rudderless
species survive?* (`arXiv:2403.13874v1`).

Given a discrete-time Markov kernel $\kappa$ on a state space $S$, a distinguished birth site
$O \in S$, and a per-step survival probability $\alpha \in (0, 1]$, each individual performs
independent $\kappa$-transitions on $S$ while facing a probability $1 - \alpha$ of dying
before each step, and gives birth at $O$ to an independent copy of itself upon every return
to $O$.

## Main declarations

- `Papers.«arxiv-2403.13874».killedKernel`, `Papers.«arxiv-2403.13874».killedKernel_pow_some_some`:
  cemetery-augmented transition kernel on `Option S` and its exact $n$-step survival law.
- `Papers.«arxiv-2403.13874».returnProb`, `Papers.«arxiv-2403.13874».returnProb_eq_one_iff`,
  `Papers.«arxiv-2403.13874».returnProb_lt_one_iff`: return probability $\beta$ of $\mathbf{X}$
  started at $O$.
- `Papers.«arxiv-2403.13874».bmcLaw`, `Papers.«arxiv-2403.13874».bmcBirthTime`,
  `Papers.«arxiv-2403.13874».bmcIndividualAliveAt`, `Papers.«arxiv-2403.13874».bmcSurvives`,
  `Papers.«arxiv-2403.13874».bmcDiesOut`, `Papers.«arxiv-2403.13874».bmcSurvivalProb`,
  `Papers.«arxiv-2403.13874».bmcExtinctionProb`: Ulam–Harris realization of the branching
  Markov chain $\mathbf{Y}$ and its survival and extinction probabilities.

## Source correspondence

- `main.tex` (`arXiv:2403.13874v1`), Section 1 (`The model`):
  killed transition probabilities, return probability $\beta$, and survival of $\mathbf{Y}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2403_13874

section KilledKernel

variable {S : Type*} [MeasurableSpace S]

local instance instMeasurableSingletonClassOption [MeasurableSingletonClass S] :
    MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
      have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
      simpa using h

/-- Auxiliary Bernoulli kernel selecting survival (`true`) with probability `max 0 (min 1 α)`
and killing (`false`) with complementary probability. -/
def survivalCoinKernel (α : ℝ) : Kernel S Bool :=
  let p := max 0 (min 1 α)
  Kernel.const S
    (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false)

private lemma isMarkovKernel_survivalCoinKernel (α : ℝ) :
    IsMarkovKernel (survivalCoinKernel (S := S) α) := by
  refine ⟨fun _ => ⟨?_⟩⟩
  have hp0 : 0 ≤ max 0 (min 1 α) := le_max_left 0 _
  have hp1 : max 0 (min 1 α) ≤ 1 := max_le zero_le_one (min_le_left 1 α)
  simp only [survivalCoinKernel, Kernel.const_apply, add_apply, smul_apply,
    Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Subset of `S × Bool` where the survival coin is `true`. -/
def trueSndSet (S : Type*) : Set (S × Bool) := {p | p.2 = true}

/-- Decidability of membership in `trueSndSet`. -/
instance instDecidablePredTrueSndSet : DecidablePred (· ∈ trueSndSet S) :=
  fun p => inferInstanceAs (Decidable (p.2 = true))

/-- Measurability of `trueSndSet`. -/
theorem measurableSet_trueSndSet : MeasurableSet (trueSndSet S) :=
  (measurableSet_singleton true).preimage measurable_snd

/-- One-step killed transition kernel from an alive state in `S` into `Option S`. -/
def someStepKernel (κ : Kernel S S) (α : ℝ) : Kernel S (Option S) :=
  (Kernel.piecewise (measurableSet_trueSndSet (S := S))
    ((Kernel.deterministic (some : S → Option S) Option.measurable_some ∘ₖ κ).comap
      Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ : S × Bool => (none : Option S)) measurable_const)) ∘ₖ
    (Kernel.id ×ₖ survivalCoinKernel (S := S) α)

private lemma isMarkovKernel_someStepKernel (κ : Kernel S S) [IsMarkovKernel κ] (α : ℝ) :
    IsMarkovKernel (someStepKernel κ α) := by
  have := isMarkovKernel_survivalCoinKernel (S := S) α
  rw [someStepKernel]
  infer_instance

private lemma someStepKernel_apply (κ : Kernel S S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : S) :
    someStepKernel κ α x =
      ENNReal.ofReal α • (κ x).map some + ENNReal.ofReal (1 - α) • Measure.dirac none := by
  have := isMarkovKernel_survivalCoinKernel (S := S) α
  have hp : max 0 (min 1 α) = α := by
    rw [min_eq_right hα1, max_eq_right hα0]
  set branch : Kernel (S × Bool) (Option S) :=
    Kernel.piecewise (measurableSet_trueSndSet (S := S))
      ((Kernel.deterministic (some : S → Option S) Option.measurable_some ∘ₖ κ).comap
        Prod.fst measurable_fst)
      (Kernel.deterministic (fun _ : S × Bool => (none : Option S)) measurable_const)
  ext s hs
  rw [someStepKernel, Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply, Kernel.id_apply,
    lintegral_prod _ (branch.measurable_coe hs).aemeasurable]
  simp only [survivalCoinKernel, hp, Kernel.const_apply, lintegral_add_measure,
    lintegral_smul_measure, smul_eq_mul, add_apply, smul_apply, branch, Kernel.piecewise_apply,
    trueSndSet, Set.mem_ofPred_eq, Kernel.comap_apply, Kernel.deterministic_comp_eq_map,
    lintegral_dirac, ↓reduceIte, Bool.false_eq_true, Kernel.map_apply _ Option.measurable_some,
    Measure.map_apply Option.measurable_some hs, Kernel.deterministic_apply]
  rw [lintegral_dirac' _ (((κ.measurable_coe (Option.measurable_some hs)).const_mul _).add_const _)]

/-- Cemetery-augmented Markov kernel on `Option S` in which a particle at `some x` survives
with probability `α` and jumps via `κ`, or jumps to the cemetery `none` with probability `1 - α`,
while `none` is absorbing. -/
def killedKernel (κ : Kernel S S) (O : S) (α : ℝ) : Kernel (Option S) (Option S) :=
  Kernel.piecewise Option.measurableSet_none
    (Kernel.deterministic (fun _ : Option S => (none : Option S)) measurable_const)
    ((someStepKernel κ α).comap (fun u : Option S => u.elim O id)
      (Option.measurable_elim O measurable_id))

/-- Definitional unfolding of `killedKernel`. -/
theorem killedKernel_def (κ : Kernel S S) (O : S) (α : ℝ) :
    killedKernel κ O α =
      Kernel.piecewise Option.measurableSet_none
        (Kernel.deterministic (fun _ : Option S => (none : Option S)) measurable_const)
        ((someStepKernel κ α).comap (fun u : Option S => u.elim O id)
          (Option.measurable_elim O measurable_id)) :=
  rfl

/-- Evaluation of `killedKernel` at the cemetery state `none`. -/
@[simp]
theorem killedKernel_none (κ : Kernel S S) (O : S) (α : ℝ) :
    killedKernel κ O α none = Measure.dirac none := by
  simp [killedKernel_def, Kernel.piecewise_apply, Kernel.deterministic_apply]

/-- Evaluation of `killedKernel` at an alive state `some x`. -/
@[simp]
theorem killedKernel_some (κ : Kernel S S) (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : S) :
    killedKernel κ O α (some x) =
      ENNReal.ofReal α • (κ x).map some + ENNReal.ofReal (1 - α) • Measure.dirac none := by
  simp [killedKernel_def, Kernel.piecewise_apply, Kernel.comap_apply,
    someStepKernel_apply κ hα0 hα1]

/-- `killedKernel` is a Markov kernel for every `α : ℝ`. -/
instance instIsMarkovKernelKilledKernel (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    IsMarkovKernel (killedKernel κ O α) := by
  have := isMarkovKernel_someStepKernel κ α
  rw [killedKernel_def]
  infer_instance

/-- In `killedKernel`, the cemetery state `none` is absorbing for all powers. -/
@[simp]
theorem killedKernel_pow_none (κ : Kernel S S) (O : S) (α : ℝ) (n : ℕ) :
    ((killedKernel κ O α) ^ n) none = Measure.dirac none := by
  induction n with
  | zero =>
    simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    rw [pow_succ]
    change ((killedKernel κ O α ^ n) ∘ₖ killedKernel κ O α) none = Measure.dirac none
    rw [Kernel.comp_apply, killedKernel_none, Measure.dirac_bind (Kernel.measurable _), ih]

/-- Exact $n$-step survival transition law of `killedKernel`: the probability of surviving $n$
steps and landing at `some y` from `some x` equals `α ^ n * (κ ^ n) x {y}`. -/
theorem killedKernel_pow_some_some [MeasurableSingletonClass S] (κ : Kernel S S)
    (O : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) (x y : S) :
    ((killedKernel κ O α) ^ n) (some x) {some y} = ENNReal.ofReal (α ^ n) * (κ ^ n) x {y} := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply, ENNReal.ofReal_one, one_mul]
    by_cases h : x = y <;> simp [h]
  | succ n ih =>
    have hs : MeasurableSet ({some y} : Set (Option S)) := measurableSet_singleton _
    have hnone : ((killedKernel κ O α) ^ n) none {some y} = 0 := by
      rw [killedKernel_pow_none κ O α n]
      simp
    rw [pow_succ]
    change ((killedKernel κ O α ^ n) ∘ₖ killedKernel κ O α) (some x) {some y} = _
    rw [Kernel.comp_apply' _ _ _ hs, killedKernel_some κ O hα0 hα1]
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ ((killedKernel κ O α ^ n).measurable_coe hs), hnone, mul_zero, add_zero]
    rw [lintegral_map ((killedKernel κ O α ^ n).measurable_coe hs) Option.measurable_some]
    simp_rw [ih]
    rw [lintegral_const_mul _ ((κ ^ n).measurable_coe (measurableSet_singleton y)),
      ← Kernel.comp_apply' _ _ _ (measurableSet_singleton y)]
    have hpow : (κ ^ (n + 1)) x {y} = ((κ ^ n) ∘ₖ κ) x {y} := by rw [pow_succ]; rfl
    rw [hpow, ← mul_assoc, ← ENNReal.ofReal_mul hα0, ← pow_succ']

end KilledKernel

section ReturnProbability

variable {S : Type*} [MeasurableSpace S]

/-- The return probability $\beta$ of the discrete-time Markov chain `κ` started at `O` to
eventually return to `O` at a positive time. -/
def returnProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S) : ℝ :=
  (markovChainLaw (Measure.dirac O) κ).real
    {ω : ℕ → S | hittingAfter (fun n (w : ℕ → S) => w n) {O} 1 ω ≠ ⊤}

/-- Definitional unfolding of `returnProb`. -/
theorem returnProb_def (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    returnProb κ O =
      (markovChainLaw (Measure.dirac O) κ).real
        {ω : ℕ → S | hittingAfter (fun n (w : ℕ → S) => w n) {O} 1 ω ≠ ⊤} :=
  rfl

/-- `ENNReal.ofReal (returnProb κ O)` equals the extended-real return probability at `O`. -/
theorem ofReal_returnProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    ENNReal.ofReal (returnProb κ O) =
      markovChainLaw (Measure.dirac O) κ
        {ω : ℕ → S | hittingAfter (fun n (w : ℕ → S) => w n) {O} 1 ω ≠ ⊤} :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- The return probability `returnProb κ O` lies in `[0, 1]`. -/
theorem returnProb_mem_Icc (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    returnProb κ O ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩

/-- The return probability equals `1` if and only if `O` is recurrent for `κ`. -/
theorem returnProb_eq_one_iff (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    returnProb κ O = 1 ↔ κ.IsRecurrent O := by
  rw [Kernel.isRecurrent_iff, ← ofReal_returnProb, ENNReal.ofReal_eq_one]

/-- The return probability is strictly less than `1` if and only if `O` is transient for `κ`. -/
theorem returnProb_lt_one_iff (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    returnProb κ O < 1 ↔ κ.IsTransient O := by
  rw [Kernel.isTransient_iff, ← returnProb_eq_one_iff]
  exact lt_iff_le_and_ne.trans (and_iff_right (returnProb_mem_Icc κ O).2)

/-- For an irreducible Markov chain, recurrence at any state implies `returnProb κ O = 1`. -/
theorem returnProb_eq_one_of_isIrreducible [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {x : S} (hx : κ.IsRecurrent x) (O : S) :
    returnProb κ O = 1 :=
  (returnProb_eq_one_iff κ O).mpr ((Kernel.isRecurrent_iff_isRecurrent x O).mp hx)

end ReturnProbability

section BranchingMarkovChainLaw

variable {S : Type*} [MeasurableSpace S]

/-- Product probability law of the branching Markov chain $\mathbf{Y}$ on Ulam–Harris-indexed
killed trajectories `List ℕ → (ℕ → Option S)`, where each individual starts at `some O` and
evolves independently according to `killedKernel κ O α`. -/
def bmcLaw (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    Measure (List ℕ → (ℕ → Option S)) :=
  Measure.infinitePi (fun _ : List ℕ =>
    markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α))

/-- Definitional unfolding of `bmcLaw`. -/
theorem bmcLaw_def (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    bmcLaw κ O α =
      Measure.infinitePi (fun _ : List ℕ =>
        markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)) :=
  rfl

/-- `bmcLaw` is a probability measure for every `α : ℝ`. -/
instance instIsProbabilityMeasureBmcLaw (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    IsProbabilityMeasure (bmcLaw κ O α) := by
  rw [bmcLaw_def]
  infer_instance

end BranchingMarkovChainLaw

section BranchingMarkovChainEvents

variable {S : Type*}

/-- The positive return time indexed by `k` (so `k = 0` is the first positive return) of a path
`path : ℕ → Option S` to `some O`, returning `⊤` if fewer than `k + 1` positive returns occur. -/
def positiveReturnTime (O : S) (path : ℕ → Option S) (k : ℕ) : WithTop ℕ :=
  successiveVisit (fun n (_ : Unit) => path (n + 1)) (some O) k () + 1

/-- Definitional unfolding of `positiveReturnTime`. -/
theorem positiveReturnTime_def (O : S) (path : ℕ → Option S) (k : ℕ) :
    positiveReturnTime O path k =
      successiveVisit (fun n (_ : Unit) => path (n + 1)) (some O) k () + 1 :=
  rfl

/-- `positiveReturnTime` is finite if and only if the `k`-th positive return exists. -/
theorem positiveReturnTime_ne_top_iff (O : S) (path : ℕ → Option S) (k : ℕ) :
    positiveReturnTime O path k ≠ ⊤ ↔
      successiveVisit (fun n (_ : Unit) => path (n + 1)) (some O) k () ≠ ⊤ := by
  rw [positiveReturnTime_def, ne_eq, WithTop.add_eq_top]
  simp

/-- Any finite `positiveReturnTime` is at least `1`. -/
theorem one_le_positiveReturnTime (O : S) (path : ℕ → Option S) (k : ℕ) :
    (1 : WithTop ℕ) ≤ positiveReturnTime O path k := by
  rw [positiveReturnTime_def]
  exact le_add_of_nonneg_left bot_le

/-- Recursive birth time of Ulam–Harris individual `u : List ℕ` in the branching Markov chain
$\mathbf{Y}$: the root `[]` is born at time `0`, and child `u ++ [k]` is born at the `(k + 1)`-st
positive return of parent `u` to `some O` (or `⊤` if never born). -/
def bmcBirthTime (O : S) (ω : List ℕ → (ℕ → Option S)) : List ℕ → WithTop ℕ
  | [] => 0
  | i :: u =>
    bmcBirthTime O ω (i :: u).dropLast +
      positiveReturnTime O (ω (i :: u).dropLast) ((i :: u).getLast (List.cons_ne_nil i u))
termination_by u => u.length
decreasing_by simp

/-- The root individual `[]` is born at time `0`. -/
@[simp]
theorem bmcBirthTime_nil (O : S) (ω : List ℕ → (ℕ → Option S)) :
    bmcBirthTime O ω [] = 0 := by
  simp [bmcBirthTime]

/-- Birth-time recursion for appending child index `k` to parent word `u`. -/
@[simp]
theorem bmcBirthTime_append_singleton (O : S) (ω : List ℕ → (ℕ → Option S))
    (u : List ℕ) (k : ℕ) :
    bmcBirthTime O ω (u ++ [k]) = bmcBirthTime O ω u + positiveReturnTime O (ω u) k := by
  cases u with
  | nil => simp [bmcBirthTime]
  | cons i w =>
    conv_lhs => rw [bmcBirthTime.eq_def]
    have hdrop : (i :: (w ++ [k])).dropLast = i :: w :=
      List.dropLast_concat (l₁ := i :: w) (b := k)
    have hlast :
        (i :: (w ++ [k])).getLast (List.cons_ne_nil i (w ++ [k])) = k :=
      List.getLast_concat (l := i :: w) (a := k)
    simp [hdrop, hlast]

/-- Every born individual at generation `u.length` has birth time at least `u.length`. -/
theorem length_le_bmcBirthTime (O : S) (ω : List ℕ → (ℕ → Option S)) (u : List ℕ) :
    (u.length : WithTop ℕ) ≤ bmcBirthTime O ω u := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      bmcBirthTime_append_singleton]
    exact add_le_add ih (one_le_positiveReturnTime O (ω u) k)

/-- Individual `u` is alive somewhere in `S` at global discrete time `t : ℕ` if `u` was born at
some finite time `b ≤ t` and its killed trajectory is in `some S` at elapsed age `t - b`. -/
def bmcIndividualAliveAt (O : S) (ω : List ℕ → (ℕ → Option S)) (u : List ℕ) (t : ℕ) : Prop :=
  ∃ b : ℕ, bmcBirthTime O ω u = b ∧ b ≤ t ∧ (ω u (t - b)).isSome

/-- Definitional unfolding of `bmcIndividualAliveAt`. -/
theorem bmcIndividualAliveAt_def (O : S) (ω : List ℕ → (ℕ → Option S)) (u : List ℕ) (t : ℕ) :
    bmcIndividualAliveAt O ω u t ↔
      ∃ b : ℕ, bmcBirthTime O ω u = b ∧ b ≤ t ∧ (ω u (t - b)).isSome :=
  Iff.rfl

/-- The branching Markov chain $\mathbf{Y}$ *survives* if at every discrete time `t : ℕ` there is
at least one individual `u : List ℕ` alive somewhere in `S`. -/
def bmcSurvives (O : S) (ω : List ℕ → (ℕ → Option S)) : Prop :=
  ∀ t : ℕ, ∃ u : List ℕ, bmcIndividualAliveAt O ω u t

/-- Definitional unfolding of `bmcSurvives`. -/
theorem bmcSurvives_def (O : S) (ω : List ℕ → (ℕ → Option S)) :
    bmcSurvives O ω ↔ ∀ t : ℕ, ∃ u : List ℕ, bmcIndividualAliveAt O ω u t :=
  Iff.rfl

/-- The branching Markov chain $\mathbf{Y}$ *dies out* if it does not survive. -/
def bmcDiesOut (O : S) (ω : List ℕ → (ℕ → Option S)) : Prop :=
  ¬ bmcSurvives O ω

/-- Definitional unfolding of `bmcDiesOut`. -/
theorem bmcDiesOut_def (O : S) (ω : List ℕ → (ℕ → Option S)) :
    bmcDiesOut O ω ↔ ¬ bmcSurvives O ω :=
  Iff.rfl

end BranchingMarkovChainEvents

section BranchingMarkovChainProbs

variable {S : Type*} [MeasurableSpace S]

/-- Survival probability of the branching Markov chain $\mathbf{Y}$ started at `O` with
per-step survival parameter `α`. -/
def bmcSurvivalProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) : ℝ :=
  (bmcLaw κ O α).real {ω | bmcSurvives O ω}

/-- Definitional unfolding of `bmcSurvivalProb`. -/
theorem bmcSurvivalProb_def (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    bmcSurvivalProb κ O α = (bmcLaw κ O α).real {ω | bmcSurvives O ω} :=
  rfl

/-- Extinction probability of the branching Markov chain $\mathbf{Y}$ started at `O` with
per-step survival parameter `α`. -/
def bmcExtinctionProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) : ℝ :=
  (bmcLaw κ O α).real {ω | bmcDiesOut O ω}

/-- Definitional unfolding of `bmcExtinctionProb`. -/
theorem bmcExtinctionProb_def (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    bmcExtinctionProb κ O α = (bmcLaw κ O α).real {ω | bmcDiesOut O ω} :=
  rfl

end BranchingMarkovChainProbs

end Papers.arxiv_2403_13874
