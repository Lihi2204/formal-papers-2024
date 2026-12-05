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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Carriers and Problem Formulation for Two-Arm Response-Adaptive Clinical Trials

This module defines the foundational mathematical carriers for `arXiv:2401.15694v1`: treatment
arms, success probability parameters, trial action-outcome histories, response-adaptive (RAR, DRA,
and non-adaptive) allocation procedures, cumulative arm counts and epoch state spaces, Markov
transition kernels and state distributions, policy path weights, Bernoulli outcome likelihoods, and
the general multi-prior Constrained Markov Decision Process (CMDP) optimization problem.

## Main declarations

* `Papers.arxiv_2401_15694.Arm`, `Papers.arxiv_2401_15694.armIndicator`: Two-arm treatment
  identifier (`C` for control, `D` for developmental) and indicator $\iota_a = \mathbb{I}(a =
  \mathrm{C})$.
* `Papers.arxiv_2401_15694.Param`, `Papers.arxiv_2401_15694.IsArmProb`: Arm success probability
  vectors $\boldsymbol{\theta} = (\theta_{\mathrm{C}}, \theta_{\mathrm{D}})$ and membership in
  $[0, 1]^2$.
* `Papers.arxiv_2401_15694.TrialStep`, `Papers.arxiv_2401_15694.History`,
  `Papers.arxiv_2401_15694.historySpaceAt`: Single-participant action-outcome pairs, trial
  histories $\mathcal{H}$, and finite epoch-$t$ history sets $\mathcal{H}_t$.
* `Papers.arxiv_2401_15694.HistoryPolicy`,
  `Papers.arxiv_2401_15694.IsAdmissibleHistoryPolicy`,
  `Papers.arxiv_2401_15694.IsRARProcedure`, `Papers.arxiv_2401_15694.IsDRAProcedure`,
  `Papers.arxiv_2401_15694.IsNonAdaptiveProcedure`: History-dependent response-adaptive
  procedures and the RAR, DRA, and non-adaptive design classes.
* `Papers.arxiv_2401_15694.ArmCounts`, `Papers.arxiv_2401_15694.initialCounts`,
  `Papers.arxiv_2401_15694.stateSpaceAt`, `Papers.arxiv_2401_15694.stateSpace`,
  `Papers.arxiv_2401_15694.nonTerminalStateSpace`: Summary counts $\boldsymbol{X}_t =
  ((s_{\mathrm{C}}, s_{\mathrm{D}}), (n_{\mathrm{C}}, n_{\mathrm{D}}))$ and state spaces
  $\mathcal{X}_t$, $\mathcal{X}$, and $\mathcal{X}_{<n}$.
* `Papers.arxiv_2401_15694.deltaSuccess`, `Papers.arxiv_2401_15694.deltaFailure`,
  `Papers.arxiv_2401_15694.stateTransitionArm`, `Papers.arxiv_2401_15694.MarkovPolicy`,
  `Papers.arxiv_2401_15694.IsAdmissiblePolicy`, `Papers.arxiv_2401_15694.markovTransition`,
  `Papers.arxiv_2401_15694.stateProb`, `Papers.arxiv_2401_15694.expectState`: State increments,
  conditional arm transitions, Markov policies, transition probabilities, and state expectations.
* `Papers.arxiv_2401_15694.pathWeight`, `Papers.arxiv_2401_15694.bernoulliLikelihood`:
  Recursive policy path weights $g_t^\pi(\boldsymbol{x}_t)$ and Bernoulli data likelihoods.
* `Papers.arxiv_2401_15694.expectedTotalReward`, `Papers.arxiv_2401_15694.IsActionAffine`,
  `Papers.arxiv_2401_15694.IsFeasibleCMDP`, `Papers.arxiv_2401_15694.IsOptimalCMDP`,
  `Papers.arxiv_2401_15694.cmdpOptimalValue`, `Papers.arxiv_2401_15694.transformedReward`,
  `Papers.arxiv_2401_15694.IsMarginalLikelihood`,
  `Papers.arxiv_2401_15694.marginalPredictiveTransition`:
  Multi-prior CMDP objective, constraints, optimal value, change-of-measure reward transformation,
  marginal likelihood conservation law, and associated predictive transition kernel.

## Source correspondence

* Section 1 (`CMDP_for_RA_binary_arxiv.tex`, line 186): RAR, DRA, and non-adaptive design classes
  (`IsRARProcedure`, `IsDRAProcedure`, `IsNonAdaptiveProcedure`).
* Section 2.1 (`\label{sect:model}`, lines 229–258): `Arm`, `Param`, `IsArmProb`, `History`,
  `historySpaceAt`, `historySuccesses`, `historyAllocations`, `ArmCounts`, `stateSpaceAt`,
  `stateSpace`, `nonTerminalStateSpace`, `deltaSuccess`, `deltaFailure`, `stateTransitionArm`,
  `MarkovPolicy`, `IsAdmissiblePolicy`, `markovTransition`, `stateProb`, `expectState`.
* Section 3.1 (`\label{CMDP_tot}`, lines 312–322) and
  Section 3.2 (`\label{eqn:defGcoefs}`, lines 450–482):
  `pathWeight`, `bernoulliLikelihood`, `expectedTotalReward`, `IsFeasibleCMDP`, `IsOptimalCMDP`,
  `cmdpOptimalValue`, `transformedReward`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_15694

/-! ### 1. Treatment Arms and Success Probability Parameters -/

/-- Treatment arm in a two-arm clinical trial: either the control treatment `C` or the
developmental treatment `D`. -/
inductive Arm
  /-- The control treatment arm. -/
  | C
  /-- The developmental treatment arm. -/
  | D
  deriving DecidableEq, Repr

/-- The two treatment arms form a finite type with elements `{.C, .D}`. -/
instance instFintypeArm : Fintype Arm where
  elems := {.C, .D}
  complete := by intro a; cases a <;> simp

@[simp]
theorem univ_arm : (Finset.univ : Finset Arm) = {.C, .D} := by rfl

/-- Summation over `Arm` expands to the sum of the control and developmental terms. -/
theorem sum_arm {M : Type*} [AddCommMonoid M] (f : Arm → M) :
    ∑ a : Arm, f a = f .C + f .D := by
  change ∑ a ∈ ({.C, .D} : Finset Arm), f a = f .C + f .D
  simp

/-- Product over `Arm` expands to the product of the control and developmental factors. -/
theorem prod_arm {M : Type*} [CommMonoid M] (f : Arm → M) :
    ∏ a : Arm, f a = f .C * f .D := by
  change ∏ a ∈ ({.C, .D} : Finset Arm), f a = f .C * f .D
  simp

/-- Control-arm indicator $\iota_a = \mathbb{I}(a = \mathrm{C})$, equal to $1$ on `.C` and $0$ on
`.D`. -/
def armIndicator (a : Arm) : ℕ :=
  match a with
  | .C => 1
  | .D => 0

theorem armIndicator_def (a : Arm) :
    armIndicator a = match a with | .C => 1 | .D => 0 := by rfl

@[simp, grind =] theorem armIndicator_C : armIndicator .C = 1 := by rfl
@[simp, grind =] theorem armIndicator_D : armIndicator .D = 0 := by rfl
theorem one_sub_armIndicator_C : 1 - armIndicator .C = 0 := by rfl
theorem one_sub_armIndicator_D : 1 - armIndicator .D = 1 := by rfl

/-- Parameter vector $\boldsymbol{\theta} = (\theta_{\mathrm{C}}, \theta_{\mathrm{D}})$ assigning
a real success probability to each treatment arm. -/
abbrev Param := Arm → ℝ

/-- Membership of a parameter vector $\boldsymbol{\theta}$ in the unit square $[0, 1]^2$, requiring
$\theta_a \in [0, 1]$ for both treatment arms $a \in \{\mathrm{C}, \mathrm{D}\}$. -/
def IsArmProb (θ : Param) : Prop :=
  ∀ a : Arm, θ a ∈ Set.Icc (0 : ℝ) 1

theorem isArmProb_def (θ : Param) :
    IsArmProb θ ↔ ∀ a : Arm, θ a ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem isArmProb_iff (θ : Param) :
    IsArmProb θ ↔ (0 ≤ θ .C ∧ θ .C ≤ 1) ∧ (0 ≤ θ .D ∧ θ .D ≤ 1) := by
  rw [isArmProb_def]
  refine ⟨fun h ↦ ⟨h .C, h .D⟩, ?_⟩
  rintro ⟨hC, hD⟩ (_ | _)
  · exact hC
  · exact hD

/-- Each arm success probability of $\boldsymbol{\theta} \in [0, 1]^2$ is nonnegative. -/
theorem IsArmProb.nonneg {θ : Param} (hθ : IsArmProb θ) (a : Arm) : 0 ≤ θ a :=
  (isArmProb_def θ |>.mp hθ a).1

/-- Each arm success probability of $\boldsymbol{\theta} \in [0, 1]^2$ is at most $1$. -/
theorem IsArmProb.le_one {θ : Param} (hθ : IsArmProb θ) (a : Arm) : θ a ≤ 1 :=
  (isArmProb_def θ |>.mp hθ a).2

/-- Each arm failure probability $1 - \theta_a$ of $\boldsymbol{\theta} \in [0, 1]^2$ is
nonnegative. -/
theorem IsArmProb.one_sub_nonneg {θ : Param} (hθ : IsArmProb θ) (a : Arm) : 0 ≤ 1 - θ a :=
  sub_nonneg.mpr (hθ.le_one a)

/-! ### 2. Trial Histories and Response-Adaptive Procedure Classes -/

/-- A single participant step $(a_w, y_w)$ in a clinical trial, consisting of the allocated
treatment arm and a binary outcome (`true` for success $y_w = 1$, `false` for failure $y_w = 0$). -/
abbrev TrialStep := Arm × Bool

/-- A trial history in $\mathcal{H} = \bigcup_{t=0}^\infty \mathcal{H}_t$, represented as the list
of observed action-outcome steps (most recent step at the head). -/
abbrev History := List TrialStep

/-- The finite set $\mathcal{H}_t$ of all possible trial histories of length $t$. -/
def historySpaceAt : ℕ → Finset History
  | 0 => {[]}
  | t + 1 =>
    (historySpaceAt t).biUnion (fun h ↦
      (Finset.univ : Finset TrialStep).image (fun s ↦ s :: h))

@[simp]
theorem historySpaceAt_zero : historySpaceAt 0 = {[]} := by rfl

theorem historySpaceAt_succ (t : ℕ) :
    historySpaceAt (t + 1) =
      (historySpaceAt t).biUnion (fun h ↦
        (Finset.univ : Finset TrialStep).image (fun s ↦ s :: h)) := by rfl

/-- A trial history belongs to $\mathcal{H}_t$ if and only if its length is $t$. -/
@[simp, grind =]
theorem mem_historySpaceAt {t : ℕ} {h : History} :
    h ∈ historySpaceAt t ↔ h.length = t := by
  induction t generalizing h with
  | zero => cases h <;> simp [historySpaceAt]
  | succ t ih =>
    simp only [historySpaceAt_succ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, ih]
    constructor
    · rintro ⟨h', rfl, s, rfl⟩; rfl
    · intro hlen
      cases h with
      | nil => contradiction
      | cons s h' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨h', hlen, s, rfl⟩

/-- Recorded number of successes $S_{a,t} = \sum_{u=1}^t Y_{a,u} \mathbb{I}(A_u = a)$ for arm $a$
along trial history $h$. -/
def historySuccesses (a : Arm) (h : History) : ℕ :=
  (h.filter (fun p ↦ p.1 = a ∧ p.2 = true)).length

theorem historySuccesses_def (a : Arm) (h : History) :
    historySuccesses a h = (h.filter (fun p ↦ p.1 = a ∧ p.2 = true)).length := by rfl

@[simp, grind =]
theorem historySuccesses_nil (a : Arm) : historySuccesses a [] = 0 := by rfl

@[simp]
theorem historySuccesses_cons (a : Arm) (s : TrialStep) (h : History) :
    historySuccesses a (s :: h) =
      historySuccesses a h + if s.1 = a ∧ s.2 = true then 1 else 0 := by
  unfold historySuccesses
  rcases s with ⟨_ | _, _ | _⟩ <;> cases a <;> simp [Nat.add_comm]

/-- Recorded number of allocations $N_{a,t} = \sum_{u=1}^t \mathbb{I}(A_u = a)$ for arm $a$ along
trial history $h$. -/
def historyAllocations (a : Arm) (h : History) : ℕ :=
  (h.filter (fun p ↦ p.1 = a)).length

theorem historyAllocations_def (a : Arm) (h : History) :
    historyAllocations a h = (h.filter (fun p ↦ p.1 = a)).length := by rfl

@[simp, grind =]
theorem historyAllocations_nil (a : Arm) : historyAllocations a [] = 0 := by rfl

@[simp]
theorem historyAllocations_cons (a : Arm) (s : TrialStep) (h : History) :
    historyAllocations a (s :: h) =
      historyAllocations a h + if s.1 = a then 1 else 0 := by
  unfold historyAllocations
  rcases s with ⟨_ | _, _ | _⟩ <;> cases a <;> simp [Nat.add_comm]

/-- For every arm $a$ and trial history $h$, recorded successes do not exceed allocations. -/
theorem historySuccesses_le_historyAllocations (a : Arm) (h : History) :
    historySuccesses a h ≤ historyAllocations a h := by
  induction h with
  | nil => simp
  | cons s h ih =>
    rcases s with ⟨_ | _, _ | _⟩ <;> cases a <;>
      simp [historySuccesses_cons, historyAllocations_cons] <;> omega

/-- Control and developmental allocations along any history sum to the history length. -/
theorem historyAllocations_C_add_D (h : History) :
    historyAllocations .C h + historyAllocations .D h = h.length := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    rcases s with ⟨_ | _, _⟩ <;> simp [historyAllocations_cons] <;> omega

/-- A history-dependent response-adaptive (RA) procedure $\pi : \mathcal{H} \to \mathbb{R}$ mapping
each trial history to the control-arm allocation probability for the next participant. -/
abbrev HistoryPolicy := History → ℝ

/-- Admissibility of a history-dependent RA procedure $\pi$ with randomization degree $p$,
requiring $\pi(h) \in [1 - p, p]$ for every history $h \in \mathcal{H}$. -/
def IsAdmissibleHistoryPolicy (p : ℝ) (π : HistoryPolicy) : Prop :=
  ∀ h : History, π h ∈ Set.Icc (1 - p) p

theorem isAdmissibleHistoryPolicy_def (p : ℝ) (π : HistoryPolicy) :
    IsAdmissibleHistoryPolicy p π ↔ ∀ h : History, π h ∈ Set.Icc (1 - p) p := by rfl

@[simp, grind =]
theorem isAdmissibleHistoryPolicy_iff (p : ℝ) (π : HistoryPolicy) :
    IsAdmissibleHistoryPolicy p π ↔ ∀ h : History, 1 - p ≤ π h ∧ π h ≤ p := by rfl

/-- A response-adaptive randomization (RAR) procedure assigns an allocation probability strictly
between $0$ and $1$ at every trial history. -/
def IsRARProcedure (π : HistoryPolicy) : Prop :=
  ∀ h : History, π h ∈ Set.Ioo (0 : ℝ) 1

theorem isRARProcedure_def (π : HistoryPolicy) :
    IsRARProcedure π ↔ ∀ h : History, π h ∈ Set.Ioo (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem isRARProcedure_iff (π : HistoryPolicy) :
    IsRARProcedure π ↔ ∀ h : History, 0 < π h ∧ π h < 1 := by rfl

/-- A deterministic response-adaptive (DRA) procedure maps every history into $[0, 1]$ and assigns
a deterministic allocation ($\pi(h) = 0$ or $\pi(h) = 1$) at least once. -/
def IsDRAProcedure (π : HistoryPolicy) : Prop :=
  IsAdmissibleHistoryPolicy 1 π ∧ ∃ h : History, π h = 0 ∨ π h = 1

theorem isDRAProcedure_def (π : HistoryPolicy) :
    IsDRAProcedure π ↔ IsAdmissibleHistoryPolicy 1 π ∧ ∃ h : History, π h = 0 ∨ π h = 1 := by
  rfl

/-- A non-adaptive (NA) allocation procedure depends only on the decision epoch $|h|$ and is
independent of past allocations and outcomes. -/
def IsNonAdaptiveProcedure (π : HistoryPolicy) : Prop :=
  ∃ f : ℕ → ℝ, ∀ h : History, π h = f h.length

theorem isNonAdaptiveProcedure_def (π : HistoryPolicy) :
    IsNonAdaptiveProcedure π ↔ ∃ f : ℕ → ℝ, ∀ h : History, π h = f h.length := by rfl

/-- Every admissible history policy with randomization degree $p < 1$ is an RAR procedure. -/
theorem IsAdmissibleHistoryPolicy.isRARProcedure {p : ℝ} {π : HistoryPolicy}
    (hp : p < 1) (hπ : IsAdmissibleHistoryPolicy p π) : IsRARProcedure π := by
  rw [isRARProcedure_iff]
  intro h
  have hh := isAdmissibleHistoryPolicy_iff p π |>.mp hπ h
  exact ⟨by linarith [hh.1], lt_of_le_of_lt hh.2 hp⟩

/-- Among $[0, 1]$-valued history policies, RAR and DRA partition the policy space. -/
theorem isRARProcedure_iff_not_isDRAProcedure {π : HistoryPolicy}
    (hπ : IsAdmissibleHistoryPolicy 1 π) :
    IsRARProcedure π ↔ ¬ IsDRAProcedure π := by
  rw [isRARProcedure_iff, isDRAProcedure_def]
  simp only [hπ, true_and, not_exists, not_or]
  refine forall_congr' (fun h ↦ ?_)
  have hh := isAdmissibleHistoryPolicy_iff 1 π |>.mp hπ h
  simp only [sub_self] at hh
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨ne_of_gt h0, ne_of_lt h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne hh.1 (Ne.symm h0), lt_of_le_of_ne hh.2 h1⟩⟩

/-! ### 3. Summary Arm Counts and Epoch State Spaces -/

/-- Summary state $\boldsymbol{X}_t = (\boldsymbol{S}_t, \boldsymbol{N}_t) =
((s_{\mathrm{C}}, s_{\mathrm{D}}), (n_{\mathrm{C}}, n_{\mathrm{D}}))$ recording cumulative
successes and allocations for both treatment arms. -/
@[ext]
structure ArmCounts where
  /-- Cumulative successes $s_{\mathrm{C}}$ on the control arm. -/
  sC : ℕ
  /-- Cumulative successes $s_{\mathrm{D}}$ on the developmental arm. -/
  sD : ℕ
  /-- Cumulative allocations $n_{\mathrm{C}}$ to the control arm. -/
  nC : ℕ
  /-- Cumulative allocations $n_{\mathrm{D}}$ to the developmental arm. -/
  nD : ℕ
  deriving DecidableEq, Repr

/-- Initial summary state $\boldsymbol{X}_0 = ((0, 0), (0, 0))$ prior to participant allocation. -/
def initialCounts : ArmCounts := ⟨0, 0, 0, 0⟩

theorem initialCounts_def : initialCounts = ⟨0, 0, 0, 0⟩ := by rfl

@[simp, grind =] theorem initialCounts_sC : initialCounts.sC = 0 := by rfl
@[simp, grind =] theorem initialCounts_sD : initialCounts.sD = 0 := by rfl
@[simp, grind =] theorem initialCounts_nC : initialCounts.nC = 0 := by rfl
@[simp, grind =] theorem initialCounts_nD : initialCounts.nD = 0 := by rfl

/-- Zero instance on `ArmCounts` given by `initialCounts`. -/
instance instZeroArmCounts : Zero ArmCounts := ⟨initialCounts⟩

@[simp, grind =] theorem zero_sC : (0 : ArmCounts).sC = 0 := by rfl
@[simp, grind =] theorem zero_sD : (0 : ArmCounts).sD = 0 := by rfl
@[simp, grind =] theorem zero_nC : (0 : ArmCounts).nC = 0 := by rfl
@[simp, grind =] theorem zero_nD : (0 : ArmCounts).nD = 0 := by rfl

/-- Componentwise addition on `ArmCounts`. -/
instance instAddArmCounts : Add ArmCounts :=
  ⟨fun x y ↦ ⟨x.sC + y.sC, x.sD + y.sD, x.nC + y.nC, x.nD + y.nD⟩⟩

@[simp, grind =] theorem add_sC (x y : ArmCounts) : (x + y).sC = x.sC + y.sC := by rfl
@[simp, grind =] theorem add_sD (x y : ArmCounts) : (x + y).sD = x.sD + y.sD := by rfl
@[simp, grind =] theorem add_nC (x y : ArmCounts) : (x + y).nC = x.nC + y.nC := by rfl
@[simp, grind =] theorem add_nD (x y : ArmCounts) : (x + y).nD = x.nD + y.nD := by rfl

/-- Componentwise natural-number scalar multiplication on `ArmCounts`. -/
instance instSMulNatArmCounts : SMul ℕ ArmCounts :=
  ⟨fun k x ↦ ⟨k * x.sC, k * x.sD, k * x.nC, k * x.nD⟩⟩

/-- Componentwise commutative additive monoid structure on `ArmCounts`. -/
instance instAddCommMonoidArmCounts : AddCommMonoid ArmCounts where
  add_assoc x y z := by ext <;> simp [Nat.add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul k x := k • x
  nsmul_zero x := by ext <;> change 0 * _ = 0 <;> simp
  nsmul_succ k x := by ext <;> change (k + 1) * _ = k * _ + _ <;> simp [Nat.add_mul]
  add_comm x y := by ext <;> simp [Nat.add_comm]

@[simp]
theorem initialCounts_add (x : ArmCounts) : initialCounts + x = x := by
  change (0 : ArmCounts) + x = x
  exact zero_add x

/-- Componentwise truncated subtraction on `ArmCounts`. -/
instance instSubArmCounts : Sub ArmCounts :=
  ⟨fun x y ↦ ⟨x.sC - y.sC, x.sD - y.sD, x.nC - y.nC, x.nD - y.nD⟩⟩

@[simp, grind =] theorem sub_sC (x y : ArmCounts) : (x - y).sC = x.sC - y.sC := by rfl
@[simp, grind =] theorem sub_sD (x y : ArmCounts) : (x - y).sD = x.sD - y.sD := by rfl
@[simp, grind =] theorem sub_nC (x y : ArmCounts) : (x - y).nC = x.nC - y.nC := by rfl
@[simp, grind =] theorem sub_nD (x y : ArmCounts) : (x - y).nD = x.nD - y.nD := by rfl

/-- Componentwise ordering on `ArmCounts`. -/
instance instLEArmCounts : LE ArmCounts :=
  ⟨fun x y ↦ x.sC ≤ y.sC ∧ x.sD ≤ y.sD ∧ x.nC ≤ y.nC ∧ x.nD ≤ y.nD⟩

theorem le_def (x y : ArmCounts) :
    x ≤ y ↔ x.sC ≤ y.sC ∧ x.sD ≤ y.sD ∧ x.nC ≤ y.nC ∧ x.nD ≤ y.nD := by rfl

/-- Decidable componentwise ordering on `ArmCounts`. -/
instance instDecidableLEArmCounts : DecidableRel (· ≤ · : ArmCounts → ArmCounts → Prop) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Recorded successes $s_a(\boldsymbol{x})$ for arm $a$ in state $\boldsymbol{x}$. -/
def ArmCounts.s (x : ArmCounts) (a : Arm) : ℕ :=
  match a with
  | .C => x.sC
  | .D => x.sD

theorem ArmCounts.s_def (x : ArmCounts) (a : Arm) :
    x.s a = match a with | .C => x.sC | .D => x.sD := by rfl

@[simp, grind =] theorem ArmCounts.s_C (x : ArmCounts) : x.s .C = x.sC := by rfl
@[simp, grind =] theorem ArmCounts.s_D (x : ArmCounts) : x.s .D = x.sD := by rfl

/-- Recorded allocations $n_a(\boldsymbol{x})$ for arm $a$ in state $\boldsymbol{x}$. -/
def ArmCounts.n (x : ArmCounts) (a : Arm) : ℕ :=
  match a with
  | .C => x.nC
  | .D => x.nD

theorem ArmCounts.n_def (x : ArmCounts) (a : Arm) :
    x.n a = match a with | .C => x.nC | .D => x.nD := by rfl

@[simp, grind =] theorem ArmCounts.n_C (x : ArmCounts) : x.n .C = x.nC := by rfl
@[simp, grind =] theorem ArmCounts.n_D (x : ArmCounts) : x.n .D = x.nD := by rfl

/-- Total successes $s(\boldsymbol{x}) = s_{\mathrm{C}}(\boldsymbol{x}) +
s_{\mathrm{D}}(\boldsymbol{x})$ across both arms. -/
def ArmCounts.totalSuccesses (x : ArmCounts) : ℕ := x.sC + x.sD

@[simp, grind =]
theorem ArmCounts.totalSuccesses_def (x : ArmCounts) :
    x.totalSuccesses = x.sC + x.sD := by rfl

/-- Total allocations $n(\boldsymbol{x}) = n_{\mathrm{C}}(\boldsymbol{x}) +
n_{\mathrm{D}}(\boldsymbol{x})$ across both arms. -/
def ArmCounts.totalAllocations (x : ArmCounts) : ℕ := x.nC + x.nD

@[simp, grind =]
theorem ArmCounts.totalAllocations_def (x : ArmCounts) :
    x.totalAllocations = x.nC + x.nD := by rfl

/-- Projection mapping a trial history $h \in \mathcal{H}$ to its summary counts
$\boldsymbol{X}_t = ((S_{\mathrm{C},t}, S_{\mathrm{D},t}),
(N_{\mathrm{C},t}, N_{\mathrm{D},t}))$. -/
def historyToCounts (h : History) : ArmCounts :=
  ⟨historySuccesses .C h, historySuccesses .D h,
   historyAllocations .C h, historyAllocations .D h⟩

theorem historyToCounts_def (h : History) :
    historyToCounts h =
      ⟨historySuccesses .C h, historySuccesses .D h,
       historyAllocations .C h, historyAllocations .D h⟩ := by rfl

@[simp, grind =]
theorem historyToCounts_nil : historyToCounts [] = initialCounts := by rfl

@[simp]
theorem historyToCounts_sC (h : History) : (historyToCounts h).sC = historySuccesses .C h := by
  rfl
@[simp]
theorem historyToCounts_sD (h : History) : (historyToCounts h).sD = historySuccesses .D h := by
  rfl
@[simp]
theorem historyToCounts_nC (h : History) : (historyToCounts h).nC = historyAllocations .C h := by
  rfl
@[simp]
theorem historyToCounts_nD (h : History) : (historyToCounts h).nD = historyAllocations .D h := by
  rfl

/-- Epoch-$t$ state space
$\mathcal{X}_t = \{((s_{\mathrm{C}}, s_{\mathrm{D}}), (n_{\mathrm{C}}, n_{\mathrm{D}})) \in
\{0, \dots, t\}^4 : s_{\mathrm{C}} \le n_{\mathrm{C}},\, s_{\mathrm{D}} \le n_{\mathrm{D}},\,
n_{\mathrm{C}} + n_{\mathrm{D}} = t\}$. -/
def stateSpaceAt (t : ℕ) : Finset ArmCounts :=
  (((Finset.range (t + 1) ×ˢ Finset.range (t + 1)) ×ˢ
      (Finset.range (t + 1) ×ˢ Finset.range (t + 1))).image
    (fun p ↦ (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : ArmCounts))).filter
    (fun x ↦ x.sC ≤ x.nC ∧ x.sD ≤ x.nD ∧ x.nC + x.nD = t)

/-- Membership in $\mathcal{X}_t$ holds iff $s_{\mathrm{C}} \le n_{\mathrm{C}}$,
$s_{\mathrm{D}} \le n_{\mathrm{D}}$, and $n_{\mathrm{C}} + n_{\mathrm{D}} = t$. -/
@[simp, grind =]
theorem mem_stateSpaceAt {t : ℕ} {x : ArmCounts} :
    x ∈ stateSpaceAt t ↔ x.sC ≤ x.nC ∧ x.sD ≤ x.nD ∧ x.nC + x.nD = t := by
  simp only [stateSpaceAt, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hsC, hsD, hn⟩
  refine ⟨((x.sC, x.sD), (x.nC, x.nD)), ?_, rfl⟩
  dsimp only
  omega

/-- For any $\boldsymbol{x} \in \mathcal{X}_t$ and arm $a$, $s_a(\boldsymbol{x}) \le
n_a(\boldsymbol{x})$. -/
theorem ArmCounts.s_le_n_of_mem_stateSpaceAt {t : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt t) (a : Arm) : x.s a ≤ x.n a := by
  rw [mem_stateSpaceAt] at hx; cases a <;> simp [hx.1, hx.2.1]

/-- For any $\boldsymbol{x} \in \mathcal{X}_t$, total allocations equal $t$. -/
theorem ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt {t : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt t) : x.totalAllocations = t := by
  rw [ArmCounts.totalAllocations_def]
  exact (mem_stateSpaceAt.mp hx).2.2

/-- For any $\boldsymbol{x} \in \mathcal{X}_t$, total successes do not exceed total allocations. -/
theorem ArmCounts.totalSuccesses_le_totalAllocations_of_mem_stateSpaceAt {t : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt t) : x.totalSuccesses ≤ x.totalAllocations := by
  rw [mem_stateSpaceAt] at hx
  rw [ArmCounts.totalSuccesses_def, ArmCounts.totalAllocations_def]; omega

/-- The summary state of any trial history $h$ belongs to $\mathcal{X}_{|h|}$. -/
theorem historyToCounts_mem_stateSpaceAt (h : History) :
    historyToCounts h ∈ stateSpaceAt h.length := by
  rw [mem_stateSpaceAt]
  simp only [historyToCounts_sC, historyToCounts_sD, historyToCounts_nC, historyToCounts_nD]
  exact ⟨historySuccesses_le_historyAllocations .C h,
    historySuccesses_le_historyAllocations .D h,
    historyAllocations_C_add_D h⟩

/-- At decision epoch $t = 0$, $\mathcal{X}_0 = \{\boldsymbol{X}_0\}$. -/
@[simp]
theorem stateSpaceAt_zero : stateSpaceAt 0 = {initialCounts} := by
  ext x
  simp only [mem_stateSpaceAt, Finset.mem_singleton, ArmCounts.ext_iff, initialCounts]
  omega

/-- Distinct epoch state spaces $\mathcal{X}_{t_1}$ and $\mathcal{X}_{t_2}$ are disjoint. -/
theorem disjoint_stateSpaceAt {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (stateSpaceAt t₁) (stateSpaceAt t₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_stateSpaceAt] at hx₁ hx₂
  omega

/-- Horizon-$n$ state space $\mathcal{X} = \bigcup_{t=0}^n \mathcal{X}_t$. -/
def stateSpace (n : ℕ) : Finset ArmCounts :=
  (Finset.range (n + 1)).biUnion stateSpaceAt

theorem stateSpace_def (n : ℕ) :
    stateSpace n = (Finset.range (n + 1)).biUnion stateSpaceAt := by rfl

@[simp, grind =]
theorem mem_stateSpace {n : ℕ} {x : ArmCounts} :
    x ∈ stateSpace n ↔ x.sC ≤ x.nC ∧ x.sD ≤ x.nD ∧ x.nC + x.nD ≤ n := by
  simp only [stateSpace, Finset.mem_biUnion, Finset.mem_range, mem_stateSpaceAt]
  exact ⟨fun ⟨_, ht, hsC, hsD, rfl⟩ ↦ ⟨hsC, hsD, Nat.lt_succ_iff.mp ht⟩,
    fun ⟨hsC, hsD, hn⟩ ↦ ⟨x.nC + x.nD, Nat.lt_succ_iff.mpr hn, hsC, hsD, rfl⟩⟩

/-- Non-terminal state space $\mathcal{X}_{<n} = \bigcup_{t=0}^{n-1} \mathcal{X}_t$. -/
def nonTerminalStateSpace (n : ℕ) : Finset ArmCounts :=
  (Finset.range n).biUnion stateSpaceAt

theorem nonTerminalStateSpace_def (n : ℕ) :
    nonTerminalStateSpace n = (Finset.range n).biUnion stateSpaceAt := by rfl

@[simp, grind =]
theorem mem_nonTerminalStateSpace {n : ℕ} {x : ArmCounts} :
    x ∈ nonTerminalStateSpace n ↔ x.sC ≤ x.nC ∧ x.sD ≤ x.nD ∧ x.nC + x.nD < n := by
  simp only [nonTerminalStateSpace, Finset.mem_biUnion, Finset.mem_range, mem_stateSpaceAt]
  exact ⟨fun ⟨_, ht, hsC, hsD, rfl⟩ ↦ ⟨hsC, hsD, ht⟩,
    fun ⟨hsC, hsD, hn⟩ ↦ ⟨x.nC + x.nD, hn, hsC, hsD, rfl⟩⟩

/-- $\mathcal{X}_{<n}$ and $\mathcal{X}_n$ are disjoint. -/
theorem disjoint_nonTerminalStateSpace_stateSpaceAt (n : ℕ) :
    Disjoint (nonTerminalStateSpace n) (stateSpaceAt n) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_nonTerminalStateSpace] at hx₁
  rw [mem_stateSpaceAt] at hx₂
  omega

/-- $\mathcal{X} = \mathcal{X}_{<n} \cup \mathcal{X}_n$. -/
theorem stateSpace_eq_union (n : ℕ) :
    stateSpace n = nonTerminalStateSpace n ∪ stateSpaceAt n := by
  ext x
  simp only [Finset.mem_union, mem_stateSpace, mem_nonTerminalStateSpace, mem_stateSpaceAt]
  omega

/-! ### 4. State Increments, Markov Policies, and Transition Dynamics -/

/-- State increment $\partial\boldsymbol{s}_a$ after observing a success on arm $a$. -/
def deltaSuccess (a : Arm) : ArmCounts :=
  match a with
  | .C => ⟨1, 0, 1, 0⟩
  | .D => ⟨0, 1, 0, 1⟩

@[simp, grind =] theorem deltaSuccess_C : deltaSuccess .C = ⟨1, 0, 1, 0⟩ := by rfl
@[simp, grind =] theorem deltaSuccess_D : deltaSuccess .D = ⟨0, 1, 0, 1⟩ := by rfl

/-- State increment $\partial\boldsymbol{f}_a$ after observing a failure on arm $a$. -/
def deltaFailure (a : Arm) : ArmCounts :=
  match a with
  | .C => ⟨0, 0, 1, 0⟩
  | .D => ⟨0, 0, 0, 1⟩

@[simp, grind =] theorem deltaFailure_C : deltaFailure .C = ⟨0, 0, 1, 0⟩ := by rfl
@[simp, grind =] theorem deltaFailure_D : deltaFailure .D = ⟨0, 0, 0, 1⟩ := by rfl

/-- Success and failure increments on the same arm are distinct. -/
theorem deltaSuccess_ne_deltaFailure (a : Arm) : deltaSuccess a ≠ deltaFailure a := by
  cases a <;> simp [ArmCounts.ext_iff]

theorem add_deltaSuccess_ne_add_deltaFailure (x : ArmCounts) (a : Arm) :
    x + deltaSuccess a ≠ x + deltaFailure a := by
  cases a <;> intro h <;> simp [ArmCounts.ext_iff] at h

@[simp]
theorem add_right_inj_armCounts (x y z : ArmCounts) : x + y = x + z ↔ y = z := by
  simp only [ArmCounts.ext_iff, add_sC, add_sD, add_nC, add_nD]; omega

/-- Adding $\partial\boldsymbol{s}_a$ maps $\mathcal{X}_t$ into $\mathcal{X}_{t+1}$. -/
theorem add_deltaSuccess_mem_stateSpaceAt {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t)
    (a : Arm) : x + deltaSuccess a ∈ stateSpaceAt (t + 1) := by
  rw [mem_stateSpaceAt] at hx ⊢
  cases a <;> simp <;> omega

/-- Adding $\partial\boldsymbol{f}_a$ maps $\mathcal{X}_t$ into $\mathcal{X}_{t+1}$. -/
theorem add_deltaFailure_mem_stateSpaceAt {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t)
    (a : Arm) : x + deltaFailure a ∈ stateSpaceAt (t + 1) := by
  rw [mem_stateSpaceAt] at hx ⊢
  cases a <;> simp <;> omega

/-- Conditional one-step state transition probability $q(\boldsymbol{x}_{t+1}, \boldsymbol{x}_t, a)
= \mathbb{P}_{\boldsymbol{\theta}}(\boldsymbol{X}_{t+1} = \boldsymbol{x}_{t+1} \mid
\boldsymbol{X}_t = \boldsymbol{x}_t, A_t = a)$. -/
def stateTransitionArm (θ : Param) (xNext x : ArmCounts) (a : Arm) : ℝ :=
  if xNext = x + deltaSuccess a then θ a
  else if xNext = x + deltaFailure a then 1 - θ a
  else 0

theorem stateTransitionArm_def (θ : Param) (xNext x : ArmCounts) (a : Arm) :
    stateTransitionArm θ xNext x a =
      if xNext = x + deltaSuccess a then θ a
      else if xNext = x + deltaFailure a then 1 - θ a
      else 0 := by rfl

/-- Nonnegativity of $q(\boldsymbol{x}_{t+1}, \boldsymbol{x}_t, a)$ for $\boldsymbol{\theta} \in
[0, 1]^2$. -/
theorem stateTransitionArm_nonneg {θ : Param} (hθ : IsArmProb θ)
    (xNext x : ArmCounts) (a : Arm) : 0 ≤ stateTransitionArm θ xNext x a := by
  rw [stateTransitionArm_def]
  split_ifs
  · exact hθ.nonneg a
  · exact hθ.one_sub_nonneg a
  · exact le_rfl

/-- One-step expectation under conditional arm transition $q(\cdot, \boldsymbol{x}, a)$. -/
theorem sum_stateTransitionArm_mul (θ : Param) {t : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt t) (a : Arm) (f : ArmCounts → ℝ) :
    ∑ xNext ∈ stateSpaceAt (t + 1), stateTransitionArm θ xNext x a * f xNext =
      θ a * f (x + deltaSuccess a) + (1 - θ a) * f (x + deltaFailure a) := by
  have hne : x + deltaSuccess a ≠ x + deltaFailure a := add_deltaSuccess_ne_add_deltaFailure x a
  have h1 : ∀ xNext ∈ stateSpaceAt (t + 1),
      stateTransitionArm θ xNext x a * f xNext =
        (if xNext = x + deltaSuccess a then θ a * f xNext else 0) +
        (if xNext = x + deltaFailure a then (1 - θ a) * f xNext else 0) := by
    intro xNext _
    rw [stateTransitionArm_def]
    split_ifs with hs hf
    · exact absurd (hs.symm.trans hf) hne
    · ring
    · ring
    · ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [add_deltaSuccess_mem_stateSpaceAt hx a, add_deltaFailure_mem_stateSpaceAt hx a]

/-- Conditional arm transition probabilities sum to $1$ over $\mathcal{X}_{t+1}$. -/
theorem sum_stateTransitionArm_eq_one (θ : Param) {t : ℕ} {x : ArmCounts}
    (hx : x ∈ stateSpaceAt t) (a : Arm) :
    ∑ xNext ∈ stateSpaceAt (t + 1), stateTransitionArm θ xNext x a = 1 := by
  have h := sum_stateTransitionArm_mul θ hx a (fun _ ↦ 1)
  simp only [mul_one] at h
  linarith

/-- A Markov response-adaptive procedure $\pi : \mathcal{X} \to \mathbb{R}$ mapping summary counts
to the next participant's control-arm allocation probability. -/
abbrev MarkovPolicy := ArmCounts → ℝ

/-- Admissibility of a Markov policy $\pi$ with randomization degree $p$, requiring
$\pi(\boldsymbol{x}) \in [1 - p, p]$ for every state $\boldsymbol{x}$. -/
def IsAdmissiblePolicy (p : ℝ) (π : MarkovPolicy) : Prop :=
  ∀ x : ArmCounts, π x ∈ Set.Icc (1 - p) p

theorem isAdmissiblePolicy_def (p : ℝ) (π : MarkovPolicy) :
    IsAdmissiblePolicy p π ↔ ∀ x : ArmCounts, π x ∈ Set.Icc (1 - p) p := by rfl

@[simp, grind =]
theorem isAdmissiblePolicy_iff (p : ℝ) (π : MarkovPolicy) :
    IsAdmissiblePolicy p π ↔ ∀ x : ArmCounts, 1 - p ≤ π x ∧ π x ≤ p := by rfl

/-- Control allocation probabilities of an admissible policy with $p \le 1$ are nonnegative. -/
theorem IsAdmissiblePolicy.nonneg {p : ℝ} {π : MarkovPolicy} (hp : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π) (x : ArmCounts) : 0 ≤ π x := by
  have hx := isAdmissiblePolicy_iff p π |>.mp hπ x
  linarith

/-- Control allocation probabilities of an admissible policy with $p \le 1$ are at most $1$. -/
theorem IsAdmissiblePolicy.le_one {p : ℝ} {π : MarkovPolicy} (hp : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π) (x : ArmCounts) : π x ≤ 1 :=
  (isAdmissiblePolicy_iff p π |>.mp hπ x).2.trans hp

/-- Developmental allocation probabilities $1 - \pi(\boldsymbol{x})$ are nonnegative for $p \le
1$. -/
theorem IsAdmissiblePolicy.one_sub_nonneg {p : ℝ} {π : MarkovPolicy} (hp : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π) (x : ArmCounts) : 0 ≤ 1 - π x :=
  sub_nonneg.mpr (hπ.le_one hp x)

/-- Allocation probability $\pi(\boldsymbol{x})^{\iota_a} (1 - \pi(\boldsymbol{x}))^{1 - \iota_a}$
for arm $a$ in state $\boldsymbol{x}$ under policy $\pi$. -/
def actionAllocationProb (π : MarkovPolicy) (x : ArmCounts) (a : Arm) : ℝ :=
  (π x) ^ (armIndicator a) * (1 - π x) ^ (1 - armIndicator a)

theorem actionAllocationProb_def (π : MarkovPolicy) (x : ArmCounts) (a : Arm) :
    actionAllocationProb π x a =
      (π x) ^ (armIndicator a) * (1 - π x) ^ (1 - armIndicator a) := by rfl

@[simp, grind =]
theorem actionAllocationProb_C (π : MarkovPolicy) (x : ArmCounts) :
    actionAllocationProb π x .C = π x := by simp [actionAllocationProb_def]

@[simp, grind =]
theorem actionAllocationProb_D (π : MarkovPolicy) (x : ArmCounts) :
    actionAllocationProb π x .D = 1 - π x := by simp [actionAllocationProb_def]

/-- Arm allocation probabilities sum to $1$ at every state. -/
theorem sum_actionAllocationProb (π : MarkovPolicy) (x : ArmCounts) :
    ∑ a : Arm, actionAllocationProb π x a = 1 := by
  rw [sum_arm]; simp

/-- Nonnegativity of arm allocation probabilities under an admissible policy with $p \le 1$. -/
theorem actionAllocationProb_nonneg {p : ℝ} {π : MarkovPolicy} (hp : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π) (x : ArmCounts) (a : Arm) :
    0 ≤ actionAllocationProb π x a := by
  cases a
  · simp [hπ.nonneg hp x]
  · simp [hπ.one_sub_nonneg hp x]

/-- One-step Markov transition probability
$\mathbb{P}^\pi_{\boldsymbol{\theta}}(\boldsymbol{X}_{t+1} = \boldsymbol{x}_{t+1} \mid
\boldsymbol{X}_t = \boldsymbol{x}_t)$. -/
def markovTransition (θ : Param) (π : MarkovPolicy) (xNext x : ArmCounts) : ℝ :=
  ∑ a : Arm, stateTransitionArm θ xNext x a * actionAllocationProb π x a

theorem markovTransition_def (θ : Param) (π : MarkovPolicy) (xNext x : ArmCounts) :
    markovTransition θ π xNext x =
      ∑ a : Arm, stateTransitionArm θ xNext x a * actionAllocationProb π x a := by rfl

/-- Nonnegativity of Markov transition probabilities for $\boldsymbol{\theta} \in [0, 1]^2$ and
admissible $\pi$ with $p \le 1$. -/
theorem markovTransition_nonneg {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π)
    (xNext x : ArmCounts) : 0 ≤ markovTransition θ π xNext x := by
  rw [markovTransition_def]
  exact Finset.sum_nonneg (fun a _ ↦
    mul_nonneg (stateTransitionArm_nonneg hθ xNext x a) (actionAllocationProb_nonneg hp hπ x a))

/-- Transitions from $\boldsymbol{x} \in \mathcal{X}_t$ vanish outside $\mathcal{X}_{t+1}$. -/
theorem markovTransition_eq_zero_of_not_mem (θ : Param) (π : MarkovPolicy)
    {t : ℕ} {x xNext : ArmCounts} (hx : x ∈ stateSpaceAt t)
    (hxNext : xNext ∉ stateSpaceAt (t + 1)) :
    markovTransition θ π xNext x = 0 := by
  rw [markovTransition_def]
  refine Finset.sum_eq_zero (fun a _ ↦ ?_)
  have hs : xNext ≠ x + deltaSuccess a :=
    fun h ↦ hxNext (h ▸ add_deltaSuccess_mem_stateSpaceAt hx a)
  have hf : xNext ≠ x + deltaFailure a :=
    fun h ↦ hxNext (h ▸ add_deltaFailure_mem_stateSpaceAt hx a)
  simp [stateTransitionArm_def, hs, hf]

/-- One-step conditional expectation formula for `markovTransition`. -/
theorem sum_markovTransition_mul (θ : Param) (π : MarkovPolicy)
    {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (f : ArmCounts → ℝ) :
    ∑ xNext ∈ stateSpaceAt (t + 1), markovTransition θ π xNext x * f xNext =
      ∑ a : Arm, actionAllocationProb π x a *
        (θ a * f (x + deltaSuccess a) + (1 - θ a) * f (x + deltaFailure a)) := by
  simp_rw [markovTransition_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  have h1 : ∀ xNext ∈ stateSpaceAt (t + 1),
      stateTransitionArm θ xNext x a * actionAllocationProb π x a * f xNext =
        actionAllocationProb π x a * (stateTransitionArm θ xNext x a * f xNext) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_stateTransitionArm_mul θ hx a f]

/-- One-step Markov transition probabilities sum to $1$ over $\mathcal{X}_{t+1}$. -/
theorem sum_markovTransition_eq_one (θ : Param) (π : MarkovPolicy)
    {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) :
    ∑ xNext ∈ stateSpaceAt (t + 1), markovTransition θ π xNext x = 1 := by
  have h := sum_markovTransition_mul θ π hx (fun _ ↦ 1)
  simpa only [mul_one, add_sub_cancel, sum_actionAllocationProb] using h

/-- State distribution $\mathbb{P}^\pi_{\boldsymbol{\theta}}(\boldsymbol{X}_t = \boldsymbol{x})$
at decision epoch $t$. -/
def stateProb (θ : Param) (π : MarkovPolicy) : ℕ → ArmCounts → ℝ
  | 0, x => if x = initialCounts then 1 else 0
  | t + 1, xNext => ∑ x ∈ stateSpaceAt t, stateProb θ π t x * markovTransition θ π xNext x

@[simp]
theorem stateProb_zero (θ : Param) (π : MarkovPolicy) (x : ArmCounts) :
    stateProb θ π 0 x = if x = initialCounts then 1 else 0 := by rfl

theorem stateProb_succ (θ : Param) (π : MarkovPolicy) (t : ℕ) (xNext : ArmCounts) :
    stateProb θ π (t + 1) xNext =
      ∑ x ∈ stateSpaceAt t, stateProb θ π t x * markovTransition θ π xNext x := by rfl

/-- `stateProb` vanishes outside $\mathcal{X}_t$. -/
theorem stateProb_eq_zero_of_not_mem (θ : Param) (π : MarkovPolicy)
    {t : ℕ} {x : ArmCounts} (hx : x ∉ stateSpaceAt t) :
    stateProb θ π t x = 0 := by
  cases t with
  | zero =>
    rw [stateSpaceAt_zero, Finset.mem_singleton] at hx
    simp [hx]
  | succ t =>
    rw [stateProb_succ]
    refine Finset.sum_eq_zero (fun xPrev hxPrev ↦ ?_)
    rw [markovTransition_eq_zero_of_not_mem θ π hxPrev hx, mul_zero]

/-- Nonnegativity of `stateProb` under $\boldsymbol{\theta} \in [0, 1]^2$ and admissible $\pi$ with
$p \le 1$. -/
theorem stateProb_nonneg {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π)
    (t : ℕ) (x : ArmCounts) : 0 ≤ stateProb θ π t x := by
  induction t generalizing x with
  | zero => simp only [stateProb_zero]; split_ifs <;> linarith
  | succ t ih =>
    rw [stateProb_succ]
    exact Finset.sum_nonneg (fun xPrev _ ↦
      mul_nonneg (ih xPrev) (markovTransition_nonneg hθ hp hπ x xPrev))

/-- At every epoch $t$, `stateProb` sums to $1$ over $\mathcal{X}_t$. -/
theorem sum_stateProb_eq_one (θ : Param) (π : MarkovPolicy) (t : ℕ) :
    ∑ x ∈ stateSpaceAt t, stateProb θ π t x = 1 := by
  induction t with
  | zero => simp [stateSpaceAt_zero]
  | succ t ih =>
    simp_rw [stateProb_succ]
    rw [Finset.sum_comm]
    have h1 : ∀ x ∈ stateSpaceAt t,
        ∑ xNext ∈ stateSpaceAt (t + 1), stateProb θ π t x * markovTransition θ π xNext x =
          stateProb θ π t x := fun x hx ↦ by
      rw [← Finset.mul_sum, sum_markovTransition_eq_one θ π hx, mul_one]
    rw [Finset.sum_congr rfl h1, ih]

/-- Expectation $\mathbb{E}^\pi_{\boldsymbol{\theta}}[f(\boldsymbol{X}_t)]$ of a state function at
decision epoch $t$. -/
def expectState (θ : Param) (π : MarkovPolicy) (t : ℕ) (f : ArmCounts → ℝ) : ℝ :=
  ∑ x ∈ stateSpaceAt t, stateProb θ π t x * f x

theorem expectState_def (θ : Param) (π : MarkovPolicy) (t : ℕ) (f : ArmCounts → ℝ) :
    expectState θ π t f = ∑ x ∈ stateSpaceAt t, stateProb θ π t x * f x := by rfl

@[simp]
theorem expectState_zero (θ : Param) (π : MarkovPolicy) (f : ArmCounts → ℝ) :
    expectState θ π 0 f = f initialCounts := by
  simp [expectState_def, stateSpaceAt_zero]

@[simp]
theorem expectState_const (θ : Param) (π : MarkovPolicy) (t : ℕ) (c : ℝ) :
    expectState θ π t (fun _ ↦ c) = c := by
  rw [expectState_def, ← Finset.sum_mul, sum_stateProb_eq_one, one_mul]

theorem expectState_add (θ : Param) (π : MarkovPolicy) (t : ℕ) (f g : ArmCounts → ℝ) :
    expectState θ π t (fun x ↦ f x + g x) = expectState θ π t f + expectState θ π t g := by
  simp_rw [expectState_def, mul_add, Finset.sum_add_distrib]

theorem expectState_sub (θ : Param) (π : MarkovPolicy) (t : ℕ) (f g : ArmCounts → ℝ) :
    expectState θ π t (fun x ↦ f x - g x) = expectState θ π t f - expectState θ π t g := by
  simp_rw [expectState_def, mul_sub, Finset.sum_sub_distrib]

theorem expectState_mul_const (θ : Param) (π : MarkovPolicy) (t : ℕ)
    (f : ArmCounts → ℝ) (c : ℝ) :
    expectState θ π t (fun x ↦ f x * c) = expectState θ π t f * c := by
  rw [expectState_def, expectState_def, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem expectState_const_mul (θ : Param) (π : MarkovPolicy) (t : ℕ)
    (c : ℝ) (f : ArmCounts → ℝ) :
    expectState θ π t (fun x ↦ c * f x) = c * expectState θ π t f := by
  rw [expectState_def, expectState_def, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Nonnegativity of `expectState` for nonnegative functions on $\mathcal{X}_t$. -/
theorem expectState_nonneg {θ : Param} {p : ℝ} {π : MarkovPolicy}
    (hθ : IsArmProb θ) (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π)
    (t : ℕ) {f : ArmCounts → ℝ} (hf : ∀ x ∈ stateSpaceAt t, 0 ≤ f x) :
    0 ≤ expectState θ π t f := by
  rw [expectState_def]
  exact Finset.sum_nonneg (fun x hx ↦ mul_nonneg (stateProb_nonneg hθ hp hπ t x) (hf x hx))

/-- One-step tower property for `expectState`. -/
theorem expectState_succ (θ : Param) (π : MarkovPolicy) (t : ℕ) (f : ArmCounts → ℝ) :
    expectState θ π (t + 1) f =
      expectState θ π t (fun x ↦
        ∑ a : Arm, actionAllocationProb π x a *
          (θ a * f (x + deltaSuccess a) + (1 - θ a) * f (x + deltaFailure a))) := by
  simp_rw [expectState_def, stateProb_succ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  have h1 : ∀ xNext ∈ stateSpaceAt (t + 1),
      stateProb θ π t x * markovTransition θ π xNext x * f xNext =
        stateProb θ π t x * (markovTransition θ π xNext x * f xNext) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_markovTransition_mul θ π hx f]

/-! ### 5. Policy Path Weights, Bernoulli Likelihoods, and General CMDP Formulation -/

/-- Recursive policy path weight $g_t^\pi(\boldsymbol{x}_t)$ aggregating policy allocation
probabilities over all trial paths reaching $\boldsymbol{x}_t$ at epoch $t$. -/
def pathWeight (π : MarkovPolicy) : ℕ → ArmCounts → ℝ
  | 0, x => if x = initialCounts then 1 else 0
  | t + 1, xNext =>
    ∑ x ∈ stateSpaceAt t, ∑ a : Arm,
      (if xNext = x + deltaSuccess a ∨ xNext = x + deltaFailure a then
        pathWeight π t x * actionAllocationProb π x a
      else 0)

@[simp]
theorem pathWeight_zero (π : MarkovPolicy) (x : ArmCounts) :
    pathWeight π 0 x = if x = initialCounts then 1 else 0 := by rfl

theorem pathWeight_succ (π : MarkovPolicy) (t : ℕ) (xNext : ArmCounts) :
    pathWeight π (t + 1) xNext =
      ∑ x ∈ stateSpaceAt t, ∑ a : Arm,
        (if xNext = x + deltaSuccess a ∨ xNext = x + deltaFailure a then
          pathWeight π t x * actionAllocationProb π x a
        else 0) := by rfl

/-- `pathWeight` vanishes outside $\mathcal{X}_t$. -/
theorem pathWeight_eq_zero_of_not_mem (π : MarkovPolicy)
    {t : ℕ} {x : ArmCounts} (hx : x ∉ stateSpaceAt t) :
    pathWeight π t x = 0 := by
  cases t with
  | zero =>
    rw [stateSpaceAt_zero, Finset.mem_singleton] at hx
    simp [hx]
  | succ t =>
    rw [pathWeight_succ]
    refine Finset.sum_eq_zero (fun xPrev hxPrev ↦ Finset.sum_eq_zero (fun a _ ↦ ?_))
    have hs : x ≠ xPrev + deltaSuccess a :=
      fun h ↦ hx (h ▸ add_deltaSuccess_mem_stateSpaceAt hxPrev a)
    have hf : x ≠ xPrev + deltaFailure a :=
      fun h ↦ hx (h ▸ add_deltaFailure_mem_stateSpaceAt hxPrev a)
    simp [hs, hf]

/-- Under an admissible policy with $p \le 1$, policy path weights $g_t^\pi(\boldsymbol{x})$ are
nonnegative. -/
theorem pathWeight_nonneg {p : ℝ} {π : MarkovPolicy} (hp : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π) (t : ℕ) (x : ArmCounts) :
    0 ≤ pathWeight π t x := by
  induction t generalizing x with
  | zero => simp only [pathWeight_zero]; split_ifs <;> linarith
  | succ t ih =>
    rw [pathWeight_succ]
    refine Finset.sum_nonneg (fun xPrev _ ↦ Finset.sum_nonneg (fun a _ ↦ ?_))
    split_ifs
    · exact mul_nonneg (ih xPrev) (actionAllocationProb_nonneg hp hπ xPrev a)
    · exact le_rfl

/-- Bernoulli outcome likelihood $\prod_{a \in \{\mathrm{C}, \mathrm{D}\}}
\theta_a^{s_a(\boldsymbol{x})} (1 - \theta_a)^{n_a(\boldsymbol{x}) - s_a(\boldsymbol{x})}$. -/
def bernoulliLikelihood (θ : Param) (x : ArmCounts) : ℝ :=
  ∏ a : Arm, (θ a) ^ (x.s a) * (1 - θ a) ^ (x.n a - x.s a)

theorem bernoulliLikelihood_def (θ : Param) (x : ArmCounts) :
    bernoulliLikelihood θ x =
      ∏ a : Arm, (θ a) ^ (x.s a) * (1 - θ a) ^ (x.n a - x.s a) := by rfl

@[simp]
theorem bernoulliLikelihood_initialCounts (θ : Param) :
    bernoulliLikelihood θ initialCounts = 1 := by
  simp [bernoulliLikelihood_def]

/-- Nonnegativity of `bernoulliLikelihood` for $\boldsymbol{\theta} \in [0, 1]^2$. -/
theorem bernoulliLikelihood_nonneg {θ : Param} (hθ : IsArmProb θ) (x : ArmCounts) :
    0 ≤ bernoulliLikelihood θ x := by
  rw [bernoulliLikelihood_def]
  exact Finset.prod_nonneg (fun a _ ↦
    mul_nonneg (pow_nonneg (hθ.nonneg a) _) (pow_nonneg (hθ.one_sub_nonneg a) _))

/-- Total expected reward $\mathbb{E}^\pi\left[\sum_{t=0}^n r(\boldsymbol{X}_t,
\pi(\boldsymbol{X}_t))\right] = \sum_{t=0}^n \sum_{\boldsymbol{x}_t \in \mathcal{X}_t}
g_t^\pi(\boldsymbol{x}_t) q(\boldsymbol{x}_t) r(\boldsymbol{x}_t, \pi(\boldsymbol{x}_t))$ over
horizon $n$ under marginal likelihood $q$, step reward $r$, and Markov policy $\pi$. -/
def expectedTotalReward (n : ℕ) (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (π : MarkovPolicy) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, pathWeight π t x * q x * r x (π x)

theorem expectedTotalReward_def (n : ℕ) (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (π : MarkovPolicy) :
    expectedTotalReward n q r π =
      ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, pathWeight π t x * q x * r x (π x) := by
  rfl

/-- A step reward $r(\boldsymbol{x}, \delta)$ is action-affine if at every state $\boldsymbol{x}$
it is an affine function of the control allocation probability $\delta$ (representing expected
reward under randomization between arms) and is independent of $\delta$ at terminal horizon $n$. -/
def IsActionAffine (n : ℕ) (r : ArmCounts → ℝ → ℝ) : Prop :=
  (∀ x : ArmCounts, ∃ a b : ℝ, ∀ δ : ℝ, r x δ = a * δ + b) ∧
    ∀ x ∈ stateSpaceAt n, ∀ δ₁ δ₂ : ℝ, r x δ₁ = r x δ₂

theorem isActionAffine_def (n : ℕ) (r : ArmCounts → ℝ → ℝ) :
    IsActionAffine n r ↔
      (∀ x : ArmCounts, ∃ a b : ℝ, ∀ δ : ℝ, r x δ = a * δ + b) ∧
        ∀ x ∈ stateSpaceAt n, ∀ δ₁ δ₂ : ℝ, r x δ₁ = r x δ₂ := by rfl

/-- An action-affine step reward preserves convex combinations of actions at every state. -/
theorem IsActionAffine.convex_combo {n : ℕ} {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    (x : ArmCounts) (α δ₁ δ₂ : ℝ) :
    r x (α * δ₁ + (1 - α) * δ₂) = α * r x δ₁ + (1 - α) * r x δ₂ := by
  rcases (isActionAffine_def n r |>.mp hr).1 x with ⟨a, b, hab⟩
  rw [hab, hab, hab]
  ring

/-- Feasibility of a Markov policy $\pi$ for the multi-prior CMDP problem with constraint set
$\mathcal{C}$: $\pi$ is $p$-admissible and satisfies $\mathbb{E}^\pi_c\left[\sum_{t=0}^n
r_c(\boldsymbol{X}_t, \pi(\boldsymbol{X}_t))\right] \le V_c$ for every $c \in \mathcal{C}$. -/
def IsFeasibleCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) : Prop :=
  IsAdmissiblePolicy p π ∧ ∀ c ∈ Cset, expectedTotalReward n (qc c) (rc c) π ≤ Vc c

theorem isFeasibleCMDP_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) :
    IsFeasibleCMDP Cset n p qc rc Vc π ↔
      IsAdmissiblePolicy p π ∧ ∀ c ∈ Cset, expectedTotalReward n (qc c) (rc c) π ≤ Vc c := by
  rfl

/-- Optimality of a Markov policy $\pi$ for the multi-prior CMDP problem. -/
def IsOptimalCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) : Prop :=
  IsFeasibleCMDP Cset n p qc rc Vc π ∧
    ∀ π' : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π' →
      expectedTotalReward n q r π' ≤ expectedTotalReward n q r π

theorem isOptimalCMDP_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) :
    IsOptimalCMDP Cset n p q r qc rc Vc π ↔
      IsFeasibleCMDP Cset n p qc rc Vc π ∧
        ∀ π' : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π' →
          expectedTotalReward n q r π' ≤ expectedTotalReward n q r π := by rfl

/-- Optimal value $V = \sup_{\pi \text{ feasible}} \mathbb{E}^\pi\left[\sum_{t=0}^n
r(\boldsymbol{X}_t, \pi(\boldsymbol{X}_t))\right]$ of the multi-prior CMDP problem. -/
noncomputable def cmdpOptimalValue {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) : ℝ :=
  sSup (expectedTotalReward n q r '' {π : MarkovPolicy | IsFeasibleCMDP Cset n p qc rc Vc π})

theorem cmdpOptimalValue_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) :
    cmdpOptimalValue Cset n p q r qc rc Vc =
      sSup (expectedTotalReward n q r ''
        {π : MarkovPolicy | IsFeasibleCMDP Cset n p qc rc Vc π}) := by rfl

/-- Change-of-measure transformed constraint reward $\tilde{r}_c(\boldsymbol{x}_t, \delta_t) =
r_c(\boldsymbol{x}_t, \delta_t) q_c(\boldsymbol{x}_t) / q(\boldsymbol{x}_t)$ if
$q(\boldsymbol{x}_t) > 0$, and $0$ otherwise. -/
noncomputable def transformedReward (q qc : ArmCounts → ℝ) (rc : ArmCounts → ℝ → ℝ)
    (x : ArmCounts) (δ : ℝ) : ℝ :=
  if 0 < q x then rc x δ * qc x / q x else 0

theorem transformedReward_def (q qc : ArmCounts → ℝ) (rc : ArmCounts → ℝ → ℝ)
    (x : ArmCounts) (δ : ℝ) :
    transformedReward q qc rc x δ = if 0 < q x then rc x δ * qc x / q x else 0 := by rfl

@[simp]
theorem transformedReward_of_pos {q qc : ArmCounts → ℝ} (rc : ArmCounts → ℝ → ℝ)
    {x : ArmCounts} (hq : 0 < q x) (δ : ℝ) :
    transformedReward q qc rc x δ = rc x δ * qc x / q x := by
  simp only [transformedReward_def, hq, ↓reduceIte]

@[simp]
theorem transformedReward_of_nonpos {q qc : ArmCounts → ℝ} (rc : ArmCounts → ℝ → ℝ)
    {x : ArmCounts} (hq : q x ≤ 0) (δ : ℝ) :
    transformedReward q qc rc x δ = 0 := by
  simp only [transformedReward_def, not_lt_of_ge hq, ↓reduceIte]

/-- Action-affinity is preserved under `transformedReward`. -/
theorem IsActionAffine.transformedReward {n : ℕ} {rc : ArmCounts → ℝ → ℝ}
    (hrc : IsActionAffine n rc) (q qc : ArmCounts → ℝ) :
    IsActionAffine n (Papers.arxiv_2401_15694.transformedReward q qc rc) := by
  rw [isActionAffine_def] at hrc ⊢
  refine ⟨fun x ↦ ?_, fun x hx δ₁ δ₂ ↦ ?_⟩
  · by_cases hq : 0 < q x
    · rcases hrc.1 x with ⟨a, b, hab⟩
      refine ⟨a * qc x / q x, b * qc x / q x, fun δ ↦ ?_⟩
      rw [transformedReward_of_pos rc hq, hab]
      ring
    · exact ⟨0, 0, fun δ ↦ by simp [transformedReward_of_nonpos rc (le_of_not_gt hq)]⟩
  · simp only [transformedReward_def, hrc.2 x hx δ₁ δ₂]

/-- A function $q : \mathrm{ArmCounts} \to \mathbb{R}$ is a valid prior marginal likelihood up to
horizon $n$ if $q(\boldsymbol{X}_0) = 1$, $q(\boldsymbol{x}) \ge 0$ on $\mathcal{X}$, and
$q(\boldsymbol{x} + \partial\boldsymbol{s}_a) + q(\boldsymbol{x} + \partial\boldsymbol{f}_a) =
q(\boldsymbol{x})$ for every non-terminal state $\boldsymbol{x} \in \mathcal{X}_{<n}$ and arm $a$.
Every prior probability measure on $[0, 1]^2$ induces a marginal likelihood satisfying these
conditions. -/
def IsMarginalLikelihood (n : ℕ) (q : ArmCounts → ℝ) : Prop :=
  q initialCounts = 1 ∧
    (∀ x ∈ stateSpace n, 0 ≤ q x) ∧
    ∀ x ∈ nonTerminalStateSpace n, ∀ a : Arm,
      q (x + deltaSuccess a) + q (x + deltaFailure a) = q x

theorem isMarginalLikelihood_def (n : ℕ) (q : ArmCounts → ℝ) :
    IsMarginalLikelihood n q ↔
      q initialCounts = 1 ∧
        (∀ x ∈ stateSpace n, 0 ≤ q x) ∧
        ∀ x ∈ nonTerminalStateSpace n, ∀ a : Arm,
          q (x + deltaSuccess a) + q (x + deltaFailure a) = q x := by rfl

/-- Prior predictive one-step transition kernel
$\mathbb{P}(\boldsymbol{X}_{t+1} = \boldsymbol{x}_{t+1} \mid \boldsymbol{X}_t = \boldsymbol{x}_t,
\delta_t)$ associated with any marginal likelihood $q$: when $q(\boldsymbol{x}_t) > 0$, arm-$a$
success has conditional probability $q(\boldsymbol{x}_t + \partial\boldsymbol{s}_a) /
q(\boldsymbol{x}_t)$, and when $q(\boldsymbol{x}_t) = 0$ (an unreachable zero-likelihood state) a
default probability-preserving failure transition is used. -/
noncomputable def marginalPredictiveTransition (q : ArmCounts → ℝ)
    (xNext x : ArmCounts) (δ : ℝ) : ℝ :=
  if 0 < q x then
    if xNext = x + deltaSuccess .C then δ * (q (x + deltaSuccess .C) / q x)
    else if xNext = x + deltaFailure .C then δ * (q (x + deltaFailure .C) / q x)
    else if xNext = x + deltaSuccess .D then (1 - δ) * (q (x + deltaSuccess .D) / q x)
    else if xNext = x + deltaFailure .D then (1 - δ) * (q (x + deltaFailure .D) / q x)
    else 0
  else
    if xNext = x + deltaFailure .C then δ
    else if xNext = x + deltaFailure .D then 1 - δ
    else 0

theorem marginalPredictiveTransition_def (q : ArmCounts → ℝ)
    (xNext x : ArmCounts) (δ : ℝ) :
    marginalPredictiveTransition q xNext x δ =
      if 0 < q x then
        if xNext = x + deltaSuccess .C then δ * (q (x + deltaSuccess .C) / q x)
        else if xNext = x + deltaFailure .C then δ * (q (x + deltaFailure .C) / q x)
        else if xNext = x + deltaSuccess .D then (1 - δ) * (q (x + deltaSuccess .D) / q x)
        else if xNext = x + deltaFailure .D then (1 - δ) * (q (x + deltaFailure .D) / q x)
        else 0
      else
        if xNext = x + deltaFailure .C then δ
        else if xNext = x + deltaFailure .D then 1 - δ
        else 0 := by rfl

/-- Adding $\partial\boldsymbol{s}_a$ multiplies `bernoulliLikelihood` by $\theta_a$. -/
theorem bernoulliLikelihood_add_deltaSuccess (θ : Param) (x : ArmCounts) (a : Arm) :
    bernoulliLikelihood θ (x + deltaSuccess a) = bernoulliLikelihood θ x * θ a := by
  rw [bernoulliLikelihood_def, bernoulliLikelihood_def, prod_arm, prod_arm]
  cases a <;> simp [pow_succ] <;> ring

/-- Adding $\partial\boldsymbol{f}_a$ multiplies `bernoulliLikelihood` by $1 - \theta_a$ whenever
$s_{\mathrm{C}} \le n_{\mathrm{C}}$ and $s_{\mathrm{D}} \le n_{\mathrm{D}}$. -/
theorem bernoulliLikelihood_add_deltaFailure (θ : Param) {x : ArmCounts} (a : Arm)
    (hsC : x.sC ≤ x.nC) (hsD : x.sD ≤ x.nD) :
    bernoulliLikelihood θ (x + deltaFailure a) = bernoulliLikelihood θ x * (1 - θ a) := by
  rw [bernoulliLikelihood_def, bernoulliLikelihood_def, prod_arm, prod_arm]
  cases a
  · have hsub : x.nC + 1 - x.sC = x.nC - x.sC + 1 := by omega
    simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      deltaFailure_C, add_sC, add_nC, add_sD, add_nD, add_zero, hsub, pow_succ]
    ring
  · have hsub : x.nD + 1 - x.sD = x.nD - x.sD + 1 := by omega
    simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      deltaFailure_D, add_sC, add_nC, add_sD, add_nD, add_zero, hsub, pow_succ]
    ring

/-- Frequentist data likelihood factorization: for every parameter $\boldsymbol{\theta}$, Markov
policy $\pi$, epoch $t$, and state $\boldsymbol{x}$,
$\mathbb{P}^\pi_{\boldsymbol{\theta}}(\boldsymbol{X}_t = \boldsymbol{x}) =
g_t^\pi(\boldsymbol{x}) \prod_{a \in \{\mathrm{C}, \mathrm{D}\}} \theta_a^{s_a(\boldsymbol{x})}
(1 - \theta_a)^{n_a(\boldsymbol{x}) - s_a(\boldsymbol{x})}$. -/
theorem stateProb_eq_pathWeight_mul_bernoulliLikelihood (θ : Param) (π : MarkovPolicy)
    (t : ℕ) (x : ArmCounts) :
    stateProb θ π t x = pathWeight π t x * bernoulliLikelihood θ x := by
  induction t generalizing x with
  | zero =>
    simp only [stateProb_zero, pathWeight_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | succ t ih =>
    rw [stateProb_succ, pathWeight_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun xPrev hxPrev ↦ ?_)
    rw [mem_stateSpaceAt] at hxPrev
    rw [ih xPrev, markovTransition_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [stateTransitionArm_def]
    by_cases hs : x = xPrev + deltaSuccess a
    · subst hs
      simp [bernoulliLikelihood_add_deltaSuccess]
      ring
    · by_cases hf : x = xPrev + deltaFailure a
      · subst hf
        simp [hs, bernoulliLikelihood_add_deltaFailure θ a hxPrev.1 hxPrev.2.1]
        ring
      · simp [hs, hf]

/-- `marginalPredictiveTransition` vanishes when transitioning from $\boldsymbol{x} \in
\mathcal{X}_t$ outside $\mathcal{X}_{t+1}$. -/
theorem marginalPredictiveTransition_eq_zero_of_not_mem (q : ArmCounts → ℝ)
    {t : ℕ} {x xNext : ArmCounts} (hx : x ∈ stateSpaceAt t)
    (hxNext : xNext ∉ stateSpaceAt (t + 1)) (δ : ℝ) :
    marginalPredictiveTransition q xNext x δ = 0 := by
  have hsC : xNext ≠ x + deltaSuccess .C :=
    fun h ↦ hxNext (h ▸ add_deltaSuccess_mem_stateSpaceAt hx .C)
  have hfC : xNext ≠ x + deltaFailure .C :=
    fun h ↦ hxNext (h ▸ add_deltaFailure_mem_stateSpaceAt hx .C)
  have hsD : xNext ≠ x + deltaSuccess .D :=
    fun h ↦ hxNext (h ▸ add_deltaSuccess_mem_stateSpaceAt hx .D)
  have hfD : xNext ≠ x + deltaFailure .D :=
    fun h ↦ hxNext (h ▸ add_deltaFailure_mem_stateSpaceAt hx .D)
  simp only [marginalPredictiveTransition_def, hsC, hfC, hsD, hfD, ↓reduceIte, ite_self]

/-- `marginalPredictiveTransition` preserves convex/affine combinations in the action $\delta$. -/
theorem marginalPredictiveTransition_convex_combo (q : ArmCounts → ℝ)
    (xNext x : ArmCounts) (α δ₁ δ₂ : ℝ) :
    marginalPredictiveTransition q xNext x (α * δ₁ + (1 - α) * δ₂) =
      α * marginalPredictiveTransition q xNext x δ₁ +
        (1 - α) * marginalPredictiveTransition q xNext x δ₂ := by
  simp only [marginalPredictiveTransition_def]
  split_ifs <;> ring

private lemma four_increments_distinct (x : ArmCounts) :
    (x + deltaSuccess .C ≠ x + deltaFailure .C) ∧
    (x + deltaSuccess .C ≠ x + deltaSuccess .D) ∧
    (x + deltaSuccess .C ≠ x + deltaFailure .D) ∧
    (x + deltaFailure .C ≠ x + deltaSuccess .D) ∧
    (x + deltaFailure .C ≠ x + deltaFailure .D) ∧
    (x + deltaSuccess .D ≠ x + deltaFailure .D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [ArmCounts.ext_iff] at h

/-- Under `IsMarginalLikelihood n q`, `marginalPredictiveTransition` is nonnegative for any
non-terminal state $\boldsymbol{x} \in \mathcal{X}_{<n}$ and $\delta \in [0, 1]$. -/
theorem marginalPredictiveTransition_nonneg {n : ℕ} {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {x : ArmCounts} (hx : x ∈ nonTerminalStateSpace n)
    (xNext : ArmCounts) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ marginalPredictiveTransition q xNext x δ := by
  rw [isMarginalLikelihood_def] at hq
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, hlt⟩
  have hmemSC : x + deltaSuccess .C ∈ stateSpace n := by
    rw [mem_stateSpace]; simp; omega
  have hmemFC : x + deltaFailure .C ∈ stateSpace n := by
    rw [mem_stateSpace]; simp; omega
  have hmemSD : x + deltaSuccess .D ∈ stateSpace n := by
    rw [mem_stateSpace]; simp; omega
  have hmemFD : x + deltaFailure .D ∈ stateSpace n := by
    rw [mem_stateSpace]; simp; omega
  rw [marginalPredictiveTransition_def]
  by_cases hqpos : 0 < q x
  · simp only [hqpos, ↓reduceIte]
    split_ifs
    · exact mul_nonneg hδ.1 (div_nonneg (hq.2.1 _ hmemSC) (le_of_lt hqpos))
    · exact mul_nonneg hδ.1 (div_nonneg (hq.2.1 _ hmemFC) (le_of_lt hqpos))
    · exact mul_nonneg (sub_nonneg.mpr hδ.2) (div_nonneg (hq.2.1 _ hmemSD) (le_of_lt hqpos))
    · exact mul_nonneg (sub_nonneg.mpr hδ.2) (div_nonneg (hq.2.1 _ hmemFD) (le_of_lt hqpos))
    · exact le_rfl
  · simp only [hqpos, ↓reduceIte]
    split_ifs
    · exact hδ.1
    · exact sub_nonneg.mpr hδ.2
    · exact le_rfl

/-- One-step expectation under `marginalPredictiveTransition` for a state $\boldsymbol{x} \in
\mathcal{X}_t$. -/
theorem sum_marginalPredictiveTransition_mul {t : ℕ} (q : ArmCounts → ℝ)
    {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (δ : ℝ) (f : ArmCounts → ℝ) :
    ∑ xNext ∈ stateSpaceAt (t + 1), marginalPredictiveTransition q xNext x δ * f xNext =
      if 0 < q x then
        δ * (q (x + deltaSuccess .C) / q x) * f (x + deltaSuccess .C) +
        δ * (q (x + deltaFailure .C) / q x) * f (x + deltaFailure .C) +
        (1 - δ) * (q (x + deltaSuccess .D) / q x) * f (x + deltaSuccess .D) +
        (1 - δ) * (q (x + deltaFailure .D) / q x) * f (x + deltaFailure .D)
      else
        δ * f (x + deltaFailure .C) + (1 - δ) * f (x + deltaFailure .D) := by
  by_cases hqpos : 0 < q x
  · simp only [hqpos, ↓reduceIte]
    have hsplit : ∀ xNext ∈ stateSpaceAt (t + 1),
        marginalPredictiveTransition q xNext x δ * f xNext =
          (if xNext = x + deltaSuccess .C then
            δ * (q (x + deltaSuccess .C) / q x) * f xNext else 0) +
          (if xNext = x + deltaFailure .C then
            δ * (q (x + deltaFailure .C) / q x) * f xNext else 0) +
          (if xNext = x + deltaSuccess .D then
            (1 - δ) * (q (x + deltaSuccess .D) / q x) * f xNext else 0) +
          (if xNext = x + deltaFailure .D then
            (1 - δ) * (q (x + deltaFailure .D) / q x) * f xNext else 0) := by
      intro xNext _
      rw [marginalPredictiveTransition_def]
      simp only [hqpos, ↓reduceIte]
      by_cases c1 : xNext = x + deltaSuccess .C
      · subst c1
        rcases four_increments_distinct x with ⟨h12, h13, h14, _, _, _⟩
        simp only [↓reduceIte, h12, h13, h14, add_zero]
      · by_cases c2 : xNext = x + deltaFailure .C
        · subst c2
          rcases four_increments_distinct x with ⟨_, _, _, h23, h24, _⟩
          simp only [c1, ↓reduceIte, h23, h24, zero_add, add_zero]
        · by_cases c3 : xNext = x + deltaSuccess .D
          · subst c3
            rcases four_increments_distinct x with ⟨_, _, _, _, _, h34⟩
            simp only [c1, c2, ↓reduceIte, h34, zero_add, add_zero]
          · by_cases c4 : xNext = x + deltaFailure .D
            · subst c4
              simp only [c1, c2, c3, ↓reduceIte, zero_add]
            · simp only [c1, c2, c3, c4, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
      add_deltaSuccess_mem_stateSpaceAt hx .C, add_deltaFailure_mem_stateSpaceAt hx .C,
      add_deltaSuccess_mem_stateSpaceAt hx .D, add_deltaFailure_mem_stateSpaceAt hx .D, ↓reduceIte]
  · simp only [hqpos, ↓reduceIte]
    have hsplit : ∀ xNext ∈ stateSpaceAt (t + 1),
        marginalPredictiveTransition q xNext x δ * f xNext =
          (if xNext = x + deltaFailure .C then δ * f xNext else 0) +
          (if xNext = x + deltaFailure .D then (1 - δ) * f xNext else 0) := by
      intro xNext _
      rw [marginalPredictiveTransition_def]
      simp only [hqpos, ↓reduceIte]
      by_cases c2 : xNext = x + deltaFailure .C
      · subst c2
        rcases four_increments_distinct x with ⟨_, _, _, _, h24, _⟩
        simp only [↓reduceIte, h24, add_zero]
      · by_cases c4 : xNext = x + deltaFailure .D
        · subst c4
          simp only [c2, ↓reduceIte, zero_add]
        · simp only [c2, c4, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
      add_deltaFailure_mem_stateSpaceAt hx .C, add_deltaFailure_mem_stateSpaceAt hx .D, ↓reduceIte]

/-- Under `IsMarginalLikelihood n q`, `marginalPredictiveTransition` sums to $1$ over
$\mathcal{X}_{t+1}$ for every $\boldsymbol{x} \in \mathcal{X}_t$ with $t < n$. -/
theorem sum_marginalPredictiveTransition_eq_one {n t : ℕ} {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) (ht : t < n) {x : ArmCounts} (hx : x ∈ stateSpaceAt t)
    (δ : ℝ) :
    ∑ xNext ∈ stateSpaceAt (t + 1), marginalPredictiveTransition q xNext x δ = 1 := by
  have h := sum_marginalPredictiveTransition_mul q hx δ (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h]
  rw [isMarginalLikelihood_def] at hq
  have hxnt : x ∈ nonTerminalStateSpace n := by
    rw [mem_nonTerminalStateSpace]
    rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by omega⟩
  have hC := hq.2.2 x hxnt .C
  have hD := hq.2.2 x hxnt .D
  split_ifs with hqpos
  · have hne : q x ≠ 0 := ne_of_gt hqpos
    calc δ * (q (x + deltaSuccess .C) / q x) + δ * (q (x + deltaFailure .C) / q x) +
          (1 - δ) * (q (x + deltaSuccess .D) / q x) +
          (1 - δ) * (q (x + deltaFailure .D) / q x)
        = δ * ((q (x + deltaSuccess .C) + q (x + deltaFailure .C)) / q x) +
            (1 - δ) * ((q (x + deltaSuccess .D) + q (x + deltaFailure .D)) / q x) := by ring
      _ = δ * (q x / q x) + (1 - δ) * (q x / q x) := by rw [hC, hD]
      _ = 1 := by rw [div_self hne]; ring
  · ring

/-- Pointwise Bayes cancellation law: for any `IsMarginalLikelihood n q` and non-terminal state
$\boldsymbol{x} \in \mathcal{X}_{<n}$, $q(\boldsymbol{x}) \cdot
\mathrm{marginalPredictiveTransition}(q, \boldsymbol{x}', \boldsymbol{x}, \delta)$ equals
$q(\boldsymbol{x}')$ times the policy transition indicator weight. -/
theorem mul_marginalPredictiveTransition_eq {n : ℕ} {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {x : ArmCounts} (hx : x ∈ nonTerminalStateSpace n)
    (xNext : ArmCounts) (δ : ℝ) :
    q x * marginalPredictiveTransition q xNext x δ =
      q xNext * ((if xNext = x + deltaSuccess .C ∨ xNext = x + deltaFailure .C then δ else 0) +
        (if xNext = x + deltaSuccess .D ∨ xNext = x + deltaFailure .D then 1 - δ else 0)) := by
  rw [isMarginalLikelihood_def] at hq
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, hlt⟩
  have hmem : x ∈ stateSpace n := by rw [mem_stateSpace]; exact ⟨hsC, hsD, by omega⟩
  have hmemSC : x + deltaSuccess .C ∈ stateSpace n := by rw [mem_stateSpace]; simp; omega
  have hmemFC : x + deltaFailure .C ∈ stateSpace n := by rw [mem_stateSpace]; simp; omega
  have hmemSD : x + deltaSuccess .D ∈ stateSpace n := by rw [mem_stateSpace]; simp; omega
  have hmemFD : x + deltaFailure .D ∈ stateSpace n := by rw [mem_stateSpace]; simp; omega
  rw [marginalPredictiveTransition_def]
  by_cases hqpos : 0 < q x
  · have hne : q x ≠ 0 := ne_of_gt hqpos
    simp only [hqpos, ↓reduceIte]
    by_cases c1 : xNext = x + deltaSuccess .C
    · subst c1
      rcases four_increments_distinct x with ⟨_, h13, h14, _, _, _⟩
      simp only [true_or, ↓reduceIte, h13, h14, or_self, add_zero]
      field_simp
    · by_cases c2 : xNext = x + deltaFailure .C
      · subst c2
        rcases four_increments_distinct x with ⟨_, _, _, h23, h24, _⟩
        simp only [c1, or_true, ↓reduceIte, h23, h24, or_self, add_zero]
        field_simp
      · by_cases c3 : xNext = x + deltaSuccess .D
        · subst c3
          simp only [c1, c2, or_self, true_or, ↓reduceIte, zero_add]
          field_simp
        · by_cases c4 : xNext = x + deltaFailure .D
          · subst c4
            simp only [c1, c2, c3, or_self, or_true, ↓reduceIte, zero_add]
            field_simp
          · simp only [c1, c2, c3, c4, or_self, ↓reduceIte, mul_zero, add_zero]
  · have hq0 : q x = 0 := le_antisymm (le_of_not_gt hqpos) (hq.2.1 x hmem)
    have hC := hq.2.2 x hx .C
    have hD := hq.2.2 x hx .D
    have hqSC : q (x + deltaSuccess .C) = 0 := by
      linarith [hq.2.1 _ hmemSC, hq.2.1 _ hmemFC]
    have hqFC : q (x + deltaFailure .C) = 0 := by
      linarith [hq.2.1 _ hmemSC, hq.2.1 _ hmemFC]
    have hqSD : q (x + deltaSuccess .D) = 0 := by
      linarith [hq.2.1 _ hmemSD, hq.2.1 _ hmemFD]
    have hqFD : q (x + deltaFailure .D) = 0 := by
      linarith [hq.2.1 _ hmemSD, hq.2.1 _ hmemFD]
    rw [hq0, zero_mul]
    by_cases c1 : xNext = x + deltaSuccess .C
    · subst c1; rw [hqSC, zero_mul]
    · by_cases c2 : xNext = x + deltaFailure .C
      · subst c2; rw [hqFC, zero_mul]
      · by_cases c3 : xNext = x + deltaSuccess .D
        · subst c3; rw [hqSD, zero_mul]
        · by_cases c4 : xNext = x + deltaFailure .D
          · subst c4; rw [hqFD, zero_mul]
          · simp only [c1, c2, c3, c4, or_self, ↓reduceIte, add_zero, mul_zero]

/-- One-step forward occupancy conservation under `marginalPredictiveTransition`: for any
`IsMarginalLikelihood n q`, Markov policy $\pi$, and $t < n$,
$\sum_{\boldsymbol{x} \in \mathcal{X}_t} g_t^\pi(\boldsymbol{x}) q(\boldsymbol{x})
\mathrm{marginalPredictiveTransition}(q, \boldsymbol{x}', \boldsymbol{x}, \pi(\boldsymbol{x})) =
g_{t+1}^\pi(\boldsymbol{x}') q(\boldsymbol{x}')$. -/
theorem sum_pathWeight_mul_marginalPredictiveTransition {n t : ℕ} {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) (ht : t < n) (π : MarkovPolicy) (xNext : ArmCounts) :
    ∑ x ∈ stateSpaceAt t,
      (pathWeight π t x * q x) * marginalPredictiveTransition q xNext x (π x) =
    pathWeight π (t + 1) xNext * q xNext := by
  rw [pathWeight_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  have hxnt : x ∈ nonTerminalStateSpace n := by
    rw [mem_nonTerminalStateSpace]
    rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by omega⟩
  rw [mul_assoc, mul_marginalPredictiveTransition_eq hq hxnt xNext (π x), sum_arm]
  simp only [actionAllocationProb_C, actionAllocationProb_D]
  split_ifs <;> ring

end Papers.arxiv_2401_15694
