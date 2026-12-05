/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Tikko, "Introduction: Swarm-based
   gradient descent for non convex optimization", arXiv:2404.00005,
   https://arxiv.org/abs/2404.00005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Swarm-Based Gradient Descent (SBGD): States, Communication, and Backtracking

Core definitions, continuous-time communication dynamics, and simplex-invariance properties of the
discrete-time swarm-based gradient descent (`SBGD_{p,q}`) algorithm on real inner product spaces.

## Main declarations

* `Swarm`: positions and masses of a finite swarm of agents.
* `IsSimplexMass`, `maxMass`, `relMass`, `stepModulation`: probability-simplex invariant for agent
  masses, maximum mass `m_+`, relative mass `m̃_i = m_i / m_+`, and step-size modulation
  `ψ_q(m̃) = m̃ ^ q`.
* `IsArmijoStep`, `backtrackStepCount`, `backtrackingStepSize`, `defaultInitStep`:
  Armijo backtracking line search condition and step-size selection.
* `activeAgents`, `fMin`, `fMax`, `relHeight`, `commKernel`: active agent set (`m_i > 0`),
  extreme objective values, relative height `η_i = (F(x_i) - F_min) / (F_max - F_min)`, and
  communication kernel `φ_p(η) = η ^ p`.
* `IsContinuousSwarmTrajectory`, `hasDerivAt_sum_continuousMass_eq_zero`: continuous-time SBGD ODE
  system and total-mass conservation.
* `massUpdate`, `positionUpdate`, `sbgdStep`, `sbgdRun`: one-step discrete SBGD mass
  redistribution and position update, mass conservation, simplex invariance, and worst-agent
  annihilation.

## Source correspondence

From `Thesis.tex` (`arXiv:2404.00005`), Sections 2 and 4:

* Section 2.1–2.2 (`The agents`, `The step size protocol`): `Swarm`, `IsSimplexMass`,
  `uniformMass`, `maxMass`, `relMass`.
* Section 2.3 (Backtracking, Eqs. (2.1)–(2.2)) and Algorithm 4.1: `IsArmijoStep`,
  `stepModulation`, `defaultInitStep`, `backtrackStepCount`, `backtrackingStepSize`.
* Section 2.4–2.5 (Relative heights Eq. (2.3), discrete SBGD update Eq. (2.4)) and Algorithm 4.2:
  `activeAgents`, `fMin`, `fMax`, `relHeight`, `commKernel`, `IsContinuousSwarmTrajectory`,
  `hasDerivAt_sum_continuousMass_eq_zero`, `massUpdate`, `positionUpdate`, `sbgdStep`, `sbgdRun`,
  `sum_massUpdate`, `isSimplexMass_massUpdate`, `massUpdate_max_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00005

open Finset

section SwarmDefinitions

variable {E : Type*} {ι : Type*}

/-- State of an SBGD swarm indexed by `ι` in an ambient space `E`, recording each agent's
position `pos i : E` and mass `mass i : ℝ`. -/
@[ext]
structure Swarm (E : Type*) (ι : Type*) where
  /-- Current position `x_i` of agent `i`. -/
  pos : ι → E
  /-- Current mass `m_i` of agent `i`. -/
  mass : ι → ℝ

/-- Uniform initial mass distribution `m_i^0 = 1 / J` across `J = Fintype.card ι` agents. -/
def uniformMass (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ ↦ 1 / (Fintype.card ι : ℝ)

/-- Evaluation lemma for `uniformMass`. -/
@[simp]
theorem uniformMass_apply [Fintype ι] (i : ι) :
    uniformMass ι i = 1 / (Fintype.card ι : ℝ) := by
  unfold uniformMass
  rfl

/-- Initial swarm state with positions `x₀` and uniform masses `1 / J`. -/
def Swarm.init [Fintype ι] (x₀ : ι → E) : Swarm E ι :=
  ⟨x₀, uniformMass ι⟩

/-- Position component of `Swarm.init`. -/
@[simp]
theorem Swarm.init_pos [Fintype ι] (x₀ : ι → E) :
    (Swarm.init x₀).pos = x₀ := by
  unfold Swarm.init
  rfl

/-- Mass component of `Swarm.init`. -/
@[simp]
theorem Swarm.init_mass [Fintype ι] (x₀ : ι → E) :
    (Swarm.init x₀).mass = uniformMass ι := by
  unfold Swarm.init
  rfl

/-- Probability-simplex condition `∀ i, 0 ≤ m i` and `∑ i, m i = 1` for swarm masses. -/
def IsSimplexMass [Fintype ι] (m : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ m i) ∧ ∑ i : ι, m i = 1

/-- Defining equality for `IsSimplexMass`. -/
theorem isSimplexMass_def [Fintype ι] (m : ι → ℝ) :
    IsSimplexMass m = ((∀ i : ι, 0 ≤ m i) ∧ ∑ i : ι, m i = 1) := by
  unfold IsSimplexMass
  rfl

/-- Unfolding characterization of `IsSimplexMass`. -/
@[simp, grind =]
theorem isSimplexMass_iff [Fintype ι] {m : ι → ℝ} :
    IsSimplexMass m ↔ (∀ i : ι, 0 ≤ m i) ∧ ∑ i : ι, m i = 1 := by
  unfold IsSimplexMass
  rfl

/-- Uniform masses over a nonempty finite index type satisfy `IsSimplexMass`. -/
theorem isSimplexMass_uniformMass [Fintype ι] [Nonempty ι] : IsSimplexMass (uniformMass ι) := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ ↦ div_nonneg zero_le_one hpos.le, ?_⟩
  simp [uniformMass, hpos.ne']

end SwarmDefinitions

section MassAndStepSize

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum mass `m_+ := max_{i ∈ J} m_i` across the swarm. -/
def maxMass (m : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty m

/-- Defining formula for `maxMass`. -/
theorem maxMass_def (m : ι → ℝ) :
    maxMass m = Finset.univ.sup' Finset.univ_nonempty m := by
  unfold maxMass
  rfl

/-- Every agent's mass is bounded above by `maxMass m`. -/
theorem le_maxMass (m : ι → ℝ) (i : ι) : m i ≤ maxMass m :=
  Finset.le_sup' m (Finset.mem_univ i)

/-- Some agent attains `maxMass m`. -/
theorem exists_eq_maxMass (m : ι → ℝ) : ∃ j : ι, m j = maxMass m := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
  exact ⟨j, hj.symm⟩

/-- On the probability simplex, `maxMass m` is strictly positive. -/
theorem maxMass_pos_of_isSimplexMass {m : ι → ℝ} (hm : IsSimplexMass m) : 0 < maxMass m := by
  have hsum : ∑ _i : ι, m _i ≤ ∑ _i : ι, maxMass m :=
    Finset.sum_le_sum fun i _ ↦ le_maxMass m i
  rw [hm.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  nlinarith

/-- On the probability simplex, `maxMass m ≤ 1`. -/
theorem maxMass_le_one_of_isSimplexMass {m : ι → ℝ} (hm : IsSimplexMass m) : maxMass m ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_eq_maxMass m
  rw [← hj, ← hm.2]
  exact Finset.single_le_sum (fun i _ ↦ hm.1 i) (Finset.mem_univ j)

/-- Canonical index `j_n = argmax_{i ∈ J} m_i` achieving maximum mass across the swarm. -/
def chosenMaxMassIdx (m : ι → ℝ) : ι :=
  (exists_eq_maxMass m).choose

/-- `chosenMaxMassIdx m` attains `maxMass m`. -/
theorem chosenMaxMassIdx_eq_maxMass (m : ι → ℝ) : m (chosenMaxMassIdx m) = maxMass m :=
  (exists_eq_maxMass m).choose_spec

/-- On the probability simplex, `chosenMaxMassIdx m` has strictly positive mass. -/
theorem chosenMaxMassIdx_mass_pos {m : ι → ℝ} (hm : IsSimplexMass m) :
    0 < m (chosenMaxMassIdx m) := by
  rw [chosenMaxMassIdx_eq_maxMass m]
  exact maxMass_pos_of_isSimplexMass hm

/-- Relative mass `m̃_i := m_i / m_+` of agent `i`. -/
def relMass (m : ι → ℝ) (i : ι) : ℝ :=
  m i / maxMass m

/-- Defining formula for `relMass`. -/
theorem relMass_def (m : ι → ℝ) (i : ι) :
    relMass m i = m i / maxMass m := by
  unfold relMass
  rfl

/-- Relative masses on the probability simplex are nonnegative. -/
theorem relMass_nonneg {m : ι → ℝ} (hm : IsSimplexMass m) (i : ι) : 0 ≤ relMass m i :=
  div_nonneg (hm.1 i) (maxMass_pos_of_isSimplexMass hm).le

/-- Relative masses on the probability simplex are bounded above by `1`. -/
theorem relMass_le_one {m : ι → ℝ} (hm : IsSimplexMass m) (i : ι) : relMass m i ≤ 1 :=
  (div_le_one (maxMass_pos_of_isSimplexMass hm)).2 (le_maxMass m i)

/-- An agent attaining `maxMass m` has relative mass `1`. -/
theorem relMass_eq_one_of_eq_maxMass {m : ι → ℝ} (hm : IsSimplexMass m) {i : ι}
    (hi : m i = maxMass m) : relMass m i = 1 := by
  simp [relMass, hi, (maxMass_pos_of_isSimplexMass hm).ne']

/-- Relative mass is strictly positive if and only if raw mass is strictly positive. -/
theorem relMass_pos_iff {m : ι → ℝ} (hm : IsSimplexMass m) (i : ι) :
    0 < relMass m i ↔ 0 < m i :=
  div_pos_iff_of_pos_right (maxMass_pos_of_isSimplexMass hm)

end MassAndStepSize

section StepModulationAndArmijo

/-- Step-size modulation function `ψ_q(m̃) := m̃ ^ q` for `q > 0`. -/
def stepModulation (q mTilde : ℝ) : ℝ :=
  mTilde ^ q

/-- Defining formula for `stepModulation`. -/
theorem stepModulation_def (q mTilde : ℝ) :
    stepModulation q mTilde = mTilde ^ q := by
  unfold stepModulation
  rfl

/-- For default exponent `q = 1`, `ψ_1(m̃) = m̃`. -/
@[simp]
theorem stepModulation_one (mTilde : ℝ) : stepModulation 1 mTilde = mTilde :=
  Real.rpow_one mTilde

/-- At unit relative mass `m̃ = 1`, `ψ_q(1) = 1`. -/
@[simp]
theorem stepModulation_at_one (q : ℝ) : stepModulation q 1 = 1 :=
  Real.one_rpow q

/-- At zero relative mass and `q > 0`, `ψ_q(0) = 0`. -/
theorem stepModulation_at_zero {q : ℝ} (hq : 0 < q) : stepModulation q 0 = 0 :=
  Real.zero_rpow hq.ne'

/-- `stepModulation q mTilde ≥ 0` whenever `0 ≤ mTilde`. -/
theorem stepModulation_nonneg {q mTilde : ℝ} (hm : 0 ≤ mTilde) : 0 ≤ stepModulation q mTilde :=
  Real.rpow_nonneg hm q

/-- `stepModulation q mTilde ≤ 1` whenever `0 ≤ q` and `0 ≤ mTilde ≤ 1`. -/
theorem stepModulation_le_one {q mTilde : ℝ} (hq : 0 ≤ q) (hm0 : 0 ≤ mTilde) (hm1 : mTilde ≤ 1) :
    stepModulation q mTilde ≤ 1 :=
  Real.rpow_le_one hm0 hm1 hq

/-- `stepModulation q mTilde > 0` whenever `0 < mTilde`. -/
theorem stepModulation_pos {q mTilde : ℝ} (hm : 0 < mTilde) : 0 < stepModulation q mTilde :=
  Real.rpow_pos_of_pos hm q

/-- Default initial step size `h₀ = (2 / L) * (1 - lam * ψ_q(m̃))` used in backtracking line
search. -/
def defaultInitStep (L lam q mTilde : ℝ) : ℝ :=
  (2 / L) * (1 - lam * stepModulation q mTilde)

/-- Defining formula for `defaultInitStep`. -/
theorem defaultInitStep_def (L lam q mTilde : ℝ) :
    defaultInitStep L lam q mTilde = (2 / L) * (1 - lam * stepModulation q mTilde) := by
  unfold defaultInitStep
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Armijo sufficient-decrease condition `F(x - h • g x) ≤ F x - c * h * ‖g x‖ ^ 2`. -/
def IsArmijoStep (F : E → ℝ) (g : E → E) (c : ℝ) (x : E) (h : ℝ) : Prop :=
  F (x - h • g x) ≤ F x - c * h * ‖g x‖ ^ 2

/-- Defining equality for `IsArmijoStep`. -/
theorem isArmijoStep_def (F : E → ℝ) (g : E → E) (c : ℝ) (x : E) (h : ℝ) :
    IsArmijoStep F g c x h = (F (x - h • g x) ≤ F x - c * h * ‖g x‖ ^ 2) := by
  unfold IsArmijoStep
  rfl

/-- Unfolding characterization for `IsArmijoStep`. -/
@[simp, grind =]
theorem isArmijoStep_iff {F : E → ℝ} {g : E → E} {c : ℝ} {x : E} {h : ℝ} :
    IsArmijoStep F g c x h ↔ F (x - h • g x) ≤ F x - c * h * ‖g x‖ ^ 2 := by
  unfold IsArmijoStep
  rfl

/-- Number of shrinkage steps `k : ℕ` performed by backtracking line search starting from `h₀`
with contraction factor `γ` and Armijo parameter `c`. -/
def backtrackStepCount (F : E → ℝ) (g : E → E) (h₀ γ c : ℝ) (x : E) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, IsArmijoStep F g c x (h₀ * γ ^ k) then Nat.find h else 0

/-- Step size `h₀ * γ ^ k` returned by Armijo backtracking line search. -/
def backtrackingStepSize (F : E → ℝ) (g : E → E) (h₀ γ c : ℝ) (x : E) : ℝ :=
  h₀ * γ ^ backtrackStepCount F g h₀ γ c x

/-- Defining formula for `backtrackingStepSize`. -/
theorem backtrackingStepSize_def (F : E → ℝ) (g : E → E) (h₀ γ c : ℝ) (x : E) :
    backtrackingStepSize F g h₀ γ c x = h₀ * γ ^ backtrackStepCount F g h₀ γ c x := by
  unfold backtrackingStepSize
  rfl

/-- `backtrackingStepSize` is strictly positive whenever `0 < h₀` and `0 < γ`. -/
theorem backtrackingStepSize_pos (F : E → ℝ) (g : E → E) {h₀ γ : ℝ} (hh₀ : 0 < h₀) (hγ : 0 < γ)
    (c : ℝ) (x : E) : 0 < backtrackingStepSize F g h₀ γ c x :=
  mul_pos hh₀ (pow_pos hγ _)

/-- `backtrackingStepSize` never exceeds `h₀` when `0 ≤ h₀` and `0 ≤ γ ≤ 1`. -/
theorem backtrackingStepSize_le (F : E → ℝ) (g : E → E) {h₀ γ : ℝ} (hh₀ : 0 ≤ h₀) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (c : ℝ) (x : E) : backtrackingStepSize F g h₀ γ c x ≤ h₀ :=
  mul_le_of_le_one_right hh₀ (pow_le_one₀ hγ0 hγ1)

/-- When at least one shrinking iterate satisfies Armijo descent, `backtrackingStepSize`
satisfies `IsArmijoStep`. -/
theorem backtrackingStepSize_isArmijoStep {F : E → ℝ} {g : E → E} {h₀ γ c : ℝ} {x : E}
    (hex : ∃ k : ℕ, IsArmijoStep F g c x (h₀ * γ ^ k)) :
    IsArmijoStep F g c x (backtrackingStepSize F g h₀ γ c x) := by
  classical
  unfold backtrackingStepSize backtrackStepCount
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- If backtracking performs at least one shrink (`0 < backtrackStepCount`), the immediately
preceding step size `backtrackingStepSize / γ` violated the Armijo descent condition. -/
theorem backtrackingStepSize_prev_not_armijo {F : E → ℝ} {g : E → E} {h₀ γ c : ℝ} {x : E}
    (hγ : γ ≠ 0) (hk : 0 < backtrackStepCount F g h₀ γ c x) :
    ¬ IsArmijoStep F g c x (backtrackingStepSize F g h₀ γ c x / γ) := by
  classical
  have hex : ∃ k : ℕ, IsArmijoStep F g c x (h₀ * γ ^ k) := by
    by_contra hno
    have hzero : backtrackStepCount F g h₀ γ c x = 0 := by
      unfold backtrackStepCount
      exact dite_eq_right hno
    omega
  have hcount : backtrackStepCount F g h₀ γ c x = Nat.find hex := by
    unfold backtrackStepCount
    exact dite_eq_left hex
  have hk_pos : 0 < Nat.find hex := hcount ▸ hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hstep : backtrackingStepSize F g h₀ γ c x / γ = h₀ * γ ^ m := by
    unfold backtrackingStepSize
    rw [hcount, hm, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hγ]
  rw [hstep]
  exact Nat.find_min hex (hm ▸ Nat.lt_succ_self m)

end StepModulationAndArmijo

section CommunicationAndDynamics

variable {E : Type*} {ι : Type*} [Fintype ι]

/-- Active agents with strictly positive mass `0 < m i`. -/
def activeAgents (m : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i ↦ 0 < m i)

/-- Membership characterization for `activeAgents`. -/
@[simp, grind =]
theorem mem_activeAgents {m : ι → ℝ} {i : ι} : i ∈ activeAgents m ↔ 0 < m i := by
  simp [activeAgents]

/-- Any valid mass vector over a nonempty index type has at least one active agent. -/
theorem activeAgents_nonempty_of_isSimplexMass [Nonempty ι] {m : ι → ℝ} (hm : IsSimplexMass m) :
    (activeAgents m).Nonempty := by
  obtain ⟨j, hj⟩ := exists_eq_maxMass m
  refine ⟨j, mem_activeAgents.2 ?_⟩
  rw [hj]
  exact maxMass_pos_of_isSimplexMass hm

/-- Minimum objective value `F_min := min_{i active} F(x_i)` among active agents. -/
def fMin (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty) : ℝ :=
  (activeAgents m).inf' hne (fun i ↦ F (x i))

/-- Maximum objective value `F_max := max_{i active} F(x_i)` among active agents. -/
def fMax (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty) : ℝ :=
  (activeAgents m).sup' hne (fun i ↦ F (x i))

/-- Every active agent has objective value at least `fMin`. -/
theorem fMin_le_apply (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty)
    {i : ι} (hi : 0 < m i) : fMin F x m hne ≤ F (x i) :=
  Finset.inf'_le (fun j ↦ F (x j)) (mem_activeAgents.2 hi)

/-- Every active agent has objective value at most `fMax`. -/
theorem apply_le_fMax (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty)
    {i : ι} (hi : 0 < m i) : F (x i) ≤ fMax F x m hne :=
  Finset.le_sup' (fun j ↦ F (x j)) (mem_activeAgents.2 hi)

/-- `fMin ≤ fMax` on any nonempty active set. -/
theorem fMin_le_fMax (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty) :
    fMin F x m hne ≤ fMax F x m hne := by
  have ⟨i, hi⟩ := hne
  exact (fMin_le_apply F x m hne (mem_activeAgents.1 hi)).trans
    (apply_le_fMax F x m hne (mem_activeAgents.1 hi))

/-- Some active agent attains `fMin`. -/
theorem exists_active_eq_fMin (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) : ∃ i : ι, 0 < m i ∧ F (x i) = fMin F x m hne := by
  obtain ⟨i, hi, hval⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ F (x j))
  exact ⟨i, mem_activeAgents.1 hi, hval.symm⟩

/-- Some active agent attains `fMax`. -/
theorem exists_active_eq_fMax (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) : ∃ i : ι, 0 < m i ∧ F (x i) = fMax F x m hne := by
  obtain ⟨i, hi, hval⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ F (x j))
  exact ⟨i, mem_activeAgents.1 hi, hval.symm⟩

/-- Relative height `η_i := (F(x_i) - F_min) / (F_max - F_min)` (and `0` when `F_max = F_min`). -/
def relHeight (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty) (i : ι) : ℝ :=
  if fMax F x m hne = fMin F x m hne then 0
  else (F (x i) - fMin F x m hne) / (fMax F x m hne - fMin F x m hne)

/-- Defining formula for `relHeight`. -/
theorem relHeight_def (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty)
    (i : ι) :
    relHeight F x m hne i =
      if fMax F x m hne = fMin F x m hne then 0
      else (F (x i) - fMin F x m hne) / (fMax F x m hne - fMin F x m hne) := by
  unfold relHeight
  rfl

/-- Relative height is nonnegative for every active agent. -/
theorem relHeight_nonneg (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty)
    {i : ι} (hi : 0 < m i) : 0 ≤ relHeight F x m hne i := by
  unfold relHeight
  split_ifs with heq
  · exact le_rfl
  · have hlt : fMin F x m hne < fMax F x m hne :=
      lt_of_le_of_ne (fMin_le_fMax F x m hne) (Ne.symm heq)
    exact div_nonneg (sub_nonneg.2 (fMin_le_apply F x m hne hi)) (sub_pos.2 hlt).le

/-- Relative height is at most `1` for every active agent. -/
theorem relHeight_le_one (F : E → ℝ) (x : ι → E) (m : ι → ℝ) (hne : (activeAgents m).Nonempty)
    {i : ι} (hi : 0 < m i) : relHeight F x m hne i ≤ 1 := by
  unfold relHeight
  split_ifs with heq
  · exact zero_le_one
  · have hlt : fMin F x m hne < fMax F x m hne :=
      lt_of_le_of_ne (fMin_le_fMax F x m hne) (Ne.symm heq)
    rw [div_le_one (sub_pos.2 hlt)]
    exact sub_le_sub_right (apply_le_fMax F x m hne hi) _

/-- Any agent at minimum height `fMin` has `relHeight = 0`. -/
theorem relHeight_eq_zero_of_eq_fMin (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) {i : ι} (hi : F (x i) = fMin F x m hne) :
    relHeight F x m hne i = 0 := by
  simp [relHeight, hi]

/-- When `fMin < fMax`, any agent at maximum height `fMax` has `relHeight = 1`. -/
theorem relHeight_eq_one_of_eq_fMax (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (hlt : fMin F x m hne < fMax F x m hne) {i : ι}
    (hi : F (x i) = fMax F x m hne) : relHeight F x m hne i = 1 := by
  unfold relHeight
  rw [ite_eq_right hlt.ne', hi, div_self (sub_ne_zero.2 hlt.ne')]

/-- Communication kernel `φ_p(η) := η ^ p` governing mass transfer from higher agents to the
best-positioned agent. -/
def commKernel (p η : ℝ) : ℝ :=
  η ^ p

/-- Defining formula for `commKernel`. -/
theorem commKernel_def (p η : ℝ) :
    commKernel p η = η ^ p := by
  unfold commKernel
  rfl

/-- For default exponent `p = 1`, `φ_1(η) = η`. -/
@[simp]
theorem commKernel_one (η : ℝ) : commKernel 1 η = η :=
  Real.rpow_one η

/-- At `η = 1`, `φ_p(1) = 1`. -/
@[simp]
theorem commKernel_at_one (p : ℝ) : commKernel p 1 = 1 :=
  Real.one_rpow p

/-- At `η = 0` with `p > 0`, `φ_p(0) = 0`. -/
theorem commKernel_at_zero {p : ℝ} (hp : 0 < p) : commKernel p 0 = 0 :=
  Real.zero_rpow hp.ne'

/-- `commKernel p η ≥ 0` whenever `0 ≤ η`. -/
theorem commKernel_nonneg {p η : ℝ} (hη : 0 ≤ η) : 0 ≤ commKernel p η :=
  Real.rpow_nonneg hη p

/-- `commKernel p η ≤ 1` whenever `0 ≤ p` and `0 ≤ η ≤ 1`. -/
theorem commKernel_le_one {p η : ℝ} (hp : 0 ≤ p) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    commKernel p η ≤ 1 :=
  Real.rpow_le_one hη0 hη1 hp

section ContinuousTime

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous-time SBGD ODE dynamics (Sections 2.2 and 2.4): positions evolve via
`dx_i/dt = -h_i(t) • g(x_i(t))`, non-minimizer masses decay at rate `-φ_p(η_i(t)) m_i(t)`,
and the minimizer mass satisfies `m_{i*}(t) = 1 - ∑_{j ≠ i*} m_j(t)`. -/
def IsContinuousSwarmTrajectory [DecidableEq ι] (F : E → ℝ) (g : E → E) (p : ℝ)
    (x : ℝ → ι → E) (m : ℝ → ι → ℝ) (h : ℝ → ι → ℝ) (iStar : ℝ → ι) : Prop :=
  ∀ t : ℝ, ∀ hne : (activeAgents (m t)).Nonempty,
    (∀ i : ι, HasDerivAt (fun s ↦ x s i) (-(h t i) • g (x t i)) t) ∧
    (∀ i : ι, i ≠ iStar t →
      HasDerivAt (fun s ↦ m s i) (-commKernel p (relHeight F (x t) (m t) hne i) * m t i) t) ∧
    (∀ s : ℝ, m s (iStar t) = 1 - ∑ j ∈ Finset.univ.erase (iStar t), m s j)

/-- In the continuous-time SBGD mass transition system, total swarm mass has zero time
derivative (`d/dt ∑_i m_i(t) = 0`). -/
theorem hasDerivAt_sum_continuousMass_eq_zero [DecidableEq ι] {F : E → ℝ} {g : E → E} {p : ℝ}
    {x : ℝ → ι → E} {m : ℝ → ι → ℝ} {h : ℝ → ι → ℝ} {iStar : ℝ → ι}
    (hsys : IsContinuousSwarmTrajectory F g p x m h iStar) (t : ℝ)
    (hne : (activeAgents (m t)).Nonempty) :
    HasDerivAt (fun s ↦ ∑ i : ι, m s i) 0 t := by
  obtain ⟨_, _, hcons⟩ := hsys t hne
  have heq : (fun s ↦ ∑ i : ι, m s i) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext s
    rw [← Finset.add_sum_erase Finset.univ (m s) (Finset.mem_univ (iStar t)), hcons s]
    ring
  rw [heq]
  exact hasDerivAt_const t (1 : ℝ)

end ContinuousTime

/-- One-step discrete SBGD mass redistribution: non-minimizer active agents shed
`φ_p(η_i) * m_i` mass to the active minimizer `iStar`. -/
def massUpdate [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (p : ℝ) (iStar : ι) : ι → ℝ :=
  fun i ↦
    if i = iStar then
      m iStar + ∑ j ∈ Finset.univ.erase iStar,
        if 0 < m j then commKernel p (relHeight F x m hne j) * m j else 0
    else if 0 < m i then
      m i - commKernel p (relHeight F x m hne i) * m i
    else 0

/-- Evaluation of `massUpdate` at the chosen minimizer `iStar`. -/
theorem massUpdate_self [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (p : ℝ) (iStar : ι) :
    massUpdate F x m hne p iStar iStar =
      m iStar + ∑ j ∈ Finset.univ.erase iStar,
        if 0 < m j then commKernel p (relHeight F x m hne j) * m j else 0 := by
  unfold massUpdate
  exact ite_eq_left rfl

/-- Evaluation of `massUpdate` at an active non-minimizer `i ≠ iStar`. -/
theorem massUpdate_ne_of_pos [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (p : ℝ) {iStar i : ι} (hne_idx : i ≠ iStar)
    (hpos : 0 < m i) :
    massUpdate F x m hne p iStar i = m i - commKernel p (relHeight F x m hne i) * m i := by
  unfold massUpdate
  rw [ite_eq_right hne_idx, ite_eq_left hpos]

/-- Evaluation of `massUpdate` at an inactive non-minimizer `i ≠ iStar` with `m i ≤ 0`. -/
theorem massUpdate_ne_of_nonpos [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (p : ℝ) {iStar i : ι} (hne_idx : i ≠ iStar)
    (hnonpos : m i ≤ 0) :
    massUpdate F x m hne p iStar i = 0 := by
  unfold massUpdate
  rw [ite_eq_right hne_idx, ite_eq_right (not_lt.2 hnonpos)]

/-- Total swarm mass is conserved by `massUpdate` whenever initial masses are nonnegative. -/
theorem sum_massUpdate [DecidableEq ι] (F : E → ℝ) (x : ι → E) {m : ι → ℝ} (hm : ∀ i : ι, 0 ≤ m i)
    (hne : (activeAgents m).Nonempty) (p : ℝ) (iStar : ι) :
    ∑ i : ι, massUpdate F x m hne p iStar i = ∑ i : ι, m i := by
  have hL := Finset.add_sum_erase Finset.univ (massUpdate F x m hne p iStar) (Finset.mem_univ iStar)
  have hR := Finset.add_sum_erase Finset.univ m (Finset.mem_univ iStar)
  rw [← hL, ← hR]
  have heq : ∑ j ∈ Finset.univ.erase iStar, massUpdate F x m hne p iStar j =
      ∑ j ∈ Finset.univ.erase iStar,
        (m j - if 0 < m j then commKernel p (relHeight F x m hne j) * m j else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ iStar := (Finset.mem_erase.1 hj).1
    unfold massUpdate
    rw [ite_eq_right hjne]
    split_ifs with hpos
    · rfl
    · have hzero : m j = 0 := le_antisymm (not_lt.1 hpos) (hm j)
      simp [hzero]
  rw [heq, Finset.sum_sub_distrib]
  simp only [massUpdate, ↓reduceIte]
  ring

/-- `massUpdate` preserves nonnegativity of masses when `0 < p` and `m ≥ 0`. -/
theorem massUpdate_nonneg [DecidableEq ι] (F : E → ℝ) (x : ι → E) {m : ι → ℝ}
    (hm : ∀ i : ι, 0 ≤ m i) (hne : (activeAgents m).Nonempty) {p : ℝ} (hp : 0 < p) (iStar : ι) :
    ∀ i : ι, 0 ≤ massUpdate F x m hne p iStar i := by
  intro i
  unfold massUpdate
  split_ifs with his hpos
  · refine add_nonneg (hm iStar) (Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs with hjpos
    · exact mul_nonneg (commKernel_nonneg (relHeight_nonneg F x m hne hjpos)) (hm j)
    · exact le_rfl
  · have hker : commKernel p (relHeight F x m hne i) ≤ 1 :=
      commKernel_le_one hp.le (relHeight_nonneg F x m hne hpos) (relHeight_le_one F x m hne hpos)
    nlinarith [hm i]
  · exact le_rfl

/-- `massUpdate` maps probability-simplex masses to probability-simplex masses. -/
theorem isSimplexMass_massUpdate [DecidableEq ι] (F : E → ℝ) (x : ι → E) {m : ι → ℝ}
    (hm : IsSimplexMass m) (hne : (activeAgents m).Nonempty) {p : ℝ} (hp : 0 < p) (iStar : ι) :
    IsSimplexMass (massUpdate F x m hne p iStar) :=
  ⟨massUpdate_nonneg F x hm.1 hne hp iStar, (sum_massUpdate F x hm.1 hne p iStar).trans hm.2⟩

/-- The active minimizer `iStar` retains strictly positive mass after `massUpdate`. -/
theorem massUpdate_min_pos [DecidableEq ι] (F : E → ℝ) (x : ι → E) {m : ι → ℝ}
    (hm : ∀ i : ι, 0 ≤ m i) (hne : (activeAgents m).Nonempty) {iStar : ι} (hpos : 0 < m iStar)
    (p : ℝ) : 0 < massUpdate F x m hne p iStar iStar := by
  unfold massUpdate
  rw [ite_eq_left rfl]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase iStar,
      if 0 < m j then commKernel p (relHeight F x m hne j) * m j else 0 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hjpos
    · exact mul_nonneg (commKernel_nonneg (relHeight_nonneg F x m hne hjpos)) (hm j)
    · exact le_rfl
  linarith

/-- Any non-minimizer agent `i ≠ iStar` has non-increasing mass `m' i ≤ m i`. -/
theorem massUpdate_le_of_ne [DecidableEq ι] (F : E → ℝ) (x : ι → E) {m : ι → ℝ}
    (hm : ∀ i : ι, 0 ≤ m i) (hne : (activeAgents m).Nonempty) (p : ℝ) {iStar i : ι}
    (hne_idx : i ≠ iStar) : massUpdate F x m hne p iStar i ≤ m i := by
  unfold massUpdate
  rw [ite_eq_right hne_idx]
  split_ifs with hpos
  · have hnonneg : 0 ≤ commKernel p (relHeight F x m hne i) * m i :=
      mul_nonneg (commKernel_nonneg (relHeight_nonneg F x m hne hpos)) (hm i)
    linarith
  · exact hm i

/-- **Worst-agent annihilation:** when `fMin < fMax`, any non-minimizer agent `iMax ≠ iStar`
attaining `fMax` sheds 100% of its mass (`m' iMax = 0`), eliminating it from the active swarm. -/
theorem massUpdate_max_eq_zero [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (hlt : fMin F x m hne < fMax F x m hne) (p : ℝ)
    (iStar : ι) {iMax : ι} (hne_idx : iMax ≠ iStar) (hmax : F (x iMax) = fMax F x m hne) :
    massUpdate F x m hne p iStar iMax = 0 := by
  unfold massUpdate
  rw [ite_eq_right hne_idx]
  split_ifs with hpos
  · rw [relHeight_eq_one_of_eq_fMax F x m hne hlt hmax, commKernel_at_one, one_mul, sub_self]
  · rfl

/-- Canonical active minimizer index `i_n = argmin_{i active} F(x_i)` for a valid swarm state. -/
def chosenMinIdx [Nonempty ι] (F : E → ℝ) (s : Swarm E ι) (hm : IsSimplexMass s.mass) : ι :=
  (exists_active_eq_fMin F s.pos s.mass (activeAgents_nonempty_of_isSimplexMass hm)).choose

/-- `chosenMinIdx` has strictly positive mass. -/
theorem chosenMinIdx_mass_pos [Nonempty ι] (F : E → ℝ) (s : Swarm E ι)
    (hm : IsSimplexMass s.mass) : 0 < s.mass (chosenMinIdx F s hm) :=
  (exists_active_eq_fMin F s.pos s.mass (activeAgents_nonempty_of_isSimplexMass hm)).choose_spec.1

/-- `chosenMinIdx` achieves `fMin` among active agents. -/
theorem apply_chosenMinIdx_eq_fMin [Nonempty ι] (F : E → ℝ) (s : Swarm E ι)
    (hm : IsSimplexMass s.mass) :
    F (s.pos (chosenMinIdx F s hm)) =
      fMin F s.pos s.mass (activeAgents_nonempty_of_isSimplexMass hm) :=
  (exists_active_eq_fMin F s.pos s.mass (activeAgents_nonempty_of_isSimplexMass hm)).choose_spec.2

section PositionAndTrajectory

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty ι]

/-- One-step SBGD position update for active agents using backtracking line search from
`defaultInitStep L lam q (relMass m' i)`. -/
def positionUpdate (F : E → ℝ) (g : E → E) (L γ lam q : ℝ)
    (x : ι → E) (m' : ι → ℝ) : ι → E :=
  fun i ↦
    if 0 < m' i then
      let c := lam * stepModulation q (relMass m' i)
      let h := backtrackingStepSize F g (defaultInitStep L lam q (relMass m' i)) γ c (x i)
      x i - h • g (x i)
    else x i

/-- Evaluation of `positionUpdate` at an active agent `0 < m' i`. -/
theorem positionUpdate_of_pos (F : E → ℝ) (g : E → E) (L γ lam q : ℝ)
    (x : ι → E) (m' : ι → ℝ) {i : ι} (hi : 0 < m' i) :
    positionUpdate F g L γ lam q x m' i =
      x i -
        backtrackingStepSize F g (defaultInitStep L lam q (relMass m' i)) γ
          (lam * stepModulation q (relMass m' i)) (x i) • g (x i) := by
  unfold positionUpdate
  exact ite_eq_left hi

/-- Evaluation of `positionUpdate` at an inactive agent `m' i ≤ 0`. -/
theorem positionUpdate_of_nonpos (F : E → ℝ) (g : E → E) (L γ lam q : ℝ)
    (x : ι → E) (m' : ι → ℝ) {i : ι} (hi : m' i ≤ 0) :
    positionUpdate F g L γ lam q x m' i = x i := by
  unfold positionUpdate
  exact ite_eq_right (not_lt.2 hi)

/-- One full discrete SBGD iteration `(x^n, m^n) ↦ (x^{n+1}, m^{n+1})` from a valid state. -/
def sbgdStep [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (s : Swarm E ι) (hm : IsSimplexMass s.mass) : Swarm E ι :=
  let hne := activeAgents_nonempty_of_isSimplexMass hm
  let iStar := chosenMinIdx F s hm
  let m' := massUpdate F s.pos s.mass hne p iStar
  ⟨positionUpdate F g L γ lam q s.pos m', m'⟩

/-- Mass vector after one `sbgdStep`. -/
@[simp]
theorem sbgdStep_mass [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (s : Swarm E ι) (hm : IsSimplexMass s.mass) :
    (sbgdStep F g L γ lam p q s hm).mass =
      massUpdate F s.pos s.mass (activeAgents_nonempty_of_isSimplexMass hm) p
        (chosenMinIdx F s hm) := by
  unfold sbgdStep
  rfl

/-- Position vector after one `sbgdStep`. -/
@[simp]
theorem sbgdStep_pos [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (s : Swarm E ι) (hm : IsSimplexMass s.mass) :
    (sbgdStep F g L γ lam p q s hm).pos =
      positionUpdate F g L γ lam q s.pos (sbgdStep F g L γ lam p q s hm).mass := by
  unfold sbgdStep
  rfl

/-- `sbgdStep` preserves the probability-simplex mass invariant `IsSimplexMass`. -/
theorem isSimplexMass_sbgdStep [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (hp : 0 < p) (s : Swarm E ι) (hm : IsSimplexMass s.mass) :
    IsSimplexMass (sbgdStep F g L γ lam p q s hm).mass :=
  isSimplexMass_massUpdate F s.pos hm (activeAgents_nonempty_of_isSimplexMass hm) hp
    (chosenMinIdx F s hm)

/-- Full discrete-time SBGD trajectory `n ↦ (x^n, m^n)` bundled with its simplex-validity
invariant at every iteration `n : ℕ`. -/
def sbgdRunWithProof [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (hp : 0 < p) (x₀ : ι → E) : (n : ℕ) → { s : Swarm E ι // IsSimplexMass s.mass }
  | 0 => ⟨Swarm.init x₀, isSimplexMass_uniformMass⟩
  | n + 1 =>
    let prev := sbgdRunWithProof F g L γ lam p q hp x₀ n
    ⟨sbgdStep F g L γ lam p q prev.1 prev.2,
      isSimplexMass_sbgdStep F g L γ lam p q hp prev.1 prev.2⟩

/-- Discrete-time SBGD trajectory `n ↦ Swarm E ι`. -/
def sbgdRun [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (hp : 0 < p) (x₀ : ι → E) (n : ℕ) : Swarm E ι :=
  (sbgdRunWithProof F g L γ lam p q hp x₀ n).1

/-- Initial state of `sbgdRun` at `n = 0`. -/
@[simp]
theorem sbgdRun_zero [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (hp : 0 < p) (x₀ : ι → E) :
    sbgdRun F g L γ lam p q hp x₀ 0 = Swarm.init x₀ := by
  unfold sbgdRun sbgdRunWithProof
  rfl

/-- Every iterate of `sbgdRun` satisfies `IsSimplexMass`. -/
theorem isSimplexMass_sbgdRun [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (hp : 0 < p) (x₀ : ι → E) (n : ℕ) : IsSimplexMass (sbgdRun F g L γ lam p q hp x₀ n).mass :=
  (sbgdRunWithProof F g L γ lam p q hp x₀ n).2

/-- Unfolding equation for `sbgdRun` at `n + 1`. -/
theorem sbgdRun_succ [DecidableEq ι] (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ)
    (hp : 0 < p) (x₀ : ι → E) (n : ℕ) :
    sbgdRun F g L γ lam p q hp x₀ (n + 1) =
      sbgdStep F g L γ lam p q (sbgdRun F g L γ lam p q hp x₀ n)
        (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n) := by
  unfold sbgdRun
  rw [sbgdRunWithProof]

end PositionAndTrajectory

end CommunicationAndDynamics

end Papers.arxiv_2404_00005
