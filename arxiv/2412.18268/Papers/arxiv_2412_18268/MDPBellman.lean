module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhil S Anand, Arash Bahari Kordabad, Mario
   Zanon, Sebastien Gros, "Optimality Conditions for Model Predictive Control: Rethinking
   Predictive Model Design", arXiv:2412.18268, https://arxiv.org/abs/2412.18268. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Order.Basic

/-!
# Discounted MDP Bellman Equations, Potential Modification, and Advantage Functions

This module formalizes the Markov decision process (MDP) background, Bellman optimality
equations, technical boundedness assumption, potential-based value-function modification, and
optimal advantage functions from Section 2 (`\ref{sec:background}`) and Section 3
(`\ref{sec:conditons}`) of Anand, Kordabad, Zanon, and Gros (`arXiv:2412.18268`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2412.18268».discountedTrajectoryCost`: infinite-horizon discounted trajectory
  cost under a stationary policy (`\eqref{eq:MDPCost}`).
* `Papers.«arxiv-2412.18268».IsOptimalPolicy`: policy optimality over an admissible policy set
  (`\eqref{eq:OptPolicy}`).
* `Papers.«arxiv-2412.18268».penalizedStageCost`: extended-real constraint-penalized stage
  cost (`Eq. (4)`).
* `Papers.«arxiv-2412.18268».argMinSet`: set of global minimizers of a real-valued function.
* `Papers.«arxiv-2412.18268».BellmanSolution`: bundled solution `(QStar, VStar, πStar)` to the
  discounted Bellman optimality equations (`\eqref{eq:Bellman}`–`\eqref{eq:Pistar:Bell}`).
* `Papers.«arxiv-2412.18268».BoundedTrajectorySet` and
  `Papers.«arxiv-2412.18268».IsTechnicalAssumption1`: finite-horizon expected value
  boundedness assumption (`\ref{assum:technical_assumption}`, `\eqref{eq:bounded_V}`).
* `Papers.«arxiv-2412.18268».argMinSet_QStar_eq_of_QStar_eq` and
  `Papers.«arxiv-2412.18268».exists_argMinSet_QStar_eq_and_QStar_ne`: strict relaxation from
  exact action-value matching (`\eqref{eq:DT:PerfectModel}`) to action-minimizer matching
  (`\eqref{eq:DT:PerfectModel:argmin}`).
* `Papers.«arxiv-2412.18268».modifiedV`, `Papers.«arxiv-2412.18268».modifiedQ`,
  `Papers.«arxiv-2412.18268».storageDiff`, and
  `Papers.«arxiv-2412.18268».modifiedQ_eq_modifiedBellman`: potential-based value modification
  and the modified Bellman equation (`\eqref{eq:modified_Q}`–`\eqref{eq:modified_bellman}`).
* `Papers.«arxiv-2412.18268».advantage` and `Papers.«arxiv-2412.18268».modifiedAdvantage`:
  optimal advantage functions and their invariance under potential shaping
  (`\eqref{eq:advantage_functions}`).

## Source correspondence

* Section 2.1 (`\eqref{eq:system}`–`\eqref{eq:Pistar:Bell}`, `Eq. (4)`):
  `discountedTrajectoryCost`, `IsOptimalPolicy`, `penalizedStageCost`, `BellmanSolution`.
* Section 3 (`\ref{assum:technical_assumption}`, `\eqref{eq:DT:PerfectModel}`,
  `\eqref{eq:DT:PerfectModel:argmin}`): `BoundedTrajectorySet`, `IsTechnicalAssumption1`,
  `argMinSet_QStar_eq_of_QStar_eq`, `exists_argMinSet_QStar_eq_and_QStar_ne`.
* Section 3.1 (`\eqref{eq:modified_Q}`–`\eqref{eq:advantage_functions}`): `modifiedV`,
  `modifiedQ`, `storageDiff`, `modifiedQ_eq_modifiedBellman`, `advantage`, `modifiedAdvantage`.

## Potential Storage Difference Note

* In `Eq. (19)` (`\eqref{eq:Lambda}`) and `Eq. (41)` (`\eqref{eq:storage}`) of `arXiv:2412.18268`,
  the expectation in the definition of `\Lambda(s, a)` is written with `\mathbb{E}_{\rho}`
  instead of `\mathbb{E}_{\hat{\rho}}` while evaluating `\lambda(\hat{s}_+)` along the
  predictive model `\hat{\rho}` (`\eqref{eq:model}`). `storageDiff` uses the predictive model
  kernel `ρHat` so that `modifiedQ_eq_modifiedBellman` (`\eqref{eq:modified_bellman}`) holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2412_18268

/-! ### Discounted Trajectories, Policy Optimality, and Constraint Penalties -/

section TrajectoryCost

variable {S A : Type*}

/-- Infinite-horizon discounted cost accumulated along a state sequence `s : ℕ → S` under a
stationary policy `π : S → A`, stage cost `L : S → A → ℝ`, and discount factor `γ : ℝ`. -/
noncomputable def discountedTrajectoryCost (γ : ℝ) (L : S → A → ℝ) (s : ℕ → S)
    (π : S → A) : ℝ :=
  ∑' k : ℕ, γ ^ k * L (s k) (π (s k))

theorem discountedTrajectoryCost_def (γ : ℝ) (L : S → A → ℝ) (s : ℕ → S) (π : S → A) :
    discountedTrajectoryCost γ L s π = ∑' k : ℕ, γ ^ k * L (s k) (π (s k)) :=
  rfl

/-- Discounted trajectory cost is nonnegative when `γ ≥ 0` and `L ≥ 0`. -/
theorem discountedTrajectoryCost_nonneg {γ : ℝ} {L : S → A → ℝ} (hγ : 0 ≤ γ)
    (hL : ∀ x a, 0 ≤ L x a) (s : ℕ → S) (π : S → A) :
    0 ≤ discountedTrajectoryCost γ L s π := by
  unfold discountedTrajectoryCost
  exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ k) (hL (s k) (π (s k)))

/-- Linearity of `discountedTrajectoryCost` under pointwise addition of summable stage costs. -/
theorem discountedTrajectoryCost_add (γ : ℝ) (L₁ L₂ : S → A → ℝ) (s : ℕ → S) (π : S → A)
    (h₁ : Summable fun k : ℕ ↦ γ ^ k * L₁ (s k) (π (s k)))
    (h₂ : Summable fun k : ℕ ↦ γ ^ k * L₂ (s k) (π (s k))) :
    discountedTrajectoryCost γ (fun x a ↦ L₁ x a + L₂ x a) s π =
      discountedTrajectoryCost γ L₁ s π + discountedTrajectoryCost γ L₂ s π := by
  simp only [discountedTrajectoryCost, mul_add]
  exact h₁.tsum_add h₂

/-- Homogeneous scaling of `discountedTrajectoryCost` under scalar multiplication of `L`. -/
theorem discountedTrajectoryCost_const_mul (γ c : ℝ) (L : S → A → ℝ) (s : ℕ → S)
    (π : S → A) :
    discountedTrajectoryCost γ (fun x a ↦ c * L x a) s π =
      c * discountedTrajectoryCost γ L s π := by
  simp only [discountedTrajectoryCost]
  have h : (fun k : ℕ ↦ γ ^ k * (c * L (s k) (π (s k)))) =
      fun k : ℕ ↦ c * (γ ^ k * L (s k) (π (s k))) := by
    ext k
    ring
  rw [h, tsum_mul_left]

/-- Pointwise comparison of stage costs lifts to `discountedTrajectoryCost` for `γ ≥ 0`. -/
theorem discountedTrajectoryCost_le_of_pointwise {γ : ℝ} {L₁ L₂ : S → A → ℝ} (hγ : 0 ≤ γ)
    (hL : ∀ x a, L₁ x a ≤ L₂ x a) (s : ℕ → S) (π : S → A)
    (h₁ : Summable fun k : ℕ ↦ γ ^ k * L₁ (s k) (π (s k)))
    (h₂ : Summable fun k : ℕ ↦ γ ^ k * L₂ (s k) (π (s k))) :
    discountedTrajectoryCost γ L₁ s π ≤ discountedTrajectoryCost γ L₂ s π := by
  unfold discountedTrajectoryCost
  exact h₁.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hL _ _) (pow_nonneg hγ k)) h₂

/-- A policy `πStar` is optimal over an admissible set `Π` for an objective `J : (S → A) → ℝ`
if `πStar ∈ Π` and `J πStar ≤ J π` for all `π ∈ Π`. -/
def IsOptimalPolicy (J : (S → A) → ℝ) («Π» : Set (S → A)) (πStar : S → A) : Prop :=
  πStar ∈ «Π» ∧ ∀ π ∈ «Π», J πStar ≤ J π

theorem isOptimalPolicy_def (J : (S → A) → ℝ) («Π» : Set (S → A)) (πStar : S → A) :
    IsOptimalPolicy J «Π» πStar ↔ πStar ∈ «Π» ∧ ∀ π ∈ «Π», J πStar ≤ J π :=
  Iff.rfl

theorem isOptimalPolicy_iff (J : (S → A) → ℝ) («Π» : Set (S → A)) (πStar : S → A) :
    IsOptimalPolicy J «Π» πStar ↔ πStar ∈ «Π» ∧ ∀ π ∈ «Π», J πStar ≤ J π :=
  Iff.rfl

/-- Extended-real penalized stage cost enforcing the inequality constraint `h s a ≤ 0` by
assigning `⊤` whenever `h s a > 0`. -/
noncomputable def penalizedStageCost (L : S → A → ℝ) (h : S → A → ℝ) (s : S) (a : A) : EReal :=
  if h s a ≤ 0 then (L s a : EReal) else ⊤

theorem penalizedStageCost_def (L : S → A → ℝ) (h : S → A → ℝ) (s : S) (a : A) :
    penalizedStageCost L h s a = if h s a ≤ 0 then (L s a : EReal) else ⊤ :=
  rfl

@[simp, grind =]
theorem penalizedStageCost_of_le (L : S → A → ℝ) (h : S → A → ℝ) {s : S} {a : A}
    (hle : h s a ≤ 0) :
    penalizedStageCost L h s a = (L s a : EReal) := by
  simp [penalizedStageCost, hle]

@[simp, grind =]
theorem penalizedStageCost_of_gt (L : S → A → ℝ) (h : S → A → ℝ) {s : S} {a : A}
    (hgt : 0 < h s a) :
    penalizedStageCost L h s a = ⊤ := by
  simp [penalizedStageCost, hgt.not_ge]

end TrajectoryCost

/-! ### Minimizer Sets and Bellman Optimality Equations -/

section Bellman

/-- The set of global minimizers of a real-valued function `f : α → ℝ`. -/
def argMinSet {α : Type*} (f : α → ℝ) : Set α :=
  {a | IsMinOn f Set.univ a}

theorem argMinSet_def {α : Type*} (f : α → ℝ) :
    argMinSet f = {a | IsMinOn f Set.univ a} :=
  rfl

@[simp, grind =]
theorem mem_argMinSet_iff {α : Type*} (f : α → ℝ) (a : α) :
    a ∈ argMinSet f ↔ ∀ b : α, f a ≤ f b := by
  simp [argMinSet, IsMinOn, IsMinFilter]

@[simp]
theorem argMinSet_add_const {α : Type*} (f : α → ℝ) (c : ℝ) :
    argMinSet (fun a ↦ f a + c) = argMinSet f := by
  ext a
  simp

/-- A solution `(QStar, VStar, πStar)` to the infinite-horizon discounted Bellman equations
for a Markov decision process with transition kernel `ρ`, stage cost `L`, and discount `γ`. -/
@[ext]
structure BellmanSolution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (ρ : ProbabilityTheory.Kernel (S × A) S) (L : S → A → ℝ) (γ : ℝ) where
  /-- Optimal action-value function `Q⋆(s, a)`. -/
  QStar : S → A → ℝ
  /-- Optimal state-value function `V⋆(s)`. -/
  VStar : S → ℝ
  /-- Optimal stationary policy `π⋆(s)`. -/
  πStar : S → A
  /-- Integrability of `VStar` under every transition kernel measure `ρ (s, a)`. -/
  integrable_V : ∀ s a, MeasureTheory.Integrable VStar (ρ (s, a))
  /-- Action-value Bellman equation. -/
  bellman_Q : ∀ s a, QStar s a = L s a + γ * ∫ s', VStar s' ∂(ρ (s, a))
  /-- State-value Bellman optimality equation as greatest lower bound over actions. -/
  bellman_V : ∀ s, IsGLB (Set.range (QStar s)) (VStar s)
  /-- Greedy policy attainment of `VStar` at `πStar`. -/
  bellman_π : ∀ s, VStar s = QStar s (πStar s)

namespace BellmanSolution

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  {ρ : ProbabilityTheory.Kernel (S × A) S} {L : S → A → ℝ} {γ : ℝ}

/-- The optimal value `sol.VStar s` is a lower bound for `sol.QStar s a` for every action `a`. -/
theorem VStar_le_QStar (sol : BellmanSolution ρ L γ) (s : S) (a : A) :
    sol.VStar s ≤ sol.QStar s a :=
  (sol.bellman_V s).1 ⟨a, rfl⟩

/-- The optimal policy action `sol.πStar s` belongs to `argMinSet (sol.QStar s)`. -/
theorem πStar_mem_argMinSet (sol : BellmanSolution ρ L γ) (s : S) :
    sol.πStar s ∈ argMinSet (sol.QStar s) := by
  rw [mem_argMinSet_iff]
  intro b
  rw [← sol.bellman_π s]
  exact sol.VStar_le_QStar s b

/-- An action `a` minimizes `sol.QStar s` if and only if `sol.QStar s a = sol.VStar s`. -/
theorem mem_argMinSet_QStar_iff (sol : BellmanSolution ρ L γ) (s : S) (a : A) :
    a ∈ argMinSet (sol.QStar s) ↔ sol.QStar s a = sol.VStar s := by
  rw [mem_argMinSet_iff]
  refine ⟨fun h ↦ le_antisymm ?_ (sol.VStar_le_QStar s a), fun h b ↦ ?_⟩
  · rw [sol.bellman_π s]
    exact h (sol.πStar s)
  · rw [h]
    exact sol.VStar_le_QStar s b

/-- Expanding `sol.VStar s` along `sol.πStar s` via the action-value Bellman equation. -/
theorem VStar_eq_L_add_integral (sol : BellmanSolution ρ L γ) (s : S) :
    sol.VStar s = L s (sol.πStar s) + γ * ∫ s', sol.VStar s' ∂(ρ (s, sol.πStar s)) := by
  rw [sol.bellman_π s, sol.bellman_Q]

end BellmanSolution

end Bellman

/-! ### Technical Boundedness Assumption -/

section TechnicalAssumption

variable {S : Type*}

/-- The set of initial states `s : S` along whose horizon-`N` trajectory the expected value
sequence `expV : ℕ → S → ℝ` is bounded by a real constant at every step `k < N`. -/
def BoundedTrajectorySet (N : ℕ) (expV : ℕ → S → ℝ) : Set S :=
  {s | ∀ k < N, ∃ B : ℝ, |expV k s| ≤ B}

theorem boundedTrajectorySet_def (N : ℕ) (expV : ℕ → S → ℝ) :
    BoundedTrajectorySet N expV = {s | ∀ k < N, ∃ B : ℝ, |expV k s| ≤ B} :=
  rfl

@[simp, grind =]
theorem mem_boundedTrajectorySet_iff (N : ℕ) (expV : ℕ → S → ℝ) (s : S) :
    s ∈ BoundedTrajectorySet N expV ↔ ∀ k < N, ∃ B : ℝ, |expV k s| ≤ B :=
  Iff.rfl

/-- At horizon `0`, every initial state belongs to `BoundedTrajectorySet 0 expV`. -/
@[simp]
theorem boundedTrajectorySet_zero (expV : ℕ → S → ℝ) :
    BoundedTrajectorySet 0 expV = Set.univ := by
  ext s
  simp

/-- `BoundedTrajectorySet` is antitone in the horizon `N`. -/
theorem boundedTrajectorySet_anti {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (expV : ℕ → S → ℝ) :
    BoundedTrajectorySet N₂ expV ⊆ BoundedTrajectorySet N₁ expV :=
  fun _ hs k hk ↦ hs k (lt_of_lt_of_le hk hN)

/-- Technical regularity assumption that `Ω` is nonempty and every state in `Ω` has a
bounded expected predicted value sequence `expV` for all steps `k < N`. -/
def IsTechnicalAssumption1 (Ω : Set S) (N : ℕ) (expV : ℕ → S → ℝ) : Prop :=
  Ω.Nonempty ∧ Ω ⊆ BoundedTrajectorySet N expV

theorem isTechnicalAssumption1_def (Ω : Set S) (N : ℕ) (expV : ℕ → S → ℝ) :
    IsTechnicalAssumption1 Ω N expV ↔ Ω.Nonempty ∧ Ω ⊆ BoundedTrajectorySet N expV :=
  Iff.rfl

theorem isTechnicalAssumption1_iff (Ω : Set S) (N : ℕ) (expV : ℕ → S → ℝ) :
    IsTechnicalAssumption1 Ω N expV ↔ Ω.Nonempty ∧ ∀ s ∈ Ω, ∀ k < N, ∃ B : ℝ, |expV k s| ≤ B :=
  Iff.rfl

/-- Restricting to a nonempty subset preserves `IsTechnicalAssumption1`. -/
theorem IsTechnicalAssumption1.of_subset {Ω₁ Ω₂ : Set S} {N : ℕ} {expV : ℕ → S → ℝ}
    (h : IsTechnicalAssumption1 Ω₂ N expV) (hne : Ω₁.Nonempty) (hsub : Ω₁ ⊆ Ω₂) :
    IsTechnicalAssumption1 Ω₁ N expV :=
  ⟨hne, hsub.trans h.2⟩

/-- Shortening the horizon preserves `IsTechnicalAssumption1`. -/
theorem IsTechnicalAssumption1.anti {Ω : Set S} {N₁ N₂ : ℕ} {expV : ℕ → S → ℝ}
    (h : IsTechnicalAssumption1 Ω N₂ expV) (hN : N₁ ≤ N₂) :
    IsTechnicalAssumption1 Ω N₁ expV :=
  ⟨h.1, h.2.trans (boundedTrajectorySet_anti hN expV)⟩

/-- Any nonempty set `Ω` satisfies `IsTechnicalAssumption1` at horizon `0`. -/
theorem isTechnicalAssumption1_zero {Ω : Set S} (hne : Ω.Nonempty) (expV : ℕ → S → ℝ) :
    IsTechnicalAssumption1 Ω 0 expV :=
  ⟨hne, by simp⟩

end TechnicalAssumption

/-! ### Perfect Model Matching vs Minimizer Matching -/

section PerfectModel

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  {ρ ρHat : ProbabilityTheory.Kernel (S × A) S} {L : S → A → ℝ} {γ : ℝ}

/-- Exact equality of optimal action-value functions implies equality of their action
minimizer sets at every state. -/
theorem argMinSet_QStar_eq_of_QStar_eq (sol : BellmanSolution ρ L γ)
    (solHat : BellmanSolution ρHat L γ) (hQ : ∀ s a, solHat.QStar s a = sol.QStar s a)
    (s : S) :
    argMinSet (solHat.QStar s) = argMinSet (sol.QStar s) := by
  have hQs : solHat.QStar s = sol.QStar s := funext (hQ s)
  rw [hQs]

private def twoStateStageCost (s a : Bool) : ℝ :=
  (if s then 2 else 0) + (if a then 1 else 0)

private noncomputable def constStateKernel (b : Bool) :
    ProbabilityTheory.Kernel (Bool × Bool) Bool :=
  ProbabilityTheory.Kernel.deterministic (fun _ : Bool × Bool ↦ b) measurable_const

private noncomputable def falseSinkBellmanSolution :
    BellmanSolution (constStateKernel false) twoStateStageCost (1 / 2 : ℝ) where
  QStar s a := (if s then 2 else 0) + (if a then 1 else 0)
  VStar s := if s then 2 else 0
  πStar _ := false
  integrable_V _ _ := by
    simp only [constStateKernel, Kernel.deterministic_apply]
    exact integrable_dirac (by simp)
  bellman_Q s a := by
    simp [constStateKernel, twoStateStageCost]
  bellman_V s := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      cases s <;> cases a <;> norm_num
    · intro b hb
      have h0 : b ≤ (if s then (2 : ℝ) else 0) + (if false then 1 else 0) := hb ⟨false, rfl⟩
      cases s <;> simp at h0 ⊢ <;> linarith
  bellman_π s := by
    cases s <;> norm_num

private noncomputable def trueSinkBellmanSolution :
    BellmanSolution (constStateKernel true) twoStateStageCost (1 / 2 : ℝ) where
  QStar s a := (if s then 4 else 2) + (if a then 1 else 0)
  VStar s := if s then 4 else 2
  πStar _ := false
  integrable_V _ _ := by
    simp only [constStateKernel, Kernel.deterministic_apply]
    exact integrable_dirac (by simp)
  bellman_Q s a := by
    simp only [constStateKernel, twoStateStageCost, Kernel.integral_deterministic]
    cases s <;> cases a <;> norm_num
  bellman_V s := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      cases s <;> cases a <;> norm_num
    · intro b hb
      have h0 : b ≤ (if s then (4 : ℝ) else 2) + (if false then 1 else 0) := hb ⟨false, rfl⟩
      cases s <;> simp at h0 ⊢ <;> linarith
  bellman_π s := by
    cases s <;> norm_num

/-- Action-minimizer matching is strictly weaker than exact action-value equality: there exist
Markov decision processes sharing the same stage cost `L` and discount factor `γ = 1 / 2` whose
minimizer sets coincide at every state while their optimal action-value functions differ. -/
theorem exists_argMinSet_QStar_eq_and_QStar_ne :
    ∃ (S A : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace A)
      (ρ ρHat : ProbabilityTheory.Kernel (S × A) S)
      (_ : ProbabilityTheory.IsMarkovKernel ρ)
      (_ : ProbabilityTheory.IsMarkovKernel ρHat)
      (L : S → A → ℝ) (γ : ℝ)
      (sol : BellmanSolution ρ L γ) (solHat : BellmanSolution ρHat L γ),
      γ = 1 / 2 ∧
      (∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)) ∧
      ∃ s a, solHat.QStar s a ≠ sol.QStar s a := by
  refine ⟨Bool, Bool, inferInstance, inferInstance,
    constStateKernel false, constStateKernel true,
    ProbabilityTheory.Kernel.isMarkovKernel_deterministic _,
    ProbabilityTheory.Kernel.isMarkovKernel_deterministic _,
    twoStateStageCost, (1 / 2 : ℝ),
    falseSinkBellmanSolution, trueSinkBellmanSolution,
    rfl, ?_, ⟨false, false, by simp [falseSinkBellmanSolution, trueSinkBellmanSolution]⟩⟩
  intro s
  ext a
  simp only [mem_argMinSet_iff, falseSinkBellmanSolution, trueSinkBellmanSolution]
  constructor <;> intro h b <;> have hb := h b <;> cases s <;> cases a <;> cases b <;>
    simp at hb ⊢ <;> linarith

end PerfectModel

/-! ### Potential-Based Value Modification and Optimal Advantage Functions -/

section PotentialAndAdvantage

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  {ρ ρHat : ProbabilityTheory.Kernel (S × A) S} {L : S → A → ℝ} {γ : ℝ}

/-- Potential-shifted optimal state-value function `solHat.VStar s + lam s`. -/
def modifiedV (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S) : ℝ :=
  solHat.VStar s + lam s

theorem modifiedV_def (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S) :
    modifiedV solHat lam s = solHat.VStar s + lam s :=
  rfl

/-- Potential-shifted optimal action-value function `solHat.QStar s a + lam s`. -/
def modifiedQ (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S) (a : A) : ℝ :=
  solHat.QStar s a + lam s

theorem modifiedQ_def (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S) (a : A) :
    modifiedQ solHat lam s a = solHat.QStar s a + lam s :=
  rfl

/-- Shifting `solHat.QStar s` by a state-only potential `lam s` preserves `argMinSet`. -/
@[simp, grind =]
theorem argMinSet_modifiedQ_eq (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S) :
    argMinSet (modifiedQ solHat lam s) = argMinSet (solHat.QStar s) :=
  argMinSet_add_const (solHat.QStar s) (lam s)

/-- Potential storage difference `lam s - γ * ∫ s', lam s' ∂(ρHat (s, a))` under `ρHat`. -/
noncomputable def storageDiff (ρHat : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (lam : S → ℝ) (s : S) (a : A) : ℝ :=
  lam s - γ * ∫ s', lam s' ∂(ρHat (s, a))

theorem storageDiff_def (ρHat : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ) (lam : S → ℝ)
    (s : S) (a : A) :
    storageDiff ρHat γ lam s a = lam s - γ * ∫ s', lam s' ∂(ρHat (s, a)) :=
  rfl

/-- Modified Bellman equation satisfied by `modifiedQ` and `modifiedV` with stage-cost shaping
`storageDiff ρHat γ lam`. -/
theorem modifiedQ_eq_modifiedBellman (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ)
    (s : S) (a : A) (hlam : MeasureTheory.Integrable lam (ρHat (s, a))) :
    modifiedQ solHat lam s a =
      L s a + storageDiff ρHat γ lam s a +
        γ * ∫ s', modifiedV solHat lam s' ∂(ρHat (s, a)) := by
  simp only [modifiedQ, modifiedV, storageDiff, solHat.bellman_Q s a]
  rw [MeasureTheory.integral_add (solHat.integrable_V s a) hlam]
  ring

/-- A Bellman solution `solHat` induces a `BellmanSolution` for the potential-shaped stage
cost `L + storageDiff ρHat γ lam` with `modifiedQ`, `modifiedV`, and unchanged policy
`solHat.πStar`. -/
noncomputable def BellmanSolution.modify (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ)
    (hlam : ∀ s a, MeasureTheory.Integrable lam (ρHat (s, a))) :
    BellmanSolution ρHat (fun s a ↦ L s a + storageDiff ρHat γ lam s a) γ where
  QStar := modifiedQ solHat lam
  VStar := modifiedV solHat lam
  πStar := solHat.πStar
  integrable_V s a := (solHat.integrable_V s a).add (hlam s a)
  bellman_Q s a := modifiedQ_eq_modifiedBellman solHat lam s a (hlam s a)
  bellman_V s := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact add_le_add_left (solHat.VStar_le_QStar s a) (lam s)
    · intro b hb
      have h0 : b ≤ modifiedQ solHat lam s (solHat.πStar s) := hb ⟨solHat.πStar s, rfl⟩
      simpa [modifiedQ, modifiedV, ← solHat.bellman_π s] using h0
  bellman_π s := by
    simp [modifiedQ, modifiedV, ← solHat.bellman_π s]

/-- Optimal advantage function `sol.QStar s a - sol.VStar s`. -/
def advantage (sol : BellmanSolution ρ L γ) (s : S) (a : A) : ℝ :=
  sol.QStar s a - sol.VStar s

theorem advantage_def (sol : BellmanSolution ρ L γ) (s : S) (a : A) :
    advantage sol s a = sol.QStar s a - sol.VStar s :=
  rfl

/-- Potential-modified optimal advantage function
`modifiedQ solHat lam s a - modifiedV solHat lam s`. -/
def modifiedAdvantage (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S)
    (a : A) : ℝ :=
  modifiedQ solHat lam s a - modifiedV solHat lam s

theorem modifiedAdvantage_def (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ) (s : S)
    (a : A) :
    modifiedAdvantage solHat lam s a = modifiedQ solHat lam s a - modifiedV solHat lam s :=
  rfl

/-- Potential modification leaves the optimal advantage function unchanged. -/
@[simp, grind =]
theorem modifiedAdvantage_eq_advantage (solHat : BellmanSolution ρHat L γ) (lam : S → ℝ)
    (s : S) (a : A) :
    modifiedAdvantage solHat lam s a = advantage solHat s a := by
  simp only [modifiedAdvantage, modifiedQ, modifiedV, advantage]
  ring

/-- The optimal advantage function is nonnegative for all `(s, a)`. -/
theorem advantage_nonneg (sol : BellmanSolution ρ L γ) (s : S) (a : A) :
    0 ≤ advantage sol s a :=
  sub_nonneg.mpr (sol.VStar_le_QStar s a)

/-- The optimal advantage function vanishes at the optimal policy action `sol.πStar s`. -/
@[simp, grind =]
theorem advantage_apply_πStar_eq_zero (sol : BellmanSolution ρ L γ) (s : S) :
    advantage sol s (sol.πStar s) = 0 := by
  simp [advantage, ← sol.bellman_π s]

/-- At every state `s`, the greatest lower bound of `advantage sol s` over actions is `0`. -/
theorem isGLB_advantage_range_zero (sol : BellmanSolution ρ L γ) (s : S) :
    IsGLB (Set.range (advantage sol s)) 0 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact advantage_nonneg sol s a
  · intro b hb
    rw [← advantage_apply_πStar_eq_zero sol s]
    exact hb ⟨sol.πStar s, rfl⟩

/-- An action `a` minimizes `sol.QStar s` if and only if its advantage vanishes. -/
theorem mem_argMinSet_QStar_iff_advantage_eq_zero (sol : BellmanSolution ρ L γ) (s : S)
    (a : A) :
    a ∈ argMinSet (sol.QStar s) ↔ advantage sol s a = 0 := by
  rw [sol.mem_argMinSet_QStar_iff, advantage, sub_eq_zero]

/-- The set of minimizers of `advantage sol s` coincides with `argMinSet (sol.QStar s)`. -/
@[simp, grind =]
theorem argMinSet_advantage_eq_argMinSet_QStar (sol : BellmanSolution ρ L γ) (s : S) :
    argMinSet (advantage sol s) = argMinSet (sol.QStar s) := by
  ext a
  simp [advantage]

/-- An action `a` minimizes `advantage sol s` if and only if `advantage sol s a = 0`. -/
theorem mem_argMinSet_advantage_iff (sol : BellmanSolution ρ L γ) (s : S) (a : A) :
    a ∈ argMinSet (advantage sol s) ↔ advantage sol s a = 0 := by
  rw [argMinSet_advantage_eq_argMinSet_QStar, mem_argMinSet_QStar_iff_advantage_eq_zero]

end PotentialAndAdvantage

end Papers.arxiv_2412_18268
