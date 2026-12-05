module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Sadegh Soudjani, Paolo
   Zuliani, "Verification of Quantum Circuits through Discrete-Time Barrier Certificates",
   arXiv:2408.07591, https://arxiv.org/abs/2408.07591. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Complex-Space Systems and $k$-Inductive Hybrid Barrier Certificates

This module formalizes Sections 3 and 4 of Marco Lewis, Sadegh Soudjani, and Paolo Zuliani,
*Verification of Quantum Circuits through Discrete-Time Barrier Certificates* (`arXiv:2408.07591`).

## Main definitions

* `Papers.arxiv_2408_07591.DiscreteTimeComplexSystem`: discrete-time complex-space dynamical
  system `S = (Z, Z₀, F, f)` (`main.tex:178-190`).
* `Papers.arxiv_2408_07591.DiscreteTimeComplexSystem.traceFrom`,
  `Papers.arxiv_2408_07591.DiscreteTimeComplexSystem.trace`: multi-step state evolution
  `z_{t+1} = f_t(z_t)`.
* `Papers.arxiv_2408_07591.unitSphere`,
  `Papers.arxiv_2408_07591.DiscreteTimeComplexSystem.ofUnitarySequence`,
  `Papers.arxiv_2408_07591.DiscreteTimeComplexSystem.ofQuantumCircuit`: conversion of unitary
  sequences and `Cslib.Quantum.Circuit` into discrete-time complex-space systems
  (`main.tex:192-225`).
* `Papers.arxiv_2408_07591.DiscreteTimeComplexSystem.IsSafe`: safety with respect to an unsafe
  set `Z_u` (`main.tex:230-233`).
* `Papers.arxiv_2408_07591.IsKInductiveBarrierCertificate`: the five inequalities `(1a)`–`(1e)`
  defining a $k$-inductive hybrid barrier certificate (`main.tex:244-258`).

## Main results

* `Papers.arxiv_2408_07591.kInductiveBarrier_safe`: Theorem 1 (`thm:timesafe`,
  `main.tex:244-283`), proving that a $k$-inductive hybrid barrier certificate guarantees safety.
* `Papers.arxiv_2408_07591.remark_condimply_counterexample`: counterexample to the time-varying
  implication stated in Remark 1 (`rmk:condimply`, `main.tex:284-291`).
* `Papers.arxiv_2408_07591.remark_condimply_of_timeInvariant`,
  `Papers.arxiv_2408_07591.k_eq_one_safe_of_ind`: sharp repairs for Remark 1 when `B` is
  time-invariant or when `k = 1`.
-/

public section

namespace Papers.arxiv_2408_07591

open Matrix

/-- A discrete-time complex-space dynamical system `S = (Z, Z₀, F, f)` over coordinates `ι`
(`main.tex:178-190`), where `stateSpace` (`Z ⊆ ℂ^ι`) is preserved by every map in the finite
dynamics family `dynamics` (`F`) and `step` (`f : ℕ → F`) selects the dynamics at each step. -/
@[ext]
structure DiscreteTimeComplexSystem (ι : Type*) where
  /-- The complex state space `Z ⊆ ℂ^ι`. -/
  stateSpace : Set (ι → ℂ)
  /-- The set of initial states `Z₀ ⊆ Z`. -/
  initSet : Set (ι → ℂ)
  /-- Initial states lie in the state space. -/
  init_subset : initSet ⊆ stateSpace
  /-- The finite family `F` of admissible dynamics maps. -/
  dynamics : Set ((ι → ℂ) → (ι → ℂ))
  /-- Finiteness of the dynamics family `F`. -/
  finite_dynamics : dynamics.Finite
  /-- The time-indexed schedule `f : ℕ → F` assigning the dynamics map at each step. -/
  step : ℕ → (ι → ℂ) → (ι → ℂ)
  /-- Every scheduled step map belongs to `F`. -/
  step_mem : ∀ t : ℕ, step t ∈ dynamics
  /-- Every dynamics map in `F` maps the state space into itself. -/
  mapsTo : ∀ g ∈ dynamics, Set.MapsTo g stateSpace stateSpace

namespace DiscreteTimeComplexSystem

variable {ι : Type*} (S : DiscreteTimeComplexSystem ι)

/-- The state reached after `m` steps starting from state `z` at time `t`:
`f_{t+m-1}(... f_{t+1}(f_t(z)))`. -/
def traceFrom (t : ℕ) (z : ι → ℂ) : ℕ → (ι → ℂ)
  | 0 => z
  | m + 1 => S.step (t + m) (traceFrom t z m)

/-- Zero steps from `(t, z)` leaves `z` unchanged. -/
@[simp]
theorem traceFrom_zero (t : ℕ) (z : ι → ℂ) : S.traceFrom t z 0 = z := by
  rfl

/-- One additional step applies `S.step (t + m)` to `S.traceFrom t z m`. -/
@[simp]
theorem traceFrom_succ (t : ℕ) (z : ι → ℂ) (m : ℕ) :
    S.traceFrom t z (m + 1) = S.step (t + m) (S.traceFrom t z m) := by
  rfl

/-- Semigroup property of time-varying state evolution. -/
theorem traceFrom_add (t : ℕ) (z : ι → ℂ) (m₁ m₂ : ℕ) :
    S.traceFrom t z (m₁ + m₂) = S.traceFrom (t + m₁) (S.traceFrom t z m₁) m₂ := by
  induction m₂ with
  | zero => simp
  | succ m₂ ih =>
    rw [← Nat.add_assoc, traceFrom_succ, ih, traceFrom_succ, Nat.add_assoc]

/-- The system trajectory starting from `z₀` at time `0`, satisfying `z_{t+1} = f_t(z_t)`. -/
def trace (z₀ : ι → ℂ) (t : ℕ) : ι → ℂ :=
  S.traceFrom 0 z₀ t

/-- At time `0`, the trajectory is at the initial state `z₀`. -/
@[simp]
theorem trace_zero (z₀ : ι → ℂ) : S.trace z₀ 0 = z₀ := by
  rfl

/-- Trajectory step equation `z_{t+1} = f_t(z_t)`. -/
@[simp]
theorem trace_succ (z₀ : ι → ℂ) (t : ℕ) : S.trace z₀ (t + 1) = S.step t (S.trace z₀ t) := by
  simp [trace]

/-- Splitting a trajectory at time `t` followed by `m` more steps. -/
theorem trace_add (z₀ : ι → ℂ) (t m : ℕ) :
    S.trace z₀ (t + m) = S.traceFrom t (S.trace z₀ t) m := by
  simpa [trace] using S.traceFrom_add 0 z₀ t m

/-- Every step map preserves `S.stateSpace`. -/
theorem step_mem_stateSpace {z : ι → ℂ} (hz : z ∈ S.stateSpace) (t : ℕ) :
    S.step t z ∈ S.stateSpace :=
  S.mapsTo (S.step t) (S.step_mem t) hz

/-- Multi-step evolution starting in `S.stateSpace` remains in `S.stateSpace`. -/
theorem traceFrom_mem_stateSpace {z : ι → ℂ} (hz : z ∈ S.stateSpace) (t m : ℕ) :
    S.traceFrom t z m ∈ S.stateSpace := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [traceFrom_succ]
    exact S.step_mem_stateSpace ih (t + m)

/-- Every trajectory starting in `S.initSet` stays in `S.stateSpace`. -/
theorem trace_mem_stateSpace {z₀ : ι → ℂ} (hz₀ : z₀ ∈ S.initSet) (t : ℕ) :
    S.trace z₀ t ∈ S.stateSpace :=
  S.traceFrom_mem_stateSpace (S.init_subset hz₀) 0 t

/-- Safety of a discrete-time complex-space system `S` with respect to an unsafe set `unsafeSet`
(`main.tex:230-233`): no trajectory starting in `S.initSet` ever enters `unsafeSet`. -/
def IsSafe (unsafeSet : Set (ι → ℂ)) : Prop :=
  ∀ z₀ ∈ S.initSet, ∀ t : ℕ, S.trace z₀ t ∉ unsafeSet

/-- Characterization of `DiscreteTimeComplexSystem.IsSafe`. -/
theorem isSafe_iff (unsafeSet : Set (ι → ℂ)) :
    S.IsSafe unsafeSet ↔ ∀ z₀ ∈ S.initSet, ∀ t : ℕ, S.trace z₀ t ∉ unsafeSet := by
  rfl

end DiscreteTimeComplexSystem

/-! ### Quantum Circuits as Discrete-Time Complex-Space Systems -/

/-- The unit sphere `{z ∈ ℂ^ι | ∑ j, ‖z j‖ ^ 2 = 1}` of normalized pure quantum states
(`main.tex:193`). -/
def unitSphere (ι : Type*) [Fintype ι] : Set (ι → ℂ) :=
  { z | ∑ j : ι, ‖z j‖ ^ 2 = 1 }

/-- Membership characterization for `unitSphere`. -/
theorem mem_unitSphere_iff {ι : Type*} [Fintype ι] {z : ι → ℂ} :
    z ∈ unitSphere ι ↔ ∑ j : ι, ‖z j‖ ^ 2 = 1 := by
  rfl

/-- Unitary matrix-vector multiplication preserves squared Euclidean norm. -/
theorem sum_norm_sq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (z : ι → ℂ) :
    ∑ j : ι, ‖((U : Matrix ι ι ℂ) *ᵥ z) j‖ ^ 2 = ∑ j : ι, ‖z j‖ ^ 2 := by
  have hnorm : ∀ w : ι → ℂ, ((∑ j : ι, ‖w j‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hunit : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp U.2
  have hEq : ((∑ j : ι, ‖((U : Matrix ι ι ℂ) *ᵥ z) j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : ι, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm, hnorm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hunit, vecMul_one]
  exact Complex.ofReal_injective hEq

/-- Every unitary matrix maps `unitSphere ι` into itself. -/
theorem unitary_mapsTo_unitSphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) :
    Set.MapsTo (fun z : ι → ℂ ↦ (U : Matrix ι ι ℂ) *ᵥ z) (unitSphere ι) (unitSphere ι) := by
  intro z hz
  rw [mem_unitSphere_iff, sum_norm_sq_unitary_mulVec]
  exact hz

/-- Conversion of a finite sequence of unitary operations `U₀, ..., U_{k-1}` into a
discrete-time complex-space system (`main.tex:197-198`), applying `U_t` for `t < k` and the
identity thereafter. -/
def DiscreteTimeComplexSystem.ofUnitarySequence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (U : Fin k → unitaryGroup ι ℂ)
    (initSet : Set (ι → ℂ)) (hInit : initSet ⊆ unitSphere ι) :
    DiscreteTimeComplexSystem ι where
  stateSpace := unitSphere ι
  initSet := initSet
  init_subset := hInit
  dynamics := insert id (Set.range fun j : Fin k ↦ fun z : ι → ℂ ↦ (U j : Matrix ι ι ℂ) *ᵥ z)
  finite_dynamics := (Set.finite_range _).insert id
  step t := if h : t < k then fun z ↦ (U ⟨t, h⟩ : Matrix ι ι ℂ) *ᵥ z else id
  step_mem t := by
    by_cases h : t < k
    · simp only [h, ↓reduceDIte]
      exact Set.mem_insert_of_mem id ⟨⟨t, h⟩, rfl⟩
    · simp only [h, ↓reduceDIte]
      exact Set.mem_insert id _
  mapsTo g hg := by
    rcases Set.mem_insert_iff.mp hg with rfl | ⟨j, rfl⟩
    · exact Set.mapsTo_id _
    · exact unitary_mapsTo_unitSphere (U j)

/-- Conversion of a single repeated unitary operation `f_t(z) = U z` into a discrete-time
complex-space system. -/
def DiscreteTimeComplexSystem.ofRepeatedUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ)) (hInit : initSet ⊆ unitSphere ι) :
    DiscreteTimeComplexSystem ι where
  stateSpace := unitSphere ι
  initSet := initSet
  init_subset := hInit
  dynamics := {fun z : ι → ℂ ↦ (U : Matrix ι ι ℂ) *ᵥ z}
  finite_dynamics := Set.finite_singleton _
  step _ z := (U : Matrix ι ι ℂ) *ᵥ z
  step_mem _ := Set.mem_singleton _
  mapsTo g hg := by
    rcases Set.mem_singleton_iff.mp hg with rfl
    exact unitary_mapsTo_unitSphere U

/-- State space of `ofRepeatedUnitary`. -/
@[simp]
theorem DiscreteTimeComplexSystem.ofRepeatedUnitary_stateSpace {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ))
    (hInit : initSet ⊆ unitSphere ι) :
    (DiscreteTimeComplexSystem.ofRepeatedUnitary U initSet hInit).stateSpace = unitSphere ι := by
  rfl

/-- Initial set of `ofRepeatedUnitary`. -/
@[simp]
theorem DiscreteTimeComplexSystem.ofRepeatedUnitary_initSet {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ))
    (hInit : initSet ⊆ unitSphere ι) :
    (DiscreteTimeComplexSystem.ofRepeatedUnitary U initSet hInit).initSet = initSet := by
  rfl

/-- Step map of `ofRepeatedUnitary`. -/
@[simp]
theorem DiscreteTimeComplexSystem.ofRepeatedUnitary_step {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ))
    (hInit : initSet ⊆ unitSphere ι) (t : ℕ) (z : ι → ℂ) :
    (DiscreteTimeComplexSystem.ofRepeatedUnitary U initSet hInit).step t z =
      (U : Matrix ι ι ℂ) *ᵥ z := by
  rfl

/-- Conversion of an alternating pair of unitary operations (`U₀` on even steps, `U₁` on odd
steps) into a discrete-time complex-space system. -/
def DiscreteTimeComplexSystem.ofAlternatingUnitaries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U₀ U₁ : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ)) (hInit : initSet ⊆ unitSphere ι) :
    DiscreteTimeComplexSystem ι where
  stateSpace := unitSphere ι
  initSet := initSet
  init_subset := hInit
  dynamics := {fun z ↦ (U₀ : Matrix ι ι ℂ) *ᵥ z, fun z ↦ (U₁ : Matrix ι ι ℂ) *ᵥ z}
  finite_dynamics := (Set.finite_singleton _).insert _
  step t := if Even t then fun z ↦ (U₀ : Matrix ι ι ℂ) *ᵥ z else fun z ↦ (U₁ : Matrix ι ι ℂ) *ᵥ z
  step_mem t := by
    by_cases h : Even t <;> simp [h]
  mapsTo g hg := by
    rcases hg with rfl | rfl
    · exact unitary_mapsTo_unitSphere U₀
    · exact unitary_mapsTo_unitSphere U₁

/-- State space of `ofAlternatingUnitaries`. -/
@[simp]
theorem DiscreteTimeComplexSystem.ofAlternatingUnitaries_stateSpace {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U₀ U₁ : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ))
    (hInit : initSet ⊆ unitSphere ι) :
    (DiscreteTimeComplexSystem.ofAlternatingUnitaries U₀ U₁ initSet hInit).stateSpace =
      unitSphere ι := by
  rfl

/-- Initial set of `ofAlternatingUnitaries`. -/
@[simp]
theorem DiscreteTimeComplexSystem.ofAlternatingUnitaries_initSet {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U₀ U₁ : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ))
    (hInit : initSet ⊆ unitSphere ι) :
    (DiscreteTimeComplexSystem.ofAlternatingUnitaries U₀ U₁ initSet hInit).initSet =
      initSet := by
  rfl

/-- Step map of `ofAlternatingUnitaries`. -/
@[simp]
theorem DiscreteTimeComplexSystem.ofAlternatingUnitaries_step {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U₀ U₁ : unitaryGroup ι ℂ) (initSet : Set (ι → ℂ))
    (hInit : initSet ⊆ unitSphere ι) (t : ℕ) (z : ι → ℂ) :
    (DiscreteTimeComplexSystem.ofAlternatingUnitaries U₀ U₁ initSet hInit).step t z =
      if Even t then (U₀ : Matrix ι ι ℂ) *ᵥ z else (U₁ : Matrix ι ι ℂ) *ᵥ z := by
  by_cases h : Even t <;> simp [DiscreteTimeComplexSystem.ofAlternatingUnitaries, h]

/-- Conversion of a `Cslib.Quantum.Circuit n` (a list of placed gates) into a discrete-time
complex-space system on `Fin n → Bool`, applying each gate matrix in order and then the
identity (`main.tex:192-198`). -/
noncomputable def DiscreteTimeComplexSystem.ofQuantumCircuit {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (initSet : Set ((Fin n → Bool) → ℂ)) (hInit : initSet ⊆ unitSphere (Fin n → Bool)) :
    DiscreteTimeComplexSystem (Fin n → Bool) :=
  DiscreteTimeComplexSystem.ofUnitarySequence
    (fun j : Fin C.length ↦ (C.get j).matrix) initSet hInit

/-- Running `ofQuantumCircuit C` for `C.length` steps agrees with `Cslib.Quantum.Circuit.eval`. -/
theorem trace_ofQuantumCircuit_eq_eval {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (initSet : Set ((Fin n → Bool) → ℂ)) (hInit : initSet ⊆ unitSphere (Fin n → Bool))
    (ψ : Cslib.Quantum.Qubits n) :
    (DiscreteTimeComplexSystem.ofQuantumCircuit C initSet hInit).trace ψ.ofLp C.length =
      (Cslib.Quantum.Circuit.eval C ψ).ofLp := by
  have haux : ∀ (m : ℕ) (hm : m ≤ C.length),
      (DiscreteTimeComplexSystem.ofQuantumCircuit C initSet hInit).trace ψ.ofLp m =
        (Cslib.Quantum.Circuit.eval (C.take m) ψ).ofLp := by
    intro m hm
    induction m with
    | zero =>
      simp [DiscreteTimeComplexSystem.ofQuantumCircuit, Cslib.Quantum.Circuit.eval_nil]
    | succ m ih =>
      have hm' : m < C.length := hm
      rw [DiscreteTimeComplexSystem.trace_succ, ih (Nat.le_of_lt hm')]
      rw [List.take_succ_eq_append_getElem hm', Cslib.Quantum.Circuit.eval_append,
        Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
      simp only [DiscreteTimeComplexSystem.ofQuantumCircuit,
        DiscreteTimeComplexSystem.ofUnitarySequence, hm', ↓reduceDIte]
      rw [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply]
      rfl
  simpa [List.take_length] using haux C.length le_rfl

/-! ### $k$-Inductive Hybrid Barrier Certificates (Theorem 1) -/

/-- A $k$-inductive hybrid barrier certificate (`main.tex:244-258`, Equations `(1a)`–`(1e)`) for
a discrete-time complex-space system `S` and unsafe set `unsafeSet`. -/
@[mk_iff]
structure IsKInductiveBarrierCertificate {ι : Type*}
    (S : DiscreteTimeComplexSystem ι) (unsafeSet : Set (ι → ℂ))
    (B : ℕ → (ι → ℂ) → ℝ) (k : ℕ) (ε γ d : ℝ) : Prop where
  /-- Positivity of the induction horizon `k ≥ 1`. -/
  k_pos : 1 ≤ k
  /-- Nonnegativity of the dynamics step increment `ε ≥ 0`. -/
  eps_nonneg : 0 ≤ ε
  /-- Nonnegativity of the time-switching increment `γ ≥ 0`. -/
  gamma_nonneg : 0 ≤ γ
  /-- Buffer separation `d > k (ε + γ)`. -/
  buffer_gt : (k : ℝ) * (ε + γ) < d
  /-- Equation `(1a)`: `B_0(z) ≤ 0` on `Z₀`. -/
  initial : ∀ z ∈ S.initSet, B 0 z ≤ 0
  /-- Equation `(1b)`: `B_t(z) ≥ d` on `Z_u` for all `t ≥ 0`. -/
  unsafe_ge : ∀ z ∈ unsafeSet, ∀ t : ℕ, d ≤ B t z
  /-- Equation `(1c)`: `B_t(f_t(z)) - B_t(z) ≤ ε` on `Z` for all `t ≥ 0`. -/
  diff : ∀ z ∈ S.stateSpace, ∀ t : ℕ, B t (S.step t z) - B t z ≤ ε
  /-- Equation `(1d)`: `B_{t+1}(z) - B_t(z) ≤ γ` on `Z` for all `t ≥ 0`. -/
  mode : ∀ z ∈ S.stateSpace, ∀ t : ℕ, B (t + 1) z - B t z ≤ γ
  /-- Equation `(1e)`: `B_{t+k}(f_{t+k-1}(...f_t(z))) - B_t(z) ≤ 0` for `t = r * k`. -/
  ind : ∀ z ∈ S.stateSpace, ∀ r : ℕ,
    B (r * k + k) (S.traceFrom (r * k) z k) - B (r * k) z ≤ 0

/-- Induction step along multiples of `k`: `B_{rk}(z_{rk}) ≤ B_0(z_0)` from Equation `(1e)`. -/
theorem IsKInductiveBarrierCertificate.barrier_mul_le_initial {ι : Type*}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {B : ℕ → (ι → ℂ) → ℝ} {k : ℕ} {ε γ d : ℝ}
    (hB : IsKInductiveBarrierCertificate S unsafeSet B k ε γ d)
    {z₀ : ι → ℂ} (hz₀ : z₀ ∈ S.initSet) (r : ℕ) :
    B (r * k) (S.trace z₀ (r * k)) ≤ B 0 z₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := hB.ind (S.trace z₀ (r * k)) (S.trace_mem_stateSpace hz₀ (r * k)) r
    have htr : S.traceFrom (r * k) (S.trace z₀ (r * k)) k = S.trace z₀ ((r + 1) * k) := by
      rw [← S.trace_add, Nat.add_mul, Nat.one_mul]
    rw [htr] at hstep
    have heq : r * k + k = (r + 1) * k := by ring
    rw [heq] at hstep
    linarith

/-- Single-window growth bound from Equations `(1c)` and `(1d)`:
`B_{t+m}(z_{t+m}) ≤ B_t(z_t) + m * (ε + γ)`. -/
theorem IsKInductiveBarrierCertificate.barrier_add_le {ι : Type*}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {B : ℕ → (ι → ℂ) → ℝ} {k : ℕ} {ε γ d : ℝ}
    (hB : IsKInductiveBarrierCertificate S unsafeSet B k ε γ d)
    {z₀ : ι → ℂ} (hz₀ : z₀ ∈ S.initSet) (t m : ℕ) :
    B (t + m) (S.trace z₀ (t + m)) ≤ B t (S.trace z₀ t) + (m : ℝ) * (ε + γ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : S.trace z₀ (t + m) ∈ S.stateSpace := S.trace_mem_stateSpace hz₀ (t + m)
    have hstep_mem : S.step (t + m) (S.trace z₀ (t + m)) ∈ S.stateSpace :=
      S.step_mem_stateSpace hmem (t + m)
    have hmode := hB.mode (S.step (t + m) (S.trace z₀ (t + m))) hstep_mem (t + m)
    have hdiff := hB.diff (S.trace z₀ (t + m)) hmem (t + m)
    have htr : S.trace z₀ (t + (m + 1)) = S.step (t + m) (S.trace z₀ (t + m)) := by
      rw [← Nat.add_assoc, S.trace_succ]
    rw [htr, ← Nat.add_assoc]
    push_cast
    linarith

/-- **Theorem 1** (`thm:timesafe`, `main.tex:244-283`): Existence of a $k$-inductive hybrid barrier
certificate guarantees safety of `S` with respect to `unsafeSet`. -/
theorem kInductiveBarrier_safe {ι : Type*}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {B : ℕ → (ι → ℂ) → ℝ} {k : ℕ} {ε γ d : ℝ}
    (hB : IsKInductiveBarrierCertificate S unsafeSet B k ε γ d) :
    S.IsSafe unsafeSet := by
  intro z₀ hz₀ T hUnsafe
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hB.k_pos
  set r := T / k
  set m := T % k
  have hT : T = r * k + m := by
    have hdiv := Nat.div_add_mod T k
    rw [Nat.mul_comm] at hdiv
    exact hdiv.symm
  have hm_lt : m < k := Nat.mod_lt T hk_pos
  have h_init : B 0 z₀ ≤ 0 := hB.initial z₀ hz₀
  have h_unsafe : d ≤ B T (S.trace z₀ T) := hB.unsafe_ge (S.trace z₀ T) hUnsafe T
  have h_ind : B (r * k) (S.trace z₀ (r * k)) ≤ B 0 z₀ := hB.barrier_mul_le_initial hz₀ r
  have h_win : B (r * k + m) (S.trace z₀ (r * k + m)) ≤
      B (r * k) (S.trace z₀ (r * k)) + (m : ℝ) * (ε + γ) :=
    hB.barrier_add_le hz₀ (r * k) m
  have hm_le : (m : ℝ) * (ε + γ) ≤ (k : ℝ) * (ε + γ) := by
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt hm_lt
    have heg : 0 ≤ ε + γ := add_nonneg hB.eps_nonneg hB.gamma_nonneg
    exact mul_le_mul_of_nonneg_right hmk heg
  rw [hT] at h_unsafe
  linarith [hB.buffer_gt]

/-- **Theorem 1** (`thm:timesafe`, `main.tex:244-260`) stated directly with explicit hypotheses
matching Equations `(1a)`–`(1e)` verbatim. -/
theorem theorem_kInductive_barrier_safe {ι : Type*}
    (S : DiscreteTimeComplexSystem ι) (unsafeSet : Set (ι → ℂ))
    (B : ℕ → (ι → ℂ) → ℝ) (k : ℕ) (ε γ d : ℝ)
    (hk : 1 ≤ k) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hd : (k : ℝ) * (ε + γ) < d)
    (hInit : ∀ z ∈ S.initSet, B 0 z ≤ 0)
    (hUnsafe : ∀ z ∈ unsafeSet, ∀ t : ℕ, d ≤ B t z)
    (hDiff : ∀ z ∈ S.stateSpace, ∀ t : ℕ, B t (S.step t z) - B t z ≤ ε)
    (hMode : ∀ z ∈ S.stateSpace, ∀ t : ℕ, B (t + 1) z - B t z ≤ γ)
    (hInd : ∀ z ∈ S.stateSpace, ∀ r : ℕ,
      B (r * k + k) (S.traceFrom (r * k) z k) - B (r * k) z ≤ 0) :
    S.IsSafe unsafeSet :=
  kInductiveBarrier_safe ⟨hk, hε, hγ, hd, hInit, hUnsafe, hDiff, hMode, hInd⟩

/-! ### Analysis and Repair of Remark 1 (`rmk:condimply`, `main.tex:284-291`) -/

/-- Counterexample to the literal claim in Remark 1 (`rmk:condimply`, `main.tex:288`):
for a time-varying barrier family `B` with `k = 1` and `γ = 0`, Equations `(1d)` and `(1e)`
do not imply Equation `(1c)` for any `ε ≥ 0`. Here we take the 1-dimensional unitary negation
system on the unit circle `S¹ ⊂ ℂ` with `B₀(z) = (ε + 1) ‖z - 1‖²` and `B_{t+1}(z) = 0`. -/
theorem remark_condimply_counterexample (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ (S : DiscreteTimeComplexSystem (Fin 1)) (B : ℕ → (Fin 1 → ℂ) → ℝ),
      (∀ z ∈ S.stateSpace, ∀ t : ℕ, B (t + 1) z - B t z ≤ 0) ∧
      (∀ z ∈ S.stateSpace, ∀ r : ℕ,
        B (r * 1 + 1) (S.traceFrom (r * 1) z 1) - B (r * 1) z ≤ 0) ∧
      ¬ (∀ z ∈ S.stateSpace, ∀ t : ℕ, B t (S.step t z) - B t z ≤ ε) := by
  let U : unitaryGroup (Fin 1) ℂ :=
    ⟨-(1 : Matrix (Fin 1) (Fin 1) ℂ), by
      rw [mem_unitaryGroup_iff]
      simp⟩
  let S : DiscreteTimeComplexSystem (Fin 1) :=
    DiscreteTimeComplexSystem.ofRepeatedUnitary U (unitSphere (Fin 1)) (Set.Subset.refl _)
  let B : ℕ → (Fin 1 → ℂ) → ℝ := fun t z ↦
    if t = 0 then (ε + 1) * ‖z 0 - 1‖ ^ 2 else 0
  refine ⟨S, B, ?_, ?_, ?_⟩
  · intro z _ t
    cases t with
    | zero =>
      simp only [B, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub]
      have : 0 ≤ (ε + 1) * ‖z 0 - 1‖ ^ 2 := by positivity
      linarith
    | succ t =>
      simp [B]
  · intro z _ r
    cases r with
    | zero =>
      simp only [B, Nat.zero_mul, Nat.zero_add, one_ne_zero, ↓reduceIte, zero_sub]
      have : 0 ≤ (ε + 1) * ‖z 0 - 1‖ ^ 2 := by positivity
      linarith
    | succ r =>
      simp [B]
  · intro hDiff
    let z₁ : Fin 1 → ℂ := fun _ ↦ 1
    have hz₁ : z₁ ∈ S.stateSpace := by
      simp [S, DiscreteTimeComplexSystem.ofRepeatedUnitary, unitSphere, z₁]
    have h0 := hDiff z₁ hz₁ 0
    have hstep : S.step 0 z₁ = fun _ ↦ (-1 : ℂ) := by
      ext i
      fin_cases i
      simp [S, DiscreteTimeComplexSystem.ofRepeatedUnitary, U, z₁, Matrix.mulVec, dotProduct]
    rw [hstep] at h0
    have hnorm : ‖(-1 : ℂ) - 1‖ = 2 := by
      have h1 : (-1 : ℂ) - 1 = (-2 : ℂ) := by ring
      rw [h1, norm_neg, Complex.norm_ofNat]
    simp only [B, ↓reduceIte, z₁, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, hnorm] at h0
    linarith

/-- Sharp repair of Remark 1 (`rmk:condimply`, `main.tex:288`): when `B` is time-invariant
(`B (t + 1) = B t`) and `k = 1`, Equation `(1e)` implies Equation `(1c)` for every `ε ≥ 0`. -/
theorem remark_condimply_of_timeInvariant {ι : Type*}
    {S : DiscreteTimeComplexSystem ι} {B : ℕ → (ι → ℂ) → ℝ}
    (hInv : ∀ t z, B (t + 1) z = B t z)
    (hInd : ∀ z ∈ S.stateSpace, ∀ r : ℕ,
      B (r * 1 + 1) (S.traceFrom (r * 1) z 1) - B (r * 1) z ≤ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ z ∈ S.stateSpace, ∀ t : ℕ, B t (S.step t z) - B t z ≤ ε := by
  intro z hz t
  have h := hInd z hz t
  simp only [Nat.mul_one, DiscreteTimeComplexSystem.traceFrom_succ,
    DiscreteTimeComplexSystem.traceFrom_zero, Nat.add_zero] at h
  rw [hInv t (S.step t z)] at h
  linarith

/-- For `k = 1`, Equations `(1a)`, `(1b)`, and `(1e)` with `d > 0` already guarantee safety
directly, without requiring Equations `(1c)` or `(1d)`. -/
theorem k_eq_one_safe_of_ind {ι : Type*}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {B : ℕ → (ι → ℂ) → ℝ} {d : ℝ} (hd : 0 < d)
    (hInit : ∀ z ∈ S.initSet, B 0 z ≤ 0)
    (hUnsafe : ∀ z ∈ unsafeSet, ∀ t : ℕ, d ≤ B t z)
    (hInd : ∀ z ∈ S.stateSpace, ∀ t : ℕ, B (t + 1) (S.step t z) - B t z ≤ 0) :
    S.IsSafe unsafeSet := by
  intro z₀ hz₀ t hU
  have hle : ∀ n : ℕ, B n (S.trace z₀ n) ≤ B 0 z₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hInd (S.trace z₀ n) (S.trace_mem_stateSpace hz₀ n) n
      rw [S.trace_succ]
      linarith
  have h0 := hInit z₀ hz₀
  have hu := hUnsafe (S.trace z₀ t) hU t
  linarith [hle t]

end Papers.arxiv_2408_07591
