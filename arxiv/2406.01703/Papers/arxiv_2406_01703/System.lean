module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Separation.Hausdorff

/-!
# Time-Delayed Kuramoto System on Digraphs, Well-Posedness, and Diameters

This module formalizes the time-delayed Kuramoto oscillator system on finite directed graphs,
global classical well-posedness via history-Lipschitz retarded functional differential equations,
phase and velocity diameters, complete frequency synchronization, and uniform velocity and
phase-lag bounds (Carty, Choi, Cicolani, and Pignotti, `arXiv:2406.01703v1`, Sections 1 and 2).

## Main declarations

* `Papers.«arxiv-2406.01703».IsNonnegDelayMatrix`, `IsKuramotoDelayMatrix`, `maxDelay`:
  nonnegative zero-diagonal delay matrices, positive-edge Kuramoto delay matrices, and the
  maximum communication delay `τ := max_{i, j} τ_{ij}`.
* `Papers.«arxiv-2406.01703».kuramotoRHS`, `IsKuramotoInitialData`, `IsKuramotoSolution`,
  `isKuramotoSolution_iff_isGlobalRetardedSol`, `isRetardedLipschitz_kuramotoRHS`,
  `existsUnique_kuramotoSolution`, `kuramotoVel`: the delayed Kuramoto vector field, initial
  history regularity, global classical solutions, history-Lipschitz well-posedness, and
  instantaneous oscillator velocities (`ω_i(0) := lim_{t → 0^-} deriv (θ i) t`).
* `Papers.«arxiv-2406.01703».phaseDiam`, `velDiam`, `natFreqDiam`, `initPhaseDiam`,
  `initVelDiam`, `IsCompleteFreqSync`: phase and velocity diameters `d_θ(t)`, `d_ω(t)`, natural
  frequency spread `D(Ω)`, initial diameters `D_θ(0)` and `D_ω(0)`, and complete frequency
  synchronization (`\lim_{t \to \infty} d_ω(t) = 0`).
* `Papers.«arxiv-2406.01703».velBound`, `abs_vel_le_velBound`, `abs_phase_sub_le`,
  `abs_delayed_phase_sub_le_of_le`, `abs_delayed_phase_sub_le_of_init`: uniform velocity bound
  `R_ω := max_i |Ω_i| + κ` and delayed phase-difference estimates.

## Source correspondence

* Section 1: time-delayed Kuramoto system on a digraph, initial data `θ_i^0`, maximum delay
  `τ := max_{i, j} τ_{ij}`, left-limit initial velocity `ω_i(0) = lim_{t → 0^-} \dot{θ}_i(t)`,
  diameters `d_θ(t)`, `d_ω(t)`, `D(Ω)`, `D_θ(0)`, `D_ω(0)`, and Definition 1.1
  (`\label{def_sync}`).
* Section 2: uniform velocity bound `R_ω` (`\eqref{erre}`–`\eqref{bound_velocities}`) and
  phase-lag estimates `|\theta_j(t - \tau_{ij}) - \theta_j(t)| \le R_\omega \tau`.

-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

/-! ### Delay Matrices and Maximum Delay -/

/-- A delay matrix `τMat` is nonnegative with zero self-delays if `τMat i i = 0` for all `i`
and `0 ≤ τMat i j` for all `i, j`. -/
def IsNonnegDelayMatrix {N : ℕ} (τMat : Fin N → Fin N → ℝ) : Prop :=
  (∀ i, τMat i i = 0) ∧ (∀ i j, 0 ≤ τMat i j)

/-- Definitional unfolding of `IsNonnegDelayMatrix`. -/
theorem isNonnegDelayMatrix_def {N : ℕ} (τMat : Fin N → Fin N → ℝ) :
    IsNonnegDelayMatrix τMat = ((∀ i, τMat i i = 0) ∧ (∀ i j, 0 ≤ τMat i j)) :=
  rfl

/-- Equivalent characterization of `IsNonnegDelayMatrix`. -/
@[grind =]
theorem isNonnegDelayMatrix_iff {N : ℕ} (τMat : Fin N → Fin N → ℝ) :
    IsNonnegDelayMatrix τMat ↔ (∀ i, τMat i i = 0) ∧ (∀ i j, 0 ≤ τMat i j) :=
  Iff.rfl

/-- A delay matrix `τMat` is a valid Kuramoto delay matrix for digraph `G` if it has zero
diagonal, nonnegative entries, and strictly positive delays `0 < τMat i j` along every directed
edge `G.Adj i j`. -/
def IsKuramotoDelayMatrix {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ) : Prop :=
  IsNonnegDelayMatrix τMat ∧ (∀ i j, G.Adj i j → 0 < τMat i j)

/-- Definitional unfolding of `IsKuramotoDelayMatrix`. -/
theorem isKuramotoDelayMatrix_def {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ) :
    IsKuramotoDelayMatrix G τMat =
      (IsNonnegDelayMatrix τMat ∧ (∀ i j, G.Adj i j → 0 < τMat i j)) :=
  rfl

/-- Equivalent characterization of `IsKuramotoDelayMatrix`. -/
@[grind =]
theorem isKuramotoDelayMatrix_iff {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ) :
    IsKuramotoDelayMatrix G τMat ↔
      IsNonnegDelayMatrix τMat ∧ (∀ i j, G.Adj i j → 0 < τMat i j) :=
  Iff.rfl

/-- Maximum communication time delay `τ := max_{i, j} τ_{ij}` across all pairs `(i, j)` (and `0`
when `N = 0`). -/
noncomputable def maxDelay {N : ℕ} (τMat : Fin N → Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
      fun p => τMat p.1 p.2
  else 0

/-- Supremum characterization of `maxDelay` when `Fin N` is nonempty. -/
theorem maxDelay_def {N : ℕ} [Nonempty (Fin N)] (τMat : Fin N → Fin N → ℝ) :
    maxDelay τMat =
      (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty fun p => τMat p.1 p.2 := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [maxDelay, dite_eq_left hN]

/-- Every pairwise communication delay `τMat i j` is bounded above by `maxDelay τMat`. -/
theorem le_maxDelay {N : ℕ} (τMat : Fin N → Fin N → ℝ) (i j : Fin N) :
    τMat i j ≤ maxDelay τMat := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [maxDelay_def]
  exact Finset.le_sup' (fun p : Fin N × Fin N => τMat p.1 p.2) (Finset.mem_univ (i, j))

/-- The maximum delay `maxDelay τMat` is nonnegative for any nonnegative delay matrix. -/
theorem maxDelay_nonneg {N : ℕ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) :
    0 ≤ maxDelay τMat := by
  by_cases hN : 0 < N
  · let i : Fin N := ⟨0, hN⟩
    exact (hτ.2 i i).trans (le_maxDelay τMat i i)
  · rw [maxDelay, dite_eq_right hN]

/-- Upper bound criterion for `maxDelay τMat`. -/
theorem maxDelay_le {N : ℕ} {τMat : Fin N → Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, τMat i j ≤ C) : maxDelay τMat ≤ C := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [maxDelay_def]
    exact Finset.sup'_le _ _ fun p _ => h p.1 p.2
  · rw [maxDelay, dite_eq_right hN]
    exact hC

/-- When `Fin N` is nonempty, `maxDelay τMat` is attained at some pair `(i, j)`. -/
theorem exists_eq_maxDelay {N : ℕ} [Nonempty (Fin N)] (τMat : Fin N → Fin N → ℝ) :
    ∃ i j : Fin N, maxDelay τMat = τMat i j := by
  rw [maxDelay_def]
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin N × Fin N => τMat p.1 p.2)
  exact ⟨p.1, p.2, hp⟩

/-- For a strongly connected digraph with `2 ≤ N` and a valid Kuramoto delay matrix,
`maxDelay τMat` is strictly positive. -/
theorem maxDelay_pos_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    {τMat : Fin N → Fin N → ℝ} (hN : 2 ≤ N) (hG : G.IsStronglyConnected)
    (hτ : IsKuramotoDelayMatrix G τMat) : 0 < maxDelay τMat := by
  let i : Fin N := ⟨0, by omega⟩
  obtain ⟨j, -, hadj⟩ := exists_inEdge_of_isStronglyConnected hG hN i
  exact (hτ.2 j i hadj).trans_le (le_maxDelay τMat j i)

/-! ### Kuramoto ODE, Initial Data, Classical Solutions, Well-Posedness, and Velocity -/

/-- Right-hand side vector field of the time-delayed Kuramoto system on digraph `G` evaluated on
a history segment `ψ : ℝ → Fin N → ℝ`. -/
noncomputable def kuramotoRHS {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (ψ : ℝ → Fin N → ℝ) (i : Fin N) : ℝ :=
  Ω i + (κ / (N - 1)) *
    ∑ j : Fin N, if j ≠ i then adjIndicator G i j * Real.sin (ψ (-(τMat i j)) j - ψ 0 i) else 0

/-- Definitional unfolding of `kuramotoRHS`. -/
theorem kuramotoRHS_def {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (ψ : ℝ → Fin N → ℝ) (i : Fin N) :
    kuramotoRHS G Ω κ τMat ψ i =
      Ω i + (κ / (N - 1)) *
        ∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (ψ (-(τMat i j)) j - ψ 0 i) else 0 :=
  rfl

/-- Evaluation of `kuramotoRHS` along the history segment of a phase trajectory `θ` at time `t`. -/
@[simp]
theorem kuramotoRHS_historySegment {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (t : ℝ) (i : Fin N) :
    kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i =
      Ω i + (κ / (N - 1)) *
        ∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0 := by
  simp [kuramotoRHS, ODE.historySegment_apply, sub_eq_add_neg]

/-- Regularity predicate for initial histories `θ₀` on `[-τ, 0]`: each `θ₀ i` belongs to
`C^1_b(-τ, 0) ∩ C[-τ, 0]` and `deriv (θ₀ i)` admits a finite left-hand limit at `0`. -/
def IsKuramotoInitialData {N : ℕ} (τ : ℝ) (θ₀ : Fin N → ℝ → ℝ) : Prop :=
  (∀ i, ContinuousOn (θ₀ i) (Set.Icc (-τ) 0)) ∧
    (∀ i, DifferentiableOn ℝ (θ₀ i) (Set.Ioo (-τ) 0)) ∧
    (∀ i, BddAbove (Set.range fun s : Set.Ioo (-τ) 0 => |deriv (θ₀ i) s|)) ∧
    (∀ i, ∃ l : ℝ, Filter.Tendsto (deriv (θ₀ i)) (nhdsWithin 0 (Set.Iio 0)) (nhds l))

/-- Definitional unfolding of `IsKuramotoInitialData`. -/
theorem isKuramotoInitialData_def {N : ℕ} (τ : ℝ) (θ₀ : Fin N → ℝ → ℝ) :
    IsKuramotoInitialData τ θ₀ =
      ((∀ i, ContinuousOn (θ₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, DifferentiableOn ℝ (θ₀ i) (Set.Ioo (-τ) 0)) ∧
        (∀ i, BddAbove (Set.range fun s : Set.Ioo (-τ) 0 => |deriv (θ₀ i) s|)) ∧
        (∀ i, ∃ l : ℝ, Filter.Tendsto (deriv (θ₀ i)) (nhdsWithin 0 (Set.Iio 0)) (nhds l))) :=
  rfl

/-- Equivalent characterization of `IsKuramotoInitialData`. -/
@[grind =]
theorem isKuramotoInitialData_iff {N : ℕ} (τ : ℝ) (θ₀ : Fin N → ℝ → ℝ) :
    IsKuramotoInitialData τ θ₀ ↔
      (∀ i, ContinuousOn (θ₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, DifferentiableOn ℝ (θ₀ i) (Set.Ioo (-τ) 0)) ∧
        (∀ i, BddAbove (Set.range fun s : Set.Ioo (-τ) 0 => |deriv (θ₀ i) s|)) ∧
        (∀ i, ∃ l : ℝ, Filter.Tendsto (deriv (θ₀ i)) (nhdsWithin 0 (Set.Iio 0)) (nhds l)) :=
  Iff.rfl

/-- Constant initial phase functions satisfy `IsKuramotoInitialData`. -/
theorem isKuramotoInitialData_const {N : ℕ} (τ : ℝ) (c : Fin N → ℝ) :
    IsKuramotoInitialData τ (fun i _ => c i) := by
  refine ⟨fun _ => continuousOn_const, fun i => differentiableOn_const (c i), fun i => ?_, ?_⟩
  · refine ⟨0, fun y ⟨s, hs⟩ => ?_⟩
    simp [← hs]
  · intro i
    refine ⟨0, ?_⟩
    have hzero : deriv (fun _ : ℝ => c i) = 0 := by
      ext x
      exact deriv_const x (c i)
    rw [hzero]
    exact tendsto_const_nhds

/-- Global classical solution predicate for the time-delayed Kuramoto system on digraph `G` with
initial history `θ₀`: `θ` agrees with `θ₀` on `[-τ, 0]`, is continuous on `[-τ, ∞)`, solves the
delayed Kuramoto ODE on `(0, ∞)`, and has right-hand derivative at `0`. -/
def IsKuramotoSolution {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (θ₀ θ : Fin N → ℝ → ℝ) : Prop :=
  let τ := maxDelay τMat
  (∀ i, Set.EqOn (θ i) (θ₀ i) (Set.Icc (-τ) 0)) ∧
    (∀ i, ContinuousOn (θ i) (Set.Ici (-τ))) ∧
    (∀ i, ∀ t > 0,
      HasDerivAt (θ i)
        (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i) t) ∧
    (∀ i,
      HasDerivWithinAt (θ i)
        (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) 0) i) (Set.Ici 0) 0)

/-- Definitional unfolding of `IsKuramotoSolution`. -/
theorem isKuramotoSolution_def {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (θ₀ θ : Fin N → ℝ → ℝ) :
    IsKuramotoSolution G Ω κ τMat θ₀ θ =
      (let τ := maxDelay τMat
      (∀ i, Set.EqOn (θ i) (θ₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ContinuousOn (θ i) (Set.Ici (-τ))) ∧
        (∀ i, ∀ t > 0,
          HasDerivAt (θ i)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i) t) ∧
        (∀ i,
          HasDerivWithinAt (θ i)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) 0) i)
            (Set.Ici 0) 0)) :=
  rfl

/-- Equivalent characterization of `IsKuramotoSolution`. -/
@[grind =]
theorem isKuramotoSolution_iff {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (θ₀ θ : Fin N → ℝ → ℝ) :
    IsKuramotoSolution G Ω κ τMat θ₀ θ ↔
      (∀ i, Set.EqOn (θ i) (θ₀ i) (Set.Icc (-maxDelay τMat) 0)) ∧
        (∀ i, ContinuousOn (θ i) (Set.Ici (-maxDelay τMat))) ∧
        (∀ i, ∀ t > 0,
          HasDerivAt (θ i)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i) t) ∧
        (∀ i,
          HasDerivWithinAt (θ i)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) 0) i)
            (Set.Ici 0) 0) :=
  Iff.rfl

/-- Initial-history agreement on `[-maxDelay τMat, 0]` for a Kuramoto solution. -/
theorem IsKuramotoSolution.eqOn {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) :
    Set.EqOn (θ i) (θ₀ i) (Set.Icc (-maxDelay τMat) 0) :=
  hsol.1 i

/-- Global continuity on `[-maxDelay τMat, ∞)` for a Kuramoto solution. -/
theorem IsKuramotoSolution.continuousOn {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) :
    ContinuousOn (θ i) (Set.Ici (-maxDelay τMat)) :=
  hsol.2.1 i

/-- Classical derivative at any strictly positive time `t > 0` for a Kuramoto solution. -/
theorem IsKuramotoSolution.hasDerivAt {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (θ i)
      (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i) t :=
  hsol.2.2.1 i t ht

/-- Forward right-hand derivative at `t = 0` for a Kuramoto solution. -/
theorem IsKuramotoSolution.hasDerivWithinAt_zero {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) :
    HasDerivWithinAt (θ i)
      (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) 0) i) (Set.Ici 0) 0 :=
  hsol.2.2.2 i

/-- Forward derivative within `[0, ∞)` at any `t ≥ 0` for a Kuramoto solution. -/
theorem IsKuramotoSolution.hasDerivWithinAt {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (θ i)
      (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i) (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hsol.hasDerivWithinAt_zero i
  · exact (hsol.hasDerivAt i t ht_pos).hasDerivWithinAt

private lemma hasDerivWithinAt_pi {N : ℕ} {Φ : ℝ → Fin N → ℝ} {Φ' : Fin N → ℝ}
    {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt Φ Φ' s x ↔ ∀ i, HasDerivWithinAt (fun t => Φ t i) (Φ' i) s x := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  rw [hasFDerivWithinAt_pi']
  refine forall_congr' fun i => ?_
  have hclm :
      ContinuousLinearMap.proj i ∘SL ContinuousLinearMap.toSpanSingleton ℝ Φ' =
        ContinuousLinearMap.toSpanSingleton ℝ (Φ' i) := by
    ext
    simp
  rw [hclm]

/-- Equivalence between `IsKuramotoSolution` and `ODE.IsGlobalRetardedSol` on `Fin N → ℝ`. -/
theorem isKuramotoSolution_iff_isGlobalRetardedSol {N : ℕ} (G : Digraph (Fin N))
    (Ω : Fin N → ℝ) (κ : ℝ) (τMat : Fin N → Fin N → ℝ) (θ₀ θ : Fin N → ℝ → ℝ) :
    IsKuramotoSolution G Ω κ τMat θ₀ θ ↔
      ODE.IsGlobalRetardedSol (maxDelay τMat) (kuramotoRHS G Ω κ τMat)
        (fun s i => θ₀ i s) (fun s i => θ i s) := by
  rw [isKuramotoSolution_iff, ODE.isGlobalRetardedSol_iff]
  have heq_iff :
      (∀ i, Set.EqOn (θ i) (θ₀ i) (Set.Icc (-maxDelay τMat) 0)) ↔
        Set.EqOn (fun s i => θ i s) (fun s i => θ₀ i s) (Set.Icc (-maxDelay τMat) 0) :=
    ⟨fun h s hs => funext fun i => h i hs, fun h i s hs => congrFun (h hs) i⟩
  have hcont_iff :
      (∀ i, ContinuousOn (θ i) (Set.Ici (-maxDelay τMat))) ↔
        ContinuousOn (fun s i => θ i s) (Set.Ici (-maxDelay τMat)) :=
    continuousOn_pi.symm
  have hderiv_iff :
      ((∀ i, ∀ t > 0,
          HasDerivAt (θ i)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t) i) t) ∧
        (∀ i,
          HasDerivWithinAt (θ i)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) 0) i)
            (Set.Ici 0) 0)) ↔
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s i => θ i s)
            (kuramotoRHS G Ω κ τMat (ODE.historySegment (fun s j => θ j s) t))
            (Set.Ici 0) t) := by
    constructor
    · rintro ⟨hpos, hzero⟩ t ht
      rw [hasDerivWithinAt_pi]
      intro i
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact hzero i
      · exact (hpos i t ht_pos).hasDerivWithinAt
    · intro h
      refine ⟨fun i t ht => ?_, fun i => ?_⟩
      · exact ((hasDerivWithinAt_pi.mp (h t ht.le)) i).hasDerivAt (Ici_mem_nhds ht)
      · exact (hasDerivWithinAt_pi.mp (h 0 le_rfl)) i
  tauto

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun _ _ => Real.differentiableAt_sin)
      (fun z _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
      (Set.mem_univ y) (Set.mem_univ x)).trans_eq (one_mul _)

/-- For `2 ≤ N` and a nonnegative delay matrix `τMat`, `kuramotoRHS G Ω κ τMat` is
history-Lipschitz with delay `maxDelay τMat` and Lipschitz constant `2 * |κ|`. -/
theorem isRetardedLipschitz_kuramotoRHS {N : ℕ} (hN : 2 ≤ N) (G : Digraph (Fin N))
    (Ω : Fin N → ℝ) (κ : ℝ) {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) :
    ODE.IsRetardedLipschitz (kuramotoRHS G Ω κ τMat) (maxDelay τMat) (2 * |κ|) := by
  let τ := maxDelay τMat
  refine ⟨by positivity, fun φ₁ φ₂ hφ₁ hφ₂ => ?_⟩
  have hsup_nonneg : 0 ≤ ODE.historySupNorm τ (φ₁ - φ₂) := ODE.historySupNorm_nonneg _ _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hsup_nonneg)]
  intro i
  rw [Real.norm_eq_abs]
  have hterm : ∀ j : Fin N,
      |(if j ≠ i then adjIndicator G i j * Real.sin (φ₁ (-(τMat i j)) j - φ₁ 0 i) else 0) -
        (if j ≠ i then adjIndicator G i j * Real.sin (φ₂ (-(τMat i j)) j - φ₂ 0 i) else 0)| ≤
        if j ≠ i then 2 * ODE.historySupNorm τ (φ₁ - φ₂) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte, ← mul_sub, abs_mul]
      have hadj_abs : |adjIndicator G i j| ≤ 1 :=
        abs_le.mpr ⟨by linarith [adjIndicator_nonneg G i j], adjIndicator_le_one G i j⟩
      have hsin_le :
          |Real.sin (φ₁ (-(τMat i j)) j - φ₁ 0 i) - Real.sin (φ₂ (-(τMat i j)) j - φ₂ 0 i)| ≤
            |(φ₁ (-(τMat i j)) j - φ₁ 0 i) - (φ₂ (-(τMat i j)) j - φ₂ 0 i)| :=
        abs_sin_sub_sin_le _ _
      have harg_eq :
          (φ₁ (-(τMat i j)) j - φ₁ 0 i) - (φ₂ (-(τMat i j)) j - φ₂ 0 i) =
            (φ₁ - φ₂) (-(τMat i j)) j - (φ₁ - φ₂) 0 i := by
        simp only [Pi.sub_apply]
        ring
      have hmem1 : -(τMat i j) ∈ Set.Icc (-τ) 0 :=
        ⟨neg_le_neg (le_maxDelay τMat i j), neg_nonpos.mpr (hτ.2 i j)⟩
      have hmem2 : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨neg_nonpos.mpr (maxDelay_nonneg hτ), le_rfl⟩
      have hn1 : |(φ₁ - φ₂) (-(τMat i j)) j| ≤ ODE.historySupNorm τ (φ₁ - φ₂) :=
        (norm_le_pi_norm ((φ₁ - φ₂) (-(τMat i j))) j).trans
          (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) hmem1)
      have hn2 : |(φ₁ - φ₂) 0 i| ≤ ODE.historySupNorm τ (φ₁ - φ₂) :=
        (norm_le_pi_norm ((φ₁ - φ₂) 0) i).trans
          (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) hmem2)
      have harg_le :
          |(φ₁ (-(τMat i j)) j - φ₁ 0 i) - (φ₂ (-(τMat i j)) j - φ₂ 0 i)| ≤
            2 * ODE.historySupNorm τ (φ₁ - φ₂) := by
        rw [harg_eq]
        exact (abs_sub _ _).trans (by linarith)
      calc
        |adjIndicator G i j| *
            |Real.sin (φ₁ (-(τMat i j)) j - φ₁ 0 i) - Real.sin (φ₂ (-(τMat i j)) j - φ₂ 0 i)|
            ≤ 1 * (2 * ODE.historySupNorm τ (φ₁ - φ₂)) :=
              mul_le_mul hadj_abs (hsin_le.trans harg_le) (abs_nonneg _) zero_le_one
        _ = 2 * ODE.historySupNorm τ (φ₁ - φ₂) := one_mul _
  have hsum_le :
      |∑ j : Fin N,
          ((if j ≠ i then adjIndicator G i j * Real.sin (φ₁ (-(τMat i j)) j - φ₁ 0 i) else 0) -
           (if j ≠ i then adjIndicator G i j * Real.sin (φ₂ (-(τMat i j)) j - φ₂ 0 i) else 0))| ≤
        ((N - 1 : ℕ) : ℝ) * (2 * ODE.historySupNorm τ (φ₁ - φ₂)) := by
    calc
      |∑ j : Fin N, _|
          ≤ ∑ j : Fin N,
              |(if j ≠ i then
                  adjIndicator G i j * Real.sin (φ₁ (-(τMat i j)) j - φ₁ 0 i) else 0) -
                (if j ≠ i then
                  adjIndicator G i j * Real.sin (φ₂ (-(τMat i j)) j - φ₂ 0 i) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, if j ≠ i then 2 * ODE.historySupNorm τ (φ₁ - φ₂) else 0 :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ _j ∈ Finset.univ.erase i, (2 * ODE.historySupNorm τ (φ₁ - φ₂)) := by
            rw [← Finset.sum_filter]
            congr 1
            ext j
            simp [Finset.mem_erase, and_comm]
      _ = ((N - 1 : ℕ) : ℝ) * (2 * ODE.historySupNorm τ (φ₁ - φ₂)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, nsmul_eq_mul]
  have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - 1)
  have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  calc
    |kuramotoRHS G Ω κ τMat φ₁ i - kuramotoRHS G Ω κ τMat φ₂ i|
        = |(κ / ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin N,
            ((if j ≠ i then adjIndicator G i j * Real.sin (φ₁ (-(τMat i j)) j - φ₁ 0 i) else 0) -
             (if j ≠ i then
                adjIndicator G i j * Real.sin (φ₂ (-(τMat i j)) j - φ₂ 0 i) else 0))| := by
          simp only [kuramotoRHS, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
            hNm1]
    _ = (|κ| / ((N - 1 : ℕ) : ℝ)) * |∑ j : Fin N, _| := by
          rw [abs_mul, abs_div, abs_of_pos hden_pos]
    _ ≤ (|κ| / ((N - 1 : ℕ) : ℝ)) *
          (((N - 1 : ℕ) : ℝ) * (2 * ODE.historySupNorm τ (φ₁ - φ₂))) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg (abs_nonneg κ) hden_pos.le)
    _ = 2 * |κ| * ODE.historySupNorm τ (φ₁ - φ₂) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
          ring

/-- Global uniqueness of Kuramoto solutions on `[-maxDelay τMat, ∞)` when initial histories agree
on `[-maxDelay τMat, 0]`. -/
theorem eqOn_of_isKuramotoSolution {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀₁ θ₀₂ θ₁ θ₂ : Fin N → ℝ → ℝ}
    (h₁ : IsKuramotoSolution G Ω κ τMat θ₀₁ θ₁)
    (h₂ : IsKuramotoSolution G Ω κ τMat θ₀₂ θ₂)
    (hinit : ∀ i, Set.EqOn (θ₀₁ i) (θ₀₂ i) (Set.Icc (-maxDelay τMat) 0)) :
    ∀ i, Set.EqOn (θ₁ i) (θ₂ i) (Set.Ici (-maxDelay τMat)) := by
  have heq := ODE.eqOn_of_isGlobalRetardedSol (maxDelay_nonneg hτ)
    (isRetardedLipschitz_kuramotoRHS hN G Ω κ hτ)
    ((isKuramotoSolution_iff_isGlobalRetardedSol G Ω κ τMat θ₀₁ θ₁).mp h₁)
    ((isKuramotoSolution_iff_isGlobalRetardedSol G Ω κ τMat θ₀₂ θ₂).mp h₂)
    (fun s hs => funext fun i => hinit i hs)
  intro i s hs
  exact congrFun (heq hs) i

/-- **Global existence and uniqueness** for the time-delayed Kuramoto system on digraph `G`:
for `2 ≤ N`, a nonnegative delay matrix `τMat`, and continuous initial histories `θ₀` on
`[-maxDelay τMat, 0]`, there exists a global classical solution `θ`, unique on
`[-maxDelay τMat, ∞)`. -/
theorem existsUnique_kuramotoSolution {N : ℕ} (hN : 2 ≤ N) (G : Digraph (Fin N))
    (Ω : Fin N → ℝ) (κ : ℝ) {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ : Fin N → ℝ → ℝ} (hθ₀ : ∀ i, ContinuousOn (θ₀ i) (Set.Icc (-maxDelay τMat) 0)) :
    ∃ θ : Fin N → ℝ → ℝ, IsKuramotoSolution G Ω κ τMat θ₀ θ ∧
      ∀ θ' : Fin N → ℝ → ℝ, IsKuramotoSolution G Ω κ τMat θ₀ θ' →
        ∀ i, Set.EqOn (θ' i) (θ i) (Set.Ici (-maxDelay τMat)) := by
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz
    (maxDelay_nonneg hτ) (isRetardedLipschitz_kuramotoRHS hN G Ω κ hτ) (continuousOn_pi.mpr hθ₀)
  let θ : Fin N → ℝ → ℝ := fun i s => x s i
  have hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ :=
    (isKuramotoSolution_iff_isGlobalRetardedSol G Ω κ τMat θ₀ θ).mpr hx
  refine ⟨θ, hsol, fun θ' hsol' => ?_⟩
  exact eqOn_of_isKuramotoSolution hN hτ hsol' hsol (fun _ => Set.eqOn_refl _ _)

/-- Instantaneous oscillator velocity `ω_i(t)`: defined at `t = 0` as the left-hand limit
`lim_{s → 0^-} deriv (θ i) s` and for `t ≠ 0` as `deriv (θ i) t`. -/
noncomputable def kuramotoVel {N : ℕ} (θ : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  if t = 0 then Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (deriv (θ i)) else deriv (θ i) t

/-- Definitional unfolding of `kuramotoVel`. -/
theorem kuramotoVel_def {N : ℕ} (θ : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    kuramotoVel θ i t =
      if t = 0 then Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (deriv (θ i)) else deriv (θ i) t :=
  rfl

/-- Velocity at `t = 0` equals `Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (deriv (θ i))`. -/
@[simp]
theorem kuramotoVel_zero {N : ℕ} (θ : Fin N → ℝ → ℝ) (i : Fin N) :
    kuramotoVel θ i 0 = Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (deriv (θ i)) := by
  simp [kuramotoVel]

/-- When `θ i` agrees with `θ₀ i` on `[-τ, 0]` for `0 < τ` and `deriv (θ₀ i)` converges to `l` as
`s → 0^-`, `kuramotoVel θ i 0 = l`. -/
theorem kuramotoVel_zero_eq_of_tendsto {N : ℕ} {θ₀ θ : Fin N → ℝ → ℝ} {τ l : ℝ} (hτ : 0 < τ)
    (i : Fin N) (heq : Set.EqOn (θ i) (θ₀ i) (Set.Icc (-τ) 0))
    (htend : Filter.Tendsto (deriv (θ₀ i)) (nhdsWithin 0 (Set.Iio 0)) (nhds l)) :
    kuramotoVel θ i 0 = l := by
  rw [kuramotoVel_zero]
  have hev : deriv (θ i) =ᶠ[nhdsWithin 0 (Set.Iio 0)] deriv (θ₀ i) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hτ)] with s hs hs_neg
    have hnhds : θ i =ᶠ[nhds s] θ₀ i :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs hs_neg) fun u hu => heq ⟨hu.1.le, hu.2.le⟩
    exact hnhds.deriv_eq
  exact (htend.congr' hev.symm).limUnder_eq

/-- For any `t ≠ 0`, `kuramotoVel θ i t` equals `deriv (θ i) t`. -/
theorem kuramotoVel_of_ne_zero {N : ℕ} (θ : Fin N → ℝ → ℝ) (i : Fin N)
    {t : ℝ} (ht : t ≠ 0) : kuramotoVel θ i t = deriv (θ i) t := by
  simp [kuramotoVel, ht]

/-- Kuramoto velocity equation at any strictly positive time `t > 0`. -/
theorem kuramotoVel_of_pos {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N)
    {t : ℝ} (ht : 0 < t) :
    kuramotoVel θ i t =
      Ω i + (κ / (N - 1)) *
        ∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0 := by
  rw [kuramotoVel_of_ne_zero θ i ht.ne', (hsol.hasDerivAt i t ht).deriv,
    kuramotoRHS_historySegment]

/-- For any `t > 0`, `θ i` has derivative `kuramotoVel θ i t` at `t`. -/
theorem hasDerivAt_kuramotoVel {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (θ i) (kuramotoVel θ i t) t := by
  have hd := hsol.hasDerivAt i t ht
  exact hd.congr_deriv (by rw [kuramotoVel_of_ne_zero θ i ht.ne', hd.deriv])

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of the Kuramoto velocity `kuramotoVel θ i` on `(0, ∞)`. -/
theorem continuousOn_kuramotoVel_Ioi {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) :
    ContinuousOn (kuramotoVel θ i) (Set.Ioi 0) := by
  let rhs : ℝ → ℝ := fun t =>
    Ω i + (κ / (N - 1)) *
      ∑ j : Fin N,
        if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0
  have hcont : ContinuousOn rhs (Set.Ioi 0) := by
    refine continuousOn_const.add (continuousOn_const.mul
      (continuousOn_sum Finset.univ fun j _ => ?_))
    by_cases hji : j = i
    · subst hji
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact continuousOn_const
    · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
      have hmap1 : MapsTo (fun t : ℝ => t - τMat i j) (Set.Ioi 0) (Set.Ici (-maxDelay τMat)) := by
        intro t ht
        simp only [Set.mem_Ioi, Set.mem_Ici] at ht ⊢
        linarith [le_maxDelay τMat i j]
      have hmap2 : MapsTo (fun t : ℝ => t) (Set.Ioi 0) (Set.Ici (-maxDelay τMat)) := by
        intro t ht
        simp only [Set.mem_Ioi, Set.mem_Ici] at ht ⊢
        linarith [maxDelay_nonneg hτ]
      have hc1 : ContinuousOn (fun t => θ j (t - τMat i j)) (Set.Ioi 0) :=
        (hsol.continuousOn j).comp (continuous_id.sub continuous_const).continuousOn hmap1
      have hc2 : ContinuousOn (θ i) (Set.Ioi 0) := (hsol.continuousOn i).mono hmap2
      exact continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (hc1.sub hc2))
  exact hcont.congr fun t ht => kuramotoVel_of_pos hsol i ht

/-- Continuity of the Kuramoto velocity `kuramotoVel θ i` on `[a, ∞)` for any `a > 0`. -/
theorem continuousOn_kuramotoVel_Ici_of_pos {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (i : Fin N) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (kuramotoVel θ i) (Set.Ici a) :=
  (continuousOn_kuramotoVel_Ioi hτ hsol i).mono (Set.Ici_subset_Ioi.mpr ha)

/-! ### Phase and Velocity Diameters and Complete Frequency Synchronization -/

private lemma continuousOn_finset_sup' {α : Type*} {s : Finset α}
    (hs : s.Nonempty) {f : α → ℝ → ℝ} {u : Set ℝ}
    (hf : ∀ a ∈ s, ContinuousOn (f a) u) :
    ContinuousOn (fun t => s.sup' hs fun a => f a t) u := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    simp_rw [Finset.sup'_cons hs']
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

/-- Continuity of the time-dependent diameter `t ↦ vecDiam (fun i => x i t)` on `s` when each
coordinate trajectory `x i` is continuous on `s`. -/
theorem continuousOn_vecDiam {N : ℕ} {x : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ i, ContinuousOn (x i) s) :
    ContinuousOn (fun t => vecDiam (fun i => x i t)) s := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have heq : (fun t => vecDiam (fun i => x i t)) =
        fun t => (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty
          fun p => |x p.1 t - x p.2 t| := by
      ext t
      exact vecDiam_def (fun i => x i t)
    rw [heq]
    exact continuousOn_finset_sup' Finset.univ_nonempty fun p _ => ((hx p.1).sub (hx p.2)).abs
  · have heq : (fun t => vecDiam (fun i => x i t)) = fun _ => 0 :=
      funext fun _ => dite_eq_right hN
    rw [heq]
    exact continuousOn_const

/-- Phase diameter `d_θ(t) := max_{i, j} |θ_i(t) - θ_j(t)|`. -/
def phaseDiam {N : ℕ} (θ : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  vecDiam (fun i => θ i t)

/-- Definitional unfolding of `phaseDiam`. -/
theorem phaseDiam_def {N : ℕ} (θ : Fin N → ℝ → ℝ) (t : ℝ) :
    phaseDiam θ t = vecDiam (fun i => θ i t) :=
  rfl

/-- Nonnegativity of `phaseDiam θ t`. -/
theorem phaseDiam_nonneg {N : ℕ} (θ : Fin N → ℝ → ℝ) (t : ℝ) : 0 ≤ phaseDiam θ t :=
  vecDiam_nonneg (fun i => θ i t)

/-- Every pairwise phase difference `|θ i t - θ j t|` is bounded by `phaseDiam θ t`. -/
theorem abs_sub_le_phaseDiam {N : ℕ} (θ : Fin N → ℝ → ℝ) (t : ℝ) (i j : Fin N) :
    |θ i t - θ j t| ≤ phaseDiam θ t :=
  abs_sub_le_vecDiam (fun k => θ k t) i j

/-- When `Fin N` is nonempty, `phaseDiam θ t` is attained at some pair `(i, j)`. -/
theorem exists_eq_phaseDiam {N : ℕ} [Nonempty (Fin N)] (θ : Fin N → ℝ → ℝ) (t : ℝ) :
    ∃ i j : Fin N, phaseDiam θ t = |θ i t - θ j t| := by
  rw [phaseDiam_def, vecDiam_def]
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin N × Fin N => |θ p.1 t - θ p.2 t|)
  exact ⟨p.1, p.2, hp⟩

/-- Continuity of `phaseDiam θ` on `s` whenever each `θ i` is continuous on `s`. -/
theorem continuousOn_phaseDiam {N : ℕ} {θ : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hθ : ∀ i, ContinuousOn (θ i) s) : ContinuousOn (phaseDiam θ) s :=
  continuousOn_vecDiam hθ

/-- Velocity diameter `d_ω(t) := max_{i, j} |ω_i(t) - ω_j(t)|`. -/
def velDiam {N : ℕ} (ω : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  vecDiam (fun i => ω i t)

/-- Definitional unfolding of `velDiam`. -/
theorem velDiam_def {N : ℕ} (ω : Fin N → ℝ → ℝ) (t : ℝ) :
    velDiam ω t = vecDiam (fun i => ω i t) :=
  rfl

/-- Nonnegativity of `velDiam ω t`. -/
theorem velDiam_nonneg {N : ℕ} (ω : Fin N → ℝ → ℝ) (t : ℝ) : 0 ≤ velDiam ω t :=
  vecDiam_nonneg (fun i => ω i t)

/-- Every pairwise velocity difference `|ω i t - ω j t|` is bounded by `velDiam ω t`. -/
theorem abs_sub_le_velDiam {N : ℕ} (ω : Fin N → ℝ → ℝ) (t : ℝ) (i j : Fin N) :
    |ω i t - ω j t| ≤ velDiam ω t :=
  abs_sub_le_vecDiam (fun k => ω k t) i j

/-- When `Fin N` is nonempty, `velDiam ω t` is attained at some pair `(i, j)`. -/
theorem exists_eq_velDiam {N : ℕ} [Nonempty (Fin N)] (ω : Fin N → ℝ → ℝ) (t : ℝ) :
    ∃ i j : Fin N, velDiam ω t = |ω i t - ω j t| := by
  rw [velDiam_def, vecDiam_def]
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin N × Fin N => |ω p.1 t - ω p.2 t|)
  exact ⟨p.1, p.2, hp⟩

/-- Continuity of `velDiam ω` on `s` whenever each `ω i` is continuous on `s`. -/
theorem continuousOn_velDiam {N : ℕ} {ω : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hω : ∀ i, ContinuousOn (ω i) s) : ContinuousOn (velDiam ω) s :=
  continuousOn_vecDiam hω

/-- Natural frequency diameter `D(Ω) := max_{i, j} |Ω_i - Ω_j|`. -/
def natFreqDiam {N : ℕ} (Ω : Fin N → ℝ) : ℝ :=
  vecDiam Ω

/-- Definitional unfolding of `natFreqDiam`. -/
theorem natFreqDiam_def {N : ℕ} (Ω : Fin N → ℝ) : natFreqDiam Ω = vecDiam Ω :=
  rfl

/-- Nonnegativity of `natFreqDiam Ω`. -/
theorem natFreqDiam_nonneg {N : ℕ} (Ω : Fin N → ℝ) : 0 ≤ natFreqDiam Ω :=
  vecDiam_nonneg Ω

/-- Every pairwise natural frequency difference `|Ω i - Ω j|` is bounded by `natFreqDiam Ω`. -/
theorem abs_sub_le_natFreqDiam {N : ℕ} (Ω : Fin N → ℝ) (i j : Fin N) :
    |Ω i - Ω j| ≤ natFreqDiam Ω :=
  abs_sub_le_vecDiam Ω i j

private lemma pairSup_nonneg {N : ℕ} (f : Fin N → ℝ → ℝ) (τ : ℝ) :
    0 ≤ if h : 0 < N then
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
        fun q =>
          sSup ((fun p : ℝ × ℝ => |f q.1 p.1 - f q.2 p.2|) ''
            (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0))
    else 0 := by
  by_cases hN : 0 < N
  · rw [dite_eq_left hN]
    let g : Fin N × Fin N → ℝ := fun q =>
      sSup ((fun p : ℝ × ℝ => |f q.1 p.1 - f q.2 p.2|) '' (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0))
    let q₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
    have hs : 0 ≤ g q₀ := Real.sSup_nonneg <| forall_mem_image.2 fun _ _ => abs_nonneg _
    exact hs.trans (Finset.le_sup' g (Finset.mem_univ q₀))
  · rw [dite_eq_right hN]

private lemma abs_sub_le_pairSup {N : ℕ} {f : Fin N → ℝ → ℝ} {τ : ℝ}
    (hf : ∀ k, BddAbove (Set.range fun s : Set.Icc (-τ) 0 => |f k s|))
    (i j : Fin N) {s t : ℝ} (hs : s ∈ Set.Icc (-τ) 0) (ht : t ∈ Set.Icc (-τ) 0) :
    |f i s - f j t| ≤
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(i, j), Finset.mem_univ _⟩
        fun q =>
          sSup ((fun p : ℝ × ℝ => |f q.1 p.1 - f q.2 p.2|) ''
            (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0)) := by
  obtain ⟨Mi, hMi⟩ := hf i
  obtain ⟨Mj, hMj⟩ := hf j
  have hbdd : BddAbove ((fun p : ℝ × ℝ => |f i p.1 - f j p.2|) ''
      (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0)) := by
    refine ⟨Mi + Mj, forall_mem_image.2 fun p hp => ?_⟩
    have h1 : |f i p.1| ≤ Mi := hMi ⟨⟨p.1, hp.1⟩, rfl⟩
    have h2 : |f j p.2| ≤ Mj := hMj ⟨⟨p.2, hp.2⟩, rfl⟩
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  let g : Fin N × Fin N → ℝ := fun q =>
    sSup ((fun p : ℝ × ℝ => |f q.1 p.1 - f q.2 p.2|) '' (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0))
  have hle : |f i s - f j t| ≤ g (i, j) := le_csSup hbdd ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  exact hle.trans (Finset.le_sup' g (Finset.mem_univ (i, j)))

private lemma bddAbove_abs_Icc_of_continuousOn {g : ℝ → ℝ} {τ : ℝ}
    (hg : ContinuousOn g (Set.Icc (-τ) 0)) :
    BddAbove (Set.range fun s : Set.Icc (-τ) 0 => |g s|) := by
  have himg : (Set.range fun s : Set.Icc (-τ) 0 => |g s|) = (fun s => |g s|) '' Set.Icc (-τ) 0 := by
    ext y
    simp
  rw [himg]
  exact isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hg)

/-- Initial phase diameter `D_θ(0) := max_{i, j, s, t ∈ [-τ, 0]} |θ_i(s) - θ_j(t)|` (and `0`
when `N = 0`). -/
noncomputable def initPhaseDiam {N : ℕ} (θ : Fin N → ℝ → ℝ) (τ : ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
      fun q =>
        sSup ((fun p : ℝ × ℝ => |θ q.1 p.1 - θ q.2 p.2|) '' (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0))
  else 0

/-- Supremum characterization of `initPhaseDiam` when `Fin N` is nonempty. -/
theorem initPhaseDiam_def {N : ℕ} [Nonempty (Fin N)] (θ : Fin N → ℝ → ℝ) (τ : ℝ) :
    initPhaseDiam θ τ =
      (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty
        fun q =>
          sSup ((fun p : ℝ × ℝ => |θ q.1 p.1 - θ q.2 p.2|) ''
            (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0)) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [initPhaseDiam, dite_eq_left hN]

@[simp]
theorem initPhaseDiam_zero_dim (θ : Fin 0 → ℝ → ℝ) (τ : ℝ) : initPhaseDiam θ τ = 0 := by
  rw [initPhaseDiam, dite_eq_right (Nat.lt_irrefl 0)]

/-- Nonnegativity of `initPhaseDiam θ τ`. -/
theorem initPhaseDiam_nonneg {N : ℕ} (θ : Fin N → ℝ → ℝ) (τ : ℝ) : 0 ≤ initPhaseDiam θ τ :=
  pairSup_nonneg θ τ

/-- Every pairwise phase difference `|θ i s - θ j t|` for `s, t ∈ [-τ, 0]` is bounded by
`initPhaseDiam θ τ` when all `θ k` are continuous on `[-τ, 0]`. -/
theorem abs_sub_le_initPhaseDiam {N : ℕ} {θ : Fin N → ℝ → ℝ} {τ : ℝ}
    (hθ : ∀ k, ContinuousOn (θ k) (Set.Icc (-τ) 0))
    (i j : Fin N) {s t : ℝ} (hs : s ∈ Set.Icc (-τ) 0) (ht : t ∈ Set.Icc (-τ) 0) :
    |θ i s - θ j t| ≤ initPhaseDiam θ τ := by
  have hN : 0 < N := Fin.pos i
  rw [initPhaseDiam, dite_eq_left hN]
  exact abs_sub_le_pairSup (fun k => bddAbove_abs_Icc_of_continuousOn (hθ k)) i j hs ht

/-- When `Fin N` is nonempty, `0 ≤ τ`, and each `θ k` is continuous on `[-τ, 0]`,
`initPhaseDiam θ τ` is attained at some `(i, j, s, t)` with `s, t ∈ [-τ, 0]`. -/
theorem exists_eq_initPhaseDiam {N : ℕ} [Nonempty (Fin N)] {θ : Fin N → ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hθ : ∀ k, ContinuousOn (θ k) (Set.Icc (-τ) 0)) :
    ∃ i j : Fin N, ∃ s ∈ Set.Icc (-τ) 0, ∃ t ∈ Set.Icc (-τ) 0,
      initPhaseDiam θ τ = |θ i s - θ j t| := by
  rw [initPhaseDiam_def]
  let K : Set (ℝ × ℝ) := Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Fin N × Fin N => sSup ((fun p : ℝ × ℝ => |θ q.1 p.1 - θ q.2 p.2|) '' K))
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨neg_nonpos.mpr hτ, le_rfl⟩, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => |θ q.1 p.1 - θ q.2 p.2|) K :=
    ((hθ q.1).comp continuousOn_fst mapsTo_fst_prod).sub
      ((hθ q.2).comp continuousOn_snd mapsTo_snd_prod) |>.abs
  obtain ⟨p, hpK, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
  have hs_eq :
      sSup ((fun p : ℝ × ℝ => |θ q.1 p.1 - θ q.2 p.2|) '' K) = |θ q.1 p.1 - θ q.2 p.2| :=
    le_antisymm
      (csSup_le (hK_ne.image _) (forall_mem_image.2 fun x hx => hpmax hx))
      (le_csSup (hK_comp.bddAbove_image hg_cont) ⟨p, hpK, rfl⟩)
  exact ⟨q.1, q.2, p.1, hpK.1, p.2, hpK.2, hq.trans hs_eq⟩

/-- At `t = 0`, the instantaneous phase diameter `phaseDiam θ 0` is bounded by
`initPhaseDiam θ τ` when `0 ≤ τ` and each `θ k` is continuous on `[-τ, 0]`. -/
theorem phaseDiam_zero_le_initPhaseDiam {N : ℕ} {θ : Fin N → ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hθ : ∀ k, ContinuousOn (θ k) (Set.Icc (-τ) 0)) :
    phaseDiam θ 0 ≤ initPhaseDiam θ τ := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i, j, hij⟩ := exists_eq_phaseDiam θ 0
    have h0 : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
    rw [hij]
    exact abs_sub_le_initPhaseDiam hθ i j h0 h0
  · have h0 : phaseDiam θ 0 = 0 := dite_eq_right hN
    rw [h0]
    exact initPhaseDiam_nonneg θ τ

/-- Initial velocity diameter `D_ω(0) := max_{i, j, s, t ∈ [-τ, 0]} |ω_i(s) - ω_j(t)|` (and `0`
when `N = 0`). -/
noncomputable def initVelDiam {N : ℕ} (ω : Fin N → ℝ → ℝ) (τ : ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
      fun q =>
        sSup ((fun p : ℝ × ℝ => |ω q.1 p.1 - ω q.2 p.2|) '' (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0))
  else 0

/-- Supremum characterization of `initVelDiam` when `Fin N` is nonempty. -/
theorem initVelDiam_def {N : ℕ} [Nonempty (Fin N)] (ω : Fin N → ℝ → ℝ) (τ : ℝ) :
    initVelDiam ω τ =
      (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty
        fun q =>
          sSup ((fun p : ℝ × ℝ => |ω q.1 p.1 - ω q.2 p.2|) ''
            (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0)) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [initVelDiam, dite_eq_left hN]

/-- Nonnegativity of `initVelDiam ω τ`. -/
theorem initVelDiam_nonneg {N : ℕ} (ω : Fin N → ℝ → ℝ) (τ : ℝ) : 0 ≤ initVelDiam ω τ :=
  pairSup_nonneg ω τ

/-- Every pairwise velocity difference `|ω i s - ω j t|` for `s, t ∈ [-τ, 0]` is bounded by
`initVelDiam ω τ` when each `ω k` is bounded on `[-τ, 0]`. -/
theorem abs_sub_le_initVelDiam {N : ℕ} {ω : Fin N → ℝ → ℝ} {τ : ℝ}
    (hω : ∀ k, BddAbove (Set.range fun s : Set.Icc (-τ) 0 => |ω k s|))
    (i j : Fin N) {s t : ℝ} (hs : s ∈ Set.Icc (-τ) 0) (ht : t ∈ Set.Icc (-τ) 0) :
    |ω i s - ω j t| ≤ initVelDiam ω τ := by
  have hN : 0 < N := Fin.pos i
  rw [initVelDiam, dite_eq_left hN]
  exact abs_sub_le_pairSup hω i j hs ht

/-- Every pairwise velocity difference `|ω i s - ω j t|` for `s, t ∈ [-τ, 0]` is bounded by
`initVelDiam ω τ` when each `ω k` is continuous on `[-τ, 0]`. -/
theorem abs_sub_le_initVelDiam_of_continuousOn {N : ℕ} {ω : Fin N → ℝ → ℝ} {τ : ℝ}
    (hω : ∀ k, ContinuousOn (ω k) (Set.Icc (-τ) 0))
    (i j : Fin N) {s t : ℝ} (hs : s ∈ Set.Icc (-τ) 0) (ht : t ∈ Set.Icc (-τ) 0) :
    |ω i s - ω j t| ≤ initVelDiam ω τ :=
  abs_sub_le_initVelDiam (fun k => bddAbove_abs_Icc_of_continuousOn (hω k)) i j hs ht

/-- On a Kuramoto solution with `IsKuramotoInitialData`, the velocity `kuramotoVel θ k` is
bounded on `[-maxDelay τMat, 0]`. -/
theorem bddAbove_abs_kuramotoVel_Icc {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (hinit : IsKuramotoInitialData (maxDelay τMat) θ₀) (k : Fin N) :
    BddAbove (Set.range fun s : Set.Icc (-maxDelay τMat) 0 => |kuramotoVel θ k s|) := by
  let τ := maxDelay τMat
  obtain ⟨M₀, hM₀⟩ := hinit.2.2.1 k
  refine ⟨max M₀ (max |kuramotoVel θ k (-τ)| |kuramotoVel θ k 0|), fun y ⟨s, hs⟩ => ?_⟩
  rw [← hs]
  dsimp only
  rcases eq_or_lt_of_le s.2.1 with hs_left | hs_gt
  · rw [← hs_left]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rcases eq_or_lt_of_le s.2.2 with hs_right | hs_lt
    · rw [hs_right]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · have hs_ne : (s : ℝ) ≠ 0 := hs_lt.ne
      rw [kuramotoVel_of_ne_zero θ k hs_ne]
      have hev : θ k =ᶠ[nhds (s : ℝ)] θ₀ k :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs_gt hs_lt) fun u hu =>
          hsol.eqOn k ⟨hu.1.le, hu.2.le⟩
      rw [hev.deriv_eq]
      exact (hM₀ ⟨⟨s.1, ⟨hs_gt, hs_lt⟩⟩, rfl⟩).trans (le_max_left _ _)

/-- Asymptotic complete frequency synchronization: the velocity diameter `velDiam ω t` converges
to `0` as `t → ∞`. -/
def IsCompleteFreqSync {N : ℕ} (ω : Fin N → ℝ → ℝ) : Prop :=
  Filter.Tendsto (velDiam ω) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsCompleteFreqSync`. -/
theorem isCompleteFreqSync_def {N : ℕ} (ω : Fin N → ℝ → ℝ) :
    IsCompleteFreqSync ω = Filter.Tendsto (velDiam ω) Filter.atTop (nhds 0) :=
  rfl

/-- Equivalent characterization of `IsCompleteFreqSync`. -/
@[grind =]
theorem isCompleteFreqSync_iff {N : ℕ} (ω : Fin N → ℝ → ℝ) :
    IsCompleteFreqSync ω ↔ Filter.Tendsto (velDiam ω) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Complete frequency synchronization holds if and only if `|ω_i(t) - ω_j(t)| → 0` as `t → ∞`
for every pair `(i, j)`. -/
theorem isCompleteFreqSync_iff_tendsto_abs_sub {N : ℕ} (ω : Fin N → ℝ → ℝ) :
    IsCompleteFreqSync ω ↔
      ∀ i j : Fin N, Filter.Tendsto (fun t => |ω i t - ω j t|) Filter.atTop (nhds 0) := by
  rw [isCompleteFreqSync_def]
  constructor
  · intro h i j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => abs_nonneg _) (fun t => abs_sub_le_velDiam ω t i j)
  · intro h
    by_cases hN : 0 < N
    · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      choose T hT using fun p : Fin N × Fin N => Metric.tendsto_atTop.mp (h p.1 p.2) ε hε
      let Tmax : ℝ := (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty T
      refine ⟨Tmax, fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (velDiam_nonneg ω t), velDiam_def, vecDiam_def,
        Finset.sup'_lt_iff]
      intro p _
      have htp : T p ≤ t := (Finset.le_sup' T (Finset.mem_univ p)).trans ht
      simpa [Real.dist_eq] using hT p t htp
    · have hzero : velDiam ω = fun _ => 0 := funext fun _ => dite_eq_right hN
      rw [hzero]
      exact tendsto_const_nhds

/-- Complete frequency synchronization holds if and only if `ω_i(t) - ω_j(t) → 0` as `t → ∞` for
every pair `(i, j)`. -/
theorem isCompleteFreqSync_iff_tendsto_sub {N : ℕ} (ω : Fin N → ℝ → ℝ) :
    IsCompleteFreqSync ω ↔
      ∀ i j : Fin N, Filter.Tendsto (fun t => ω i t - ω j t) Filter.atTop (nhds 0) := by
  rw [isCompleteFreqSync_iff_tendsto_abs_sub]
  exact forall₂_congr fun i j => (tendsto_zero_iff_abs_tendsto_zero fun t => ω i t - ω j t).symm

/-! ### Uniform Velocity and Phase-Lag Estimates -/

/-- Uniform velocity bound `R_ω := max_i |Ω_i| + κ` (and `κ` when `N = 0`). -/
noncomputable def velBound {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ) : ℝ :=
  (if h : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i => |Ω i|
  else 0) + κ

/-- Supremum characterization of `velBound` when `Fin N` is nonempty. -/
theorem velBound_def {N : ℕ} [Nonempty (Fin N)] (Ω : Fin N → ℝ) (κ : ℝ) :
    velBound Ω κ =
      ((Finset.univ : Finset (Fin N)).sup' Finset.univ_nonempty fun i => |Ω i|) + κ := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [velBound, dite_eq_left hN]

/-- Each natural frequency magnitude `|Ω i|` is bounded by `velBound Ω κ - κ`. -/
theorem abs_natFreq_le_velBound_sub {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ) (i : Fin N) :
    |Ω i| ≤ velBound Ω κ - κ := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [velBound_def, add_sub_cancel_right]
  exact Finset.le_sup' (fun k : Fin N => |Ω k|) (Finset.mem_univ i)

/-- Nonnegativity of `velBound Ω κ` when `0 ≤ κ`. -/
theorem velBound_nonneg {N : ℕ} (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ velBound Ω κ := by
  by_cases hN : 0 < N
  · have hle := abs_natFreq_le_velBound_sub Ω κ ⟨0, hN⟩
    have habs : 0 ≤ |Ω ⟨0, hN⟩| := abs_nonneg _
    linarith
  · rw [velBound, dite_eq_right hN, zero_add]
    exact hκ

/-- Strict positivity of `velBound Ω κ` when `0 < κ`. -/
theorem velBound_pos {N : ℕ} (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ) : 0 < velBound Ω κ := by
  by_cases hN : 0 < N
  · have hle := abs_natFreq_le_velBound_sub Ω κ ⟨0, hN⟩
    have habs : 0 ≤ |Ω ⟨0, hN⟩| := abs_nonneg _
    linarith
  · rw [velBound, dite_eq_right hN, zero_add]
    exact hκ

/-- Uniform velocity bound `|ω_i(t)| ≤ R_ω` for all `t > 0` along any Kuramoto solution with
nonnegative coupling `κ ≥ 0`. -/
theorem abs_vel_le_velBound {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) (i : Fin N)
    {t : ℝ} (ht : 0 < t) : |kuramotoVel θ i t| ≤ velBound Ω κ := by
  rw [kuramotoVel_of_pos hsol i ht]
  have hterm : ∀ j : Fin N,
      |if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0| ≤
        if j ≠ i then (1 : ℝ) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte, abs_mul]
      have hadj : |adjIndicator G i j| ≤ 1 :=
        abs_le.mpr ⟨by linarith [adjIndicator_nonneg G i j], adjIndicator_le_one G i j⟩
      exact (mul_le_mul hadj (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  have hsum :
      |∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0| ≤
        ((N - 1 : ℕ) : ℝ) := by
    calc
      |∑ j : Fin N, _|
          ≤ ∑ j : Fin N,
              |if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, if j ≠ i then (1 : ℝ) else 0 := Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
            rw [← Finset.sum_filter]
            congr 1
            ext j
            simp [Finset.mem_erase, and_comm]
      _ = ((N - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, nsmul_eq_mul, mul_one]
  have hden_nonneg : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Fin.pos i), Nat.cast_one]
  have hcoup :
      |(κ / ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0| ≤ κ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hκ hden_nonneg)]
    calc
      (κ / ((N - 1 : ℕ) : ℝ)) * |∑ j : Fin N, _|
          ≤ (κ / ((N - 1 : ℕ) : ℝ)) * ((N - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg hκ hden_nonneg)
      _ ≤ κ := by
            rcases eq_or_ne ((N - 1 : ℕ) : ℝ) 0 with hd | hd
            · simp [hd, hκ]
            · rw [div_mul_cancel₀ _ hd]
  have hΩ := abs_natFreq_le_velBound_sub Ω κ i
  rw [hNm1]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_phase_sub_le_of_le {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) (i : Fin N)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |θ i t - θ i s| ≤ velBound Ω κ * (t - s) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hcont : ContinuousOn (θ i) (Set.Icc s t) :=
      (hsol.continuousOn i).mono fun x hx => by
        simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢
        linarith [maxDelay_nonneg hτ]
    let ω : ℝ → ℝ := kuramotoVel θ i
    have hderiv : ∀ x ∈ Set.Ioo s t, HasDerivAt (θ i) (ω x) x := fun x hx =>
      hasDerivAt_kuramotoVel hsol i (lt_of_le_of_lt hs hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (θ i) ω hlt hcont hderiv
    have hvel : |ω c| ≤ velBound Ω κ :=
      abs_vel_le_velBound hsol hκ i (lt_of_le_of_lt hs hc.1)
    have hts : 0 < t - s := sub_pos.mpr hlt
    have heq : θ i t - θ i s = ω c * (t - s) := by
      rw [hslope, div_mul_cancel₀ _ hts.ne']
    rw [heq, abs_mul, abs_of_pos hts]
    exact mul_le_mul_of_nonneg_right hvel hts.le

/-- Lipschitz-in-time phase displacement estimate `|θ_i(t) - θ_i(s)| ≤ R_ω |t - s|` for all
`s, t ≥ 0`. -/
theorem abs_phase_sub_le {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) (i : Fin N)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |θ i t - θ i s| ≤ velBound Ω κ * |t - s| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_phase_sub_le_of_le hτ hsol hκ i hs hst
  · rw [abs_sub_comm (θ i t) (θ i s), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_phase_sub_le_of_le hτ hsol hκ i ht hts

/-- Delayed phase-difference bound `|θ_j(t - τ_{ij}) - θ_j(t)| ≤ R_ω τ` for all `t ≥ τ_{ij}`. -/
theorem abs_delayed_phase_sub_le_of_le {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) (i j : Fin N)
    {t : ℝ} (ht : τMat i j ≤ t) :
    |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat := by
  have h1 : 0 ≤ t - τMat i j := sub_nonneg.mpr ht
  have h2 : 0 ≤ t := (hτ.2 i j).trans ht
  have hsub := abs_phase_sub_le hτ hsol hκ j h2 h1
  have habs : |(t - τMat i j) - t| = τMat i j := by
    rw [show (t - τMat i j) - t = -(τMat i j) by ring, abs_neg, abs_of_nonneg (hτ.2 i j)]
  rw [habs] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left (le_maxDelay τMat i j) (velBound_nonneg Ω hκ))

/-- Delayed phase-difference bound `|θ_j(t - τ_{ij}) - θ_j(t)| ≤ R_ω τ` for all `t ≥ 0` when
the initial history derivatives on `(-τ, 0)` are bounded by `R_ω`. -/
theorem abs_delayed_phase_sub_le_of_init {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    (hdiff : ∀ k, DifferentiableOn ℝ (θ₀ k) (Set.Ioo (-maxDelay τMat) 0))
    (hinit : ∀ k, ∀ s ∈ Set.Ioo (-maxDelay τMat) 0, |deriv (θ₀ k) s| ≤ velBound Ω κ)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat := by
  rcases lt_or_ge t (τMat i j) with hlt | hle
  · let τ := maxDelay τMat
    let a := t - τMat i j
    have ha_neg : a < 0 := sub_neg.mpr hlt
    have ha_ge : -τ ≤ a := by
      change -maxDelay τMat ≤ t - τMat i j
      linarith [le_maxDelay τMat i j]
    have hτ_nonneg : 0 ≤ τ := maxDelay_nonneg hτ
    have ha_mem : a ∈ Set.Icc (-τ) 0 := ⟨ha_ge, ha_neg.le⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ_nonneg, le_rfl⟩
    have hcont₀ : ContinuousOn (θ₀ j) (Set.Icc a 0) :=
      (((hsol.continuousOn j).mono Icc_subset_Ici_self).congr
        fun x hx => (hsol.eqOn j hx).symm).mono (Icc_subset_Icc_left ha_ge)
    have hderiv₀ : ∀ x ∈ Set.Ioo a 0, HasDerivAt (θ₀ j) (deriv (θ₀ j) x) x := by
      intro x hx
      have hx_Ioo : x ∈ Set.Ioo (-τ) 0 := ⟨by linarith [hx.1], hx.2⟩
      exact ((hdiff j x hx_Ioo).differentiableAt (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2)).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (θ₀ j) (deriv (θ₀ j)) ha_neg hcont₀ hderiv₀
    have hc_Ioo : c ∈ Set.Ioo (-τ) 0 := ⟨by linarith [hc.1], hc.2⟩
    have hvel_c : |deriv (θ₀ j) c| ≤ velBound Ω κ := hinit j c hc_Ioo
    have h0a_pos : 0 < 0 - a := sub_pos.mpr ha_neg
    have hdiff_a0 : |θ j a - θ j 0| ≤ velBound Ω κ * (τMat i j - t) := by
      rw [hsol.eqOn j ha_mem, hsol.eqOn j h0_mem, abs_sub_comm (θ₀ j a) (θ₀ j 0)]
      have heq : θ₀ j 0 - θ₀ j a = deriv (θ₀ j) c * (0 - a) := by
        rw [hslope, div_mul_cancel₀ _ h0a_pos.ne']
      rw [heq, abs_mul, abs_of_pos h0a_pos, show 0 - a = τMat i j - t by ring]
      exact mul_le_mul_of_nonneg_right hvel_c (sub_nonneg.mpr hlt.le)
    have hdiff_0t : |θ j 0 - θ j t| ≤ velBound Ω κ * t := by
      have h0t := abs_phase_sub_le hτ hsol hκ j ht le_rfl
      simpa [abs_of_nonneg ht] using h0t
    have htri : |θ j a - θ j t| ≤ velBound Ω κ * τMat i j := by
      calc
        |θ j a - θ j t| ≤ |θ j a - θ j 0| + |θ j 0 - θ j t| := abs_sub_le _ _ _
        _ ≤ velBound Ω κ * (τMat i j - t) + velBound Ω κ * t := add_le_add hdiff_a0 hdiff_0t
        _ = velBound Ω κ * τMat i j := by ring
    exact htri.trans (mul_le_mul_of_nonneg_left (le_maxDelay τMat i j) (velBound_nonneg Ω hκ))
  · exact abs_delayed_phase_sub_le_of_le hτ hsol hκ i j hle

/-- Delayed phase-difference bound `|θ_j(t - τ_{ij}) - θ_j(t)| ≤ R_ω τ` for all `t ≥ 0` under
`IsKuramotoInitialData` with initial derivative bound `R_ω`. -/
theorem abs_delayed_phase_sub_le_of_initialData {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    (hinit : IsKuramotoInitialData (maxDelay τMat) θ₀)
    (hbound : ∀ k, ∀ s ∈ Set.Ioo (-maxDelay τMat) 0, |deriv (θ₀ k) s| ≤ velBound Ω κ)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat :=
  abs_delayed_phase_sub_le_of_init hτ hsol hκ hinit.2.1 hbound i j ht

/-- Benchmark non-vacuity witness on the directed cycle digraph `directedCycleDigraph N` for
`2 ≤ N`: unit off-diagonal delays form a valid Kuramoto delay matrix with `maxDelay = 1`,
constant initial phases satisfy `IsKuramotoInitialData`, and there exists a unique global
classical Kuramoto solution. -/
theorem existsUnique_kuramotoSolution_directedCycle {N : ℕ} (hN : 2 ≤ N)
    (Ω : Fin N → ℝ) (κ : ℝ) (c : Fin N → ℝ) :
    let τMat : Fin N → Fin N → ℝ := fun i j => if i = j then 0 else 1
    let θ₀ : Fin N → ℝ → ℝ := fun i _ => c i
    IsKuramotoDelayMatrix (directedCycleDigraph N) τMat ∧
      maxDelay τMat = 1 ∧
      IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
      ∃ θ : Fin N → ℝ → ℝ, IsKuramotoSolution (directedCycleDigraph N) Ω κ τMat θ₀ θ ∧
        ∀ θ' : Fin N → ℝ → ℝ, IsKuramotoSolution (directedCycleDigraph N) Ω κ τMat θ₀ θ' →
          ∀ i, Set.EqOn (θ' i) (θ i) (Set.Ici (-maxDelay τMat)) := by
  intro τMat θ₀
  have hnonneg : IsNonnegDelayMatrix τMat := by
    refine ⟨fun i => by simp [τMat], fun i j => ?_⟩
    by_cases hij : i = j <;> simp [τMat, hij]
  have hkur : IsKuramotoDelayMatrix (directedCycleDigraph N) τMat := by
    refine ⟨hnonneg, fun i j hadj => ?_⟩
    have hne : i ≠ j := (directedCycleDigraph_adj N i j).mp hadj |>.2
    simp [τMat, hne]
  have hmax : maxDelay τMat = 1 := by
    apply le_antisymm
    · refine maxDelay_le zero_le_one fun i j => ?_
      by_cases hij : i = j <;> simp [τMat, hij]
    · let i₀ : Fin N := ⟨0, by omega⟩
      let i₁ : Fin N := ⟨1, by omega⟩
      have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
      have h1 : τMat i₀ i₁ = 1 := by simp [τMat, hne]
      exact h1 ▸ le_maxDelay τMat i₀ i₁
  have hinit : IsKuramotoInitialData (maxDelay τMat) θ₀ :=
    isKuramotoInitialData_const (maxDelay τMat) c
  exact ⟨hkur, hmax, hinit,
    existsUnique_kuramotoSolution hN (directedCycleDigraph N) Ω κ hnonneg hinit.1⟩

end Papers.arxiv_2406_01703
