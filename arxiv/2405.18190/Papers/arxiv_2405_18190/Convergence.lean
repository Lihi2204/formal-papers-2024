module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Bauer, Sheldon West, Eduardo Alonso,
   Mark Broom, "Mutation-Bias Learning in Games", arXiv:2405.18190 (v1),
   https://arxiv.org/abs/2405.18190. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2405_18190.Games
public import Papers.arxiv_2405_18190.NormanApplication

import PaperLib.Probability.MarkovChain.SmallStep.UniformReachability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutation-Bias Learning in Games: Finite-Time Hitting and Attracting-Limit Convergence

This module formalizes the asymptotic and finite-time convergence results for mutation-bias
learning with direct policy update (MBL-DPU), together with canonical game-theoretic bridges,
rationality notions, and concrete game instantiations from Bauer, West, Alonso, and Broom,
*Mutation-Bias Learning in Games* (`arXiv:2405.18190v1`), under standard Lean axioms:

- **Canonical $\varepsilon$-best-response, $\varepsilon$-Nash, rationality, and rescaling bridges**:
  `IsEpsilonBestResponse`, equivalence between `IsEpsilonEquilibrium` on `ofStdSimplex σ` and
  `GameTheory.IsEpsNashEquilibriumOn`
  (`isEpsilonEquilibrium_ofStdSimplex_iff_isEpsNashEquilibriumOn`), rational and
  $\varepsilon$-rational learning trajectories and processes (`IsEpsilonRationalTrajectory`,
  `IsRationalTrajectory`, `IsEpsilonRationalProcess`, `IsRationalProcess`) with non-vacuity
  witnesses, zero-mutation reduction of `rmdField` (`rmdField_zero_mutation`), and positive
  time-rescaling absorbing $1 / \tau$ into $M$ (`rmdField_smul_fitness_eq`,
  `isRMDEquilibrium_smul_fitness_iff`, `rmdFlow_smul_fitness_eq`).
- **Right-hand limit convergence and basin-of-attraction reachability**:
  `nhdsWithin_mblDPUStepInterval_eq_nhdsGT`, `prop_mbl_rmd_nhdsGT`, `prop_mbl_rmd_euclid_nhdsGT`,
  `mbl_dpu_reach_nhds_with_high_prob_of_tendsto`, and `mbl_dpu_reach_nhds_of_isRMDAsympStable`.
- **Uniform flow trapping, almost-sure finite-time hitting, and infinitely-often visitation**:
  `exists_uniform_time_rmdFlow_mem_ball_of_isRMDGloballyAsympStable`,
  `exists_uniform_mblDPU_reach_ball`, `prop_finite_time_of_stepInterval`, `prop_finite_time`,
  `cor_infinite_visits_of_stepInterval`, and `cor_infinite_visits`.
- **Attracting mutation limits and concrete benchmark games**: `prop_mbl_attracting`,
  `prop_mbl_attracting_open`, `mbl_dpu_visits_of_unique_interior_nash_twoPlayerShiftedZeroSum`,
  `mbl_dpu_mpShifted_visits_nash_infinitely_often`, and
  `mbl_dpu_rps3Shifted_visits_nash_infinitely_often`.

## Main declarations

- `IsEpsilonBestResponse`, `isEpsilonEquilibrium_iff_forall_isEpsilonBestResponse`,
  `isEpsilonEquilibrium_ofStdSimplex_iff_isEpsNashEquilibriumOn`.
- `IsEpsilonRationalTrajectory`, `IsRationalTrajectory`, `IsEpsilonRationalProcess`,
  `IsRationalProcess`.
- `rmdField_zero_mutation`, `rmdField_smul_fitness_eq`, `isRMDEquilibrium_smul_fitness_iff`,
  `rmdFlow_smul_fitness_eq`.
- `nhdsWithin_mblDPUStepInterval_eq_nhdsGT`, `prop_mbl_rmd_nhdsGT`, `prop_mbl_rmd_euclid_nhdsGT`,
  `mbl_dpu_reach_nhds_with_high_prob_of_tendsto`, `mbl_dpu_reach_nhds_of_isRMDAsympStable`.
- `exists_uniform_time_rmdFlow_mem_ball_of_isRMDGloballyAsympStable`,
  `exists_uniform_mblDPU_reach_ball`, `prop_finite_time_of_stepInterval`, `prop_finite_time`,
  `cor_infinite_visits_of_stepInterval`, `cor_infinite_visits`.
- `prop_mbl_attracting`, `prop_mbl_attracting_open`,
  `mbl_dpu_visits_of_unique_interior_nash_twoPlayerShiftedZeroSum`,
  `mbl_dpu_mpShifted_visits_nash_infinitely_often`,
  `mbl_dpu_rps3Shifted_visits_nash_infinitely_often`.

## Source correspondence

Anchored to `article_arxiv.tex` (`arXiv:2405.18190v1`):

- Section 2 (L473–493, L516): `IsEpsilonBestResponse`,
  `isEpsilonBestResponse_zero_ofStdSimplex_iff`,
  `isEpsilonEquilibrium_iff_forall_isEpsilonBestResponse`,
  `isEpsilonEquilibrium_ofStdSimplex_iff_isEpsNashEquilibriumOn`, `IsEpsilonRationalTrajectory`,
  `IsRationalTrajectory`, `IsEpsilonRationalProcess`, `IsRationalProcess`, `rmdField_zero_mutation`.
- Section 3 `\label{prop:MBL-RMD}` and Remark (L751–776):
  `nhdsWithin_mblDPUStepInterval_eq_nhdsGT`, `prop_mbl_rmd_nhdsGT`, `prop_mbl_rmd_euclid_nhdsGT`,
  `mbl_dpu_reach_nhds_with_high_prob_of_tendsto`, `mbl_dpu_reach_nhds_of_isRMDAsympStable`.
- Section 3 `\label{prop:MBL_attracting}` / `\label{prop:MBL-DPU_attr_mut_lim}` and rescaling
  discussion (L786–791, L813–816): `rmdField_smul_fitness_eq`, `isRMDEquilibrium_smul_fitness_iff`,
  `rmdFlow_smul_fitness_eq`, `prop_mbl_attracting`, `prop_mbl_attracting_open`,
  `mbl_dpu_visits_of_unique_interior_nash_twoPlayerShiftedZeroSum`,
  `mbl_dpu_mpShifted_visits_nash_infinitely_often`,
  `mbl_dpu_rps3Shifted_visits_nash_infinitely_often`.
- Appendix A.2 `\label{prop:finite_time}` and Corollary (L1980–2128):
  `exists_uniform_time_rmdFlow_mem_ball_of_isRMDGloballyAsympStable`,
  `exists_uniform_mblDPU_reach_ball`, `prop_finite_time_of_stepInterval`, `prop_finite_time`,
  `cor_infinite_visits_of_stepInterval`, `cor_infinite_visits`.
-/

public section

open Filter GameTheory MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_18190

/-! ### 1. Canonical bridges for ε-best-responses, rationality, RD reduction, and τ-rescaling -/

section CanonicalBridges

/-- Strategy `y : A i → ℝ` is an $\varepsilon$-best-response for player `i` against `x` in `r` if
`y` lies in player `i`'s simplex and no pure strategy `h` beats `y` against `x` by more than `ε`. -/
def IsEpsilonBestResponse {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ j, Fintype (A j)]
    (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) : Prop :=
  ((∀ h, 0 ≤ y h) ∧ ∑ h, y h = 1) ∧
    ∀ h : A i, expectedPayoffFitness r x i h - ε ≤ ∑ k, y k * expectedPayoffFitness r x i k

/-- Definitional equality for `IsEpsilonBestResponse`. -/
theorem isEpsilonBestResponse_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ j, Fintype (A j)]
    (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) :
    IsEpsilonBestResponse r ε i x y =
      (((∀ h, 0 ≤ y h) ∧ ∑ h, y h = 1) ∧
        ∀ h : A i, expectedPayoffFitness r x i h - ε ≤
          ∑ k, y k * expectedPayoffFitness r x i k) := by rfl

/-- Logical characterization of `IsEpsilonBestResponse`. -/
@[simp, grind =]
theorem isEpsilonBestResponse_iff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ j, Fintype (A j)]
    {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {i : ι} {x : ∀ j, A j → ℝ} {y : A i → ℝ} :
    IsEpsilonBestResponse r ε i x y ↔
      ((∀ h, 0 ≤ y h) ∧ ∑ h, y h = 1) ∧
        ∀ h : A i, expectedPayoffFitness r x i h - ε ≤
          ∑ k, y k * expectedPayoffFitness r x i k := by rfl

/-- Monotonicity of `IsEpsilonBestResponse` in $\varepsilon$. -/
theorem IsEpsilonBestResponse.mono {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ j, Fintype (A j)]
    {r : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ℝ} {i : ι} {x : ∀ j, A j → ℝ} {y : A i → ℝ}
    (h : IsEpsilonBestResponse r ε₁ i x y) (hle : ε₁ ≤ ε₂) :
    IsEpsilonBestResponse r ε₂ i x y :=
  ⟨h.1, fun a ↦ by linarith [h.2 a]⟩

/-- Player `i`'s pure-strategy fitness depends only on opponents `j ≠ i`. -/
@[simp]
theorem expectedPayoffFitness_update_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ)
    (x : ∀ j, A j → ℝ) (i : ι) (z : A i → ℝ) :
    expectedPayoffFitness r (Function.update x i z) i = expectedPayoffFitness r x i := by
  classical ext h; simp only [expectedPayoffFitness_apply, Function.update_idem]

/-- `IsEpsilonBestResponse` for player `i` is invariant under updating `x i`. -/
theorem isEpsilonBestResponse_update_self_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {i : ι}
    {x : ∀ j, A j → ℝ} {z y : A i → ℝ} :
    IsEpsilonBestResponse r ε i (Function.update x i z) y ↔ IsEpsilonBestResponse r ε i x y := by
  simp only [isEpsilonBestResponse_iff, expectedPayoffFitness_update_self]

/-- Profile `x` is an $\varepsilon$-equilibrium iff every `x i` is an
$\varepsilon$-best-response. -/
theorem isEpsilonEquilibrium_iff_forall_isEpsilonBestResponse {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {x : ∀ j, A j → ℝ} :
    IsEpsilonEquilibrium r ε x ↔ ∀ i, IsEpsilonBestResponse r ε i x (x i) := by
  simp only [isEpsilonEquilibrium_iff, mem_jointSimplex_iff, isEpsilonBestResponse_iff, forall_and]

private lemma isEpsilonBestResponse_ofStdSimplex_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {i : ι}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} {τ : Convexity.StdSimplex ℝ (A i)} :
    IsEpsilonBestResponse r ε i (ofStdSimplex σ) (⇑τ.weights) ↔
      ∀ ρ : Convexity.StdSimplex ℝ (A i),
        mixedPayoff r i (Function.update σ i ρ) ≤ mixedPayoff r i (Function.update σ i τ) + ε := by
  have hτ_mem : (∀ h, 0 ≤ τ.weights h) ∧ ∑ h, τ.weights h = 1 := by
    simpa only [ofStdSimplex_apply, Function.update_self] using
      ofStdSimplex_mem_jointSimplex (Function.update σ i τ) i
  have hsum_τ : ∑ k, τ.weights k * expectedPayoffFitness r (ofStdSimplex σ) i k =
      mixedPayoff r i (Function.update σ i τ) := by
    simp_rw [expectedPayoffFitness_ofStdSimplex]; exact (mixedPayoff_update_eq_sum r i σ τ).symm
  rw [isEpsilonBestResponse_iff]
  refine ⟨fun ⟨_, hpure⟩ ρ ↦ ?_, fun hdev ↦ ⟨hτ_mem, fun h ↦ ?_⟩⟩
  · have hρ_mem : (∀ h, 0 ≤ ρ.weights h) ∧ ∑ h, ρ.weights h = 1 := by
      simpa only [ofStdSimplex_apply, Function.update_self] using
        ofStdSimplex_mem_jointSimplex (Function.update σ i ρ) i
    rw [mixedPayoff_update_eq_sum r i σ ρ]
    calc ∑ h, ρ.weights h * mixedPayoff r i (Function.update σ i (.single h))
        ≤ ∑ h, ρ.weights h * (mixedPayoff r i (Function.update σ i τ) + ε) := by
          refine Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left ?_ (hρ_mem.1 h)
          have hh := hpure h; rw [expectedPayoffFitness_ofStdSimplex, hsum_τ] at hh; linarith
      _ = (∑ h, ρ.weights h) * (mixedPayoff r i (Function.update σ i τ) + ε) :=
          (Finset.sum_mul _ _ _).symm
      _ = mixedPayoff r i (Function.update σ i τ) + ε := by rw [hρ_mem.2, one_mul]
  · rw [expectedPayoffFitness_ofStdSimplex, hsum_τ]; linarith [hdev (.single h)]

/-- At `ε = 0`, `IsEpsilonBestResponse` on `ofStdSimplex σ` coincides with `IsBestResponse`. -/
theorem isEpsilonBestResponse_zero_ofStdSimplex_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {i : ι}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsilonBestResponse r 0 i (ofStdSimplex σ) (⇑(σ i).weights) ↔
      GameTheory.IsBestResponse (mixedPayoff r) i σ (σ i) := by
  simp only [isEpsilonBestResponse_ofStdSimplex_iff, add_zero, GameTheory.isBestResponse_iff]

/-- Equivalence between `IsEpsilonEquilibrium` on `ofStdSimplex σ` and `IsEpsNashEquilibriumOn`. -/
theorem isEpsilonEquilibrium_ofStdSimplex_iff_isEpsNashEquilibriumOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsilonEquilibrium r ε (ofStdSimplex σ) ↔
      GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) (mixedPayoff r) ε σ := by
  have hweights : ∀ i, ofStdSimplex σ i = ⇑(σ i).weights := fun i ↦ funext (ofStdSimplex_apply σ i)
  rw [isEpsilonEquilibrium_iff_forall_isEpsilonBestResponse, GameTheory.isEpsNashEquilibriumOn_iff]
  simp_rw [hweights, isEpsilonBestResponse_ofStdSimplex_iff, Function.update_eq_self]
  exact ⟨fun h ↦ ⟨fun _ ↦ Set.mem_univ _, fun i y _ ↦ h i y⟩, fun h i y ↦ h.2 i y (Set.mem_univ _)⟩

/-- A discrete-time strategy trajectory `x` in `JointSimplex A` is $\varepsilon$-rational if each
player converges to an $\varepsilon$-best-response whenever opponents converge to stationary
policies. -/
def IsEpsilonRationalTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (x : ℕ → ∀ j, A j → ℝ) : Prop :=
  (∀ t, x t ∈ JointSimplex A) ∧
    ∀ (i : ι) (xbar : ∀ j, A j → ℝ), xbar ∈ JointSimplex A →
      (∀ j, j ≠ i → Tendsto (fun t ↦ x t j) atTop (𝓝 (xbar j))) →
      ∃ yi : A i → ℝ,
        Tendsto (fun t ↦ x t i) atTop (𝓝 yi) ∧
          IsEpsilonBestResponse r ε i (Function.update xbar i yi) yi

/-- Definitional equality for `IsEpsilonRationalTrajectory`. -/
theorem isEpsilonRationalTrajectory_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (x : ℕ → ∀ j, A j → ℝ) :
    IsEpsilonRationalTrajectory r ε x =
      ((∀ t, x t ∈ JointSimplex A) ∧
        ∀ (i : ι) (xbar : ∀ j, A j → ℝ), xbar ∈ JointSimplex A →
          (∀ j, j ≠ i → Tendsto (fun t ↦ x t j) atTop (𝓝 (xbar j))) →
          ∃ yi : A i → ℝ,
            Tendsto (fun t ↦ x t i) atTop (𝓝 yi) ∧
              IsEpsilonBestResponse r ε i (Function.update xbar i yi) yi) := by rfl

/-- Logical characterization of `IsEpsilonRationalTrajectory`. -/
@[simp, grind =]
theorem isEpsilonRationalTrajectory_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {x : ℕ → ∀ j, A j → ℝ} :
    IsEpsilonRationalTrajectory r ε x ↔
      (∀ t, x t ∈ JointSimplex A) ∧
        ∀ (i : ι) (xbar : ∀ j, A j → ℝ), xbar ∈ JointSimplex A →
          (∀ j, j ≠ i → Tendsto (fun t ↦ x t j) atTop (𝓝 (xbar j))) →
          ∃ yi : A i → ℝ,
            Tendsto (fun t ↦ x t i) atTop (𝓝 yi) ∧
              IsEpsilonBestResponse r ε i (Function.update xbar i yi) yi := by rfl

/-- Monotonicity of `IsEpsilonRationalTrajectory` in $\varepsilon$. -/
theorem IsEpsilonRationalTrajectory.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ℝ} {x : ℕ → ∀ j, A j → ℝ}
    (h : IsEpsilonRationalTrajectory r ε₁ x) (hle : ε₁ ≤ ε₂) :
    IsEpsilonRationalTrajectory r ε₂ x :=
  ⟨h.1, fun i xbar hxbar hopp ↦
    let ⟨yi, hlim, hbr⟩ := h.2 i xbar hxbar hopp; ⟨yi, hlim, hbr.mono hle⟩⟩

/-- A discrete-time mixed-strategy trajectory is rational if it is `0`-rational. -/
def IsRationalTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (x : ℕ → ∀ j, A j → ℝ) : Prop :=
  IsEpsilonRationalTrajectory r 0 x

/-- Definitional equality for `IsRationalTrajectory`. -/
theorem isRationalTrajectory_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (x : ℕ → ∀ j, A j → ℝ) :
    IsRationalTrajectory r x = IsEpsilonRationalTrajectory r 0 x := by rfl

/-- Logical characterization of `IsRationalTrajectory`. -/
@[simp, grind =]
theorem isRationalTrajectory_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {x : ℕ → ∀ j, A j → ℝ} :
    IsRationalTrajectory r x ↔ IsEpsilonRationalTrajectory r 0 x := by rfl

/-- Every rational trajectory is $\varepsilon$-rational for $\varepsilon \ge 0$. -/
theorem IsRationalTrajectory.isEpsilonRationalTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {x : ℕ → ∀ j, A j → ℝ} (h : IsRationalTrajectory r x) (hε : 0 ≤ ε) :
    IsEpsilonRationalTrajectory r ε x :=
  IsEpsilonRationalTrajectory.mono h hε

/-- A stochastic learning process with path law `P` is $\varepsilon$-rational if its sample paths
are `P`-almost surely $\varepsilon$-rational trajectories. -/
def IsEpsilonRationalProcess {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (P : Measure (ℕ → ∀ j, A j → ℝ)) : Prop :=
  ∀ᵐ ω ∂P, IsEpsilonRationalTrajectory r ε ω

/-- Definitional equality for `IsEpsilonRationalProcess`. -/
theorem isEpsilonRationalProcess_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (P : Measure (ℕ → ∀ j, A j → ℝ)) :
    IsEpsilonRationalProcess r ε P = ∀ᵐ ω ∂P, IsEpsilonRationalTrajectory r ε ω := by rfl

/-- Logical characterization of `IsEpsilonRationalProcess`. -/
@[simp, grind =]
theorem isEpsilonRationalProcess_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {P : Measure (ℕ → ∀ j, A j → ℝ)} :
    IsEpsilonRationalProcess r ε P ↔ ∀ᵐ ω ∂P, IsEpsilonRationalTrajectory r ε ω := by rfl

/-- A stochastic learning process with path law `P` is rational if it is `0`-rational. -/
def IsRationalProcess {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (P : Measure (ℕ → ∀ j, A j → ℝ)) : Prop :=
  IsEpsilonRationalProcess r 0 P

/-- Definitional equality for `IsRationalProcess`. -/
theorem isRationalProcess_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (r : ι → (∀ j, A j) → ℝ) (P : Measure (ℕ → ∀ j, A j → ℝ)) :
    IsRationalProcess r P = IsEpsilonRationalProcess r 0 P := by rfl

/-- Logical characterization of `IsRationalProcess`. -/
@[simp, grind =]
theorem isRationalProcess_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {P : Measure (ℕ → ∀ j, A j → ℝ)} :
    IsRationalProcess r P ↔ IsEpsilonRationalProcess r 0 P := by rfl

/-- Every rational stochastic process is $\varepsilon$-rational for $\varepsilon \ge 0$. -/
theorem IsRationalProcess.isEpsilonRationalProcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {P : Measure (ℕ → ∀ j, A j → ℝ)} (h : IsRationalProcess r P) (hε : 0 ≤ ε) :
    IsEpsilonRationalProcess r ε P :=
  Filter.Eventually.mono h fun _ hω ↦ IsEpsilonRationalTrajectory.mono hω hε

/-- Constant trajectory witness: any $\varepsilon$-equilibrium `x₀` yields an
$\varepsilon$-rational constant trajectory. -/
theorem isEpsilonRationalTrajectory_const_of_isEpsilonEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {x₀ : ∀ j, A j → ℝ} (hx₀ : IsEpsilonEquilibrium r ε x₀) :
    IsEpsilonRationalTrajectory r ε (fun _ ↦ x₀) := by
  refine ⟨fun _ ↦ hx₀.1, fun i xbar _ hopp ↦ ⟨x₀ i, tendsto_const_nhds, ?_⟩⟩
  have hupd : Function.update xbar i (x₀ i) = x₀ := by
    ext j h
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]
      exact congrFun (tendsto_nhds_unique (hopp j hji) tendsto_const_nhds) h
  rw [hupd]
  exact (isEpsilonEquilibrium_iff_forall_isEpsilonBestResponse.mp hx₀) i

/-- Every RMD equilibrium `x` with $0 < M_i \le \varepsilon$ and interior target `c` induces an
$\varepsilon$-rational constant trajectory. -/
theorem isEpsilonRationalTrajectory_const_of_isRMDEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ}
    {M : ι → ℝ} {c x : ∀ j, A j → ℝ} {ε : ℝ}
    (hx : IsRMDEquilibrium M c (expectedPayoffFitness r) x) (hM : ∀ i, 0 < M i)
    (hc : c ∈ JointSimplexInterior A) (hMε : ∀ i, M i ≤ ε) :
    IsEpsilonRationalTrajectory r ε (fun _ ↦ x) :=
  isEpsilonRationalTrajectory_const_of_isEpsilonEquilibrium
    (isEpsilonEquilibrium_of_isRMDEquilibrium hx hM hc hMε)

/-- Stationary process witness: the constant trajectory at any mixed Nash equilibrium
`ofStdSimplex σ` is rational, and its Dirac path law is a rational learning process. -/
theorem isRationalProcess_dirac_const_of_isMixedNashEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)] {r : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} (hσ : IsMixedNashEquilibrium r σ) :
    IsRationalTrajectory r (fun _ ↦ ofStdSimplex σ) ∧
      IsRationalProcess r (Measure.dirac (fun _ ↦ ofStdSimplex σ)) := by
  let ω₀ : ℕ → ∀ j, A j → ℝ := fun _ ↦ ofStdSimplex σ
  have htraj : IsRationalTrajectory r ω₀ :=
    isEpsilonRationalTrajectory_const_of_isEpsilonEquilibrium
      (isEpsilonEquilibrium_zero_ofStdSimplex_iff.mpr hσ)
  refine ⟨htraj, ?_⟩
  rw [isRationalProcess_iff, isEpsilonRationalProcess_iff, ae_iff]
  have hsub : {ω : ℕ → ∀ j, A j → ℝ | ¬IsEpsilonRationalTrajectory r 0 ω} ⊆ {ω₀}ᶜ :=
    fun ω hω heq ↦ hω (heq.symm ▸ htraj)
  have hnull : (Measure.dirac ω₀) ({ω₀}ᶜ : Set (ℕ → ∀ j, A j → ℝ)) = 0 := by
    rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
    simp
  exact measure_mono_null hsub hnull

/-- At zero mutation (`M = 0`), `rmdField` reduces to multi-population replicator dynamics. -/
theorem rmdField_zero_mutation {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) (i : ι) (h : A i) :
    rmdField (fun _ ↦ 0) c f x i h = x i h * (f x i h - ∑ k, x i k * f x i k) := by
  simp [rmdField_apply]

/-- Scaling fitness by $\tau \neq 0$ factors $\tau$ out of `rmdField` while absorbing $\tau^{-1}$
into $M$. -/
theorem rmdField_smul_fitness_eq {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    rmdField M c (τ • f) x = τ • rmdField (τ⁻¹ • M) c f x := by
  ext i h
  simp only [rmdField_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ k, x i k * (τ * f x i k) = τ * ∑ k, x i k * f x i k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; field_simp [hτ]

/-- For $\tau > 0$, RMD equilibria for `(M, τ • f)` coincide with those for `(τ⁻¹ • M, f)`. -/
theorem isRMDEquilibrium_smul_fitness_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsRMDEquilibrium M c (τ • f) x ↔ IsRMDEquilibrium (τ⁻¹ • M) c f x := by
  simp only [isRMDEquilibrium_iff, rmdField_smul_fitness_eq M c f x hτ.ne',
    smul_eq_zero_iff_right hτ.ne']

/-- Positive time-rescaling of `rmdFlow`: scaling fitness by $\tau > 0$ rescales time by $\tau$
while absorbing $\tau^{-1}$ into the mutation rate $M$. -/
theorem rmdFlow_smul_fitness_eq {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hfτ : ∃ L : ℝ≥0, LipschitzOnWith L (τ • f) (JointSimplex A))
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) {t : ℝ} (ht : 0 ≤ t) :
    rmdFlow M c (τ • f) hfτ t x = rmdFlow (τ⁻¹ • M) c f hf (τ * t) x := by
  let γ : ℝ → ∀ i, A i → ℝ := fun s ↦ rmdFlow (τ⁻¹ • M) c f hf (τ * s) x
  have hM_inv : ∀ i, 0 ≤ (τ⁻¹ • M) i := fun i ↦ mul_nonneg (inv_nonneg.mpr hτ.le) (hM i)
  have hmem : ∀ s ∈ Set.uIcc 0 t, γ s ∈ JointSimplex A := fun s hs ↦
    rmdFlow_mem_jointSimplex hc hM_inv hf hx (mul_nonneg hτ.le ((Set.uIcc_of_le ht ▸ hs).1))
  have hγ : IsIntegralCurveOn γ (fun _ y ↦ rmdField M c (τ • f) y) (Set.uIcc 0 t) := by
    intro s hs
    have hd_lin : HasDerivAt (fun u : ℝ ↦ τ * u) τ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul τ
    have hd_comp : HasDerivAt γ (τ • rmdField (τ⁻¹ • M) c f (γ s)) s :=
      (hasDerivAt_rmdFlow (τ⁻¹ • M) c f hf (hmem s hs)).scomp s hd_lin
    dsimp only; rw [rmdField_smul_fitness_eq M c f (γ s) hτ.ne']
    exact hd_comp.hasDerivWithinAt
  simpa only [γ, mul_zero, rmdFlow_zero] using
    (eq_rmdFlow_of_mem_jointSimplex M c (τ • f) hfτ hγ Set.Subset.rfl hmem).symm

end CanonicalBridges

/-! ### 2. Filter-unrestricted θ → 0⁺ convergence and basin-of-attraction reachability -/

section RightHandLimitAndBasin

/-- The punctured neighborhood filter `𝓝[mblDPUStepInterval r M] 0` equals `𝓝[>] (0 : ℝ)`. -/
@[simp]
theorem nhdsWithin_mblDPUStepInterval_eq_nhdsGT {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    𝓝[mblDPUStepInterval r M] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
  rw [mblDPUStepInterval_def]
  have hb : 0 < (mblDPUStepSizeBound r M)⁻¹ := inv_pos.mpr (mblDPUStepSizeBound_pos r M)
  have hIoo : Set.Ioo (0 : ℝ) ((mblDPUStepSizeBound r M)⁻¹) =
      Set.Iio ((mblDPUStepSizeBound r M)⁻¹) ∩ Set.Ioi 0 := by ext x; exact and_comm
  rw [hIoo, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hb))]

/-- Uniform finite-horizon convergence in probability of MBL-DPU to `rmdFlow` in the Euclidean
norm along `𝓝[>] (0 : ℝ)`. -/
theorem prop_mbl_rmd_euclid_nhdsGT {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {n : ℝ → ℕ}
    (hn : Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[>] (0 : ℝ)) (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun θ ↦ ⨆ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖toEuclideanJoint (ω (n θ)) -
            toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x)‖})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [← nhdsWithin_mblDPUStepInterval_eq_nhdsGT r M] at hn ⊢
  exact prop_mbl_rmd_euclid hr hM hc T hT hn hε

/-- Uniform finite-horizon convergence in probability of MBL-DPU to `rmdFlow` in the product sup
norm along `𝓝[>] (0 : ℝ)`. -/
theorem prop_mbl_rmd_nhdsGT {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {n : ℝ → ℕ}
    (hn : Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[>] (0 : ℝ)) (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun θ ↦ ⨆ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖ω (n θ) - rmdFlow M c (expectedPayoffFitness r)
            (lipschitzOnWith_expectedPayoffFitness r) T x‖})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [← nhdsWithin_mblDPUStepInterval_eq_nhdsGT r M] at hn ⊢
  exact prop_mbl_rmd hr hM hc T hT hn hε

private lemma nat_floor_mul_sub_abs_lt {T θ δ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (hθδ : θ < δ) :
    |(⌊T / θ⌋₊ : ℝ) * θ - T| < δ := by
  have hle : (⌊T / θ⌋₊ : ℝ) * θ ≤ T :=
    (le_div_iff₀ hθ).mp (Nat.floor_le (div_nonneg hT hθ.le))
  have hlt : T < ((⌊T / θ⌋₊ : ℝ) + 1) * θ := (div_lt_iff₀ hθ).mp (Nat.lt_floor_add_one (T / θ))
  rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

private lemma exists_mem_mblDPUStepInterval_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ θ ∈ mblDPUStepInterval r M, θ < θ₀ := by
  have hb : 0 < (mblDPUStepSizeBound r M)⁻¹ := inv_pos.mpr (mblDPUStepSizeBound_pos r M)
  exact ⟨min (mblDPUStepSizeBound r M)⁻¹ θ₀ / 2,
    ⟨half_pos (lt_min hb hθ₀), (half_lt_self (lt_min hb hθ₀)).trans_le (min_le_left _ _)⟩,
    (half_lt_self (lt_min hb hθ₀)).trans_le (min_le_right _ _)⟩

/-- If the RMD trajectory from `x₀ ∈ JointSimplex A` converges to `xM`, then for any `U ∈ 𝓝 xM`
and `η > 0`, MBL-DPU reaches `U` at some finite step `n` with miss probability at most `η`. -/
theorem mbl_dpu_reach_nhds_with_high_prob_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c x₀ xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (hx₀ : x₀ ∈ JointSimplex A)
    (htend : Tendsto (fun t ↦ rmdFlow M c (expectedPayoffFitness r) hf t x₀) atTop (𝓝 xM))
    {U : Set (∀ i, A i → ℝ)} (hU : U ∈ 𝓝 xM) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ mblDPUStepInterval r M, ∃ n : ℕ,
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
        {ω | ω n ∉ U} ≤ ENNReal.ofReal η ∧
      (MeasurableSet U →
        1 - ENNReal.ofReal η ≤
          TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
            {ω | ω n ∈ U}) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds xM (half_pos hε)))
  let T : ℝ := max T₀ 0
  have hflow_close :
      ‖rmdFlow M c (expectedPayoffFitness r) (lipschitzOnWith_expectedPayoffFitness r) T x₀ -
        xM‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hT₀ T (le_max_left _ _)
  obtain ⟨θ₁, hθ₁, δ, hδ, happrox⟩ :=
    mbl_dpu_uniform_approx_of_stepInterval hr hM hc T (le_max_right _ _) (half_pos hε) hη
  obtain ⟨θ, hθ_mem, hθ_lt⟩ := exists_mem_mblDPUStepInterval_lt r M (lt_min hθ₁ hδ)
  let n : ℕ := ⌊T / θ⌋₊
  have hnδ : |(n : ℝ) * θ - T| < δ :=
    nat_floor_mul_sub_abs_lt (le_max_right _ _) hθ_mem.1 (hθ_lt.trans_le (min_le_right _ _))
  have hsup := (happrox θ hθ_mem (hθ_lt.trans_le (min_le_left _ _)) n hnδ x₀ hx₀).2
  have hmiss :
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
        {ω | ω n ∉ U} ≤ ENNReal.ofReal η := by
    refine (measure_mono fun ω hω ↦ ?_).trans hsup
    have hnot_ball : ω n ∉ Metric.ball xM ε := fun hb ↦ hω (hball hb)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot_ball
    change ε / 2 < ‖ω n - rmdFlow M c (expectedPayoffFitness r)
      (lipschitzOnWith_expectedPayoffFitness r) T x₀‖
    have htri := norm_sub_le_norm_sub_add_norm_sub (ω n)
      (rmdFlow M c (expectedPayoffFitness r) (lipschitzOnWith_expectedPayoffFitness r) T x₀) xM
    linarith
  refine ⟨θ, hθ_mem, n, hmiss, fun hU_meas ↦ ?_⟩
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
  have hmeas_in : MeasurableSet {ω : ℕ → ∀ i, A i → ℝ | ω n ∈ U} :=
    (measurable_pi_apply n) hU_meas
  have hprob : P {ω | ω n ∈ U} = 1 - P {ω | ω n ∉ U} :=
    calc P {ω | ω n ∈ U} = P ({ω | ω n ∈ U}ᶜ)ᶜ := by rw [compl_compl]
      _ = P Set.univ - P ({ω | ω n ∈ U})ᶜ := measure_compl hmeas_in.compl (measure_ne_top _ _)
      _ = 1 - P {ω | ω n ∉ U} := by rw [measure_univ]; rfl
  rw [hprob]; exact tsub_le_tsub_left hmiss 1

/-- Local basin specialization for an asymptotically stable mutation equilibrium `xM`. -/
theorem mbl_dpu_reach_nhds_of_isRMDAsympStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (has : IsRMDAsympStable M c (expectedPayoffFitness r) hf xM) :
    ∃ δ₀ > 0, ∀ x₀ ∈ JointSimplex A, ‖x₀ - xM‖ < δ₀ →
      ∀ U ∈ 𝓝 xM, ∀ η > 0, ∃ θ ∈ mblDPUStepInterval r M, ∃ n : ℕ,
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
          {ω | ω n ∉ U} ≤ ENNReal.ofReal η ∧
        (MeasurableSet U →
          1 - ENNReal.ofReal η ≤
            TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
              {ω | ω n ∈ U}) := by
  obtain ⟨δ₀, hδ₀, hbasin⟩ := has.2
  exact ⟨δ₀, hδ₀, fun x₀ hx₀ hdist U hU η hη ↦
    mbl_dpu_reach_nhds_with_high_prob_of_tendsto hr hM hc hx₀ (hbasin x₀ hx₀ hdist) hU hη⟩

end RightHandLimitAndBasin

/-! ### 3. Uniform flow trapping, finite-time hitting, and infinitely-often visitation -/

section FiniteTimeHittingAndRecurrence

private lemma fold_max_zero_nonneg_and_le {α : Type*} (F : Finset α) (g : α → ℝ) :
    0 ≤ F.fold max 0 g ∧ ∀ a ∈ F, g a ≤ F.fold max 0 g := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    refine ⟨le_max_of_le_right ih.1, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact (ih.2 a has).trans (le_max_right _ _)

/-- Uniform finite-horizon flow trapping on `JointSimplex A` around a globally asymptotically
stable RMD equilibrium `xM`. -/
theorem exists_uniform_time_rmdFlow_mem_ball_of_isRMDGloballyAsympStable
    {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)} {xM : ∀ i, A i → ℝ}
    (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hgas : IsRMDGloballyAsympStable M c f hf xM) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ≥ 0, ∀ x ∈ JointSimplex A, ∀ t ≥ T, ‖rmdFlow M c f hf t x - xM‖ < δ := by
  obtain ⟨δ₁, hδ₁, hlyap⟩ := hgas.1.2 δ hδ
  have hex_hit : ∀ p : ↥(JointSimplex A),
      ∃ s : ℝ, 0 ≤ s ∧ ‖rmdFlow M c f hf s p.1 - xM‖ < δ₁ := fun p ↦ by
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
      ((hgas.2 p.1 p.2).eventually (Metric.ball_mem_nhds xM hδ₁))
    exact ⟨max t₀ 0, le_max_right _ _, by
      simpa only [Metric.mem_ball, dist_eq_norm] using ht₀ (max t₀ 0) (le_max_left _ _)⟩
  choose s hs_nonneg hs_ball using hex_hit
  let U : ↥(JointSimplex A) → Set (∀ i, A i → ℝ) :=
    fun p ↦ (rmdFlow M c f hf (s p)) ⁻¹' Metric.ball xM δ₁
  have hU_open : ∀ p, IsOpen (U p) := fun p ↦
    Metric.isOpen_ball.preimage (continuous_rmdFlow_apply M c f hf (s p))
  have hcover : JointSimplex A ⊆ ⋃ p : ↥(JointSimplex A), U p := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
      simpa only [U, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hs_ball ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := (isCompact_jointSimplex A).elim_finite_subcover U hU_open hcover
  rcases fold_max_zero_nonneg_and_le F s with ⟨hT_nonneg, hT_ge⟩
  refine ⟨F.fold max 0 s, hT_nonneg, fun x hx t ht ↦ ?_⟩
  obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF hx)
  have hz_mem : rmdFlow M c f hf (s p) x ∈ JointSimplex A :=
    rmdFlow_mem_jointSimplex hc hM hf hx (hs_nonneg p)
  have hz_ball : ‖rmdFlow M c f hf (s p) x - xM‖ < δ₁ := by
    simpa only [U, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hxp
  have htrap := hlyap _ hz_mem hz_ball (t - s p) (sub_nonneg.mpr ((hT_ge p hpF).trans ht))
  rwa [← rmdFlow_add, sub_add_cancel] at htrap

/-- Uniform $n_0$-step ball reachability for MBL-DPU around a globally asymptotically stable RMD
equilibrium `xM` with probability at least `η ∈ (0, 1)`. -/
theorem exists_uniform_mblDPU_reach_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (hgas : IsRMDGloballyAsympStable M c (expectedPayoffFitness r) hf xM)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ₀ > 0, ∀ θ ∈ mblDPUStepInterval r M, θ < θ₀ → ∃ n₀ : ℕ, ∀ x ∈ JointSimplex A,
      ENNReal.ofReal η ≤
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ω n₀ ∈ Metric.ball xM δ} := by
  obtain ⟨T, hT_nonneg, hT_ball⟩ :=
    exists_uniform_time_rmdFlow_mem_ball_of_isRMDGloballyAsympStable hc hM hgas (half_pos hδ)
  obtain ⟨θ₁, hθ₁, δ_T, hδ_T, happrox⟩ :=
    mbl_dpu_uniform_approx_of_stepInterval hr hM hc T hT_nonneg (half_pos hδ) (sub_pos.mpr hη.2)
  refine ⟨min θ₁ δ_T, lt_min hθ₁ hδ_T, fun θ hθ_mem hθ_lt ↦ ?_⟩
  let n₀ : ℕ := ⌊T / θ⌋₊
  have hnδ : |(n₀ : ℝ) * θ - T| < δ_T :=
    nat_floor_mul_sub_abs_lt hT_nonneg hθ_mem.1 (hθ_lt.trans_le (min_le_right _ _))
  refine ⟨n₀, fun x hx ↦ ?_⟩
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
  have hsup := (happrox θ hθ_mem (hθ_lt.trans_le (min_le_left _ _)) n₀ hnδ x hx).2
  have hflow_close :
      ‖rmdFlow M c (expectedPayoffFitness r) (lipschitzOnWith_expectedPayoffFitness r) T x -
        xM‖ < δ / 2 := hT_ball x hx T le_rfl
  have hmiss : P {ω | ω n₀ ∉ Metric.ball xM δ} ≤ ENNReal.ofReal (1 - η) := by
    refine (measure_mono fun ω hω ↦ ?_).trans hsup
    rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, not_lt] at hω
    change δ / 2 < ‖ω n₀ - rmdFlow M c (expectedPayoffFitness r)
      (lipschitzOnWith_expectedPayoffFitness r) T x‖
    have htri := norm_sub_le_norm_sub_add_norm_sub (ω n₀)
      (rmdFlow M c (expectedPayoffFitness r) (lipschitzOnWith_expectedPayoffFitness r) T x) xM
    linarith
  have hmeas_in : MeasurableSet {ω : ℕ → ∀ i, A i → ℝ | ω n₀ ∈ Metric.ball xM δ} :=
    (measurable_pi_apply n₀) Metric.isOpen_ball.measurableSet
  have hprob : P {ω | ω n₀ ∈ Metric.ball xM δ} = 1 - P {ω | ω n₀ ∉ Metric.ball xM δ} :=
    calc P {ω | ω n₀ ∈ Metric.ball xM δ} = P ({ω | ω n₀ ∈ Metric.ball xM δ}ᶜ)ᶜ := by
          rw [compl_compl]
      _ = P Set.univ - P ({ω | ω n₀ ∈ Metric.ball xM δ})ᶜ :=
          measure_compl hmeas_in.compl (measure_ne_top _ _)
      _ = 1 - P {ω | ω n₀ ∉ Metric.ball xM δ} := by rw [measure_univ]; rfl
  have hsub_eq : 1 - ENNReal.ofReal (1 - η) = ENNReal.ofReal η := by
    have hsum : ENNReal.ofReal η + ENNReal.ofReal (1 - η) = 1 := by
      rw [← ENNReal.ofReal_add hη.1.le (sub_nonneg.mpr hη.2.le), add_sub_cancel, ENNReal.ofReal_one]
    rw [← hsum]; exact ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top
  rw [hprob, ← hsub_eq]; exact tsub_le_tsub_left hmiss 1

private lemma ae_and_measure_eq_one_of_subset {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {S T : Set Ω}
    (hS_meas : MeasurableSet S) (hPS : P S = 1) (hST : S ⊆ T) :
    (∀ᵐ ω ∂P, ω ∈ T) ∧ P T = 1 := by
  have hSc : P Sᶜ = 0 := by
    rw [measure_compl hS_meas (measure_ne_top _ _), measure_univ, hPS, tsub_self]
  exact ⟨(ae_iff.mpr hSc).mono fun _ hω ↦ hST hω,
    le_antisymm prob_le_one (hPS ▸ measure_mono hST)⟩

/-- Quantitative small-learning-rate finite-time hitting theorem around a globally asymptotically
stable RMD equilibrium `xM`. -/
theorem prop_finite_time_of_stepInterval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (hgas : IsRMDGloballyAsympStable M c (expectedPayoffFitness r) hf xM)
    {U : Set (∀ i, A i → ℝ)} (hU : U ∈ 𝓝 xM) :
    ∃ θ₀ > 0, ∀ θ ∈ mblDPUStepInterval r M, θ < θ₀ → ∀ x₀ ∈ JointSimplex A,
      (∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)),
        ∃ n : ℕ, ω n ∈ U) ∧
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
        {ω | ∃ n : ℕ, ω n ∈ U} = 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨θ₀, hθ₀, hreach⟩ := exists_uniform_mblDPU_reach_ball hr hM hc hgas hδ
    (η := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨θ₀, hθ₀, fun θ hθ_mem hθ_lt x₀ hx₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hreach θ hθ_mem hθ_lt
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
  have hhit_ball : P {ω | ∃ n : ℕ, ω n ∈ Metric.ball xM δ} = 1 :=
    ProbabilityTheory.markovChain_ae_exists_mem_of_uniform_reach (mblDPUKernel r M c θ)
      (isClosed_jointSimplex A).measurableSet Metric.isOpen_ball.measurableSet
      (fun x hx ↦ mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval hr hM hc hθ_mem hx)
      ⟨n₀, 1 / 2, by norm_num, hn₀⟩ hx₀
  have hmeas_ball_hit :
      MeasurableSet {ω : ℕ → ∀ i, A i → ℝ | ∃ n : ℕ, ω n ∈ Metric.ball xM δ} := by
    have heq : {ω : ℕ → ∀ i, A i → ℝ | ∃ n : ℕ, ω n ∈ Metric.ball xM δ} =
        ⋃ n : ℕ, {ω | ω n ∈ Metric.ball xM δ} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ (measurable_pi_apply n) Metric.isOpen_ball.measurableSet
  exact ae_and_measure_eq_one_of_subset P (T := {ω | ∃ n : ℕ, ω n ∈ U})
    hmeas_ball_hit hhit_ball fun _ hω ↦ by obtain ⟨n, hn⟩ := hω; exact ⟨n, hball hn⟩

/-- Almost-sure finite-time hitting of any open neighborhood `U` of a globally asymptotically
stable RMD equilibrium `xM`. -/
theorem prop_finite_time {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (hgas : IsRMDGloballyAsympStable M c (expectedPayoffFitness r) hf xM)
    {U : Set (∀ i, A i → ℝ)} (hU_open : IsOpen U) (hxMU : xM ∈ U) :
    ∃ θ > 0,
      (∀ x ∈ JointSimplex A, ∀ᵐ y ∂(mblDPUKernel r M c θ x), y ∈ JointSimplex A) ∧
      ∀ x₀ ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
          {ω | ∃ n : ℕ, ω n ∈ U} = 1 := by
  obtain ⟨θ₀, hθ₀, hfin⟩ := prop_finite_time_of_stepInterval hr hM hc hgas (hU_open.mem_nhds hxMU)
  obtain ⟨θ, hθ_mem, hθ_lt⟩ := exists_mem_mblDPUStepInterval_lt r M hθ₀
  exact ⟨θ, hθ_mem.1,
    fun x hx ↦ mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval hr hM hc hθ_mem hx,
    fun x₀ hx₀ ↦ (hfin θ hθ_mem hθ_lt x₀ hx₀).2⟩

/-- Quantitative small-learning-rate infinite-visitation theorem around a globally asymptotically
stable RMD equilibrium `xM`. -/
theorem cor_infinite_visits_of_stepInterval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (hgas : IsRMDGloballyAsympStable M c (expectedPayoffFitness r) hf xM)
    {U : Set (∀ i, A i → ℝ)} (hU : U ∈ 𝓝 xM) :
    ∃ θ₀ > 0, ∀ θ ∈ mblDPUStepInterval r M, θ < θ₀ → ∀ x₀ ∈ JointSimplex A,
      (∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)),
        ∀ m : ℕ, ∃ n ≥ m, ω n ∈ U) ∧
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
        {ω | ∀ m : ℕ, ∃ n ≥ m, ω n ∈ U} = 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨θ₀, hθ₀, hreach⟩ := exists_uniform_mblDPU_reach_ball hr hM hc hgas hδ
    (η := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨θ₀, hθ₀, fun θ hθ_mem hθ_lt x₀ hx₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hreach θ hθ_mem hθ_lt
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
  have hfreq_ball : P {ω | ∀ m : ℕ, ∃ n ≥ m, ω n ∈ Metric.ball xM δ} = 1 :=
    ProbabilityTheory.markovChain_ae_frequently_mem_of_uniform_reach (mblDPUKernel r M c θ)
      (isClosed_jointSimplex A).measurableSet Metric.isOpen_ball.measurableSet
      (fun x hx ↦ mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval hr hM hc hθ_mem hx)
      ⟨n₀, 1 / 2, by norm_num, hn₀⟩ hx₀
  have hmeas_ball_freq :
      MeasurableSet {ω : ℕ → ∀ i, A i → ℝ | ∀ m : ℕ, ∃ n ≥ m, ω n ∈ Metric.ball xM δ} := by
    have heq : {ω : ℕ → ∀ i, A i → ℝ | ∀ m : ℕ, ∃ n ≥ m, ω n ∈ Metric.ball xM δ} =
        ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m ≤ n), {ω | ω n ∈ Metric.ball xM δ} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      (measurable_pi_apply n) Metric.isOpen_ball.measurableSet
  exact ae_and_measure_eq_one_of_subset P (T := {ω | ∀ m : ℕ, ∃ n ≥ m, ω n ∈ U})
    hmeas_ball_freq hfreq_ball fun _ hω m ↦ by obtain ⟨n, hmn, hn⟩ := hω m; exact ⟨n, hmn, hball hn⟩

/-- Almost-sure infinitely-often visitation of any open neighborhood `U` of a globally
asymptotically stable RMD equilibrium `xM`. -/
theorem cor_infinite_visits {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c xM : ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A)}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (hgas : IsRMDGloballyAsympStable M c (expectedPayoffFitness r) hf xM)
    {U : Set (∀ i, A i → ℝ)} (hU_open : IsOpen U) (hxMU : xM ∈ U) :
    ∃ θ > 0,
      (∀ x ∈ JointSimplex A, ∀ᵐ y ∂(mblDPUKernel r M c θ x), y ∈ JointSimplex A) ∧
      ∀ x₀ ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r M c θ)
          {ω | ∀ m : ℕ, ∃ n ≥ m, ω n ∈ U} = 1 := by
  obtain ⟨θ₀, hθ₀, hfreq⟩ :=
    cor_infinite_visits_of_stepInterval hr hM hc hgas (hU_open.mem_nhds hxMU)
  obtain ⟨θ, hθ_mem, hθ_lt⟩ := exists_mem_mblDPUStepInterval_lt r M hθ₀
  exact ⟨θ, hθ_mem.1,
    fun x hx ↦ mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval hr hM hc hθ_mem hx,
    fun x₀ hx₀ ↦ (hfreq θ hθ_mem hθ_lt x₀ hx₀).2⟩

end FiniteTimeHittingAndRecurrence

/-! ### 4. Attracting mutation limits and concrete benchmark game corollaries -/

section AttractingMutationLimitsAndGames

/-- Convergence of MBL-DPU around an attracting mutation limit `xstar`: for any `U ∈ 𝓝 xstar` and
`c ∈ JointSimplexInterior A`, there exist `M > 0` and `θ ∈ mblDPUStepInterval r (fun _ ↦ M)` such
that MBL-DPU hits `U` in finite time and visits `U` infinitely often almost surely from every
`x₀ ∈ JointSimplex A`. -/
theorem prop_mbl_attracting {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {xstar c : ∀ i, A i → ℝ} {U : Set (∀ i, A i → ℝ)}
    (hr : ∀ i a, 0 ≤ r i a) (hattr : IsAttractingMutationLimit r xstar)
    (hU : U ∈ 𝓝 xstar) (hc : c ∈ JointSimplexInterior A) :
    ∃ M > 0, ∃ θ ∈ mblDPUStepInterval r (fun _ ↦ M),
      ∀ x₀ ∈ JointSimplex A,
        (∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
            (mblDPUKernel r (fun _ ↦ M) c θ)),
          (∃ S : ℕ, ω S ∈ U) ∧ (∀ m : ℕ, ∃ S ≥ m, ω S ∈ U)) ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r (fun _ ↦ M) c θ)
          {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨M₀, hM₀, hlim⟩ := hattr.2 c hc (ε / 2) (half_pos hε)
  let M : ℝ := M₀ / 2
  have hM_pos : 0 < M := half_pos hM₀
  obtain ⟨xM, hfc, _, hdist, hgas⟩ := hlim M hM_pos (half_lt_self hM₀)
  have hUxM : U ∈ 𝓝 xM := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds xM (half_pos hε)) fun y hy ↦ hball ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have htri := norm_sub_le_norm_sub_add_norm_sub y xM xstar; linarith
  have hc_mem : c ∈ JointSimplex A := JointSimplexInterior.mem_jointSimplex hc
  have hM_nonneg : ∀ _ : ι, 0 ≤ M := fun _ ↦ hM_pos.le
  obtain ⟨θ₁, hθ₁, hfin⟩ := prop_finite_time_of_stepInterval hr hM_nonneg hc_mem hgas hUxM
  obtain ⟨θ₂, hθ₂, hfreq⟩ := cor_infinite_visits_of_stepInterval hr hM_nonneg hc_mem hgas hUxM
  obtain ⟨θ, hθ_mem, hθ_lt⟩ := exists_mem_mblDPUStepInterval_lt r (fun _ ↦ M) (lt_min hθ₁ hθ₂)
  refine ⟨M, hM_pos, θ, hθ_mem, fun x₀ hx₀ ↦ ?_⟩
  rcases hfin θ hθ_mem (hθ_lt.trans_le (min_le_left _ _)) x₀ hx₀ with ⟨hae_fin, hp_fin⟩
  rcases hfreq θ hθ_mem (hθ_lt.trans_le (min_le_right _ _)) x₀ hx₀ with ⟨hae_freq, hp_freq⟩
  exact ⟨hae_fin.and hae_freq, hp_fin, hp_freq⟩

/-- Open-neighborhood formulation of `prop_mbl_attracting`. -/
theorem prop_mbl_attracting_open {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {xstar c : ∀ i, A i → ℝ} {U : Set (∀ i, A i → ℝ)}
    (hr : ∀ i a, 0 ≤ r i a) (hattr : IsAttractingMutationLimit r xstar)
    (hU_open : IsOpen U) (hxU : xstar ∈ U) (hc : c ∈ JointSimplexInterior A) :
    ∃ M > 0, ∃ θ > 0,
      (∀ x ∈ JointSimplex A,
        ∀ᵐ y ∂(mblDPUKernel r (fun _ ↦ M) c θ x), y ∈ JointSimplex A) ∧
      ∀ x₀ ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r (fun _ ↦ M) c θ)
          {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 := by
  obtain ⟨M, hM_pos, θ, hθ_mem, hconv⟩ :=
    prop_mbl_attracting hr hattr (hU_open.mem_nhds hxU) hc
  exact ⟨M, hM_pos, θ, hθ_mem.1,
    fun x hx ↦ mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval hr
      (fun _ ↦ hM_pos.le) (JointSimplexInterior.mem_jointSimplex hc) hθ_mem hx,
    fun x₀ hx₀ ↦ (hconv x₀ hx₀).2⟩

/-- End-to-end MBL-DPU visitation theorem for two-player shifted zero-sum games with a unique
interior mixed Nash equilibrium `σ`. -/
theorem mbl_dpu_visits_of_unique_interior_nash_twoPlayerShiftedZeroSum
    {A : Fin 2 → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : Fin 2 → (∀ j, A j) → ℝ} {σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ (A i)}
    {c : ∀ i, A i → ℝ} {U : Set (∀ i, A i → ℝ)}
    (hr : ∀ i a, 0 ≤ r i a) (hu : IsTwoPlayerShiftedZeroSum r)
    (hint : ofStdSimplex σ ∈ JointSimplexInterior A)
    (huniq : ∀ τ, IsMixedNashEquilibrium r τ → τ = σ)
    (hU : U ∈ 𝓝 (ofStdSimplex σ)) (hc : c ∈ JointSimplexInterior A) :
    ∃ M > 0, ∃ θ ∈ mblDPUStepInterval r (fun _ ↦ M),
      ∀ x₀ ∈ JointSimplex A,
        (∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
            (mblDPUKernel r (fun _ ↦ M) c θ)),
          (∃ S : ℕ, ω S ∈ U) ∧ (∀ m : ℕ, ∃ S ≥ m, ω S ∈ U)) ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r (fun _ ↦ M) c θ)
          {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (mblDPUKernel r (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 :=
  prop_mbl_attracting hr
    (isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum hu hint huniq)
    hU hc

/-- Concrete end-to-end MBL-DPU convergence for shifted asymmetric Matching Pennies
(`mpShiftedPayoff`) around `ofStdSimplex mpNash`. -/
theorem mbl_dpu_mpShifted_visits_nash_infinitely_often
    {U : Set (Fin 2 → Fin 2 → ℝ)} (hU_open : IsOpen U) (hxU : ofStdSimplex mpNash ∈ U)
    {c : Fin 2 → Fin 2 → ℝ} (hc : c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 2)) :
    ∃ M > 0, ∃ θ > 0,
      (∀ x ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ᵐ y ∂(mblDPUKernel mpShiftedPayoff (fun _ ↦ M) c θ x),
          y ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 2)) ∧
      ∀ x₀ ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 2),
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel mpShiftedPayoff (fun _ ↦ M) c θ) {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel mpShiftedPayoff (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 :=
  prop_mbl_attracting_open mpShiftedPayoff_nonneg isAttractingMutationLimit_mpShiftedPayoff
    hU_open hxU hc

/-- Concrete end-to-end MBL-DPU convergence for shifted Rock-Paper-Scissors (`rps3ShiftedPayoff`)
around `ofStdSimplex rps3Nash`. -/
theorem mbl_dpu_rps3Shifted_visits_nash_infinitely_often
    {U : Set (Fin 2 → Fin 3 → ℝ)} (hU_open : IsOpen U) (hxU : ofStdSimplex rps3Nash ∈ U)
    {c : Fin 2 → Fin 3 → ℝ} (hc : c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 3)) :
    ∃ M > 0, ∃ θ > 0,
      (∀ x ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 3),
        ∀ᵐ y ∂(mblDPUKernel rps3ShiftedPayoff (fun _ ↦ M) c θ x),
          y ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 3)) ∧
      ∀ x₀ ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 3),
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel rps3ShiftedPayoff (fun _ ↦ M) c θ) {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel rps3ShiftedPayoff (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 :=
  prop_mbl_attracting_open rps3ShiftedPayoff_nonneg isAttractingMutationLimit_rps3ShiftedPayoff
    hU_open hxU hc

end AttractingMutationLimitsAndGames

end Papers.arxiv_2405_18190

end
