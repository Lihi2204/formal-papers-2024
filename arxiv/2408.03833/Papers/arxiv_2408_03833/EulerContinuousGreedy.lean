module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad H. Kazma, Ahmad F. Taha,
   "Multilinear Extensions in Submodular Optimization for Optimal Sensor Scheduling in Nonlinear
   Networks", arXiv:2408.03833, https://arxiv.org/abs/2408.03833. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.ContinuousGreedy
public import Papers.arxiv_2408_03833.CombustionObserver
public import Papers.arxiv_2408_03833.SubmodularObservability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Euler Continuous Greedy SNS Guarantees and Source Discrepancy Witnesses

This module connects `PaperLib.Optimization.Combinatorial.ContinuousGreedy` to the nonlinear
variational observability metrics of `Papers.arxiv_2408_03833.SubmodularObservability` and
records compiling counterexamples, repaired forms, and non-degenerate joint non-vacuity witnesses
for Kazma and Taha (`arXiv:2408.03833`) under standard Lean axioms:

1. **Cardinality-constrained finite feasible family and Euler continuous greedy SNS guarantees**:
   unconditional discrete-time Euler continuous greedy approximation guarantees (fractional,
   rounded integral, and asymptotic `(1 - 1/e - ε)` bounds) and explicit piecewise-linear ODE
   trajectory realization for arbitrary polymatroid SNS metrics and specifically `varObsTraceFn`,
   `varObsRankFn`, and `varObsRegLogDetFn`.
2. **Source discrepancy counterexamples, repairs, and non-vacuity witnesses**:
   - **Variational state index mismatch in Eq. (5)**: on the nonlinear dynamics
     `nonlinReactionField` inside the compact forward-invariant box `[-1 / 2, 0]^2`,
     `stepJacobian` at `x₀ = ![0, -1/4]` is `diag(3 / 4, 1 / 2) ≠ 1`, so `δx₁` has derivative
     matrix `Φ₀¹(x₀) = diag(3 / 4, 1 / 2) ≠ Φ₀⁰(x₀) = I₂`, refuting a literal equality
     `Φ₀ᵏ = Φ₀^{k+1}` at `k = 0`.
   - **Rank-deficient `log det` failure**: referencing the nonlinear witnesses
     `nonlinReaction_varObsLogDetReal_not_monotone_and_not_isSubmodular` and
     `forall_const_exists_varObsLogDetExt_not_monotone_and_not_isSubmodular`, together with their
     repaired regularized, positive-definite-domain, and `EReal` versions.
   - **Non-degenerate nonlinear reaction witnesses**: joint instantiations of
     `continuous_greedy_sns_guarantee_of_piecewise_set` and `euler_continuous_greedy_sns_approx`
     on `nonlinReactionField` (switching fractional-endpoint and partition-matroid witnesses live
     in `Papers.arxiv_2408_03833.SwitchingWitnesses`).
-/

public section

namespace Papers.arxiv_2408_03833

open Filter Matrix PaperLib.Optimization.Submodular Topology

/-! ### 1. Cardinality-Constrained Finite Family and Euler Continuous Greedy SNS Guarantees -/

section EulerContinuousGreedySns

/-- Finite downward-closed cardinality-constrained feasible family `{S : Finset V | S.card ≤ r}`
on a finite sensor ground type `V`. -/
def snsCardFamily (V : Type*) [Fintype V] (r : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun S ↦ S.card ≤ r

/-- Membership characterization for `snsCardFamily`. -/
@[simp, grind =]
theorem mem_snsCardFamily_iff {V : Type*} [Fintype V] {r : ℕ} {S : Finset V} :
    S ∈ snsCardFamily V r ↔ S.card ≤ r := by
  simp [snsCardFamily]

/-- `snsCardFamily V r` is always nonempty (`∅` is a member). -/
theorem snsCardFamily_nonempty (V : Type*) [Fintype V] (r : ℕ) :
    (snsCardFamily V r).Nonempty :=
  ⟨∅, mem_snsCardFamily_iff.mpr (Nat.zero_le r)⟩

/-- Coincidence between `S ∈ snsCardFamily V r` and `S ∈ snsFeasible Finset.univ r`. -/
theorem mem_snsCardFamily_iff_mem_snsFeasible {V : Type*} [Fintype V] {r : ℕ}
    {S : Finset V} :
    S ∈ snsCardFamily V r ↔ S ∈ snsFeasible Finset.univ r := by
  rw [mem_snsFeasible_iff, mem_snsCardFamily_iff]
  simp [Finset.subset_univ]

/-- Terminal fractional vector produced by `T` steps of the Euler continuous greedy algorithm over
`snsCardFamily V r`. -/
noncomputable def snsEulerContinuousGreedyVec {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (r T : ℕ) : V → ℝ :=
  Optimization.continuousGreedyEulerVec f (snsCardFamily V r) (snsCardFamily_nonempty V r) T

/-- Piecewise-linear ODE trajectory on `[0, 1]` interpolating `T` Euler steps of the continuous
greedy algorithm over `snsCardFamily V r`. -/
noncomputable def snsEulerContinuousGreedyPath {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (r T : ℕ) : ℝ → V → ℝ :=
  Optimization.continuousGreedyPiecewisePath f (snsCardFamily V r) (snsCardFamily_nonempty V r) T

/-- Feasibility of the terminal Euler vector `snsEulerContinuousGreedyVec f r T` in the continuous
SNS relaxation `snsRelaxedFeasible V r`. -/
theorem snsEulerContinuousGreedyVec_mem_snsRelaxedFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (r T : ℕ) :
    snsEulerContinuousGreedyVec f r T ∈ snsRelaxedFeasible V r := by
  rw [mem_snsRelaxedFeasible_iff]
  refine ⟨Optimization.continuousGreedyEulerVec_mem_box f (snsCardFamily V r)
    (snsCardFamily_nonempty V r) T, ?_⟩
  exact Optimization.sum_continuousGreedyEulerVec_le f (snsCardFamily V r)
    (snsCardFamily_nonempty V r) (fun _ hS ↦ mem_snsCardFamily_iff.mp hS) T

/-- The piecewise-linear trajectory `snsEulerContinuousGreedyPath f r T` starts at `0`, reaches
`snsEulerContinuousGreedyVec f r T` at `1`, is continuous on `[0, 1]`, stays in
`snsRelaxedFeasible V r` everywhere on `[0, 1]`, and solves the continuous greedy differential
equation on every open subinterval `(j / T, (j + 1) / T)` (`j < T`). -/
theorem snsEulerContinuousGreedyPath_spec {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (r T : ℕ) :
    snsEulerContinuousGreedyPath f r T 0 = 0 ∧
      snsEulerContinuousGreedyPath f r T 1 = snsEulerContinuousGreedyVec f r T ∧
      ContinuousOn (snsEulerContinuousGreedyPath f r T) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, snsEulerContinuousGreedyPath f r T t ∈ snsRelaxedFeasible V r) ∧
      ∀ j : ℕ, j < T → ∀ t ∈ Set.Ioo ((j : ℝ) / (T : ℝ)) (((j + 1 : ℕ) : ℝ) / (T : ℝ)),
        HasDerivAt (snsEulerContinuousGreedyPath f r T)
          (fun v ↦
            if v ∈ Optimization.continuousGreedyBestSet f (snsCardFamily V r)
              (snsCardFamily_nonempty V r)
              (Optimization.continuousGreedyEulerSeq f (snsCardFamily V r)
                (snsCardFamily_nonempty V r) T j)
            then (1 : ℝ) else 0) t := by
  refine ⟨Optimization.continuousGreedyPiecewisePath_at_zero _ _ _ _,
    Optimization.continuousGreedyPiecewisePath_at_one _ _ _ _,
    Optimization.continuousOn_continuousGreedyPiecewisePath _ _ _ _, fun t ht ↦ ?_,
    fun j hj t ht ↦ Optimization.hasDerivAt_continuousGreedyPiecewisePath _ _ _ hj ht⟩
  rw [mem_snsRelaxedFeasible_iff]
  exact ⟨fun v ↦ Optimization.continuousGreedyPiecewisePath_mem_box _ _ _ _ ht v,
    Optimization.sum_continuousGreedyPiecewisePath_le _ _ _
      (fun _ hS ↦ mem_snsCardFamily_iff.mp hS) _ ht⟩

/-- **Constructive Continuous Greedy + Pipage Rounding SNS Guarantee**: for any polymatroid
function `f`, `T ≥ 1` Euler steps of the continuous greedy algorithm achieve
`(1 - 1/e) * snsOptValue f univ r` up to the explicit `O(r^2 / T)` discretization error, both
fractionally and after pipage rounding, without needing an external ODE existence hypothesis. -/
theorem euler_continuous_greedy_sns_approx {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hf : IsPolymatroidFn f) (r : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    (1 - Real.exp (-1)) * snsOptValue f Finset.univ r -
        ((r : ℝ) ^ 2 * ∑ v : V, f {v}) / (2 * (T : ℝ)) ≤
      Optimization.multilinearExtension f (snsEulerContinuousGreedyVec f r T) ∧
      ∃ S ∈ snsFeasible Finset.univ r,
        (1 - Real.exp (-1)) * snsOptValue f Finset.univ r -
            ((r : ℝ) ^ 2 * ∑ v : V, f {v}) / (2 * (T : ℝ)) ≤ f S := by
  obtain ⟨O, hOfeas, hOeq⟩ := exists_opt_snsFeasible f Finset.univ r
  rw [mem_snsFeasible_iff] at hOfeas
  have hO : O ∈ snsCardFamily V r := mem_snsCardFamily_iff.mpr hOfeas.2
  have hfrac : (1 - Real.exp (-1)) * snsOptValue f Finset.univ r -
      ((r : ℝ) ^ 2 * ∑ v : V, f {v}) / (2 * (T : ℝ)) ≤
      Optimization.multilinearExtension f (snsEulerContinuousGreedyVec f r T) := by
    rw [← hOeq]
    exact hf.continuousGreedyEuler_approx_univ_bound (snsCardFamily V r)
      (snsCardFamily_nonempty V r) (fun _ hS ↦ mem_snsCardFamily_iff.mp hS) hT hO
  have hfeas_vec := (mem_snsRelaxedFeasible_iff _ _).mp
    (snsEulerContinuousGreedyVec_mem_snsRelaxedFeasible f r T)
  obtain ⟨S, hScard, hround⟩ := hf.exists_card_le_ge_multilinearExtension hfeas_vec.1 hfeas_vec.2
  exact ⟨hfrac, S, (mem_snsFeasible_iff S Finset.univ r).mpr ⟨Finset.subset_univ S, hScard⟩,
    hfrac.trans hround⟩

/-- **Asymptotic Continuous Greedy + Pipage Rounding SNS Guarantee**: for any polymatroid function
`f` and `ε > 0`, choosing `T ≥ 1` sufficiently large yields `(1 - 1/e) * snsOptValue f univ r - ε`
in both the multilinear extension and a pipage-rounded feasible sensor subset. -/
theorem euler_continuous_greedy_sns_tendsto_approx {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hf : IsPolymatroidFn f) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧
      (1 - Real.exp (-1)) * snsOptValue f Finset.univ r - ε ≤
        Optimization.multilinearExtension f (snsEulerContinuousGreedyVec f r T) ∧
      ∃ S ∈ snsFeasible Finset.univ r,
        (1 - Real.exp (-1)) * snsOptValue f Finset.univ r - ε ≤ f S := by
  obtain ⟨O, hOfeas, hOeq⟩ := exists_opt_snsFeasible f Finset.univ r
  rw [mem_snsFeasible_iff] at hOfeas
  have hO : O ∈ snsCardFamily V r := mem_snsCardFamily_iff.mpr hOfeas.2
  obtain ⟨T, hT, hall⟩ := hf.continuousGreedyEuler_tendsto_approx (snsCardFamily V r)
    (snsCardFamily_nonempty V r) (fun _ hS ↦ mem_snsCardFamily_iff.mp hS) hε
  obtain ⟨hfrac, S, hScard, hSval⟩ := hall O hO
  rw [← hOeq]
  exact ⟨T, hT, hfrac, S,
    (mem_snsFeasible_iff S Finset.univ r).mpr ⟨Finset.subset_univ S, hScard⟩, hSval⟩

/-- Constructive Euler continuous greedy + pipage rounding guarantee for the variational Gramian
trace metric `varObsTraceFn`. -/
theorem euler_continuous_greedy_varObsTraceFn_approx {V : Type*} [Fintype V] [DecidableEq V]
    {nx : ℕ} (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c x₀ N) Finset.univ r - ε ≤
        Optimization.multilinearExtension (varObsTraceFn fTilde c x₀ N)
          (snsEulerContinuousGreedyVec (varObsTraceFn fTilde c x₀ N) r T) ∧
      ∃ S ∈ snsFeasible Finset.univ r,
        (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c x₀ N) Finset.univ r - ε ≤
          varObsTraceFn fTilde c x₀ N S :=
  euler_continuous_greedy_sns_tendsto_approx (isPolymatroidFn_varObsTraceFn fTilde c x₀ N) r hε

/-- Constructive Euler continuous greedy + pipage rounding guarantee for the variational Gramian
rank metric `varObsRankFn`. -/
theorem euler_continuous_greedy_varObsRankFn_approx {V : Type*} [Fintype V] [DecidableEq V]
    {nx : ℕ} (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c x₀ N) Finset.univ r - ε ≤
        Optimization.multilinearExtension (varObsRankFn fTilde c x₀ N)
          (snsEulerContinuousGreedyVec (varObsRankFn fTilde c x₀ N) r T) ∧
      ∃ S ∈ snsFeasible Finset.univ r,
        (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c x₀ N) Finset.univ r - ε ≤
          varObsRankFn fTilde c x₀ N S :=
  euler_continuous_greedy_sns_tendsto_approx (isPolymatroidFn_varObsRankFn fTilde c x₀ N) r hε

/-- Constructive Euler continuous greedy + pipage rounding guarantee for the regularized
variational Gramian log-determinant metric `varObsRegLogDetFn`. -/
theorem euler_continuous_greedy_varObsRegLogDetFn_approx {V : Type*} [Fintype V] [DecidableEq V]
    {nx : ℕ} {A₀ : Matrix (Fin nx) (Fin nx) ℝ} (hA₀ : A₀.PosDef)
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c x₀ N) Finset.univ r - ε ≤
        Optimization.multilinearExtension (varObsRegLogDetFn A₀ fTilde c x₀ N)
          (snsEulerContinuousGreedyVec (varObsRegLogDetFn A₀ fTilde c x₀ N) r T) ∧
      ∃ S ∈ snsFeasible Finset.univ r,
        (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c x₀ N) Finset.univ r - ε ≤
          varObsRegLogDetFn A₀ fTilde c x₀ N S :=
  euler_continuous_greedy_sns_tendsto_approx
    (isPolymatroidFn_varObsRegLogDetFn hA₀ fTilde c x₀ N) r hε

end EulerContinuousGreedySns

/-! ### 2. Non-Vacuity Witness and Eq. (5) Index Counterexample -/

section DiscrepancyAndWitnesses

/-- Derivative formula for `nonlinReactionField` at `nonlinReactionX0`:
`LinearMap.toMatrix' (fderiv ℝ (fun z ↦ stateTraj nonlinReactionField z 1) nonlinReactionX0)`
has matrix `diag(3 / 4, 1 / 2)`. -/
private lemma hasFDerivAt_nonlinReaction_one :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ stateTraj nonlinReactionField z 1)
      (fderiv ℝ (fun z ↦ stateTraj nonlinReactionField z 1) nonlinReactionX0)
      nonlinReactionX0 ∧
      LinearMap.toMatrix'
        (fderiv ℝ (fun z ↦ stateTraj nonlinReactionField z 1) nonlinReactionX0).toLinearMap =
        Matrix.diagonal ![3 / 4, 1 / 2] := by
  have hdiff : ∀ i < 1,
      DifferentiableAt ℝ nonlinReactionField
        (stateTraj nonlinReactionField nonlinReactionX0 i) := by
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [stateTraj_zero]
    have hfun : nonlinReactionField = fun x : Fin 2 → ℝ ↦ ![x 0 * x 1, x 1 ^ 2] :=
      funext nonlinReactionField_apply
    rw [hfun]
    refine differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact (differentiableAt_pi.mp differentiableAt_id 0).mul
        (differentiableAt_pi.mp differentiableAt_id 1)
    · exact (differentiableAt_pi.mp differentiableAt_id 1).pow 2
  obtain ⟨hderiv, hmat⟩ := hasFDerivAt_and_toMatrix'_fderiv_stateTraj hdiff
  exact ⟨hderiv, hmat.trans varStateTransition_nonlinReaction_one⟩

/-- **Equation (5) index-shift counterexample**: on `nonlinReactionField` starting at
`x₀ = ![0, -1/4]` inside the compact forward-invariant box `[-1 / 2, 0]^2`, the variational
sensitivity of `x₁(x₀)` is `Φ₀¹(x₀) = diag(3/4, 1/2) ≠ I₂`, whereas Eq. (5) writes
`δx_{k+1} = Φ₀ᵏ(x₀) δx₀` with `Φ₀⁰ = I₂`. Since `diag(3/4, 1/2) ≠ I₂`, Eq. (5) at `k = 0`
contradicts the chain rule `δx_{k+1} = Φ₀^{k+1}(x₀) δx₀`. -/
theorem eq_discVarState_index_mismatch_nonlinReaction :
    (∃ K, IsCompact K ∧ IsForwardInvariant nonlinReactionField K ∧
        ∀ k, stateTraj nonlinReactionField nonlinReactionX0 k ∈ K) ∧
      LinearMap.toMatrix'
          (fderiv ℝ (fun z ↦ stateTraj nonlinReactionField z 1) nonlinReactionX0).toLinearMap ≠
        varStateTransition nonlinReactionField nonlinReactionX0 0 := by
  obtain ⟨hKcomp, hKinv, _, hKtraj⟩ := nonlinReaction_compact_forwardInvariant
  refine ⟨⟨_, hKcomp, hKinv, hKtraj⟩, ?_⟩
  rw [hasFDerivAt_nonlinReaction_one.2, varStateTransition_zero]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  norm_num at h00

private lemma varObsTraceFn_nonlinReaction_singleton (s : Fin 3) :
    varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {s} =
      (![25 / 256, 5 / 64, 20] : Fin 3 → ℝ) s := by
  rw [varObsTraceFn_apply, paramVarObsGramian_singleton, sensorGramianAtom_nonlinReactionSensors s]
  fin_cases s <;> simp [Matrix.trace, Fin.sum_univ_two]

private lemma varObsTraceFn_nonlinReaction_partialDeriv (s : Fin 3) (y : Fin 3 → ℝ) :
    Optimization.multilinearPartialDeriv
        (varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2) s y =
      varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {s} := by
  rw [Optimization.multilinearPartialDeriv_eq_expectation]
  have hdiff : ∀ S : Finset (Fin 3),
      varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 (insert s S) -
          varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 (S.erase s) =
        varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {s} := by
    intro S
    have hins : insert s S = insert s (S.erase s) := by simp
    simp only [varObsTraceFn_apply, paramVarObsGramian_def, trace_sum]
    rw [hins, Finset.sum_insert (Finset.notMem_erase s S), Finset.sum_singleton,
      add_sub_cancel_right]
  simp_rw [hdiff]
  rw [← Finset.sum_mul, Optimization.sum_bernoulliSetDist, one_mul]

/-- Constant-velocity greedy ODE trajectory `t ↦ (if v = 2 then t else 0)` for the rank-1
trace SNS witness on `nonlinReactionField`. -/
def nonlinReactionTracePath (t : ℝ) (v : Fin 3) : ℝ :=
  if v = 2 then t else 0

/-- **Joint non-vacuity witness for `continuous_greedy_sns_guarantee` on `nonlinReactionField`**:
the constant-velocity greedy ODE path `nonlinReactionTracePath` satisfies all hypotheses of
`continuous_greedy_sns_guarantee_of_piecewise_set` (with `B = ∅`) on the 2-species nonlinear
reaction trace metric with cardinality budget `r = 1`, together with all five approximation and
pipage-rounding conclusions. -/
theorem continuous_greedy_sns_guarantee_nonlinReaction_witness :
    let f := varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2
    ContinuousOn nonlinReactionTracePath (Set.Icc (0 : ℝ) 1) ∧
      nonlinReactionTracePath 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ∅, ({2} : Finset (Fin 3)) ∈ snsFeasible Finset.univ 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ∅,
        HasDerivAt nonlinReactionTracePath
          (fun v : Fin 3 ↦ if v ∈ ({2} : Finset (Fin 3)) then (1 : ℝ) else 0) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ∅, ∀ O ∈ snsFeasible Finset.univ 1,
        ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (nonlinReactionTracePath t) ≤
          ∑ s ∈ ({2} : Finset (Fin 3)),
            Optimization.multilinearPartialDeriv f s (nonlinReactionTracePath t)) ∧
      (1 - Real.exp (-1)) * (snsOptValue f Finset.univ 1 - f ∅) ≤
        Optimization.multilinearExtension f (nonlinReactionTracePath 1) - f ∅ ∧
      nonlinReactionTracePath 1 ∈ snsRelaxedFeasible (Fin 3) 1 ∧
      cardPipageRound f 1 (nonlinReactionTracePath 1) ∈ snsFeasible Finset.univ 1 ∧
      Optimization.multilinearExtension f (nonlinReactionTracePath 1) ≤
        f (cardPipageRound f 1 (nonlinReactionTracePath 1)) ∧
      (1 - Real.exp (-1)) * (snsOptValue f Finset.univ 1 - f ∅) ≤
        f (cardPipageRound f 1 (nonlinReactionTracePath 1)) - f ∅ := by
  intro f
  have hx_cont : ContinuousOn nonlinReactionTracePath (Set.Icc 0 1) := by
    refine (continuous_pi fun v ↦ ?_).continuousOn
    by_cases hv : v = 2
    · simp only [nonlinReactionTracePath, hv, ↓reduceIte]; exact continuous_id'
    · simp only [nonlinReactionTracePath, hv, ↓reduceIte]; exact continuous_const
  have hx0 : nonlinReactionTracePath 0 = 0 := by
    ext v; by_cases hv : v = 2 <;> simp [nonlinReactionTracePath, hv]
  have hI_feas : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ∅,
      ({2} : Finset (Fin 3)) ∈ snsFeasible Finset.univ 1 := by
    intro t _; simp
  have hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ∅,
      HasDerivAt nonlinReactionTracePath
        (fun v : Fin 3 ↦ if v ∈ ({2} : Finset (Fin 3)) then (1 : ℝ) else 0) t := by
    intro t _
    refine hasDerivAt_pi.mpr fun v ↦ ?_
    by_cases hv : v = 2
    · rw [show (fun t : ℝ ↦ nonlinReactionTracePath t v) = fun t ↦ t by
          funext t; simp [nonlinReactionTracePath, hv],
        ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hv]) h]
      exact hasDerivAt_id' t
    · rw [show (fun t : ℝ ↦ nonlinReactionTracePath t v) = fun _ ↦ (0 : ℝ) by
          funext t; simp [nonlinReactionTracePath, hv],
        ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hv])]
      exact hasDerivAt_const t (0 : ℝ)
  have hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ ∅,
      ∀ O ∈ snsFeasible (Finset.univ : Finset (Fin 3)) 1,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (nonlinReactionTracePath t) ≤
        ∑ s ∈ ({2} : Finset (Fin 3)),
          Optimization.multilinearPartialDeriv f s (nonlinReactionTracePath t) := by
    intro t _ O hO
    rw [mem_snsFeasible_iff] at hO
    simp_rw [f, varObsTraceFn_nonlinReaction_partialDeriv]
    rw [Finset.sum_singleton]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hO.2 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, varObsTraceFn_nonlinReaction_singleton 2]
      norm_num
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton, varObsTraceFn_nonlinReaction_singleton s,
        varObsTraceFn_nonlinReaction_singleton 2]
      fin_cases s <;> norm_num
  exact ⟨hx_cont, hx0, hI_feas, hx_deriv, hgreedy,
    continuous_greedy_sns_guarantee_of_piecewise_set
      (B := ∅) (x := nonlinReactionTracePath) (I := fun _ ↦ ({2} : Finset (Fin 3)))
      (isPolymatroidFn_varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2)
      Set.finite_empty hx_cont hx0 hI_feas hx_deriv hgreedy⟩

/-- **Finite-horizon Euler continuous greedy guarantee on `nonlinReactionField` with `r = 1`**:
joint non-vacuity witness showing the constructive Euler continuous greedy pipeline satisfies the
exact `(1 - 1/e)` bound up to explicit `O(1 / T)` discretization error on the 2-species nonlinear
combustion vector field `nonlinReactionField`. -/
theorem euler_continuous_greedy_nonlinReaction_witness {T : ℕ} (hT : 1 ≤ T) :
    (1 - Real.exp (-1)) * snsOptValue
        (varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2)
        Finset.univ 1 -
        (((1 : ℕ) : ℝ) ^ 2 *
          ∑ v : Fin 3,
            varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {v}) /
          (2 * (T : ℝ)) ≤
      Optimization.multilinearExtension
        (varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2)
        (snsEulerContinuousGreedyVec
          (varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2) 1 T) ∧
      ∃ S ∈ snsFeasible Finset.univ 1,
        (1 - Real.exp (-1)) * snsOptValue
            (varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2)
            Finset.univ 1 -
            (((1 : ℕ) : ℝ) ^ 2 *
              ∑ v : Fin 3,
                varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {v}) /
              (2 * (T : ℝ)) ≤
          varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 S :=
  euler_continuous_greedy_sns_approx
    (isPolymatroidFn_varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2)
    1 hT

end DiscrepancyAndWitnesses

end Papers.arxiv_2408_03833
