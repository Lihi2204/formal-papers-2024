module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Fackrell, Hritika Gupta, Peter G.
   Taylor, "Performance Evaluation of Small Call Centres in a Transient Regime",
   arXiv:2403.16399, https://arxiv.org/abs/2403.16399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# First-Step Analysis, Sub-Markov Resolvents, and Laplace Systems for Transient Call Centres

Develops the general finite-state continuous-time Markov chain (CTMC) analytical engine underlying
transient performance evaluation of small call centres under standard Lean axioms:

1. **Poisson uniformization bridge**: identifies `(1 / lam) • Q + 1` with
   `Matrix.uniformizedChain Q lam`, establishes row-stochasticity whenever `0 < lam` dominates
   `|Q i i|`, and proves the convergent Poisson series representation of `NormedSpace.exp (t • Q)`.
2. **Sub-Markov and conservative Metzler resolvents**: introduces `IsSubMarkovGenerator`,
   `subMarkovExitRate`, and `ctmcResolvent`, proving entrywise nonnegativity and row-sum
   contraction of `NormedSpace.exp (t • Q)`, invertibility and entrywise nonnegativity of
   `s • 1 - Q` for `0 < s`, the unilateral Laplace transform identity
   `LaplaceTransform.realLaplaceTransform (fun t ↦ NormedSpace.exp (t • Q) i j) s =
   ctmcResolvent Q s i j`, and the scalar exponential sojourn-discount integral
   `integral_exp_sojourn_discount`.
3. **Cumulative transient cost**: defines `instantaneousCostRate`, `transientCost`, and
   `transientCostLaplace`, proving the Kolmogorov differential equations, the Chiera–Taylor
   first-step sojourn integral equation (`transientCost_eq_firstStep_integral`), and existence
   and uniqueness of the unilateral Laplace linear system (`transientCostLaplace_eq_div`,
   `eq_transientCostLaplace_of_eq_div`).
4. **State occupation times and uniform-arrival distributions**: defines `occupationTime`,
   `occupationTimeLaplace`, `arrivalStateDist`, and `arrivalStatePMF`, establishing total
   occupation conservation `∑ j, occupationTime Q T i j = T`, first-step and Laplace equations,
   and probability mass function properties for uniformly arriving callers on `(0, T)`.
5. **Killed waiting-time distributions and Laplace systems**: defines `killedWaitingExitRate`,
   `killedWaitingGenerator`, `killedWaitingProb`, `killedAbandonProb`, and `killedWaitingLaplace`
   for absorbing waiting-time chains with service rate `σ` and abandonment rate `α`, proving
   conservation of probability mass, monotonicity, uniform exponential survival decay and
   `y → ∞` absorption limits when `α ≥ θ > 0`, Laplace equations with uniqueness, and a concrete
   non-degenerate `Fin 2` waiting-time witness.

## Main declarations

* Uniformization bridge: `one_div_smul_add_one_eq_uniformizedChain`,
  `isStochasticMatrix_one_div_smul_add_one`, `hasSum_poisson_uniformization`,
  `exp_smul_eq_tsum_poisson_uniformization`, `poisson_uniformization`.
* Sub-Markov resolvents and Laplace transforms: `IsSubMarkovGenerator`, `subMarkovExitRate`,
  `IsMarkovGenerator.isSubMarkovGenerator`, `IsMarkovGenerator.subMarkovExitRate_eq_departureRate`,
  `isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator`,
  `sum_exp_smul_row_le_one_of_isSubMarkovGenerator`, `isUnit_smul_one_sub`, `ctmcResolvent`,
  `eq_ctmcResolvent_mulVec_of_smul_one_sub_mulVec`, `isEntrywiseNonneg_ctmcResolvent`,
  `integrableOn_exp_neg_mul_exp_smul_apply`, `realLaplaceTransform_exp_smul_apply`,
  `integral_exp_sojourn_discount`, `realLaplaceTransform_const_one`.
* Cumulative transient cost: `instantaneousCostRate`, `transientCost`, `transientCostLaplace`,
  `hasDerivAt_transientCost`, `transientCost_eq_firstStep_integral`,
  `transientCost_eq_firstStep_integral_of_rate_zero`, `integrableOn_exp_neg_mul_transientCost`,
  `transientCostLaplace_eq_resolvent`, `transientCostLaplace_eq_div`,
  `eq_transientCostLaplace_of_eq_div`.
* Occupation time and uniform-arrival state distribution: `occupationTime`,
  `occupationTimeLaplace`, `arrivalStateDist`, `arrivalStatePMF`, `sum_occupationTime_eq`,
  `occupationTime_eq_firstStep_integral`, `occupationTimeLaplace_eq_resolvent`,
  `occupationTimeLaplace_eq_div`, `eq_occupationTimeLaplace_of_eq_div`,
  `sum_arrivalStateDist_eq_one`, `arrivalStateDist_eq_setIntegral_Ioo`.
* Killed waiting-time CDFs and witness: `killedWaitingExitRate`, `killedWaitingGenerator`,
  `killedWaitingProb`, `killedAbandonProb`, `killedWaitingLaplace`,
  `isSubMarkovGenerator_killedWaitingGenerator`, `monotoneOn_killedWaitingProb`,
  `killedWaitingProb_add_killedAbandonProb_add_survival`,
  `sum_exp_killedWaitingGenerator_le_exp_neg`, `tendsto_killedWaitingProb_atTop`,
  `killedWaitingLimit_eq_one_sub_abandon`, `killedWaitingLimit_lt_one`,
  `killedWaitingLaplace_eq_div`, `eq_killedWaitingLaplace_of_eq_div`,
  `finTwoWaitingWitness_properties`.

## Source correspondence

* Section 1, Equation `\eqref{eq:uniformisation}` (`main.tex` lines 197–205):
  `one_div_smul_add_one_eq_uniformizedChain`, `isStochasticMatrix_one_div_smul_add_one`,
  `hasSum_poisson_uniformization`, `exp_smul_eq_tsum_poisson_uniformization`,
  `poisson_uniformization`.
* Section 2.4, Equation `\eqref{eq:disc}` (`main.tex` lines 433–447):
  `integral_exp_sojourn_discount`.
* Section 4.3, Equations `\eqref{eq:4level_test}`–`\eqref{eq:LT}` and Appendix B (`main.tex`
  lines 618–663, 1495–1514): `IsSubMarkovGenerator`, `ctmcResolvent`,
  `realLaplaceTransform_exp_smul_apply`, `instantaneousCostRate`, `transientCost`,
  `transientCostLaplace`, `hasDerivAt_transientCost`, `transientCost_eq_firstStep_integral`,
  `transientCost_eq_firstStep_integral_of_rate_zero`, `transientCostLaplace_eq_resolvent`,
  `transientCostLaplace_eq_div`, `eq_transientCostLaplace_of_eq_div`.
* Section 4.5.1–4.5.2 and Appendix C (`main.tex` lines 825–858, 1516–1535):
  `occupationTime`, `occupationTimeLaplace`, `arrivalStateDist`, `arrivalStatePMF`,
  `sum_occupationTime_eq`, `occupationTime_eq_firstStep_integral`,
  `occupationTimeLaplace_eq_div`, `eq_occupationTimeLaplace_of_eq_div`,
  `sum_arrivalStateDist_eq_one`, `arrivalStateDist_eq_setIntegral_Ioo`.
* Section 4.5.3–4.5.6 and Appendix D (`main.tex` lines 860–931, 1537–1579):
  `killedWaitingExitRate`, `killedWaitingGenerator`, `killedWaitingProb`, `killedAbandonProb`,
  `killedWaitingLaplace`, `killedWaitingProb_add_killedAbandonProb_add_survival`,
  `tendsto_killedWaitingProb_atTop`, `killedWaitingLimit_eq_one_sub_abandon`,
  `killedWaitingLaplace_eq_div`, `eq_killedWaitingLaplace_of_eq_div`,
  `realLaplaceTransform_const_one`.

## Formalization Notes

None in the general CTMC first-step and Laplace framework formalized in this module.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2403_16399

/-! ### 1. Poisson uniformization bridge -/

section PoissonUniformization
variable {S : Type*} [DecidableEq S]
/-- `(1 / lam) • Q + 1` coincides with `Matrix.uniformizedChain Q lam`. -/
theorem one_div_smul_add_one_eq_uniformizedChain (Q : Matrix S S ℝ) (lam : ℝ) :
    ((1 / lam) • Q + 1 : Matrix S S ℝ) = Matrix.uniformizedChain Q lam := by
  rw [Matrix.uniformizedChain_def, one_div, add_comm]
variable [Fintype S]
/-- For a conservative Markov generator `Q` and clock rate `0 < lam` dominating `|Q i i|`, the
uniformized matrix `(1 / lam) • Q + 1` is row-stochastic. -/
theorem isStochasticMatrix_one_div_smul_add_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : ℝ} (hlam : 0 < lam) (hbound : ∀ i, |Q i i| ≤ lam) :
    ProbabilityTheory.IsStochasticMatrix (((1 / lam) • Q + 1 : Matrix S S ℝ)) := by
  rw [one_div_smul_add_one_eq_uniformizedChain]
  refine Matrix.isStochasticMatrix_uniformizedChain hQ hlam fun i ↦ ?_
  rw [hQ.departureRate_eq_neg_diag i]; exact (neg_le_abs (Q i i)).trans (hbound i)
/-- Convergent Poisson series representation of `NormedSpace.exp (t • Q)` in powers of
`(1 / lam) • Q + 1` for any `lam ≠ 0`. -/
theorem hasSum_poisson_uniformization (Q : Matrix S S ℝ) {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (Real.exp (-lam * t) * ((lam * t) ^ k / (Nat.factorial k : ℝ))) •
      (((1 / lam) • Q + 1 : Matrix S S ℝ) ^ k)) (NormedSpace.exp (t • Q)) := by
  simpa only [one_div_smul_add_one_eq_uniformizedChain, neg_mul] using
    Matrix.hasSum_exp_smul_uniformizedChain Q hlam t
/-- `tsum` Poisson uniformization identity expressing `NormedSpace.exp (t • Q)` as a Poisson
mixture of discrete-time powers `((1 / lam) • Q + 1) ^ k` for `lam ≠ 0`. -/
theorem exp_smul_eq_tsum_poisson_uniformization (Q : Matrix S S ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (t : ℝ) : NormedSpace.exp (t • Q) = ∑' k : ℕ,
      (Real.exp (-lam * t) * ((lam * t) ^ k / (Nat.factorial k : ℝ))) •
        (((1 / lam) • Q + 1 : Matrix S S ℝ) ^ k) :=
  (hasSum_poisson_uniformization Q hlam t).tsum_eq.symm
/-- Complete Poisson uniformization bridge for a conservative Markov generator `Q` at rate
`0 < lam` with `∀ i, |Q i i| ≤ lam` and horizon `0 ≤ t`. -/
theorem poisson_uniformization {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {lam : ℝ}
    (hlam : 0 < lam) (hbound : ∀ i, |Q i i| ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (((1 / lam) • Q + 1 : Matrix S S ℝ)) ∧
      ProbabilityTheory.IsStochasticMatrix (NormedSpace.exp (t • Q)) ∧
      HasSum (fun k : ℕ ↦ (Real.exp (-lam * t) * ((lam * t) ^ k / (Nat.factorial k : ℝ))) •
        (((1 / lam) • Q + 1 : Matrix S S ℝ) ^ k)) (NormedSpace.exp (t • Q)) ∧
      NormedSpace.exp (t • Q) = ∑' k : ℕ,
        (Real.exp (-lam * t) * ((lam * t) ^ k / (Nat.factorial k : ℝ))) •
          (((1 / lam) • Q + 1 : Matrix S S ℝ) ^ k) :=
  ⟨isStochasticMatrix_one_div_smul_add_one hQ hlam hbound, Matrix.isStochasticMatrix_exp_smul hQ ht,
    hasSum_poisson_uniformization Q hlam.ne' t,
    exp_smul_eq_tsum_poisson_uniformization Q hlam.ne' t⟩
end PoissonUniformization

/-! ### 2. Sub-Markov and conservative Metzler resolvents and exponential Laplace transforms -/

section SubMarkovResolvent
/-- A square real matrix `Q : Matrix S S ℝ` on a finite state space is a **sub-Markov generator**
if it is Metzler (nonnegative off-diagonal entries) and every row sum is nonpositive. -/
def IsSubMarkovGenerator {S : Type*} [Fintype S] (Q : Matrix S S ℝ) : Prop :=
  Q.IsMetzler ∧ ∀ i, ∑ j, Q i j ≤ 0
/-- Definitional expansion of `IsSubMarkovGenerator`. -/
theorem isSubMarkovGenerator_def {S : Type*} [Fintype S] (Q : Matrix S S ℝ) :
    IsSubMarkovGenerator Q ↔ Q.IsMetzler ∧ ∀ i, ∑ j, Q i j ≤ 0 := Iff.rfl
/-- `IsSubMarkovGenerator Q` holds iff `Q` is Metzler and has nonpositive row sums. -/
@[simp, grind =] theorem isSubMarkovGenerator_iff {S : Type*} [Fintype S] {Q : Matrix S S ℝ} :
    IsSubMarkovGenerator Q ↔ Q.IsMetzler ∧ ∀ i, ∑ j, Q i j ≤ 0 := Iff.rfl
/-- Every sub-Markov generator is a Metzler matrix. -/
theorem IsSubMarkovGenerator.isMetzler {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) : Q.IsMetzler := hQ.1
/-- Off-diagonal entries of a sub-Markov generator are nonnegative. -/
theorem IsSubMarkovGenerator.offDiag {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {i j : S} (hij : i ≠ j) : 0 ≤ Q i j := hQ.1.offDiag hij
/-- Every row of a sub-Markov generator has nonpositive sum. -/
theorem IsSubMarkovGenerator.row_sum_nonpos {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) (i : S) : ∑ j, Q i j ≤ 0 := hQ.2 i
/-- Every conservative Markov generator is a sub-Markov generator. -/
theorem IsMarkovGenerator.isSubMarkovGenerator {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : IsSubMarkovGenerator Q :=
  ⟨hQ.isMetzler, fun i ↦ (hQ.row_sum i).le⟩
/-- Total exit rate `-Q i i` (including both internal transitions and killing) from state `i`. -/
def subMarkovExitRate {S : Type*} (Q : Matrix S S ℝ) (i : S) : ℝ := -Q i i
/-- Definitional expansion of `subMarkovExitRate`. -/
theorem subMarkovExitRate_def {S : Type*} (Q : Matrix S S ℝ) (i : S) :
    subMarkovExitRate Q i = -Q i i := rfl
/-- Evaluation of `subMarkovExitRate` at state `i`. -/
@[simp, grind =] theorem subMarkovExitRate_apply {S : Type*} (Q : Matrix S S ℝ) (i : S) :
    subMarkovExitRate Q i = -Q i i := rfl
/-- The exit rate `-Q i i` of a sub-Markov generator is nonnegative at every state. -/
theorem subMarkovExitRate_nonneg {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) (i : S) : 0 ≤ subMarkovExitRate Q i := by
  classical
  rw [subMarkovExitRate_def]
  have hrow : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j ≤ 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hQ.row_sum_nonpos i
  linarith [Finset.sum_nonneg (s := Finset.univ.erase i) (f := fun j ↦ Q i j) fun _ hj ↦
    hQ.offDiag (Finset.ne_of_mem_erase hj).symm]
/-- Diagonal entries of a sub-Markov generator are nonpositive. -/
theorem IsSubMarkovGenerator.diag_nonpos {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) (i : S) : Q i i ≤ 0 := by
  linarith [subMarkovExitRate_nonneg hQ i, subMarkovExitRate_def Q i]
/-- For a sub-Markov generator, `Matrix.departureRate Q i ≤ subMarkovExitRate Q i`. -/
theorem departureRate_le_subMarkovExitRate {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q) (i : S) :
    Matrix.departureRate Q i ≤ subMarkovExitRate Q i := by
  rw [Matrix.departureRate_def, subMarkovExitRate_def]
  have hrow : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j ≤ 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hQ.row_sum_nonpos i
  linarith
/-- For a conservative Markov generator, `subMarkovExitRate Q i = Matrix.departureRate Q i`. -/
theorem IsMarkovGenerator.subMarkovExitRate_eq_departureRate {S : Type*} [Fintype S]
    [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (i : S) :
    subMarkovExitRate Q i = Matrix.departureRate Q i := by
  rw [subMarkovExitRate_def, hQ.departureRate_eq_neg_diag i]
section SubMarkovSemigroup
variable {S : Type*} [Fintype S] [DecidableEq S]
private lemma sum_one_row (i : S) : ∑ j : S, (1 : Matrix S S ℝ) i j = 1 := by
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ Matrix.one_apply_ne hji.symm) (by simp)]
  exact Matrix.one_apply_eq i
private lemma linfty_opNorm_le_of_nonneg_row_sum {A : Matrix S S ℝ} (hA : A.IsEntrywiseNonneg)
    {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i, ∑ j, A i j ≤ C) :
    (open scoped Matrix.Norms.Operator in ‖A‖) ≤ C := by
  open scoped Matrix.Norms.Operator in rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : S ↦ ∑ j : S, ‖A i j‖₊) ≤ Real.toNNReal C :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC]; push_cast
      have habs : ∑ j : S, |A i j| = ∑ j : S, A i j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA.apply i j)
      simpa [Real.norm_eq_abs, habs] using hrow i
  exact (show ((Finset.univ.sup fun i : S ↦ ∑ j : S, ‖A i j‖₊ : NNReal) : ℝ) ≤
    (Real.toNNReal C : ℝ) by exact_mod_cast hsup).trans (Real.coe_toNNReal _ hC).le
/-- For `IsSubMarkovGenerator Q` and `0 ≤ t`, `NormedSpace.exp (t • Q)` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • Q)).IsEntrywiseNonneg :=
  (Matrix.isMetzler_iff_forall_exp_nonneg Q).mp hQ.isMetzler t ht
/-- For `IsSubMarkovGenerator Q` and `0 ≤ t`, every row of `NormedSpace.exp (t • Q)` sums to `≤ 1`.
-/
theorem sum_exp_smul_row_le_one_of_isSubMarkovGenerator {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {t : ℝ} (ht : 0 ≤ t) (i : S) :
    ∑ j, NormedSpace.exp (t • Q) i j ≤ 1 := by
  have hftc := congr_fun (congr_fun (Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 t) i)
  have hsum_sub : (∑ j, NormedSpace.exp (t • Q) i j) - 1 =
      ∑ j, Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q) * Q) 0 t i j := by
    calc (∑ j, NormedSpace.exp (t • Q) i j) - 1
        = ∑ j, (NormedSpace.exp (t • Q) - NormedSpace.exp ((0 : ℝ) • Q)) i j := by
            simp only [Matrix.sub_apply, Finset.sum_sub_distrib, zero_smul, NormedSpace.exp_zero,
              sum_one_row]
      _ = ∑ j, Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q) * Q) 0 t i j :=
            Finset.sum_congr rfl fun j _ ↦ hftc j
  rw [Matrix.sum_matrixIntervalIntegral_row i fun j ↦
    Matrix.intervalIntegrable_matrix_mul_apply (Matrix.continuous_exp_smul Q)
      continuous_const 0 t i j] at hsum_sub
  have hneg : 0 ≤ ∫ u in (0 : ℝ)..t, -(∑ j, (NormedSpace.exp (u • Q) * Q) i j) := by
    refine intervalIntegral.integral_nonneg ht fun u hu ↦ ?_
    have hswap : ∑ j, (NormedSpace.exp (u • Q) * Q) i j =
        ∑ k, NormedSpace.exp (u • Q) i k * ∑ j, Q k j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap, neg_nonneg]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos
      ((isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hQ hu.1).apply i k)
      (hQ.row_sum_nonpos k)
  rw [intervalIntegral.integral_neg] at hneg; linarith
/-- Every entry of `NormedSpace.exp (t • Q)` is at most `1` for `IsSubMarkovGenerator Q` and
`0 ≤ t`. -/
theorem exp_smul_apply_le_one_of_isSubMarkovGenerator {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    NormedSpace.exp (t • Q) i j ≤ 1 :=
  (Finset.single_le_sum
    (fun k _ ↦ (isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hQ ht).apply i k)
    (Finset.mem_univ j)).trans (sum_exp_smul_row_le_one_of_isSubMarkovGenerator hQ ht i)
/-- `L∞` operator-norm contraction `‖NormedSpace.exp (t • Q)‖ ≤ 1` for `IsSubMarkovGenerator Q` and
`0 ≤ t`. -/
theorem linfty_opNorm_exp_smul_le_one_of_isSubMarkovGenerator {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {t : ℝ} (ht : 0 ≤ t) :
    (open scoped Matrix.Norms.Operator in ‖NormedSpace.exp (t • Q)‖) ≤ 1 :=
  linfty_opNorm_le_of_nonneg_row_sum (isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hQ ht)
    zero_le_one (sum_exp_smul_row_le_one_of_isSubMarkovGenerator hQ ht)
private lemma shifted_resolvent_aux {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q) {s : ℝ}
    (hs : 0 < s) : ∃ (c : ℝ) (A : Matrix S S ℝ), 0 < c ∧ A.IsEntrywiseNonneg ∧
      (open scoped Matrix.Norms.Operator in ‖A‖) < 1 ∧
      s • (1 : Matrix S S ℝ) - Q = c • (1 - A) := by
  let Λ : ℝ := ∑ k : S, subMarkovExitRate Q k
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun k _ ↦ subMarkovExitRate_nonneg hQ k
  have hc : 0 < s + Λ := by linarith
  let M : Matrix S S ℝ := Λ • (1 : Matrix S S ℝ) + Q
  have hM_nn : M.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hle := Finset.single_le_sum (fun k _ ↦ subMarkovExitRate_nonneg hQ k) (Finset.mem_univ i)
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [subMarkovExitRate_def Q i]
    · simpa [M, hij] using hQ.offDiag hij
  have hM_row : ∀ i, ∑ j, M i j ≤ Λ := fun i ↦ by
    have h1 : ∑ j : S, (Λ • (1 : Matrix S S ℝ)) i j = Λ := by
      simp [Matrix.smul_apply, ← Finset.mul_sum, sum_one_row i]
    calc ∑ j, M i j = (∑ j, (Λ • (1 : Matrix S S ℝ)) i j) + ∑ j, Q i j := by
          simp [M, Finset.sum_add_distrib]
      _ ≤ Λ + 0 := add_le_add h1.le (hQ.row_sum_nonpos i)
      _ = Λ := add_zero Λ
  let A : Matrix S S ℝ := (s + Λ)⁻¹ • M
  have hA_nn : A.IsEntrywiseNonneg := hM_nn.smul (inv_nonneg.mpr hc.le)
  have hA_le : (open scoped Matrix.Norms.Operator in ‖A‖) ≤ Λ / (s + Λ) :=
    linfty_opNorm_le_of_nonneg_row_sum hA_nn (div_nonneg hΛ_nn hc.le) fun i ↦ by
      simp only [A, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hM_row i) (inv_nonneg.mpr hc.le)
  refine ⟨s + Λ, A, hc, hA_nn, hA_le.trans_lt ((div_lt_one hc).mpr (by linarith)), ?_⟩
  dsimp only [A]
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  ext i j; simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- For any sub-Markov generator `Q` and spectral parameter `0 < s`, `s • 1 - Q` is invertible. -/
theorem isUnit_smul_one_sub {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q) {s : ℝ}
    (hs : 0 < s) : IsUnit (s • (1 : Matrix S S ℝ) - Q) := by
  obtain ⟨c, A, hc, -, hA_norm, hfac⟩ := shifted_resolvent_aux hQ hs
  have huA : IsUnit (1 - A) :=
    open scoped Matrix.Norms.Operator in Matrix.isUnit_one_sub_of_norm_lt_one hA_norm
  have huc : IsUnit (c • (1 : Matrix S S ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc.ne',
        one_smul]⟩, rfl⟩
  rw [hfac]; simpa [Matrix.smul_mul, Matrix.one_mul] using huc.mul huA
/-- Resolvent matrix `(s • 1 - Q)⁻¹` of a continuous-time Markov or sub-Markov generator `Q`. -/
noncomputable def ctmcResolvent (Q : Matrix S S ℝ) (s : ℝ) : Matrix S S ℝ :=
  (s • (1 : Matrix S S ℝ) - Q)⁻¹
/-- Definitional expansion of `ctmcResolvent`. -/
theorem ctmcResolvent_def (Q : Matrix S S ℝ) (s : ℝ) :
    ctmcResolvent Q s = (s • (1 : Matrix S S ℝ) - Q)⁻¹ := rfl
/-- Entrywise evaluation of `ctmcResolvent`. -/
theorem ctmcResolvent_apply (Q : Matrix S S ℝ) (s : ℝ) (i j : S) :
    ctmcResolvent Q s i j = (s • (1 : Matrix S S ℝ) - Q)⁻¹ i j := rfl
/-- Right resolvent inverse identity `(s • 1 - Q) * ctmcResolvent Q s = 1` for `0 < s`. -/
theorem smul_one_sub_mul_ctmcResolvent {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q)
    {s : ℝ} (hs : 0 < s) : (s • (1 : Matrix S S ℝ) - Q) * ctmcResolvent Q s = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub hQ hs))
/-- Left resolvent inverse identity `ctmcResolvent Q s * (s • 1 - Q) = 1` for `0 < s`. -/
theorem ctmcResolvent_mul_smul_one_sub {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q)
    {s : ℝ} (hs : 0 < s) : ctmcResolvent Q s * (s • (1 : Matrix S S ℝ) - Q) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub hQ hs))
/-- Unique solvability of `(s • 1 - Q) *ᵥ x = y` via `ctmcResolvent Q s` for `0 < s`. -/
theorem eq_ctmcResolvent_mulVec_of_smul_one_sub_mulVec {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {s : ℝ} (hs : 0 < s) (x y : S → ℝ) :
    (s • (1 : Matrix S S ℝ) - Q) *ᵥ x = y ↔ x = ctmcResolvent Q s *ᵥ y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, ctmcResolvent_mul_smul_one_sub hQ hs, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, smul_one_sub_mul_ctmcResolvent hQ hs, Matrix.one_mulVec]
omit [Fintype S] [DecidableEq S] in
private lemma tsum_diag_ge_of_nonneg {f : ℕ → Matrix S S ℝ} (hsum : Summable f)
    (hnn : ∀ k, (f k).IsEntrywiseNonneg) (i : S) : f 0 i i ≤ (∑' k : ℕ, f k) i i := by
  let eval : Matrix S S ℝ →+ ℝ := ⟨⟨fun B ↦ B i i, rfl⟩, fun _ _ ↦ rfl⟩
  have hhas : HasSum (fun k : ℕ ↦ f k i i) ((∑' k : ℕ, f k) i i) :=
    (hsum.hasSum.map eval (continuous_apply_apply i i)).congr_fun fun _ ↦ rfl
  rw [← hhas.tsum_eq]
  exact Summable.le_tsum hhas.summable 0 fun k _ ↦ (hnn k).apply i i
/-- For `IsSubMarkovGenerator Q` and `0 < s`, `ctmcResolvent Q s` is entrywise nonnegative with
strictly positive diagonal entries. -/
theorem isEntrywiseNonneg_ctmcResolvent_and_diag_pos {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {s : ℝ} (hs : 0 < s) :
    (ctmcResolvent Q s).IsEntrywiseNonneg ∧ ∀ i, 0 < ctmcResolvent Q s i i := by
  obtain ⟨c, A, hc, hA_nn, hA_norm, hfac⟩ := shifted_resolvent_aux hQ hs
  have huA : IsUnit (1 - A) :=
    open scoped Matrix.Norms.Operator in Matrix.isUnit_one_sub_of_norm_lt_one hA_norm
  have hinv_eq : ctmcResolvent Q s = c⁻¹ • (1 - A)⁻¹ := by
    rw [ctmcResolvent_def, hfac]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    exact Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det _).mp huA)
  have hsum : Summable fun k : ℕ ↦ A ^ k :=
    open scoped Matrix.Norms.Operator in summable_geometric_of_norm_lt_one hA_norm
  have htsum_eq := Matrix.inv_one_sub_eq_tsum_pow_of_norm_lt_one hA_norm
  have htsum_nn : ((1 - A)⁻¹).IsEntrywiseNonneg := by
    rw [htsum_eq]; exact Matrix.isEntrywiseNonneg_tsum hsum fun k ↦ hA_nn.pow k
  refine ⟨by rw [hinv_eq]; exact htsum_nn.smul (inv_nonneg.mpr hc.le), fun i ↦ ?_⟩
  rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, htsum_eq]
  refine mul_pos (inv_pos.mpr hc) ?_
  have hge := tsum_diag_ge_of_nonneg hsum (fun k ↦ hA_nn.pow k) i
  have h0 : (A ^ 0) i i = 1 := by simp
  linarith
/-- Entrywise nonnegativity of `ctmcResolvent Q s` for `IsSubMarkovGenerator Q` and `0 < s`. -/
theorem isEntrywiseNonneg_ctmcResolvent {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q)
    {s : ℝ} (hs : 0 < s) : (ctmcResolvent Q s).IsEntrywiseNonneg :=
  (isEntrywiseNonneg_ctmcResolvent_and_diag_pos hQ hs).1
omit [Fintype S] [DecidableEq S] in
private lemma tendsto_zero_of_norm_le_exp_neg {g : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hb : ∀ {t : ℝ}, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (-c * t)) : Tendsto g atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun t : ℝ ↦ C * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc) tendsto_id)).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using hb ht
/-- Integrability of `t ↦ e^{-s t} (exp (t • Q))_{i,j}` on `(0, ∞)` for `IsSubMarkovGenerator Q`
and `0 < s`. -/
theorem integrableOn_exp_neg_mul_exp_smul_apply {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q)
    {s : ℝ} (hs : 0 < s) (i j : S) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) i j) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) i j :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul Q))
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn := (isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hQ (le_of_lt ht)).apply i j
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (exp_smul_apply_le_one_of_isSubMarkovGenerator hQ (le_of_lt ht) i j)
/-- Unilateral real Laplace transform of `t ↦ NormedSpace.exp (t • Q) i j` equals
`ctmcResolvent Q s i j` for any sub-Markov generator `Q` and `0 < s`. -/
theorem realLaplaceTransform_exp_smul_apply {Q : Matrix S S ℝ} (hQ : IsSubMarkovGenerator Q)
    {s : ℝ} (hs : 0 < s) (i j : S) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ NormedSpace.exp (t • Q) i j) s =
      ctmcResolvent Q s i j := by
  let L : Matrix S S ℝ := fun a b ↦
    LaplaceTransform.realLaplaceTransform (fun t ↦ NormedSpace.exp (t • Q) a b) s
  suffices hmul : L * (s • (1 : Matrix S S ℝ) - Q) = 1 by
    have hL : L = ctmcResolvent Q s := by
      calc L = L * ((s • (1 : Matrix S S ℝ) - Q) * ctmcResolvent Q s) := by
            rw [smul_one_sub_mul_ctmcResolvent hQ hs, Matrix.mul_one]
        _ = (L * (s • (1 : Matrix S S ℝ) - Q)) * ctmcResolvent Q s := (Matrix.mul_assoc _ _ _).symm
        _ = ctmcResolvent Q s := by rw [hmul, Matrix.one_mul]
    exact congr_fun (congr_fun hL i) j
  ext a b
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) a b
  let f' : ℝ → ℝ := fun t ↦
    -s * (Real.exp (-s * t) * NormedSpace.exp (t • Q) a b) +
      Real.exp (-s * t) * (NormedSpace.exp (t • Q) * Q) a b
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    exact (hd1.mul (Matrix.hasDerivAt_exp_smul_const_apply Q t a b)).congr_deriv
      (by dsimp [f']; ring)
  have hf'_eq : f' = fun t ↦ -∑ k : S, (Real.exp (-s * t) * NormedSpace.exp (t • Q) a k) *
      (s • (1 : Matrix S S ℝ) - Q) k b := funext fun t ↦ by
    have h1 : Real.exp (-s * t) * NormedSpace.exp (t • Q) a b =
        ∑ k : S, (Real.exp (-s * t) * NormedSpace.exp (t • Q) a k) * (1 : Matrix S S ℝ) k b := by
      rw [Finset.sum_eq_single b (fun k _ hkb ↦ by simp [Matrix.one_apply_ne hkb]) (by simp)]; simp
    simp only [f', Matrix.mul_apply]
    rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hf'_int : IntegrableOn f' (Ioi 0) := by
    rw [hf'_eq]
    exact (integrable_finsetSum _ fun k _ ↦
      (integrableOn_exp_neg_mul_exp_smul_apply hQ hs a k).mul_const _).neg
  have hlim : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_norm_le_exp_neg (C := 1) hs fun {t} ht ↦ by
      have hnn := (isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hQ ht).apply a b
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (exp_smul_apply_le_one_of_isSubMarkovGenerator hQ ht a b)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hlim
  have hf0 : f 0 = (1 : Matrix S S ℝ) a b := by simp [f, zero_smul, NormedSpace.exp_zero]
  rw [hf0, zero_sub] at hftc
  have hint_sum : ∫ t in Ioi (0 : ℝ), f' t = -((L * (s • (1 : Matrix S S ℝ) - Q)) a b) := by
    rw [hf'_eq, integral_neg, integral_finsetSum _ fun k _ ↦
      (integrableOn_exp_neg_mul_exp_smul_apply hQ hs a k).mul_const _, Matrix.mul_apply]
    simp only [L, LaplaceTransform.realLaplaceTransform_def, integral_mul_const]
  linarith
end SubMarkovSemigroup
/-- Exponential(`κ`) sojourn-time discount identity: for `0 < κ` and `0 ≤ δ`,
`∫ t in (0, ∞), κ e^{-κ t} e^{-δ t} dt = κ / (δ + κ)`. -/
theorem integral_exp_sojourn_discount {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * Real.exp (-δ * t)) = κ / (δ + κ) := by
  have hpos : 0 < δ + κ := by linarith
  have hcongr : (fun t : ℝ ↦ κ * Real.exp (-κ * t) * Real.exp (-δ * t)) =
      fun t : ℝ ↦ κ * Real.exp (-(δ + κ) * t) := by
    ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hpos) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hpos.ne']
/-- Unilateral real Laplace transform of the constant unit function `1` is `1 / s` for `0 < s`. -/
theorem realLaplaceTransform_const_one {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun _ ↦ (1 : ℝ)) s = 1 / s := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  simp only [mul_one]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero, Real.exp_zero]
  field_simp [hs.ne']
end SubMarkovResolvent

/-! ### 3. Cumulative transient cost: Kolmogorov ODE, first-step integral equation, and Laplace -/

section TransientCost
variable {S : Type*} [Fintype S] [DecidableEq S]
private lemma matrixIntervalIntegral_exp_mulVec_apply (Q : Matrix S S ℝ) (v : S → ℝ) (T : ℝ)
    (i : S) : (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ v) i =
      ∫ u in (0 : ℝ)..T, (NormedSpace.exp (u • Q) *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.matrixIntervalIntegral_apply]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul Q)
      0 T i j).mul_const (v j)]
  exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_mul_const (v j) _).symm
private lemma exp_smul_mulVec_eq_mulVec_integral_add (Q : Matrix S S ℝ) (v : S → ℝ) (T : ℝ) :
    NormedSpace.exp (T • Q) *ᵥ v =
      Q *ᵥ (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ v) + v := by
  have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 T
  have hcomm : (fun u : ℝ ↦ NormedSpace.exp (u • Q) * Q) =
      fun u : ℝ ↦ Q * NormedSpace.exp (u • Q) := funext fun u ↦ Matrix.exp_smul_mul_self Q u
  rw [hcomm, Matrix.matrixIntervalIntegral_const_mul Q fun k j ↦
    Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul Q) 0 T k j,
    zero_smul, NormedSpace.exp_zero] at hftc
  rw [eq_add_of_sub_eq hftc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
private lemma hasDerivAt_matrixIntervalIntegral_exp_mulVec (Q : Matrix S S ℝ) (v : S → ℝ) (T : ℝ)
    (i : S) : HasDerivAt
      (fun u ↦ (Matrix.matrixIntervalIntegral (fun τ ↦ NormedSpace.exp (τ • Q)) 0 u *ᵥ v) i)
      ((NormedSpace.exp (T • Q) *ᵥ v) i) T := by
  simp_rw [matrixIntervalIntegral_exp_mulVec_apply]
  have hcont : Continuous fun u : ℝ ↦ (NormedSpace.exp (u • Q) *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul Q)).mul continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 T)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 T)) hcont.continuousAt
private lemma integrableOn_and_laplace_matrixIntervalIntegral_exp_mulVec {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) (v : S → ℝ) {s : ℝ} (hs : 0 < s) (i : S) :
    IntegrableOn (fun T : ℝ ↦ Real.exp (-s * T) *
      (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ v) i) (Ioi 0) ∧
    LaplaceTransform.realLaplaceTransform
      (fun T ↦ (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ v) i) s =
      (ctmcResolvent Q s *ᵥ (s⁻¹ • v)) i := by
  let g : ℝ → ℝ := fun T ↦
    (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ v) i
  let M : ℝ := ∑ j : S, |v j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (v j)
  have hg_bound : ∀ {T : ℝ}, 0 ≤ T → |g T| ≤ M * T := fun {T} hT ↦ by
    have hpt : ∀ u ∈ Icc (0 : ℝ) T, |(NormedSpace.exp (u • Q) *ᵥ v) i| ≤ M := fun u hu ↦ by
      have hnn := isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hQ hu.1
      calc |(NormedSpace.exp (u • Q) *ᵥ v) i|
          ≤ ∑ j, |NormedSpace.exp (u • Q) i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, NormedSpace.exp (u • Q) i j * |v j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hnn.apply i j)]
        _ ≤ ∑ j, 1 * |v j| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (exp_smul_apply_le_one_of_isSubMarkovGenerator hQ hu.1 i j)
              (abs_nonneg (v j))
        _ = M := by simp [M]
    have hcont : Continuous fun u : ℝ ↦ |(NormedSpace.exp (u • Q) *ᵥ v) i| := by
      simp only [Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul Q)).mul continuous_const).abs
    calc |g T| = |∫ u in (0 : ℝ)..T, (NormedSpace.exp (u • Q) *ᵥ v) i| := by
            dsimp [g]; rw [matrixIntervalIntegral_exp_mulVec_apply]
      _ ≤ ∫ u in (0 : ℝ)..T, |(NormedSpace.exp (u • Q) *ᵥ v) i| :=
            intervalIntegral.abs_integral_le_integral_abs hT
      _ ≤ ∫ _ in (0 : ℝ)..T, M := intervalIntegral.integral_mono_on hT
            (hcont.intervalIntegrable 0 T) intervalIntegrable_const hpt
      _ = M * T := by simp [mul_comm]
  have hs2 : 0 < s / 2 := half_pos hs
  have hdom_pt : ∀ {T : ℝ}, 0 ≤ T →
      ‖Real.exp (-s * T) * g T‖ ≤ (M * (s / 2)⁻¹) * Real.exp (-(s / 2) * T) := fun {T} hT ↦ by
    have hlin : (s / 2) * T ≤ Real.exp ((s / 2) * T) :=
      (by linarith : (s / 2) * T ≤ (s / 2) * T + 1).trans (Real.add_one_le_exp ((s / 2) * T))
    have hT_le : T ≤ (s / 2)⁻¹ * Real.exp ((s / 2) * T) := by
      calc T = (s / 2)⁻¹ * ((s / 2) * T) := by field_simp [hs2.ne']
        _ ≤ (s / 2)⁻¹ * Real.exp ((s / 2) * T) :=
            mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hs2.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * T) * |g T|
        ≤ Real.exp (-s * T) * (M * T) :=
          mul_le_mul_of_nonneg_left (hg_bound hT) (Real.exp_pos _).le
      _ ≤ Real.exp (-s * T) * (M * ((s / 2)⁻¹ * Real.exp ((s / 2) * T))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_le hM_nn) (Real.exp_pos _).le
      _ = (M * (s / 2)⁻¹) * (Real.exp (-s * T) * Real.exp ((s / 2) * T)) := by ring
      _ = (M * (s / 2)⁻¹) * Real.exp (-(s / 2) * T) := by rw [← Real.exp_add]; congr 2; ring
  have hg_cont : Continuous g :=
    Differentiable.continuous fun T ↦
      (hasDerivAt_matrixIntervalIntegral_exp_mulVec Q v T i).differentiableAt
  have hint_g : IntegrableOn (fun T : ℝ ↦ Real.exp (-s * T) * g T) (Ioi 0) := by
    have hcont : Continuous fun T : ℝ ↦ Real.exp (-s * T) * g T :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs2) 0).const_mul (M * (s / 2)⁻¹)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT using hdom_pt (le_of_lt hT)
  refine ⟨hint_g, ?_⟩
  let H : ℝ → ℝ := fun T ↦ Real.exp (-s * T) * g T
  let H' : ℝ → ℝ := fun T ↦
    -s * (Real.exp (-s * T) * g T) + Real.exp (-s * T) * (NormedSpace.exp (T • Q) *ᵥ v) i
  have hH_deriv : ∀ T ∈ Ici (0 : ℝ), HasDerivAt H (H' T) T := fun T _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * T)) T := by
      simpa [mul_comm] using ((hasDerivAt_id T).const_mul (-s)).exp
    exact (hd1.mul (hasDerivAt_matrixIntervalIntegral_exp_mulVec Q v T i)).congr_deriv
      (by dsimp [H', g]; ring)
  have heq_ev : (fun T : ℝ ↦ Real.exp (-s * T) * (NormedSpace.exp (T • Q) *ᵥ v) i) =
      fun T : ℝ ↦ ∑ j : S, (Real.exp (-s * T) * NormedSpace.exp (T • Q) i j) * v j := by
    ext T; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hint_expv : IntegrableOn
      (fun T : ℝ ↦ Real.exp (-s * T) * (NormedSpace.exp (T • Q) *ᵥ v) i) (Ioi 0) := by
    rw [heq_ev]
    exact integrable_finsetSum _ fun j _ ↦
      (integrableOn_exp_neg_mul_exp_smul_apply hQ hs i j).mul_const (v j)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv
    ((hint_g.const_mul (-s)).add hint_expv)
    (tendsto_zero_of_norm_le_exp_neg hs2 hdom_pt)
  have hH0 : H 0 = 0 := by simp [H, g]
  rw [hH0, sub_zero] at hftc
  have hsplit : ∫ T in Ioi (0 : ℝ), H' T =
      -s * LaplaceTransform.realLaplaceTransform g s + (ctmcResolvent Q s *ᵥ v) i := by
    rw [integral_add (hint_g.const_mul (-s)) hint_expv, integral_const_mul,
      ← LaplaceTransform.realLaplaceTransform_def]
    congr 1
    rw [heq_ev, integral_finsetSum _ fun j _ ↦
      (integrableOn_exp_neg_mul_exp_smul_apply hQ hs i j).mul_const (v j)]
    simp only [integral_mul_const, ← LaplaceTransform.realLaplaceTransform_def,
      realLaplaceTransform_exp_smul_apply hQ hs, Matrix.mulVec, dotProduct]
  have hlin : s * LaplaceTransform.realLaplaceTransform g s = (ctmcResolvent Q s *ᵥ v) i := by
    linarith
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc LaplaceTransform.realLaplaceTransform g s
      = s⁻¹ * (s * LaplaceTransform.realLaplaceTransform g s) := by field_simp [hs.ne']
    _ = s⁻¹ * (ctmcResolvent Q s *ᵥ v) i := by rw [hlin]
private lemma smul_one_sub_mulVec_eq_iff_forall_eq_div {Q : Matrix S S ℝ}
    (hQ : IsSubMarkovGenerator Q) {s : ℝ} (hs : 0 < s) (f y : S → ℝ) :
    (s • (1 : Matrix S S ℝ) - Q) *ᵥ f = y ↔
      ∀ i, f i = (y i + ∑ j ∈ Finset.univ.erase i, Q i j * f j) /
        (subMarkovExitRate Q i + s) := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  have hden_pos : 0 < subMarkovExitRate Q i + s :=
    add_pos_of_nonneg_of_pos (subMarkovExitRate_nonneg hQ i) hs
  have hrow : ((s • (1 : Matrix S S ℝ) - Q) *ᵥ f) i =
      (subMarkovExitRate Q i + s) * f i - ∑ j ∈ Finset.univ.erase i, Q i j * f j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      subMarkovExitRate_def]
    have hrest : ∑ j ∈ Finset.univ.erase i, (s * (1 : Matrix S S ℝ) i j - Q i j) * f j =
        -(∑ j ∈ Finset.univ.erase i, Q i j * f j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm]; ring
    rw [hrest]; ring
  rw [hrow]
  refine ⟨fun h ↦ by rw [eq_div_iff hden_pos.ne']; linarith, fun h ↦ ?_⟩
  have hm := congr_arg (· * (subMarkovExitRate Q i + s)) h
  change f i * (subMarkovExitRate Q i + s) = _ * (subMarkovExitRate Q i + s) at hm
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hm; linarith
/-- Expected instantaneous cost rate `b i + ∑_{j ≠ i} Q i j * Γ i j` combining holding/blocking
cost rate `b i` in state `i` with lump impulse costs `Γ i j` upon transitions `i → j`. -/
def instantaneousCostRate (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (i : S) : ℝ :=
  b i + ∑ j ∈ Finset.univ.erase i, Q i j * Γ i j
/-- Definitional expansion of `instantaneousCostRate`. -/
theorem instantaneousCostRate_def (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (i : S) :
    instantaneousCostRate Q b Γ i = b i + ∑ j ∈ Finset.univ.erase i, Q i j * Γ i j := rfl
/-- Evaluation of `instantaneousCostRate` at state `i`. -/
@[simp, grind =]
theorem instantaneousCostRate_apply (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (i : S) :
    instantaneousCostRate Q b Γ i = b i + ∑ j ∈ Finset.univ.erase i, Q i j * Γ i j := rfl
/-- Nonnegativity of `instantaneousCostRate` for a Metzler matrix with nonnegative rates. -/
theorem instantaneousCostRate_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) {b : S → ℝ}
    (hb : ∀ i, 0 ≤ b i) {Γ : S → S → ℝ} (hΓ : ∀ i j, i ≠ j → 0 ≤ Γ i j) (i : S) :
    0 ≤ instantaneousCostRate Q b Γ i :=
  add_nonneg (hb i) <| Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hQ.offDiag (Finset.ne_of_mem_erase hj).symm)
      (hΓ i j (Finset.ne_of_mem_erase hj).symm)
/-- Cumulative expected transient cost `(∫_0^T exp (u • Q) du *ᵥ instantaneousCostRate Q b Γ) i`
incurred during `[0, T]` starting from initial state `i`. -/
noncomputable def transientCost (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ)
    (i : S) : ℝ :=
  (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ
    instantaneousCostRate Q b Γ) i
/-- Definitional expansion of `transientCost`. -/
theorem transientCost_def (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ) (i : S) :
    transientCost Q b Γ T i =
      (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T *ᵥ
        instantaneousCostRate Q b Γ) i := rfl
/-- Unilateral real Laplace transform of `T ↦ transientCost Q b Γ T i`. -/
noncomputable def transientCostLaplace (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (s : ℝ)
    (i : S) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun T ↦ transientCost Q b Γ T i) s
/-- Definitional expansion of `transientCostLaplace`. -/
theorem transientCostLaplace_def (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (s : ℝ) (i : S) :
    transientCostLaplace Q b Γ s i =
      LaplaceTransform.realLaplaceTransform (fun T ↦ transientCost Q b Γ T i) s := rfl
/-- At horizon `T = 0`, the cumulative transient cost vanishes. -/
@[simp, grind =] theorem transientCost_zero (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ)
    (i : S) : transientCost Q b Γ 0 i = 0 := by simp [transientCost_def]
/-- With zero holding and impulse costs, `transientCost` vanishes identically. -/
@[simp, grind =] theorem transientCost_zero_rates (Q : Matrix S S ℝ) (T : ℝ) (i : S) :
    transientCost Q 0 0 T i = 0 := by
  have hr : instantaneousCostRate Q 0 0 = 0 := by ext k; simp
  simp [transientCost_def, hr]
/-- With zero holding and impulse costs, `transientCostLaplace` vanishes identically. -/
@[simp, grind =] theorem transientCostLaplace_zero_rates (Q : Matrix S S ℝ) (s : ℝ) (i : S) :
    transientCostLaplace Q 0 0 s i = 0 := by
  simp [transientCostLaplace_def, LaplaceTransform.realLaplaceTransform_def]
/-- Scalar interval-integral representation of `transientCost Q b Γ T i`. -/
theorem transientCost_eq_integral (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ)
    (i : S) : transientCost Q b Γ T i =
      ∫ u in (0 : ℝ)..T, (NormedSpace.exp (u • Q) *ᵥ instantaneousCostRate Q b Γ) i :=
  matrixIntervalIntegral_exp_mulVec_apply Q (instantaneousCostRate Q b Γ) T i
/-- Additivity of `transientCost` in the cost-rate pair `(b, Γ)`. -/
theorem transientCost_add (Q : Matrix S S ℝ) (b₁ b₂ : S → ℝ) (Γ₁ Γ₂ : S → S → ℝ) (T : ℝ)
    (i : S) : transientCost Q (b₁ + b₂) (Γ₁ + Γ₂) T i =
      transientCost Q b₁ Γ₁ T i + transientCost Q b₂ Γ₂ T i := by
  have hr : instantaneousCostRate Q (b₁ + b₂) (Γ₁ + Γ₂) =
      instantaneousCostRate Q b₁ Γ₁ + instantaneousCostRate Q b₂ Γ₂ := by
    ext k; simp only [Pi.add_apply, instantaneousCostRate_apply, mul_add, Finset.sum_add_distrib]
    ring
  simp only [transientCost_def, hr, Matrix.mulVec_add, Pi.add_apply]
/-- Scalar homogeneity of `transientCost` in the cost-rate pair `(b, Γ)`. -/
theorem transientCost_smul (Q : Matrix S S ℝ) (c : ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ)
    (i : S) : transientCost Q (c • b) (c • Γ) T i = c * transientCost Q b Γ T i := by
  have hr : instantaneousCostRate Q (c • b) (c • Γ) = c • instantaneousCostRate Q b Γ := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, instantaneousCostRate_apply, mul_add,
      Finset.mul_sum]
    exact congrArg (c * b k + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  simp only [transientCost_def, hr, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
/-- Nonnegativity of `transientCost Q b Γ T i` for a Markov generator `Q` and `0 ≤ T`. -/
theorem transientCost_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {b : S → ℝ}
    (hb : ∀ k, 0 ≤ b k) {Γ : S → S → ℝ} (hΓ : ∀ k j, k ≠ j → 0 ≤ Γ k j) {T : ℝ} (hT : 0 ≤ T)
    (i : S) : 0 ≤ transientCost Q b Γ T i := by
  rw [transientCost_def]
  exact (Matrix.isEntrywiseNonneg_matrixIntervalIntegral hT fun u hu ↦
    isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator
      (IsMarkovGenerator.isSubMarkovGenerator hQ) hu.1).mulVec_nonneg
    (instantaneousCostRate_nonneg hQ.isMetzler hb hΓ) i
/-- Forward derivative of `T ↦ transientCost Q b Γ T i` in terms of `NormedSpace.exp (T • Q)`. -/
theorem hasDerivAt_transientCost_exp (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ)
    (i : S) : HasDerivAt (fun u ↦ transientCost Q b Γ u i)
      ((NormedSpace.exp (T • Q) *ᵥ instantaneousCostRate Q b Γ) i) T :=
  hasDerivAt_matrixIntervalIntegral_exp_mulVec Q (instantaneousCostRate Q b Γ) T i
/-- Backward Kolmogorov differential equation for cumulative transient cost. -/
theorem hasDerivAt_transientCost (Q : Matrix S S ℝ) (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ)
    (i : S) : HasDerivAt (fun u ↦ transientCost Q b Γ u i)
      ((Q *ᵥ transientCost Q b Γ T) i + instantaneousCostRate Q b Γ i) T :=
  (hasDerivAt_transientCost_exp Q b Γ T i).congr_deriv <|
    congr_fun (exp_smul_mulVec_eq_mulVec_integral_add Q (instantaneousCostRate Q b Γ) T) i
/-- **Chiera–Taylor first-step sojourn integral equation** for cumulative transient cost under a
conservative Markov generator `Q`. -/
theorem transientCost_eq_firstStep_integral {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (b : S → ℝ) (Γ : S → S → ℝ) (T : ℝ) (i : S) :
    transientCost Q b Γ T i =
      Real.exp (-Matrix.departureRate Q i * T) * (T * b i) +
        ∫ x in (0 : ℝ)..T, Real.exp (-Matrix.departureRate Q i * x) *
          (Matrix.departureRate Q i * x * b i +
            ∑ j ∈ Finset.univ.erase i, Q i j * (Γ i j + transientCost Q b Γ (T - x) j)) := by
  let κ : ℝ := Matrix.departureRate Q i
  let g : ℝ → ℝ := fun u ↦
    b i + ∑ j ∈ Finset.univ.erase i, Q i j * (Γ i j + transientCost Q b Γ u j)
  have hode : ∀ u : ℝ, ((Q *ᵥ transientCost Q b Γ u) i + instantaneousCostRate Q b Γ i) +
      κ * transientCost Q b Γ u i = g u := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, instantaneousCostRate_apply, g]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hQ.diag_eq_neg_departureRate i]
    have hcomb : (∑ j ∈ Finset.univ.erase i, Q i j * transientCost Q b Γ u j) +
        ∑ j ∈ Finset.univ.erase i, Q i j * Γ i j =
        ∑ j ∈ Finset.univ.erase i, Q i j * (Γ i j + transientCost Q b Γ u j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [κ]; linarith
  let F : ℝ → ℝ := fun u ↦ Real.exp (κ * u) * transientCost Q b Γ u i
  have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) T, HasDerivAt F (Real.exp (κ * u) * g u) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (κ * τ)) (κ * Real.exp (κ * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul κ).exp
    exact (hd1.mul (hasDerivAt_transientCost Q b Γ u i)).congr_deriv (by rw [← hode u]; ring)
  have hC_cont : ∀ j : S, Continuous fun u ↦ transientCost Q b Γ u j := fun j ↦
    Differentiable.continuous fun u ↦ (hasDerivAt_transientCost Q b Γ u j).differentiableAt
  have hg_cont : Continuous g :=
    continuous_const.add <| continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_const.add (hC_cont j))
  have hF_ftc : ∫ u in (0 : ℝ)..T, Real.exp (κ * u) * g u = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hg_cont).intervalIntegrable 0 T)
  have hC_conv : transientCost Q b Γ T i =
      ∫ x in (0 : ℝ)..T, Real.exp (-κ * x) * g (T - x) := by
    have hm := congr_arg (Real.exp (-κ * T) * ·) hF_ftc
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, ← intervalIntegral.integral_const_mul] at hm
    have hrhs : Real.exp (-κ * T) * F T = transientCost Q b Γ T i := by
      dsimp only [F]
      rw [← mul_assoc, ← Real.exp_add, show -κ * T + κ * T = 0 by ring, Real.exp_zero, one_mul]
    have hprod : (fun u : ℝ ↦ Real.exp (-κ * T) * (Real.exp (κ * u) * g u)) =
        fun u : ℝ ↦ Real.exp (-κ * (T - u)) * g u := by
      ext u; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrhs, hprod] at hm
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x ↦ Real.exp (-κ * x) * g (T - x)) T (a := 0) (b := T)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    exact hm.symm.trans hsub
  have hbi_ibp : ∫ x in (0 : ℝ)..T, (1 - κ * x) * Real.exp (-κ * x) = T * Real.exp (-κ * T) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun τ : ℝ ↦ τ * Real.exp (-κ * τ)) ((1 - κ * x) * Real.exp (-κ * x)) x :=
      fun x _ ↦ by
        have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-κ * τ)) (-κ * Real.exp (-κ * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-κ)).exp
        exact ((hasDerivAt_id' x).mul h2).congr_deriv (by ring)
    have hcont : Continuous fun x : ℝ ↦ (1 - κ * x) * Real.exp (-κ * x) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 T)
  have hcont_rem : Continuous fun x : ℝ ↦ Real.exp (-κ * x) *
      (κ * x * b i + ∑ j ∈ Finset.univ.erase i, Q i j * (Γ i j + transientCost Q b Γ (T - x) j)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul <|
      ((continuous_const.mul continuous_id).mul continuous_const).add <|
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul <|
          continuous_const.add ((hC_cont j).comp (continuous_const.sub continuous_id))
  have hcont_ibp : Continuous fun x : ℝ ↦ ((1 - κ * x) * Real.exp (-κ * x)) * b i :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul continuous_const
  have hsplit_g : (fun x : ℝ ↦ Real.exp (-κ * x) * g (T - x)) =
      fun x : ℝ ↦ ((1 - κ * x) * Real.exp (-κ * x)) * b i + Real.exp (-κ * x) * (κ * x * b i +
        ∑ j ∈ Finset.univ.erase i, Q i j * (Γ i j + transientCost Q b Γ (T - x) j)) := by
    ext x; dsimp only [g]; ring
  rw [hC_conv, hsplit_g, intervalIntegral.integral_add (hcont_ibp.intervalIntegrable 0 T)
    (hcont_rem.intervalIntegrable 0 T), intervalIntegral.integral_mul_const, hbi_ibp]
  dsimp only [κ]; ring
/-- Factored Chiera–Taylor first-step integral equation when `0 < Matrix.departureRate Q i` and
`b i = 0`. -/
theorem transientCost_eq_firstStep_integral_of_rate_zero {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {b : S → ℝ} (Γ : S → S → ℝ) (T : ℝ) {i : S}
    (hκ : 0 < Matrix.departureRate Q i) (hbi : b i = 0) :
    transientCost Q b Γ T i =
      ∫ x in (0 : ℝ)..T, Matrix.departureRate Q i * Real.exp (-Matrix.departureRate Q i * x) *
        ((∑ j ∈ Finset.univ.erase i, Q i j * (Γ i j + transientCost Q b Γ (T - x) j)) /
          Matrix.departureRate Q i) := by
  rw [transientCost_eq_firstStep_integral hQ b Γ T i, hbi, mul_zero, mul_zero, zero_add]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_zero, zero_add]; field_simp [hκ.ne']
/-- Integrability of `T ↦ e^{-s T} transientCost Q b Γ T i` on `(0, ∞)` for `0 < s`. -/
theorem integrableOn_exp_neg_mul_transientCost {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (b : S → ℝ) (Γ : S → S → ℝ) {s : ℝ} (hs : 0 < s) (i : S) :
    IntegrableOn (fun T : ℝ ↦ Real.exp (-s * T) * transientCost Q b Γ T i) (Ioi 0) :=
  (integrableOn_and_laplace_matrixIntervalIntegral_exp_mulVec
    (IsMarkovGenerator.isSubMarkovGenerator hQ) (instantaneousCostRate Q b Γ) hs i).1
/-- Matrix-resolvent formula for `transientCostLaplace Q b Γ s` for `0 < s`. -/
theorem transientCostLaplace_eq_resolvent {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (b : S → ℝ) (Γ : S → S → ℝ) {s : ℝ} (hs : 0 < s) :
    transientCostLaplace Q b Γ s =
      ctmcResolvent Q s *ᵥ (s⁻¹ • instantaneousCostRate Q b Γ) :=
  funext fun i ↦ (integrableOn_and_laplace_matrixIntervalIntegral_exp_mulVec
    (IsMarkovGenerator.isSubMarkovGenerator hQ) (instantaneousCostRate Q b Γ) hs i).2
/-- First-step rational Laplace equation for cumulative transient cost at state `i` (`0 < s`). -/
theorem transientCostLaplace_eq_div {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (b : S → ℝ) (Γ : S → S → ℝ) {s : ℝ} (hs : 0 < s) (i : S) :
    transientCostLaplace Q b Γ s i =
      (b i / s + ∑ j ∈ Finset.univ.erase i,
          Q i j * (transientCostLaplace Q b Γ s j + Γ i j / s)) /
        (Matrix.departureRate Q i + s) := by
  have hsub := IsMarkovGenerator.isSubMarkovGenerator hQ
  have hsys := (eq_ctmcResolvent_mulVec_of_smul_one_sub_mulVec hsub hs _ _).mpr
    (transientCostLaplace_eq_resolvent hQ b Γ hs)
  have hdiv := (smul_one_sub_mulVec_eq_iff_forall_eq_div hsub hs _ _).mp hsys i
  rw [IsMarkovGenerator.subMarkovExitRate_eq_departureRate hQ i] at hdiv
  rw [hdiv]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, instantaneousCostRate_apply, mul_add, Finset.mul_sum,
    div_eq_inv_mul, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Uniqueness of the transient-cost Laplace system for `0 < s`. -/
theorem eq_transientCostLaplace_of_eq_div {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {b : S → ℝ} {Γ : S → S → ℝ} {s : ℝ} (hs : 0 < s) {f : S → ℝ}
    (hf : ∀ i, f i = (b i / s + ∑ j ∈ Finset.univ.erase i, Q i j * (f j + Γ i j / s)) /
      (Matrix.departureRate Q i + s)) : f = transientCostLaplace Q b Γ s := by
  have hsub := IsMarkovGenerator.isSubMarkovGenerator hQ
  have hdiv : ∀ i, f i =
      ((s⁻¹ • instantaneousCostRate Q b Γ) i + ∑ j ∈ Finset.univ.erase i, Q i j * f j) /
        (subMarkovExitRate Q i + s) := fun i ↦ by
    rw [IsMarkovGenerator.subMarkovExitRate_eq_departureRate hQ i, hf i]; congr 1
    simp only [Pi.smul_apply, smul_eq_mul, instantaneousCostRate_apply, mul_add, Finset.mul_sum,
      div_eq_inv_mul, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsys := (smul_one_sub_mulVec_eq_iff_forall_eq_div hsub hs _ _).mpr hdiv
  rw [(eq_ctmcResolvent_mulVec_of_smul_one_sub_mulVec hsub hs _ _).mp hsys,
    transientCostLaplace_eq_resolvent hQ b Γ hs]
end TransientCost

/-! ### 4. State occupation times and uniform-arrival state distribution -/

section OccupationAndArrivalDist
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Expected occupation time `∫_0^T (exp (u • Q))_{i,j} du` spent in state `j` during `[0, T]`. -/
noncomputable def occupationTime (Q : Matrix S S ℝ) (T : ℝ) (i j : S) : ℝ :=
  Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T i j
/-- Definitional expansion of `occupationTime`. -/
theorem occupationTime_def (Q : Matrix S S ℝ) (T : ℝ) (i j : S) :
    occupationTime Q T i j =
      Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q)) 0 T i j := rfl
/-- Unilateral real Laplace transform of `T ↦ occupationTime Q T i j`. -/
noncomputable def occupationTimeLaplace (Q : Matrix S S ℝ) (s : ℝ) (i j : S) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun T ↦ occupationTime Q T i j) s
/-- Definitional expansion of `occupationTimeLaplace`. -/
theorem occupationTimeLaplace_def (Q : Matrix S S ℝ) (s : ℝ) (i j : S) :
    occupationTimeLaplace Q s i j =
      LaplaceTransform.realLaplaceTransform (fun T ↦ occupationTime Q T i j) s := rfl
/-- Uniform-arrival state probability `occupationTime Q T i j / T` over `(0, T)`. -/
noncomputable def arrivalStateDist (Q : Matrix S S ℝ) (T : ℝ) (i j : S) : ℝ :=
  occupationTime Q T i j / T
/-- Definitional expansion of `arrivalStateDist`. -/
theorem arrivalStateDist_def (Q : Matrix S S ℝ) (T : ℝ) (i j : S) :
    arrivalStateDist Q T i j = occupationTime Q T i j / T := rfl
/-- Occupation time vanishes at horizon `T = 0`. -/
@[simp, grind =] theorem occupationTime_zero (Q : Matrix S S ℝ) (i j : S) :
    occupationTime Q 0 i j = 0 := by simp [occupationTime_def]
/-- `arrivalStateDist` vanishes at `T = 0`. -/
@[simp, grind =] theorem arrivalStateDist_zero (Q : Matrix S S ℝ) (i j : S) :
    arrivalStateDist Q 0 i j = 0 := by simp [arrivalStateDist_def]
/-- Identification of `occupationTime Q T i j` as `transientCost` with holding rate `Pi.single j 1`.
-/
theorem occupationTime_eq_transientCost (Q : Matrix S S ℝ) (T : ℝ) (i j : S) :
    occupationTime Q T i j = transientCost Q (Pi.single j 1) 0 T i := by
  have hr : instantaneousCostRate Q (Pi.single j 1) 0 = Pi.single j 1 := by ext k; simp
  rw [transientCost_def, hr, Matrix.mulVec_single_one, Matrix.col_apply, occupationTime_def]
/-- Nonnegativity of `occupationTime Q T i j` for a Markov generator `Q` and `0 ≤ T`. -/
theorem occupationTime_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 ≤ T)
    (i j : S) : 0 ≤ occupationTime Q T i j := by
  rw [occupationTime_eq_transientCost]
  refine transientCost_nonneg hQ (fun k ↦ ?_) (fun _ _ _ ↦ le_rfl) hT i
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]
/-- Total occupation time across all states during `[0, T]` equals `T`. -/
theorem sum_occupationTime_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (T : ℝ) (i : S) :
    ∑ j, occupationTime Q T i j = T := by
  simp only [occupationTime_def]
  rw [Matrix.sum_matrixIntervalIntegral_row i fun j ↦
    Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul Q) 0 T i j]
  simp_rw [Matrix.sum_exp_smul_row_eq_one hQ.row_sum _ i]; simp
/-- First-step sojourn integral equation for `occupationTime Q T i j`. -/
theorem occupationTime_eq_firstStep_integral {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (T : ℝ) (i j : S) :
    occupationTime Q T i j =
      Real.exp (-Matrix.departureRate Q i * T) * (if i = j then T else 0) +
        ∫ x in (0 : ℝ)..T, Real.exp (-Matrix.departureRate Q i * x) *
          ((if i = j then Matrix.departureRate Q i * x else 0) +
            ∑ k ∈ Finset.univ.erase i, Q i k * occupationTime Q (T - x) k j) := by
  simp_rw [occupationTime_eq_transientCost]
  rw [transientCost_eq_firstStep_integral hQ (Pi.single j 1) 0 T i]
  have hsingle : (Pi.single j (1 : ℝ) : S → ℝ) i = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  rw [hsingle]; congr 1
  · split_ifs <;> ring
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1
    have h1 : Matrix.departureRate Q i * x * (if i = j then (1 : ℝ) else 0) =
        if i = j then Matrix.departureRate Q i * x else 0 := by split_ifs <;> ring
    rw [h1]; simp
/-- Resolvent formula `occupationTimeLaplace Q s i j = s⁻¹ * ctmcResolvent Q s i j` for `0 < s`. -/
theorem occupationTimeLaplace_eq_resolvent {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (i j : S) :
    occupationTimeLaplace Q s i j = s⁻¹ * ctmcResolvent Q s i j := by
  have heq : (fun T ↦ occupationTime Q T i j) =
      fun T ↦ transientCost Q (Pi.single j 1) 0 T i :=
    funext fun T ↦ occupationTime_eq_transientCost Q T i j
  rw [occupationTimeLaplace_def, heq, ← transientCostLaplace_def,
    congr_fun (transientCostLaplace_eq_resolvent hQ (Pi.single j 1) 0 hs) i]
  have hr : instantaneousCostRate Q (Pi.single j 1) 0 = Pi.single j 1 := by ext k; simp
  rw [hr, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply]
/-- First-step rational Laplace equation for `occupationTimeLaplace Q s i j` for `0 < s`. -/
theorem occupationTimeLaplace_eq_div {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) (i j : S) :
    occupationTimeLaplace Q s i j =
      ((if i = j then 1 / s else 0) +
          ∑ k ∈ Finset.univ.erase i, Q i k * occupationTimeLaplace Q s k j) /
        (Matrix.departureRate Q i + s) := by
  have heq : ∀ a, occupationTimeLaplace Q s a j =
      transientCostLaplace Q (Pi.single j 1) 0 s a := fun a ↦ by
    simp_rw [occupationTimeLaplace_def, transientCostLaplace_def, occupationTime_eq_transientCost]
  simp_rw [heq]; rw [transientCostLaplace_eq_div hQ (Pi.single j 1) 0 hs i]
  have hsingle : (Pi.single j (1 : ℝ) : S → ℝ) i / s = if i = j then 1 / s else 0 := by
    by_cases hij : i = j <;> simp [hij]
  rw [hsingle]; simp
/-- Uniqueness of the occupation-time Laplace system for fixed target state `j` and `0 < s`. -/
theorem eq_occupationTimeLaplace_of_eq_div {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (j : S) {f : S → ℝ}
    (hf : ∀ i, f i = ((if i = j then 1 / s else 0) + ∑ k ∈ Finset.univ.erase i, Q i k * f k) /
      (Matrix.departureRate Q i + s)) : ∀ i, f i = occupationTimeLaplace Q s i j := by
  have hf' : ∀ i, f i = ((Pi.single j (1 : ℝ) : S → ℝ) i / s +
      ∑ k ∈ Finset.univ.erase i, Q i k * (f k + (0 : S → S → ℝ) i k / s)) /
        (Matrix.departureRate Q i + s) := fun i ↦ by
    rw [hf i]
    have hsingle : (Pi.single j (1 : ℝ) : S → ℝ) i / s = if i = j then 1 / s else 0 := by
      by_cases hij : i = j <;> simp [hij]
    rw [hsingle]; simp
  intro i
  rw [congr_fun (eq_transientCostLaplace_of_eq_div hQ hs hf') i, occupationTimeLaplace_def,
    transientCostLaplace_def]
  simp_rw [occupationTime_eq_transientCost]
/-- Nonnegativity of `arrivalStateDist Q T i j` for `0 < T`. -/
theorem arrivalStateDist_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ}
    (hT : 0 < T) (i j : S) : 0 ≤ arrivalStateDist Q T i j :=
  div_nonneg (occupationTime_nonneg hQ hT.le i j) hT.le
/-- The uniform-arrival state probabilities `arrivalStateDist Q T i j` sum to `1` for `0 < T`. -/
theorem sum_arrivalStateDist_eq_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ}
    (hT : 0 < T) (i : S) : ∑ j, arrivalStateDist Q T i j = 1 := by
  simp only [arrivalStateDist_def, ← Finset.sum_div]
  rw [sum_occupationTime_eq hQ T i, div_self hT.ne']
/-- Every uniform-arrival state probability `arrivalStateDist Q T i j` is `≤ 1` for `0 < T`. -/
theorem arrivalStateDist_le_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ}
    (hT : 0 < T) (i j : S) : arrivalStateDist Q T i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ arrivalStateDist_nonneg hQ hT i k) (Finset.mem_univ j)).trans
    (sum_arrivalStateDist_eq_one hQ hT i).le
/-- Open-interval time-average representation of `arrivalStateDist Q T i j` for `0 < T`. -/
theorem arrivalStateDist_eq_setIntegral_Ioo (Q : Matrix S S ℝ) {T : ℝ} (hT : 0 < T) (i j : S) :
    arrivalStateDist Q T i j = T⁻¹ * ∫ u in Ioo 0 T, NormedSpace.exp (u • Q) i j := by
  rw [arrivalStateDist_def, occupationTime_def, Matrix.matrixIntervalIntegral_apply,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, div_eq_inv_mul]
/-- Probability mass function `PMF S` of the CTMC state observed by a caller arriving uniformly in
`(0, T)` given initial state `i`. -/
noncomputable def arrivalStatePMF {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ}
    (hT : 0 < T) (i : S) : PMF S :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (arrivalStateDist Q T i j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ arrivalStateDist_nonneg hQ hT i j,
      sum_arrivalStateDist_eq_one hQ hT i, ENNReal.ofReal_one]
/-- Definitional expansion of `arrivalStatePMF`. -/
theorem arrivalStatePMF_def {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 < T)
    (i : S) : arrivalStatePMF hQ hT i =
      PMF.ofFintype (fun j ↦ ENNReal.ofReal (arrivalStateDist Q T i j)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ arrivalStateDist_nonneg hQ hT i j,
          sum_arrivalStateDist_eq_one hQ hT i, ENNReal.ofReal_one]) := rfl
/-- Point mass evaluation of `arrivalStatePMF` at state `j`. -/
@[simp, grind =] theorem arrivalStatePMF_apply {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {T : ℝ} (hT : 0 < T) (i j : S) :
    arrivalStatePMF hQ hT i j = ENNReal.ofReal (arrivalStateDist Q T i j) := rfl
end OccupationAndArrivalDist

/-! ### 5. Killed / absorbing waiting-time CDF, Laplace system, and `Fin 2` witness -/

section KilledWaitingTime
variable {W : Type*} [Fintype W] [DecidableEq W]
/-- Total exit rate `(∑_{w' ≠ w} A w w') + σ w + α w` from transient waiting state `w`. -/
def killedWaitingExitRate (A : W → W → ℝ) (σ α : W → ℝ) (w : W) : ℝ :=
  (∑ w' ∈ Finset.univ.erase w, A w w') + σ w + α w
/-- Definitional expansion of `killedWaitingExitRate`. -/
theorem killedWaitingExitRate_def (A : W → W → ℝ) (σ α : W → ℝ) (w : W) :
    killedWaitingExitRate A σ α w = (∑ w' ∈ Finset.univ.erase w, A w w') + σ w + α w := rfl
/-- Evaluation of `killedWaitingExitRate` at state `w`. -/
@[simp, grind =] theorem killedWaitingExitRate_apply (A : W → W → ℝ) (σ α : W → ℝ) (w : W) :
    killedWaitingExitRate A σ α w = (∑ w' ∈ Finset.univ.erase w, A w w') + σ w + α w := rfl
/-- Sub-Markov rate matrix on transient waiting states `W` with off-diagonal transitions `A w w'`
and diagonal `-killedWaitingExitRate A σ α w`. -/
def killedWaitingGenerator (A : W → W → ℝ) (σ α : W → ℝ) : Matrix W W ℝ :=
  Matrix.of fun w w' ↦ if w = w' then -killedWaitingExitRate A σ α w else A w w'
/-- Definitional expansion of `killedWaitingGenerator`. -/
theorem killedWaitingGenerator_def (A : W → W → ℝ) (σ α : W → ℝ) :
    killedWaitingGenerator A σ α =
      Matrix.of fun w w' ↦ if w = w' then -killedWaitingExitRate A σ α w else A w w' := rfl
/-- Entrywise evaluation of `killedWaitingGenerator`. -/
theorem killedWaitingGenerator_apply (A : W → W → ℝ) (σ α : W → ℝ) (w w' : W) :
    killedWaitingGenerator A σ α w w' =
      if w = w' then -killedWaitingExitRate A σ α w else A w w' := rfl
/-- Diagonal entry of `killedWaitingGenerator`. -/
@[simp, grind =] theorem killedWaitingGenerator_diag (A : W → W → ℝ) (σ α : W → ℝ) (w : W) :
    killedWaitingGenerator A σ α w w = -killedWaitingExitRate A σ α w := by
  simp [killedWaitingGenerator_apply]
/-- Off-diagonal entry of `killedWaitingGenerator`. -/
@[simp, grind =] theorem killedWaitingGenerator_of_ne (A : W → W → ℝ) (σ α : W → ℝ) {w w' : W}
    (hne : w ≠ w') : killedWaitingGenerator A σ α w w' = A w w' := by
  simp [killedWaitingGenerator_apply, hne]
/-- `subMarkovExitRate` of `killedWaitingGenerator A σ α` equals `killedWaitingExitRate A σ α`. -/
@[grind =] theorem subMarkovExitRate_killedWaitingGenerator (A : W → W → ℝ) (σ α : W → ℝ)
    (w : W) : subMarkovExitRate (killedWaitingGenerator A σ α) w = killedWaitingExitRate A σ α w :=
  by simp
private lemma isMetzler_killedWaitingGenerator {A : W → W → ℝ} (σ α : W → ℝ)
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') : (killedWaitingGenerator A σ α).IsMetzler :=
  Matrix.isMetzler_iff.mpr fun a b hne ↦ by
    rw [killedWaitingGenerator_of_ne A σ α hne]; exact hA a b hne
/-- Row `w` of `killedWaitingGenerator A σ α` sums to `-(σ w + α w)`. -/
theorem sum_killedWaitingGenerator_row (A : W → W → ℝ) (σ α : W → ℝ) (w : W) :
    ∑ w', killedWaitingGenerator A σ α w w' = -(σ w + α w) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), killedWaitingGenerator_diag]
  have hoff : ∑ w' ∈ Finset.univ.erase w, killedWaitingGenerator A σ α w w' =
      ∑ w' ∈ Finset.univ.erase w, A w w' :=
    Finset.sum_congr rfl fun w' hw' ↦
      killedWaitingGenerator_of_ne A σ α (Finset.ne_of_mem_erase hw').symm
  rw [hoff, killedWaitingExitRate_def]; ring
/-- Probability `(∫_0^y exp (u • killedWaitingGenerator A σ α) du *ᵥ σ) w` of entering service
within `y` time units starting from `w`. -/
noncomputable def killedWaitingProb (A : W → W → ℝ) (σ α : W → ℝ) (y : ℝ) (w : W) : ℝ :=
  (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • killedWaitingGenerator A σ α))
    0 y *ᵥ σ) w
/-- Definitional expansion of `killedWaitingProb`. -/
theorem killedWaitingProb_def (A : W → W → ℝ) (σ α : W → ℝ) (y : ℝ) (w : W) :
    killedWaitingProb A σ α y w =
      (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • killedWaitingGenerator A σ α))
        0 y *ᵥ σ) w := rfl
/-- Probability `(∫_0^y exp (u • killedWaitingGenerator A σ α) du *ᵥ α) w` of abandoning within `y`
time units starting from `w`. -/
noncomputable def killedAbandonProb (A : W → W → ℝ) (σ α : W → ℝ) (y : ℝ) (w : W) : ℝ :=
  (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • killedWaitingGenerator A σ α))
    0 y *ᵥ α) w
/-- Definitional expansion of `killedAbandonProb`. -/
theorem killedAbandonProb_def (A : W → W → ℝ) (σ α : W → ℝ) (y : ℝ) (w : W) :
    killedAbandonProb A σ α y w =
      (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • killedWaitingGenerator A σ α))
        0 y *ᵥ α) w := rfl
/-- Unilateral real Laplace transform of `y ↦ killedWaitingProb A σ α y w`. -/
noncomputable def killedWaitingLaplace (A : W → W → ℝ) (σ α : W → ℝ) (s : ℝ) (w : W) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun y ↦ killedWaitingProb A σ α y w) s
/-- Definitional expansion of `killedWaitingLaplace`. -/
theorem killedWaitingLaplace_def (A : W → W → ℝ) (σ α : W → ℝ) (s : ℝ) (w : W) :
    killedWaitingLaplace A σ α s w =
      LaplaceTransform.realLaplaceTransform (fun y ↦ killedWaitingProb A σ α y w) s := rfl
/-- At `y = 0`, `killedWaitingProb` vanishes. -/
@[simp, grind =] theorem killedWaitingProb_zero (A : W → W → ℝ) (σ α : W → ℝ) (w : W) :
    killedWaitingProb A σ α 0 w = 0 := by simp [killedWaitingProb_def]
/-- At `y = 0`, `killedAbandonProb` vanishes. -/
@[simp, grind =] theorem killedAbandonProb_zero (A : W → W → ℝ) (σ α : W → ℝ) (w : W) :
    killedAbandonProb A σ α 0 w = 0 := by simp [killedAbandonProb_def]
/-- Under nonnegative off-diagonal transitions `A`, service rates `σ`, and abandonment rates `α`,
`killedWaitingGenerator A σ α` is a sub-Markov generator. -/
theorem isSubMarkovGenerator_killedWaitingGenerator {A : W → W → ℝ} {σ α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hα : ∀ w, 0 ≤ α w) :
    IsSubMarkovGenerator (killedWaitingGenerator A σ α) :=
  ⟨isMetzler_killedWaitingGenerator σ α hA, fun w ↦ by
    rw [sum_killedWaitingGenerator_row]; linarith [hσ w, hα w]⟩
/-- Derivative of `y ↦ killedWaitingProb A σ α y w`. -/
theorem hasDerivAt_killedWaitingProb (A : W → W → ℝ) (σ α : W → ℝ) (y : ℝ) (w : W) :
    HasDerivAt (fun u ↦ killedWaitingProb A σ α u w)
      ((NormedSpace.exp (y • killedWaitingGenerator A σ α) *ᵥ σ) w) y :=
  hasDerivAt_matrixIntervalIntegral_exp_mulVec (killedWaitingGenerator A σ α) σ y w
/-- Monotonicity of `y ↦ killedWaitingProb A σ α y w` on `[0, ∞)`. -/
theorem monotoneOn_killedWaitingProb {A : W → W → ℝ} {σ : W → ℝ} (α : W → ℝ)
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (w : W) :
    MonotoneOn (fun y ↦ killedWaitingProb A σ α y w) (Ici 0) := by
  intro y₁ hy₁ y₂ _ hy
  set B := killedWaitingGenerator A σ α
  have hB := isMetzler_killedWaitingGenerator σ α hA
  have hadj := Matrix.matrixIntervalIntegral_add_adjacent_intervals
    (A := fun u ↦ NormedSpace.exp (u • B)) (a := 0) (b := y₁) (c := y₂)
    (Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul B) 0 y₁)
    (Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul B) y₁ y₂)
  have hdiff : killedWaitingProb A σ α y₂ w - killedWaitingProb A σ α y₁ w =
      (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) y₁ y₂ *ᵥ σ) w := by
    rw [killedWaitingProb_def, killedWaitingProb_def, ← hadj, Matrix.add_mulVec, Pi.add_apply,
      add_sub_cancel_left]
  have hmat := Matrix.isEntrywiseNonneg_matrixIntervalIntegral hy fun u hu ↦
    (Matrix.isMetzler_iff_forall_exp_nonneg B).mp hB u (le_trans hy₁ hu.1)
  linarith [hmat.mulVec_nonneg hσ w]
/-- Nonnegativity of `killedWaitingProb A σ α y w` for `0 ≤ y`. -/
theorem killedWaitingProb_nonneg {A : W → W → ℝ} {σ : W → ℝ} (α : W → ℝ)
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) {y : ℝ} (hy : 0 ≤ y) (w : W) :
    0 ≤ killedWaitingProb A σ α y w := by
  simpa only [killedWaitingProb_zero] using
    monotoneOn_killedWaitingProb α hA hσ w (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
/-- Nonnegativity of `killedAbandonProb A σ α y w` for `0 ≤ y`. -/
theorem killedAbandonProb_nonneg {A : W → W → ℝ} (σ : W → ℝ) {α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hα : ∀ w, 0 ≤ α w) {y : ℝ} (hy : 0 ≤ y) (w : W) :
    0 ≤ killedAbandonProb A σ α y w := by
  have hgen : killedWaitingGenerator A σ α = killedWaitingGenerator A α σ := by
    ext a b; by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab]
  rw [killedAbandonProb_def, hgen, ← killedWaitingProb_def]
  exact killedWaitingProb_nonneg σ hA hα hy w
/-- **Conservation of probability mass** for the killed waiting-time process. -/
theorem killedWaitingProb_add_killedAbandonProb_add_survival (A : W → W → ℝ) (σ α : W → ℝ)
    (y : ℝ) (w : W) :
    killedWaitingProb A σ α y w + killedAbandonProb A σ α y w +
      ∑ w', NormedSpace.exp (y • killedWaitingGenerator A σ α) w w' = 1 := by
  set B := killedWaitingGenerator A σ α
  have hB1 : B *ᵥ (fun _ : W ↦ (1 : ℝ)) = -(σ + α) := by
    ext a; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.neg_apply, Pi.add_apply]
    exact sum_killedWaitingGenerator_row A σ α a
  have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral B 0 y
  rw [zero_smul, NormedSpace.exp_zero, Matrix.matrixIntervalIntegral_mul_const B fun a b ↦
    Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul B) 0 y a b] at hftc
  have hv := congr_fun (congr_arg (· *ᵥ (fun _ : W ↦ (1 : ℝ))) hftc) w
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hB1, Matrix.mulVec_neg,
    Matrix.mulVec_add, Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hv
  have hexp_sum : (NormedSpace.exp (y • B) *ᵥ fun _ : W ↦ (1 : ℝ)) w =
      ∑ w', NormedSpace.exp (y • B) w w' := by simp [Matrix.mulVec, dotProduct]
  rw [hexp_sum] at hv; rw [killedWaitingProb_def, killedAbandonProb_def]; linarith
/-- Upper bound `killedWaitingProb A σ α y w ≤ 1` for `0 ≤ y`. -/
theorem killedWaitingProb_le_one {A : W → W → ℝ} (σ : W → ℝ) {α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hα : ∀ w, 0 ≤ α w) {y : ℝ} (hy : 0 ≤ y) (w : W) :
    killedWaitingProb A σ α y w ≤ 1 := by
  have hB := isMetzler_killedWaitingGenerator σ α hA
  have hsurv : 0 ≤ ∑ w', NormedSpace.exp (y • killedWaitingGenerator A σ α) w w' :=
    Finset.sum_nonneg fun w' _ ↦
      ((Matrix.isMetzler_iff_forall_exp_nonneg _).mp hB y hy).apply w w'
  linarith [killedAbandonProb_nonneg σ hA hα hy w,
    killedWaitingProb_add_killedAbandonProb_add_survival A σ α y w]
private lemma isSubMarkovGenerator_killedWaitingGenerator_add_smul {A : W → W → ℝ} {σ α : W → ℝ}
    {θ : ℝ} (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hα : ∀ w, θ ≤ α w) :
    IsSubMarkovGenerator (killedWaitingGenerator A σ α + θ • (1 : Matrix W W ℝ)) := by
  refine ⟨(Matrix.isMetzler_add_smul_one_iff _ θ).mpr
    (isMetzler_killedWaitingGenerator σ α hA), fun a ↦ ?_⟩
  have h1 : ∑ b : W, (θ • (1 : Matrix W W ℝ)) a b = θ := by
    simp [Matrix.smul_apply, ← Finset.mul_sum, sum_one_row a]
  have hrow : ∑ b : W, (killedWaitingGenerator A σ α + θ • (1 : Matrix W W ℝ)) a b =
      (∑ b : W, killedWaitingGenerator A σ α a b) + θ := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, h1]
  rw [hrow, sum_killedWaitingGenerator_row]; linarith [hσ a, hα a]
/-- Uniform exponential survival decay `∑ w', exp (y • B) w w' ≤ e^{-θ y}` when `θ ≤ α` and
`0 ≤ y`. -/
theorem sum_exp_killedWaitingGenerator_le_exp_neg {A : W → W → ℝ} {σ α : W → ℝ} {θ : ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hα : ∀ w, θ ≤ α w)
    {y : ℝ} (hy : 0 ≤ y) (w : W) :
    ∑ w', NormedSpace.exp (y • killedWaitingGenerator A σ α) w w' ≤ Real.exp (-θ * y) := by
  set B := killedWaitingGenerator A σ α
  let B' : Matrix W W ℝ := B + θ • (1 : Matrix W W ℝ)
  have hB' : IsSubMarkovGenerator B' :=
    isSubMarkovGenerator_killedWaitingGenerator_add_smul hA hσ hα
  have hsplit : y • B = (-(θ * y)) • (1 : Matrix W W ℝ) + y • B' := by
    ext a b; simp only [B', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hexp : NormedSpace.exp (y • B) = Real.exp (-θ * y) • NormedSpace.exp (y • B') := by
    rw [hsplit, Matrix.exp_add_of_commute _ _
      ((Commute.one_left (y • B')).smul_left (-(θ * y))),
      Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul, neg_mul]
  rw [hexp]; simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (sum_exp_smul_row_le_one_of_isSubMarkovGenerator hB' hy w)
private lemma neg_killedWaitingGenerator_resolvent {A : W → W → ℝ} {σ α : W → ℝ} {θ : ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hα : ∀ w, θ ≤ α w) :
    IsSubMarkovGenerator (killedWaitingGenerator A σ α + θ • (1 : Matrix W W ℝ)) ∧
      -killedWaitingGenerator A σ α =
        θ • (1 : Matrix W W ℝ) - (killedWaitingGenerator A σ α + θ • (1 : Matrix W W ℝ)) ∧
      (-killedWaitingGenerator A σ α)⁻¹ =
        ctmcResolvent (killedWaitingGenerator A σ α + θ • (1 : Matrix W W ℝ)) θ := by
  have heq : -killedWaitingGenerator A σ α =
      θ • (1 : Matrix W W ℝ) - (killedWaitingGenerator A σ α + θ • (1 : Matrix W W ℝ)) := by
    ext a b; simp [Matrix.sub_apply, Matrix.add_apply]
  exact ⟨isSubMarkovGenerator_killedWaitingGenerator_add_smul hA hσ hα, heq,
    by rw [heq, ctmcResolvent_def]⟩
/-- When abandonment rates satisfy `α ≥ θ > 0`, `killedWaitingProb A σ α y w` converges as `y → ∞`
to `((-killedWaitingGenerator A σ α)⁻¹ *ᵥ σ) w`. -/
theorem tendsto_killedWaitingProb_atTop {A : W → W → ℝ} {σ α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w)
    (hα_pos : ∃ θ > 0, ∀ w, θ ≤ α w) (w : W) :
    Tendsto (fun y ↦ killedWaitingProb A σ α y w) atTop
      (𝓝 (((-killedWaitingGenerator A σ α)⁻¹ *ᵥ σ) w)) := by
  rcases hα_pos with ⟨θ, hθ, hα⟩
  set B := killedWaitingGenerator A σ α
  obtain ⟨hsub, hnegB, -⟩ := neg_killedWaitingGenerator_resolvent hA hσ hα
  have hmul_inv : (-B) * (-B)⁻¹ = 1 := by
    rw [hnegB, ← ctmcResolvent_def]; exact smul_one_sub_mul_ctmcResolvent hsub hθ
  have hint_eq : ∀ y : ℝ, Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 y =
      (1 - NormedSpace.exp (y • B)) * (-B)⁻¹ := fun y ↦ by
    have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral B 0 y
    rw [zero_smul, NormedSpace.exp_zero, Matrix.matrixIntervalIntegral_mul_const B fun a b ↦
      Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul B) 0 y a b] at hftc
    have h1 : 1 - NormedSpace.exp (y • B) =
        Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 y * (-B) := by
      rw [Matrix.mul_neg, ← hftc, neg_sub]
    calc Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 y
        = Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 y *
            ((-B) * (-B)⁻¹) := by rw [hmul_inv, Matrix.mul_one]
      _ = (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 y * (-B)) *
            (-B)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (1 - NormedSpace.exp (y • B)) * (-B)⁻¹ := by rw [← h1]
  have hexp_tendsto : ∀ w' : W, Tendsto (fun y : ℝ ↦ NormedSpace.exp (y • B) w w') atTop (𝓝 0) :=
    fun w' ↦ tendsto_zero_of_norm_le_exp_neg (C := 1) hθ fun {y} hy ↦ by
      have hnn := (Matrix.isMetzler_iff_forall_exp_nonneg B).mp
        (isMetzler_killedWaitingGenerator σ α hA) y hy
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (hnn.apply w w')]
      exact (Finset.single_le_sum (fun k _ ↦ hnn.apply w k) (Finset.mem_univ w')).trans
        (sum_exp_killedWaitingGenerator_le_exp_neg hA hσ hα hy w)
  have hrem_tendsto : Tendsto
      (fun y : ℝ ↦ ((NormedSpace.exp (y • B) * (-B)⁻¹) *ᵥ σ) w) atTop (𝓝 0) := by
    have heq : (fun y : ℝ ↦ ((NormedSpace.exp (y • B) * (-B)⁻¹) *ᵥ σ) w) =
        fun y : ℝ ↦ ∑ w' : W, NormedSpace.exp (y • B) w w' * (((-B)⁻¹ *ᵥ σ) w') := by
      ext y; rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    simpa using tendsto_finsetSum Finset.univ fun w' _ ↦
      (hexp_tendsto w').mul_const (((-B)⁻¹ *ᵥ σ) w')
  have hprob_eq : (fun y : ℝ ↦ killedWaitingProb A σ α y w) =
      fun y : ℝ ↦ ((-B)⁻¹ *ᵥ σ) w - ((NormedSpace.exp (y • B) * (-B)⁻¹) *ᵥ σ) w := by
    ext y; rw [killedWaitingProb_def, hint_eq y, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
      Pi.sub_apply]
  rw [hprob_eq]; simpa using tendsto_const_nhds.sub hrem_tendsto
/-- Eventual service probability equals `1 - ((-B)⁻¹ *ᵥ α) w` when `α ≥ θ > 0`. -/
theorem killedWaitingLimit_eq_one_sub_abandon {A : W → W → ℝ} {σ α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w)
    (hα_pos : ∃ θ > 0, ∀ w, θ ≤ α w) (w : W) :
    ((-killedWaitingGenerator A σ α)⁻¹ *ᵥ σ) w =
      1 - ((-killedWaitingGenerator A σ α)⁻¹ *ᵥ α) w := by
  rcases hα_pos with ⟨θ, hθ, hα⟩
  set B := killedWaitingGenerator A σ α
  obtain ⟨hsub, hnegB, -⟩ := neg_killedWaitingGenerator_resolvent hA hσ hα
  have hinv_mul : (-B)⁻¹ * (-B) = 1 := by
    rw [hnegB, ← ctmcResolvent_def]; exact ctmcResolvent_mul_smul_one_sub hsub hθ
  have hB1 : (-B) *ᵥ (fun _ : W ↦ (1 : ℝ)) = σ + α := by
    ext a; rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.add_apply]
    have hs : (B *ᵥ fun _ : W ↦ (1 : ℝ)) a = -(σ a + α a) := by
      simpa [Matrix.mulVec, dotProduct] using sum_killedWaitingGenerator_row A σ α a
    linarith
  have hv := congr_fun (congr_arg ((-B)⁻¹ *ᵥ ·) hB1) w
  rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_add, Pi.add_apply] at hv
  linarith
/-- Whenever `α ≥ θ > 0`, the eventual service probability `((-B)⁻¹ *ᵥ σ) w` is strictly `< 1`. -/
theorem killedWaitingLimit_lt_one {A : W → W → ℝ} {σ α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w)
    (hα_pos : ∃ θ > 0, ∀ w, θ ≤ α w) (w : W) :
    ((-killedWaitingGenerator A σ α)⁻¹ *ᵥ σ) w < 1 := by
  rw [killedWaitingLimit_eq_one_sub_abandon hA hσ hα_pos w]
  rcases hα_pos with ⟨θ, hθ, hα⟩
  obtain ⟨hsub, -, hinv⟩ := neg_killedWaitingGenerator_resolvent hA hσ hα
  obtain ⟨hnn, hdiag_pos⟩ := isEntrywiseNonneg_ctmcResolvent_and_diag_pos hsub hθ
  have hab_pos : 0 < ((-killedWaitingGenerator A σ α)⁻¹ *ᵥ α) w := by
    rw [hinv, Matrix.mulVec, dotProduct]
    exact lt_of_lt_of_le (mul_pos (hdiag_pos w) (lt_of_lt_of_le hθ (hα w))) <|
      Finset.single_le_sum
        (f := fun w' ↦ ctmcResolvent (killedWaitingGenerator A σ α + θ • 1) θ w w' * α w')
        (fun w' _ ↦ mul_nonneg (hnn.apply w w') (le_trans hθ.le (hα w'))) (Finset.mem_univ w)
  linarith
/-- First-step rational Laplace equation for `killedWaitingLaplace A σ α s w` for `0 < s`. -/
theorem killedWaitingLaplace_eq_div {A : W → W → ℝ} {σ α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hα : ∀ w, 0 ≤ α w)
    {s : ℝ} (hs : 0 < s) (w : W) :
    killedWaitingLaplace A σ α s w =
      (σ w / s + ∑ w' ∈ Finset.univ.erase w, A w w' * killedWaitingLaplace A σ α s w') /
        (killedWaitingExitRate A σ α w + s) := by
  have hsub := isSubMarkovGenerator_killedWaitingGenerator hA hσ hα
  have hres : killedWaitingLaplace A σ α s =
      ctmcResolvent (killedWaitingGenerator A σ α) s *ᵥ (s⁻¹ • σ) :=
    funext fun a ↦ (integrableOn_and_laplace_matrixIntervalIntegral_exp_mulVec hsub σ hs a).2
  have hsys := (eq_ctmcResolvent_mulVec_of_smul_one_sub_mulVec hsub hs _ _).mpr hres
  have hdiv := (smul_one_sub_mulVec_eq_iff_forall_eq_div hsub hs _ _).mp hsys w
  rw [subMarkovExitRate_killedWaitingGenerator] at hdiv; rw [hdiv]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]; congr 1
  exact Finset.sum_congr rfl fun w' hw' ↦ by
    rw [killedWaitingGenerator_of_ne A σ α (Finset.ne_of_mem_erase hw').symm]
/-- Uniqueness of the killed waiting-time Laplace system for `0 < s`. -/
theorem eq_killedWaitingLaplace_of_eq_div {A : W → W → ℝ} {σ α : W → ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hα : ∀ w, 0 ≤ α w)
    {s : ℝ} (hs : 0 < s) {f : W → ℝ}
    (hf : ∀ w, f w = (σ w / s + ∑ w' ∈ Finset.univ.erase w, A w w' * f w') /
      (killedWaitingExitRate A σ α w + s)) : f = killedWaitingLaplace A σ α s := by
  have hsub := isSubMarkovGenerator_killedWaitingGenerator hA hσ hα
  have hdiv : ∀ w, f w =
      ((s⁻¹ • σ) w + ∑ w' ∈ Finset.univ.erase w, killedWaitingGenerator A σ α w w' * f w') /
        (subMarkovExitRate (killedWaitingGenerator A σ α) w + s) := fun w ↦ by
    rw [subMarkovExitRate_killedWaitingGenerator, hf w]; congr 1
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]; congr 1
    exact Finset.sum_congr rfl fun w' hw' ↦ by
      rw [killedWaitingGenerator_of_ne A σ α (Finset.ne_of_mem_erase hw').symm]
  have hsys := (smul_one_sub_mulVec_eq_iff_forall_eq_div hsub hs _ _).mpr hdiv
  have hres : killedWaitingLaplace A σ α s =
      ctmcResolvent (killedWaitingGenerator A σ α) s *ᵥ (s⁻¹ • σ) :=
    funext fun a ↦ (integrableOn_and_laplace_matrixIntervalIntegral_exp_mulVec hsub σ hs a).2
  rw [(eq_ctmcResolvent_mulVec_of_smul_one_sub_mulVec hsub hs _ _).mp hsys, hres]
end KilledWaitingTime

/-! ### 6. Concrete non-degenerate `Fin 2` waiting-time witness -/

section FinTwoWitness
private def witnessTrans : Fin 2 → Fin 2 → ℝ := fun w w' ↦ if w = 0 ∧ w' = 1 then 1 else 0
private def witnessServ : Fin 2 → ℝ := ![1, 2]
private def witnessAbandon : Fin 2 → ℝ := ![1, 1]
/-- Non-vacuity and sharpness witness on `Fin 2`: a coupled two-state waiting chain with queue
advancement rate `1` from `0` to `1`, service rates `(1, 2)`, and uniform abandonment rate `1`
exhibits strictly positive waiting probability `0 < killedWaitingProb` for all `y > 0`, exact
closed-form Laplace transform `(5 + s) / (s * (3 + s) ^ 2)` at state `0`, and eventual service
limit `5 / 9 < 1` as `y → ∞`. -/
theorem finTwoWaitingWitness_properties :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (σ α : Fin 2 → ℝ),
      A 0 1 = 1 ∧ (∀ w w', w ≠ w' → 0 ≤ A w w') ∧ (∀ w, 0 ≤ σ w) ∧ (∀ w, 1 ≤ α w) ∧
      (∀ y : ℝ, 0 < y → 0 < killedWaitingProb A σ α y 0) ∧
      (∀ s : ℝ, 0 < s → killedWaitingLaplace A σ α s 0 = (5 + s) / (s * (3 + s) ^ 2)) ∧
      Tendsto (fun y ↦ killedWaitingProb A σ α y 0) atTop (𝓝 (5 / 9 : ℝ)) ∧
      ((-killedWaitingGenerator A σ α)⁻¹ *ᵥ σ) 0 = (5 / 9 : ℝ) ∧
      ((-killedWaitingGenerator A σ α)⁻¹ *ᵥ σ) 0 < 1 := by
  have hA : ∀ w w' : Fin 2, w ≠ w' → 0 ≤ witnessTrans w w' := fun w w' _ ↦ by
    dsimp [witnessTrans]; split_ifs <;> norm_num
  have hσ : ∀ w : Fin 2, 0 ≤ witnessServ w := fun w ↦ by fin_cases w <;> norm_num [witnessServ]
  have hα1 : ∀ w : Fin 2, 1 ≤ witnessAbandon w := fun w ↦ by
    fin_cases w <;> norm_num [witnessAbandon]
  have hα : ∀ w : Fin 2, 0 ≤ witnessAbandon w := fun w ↦ le_trans zero_le_one (hα1 w)
  have hexit0 : killedWaitingExitRate witnessTrans witnessServ witnessAbandon 0 = 3 := by
    have herase0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [killedWaitingExitRate_def, herase0]; norm_num [witnessTrans, witnessServ, witnessAbandon]
  have hexit1 : killedWaitingExitRate witnessTrans witnessServ witnessAbandon 1 = 3 := by
    have herase1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [killedWaitingExitRate_def, herase1]; norm_num [witnessTrans, witnessServ, witnessAbandon]
  refine ⟨witnessTrans, witnessServ, witnessAbandon, rfl, hA, hσ, hα1, ?_, ?_, ?_⟩
  · intro y hy
    rw [killedWaitingProb_def, matrixIntervalIntegral_exp_mulVec_apply]
    set B := killedWaitingGenerator witnessTrans witnessServ witnessAbandon
    have hcont : Continuous fun u : ℝ ↦ (NormedSpace.exp (u • B) *ᵥ witnessServ) 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply_apply 0 j).comp (Matrix.continuous_exp_smul B)).mul continuous_const
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 y) ?_ hy
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu.1
    let B' : Matrix (Fin 2) (Fin 2) ℝ := B + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hB'_nn : B'.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun a b ↦ by
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
        norm_num [B', B, killedWaitingGenerator_apply, hexit0, hexit1, witnessTrans, witnessServ,
          witnessAbandon]
    have hsplit : u • B = (-(3 * u)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + u • B' := by
      ext a b; simp [B', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hexp_eq : NormedSpace.exp (u • B) = Real.exp (-(3 * u)) • NormedSpace.exp (u • B') := by
      rw [hsplit, Matrix.exp_add_of_commute _ _
        ((Commute.one_left (u • B')).smul_left (-(3 * u))),
        Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hexp00 : 0 < NormedSpace.exp (u • B) 0 0 := by
      rw [hexp_eq, Matrix.smul_apply, smul_eq_mul]
      refine mul_pos (Real.exp_pos _) ?_
      have hftc := congr_fun (congr_fun (Matrix.exp_smul_sub_eq_matrixIntervalIntegral B' 0 u) 0) 0
      rw [zero_smul, NormedSpace.exp_zero, Matrix.sub_apply, Matrix.one_apply_eq] at hftc
      have hint_nn : 0 ≤ Matrix.matrixIntervalIntegral
          (fun τ ↦ NormedSpace.exp (τ • B') * B') 0 u 0 0 :=
        Matrix.matrixIntervalIntegral_apply_nonneg hu0 fun τ hτ ↦
          (((Matrix.isMetzler_iff_forall_exp_nonneg B').mp hB'_nn.isMetzler τ hτ.1).mul
            hB'_nn).apply 0 0
      linarith
    have hnn := isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator
      (isSubMarkovGenerator_killedWaitingGenerator hA hσ hα) hu0
    have hmv : (NormedSpace.exp (u • B) *ᵥ witnessServ) 0 =
        NormedSpace.exp (u • B) 0 0 + NormedSpace.exp (u • B) 0 1 * 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessServ]
    rw [hmv]; linarith [mul_nonneg (hnn.apply 0 1) (by norm_num : (0 : ℝ) ≤ 2)]
  · intro s hs
    let f : Fin 2 → ℝ := ![(5 + s) / (s * (3 + s) ^ 2), 2 / (s * (3 + s))]
    have hf : ∀ w : Fin 2, f w =
        (witnessServ w / s + ∑ w' ∈ Finset.univ.erase w, witnessTrans w w' * f w') /
          (killedWaitingExitRate witnessTrans witnessServ witnessAbandon w + s) := by
      intro w
      have hs3 : (3 + s) ≠ 0 := by linarith
      rcases Fin.exists_fin_two.mp ⟨w, rfl⟩ with rfl | rfl
      · have herase0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
        rw [herase0, hexit0]
        simp only [f, witnessServ, witnessTrans, Matrix.cons_val_zero, Matrix.cons_val_one,
          Finset.sum_singleton, and_self, ↓reduceIte, one_mul]
        field_simp [hs.ne', hs3]; ring
      · have herase1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
        rw [herase1, hexit1]
        simp only [f, witnessServ, witnessTrans, Matrix.cons_val_zero, Matrix.cons_val_one,
          Finset.sum_singleton, one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero]
        field_simp [hs.ne', hs3]
    exact (congr_fun (eq_killedWaitingLaplace_of_eq_div hA hσ hα hs hf) 0).symm
  · have hlim_val :
        ((-killedWaitingGenerator witnessTrans witnessServ witnessAbandon)⁻¹ *ᵥ witnessServ) 0 =
          (5 / 9 : ℝ) := by
      set B := killedWaitingGenerator witnessTrans witnessServ witnessAbandon
      let R : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 3, 1 / 9], ![0, 1 / 3]]
      have hinvR : (-B)⁻¹ = R := by
        refine Matrix.inv_eq_right_inv ?_
        ext a b
        rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
        rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
          norm_num [B, R, killedWaitingGenerator_apply, hexit0, hexit1, witnessTrans,
            witnessServ, witnessAbandon]
      rw [hinvR]; norm_num [R, witnessServ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨hlim_val ▸ tendsto_killedWaitingProb_atTop hA hσ ⟨1, one_pos, hα1⟩ 0,
      hlim_val, by rw [hlim_val]; norm_num⟩
end FinTwoWitness

end Papers.arxiv_2403_16399
