module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Motta, Kevin J. Sung, James Shee,
   "Quantum algorithms for the variational optimization of correlated electronic states with
   stochastic reconfiguration and the linear method", arXiv:2408.01833,
   https://arxiv.org/abs/2408.01833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2408_01833.ChannelMatrixElements
public import Papers.arxiv_2408_01833.LUCJ
public import Papers.arxiv_2408_01833.PauliChannels
public import Papers.arxiv_2408_01833.ShiftRules
public import Papers.arxiv_2408_01833.VariationalOpt

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Variance Bounds, Shot Allocation, and Asymptotic Scaling (Section IV & Tables I–II)

This module formalizes the measurement-variance analysis, Lagrange-multiplier shot allocation,
low-rank Hamiltonian estimator bounds, Jacobian variance propagation, and asymptotic circuit and
shot complexity bounds of Motta, Sung, and Shee (`arXiv:2408.01833`, Section IV and Tables I–II,
`main.tex`, lines 324–633). It also provides concrete
non-degenerate joint-hypothesis witnesses confirming non-vacuity of the main theorems.

## Main definitions

* `Papers.arxiv_2408_01833.sampleMean`: finite-sample empirical mean `(1 / S) ∑_{s=0}^{S-1} X_s`.
* `Papers.arxiv_2408_01833.oneBodyDiagEval`, `Papers.arxiv_2408_01833.oneBodyDiagOp`,
  `Papers.arxiv_2408_01833.lowRankHamiltonian`, `Papers.arxiv_2408_01833.hamiltonianLambda`:
  low-rank double-factorized electronic Hamiltonian and 1-norm scale `Λ = 2‖η‖₁ + ∑_γ 2‖ξ^γ‖₁²`
  (`main.tex:325–350`).
* `Papers.arxiv_2408_01833.gradCircuitCount`, `Papers.arxiv_2408_01833.gradShotCount`,
  `Papers.arxiv_2408_01833.overlapShiftCircuitCount`,
  `Papers.arxiv_2408_01833.overlapShiftShotCount`,
  `Papers.arxiv_2408_01833.overlapChannelCircuitCount`,
  `Papers.arxiv_2408_01833.overlapChannelShotCount`,
  `Papers.arxiv_2408_01833.hamChannelCircuitCount`,
  `Papers.arxiv_2408_01833.hamChannelShotCount`: exact circuit and shot counts from
  Sections IV.A–IV.C (`main.tex:395–397, 429–431, 477–479, 538–540`).

## Main results

* `Papers.arxiv_2408_01833.lagrange_shot_allocation_le`,
  `Papers.arxiv_2408_01833.lagrange_shot_allocation_eq`: Lagrange-multiplier optimality
  `(∑ |w_k|)² / S ≤ ∑ w_k² / S_k` (`main.tex:344`).
* `Papers.arxiv_2408_01833.variance_sampleMean_le`,
  `Papers.arxiv_2408_01833.variance_weighted_sampleMean_sum_le`,
  `Papers.arxiv_2408_01833.integral_quantum_measure`: `ProbabilityTheory.variance` bounds on
  product probability spaces `MeasureTheory.Measure.pi` and `Cslib.Quantum.measure`.
* `Papers.arxiv_2408_01833.lowRankHamiltonian_variance_bound`,
  `Papers.arxiv_2408_01833.lowRankHamiltonian_optimal_variance_bound`: Eqs.
  `eq:energy_variance_0` and `eq:energy_variance` (`main.tex:341, 347`).
* `Papers.arxiv_2408_01833.energy_gradient_variance_bound`,
  `Papers.arxiv_2408_01833.overlap_shift_variance_bound`,
  `Papers.arxiv_2408_01833.overlap_channel_variance_bound`,
  `Papers.arxiv_2408_01833.hamiltonian_channel_variance_bound`: Sections IV.A–IV.C variance
  bounds (`‖y‖₁² Λ² / S`, `‖y‖₁⁴ / S`, `9 / S`, `81 Λ² / S`).
* `Papers.arxiv_2408_01833.jacobian_gradient_variance_bound`,
  `Papers.arxiv_2408_01833.jacobian_gradient_shot_budget`: Section IV.D Jacobian variance
  propagation and shot budget (`main.tex:556–571`).
* `Papers.arxiv_2408_01833.gradCircuitCount_isBigO`,
  `Papers.arxiv_2408_01833.gradShotCount_isBigO`,
  `Papers.arxiv_2408_01833.overlapShiftCircuitCount_isBigO`,
  `Papers.arxiv_2408_01833.overlapShiftShotCount_isBigO`,
  `Papers.arxiv_2408_01833.overlapChannelCircuitCount_isBigO`,
  `Papers.arxiv_2408_01833.overlapChannelShotCount_isBigO`,
  `Papers.arxiv_2408_01833.hamChannelCircuitCount_isBigO`,
  `Papers.arxiv_2408_01833.hamChannelShotCount_isBigO`: Tables I & II (`main.tex:598–633`).
* `Papers.arxiv_2408_01833.nonvacuity_variational_lm`,
  `Papers.arxiv_2408_01833.nonvacuity_lucj_symmetries`,
  `Papers.arxiv_2408_01833.nonvacuity_channel_and_shift`,
  `Papers.arxiv_2408_01833.nonvacuity_lowRank_variance`: unconditional concrete non-degenerate
  witnesses for the main theorems.
-/

public section

namespace Papers.arxiv_2408_01833

open Complex Matrix Finset MeasureTheory ProbabilityTheory Filter Asymptotics
open Cslib.Quantum (ket pauliZ)

section LagrangeAllocation

/-- Lagrange-multiplier lower bound (`main.tex:344`): for any real weights `w_k` and positive
shot allocations `S_k > 0`, `(∑ |w_k|)² / (∑ S_k) ≤ ∑ w_k² / S_k`. -/
theorem lagrange_shot_allocation_le {κ : Type*} [Fintype κ] (w S : κ → ℝ)
    (hS : ∀ k, 0 < S k) (hStot : 0 < ∑ k, S k) :
    (∑ k, |w k|) ^ 2 / (∑ k, S k) ≤ ∑ k, w k ^ 2 / S k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun k ↦ |w k| / Real.sqrt (S k)) (fun k ↦ Real.sqrt (S k))
  have hlhs : ∑ k : κ, (|w k| / Real.sqrt (S k)) * Real.sqrt (S k) = ∑ k : κ, |w k| := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : Real.sqrt (S k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hS k))
    field_simp [hsq]
  have hr1 : ∑ k : κ, (|w k| / Real.sqrt (S k)) ^ 2 = ∑ k : κ, w k ^ 2 / S k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt (hS k))]
  have hr2 : ∑ k : κ, Real.sqrt (S k) ^ 2 = ∑ k : κ, S k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (le_of_lt (hS k))
  rw [hlhs, hr1, hr2] at hcs
  exact (div_le_iff₀ hStot).mpr hcs

/-- Equality case of Lagrange-multiplier shot allocation (`main.tex:344`): setting
`S_k = |w_k| * S_tot / (∑ |w_j|)` (when all `w_k ≠ 0` and `S_tot > 0`) sums to `S_tot` and attains
exact minimum variance `(∑ |w_k|)² / S_tot`. -/
theorem lagrange_shot_allocation_eq {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → ℝ)
    (hw : ∀ k, w k ≠ 0) {S_tot : ℝ} (hS : 0 < S_tot) :
    let W := ∑ j : κ, |w j|
    let S : κ → ℝ := fun k ↦ |w k| * S_tot / W
    (∀ k, 0 < S k) ∧ (∑ k, S k = S_tot) ∧ (∑ k, w k ^ 2 / S k = W ^ 2 / S_tot) := by
  intro W S
  have hW : 0 < W := by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hk₀ : 0 < |w k₀| := abs_pos.mpr (hw k₀)
    have hle : |w k₀| ≤ W :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ k₀)
    linarith
  have hSpos : ∀ k, 0 < S k := fun k ↦ by
    have hk : 0 < |w k| := abs_pos.mpr (hw k)
    dsimp only [S]; positivity
  have hsum : ∑ k, S k = S_tot := by
    dsimp only [S]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have hWne : W ≠ 0 := ne_of_gt hW
    field_simp [hWne]
    rfl
  have hvar : ∑ k, w k ^ 2 / S k = W ^ 2 / S_tot := by
    have hterm : ∀ k : κ, w k ^ 2 / S k = |w k| * W / S_tot := fun k ↦ by
      dsimp only [S]
      have hk : |w k| ≠ 0 := abs_ne_zero.mpr (hw k)
      have hWne : W ≠ 0 := ne_of_gt hW
      have hSne : S_tot ≠ 0 := ne_of_gt hS
      rw [← sq_abs (w k)]
      field_simp [hk, hWne, hSne]
    simp_rw [hterm]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  exact ⟨hSpos, hsum, hvar⟩

/-- Upper bound under proportional (or ceiling-rounded integer) shot allocation: if
`S_k ≥ |w_k| * S_tot / (∑ |w_j|)` with `S_k > 0`, `S_tot > 0`, then
`∑ w_k² / S_k ≤ (∑ |w_k|)² / S_tot`. -/
theorem lagrange_shot_allocation_upper {κ : Type*} [Fintype κ] (w S : κ → ℝ) {S_tot : ℝ}
    (hS : ∀ k, 0 < S k) (hStot : 0 < S_tot)
    (halloc : ∀ k, |w k| * S_tot ≤ S k * ∑ j, |w j|) :
    ∑ k, w k ^ 2 / S k ≤ (∑ k, |w k|) ^ 2 / S_tot := by
  let W := ∑ j : κ, |w j|
  have hterm : ∀ k : κ, w k ^ 2 / S k ≤ |w k| * W / S_tot := fun k ↦ by
    rw [div_le_div_iff₀ (hS k) hStot, ← sq_abs (w k)]
    calc |w k| ^ 2 * S_tot = |w k| * (|w k| * S_tot) := by ring
      _ ≤ |w k| * (S k * W) := mul_le_mul_of_nonneg_left (halloc k) (abs_nonneg _)
      _ = |w k| * W * S k := by ring
  calc ∑ k, w k ^ 2 / S k ≤ ∑ k, |w k| * W / S_tot := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k, |w k|) * W / S_tot := by rw [← Finset.sum_div, ← Finset.sum_mul]
    _ = W ^ 2 / S_tot := by ring

end LagrangeAllocation

section SampleMeanVariance

/-- Sample mean of `S` independent draws of a real-valued observable `X`. -/
noncomputable def sampleMean {Ω : Type*} (S : ℕ) (X : Ω → ℝ) (ω : Fin S → Ω) : ℝ :=
  (S : ℝ)⁻¹ * ∑ s : Fin S, X (ω s)

/-- Any bounded measurable observable `|X| ≤ M` on a probability space satisfies
`Var[X; μ] ≤ M²`. -/
theorem variance_le_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : Measurable X) {M : ℝ}
    (hX : ∀ ω, |X ω| ≤ M) :
    Var[X; μ] ≤ M ^ 2 := by
  have hle := ProbabilityTheory.variance_le_expectation_sq (μ := μ) hXm.aestronglyMeasurable
  have hsq_le : ∀ ω, (X ^ 2) ω ≤ M ^ 2 := fun ω ↦ by
    change X ω ^ 2 ≤ M ^ 2
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hX ω) 2
  have hmem : MemLp X 2 μ :=
    MeasureTheory.memLp_of_bounded
      (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hX ω)) hXm.aestronglyMeasurable 2
  have hint : Integrable (X ^ 2) μ := hmem.integrable_sq
  have hmono : ∫ ω, (X ^ 2) ω ∂μ ≤ ∫ _ : Ω, M ^ 2 ∂μ :=
    MeasureTheory.integral_mono hint (integrable_const (M ^ 2)) hsq_le
  have hconst : ∫ _ : Ω, M ^ 2 ∂μ = M ^ 2 := by simp
  exact hle.trans (hmono.trans_eq hconst)

/-- Exact variance of an `S`-shot i.i.d. sample mean on `Measure.pi`:
`Var[sampleMean S X; Measure.pi] = Var[X; μ] / S`. -/
theorem variance_sampleMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : ℕ} (hS : 0 < S) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[sampleMean S X; Measure.pi (fun _ : Fin S ↦ μ)] = Var[X; μ] / (S : ℝ) := by
  have hfun : sampleMean S X = fun ω : Fin S → Ω ↦ (S : ℝ)⁻¹ * (∑ s : Fin S, fun ω' : Fin S → Ω ↦
      X (ω' s)) ω := by
    ext ω; simp [sampleMean, Finset.sum_apply]
  rw [hfun, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_sum_pi (fun _ : Fin S ↦ hX)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  field_simp [hSne]

/-- Bounded-observable `S`-shot sample-mean variance bound:
if `|X| ≤ M` then `Var[sampleMean S X; Measure.pi] ≤ M² / S`. -/
theorem variance_sampleMean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : ℕ} (hS : 0 < S) {X : Ω → ℝ} (hXm : Measurable X)
    {M : ℝ} (hX : ∀ ω, |X ω| ≤ M) :
    Var[sampleMean S X; Measure.pi (fun _ : Fin S ↦ μ)] ≤ M ^ 2 / (S : ℝ) := by
  have hmem : MemLp X 2 μ :=
    MeasureTheory.memLp_of_bounded
      (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hX ω)) hXm.aestronglyMeasurable 2
  rw [variance_sampleMean μ hS hmem]
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  exact div_le_div_of_nonneg_right (variance_le_sq_of_abs_le μ hXm hX) (le_of_lt hSpos)

/-- Exact variance of a weighted sum of independent group estimators on a nested product space
`Measure.pi`. -/
theorem variance_weighted_sum_pi {κ : Type*} [Fintype κ] {Ω : κ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (c : κ → ℝ) {Y : ∀ k, Ω k → ℝ} (hY : ∀ k, MemLp (Y k) 2 (μ k)) :
    Var[fun ω : ∀ k, Ω k ↦ ∑ k, c k * Y k (ω k); Measure.pi μ] =
      ∑ k, c k ^ 2 * Var[Y k; μ k] := by
  have hfun : (fun ω : ∀ k, Ω k ↦ ∑ k, c k * Y k (ω k)) =
      ∑ k : κ, fun ω : ∀ j, Ω j ↦ (fun x ↦ c k * Y k x) (ω k) := by
    ext ω; simp [Finset.sum_apply]
  have hY' : ∀ k, MemLp (fun x ↦ c k * Y k x) 2 (μ k) := fun k ↦ (hY k).const_mul (c k)
  rw [hfun, ProbabilityTheory.variance_sum_pi hY']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact ProbabilityTheory.variance_const_mul (c k) (Y k) (μ k)

/-- Combined multi-group shot-allocation variance bound for a linear combination of independent
`S_k`-shot sample-mean estimators `∑_k c_k sampleMean (S_k) (X_k)`:
`Var[...] ≤ ∑_k c_k² M_k² / S_k`. -/
theorem variance_weighted_sampleMean_sum_le {κ : Type*} [Fintype κ] {Ω : κ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (S : κ → ℕ) (hS : ∀ k, 0 < S k) (c : κ → ℝ) {X : ∀ k, Ω k → ℝ}
    (hXm : ∀ k, Measurable (X k)) {M : κ → ℝ}
    (hX : ∀ k ω, |X k ω| ≤ M k) :
    Var[fun ω : ∀ k, Fin (S k) → Ω k ↦ ∑ k, c k * sampleMean (S k) (X k) (ω k);
      Measure.pi fun k ↦ Measure.pi fun _ : Fin (S k) ↦ μ k] ≤
      ∑ k, c k ^ 2 * M k ^ 2 / (S k : ℝ) := by
  have hmem_mean : ∀ k,
      MemLp (sampleMean (S k) (X k)) 2 (Measure.pi fun _ : Fin (S k) ↦ μ k) := fun k ↦ by
    have hm : Measurable (sampleMean (S k) (X k)) := by
      unfold sampleMean
      exact (Finset.measurable_sum Finset.univ fun s _ ↦
        (hXm k).comp (measurable_pi_apply s)).const_mul _
    have hbd : ∀ ω : Fin (S k) → Ω k, |sampleMean (S k) (X k) ω| ≤ M k := fun ω ↦ by
      unfold sampleMean
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (S k))]
      have hsum : |∑ s : Fin (S k), X k (ω s)| ≤ (S k : ℝ) * M k := by
        calc |∑ s : Fin (S k), X k (ω s)|
            ≤ ∑ s : Fin (S k), |X k (ω s)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s : Fin (S k), M k := Finset.sum_le_sum fun s _ ↦ hX k (ω s)
          _ = (S k : ℝ) * M k := by simp
      have hSpos : (0 : ℝ) < (S k : ℝ) := Nat.cast_pos.mpr (hS k)
      calc (S k : ℝ)⁻¹ * |∑ s : Fin (S k), X k (ω s)|
          ≤ (S k : ℝ)⁻¹ * ((S k : ℝ) * M k) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hSpos))
        _ = M k := by field_simp [ne_of_gt hSpos]
    exact MeasureTheory.memLp_of_bounded
      (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hbd ω)) hm.aestronglyMeasurable 2
  rw [variance_weighted_sum_pi (fun k ↦ Measure.pi fun _ : Fin (S k) ↦ μ k) c hmem_mean]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hv := variance_sampleMean_le (μ k) (hS k) (hXm k) (hX k)
  calc c k ^ 2 * Var[sampleMean (S k) (X k); Measure.pi fun _ : Fin (S k) ↦ μ k]
      ≤ c k ^ 2 * (M k ^ 2 / (S k : ℝ)) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = c k ^ 2 * M k ^ 2 / (S k : ℝ) := by ring

/-- Exact complex estimator variance identity: for complex weights `c_k` and independent real
observables `Y_k`, the total complex variance `Var[Re Z] + Var[Im Z]` equals
`∑_k ‖c_k‖² Var[Y_k]`. -/
theorem complex_variance_weighted_sum_pi {κ : Type*} [Fintype κ] {Ω : κ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (c : κ → ℂ) {Y : ∀ k, Ω k → ℝ} (hY : ∀ k, MemLp (Y k) 2 (μ k)) :
    Var[fun ω : ∀ k, Ω k ↦ ∑ k, (c k).re * Y k (ω k); Measure.pi μ] +
      Var[fun ω : ∀ k, Ω k ↦ ∑ k, (c k).im * Y k (ω k); Measure.pi μ] =
      ∑ k, ‖c k‖ ^ 2 * Var[Y k; μ k] := by
  rw [variance_weighted_sum_pi μ (fun k ↦ (c k).re) hY,
    variance_weighted_sum_pi μ (fun k ↦ (c k).im) hY, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnorm : ‖c k‖ ^ 2 = (c k).re ^ 2 + (c k).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm]; ring

/-- Computational-basis quantum measurement expectation identity via `Cslib.Quantum.measure`:
for any unit state `ψ` and diagonal observable `f`, the Bochner integral against
`(Cslib.Quantum.measure ψ hψ).toMeasure` equals `energyExpect (diagonal f) ψ`. -/
theorem integral_quantum_measure {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (f : ι → ℝ) :
    ∫ x, f x ∂(Cslib.Quantum.measure ψ hψ).toMeasure =
      energyExpect (Matrix.diagonal fun x ↦ (f x : ℂ)) ψ := by
  have hint : Integrable f (Cslib.Quantum.measure ψ hψ).toMeasure :=
    Integrable.of_finite
  rw [MeasureTheory.integral_fintype hint, energyExpect_eq, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hreal : ((Cslib.Quantum.measure ψ hψ).toMeasure).real {x} = ‖ψ.ofLp x‖ ^ 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hdiag : ((Matrix.diagonal fun y : ι ↦ (f y : ℂ)).toEuclideanLin ψ).ofLp x =
      (f x : ℂ) * ψ.ofLp x := by
    rw [toEuclideanLin_ofLp]
    simp [Matrix.diagonal_apply]
  rw [hreal, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, hdiag]
  have hprod : ((f x : ℂ) * ψ.ofLp x * star (ψ.ofLp x)).re = ‖ψ.ofLp x‖ ^ 2 * f x := by
    have hmul : ψ.ofLp x * star (ψ.ofLp x) = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [mul_assoc, hmul, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]
  exact hprod.symm

end SampleMeanVariance

section LowRankHamiltonian

variable {N : ℕ}

/-- Eigenvalue `∑_{p,σ} η_p x_{pσ}` of the diagonal one-body operator `N̂₀ = ∑_{p,σ} η_p n̂_{pσ}`
on a computational basis state `x : Fin (2 * N) → Bool` (`main.tex:333`). -/
def oneBodyDiagEval (η : Fin N → ℝ) (x : Fin (2 * N) → Bool) : ℝ :=
  ∑ p : Fin N, ∑ σ : Bool, if x (spinOrbEquiv N (p, σ)) then η p else 0

/-- Diagonal one-body operator `N̂₀ = ∑_{p,σ} η_p n̂_{pσ}` (`main.tex:333`). -/
noncomputable def oneBodyDiagOp (η : Fin N → ℝ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  Matrix.diagonal fun x ↦ (oneBodyDiagEval η x : ℂ)

/-- Equivalence of `oneBodyDiagOp η` with the explicit number-operator sum
`∑_{p,σ} η_p n̂_{pσ}` (`main.tex:333`). -/
theorem oneBodyDiagOp_eq_sum_numberOp (η : Fin N → ℝ) :
    oneBodyDiagOp η =
      ∑ p : Fin N, ∑ σ : Bool, (η p : ℂ) • numberOp (spinOrbEquiv N (p, σ)) := by
  ext y x
  simp only [oneBodyDiagOp, oneBodyDiagEval, numberOp_eq, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    cases y (spinOrbEquiv N (p, σ)) <;> simp
  · simp [hyx]

/-- Uniform bound on one-body eigenvalues: `|⟨x | N̂₀ | x⟩| ≤ 2 ‖η‖₁` (`main.tex:341`), where the
factor `2` comes from the two spin sectors `σ ∈ {α, β}`. -/
theorem abs_oneBodyDiagEval_le (η : Fin N → ℝ) (x : Fin (2 * N) → Bool) :
    |oneBodyDiagEval η x| ≤ 2 * ∑ p : Fin N, |η p| := by
  unfold oneBodyDiagEval
  calc |∑ p : Fin N, ∑ σ : Bool, if x (spinOrbEquiv N (p, σ)) then η p else 0|
      ≤ ∑ p : Fin N, |∑ σ : Bool, if x (spinOrbEquiv N (p, σ)) then η p else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin N, ∑ σ : Bool, |if x (spinOrbEquiv N (p, σ)) then η p else 0| :=
        Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin N, ∑ _σ : Bool, |η p| := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun σ _ ↦ ?_
        split_ifs
        · exact le_rfl
        · simp [abs_nonneg]
    _ = 2 * ∑ p : Fin N, |η p| := by
        simp [two_mul, Finset.mul_sum]

/-- Uniform bound on squared two-body Cholesky eigenvalues:
`|(1 / 2) ⟨x | N̂_γ² | x⟩| ≤ 2 ‖ξ^γ‖₁²`, whose square is `4 ‖ξ^γ‖₁⁴` (`main.tex:341`). -/
theorem abs_half_sq_oneBodyDiagEval_le (ξ : Fin N → ℝ) (x : Fin (2 * N) → Bool) :
    |(1 / 2 : ℝ) * (oneBodyDiagEval ξ x) ^ 2| ≤ 2 * (∑ p : Fin N, |ξ p|) ^ 2 := by
  have h1 := abs_oneBodyDiagEval_le ξ x
  have hsq : (oneBodyDiagEval ξ x) ^ 2 ≤ (2 * ∑ p : Fin N, |ξ p|) ^ 2 := by
    rw [← sq_abs (oneBodyDiagEval ξ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (oneBodyDiagEval ξ x) ^ 2)]
  nlinarith

/-- Low-rank double-factorized electronic Hamiltonian (`main.tex:328–331`):
`Ĥ = U₀† N̂₀ U₀ + (1/2) ∑_{γ=0}^{N_γ-1} U_γ† N̂_γ² U_γ`. -/
noncomputable def lowRankHamiltonian {Nγ : ℕ}
    (U₀ : Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ)
    (U : Fin Nγ → Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ)
    (η : Fin N → ℝ) (ξ : Fin Nγ → Fin N → ℝ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  U₀ᴴ * oneBodyDiagOp η * U₀ +
    (2⁻¹ : ℂ) • ∑ γ : Fin Nγ, (U γ)ᴴ * (oneBodyDiagOp (ξ γ) * oneBodyDiagOp (ξ γ)) * U γ

/-- Measurement 1-norm scale `Λ = 2 ‖η‖₁ + ∑_γ 2 ‖ξ^γ‖₁²` (`main.tex:349`). -/
def hamiltonianLambda {Nγ : ℕ} (η : Fin N → ℝ) (ξ : Fin Nγ → Fin N → ℝ) : ℝ :=
  2 * (∑ p : Fin N, |η p|) + ∑ γ : Fin Nγ, 2 * (∑ p : Fin N, |ξ γ p|) ^ 2

/-- `hamiltonianLambda η ξ` is nonnegative. -/
theorem hamiltonianLambda_nonneg {Nγ : ℕ} (η : Fin N → ℝ) (ξ : Fin Nγ → Fin N → ℝ) :
    0 ≤ hamiltonianLambda η ξ := by
  unfold hamiltonianLambda
  have h1 : 0 ≤ ∑ p : Fin N, |η p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ γ : Fin Nγ, 2 * (∑ p : Fin N, |ξ γ p|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Unbiasedness of the low-rank quantum measurement decomposition (`main.tex:338`):
`⟨ψ | Ĥ | ψ⟩` equals the sum of expectations of `oneBodyDiagEval η` under `U₀ |ψ⟩` and
`(1/2) (oneBodyDiagEval (ξ γ))²` under `U_γ |ψ⟩`. -/
theorem energyExpect_lowRankHamiltonian {Nγ : ℕ}
    (U₀ : Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ)
    (U : Fin Nγ → Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ)
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ)
    (hU : ∀ γ, U γ ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ)
    (η : Fin N → ℝ) (ξ : Fin Nγ → Fin N → ℝ)
    (ψ : EuclideanSpace ℂ (Fin (2 * N) → Bool)) (hψ : ‖ψ‖ = 1) :
    have hnorm : ∀ M ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ, ‖M.toEuclideanLin ψ‖ = 1 :=
      fun M hM ↦ by
        have hc : inner ℂ (M.toEuclideanLin ψ) (M.toEuclideanLin ψ) = inner ℂ ψ ψ := by
          have hadj : M.toEuclideanLin.adjoint = Mᴴ.toEuclideanLin :=
            (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
          rw [← LinearMap.adjoint_inner_right, hadj, ← toEuclideanLin_mul,
            show Mᴴ * M = 1 from by
              simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM,
            toEuclideanLin_one]
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hc
        have hsq : ‖M.toEuclideanLin ψ‖ ^ 2 = 1 := by
          have : ‖M.toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast hc
          rw [this, hψ, one_pow]
        nlinarith [norm_nonneg (M.toEuclideanLin ψ)]
    energyExpect (lowRankHamiltonian U₀ U η ξ) ψ =
      (∫ x, oneBodyDiagEval η x
        ∂(Cslib.Quantum.measure (U₀.toEuclideanLin ψ) (hnorm U₀ hU₀)).toMeasure) +
      ∑ γ : Fin Nγ,
        ∫ x, ((1 / 2 : ℝ) * (oneBodyDiagEval (ξ γ) x) ^ 2)
          ∂(Cslib.Quantum.measure ((U γ).toEuclideanLin ψ) (hnorm (U γ) (hU γ))).toMeasure := by
  intro hnorm
  have hconj : ∀ (M D : Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ),
      inner ℂ ψ ((Mᴴ * D * M).toEuclideanLin ψ) =
        inner ℂ (M.toEuclideanLin ψ) (D.toEuclideanLin (M.toEuclideanLin ψ)) := fun M D ↦ by
    have hadj : M.toEuclideanLin.adjoint = Mᴴ.toEuclideanLin :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
    rw [toEuclideanLin_mul, toEuclideanLin_mul, ← hadj, LinearMap.adjoint_inner_right]
  rw [integral_quantum_measure, energyExpect_eq, lowRankHamiltonian]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, inner_add_right, inner_smul_right, inner_sum, Complex.add_re]
  congr 1
  · rw [hconj U₀ (oneBodyDiagOp η), energyExpect_eq, oneBodyDiagOp]
  · have hhalf : ((2⁻¹ : ℂ) * ∑ γ : Fin Nγ,
        inner ℂ ψ (((U γ)ᴴ * (oneBodyDiagOp (ξ γ) * oneBodyDiagOp (ξ γ)) *
          U γ).toEuclideanLin ψ)).re =
        ∑ γ : Fin Nγ,
          ((2⁻¹ : ℂ) * inner ℂ ((U γ).toEuclideanLin ψ)
            ((oneBodyDiagOp (ξ γ) * oneBodyDiagOp (ξ γ)).toEuclideanLin
              ((U γ).toEuclideanLin ψ))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by rw [hconj (U γ)]
    rw [hhalf]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_quantum_measure, energyExpect_eq]
    have hdiag_eq :
        (Matrix.diagonal fun x ↦ (((1 / 2 : ℝ) * (oneBodyDiagEval (ξ γ) x) ^ 2 : ℝ) : ℂ)) =
        (2⁻¹ : ℂ) • (oneBodyDiagOp (ξ γ) * oneBodyDiagOp (ξ γ)) := by
      rw [oneBodyDiagOp, Matrix.diagonal_mul_diagonal]
      ext y x
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · push_cast; ring
      · simp
    rw [hdiag_eq, map_smul, LinearMap.smul_apply, inner_smul_right]

/-- Low-rank Hamiltonian estimator variance bound (Eq. `eq:energy_variance_0`, `main.tex:341`):
measuring the `1 + N_γ` rotated circuits independently with `S_0, S_γ` shots yields
`Var[Ĥ_est] ≤ 4 ‖η‖₁² / S_0 + ∑_γ 4 ‖ξ^γ‖₁⁴ / S_γ`. -/
theorem lowRankHamiltonian_variance_bound {Nγ : ℕ}
    (μ : Option (Fin Nγ) → Measure (Fin (2 * N) → Bool))
    [∀ k, IsProbabilityMeasure (μ k)]
    (η : Fin N → ℝ) (ξ : Fin Nγ → Fin N → ℝ)
    (S : Option (Fin Nγ) → ℕ) (hS : ∀ k, 0 < S k) :
    let X : Option (Fin Nγ) → (Fin (2 * N) → Bool) → ℝ := fun k x ↦
      match k with
      | none => oneBodyDiagEval η x
      | some γ => (1 / 2 : ℝ) * (oneBodyDiagEval (ξ γ) x) ^ 2
    Var[fun ω : ∀ k, Fin (S k) → (Fin (2 * N) → Bool) ↦
          ∑ k : Option (Fin Nγ), sampleMean (S k) (X k) (ω k);
        Measure.pi fun k ↦ Measure.pi fun _ : Fin (S k) ↦ μ k] ≤
      4 * (∑ p : Fin N, |η p|) ^ 2 / (S none : ℝ) +
        ∑ γ : Fin Nγ, 4 * (∑ p : Fin N, |ξ γ p|) ^ 4 / (S (some γ) : ℝ) := by
  intro X
  let M : Option (Fin Nγ) → ℝ := fun k ↦
    match k with
    | none => 2 * ∑ p : Fin N, |η p|
    | some γ => 2 * (∑ p : Fin N, |ξ γ p|) ^ 2
  have hX : ∀ k x, |X k x| ≤ M k := fun k x ↦ by
    cases k with
    | none => exact abs_oneBodyDiagEval_le η x
    | some γ => exact abs_half_sq_oneBodyDiagEval_le (ξ γ) x
  have hmain := variance_weighted_sampleMean_sum_le μ S hS (fun _ ↦ (1 : ℝ))
    (fun k ↦ Measurable.of_discrete) hX
  simp only [one_mul, one_pow] at hmain
  have hrhs : ∑ k : Option (Fin Nγ), M k ^ 2 / (S k : ℝ) =
      4 * (∑ p : Fin N, |η p|) ^ 2 / (S none : ℝ) +
        ∑ γ : Fin Nγ, 4 * (∑ p : Fin N, |ξ γ p|) ^ 4 / (S (some γ) : ℝ) := by
    rw [Fintype.sum_option]
    congr 1
    · dsimp only [M]; ring
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp only [M]; ring
  exact hmain.trans_eq hrhs

/-- Lagrange-optimal low-rank Hamiltonian variance bound (Eq. `eq:energy_variance`, `main.tex:347`):
under proportional shot allocation `S_k ≥ M_k * S_tot / Λ`, `Var[Ĥ_est] ≤ Λ² / S_tot`. -/
theorem lowRankHamiltonian_optimal_variance_bound {Nγ : ℕ}
    (μ : Option (Fin Nγ) → Measure (Fin (2 * N) → Bool))
    [∀ k, IsProbabilityMeasure (μ k)]
    (η : Fin N → ℝ) (ξ : Fin Nγ → Fin N → ℝ)
    (S : Option (Fin Nγ) → ℕ) (hS : ∀ k, 0 < S k) {S_tot : ℝ} (hStot : 0 < S_tot)
    (halloc0 : 2 * (∑ p : Fin N, |η p|) * S_tot ≤ (S none : ℝ) * hamiltonianLambda η ξ)
    (hallocγ : ∀ γ : Fin Nγ,
      2 * (∑ p : Fin N, |ξ γ p|) ^ 2 * S_tot ≤ (S (some γ) : ℝ) * hamiltonianLambda η ξ) :
    let X : Option (Fin Nγ) → (Fin (2 * N) → Bool) → ℝ := fun k x ↦
      match k with
      | none => oneBodyDiagEval η x
      | some γ => (1 / 2 : ℝ) * (oneBodyDiagEval (ξ γ) x) ^ 2
    Var[fun ω : ∀ k, Fin (S k) → (Fin (2 * N) → Bool) ↦
          ∑ k : Option (Fin Nγ), sampleMean (S k) (X k) (ω k);
        Measure.pi fun k ↦ Measure.pi fun _ : Fin (S k) ↦ μ k] ≤
      (hamiltonianLambda η ξ) ^ 2 / S_tot := by
  intro X
  let w : Option (Fin Nγ) → ℝ := fun k ↦
    match k with
    | none => 2 * ∑ p : Fin N, |η p|
    | some γ => 2 * (∑ p : Fin N, |ξ γ p|) ^ 2
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by
    cases k with
    | none => exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    | some γ => positivity
  have hsum_w : ∑ k : Option (Fin Nγ), |w k| = hamiltonianLambda η ξ := by
    rw [Fintype.sum_option, abs_of_nonneg (hw_nonneg none)]
    have hsome : ∑ γ : Fin Nγ, |w (some γ)| = ∑ γ : Fin Nγ, w (some γ) :=
      Finset.sum_congr rfl fun γ _ ↦ abs_of_nonneg (hw_nonneg (some γ))
    rw [hsome]
    rfl
  have hbound := lowRankHamiltonian_variance_bound μ η ξ S hS
  have hlhs_eq :
      4 * (∑ p : Fin N, |η p|) ^ 2 / (S none : ℝ) +
        ∑ γ : Fin Nγ, 4 * (∑ p : Fin N, |ξ γ p|) ^ 4 / (S (some γ) : ℝ) =
      ∑ k : Option (Fin Nγ), w k ^ 2 / (S k : ℝ) := by
    rw [Fintype.sum_option]
    congr 1
    · dsimp only [w]; ring
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp only [w]; ring
  have hopt := lagrange_shot_allocation_upper w (fun k ↦ (S k : ℝ))
    (fun k ↦ Nat.cast_pos.mpr (hS k)) hStot fun k ↦ by
      rw [hsum_w, abs_of_nonneg (hw_nonneg k)]
      cases k with
      | none => exact halloc0
      | some γ => exact hallocγ γ
  rw [hsum_w] at hopt
  exact hbound.trans (hlhs_eq.le.trans hopt)

end LowRankHamiltonian

section EstimatorVariances

/-- Section IV.A energy-gradient variance bound (`main.tex:385–390`):
measuring the 4 shifted energies independently with variances `≤ Λ² / S_ℓ` gives
`Var[∂E/∂α_g] ≤ ∑_ℓ y_ℓ² Λ² / S_ℓ`, and `≤ ‖y‖₁² Λ² / S_tot = (1 + √2)² Λ² / S_tot` under optimal
shot allocation. -/
theorem energy_gradient_variance_bound {Ω : Fin 4 → Type*} [∀ ℓ, MeasurableSpace (Ω ℓ)]
    (μ : ∀ ℓ, Measure (Ω ℓ)) [∀ ℓ, IsProbabilityMeasure (μ ℓ)]
    {E_est : ∀ ℓ, Ω ℓ → ℝ} (hEmem : ∀ ℓ, MemLp (E_est ℓ) 2 (μ ℓ))
    (Λ : ℝ) (S : Fin 4 → ℝ)
    (hvar : ∀ ℓ, Var[E_est ℓ; μ ℓ] ≤ Λ ^ 2 / S ℓ) :
    Var[fun ω : ∀ ℓ, Ω ℓ ↦ ∑ ℓ : Fin 4, shiftWeight ℓ * E_est ℓ (ω ℓ); Measure.pi μ] ≤
      ∑ ℓ : Fin 4, shiftWeight ℓ ^ 2 * Λ ^ 2 / S ℓ := by
  rw [variance_weighted_sum_pi μ shiftWeight hEmem]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  calc shiftWeight ℓ ^ 2 * Var[E_est ℓ; μ ℓ]
      ≤ shiftWeight ℓ ^ 2 * (Λ ^ 2 / S ℓ) := mul_le_mul_of_nonneg_left (hvar ℓ) (sq_nonneg _)
    _ = shiftWeight ℓ ^ 2 * Λ ^ 2 / S ℓ := by ring

/-- Optimal shot-allocation form of Section IV.A (`main.tex:387`):
`∑_ℓ y_ℓ² Λ² / S_ℓ ≤ (1 + √2)² Λ² / S_tot` when `S_ℓ ≥ |y_ℓ| S_tot / ‖y‖₁`. -/
theorem energy_gradient_optimal_variance_bound (Λ : ℝ) {S_tot : ℝ} (hStot : 0 < S_tot)
    (S : Fin 4 → ℝ) (hS : ∀ ℓ, 0 < S ℓ)
    (halloc : ∀ ℓ, |shiftWeight ℓ| * S_tot ≤ S ℓ * ∑ j : Fin 4, |shiftWeight j|) :
    ∑ ℓ : Fin 4, shiftWeight ℓ ^ 2 * Λ ^ 2 / S ℓ ≤ (1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / S_tot := by
  have hopt := lagrange_shot_allocation_upper shiftWeight S hS hStot halloc
  rw [sum_abs_shiftWeight] at hopt
  calc ∑ ℓ : Fin 4, shiftWeight ℓ ^ 2 * Λ ^ 2 / S ℓ
      = Λ ^ 2 * ∑ ℓ : Fin 4, shiftWeight ℓ ^ 2 / S ℓ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ ≤ Λ ^ 2 * ((1 + Real.sqrt 2) ^ 2 / S_tot) :=
        mul_le_mul_of_nonneg_left hopt (sq_nonneg Λ)
    _ = (1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / S_tot := by ring

/-- Section IV.B shift-rule overlap variance bound (`main.tex:417–423`):
with 16 independent bounded projector-expectation estimators (`|D_{ℓm}| ≤ 1`, variance
`≤ 1 / S_{ℓm}`), `Var[(1/2) ∑_{ℓ,m} y_ℓ y_m D_{ℓm}] ≤ ∑_{ℓ,m} y_ℓ² y_m² / S_{ℓm}`. -/
theorem overlap_shift_variance_bound {Ω : Fin 4 × Fin 4 → Type*}
    [∀ p, MeasurableSpace (Ω p)] (μ : ∀ p, Measure (Ω p)) [∀ p, IsProbabilityMeasure (μ p)]
    {D_est : ∀ p, Ω p → ℝ} (hDmem : ∀ p, MemLp (D_est p) 2 (μ p))
    (S : Fin 4 × Fin 4 → ℝ) (hS : ∀ p, 0 < S p)
    (hvar : ∀ p, Var[D_est p; μ p] ≤ 1 / S p) :
    Var[fun ω : ∀ p, Ω p ↦
          ∑ p : Fin 4 × Fin 4, (1 / 2 : ℝ) * (shiftWeight p.1 * shiftWeight p.2) * D_est p (ω p);
        Measure.pi μ] ≤
      ∑ p : Fin 4 × Fin 4, shiftWeight p.1 ^ 2 * shiftWeight p.2 ^ 2 / S p := by
  rw [variance_weighted_sum_pi μ (fun p ↦ (1 / 2 : ℝ) * (shiftWeight p.1 * shiftWeight p.2)) hDmem]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 : Var[D_est p; μ p] ≤ 1 / S p := hvar p
  have hpos : 0 ≤ shiftWeight p.1 ^ 2 * shiftWeight p.2 ^ 2 / S p := by
    have := hS p; positivity
  calc ((1 / 2 : ℝ) * (shiftWeight p.1 * shiftWeight p.2)) ^ 2 * Var[D_est p; μ p]
      ≤ ((1 / 2 : ℝ) * (shiftWeight p.1 * shiftWeight p.2)) ^ 2 * (1 / S p) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (1 / 4 : ℝ) * (shiftWeight p.1 ^ 2 * shiftWeight p.2 ^ 2 / S p) := by ring
    _ ≤ shiftWeight p.1 ^ 2 * shiftWeight p.2 ^ 2 / S p := by linarith

/-- Optimal shot-allocation bound for Section IV.B shift-rule overlap (`main.tex:421`):
`∑_{ℓ,m} y_ℓ² y_m² / S_{ℓm} ≤ ‖y‖₁⁴ / S_tot = (1 + √2)⁴ / S_tot`. -/
theorem overlap_shift_optimal_variance_bound {S_tot : ℝ} (hStot : 0 < S_tot)
    (S : Fin 4 × Fin 4 → ℝ) (hS : ∀ p, 0 < S p)
    (halloc : ∀ p : Fin 4 × Fin 4,
      |shiftWeight p.1 * shiftWeight p.2| * S_tot ≤ S p * (1 + Real.sqrt 2) ^ 2) :
    ∑ p : Fin 4 × Fin 4, shiftWeight p.1 ^ 2 * shiftWeight p.2 ^ 2 / S p ≤
      (1 + Real.sqrt 2) ^ 4 / S_tot := by
  have hsum_w : ∑ p : Fin 4 × Fin 4, |shiftWeight p.1 * shiftWeight p.2| =
      (1 + Real.sqrt 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [abs_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_abs_shiftWeight, sq]
  have hopt := lagrange_shot_allocation_upper
    (fun p : Fin 4 × Fin 4 ↦ shiftWeight p.1 * shiftWeight p.2)
    S hS hStot fun p ↦ by rw [hsum_w]; exact halloc p
  rw [hsum_w] at hopt
  have hlhs : ∑ p : Fin 4 × Fin 4, shiftWeight p.1 ^ 2 * shiftWeight p.2 ^ 2 / S p =
      ∑ p : Fin 4 × Fin 4, (shiftWeight p.1 * shiftWeight p.2) ^ 2 / S p :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hlhs]
  calc ∑ p : Fin 4 × Fin 4, (shiftWeight p.1 * shiftWeight p.2) ^ 2 / S p
      ≤ ((1 + Real.sqrt 2) ^ 2) ^ 2 / S_tot := hopt
    _ = (1 + Real.sqrt 2) ^ 4 / S_tot := by ring

/-- Section IV.B channel-based overlap variance bound (`main.tex:467–472`):
for `‖b^g‖₁ = ‖b^h‖₁ = 1` and `‖L‖₁ = 3`, independent unit-bounded Pauli channel estimators satisfy
`Var[Re] + Var[Im] ≤ ∑_{ℓ,m,d} |b^g_ℓ|² |b^h_m|² ‖L_d‖² / S_{ℓmd} ≤ 9 / S_tot`. -/
theorem overlap_channel_variance_bound {k₁ k₂ : ℕ} (bg : Fin k₁ → ℝ) (bh : Fin k₂ → ℝ)
    (hbg : ∑ ℓ, |bg ℓ| = 1) (hbh : ∑ m, |bh m| = 1)
    {Ω : Fin k₁ × Fin k₂ × Fin 4 → Type*} [∀ idx, MeasurableSpace (Ω idx)]
    (μ : ∀ idx, Measure (Ω idx)) [∀ idx, IsProbabilityMeasure (μ idx)]
    {X : ∀ idx, Ω idx → ℝ} (hXmem : ∀ idx, MemLp (X idx) 2 (μ idx))
    (S : Fin k₁ × Fin k₂ × Fin 4 → ℝ) (hS : ∀ idx, 0 < S idx)
    (hvar : ∀ idx, Var[X idx; μ idx] ≤ 1 / S idx) {S_tot : ℝ} (hStot : 0 < S_tot)
    (halloc : ∀ idx : Fin k₁ × Fin k₂ × Fin 4,
      ‖(bg idx.1 : ℂ) * (bh idx.2.1 : ℂ) * leftMulCoeff idx.2.2‖ * S_tot ≤ S idx * 3) :
    let c : Fin k₁ × Fin k₂ × Fin 4 → ℂ :=
      fun idx ↦ (bg idx.1 : ℂ) * (bh idx.2.1 : ℂ) * leftMulCoeff idx.2.2
    Var[fun ω : ∀ idx, Ω idx ↦ ∑ idx, (c idx).re * X idx (ω idx); Measure.pi μ] +
      Var[fun ω : ∀ idx, Ω idx ↦ ∑ idx, (c idx).im * X idx (ω idx); Measure.pi μ] ≤
      9 / S_tot := by
  intro c
  rw [complex_variance_weighted_sum_pi μ c hXmem]
  have hsum_c : ∑ idx : Fin k₁ × Fin k₂ × Fin 4, |‖c idx‖| = 3 := by
    calc ∑ idx : Fin k₁ × Fin k₂ × Fin 4, |‖c idx‖|
        = (∑ ℓ : Fin k₁, |bg ℓ|) *
            (∑ q : Fin k₂ × Fin 4, |bh q.1| * ‖leftMulCoeff q.2‖) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [abs_of_nonneg (norm_nonneg _)]
          simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      _ = (∑ ℓ : Fin k₁, |bg ℓ|) * ((∑ m : Fin k₂, |bh m|) * (∑ d : Fin 4, ‖leftMulCoeff d‖)) := by
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
      _ = 3 := by rw [hbg, hbh, sum_norm_leftMulCoeff]; norm_num
  have h1 : ∑ idx, ‖c idx‖ ^ 2 * Var[X idx; μ idx] ≤ ∑ idx, ‖c idx‖ ^ 2 / S idx := by
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    calc ‖c idx‖ ^ 2 * Var[X idx; μ idx] ≤ ‖c idx‖ ^ 2 * (1 / S idx) :=
          mul_le_mul_of_nonneg_left (hvar idx) (sq_nonneg _)
      _ = ‖c idx‖ ^ 2 / S idx := by ring
  have hopt := lagrange_shot_allocation_upper (fun idx ↦ ‖c idx‖) S hS hStot fun idx ↦ by
    rw [hsum_c, abs_of_nonneg (norm_nonneg _)]
    exact halloc idx
  rw [hsum_c] at hopt
  calc ∑ idx, ‖c idx‖ ^ 2 * Var[X idx; μ idx]
      ≤ ∑ idx, ‖c idx‖ ^ 2 / S idx := h1
    _ ≤ (3 : ℝ) ^ 2 / S_tot := hopt
    _ = 9 / S_tot := by norm_num

/-- Section IV.C channel-based Hamiltonian matrix-element variance bound (`main.tex:524–532`):
for `‖b^g‖₁ = ‖b^h‖₁ = 1`, `‖L‖₁ = 3`, `‖R‖₁ = 3`, and independent Hamiltonian estimators with
variance `≤ Λ² / S_{ℓmdf}`,
`Var[Re] + Var[Im] ≤ ∑ |b^g_ℓ|² |b^h_m|² ‖L_d‖² ‖R_f‖² Λ² / S_{ℓmdf} ≤ 81 Λ² / S_tot`. -/
theorem hamiltonian_channel_variance_bound {k₁ k₂ : ℕ} (bg : Fin k₁ → ℝ) (bh : Fin k₂ → ℝ)
    (hbg : ∑ ℓ, |bg ℓ| = 1) (hbh : ∑ m, |bh m| = 1)
    {Ω : (Fin k₁ × Fin k₂) × (Fin 4 × Fin 4) → Type*} [∀ idx, MeasurableSpace (Ω idx)]
    (μ : ∀ idx, Measure (Ω idx)) [∀ idx, IsProbabilityMeasure (μ idx)]
    {X : ∀ idx, Ω idx → ℝ} (hXmem : ∀ idx, MemLp (X idx) 2 (μ idx))
    (Λ : ℝ)
    (S : (Fin k₁ × Fin k₂) × (Fin 4 × Fin 4) → ℝ) (hS : ∀ idx, 0 < S idx)
    (hvar : ∀ idx, Var[X idx; μ idx] ≤ Λ ^ 2 / S idx) {S_tot : ℝ} (hStot : 0 < S_tot)
    (halloc : ∀ idx : (Fin k₁ × Fin k₂) × (Fin 4 × Fin 4),
      ‖(bg idx.1.1 : ℂ) * (bh idx.1.2 : ℂ) * leftMulCoeff idx.2.1 * rightMulCoeff idx.2.2‖ *
        S_tot ≤ S idx * 9) :
    let c : (Fin k₁ × Fin k₂) × (Fin 4 × Fin 4) → ℂ := fun idx ↦
      (bg idx.1.1 : ℂ) * (bh idx.1.2 : ℂ) * leftMulCoeff idx.2.1 * rightMulCoeff idx.2.2
    Var[fun ω : ∀ idx, Ω idx ↦ ∑ idx, (c idx).re * X idx (ω idx); Measure.pi μ] +
      Var[fun ω : ∀ idx, Ω idx ↦ ∑ idx, (c idx).im * X idx (ω idx); Measure.pi μ] ≤
      81 * Λ ^ 2 / S_tot := by
  intro c
  rw [complex_variance_weighted_sum_pi μ c hXmem]
  have hsum_c : ∑ idx : (Fin k₁ × Fin k₂) × (Fin 4 × Fin 4), |‖c idx‖| = 9 := by
    calc ∑ idx : (Fin k₁ × Fin k₂) × (Fin 4 × Fin 4), |‖c idx‖|
        = (∑ p : Fin k₁ × Fin k₂, |bg p.1| * |bh p.2|) *
            (∑ q : Fin 4 × Fin 4, ‖leftMulCoeff q.1‖ * ‖rightMulCoeff q.2‖) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [abs_of_nonneg (norm_nonneg _)]
          simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      _ = ((∑ ℓ, |bg ℓ|) * (∑ m, |bh m|)) *
            ((∑ d, ‖leftMulCoeff d‖) * (∑ f, ‖rightMulCoeff f‖)) := by
          congr 1 <;>
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]
      _ = 9 := by rw [hbg, hbh, sum_norm_leftMulCoeff, sum_norm_rightMulCoeff]; norm_num
  have h1 : ∑ idx, ‖c idx‖ ^ 2 * Var[X idx; μ idx] ≤
      Λ ^ 2 * ∑ idx, ‖c idx‖ ^ 2 / S idx := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    calc ‖c idx‖ ^ 2 * Var[X idx; μ idx]
        ≤ ‖c idx‖ ^ 2 * (Λ ^ 2 / S idx) := mul_le_mul_of_nonneg_left (hvar idx) (sq_nonneg _)
      _ = Λ ^ 2 * (‖c idx‖ ^ 2 / S idx) := by ring
  have hopt := lagrange_shot_allocation_upper (fun idx ↦ ‖c idx‖) S hS hStot fun idx ↦ by
    rw [hsum_c, abs_of_nonneg (norm_nonneg _)]
    exact halloc idx
  rw [hsum_c] at hopt
  calc ∑ idx, ‖c idx‖ ^ 2 * Var[X idx; μ idx]
      ≤ Λ ^ 2 * ∑ idx, ‖c idx‖ ^ 2 / S idx := h1
    _ ≤ Λ ^ 2 * ((9 : ℝ) ^ 2 / S_tot) := mul_le_mul_of_nonneg_left hopt (sq_nonneg Λ)
    _ = 81 * Λ ^ 2 / S_tot := by ring

/-- Section IV.D Jacobian variance propagation (`main.tex:557–565`):
for independent circuit-angle gradient estimators `G_g` with `Var[G_g] ≤ ‖y‖₁² Λ² / S`,
the transformed parameter-gradient estimator `∑_g (∂α_g/∂θ_i) G_g` satisfies
`Var[∂E/∂θ_i] ≤ ‖∂α/∂θ_i‖₂² ‖y‖₁² Λ² / S`. -/
theorem jacobian_gradient_variance_bound {G p : ℕ} (J : Matrix (Fin G) (Fin p) ℝ)
    {Ω : Fin G → Type*} [∀ g, MeasurableSpace (Ω g)] (μ : ∀ g, Measure (Ω g))
    [∀ g, IsProbabilityMeasure (μ g)] {G_est : ∀ g, Ω g → ℝ}
    (hGmem : ∀ g, MemLp (G_est g) 2 (μ g)) {Λ S : ℝ}
    (hvar : ∀ g, Var[G_est g; μ g] ≤ (1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / S) (i : Fin p) :
    Var[fun ω : ∀ g, Ω g ↦ ∑ g : Fin G, J g i * G_est g (ω g); Measure.pi μ] ≤
      (∑ g : Fin G, J g i ^ 2) * ((1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / S) := by
  rw [variance_weighted_sum_pi μ (fun g ↦ J g i) hGmem, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hvar g) (sq_nonneg _)

/-- Section IV.D shot budget for transformed parameters (`main.tex:569–571`):
if `S ≥ max_i ‖∂α/∂θ_i‖₂² ‖y‖₁² Λ² / ε²`, then every component satisfies `Var[∂E/∂θ_i] ≤ ε²`. -/
theorem jacobian_gradient_shot_budget {G p : ℕ} (J : Matrix (Fin G) (Fin p) ℝ)
    {Ω : Fin G → Type*} [∀ g, MeasurableSpace (Ω g)] (μ : ∀ g, Measure (Ω g))
    [∀ g, IsProbabilityMeasure (μ g)] {G_est : ∀ g, Ω g → ℝ}
    (hGmem : ∀ g, MemLp (G_est g) 2 (μ g)) {Λ S ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hvar : ∀ g, Var[G_est g; μ g] ≤ (1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / S)
    (hbudget : ∀ i : Fin p,
      (∑ g : Fin G, J g i ^ 2) * ((1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / ε ^ 2) ≤ S) :
    ∀ i : Fin p,
      Var[fun ω : ∀ g, Ω g ↦ ∑ g : Fin G, J g i * G_est g (ω g); Measure.pi μ] ≤ ε ^ 2 := by
  intro i
  have h1 := jacobian_gradient_variance_bound J μ hGmem hvar i
  have h2 : (∑ g : Fin G, J g i ^ 2) * ((1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / S) ≤ ε ^ 2 := by
    have hb := hbudget i
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hmul : (∑ g : Fin G, J g i ^ 2) * ((1 + Real.sqrt 2) ^ 2 * Λ ^ 2) ≤ S * ε ^ 2 := by
      have hdiv : (∑ g : Fin G, J g i ^ 2) * ((1 + Real.sqrt 2) ^ 2 * Λ ^ 2) / ε ^ 2 ≤ S := by
        simpa [mul_div_assoc] using hb
      exact (div_le_iff₀ hε2).mp hdiv
    rw [← mul_div_assoc, div_le_iff₀ hS]
    linarith
  exact h1.trans h2

end EstimatorVariances

section ComplexityScaling

/-- Energy gradient circuit count `4 N_g (1 + N_γ)` (`main.tex:395`). -/
def gradCircuitCount (Ng Nγ : ℕ) : ℕ :=
  4 * Ng * (1 + Nγ)

/-- Energy gradient shot count `N_g ‖y‖₁² Λ² ε⁻²` (`main.tex:397`). -/
noncomputable def gradShotCount (Ng : ℕ) (Λ ε : ℝ) : ℝ :=
  (Ng : ℝ) * (1 + Real.sqrt 2) ^ 2 * Λ ^ 2 / ε ^ 2

/-- Shift-rule overlap circuit count `16 N_g (N_g + 1) / 2` (`main.tex:429`). -/
def overlapShiftCircuitCount (Ng : ℕ) : ℕ :=
  16 * (Ng * (Ng + 1) / 2)

/-- Shift-rule overlap shot count `(N_g (N_g + 1) / 2) ‖y‖₁⁴ ε⁻²` (`main.tex:431`). -/
noncomputable def overlapShiftShotCount (Ng : ℕ) (ε : ℝ) : ℝ :=
  ((Ng * (Ng + 1) : ℕ) : ℝ) / 2 * (1 + Real.sqrt 2) ^ 4 / ε ^ 2

/-- Channel-based overlap circuit count `4 N_g + 16 N_g + 64 N_g (N_g - 1) / 2` (`main.tex:477`). -/
def overlapChannelCircuitCount (Ng : ℕ) : ℕ :=
  4 * Ng + 16 * Ng + (Ng * (Ng - 1) / 2) * 64

/-- Channel-based overlap shot count `(2 N_g + 9 N_g (N_g - 1) / 2) ε⁻²` (`main.tex:479`). -/
noncomputable def overlapChannelShotCount (Ng : ℕ) (ε : ℝ) : ℝ :=
  (2 * (Ng : ℝ) + ((Ng * (Ng - 1) : ℕ) : ℝ) / 2 * 9) / ε ^ 2

/-- Channel-based Hamiltonian circuit count `256 (1 + N_γ) N_g (N_g + 1) / 2` (`main.tex:538`). -/
def hamChannelCircuitCount (Ng Nγ : ℕ) : ℕ :=
  256 * (1 + Nγ) * (Ng * (Ng + 1) / 2)

/-- Channel-based Hamiltonian shot count `(N_g (N_g + 1) / 2) (81 Λ² / ε²)` (`main.tex:540`). -/
noncomputable def hamChannelShotCount (Ng : ℕ) (Λ ε : ℝ) : ℝ :=
  ((Ng * (Ng + 1) : ℕ) : ℝ) / 2 * (81 * Λ ^ 2 / ε ^ 2)

/-- Structural LUCJ gate-count bound (`main.tex:232`): when `|S| ≤ N`, `|S'| ≤ C' * N`, `1 ≤ L`,
`1 ≤ N`, the elementary gate count satisfies `N_g ≤ (5 + 2 * C') L N²`. -/
theorem lucjGateCount_le {L N cardS cardS' C' : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hS : cardS ≤ N) (hS' : cardS' ≤ C' * N) :
    (lucjGateCount L N cardS cardS' : ℝ) ≤ (5 + 2 * (C' : ℝ)) * (L : ℝ) * (N : ℝ) ^ 2 := by
  have hnat : lucjGateCount L N cardS cardS' ≤ (5 + 2 * C') * L * N ^ 2 := by
    rw [lucjGateCount_eq]
    have hL1 : L + 1 ≤ 2 * L := by omega
    have hN2 : N ≤ N ^ 2 := by nlinarith
    have h1 : (L + 1) * (2 * N ^ 2) ≤ (2 * L) * (2 * N ^ 2) := Nat.mul_le_mul_right _ hL1
    have h2 : L * (cardS + 2 * cardS') ≤ L * ((1 + 2 * C') * N) :=
      Nat.mul_le_mul_left L (by nlinarith)
    have h3 : L * ((1 + 2 * C') * N) ≤ L * ((1 + 2 * C') * N ^ 2) :=
      Nat.mul_le_mul_left L (Nat.mul_le_mul_left _ hN2)
    nlinarith
  exact_mod_cast hnat

/-- Parameter tuple for Tables I & II asymptotic scaling (`main.tex:598–633`), storing
`(L, N, cardS, cardS', Nγ, Λ, ε)` together with the paper's structural regime bounds
`1 ≤ L`, `1 ≤ N`, `|S| ≤ N`, `|S'| ≤ C' * N`, `N_γ ≤ C_γ * N`, `0 ≤ Λ`, `0 < ε`. -/
structure ScalingInstance (C' Cγ : ℕ) where
  /-- Number of LUCJ layers `L ≥ 1`. -/
  L : ℕ
  /-- Number of spatial orbitals `N ≥ 1`. -/
  N : ℕ
  /-- Number of opposite-spin (on-site) density-density pairs `|S| ≤ N`. -/
  cardS : ℕ
  /-- Number of same-spin density-density pairs `|S'| ≤ C' * N`. -/
  cardS' : ℕ
  /-- Number of low-rank Cholesky vectors `N_γ ≤ C_γ * N`. -/
  Nγ : ℕ
  /-- Hamiltonian measurement 1-norm `Λ ≥ 0`. -/
  Λ : ℝ
  /-- Target statistical precision `ε > 0`. -/
  ε : ℝ
  /-- At least one LUCJ layer. -/
  hL : 1 ≤ L
  /-- At least one spatial orbital. -/
  hN : 1 ≤ N
  /-- Sparsity of opposite-spin on-site Jastrow pairs (`S ⊆ Fin N`). -/
  hS : cardS ≤ N
  /-- Linear sparsity `|S'| = O(N)` (`|S'| ≤ C' * N`, `main.tex:184`) of same-spin Jastrow pairs. -/
  hS' : cardS' ≤ C' * N
  /-- Linear Cholesky rank `N_γ = O(N)` (`main.tex:337`). -/
  hNγ : Nγ ≤ Cγ * N
  /-- Nonnegativity of `Λ`. -/
  hΛ : 0 ≤ Λ
  /-- Positivity of `ε`. -/
  hε : 0 < ε

/-- Helper bound on `Ng * (Ng + 1) / 2` in terms of `L² N⁴`. -/
private lemma half_ng_succ_le {C' Cγ : ℕ} (x : ScalingInstance C' Cγ) :
    let Ng := lucjGateCount x.L x.N x.cardS x.cardS'
    ((Ng * (Ng + 1) : ℕ) : ℝ) / 2 ≤ (5 + 2 * (C' : ℝ)) ^ 2 * (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 := by
  intro Ng
  have hNg : (Ng : ℝ) ≤ (5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2 :=
    lucjGateCount_le x.hL x.hN x.hS x.hS'
  have hNg1 : (1 : ℝ) ≤ (Ng : ℝ) := by
    have hL1 : 1 ≤ x.L := x.hL
    have hN1 : 1 ≤ x.N := x.hN
    have hpos : 1 ≤ Ng := by
      dsimp only [Ng]
      rw [lucjGateCount_eq]
      have : 1 ≤ x.N ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast hpos
  have hNg_nn : (0 : ℝ) ≤ (Ng : ℝ) := by linarith
  have hprod : (Ng : ℝ) * ((Ng : ℝ) + 1) ≤ 2 * (Ng : ℝ) ^ 2 := by nlinarith
  have hsq : (Ng : ℝ) ^ 2 ≤ ((5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hNg_nn hNg 2
  push_cast
  nlinarith

/-- Table I (`main.tex:395, 604`): gradient circuits scale as `O(L N³)` uniformly over all
`ScalingInstance C' Cγ`. -/
theorem gradCircuitCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      (gradCircuitCount (lucjGateCount x.L x.N x.cardS x.cardS') x.Nγ : ℝ)) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) * (x.N : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (5 + 2 * (C' : ℝ)) * ((Cγ : ℝ) + 1), Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hNg : (lucjGateCount x.L x.N x.cardS x.cardS' : ℝ) ≤
      (5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2 :=
    lucjGateCount_le x.hL x.hN x.hS x.hS'
  have hN1 : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast x.hN
  have hNγ : (1 : ℝ) + (x.Nγ : ℝ) ≤ ((Cγ : ℝ) + 1) * (x.N : ℝ) := by
    have h1 : (x.Nγ : ℝ) ≤ (Cγ : ℝ) * (x.N : ℝ) := by exact_mod_cast x.hNγ
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hval : (gradCircuitCount (lucjGateCount x.L x.N x.cardS x.cardS') x.Nγ : ℝ) =
      4 * (lucjGateCount x.L x.N x.cardS x.cardS' : ℝ) * (1 + (x.Nγ : ℝ)) := by
    simp [gradCircuitCount]
  rw [hval]
  have h1 : (lucjGateCount x.L x.N x.cardS x.cardS' : ℝ) * (1 + (x.Nγ : ℝ)) ≤
      ((5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2) * (((Cγ : ℝ) + 1) * (x.N : ℝ)) :=
    mul_le_mul hNg hNγ (by positivity) (by positivity)
  nlinarith

/-- Table II (`main.tex:397, 622`): gradient shots scale as `O(L N² Λ² ε⁻²)`. -/
theorem gradShotCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      gradShotCount (lucjGateCount x.L x.N x.cardS x.cardS') x.Λ x.ε) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) * (x.N : ℝ) ^ 2 * x.Λ ^ 2 / x.ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(5 + 2 * (C' : ℝ)) * (1 + Real.sqrt 2) ^ 2, Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hNg : (lucjGateCount x.L x.N x.cardS x.cardS' : ℝ) ≤
      (5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2 :=
    lucjGateCount_le x.hL x.hN x.hS x.hS'
  have hε : 0 < x.ε := x.hε
  rw [Real.norm_of_nonneg (by unfold gradShotCount; positivity),
    Real.norm_of_nonneg (by positivity)]
  unfold gradShotCount
  have hfac : 0 ≤ (1 + Real.sqrt 2) ^ 2 * x.Λ ^ 2 / x.ε ^ 2 := by positivity
  calc (lucjGateCount x.L x.N x.cardS x.cardS' : ℝ) * (1 + Real.sqrt 2) ^ 2 * x.Λ ^ 2 / x.ε ^ 2
      = (lucjGateCount x.L x.N x.cardS x.cardS' : ℝ) *
          ((1 + Real.sqrt 2) ^ 2 * x.Λ ^ 2 / x.ε ^ 2) := by ring
    _ ≤ ((5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2) *
          ((1 + Real.sqrt 2) ^ 2 * x.Λ ^ 2 / x.ε ^ 2) :=
        mul_le_mul_of_nonneg_right hNg hfac
    _ = (5 + 2 * (C' : ℝ)) * (1 + Real.sqrt 2) ^ 2 *
          ((x.L : ℝ) * (x.N : ℝ) ^ 2 * x.Λ ^ 2 / x.ε ^ 2) := by ring

/-- Table I (`main.tex:429, 605`): shift-rule overlap circuits scale as `O(L² N⁴)`. -/
theorem overlapShiftCircuitCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      (overlapShiftCircuitCount (lucjGateCount x.L x.N x.cardS x.cardS') : ℝ)) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16 * (5 + 2 * (C' : ℝ)) ^ 2, Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hhalf := half_ng_succ_le x
  have hdiv : (((lucjGateCount x.L x.N x.cardS x.cardS' *
      (lucjGateCount x.L x.N x.cardS x.cardS' + 1) / 2 : ℕ) : ℝ)) ≤
      ((lucjGateCount x.L x.N x.cardS x.cardS' *
        (lucjGateCount x.L x.N x.cardS x.cardS' + 1) : ℕ) : ℝ) / 2 := by
    exact_mod_cast Nat.cast_div_le (α := ℝ) (m := lucjGateCount x.L x.N x.cardS x.cardS' *
      (lucjGateCount x.L x.N x.cardS x.cardS' + 1)) (n := 2)
  have hval : (overlapShiftCircuitCount (lucjGateCount x.L x.N x.cardS x.cardS') : ℝ) =
      16 * ((lucjGateCount x.L x.N x.cardS x.cardS' *
        (lucjGateCount x.L x.N x.cardS x.cardS' + 1) / 2 : ℕ) : ℝ) := by
    simp [overlapShiftCircuitCount]
  rw [hval]
  nlinarith

/-- Table II (`main.tex:431, 623`): shift-rule overlap shots scale as `O(L² N⁴ ε⁻²)`. -/
theorem overlapShiftShotCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      overlapShiftShotCount (lucjGateCount x.L x.N x.cardS x.cardS') x.ε) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 / x.ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(5 + 2 * (C' : ℝ)) ^ 2 * (1 + Real.sqrt 2) ^ 4, Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hε : 0 < x.ε := x.hε
  rw [Real.norm_of_nonneg (by unfold overlapShiftShotCount; positivity),
    Real.norm_of_nonneg (by positivity)]
  have hhalf := half_ng_succ_le x
  unfold overlapShiftShotCount
  have hfac : 0 ≤ (1 + Real.sqrt 2) ^ 4 / x.ε ^ 2 := by positivity
  calc ((lucjGateCount x.L x.N x.cardS x.cardS' *
        (lucjGateCount x.L x.N x.cardS x.cardS' + 1) : ℕ) : ℝ) / 2 *
        (1 + Real.sqrt 2) ^ 4 / x.ε ^ 2
      = ((lucjGateCount x.L x.N x.cardS x.cardS' *
          (lucjGateCount x.L x.N x.cardS x.cardS' + 1) : ℕ) : ℝ) / 2 *
          ((1 + Real.sqrt 2) ^ 4 / x.ε ^ 2) := by ring
    _ ≤ ((5 + 2 * (C' : ℝ)) ^ 2 * (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) *
          ((1 + Real.sqrt 2) ^ 4 / x.ε ^ 2) :=
        mul_le_mul_of_nonneg_right hhalf hfac
    _ = (5 + 2 * (C' : ℝ)) ^ 2 * (1 + Real.sqrt 2) ^ 4 *
          ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 / x.ε ^ 2) := by ring

/-- Table I (`main.tex:477, 605`): channel-based overlap circuits scale as `O(L² N⁴)`. -/
theorem overlapChannelCircuitCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      (overlapChannelCircuitCount (lucjGateCount x.L x.N x.cardS x.cardS') : ℝ)) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20 * (5 + 2 * (C' : ℝ)) + 64 * (5 + 2 * (C' : ℝ)) ^ 2,
    Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  set Ng := lucjGateCount x.L x.N x.cardS x.cardS'
  have hNg : (Ng : ℝ) ≤ (5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2 :=
    lucjGateCount_le x.hL x.hN x.hS x.hS'
  have hL1 : (1 : ℝ) ≤ (x.L : ℝ) := by exact_mod_cast x.hL
  have hN1 : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast x.hN
  have hLN : (x.L : ℝ) * (x.N : ℝ) ^ 2 ≤ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (x.L : ℝ) * (x.N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpred : ((Ng * (Ng - 1) / 2 : ℕ) : ℝ) ≤ ((Ng * (Ng + 1) : ℕ) : ℝ) / 2 := by
    have h1 : ((Ng * (Ng - 1) / 2 : ℕ) : ℝ) ≤ ((Ng * (Ng - 1) : ℕ) : ℝ) / 2 :=
      Nat.cast_div_le
    have h2 : Ng * (Ng - 1) ≤ Ng * (Ng + 1) := Nat.mul_le_mul_left Ng (by omega)
    have h2' : ((Ng * (Ng - 1) : ℕ) : ℝ) ≤ ((Ng * (Ng + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hhalf := half_ng_succ_le x
  have hval : (overlapChannelCircuitCount Ng : ℝ) =
      4 * (Ng : ℝ) + 16 * (Ng : ℝ) + ((Ng * (Ng - 1) / 2 : ℕ) : ℝ) * 64 := by
    simp [overlapChannelCircuitCount]
  rw [hval]
  have hNg' : (Ng : ℝ) ≤ (5 + 2 * (C' : ℝ)) * ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) :=
    hNg.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hLN (by positivity))
  nlinarith

/-- Table II (`main.tex:479, 623`): channel-based overlap shots scale as `O(L² N⁴ ε⁻²)`. -/
theorem overlapChannelShotCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      overlapChannelShotCount (lucjGateCount x.L x.N x.cardS x.cardS') x.ε) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 / x.ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (5 + 2 * (C' : ℝ)) + 9 * (5 + 2 * (C' : ℝ)) ^ 2,
    Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hε : 0 < x.ε := x.hε
  rw [Real.norm_of_nonneg (by unfold overlapChannelShotCount; positivity),
    Real.norm_of_nonneg (by positivity)]
  set Ng := lucjGateCount x.L x.N x.cardS x.cardS'
  have hNg : (Ng : ℝ) ≤ (5 + 2 * (C' : ℝ)) * (x.L : ℝ) * (x.N : ℝ) ^ 2 :=
    lucjGateCount_le x.hL x.hN x.hS x.hS'
  have hL1 : (1 : ℝ) ≤ (x.L : ℝ) := by exact_mod_cast x.hL
  have hN1 : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast x.hN
  have hLN : (x.L : ℝ) * (x.N : ℝ) ^ 2 ≤ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (x.L : ℝ) * (x.N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpred : ((Ng * (Ng - 1) : ℕ) : ℝ) ≤ ((Ng * (Ng + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left Ng (by omega : Ng - 1 ≤ Ng + 1)
  have hhalf := half_ng_succ_le x
  unfold overlapChannelShotCount
  have hNg' : (Ng : ℝ) ≤ (5 + 2 * (C' : ℝ)) * ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) :=
    hNg.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hLN (by positivity))
  have hnum : 2 * (Ng : ℝ) + ((Ng * (Ng - 1) : ℕ) : ℝ) / 2 * 9 ≤
      (2 * (5 + 2 * (C' : ℝ)) + 9 * (5 + 2 * (C' : ℝ)) ^ 2) *
        ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) := by
    nlinarith
  calc (2 * (Ng : ℝ) + ((Ng * (Ng - 1) : ℕ) : ℝ) / 2 * 9) / x.ε ^ 2
      ≤ ((2 * (5 + 2 * (C' : ℝ)) + 9 * (5 + 2 * (C' : ℝ)) ^ 2) *
          ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4)) / x.ε ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (2 * (5 + 2 * (C' : ℝ)) + 9 * (5 + 2 * (C' : ℝ)) ^ 2) *
          ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 / x.ε ^ 2) := by ring

/-- Table I (`main.tex:538, 606`): channel-based Hamiltonian circuits scale as `O(L² N⁵)`. -/
theorem hamChannelCircuitCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      (hamChannelCircuitCount (lucjGateCount x.L x.N x.cardS x.cardS') x.Nγ : ℝ)) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨256 * ((Cγ : ℝ) + 1) * (5 + 2 * (C' : ℝ)) ^ 2, Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  set Ng := lucjGateCount x.L x.N x.cardS x.cardS'
  have hN1 : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast x.hN
  have hNγ : (1 : ℝ) + (x.Nγ : ℝ) ≤ ((Cγ : ℝ) + 1) * (x.N : ℝ) := by
    have h1 : (x.Nγ : ℝ) ≤ (Cγ : ℝ) * (x.N : ℝ) := by exact_mod_cast x.hNγ
    nlinarith
  have hdiv : ((Ng * (Ng + 1) / 2 : ℕ) : ℝ) ≤ ((Ng * (Ng + 1) : ℕ) : ℝ) / 2 :=
    Nat.cast_div_le
  have hhalf := half_ng_succ_le x
  have hval : (hamChannelCircuitCount Ng x.Nγ : ℝ) =
      256 * (1 + (x.Nγ : ℝ)) * ((Ng * (Ng + 1) / 2 : ℕ) : ℝ) := by
    simp [hamChannelCircuitCount]
  rw [hval]
  have hprod : (1 + (x.Nγ : ℝ)) * ((Ng * (Ng + 1) / 2 : ℕ) : ℝ) ≤
      (((Cγ : ℝ) + 1) * (x.N : ℝ)) * ((5 + 2 * (C' : ℝ)) ^ 2 * (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) :=
    mul_le_mul hNγ (hdiv.trans hhalf) (Nat.cast_nonneg _) (by positivity)
  nlinarith

/-- Table II (`main.tex:540, 624`): channel-based Hamiltonian shots scale as
`O(L² N⁴ Λ² ε⁻²)`. -/
theorem hamChannelShotCount_isBigO (C' Cγ : ℕ) :
    (fun x : ScalingInstance C' Cγ ↦
      hamChannelShotCount (lucjGateCount x.L x.N x.cardS x.cardS') x.Λ x.ε) =O[⊤]
    (fun x : ScalingInstance C' Cγ ↦ (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 * x.Λ ^ 2 / x.ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(5 + 2 * (C' : ℝ)) ^ 2 * 81, Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hε : 0 < x.ε := x.hε
  rw [Real.norm_of_nonneg (by unfold hamChannelShotCount; positivity),
    Real.norm_of_nonneg (by positivity)]
  have hhalf := half_ng_succ_le x
  unfold hamChannelShotCount
  have hfac : 0 ≤ 81 * x.Λ ^ 2 / x.ε ^ 2 := by positivity
  calc ((lucjGateCount x.L x.N x.cardS x.cardS' *
        (lucjGateCount x.L x.N x.cardS x.cardS' + 1) : ℕ) : ℝ) / 2 *
        (81 * x.Λ ^ 2 / x.ε ^ 2)
      ≤ ((5 + 2 * (C' : ℝ)) ^ 2 * (x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4) *
          (81 * x.Λ ^ 2 / x.ε ^ 2) :=
        mul_le_mul_of_nonneg_right hhalf hfac
    _ = (5 + 2 * (C' : ℝ)) ^ 2 * 81 *
          ((x.L : ℝ) ^ 2 * (x.N : ℝ) ^ 4 * x.Λ ^ 2 / x.ε ^ 2) := by ring

end ComplexityScaling

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `VariationalOpt`:
a concrete 2-qubit Hermitian Hamiltonian `H = Z ⊗ I`, unit state `ψ = (|01⟩ + |10⟩)/√2`,
and 2-parameter tangent space with positive definite overlap matrix `S` and nonzero energy
gradient `g ≠ 0`, jointly satisfying `lm_genEig_iff_newton`, `sr_elimination`, and
`tikhonov_shift_posDef`. -/
theorem nonvacuity_variational_lm :
    ∃ (H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (ψ : EuclideanSpace ℂ (Fin 2 → Bool))
      (dψ : Fin 2 → EuclideanSpace ℂ (Fin 2 → Bool)),
      H.IsHermitian ∧ ‖ψ‖ = 1 ∧
      (overlapMatrix ψ dψ).PosDef ∧
      energyGradient H ψ dψ ≠ 0 := by
  let H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := twoQubitTensor pauliZ 1
  let s : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let ψ : EuclideanSpace ℂ (Fin 2 → Bool) := s • ket ![false, true] + s • ket ![true, false]
  let e1 : EuclideanSpace ℂ (Fin 2 → Bool) := s • ket ![false, true] - s • ket ![true, false]
  let e2 : EuclideanSpace ℂ (Fin 2 → Bool) := ket ![false, false]
  let dψ : Fin 2 → EuclideanSpace ℂ (Fin 2 → Bool) := ![e1, e2]
  have hs2 : ‖s‖ ^ 2 = 1 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
    rw [show s = ((Real.sqrt 2 / 2 : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hket_orth : ∀ x y : Fin 2 → Bool, x ≠ y → inner ℂ (ket x) (ket y) = 0 := fun x y hxy ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzx : z = x
    · subst hzx; simp [Cslib.Quantum.ket_apply, hxy]
    · simp [Cslib.Quantum.ket_apply, hzx]
  have hket_self : ∀ x : Fin 2 → Bool, inner ℂ (ket x) (ket x) = 1 := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]; simp
  have h01_ne_10 : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by decide
  have h01_ne_00 : (![false, true] : Fin 2 → Bool) ≠ ![false, false] := by decide
  have h10_ne_00 : (![true, false] : Fin 2 → Bool) ≠ ![false, false] := by decide
  have hs_mul : star s * s = (1 / 2 : ℂ) := by
    have : star s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [this, hs2]; push_cast; rfl
  have hψ_norm : ‖ψ‖ = 1 := by
    have hc : inner ℂ ψ ψ = 1 := by
      simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, hket_self, hket_orth _ _ h01_ne_10, hket_orth _ _ h01_ne_10.symm,
        mul_zero, mul_one, add_zero, zero_add]
      rw [mul_comm s, hs_mul]
      norm_num
    have h1 : (1 : ℂ) = (RCLike.ofReal (1 : ℝ)) ^ 2 := by simp
    rw [inner_self_eq_norm_sq_to_K, h1] at hc
    have hsq : ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by exact_mod_cast hc
    nlinarith [norm_nonneg ψ]
  have hH_herm : H.IsHermitian := by
    dsimp only [H]
    rw [Matrix.IsHermitian, twoQubitTensor_conjTranspose, Cslib.Quantum.pauliZ_isHermitian.eq,
      Matrix.conjTranspose_one]
  have hψ_e1 : inner ℂ ψ e1 = 0 := by
    simp only [ψ, e1, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, hket_self, hket_orth _ _ h01_ne_10, hket_orth _ _ h01_ne_10.symm]
    ring
  have hψ_e2 : inner ℂ ψ e2 = 0 := by
    simp only [ψ, e2, inner_add_left, inner_smul_left, starRingEnd_apply,
      hket_orth _ _ h01_ne_00, hket_orth _ _ h10_ne_00]
    ring
  have he1_e1 : inner ℂ e1 e1 = 1 := by
    simp only [e1, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, hket_self, hket_orth _ _ h01_ne_10, hket_orth _ _ h01_ne_10.symm,
      mul_zero, mul_one, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
    rw [mul_comm s, hs_mul]
    norm_num
  have hnorm_e1 : ‖e1‖ = 1 := by
    have hc := he1_e1
    have h1 : (1 : ℂ) = (RCLike.ofReal (1 : ℝ)) ^ 2 := by simp
    rw [inner_self_eq_norm_sq_to_K, h1] at hc
    have hsq : ‖e1‖ ^ 2 = (1 : ℝ) ^ 2 := by exact_mod_cast hc
    nlinarith [norm_nonneg e1]
  have hnorm_e2 : ‖e2‖ = 1 := Cslib.Quantum.norm_ket ![false, false]
  have he1_e2 : inner ℂ e1 e2 = 0 := by
    simp only [e1, e2, inner_sub_left, inner_smul_left, starRingEnd_apply,
      hket_orth _ _ h01_ne_00, hket_orth _ _ h10_ne_00]
    ring
  have he2_e1 : inner ℂ e2 e1 = 0 := by
    rw [← inner_conj_symm, he1_e2]; simp
  have hS_eq : overlapMatrix ψ dψ = 1 := by
    ext i j
    rw [overlapMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [dψ, hψ_e1, hψ_e2, hnorm_e1, hnorm_e2, he1_e2, he2_e1]
  have hH_ket : ∀ x : Fin 2 → Bool, H.toEuclideanLin (ket x) =
      (if x 0 then (-1 : ℂ) else 1) • ket x := fun x ↦ by
    ext y
    rw [toEuclideanLin_ofLp]
    simp only [H, twoQubitTensor_apply, Cslib.Quantum.pauliZ_apply, Matrix.one_apply,
      Cslib.Quantum.ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · subst hyx; simp
      · have h01 : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
          by_contra hc; push Not at hc
          exact hyx (funext fun i ↦ by fin_cases i <;> [exact hc.1; exact hc.2])
        rcases h01 with h0 | h1
        · simp [h0, hyx]
        · simp [h1, hyx]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHψ : H.toEuclideanLin ψ = e1 := by
    simp only [ψ, e1, map_add, map_smul, hH_ket]
    simp [sub_eq_add_neg]
  have hgrad0 : energyGradient H ψ dψ 0 = 2 := by
    rw [energyGradient_apply]
    have h1 : inner ℂ (dψ 0) (H.toEuclideanLin ψ) = 1 := by
      simpa [dψ, hHψ] using he1_e1
    have h2 : inner ℂ (dψ 0) ψ = 0 := by
      rw [← inner_conj_symm]; simpa [dψ] using congrArg (starRingEnd ℂ) hψ_e1
    rw [h1, h2]
    norm_num
  have hgrad_ne : energyGradient H ψ dψ ≠ 0 := by
    intro h0
    have := congrFun h0 0
    rw [hgrad0] at this
    norm_num at this
  exact ⟨H, ψ, dψ, hH_herm, hψ_norm, by rw [hS_eq]; exact Matrix.PosDef.one, hgrad_ne⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `LUCJ` (`N = 2` spatial orbitals,
`4` qubits, `L = 1` layer): nontrivial LUCJ unitary commuting with `totalNumberOp 2` and
`spinZOp 2`, together with commuting symmetry generators `spinParityOp 2` and `inversionOp 2`
yielding an idempotent Hermitian binary symmetry projector `binarySymmetryProj`. -/
theorem nonvacuity_lucj_symmetries :
    let N := 2
    let Au : Finset (Fin N) := {0}
    let P : Fin 2 → Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
      ![spinParityOp N false, inversionOp N Au]
    let κ₁ : Fin 2 → Fin N → Fin N → ℝ := fun _ p r ↦ if r < p then 1 else 0
    let κ₂ : Fin 2 → Fin N → Fin N → ℝ := fun _ _ _ ↦ 0
    let J₁ : Fin 1 → Fin N → ℝ := fun _ _ ↦ 1
    let J₂ : Fin 1 → Fin N × Fin N → ℝ := fun _ _ ↦ 1
    Commute (lucjUnitary 1 Finset.univ Finset.univ κ₁ κ₂ J₁ J₂) (totalNumberOp N) ∧
    Commute (lucjUnitary 1 Finset.univ Finset.univ κ₁ κ₂ J₁ J₂) (spinZOp N) ∧
    (binarySymmetryProj P ![true, true]).IsHermitian ∧
    binarySymmetryProj P ![true, true] * binarySymmetryProj P ![true, true] =
      binarySymmetryProj P ![true, true] := by
  intro N Au P κ₁ κ₂ J₁ J₂
  have hval := jw_symmetry_generators_valid N Au false false
  have hinv : ∀ k : Fin 2, P k * P k = 1 := fun k ↦ by
    fin_cases k
    · exact hval.2.1
    · exact hval.2.2.2.1
  have hH : ∀ k : Fin 2, (P k).IsHermitian := fun k ↦ by
    fin_cases k
    · exact hval.1
    · exact hval.2.2.1
  have hcomm : ∀ j k : Fin 2, Commute (P j) (P k) := fun j k ↦ by
    fin_cases j <;> fin_cases k
    · exact Commute.refl _
    · exact hval.2.2.2.2.2
    · exact hval.2.2.2.2.2.symm
    · exact Commute.refl _
  exact ⟨lucjUnitary_commute_totalNumber 1 Finset.univ Finset.univ κ₁ κ₂ J₁ J₂,
    lucjUnitary_commute_spinZ 1 Finset.univ Finset.univ κ₁ κ₂ J₁ J₂,
    binarySymmetryProj_isHermitian hH hcomm ![true, true],
    binarySymmetryProj_mul_self hinv hcomm ![true, true]⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `ShiftRules` and
`ChannelMatrixElements`: a concrete 2-qubit, 2-gate circuit (`gateXXYY` followed by `gateNN`) with
nonzero angles and unit reference state `|01⟩`, satisfying both the Hessian identity
`overlapMatrix_eq_half_hessian_overlapDist` and the channel expansion
`inner_circuitDeriv_eq_channel_sum`. -/
theorem nonvacuity_channel_and_shift :
    let B : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ![genXXYY, genNN]
    let α : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 3]
    let φ₀ : EuclideanSpace ℂ (Fin 2 → Bool) := ket ![false, true]
    (∀ g, (B g).IsHermitian) ∧ ‖φ₀‖ = 1 ∧
    overlapMatrix (circuitState B α φ₀) (circuitDerivState B α φ₀) 0 1 =
      (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        overlapDist (circuitState B · φ₀) α
          (s • Pi.single (0 : Fin 2) (1 : ℝ) + t • Pi.single (1 : Fin 2) (1 : ℝ))) 0) 0 := by
  intro B α φ₀
  have hB : ∀ g : Fin 2, (B g).IsHermitian := fun g ↦ by
    fin_cases g
    · exact genXXYY_isHermitian
    · exact genNN_isHermitian
  have hφ₀ : ‖φ₀‖ = 1 := Cslib.Quantum.norm_ket ![false, true]
  exact ⟨hB, hφ₀, overlapMatrix_eq_half_hessian_overlapDist hB α hφ₀ 0 1⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `lowRankHamiltonian_variance_bound`
and `ScalingInstance`: `N = 2` spatial orbitals, `N_γ = 1` Cholesky vector, nonzero `η = (1, 1/2)`,
`ξ = (1, 1)`, positive shots `S₀ = 4, S₁ = 4`, and concrete `ScalingInstance 1 1`. -/
theorem nonvacuity_lowRank_variance :
    let N := 2
    let η : Fin N → ℝ := ![1, 1 / 2]
    let ξ : Fin 1 → Fin N → ℝ := fun _ ↦ ![1, 1]
    hamiltonianLambda η ξ = 11 ∧
    ∃ x : ScalingInstance 1 1,
      x.L = 2 ∧ x.N = 2 ∧ x.Λ = hamiltonianLambda η ξ ∧ x.ε = 1 / 10 := by
  intro N η ξ
  have hΛ : hamiltonianLambda η ξ = 11 := by
    dsimp only [hamiltonianLambda, η, ξ, N]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hΛ, ⟨2, 2, 2, 2, 2, hamiltonianLambda η ξ, 1 / 10,
    by omega, by omega, by omega, by omega, by omega,
    hamiltonianLambda_nonneg η ξ, by norm_num⟩, rfl, rfl, rfl, rfl⟩

/-- Concrete 2D square-lattice witness (`N = 8` spatial orbitals, `|S'| = 10` nearest-neighbor
edges on a `2 × 4` grid) admitted by `ScalingInstance 2 1`. -/
example : ∃ x : ScalingInstance 2 1, x.N = 8 ∧ x.cardS' = 10 :=
  ⟨⟨2, 8, 8, 10, 8, 1, 1 / 10,
    by omega, by omega, by omega, by omega, by omega, by norm_num, by norm_num⟩, rfl, rfl⟩

end NonVacuityWitnesses

end Papers.arxiv_2408_01833
