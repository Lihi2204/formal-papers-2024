module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan
   Li, Jianghua Liu, Zhi-Ming Ma, "Erlang Model for Multi-type Data Flow", arXiv:2411.00792
   (v1), https://arxiv.org/abs/2411.00792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00792.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Time-Dependent Multi-Type Data Flow Models (Section 2)

This module formalizes the time-dependent multi-type data flow (`MDF`) probability models,
overload blocking formulas, Lindley-type delay backlog dynamics, and recursive state-distribution
equations from Section 2 (`\label{section2}`) of `arXiv:2411.00792v1`.

## Main declarations

- `activeUsers_hasLaw_poissonMeasure`, `activeUsers_pmf_eq`: Poisson superposition
  `|A(t)| ~ Poi(λ N (T + 1))` for independent per-slot arrivals `I(s) ~ Poi(λ N)`.
- `nonTolerantBlockingSeries`, `summable_nonTolerantBlockingSeries`,
  `nonTolerantBlocking_eq_series`: non-tolerance blocking probability series
  (`\eqref{Non-tolerance}` and `\eqref{expression of |A|}`).
- `tolerantBlockingSeries`, `tolerantBlocking_eq_series`: tolerance blocking probability series
  with threshold `C / α` (`\eqref{Tolerance}`).
- `sum_delayUserUpdate_eq_delayBacklogStep`: equivalence between the sum of proportional per-user
  delay updates and the aggregate Lindley-type backlog recursion (`\eqref{S in delay}`).
- `delayBlockingSeries`, `ageZeroSplit`, `delayAgeSplitSeries`,
  `delayBlockingSeries_eq_ageSplitSeries`: decomposition of the delay blocking series into newly
  arriving age-`0` users and continuing positive-age users (`\eqref{de}` and corrected
  `\eqref{delay1}`).
- `integer_tail_eq_sum_Icc`: discrete tail probability truncation on `{0, …, P}`.
- `prevDelayAges`, `delayStatePMF`, `delayStatePMF_zero`, `delayStatePMF_succ`,
  `delayStatePMF_nonneg`: one-step Chapman–Kolmogorov recursion for the delay backlog distribution
  (`\eqref{delay2}`).

## Source correspondence

All labels below refer to `black.tex` (`arXiv:2411.00792v1`):

- Section 2.1 (`black.tex:154-189`), `\label{Non-tolerance}`, `\label{expression of |A|}`:
  `activeUsers_hasLaw_poissonMeasure`, `activeUsers_pmf_eq`, `nonTolerantBlockingSeries`,
  `summable_nonTolerantBlockingSeries`, `nonTolerantBlocking_eq_series`,
  `nonTolerantBlockingSeries_nonneg`, `nonTolerantBlockingSeries_le_one`.
- Section 2.2 (`black.tex:193-201`), `\label{Tolerance}`:
  `tolerantBlockingSeries`, `tolerantBlocking_eq_series`, `tolerantBlockingSeries_nonneg`,
  `tolerantBlockingSeries_le_one`.
- Section 2.3 (`black.tex:205-279`), `\label{S in delay}`, `\label{de}`, `\label{delay1}`,
  `\label{delay2}`:
  `sum_delayUserUpdate_eq_delayBacklogStep`, `delayBlockingSeries`, `ageZeroSplit`,
  `delayAgeSplitSeries`, `delayBlockingSeries_eq_ageSplitSeries`, `integer_tail_eq_sum_Icc`,
  `prevDelayAges`, `delayStatePMF`, `delayStatePMF_zero`, `delayStatePMF_succ`,
  `delayStatePMF_nonneg`.

## Formalization notes

In Section 2.3, `\label{delay1}` (`black.tex:256, 258`) includes a duplicate binomial coefficient
`C_k^l` in front of `1 / (l! (k - l)!)`, whereas the multinomial expansion `(1 / k!) C_k^l`
already equals `1 / (l! (k - l)!)`. Both `delayAgeSplitSeries` and
`delayBlockingSeries_eq_ageSplitSeries` use the corrected coefficient `1 / (l! (k - l)!)`; see
`README.md#formalization-notes` for a concrete counterexample.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_00792

/-! ### 1. Active user Poisson superposition -/

/-- Superposition of `T + 1` independent per-slot Poisson arrival counts `I(s) ~ Poi(λ N)` yields
an active user count `|A(t)| = ∑_{s=0}^T I(s) ~ Poi(λ N (T + 1))`. -/
theorem activeUsers_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {I : Fin (T + 1) → Ω → ℕ} (hindep : iIndepFun I P)
    (hI : ∀ s : Fin (T + 1), HasLaw (I s) (poissonMeasure (Real.toNNReal (lam * (N : ℝ)))) P) :
    HasLaw (fun ω ↦ ∑ s : Fin (T + 1), I s ω)
      (poissonMeasure (Real.toNNReal (lam * (N : ℝ) * ((T : ℝ) + 1)))) P := by
  have hsum := hindep.hasLaw_sum_poissonMeasure (s := Finset.univ) (fun s _ ↦ hI s)
  have hrate :
      (∑ _s : Fin (T + 1), Real.toNNReal (lam * (N : ℝ))) =
        Real.toNNReal (lam * (N : ℝ) * ((T : ℝ) + 1)) := by
    ext
    have h1 : 0 ≤ lam * (N : ℝ) := by positivity
    have h2 : 0 ≤ lam * (N : ℝ) * ((T : ℝ) + 1) := by positivity
    simp [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
    ring
  rwa [hrate] at hsum

/-- Singleton point mass of the active user count `|A(t)| = ∑_{s=0}^T I(s)` under independent
per-slot Poisson arrivals `I(s) ~ Poi(λ N)`. -/
theorem activeUsers_pmf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {I : Fin (T + 1) → Ω → ℕ} (hindep : iIndepFun I P)
    (hI : ∀ s : Fin (T + 1), HasLaw (I s) (poissonMeasure (Real.toNNReal (lam * (N : ℝ)))) P)
    (k : ℕ) :
    P.real {ω : Ω | ∑ s : Fin (T + 1), I s ω = k} =
      poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k := by
  have hlaw := activeUsers_hasLaw_poissonMeasure hlam hindep hI
  have hpre : {ω : Ω | ∑ s : Fin (T + 1), I s ω = k} =
      (fun ω ↦ ∑ s : Fin (T + 1), I s ω) ⁻¹' {k} := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton k),
    hlaw.map_eq, ← Measure.real_def,
    ← poissonArrivalPMF_eq_poissonMeasure_real (by positivity)]

/-! ### 2. Non-tolerance and tolerance blocking probability series -/

/-- Non-tolerance blocking probability series `\eqref{expression of |A|}` (`black.tex:184`):
`∑_{k=1}^∞ ((λ N)^k / k!) e^{-λ N (T + 1)} ∑_{\vec{t} ∈ [T]^k} ℙ(∑_{i=1}^k W_i(t_i) > C)`. -/
def nonTolerantBlockingSeries (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C : ℝ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else
    ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
      ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C

/-- Definitional unfolding of `nonTolerantBlockingSeries`. -/
theorem nonTolerantBlockingSeries_def (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C : ℝ) :
    nonTolerantBlockingSeries T lam N W C =
      ∑' k : ℕ, if k = 0 then 0 else
        ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
          ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C := by
  unfold nonTolerantBlockingSeries
  rfl

private theorem nonTolerantBlockingTerm_nonneg {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C : ℝ) (k : ℕ) :
    0 ≤ if k = 0 then 0 else
      ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
        ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C := by
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (mul_nonneg ?_ (Real.exp_nonneg _))
      (Finset.sum_nonneg fun ages _ ↦ W.tailProb_nonneg ages C)
    positivity

private theorem nonTolerantBlockingTerm_le_poisson {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C : ℝ) (k : ℕ) :
    (if k = 0 then 0 else
      ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
        ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C) ≤
      poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k := by
  split_ifs
  · exact poissonArrivalPMF_nonneg (by positivity) k
  · have hsum_le : (∑ ages : Fin k → Fin (T + 1), W.tailProb ages C) ≤ ((T : ℝ) + 1) ^ k := by
      calc (∑ ages : Fin k → Fin (T + 1), W.tailProb ages C)
        _ ≤ ∑ _ages : Fin k → Fin (T + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun ages _ ↦ W.tailProb_le_one ages C
        _ = ((T : ℝ) + 1) ^ k := by
            simp [Nat.cast_add]
    have hpre_nonneg :
        0 ≤ ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) *
          Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) := by
      refine mul_nonneg ?_ (Real.exp_nonneg _)
      positivity
    calc ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
          ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C
      _ ≤ ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) *
            Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) * ((T : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_left hsum_le hpre_nonneg
      _ = poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k := by
          rw [poissonArrivalPMF_def, mul_pow (lam * (N : ℝ)) ((T : ℝ) + 1) k]
          have hexp : -(lam * (N : ℝ) * ((T : ℝ) + 1)) = -lam * (N : ℝ) * ((T : ℝ) + 1) := by
            ring
          rw [hexp]
          ring

private theorem summable_poissonArrivalPMF {r : ℝ} (hr : 0 ≤ r) :
    Summable (poissonArrivalPMF r) := by
  have hsum := hasSum_one_poissonMeasure (Real.toNNReal r)
  have heq : (fun n ↦ Real.exp (-(Real.toNNReal r : ℝ)) * (Real.toNNReal r : ℝ) ^ n /
      (n.factorial : ℝ)) = poissonArrivalPMF r := by
    ext n
    rw [poissonArrivalPMF_def, Real.coe_toNNReal r hr]
  rw [heq] at hsum
  exact hsum.summable

/-- Summability of `nonTolerantBlockingSeries` for `0 ≤ lam`, dominated termwise by
`poissonArrivalPMF (lam * N * (T + 1))`. -/
theorem summable_nonTolerantBlockingSeries {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C : ℝ) :
    Summable fun k : ℕ ↦ if k = 0 then 0 else
      ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
        ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C :=
  Summable.of_nonneg_of_le
    (nonTolerantBlockingTerm_nonneg hlam N W C)
    (nonTolerantBlockingTerm_le_poisson hlam N W C)
    (summable_poissonArrivalPMF (by positivity))

/-- Equivalence `\eqref{Non-tolerance}` = `\eqref{expression of |A|}` (`black.tex:171, 184`) for
`0 ≤ C`. -/
theorem nonTolerantBlocking_eq_series {T : ℕ} (lam : ℝ) (N : ℕ)
    (W : AgeDemandLaw T) {C : ℝ} (hC : 0 ≤ C) :
    (∑' k : ℕ, poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k *
      ((1 / (((T : ℝ) + 1) ^ k)) * ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C)) =
      nonTolerantBlockingSeries T lam N W C := by
  rw [nonTolerantBlockingSeries_def]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero =>
      simp [W.tailProb_zero_of_nonneg _ hC]
  | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [poissonArrivalPMF_def, mul_pow]
      have hT : ((T : ℝ) + 1) ^ (n + 1) ≠ 0 := by positivity
      have hexp : -(lam * (N : ℝ) * ((T : ℝ) + 1)) = -lam * (N : ℝ) * ((T : ℝ) + 1) := by ring
      rw [hexp]
      calc (Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
            ((lam * (N : ℝ)) ^ (n + 1) * ((T : ℝ) + 1) ^ (n + 1)) /
              ((n + 1).factorial : ℝ)) *
            ((1 / ((T : ℝ) + 1) ^ (n + 1)) *
              ∑ ages : Fin (n + 1) → Fin (T + 1), W.tailProb ages C)
        _ = ((lam * (N : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
              (((T : ℝ) + 1) ^ (n + 1) * (1 / ((T : ℝ) + 1) ^ (n + 1))) *
              ∑ ages : Fin (n + 1) → Fin (T + 1), W.tailProb ages C := by ring
        _ = ((lam * (N : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
              ∑ ages : Fin (n + 1) → Fin (T + 1), W.tailProb ages C := by
            rw [mul_one_div_cancel hT, mul_one]

/-- Nonnegativity of `nonTolerantBlockingSeries` for `0 ≤ lam`. -/
theorem nonTolerantBlockingSeries_nonneg {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C : ℝ) :
    0 ≤ nonTolerantBlockingSeries T lam N W C := by
  rw [nonTolerantBlockingSeries_def]
  exact tsum_nonneg (nonTolerantBlockingTerm_nonneg hlam N W C)

/-- Upper bound `nonTolerantBlockingSeries ≤ 1` for `0 ≤ lam`. -/
theorem nonTolerantBlockingSeries_le_one {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C : ℝ) :
    nonTolerantBlockingSeries T lam N W C ≤ 1 := by
  rw [nonTolerantBlockingSeries_def]
  have hsum_one : ∑' k : ℕ, poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k = 1 := by
    have hsum := hasSum_one_poissonMeasure (Real.toNNReal (lam * (N : ℝ) * ((T : ℝ) + 1)))
    have hr : 0 ≤ lam * (N : ℝ) * ((T : ℝ) + 1) := by positivity
    have heq : (fun n ↦ Real.exp (-(Real.toNNReal (lam * (N : ℝ) * ((T : ℝ) + 1)) : ℝ)) *
        (Real.toNNReal (lam * (N : ℝ) * ((T : ℝ) + 1)) : ℝ) ^ n / (n.factorial : ℝ)) =
        poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) := by
      ext n
      rw [poissonArrivalPMF_def, Real.coe_toNNReal _ hr]
    rw [heq] at hsum
    exact hsum.tsum_eq
  calc (∑' k : ℕ, if k = 0 then 0 else
        ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
          ∑ ages : Fin k → Fin (T + 1), W.tailProb ages C)
    _ ≤ ∑' k : ℕ, poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k :=
        (summable_nonTolerantBlockingSeries hlam N W C).tsum_le_tsum
          (nonTolerantBlockingTerm_le_poisson hlam N W C)
          (summable_poissonArrivalPMF (by positivity))
    _ = 1 := hsum_one

/-- Tolerance blocking probability series `\eqref{Tolerance}` (`black.tex:198`), obtained by
replacing capacity `C` with `C / α`. -/
def tolerantBlockingSeries (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C α : ℝ) : ℝ :=
  nonTolerantBlockingSeries T lam N W (C / α)

/-- Definitional unfolding of `tolerantBlockingSeries`. -/
theorem tolerantBlockingSeries_def (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C α : ℝ) :
    tolerantBlockingSeries T lam N W C α = nonTolerantBlockingSeries T lam N W (C / α) := by
  unfold tolerantBlockingSeries
  rfl

/-- Conditional Poisson-uniform mixture identity `\eqref{Tolerance}` (`black.tex:198`) for
`0 ≤ C` and `0 < α`. -/
theorem tolerantBlocking_eq_series {T : ℕ} (lam : ℝ) (N : ℕ)
    (W : AgeDemandLaw T) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    (∑' k : ℕ, poissonArrivalPMF (lam * (N : ℝ) * ((T : ℝ) + 1)) k *
      ((1 / (((T : ℝ) + 1) ^ k)) * ∑ ages : Fin k → Fin (T + 1), W.tailProb ages (C / α))) =
      tolerantBlockingSeries T lam N W C α := by
  rw [tolerantBlockingSeries_def]
  exact nonTolerantBlocking_eq_series lam N W (div_nonneg hC hα.le)

/-- Nonnegativity of `tolerantBlockingSeries` for `0 ≤ lam`. -/
theorem tolerantBlockingSeries_nonneg {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C α : ℝ) :
    0 ≤ tolerantBlockingSeries T lam N W C α := by
  rw [tolerantBlockingSeries_def]
  exact nonTolerantBlockingSeries_nonneg hlam N W (C / α)

/-- Upper bound `tolerantBlockingSeries ≤ 1` for `0 ≤ lam`. -/
theorem tolerantBlockingSeries_le_one {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    (W : AgeDemandLaw T) (C α : ℝ) :
    tolerantBlockingSeries T lam N W C α ≤ 1 := by
  rw [tolerantBlockingSeries_def]
  exact nonTolerantBlockingSeries_le_one hlam N W (C / α)

/-! ### 3. Delay dynamics and age-0 / positive-age decomposition -/

/-- Summing the proportional per-user delay updates `Y_i(t) = X_i(t) + Y_i(t - 1) max(1 - C / S, 0)`
over `i ∈ A` yields the Lindley-type aggregate backlog transition `\eqref{S in delay}`
(`black.tex:229`). -/
theorem sum_delayUserUpdate_eq_delayBacklogStep {ι : Type*} (A : Finset ι)
    (C : ℝ) (hC : 0 ≤ C) (Y_prev X_curr : ι → ℝ) (hY_nonneg : ∀ i ∈ A, 0 ≤ Y_prev i) :
    ∑ i ∈ A, delayUserUpdate C (∑ j ∈ A, Y_prev j) (Y_prev i) (X_curr i) =
      delayBacklogStep C (∑ j ∈ A, Y_prev j) (∑ i ∈ A, X_curr i) := by
  set S : ℝ := ∑ j ∈ A, Y_prev j
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hY_nonneg
  simp only [delayUserUpdate_def, delayBacklogStep_def]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_comm]
  congr 1
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hS_eq : (∑ j ∈ A, Y_prev j) = 0 := hS0.symm
    rw [hS_eq, ← hS0, zero_mul, zero_sub, max_eq_left (neg_nonpos.mpr hC)]
  · rcases le_or_gt S C with hSC | hCS
    · have h1 : 1 - C / S ≤ 0 := sub_nonpos.mpr ((one_le_div hSpos).mpr hSC)
      have h2 : S - C ≤ 0 := sub_nonpos.mpr hSC
      rw [max_eq_right h1, mul_zero, max_eq_left h2]
    · have h1 : 0 ≤ 1 - C / S := sub_nonneg.mpr ((div_lt_one hSpos).mpr hCS).le
      have h2 : 0 ≤ S - C := sub_nonneg.mpr hCS.le
      rw [max_eq_left h1, max_eq_right h2, mul_sub, mul_one, mul_div_cancel₀ C hSpos.ne']

/-- Delay blocking probability series `\eqref{de}` (`black.tex:247`) parametrized by a family
`pTail` of age-conditioned tail probabilities `ℙ(S(t, \vec{\tau} = ages) > threshold)`. -/
def delayBlockingSeries (T : ℕ) (lam : ℝ) (N : ℕ)
    (pTail : {k : ℕ} → (Fin k → Fin (T + 1)) → ℝ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else
    ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
      ∑ ages : Fin k → Fin (T + 1), pTail ages

/-- Definitional unfolding of `delayBlockingSeries`. -/
theorem delayBlockingSeries_def (T : ℕ) (lam : ℝ) (N : ℕ)
    (pTail : {k : ℕ} → (Fin k → Fin (T + 1)) → ℝ) :
    delayBlockingSeries T lam N pTail =
      ∑' k : ℕ, if k = 0 then 0 else
        ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
          ∑ ages : Fin k → Fin (T + 1), pTail ages := by
  unfold delayBlockingSeries
  rfl

/-- Canonical age vector `(0^l, t_1, …, t_{k - l}) : Fin k → Fin (T + 1)` placing `l` newly
arrived age-`0` users first followed by `k - l` continuing users with positive ages
`(posAges j).succ`. -/
def ageZeroSplit (T k l : ℕ) (hl : l ≤ k) (posAges : Fin (k - l) → Fin T) :
    Fin k → Fin (T + 1) :=
  (Fin.addCases (fun _ : Fin l ↦ (0 : Fin (T + 1))) (fun j : Fin (k - l) ↦ (posAges j).succ)) ∘
    finCongr (Nat.add_sub_of_le hl).symm

/-- Definitional unfolding of `ageZeroSplit`. -/
theorem ageZeroSplit_def (T k l : ℕ) (hl : l ≤ k) (posAges : Fin (k - l) → Fin T) :
    ageZeroSplit T k l hl posAges =
      (Fin.addCases (fun _ : Fin l ↦ (0 : Fin (T + 1))) (fun j : Fin (k - l) ↦ (posAges j).succ)) ∘
        finCongr (Nat.add_sub_of_le hl).symm := by
  unfold ageZeroSplit
  rfl

/-- `ageZeroSplit` evaluates to `0` on the first `l` coordinates. -/
@[simp]
theorem ageZeroSplit_castLE (T k l : ℕ) (hl : l ≤ k) (posAges : Fin (k - l) → Fin T)
    (i : Fin l) :
    ageZeroSplit T k l hl posAges (Fin.castLE hl i) = 0 := by
  rw [ageZeroSplit_def, Function.comp_apply]
  have hcast : finCongr (Nat.add_sub_of_le hl).symm (Fin.castLE hl i) = Fin.castAdd (k - l) i := by
    ext
    rfl
  rw [hcast, Fin.addCases_left]

/-- `ageZeroSplit` evaluates to `(posAges j).succ` on the shifted coordinate `l + j`. -/
@[simp]
theorem ageZeroSplit_natAdd (T k l : ℕ) (hl : l ≤ k) (posAges : Fin (k - l) → Fin T)
    (j : Fin (k - l)) :
    ageZeroSplit T k l hl posAges ⟨l + j.val, by omega⟩ = (posAges j).succ := by
  rw [ageZeroSplit_def, Function.comp_apply]
  have hcast : finCongr (Nat.add_sub_of_le hl).symm ⟨l + j.val, by omega⟩ = Fin.natAdd l j := by
    ext
    rfl
  rw [hcast, Fin.addCases_right]

/-- An entry of `ageZeroSplit T k l hl posAges` equals `0` iff its index is strictly less
than `l`. -/
@[simp]
theorem ageZeroSplit_eq_zero_iff (T k l : ℕ) (hl : l ≤ k) (posAges : Fin (k - l) → Fin T)
    (x : Fin k) :
    ageZeroSplit T k l hl posAges x = 0 ↔ x.val < l := by
  constructor
  · intro hx
    by_contra hnl
    have hle : l ≤ x.val := Nat.not_lt.mp hnl
    let j : Fin (k - l) := ⟨x.val - l, by omega⟩
    have hxeq : x = ⟨l + j.val, by omega⟩ := by
      ext
      simp [j, Nat.add_sub_of_le hle]
    rw [hxeq, ageZeroSplit_natAdd] at hx
    exact Fin.succ_ne_zero _ hx
  · intro hlt
    have hxeq : x = Fin.castLE hl ⟨x.val, hlt⟩ := by
      ext
      rfl
    rw [hxeq, ageZeroSplit_castLE]

/-- Corrected age-`0` / positive-age decomposition series `\eqref{delay1}` (`black.tex:258`),
grouping `k` active users by the number `l ∈ {0, …, k}` of newly arrived age-`0` users with
multinomial weight `(λ N)^k / (l! (k - l)!)`. -/
def delayAgeSplitSeries (T : ℕ) (lam : ℝ) (N : ℕ)
    (pTail : {k : ℕ} → (Fin k → Fin (T + 1)) → ℝ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else
    ∑ l ∈ (Finset.range (k + 1)).attach,
      Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
        ((lam * (N : ℝ)) ^ k / ((l.1.factorial : ℝ) * ((k - l.1).factorial : ℝ))) *
        ∑ posAges : Fin (k - l.1) → Fin T,
          pTail (ageZeroSplit T k l.1 (Nat.le_of_lt_succ (Finset.mem_range.mp l.2)) posAges)

/-- Definitional unfolding of `delayAgeSplitSeries`. -/
theorem delayAgeSplitSeries_def (T : ℕ) (lam : ℝ) (N : ℕ)
    (pTail : {k : ℕ} → (Fin k → Fin (T + 1)) → ℝ) :
    delayAgeSplitSeries T lam N pTail =
      ∑' k : ℕ, if k = 0 then 0 else
        ∑ l ∈ (Finset.range (k + 1)).attach,
          Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
            ((lam * (N : ℝ)) ^ k / ((l.1.factorial : ℝ) * ((k - l.1).factorial : ℝ))) *
            ∑ posAges : Fin (k - l.1) → Fin T,
              pTail (ageZeroSplit T k l.1
                (Nat.le_of_lt_succ (Finset.mem_range.mp l.2)) posAges) := by
  unfold delayAgeSplitSeries
  rfl

private def zeroAgeSet {T k : ℕ} (ages : Fin k → Fin (T + 1)) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ ages i = 0)

private def prefixZeroSet (k l : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ i.val < l)

private theorem card_prefixZeroSet {k l : ℕ} (hl : l ≤ k) :
    (prefixZeroSet k l).card = l := by
  have heq : prefixZeroSet k l =
      (Finset.univ : Finset (Fin l)).map ⟨Fin.castLE hl, Fin.castLE_injective hl⟩ := by
    ext x
    simp only [prefixZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem exists_perm_preimage_eq {k : ℕ} (S S₀ : Finset (Fin k))
    (hcard : S₀.card = S.card) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, σ i ∈ S ↔ i ∈ S₀ := by
  let eSub : {i : Fin k // i ∈ S₀} ≃ {i : Fin k // i ∈ S} :=
    Finset.equivOfCardEq hcard
  refine ⟨eSub.extendSubtype, fun i ↦ ?_⟩
  constructor
  · intro hi
    by_contra hni
    exact eSub.extendSubtype_not_mem i hni hi
  · intro hi
    exact eSub.extendSubtype_mem i hi

private theorem sum_fiber_eq_prefix {T k l : ℕ} (hl : l ≤ k)
    (pTail : (Fin k → Fin (T + 1)) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin k)) (ages : Fin k → Fin (T + 1)),
      pTail (ages ∘ σ) = pTail ages)
    (S : Finset (Fin k)) (hS : S.card = l) :
    (∑ ages ∈ Finset.univ.filter (fun ages : Fin k → Fin (T + 1) ↦ zeroAgeSet ages = S),
      pTail ages) =
      ∑ ages ∈ Finset.univ.filter (fun ages : Fin k → Fin (T + 1) ↦
        zeroAgeSet ages = prefixZeroSet k l), pTail ages := by
  obtain ⟨σ, hσ⟩ := exists_perm_preimage_eq S (prefixZeroSet k l)
    ((card_prefixZeroSet hl).trans hS.symm)
  refine Finset.sum_nbij' (fun ages ↦ ages ∘ σ) (fun ages ↦ ages ∘ σ.symm)
    ?_ ?_ (fun ages _ ↦ funext fun i ↦ congrArg ages (σ.apply_symm_apply i))
    (fun ages _ ↦ funext fun i ↦ congrArg ages (σ.symm_apply_apply i)) ?_
  · intro ages hages
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hages ⊢
    ext i
    have hmem : ages (σ i) = 0 ↔ σ i ∈ S := by
      rw [← hages]
      simp [zeroAgeSet]
    simp only [zeroAgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact hmem.trans (hσ i)
  · intro ages hages
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hages ⊢
    ext i
    have hmem : ages (σ.symm i) = 0 ↔ σ.symm i ∈ prefixZeroSet k l := by
      rw [← hages]
      simp [zeroAgeSet]
    simp only [zeroAgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    rw [hmem, ← hσ (σ.symm i), Equiv.apply_symm_apply]
  · intro ages _
    exact (hperm σ ages).symm

private theorem sum_prefixFiber_eq_ageZeroSplit {T k l : ℕ} (hl : l ≤ k)
    (pTail : (Fin k → Fin (T + 1)) → ℝ) :
    (∑ ages ∈ Finset.univ.filter (fun ages : Fin k → Fin (T + 1) ↦
        zeroAgeSet ages = prefixZeroSet k l), pTail ages) =
      ∑ posAges : Fin (k - l) → Fin T, pTail (ageZeroSplit T k l hl posAges) := by
  refine (Finset.sum_bij (fun (posAges : Fin (k - l) → Fin T) _ ↦ ageZeroSplit T k l hl posAges)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro posAges _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp [zeroAgeSet, prefixZeroSet]
  · intro pos₁ _ pos₂ _ h
    ext j
    have hj := congrFun h ⟨l + j.val, by omega⟩
    simp only [ageZeroSplit_natAdd, Fin.succ_inj] at hj
    exact congrArg Fin.val hj
  · intro ages hages
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hages
    have hzero : ∀ x : Fin k, ages x = 0 ↔ x.val < l := by
      intro x
      have hx : x ∈ zeroAgeSet ages ↔ x ∈ prefixZeroSet k l := by rw [hages]
      simpa [zeroAgeSet, prefixZeroSet] using hx
    refine ⟨fun j : Fin (k - l) ↦
      (ages ⟨l + j.val, by omega⟩).pred (fun h0 ↦ by
        have hlt := (hzero ⟨l + j.val, by omega⟩).mp h0
        dsimp only at hlt
        omega), Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x.val < l
    · have hxeq : x = Fin.castLE hl ⟨x.val, hx⟩ := Fin.ext rfl
      rw [hxeq, ageZeroSplit_castLE, ((hzero (Fin.castLE hl ⟨x.val, hx⟩)).mpr hx).symm]
    · have hle : l ≤ x.val := Nat.not_lt.mp hx
      let j : Fin (k - l) := ⟨x.val - l, by omega⟩
      have hxeq : x = ⟨l + j.val, by omega⟩ := by
        ext
        simp [j, Nat.add_sub_of_le hle]
      rw [hxeq, ageZeroSplit_natAdd]
      simp [Fin.succ_pred]

private theorem sum_ages_eq_choose_ageZeroSplit (T k : ℕ)
    (pTail : (Fin k → Fin (T + 1)) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin k)) (ages : Fin k → Fin (T + 1)),
      pTail (ages ∘ σ) = pTail ages) :
    (∑ ages : Fin k → Fin (T + 1), pTail ages) =
      ∑ l ∈ (Finset.range (k + 1)).attach,
        (k.choose l.1 : ℝ) *
          ∑ posAges : Fin (k - l.1) → Fin T,
            pTail (ageZeroSplit T k l.1 (Nat.le_of_lt_succ (Finset.mem_range.mp l.2)) posAges) := by
  rw [← Finset.sum_fiberwise Finset.univ zeroAgeSet pTail]
  have hrange : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))), S.card ∈ Finset.range (k + 1) := by
    intro S _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [← Finset.sum_fiberwise_of_maps_to hrange, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : l.1 ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp l.2)
  have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card = l.1),
      (∑ ages ∈ Finset.univ.filter (fun ages : Fin k → Fin (T + 1) ↦ zeroAgeSet ages = S),
        pTail ages) =
        ∑ posAges : Fin (k - l.1) → Fin T, pTail (ageZeroSplit T k l.1 hl posAges) := by
    intro S hS
    rw [sum_fiber_eq_prefix hl pTail hperm S (Finset.mem_filter.mp hS).2,
      sum_prefixFiber_eq_ageZeroSplit hl pTail]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hpow : Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card = l.1) =
      (Finset.univ : Finset (Fin k)).powersetCard l.1 := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Equivalence between `delayBlockingSeries` (`\eqref{de}`) and `delayAgeSplitSeries`
(corrected `\eqref{delay1}`, `black.tex:258`) for permutation-invariant `pTail`. -/
theorem delayBlockingSeries_eq_ageSplitSeries (T : ℕ) (lam : ℝ) (N : ℕ)
    (pTail : {k : ℕ} → (Fin k → Fin (T + 1)) → ℝ)
    (hperm : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k)) (ages : Fin k → Fin (T + 1)),
      pTail (ages ∘ σ) = pTail ages) :
    delayBlockingSeries T lam N pTail = delayAgeSplitSeries T lam N pTail := by
  rw [delayBlockingSeries_def, delayAgeSplitSeries_def]
  refine tsum_congr fun k ↦ ?_
  split_ifs
  · rfl
  · rw [sum_ages_eq_choose_ageZeroSplit T k pTail (fun σ ages ↦ hperm σ ages), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : l.1 ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp l.2)
    have hfac : (k.choose l.1 : ℝ) * ((l.1.factorial : ℝ) * ((k - l.1).factorial : ℝ)) =
        (k.factorial : ℝ) := by
      have hnat : k.choose l.1 * (l.1.factorial * (k - l.1).factorial) = k.factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hl
      exact_mod_cast hnat
    have hden1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hden2 : (l.1.factorial : ℝ) * ((k - l.1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    calc ((lam * (N : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
          ((k.choose l.1 : ℝ) *
            ∑ posAges : Fin (k - l.1) → Fin T, pTail (ageZeroSplit T k l.1 hl posAges))
      _ = Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
            (((lam * (N : ℝ)) ^ k * (k.choose l.1 : ℝ)) / (k.factorial : ℝ)) *
            ∑ posAges : Fin (k - l.1) → Fin T, pTail (ageZeroSplit T k l.1 hl posAges) := by ring
      _ = Real.exp (-lam * (N : ℝ) * ((T : ℝ) + 1)) *
            ((lam * (N : ℝ)) ^ k / ((l.1.factorial : ℝ) * ((k - l.1).factorial : ℝ))) *
            ∑ posAges : Fin (k - l.1) → Fin T, pTail (ageZeroSplit T k l.1 hl posAges) := by
          congr 2
          rw [div_eq_div_iff hden1 hden2]
          linear_combination (lam * (N : ℝ)) ^ k * hfac

/-! ### 4. Discrete tail truncation and Chapman–Kolmogorov recursion -/

private theorem measureReal_finset_eq_sum_singleton (μ : Measure ℕ) [IsFiniteMeasure μ]
    (s : Finset ℕ) :
    μ.real (↑s : Set ℕ) = ∑ i ∈ s, μ.real {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton_left.mpr ha) MeasurableSet.of_discrete
          (measure_ne_top μ _),
        Finset.sum_insert ha, ih]

/-- For a finite measure `μ` on `ℕ` supported on `{0, …, P}` and `0 ≤ threshold`, the strict tail
probability `μ.real {i : ℕ | threshold < (i : ℝ)}` equals
`∑ i ∈ Icc (⌊threshold⌋₊ + 1) P, μ.real {i}`. -/
theorem integer_tail_eq_sum_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] (P : ℕ)
    (hsupp : ∀ i : ℕ, P < i → μ.real {i} = 0) {threshold : ℝ} (hth : 0 ≤ threshold) :
    μ.real {i : ℕ | threshold < (i : ℝ)} =
      ∑ i ∈ Finset.Icc (Nat.floor threshold + 1) P, μ.real {i} := by
  have hset : {i : ℕ | threshold < (i : ℝ)} =
      (↑(Finset.Icc (Nat.floor threshold + 1) P) : Set ℕ) ∪
        {i : ℕ | Nat.floor threshold + 1 ≤ i ∧ P < i} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_Icc,
      ← Nat.floor_lt hth, Nat.succ_le_iff]
    omega
  have hdisj : Disjoint (↑(Finset.Icc (Nat.floor threshold + 1) P) : Set ℕ)
      {i : ℕ | Nat.floor threshold + 1 ≤ i ∧ P < i} := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi1
    simp only [Set.mem_ofPred_eq] at hi2
    omega
  have hnull : μ {i : ℕ | Nat.floor threshold + 1 ≤ i ∧ P < i} = 0 := by
    refine measure_mono_null (fun i (hi : Nat.floor threshold + 1 ≤ i ∧ P < i) ↦
      Set.mem_iUnion (s := fun j : {i : ℕ // P < i} ↦ ({j.1} : Set ℕ)).mpr
        ⟨⟨i, hi.2⟩, Set.mem_singleton i⟩) ?_
    rw [measure_iUnion_null]
    rintro ⟨i, hi⟩
    have h0 := hsupp i hi
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ {i})] at h0
  have hnull_real : μ.real {i : ℕ | Nat.floor threshold + 1 ≤ i ∧ P < i} = 0 := by
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]
  rw [hset, measureReal_union hdisj MeasurableSet.of_discrete (measure_ne_top μ _),
    hnull_real, add_zero, measureReal_finset_eq_sum_singleton]

/-- Previous-step age vector `(T^j, t_1 - 1, …, t_c - 1)` formed by combining `j` departing
users of maximal age `T` with the continuing users from `ages : Fin k → Fin (T + 1)` that had
positive age `0 < (ages r).val` at the current step. -/
def prevDelayAges (T : ℕ) {k : ℕ} (ages : Fin k → Fin (T + 1)) (j : ℕ) :
    Fin (j + ((Finset.univ : Finset (Fin k)).filter (fun r : Fin k ↦ 0 < (ages r).val)).card) →
      Fin (T + 1) :=
  Fin.addCases (fun _ : Fin j ↦ Fin.last T)
    (fun q ↦
      ⟨((ages ((Finset.univ.filter (fun r : Fin k ↦ 0 < (ages r).val)).equivFin.symm q).1).val - 1),
        by omega⟩)

/-- Definitional unfolding of `prevDelayAges`. -/
theorem prevDelayAges_def (T : ℕ) {k : ℕ} (ages : Fin k → Fin (T + 1)) (j : ℕ) :
    prevDelayAges T ages j =
      Fin.addCases (fun _ : Fin j ↦ Fin.last T)
        (fun q ↦
          ⟨((ages ((Finset.univ.filter (fun r : Fin k ↦ 0 < (ages r).val)).equivFin.symm q).1).val -
            1), by omega⟩) := by
  unfold prevDelayAges
  rfl

/-- One-step Chapman–Kolmogorov recursion `\eqref{delay2}` (`black.tex:271, 277`) for the discrete
delay backlog mass function `ℙ(S(t, ages) = i)` over `t : ℕ`, with initial value
`ℙ(∑_{r=1}^m W_r(ages r) = i)` at `t = 0` and state truncation bound `P : ℕ`. -/
def delayStatePMF (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C : ℝ) (P : ℕ) :
    (t : ℕ) → {m : ℕ} → (Fin m → Fin (T + 1)) → ℕ → ℝ
  | 0, _, ages, i =>
      (W.jointLaw ages).real {w : Fin _ → ℕ | ∑ r, w r = i}
  | t + 1, _, ages, i =>
      ∑' j : ℕ, poissonArrivalPMF (lam * (N : ℝ)) j *
        ∑ a ∈ Finset.range (P + 1),
          delayStatePMF T lam N W C P t (prevDelayAges T ages j) a *
            (W.jointLaw ages).real
              {w : Fin _ → ℕ | max 0 ((a : ℝ) - C) + ((∑ r, w r : ℕ) : ℝ) = (i : ℝ)}

/-- Base case `t = 0` of `delayStatePMF` (`black.tex:277`). -/
@[simp]
theorem delayStatePMF_zero (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C : ℝ) (P : ℕ)
    {m : ℕ} (ages : Fin m → Fin (T + 1)) (i : ℕ) :
    delayStatePMF T lam N W C P 0 ages i =
      (W.jointLaw ages).real {w : Fin m → ℕ | ∑ r, w r = i} := by
  unfold delayStatePMF
  rfl

/-- Recursive step `t + 1` of `delayStatePMF` (`\eqref{delay2}`, `black.tex:271`). -/
@[simp]
theorem delayStatePMF_succ (T : ℕ) (lam : ℝ) (N : ℕ) (W : AgeDemandLaw T) (C : ℝ) (P t : ℕ)
    {m : ℕ} (ages : Fin m → Fin (T + 1)) (i : ℕ) :
    delayStatePMF T lam N W C P (t + 1) ages i =
      ∑' j : ℕ, poissonArrivalPMF (lam * (N : ℝ)) j *
        ∑ a ∈ Finset.range (P + 1),
          delayStatePMF T lam N W C P t (prevDelayAges T ages j) a *
            (W.jointLaw ages).real
              {w : Fin m → ℕ | max 0 ((a : ℝ) - C) + ((∑ r, w r : ℕ) : ℝ) = (i : ℝ)} := by
  conv_lhs => unfold delayStatePMF

/-- Nonnegativity of `delayStatePMF` for `0 ≤ lam`. -/
theorem delayStatePMF_nonneg {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) (W : AgeDemandLaw T)
    (C : ℝ) (P t : ℕ) {m : ℕ} (ages : Fin m → Fin (T + 1)) (i : ℕ) :
    0 ≤ delayStatePMF T lam N W C P t ages i := by
  induction t generalizing m ages i with
  | zero =>
      rw [delayStatePMF_zero]
      exact MeasureTheory.measureReal_nonneg
  | succ t ih =>
      rw [delayStatePMF_succ]
      refine tsum_nonneg fun j ↦ mul_nonneg (poissonArrivalPMF_nonneg (by positivity) j) ?_
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (ih _ _) MeasureTheory.measureReal_nonneg

end Papers.arxiv_2411_00792
