module

/- Source paper attribution (adapted work):
   Adapted from: Marcello Basili and Luca Pratelli, "A new approach for Imprecise
   Probabilities", arXiv:2402.02556 (v1), https://arxiv.org/abs/2402.02556.
   Copyright (c) 2024 Marcello Basili, Luca Pratelli. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied. -/

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Setoid.Partition

import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interval Probability Measures and Non-Increasing Uncertainty Families

This module formalizes the general uncertainty-family theory of interval probability measures from
Section 3, Section 8, and Appendix 9.4 of Marcello Basili and Luca Pratelli,
*"A new approach for Imprecise Probabilities"* (`arXiv:2402.02556v1`), in Lean with standard
axioms.

Given a measurable space $\Omega$, an interval probability measure assigns to each event
$H \subseteq \Omega$ a closed subinterval $Q(H) = [Q_l(H), Q_r(H)] \subseteq [0, 1]$
(modeled by `NonemptyInterval ℝ`) whose left endpoint $Q_l$ agrees on measurable events with a
probability measure $P$ and whose width $|Q(H)| = Q_r(H) - Q_l(H)$ is antitone under event
inclusion. A primary source of such interval probability measures is a non-increasing family of
uncertainties $\mathcal{Y} = (Y_H)_H$, consisting of $[0, 1]$-valued measurable functions $Y_H$
vanishing on $H$ and reversing event inclusion, which induces
$P_{\mathcal{Y}}(H) = [P(H), P(H) + \mathbb{E}^P[Y_H]]$.

## Main declarations

- `IsIntervalProbMeasure`, `measure_eq_of_measureReal_eq`, `IsIntervalProbMeasure.leftMeasure`:
  interval probability measures valued in `NonemptyInterval ℝ`, uniqueness of the left-endpoint
  probability measure, and canonical extraction of `leftMeasure`.
- `IsNonIncreasingUncertaintyFamily`, `intervalProbOfFamily`: non-increasing families of random
  variables $(Y_H)_H$ and the induced interval probability measure $P_{\mathcal{Y}}$.
- `keynesWeightFamily`, `keynesWeightIntervalProb`, `convexCombIntervalProb`: Keynes-weight
  interval probability measures $[P(H), P(H) + r P(H^c)]$, width monotonicity in $r$, closure of
  interval probability measures under convex combinations, and stability of $P_{\mathcal{Y}}$ under
  convex combinations of $P$.
- `partitionedUncertaintyFamily`: countable and finite partition uncertainty families
  $Y_H = \mathbf{1}_{H^c} \sum_i \alpha_i(H) \mathbf{1}_{K_i}$ and their explicit right-endpoint
  expansion.
- `sum_length_compl_singleton_le`, `prop14CounterexampleFin3`,
  `exists_uncertaintyFamily_iff_of_card_le_two`, `appendixResidual`, `appendixUncertaintyFamily`:
  the singleton-complement width superadditivity inequality, a finite 3-point uniform
  counterexample to its unguarded converse, the exact characterization when `Nat.card Ω ≤ 2` on a
  finite discrete space, and the repaired countable-space converse.
- `widetildeQ`, `globalUncertainty`, `widehatQ`, `coherenceDelta`: multi-agent interval envelopes,
  a 2-point `Bool` witness refuting width antitonicity for `widetildeQ`, global
  partition-normalized uncertainty, interval enclosure $\widetilde{Q}(H) \subseteq \widehat{Q}(H)$,
  and the coherence index $\delta(H)$.

## Source correspondence

- Section 3, Definition 7 (`main.tex` lines 298–307): `IsIntervalProbMeasure`,
  `measure_eq_of_measureReal_eq`, `IsIntervalProbMeasure.leftMeasure`,
  `IsIntervalProbMeasure.leftMeasure_unique`.
- Section 3, Example 8 (`main.tex` lines 312–315): `keynesWeightFamily`,
  `keynesWeightIntervalProb`, `isIntervalProbMeasure_keynesWeightIntervalProb`,
  `not_exists_measurableSet_compl_eq_keynesWeightIntervalProb`.
- Section 3, Definitions 9–10 (`main.tex` lines 318–331): `IsNonIncreasingUncertaintyFamily`,
  `intervalProbOfFamily`, `isIntervalProbMeasure_intervalProbOfFamily`.
- Section 3, Remark 11 and Section 8 (`main.tex` lines 333–335, 767):
  `keynesWeightIntervalProb_length_mono`, `convexCombIntervalProb`,
  `isIntervalProbMeasure_convexCombIntervalProb`, `convexCombIntervalProb_intervalProbOfFamily`.
- Section 3, Example 12 (`main.tex` lines 337–345): `partitionedUncertaintyFamily`,
  `isNonIncreasingUncertaintyFamily_partitionedUncertaintyFamily`,
  `intervalProbOfFamily_partitionedUncertaintyFamily_snd`,
  `intervalProbOfFamily_partitionedUncertaintyFamily_snd_fin`.
- Section 3, Proposition 14 and Appendix 9.4 (`main.tex` lines 392–395, 846–852):
  `sum_length_compl_singleton_le_image`, `sum_length_compl_singleton_le`,
  `prop14CounterexampleFin3`, `exists_uncertaintyFamily_iff_of_card_le_two`,
  `appendixResidual`, `appendixUncertaintyFamily`,
  `isNonIncreasingUncertaintyFamily_appendixUncertaintyFamily`,
  `eq_intervalProbOfFamily_appendixUncertaintyFamily`.
- Section 3, Example 16 (`main.tex` lines 420–449): `widetildeQ`,
  `not_isIntervalProbMeasure_widetildeQ_bool`, `globalUncertainty`,
  `isNonIncreasingUncertaintyFamily_globalUncertainty`, `widehatQ`,
  `widetildeQ_coe_subset_widehatQ`, `coherenceDelta`.

## Formalization Notes

In `arXiv:2402.02556v1`, Proposition 14 (`main.tex` lines 392–395) asserts that on a countable
space $\Omega = \{\omega_i\}_{i \in J}$ with $Q_l(\{\omega_i\}) \neq 0$, an interval probability
measure $Q$ equals $P_{\mathcal{Y}}$ ($P = Q_l$) if and only if
$|Q(\Omega \setminus \{\omega_i\}_{i \in I})| \ge \sum_{i \in I} |Q(\Omega \setminus \{\omega_i\})|$
for every finite $I \subseteq J$. The forward direction holds unconditionally
(`sum_length_compl_singleton_le_image`). On spaces of size at least $3$, the converse and its
Appendix 9.4 construction (`main.tex` lines 849–852) require additional upper-bound and
residual-antitonicity conditions: `prop14CounterexampleFin3` refutes the unguarded converse on
`Fin 3` (`not_exists_uncertaintyFamily_prop14CounterexampleFin3`), while
`exists_uncertaintyFamily_iff_of_card_le_two` establishes the exact equivalence for finite spaces
with `Nat.card Ω ≤ 2` and `eq_intervalProbOfFamily_appendixUncertaintyFamily` proves the repaired
countable-space converse.
-/

@[expose] public section

namespace Papers.arxiv_2402_02556

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Interval Probability Measures -/

section IntervalProbMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An interval probability measure on a measurable space $\Omega$ is a map $Q$ sending events to
closed real intervals $[Q_l(H), Q_r(H)]$ such that for measurable events $Q(H) \subseteq [0, 1]$,
the left endpoint $Q_l$ agrees on measurable events with a probability measure on $\Omega$, and the
interval width $|Q(H)| = Q_r(H) - Q_l(H)$ is antitone with respect to inclusion of measurable
events. -/
def IsIntervalProbMeasure (Q : Set Ω → NonemptyInterval ℝ) : Prop :=
  (∀ ⦃H : Set Ω⦄, MeasurableSet H → 0 ≤ (Q H).fst ∧ (Q H).snd ≤ 1) ∧
    (∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∀ ⦃H : Set Ω⦄, MeasurableSet H → (Q H).fst = P.real H) ∧
    (∀ ⦃H K : Set Ω⦄, MeasurableSet H → MeasurableSet K → H ⊆ K → (Q K).length ≤ (Q H).length)

theorem isIntervalProbMeasure_def (Q : Set Ω → NonemptyInterval ℝ) :
    IsIntervalProbMeasure Q =
      ((∀ ⦃H : Set Ω⦄, MeasurableSet H → 0 ≤ (Q H).fst ∧ (Q H).snd ≤ 1) ∧
        (∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∀ ⦃H : Set Ω⦄, MeasurableSet H → (Q H).fst = P.real H) ∧
        (∀ ⦃H K : Set Ω⦄, MeasurableSet H → MeasurableSet K → H ⊆ K →
          (Q K).length ≤ (Q H).length)) := rfl

@[simp, grind =]
theorem isIntervalProbMeasure_iff {Q : Set Ω → NonemptyInterval ℝ} :
    IsIntervalProbMeasure Q ↔
      (∀ ⦃H : Set Ω⦄, MeasurableSet H → 0 ≤ (Q H).fst ∧ (Q H).snd ≤ 1) ∧
        (∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∀ ⦃H : Set Ω⦄, MeasurableSet H → (Q H).fst = P.real H) ∧
        (∀ ⦃H K : Set Ω⦄, MeasurableSet H → MeasurableSet K → H ⊆ K →
          (Q K).length ≤ (Q H).length) := Iff.rfl

/-- Two finite measures whose real evaluations agree on all measurable sets are equal. -/
theorem measure_eq_of_measureReal_eq {P₁ P₂ : Measure Ω} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (h : ∀ ⦃H : Set Ω⦄, MeasurableSet H → P₁.real H = P₂.real H) : P₁ = P₂ :=
  Measure.ext fun H hH ↦ (measureReal_eq_measureReal_iff).mp (h hH)

namespace IsIntervalProbMeasure

variable {Q : Set Ω → NonemptyInterval ℝ}

/-- The left endpoint of an interval probability measure on a measurable event is nonnegative. -/
theorem fst_nonneg (hQ : IsIntervalProbMeasure Q) {H : Set Ω} (hH : MeasurableSet H) :
    0 ≤ (Q H).fst := (hQ.1 hH).1

/-- The right endpoint of an interval probability measure on a measurable event is at most $1$. -/
theorem snd_le_one (hQ : IsIntervalProbMeasure Q) {H : Set Ω} (hH : MeasurableSet H) :
    (Q H).snd ≤ 1 := (hQ.1 hH).2

/-- On every measurable event, the interval assigned by an interval probability measure is
contained in $[0, 1]$. -/
theorem coe_subset_Icc (hQ : IsIntervalProbMeasure Q) {H : Set Ω} (hH : MeasurableSet H) :
    (Q H : Set ℝ) ⊆ Set.Icc 0 1 :=
  Set.Icc_subset_Icc (hQ.fst_nonneg hH) (hQ.snd_le_one hH)

/-- Width antitonicity of an interval probability measure across measurable events. -/
theorem length_antitone (hQ : IsIntervalProbMeasure Q) {H K : Set Ω}
    (hH : MeasurableSet H) (hK : MeasurableSet K) (hHK : H ⊆ K) :
    (Q K).length ≤ (Q H).length := hQ.2.2 hH hK hHK

/-- The width of $Q(H)$ is bounded above by $1 - Q_l(H)$ for every measurable event $H$. -/
theorem length_le_one_sub_fst (hQ : IsIntervalProbMeasure Q) {H : Set Ω} (hH : MeasurableSet H) :
    (Q H).length ≤ 1 - (Q H).fst :=
  sub_le_sub_right (hQ.snd_le_one hH) _

/-- An interval probability measure assigns the degenerate interval $[1, 1]$ to `Set.univ`. -/
theorem apply_univ (hQ : IsIntervalProbMeasure Q) : Q Set.univ = NonemptyInterval.pure 1 := by
  obtain ⟨P, hP_prob, hP⟩ := hQ.2.1
  have hfst : (Q Set.univ).fst = 1 := by rw [hP MeasurableSet.univ, @probReal_univ _ _ P hP_prob]
  exact NonemptyInterval.ext (Prod.ext hfst
    (le_antisymm (hQ.snd_le_one MeasurableSet.univ) (hfst ▸ (Q Set.univ).fst_le_snd)))

/-- An interval probability measure has width $0$ on `Set.univ`. -/
theorem length_univ (hQ : IsIntervalProbMeasure Q) : (Q Set.univ).length = 0 := by
  rw [hQ.apply_univ, NonemptyInterval.length_pure]

/-- The left endpoint of an interval probability measure at the empty event is $0$. -/
theorem fst_empty (hQ : IsIntervalProbMeasure Q) : (Q ∅).fst = 0 := by
  obtain ⟨P, _, hP⟩ := hQ.2.1
  rw [hP MeasurableSet.empty, measureReal_empty]

/-- The unique probability measure representing the left endpoint of an interval probability
measure on measurable events. -/
noncomputable def leftMeasure (hQ : IsIntervalProbMeasure Q) : Measure Ω := hQ.2.1.choose

theorem leftMeasure_def (hQ : IsIntervalProbMeasure Q) : hQ.leftMeasure = hQ.2.1.choose := rfl

/-- The left-endpoint measure `hQ.leftMeasure` of an interval probability measure is a probability
measure. -/
theorem isProbabilityMeasure_leftMeasure (hQ : IsIntervalProbMeasure Q) :
    IsProbabilityMeasure hQ.leftMeasure := hQ.2.1.choose_spec.1

attribute [instance] isProbabilityMeasure_leftMeasure

@[simp, grind =]
theorem leftMeasure_real (hQ : IsIntervalProbMeasure Q) {H : Set Ω} (hH : MeasurableSet H) :
    hQ.leftMeasure.real H = (Q H).fst := (hQ.2.1.choose_spec.2 hH).symm

/-- Any probability measure matching the left endpoint of `Q` on measurable events coincides with
`hQ.leftMeasure`. -/
theorem leftMeasure_eq_of_real (hQ : IsIntervalProbMeasure Q) {P : Measure Ω}
    [IsProbabilityMeasure P] (hP : ∀ ⦃H : Set Ω⦄, MeasurableSet H → (Q H).fst = P.real H) :
    hQ.leftMeasure = P :=
  measure_eq_of_measureReal_eq fun _ hH ↦ by rw [hQ.leftMeasure_real hH, hP hH]

/-- Existence and uniqueness of the probability measure representing the left endpoint of an
interval probability measure on measurable events. -/
theorem leftMeasure_unique (hQ : IsIntervalProbMeasure Q) :
    ∃! P : Measure Ω, IsProbabilityMeasure P ∧
      ∀ ⦃H : Set Ω⦄, MeasurableSet H → (Q H).fst = P.real H :=
  ⟨hQ.leftMeasure, ⟨hQ.isProbabilityMeasure_leftMeasure,
    fun _ hH ↦ (hQ.leftMeasure_real hH).symm⟩,
    fun P ⟨hP_prob, hP_eq⟩ ↦ (@leftMeasure_eq_of_real _ _ _ hQ P hP_prob hP_eq).symm⟩

end IsIntervalProbMeasure

end IntervalProbMeasure

/-! ### Non-Increasing Uncertainty Families and Associated Interval Measures -/

section UncertaintyFamily

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A family $Y = (Y_H)_H$ of real-valued functions indexed by events is a non-increasing
uncertainty family if, for every measurable event $H$, $Y_H$ is measurable, takes values in
$[0, 1]$, vanishes on $H$, and satisfies $Y_K \le Y_H$ whenever $H \subseteq K$ are measurable. -/
def IsNonIncreasingUncertaintyFamily (Y : Set Ω → Ω → ℝ) : Prop :=
  (∀ ⦃H : Set Ω⦄, MeasurableSet H → Measurable (Y H)) ∧
    (∀ ⦃H : Set Ω⦄, MeasurableSet H → ∀ ω, Y H ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ ⦃H : Set Ω⦄, MeasurableSet H → ∀ ω ∈ H, Y H ω = 0) ∧
    (∀ ⦃H K : Set Ω⦄, MeasurableSet H → MeasurableSet K → H ⊆ K → Y K ≤ Y H)

theorem isNonIncreasingUncertaintyFamily_def (Y : Set Ω → Ω → ℝ) :
    IsNonIncreasingUncertaintyFamily Y =
      ((∀ ⦃H : Set Ω⦄, MeasurableSet H → Measurable (Y H)) ∧
        (∀ ⦃H : Set Ω⦄, MeasurableSet H → ∀ ω, Y H ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ ⦃H : Set Ω⦄, MeasurableSet H → ∀ ω ∈ H, Y H ω = 0) ∧
        (∀ ⦃H K : Set Ω⦄, MeasurableSet H → MeasurableSet K → H ⊆ K → Y K ≤ Y H)) := rfl

@[simp, grind =]
theorem isNonIncreasingUncertaintyFamily_iff {Y : Set Ω → Ω → ℝ} :
    IsNonIncreasingUncertaintyFamily Y ↔
      (∀ ⦃H : Set Ω⦄, MeasurableSet H → Measurable (Y H)) ∧
        (∀ ⦃H : Set Ω⦄, MeasurableSet H → ∀ ω, Y H ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ ⦃H : Set Ω⦄, MeasurableSet H → ∀ ω ∈ H, Y H ω = 0) ∧
        (∀ ⦃H K : Set Ω⦄, MeasurableSet H → MeasurableSet K → H ⊆ K → Y K ≤ Y H) := Iff.rfl

namespace IsNonIncreasingUncertaintyFamily

variable {Y : Set Ω → Ω → ℝ}

/-- Measurability of $Y_H$ for a measurable event $H$. -/
theorem measurable (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H) :
    Measurable (Y H) := hY.1 hH

/-- Membership of $Y_H(\omega)$ in $[0, 1]$ for a measurable event $H$. -/
theorem mem_Icc (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H)
    (ω : Ω) : Y H ω ∈ Set.Icc (0 : ℝ) 1 := hY.2.1 hH ω

/-- Nonnegativity of $Y_H(\omega)$ for a measurable event $H$. -/
theorem nonneg (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H)
    (ω : Ω) : 0 ≤ Y H ω := (hY.mem_Icc hH ω).1

/-- Pointwise upper bound $Y_H(\omega) \le 1$ for a measurable event $H$. -/
theorem le_one (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H)
    (ω : Ω) : Y H ω ≤ 1 := (hY.mem_Icc hH ω).2

/-- Vanishing of $Y_H$ at points belonging to a measurable event $H$. -/
theorem eq_zero_of_mem (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) {ω : Ω} (hω : ω ∈ H) : Y H ω = 0 := hY.2.2.1 hH ω hω

/-- A non-increasing uncertainty family vanishes identically at `Set.univ`. -/
theorem apply_univ (hY : IsNonIncreasingUncertaintyFamily Y) (ω : Ω) : Y Set.univ ω = 0 :=
  hY.eq_zero_of_mem MeasurableSet.univ (Set.mem_univ ω)

/-- Pointwise domination $Y_H \le \mathbf{1}_{H^c}$ for any measurable event $H$. -/
theorem le_indicator_compl (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (ω : Ω) : Y H ω ≤ Hᶜ.indicator 1 ω := by
  by_cases hω : ω ∈ H
  · rw [hY.eq_zero_of_mem hH hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
  · simpa [Set.indicator_of_mem (Set.mem_compl hω)] using hY.le_one hH ω

/-- Antitonicity $Y_K \le Y_H$ whenever $H \subseteq K$ are measurable events. -/
theorem antitone (hY : IsNonIncreasingUncertaintyFamily Y) {H K : Set Ω}
    (hH : MeasurableSet H) (hK : MeasurableSet K) (hHK : H ⊆ K) : Y K ≤ Y H := hY.2.2.2 hH hK hHK

/-- Every member $Y_H$ ($H$ measurable) of a non-increasing uncertainty family is Bochner
integrable with respect to any finite measure. -/
theorem integrable (hY : IsNonIncreasingUncertaintyFamily Y) (P : Measure Ω) [IsFiniteMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) : Integrable (Y H) P := by
  refine (integrable_const (1 : ℝ)).mono' (hY.measurable hH).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (hY.nonneg hH ω)]
  exact hY.le_one hH ω

/-- Under a finite measure $P$, the mean uncertainty $\int Y_H \, dP$ is bounded above by
$P(H^c)$. -/
theorem integral_le_measureReal_compl (hY : IsNonIncreasingUncertaintyFamily Y) (P : Measure Ω)
    [IsFiniteMeasure P] {H : Set Ω} (hH : MeasurableSet H) :
    ∫ ω, Y H ω ∂P ≤ P.real Hᶜ := by
  calc
    ∫ ω, Y H ω ∂P ≤ ∫ ω, Hᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      integral_mono (hY.integrable P hH) ((integrable_const (1 : ℝ)).indicator hH.compl)
        (hY.le_indicator_compl hH)
    _ = P.real Hᶜ := by rw [integral_indicator_const _ hH.compl, smul_eq_mul, mul_one]

end IsNonIncreasingUncertaintyFamily

/-- The interval-valued map $P_{\mathcal{Y}}(H) = [P(H), P(H) + \max(0, \int Y_H \, dP)]$
associated with a measure $P$ and an uncertainty family $Y$. For a non-increasing uncertainty
family $Y$ and measurable $H$, $\int Y_H \, dP \ge 0$, so the right endpoint equals
$P(H) + \int Y_H \, dP$. -/
noncomputable def intervalProbOfFamily (P : Measure Ω) (Y : Set Ω → Ω → ℝ)
    (H : Set Ω) : NonemptyInterval ℝ :=
  ⟨(P.real H, P.real H + max 0 (∫ ω, Y H ω ∂P)), le_add_of_nonneg_right (le_max_left _ _)⟩

theorem intervalProbOfFamily_def (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (H : Set Ω) :
    intervalProbOfFamily P Y H =
      ⟨(P.real H, P.real H + max 0 (∫ ω, Y H ω ∂P)), le_add_of_nonneg_right (le_max_left _ _)⟩ :=
  rfl

@[simp, grind =]
theorem intervalProbOfFamily_fst (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (H : Set Ω) :
    (intervalProbOfFamily P Y H).fst = P.real H := rfl

/-- Right endpoint of `intervalProbOfFamily P Y H` for a non-increasing uncertainty family `Y` and
a measurable event `H`. -/
theorem intervalProbOfFamily_snd (P : Measure Ω) {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H) :
    (intervalProbOfFamily P Y H).snd = P.real H + ∫ ω, Y H ω ∂P := by
  change P.real H + max 0 (∫ ω, Y H ω ∂P) = P.real H + ∫ ω, Y H ω ∂P
  rw [max_eq_right (integral_nonneg (hY.nonneg hH))]

/-- Width of `intervalProbOfFamily P Y H` for a non-increasing uncertainty family `Y` and a
measurable event `H`. -/
theorem intervalProbOfFamily_length (P : Measure Ω) {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H) :
    (intervalProbOfFamily P Y H).length = ∫ ω, Y H ω ∂P := by
  rw [NonemptyInterval.length, intervalProbOfFamily_snd P hY hH, intervalProbOfFamily_fst,
    add_sub_cancel_left]

/-- For any probability measure $P$ and non-increasing uncertainty family $Y$,
`intervalProbOfFamily P Y` is an interval probability measure. -/
theorem isIntervalProbMeasure_intervalProbOfFamily {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) :
    IsIntervalProbMeasure (intervalProbOfFamily P Y) := by
  refine ⟨fun H hH ↦ ⟨measureReal_nonneg, ?_⟩, ⟨P, inferInstance, fun _ _ ↦ rfl⟩,
    fun H K hH hK hHK ↦ ?_⟩
  · rw [intervalProbOfFamily_snd P hY hH]
    linarith [hY.integral_le_measureReal_compl P hH,
      measureReal_add_measureReal_compl (μ := P) hH, probReal_univ (μ := P)]
  · rw [intervalProbOfFamily_length P hY hK, intervalProbOfFamily_length P hY hH]
    exact integral_mono (hY.integrable P hK) (hY.integrable P hH) (hY.antitone hH hK hHK)

/-- The canonical left-endpoint measure of `intervalProbOfFamily P Y` is `P`. -/
theorem leftMeasure_intervalProbOfFamily {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) :
    (isIntervalProbMeasure_intervalProbOfFamily (P := P) hY).leftMeasure = P :=
  IsIntervalProbMeasure.leftMeasure_eq_of_real _ fun _ _ ↦ rfl

end UncertaintyFamily

/-! ### Keynes-Weight Families and Convex Combinations -/

section KeynesAndConvex

variable {Ω : Type*}

/-- The constant-weight uncertainty family $Y_H = r \mathbf{1}_{H^c}$ associated with a Keynes
weight parameter $r \in \mathbb{R}$. -/
noncomputable def keynesWeightFamily (r : ℝ) (H : Set Ω) : Ω → ℝ := Hᶜ.indicator fun _ ↦ r

theorem keynesWeightFamily_def (r : ℝ) (H : Set Ω) :
    keynesWeightFamily r H = Hᶜ.indicator fun _ ↦ r := rfl

@[simp]
theorem keynesWeightFamily_apply_of_mem (r : ℝ) {H : Set Ω} {ω : Ω} (hω : ω ∈ H) :
    keynesWeightFamily r H ω = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω) _

@[simp]
theorem keynesWeightFamily_apply_of_notMem (r : ℝ) {H : Set Ω} {ω : Ω} (hω : ω ∉ H) :
    keynesWeightFamily r H ω = r := Set.indicator_of_mem (Set.mem_compl hω) _

/-- Pointwise convex combination $t Q_1(H) + (1 - t) Q_2(H)$ of two interval-valued set functions
for $t \in [0, 1]$. -/
noncomputable def convexCombIntervalProb (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Q₁ Q₂ : Set Ω → NonemptyInterval ℝ) (H : Set Ω) : NonemptyInterval ℝ :=
  ⟨(t * (Q₁ H).fst + (1 - t) * (Q₂ H).fst, t * (Q₁ H).snd + (1 - t) * (Q₂ H).snd),
    add_le_add (mul_le_mul_of_nonneg_left (Q₁ H).fst_le_snd ht₀)
      (mul_le_mul_of_nonneg_left (Q₂ H).fst_le_snd (sub_nonneg.mpr ht₁))⟩

theorem convexCombIntervalProb_def (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Q₁ Q₂ : Set Ω → NonemptyInterval ℝ) (H : Set Ω) :
    convexCombIntervalProb t ht₀ ht₁ Q₁ Q₂ H =
      ⟨(t * (Q₁ H).fst + (1 - t) * (Q₂ H).fst, t * (Q₁ H).snd + (1 - t) * (Q₂ H).snd),
        add_le_add (mul_le_mul_of_nonneg_left (Q₁ H).fst_le_snd ht₀)
          (mul_le_mul_of_nonneg_left (Q₂ H).fst_le_snd (sub_nonneg.mpr ht₁))⟩ := rfl

@[simp, grind =]
theorem convexCombIntervalProb_fst (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Q₁ Q₂ : Set Ω → NonemptyInterval ℝ) (H : Set Ω) :
    (convexCombIntervalProb t ht₀ ht₁ Q₁ Q₂ H).fst = t * (Q₁ H).fst + (1 - t) * (Q₂ H).fst := rfl

@[simp, grind =]
theorem convexCombIntervalProb_snd (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Q₁ Q₂ : Set Ω → NonemptyInterval ℝ) (H : Set Ω) :
    (convexCombIntervalProb t ht₀ ht₁ Q₁ Q₂ H).snd = t * (Q₁ H).snd + (1 - t) * (Q₂ H).snd := rfl

@[simp, grind =]
theorem convexCombIntervalProb_length (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Q₁ Q₂ : Set Ω → NonemptyInterval ℝ) (H : Set Ω) :
    (convexCombIntervalProb t ht₀ ht₁ Q₁ Q₂ H).length =
      t * (Q₁ H).length + (1 - t) * (Q₂ H).length := by
  simp only [NonemptyInterval.length, convexCombIntervalProb_snd, convexCombIntervalProb_fst]; ring

section MeasurableKeynes

variable [MeasurableSpace Ω]

/-- For $r \in [0, 1]$, `keynesWeightFamily r` is a non-increasing uncertainty family. -/
theorem isNonIncreasingUncertaintyFamily_keynesWeightFamily {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsNonIncreasingUncertaintyFamily (keynesWeightFamily r (Ω := Ω)) := by
  refine ⟨fun H hH ↦ measurable_const.indicator hH.compl, fun H _ ω ↦ ?_,
    fun H _ ω hω ↦ keynesWeightFamily_apply_of_mem r hω,
    fun H K _ _ hHK ↦ Set.indicator_le_indicator_of_subset
      (Set.compl_subset_compl.mpr hHK) fun _ ↦ hr.1⟩
  by_cases hω : ω ∈ H
  · simp [keynesWeightFamily_apply_of_mem r hω]
  · simpa [keynesWeightFamily_apply_of_notMem r hω] using hr

/-- The Keynes-weight interval probability measure
$Q(H) = [P(H), P(H) + \max(0, r) P(H^c)]$. -/
noncomputable def keynesWeightIntervalProb (P : Measure Ω) (r : ℝ)
    (H : Set Ω) : NonemptyInterval ℝ :=
  ⟨(P.real H, P.real H + max 0 r * P.real Hᶜ),
    le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) measureReal_nonneg)⟩

theorem keynesWeightIntervalProb_def (P : Measure Ω) (r : ℝ) (H : Set Ω) :
    keynesWeightIntervalProb P r H =
      ⟨(P.real H, P.real H + max 0 r * P.real Hᶜ),
        le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) measureReal_nonneg)⟩ := rfl

@[simp, grind =]
theorem keynesWeightIntervalProb_fst (P : Measure Ω) (r : ℝ) (H : Set Ω) :
    (keynesWeightIntervalProb P r H).fst = P.real H := rfl

/-- Right endpoint of `keynesWeightIntervalProb P r H` when $0 \le r$. -/
theorem keynesWeightIntervalProb_snd (P : Measure Ω) {r : ℝ} (hr : 0 ≤ r) (H : Set Ω) :
    (keynesWeightIntervalProb P r H).snd = P.real H + r * P.real Hᶜ := by
  change P.real H + max 0 r * P.real Hᶜ = P.real H + r * P.real Hᶜ
  rw [max_eq_right hr]

/-- Width of `keynesWeightIntervalProb P r H` when $0 \le r$. -/
theorem keynesWeightIntervalProb_length (P : Measure Ω) {r : ℝ} (hr : 0 ≤ r) (H : Set Ω) :
    (keynesWeightIntervalProb P r H).length = r * P.real Hᶜ := by
  rw [NonemptyInterval.length, keynesWeightIntervalProb_snd P hr H, keynesWeightIntervalProb_fst,
    add_sub_cancel_left]

/-- For any measure $P$ and measurable event $H$, `keynesWeightIntervalProb P r H` agrees
with `intervalProbOfFamily P (keynesWeightFamily r) H`. -/
theorem keynesWeightIntervalProb_eq_intervalProbOfFamily (P : Measure Ω)
    (r : ℝ) {H : Set Ω} (hH : MeasurableSet H) :
    keynesWeightIntervalProb P r H = intervalProbOfFamily P (keynesWeightFamily r) H := by
  ext : 1
  refine Prod.ext rfl ?_
  change P.real H + max 0 r * P.real Hᶜ = P.real H + max 0 (∫ ω, keynesWeightFamily r H ω ∂P)
  rw [keynesWeightFamily_def, integral_indicator_const _ hH.compl, smul_eq_mul,
    mul_comm (P.real Hᶜ) r, max_mul_of_nonneg _ _ measureReal_nonneg, zero_mul]

/-- For any probability measure $P$ and $r \in [0, 1]$, `keynesWeightIntervalProb P r` is an
interval probability measure. -/
theorem isIntervalProbMeasure_keynesWeightIntervalProb (P : Measure Ω) [IsProbabilityMeasure P]
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsIntervalProbMeasure (keynesWeightIntervalProb P r) := by
  have hY := isIntervalProbMeasure_intervalProbOfFamily (P := P)
    (isNonIncreasingUncertaintyFamily_keynesWeightFamily hr)
  refine ⟨fun H hH ↦ ?_, ⟨P, inferInstance, fun _ _ ↦ rfl⟩, fun H K hH hK hHK ↦ ?_⟩
  · rw [keynesWeightIntervalProb_eq_intervalProbOfFamily P r hH]; exact hY.1 hH
  · rw [keynesWeightIntervalProb_eq_intervalProbOfFamily P r hH,
      keynesWeightIntervalProb_eq_intervalProbOfFamily P r hK]
    exact hY.length_antitone hH hK hHK

/-- For strictly fractional weight $r \in (0, 1)$ and any singleton $\{\omega_0\}$ of positive
probability, `keynesWeightIntervalProb P r` on $\{\omega_0\}^c$ cannot have width equal to $P(U)$
for any subset $U \subseteq \{\omega_0\}$. -/
theorem not_exists_measurableSet_compl_eq_keynesWeightIntervalProb
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ω₀ : Ω} (hPω₀ : P {ω₀} ≠ 0) :
    ¬ ∃ U : Set Ω, U ⊆ ({ω₀} : Set Ω) ∧
      (keynesWeightIntervalProb P r ({ω₀} : Set Ω)ᶜ).length = P.real U := by
  rintro ⟨U, hU, hlen⟩
  have hpos : 0 < P.real {ω₀} :=
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hPω₀).symm
  rw [keynesWeightIntervalProb_length P hr.1.le, compl_compl] at hlen
  rcases Set.subset_singleton_iff_eq.mp hU with rfl | rfl
  · rw [measureReal_empty] at hlen; linarith [mul_pos hr.1 hpos]
  · nlinarith [hr.2]

/-- As the Keynes reliability weight $r \ge 0$ increases, the width of
`keynesWeightIntervalProb P r H` increases monotonically. -/
theorem keynesWeightIntervalProb_length_mono (P : Measure Ω) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (H : Set Ω) :
    (keynesWeightIntervalProb P r₁ H).length ≤ (keynesWeightIntervalProb P r₂ H).length := by
  rw [keynesWeightIntervalProb_length P hr₁ H,
    keynesWeightIntervalProb_length P (hr₁.trans hr₁₂) H]
  exact mul_le_mul_of_nonneg_right hr₁₂ measureReal_nonneg

private lemma isFiniteMeasure_ofReal_smul (c : ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure (ENNReal.ofReal c • P) :=
  ⟨by simp [smul_apply, ENNReal.mul_lt_top]⟩

private lemma isProbabilityMeasure_convexComb {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IsProbabilityMeasure (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁), add_sub_cancel, ENNReal.ofReal_one]

private lemma measureReal_convexComb_apply {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (P₁ P₂ : Measure Ω) [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] (H : Set Ω) :
    (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂).real H =
      t * P₁.real H + (1 - t) * P₂.real H := by
  have := isFiniteMeasure_ofReal_smul t P₁
  have := isFiniteMeasure_ofReal_smul (1 - t) P₂
  have hsmul (c : ℝ) (hc : 0 ≤ c) (P : Measure Ω) :
      (ENNReal.ofReal c • P).real H = c * P.real H := by
    change ((Real.toNNReal c : ℝ≥0∞) • P).real H = c * P.real H
    rw [← ENNReal.smul_def, measureReal_nnreal_smul_apply, Real.coe_toNNReal c hc]
  rw [measureReal_add_apply, hsmul t ht₀ P₁, hsmul (1 - t) (sub_nonneg.mpr ht₁) P₂]

/-- The class of interval probability measures is closed under convex combinations: if $Q_1$ and
$Q_2$ are interval probability measures and $t \in [0, 1]$, then
`convexCombIntervalProb t ht₀ ht₁ Q₁ Q₂` is an interval probability measure. -/
theorem isIntervalProbMeasure_convexCombIntervalProb {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {Q₁ Q₂ : Set Ω → NonemptyInterval ℝ} (hQ₁ : IsIntervalProbMeasure Q₁)
    (hQ₂ : IsIntervalProbMeasure Q₂) :
    IsIntervalProbMeasure (convexCombIntervalProb t ht₀ ht₁ Q₁ Q₂) := by
  have ht₁' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  refine ⟨fun H hH ↦ ⟨add_nonneg (mul_nonneg ht₀ (hQ₁.fst_nonneg hH))
      (mul_nonneg ht₁' (hQ₂.fst_nonneg hH)), ?_⟩,
    ⟨ENNReal.ofReal t • hQ₁.leftMeasure + ENNReal.ofReal (1 - t) • hQ₂.leftMeasure,
      isProbabilityMeasure_convexComb ht₀ ht₁ hQ₁.leftMeasure hQ₂.leftMeasure, fun H hH ↦ ?_⟩,
    fun H K hH hK hHK ↦ ?_⟩
  · rw [convexCombIntervalProb_snd]; nlinarith [hQ₁.snd_le_one hH, hQ₂.snd_le_one hH]
  · rw [convexCombIntervalProb_fst, measureReal_convexComb_apply ht₀ ht₁,
      hQ₁.leftMeasure_real hH, hQ₂.leftMeasure_real hH]
  · rw [convexCombIntervalProb_length, convexCombIntervalProb_length]
    exact add_le_add (mul_le_mul_of_nonneg_left (hQ₁.length_antitone hH hK hHK) ht₀)
      (mul_le_mul_of_nonneg_left (hQ₂.length_antitone hH hK hHK) ht₁')

/-- For a fixed non-increasing uncertainty family $Y$, the associated interval probability measures
$P_{\mathcal{Y}}$ are stable under convex combinations of the underlying probability measure $P$. -/
theorem convexCombIntervalProb_intervalProbOfFamily {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y)
    {H : Set Ω} (hH : MeasurableSet H) :
    convexCombIntervalProb t ht₀ ht₁ (intervalProbOfFamily P₁ Y) (intervalProbOfFamily P₂ Y) H =
      intervalProbOfFamily (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) Y H := by
  have ht₁' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have := isFiniteMeasure_ofReal_smul t P₁
  have := isFiniteMeasure_ofReal_smul (1 - t) P₂
  have hint_smul (c : ℝ) (hc : 0 ≤ c) (P : Measure Ω) :
      ∫ ω, Y H ω ∂(ENNReal.ofReal c • P) = c * ∫ ω, Y H ω ∂P := by
    change ∫ ω, Y H ω ∂((Real.toNNReal c : ℝ≥0∞) • P) = c * ∫ ω, Y H ω ∂P
    rw [← ENNReal.smul_def, integral_smul_nnreal_measure, NNReal.smul_def,
      Real.coe_toNNReal c hc, smul_eq_mul]
  ext : 1
  refine Prod.ext (by simp [measureReal_convexComb_apply ht₀ ht₁]) ?_
  rw [convexCombIntervalProb_snd, intervalProbOfFamily_snd P₁ hY hH,
    intervalProbOfFamily_snd P₂ hY hH, intervalProbOfFamily_snd _ hY hH,
    measureReal_convexComb_apply ht₀ ht₁,
    integral_add_measure (hY.integrable _ hH) (hY.integrable _ hH),
    hint_smul t ht₀ P₁, hint_smul (1 - t) ht₁' P₂]
  ring

end MeasurableKeynes

end KeynesAndConvex

/-! ### Partitioned Uncertainty Families -/

section PartitionedFamily

variable {Ω ι : Type*}

/-- Uncertainty family
$Y_H(\omega) = \mathbf{1}_{H^c}(\omega) \sum_i \alpha_i(H) \mathbf{1}_{K_i}(\omega)$ built from an
indexed family of sets $K$ and event-dependent weights $\alpha_i(H)$. -/
noncomputable def partitionedUncertaintyFamily (K : ι → Set Ω) (α : ι → Set Ω → ℝ)
    (H : Set Ω) (ω : Ω) : ℝ :=
  Hᶜ.indicator (fun ω ↦ ∑' i, α i H * (K i).indicator 1 ω) ω

theorem partitionedUncertaintyFamily_def (K : ι → Set Ω) (α : ι → Set Ω → ℝ)
    (H : Set Ω) (ω : Ω) :
    partitionedUncertaintyFamily K α H ω =
      Hᶜ.indicator (fun ω ↦ ∑' i, α i H * (K i).indicator 1 ω) ω := rfl

@[simp]
theorem partitionedUncertaintyFamily_apply_of_mem (K : ι → Set Ω) (α : ι → Set Ω → ℝ)
    {H : Set Ω} {ω : Ω} (hω : ω ∈ H) :
    partitionedUncertaintyFamily K α H ω = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω) _

/-- At any point $\omega \notin H$, the series in `partitionedUncertaintyFamily K α H ω` collapses
to the single partition piece `hK.index ω` containing $\omega$. -/
theorem partitionedUncertaintyFamily_apply_of_notMem {K : ι → Set Ω} (hK : IndexedPartition K)
    (α : ι → Set Ω → ℝ) {H : Set Ω} {ω : Ω} (hω : ω ∉ H) :
    partitionedUncertaintyFamily K α H ω = α (hK.index ω) H := by
  rw [partitionedUncertaintyFamily_def, Set.indicator_of_mem (Set.mem_compl hω),
    tsum_eq_single (hK.index ω)]
  · rw [Set.indicator_of_mem (hK.mem_index ω), Pi.one_apply, mul_one]
  · intro i hi
    rw [Set.indicator_of_notMem (fun hm ↦ hi (hK.mem_iff_index_eq.mp hm).symm), mul_zero]

private lemma partitionedUncertaintyFamily_eq_piecewise {K : ι → Set Ω} (hK : IndexedPartition K)
    (α : ι → Set Ω → ℝ) (H : Set Ω) :
    partitionedUncertaintyFamily K α H = Hᶜ.indicator (hK.piecewise fun i _ ↦ α i H) := by
  ext ω
  by_cases hω : ω ∈ H
  · rw [partitionedUncertaintyFamily_apply_of_mem K α hω,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
  · rw [partitionedUncertaintyFamily_apply_of_notMem hK α hω,
      Set.indicator_of_mem (Set.mem_compl hω), IndexedPartition.piecewise_apply]

section MeasurablePartition

variable [MeasurableSpace Ω] [Countable ι]

/-- If $K$ is a countable measurable partition of $\Omega$ and each $\alpha_i$ maps measurable
events into $[0, 1]$ antitonically, then `partitionedUncertaintyFamily K α` is a non-increasing
uncertainty family. -/
theorem isNonIncreasingUncertaintyFamily_partitionedUncertaintyFamily
    {K : ι → Set Ω} (hK : IndexedPartition K) (hmK : ∀ i, MeasurableSet (K i))
    {α : ι → Set Ω → ℝ}
    (hα_Icc : ∀ i ⦃H : Set Ω⦄, MeasurableSet H → α i H ∈ Set.Icc (0 : ℝ) 1)
    (hα_anti : ∀ i ⦃H₁ H₂ : Set Ω⦄, MeasurableSet H₁ → MeasurableSet H₂ → H₁ ⊆ H₂ →
      α i H₂ ≤ α i H₁) :
    IsNonIncreasingUncertaintyFamily (partitionedUncertaintyFamily K α) := by
  refine ⟨fun H hH ↦ ?_, fun H hH ω ↦ ?_,
    fun H _ ω hω ↦ partitionedUncertaintyFamily_apply_of_mem K α hω,
    fun H₁ H₂ hH₁ hH₂ hsub ω ↦ ?_⟩
  · rw [partitionedUncertaintyFamily_eq_piecewise hK]
    exact (hK.measurable_piecewise hmK fun _ ↦ measurable_const).indicator hH.compl
  · by_cases hω : ω ∈ H
    · simp [partitionedUncertaintyFamily_apply_of_mem K α hω]
    · simpa [partitionedUncertaintyFamily_apply_of_notMem hK α hω] using hα_Icc (hK.index ω) hH
  · by_cases hω₂ : ω ∈ H₂
    · rw [partitionedUncertaintyFamily_apply_of_mem K α hω₂]
      by_cases hω₁ : ω ∈ H₁
      · simp [partitionedUncertaintyFamily_apply_of_mem K α hω₁]
      · simpa [partitionedUncertaintyFamily_apply_of_notMem hK α hω₁] using
          (hα_Icc (hK.index ω) hH₁).1
    · rw [partitionedUncertaintyFamily_apply_of_notMem hK α hω₂,
        partitionedUncertaintyFamily_apply_of_notMem hK α (fun h ↦ hω₂ (hsub h))]
      exact hα_anti (hK.index ω) hH₁ hH₂ hsub

/-- Mean value expansion $\int Y_H \, dP = \sum_i \alpha_i(H) P(H^c \cap K_i)$ for a countable
measurable partition uncertainty family. -/
theorem integral_partitionedUncertaintyFamily
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ι → Set Ω} (hK : IndexedPartition K) (hmK : ∀ i, MeasurableSet (K i))
    {α : ι → Set Ω → ℝ}
    (hα_Icc : ∀ i ⦃H : Set Ω⦄, MeasurableSet H → α i H ∈ Set.Icc (0 : ℝ) 1)
    {H : Set Ω} (hH : MeasurableSet H) :
    ∫ ω, partitionedUncertaintyFamily K α H ω ∂P = ∑' i, α i H * P.real (Hᶜ ∩ K i) := by
  have hpoint : partitionedUncertaintyFamily K α H =
      fun ω ↦ ∑' i, (Hᶜ ∩ K i).indicator (fun _ ↦ α i H) ω := by
    ext ω
    by_cases hω : ω ∈ H
    · have h0 : ∀ i, (Hᶜ ∩ K i).indicator (fun _ ↦ α i H) ω = 0 := fun i ↦
        Set.indicator_of_notMem (fun hm : ω ∈ Hᶜ ∩ K i ↦ hm.1 hω) _
      simp [partitionedUncertaintyFamily_apply_of_mem K α hω, h0]
    · rw [partitionedUncertaintyFamily_apply_of_notMem hK α hω, eq_comm,
        tsum_eq_single (hK.index ω)]
      · exact Set.indicator_of_mem (⟨Set.mem_compl hω, hK.mem_index ω⟩ : ω ∈ Hᶜ ∩ K _) _
      · intro i hi
        exact Set.indicator_of_notMem
          (fun hm : ω ∈ Hᶜ ∩ K i ↦ hi (hK.mem_iff_index_eq.mp hm.2).symm) _
  have hf_meas : ∀ i, AEStronglyMeasurable ((Hᶜ ∩ K i).indicator fun _ ↦ α i H) P := fun i ↦
    (measurable_const.indicator (hH.compl.inter (hmK i))).aestronglyMeasurable
  have hf_sum : (∑' i, ∫⁻ ω, ‖(Hᶜ ∩ K i).indicator (fun _ ↦ α i H) ω‖ₑ ∂P) ≠ ∞ := by
    have hle : (fun i ↦ ∫⁻ ω, ‖(Hᶜ ∩ K i).indicator (fun _ ↦ α i H) ω‖ₑ ∂P) ≤ fun i ↦ P (K i) := by
      intro i
      calc
        ∫⁻ ω, ‖(Hᶜ ∩ K i).indicator (fun _ ↦ α i H) ω‖ₑ ∂P ≤ ∫⁻ ω, (K i).indicator 1 ω ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hm : ω ∈ Hᶜ ∩ K i
          · simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hm.2, Pi.one_apply,
              Real.eNorm_eq_ofReal (hα_Icc i hH).1]
            exact ENNReal.ofReal_le_one.mpr (hα_Icc i hH).2
          · simp [Set.indicator_of_notMem hm]
        _ = P (K i) := lintegral_indicator_one (hmK i)
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
    rw [← measure_iUnion hK.disjoint hmK, hK.iUnion]
    exact measure_lt_top P Set.univ
  rw [hpoint, integral_tsum hf_meas hf_sum]
  congr 1 with i
  rw [integral_indicator_const _ (hH.compl.inter (hmK i)), smul_eq_mul, mul_comm]

/-- Explicit right-endpoint formula
$P_{\mathcal{Y}}(H)_r = P(H) + \sum_i \alpha_i(H) P(H^c \cap K_i)$ for a countable measurable
partition uncertainty family. -/
theorem intervalProbOfFamily_partitionedUncertaintyFamily_snd
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ι → Set Ω} (hK : IndexedPartition K) (hmK : ∀ i, MeasurableSet (K i))
    {α : ι → Set Ω → ℝ}
    (hα_Icc : ∀ i ⦃H : Set Ω⦄, MeasurableSet H → α i H ∈ Set.Icc (0 : ℝ) 1)
    (hα_anti : ∀ i ⦃H₁ H₂ : Set Ω⦄, MeasurableSet H₁ → MeasurableSet H₂ → H₁ ⊆ H₂ →
      α i H₂ ≤ α i H₁)
    {H : Set Ω} (hH : MeasurableSet H) :
    (intervalProbOfFamily P (partitionedUncertaintyFamily K α) H).snd =
      P.real H + ∑' i, α i H * P.real (Hᶜ ∩ K i) := by
  rw [intervalProbOfFamily_snd P
      (isNonIncreasingUncertaintyFamily_partitionedUncertaintyFamily hK hmK hα_Icc hα_anti) hH,
    integral_partitionedUncertaintyFamily hK hmK hα_Icc hH]

end MeasurablePartition

/-- Finite-partition specialization ($M \in \mathbb{N}$, indexed by `Fin (M + 1)`) of the
right-endpoint formula for `partitionedUncertaintyFamily`. -/
theorem intervalProbOfFamily_partitionedUncertaintyFamily_snd_fin
    [MeasurableSpace Ω] {M : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Fin (M + 1) → Set Ω} (hK : IndexedPartition K) (hmK : ∀ i, MeasurableSet (K i))
    {α : Fin (M + 1) → Set Ω → ℝ}
    (hα_Icc : ∀ i ⦃H : Set Ω⦄, MeasurableSet H → α i H ∈ Set.Icc (0 : ℝ) 1)
    (hα_anti : ∀ i ⦃H₁ H₂ : Set Ω⦄, MeasurableSet H₁ → MeasurableSet H₂ → H₁ ⊆ H₂ →
      α i H₂ ≤ α i H₁)
    {H : Set Ω} (hH : MeasurableSet H) :
    (intervalProbOfFamily P (partitionedUncertaintyFamily K α) H).snd =
      P.real H + ∑ i : Fin (M + 1), α i H * P.real (Hᶜ ∩ K i) := by
  rw [intervalProbOfFamily_partitionedUncertaintyFamily_snd hK hmK hα_Icc hα_anti hH, tsum_fintype]

end PartitionedFamily

/-! ### Singleton-Complement Width Inequality, Counterexample, and Sharp Converses -/

section SingletonComplementCharacterization

section ForwardInequality

variable {Ω J : Type*} [MeasurableSpace Ω]

/-- For any probability measure $P$, non-increasing uncertainty family $Y$, injective indexing
$\omega : J \to \Omega$ with measurable singletons $\{\omega_i\}$, and finite index set
$I \subseteq J$, the interval widths satisfy
$\sum_{i \in I} |P_{\mathcal{Y}}(\Omega \setminus \{\omega_i\})| \le
|P_{\mathcal{Y}}(\Omega \setminus \{\omega_i\}_{i \in I})|$. -/
theorem sum_length_compl_singleton_le_image
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {ω : J → Ω} (hω_inj : Function.Injective ω)
    (hω_meas : ∀ i, MeasurableSet ({ω i} : Set Ω)) (I : Finset J) :
    ∑ i ∈ I, (intervalProbOfFamily P Y (Set.univ \ {ω i})).length ≤
      (intervalProbOfFamily P Y (Set.univ \ (ω '' (I : Set J)))).length := by
  have hm_single : ∀ i, MeasurableSet (Set.univ \ ({ω i} : Set Ω)) := fun i ↦
    MeasurableSet.univ.diff (hω_meas i)
  have hm_compl : MeasurableSet (Set.univ \ (ω '' (I : Set J))) := by
    refine MeasurableSet.univ.diff ?_
    have heq : ω '' (I : Set J) = ⋃ i ∈ (I : Set J), ({ω i} : Set Ω) := by ext x; simp [eq_comm]
    exact heq ▸ I.finite_toSet.measurableSet_biUnion fun i _ ↦ hω_meas i
  have hpoint : ∀ x : Ω,
      ∑ i ∈ I, Y (Set.univ \ {ω i}) x ≤ Y (Set.univ \ (ω '' (I : Set J))) x := by
    intro x
    by_cases hx : ∃ i ∈ I, ω i = x
    · obtain ⟨i₀, hi₀, rfl⟩ := hx
      rw [Finset.sum_eq_single i₀]
      · refine hY.antitone hm_compl (hm_single i₀) (fun z hz ↦ ⟨Set.mem_univ z, ?_⟩) (ω i₀)
        intro hz_eq
        exact (Set.mem_singleton_iff.mp hz_eq ▸ hz).2 ⟨i₀, hi₀, rfl⟩
      · intro i _ hi_ne
        exact hY.eq_zero_of_mem (hm_single i)
          ⟨Set.mem_univ _, by simpa using fun h ↦ hi_ne (hω_inj h.symm)⟩
      · exact fun hnot ↦ absurd hi₀ hnot
    · push Not at hx
      rw [Finset.sum_eq_zero fun i hi ↦
        hY.eq_zero_of_mem (hm_single i) ⟨Set.mem_univ x, by simpa using (hx i hi).symm⟩]
      exact hY.nonneg hm_compl x
  calc
    ∑ i ∈ I, (intervalProbOfFamily P Y (Set.univ \ {ω i})).length =
        ∫ x, ∑ i ∈ I, Y (Set.univ \ {ω i}) x ∂P := by
      rw [integral_finsetSum I fun i _ ↦ hY.integrable P (hm_single i)]
      exact Finset.sum_congr rfl fun i _ ↦ intervalProbOfFamily_length P hY (hm_single i)
    _ ≤ ∫ x, Y (Set.univ \ (ω '' (I : Set J))) x ∂P :=
      integral_mono (integrable_finsetSum I fun i _ ↦ hY.integrable P (hm_single i))
        (hY.integrable P hm_compl) hpoint
    _ = (intervalProbOfFamily P Y (Set.univ \ (ω '' (I : Set J)))).length :=
      (intervalProbOfFamily_length P hY hm_compl).symm

/-- Direct `Finset Ω` specialization of `sum_length_compl_singleton_le_image` on spaces with
measurable singletons. -/
theorem sum_length_compl_singleton_le [MeasurableSingletonClass Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) (I : Finset Ω) :
    ∑ x ∈ I, (intervalProbOfFamily P Y (Set.univ \ {x})).length ≤
      (intervalProbOfFamily P Y (Set.univ \ (I : Set Ω))).length := by
  simpa [Set.image_id] using sum_length_compl_singleton_le_image (P := P) hY
    Function.injective_id (fun x ↦ measurableSet_singleton x) I

end ForwardInequality

section CounterexampleFin3

/-- The uniform probability measure $\frac{1}{3}(\delta_0 + \delta_1 + \delta_2)$ on `Fin 3`. -/
noncomputable def uniformProbFin3 : Measure (Fin 3) :=
  ∑ i : Fin 3, (1 / 3 : ℝ≥0) • Measure.dirac i

theorem uniformProbFin3_def :
    uniformProbFin3 = ∑ i : Fin 3, (1 / 3 : ℝ≥0) • Measure.dirac i := rfl

instance instIsProbabilityMeasureUniformProbFin3 : IsProbabilityMeasure uniformProbFin3 := by
  refine ⟨?_⟩
  have hdirac (j : Fin 3) :
      ((1 / 3 : ℝ≥0) • Measure.dirac j) Set.univ = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.smul_def, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [uniformProbFin3_def, Fin.sum_univ_three, add_apply, add_apply, hdirac, hdirac, hdirac,
    ← ENNReal.coe_add, ← ENNReal.coe_add]
  exact mod_cast (by norm_num : (1 / 3 : ℝ≥0) + 1 / 3 + 1 / 3 = 1)

/-- Every singleton in `Fin 3` has real probability $1 / 3$ under `uniformProbFin3`. -/
@[simp]
theorem uniformProbFin3_real_singleton (i : Fin 3) :
    uniformProbFin3.real {i} = 1 / 3 := by
  have hsum : uniformProbFin3.real {i} =
      ∑ j : Fin 3, ((1 / 3 : ℝ≥0) • Measure.dirac j).real {i} := by
    rw [uniformProbFin3_def, Fin.sum_univ_three, measureReal_add_apply, measureReal_add_apply,
      Fin.sum_univ_three]
  rw [hsum, Finset.sum_eq_single i]
  · simp [measureReal_def]
  · intro j _ hji
    simp [measureReal_def, hji.symm]
  · simp

/-- Every singleton in `Fin 3` has nonzero `uniformProbFin3` measure. -/
theorem uniformProbFin3_singleton_ne_zero (i : Fin 3) : uniformProbFin3 {i} ≠ 0 := by
  rw [← measureReal_ne_zero_iff, uniformProbFin3_real_singleton]; norm_num

/-- Explicit interval probability measure on `Fin 3` with uniform left-endpoint measure
`uniformProbFin3` and width $2 / 3$ on $\emptyset$, $\{0\}$, $\{1\}$ and $0$ on all other events,
serving as a counterexample to the unguarded converse of singleton-complement superadditivity. -/
noncomputable def prop14CounterexampleFin3 (H : Set (Fin 3)) : NonemptyInterval ℝ :=
  ⟨(uniformProbFin3.real H,
      uniformProbFin3.real H + @ite ℝ (H ⊆ {0} ∨ H ⊆ {1}) (Classical.propDecidable _) (2 / 3) 0),
    le_add_of_nonneg_right (by split_ifs <;> norm_num)⟩

theorem prop14CounterexampleFin3_def (H : Set (Fin 3)) :
    (prop14CounterexampleFin3 H).toProd =
      (uniformProbFin3.real H, uniformProbFin3.real H +
        @ite ℝ (H ⊆ {0} ∨ H ⊆ {1}) (Classical.propDecidable _) (2 / 3) 0) := rfl

@[simp, grind =]
theorem prop14CounterexampleFin3_fst (H : Set (Fin 3)) :
    (prop14CounterexampleFin3 H).fst = uniformProbFin3.real H := rfl

private lemma prop14CounterexampleFin3_length (H : Set (Fin 3)) :
    (prop14CounterexampleFin3 H).length =
      @ite ℝ (H ⊆ {0} ∨ H ⊆ {1}) (Classical.propDecidable _) (2 / 3) 0 := by
  simp [NonemptyInterval.length, prop14CounterexampleFin3]

/-- `prop14CounterexampleFin3` is an interval probability measure on `Fin 3`. -/
theorem isIntervalProbMeasure_prop14CounterexampleFin3 :
    IsIntervalProbMeasure prop14CounterexampleFin3 := by
  refine ⟨fun H _ ↦ ⟨measureReal_nonneg, ?_⟩,
    ⟨uniformProbFin3, inferInstance, fun _ _ ↦ rfl⟩, fun H K _ _ hHK ↦ ?_⟩
  · change uniformProbFin3.real H + _ ≤ 1
    split_ifs with hsub
    · rcases hsub with h0 | h1
      · linarith [(measureReal_mono h0).trans (uniformProbFin3_real_singleton 0).le]
      · linarith [(measureReal_mono h1).trans (uniformProbFin3_real_singleton 1).le]
    · rw [add_zero]; exact (measureReal_mono (Set.subset_univ H)).trans probReal_univ.le
  · rw [prop14CounterexampleFin3_length, prop14CounterexampleFin3_length]
    split_ifs with hK hH hH
    · exact le_rfl
    · exact absurd (hK.imp (hHK.trans ·) (hHK.trans ·)) hH
    · norm_num
    · exact le_rfl

/-- The canonical left-endpoint probability measure of `prop14CounterexampleFin3` is
`uniformProbFin3`. -/
@[simp]
theorem leftMeasure_prop14CounterexampleFin3 :
    isIntervalProbMeasure_prop14CounterexampleFin3.leftMeasure = uniformProbFin3 :=
  IsIntervalProbMeasure.leftMeasure_eq_of_real _ fun _ _ ↦ rfl

/-- `prop14CounterexampleFin3` satisfies the singleton-complement width inequality for every
finite subset `I : Finset (Fin 3)`. -/
theorem sum_length_compl_singleton_le_prop14CounterexampleFin3 (I : Finset (Fin 3)) :
    ∑ i ∈ I, (prop14CounterexampleFin3 (Set.univ \ {i})).length ≤
      (prop14CounterexampleFin3 (Set.univ \ (I : Set (Fin 3)))).length := by
  have hzero : ∀ i : Fin 3, (prop14CounterexampleFin3 (Set.univ \ {i})).length = 0 := by
    intro i
    rw [prop14CounterexampleFin3_length]
    split_ifs with hsub
    · rcases hsub with h0 | h1 <;> fin_cases i
      · exact absurd (h0 ⟨trivial, by decide⟩ : (1 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
      · exact absurd (h0 ⟨trivial, by decide⟩ : (2 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
      · exact absurd (h0 ⟨trivial, by decide⟩ : (1 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
      · exact absurd (h1 ⟨trivial, by decide⟩ : (2 : Fin 3) ∈ ({1} : Set (Fin 3))) (by decide)
      · exact absurd (h1 ⟨trivial, by decide⟩ : (0 : Fin 3) ∈ ({1} : Set (Fin 3))) (by decide)
      · exact absurd (h1 ⟨trivial, by decide⟩ : (0 : Fin 3) ∈ ({1} : Set (Fin 3))) (by decide)
    · rfl
  rw [Finset.sum_eq_zero fun i _ ↦ hzero i]
  exact NonemptyInterval.length_nonneg _

/-- No non-increasing uncertainty family `Y` on `Fin 3` represents `prop14CounterexampleFin3` as
`intervalProbOfFamily uniformProbFin3 Y`. -/
theorem not_exists_uncertaintyFamily_prop14CounterexampleFin3 :
    ¬ ∃ Y : Set (Fin 3) → Fin 3 → ℝ, IsNonIncreasingUncertaintyFamily Y ∧
      ∀ H : Set (Fin 3), prop14CounterexampleFin3 H = intervalProbOfFamily uniformProbFin3 Y H := by
  rintro ⟨Y, hY, hQY⟩
  have hlen : ∀ H : Set (Fin 3),
      (1 / 3 : ℝ) * (Y H 0 + Y H 1 + Y H 2) = (prop14CounterexampleFin3 H).length := fun H ↦ by
    rw [hQY H, intervalProbOfFamily_length uniformProbFin3 hY .of_discrete,
      integral_fintype (hY.integrable uniformProbFin3 .of_discrete), Fin.sum_univ_three]
    simp only [smul_eq_mul, uniformProbFin3_real_singleton]; ring
  have hw (H : Set (Fin 3)) (hH : H ⊆ {0} ∨ H ⊆ {1}) :
      (prop14CounterexampleFin3 H).length = 2 / 3 := by
    rw [prop14CounterexampleFin3_length]; split_ifs; rfl
  linarith [hY.eq_zero_of_mem (H := {0}) .of_discrete (Set.mem_singleton 0),
    hY.eq_zero_of_mem (H := {1}) .of_discrete (Set.mem_singleton 1),
    (hlen {0}).trans (hw {0} (Or.inl Set.Subset.rfl)),
    (hlen {1}).trans (hw {1} (Or.inr Set.Subset.rfl)),
    (hlen ∅).trans (hw ∅ (Or.inl (Set.empty_subset _))),
    hY.le_one (H := {0}) .of_discrete 1, hY.le_one (H := {0}) .of_discrete 2,
    hY.le_one (H := {1}) .of_discrete 0, hY.le_one (H := {1}) .of_discrete 2,
    hY.antitone (H := ∅) (K := {0}) .of_discrete .of_discrete (Set.empty_subset _) 1,
    hY.antitone (H := ∅) (K := {0}) .of_discrete .of_discrete (Set.empty_subset _) 2,
    hY.antitone (H := ∅) (K := {1}) .of_discrete .of_discrete (Set.empty_subset _) 0]

end CounterexampleFin3

section CardLeTwoIff

/-- On a finite discrete measurable space $\Omega$ with `Nat.card Ω ≤ 2` whose left-endpoint
probability measure charges every singleton, an interval probability measure $Q$ arises from a
non-increasing uncertainty family if and only if the singleton-complement width superadditivity
inequality holds for all finite subsets $I \subseteq \Omega$. -/
theorem exists_uncertaintyFamily_iff_of_card_le_two
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Finite Ω]
    (hcard : Nat.card Ω ≤ 2) {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    (hpos : ∀ x : Ω, hQ.leftMeasure {x} ≠ 0) :
    (∃ Y : Set Ω → Ω → ℝ, IsNonIncreasingUncertaintyFamily Y ∧
        ∀ H : Set Ω, Q H = intervalProbOfFamily hQ.leftMeasure Y H) ↔
      ∀ I : Finset Ω, ∑ x ∈ I, (Q (Set.univ \ {x})).length ≤
        (Q (Set.univ \ (I : Set Ω))).length := by
  refine ⟨fun ⟨Y, hY, hQY⟩ I ↦ by
    simpa [← hQY] using sum_length_compl_singleton_le (P := hQ.leftMeasure) hY I, fun hsum ↦ ?_⟩
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let P := hQ.leftMeasure
  have hPpos : ∀ x : Ω, 0 < P.real {x} := fun x ↦
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr (hpos x)).symm
  let y : Ω → ℝ := fun x ↦ (Q (Set.univ \ {x})).length / P.real {x}
  have hy_Icc : ∀ x : Ω, 0 ≤ y x ∧ y x ≤ 1 := fun x ↦ by
    refine ⟨div_nonneg (NonemptyInterval.length_nonneg _) (hPpos x).le,
      (div_le_one (hPpos x)).mpr ?_⟩
    have h1 := hQ.length_le_one_sub_fst (H := Set.univ \ {x}) .of_discrete
    have h2 : P.real (Set.univ \ {x}) = 1 - P.real {x} := by
      rw [show (Set.univ \ ({x} : Set Ω)) = {x}ᶜ by ext; simp,
        probReal_compl_eq_one_sub .of_discrete]
    linarith [hQ.leftMeasure_real (H := Set.univ \ {x}) .of_discrete]
  let s : ℝ := ∑ x : Ω, (Q (Set.univ \ {x})).length
  have hs_le : s ≤ (Q ∅).length := by simpa [s] using hsum Finset.univ
  have hw0_le : (Q ∅).length ≤ 1 := by
    simpa [hQ.fst_empty] using hQ.length_le_one_sub_fst MeasurableSet.empty
  let t : ℝ := ((Q ∅).length - s) / (1 - s)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs_le) (sub_nonneg.mpr (hs_le.trans hw0_le))
  have ht₁ : t ≤ 1 := by
    by_cases hs1 : 1 - s = 0
    · simp [t, hs1]
    · exact (div_le_one (lt_of_le_of_ne (sub_nonneg.mpr (hs_le.trans hw0_le)) (Ne.symm hs1))).mpr
        (sub_le_sub_right hw0_le s)
  let Y : Set Ω → Ω → ℝ := fun H x ↦ if H = ∅ then (1 - t) * y x + t else Hᶜ.indicator y x
  have hY : IsNonIncreasingUncertaintyFamily Y := by
    refine ⟨fun _ _ ↦ Measurable.of_discrete, fun H _ x ↦ ?_, fun H _ x hx ↦ ?_,
      fun H₁ H₂ _ _ hsub x ↦ ?_⟩
    · dsimp only [Y]; split_ifs
      · exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hy_Icc x).1) ht₀,
          by nlinarith [(hy_Icc x).2]⟩
      · by_cases hx : x ∈ H
        · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
        · simpa [Set.indicator_of_mem (Set.mem_compl hx)] using hy_Icc x
    · simp [Y, Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    · dsimp only [Y]; split_ifs with h2 h1 h1
      · exact le_rfl
      · exact absurd (Set.eq_empty_of_subset hsub h2) h1
      · by_cases hx : x ∈ H₂
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hy_Icc x).1) ht₀
        · rw [Set.indicator_of_mem (Set.mem_compl hx)]; nlinarith [(hy_Icc x).2]
      · exact Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr hsub)
          (fun z ↦ (hy_Icc z).1) x
  refine ⟨Y, hY, fun H ↦ ?_⟩
  ext : 1
  refine Prod.ext (hQ.leftMeasure_real .of_discrete).symm ?_
  rw [intervalProbOfFamily_snd P hY .of_discrete, hQ.leftMeasure_real .of_discrete]
  suffices hint : ∫ x, Y H x ∂P = (Q H).length by rw [hint, NonemptyInterval.length]; ring
  rw [integral_fintype (hY.integrable P .of_discrete)]; simp only [smul_eq_mul]
  by_cases hH_empty : H = ∅
  · subst hH_empty
    have hmul : ∀ x : Ω, P.real {x} * y x = (Q (Set.univ \ {x})).length := fun x ↦
      mul_div_cancel₀ _ (hPpos x).ne'
    have hcalc : ∑ x : Ω, P.real {x} * Y ∅ x = (1 - t) * s + t * ∑ x : Ω, P.real {x} := by
      simp only [Y, ↓reduceIte, s, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by linear_combination (1 - t) * hmul x
    have hsum_P : ∑ x : Ω, P.real {x} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    rw [hcalc, hsum_P, mul_one]
    by_cases hs1 : 1 - s = 0
    · have hs_eq : s = 1 := by linarith
      have hw0_eq : (Q ∅).length = 1 := le_antisymm hw0_le (hs_eq ▸ hs_le)
      simp [t, hs_eq, hw0_eq]
    · dsimp only [t]; field_simp [hs1]; ring
  · by_cases hH_univ : H = Set.univ
    · subst hH_univ; simp [hY.apply_univ, hQ.length_univ]
    · obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hH_empty
      obtain ⟨a, ha⟩ := Set.nonempty_compl.mpr hH_univ
      have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      have huniv : ∀ z : Ω, z = a ∨ z = b := by
        intro z; by_contra! hz
        have hle : ({a, b, z} : Finset Ω).card ≤ Fintype.card Ω := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [hab, hz.1.symm]),
          Finset.card_pair hz.2.symm, ← Nat.card_eq_fintype_card] at hle
        omega
      have hH_eq : H = Set.univ \ {a} := by
        ext z; rcases huniv z with hza | hzb
        · subst z; simp [show a ∉ H from ha]
        · subst z; simp [hb, hab.symm]
      rw [hH_eq, Finset.sum_eq_single a]
      · simp only [Y, hH_eq ▸ hH_empty, ↓reduceIte]
        rw [Set.indicator_of_mem (by simp : a ∈ (Set.univ \ ({a} : Set Ω))ᶜ)]
        exact mul_div_cancel₀ _ (hPpos a).ne'
      · intro z _ hza
        rw [hY.eq_zero_of_mem (H := Set.univ \ {a}) .of_discrete ⟨Set.mem_univ z, hza⟩, mul_zero]
      · simp

end CardLeTwoIff

section RepairedAppendixConverse

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The residual weight
$r_H = \bigl(|Q(H)| - \sum_{x \in H^c} |Q(\Omega \setminus \{x\})|\bigr) / Q_l(H^c)$ from the
Appendix 9.4 converse construction (which evaluates to $0$ at `H = Set.univ` since
$Q_l(\emptyset) = 0$). -/
noncomputable def appendixResidual {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) (H : Set Ω) : ℝ :=
  ((Q H).length - ∑' x : ↑Hᶜ, (Q (Set.univ \ {x.1})).length) / hQ.leftMeasure.real Hᶜ

theorem appendixResidual_def {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) (H : Set Ω) :
    appendixResidual hQ H =
      ((Q H).length - ∑' x : ↑Hᶜ, (Q (Set.univ \ {x.1})).length) / hQ.leftMeasure.real Hᶜ := rfl

@[simp]
theorem appendixResidual_univ {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q) :
    appendixResidual hQ Set.univ = 0 := by simp [appendixResidual]

/-- The candidate uncertainty family
$Y_H(\omega) = \mathbf{1}_{H^c}(\omega)
\bigl(r_H + |Q(\Omega \setminus \{\omega\})| / Q_l(\{\omega\})\bigr)$ associated with an interval
probability measure $Q$. -/
noncomputable def appendixUncertaintyFamily {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) (H : Set Ω) (ω : Ω) : ℝ :=
  Hᶜ.indicator
    (fun ω ↦ appendixResidual hQ H + (Q (Set.univ \ {ω})).length / hQ.leftMeasure.real {ω}) ω

theorem appendixUncertaintyFamily_def {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) (H : Set Ω) (ω : Ω) :
    appendixUncertaintyFamily hQ H ω =
      Hᶜ.indicator (fun ω ↦ appendixResidual hQ H +
        (Q (Set.univ \ {ω})).length / hQ.leftMeasure.real {ω}) ω := rfl

@[simp]
theorem appendixUncertaintyFamily_apply_of_mem {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) {H : Set Ω} {ω : Ω} (hω : ω ∈ H) :
    appendixUncertaintyFamily hQ H ω = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω) _

@[simp]
theorem appendixUncertaintyFamily_apply_of_notMem {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) {H : Set Ω} {ω : Ω} (hω : ω ∉ H) :
    appendixUncertaintyFamily hQ H ω =
      appendixResidual hQ H + (Q (Set.univ \ {ω})).length / hQ.leftMeasure.real {ω} :=
  Set.indicator_of_mem (Set.mem_compl hω) _

section CountableDiscrete

variable [DiscreteMeasurableSpace Ω]

private lemma summable_compl_singleton_length {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q)
    (ha : ∀ I : Finset Ω, ∑ x ∈ I, (Q (Set.univ \ {x})).length ≤
      (Q (Set.univ \ (I : Set Ω))).length)
    (H : Set Ω) :
    Summable (fun x : ↑Hᶜ ↦ (Q (Set.univ \ {x.1})).length) ∧
      (∑' x : ↑Hᶜ, (Q (Set.univ \ {x.1})).length) ≤ (Q H).length := by
  have hbound : ∀ s : Finset ↑Hᶜ, ∑ x ∈ s, (Q (Set.univ \ {x.1})).length ≤ (Q H).length := by
    intro s
    let I : Finset Ω := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hH_sub : H ⊆ Set.univ \ (I : Set Ω) := by
      intro z hz
      refine ⟨Set.mem_univ z, ?_⟩
      simp only [I, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨⟨_, hw⟩, _, rfl⟩; exact hw hz
    exact (by simp [I] : ∑ x ∈ s, _ = ∑ y ∈ I, (Q (Set.univ \ {y})).length).trans_le
      ((ha I).trans (hQ.length_antitone .of_discrete .of_discrete hH_sub))
  have hsumm := summable_of_sum_le (fun _ ↦ NonemptyInterval.length_nonneg _) hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound⟩

/-- Under singleton-complement superadditivity, the pointwise upper bound $\le 1$, and antitonicity
of `appendixResidual` away from `Set.univ`, `appendixUncertaintyFamily hQ` is a non-increasing
uncertainty family on any discrete measurable space. -/
theorem isNonIncreasingUncertaintyFamily_appendixUncertaintyFamily
    {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    (ha : ∀ I : Finset Ω, ∑ x ∈ I, (Q (Set.univ \ {x})).length ≤
      (Q (Set.univ \ (I : Set Ω))).length)
    (hb : ∀ H : Set Ω, ∀ x ∈ Hᶜ,
      appendixResidual hQ H + (Q (Set.univ \ {x})).length / hQ.leftMeasure.real {x} ≤ 1)
    (hc : ∀ ⦃H K : Set Ω⦄, H ⊆ K → K ≠ Set.univ → appendixResidual hQ K ≤ appendixResidual hQ H) :
    IsNonIncreasingUncertaintyFamily (appendixUncertaintyFamily hQ) := by
  have hres_nonneg : ∀ H : Set Ω, 0 ≤ appendixResidual hQ H := fun H ↦
    div_nonneg (sub_nonneg.mpr (summable_compl_singleton_length hQ ha H).2) measureReal_nonneg
  refine ⟨fun _ _ ↦ Measurable.of_discrete, fun H _ ω ↦ ?_,
    fun H _ ω hω ↦ appendixUncertaintyFamily_apply_of_mem hQ hω, fun H K _ _ hHK ω ↦ ?_⟩
  · by_cases hω : ω ∈ H
    · simp [appendixUncertaintyFamily_apply_of_mem hQ hω]
    · rw [appendixUncertaintyFamily_apply_of_notMem hQ hω]
      exact ⟨add_nonneg (hres_nonneg H)
        (div_nonneg (NonemptyInterval.length_nonneg _) measureReal_nonneg),
        hb H ω (Set.mem_compl hω)⟩
  · by_cases hωK : ω ∈ K
    · rw [appendixUncertaintyFamily_apply_of_mem hQ hωK]
      by_cases hωH : ω ∈ H
      · simp [appendixUncertaintyFamily_apply_of_mem hQ hωH]
      · rw [appendixUncertaintyFamily_apply_of_notMem hQ hωH]
        exact add_nonneg (hres_nonneg H)
          (div_nonneg (NonemptyInterval.length_nonneg _) measureReal_nonneg)
    · rw [appendixUncertaintyFamily_apply_of_notMem hQ hωK,
        appendixUncertaintyFamily_apply_of_notMem hQ (fun hm ↦ hωK (hHK hm))]
      linarith [hc hHK (fun heq ↦ hωK (heq ▸ Set.mem_univ ω))]

/-- Under the repaired Appendix 9.4 hypotheses and strictly positive singleton probabilities,
`appendixUncertaintyFamily hQ` represents `Q` as
`intervalProbOfFamily hQ.leftMeasure (appendixUncertaintyFamily hQ)` on all events. -/
theorem eq_intervalProbOfFamily_appendixUncertaintyFamily [Countable Ω]
    {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    (hpos : ∀ x : Ω, hQ.leftMeasure {x} ≠ 0)
    (ha : ∀ I : Finset Ω, ∑ x ∈ I, (Q (Set.univ \ {x})).length ≤
      (Q (Set.univ \ (I : Set Ω))).length)
    (hb : ∀ H : Set Ω, ∀ x ∈ Hᶜ,
      appendixResidual hQ H + (Q (Set.univ \ {x})).length / hQ.leftMeasure.real {x} ≤ 1)
    (hc : ∀ ⦃H K : Set Ω⦄, H ⊆ K → K ≠ Set.univ → appendixResidual hQ K ≤ appendixResidual hQ H)
    (H : Set Ω) :
    Q H = intervalProbOfFamily hQ.leftMeasure (appendixUncertaintyFamily hQ) H := by
  have hY := isNonIncreasingUncertaintyFamily_appendixUncertaintyFamily hQ ha hb hc
  let P := hQ.leftMeasure
  ext : 1
  refine Prod.ext (hQ.leftMeasure_real .of_discrete).symm ?_
  rw [intervalProbOfFamily_snd P hY .of_discrete, hQ.leftMeasure_real .of_discrete]
  suffices hint : ∫ ω, appendixUncertaintyFamily hQ H ω ∂P = (Q H).length by
    rw [hint, NonemptyInterval.length]; ring
  by_cases hH_univ : H = Set.univ
  · subst hH_univ; simp [hQ.length_univ]
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hH_univ
    have hP_compl_ne : P.real Hᶜ ≠ 0 :=
      (lt_of_lt_of_le (lt_of_le_of_ne measureReal_nonneg
        ((measureReal_ne_zero_iff).mpr (hpos x₀)).symm)
        (measureReal_mono (Set.singleton_subset_iff.mpr hx₀))).ne'
    have htsum_P : (∑' x : ↑Hᶜ, P.real {x.1}) = P.real Hᶜ := by
      have h1 := setIntegral_countable (μ := P) (fun _ : Ω ↦ (1 : ℝ)) (Set.to_countable Hᶜ)
        (integrable_const (1 : ℝ)).integrableOn
      simpa only [smul_eq_mul, mul_one, setIntegral_const] using h1.symm
    have hsumm_P : Summable (fun x : ↑Hᶜ ↦ P.real {x.1}) := by
      refine summable_of_sum_le (c := P.real Set.univ) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
      let I : Finset Ω := s.map ⟨Subtype.val, Subtype.val_injective⟩
      calc
        ∑ x ∈ s, P.real {x.1} = ∑ y ∈ I, P.real {y} := by simp [I]
        _ = P.real (I : Set Ω) := sum_measureReal_singleton I
        _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
    have hfn : appendixUncertaintyFamily hQ H = Hᶜ.indicator
        (fun ω ↦ appendixResidual hQ H + (Q (Set.univ \ {ω})).length / P.real {ω}) := rfl
    have hint_on : IntegrableOn
        (fun ω ↦ appendixResidual hQ H + (Q (Set.univ \ {ω})).length / P.real {ω}) Hᶜ P := by
      have hint_Y := hY.integrable P (H := H) .of_discrete
      rwa [hfn, integrable_indicator_iff .of_discrete] at hint_Y
    change ∫ ω, (appendixUncertaintyFamily hQ H) ω ∂P = (Q H).length
    rw [hfn, integral_indicator .of_discrete,
      setIntegral_countable _ (Set.to_countable Hᶜ) hint_on]
    have hterm : (fun x : ↑Hᶜ ↦
        P.real {x.1} • (appendixResidual hQ H + (Q (Set.univ \ {x.1})).length / P.real {x.1})) =
        fun x : ↑Hᶜ ↦ P.real {x.1} * appendixResidual hQ H + (Q (Set.univ \ {x.1})).length := by
      ext x
      rw [smul_eq_mul, mul_add, mul_div_cancel₀ _ ((measureReal_ne_zero_iff).mpr (hpos x.1))]
    rw [hterm, (hsumm_P.mul_right _).tsum_add (summable_compl_singleton_length hQ ha H).1,
      tsum_mul_right, htsum_P, appendixResidual_def, mul_div_cancel₀ _ hP_compl_ne, sub_add_cancel]

end CountableDiscrete

end RepairedAppendixConverse

end SingletonComplementCharacterization

/-! ### Multi-Agent Aggregation, Global Uncertainty, and Coherence -/

section CollectionAggregation

variable {Ω : Type*} [MeasurableSpace Ω] {h : ℕ}

/-- Interval envelope
$\widetilde{Q}(H) = \bigl[\min_j P_j(H), \max_j (P_{j,\mathcal{Y}_j}(H))_r\bigr]$ aggregating a
finite non-empty collection of $(P_j, \mathcal{Y}_j)$ pairs indexed by `Fin (h + 1)`. -/
noncomputable def widetildeQ (P : Fin (h + 1) → Measure Ω)
    (Y : Fin (h + 1) → Set Ω → Ω → ℝ) (H : Set Ω) : NonemptyInterval ℝ :=
  ⟨(Finset.univ.inf' Finset.univ_nonempty fun j ↦ (P j).real H,
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (intervalProbOfFamily (P j) (Y j) H).snd),
    (Finset.inf'_le _ (Finset.mem_univ 0)).trans
      ((intervalProbOfFamily (P 0) (Y 0) H).fst_le_snd.trans
        (Finset.le_sup' (fun j ↦ (intervalProbOfFamily (P j) (Y j) H).snd)
          (Finset.mem_univ 0)))⟩

theorem widetildeQ_def (P : Fin (h + 1) → Measure Ω)
    (Y : Fin (h + 1) → Set Ω → Ω → ℝ) (H : Set Ω) :
    (widetildeQ P Y H).toProd =
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (P j).real H,
        Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (intervalProbOfFamily (P j) (Y j) H).snd) := rfl

@[simp, grind =]
theorem widetildeQ_fst (P : Fin (h + 1) → Measure Ω)
    (Y : Fin (h + 1) → Set Ω → Ω → ℝ) (H : Set Ω) :
    (widetildeQ P Y H).fst = Finset.univ.inf' Finset.univ_nonempty fun j ↦ (P j).real H := rfl

@[simp, grind =]
theorem widetildeQ_snd (P : Fin (h + 1) → Measure Ω)
    (Y : Fin (h + 1) → Set Ω → Ω → ℝ) (H : Set Ω) :
    (widetildeQ P Y H).snd =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (intervalProbOfFamily (P j) (Y j) H).snd := rfl

/-- On `Bool` with the two Dirac measures $\delta_{\mathrm{false}}$ and $\delta_{\mathrm{true}}$
and zero uncertainty families, `widetildeQ` has strictly larger width at `{false}` than at `∅`. -/
theorem widetildeQ_bool_length_empty_lt_singleton :
    (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 (∅ : Set Bool)).length <
      (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 ({false} : Set Bool)).length := by
  have hempty :
      (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 (∅ : Set Bool)).length = 0 := by
    have hfst : (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 (∅ : Set Bool)).fst = 0 := by
      rw [widetildeQ_fst]
      exact le_antisymm
        ((Finset.inf'_le (fun j : Fin 2 ↦ (Measure.dirac (j == 1)).real (∅ : Set Bool))
          (Finset.mem_univ (0 : Fin 2))).trans (by simp))
        (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ measureReal_nonneg)
    have hsnd : (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 (∅ : Set Bool)).snd = 0 := by
      rw [widetildeQ_snd]
      exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦
          by simp [intervalProbOfFamily_def])
        ((by simp [intervalProbOfFamily_def] :
          (0 : ℝ) ≤ (intervalProbOfFamily (Measure.dirac ((0 : Fin 2) == 1)) 0 ∅).snd).trans
          (Finset.le_sup' (fun j : Fin 2 ↦
            (intervalProbOfFamily (Measure.dirac (j == 1)) 0 (∅ : Set Bool)).snd)
            (Finset.mem_univ (0 : Fin 2))))
    rw [NonemptyInterval.length, hsnd, hfst, sub_zero]
  have hfalse :
      (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 ({false} : Set Bool)).length = 1 := by
    have hp1 : (Measure.dirac (((1 : Fin 2) == 1))).real ({false} : Set Bool) = 0 := by
      simp [measureReal_def]
    have hfst :
        (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 ({false} : Set Bool)).fst = 0 := by
      rw [widetildeQ_fst]
      exact le_antisymm
        ((Finset.inf'_le (fun j : Fin 2 ↦ (Measure.dirac (j == 1)).real ({false} : Set Bool))
          (Finset.mem_univ (1 : Fin 2))).trans hp1.le)
        (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ measureReal_nonneg)
    have hsnd :
        (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) 0 ({false} : Set Bool)).snd = 1 := by
      rw [widetildeQ_snd]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> simp [intervalProbOfFamily_def]
      · refine (le_of_eq ?_).trans (Finset.le_sup' (fun j : Fin 2 ↦
          (intervalProbOfFamily (Measure.dirac (j == 1)) 0 ({false} : Set Bool)).snd)
          (Finset.mem_univ (0 : Fin 2)))
        simp [intervalProbOfFamily_def]
    rw [NonemptyInterval.length, hsnd, hfst, sub_zero]
  rw [hempty, hfalse]; exact zero_lt_one

/-- On `Bool` with $P_0 = \delta_{\mathrm{false}}$, $P_1 = \delta_{\mathrm{true}}$, and $Y = 0$,
`widetildeQ P Y` is not an interval probability measure because width antitonicity fails between
`∅` and `{false}`. -/
theorem not_isIntervalProbMeasure_widetildeQ_bool :
    ¬ IsIntervalProbMeasure
      (widetildeQ (fun j : Fin 2 ↦ Measure.dirac (j == 1)) (0 : Fin 2 → Set Bool → Bool → ℝ)) :=
  fun hQ ↦ not_lt_of_ge (hQ.length_antitone MeasurableSet.empty (measurableSet_singleton false)
    (Set.empty_subset {false})) widetildeQ_bool_length_empty_lt_singleton

/-- Global partition-normalized uncertainty
$Y_H(\omega) = \mathbf{1}_{H^c}(\omega) \max_j \sum_{i=0}^\infty
\frac{\alpha_{j,i}(H)}{P_j(K_{j,i})} \mathbf{1}_{K_{j,i}}(\omega)$ associated with a finite
collection of partitioned uncertainty models. -/
noncomputable def globalUncertainty (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ)
    (H : Set Ω) (ω : Ω) : ℝ :=
  Hᶜ.indicator (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
    ∑' i : ℕ, (α j i H / (P j).real (K j i)) * (K j i).indicator 1 ω) ω

theorem globalUncertainty_def (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ)
    (H : Set Ω) (ω : Ω) :
    globalUncertainty P K α H ω =
      Hᶜ.indicator (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ∑' i : ℕ, (α j i H / (P j).real (K j i)) * (K j i).indicator 1 ω) ω := rfl

private lemma globalUncertainty_eq_sup'_partitioned (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ) (H : Set Ω) (ω : Ω) :
    globalUncertainty P K α H ω =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        partitionedUncertaintyFamily (K j) (fun i E ↦ α j i E / (P j).real (K j i)) H ω := by
  by_cases hω : ω ∈ H
  · rw [globalUncertainty_def, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
    exact (le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ (partitionedUncertaintyFamily_apply_of_mem _ _ hω).le)
      ((partitionedUncertaintyFamily_apply_of_mem (K 0)
        (fun i E ↦ α 0 i E / (P 0).real (K 0 i)) hω).symm.le.trans
        (Finset.le_sup' (fun j ↦ partitionedUncertaintyFamily (K j)
          (fun i E ↦ α j i E / (P j).real (K j i)) H ω) (Finset.mem_univ 0)))).symm
  · rw [globalUncertainty_def, Set.indicator_of_mem (Set.mem_compl hω)]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by
      rw [partitionedUncertaintyFamily_def, Set.indicator_of_mem (Set.mem_compl hω)]

private lemma measurable_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup' hs fun i ↦ f i ω := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hcons : (fun ω ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit) fun k ↦ f k ω) =
        fun ω ↦ max (f i ω) (t.sup' hne fun k ↦ f k ω) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [hcons]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Under measurable partitions $K_j$ and antitone weights $0 \le \alpha_{j,i}(H) \le P_j(K_{j,i})$,
`globalUncertainty P K α` is a non-increasing uncertainty family. -/
theorem isNonIncreasingUncertaintyFamily_globalUncertainty
    {P : Fin (h + 1) → Measure Ω}
    {K : Fin (h + 1) → ℕ → Set Ω} (hK : ∀ j, IndexedPartition (K j))
    (hmK : ∀ j i, MeasurableSet (K j i))
    {α : Fin (h + 1) → ℕ → Set Ω → ℝ}
    (hα_bounds : ∀ j i ⦃H : Set Ω⦄, MeasurableSet H →
      0 ≤ α j i H ∧ α j i H ≤ (P j).real (K j i))
    (hα_anti : ∀ j i ⦃H₁ H₂ : Set Ω⦄, MeasurableSet H₁ → MeasurableSet H₂ → H₁ ⊆ H₂ →
      α j i H₂ ≤ α j i H₁) :
    IsNonIncreasingUncertaintyFamily (globalUncertainty P K α) := by
  have hbranch : ∀ j, IsNonIncreasingUncertaintyFamily
      (partitionedUncertaintyFamily (K j) fun i E ↦ α j i E / (P j).real (K j i)) := fun j ↦
    isNonIncreasingUncertaintyFamily_partitionedUncertaintyFamily (hK j) (hmK j)
      (fun i H hH ↦ ⟨div_nonneg (hα_bounds j i hH).1 measureReal_nonneg, by
        by_cases h0 : (P j).real (K j i) = 0
        · simp [h0]
        · exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))).mpr
            (hα_bounds j i hH).2⟩)
      (fun i _ _ hH₁ hH₂ hsub ↦ div_le_div_of_nonneg_right (hα_anti j i hH₁ hH₂ hsub)
        measureReal_nonneg)
  refine ⟨fun H hH ↦ ?_, fun H hH ω ↦ ?_,
    fun H _ ω hω ↦ Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω) _,
    fun H₁ H₂ hH₁ hH₂ hsub ω ↦ ?_⟩
  · rw [funext (globalUncertainty_eq_sup'_partitioned P K α H)]
    exact measurable_finset_sup' Finset.univ_nonempty fun j _ ↦ (hbranch j).measurable hH
  · rw [globalUncertainty_eq_sup'_partitioned]
    exact ⟨((hbranch 0).nonneg hH ω).trans (Finset.le_sup'
        (fun j ↦ partitionedUncertaintyFamily (K j) (fun i E ↦ α j i E / (P j).real (K j i)) H ω)
        (Finset.mem_univ 0)),
      Finset.sup'_le _ _ fun j _ ↦ (hbranch j).le_one hH ω⟩
  · simp only [globalUncertainty_eq_sup'_partitioned]
    exact Finset.sup'_le _ _ fun j hj ↦ ((hbranch j).antitone hH₁ hH₂ hsub ω).trans
      (Finset.le_sup' (fun k ↦ partitionedUncertaintyFamily (K k)
        (fun i E ↦ α k i E / (P k).real (K k i)) H₁ ω) hj)

/-- Aggregated interval envelope
$\widehat{Q}(H) = \bigl[\min_j P_j(H), \max_j \bigl(P_j(H) + \mathbb{E}^{P_j}[Y_H]\bigr)\bigr]$
formed using the common global uncertainty family `globalUncertainty P K α`. -/
noncomputable def widehatQ (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ)
    (H : Set Ω) : NonemptyInterval ℝ :=
  widetildeQ P (fun _ ↦ globalUncertainty P K α) H

theorem widehatQ_def (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ) (H : Set Ω) :
    widehatQ P K α H = widetildeQ P (fun _ ↦ globalUncertainty P K α) H := rfl

@[simp, grind =]
theorem widehatQ_fst (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ) (H : Set Ω) :
    (widehatQ P K α H).fst = Finset.univ.inf' Finset.univ_nonempty fun j ↦ (P j).real H := rfl

@[simp, grind =]
theorem widehatQ_snd (P : Fin (h + 1) → Measure Ω)
    (K : Fin (h + 1) → ℕ → Set Ω) (α : Fin (h + 1) → ℕ → Set Ω → ℝ) (H : Set Ω) :
    (widehatQ P K α H).snd = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      (intervalProbOfFamily (P j) (globalUncertainty P K α) H).snd := rfl

/-- For every measurable event $H$, the individual-family interval envelope $\widetilde{Q}(H)$ is
contained in the global-uncertainty interval envelope $\widehat{Q}(H)$. -/
theorem widetildeQ_coe_subset_widehatQ
    {P : Fin (h + 1) → Measure Ω} [∀ j, IsProbabilityMeasure (P j)]
    {K : Fin (h + 1) → ℕ → Set Ω} (hK : ∀ j, IndexedPartition (K j))
    (hmK : ∀ j i, MeasurableSet (K j i)) (hPK : ∀ j i, P j (K j i) ≠ 0)
    {α : Fin (h + 1) → ℕ → Set Ω → ℝ}
    (hα_bounds : ∀ j i ⦃H : Set Ω⦄, MeasurableSet H →
      0 ≤ α j i H ∧ α j i H ≤ (P j).real (K j i))
    (hα_anti : ∀ j i ⦃H₁ H₂ : Set Ω⦄, MeasurableSet H₁ → MeasurableSet H₂ → H₁ ⊆ H₂ →
      α j i H₂ ≤ α j i H₁)
    {H : Set Ω} (hH : MeasurableSet H) :
    (widetildeQ P (fun j ↦ partitionedUncertaintyFamily (K j) (α j)) H : Set ℝ) ⊆
      (widehatQ P K α H : Set ℝ) := by
  have hY_glob := isNonIncreasingUncertaintyFamily_globalUncertainty hK hmK hα_bounds hα_anti
  have hY_part : ∀ j, IsNonIncreasingUncertaintyFamily (partitionedUncertaintyFamily (K j) (α j)) :=
    fun j ↦ isNonIncreasingUncertaintyFamily_partitionedUncertaintyFamily (hK j) (hmK j)
      (fun i E hE ↦ ⟨(hα_bounds j i hE).1, (hα_bounds j i hE).2.trans
        ((measureReal_mono (Set.subset_univ _)).trans probReal_univ.le)⟩) (hα_anti j)
  refine Set.Icc_subset_Icc le_rfl (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_)
  refine le_trans ?_
    (Finset.le_sup' (fun k ↦ (intervalProbOfFamily (P k) (globalUncertainty P K α) H).snd) hj)
  rw [intervalProbOfFamily_snd (P j) (hY_part j) hH, intervalProbOfFamily_snd (P j) hY_glob hH]
  refine add_le_add_right
    (integral_mono ((hY_part j).integrable (P j) hH) (hY_glob.integrable (P j) hH) fun ω ↦ ?_) _
  by_cases hω : ω ∈ H
  · rw [partitionedUncertaintyFamily_apply_of_mem _ _ hω]; exact hY_glob.nonneg hH ω
  · rw [partitionedUncertaintyFamily_apply_of_notMem (hK j) (α j) hω,
      globalUncertainty_eq_sup'_partitioned]
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ partitionedUncertaintyFamily (K k)
      (fun i E ↦ α k i E / (P k).real (K k i)) H ω) hj)
    rw [partitionedUncertaintyFamily_apply_of_notMem (hK j) _ hω]
    let i₀ := (hK j).index ω
    have hpos : 0 < (P j).real (K j i₀) :=
      lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr (hPK j i₀)).symm
    have hle1 : (P j).real (K j i₀) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
    exact (le_div_iff₀ hpos).mpr
      ((mul_le_mul_of_nonneg_left hle1 (hα_bounds j i₀ hH).1).trans_eq (mul_one _))

/-- Coherence index $\delta(H) = \max_j \bigl(1 - |Q_j(H)| / \mathbb{E}^{P_j}[Y_H]\bigr)$ measuring
the discrepancy between individual interval widths $|Q_j(H)|$ and expected global uncertainty
$\mathbb{E}^{P_j}[Y_H]$. -/
noncomputable def coherenceDelta (P : Fin (h + 1) → Measure Ω)
    (Q : Fin (h + 1) → Set Ω → NonemptyInterval ℝ) (Y : Set Ω → Ω → ℝ) (H : Set Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ 1 - (Q j H).length / ∫ ω, Y H ω ∂(P j)

theorem coherenceDelta_def (P : Fin (h + 1) → Measure Ω)
    (Q : Fin (h + 1) → Set Ω → NonemptyInterval ℝ) (Y : Set Ω → Ω → ℝ) (H : Set Ω) :
    coherenceDelta P Q Y H =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ 1 - (Q j H).length / ∫ ω, Y H ω ∂(P j) := rfl

/-- For any non-increasing uncertainty family $Y$ and measurable event $H$, the coherence index
`coherenceDelta P Q Y H` is at most $1$. -/
theorem coherenceDelta_le_one (P : Fin (h + 1) → Measure Ω)
    (Q : Fin (h + 1) → Set Ω → NonemptyInterval ℝ) {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H) :
    coherenceDelta P Q Y H ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
    sub_le_self 1
      (div_nonneg (NonemptyInterval.length_nonneg (Q j H)) (integral_nonneg (hY.nonneg hH)))

end CollectionAggregation

end Papers.arxiv_2402_02556
