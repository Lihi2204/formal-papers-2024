/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Random Walks with Positive Drift (`arXiv:2407.06903`)

Formalization of Section 2 (`\label{sec1}`) of Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`arXiv:2407.06903`). For an i.i.d. real-valued increment sequence `(Xₙ)` with positive drift
`0 < ∫ ω, X 0 ω ∂P`, the strong law of large numbers implies that the partial-sum walk `(Sₙ)`
attains its infimum at `S₀ = 0` (equivalently, stays nonnegative at all times) with strictly
positive probability. Specializing to `ℤ`-valued increments yields the positive-probability
nonnegativity lemma used for left-continuous random walks on `ℤ`.

## Main declarations

- `Papers.«arxiv-2407.06903».realWalk` — the partial-sum random walk `∑ j ∈ Finset.range n, X j ω`
  (with `realWalk_def`, `realWalk_zero`, `realWalk_succ`, `realWalk_add`, `measurable_realWalk`,
  `isLeast_range_realWalk_zero_iff`).
- `Papers.«arxiv-2407.06903».lemma_drift_nonneg` — positive probability that `realWalk` stays
  nonnegative at all times under positive drift.
- `Papers.«arxiv-2407.06903».lemma_drift` — positive probability that the infimum of `realWalk` is
  attained at time `0` under positive drift.
- `Papers.«arxiv-2407.06903».lemma_drift_int` — specialization to `ℤ`-valued i.i.d. increments with
  positive real mean.

## Source correspondence

- Section 2 (`\label{sec1}`), Lemma `\label{drift}`, and the integer-valued specialization remark
  in `left-continuous_RW.tex` (lines 148–167).
-/

public section

namespace Papers.arxiv_2407_06903

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The partial-sum random walk `Sₙ = ∑ j < n, Xⱼ` associated with a real-valued increment
sequence `X`. -/
def realWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, X j ω

/-- Definitional expansion of `realWalk` as a finite sum over `Finset.range n`. -/
theorem realWalk_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    realWalk X n ω = ∑ j ∈ Finset.range n, X j ω := by
  rfl

@[simp, grind =]
theorem realWalk_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    realWalk X 0 ω = 0 := by
  simp [realWalk_def]

@[simp, grind =]
theorem realWalk_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    realWalk X (n + 1) ω = realWalk X n ω + X n ω := by
  simp [realWalk_def, Finset.sum_range_succ]

/-- Splitting `realWalk X (n + m)` into the prefix up to `n` and the shifted walk of length `m`
starting at index `n`. -/
theorem realWalk_add {Ω : Type*} (X : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    realWalk X (n + m) ω = realWalk X n ω + realWalk (fun j ↦ X (n + j)) m ω := by
  simp [realWalk_def, Finset.sum_range_add]

/-- Each step `realWalk X n` is measurable when every increment `X k` is measurable. -/
@[fun_prop]
theorem measurable_realWalk {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (realWalk X n) := by
  rw [funext (realWalk_def X n)]
  exact Finset.measurable_sum (Finset.range n) fun j _ ↦ hX j

/-- The infimum of `realWalk X · ω` is attained at `0` if and only if the walk stays nonnegative
at all times. -/
theorem isLeast_range_realWalk_zero_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsLeast (Set.range fun n ↦ realWalk X n ω) (realWalk X 0 ω) ↔
      ∀ n : ℕ, 0 ≤ realWalk X n ω := by
  constructor
  · intro h n
    simpa only [realWalk_zero] using h.2 ⟨n, rfl⟩
  · intro h
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [realWalk_zero] using h n

/-- Almost surely, a positively drifting i.i.d. real sequence eventually has nonnegative partial
sums. -/
private lemma ae_eventually_nonneg_realWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hdrift : 0 < ∫ ω, X 0 ω ∂P) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ realWalk X n ω := by
  have hint : Integrable (X 0) P := Integrable.of_integral_ne_zero hdrift.ne'
  have hsl := strong_law_ae X hint (fun _ _ hij ↦ hindep.indepFun hij) hident
  filter_upwards [hsl] with ω hω
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hω.eventually (Ioi_mem_nhds hdrift))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hpos : 0 < (n : ℝ)⁻¹ * realWalk X n ω := by
    simpa only [smul_eq_mul, realWalk_def] using hn₀ n hn
  exact (pos_of_mul_pos_right hpos (by positivity)).le

/-- From eventual nonnegativity of `realWalk X`, some deterministic time `n₀` has positive
probability of nonnegativity from `n₀` onward. -/
private lemma exists_nat_measure_forall_ge_nonneg_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hdrift : 0 < ∫ ω, X 0 ω ∂P) :
    ∃ n₀ : ℕ, P {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω} ≠ 0 := by
  have := hindep.isProbabilityMeasure
  have hae := ae_eventually_nonneg_realWalk X hindep hident hdrift
  have hset : (⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω})ᶜ =
      {ω | ¬∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ realWalk X n ω} := by
    ext ω
    simp
  have hnull : P (⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω})ᶜ = 0 := by
    rw [hset]
    exact ae_iff.1 hae
  by_contra! hzero
  have hUnion : P (⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω}) = 0 :=
    measure_iUnion_null_iff.2 hzero
  have huniv : P Set.univ ≤ 0 := by
    calc
      P Set.univ = P ((⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω}) ∪
          (⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω})ᶜ) := by rw [Set.union_compl_self]
      _ ≤ P (⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω}) +
          P (⋃ n₀ : ℕ, {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω})ᶜ := measure_union_le _ _
      _ = 0 := by rw [hUnion, hnull, zero_add]
  simp at huniv

/-- If `realWalk X n ω ≥ 0` for all `n ≥ n₀`, then minimizing `realWalk X · ω` on `0..n₀`
produces `n₁ ≤ n₀` from which all shifted partial sums are nonnegative. -/
private lemma exists_shift_nonneg_of_forall_ge_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n₀ : ℕ)
    {ω : Ω} (hω : ∀ n ≥ n₀, 0 ≤ realWalk X n ω) :
    ∃ n₁ ∈ Finset.range (n₀ + 1), ∀ m : ℕ, 0 ≤ realWalk (fun j ↦ X (n₁ + j)) m ω := by
  obtain ⟨n₁, hn₁, hmin⟩ := Finset.exists_min_image (Finset.range (n₀ + 1))
    (fun i ↦ realWalk X i ω) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n₀)⟩
  refine ⟨n₁, hn₁, fun m ↦ ?_⟩
  have hle : realWalk X n₁ ω ≤ realWalk X (n₁ + m) ω := by
    by_cases hm : n₁ + m < n₀ + 1
    · exact hmin (n₁ + m) (Finset.mem_range.2 hm)
    · have hn₁0 : realWalk X n₁ ω ≤ 0 := by
        simpa only [realWalk_zero] using hmin 0 (Finset.mem_range.2 (Nat.zero_lt_succ n₀))
      exact hn₁0.trans (hω (n₁ + m) (by omega))
  linarith [realWalk_add X n₁ m ω]

/-- Shifting an i.i.d. sequence by `n₁` preserves the measure of the event that the walk stays
nonnegative at all times. -/
private lemma measure_nonneg_realWalk_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (n₁ : ℕ) :
    P {ω | ∀ m : ℕ, 0 ≤ realWalk (fun j ↦ X (n₁ + j)) m ω} =
      P {ω | ∀ m : ℕ, 0 ≤ realWalk X m ω} := by
  let S : Set (ℕ → ℝ) := {w | ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range m, w j}
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ m : ℕ, {w : ℕ → ℝ | 0 ≤ ∑ j ∈ Finset.range m, w j} := by
      ext w
      simp [S]
    rw [hEq]
    refine MeasurableSet.iInter fun m ↦ ?_
    exact measurableSet_le measurable_const
      (Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_pi_apply j)
  have hmeasX : Measurable (fun ω j ↦ X j ω) := measurable_pi_iff.2 hXm
  have hmeasShift : Measurable (fun ω j ↦ X (n₁ + j) ω) :=
    measurable_pi_iff.2 fun j ↦ hXm (n₁ + j)
  have hpreX : {ω | ∀ m : ℕ, 0 ≤ realWalk X m ω} = (fun ω j ↦ X j ω) ⁻¹' S := by
    ext ω
    simp [S, realWalk_def]
  have hpreShift : {ω | ∀ m : ℕ, 0 ≤ realWalk (fun j ↦ X (n₁ + j)) m ω} =
      (fun ω j ↦ X (n₁ + j) ω) ⁻¹' S := by
    ext ω
    simp [S, realWalk_def]
  have hmapShift : P.map (fun ω j ↦ X (n₁ + j) ω) =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (X 0)) := by
    have hindepShift : iIndepFun (fun j ω ↦ X (n₁ + j) ω) P :=
      hindep.precomp (fun _ _ h ↦ Nat.add_left_cancel h)
    rw [hindepShift.map_fun_eq_infinitePi_map (fun j ↦ hXm (n₁ + j))]
    congr 1
    funext j
    exact (hident (n₁ + j)).map_eq
  have hmapX : P.map (fun ω j ↦ X j ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (X 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hXm]
    congr 1
    funext j
    exact (hident j).map_eq
  rw [hpreShift, hpreX, ← Measure.map_apply hmeasShift hS, ← Measure.map_apply hmeasX hS,
    hmapShift, hmapX]

/-- An i.i.d. real-valued random walk with positive mean stays nonnegative at all times with
strictly positive probability. -/
theorem lemma_drift_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℝ)
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hdrift : 0 < ∫ ω, X 0 ω ∂P) :
    0 < P.real {ω | ∀ n : ℕ, 0 ≤ realWalk X n ω} := by
  have := hindep.isProbabilityMeasure
  obtain ⟨n₀, hn₀⟩ := exists_nat_measure_forall_ge_nonneg_pos X hindep hident hdrift
  have hsub : {ω | ∀ n ≥ n₀, 0 ≤ realWalk X n ω} ⊆
      ⋃ n₁ ∈ Finset.range (n₀ + 1), {ω | ∀ m : ℕ, 0 ≤ realWalk (fun j ↦ X (n₁ + j)) m ω} := by
    intro ω hω
    obtain ⟨n₁, hn₁, hm⟩ := exists_shift_nonneg_of_forall_ge_nonneg X n₀ hω
    exact Set.mem_iUnion₂.2 ⟨n₁, hn₁, hm⟩
  have hUnionNe : P (⋃ n₁ ∈ Finset.range (n₀ + 1),
      {ω | ∀ m : ℕ, 0 ≤ realWalk (fun j ↦ X (n₁ + j)) m ω}) ≠ 0 :=
    fun hzero ↦ hn₀ (measure_mono_null hsub hzero)
  have hmem : ∃ n₁ ∈ Finset.range (n₀ + 1),
      P {ω | ∀ m : ℕ, 0 ≤ realWalk (fun j ↦ X (n₁ + j)) m ω} ≠ 0 := by
    by_contra! hzero
    exact hUnionNe ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 hzero)
  obtain ⟨n₁, _, hn₁⟩ := hmem
  rw [measure_nonneg_realWalk_shift X hXm hindep hident n₁] at hn₁
  exact lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top P _)).2 hn₁).symm

/-- For an i.i.d. sequence `(Xₙ)` with positive mean `0 < ∫ ω, X 0 ω ∂P`, the infimum of the
random walk `realWalk X` is attained at time `0` with strictly positive probability. -/
theorem lemma_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℝ)
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hdrift : 0 < ∫ ω, X 0 ω ∂P) :
    0 < P.real {ω | IsLeast (Set.range fun n ↦ realWalk X n ω) (realWalk X 0 ω)} := by
  have hset : {ω | IsLeast (Set.range fun n ↦ realWalk X n ω) (realWalk X 0 ω)} =
      {ω | ∀ n : ℕ, 0 ≤ realWalk X n ω} := by
    ext ω
    exact isLeast_range_realWalk_zero_iff X ω
  rw [hset]
  exact lemma_drift_nonneg X hXm hindep hident hdrift

/-- Integer-valued specialization of `lemma_drift`: for an i.i.d. sequence `(Xₙ)` of `ℤ`-valued
random variables with positive real mean `0 < ∫ ω, (X 0 ω : ℝ) ∂P`, the walk stays nonnegative at
all times with strictly positive probability. -/
theorem lemma_drift_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℤ)
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    0 < P.real {ω | ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range n, X j ω} := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ (X n ω : ℝ)
  have hcast : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  have hdrift' := lemma_drift Y (fun n ↦ hcast.comp (hXm n))
    (hindep.comp (fun _ ↦ ((↑) : ℤ → ℝ)) (fun _ ↦ hcast))
    (fun n ↦ (hident n).comp hcast) hdrift
  have hset : {ω | IsLeast (Set.range fun n ↦ realWalk Y n ω) (realWalk Y 0 ω)} =
      {ω | ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range n, X j ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isLeast_range_realWalk_zero_iff]
    refine forall_congr' fun n ↦ ?_
    simp only [Y, realWalk_def, ← Int.cast_sum]
    norm_cast
  rwa [← hset]

end

end Papers.arxiv_2407_06903
