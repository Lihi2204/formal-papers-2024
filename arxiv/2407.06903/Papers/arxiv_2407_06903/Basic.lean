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

public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.MarkovChain.RandomWalk

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Foundations of Left-Continuous Random Walks on `ℤ` (`arXiv:2407.06903`)

Foundational definitions, step-increment probability generating functions, hitting times and parity
predicates, the hitting/return probabilities, the canonical Markov path-law bridge, and
deterministic left-continuous path decomposition lemmas for Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, `arXiv:2407.06903`).

## Main declarations

* Random walk partial sums: `walkFrom`, `walkSum`, `measurable_walkFrom`, `measurable_walkSum`.
* Step masses, generating function, and left-continuity: `stepProb`, `stepGenFun`,
  `summable_norm_stepProb_mul_zpow`, `stepGenFun_eq_div_add_tsum`, `stepGenFun_eq_pgf_div`,
  `stepGenFun_one_eq_one`, `IsLeftContinuous`.
* Hitting times, parity, and stopping-time measurability: `hittingNegOne`, `returnZeroPos`,
  `IsEvenTime`, `IsOddTime`, `isStoppingTime_hittingAfter_singleton_piLE`,
  `measurableSet_stopping_eq`, `measurableSet_stopping_isOddTime`,
  `measurableSet_stopping_isEvenTime`.
* Hitting/return probabilities and `HasLaw` transport: `rhoProb`, `rhoOddProb`, `sigmaProb`,
  `tauProb`, `tauOddProb`, `stepProb_neg_one_le_rhoProb`.
* Canonical Markov path law: `walkLaw`, `walkFrom_hasLaw_walkLaw`, `walkLaw_map_add`,
  `walkLaw_ae_neg_one_le_step`.
* Deterministic path decomposition: `exists_eq_of_le_of_le_of_neg_one_le_step`,
  `nonneg_of_lt_hittingAfter_neg_one`, `exists_hittingAfter_neg_one_eq_of_lt_zero`,
  `hittingAfter_eq_add_of_hittingAfter_sub_one_eq`, `hittingAfter_ne_top_iff_sub_one`,
  `returnZeroPos_eq_one_add_hittingAfter_shift`, `returnZeroPos_lt_hittingNegOne_iff_shift`,
  `leftContinuous_start_zero_trichotomy`.

## Source correspondence

* Definition 1 (`left-continuous_RW.tex`, lines 128--134): `IsLeftContinuous`, `stepProb`,
  `stepGenFun`, `summable_norm_stepProb_mul_zpow`, `stepGenFun_eq_div_add_tsum`,
  `stepGenFun_eq_pgf_div`, `stepGenFun_one_eq_one`.
* Section 3, eq. `\label{probs}` (`left-continuous_RW.tex`, lines 170--185): `hittingNegOne`,
  `returnZeroPos`, `rhoProb`, `rhoOddProb`, `sigmaProb`, `tauProb`, `tauOddProb`.
* Proofs of Lemma `\label{calc}` and Theorem `\label{skipfree}` (`left-continuous_RW.tex`,
  lines 214--219, 236--245): `exists_eq_of_le_of_le_of_neg_one_le_step`,
  `hittingAfter_eq_add_of_hittingAfter_sub_one_eq`, `leftContinuous_start_zero_trichotomy`,
  `walkLaw_map_add`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

section WalkSums

variable {Ω : Type*}

/-- Partial sums of a `ℤ`-valued increment sequence `X` starting from initial state `k`. -/
def walkFrom (X : ℕ → Ω → ℤ) (k : ℤ) (n : ℕ) (ω : Ω) : ℤ := k + ∑ j ∈ Finset.range n, X j ω

/-- Definitional expansion of `walkFrom`. -/
theorem walkFrom_def (X : ℕ → Ω → ℤ) (k : ℤ) (n : ℕ) (ω : Ω) :
    walkFrom X k n ω = k + ∑ j ∈ Finset.range n, X j ω := (rfl)
@[simp, grind =] theorem walkFrom_zero (X : ℕ → Ω → ℤ) (k : ℤ) (ω : Ω) :
    walkFrom X k 0 ω = k := by simp [walkFrom_def]
@[simp, grind =] theorem walkFrom_succ (X : ℕ → Ω → ℤ) (k : ℤ) (n : ℕ) (ω : Ω) :
    walkFrom X k (n + 1) ω = walkFrom X k n ω + X n ω := by
  simp [walkFrom_def, Finset.sum_range_succ, add_assoc]

/-- Splitting `walkFrom` across a sum of step counts `m + n`. -/
theorem walkFrom_add (X : ℕ → Ω → ℤ) (k : ℤ) (m n : ℕ) (ω : Ω) :
    walkFrom X k (m + n) ω = walkFrom (fun j ↦ X (m + j)) (walkFrom X k m ω) n ω := by
  simp [walkFrom_def, Finset.sum_range_add, add_assoc]

/-- Measurability of `walkFrom` when every increment is measurable. -/
theorem measurable_walkFrom [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n, Measurable (X n)) (k : ℤ) (n : ℕ) : Measurable (walkFrom X k n) := by
  have hsum : Measurable (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) :=
    Finset.measurable_sum _ fun j _ ↦ hX j
  rw [show walkFrom X k n = fun ω ↦ k + ∑ j ∈ Finset.range n, X j ω from
    funext (walkFrom_def X k n)]; exact hsum.const_add k

/-- Partial sums of a `ℤ`-valued increment sequence `X` starting from `0`. -/
def walkSum (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ := walkFrom X 0 n ω
theorem walkSum_def (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : walkSum X n ω = walkFrom X 0 n ω := (rfl)
@[simp, grind =] theorem walkSum_zero (X : ℕ → Ω → ℤ) (ω : Ω) :
    walkSum X 0 ω = 0 := by simp [walkSum_def]
@[simp, grind =] theorem walkSum_succ (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    walkSum X (n + 1) ω = walkSum X n ω + X n ω := by simp [walkSum_def]

/-- Splitting `walkSum` across a sum of step counts `m + n`. -/
theorem walkSum_add (X : ℕ → Ω → ℤ) (m n : ℕ) (ω : Ω) :
    walkSum X (m + n) ω = walkSum X m ω + walkSum (fun j ↦ X (m + j)) n ω := by
  simp [walkSum_def, walkFrom_def, Finset.sum_range_add]

/-- Measurability of `walkSum` when every increment is measurable. -/
theorem measurable_walkSum [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (walkSum X n) := measurable_walkFrom hX 0 n

end WalkSums

section StepDistribution

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probability mass `P(Y = k)` of an integer-valued random variable `Y`. -/
noncomputable def stepProb (P : Measure Ω) (Y : Ω → ℤ) (k : ℤ) : ℝ := P.real {ω | Y ω = k}
theorem stepProb_def (P : Measure Ω) (Y : Ω → ℤ) (k : ℤ) :
    stepProb P Y k = P.real {ω | Y ω = k} := (rfl)
theorem stepProb_nonneg (P : Measure Ω) (Y : Ω → ℤ) (k : ℤ) : 0 ≤ stepProb P Y k :=
  stepProb_def P Y k ▸ measureReal_nonneg
theorem stepProb_le_one (P : Measure Ω) [IsZeroOrProbabilityMeasure P] (Y : Ω → ℤ) (k : ℤ) :
    stepProb P Y k ≤ 1 := stepProb_def P Y k ▸ measureReal_le_one

/-- `stepProb` equals the singleton mass of the pushforward measure `P.map Y`. -/
theorem stepProb_eq_measureReal_map {P : Measure Ω} {Y : Ω → ℤ} (hY : AEMeasurable Y P) (k : ℤ) :
    stepProb P Y k = (P.map Y).real {k} := by
  rw [stepProb_def, map_measureReal_apply_of_aemeasurable hY (measurableSet_singleton k)]; rfl

/-- Identically distributed random variables have equal `stepProb` masses. -/
theorem stepProb_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {Y : Ω → ℤ} {Z : Ω' → ℤ}
    (h : IdentDistrib Y Z P Q) (k : ℤ) : stepProb P Y k = stepProb Q Z k := by
  rw [stepProb_eq_measureReal_map h.aemeasurable_fst k,
    stepProb_eq_measureReal_map h.aemeasurable_snd k, h.map_eq]

omit [MeasurableSpace Ω] in
private lemma disjoint_fibers_int_sub_one (Y : Ω → ℤ) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ {ω | Y ω = (k : ℤ) - 1}) := by
  intro m n hmn; refine Set.disjoint_left.2 fun ω hm hn ↦ hmn ?_
  simp only [Set.mem_ofPred_eq] at hm hn; omega

/-- Under a probability measure, if `Y ≥ -1` almost surely, the shifted step probabilities
`stepProb P Y (k - 1)` for `k : ℕ` sum to `1`. -/
theorem hasSum_stepProb_of_ae_neg_one_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (hge : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) :
    HasSum (fun k : ℕ ↦ stepProb P Y ((k : ℤ) - 1)) 1 := by
  have hm : ∀ k : ℕ, MeasurableSet {ω | Y ω = (k : ℤ) - 1} :=
    fun k ↦ (measurableSet_singleton _).preimage hY
  have hunion : (⋃ k : ℕ, {ω | Y ω = (k : ℤ) - 1}) = {ω | (-1 : ℤ) ≤ Y ω} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ ⟨(Y ω + 1).toNat, by omega⟩⟩
  have hm_ici : MeasurableSet {ω | (-1 : ℤ) ≤ Y ω} :=
    (measurableSet_Ici : MeasurableSet (Set.Ici (-1 : ℤ))).preimage hY
  have hcompl : P {ω | (-1 : ℤ) ≤ Y ω}ᶜ = 0 := ae_iff.1 hge
  have hadd := measure_add_measure_compl (μ := P) hm_ici
  rw [measure_univ, hcompl, add_zero] at hadd
  have htsum_enn : (∑' k : ℕ, P {ω | Y ω = (k : ℤ) - 1}) = 1 := by
    rw [← measure_iUnion (disjoint_fibers_int_sub_one Y) hm, hunion, hadd]
  have hsum := ENNReal.hasSum_toReal (htsum_enn ▸ ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _), htsum_enn, ENNReal.toReal_one] at hsum
  simpa only [stepProb_def, measureReal_def] using hsum

/-- Under a probability measure, if `Y ≥ -1` almost surely, `∑' k : ℕ, stepProb P Y (k - 1) = 1`. -/
theorem tsum_stepProb_of_ae_neg_one_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (hge : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) :
    ∑' k : ℕ, stepProb P Y ((k : ℤ) - 1) = 1 := (hasSum_stepProb_of_ae_neg_one_le hY hge).tsum_eq

end StepDistribution

section GeneratingFunction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The step-increment probability generating function `g(x) = ∑_{k ≥ -1} p_k x^k`, indexed by
`k : ℕ` via `k ↦ (k : ℤ) - 1`. -/
noncomputable def stepGenFun (P : Measure Ω) (Y : Ω → ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, stepProb P Y ((k : ℤ) - 1) * x ^ ((k : ℤ) - 1)

/-- Definitional formula for `stepGenFun`. -/
theorem stepGenFun_def (P : Measure Ω) (Y : Ω → ℤ) (x : ℝ) :
    stepGenFun P Y x = ∑' k : ℕ, stepProb P Y ((k : ℤ) - 1) * x ^ ((k : ℤ) - 1) := (rfl)

private lemma summable_stepProb_nat (P : Measure Ω) [IsFiniteMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) : Summable (fun k : ℕ ↦ stepProb P Y ((k : ℤ) - 1)) := by
  have hm : ∀ k : ℕ, MeasurableSet {ω | Y ω = (k : ℤ) - 1} :=
    fun k ↦ (measurableSet_singleton _).preimage hY
  have hsum_ne : (∑' k : ℕ, P {ω | Y ω = (k : ℤ) - 1}) ≠ ⊤ := by
    rw [← measure_iUnion (disjoint_fibers_int_sub_one Y) hm]; exact measure_ne_top P _
  simpa only [stepProb_def, measureReal_def] using ENNReal.summable_toReal hsum_ne

/-- Absolute convergence of `stepGenFun P Y x` for all `x ∈ [-1, 0) ∪ (0, 1]`. -/
theorem summable_norm_stepProb_mul_zpow {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    Summable (fun k : ℕ ↦ ‖stepProb P Y ((k : ℤ) - 1) * x ^ ((k : ℤ) - 1)‖) := by
  refine ((summable_stepProb_nat P hY).mul_right |x|⁻¹).of_nonneg_of_le
    (fun k ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (stepProb_nonneg P Y _), Real.norm_eq_abs,
    abs_zpow]
  refine mul_le_mul_of_nonneg_left ?_ (stepProb_nonneg P Y _)
  cases k with
  | zero => simp
  | succ m =>
    have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    exact (pow_le_one₀ (abs_nonneg x) hx1).trans ((one_le_inv₀ (abs_pos.2 hx0)).2 hx1)

/-- Summability of the series defining `stepGenFun P Y x` for `x ∈ [-1, 0) ∪ (0, 1]`. -/
theorem summable_stepProb_mul_zpow {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    Summable (fun k : ℕ ↦ stepProb P Y ((k : ℤ) - 1) * x ^ ((k : ℤ) - 1)) :=
  (summable_norm_stepProb_mul_zpow hY hx0 hx1).of_norm

/-- Expansion of `stepGenFun P Y x` separating `p_{-1} / x` from the nonnegative power series
on `[-1, 0) ∪ (0, 1]`. -/
theorem stepGenFun_eq_div_add_tsum {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    stepGenFun P Y x = stepProb P Y (-1) / x + ∑' k : ℕ, stepProb P Y k * x ^ k := by
  rw [stepGenFun_def, (summable_stepProb_mul_zpow hY hx0 hx1).tsum_eq_zero_add]
  congr 1
  · simp [div_eq_mul_inv]
  · refine tsum_congr fun k ↦ ?_
    have hexp : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]

/-- Relating `stepGenFun P Y x` to the TauCeti probability generating function of `(Y + 1).toNat`
divided by `x` on `[-1, 0) ∪ (0, 1]`. -/
theorem stepGenFun_eq_pgf_div (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℤ}
    (hY : Measurable Y) (hge : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    stepGenFun P Y x = TauCeti.Probability.pgf (fun ω ↦ (Y ω + 1).toNat) P x / x := by
  let Z : Ω → ℕ := fun ω ↦ (Y ω + 1).toNat
  have hZ : Measurable Z :=
    (Measurable.of_discrete : Measurable fun z : ℤ ↦ (z + 1).toNat).comp hY
  have hmap : TauCeti.Probability.pgf Z P x = TauCeti.Probability.pgf id (P.map Z) x :=
    (TauCeti.Probability.pgf_map hZ.aemeasurable x).symm
  have hprob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 ‹_›
  rw [hmap, TauCeti.Probability.pgf_eq_tsum (P.map Z) hx1, div_eq_mul_inv, ← tsum_mul_right,
    stepGenFun_def]
  refine tsum_congr fun k ↦ ?_
  have hmass : (P.map Z).real {k} = stepProb P Y ((k : ℤ) - 1) := by
    rw [map_measureReal_apply hZ (measurableSet_singleton k), stepProb_def]
    refine measureReal_congr ?_; filter_upwards [hge] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Z]
    have hnn : 0 ≤ Y ω + 1 := by omega
    rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnn]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hmass, mul_assoc]; congr 1
  rw [← zpow_natCast x k, ← zpow_neg_one x, ← zpow_add₀ hx0]; ring_nf

/-- Under a probability measure with `Y ≥ -1` almost surely, `stepGenFun P Y 1 = 1`. -/
theorem stepGenFun_one_eq_one (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℤ}
    (hY : Measurable Y) (hge : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ Y ω) : stepGenFun P Y 1 = 1 := by
  rw [stepGenFun_eq_pgf_div P hY hge one_ne_zero (by norm_num),
    TauCeti.Probability.pgf_one, probReal_univ, div_one]

/-- An i.i.d. `ℤ`-valued increment sequence `X` on `(Ω, P)` is *left-continuous* (skip-free to the
left) if its increments are almost surely bounded below by `-1`. -/
def IsLeftContinuous (P : Measure Ω) (X : ℕ → Ω → ℤ) : Prop :=
  (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
    (∀ n, IdentDistrib (X n) (X 0) P P) ∧ (∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)

/-- Definitional equivalence for `IsLeftContinuous`. -/
theorem isLeftContinuous_def (P : Measure Ω) (X : ℕ → Ω → ℤ) :
    IsLeftContinuous P X ↔ (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧ (∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) := (Iff.rfl)
theorem IsLeftContinuous.measurable {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (h : IsLeftContinuous P X) (n : ℕ) : Measurable (X n) := (isLeftContinuous_def P X |>.1 h).1 n
theorem IsLeftContinuous.iIndepFun {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (h : IsLeftContinuous P X) : iIndepFun X P := (isLeftContinuous_def P X |>.1 h).2.1
theorem IsLeftContinuous.identDistrib {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (h : IsLeftContinuous P X) (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
  (isLeftContinuous_def P X |>.1 h).2.2.1 n
theorem IsLeftContinuous.isProbabilityMeasure {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (h : IsLeftContinuous P X) : IsProbabilityMeasure P := h.iIndepFun.isProbabilityMeasure

/-- Every increment `X n` of a left-continuous sequence satisfies `-1 ≤ X n` almost surely. -/
theorem IsLeftContinuous.ae_neg_one_le {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (h : IsLeftContinuous P X) (n : ℕ) : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X n ω :=
  (h.identDistrib n).symm.ae_snd (measurableSet_Ici : MeasurableSet (Set.Ici (-1 : ℤ)))
    (isLeftContinuous_def P X |>.1 h).2.2.2

/-- Simultaneously for all `n : ℕ`, `-1 ≤ X n` almost surely for a left-continuous sequence. -/
theorem IsLeftContinuous.ae_forall_neg_one_le {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (h : IsLeftContinuous P X) : ∀ᵐ ω ∂P, ∀ n : ℕ, (-1 : ℤ) ≤ X n ω :=
  ae_all_iff.2 h.ae_neg_one_le

end GeneratingFunction

section HittingTimesAndParity

variable {Ω : Type*}

/-- First hitting time `T_{-1} = inf {n ≥ 0 | S n = -1}` (with `⊤` if never hit). -/
noncomputable def hittingNegOne (S : ℕ → Ω → ℤ) : Ω → WithTop ℕ := hittingAfter S {(-1 : ℤ)} 0
theorem hittingNegOne_def (S : ℕ → Ω → ℤ) :
    hittingNegOne S = hittingAfter S {(-1 : ℤ)} 0 := (rfl)

/-- First strictly positive return time `T_0^+ = inf {n > 0 | S n = 0}` (`⊤` if never hit). -/
noncomputable def returnZeroPos (S : ℕ → Ω → ℤ) : Ω → WithTop ℕ := hittingAfter S {(0 : ℤ)} 1
theorem returnZeroPos_def (S : ℕ → Ω → ℤ) :
    returnZeroPos S = hittingAfter S {(0 : ℤ)} 1 := (rfl)

/-- Predicate stating that `t : WithTop ℕ` is a finite even natural number. -/
def IsEvenTime (t : WithTop ℕ) : Prop := WithTop.recTopCoe False (fun n ↦ Even n) t
theorem isEvenTime_def (t : WithTop ℕ) :
    IsEvenTime t ↔ WithTop.recTopCoe False (fun n ↦ Even n) t := (Iff.rfl)

/-- Predicate stating that `t : WithTop ℕ` is a finite odd natural number. -/
def IsOddTime (t : WithTop ℕ) : Prop := WithTop.recTopCoe False (fun n ↦ Odd n) t
theorem isOddTime_def (t : WithTop ℕ) :
    IsOddTime t ↔ WithTop.recTopCoe False (fun n ↦ Odd n) t := (Iff.rfl)

private lemma withTop_coe_eq_natCast (n : ℕ) : (WithTop.some n : WithTop ℕ) = (n : WithTop ℕ) :=
  rfl

@[simp, grind =] theorem isEvenTime_coe (n : ℕ) : IsEvenTime (n : WithTop ℕ) ↔ Even n := by
  rw [isEvenTime_def]; exact Iff.rfl
@[simp, grind =] theorem isEvenTime_top : IsEvenTime (⊤ : WithTop ℕ) ↔ False := by
  rw [isEvenTime_def]; exact Iff.rfl
@[simp, grind =] theorem isOddTime_coe (n : ℕ) : IsOddTime (n : WithTop ℕ) ↔ Odd n := by
  rw [isOddTime_def]; exact Iff.rfl
@[simp, grind =] theorem isOddTime_top : IsOddTime (⊤ : WithTop ℕ) ↔ False := by
  rw [isOddTime_def]; exact Iff.rfl

/-- On finite times (`t ≠ ⊤`), `IsOddTime t` is equivalent to `¬ IsEvenTime t`. -/
theorem isOddTime_iff_not_isEvenTime {t : WithTop ℕ} (ht : t ≠ ⊤) :
    IsOddTime t ↔ ¬ IsEvenTime t := by
  cases t with
  | top => exact absurd rfl ht
  | coe n =>
    change IsOddTime (n : WithTop ℕ) ↔ ¬ IsEvenTime (n : WithTop ℕ)
    simp only [isOddTime_coe, isEvenTime_coe, Nat.not_even_iff_odd]

/-- Characterization of `IsOddTime t` by an existential finite odd index. -/
theorem isOddTime_iff_exists {t : WithTop ℕ} : IsOddTime t ↔ ∃ n : ℕ, Odd n ∧ t = n := by
  cases t with
  | top => simp
  | coe n =>
    change IsOddTime (n : WithTop ℕ) ↔ ∃ m : ℕ, Odd m ∧ (n : WithTop ℕ) = m
    simp only [isOddTime_coe, Nat.cast_inj]
    exact ⟨fun h ↦ ⟨n, h, rfl⟩, fun ⟨m, hm, hmn⟩ ↦ hmn ▸ hm⟩

/-- Characterization of `IsEvenTime t` by an existential finite even index. -/
theorem isEvenTime_iff_exists {t : WithTop ℕ} : IsEvenTime t ↔ ∃ n : ℕ, Even n ∧ t = n := by
  cases t with
  | top => simp
  | coe n =>
    change IsEvenTime (n : WithTop ℕ) ↔ ∃ m : ℕ, Even m ∧ (n : WithTop ℕ) = m
    simp only [isEvenTime_coe, Nat.cast_inj]
    exact ⟨fun h ↦ ⟨n, h, rfl⟩, fun ⟨m, hm, hmn⟩ ↦ hmn ▸ hm⟩

/-- Parity of `(m : WithTop ℕ) + u` being odd. -/
theorem isOddTime_coe_add (m : ℕ) (u : WithTop ℕ) :
    IsOddTime ((m : WithTop ℕ) + u) ↔ (Odd m ∧ IsEvenTime u) ∨ (Even m ∧ IsOddTime u) := by
  cases u with
  | top => simp
  | coe k =>
    change IsOddTime ((m : WithTop ℕ) + (k : WithTop ℕ)) ↔
      (Odd m ∧ IsEvenTime (k : WithTop ℕ)) ∨ (Even m ∧ IsOddTime (k : WithTop ℕ))
    rw [← Nat.cast_add, isOddTime_coe, isEvenTime_coe, isOddTime_coe, Nat.odd_add]
    by_cases hm : Odd m <;> by_cases hk : Odd k <;> simp [hm, hk, Nat.not_odd_iff_even.1]

/-- Parity of `(m : WithTop ℕ) + u` being even. -/
theorem isEvenTime_coe_add (m : ℕ) (u : WithTop ℕ) :
    IsEvenTime ((m : WithTop ℕ) + u) ↔ (Even m ∧ IsEvenTime u) ∨ (Odd m ∧ IsOddTime u) := by
  cases u with
  | top => simp
  | coe k =>
    change IsEvenTime ((m : WithTop ℕ) + (k : WithTop ℕ)) ↔
      (Even m ∧ IsEvenTime (k : WithTop ℕ)) ∨ (Odd m ∧ IsOddTime (k : WithTop ℕ))
    rw [← Nat.cast_add, isEvenTime_coe, isEvenTime_coe, isOddTime_coe, Nat.even_add]
    by_cases hm : Even m <;> by_cases hk : Even k <;> simp [hm, hk, Nat.not_even_iff_odd.1]

/-- On path space `ℕ → α`, the hitting time of `{a}` after time `n` is a stopping time for
`Filtration.piLE`. -/
theorem isStoppingTime_hittingAfter_singleton_piLE {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) (n : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α))
      (hittingAfter (fun k (x : ℕ → α) ↦ x k) {a} n) :=
  (Filtration.adapted_piLE (X := fun _ : ℕ ↦ α)).isStoppingTime_hittingAfter
    (measurableSet_singleton a)

private lemma measurable_hittingAfter_singleton [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}
    (hS : ∀ n, Measurable (S n)) (a : ℤ) (m : ℕ) : Measurable (hittingAfter S {a} m) :=
  (isStoppingTime_hittingAfter_singleton_piLE a m).measurable'.comp (Measurable.of_eval hS)

/-- `hittingNegOne S` is measurable when every coordinate `S n` is measurable. -/
theorem measurable_hittingNegOne [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}
    (hS : ∀ n, Measurable (S n)) : Measurable (hittingNegOne S) :=
  (hittingNegOne_def S).symm ▸ measurable_hittingAfter_singleton hS (-1) 0

/-- `returnZeroPos S` is measurable when every coordinate `S n` is measurable. -/
theorem measurable_returnZeroPos [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}
    (hS : ∀ n, Measurable (S n)) : Measurable (returnZeroPos S) :=
  (returnZeroPos_def S).symm ▸ measurable_hittingAfter_singleton hS 0 1

/-- `hittingNegOne S ω < ⊤` holds if and only if `S` hits `-1` at some time `n : ℕ`. -/
theorem hittingNegOne_lt_top_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    hittingNegOne S ω < ⊤ ↔ ∃ n : ℕ, S n ω = -1 := by
  rw [hittingNegOne_def, lt_top_iff_ne_top, ne_eq, hittingAfter_eq_top_iff]; simp
/-- `hittingNegOne S ω ≠ ⊤` holds if and only if `S` hits `-1` at some time `n : ℕ`. -/
theorem hittingNegOne_ne_top_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    hittingNegOne S ω ≠ ⊤ ↔ ∃ n : ℕ, S n ω = -1 :=
  (lt_top_iff_ne_top.symm).trans (hittingNegOne_lt_top_iff S ω)
/-- `returnZeroPos S ω < ⊤` holds if and only if `S` hits `0` at some time `n ≥ 1`. -/
theorem returnZeroPos_lt_top_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    returnZeroPos S ω < ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ S n ω = 0 := by
  rw [returnZeroPos_def, lt_top_iff_ne_top, ne_eq, hittingAfter_eq_top_iff]; simp

/-- Spatial translation invariance of singleton hitting times: shifting by `c`. -/
theorem hittingAfter_add_const_singleton (S : ℕ → Ω → ℤ) (b c : ℤ) (m : ℕ) (ω : Ω) :
    hittingAfter (fun n x ↦ S n x + c) {b + c} m ω = hittingAfter S {b} m ω := by
  classical
  have hiff : (∃ j, m ≤ j ∧ S j ω + c ∈ ({b + c} : Set ℤ)) ↔
      (∃ j, m ≤ j ∧ S j ω ∈ ({b} : Set ℤ)) := by simp
  rw [hittingAfter, hittingAfter]
  refine ite_congr (propext hiff) (fun _ ↦ ?_) (fun _ ↦ rfl)
  congr 2; ext j; simp

private lemma hittingAfter_eq_natCast_spec {S : ℕ → Ω → ℤ} {s : Set ℤ} {m : ℕ} {ω : Ω} {n : ℕ}
    (hn : hittingAfter S s m ω = (n : WithTop ℕ)) : m ≤ n ∧ S n ω ∈ s := by
  have hne : hittingAfter S s m ω ≠ ⊤ := hn ▸ WithTop.natCast_ne_top n
  have hle := le_hittingAfter (u := S) (s := s) (n := m) ω
  rw [hn, withTop_coe_eq_natCast] at hle
  have hmem' : S ((n : WithTop ℕ).untopA) ω ∈ s := hn ▸ hittingAfter_mem_set_of_ne_top hne
  have huntop : (n : WithTop ℕ).untopA = n := by rw [← withTop_coe_eq_natCast]; exact rfl
  exact ⟨Nat.cast_le.1 hle, huntop ▸ hmem'⟩

/-- `returnZeroPos S ω < hittingNegOne S ω` holds if and only if `S` hits `0` at some time
`n ≥ 1` while avoiding `-1` at all earlier times `j < n`. -/
theorem returnZeroPos_lt_hittingNegOne_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    returnZeroPos S ω < hittingNegOne S ω ↔
      ∃ n : ℕ, 1 ≤ n ∧ S n ω = 0 ∧ ∀ j < n, S j ω ≠ -1 := by
  constructor
  · intro hlt; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    have hn' : hittingAfter S {(0 : ℤ)} 1 ω = (n : WithTop ℕ) := by
      rw [← returnZeroPos_def, ← hn]; rfl
    obtain ⟨hn1, hn0⟩ := hittingAfter_eq_natCast_spec hn'; refine ⟨n, hn1, hn0, fun j hj ↦ ?_⟩
    have hlt' : (j : WithTop ℕ) < hittingNegOne S ω :=
      lt_trans (Nat.cast_lt.2 hj) ((hn' ▸ rfl : returnZeroPos S ω = n) ▸ hlt)
    rw [hittingNegOne_def, ← withTop_coe_eq_natCast] at hlt'
    exact notMem_of_lt_hittingAfter hlt' (Nat.zero_le j)
  · rintro ⟨n, hn1, hn0, hj⟩
    have hle : returnZeroPos S ω ≤ (n : WithTop ℕ) := by
      rw [returnZeroPos_def, ← withTop_coe_eq_natCast]; exact hittingAfter_le_of_mem hn1 hn0
    refine lt_of_le_of_lt hle ?_; rw [hittingNegOne_def, ← not_le, ← withTop_coe_eq_natCast]
    intro hle_neg; obtain ⟨k, hk, hk1⟩ := hittingAfter_le_iff.1 hle_neg
    rcases lt_or_eq_of_le hk.2 with hlt | rfl
    · exact hj k hlt hk1
    · simp only [Set.mem_singleton_iff] at hk1; omega

/-- Every level set `{x | τ x = m}` of a stopping time `τ` is measurable in `hτ.measurableSpace`. -/
theorem measurableSet_stopping_eq {mΩ : MeasurableSpace Ω} {f : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime f τ) (m : WithTop ℕ) :
    MeasurableSet[hτ.measurableSpace] {x | τ x = m} :=
  (measurableSet_singleton m).preimage hτ.measurable
/-- The odd-time event `{x | IsOddTime (τ x)}` is measurable in `hτ.measurableSpace`. -/
theorem measurableSet_stopping_isOddTime {mΩ : MeasurableSpace Ω} {f : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime f τ) :
    MeasurableSet[hτ.measurableSpace] {x | IsOddTime (τ x)} := by
  have heq : {x | IsOddTime (τ x)} = ⋃ n : ℕ, ⋃ (_ : Odd n), {x | τ x = (n : WithTop ℕ)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, isOddTime_iff_exists]
  rw [heq]; exact MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_stopping_eq hτ n
/-- The even-time event `{x | IsEvenTime (τ x)}` is measurable in `hτ.measurableSpace`. -/
theorem measurableSet_stopping_isEvenTime {mΩ : MeasurableSpace Ω} {f : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime f τ) :
    MeasurableSet[hτ.measurableSpace] {x | IsEvenTime (τ x)} := by
  have heq : {x | IsEvenTime (τ x)} = ⋃ n : ℕ, ⋃ (_ : Even n), {x | τ x = (n : WithTop ℕ)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, isEvenTime_iff_exists]
  rw [heq]; exact MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_stopping_eq hτ n

end HittingTimesAndParity

section EquationProbs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued probability `ρ = P(T_{-1} < ∞)` that the process `S` hits `-1` in finite time. -/
noncomputable def rhoProb (P : Measure Ω) (S : ℕ → Ω → ℤ) : ℝ :=
  P.real {ω | hittingNegOne S ω ≠ ⊤}

theorem rhoProb_def (P : Measure Ω) (S : ℕ → Ω → ℤ) :
    rhoProb P S = P.real {ω | hittingNegOne S ω ≠ ⊤} := (rfl)
theorem rhoProb_nonneg (P : Measure Ω) (S : ℕ → Ω → ℤ) : 0 ≤ rhoProb P S :=
  rhoProb_def P S ▸ measureReal_nonneg
theorem rhoProb_le_one (P : Measure Ω) [IsZeroOrProbabilityMeasure P] (S : ℕ → Ω → ℤ) :
    rhoProb P S ≤ 1 := rhoProb_def P S ▸ measureReal_le_one

/-- Conditional probability `ρ_odd = P(T_{-1} is odd ∣ T_{-1} < ∞)` that `S` first hits `-1` at an
odd time given that it hits `-1` in finite time. -/
noncomputable def rhoOddProb (P : Measure Ω) (S : ℕ → Ω → ℤ) : ℝ :=
  (P[|{ω | hittingNegOne S ω ≠ ⊤}]).real {ω | IsOddTime (hittingNegOne S ω)}

theorem rhoOddProb_def (P : Measure Ω) (S : ℕ → Ω → ℤ) :
    rhoOddProb P S =
      (P[|{ω | hittingNegOne S ω ≠ ⊤}]).real {ω | IsOddTime (hittingNegOne S ω)} := (rfl)
theorem rhoOddProb_nonneg (P : Measure Ω) (S : ℕ → Ω → ℤ) : 0 ≤ rhoOddProb P S :=
  rhoOddProb_def P S ▸ measureReal_nonneg
theorem rhoOddProb_le_one (P : Measure Ω) (S : ℕ → Ω → ℤ) : rhoOddProb P S ≤ 1 :=
  rhoOddProb_def P S ▸ measureReal_le_one

/-- Real-valued probability `σ = P(∀ n ≥ 1, S_n > 0)` that `S` remains strictly positive at all
positive times. -/
noncomputable def sigmaProb (P : Measure Ω) (S : ℕ → Ω → ℤ) : ℝ :=
  P.real {ω | ∀ n : ℕ, 1 ≤ n → 0 < S n ω}

theorem sigmaProb_def (P : Measure Ω) (S : ℕ → Ω → ℤ) :
    sigmaProb P S = P.real {ω | ∀ n : ℕ, 1 ≤ n → 0 < S n ω} := (rfl)
theorem sigmaProb_nonneg (P : Measure Ω) (S : ℕ → Ω → ℤ) : 0 ≤ sigmaProb P S :=
  sigmaProb_def P S ▸ measureReal_nonneg
theorem sigmaProb_le_one (P : Measure Ω) [IsZeroOrProbabilityMeasure P] (S : ℕ → Ω → ℤ) :
    sigmaProb P S ≤ 1 := sigmaProb_def P S ▸ measureReal_le_one

/-- Real-valued probability `τ = P(T_0^+ < T_{-1})` that `S` returns to `0` at a positive time
before hitting `-1`. -/
noncomputable def tauProb (P : Measure Ω) (S : ℕ → Ω → ℤ) : ℝ :=
  P.real {ω | returnZeroPos S ω < hittingNegOne S ω}

theorem tauProb_def (P : Measure Ω) (S : ℕ → Ω → ℤ) :
    tauProb P S = P.real {ω | returnZeroPos S ω < hittingNegOne S ω} := (rfl)
theorem tauProb_nonneg (P : Measure Ω) (S : ℕ → Ω → ℤ) : 0 ≤ tauProb P S :=
  tauProb_def P S ▸ measureReal_nonneg
theorem tauProb_le_one (P : Measure Ω) [IsZeroOrProbabilityMeasure P] (S : ℕ → Ω → ℤ) :
    tauProb P S ≤ 1 := tauProb_def P S ▸ measureReal_le_one

/-- The strict inequality `T_0^+ < T_{-1}` automatically forces `T_0^+ ≠ ⊤`. -/
theorem tauProb_eq_measureReal_ne_top_and_lt (P : Measure Ω) (S : ℕ → Ω → ℤ) :
    tauProb P S =
      P.real {ω | returnZeroPos S ω ≠ ⊤ ∧ returnZeroPos S ω < hittingNegOne S ω} := by
  rw [tauProb_def]; congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨ne_top_of_lt h, h⟩, fun h ↦ h.2⟩

/-- Conditional probability `τ_odd = P(T_0^+ is odd ∣ T_0^+ < T_{-1})` that the positive return
time to `0` is odd given that `S` returns to `0` before hitting `-1`. -/
noncomputable def tauOddProb (P : Measure Ω) (S : ℕ → Ω → ℤ) : ℝ :=
  (P[|{ω | returnZeroPos S ω < hittingNegOne S ω}]).real {ω | IsOddTime (returnZeroPos S ω)}

theorem tauOddProb_def (P : Measure Ω) (S : ℕ → Ω → ℤ) :
    tauOddProb P S =
      (P[|{ω | returnZeroPos S ω < hittingNegOne S ω}]).real
        {ω | IsOddTime (returnZeroPos S ω)} := (rfl)
theorem tauOddProb_nonneg (P : Measure Ω) (S : ℕ → Ω → ℤ) : 0 ≤ tauOddProb P S :=
  tauOddProb_def P S ▸ measureReal_nonneg
theorem tauOddProb_le_one (P : Measure Ω) (S : ℕ → Ω → ℤ) : tauOddProb P S ≤ 1 :=
  tauOddProb_def P S ▸ measureReal_le_one

private lemma measurableSet_coord_hittingNegOne_ne_top :
    MeasurableSet {w : ℕ → ℤ | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma measurableSet_isOddTime_withTop : MeasurableSet {t : WithTop ℕ | IsOddTime t} := by
  have heq : {t : WithTop ℕ | IsOddTime t} = ⋃ n : ℕ, ⋃ (_ : Odd n), {(n : WithTop ℕ)} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      isOddTime_iff_exists]
  rw [heq]; exact MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _

private lemma measurableSet_coord_returnZeroPos_lt_hittingNegOne :
    MeasurableSet {w : ℕ → ℤ |
      returnZeroPos (fun n x ↦ x n) w < hittingNegOne (fun n x ↦ x n) w} := by
  have h1 := measurable_returnZeroPos fun n ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ℤ) n
  have h2 := measurable_hittingNegOne fun n ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ℤ) n
  have heq : {w : ℕ → ℤ | returnZeroPos (fun n x ↦ x n) w < hittingNegOne (fun n x ↦ x n) w} =
      ⋃ n : ℕ, {w | returnZeroPos (fun n x ↦ x n) w = (n : WithTop ℕ)} ∩
        ({w | hittingNegOne (fun n x ↦ x n) w = ⊤} ∪
          ⋃ m : ℕ, ⋃ (_ : n < m), {w | hittingNegOne (fun n x ↦ x n) w = (m : WithTop ℕ)}) := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union,
      exists_prop]
    cases returnZeroPos (fun n x ↦ x n) w with
    | top => simp
    | coe a =>
      cases hittingNegOne (fun n x ↦ x n) w with
      | top => simp
      | coe b =>
        change ((a : WithTop ℕ) < (b : WithTop ℕ)) ↔
          ∃ n : ℕ, (a : WithTop ℕ) = (n : WithTop ℕ) ∧ ((b : WithTop ℕ) = ⊤ ∨
            ∃ m : ℕ, n < m ∧ (b : WithTop ℕ) = (m : WithTop ℕ))
        simp only [Nat.cast_lt, Nat.cast_inj, WithTop.natCast_ne_top, false_or]
        exact ⟨fun hab ↦ ⟨a, rfl, b, hab, rfl⟩, fun ⟨n, hna, m, hnm, hmb⟩ ↦ hna ▸ hmb ▸ hnm⟩
  rw [heq]; refine MeasurableSet.iUnion fun n ↦ ((measurableSet_singleton _).preimage h1).inter ?_
  refine ((measurableSet_singleton _).preimage h2).union ?_
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_singleton _).preimage h2

private lemma measureReal_preimage_eq_of_hasLaw {P : Measure Ω} {ν : Measure (ℕ → ℤ)}
    {S : ℕ → Ω → ℤ} (hS : HasLaw (fun ω n ↦ S n ω) ν P)
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) : P.real ((fun ω n ↦ S n ω) ⁻¹' A) = ν.real A := by
  rw [← hS.map_eq, map_measureReal_apply_of_aemeasurable hS.aemeasurable hA]

/-- Transporting `rhoProb` along `HasLaw` to the path-space coordinate process. -/
theorem rhoProb_eq_of_hasLaw {P : Measure Ω} {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ}
    (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    rhoProb P S = rhoProb ν (fun n (w : ℕ → ℤ) ↦ w n) :=
  rhoProb_def P S ▸ rhoProb_def ν _ ▸
    measureReal_preimage_eq_of_hasLaw hS measurableSet_coord_hittingNegOne_ne_top

/-- Transporting `rhoOddProb` along `HasLaw` using `ProbabilityTheory.HasLaw.cond`. -/
theorem rhoOddProb_eq_of_hasLaw {P : Measure Ω} {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ}
    (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    rhoOddProb P S = rhoOddProb ν (fun n (w : ℕ → ℤ) ↦ w n) := by
  rw [rhoOddProb_def, rhoOddProb_def]
  have hevent := measurableSet_isOddTime_withTop.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ℤ) n)
  exact measureReal_preimage_eq_of_hasLaw (hS.cond measurableSet_coord_hittingNegOne_ne_top) hevent

/-- Transporting `sigmaProb` along `HasLaw` to the path-space coordinate process. -/
theorem sigmaProb_eq_of_hasLaw {P : Measure Ω} {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ}
    (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    sigmaProb P S = sigmaProb ν (fun n (w : ℕ → ℤ) ↦ w n) := by
  rw [sigmaProb_def, sigmaProb_def]
  have hA : MeasurableSet {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → 0 < w n} := by
    have heq : {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → 0 < w n} =
        ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (fun w : ℕ → ℤ ↦ w n) ⁻¹' Set.Ioi 0 := by ext w; simp
    rw [heq]; exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Ioi.preimage (measurable_pi_apply n)
  exact measureReal_preimage_eq_of_hasLaw hS hA

/-- Transporting `tauProb` along `HasLaw` to the path-space coordinate process. -/
theorem tauProb_eq_of_hasLaw {P : Measure Ω} {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ}
    (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    tauProb P S = tauProb ν (fun n (w : ℕ → ℤ) ↦ w n) :=
  tauProb_def P S ▸ tauProb_def ν _ ▸
    measureReal_preimage_eq_of_hasLaw hS measurableSet_coord_returnZeroPos_lt_hittingNegOne

/-- Transporting `tauOddProb` along `HasLaw` using `ProbabilityTheory.HasLaw.cond`. -/
theorem tauOddProb_eq_of_hasLaw {P : Measure Ω} {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ}
    (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    tauOddProb P S = tauOddProb ν (fun n (w : ℕ → ℤ) ↦ w n) := by
  rw [tauOddProb_def, tauOddProb_def]
  have hevent := measurableSet_isOddTime_withTop.preimage
    (measurable_returnZeroPos fun n ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ℤ) n)
  exact measureReal_preimage_eq_of_hasLaw
    (hS.cond measurableSet_coord_returnZeroPos_lt_hittingNegOne) hevent

/-- Taking the first step `-1` at time `0` (`S 1 = -1`) gives `stepProb P (X 0) (-1) ≤ rhoProb P S`
whenever `S 0 = 0` and `S (n + 1) - S n = X n`. -/
theorem stepProb_neg_one_le_rhoProb {P : Measure Ω} [IsFiniteMeasure P]
    {X S : ℕ → Ω → ℤ} (hS0 : ∀ ω, S 0 ω = 0)
    (hstep : ∀ n ω, S (n + 1) ω - S n ω = X n ω) : stepProb P (X 0) (-1) ≤ rhoProb P S := by
  rw [stepProb_def, rhoProb_def]; refine measureReal_mono (fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hs0 : S 0 ω = 0 := hS0 ω; have hs1 : S 1 ω - S 0 ω = X 0 ω := hstep 0 ω
  have h1 : S 1 ω = -1 := by omega
  intro htop; rw [hittingNegOne_def, hittingAfter_eq_top_iff] at htop
  exact htop 1 (Nat.zero_le 1) h1

end EquationProbs

section CanonicalMarkovChain

/-- Canonical path law on `ℕ → ℤ` of the random walk with step law `μ` started at `k : ℤ`. -/
noncomputable def walkLaw (μ : Measure ℤ) [IsProbabilityMeasure μ] (k : ℤ) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac k) (Measure.additiveWalk μ)
theorem walkLaw_def (μ : Measure ℤ) [IsProbabilityMeasure μ] (k : ℤ) :
    walkLaw μ k =
      TauCeti.Probability.markovChainLaw (Measure.dirac k) (Measure.additiveWalk μ) := (rfl)
/-- `walkLaw μ k` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureWalkLaw (μ : Measure ℤ) [IsProbabilityMeasure μ] (k : ℤ) :
    IsProbabilityMeasure (walkLaw μ k) := by rw [walkLaw_def]; infer_instance

/-- Partial sums `walkFrom X k` of i.i.d. increments with law `μ` have path law `walkLaw μ k`. -/
theorem walkFrom_hasLaw_walkLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) μ P)
    (k : ℤ) : HasLaw (fun ω n ↦ walkFrom X k n ω) (walkLaw μ k) P := by
  rw [walkLaw_def]; simpa only [walkFrom_def] using
    TauCeti.Probability.hasLaw_markovChainLaw_partialSums hX hindep hlaw k

/-- Partial sums `walkSum X` of i.i.d. increments with law `μ` have path law `walkLaw μ 0`. -/
theorem walkSum_hasLaw_walkLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) μ P) :
    HasLaw (fun ω n ↦ walkSum X n ω) (walkLaw μ 0) P := walkFrom_hasLaw_walkLaw hX hindep hlaw 0

/-- Spatial translation invariance of the canonical walk path law `walkLaw μ k`. -/
theorem walkLaw_map_add (μ : Measure ℤ) [IsProbabilityMeasure μ] (k c : ℤ) :
    (walkLaw μ k).map (fun w n ↦ w n + c) = walkLaw μ (k + c) := by
  rw [walkLaw_def, walkLaw_def]; have hf : Measurable (fun x : ℤ ↦ x + c) := Measurable.of_discrete
  have hcomm : ∀ s : ℤ,
      ((Measure.additiveWalk μ) s).map (fun x ↦ x + c) = Measure.additiveWalk μ (s + c) := by
    intro s; rw [Measure.additiveWalk_apply, Measure.additiveWalk_apply,
      Measure.map_map hf (Measurable.of_discrete)]; congr 1; funext b; exact add_right_comm s b c
  rw [Measure.markovChainLaw_map_comp (Measure.dirac k) (Measure.additiveWalk μ)
    (Measure.additiveWalk μ) hf hcomm, Measure.map_dirac' hf]

/-- Under `walkLaw μ a`, the coordinate at time `0` equals `a` almost surely. -/
theorem walkLaw_ae_apply_zero (μ : Measure ℤ) [IsProbabilityMeasure μ] (a : ℤ) :
    ∀ᵐ w ∂walkLaw μ a, w 0 = a := by
  rw [walkLaw_def]; exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ a

/-- If `μ` is supported on `[-1, ∞)` almost surely, then almost every path under `walkLaw μ a`
has every increment bounded below by `-1`. -/
theorem walkLaw_ae_neg_one_le_step {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (a : ℤ) :
    ∀ᵐ w ∂walkLaw μ a, ∀ n : ℕ, (-1 : ℤ) ≤ w (n + 1) - w n := by
  rw [ae_all_iff]; intro n; rw [walkLaw_def, ae_iff]
  let S : Set (ℤ × ℤ) := {q | ¬ (-1 : ℤ) ≤ q.2 - q.1}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hp : Measurable (fun w : ℕ → ℤ ↦ (w n, w (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [show {w : ℕ → ℤ | ¬ (-1 : ℤ) ≤ w (n + 1) - w n} =
      (fun w : ℕ → ℤ ↦ (w n, w (n + 1))) ⁻¹' S from rfl, ← Measure.map_apply hp hS,
    TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hS]
  have hker : ∀ x : ℤ, Measure.additiveWalk μ x (Prod.mk x ⁻¹' S) = 0 := fun x ↦ by
    rw [Measure.additiveWalk_apply' _ _ (MeasurableSet.of_discrete)]
    rw [show (fun b : ℤ ↦ x + b) ⁻¹' (Prod.mk x ⁻¹' S) = {b : ℤ | ¬ (-1 : ℤ) ≤ b} from by
      ext b; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]; omega]
    exact ae_iff.1 hμ
  rw [lintegral_congr hker]; simp

end CanonicalMarkovChain

section DeterministicPaths

private lemma det_hittingAfter_eq_natCast_spec {w : ℕ → ℤ} {b : ℤ} {m r : ℕ}
    (hr : hittingAfter (fun n (_ : Unit) ↦ w n) {b} m () = (r : WithTop ℕ)) :
    m ≤ r ∧ w r = b := hittingAfter_eq_natCast_spec (S := fun n (_ : Unit) ↦ w n) hr

private lemma det_hittingAfter_ne_top_exists {w : ℕ → ℤ} {b : ℤ} {m : ℕ}
    (hne : hittingAfter (fun n (_ : Unit) ↦ w n) {b} m () ≠ ⊤) :
    ∃ r : ℕ, hittingAfter (fun n (_ : Unit) ↦ w n) {b} m () = (r : WithTop ℕ) ∧
      m ≤ r ∧ w r = b := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  have hr' : hittingAfter (fun n (_ : Unit) ↦ w n) {b} m () = (r : WithTop ℕ) := by rw [← hr]; rfl
  exact ⟨r, hr', det_hittingAfter_eq_natCast_spec hr'⟩

/-- **Discrete intermediate value theorem (downward)** for a left-continuous integer sequence:
if `m ≤ r` and `w r ≤ b ≤ w m`, then `w` attains `b` at some index `j ∈ Set.Icc m r`. -/
theorem exists_eq_of_le_of_le_of_neg_one_le_step {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {m r : ℕ} (hmr : m ≤ r) {b : ℤ}
    (hrb : w r ≤ b) (hbm : b ≤ w m) : ∃ j ∈ Set.Icc m r, w j = b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmr; clear hmr
  induction d with
  | zero => rw [Nat.add_zero] at hrb ⊢; exact ⟨m, ⟨le_rfl, le_rfl⟩, by omega⟩
  | succ d ih =>
    by_cases hbd : w (m + d) ≤ b
    · obtain ⟨j, hj, hjb⟩ := ih hbd; exact ⟨j, ⟨hj.1, hj.2.trans (by omega)⟩, hjb⟩
    · have hstep := hw (m + d); have heq : m + (d + 1) = m + d + 1 := (Nat.add_assoc m d 1).symm
      rw [heq] at hrb ⊢; exact ⟨m + d + 1, ⟨by omega, le_rfl⟩, by omega⟩

/-- Before hitting `b`, a left-continuous sequence started strictly above `b` stays `> b`. -/
theorem lt_of_lt_hittingAfter_of_neg_one_le_step {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {b : ℤ} (hb : b < w 0) {j : ℕ}
    (hj : (j : WithTop ℕ) < hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 ()) : b < w j := by
  by_contra hle; rw [not_lt] at hle
  obtain ⟨i, hi, hib⟩ := exists_eq_of_le_of_le_of_neg_one_le_step hw (Nat.zero_le j) hle hb.le
  have hle_i : hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () ≤ (i : WithTop ℕ) := by
    rw [← withTop_coe_eq_natCast]; exact hittingAfter_le_of_mem (Nat.zero_le i) hib
  exact not_le_of_gt hj (hle_i.trans (Nat.cast_le.2 hi.2))

/-- Before hitting `-1`, a left-continuous walk started at `w 0 ≥ 0` remains nonnegative. -/
theorem nonneg_of_lt_hittingAfter_neg_one {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) (h0 : 0 ≤ w 0) {j : ℕ}
    (hj : (j : WithTop ℕ) < hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 ()) : 0 ≤ w j := by
  have hlt := lt_of_lt_hittingAfter_of_neg_one_le_step hw (by omega : (-1 : ℤ) < w 0) hj; omega

/-- If a left-continuous walk started at `w 0 ≥ 0` satisfies `w r < 0`, then its hitting time of
`-1` is at most `r`. -/
theorem hittingAfter_neg_one_le_of_lt_zero {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) (h0 : 0 ≤ w 0) {r : ℕ} (hr : w r < 0) :
    hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () ≤ r := by
  obtain ⟨j, hj, hjw⟩ := exists_eq_of_le_of_le_of_neg_one_le_step hw (Nat.zero_le r)
    (by omega : w r ≤ -1) (by omega : (-1 : ℤ) ≤ w 0)
  rw [← withTop_coe_eq_natCast r]
  exact (hittingAfter_le_of_mem hj.1 hjw).trans (WithTop.coe_le_coe.2 hj.2)

/-- If a left-continuous walk started at `w 0 ≥ 0` satisfies `w r < 0`, then the first hitting time
of `-1` is a finite index `t ≤ r` with `w t = -1` and `0 ≤ w j` for all `j < t`. -/
theorem exists_hittingAfter_neg_one_eq_of_lt_zero {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) (h0 : 0 ≤ w 0) {r : ℕ} (hr : w r < 0) :
    ∃ t : ℕ, hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () = t ∧
      t ≤ r ∧ w t = -1 ∧ ∀ j < t, 0 ≤ w j := by
  have hle := hittingAfter_neg_one_le_of_lt_zero hw h0 hr
  have hne : hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.natCast_ne_top r) hle
  obtain ⟨t, ht, _, hwt⟩ := det_hittingAfter_ne_top_exists hne
  exact ⟨t, ht, Nat.cast_le.1 (ht ▸ hle), hwt,
    fun j hj ↦ nonneg_of_lt_hittingAfter_neg_one hw h0 (ht ▸ Nat.cast_lt.2 hj)⟩

/-- For a left-continuous walk with `b < w 0`, hitting `w 0 - 1` precedes hitting `b`. -/
theorem hittingAfter_sub_one_le {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {b : ℤ} (hb : b < w 0) :
    hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () ≤
      hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () := by
  cases hτ₂ : hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () with
  | top => exact le_top
  | coe r =>
    have hwr : w r = b :=
      (det_hittingAfter_eq_natCast_spec (hτ₂.trans (withTop_coe_eq_natCast r))).2
    obtain ⟨j, hj, hjw⟩ := exists_eq_of_le_of_le_of_neg_one_le_step hw (Nat.zero_le r)
      (by omega : w r ≤ w 0 - 1) (by omega : w 0 - 1 ≤ w 0)
    exact (hittingAfter_le_of_mem hj.1 hjw).trans (WithTop.coe_le_coe.2 hj.2)

/-- If a left-continuous walk with `b < w 0` hits `b` in finite time, it hits `w 0 - 1` in finite
time. -/
theorem hittingAfter_sub_one_lt_top_of_lt_top {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {b : ℤ} (hb : b < w 0)
    (hτ₂ : hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () < ⊤) :
    hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () < ⊤ :=
  lt_of_le_of_lt (hittingAfter_sub_one_le hw hb) hτ₂

/-- Decomposition of the hitting time of `b < w 0` at the first hitting time `m` of `w 0 - 1`:
`w m = w 0 - 1` and the hitting time of `b` equals `m` plus the hitting time of `b` for the
shifted walk `n ↦ w (m + n)`. -/
theorem hittingAfter_eq_add_of_hittingAfter_sub_one_eq {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {b : ℤ} (hb : b < w 0) {m : ℕ}
    (hm : hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () = m) :
    w m = w 0 - 1 ∧ hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () =
      (m : WithTop ℕ) + hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {b} 0 () := by
  refine ⟨(det_hittingAfter_eq_natCast_spec hm).2, ?_⟩
  have hle_m : (m : WithTop ℕ) ≤ hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () :=
    hm ▸ hittingAfter_sub_one_le hw hb
  cases hu : hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {b} 0 () with
  | top =>
    rw [WithTop.add_top]; by_contra hne
    obtain ⟨r, hr, _, hwr⟩ := det_hittingAfter_ne_top_exists hne
    have hmr : m ≤ r := Nat.cast_le.1 (hr ▸ hle_m)
    exact hittingAfter_eq_top_iff.1 hu (r - m) (Nat.zero_le _)
      (by simp [Nat.add_sub_cancel' hmr, hwr])
  | coe k =>
    have hwmk : w (m + k) = b :=
      (det_hittingAfter_eq_natCast_spec (hu.trans (withTop_coe_eq_natCast k))).2
    have hle_mk : hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () ≤ ((m + k : ℕ) : WithTop ℕ) := by
      rw [← withTop_coe_eq_natCast]; exact hittingAfter_le_of_mem (Nat.zero_le _) hwmk
    have hsum : (m : WithTop ℕ) + (WithTop.some k : WithTop ℕ) = ((m + k : ℕ) : WithTop ℕ) := by
      rw [withTop_coe_eq_natCast, Nat.cast_add]
    rw [hsum]; refine le_antisymm hle_mk ?_; rw [← not_lt]; intro hlt
    obtain ⟨r, hr, _, hwr⟩ := det_hittingAfter_ne_top_exists (ne_top_of_lt hlt)
    have hmr : m ≤ r := Nat.cast_le.1 (hr ▸ hle_m)
    have hr_lt : r < m + k := Nat.cast_lt.1 (hr ▸ hlt)
    have hle_k : hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {b} 0 () ≤ (r - m : ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le _) (by simpa [Nat.add_sub_cancel' hmr] using hwr)
    have hkm : k ≤ r - m := by simpa [hu] using hle_k
    omega

/-- Finiteness of hitting `b < w 0` expressed existentially through the first hitting time of
`w 0 - 1` and the shifted hitting time of `b`. -/
theorem hittingAfter_ne_top_iff_sub_one {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {b : ℤ} (hb : b < w 0) :
    hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () ≠ ⊤ ↔
      ∃ m : ℕ, hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () = m ∧
        hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {b} 0 () ≠ ⊤ := by
  constructor
  · intro hne
    have hne1 : hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () ≠ ⊤ :=
      ne_of_lt (hittingAfter_sub_one_lt_top_of_lt_top hw hb (lt_top_iff_ne_top.2 hne))
    obtain ⟨m, hm, _⟩ := det_hittingAfter_ne_top_exists hne1
    have hdec := (hittingAfter_eq_add_of_hittingAfter_sub_one_eq hw hb hm).2
    exact ⟨m, hm, fun htop ↦ hne (by rw [hdec, htop, WithTop.add_top])⟩
  · rintro ⟨m, hm, hne2⟩; rw [(hittingAfter_eq_add_of_hittingAfter_sub_one_eq hw hb hm).2]
    cases hu : hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {b} 0 () with
    | top => exact absurd hu hne2
    | coe k => rw [withTop_coe_eq_natCast, ← Nat.cast_add]; exact WithTop.natCast_ne_top (m + k)

/-- When `hittingAfter ... {w 0 - 1} 0 () = m`, finiteness of hitting `b < w 0` reduces to
finiteness after shifting by `m`. -/
theorem hittingAfter_ne_top_iff_of_sub_one_eq {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) {b : ℤ} (hb : b < w 0) {m : ℕ}
    (hm : hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () = m) :
    hittingAfter (fun n (_ : Unit) ↦ w n) {b} 0 () ≠ ⊤ ↔
      hittingAfter (fun n (_ : Unit) ↦ w n) {w 0 - 1} 0 () ≠ ⊤ ∧
        hittingAfter (fun n (_ : Unit) ↦ w (m + n)) {b} 0 () ≠ ⊤ := by
  rw [hittingAfter_ne_top_iff_sub_one hw hb]
  refine ⟨fun ⟨m', hm', hne⟩ ↦ ⟨hm ▸ WithTop.natCast_ne_top m,
    (Nat.cast_injective (hm.symm.trans hm')) ▸ hne⟩, fun ⟨_, hne⟩ ↦ ⟨m, hm, hne⟩⟩

/-- For any integer sequence `w`, `returnZeroPos` is `1` plus the hitting time of `0` from time `0`
for the one-step shifted sequence `n ↦ w (n + 1)`. -/
theorem returnZeroPos_eq_one_add_hittingAfter_shift (w : ℕ → ℤ) :
    returnZeroPos (fun n (_ : Unit) ↦ w n) () =
      (1 : WithTop ℕ) + hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () := by
  rw [returnZeroPos_def]
  cases hu : hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () with
  | top =>
    rw [WithTop.add_top, hittingAfter_eq_top_iff]; intro j hj
    have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj
    simpa only [hj'] using hittingAfter_eq_top_iff.1 hu (j - 1) (Nat.zero_le _)
  | coe m =>
    have hwm : w (m + 1) = 0 :=
      (det_hittingAfter_eq_natCast_spec (hu.trans (withTop_coe_eq_natCast m))).2
    have hle :
        hittingAfter (fun n (_ : Unit) ↦ w n) {(0 : ℤ)} 1 () ≤ ((1 + m : ℕ) : WithTop ℕ) := by
      rw [← withTop_coe_eq_natCast]
      exact hittingAfter_le_of_mem (by omega) (by simpa [Nat.add_comm] using hwm)
    have hsum : (1 : WithTop ℕ) + (WithTop.some m : WithTop ℕ) = ((1 + m : ℕ) : WithTop ℕ) := by
      rw [withTop_coe_eq_natCast]; norm_cast
    rw [hsum]; refine le_antisymm hle ?_; rw [← not_lt]; intro hlt
    obtain ⟨r, hr, hr1, hwr⟩ := det_hittingAfter_ne_top_exists (ne_top_of_lt hlt)
    have hr_lt : r < 1 + m := Nat.cast_lt.1 (hr ▸ hlt)
    have hle_m : hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () ≤ (r - 1 : ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le _) (by simpa [Nat.sub_add_cancel hr1] using hwr)
    have hmr : m ≤ r - 1 := by simpa [hu] using hle_m
    omega

/-- For a left-continuous walk starting at `w 0 = 0`, returning to `0` before `-1` holds if and
only if `0 ≤ w 1` and the shifted walk `n ↦ w (n + 1)` hits `0` in finite time. -/
theorem returnZeroPos_lt_hittingNegOne_iff_shift {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) (hw0 : w 0 = 0) :
    returnZeroPos (fun n (_ : Unit) ↦ w n) () < hittingNegOne (fun n (_ : Unit) ↦ w n) () ↔
      0 ≤ w 1 ∧ hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () ≠ ⊤ := by
  constructor
  · intro hlt
    have hshift : hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () ≠ ⊤ := fun htop ↦
      ne_top_of_lt hlt (by rw [returnZeroPos_eq_one_add_hittingAfter_shift, htop, WithTop.add_top])
    refine ⟨?_, hshift⟩
    by_contra hlt0; have hstep0 := hw 0; simp only [Nat.zero_add] at hstep0
    have hw1 : w 1 = -1 := by omega
    have hle_neg : hittingNegOne (fun n (_ : Unit) ↦ w n) () ≤ 1 := by
      rw [hittingNegOne_def, ← WithTop.coe_one]; exact hittingAfter_le_of_mem (Nat.zero_le 1) hw1
    have hle_pos : (1 : WithTop ℕ) ≤ returnZeroPos (fun n (_ : Unit) ↦ w n) () := by
      rw [returnZeroPos_def, ← WithTop.coe_one]; exact le_hittingAfter ()
    exact not_le_of_gt hlt (hle_neg.trans hle_pos)
  · rintro ⟨hw1, hshift⟩; obtain ⟨m, hm, _, hwm⟩ := det_hittingAfter_ne_top_exists hshift
    have hτ0 : returnZeroPos (fun n (_ : Unit) ↦ w n) () = ((1 + m : ℕ) : WithTop ℕ) := by
      rw [returnZeroPos_eq_one_add_hittingAfter_shift, hm]; norm_cast
    rw [hτ0, hittingNegOne_def, ← not_le, ← withTop_coe_eq_natCast]
    intro hle_neg; obtain ⟨r, hr, hwr⟩ := hittingAfter_le_iff.1 hle_neg
    simp only [Set.mem_Icc, Set.mem_singleton_iff] at hr hwr
    have hr1 : 1 ≤ r := by
      by_contra hr0; have hr_zero : r = 0 := by omega
      rw [hr_zero, hw0] at hwr; norm_num at hwr
    have hr_le : w (r - 1 + 1) ≤ 0 := by rw [Nat.sub_add_cancel hr1, hwr]; omega
    obtain ⟨j, hj, hj0⟩ := exists_eq_of_le_of_le_of_neg_one_le_step
      (w := fun n ↦ w (n + 1)) (fun n ↦ hw (n + 1)) (Nat.zero_le (r - 1)) hr_le hw1
    have hm_le_j : m ≤ j := by
      have hle_j : hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () ≤ j :=
        hittingAfter_le_of_mem (Nat.zero_le j) hj0
      rw [hm] at hle_j; norm_cast at hle_j
    have hjr : j ≤ r - 1 := hj.2; have hrm : r = m + 1 := by omega
    rw [hrm, hwm] at hwr; omega

/-- When `w 0 = 0` and `0 ≤ w 1` for a left-continuous walk, returning to `0` before `-1` holds if
and only if `n ↦ w (n + 1)` hits `0` in finite time. -/
theorem returnZeroPos_lt_hittingNegOne_iff_of_nonneg {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) (hw0 : w 0 = 0) (hw1 : 0 ≤ w 1) :
    returnZeroPos (fun n (_ : Unit) ↦ w n) () < hittingNegOne (fun n (_ : Unit) ↦ w n) () ↔
      hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () ≠ ⊤ := by
  rw [returnZeroPos_lt_hittingNegOne_iff_shift hw hw0]; exact and_iff_right hw1

/-- Three-way trichotomy for a left-continuous path starting at `0`: either `w 1 = -1`, or
`returnZeroPos < hittingNegOne`, or `w n > 0` for all `n ≥ 1`. -/
theorem leftContinuous_start_zero_trichotomy {w : ℕ → ℤ}
    (hw : ∀ n, (-1 : ℤ) ≤ w (n + 1) - w n) (hw0 : w 0 = 0) :
    w 1 = -1 ∨
      returnZeroPos (fun n (_ : Unit) ↦ w n) () < hittingNegOne (fun n (_ : Unit) ↦ w n) () ∨
        (∀ n : ℕ, 1 ≤ n → 0 < w n) := by
  by_cases hpos : ∀ n : ℕ, 1 ≤ n → 0 < w n
  · exact Or.inr (Or.inr hpos)
  · push Not at hpos; obtain ⟨n, hn1, hwn⟩ := hpos
    by_cases hw1_neg : w 1 = -1
    · exact Or.inl hw1_neg
    · have hstep0 := hw 0; simp only [Nat.zero_add] at hstep0; have hw1 : 0 ≤ w 1 := by omega
      have hwn' : w (n - 1 + 1) ≤ 0 := by rwa [Nat.sub_add_cancel hn1]
      obtain ⟨j, _, hj0⟩ := exists_eq_of_le_of_le_of_neg_one_le_step
        (w := fun k ↦ w (k + 1)) (fun k ↦ hw (k + 1)) (Nat.zero_le (n - 1)) hwn' hw1
      have hne : hittingAfter (fun k (_ : Unit) ↦ w (k + 1)) {(0 : ℤ)} 0 () ≠ ⊤ :=
        fun htop ↦ hittingAfter_eq_top_iff.1 htop j (Nat.zero_le j) hj0
      exact Or.inr (Or.inl ((returnZeroPos_lt_hittingNegOne_iff_shift hw hw0).2 ⟨hw1, hne⟩))

/-- Bridge between deterministic unit-sample hitting times and general process hitting times. -/
theorem hittingAfter_const_eq_hittingAfter {Ω : Type*} (S : ℕ → Ω → ℤ) (s : Set ℤ) (k : ℕ)
    (ω : Ω) : hittingAfter (fun n (_ : Unit) ↦ S n ω) s k () = hittingAfter S s k ω := (rfl)

/-- Disjointness of `{S 1 = -1}` and `{returnZeroPos S < hittingNegOne S}`. -/
theorem disjoint_eval_one_neg_one_returnZeroPos_lt_hittingNegOne {Ω : Type*} (S : ℕ → Ω → ℤ) :
    Disjoint {ω | S 1 ω = -1} {ω | returnZeroPos S ω < hittingNegOne S ω} := by
  refine Set.disjoint_left.2 fun ω h1 hlt ↦ ?_; simp only [Set.mem_ofPred_eq] at h1 hlt
  have hle_neg : hittingNegOne S ω ≤ 1 := by
    rw [hittingNegOne_def, ← WithTop.coe_one]; exact hittingAfter_le_of_mem (Nat.zero_le 1) h1
  have hle_pos : (1 : WithTop ℕ) ≤ returnZeroPos S ω := by
    rw [returnZeroPos_def, ← WithTop.coe_one]; exact le_hittingAfter ω
  exact not_le_of_gt hlt (hle_neg.trans hle_pos)

/-- Disjointness of `{S 1 = -1}` and `{∀ n ≥ 1, 0 < S n}`. -/
theorem disjoint_eval_one_neg_one_pos_after_one {Ω : Type*} (S : ℕ → Ω → ℤ) :
    Disjoint {ω | S 1 ω = -1} {ω | ∀ n : ℕ, 1 ≤ n → 0 < S n ω} := by
  refine Set.disjoint_left.2 fun ω h1 hpos ↦ ?_
  simp only [Set.mem_ofPred_eq] at h1 hpos; have h0 := hpos 1 le_rfl; omega

/-- Disjointness of `{returnZeroPos S < hittingNegOne S}` and `{∀ n ≥ 1, 0 < S n}`. -/
theorem disjoint_returnZeroPos_lt_hittingNegOne_pos_after_one {Ω : Type*} (S : ℕ → Ω → ℤ) :
    Disjoint {ω | returnZeroPos S ω < hittingNegOne S ω} {ω | ∀ n : ℕ, 1 ≤ n → 0 < S n ω} := by
  refine Set.disjoint_left.2 fun ω hlt hpos ↦ ?_; simp only [Set.mem_ofPred_eq] at hlt hpos
  obtain ⟨n, hn1, hn0, _⟩ := (returnZeroPos_lt_hittingNegOne_iff S ω).1 hlt
  have h0 := hpos n hn1; omega

/-- The three-way partition covers all realizations where `S 0 = 0` and every step is `≥ -1`. -/
theorem leftContinuous_start_zero_subset_union {Ω : Type*} (S : ℕ → Ω → ℤ) :
    {ω | S 0 ω = 0 ∧ ∀ n : ℕ, (-1 : ℤ) ≤ S (n + 1) ω - S n ω} ⊆
      {ω | S 1 ω = -1} ∪ {ω | returnZeroPos S ω < hittingNegOne S ω} ∪
        {ω | ∀ n : ℕ, 1 ≤ n → 0 < S n ω} := by
  intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  rcases leftContinuous_start_zero_trichotomy (w := fun n ↦ S n ω) hω.2 hω.1 with h1 | hlt | hpos
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr hlt)
  · exact Or.inr hpos

end DeterministicPaths
end Papers.arxiv_2407_06903
