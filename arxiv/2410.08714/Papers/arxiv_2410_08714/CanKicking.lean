module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The Can-Kicking Process (Section 5.1)

This module formalizes the can-kicking process and Observation (`main.tex`, lines 615–638):
given `n` cans starting at positions `a : Fin n → ℝ` with `∀ j, a j ≤ t₀`, each can is repeatedly
kicked by i.i.d. `Exp(1)` distances until it passes `t₀`. Ordering the resulting positions
`t₁ < ⋯ < tₙ`, the spacings `dᵢ = tᵢ₊₁ - tᵢ` (`i = 0, …, n - 1`) are independent with
`dᵢ ~ Exp(n - i)`.

## Main definitions

* `canKickingMeasure`: i.i.d. `Exp(1)` kick sequences for `n` cans.
* `kickSum`, `kickCount`, `canOvershoot1D`: 1D renewal partial sums, first-passage time, and
  overshoot past a threshold `u ≥ 0`.
* `canPos`, `canSortedPos`, `canSpacings`: can positions when the can-kicker reaches `t₀` and
  their ordered spacings `t₁ - t₀, t₂ - t₁, …, tₙ - tₙ₋₁`.

## Main results

* `map_canOvershoot1D_eq_expMeasure`: memorylessness of the 1D exponential renewal overshoot.
* `map_orderSpacings_expMeasure`: order-statistic spacings of `n` i.i.d. `Exp(1)` variables are
  independent with rates `n, n - 1, …, 1`.
* `obs_can_kicking`: exact joint law of `canSpacings` (`main.tex`, Observation, lines 615–619).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Definitions for the can-kicking process -/

/-- Partial sum of the first `m` kicks of a single can. -/
def kickSum (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range m, x r

/-- Number of kicks until a can starting at distance `u` left of `t₀` strictly passes `t₀`. -/
def kickCount (u : ℝ) (x : ℕ → ℝ) : ℕ :=
  sInf {m : ℕ | u < kickSum x m}

/-- Overshoot `t - t₀` of a single can starting at distance `u = t₀ - a ≥ 0` left of `t₀`. -/
def canOvershoot1D (u : ℝ) (x : ℕ → ℝ) : ℝ :=
  kickSum x (kickCount u x) - u

/-- Probability measure on `n` independent sequences of i.i.d. `Exp(1)` kicks. -/
def canKickingMeasure (n : ℕ) : Measure (Fin n → ℕ → ℝ) :=
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  Measure.pi fun _ : Fin n => Measure.infinitePi fun _ : ℕ => expMeasure 1

/-- `canKickingMeasure n` is a probability measure. -/
instance isProbabilityMeasure_canKickingMeasure (n : ℕ) :
    IsProbabilityMeasure (canKickingMeasure n) := by
  unfold canKickingMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

/-- Position of can `j` when the can-kicker reaches `t₀` (starting from `a j ≤ t₀`). -/
def canPos {n : ℕ} (a : Fin n → ℝ) (t₀ : ℝ) (ω : Fin n → ℕ → ℝ) (j : Fin n) : ℝ :=
  a j + kickSum (ω j) (kickCount (t₀ - a j) (ω j))

/-- Sorted positions `t₁ ≤ ⋯ ≤ tₙ` of the `n` cans when the can-kicker reaches `t₀`. -/
def canSortedPos {n : ℕ} (a : Fin n → ℝ) (t₀ : ℝ) (ω : Fin n → ℕ → ℝ) : Fin n → ℝ :=
  canPos a t₀ ω ∘ Tuple.sort (canPos a t₀ ω)

/-- Spacings `d₀ = t₁ - t₀` and `dᵢ = tᵢ₊₁ - tᵢ` (`i = 1, …, n - 1`) of the cans when the
can-kicker reaches `t₀` (`main.tex`, line 618). -/
def canSpacings {n : ℕ} (a : Fin n → ℝ) (t₀ : ℝ) (ω : Fin n → ℕ → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 = 0 then
    canSortedPos a t₀ ω i - t₀
  else
    canSortedPos a t₀ ω i - canSortedPos a t₀ ω ⟨i.1 - 1, by omega⟩

/-- Cumulative differences of a sorted tuple (with `0`-th entry equal to the minimum). -/
def cumDiff {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 = 0 then z i else z i - z ⟨i.1 - 1, by omega⟩

/-- Order-statistic spacings of a tuple `y : Fin n → ℝ`. -/
def orderSpacings {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  cumDiff (y ∘ Tuple.sort y)

/-- Cumulative sum map `(d₀, …, dₙ₋₁) ↦ (d₀, d₀ + d₁, …, ∑ j, dⱼ)`. -/
def cumSum {n : ℕ} (d : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), d j

/-! ### Part 1: 1D Exponential Renewal Overshoot -/

/-- Single-can i.i.d. `Exp(1)` kick-sequence measure. -/
def expSeqMeasure : Measure (ℕ → ℝ) :=
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  Measure.infinitePi fun _ : ℕ => expMeasure 1

/-- `expSeqMeasure` is a probability measure. -/
instance isProbabilityMeasure_expSeqMeasure : IsProbabilityMeasure expSeqMeasure := by
  unfold expSeqMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

private theorem measurable_kickSum (m : ℕ) : Measurable (fun x : ℕ → ℝ => kickSum x m) :=
  Finset.measurable_sum _ fun r _ => measurable_pi_apply r

private theorem measurable_kickCount (u : ℝ) : Measurable (kickCount u) := by
  refine measurable_to_countable' fun m => ?_
  by_cases hm : m = 0
  · subst hm
    have hset : kickCount u ⁻¹' {0} =
        {x : ℕ → ℝ | u < kickSum x 0} ∪ ⋂ k : ℕ, {x : ℕ → ℝ | kickSum x k ≤ u} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq, kickCount]
      constructor
      · intro h0
        by_cases hne : {k : ℕ | u < kickSum x k}.Nonempty
        · left
          have hmem := Nat.sInf_mem hne
          rwa [h0] at hmem
        · right
          intro k
          by_contra hlt
          exact hne ⟨k, not_le.mp hlt⟩
      · rintro (h0 | hall)
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
        · have hemp : {k : ℕ | u < kickSum x k} = ∅ := by
            ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact hall k
          rw [hemp, Nat.sInf_empty]
    rw [hset]
    exact (measurableSet_lt measurable_const (measurable_kickSum 0)).union
      (MeasurableSet.iInter fun k => measurableSet_le (measurable_kickSum k) measurable_const)
  · have hset : kickCount u ⁻¹' {m} =
        {x : ℕ → ℝ | u < kickSum x m} ∩
          ⋂ (k : ℕ), ⋂ (_ : k < m), {x : ℕ → ℝ | kickSum x k ≤ u} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
        kickCount]
      constructor
      · intro h
        have hne : {k : ℕ | u < kickSum x k}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Nat.sInf_empty] at h
          exact hm h.symm
        refine ⟨h ▸ Nat.sInf_mem hne, fun k hk => ?_⟩
        by_contra hlt
        have hle := Nat.sInf_le (s := {j : ℕ | u < kickSum x j}) (not_le.mp hlt)
        omega
      · rintro ⟨hm_lt, hprev⟩
        apply le_antisymm (Nat.sInf_le (s := {j : ℕ | u < kickSum x j}) hm_lt)
        by_contra hlt
        have hmem := Nat.sInf_mem (s := {j : ℕ | u < kickSum x j}) ⟨m, hm_lt⟩
        change u < kickSum x (sInf {j : ℕ | u < kickSum x j}) at hmem
        have hle := hprev _ (not_le.mp hlt)
        linarith
    rw [hset]
    exact (measurableSet_lt measurable_const (measurable_kickSum m)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_kickSum k) measurable_const)

/-- Measurability of `canOvershoot1D u`. -/
theorem measurable_canOvershoot1D (u : ℝ) : Measurable (canOvershoot1D u) := by
  have h1 : Measurable (fun x : ℕ → ℝ => kickSum x (kickCount u x)) := by
    intro S hS
    have hpre : (fun x : ℕ → ℝ => kickSum x (kickCount u x)) ⁻¹' S =
        ⋃ m : ℕ, (kickCount u ⁻¹' {m}) ∩ ((fun x => kickSum x m) ⁻¹' S) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hx => ⟨kickCount u x, rfl, hx⟩, fun ⟨m, hm, hx⟩ => hm ▸ hx⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m =>
      ((measurable_kickCount u) (MeasurableSet.singleton m)).inter ((measurable_kickSum m) hS)
  exact h1.sub measurable_const

/-- Almost surely under `expSeqMeasure`, every kick is strictly positive and infinitely many
kicks exceed `1`. -/
private theorem ae_pos_and_unbounded_expSeq :
    ∀ᵐ x ∂expSeqMeasure, (∀ r : ℕ, 0 < x r) ∧ (∀ M : ℕ, ∃ r ≥ M, 1 < x r) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpos : ∀ᵐ x ∂expSeqMeasure, ∀ r : ℕ, 0 < x r := by
    rw [ae_all_iff]
    intro r
    have hnull : expSeqMeasure {x : ℕ → ℝ | ¬ 0 < x r} = 0 := by
      have hset : {x : ℕ → ℝ | ¬ 0 < x r} =
          Set.pi (({r} : Finset ℕ) : Set ℕ) (fun _ => Iic (0 : ℝ)) := by
        ext x; simp [not_lt]
      rw [hset, expSeqMeasure,
        Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic,
        Finset.prod_singleton]
      have hpos1 := TauCeti.Probability.ae_pos_expMeasure (1 : ℝ)
      rw [ae_iff] at hpos1
      convert hpos1 using 2
      ext t; simp [not_lt]
    rw [ae_iff]
    exact hnull
  have hunb : ∀ᵐ x ∂expSeqMeasure, ∀ M : ℕ, ∃ r ≥ M, 1 < x r := by
    rw [ae_all_iff]
    intro M
    rw [ae_iff]
    have hnull : expSeqMeasure {x : ℕ → ℝ | ∀ r ≥ M, x r ≤ 1} = 0 := by
      have hp_lt : expMeasure 1 (Iic (1 : ℝ)) < 1 := by
        have hcomp : expMeasure 1 (Iic (1 : ℝ)) + expMeasure 1 (Ioi (1 : ℝ)) = 1 := by
          rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
            Set.Iic_union_Ioi, measure_univ]
        have hpos_tail : 0 < expMeasure 1 (Ioi (1 : ℝ)) := by
          rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
          simp only [zero_le_one, ↓reduceIte, mul_one, ENNReal.ofReal_pos]
          exact Real.exp_pos (-1)
        by_contra hge
        have h1 : expMeasure 1 (Iic (1 : ℝ)) = 1 :=
          le_antisymm (prob_le_one) (not_lt.mp hge)
        rw [h1] at hcomp
        have h0 : expMeasure 1 (Ioi (1 : ℝ)) = 0 := by
          have := ENNReal.add_right_inj (ENNReal.one_ne_top) |>.mp (hcomp.trans (add_zero 1).symm)
          exact this
        exact hpos_tail.ne' h0
      have hle : ∀ K : ℕ,
          expSeqMeasure {x : ℕ → ℝ | ∀ r ≥ M, x r ≤ 1} ≤ (expMeasure 1 (Iic (1 : ℝ))) ^ K := by
        intro K
        let I : Finset ℕ := Finset.Ico M (M + K)
        have hsub : {x : ℕ → ℝ | ∀ r ≥ M, x r ≤ 1} ⊆
            Set.pi (I : Set ℕ) (fun _ => Iic (1 : ℝ)) := by
          intro x hx r hr
          simp only [I, Finset.coe_Ico, mem_Ico] at hr
          exact hx r hr.1
        calc
          expSeqMeasure {x : ℕ → ℝ | ∀ r ≥ M, x r ≤ 1}
              ≤ expSeqMeasure (Set.pi (I : Set ℕ) (fun _ => Iic (1 : ℝ))) := measure_mono hsub
          _ = ∏ _r ∈ I, expMeasure 1 (Iic (1 : ℝ)) := by
                rw [expSeqMeasure]
                exact Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic
          _ = (expMeasure 1 (Iic (1 : ℝ))) ^ K := by
                rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
      have htend : Filter.Tendsto (fun K : ℕ => (expMeasure 1 (Iic (1 : ℝ))) ^ K)
          Filter.atTop (nhds 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt
      exact le_antisymm (ge_of_tendsto' htend hle) bot_le
    convert hnull using 2
    ext x; simp [not_lt]
  filter_upwards [hpos, hunb] with x h1 h2 using ⟨h1, h2⟩

/-- Deterministic consequence: positive kicks with infinitely many `> 1` exceed any threshold. -/
private theorem exists_gt_kickSum {x : ℕ → ℝ} (hpos : ∀ r, 0 < x r)
    (hunb : ∀ M : ℕ, ∃ r ≥ M, 1 < x r) (u : ℝ) : ∃ m : ℕ, u < kickSum x m := by
  suffices h : ∀ k : ℕ, ∃ m : ℕ, (k : ℝ) ≤ kickSum x m by
    obtain ⟨m, hm⟩ := h (Nat.floor (max u 0) + 1)
    refine ⟨m, lt_of_lt_of_le ?_ hm⟩
    have h1 : max u 0 < (Nat.floor (max u 0) + 1 : ℝ) := Nat.lt_floor_add_one (max u 0)
    have h2 : u ≤ max u 0 := le_max_left u 0
    push_cast; linarith
  intro k
  induction k with
  | zero => exact ⟨0, by simp [kickSum]⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨r, hrm, hr1⟩ := hunb m
    refine ⟨r + 1, ?_⟩
    have hsplit : kickSum x (r + 1) = kickSum x m + ∑ j ∈ Finset.Ico m (r + 1), x j := by
      unfold kickSum
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ r + 1)]
    have htail : x r ≤ ∑ j ∈ Finset.Ico m (r + 1), x j := by
      refine Finset.single_le_sum (fun j _ => le_of_lt (hpos j)) ?_
      simp only [Finset.mem_Ico]; omega
    rw [hsplit]
    push_cast; linarith

/-- Under `expSeqMeasure`, the finite prefix projection `(x 0, …, x m)` has law
`Measure.pi (fun _ : Fin (m + 1) => expMeasure 1)`. -/
private theorem expSeqMeasure_map_prefix (m : ℕ) :
    expSeqMeasure.map (fun (x : ℕ → ℝ) (r : Fin (m + 1)) => x r.1) =
      Measure.pi (fun _ : Fin (m + 1) => expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let e : Fin (m + 1) ≃ (Finset.range (m + 1) : Set ℕ) :=
    { toFun := fun r => ⟨r.1, Finset.mem_coe.mpr (Finset.mem_range.mpr r.2)⟩
      invFun := fun r => ⟨r.1, Finset.mem_range.mp (Finset.mem_coe.mp r.2)⟩
      left_inv := fun r => Fin.ext rfl
      right_inv := fun r => Subtype.ext rfl }
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) e.symm
  have hcomp : (fun (x : ℕ → ℝ) (r : Fin (m + 1)) => x r.1) =
      g ∘ (Finset.range (m + 1)).restrict := by
    funext x r
    simp [g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  rw [hcomp, ← Measure.map_map g.measurable (Finset.measurable_restrict (Finset.range (m + 1))),
    expSeqMeasure, Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e.symm (fun _ => expMeasure 1)

/-- One-step renewal memorylessness: for fixed `m : ℕ` and `u, y ≥ 0`, the probability that
passage occurs at kick `m + 1` with overshoot `> y` equals `exp(-y)` times the probability that
passage occurs at kick `m + 1`. -/
private theorem expSeqMeasure_overshoot_step (m : ℕ) {u y : ℝ} (hy : 0 ≤ y) :
    expSeqMeasure {x : ℕ → ℝ | kickSum x m ≤ u ∧ u + y < kickSum x (m + 1)} =
      ENNReal.ofReal (Real.exp (-y)) *
        expSeqMeasure {x : ℕ → ℝ | kickSum x m ≤ u ∧ u < kickSum x (m + 1)} := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let proj : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun x r => x r.1
  have hproj : Measurable proj := measurable_pi_iff.mpr fun r => measurable_pi_apply r.1
  let B' : Set (Fin (m + 1) → ℝ) :=
    {v | (∑ r : Fin m, v r.castSucc) ≤ u ∧ u + y < (∑ r : Fin m, v r.castSucc) + v (Fin.last m)}
  let A' : Set (Fin (m + 1) → ℝ) :=
    {v | (∑ r : Fin m, v r.castSucc) ≤ u ∧ u < (∑ r : Fin m, v r.castSucc) + v (Fin.last m)}
  have hsum_m : Measurable (fun v : Fin (m + 1) → ℝ => ∑ r : Fin m, v r.castSucc) :=
    Finset.measurable_sum _ fun r _ => measurable_pi_apply r.castSucc
  have hsum_last_m : Measurable
      (fun v : Fin (m + 1) → ℝ => (∑ r : Fin m, v r.castSucc) + v (Fin.last m)) :=
    hsum_m.add (measurable_pi_apply (Fin.last m))
  have hB_meas : MeasurableSet B' :=
    (measurableSet_le hsum_m measurable_const).inter
      (measurableSet_lt measurable_const hsum_last_m)
  have hA_meas : MeasurableSet A' :=
    (measurableSet_le hsum_m measurable_const).inter
      (measurableSet_lt measurable_const hsum_last_m)
  have hsum_eq : ∀ (x : ℕ → ℝ), kickSum x m = ∑ r : Fin m, (proj x) r.castSucc := fun x => by
    unfold kickSum
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have hsum_succ : ∀ (x : ℕ → ℝ),
      kickSum x (m + 1) = (∑ r : Fin m, (proj x) r.castSucc) + (proj x) (Fin.last m) := fun x => by
    rw [kickSum, Finset.sum_range_succ, ← kickSum, hsum_eq]
    rfl
  have hB_pre : {x : ℕ → ℝ | kickSum x m ≤ u ∧ u + y < kickSum x (m + 1)} = proj ⁻¹' B' := by
    ext x; simp [B', hsum_eq, hsum_succ]
  have hA_pre : {x : ℕ → ℝ | kickSum x m ≤ u ∧ u < kickSum x (m + 1)} = proj ⁻¹' A' := by
    ext x; simp [A', hsum_eq, hsum_succ]
  rw [hB_pre, hA_pre, ← Measure.map_apply hproj hB_meas, ← Measure.map_apply hproj hA_meas,
    expSeqMeasure_map_prefix m]
  -- Split off the last coordinate `Fin.last m` via `piFinSuccAbove`
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (m + 1) => expMeasure 1)
      ((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => expMeasure 1) (Fin.last m)
  let B'' : Set (ℝ × (Fin m → ℝ)) :=
    {p | (∑ r : Fin m, p.2 r) ≤ u ∧ u + y < (∑ r : Fin m, p.2 r) + p.1}
  let A'' : Set (ℝ × (Fin m → ℝ)) :=
    {p | (∑ r : Fin m, p.2 r) ≤ u ∧ u < (∑ r : Fin m, p.2 r) + p.1}
  have hsum2 : Measurable (fun p : ℝ × (Fin m → ℝ) => ∑ r : Fin m, p.2 r) :=
    Finset.measurable_sum _ fun r _ => (measurable_pi_apply r).comp measurable_snd
  have hB''_meas : MeasurableSet B'' :=
    (measurableSet_le hsum2 measurable_const).inter
      (measurableSet_lt measurable_const (hsum2.add measurable_fst))
  have hA''_meas : MeasurableSet A'' :=
    (measurableSet_le hsum2 measurable_const).inter
      (measurableSet_lt measurable_const (hsum2.add measurable_fst))
  have hB_e : B' = e ⁻¹' B'' := by
    ext v; simp [B', B'', e, MeasurableEquiv.piFinSuccAbove, Fin.init_def]
  have hA_e : A' = e ⁻¹' A'' := by
    ext v; simp [A', A'', e, MeasurableEquiv.piFinSuccAbove, Fin.init_def]
  rw [hB_e, hA_e, hmp.measure_preimage hB''_meas.nullMeasurableSet,
    hmp.measure_preimage hA''_meas.nullMeasurableSet,
    Measure.prod_apply_symm hB''_meas, Measure.prod_apply_symm hA''_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  by_cases hw : (∑ r : Fin m, w r) ≤ u
  · have hs : 0 ≤ u - ∑ r : Fin m, w r := sub_nonneg.mpr hw
    have hsy : 0 ≤ u - (∑ r : Fin m, w r) + y := add_nonneg hs hy
    have hsecB : (fun t : ℝ => (t, w)) ⁻¹' B'' = Ioi (u - (∑ r : Fin m, w r) + y) := by
      ext t; simp only [B'', mem_preimage, mem_ofPred_eq, mem_Ioi, hw, true_and]; constructor <;>
        intro h <;> linarith
    have hsecA : (fun t : ℝ => (t, w)) ⁻¹' A'' = Ioi (u - ∑ r : Fin m, w r) := by
      ext t; simp only [A'', mem_preimage, mem_ofPred_eq, mem_Ioi, hw, true_and]; constructor <;>
        intro h <;> linarith
    rw [hsecB, hsecA,
      TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one,
      TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
    simp only [hsy, hs, ↓reduceIte, one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; ring
  · have hsecB : (fun t : ℝ => (t, w)) ⁻¹' B'' = ∅ := by
      ext t; simp [B'', hw]
    have hsecA : (fun t : ℝ => (t, w)) ⁻¹' A'' = ∅ := by
      ext t; simp [A'', hw]
    rw [hsecB, hsecA, measure_empty, mul_zero]

/-- **1D Exponential Renewal Overshoot**: if a single can starts at distance `u ≥ 0` left of `t₀`
and receives i.i.d. `Exp(1)` kicks until it passes `t₀`, then its overshoot `canOvershoot1D u`
has distribution `Exp(1)`. -/
theorem map_canOvershoot1D_eq_expMeasure {u : ℝ} (hu : 0 ≤ u) :
    expSeqMeasure.map (canOvershoot1D u) = expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expSeqMeasure.map (canOvershoot1D u)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_canOvershoot1D u).aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_Iic _ _ fun y => ?_
  -- Reduce `Iic y` equality to `Ioi y` equality using total mass `1`
  have hcompl : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Iic y) = 1 - ν (Ioi y) := fun ν _ => by
    have h := measure_union (Set.Iic_disjoint_Ioi (a := y) (b := y) le_rfl) measurableSet_Ioi
      (μ := ν)
    rw [Set.Iic_union_Ioi, measure_univ] at h
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top ν _) h.symm
  rw [hcompl, hcompl]
  congr 1
  rw [Measure.map_apply (measurable_canOvershoot1D u) measurableSet_Ioi]
  by_cases hy : 0 ≤ y
  · -- Partition by `kickCount u x = m + 1`
    let A : ℕ → Set (ℕ → ℝ) := fun m =>
      {x : ℕ → ℝ | kickSum x m ≤ u ∧ u < kickSum x (m + 1)}
    let B : ℕ → Set (ℕ → ℝ) := fun m =>
      {x : ℕ → ℝ | kickSum x m ≤ u ∧ u + y < kickSum x (m + 1)}
    have hmeas_A : ∀ m, MeasurableSet (A m) := fun m =>
      (measurableSet_le (measurable_kickSum m) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_kickSum (m + 1)))
    have hmeas_B : ∀ m, MeasurableSet (B m) := fun m =>
      (measurableSet_le (measurable_kickSum m) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_kickSum (m + 1)))
    let Good : Set (ℕ → ℝ) := {x : ℕ → ℝ | (∀ r, 0 < x r) ∧ (∀ M : ℕ, ∃ r ≥ M, 1 < x r)}
    have hGood_ae : ∀ᵐ x ∂expSeqMeasure, x ∈ Good := ae_pos_and_unbounded_expSeq
    have hGood_meas : MeasurableSet Good := by
      have heq : Good = (⋂ r : ℕ, {x : ℕ → ℝ | 0 < x r}) ∩
          (⋂ M : ℕ, ⋃ r : ℕ, ⋃ (_ : M ≤ r), {x : ℕ → ℝ | 1 < x r}) := by
        ext x; simp [Good]
      rw [heq]
      exact (MeasurableSet.iInter fun r =>
          measurableSet_lt measurable_const (measurable_pi_apply r)).inter
        (MeasurableSet.iInter fun M => MeasurableSet.iUnion fun r =>
          MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (measurable_pi_apply r))
    -- On `Good`, `kickSum x` is strictly increasing, so `kickCount u x = m + 1 ↔ x ∈ A m`
    have hstrict : ∀ {x : ℕ → ℝ}, (∀ r, 0 < x r) → StrictMono (kickSum x) := by
      intro x hpos a b hab
      have hsplit : kickSum x b = kickSum x a + ∑ j ∈ Finset.Ico a b, x j := by
        unfold kickSum
        rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hab)]
      have hsum_pos : 0 < ∑ j ∈ Finset.Ico a b, x j :=
        Finset.sum_pos (fun j _ => hpos j) (Finset.nonempty_Ico.mpr hab)
      linarith
    have hkick_iff : ∀ {x : ℕ → ℝ}, x ∈ Good → ∀ m : ℕ, kickCount u x = m + 1 ↔ x ∈ A m := by
      intro x hx m
      have hmono := hstrict hx.1
      have hne : {k : ℕ | u < kickSum x k}.Nonempty := exists_gt_kickSum hx.1 hx.2 u
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · by_contra hlt
          have hle : kickCount u x ≤ m :=
            Nat.sInf_le (s := {k : ℕ | u < kickSum x k}) (not_le.mp hlt)
          omega
        · have hmem : u < kickSum x (kickCount u x) := Nat.sInf_mem hne
          rwa [h] at hmem
      · rintro ⟨hm_le, hm_gt⟩
        apply le_antisymm (Nat.sInf_le (s := {k : ℕ | u < kickSum x k}) hm_gt)
        by_contra hlt
        have hmem : u < kickSum x (kickCount u x) := Nat.sInf_mem hne
        have hle_m : kickCount u x ≤ m := by
          have : ¬ m + 1 ≤ kickCount u x := hlt
          omega
        have hle_sum : kickSum x (kickCount u x) ≤ kickSum x m := hmono.monotone hle_m
        linarith
    have hA_disj : Pairwise (Function.onFun Disjoint fun m => Good ∩ A m) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      have h1 := (hkick_iff hx1.1 m₁).mpr hx1.2
      have h2 := (hkick_iff hx1.1 m₂).mpr hx2.2
      omega
    have hB_disj : Pairwise (Function.onFun Disjoint fun m => Good ∩ B m) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      have h1 : x ∈ A m₁ := ⟨hx1.2.1, by linarith [hx1.2.2]⟩
      have h2 : x ∈ A m₂ := ⟨hx2.2.1, by linarith [hx2.2.2]⟩
      have hk1 := (hkick_iff hx1.1 m₁).mpr h1
      have hk2 := (hkick_iff hx1.1 m₂).mpr h2
      omega
    have hUnionA : (Set.univ : Set (ℕ → ℝ)) =ᵐ[expSeqMeasure] ⋃ m : ℕ, (Good ∩ A m) := by
      filter_upwards [hGood_ae] with x hx
      simp only [mem_univ, mem_iUnion, mem_inter_iff, true_iff]
      have hne : {k : ℕ | u < kickSum x k}.Nonempty := exists_gt_kickSum hx.1 hx.2 u
      have hpos_k : 0 < kickCount u x := by
        by_contra h0
        have h0' : kickCount u x = 0 := by omega
        have hmem : u < kickSum x (kickCount u x) := Nat.sInf_mem hne
        rw [h0', kickSum, Finset.range_zero, Finset.sum_empty] at hmem
        linarith
      refine ⟨kickCount u x - 1, hx, (hkick_iff hx (kickCount u x - 1)).mp ?_⟩
      omega
    have hUnionB : canOvershoot1D u ⁻¹' Ioi y =ᵐ[expSeqMeasure] ⋃ m : ℕ, (Good ∩ B m) := by
      filter_upwards [hGood_ae] with x hx
      simp only [mem_preimage, mem_Ioi, canOvershoot1D, mem_iUnion, mem_inter_iff]
      constructor
      · intro hgt
        have hne : {k : ℕ | u < kickSum x k}.Nonempty := exists_gt_kickSum hx.1 hx.2 u
        have hpos_k : 0 < kickCount u x := by
          by_contra h0
          have h0' : kickCount u x = 0 := by omega
          have hmem : u < kickSum x (kickCount u x) := Nat.sInf_mem hne
          rw [h0', kickSum, Finset.range_zero, Finset.sum_empty] at hmem
          linarith
        refine ⟨kickCount u x - 1, hx, ?_, ?_⟩
        · exact ((hkick_iff hx (kickCount u x - 1)).mp (by omega)).1
        · have heq : kickCount u x - 1 + 1 = kickCount u x := by omega
          rw [heq]; linarith
      · rintro ⟨m, _, hm_le, hm_gt⟩
        have hA : x ∈ A m := ⟨hm_le, by linarith⟩
        rw [(hkick_iff hx m).mpr hA]
        linarith
    have hGA : ∀ m, expSeqMeasure (Good ∩ A m) = expSeqMeasure (A m) := fun m => by
      refine measure_congr ?_
      filter_upwards [hGood_ae] with x hx
      simp [hx]
    have hGB : ∀ m, expSeqMeasure (Good ∩ B m) = expSeqMeasure (B m) := fun m => by
      refine measure_congr ?_
      filter_upwards [hGood_ae] with x hx
      simp [hx]
    have hsumA : ∑' m : ℕ, expSeqMeasure (A m) = 1 := by
      have h1 := measure_congr hUnionA
      rw [measure_univ, measure_iUnion hA_disj (fun m => hGood_meas.inter (hmeas_A m))] at h1
      simp_rw [hGA] at h1
      exact h1.symm
    have hstepBA : ∀ m : ℕ,
        expSeqMeasure (B m) = ENNReal.ofReal (Real.exp (-y)) * expSeqMeasure (A m) := fun m =>
      expSeqMeasure_overshoot_step m hy
    rw [measure_congr hUnionB, measure_iUnion hB_disj (fun m => hGood_meas.inter (hmeas_B m))]
    simp_rw [hGB, hstepBA]
    rw [ENNReal.tsum_mul_left, hsumA, mul_one,
      TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
    simp only [hy, ↓reduceIte, one_mul]
  · -- Case `y < 0`: a.s. `0 < canOvershoot1D u x`, so `y < canOvershoot1D u x` has probability `1`
    have hae : canOvershoot1D u ⁻¹' Ioi y =ᵐ[expSeqMeasure] Set.univ := by
      filter_upwards [ae_pos_and_unbounded_expSeq] with x ⟨hpos, hunb⟩
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, canOvershoot1D]
      have hne : {k : ℕ | u < kickSum x k}.Nonempty := exists_gt_kickSum hpos hunb u
      have hmem := Nat.sInf_mem hne
      change u < kickSum x (kickCount u x) at hmem
      linarith
    rw [measure_congr hae, measure_univ,
      TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
    simp only [hy, ↓reduceIte, ENNReal.ofReal_one]

/-! ### Part 2: Volume-Preserving Cumulative Sum & Order-Statistic Spacings -/

/-- A horizontal shear `(x, w) ↦ (x + g w, w)` preserves `volume.prod ν` for any measurable `g`
and σ-finite `ν`. -/
theorem measurePreserving_shear_left {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {g : α → ℝ} (hg : Measurable g) :
    MeasurePreserving (fun p : ℝ × α => (p.1 + g p.2, p.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  have hmeas : Measurable (fun p : ℝ × α => (p.1 + g p.2, p.2)) :=
    (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext E hE
  rw [Measure.map_apply hmeas hE, Measure.prod_apply_symm (hmeas hE), Measure.prod_apply_symm hE]
  refine lintegral_congr fun w => ?_
  have hsec : (fun t : ℝ => (t, w)) ⁻¹' ((fun p : ℝ × α => (p.1 + g p.2, p.2)) ⁻¹' E) =
      (· + g w) ⁻¹' ((fun t : ℝ => (t, w)) ⁻¹' E) := by
    ext t; simp
  rw [hsec, measure_preimage_add_right]

/-- `cumSum` and `cumDiff` are mutual inverses: `cumDiff (cumSum d) = d`. -/
theorem cumDiff_cumSum {n : ℕ} (d : Fin n → ℝ) : cumDiff (cumSum d) = d := by
  funext i
  unfold cumDiff cumSum
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceDIte]
    have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => Fin.ext (by have : j.1 ≤ i.1 := hj; omega), fun h => h ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
  · simp only [hi, ↓reduceDIte]
    have hfilt : Finset.univ.filter (· ≤ i) =
        insert i (Finset.univ.filter (· ≤ ⟨i.1 - 1, by omega⟩)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    rw [hfilt, Finset.sum_insert hnot]
    ring

/-- `cumSum (cumDiff z) = z`. -/
theorem cumSum_cumDiff {n : ℕ} (z : Fin n → ℝ) : cumSum (cumDiff z) = z := by
  funext k
  induction hk : k.1 generalizing k with
  | zero =>
    unfold cumSum
    have hfilt : Finset.univ.filter (· ≤ k) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => Fin.ext (by have : j.1 ≤ k.1 := hj; omega), fun h => h ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton, cumDiff]
    simp only [hk, ↓reduceDIte]
  | succ m ih =>
    unfold cumSum
    have hfilt : Finset.univ.filter (· ≤ k) =
        insert k (Finset.univ.filter (· ≤ ⟨m, by omega⟩)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnot : k ∉ Finset.univ.filter (· ≤ (⟨m, by omega⟩ : Fin n)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    rw [hfilt, Finset.sum_insert hnot]
    have hih : ∑ j ∈ Finset.univ.filter (· ≤ (⟨m, by omega⟩ : Fin n)), cumDiff z j =
        z ⟨m, by omega⟩ := ih ⟨m, by omega⟩ rfl
    rw [hih, cumDiff]
    have hne : k.1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have hkm : (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hkm]
    ring

/-- Measurability of `cumSum`. -/
theorem measurable_cumSum (n : ℕ) : Measurable (cumSum (n := n)) :=
  measurable_pi_iff.mpr fun _ => Finset.measurable_sum _ fun j _ => measurable_pi_apply j

/-- Measurability of `cumDiff`. -/
theorem measurable_cumDiff (n : ℕ) : Measurable (cumDiff (n := n)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold cumDiff
  split_ifs
  · exact measurable_pi_apply i
  · exact (measurable_pi_apply i).sub (measurable_pi_apply _)

/-- `cumSum` preserves Lebesgue measure on `Fin n → ℝ`. -/
theorem measurePreserving_cumSum (n : ℕ) :
    MeasurePreserving (cumSum (n := n)) (volume : Measure (Fin n → ℝ)) volume := by
  induction n with
  | zero =>
    refine ⟨measurable_cumSum 0, ?_⟩
    ext s _
    have hmap : cumSum (n := 0) = id := funext fun x => funext fun i => i.elim0
    rw [hmap, Measure.map_id]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have he : MeasurePreserving e volume
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    let g : (Fin n → ℝ) → ℝ := fun w => if hn : 0 < n then w ⟨n - 1, by omega⟩ else 0
    have hg : Measurable g := by
      dsimp only [g]
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    have hstep1 : MeasurePreserving (Prod.map id (cumSum (n := n)))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (MeasurePreserving.id volume).prod ih
    have hstep2 := measurePreserving_shear_left (ν := (volume : Measure (Fin n → ℝ))) hg
    have hcomp : MeasurePreserving
        (e.symm ∘ (fun p : ℝ × (Fin n → ℝ) => (p.1 + g p.2, p.2)) ∘
          Prod.map id (cumSum (n := n)) ∘ e) volume volume :=
      he.symm.comp (hstep2.comp (hstep1.comp he))
    have hfun : (e.symm ∘ (fun p : ℝ × (Fin n → ℝ) => (p.1 + g p.2, p.2)) ∘
        Prod.map id (cumSum (n := n)) ∘ e) = cumSum (n := n + 1) := by
      funext d k
      dsimp only [Function.comp_apply, Prod.map]
      refine Fin.lastCases ?_ ?_ k
      · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_apply,
          Fin.insertNthEquiv_symm_apply, Fin.insertNth_apply_same, id_eq]
        unfold cumSum
        have hall : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
          ext j; simp [Fin.le_last]
        rw [hall, Fin.sum_univ_castSucc, add_comm]
        congr 1
        dsimp only [g]
        split_ifs with hn
        · have hfilt : Finset.univ.filter (· ≤ (⟨n - 1, by omega⟩ : Fin n)) = Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              Fin.le_iff_val_le_val]
            have := j.2; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Fin.removeNth, Fin.succAbove_last]
        · have hn0 : n = 0 := by omega
          subst hn0
          simp
      · intro j
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_apply,
          Fin.insertNthEquiv_symm_apply, id_eq]
        rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]
        unfold cumSum
        have hfilt : Finset.univ.filter (· ≤ (Fin.last n).succAbove j) =
            (Finset.univ.filter (· ≤ j)).map Fin.castSuccEmb := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.succAbove_last]
          constructor
          · intro hx
            have hxlt : x.1 < n := lt_of_le_of_lt hx j.2
            exact ⟨⟨x.1, hxlt⟩, hx, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ha
        rw [hfilt, Finset.sum_map]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Fin.removeNth, Fin.succAbove_last]
    rwa [hfun] at hcomp

/-- `cumSum d` has all entries strictly positive and strictly increasing iff `∀ i, 0 < d i`. -/
private theorem cumSum_mem_cone_iff {n : ℕ} (d : Fin n → ℝ) :
    ((∀ k : Fin n, 0 < cumSum d k) ∧ StrictMono (cumSum d)) ↔ ∀ i : Fin n, 0 < d i := by
  constructor
  · rintro ⟨hpos, hmono⟩ i
    have h := congrFun (cumDiff_cumSum d) i
    rw [← h, cumDiff]
    split_ifs with hi
    · exact hpos i
    · have hlt : (⟨i.1 - 1, by omega⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (by omega)
      linarith [hmono hlt]
  · intro hd
    refine ⟨fun k => ?_, fun a b hab => ?_⟩
    · unfold cumSum
      exact Finset.sum_pos (fun j _ => hd j) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
    · unfold cumSum
      have hsub : Finset.univ.filter (· ≤ a) ⊂ Finset.univ.filter (· ≤ b) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.trans (le_of_lt hab)
        · have hb : b ∈ Finset.univ.filter (· ≤ b) := by simp
          rw [← heq] at hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact not_le_of_gt hab hb
      obtain ⟨x, hxb, hxa⟩ := Finset.exists_of_ssubset hsub
      exact Finset.sum_lt_sum_of_subset hsub.subset hxb hxa (hd x) (fun y _ _ => le_of_lt (hd y))

/-- Sum of cumulative sums: `∑ k, cumSum d k = ∑ i, (n - i) * d i`. -/
private theorem sum_cumSum {n : ℕ} (d : Fin n → ℝ) :
    ∑ k : Fin n, cumSum d k = ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i := by
  unfold cumSum
  have h1 : ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· ≤ k), d j =
      ∑ k : Fin n, ∑ j : Fin n, if j ≤ k then d j else 0 := by
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun k : Fin n => i ≤ k)).card = n - i.1 := by
    have himg : (Finset.univ.filter (fun k : Fin n => i ≤ k)).image Fin.val =
        Finset.Ico i.1 n := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.2⟩
      · rintro ⟨ha1, ha2⟩; exact ⟨⟨a, ha2⟩, ha1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  rw [hcard]

/-- Product identity: `∏ i : Fin n, (n - i) = n!`. -/
private theorem prod_sub_fin_eq_factorial (n : ℕ) :
    ∏ i : Fin n, (n - i.1) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]

/-- Adding a constant `c` commutes with sorting: `sort(c + y) = c + sort(y)`. -/
theorem comp_sort_add_const {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    (fun j => c + y j) ∘ Tuple.sort (fun j => c + y j) =
      fun k => c + (y ∘ Tuple.sort y) k := by
  have hmono : Monotone ((fun j => c + y j) ∘ Tuple.sort y) := fun a b hab =>
    add_le_add le_rfl (Tuple.monotone_sort y hab)
  have h1 := Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun j => c + y j) (σ := Tuple.sort y)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at h1
  exact h1.symm

/-- Measurability of `y ↦ y ∘ Tuple.sort y`. -/
theorem measurable_comp_sort (n : ℕ) :
    Measurable (fun y : Fin n → ℝ => y ∘ Tuple.sort y) := by
  refine measurable_pi_iff.mpr fun k => ?_
  refine measurable_of_Iic fun t => ?_
  have hpre : (fun y : Fin n → ℝ => (y ∘ Tuple.sort y) k) ⁻¹' Iic t =
      ⋃ (S : Finset (Fin n)), ⋃ (_ : k.1 + 1 ≤ S.card), ⋂ j ∈ S, {y : Fin n → ℝ | y j ≤ t} := by
    ext y
    simp only [mem_preimage, mem_Iic, Function.comp_apply, mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hle
      let S := (Finset.univ.filter fun i : Fin n => i ≤ k).image (Tuple.sort y)
      refine ⟨S, ?_, fun j hj => ?_⟩
      · rw [Finset.card_image_of_injective _ (Tuple.sort y).injective]
        have himg : (Finset.univ.filter fun i : Fin n => i ≤ k).image Fin.val =
            Finset.range (k.1 + 1) := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range, Fin.le_iff_val_le_val]
          constructor
          · rintro ⟨i, hi, rfl⟩; omega
          · intro ha; exact ⟨⟨a, by omega⟩, by dsimp only; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (Tuple.monotone_sort y (Finset.mem_filter.mp hi).2).trans hle
    · rintro ⟨S, hScard, hS⟩
      by_contra hgt
      have hsub : S.image (Tuple.sort y).symm ⊆
          Finset.univ.filter (fun i : Fin n => i.1 < k.1) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : k ≤ (Tuple.sort y).symm j := Fin.le_iff_val_le_val.mpr (not_lt.mp hge)
        have h1 : y (Tuple.sort y k) ≤ y j := by
          have := Tuple.monotone_sort y hle
          simpa using this
        linarith [hS j hj]
      have hcard_lt : (Finset.univ.filter fun i : Fin n => i.1 < k.1).card = k.1 := by
        have himg : (Finset.univ.filter fun i : Fin n => i.1 < k.1).image Fin.val =
            Finset.range k.1 := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro ha; exact ⟨⟨a, lt_trans ha k.2⟩, ha, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
      have h1 : S.card ≤ k.1 := by
        calc
          S.card = (S.image (Tuple.sort y).symm).card :=
            (Finset.card_image_of_injective _ (Tuple.sort y).symm.injective).symm
          _ ≤ (Finset.univ.filter fun i : Fin n => i.1 < k.1).card := Finset.card_le_card hsub
          _ = k.1 := hcard_lt
      omega
  rw [hpre]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
    MeasurableSet.biInter S.countable_toSet fun j _ =>
      measurableSet_le (measurable_pi_apply j) measurable_const

/-- Measurability of `orderSpacings`. -/
theorem measurable_orderSpacings (n : ℕ) : Measurable (orderSpacings (n := n)) :=
  (measurable_cumDiff n).comp (measurable_comp_sort n)

/-- Under Lebesgue measure on `Fin n → ℝ`, coordinates are pairwise distinct almost everywhere. -/
private theorem volume_not_injective_eq_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {y : Fin n → ℝ | ¬ Function.Injective y} = 0 := by
  have hsub : {y : Fin n → ℝ | ¬ Function.Injective y} ⊆
      ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (_ : i ≠ j), {y : Fin n → ℝ | y i = y j} := by
    intro y hy
    simp only [Function.Injective, not_forall] at hy
    obtain ⟨i, j, hij, hne⟩ := hy
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hne, hij⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i =>
    measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_)
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let E : Set (ℝ × (Fin m → ℝ)) := {p | p.1 = p.2 j'}
    have hE_meas : MeasurableSet E :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
    have hpre : {y : Fin (m + 1) → ℝ | y i = y (i.succAbove j')} = e ⁻¹' E := by
      ext y
      simp only [E, e, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply]
    rw [hpre, he.measure_preimage hE_meas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply_symm hE_meas]
    have hzero : ∀ w : Fin m → ℝ, (volume : Measure ℝ) ((fun t : ℝ => (t, w)) ⁻¹' E) = 0 := by
      intro w
      have hsec : (fun t : ℝ => (t, w)) ⁻¹' E = {w j'} := by ext t; simp [E]
      rw [hsec, Real.volume_singleton]
    simp_rw [hzero]
    exact lintegral_zero

/-- **Order-Statistic Spacings of i.i.d. `Exp(1)`**: for any `n : ℕ`, if `Y₁, …, Yₙ` are i.i.d.
`Exp(1)`, then the ordered spacings `Y₍₁₎, Y₍₂₎ - Y₍₁₎, …, Y₍ₙ₎ - Y₍ₙ₋₁₎` are independent with
`dᵢ ~ Exp(n - i)`. -/
theorem map_orderSpacings_expMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n => expMeasure 1).map orderSpacings =
      Measure.pi fun i : Fin n => expMeasure ((n - i.1 : ℕ) : ℝ) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hrate_pos : ∀ i : Fin n, (0 : ℝ) < ((n - i.1 : ℕ) : ℝ) := fun i =>
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.2)
  have : ∀ i : Fin n, IsProbabilityMeasure (expMeasure ((n - i.1 : ℕ) : ℝ)) := fun i =>
    isProbabilityMeasure_expMeasure (hrate_pos i)
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => expMeasure 1
  -- Density representation of `μ` and of the target product measure
  have hμ_dens : μ = (volume : Measure (Fin n → ℝ)).withDensity
      (fun y => ∏ j : Fin n, exponentialPDF 1 (y j)) := by
    have hsf1 : SigmaFinite ((volume : Measure ℝ).withDensity (exponentialPDF 1)) := by
      rw [← TauCeti.Probability.expMeasure_eq_withDensity 1]; infer_instance
    have : ∀ _ : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity (exponentialPDF 1)) :=
      fun _ => hsf1
    dsimp only [μ]
    rw [TauCeti.Probability.expMeasure_eq_withDensity 1]
    exact TauCeti.pi_withDensity (fun _ : Fin n => (volume : Measure ℝ))
      (fun _ => (measurable_exponentialPDFReal 1).ennreal_ofReal)
  have htarget_dens : (Measure.pi fun i : Fin n => expMeasure ((n - i.1 : ℕ) : ℝ)) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun d => ∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) := by
    have h1 : ∀ i : Fin n, expMeasure ((n - i.1 : ℕ) : ℝ) =
        volume.withDensity (exponentialPDF ((n - i.1 : ℕ) : ℝ)) := fun i =>
      TauCeti.Probability.expMeasure_eq_withDensity _
    have : ∀ i : Fin n, SigmaFinite (volume.withDensity (exponentialPDF ((n - i.1 : ℕ) : ℝ))) :=
      fun i => by rw [← TauCeti.Probability.expMeasure_eq_withDensity _]; infer_instance
    simp_rw [h1]
    exact TauCeti.pi_withDensity (fun _ : Fin n => (volume : Measure ℝ))
      (fun i => (measurable_exponentialPDFReal _).ennreal_ofReal)
  -- Almost surely under `μ`, all coordinates are positive and pairwise distinct
  have hae_good : ∀ᵐ y ∂μ, (∀ j : Fin n, 0 < y j) ∧ Function.Injective y := by
    have hpos : ∀ᵐ y ∂μ, ∀ j : Fin n, 0 < y j := by
      rw [ae_all_iff]
      intro j
      have hnull : μ {y : Fin n → ℝ | ¬ 0 < y j} = 0 := by
        have hsub : {y : Fin n → ℝ | ¬ 0 < y j} =
            Set.univ.pi (Function.update (fun _ : Fin n => (Set.univ : Set ℝ)) j (Iic 0)) := by
          ext y
          simp only [mem_ofPred_eq, not_lt, mem_univ_pi]
          constructor
          · intro hy k
            by_cases hkj : k = j
            · subst hkj; simpa using hy
            · simp [hkj]
          · intro hy
            simpa using hy j
        rw [hsub, Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [Function.update_self]
        have hpos1 := TauCeti.Probability.ae_pos_expMeasure (1 : ℝ)
        rw [ae_iff] at hpos1
        convert hpos1 using 2
        ext t; simp [not_lt]
      exact ae_iff.mpr hnull
    have hinj : ∀ᵐ y ∂μ, Function.Injective y := by
      rw [ae_iff, hμ_dens, withDensity_apply _ (by
        have hmeas : MeasurableSet {y : Fin n → ℝ | ¬ Function.Injective y} := by
          have : {y : Fin n → ℝ | ¬ Function.Injective y} =
              ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (_ : i ≠ j), {y : Fin n → ℝ | y i = y j} := by
            ext y
            simp only [mem_ofPred_eq, Function.Injective, not_forall, mem_iUnion]
            exact ⟨fun ⟨i, j, hij, hne⟩ => ⟨i, j, hne, hij⟩,
              fun ⟨i, j, hne, hij⟩ => ⟨i, j, hij, hne⟩⟩
          rw [this]
          exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
            MeasurableSet.iUnion fun _ =>
              measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
        exact hmeas)]
      rw [setLIntegral_measure_zero _ _ (volume_not_injective_eq_zero n)]
    filter_upwards [hpos, hinj] with y h1 h2 using ⟨h1, h2⟩
  -- Define strict cones `Cone π`
  let Cone : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun π =>
    {y : Fin n → ℝ | (∀ j : Fin n, 0 < y j) ∧ StrictMono (y ∘ π)}
  have hCone_meas : ∀ π : Equiv.Perm (Fin n), MeasurableSet (Cone π) := fun π => by
    have heq : Cone π =
        (⋂ j : Fin n, {y : Fin n → ℝ | 0 < y j}) ∩
          (⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : a < b), {y : Fin n → ℝ | y (π a) < y (π b)}) := by
      ext y; simp [Cone, StrictMono]
    rw [heq]
    exact (MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply (π a)) (measurable_pi_apply (π b)))
  have hCone_disj : Pairwise (Function.onFun Disjoint Cone) := by
    intro π₁ π₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y h1 h2
    have hsort1 : (y ∘ π₁) ∘ Tuple.sort (y ∘ π₁) = y ∘ Tuple.sort y :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hsort2 : (y ∘ π₂) ∘ Tuple.sort (y ∘ π₂) = y ∘ Tuple.sort y :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    rw [Tuple.sort_eq_refl_iff_monotone.mpr h1.2.monotone] at hsort1
    rw [Tuple.sort_eq_refl_iff_monotone.mpr h2.2.monotone] at hsort2
    have heq : y ∘ π₁ = y ∘ π₂ := hsort1.trans hsort2.symm
    have hy_inj : Function.Injective y := by
      intro a b hab
      have := h1.2.injective (show (y ∘ π₁) (π₁.symm a) = (y ∘ π₁) (π₁.symm b) by simpa using hab)
      exact π₁.symm.injective this
    apply hne
    exact Equiv.ext fun k => hy_inj (congrFun heq k)
  have hCone_sort : ∀ (π : Equiv.Perm (Fin n)) {y : Fin n → ℝ},
      y ∈ Cone π → orderSpacings y = cumDiff (y ∘ π) := by
    intro π y hy
    unfold orderSpacings
    have h := Tuple.comp_perm_comp_sort_eq_comp_sort (f := y) (σ := π)
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hy.2.monotone] at h
    rw [← h]; rfl
  ext S hS
  rw [Measure.map_apply (measurable_orderSpacings n) hS]
  -- Partition `orderSpacings ⁻¹' S` across the `n!` cones
  have hpart : orderSpacings ⁻¹' S =ᵐ[μ]
      ⋃ π : Equiv.Perm (Fin n), (Cone π ∩ orderSpacings ⁻¹' S) := by
    filter_upwards [hae_good] with y ⟨hpos, hinj⟩
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hyS
      refine ⟨Tuple.sort y, ⟨hpos, ?_⟩, hyS⟩
      exact (Tuple.monotone_sort y).strictMono_of_injective (hinj.comp (Tuple.sort y).injective)
    · rintro ⟨_, _, hyS⟩; exact hyS
  rw [measure_congr hpart,
    measure_iUnion
      (fun π₁ π₂ hne => (hCone_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun π => (hCone_meas π).inter ((measurable_orderSpacings n) hS)),
    tsum_fintype]
  -- Each cone has the same measure as `Cone 1` by permutation invariance of `μ`
  have hperm_eq : ∀ π : Equiv.Perm (Fin n),
      μ (Cone π ∩ orderSpacings ⁻¹' S) = μ (Cone 1 ∩ cumDiff ⁻¹' S) := by
    intro π
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π.symm
    have hmp : MeasurePreserving e μ μ :=
      ⟨e.measurable, Measure.pi_map_piCongrLeft π.symm (fun _ => expMeasure 1)⟩
    have hset_eq : Cone π ∩ orderSpacings ⁻¹' S = e ⁻¹' (Cone 1 ∩ cumDiff ⁻¹' S) := by
      ext y
      have hey : ∀ k : Fin n, e y k = y (π k) := fun k => by
        simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      have hey_fun : e y = y ∘ π := funext hey
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hy, hyS⟩
        refine ⟨⟨fun j => by rw [hey]; exact hy.1 (π j), ?_⟩, ?_⟩
        · simpa [hey_fun] using hy.2
        · rw [hey_fun, ← hCone_sort π hy]; exact hyS
      · rintro ⟨he1, heS⟩
        have hyC : y ∈ Cone π := by
          refine ⟨fun j => ?_, ?_⟩
          · have := he1.1 (π.symm j); simpa [hey] using this
          · simpa [hey_fun] using he1.2
        refine ⟨hyC, ?_⟩
        rw [hCone_sort π hyC, ← hey_fun]
        exact heS
    rw [hset_eq, hmp.measure_preimage
      ((hCone_meas 1).inter ((measurable_cumDiff n) hS)).nullMeasurableSet]
  simp_rw [hperm_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- Change of variables `z = cumSum d` on `volume`
  rw [hμ_dens, htarget_dens,
    withDensity_apply _ ((hCone_meas 1).inter ((measurable_cumDiff n) hS)),
    withDensity_apply _ hS]
  have hmp_cum := measurePreserving_cumSum n
  have hset_sub : cumSum ⁻¹' (Cone 1 ∩ cumDiff ⁻¹' S) = {d : Fin n → ℝ | ∀ i, 0 < d i} ∩ S := by
    ext d
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, cumDiff_cumSum]
    exact and_congr_left' (cumSum_mem_cone_iff d)
  have hlint_eq :
      ∫⁻ z in Cone 1 ∩ cumDiff ⁻¹' S, (∏ k : Fin n, exponentialPDF 1 (z k)) ∂volume =
        ∫⁻ d in {d : Fin n → ℝ | ∀ i, 0 < d i} ∩ S,
          (∏ k : Fin n, exponentialPDF 1 (cumSum d k)) ∂volume := by
    rw [← hset_sub]
    exact (hmp_cum.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.measurableEmbedding
        { toFun := cumSum
          invFun := cumDiff
          left_inv := cumDiff_cumSum
          right_inv := cumSum_cumDiff
          measurable_toFun := measurable_cumSum n
          measurable_invFun := measurable_cumDiff n })
      (fun z => ∏ k : Fin n, exponentialPDF 1 (z k))
      (Cone 1 ∩ cumDiff ⁻¹' S)).symm
  rw [hlint_eq, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  -- Compare integrands on `S`: off `{∀ i, 0 < d i}`, the target density vanishes a.e.
  have hpos_meas : MeasurableSet {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i} := by
    have heq : {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i} = ⋂ i : Fin n, {d : Fin n → ℝ | 0 < d i} := by
      ext d; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hzero_off :
      ∫⁻ d in S \ {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i},
        (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume = 0 := by
    have hsplit : S \ {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i} ⊆
        {d : Fin n → ℝ | ∃ i : Fin n, d i < 0} ∪ {d : Fin n → ℝ | ∃ i : Fin n, d i = 0} := by
      intro d hd
      simp only [mem_sdiff, mem_ofPred_eq, not_forall, not_lt] at hd
      obtain ⟨i, hi⟩ := hd.2
      rcases lt_or_eq_of_le hi with hlt | heq
      · exact Or.inl ⟨i, hlt⟩
      · exact Or.inr ⟨i, heq⟩
    have hnull_eq :
        (volume : Measure (Fin n → ℝ)) {d : Fin n → ℝ | ∃ i : Fin n, d i = 0} = 0 := by
      have hU : {d : Fin n → ℝ | ∃ i : Fin n, d i = 0} =
          ⋃ i : Fin n, {d : Fin n → ℝ | d i = 0} := by
        ext d; simp
      rw [hU]
      refine measure_iUnion_null fun i => ?_
      cases n with
      | zero => exact i.elim0
      | succ m =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
        have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
        have hpre : {d : Fin (m + 1) → ℝ | d i = 0} = e ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
          ext d
          simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
        rw [hpre, he.measure_preimage
          ((MeasurableSet.singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    refine le_antisymm ?_ bot_le
    calc
      ∫⁻ d in S \ {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i},
          (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume
        ≤ ∫⁻ d in ({d : Fin n → ℝ | ∃ i : Fin n, d i < 0} ∪
              {d : Fin n → ℝ | ∃ i : Fin n, d i = 0}),
            (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume :=
          lintegral_mono_set hsplit
      _ ≤ (∫⁻ d in {d : Fin n → ℝ | ∃ i : Fin n, d i < 0},
            (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume) +
          (∫⁻ d in {d : Fin n → ℝ | ∃ i : Fin n, d i = 0},
            (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume) :=
          lintegral_union_le _ _ _
      _ = 0 := by
          rw [setLIntegral_measure_zero _ _ hnull_eq, add_zero]
          refine setLIntegral_eq_zero ?_ ?_
          · have heq : {d : Fin n → ℝ | ∃ i : Fin n, d i < 0} =
                ⋃ i : Fin n, {d : Fin n → ℝ | d i < 0} := by ext d; simp
            rw [heq]
            exact MeasurableSet.iUnion fun i =>
              measurableSet_lt (measurable_pi_apply i) measurable_const
          · intro d ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (exponentialPDF_of_neg hi)
  have hS_split :
      ∫⁻ d in S, (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume =
        ∫⁻ d in {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i} ∩ S,
          (∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)) ∂volume := by
    have hunion : S = ({d : Fin n → ℝ | ∀ i : Fin n, 0 < d i} ∩ S) ∪
        (S \ {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i}) := by
      ext d; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
    have hdisj : Disjoint ({d : Fin n → ℝ | ∀ i : Fin n, 0 < d i} ∩ S)
        (S \ {d : Fin n → ℝ | ∀ i : Fin n, 0 < d i}) := by
      rw [Set.disjoint_left]; intro d h1 h2; exact h2.2 h1.1
    conv_lhs => rw [hunion]
    rw [lintegral_union (hS.diff hpos_meas) hdisj, hzero_off, add_zero]
  rw [hS_split]
  refine setLIntegral_congr_fun (hpos_meas.inter hS) fun d hd => ?_
  have hd_pos : ∀ i : Fin n, 0 < d i := hd.1
  have hcum_pos : ∀ k : Fin n, 0 < cumSum d k := ((cumSum_mem_cone_iff d).mpr hd_pos).1
  have hLHS : ∏ k : Fin n, exponentialPDF 1 (cumSum d k) =
      ENNReal.ofReal (Real.exp (- ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i)) := by
    calc
      ∏ k : Fin n, exponentialPDF 1 (cumSum d k)
        = ∏ k : Fin n, ENNReal.ofReal (Real.exp (-(cumSum d k))) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [exponentialPDF_of_nonneg (le_of_lt (hcum_pos k)), one_mul, one_mul]
      _ = ENNReal.ofReal (∏ k : Fin n, Real.exp (-(cumSum d k))) :=
            (ENNReal.ofReal_prod_of_nonneg fun k _ => Real.exp_nonneg _).symm
      _ = ENNReal.ofReal (Real.exp (- ∑ k : Fin n, cumSum d k)) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ = ENNReal.ofReal (Real.exp (- ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i)) := by
            rw [sum_cumSum]
  have hRHS : ∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i) =
      (n.factorial : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (- ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i)) := by
    have hfac : (n.factorial : ℝ≥0∞) = ENNReal.ofReal (∏ i : Fin n, ((n - i.1 : ℕ) : ℝ)) := by
      rw [← Nat.cast_prod, prod_sub_fin_eq_factorial, ENNReal.ofReal_natCast]
    calc
      ∏ i : Fin n, exponentialPDF ((n - i.1 : ℕ) : ℝ) (d i)
        = ∏ i : Fin n, ENNReal.ofReal
            (((n - i.1 : ℕ) : ℝ) * Real.exp (-(((n - i.1 : ℕ) : ℝ) * d i))) := by
            refine Finset.prod_congr rfl fun i _ =>
              exponentialPDF_of_nonneg (le_of_lt (hd_pos i))
      _ = ENNReal.ofReal (∏ i : Fin n,
            (((n - i.1 : ℕ) : ℝ) * Real.exp (-(((n - i.1 : ℕ) : ℝ) * d i)))) :=
            (ENNReal.ofReal_prod_of_nonneg fun i _ =>
              mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)).symm
      _ = ENNReal.ofReal ((∏ i : Fin n, ((n - i.1 : ℕ) : ℝ)) *
            Real.exp (- ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i)) := by
            rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
      _ = ENNReal.ofReal (∏ i : Fin n, ((n - i.1 : ℕ) : ℝ)) *
            ENNReal.ofReal (Real.exp (- ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i)) :=
            ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
      _ = (n.factorial : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (- ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * d i)) := by
            rw [hfac]
  rw [hLHS, hRHS]

/-! ### Part 3: The Can-Kicking Observation (`main.tex`, lines 615–619) -/

/-- `canSpacings a t₀ ω` equals `orderSpacings` applied to the vector of individual overshoots. -/
theorem canSpacings_eq_orderSpacings {n : ℕ} (a : Fin n → ℝ) (t₀ : ℝ) (ω : Fin n → ℕ → ℝ) :
    canSpacings a t₀ ω = orderSpacings (fun j => canOvershoot1D (t₀ - a j) (ω j)) := by
  have hpos_eq : canPos a t₀ ω = fun j => t₀ + canOvershoot1D (t₀ - a j) (ω j) := by
    funext j; unfold canPos canOvershoot1D; ring
  have hsort : canSortedPos a t₀ ω =
      fun k => t₀ + ((fun j => canOvershoot1D (t₀ - a j) (ω j)) ∘
        Tuple.sort (fun j => canOvershoot1D (t₀ - a j) (ω j))) k := by
    unfold canSortedPos
    rw [hpos_eq]
    exact comp_sort_add_const t₀ _
  funext i
  unfold canSpacings orderSpacings cumDiff
  rw [hsort]
  split_ifs <;> ring

/-- **Observation (Can-Kicking Process, `main.tex`, lines 615–619)**:
Let `t₀` be a position to the right of the initial positions `a : Fin n → ℝ` of all `n` cans
(`∀ j, a j ≤ t₀`), and let `t₁ < ⋯ < tₙ` be the sorted positions of the cans when the can-kicker
reaches `t₀`. Under `canKickingMeasure n`, the spacings `dᵢ = tᵢ₊₁ - tᵢ` (`i = 0, …, n - 1`) are
mutually independent with `dᵢ ~ Exp(n - i)`. -/
theorem obs_can_kicking {n : ℕ} (a : Fin n → ℝ) (t₀ : ℝ) (ha : ∀ j : Fin n, a j ≤ t₀) :
    (canKickingMeasure n).map (canSpacings a t₀) =
      Measure.pi fun i : Fin n => expMeasure ((n - i.1 : ℕ) : ℝ) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hfact : canSpacings a t₀ =
      orderSpacings ∘ (fun (ω : Fin n → ℕ → ℝ) (j : Fin n) => canOvershoot1D (t₀ - a j) (ω j)) :=
    funext (canSpacings_eq_orderSpacings a t₀)
  have hov_meas : Measurable
      (fun (ω : Fin n → ℕ → ℝ) (j : Fin n) => canOvershoot1D (t₀ - a j) (ω j)) :=
    measurable_pi_iff.mpr fun j =>
      (measurable_canOvershoot1D (t₀ - a j)).comp (measurable_pi_apply j)
  rw [hfact, ← Measure.map_map (measurable_orderSpacings n) hov_meas]
  have hov_law : (canKickingMeasure n).map
      (fun (ω : Fin n → ℕ → ℝ) (j : Fin n) => canOvershoot1D (t₀ - a j) (ω j)) =
        Measure.pi fun _ : Fin n => expMeasure 1 := by
    have hlaw_j : ∀ j : Fin n, expSeqMeasure.map (canOvershoot1D (t₀ - a j)) = expMeasure 1 :=
      fun j => map_canOvershoot1D_eq_expMeasure (sub_nonneg.mpr (ha j))
    have : ∀ j : Fin n, SigmaFinite (expSeqMeasure.map (canOvershoot1D (t₀ - a j))) :=
      fun j => by rw [hlaw_j j]; infer_instance
    change (Measure.pi fun _ : Fin n => expSeqMeasure).map
      (fun (ω : Fin n → ℕ → ℝ) (j : Fin n) => canOvershoot1D (t₀ - a j) (ω j)) = _
    rw [Measure.pi_map_pi (fun j => (measurable_canOvershoot1D (t₀ - a j)).aemeasurable)]
    simp_rw [hlaw_j]
  rw [hov_law]
  exact map_orderSpacings_expMeasure n

end Papers.arxiv_2410_08714
