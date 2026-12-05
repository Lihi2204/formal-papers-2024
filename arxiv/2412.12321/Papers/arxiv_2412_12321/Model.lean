module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamsi Hssaine, Huseyin Topaloglu, Garrett
   van Ryzin, "Online Allocation of Throughput-Constrained Resources Using Proxy Assignments",
   arXiv:2412.12321, https://arxiv.org/abs/2412.12321. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation for Multi-Epoch Throughput-Constrained Online Resource Allocation

This module defines the problem instances, arrival sample paths, feasible assignment vectors,
total online costs, hindsight offline optimum, regret, i.i.d. arrival probability setup, and
Section 2 examples for the throughput-constrained online resource allocation problem.

Indexing convention: periods in a horizon of length `T` are 0-indexed as `t : Fin T` (where `t.1`
corresponds to period `t.1 + 1` in 1-indexed notation), and the `K` equal-length epochs (for
`K ∣ T`) are 0-indexed as `k : Fin K` (with `k.1` corresponding to epoch `k.1 + 1`, covering
periods `[k.1 * (T / K), (k.1 + 1) * (T / K))`).

## Main declarations

- `Papers.arxiv_2412_12321.AllocationInstance`: problem instance specifying assignment costs,
  type-resource feasibility sets, cumulative targets, and convex `L`-Lipschitz deviation costs.
- `Papers.arxiv_2412_12321.arrivalCount`, `Papers.arxiv_2412_12321.epochArrivalCount`:
  per-type arrival counts over period intervals and epochs.
- `Papers.arxiv_2412_12321.IsFeasibleAssign`, `Papers.arxiv_2412_12321.typePeriodCount`,
  `Papers.arxiv_2412_12321.resPeriodCount`: feasible single-arrival assignments and cumulative
  resource-assignment counts.
- `Papers.arxiv_2412_12321.totalCost`, `Papers.arxiv_2412_12321.offlineOpt`,
  `Papers.arxiv_2412_12321.regret`: online policy cost, hindsight offline optimum (with proved
  finiteness and attainment), and regret.
- `Papers.arxiv_2412_12321.IsIIDArrivals`, `Papers.arxiv_2412_12321.arrivalProductMeasure`:
  stationary i.i.d. arrival law via `TauCeti.Probability.categoricalMeasure` and `Measure.pi`.
- `Papers.arxiv_2412_12321.noPenaltyInstance`,
  `Papers.arxiv_2412_12321.overagePenaltyInstance`,
  `Papers.arxiv_2412_12321.absPenaltyInstance`,
  `Papers.arxiv_2412_12321.sqPenaltyInstance`: Section 2 deviation cost examples.

## Source correspondence

- `parts/preliminaries.tex`: arrival process,
  deviation costs, Examples 1–3, Remarks 1–2, online cost, offline benchmark, and regret.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_12321

/-! ### Problem instances and bounded cost parameters -/

/-- A multi-epoch throughput-constrained online resource allocation instance with `K` epochs, `n`
arrival types, and `m` resources. -/
structure AllocationInstance (K n m : ℕ) where
  /-- `cost j i` is the financial cost `c_{ji}` of assigning an arrival of type `j` to resource `i`.
  -/
  cost : Fin n → Fin m → ℝ
  /-- `allowed j` is the subset `S_j ⊆ [m]` of resources that can serve type `j`. -/
  allowed : Fin n → Finset (Fin m)
  /-- `target k i` is the cumulative target rate `ρ_{ki} ∈ [0, 1]` through epoch `k`. -/
  target : Fin K → Fin m → ℝ
  /-- Every target lies in `[0, 1]`. -/
  target_mem_Icc : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1
  /-- `devCost k i` is the amortized deviation cost `g_{ki}` for resource `i` at epoch `k`. -/
  devCost : Fin K → Fin m → ℝ → ℝ
  /-- Common Lipschitz constant `L ≥ 0` of all deviation cost functions on `[0, 1]`. -/
  lipschitzBound : ℝ
  /-- Nonnegativity of `lipschitzBound`. -/
  lipschitzBound_nonneg : 0 ≤ lipschitzBound
  /-- Deviation costs are nonnegative on `[0, 1]`. -/
  devCost_nonneg : ∀ k i a, a ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ devCost k i a
  /-- Each deviation cost `g_{ki}` is convex on `[0, 1]`. -/
  devCost_convex : ∀ k i, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (devCost k i)
  /-- Each deviation cost `g_{ki}` is `L`-Lipschitz on `[0, 1]`. -/
  devCost_lipschitz : ∀ k i,
    LipschitzOnWith lipschitzBound.toNNReal (devCost k i) (Set.Icc (0 : ℝ) 1)
  /-- Each deviation cost vanishes at its target `ρ_{ki}`. -/
  devCost_target : ∀ k i, devCost k i (target k i) = 0

/-- Maximum absolute assignment cost `c_max = max_{j, i} |c_{ji}|`. -/
noncomputable def cMax {K n m : ℕ} (I : AllocationInstance K n m) : ℝ :=
  ((Finset.univ.sup (fun p : Fin n × Fin m ↦ ‖I.cost p.1 p.2‖₊) : ℝ≥0) : ℝ)

/-- Unfolding formula for `cMax`. -/
lemma cMax_def {K n m : ℕ} (I : AllocationInstance K n m) :
    cMax I = ((Finset.univ.sup (fun p : Fin n × Fin m ↦ ‖I.cost p.1 p.2‖₊) : ℝ≥0) : ℝ) := by
  rfl

/-- `cMax I` is always nonnegative. -/
lemma cMax_nonneg {K n m : ℕ} (I : AllocationInstance K n m) : 0 ≤ cMax I := by
  rw [cMax_def]
  exact NNReal.coe_nonneg _

/-- Every entry `|I.cost j i|` is bounded above by `cMax I`. -/
lemma abs_cost_le_cMax {K n m : ℕ} (I : AllocationInstance K n m) (j : Fin n) (i : Fin m) :
    |I.cost j i| ≤ cMax I := by
  rw [cMax_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun p : Fin n × Fin m ↦ ‖I.cost p.1 p.2‖₊)
    (Finset.mem_univ (j, i))

/-- Lipschitz inequality for `I.devCost k i` on `[0, 1]`. -/
lemma abs_devCost_sub_le {K n m : ℕ} (I : AllocationInstance K n m) (k : Fin K) (i : Fin m)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |I.devCost k i a - I.devCost k i b| ≤ I.lipschitzBound * |a - b| := by
  have h := (I.devCost_lipschitz k i).dist_le_mul a ha b hb
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ I.lipschitzBound_nonneg] at h
  exact h

/-- One-sided Lipschitz upper bound for `I.devCost k i` on `[0, 1]`. -/
lemma devCost_le_add_lipschitz {K n m : ℕ} (I : AllocationInstance K n m) (k : Fin K) (i : Fin m)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    I.devCost k i a ≤ I.devCost k i b + I.lipschitzBound * |a - b| := by
  have h := abs_devCost_sub_le I k i ha hb
  linarith [(abs_le.mp h).2]

/-! ### Arrival paths and counts -/

/-- Number of arrivals of type `j` in periods `t ∈ [t₁, t₂)`. -/
def arrivalCount {T n : ℕ} (ω : Fin T → Fin n) (t₁ t₂ : ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j).card

/-- Unfolding formula for `arrivalCount`. -/
lemma arrivalCount_def {T n : ℕ} (ω : Fin T → Fin n) (t₁ t₂ : ℕ) (j : Fin n) :
    arrivalCount ω t₁ t₂ j =
      (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j).card := by
  rfl

/-- Number of arrivals of type `j` in epoch `k : Fin K` (0-indexed). -/
def epochArrivalCount (K : ℕ) {T n : ℕ} (ω : Fin T → Fin n) (k : Fin K) (j : Fin n) : ℕ :=
  arrivalCount ω (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j

/-- Unfolding formula for `epochArrivalCount`. -/
lemma epochArrivalCount_def (K : ℕ) {T n : ℕ} (ω : Fin T → Fin n) (k : Fin K) (j : Fin n) :
    epochArrivalCount K ω k j = arrivalCount ω (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j := by
  rfl

/-- Total number of arrivals of all types in `[t₁, t₂)` is bounded by `t₂ - t₁`. -/
lemma sum_arrivalCount_le {T n : ℕ} (ω : Fin T → Fin n) (t₁ t₂ : ℕ) :
    ∑ j : Fin n, arrivalCount ω t₁ t₂ j ≤ t₂ - t₁ := by
  simp only [arrivalCount_def]
  have hcard :
      ∑ j : Fin n, (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j).card =
        (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp [Finset.mem_biUnion]
    · intro j₁ _ j₂ _ hj
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hj (ht₁.2.2.symm.trans ht₂.2.2)
  rw [hcard]
  have hsub :
      Finset.image (fun t : Fin T ↦ t.1)
          (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂) ⊆
        Finset.Ico t₁ t₂ := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact Finset.mem_Ico.mpr ⟨ht.1, ht.2⟩
  calc
    (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂).card
        = (Finset.image (fun t : Fin T ↦ t.1)
            (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂)).card := by
          rw [Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext hab]
    _ ≤ (Finset.Ico t₁ t₂).card := Finset.card_le_card hsub
    _ = t₂ - t₁ := Nat.card_Ico t₁ t₂

/-- Every epoch arrival count is at most the epoch length `T / K`. -/
lemma epochArrivalCount_le_epochLen (K : ℕ) {T n : ℕ} (ω : Fin T → Fin n)
    (k : Fin K) (j : Fin n) :
    epochArrivalCount K ω k j ≤ T / K := by
  rw [epochArrivalCount_def]
  have hle : arrivalCount ω (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j ≤
      ∑ j' : Fin n, arrivalCount ω (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hsum := sum_arrivalCount_le ω (k.1 * (T / K)) ((k.1 + 1) * (T / K))
  have hsub : (k.1 + 1) * (T / K) - k.1 * (T / K) = T / K := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  omega

/-- When `K ∣ T`, the sum of arrival counts over all types in epoch `k` equals `T / K`. -/
lemma sum_epochArrivalCount_eq_epochLen {K T n : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (k : Fin K) :
    ∑ j : Fin n, epochArrivalCount K ω k j = T / K := by
  simp only [epochArrivalCount_def, arrivalCount_def]
  have hcard :
      ∑ j : Fin n, (Finset.univ.filter fun t : Fin T ↦
          k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) ∧ ω t = j).card =
        (Finset.univ.filter fun t : Fin T ↦
          k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp [Finset.mem_biUnion]
    · intro j₁ _ j₂ _ hj
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hj (ht₁.2.2.symm.trans ht₂.2.2)
  rw [hcard]
  have hKM : K * (T / K) = T := Nat.mul_div_cancel' hdiv
  have hle : (k.1 + 1) * (T / K) ≤ T := by
    calc (k.1 + 1) * (T / K) ≤ K * (T / K) := Nat.mul_le_mul_right _ k.2
      _ = T := hKM
  have him :
      Finset.image (fun t : Fin T ↦ t.1)
          (Finset.univ.filter fun t : Fin T ↦
            k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)) =
        Finset.Ico (k.1 * (T / K)) ((k.1 + 1) * (T / K)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, lt_of_lt_of_le hx2 hle⟩, ⟨hx1, hx2⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext hab), him, Nat.card_Ico,
    add_mul, one_mul, Nat.add_sub_cancel_left]

/-- Splitting `arrivalCount` across epochs up to epoch `k`. -/
lemma arrivalCount_epoch_end_eq_sum {K T n : ℕ} (ω : Fin T → Fin n) (k : ℕ) (hk : k ≤ K)
    (j : Fin n) :
    arrivalCount ω 0 (k * (T / K)) j =
      ∑ k' : Fin K, if k'.1 < k then epochArrivalCount K ω k' j else 0 := by
  induction k with
  | zero => simp [arrivalCount_def]
  | succ k ih =>
    have hle1 : k * (T / K) ≤ (k + 1) * (T / K) := Nat.mul_le_mul_right _ (Nat.le_succ k)
    have hsplit :
        (Finset.univ.filter fun t : Fin T ↦ 0 ≤ t.1 ∧ t.1 < (k + 1) * (T / K) ∧ ω t = j) =
          (Finset.univ.filter fun t : Fin T ↦ 0 ≤ t.1 ∧ t.1 < k * (T / K) ∧ ω t = j) ∪
          (Finset.univ.filter fun t : Fin T ↦
            k * (T / K) ≤ t.1 ∧ t.1 < (k + 1) * (T / K) ∧ ω t = j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter fun t : Fin T ↦ 0 ≤ t.1 ∧ t.1 < k * (T / K) ∧ ω t = j)
        (Finset.univ.filter fun t : Fin T ↦
          k * (T / K) ≤ t.1 ∧ t.1 < (k + 1) * (T / K) ∧ ω t = j) := by
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      omega
    rw [arrivalCount_def, hsplit, Finset.card_union_of_disjoint hdisj, ← arrivalCount_def,
      ih (Nat.le_of_succ_le hk)]
    have hsum :
        (∑ k' : Fin K, if k'.1 < k + 1 then epochArrivalCount K ω k' j else 0) =
          (∑ k' : Fin K, if k'.1 < k then epochArrivalCount K ω k' j else 0) +
            epochArrivalCount K ω ⟨k, hk⟩ j := by
      have hsingle : epochArrivalCount K ω ⟨k, hk⟩ j =
          ∑ k' : Fin K, if k' = ⟨k, hk⟩ then epochArrivalCount K ω k' j else 0 := by
        simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      by_cases h1 : k'.1 < k
      · have hne : k' ≠ ⟨k, hk⟩ := fun heq ↦ by simp [heq] at h1
        have h2 : k'.1 < k + 1 := Nat.lt_succ_of_lt h1
        simp [h1, h2, hne]
      · by_cases heq : k' = ⟨k, hk⟩
        · subst heq; simp
        · have hne_val : k'.1 ≠ k := fun h ↦ heq (Fin.ext h)
          have h2 : ¬ k'.1 < k + 1 := by omega
          simp [h1, h2, heq]
    rw [hsum, epochArrivalCount_def, arrivalCount_def]

/-! ### Feasible assignment vectors and online policies -/

/-- A single-period assignment vector `x : Fin m → ℕ` is feasible for arrival type `j` if at
most one unit is assigned in total and all assigned resources belong to `allowed j`. -/
def IsFeasibleAssign {n m : ℕ} (allowed : Fin n → Finset (Fin m)) (j : Fin n)
    (x : Fin m → ℕ) : Prop :=
  (∑ i : Fin m, x i ≤ 1) ∧ ∀ i : Fin m, i ∉ allowed j → x i = 0

/-- Unfolding formula for `IsFeasibleAssign`. -/
lemma isFeasibleAssign_def {n m : ℕ} (allowed : Fin n → Finset (Fin m)) (j : Fin n)
    (x : Fin m → ℕ) :
    IsFeasibleAssign allowed j x =
      ((∑ i : Fin m, x i ≤ 1) ∧ ∀ i : Fin m, i ∉ allowed j → x i = 0) := by
  rfl

/-- Characterization of `IsFeasibleAssign`. -/
@[simp]
lemma isFeasibleAssign_iff {n m : ℕ} {allowed : Fin n → Finset (Fin m)} {j : Fin n}
    {x : Fin m → ℕ} :
    IsFeasibleAssign allowed j x ↔
      (∑ i : Fin m, x i ≤ 1) ∧ ∀ i : Fin m, i ∉ allowed j → x i = 0 := by
  rfl

/-- Rejecting the arrival (`0`) is always a feasible assignment. -/
lemma isFeasibleAssign_zero {n m : ℕ} (allowed : Fin n → Finset (Fin m)) (j : Fin n) :
    IsFeasibleAssign allowed j 0 := by
  simp

/-- Each coordinate of a feasible single-period assignment vector is at most `1`. -/
lemma IsFeasibleAssign.le_one {n m : ℕ} {allowed : Fin n → Finset (Fin m)} {j : Fin n}
    {x : Fin m → ℕ} (hx : IsFeasibleAssign allowed j x) (i : Fin m) : x i ≤ 1 := by
  rw [isFeasibleAssign_iff] at hx
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hx.1

/-- Assigning to a single allowed resource `i₀ ∈ allowed j` is feasible. -/
lemma isFeasibleAssign_single {n m : ℕ} {allowed : Fin n → Finset (Fin m)} {j : Fin n}
    {i₀ : Fin m} (hi₀ : i₀ ∈ allowed j) :
    IsFeasibleAssign allowed j (fun i ↦ if i = i₀ then 1 else 0) := by
  classical
  rw [isFeasibleAssign_iff]
  refine ⟨by simp, fun i hi ↦ ?_⟩
  have hne : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
  simp [hne]

/-- The set of feasible single-arrival assignment vectors is finite. -/
lemma finite_isFeasibleAssign {n m : ℕ} (allowed : Fin n → Finset (Fin m)) (j : Fin n) :
    {x : Fin m → ℕ | IsFeasibleAssign allowed j x}.Finite := by
  have hsub : {x : Fin m → ℕ | IsFeasibleAssign allowed j x} ⊆
      {f : Fin m → ℕ | ∀ i : Fin m, f i ∈ Set.Iic 1} :=
    fun x hx i ↦ hx.le_one i
  exact (Set.Finite.pi' fun _ ↦ Set.finite_Iic 1).subset hsub

/-- Existence of a minimizer over `IsFeasibleAssign allowed j` for any real objective `f`. -/
lemma exists_isMinOn_feasibleAssign {n m : ℕ} (allowed : Fin n → Finset (Fin m)) (j : Fin n)
    (f : (Fin m → ℕ) → ℝ) :
    ∃ x : Fin m → ℕ, IsFeasibleAssign allowed j x ∧
      IsMinOn f {y | IsFeasibleAssign allowed j y} x := by
  classical
  let S : Finset (Fin m → ℕ) := (finite_isFeasibleAssign allowed j).toFinset
  have hne : S.Nonempty := ⟨0, (finite_isFeasibleAssign allowed j).mem_toFinset.mpr
    (isFeasibleAssign_zero allowed j)⟩
  obtain ⟨x, hxS, hmin⟩ := S.exists_min_image f hne
  refine ⟨x, (finite_isFeasibleAssign allowed j).mem_toFinset.mp hxS, fun y hy ↦ ?_⟩
  exact hmin y ((finite_isFeasibleAssign allowed j).mem_toFinset.mpr hy)

/-- Number of arrivals of type `j` assigned to resource `i` during periods `t ∈ [t₁, t₂)`. -/
def typePeriodCount {T n m : ℕ} (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ)
    (t₁ t₂ : ℕ) (j : Fin n) (i : Fin m) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j), x t i

/-- Unfolding formula for `typePeriodCount`. -/
lemma typePeriodCount_def {T n m : ℕ} (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ)
    (t₁ t₂ : ℕ) (j : Fin n) (i : Fin m) :
    typePeriodCount ω x t₁ t₂ j i =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j), x t i := by
  rfl

/-- Total number of arrivals assigned to resource `i` during periods `t ∈ [t₁, t₂)`. -/
def resPeriodCount {T m : ℕ} (x : Fin T → Fin m → ℕ) (t₁ t₂ : ℕ) (i : Fin m) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂), x t i

/-- Unfolding formula for `resPeriodCount`. -/
lemma resPeriodCount_def {T m : ℕ} (x : Fin T → Fin m → ℕ) (t₁ t₂ : ℕ) (i : Fin m) :
    resPeriodCount x t₁ t₂ i =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂), x t i := by
  rfl

/-- Total resource count splits as the sum of per-type counts. -/
lemma resPeriodCount_eq_sum_typePeriodCount {T n m : ℕ} (ω : Fin T → Fin n)
    (x : Fin T → Fin m → ℕ) (t₁ t₂ : ℕ) (i : Fin m) :
    resPeriodCount x t₁ t₂ i = ∑ j : Fin n, typePeriodCount ω x t₁ t₂ j i := by
  simp only [resPeriodCount_def, typePeriodCount_def]
  rw [← Finset.sum_biUnion]
  · congr 1; ext t; simp [Finset.mem_biUnion]
  · intro j₁ _ j₂ _ hj
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact hj (ht₁.2.2.symm.trans ht₂.2.2)

/-- For feasible period assignments, total per-type assignments in `[t₁, t₂)` cannot exceed
arrivals of that type in `[t₁, t₂)`. -/
lemma sum_typePeriodCount_le_arrivalCount {T n m : ℕ} {allowed : Fin n → Finset (Fin m)}
    (ω : Fin T → Fin n) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, IsFeasibleAssign allowed (ω t) (x t)) (t₁ t₂ : ℕ) (j : Fin n) :
    ∑ i : Fin m, typePeriodCount ω x t₁ t₂ j i ≤ arrivalCount ω t₁ t₂ j := by
  simp only [typePeriodCount_def, arrivalCount_def]
  rw [Finset.sum_comm]
  calc
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j),
        ∑ i : Fin m, x t i
        ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j), 1 :=
          Finset.sum_le_sum fun t _ ↦ (hx t).1
    _ = (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂ ∧ ω t = j).card := by
          simp

/-- Per-type assignment counts vanish for disallowed resources. -/
lemma typePeriodCount_eq_zero_of_not_mem {T n m : ℕ} {allowed : Fin n → Finset (Fin m)}
    (ω : Fin T → Fin n) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, IsFeasibleAssign allowed (ω t) (x t))
    (t₁ t₂ : ℕ) {j : Fin n} {i : Fin m} (hi : i ∉ allowed j) :
    typePeriodCount ω x t₁ t₂ j i = 0 := by
  rw [typePeriodCount_def]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact (hx t).2 i (ht.2.2.symm ▸ hi)

/-- Resource assignment count in `[0, t₂)` is at most `t₂`. -/
lemma resPeriodCount_zero_le {T n m : ℕ} {allowed : Fin n → Finset (Fin m)}
    (ω : Fin T → Fin n) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, IsFeasibleAssign allowed (ω t) (x t)) (t₂ : ℕ) (i : Fin m) :
    resPeriodCount x 0 t₂ i ≤ t₂ := by
  rw [resPeriodCount_eq_sum_typePeriodCount ω]
  calc
    ∑ j : Fin n, typePeriodCount ω x 0 t₂ j i
        ≤ ∑ j : Fin n, ∑ i' : Fin m, typePeriodCount ω x 0 t₂ j i' :=
          Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
    _ ≤ ∑ j : Fin n, arrivalCount ω 0 t₂ j :=
          Finset.sum_le_sum fun j _ ↦ sum_typePeriodCount_le_arrivalCount ω hx 0 t₂ j
    _ ≤ t₂ - 0 := sum_arrivalCount_le ω 0 t₂
    _ = t₂ := Nat.sub_zero t₂

/-- Additive split of `resPeriodCount` across adjacent intervals `[t₁, t₂)` and `[t₂, t₃)`. -/
lemma resPeriodCount_split {T m : ℕ} (x : Fin T → Fin m → ℕ) {t₁ t₂ t₃ : ℕ}
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (i : Fin m) :
    resPeriodCount x t₁ t₃ i = resPeriodCount x t₁ t₂ i + resPeriodCount x t₂ t₃ i := by
  simp only [resPeriodCount_def]
  have hunion :
      (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₃) =
        (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂) ∪
        (Finset.univ.filter fun t : Fin T ↦ t₂ ≤ t.1 ∧ t.1 < t₃) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun t : Fin T ↦ t₁ ≤ t.1 ∧ t.1 < t₂)
      (Finset.univ.filter fun t : Fin T ↦ t₂ ≤ t.1 ∧ t.1 < t₃) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    omega
  rw [hunion, Finset.sum_union hdisj]

/-! ### Total online cost, offline benchmark, and regret -/

/-- Total assignment and deviation cost incurred by period assignments `x` on arrival sequence `ω`
over `K` epochs of length `T / K`. -/
noncomputable def totalCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
    ∑ k : Fin K, ∑ i : Fin m,
      (((k.1 + 1) * (T / K) : ℕ) : ℝ) *
        I.devCost k i ((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i : ℝ) /
          (((k.1 + 1) * (T / K) : ℕ) : ℝ))

/-- Unfolding formula for `totalCost`. -/
lemma totalCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    totalCost I T ω x =
      (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m,
          (((k.1 + 1) * (T / K) : ℕ) : ℝ) *
            I.devCost k i ((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i : ℝ) /
              (((k.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  rfl

/-- Total cost of an epoch-by-epoch integer assignment plan `Z_inc : Fin K → Fin n → Fin m → ℕ`.
-/
noncomputable def epochPlanTotalCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (Z_inc : Fin K → Fin n → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (∑ k : Fin K, Z_inc k j i : ℝ)) +
    ∑ k : Fin K, ∑ i : Fin m,
      (((k.1 + 1) * (T / K) : ℕ) : ℝ) *
        I.devCost k i
          ((∑ k' : Fin K, if k'.1 ≤ k.1 then ∑ j : Fin n, Z_inc k' j i else 0 : ℝ) /
            (((k.1 + 1) * (T / K) : ℕ) : ℝ))

/-- Unfolding formula for `epochPlanTotalCost`. -/
lemma epochPlanTotalCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (Z_inc : Fin K → Fin n → Fin m → ℕ) :
    epochPlanTotalCost I T Z_inc =
      (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (∑ k : Fin K, Z_inc k j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m,
          (((k.1 + 1) * (T / K) : ℕ) : ℝ) *
            I.devCost k i
              ((∑ k' : Fin K, if k'.1 ≤ k.1 then ∑ j : Fin n, Z_inc k' j i else 0 : ℝ) /
                (((k.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  rfl

/-- Feasibility of an epoch-level offline plan `Z_inc` on arrival sample path `ω`. -/
def IsFeasibleOfflinePlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (Z_inc : Fin K → Fin n → Fin m → ℕ) : Prop :=
  (∀ k : Fin K, ∀ j : Fin n, ∑ i : Fin m, Z_inc k j i ≤ epochArrivalCount K ω k j) ∧
    (∀ k : Fin K, ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z_inc k j i = 0)

/-- Characterization of `IsFeasibleOfflinePlan`. -/
@[simp]
lemma isFeasibleOfflinePlan_iff {K n m : ℕ} {I : AllocationInstance K n m} {T : ℕ}
    {ω : Fin T → Fin n} {Z_inc : Fin K → Fin n → Fin m → ℕ} :
    IsFeasibleOfflinePlan I T ω Z_inc ↔
      (∀ k : Fin K, ∀ j : Fin n, ∑ i : Fin m, Z_inc k j i ≤ epochArrivalCount K ω k j) ∧
        (∀ k : Fin K, ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z_inc k j i = 0) := by
  rfl

/-- The identically zero plan is always feasible for the offline benchmark. -/
lemma isFeasibleOfflinePlan_zero {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) :
    IsFeasibleOfflinePlan I T ω 0 := by
  simp

/-- The set of feasible offline plans is finite. -/
lemma finite_isFeasibleOfflinePlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) :
    {Z_inc : Fin K → Fin n → Fin m → ℕ | IsFeasibleOfflinePlan I T ω Z_inc}.Finite := by
  have hsub : {Z_inc | IsFeasibleOfflinePlan I T ω Z_inc} ⊆
      {Z_inc : Fin K → Fin n → Fin m → ℕ |
        ∀ k : Fin K, Z_inc k ∈ {f : Fin n → Fin m → ℕ |
          ∀ j : Fin n, f j ∈ {g : Fin m → ℕ | ∀ i : Fin m, g i ∈ Set.Iic (T / K)}}} := by
    intro Z_inc hZ k j i
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      ((hZ.1 k j).trans (epochArrivalCount_le_epochLen K ω k j))
  refine (Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦
    Set.Finite.pi' fun _ ↦ Set.finite_Iic (T / K)).subset hsub

/-- Hindsight offline optimal cost `V^{off}[ω]`. -/
noncomputable def offlineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) : ℝ :=
  sInf (epochPlanTotalCost I T '' {Z_inc | IsFeasibleOfflinePlan I T ω Z_inc})

/-- Unfolding formula for `offlineOpt`. -/
lemma offlineOpt_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) :
    offlineOpt I T ω =
      sInf (epochPlanTotalCost I T '' {Z_inc | IsFeasibleOfflinePlan I T ω Z_inc}) := by
  rfl

/-- The offline optimum is strictly attained by a feasible offline plan. -/
lemma exists_isMinOn_offlineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) :
    ∃ Z_off : Fin K → Fin n → Fin m → ℕ,
      IsFeasibleOfflinePlan I T ω Z_off ∧
        epochPlanTotalCost I T Z_off = offlineOpt I T ω := by
  classical
  let S : Finset (Fin K → Fin n → Fin m → ℕ) :=
    (finite_isFeasibleOfflinePlan I T ω).toFinset
  have hne : S.Nonempty := ⟨0, (finite_isFeasibleOfflinePlan I T ω).mem_toFinset.mpr
    (isFeasibleOfflinePlan_zero I T ω)⟩
  obtain ⟨Z_off, hZ_mem, hmin⟩ := S.exists_min_image (epochPlanTotalCost I T) hne
  have hZ_feas : IsFeasibleOfflinePlan I T ω Z_off :=
    (finite_isFeasibleOfflinePlan I T ω).mem_toFinset.mp hZ_mem
  have him : (epochPlanTotalCost I T '' {Z_inc | IsFeasibleOfflinePlan I T ω Z_inc}).Nonempty :=
    ⟨epochPlanTotalCost I T Z_off, Z_off, hZ_feas, rfl⟩
  have hbdd : BddBelow (epochPlanTotalCost I T '' {Z_inc | IsFeasibleOfflinePlan I T ω Z_inc}) :=
    ((finite_isFeasibleOfflinePlan I T ω).image (epochPlanTotalCost I T)).bddBelow
  rw [offlineOpt_def]
  refine ⟨Z_off, hZ_feas, le_antisymm (le_csInf him ?_) (csInf_le hbdd ⟨Z_off, hZ_feas, rfl⟩)⟩
  rintro _ ⟨Z, hZ, rfl⟩
  exact hmin Z ((finite_isFeasibleOfflinePlan I T ω).mem_toFinset.mpr hZ)

/-- Any feasible offline plan has cost at least `offlineOpt I T ω`. -/
lemma offlineOpt_le_of_isFeasibleOfflinePlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) {Z_inc : Fin K → Fin n → Fin m → ℕ}
    (hZ : IsFeasibleOfflinePlan I T ω Z_inc) :
    offlineOpt I T ω ≤ epochPlanTotalCost I T Z_inc := by
  have hbdd : BddBelow (epochPlanTotalCost I T '' {Z | IsFeasibleOfflinePlan I T ω Z}) :=
    ((finite_isFeasibleOfflinePlan I T ω).image (epochPlanTotalCost I T)).bddBelow
  rw [offlineOpt_def]
  exact csInf_le hbdd ⟨Z_inc, hZ, rfl⟩

/-- Any feasible period-by-period assignment induces a feasible offline plan with identical cost.
-/
lemma offlineOpt_le_totalCost {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T)
    (ω : Fin T → Fin n) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, IsFeasibleAssign I.allowed (ω t) (x t)) :
    offlineOpt I T ω ≤ totalCost I T ω x := by
  let Z_inc : Fin K → Fin n → Fin m → ℕ :=
    fun k j i ↦ typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i
  have hZ_feas : IsFeasibleOfflinePlan I T ω Z_inc := by
    rw [isFeasibleOfflinePlan_iff]
    refine ⟨fun k j ↦ ?_, fun k j i hi ↦ ?_⟩
    · rw [epochArrivalCount_def]
      exact sum_typePeriodCount_le_arrivalCount ω hx _ _ j
    · exact typePeriodCount_eq_zero_of_not_mem ω hx _ _ hi
  refine (offlineOpt_le_of_isFeasibleOfflinePlan I T ω hZ_feas).trans_eq ?_
  rw [epochPlanTotalCost_def, totalCost_def]
  have hKM : K * (T / K) = T := Nat.mul_div_cancel' hdiv
  have hsum_type : ∀ j i, (∑ k : Fin K, Z_inc k j i) = typePeriodCount ω x 0 T j i := by
    intro j i
    simp only [Z_inc, typePeriodCount_def]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨k, hk1, hk2, hω⟩
        refine ⟨Nat.zero_le _, ?_, hω⟩
        have hle_KM : (k.1 + 1) * (T / K) ≤ K * (T / K) := Nat.mul_le_mul_right (T / K) k.2
        exact lt_of_lt_of_le hk2 (hle_KM.trans_eq hKM)
      · rintro ⟨_, htT, hω⟩
        by_cases hM : T / K = 0
        · rw [hM, mul_zero] at hKM
          omega
        · have hMpos : 0 < T / K := Nat.pos_of_ne_zero hM
          have hklt : t.1 / (T / K) < K := by
            rw [Nat.div_lt_iff_lt_mul hMpos]
            nlinarith [hKM, t.2]
          refine ⟨⟨t.1 / (T / K), hklt⟩, Nat.div_mul_le_self _ _, ?_, hω⟩
          calc t.1 < t.1 / (T / K) * (T / K) + (T / K) := Nat.lt_div_mul_add hMpos
            _ = (t.1 / (T / K) + 1) * (T / K) := by ring
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have h12 : k₁.1 * (T / K) < (k₂.1 + 1) * (T / K) := lt_of_le_of_lt ht₁.1 ht₂.2.1
      have h21 : k₂.1 * (T / K) < (k₁.1 + 1) * (T / K) := lt_of_le_of_lt ht₂.1 ht₁.2.1
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
      · have : (k₁.1 + 1) * (T / K) ≤ k₂.1 * (T / K) := Nat.mul_le_mul_right _ hlt
        omega
      · exact hne (Fin.ext heq)
      · have : (k₂.1 + 1) * (T / K) ≤ k₁.1 * (T / K) := Nat.mul_le_mul_right _ hgt
        omega
  have hsum_res : ∀ k : Fin K, ∀ i : Fin m,
      (∑ k' : Fin K, if k'.1 ≤ k.1 then ∑ j : Fin n, Z_inc k' j i else 0) =
        resPeriodCount x 0 ((k.1 + 1) * (T / K)) i := by
    intro k i
    have hsplit :
        ∀ k' : Fin K, (if k'.1 ≤ k.1 then ∑ j : Fin n, Z_inc k' j i else 0) =
          if k'.1 < k.1 + 1 then resPeriodCount x (k'.1 * (T / K)) ((k'.1 + 1) * (T / K)) i
          else 0 := by
      intro k'
      by_cases h1 : k'.1 ≤ k.1
      · have h2 : k'.1 < k.1 + 1 := Nat.lt_succ_of_le h1
        simp only [h1, h2, ↓reduceIte]
        rw [resPeriodCount_eq_sum_typePeriodCount ω]
      · have h2 : ¬ k'.1 < k.1 + 1 := by omega
        simp [h1, h2]
    simp_rw [hsplit]
    clear hsplit
    have h_ind : ∀ q : ℕ, q ≤ K →
        (∑ k' : Fin K, if k'.1 < q then
          resPeriodCount x (k'.1 * (T / K)) ((k'.1 + 1) * (T / K)) i else 0) =
          resPeriodCount x 0 (q * (T / K)) i := by
      intro q hq
      induction q with
      | zero => simp [resPeriodCount_def]
      | succ q ih =>
        have hstep := ih (Nat.le_of_succ_le hq)
        rw [resPeriodCount_split x (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ q)),
          ← hstep]
        have hsingle :
            resPeriodCount x (q * (T / K)) ((q + 1) * (T / K)) i =
              ∑ k' : Fin K, if k' = ⟨q, hq⟩ then
                resPeriodCount x (k'.1 * (T / K)) ((k'.1 + 1) * (T / K)) i else 0 := by
          simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases h1 : k'.1 < q
        · have hne : k' ≠ ⟨q, hq⟩ := fun h ↦ by simp [h] at h1
          have h2 : k'.1 < q + 1 := Nat.lt_succ_of_lt h1
          simp [h1, h2, hne]
        · by_cases heq : k' = ⟨q, hq⟩
          · subst heq; simp
          · have hne : k'.1 ≠ q := fun h ↦ heq (Fin.ext h)
            have h2 : ¬ k'.1 < q + 1 := by omega
            simp [h1, h2, heq]
    exact h_ind (k.1 + 1) k.2
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hst : ((∑ k : Fin K, Z_inc k j i : ℕ) : ℝ) = (typePeriodCount ω x 0 T j i : ℝ) := by
      exact_mod_cast hsum_type j i
    push_cast at hst ⊢
    rw [hst]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsr :
        ((∑ k' : Fin K, if k'.1 ≤ k.1 then ∑ j : Fin n, Z_inc k' j i else 0 : ℕ) : ℝ) =
          (resPeriodCount x 0 ((k.1 + 1) * (T / K)) i : ℝ) := by
      exact_mod_cast hsum_res k i
    push_cast at hsr ⊢
    rw [hsr]

/-- Regret of period assignment sequence `x` relative to the hindsight offline optimum on `ω`. -/
noncomputable def regret {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) : ℝ :=
  totalCost I T ω x - offlineOpt I T ω

/-- Unfolding formula for `regret`. -/
lemma regret_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    regret I T ω x = totalCost I T ω x - offlineOpt I T ω := by
  rfl

/-! ### Stationary i.i.d. arrival process -/

/-- Convert a real finite probability distribution `ProbabilityTheory.IsProbDist` into a
`Convexity.StdSimplex ℝ≥0 X`. -/
noncomputable def toStdSimplexNNReal {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) : Convexity.StdSimplex ℝ≥0 X where
  weights := Finsupp.equivFunOnFinite.symm (fun x ↦ (p x).toNNReal)
  nonneg := fun _ ↦ bot_le
  total := by
    apply NNReal.coe_injective
    rw [Finsupp.sum_fintype _ _ (by simp)]
    push_cast
    have hcoe : ∀ x : X,
        (((Finsupp.equivFunOnFinite.symm (fun y ↦ (p y).toNNReal) : X →₀ ℝ≥0) x : ℝ)) =
          p x := by
      intro x
      change (((p x).toNNReal : ℝ)) = p x
      exact Real.coe_toNNReal _ (hp.nonneg x)
    simp_rw [hcoe]
    exact hp.sum_eq_one

/-- Unfolding formula for the weights of `toStdSimplexNNReal`. -/
@[simp]
lemma toStdSimplexNNReal_weights {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) :
    ((toStdSimplexNNReal hp).weights x : ℝ) = p x := by
  change ((p x).toNNReal : ℝ) = p x
  exact Real.coe_toNNReal _ (hp.nonneg x)

/-- The categorical probability measure on `Fin n` determined by `hp : IsProbDist p`. -/
noncomputable def arrivalMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) :
    Measure (Fin n) :=
  TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)

/-- Unfolding formula for `arrivalMeasure`. -/
lemma arrivalMeasure_def {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) :
    arrivalMeasure hp = TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp) := by
  rfl

/-- `arrivalMeasure hp` is a probability measure. -/
instance isProbabilityMeasure_arrivalMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (arrivalMeasure hp) :=
  TauCeti.Probability.isProbabilityMeasure_categoricalMeasure (toStdSimplexNNReal hp)

/-- Canonical product probability measure on arrival paths `Fin T → Fin n`. -/
noncomputable def arrivalProductMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    (T : ℕ) : Measure (Fin T → Fin n) :=
  Measure.pi fun _ : Fin T ↦ arrivalMeasure hp

/-- `arrivalProductMeasure hp T` is a probability measure. -/
instance isProbabilityMeasure_arrivalProductMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    (T : ℕ) : IsProbabilityMeasure (arrivalProductMeasure hp T) := by
  rw [arrivalProductMeasure]
  infer_instance

/-- Predicate stating that an arrival sequence `j : Fin T → Ω → Fin n` on `(Ω, P)` consists of
independent identically distributed draws from `arrivalMeasure hp`. -/
def IsIIDArrivals {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (P : Measure Ω) {p : Fin n → ℝ} (hp : IsProbDist p) (j : Fin T → Ω → Fin n) : Prop :=
  iIndepFun j P ∧ ∀ t : Fin T, HasLaw (j t) (arrivalMeasure hp) P

/-- Unfolding formula for `IsIIDArrivals`. -/
lemma isIIDArrivals_def {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (P : Measure Ω) {p : Fin n → ℝ} (hp : IsProbDist p) (j : Fin T → Ω → Fin n) :
    IsIIDArrivals P hp j = (iIndepFun j P ∧ ∀ t : Fin T, HasLaw (j t) (arrivalMeasure hp) P) := by
  rfl

/-- Coordinate projections on `Fin T → Fin n` under `arrivalProductMeasure hp T` are i.i.d. -/
lemma isIIDArrivals_eval_arrivalProductMeasure {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    (T : ℕ) :
    IsIIDArrivals (arrivalProductMeasure hp T) hp (fun t (ω : Fin T → Fin n) ↦ ω t) := by
  rw [isIIDArrivals_def]
  refine ⟨iIndepFun_pi (fun _ ↦ aemeasurable_id), fun t ↦ ?_⟩
  exact (measurePreserving_eval (fun _ : Fin T ↦ arrivalMeasure hp) t).hasLaw

/-! ### Section 2 deviation cost examples and positive assignment cost remark -/

/-- Example 1 (No penalty): `g_{ki}(a) = 0`. -/
noncomputable def noPenaltyInstance (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) : AllocationInstance K n m where
  cost := cost
  allowed := allowed
  target := 0
  target_mem_Icc := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  devCost := fun _ _ _ ↦ 0
  lipschitzBound := 0
  lipschitzBound_nonneg := le_rfl
  devCost_nonneg := fun _ _ _ _ ↦ le_rfl
  devCost_convex := fun _ _ ↦ convexOn_const 0 (convex_Icc 0 1)
  devCost_lipschitz := fun _ _ ↦ by
    simp only [Real.toNNReal_zero]
    exact LipschitzWith.const (0 : ℝ) |>.lipschitzOnWith
  devCost_target := fun _ _ ↦ rfl

/-- Cost matrix of `noPenaltyInstance`. -/
@[simp]
lemma noPenaltyInstance_cost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) :
    (noPenaltyInstance K n m cost allowed).cost = cost := by rfl

/-- Allowed resource sets of `noPenaltyInstance`. -/
@[simp]
lemma noPenaltyInstance_allowed (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) :
    (noPenaltyInstance K n m cost allowed).allowed = allowed := by rfl

/-- Targets of `noPenaltyInstance`. -/
@[simp]
lemma noPenaltyInstance_target (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) :
    (noPenaltyInstance K n m cost allowed).target = 0 := by rfl

/-- Deviation cost of `noPenaltyInstance`. -/
@[simp]
lemma noPenaltyInstance_devCost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (k : Fin K) (i : Fin m) (a : ℝ) :
    (noPenaltyInstance K n m cost allowed).devCost k i a = 0 := by rfl

/-- Example 2 (Underage/overage penalty):
`g_{ki}(a) = δ⁺_{ki} (a - ρ_{ki})⁺ + δ⁻_{ki} (ρ_{ki} - a)⁺`. -/
noncomputable def overagePenaltyInstance (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (deltaPlus deltaMinus : Fin K → Fin m → ℝ)
    (hdp : ∀ k i, 0 ≤ deltaPlus k i) (hdm : ∀ k i, 0 ≤ deltaMinus k i) :
    AllocationInstance K n m where
  cost := cost
  allowed := allowed
  target := target
  target_mem_Icc := htarget
  devCost := fun k i a ↦ deltaPlus k i * max (a - target k i) 0 +
    deltaMinus k i * max (target k i - a) 0
  lipschitzBound :=
    ((Finset.univ.sup (fun p : Fin K × Fin m ↦
      (max (deltaPlus p.1 p.2) (deltaMinus p.1 p.2)).toNNReal) : ℝ≥0) : ℝ)
  lipschitzBound_nonneg := NNReal.coe_nonneg _
  devCost_nonneg := fun k i a _ ↦
    add_nonneg (mul_nonneg (hdp k i) (le_max_right _ _))
      (mul_nonneg (hdm k i) (le_max_right _ _))
  devCost_convex := fun k i ↦ by
    have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun a ↦ max (a - target k i) 0) :=
      ((convexOn_id (convex_Icc 0 1)).sub (concaveOn_const _ (convex_Icc 0 1))).sup
        (convexOn_const 0 (convex_Icc 0 1))
    have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun a ↦ max (target k i - a) 0) :=
      ((convexOn_const _ (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1))).sup
        (convexOn_const 0 (convex_Icc 0 1))
    exact (h1.smul (hdp k i)).add (h2.smul (hdm k i))
  devCost_lipschitz := fun k i ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a _ b _
    rw [Real.dist_eq, Real.dist_eq]
    have hbound : max (deltaPlus k i) (deltaMinus k i) ≤
        ((Finset.univ.sup (fun p : Fin K × Fin m ↦
          (max (deltaPlus p.1 p.2) (deltaMinus p.1 p.2)).toNNReal) : ℝ≥0) : ℝ) := by
      have h0 : 0 ≤ max (deltaPlus k i) (deltaMinus k i) :=
        le_max_of_le_left (hdp k i)
      have hsup := Finset.le_sup (f := fun p : Fin K × Fin m ↦
        (max (deltaPlus p.1 p.2) (deltaMinus p.1 p.2)).toNNReal) (Finset.mem_univ (k, i))
      have hsup' : ((max (deltaPlus k i) (deltaMinus k i)).toNNReal : ℝ) ≤
          ((Finset.univ.sup (fun p : Fin K × Fin m ↦
            (max (deltaPlus p.1 p.2) (deltaMinus p.1 p.2)).toNNReal) : ℝ≥0) : ℝ) := by
        exact_mod_cast hsup
      rwa [Real.coe_toNNReal _ h0] at hsup'
    rw [Real.coe_toNNReal _ (NNReal.coe_nonneg _)]
    have hstep :
        |(deltaPlus k i * max (a - target k i) 0 + deltaMinus k i * max (target k i - a) 0) -
          (deltaPlus k i * max (b - target k i) 0 + deltaMinus k i * max (target k i - b) 0)| ≤
          max (deltaPlus k i) (deltaMinus k i) * |a - b| := by
      by_cases hab : b ≤ a
      · have h1 : max (a - target k i) 0 - max (b - target k i) 0 ≤ a - b := by
          rw [max_def, max_def]; split_ifs <;> linarith
        have h2 : max (target k i - b) 0 - max (target k i - a) 0 ≤ a - b := by
          rw [max_def, max_def]; split_ifs <;> linarith
        have hm1 : max (b - target k i) 0 ≤ max (a - target k i) 0 :=
          max_le_max_right 0 (by linarith)
        have hm2 : max (target k i - a) 0 ≤ max (target k i - b) 0 :=
          max_le_max_right 0 (by linarith)
        have hdp' := hdp k i
        have hdm' := hdm k i
        rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
        constructor
        · nlinarith [le_max_left (deltaPlus k i) (deltaMinus k i),
            le_max_right (deltaPlus k i) (deltaMinus k i)]
        · nlinarith [le_max_left (deltaPlus k i) (deltaMinus k i),
            le_max_right (deltaPlus k i) (deltaMinus k i)]
      · have hba : a ≤ b := le_of_not_ge hab
        have h1 : max (b - target k i) 0 - max (a - target k i) 0 ≤ b - a := by
          rw [max_def, max_def]; split_ifs <;> linarith
        have h2 : max (target k i - a) 0 - max (target k i - b) 0 ≤ b - a := by
          rw [max_def, max_def]; split_ifs <;> linarith
        have hm1 : max (a - target k i) 0 ≤ max (b - target k i) 0 :=
          max_le_max_right 0 (by linarith)
        have hm2 : max (target k i - b) 0 ≤ max (target k i - a) 0 :=
          max_le_max_right 0 (by linarith)
        have hdp' := hdp k i
        have hdm' := hdm k i
        rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub, abs_le]
        constructor
        · nlinarith [le_max_left (deltaPlus k i) (deltaMinus k i),
            le_max_right (deltaPlus k i) (deltaMinus k i)]
        · nlinarith [le_max_left (deltaPlus k i) (deltaMinus k i),
            le_max_right (deltaPlus k i) (deltaMinus k i)]
    exact hstep.trans (mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
  devCost_target := fun k i ↦ by simp

/-- Cost matrix of `overagePenaltyInstance`. -/
@[simp]
lemma overagePenaltyInstance_cost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (deltaPlus deltaMinus : Fin K → Fin m → ℝ)
    (hdp : ∀ k i, 0 ≤ deltaPlus k i) (hdm : ∀ k i, 0 ≤ deltaMinus k i) :
    (overagePenaltyInstance K n m cost allowed target htarget deltaPlus deltaMinus hdp hdm).cost =
      cost := by rfl

/-- Allowed resource sets of `overagePenaltyInstance`. -/
@[simp]
lemma overagePenaltyInstance_allowed (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (deltaPlus deltaMinus : Fin K → Fin m → ℝ)
    (hdp : ∀ k i, 0 ≤ deltaPlus k i) (hdm : ∀ k i, 0 ≤ deltaMinus k i) :
    (overagePenaltyInstance K n m cost allowed target htarget deltaPlus deltaMinus
      hdp hdm).allowed = allowed := by rfl

/-- Targets of `overagePenaltyInstance`. -/
@[simp]
lemma overagePenaltyInstance_target (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (deltaPlus deltaMinus : Fin K → Fin m → ℝ)
    (hdp : ∀ k i, 0 ≤ deltaPlus k i) (hdm : ∀ k i, 0 ≤ deltaMinus k i) :
    (overagePenaltyInstance K n m cost allowed target htarget deltaPlus deltaMinus
      hdp hdm).target = target := by rfl

/-- Deviation cost of `overagePenaltyInstance`. -/
@[simp]
lemma overagePenaltyInstance_devCost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (deltaPlus deltaMinus : Fin K → Fin m → ℝ)
    (hdp : ∀ k i, 0 ≤ deltaPlus k i) (hdm : ∀ k i, 0 ≤ deltaMinus k i)
    (k : Fin K) (i : Fin m) (a : ℝ) :
    (overagePenaltyInstance K n m cost allowed target htarget deltaPlus deltaMinus
      hdp hdm).devCost k i a =
      deltaPlus k i * max (a - target k i) 0 + deltaMinus k i * max (target k i - a) 0 := by rfl

/-- Special case of Example 2 (Absolute deviation penalty): `g_{ki}(a) = δ_{ki} |a - ρ_{ki}|`. -/
noncomputable def absPenaltyInstance (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    AllocationInstance K n m :=
  overagePenaltyInstance K n m cost allowed target htarget delta delta hd hd

/-- Cost matrix of `absPenaltyInstance`. -/
@[simp]
lemma absPenaltyInstance_cost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    (absPenaltyInstance K n m cost allowed target htarget delta hd).cost = cost := by rfl

/-- Allowed resource sets of `absPenaltyInstance`. -/
@[simp]
lemma absPenaltyInstance_allowed (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    (absPenaltyInstance K n m cost allowed target htarget delta hd).allowed = allowed := by rfl

/-- Targets of `absPenaltyInstance`. -/
@[simp]
lemma absPenaltyInstance_target (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    (absPenaltyInstance K n m cost allowed target htarget delta hd).target = target := by rfl

/-- Deviation cost of `absPenaltyInstance`. -/
@[simp]
lemma absPenaltyInstance_devCost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i)
    (k : Fin K) (i : Fin m) (a : ℝ) :
    (absPenaltyInstance K n m cost allowed target htarget delta hd).devCost k i a =
      delta k i * |a - target k i| := by
  simp only [absPenaltyInstance, overagePenaltyInstance_devCost, ← mul_add]
  congr 1
  rcases le_total a (target k i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]

/-- Example 3 (Squared deviation penalty): `g_{ki}(a) = δ_{ki} (a - ρ_{ki})^2`. -/
noncomputable def sqPenaltyInstance (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    AllocationInstance K n m where
  cost := cost
  allowed := allowed
  target := target
  target_mem_Icc := htarget
  devCost := fun k i a ↦ delta k i * (a - target k i) ^ 2
  lipschitzBound :=
    2 * ((Finset.univ.sup (fun p : Fin K × Fin m ↦ (delta p.1 p.2).toNNReal) : ℝ≥0) : ℝ)
  lipschitzBound_nonneg := by positivity
  devCost_nonneg := fun k i a _ ↦ mul_nonneg (hd k i) (sq_nonneg _)
  devCost_convex := fun k i ↦ by
    have hlin : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun a ↦ (a - target k i) ^ 2) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : (a * x + b * y - target k i) =
          a * (x - target k i) + b * (y - target k i) := by
        calc a * x + b * y - target k i
            = a * x + b * y - (a + b) * target k i := by rw [hab, one_mul]
          _ = a * (x - target k i) + b * (y - target k i) := by ring
      rw [hid]
      have hsq : a * (x - target k i) ^ 2 + b * (y - target k i) ^ 2 -
          (a * (x - target k i) + b * (y - target k i)) ^ 2 =
          a * b * ((x - target k i) - (y - target k i)) ^ 2 := by
        calc a * (x - target k i) ^ 2 + b * (y - target k i) ^ 2 -
            (a * (x - target k i) + b * (y - target k i)) ^ 2
            = (a - a ^ 2) * (x - target k i) ^ 2 + (b - b ^ 2) * (y - target k i) ^ 2 -
              2 * a * b * (x - target k i) * (y - target k i) := by ring
          _ = (a * (a + b) - a ^ 2) * (x - target k i) ^ 2 +
              (b * (a + b) - b ^ 2) * (y - target k i) ^ 2 -
              2 * a * b * (x - target k i) * (y - target k i) := by rw [hab, mul_one, mul_one]
          _ = a * b * ((x - target k i) - (y - target k i)) ^ 2 := by ring
      have hnn : 0 ≤ a * b * ((x - target k i) - (y - target k i)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    exact hlin.smul (hd k i)
  devCost_lipschitz := fun k i ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq]
    have ht := htarget k i
    have hsum_abs : |a + b - 2 * target k i| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, ht.1, ht.2]
    have hdel : delta k i ≤
        ((Finset.univ.sup (fun p : Fin K × Fin m ↦ (delta p.1 p.2).toNNReal) : ℝ≥0) : ℝ) := by
      have hsup := Finset.le_sup (f := fun p : Fin K × Fin m ↦ (delta p.1 p.2).toNNReal)
        (Finset.mem_univ (k, i))
      have hsup' : ((delta k i).toNNReal : ℝ) ≤
          ((Finset.univ.sup (fun p : Fin K × Fin m ↦ (delta p.1 p.2).toNNReal) : ℝ≥0) : ℝ) := by
        exact_mod_cast hsup
      rwa [Real.coe_toNNReal _ (hd k i)] at hsup'
    have hnn : 0 ≤ 2 *
        ((Finset.univ.sup (fun p : Fin K × Fin m ↦ (delta p.1 p.2).toNNReal) : ℝ≥0) : ℝ) := by
      positivity
    rw [Real.coe_toNNReal _ hnn]
    calc
      |delta k i * (a - target k i) ^ 2 - delta k i * (b - target k i) ^ 2|
          = |delta k i * ((a + b - 2 * target k i) * (a - b))| := by ring_nf
      _ = delta k i * (|a + b - 2 * target k i| * |a - b|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hd k i)]
      _ ≤ delta k i * (2 * |a - b|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)) (hd k i)
      _ = (2 * delta k i) * |a - b| := by ring
      _ ≤ (2 * ((Finset.univ.sup (fun p : Fin K × Fin m ↦
            (delta p.1 p.2).toNNReal) : ℝ≥0) : ℝ)) * |a - b| := by
          gcongr
  devCost_target := fun k i ↦ by simp

/-- Cost matrix of `sqPenaltyInstance`. -/
@[simp]
lemma sqPenaltyInstance_cost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    (sqPenaltyInstance K n m cost allowed target htarget delta hd).cost = cost := by rfl

/-- Allowed resource sets of `sqPenaltyInstance`. -/
@[simp]
lemma sqPenaltyInstance_allowed (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    (sqPenaltyInstance K n m cost allowed target htarget delta hd).allowed = allowed := by rfl

/-- Targets of `sqPenaltyInstance`. -/
@[simp]
lemma sqPenaltyInstance_target (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i) :
    (sqPenaltyInstance K n m cost allowed target htarget delta hd).target = target := by rfl

/-- Deviation cost of `sqPenaltyInstance`. -/
@[simp]
lemma sqPenaltyInstance_devCost (K n m : ℕ) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (htarget : ∀ k i, target k i ∈ Set.Icc (0 : ℝ) 1)
    (delta : Fin K → Fin m → ℝ) (hd : ∀ k i, 0 ≤ delta k i)
    (k : Fin K) (i : Fin m) (a : ℝ) :
    (sqPenaltyInstance K n m cost allowed target htarget delta hd).devCost k i a =
      delta k i * (a - target k i) ^ 2 := by rfl

/-- Remark 2 witness (`parts/preliminaries.tex`): even when assignment cost `c = 1 > 0`, for
squared deviation penalty `g(a) = 4 (a - 1)^2` (`K = 1, m = 1, n = 1`), assigning the single
arrival (`x = 1`) strictly beats rejecting (`x = 0`). -/
lemma positive_cost_assignment_optimal_witness :
    let I := sqPenaltyInstance 1 1 1 (fun _ _ ↦ 1) (fun _ ↦ Finset.univ)
      (fun _ _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ 4) (fun _ _ ↦ by norm_num)
    let ω : Fin 1 → Fin 1 := fun _ ↦ 0
    totalCost I 1 ω (fun _ _ ↦ 1) < totalCost I 1 ω (fun _ _ ↦ 0) := by
  simp only [totalCost_def, sqPenaltyInstance]
  have h1 : typePeriodCount (fun _ : Fin 1 ↦ (0 : Fin 1))
      (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℕ)) 0 1 0 0 = 1 := by
    simp [typePeriodCount_def]
  have h0 : typePeriodCount (fun _ : Fin 1 ↦ (0 : Fin 1))
      (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℕ)) 0 1 0 0 = 0 := by
    simp [typePeriodCount_def]
  have hr1 : resPeriodCount (fun _ : Fin 1 ↦ fun _ : Fin 1 ↦ (1 : ℕ)) 0 1 0 = 1 := by
    simp [resPeriodCount_def]
  have hr0 : resPeriodCount (fun _ : Fin 1 ↦ fun _ : Fin 1 ↦ (0 : ℕ)) 0 1 0 = 0 := by
    simp [resPeriodCount_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fin.val_zero, zero_add, Nat.div_self zero_lt_one, mul_one, Nat.cast_one]
  rw [h1, h0, hr1, hr0]
  norm_num

end Papers.arxiv_2412_12321
