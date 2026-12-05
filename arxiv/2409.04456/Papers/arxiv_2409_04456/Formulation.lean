module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
"Pattern based learning and optimisation through pricing for bin packing problem",
arXiv:2409.04456, https://arxiv.org/abs/2409.04456.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical formulations, algorithms, and results formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Bin Packing Formulations, Pattern Equivalence, Best Fit, and Martello–Toth Lower Bounds

Formalization of the bin packing problem formulations, online Best Fit benchmark examples,
pattern-based Gilmore–Gomory reformulation, Martello–Toth $L_1$/$L_2$ lower bounds, and
bin/pattern fill-rate metrics from Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li,
Bingchen Lin, and Jianfeng Ren, *Pattern based learning and optimisation through pricing for bin
packing problem* (`arXiv:2409.04456`).

## Main declarations
- **Offline BPP ILP (Section 2.1)**: `ILPAssignment`, `ILPAssignment.IsFeasible`,
  `ILPAssignment.binCount`, `minBinsILP`, `ILPAssignment.sum_size_mul_demand_le`,
  `exists_feasible_ilp_binCount_eq`, `exists_feasible_ilp`, `minBinsILP_ne_top_iff`,
  `exists_optimal_ilp`.
- **Feasible patterns & Gilmore–Gomory reformulation (Section 4.1)**: `IsFeasiblePattern`,
  `feasiblePatternFinset`, `mem_feasiblePatternFinset_iff`, `IsPatternPlanFeasible`,
  `patternPlanBinCount`, `minBinsPattern`, `exists_optimal_patternPlan`,
  `minBinsILP_eq_minBinsPattern`.
- **Bin and pattern fill rates (Sections 6.1–6.2)**: `patternFillRate`,
  `patternFillRate_nonneg`, `patternFillRate_le_one`, `ILPAssignment.binFillRate`,
  `ILPAssignment.binFillRate_nonneg`, `ILPAssignment.binFillRate_le_one`.
- **Online BPP, Best Fit & Table 1 (Section 2.2)**: `bestFitMinSlack`, `insertFirstSlack`,
  `bestFitNatStep`, `bestFitNatRun`, `bestFitNatRun_feasible`, `table1Case1`, `table1Case2`,
  `table1Sizes`, `table1Case1Qty`, `table1Case2Qty`, `bestFitNatRun_table1Case1`,
  `bestFitNatRun_table1Case2`, `table1Case1OptAssignment`, `table1Case1BFAssignment`,
  `table1Case2OptAssignment`, `table1Case2BFAssignment`, `minBinsILP_table1Case1`,
  `minBinsILP_table1Case2`.
- **Martello–Toth $L_1$ and $L_2$ lower bounds (Section 5.1)**: `l1Bound`, `l1Bound_le_binCount`,
  `mtLarge`, `mtMedium`, `mtSmall`, `l2BoundAt`, `l2BoundAt_le_binCount`,
  `l1Bound_le_l2BoundAt_zero`.

## Source correspondence (`main.tex`)
- Section 2.1 (`\label{eqn:packing}`, `eqn:objective`, `eqn:demand`, `eqn:constraint`, ll. 338–353):
  `ILPAssignment`, `ILPAssignment.IsFeasible`, `ILPAssignment.binCount`, `minBinsILP`, feasibility.
- Section 2.2 (`\label{tab:bpp}`, ll. 354–385): `bestFitNatStep`, `bestFitNatRun`,
  `bestFitNatRun_feasible`, `table1Case1`, `table1Case2`, optimal vs. Best Fit theorems.
- Section 4.1 (`\label{eqn:pattern_bpp}`, `eqn:pattern_bpp_constr`, ll. 493–508):
  `IsFeasiblePattern`, `feasiblePatternFinset`, `IsPatternPlanFeasible`, `patternPlanBinCount`,
  `minBinsPattern`, `minBinsILP_eq_minBinsPattern`.
- Section 5.1 (L2 lower bound, l. 697): `l1Bound`, `l2BoundAt`, `l2BoundAt_le_binCount`,
  `l1Bound_le_l2BoundAt_zero`.
- Sections 6.1–6.2 (bin and pattern fill rates, ll. 939, 1150): `patternFillRate`,
  `ILPAssignment.binFillRate`.
-/

@[expose] public section

namespace Papers.«arxiv_2409_04456»

/-! ### Offline BPP Integer Linear Programming Formulation -/

section OfflineILP

/-- An assignment for the offline bin packing ILP over finite item type `ι` and at most `U`
candidate bins, pairing binary bin-usage indicators `y` with item-type multiplicities `x`. -/
@[ext]
structure ILPAssignment (ι : Type*) (U : ℕ) where
  /-- Binary indicator for whether bin `j` is opened (`true`) or unused (`false`). -/
  y : Fin U → Bool
  /-- Number of items of type `t` packed into bin `j`. -/
  x : ι → Fin U → ℕ

section ILPDefs
variable {ι : Type*} [Fintype ι] {U : ℕ}

/-- Feasibility predicate for the offline BPP ILP (`eqn:demand` and `eqn:constraint`). -/
def ILPAssignment.IsFeasible (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) (a : ILPAssignment ι U) : Prop :=
  (∀ t, ∑ j, a.x t j = q t) ∧ (∀ j, ∑ t, s t * (a.x t j : ℝ) ≤ if a.y j then B else 0)
lemma ILPAssignment.isFeasible_def (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) (a : ILPAssignment ι U) :
    a.IsFeasible B s q = ((∀ t, ∑ j, a.x t j = q t) ∧
      (∀ j, ∑ t, s t * (a.x t j : ℝ) ≤ if a.y j then B else 0)) := rfl
@[simp, grind =] lemma ILPAssignment.isFeasible_iff {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {a : ILPAssignment ι U} : a.IsFeasible B s q ↔ (∀ t, ∑ j, a.x t j = q t) ∧
      (∀ j, ∑ t, s t * (a.x t j : ℝ) ≤ if a.y j then B else 0) := Iff.rfl
end ILPDefs

/-- Total number of opened bins in an ILP assignment `a` (`eqn:objective`). -/
def ILPAssignment.binCount {ι : Type*} {U : ℕ} (a : ILPAssignment ι U) : ℕ :=
  ∑ j, if a.y j then 1 else 0
lemma ILPAssignment.binCount_def {ι : Type*} {U : ℕ} (a : ILPAssignment ι U) :
    a.binCount = ∑ j, if a.y j then 1 else 0 := rfl
lemma ILPAssignment.binCount_eq_card_filter {ι : Type*} {U : ℕ} (a : ILPAssignment ι U) :
    a.binCount = (Finset.univ.filter fun j ↦ a.y j = true).card := by
  rw [ILPAssignment.binCount_def, Finset.card_filter]
/-- The bin count of any ILP assignment over `U` candidate bins is at most `U`. -/
theorem ILPAssignment.binCount_le {ι : Type*} {U : ℕ} (a : ILPAssignment ι U) : a.binCount ≤ U := by
  rw [a.binCount_eq_card_filter]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin U)

/-- Minimum number of bins over all feasible ILP assignments in `ENat` (`⊤` if infeasible). -/
noncomputable def minBinsILP {ι : Type*} [Fintype ι]
    (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) (U : ℕ) : ENat :=
  sInf { n : ENat | ∃ a : ILPAssignment ι U, a.IsFeasible B s q ∧ (a.binCount : ENat) = n }
lemma minBinsILP_def {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) (U : ℕ) :
    minBinsILP B s q U = sInf { n : ENat |
      ∃ a : ILPAssignment ι U, a.IsFeasible B s q ∧ (a.binCount : ENat) = n } := rfl
/-- Any feasible ILP assignment yields an upper bound on `minBinsILP`. -/
theorem minBinsILP_le_binCount {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    {a : ILPAssignment ι U} (ha : a.IsFeasible B s q) :
    minBinsILP B s q U ≤ (a.binCount : ENat) := sInf_le ⟨a, ha, rfl⟩
/-- Characterization of lower bounds on `minBinsILP`. -/
theorem le_minBinsILP_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    {n : ENat} : n ≤ minBinsILP B s q U ↔
      ∀ a : ILPAssignment ι U, a.IsFeasible B s q → n ≤ (a.binCount : ENat) :=
  ⟨fun hn _ ha ↦ hn.trans (minBinsILP_le_binCount ha),
    fun h ↦ le_sInf fun _ ⟨a, ha, hm⟩ ↦ hm ▸ h a ha⟩

/-- Volume lower bound: total item volume is at most capacity times the opened bin count. -/
theorem ILPAssignment.sum_size_mul_demand_le {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ}
    {q : ι → ℕ} {U : ℕ} {a : ILPAssignment ι U} (ha : a.IsFeasible B s q) :
    ∑ t, s t * (q t : ℝ) ≤ B * (a.binCount : ℝ) := by
  have hdem : ∑ t, s t * (q t : ℝ) = ∑ j : Fin U, ∑ t, s t * (a.x t j : ℝ) := by
    calc ∑ t, s t * (q t : ℝ) = ∑ t, s t * ∑ j : Fin U, (a.x t j : ℝ) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [← ha.1 t, Nat.cast_sum]
      _ = ∑ j : Fin U, ∑ t, s t * (a.x t j : ℝ) :=
          (Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum ..).trans Finset.sum_comm
  have hrhs : (∑ j : Fin U, (if a.y j then B else 0)) = B * (a.binCount : ℝ) := by
    have hbin : (a.binCount : ℝ) = ∑ j : Fin U, (if a.y j then (1 : ℝ) else 0) := by
      rw [a.binCount_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases a.y j <;> simp
    rw [hbin, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by cases a.y j <;> simp
  exact hdem.symm ▸ (Finset.sum_le_sum fun j _ ↦ ha.2 j).trans_eq hrhs

private lemma ilp_closed_mul_zero {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {U : ℕ} {a : ILPAssignment ι U} (hs : ∀ t, 0 ≤ s t) (ha : a.IsFeasible B s q)
    {j : Fin U} (hj : a.y j = false) (t : ι) : s t * (a.x t j : ℝ) = 0 := by
  have hcap := ha.2 j; simp only [hj, Bool.false_eq_true, ↓reduceIte] at hcap
  have hsingle := Finset.single_le_sum
    (fun t' _ ↦ mul_nonneg (hs t') (Nat.cast_nonneg (a.x t' j))) (Finset.mem_univ t)
  exact le_antisymm (hsingle.trans hcap) (mul_nonneg (hs t) (Nat.cast_nonneg (a.x t j)))

private lemma ilp_closed_x_zero {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    {a : ILPAssignment ι U} (hs : ∀ t, 0 ≤ s t) (ha : a.IsFeasible B s q)
    {j : Fin U} (hj : a.y j = false) {t : ι} (ht : 0 < s t) : a.x t j = 0 :=
  Nat.cast_eq_zero.mp ((mul_eq_zero.mp (ilp_closed_mul_zero hs ha hj t)).resolve_left ht.ne')

private def prefixSum {m : ℕ} (cnt : Fin m → ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => prefixSum cnt k + if h : k < m then cnt ⟨k, h⟩ else 0
private lemma prefixSum_mono {m : ℕ} (cnt : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum cnt a ≤ prefixSum cnt b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
      exact (Nat.eq_or_lt_of_le hab).elim (fun h ↦ by subst h; exact le_rfl)
        (fun h ↦ (ih (Nat.lt_succ_iff.mp h)).trans (Nat.le_add_right _ _))
private lemma prefixSum_succ_of_lt {m : ℕ} (cnt : Fin m → ℕ) (k : Fin m) :
    prefixSum cnt (k.1 + 1) = prefixSum cnt k.1 + cnt k := by simp [prefixSum, k.2]
private lemma sum_fin_lt_succ {m k : ℕ} (hk : k < m) (f : Fin m → ℕ) :
    (∑ j : Fin m with j.1 < k + 1, f j) = f ⟨k, hk⟩ + ∑ j : Fin m with j.1 < k, f j := by
  have hsplit : (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp : (⟨k, hk⟩ : Fin m) ∉ _)]
private lemma prefixSum_top_eq_sum {m : ℕ} (cnt : Fin m → ℕ) :
    prefixSum cnt m = ∑ k : Fin m, cnt k := by
  have hstep : ∀ r ≤ m, prefixSum cnt r = ∑ k : Fin m with k.1 < r, cnt k := fun r ↦ by
    induction r with
    | zero => intro _; simp [prefixSum]
    | succ r ih => intro hr; have hrlt : r < m := hr; simp only [prefixSum, hrlt, ↓reduceDIte]
                   rw [ih (Nat.le_of_succ_le hr), sum_fin_lt_succ hrlt, add_comm]
  rw [hstep m le_rfl]; congr 1; ext k; simp
private lemma prefixSum_interval_card {m U : ℕ} (cnt : Fin m → ℕ) (hU : ∑ k : Fin m, cnt k ≤ U)
    (k : Fin m) : ((Finset.univ : Finset (Fin U)).filter
      fun j ↦ prefixSum cnt k.1 ≤ j.1 ∧ j.1 < prefixSum cnt (k.1 + 1)).card = cnt k := by
  have hle := (prefixSum_mono cnt k.2).trans ((prefixSum_top_eq_sum cnt).trans_le hU)
  have himg : ((Finset.univ : Finset (Fin U)).filter fun j ↦ prefixSum cnt k.1 ≤ j.1 ∧
      j.1 < prefixSum cnt (k.1 + 1)).image Fin.val =
      Finset.Ico (prefixSum cnt k.1) (prefixSum cnt (k.1 + 1)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨_, hj, hjx⟩ ↦ hjx ▸ hj, fun hx ↦ ⟨⟨x, hx.2.trans_le hle⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico,
    prefixSum_succ_of_lt, Nat.add_sub_cancel_left]
private lemma prefixSum_interval_disjoint {m : ℕ} (cnt : Fin m → ℕ) {k₁ k₂ : Fin m}
    (hne : k₁ ≠ k₂) {x : ℕ} (h₁ : prefixSum cnt k₁.1 ≤ x ∧ x < prefixSum cnt (k₁.1 + 1))
    (h₂ : prefixSum cnt k₂.1 ≤ x ∧ x < prefixSum cnt (k₂.1 + 1)) : False := by
  rcases Nat.lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have hle : prefixSum cnt (k₁.1 + 1) ≤ prefixSum cnt k₂.1 := prefixSum_mono cnt hlt; omega
  · exact hne (Fin.ext heq)
  · have hle : prefixSum cnt (k₂.1 + 1) ≤ prefixSum cnt k₁.1 := prefixSum_mono cnt hgt; omega
private lemma prefixSum_interval_exists {m : ℕ} (cnt : Fin m → ℕ) : ∀ r ≤ m, ∀ x < prefixSum cnt r,
    ∃ k : Fin m, k.1 < r ∧ prefixSum cnt k.1 ≤ x ∧ x < prefixSum cnt (k.1 + 1) := by
  intro r; induction r with
  | zero => intro _ x hx; simp [prefixSum] at hx
  | succ r ih =>
    intro hr x hx; have hrlt : r < m := hr; simp only [prefixSum, hrlt, ↓reduceDIte] at hx
    by_cases hx' : x < prefixSum cnt r
    · obtain ⟨k, hkr, hk⟩ := ih (Nat.le_of_succ_le hr) x hx'
      exact ⟨k, hkr.trans (Nat.lt_succ_self r), hk⟩
    · refine ⟨⟨r, hrlt⟩, Nat.lt_succ_self r, Nat.not_lt.mp hx', ?_⟩
      rw [prefixSum_succ_of_lt]; exact hx
private lemma nat_trim_sum {U : ℕ} (g : Fin U → ℕ) (q : ℕ) (hq : q ≤ ∑ j : Fin U, g j) :
    ∃ f : Fin U → ℕ, (∀ j, f j ≤ g j) ∧ ∑ j, f j = q := by
  refine ⟨fun j ↦ min (prefixSum g (j.1 + 1)) q - min (prefixSum g j.1) q,
    fun j ↦ by have hP := prefixSum_succ_of_lt g j; dsimp only; omega, ?_⟩
  have hstep : ∀ k ≤ U, ∑ j : Fin U with j.1 < k,
      (min (prefixSum g (j.1 + 1)) q - min (prefixSum g j.1) q) = min (prefixSum g k) q := by
    intro k; induction k with
    | zero => intro _; simp [prefixSum]
    | succ k ih =>
      intro hk; rw [sum_fin_lt_succ hk, ih (Nat.le_of_succ_le hk)]
      have hmono := min_le_min_right q (prefixSum_mono g (Nat.le_add_right k 1)); dsimp only; omega
  rw [show (Finset.univ : Finset (Fin U)) = Finset.univ.filter (fun j : Fin U ↦ j.1 < U) from
    by ext j; simp, hstep U le_rfl, prefixSum_top_eq_sum g, min_eq_right hq]
private lemma card_filter_lt_eq {U K : ℕ} (hK : K ≤ U) (y : Fin U → Bool)
    (hy : ∀ j, y j = decide (j.1 < K)) :
    (Finset.univ.filter fun j : Fin U ↦ y j = true).card = K := by
  have himg : (Finset.univ.filter fun j : Fin U ↦ y j = true).image Fin.val = Finset.range K := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, hy, decide_eq_true_eq]
    exact ⟨fun ⟨_, hj, hjx⟩ ↦ hjx ▸ hj, fun hx ↦ ⟨⟨x, hx.trans_le hK⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Explicit single-item-per-bin construction proving ILP feasibility with bin count `∑ t, q t`
whenever every item fits in a bin and `∑ t, q t ≤ U`. -/
theorem exists_feasible_ilp_binCount_eq {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {U : ℕ} (hs : ∀ t, s t ≤ B) (hU : ∑ t, q t ≤ U) :
    ∃ a : ILPAssignment ι U, a.IsFeasible B s q ∧ a.binCount = ∑ t, q t := by
  classical
  let m := Fintype.card ι; let e : ι ≃ Fin m := Fintype.equivFin ι
  let cnt : Fin m → ℕ := fun k ↦ q (e.symm k)
  have hsum_cnt : ∑ k : Fin m, cnt k = ∑ t, q t := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  let a : ILPAssignment ι U :=
    { y := fun j ↦ decide (j.1 < ∑ t, q t)
      x := fun t j ↦
        if prefixSum cnt (e t).1 ≤ j.1 ∧ j.1 < prefixSum cnt ((e t).1 + 1) then 1 else 0 }
  refine ⟨a, ⟨fun t ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · rw [show (∑ j : Fin U, a.x t j) = ((Finset.univ : Finset (Fin U)).filter fun j ↦
          prefixSum cnt (e t).1 ≤ j.1 ∧ j.1 < prefixSum cnt ((e t).1 + 1)).card by
        simp [a, Finset.sum_boole], prefixSum_interval_card cnt (hsum_cnt.symm ▸ hU) (e t)]
    simp [cnt]
  · by_cases hj : j.1 < ∑ t, q t
    · obtain ⟨k, _, hk⟩ := prefixSum_interval_exists cnt m le_rfl j.1
        ((prefixSum_top_eq_sum cnt).symm ▸ hsum_cnt.symm ▸ hj)
      have hy : a.y j = true := decide_eq_true hj; simp only [hy, ↓reduceIte]
      have hterm : ∀ t : ι, s t * (a.x t j : ℝ) = if t = e.symm k then s (e.symm k) else 0 := by
        intro t; by_cases ht : t = e.symm k
        · subst ht; simp [a, hk]
        · have hx0 : a.x t j = 0 := by
            dsimp [a]; rw [ite_eq_right_iff]; exact fun h ↦ False.elim (prefixSum_interval_disjoint
              cnt (fun heq ↦ ht (by rw [← heq, Equiv.symm_apply_apply])) h hk)
          simp [hx0, ht]
      simp_rw [hterm]; simpa using hs (e.symm k)
    · have hy : a.y j = false := decide_eq_false hj; simp only [hy, Bool.false_eq_true, ↓reduceIte]
      have hzero : ∀ t : ι, a.x t j = 0 := fun t ↦ by
        dsimp [a]; rw [ite_eq_right_iff]; intro h
        have hlt := h.2.trans_le (prefixSum_mono cnt (e t).2)
        rw [prefixSum_top_eq_sum cnt, hsum_cnt] at hlt; exact False.elim (hj hlt)
      simp [hzero]
  · rw [ILPAssignment.binCount_eq_card_filter]; exact card_filter_lt_eq hU a.y fun _ ↦ rfl
/-- Feasibility existence for the offline BPP ILP when item sizes lie in `[0, B]` and total
demand does not exceed the bin limit `U`. -/
theorem exists_feasible_ilp {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ B) (hU : ∑ t, q t ≤ U) :
    ∃ a : ILPAssignment ι U, a.IsFeasible B s q :=
  let ⟨a, ha, _⟩ := exists_feasible_ilp_binCount_eq (fun t ↦ (hs t).2) hU; ⟨a, ha⟩
/-- `minBinsILP` is finite (`≠ ⊤`) if and only if at least one feasible ILP assignment exists. -/
theorem minBinsILP_ne_top_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ} :
    minBinsILP B s q U ≠ ⊤ ↔ ∃ a : ILPAssignment ι U, a.IsFeasible B s q := by
  constructor
  · intro hne
    have hnon : ({ n : ENat | ∃ a : ILPAssignment ι U,
        a.IsFeasible B s q ∧ (a.binCount : ENat) = n }).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro hempty
      exact hne (by rw [minBinsILP_def, hempty, sInf_empty])
    rcases hnon with ⟨_, a, ha, _⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top a.binCount) (minBinsILP_le_binCount ha)
/-- Attainment of the ILP minimum whenever a feasible assignment exists. -/
theorem exists_optimal_ilp {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    (hfeas : ∃ a : ILPAssignment ι U, a.IsFeasible B s q) :
    ∃ a : ILPAssignment ι U, a.IsFeasible B s q ∧ (a.binCount : ENat) = minBinsILP B s q U := by
  rcases hfeas with ⟨a₀, ha₀⟩
  have hmem : minBinsILP B s q U ∈ { n : ENat | ∃ a : ILPAssignment ι U,
      a.IsFeasible B s q ∧ (a.binCount : ENat) = n } := csInf_mem ⟨_, a₀, ha₀, rfl⟩
  exact hmem
end OfflineILP

/-! ### Feasible Patterns, Gilmore–Gomory Reformulation, and Fill Rates -/
section PatternPlan
variable {ι : Type*}
/-- Feasibility of a pattern-use vector `z` over `P` for demands `q` (`eqn:pattern_bpp_constr`). -/
def IsPatternPlanFeasible (P : Finset (ι → ℕ)) (q : ι → ℕ) (z : (ι → ℕ) → ℕ) : Prop :=
  ∀ t, q t ≤ ∑ p ∈ P, p t * z p
lemma isPatternPlanFeasible_def (P : Finset (ι → ℕ)) (q : ι → ℕ) (z : (ι → ℕ) → ℕ) :
    IsPatternPlanFeasible P q z = (∀ t, q t ≤ ∑ p ∈ P, p t * z p) := rfl
@[simp, grind =] lemma isPatternPlanFeasible_iff {P : Finset (ι → ℕ)} {q : ι → ℕ}
    {z : (ι → ℕ) → ℕ} : IsPatternPlanFeasible P q z ↔ ∀ t, q t ≤ ∑ p ∈ P, p t * z p := Iff.rfl
/-- Total number of bins used by a pattern-based plan `z` over `P` (`eqn:pattern_bpp`). -/
def patternPlanBinCount (P : Finset (ι → ℕ)) (z : (ι → ℕ) → ℕ) : ℕ := ∑ p ∈ P, z p
lemma patternPlanBinCount_def (P : Finset (ι → ℕ)) (z : (ι → ℕ) → ℕ) :
    patternPlanBinCount P z = ∑ p ∈ P, z p := rfl
/-- Minimum number of bins over all feasible pattern-based plans on `P` in `ENat`. -/
noncomputable def minBinsPattern (P : Finset (ι → ℕ)) (q : ι → ℕ) : ENat :=
  sInf { n : ENat | ∃ z : (ι → ℕ) → ℕ,
    IsPatternPlanFeasible P q z ∧ (patternPlanBinCount P z : ENat) = n }
lemma minBinsPattern_def (P : Finset (ι → ℕ)) (q : ι → ℕ) : minBinsPattern P q =
    sInf { n : ENat | ∃ z : (ι → ℕ) → ℕ,
      IsPatternPlanFeasible P q z ∧ (patternPlanBinCount P z : ENat) = n } := rfl
/-- Any feasible pattern plan yields an upper bound on `minBinsPattern`. -/
theorem minBinsPattern_le_binCount {P : Finset (ι → ℕ)} {q : ι → ℕ} {z : (ι → ℕ) → ℕ}
    (hz : IsPatternPlanFeasible P q z) :
    minBinsPattern P q ≤ (patternPlanBinCount P z : ENat) := sInf_le ⟨z, hz, rfl⟩
/-- Attainment of the minimum pattern-based bin count whenever a feasible plan exists. -/
theorem exists_optimal_patternPlan {P : Finset (ι → ℕ)} {q : ι → ℕ}
    (hfeas : ∃ z : (ι → ℕ) → ℕ, IsPatternPlanFeasible P q z) :
    ∃ z : (ι → ℕ) → ℕ, IsPatternPlanFeasible P q z ∧
      (patternPlanBinCount P z : ENat) = minBinsPattern P q := by
  rcases hfeas with ⟨z₀, hz₀⟩
  have hmem : minBinsPattern P q ∈ { n : ENat | ∃ z : (ι → ℕ) → ℕ,
      IsPatternPlanFeasible P q z ∧ (patternPlanBinCount P z : ENat) = n } :=
    csInf_mem ⟨_, z₀, hz₀, rfl⟩
  exact hmem
end PatternPlan

section PatternFintype
variable {ι : Type*} [Fintype ι]

/-- Feasibility of a pattern `p : ι → ℕ`: total item size is at most bin capacity `B`. -/
def IsFeasiblePattern (B : ℝ) (s : ι → ℝ) (p : ι → ℕ) : Prop := ∑ t, (p t : ℝ) * s t ≤ B
lemma isFeasiblePattern_def (B : ℝ) (s : ι → ℝ) (p : ι → ℕ) :
    IsFeasiblePattern B s p = (∑ t, (p t : ℝ) * s t ≤ B) := rfl
@[simp, grind =] lemma isFeasiblePattern_iff {B : ℝ} {s : ι → ℝ} {p : ι → ℕ} :
    IsFeasiblePattern B s p ↔ ∑ t, (p t : ℝ) * s t ≤ B := Iff.rfl

/-- Explicit finite set of all feasible patterns via `Nat.floor (B / s t)` in `Fintype.piFinset`. -/
noncomputable def feasiblePatternFinset [DecidableEq ι] (B : ℝ) (s : ι → ℝ) : Finset (ι → ℕ) :=
  @Finset.filter (ι → ℕ) (fun p ↦ ∑ t, (p t : ℝ) * s t ≤ B) (Classical.decPred _)
    (Fintype.piFinset fun t ↦ Finset.Icc 0 (Nat.floor (B / s t)))
lemma feasiblePatternFinset_def [DecidableEq ι] (B : ℝ) (s : ι → ℝ) :
    feasiblePatternFinset B s =
      @Finset.filter (ι → ℕ) (fun p ↦ ∑ t, (p t : ℝ) * s t ≤ B) (Classical.decPred _)
        (Fintype.piFinset fun t ↦ Finset.Icc 0 (Nat.floor (B / s t))) := rfl
/-- When all item sizes are strictly positive, membership in `feasiblePatternFinset B s` is
equivalent to `IsFeasiblePattern B s p`. -/
theorem mem_feasiblePatternFinset_iff [DecidableEq ι] {B : ℝ} {s : ι → ℝ}
    (hs : ∀ t, 0 < s t) {p : ι → ℕ} :
    p ∈ feasiblePatternFinset B s ↔ IsFeasiblePattern B s p := by
  classical
  simp only [feasiblePatternFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Nat.zero_le, true_and, isFeasiblePattern_iff]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨fun t ↦ ?_, hp⟩⟩
  exact Nat.le_floor ((le_div_iff₀ (hs t)).mpr ((Finset.single_le_sum (fun t' _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hs t').le) (Finset.mem_univ t)).trans hp))
private lemma mem_feasiblePatternFinset_imp [DecidableEq ι] {B : ℝ} {s : ι → ℝ} {p : ι → ℕ}
    (hp : p ∈ feasiblePatternFinset B s) : IsFeasiblePattern B s p := by
  classical
  exact (Finset.mem_filter.mp hp).2
private lemma minBinsILP_le_minBinsPattern [DecidableEq ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {U : ℕ} (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B) (hU : ∑ t, q t ≤ U) :
    minBinsILP B s q U ≤ minBinsPattern (feasiblePatternFinset B s) q := by
  classical
  let P := feasiblePatternFinset B s; refine le_sInf fun n ⟨z, hz, hzn⟩ ↦ ?_; subst hzn
  by_cases hK : patternPlanBinCount P z ≤ U
  · let m := P.card; let eP : P ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe P)
    let cnt : Fin m → ℕ := fun k ↦ z (eP.symm k).1
    have hsum_cnt : ∑ k : Fin m, cnt k = patternPlanBinCount P z :=
      (Fintype.sum_equiv eP.symm _ (fun p : P ↦ z p.1) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort P z)
    let rawX : ι → Fin U → ℕ := fun t j ↦ ∑ k : Fin m,
      if prefixSum cnt k.1 ≤ j.1 ∧ j.1 < prefixSum cnt (k.1 + 1) then (eP.symm k).1 t else 0
    have hraw_cov : ∀ t, q t ≤ ∑ j : Fin U, rawX t j := fun t ↦ by
      have hinner : ∀ k : Fin m, (∑ j : Fin U, if prefixSum cnt k.1 ≤ j.1 ∧
          j.1 < prefixSum cnt (k.1 + 1) then (eP.symm k).1 t else 0) = (eP.symm k).1 t * cnt k :=
        fun k ↦ by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, prefixSum_interval_card cnt (hsum_cnt.symm ▸ hK) k, mul_comm]
      rw [show ∑ j : Fin U, rawX t j = ∑ k : Fin m, ∑ j : Fin U, _ from Finset.sum_comm]
      simp_rw [hinner]
      exact ((Fintype.sum_equiv eP.symm _ (fun p : P ↦ p.1 t * z p.1) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort P fun p ↦ p t * z p)) ▸ hz t
    choose f hf_le hf_sum using fun t ↦ nat_trim_sum (rawX t) (q t) (hraw_cov t)
    let a : ILPAssignment ι U := { y := fun j ↦ decide (j.1 < patternPlanBinCount P z), x := f }
    have ha_feas : a.IsFeasible B s q := ⟨hf_sum, fun j ↦ by
      by_cases hj : j.1 < patternPlanBinCount P z
      · obtain ⟨k, _, hk⟩ := prefixSum_interval_exists cnt m le_rfl j.1
          ((prefixSum_top_eq_sum cnt).symm ▸ hsum_cnt.symm ▸ hj)
        have hy : a.y j = true := decide_eq_true hj; simp only [hy, ↓reduceIte]
        have hraw_eq : ∀ t, rawX t j = (eP.symm k).1 t := fun t ↦ by
          dsimp [rawX]; rw [Finset.sum_eq_single k]
          · simp [hk]
          · intro k' _ hne; rw [ite_eq_right_iff]
            exact fun h ↦ False.elim (prefixSum_interval_disjoint cnt hne h hk)
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        have hle_raw := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hf_le t j)) (hsPos t).le
        exact hle_raw.trans (by
          simp_rw [hraw_eq, mul_comm (s _)]; exact mem_feasiblePatternFinset_imp (eP.symm k).2)
      · have hy : a.y j = false := decide_eq_false hj
        simp only [hy, Bool.false_eq_true, ↓reduceIte]
        have hraw_zero : ∀ t, rawX t j = 0 := fun t ↦ Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with h
          · exfalso; have hlt := h.2.trans_le (prefixSum_mono cnt k.2)
            rw [prefixSum_top_eq_sum cnt, hsum_cnt] at hlt; exact hj hlt
          · rfl
        simp [a, fun t ↦ Nat.eq_zero_of_le_zero ((hf_le t j).trans_eq (hraw_zero t))]⟩
    have ha_cnt : a.binCount = patternPlanBinCount P z := by
      rw [ILPAssignment.binCount_eq_card_filter]; exact card_filter_lt_eq hK a.y fun _ ↦ rfl
    exact (minBinsILP_le_binCount ha_feas).trans_eq (congrArg Nat.cast ha_cnt)
  · obtain ⟨a, ha, _⟩ := exists_feasible_ilp_binCount_eq hsLe hU
    exact (minBinsILP_le_binCount ha).trans
      (Nat.cast_le.mpr (a.binCount_le.trans (Nat.lt_of_not_ge hK).le))
private lemma minBinsPattern_le_minBinsILP [DecidableEq ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {U : ℕ} (hsPos : ∀ t, 0 < s t) :
    minBinsPattern (feasiblePatternFinset B s) q ≤ minBinsILP B s q U := by
  classical
  let P := feasiblePatternFinset B s; refine le_sInf fun n ⟨a, ha, han⟩ ↦ ?_; subst han
  let J : Finset (Fin U) := Finset.univ.filter fun j ↦ a.y j = true
  have hunused : ∀ j ∉ J, ∀ t, a.x t j = 0 := fun j hj t ↦ ilp_closed_x_zero
    (fun t' ↦ (hsPos t').le) ha (Bool.eq_false_iff.mpr fun h ↦ hj (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)) (hsPos t)
  have hmap : ∀ j ∈ J, (fun t ↦ a.x t j) ∈ P := fun j hj ↦ by
    have hcap := ha.2 j; simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte] at hcap
    rw [mem_feasiblePatternFinset_iff hsPos, isFeasiblePattern_iff]; simpa [mul_comm] using hcap
  let z : (ι → ℕ) → ℕ := fun p ↦ (J.filter fun j ↦ (fun t ↦ a.x t j) = p).card
  have hz_feas : IsPatternPlanFeasible P q z := fun t ↦ by
    have h1 : ∀ p ∈ P, p t * z p =
        ∑ j ∈ J.filter (fun j ↦ (fun t ↦ a.x t j) = p), a.x t j := fun p _ ↦
      (by simp [z, Finset.sum_const, smul_eq_mul, mul_comm] :
        p t * z p = ∑ _j ∈ J.filter (fun j ↦ (fun t ↦ a.x t j) = p), p t).trans
        (Finset.sum_congr rfl fun j hj ↦ (congrFun (Finset.mem_filter.mp hj).2 t).symm)
    rw [← ha.1 t, ← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj ↦ hunused j hj t),
      ← Finset.sum_fiberwise_of_maps_to hmap (fun j ↦ a.x t j), ← Finset.sum_congr rfl h1]
  have hz_cnt : patternPlanBinCount P z = a.binCount := by
    rw [patternPlanBinCount_def, a.binCount_eq_card_filter]
    exact (Finset.card_eq_sum_card_fiberwise hmap).symm
  exact (minBinsPattern_le_binCount hz_feas).trans_eq (congrArg Nat.cast hz_cnt)
/-- Equivalence theorem between the offline ILP formulation and the Gilmore–Gomory pattern-based
reformulation over all feasible patterns `feasiblePatternFinset B s`. -/
theorem minBinsILP_eq_minBinsPattern [DecidableEq ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B) (hU : ∑ t, q t ≤ U) :
    minBinsILP B s q U = minBinsPattern (feasiblePatternFinset B s) q :=
  le_antisymm (minBinsILP_le_minBinsPattern hsPos hsLe hU) (minBinsPattern_le_minBinsILP hsPos)

/-! #### Bin and pattern fill rates (Sections 6.1–6.2) -/

/-- Pattern fill rate: ratio of total item size in pattern `p` to bin capacity `B`. -/
noncomputable def patternFillRate (B : ℝ) (s : ι → ℝ) (p : ι → ℕ) : ℝ :=
  (∑ t, (p t : ℝ) * s t) / B
lemma patternFillRate_def (B : ℝ) (s : ι → ℝ) (p : ι → ℕ) :
    patternFillRate B s p = (∑ t, (p t : ℝ) * s t) / B := rfl
/-- Nonnegativity of `patternFillRate` under positive capacity and nonnegative item sizes. -/
theorem patternFillRate_nonneg {B : ℝ} {s : ι → ℝ} {p : ι → ℕ} (hB : 0 < B) (hs : ∀ t, 0 ≤ s t) :
    0 ≤ patternFillRate B s p :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (Nat.cast_nonneg _) (hs t)) hB.le
/-- Every feasible pattern has fill rate at most `1` when bin capacity is positive. -/
theorem patternFillRate_le_one {B : ℝ} {s : ι → ℝ} {p : ι → ℕ}
    (hB : 0 < B) (hp : IsFeasiblePattern B s p) : patternFillRate B s p ≤ 1 :=
  (div_le_one hB).mpr hp
/-- Combined fill-rate bounds `0 ≤ patternFillRate B s p ≤ 1` for feasible patterns. -/
theorem patternFillRate_mem_Icc {B : ℝ} {s : ι → ℝ} {p : ι → ℕ}
    (hB : 0 < B) (hs : ∀ t, 0 ≤ s t) (hp : IsFeasiblePattern B s p) :
    0 ≤ patternFillRate B s p ∧ patternFillRate B s p ≤ 1 :=
  ⟨patternFillRate_nonneg hB hs, patternFillRate_le_one hB hp⟩
/-- Bin fill rate: ratio of total item size packed in bin `j` of assignment `a` to `B`. -/
noncomputable def ILPAssignment.binFillRate {U : ℕ} (B : ℝ) (s : ι → ℝ)
    (a : ILPAssignment ι U) (j : Fin U) : ℝ := (∑ t, s t * (a.x t j : ℝ)) / B
lemma ILPAssignment.binFillRate_def {U : ℕ} (B : ℝ) (s : ι → ℝ) (a : ILPAssignment ι U)
    (j : Fin U) : a.binFillRate B s j = (∑ t, s t * (a.x t j : ℝ)) / B := rfl
/-- A bin's fill rate coincides with the pattern fill rate of its packed item counts. -/
theorem ILPAssignment.binFillRate_eq_patternFillRate {U : ℕ} (B : ℝ) (s : ι → ℝ)
    (a : ILPAssignment ι U) (j : Fin U) :
    a.binFillRate B s j = patternFillRate B s (fun t ↦ a.x t j) := by
  simp [ILPAssignment.binFillRate, patternFillRate, mul_comm]
/-- Nonnegativity of `binFillRate` under positive capacity and nonnegative item sizes. -/
theorem ILPAssignment.binFillRate_nonneg {U : ℕ} {B : ℝ} {s : ι → ℝ} {a : ILPAssignment ι U}
    (hB : 0 < B) (hs : ∀ t, 0 ≤ s t) (j : Fin U) : 0 ≤ a.binFillRate B s j :=
  a.binFillRate_eq_patternFillRate B s j ▸ patternFillRate_nonneg hB hs
/-- Every bin in a feasible ILP assignment has fill rate at most `1` when capacity is positive. -/
theorem ILPAssignment.binFillRate_le_one {U : ℕ} {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {a : ILPAssignment ι U} (hB : 0 < B) (ha : a.IsFeasible B s q) (j : Fin U) :
    a.binFillRate B s j ≤ 1 := by
  refine (div_le_one hB).mpr ?_; have hcap := ha.2 j
  cases hy : a.y j
  · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hcap; exact hcap.trans hB.le
  · simpa [hy] using hcap
/-- Any closed bin in a feasible assignment with nonnegative item sizes has fill rate `0`. -/
theorem ILPAssignment.binFillRate_eq_zero_of_not_used {U : ℕ} {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {a : ILPAssignment ι U} (ha : a.IsFeasible B s q) (hs : ∀ t, 0 ≤ s t)
    {j : Fin U} (hy : a.y j = false) : a.binFillRate B s j = 0 := by
  have hcap := ha.2 j; simp only [hy, Bool.false_eq_true, ↓reduceIte] at hcap
  have hnonneg : 0 ≤ ∑ t, s t * (a.x t j : ℝ) :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hs t) (Nat.cast_nonneg (a.x t j))
  simp [ILPAssignment.binFillRate, le_antisymm hcap hnonneg]
end PatternFintype

/-! ### Online BPP, Best Fit Heuristic, and Table 1 Instances -/

section OnlineBestFit

/-- Minimum nonnegative remaining slack `B - (b.sum + w)` among open bins `b` fitting `w`. -/
def bestFitMinSlack (B w : ℕ) : List (List ℕ) → Option ℕ
  | [] => none
  | b :: bs =>
    let rest := bestFitMinSlack B w bs
    if b.sum + w ≤ B then
      match rest with | none => some (B - (b.sum + w)) | some m => some (min (B - (b.sum + w)) m)
    else rest
/-- Inserts `w` at the end of the earliest open bin achieving slack `m` with `b.sum + w ≤ B`. -/
def insertFirstSlack (B w m : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[w]]
  | b :: bs => if b.sum + w ≤ B ∧ B - (b.sum + w) = m then (b ++ [w]) :: bs
    else b :: insertFirstSlack B w m bs
/-- One online step of the Best Fit heuristic for capacity `B`, breaking ties by earliest bin. -/
def bestFitNatStep (B : ℕ) (bins : List (List ℕ)) (w : ℕ) : List (List ℕ) :=
  match bestFitMinSlack B w bins with
  | none => bins ++ [[w]] | some m => insertFirstSlack B w m bins
lemma bestFitNatStep_def (B : ℕ) (bins : List (List ℕ)) (w : ℕ) :
    bestFitNatStep B bins w = match bestFitMinSlack B w bins with
      | none => bins ++ [[w]] | some m => insertFirstSlack B w m bins := rfl
/-- Runs Best Fit sequentially on a list of item sizes with bin capacity `B`. -/
def bestFitNatRun (B : ℕ) (items : List ℕ) : List (List ℕ) := items.foldl (bestFitNatStep B) []
lemma bestFitNatRun_def (B : ℕ) (items : List ℕ) :
    bestFitNatRun B items = items.foldl (bestFitNatStep B) [] := rfl
/-- Characterization of `bestFitMinSlack = none`: no open bin can fit `w`. -/
theorem bestFitMinSlack_eq_none_iff {B w : ℕ} {bins : List (List ℕ)} :
    bestFitMinSlack B w bins = none ↔ ∀ b ∈ bins, B < b.sum + w := by
  induction bins with
  | nil => simp [bestFitMinSlack]
  | cons b bs ih =>
    dsimp [bestFitMinSlack]; split_ifs with hfit
    · cases bestFitMinSlack B w bs <;> simp [Nat.not_lt.mpr hfit]
    · simp [ih, Nat.lt_of_not_ge hfit]
/-- Characterization of `bestFitMinSlack = some m`: `m` is the minimum remaining slack. -/
theorem bestFitMinSlack_eq_some_iff {B w m : ℕ} {bins : List (List ℕ)} :
    bestFitMinSlack B w bins = some m ↔
      (∃ b ∈ bins, b.sum + w ≤ B ∧ B - (b.sum + w) = m) ∧
        (∀ b ∈ bins, b.sum + w ≤ B → m ≤ B - (b.sum + w)) := by
  induction bins generalizing m with
  | nil => simp [bestFitMinSlack]
  | cons b bs ih =>
    dsimp [bestFitMinSlack]; split_ifs with hfit
    · cases hrest : bestFitMinSlack B w bs with
      | none =>
        have hnone := bestFitMinSlack_eq_none_iff.mp hrest
        simp only [Option.some.injEq, List.mem_cons]; refine ⟨?_, ?_⟩
        · rintro rfl; exact ⟨⟨b, Or.inl rfl, hfit, rfl⟩, fun b' hb' hfit' ↦
            hb'.elim (fun h ↦ h ▸ le_rfl) (fun hbs ↦ absurd hfit' (Nat.not_le.mpr (hnone b' hbs)))⟩
        · rintro ⟨⟨b', hb', hfit', rfl⟩, _⟩
          exact hb'.elim (fun h ↦ h ▸ rfl) (fun hbs ↦ absurd hfit' (Nat.not_le.mpr (hnone b' hbs)))
      | some m' =>
        have ih' := (ih (m := m')).mp hrest; simp only [Option.some.injEq, List.mem_cons]
        refine ⟨?_, ?_⟩
        · rintro rfl; refine ⟨(le_total (B - (b.sum + w)) m').elim
            (fun h ↦ by rw [min_eq_left h]; exact ⟨b, Or.inl rfl, hfit, rfl⟩)
            (fun h ↦ by rw [min_eq_right h]; rcases ih'.1 with ⟨b', hbs, hf', rfl⟩
                        exact ⟨b', Or.inr hbs, hf', rfl⟩),
            fun b' hb' ↦ hb'.elim (fun h _ ↦ h ▸ min_le_left _ _)
              (fun hbs hf ↦ (min_le_right _ _).trans (ih'.2 b' hbs hf))⟩
        · rintro ⟨⟨b', hb', hfit', hslack⟩, hmin⟩
          rcases ih'.1 with ⟨b₀, hbs₀, hfit₀, rfl⟩
          exact le_antisymm (hb'.elim (fun h ↦ by rw [← h, ← hslack]; exact min_le_left _ _)
            (fun hbs ↦ (min_le_right _ _).trans (hslack ▸ ih'.2 b' hbs hfit')))
            (le_min (hmin b (Or.inl rfl) hfit) (hmin b₀ (Or.inr hbs₀) hfit₀))
    · simp only [List.mem_cons]; rw [ih]
      refine ⟨fun ⟨⟨b', hbs, h1, h2⟩, hm⟩ ↦ ⟨⟨b', Or.inr hbs, h1, h2⟩, fun b'' hb'' hf'' ↦
          hb''.elim (fun h ↦ absurd (h ▸ hf'') hfit) (fun hbs'' ↦ hm b'' hbs'' hf'')⟩,
        fun ⟨⟨b', hb', h1, h2⟩, hm⟩ ↦ ⟨⟨b', hb'.elim (fun h ↦ absurd (h ▸ h1) hfit) id, h1, h2⟩,
          fun b'' hbs'' ↦ hm b'' (Or.inr hbs'')⟩⟩
private lemma insertFirstSlack_sum_le {B w m : ℕ} (hw : w ≤ B) : ∀ bins : List (List ℕ),
    (∀ b ∈ bins, b.sum ≤ B) → ∀ b ∈ insertFirstSlack B w m bins, b.sum ≤ B := by
  intro bins hbins b hb; induction bins with
  | nil => simp only [insertFirstSlack, List.mem_singleton] at hb; subst hb; simpa using hw
  | cons b₀ bs ih =>
    dsimp [insertFirstSlack] at hb; split_ifs at hb with hfit
    · exact (List.mem_cons.mp hb).elim (fun h ↦ by simpa [h, List.sum_append] using hfit.1)
        (fun hbs ↦ hbins b (List.mem_cons_of_mem b₀ hbs))
    · exact (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hbins b₀ (List.mem_cons_self ..))
        (fun hbs ↦ ih (fun b' hb' ↦ hbins b' (List.mem_cons_of_mem b₀ hb')) hbs)
private lemma insertFirstSlack_flatten_perm {B w m : ℕ} :
    ∀ bins : List (List ℕ), (insertFirstSlack B w m bins).flatten.Perm (w :: bins.flatten) := by
  intro bins; induction bins with
  | nil => simp [insertFirstSlack]
  | cons b₀ bs ih =>
    dsimp [insertFirstSlack]; split_ifs
    · simp only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      exact List.perm_middle
    · simp only [List.flatten_cons]; exact (List.Perm.append_left b₀ ih).trans List.perm_middle
/-- Each Best Fit step preserves bin capacity bounds and keeps a permutation of all items. -/
theorem bestFitNatStep_feasible {B w : ℕ} {bins : List (List ℕ)}
    (hbins : ∀ b ∈ bins, b.sum ≤ B) (hw : w ≤ B) : (∀ b ∈ bestFitNatStep B bins w, b.sum ≤ B) ∧
      (bestFitNatStep B bins w).flatten.Perm (w :: bins.flatten) := by
  dsimp [bestFitNatStep]; cases bestFitMinSlack B w bins with
  | none =>
    refine ⟨fun b hb ↦ (List.mem_append.mp hb).elim (hbins b)
      (fun h ↦ by rw [List.mem_singleton.mp h]; simpa using hw), ?_⟩
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.perm_append_comm.trans (by simp)
  | some m => exact ⟨insertFirstSlack_sum_le hw bins hbins, insertFirstSlack_flatten_perm bins⟩
private lemma bestFitNatRun_aux {B : ℕ} (items : List ℕ) : ∀ bins : List (List ℕ),
    (∀ b ∈ bins, b.sum ≤ B) → (∀ x ∈ items, x ≤ B) →
      (∀ b ∈ items.foldl (bestFitNatStep B) bins, b.sum ≤ B) ∧
        (items.foldl (bestFitNatStep B) bins).flatten.Perm (bins.flatten ++ items) := by
  induction items with
  | nil => intro bins hbins _; simp only [List.foldl_nil, List.append_nil]; exact ⟨hbins, .refl _⟩
  | cons w ws ih =>
    intro bins hbins hitems
    have hstep := bestFitNatStep_feasible hbins (hitems w (List.mem_cons_self ..))
    have ih' := ih (bestFitNatStep B bins w) hstep.1 fun x hx ↦ hitems x (List.mem_cons_of_mem w hx)
    refine ⟨ih'.1, ?_⟩; simp only [List.foldl_cons]
    have hp2 : ((w :: bins.flatten) ++ ws).Perm (bins.flatten ++ w :: ws) := by
      simpa [List.cons_append] using
        (List.perm_middle (l₁ := bins.flatten) (a := w) (l₂ := ws)).symm
    exact ih'.2.trans ((List.Perm.append_right ws hstep.2).trans hp2)
/-- Soundness of `bestFitNatRun`: if every item fits in capacity `B`, every bin produced by Best
Fit respects capacity `B` and the flattened bins form a permutation of the input item sequence. -/
theorem bestFitNatRun_feasible {B : ℕ} {items : List ℕ} (hitems : ∀ x ∈ items, x ≤ B) :
    (∀ b ∈ bestFitNatRun B items, b.sum ≤ B) ∧ (bestFitNatRun B items).flatten.Perm items := by
  simpa [bestFitNatRun] using bestFitNatRun_aux (B := B) items [] (by simp) hitems

/-! #### Table 1 Benchmark Instances (Section 2.2) -/
/-- Item sequence for Table 1 Case 1 (`{5, 4, 4, 3, 2, 2}`, bin capacity `B = 10`). -/
def table1Case1 : List ℕ := [5, 4, 4, 3, 2, 2]
/-- Item sequence for Table 1 Case 2 (`{5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2}`, `B = 10`). -/
def table1Case2 : List ℕ := [5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]
/-- Optimal bin list for Table 1 Case 1 (`[[5, 3, 2], [4, 4, 2]]`). -/
def table1Case1Opt : List (List ℕ) := [[5, 3, 2], [4, 4, 2]]
/-- Optimal bin list for Table 1 Case 2 (`[[5, 3, 2], [4, 3, 3], [4, 3, 3], [2, 2, 2, 2, 2]]`). -/
def table1Case2Opt : List (List ℕ) := [[5, 3, 2], [4, 3, 3], [4, 3, 3], [2, 2, 2, 2, 2]]
/-- Best Fit produces `[[5, 4], [4, 3, 2], [2]]` (3 bins) on Table 1 Case 1. -/
theorem bestFitNatRun_table1Case1 : bestFitNatRun 10 table1Case1 = [[5, 4], [4, 3, 2], [2]] := rfl
/-- Best Fit produces `[[5, 4], [4, 3, 3], [3, 3, 3], [2, 2, 2, 2, 2], [2]]` (5 bins) on Case 2. -/
theorem bestFitNatRun_table1Case2 :
    bestFitNatRun 10 table1Case2 = [[5, 4], [4, 3, 3], [3, 3, 3], [2, 2, 2, 2, 2], [2]] := rfl
/-- Verification that `table1Case1Opt` packs `table1Case1` into 2 bins (`< 3`). -/
theorem table1Case1Opt_feasible : (∀ b ∈ table1Case1Opt, b.sum ≤ 10) ∧
    table1Case1Opt.flatten.Perm table1Case1 ∧ table1Case1Opt.length = 2 ∧
      table1Case1Opt.length < (bestFitNatRun 10 table1Case1).length := by
  refine ⟨by decide, ?_, rfl, by decide⟩; rw [List.perm_iff_count]; intro a
  simp only [table1Case1Opt, table1Case1, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append, List.count_cons]; omega
/-- Verification that `table1Case2Opt` packs `table1Case2` into 4 bins (`< 5`). -/
theorem table1Case2Opt_feasible : (∀ b ∈ table1Case2Opt, b.sum ≤ 10) ∧
    table1Case2Opt.flatten.Perm table1Case2 ∧ table1Case2Opt.length = 4 ∧
      table1Case2Opt.length < (bestFitNatRun 10 table1Case2).length := by
  refine ⟨by decide, ?_, rfl, by decide⟩; rw [List.perm_iff_count]; intro a
  simp only [table1Case2Opt, table1Case2, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append, List.count_cons]; omega
/-- Item-type sizes `{5, 4, 3, 2}` for the Table 1 instances. -/
def table1Sizes : Fin 4 → ℝ := ![5, 4, 3, 2]
/-- Item-type quantities `![1, 2, 1, 2]` for Table 1 Case 1. -/
def table1Case1Qty : Fin 4 → ℕ := ![1, 2, 1, 2]
/-- Item-type quantities `![1, 2, 5, 6]` for Table 1 Case 2. -/
def table1Case2Qty : Fin 4 → ℕ := ![1, 2, 5, 6]
/-- Optimal 2-bin ILP assignment for Table 1 Case 1 (`{5, 3, 2}`, `{4, 4, 2}`). -/
def table1Case1OptAssignment : ILPAssignment (Fin 4) 6 where
  y := fun j ↦ decide (j.1 < 2)
  x := fun t j ↦ match j.1 with | 0 => ![1, 0, 1, 1] t | 1 => ![0, 2, 0, 1] t | _ => 0
/-- Best Fit 3-bin ILP assignment for Table 1 Case 1 (`{5, 4}`, `{4, 3, 2}`, `{2}`). -/
def table1Case1BFAssignment : ILPAssignment (Fin 4) 6 where
  y := fun j ↦ decide (j.1 < 3)
  x := fun t j ↦ match j.1 with
    | 0 => ![1, 1, 0, 0] t | 1 => ![0, 1, 1, 1] t | 2 => ![0, 0, 0, 1] t | _ => 0
/-- Optimal 4-bin ILP assignment for Table 1 Case 2. -/
def table1Case2OptAssignment : ILPAssignment (Fin 4) 14 where
  y := fun j ↦ decide (j.1 < 4)
  x := fun t j ↦ match j.1 with
    | 0 => ![1, 0, 1, 1] t | 1 => ![0, 1, 2, 0] t
    | 2 => ![0, 1, 2, 0] t | 3 => ![0, 0, 0, 5] t | _ => 0
/-- Best Fit 5-bin ILP assignment for Table 1 Case 2. -/
def table1Case2BFAssignment : ILPAssignment (Fin 4) 14 where
  y := fun j ↦ decide (j.1 < 5)
  x := fun t j ↦ match j.1 with
    | 0 => ![1, 1, 0, 0] t | 1 => ![0, 1, 2, 0] t | 2 => ![0, 0, 3, 0] t
    | 3 => ![0, 0, 0, 5] t | 4 => ![0, 0, 0, 1] t | _ => 0

/-- Feasibility and 2-bin count of `table1Case1OptAssignment`. -/
theorem table1Case1OptAssignment_isFeasible :
    table1Case1OptAssignment.IsFeasible 10 table1Sizes table1Case1Qty ∧
      table1Case1OptAssignment.binCount = 2 := ⟨⟨fun t ↦ by fin_cases t <;> decide, fun j ↦ by
  fin_cases j <;> simp [table1Case1OptAssignment, table1Sizes, Fin.sum_univ_four] <;> norm_num⟩,
  by decide⟩
/-- Feasibility and 3-bin count of `table1Case1BFAssignment`. -/
theorem table1Case1BFAssignment_isFeasible :
    table1Case1BFAssignment.IsFeasible 10 table1Sizes table1Case1Qty ∧
      table1Case1BFAssignment.binCount = 3 := ⟨⟨fun t ↦ by fin_cases t <;> decide, fun j ↦ by
  fin_cases j <;> simp [table1Case1BFAssignment, table1Sizes, Fin.sum_univ_four] <;> norm_num⟩,
  by decide⟩
/-- Feasibility and 4-bin count of `table1Case2OptAssignment`. -/
theorem table1Case2OptAssignment_isFeasible :
    table1Case2OptAssignment.IsFeasible 10 table1Sizes table1Case2Qty ∧
      table1Case2OptAssignment.binCount = 4 := ⟨⟨fun t ↦ by fin_cases t <;> decide, fun j ↦ by
  fin_cases j <;> simp [table1Case2OptAssignment, table1Sizes, Fin.sum_univ_four] <;> norm_num⟩,
  by decide⟩
/-- Feasibility and 5-bin count of `table1Case2BFAssignment`. -/
theorem table1Case2BFAssignment_isFeasible :
    table1Case2BFAssignment.IsFeasible 10 table1Sizes table1Case2Qty ∧
      table1Case2BFAssignment.binCount = 5 := ⟨⟨fun t ↦ by fin_cases t <;> decide, fun j ↦ by
  fin_cases j <;> simp [table1Case2BFAssignment, table1Sizes, Fin.sum_univ_four] <;> norm_num⟩,
  by decide⟩
private lemma minBinsILP_table1_lb {q : Fin 4 → ℕ} {U k : ℕ}
    (hsum : ∑ t : Fin 4, table1Sizes t * (q t : ℝ) = 10 * (k : ℝ)) :
    (k : ENat) ≤ minBinsILP 10 table1Sizes q U := by
  rw [le_minBinsILP_iff]; intro a ha; have hvol := a.sum_size_mul_demand_le ha; rw [hsum] at hvol
  exact Nat.cast_le.mpr (Nat.cast_le.mp (by linarith : (k : ℝ) ≤ (a.binCount : ℝ)))
/-- Exact ILP minimum for Table 1 Case 1 equals `2` (strictly below Best Fit's `3`). -/
theorem minBinsILP_table1Case1 : minBinsILP 10 table1Sizes table1Case1Qty 6 = 2 :=
  le_antisymm (by simpa [table1Case1OptAssignment_isFeasible.2] using
      minBinsILP_le_binCount table1Case1OptAssignment_isFeasible.1)
    (minBinsILP_table1_lb (by simp [table1Sizes, table1Case1Qty, Fin.sum_univ_four]; norm_num))
/-- Exact ILP minimum for Table 1 Case 2 equals `4` (strictly below Best Fit's `5`). -/
theorem minBinsILP_table1Case2 : minBinsILP 10 table1Sizes table1Case2Qty 14 = 4 :=
  le_antisymm (by simpa [table1Case2OptAssignment_isFeasible.2] using
      minBinsILP_le_binCount table1Case2OptAssignment_isFeasible.1)
    (minBinsILP_table1_lb (by simp [table1Sizes, table1Case2Qty, Fin.sum_univ_four]; norm_num))
end OnlineBestFit

/-! ### Martello–Toth $L_1$ and $L_2$ Lower Bounds (Section 5.1) -/

section MartelloTothBounds

/-- Martello–Toth $L_1$ continuous relaxation lower bound: ceiling of total volume over `B`. -/
noncomputable def l1Bound {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) : ℕ :=
  Nat.ceil ((∑ t, s t * (q t : ℝ)) / B)
lemma l1Bound_def {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) :
    l1Bound B s q = Nat.ceil ((∑ t, s t * (q t : ℝ)) / B) := rfl
/-- The $L_1$ bound never exceeds the bin count of any feasible ILP assignment when `0 < B`. -/
theorem l1Bound_le_binCount {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    {a : ILPAssignment ι U} (hB : 0 < B) (ha : a.IsFeasible B s q) :
    l1Bound B s q ≤ a.binCount := by
  rw [l1Bound_def, Nat.ceil_le, div_le_iff₀ hB]
  simpa [mul_comm B] using a.sum_size_mul_demand_le ha

/-- Large item types $N_1(\alpha) = \{ t \mid B - \alpha < s_t \}$ in Martello–Toth's $L_2$. -/
noncomputable def mtLarge {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (α : ℝ) : Finset ι :=
  @Finset.filter ι (fun t ↦ B - α < s t) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_mtLarge_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {α : ℝ}
    {t : ι} : t ∈ mtLarge B s α ↔ B - α < s t := by classical simp [mtLarge]
/-- Medium item types $N_2(\alpha) = \{ t \mid B/2 < s_t \le B - \alpha \}$ in $L_2$. -/
noncomputable def mtMedium {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (α : ℝ) : Finset ι :=
  @Finset.filter ι (fun t ↦ B / 2 < s t ∧ s t ≤ B - α) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_mtMedium_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {α : ℝ}
    {t : ι} : t ∈ mtMedium B s α ↔ B / 2 < s t ∧ s t ≤ B - α := by classical simp [mtMedium]
/-- Small item types $N_3(\alpha) = \{ t \mid \alpha \le s_t \le B/2 \}$ in $L_2$. -/
noncomputable def mtSmall {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (α : ℝ) : Finset ι :=
  @Finset.filter ι (fun t ↦ α ≤ s t ∧ s t ≤ B / 2) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_mtSmall_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {α : ℝ}
    {t : ι} : t ∈ mtSmall B s α ↔ α ≤ s t ∧ s t ≤ B / 2 := by classical simp [mtSmall]
/-- Parameterized Martello–Toth $L_2(\alpha)$ lower bound for threshold `α : ℝ`. -/
noncomputable def l2BoundAt {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (q : ι → ℕ)
    (α : ℝ) : ℕ :=
  (∑ t ∈ mtLarge B s α, q t) + (∑ t ∈ mtMedium B s α, q t) +
    Nat.ceil ((max 0 ((∑ t ∈ mtSmall B s α, s t * (q t : ℝ)) -
      (∑ t ∈ mtMedium B s α, (q t : ℝ) * (B - s t)))) / B)
lemma l2BoundAt_def {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (q : ι → ℕ) (α : ℝ) :
    l2BoundAt B s q α = (∑ t ∈ mtLarge B s α, q t) + (∑ t ∈ mtMedium B s α, q t) +
      Nat.ceil ((max 0 ((∑ t ∈ mtSmall B s α, s t * (q t : ℝ)) -
        (∑ t ∈ mtMedium B s α, (q t : ℝ) * (B - s t)))) / B) := rfl

private lemma exists_pos_of_sum_pos {α : Type*} {S : Finset α} {f : α → ℕ}
    (h : 0 < ∑ x ∈ S, f x) : ∃ x ∈ S, 0 < f x := by
  by_contra hnone; push Not at hnone
  have hz := Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hnone x hx); omega

private lemma sum_subset_eq_card_filter {ι : Type*} {U : ℕ}
    {a : ILPAssignment ι U} {q : ι → ℕ} (hdem : ∀ t, ∑ j, a.x t j = q t)
    {J : Finset (Fin U)} {N : Finset ι} (hclosed : ∀ j ∉ J, ∀ t ∈ N, a.x t j = 0)
    (hle1 : ∀ j ∈ J, ∑ t ∈ N, a.x t j ≤ 1) :
    ∑ t ∈ N, q t = (J.filter fun j ↦ ∑ t ∈ N, a.x t j = 1).card := by
  classical
  calc ∑ t ∈ N, q t = ∑ j : Fin U, ∑ t ∈ N, a.x t j :=
        (Finset.sum_congr rfl fun t _ ↦ (hdem t).symm).trans Finset.sum_comm
    _ = ∑ j ∈ J, ∑ t ∈ N, a.x t j := (Finset.sum_subset (Finset.subset_univ J)
        fun j _ hj ↦ Finset.sum_eq_zero fun t ht ↦ hclosed j hj t ht).symm
    _ = ∑ j ∈ J.filter (fun j ↦ ∑ t ∈ N, a.x t j = 1), ∑ t ∈ N, a.x t j :=
        (Finset.sum_subset (Finset.filter_subset _ J) fun j hjJ hj1 ↦ by
          have := hle1 j hjJ; simp only [Finset.mem_filter, hjJ, true_and] at hj1; omega).symm
    _ = (J.filter fun j ↦ ∑ t ∈ N, a.x t j = 1).card := by
        rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2)]; simp
private lemma mt_partition_disjoint {ι : Type*} [DecidableEq ι] {U : ℕ} {J : Finset (Fin U)}
    {N₁ N₂ : Finset ι} {a : ILPAssignment ι U} (hN₁₂ : Disjoint N₁ N₂)
    (hlarge : ∀ j ∈ J, ∑ t ∈ N₁ ∪ N₂, a.x t j ≤ 1) :
    let J₁ := J.filter fun j ↦ ∑ t ∈ N₁, a.x t j = 1
    let J₂ := J.filter fun j ↦ ∑ t ∈ N₂, a.x t j = 1
    let J₃ := J.filter fun j ↦ ∑ t ∈ N₁ ∪ N₂, a.x t j = 0
    Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₂ J₃ ∧ J₁ ∪ J₂ ∪ J₃ = J := by
  intro J₁ J₂ J₃; have hsp := fun j ↦ Finset.sum_union (f := fun t ↦ a.x t j) hN₁₂
  refine ⟨Finset.disjoint_left.mpr fun j h1 h2 ↦ ?_, Finset.disjoint_left.mpr fun j h1 h3 ↦ ?_,
    Finset.disjoint_left.mpr fun j h2 h3 ↦ ?_, ?_⟩
  · have := hlarge j (Finset.mem_filter.mp h1).1; rw [hsp] at this
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  · have := (Finset.mem_filter.mp h1).2; have h3' := (Finset.mem_filter.mp h3).2
    rw [hsp] at h3'; omega
  · have := (Finset.mem_filter.mp h2).2; have h3' := (Finset.mem_filter.mp h3).2
    rw [hsp] at h3'; omega
  · ext j; simp only [Finset.mem_union, Finset.mem_filter, J₁, J₂, J₃]
    refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hjJ ↦ ?_⟩
    have hle := hlarge j hjJ; rw [hsp] at hle
    exact (em (∑ t ∈ N₁, a.x t j = 1)).elim (fun h1 ↦ Or.inl (Or.inl ⟨hjJ, h1⟩)) fun h1 ↦
      (em (∑ t ∈ N₂, a.x t j = 1)).elim (fun h2 ↦ Or.inl (Or.inr ⟨hjJ, h2⟩))
        fun h2 ↦ Or.inr ⟨hjJ, by rw [hsp]; omega⟩
end MartelloTothBounds

section MartelloTothBoundsFintype
variable {ι : Type*} [Fintype ι]

private lemma mt_used_large_medium_le_one [DecidableEq ι] {B α : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    {U : ℕ} {a : ILPAssignment ι U} (hB : 0 < B) (hs : ∀ t, 0 ≤ s t) (hαB : α ≤ B / 2)
    (ha : a.IsFeasible B s q) {j : Fin U} (hj : a.y j = true) :
    ∑ t ∈ mtLarge B s α ∪ mtMedium B s α, a.x t j ≤ 1 := by
  let M := mtLarge B s α ∪ mtMedium B s α; change ∑ t ∈ M, a.x t j ≤ 1
  by_contra hgt; have h2 : 2 ≤ ∑ t ∈ M, a.x t j := by omega
  obtain ⟨t₀, ht₀, hxt₀⟩ := exists_pos_of_sum_pos (by omega : 0 < ∑ t ∈ M, a.x t j)
  have hgt_st : ∀ t ∈ M, B / 2 < s t := fun t ht ↦ (Finset.mem_union.mp ht).elim
    (fun h1 ↦ by rw [mem_mtLarge_iff] at h1; linarith) fun h2' ↦ (mem_mtMedium_iff.mp h2').1
  have hstrict : (B / 2) * ∑ t ∈ M, (a.x t j : ℝ) < ∑ t ∈ M, s t * (a.x t j : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_lt_sum (fun t ht ↦ mul_le_mul_of_nonneg_right
      (hgt_st t ht).le (Nat.cast_nonneg _)) ⟨t₀, ht₀,
      mul_lt_mul_of_pos_right (hgt_st t₀ ht₀) (Nat.cast_pos.mpr hxt₀)⟩
  have hsum2 : B ≤ (B / 2) * ∑ t ∈ M, (a.x t j : ℝ) := by
    have : (2 : ℝ) ≤ ∑ t ∈ M, (a.x t j : ℝ) := by
      simpa [Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr h2)
    nlinarith
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
    (fun t _ _ ↦ mul_nonneg (hs t) (Nat.cast_nonneg (a.x t j)))
  have ha2 := ha.2 j; simp only [hj, ↓reduceIte] at ha2; linarith
private lemma mt_disjoint_sets (B : ℝ) (s : ι → ℝ) (α : ℝ) (hαB : α ≤ B / 2) :
    Disjoint (mtLarge B s α) (mtMedium B s α) ∧ Disjoint (mtLarge B s α) (mtSmall B s α) ∧
      Disjoint (mtMedium B s α) (mtSmall B s α) :=
  ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      linarith [mem_mtLarge_iff.mp h1, (mem_mtMedium_iff.mp h2).2],
   Finset.disjoint_left.mpr fun _ h1 h3 ↦ by
      linarith [mem_mtLarge_iff.mp h1, (mem_mtSmall_iff.mp h3).2],
   Finset.disjoint_left.mpr fun _ h2 h3 ↦ by
      linarith [(mem_mtMedium_iff.mp h2).1, (mem_mtSmall_iff.mp h3).2]⟩
private lemma mt_j1_small_zero {B α : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    {a : ILPAssignment ι U} (hs : ∀ t, 0 ≤ s t) (ha : a.IsFeasible B s q)
    (hN₁₃ : Disjoint (mtLarge B s α) (mtSmall B s α)) {j : Fin U} (hy : a.y j = true)
    (h1 : ∑ t ∈ mtLarge B s α, a.x t j = 1) {t : ι} (ht : t ∈ mtSmall B s α) : a.x t j = 0 := by
  classical
  obtain ⟨t₁, ht₁, hxt₁⟩ := exists_pos_of_sum_pos (by omega : 0 < ∑ t₁ ∈ mtLarge B s α, a.x t₁ j)
  have hne : t₁ ≠ t := fun h ↦ Finset.disjoint_left.mp hN₁₃ ht₁ (h ▸ ht)
  by_contra hxt; have hcap := ha.2 j; simp only [hy, ↓reduceIte] at hcap
  have hpair : s t₁ * (a.x t₁ j : ℝ) + s t * (a.x t j : ℝ) ≤ ∑ t', s t' * (a.x t' j : ℝ) :=
    (Finset.sum_pair hne (f := fun u ↦ s u * (a.x u j : ℝ))).symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun t' _ _ ↦ mul_nonneg (hs t') (Nat.cast_nonneg (a.x t' j))
  linarith [mem_mtLarge_iff.mp ht₁, (mem_mtSmall_iff.mp ht).1,
    le_mul_of_one_le_right (hs t₁) (Nat.one_le_cast.mpr hxt₁),
    le_mul_of_one_le_right (hs t) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hxt))]
private lemma mt_j2_small_bound {B α : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ}
    {a : ILPAssignment ι U} (hs : ∀ t, 0 ≤ s t) (ha : a.IsFeasible B s q)
    (hN₂₃ : Disjoint (mtMedium B s α) (mtSmall B s α)) {j : Fin U} (hy : a.y j = true)
    (h2 : ∑ t ∈ mtMedium B s α, a.x t j = 1) : ∑ t ∈ mtSmall B s α, s t * (a.x t j : ℝ) ≤
      ∑ t ∈ mtMedium B s α, (B - s t) * (a.x t j : ℝ) := by
  classical
  obtain ⟨t₂, ht₂, _⟩ := exists_pos_of_sum_pos (by omega : 0 < ∑ t₂ ∈ mtMedium B s α, a.x t₂ j)
  have hxt₂_eq : a.x t₂ j = 1 := by
    have := Finset.single_le_sum (f := fun t ↦ a.x t j) (fun _ _ ↦ Nat.zero_le _) ht₂; omega
  have hother2 : ∀ t' ∈ mtMedium B s α, t' ≠ t₂ → a.x t' j = 0 := fun t' ht' hne ↦ by
    have := (Finset.sum_pair hne (f := fun u ↦ a.x u j)).symm ▸ Finset.sum_le_sum_of_subset
      (Finset.insert_subset_iff.mpr ⟨ht', Finset.singleton_subset_iff.mpr ht₂⟩); omega
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (mtSmall B s α ∪ {t₂}))
    (fun t' _ _ ↦ mul_nonneg (hs t') (Nat.cast_nonneg (a.x t' j)))
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr
    (fun ht₂₃ ↦ Finset.disjoint_left.mp hN₂₃ ht₂ ht₂₃)), Finset.sum_singleton, hxt₂_eq,
    Nat.cast_one, mul_one] at hsub
  have hcap := ha.2 j; simp only [hy, ↓reduceIte] at hcap
  have hrhs : ∑ t ∈ mtMedium B s α, (B - s t) * (a.x t j : ℝ) = B - s t₂ :=
    (Finset.sum_eq_single t₂ (fun t' ht' hne ↦ by simp [hother2 t' ht' hne])
      (fun hnot ↦ absurd ht₂ hnot)).trans (by simp [hxt₂_eq])
  linarith
/-- Soundness of the Martello–Toth $L_2(\alpha)$ lower bound: for `0 < B`, `0 ≤ s t ≤ B`, and
`α ≤ B / 2`, `l2BoundAt B s q α ≤ a.binCount` for every feasible ILP assignment `a`. -/
theorem l2BoundAt_le_binCount {B : ℝ} {s : ι → ℝ} {q : ι → ℕ} {U : ℕ} {α : ℝ}
    {a : ILPAssignment ι U} (hB : 0 < B) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ B)
    (hαB : α ≤ B / 2) (ha : a.IsFeasible B s q) : l2BoundAt B s q α ≤ a.binCount := by
  classical
  let N₁ := mtLarge B s α; let N₂ := mtMedium B s α; let N₃ := mtSmall B s α
  obtain ⟨hN₁₂, hN₁₃, hN₂₃⟩ := mt_disjoint_sets B s α hαB
  let J : Finset (Fin U) := Finset.univ.filter fun j ↦ a.y j = true
  have hnotJ : ∀ {j}, j ∉ J → a.y j = false :=
    fun {j} hj ↦ Bool.eq_false_iff.mpr fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hclosed_x_zero : ∀ j ∉ J, ∀ t ∈ N₁ ∪ N₂, a.x t j = 0 := fun j hj t ht ↦ by
    have hst : B / 2 < s t := (Finset.mem_union.mp ht).elim
      (fun h1 ↦ by rw [mem_mtLarge_iff] at h1; linarith) fun h2 ↦ (mem_mtMedium_iff.mp h2).1
    exact ilp_closed_x_zero (fun t' ↦ (hs t').1) ha (hnotJ hj) (by linarith)
  have hlarge_le_one : ∀ j ∈ J, ∑ t ∈ N₁ ∪ N₂, a.x t j ≤ 1 := fun j hj ↦
    mt_used_large_medium_le_one hB (fun t ↦ (hs t).1) hαB ha (Finset.mem_filter.mp hj).2
  obtain ⟨hJ₁₂, hJ₁₃, hJ₂₃, hJ_union⟩ := mt_partition_disjoint hN₁₂ hlarge_le_one
  let J₁ := J.filter fun j ↦ ∑ t ∈ N₁, a.x t j = 1
  let J₂ := J.filter fun j ↦ ∑ t ∈ N₂, a.x t j = 1
  let J₃ := J.filter fun j ↦ ∑ t ∈ N₁ ∪ N₂, a.x t j = 0
  have hJ₁₂₃ : Disjoint (J₁ ∪ J₂) J₃ := Finset.disjoint_union_left.mpr ⟨hJ₁₃, hJ₂₃⟩
  have hJ_cards : J₁.card + J₂.card + J₃.card = a.binCount := by
    rw [a.binCount_eq_card_filter]; change J₁.card + J₂.card + J₃.card = J.card
    rw [← hJ_union, Finset.card_union_of_disjoint hJ₁₂₃, Finset.card_union_of_disjoint hJ₁₂]
  have hq₁ : ∑ t ∈ N₁, q t = J₁.card := sum_subset_eq_card_filter ha.1
    (fun j hj t ht ↦ hclosed_x_zero j hj t (Finset.mem_union_left N₂ ht)) fun j hj ↦ by
      have hle := hlarge_le_one j hj; rw [Finset.sum_union hN₁₂] at hle; dsimp only [N₁]; omega
  have hq₂ : ∑ t ∈ N₂, q t = J₂.card := sum_subset_eq_card_filter ha.1
    (fun j hj t ht ↦ hclosed_x_zero j hj t (Finset.mem_union_right N₁ ht)) fun j hj ↦ by
      have hle := hlarge_le_one j hj; rw [Finset.sum_union hN₁₂] at hle; dsimp only [N₂]; omega
  have hN₃_vol : ∑ t ∈ N₃, s t * (q t : ℝ) = ∑ j ∈ J₁ ∪ J₂ ∪ J₃, ∑ t ∈ N₃, s t * (a.x t j : ℝ) :=
    (Finset.sum_congr rfl fun t _ ↦ by rw [← ha.1 t, Nat.cast_sum, Finset.mul_sum]).trans
      (Finset.sum_comm.trans (by
        rw [hJ_union, ← Finset.sum_subset (Finset.subset_univ J)]
        exact fun j _ hj ↦ Finset.sum_eq_zero fun t _ ↦
          ilp_closed_mul_zero (fun t' ↦ (hs t').1) ha (hnotJ hj) t))
  have hJ₂_bound : ∑ j ∈ J₂, ∑ t ∈ N₃, s t * (a.x t j : ℝ) ≤ ∑ t ∈ N₂, (q t : ℝ) * (B - s t) :=
    (Finset.sum_le_sum fun j hj ↦ mt_j2_small_bound (fun t ↦ (hs t).1) ha hN₂₃
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hj).2).trans
      (Finset.sum_comm.trans_le ((Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ J₂) fun j _ _ ↦ mul_nonneg (sub_nonneg.mpr (hs t).2)
          (Nat.cast_nonneg (a.x t j))).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
        rw [← Finset.mul_sum, ← Nat.cast_sum, ha.1 t, mul_comm])))
  have hJ₃_bound : ∑ j ∈ J₃, ∑ t ∈ N₃, s t * (a.x t j : ℝ) ≤ B * (J₃.card : ℝ) :=
    (Finset.sum_le_sum fun j hj ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N₃)
      fun t' _ _ ↦ mul_nonneg (hs t').1 (Nat.cast_nonneg (a.x t' j))).trans (by
        have hcap := ha.2 j
        simpa [(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2] using hcap)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hJ₁_zero : ∑ j ∈ J₁, ∑ t ∈ N₃, s t * (a.x t j : ℝ) = 0 := Finset.sum_eq_zero fun j hj ↦
    Finset.sum_eq_zero fun t ht ↦ by rw [mt_j1_small_zero (fun t' ↦ (hs t').1) ha hN₁₃
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hj).2 ht]; simp
  have hN₃_le : ∑ t ∈ N₃, s t * (q t : ℝ) ≤ (∑ t ∈ N₂, (q t : ℝ) * (B - s t)) + B * (J₃.card : ℝ) :=
    by rw [hN₃_vol, Finset.sum_union hJ₁₂₃, Finset.sum_union hJ₁₂, hJ₁_zero, zero_add]
       exact add_le_add hJ₂_bound hJ₃_bound
  have hceil_le : Nat.ceil ((max 0
      ((∑ t ∈ N₃, s t * (q t : ℝ)) - (∑ t ∈ N₂, (q t : ℝ) * (B - s t)))) / B) ≤ J₃.card := by
    rw [Nat.ceil_le, div_le_iff₀ hB]
    exact max_le (mul_nonneg (Nat.cast_nonneg _) hB.le) (by linarith)
  rw [l2BoundAt_def]; dsimp only [N₁, N₂, N₃] at hq₁ hq₂ hceil_le; omega
/-- At `α = 0`, the Martello–Toth $L_2(0)$ bound is at least the continuous $L_1$ relaxation bound
when capacity is positive and item sizes satisfy `0 ≤ s t ≤ B`. -/
theorem l1Bound_le_l2BoundAt_zero {B : ℝ} {s : ι → ℝ} {q : ι → ℕ}
    (hB : 0 < B) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ B) : l1Bound B s q ≤ l2BoundAt B s q 0 := by
  classical
  let N₂ := mtMedium B s 0; let N₃ := mtSmall B s 0
  have hN₂₃ : Disjoint N₂ N₃ := Finset.disjoint_left.mpr
    fun _ h2 h3 ↦ by linarith [(mem_mtMedium_iff.mp h2).1, (mem_mtSmall_iff.mp h3).2]
  have hcov : N₂ ∪ N₃ = Finset.univ := by
    ext t; simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_mtMedium_iff,
      mem_mtSmall_iff, sub_zero, N₂, N₃]
    exact (lt_or_ge (B / 2) (s t)).elim (fun h ↦ Or.inl ⟨h, (hs t).2⟩) fun h ↦ Or.inr ⟨(hs t).1, h⟩
  have hN₁_empty : mtLarge B s 0 = ∅ := by
    ext t; simp only [mem_mtLarge_iff, sub_zero, Finset.notMem_empty, iff_false, not_lt]
    exact (hs t).2
  have hvol : ∑ t, s t * (q t : ℝ) = B * (∑ t ∈ N₂, q t : ℕ) +
      ((∑ t ∈ N₃, s t * (q t : ℝ)) - ∑ t ∈ N₂, (q t : ℝ) * (B - s t)) := by
    rw [← hcov, Finset.sum_union hN₂₃, Finset.sum_congr rfl (fun t (_ : t ∈ N₂) ↦
      show s t * (q t : ℝ) = B * (q t : ℝ) - (q t : ℝ) * (B - s t) by ring),
      Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]; linarith
  set S₂ := ∑ t ∈ N₂, q t
  set R := (∑ t ∈ N₃, s t * (q t : ℝ)) - ∑ t ∈ N₂, (q t : ℝ) * (B - s t)
  have hdiv_le : (∑ t, s t * (q t : ℝ)) / B ≤ ((S₂ + Nat.ceil (max 0 R / B) : ℕ) : ℝ) := by
    rw [hvol, add_div, mul_div_cancel_left₀ _ hB.ne', Nat.cast_add]
    exact add_le_add le_rfl (((div_le_div_iff_of_pos_right hB).mpr
      (le_max_right 0 R)).trans (Nat.le_ceil _))
  rw [l1Bound_def, l2BoundAt_def, hN₁_empty, Finset.sum_empty, zero_add]
  exact Nat.ceil_le.mpr hdiv_le
private lemma table1Sizes_bounds : ∀ t : Fin 4, 0 ≤ table1Sizes t ∧ table1Sizes t ≤ 10 := by
  intro t; fin_cases t <;> simp [table1Sizes] <;> norm_num
private lemma l1_and_l2_table1_eq {q : Fin 4 → ℕ} {U k : ℕ} {a : ILPAssignment (Fin 4) U}
    (ha : a.IsFeasible 10 table1Sizes q ∧ a.binCount = k)
    (hsum : ∑ t : Fin 4, table1Sizes t * (q t : ℝ) = 10 * (k : ℝ)) :
    l1Bound 10 table1Sizes q = k ∧ l2BoundAt 10 table1Sizes q 0 = k := by
  have h1 : l1Bound 10 table1Sizes q = k := by
    rw [l1Bound_def, hsum, mul_div_cancel_left₀ _ (by norm_num), Nat.ceil_natCast]
  exact ⟨h1, le_antisymm (ha.2 ▸ l2BoundAt_le_binCount (by norm_num) table1Sizes_bounds
    (by norm_num) ha.1) (h1 ▸ l1Bound_le_l2BoundAt_zero (by norm_num) table1Sizes_bounds)⟩
/-- On Table 1 Case 1, both $L_1$ and $L_2(0)$ equal the optimal bin count `2`. -/
theorem l1_and_l2_table1Case1 :
    l1Bound 10 table1Sizes table1Case1Qty = 2 ∧ l2BoundAt 10 table1Sizes table1Case1Qty 0 = 2 :=
  l1_and_l2_table1_eq table1Case1OptAssignment_isFeasible
    (by simp [table1Sizes, table1Case1Qty, Fin.sum_univ_four]; norm_num)
/-- On Table 1 Case 2, both $L_1$ and $L_2(0)$ equal the optimal bin count `4`. -/
theorem l1_and_l2_table1Case2 :
    l1Bound 10 table1Sizes table1Case2Qty = 4 ∧ l2BoundAt 10 table1Sizes table1Case2Qty 0 = 4 :=
  l1_and_l2_table1_eq table1Case2OptAssignment_isFeasible
    (by simp [table1Sizes, table1Case2Qty, Fin.sum_univ_four]; norm_num)
end MartelloTothBoundsFintype

end Papers.«arxiv_2409_04456»
