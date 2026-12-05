module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Nicole Funk, Jan
   Höckendorff, Christian Sohler, Vera Weil, "A Subquadratic Time Approximation Algorithm for
   Individually Fair k-Center", arXiv:2412.04943, https://arxiv.org/abs/2412.04943. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Cslib.Algorithms.Lean.Sort.Merge
import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Select.Cost
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Foundations.Data.List.OrderStatistic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries and Query Model for Individually Fair `k`-Center

This module formalizes the problem definitions from Section 3 (Preliminaries) of
Ebbens, Funk, Höckendorff, Sohler, and Weil (`arXiv:2412.04943`, `main.tex:128-179`),
reusing the canonical `k`-center definitions from `CslibFrontier.Algorithms.Lean.KCenter.Basic`,
order statistics from `TauCeti.Data.Fin.Tuple.OrderStatistic`, and comparison/selection query
programs from `Cslib.Algorithms.Lean.Query.FreeM` and `CslibFrontier.Algorithms.Lean.Query`.

## Main definitions

* `Papers.arxiv_2412_04943.centerDist`, `clusteringCost`, `optKCenterCost`: distance to a center
  set, `k`-center cost, and optimal unconstrained `k`-center cost (`main.tex:131-137`).
* `Papers.arxiv_2412_04943.closedBallFinset`, `fairRadius`: closed metric ball `B(p, r)` and
  `k`-fairness radius `r_k(p)` (`main.tex:142-147`).
* `Papers.arxiv_2412_04943.IsIndividuallyFair`, `IsFeasible`: `(\alpha, k)`-fairness and
  feasibility (`main.tex:149-154`).
* `Papers.arxiv_2412_04943.fairOptCost`: optimal cost of the `\alpha`-fair `k`-center problem
  (`main.tex:158-165`).
* `Papers.arxiv_2412_04943.IsBicriteriaApprox`: bicriteria approximation for `\alpha`-fair
  `k`-center (`main.tex:168-176`).
* `Papers.arxiv_2412_04943.MetricOp`, `metricOracle`, `liftLE`, `sortByKeyProg`,
  `computeFairRadiusProg`, `medianSearchProg`: structural real-RAM / distance-oracle query model
  in `Cslib.FreeM` charging distance queries, real comparisons, and elementary steps.

## Main results

* `fairRadius_eq_orderStatistic`: `r_k(p)` equals the `(\lceil n/k \rceil - 1)`-th order statistic
  of `{dist p q | q \in P}`.
* `fairRadius_le_dist_add`: Claim `claim: fair radii def.` (`main.tex:496-498`),
  `r_k(p) \le d(p, q) + r_k(q)`.
* `card_closedBallFinset_fairRadius_eq`: under injective distances from `p`,
  `|B(p, r_m(p))| = \lceil n/m \rceil`.
* `eval_medianSearchProg_spec` and `countQueries_medianSearchProg_le`: median-partition binary
  search without prior sorting (`main.tex:290-293, 582`) succeeds for any suffix-valid predicate in
  `O(m + C \log m)` operations.
-/

public section

namespace Papers.arxiv_2412_04943

open Cslib (FreeM)
open Cslib.Query (LEQuery)

section MetricPreliminaries

variable {P : Type*} [MetricSpace P]

/-- The distance `d(p, C) = \min_{c \in C} d(p, c)` from `p` to a finite set of centers `C`,
with `d(p, \emptyset) = \top` (`main.tex:131`). Directly wraps
`Cslib.Algorithms.Lean.KCenter.centerDist`. -/
noncomputable abbrev centerDist (C : Finset P) (p : P) : WithTop ℝ :=
  Cslib.Algorithms.Lean.KCenter.centerDist (dist : P → P → ℝ) C p

/-- Infimum characterization of `centerDist`. -/
theorem centerDist_eq_inf (C : Finset P) (p : P) :
    centerDist C p = C.inf fun c => (dist p c : WithTop ℝ) := by
  rfl

/-- Lower-bound characterization of `centerDist`. -/
theorem le_centerDist_iff {C : Finset P} {p : P} {r : WithTop ℝ} :
    r ≤ centerDist C p ↔ ∀ c ∈ C, r ≤ (dist p c : WithTop ℝ) := by
  rw [centerDist_eq_inf, Finset.le_inf_iff]

/-- Strict lower-bound characterization of `centerDist` against a finite real radius. -/
theorem coe_lt_centerDist_iff {C : Finset P} {p : P} {r : ℝ} :
    (r : WithTop ℝ) < centerDist C p ↔ ∀ c ∈ C, r < dist p c := by
  rw [centerDist_eq_inf, Finset.lt_inf_iff (WithTop.coe_lt_top r)]
  simp only [WithTop.coe_lt_coe]

/-- The `k`-center clustering cost `\mathrm{cost}(P, C) = \max_{p \in P} d(p, C)` of a center
set `C \subseteq P` on a finite nonempty metric space (`main.tex:132-133`). Directly wraps
`Cslib.Algorithms.Lean.KCenter.radius`. -/
noncomputable abbrev clusteringCost [Fintype P] [Nonempty P] (C : Finset P) : WithTop ℝ :=
  Cslib.Algorithms.Lean.KCenter.radius (dist : P → P → ℝ) C

end MetricPreliminaries

/-- Optimal cost of the unconstrained discrete metric `k`-center problem (`main.tex:135-137`).
Directly wraps `Cslib.Algorithms.Lean.KCenter.optRadius`. -/
noncomputable abbrev optKCenterCost (P : Type*) [MetricSpace P] [Fintype P] [Nonempty P] (k : ℕ) :
    WithTop ℝ :=
  Cslib.Algorithms.Lean.KCenter.optRadius (dist : P → P → ℝ) k

section MetricPreliminaries

variable {P : Type*} [MetricSpace P]

/-- The closed metric ball `B(p, r) = \{q \in P \mid d(p, q) \le r\}` as a `Finset P`
(`main.tex:143`). -/
noncomputable def closedBallFinset [Fintype P] (p : P) (r : ℝ) : Finset P := by
  classical
  exact Finset.univ.filter fun q => dist p q ≤ r

/-- Membership in `closedBallFinset p r`. -/
@[simp] theorem mem_closedBallFinset [Fintype P] {p q : P} {r : ℝ} :
    q ∈ closedBallFinset p r ↔ dist p q ≤ r := by
  classical
  simp [closedBallFinset]

/-- Monotonicity of `closedBallFinset p r` in the radius `r`. -/
theorem closedBallFinset_subset_of_le [Fintype P] {p : P} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedBallFinset p r₁ ⊆ closedBallFinset p r₂ := fun _ hq =>
  mem_closedBallFinset.2 ((mem_closedBallFinset.1 hq).trans h)

/-- Monotonicity of `|B(p, r)|` in `r`. -/
theorem card_closedBallFinset_mono [Fintype P] {p : P} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    (closedBallFinset p r₁).card ≤ (closedBallFinset p r₂).card :=
  Finset.card_le_card (closedBallFinset_subset_of_le h)

/-- The `k`-fairness radius `r_k(p) = \inf \{r \ge 0 \mid |B(p, r)| \ge n / k\}`
(Definition at `main.tex:142-147`). -/
noncomputable def fairRadius [Fintype P] (k : ℕ) (p : P) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ (Fintype.card P : ℝ) / (k : ℝ) ≤ ((closedBallFinset p r).card : ℝ)}

/-- Target neighborhood size `\lceil n / k \rceil` for the `k`-fairness radius. -/
noncomputable def fairRank (n k : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / (k : ℝ))

/-- When `0 < k` and `0 < n`, `1 \le \lceil n / k \rceil \le n`. -/
theorem fairRank_bounds {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    1 ≤ fairRank n k ∧ fairRank n k ≤ n := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 <| by
      intro h0
      have hceil : (n : ℝ) / (k : ℝ) ≤ (fairRank n k : ℝ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at hceil
      linarith [div_pos hn0 hk0]
  · refine Nat.ceil_le.2 ?_
    exact div_le_self hn0.le (by exact_mod_cast hk)

/-- Strict upper bound `\lceil n / k \rceil < n / k + 1` for `fairRank`. -/
theorem fairRank_lt_div_add_one (n k : ℕ) :
    (fairRank n k : ℝ) < (n : ℝ) / (k : ℝ) + 1 :=
  Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k))

/-- The set of feasible radii `{r \ge 0 | |B(p, r)| \ge n / k}` is bounded below by `0`. -/
theorem fairRadiusSet_bddBelow [Fintype P] (k : ℕ) (p : P) :
    BddBelow {r : ℝ | 0 ≤ r ∧
      (Fintype.card P : ℝ) / (k : ℝ) ≤ ((closedBallFinset p r).card : ℝ)} :=
  ⟨0, fun _ hr => hr.1⟩

/-- The `k`-fairness radius is always nonnegative. -/
theorem fairRadius_nonneg [Fintype P] (k : ℕ) (p : P) : 0 ≤ fairRadius k p :=
  Real.sInf_nonneg fun _ hr => hr.1

/-- Equivalence between `|B(p, r)| \ge n / k` in `ℝ` and `|B(p, r)| \ge \lceil n / k \rceil`
in `ℕ`. -/
theorem card_closedBallFinset_ge_div_iff [Fintype P] (k : ℕ) (p : P) (r : ℝ) :
    (Fintype.card P : ℝ) / (k : ℝ) ≤ ((closedBallFinset p r).card : ℝ) ↔
      fairRank (Fintype.card P) k ≤ (closedBallFinset p r).card := by
  simp [fairRank, Nat.ceil_le]

/-- For any enumeration `e : Fin n \simeq P`, `fairRadius k p` equals the
`(\lceil n/k \rceil - 1)`-th order statistic of the distances `fun j => dist p (e j)`. -/
theorem fairRadius_eq_orderStatistic [Fintype P] [Nonempty P] {k : ℕ} (hk : 0 < k)
    (e : Fin (Fintype.card P) ≃ P) (p : P) :
    fairRadius k p =
      TauCeti.orderStatistic
        ⟨fairRank (Fintype.card P) k - 1, by
          have hb := fairRank_bounds (Fintype.card_pos (α := P)) hk
          omega⟩
        (fun j => dist p (e j)) := by
  classical
  have hbounds := fairRank_bounds (Fintype.card_pos (α := P)) hk
  set m : ℕ := fairRank (Fintype.card P) k
  set idx : Fin (Fintype.card P) := ⟨m - 1, by omega⟩
  set x : Fin (Fintype.card P) → ℝ := fun j => dist p (e j)
  set r₀ : ℝ := TauCeti.orderStatistic idx x
  have hcount : ∀ r : ℝ, (closedBallFinset p r).card =
      (Finset.univ.filter fun j : Fin (Fintype.card P) => x j ≤ r).card := by
    intro r
    refine Finset.card_bij (fun q _ => e.symm q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, Equiv.apply_symm_apply]
      exact mem_closedBallFinset.1 hq
    · intro q₁ _ q₂ _ h
      exact e.symm.injective h
    · intro j hj
      refine ⟨e j, ?_, e.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x] at hj
      exact mem_closedBallFinset.2 hj
  have hiff : ∀ r : ℝ, r₀ ≤ r ↔ m ≤ (closedBallFinset p r).card := by
    intro r
    rw [hcount r]
    change TauCeti.orderStatistic idx x ≤ r ↔
      m ≤ (Finset.univ.filter fun j : Fin (Fintype.card P) => x j ≤ r).card
    rw [TauCeti.orderStatistic_le_iff]
    simp only [idx]
    omega
  have hr₀_nonneg : 0 ≤ r₀ := by
    rw [show r₀ = TauCeti.orderStatistic idx x from rfl, TauCeti.orderStatistic_def]
    exact dist_nonneg
  have hmem : r₀ ∈ {r : ℝ | 0 ≤ r ∧
      (Fintype.card P : ℝ) / (k : ℝ) ≤ ((closedBallFinset p r).card : ℝ)} := by
    refine ⟨hr₀_nonneg, ?_⟩
    rw [card_closedBallFinset_ge_div_iff]
    exact (hiff r₀).1 le_rfl
  refine le_antisymm ?_ ?_
  · exact csInf_le (fairRadiusSet_bddBelow k p) hmem
  · refine le_csInf ⟨r₀, hmem⟩ ?_
    intro r hr
    rw [hiff r]
    exact (card_closedBallFinset_ge_div_iff k p r).1 hr.2

/-- For `0 < k` and nonempty `P`, `fairRadius k p \le r` if and only if
`|B(p, r)| \ge \lceil n / k \rceil` (equivalently `|B(p, r)| \ge n / k`). -/
theorem fairRadius_le_iff [Fintype P] [Nonempty P] {k : ℕ} (hk : 0 < k) (p : P) (r : ℝ) :
    fairRadius k p ≤ r ↔ fairRank (Fintype.card P) k ≤ (closedBallFinset p r).card := by
  classical
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  rw [fairRadius_eq_orderStatistic hk e p, TauCeti.orderStatistic_le_iff]
  have hbounds := fairRank_bounds (Fintype.card_pos (α := P)) hk
  have hcard : (Finset.univ.filter fun j : Fin (Fintype.card P) => dist p (e j) ≤ r).card =
      (closedBallFinset p r).card := by
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact mem_closedBallFinset.2 hj
    · intro j₁ _ j₂ _ h
      exact e.injective h
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact mem_closedBallFinset.1 hq
  change fairRank (Fintype.card P) k - 1 <
      (Finset.univ.filter fun j : Fin (Fintype.card P) => dist p (e j) ≤ r).card ↔ _
  rw [hcard]
  omega

/-- For `0 < k`, the closed ball `B(p, r_k(p))` contains at least `\lceil n / k \rceil` points. -/
theorem fairRank_le_card_closedBallFinset_fairRadius [Fintype P] [Nonempty P] {k : ℕ} (hk : 0 < k)
    (p : P) : fairRank (Fintype.card P) k ≤ (closedBallFinset p (fairRadius k p)).card :=
  (fairRadius_le_iff hk p (fairRadius k p)).1 le_rfl

/-- For `0 < k`, `|B(p, r_k(p))| \ge n / k` as real numbers. -/
theorem div_le_card_closedBallFinset_fairRadius [Fintype P] [Nonempty P] {k : ℕ} (hk : 0 < k)
    (p : P) : (Fintype.card P : ℝ) / (k : ℝ) ≤ ((closedBallFinset p (fairRadius k p)).card : ℝ) :=
  (card_closedBallFinset_ge_div_iff k p (fairRadius k p)).2
    (fairRank_le_card_closedBallFinset_fairRadius hk p)

/-- The `k`-fairness radius is achieved as `dist p q` for some `q \in P`. -/
theorem exists_dist_eq_fairRadius [Fintype P] [Nonempty P] {k : ℕ} (hk : 0 < k) (p : P) :
    ∃ q : P, dist p q = fairRadius k p := by
  classical
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  rw [fairRadius_eq_orderStatistic hk e p, TauCeti.orderStatistic_def]
  exact ⟨_, rfl⟩

/-- **Claim `claim: fair radii def.`** (`main.tex:496-498`): for all `p, q \in P`,
`r_k(p) \le d(p, q) + r_k(q)`. -/
theorem fairRadius_le_dist_add [Fintype P] [Nonempty P] {k : ℕ} (hk : 0 < k) (p q : P) :
    fairRadius k p ≤ dist p q + fairRadius k q := by
  rw [fairRadius_le_iff hk p (dist p q + fairRadius k q)]
  refine (fairRank_le_card_closedBallFinset_fairRadius hk q).trans ?_
  refine Finset.card_le_card fun x hx => ?_
  rw [mem_closedBallFinset] at hx ⊢
  linarith [dist_triangle p q x]

/-- Under injective distances from `p`, the closed ball `B(p, r_m(p))` has cardinality
exactly `\lceil n / m \rceil` (`main.tex:413`). -/
theorem card_closedBallFinset_fairRadius_eq [Fintype P] [Nonempty P] {m : ℕ} (hm : 0 < m)
    {p : P} (hinj : Function.Injective (dist p)) :
    (closedBallFinset p (fairRadius m p)).card = fairRank (Fintype.card P) m := by
  classical
  have hge := fairRank_le_card_closedBallFinset_fairRadius hm p
  refine le_antisymm ?_ hge
  set r := fairRadius m p
  have hbounds := fairRank_bounds (Fintype.card_pos (α := P)) hm
  have hlt_card : (Finset.univ.filter fun x : P => dist p x < r).card ≤
      fairRank (Fintype.card P) m - 1 := by
    by_contra hgt
    push Not at hgt
    have hne : (Finset.univ.filter fun x : P => dist p x < r).Nonempty :=
      Finset.card_pos.1 (by omega)
    set s := Finset.univ.filter fun x : P => dist p x < r
    set r' := s.sup' hne (dist p)
    have hr'_lt : r' < r := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      exact (Finset.mem_filter.1 hx).2
    have hsub : s ⊆ closedBallFinset p r' := fun x hx =>
      mem_closedBallFinset.2 (Finset.le_sup' (dist p) hx)
    have hle_r' : fairRadius m p ≤ r' := by
      rw [fairRadius_le_iff hm p r']
      exact (by omega : fairRank (Fintype.card P) m ≤ s.card).trans (Finset.card_le_card hsub)
    linarith
  have heq_card : (Finset.univ.filter fun x : P => dist p x = r).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hinj (hx.trans hy.symm)
  have hsplit : closedBallFinset p r ⊆
      (Finset.univ.filter fun x : P => dist p x < r) ∪
        (Finset.univ.filter fun x : P => dist p x = r) := by
    intro x hx
    rw [mem_closedBallFinset] at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
  have htot := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  omega

/-- A center set `C \subseteq P` is `(\alpha, k)`-individually fair if `d(p, C) \le \alpha r_k(p)`
for every `p \in P` (Definition at `main.tex:149-154`). -/
def IsIndividuallyFair [Fintype P] (α : ℝ) (k : ℕ) (C : Finset P) : Prop :=
  ∀ p : P, centerDist C p ≤ ((α * fairRadius k p : ℝ) : WithTop ℝ)

/-- Characterization of `IsIndividuallyFair`. -/
theorem isIndividuallyFair_iff [Fintype P] {α : ℝ} {k : ℕ} {C : Finset P} :
    IsIndividuallyFair α k C ↔
      ∀ p : P, centerDist C p ≤ ((α * fairRadius k p : ℝ) : WithTop ℝ) :=
  Iff.rfl

/-- A center set `C \subseteq P` is a feasible solution for the `\alpha`-fair `k`-center problem
if `|C| \le k` and `C` is `(\alpha, k)`-fair (Definition at `main.tex:152-154`). -/
def IsFeasible [Fintype P] (k : ℕ) (α : ℝ) (C : Finset P) : Prop :=
  C.card ≤ k ∧ IsIndividuallyFair α k C

/-- Characterization of `IsFeasible`. -/
theorem isFeasible_iff [Fintype P] {k : ℕ} {α : ℝ} {C : Finset P} :
    IsFeasible k α C ↔ C.card ≤ k ∧ IsIndividuallyFair α k C :=
  Iff.rfl

/-- Adding centers preserves individual fairness. -/
theorem IsIndividuallyFair.mono_set [Fintype P] {α : ℝ} {k : ℕ} {C D : Finset P}
    (hC : IsIndividuallyFair α k C) (hCD : C ⊆ D) : IsIndividuallyFair α k D :=
  fun p => (Cslib.Algorithms.Lean.KCenter.centerDist_anti hCD p).trans (hC p)

/-- Increasing the fairness factor preserves individual fairness. -/
theorem IsIndividuallyFair.mono_alpha [Fintype P] {α₁ α₂ : ℝ} {k : ℕ} {C : Finset P}
    (hC : IsIndividuallyFair α₁ k C) (hα : α₁ ≤ α₂) : IsIndividuallyFair α₂ k C := fun p =>
  (hC p).trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right hα (fairRadius_nonneg k p)))

end MetricPreliminaries

/-- Optimal cost of the `\alpha`-fair `k`-center problem (`\top` if no feasible solution exists;
Definition at `main.tex:158-166`). -/
noncomputable def fairOptCost (P : Type*) [MetricSpace P] [Fintype P] [Nonempty P]
    (k : ℕ) (α : ℝ) : WithTop ℝ := by
  classical
  exact (Finset.univ.filter fun C : Finset P => IsFeasible k α C).inf (clusteringCost (P := P))

section MetricPreliminaries

variable {P : Type*} [MetricSpace P]

/-- Every feasible solution has cost at least `fairOptCost P k \alpha`. -/
theorem fairOptCost_le_clusteringCost [Fintype P] [Nonempty P] {k : ℕ} {α : ℝ} {C : Finset P}
    (hC : IsFeasible k α C) : fairOptCost P k α ≤ clusteringCost C := by
  classical
  exact Finset.inf_le (f := clusteringCost (P := P))
    (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC⟩)

/-- `fairOptCost P k \alpha` is bounded below by the unconstrained optimal `k`-center cost. -/
theorem optKCenterCost_le_fairOptCost [Fintype P] [Nonempty P] (k : ℕ) (α : ℝ) :
    optKCenterCost P k ≤ fairOptCost P k α := by
  classical
  simp only [fairOptCost, Finset.le_inf_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  intro C hC
  exact Cslib.Algorithms.Lean.KCenter.optRadius_le_radius hC.1

/-- If a feasible solution exists, some feasible solution attains `fairOptCost P k \alpha`. -/
theorem exists_feasible_eq_fairOptCost [Fintype P] [Nonempty P] {k : ℕ} {α : ℝ}
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    ∃ C : Finset P, IsFeasible k α C ∧ clusteringCost C = fairOptCost P k α := by
  classical
  obtain ⟨C₀, hC₀⟩ := hfeas
  have hne : (Finset.univ.filter fun C : Finset P => IsFeasible k α C).Nonempty :=
    ⟨C₀, Finset.mem_filter.2 ⟨Finset.mem_univ C₀, hC₀⟩⟩
  obtain ⟨C, hCm, hCeq⟩ := Finset.exists_mem_eq_inf _ hne (clusteringCost (P := P))
  exact ⟨C, (Finset.mem_filter.1 hCm).2, hCeq.symm⟩

/-- Every feasible solution on a nonempty space is nonempty. -/
theorem IsFeasible.nonempty [Fintype P] [Nonempty P] {k : ℕ} {α : ℝ} {C : Finset P}
    (hC : IsFeasible k α C) : C.Nonempty := by
  obtain ⟨p⟩ := ‹Nonempty P›
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hp := hC.2 p
  rw [hemp, centerDist, Cslib.Algorithms.Lean.KCenter.centerDist_empty] at hp
  exact WithTop.coe_ne_top (top_unique hp)

/-- The clustering cost of any nonempty center set `C` is attained as `dist p c` for some
`p \in P` and `c \in C` (with `centerDist C p = dist p c`). -/
theorem exists_pair_dist_eq_clusteringCost [Fintype P] [Nonempty P] {C : Finset P}
    (hC : C.Nonempty) :
    ∃ p : P, ∃ c ∈ C, centerDist C p = (dist p c : WithTop ℝ) ∧
      clusteringCost C = (dist p c : WithTop ℝ) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (centerDist C)
  obtain ⟨c, hc, hcp⟩ := Finset.exists_mem_eq_inf' hC (fun c : P => (dist p c : WithTop ℝ))
  have hcd : centerDist C p = (dist p c : WithTop ℝ) := by
    rw [centerDist, Cslib.Algorithms.Lean.KCenter.centerDist, ← Finset.inf'_eq_inf hC, ← hcp]
  exact ⟨p, c, hc, hcd, by
    simpa [clusteringCost, Cslib.Algorithms.Lean.KCenter.radius, hp] using hcd⟩

/-- When a feasible solution exists, `fairOptCost P k \alpha` is finite and equal to `dist p c`
for some `p, c \in P`. -/
theorem exists_real_eq_fairOptCost [Fintype P] [Nonempty P] {k : ℕ} {α : ℝ}
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ fairOptCost P k α = (Δ : WithTop ℝ) ∧
      ∃ p q : P, dist p q = Δ := by
  obtain ⟨C, hC, hCeq⟩ := exists_feasible_eq_fairOptCost hfeas
  obtain ⟨p, c, _, _, hcost⟩ := exists_pair_dist_eq_clusteringCost hC.nonempty
  exact ⟨dist p c, dist_nonneg, hCeq.symm.trans hcost, p, c, rfl⟩

/-- Bicriteria approximation for `\alpha`-fair `k`-center with cost factor `costFactor` and
fairness factor `fairnessFactor` (Definition at `main.tex:168-176` uses tuple `(cost, fairness)`,
while Abstract `main.tex:55-57` and Section 5 `main.tex:560-579` write `(fairness, cost)`). -/
def IsBicriteriaApprox [Fintype P] [Nonempty P]
    (k : ℕ) (α costFactor fairnessFactor : ℝ) (C : Finset P) : Prop :=
  C.card ≤ k ∧
  (∀ Δ : ℝ, fairOptCost P k α ≤ (Δ : WithTop ℝ) →
    clusteringCost C ≤ ((costFactor * Δ : ℝ) : WithTop ℝ)) ∧
  IsIndividuallyFair (fairnessFactor * α) k C

/-- Characterization of `IsBicriteriaApprox`. -/
theorem isBicriteriaApprox_iff [Fintype P] [Nonempty P]
    {k : ℕ} {α costFactor fairnessFactor : ℝ} {C : Finset P} :
    IsBicriteriaApprox k α costFactor fairnessFactor C ↔
      C.card ≤ k ∧
      (∀ Δ : ℝ, fairOptCost P k α ≤ (Δ : WithTop ℝ) →
        clusteringCost C ≤ ((costFactor * Δ : ℝ) : WithTop ℝ)) ∧
      IsIndividuallyFair (fairnessFactor * α) k C :=
  Iff.rfl

/-- Padding a bicriteria approximation of size `\le k` to exact cardinality `k` when `k \le |P|`
preserves both cost and fairness guarantees (`main.tex:287`). -/
theorem exists_card_eq_of_isBicriteriaApprox [Fintype P] [Nonempty P]
    {k : ℕ} {α costFactor fairnessFactor : ℝ} {C : Finset P}
    (hC : IsBicriteriaApprox k α costFactor fairnessFactor C) (hk : k ≤ Fintype.card P) :
    ∃ C' : Finset P, C ⊆ C' ∧ C'.card = k ∧
      IsBicriteriaApprox k α costFactor fairnessFactor C' := by
  obtain ⟨C', hCC', hcard⟩ := Finset.exists_superset_card_eq hC.1 hk
  exact ⟨C', hCC', hcard, hcard.le,
    fun Δ hΔ => (Cslib.Algorithms.Lean.KCenter.radius_anti hCC').trans (hC.2.1 Δ hΔ),
    hC.2.2.mono_set hCC'⟩

/-- Increasing either approximation factor preserves `IsBicriteriaApprox` (for `α ≥ 0` and
nonnegative optimal cost). -/
theorem IsBicriteriaApprox.mono [Fintype P] [Nonempty P]
    {k : ℕ} {α β₁ β₂ γ₁ γ₂ : ℝ} {C : Finset P}
    (hC : IsBicriteriaApprox k α β₁ γ₁ C) (hα : 0 ≤ α) (hβ : β₁ ≤ β₂) (hγ : γ₁ ≤ γ₂) :
    IsBicriteriaApprox k α β₂ γ₂ C := by
  refine ⟨hC.1, fun Δ hΔ => ?_, hC.2.2.mono_alpha (mul_le_mul_of_nonneg_right hγ hα)⟩
  have hΔ0 : 0 ≤ Δ := by
    have hopt0 : (0 : WithTop ℝ) ≤ fairOptCost P k α := by
      classical
      simp only [fairOptCost, Finset.le_inf_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      intro D _
      obtain ⟨p⟩ := ‹Nonempty P›
      have hcd0 : (0 : WithTop ℝ) ≤ centerDist D p := by
        simp only [centerDist, Cslib.Algorithms.Lean.KCenter.centerDist, Finset.le_inf_iff]
        intro c _
        exact WithTop.coe_le_coe.2 dist_nonneg
      exact hcd0.trans (Finset.le_sup' (centerDist D) (Finset.mem_univ p))
    exact WithTop.coe_le_coe.1 (hopt0.trans hΔ)
  exact (hC.2.1 Δ hΔ).trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right hβ hΔ0))

end MetricPreliminaries

/-! ### Query / Operation-Count Model in `Cslib.FreeM` -/

section QueryModel

/-- Primitive operations of a real-RAM metric algorithm on `n` indexed input points:
* `dist i j`: constant-time metric distance query `d(p_i, p_j)` (`main.tex:131`),
* `le a b`: real-number comparison `a \le b`,
* `step`: elementary arithmetic / sampling / bookkeeping operation. -/
inductive MetricOp (n : ℕ) : Type → Type where
  /-- Distance oracle query between point indices `i` and `j`. -/
  | dist (i j : Fin n) : MetricOp n ℝ
  /-- Comparison query testing `a \le b`. -/
  | le (a b : ℝ) : MetricOp n Bool
  /-- Elementary real-RAM bookkeeping or arithmetic step. -/
  | step : MetricOp n Unit

/-- Standard oracle interpreting `MetricOp n` on a point enumeration `pts : Fin n \to P`. -/
@[expose] noncomputable def metricOracle {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P) :
    {ι : Type} → MetricOp n ι → ι
  | _, .dist i j => dist (pts i) (pts j)
  | _, .le a b => by classical exact decide (a ≤ b)
  | _, .step => ()

/-- Query the distance `d(p_i, p_j)`. -/
@[expose] def askDist {n : ℕ} (i j : Fin n) : FreeM (MetricOp n) ℝ :=
  FreeM.lift (.dist i j)

/-- Query the comparison `a \le b`. -/
@[expose] def askLe {n : ℕ} (a b : ℝ) : FreeM (MetricOp n) Bool :=
  FreeM.lift (.le a b)

/-- Charge one elementary arithmetic / bookkeeping step. -/
@[expose] def tickStep {n : ℕ} : FreeM (MetricOp n) Unit :=
  FreeM.lift .step

/-- Evaluation of `askDist` under `metricOracle`. -/
@[simp] theorem eval_askDist {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P) (i j : Fin n) :
    (askDist i j).eval (metricOracle pts) = dist (pts i) (pts j) := by
  simp [askDist, metricOracle]

/-- Query count of `askDist` under `metricOracle`. -/
@[simp] theorem countQueries_askDist {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (i j : Fin n) : (askDist i j).countQueries (metricOracle pts) = 1 := by
  simp [askDist]

/-- Evaluation of `askLe` under `metricOracle`. -/
@[simp] theorem eval_askLe {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P) (a b : ℝ) :
    (askLe (n := n) a b).eval (metricOracle pts) = by classical exact decide (a ≤ b) := by
  simp [askLe, metricOracle]

/-- Query count of `askLe` under `metricOracle`. -/
@[simp] theorem countQueries_askLe {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (a b : ℝ) : (askLe (n := n) a b).countQueries (metricOracle pts) = 1 := by
  simp [askLe]

/-- Evaluation of `tickStep` under `metricOracle`. -/
@[simp] theorem eval_tickStep {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P) :
    (tickStep (n := n)).eval (metricOracle pts) = () := by
  simp [tickStep, metricOracle]

/-- Query count of `tickStep` under `metricOracle`. -/
@[simp] theorem countQueries_tickStep {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P) :
    (tickStep (n := n)).countQueries (metricOracle pts) = 1 := by
  simp [tickStep]

/-- Standard comparison oracle on `ℝ` for `Cslib.Query.LEQuery ℝ`. -/
@[expose] noncomputable def realLEOracle : {ι : Type} → LEQuery ℝ ι → ι
  | _, .le a b => by classical exact decide (a ≤ b)

/-- Embed a comparison-query program `FreeM (LEQuery ℝ) \alpha` into `FreeM (MetricOp n) \alpha`,
preserving both evaluation semantics and exact query count. -/
@[expose] def liftLE {n : ℕ} {α : Type} : FreeM (LEQuery ℝ) α → FreeM (MetricOp n) α
  | .pure a => pure a
  | .liftBind (.le a b) cont => FreeM.lift (.le a b) >>= fun r => liftLE (cont r)

/-- `liftLE` preserves evaluation under `metricOracle`. -/
@[simp] theorem eval_liftLE {P : Type*} [MetricSpace P] {n : ℕ} {α : Type}
    (pts : Fin n → P) (p : FreeM (LEQuery ℝ) α) :
    (liftLE (n := n) p).eval (metricOracle pts) = p.eval realLEOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change (FreeM.lift (.le a b) >>= fun r =>
        liftLE (n := n) (cont r)).eval (metricOracle pts) =
        (FreeM.lift (.le a b) >>= cont).eval realLEOracle
      rw [FreeM.eval_liftBind, FreeM.eval_liftBind]
      exact ih _

/-- `liftLE` preserves query count under `metricOracle`. -/
@[simp] theorem countQueries_liftLE {P : Type*} [MetricSpace P] {n : ℕ} {α : Type}
    (pts : Fin n → P) (p : FreeM (LEQuery ℝ) α) :
    (liftLE (n := n) p).countQueries (metricOracle pts) = p.countQueries realLEOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change (FreeM.lift (.le a b) >>= fun r =>
        liftLE (n := n) (cont r)).countQueries (metricOracle pts) =
        (FreeM.lift (.le a b) >>= cont).countQueries realLEOracle
      rw [FreeM.countQueries_liftBind, FreeM.countQueries_liftBind]
      exact congrArg (1 + ·) (ih _)

/-- Linear-time deterministic selection (CLRS Theorem 9.3) lifted into `FreeM (MetricOp n)`. -/
@[expose] def selectProg {n : ℕ} (k : ℕ) (xs : List ℝ) : FreeM (MetricOp n) (Option ℝ) :=
  liftLE (Cslib.Query.select k xs)

/-- Three-way partition around a pivot lifted into `FreeM (MetricOp n)`. -/
@[expose] def partition3Prog {n : ℕ} (p : ℝ) (xs : List ℝ) :
    FreeM (MetricOp n) (List ℝ × List ℝ × List ℝ) :=
  liftLE (Cslib.Query.partition3 p xs)

/-- `selectProg` returns the `k`-th smallest element of `xs`. -/
theorem eval_selectProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (k : ℕ) (xs : List ℝ) :
    (selectProg (n := n) k xs).eval (metricOracle pts) = xs.mergeSort[k]? := by
  classical
  rw [selectProg, eval_liftLE]
  exact Cslib.Query.eval_select_eq_getElem?_mergeSort realLEOracle (fun _ _ => rfl) k xs

/-- `selectProg` uses at most `37 * xs.length` comparisons. -/
theorem countQueries_selectProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (k : ℕ) (xs : List ℝ) :
    (selectProg (n := n) k xs).countQueries (metricOracle pts) ≤ 37 * xs.length := by
  rw [selectProg, countQueries_liftLE]
  exact Cslib.Query.select_countQueries_le realLEOracle k xs

/-- `partition3Prog` partitions `xs` into `(< p, = p, > p)`. -/
theorem eval_partition3Prog {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (p : ℝ) (xs : List ℝ) :
    (partition3Prog (n := n) p xs).eval (metricOracle pts) =
      (xs.filter (fun x => by classical exact decide (x < p)),
       xs.filter (fun x => by classical exact decide (x = p)),
       xs.filter (fun x => by classical exact decide (p < x))) := by
  classical
  rw [partition3Prog, eval_liftLE, Cslib.Query.eval_partition3]
  have h1 : (fun x : ℝ => realLEOracle (.le x p) && !realLEOracle (.le p x)) =
      (fun x : ℝ => decide (x < p)) := by
    funext x
    simp only [realLEOracle]
    by_cases h : x < p
    · have hle : x ≤ p := h.le
      have hnot : ¬ p ≤ x := not_le.2 h
      simp [h, hle, hnot]
    · have hge : p ≤ x := not_lt.1 h
      simp [h, hge]
  have h2 : (fun x : ℝ => realLEOracle (.le x p) && realLEOracle (.le p x)) =
      (fun x : ℝ => decide (x = p)) := by
    funext x
    simp only [realLEOracle]
    by_cases h : x = p
    · subst h; simp
    · by_cases h1 : x ≤ p
      · have h2 : ¬ p ≤ x := fun h2 => h (le_antisymm h1 h2)
        simp [h, h1, h2]
      · simp [h, h1]
  have h3 : (fun x : ℝ => !realLEOracle (.le x p)) = (fun x : ℝ => decide (p < x)) := by
    funext x
    simp only [realLEOracle]
    by_cases h : p < x
    · have hnot : ¬ x ≤ p := not_le.2 h
      simp [h, hnot]
    · have hle : x ≤ p := not_lt.1 h
      simp [h, hle]
  rw [h1, h2, h3]

/-- `partition3Prog` uses at most `2 * xs.length` comparisons. -/
theorem countQueries_partition3Prog_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (p : ℝ) (xs : List ℝ) :
    (partition3Prog (n := n) p xs).countQueries (metricOracle pts) ≤ 2 * xs.length := by
  rw [partition3Prog, countQueries_liftLE]
  exact Cslib.Query.partition3_countQueries_le realLEOracle p xs

/-- Sort a list `xs : List (Fin n)` in non-decreasing order of `key : Fin n → ℝ` using
`List.mergeSortM`. -/
@[expose] def sortByKeyProg {n : ℕ} (key : Fin n → ℝ) (xs : List (Fin n)) :
    FreeM (MetricOp n) (List (Fin n)) :=
  List.mergeSortM xs fun i j => askLe (key i) (key j)

/-- Evaluating `sortByKeyProg` yields `xs.mergeSort (fun i j => decide (key i ≤ key j))`. -/
theorem eval_sortByKeyProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (key : Fin n → ℝ) (xs : List (Fin n)) :
    (sortByKeyProg key xs).eval (metricOracle pts) =
      xs.mergeSort (fun i j => by classical exact decide (key i ≤ key j)) := by
  classical
  rw [sortByKeyProg, Cslib.Query.eval_mergeSortM]
  rfl

/-- `sortByKeyProg` produces a permutation of `xs`. -/
theorem perm_eval_sortByKeyProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (key : Fin n → ℝ) (xs : List (Fin n)) :
    ((sortByKeyProg key xs).eval (metricOracle pts)).Perm xs := by
  rw [eval_sortByKeyProg]
  exact List.mergeSort_perm xs _

/-- `sortByKeyProg` produces a list sorted non-decreasingly with respect to `key`. -/
theorem pairwise_eval_sortByKeyProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (key : Fin n → ℝ) (xs : List (Fin n)) :
    ((sortByKeyProg key xs).eval (metricOracle pts)).Pairwise fun i j => key i ≤ key j := by
  classical
  rw [eval_sortByKeyProg]
  have hp := List.pairwise_mergeSort (le := fun i j => decide (key i ≤ key j))
    (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by
      rcases le_total (key a) (key b) with h | h
      · exact Bool.or_eq_true_iff.2 (Or.inl (decide_eq_true h))
      · exact Bool.or_eq_true_iff.2 (Or.inr (decide_eq_true h)))
    xs
  exact hp.imp fun h => of_decide_eq_true h

/-- `sortByKeyProg` uses at most `xs.length * Nat.clog 2 xs.length` comparisons. -/
theorem countQueries_sortByKeyProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (key : Fin n → ℝ) (xs : List (Fin n)) :
    (sortByKeyProg key xs).countQueries (metricOracle pts) ≤ xs.length * Nat.clog 2 xs.length := by
  rw [sortByKeyProg]
  exact Cslib.Query.mergeSortM_countQueries_le (metricOracle pts) xs
    (fun i j => askLe (key i) (key j)) (fun _ _ => by simp [askLe])

/-- Query all distances from `i` to a list of indices `js`. -/
@[expose] def mapDistProg {n : ℕ} (i : Fin n) : List (Fin n) → FreeM (MetricOp n) (List ℝ)
  | [] => pure []
  | j :: js => do
    let d ← askDist i j
    let ds ← mapDistProg i js
    pure (d :: ds)

/-- Evaluation of `mapDistProg`. -/
@[simp] theorem eval_mapDistProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (i : Fin n) (js : List (Fin n)) :
    (mapDistProg i js).eval (metricOracle pts) = js.map (fun j => dist (pts i) (pts j)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp [mapDistProg, askDist, metricOracle, ih]

/-- Query count of `mapDistProg` is exact: `js.length`. -/
@[simp] theorem countQueries_mapDistProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (i : Fin n) (js : List (Fin n)) :
    (mapDistProg i js).countQueries (metricOracle pts) = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp [mapDistProg, askDist, ih, Nat.add_comm]

/-- Compute the `k`-fairness radius `r_k(p_i)` exactly using `n` distance queries and CLRS
Theorem 9.3 linear-time selection (`selectProg`). -/
@[expose] noncomputable def computeFairRadiusProg {n : ℕ} (k : ℕ) (i : Fin n) :
    FreeM (MetricOp n) ℝ := do
  let ds ← mapDistProg i (List.finRange n)
  let r? ← selectProg (fairRank n k - 1) ds
  pure (r?.getD 0)

/-- Connecting `List.mergeSort[m]?` on `(List.finRange n).map f` to `TauCeti.orderStatistic`. -/
theorem mergeSort_map_finRange_eq_orderStatistic {n : ℕ} (f : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    ((List.finRange n).map f).mergeSort[m]? = some (TauCeti.orderStatistic ⟨m, hm⟩ f) := by
  classical
  rw [← List.isOrderStatistic_iff_mergeSort]
  set xs := (List.finRange n).map f
  set y := TauCeti.orderStatistic ⟨m, hm⟩ f
  have hmem : y ∈ xs := by
    have hy : y = f (Tuple.sort f ⟨m, hm⟩) := TauCeti.orderStatistic_def ⟨m, hm⟩ f
    rw [hy]
    exact List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩
  have hcount_le : xs.countP (fun x => decide (x ≤ y)) =
      (Finset.univ.filter fun j : Fin n => f j ≤ y).card := by
    rw [List.countP_map]
    have haux : ∀ l : List (Fin n), l.Nodup →
        l.countP (fun j => decide (f j ≤ y)) = (l.toFinset.filter fun j => f j ≤ y).card := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
        have ha : a ∉ t.toFinset.filter (fun j => f j ≤ y) := by
          simp [hl.1]
        by_cases hfa : f a ≤ y
        · simp [hfa, Finset.card_insert_of_notMem ha, ih hl.2]
        · simp [hfa, ih hl.2]
    change (List.finRange n).countP (fun j => decide (f j ≤ y)) = _
    rw [haux _ (List.nodup_finRange n)]
    congr 1
    ext j
    simp
  have hcount_lt : xs.countP (fun x => decide (¬ y ≤ x)) =
      (Finset.univ.filter fun j : Fin n => f j < y).card := by
    rw [List.countP_map]
    have haux : ∀ l : List (Fin n), l.Nodup →
        l.countP (fun j => decide (f j < y)) = (l.toFinset.filter fun j => f j < y).card := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
        have ha : a ∉ t.toFinset.filter (fun j => f j < y) := by
          simp [hl.1]
        by_cases hfa : f a < y
        · simp [hfa, Finset.card_insert_of_notMem ha, ih hl.2]
        · simp [hfa, ih hl.2]
    have hfun : ((fun x : ℝ => decide (¬ y ≤ x)) ∘ f) = (fun j : Fin n => decide (f j < y)) := by
      funext j; simp [not_le]
    rw [hfun, haux _ (List.nodup_finRange n)]
    congr 1
    ext j
    simp
  refine ⟨hmem, ?_, ?_⟩
  · change xs.countP (fun x => decide (¬ y ≤ x)) ≤ m
    rw [hcount_lt]
    have hlt := (TauCeti.orderStatistic_lt_iff ⟨m, hm⟩ f y).not.1 (lt_irrefl y)
    exact Nat.le_of_not_lt hlt
  · change m < xs.countP (fun x => decide (x ≤ y))
    rw [hcount_le]
    exact (TauCeti.orderStatistic_le_iff ⟨m, hm⟩ f y).1 le_rfl

/-- `computeFairRadiusProg k i` evaluates to the exact fairness radius `fairRadius k (e i)`. -/
theorem eval_computeFairRadiusProg {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} (hk : 0 < k) (e : Fin (Fintype.card P) ≃ P) (i : Fin (Fintype.card P)) :
    (computeFairRadiusProg k i).eval (metricOracle e) = fairRadius k (e i) := by
  have hb := fairRank_bounds (Fintype.card_pos (α := P)) hk
  simp only [computeFairRadiusProg, FreeM.eval_bind, FreeM.eval_pure, eval_mapDistProg,
    eval_selectProg]
  rw [mergeSort_map_finRange_eq_orderStatistic (fun j => dist (e i) (e j))
    (fairRank (Fintype.card P) k - 1) (by omega), Option.getD_some]
  exact (fairRadius_eq_orderStatistic hk e (e i)).symm

/-- `computeFairRadiusProg k i` uses at most `38 * n` operations (`n` distance queries plus
at most `37 * n` comparisons). -/
theorem countQueries_computeFairRadiusProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (k : ℕ) (i : Fin n) :
    (computeFairRadiusProg k i).countQueries (metricOracle pts) ≤ 38 * n := by
  simp only [computeFairRadiusProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_mapDistProg, List.length_finRange, eval_mapDistProg]
  have hsel := countQueries_selectProg_le pts (fairRank n k - 1)
    ((List.finRange n).map fun j => dist (pts i) (pts j))
  simp only [List.length_map, List.length_finRange] at hsel
  omega

/-- Median-partition binary search over an unsorted candidate list `xs : List ℝ` without sorting
`xs` a priori (`main.tex:290-293, 582`). At each step it finds the median via linear-time
selection, partitions `xs` around the median via `partition3Prog`, tests `test med`, and recurses
on the lower half (recording `some med`) if `test med = true` or on the upper half otherwise. -/
@[expose] def medianSearchProg {n : ℕ} (test : ℝ → FreeM (MetricOp n) Bool)
    (xs : List ℝ) (best : Option ℝ) : FreeM (MetricOp n) (Option ℝ) :=
  if _hne : xs.length = 0 then
    pure best
  else do
    let some med ← selectProg (xs.length / 2) xs | pure best
    let (lt, _eq, gt) ← partition3Prog med xs
    let ok ← test med
    if ok then
      if _hlt : lt.length ≤ xs.length / 2 then
        medianSearchProg test lt (some med)
      else
        pure (some med)
    else
      if _hgt : gt.length ≤ xs.length / 2 then
        medianSearchProg test gt best
      else
        pure best
termination_by xs.length
decreasing_by all_goals omega

private theorem medianSearch_log_step {m m' c : ℕ} (hle : m' ≤ m / 2) :
    (if m' = 0 then 0 else (Nat.log 2 m' + 1) * c) + c ≤ (Nat.log 2 m + 1) * c := by
  split_ifs with hm0
  · simp only [zero_add]
    exact Nat.le_mul_of_pos_left c (Nat.succ_pos _)
  · have hpos : 0 < m' := Nat.pos_of_ne_zero hm0
    have hm2 : 2 ≤ m := by omega
    have hmlog : Nat.log 2 m' + 1 ≤ Nat.log 2 m := by
      have h1 : Nat.log 2 m' ≤ Nat.log 2 (m / 2) := Nat.log_mono_right hle
      have h2 : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide) hm2
      omega
    calc (Nat.log 2 m' + 1) * c + c
        = (Nat.log 2 m' + 2) * c := by ring
      _ ≤ (Nat.log 2 m + 1) * c := Nat.mul_le_mul_right c (by omega)

/-- Query count of `medianSearchProg`: at most `78 * xs.length` selection/partition comparisons
plus at most `Nat.log 2 xs.length + 1` calls to `test` (each bounded by `c` operations). -/
theorem countQueries_medianSearchProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (test : ℝ → FreeM (MetricOp n) Bool) {c : ℕ}
    (htest : ∀ r : ℝ, (test r).countQueries (metricOracle pts) ≤ c)
    (xs : List ℝ) (best : Option ℝ) :
    (medianSearchProg test xs best).countQueries (metricOracle pts) ≤
      78 * xs.length + (if xs.length = 0 then 0 else (Nat.log 2 xs.length + 1) * c) := by
  fun_induction medianSearchProg test xs best with
  | case1 xs best h0 =>
    simp [h0]
  | case2 xs best hne ihL ihR =>
    simp only [hne, ↓reduceIte, FreeM.countQueries_bind]
    have hs := countQueries_selectProg_le pts (xs.length / 2) xs
    cases hsel : (selectProg (n := n) (xs.length / 2) xs).eval (metricOracle pts) with
    | none =>
      simp only [FreeM.countQueries_pure, add_zero]
      omega
    | some med =>
      simp only [FreeM.countQueries_bind]
      have hp := countQueries_partition3Prog_le pts med xs
      rcases hpart : (partition3Prog (n := n) med xs).eval (metricOracle pts) with ⟨lt, eq, gt⟩
      have ht := htest med
      cases hok : (test med).eval (metricOracle pts) with
      | true =>
        simp only [↓reduceIte]
        by_cases hlt : lt.length ≤ xs.length / 2
        · simp only [hlt, ↓reduceDIte]
          have hrec := ihL med lt hlt
          have hlog := medianSearch_log_step (c := c) hlt
          omega
        · simp only [hlt, ↓reduceDIte, FreeM.countQueries_pure, add_zero]
          have h1 : c ≤ (Nat.log 2 xs.length + 1) * c :=
            Nat.le_mul_of_pos_left c (Nat.succ_pos _)
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : gt.length ≤ xs.length / 2
        · simp only [hgt, ↓reduceDIte]
          have hrec := ihR gt hgt
          have hlog := medianSearch_log_step (c := c) hgt
          omega
        · simp only [hgt, ↓reduceDIte, FreeM.countQueries_pure, add_zero]
          have h1 : c ≤ (Nat.log 2 xs.length + 1) * c :=
            Nat.le_mul_of_pos_left c (Nat.succ_pos _)
          omega

/-- Any value returned by `medianSearchProg` belongs to `xs` (or `best`) and satisfies `test`. -/
theorem eval_medianSearchProg_sound {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (test : ℝ → FreeM (MetricOp n) Bool) (xs : List ℝ) (best : Option ℝ)
    (hbest : ∀ b, best = some b → (test b).eval (metricOracle pts) = true) :
    ∀ r, (medianSearchProg test xs best).eval (metricOracle pts) = some r →
      (test r).eval (metricOracle pts) = true ∧ (r ∈ xs ∨ best = some r) := by
  classical
  fun_induction medianSearchProg test xs best with
  | case1 xs best h0 =>
    intro r hr
    simp only [FreeM.eval_pure] at hr
    exact ⟨hbest r hr, Or.inr hr⟩
  | case2 xs best hne ihL ihR =>
    intro r hr
    simp only [FreeM.eval_bind] at hr
    cases hsel : (selectProg (n := n) (xs.length / 2) xs).eval (metricOracle pts) with
    | none =>
      rw [hsel] at hr
      simp only [FreeM.eval_pure] at hr
      exact ⟨hbest r hr, Or.inr hr⟩
    | some med =>
      rw [hsel] at hr
      simp only [FreeM.eval_bind] at hr
      have hmed_mem : med ∈ xs := by
        rw [eval_selectProg] at hsel
        exact (List.isOrderStatistic_iff_mergeSort.2 hsel).mem
      rcases hpart : (partition3Prog (n := n) med xs).eval (metricOracle pts) with ⟨lt, eq, gt⟩
      rw [hpart] at hr
      cases hok : (test med).eval (metricOracle pts) with
      | true =>
        rw [hok] at hr
        simp only [↓reduceIte] at hr
        by_cases hlt : lt.length ≤ xs.length / 2
        · simp only [hlt, ↓reduceDIte] at hr
          have hlt_eq : lt = xs.filter (fun x => decide (x < med)) := by
            rw [eval_partition3Prog] at hpart
            exact congrArg Prod.fst hpart.symm
          obtain ⟨ht, hmem⟩ := ihL med lt hlt (fun b hb => by cases hb; exact hok) r hr
          refine ⟨ht, ?_⟩
          rcases hmem with hmem | hEq
          · rw [hlt_eq, List.mem_filter] at hmem
            exact Or.inl hmem.1
          · cases hEq; exact Or.inl hmed_mem
        · simp only [hlt, ↓reduceDIte, FreeM.eval_pure, Option.some.injEq] at hr
          subst hr
          exact ⟨hok, Or.inl hmed_mem⟩
      | false =>
        rw [hok] at hr
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        by_cases hgt : gt.length ≤ xs.length / 2
        · simp only [hgt, ↓reduceDIte] at hr
          have hgt_eq : gt = xs.filter (fun x => decide (med < x)) := by
            rw [eval_partition3Prog] at hpart
            exact congrArg (Prod.snd ∘ Prod.snd) hpart.symm
          obtain ⟨ht, hmem⟩ := ihR gt hgt hbest r hr
          refine ⟨ht, ?_⟩
          rcases hmem with hmem | hEq
          · rw [hgt_eq, List.mem_filter] at hmem
            exact Or.inl hmem.1
          · exact Or.inr hEq
        · simp only [hgt, ↓reduceDIte, FreeM.eval_pure] at hr
          exact ⟨hbest r hr, Or.inr hr⟩

private theorem eval_medianSearchProg_aux {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (test : ℝ → FreeM (MetricOp n) Bool) (Δ₀ : ℝ)
    (hsuffix : ∀ y : ℝ, Δ₀ ≤ y → (test y).eval (metricOracle pts) = true)
    (xs : List ℝ) (best : Option ℝ)
    (hinv : Δ₀ ∈ xs ∨ ∃ b, best = some b ∧ b ≤ Δ₀ ∧ (test b).eval (metricOracle pts) = true)
    (hupper : ∀ x ∈ xs, ∀ b, best = some b → x < b)
    (hbest : ∀ b, best = some b → (test b).eval (metricOracle pts) = true) :
    ∃ r, (medianSearchProg test xs best).eval (metricOracle pts) = some r ∧
      r ≤ Δ₀ ∧ (test r).eval (metricOracle pts) = true := by
  classical
  fun_induction medianSearchProg test xs best with
  | case1 xs best h0 =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    rcases hinv with hmem | ⟨b, hb, hble, hbt⟩
    · simp at hmem
    · exact ⟨b, by simp [hb], hble, hbt⟩
  | case2 xs best hne ihL ihR =>
    simp only [FreeM.eval_bind]
    cases hsel : (selectProg (n := n) (xs.length / 2) xs).eval (metricOracle pts) with
    | none =>
      exfalso
      rw [eval_selectProg] at hsel
      have hlt : xs.length / 2 < xs.mergeSort.length := by
        rw [List.length_mergeSort]; omega
      exact absurd hsel (by simp [List.getElem?_eq_getElem hlt])
    | some med =>
      simp only [FreeM.eval_bind]
      have hos : xs.IsOrderStatistic (· ≤ ·) (xs.length / 2) med := by
        rw [eval_selectProg] at hsel
        exact List.isOrderStatistic_iff_mergeSort.2 hsel
      rcases hpart : (partition3Prog (n := n) med xs).eval (metricOracle pts) with ⟨lt, eq, gt⟩
      have hlt_eq : lt = xs.filter (fun x => decide (x < med)) := by
        rw [eval_partition3Prog] at hpart
        exact congrArg Prod.fst hpart.symm
      have hgt_eq : gt = xs.filter (fun x => decide (med < x)) := by
        rw [eval_partition3Prog] at hpart
        exact congrArg (Prod.snd ∘ Prod.snd) hpart.symm
      have hlt_len : lt.length ≤ xs.length / 2 := by
        rw [hlt_eq, ← List.countP_eq_length_filter]
        have h1 := hos.countP_lt_le
        convert h1 using 2
        funext x
        simp [not_le]
      have hgt_len : gt.length ≤ xs.length / 2 := by
        rw [hgt_eq, ← List.countP_eq_length_filter]
        have h1 := hos.lt_countP_le
        have hadd := List.length_eq_countP_add_countP (p := fun x => decide (x ≤ med)) (l := xs)
        have hcompl : xs.countP (fun x => decide (med < x)) =
            xs.countP (fun a => decide (¬ decide (a ≤ med) = true)) := by
          congr 1
          funext x
          by_cases h : med < x
          · have hnot : ¬ x ≤ med := not_le.2 h
            simp [h, hnot]
          · have hle : x ≤ med := not_lt.1 h
            simp [h, hle]
        rw [hcompl]
        omega
      cases hok : (test med).eval (metricOracle pts) with
      | true =>
        simp only [↓reduceIte, hlt_len, ↓reduceDIte]
        refine ihL med lt hlt_len ?_ ?_ (fun b hb => by cases hb; exact hok)
        · rcases le_or_gt med Δ₀ with hle | hlt_med
          · exact Or.inr ⟨med, rfl, hle, hok⟩
          · rcases hinv with hmem | ⟨b, hb, hble, _⟩
            · refine Or.inl ?_
              rw [hlt_eq, List.mem_filter]
              exact ⟨hmem, decide_eq_true hlt_med⟩
            · exact absurd (hupper med hos.mem b hb) (not_lt.2 (hble.trans hlt_med.le))
        · intro x hx b hb
          cases hb
          rw [hlt_eq, List.mem_filter] at hx
          exact of_decide_eq_true hx.2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hgt_len, ↓reduceDIte]
        have hmed_lt : med < Δ₀ := by
          by_contra hge
          push Not at hge
          exact Bool.false_ne_true (hok.symm.trans (hsuffix med hge))
        refine ihR gt hgt_len ?_ ?_ hbest
        · rcases hinv with hmem | hright
          · refine Or.inl ?_
            rw [hgt_eq, List.mem_filter]
            exact ⟨hmem, decide_eq_true hmed_lt⟩
          · exact Or.inr hright
        · intro x hx b hb
          rw [hgt_eq, List.mem_filter] at hx
          exact hupper x hx.1 b hb

/-- **Suffix-valid correctness of `medianSearchProg`**: if `Δ₀ \in xs` and `test y = true` for
every `y \ge Δ₀`, then `medianSearchProg test xs none` returns `some r` with `r \in xs`,
`r \le Δ₀`, and `test r = true` (even if `test` is non-monotone below `Δ₀`). -/
theorem eval_medianSearchProg_spec {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (test : ℝ → FreeM (MetricOp n) Bool) {Δ₀ : ℝ} {xs : List ℝ}
    (hmem : Δ₀ ∈ xs)
    (hsuffix : ∀ y : ℝ, Δ₀ ≤ y → (test y).eval (metricOracle pts) = true) :
    ∃ r, (medianSearchProg test xs none).eval (metricOracle pts) = some r ∧
      r ∈ xs ∧ r ≤ Δ₀ ∧ (test r).eval (metricOracle pts) = true := by
  obtain ⟨r, hr, hrle, hrt⟩ :=
    eval_medianSearchProg_aux pts test Δ₀ hsuffix xs none (Or.inl hmem)
      (fun _ _ _ hb => by cases hb) (fun _ hb => by cases hb)
  have hsound := eval_medianSearchProg_sound pts test xs none (fun _ hb => by cases hb) r hr
  exact ⟨r, hr, hsound.2.resolve_right (by simp), hrle, hrt⟩

end QueryModel

end Papers.arxiv_2412_04943
