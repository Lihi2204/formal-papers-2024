module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Brandstetter, Markus Sinnl,
   "Mixed-integer linear programming approaches for nested $p$-center problems with absolute and
   relative regret objectives", arXiv:2409.11346 (v1), https://arxiv.org/abs/2409.11346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11346.Basic
public import PaperLib.Optimization.Combinatorial.DiscreteCenter.Formulations
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Linear Programming Formulations for Absolute-Regret Nested $p$-Center

Section 2 mixed-integer linear programming (MILP) formulations, projection equivalences, exactness
theorems, lifted valid inequalities, variable-fixing reductions, and sharp errata counterexamples
for `arXiv:2409.11346v1` (*Mixed-integer linear programming approaches for nested $p$-center
problems with absolute and relative regret objectives* by Christof Brandstetter and Markus Sinnl),
proved on canonical `Optimization.DiscreteCenter` carriers under standard Lean axioms:

- **Classical assignment formulation `(nPCA1)`**: `IsNPCA1Feasible`, `IsNPCA1Optimal`, equivalence
  with periodwise `IsClassicPCenterFeasible` plus facility nesting, exact `↔` characterization of
  `IsNPCA1Optimal` via `npCPAOptDistSum`, single-period reduction, and sharp optimality/feasibility
  lower-bound lifting (`npca1_lift_of_optimal`, `npca1_lift_of_feasible_lb`).
- **Projected `(y, z)` formulation `(nPCA2)`**: `IsNPCA2Feasible`, `IsNPCA2Optimal`, exact
  `x`-elimination projection equivalence `isNPCA2Feasible_iff_exists_x_isNPCA1Feasible`, exact `↔`
  characterization via `npCPAOptDistSum`, single-period reduction to `IsProjPCenterFeasible`, and
  sharp lifted projected cuts (`npca2_lift_of_optimal`, `npca2_lift_of_feasible_lb`).
- **Distance-level `(y, u, z)` formulation `(nPCA3)`**: `IsNPCA3Feasible`, `IsNPCA3Optimal`, exact
  `u`-projection equivalence `exists_u_isNPCA3Feasible_iff_isNPCA2Feasible`, exact `↔`
  characterization via `npCPAOptDistSum`, single-period reduction to `IsElloumiPCenterFeasible`,
  and optimal variable fixing and truncated distance-level objective inequalities.
- **Joint multi-period witness & genuine-carrier counterexamples**: simultaneous `(nPCA1)`/`(nPCA2)`
  /`(nPCA3)` optimal witness `obs13_joint_npca_optimal_witness` on `obs13Dist` (`H = 2`,
  `p = ![1, 2]`), plus shared-carrier counterexamples separating optimal-bound from feasible-bound
  lifting, refuting the printed subscript in Equation `(4)`, refuting the printed reversed nesting
  inequality `(5f)`, and refuting double-counting and interior constraint removal in Proposition 9.

## Main declarations

- `Papers.arxiv_2409_11346.IsNPCA1Feasible`, `Papers.arxiv_2409_11346.IsNPCA1Optimal`,
  `Papers.arxiv_2409_11346.isNPCA1Optimal_iff_sum_eq`,
  `Papers.arxiv_2409_11346.npca1_lift_of_optimal`,
  `Papers.arxiv_2409_11346.npca1_lift_of_feasible_lb`
- `Papers.arxiv_2409_11346.IsNPCA2Feasible`, `Papers.arxiv_2409_11346.IsNPCA2Optimal`,
  `Papers.arxiv_2409_11346.isNPCA2Feasible_iff_exists_x_isNPCA1Feasible`,
  `Papers.arxiv_2409_11346.isNPCA2Optimal_iff_sum_eq`,
  `Papers.arxiv_2409_11346.npca2_lift_of_optimal`,
  `Papers.arxiv_2409_11346.npca2_lift_of_feasible_lb`
- `Papers.arxiv_2409_11346.IsNPCA3Feasible`, `Papers.arxiv_2409_11346.IsNPCA3Optimal`,
  `Papers.arxiv_2409_11346.exists_u_isNPCA3Feasible_iff_isNPCA2Feasible`,
  `Papers.arxiv_2409_11346.isNPCA3Optimal_iff_sum_eq`,
  `Papers.arxiv_2409_11346.npca3_u_eq_one_of_le_lb`,
  `Papers.arxiv_2409_11346.npca3_truncate_above_ub_optimal`,
  `Papers.arxiv_2409_11346.npca3_prop9_fixed_constraints_and_objective`
-/

public section

namespace Papers.arxiv_2409_11346

open Optimization Optimization.DiscreteCenter

/-! ### Shared multi-period exactness and nesting helpers -/

private theorem eq_of_forall_le_and_sum_eq {H : ℕ} {a b : Fin H → ℝ}
    (hle : ∀ h : Fin H, a h ≤ b h) (hSum : ∑ h : Fin H, a h = ∑ h : Fin H, b h) (h : Fin H) :
    a h = b h := by
  have hZero : ∑ t : Fin H, (b t - a t) = 0 := by
    rw [Finset.sum_sub_distrib, hSum, sub_self]
  have hTerm :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ sub_nonneg.mpr (hle t))).mp hZero h
      (Finset.mem_univ h)
  linarith

private theorem nestedFeasible_of_period_and_le {κ : Type*} [Fintype κ] {H : ℕ} {p : Fin H → ℕ}
    {y : Fin H → κ → ℝ}
    (hPer : ∀ h, IsPCenterFeasible Finset.univ (p h) (Finset.univ.filter (fun j ↦ y h j = 1)))
    (hyBin : ∀ h j, IsBinary (y h j))
    (hNest : ∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) :
    IsNestedPCenterFeasible Finset.univ p (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) :=
  (isNestedPCenterFeasible_iff _ _ _).mpr
    ⟨hPer, fun h hNext ↦ filter_eq_one_subset_of_le (hyBin ⟨h.1 + 1, hNext⟩) (hNest h hNext)⟩

private theorem y_nested_of_filter_eq {κ : Type*} [Fintype κ] {H : ℕ} {p : Fin H → ℕ}
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible Finset.univ p S)
    {y : Fin H → κ → ℝ} (hyBin : ∀ h j, IsBinary (y h j))
    (hFilt : ∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h)
    (h : Fin H) (hNext : h.1 + 1 < H) (j : κ) : y h j ≤ y ⟨h.1 + 1, hNext⟩ j := by
  rcases hyBin h j with hy0 | hy1
  · rw [hy0]
    exact (hyBin ⟨h.1 + 1, hNext⟩ j).nonneg
  · have hjNext := ((isNestedPCenterFeasible_iff Finset.univ p S).mp hS).2 h hNext
      (hFilt h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy1⟩)
    rw [← hFilt ⟨h.1 + 1, hNext⟩] at hjNext
    rw [hy1, (Finset.mem_filter.mp hjNext).2]

private theorem optDistSum_le_of_rad_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ Fintype.card κ) {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hS : IsNestedPCenterFeasible Finset.univ p (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)))
    (hRadLe : ∀ h, maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
      ((hS.periodFeasible h).nonempty (hp h)) ≤ z h) :
    npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
        (by simpa using hpJ) ≤ ∑ h : Fin H, z h := by
  have hOptLe := Papers.arxiv_2409_11346.npCPAOptDistSum_le d Finset.univ_nonempty hMono hp
    (by simpa using hpJ) hS
  rw [sumServiceRadius_def] at hOptLe
  exact le_trans hOptLe
    (Finset.sum_le_sum fun h _ ↦ by simpa [maxServiceRadius_def] using hRadLe h)

private theorem sum_eq_of_period_maxServiceRadius {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {d : ι → κ → ℝ} {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S) {r : ℝ}
    (hSumEq : sumServiceRadius d Finset.univ Finset.univ_nonempty S
      (fun h ↦ (hS.periodFeasible h).nonempty (hp h)) = r) {z : Fin H → ℝ}
    (hzEq : ∀ h, z h = maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))) :
    ∑ h : Fin H, z h = r := by
  rw [← hSumEq, sumServiceRadius_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hzEq h, maxServiceRadius_def]

private theorem optimal_exactness_of_bounds {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ Fintype.card κ) {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hS : IsNestedPCenterFeasible Finset.univ p (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)))
    (hRadLe : ∀ h, maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
      ((hS.periodFeasible h).nonempty (hp h)) ≤ z h)
    (hSumLe : ∑ h : Fin H, z h ≤ npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p
      hMono hp (by simpa using hpJ)) :
    ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) ∧
      ∃ hS' : IsNestedPCenterFeasible Finset.univ p
          (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
        (∀ h, z h = maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
            ((hS'.periodFeasible h).nonempty (hp h))) ∧
          IsNPCPAOptimal d Finset.univ Finset.univ_nonempty Finset.univ p hp (by simpa using hpJ)
            (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  have hSumEq := le_antisymm hSumLe (optDistSum_le_of_rad_le hMono hp hpJ hS hRadLe)
  have hSumRadEq : ∑ h : Fin H, maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
        ((hS.periodFeasible h).nonempty (hp h)) = ∑ h : Fin H, z h := by
    apply le_antisymm (Finset.sum_le_sum fun h _ ↦ hRadLe h)
    rw [hSumEq]
    simpa [sumServiceRadius_def, maxServiceRadius_def] using
      Papers.arxiv_2409_11346.npCPAOptDistSum_le d Finset.univ_nonempty hMono hp
        (by simpa using hpJ) hS
  refine ⟨hSumEq, hS, fun h ↦ (eq_of_forall_le_and_sum_eq hRadLe hSumRadEq h).symm, ?_⟩
  rw [isNPCPAOptimal_iff_eq_npCPAOptDistSum d Finset.univ_nonempty hMono hp (by simpa using hpJ)]
  exact ⟨hS, by simpa [sumServiceRadius_def, maxServiceRadius_def, hSumEq] using hSumRadEq⟩

/-! ### Classical assignment formulation `(nPCA1)` -/

section NPCA1

/-- Feasibility predicate for the classical assignment MILP formulation `(nPCA1)` of the nested
$p$-center problem with sum of absolute regrets objective. -/
def IsNPCA1Feasible {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) : Prop :=
  (∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧ (∀ h i, ∑ j : κ, x h i j = 1) ∧
    (∀ h i j, x h i j ≤ y h j) ∧ (∀ h i, ∑ j : κ, d i j * x h i j ≤ z h) ∧
    (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
    (∀ h i j, IsBinary (x h i j)) ∧ (∀ h j, IsBinary (y h j)) ∧ (∀ h, 0 ≤ z h)

theorem isNPCA1Feasible_def {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA1Feasible d p x y z =
      ((∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧ (∀ h i, ∑ j : κ, x h i j = 1) ∧
        (∀ h i j, x h i j ≤ y h j) ∧ (∀ h i, ∑ j : κ, d i j * x h i j ≤ z h) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h i j, IsBinary (x h i j)) ∧ (∀ h j, IsBinary (y h j)) ∧ (∀ h, 0 ≤ z h)) := by rfl

@[simp, grind =]
theorem isNPCA1Feasible_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA1Feasible d p x y z ↔
      (∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧ (∀ h i, ∑ j : κ, x h i j = 1) ∧
        (∀ h i j, x h i j ≤ y h j) ∧ (∀ h i, ∑ j : κ, d i j * x h i j ≤ z h) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h i j, IsBinary (x h i j)) ∧ (∀ h j, IsBinary (y h j)) ∧ (∀ h, 0 ≤ z h) := by rfl

/-- Equivalence of `IsNPCA1Feasible` with periodwise `IsClassicPCenterFeasible` plus facility
nesting inequalities `y h j ≤ y (h + 1) j`. -/
theorem isNPCA1Feasible_iff_periodwise {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ}
    (p : Fin H → ℕ) (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA1Feasible d p x y z ↔
      (∀ h, IsClassicPCenterFeasible d (p h) (x h) (y h) (z h)) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) := by
  rw [isNPCA1Feasible_iff]
  simp only [isClassicPCenterFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨fun h ↦ ⟨h1 h, h2 h, h3 h, h4 h, h6 h, h7 h, h8 h⟩, h5⟩,
    fun ⟨hP, hN⟩ ↦ ⟨fun h ↦ (hP h).1, fun h ↦ (hP h).2.1, fun h ↦ (hP h).2.2.1,
      fun h ↦ (hP h).2.2.2.1, hN, fun h ↦ (hP h).2.2.2.2.1, fun h ↦ (hP h).2.2.2.2.2.1,
      fun h ↦ (hP h).2.2.2.2.2.2⟩⟩

/-- For a single period (`H = 1`), `IsNPCA1Feasible` reduces to `IsClassicPCenterFeasible`. -/
theorem isNPCA1Feasible_fin_one_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ)
    (p : Fin 1 → ℕ) (x : Fin 1 → ι → κ → ℝ) (y : Fin 1 → κ → ℝ) (z : Fin 1 → ℝ) :
    IsNPCA1Feasible d p x y z ↔ IsClassicPCenterFeasible d (p 0) (x 0) (y 0) (z 0) := by
  rw [isNPCA1Feasible_iff_periodwise]
  exact ⟨fun h ↦ h.1 0, fun h0 ↦ ⟨fun h ↦ Subsingleton.elim h 0 ▸ h0, fun _ _ _ ↦ by omega⟩⟩

/-- Optimality predicate for `(nPCA1)`: feasibility together with minimization of `∑ h, z h`. -/
def IsNPCA1Optimal {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) : Prop :=
  IsNPCA1Feasible d p x y z ∧
    ∀ x' y' z', IsNPCA1Feasible d p x' y' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h

theorem isNPCA1Optimal_def {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA1Optimal d p x y z = (IsNPCA1Feasible d p x y z ∧
      ∀ x' y' z', IsNPCA1Feasible d p x' y' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h) := by rfl

@[simp, grind =]
theorem isNPCA1Optimal_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA1Optimal d p x y z ↔ IsNPCA1Feasible d p x y z ∧
      ∀ x' y' z', IsNPCA1Feasible d p x' y' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h := by rfl

/-- Every feasible `(x, y, z)` solution of `(nPCA1)` induces a nested feasible facility family
`S h = {j | y h j = 1}` with `maxServiceRadius d (S h) ... ≤ z h`. -/
theorem IsNPCA1Feasible.nestedFeasible_and_serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    {x : Fin H → ι → κ → ℝ} {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hFeas : IsNPCA1Feasible d p x y z) :
    ∃ hS : IsNestedPCenterFeasible Finset.univ p
        (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
      ∀ h, maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
        ((hS.periodFeasible h).nonempty (hp h)) ≤ z h := by
  obtain ⟨hPer, hNest⟩ := (isNPCA1Feasible_iff_periodwise d p x y z).mp hFeas
  have hPerRad := fun h : Fin H ↦ (hPer h).serviceRadius_le (hp h)
  exact ⟨nestedFeasible_of_period_and_le (fun h ↦ (hPerRad h).1)
    (fun h ↦ ((isClassicPCenterFeasible_iff d _ _ _ _).mp (hPer h)).2.2.2.2.2.1) hNest,
    fun h ↦ (hPerRad h).2⟩

/-- Every feasible `(x, y, z)` of `(nPCA1)` has objective `npCPAOptDistSum ≤ ∑ h, z h`. -/
theorem IsNPCA1Feasible.npCPAOptDistSum_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ Fintype.card κ) {x : Fin H → ι → κ → ℝ} {y : Fin H → κ → ℝ}
    {z : Fin H → ℝ} (hFeas : IsNPCA1Feasible d p x y z) :
    npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
        (by simpa using hpJ) ≤ ∑ h : Fin H, z h :=
  let ⟨hS, hRadLe⟩ := hFeas.nestedFeasible_and_serviceRadius_le hp
  optDistSum_le_of_rad_le hMono hp hpJ hS hRadLe

/-- Every nested feasible facility family `S` under nonnegative distances lifts to a feasible
`(nPCA1)` solution `(x, y, z)` attaining `z h = maxServiceRadius d (S h) ...` at every period. -/
theorem exists_isNPCA1Feasible_of_nested {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible Finset.univ p S) :
    ∃ (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ),
      IsNPCA1Feasible d p x y z ∧ (∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h) ∧
        (∀ h, z h = maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))) := by
  let z : Fin H → ℝ := fun h ↦ maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))
  have hz0 : ∀ h, 0 ≤ z h := fun h ↦ by
    dsimp [z]
    rw [maxServiceRadius_def]
    exact serviceRadius_nonneg Finset.univ_nonempty ((hS.periodFeasible h).nonempty (hp h))
      fun i _ j _ ↦ hd i j
  choose x y hxy using fun h : Fin H ↦
    isClassicPCenterFeasible_of_serviceRadius_le (d := d) (hp h) (hS.periodFeasible h)
      (hz0 h) le_rfl
  exact ⟨x, y, z, (isNPCA1Feasible_iff_periodwise d p x y z).mpr ⟨fun h ↦ (hxy h).1,
    y_nested_of_filter_eq hS
      (fun h ↦ ((isClassicPCenterFeasible_iff d _ _ _ _).mp (hxy h).1).2.2.2.2.2.1)
      fun h ↦ (hxy h).2⟩, fun h ↦ (hxy h).2, fun _ ↦ rfl⟩

/-- Existence of an optimal solution `(x, y, z)` of `(nPCA1)` attaining `npCPAOptDistSum`. -/
theorem exists_isNPCA1Optimal {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ) :
    ∃ (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ),
      IsNPCA1Optimal d p x y z ∧ ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) := by
  obtain ⟨S, hS, hSumEq⟩ := exists_nested_sumServiceRadius_eq d Finset.univ_nonempty hMono hp
    (J := Finset.univ) (by simpa using hpJ)
  obtain ⟨x, y, z, hFeas, _, hzEq⟩ := exists_isNPCA1Feasible_of_nested hd hp hS
  have hSumZ := sum_eq_of_period_maxServiceRadius hp hS hSumEq hzEq
  exact ⟨x, y, z, (isNPCA1Optimal_iff d p x y z).mpr
    ⟨hFeas, fun _ _ _ hFeas' ↦ hSumZ ▸ hFeas'.npCPAOptDistSum_le hMono hp hpJ⟩, hSumZ⟩

/-- Exactness of `(nPCA1)`: in every optimal solution `(x, y, z)`, the objective equals
`npCPAOptDistSum`, every period variable `z h` equals `maxServiceRadius d (S h) ...`, and the
induced facility family `S h = {j | y h j = 1}` is `IsNPCPAOptimal`. -/
theorem IsNPCA1Optimal.sum_eq_npCPAOptDistSum {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    {x : Fin H → ι → κ → ℝ} {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hOpt : IsNPCA1Optimal d p x y z) :
    ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) ∧
      ∃ hS : IsNestedPCenterFeasible Finset.univ p
          (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
        (∀ h, z h = maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
            ((hS.periodFeasible h).nonempty (hp h))) ∧
          IsNPCPAOptimal d Finset.univ Finset.univ_nonempty Finset.univ p hp (by simpa using hpJ)
            (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  obtain ⟨hFeas, hMin⟩ := (isNPCA1Optimal_iff d p x y z).mp hOpt
  obtain ⟨xStar, yStar, zStar, hOptStar, hSumStar⟩ := exists_isNPCA1Optimal hd hMono hp hpJ
  obtain ⟨hS, hRadLe⟩ := hFeas.nestedFeasible_and_serviceRadius_le hp
  exact optimal_exactness_of_bounds hMono hp hpJ hS hRadLe
    (hSumStar ▸ hMin xStar yStar zStar ((isNPCA1Optimal_iff d p xStar yStar zStar).mp hOptStar).1)

/-- Full `↔` characterization of `(nPCA1)` optimality via `npCPAOptDistSum`. -/
theorem isNPCA1Optimal_iff_sum_eq {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    (x : Fin H → ι → κ → ℝ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA1Optimal d p x y z ↔
      IsNPCA1Feasible d p x y z ∧
        ∑ h : Fin H, z h =
          npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
            (by simpa using hpJ) := by
  constructor
  · intro hOpt
    exact ⟨((isNPCA1Optimal_iff d p x y z).mp hOpt).1,
      (hOpt.sum_eq_npCPAOptDistSum hd hMono hp hpJ).1⟩
  · rintro ⟨hFeas, hSumEq⟩
    exact (isNPCA1Optimal_iff d p x y z).mpr
      ⟨hFeas, fun _ _ _ hFeas' ↦ hSumEq ▸ hFeas'.npCPAOptDistSum_le hMono hp hpJ⟩

private theorem npca1_lift_of_le {ι κ : Type*} [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ}
    {x : Fin H → ι → κ → ℝ} {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hFeas : IsNPCA1Feasible d p x y z) {h : Fin H} {lb : ℝ} (hLb : lb ≤ z h) (i : ι) :
    ∑ j : κ, max lb (d i j) * x h i j ≤ z h := by
  have hPer := ((isNPCA1Feasible_iff_periodwise d p x y z).mp hFeas).1 h
  rcases (isClassicPCenterFeasible_iff d (p h) (x h) (y h) (z h)).mp hPer with
    ⟨_, hAssign, _, hPush, hxBin, _, _⟩
  exact classicPCenter_lift_of_le (hxBin i) (hAssign i) (hPush i) hLb

/-- Sharp optimality-cut lifting for `(nPCA1)`: if `lb` lower-bounds `z' h` in every optimal
solution `(x', y', z')` of `(nPCA1)`, then every optimal solution `(x, y, z)` satisfies the lifted
assignment inequality `∑ j, max lb (d i j) * x h i j ≤ z h`. -/
theorem npca1_lift_of_optimal {ι κ : Type*} [Fintype κ] {d : ι → κ → ℝ} {H : ℕ}
    {p : Fin H → ℕ} (h : Fin H) {lb : ℝ}
    (hLbOpt : ∀ x' y' z', IsNPCA1Optimal d p x' y' z' → lb ≤ z' h)
    {x : Fin H → ι → κ → ℝ} {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hOpt : IsNPCA1Optimal d p x y z) (i : ι) :
    ∑ j : κ, max lb (d i j) * x h i j ≤ z h :=
  npca1_lift_of_le ((isNPCA1Optimal_iff d p x y z).mp hOpt).1 (hLbOpt x y z hOpt) i

/-- Sharp feasibility-cut lifting for `(nPCA1)`: if `lb` lower-bounds `z' h` in every feasible
solution `(x', y', z')` of `(nPCA1)`, then every feasible `(x, y, z)` satisfies the lifted
assignment inequality `∑ j, max lb (d i j) * x h i j ≤ z h`. -/
theorem npca1_lift_of_feasible_lb {ι κ : Type*} [Fintype κ] {d : ι → κ → ℝ} {H : ℕ}
    {p : Fin H → ℕ} (h : Fin H) {lb : ℝ}
    (hLbFeas : ∀ x' y' z', IsNPCA1Feasible d p x' y' z' → lb ≤ z' h)
    {x : Fin H → ι → κ → ℝ} {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hFeas : IsNPCA1Feasible d p x y z) (i : ι) :
    ∑ j : κ, max lb (d i j) * x h i j ≤ z h :=
  npca1_lift_of_le hFeas (hLbFeas x y z hFeas) i

end NPCA1

/-! ### Projected `(y, z)` formulation `(nPCA2)` -/

section NPCA2

/-- Feasibility predicate for the projected `(y, z)` MILP formulation `(nPCA2)` of the nested
$p$-center problem with sum of absolute regrets objective. -/
def IsNPCA2Feasible {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) : Prop :=
  (∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧ (∀ h i j, cutRhs (d i) (y h) j ≤ z h) ∧
    (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
    (∀ h j, IsBinary (y h j)) ∧ (∀ h, 0 ≤ z h)

theorem isNPCA2Feasible_def {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Feasible d p y z =
      ((∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧ (∀ h i j, cutRhs (d i) (y h) j ≤ z h) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h j, IsBinary (y h j)) ∧ (∀ h, 0 ≤ z h)) := by rfl

@[simp, grind =]
theorem isNPCA2Feasible_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Feasible d p y z ↔
      (∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧ (∀ h i j, cutRhs (d i) (y h) j ≤ z h) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h j, IsBinary (y h j)) ∧ (∀ h, 0 ≤ z h) := by rfl

/-- Equivalence of `IsNPCA2Feasible` with periodwise `IsProjPCenterFeasible` plus facility
nesting inequalities `y h j ≤ y (h + 1) j`. -/
theorem isNPCA2Feasible_iff_periodwise {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ}
    (p : Fin H → ℕ) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Feasible d p y z ↔
      (∀ h, IsProjPCenterFeasible d (p h) (y h) (z h)) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) := by
  rw [isNPCA2Feasible_iff]
  simp only [isProjPCenterFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun h ↦ ⟨h1 h, h2 h, h4 h, h5 h⟩, h3⟩,
    fun ⟨hP, hN⟩ ↦ ⟨fun h ↦ (hP h).1, fun h ↦ (hP h).2.1, hN, fun h ↦ (hP h).2.2.1,
      fun h ↦ (hP h).2.2.2⟩⟩

/-- For a single time period (`H = 1`), `IsNPCA2Feasible` reduces to `IsProjPCenterFeasible`. -/
theorem isNPCA2Feasible_fin_one_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ)
    (p : Fin 1 → ℕ) (y : Fin 1 → κ → ℝ) (z : Fin 1 → ℝ) :
    IsNPCA2Feasible d p y z ↔ IsProjPCenterFeasible d (p 0) (y 0) (z 0) := by
  rw [isNPCA2Feasible_iff_periodwise]
  exact ⟨fun h ↦ h.1 0, fun h0 ↦ ⟨fun h ↦ Subsingleton.elim h 0 ▸ h0, fun _ _ _ ↦ by omega⟩⟩

/-- Exact projection equivalence between `(nPCA2)` and `(nPCA1)`: `(y, z)` is `(nPCA2)`-feasible
if and only if there exist assignment variables `x` such that `(x, y, z)` is `(nPCA1)`-feasible. -/
theorem isNPCA2Feasible_iff_exists_x_isNPCA1Feasible {ι κ : Type*} [Finite ι] [Nonempty ι]
    [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Feasible d p y z ↔ ∃ x : Fin H → ι → κ → ℝ, IsNPCA1Feasible d p x y z := by
  cases nonempty_fintype ι
  rw [isNPCA2Feasible_iff_periodwise]
  constructor
  · rintro ⟨hPer, hNest⟩
    have hLift : ∀ h : Fin H, ∃ xh : ι → κ → ℝ,
        IsClassicPCenterFeasible d (p h) xh (y h) (z h) := by
      intro h
      rcases (isProjPCenterFeasible_iff d (p h) (y h) (z h)).mp (hPer h) with
        ⟨_, _, hyBin, hz0⟩
      obtain ⟨hS, hRad⟩ := (hPer h).serviceRadius_le (hp h)
      obtain ⟨xh, yh, hClassic, hFilt⟩ :=
        isClassicPCenterFeasible_of_serviceRadius_le (d := d) (hp h) hS hz0 hRad
      have hyhBin :=
        ((isClassicPCenterFeasible_iff d (p h) xh yh (z h)).mp hClassic).2.2.2.2.2.1
      have hyEq : yh = y h := by
        funext j
        rcases hyhBin j with h0 | h1
        · exact h0.trans ((hyBin j).eq_zero_of_ne_one fun hy1 ↦ by
            have hMem : j ∈ Finset.univ.filter (fun j' ↦ yh j' = 1) := by
              rw [hFilt]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy1⟩
            linarith [(Finset.mem_filter.mp hMem).2]).symm
        · have hMem : j ∈ Finset.univ.filter (fun j' ↦ y h j' = 1) := by
            rw [← hFilt]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
          exact h1.trans (Finset.mem_filter.mp hMem).2.symm
      rw [hyEq] at hClassic
      exact ⟨xh, hClassic⟩
    choose x hx using hLift
    exact ⟨x, (isNPCA1Feasible_iff_periodwise d p x y z).mpr ⟨hx, hNest⟩⟩
  · rintro ⟨x, hFeas1⟩
    obtain ⟨hPer1, hNest⟩ := (isNPCA1Feasible_iff_periodwise d p x y z).mp hFeas1
    refine ⟨fun h ↦ ?_, hNest⟩
    rcases (isClassicPCenterFeasible_iff d (p h) (x h) (y h) (z h)).mp (hPer1 h) with
      ⟨hSum, _, _, _, _, hyBin, hz0⟩
    rw [isProjPCenterFeasible_iff_serviceRadius (hp h) hyBin hSum hz0]
    exact (hPer1 h).serviceRadius_le (hp h)

/-- Optimality predicate for `(nPCA2)`: feasibility together with minimization of `∑ h, z h`. -/
def IsNPCA2Optimal {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) : Prop :=
  IsNPCA2Feasible d p y z ∧
    ∀ y' z', IsNPCA2Feasible d p y' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h

theorem isNPCA2Optimal_def {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Optimal d p y z = (IsNPCA2Feasible d p y z ∧
      ∀ y' z', IsNPCA2Feasible d p y' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h) := by rfl

@[simp, grind =]
theorem isNPCA2Optimal_iff {ι κ : Type*} [Fintype κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Optimal d p y z ↔ IsNPCA2Feasible d p y z ∧
      ∀ y' z', IsNPCA2Feasible d p y' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h := by rfl

/-- Every feasible `(y, z)` solution of `(nPCA2)` induces a nested feasible facility family
`S h = {j | y h j = 1}` with `maxServiceRadius d (S h) ... ≤ z h`. -/
theorem IsNPCA2Feasible.nestedFeasible_and_serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    {y : Fin H → κ → ℝ} {z : Fin H → ℝ} (hFeas : IsNPCA2Feasible d p y z) :
    ∃ hS : IsNestedPCenterFeasible Finset.univ p
        (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
      ∀ h, maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
        ((hS.periodFeasible h).nonempty (hp h)) ≤ z h := by
  obtain ⟨hPer, hNest⟩ := (isNPCA2Feasible_iff_periodwise d p y z).mp hFeas
  have hPerRad := fun h : Fin H ↦ (hPer h).serviceRadius_le (hp h)
  exact ⟨nestedFeasible_of_period_and_le (fun h ↦ (hPerRad h).1)
    (fun h ↦ ((isProjPCenterFeasible_iff d _ _ _).mp (hPer h)).2.2.1) hNest,
    fun h ↦ (hPerRad h).2⟩

/-- Every feasible `(y, z)` solution of `(nPCA2)` has objective `npCPAOptDistSum ≤ ∑ h, z h`. -/
theorem IsNPCA2Feasible.npCPAOptDistSum_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ Fintype.card κ) {y : Fin H → κ → ℝ} {z : Fin H → ℝ}
    (hFeas : IsNPCA2Feasible d p y z) :
    npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
        (by simpa using hpJ) ≤ ∑ h : Fin H, z h :=
  let ⟨hS, hRadLe⟩ := hFeas.nestedFeasible_and_serviceRadius_le hp
  optDistSum_le_of_rad_le hMono hp hpJ hS hRadLe

/-- Every nested feasible facility family `S` under nonnegative distances lifts to a feasible
`(nPCA2)` solution `(y, z)` attaining `z h = maxServiceRadius d (S h) ...` at every period. -/
theorem exists_isNPCA2Feasible_of_nested {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible Finset.univ p S) :
    ∃ (y : Fin H → κ → ℝ) (z : Fin H → ℝ),
      IsNPCA2Feasible d p y z ∧ (∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h) ∧
        (∀ h, z h = maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))) := by
  let z : Fin H → ℝ := fun h ↦ maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))
  have hz0 : ∀ h, 0 ≤ z h := fun h ↦ by
    dsimp [z]
    rw [maxServiceRadius_def]
    exact serviceRadius_nonneg Finset.univ_nonempty ((hS.periodFeasible h).nonempty (hp h))
      fun i _ j _ ↦ hd i j
  choose y hy using fun h : Fin H ↦
    isProjPCenterFeasible_of_serviceRadius_le (d := d) (hp h) (hS.periodFeasible h)
      (hz0 h) le_rfl
  exact ⟨y, z, (isNPCA2Feasible_iff_periodwise d p y z).mpr ⟨fun h ↦ (hy h).1,
    y_nested_of_filter_eq hS
      (fun h ↦ ((isProjPCenterFeasible_iff d _ _ _).mp (hy h).1).2.2.1)
      fun h ↦ (hy h).2⟩, fun h ↦ (hy h).2, fun _ ↦ rfl⟩

/-- Existence of an optimal solution `(y, z)` of `(nPCA2)` attaining `npCPAOptDistSum`. -/
theorem exists_isNPCA2Optimal {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ) :
    ∃ (y : Fin H → κ → ℝ) (z : Fin H → ℝ),
      IsNPCA2Optimal d p y z ∧ ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) := by
  obtain ⟨S, hS, hSumEq⟩ := exists_nested_sumServiceRadius_eq d Finset.univ_nonempty hMono hp
    (J := Finset.univ) (by simpa using hpJ)
  obtain ⟨y, z, hFeas, _, hzEq⟩ := exists_isNPCA2Feasible_of_nested hd hp hS
  have hSumZ := sum_eq_of_period_maxServiceRadius hp hS hSumEq hzEq
  exact ⟨y, z, (isNPCA2Optimal_iff d p y z).mpr
    ⟨hFeas, fun _ _ hFeas' ↦ hSumZ ▸ hFeas'.npCPAOptDistSum_le hMono hp hpJ⟩, hSumZ⟩

/-- Exactness of `(nPCA2)`: in every optimal solution `(y, z)`, the objective equals
`npCPAOptDistSum`, every period variable `z h` equals `maxServiceRadius d (S h) ...`, and the
induced facility family `S h = {j | y h j = 1}` is `IsNPCPAOptimal`. -/
theorem IsNPCA2Optimal.sum_eq_npCPAOptDistSum {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    {y : Fin H → κ → ℝ} {z : Fin H → ℝ} (hOpt : IsNPCA2Optimal d p y z) :
    ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) ∧
      ∃ hS : IsNestedPCenterFeasible Finset.univ p
          (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
        (∀ h, z h = maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
            ((hS.periodFeasible h).nonempty (hp h))) ∧
          IsNPCPAOptimal d Finset.univ Finset.univ_nonempty Finset.univ p hp (by simpa using hpJ)
            (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  obtain ⟨hFeas, hMin⟩ := (isNPCA2Optimal_iff d p y z).mp hOpt
  obtain ⟨yStar, zStar, hOptStar, hSumStar⟩ := exists_isNPCA2Optimal hd hMono hp hpJ
  obtain ⟨hS, hRadLe⟩ := hFeas.nestedFeasible_and_serviceRadius_le hp
  exact optimal_exactness_of_bounds hMono hp hpJ hS hRadLe
    (hSumStar ▸ hMin yStar zStar ((isNPCA2Optimal_iff d p yStar zStar).mp hOptStar).1)

/-- Full `↔` characterization of `(nPCA2)` optimality via `npCPAOptDistSum`. -/
theorem isNPCA2Optimal_iff_sum_eq {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    IsNPCA2Optimal d p y z ↔
      IsNPCA2Feasible d p y z ∧
        ∑ h : Fin H, z h =
          npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
            (by simpa using hpJ) := by
  constructor
  · intro hOpt
    exact ⟨((isNPCA2Optimal_iff d p y z).mp hOpt).1,
      (hOpt.sum_eq_npCPAOptDistSum hd hMono hp hpJ).1⟩
  · rintro ⟨hFeas, hSumEq⟩
    exact (isNPCA2Optimal_iff d p y z).mpr
      ⟨hFeas, fun _ _ hFeas' ↦ hSumEq ▸ hFeas'.npCPAOptDistSum_le hMono hp hpJ⟩

private theorem projPCenter_lift_of_le {ι κ : Type*} [Fintype κ] {d : ι → κ → ℝ} {p : ℕ}
    (hp : 0 < p) {y : κ → ℝ} {lb z : ℝ} (hPer : IsProjPCenterFeasible d p y z) (hLb : lb ≤ z)
    (i : ι) (j : κ) :
    max lb (d i j) - ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
      (max lb (d i j) - max lb (d i j')) * y j' ≤ z := by
  rcases (isProjPCenterFeasible_iff d p y z).mp hPer with ⟨hSum, hCut, hyBin, _⟩
  have hSn := ((isPCenterFeasible_iff Finset.univ p _).mpr
    ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq hyBin hSum⟩).nonempty hp
  have hRad : maxServiceRadius (fun (_ : Unit) ↦ d i)
      (Finset.univ.filter (fun j' ↦ y j' = 1)) hSn ≤ z :=
    (forall_cutRhs_le_iff_maxServiceRadius_le (ι := Unit) (c := fun _ ↦ d i) hyBin hSn).mp
      fun _ ↦ hCut i
  have hLifted := (forall_lifted_cutRhs_le_iff (ι := Unit) (d := fun _ ↦ d i) (lb := lb)
    hyBin hSn).mpr ⟨hLb, hRad⟩ () j
  rwa [cutRhs_max_left] at hLifted

/-- Sharp optimality-cut lifting for `(nPCA2)` (with the summation subscript repaired from `y h j`
to `y h j'`): if `lb` lower-bounds `z' h` in every optimal solution `(y', z')` of `(nPCA2)`, then
every optimal solution `(y, z)` satisfies the lifted projected cut. -/
theorem npca2_lift_of_optimal {ι κ : Type*} [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ}
    (hp : ∀ h, 0 < p h) (h : Fin H) {lb : ℝ}
    (hLbOpt : ∀ y' z', IsNPCA2Optimal d p y' z' → lb ≤ z' h)
    {y : Fin H → κ → ℝ} {z : Fin H → ℝ} (hOpt : IsNPCA2Optimal d p y z) (i : ι) (j : κ) :
    max lb (d i j) - ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
      (max lb (d i j) - max lb (d i j')) * y h j' ≤ z h :=
  projPCenter_lift_of_le (hp h)
    (((isNPCA2Feasible_iff_periodwise d p y z).mp ((isNPCA2Optimal_iff d p y z).mp hOpt).1).1 h)
    (hLbOpt y z hOpt) i j

/-- Sharp feasibility-cut lifting for `(nPCA2)` (with repaired summation subscript `y h j'`): if
`lb` lower-bounds `z' h` in every feasible solution `(y', z')` of `(nPCA2)`, then every feasible
solution `(y, z)` satisfies the lifted projected cut. -/
theorem npca2_lift_of_feasible_lb {ι κ : Type*} [Fintype κ] {d : ι → κ → ℝ} {H : ℕ}
    {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (h : Fin H) {lb : ℝ}
    (hLbFeas : ∀ y' z', IsNPCA2Feasible d p y' z' → lb ≤ z' h)
    {y : Fin H → κ → ℝ} {z : Fin H → ℝ} (hFeas : IsNPCA2Feasible d p y z) (i : ι) (j : κ) :
    max lb (d i j) - ∑ j' ∈ @Finset.univ κ _ |>.filter (fun j' ↦ d i j' < d i j),
      (max lb (d i j) - max lb (d i j')) * y h j' ≤ z h :=
  projPCenter_lift_of_le (hp h) (((isNPCA2Feasible_iff_periodwise d p y z).mp hFeas).1 h)
    (hLbFeas y z hFeas) i j

end NPCA2

/-! ### Distance-level `(y, u, z)` formulation `(nPCA3)` and variable fixing -/

section NPCA3

/-- Feasibility predicate for the distance-level `(y, u, z)` MILP formulation `(nPCA3)` of the
nested $p$-center problem with sum of absolute regrets objective, with facility nesting
`y h j ≤ y (h + 1) j` oriented consistently with non-decreasing facility budgets. -/
def IsNPCA3Feasible {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) : Prop :=
  (∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧
    (∀ h, prevDist d Finset.univ Finset.univ
        ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
      ∑ k, (distOrderEmb d Finset.univ Finset.univ k -
        prevDist d Finset.univ Finset.univ k) * u h k ≤ z h) ∧
    (∀ h i k, (k ∈ custDistIndices d Finset.univ Finset.univ i ∨
        k.1 + 1 = (distFinset d Finset.univ Finset.univ).card) →
      1 ≤ u h k + ∑ j ∈ @Finset.univ κ _ |>.filter
        (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y h j) ∧
    (∀ h k (hNext : k.1 + 1 < (distFinset d Finset.univ Finset.univ).card),
      u h ⟨k.1 + 1, hNext⟩ ≤ u h k) ∧
    (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
    (∀ h j, IsBinary (y h j)) ∧ (∀ h k, IsBinary (u h k))

theorem isNPCA3Feasible_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) :
    IsNPCA3Feasible d p y u z =
      ((∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧
        (∀ h, prevDist d Finset.univ Finset.univ
            ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
          ∑ k, (distOrderEmb d Finset.univ Finset.univ k -
            prevDist d Finset.univ Finset.univ k) * u h k ≤ z h) ∧
        (∀ h i k, (k ∈ custDistIndices d Finset.univ Finset.univ i ∨
            k.1 + 1 = (distFinset d Finset.univ Finset.univ).card) →
          1 ≤ u h k + ∑ j ∈ @Finset.univ κ _ |>.filter
            (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y h j) ∧
        (∀ h k (hNext : k.1 + 1 < (distFinset d Finset.univ Finset.univ).card),
          u h ⟨k.1 + 1, hNext⟩ ≤ u h k) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h j, IsBinary (y h j)) ∧ (∀ h k, IsBinary (u h k))) := by rfl

@[simp, grind =]
theorem isNPCA3Feasible_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) :
    IsNPCA3Feasible d p y u z ↔
      (∀ h, ∑ j : κ, y h j = (p h : ℝ)) ∧
        (∀ h, prevDist d Finset.univ Finset.univ
            ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
          ∑ k, (distOrderEmb d Finset.univ Finset.univ k -
            prevDist d Finset.univ Finset.univ k) * u h k ≤ z h) ∧
        (∀ h i k, (k ∈ custDistIndices d Finset.univ Finset.univ i ∨
            k.1 + 1 = (distFinset d Finset.univ Finset.univ).card) →
          1 ≤ u h k + ∑ j ∈ @Finset.univ κ _ |>.filter
            (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y h j) ∧
        (∀ h k (hNext : k.1 + 1 < (distFinset d Finset.univ Finset.univ).card),
          u h ⟨k.1 + 1, hNext⟩ ≤ u h k) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) ∧
        (∀ h j, IsBinary (y h j)) ∧ (∀ h k, IsBinary (u h k)) := by rfl

/-- Equivalence of `IsNPCA3Feasible` with periodwise `IsElloumiPCenterFeasible` plus facility
nesting inequalities `y h j ≤ y (h + 1) j`. -/
theorem isNPCA3Feasible_iff_periodwise {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) :
    IsNPCA3Feasible d p y u z ↔
      (∀ h, IsElloumiPCenterFeasible d (p h) (y h) (u h) (z h)) ∧
        (∀ h (hNext : h.1 + 1 < H) j, y h j ≤ y ⟨h.1 + 1, hNext⟩ j) := by
  rw [isNPCA3Feasible_iff]
  simp only [isElloumiPCenterFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
      ⟨fun h ↦ ⟨h1 h, h2 h, h3 h, h4 h, h6 h, h7 h⟩, h5⟩,
    fun ⟨hP, hN⟩ ↦ ⟨fun h ↦ (hP h).1, fun h ↦ (hP h).2.1, fun h ↦ (hP h).2.2.1,
      fun h ↦ (hP h).2.2.2.1, hN, fun h ↦ (hP h).2.2.2.2.1, fun h ↦ (hP h).2.2.2.2.2⟩⟩

/-- For a single period (`H = 1`), `IsNPCA3Feasible` reduces to `IsElloumiPCenterFeasible`. -/
theorem isNPCA3Feasible_fin_one_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (d : ι → κ → ℝ) (p : Fin 1 → ℕ) (y : Fin 1 → κ → ℝ)
    (u : Fin 1 → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin 1 → ℝ) :
    IsNPCA3Feasible d p y u z ↔ IsElloumiPCenterFeasible d (p 0) (y 0) (u 0) (z 0) := by
  rw [isNPCA3Feasible_iff_periodwise]
  exact ⟨fun h ↦ h.1 0, fun h0 ↦ ⟨fun h ↦ Subsingleton.elim h 0 ▸ h0, fun _ _ _ ↦ by omega⟩⟩

/-- Exact `u`-projection equivalence between `(nPCA3)` and `(nPCA2)` under nonnegative distances
and positive budgets: `(∃ u, IsNPCA3Feasible d p y u z)` holds iff `IsNPCA2Feasible d p y z`. -/
theorem exists_u_isNPCA3Feasible_iff_isNPCA2Feasible {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ}
    {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (y : Fin H → κ → ℝ) (z : Fin H → ℝ) :
    (∃ u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ,
        IsNPCA3Feasible d p y u z) ↔
      IsNPCA2Feasible d p y z := by
  rw [isNPCA2Feasible_iff_periodwise]
  constructor
  · rintro ⟨u, hFeas3⟩
    obtain ⟨hPer3, hNest⟩ := (isNPCA3Feasible_iff_periodwise d p y u z).mp hFeas3
    refine ⟨fun h ↦ ?_, hNest⟩
    rcases (isElloumiPCenterFeasible_iff d (p h) (y h) (u h) (z h)).mp (hPer3 h) with
      ⟨hSum, _, _, _, hyBin, _⟩
    have hz0 : 0 ≤ z h := (hPer3 h).z_nonneg hd
    rw [isProjPCenterFeasible_iff_serviceRadius (hp h) hyBin hSum hz0]
    exact (hPer3 h).serviceRadius_le hd (hp h)
  · rintro ⟨hPer2, hNest⟩
    have hLift : ∀ h : Fin H,
        ∃ uh : Fin (distFinset d Finset.univ Finset.univ).card → ℝ,
          IsElloumiPCenterFeasible d (p h) (y h) uh (z h) := by
      intro h
      rcases (isProjPCenterFeasible_iff d (p h) (y h) (z h)).mp (hPer2 h) with
        ⟨hSum, _, hyBin, _⟩
      rw [exists_u_isElloumiPCenterFeasible_iff hd (hp h) hyBin hSum]
      exact (hPer2 h).serviceRadius_le (hp h)
    choose u hu using hLift
    exact ⟨u, (isNPCA3Feasible_iff_periodwise d p y u z).mpr ⟨hu, hNest⟩⟩

/-- Optimality predicate for `(nPCA3)`: feasibility together with minimization of `∑ h, z h`. -/
def IsNPCA3Optimal {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) : Prop :=
  IsNPCA3Feasible d p y u z ∧
    ∀ y' u' z', IsNPCA3Feasible d p y' u' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h

theorem isNPCA3Optimal_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) :
    IsNPCA3Optimal d p y u z = (IsNPCA3Feasible d p y u z ∧
      ∀ y' u' z', IsNPCA3Feasible d p y' u' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h) := by rfl

@[simp, grind =]
theorem isNPCA3Optimal_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} (p : Fin H → ℕ) (y : Fin H → κ → ℝ)
    (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin H → ℝ) :
    IsNPCA3Optimal d p y u z ↔ IsNPCA3Feasible d p y u z ∧
      ∀ y' u' z', IsNPCA3Feasible d p y' u' z' → ∑ h : Fin H, z h ≤ ∑ h : Fin H, z' h := by rfl

/-- Every feasible `(y, u, z)` solution of `(nPCA3)` under nonnegative distances induces a nested
feasible facility family `S h = {j | y h j = 1}` with `maxServiceRadius d (S h) ... ≤ z h`. -/
theorem IsNPCA3Feasible.nestedFeasible_and_serviceRadius_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ}
    {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) {y : Fin H → κ → ℝ}
    {u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ} {z : Fin H → ℝ}
    (hFeas : IsNPCA3Feasible d p y u z) :
    ∃ hS : IsNestedPCenterFeasible Finset.univ p
        (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
      ∀ h, maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
        ((hS.periodFeasible h).nonempty (hp h)) ≤ z h := by
  obtain ⟨hPer, hyNest⟩ := (isNPCA3Feasible_iff_periodwise d p y u z).mp hFeas
  have hPerRad := fun h : Fin H ↦ (hPer h).serviceRadius_le hd (hp h)
  exact ⟨nestedFeasible_of_period_and_le (fun h ↦ (hPerRad h).1)
    (fun h ↦ ((isElloumiPCenterFeasible_iff d _ _ _ _).mp (hPer h)).2.2.2.2.1) hyNest,
    fun h ↦ (hPerRad h).2⟩

/-- Every feasible `(y, u, z)` solution of `(nPCA3)` under nonnegative distances satisfies
`npCPAOptDistSum ≤ ∑ h, z h`. -/
theorem IsNPCA3Feasible.npCPAOptDistSum_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ}
    (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    {y : Fin H → κ → ℝ} {u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ}
    {z : Fin H → ℝ} (hFeas : IsNPCA3Feasible d p y u z) :
    npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
        (by simpa using hpJ) ≤ ∑ h : Fin H, z h :=
  let ⟨hS, hRadLe⟩ := hFeas.nestedFeasible_and_serviceRadius_le hd hp
  optDistSum_le_of_rad_le hMono hp hpJ hS hRadLe

/-- Every nested feasible facility family `S` lifts to a feasible `(nPCA3)` solution `(y, u, z)`
attaining `z h = maxServiceRadius d (S h) ...` at every period. -/
theorem exists_isNPCA3Feasible_of_nested {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (d : ι → κ → ℝ) {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible Finset.univ p S) :
    ∃ (y : Fin H → κ → ℝ) (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ)
      (z : Fin H → ℝ), IsNPCA3Feasible d p y u z ∧
        (∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h) ∧
        (∀ h, z h = maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))) := by
  classical
  let y : Fin H → κ → ℝ := fun h j ↦ if j ∈ S h then 1 else 0
  let z : Fin H → ℝ := fun h ↦ maxServiceRadius d (S h) ((hS.periodFeasible h).nonempty (hp h))
  have hyBin : ∀ h j, IsBinary (y h j) := fun h j ↦ isBinary_ite (j ∈ S h)
  have hFilt : ∀ h, Finset.univ.filter (fun j ↦ y h j = 1) = S h := fun h ↦ by
    ext j
    simp [y]
  have hSumY : ∀ h, ∑ j : κ, y h j = (p h : ℝ) := fun h ↦ by
    rw [sum_eq_card_filter_of_binary (hyBin h), hFilt h, (hS.periodFeasible h).card_eq]
  have hFeasFilt : ∀ h,
      IsPCenterFeasible Finset.univ (p h) (Finset.univ.filter (fun j ↦ y h j = 1)) := fun h ↦ by
    rw [hFilt h]
    exact hS.periodFeasible h
  have hLift : ∀ h : Fin H, ∃ uh, IsElloumiPCenterFeasible d (p h) (y h) uh (z h) := fun h ↦ by
    obtain ⟨uh, huh, _⟩ := isElloumiPCenterFeasible_of_serviceRadius_le (d := d) (hp h) (hyBin h)
      (hSumY h) (hFeasFilt h) (z := z h) (by
        dsimp [z]
        rw [maxServiceRadius_def, maxServiceRadius_def,
          serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty
            ((hFeasFilt h).nonempty (hp h)) ((hS.periodFeasible h).nonempty (hp h)) (hFilt h)])
    exact ⟨uh, huh⟩
  choose u hu using hLift
  exact ⟨y, u, z, (isNPCA3Feasible_iff_periodwise d p y u z).mpr
    ⟨hu, y_nested_of_filter_eq hS hyBin hFilt⟩, hFilt, fun _ ↦ rfl⟩

/-- Existence of an optimal solution `(y, u, z)` of `(nPCA3)` attaining `npCPAOptDistSum`. -/
theorem exists_isNPCA3Optimal {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ) :
    ∃ (y : Fin H → κ → ℝ) (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ)
      (z : Fin H → ℝ), IsNPCA3Optimal d p y u z ∧ ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) := by
  obtain ⟨S, hS, hSumEq⟩ := exists_nested_sumServiceRadius_eq d Finset.univ_nonempty hMono hp
    (J := Finset.univ) (by simpa using hpJ)
  obtain ⟨y, u, z, hFeas, _, hzEq⟩ := exists_isNPCA3Feasible_of_nested d hp hS
  have hSumZ := sum_eq_of_period_maxServiceRadius hp hS hSumEq hzEq
  exact ⟨y, u, z, (isNPCA3Optimal_iff d p y u z).mpr
    ⟨hFeas, fun _ _ _ hFeas' ↦ hSumZ ▸ hFeas'.npCPAOptDistSum_le hd hMono hp hpJ⟩, hSumZ⟩

/-- Exactness of `(nPCA3)`: in every optimal solution `(y, u, z)` under nonnegative distances,
`∑ h, z h = npCPAOptDistSum`, every period variable `z h` equals `maxServiceRadius d (S h) ...`,
and `S h = {j | y h j = 1}` is `IsNPCPAOptimal`. -/
theorem IsNPCA3Optimal.sum_eq_npCPAOptDistSum {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ}
    (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    {y : Fin H → κ → ℝ} {u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ}
    {z : Fin H → ℝ} (hOpt : IsNPCA3Optimal d p y u z) :
    ∑ h : Fin H, z h =
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
          (by simpa using hpJ) ∧
      ∃ hS : IsNestedPCenterFeasible Finset.univ p
          (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)),
        (∀ h, z h = maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
            ((hS.periodFeasible h).nonempty (hp h))) ∧
          IsNPCPAOptimal d Finset.univ Finset.univ_nonempty Finset.univ p hp (by simpa using hpJ)
            (fun h ↦ Finset.univ.filter (fun j ↦ y h j = 1)) := by
  obtain ⟨hFeas, hMin⟩ := (isNPCA3Optimal_iff d p y u z).mp hOpt
  obtain ⟨yStar, uStar, zStar, hOptStar, hSumStar⟩ := exists_isNPCA3Optimal hd hMono hp hpJ
  obtain ⟨hS, hRadLe⟩ := hFeas.nestedFeasible_and_serviceRadius_le hd hp
  exact optimal_exactness_of_bounds hMono hp hpJ hS hRadLe
    (hSumStar ▸ hMin yStar uStar zStar
      ((isNPCA3Optimal_iff d p yStar uStar zStar).mp hOptStar).1)

/-- Full `↔` characterization of `(nPCA3)` optimality via `npCPAOptDistSum`. -/
theorem isNPCA3Optimal_iff_sum_eq {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ}
    (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    (y : Fin H → κ → ℝ) (u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ)
    (z : Fin H → ℝ) :
    IsNPCA3Optimal d p y u z ↔
      IsNPCA3Feasible d p y u z ∧
        ∑ h : Fin H, z h =
          npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ p hMono hp
            (by simpa using hpJ) := by
  constructor
  · intro hOpt
    exact ⟨((isNPCA3Optimal_iff d p y u z).mp hOpt).1,
      (hOpt.sum_eq_npCPAOptDistSum hd hMono hp hpJ).1⟩
  · rintro ⟨hFeas, hSumEq⟩
    exact (isNPCA3Optimal_iff d p y u z).mpr
      ⟨hFeas, fun _ _ _ hFeas' ↦ hSumEq ▸ hFeas'.npCPAOptDistSum_le hd hMono hp hpJ⟩

/-- Lower-bound variable fixing in `(nPCA3)`: for any optimal solution `(y, u, z)` under
nonnegative distances with `lb ≤ z h`, every distance index `k` with `D k ≤ lb` has `u h k = 1`,
and the smallest distance index `k'` satisfying `lb ≤ D k'` also has `u h k' = 1`. -/
theorem npca3_u_eq_one_of_le_lb {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    {y : Fin H → κ → ℝ} {u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ}
    {z : Fin H → ℝ} (hOpt : IsNPCA3Optimal d p y u z) (h : Fin H) {lb : ℝ} (hLb : lb ≤ z h) :
    (∀ k, distOrderEmb d Finset.univ Finset.univ k ≤ lb → u h k = 1) ∧
      (∀ k', (∀ k, lb ≤ distOrderEmb d Finset.univ Finset.univ k → k' ≤ k) → u h k' = 1) := by
  classical
  obtain ⟨_, hS, hzEq, _⟩ := hOpt.sum_eq_npCPAOptDistSum hd hMono hp hpJ
  have hPer := ((isNPCA3Feasible_iff_periodwise d p y u z).mp
    ((isNPCA3Optimal_iff d p y u z).mp hOpt).1).1 h
  have hSh := hS.periodFeasible h
  have hLbRad : lb ≤ maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
      (hSh.nonempty (hp h)) := hzEq h ▸ hLb
  refine ⟨fun k hk ↦ hPer.u_eq_one_of_le_serviceRadius (hp h) hSh (le_trans hk hLbRad),
    fun k' hk'Min ↦ ?_⟩
  obtain ⟨kStar, hkStar⟩ := exists_distOrderEmb_eq_serviceRadius d Finset.univ_nonempty
    (hSh.nonempty (hp h)) (Finset.subset_univ _)
  have hkStarGe : lb ≤ distOrderEmb d Finset.univ Finset.univ kStar := by
    rw [hkStar, ← maxServiceRadius_def]
    exact hLbRad
  have hk'Le : distOrderEmb d Finset.univ Finset.univ k' ≤
      maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1)) (hSh.nonempty (hp h)) := by
    rw [maxServiceRadius_def, ← hkStar]
    exact (distOrderEmb_strictMono d Finset.univ Finset.univ).monotone (hk'Min kStar hkStarGe)
  exact hPer.u_eq_one_of_le_serviceRadius (hp h) hSh hk'Le

/-- Upper-bound variable fixing in `(nPCA3)`: given any optimal solution `(y, u, z)` under
nonnegative distances and periodwise upper bounds `z h ≤ ub h`, zeroing `u h k` for every `k` with
`ub h < D k` preserves both `(nPCA3)` feasibility and `(nPCA3)` optimality. -/
theorem npca3_truncate_above_ub_optimal {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ}
    (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ Fintype.card κ)
    {y : Fin H → κ → ℝ} {u : Fin H → Fin (distFinset d Finset.univ Finset.univ).card → ℝ}
    {z ub : Fin H → ℝ} (hOpt : IsNPCA3Optimal d p y u z) (hUb : ∀ h, z h ≤ ub h) :
    IsNPCA3Optimal d p y
      (fun h k ↦ if distOrderEmb d Finset.univ Finset.univ k ≤ ub h then u h k else 0) z := by
  classical
  obtain ⟨_, hS, hzEq, _⟩ := hOpt.sum_eq_npCPAOptDistSum hd hMono hp hpJ
  obtain ⟨hFeas, hMin⟩ := (isNPCA3Optimal_iff d p y u z).mp hOpt
  obtain ⟨hPer, hyNest⟩ := (isNPCA3Feasible_iff_periodwise d p y u z).mp hFeas
  let D := distOrderEmb d Finset.univ Finset.univ
  let u' := fun (h : Fin H) k ↦ if D k ≤ ub h then u h k else 0
  refine (isNPCA3Optimal_iff d p y u' z).mpr ⟨(isNPCA3Feasible_iff_periodwise d p y u' z).mpr
    ⟨fun h ↦ ?_, hyNest⟩, hMin⟩
  rcases (isElloumiPCenterFeasible_iff d (p h) (y h) (u h) (z h)).mp (hPer h) with
    ⟨hCard, hPush, hCov, huNest, hyBin, huBin⟩
  have hu'Bin : ∀ k, IsBinary (u' h k) := fun k ↦ by
    dsimp [u']
    split_ifs
    · exact huBin k
    · exact isBinary_zero
  refine (isElloumiPCenterFeasible_iff d (p h) (y h) (u' h) (z h)).mpr
    ⟨hCard, ?_, ?_, ?_, hyBin, hu'Bin⟩
  · refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      ?_ (sub_nonneg.mpr (prevDist_le_distOrderEmb (fun i _ j _ ↦ hd i j) k)))) hPush
    dsimp [u']
    split_ifs
    · exact le_rfl
    · exact (huBin k).nonneg
  · intro i k hkCond
    dsimp [u']
    split_ifs with hkLe
    · exact hCov i k hkCond
    · have hRadLt : maxServiceRadius d (Finset.univ.filter (fun j ↦ y h j = 1))
          ((hS.periodFeasible h).nonempty (hp h)) < D k :=
        lt_of_le_of_lt (hzEq h ▸ hUb h) (lt_of_not_ge hkLe)
      obtain ⟨j₀, hj₀, hj₀Le⟩ := (serviceRadius_le_iff Finset.univ_nonempty
        ((hS.periodFeasible h).nonempty (hp h))).mp
        (maxServiceRadius_def d _ _).symm.le i (Finset.mem_univ i)
      rw [zero_add, ← (Finset.mem_filter.mp hj₀).2]
      exact Finset.single_le_sum (fun j _ ↦ (hyBin j).nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_of_le_of_lt hj₀Le hRadLt⟩)
  · intro k hNext
    dsimp [u']
    split_ifs with h1 h2 h2
    · exact huNest k hNext
    · exact absurd (le_trans ((distOrderEmb_strictMono d Finset.univ Finset.univ).monotone
        (Fin.mk_le_mk.mpr (by omega))) h1) h2
    · exact (huBin k).nonneg
    · exact le_rfl

/-- Sharp reduced-constraint and adapted-objective characterization under distance-level variable
fixing: when `u k = 1` for `k < k'` and `u k = 0` for `k'' < k` (`k' ≤ k''`), covering and
monotonicity hold automatically on the lower fixed region, covering on the upper fixed region
reduces to `1 ≤ ∑_{d i j < D k} y j`, and the distance-level objective push reduces to
`prevDist k' + ∑_{k ∈ [k', k'']} (D k - prevDist k) * u k ≤ z` (and to
`D k' + ∑_{k ∈ (k', k'']} (D k - prevDist k) * u k ≤ z` whenever `u k' = 1`). -/
theorem npca3_prop9_fixed_constraints_and_objective {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (d : ι → κ → ℝ) {y : κ → ℝ} (hyBin : ∀ j, IsBinary (y j))
    {u : Fin (distFinset d Finset.univ Finset.univ).card → ℝ} (huBin : ∀ k, IsBinary (u k))
    {k' k'' : Fin (distFinset d Finset.univ Finset.univ).card} (hk'k'' : k' ≤ k'')
    (huOne : ∀ k, k < k' → u k = 1) (huZero : ∀ k, k'' < k → u k = 0) (z : ℝ) :
    (∀ i k, k < k' → 1 ≤ u k + ∑ j ∈ @Finset.univ κ _ |>.filter
        (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y j) ∧
    (∀ k (hNext : k.1 + 1 < (distFinset d Finset.univ Finset.univ).card),
      (k < k' ∨ k'' < ⟨k.1 + 1, hNext⟩) → u ⟨k.1 + 1, hNext⟩ ≤ u k) ∧
    (∀ i k, k'' < k → (1 ≤ u k + ∑ j ∈ @Finset.univ κ _ |>.filter
          (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y j ↔
        1 ≤ ∑ j ∈ @Finset.univ κ _ |>.filter
          (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y j)) ∧
    ((prevDist d Finset.univ Finset.univ
          ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
        ∑ k, (distOrderEmb d Finset.univ Finset.univ k -
          prevDist d Finset.univ Finset.univ k) * u k ≤ z) ↔
      (prevDist d Finset.univ Finset.univ k' + ∑ k ∈ Finset.Icc k' k'',
        (distOrderEmb d Finset.univ Finset.univ k -
          prevDist d Finset.univ Finset.univ k) * u k ≤ z)) ∧
    (u k' = 1 → ((prevDist d Finset.univ Finset.univ
          ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
        ∑ k, (distOrderEmb d Finset.univ Finset.univ k -
          prevDist d Finset.univ Finset.univ k) * u k ≤ z) ↔
      (distOrderEmb d Finset.univ Finset.univ k' + ∑ k ∈ Finset.Ioc k' k'',
        (distOrderEmb d Finset.univ Finset.univ k -
          prevDist d Finset.univ Finset.univ k) * u k ≤ z))) := by
  let D := distOrderEmb d Finset.univ Finset.univ
  let P := prevDist d Finset.univ Finset.univ
  let zeroK : Fin (distFinset d Finset.univ Finset.univ).card :=
    ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩
  have hObjEq : P zeroK + ∑ k, (D k - P k) * u k =
      P k' + ∑ k ∈ Finset.Icc k' k'', (D k - P k) * u k := by
    have hSplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k < k')
      (fun k ↦ (D k - P k) * u k)).symm
    have hSplit2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k ↦ ¬ k < k')) (fun k ↦ k ≤ k'')
      (fun k ↦ (D k - P k) * u k)).symm
    have hMid : (Finset.univ.filter (fun k ↦ ¬ k < k')).filter (fun k ↦ k ≤ k'') =
        Finset.Icc k' k'' := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, not_lt]
    have hHiZero : ∑ k ∈ (Finset.univ.filter (fun k ↦ ¬ k < k')).filter (fun k ↦ ¬ k ≤ k''),
        (D k - P k) * u k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [huZero k (lt_of_not_ge (Finset.mem_filter.mp hk).2), mul_zero]
    have hLoEq : P zeroK + ∑ k ∈ Finset.univ.filter (fun k ↦ k < k'), (D k - P k) * u k =
        P k' := by
      by_cases hk0 : k'.1 = 0
      · have hkEq0 : k' = zeroK := Fin.ext hk0
        subst hkEq0
        have hEmp : Finset.univ.filter (fun k ↦ k < zeroK) = ∅ := by
          ext k
          simp [zeroK, Fin.lt_def]
        rw [hEmp, Finset.sum_empty, add_zero]
      · have hk'Lt := k'.isLt
        let prevK : Fin (distFinset d Finset.univ Finset.univ).card := ⟨k'.1 - 1, by omega⟩
        have hFiltIcc : Finset.univ.filter (fun k ↦ k < k') = Finset.Icc zeroK prevK := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
            Fin.lt_def, Fin.le_def, zeroK, prevK]
          omega
        have hSumIcc : ∑ k ∈ Finset.univ.filter (fun k ↦ k < k'), (D k - P k) * u k =
            ∑ k ∈ Finset.Icc zeroK prevK, (D k - P k) := by
          rw [hFiltIcc]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkLe := Fin.le_def.mp (Finset.mem_Icc.mp hk).2
          dsimp [prevK] at hkLe
          rw [huOne k (Fin.lt_def.mpr (by omega)), mul_one]
        rw [hSumIcc, prevDist_add_sum_sub_eq_distOrderEmb d Finset.univ Finset.univ
          (Fin.mk_le_mk.mpr (by omega))]
        simp [P, prevDist_def, hk0]
    rw [hSplit1, hSplit2, hMid, hHiZero, add_zero, ← add_assoc, hLoEq]
  refine ⟨fun i k hk ↦ ?_, fun k hNext hDisj ↦ ?_, fun i k hk ↦ ?_, by rw [hObjEq],
    fun huk'1 ↦ ?_⟩
  · rw [huOne k hk]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.filter (fun j ↦ d i j < D k)) ↦
      (hyBin j).nonneg]
  · rcases hDisj with hkLt | hkGt
    · rw [huOne k hkLt]
      exact (huBin ⟨k.1 + 1, hNext⟩).le_one
    · rw [huZero ⟨k.1 + 1, hNext⟩ hkGt]
      exact (huBin k).nonneg
  · rw [huZero k hk, zero_add]
  · rw [hObjEq]
    have hIccSplit : Finset.Icc k' k'' = insert k' (Finset.Ioc k' k'') := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc, Fin.ext_iff,
        Fin.le_def, Fin.lt_def]
      have := Fin.le_def.mp hk'k''
      omega
    rw [hIccSplit, Finset.sum_insert (by simp), huk'1, mul_one]
    have hId : P k' + ((D k' - P k') + ∑ k ∈ Finset.Ioc k' k'', (D k - P k) * u k) =
        D k' + ∑ k ∈ Finset.Ioc k' k'', (D k - P k) * u k := by ring
    rw [hId]

end NPCA3

end Papers.arxiv_2409_11346
