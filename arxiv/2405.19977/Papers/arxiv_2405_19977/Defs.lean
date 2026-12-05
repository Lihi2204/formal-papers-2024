module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions for Consistent Submodular Maximization

This module formalizes the problem setup and core submodular helper inequalities from Sections 1
and 2 (`sec:intro`, `sec:preliminaries`) of Paul Dütting, Federico Fusco, Silvio Lattanzi,
Ashkan Norouzi-Fard, and Morteza Zadimoghaddam, *Consistent Submodular Maximization*
(`arXiv:2405.19977`).

We reuse `Cslib.Algorithms.Lean.Submodular.IsSubmodular`,
`Cslib.Algorithms.Lean.Submodular.marginalGain`, and `Cslib.Streaming.Algorithm` directly from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_2405_19977.marginalGainSet`: set-level marginal gain `f (X ∪ Y) - f Y`.
* `Papers.arxiv_2405_19977.feasibleSets`, `Papers.arxiv_2405_19977.optValue`: feasible
  cardinality-constrained subsets and exact optimal value `f (OPT_t)` on a finite ground set.
* `Papers.arxiv_2405_19977.IsFeasibleOn`, `Papers.arxiv_2405_19977.IsOnlineFeasible`:
  cardinality and prefix-support feasibility.
* `Papers.arxiv_2405_19977.IsConsistentOn`, `Papers.arxiv_2405_19977.IsStepConsistent`:
  `C`-consistency (`|S_t \ S_{t-1}| ≤ C`).
* `Papers.arxiv_2405_19977.IsApproxOn`: `α`-approximation across every prefix of a stream.

## Main results

* `Papers.arxiv_2405_19977.sum_marginalGain_erase_le`: submodular averaging inequality
  `∑ x ∈ S, f(x | S \ {x}) ≤ f S`.
* `Papers.arxiv_2405_19977.exists_marginalGain_erase_le_div`: existence of a low-marginal
  element `r ∈ S` with `f(r | S \ {r}) ≤ f S / k`.
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Marginal gains and submodular inequalities -/

section SubmodularHelpers

variable {α : Type*} [DecidableEq α]

/-- Set-level marginal gain `f (X ∪ Y) - f Y` (`sec:preliminaries`). -/
def marginalGainSet (f : Finset α → ℝ) (X Y : Finset α) : ℝ :=
  f (X ∪ Y) - f Y

/-- For a singleton `{x}`, `marginalGainSet f {x} Y` agrees with `marginalGain f Y x`. -/
@[simp] theorem marginalGainSet_singleton (f : Finset α → ℝ) (x : α) (Y : Finset α) :
    marginalGainSet f {x} Y = marginalGain f Y x := by
  simp only [marginalGainSet, marginalGain, Finset.singleton_union]

/-- Monotonicity implies nonnegative set-level marginal gains. -/
theorem marginalGainSet_nonneg_of_monotone {f : Finset α → ℝ} (hmono : Monotone f)
    (X Y : Finset α) : 0 ≤ marginalGainSet f X Y :=
  sub_nonneg.mpr (hmono Finset.subset_union_right)

/-- Subadditivity of marginal gains over set differences. -/
theorem marginalGainSet_le_sum_sdiff {f : Finset α → ℝ} (hf : IsSubmodular f)
    (X Y : Finset α) :
    marginalGainSet f X Y ≤ ∑ x ∈ X \ Y, marginalGain f Y x := by
  simpa only [marginalGainSet, Finset.union_comm] using hf.sub_le_sum_marginalGain_sdiff Y X

/-- Subadditivity of marginal gains over the full set `X` for monotone submodular `f`. -/
theorem marginalGainSet_le_sum_of_monotone {f : Finset α → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (X Y : Finset α) :
    marginalGainSet f X Y ≤ ∑ x ∈ X, marginalGain f Y x := by
  refine (marginalGainSet_le_sum_sdiff hf X Y).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun x _ _ ↦ marginalGain_nonneg_of_monotone hmono Y x

/-- A normalized monotone submodular function is subadditive: `f (A ∪ B) ≤ f A + f B`. -/
theorem subadditive_of_isSubmodular {f : Finset α → ℝ} (hf0 : f ∅ = 0) (hmono : Monotone f)
    (hf : IsSubmodular f) (A B : Finset α) :
    f (A ∪ B) ≤ f A + f B := by
  have h0 : 0 ≤ f (A ∩ B) := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono (A ∩ B)
  have hsub := hf A B
  linarith

/-- Submodular sum-of-leave-one-out-marginals inequality (`sec:eswapping`):
`∑ x ∈ S, f(x | S \ {x}) ≤ f S` for every normalized submodular function `f`. -/
theorem sum_marginalGain_erase_le {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hf : IsSubmodular f) (S : Finset α) :
    ∑ x ∈ S, marginalGain f (S.erase x) x ≤ f S := by
  induction S using Finset.induction with
  | empty =>
    simp [hf0]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hT : ∑ x ∈ T, marginalGain f ((insert a T).erase x) x ≤
        ∑ x ∈ T, marginalGain f (T.erase x) x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
      have hsub : T.erase x ⊆ (insert a T).erase x :=
        Finset.erase_subset_erase x (Finset.subset_insert a T)
      exact hf.marginalGain_le x hsub (Finset.notMem_erase x (insert a T))
    have hstep : marginalGain f T a = f (insert a T) - f T := rfl
    linarith

/-- Averaging argument (`sec:eswapping`, Algorithm `Min-Swap`): in any `k`-element set `S` with
`k > 0`, there exists `r ∈ S` whose leave-one-out marginal gain is at most `f S / k`. -/
theorem exists_marginalGain_erase_le_div {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hf : IsSubmodular f) {k : ℕ} (hk : 0 < k) {S : Finset α} (hcard : S.card = k) :
    ∃ r ∈ S, marginalGain f (S.erase r) r ≤ f S / (k : ℝ) := by
  have hne : S.Nonempty := Finset.card_pos.mp (hcard ▸ hk)
  obtain ⟨r, hrS, hrmin⟩ := S.exists_min_image (fun x ↦ marginalGain f (S.erase x) x) hne
  refine ⟨r, hrS, ?_⟩
  have hsum_ge : (S.card : ℝ) * marginalGain f (S.erase r) r ≤
      ∑ x ∈ S, marginalGain f (S.erase x) x := by
    calc
      (S.card : ℝ) * marginalGain f (S.erase r) r
          = ∑ _x ∈ S, marginalGain f (S.erase r) r := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, marginalGain f (S.erase x) x :=
            Finset.sum_le_sum fun x hx ↦ hrmin x hx
  have hsum_le : ∑ x ∈ S, marginalGain f (S.erase x) x ≤ f S :=
    sum_marginalGain_erase_le hf0 hf S
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos]
  rw [hcard] at hsum_ge
  linarith

end SubmodularHelpers

/-! ## Feasibility, optimality, consistency, and approximation -/

section ProblemModel

variable {α : Type*}

/-- All subsets of `V` with cardinality at most `k`. -/
def feasibleSets (k : ℕ) (V : Finset α) : Finset (Finset α) :=
  V.powerset.filter (fun S ↦ S.card ≤ k)

/-- Membership characterization of `feasibleSets`. -/
theorem mem_feasibleSets_iff {k : ℕ} {V S : Finset α} :
    S ∈ feasibleSets k V ↔ S ⊆ V ∧ S.card ≤ k := by
  simp only [feasibleSets, Finset.mem_filter, Finset.mem_powerset]

/-- The empty set is always feasible. -/
@[simp] theorem empty_mem_feasibleSets (k : ℕ) (V : Finset α) :
    ∅ ∈ feasibleSets k V :=
  mem_feasibleSets_iff.mpr ⟨Finset.empty_subset V, Nat.zero_le k⟩

/-- The collection of feasible subsets of `V` is always nonempty. -/
theorem feasibleSets_nonempty (k : ℕ) (V : Finset α) :
    (feasibleSets k V).Nonempty :=
  ⟨∅, empty_mem_feasibleSets k V⟩

/-- Exact optimal objective value `f (OPT)` over subsets of `V` of size at most `k`. -/
def optValue (f : Finset α → ℝ) (k : ℕ) (V : Finset α) : ℝ :=
  (feasibleSets k V).sup' (feasibleSets_nonempty k V) f

/-- Every feasible subset `S ⊆ V` with `|S| ≤ k` has value at most `optValue f k V`. -/
theorem le_optValue {f : Finset α → ℝ} {k : ℕ} {V S : Finset α}
    (hSV : S ⊆ V) (hcard : S.card ≤ k) :
    f S ≤ optValue f k V :=
  Finset.le_sup' f (mem_feasibleSets_iff.mpr ⟨hSV, hcard⟩)

/-- Upper-bound characterization of `optValue f k V`. -/
theorem optValue_le_iff {f : Finset α → ℝ} {k : ℕ} {V : Finset α} {c : ℝ} :
    optValue f k V ≤ c ↔ ∀ S : Finset α, S ⊆ V → S.card ≤ k → f S ≤ c := by
  simp only [optValue, Finset.sup'_le_iff, mem_feasibleSets_iff, and_imp]

/-- There exists a feasible subset `O ⊆ V` with `|O| ≤ k` attaining `optValue f k V`. -/
theorem exists_optSet (f : Finset α → ℝ) (k : ℕ) (V : Finset α) :
    ∃ O : Finset α, O ⊆ V ∧ O.card ≤ k ∧ f O = optValue f k V := by
  obtain ⟨O, hO, hOeq⟩ := Finset.exists_mem_eq_sup' (feasibleSets_nonempty k V) f
  exact ⟨O, (mem_feasibleSets_iff.mp hO).1, (mem_feasibleSets_iff.mp hO).2, hOeq.symm⟩

/-- `optValue` is monotone in the ground set `V`. -/
@[gcongr] theorem optValue_mono_set {f : Finset α → ℝ} {k : ℕ} {V₁ V₂ : Finset α}
    (hV : V₁ ⊆ V₂) :
    optValue f k V₁ ≤ optValue f k V₂ :=
  optValue_le_iff.mpr fun _ hS hcard ↦ le_optValue (hS.trans hV) hcard

/-- If `f ∅ = 0`, then `optValue f k V ≥ 0`. -/
theorem optValue_nonneg {f : Finset α → ℝ} (hf0 : f ∅ = 0) (k : ℕ) (V : Finset α) :
    0 ≤ optValue f k V := by
  rw [← hf0]
  exact le_optValue (Finset.empty_subset V) (Nat.zero_le k)

/-- A solution `S` is feasible for ground set `V` and budget `k` if `S ⊆ V` and `|S| ≤ k`. -/
structure IsFeasibleOn (k : ℕ) (V S : Finset α) : Prop where
  /-- Every element of `S` belongs to `V`. -/
  subset : S ⊆ V
  /-- `S` has cardinality at most `k`. -/
  card_le : S.card ≤ k

/-- An online algorithm `alg` maintains a feasible solution after every prefix of `stream`. -/
def IsOnlineFeasible [DecidableEq α] (k : ℕ) (alg : List α → Finset α)
    (stream : List α) : Prop :=
  ∀ t, t ≤ stream.length → IsFeasibleOn k (stream.take t).toFinset (alg (stream.take t))

/-- Extract feasibility at prefix length `t` from `IsOnlineFeasible`. -/
theorem IsOnlineFeasible.apply [DecidableEq α] {k : ℕ} {alg : List α → Finset α}
    {stream : List α} (h : IsOnlineFeasible k alg stream) {t : ℕ} (ht : t ≤ stream.length) :
    IsFeasibleOn k (stream.take t).toFinset (alg (stream.take t)) :=
  h t ht

/-- Construct `IsOnlineFeasible` from a universal prefix-feasibility proof. -/
theorem isOnlineFeasible_of_forall [DecidableEq α] {k : ℕ} {alg : List α → Finset α}
    {stream : List α}
    (h : ∀ t, t ≤ stream.length → IsFeasibleOn k (stream.take t).toFinset (alg (stream.take t))) :
    IsOnlineFeasible k alg stream :=
  h

/-- `alg` is `C`-consistent on `stream` if `|S_t \ S_{t-1}| ≤ C` for all `t = 2, ..., n`
(`sec:intro`). -/
def IsConsistentOn [DecidableEq α] (C : ℕ) (alg : List α → Finset α)
    (stream : List α) : Prop :=
  ∀ t, 1 ≤ t → t < stream.length →
    (alg (stream.take (t + 1)) \ alg (stream.take t)).card ≤ C

/-- Extract the consistency bound at step `t` from `IsConsistentOn`. -/
theorem IsConsistentOn.apply [DecidableEq α] {C : ℕ} {alg : List α → Finset α}
    {stream : List α} (h : IsConsistentOn C alg stream) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t < stream.length) :
    (alg (stream.take (t + 1)) \ alg (stream.take t)).card ≤ C :=
  h t ht1 ht2

/-- Stronger universal one-step `C`-consistency: appending any element adds at most `C` new
elements to the maintained solution. -/
def IsStepConsistent [DecidableEq α] (C : ℕ) (alg : List α → Finset α) : Prop :=
  ∀ (s : List α) (e : α), (alg (s ++ [e]) \ alg s).card ≤ C

/-- Construct `IsStepConsistent` from a universal one-step bound. -/
theorem isStepConsistent_of_forall [DecidableEq α] {C : ℕ} {alg : List α → Finset α}
    (h : ∀ (s : List α) (e : α), (alg (s ++ [e]) \ alg s).card ≤ C) :
    IsStepConsistent C alg :=
  h

/-- Extract a one-step bound from `IsStepConsistent`. -/
theorem IsStepConsistent.apply [DecidableEq α] {C : ℕ} {alg : List α → Finset α}
    (h : IsStepConsistent C alg) (s : List α) (e : α) :
    (alg (s ++ [e]) \ alg s).card ≤ C :=
  h s e

/-- Universal one-step `C`-consistency implies `IsConsistentOn` for every stream. -/
theorem IsStepConsistent.isConsistentOn [DecidableEq α] {C : ℕ} {alg : List α → Finset α}
    (h : IsStepConsistent C alg) (stream : List α) :
    IsConsistentOn C alg stream := by
  intro t _ ht
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]
  exact h (stream.take t) stream[t]

/-- `alg` maintains an `α_approx`-approximation on `stream` if `f(OPT_t) ≤ α_approx * f(S_t)`
for every `t = 1, ..., n` (`sec:intro`). -/
def IsApproxOn [DecidableEq α] (f : Finset α → ℝ) (k : ℕ) (α_approx : ℝ)
    (alg : List α → Finset α) (stream : List α) : Prop :=
  ∀ t, 1 ≤ t → t ≤ stream.length →
    optValue f k (stream.take t).toFinset ≤ α_approx * f (alg (stream.take t))

/-- Extract the approximation bound at prefix length `t` from `IsApproxOn`. -/
theorem IsApproxOn.apply [DecidableEq α] {f : Finset α → ℝ} {k : ℕ} {α_approx : ℝ}
    {alg : List α → Finset α} {stream : List α} (h : IsApproxOn f k α_approx alg stream)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ stream.length) :
    optValue f k (stream.take t).toFinset ≤ α_approx * f (alg (stream.take t)) :=
  h t ht1 ht2

/-- Construct `IsApproxOn` from a universal prefix-approximation proof. -/
theorem isApproxOn_of_forall [DecidableEq α] {f : Finset α → ℝ} {k : ℕ} {α_approx : ℝ}
    {alg : List α → Finset α} {stream : List α}
    (h : ∀ t, 1 ≤ t → t ≤ stream.length →
      optValue f k (stream.take t).toFinset ≤ α_approx * f (alg (stream.take t))) :
    IsApproxOn f k α_approx alg stream :=
  h

end ProblemModel

end Papers.arxiv_2405_19977
