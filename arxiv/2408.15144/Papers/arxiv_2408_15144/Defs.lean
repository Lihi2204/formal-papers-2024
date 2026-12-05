module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Unions of intervals in codes
   based on powers of sets", arXiv:2408.15144, https://arxiv.org/abs/2408.15144, DOI:
   https://doi.org/10.1016/j.ejc.2026.104350. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ConsecutiveIntervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Foundational Set-Power, Interval, and $\mathbb{F}_2$ Graph Infrastructure

This module develops the foundational definitions, API lemmas, and shared proof reductions under
standard Lean axioms for Thomas Karam, *"Unions of intervals in codes based on powers of sets"*
(`arXiv:2408.15144`).

## Main declarations

* **Grids, set powers, and density**: `intervalOne`, `finOrderIsoIntervalOne`, `grid`,
  `gridPowerset`, `setPow`, `density`, and their membership, cardinality, and half-density API.
* **Intervals and unions of intervals**: `IsSubinterval`, `subintervalFamily`,
  `card_subintervalFamily`, `IsUnionAtMostIntervals`, `intervalUnionFamily`.
* **Set indicators**: `setIndicator`, `setIndicator_injective`, `setIndicator_disjoint_union`,
  `setIndicator_biUnion`, `setIndicator_sdiff`, `setIndicator_symmDiff_zmod_two`.
* **Shared proof reductions**: diagonal coset upper bounds
  (`exists_singleton_pow_symmDiff_of_gt_half`,
  `two_mul_card_le_card_gridPowerset_of_avoids_singleton`), dimension lifting (`repeatFirstCoord`,
  `restrictRepeatCoord`, `liftCodeRepeatCoord`, `card_liftCodeRepeatCoord`,
  `density_liftCodeRepeatCoord`, `avoids_setPow_liftCodeRepeatCoord`), and the `ZMod 2` bipartite
  graph engine (`symmDiffGraph`, `isBipartite_symmDiffGraph_of_linearIndependent`,
  `exists_powerset_code_of_linearIndependent`, `exists_powerset_code_eq_half_of_linearIndependent`).

## Source correspondence

* Section 1: `intervalOne`, `grid`, `gridPowerset`, `setPow`, `density`, `IsSubinterval`.
* Section 2 (Proof of Theorem 2.1, steps 1–3): `subintervalFamily`, `card_subintervalFamily`,
  `exists_singleton_pow_symmDiff_of_gt_half`, `symmDiffGraph`,
  `isBipartite_symmDiffGraph_of_linearIndependent`,
  `exists_powerset_code_eq_half_of_linearIndependent`.
* Section 3 (unions of at most $k$ intervals $\mathcal{I}_k$ and map $i_{d, D}$):
  `IsUnionAtMostIntervals`, `intervalUnionFamily`, `repeatFirstCoord`, `restrictRepeatCoord`,
  `liftCodeRepeatCoord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15144

/-! ### 1. Ambient Grid, Set Powers, and Relative Density -/

/-- The discrete integer interval $[n] = \{1, \dots, n\}$ as a `Finset ℕ` (empty when $n = 0$). -/
def intervalOne (n : ℕ) : Finset ℕ := Finset.Icc 1 n
/-- Definitional expansion of `intervalOne`. -/
theorem intervalOne_def (n : ℕ) : intervalOne n = Finset.Icc 1 n := by rfl
/-- Membership in `intervalOne n` holds if and only if `1 ≤ x` and `x ≤ n`. -/
@[simp, grind =] theorem mem_intervalOne {n x : ℕ} : x ∈ intervalOne n ↔ 1 ≤ x ∧ x ≤ n := by
  rw [intervalOne_def, Finset.mem_Icc]
/-- The discrete interval `intervalOne n` has cardinality `n`. -/
@[simp] theorem card_intervalOne (n : ℕ) : (intervalOne n).card = n := by
  rw [intervalOne_def, Nat.card_Icc]; omega
/-- At `n = 0`, `intervalOne 0` is empty. -/
@[simp] theorem intervalOne_zero : intervalOne 0 = ∅ := by
  ext x; simp only [mem_intervalOne, Finset.notMem_empty, iff_false]; omega
/-- For `1 ≤ n`, `intervalOne n` is non-empty. -/
theorem intervalOne_nonempty {n : ℕ} (hn : 1 ≤ n) : (intervalOne n).Nonempty :=
  ⟨1, mem_intervalOne.mpr ⟨le_rfl, hn⟩⟩
/-- `intervalOne n` is non-empty if and only if `1 ≤ n`. -/
theorem intervalOne_nonempty_iff {n : ℕ} : (intervalOne n).Nonempty ↔ 1 ≤ n :=
  ⟨fun ⟨_, hx⟩ ↦ (mem_intervalOne.mp hx).1.trans (mem_intervalOne.mp hx).2, intervalOne_nonempty⟩
/-- Monotonicity of `intervalOne`: if `m ≤ n`, then `intervalOne m ⊆ intervalOne n`. -/
theorem intervalOne_mono {m n : ℕ} (hmn : m ≤ n) : intervalOne m ⊆ intervalOne n :=
  fun _ hx ↦ mem_intervalOne.mpr ⟨(mem_intervalOne.mp hx).1, (mem_intervalOne.mp hx).2.trans hmn⟩

/-- The canonical order isomorphism `Fin n ≃o intervalOne n` given by `i ↦ i + 1`. -/
def finOrderIsoIntervalOne (n : ℕ) : Fin n ≃o intervalOne n where
  toFun i := ⟨i.1 + 1, mem_intervalOne.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.1 - 1, by have hx := mem_intervalOne.mp x.2; omega⟩
  left_inv i := by ext; dsimp
  right_inv x := by ext; have hx := mem_intervalOne.mp x.2; dsimp; omega
  map_rel_iff' := by intro i j; change i.1 + 1 ≤ j.1 + 1 ↔ i ≤ j; rw [← Fin.val_fin_le]; omega
/-- Evaluation of `finOrderIsoIntervalOne n` in `ℕ`. -/
@[simp] theorem finOrderIsoIntervalOne_apply_coe (n : ℕ) (i : Fin n) :
    ((finOrderIsoIntervalOne n i : intervalOne n) : ℕ) = i.1 + 1 := by rfl
/-- Evaluation of `(finOrderIsoIntervalOne n).symm` as a natural-number index. -/
@[simp] theorem finOrderIsoIntervalOne_symm_apply_val (n : ℕ) (x : intervalOne n) :
    ((finOrderIsoIntervalOne n).symm x).1 = (x : ℕ) - 1 := by rfl

/-- The $d$-dimensional discrete grid $[n]^d$, modeled as `Fin d → ℕ` valued in `intervalOne n`. -/
def grid (n d : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ intervalOne n
/-- Definitional expansion of `grid`. -/
theorem grid_def (n d : ℕ) : grid n d = Fintype.piFinset fun _ : Fin d ↦ intervalOne n := by rfl
/-- `x ∈ grid n d` holds if and only if every coordinate lies in `intervalOne n`. -/
@[simp, grind =] theorem mem_grid {n d : ℕ} {x : Fin d → ℕ} :
    x ∈ grid n d ↔ ∀ i : Fin d, x i ∈ intervalOne n := by rw [grid_def, Fintype.mem_piFinset]
/-- The discrete grid $[n]^d$ has cardinality $n^d$. -/
@[simp] theorem card_grid (n d : ℕ) : (grid n d).card = n ^ d := by simp [grid_def]
/-- Coordinatewise monotonicity of `grid`: if `m ≤ n`, then `grid m d ⊆ grid n d`. -/
theorem grid_mono {m n d : ℕ} (hmn : m ≤ n) : grid m d ⊆ grid n d := by
  rw [grid_def, grid_def]; exact Fintype.piFinset_subset _ _ fun _ ↦ intervalOne_mono hmn
/-- For `1 ≤ n`, the discrete grid `grid n d` is non-empty. -/
theorem grid_nonempty {n d : ℕ} (hn : 1 ≤ n) : (grid n d).Nonempty := by
  rw [grid_def]; exact (intervalOne_nonempty hn).piFinset_const

/-- The powerset $\mathcal{P}([n]^d)$ of all subsets of the discrete grid `grid n d`. -/
def gridPowerset (n d : ℕ) : Finset (Finset (Fin d → ℕ)) := (grid n d).powerset
/-- Definitional expansion of `gridPowerset`. -/
theorem gridPowerset_def (n d : ℕ) : gridPowerset n d = (grid n d).powerset := by rfl
/-- `A ∈ gridPowerset n d` holds if and only if `A ⊆ grid n d`. -/
@[simp, grind =] theorem mem_gridPowerset {n d : ℕ} {A : Finset (Fin d → ℕ)} :
    A ∈ gridPowerset n d ↔ A ⊆ grid n d := by rw [gridPowerset_def, Finset.mem_powerset]
/-- The powerset $\mathcal{P}([n]^d)$ has cardinality $2^{n^d}$. -/
@[simp] theorem card_gridPowerset (n d : ℕ) : (gridPowerset n d).card = 2 ^ (n ^ d) := by
  simp [gridPowerset_def]
/-- `gridPowerset n d` is always non-empty (containing `∅`). -/
theorem gridPowerset_nonempty (n d : ℕ) : (gridPowerset n d).Nonempty :=
  ⟨∅, mem_gridPowerset.mpr (Finset.empty_subset _)⟩
/-- Whenever `1 ≤ n`, the cardinality of `gridPowerset n d` is even. -/
theorem two_dvd_card_gridPowerset {n d : ℕ} (hn : 1 ≤ n) : 2 ∣ (gridPowerset n d).card := by
  have hpos : 1 ≤ n ^ d := Nat.one_le_pow d n hn
  rw [card_gridPowerset]; exact dvd_pow_self 2 (by omega)
/-- Whenever `1 ≤ n`, `2 * ((gridPowerset n d).card / 2) = (gridPowerset n d).card`. -/
theorem two_mul_div_two_card_gridPowerset {n d : ℕ} (hn : 1 ≤ n) :
    2 * ((gridPowerset n d).card / 2) = (gridPowerset n d).card :=
  Nat.mul_div_cancel' (two_dvd_card_gridPowerset hn)
/-- Whenever `1 ≤ n`, `k = |𝒫([n]^d)| / 2` is equivalent to `2 * k = |𝒫([n]^d)|`. -/
theorem card_eq_half_card_gridPowerset_iff {n d k : ℕ} (hn : 1 ≤ n) :
    k = (gridPowerset n d).card / 2 ↔ 2 * k = (gridPowerset n d).card := by
  have h := two_mul_div_two_card_gridPowerset (d := d) hn; omega

/-- The $d$-th Cartesian power $S^d$ of $S \subseteq \mathbb{N}$ inside `Fin d → ℕ`. -/
def setPow (S : Finset ℕ) (d : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ S
/-- Definitional expansion of `setPow`. -/
theorem setPow_def (S : Finset ℕ) (d : ℕ) : setPow S d = Fintype.piFinset fun _ : Fin d ↦ S := by
  rfl
/-- Membership in `setPow S d` holds if and only if every coordinate lies in `S`. -/
@[simp, grind =] theorem mem_setPow {S : Finset ℕ} {d : ℕ} {x : Fin d → ℕ} :
    x ∈ setPow S d ↔ ∀ i : Fin d, x i ∈ S := by rw [setPow_def, Fintype.mem_piFinset]
/-- The Cartesian power `setPow S d` has cardinality `S.card ^ d`. -/
@[simp] theorem card_setPow (S : Finset ℕ) (d : ℕ) : (setPow S d).card = S.card ^ d := by
  simp [setPow_def]
/-- Monotonicity of `setPow` in the base set: if `S ⊆ T`, then `setPow S d ⊆ setPow T d`. -/
theorem setPow_mono {S T : Finset ℕ} {d : ℕ} (hST : S ⊆ T) : setPow S d ⊆ setPow T d := by
  rw [setPow_def, setPow_def]; exact Fintype.piFinset_subset _ _ fun _ ↦ hST
/-- The $d$-th power of `intervalOne n` is `grid n d`. -/
theorem setPow_intervalOne (n d : ℕ) : setPow (intervalOne n) d = grid n d := by rfl
/-- If `S ⊆ intervalOne n`, then `setPow S d ⊆ grid n d`. -/
theorem setPow_subset_grid {S : Finset ℕ} {n d : ℕ} (hS : S ⊆ intervalOne n) :
    setPow S d ⊆ grid n d := by rw [← setPow_intervalOne]; exact setPow_mono hS
/-- For `1 ≤ d`, the $d$-th power of the empty set is empty. -/
theorem setPow_empty_of_pos {d : ℕ} (hd : 1 ≤ d) : setPow ∅ d = ∅ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; simp [setPow_def]
/-- For `1 ≤ d`, `setPow S d` is non-empty if and only if `S` is non-empty. -/
theorem setPow_nonempty_iff {S : Finset ℕ} {d : ℕ} (hd : 1 ≤ d) :
    (setPow S d).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ⟨0, hd⟩, mem_setPow.mp hx ⟨0, hd⟩⟩, fun hS ↦ ?_⟩
  rw [setPow_def]; exact hS.piFinset_const
/-- For `1 ≤ d`, `setPow S d = ∅` if and only if `S = ∅`. -/
theorem setPow_eq_empty_iff {S : Finset ℕ} {d : ℕ} (hd : 1 ≤ d) : setPow S d = ∅ ↔ S = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
    setPow_nonempty_iff hd]
/-- The $d$-th power of a singleton `{a}` consists of the constant tuple `fun _ ↦ a`. -/
theorem setPow_singleton (a d : ℕ) : setPow {a} d = {fun _ : Fin d ↦ a} := by
  rw [setPow_def]; exact Fintype.piFinset_singleton fun _ : Fin d ↦ a

/-- For `1 ≤ d`, the $d$-th Cartesian power map `S ↦ setPow S d` is injective on `Finset ℕ`. -/
theorem setPow_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective fun S : Finset ℕ ↦ setPow S d := by
  intro S T hST; dsimp at hST; ext a
  have hmem : (fun _ : Fin d ↦ a) ∈ setPow S d ↔ (fun _ : Fin d ↦ a) ∈ setPow T d := by rw [hST]
  simp only [mem_setPow] at hmem
  exact ⟨fun ha ↦ hmem.mp (fun _ ↦ ha) ⟨0, hd⟩, fun ha ↦ hmem.mpr (fun _ ↦ ha) ⟨0, hd⟩⟩

/-- The relative density `|A| / |B|` of a finite set `A` with respect to a finite set `B`. -/
noncomputable def density {α : Type*} (A B : Finset α) : ℝ := (A.card : ℝ) / (B.card : ℝ)
/-- Definitional expansion of `density`. -/
theorem density_def {α : Type*} (A B : Finset α) : density A B = (A.card : ℝ) / (B.card : ℝ) := by
  rfl
/-- The density of the empty set inside any `B` is `0`. -/
@[simp] theorem density_empty_left {α : Type*} (B : Finset α) : density ∅ B = 0 := by
  simp [density_def]
/-- Relative density is always non-negative. -/
theorem density_nonneg {α : Type*} (A B : Finset α) : 0 ≤ density A B := by
  rw [density_def]; positivity
/-- The density of any non-empty finite set `B` inside itself is `1`. -/
theorem density_self {α : Type*} {B : Finset α} (hB : B.Nonempty) : density B B = 1 := by
  rw [density_def, div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB))]
/-- If `A ⊆ B`, then `density A B ≤ 1`. -/
theorem density_le_one {α : Type*} {A B : Finset α} (hAB : A ⊆ B) : density A B ≤ 1 := by
  rw [density_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hAB)) (Nat.cast_nonneg _)
/-- For non-empty `B`, `δ ≤ density A B` is equivalent to `δ * |B| ≤ |A|` in `ℝ`. -/
theorem le_density_iff {α : Type*} {A B : Finset α} {δ : ℝ} (hB : B.Nonempty) :
    δ ≤ density A B ↔ δ * (B.card : ℝ) ≤ (A.card : ℝ) := by
  rw [density_def, le_div_iff₀ (Nat.cast_pos.mpr hB.card_pos)]

/-- For non-empty `B`, `density A B = 1 / 2` holds if and only if `2 * A.card = B.card`. -/
theorem density_eq_one_half_iff {α : Type*} {A B : Finset α} (hB : B.Nonempty) :
    density A B = 1 / 2 ↔ 2 * A.card = B.card := by
  have hB0 : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
  rw [density_def, div_eq_div_iff hB0 two_ne_zero]
  refine ⟨fun h ↦ Nat.cast_inj (R := ℝ).mp (by push_cast; linarith), fun h ↦ ?_⟩
  have h' : ((2 * A.card : ℕ) : ℝ) = (B.card : ℝ) := congrArg Nat.cast h
  push_cast at h'; linarith

/-- For non-empty `B`, `1 / 2 ≤ density A B` holds if and only if `B.card ≤ 2 * A.card`. -/
theorem one_half_le_density_iff {α : Type*} {A B : Finset α} (hB : B.Nonempty) :
    1 / 2 ≤ density A B ↔ B.card ≤ 2 * A.card := by
  rw [le_density_iff hB]
  refine ⟨fun h ↦ Nat.cast_le (α := ℝ).mp (by push_cast; linarith), fun h ↦ ?_⟩
  have h' : (B.card : ℝ) ≤ ((2 * A.card : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at h'; linarith

/-! ### 2. Subintervals of $[n]$ and Unions of at Most $k$ Intervals -/

/-- `I` is a subinterval of `[n]` if `I ⊆ intervalOne n` and `I` is a consecutive interval. -/
def IsSubinterval (n : ℕ) (I : Finset ℕ) : Prop := I ⊆ intervalOne n ∧ I.IsConsecutiveInterval
/-- Definitional expansion of `IsSubinterval`. -/
theorem isSubinterval_def (n : ℕ) (I : Finset ℕ) :
    IsSubinterval n I = (I ⊆ intervalOne n ∧ I.IsConsecutiveInterval) := by rfl
/-- Logical characterization of `IsSubinterval`. -/
@[grind =] theorem isSubinterval_iff {n : ℕ} {I : Finset ℕ} :
    IsSubinterval n I ↔ I ⊆ intervalOne n ∧ I.IsConsecutiveInterval := by rfl
/-- Decidability of `IsSubinterval n`. -/
instance instDecidablePredIsSubinterval (n : ℕ) : DecidablePred (IsSubinterval n) :=
  fun I ↦ decidable_of_iff (I ⊆ intervalOne n ∧ I.IsConsecutiveInterval) isSubinterval_iff.symm

/-- `IsSubinterval n I` holds iff `I = Finset.Icc a b` for some `1 ≤ a ≤ b ≤ n`. -/
theorem isSubinterval_iff_exists_Icc {n : ℕ} {I : Finset ℕ} :
    IsSubinterval n I ↔ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ I = Finset.Icc a b := by
  rw [isSubinterval_iff, Finset.isConsecutiveInterval_iff]; constructor
  · rintro ⟨hsub, a, b, hab, rfl⟩
    have ha := mem_intervalOne.mp (hsub (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
    have hb := mem_intervalOne.mp (hsub (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
    exact ⟨a, b, ha.1, hab, hb.2, rfl⟩
  · rintro ⟨a, b, ha, hab, hbn, rfl⟩
    refine ⟨fun x hx ↦ ?_, a, b, hab, rfl⟩
    rw [Finset.mem_Icc] at hx; exact mem_intervalOne.mpr ⟨ha.trans hx.1, hx.2.trans hbn⟩

/-- Every subinterval of `[n]` is non-empty. -/
theorem IsSubinterval.nonempty {n : ℕ} {I : Finset ℕ} (hI : IsSubinterval n I) : I.Nonempty :=
  (isSubinterval_iff.mp hI).2.nonempty
/-- Every subinterval of `[n]` is contained in `intervalOne n`. -/
theorem IsSubinterval.subset_intervalOne {n : ℕ} {I : Finset ℕ} (hI : IsSubinterval n I) :
    I ⊆ intervalOne n := (isSubinterval_iff.mp hI).1
/-- Every subinterval of `[n]` is a consecutive integer interval. -/
theorem IsSubinterval.isConsecutiveInterval {n : ℕ} {I : Finset ℕ} (hI : IsSubinterval n I) :
    I.IsConsecutiveInterval := (isSubinterval_iff.mp hI).2
/-- Every closed interval `Finset.Icc a b` with `1 ≤ a ≤ b ≤ n` is a subinterval of `[n]`. -/
theorem isSubinterval_Icc {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    IsSubinterval n (Finset.Icc a b) :=
  isSubinterval_iff_exists_Icc.mpr ⟨a, b, ha, hab, hb, rfl⟩
/-- Every singleton `{a}` with `1 ≤ a ≤ n` is a subinterval of `[n]`. -/
theorem isSubinterval_singleton {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) : IsSubinterval n {a} := by
  rw [← Finset.Icc_self]; exact isSubinterval_Icc ha le_rfl han

/-- The `Finset` of all non-empty consecutive subintervals `[a, b]` contained in `[n]`. -/
def subintervalFamily (n : ℕ) : Finset (Finset ℕ) :=
  (intervalOne n).powerset.filter Finset.IsConsecutiveInterval
/-- Definitional expansion of `subintervalFamily`. -/
theorem subintervalFamily_def (n : ℕ) :
    subintervalFamily n = (intervalOne n).powerset.filter Finset.IsConsecutiveInterval := by rfl
/-- Membership in `subintervalFamily n` is equivalent to `IsSubinterval n`. -/
@[simp, grind =] theorem mem_subintervalFamily {n : ℕ} {I : Finset ℕ} :
    I ∈ subintervalFamily n ↔ IsSubinterval n I := by
  simp [subintervalFamily_def, isSubinterval_def]

/-- There are exactly `n * (n + 1) / 2` non-empty subintervals `[a, b]` of `[n]`. -/
@[simp] theorem card_subintervalFamily (n : ℕ) : (subintervalFamily n).card = n * (n + 1) / 2 := by
  let U : Finset (ℕ × ℕ) := intervalOne n ×ˢ intervalOne n
  let P : Finset (ℕ × ℕ) := U.filter fun p ↦ p.1 ≤ p.2
  let Q : Finset (ℕ × ℕ) := U.filter fun p ↦ p.2 ≤ p.1
  have hbij : (subintervalFamily n).card = P.card := by
    symm; refine Finset.card_bij (fun p _ ↦ Finset.Icc p.1 p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpU, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpU
      exact mem_subintervalFamily.mpr
        (isSubinterval_Icc (mem_intervalOne.mp ha).1 hle (mem_intervalOne.mp hb).2)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hle₁ := (Finset.mem_filter.mp hp₁).2; have hle₂ := (Finset.mem_filter.mp hp₂).2
      have h12 := Finset.mem_Icc.mp (heq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hle₁⟩)
      have h21 := Finset.mem_Icc.mp (heq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, hle₂⟩)
      have h12' := Finset.mem_Icc.mp (heq ▸ Finset.mem_Icc.mpr ⟨hle₁, le_rfl⟩)
      have h21' := Finset.mem_Icc.mp (heq.symm ▸ Finset.mem_Icc.mpr ⟨hle₂, le_rfl⟩)
      exact Prod.ext (by omega) (by omega)
    · intro I hI
      obtain ⟨a, b, ha, hab, hbn, rfl⟩ :=
        isSubinterval_iff_exists_Icc.mp (mem_subintervalFamily.mp hI)
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_intervalOne.mpr ⟨ha, hab.trans hbn⟩, mem_intervalOne.mpr ⟨ha.trans hab, hbn⟩⟩,
        hab⟩, rfl⟩
  have hPQ : Q.card = P.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
      (fun _ _ _ _ h ↦ by injection h with h1 h2; exact Prod.ext h2 h1) ?_
    · intro p hp; obtain ⟨hpU, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpU
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hle⟩
    · intro p hp; obtain ⟨hpU, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpU
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hle⟩, rfl⟩
  have hunion : P ∪ Q = U := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, P, Q]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hU ↦ (le_total p.1 p.2).imp (fun h ↦ ⟨hU, h⟩) (fun h ↦ ⟨hU, h⟩)⟩
  have hinter : (P ∩ Q).card = n := by
    rw [← card_intervalOne n]; symm
    refine Finset.card_bij (fun a _ ↦ (a, a)) ?_ (fun _ _ _ _ h ↦ by injection h) ?_
    · intro a ha; exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, le_rfl⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, le_rfl⟩⟩
    · intro p hp; obtain ⟨hpP, hpQ⟩ := Finset.mem_inter.mp hp
      obtain ⟨hpU, h12⟩ := Finset.mem_filter.mp hpP
      exact ⟨p.1, (Finset.mem_product.mp hpU).1,
        Prod.ext rfl (le_antisymm h12 (Finset.mem_filter.mp hpQ).2)⟩
  have hsum := Finset.card_union_add_card_inter P Q
  have hU_card : U.card = n * n := by simp [U]
  rw [hunion, hinter, hU_card, hPQ] at hsum
  have hmul : n * (n + 1) = P.card * 2 := by rw [Nat.mul_succ, hsum, Nat.mul_two]
  rw [hbij, hmul, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- `S` is a union of at most `k` consecutive intervals if `S = J.biUnion id` for `J.card ≤ k`. -/
def IsUnionAtMostIntervals (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ J : Finset (Finset ℕ), J.card ≤ k ∧ (∀ I ∈ J, I.IsConsecutiveInterval) ∧ S = J.biUnion id
/-- Definitional expansion of `IsUnionAtMostIntervals`. -/
theorem isUnionAtMostIntervals_def (k : ℕ) (S : Finset ℕ) :
    IsUnionAtMostIntervals k S =
      (∃ J : Finset (Finset ℕ),
        J.card ≤ k ∧ (∀ I ∈ J, I.IsConsecutiveInterval) ∧ S = J.biUnion id) := by rfl

/-- `IsUnionAtMostIntervals k S` holds iff `S.consecutiveIntervalCount ≤ k`. -/
@[simp, grind =]
theorem isUnionAtMostIntervals_iff_consecutiveIntervalCount_le {k : ℕ} {S : Finset ℕ} :
    IsUnionAtMostIntervals k S ↔ S.consecutiveIntervalCount ≤ k := by
  rw [isUnionAtMostIntervals_def]; constructor
  · rintro ⟨J, hJcard, hJconv, hS⟩
    rw [Finset.consecutiveIntervalCount_eq_card_leftEndpoints]
    let L : Finset ℕ := S.filter fun j ↦ j = 0 ∨ j - 1 ∉ S
    let f : {I // I ∈ J} → ℕ := fun I ↦ I.1.min' (hJconv I.1 I.2).nonempty
    have hsub : L ⊆ J.attach.image f := fun j hj ↦ by
      obtain ⟨hjS, hj_left⟩ := Finset.mem_filter.mp hj
      obtain ⟨I, hIJ, hjI⟩ := Finset.mem_biUnion.mp (hS ▸ hjS)
      have hIconv := hJconv I hIJ
      have haj : I.min' hIconv.nonempty ≤ j := I.min'_le j hjI
      have heq : I.min' hIconv.nonempty = j := by
        by_contra hne
        have hpredI : j - 1 ∈ I :=
          hIconv.mem_of_le_of_le (I.min'_mem hIconv.nonempty) hjI (by omega) (by omega)
        have hpredS : j - 1 ∈ S := hS.symm ▸ Finset.subset_biUnion_of_mem id hIJ hpredI
        rcases hj_left with rfl | hnot <;> [omega; exact hnot hpredS]
      exact Finset.mem_image.mpr ⟨⟨I, hIJ⟩, Finset.mem_attach _ _, heq⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_attach.le.trans hJcard))
  · intro hk
    let J : Finset (Finset ℕ) := S.powerset.filter (Finset.IsMaximalConsecutiveInterval S)
    have hJcard : J.card ≤ k := by simpa only [Finset.consecutiveIntervalCount_def, J] using hk
    refine ⟨J, hJcard, fun I hI ↦ (Finset.mem_filter.mp hI).2.1, ?_⟩
    ext x; simp only [Finset.mem_biUnion, id_eq]
    refine ⟨fun hxS ↦ ?_,
      fun ⟨I, hIJ, hxI⟩ ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hIJ).1 hxI⟩
    let 𝒞 : Finset (Finset ℕ) := S.powerset.filter fun K ↦ K.IsConsecutiveInterval ∧ x ∈ K
    have hxC : {x} ∈ 𝒞 := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hxS),
       Finset.isConsecutiveInterval_singleton x, Finset.mem_singleton_self x⟩
    obtain ⟨I, hIC, hImax⟩ := Finset.exists_max_image 𝒞 Finset.card ⟨{x}, hxC⟩
    obtain ⟨hIS, hIconv, hxI⟩ := Finset.mem_filter.mp hIC
    have hmax : S.IsMaximalConsecutiveInterval I :=
      ⟨hIconv, Finset.mem_powerset.mp hIS, fun K hKconv hKS hIK ↦
        (Finset.eq_of_subset_of_card_le hIK (hImax K (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hKS, hKconv, hIK hxI⟩))).symm⟩
    exact ⟨I, Finset.mem_filter.mpr ⟨hIS, hmax⟩, hxI⟩

/-- Decidability of `IsUnionAtMostIntervals k`. -/
instance instDecidablePredIsUnionAtMostIntervals (k : ℕ) :
    DecidablePred (IsUnionAtMostIntervals k) :=
  fun S ↦ decidable_of_iff (S.consecutiveIntervalCount ≤ k)
    isUnionAtMostIntervals_iff_consecutiveIntervalCount_le.symm
/-- The empty finset is a union of at most `k` intervals for every `k`. -/
theorem isUnionAtMostIntervals_empty (k : ℕ) : IsUnionAtMostIntervals k ∅ := by simp
/-- Every single consecutive interval is a union of at most `k` intervals whenever `1 ≤ k`. -/
theorem IsConsecutiveInterval.isUnionAtMostIntervals {k : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I.IsConsecutiveInterval) : IsUnionAtMostIntervals k I := by
  rwa [isUnionAtMostIntervals_iff_consecutiveIntervalCount_le,
    (Finset.consecutiveIntervalCount_eq_one_iff I).mpr hI]
/-- Monotonicity of `IsUnionAtMostIntervals` in the interval bound `k`. -/
theorem IsUnionAtMostIntervals.mono {k₁ k₂ : ℕ} {S : Finset ℕ} (hk : k₁ ≤ k₂)
    (hS : IsUnionAtMostIntervals k₁ S) : IsUnionAtMostIntervals k₂ S := by
  rw [isUnionAtMostIntervals_iff_consecutiveIntervalCount_le] at hS ⊢; exact hS.trans hk
/-- Any finite set `S` of cardinality at most `k` is a union of at most `k` intervals. -/
theorem isUnionAtMostIntervals_of_card_le {k : ℕ} {S : Finset ℕ} (hS : S.card ≤ k) :
    IsUnionAtMostIntervals k S := by
  rw [isUnionAtMostIntervals_iff_consecutiveIntervalCount_le]
  have h := Finset.card_eq_consecutiveIntervalCount_add_adjacentPairs S; omega

/-- Any indexed union `⋃ i : Fin m, Finset.Icc (a i) (b i)` with `m ≤ k` is a union of at most `k`
consecutive intervals. -/
theorem isUnionAtMostIntervals_biUnion_Icc {m k : ℕ} (hmk : m ≤ k) (a b : Fin m → ℕ) :
    IsUnionAtMostIntervals k (Finset.univ.biUnion fun i ↦ Finset.Icc (a i) (b i)) := by
  classical
  rw [isUnionAtMostIntervals_def]
  let F : Finset (Fin m) := Finset.univ.filter fun i ↦ a i ≤ b i
  let J : Finset (Finset ℕ) := F.image fun i ↦ Finset.Icc (a i) (b i)
  refine ⟨J, Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_fin m).le.trans hmk)),
    fun I hI ↦ ?_, ?_⟩
  · obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hI
    exact Finset.isConsecutiveInterval_Icc (Finset.mem_filter.mp hiF).2
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, id_eq, J, F,
      Finset.mem_filter]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨Finset.Icc (a i) (b i),
        ⟨i, (Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2, rfl⟩, hx⟩,
      fun ⟨_, ⟨i, _, rfl⟩, hx⟩ ↦ ⟨i, hx⟩⟩

/-- The family $\mathcal{I}_k$ of non-empty subsets $S \subseteq [n]$ expressible as unions of at
most $k$ consecutive intervals. -/
def intervalUnionFamily (n k : ℕ) : Finset (Finset ℕ) :=
  (intervalOne n).powerset.filter fun S ↦ S.Nonempty ∧ S.consecutiveIntervalCount ≤ k
/-- Definitional expansion of `intervalUnionFamily`. -/
theorem intervalUnionFamily_def (n k : ℕ) :
    intervalUnionFamily n k =
      (intervalOne n).powerset.filter fun S ↦ S.Nonempty ∧ S.consecutiveIntervalCount ≤ k := by rfl
/-- Membership in `intervalUnionFamily n k` via `IsUnionAtMostIntervals`. -/
@[simp, grind =] theorem mem_intervalUnionFamily {n k : ℕ} {S : Finset ℕ} :
    S ∈ intervalUnionFamily n k ↔
      S ⊆ intervalOne n ∧ S.Nonempty ∧ IsUnionAtMostIntervals k S := by
  simp [intervalUnionFamily_def]
/-- Characterization of `intervalUnionFamily n k` directly via `consecutiveIntervalCount`. -/
theorem mem_intervalUnionFamily_iff_consecutiveIntervalCount {n k : ℕ} {S : Finset ℕ} :
    S ∈ intervalUnionFamily n k ↔
      S ⊆ intervalOne n ∧ S.Nonempty ∧ S.consecutiveIntervalCount ≤ k := by
  simp [intervalUnionFamily_def]
/-- At `k = 0`, `intervalUnionFamily n 0` is empty. -/
theorem intervalUnionFamily_zero (n : ℕ) : intervalUnionFamily n 0 = ∅ := by
  ext S; simp only [mem_intervalUnionFamily_iff_consecutiveIntervalCount, Finset.notMem_empty,
    iff_false, not_and]
  intro _ hne hle; have h1 := Finset.one_le_consecutiveIntervalCount hne; omega
/-- Monotonicity of `intervalUnionFamily` in `k`. -/
theorem intervalUnionFamily_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    intervalUnionFamily n k₁ ⊆ intervalUnionFamily n k₂ :=
  fun _ hS ↦ mem_intervalUnionFamily.mpr
    ⟨(mem_intervalUnionFamily.mp hS).1, (mem_intervalUnionFamily.mp hS).2.1,
     (mem_intervalUnionFamily.mp hS).2.2.mono hk⟩
/-- At `k = 1`, `intervalUnionFamily n 1` coincides with `subintervalFamily n`. -/
theorem subintervalFamily_eq_intervalUnionFamily_one (n : ℕ) :
    subintervalFamily n = intervalUnionFamily n 1 := by
  ext S
  rw [mem_subintervalFamily, isSubinterval_iff,
    mem_intervalUnionFamily_iff_consecutiveIntervalCount]
  refine ⟨fun ⟨hsub, hconv⟩ ↦
    ⟨hsub, hconv.nonempty, ((Finset.consecutiveIntervalCount_eq_one_iff S).mpr hconv).le⟩, ?_⟩
  rintro ⟨hsub, hne, hle⟩
  exact ⟨hsub, (Finset.consecutiveIntervalCount_eq_one_iff S).mp
    (le_antisymm hle (Finset.one_le_consecutiveIntervalCount hne))⟩
/-- Every singleton `{a}` with `1 ≤ a ≤ n` belongs to `intervalUnionFamily n k` when `1 ≤ k`. -/
theorem singleton_mem_intervalUnionFamily {n k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (han : a ≤ n) :
    {a} ∈ intervalUnionFamily n k :=
  mem_intervalUnionFamily.mpr
    ⟨Finset.singleton_subset_iff.mpr (mem_intervalOne.mpr ⟨ha, han⟩), Finset.singleton_nonempty a,
     IsConsecutiveInterval.isUnionAtMostIntervals hk (Finset.isConsecutiveInterval_singleton a)⟩

/-! ### 3. Set Indicator Functions over Rings and `ZMod 2` -/

/-- Indicator function $\mathbb{1}_A : \alpha \to R$ taking `1` on `A` and `0` outside `A`. -/
def setIndicator (R : Type*) [Zero R] [One R] {α : Type*} [DecidableEq α] (A : Finset α) :
    α → R := fun x ↦ if x ∈ A then 1 else 0
/-- Definitional expansion of `setIndicator`. -/
theorem setIndicator_def (R : Type*) [Zero R] [One R] {α : Type*} [DecidableEq α] (A : Finset α) :
    setIndicator R A = fun x ↦ if x ∈ A then 1 else 0 := by rfl
/-- Pointwise evaluation of `setIndicator R A`. -/
@[simp, grind =] theorem setIndicator_apply (R : Type*) [Zero R] [One R] {α : Type*}
    [DecidableEq α] (A : Finset α) (x : α) : setIndicator R A x = if x ∈ A then 1 else 0 := by rfl
/-- `setIndicator R A x = 1` when `x ∈ A`. -/
theorem setIndicator_of_mem (R : Type*) [Zero R] [One R] {α : Type*} [DecidableEq α]
    {A : Finset α} {x : α} (hx : x ∈ A) : setIndicator R A x = 1 := by simp [hx]
/-- `setIndicator R A x = 0` when `x ∉ A`. -/
theorem setIndicator_of_notMem (R : Type*) [Zero R] [One R] {α : Type*} [DecidableEq α]
    {A : Finset α} {x : α} (hx : x ∉ A) : setIndicator R A x = 0 := by simp [hx]
/-- The indicator function of `∅` is identically `0`. -/
@[simp] theorem setIndicator_empty (R : Type*) [Zero R] [One R] {α : Type*} [DecidableEq α] :
    setIndicator R (∅ : Finset α) = 0 := by ext x; simp

/-- When `(1 : R) ≠ 0`, `setIndicator R` is injective on `Finset α`. -/
theorem setIndicator_injective (R : Type*) [Zero R] [One R] [NeZero (1 : R)] {α : Type*}
    [DecidableEq α] : Function.Injective (setIndicator R (α := α)) := by
  intro A B h; ext x; have hx := congr_fun h x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp only [setIndicator_apply, hxA, hxB, ↓reduceIte] at hx
  · exact iff_of_true hxA hxB
  · exact absurd hx (NeZero.ne (1 : R))
  · exact absurd hx.symm (NeZero.ne (1 : R))
  · exact iff_of_false hxA hxB

/-- Additivity of `setIndicator` on disjoint unions. -/
theorem setIndicator_disjoint_union (R : Type*) [AddZeroClass R] [One R] {α : Type*}
    [DecidableEq α] {A B : Finset α} (h : Disjoint A B) :
    setIndicator R (A ∪ B) = setIndicator R A + setIndicator R B := by
  ext x; simp only [Pi.add_apply, setIndicator_apply, Finset.mem_union]
  by_cases hxA : x ∈ A
  · simp [hxA, Finset.disjoint_left.mp h hxA]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- Additivity of `setIndicator` over a finite pairwise-disjoint indexed union. -/
theorem setIndicator_biUnion (R : Type*) [AddCommMonoid R] [One R] {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (hdj : (s : Set ι).PairwiseDisjoint f) :
    setIndicator R (s.biUnion f) = ∑ i ∈ s, setIndicator R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdj_s : (s : Set ι).PairwiseDisjoint f :=
      hdj.subset (by simp only [Finset.coe_insert]; exact Set.subset_insert a (s : Set ι))
    have hdisj : Disjoint (f a) (s.biUnion f) := Finset.disjoint_left.mpr fun x hxa hxU ↦ by
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp (hdj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun heq ↦ ha (heq ▸ hb))) hxa hxb
    rw [Finset.biUnion_insert, setIndicator_disjoint_union R hdisj, Finset.sum_insert ha, ih hdj_s]

/-- Subtraction formula for `setIndicator` on `A \ B` when `B ⊆ A`. -/
theorem setIndicator_sdiff (R : Type*) [AddGroup R] [One R] {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : B ⊆ A) :
    setIndicator R (A \ B) = setIndicator R A - setIndicator R B := by
  ext x; simp only [Pi.sub_apply, setIndicator_apply, Finset.mem_sdiff]
  by_cases hxB : x ∈ B
  · simp [hxB, h hxB]
  · by_cases hxA : x ∈ A <;> simp [hxA, hxB]

/-- Over `ZMod 2`, `setIndicator (ZMod 2) (symmDiff A B)` is the sum of the two indicators. -/
theorem setIndicator_symmDiff_zmod_two {α : Type*} [DecidableEq α] (A B : Finset α) :
    setIndicator (ZMod 2) (symmDiff A B) =
      setIndicator (ZMod 2) A + setIndicator (ZMod 2) B := by
  ext x; simp only [Pi.add_apply, setIndicator_apply, Finset.mem_symmDiff]
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · simp only [hxA, hxB, not_true_eq_false, and_false, or_self, ↓reduceIte]; decide
    · simp [hxA, hxB]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-! ### 4. Shared Proof Reductions -/

/-! #### 4.1 Coset-Involution Upper Bound and Diagonal Singletons -/

/-- General coset-involution bound: if `F ⊆ U` and no two sets in `𝒜 ⊆ U.powerset` have symmetric
difference `F`, then `2 * 𝒜.card ≤ U.powerset.card`. -/
theorem two_mul_card_le_card_powerset_of_avoids {α : Type*} [DecidableEq α]
    {U F : Finset α} {𝒜 : Finset (Finset α)} (hFU : F ⊆ U) (h𝒜 : 𝒜 ⊆ U.powerset)
    (havoid : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, symmDiff A B ≠ F) : 2 * 𝒜.card ≤ U.powerset.card := by
  let τ : Finset α → Finset α := fun A ↦ symmDiff A F
  have hτ_inj : Function.Injective τ := fun A B hAB ↦ by
    simpa only [τ, symmDiff_symmDiff_cancel_right] using congrArg (fun X ↦ symmDiff X F) hAB
  have himg_sub : 𝒜.image τ ⊆ U.powerset := fun X hX ↦ by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    have hAU := Finset.mem_powerset.mp (h𝒜 hA)
    exact Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans (Finset.union_subset hAU hFU))
  have hdisj : Disjoint 𝒜 (𝒜.image τ) := Finset.disjoint_left.mpr fun A hA hAimg ↦ by
    obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp hAimg
    refine havoid A hA B hB ?_
    rw [← hBA]; dsimp [τ]; rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
  calc
    2 * 𝒜.card = 𝒜.card + (𝒜.image τ).card := by
      rw [Finset.card_image_of_injective _ hτ_inj, Nat.two_mul]
    _ = (𝒜 ∪ 𝒜.image τ).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ U.powerset.card := Finset.card_le_card (Finset.union_subset h𝒜 himg_sub)

/-- Diagonal pigeonhole principle: if `a ∈ intervalOne n`, `𝒜 ⊆ gridPowerset n d`, and
`(gridPowerset n d).card < 2 * 𝒜.card`, then `𝒜` contains two distinct sets whose symmetric
difference is `setPow {a} d`. -/
theorem exists_singleton_pow_symmDiff_of_gt_half {n d a : ℕ}
    {𝒜 : Finset (Finset (Fin d → ℕ))} (ha : a ∈ intervalOne n)
    (h𝒜 : 𝒜 ⊆ gridPowerset n d) (hcard : (gridPowerset n d).card < 2 * 𝒜.card) :
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ symmDiff A B = setPow {a} d := by
  by_contra hno; push Not at hno
  have havoid : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, symmDiff A B ≠ setPow {a} d := fun A hA B hB heq ↦
    hno A hA B hB (Finset.symmDiff_nonempty.mp (heq ▸ setPow_singleton a d ▸
      Finset.singleton_nonempty _)) heq
  have h𝒜' : 𝒜 ⊆ (grid n d).powerset := by rwa [← gridPowerset_def]
  have hle := two_mul_card_le_card_powerset_of_avoids
    (setPow_subset_grid (Finset.singleton_subset_iff.mpr ha)) h𝒜' havoid
  rw [← gridPowerset_def] at hle; omega

/-- If `1 ≤ n`, `𝒜 ⊆ gridPowerset n d`, and no pair in `𝒜` has symmetric difference `setPow {a} d`
for `a ∈ intervalOne n`, then `2 * 𝒜.card ≤ (gridPowerset n d).card`. -/
theorem two_mul_card_le_card_gridPowerset_of_avoids_singleton {n d : ℕ}
    {𝒜 : Finset (Finset (Fin d → ℕ))} (hn : 1 ≤ n) (h𝒜 : 𝒜 ⊆ gridPowerset n d)
    (havoid : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ a ∈ intervalOne n, symmDiff A B ≠ setPow {a} d) :
    2 * 𝒜.card ≤ (gridPowerset n d).card := by
  have h1 : 1 ∈ intervalOne n := mem_intervalOne.mpr ⟨le_rfl, hn⟩
  rw [gridPowerset_def] at h𝒜 ⊢
  exact two_mul_card_le_card_powerset_of_avoids
    (setPow_subset_grid (Finset.singleton_subset_iff.mpr h1)) h𝒜
    (fun A hA B hB ↦ havoid A hA B hB 1 h1)

/-! #### 4.2 Coordinate-Repetition Dimension Lifting ($i_{d, D}$) -/

/-- Coordinate-repetition map $i_{d, D} : (\mathrm{Fin}\,d \to \mathbb{N}) \to
(\mathrm{Fin}\,D \to \mathbb{N})$ for $1 \le d \le D$, repeating `x ⟨0, hd⟩` in the first
`D - d + 1` coordinates. -/
def repeatFirstCoord {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) (x : Fin d → ℕ) : Fin D → ℕ :=
  fun j ↦ if hj : j.1 < D - d then x ⟨0, hd⟩ else x ⟨j.1 - (D - d), by omega⟩
/-- Definitional expansion of `repeatFirstCoord`. -/
theorem repeatFirstCoord_def {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) (x : Fin d → ℕ) :
    repeatFirstCoord hd hdD x =
      fun j ↦ if hj : j.1 < D - d then x ⟨0, hd⟩ else x ⟨j.1 - (D - d), by omega⟩ := by rfl
/-- Recovering coordinate `i : Fin d` from `repeatFirstCoord hd hdD x` at index `D - d + i.1`. -/
@[simp] theorem repeatFirstCoord_shift {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) (x : Fin d → ℕ)
    (i : Fin d) : repeatFirstCoord hd hdD x ⟨D - d + i.1, by omega⟩ = x i := by
  have hnot : ¬ (D - d + i.1 < D - d) := by omega
  simp only [repeatFirstCoord_def, hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega
/-- The coordinate-repetition map `repeatFirstCoord hd hdD` is injective. -/
theorem repeatFirstCoord_injective {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) :
    Function.Injective (repeatFirstCoord hd hdD) := by
  intro x y hxy; ext i
  rw [← repeatFirstCoord_shift hd hdD x i, ← repeatFirstCoord_shift hd hdD y i, hxy]
/-- `repeatFirstCoord hd hdD x ∈ setPow S D` holds iff `x ∈ setPow S d`. -/
theorem repeatFirstCoord_mem_setPow_iff {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    {S : Finset ℕ} {x : Fin d → ℕ} : repeatFirstCoord hd hdD x ∈ setPow S D ↔ x ∈ setPow S d := by
  simp only [mem_setPow]
  refine ⟨fun hx i ↦ by rw [← repeatFirstCoord_shift hd hdD x i]; exact hx _, fun hx j ↦ ?_⟩
  rw [repeatFirstCoord_def]; dsimp only; split_ifs <;> exact hx _
/-- `repeatFirstCoord hd hdD x ∈ grid n D` holds iff `x ∈ grid n d`. -/
theorem repeatFirstCoord_mem_grid_iff {n d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    {x : Fin d → ℕ} : repeatFirstCoord hd hdD x ∈ grid n D ↔ x ∈ grid n d := by
  rw [← setPow_intervalOne, ← setPow_intervalOne, repeatFirstCoord_mem_setPow_iff]

/-- Pullback restriction $A' \mapsto i_{d, D}^{-1}(A' \cap i_{d, D}([n]^d))$ onto `grid n d`. -/
def restrictRepeatCoord (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (A' : Finset (Fin D → ℕ)) : Finset (Fin d → ℕ) :=
  (grid n d).filter fun x ↦ repeatFirstCoord hd hdD x ∈ A'
/-- Definitional expansion of `restrictRepeatCoord`. -/
theorem restrictRepeatCoord_def (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (A' : Finset (Fin D → ℕ)) :
    restrictRepeatCoord n hd hdD A' = (grid n d).filter fun x ↦ repeatFirstCoord hd hdD x ∈ A' := by
  rfl
/-- Membership characterization for `restrictRepeatCoord`. -/
@[simp, grind =] theorem mem_restrictRepeatCoord {n d D : ℕ} {hd : 1 ≤ d} {hdD : d ≤ D}
    {A' : Finset (Fin D → ℕ)} {x : Fin d → ℕ} :
    x ∈ restrictRepeatCoord n hd hdD A' ↔ x ∈ grid n d ∧ repeatFirstCoord hd hdD x ∈ A' := by
  rw [restrictRepeatCoord_def, Finset.mem_filter]
/-- `restrictRepeatCoord` commutes with symmetric difference `symmDiff`. -/
theorem restrictRepeatCoord_symmDiff (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (A' B' : Finset (Fin D → ℕ)) :
    restrictRepeatCoord n hd hdD (symmDiff A' B') =
      symmDiff (restrictRepeatCoord n hd hdD A') (restrictRepeatCoord n hd hdD B') := by
  ext x; simp only [mem_restrictRepeatCoord, Finset.mem_symmDiff]; tauto
/-- Pulling back `setPow S D` (`S ⊆ intervalOne n`) along `restrictRepeatCoord` yields
`setPow S d`. -/
theorem restrictRepeatCoord_setPow {n d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) {S : Finset ℕ}
    (hS : S ⊆ intervalOne n) : restrictRepeatCoord n hd hdD (setPow S D) = setPow S d := by
  ext x; simp only [mem_restrictRepeatCoord, repeatFirstCoord_mem_setPow_iff]
  exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨setPow_subset_grid hS hx, hx⟩⟩

/-- Dimension-lifted code $\mathcal{A}' \subseteq \mathcal{P}([n]^D)$ of subsets whose pullback
along $i_{d, D}$ lies in $\mathcal{A}$. -/
def liftCodeRepeatCoord (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (𝒜 : Finset (Finset (Fin d → ℕ))) : Finset (Finset (Fin D → ℕ)) :=
  (gridPowerset n D).filter fun A' ↦ restrictRepeatCoord n hd hdD A' ∈ 𝒜
/-- Definitional expansion of `liftCodeRepeatCoord`. -/
theorem liftCodeRepeatCoord_def (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (𝒜 : Finset (Finset (Fin d → ℕ))) :
    liftCodeRepeatCoord n hd hdD 𝒜 =
      (gridPowerset n D).filter fun A' ↦ restrictRepeatCoord n hd hdD A' ∈ 𝒜 := by rfl
/-- Membership characterization for `liftCodeRepeatCoord`. -/
@[simp, grind =] theorem mem_liftCodeRepeatCoord {n d D : ℕ} {hd : 1 ≤ d} {hdD : d ≤ D}
    {𝒜 : Finset (Finset (Fin d → ℕ))} {A' : Finset (Fin D → ℕ)} :
    A' ∈ liftCodeRepeatCoord n hd hdD 𝒜 ↔
      A' ∈ gridPowerset n D ∧ restrictRepeatCoord n hd hdD A' ∈ 𝒜 := by
  rw [liftCodeRepeatCoord_def, Finset.mem_filter]
/-- Every lifted code `liftCodeRepeatCoord n hd hdD 𝒜` is a subset of `gridPowerset n D`. -/
theorem liftCodeRepeatCoord_subset (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (𝒜 : Finset (Finset (Fin d → ℕ))) : liftCodeRepeatCoord n hd hdD 𝒜 ⊆ gridPowerset n D := by
  rw [liftCodeRepeatCoord_def]; exact Finset.filter_subset _ _

private lemma card_grid_le_of_le (n : ℕ) {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) :
    (grid n d).card ≤ (grid n D).card := by
  have hsub : (grid n d).image (repeatFirstCoord hd hdD) ⊆ grid n D := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (repeatFirstCoord_mem_grid_iff hd hdD).mpr hx
  rw [← Finset.card_image_of_injective _ (repeatFirstCoord_injective hd hdD)]
  exact Finset.card_le_card hsub

/-- Exact cardinality of the lifted code for `𝒜 ⊆ gridPowerset n d`. -/
theorem card_liftCodeRepeatCoord {n d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    {𝒜 : Finset (Finset (Fin d → ℕ))} (h𝒜 : 𝒜 ⊆ gridPowerset n d) :
    (liftCodeRepeatCoord n hd hdD 𝒜).card =
      𝒜.card * 2 ^ ((grid n D).card - (grid n d).card) := by
  let imgGrid : Finset (Fin D → ℕ) := (grid n d).image (repeatFirstCoord hd hdD)
  let complGrid : Finset (Fin D → ℕ) := grid n D \ imgGrid
  have hinj := repeatFirstCoord_injective hd hdD
  have himg_sub : imgGrid ⊆ grid n D := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (repeatFirstCoord_mem_grid_iff hd hdD).mpr hx
  have himg_card : imgGrid.card = (grid n d).card := Finset.card_image_of_injective _ hinj
  have hcompl_card : complGrid.card = (grid n D).card - (grid n d).card := by
    have h := Finset.card_sdiff_add_card_eq_card himg_sub; dsimp [complGrid]; omega
  have hrestrict_union : ∀ {A : Finset (Fin d → ℕ)} {C : Finset (Fin D → ℕ)},
      A ⊆ grid n d → C ⊆ complGrid →
      restrictRepeatCoord n hd hdD (A.image (repeatFirstCoord hd hdD) ∪ C) = A := by
    intro A C hA hC; ext x
    simp only [mem_restrictRepeatCoord, Finset.mem_union, hinj.mem_finset_image]
    refine ⟨?_, fun hxA ↦ ⟨hA hxA, Or.inl hxA⟩⟩
    rintro ⟨hx_grid, hxA | hxC⟩
    · exact hxA
    · exact absurd (Finset.mem_image_of_mem _ hx_grid) (Finset.mem_sdiff.mp (hC hxC)).2
  have hsdiff_union : ∀ {A : Finset (Fin d → ℕ)} {C : Finset (Fin D → ℕ)},
      A ⊆ grid n d → C ⊆ complGrid →
      (A.image (repeatFirstCoord hd hdD) ∪ C) \ imgGrid = C := by
    intro A C hA hC; ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, fun hyC ↦ ⟨Or.inr hyC, (Finset.mem_sdiff.mp (hC hyC)).2⟩⟩
    rintro ⟨hyA | hyC, hy_not⟩
    · exact absurd (Finset.image_subset_image hA hyA) hy_not
    · exact hyC
  have hbij : (liftCodeRepeatCoord n hd hdD 𝒜).card = (𝒜 ×ˢ complGrid.powerset).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.1.image (repeatFirstCoord hd hdD) ∪ p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hA := mem_gridPowerset.mp (h𝒜 hp1); have hC := Finset.mem_powerset.mp hp2
      rw [mem_liftCodeRepeatCoord]
      exact ⟨mem_gridPowerset.mpr (Finset.union_subset
          ((Finset.image_subset_image hA).trans himg_sub) (hC.trans Finset.sdiff_subset)),
        by rwa [hrestrict_union hA hC]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp₁1, hp₁2⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hp₂1, hp₂2⟩ := Finset.mem_product.mp hp₂
      have hA₁ := mem_gridPowerset.mp (h𝒜 hp₁1); have hC₁ := Finset.mem_powerset.mp hp₁2
      have hA₂ := mem_gridPowerset.mp (h𝒜 hp₂1); have hC₂ := Finset.mem_powerset.mp hp₂2
      refine Prod.ext ?_ ?_
      · rw [← hrestrict_union hA₁ hC₁, ← hrestrict_union hA₂ hC₂, heq]
      · rw [← hsdiff_union hA₁ hC₁, ← hsdiff_union hA₂ hC₂, heq]
    · intro A' hA'
      obtain ⟨hA'D, hA'_mem⟩ := mem_liftCodeRepeatCoord.mp hA'
      let A := restrictRepeatCoord n hd hdD A'; let C := A' \ imgGrid
      have hC : C ⊆ complGrid :=
        Finset.sdiff_subset_sdiff (mem_gridPowerset.mp hA'D) (Finset.Subset.refl _)
      refine ⟨(A, C), Finset.mem_product.mpr ⟨hA'_mem, Finset.mem_powerset.mpr hC⟩, ?_⟩
      have hinter : A.image (repeatFirstCoord hd hdD) = A' ∩ imgGrid := by
        ext y; simp only [Finset.mem_image, mem_restrictRepeatCoord, Finset.mem_inter, A, imgGrid]
        exact ⟨fun ⟨x, ⟨hx_g, hxA'⟩, hy⟩ ↦ ⟨hy ▸ hxA', x, hx_g, hy⟩,
          fun ⟨hyA', x, hx_g, hy⟩ ↦ ⟨x, ⟨hx_g, hy ▸ hyA'⟩, hy⟩⟩
      dsimp [C]; rw [hinter]; ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hy : y ∈ imgGrid <;> simp [hy]
  rw [hbij, Finset.card_product, Finset.card_powerset, hcompl_card]

/-- Half-size preservation under `liftCodeRepeatCoord`. -/
theorem two_mul_card_liftCodeRepeatCoord_eq_iff {n d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    {𝒜 : Finset (Finset (Fin d → ℕ))} (h𝒜 : 𝒜 ⊆ gridPowerset n d) :
    2 * (liftCodeRepeatCoord n hd hdD 𝒜).card = (gridPowerset n D).card ↔
      2 * 𝒜.card = (gridPowerset n d).card := by
  have hle := card_grid_le_of_le n hd hdD
  let m : ℕ := (grid n D).card - (grid n d).card
  have hD : (gridPowerset n D).card = (gridPowerset n d).card * 2 ^ m := by
    simp only [gridPowerset_def, Finset.card_powerset, ← pow_add]; congr 1; dsimp [m]; omega
  rw [card_liftCodeRepeatCoord hd hdD h𝒜, hD, ← mul_assoc]
  change 2 * 𝒜.card * 2 ^ m = (gridPowerset n d).card * 2 ^ m ↔
    2 * 𝒜.card = (gridPowerset n d).card
  exact Nat.mul_left_inj (by positivity : 2 ^ m ≠ 0)

/-- `liftCodeRepeatCoord` preserves exact relative density inside `gridPowerset`. -/
theorem density_liftCodeRepeatCoord {n d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    {𝒜 : Finset (Finset (Fin d → ℕ))} (h𝒜 : 𝒜 ⊆ gridPowerset n d) :
    density (liftCodeRepeatCoord n hd hdD 𝒜) (gridPowerset n D) =
      density 𝒜 (gridPowerset n d) := by
  have hle := card_grid_le_of_le n hd hdD
  let m : ℕ := (grid n D).card - (grid n d).card
  have hD : (gridPowerset n D).card = (gridPowerset n d).card * 2 ^ m := by
    simp only [gridPowerset_def, Finset.card_powerset, ← pow_add]; congr 1; dsimp [m]; omega
  rw [density_def, density_def, card_liftCodeRepeatCoord hd hdD h𝒜, hD]
  change ((𝒜.card * 2 ^ m : ℕ) : ℝ) / (((gridPowerset n d).card * 2 ^ m : ℕ) : ℝ) =
    (𝒜.card : ℝ) / ((gridPowerset n d).card : ℝ)
  push_cast
  exact mul_div_mul_right (𝒜.card : ℝ) ((gridPowerset n d).card : ℝ) (by positivity)

/-- Avoidance of `setPow S d` (`S ∈ 𝒮`, `S ⊆ intervalOne n`) lifts to `setPow S D`. -/
theorem avoids_setPow_liftCodeRepeatCoord {n d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    {𝒜 : Finset (Finset (Fin d → ℕ))} {𝒮 : Finset (Finset ℕ)}
    (h𝒮 : ∀ S ∈ 𝒮, S ⊆ intervalOne n)
    (havoid : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S ∈ 𝒮, symmDiff A B ≠ setPow S d) :
    ∀ A' ∈ liftCodeRepeatCoord n hd hdD 𝒜, ∀ B' ∈ liftCodeRepeatCoord n hd hdD 𝒜,
      ∀ S ∈ 𝒮, symmDiff A' B' ≠ setPow S D := by
  intro A' hA' B' hB' S hS heq
  have hpull := congrArg (restrictRepeatCoord n hd hdD) heq
  rw [restrictRepeatCoord_symmDiff, restrictRepeatCoord_setPow hd hdD (h𝒮 S hS)] at hpull
  exact havoid _ (mem_liftCodeRepeatCoord.mp hA').2 _ (mem_liftCodeRepeatCoord.mp hB').2 S hS hpull

/-! #### 4.3 Symmetric-Difference Graph and $\mathbb{F}_2$ Linear Independence Engine -/

/-- Simple graph on `U.powerset` with edges `A ≠ B` having `symmDiff A.1 B.1 ∈ ℱ`. -/
def symmDiffGraph {α : Type*} [DecidableEq α] (U : Finset α) (ℱ : Finset (Finset α)) :
    SimpleGraph U.powerset where
  Adj A B := A ≠ B ∧ symmDiff A.1 B.1 ∈ ℱ
  symm := by constructor; intro A B h; exact ⟨h.1.symm, symmDiff_comm A.1 B.1 ▸ h.2⟩
  loopless := by constructor; intro A h; exact h.1 rfl
/-- Adjacency characterization for `symmDiffGraph U ℱ`. -/
@[simp, grind =] theorem symmDiffGraph_adj {α : Type*} [DecidableEq α] {U : Finset α}
    {ℱ : Finset (Finset α)} {A B : U.powerset} :
    (symmDiffGraph U ℱ).Adj A B ↔ A ≠ B ∧ symmDiff A.1 B.1 ∈ ℱ := by rfl

/-- If `{setIndicator (ZMod 2) F | F ∈ ℱ}` is linearly independent over `ZMod 2`, then `∅ ∉ ℱ`. -/
theorem empty_notMem_of_linearIndependent_setIndicator {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)}
    (hli : LinearIndependent (ZMod 2) (fun F : ℱ ↦ setIndicator (ZMod 2) F.1)) : ∅ ∉ ℱ := by
  intro hempty; let x₀ : ℱ := ⟨∅, hempty⟩
  have h0 : ∑ F : ℱ, (if F = x₀ then (1 : ZMod 2) else 0) • setIndicator (ZMod 2) F.1 = 0 := by
    rw [Fintype.sum_eq_single x₀ (fun _ hF ↦ by simp [hF])]; simp [x₀]
  simpa using Fintype.linearIndependent_iff.mp hli (fun F ↦ if F = x₀ then 1 else 0) h0 x₀

/-- Along any walk `w` from `A` to `B` in `symmDiffGraph U ℱ`,
`setIndicator (ZMod 2) A.1 + setIndicator (ZMod 2) B.1` is a sum of `w.length` indicators in `ℱ`. -/
theorem exists_fin_sum_setIndicator_of_walk {α : Type*} [DecidableEq α] {U : Finset α}
    {ℱ : Finset (Finset α)} {A B : U.powerset} (w : (symmDiffGraph U ℱ).Walk A B) :
    ∃ f : Fin w.length → ℱ, setIndicator (ZMod 2) A.1 + setIndicator (ZMod 2) B.1 =
      ∑ i : Fin w.length, setIndicator (ZMod 2) (f i).1 := by
  induction w with
  | @nil u =>
    refine ⟨Fin.elim0, ?_⟩
    change setIndicator (ZMod 2) u.1 + setIndicator (ZMod 2) u.1 =
      ∑ i : Fin 0, setIndicator (ZMod 2) (Fin.elim0 i : ℱ).1
    rw [← setIndicator_symmDiff_zmod_two, symmDiff_self, Finset.bot_eq_empty, setIndicator_empty,
      Fin.sum_univ_zero]
  | @cons u v t hadj q ih =>
    obtain ⟨g, hg⟩ := ih; let F₀ : ℱ := ⟨symmDiff u.1 v.1, hadj.2⟩
    refine ⟨Fin.cons (α := fun _ ↦ ℱ) F₀ g, ?_⟩
    change setIndicator (ZMod 2) u.1 + setIndicator (ZMod 2) t.1 =
      ∑ i : Fin (q.length + 1), setIndicator (ZMod 2) (Fin.cons (α := fun _ ↦ ℱ) F₀ g i).1
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rw [← hg]
    have hF₀ := setIndicator_symmDiff_zmod_two u.1 v.1
    have hv2 : setIndicator (ZMod 2) v.1 + setIndicator (ZMod 2) v.1 = 0 := by
      rw [← setIndicator_symmDiff_zmod_two, symmDiff_self, Finset.bot_eq_empty, setIndicator_empty]
    rw [hF₀, ← add_assoc, add_assoc (setIndicator (ZMod 2) u.1), hv2, add_zero]

/-- Closed walks in `symmDiffGraph U ℱ` have even length when `ℱ` is `ZMod 2`-independent. -/
theorem even_length_walk_of_linearIndependent {α : Type*} [DecidableEq α] {U : Finset α}
    {ℱ : Finset (Finset α)}
    (hli : LinearIndependent (ZMod 2) (fun F : ℱ ↦ setIndicator (ZMod 2) F.1))
    {A : U.powerset} (w : (symmDiffGraph U ℱ).Walk A A) : Even w.length := by
  obtain ⟨f, hf⟩ := exists_fin_sum_setIndicator_of_walk w
  have hAA : setIndicator (ZMod 2) A.1 + setIndicator (ZMod 2) A.1 = 0 := by
    rw [← setIndicator_symmDiff_zmod_two, symmDiff_self, Finset.bot_eq_empty, setIndicator_empty]
  have hsum0 : ∑ i : Fin w.length, setIndicator (ZMod 2) (f i).1 = 0 := hf.symm.trans hAA
  let c : ℱ → ℕ := fun F ↦ (Finset.univ.filter fun i : Fin w.length ↦ f i = F).card
  have hnsmul : ∀ (m : ℕ) (v : α → ZMod 2), m • v = (m : ZMod 2) • v := fun m v ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul, ih]
  have hrel : ∑ F : ℱ, (c F : ZMod 2) • setIndicator (ZMod 2) F.1 = 0 := by
    rw [← hsum0, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin w.length ↦ f i = F),
        setIndicator (ZMod 2) (f i).1 = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.length ↦ f i = F),
        setIndicator (ZMod 2) F.1 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, hnsmul]
  have hc0 := Fintype.linearIndependent_iff.mp hli (fun F ↦ (c F : ZMod 2)) hrel
  have hlen : w.length = ∑ F : ℱ, c F := by
    have hcard : w.length = ∑ _i : Fin w.length, 1 := by simp
    rw [hcard, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun F _ ↦ by simp [c]
  have hlen_zmod : (w.length : ZMod 2) = 0 := by
    rw [hlen, Nat.cast_sum]; exact Finset.sum_eq_zero fun F _ ↦ hc0 F
  rcases Nat.even_or_odd w.length with heven | ⟨m, hm⟩
  · exact heven
  · exfalso
    have h1 : (w.length : ZMod 2) = 1 := by
      rw [hm]; push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul, zero_add]
    exact one_ne_zero (h1.symm.trans hlen_zmod)

/-- `symmDiffGraph U ℱ` is bipartite when `{setIndicator (ZMod 2) F | F ∈ ℱ}` is independent. -/
theorem isBipartite_symmDiffGraph_of_linearIndependent {α : Type*} [DecidableEq α] (U : Finset α)
    {ℱ : Finset (Finset α)}
    (hli : LinearIndependent (ZMod 2) (fun F : ℱ ↦ setIndicator (ZMod 2) F.1)) :
    (symmDiffGraph U ℱ).IsBipartite :=
  SimpleGraph.isBipartite_iff_forall_walk_even.mpr
    fun _ w ↦ even_length_walk_of_linearIndependent hli w

/-- Code extraction from $\mathbb{F}_2$-linear independence: `U.powerset` contains `𝒜` with
`U.powerset.card ≤ 2 * 𝒜.card` avoiding all symmetric differences in `ℱ`. -/
theorem exists_powerset_code_of_linearIndependent {α : Type*} [DecidableEq α] (U : Finset α)
    {ℱ : Finset (Finset α)}
    (hli : LinearIndependent (ZMod 2) (fun F : ℱ ↦ setIndicator (ZMod 2) F.1)) :
    ∃ 𝒜 : Finset (Finset α), 𝒜 ⊆ U.powerset ∧ U.powerset.card ≤ 2 * 𝒜.card ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, symmDiff A B ∉ ℱ := by
  classical
  obtain ⟨c⟩ := isBipartite_symmDiffGraph_of_linearIndependent U hli
  have hempty : ∅ ∉ ℱ := empty_notMem_of_linearIndependent_setIndicator hli
  let P : Finset α → Prop := fun A ↦ ∃ h : A ∈ U.powerset, c ⟨A, h⟩ = 0
  let 𝒜₀ := U.powerset.filter P; let 𝒜₁ := U.powerset.filter fun A ↦ ¬ P A
  have hsum : 𝒜₀.card + 𝒜₁.card = U.powerset.card := Finset.card_filter_add_card_filter_not P
  have havoid_of_same : ∀ {𝒮 : Finset (Finset α)} (hsub : 𝒮 ⊆ U.powerset),
      (∀ A (hA : A ∈ 𝒮) B (hB : B ∈ 𝒮), c ⟨A, hsub hA⟩ = c ⟨B, hsub hB⟩) →
      ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, symmDiff A B ∉ ℱ := by
    intro 𝒮 hsub hsame A hA B hB hmem
    by_cases hAB : A = B
    · subst hAB; rw [symmDiff_self, Finset.bot_eq_empty] at hmem; exact hempty hmem
    · have hne : (⟨A, hsub hA⟩ : U.powerset) ≠ ⟨B, hsub hB⟩ := fun h ↦ hAB (congrArg Subtype.val h)
      exact c.valid ⟨hne, hmem⟩ (hsame A hA B hB)
  by_cases h0 : U.powerset.card ≤ 2 * 𝒜₀.card
  · refine ⟨𝒜₀, Finset.filter_subset _ _, h0, havoid_of_same (Finset.filter_subset _ _) ?_⟩
    exact fun _ hA _ hB ↦
      (Finset.mem_filter.mp hA).2.choose_spec.trans (Finset.mem_filter.mp hB).2.choose_spec.symm
  · refine ⟨𝒜₁, Finset.filter_subset _ _, by omega, havoid_of_same (Finset.filter_subset _ _) ?_⟩
    intro A hA B hB
    have hvA : (c ⟨A, (Finset.mem_filter.mp hA).1⟩).1 ≠ 0 := fun h ↦
      (Finset.mem_filter.mp hA).2 ⟨(Finset.mem_filter.mp hA).1, Fin.ext h⟩
    have hvB : (c ⟨B, (Finset.mem_filter.mp hB).1⟩).1 ≠ 0 := fun h ↦
      (Finset.mem_filter.mp hB).2 ⟨(Finset.mem_filter.mp hB).1, Fin.ext h⟩
    have hltA := (c ⟨A, (Finset.mem_filter.mp hA).1⟩).isLt
    have hltB := (c ⟨B, (Finset.mem_filter.mp hB).1⟩).isLt
    exact Fin.ext (by omega)

/-- Exact half-sized code extraction when `{setIndicator (ZMod 2) F | F ∈ ℱ}` is linearly
independent over `ZMod 2` and at least one `F ∈ ℱ` satisfies `F ⊆ U`. -/
theorem exists_powerset_code_eq_half_of_linearIndependent {α : Type*} [DecidableEq α] (U : Finset α)
    {ℱ : Finset (Finset α)}
    (hli : LinearIndependent (ZMod 2) (fun F : ℱ ↦ setIndicator (ZMod 2) F.1))
    (hFU : ∃ F ∈ ℱ, F ⊆ U) :
    ∃ 𝒜 : Finset (Finset α), 𝒜 ⊆ U.powerset ∧ 2 * 𝒜.card = U.powerset.card ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, symmDiff A B ∉ ℱ := by
  obtain ⟨𝒜, hsub, hge, havoid⟩ := exists_powerset_code_of_linearIndependent U hli
  obtain ⟨F, hFℱ, hFsub⟩ := hFU
  have hle := two_mul_card_le_card_powerset_of_avoids hFsub hsub
    (fun A hA B hB heq ↦ havoid A hA B hB (heq ▸ hFℱ))
  exact ⟨𝒜, hsub, le_antisymm hle hge, havoid⟩

end Papers.arxiv_2408_15144
