module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Behavioral
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2405_15963.OnlineProblem

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Block-Moving Primitives and Biased Coins for Randomized MinLA

This module provides the shared building blocks used by both Algorithm 1 (cliques, Section 3) and
Algorithm 2 (lines, Section 4) of Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk,
and Stefan Schmid, *Learning Minimum Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`).

## Main definitions

* `Papers.arxiv_2405_15963.blockLeft`, `Papers.arxiv_2405_15963.blockBetween`: relative
  left-to-right ordering predicates between contiguous blocks in a permutation.
* `Papers.arxiv_2405_15963.coinPMF`: biased Boolean coin with weights `a / (a + b)` and
  `b / (a + b)`.
* `Papers.arxiv_2405_15963.moveBlockTo`: moves contiguous block `X` immediately adjacent to
  contiguous block `Z` without altering internal block orders or the relative order of `X` and `Z`.
* `Papers.arxiv_2405_15963.permProb`: real-valued event probability under a `PMF` over
  `Equiv.Perm (Fin n)`.

## Main results

* `moveBlockTo_isContiguous_union`, `moveBlockTo_isContiguous_other`: contiguity preservation.
* `moveBlockTo_blockLeft_union_iff`, `moveBlockTo_blockLeft_other_iff`: relative block ordering
  updates.
* `kendallDist_moveBlockTo`: exact Kendall's tau swap count `∑ Y between X, Z, |X| · |Y|`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### Block ordering predicates and `coinPMF` -/

/-- Block `A` lies strictly to the left of block `B` in permutation `π`. -/
abbrev blockLeft {n : ℕ} (π : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, π a < π b

/-- Unfolding lemma for `blockLeft`. -/
theorem blockLeft_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} :
    blockLeft π A B ↔ ∀ a ∈ A, ∀ b ∈ B, π a < π b := Iff.rfl

/-- Block `Y` lies strictly between `X` and `Z` in permutation `π` (either `X ≺ Y ≺ Z` or
`Z ≺ Y ≺ X`). -/
abbrev blockBetween {n : ℕ} (π : Equiv.Perm (Fin n)) (X Y Z : Finset (Fin n)) : Prop :=
  (blockLeft π X Y ∧ blockLeft π Y Z) ∨ (blockLeft π Z Y ∧ blockLeft π Y X)

/-- Unfolding lemma for `blockBetween`. -/
theorem blockBetween_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {X Y Z : Finset (Fin n)} :
    blockBetween π X Y Z ↔
      (blockLeft π X Y ∧ blockLeft π Y Z) ∨ (blockLeft π Z Y ∧ blockLeft π Y X) := Iff.rfl

/-- `blockLeft` is asymmetric on nonempty sets. -/
theorem blockLeft_asymm {n : ℕ} {π : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : blockLeft π A B) : ¬ blockLeft π B A := by
  intro hBA
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact absurd (lt_trans (hAB a ha b hb) (hBA b hb a ha)) (lt_irrefl _)

/-- Biased Boolean coin returning `true` with probability `a / (a + b)` and `false` with
probability `b / (a + b)`. -/
noncomputable def coinPMF (a b : ℕ) (h : 0 < a + b) : PMF Bool :=
  PMF.ofFintype
    (fun c : Bool ↦ if c then (a : ℝ≥0∞) / ((a + b : ℕ) : ℝ≥0∞)
      else (b : ℝ≥0∞) / ((a + b : ℕ) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.add_div, ← Nat.cast_add]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)) (ENNReal.natCast_ne_top _))

@[simp]
theorem coinPMF_true (a b : ℕ) (h : 0 < a + b) :
    coinPMF a b h true = (a : ℝ≥0∞) / ((a + b : ℕ) : ℝ≥0∞) := by
  simp [coinPMF]

@[simp]
theorem coinPMF_false (a b : ℕ) (h : 0 < a + b) :
    coinPMF a b h false = (b : ℝ≥0∞) / ((a + b : ℕ) : ℝ≥0∞) := by
  simp [coinPMF]

theorem coinPMF_true_toReal (a b : ℕ) (h : 0 < a + b) :
    (coinPMF a b h true).toReal = (a : ℝ) / ((a + b : ℕ) : ℝ) := by
  rw [coinPMF_true, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem coinPMF_false_toReal (a b : ℕ) (h : 0 < a + b) :
    (coinPMF a b h false).toReal = (b : ℝ) / ((a + b : ℕ) : ℝ) := by
  rw [coinPMF_false, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-! ### Minimum and maximum block positions -/

/-- Minimum position occupied by a nonempty block `Z` in permutation `π`. -/
private def minPos {n : ℕ} (π : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) (hZ : Z.Nonempty) : ℕ :=
  (Z.image fun w : Fin n ↦ (π w).val).min' (hZ.image _)

/-- Maximum position occupied by a nonempty block `Z` in permutation `π`. -/
private def maxPos {n : ℕ} (π : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) (hZ : Z.Nonempty) : ℕ :=
  (Z.image fun w : Fin n ↦ (π w).val).max' (hZ.image _)

private theorem minPos_le {n : ℕ} (π : Equiv.Perm (Fin n)) {Z : Finset (Fin n)} (hZ : Z.Nonempty)
    {z : Fin n} (hz : z ∈ Z) : minPos π Z hZ ≤ (π z).val :=
  Finset.min'_le (Z.image fun w : Fin n ↦ (π w).val) (π z).val (Finset.mem_image_of_mem _ hz)

private theorem exists_eq_minPos {n : ℕ} (π : Equiv.Perm (Fin n)) {Z : Finset (Fin n)}
    (hZ : Z.Nonempty) : ∃ z ∈ Z, (π z).val = minPos π Z hZ :=
  Finset.mem_image.mp (Finset.min'_mem (Z.image fun w : Fin n ↦ (π w).val) (hZ.image _))

private theorem le_maxPos {n : ℕ} (π : Equiv.Perm (Fin n)) {Z : Finset (Fin n)} (hZ : Z.Nonempty)
    {z : Fin n} (hz : z ∈ Z) : (π z).val ≤ maxPos π Z hZ :=
  Finset.le_max' (Z.image fun w : Fin n ↦ (π w).val) (π z).val (Finset.mem_image_of_mem _ hz)

private theorem exists_eq_maxPos {n : ℕ} (π : Equiv.Perm (Fin n)) {Z : Finset (Fin n)}
    (hZ : Z.Nonempty) : ∃ z ∈ Z, (π z).val = maxPos π Z hZ :=
  Finset.mem_image.mp (Finset.max'_mem (Z.image fun w : Fin n ↦ (π w).val) (hZ.image _))

/-! ### `moveBlockTo`: moving one contiguous block next to another -/

/-- Helper key for moving `X` immediately to the left of `Z` when `blockLeft π X Z`. -/
private def moveKeyLeft {n : ℕ} (π : Equiv.Perm (Fin n)) (X Z : Finset (Fin n))
    (hZ : Z.Nonempty) (v : Fin n) : ℕ :=
  if v ∈ X then (3 * minPos π Z hZ - 2) * n + (π v).val else 3 * (π v).val * n

/-- Helper key for moving `X` immediately to the right of `Z` when `blockLeft π Z X`. -/
private def moveKeyRight {n : ℕ} (π : Equiv.Perm (Fin n)) (X Z : Finset (Fin n))
    (hZ : Z.Nonempty) (v : Fin n) : ℕ :=
  if v ∈ X then (3 * maxPos π Z hZ + 1) * n + (π v).val else 3 * (π v).val * n

private theorem moveKeyLeft_injective {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : X.Nonempty) (hZ : Z.Nonempty) (hXZ : blockLeft π X Z) :
    Function.Injective (moveKeyLeft π X Z hZ) := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hn : 0 < n := Fin.pos x₀
  set mZ := minPos π Z hZ
  have hmZ_pos : 1 ≤ mZ := by
    obtain ⟨z, hz, hzeq⟩ := exists_eq_minPos π hZ
    have hlt : (π x₀).val < (π z).val := hXZ x₀ hx₀ z hz
    omega
  have h3m : (3 * mZ - 2) * n + 2 * n = 3 * mZ * n := by
    have h2 : 2 ≤ 3 * mZ := by omega
    calc (3 * mZ - 2) * n + 2 * n = (3 * mZ - 2 + 2) * n := by ring
      _ = 3 * mZ * n := by rw [Nat.sub_add_cancel h2]
  intro u v huv
  unfold moveKeyLeft at huv
  change (if u ∈ X then (3 * mZ - 2) * n + (π u).val else 3 * (π u).val * n) =
    (if v ∈ X then (3 * mZ - 2) * n + (π v).val else 3 * (π v).val * n) at huv
  have hpu : (π u).val < n := (π u).isLt
  have hpv : (π v).val < n := (π v).isLt
  split_ifs at huv with hu hv hv
  · exact π.injective (Fin.ext (by omega))
  · exfalso
    by_cases hvlt : (π v).val < mZ
    · have h2 : 3 * (π v).val * n + 3 * n ≤ 3 * mZ * n := by
        calc 3 * (π v).val * n + 3 * n = (3 * (π v).val + 3) * n := by ring
          _ ≤ 3 * mZ * n := Nat.mul_le_mul_right n (by omega)
      omega
    · have h2 : 3 * mZ * n ≤ 3 * (π v).val * n := Nat.mul_le_mul_right n (by omega)
      omega
  · exfalso
    by_cases hult : (π u).val < mZ
    · have h2 : 3 * (π u).val * n + 3 * n ≤ 3 * mZ * n := by
        calc 3 * (π u).val * n + 3 * n = (3 * (π u).val + 3) * n := by ring
          _ ≤ 3 * mZ * n := Nat.mul_le_mul_right n (by omega)
      omega
    · have h2 : 3 * mZ * n ≤ 3 * (π u).val * n := Nat.mul_le_mul_right n (by omega)
      omega
  · have h3n : 0 < 3 * n := by omega
    have hmul : (π u).val * (3 * n) = (π v).val * (3 * n) := by linarith
    exact π.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right h3n hmul))

private theorem moveKeyRight_injective {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hZ : Z.Nonempty) :
    Function.Injective (moveKeyRight π X Z hZ) := by
  have ⟨z₀, _⟩ := hZ
  have hn : 0 < n := Fin.pos z₀
  set MZ := maxPos π Z hZ
  intro u v huv
  unfold moveKeyRight at huv
  change (if u ∈ X then (3 * MZ + 1) * n + (π u).val else 3 * (π u).val * n) =
    (if v ∈ X then (3 * MZ + 1) * n + (π v).val else 3 * (π v).val * n) at huv
  have hpu : (π u).val < n := (π u).isLt
  have hpv : (π v).val < n := (π v).isLt
  split_ifs at huv with hu hv hv
  · exact π.injective (Fin.ext (by omega))
  · exfalso
    by_cases hvle : (π v).val ≤ MZ
    · have h1 : 3 * (π v).val * n ≤ 3 * MZ * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (3 * MZ + 1) * n = 3 * MZ * n + n := by ring
      omega
    · have h2 : (3 * MZ + 1) * n + 2 * n ≤ 3 * (π v).val * n := by
        calc (3 * MZ + 1) * n + 2 * n = (3 * MZ + 3) * n := by ring
          _ ≤ 3 * (π v).val * n := Nat.mul_le_mul_right n (by omega)
      omega
  · exfalso
    by_cases hule : (π u).val ≤ MZ
    · have h1 : 3 * (π u).val * n ≤ 3 * MZ * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (3 * MZ + 1) * n = 3 * MZ * n + n := by ring
      omega
    · have h2 : (3 * MZ + 1) * n + 2 * n ≤ 3 * (π u).val * n := by
        calc (3 * MZ + 1) * n + 2 * n = (3 * MZ + 3) * n := by ring
          _ ≤ 3 * (π u).val * n := Nat.mul_le_mul_right n (by omega)
      omega
  · have h3n : 0 < 3 * n := by omega
    have hmul : (π u).val * (3 * n) = (π v).val * (3 * n) := by linarith
    exact π.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right h3n hmul))

/-- Move contiguous block `X` immediately next to contiguous block `Z` without altering internal
orders or the relative order between `X` and `Z` (falling back to `π` if `X` and `Z` are not
strictly ordered). -/
noncomputable def moveBlockTo {n : ℕ} (π : Equiv.Perm (Fin n)) (X Z : Finset (Fin n)) :
    Equiv.Perm (Fin n) := by
  classical
  exact if h1 : X.Nonempty ∧ Z.Nonempty ∧ blockLeft π X Z then
    rankPerm (moveKeyLeft π X Z h1.2.1) (moveKeyLeft_injective h1.1 h1.2.1 h1.2.2)
  else if h2 : X.Nonempty ∧ Z.Nonempty ∧ blockLeft π Z X then
    rankPerm (moveKeyRight π X Z h2.2.1) (moveKeyRight_injective h2.2.1)
  else
    π

private theorem moveBlockTo_lt_iff_of_left {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : X.Nonempty) (hZ : Z.Nonempty) (hXZ : blockLeft π X Z) (u v : Fin n) :
    moveBlockTo π X Z u < moveBlockTo π X Z v ↔
      moveKeyLeft π X Z hZ u < moveKeyLeft π X Z hZ v := by
  have heq : moveBlockTo π X Z =
      rankPerm (moveKeyLeft π X Z hZ) (moveKeyLeft_injective hX hZ hXZ) := by
    unfold moveBlockTo
    rw [dite_eq_left_of_eq_true (eq_true ⟨hX, hZ, hXZ⟩)]
  rw [heq, rankPerm_lt_iff]

private theorem moveBlockTo_lt_iff_of_right {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : X.Nonempty) (hZ : Z.Nonempty) (hZX : blockLeft π Z X) (u v : Fin n) :
    moveBlockTo π X Z u < moveBlockTo π X Z v ↔
      moveKeyRight π X Z hZ u < moveKeyRight π X Z hZ v := by
  have hnot : ¬ (X.Nonempty ∧ Z.Nonempty ∧ blockLeft π X Z) := fun h ↦
    blockLeft_asymm hZ hX hZX h.2.2
  have heq : moveBlockTo π X Z =
      rankPerm (moveKeyRight π X Z hZ) (moveKeyRight_injective hZ) := by
    unfold moveBlockTo
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true ⟨hX, hZ, hZX⟩)]
  rw [heq, rankPerm_lt_iff]

private theorem moveKeyLeft_mem_lt_notMem {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : X.Nonempty) (hZ : Z.Nonempty) (hXZ : blockLeft π X Z) {x w : Fin n}
    (hx : x ∈ X) (hw : w ∉ X) :
    (moveKeyLeft π X Z hZ x < moveKeyLeft π X Z hZ w ↔ minPos π Z hZ ≤ (π w).val) ∧
    (moveKeyLeft π X Z hZ w < moveKeyLeft π X Z hZ x ↔ (π w).val < minPos π Z hZ) := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hn : 0 < n := Fin.pos x₀
  set mZ := minPos π Z hZ
  have hmZ_pos : 1 ≤ mZ := by
    obtain ⟨z, hz, hzeq⟩ := exists_eq_minPos π hZ
    have hlt : (π x₀).val < (π z).val := hXZ x₀ hx₀ z hz
    omega
  have hpx : (π x).val < n := (π x).isLt
  have h3m : (3 * mZ - 2) * n + 2 * n = 3 * mZ * n := by
    have h2 : 2 ≤ 3 * mZ := by omega
    calc (3 * mZ - 2) * n + 2 * n = (3 * mZ - 2 + 2) * n := by ring
      _ = 3 * mZ * n := by rw [Nat.sub_add_cancel h2]
  have hkx : moveKeyLeft π X Z hZ x = (3 * mZ - 2) * n + (π x).val := by
    unfold moveKeyLeft; simp [hx, mZ]
  have hkw : moveKeyLeft π X Z hZ w = 3 * (π w).val * n := by
    unfold moveKeyLeft; simp [hw]
  rw [hkx, hkw]
  have hlow : (π w).val < mZ → 3 * (π w).val * n < (3 * mZ - 2) * n + (π x).val := by
    intro hlt
    have h1 : 3 * (π w).val * n + 3 * n ≤ 3 * mZ * n := by
      calc 3 * (π w).val * n + 3 * n = (3 * (π w).val + 3) * n := by ring
        _ ≤ 3 * mZ * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hhigh : mZ ≤ (π w).val → (3 * mZ - 2) * n + (π x).val < 3 * (π w).val * n := by
    intro hle
    have h1 : 3 * mZ * n ≤ 3 * (π w).val * n := Nat.mul_le_mul_right n (by omega)
    omega
  constructor
  · exact ⟨fun h ↦ by by_contra hlt; exact absurd (lt_trans h (hlow (not_le.mp hlt))) (lt_irrefl _),
      hhigh⟩
  · exact ⟨fun h ↦ by
      by_contra hge; exact absurd (lt_trans h (hhigh (not_lt.mp hge))) (lt_irrefl _),
      hlow⟩

private theorem moveKeyRight_mem_lt_notMem {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hZ : Z.Nonempty) {x w : Fin n} (hx : x ∈ X) (hw : w ∉ X) :
    (moveKeyRight π X Z hZ x < moveKeyRight π X Z hZ w ↔ maxPos π Z hZ < (π w).val) ∧
    (moveKeyRight π X Z hZ w < moveKeyRight π X Z hZ x ↔ (π w).val ≤ maxPos π Z hZ) := by
  have ⟨z₀, _⟩ := hZ
  have hn : 0 < n := Fin.pos z₀
  set MZ := maxPos π Z hZ
  have hpx : (π x).val < n := (π x).isLt
  have hkx : moveKeyRight π X Z hZ x = (3 * MZ + 1) * n + (π x).val := by
    unfold moveKeyRight; simp [hx, MZ]
  have hkw : moveKeyRight π X Z hZ w = 3 * (π w).val * n := by
    unfold moveKeyRight; simp [hw]
  rw [hkx, hkw]
  have hlow : (π w).val ≤ MZ → 3 * (π w).val * n < (3 * MZ + 1) * n + (π x).val := by
    intro hle
    have h1 : 3 * (π w).val * n ≤ 3 * MZ * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (3 * MZ + 1) * n = 3 * MZ * n + n := by ring
    omega
  have hhigh : MZ < (π w).val → (3 * MZ + 1) * n + (π x).val < 3 * (π w).val * n := by
    intro hlt
    have h1 : (3 * MZ + 1) * n + 2 * n ≤ 3 * (π w).val * n := by
      calc (3 * MZ + 1) * n + 2 * n = (3 * MZ + 3) * n := by ring
        _ ≤ 3 * (π w).val * n := Nat.mul_le_mul_right n (by omega)
    omega
  constructor
  · exact ⟨fun h ↦ by
      by_contra hle; exact absurd (lt_trans h (hlow (not_lt.mp hle))) (lt_irrefl _),
      hhigh⟩
  · exact ⟨fun h ↦ by
      by_contra hgt; exact absurd (lt_trans h (hhigh (not_le.mp hgt))) (lt_irrefl _),
      hlow⟩

/-- `moveBlockTo π X Z` preserves internal order within `X`. -/
theorem moveBlockTo_lt_within_left {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) {x₁ x₂ : Fin n} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    moveBlockTo π X Z x₁ < moveBlockTo π X Z x₂ ↔ π x₁ < π x₂ := by
  rcases block_left_or_right hX hZ hXZ with hL | hR
  · rw [moveBlockTo_lt_iff_of_left hneX hneZ hL]
    simp only [moveKeyLeft, hx₁, hx₂, ↓reduceIte, Nat.add_lt_add_iff_left]; rfl
  · rw [moveBlockTo_lt_iff_of_right hneX hneZ hR]
    simp only [moveKeyRight, hx₁, hx₂, ↓reduceIte, Nat.add_lt_add_iff_left]; rfl

/-- `moveBlockTo π X Z` preserves the relative order of all elements outside `X`. -/
theorem moveBlockTo_lt_outside {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) {w₁ w₂ : Fin n} (hw₁ : w₁ ∉ X) (hw₂ : w₂ ∉ X) :
    moveBlockTo π X Z w₁ < moveBlockTo π X Z w₂ ↔ π w₁ < π w₂ := by
  have ⟨x₀, _⟩ := hneX
  have h3n : 0 < 3 * n := by have := Fin.pos x₀; omega
  have hmul : ∀ a b : ℕ, 3 * a * n < 3 * b * n ↔ a < b := fun a b ↦ by
    have h1 : 3 * a * n = a * (3 * n) := by ring
    have h2 : 3 * b * n = b * (3 * n) := by ring
    rw [h1, h2, Nat.mul_lt_mul_right h3n]
  rcases block_left_or_right hX hZ hXZ with hL | hR
  · rw [moveBlockTo_lt_iff_of_left hneX hneZ hL]
    simp only [moveKeyLeft, hw₁, hw₂, ↓reduceIte]
    exact hmul _ _
  · rw [moveBlockTo_lt_iff_of_right hneX hneZ hR]
    simp only [moveKeyRight, hw₁, hw₂, ↓reduceIte]
    exact hmul _ _

/-- `moveBlockTo π X Z` preserves the relative order between `X` and `Z`. -/
theorem moveBlockTo_rel_XZ {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) {x z : Fin n} (hx : x ∈ X) (hz : z ∈ Z) :
    moveBlockTo π X Z x < moveBlockTo π X Z z ↔ π x < π z := by
  have hz_not : z ∉ X := Finset.disjoint_right.mp hXZ hz
  rcases block_left_or_right hX hZ hXZ with hL | hR
  · rw [moveBlockTo_lt_iff_of_left hneX hneZ hL,
      (moveKeyLeft_mem_lt_notMem hneX hneZ hL hx hz_not).1]
    exact ⟨fun _ ↦ hL x hx z hz, fun _ ↦ minPos_le π hneZ hz⟩
  · rw [moveBlockTo_lt_iff_of_right hneX hneZ hR, (moveKeyRight_mem_lt_notMem hneZ hx hz_not).1]
    have hmax := le_maxPos π hneZ hz
    have hzx : π z < π x := hR z hz x hx
    exact ⟨fun h ↦ by omega, fun h ↦ absurd (lt_trans h hzx) (lt_irrefl _)⟩

/-- `moveBlockTo π X Z` makes `X ∪ Z` contiguous. -/
theorem moveBlockTo_isContiguous_union {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) :
    IsContiguous (moveBlockTo π X Z) (X ∪ Z) := by
  rw [isContiguous_iff]
  intro u hu v hv w huw hwv
  by_cases hwX : w ∈ X
  · exact Finset.mem_union_left Z hwX
  · apply Finset.mem_union_right X
    rcases block_left_or_right hX hZ hXZ with hL | hR
    · rw [moveBlockTo_lt_iff_of_left hneX hneZ hL] at huw hwv
      have hmin_le : minPos π Z hneZ ≤ (π w).val := by
        rcases Finset.mem_union.mp hu with huX | huZ
        · exact (moveKeyLeft_mem_lt_notMem hneX hneZ hL huX hwX).1.mp huw
        · have hu_not : u ∉ X := Finset.disjoint_right.mp hXZ huZ
          have huw_π : π u < π w :=
            (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hu_not hwX).mp
              ((moveBlockTo_lt_iff_of_left hneX hneZ hL u w).mpr huw)
          have h1 := minPos_le π hneZ huZ
          have h2 : (π u).val < (π w).val := huw_π
          omega
      have hv_in_Z : v ∈ Z := by
        rcases Finset.mem_union.mp hv with hvX | hvZ
        · exfalso
          have hlt := (moveKeyLeft_mem_lt_notMem hneX hneZ hL hvX hwX).2.mp hwv
          omega
        · exact hvZ
      have hv_not : v ∉ X := Finset.disjoint_right.mp hXZ hv_in_Z
      have hwv_π : π w < π v :=
        (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hwX hv_not).mp
          ((moveBlockTo_lt_iff_of_left hneX hneZ hL w v).mpr hwv)
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_minPos π hneZ
      by_cases hweq : w = z₀
      · exact hweq ▸ hz₀
      · have hz₀w : π z₀ < π w := by
          have hne : (π z₀).val ≠ (π w).val := fun h ↦ hweq (π.injective (Fin.ext h)).symm
          exact Fin.lt_def.mpr (by omega)
        exact (isContiguous_iff.mp hZ) z₀ hz₀ v hv_in_Z w hz₀w hwv_π
    · rw [moveBlockTo_lt_iff_of_right hneX hneZ hR] at huw hwv
      have hle_max : (π w).val ≤ maxPos π Z hneZ := by
        rcases Finset.mem_union.mp hv with hvX | hvZ
        · exact (moveKeyRight_mem_lt_notMem hneZ hvX hwX).2.mp hwv
        · have hv_not : v ∉ X := Finset.disjoint_right.mp hXZ hvZ
          have hwv_π : π w < π v :=
            (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hwX hv_not).mp
              ((moveBlockTo_lt_iff_of_right hneX hneZ hR w v).mpr hwv)
          have h1 := le_maxPos π hneZ hvZ
          have h2 : (π w).val < (π v).val := hwv_π
          omega
      have hu_in_Z : u ∈ Z := by
        rcases Finset.mem_union.mp hu with huX | huZ
        · exfalso
          have hlt := (moveKeyRight_mem_lt_notMem hneZ huX hwX).1.mp huw
          omega
        · exact huZ
      have hu_not : u ∉ X := Finset.disjoint_right.mp hXZ hu_in_Z
      have huw_π : π u < π w :=
        (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hu_not hwX).mp
          ((moveBlockTo_lt_iff_of_right hneX hneZ hR u w).mpr huw)
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := exists_eq_maxPos π hneZ
      by_cases hweq : w = z₁
      · exact hweq ▸ hz₁
      · have hwz₁ : π w < π z₁ := by
          have hne : (π w).val ≠ (π z₁).val := fun h ↦ hweq (π.injective (Fin.ext h))
          exact Fin.lt_def.mpr (by omega)
        exact (isContiguous_iff.mp hZ) u hu_in_Z z₁ hz₁ w huw_π hwz₁

/-- `moveBlockTo π X Z` preserves contiguity of any block `Y` disjoint from `X` and `Z`. -/
theorem moveBlockTo_isContiguous_other {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z Y : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hY : IsContiguous π Y)
    (hXZ : Disjoint X Z) (hYX : Disjoint Y X) (hYZ : Disjoint Y Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) :
    IsContiguous (moveBlockTo π X Z) Y := by
  rw [isContiguous_iff]
  intro y₁ hy₁ y₂ hy₂ w h1 h2
  have hy₁_not : y₁ ∉ X := Finset.disjoint_left.mp hYX hy₁
  have hy₂_not : y₂ ∉ X := Finset.disjoint_left.mp hYX hy₂
  by_cases hwX : w ∈ X
  · exfalso
    rcases block_left_or_right hX hZ hXZ with hL | hR
    · rw [moveBlockTo_lt_iff_of_left hneX hneZ hL] at h1 h2
      have h1' := (moveKeyLeft_mem_lt_notMem hneX hneZ hL hwX hy₁_not).2.mp h1
      have h2' := (moveKeyLeft_mem_lt_notMem hneX hneZ hL hwX hy₂_not).1.mp h2
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_minPos π hneZ
      have hne : z₀ ≠ y₂ := fun heq ↦ Finset.disjoint_left.mp hYZ (heq ▸ hy₂) hz₀
      have hne_val : (π z₀).val ≠ (π y₂).val := fun h ↦ hne (π.injective (Fin.ext h))
      have hz₀_in_Y : z₀ ∈ Y :=
        (isContiguous_iff.mp hY) y₁ hy₁ y₂ hy₂ z₀ (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega))
      exact Finset.disjoint_left.mp hYZ hz₀_in_Y hz₀
    · rw [moveBlockTo_lt_iff_of_right hneX hneZ hR] at h1 h2
      have h1' := (moveKeyRight_mem_lt_notMem hneZ hwX hy₁_not).2.mp h1
      have h2' := (moveKeyRight_mem_lt_notMem hneZ hwX hy₂_not).1.mp h2
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := exists_eq_maxPos π hneZ
      have hne : y₁ ≠ z₁ := fun heq ↦ Finset.disjoint_left.mp hYZ hy₁ (heq ▸ hz₁)
      have hne_val : (π y₁).val ≠ (π z₁).val := fun h ↦ hne (π.injective (Fin.ext h))
      have hz₁_in_Y : z₁ ∈ Y :=
        (isContiguous_iff.mp hY) y₁ hy₁ y₂ hy₂ z₁
          (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega))
      exact Finset.disjoint_left.mp hYZ hz₁_in_Y hz₁
  · have h1_π : π y₁ < π w := (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hy₁_not hwX).mp h1
    have h2_π : π w < π y₂ := (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hwX hy₂_not).mp h2
    exact (isContiguous_iff.mp hY) y₁ hy₁ y₂ hy₂ w h1_π h2_π

/-- In `moveBlockTo π X Z`, the merged block `X ∪ Z` lies left of a disjoint contiguous block `Y`
if and only if `Z` lay left of `Y` in `π`. -/
theorem moveBlockTo_blockLeft_union_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {X Z Y : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hY : IsContiguous π Y)
    (hXZ : Disjoint X Z) (hYX : Disjoint Y X) (hYZ : Disjoint Y Z)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) (hneY : Y.Nonempty) :
    (blockLeft (moveBlockTo π X Z) (X ∪ Z) Y ↔ blockLeft π Z Y) ∧
    (blockLeft (moveBlockTo π X Z) Y (X ∪ Z) ↔ blockLeft π Y Z) := by
  have hUZ_or : blockLeft (moveBlockTo π X Z) (X ∪ Z) Y ∨
      blockLeft (moveBlockTo π X Z) Y (X ∪ Z) :=
    block_left_or_right (moveBlockTo_isContiguous_union hX hZ hXZ hneX hneZ)
      (moveBlockTo_isContiguous_other hX hZ hY hXZ hYX hYZ hneX hneZ)
      (Finset.disjoint_union_left.mpr ⟨hYX.symm, hYZ.symm⟩)
  have hmp1 : blockLeft (moveBlockTo π X Z) (X ∪ Z) Y → blockLeft π Z Y := by
    intro h z hz y hy
    exact (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ
      (Finset.disjoint_right.mp hXZ hz) (Finset.disjoint_left.mp hYX hy)).mp
      (h z (Finset.mem_union_right X hz) y hy)
  have hmp2 : blockLeft (moveBlockTo π X Z) Y (X ∪ Z) → blockLeft π Y Z := by
    intro h y hy z hz
    exact (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ
      (Finset.disjoint_left.mp hYX hy) (Finset.disjoint_right.mp hXZ hz)).mp
      (h y hy z (Finset.mem_union_right X hz))
  constructor
  · refine ⟨hmp1, fun hZY ↦ ?_⟩
    rcases hUZ_or with h1 | h2
    · exact h1
    · exact absurd (hmp2 h2) (blockLeft_asymm hneZ hneY hZY)
  · refine ⟨hmp2, fun hYZ' ↦ ?_⟩
    rcases hUZ_or with h1 | h2
    · exact absurd (hmp1 h1) (blockLeft_asymm hneY hneZ hYZ')
    · exact h2

/-- Relative order between two blocks disjoint from `X` is unchanged by `moveBlockTo π X Z`. -/
theorem moveBlockTo_blockLeft_other_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {X Z Y₁ Y₂ : Finset (Fin n)}
    (hX : IsContiguous π X) (hZ : IsContiguous π Z) (hXZ : Disjoint X Z)
    (hY₁X : Disjoint Y₁ X) (hY₂X : Disjoint Y₂ X)
    (hneX : X.Nonempty) (hneZ : Z.Nonempty) :
    blockLeft (moveBlockTo π X Z) Y₁ Y₂ ↔ blockLeft π Y₁ Y₂ := by
  constructor <;> intro h a ha b hb
  · exact (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ
      (Finset.disjoint_left.mp hY₁X ha) (Finset.disjoint_left.mp hY₂X hb)).mp (h a ha b hb)
  · exact (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ
      (Finset.disjoint_left.mp hY₁X ha) (Finset.disjoint_left.mp hY₂X hb)).mpr (h a ha b hb)

/-- Exact Kendall's tau distance of `moveBlockTo π X Z`: `X` swaps with every block `Y` strictly
between `X` and `Z`, costing `|X| · |Y|` per intervening component `Y`. -/
theorem kendallDist_moveBlockTo {n : ℕ} {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)}
    (hcontig : ∀ C ∈ components G, IsContiguous π C)
    {X Z : Finset (Fin n)} (hX_mem : X ∈ components G) (hZ_mem : Z ∈ components G)
    (hXZ_ne : X ≠ Z) :
    kendallDist π (moveBlockTo π X Z) =
      ∑ Y ∈ ((components G).erase X).erase Z,
        if blockBetween π X Y Z then X.card * Y.card else 0 := by
  classical
  have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  have hneX : X.Nonempty := nonempty_of_mem_components hX_mem
  have hneZ : Z.Nonempty := nonempty_of_mem_components hZ_mem
  have hX := hcontig X hX_mem
  have hZ := hcontig Z hZ_mem
  set S : Finset (Finset (Fin n)) := ((components G).erase X).erase Z
  have hS_disj : ∀ Y ∈ S, Disjoint Y X ∧ Disjoint Y Z ∧ Y ∈ components G := by
    intro Y hY
    rw [Finset.mem_erase, Finset.mem_erase] at hY
    exact ⟨disjoint_of_mem_components hY.2.2 hX_mem hY.2.1,
      disjoint_of_mem_components hY.2.2 hZ_mem hY.1, hY.2.2⟩
  have hpart : ∀ w : Fin n, w ∉ X → w ∉ Z → compFinset G w ∈ S := by
    intro w hwX hwZ
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun heq ↦ hwZ (heq ▸ self_mem_compFinset G w),
      fun heq ↦ hwX (heq ▸ self_mem_compFinset G w), compFinset_mem_components G w⟩
  rw [kendallDist_eq_card_sdiff]
  rcases block_left_or_right hX hZ hXZ with hL | hR
  · have hset : leftOfSet π \ leftOfSet (moveBlockTo π X Z) =
        (S.filter fun Y ↦ blockBetween π X Y Z).biUnion (fun Y ↦ X ×ˢ Y) := by
      ext ⟨u, v⟩
      simp only [mem_leftOfSet_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨h1, h2⟩
        have huX : u ∈ X := by
          by_contra hu_not
          by_cases hvX : v ∈ X
          · have h2' := (moveBlockTo_lt_iff_of_left hneX hneZ hL v u).mp h2
            have hle := (moveKeyLeft_mem_lt_notMem hneX hneZ hL hvX hu_not).1.mp h2'
            obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_minPos π hneZ
            have hlt : (π v).val < (π z₀).val := hL v hvX z₀ hz₀
            have h1' : (π u).val < (π v).val := h1
            omega
          · have hvu : π v < π u := (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hvX hu_not).mp h2
            exact absurd (lt_trans h1 hvu) (lt_irrefl _)
        have hv_notX : v ∉ X := by
          intro hvX
          have hvu : π v < π u := (moveBlockTo_lt_within_left hX hZ hXZ hneX hneZ hvX huX).mp h2
          exact absurd (lt_trans h1 hvu) (lt_irrefl _)
        have hv_notZ : v ∉ Z := by
          intro hvZ
          have h1' : moveBlockTo π X Z u < moveBlockTo π X Z v :=
            (moveBlockTo_rel_XZ hX hZ hXZ hneX hneZ huX hvZ).mpr (hL u huX v hvZ)
          exact absurd (lt_trans h1' h2) (lt_irrefl _)
        have hlt_min : (π v).val < minPos π Z hneZ :=
          (moveKeyLeft_mem_lt_notMem hneX hneZ hL huX hv_notX).2.mp
            ((moveBlockTo_lt_iff_of_left hneX hneZ hL v u).mp h2)
        set Y := compFinset G v
        have hYS : Y ∈ S := hpart v hv_notX hv_notZ
        obtain ⟨hYX, hYZ, hY_mem⟩ := hS_disj Y hYS
        have hXY_L : blockLeft π X Y := by
          rcases block_left_or_right hX (hcontig Y hY_mem) hYX.symm with h | h
          · exact h
          · exact absurd (lt_trans h1 (h v (self_mem_compFinset G v) u huX)) (lt_irrefl _)
        have hYZ_L : blockLeft π Y Z := by
          rcases block_left_or_right (hcontig Y hY_mem) hZ hYZ with h | h
          · exact h
          · exfalso
            obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_minPos π hneZ
            have hzv : (π z₀).val < (π v).val := h z₀ hz₀ v (self_mem_compFinset G v)
            omega
        exact ⟨Y, ⟨hYS, Or.inl ⟨hXY_L, hYZ_L⟩⟩, huX, self_mem_compFinset G v⟩
      · rintro ⟨Y, ⟨hYS, hbet⟩, huX, hvY⟩
        obtain ⟨hYX, hYZ, hY_mem⟩ := hS_disj Y hYS
        have hv_notX : v ∉ X := Finset.disjoint_left.mp hYX hvY
        have hXY_YZ : blockLeft π X Y ∧ blockLeft π Y Z := by
          rcases hbet with h | ⟨hZY, hYX'⟩
          · exact h
          · exfalso
            obtain ⟨y, hy⟩ := nonempty_of_mem_components hY_mem
            obtain ⟨x, hx⟩ := hneX
            obtain ⟨z, hz⟩ := hneZ
            exact absurd (lt_trans (lt_trans (hL x hx z hz) (hZY z hz y hy)) (hYX' y hy x hx))
              (lt_irrefl _)
        refine ⟨hXY_YZ.1 u huX v hvY, ?_⟩
        rw [moveBlockTo_lt_iff_of_left hneX hneZ hL,
          (moveKeyLeft_mem_lt_notMem hneX hneZ hL huX hv_notX).2]
        obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_minPos π hneZ
        rw [← hz₀_eq]
        exact hXY_YZ.2 v hvY z₀ hz₀
    rw [hset, Finset.card_biUnion]
    · simp only [Finset.card_product, Finset.sum_filter]
    · intro Y₁ hY₁ Y₂ hY₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      have h1_mem := (hS_disj Y₁ (Finset.mem_filter.mp hY₁).1).2.2
      have h2_mem := (hS_disj Y₂ (Finset.mem_filter.mp hY₂).1).2.2
      exact Finset.disjoint_left.mp (disjoint_of_mem_components h1_mem h2_mem hne) h1.2 h2.2
  · have hset : leftOfSet π \ leftOfSet (moveBlockTo π X Z) =
        (S.filter fun Y ↦ blockBetween π X Y Z).biUnion (fun Y ↦ Y ×ˢ X) := by
      ext ⟨u, v⟩
      simp only [mem_leftOfSet_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨h1, h2⟩
        have hvX : v ∈ X := by
          by_contra hv_not
          by_cases huX : u ∈ X
          · have h2' := (moveBlockTo_lt_iff_of_right hneX hneZ hR v u).mp h2
            have hle := (moveKeyRight_mem_lt_notMem hneZ huX hv_not).2.mp h2'
            obtain ⟨z₁, hz₁, hz₁_eq⟩ := exists_eq_maxPos π hneZ
            have hlt : (π z₁).val < (π u).val := hR z₁ hz₁ u huX
            have h1' : (π u).val < (π v).val := h1
            omega
          · have hvu : π v < π u := (moveBlockTo_lt_outside hX hZ hXZ hneX hneZ hv_not huX).mp h2
            exact absurd (lt_trans h1 hvu) (lt_irrefl _)
        have hu_notX : u ∉ X := by
          intro huX
          have hvu : π v < π u := (moveBlockTo_lt_within_left hX hZ hXZ hneX hneZ hvX huX).mp h2
          exact absurd (lt_trans h1 hvu) (lt_irrefl _)
        have hu_notZ : u ∉ Z := by
          intro huZ
          have h1' : moveBlockTo π X Z u < moveBlockTo π X Z v := by
            have hnot : ¬ moveBlockTo π X Z v < moveBlockTo π X Z u := fun h ↦ by
              have := (moveBlockTo_rel_XZ hX hZ hXZ hneX hneZ hvX huZ).mp h
              exact absurd (lt_trans this (hR u huZ v hvX)) (lt_irrefl _)
            have hne : u ≠ v := fun heq ↦ hu_notX (heq ▸ hvX)
            exact lt_of_le_of_ne (not_lt.mp hnot)
              (fun heq ↦ hne ((moveBlockTo π X Z).injective heq))
          exact absurd (lt_trans h1' h2) (lt_irrefl _)
        have hgt_max : maxPos π Z hneZ < (π u).val :=
          (moveKeyRight_mem_lt_notMem hneZ hvX hu_notX).1.mp
            ((moveBlockTo_lt_iff_of_right hneX hneZ hR v u).mp h2)
        set Y := compFinset G u
        have hYS : Y ∈ S := hpart u hu_notX hu_notZ
        obtain ⟨hYX, hYZ, hY_mem⟩ := hS_disj Y hYS
        have hYX_L : blockLeft π Y X := by
          rcases block_left_or_right (hcontig Y hY_mem) hX hYX with h | h
          · exact h
          · exact absurd (lt_trans h1 (h v hvX u (self_mem_compFinset G u))) (lt_irrefl _)
        have hZY_L : blockLeft π Z Y := by
          rcases block_left_or_right hZ (hcontig Y hY_mem) hYZ.symm with h | h
          · exact h
          · exfalso
            obtain ⟨z₁, hz₁, hz₁_eq⟩ := exists_eq_maxPos π hneZ
            have huz : (π u).val < (π z₁).val := h u (self_mem_compFinset G u) z₁ hz₁
            omega
        exact ⟨Y, ⟨hYS, Or.inr ⟨hZY_L, hYX_L⟩⟩, self_mem_compFinset G u, hvX⟩
      · rintro ⟨Y, ⟨hYS, hbet⟩, huY, hvX⟩
        obtain ⟨hYX, hYZ, hY_mem⟩ := hS_disj Y hYS
        have hu_notX : u ∉ X := Finset.disjoint_left.mp hYX huY
        have hZY_YX : blockLeft π Z Y ∧ blockLeft π Y X := by
          rcases hbet with ⟨hXY, hYZ'⟩ | h
          · exfalso
            obtain ⟨y, hy⟩ := nonempty_of_mem_components hY_mem
            obtain ⟨x, hx⟩ := hneX
            obtain ⟨z, hz⟩ := hneZ
            exact absurd (lt_trans (lt_trans (hR z hz x hx) (hXY x hx y hy)) (hYZ' y hy z hz))
              (lt_irrefl _)
          · exact h
        refine ⟨hZY_YX.2 u huY v hvX, ?_⟩
        rw [moveBlockTo_lt_iff_of_right hneX hneZ hR,
          (moveKeyRight_mem_lt_notMem hneZ hvX hu_notX).1]
        obtain ⟨z₁, hz₁, hz₁_eq⟩ := exists_eq_maxPos π hneZ
        rw [← hz₁_eq]
        exact hZY_YX.1 z₁ hz₁ u huY
    rw [hset, Finset.card_biUnion]
    · simp only [Finset.card_product, mul_comm _ X.card, Finset.sum_filter]
    · intro Y₁ hY₁ Y₂ hY₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨y, x⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      have h1_mem := (hS_disj Y₁ (Finset.mem_filter.mp hY₁).1).2.2
      have h2_mem := (hS_disj Y₂ (Finset.mem_filter.mp hY₂).1).2.2
      exact Finset.disjoint_left.mp (disjoint_of_mem_components h1_mem h2_mem hne) h1.1 h2.1

/-! ### Real-valued event probabilities on `PMF (Equiv.Perm (Fin n))` -/

/-- Real-valued probability of a predicate `P` on `Equiv.Perm (Fin n)` under `ν`. -/
noncomputable def permProb {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (P : Equiv.Perm (Fin n) → Prop) : ℝ := by
  classical
  exact ∑ π : Equiv.Perm (Fin n), if P π then (ν π).toReal else 0

/-- Indicator-sum formula for `permProb`. -/
theorem permProb_eq_sum_indicator {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (P : Equiv.Perm (Fin n) → Prop) :
    permProb ν P = by
      classical
      exact ∑ π : Equiv.Perm (Fin n), (ν π).toReal * (if P π then (1 : ℝ) else 0) := by
  classical
  unfold permProb
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> ring

/-- Law of total probability for `permProb` under `PMF.bind`. -/
theorem permProb_bind {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (K : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))) (P : Equiv.Perm (Fin n) → Prop) :
    permProb (ν.bind K) P = ∑ π : Equiv.Perm (Fin n), (ν π).toReal * permProb (K π) P := by
  classical
  rw [permProb_eq_sum_indicator, Cslib.Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [permProb_eq_sum_indicator]

/-- `permProb` depends only on the predicate's truth values on `ν.support`. -/
theorem permProb_congr_on_support {n : ℕ} {ν : PMF (Equiv.Perm (Fin n))}
    {P Q : Equiv.Perm (Fin n) → Prop} (h : ∀ π ∈ ν.support, P π ↔ Q π) :
    permProb ν P = permProb ν Q := by
  classical
  unfold permProb
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π ∈ ν.support
  · simp [h π hπ]
  · have hz : (ν π).toReal = 0 := by rw [(PMF.apply_eq_zero_iff ν π).mpr hπ]; simp
    simp [hz]

/-- Monotonicity of `permProb` under support-wise implication. -/
theorem permProb_mono_on_support {n : ℕ} {ν : PMF (Equiv.Perm (Fin n))}
    {P Q : Equiv.Perm (Fin n) → Prop} (h : ∀ π ∈ ν.support, P π → Q π) :
    permProb ν P ≤ permProb ν Q := by
  classical
  unfold permProb
  refine Finset.sum_le_sum fun π _ ↦ ?_
  by_cases hπ : π ∈ ν.support
  · split_ifs with hp hq
    · exact le_rfl
    · exact absurd (h π hπ hp) hq
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · have hz : (ν π).toReal = 0 := by rw [(PMF.apply_eq_zero_iff ν π).mpr hπ]; simp
    simp [hz]

/-- Union bound for `permProb`. -/
theorem permProb_or_le {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (P Q : Equiv.Perm (Fin n) → Prop) :
    permProb ν (fun π ↦ P π ∨ Q π) ≤ permProb ν P + permProb ν Q := by
  classical
  unfold permProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  have hnn : 0 ≤ (ν π).toReal := ENNReal.toReal_nonneg
  by_cases hp : P π <;> by_cases hq : Q π <;> simp [hp, hq, hnn]

/-- Complement rule `P[¬ E] = 1 - P[E]` for `permProb`. -/
theorem permProb_not {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (P : Equiv.Perm (Fin n) → Prop) :
    permProb ν (fun π ↦ ¬ P π) = 1 - permProb ν P := by
  classical
  have hsum : permProb ν (fun π ↦ ¬ P π) + permProb ν P = 1 := by
    unfold permProb
    rw [← Finset.sum_add_distrib]
    trans ∑ π : Equiv.Perm (Fin n), (ν π).toReal
    · refine Finset.sum_congr rfl fun π _ ↦ ?_; by_cases hp : P π <;> simp [hp]
    · exact Cslib.Probability.PMF.sum_toReal ν
  linarith

end Papers.arxiv_2405_15963
