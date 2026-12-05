module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02424.TypeBGenerators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Type-$B$ Inversion Tables, Coset Deletion, and the Longest Element

This module formalizes the type-$B$ inversion statistic $\mathrm{inv}_B(\pi)$ and inversion table
$\mathrm{Inv}_B(\pi) = (\mathrm{inv}_1(\pi), \dots, \mathrm{inv}_n(\pi))$ from Section 2 of
Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`), together with the longest element
$\pi_0$, coset-deletion decomposition, the inversion-table bijection, and the paper's worked
example $\pi = [5, -1, 2, -4, 6, 3] \in B_6$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 234–302):
- Arslan's $i$-inversion statistic and inversion table: `typeBInvAtPos`, `typeBInvAt`,
  `typeBInv`, `sum_Icc_typeBInvAt`, `typeBInvTable`, `typeBInvTable_eq_typeBInvAt`,
  `sum_typeBInvTable`.
- Longest element $\pi_0 = [-1, \dots, -n]$ and inversion complementation: `longestTypeBElem`,
  `typeBInvAtPos_longestTypeBElem_mul_add`, `typeBInv_longestTypeBElem_mul_add`, `typeBInv_le_sq`.
- Coset deletion and bijection onto $\prod_{m = 0}^{n - 1} \{0, \dots, 2m + 1\}$:
  `typeBInvAtPos_deleteLast`, `typeBInvAtPos_last`, `coe_typeBInvAtPos_last`,
  `typeBInv_eq_deleteLast_add`, `coe_typeBInv_eq_deleteLast`, `deleteLastEquiv`,
  `typeBInvTableEquiv`, `typeBInv_eq_zero_iff`.
- Worked example $\pi = [5, -1, 2, -4, 6, 3] \in B_6$: `examplePerm6`, `signedVal_examplePerm6`,
  `typeBInvTable_examplePerm6`, `typeBInv_examplePerm6`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_02424

section TypeBInversions

variable {n : ℕ}

/-- Positional type-$B$ inversion count at coordinate `m : Fin n` (`m`-th entry from the left,
corresponding to $1$-indexed $\mathrm{inv}_{n - m}(\pi)$ in Arslan's definition). -/
@[expose] def typeBInvAtPos {n : ℕ} (π : SignedPerm n) (m : Fin n) : ℕ :=
  if π.sign m = false then
    #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm m < π.perm r)
  else
    1 + 2 * #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm r < π.perm m) +
      #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm m < π.perm r)

lemma typeBInvAtPos_def (π : SignedPerm n) (m : Fin n) :
    typeBInvAtPos π m =
      if π.sign m = false then
        #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm m < π.perm r)
      else
        1 + 2 * #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm r < π.perm m) +
          #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm m < π.perm r) := by
  rfl

/-- Formula for `typeBInvAtPos π m` when `π.sign m = false` (positive coordinate). -/
theorem typeBInvAtPos_of_sign_false {π : SignedPerm n} {m : Fin n} (hm : π.sign m = false) :
    typeBInvAtPos π m = #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm m < π.perm r) := by
  simp [typeBInvAtPos_def, hm]

/-- Formula for `typeBInvAtPos π m` when `π.sign m = true` (negative coordinate). -/
theorem typeBInvAtPos_of_sign_true {π : SignedPerm n} {m : Fin n} (hm : π.sign m = true) :
    typeBInvAtPos π m =
      1 + 2 * #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm r < π.perm m) +
        #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm m < π.perm r) := by
  simp [typeBInvAtPos_def, hm]

/-- $1$-indexed $i$-inversion statistic $\mathrm{inv}_i(\pi)$ for `1 ≤ i ≤ n` (evaluating
`typeBInvAtPos π ⟨n - i, _⟩`, and `0` outside `1 ≤ i ≤ n`). -/
def typeBInvAt {n : ℕ} (π : SignedPerm n) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n then
    typeBInvAtPos π ⟨n - i, by omega⟩
  else
    0

lemma typeBInvAt_def (π : SignedPerm n) (i : ℕ) :
    typeBInvAt π i =
      if h : 1 ≤ i ∧ i ≤ n then typeBInvAtPos π ⟨n - i, by omega⟩ else 0 := by
  rfl

theorem typeBInvAt_of_mem {π : SignedPerm n} {i : ℕ} (h1 : 1 ≤ i) (hn : i ≤ n) :
    typeBInvAt π i = typeBInvAtPos π ⟨n - i, by omega⟩ := by
  simp [typeBInvAt_def, h1, hn]

theorem typeBInvAt_of_not_mem {π : SignedPerm n} {i : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ n)) :
    typeBInvAt π i = 0 := by
  simp [typeBInvAt_def, h]

/-- Total type-$B$ inversion number $\mathrm{inv}_B(\pi)$ of `π : SignedPerm n`. -/
def typeBInv {n : ℕ} (π : SignedPerm n) : ℕ :=
  ∑ m : Fin n, typeBInvAtPos π m

lemma typeBInv_def (π : SignedPerm n) : typeBInv π = ∑ m : Fin n, typeBInvAtPos π m := by
  rfl

/-- The $1$-indexed sum $\sum_{i = 1}^n \mathrm{inv}_i(\pi)$ equals `typeBInv π`. -/
theorem sum_Icc_typeBInvAt (π : SignedPerm n) :
    ∑ i ∈ Finset.Icc 1 n, typeBInvAt π i = typeBInv π := by
  rw [typeBInv_def]
  refine Finset.sum_bij (fun i hi ↦ (⟨n - i, by rw [Finset.mem_Icc] at hi; omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega
  · intro m _
    refine ⟨n - m.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact typeBInvAt_of_mem hi.1 hi.2

/-- The inversion table $\mathrm{Inv}_B(\pi) = (\mathrm{inv}_1(\pi), \dots, \mathrm{inv}_n(\pi))$
indexed by `Fin n`. -/
@[expose] def typeBInvTable {n : ℕ} (π : SignedPerm n) : Fin n → ℕ :=
  fun k ↦ typeBInvAtPos π k.rev

@[simp, grind =] lemma typeBInvTable_apply (π : SignedPerm n) (k : Fin n) :
    typeBInvTable π k = typeBInvAtPos π k.rev := by
  rfl

/-- Entry `k : Fin n` of `typeBInvTable π` equals the $1$-indexed $(k + 1)$-inversion
`typeBInvAt π (k.1 + 1)`. -/
theorem typeBInvTable_eq_typeBInvAt (π : SignedPerm n) (k : Fin n) :
    typeBInvTable π k = typeBInvAt π (k.1 + 1) := by
  rw [typeBInvTable_apply, typeBInvAt_of_mem (by omega) (by omega)]
  rfl

/-- Summing all entries of `typeBInvTable π` yields `typeBInv π`. -/
theorem sum_typeBInvTable (π : SignedPerm n) :
    ∑ k : Fin n, typeBInvTable π k = typeBInv π := by
  rw [typeBInv_def]
  exact Equiv.sum_comp Fin.revPerm (typeBInvAtPos π)

@[simp, grind =] theorem typeBInvAtPos_one (m : Fin n) :
    typeBInvAtPos (1 : SignedPerm n) m = 0 := by
  rw [typeBInvAtPos_of_sign_false (SignedPerm.one_sign n m), Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro r _
  simp only [SignedPerm.one_perm, Equiv.Perm.one_apply, not_and]
  exact fun hrm hmr ↦ lt_asymm hrm hmr

/-- The identity signed permutation has `0` inversions of type $B$. -/
@[simp] theorem typeBInv_one (n : ℕ) : typeBInv (1 : SignedPerm n) = 0 := by
  simp [typeBInv_def]

private lemma card_lt_add_card_gt_perm (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ σ r < σ m) +
      #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ σ m < σ r) = m.1 := by
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Fin n ↦ r < m ∧ σ r < σ m)
      (Finset.univ.filter fun r : Fin n ↦ r < m ∧ σ m < σ r) := by
    rw [Finset.disjoint_filter]
    exact fun r _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun r : Fin n ↦ r < m ∧ σ r < σ m) ∪
        (Finset.univ.filter fun r : Fin n ↦ r < m ∧ σ m < σ r) =
        Finset.univ.filter (fun r : Fin n ↦ r < m) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hrm ↦ ?_⟩
    have hne : σ r ≠ σ m := fun heq ↦ (ne_of_lt hrm) (σ.injective heq)
    exact (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hrm, h⟩) (fun h ↦ ⟨hrm, h⟩)
  rw [hunion]
  refine (Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)).trans (Finset.card_range m.1)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Finset.mem_range.mpr hr
  · rw [Finset.mem_range] at hk
    exact ⟨⟨k, lt_trans hk m.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hk⟩, rfl⟩

/-- When `π.sign m = false`, `typeBInvAtPos π m` is bounded above by `m.1`. -/
theorem typeBInvAtPos_le_of_sign_false {π : SignedPerm n} {m : Fin n} (hm : π.sign m = false) :
    typeBInvAtPos π m ≤ m.1 := by
  rw [typeBInvAtPos_of_sign_false hm]
  have h := card_lt_add_card_gt_perm π.perm m
  omega

/-- When `π.sign m = true`, `typeBInvAtPos π m` equals `m.1 + 1` plus the number of earlier
positions with smaller unsigned value, so `m.1 + 1 ≤ typeBInvAtPos π m`. -/
theorem typeBInvAtPos_eq_of_sign_true {π : SignedPerm n} {m : Fin n} (hm : π.sign m = true) :
    typeBInvAtPos π m =
      m.1 + 1 + #(Finset.univ.filter fun r : Fin n ↦ r < m ∧ π.perm r < π.perm m) := by
  rw [typeBInvAtPos_of_sign_true hm]
  have h := card_lt_add_card_gt_perm π.perm m
  omega

/-- Every negative coordinate `m` contributes at least `m.1 + 1` type-$B$ inversions. -/
theorem add_one_le_typeBInvAtPos_of_sign_true {π : SignedPerm n} {m : Fin n}
    (hm : π.sign m = true) : m.1 + 1 ≤ typeBInvAtPos π m := by
  rw [typeBInvAtPos_eq_of_sign_true hm]; omega

/-- Sharp coordinatewise upper bound `typeBInvAtPos π m ≤ 2 * m.1 + 1`. -/
theorem typeBInvAtPos_le (π : SignedPerm n) (m : Fin n) :
    typeBInvAtPos π m ≤ 2 * m.1 + 1 := by
  have h := card_lt_add_card_gt_perm π.perm m
  rw [typeBInvAtPos_def]
  split_ifs <;> omega

theorem typeBInvAtPos_lt (π : SignedPerm n) (m : Fin n) :
    typeBInvAtPos π m < 2 * m.1 + 2 :=
  Nat.lt_succ_of_le (typeBInvAtPos_le π m)

/-- The longest element $\pi_0 = [-1, -2, \dots, -n] \in B_n$ (`perm = 1`, all signs `true`). -/
def longestTypeBElem (n : ℕ) : SignedPerm n :=
  ⟨1, fun _ ↦ true⟩

lemma longestTypeBElem_def (n : ℕ) : longestTypeBElem n = ⟨1, fun _ ↦ true⟩ := by rfl

@[simp, grind =] lemma longestTypeBElem_perm (n : ℕ) : (longestTypeBElem n).perm = 1 := by rfl

@[simp, grind =] lemma longestTypeBElem_sign (n : ℕ) (k : Fin n) :
    (longestTypeBElem n).sign k = true := by
  rfl

/-- `longestTypeBElem n` is a central involution in `SignedPerm n` (`\pi_0^2 = 1`). -/
@[simp, grind =] theorem longestTypeBElem_mul_self (n : ℕ) :
    longestTypeBElem n * longestTypeBElem n = 1 :=
  SignedPerm.ext (mul_one 1) (funext fun _ ↦ rfl)

@[simp, grind =] theorem longestTypeBElem_inv (n : ℕ) :
    (longestTypeBElem n)⁻¹ = longestTypeBElem n :=
  inv_eq_iff_mul_eq_one.mpr (longestTypeBElem_mul_self n)

lemma longestTypeBElem_mul_perm (π : SignedPerm n) :
    (longestTypeBElem n * π).perm = π.perm :=
  one_mul π.perm

lemma longestTypeBElem_mul_sign (π : SignedPerm n) (k : Fin n) :
    (longestTypeBElem n * π).sign k = !(π.sign k) := by
  simp [SignedPerm.mul_sign]

/-- Additive complementation of positional type-$B$ inversions under left-multiplication by
`longestTypeBElem n`: `typeBInvAtPos (π₀ * π) m + typeBInvAtPos π m = 2 * m.1 + 1`. -/
theorem typeBInvAtPos_longestTypeBElem_mul_add (π : SignedPerm n) (m : Fin n) :
    typeBInvAtPos (longestTypeBElem n * π) m + typeBInvAtPos π m = 2 * m.1 + 1 := by
  have hcard := card_lt_add_card_gt_perm π.perm m
  simp only [typeBInvAtPos_def, longestTypeBElem_mul_sign, longestTypeBElem_mul_perm]
  cases hs : π.sign m <;> simp <;> omega

/-- Coordinatewise inversion complementation under left-multiplication by `longestTypeBElem n`. -/
theorem typeBInvAtPos_longestTypeBElem_mul (π : SignedPerm n) (m : Fin n) :
    typeBInvAtPos (longestTypeBElem n * π) m = 2 * m.1 + 1 - typeBInvAtPos π m := by
  have h := typeBInvAtPos_longestTypeBElem_mul_add π m
  omega

@[simp, grind =] theorem typeBInvAtPos_longestTypeBElem (m : Fin n) :
    typeBInvAtPos (longestTypeBElem n) m = 2 * m.1 + 1 := by
  simpa using typeBInvAtPos_longestTypeBElem_mul (1 : SignedPerm n) m

private lemma sum_fin_two_mul_add_one : ∀ d : ℕ, ∑ m : Fin d, (2 * m.1 + 1) = d ^ 2
  | 0 => rfl
  | d + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_fin_two_mul_add_one d]
    ring

/-- The longest element $\pi_0 \in B_n$ has $\mathrm{inv}_B(\pi_0) = n^2$. -/
@[simp] theorem typeBInv_longestTypeBElem (n : ℕ) :
    typeBInv (longestTypeBElem n) = n ^ 2 := by
  simp [typeBInv_def, sum_fin_two_mul_add_one]

/-- Additive total inversion identity `typeBInv (π₀ * π) + typeBInv π = n ^ 2`. -/
theorem typeBInv_longestTypeBElem_mul_add (π : SignedPerm n) :
    typeBInv (longestTypeBElem n * π) + typeBInv π = n ^ 2 := by
  rw [typeBInv_def, typeBInv_def, ← Finset.sum_add_distrib]
  simp_rw [typeBInvAtPos_longestTypeBElem_mul_add]
  exact sum_fin_two_mul_add_one n

/-- Global upper bound `typeBInv π ≤ n ^ 2` for every signed permutation `π : SignedPerm n`. -/
theorem typeBInv_le_sq (π : SignedPerm n) : typeBInv π ≤ n ^ 2 := by
  have h := typeBInv_longestTypeBElem_mul_add π
  omega

/-- Left-multiplying `π` by the longest element $\pi_0$ complements its type-$B$ inversion count:
$\mathrm{inv}_B(\pi_0 \pi) = n^2 - \mathrm{inv}_B(\pi)$. -/
theorem typeBInv_longestTypeBElem_mul (π : SignedPerm n) :
    typeBInv (longestTypeBElem n * π) = n ^ 2 - typeBInv π := by
  have h := typeBInv_longestTypeBElem_mul_add π
  omega

/-- Deleting `Fin.last n` preserves all earlier positional type-$B$ inversion counts:
`typeBInvAtPos (deleteLast π) i = typeBInvAtPos π i.castSucc`. -/
@[simp, grind =] theorem typeBInvAtPos_deleteLast (π : SignedPerm (n + 1)) (i : Fin n) :
    typeBInvAtPos (deleteLast π) i = typeBInvAtPos π i.castSucc := by
  have hlt : #(Finset.univ.filter fun r : Fin n ↦
        r < i ∧ (deleteLast π).perm r < (deleteLast π).perm i) =
      #(Finset.univ.filter fun r : Fin (n + 1) ↦
        r < i.castSucc ∧ π.perm r < π.perm i.castSucc) := by
    refine Finset.card_bij (fun r _ ↦ r.castSucc) (fun r hr ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun r hr ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hr.1, ?_⟩
      rw [← succAbove_deleteLast_perm π r, ← succAbove_deleteLast_perm π i]
      exact (Fin.succAbove_lt_succAbove_iff).mpr hr.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hrlt : r.1 < n := lt_trans hr.1 i.isLt
      have hrc : (⟨r.1, hrlt⟩ : Fin n).castSucc = r := Fin.ext rfl
      refine ⟨⟨r.1, hrlt⟩, ?_, hrc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hr.1, (Fin.succAbove_lt_succAbove_iff (p := π.perm (Fin.last n))).mp ?_⟩
      rw [succAbove_deleteLast_perm, succAbove_deleteLast_perm, hrc]
      exact hr.2
  have hgt : #(Finset.univ.filter fun r : Fin n ↦
        r < i ∧ (deleteLast π).perm i < (deleteLast π).perm r) =
      #(Finset.univ.filter fun r : Fin (n + 1) ↦
        r < i.castSucc ∧ π.perm i.castSucc < π.perm r) := by
    refine Finset.card_bij (fun r _ ↦ r.castSucc) (fun r hr ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun r hr ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hr.1, ?_⟩
      rw [← succAbove_deleteLast_perm π r, ← succAbove_deleteLast_perm π i]
      exact (Fin.succAbove_lt_succAbove_iff).mpr hr.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hrlt : r.1 < n := lt_trans hr.1 i.isLt
      have hrc : (⟨r.1, hrlt⟩ : Fin n).castSucc = r := Fin.ext rfl
      refine ⟨⟨r.1, hrlt⟩, ?_, hrc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hr.1, (Fin.succAbove_lt_succAbove_iff (p := π.perm (Fin.last n))).mp ?_⟩
      rw [succAbove_deleteLast_perm, succAbove_deleteLast_perm, hrc]
      exact hr.2
  simp only [typeBInvAtPos_def, deleteLast_sign, hlt, hgt]

/-- Explicit formula for `typeBInvAtPos π (Fin.last n)` in terms of `π.perm (Fin.last n)` and
`π.sign (Fin.last n)`. -/
theorem typeBInvAtPos_last (π : SignedPerm (n + 1)) :
    typeBInvAtPos π (Fin.last n) =
      if π.sign (Fin.last n) = false then n - (π.perm (Fin.last n)).1
      else n + 1 + (π.perm (Fin.last n)).1 := by
  have hlt : #(Finset.univ.filter fun r : Fin (n + 1) ↦
      r < Fin.last n ∧ π.perm r < π.perm (Fin.last n)) = (π.perm (Fin.last n)).1 := by
    refine (Finset.card_bij (fun r _ ↦ (π.perm r).1) (fun r hr ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ π.perm.injective (Fin.ext h)) (fun k hk ↦ ?_)).trans
      (Finset.card_range (π.perm (Fin.last n)).1)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr.2
    · rw [Finset.mem_range] at hk
      let y : Fin (n + 1) := ⟨k, lt_trans hk (π.perm (Fin.last n)).isLt⟩
      refine ⟨π.perm.symm y, ?_, by simp [y]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, π.perm.apply_symm_apply]
      have hne : π.perm.symm y ≠ Fin.last n := fun h ↦ by
        have hy : y = π.perm (Fin.last n) := by rw [← π.perm.apply_symm_apply y, h]
        have hv := congrArg Fin.val hy; dsimp [y] at hv; omega
      exact ⟨lt_of_le_of_ne (Fin.le_last _) hne, hk⟩
  have hsum := card_lt_add_card_gt_perm π.perm (Fin.last n)
  simp only [Fin.val_last] at hsum
  have hgt : #(Finset.univ.filter fun r : Fin (n + 1) ↦
      r < Fin.last n ∧ π.perm (Fin.last n) < π.perm r) = n - (π.perm (Fin.last n)).1 := by
    omega
  rw [typeBInvAtPos_def, hlt, hgt]
  have hp := (π.perm (Fin.last n)).isLt
  split_ifs <;> omega

/-- Exact integer formula for the last-coordinate inversion count in terms of
`j = π.signedVal (Fin.last n)`: `(n + 1) - j` when `0 < j`, and `(n + 1) - j - 1` when `j < 0`. -/
theorem coe_typeBInvAtPos_last (π : SignedPerm (n + 1)) :
    (typeBInvAtPos π (Fin.last n) : ℤ) =
      if 0 < π.signedVal (Fin.last n) then
        (n + 1 : ℤ) - π.signedVal (Fin.last n)
      else
        (n + 1 : ℤ) - π.signedVal (Fin.last n) - 1 := by
  rw [typeBInvAtPos_last, SignedPerm.signedVal_def]
  have hp := (π.perm (Fin.last n)).isLt
  by_cases hs : π.sign (Fin.last n) = true
  · simp only [hs, Bool.true_eq_false, ↓reduceIte, neg_one_mul]
    have hn : ¬ ((0 : ℤ) < -(((π.perm (Fin.last n)).1 : ℤ) + 1)) := by omega
    simp only [hn, ↓reduceIte]
    omega
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hp_pos : (0 : ℤ) < ((π.perm (Fin.last n)).1 : ℤ) + 1 := by omega
    simp only [hp_pos, ↓reduceIte]
    omega

/-- Coset deletion decomposition of `typeBInv` on `SignedPerm (n + 1)`:
`typeBInv π = typeBInv (deleteLast π) + typeBInvAtPos π (Fin.last n)`. -/
theorem typeBInv_eq_deleteLast_add (π : SignedPerm (n + 1)) :
    typeBInv π = typeBInv (deleteLast π) + typeBInvAtPos π (Fin.last n) := by
  rw [typeBInv_def, Fin.sum_univ_castSucc, typeBInv_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (typeBInvAtPos_deleteLast π i).symm

/-- Coset deletion formula for `(typeBInv π : ℤ)` in terms of `j = π.signedVal (Fin.last n)`:
equals `(n + 1) - j + typeBInv (deleteLast π)` if `j > 0`, and
`(n + 1) - j - 1 + typeBInv (deleteLast π)` if `j < 0`. -/
theorem coe_typeBInv_eq_deleteLast (π : SignedPerm (n + 1)) :
    (typeBInv π : ℤ) =
      if 0 < π.signedVal (Fin.last n) then
        (n + 1 : ℤ) - π.signedVal (Fin.last n) + typeBInv (deleteLast π)
      else
        (n + 1 : ℤ) - π.signedVal (Fin.last n) - 1 + typeBInv (deleteLast π) := by
  rw [typeBInv_eq_deleteLast_add, Nat.cast_add, coe_typeBInvAtPos_last]
  split_ifs <;> ring

private def lastInvEquiv (n : ℕ) : Fin (n + 1) × Bool ≃ Fin (2 * n + 2) where
  toFun pb :=
    if pb.2 then ⟨n + 1 + pb.1.1, by omega⟩
    else ⟨n - pb.1.1, by omega⟩
  invFun r :=
    if h : r.1 ≤ n then (⟨n - r.1, by omega⟩, false)
    else (⟨r.1 - (n + 1), by omega⟩, true)
  left_inv := fun ⟨p, b⟩ ↦ by
    cases b
    · dsimp only
      have hle : n - p.1 ≤ n := Nat.sub_le n p.1
      simp only [Bool.false_eq_true, ↓reduceIte, hle, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; have := p.isLt; omega)) rfl
    · dsimp only
      have hnle : ¬ (n + 1 + p.1 ≤ n) := by omega
      simp only [↓reduceIte, hnle, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  right_inv r := by
    dsimp only
    by_cases hle : r.1 ≤ n
    · simp only [hle, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · simp only [hle, ↓reduceDIte, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)

/-- Equivalence `SignedPerm (n + 1) ≃ SignedPerm n × Fin (2 * n + 2)` splitting a signed
permutation into `deleteLast π` and its last-coordinate inversion count
`⟨typeBInvAtPos π (Fin.last n), _⟩`. -/
def deleteLastEquiv (n : ℕ) : SignedPerm (n + 1) ≃ SignedPerm n × Fin (2 * n + 2) where
  toFun π := (deleteLast π, ⟨typeBInvAtPos π (Fin.last n), typeBInvAtPos_lt π (Fin.last n)⟩)
  invFun tr :=
    let pb := (lastInvEquiv n).symm tr.2
    insertLast tr.1 pb.1 pb.2
  left_inv π := by
    dsimp only
    have hlast : (⟨typeBInvAtPos π (Fin.last n), typeBInvAtPos_lt π (Fin.last n)⟩ :
        Fin (2 * n + 2)) = lastInvEquiv n (π.perm (Fin.last n), π.sign (Fin.last n)) := by
      apply Fin.ext
      dsimp only
      rw [typeBInvAtPos_last]
      dsimp [lastInvEquiv]
      cases π.sign (Fin.last n) <;> rfl
    rw [hlast, Equiv.symm_apply_apply, insertLast_deleteLast]
  right_inv := fun ⟨τ, r⟩ ↦ by
    dsimp only
    refine Prod.ext (deleteLast_insertLast τ _ _) ?_
    apply Fin.ext
    dsimp only
    rw [typeBInvAtPos_last, insertLast_sign_last, insertLast_perm_last]
    have hr : lastInvEquiv n ((lastInvEquiv n).symm r) = r :=
      (lastInvEquiv n).apply_symm_apply r
    generalize (lastInvEquiv n).symm r = pb at hr ⊢
    have hv := congrArg Fin.val hr
    dsimp [lastInvEquiv] at hv
    cases hb : pb.2 <;> simp_all

@[simp, grind =] lemma deleteLastEquiv_fst (π : SignedPerm (n + 1)) :
    (deleteLastEquiv n π).1 = deleteLast π := by
  rfl

@[simp, grind =] lemma deleteLastEquiv_snd_val (π : SignedPerm (n + 1)) :
    ((deleteLastEquiv n π).2).1 = typeBInvAtPos π (Fin.last n) := by
  rfl

@[simp, grind =] lemma deleteLast_deleteLastEquiv_symm (τ : SignedPerm n) (r : Fin (2 * n + 2)) :
    deleteLast ((deleteLastEquiv n).symm (τ, r)) = τ :=
  congrArg Prod.fst ((deleteLastEquiv n).apply_symm_apply (τ, r))

@[simp, grind =] lemma typeBInvAtPos_deleteLastEquiv_symm_castSucc (τ : SignedPerm n)
    (r : Fin (2 * n + 2)) (i : Fin n) :
    typeBInvAtPos ((deleteLastEquiv n).symm (τ, r)) i.castSucc = typeBInvAtPos τ i := by
  rw [← typeBInvAtPos_deleteLast, deleteLast_deleteLastEquiv_symm]

@[simp, grind =] lemma typeBInvAtPos_deleteLastEquiv_symm_last (τ : SignedPerm n)
    (r : Fin (2 * n + 2)) :
    typeBInvAtPos ((deleteLastEquiv n).symm (τ, r)) (Fin.last n) = r.1 :=
  congrArg (fun p ↦ p.2.1) ((deleteLastEquiv n).apply_symm_apply (τ, r))

@[simp, grind =] theorem typeBInv_deleteLastEquiv_symm (τ : SignedPerm n) (r : Fin (2 * n + 2)) :
    typeBInv ((deleteLastEquiv n).symm (τ, r)) = typeBInv τ + r.1 := by
  rw [typeBInv_eq_deleteLast_add, deleteLast_deleteLastEquiv_symm,
    typeBInvAtPos_deleteLastEquiv_symm_last]

private def invTableInv : (n : ℕ) → ((m : Fin n) → Fin (2 * m.1 + 2)) → SignedPerm n
  | 0, _ => 1
  | d + 1, f =>
    (deleteLastEquiv d).symm (invTableInv d (fun i ↦ f i.castSucc), f (Fin.last d))

private lemma invTableInv_left_inv :
    ∀ (n : ℕ) (π : SignedPerm n),
      invTableInv n (fun m ↦ ⟨typeBInvAtPos π m, typeBInvAtPos_lt π m⟩) = π
  | 0, π => SignedPerm.ext (Equiv.Perm.ext fun m ↦ Fin.elim0 m) (funext fun m ↦ Fin.elim0 m)
  | d + 1, π => by
    simp only [invTableInv]
    have hfun : (fun i : Fin d ↦
        (⟨typeBInvAtPos π i.castSucc, typeBInvAtPos_lt π i.castSucc⟩ : Fin (2 * i.1 + 2))) =
        (fun i : Fin d ↦
          ⟨typeBInvAtPos (deleteLast π) i, typeBInvAtPos_lt (deleteLast π) i⟩) := by
      funext i
      ext
      exact (typeBInvAtPos_deleteLast π i).symm
    rw [hfun, invTableInv_left_inv d (deleteLast π)]
    exact (deleteLastEquiv d).symm_apply_apply π

private lemma invTableInv_right_inv :
    ∀ (n : ℕ) (f : (m : Fin n) → Fin (2 * m.1 + 2)) (m : Fin n),
      typeBInvAtPos (invTableInv n f) m = (f m).1
  | 0, _, m => Fin.elim0 m
  | d + 1, f, m => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) m
    · exact typeBInvAtPos_deleteLastEquiv_symm_last _ _
    · rw [invTableInv, typeBInvAtPos_deleteLastEquiv_symm_castSucc,
        invTableInv_right_inv d (fun j ↦ f j.castSucc) i]

/-- Exact bijection `SignedPerm n ≃ ((m : Fin n) → Fin (2 * m.1 + 2))` sending every signed
permutation `π` to its bounded positional type-$B$ inversion vector
`m ↦ ⟨typeBInvAtPos π m, _⟩`. -/
def typeBInvTableEquiv (n : ℕ) : SignedPerm n ≃ ((m : Fin n) → Fin (2 * m.1 + 2)) where
  toFun π m := ⟨typeBInvAtPos π m, typeBInvAtPos_lt π m⟩
  invFun := invTableInv n
  left_inv := invTableInv_left_inv n
  right_inv f := funext fun m ↦ Fin.ext (invTableInv_right_inv n f m)

@[simp, grind =] lemma typeBInvTableEquiv_apply_val (π : SignedPerm n) (m : Fin n) :
    (typeBInvTableEquiv n π m).1 = typeBInvAtPos π m := by
  rfl

@[simp, grind =] lemma typeBInvAtPos_typeBInvTableEquiv_symm
    (f : (m : Fin n) → Fin (2 * m.1 + 2)) (m : Fin n) :
    typeBInvAtPos ((typeBInvTableEquiv n).symm f) m = (f m).1 :=
  congrArg (fun g ↦ (g m).1) ((typeBInvTableEquiv n).apply_symm_apply f)

@[simp, grind =] theorem typeBInv_typeBInvTableEquiv_symm (f : (m : Fin n) → Fin (2 * m.1 + 2)) :
    typeBInv ((typeBInvTableEquiv n).symm f) = ∑ m : Fin n, (f m).1 := by
  simp [typeBInv_def]

/-- A signed permutation has `0` inversions of type $B$ if and only if it is the identity `1`. -/
@[simp, grind =] theorem typeBInv_eq_zero_iff (π : SignedPerm n) :
    typeBInv π = 0 ↔ π = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ typeBInv_one n⟩
  rw [typeBInv_def, Finset.sum_eq_zero_iff] at h
  apply (typeBInvTableEquiv n).injective
  funext m
  ext
  simpa using h m (Finset.mem_univ m)

/-- The concrete signed permutation $\pi = [5, -1, 2, -4, 6, 3] \in B_6$. -/
@[expose] def examplePerm6 : SignedPerm 6 where
  perm := Equiv.swap 0 4 * Equiv.swap 4 5 * Equiv.swap 5 2 * Equiv.swap 2 1
  sign := ![false, true, false, true, false, false]

/-- Verification that `examplePerm6` has one-line signed values `[5, -1, 2, -4, 6, 3]`. -/
theorem signedVal_examplePerm6 :
    (fun k : Fin 6 ↦ examplePerm6.signedVal k) = ![5, -1, 2, -4, 6, 3] := by
  funext k
  rw [SignedPerm.signedVal_def]
  fin_cases k <;> decide

/-- Verification that `examplePerm6` (`[5, -1, 2, -4, 6, 3]`) has inversion table
`![3, 0, 6, 1, 2, 0]`. -/
theorem typeBInvTable_examplePerm6 :
    typeBInvTable examplePerm6 = ![3, 0, 6, 1, 2, 0] := by
  funext k
  fin_cases k <;> decide

/-- Verification that `examplePerm6` (`[5, -1, 2, -4, 6, 3]`) has `12` inversions of type $B$. -/
theorem typeBInv_examplePerm6 : typeBInv examplePerm6 = 12 := by
  rw [← sum_typeBInvTable, typeBInvTable_examplePerm6]
  decide

end TypeBInversions

end Papers.arxiv_2408_02424
