module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adenbaum, Jennifer Elder, Pamela E.
   Harris, J. Carlos Martínez Mori, "Boolean intervals in the weak Bruhat order of a finite
   Coxeter group", arXiv:2403.07989, https://arxiv.org/abs/2403.07989. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import Papers.arxiv_2403_07989.GraphIndepCount

import TauCeti.GroupTheory.Coxeter.ExchangeCondition

/-!
# Type-`D_n` Inversion Count and Coxeter System on Even-Signed Permutations

This module formalizes under standard Lean axioms the type-`D_n` inversion count, simple
reflections, presentation orders, strong exchange condition, Coxeter length formula, and right
descent characterizations on `SignedPerm.typeDSubgroup n` for Section 3.3 of Adenbaum, Elder,
Harris, and Martínez Mori (`arXiv:2403.07989v1`).

## Main declarations

* `Papers.arxiv_2403_07989.typeDInvCount`, `Papers.arxiv_2403_07989.typeDInvCount_add_negCount`:
  type-`D_n` inversion count on `SignedPerm n` and its relation to the type-`B_n` inversion count.
* `Papers.arxiv_2403_07989.typeDSimple`,
  `Papers.arxiv_2403_07989.orderOf_typeDSimple_mul_typeDSimple`: simple reflections of
  `SignedPerm.typeDSubgroup n` indexed by `Fin (typeDNumGen n)` and their pairwise product orders
  matching `typeDCoxeterMatrix n`.
* `Papers.arxiv_2403_07989.typeDCoxeterSystem`,
  `Papers.arxiv_2403_07989.typeDCoxeterSystem_length`: Coxeter system of type `D_n` on
  `SignedPerm.typeDSubgroup n` and equality of Coxeter length with `typeDInvCount`.
* `Papers.arxiv_2403_07989.isRightDescent_typeDCoxeterSystem_zero_iff`,
  `Papers.arxiv_2403_07989.isRightDescent_typeDCoxeterSystem_one_iff`,
  `Papers.arxiv_2403_07989.isRightDescent_typeDCoxeterSystem_add_two_iff`: signed one-line
  characterizations of right descents in `typeDCoxeterSystem (m + 2)`.

## Source correspondence

* Section 3.3, Figure 5 and Coxeter presentation of `D_n` (`main.tex`,
  lines 575–624) — `typeDInvCount`, `typeDSimple`, `orderOf_typeDSimple_mul_typeDSimple`,
  `typeDCoxeterSystem`, `typeDCoxeterSystem_length`,
  `isRightDescent_typeDCoxeterSystem_zero_iff`, `isRightDescent_typeDCoxeterSystem_one_iff`,
  `isRightDescent_typeDCoxeterSystem_add_two_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_07989

open CoxeterSystem

/-- Intrinsic type-`D` inversion count of `w : SignedPerm n`: strict pairs `i < j` with
`w.signedVal j < w.signedVal i` or `w.signedVal i + w.signedVal j < 0`. -/
def typeDInvCount {n : ℕ} (w : SignedPerm n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card

/-- Explicit unfolding of `typeDInvCount`. -/
theorem typeDInvCount_def {n : ℕ} (w : SignedPerm n) :
    typeDInvCount w =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := by rfl

/-- Relationship between the type-`D` and type-`B` inversion counts:
`typeDInvCount w + w.negCount = w.invCount`. -/
theorem typeDInvCount_add_negCount {n : ℕ} (w : SignedPerm n) :
    typeDInvCount w + w.negCount = w.invCount := by
  rw [typeDInvCount_def, SignedPerm.invCount_def, add_assoc]; congr 1
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hlt : S.filter (fun p ↦ p.1 < p.2) = Finset.univ.filter (fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) := by
    ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hlt, hs⟩, fun ⟨hlt, hs⟩ ↦ ⟨⟨hlt.le, hs⟩, hlt⟩⟩
  have hdiag : (S.filter (fun p ↦ ¬ p.1 < p.2)).card = w.negCount := by
    rw [w.negCount_eq_card_signedVal_lt_zero]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain rfl : i = j := le_antisymm hp.1.1 (not_lt.mp hp.2); omega
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext heq ((le_antisymm h₁.1.1 (not_lt.mp h₁.2)).symm.trans
        (heq.trans (le_antisymm h₂.1.1 (not_lt.mp h₂.2))))
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨(i, i), by simp [S, show w.signedVal i + w.signedVal i < 0 by omega], rfl⟩
  rwa [hlt, hdiag] at hsplit

/-- Subtraction form of `typeDInvCount_add_negCount`. -/
theorem typeDInvCount_eq_invCount_sub_negCount {n : ℕ} (w : SignedPerm n) :
    typeDInvCount w = w.invCount - w.negCount := by
  have := typeDInvCount_add_negCount w; omega

/-- The identity signed permutation has type-`D` inversion count `0`. -/
@[simp, grind =]
theorem typeDInvCount_one (n : ℕ) : typeDInvCount (1 : SignedPerm n) = 0 := by
  rw [typeDInvCount_eq_invCount_sub_negCount, SignedPerm.invCount_one, SignedPerm.negCount_one]

/-- For `w ∈ SignedPerm.typeDSubgroup n`, `typeDInvCount w = 0` holds iff `w = 1`. -/
theorem typeDInvCount_eq_zero_iff_of_mem_typeDSubgroup {n : ℕ} {w : SignedPerm n}
    (hw : w ∈ SignedPerm.typeDSubgroup n) : typeDInvCount w = 0 ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ typeDInvCount_one n⟩
  have hle : w.negCount ≤ 1 := by
    rw [w.negCount_eq_card_signedVal_lt_zero]; by_contra hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (not_le.mp hgt)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [typeDInvCount_def, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero] at h
    have hbad : ∀ a b : Fin n, a < b → w.signedVal a + w.signedVal b < 0 → False :=
        fun a b hab hs ↦ by
      have hm : (a, b) ∈ Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hab, hs⟩
      rw [h.2] at hm; simp at hm
    rcases lt_or_gt_of_ne hij with hlt | hgt' <;> [exact hbad i j hlt (by omega);
      exact hbad j i hgt' (by omega)]
  obtain ⟨r, hr⟩ := (SignedPerm.mem_typeDSubgroup_iff w).mp hw
  have hneg0 : w.negCount = 0 := by omega
  exact (SignedPerm.invCount_eq_zero_iff w).mp (by rw [← typeDInvCount_add_negCount w, h, hneg0])

/-- Right multiplication by `SignedPerm.flipGen 0` preserves `typeDInvCount`. -/
@[simp]
theorem typeDInvCount_mul_flipGen_zero {m : ℕ} (w : SignedPerm (m + 1)) :
    typeDInvCount (w * SignedPerm.flipGen 0) = typeDInvCount w := by
  have hflip : SignedPerm.flipGen (0 : Fin (m + 1)) = SignedPerm.signedRevRange 0 0 := by
    refine SignedPerm.ext (by simp) (funext fun k ↦ ?_)
    simp only [SignedPerm.flipGen_sign, SignedPerm.signedRevRange_sign, Fin.zero_le, true_and]
    congr 1; exact propext ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm h (Fin.zero_le k)⟩
  have hneg : (w * SignedPerm.flipGen 0).negCount =
      if w.IsNegative 0 then w.negCount - 1 else w.negCount + 1 := by
    rw [hflip, ← SignedPerm.reverseInterval_eq_mul_signedRevRange,
      SignedPerm.negCount_reverseInterval_self]
  have h1 := typeDInvCount_add_negCount (w * SignedPerm.flipGen 0)
  have h2 := typeDInvCount_add_negCount w
  rw [SignedPerm.invCount_mul_flipGen_zero, hneg] at h1
  by_cases hn : w.IsNegative 0
  · have : 1 ≤ w.negCount := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
    rw [ite_eq_left hn, ite_eq_left hn] at h1; omega
  · rw [ite_eq_right hn, ite_eq_right hn] at h1; omega

private theorem signedVal_flipGen_zero_mul {m : ℕ} (w : SignedPerm (m + 1)) (k : Fin (m + 1)) :
    (SignedPerm.flipGen 0 * w).signedVal k =
      if w.signedVal k = 1 then -1 else if w.signedVal k = -1 then 1 else w.signedVal k := by
  rw [SignedPerm.signedVal_mul, SignedPerm.signedVal_flipGen, SignedPerm.signedVal_def]
  by_cases hp0 : w.perm k = 0 <;> by_cases hs : w.sign k = true <;> simp [hp0, hs] <;> omega

/-- Left multiplication by `SignedPerm.flipGen 0` preserves `typeDInvCount`. -/
@[simp]
theorem typeDInvCount_flipGen_zero_mul {m : ℕ} (w : SignedPerm (m + 1)) :
    typeDInvCount (SignedPerm.flipGen 0 * w) = typeDInvCount w := by
  rw [typeDInvCount_def, typeDInvCount_def]
  congr 1 <;> {
    congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedVal_flipGen_zero_mul]
    refine and_congr_right fun hij ↦ ?_
    have hnat : (w.signedVal i).natAbs ≠ (w.signedVal j).natAbs := fun hn ↦ by
      simp only [SignedPerm.natAbs_signedVal] at hn
      exact hij.ne (w.perm.injective (Fin.ext (Nat.succ.inj hn)))
    have := w.signedVal_ne_zero i; have := w.signedVal_ne_zero j; split_ifs <;> omega }

/-- Right multiplication by `SignedPerm.swapGen r` changes `typeDInvCount` by `±1`. -/
theorem typeDInvCount_mul_swapGen {n : ℕ} (w : SignedPerm n) (r : Fin (n - 1)) :
    typeDInvCount (w * SignedPerm.swapGen r) =
      if w.signedVal ⟨r.val + 1, by omega⟩ < w.signedVal ⟨r.val, by omega⟩
      then typeDInvCount w - 1 else typeDInvCount w + 1 := by
  have hneg : (w * SignedPerm.swapGen r).negCount = w.negCount := by
    rw [SignedPerm.negCount_def, SignedPerm.negCount_def]
    exact Finset.card_equiv (SignedPerm.swapGen r).perm fun k ↦ by simp [SignedPerm.isNegative_iff]
  have h1 := typeDInvCount_add_negCount (w * SignedPerm.swapGen r)
  have h2 := typeDInvCount_add_negCount w
  rw [SignedPerm.invCount_mul_swapGen, hneg] at h1
  by_cases hlt : w.signedVal ⟨r.val + 1, by omega⟩ < w.signedVal ⟨r.val, by omega⟩
  · have hpos : 1 ≤ typeDInvCount w := Nat.add_pos_left (Finset.card_pos.mpr
      ⟨(⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨by omega, hlt⟩⟩) _
    rw [ite_eq_left hlt] at h1 ⊢; omega
  · rw [ite_eq_right hlt] at h1 ⊢; omega

private abbrev swapGenZero (m : ℕ) : SignedPerm (m + 2) := SignedPerm.swapGen ⟨0, by omega⟩
private abbrev forkGenZero (m : ℕ) : SignedPerm (m + 2) :=
  SignedPerm.flipGen 0 * swapGenZero m * SignedPerm.flipGen 0

/-- Right multiplication by the fork reflection changes `typeDInvCount` by `±1`. -/
theorem typeDInvCount_mul_forkGen {m : ℕ} (w : SignedPerm (m + 2)) :
    typeDInvCount (w * (SignedPerm.flipGen 0 * SignedPerm.swapGen ⟨0, by omega⟩ *
      SignedPerm.flipGen 0)) =
      if w.signedVal 0 + w.signedVal 1 < 0
      then typeDInvCount w - 1 else typeDInvCount w + 1 := by
  have hassoc : w * forkGenZero m = ((w * SignedPerm.flipGen 0) * swapGenZero m) *
      SignedPerm.flipGen 0 := by simp only [forkGenZero, mul_assoc]
  change typeDInvCount (w * forkGenZero m) = _
  rw [hassoc, typeDInvCount_mul_flipGen_zero, typeDInvCount_mul_swapGen,
    typeDInvCount_mul_flipGen_zero]
  have h10 : (1 : Fin (m + 2)) ≠ 0 := fun h ↦ by simpa using congrArg Fin.val h
  change (if (w * SignedPerm.flipGen 0).signedVal 1 < (w * SignedPerm.flipGen 0).signedVal 0
    then typeDInvCount w - 1 else typeDInvCount w + 1) = _
  rw [SignedPerm.signedVal_mul_flipGen, SignedPerm.signedVal_mul_flipGen,
    ite_eq_right h10, ite_eq_left rfl]
  split_ifs <;> omega

private theorem val_lt_of_typeDNumGen {m : ℕ} (i : Fin (typeDNumGen (m + 2))) : i.val < m + 2 :=
  i.isLt.trans_eq (typeDNumGen_eq_self (by omega))

private def typeDSwapIdx {m : ℕ} (i : Fin (typeDNumGen (m + 2))) : Fin (m + 1) :=
  have := val_lt_of_typeDNumGen i
  if (i : ℕ) = 0 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩

@[simp] private theorem val_typeDSwapIdx {m : ℕ} (i : Fin (typeDNumGen (m + 2))) :
    (typeDSwapIdx i : ℕ) = if (i : ℕ) = 0 then 0 else i.val - 1 := by
  dsimp only [typeDSwapIdx]; split_ifs <;> rfl

private def typeDSimpleVal {m : ℕ} (i : Fin (typeDNumGen (m + 2))) : SignedPerm (m + 2) :=
  if (i : ℕ) = 1 then forkGenZero m else SignedPerm.swapGen (typeDSwapIdx i)

private theorem typeDSimpleVal_eq_swapGen {m : ℕ} {i : Fin (typeDNumGen (m + 2))}
    (hi : (i : ℕ) ≠ 1) : typeDSimpleVal i = SignedPerm.swapGen (typeDSwapIdx i) :=
  ite_eq_right hi

private theorem typeDSimpleVal_mem_typeDSubgroup {m : ℕ} (i : Fin (typeDNumGen (m + 2))) :
    typeDSimpleVal i ∈ SignedPerm.typeDSubgroup (m + 2) := by
  dsimp only [typeDSimpleVal]; split_ifs
  · have hconj := (SignedPerm.typeDSubgroup_normal (m + 2)).conj_mem _
      (SignedPerm.permEmbedHom_mem_typeDSubgroup (swapGenZero m).perm) (SignedPerm.flipGen 0)
    rwa [SignedPerm.flipGen_inv] at hconj
  · exact SignedPerm.permEmbedHom_mem_typeDSubgroup (SignedPerm.swapGen _).perm

/-- Simple reflections of `SignedPerm.typeDSubgroup n` indexed by `Fin (typeDNumGen n)` to match
`typeDCoxeterMatrix n`: for `n = m + 2`, `0 ↦ swapGen 0`,
`1 ↦ flipGen 0 * swapGen 0 * flipGen 0`, and `k + 2 ↦ swapGen (k + 1)`. -/
def typeDSimple {n : ℕ} (i : Fin (typeDNumGen n)) : SignedPerm.typeDSubgroup n :=
  match n, i with
  | 0, i => i.elim0
  | 1, i => i.elim0
  | _ + 2, i => ⟨typeDSimpleVal i, typeDSimpleVal_mem_typeDSubgroup i⟩

/-- Underlying signed permutation of `typeDSimple 0` on `SignedPerm.typeDSubgroup (m + 2)`. -/
theorem typeDSimple_zero_val (m : ℕ) :
    (typeDSimple (n := m + 2) ⟨0, by simp⟩).1 = SignedPerm.swapGen ⟨0, by omega⟩ := by rfl

/-- Underlying signed permutation of `typeDSimple 1` on `SignedPerm.typeDSubgroup (m + 2)`. -/
theorem typeDSimple_one_val (m : ℕ) :
    (typeDSimple (n := m + 2) ⟨1, by simp⟩).1 =
      SignedPerm.flipGen 0 * SignedPerm.swapGen ⟨0, by omega⟩ * SignedPerm.flipGen 0 := by rfl

/-- Underlying signed permutation of `typeDSimple (k + 2)` on `SignedPerm.typeDSubgroup (m + 2)`. -/
@[simp] theorem typeDSimple_add_two_val {m : ℕ} (k : Fin m) :
    (typeDSimple (n := m + 2)
      ⟨k.val + 2, by have := typeDNumGen_eq_self (n := m + 2) (by omega); omega⟩).1 =
      SignedPerm.swapGen ⟨k.val + 1, by omega⟩ := by
  change typeDSimpleVal ⟨k.val + 2, _⟩ = _
  simp only [typeDSimpleVal, typeDSwapIdx, show ¬ (k.val + 2 = 1) by omega,
    show ¬ (k.val + 2 = 0) by omega, ↓reduceIte]; congr 1

private theorem nat_zero_or_one_or_add_two (n : ℕ) : n = 0 ∨ n = 1 ∨ ∃ m, n = m + 2 :=
  match n with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | m + 2 => Or.inr (Or.inr ⟨m, rfl⟩)

private theorem typeDSimpleVal_mul_self {m : ℕ} (i : Fin (typeDNumGen (m + 2))) :
    typeDSimpleVal i * typeDSimpleVal i = 1 := by
  dsimp only [typeDSimpleVal]; split_ifs
  · calc forkGenZero m * forkGenZero m
        = SignedPerm.flipGen 0 * swapGenZero m * (SignedPerm.flipGen 0 * SignedPerm.flipGen 0) *
            swapGenZero m * SignedPerm.flipGen 0 := by simp only [forkGenZero, mul_assoc]
      _ = SignedPerm.flipGen 0 * (swapGenZero m * swapGenZero m) * SignedPerm.flipGen 0 := by
            rw [SignedPerm.flipGen_mul_self, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [SignedPerm.swapGen_mul_self, mul_one, SignedPerm.flipGen_mul_self]
  · exact SignedPerm.swapGen_mul_self _

/-- Every simple reflection `typeDSimple i` is an involution in `SignedPerm.typeDSubgroup n`. -/
@[simp] theorem typeDSimple_mul_self {n : ℕ} (i : Fin (typeDNumGen n)) :
    typeDSimple i * typeDSimple i = 1 := by
  rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩
  · exact i.elim0
  · exact i.elim0
  · exact Subtype.ext (typeDSimpleVal_mul_self i)

private theorem flipZero_conj_invol {m : ℕ} (w : SignedPerm (m + 2)) :
    SignedPerm.flipGen 0 * (SignedPerm.flipGen 0 * w * SignedPerm.flipGen 0) *
      SignedPerm.flipGen 0 = w := by
  calc SignedPerm.flipGen 0 * (SignedPerm.flipGen 0 * w * SignedPerm.flipGen 0) *
        SignedPerm.flipGen 0
      = (SignedPerm.flipGen 0 * SignedPerm.flipGen 0) * w *
          (SignedPerm.flipGen 0 * SignedPerm.flipGen 0) := by simp only [mul_assoc]
    _ = w := by rw [SignedPerm.flipGen_mul_self, one_mul, mul_one]

private def flipZeroConjEquiv (m : ℕ) : SignedPerm (m + 2) ≃* SignedPerm (m + 2) where
  toFun w := SignedPerm.flipGen 0 * w * SignedPerm.flipGen 0
  invFun w := SignedPerm.flipGen 0 * w * SignedPerm.flipGen 0
  left_inv := flipZero_conj_invol
  right_inv := flipZero_conj_invol
  map_mul' a b := by
    calc SignedPerm.flipGen 0 * (a * b) * SignedPerm.flipGen 0
        = (SignedPerm.flipGen 0 * a) * (SignedPerm.flipGen 0 * SignedPerm.flipGen 0) * b *
            SignedPerm.flipGen 0 := by rw [SignedPerm.flipGen_mul_self, mul_one]; simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]

private def swapZeroOne (m : ℕ) : Equiv.Perm (Fin (typeDNumGen (m + 2))) :=
  Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩

private theorem flipZeroConjEquiv_typeDSimpleVal {m : ℕ} (i : Fin (typeDNumGen (m + 2))) :
    flipZeroConjEquiv m (typeDSimpleVal i) = typeDSimpleVal (swapZeroOne m i) := by
  have := val_lt_of_typeDNumGen i
  rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with hi | hi | hi
  · obtain rfl : i = ⟨0, by simp⟩ := Fin.ext hi
    rw [show swapZeroOne m ⟨0, by simp⟩ = ⟨1, by simp⟩ from Equiv.swap_apply_left _ _]; rfl
  · obtain rfl : i = ⟨1, by simp⟩ := Fin.ext hi
    rw [show swapZeroOne m ⟨1, by simp⟩ = ⟨0, by simp⟩ from Equiv.swap_apply_right _ _]
    exact flipZero_conj_invol (swapGenZero m)
  · have hi0 : i ≠ ⟨0, by simp⟩ := fun h ↦ by simp [h] at hi
    have hi1 : i ≠ ⟨1, by simp⟩ := fun h ↦ by simp [h] at hi
    rw [show swapZeroOne m i = i from Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    change SignedPerm.flipGen 0 * typeDSimpleVal i * SignedPerm.flipGen 0 = typeDSimpleVal i
    rw [typeDSimpleVal_eq_swapGen (by omega)]
    have hcomm := SignedPerm.swapGen_mul_flipGen_comm (n := m + 2)
      (i := typeDSwapIdx i) (j := 0) ⟨by simp [val_typeDSwapIdx]; omega, by simp⟩
    rw [mul_assoc, hcomm, ← mul_assoc, SignedPerm.flipGen_mul_self, one_mul]

private theorem orderOf_swapGen_mul_swapGen {n : ℕ} {a b : Fin (n - 1)} (hab : a ≠ b) :
    orderOf (SignedPerm.swapGen a * SignedPerm.swapGen b) =
      if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then 3 else 2 := by
  have hne : SignedPerm.swapGen a * SignedPerm.swapGen b ≠ 1 := fun h ↦
    hab (SignedPerm.swapGen_injective
      ((mul_eq_one_iff_eq_inv.mp h).trans (SignedPerm.swapGen_inv b)))
  have ha := SignedPerm.swapGen_mul_self a; have hb := SignedPerm.swapGen_mul_self b
  by_cases hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
  · rw [ite_eq_left hadj]; refine orderOf_eq_prime ?_ hne
    have hbr := SignedPerm.swapGen_braid hadj
    calc (SignedPerm.swapGen a * SignedPerm.swapGen b) ^ 3
        = (SignedPerm.swapGen a * SignedPerm.swapGen b * SignedPerm.swapGen a) *
            (SignedPerm.swapGen b * SignedPerm.swapGen a * SignedPerm.swapGen b) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (SignedPerm.swapGen a * SignedPerm.swapGen b * SignedPerm.swapGen a) *
            (SignedPerm.swapGen a * SignedPerm.swapGen b * SignedPerm.swapGen a) := by rw [← hbr]
      _ = SignedPerm.swapGen a * SignedPerm.swapGen b *
            (SignedPerm.swapGen a * SignedPerm.swapGen a) *
            SignedPerm.swapGen b * SignedPerm.swapGen a := by simp only [mul_assoc]
      _ = SignedPerm.swapGen a * (SignedPerm.swapGen b * SignedPerm.swapGen b) *
            SignedPerm.swapGen a := by rw [ha, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hb, mul_one, ha]
  · rw [ite_eq_right hadj]; refine orderOf_eq_prime ?_ hne
    have h2 : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a := by
      have hv : (a : ℕ) ≠ b := fun hv ↦ hab (Fin.ext hv); omega
    calc (SignedPerm.swapGen a * SignedPerm.swapGen b) ^ 2
        = SignedPerm.swapGen a * (SignedPerm.swapGen b * SignedPerm.swapGen a) *
            SignedPerm.swapGen b := by rw [pow_two]; simp only [mul_assoc]
      _ = (SignedPerm.swapGen a * SignedPerm.swapGen a) *
            (SignedPerm.swapGen b * SignedPerm.swapGen b) := by
          rw [← SignedPerm.swapGen_comm h2]; simp only [mul_assoc]
      _ = 1 := by rw [ha, hb, mul_one]

private theorem orderOf_typeDSimpleVal_zero_one (m : ℕ) :
    orderOf (typeDSimpleVal (m := m) ⟨0, by simp⟩ * typeDSimpleVal ⟨1, by simp⟩) = 2 := by
  let s0 : SignedPerm (m + 2) := swapGenZero m
  let f0 : SignedPerm (m + 2) := SignedPerm.flipGen 0
  change orderOf (s0 * (f0 * s0 * f0)) = 2
  have hpow4 : (f0 * s0) ^ 4 = 1 := SignedPerm.flipGen_zero_mul_swapGen_zero_pow_four m
  have hsq : (s0 * (f0 * s0 * f0)) ^ 2 = 1 := by
    have hconj : flipZeroConjEquiv m ((s0 * (f0 * s0 * f0)) ^ 2) = (f0 * s0) ^ 4 := by
      change f0 * ((s0 * (f0 * s0 * f0)) ^ 2) * f0 = (f0 * s0) ^ 4
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, f0, SignedPerm.flipGen_mul_self, mul_one]
    exact (flipZeroConjEquiv m).injective (hconj.trans (hpow4.trans (map_one _).symm))
  have hne : s0 * (f0 * s0 * f0) ≠ 1 := fun h ↦ by
    have hs := congrArg (fun x : SignedPerm (m + 2) ↦ x.sign 0) h
    simp [s0, swapGenZero, f0, SignedPerm.mul_sign] at hs
  exact orderOf_eq_prime hsq hne

/-- The product `typeDSimple i * typeDSimple j` has exact order `typeDCoxeterMatrix n i j`. -/
theorem orderOf_typeDSimple_mul_typeDSimple {n : ℕ} (i j : Fin (typeDNumGen n)) :
    orderOf (typeDSimple i * typeDSimple j) = typeDCoxeterMatrix n i j := by
  rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩
  · exact i.elim0
  · exact i.elim0
  · have hsymm : ∀ a b : Fin (typeDNumGen (m + 2)),
        orderOf (typeDSimpleVal b * typeDSimpleVal a) =
          orderOf (typeDSimpleVal a * typeDSimpleVal b) := fun a b ↦ by
      rw [← orderOf_inv (typeDSimpleVal b * typeDSimpleVal a), mul_inv_rev,
        inv_eq_of_mul_eq_one_right (typeDSimpleVal_mul_self a),
        inv_eq_of_mul_eq_one_right (typeDSimpleVal_mul_self b)]
    conv_lhs => rw [(Subgroup.orderOf_coe (typeDSimple (n := m + 2) i * typeDSimple j)).symm]
    change orderOf (typeDSimpleVal i * typeDSimpleVal j) = typeDCoxeterMatrix (m + 2) i j
    rcases eq_or_ne i j with rfl | hij
    · rw [typeDSimpleVal_mul_self, orderOf_one, CoxeterMatrix.diagonal]
    · have hno_one : ∀ a b : Fin (typeDNumGen (m + 2)), a ≠ b → (a : ℕ) ≠ 1 → (b : ℕ) ≠ 1 →
          orderOf (typeDSimpleVal a * typeDSimpleVal b) = typeDCoxeterMatrix (m + 2) a b := by
        intro a b hab ha1 hb1
        have ha_lt := val_lt_of_typeDNumGen a; have hb_lt := val_lt_of_typeDNumGen b
        have hidx_ne : typeDSwapIdx a ≠ typeDSwapIdx b := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [val_typeDSwapIdx] at hv
          split_ifs at hv <;> exact hab (Fin.ext (by omega))
        rw [typeDSimpleVal_eq_swapGen ha1, typeDSimpleVal_eq_swapGen hb1,
          orderOf_swapGen_mul_swapGen hidx_ne, typeDCoxeterMatrix_apply, ite_eq_right hab]
        refine if_congr ?_ rfl rfl
        have hta := val_typeDSwapIdx a; have htb := val_typeDSwapIdx b
        have hab' : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
        change ((typeDSwapIdx a : ℕ) + 1 = (typeDSwapIdx b : ℕ) ∨
          (typeDSwapIdx b : ℕ) + 1 = (typeDSwapIdx a : ℕ)) ↔ _
        set na : ℕ := (a : ℕ); set nb : ℕ := (b : ℕ)
        set sa : ℕ := (typeDSwapIdx a : ℕ); set sb : ℕ := (typeDSwapIdx b : ℕ)
        split_ifs at hta htb <;> omega
      have hone : ∀ b : Fin (typeDNumGen (m + 2)), (⟨1, by simp⟩ : Fin (typeDNumGen (m + 2))) ≠ b →
          orderOf (typeDSimpleVal ⟨1, by simp⟩ * typeDSimpleVal b) =
            typeDCoxeterMatrix (m + 2) ⟨1, by simp⟩ b := by
        intro b h1b; have hb_lt := val_lt_of_typeDNumGen b
        by_cases hb0 : (b : ℕ) = 0
        · obtain rfl : b = ⟨0, by simp⟩ := Fin.ext hb0
          rw [hsymm, orderOf_typeDSimpleVal_zero_one, typeDCoxeterMatrix_apply]; simp
        · have hb1 : (b : ℕ) ≠ 1 := fun h ↦ h1b (Fin.ext h.symm)
          have hswb : swapZeroOne m b = b :=
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hb0 (by simp [h])) (fun h ↦ hb1 (by simp [h]))
          have hconj : orderOf (typeDSimpleVal ⟨1, by simp⟩ * typeDSimpleVal b) =
              orderOf (typeDSimpleVal ⟨0, by simp⟩ * typeDSimpleVal b) := by
            rw [← MulEquiv.orderOf_eq (flipZeroConjEquiv m)
                (typeDSimpleVal ⟨1, by simp⟩ * typeDSimpleVal b),
              map_mul, flipZeroConjEquiv_typeDSimpleVal, flipZeroConjEquiv_typeDSimpleVal,
              show swapZeroOne m ⟨1, by simp⟩ = ⟨0, by simp⟩ from Equiv.swap_apply_right _ _, hswb]
          rw [hconj, hno_one ⟨0, by simp⟩ b (fun h ↦ hb0 (by simp [← h])) (by simp) hb1,
            typeDCoxeterMatrix_apply, typeDCoxeterMatrix_apply,
            ite_eq_right (fun h ↦ hb0 (by simp [← h])), ite_eq_right h1b]
          refine if_congr ?_ rfl rfl
          change _ ↔ ((1 = 0 ∧ (b : ℕ) = 2) ∨ ((b : ℕ) = 0 ∧ 1 = 2) ∨
            (1 ≤ 1 ∧ 1 ≤ (b : ℕ) ∧ (1 + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = 1)))
          change ((0 = 0 ∧ (b : ℕ) = 2) ∨ ((b : ℕ) = 0 ∧ 0 = 2) ∨
            (1 ≤ 0 ∧ 1 ≤ (b : ℕ) ∧ (0 + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = 0))) ↔ _
          omega
      by_cases hi1 : (i : ℕ) = 1
      · obtain rfl : i = ⟨1, by simp⟩ := Fin.ext hi1; exact hone j hij
      · by_cases hj1 : (j : ℕ) = 1
        · obtain rfl : j = ⟨1, by simp⟩ := Fin.ext hj1
          rw [hsymm, hone i hij.symm, (typeDCoxeterMatrix (m + 2)).symmetric]
        · exact hno_one i j hij hi1 hj1

private def stepSwapVal (c z : ℤ) : ℤ :=
  if z = c then c + 1 else if z = c + 1 then c
  else if z = -c then -(c + 1) else if z = -(c + 1) then -c else z

private def stepForkVal (z : ℤ) : ℤ :=
  if z = 1 then -2 else if z = -1 then 2
  else if z = 2 then -1 else if z = -2 then 1 else z

private theorem signedVal_swapGen_mul {n : ℕ} (q : Fin (n - 1)) (τ : SignedPerm n) (x : Fin n) :
    (SignedPerm.swapGen q * τ).signedVal x = stepSwapVal ((q.val : ℤ) + 1) (τ.signedVal x) := by
  dsimp only [stepSwapVal]
  rw [SignedPerm.signedVal_mul, SignedPerm.signedVal_def (SignedPerm.swapGen q),
    SignedPerm.swapGen_sign, ite_eq_right Bool.false_ne_true, one_mul, SignedPerm.val_swapGen_perm,
    SignedPerm.signedVal_def τ]
  by_cases hs : τ.sign x = true <;> simp only [hs, ↓reduceIte, Bool.false_eq_true, one_mul,
    neg_one_mul] <;> split_ifs <;> omega

private theorem signedVal_forkGen_mul {m : ℕ} (τ : SignedPerm (m + 2)) (x : Fin (m + 2)) :
    (forkGenZero m * τ).signedVal x = stepForkVal (τ.signedVal x) := by
  dsimp only [stepForkVal]
  have hassoc : forkGenZero m * τ =
      SignedPerm.flipGen 0 * (swapGenZero m * (SignedPerm.flipGen 0 * τ)) := by
    simp only [forkGenZero, mul_assoc]
  rw [hassoc, signedVal_flipGen_zero_mul, signedVal_swapGen_mul, signedVal_flipGen_zero_mul]
  dsimp only [stepSwapVal, swapGenZero]; have := τ.signedVal_ne_zero x; split_ifs <;> omega

private theorem stepSwapVal_props {c u v : ℤ} (hc : 1 ≤ c) (h1 : u < v)
    (h2 : stepSwapVal c v < stepSwapVal c u) :
    stepSwapVal c u = v ∧ stepSwapVal c v = u ∧
      ∀ z : ℤ, z ≠ 0 → z.natAbs ≠ u.natAbs → z.natAbs ≠ v.natAbs → stepSwapVal c z = z := by
  dsimp only [stepSwapVal] at h2 ⊢
  exact ⟨by split_ifs at h2 ⊢ <;> omega, by split_ifs at h2 ⊢ <;> omega,
    fun z _ _ _ ↦ by split_ifs at h2 ⊢ <;> omega⟩

private theorem stepForkVal_props {u v : ℤ} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (habs : u.natAbs ≠ v.natAbs) (h1 : u < v) (h2 : stepForkVal v < stepForkVal u) :
    stepForkVal u = v ∧ stepForkVal v = u ∧
      ∀ z : ℤ, z ≠ 0 → z.natAbs ≠ u.natAbs → z.natAbs ≠ v.natAbs → stepForkVal z = z := by
  dsimp only [stepForkVal] at h2 ⊢
  exact ⟨by split_ifs at h2 ⊢ <;> omega, by split_ifs at h2 ⊢ <;> omega,
    fun z _ _ _ ↦ by split_ifs at h2 ⊢ <;> omega⟩

private theorem mul_swapGen_comm_of_typeDSimpleVal_lt {m : ℕ} (a : Fin (typeDNumGen (m + 2)))
    (r : Fin (m + 1)) {τ : SignedPerm (m + 2)}
    (h1 : τ.signedVal r.castSucc < τ.signedVal r.succ)
    (h2 : (typeDSimpleVal a * τ).signedVal r.succ < (typeDSimpleVal a * τ).signedVal r.castSucc) :
    typeDSimpleVal a * τ = τ * SignedPerm.swapGen (n := m + 2) r := by
  have hu0 := τ.signedVal_ne_zero r.castSucc; have hv0 := τ.signedVal_ne_zero r.succ
  have huv_abs : (τ.signedVal r.castSucc).natAbs ≠ (τ.signedVal r.succ).natAbs := fun hn ↦ by
    simp only [SignedPerm.natAbs_signedVal] at hn
    have hp := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj hn)))
    simp only [Fin.val_castSucc, Fin.val_succ] at hp; omega
  have hperm_other : ∀ x : Fin (m + 2), x ≠ r.castSucc → x ≠ r.succ →
      (SignedPerm.swapGen (n := m + 2) r).perm x = x := fun x hx1 hx2 ↦ by
    ext; rw [SignedPerm.val_swapGen_perm]
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hx1 hx2; split_ifs <;> omega
  have hperm_cast : (SignedPerm.swapGen (n := m + 2) r).perm r.castSucc = r.succ := by
    ext; rw [SignedPerm.val_swapGen_perm, Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl]
  have hperm_succ : (SignedPerm.swapGen (n := m + 2) r).perm r.succ = r.castSucc := by
    ext; rw [SignedPerm.val_swapGen_perm, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
  have hfinish : ∀ F : ℤ → ℤ,
      (∀ x, (typeDSimpleVal a * τ).signedVal x = F (τ.signedVal x)) →
      F (τ.signedVal r.castSucc) = τ.signedVal r.succ →
      F (τ.signedVal r.succ) = τ.signedVal r.castSucc →
      (∀ z : ℤ, z ≠ 0 → z.natAbs ≠ (τ.signedVal r.castSucc).natAbs →
        z.natAbs ≠ (τ.signedVal r.succ).natAbs → F z = z) →
      typeDSimpleVal a * τ = τ * SignedPerm.swapGen (n := m + 2) r := by
    intro F hF hFu hFv hFz; refine SignedPerm.eq_of_forall_signedVal fun x ↦ ?_
    rw [hF x, SignedPerm.signedVal_mul_swapGen]
    by_cases hxc : x = r.castSucc
    · subst hxc; rw [hperm_cast, hFu]
    · by_cases hxs : x = r.succ
      · subst hxs; rw [hperm_succ, hFv]
      · rw [hperm_other x hxc hxs]; exact hFz _ (τ.signedVal_ne_zero x)
          (fun hn ↦ hxc (τ.perm.injective (Fin.ext (Nat.succ.inj
            (by simpa only [SignedPerm.natAbs_signedVal] using hn)))))
          (fun hn ↦ hxs (τ.perm.injective (Fin.ext (Nat.succ.inj
            (by simpa only [SignedPerm.natAbs_signedVal] using hn)))))
  by_cases ha1 : (a : ℕ) = 1
  · have hval : typeDSimpleVal a = forkGenZero m := ite_eq_left ha1
    rw [hval, signedVal_forkGen_mul, signedVal_forkGen_mul] at h2
    obtain ⟨hFu, hFv, hFz⟩ := stepForkVal_props hu0 hv0 huv_abs h1 h2
    exact hfinish stepForkVal (fun x ↦ by rw [hval, signedVal_forkGen_mul]) hFu hFv hFz
  · have hval := typeDSimpleVal_eq_swapGen ha1
    rw [hval, signedVal_swapGen_mul, signedVal_swapGen_mul] at h2
    obtain ⟨hFu, hFv, hFz⟩ := stepSwapVal_props (by omega) h1 h2
    exact hfinish _ (fun x ↦ by rw [hval, signedVal_swapGen_mul]) hFu hFv hFz

private theorem exists_prod_eraseIdx_typeDSimpleVal_swapGen {m : ℕ}
    (ω : List (Fin (typeDNumGen (m + 2)))) (r : Fin (m + 1))
    (h : (ω.map typeDSimpleVal).prod.signedVal r.succ <
      (ω.map typeDSimpleVal).prod.signedVal r.castSucc) :
    ∃ j < ω.length, ((ω.eraseIdx j).map typeDSimpleVal).prod =
      (ω.map typeDSimpleVal).prod * SignedPerm.swapGen (n := m + 2) r := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, SignedPerm.signedVal_one, Fin.val_succ,
      Fin.val_castSucc] at h; omega
  | cons a ω ih =>
    rw [List.map_cons, List.prod_cons] at h; set τ := (ω.map typeDSimpleVal).prod
    have hne : τ.signedVal r.castSucc ≠ τ.signedVal r.succ := fun he ↦ by
      have hnat := congrArg Int.natAbs he; simp only [SignedPerm.natAbs_signedVal] at hnat
      have hp := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj hnat))); simp at hp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨0, Nat.succ_pos _, ?_⟩
      rw [List.eraseIdx_cons_zero, List.map_cons, List.prod_cons,
        mul_swapGen_comm_of_typeDSimpleVal_lt a r hlt h, mul_assoc,
        SignedPerm.swapGen_mul_self, mul_one]
    · obtain ⟨j, hj, he⟩ := ih hgt
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        he, mul_assoc]

private theorem exists_prod_eraseIdx_typeDSimpleVal_forkGen {m : ℕ}
    (ω : List (Fin (typeDNumGen (m + 2))))
    (h : (ω.map typeDSimpleVal).prod.signedVal 0 +
      (ω.map typeDSimpleVal).prod.signedVal 1 < 0) :
    ∃ j < ω.length, ((ω.eraseIdx j).map typeDSimpleVal).prod =
      (ω.map typeDSimpleVal).prod * typeDSimpleVal ⟨1, by simp⟩ := by
  have hmap : ∀ l : List (Fin (typeDNumGen (m + 2))),
      flipZeroConjEquiv m (l.map typeDSimpleVal).prod =
        ((l.map (swapZeroOne m)).map typeDSimpleVal).prod := fun l ↦ by
    rw [map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ ↦ flipZeroConjEquiv_typeDSimpleVal a)
  set w := (ω.map typeDSimpleVal).prod
  have hconj_lt : (flipZeroConjEquiv m w).signedVal 1 < (flipZeroConjEquiv m w).signedVal 0 := by
    change ((SignedPerm.flipGen 0 * w) * SignedPerm.flipGen 0).signedVal 1 <
      ((SignedPerm.flipGen 0 * w) * SignedPerm.flipGen 0).signedVal 0
    have h10 : (1 : Fin (m + 2)) ≠ 0 := fun h ↦ by simpa using congrArg Fin.val h
    rw [SignedPerm.signedVal_mul_flipGen, SignedPerm.signedVal_mul_flipGen,
      ite_eq_right h10, ite_eq_left rfl, signedVal_flipGen_zero_mul, signedVal_flipGen_zero_mul]
    have := w.signedVal_ne_zero 0; have := w.signedVal_ne_zero 1
    have habs : (w.signedVal 0).natAbs ≠ (w.signedVal 1).natAbs := fun hn ↦ by
      simp only [SignedPerm.natAbs_signedVal] at hn
      have hp := congrArg Fin.val (w.perm.injective (Fin.ext (Nat.succ.inj hn))); simp at hp
    split_ifs <;> omega
  rw [hmap] at hconj_lt
  obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_typeDSimpleVal_swapGen
    (ω.map (swapZeroOne m)) ⟨0, by omega⟩ hconj_lt
  rw [List.length_map] at hj
  refine ⟨j, hj, (flipZeroConjEquiv m).injective ?_⟩
  rw [hmap, map_mul, hmap, flipZeroConjEquiv_typeDSimpleVal,
    show swapZeroOne m ⟨1, by simp⟩ = ⟨0, by simp⟩ from Equiv.swap_apply_right _ _,
    ← List.eraseIdx_map, he]; rfl

private theorem exists_descent_of_typeDInvCount_ne_zero {m : ℕ} {w : SignedPerm (m + 2)}
    (hw : typeDInvCount w ≠ 0) :
    w.signedVal 0 + w.signedVal 1 < 0 ∨
      ∃ r : Fin (m + 1), w.signedVal r.succ < w.signedVal r.castSucc := by
  by_contra h; push Not at h; rcases h with ⟨hsum, hstep⟩
  have hmono : ∀ a b : Fin (m + 2), a ≤ b → w.signedVal a ≤ w.signedVal b := by
    intro a b hab
    induction hb : b.val using Nat.strong_induction_on generalizing b with
    | _ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rcases k with _ | k
        · have : a.val < b.val := hlt; omega
        · let b' : Fin (m + 2) := ⟨k, by omega⟩
          have h1 := ih k (Nat.lt_succ_self k) b'
            (Fin.le_def.mpr (by have : a.val < b.val := hlt; simp [b']; omega)) rfl
          have hstep' := hstep ⟨k, by omega⟩
          rw [show (⟨k, by omega⟩ : Fin (m + 1)).castSucc = b' from rfl,
            show (⟨k, by omega⟩ : Fin (m + 1)).succ = b from Fin.ext (by simp [hb])] at hstep'
          exact h1.trans hstep'
  have hf1 : (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦
      p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ - ⟨hab, hv⟩; exact absurd (hmono a b hab.le) (not_le.mpr hv)
  have hf2 : (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦
      p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro ⟨a, b⟩ - ⟨hab, hv⟩; dsimp only at hab hv
    have ha0 := hmono 0 a (Fin.zero_le a)
    have hb1 := hmono 1 b (Fin.le_def.mpr (by have : a.val < b.val := hab; simp; omega))
    omega
  apply hw; rw [typeDInvCount_def, hf1, hf2, Finset.card_empty]

private noncomputable def toTypeDSubgroup (n : ℕ) :
    (typeDCoxeterMatrix n).Group →* SignedPerm.typeDSubgroup n :=
  (typeDCoxeterMatrix n).toCoxeterSystem.lift
    ⟨typeDSimple, fun i j ↦ by
      rw [← orderOf_typeDSimple_mul_typeDSimple]; exact pow_orderOf_eq_one _⟩

private theorem toTypeDSubgroup_wordProd {n : ℕ} (ω : List (Fin (typeDNumGen n))) :
    toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.wordProd ω) =
      (ω.map typeDSimple).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ CoxeterSystem.lift_apply_simple _ _ i)

private theorem val_prod_map_typeDSimple {m : ℕ} (ω : List (Fin (typeDNumGen (m + 2)))) :
    ((ω.map (typeDSimple (n := m + 2))).prod : SignedPerm (m + 2)) =
      (ω.map typeDSimpleVal).prod := by
  induction ω with
  | nil => rfl
  | cons a ω ih =>
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih, List.map_cons, List.prod_cons]; rfl

private theorem typeDInvCount_prod_le {n : ℕ} (ω : List (Fin (typeDNumGen n))) :
    typeDInvCount ((ω.map (typeDSimple (n := n))).prod).1 ≤ ω.length := by
  rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩
  · obtain rfl : ω = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ ↦ i.elim0
    rw [List.map_nil, List.prod_nil, Subgroup.coe_one, typeDInvCount_one]; exact le_rfl
  · obtain rfl : ω = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ ↦ i.elim0
    rw [List.map_nil, List.prod_nil, Subgroup.coe_one, typeDInvCount_one]; exact le_rfl
  · rw [val_prod_map_typeDSimple]
    induction ω using List.reverseRecOn with
    | nil => rw [List.map_nil, List.prod_nil, typeDInvCount_one]; exact le_rfl
    | append_singleton ω a ih =>
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        List.length_append, List.length_singleton]
      dsimp only [typeDSimpleVal]; split_ifs
      · rw [typeDInvCount_mul_forkGen]; split_ifs <;> omega
      · rw [typeDInvCount_mul_swapGen]; split_ifs <;> omega

private theorem exists_word_typeDSimple_of_typeDInvCount {n : ℕ} (k : ℕ) :
    ∀ w : SignedPerm.typeDSubgroup n, typeDInvCount w.1 = k →
      ∃ ω : List (Fin (typeDNumGen n)), (ω.map typeDSimple).prod = w ∧ ω.length = k := by
  induction k with
  | zero =>
    intro w hw
    have hw1 : w = 1 := Subtype.ext ((typeDInvCount_eq_zero_iff_of_mem_typeDSubgroup w.2).mp hw)
    exact ⟨[], by simp [hw1], rfl⟩
  | succ k ih =>
    intro w hw
    rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩
    · have hw1 : w.1 = 1 := SignedPerm.ext (Equiv.Perm.ext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)
      rw [hw1, typeDInvCount_one] at hw; omega
    · have hcard : Fintype.card (SignedPerm.typeDSubgroup 1) = 1 := by
        simpa using SignedPerm.card_typeDSubgroup (by decide : 1 ≤ 1)
      have : Subsingleton (SignedPerm.typeDSubgroup 1) :=
        Fintype.card_le_one_iff_subsingleton.mp hcard.le
      rw [Subsingleton.elim w 1, Subgroup.coe_one, typeDInvCount_one] at hw; omega
    · rcases exists_descent_of_typeDInvCount_ne_zero (by omega : typeDInvCount w.1 ≠ 0) with
        hfork | ⟨r, hr⟩
      · let s1 := typeDSimple (n := m + 2) ⟨1, by simp⟩
        obtain ⟨ω, hω, hlen⟩ := ih (w * s1) (by
          change typeDInvCount (w.1 * s1.1) = k
          rw [typeDSimple_one_val, typeDInvCount_mul_forkGen, ite_eq_left hfork]; omega)
        refine ⟨ω ++ [⟨1, by simp⟩], ?_, by rw [List.length_append, hlen]; rfl⟩
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hω,
          mul_assoc, typeDSimple_mul_self, mul_one]
      · have hnum := typeDNumGen_eq_self (n := m + 2) (by omega)
        let idx : Fin (typeDNumGen (m + 2)) :=
          if (r : ℕ) = 0 then ⟨0, by simp⟩ else ⟨r.val + 1, by omega⟩
        have hidx_val : (typeDSimple (n := m + 2) idx).1 =
            SignedPerm.swapGen (n := m + 2) r := by
          change typeDSimpleVal idx = _; dsimp only [typeDSimpleVal, typeDSwapIdx, idx]
          by_cases hr0 : (r : ℕ) = 0
          · rw [ite_eq_left hr0, ite_eq_right (by simp), ite_eq_left rfl]
            exact congrArg SignedPerm.swapGen (Fin.ext hr0.symm)
          · rw [ite_eq_right hr0, ite_eq_right (by dsimp only; omega),
              ite_eq_right (by dsimp only; omega)]
            exact congrArg SignedPerm.swapGen (Fin.ext (by dsimp only; omega))
        have hr' : w.1.signedVal ⟨r.val + 1, by omega⟩ < w.1.signedVal ⟨r.val, by omega⟩ := hr
        obtain ⟨ω, hω, hlen⟩ := ih (w * typeDSimple idx) (by
          change typeDInvCount (w.1 * (typeDSimple idx).1) = k
          rw [hidx_val, typeDInvCount_mul_swapGen, ite_eq_left hr']; omega)
        refine ⟨ω ++ [idx], ?_, by rw [List.length_append, hlen]; rfl⟩
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hω,
          mul_assoc, typeDSimple_mul_self, mul_one]

private theorem exchange_toTypeDSubgroup {n : ℕ} (ω : List (Fin (typeDNumGen n)))
    (i : Fin (typeDNumGen n))
    (hω : typeDInvCount
      (toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.wordProd ω)).1 = ω.length)
    (hi : typeDInvCount
      (toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.wordProd ω *
        (typeDCoxeterMatrix n).toCoxeterSystem.simple i)).1 ≤ ω.length) :
    ∃ j < ω.length,
      toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.wordProd (ω.eraseIdx j)) =
        toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.wordProd ω *
          (typeDCoxeterMatrix n).toCoxeterSystem.simple i) := by
  rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩
  · exact i.elim0
  · exact i.elim0
  · have hsimp : toTypeDSubgroup (m + 2) ((typeDCoxeterMatrix (m + 2)).toCoxeterSystem.simple i) =
        typeDSimple i := CoxeterSystem.lift_apply_simple _ _ i
    rw [toTypeDSubgroup_wordProd, val_prod_map_typeDSimple] at hω
    rw [map_mul, toTypeDSubgroup_wordProd, hsimp, Subgroup.coe_mul, val_prod_map_typeDSimple] at hi
    have hsi : (typeDSimple (n := m + 2) i).1 = typeDSimpleVal i := rfl
    rw [hsi] at hi; set w := (ω.map typeDSimpleVal).prod
    have hgoal : ∀ j : ℕ, ((ω.eraseIdx j).map typeDSimpleVal).prod = w * typeDSimpleVal i →
        toTypeDSubgroup (m + 2)
          ((typeDCoxeterMatrix (m + 2)).toCoxeterSystem.wordProd (ω.eraseIdx j)) =
        toTypeDSubgroup (m + 2) ((typeDCoxeterMatrix (m + 2)).toCoxeterSystem.wordProd ω *
          (typeDCoxeterMatrix (m + 2)).toCoxeterSystem.simple i) := fun j he ↦ by
      rw [toTypeDSubgroup_wordProd, map_mul, toTypeDSubgroup_wordProd, hsimp]
      exact Subtype.ext (by
        rw [val_prod_map_typeDSimple, Subgroup.coe_mul, val_prod_map_typeDSimple, hsi, he])
    by_cases hi1 : (i : ℕ) = 1
    · rw [show typeDSimpleVal i = forkGenZero m from ite_eq_left hi1,
        typeDInvCount_mul_forkGen] at hi
      have hsum : w.signedVal 0 + w.signedVal 1 < 0 := by
        by_contra hnot; rw [ite_eq_right hnot, hω] at hi; omega
      obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_typeDSimpleVal_forkGen ω hsum
      exact ⟨j, hj, hgoal j ((Fin.ext hi1 : i = ⟨1, by simp⟩) ▸ he)⟩
    · have his := typeDSimpleVal_eq_swapGen hi1
      rw [his, typeDInvCount_mul_swapGen] at hi
      have hlt : w.signedVal (typeDSwapIdx i).succ < w.signedVal (typeDSwapIdx i).castSucc := by
        by_contra hnot
        have hnot' : ¬ w.signedVal ⟨(typeDSwapIdx i).val + 1, by omega⟩ <
            w.signedVal ⟨(typeDSwapIdx i).val, by omega⟩ := hnot
        rw [ite_eq_right hnot', hω] at hi; omega
      obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_typeDSimpleVal_swapGen ω (typeDSwapIdx i) hlt
      exact ⟨j, hj, hgoal j (his ▸ he)⟩

private theorem isLeast_typeDInvCount {n : ℕ} (w : SignedPerm.typeDSubgroup n) :
    IsLeast {k | ∃ ω : List (Fin (typeDNumGen n)),
      toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.wordProd ω) = w ∧ ω.length = k}
      (typeDInvCount w.1) :=
  ⟨by obtain ⟨ω, hω, hlen⟩ := exists_word_typeDSimple_of_typeDInvCount (typeDInvCount w.1) w rfl
      exact ⟨ω, by rw [toTypeDSubgroup_wordProd, hω], hlen⟩,
   fun k ⟨ω, hw, hk⟩ ↦ by subst hw hk; rw [toTypeDSubgroup_wordProd]; exact typeDInvCount_prod_le ω⟩

/-- The Coxeter system of type `D_n` (`typeDCoxeterMatrix n`) on `SignedPerm.typeDSubgroup n`. -/
noncomputable def typeDCoxeterSystem (n : ℕ) :
    CoxeterSystem (typeDCoxeterMatrix n) (SignedPerm.typeDSubgroup n) :=
  (typeDCoxeterMatrix n).toCoxeterSystem.ofExchange (toTypeDSubgroup n)
    (fun w ↦ typeDInvCount w.1)
    (fun i j ↦ by
      conv_lhs =>
        rw [show toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.simple i) =
              typeDSimple i from CoxeterSystem.lift_apply_simple _ _ i,
            show toTypeDSubgroup n ((typeDCoxeterMatrix n).toCoxeterSystem.simple j) =
              typeDSimple j from CoxeterSystem.lift_apply_simple _ _ j]
      exact orderOf_typeDSimple_mul_typeDSimple i j)
    isLeast_typeDInvCount exchange_toTypeDSubgroup

/-- The simple reflections of `typeDCoxeterSystem n` are `typeDSimple`. -/
@[simp] theorem typeDCoxeterSystem_simple {n : ℕ} (i : Fin (typeDNumGen n)) :
    (typeDCoxeterSystem n).simple i = typeDSimple i := by
  rw [typeDCoxeterSystem, CoxeterSystem.ofExchange_simple]
  exact CoxeterSystem.lift_apply_simple _ _ i

/-- Word evaluation in `typeDCoxeterSystem n` multiplies the corresponding `typeDSimple` terms. -/
@[simp] theorem typeDCoxeterSystem_wordProd {n : ℕ} (ω : List (Fin (typeDNumGen n))) :
    (typeDCoxeterSystem n).wordProd ω = (ω.map typeDSimple).prod := by
  rw [CoxeterSystem.wordProd, funext typeDCoxeterSystem_simple]

/-- The Coxeter length of `w` in `typeDCoxeterSystem n` equals `typeDInvCount w.1`. -/
theorem typeDCoxeterSystem_length {n : ℕ} (w : SignedPerm.typeDSubgroup n) :
    (typeDCoxeterSystem n).length w = typeDInvCount w.1 := by
  rw [typeDCoxeterSystem, CoxeterSystem.length_ofExchange]

private theorem nat_ite_sub_lt_iff {a : ℕ} {P : Prop} [Decidable P] (hP : P → 1 ≤ a) :
    (if P then a - 1 else a + 1) < a ↔ P := by
  by_cases h : P
  · have := hP h; rw [ite_eq_left h]; exact ⟨fun _ ↦ h, fun _ ↦ by omega⟩
  · rw [ite_eq_right h]; exact ⟨fun hlt ↦ by omega, fun hp ↦ absurd hp h⟩

/-- Generator `0` is a right descent of `w` in `typeDCoxeterSystem (m + 2)` iff
`w.1.signedVal 1 < w.1.signedVal 0`. -/
theorem isRightDescent_typeDCoxeterSystem_zero_iff {m : ℕ}
    (w : SignedPerm.typeDSubgroup (m + 2)) :
    (typeDCoxeterSystem (m + 2)).IsRightDescent w ⟨0, by simp⟩ ↔
      w.1.signedVal 1 < w.1.signedVal 0 := by
  rw [CoxeterSystem.IsRightDescent, typeDCoxeterSystem_simple, typeDCoxeterSystem_length,
    typeDCoxeterSystem_length, Subgroup.coe_mul, typeDSimple_zero_val, typeDInvCount_mul_swapGen]
  refine nat_ite_sub_lt_iff fun hlt ↦ ?_
  rw [typeDInvCount_def]
  refine Nat.add_pos_left (Finset.card_pos.mpr ⟨(0, 1), ?_⟩) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  exact ⟨by simp, hlt⟩

/-- Generator `1` is a right descent of `w` in `typeDCoxeterSystem (m + 2)` iff
`w.1.signedVal 0 + w.1.signedVal 1 < 0`. -/
theorem isRightDescent_typeDCoxeterSystem_one_iff {m : ℕ}
    (w : SignedPerm.typeDSubgroup (m + 2)) :
    (typeDCoxeterSystem (m + 2)).IsRightDescent w ⟨1, by simp⟩ ↔
      w.1.signedVal 0 + w.1.signedVal 1 < 0 := by
  rw [CoxeterSystem.IsRightDescent, typeDCoxeterSystem_simple, typeDCoxeterSystem_length,
    typeDCoxeterSystem_length, Subgroup.coe_mul, typeDSimple_one_val, typeDInvCount_mul_forkGen]
  refine nat_ite_sub_lt_iff fun hsum ↦ ?_
  rw [typeDInvCount_def]
  refine Nat.add_pos_right _ (Finset.card_pos.mpr ⟨(0, 1), ?_⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  exact ⟨by simp, hsum⟩

/-- Generator `k + 2` is a right descent of `w` in `typeDCoxeterSystem (m + 2)` iff
`w.1.signedVal (k + 2) < w.1.signedVal (k + 1)`. -/
theorem isRightDescent_typeDCoxeterSystem_add_two_iff {m : ℕ}
    (w : SignedPerm.typeDSubgroup (m + 2)) (k : Fin m) :
    (typeDCoxeterSystem (m + 2)).IsRightDescent w
      ⟨k.val + 2, by have := typeDNumGen_eq_self (n := m + 2) (by omega); omega⟩ ↔
      w.1.signedVal ⟨k.val + 2, by omega⟩ < w.1.signedVal ⟨k.val + 1, by omega⟩ := by
  rw [CoxeterSystem.IsRightDescent, typeDCoxeterSystem_simple, typeDCoxeterSystem_length,
    typeDCoxeterSystem_length, Subgroup.coe_mul, typeDSimple_add_two_val, typeDInvCount_mul_swapGen]
  refine nat_ite_sub_lt_iff fun hlt ↦ ?_
  rw [typeDInvCount_def]
  refine Nat.add_pos_left (Finset.card_pos.mpr
    ⟨(⟨k.val + 1, by omega⟩, ⟨k.val + 2, by omega⟩), ?_⟩) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  exact ⟨by omega, hlt⟩

end Papers.arxiv_2403_07989
