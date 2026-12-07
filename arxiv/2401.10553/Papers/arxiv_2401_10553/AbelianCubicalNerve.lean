module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Papers.arxiv_2401_10553.ClassicalCubicalConn

import Mathlib.Tactic.Abel

/-!
# Abelian Cubical Nerve

This module constructs the canonical classical cubical $(\omega, 0)$-groupoid
`abelianCubicalNerve A` associated to an arbitrary `[AddCommGroup A]` (`Type u`), whose $n$-cells
are basepoint-normalized cube maps `NormCube A n` (`(Fin n → Bool) → A` vanishing at `false`).
It provides non-degenerate intended-domain inhabitants for `ClassCubOmegaCat`,
`ClassCubOmegaConnCat`, and `ClassCubOmegaInvCat 0`.

## Main declarations

- `NormCube`: normalized $n$-cube maps `(Fin n → Bool) → A` with `val (fun _ ↦ false) = 0`.
- `abelianCubicalNerve`: `ClassCubOmegaInvCat.{u} 0` on `NormCube A`.
- `exists_nontrivial_classCubOmegaInvCat`: non-vacuity theorem exhibiting non-degenerate cells
  and nontrivial composition in `abelianCubicalNerve ℤ`.

## Source correspondence

Supports the non-vacuity and intended-domain model obligations for `ClassCubOmegaCat`,
`ClassCubOmegaConnCat`, and `ClassCubOmegaInvCat` (`arXiv:2401.10553v3`, Section 3.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10553

universe u

/-- Normalized $n$-cube maps `(Fin n → Bool) → A` vanishing at the all-`false` vertex. -/
@[ext]
structure NormCube (A : Type u) [AddCommGroup A] (n : ℕ) : Type u where
  /-- Values at cube vertices $v \in \{0, 1\}^n$. -/
  val : (Fin n → Bool) → A
  /-- Basepoint normalization at $(0, \dots, 0)$. -/
  val_zero : val (fun _ ↦ false) = 0

private def insertAt {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool) (v : Fin n → Bool)
    (k : Fin (n + 1)) : Bool :=
  if _h1 : k.1 < i then v ⟨k.1, by omega⟩
  else if _h2 : k.1 = i then α
  else v ⟨k.1 - 1, by omega⟩

private def removeAt {n : ℕ} (i : ℕ) (v : Fin (n + 1) → Bool) (k : Fin n) : Bool :=
  if _h : k.1 < i then v ⟨k.1, by omega⟩ else v ⟨k.1 + 1, by omega⟩

private def mergeAt {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool) (v : Fin (n + 2) → Bool)
    (k : Fin (n + 1)) : Bool :=
  if _hk : k.1 < i then v ⟨k.1, by omega⟩
  else if _hk2 : k.1 = i then
    if α then (v ⟨i, by omega⟩ && v ⟨i + 1, hi⟩)
    else (v ⟨i, by omega⟩ || v ⟨i + 1, hi⟩)
  else v ⟨k.1 + 1, by omega⟩

private def flipAt {n : ℕ} (i : Fin n) (v : Fin n → Bool) (k : Fin n) : Bool :=
  if k = i then !(v i) else v k

private def singleBool {n : ℕ} (i : Fin n) (α : Bool) (k : Fin n) : Bool :=
  if k = i then α else false

private lemma ext_bool_fin {n : ℕ} (v : Fin n → Bool) {a b : ℕ} {ha : a < n} {hb : b < n}
    (h : a = b) : v ⟨a, ha⟩ = v ⟨b, hb⟩ :=
  congrArg v (Fin.ext h)

private lemma singleBool_false {n : ℕ} (i : Fin n) :
    singleBool i false = (fun _ ↦ false) := by
  ext k; simp [singleBool]

private lemma singleBool_apply {n : ℕ} (i j : Fin n) (α : Bool) :
    singleBool i α j = if j = i then α else false := rfl

private lemma insertAt_zero {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool) :
    insertAt i hi α (fun _ ↦ false) = singleBool ⟨i, hi⟩ α := by
  ext k; simp only [insertAt, singleBool]
  by_cases h1 : k.1 < i
  · have hne : k ≠ ⟨i, hi⟩ := fun h ↦ by subst h; simp at h1
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · obtain rfl : k = ⟨i, hi⟩ := Fin.ext h2
      simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    · have hne : k ≠ ⟨i, hi⟩ := fun h ↦ h2 (by rw [h])
      simp only [h1, h2, hne, ↓reduceDIte, ↓reduceIte]

private lemma removeAt_zero {n : ℕ} (i : ℕ) :
    removeAt i (fun _ : Fin (n + 1) ↦ false) = (fun _ ↦ false) := by
  ext k; simp only [removeAt]; split_ifs <;> rfl

private lemma mergeAt_zero {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool) :
    mergeAt i hi α (fun _ ↦ false) = (fun _ ↦ false) := by
  ext k; simp only [mergeAt]; split_ifs <;> simp

private lemma insertAt_apply_eq {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool) (v : Fin n → Bool) :
    insertAt i hi α v ⟨i, hi⟩ = α := by
  simp only [insertAt, Nat.lt_irrefl, ↓reduceDIte]

private lemma insertAt_apply_lt {n : ℕ} {i j : ℕ} (hi : i < n + 1) (hji : j < i) (α : Bool)
    (v : Fin n → Bool) :
    insertAt i hi α v ⟨j, by omega⟩ = v ⟨j, by omega⟩ := by
  simp only [insertAt, hji, ↓reduceDIte]

private lemma insertAt_apply_gt {n : ℕ} {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) (hij : i < j)
    (α : Bool) (v : Fin n → Bool) :
    insertAt i hi α v ⟨j, hj⟩ = v ⟨j - 1, by omega⟩ := by
  have h1 : ¬ (j < i) := by omega
  have h2 : ¬ (j = i) := by omega
  simp only [insertAt, h1, h2, ↓reduceDIte]

private lemma insertAt_insertAt {n : ℕ} (i j : ℕ) (hi : i < n + 1) (hj : j < n + 2)
    (hij : i < j) (α β : Bool) (v : Fin n → Bool) :
    insertAt j hj β (insertAt i hi α v) =
      insertAt i (by omega) α (insertAt (j - 1) (by omega) β v) := by
  ext k; simp only [insertAt]
  split_ifs <;> first | rfl | omega

private lemma insertAt_removeAt_lt {n : ℕ} (i j : ℕ) (hi : i < n + 2) (hj : j < n + 2)
    (hij : i < j) (α : Bool) (v : Fin (n + 1) → Bool) :
    removeAt j (insertAt i hi α v) = insertAt i (by omega) α (removeAt (j - 1) v) := by
  ext k; have hk := k.isLt
  simp only [insertAt, removeAt]
  split_ifs <;> first | rfl | omega | exact ext_bool_fin v (by omega)

private lemma insertAt_removeAt_eq {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin n → Bool) :
    removeAt i (insertAt i hi α v) = v := by
  ext k; have hk := k.isLt
  simp only [insertAt, removeAt]
  split_ifs <;> first | omega | exact ext_bool_fin v (by omega)

private lemma insertAt_removeAt_gt {n : ℕ} (i j : ℕ) (hi : i < n + 2) (_hj : j < n + 1)
    (hji : j < i) (α : Bool) (v : Fin (n + 1) → Bool) :
    removeAt j (insertAt i hi α v) = insertAt (i - 1) (by omega) α (removeAt j v) := by
  ext k; have hk := k.isLt
  simp only [insertAt, removeAt]
  split_ifs <;> first | rfl | omega | exact ext_bool_fin v (by omega)

private lemma removeAt_removeAt {n : ℕ} (i j : ℕ) (hij : i ≤ j) (v : Fin (n + 2) → Bool) :
    removeAt j (removeAt i v) = removeAt i (removeAt (j + 1) v) := by
  ext k; have hk := k.isLt
  simp only [removeAt]
  split_ifs <;> first | omega | exact ext_bool_fin v (by omega)

private lemma removeAt_insertAt_of_eq {n : ℕ} (i : Fin (n + 1)) (α : Bool)
    (v : Fin (n + 1) → Bool) (hv : v i = α) :
    insertAt i.1 i.2 α (removeAt i.1 v) = v := by
  ext k; have hk := k.isLt
  simp only [insertAt, removeAt]
  by_cases h1 : k.1 < i.1
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i.1
    · obtain rfl : k = i := Fin.ext h2
      simp only [Nat.lt_irrefl, ↓reduceDIte, hv]
    · have h3 : ¬ (k.1 - 1 < i.1) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact ext_bool_fin v (by omega)

private lemma removeAt_insertAt_flip {n : ℕ} (i : Fin (n + 1)) (α : Bool)
    (v : Fin (n + 1) → Bool) (hv : v i = !α) :
    insertAt i.1 i.2 α (removeAt i.1 v) = flipAt i v := by
  ext k; have hk := k.isLt
  simp only [insertAt, removeAt, flipAt]
  by_cases h1 : k.1 < i.1
  · have hne : k ≠ i := fun h ↦ by subst h; omega
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i.1
    · obtain rfl : k = i := Fin.ext h2
      simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, hv, Bool.not_not]
    · have hne : k ≠ i := fun h ↦ h2 (by rw [h])
      have h3 : ¬ (k.1 - 1 < i.1) := by omega
      simp only [h1, h2, h3, hne, ↓reduceDIte, ↓reduceIte]
      exact ext_bool_fin v (by omega)

private lemma insertAt_removeAt_singleBool {n : ℕ} {i0 j0 : Fin (n + 1)} (hne : i0 ≠ j0) :
    insertAt i0.1 i0.2 false (removeAt i0.1 (singleBool j0 true)) = singleBool j0 true ∧
    insertAt i0.1 i0.2 true (removeAt i0.1 (singleBool j0 true)) =
      (fun k ↦ decide (k = i0 ∨ k = j0)) := by
  have hfalse : singleBool j0 true i0 = false := by simp [singleBool, hne]
  refine ⟨removeAt_insertAt_of_eq i0 false _ hfalse, ?_⟩
  ext k; have hk := k.isLt; have hi := i0.isLt
  simp only [insertAt, removeAt, singleBool]
  by_cases h1 : k.1 < i0.1
  · have hki : k ≠ i0 := fun h ↦ by subst h; omega
    have hkj : (⟨k.1, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
    simp only [h1, hki, hkj, ↓reduceDIte]
    by_cases h : k = j0 <;> simp [h]
  · by_cases h2 : k.1 = i0.1
    · have hki : k = i0 := Fin.ext h2
      simp [hki]
    · have hki : k ≠ i0 := fun h ↦ h2 (by rw [h])
      have hk_pos : 1 ≤ k.1 := by
        have : i0.1 < k.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        omega
      have h3 : ¬ (k.1 - 1 < i0.1) := by omega
      have hkj : (⟨k.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (Nat.sub_add_cancel hk_pos)
      simp only [h1, h2, h3, hki, hkj, ↓reduceDIte]
      by_cases h : k = j0 <;> simp [h]

private lemma insertAt_mergeAt_lt {n : ℕ} (i j : ℕ) (hi : i < n + 3) (hj : j + 1 < n + 3)
    (hij : i < j) (α β : Bool) (v : Fin (n + 2) → Bool) :
    mergeAt j hj β (insertAt i hi α v) =
      insertAt i (by omega) α (mergeAt (j - 1) (by omega) β v) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  ext k; have hk := k.isLt
  simp only [insertAt, mergeAt, Nat.add_sub_cancel]
  by_cases hk1 : k.1 < i
  · have hkj : k.1 < j' + 1 := by omega
    have hkj' : k.1 < j' := by omega
    simp only [hk1, hkj, hkj', ↓reduceDIte]
  · by_cases hk2 : k.1 = i
    · simp only [hk2, hij, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases hk3 : k.1 < j' + 1
      · have hkj' : k.1 - 1 < j' := by omega
        simp only [hk1, hk2, hk3, hkj', ↓reduceDIte]
      · by_cases hk4 : k.1 = j' + 1
        · have hij1 : ¬ (j' + 1 < i) := by omega
          have hij2 : ¬ (j' + 1 = i) := by omega
          have hij3 : ¬ (j' + 1 + 1 < i) := by omega
          have hij4 : ¬ (j' + 1 + 1 = i) := by omega
          simp only [hk4, hij1, hij2, hij3, hij4, Nat.lt_irrefl, Nat.add_sub_cancel, ↓reduceDIte]
        · have hk_pos : 1 ≤ k.1 := by omega
          have hkj1 : ¬ (k.1 - 1 < j') := by omega
          have hkj2 : ¬ (k.1 - 1 = j') := by omega
          have hik1 : ¬ (k.1 + 1 < i) := by omega
          have hik2 : ¬ (k.1 + 1 = i) := by omega
          simp only [hk1, hk2, hk3, hk4, hkj1, hkj2, hik1, hik2, ↓reduceDIte]
          exact ext_bool_fin v (by omega)

private lemma insertAt_mergeAt_self {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Bool) :
    mergeAt i (by omega) α (insertAt i (by omega) α v) = v := by
  ext k; have hk := k.isLt
  simp only [insertAt, mergeAt]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : ¬ (i + 1 < i) := by omega
      have hk2 : ¬ (i + 1 = i) := by omega
      simp only [h2, Nat.lt_irrefl, hk1, hk2, ↓reduceDIte]
      cases α
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact ext_bool_fin v (by omega)
      · simp only [↓reduceIte, Bool.true_and]
        exact ext_bool_fin v (by omega)
    · have hk1 : ¬ (k.1 + 1 < i) := by omega
      have hk2 : ¬ (k.1 + 1 = i) := by omega
      simp only [h1, h2, hk1, hk2, ↓reduceDIte]
      exact ext_bool_fin v (by omega)

private lemma insertAt_mergeAt_succ {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Bool) :
    mergeAt i (by omega) α (insertAt (i + 1) (by omega) α v) = v := by
  ext k; have hk := k.isLt
  simp only [insertAt, mergeAt]
  by_cases h1 : k.1 < i
  · have hk1 : k.1 < i + 1 := by omega
    simp only [h1, hk1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : i < i + 1 := by omega
      simp only [h2, hk1, Nat.lt_irrefl, ↓reduceDIte]
      cases α <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp [ext_bool_fin v (a := i) (b := k.1) h2.symm]
      · simp [ext_bool_fin v (a := i) (b := k.1) h2.symm]
    · have hk1 : ¬ (k.1 + 1 < i + 1) := by omega
      have hk2 : ¬ (k.1 + 1 = i + 1) := by omega
      simp only [h1, h2, hk1, hk2, ↓reduceDIte]
      exact ext_bool_fin v (by omega)

private lemma insertAt_mergeAt_opp_self {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Bool) :
    mergeAt i (by omega) α (insertAt i (by omega) (!α) v) =
      insertAt i hi (!α) (removeAt i v) := by
  ext k; have hk := k.isLt
  simp only [insertAt, mergeAt, removeAt]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : ¬ (i + 1 < i) := by omega
      have hk2 : ¬ (i + 1 = i) := by omega
      simp only [h2, Nat.lt_irrefl, hk1, hk2, ↓reduceDIte]
      cases α <;> simp
    · have hk1 : ¬ (k.1 + 1 < i) := by omega
      have hk2 : ¬ (k.1 + 1 = i) := by omega
      have hk3 : ¬ (k.1 - 1 < i) := by omega
      simp only [h1, h2, hk1, hk2, hk3, ↓reduceDIte]
      exact ext_bool_fin v (by omega)

private lemma insertAt_mergeAt_opp_succ {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Bool) :
    mergeAt i (by omega) α (insertAt (i + 1) (by omega) (!α) v) =
      insertAt i hi (!α) (removeAt i v) := by
  ext k; have hk := k.isLt
  simp only [insertAt, mergeAt, removeAt]
  by_cases h1 : k.1 < i
  · have hk1 : k.1 < i + 1 := by omega
    simp only [h1, hk1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : i < i + 1 := by omega
      simp only [h2, hk1, Nat.lt_irrefl, ↓reduceDIte]
      cases α <;> simp
    · have hk1 : ¬ (k.1 + 1 < i + 1) := by omega
      have hk2 : ¬ (k.1 + 1 = i + 1) := by omega
      have hk3 : ¬ (k.1 - 1 < i) := by omega
      simp only [h1, h2, hk1, hk2, hk3, ↓reduceDIte]
      exact ext_bool_fin v (by omega)

private lemma insertAt_mergeAt_gt {n : ℕ} (i j : ℕ) (hi : i < n + 3) (hj : j + 1 < n + 3)
    (hji : j + 1 < i) (α β : Bool) (v : Fin (n + 2) → Bool) :
    mergeAt j hj β (insertAt i hi α v) =
      insertAt (i - 1) (by omega) α (mergeAt j (by omega) β v) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  ext k; have hk := k.isLt
  simp only [insertAt, mergeAt, Nat.add_sub_cancel]
  by_cases hk1 : k.1 < j
  · have hki : k.1 < i' + 1 := by omega
    have hki' : k.1 < i' := by omega
    simp only [hk1, hki, hki', ↓reduceDIte]
  · by_cases hk2 : k.1 = j
    · have hki : j < i' := by omega
      have hki' : j < i' + 1 := by omega
      have hj1 : j + 1 < i' + 1 := by omega
      simp only [hk2, hki, hki', hj1, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases hki1 : k.1 < i'
      · have hki : k.1 + 1 < i' + 1 := by omega
        simp only [hk1, hk2, hki1, hki, ↓reduceDIte]
      · by_cases hki2 : k.1 = i'
        · have hj1' : ¬ (i' < j) := by omega
          have hj2' : ¬ (i' = j) := by omega
          simp only [hki2, hj1', hj2', Nat.lt_irrefl, ↓reduceDIte]
        · have hki : ¬ (k.1 + 1 < i' + 1) := by omega
          have hki' : ¬ (k.1 + 1 = i' + 1) := by omega
          have hk_pos : 1 ≤ k.1 := by omega
          have hj1' : ¬ (k.1 - 1 < j) := by omega
          have hj2' : ¬ (k.1 - 1 = j) := by omega
          simp only [hk1, hk2, hki1, hki2, hki, hki', hj1', hj2', ↓reduceDIte]
          exact ext_bool_fin v (by omega)

private lemma mergeAt_removeAt_lt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 3) (_hj : j < n + 2)
    (hij : i < j) (α : Bool) (v : Fin (n + 3) → Bool) :
    removeAt j (mergeAt i hi α v) = mergeAt i (by omega) α (removeAt (j + 1) v) := by
  ext k; have hk := k.isLt
  simp only [removeAt, mergeAt]
  by_cases hk1 : k.1 < i
  · have hkj : k.1 < j := by omega
    have hkj1 : k.1 < j + 1 := by omega
    simp only [hk1, hkj, hkj1, ↓reduceDIte]
  · by_cases hk2 : k.1 = i
    · have hkj : i < j := by omega
      have hi1 : i < j + 1 := by omega
      have hi2 : i + 1 < j + 1 := by omega
      simp only [hk2, hkj, hi1, hi2, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases hkj : k.1 < j
      · have hkj1 : k.1 + 1 < j + 1 := by omega
        simp only [hk1, hk2, hkj, hkj1, ↓reduceDIte]
      · have hkj1 : ¬ (k.1 + 1 < j + 1) := by omega
        have hik1 : ¬ (k.1 + 1 < i) := by omega
        have hik2 : ¬ (k.1 + 1 = i) := by omega
        simp only [hk1, hk2, hkj, hkj1, hik1, hik2, ↓reduceDIte]

private lemma mergeAt_removeAt_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Bool) :
    removeAt i (mergeAt i hi α v) = removeAt i (removeAt i v) := by
  ext k; have hk := k.isLt
  simp only [removeAt, mergeAt]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · have hk1 : ¬ (k.1 + 1 < i) := by omega
    have hk2 : ¬ (k.1 + 1 = i) := by omega
    simp only [h1, hk1, hk2, ↓reduceDIte]

private lemma mergeAt_removeAt_gt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 3)
    (hji : j < i) (α : Bool) (v : Fin (n + 3) → Bool) :
    removeAt j (mergeAt i hi α v) = mergeAt (i - 1) (by omega) α (removeAt j v) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  ext k; have hk := k.isLt
  simp only [removeAt, mergeAt, Nat.add_sub_cancel]
  by_cases hkj : k.1 < j
  · have hki : k.1 < i' + 1 := by omega
    have hki1 : k.1 < i' := by omega
    simp only [hkj, hki, hki1, ↓reduceDIte]
  · by_cases hki1 : k.1 < i'
    · have hki : k.1 + 1 < i' + 1 := by omega
      simp only [hkj, hki1, hki, ↓reduceDIte]
    · by_cases hki2 : k.1 = i'
      · have hj1 : ¬ (i' < j) := by omega
        have hj2 : ¬ (i' + 1 < j) := by omega
        simp only [hki2, hj1, hj2, Nat.lt_irrefl, ↓reduceDIte]
      · have hki : ¬ (k.1 + 1 < i' + 1) := by omega
        have hki' : ¬ (k.1 + 1 = i' + 1) := by omega
        have hj1 : ¬ (k.1 + 1 < j) := by omega
        simp only [hkj, hki1, hki2, hki, hki', hj1, ↓reduceDIte]

private lemma mergeAt_mergeAt_lt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 3) (hj : j + 1 < n + 2)
    (hij : i < j) (α β : Bool) (v : Fin (n + 3) → Bool) :
    mergeAt j hj β (mergeAt i hi α v) =
      mergeAt i (by omega) α (mergeAt (j + 1) (by omega) β v) := by
  ext k; have hk := k.isLt
  simp only [mergeAt]
  by_cases hk1 : k.1 < i
  · have hk2 : k.1 < j := by omega
    have hk3 : k.1 < j + 1 := by omega
    simp only [hk1, hk2, hk3, ↓reduceDIte]
  · by_cases hk2 : k.1 = i
    · have hkj : i < j := by omega
      have hi0 : i < j + 1 := by omega
      have hi1 : i + 1 < j + 1 := by omega
      simp only [hk2, hkj, hi0, hi1, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases hkj : k.1 < j
      · have hkj1 : k.1 + 1 < j + 1 := by omega
        simp only [hk1, hk2, hkj, hkj1, ↓reduceDIte]
      · by_cases hkj2 : k.1 = j
        · have hji1 : ¬ (j < i) := by omega
          have hji2 : ¬ (j = i) := by omega
          have hik1 : ¬ (j + 1 < i) := by omega
          have hik2 : ¬ (j + 1 = i) := by omega
          simp only [hkj2, hji1, hji2, hik1, hik2, Nat.lt_irrefl, ↓reduceDIte]
        · have hik1 : ¬ (k.1 + 1 < i) := by omega
          have hik2 : ¬ (k.1 + 1 = i) := by omega
          have hkj1 : ¬ (k.1 + 1 < j + 1) := by omega
          have hkj1' : ¬ (k.1 + 1 = j + 1) := by omega
          simp only [hk1, hk2, hkj, hkj2, hik1, hik2, hkj1, hkj1', ↓reduceDIte]

private lemma mergeAt_mergeAt_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 3) → Bool) :
    mergeAt i hi α (mergeAt i (by omega) α v) =
      mergeAt i hi α (mergeAt (i + 1) (by omega) α v) := by
  ext k; have hk := k.isLt
  simp only [mergeAt]
  by_cases hk1 : k.1 < i
  · have hk2 : k.1 < i + 1 := by omega
    simp only [hk1, hk2, ↓reduceDIte]
  · by_cases hk2 : k.1 = i
    · have hi1 : ¬ (i + 1 < i) := by omega
      have hi2 : ¬ (i + 1 = i) := by omega
      have hi3 : i < i + 1 := by omega
      simp only [hk2, Nat.lt_irrefl, hi1, hi2, hi3, ↓reduceDIte]
      cases α <;> simp [Bool.and_assoc, Bool.or_assoc]
    · have hi1 : ¬ (k.1 + 1 < i + 1) := by omega
      have hi2 : ¬ (k.1 + 1 = i + 1) := by omega
      have hi3 : ¬ (k.1 + 1 < i) := by omega
      have hi4 : ¬ (k.1 + 1 = i) := by omega
      simp only [hk1, hk2, hi1, hi2, hi3, hi4, ↓reduceDIte]

private lemma mergeAt_apply_gt {n : ℕ} {i j : ℕ} (hi : i + 1 < n + 2) (hij : i < j)
    (hj : j < n + 1) (α : Bool) (v : Fin (n + 2) → Bool) :
    mergeAt i hi α v ⟨j, hj⟩ = v ⟨j + 1, by omega⟩ := by
  have h1 : ¬ (j < i) := by omega
  have h2 : ¬ (j = i) := by omega
  simp only [mergeAt, h1, h2, ↓reduceDIte]

private lemma mergeAt_apply_lt {n : ℕ} {i j : ℕ} (hi : i + 1 < n + 2) (hji : j < i)
    (α : Bool) (v : Fin (n + 2) → Bool) :
    mergeAt i hi α v ⟨j, by omega⟩ = v ⟨j, by omega⟩ := by
  simp only [mergeAt, hji, ↓reduceDIte]

private lemma mergeAt_apply_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Bool) :
    mergeAt i hi α v ⟨i, by omega⟩ =
      if α then (v ⟨i, by omega⟩ && v ⟨i + 1, hi⟩)
      else (v ⟨i, by omega⟩ || v ⟨i + 1, hi⟩) := by
  simp only [mergeAt, Nat.lt_irrefl, ↓reduceDIte]

private lemma mergeAt_eq_removeAt_left {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Bool) (hv : v ⟨i, by omega⟩ = α) :
    mergeAt i hi α v = removeAt i v := by
  ext k; simp only [mergeAt, removeAt]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · subst h2; simp only [Nat.lt_irrefl, hv, ↓reduceDIte]; cases α <;> simp
    · simp only [h1, h2, ↓reduceDIte]

private lemma mergeAt_eq_removeAt_right {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Bool) (hv : v ⟨i + 1, hi⟩ = α) :
    mergeAt i hi α v = removeAt (i + 1) v := by
  ext k; simp only [mergeAt, removeAt]
  by_cases h1 : k.1 < i
  · have h2 : k.1 < i + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have h3 : k.1 < i + 1 := by omega
      subst h2; simp only [Nat.lt_irrefl, h3, hv, ↓reduceDIte]; cases α <;> simp
    · have h3 : ¬ (k.1 < i + 1) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]

private lemma mergeAt_eq_removeAt_opp_left {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Bool) (hv : v ⟨i, by omega⟩ = !α) :
    mergeAt i hi α v = removeAt (i + 1) v := by
  ext k; simp only [mergeAt, removeAt]
  by_cases h1 : k.1 < i
  · have h2 : k.1 < i + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have h3 : k.1 < i + 1 := by omega
      subst h2; simp only [Nat.lt_irrefl, h3, hv, ↓reduceDIte]; cases α <;> simp
    · have h3 : ¬ (k.1 < i + 1) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]

private lemma mergeAt_eq_removeAt_opp_right {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Bool) (hv : v ⟨i + 1, hi⟩ = !α) :
    mergeAt i hi α v = removeAt i v := by
  ext k; simp only [mergeAt, removeAt]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · subst h2; simp only [Nat.lt_irrefl, hv, ↓reduceDIte]; cases α <;> simp
    · simp only [h1, h2, ↓reduceDIte]

private lemma mergeAt_singleBool_false_left {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) :
    mergeAt i hi false (singleBool ⟨i, by omega⟩ true) = singleBool ⟨i, by omega⟩ true := by
  ext k; have hk := k.isLt; simp only [mergeAt, singleBool]
  by_cases h1 : k.1 < i
  · have hne : k ≠ ⟨i, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hne' : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, hne', ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · have hk_eq : k = ⟨i, by omega⟩ := Fin.ext h2
      simp [hk_eq]
    · have hne : k ≠ ⟨i, by omega⟩ := fun h ↦ h2 (by rw [h])
      have hne' : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [h1, h2, hne, hne', ↓reduceDIte, ↓reduceIte]

private lemma mergeAt_singleBool_false_right {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) :
    mergeAt i hi false (singleBool ⟨i + 1, hi⟩ true) = singleBool ⟨i, by omega⟩ true := by
  ext k; have hk := k.isLt; simp only [mergeAt, singleBool]
  by_cases h1 : k.1 < i
  · have hne : k ≠ ⟨i, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hne' : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, hne', ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · have hk_eq : k = ⟨i, by omega⟩ := Fin.ext h2
      simp [hk_eq]
    · have hne : k ≠ ⟨i, by omega⟩ := fun h ↦ h2 (by rw [h])
      have hne' : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [h1, h2, hne, hne', ↓reduceDIte, ↓reduceIte]

private lemma mergeAt_singleBool_true_left {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) :
    mergeAt i hi true (singleBool ⟨i, by omega⟩ true) = (fun _ ↦ false) := by
  ext k; have hk := k.isLt; simp only [mergeAt, singleBool]
  by_cases h1 : k.1 < i
  · have hne' : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne', ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · have hne' : (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp only [h2, hne', Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, Bool.and_false]
    · have hne' : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [h1, h2, hne', ↓reduceDIte, ↓reduceIte]

private lemma mergeAt_singleBool_true_right {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) :
    mergeAt i hi true (singleBool ⟨i + 1, hi⟩ true) = (fun _ ↦ false) := by
  ext k; have hk := k.isLt; simp only [mergeAt, singleBool]
  by_cases h1 : k.1 < i
  · have hne' : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne', ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · have hne' : (⟨i, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp only [h2, hne', Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, Bool.false_and]
    · have hne' : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [h1, h2, hne', ↓reduceDIte, ↓reduceIte]

private lemma removeAt_singleBool_eq {n : ℕ} (i : Fin (n + 1)) :
    removeAt i.1 (singleBool i true) = (fun _ ↦ false) := by
  ext k; have hk := k.isLt; simp only [removeAt, singleBool]
  by_cases h1 : k.1 < i.1
  · have hne : (⟨k.1, by omega⟩ : Fin (n + 1)) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]
  · have hne : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]

namespace NormCube

/-- Face operation on normalized cubical nerve cells `NormCube A`. -/
def face (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (f : NormCube A (n + 1)) : NormCube A n :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  { val := fun v ↦ f.val (insertAt (i - 1) (by omega) α v) - f.val (singleBool i0 α)
    val_zero := by rw [insertAt_zero, sub_self] }

/-- Degeneracy operation on normalized cubical nerve cells `NormCube A`. -/
def degen (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i)
    (_hin : i ≤ n + 1) (f : NormCube A n) : NormCube A (n + 1) :=
  { val := fun v ↦ f.val (removeAt (i - 1) v)
    val_zero := by rw [removeAt_zero, f.val_zero] }

/-- Composition operation on normalized cubical nerve cells `NormCube A`. -/
def comp (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (f g : NormCube A (n + 1)) : NormCube A (n + 1) :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  { val := fun v ↦ if v i0 = false then f.val v else g.val v + f.val (singleBool i0 true)
    val_zero := by simp [f.val_zero] }

/-- Connection operation on normalized cubical nerve cells `NormCube A`. -/
def conn (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (f : NormCube A (n + 1)) : NormCube A (n + 2) :=
  { val := fun v ↦ f.val (mergeAt (i - 1) (by omega) α v)
    val_zero := by rw [mergeAt_zero, f.val_zero] }

/-- $R_{n+1,i}$-inverse operation on normalized cubical nerve cells `NormCube A`. -/
def inv (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (f : NormCube A (n + 1)) : NormCube A (n + 1) :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  { val := fun v ↦ f.val (flipAt i0 v) - f.val (singleBool i0 true)
    val_zero := by
      have h0 : flipAt i0 (fun _ ↦ false) = singleBool i0 true := by
        ext k; simp [flipAt, singleBool]
      rw [h0, sub_self] }

/-- Evaluation of `NormCube.face A` at any vertex vector `v`. -/
lemma face_val (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (α : Bool) (f : NormCube A (n + 1)) (v : Fin n → Bool) :
    (face A i hi1 hin α f).val v =
      f.val (fun k : Fin (n + 1) ↦
        if _ : k.1 < i - 1 then v ⟨k.1, by omega⟩
        else if _ : k.1 = i - 1 then α else v ⟨k.1 - 1, by omega⟩) -
      f.val (fun k : Fin (n + 1) ↦ if k = ⟨i - 1, by omega⟩ then α else false) := by
  rfl

/-- Evaluation of `NormCube.degen A` at any vertex vector `v`. -/
lemma degen_val (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (f : NormCube A n) (v : Fin (n + 1) → Bool) :
    (degen A i hi1 hin f).val v =
      f.val (fun k : Fin n ↦
        if _ : k.1 < i - 1 then v ⟨k.1, by omega⟩ else v ⟨k.1 + 1, by omega⟩) := by
  rfl

/-- Evaluation of `NormCube.comp A` at any vertex vector `v`. -/
lemma comp_val (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (f g : NormCube A (n + 1)) (v : Fin (n + 1) → Bool) :
    (comp A i hi1 hin f g).val v =
      if v ⟨i - 1, by omega⟩ = false then f.val v
      else g.val v +
        f.val (fun k : Fin (n + 1) ↦ if k = ⟨i - 1, by omega⟩ then true else false) := by
  rfl

/-- Evaluation of `NormCube.conn A` at any vertex vector `v`. -/
lemma conn_val (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (α : Bool) (f : NormCube A (n + 1)) (v : Fin (n + 2) → Bool) :
    (conn A i hi1 hin α f).val v =
      f.val (fun k : Fin (n + 1) ↦
        if _ : k.1 < i - 1 then v ⟨k.1, by omega⟩
        else if _ : k.1 = i - 1 then
          if α then (v ⟨i - 1, by omega⟩ && v ⟨i - 1 + 1, by omega⟩)
          else (v ⟨i - 1, by omega⟩ || v ⟨i - 1 + 1, by omega⟩)
        else v ⟨k.1 + 1, by omega⟩) := by
  rfl

/-- Evaluation of `NormCube.inv A` at any vertex vector `v`. -/
lemma inv_val (A : Type u) [AddCommGroup A] {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (f : NormCube A (n + 1)) (v : Fin (n + 1) → Bool) :
    (inv A i hi1 hin f).val v =
      f.val (fun k : Fin (n + 1) ↦
        if k = ⟨i - 1, by omega⟩ then !(v ⟨i - 1, by omega⟩) else v k) -
      f.val (fun k : Fin (n + 1) ↦ if k = ⟨i - 1, by omega⟩ then true else false) := by
  rfl

end NormCube

/-- Canonical classical cubical $(\omega,0)$-groupoid associated to any `[AddCommGroup A]`,
providing a non-degenerate inhabitant of `ClassCubOmegaCat`, `ClassCubOmegaConnCat`, and
`ClassCubOmegaInvCat 0`. -/
@[expose]
def abelianCubicalNerve (A : Type u) [AddCommGroup A] : ClassCubOmegaInvCat.{u} 0 where
  Cell := NormCube A
  face := NormCube.face A
  degen := NormCube.degen A
  comp i hi1 hin f g _ := NormCube.comp A i hi1 hin f g
  face_comp_false' {n i} hi1 hin {a b} _ := by
    ext v
    dsimp [NormCube.face, NormCube.comp]
    have hins : insertAt (i - 1) (by omega) false v ⟨i - 1, by omega⟩ = false :=
      insertAt_apply_eq (i - 1) (by omega) false v
    have h0 : (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) false) ⟨i - 1, by omega⟩ = false := by
      simp [singleBool_apply]
    simp only [hins, h0, ↓reduceIte]
  face_comp_true' {n i} hi1 hin {a b} _ := by
    ext v
    dsimp [NormCube.face, NormCube.comp]
    have hins : insertAt (i - 1) (by omega) true v ⟨i - 1, by omega⟩ = true :=
      insertAt_apply_eq (i - 1) (by omega) true v
    have h0 : (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) ⟨i - 1, by omega⟩ = true := by
      simp [singleBool_apply]
    simp only [hins, h0, Bool.true_eq_false, ↓reduceIte]
    abel
  comp_assoc' {n i} hi1 hin {a b c} _ _ _ _ := by
    ext v
    dsimp [NormCube.comp]
    have hsingle :
        (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) ⟨i - 1, by omega⟩ = true := by
      simp [singleBool_apply]
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, hsingle, Bool.true_eq_false, ↓reduceIte]
      abel
  comp_degen_right' {n i} hi1 hin a _ := by
    ext v
    dsimp [NormCube.comp, NormCube.degen, NormCube.face]
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      have hrem : insertAt (i - 1) (by omega) true (removeAt (i - 1) v) = v :=
        removeAt_insertAt_of_eq ⟨i - 1, by omega⟩ true v hvt
      rw [hrem]
      abel
  degen_comp_left' {n i} hi1 hin a _ := by
    ext v
    dsimp [NormCube.comp, NormCube.degen, NormCube.face]
    have hsingle : removeAt (i - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) =
        (fun _ ↦ false) := removeAt_singleBool_eq ⟨i - 1, by omega⟩
    have hsing_val : a.val (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) false) = 0 := by
      rw [singleBool_false, a.val_zero]
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
      have hrem := removeAt_insertAt_of_eq (⟨i - 1, by omega⟩ : Fin (n + 1)) false v hv
      rw [hrem, hsing_val, sub_zero]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      rw [hsingle, insertAt_zero, hsing_val, sub_zero, add_zero]
  face_face' {n i j} hi1 hij hjn α β a := by
    ext v
    dsimp [NormCube.face]
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    have h1 := insertAt_insertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β v
    have h2 : insertAt (j - 1) (by omega) β (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α) =
        insertAt (i - 1) (by omega) α (singleBool (⟨j - 1 - 1, by omega⟩ : Fin (n + 1)) β) := by
      rw [← insertAt_zero (i - 1) (by omega) α, ← insertAt_zero (j - 1 - 1) (by omega) β]
      exact insertAt_insertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β _
    rw [h1, h2]
  face_comp_lt' {n i j} hi1 hij hjn α {a b} h _ := by
    ext v
    dsimp [NormCube.face, NormCube.comp]
    have hs : (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) ⟨j - 1, by omega⟩ = false := by
      have hne : (⟨j - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; simp at this; omega
      simp [singleBool, hne]
    simp only [hs, ↓reduceIte]
    have hu : insertAt (i - 1) (by omega) α v ⟨j - 1, by omega⟩ = v ⟨j - 1 - 1, by omega⟩ :=
      insertAt_apply_gt (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega) α v
    rw [hu]
    by_cases hv : v ⟨j - 1 - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨j - 1 - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      have hval := congrFun (congrArg NormCube.val h)
        (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α)
      dsimp [NormCube.face] at hval
      have hs0 : insertAt (j - 1) (by omega) false
          (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α) =
          singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α := by
        rw [← insertAt_zero (n := n) (i - 1) (by omega) α,
          ← insertAt_zero (n := n + 1) (i - 1) (by omega) α]
        have h' := insertAt_insertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α false
          (fun _ : Fin n ↦ false)
        rw [insertAt_zero (n := n) (j - 1 - 1) (by omega) false, singleBool_false] at h'
        exact h'
      have hs1 : insertAt (j - 1) (by omega) true
          (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) α) =
          insertAt (i - 1) (by omega) α
            (singleBool (⟨j - 1 - 1, by omega⟩ : Fin (n + 1)) true) := by
        rw [← insertAt_zero (i - 1) (by omega) α, ← insertAt_zero (j - 1 - 1) (by omega) true]
        exact insertAt_insertAt (i - 1) (j - 1) (by omega) (by omega) (by omega) α true
          (fun _ : Fin n ↦ false)
      rw [hs0, hs1, singleBool_false, b.val_zero, sub_zero] at hval
      rw [← hval]
      abel
  face_comp_gt' {n i j} hj1 hji hin α {a b} h _ := by
    ext v
    dsimp [NormCube.face, NormCube.comp]
    have hs : (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) ⟨j - 1, by omega⟩ = false := by
      have hne : (⟨j - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; simp at this; omega
      simp [singleBool, hne]
    simp only [hs, ↓reduceIte]
    have hu : insertAt (i - 1) (by omega) α v ⟨j - 1, by omega⟩ = v ⟨j - 1, by omega⟩ :=
      insertAt_apply_lt (i := i - 1) (j := j - 1) (by omega) (by omega) α v
    rw [hu]
    by_cases hv : v ⟨j - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
    · have hvt : v ⟨j - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte]
      have hval := congrFun (congrArg NormCube.val h)
        (singleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α)
      dsimp [NormCube.face] at hval
      have hs0 : insertAt (j - 1) (by omega) false
          (singleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α) =
          singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α := by
        have h_eq : singleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α =
            insertAt (i - 1 - 1) (by omega) α (fun _ : Fin n ↦ false) := by
          rw [insertAt_zero]
          congr 1
        rw [h_eq, ← insertAt_zero (n := n + 1) (i - 1) (by omega) α]
        have h' := insertAt_insertAt (j - 1) (i - 1) (by omega) (by omega) (by omega) false α
          (fun _ : Fin n ↦ false)
        rw [insertAt_zero (n := n) (j - 1) (by omega) false, singleBool_false] at h'
        exact h'.symm
      have hs1 : insertAt (j - 1) (by omega) true
          (singleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α) =
          insertAt (i - 1) (by omega) α (singleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true) := by
        have h_eq : singleBool (⟨i - 2, by omega⟩ : Fin (n + 1)) α =
            insertAt (i - 1 - 1) (by omega) α (fun _ : Fin n ↦ false) := by
          rw [insertAt_zero]
          congr 1
        rw [h_eq, ← insertAt_zero (n := n) (j - 1) (by omega) true]
        exact (insertAt_insertAt (j - 1) (i - 1) (by omega) (by omega) (by omega) true α
          (fun _ : Fin n ↦ false)).symm
      rw [hs0, hs1, singleBool_false, b.val_zero, sub_zero] at hval
      rw [← hval]
      abel
  interchange' {n i j} hi1 hin hj1 hjn hij {a b c d} hab _ hac _ _ _ := by
    ext v
    dsimp [NormCube.comp]
    have hne : (⟨i - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; exact hij (by omega)
    have hsi : (singleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true) ⟨i - 1, by omega⟩ = false := by
      simp [singleBool, hne]
    have hsj : (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true) ⟨j - 1, by omega⟩ = false := by
      simp [singleBool, hne.symm]
    by_cases hvj : v ⟨j - 1, by omega⟩ = false <;> by_cases hvi : v ⟨i - 1, by omega⟩ = false
    · simp only [hvj, hvi, ↓reduceIte]
    · have hvit : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      simp only [hvj, hvit, hsj, Bool.true_eq_false, ↓reduceIte]
    · have hvjt : v ⟨j - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvj
      simp only [hvjt, hvi, hsi, Bool.true_eq_false, ↓reduceIte]
    · have hvjt : v ⟨j - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvj
      have hvit : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      simp only [hvjt, hvit, hsi, hsj, Bool.true_eq_false, ↓reduceIte]
      have h1 := insertAt_removeAt_singleBool hne
      have h2 := insertAt_removeAt_singleBool hne.symm
      have hab_val := congrFun (congrArg NormCube.val hab)
        (removeAt (i - 1) (singleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true))
      have hac_val := congrFun (congrArg NormCube.val hac)
        (removeAt (j - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true))
      dsimp [NormCube.face] at hab_val hac_val
      have h1_eq := h1.1
      have h1_or := h1.2
      have h2_eq := h2.1
      have h2_or := h2.2
      change insertAt (i - 1) (by omega) false
          (removeAt (i - 1) (singleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true)) =
          singleBool ⟨j - 1, by omega⟩ true at h1_eq
      change insertAt (i - 1) (by omega) true
          (removeAt (i - 1) (singleBool (⟨j - 1, by omega⟩ : Fin (n + 1)) true)) = _ at h1_or
      change insertAt (j - 1) (by omega) false
          (removeAt (j - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true)) =
          singleBool ⟨i - 1, by omega⟩ true at h2_eq
      change insertAt (j - 1) (by omega) true
          (removeAt (j - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 1)) true)) = _ at h2_or
      rw [h1_eq, h1_or, singleBool_false, b.val_zero, sub_zero] at hab_val
      rw [h2_eq, h2_or, singleBool_false, c.val_zero, sub_zero] at hac_val
      have heq_both :
          (fun k : Fin (n + 1) ↦ decide (k = ⟨i - 1, by omega⟩ ∨ k = ⟨j - 1, by omega⟩)) =
          (fun k : Fin (n + 1) ↦ decide (k = ⟨j - 1, by omega⟩ ∨ k = ⟨i - 1, by omega⟩)) := by
        ext k; simp [Or.comm]
      rw [← heq_both] at hac_val
      have hcomm : b.val (singleBool ⟨j - 1, by omega⟩ true) +
            a.val (singleBool ⟨i - 1, by omega⟩ true) =
          c.val (singleBool ⟨i - 1, by omega⟩ true) +
            a.val (singleBool ⟨j - 1, by omega⟩ true) := by
        have hA : b.val (singleBool ⟨j - 1, by omega⟩ true) +
              a.val (singleBool ⟨i - 1, by omega⟩ true) =
            a.val (fun k ↦ decide (k = ⟨i - 1, by omega⟩ ∨ k = ⟨j - 1, by omega⟩)) := by
          rw [← hab_val]; abel
        have hB : c.val (singleBool ⟨i - 1, by omega⟩ true) +
              a.val (singleBool ⟨j - 1, by omega⟩ true) =
            a.val (fun k ↦ decide (k = ⟨i - 1, by omega⟩ ∨ k = ⟨j - 1, by omega⟩)) := by
          rw [← hac_val]; abel
        exact hA.trans hB.symm
      calc
        d.val v + c.val (singleBool ⟨i - 1, by omega⟩ true) +
              a.val (singleBool ⟨j - 1, by omega⟩ true)
            = d.val v + (c.val (singleBool ⟨i - 1, by omega⟩ true) +
              a.val (singleBool ⟨j - 1, by omega⟩ true)) := by abel
        _ = d.val v + (b.val (singleBool ⟨j - 1, by omega⟩ true) +
              a.val (singleBool ⟨i - 1, by omega⟩ true)) := by rw [hcomm]
        _ = d.val v + b.val (singleBool ⟨j - 1, by omega⟩ true) +
              a.val (singleBool ⟨i - 1, by omega⟩ true) := by abel
  face_degen_lt' {n i j} hi1 hij hjn α a := by
    ext v
    dsimp [NormCube.face, NormCube.degen]
    rw [insertAt_removeAt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega) α v]
    have hs : removeAt (j - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) =
        singleBool ⟨i - 1, by omega⟩ α := by
      rw [← insertAt_zero (i - 1) (by omega) α,
        insertAt_removeAt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega) α,
        removeAt_zero, insertAt_zero]
    rw [hs]
  face_degen_eq' {n i} hi1 hin α a := by
    ext v
    dsimp [NormCube.face, NormCube.degen]
    rw [insertAt_removeAt_eq, ← insertAt_zero (i - 1) (by omega) α, insertAt_removeAt_eq,
      a.val_zero, sub_zero]
  face_degen_gt' {n i j} hj1 hji hin α a := by
    ext v
    dsimp [NormCube.face, NormCube.degen]
    rw [insertAt_removeAt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α v]
    have hs : removeAt (j - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α) =
        singleBool ⟨i - 1 - 1, by omega⟩ α := by
      rw [← insertAt_zero (i - 1) (by omega) α,
        insertAt_removeAt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α,
        removeAt_zero, insertAt_zero]
    rw [hs]
  degen_comp_le' {n i j} hi1 hij hjn {a b} _ _ := by
    ext v
    dsimp [NormCube.degen, NormCube.comp]
    have hr : removeAt (i - 1) v ⟨j - 1, by omega⟩ = v ⟨j, by omega⟩ := by
      simp only [removeAt]
      have hne : ¬ (j - 1 < i - 1) := by omega
      simp only [hne, ↓reduceDIte]
      exact ext_bool_fin v (by omega)
    have hs : removeAt (i - 1) (singleBool (⟨j, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨j - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [removeAt, singleBool_apply]
      by_cases h1 : k.1 < i - 1
      · have hne1 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨j, by omega⟩ ↔
            k = ⟨j - 1, by omega⟩ := by
          simp only [Fin.ext_iff]; omega
        simp only [h1, heq, ↓reduceDIte]
    rw [hr, hs]
  degen_comp_gt' {n i j} hj1 hji hin {a b} _ _ := by
    ext v
    dsimp [NormCube.degen, NormCube.comp]
    have hr : removeAt (i - 1) v ⟨j - 1, by omega⟩ = v ⟨j - 1, by omega⟩ := by
      simp only [removeAt, show j - 1 < i - 1 by omega, ↓reduceDIte]
    have hs : removeAt (i - 1) (singleBool (⟨j - 1, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨j - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [removeAt, singleBool_apply]
      by_cases h1 : k.1 < i - 1
      · have heq : (⟨k.1, by omega⟩ : Fin (n + 2)) = ⟨j - 1, by omega⟩ ↔
            k = ⟨j - 1, by omega⟩ := by
          simp only [Fin.ext_iff]
        simp only [h1, heq, ↓reduceDIte]
      · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
    rw [hr, hs]
  degen_degen' {n i j} hi1 hij hjn a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext v
    dsimp [NormCube.degen]
    exact congrArg a.val (removeAt_removeAt (i - 1) j' (by omega) v)
  conn := NormCube.conn A
  face_conn_lt' {n i j} hi1 hij hjn α β a := by
    ext v
    dsimp [NormCube.face, NormCube.conn]
    have hs : mergeAt (j - 1) (by omega) β (singleBool (⟨i - 1, by omega⟩ : Fin (n + 3)) α) =
        singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) α := by
      rw [← insertAt_zero (i - 1) (by omega) α,
        insertAt_mergeAt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β,
        mergeAt_zero, insertAt_zero]
    rw [insertAt_mergeAt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β v, hs]
  face_conn_self' {n j} hj1 hjn α a := by
    ext v
    dsimp [NormCube.face, NormCube.conn]
    rw [insertAt_mergeAt_self (j - 1) (by omega), ← insertAt_zero (j - 1) (by omega) α,
      insertAt_mergeAt_self (j - 1) (by omega), a.val_zero, sub_zero]
  face_conn_succ' {n j} hj1 hjn α a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext v
    dsimp [NormCube.face, NormCube.conn]
    rw [insertAt_mergeAt_succ j' (by omega), ← insertAt_zero (j' + 1) (by omega) α,
      insertAt_mergeAt_succ j' (by omega), a.val_zero, sub_zero]
  face_conn_opp_self' {n j} hj1 hjn α a := by
    ext v
    dsimp [NormCube.face, NormCube.conn, NormCube.degen]
    rw [insertAt_mergeAt_opp_self (j - 1) (by omega), ← insertAt_zero (j - 1) (by omega) (!α),
      insertAt_mergeAt_opp_self (j - 1) (by omega), removeAt_zero, insertAt_zero]
  face_conn_opp_succ' {n j} hj1 hjn α a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext v
    dsimp [NormCube.face, NormCube.conn, NormCube.degen]
    rw [insertAt_mergeAt_opp_succ j' (by omega), ← insertAt_zero (j' + 1) (by omega) (!α),
      insertAt_mergeAt_opp_succ j' (by omega), removeAt_zero, insertAt_zero]
  face_conn_gt' {n i j} hj1 hji hin α β a := by
    ext v
    dsimp [NormCube.face, NormCube.conn]
    have hs : mergeAt (j - 1) (by omega) β (singleBool (⟨i - 1, by omega⟩ : Fin (n + 3)) α) =
        singleBool (⟨i - 1 - 1, by omega⟩ : Fin (n + 2)) α := by
      rw [← insertAt_zero (i - 1) (by omega) α,
        insertAt_mergeAt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β,
        mergeAt_zero, insertAt_zero]
    rw [insertAt_mergeAt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α β v, hs]
  conn_comp_lt' {n i j} hi1 hij hjn α {a b} _ _ := by
    ext v
    dsimp [NormCube.conn, NormCube.comp]
    have hm : mergeAt (i - 1) (by omega) α v ⟨j - 1, by omega⟩ = v ⟨j, by omega⟩ := by
      have hm0 := mergeAt_apply_gt (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega) α v
      rwa [ext_bool_fin v (a := j - 1 + 1) (b := j) (by omega)] at hm0
    have hs : mergeAt (i - 1) (by omega) α (singleBool (⟨j, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨j - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [mergeAt, singleBool]
      by_cases h1 : k.1 < i - 1
      · have hne : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne' : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, hne, hne', ↓reduceDIte, ↓reduceIte]
      · by_cases h2 : k.1 = i - 1
        · have hne : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne1 : (⟨i - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : (⟨i - 1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp only [h2, hne, hne1, hne2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]; cases α <;> rfl
        · have heq : k = ⟨j - 1, by omega⟩ ↔
              (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨j, by omega⟩ := by
            simp only [Fin.ext_iff]; omega
          simp only [h1, h2, heq, ↓reduceDIte]
    rw [hm, hs]
  conn_comp_false' {n i} hi1 hin {a b} _ _ _ _ := by
    ext v
    dsimp [NormCube.conn, NormCube.comp, NormCube.degen]
    have hi_eq : i - 1 + 1 = i := by omega
    have hs_true : mergeAt (i - 1) (by omega) false
        (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨i - 1, by omega⟩ true := mergeAt_singleBool_false_left (i - 1) (by omega)
    have hs_false_r : mergeAt (i - 1) (by omega) false
        (singleBool (⟨i, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨i - 1, by omega⟩ true := by
      simpa [hi_eq] using mergeAt_singleBool_false_right (i - 1) (by omega)
    have hr_true : removeAt (i - 1) (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) true) =
        (fun _ ↦ false) := removeAt_singleBool_eq ⟨i - 1, by omega⟩
    have hm : mergeAt (i - 1) (by omega) false v ⟨i - 1, by omega⟩ =
        (v ⟨i - 1, by omega⟩ || v ⟨i, by omega⟩) := by
      have hm0 := mergeAt_apply_eq (i - 1) (by omega) false v
      simp only [Bool.false_eq_true, ↓reduceIte] at hm0
      rwa [ext_bool_fin v (a := i - 1 + 1) (b := i) hi_eq] at hm0
    have hs_r_at : (singleBool (⟨i, by omega⟩ : Fin (n + 2)) true) ⟨i - 1, by omega⟩ = false := by
      have hne : (⟨i - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [singleBool, hne]
    rw [hm]
    by_cases hvi : v ⟨i, by omega⟩ = false <;> by_cases hvi1 : v ⟨i - 1, by omega⟩ = false
    · simp only [hvi, hvi1, Bool.false_or, ↓reduceIte]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi1
      simp only [hvt, hvi, Bool.true_or, Bool.true_eq_false, ↓reduceIte]
      have hmr : mergeAt (i - 1) (by omega) false v = removeAt i v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_right (i - 1) (by omega) false v
          (by simpa [hi_eq] using hvi)
      rw [hmr, hs_true]
    · have hvt : v ⟨i, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      simp only [hvt, hvi1, hs_r_at, Bool.false_or, Bool.true_eq_false, ↓reduceIte]
      have hml : mergeAt (i - 1) (by omega) false v = removeAt (i - 1) v :=
        mergeAt_eq_removeAt_left (i - 1) (by omega) false v hvi1
      rw [hml, hs_false_r]
    · have hvt : v ⟨i, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      have hvt1 : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi1
      simp only [hvt, hvt1, hs_r_at, Bool.true_or, Bool.true_eq_false, ↓reduceIte]
      rw [hr_true, b.val_zero, add_zero, hs_false_r]
  conn_comp_true' {n i} hi1 hin {a b} _ _ _ _ := by
    ext v
    dsimp [NormCube.conn, NormCube.comp, NormCube.degen]
    have hi_eq : i - 1 + 1 = i := by omega
    have hs_true : mergeAt (i - 1) (by omega) true
        (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) true) = (fun _ ↦ false) :=
      mergeAt_singleBool_true_left (i - 1) (by omega)
    have hs_true_r : mergeAt (i - 1) (by omega) true
        (singleBool (⟨i, by omega⟩ : Fin (n + 2)) true) = (fun _ ↦ false) := by
      simpa [hi_eq] using mergeAt_singleBool_true_right (i - 1) (by omega)
    have hr_true : removeAt i (singleBool (⟨i - 1, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨i - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [removeAt, singleBool]
      by_cases h1 : k.1 < i
      · have heq : (⟨k.1, by omega⟩ : Fin (n + 2)) = ⟨i - 1, by omega⟩ ↔
            k = ⟨i - 1, by omega⟩ := by
          simp only [Fin.ext_iff]
        simp only [h1, heq, ↓reduceDIte]
      · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : k ≠ ⟨i - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
    have hm : mergeAt (i - 1) (by omega) true v ⟨i - 1, by omega⟩ =
        (v ⟨i - 1, by omega⟩ && v ⟨i, by omega⟩) := by
      have hm0 := mergeAt_apply_eq (i - 1) (by omega) true v
      simp only [↓reduceIte] at hm0
      rwa [ext_bool_fin v (a := i - 1 + 1) (b := i) hi_eq] at hm0
    have hs_r_at : (singleBool (⟨i, by omega⟩ : Fin (n + 2)) true) ⟨i - 1, by omega⟩ = false := by
      have hne : (⟨i - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [singleBool, hne]
    rw [hm]
    by_cases hvi : v ⟨i, by omega⟩ = false <;> by_cases hvi1 : v ⟨i - 1, by omega⟩ = false
    · simp only [hvi, hvi1, Bool.false_and, ↓reduceIte]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi1
      simp only [hvt, hvi, Bool.and_false, Bool.true_eq_false, ↓reduceIte, hs_true, a.val_zero,
        add_zero]
      have hmr : mergeAt (i - 1) (by omega) true v = removeAt (i - 1) v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_opp_right (i - 1) (by omega) true v
          (by simpa [hi_eq] using hvi)
      rw [hmr]
    · have hvt : v ⟨i, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      simp only [hvt, hvi1, hs_r_at, Bool.false_and, Bool.true_eq_false, ↓reduceIte, hs_true_r,
        a.val_zero]
      have hml : mergeAt (i - 1) (by omega) true v = removeAt i v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_opp_left (i - 1) (by omega) true v hvi1
      rw [hml, add_zero]
    · have hvt : v ⟨i, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi
      have hvt1 : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hvi1
      simp only [hvt, hvt1, hs_r_at, Bool.and_self, Bool.true_eq_false, ↓reduceIte,
        hs_true_r, a.val_zero, hr_true, add_zero]
  conn_comp_gt' {n i j} hj1 hji hin α {a b} _ _ := by
    ext v
    dsimp [NormCube.conn, NormCube.comp]
    have hm := mergeAt_apply_lt (i := i - 1) (j := j - 1) (by omega) (by omega) α v
    have hs : mergeAt (i - 1) (by omega) α (singleBool (⟨j - 1, by omega⟩ : Fin (n + 2)) true) =
        singleBool ⟨j - 1, by omega⟩ true := by
      ext k; have hk := k.isLt; simp only [mergeAt, singleBool]
      by_cases h1 : k.1 < i - 1
      · have heq : (⟨k.1, by omega⟩ : Fin (n + 2)) = ⟨j - 1, by omega⟩ ↔
            k = ⟨j - 1, by omega⟩ := by
          simp only [Fin.ext_iff]
        simp only [h1, heq, ↓reduceDIte]
      · by_cases h2 : k.1 = i - 1
        · have hne : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne1 : (⟨i - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : (⟨i - 1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp only [h2, hne, hne1, hne2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]; cases α <;> rfl
        · have hne1 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp only [h1, h2, hne1, hne2, ↓reduceDIte, ↓reduceIte]
    rw [hm, hs]
  conn_zigzag_self' {n i} hi1 hin a _ := by
    ext v
    dsimp [NormCube.comp, NormCube.conn, NormCube.degen]
    have hi_eq : i - 1 + 1 = i := by omega
    by_cases hv : v ⟨i - 1, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
      have hmr : mergeAt (i - 1) (by omega) true v = removeAt i v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_opp_left (i - 1) (by omega) true v hv
      rw [hmr]
    · have hvt : v ⟨i - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      simp only [hvt, Bool.true_eq_false, ↓reduceIte, mergeAt_singleBool_true_left, a.val_zero,
        add_zero]
      have hml : mergeAt (i - 1) (by omega) false v = removeAt i v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_opp_left (i - 1) (by omega) false v hvt
      rw [hml]
  conn_zigzag_succ' {n i} hi1 hin a _ := by
    ext v
    dsimp [NormCube.comp, NormCube.conn, NormCube.degen]
    have hi_eq : i - 1 + 1 = i := by omega
    by_cases hv : v ⟨i, by omega⟩ = false
    · simp only [hv, ↓reduceIte]
      have hmr : mergeAt (i - 1) (by omega) true v = removeAt (i - 1) v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_opp_right (i - 1) (by omega) true v
          (by simpa [hi_eq] using hv)
      rw [hmr]
    · have hvt : v ⟨i, by omega⟩ = true := Bool.eq_true_of_not_eq_false hv
      have hs : mergeAt (i - 1) (by omega) true
          (singleBool (⟨i, by omega⟩ : Fin (n + 2)) true) = (fun _ ↦ false) := by
        simpa [hi_eq] using mergeAt_singleBool_true_right (i - 1) (by omega)
      simp only [hvt, Bool.true_eq_false, ↓reduceIte, hs, a.val_zero, add_zero]
      have hmr : mergeAt (i - 1) (by omega) false v = removeAt (i - 1) v := by
        simpa [hi_eq] using mergeAt_eq_removeAt_opp_right (i - 1) (by omega) false v
          (by simpa [hi_eq] using hvt)
      rw [hmr]
  conn_degen_lt' {n i j} hi1 hij hjn α a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext v
    dsimp [NormCube.conn, NormCube.degen]
    exact congrArg a.val (mergeAt_removeAt_lt (i - 1) j' (by omega) (by omega) (by omega) α v)
  conn_degen_eq' {n i} hi1 hin α a := by
    ext v
    dsimp [NormCube.conn, NormCube.degen]
    rw [mergeAt_removeAt_eq]
  conn_degen_gt' {n i j} hj1 hji hin α a := by
    ext v
    dsimp [NormCube.conn, NormCube.degen]
    rw [mergeAt_removeAt_gt (i - 1) (j - 1) (by omega) (by omega) α v]
  conn_conn_lt' {n i j} hi1 hij hjn α β a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext v
    dsimp [NormCube.conn]
    exact congrArg a.val (mergeAt_mergeAt_lt (i - 1) j' (by omega) (by omega) (by omega) α β v)
  conn_conn_eq' {n i} hi1 hin α a := by
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    ext v
    dsimp [NormCube.conn]
    exact congrArg a.val (mergeAt_mergeAt_eq i' (by omega) α v)
  isOmegaP := by
    have inv_all : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : NormCube A (n + 1)),
        ∃ b : NormCube A (n + 1),
          ∃ (hab : NormCube.face A i hi1 hin true a = NormCube.face A i hi1 hin false b)
            (hba : NormCube.face A i hi1 hin true b = NormCube.face A i hi1 hin false a),
            NormCube.comp A i hi1 hin a b =
              NormCube.degen A i hi1 hin (NormCube.face A i hi1 hin false a) ∧
            NormCube.comp A i hi1 hin b a =
              NormCube.degen A i hi1 hin (NormCube.face A i hi1 hin true a) := by
      intro n i hi1 hin a
      let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
      let b := NormCube.inv A i hi1 hin a
      have hab : NormCube.face A i hi1 hin true a = NormCube.face A i hi1 hin false b := by
        ext w
        dsimp [NormCube.face, NormCube.inv, b]
        have hfl : flipAt i0 (insertAt (i - 1) (by omega) false w) =
            insertAt (i - 1) (by omega) true w := by
          rw [← removeAt_insertAt_flip i0 true (insertAt (i - 1) (by omega) false w)
            (insertAt_apply_eq (i - 1) (by omega) false w)]
          rw [insertAt_removeAt_eq]
        have hfl0 : flipAt i0 (singleBool i0 false) = singleBool i0 true := by
          rw [singleBool_false]; ext k; simp [flipAt, singleBool_apply]
        rw [hfl, hfl0, sub_sub_sub_cancel_right]
      have hba : NormCube.face A i hi1 hin true b = NormCube.face A i hi1 hin false a := by
        ext w
        dsimp [NormCube.face, NormCube.inv, b]
        have hfl : flipAt i0 (insertAt (i - 1) (by omega) true w) =
            insertAt (i - 1) (by omega) false w := by
          rw [← removeAt_insertAt_flip i0 false (insertAt (i - 1) (by omega) true w)
            (insertAt_apply_eq (i - 1) (by omega) true w)]
          rw [insertAt_removeAt_eq]
        have hfl0 : flipAt i0 (singleBool i0 true) = (fun _ ↦ false) := by
          ext k; simp [flipAt, singleBool_apply]
        rw [hfl, hfl0, a.val_zero, zero_sub, sub_neg_eq_add, singleBool_false, a.val_zero,
          sub_zero, sub_add_cancel]
      refine ⟨b, hab, hba, ?_, ?_⟩
      · ext v
        dsimp [NormCube.comp, NormCube.inv, NormCube.degen, NormCube.face, b]
        rw [singleBool_false, a.val_zero, sub_zero]
        split_ifs with hv
        · rw [removeAt_insertAt_of_eq i0 false v hv]
        · have hvt : v i0 = true := Bool.eq_true_of_not_eq_false hv
          rw [removeAt_insertAt_flip i0 false v hvt]
          abel
      · ext v
        dsimp [NormCube.comp, NormCube.inv, NormCube.degen, NormCube.face, b]
        split_ifs with hv
        · rw [removeAt_insertAt_flip i0 true v (by exact hv)]
        · have hvt : v i0 = true := Bool.eq_true_of_not_eq_false hv
          have hfl0 : flipAt i0 (singleBool i0 true) = (fun _ ↦ false) := by
            ext k; simp [flipAt, singleBool_apply]
          rw [removeAt_insertAt_of_eq i0 true v hvt, hfl0, a.val_zero, zero_sub]
          abel
    exact ⟨fun _ a ↦ inv_all (n := 0) (i := 1) (le_refl 1) (le_refl 1) a,
      fun n _ i hi1 hin a _ ↦ inv_all (n := n + 1) (i := i) hi1 hin a⟩

/-- Every $(n + 1)$-cell `a` of `abelianCubicalNerve A` has explicit $R_{n+1, i}$-inverse
`NormCube.inv A i hi1 hin a`. -/
lemma abelianCubicalNerve_isRiInvPair (A : Type u) [AddCommGroup A] {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (a : NormCube A (n + 1)) :
    (abelianCubicalNerve A).toClassCubOmegaConnCatBase.IsRiInvPair hi1 hin a
      (NormCube.inv A i hi1 hin a) := by
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  let b := NormCube.inv A i hi1 hin a
  have hab : (abelianCubicalNerve A).face i hi1 hin true a =
      (abelianCubicalNerve A).face i hi1 hin false b := by
    apply NormCube.ext; ext w
    dsimp [abelianCubicalNerve, NormCube.face, NormCube.inv, b]
    have hfl : flipAt i0 (insertAt (i - 1) (by omega) false w) =
        insertAt (i - 1) (by omega) true w := by
      rw [← removeAt_insertAt_flip i0 true (insertAt (i - 1) (by omega) false w)
        (insertAt_apply_eq (i - 1) (by omega) false w), insertAt_removeAt_eq]
    have hfl0 : flipAt i0 (singleBool i0 false) = singleBool i0 true := by
      rw [singleBool_false]; ext k; simp [flipAt, singleBool_apply]
    rw [hfl, hfl0, sub_sub_sub_cancel_right]
  have hba : (abelianCubicalNerve A).face i hi1 hin true b =
      (abelianCubicalNerve A).face i hi1 hin false a := by
    apply NormCube.ext; ext w
    dsimp [abelianCubicalNerve, NormCube.face, NormCube.inv, b]
    have hfl : flipAt i0 (insertAt (i - 1) (by omega) true w) =
        insertAt (i - 1) (by omega) false w := by
      rw [← removeAt_insertAt_flip i0 false (insertAt (i - 1) (by omega) true w)
        (insertAt_apply_eq (i - 1) (by omega) true w), insertAt_removeAt_eq]
    have hfl0 : flipAt i0 (singleBool i0 true) = (fun _ ↦ false) := by
      ext k; simp [flipAt, singleBool_apply]
    rw [hfl, hfl0, a.val_zero, zero_sub, sub_neg_eq_add, singleBool_false, a.val_zero,
      sub_zero, sub_add_cancel]
  refine ⟨hab, hba, ?_, ?_⟩
  · apply NormCube.ext; ext v
    dsimp [abelianCubicalNerve, NormCube.comp, NormCube.inv, NormCube.degen, NormCube.face, b]
    rw [singleBool_false, a.val_zero, sub_zero]
    split_ifs with hv
    · rw [removeAt_insertAt_of_eq i0 false v hv]
    · have hvt : v i0 = true := Bool.eq_true_of_not_eq_false hv
      rw [removeAt_insertAt_flip i0 false v hvt]; abel
  · apply NormCube.ext; ext v
    dsimp [abelianCubicalNerve, NormCube.comp, NormCube.inv, NormCube.degen, NormCube.face, b]
    split_ifs with hv
    · rw [removeAt_insertAt_flip i0 true v hv]
    · have hvt : v i0 = true := Bool.eq_true_of_not_eq_false hv
      have hfl0 : flipAt i0 (singleBool i0 true) = (fun _ ↦ false) := by
        ext k; simp [flipAt, singleBool_apply]
      rw [removeAt_insertAt_of_eq i0 true v hvt, hfl0, a.val_zero, zero_sub]; abel

/-- Non-vacuity witness: `abelianCubicalNerve ℤ` is a nontrivial classical cubical
$(\omega, 0)$-category with distinct $1$-cells whose composite differs from both factors. -/
theorem exists_nontrivial_classCubOmegaInvCat :
    ∃ (C : ClassCubOmegaInvCat.{0} 0) (a b : C.Cell 1)
      (h : C.face 1 (le_refl _) (le_refl _) true a = C.face 1 (le_refl _) (le_refl _) false b),
      a ≠ b ∧ C.comp 1 (le_refl _) (le_refl _) a b h ≠ a ∧
      C.comp 1 (le_refl _) (le_refl _) a b h ≠ b := by
  let C := abelianCubicalNerve ℤ
  let a : NormCube ℤ 1 := ⟨fun v ↦ if v 0 then 1 else 0, by simp⟩
  let b : NormCube ℤ 1 := ⟨fun v ↦ if v 0 then 2 else 0, by simp⟩
  have h : C.face 1 (le_refl _) (le_refl _) true a =
      C.face 1 (le_refl _) (le_refl _) false b := by
    apply NormCube.ext
    ext v
    dsimp [C, abelianCubicalNerve, NormCube.face, a, b, insertAt, singleBool]
  refine ⟨C, a, b, h, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrArg NormCube.val heq) (fun _ ↦ true)
    simp [a, b] at h0
  · intro heq
    have h0 := congrFun (congrArg NormCube.val heq) (fun _ ↦ true)
    dsimp [C, abelianCubicalNerve, NormCube.comp, a, b, singleBool] at h0
    norm_num at h0
  · intro heq
    have h0 := congrFun (congrArg NormCube.val heq) (fun _ ↦ true)
    dsimp [C, abelianCubicalNerve, NormCube.comp, a, b, singleBool] at h0
    norm_num at h0

end Papers.arxiv_2401_10553
