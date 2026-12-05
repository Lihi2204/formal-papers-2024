module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ENat.Lattice
public import Papers.lipics_stacs_2024_39.Defs

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ESetInc Reductions for Approximate Rank and Quantum Communication (Lemmas 18 and 28)

This module proves the reduction properties of `esetInc` for `approxRank` (Lemma 28) and
entangled quantum communication complexity `Q*` (Lemma 18):

* **Lemma 28** (`lemma28_approxRank_esetInc_pad`, `lemma28_approxRank_esetInc_flip_right`,
  `lemma28_approxRank_esetInc_flip_left`, `lemma28_approxRank_esetInc_mul`):
  monotonicity under padding, invariance under bit complementation, and monotonicity under
  `k`-fold coordinate repetition for `approxRank`.
* **Lemma 18** (`lemma18_QStar_esetInc_pad`, `lemma18_QStar_esetInc_flip_right`,
  `lemma18_QStar_esetInc_flip_left`, `lemma18_QStar_esetInc_mul`):
  the same reductions for `Q*` (`entangledComplexity`).
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Finset

private theorem approxRank_comap_le {X Y X' Y' : Type*} [Fintype Y] [Fintype Y']
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Bool) (α : X' → X) (β : Y' → Y) :
    approxRank ε (fun x' y' ↦ f (α x') (β y')) ≤ approxRank ε f := by
  obtain ⟨A, hA, hr⟩ := exists_approxMatrix_rank_eq hε f
  have hA' : ApproxMatrix (fun x' y' ↦ f (α x') (β y')) ε (A.submatrix α β) :=
    ⟨fun x' y' v hv ↦ hA.1 (α x') (β y') v hv, fun x' y' ↦ hA.2 (α x') (β y')⟩
  exact (approxRank_le_rank hA').trans ((Matrix.rank_submatrix_le A α β).trans_eq hr)

private theorem approxRank_flip_le {X Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Bool) :
    approxRank ε (fun x y ↦ (f x y).map Bool.not) ≤ approxRank ε f := by
  classical
  obtain ⟨A, hA, hr⟩ := exists_approxMatrix_rank_eq hε f
  have hA' : ApproxMatrix (fun x y ↦ (f x y).map Bool.not) ε (-A) := by
    refine ⟨fun x y v hv ↦ ?_, fun x y ↦ ?_⟩
    · cases hxy : f x y with
      | none => simp [hxy] at hv
      | some w =>
        simp only [hxy, Option.map_some, Option.some.injEq] at hv
        subst hv
        have h1 := hA.1 x y w hxy
        have hsign : optSignVal (some !w) = -optSignVal (some w) := by cases w <;> simp
        rw [Matrix.neg_apply, hsign,
          show -A x y - -optSignVal (some w) = -(A x y - optSignVal (some w)) by ring, abs_neg]
        exact h1
    · simpa [abs_neg] using hA.2 x y
  have hneg_eq : (-A : Matrix X Y ℝ) = A * Matrix.diagonal fun _ : Y ↦ (-1 : ℝ) := by
    ext x y; simp [Matrix.mul_diagonal]
  have hrank : (-A).rank ≤ A.rank := by
    rw [hneg_eq]; exact Matrix.rank_mul_le_left A _
  exact (approxRank_le_rank hA').trans (hrank.trans_eq hr)

private theorem approxRank_flip_eq {X Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Bool) :
    approxRank ε (fun x y ↦ (f x y).map Bool.not) = approxRank ε f := by
  refine le_antisymm (approxRank_flip_le hε f) ?_
  have h : (fun x y ↦ ((f x y).map Bool.not).map Bool.not) = f := by
    funext x y; cases f x y <;> simp
  have hle := approxRank_flip_le hε (fun x y ↦ (f x y).map Bool.not)
  rwa [h] at hle

private theorem bitNot_weight {n : ℕ} (x : BitString n) : weight (bitNot x) = n - weight x := by
  classical
  have h : (univ.filter fun i : Fin n ↦ bitNot x i = true) =
      (univ.filter fun i : Fin n ↦ x i = true)ᶜ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_compl, bitNot_apply, Bool.not_eq_true']
    cases x i <;> simp
  change (univ.filter fun i : Fin n ↦ bitNot x i = true).card =
    n - (univ.filter fun i : Fin n ↦ x i = true).card
  rw [h, card_compl, Fintype.card_fin]

private theorem bitAnd_bitNot_right_weight {n : ℕ} (x y : BitString n) :
    weight (bitAnd x (bitNot y)) = weight x - weight (bitAnd x y) := by
  classical
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ bitAnd x y i = true)
      (univ.filter fun i : Fin n ↦ bitAnd x (bitNot y) i = true) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    simp only [bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    exact Bool.false_ne_true (h2.2.symm.trans h1.2)
  have hunion : (univ.filter fun i : Fin n ↦ bitAnd x y i = true) ∪
      (univ.filter fun i : Fin n ↦ bitAnd x (bitNot y) i = true) =
      univ.filter fun i : Fin n ↦ x i = true := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, bitAnd_apply, bitNot_apply,
      Bool.and_eq_true, Bool.not_eq_true']
    cases x i <;> cases y i <;> simp
  have hu := card_union_of_disjoint hdisj
  rw [hunion] at hu
  change weight x = weight (bitAnd x y) + weight (bitAnd x (bitNot y)) at hu
  omega

private theorem bitNot_bitNot {n : ℕ} (x : BitString n) : bitNot (bitNot x) = x := by
  ext i; simp only [bitNot_apply, Bool.not_not]

private def padLeft (n l l₃ l₁ : ℕ) (x : BitString n) : BitString (n + l) :=
  fun i ↦ if h : i.val < n then x ⟨i.val, h⟩ else decide (i.val < n + l₃ + l₁)

private def padRight (n l l₃ l₁ l₂ : ℕ) (y : BitString n) : BitString (n + l) :=
  fun i ↦ if h : i.val < n then y ⟨i.val, h⟩ else
    decide (i.val < n + l₃ ∨ (n + l₃ + l₁ ≤ i.val ∧ i.val < n + l₃ + l₁ + l₂))

private theorem weight_padLeft {n l l₃ l₁ : ℕ} (hl : l₃ + l₁ ≤ l) (x : BitString n) :
    weight (padLeft n l l₃ l₁ x) = weight x + l₃ + l₁ := by
  classical
  have hdisj : Disjoint
      (univ.filter fun i : Fin (n + l) ↦ i.val < n ∧ padLeft n l l₃ l₁ x i = true)
      (univ.filter fun i : Fin (n + l) ↦ n ≤ i.val ∧ padLeft n l l₃ l₁ x i = true) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  have hunion : (univ.filter fun i : Fin (n + l) ↦ padLeft n l l₃ l₁ x i = true) =
      (univ.filter fun i : Fin (n + l) ↦ i.val < n ∧ padLeft n l l₃ l₁ x i = true) ∪
      (univ.filter fun i : Fin (n + l) ↦ n ≤ i.val ∧ padLeft n l l₃ l₁ x i = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases h : i.val < n <;> simp [h, not_lt.mp]
  change #(univ.filter fun i : Fin (n + l) ↦ padLeft n l l₃ l₁ x i = true) = weight x + l₃ + l₁
  rw [hunion, card_union_of_disjoint hdisj]
  have h1 : #(univ.filter fun i : Fin (n + l) ↦ i.val < n ∧ padLeft n l l₃ l₁ x i = true) =
      weight x := by
    refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      have hmi := (mem_filter.mp hi).2
      simp only [mem_filter, mem_univ, true_and]
      simpa [padLeft, hmi.1] using hmi.2
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt, ?_⟩, rfl⟩
      simp [padLeft, j.isLt, hj]
  have h2 : #(univ.filter fun i : Fin (n + l) ↦ n ≤ i.val ∧ padLeft n l l₃ l₁ x i = true) =
      l₃ + l₁ := by
    trans #(Finset.range (l₃ + l₁))
    · refine card_bij (fun i _ ↦ i.val - n) ?_ ?_ ?_
      · intro i hi
        have hmi := (mem_filter.mp hi).2
        have hlt : ¬ i.val < n := by omega
        have hp : (if h : i.val < n then x ⟨i.val, h⟩ else decide (i.val < n + l₃ + l₁)) =
            true := hmi.2
        simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hp
        exact mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1' := (mem_filter.mp hi₁).2.1
        have h2' := (mem_filter.mp hi₂).2.1
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := mem_range.mp hk
        refine ⟨⟨n + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, by simp⟩
        simp [padLeft, show ¬ n + k < n by omega, show n + k < n + l₃ + l₁ by omega]
    · exact card_range _
  rw [h1, h2]; omega

private theorem weight_padRight {n l l₃ l₁ l₂ : ℕ} (hl : l₁ + l₂ + l₃ ≤ l) (y : BitString n) :
    weight (padRight n l l₃ l₁ l₂ y) = weight y + l₃ + l₂ := by
  classical
  have hdisj : Disjoint
      (univ.filter fun i : Fin (n + l) ↦ i.val < n ∧ padRight n l l₃ l₁ l₂ y i = true)
      (univ.filter fun i : Fin (n + l) ↦ n ≤ i.val ∧ padRight n l l₃ l₁ l₂ y i = true) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  have hunion : (univ.filter fun i : Fin (n + l) ↦ padRight n l l₃ l₁ l₂ y i = true) =
      (univ.filter fun i : Fin (n + l) ↦ i.val < n ∧ padRight n l l₃ l₁ l₂ y i = true) ∪
      (univ.filter fun i : Fin (n + l) ↦ n ≤ i.val ∧ padRight n l l₃ l₁ l₂ y i = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases h : i.val < n <;> simp [h, not_lt.mp]
  change #(univ.filter fun i : Fin (n + l) ↦ padRight n l l₃ l₁ l₂ y i = true) =
    weight y + l₃ + l₂
  rw [hunion, card_union_of_disjoint hdisj]
  have h1 : #(univ.filter fun i : Fin (n + l) ↦ i.val < n ∧ padRight n l l₃ l₁ l₂ y i = true) =
      weight y := by
    refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      have hmi := (mem_filter.mp hi).2
      simp only [mem_filter, mem_univ, true_and]
      simpa [padRight, hmi.1] using hmi.2
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt, ?_⟩, rfl⟩
      simp [padRight, j.isLt, hj]
  have h2 : #(univ.filter fun i : Fin (n + l) ↦ n ≤ i.val ∧ padRight n l l₃ l₁ l₂ y i = true) =
      l₃ + l₂ := by
    trans #((Finset.range l₃).disjSum (Finset.range l₂))
    · refine card_bij (fun i _ ↦
          if i.val < n + l₃ then Sum.inl (i.val - n) else Sum.inr (i.val - (n + l₃ + l₁))) ?_ ?_ ?_
      · intro i hi
        have hmi := (mem_filter.mp hi).2
        have hlt : ¬ i.val < n := by omega
        have hp : padRight n l l₃ l₁ l₂ y i = true := hmi.2
        simp only [padRight, hlt, ↓reduceDIte, decide_eq_true_eq] at hp
        rcases hp with h3 | h2'
        · simp only [h3, ↓reduceIte, mem_disjSum, mem_range]
          exact Or.inl ⟨i.val - n, by omega, rfl⟩
        · have hn3 : ¬ i.val < n + l₃ := by omega
          simp only [hn3, ↓reduceIte, mem_disjSum, mem_range]
          exact Or.inr ⟨i.val - (n + l₃ + l₁), by omega, rfl⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have hmi1 := (mem_filter.mp hi₁).2
        have hmi2 := (mem_filter.mp hi₂).2
        have hp1 : padRight n l l₃ l₁ l₂ y i₁ = true := hmi1.2
        have hp2 : padRight n l l₃ l₁ l₂ y i₂ = true := hmi2.2
        have hlt1 : ¬ i₁.val < n := by omega
        have hlt2 : ¬ i₂.val < n := by omega
        simp only [padRight, hlt1, hlt2, ↓reduceDIte, decide_eq_true_eq] at hp1 hp2
        by_cases ha : i₁.val < n + l₃ <;> by_cases hb : i₂.val < n + l₃
        · simp only [ha, hb, ↓reduceIte, Sum.inl.injEq] at heq
          exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceIte] at heq
          exact absurd heq (by simp)
        · simp only [ha, hb, ↓reduceIte] at heq
          exact absurd heq (by simp)
        · simp only [ha, hb, ↓reduceIte, Sum.inr.injEq] at heq
          rcases hp1 with h3 | h2'
          · exact absurd h3 ha
          · rcases hp2 with h3' | h2''
            · exact absurd h3' hb
            · exact Fin.ext (by omega)
      · intro s hs
        rcases mem_disjSum.mp hs with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · have hk' := mem_range.mp hk
          refine ⟨⟨n + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
          · simp [padRight, show ¬ n + k < n by omega, show n + k < n + l₃ by omega]
          · simp [show n + k < n + l₃ by omega]
        · have hk' := mem_range.mp hk
          refine ⟨⟨n + l₃ + l₁ + k, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
          · simp [padRight, show ¬ n + l₃ + l₁ + k < n by omega]; omega
          · have hnl : ¬ n + l₃ + l₁ + k < n + l₃ := by omega
            simp only [hnl, ↓reduceIte]
            congr 1; omega
    · simp [Finset.card_disjSum, card_range]
  rw [h1, h2]; omega

private theorem weight_bitAnd_pad {n l l₃ l₁ l₂ : ℕ} (hl : l₁ + l₂ + l₃ ≤ l)
    (x y : BitString n) :
    weight (bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y)) = weight (bitAnd x y) + l₃ := by
  classical
  have hdisj : Disjoint
      (univ.filter fun i : Fin (n + l) ↦
        i.val < n ∧ bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true)
      (univ.filter fun i : Fin (n + l) ↦
        n ≤ i.val ∧ bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  have hunion :
      (univ.filter fun i : Fin (n + l) ↦
        bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) =
      (univ.filter fun i : Fin (n + l) ↦
        i.val < n ∧ bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) ∪
      (univ.filter fun i : Fin (n + l) ↦
        n ≤ i.val ∧ bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases h : i.val < n <;> simp [h, not_lt.mp]
  change #(univ.filter fun i : Fin (n + l) ↦
      bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) =
    weight (bitAnd x y) + l₃
  rw [hunion, card_union_of_disjoint hdisj]
  have h1 : #(univ.filter fun i : Fin (n + l) ↦
      i.val < n ∧ bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) =
      weight (bitAnd x y) := by
    refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      have hmi := (mem_filter.mp hi).2
      simp only [mem_filter, mem_univ, true_and]
      simpa [bitAnd_apply, padLeft, padRight, hmi.1] using hmi.2
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hj
      refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt, ?_⟩, rfl⟩
      simp [bitAnd_apply, padLeft, padRight, j.isLt, hj]
  have h2 : #(univ.filter fun i : Fin (n + l) ↦
      n ≤ i.val ∧ bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true) = l₃ := by
    trans #(Finset.range l₃)
    · refine card_bij (fun i _ ↦ i.val - n) ?_ ?_ ?_
      · intro i hi
        have hmi := (mem_filter.mp hi).2
        have hlt : ¬ i.val < n := by omega
        have hp : bitAnd (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) i = true := hmi.2
        simp only [bitAnd_apply, padLeft, padRight, hlt, ↓reduceDIte, Bool.and_eq_true,
          decide_eq_true_eq] at hp
        exact mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1' := (mem_filter.mp hi₁).2.1
        have h2' := (mem_filter.mp hi₂).2.1
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := mem_range.mp hk
        refine ⟨⟨n + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩, by simp⟩
        simp [bitAnd_apply, padLeft, padRight, show ¬ n + k < n by omega]
        omega
    · exact card_range _
  rw [h1, h2]

private theorem esetInc_pad {n l l₁ l₂ l₃ a b : ℕ} {c g : ℝ} (hl : l₁ + l₂ + l₃ ≤ l)
    (x y : BitString n) :
    esetInc (n + l) (a + l₁ + l₃) (b + l₂ + l₃) (c + l₃) g
        (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) =
      esetInc n a b c g x y := by
  have hwx := weight_padLeft (n := n) (l := l) (by omega : l₃ + l₁ ≤ l) x
  have hwy := weight_padRight (n := n) (l := l) hl y
  have hwand := weight_bitAnd_pad (n := n) (l := l) hl x y
  simp only [esetInc_apply, hwx, hwy, hwand]
  have h1 : (weight x + l₃ + l₁ = a + l₁ + l₃ ∧ weight y + l₃ + l₂ = b + l₂ + l₃) ↔
      (weight x = a ∧ weight y = b) := by omega
  have h2 : ((weight (bitAnd x y) + l₃ : ℕ) : ℝ) = (c + l₃) - g ↔
      (weight (bitAnd x y) : ℝ) = c - g := by
    push_cast; constructor <;> intro h <;> linarith
  have h3 : ((weight (bitAnd x y) + l₃ : ℕ) : ℝ) = (c + l₃) + g ↔
      (weight (bitAnd x y) : ℝ) = c + g := by
    push_cast; constructor <;> intro h <;> linarith
  simp only [h1, h2, h3]

private theorem esetInc_bitNot_right {n a b : ℕ} {c g : ℝ} (hb : b ≤ n) (hg : g ≠ 0)
    (x y : BitString n) :
    esetInc n a (n - b) ((a : ℝ) - c) g x (bitNot y) =
      (esetInc n a b c g x y).map Bool.not := by
  have hwy : weight (bitNot y) = n - weight y := bitNot_weight y
  have hw_le : weight y ≤ n := weight_le_length y
  have hwy_eq : (weight x = a ∧ weight (bitNot y) = n - b) ↔ (weight x = a ∧ weight y = b) := by
    rw [hwy]; omega
  have hwand : weight (bitAnd x (bitNot y)) = weight x - weight (bitAnd x y) :=
    bitAnd_bitNot_right_weight x y
  have hand_le : weight (bitAnd x y) ≤ weight x := by
    classical
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
    exact hi.1
  rw [esetInc_apply, esetInc_apply]
  by_cases hcond : weight x = a ∧ weight y = b
  · have hcond' : weight x = a ∧ weight (bitNot y) = n - b := hwy_eq.mpr hcond
    simp only [hcond', hcond]
    have hcast : (weight (bitAnd x (bitNot y)) : ℝ) = (a : ℝ) - (weight (bitAnd x y) : ℝ) := by
      rw [hwand, Nat.cast_sub hand_le, hcond.1]
    have h1 : (weight (bitAnd x (bitNot y)) : ℝ) = ((a : ℝ) - c) - g ↔
        (weight (bitAnd x y) : ℝ) = c + g := by
      rw [hcast]; constructor <;> intro h <;> linarith
    have h2 : (weight (bitAnd x (bitNot y)) : ℝ) = ((a : ℝ) - c) + g ↔
        (weight (bitAnd x y) : ℝ) = c - g := by
      rw [hcast]; constructor <;> intro h <;> linarith
    have hg1 : c - g ≠ c + g := fun h ↦ hg (by linarith)
    have hg2 : c + g ≠ c - g := fun h ↦ hg (by linarith)
    by_cases he1 : (weight (bitAnd x y) : ℝ) = c - g
    · simp only [h1, h2, he1, hg1, ↓reduceIte]; rfl
    · by_cases he2 : (weight (bitAnd x y) : ℝ) = c + g
      · simp only [h1, he2, hg2, ↓reduceIte]; rfl
      · simp only [h1, h2, he1, he2, ↓reduceIte]; rfl
  · have hcond' : ¬ (weight x = a ∧ weight (bitNot y) = n - b) := fun h ↦ hcond (hwy_eq.mp h)
    simp only [hcond', hcond, ↓reduceIte]; rfl

private theorem esetInc_bitNot_left {n a b : ℕ} {c g : ℝ} (ha : a ≤ n) (hg : g ≠ 0)
    (x y : BitString n) :
    esetInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y =
      (esetInc n a b c g x y).map Bool.not := by
  have hswap (n' a' b' : ℕ) (c' g' : ℝ) (u v : BitString n') :
      esetInc n' a' b' c' g' u v = esetInc n' b' a' c' g' v u := by
    have hcomm : bitAnd u v = bitAnd v u := by
      ext i; simp only [bitAnd_apply, Bool.and_comm]
    simp only [esetInc_apply, hcomm, and_comm]
  rw [hswap, esetInc_bitNot_right ha hg y x, hswap]

private def repBitString (k n : ℕ) (x : BitString n) : BitString (k * n) :=
  fun i ↦ x (finProdFinEquiv.symm i).2

private theorem weight_repBitString (k n : ℕ) (x : BitString n) :
    weight (repBitString k n x) = k * weight x := by
  classical
  change #(univ.filter fun i : Fin (k * n) ↦ x (finProdFinEquiv.symm i).2 = true) =
    k * #(univ.filter fun j : Fin n ↦ x j = true)
  trans #((univ : Finset (Fin k)) ×ˢ (univ.filter fun j : Fin n ↦ x j = true))
  · refine card_bij (fun i _ ↦ finProdFinEquiv.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · intro i₁ _ i₂ _ h; exact finProdFinEquiv.symm.injective h
    · intro p hp
      refine ⟨finProdFinEquiv p, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        finProdFinEquiv.symm_apply_apply p⟩
      simpa using (mem_filter.mp (mem_product.mp hp).2).2
  · rw [card_product, card_univ, Fintype.card_fin]

private theorem bitAnd_repBitString (k n : ℕ) (x y : BitString n) :
    bitAnd (repBitString k n x) (repBitString k n y) = repBitString k n (bitAnd x y) :=
  rfl

private theorem esetInc_rep {k n a b : ℕ} {c g : ℝ} (hk : 1 ≤ k) (x y : BitString n) :
    esetInc (k * n) (k * a) (k * b) ((k : ℝ) * c) ((k : ℝ) * g)
        (repBitString k n x) (repBitString k n y) =
      esetInc n a b c g x y := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hwx := weight_repBitString k n x
  have hwy := weight_repBitString k n y
  have hwand : weight (bitAnd (repBitString k n x) (repBitString k n y)) =
      k * weight (bitAnd x y) := by
    rw [bitAnd_repBitString, weight_repBitString]
  simp only [esetInc_apply, hwx, hwy, hwand]
  have h1 : (k * weight x = k * a ∧ k * weight y = k * b) ↔ (weight x = a ∧ weight y = b) := by
    simp [Nat.mul_right_inj hk_ne]
  have h2 : ((k * weight (bitAnd x y) : ℕ) : ℝ) = (k : ℝ) * c - (k : ℝ) * g ↔
      (weight (bitAnd x y) : ℝ) = c - g := by
    push_cast
    rw [← mul_sub, mul_right_inj' hk_pos.ne']
  have h3 : ((k * weight (bitAnd x y) : ℕ) : ℝ) = (k : ℝ) * c + (k : ℝ) * g ↔
      (weight (bitAnd x y) : ℝ) = c + g := by
    push_cast
    rw [← mul_add, mul_right_inj' hk_pos.ne']
  simp only [h1, h2, h3]

/-- **Lemma 28 (Item 1, `approxRank`)**: padding `esetInc` increases `approxRank` or leaves it
unchanged. -/
theorem lemma28_approxRank_esetInc_pad {n l l₁ l₂ l₃ a b : ℕ} {c g ε : ℝ} (hε : 0 ≤ ε)
    (hl : l₁ + l₂ + l₃ ≤ l) :
    approxRank ε (esetInc n a b c g) ≤
      approxRank ε (esetInc (n + l) (a + l₁ + l₃) (b + l₂ + l₃) (c + l₃) g) := by
  have hfun : esetInc n a b c g = fun x y ↦
      esetInc (n + l) (a + l₁ + l₃) (b + l₂ + l₃) (c + l₃) g
        (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) :=
    funext fun x ↦ funext fun y ↦ (esetInc_pad hl x y).symm
  conv_lhs => rw [hfun]
  exact approxRank_comap_le hε _ _ _

/-- **Lemma 28 (Item 2, Bob complementation, `approxRank`)**: complementing Bob's input bits
preserves `approxRank` of `esetInc` when `b ≤ n` and `g ≠ 0`. -/
theorem lemma28_approxRank_esetInc_flip_right {n a b : ℕ} {c g ε : ℝ} (hε : 0 ≤ ε)
    (hb : b ≤ n) (hg : g ≠ 0) :
    approxRank ε (esetInc n a b c g) =
      approxRank ε (esetInc n a (n - b) ((a : ℝ) - c) g) := by
  have h1 : esetInc n a (n - b) ((a : ℝ) - c) g = fun x y ↦
      (esetInc n a b c g x (bitNot y)).map Bool.not :=
    funext fun x ↦ funext fun y ↦ by
      simpa [bitNot_bitNot] using esetInc_bitNot_right hb hg x (bitNot y)
  have hinv : esetInc n a b c g = fun x y ↦
      (esetInc n a (n - b) ((a : ℝ) - c) g x (bitNot y)).map Bool.not := by
    funext x y
    have he := esetInc_bitNot_right (n := n) (a := a) (b := n - b) (c := (a : ℝ) - c) (g := g)
      (Nat.sub_le n b) hg x (bitNot y)
    rw [bitNot_bitNot, Nat.sub_sub_self hb, show (a : ℝ) - ((a : ℝ) - c) = c by ring] at he
    exact he
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hinv]
    rw [approxRank_flip_eq hε]
    exact approxRank_comap_le hε _ _ _
  · conv_lhs => rw [h1]
    rw [approxRank_flip_eq hε]
    exact approxRank_comap_le hε _ _ _

/-- **Lemma 28 (Item 2, Alice complementation, `approxRank`)**: complementing Alice's input bits
preserves `approxRank` of `esetInc` when `a ≤ n` and `g ≠ 0`. -/
theorem lemma28_approxRank_esetInc_flip_left {n a b : ℕ} {c g ε : ℝ} (hε : 0 ≤ ε)
    (ha : a ≤ n) (hg : g ≠ 0) :
    approxRank ε (esetInc n a b c g) =
      approxRank ε (esetInc n (n - a) b ((b : ℝ) - c) g) := by
  have h1 : esetInc n (n - a) b ((b : ℝ) - c) g = fun x y ↦
      (esetInc n a b c g (bitNot x) y).map Bool.not :=
    funext fun x ↦ funext fun y ↦ by
      simpa [bitNot_bitNot] using esetInc_bitNot_left ha hg (bitNot x) y
  have hinv : esetInc n a b c g = fun x y ↦
      (esetInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y).map Bool.not := by
    funext x y
    have he := esetInc_bitNot_left (n := n) (a := n - a) (b := b) (c := (b : ℝ) - c) (g := g)
      (Nat.sub_le n a) hg (bitNot x) y
    rw [bitNot_bitNot, Nat.sub_sub_self ha, show (b : ℝ) - ((b : ℝ) - c) = c by ring] at he
    exact he
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hinv]
    rw [approxRank_flip_eq hε]
    exact approxRank_comap_le hε _ _ _
  · conv_lhs => rw [h1]
    rw [approxRank_flip_eq hε]
    exact approxRank_comap_le hε _ _ _

/-- **Lemma 28 (Item 3, `approxRank`)**: scaling all parameters of `esetInc` by `k ≥ 1` does not
decrease `approxRank`. -/
theorem lemma28_approxRank_esetInc_mul {n a b k : ℕ} {c g ε : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) :
    approxRank ε (esetInc n a b c g) ≤
      approxRank ε (esetInc (k * n) (k * a) (k * b) ((k : ℝ) * c) ((k : ℝ) * g)) := by
  have hfun : esetInc n a b c g = fun x y ↦
      esetInc (k * n) (k * a) (k * b) ((k : ℝ) * c) ((k : ℝ) * g)
        (repBitString k n x) (repBitString k n y) :=
    funext fun x ↦ funext fun y ↦ (esetInc_rep hk x y).symm
  conv_lhs => rw [hfun]
  exact approxRank_comap_le hε _ _ _

/-- **Lemma 18 (Item 1, `Q*`)**: padding `esetInc` does not decrease `Q*`. -/
theorem lemma18_QStar_esetInc_pad {n l l₁ l₂ l₃ a b : ℕ} {c g : ℝ} (hl : l₁ + l₂ + l₃ ≤ l) :
    PublicCoinQuantum.QStar (esetInc n a b c g) ≤
      PublicCoinQuantum.QStar (esetInc (n + l) (a + l₁ + l₃) (b + l₂ + l₃) (c + l₃) g) := by
  have hfun : esetInc n a b c g = fun x y ↦
      esetInc (n + l) (a + l₁ + l₃) (b + l₂ + l₃) (c + l₃) g
        (padLeft n l l₃ l₁ x) (padRight n l l₃ l₁ l₂ y) :=
    funext fun x ↦ funext fun y ↦ (esetInc_pad hl x y).symm
  simp only [PublicCoinQuantum.QStar_eq_entangledComplexity]
  conv_lhs => rw [hfun]
  exact PublicCoinQuantum.entangledComplexity_comap_le (1 / 3) _ _ _

/-- **Lemma 18 (Item 2, Bob complementation, `Q*`)**: complementing Bob's input bits preserves `Q*`
when `b ≤ n` and `g ≠ 0`. -/
theorem lemma18_QStar_esetInc_flip_right {n a b : ℕ} {c g : ℝ} (hb : b ≤ n) (hg : g ≠ 0) :
    PublicCoinQuantum.QStar (esetInc n a b c g) =
      PublicCoinQuantum.QStar (esetInc n a (n - b) ((a : ℝ) - c) g) := by
  simp only [PublicCoinQuantum.QStar_eq_entangledComplexity]
  have h1 : esetInc n a (n - b) ((a : ℝ) - c) g = fun x y ↦
      (esetInc n a b c g x (bitNot y)).map Bool.not :=
    funext fun x ↦ funext fun y ↦ by
      simpa [bitNot_bitNot] using esetInc_bitNot_right hb hg x (bitNot y)
  have hinv : esetInc n a b c g = fun x y ↦
      (esetInc n a (n - b) ((a : ℝ) - c) g x (bitNot y)).map Bool.not := by
    funext x y
    have he := esetInc_bitNot_right (n := n) (a := a) (b := n - b) (c := (a : ℝ) - c) (g := g)
      (Nat.sub_le n b) hg x (bitNot y)
    rw [bitNot_bitNot, Nat.sub_sub_self hb, show (a : ℝ) - ((a : ℝ) - c) = c by ring] at he
    exact he
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hinv]
    exact (PublicCoinQuantum.entangledComplexity_flip_le (1 / 3) _).trans
      (PublicCoinQuantum.entangledComplexity_comap_le (1 / 3) _ _ _)
  · conv_lhs => rw [h1]
    exact (PublicCoinQuantum.entangledComplexity_flip_le (1 / 3) _).trans
      (PublicCoinQuantum.entangledComplexity_comap_le (1 / 3) _ _ _)

/-- **Lemma 18 (Item 2, Alice complementation, `Q*`)**: complementing Alice's input bits preserves
`Q*` when `a ≤ n` and `g ≠ 0`. -/
theorem lemma18_QStar_esetInc_flip_left {n a b : ℕ} {c g : ℝ} (ha : a ≤ n) (hg : g ≠ 0) :
    PublicCoinQuantum.QStar (esetInc n a b c g) =
      PublicCoinQuantum.QStar (esetInc n (n - a) b ((b : ℝ) - c) g) := by
  simp only [PublicCoinQuantum.QStar_eq_entangledComplexity]
  have h1 : esetInc n (n - a) b ((b : ℝ) - c) g = fun x y ↦
      (esetInc n a b c g (bitNot x) y).map Bool.not :=
    funext fun x ↦ funext fun y ↦ by
      simpa [bitNot_bitNot] using esetInc_bitNot_left ha hg (bitNot x) y
  have hinv : esetInc n a b c g = fun x y ↦
      (esetInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y).map Bool.not := by
    funext x y
    have he := esetInc_bitNot_left (n := n) (a := n - a) (b := b) (c := (b : ℝ) - c) (g := g)
      (Nat.sub_le n a) hg (bitNot x) y
    rw [bitNot_bitNot, Nat.sub_sub_self ha, show (b : ℝ) - ((b : ℝ) - c) = c by ring] at he
    exact he
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hinv]
    exact (PublicCoinQuantum.entangledComplexity_flip_le (1 / 3) _).trans
      (PublicCoinQuantum.entangledComplexity_comap_le (1 / 3) _ _ _)
  · conv_lhs => rw [h1]
    exact (PublicCoinQuantum.entangledComplexity_flip_le (1 / 3) _).trans
      (PublicCoinQuantum.entangledComplexity_comap_le (1 / 3) _ _ _)

/-- **Lemma 18 (Item 3, `Q*`)**: scaling all parameters of `esetInc` by `k ≥ 1` does not
decrease `Q*`. -/
theorem lemma18_QStar_esetInc_mul {n a b k : ℕ} {c g : ℝ} (hk : 1 ≤ k) :
    PublicCoinQuantum.QStar (esetInc n a b c g) ≤
      PublicCoinQuantum.QStar
        (esetInc (k * n) (k * a) (k * b) ((k : ℝ) * c) ((k : ℝ) * g)) := by
  have hfun : esetInc n a b c g = fun x y ↦
      esetInc (k * n) (k * a) (k * b) ((k : ℝ) * c) ((k : ℝ) * g)
        (repBitString k n x) (repBitString k n y) :=
    funext fun x ↦ funext fun y ↦ (esetInc_rep hk x y).symm
  simp only [PublicCoinQuantum.QStar_eq_entangledComplexity]
  conv_lhs => rw [hfun]
  exact PublicCoinQuantum.entangledComplexity_comap_le (1 / 3) _ _ _

end Papers.lipics_stacs_2024_39
