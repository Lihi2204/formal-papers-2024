module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2403_16319.Basic
public import Papers.arxiv_2403_16319.MatrixRankAndBasis.BasisProbability
public import Papers.arxiv_2403_16319.MatrixRankAndBasis.Submatrices

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Rank Bounds and Basis Probabilities

This module exports the basis-probability and nonsingular-submatrix machinery from
`Papers.«arxiv-2403.16319».MatrixRankAndBasis.BasisProbability` and
`Papers.«arxiv-2403.16319».MatrixRankAndBasis.Submatrices` and proves Corollary 2.6 of Noga Alon,
*Erasure codes and Turán hypercube problems* (`arXiv:2403.16319`):

1. **Maximum over ranks `B(d)` (`maxNonsingular`)**: exact evaluations `B(5) = 8` (along with
   `B(5) ≠ 5`), `B(6) = 16`, and `B(7) = 28`.
2. **Asymptotics (`tendsto_maxNonsingular_div_choose`, `maxNonsingular_sub_mul_choose_isLittleO`)**:
   `B(d) / choose(d, ⌊d / 2⌋) → basisProbLim` as `d → ∞`.

## Main declarations

* `Papers.«arxiv-2403.16319».maxNonsingular`
* `Papers.«arxiv-2403.16319».maxNonsingular_def`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_le_maxNonsingular`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_one`
* `Papers.«arxiv-2403.16319».maxNonsingular_two_five`
* `Papers.«arxiv-2403.16319».maxNonsingular_five`
* `Papers.«arxiv-2403.16319».maxNonsingular_five_ne_five`
* `Papers.«arxiv-2403.16319».maxNonsingular_six`
* `Papers.«arxiv-2403.16319».maxNonsingular_seven`
* `Papers.«arxiv-2403.16319».tendsto_maxNonsingular_div_choose`
* `Papers.«arxiv-2403.16319».maxNonsingular_sub_mul_choose_isLittleO`

## Source correspondence

* `main.tex` (`\label{l23}`, `\label{c24}`, `\label{l25}`):
  re-exported from `MatrixRankAndBasis.BasisProbability` and `MatrixRankAndBasis.Submatrices`.
* `main.tex` (`\label{c26}`): `maxNonsingular`,
  `maxNonsingular_two_five`, `maxNonsingular_five`, `maxNonsingular_five_ne_five`,
  `maxNonsingular_six`, `maxNonsingular_seven`, `tendsto_maxNonsingular_div_choose`,
  `maxNonsingular_sub_mul_choose_isLittleO`.

## Formalization notes

* In `arXiv:2403.16319v1` (Corollary 2.6, line 655), the statement prints `B(5) = 5` whereas its
  own proof establishes `B(2, 5) = 8` (and the main theorem uses `L(5) = 8`). This module proves
  both `maxNonsingular_five : maxNonsingular 5 = 8` and
  `maxNonsingular_five_ne_five : maxNonsingular 5 ≠ 5`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset Filter Asymptotics

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod_two_neg (x : ZMod 2) : -x = x := by revert x; decide

/-! ### 4. Maximum over ranks `B(d)` and asymptotics -/

section MaxNonsingular

/-- The maximum number of nonsingular `k × k` submatrices over all `1 ≤ k ≤ d` in a `k × d`
binary matrix: `B(d) = max_{1 ≤ k ≤ d} B(k, d)`. -/
noncomputable def maxNonsingular (d : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 d) (fun k ↦ maxNonsingularSubmatrices k d)

/-- Definitional unfolding of `maxNonsingular`. -/
lemma maxNonsingular_def (d : ℕ) :
    maxNonsingular d = Finset.sup (Finset.Icc 1 d) (fun k ↦ maxNonsingularSubmatrices k d) := rfl

/-- For every `1 ≤ k ≤ d`, `B(k, d) ≤ B(d)`. -/
theorem maxNonsingularSubmatrices_le_maxNonsingular {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    maxNonsingularSubmatrices k d ≤ maxNonsingular d := by
  rw [maxNonsingular_def]
  exact Finset.le_sup (f := fun k ↦ maxNonsingularSubmatrices k d) (Finset.mem_Icc.mpr ⟨hk, hkd⟩)

/-- For every `d`, `B(1, d) = d`. -/
theorem maxNonsingularSubmatrices_one (d : ℕ) : maxNonsingularSubmatrices 1 d = d := by
  refine le_antisymm ((maxNonsingularSubmatrices_le_choose 1 d).trans_eq (by simp)) ?_
  let A : Matrix (Fin 1) (Fin d) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hcount : nonsingularSubmatrixCount A = d := by
    classical
    rw [nonsingularSubmatrixCount_eq_filter]
    have hfilt : ((Finset.univ : Finset (Fin d)).powersetCard 1).filter
        (fun I : Finset (Fin d) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1)) =
        (Finset.univ : Finset (Fin d)).powersetCard 1 := by
      rw [Finset.filter_eq_self]
      intro I hI
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp
        (by rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp hI).2.le)
      have hsum : ∑ x : I, c x • A.col x.1 = c i • A.col i.1 :=
        Fintype.sum_eq_single i (fun j hij ↦ absurd (Subsingleton.elim j i) hij)
      rw [hsum] at hc; simpa [A] using congrFun hc 0
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  calc d = nonsingularSubmatrixCount A := hcount.symm
    _ ≤ maxNonsingularSubmatrices 1 d := nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A

private lemma nonsingularSubmatrixCount_two_eq (d : ℕ)
    (A : Matrix (Fin 2) (Fin d) (ZMod 2)) :
    let n1 := (Finset.univ.filter (fun j : Fin d ↦ A.col j = ![1, 0])).card
    let n2 := (Finset.univ.filter (fun j : Fin d ↦ A.col j = ![0, 1])).card
    let n3 := (Finset.univ.filter (fun j : Fin d ↦ A.col j = ![1, 1])).card
    n1 + n2 + n3 ≤ d ∧ nonsingularSubmatrixCount A = n1 * n2 + n2 * n3 + n1 * n3 := by
  classical
  let C1 := Finset.univ.filter (fun j : Fin d ↦ A.col j = ![1, 0])
  let C2 := Finset.univ.filter (fun j : Fin d ↦ A.col j = ![0, 1])
  let C3 := Finset.univ.filter (fun j : Fin d ↦ A.col j = ![1, 1])
  have h12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    have h0 := congrFun ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2) 0
    revert h0; decide
  have h23 : Disjoint C2 C3 := Finset.disjoint_left.mpr fun j hj2 hj3 ↦ by
    have h0 := congrFun ((Finset.mem_filter.mp hj2).2.symm.trans (Finset.mem_filter.mp hj3).2) 0
    revert h0; decide
  have h13 : Disjoint C1 C3 := Finset.disjoint_left.mpr fun j hj1 hj3 ↦ by
    have h1 := congrFun ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj3).2) 1
    revert h1; decide
  refine ⟨by
    rw [← Finset.card_union_of_disjoint h12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩)]
    simpa using Finset.card_le_univ (C1 ∪ C2 ∪ C3), ?_⟩
  have hli_iff : ∀ i j : Fin d, i ≠ j →
      (LinearIndependent (ZMod 2) (fun x : ({i, j} : Finset (Fin d)) ↦ A.col x.1) ↔
        A.col i ≠ 0 ∧ A.col j ≠ 0 ∧ A.col i ≠ A.col j) := by
    intro i j hij
    constructor
    · exact fun hli ↦ ⟨hli.ne_zero ⟨i, by simp⟩, hli.ne_zero ⟨j, by simp⟩, fun h ↦
        hij (congrArg Subtype.val (hli.injective (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) h))⟩
    · rintro ⟨hi0, hj0, hij_col⟩
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsum : c ⟨i, by simp⟩ • A.col i + c ⟨j, by simp⟩ • A.col j = 0 := by
        have huniv : (Finset.univ : Finset ↥({i, j} : Finset (Fin d))) =
            {⟨i, by simp⟩, ⟨j, by simp⟩} := by
          ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            Subtype.mk.injEq, true_iff] at hx ⊢
          exact hx
        have hsum2 : ∑ x : ({i, j} : Finset (Fin d)), c x • A.col x.1 =
            c ⟨i, by simp⟩ • A.col i + c ⟨j, by simp⟩ • A.col j := by
          rw [huniv, Finset.sum_pair (fun h ↦ hij (congrArg Subtype.val h))]
        exact hsum2.symm.trans hc
      rcases zmod_two_eq_zero_or_one (c ⟨i, by simp⟩) with hci | hci <;>
        rcases zmod_two_eq_zero_or_one (c ⟨j, by simp⟩) with hcj | hcj
      · intro ⟨x, hx⟩; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hci
        · obtain rfl := Finset.mem_singleton.mp hx2; exact hcj
      · exfalso; rw [hci, hcj, zero_smul, one_smul, zero_add] at hsum; exact hj0 hsum
      · exfalso; rw [hci, hcj, one_smul, zero_smul, add_zero] at hsum; exact hi0 hsum
      · exfalso; rw [hci, hcj, one_smul, one_smul] at hsum
        exact hij_col ((eq_neg_of_add_eq_zero_left hsum).trans (funext fun r ↦ zmod_two_neg _))
  have hcol_cases : ∀ v : Fin 2 → ZMod 2, v = 0 ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
    intro v
    rcases zmod_two_eq_zero_or_one (v 0) with hv0 | hv0 <;>
      rcases zmod_two_eq_zero_or_one (v 1) with hv1 | hv1
    · left; ext r; fin_cases r <;> simp [hv0, hv1]
    · right; right; left; ext r; fin_cases r <;> simp [hv0, hv1]
    · right; left; ext r; fin_cases r <;> simp [hv0, hv1]
    · right; right; right; ext r; fin_cases r <;> simp [hv0, hv1]
  let S : Finset (Fin d × Fin d) := C1 ×ˢ C2 ∪ C2 ×ˢ C3 ∪ C1 ×ˢ C3
  have hd12 : Disjoint (C1 ×ˢ C2) (C2 ×ˢ C3) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Finset.disjoint_left.mp h12 (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  have hd13 : Disjoint (C1 ×ˢ C2) (C1 ×ˢ C3) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Finset.disjoint_left.mp h23 (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
  have hd23 : Disjoint (C2 ×ˢ C3) (C1 ×ˢ C3) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Finset.disjoint_left.mp h12 (Finset.mem_product.mp hp2).1 (Finset.mem_product.mp hp1).1
  have hS_card : S.card = C1.card * C2.card + C2.card * C3.card + C1.card * C3.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, Finset.card_product, Finset.card_product,
      Finset.card_product]
  rw [← hS_card, nonsingularSubmatrixCount_eq_filter]; symm
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin d))) ?_ ?_ ?_
  · intro p hp
    have hp_cases : (p.1 ∈ C1 ∧ p.2 ∈ C2) ∨ (p.1 ∈ C2 ∧ p.2 ∈ C3) ∨ (p.1 ∈ C1 ∧ p.2 ∈ C3) := by
      simpa [S, Finset.mem_union, Finset.mem_product] using hp
    have hne : p.1 ≠ p.2 := by
      rcases hp_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h ↦ Finset.disjoint_left.mp h12 h1 (h ▸ h2)
      · exact fun h ↦ Finset.disjoint_left.mp h23 h1 (h ▸ h2)
      · exact fun h ↦ Finset.disjoint_left.mp h13 h1 (h ▸ h2)
    have hcol : A.col p.1 ≠ 0 ∧ A.col p.2 ≠ 0 ∧ A.col p.1 ≠ A.col p.2 := by
      rcases hp_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [Finset.mem_filter] at h1 h2 <;>
        refine ⟨?_, ?_, ?_⟩
      · intro h; exact absurd (congrFun (h1.2.symm.trans h) 0) (by decide)
      · intro h; exact absurd (congrFun (h2.2.symm.trans h) 1) (by decide)
      · exact fun h ↦ Finset.disjoint_left.mp h12 (Finset.mem_filter.mpr h1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ h2.2⟩)
      · intro h; exact absurd (congrFun (h1.2.symm.trans h) 1) (by decide)
      · intro h; exact absurd (congrFun (h2.2.symm.trans h) 0) (by decide)
      · exact fun h ↦ Finset.disjoint_left.mp h23 (Finset.mem_filter.mpr h1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ h2.2⟩)
      · intro h; exact absurd (congrFun (h1.2.symm.trans h) 0) (by decide)
      · intro h; exact absurd (congrFun (h2.2.symm.trans h) 0) (by decide)
      · exact fun h ↦ Finset.disjoint_left.mp h13 (Finset.mem_filter.mpr h1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ h2.2⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair hne⟩, (hli_iff p.1 p.2 hne).mpr hcol⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp1 : (p₁.1 ∈ C1 ∧ p₁.2 ∈ C2) ∨ (p₁.1 ∈ C2 ∧ p₁.2 ∈ C3) ∨
        (p₁.1 ∈ C1 ∧ p₁.2 ∈ C3) := by simpa [S, Finset.mem_union, Finset.mem_product] using hp₁
    have hp2 : (p₂.1 ∈ C1 ∧ p₂.2 ∈ C2) ∨ (p₂.1 ∈ C2 ∧ p₂.2 ∈ C3) ∨
        (p₂.1 ∈ C1 ∧ p₂.2 ∈ C3) := by simpa [S, Finset.mem_union, Finset.mem_product] using hp₂
    have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := heq ▸ by simp
    have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · rcases hmem2 with h2 | h2
      · exfalso; have he : p₁.1 = p₁.2 := h1.trans h2.symm
        rcases hp1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact Finset.disjoint_left.mp h12 a (he ▸ b)
        · exact Finset.disjoint_left.mp h23 a (he ▸ b)
        · exact Finset.disjoint_left.mp h13 a (he ▸ b)
      · exact Prod.ext h1 h2
    · exfalso
      have hp1_1 : p₁.1 ∈ C1 ∨ p₁.1 ∈ C2 :=
        hp1.elim (fun h ↦ Or.inl h.1) (fun h ↦ h.elim (fun h' ↦ Or.inr h'.1) (fun h' ↦ Or.inl h'.1))
      have hp2_2 : p₂.2 ∈ C2 ∨ p₂.2 ∈ C3 :=
        hp2.elim (fun h ↦ Or.inl h.2) (fun h ↦ h.elim (fun h' ↦ Or.inr h'.2) (fun h' ↦ Or.inr h'.2))
      have h_in_C2 : p₁.1 ∈ C2 := by
        rcases hp1_1 with hC1 | hC2
        · exfalso; rcases hp2_2 with h2C2 | h2C3
          · exact Finset.disjoint_left.mp h12 hC1 (h1 ▸ h2C2)
          · exact Finset.disjoint_left.mp h13 hC1 (h1 ▸ h2C3)
        · exact hC2
      have hp1_2C3 : p₁.2 ∈ C3 := by
        rcases hp1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h_in_C2 (Finset.disjoint_left.mp h12 h)
        · exact h
        · exact absurd h_in_C2 (Finset.disjoint_left.mp h12 h)
      have hp2_1C1 : p₂.1 ∈ C1 := by
        have hp2_2C2 : p₂.2 ∈ C2 := h1 ▸ h_in_C2
        rcases hp2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd hp2_2C2 (Finset.disjoint_left.mp h23.symm h)
        · exact absurd hp2_2C2 (Finset.disjoint_left.mp h23.symm h)
      have h1' : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin d)) := by rw [heq]; simp
      rcases Finset.mem_insert.mp h1' with h3 | h3
      · exact Finset.disjoint_left.mp h12 hp2_1C1 (h3 ▸ h_in_C2)
      · exact Finset.disjoint_left.mp h13 hp2_1C1 ((Finset.mem_singleton.mp h3) ▸ hp1_2C3)
  · intro I hI; rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI.1.2
    obtain ⟨hi0, hj0, hij_col⟩ := (hli_iff i j hij).mp hI.2
    rcases (hcol_cases (A.col i)).resolve_left hi0 with hi1 | hi2 | hi3 <;>
      rcases (hcol_cases (A.col j)).resolve_left hj0 with hj1 | hj2 | hj3
    · exact absurd (hi1.trans hj1.symm) hij_col
    · exact ⟨(i, j), by simp [S, C1, C2, hi1, hj2], rfl⟩
    · exact ⟨(i, j), by simp [S, C1, C3, hi1, hj3], rfl⟩
    · exact ⟨(j, i), by simp [S, C1, C2, hi2, hj1], Finset.pair_comm j i⟩
    · exact absurd (hi2.trans hj2.symm) hij_col
    · exact ⟨(i, j), by simp [S, C2, C3, hi2, hj3], rfl⟩
    · exact ⟨(j, i), by simp [S, C1, C3, hi3, hj1], Finset.pair_comm j i⟩
    · exact ⟨(j, i), by simp [S, C2, C3, hi3, hj2], Finset.pair_comm j i⟩
    · exact absurd (hi3.trans hj3.symm) hij_col

private lemma sym2_le_five {a b c : ℕ} (h : a + b + c ≤ 4) : a * b + b * c + a * c ≤ 5 := by
  have hsq := add_nonneg (sq_nonneg ((a : ℤ) - b))
    (add_nonneg (sq_nonneg ((b : ℤ) - c)) (sq_nonneg ((c : ℤ) - a)))
  rcases Nat.lt_or_eq_of_le h with h3 | h4
  · have h3z : (a : ℤ) + b + c ≤ 3 := by omega
    exact_mod_cast (by nlinarith : (a : ℤ) * b + b * c + a * c ≤ 5)
  · have hdiff : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 := by
      by_contra hlt; push Not at hlt
      have ha : (a : ℤ) - b = 0 := by nlinarith [sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
      have hb : (b : ℤ) - c = 0 := by nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - a)]
      omega
    exact_mod_cast (by nlinarith : (a : ℤ) * b + b * c + a * c ≤ 5)

private lemma sym2_le_eight {a b c : ℕ} (h : a + b + c ≤ 5) : a * b + b * c + a * c ≤ 8 := by
  have hsq := add_nonneg (sq_nonneg ((a : ℤ) - b))
    (add_nonneg (sq_nonneg ((b : ℤ) - c)) (sq_nonneg ((c : ℤ) - a)))
  rcases Nat.lt_or_eq_of_le h with h4 | h5
  · exact (sym2_le_five (by omega)).trans (by omega)
  · have hdiff : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 := by
      by_contra hlt; push Not at hlt
      have ha : (a : ℤ) - b = 0 := by nlinarith [sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
      have hb : (b : ℤ) - c = 0 := by nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - a)]
      omega
    exact_mod_cast (by nlinarith : (a : ℤ) * b + b * c + a * c ≤ 8)

private lemma sym2_le_sixteen {a b c : ℕ} (h : a + b + c ≤ 7) :
    a * b + b * c + a * c ≤ 16 := by
  have hsq := add_nonneg (sq_nonneg ((a : ℤ) - b))
    (add_nonneg (sq_nonneg ((b : ℤ) - c)) (sq_nonneg ((c : ℤ) - a)))
  rcases Nat.lt_or_eq_of_le h with h6 | h7
  · have h6z : (a : ℤ) + b + c ≤ 6 := by omega
    exact_mod_cast (by nlinarith : (a : ℤ) * b + b * c + a * c ≤ 16)
  · have hdiff : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 := by
      by_contra hlt; push Not at hlt
      have ha : (a : ℤ) - b = 0 := by nlinarith [sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
      have hb : (b : ℤ) - c = 0 := by nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - a)]
      omega
    exact_mod_cast (by nlinarith : (a : ℤ) * b + b * c + a * c ≤ 16)

/-- Exact evaluation `B(2, 5) = 8`. -/
theorem maxNonsingular_two_five : maxNonsingularSubmatrices 2 5 = 8 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq 2 5
    have ⟨hsum, hcnt⟩ := nonsingularSubmatrixCount_two_eq 5 A
    rw [← hA, hcnt]; exact sym2_le_eight hsum
  · let cols : Fin 5 → Fin 2 → ZMod 2 := fun j ↦ match j with
      | 0 => ![1, 0] | 1 => ![1, 0] | 2 => ![0, 1] | 3 => ![0, 1] | 4 => ![1, 1]
    let A : Matrix (Fin 2) (Fin 5) (ZMod 2) := Matrix.of fun i j ↦ cols j i
    have ⟨_, hcnt⟩ := nonsingularSubmatrixCount_two_eq 5 A
    have h8 : nonsingularSubmatrixCount A = 8 := by
      rw [hcnt, show (Finset.univ.filter (fun j : Fin 5 ↦ A.col j = ![1, 0])).card = 2 by decide,
        show (Finset.univ.filter (fun j : Fin 5 ↦ A.col j = ![0, 1])).card = 2 by decide,
        show (Finset.univ.filter (fun j : Fin 5 ↦ A.col j = ![1, 1])).card = 1 by decide]
    exact h8 ▸ nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A

/-- Exact evaluation `B(5) = 8` (repairing the source text typo `B(5) = 5`). -/
theorem maxNonsingular_five : maxNonsingular 5 = 8 := by
  refine le_antisymm ?_ ?_
  · rw [maxNonsingular_def, Finset.sup_le_iff]; intro k hk; rw [Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · rw [maxNonsingularSubmatrices_one]; omega
    · rw [maxNonsingular_two_five]
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      simp [maxNonsingular_two_five]
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      simp [maxNonsingularSubmatrices_one]
    · exact (maxNonsingularSubmatrices_le_choose 5 5).trans (by decide)
  · rw [← maxNonsingular_two_five]
    exact maxNonsingularSubmatrices_le_maxNonsingular (by omega) (by omega)

/-- Explicit counterexample showing `B(5) ≠ 5` against the source text's typo `B(5) = 5`. -/
theorem maxNonsingular_five_ne_five : maxNonsingular 5 ≠ 5 := by
  rw [maxNonsingular_five]; decide

private lemma linearIndependent_col_three_iff {d : ℕ} (A : Matrix (Fin 3) (Fin d) (ZMod 2))
    {I : Finset (Fin d)} (hI : I.card = 3)
    (hne0 : ∀ i ∈ I, A.col i ≠ 0) (hinj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A.col i ≠ A.col j) :
    LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1) ↔ ∑ i ∈ I, A.col i ≠ 0 := by
  classical
  constructor
  · intro hli hsum
    have h0 : ∑ i : I, (1 : ZMod 2) • A.col i.1 = 0 := by
      simp only [one_smul]; rw [Finset.sum_coe_sort]; exact hsum
    have h1 := (Fintype.linearIndependent_iff.mp hli) (fun _ ↦ 1) h0
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hbot : (1 : ZMod 2) = 0 := h1 ⟨i₀, hi₀⟩
    revert hbot; decide
  · intro hsum
    rw [Fintype.linearIndependent_iff]; intro c hc
    let S : Finset I := Finset.univ.filter (fun i : I ↦ c i = 1)
    have hS_sum : ∑ i ∈ S, A.col i.1 = 0 := by
      have hsub : ∑ i : I, c i • A.col i.1 = ∑ i ∈ S, A.col i.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I ↦ c i = 1)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : I ↦ c i ≠ 1), c i • A.col i.1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [(zmod_two_eq_zero_or_one (c i)).resolve_right (Finset.mem_filter.mp hi).2,
              zero_smul]
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, one_smul]
      exact hsub.symm.trans hc
    have hScard_le : S.card ≤ 3 := by
      calc S.card ≤ (Finset.univ : Finset I).card := Finset.card_le_univ S
        _ = 3 := by simpa using hI
    have hScard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hScard_cases with h0 | h1 | h2 | h3
    · have hSe := Finset.card_eq_zero.mp h0
      intro i; refine (zmod_two_eq_zero_or_one (c i)).resolve_right fun hc1 ↦ ?_
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
      rw [hSe] at this; simp at this
    · exfalso; obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      rw [hi₀, Finset.sum_singleton] at hS_sum; exact hne0 i₀.1 i₀.2 hS_sum
    · exfalso; obtain ⟨i₁, i₂, hne, hS2⟩ := Finset.card_eq_two.mp h2
      rw [hS2, Finset.sum_pair hne] at hS_sum
      exact hinj i₁.1 i₁.2 i₂.1 i₂.2 (fun h ↦ hne (Subtype.ext h))
        ((eq_neg_of_add_eq_zero_left hS_sum).trans (funext fun r ↦ zmod_two_neg _))
    · exfalso; have hSu := Finset.eq_univ_of_card S (by simpa [hI] using h3)
      rw [hSu] at hS_sum; apply hsum
      have hcoe : (∑ i : I, A.col i.1) = ∑ i ∈ I, A.col i := Finset.sum_coe_sort I A.col
      exact hcoe ▸ hS_sum

/-- Exact evaluation `B(6) = 16`. -/
theorem maxNonsingular_six : maxNonsingular 6 = 16 := by
  refine le_antisymm ?_ ?_
  · rw [maxNonsingular_def, Finset.sup_le_iff]; intro k hk; rw [Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [maxNonsingularSubmatrices_one]; omega
    · exact (maxNonsingularSubmatrices_le_choose 2 6).trans (by decide)
    · have h := maxNonsingularSubmatrices_le_floor_div (k := 3) (d := 6) (by omega) (by omega)
      rw [show (3 - 1 : ℕ) = 2 by rfl, show (6 - 1 : ℕ) = 5 by rfl, maxNonsingular_two_five] at h
      exact h.trans (by norm_num)
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      exact (maxNonsingularSubmatrices_le_choose 2 6).trans (by decide)
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      simp [maxNonsingularSubmatrices_one]
    · exact (maxNonsingularSubmatrices_le_choose 6 6).trans (by decide)
  · let cols : Fin 6 → Fin 3 → ZMod 2 := fun j ↦ match j with
      | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1]
      | 3 => ![0, 1, 1] | 4 => ![1, 0, 1] | 5 => ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 6) (ZMod 2) := Matrix.of fun i j ↦ cols j i
    have hne0 : ∀ j : Fin 6, A.col j ≠ 0 := fun j ↦ by fin_cases j <;> decide
    have hinj : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → A.col j₁ ≠ A.col j₂ := fun j₁ j₂ hne ↦ by
      fin_cases j₁ <;> fin_cases j₂
      all_goals first | exact absurd rfl hne | decide
    have hcount : nonsingularSubmatrixCount A =
        (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
          (fun I ↦ ∑ i ∈ I, A.col i ≠ 0)).card := by
      classical
      rw [nonsingularSubmatrixCount_eq_filter]
      exact congrArg Finset.card (Finset.filter_congr fun I hI ↦
        linearIndependent_col_three_iff A (Finset.mem_powersetCard.mp hI).2
          (fun i _ ↦ hne0 i) (fun i _ j _ ↦ hinj i j))
    have h16 : (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
        (fun I ↦ ∑ i ∈ I, A.col i ≠ 0)).card = 16 := by decide
    exact (h16 ▸ hcount ▸ nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A).trans
      (maxNonsingularSubmatrices_le_maxNonsingular (by omega) (by omega))

private lemma sum_powersetCard_three_du_le (D U : Finset (TauCeti.NonzeroBitVec 3))
    (hdisj : Disjoint D U) (m : TauCeti.NonzeroBitVec 3 → ℕ)
    (hmD : ∀ v ∈ D, m v = 2) (hmU : ∀ v ∈ U, m v = 1) :
    ∑ T ∈ (D ∪ U).powersetCard 3, ∏ v ∈ T, m v ≤
      ∑ j ∈ Finset.range 4, D.card.choose j * U.card.choose (3 - j) * 2 ^ j := by
  classical
  let fibSum : Finset (TauCeti.NonzeroBitVec 3) → ℕ := fun A ↦
    ∑ T ∈ ((D ∪ U).powersetCard 3).filter (fun T ↦ T ∩ D = A), ∏ v ∈ T, m v
  have hsubD : ((D ∪ U).powersetCard 3).image (· ∩ D) ⊆ D.powerset := fun A hA ↦ by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have h1 : ∑ T ∈ (D ∪ U).powersetCard 3, ∏ v ∈ T, m v = ∑ A ∈ D.powerset, fibSum A :=
    (Finset.sum_fiberwise_of_maps_to (s := (D ∪ U).powersetCard 3) (t := D.powerset)
      (g := fun T ↦ T ∩ D) (fun T _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right)
      (fun T ↦ ∏ v ∈ T, m v)).symm
  have hfiber : ∀ A ∈ D.powerset,
      fibSum A ≤ if A.card ≤ 3 then U.card.choose (3 - A.card) * 2 ^ A.card else 0 := by
    intro A hA
    have hAD : A ⊆ D := Finset.mem_powerset.mp hA
    by_cases hA3 : A.card ≤ 3
    · split_ifs
      let fib := ((D ∪ U).powersetCard 3).filter (fun T ↦ T ∩ D = A)
      have hT_split : ∀ T ∈ fib, T = A ∪ (T ∩ U) ∧ Disjoint A (T ∩ U) := by
        intro T hT
        have hTmem := Finset.mem_filter.mp hT
        have hTsub := (Finset.mem_powersetCard.mp hTmem.1).1
        refine ⟨?_, hdisj.mono hAD Finset.inter_subset_right⟩
        ext v; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hvT
          rcases Finset.mem_union.mp (hTsub hvT) with hvD | hvU
          · left; exact hTmem.2 ▸ Finset.mem_inter.mpr ⟨hvT, hvD⟩
          · right; exact ⟨hvT, hvU⟩
        · rintro (hvA | ⟨hvT, _⟩)
          · exact (Finset.mem_inter.mp (hTmem.2.symm ▸ hvA)).1
          · exact hvT
      have hprod : ∀ T ∈ fib, ∏ v ∈ T, m v = 2 ^ A.card := fun T hT ↦ by
        obtain ⟨hTeq, hTdisj⟩ := hT_split T hT
        conv_lhs => rw [hTeq, Finset.prod_union hTdisj]
        rw [Finset.prod_congr rfl (fun v hv ↦ hmD v (hAD hv)), Finset.prod_const,
          Finset.prod_congr rfl (fun v hv ↦ hmU v (Finset.mem_inter.mp hv).2),
          Finset.prod_const, one_pow, mul_one]
      change ∑ T ∈ fib, ∏ v ∈ T, m v ≤ U.card.choose (3 - A.card) * 2 ^ A.card
      rw [Finset.sum_congr rfl hprod, Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      rw [← Finset.card_powersetCard (3 - A.card) U]
      refine Finset.card_le_card_of_injOn (fun T ↦ T ∩ U) ?_ ?_
      · intro T hT
        rw [Finset.mem_coe] at hT
        obtain ⟨hTeq, hTdisj⟩ := hT_split T hT
        have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
        have hTc : 3 = A.card + (T ∩ U).card := by
          have hcu := Finset.card_union_of_disjoint hTdisj
          rw [← hTeq, hT3] at hcu
          exact hcu
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.inter_subset_right, Nat.eq_sub_of_add_eq' hTc.symm⟩
      · intro T₁ hT₁ T₂ hT₂ hEq
        rw [Finset.mem_coe] at hT₁ hT₂
        change T₁ ∩ U = T₂ ∩ U at hEq
        exact (hT_split T₁ hT₁).1.trans ((congrArg (A ∪ ·) hEq).trans (hT_split T₂ hT₂).1.symm)
    · split_ifs
      have hempty : ((D ∪ U).powersetCard 3).filter (fun T ↦ T ∩ D = A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        have hle : A.card ≤ 3 := by
          calc A.card = (T ∩ D).card := congrArg Finset.card hT.2.symm
            _ ≤ T.card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := hT.1.2
        exact hA3 hle
      change (∑ T ∈ ((D ∪ U).powersetCard 3).filter (fun T ↦ T ∩ D = A), ∏ v ∈ T, m v) ≤ 0
      rw [hempty, Finset.sum_empty]
  have h2 : ∑ A ∈ D.powerset, fibSum A ≤
      ∑ A ∈ D.powerset, if A.card ≤ 3 then U.card.choose (3 - A.card) * 2 ^ A.card else 0 :=
    Finset.sum_le_sum hfiber
  let P3 := D.powerset.filter (fun A ↦ A.card ≤ 3)
  let gA : Finset (TauCeti.NonzeroBitVec 3) → ℕ :=
    fun A ↦ U.card.choose (3 - A.card) * 2 ^ A.card
  have h3 : (∑ A ∈ D.powerset, if A.card ≤ 3 then gA A else 0) =
      ∑ j ∈ Finset.range 4, ∑ A ∈ P3.filter (fun A ↦ A.card = j), gA A := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_fiberwise_of_maps_to (s := P3) (t := Finset.range 4) (g := Finset.card)
      (fun A hA ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hA).2)) gA).symm
  have h5 : (∑ j ∈ Finset.range 4, ∑ A ∈ P3.filter (fun A ↦ A.card = j), gA A) ≤
      ∑ j ∈ Finset.range 4, D.card.choose j * U.card.choose (3 - j) * 2 ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcongr : ∑ A ∈ P3.filter (fun A ↦ A.card = j), gA A =
        (P3.filter (fun A ↦ A.card = j)).card * (U.card.choose (3 - j) * 2 ^ j) := by
      rw [Finset.sum_congr rfl (fun A hA ↦ (by
        dsimp only [gA]; rw [(Finset.mem_filter.mp hA).2] : gA A = U.card.choose (3 - j) * 2 ^ j)),
        Finset.sum_const, smul_eq_mul]
    rw [hcongr, mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [← Finset.card_powersetCard j D]
    refine Finset.card_le_card fun A hA ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.mem_powersetCard.mpr ⟨hA.1.1, hA.2⟩
  exact (h1.trans_le (h2.trans_eq h3)).trans h5

private lemma maxNonsingularSubmatrices_three_seven_le :
    maxNonsingularSubmatrices 3 7 ≤ 28 := by
  classical
  obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq 3 7
  rw [← hA]
  let nz : Finset (Fin 7) := Finset.univ.filter (fun j : Fin 7 ↦ A.col j ≠ 0)
  let good3 := ((Finset.univ : Finset (Fin 7)).powersetCard 3).filter
    (fun I : Finset (Fin 7) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
  by_cases hnz : nz.card ≤ 6
  · have hgood_sub : good3 ⊆ nz.powersetCard 3 := fun I hI ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      rw [Finset.mem_powersetCard]
      exact ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.2.ne_zero ⟨j, hj⟩⟩, hI.1.2⟩
    rw [nonsingularSubmatrixCount_eq_filter]
    calc good3.card ≤ (nz.powersetCard 3).card := Finset.card_le_card hgood_sub
      _ = nz.card.choose 3 := Finset.card_powersetCard _ _
      _ ≤ (6 : ℕ).choose 3 := Nat.choose_le_choose 3 hnz
      _ = 20 := by decide
      _ ≤ 28 := by omega
  · have hnz7 : nz.card = 7 := le_antisymm (by simpa using Finset.card_le_univ nz) (by omega)
    have hnz_univ : nz = Finset.univ := Finset.eq_univ_of_card nz (by simpa using hnz7)
    have hcol_ne : ∀ j : Fin 7, A.col j ≠ 0 := fun j ↦ by
      have hj : j ∈ nz := hnz_univ ▸ Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    let proj : Fin 7 → TauCeti.NonzeroBitVec 3 := fun j ↦ ⟨A.col j, hcol_ne j⟩
    let m : TauCeti.NonzeroBitVec 3 → ℕ :=
      fun v ↦ (Finset.univ.filter (fun j : Fin 7 ↦ proj j = v)).card
    have hm_sum : ∑ v : TauCeti.NonzeroBitVec 3, m v = 7 := by
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin 7)) proj (fun _ ↦ 1)
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hfib
      have hfib' : (∑ v : TauCeti.NonzeroBitVec 3, m v) =
          ∑ x : TauCeti.NonzeroBitVec 3, ∑ _y ∈ Finset.univ.filter (fun j ↦ proj j = x), 1 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact hfib'.trans hfib
    by_cases hmult3 : ∃ v₀ : TauCeti.NonzeroBitVec 3, 3 ≤ m v₀
    · obtain ⟨v₀, hv₀⟩ := hmult3
      let S₀ : Finset (Fin 7) := Finset.univ.filter (fun j : Fin 7 ↦ proj j = v₀)
      let R₀ : Finset (Fin 7) := Finset.univ \ S₀
      have hS0_le : S₀.card ≤ 7 := by simpa using Finset.card_le_univ S₀
      have hR0_card : R₀.card = 7 - S₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hgood_sub : good3 ⊆ R₀.powersetCard 3 ∪
          S₀.biUnion (fun a ↦ (R₀.powersetCard 2).image (insert a)) := by
        intro I hI; have hImem := Finset.mem_filter.mp hI
        have hIcard : I.card = 3 := (Finset.mem_powersetCard.mp hImem.1).2
        have hIS0 : (I ∩ S₀).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          rw [Finset.mem_inter, Finset.mem_filter] at ha hb
          exact congrArg Subtype.val (hImem.2.injective (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩)
            (congrArg Subtype.val (ha.2.2.trans hb.2.2.symm)))
        by_cases hempty : (I ∩ S₀) = ∅
        · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨fun j hj ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjS ↦ by
              have : j ∈ I ∩ S₀ := Finset.mem_inter.mpr ⟨hj, hjS⟩
              rw [hempty] at this; simp at this⟩, hIcard⟩)
        · have h1 : (I ∩ S₀).card = 1 :=
            le_antisymm hIS0 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty))
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          have ha_mem := Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha_mem.2,
            Finset.mem_image.mpr ⟨I.erase a, Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_,
              by rw [Finset.card_erase_of_mem ha_mem.1, hIcard]⟩, Finset.insert_erase ha_mem.1⟩⟩)
          rw [Finset.mem_erase] at hj
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjS ↦ hj.1 (by
            simpa [ha] using Finset.mem_inter.mpr ⟨hj.2, hjS⟩)⟩
      have hbound : good3.card ≤ R₀.card.choose 3 + S₀.card * R₀.card.choose 2 := by
        calc good3.card
            ≤ (R₀.powersetCard 3 ∪
                S₀.biUnion (fun a ↦ (R₀.powersetCard 2).image (insert a))).card :=
              Finset.card_le_card hgood_sub
          _ ≤ R₀.card.choose 3 +
                ∑ _a ∈ S₀, ((R₀.powersetCard 2).image (insert _a)).card := by
              rw [← Finset.card_powersetCard 3 R₀]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
          _ ≤ R₀.card.choose 3 + S₀.card * R₀.card.choose 2 := by
              refine Nat.add_le_add_left ((Finset.sum_le_sum fun _ _ ↦
                Finset.card_image_le).trans_eq (by
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard])) _
      rw [nonsingularSubmatrixCount_eq_filter]
      change good3.card ≤ 28
      rw [hR0_card] at hbound
      have hs3 : 3 ≤ S₀.card := hv₀
      have hs_cases : S₀.card = 3 ∨ S₀.card = 4 ∨ S₀.card = 5 ∨ S₀.card = 6 ∨ S₀.card = 7 := by
        omega
      rcases hs_cases with hs | hs | hs | hs | hs
      · rw [hs] at hbound; exact hbound.trans (by decide)
      · rw [hs] at hbound; exact hbound.trans (by decide)
      · rw [hs] at hbound; exact hbound.trans (by decide)
      · rw [hs] at hbound; exact hbound.trans (by decide)
      · rw [hs] at hbound; exact hbound.trans (by decide)
    · push Not at hmult3
      have hm_le2 : ∀ v : TauCeti.NonzeroBitVec 3, m v ≤ 2 := fun v ↦ Nat.lt_succ_iff.mp (hmult3 v)
      let D : Finset (TauCeti.NonzeroBitVec 3) := Finset.univ.filter (fun v ↦ m v = 2)
      let U : Finset (TauCeti.NonzeroBitVec 3) := Finset.univ.filter (fun v ↦ m v = 1)
      have hdisj : Disjoint D U := Finset.disjoint_left.mpr fun v hvD hvU ↦ by
        rw [Finset.mem_filter] at hvD hvU; omega
      have hm_du : ∀ v : TauCeti.NonzeroBitVec 3, m v ≠ 0 → v ∈ D ∪ U := fun v hv0 ↦ by
        have hle := hm_le2 v
        have h12 : m v = 1 ∨ m v = 2 := by omega
        rcases h12 with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hm_sum_du : 2 * D.card + U.card = 7 := by
        have hpart : (Finset.univ : Finset (TauCeti.NonzeroBitVec 3)) =
            D ∪ U ∪ Finset.univ.filter (fun v ↦ m v = 0) := by
          ext v; dsimp only [D, U]
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          have := hm_le2 v; omega
        have hdisj3 : Disjoint (D ∪ U) (Finset.univ.filter (fun v ↦ m v = 0)) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
            rw [Finset.mem_union] at hv1; rw [Finset.mem_filter] at hv2
            rcases hv1 with h1 | h1 <;> rw [Finset.mem_filter] at h1 <;> omega
        rw [← hm_sum]; conv_rhs => rw [hpart]
        rw [Finset.sum_union hdisj3, Finset.sum_union hdisj,
          Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
          Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
          Finset.sum_eq_zero (fun v hv ↦ (Finset.mem_filter.mp hv).2),
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm, mul_one,
          add_zero]
      have hgood_bound : good3.card ≤ ∑ T ∈ (D ∪ U).powersetCard 3,
          if ∑ v ∈ T, v.1 ≠ 0 then ∏ v ∈ T, m v else 0 := by
        let target := ((D ∪ U).powersetCard 3).filter (fun T ↦ ∑ v ∈ T, v.1 ≠ 0)
        have hmaps : (good3 : Set (Finset (Fin 7))).MapsTo (fun I ↦ I.image proj) target := by
          intro I hI
          have hImem := Finset.mem_filter.mp hI
          have hIcard : I.card = 3 := (Finset.mem_powersetCard.mp hImem.1).2
          have hinjOn : Set.InjOn proj I := fun j₁ hj₁ j₂ hj₂ hEq ↦ congrArg Subtype.val
            (hImem.2.injective (a₁ := ⟨j₁, hj₁⟩) (a₂ := ⟨j₂, hj₂⟩) (congrArg Subtype.val hEq))
          have hTsub : I.image proj ⊆ D ∪ U := fun v hv ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
            exact hm_du (proj j) (Nat.ne_of_gt (Finset.card_pos.mpr ⟨j, by simp⟩))
          have hsum_ne : ∑ v ∈ I.image proj, v.1 ≠ 0 := by
            rw [Finset.sum_image hinjOn]
            exact (linearIndependent_col_three_iff A hIcard (fun i _ ↦ hcol_ne i)
              (fun j₁ hj₁ j₂ hj₂ hne hEq ↦ hne (hinjOn hj₁ hj₂ (Subtype.ext hEq)))).mp hImem.2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨hTsub, by rw [Finset.card_image_of_injOn hinjOn, hIcard]⟩, hsum_ne⟩)
        have hfib : good3.card = ∑ T ∈ target, (good3.filter (fun I ↦ I.image proj = T)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
        rw [hfib]
        calc _ ≤ ∑ T ∈ target, ∏ v ∈ T, m v := by
              refine Finset.sum_le_sum fun T _ ↦ ?_
              let fibers : Finset (∀ v : T, Fin 7) := Fintype.piFinset
                (fun v : T ↦ Finset.univ.filter (fun j : Fin 7 ↦ proj j = v.1))
              have hfib_card : fibers.card = ∏ v ∈ T, m v := by
                rw [Fintype.card_piFinset]; exact Finset.prod_coe_sort T m
              rw [← hfib_card]
              have hex_uniq : ∀ I ∈ good3.filter (fun I ↦ I.image proj = T),
                  ∀ v : T, ∃! j : Fin 7, j ∈ I ∧ proj j = v.1 := fun I hI v ↦ by
                have hIf := Finset.mem_filter.mp hI
                have hImem := Finset.mem_filter.mp hIf.1
                have hvI : v.1 ∈ I.image proj := by rw [hIf.2]; exact v.2
                obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hvI
                exact ⟨j, ⟨hjI, hj_eq⟩, fun j' ⟨hj'I, hj'_eq⟩ ↦ congrArg Subtype.val
                  (hImem.2.injective (a₁ := ⟨j', hj'I⟩) (a₂ := ⟨j, hjI⟩)
                    (congrArg Subtype.val (hj'_eq.trans hj_eq.symm)))⟩
              let toTuple : Finset (Fin 7) → (∀ v : T, Fin 7) := fun I v ↦
                if h : I ∈ good3 ∧ I.image proj = T then
                  Classical.choose (hex_uniq I (Finset.mem_filter.mpr h) v).exists else 0
              refine Finset.card_le_card_of_injOn toTuple (fun I hI ↦ by
                rw [Finset.mem_coe, Finset.mem_filter] at hI
                dsimp only [toTuple]
                simp only [fibers, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                intro v
                by_cases h : I ∈ good3 ∧ I.image proj = T
                · change proj (if h' : I ∈ good3 ∧ I.image proj = T then
                      Classical.choose (hex_uniq I (Finset.mem_filter.mpr h') v).exists else 0) =
                      v.1
                  simp only [h]
                  exact (Classical.choose_spec
                    (hex_uniq I (Finset.mem_filter.mpr h) v).exists).2
                · exact absurd hI h)
                (fun I₁ hI₁ I₂ hI₂ hEq ↦ by
                  rw [Finset.mem_coe] at hI₁ hI₂
                  have hrec : ∀ I (hI : I ∈ good3.filter (fun I ↦ I.image proj = T)),
                      I = Finset.univ.image (fun v : T ↦ toTuple I v) := fun I hI ↦ by
                    have hI' : I ∈ good3 ∧ I.image proj = T := Finset.mem_filter.mp hI
                    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨fun hjI ↦ by
                      have hvT : proj j ∈ T := by
                        rw [← hI'.2]; exact Finset.mem_image_of_mem _ hjI
                      refine ⟨⟨proj j, hvT⟩, ?_⟩
                      change (if h'' : I ∈ good3 ∧ I.image proj = T then
                          Classical.choose (hex_uniq I (Finset.mem_filter.mpr h'')
                            ⟨proj j, hvT⟩).exists else 0) = j
                      simp only [hI']
                      exact (hex_uniq I (Finset.mem_filter.mpr hI') ⟨proj j, hvT⟩).unique
                        (Classical.choose_spec
                          (hex_uniq I (Finset.mem_filter.mpr hI') ⟨proj j, hvT⟩).exists)
                        ⟨hjI, rfl⟩,
                      fun ⟨v, hj⟩ ↦ by
                        rw [← hj]
                        change (if h'' : I ∈ good3 ∧ I.image proj = T then
                            Classical.choose (hex_uniq I (Finset.mem_filter.mpr h'') v).exists
                          else 0) ∈ I
                        simp only [hI']
                        exact (Classical.choose_spec
                          (hex_uniq I (Finset.mem_filter.mpr hI') v).exists).1⟩
                  rw [hrec I₁ hI₁, hrec I₂ hI₂, hEq])
          _ = ∑ T ∈ (D ∪ U).powersetCard 3, if ∑ v ∈ T, v.1 ≠ 0 then ∏ v ∈ T, m v else 0 := by
              dsimp only [target]; rw [Finset.sum_filter]
      rw [nonsingularSubmatrixCount_eq_filter]
      change good3.card ≤ 28
      refine hgood_bound.trans ?_
      have hD_cases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
      rcases hD_cases with hD0 | hD1 | hD2 | hD3
      · have hU_univ : U = Finset.univ :=
          Finset.eq_univ_of_card U (by simpa using (by omega : U.card = 7))
        have hDU_univ : D ∪ U = Finset.univ := by ext v; simp [hU_univ]
        have hm1 : ∀ v : TauCeti.NonzeroBitVec 3, m v = 1 := fun v ↦ by
          have hv : v ∈ U := hU_univ ▸ Finset.mem_univ v
          exact (Finset.mem_filter.mp hv).2
        rw [hDU_univ]; simp_rw [hm1, Finset.prod_const_one, ← Finset.sum_filter,
          Finset.sum_const, smul_eq_mul, mul_one]
        exact (show (((Finset.univ : Finset (TauCeti.NonzeroBitVec 3)).powersetCard 3).filter
          (fun T ↦ ∑ v ∈ T, v.1 ≠ 0)).card = 28 by decide).le
      · have hU5 : U.card = 5 := by omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hD1
        have hcomp_card : (Finset.univ \ (D ∪ U)).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            TauCeti.card_nonzeroBitVec, Finset.card_union_of_disjoint hdisj, hD1, hU5]
          norm_num
        obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcomp_card
        have hw₀_notin : w₀ ∉ D ∪ U :=
          (Finset.mem_sdiff.mp (hw₀ ▸ Finset.mem_singleton_self w₀)).2
        have hw₀_ne : w₀ ≠ v₀ := fun h ↦ hw₀_notin (Finset.mem_union_left _ (by rw [h, hv₀]; simp))
        have hwv0 : w₀.1 + v₀.1 ≠ 0 := fun h ↦
          hw₀_ne (TauCeti.NonzeroBitVec.ext (by
            ext i; have hi := congrFun (eq_neg_of_add_eq_zero_left h) i
            exact hi.trans (zmod_two_neg _)))
        obtain ⟨x, hxU, hx_ne_wv⟩ := Finset.exists_mem_ne (by omega : 1 < U.card)
          (⟨w₀.1 + v₀.1, hwv0⟩ : TauCeti.NonzeroBitVec 3)
        have hx_ne_v₀ : x ≠ v₀ := fun h ↦ Finset.disjoint_left.mp hdisj
          (by rw [hv₀]; simp [h]) hxU
        have hxv0 : x.1 + v₀.1 ≠ 0 := fun h ↦
          hx_ne_v₀ (TauCeti.NonzeroBitVec.ext (by
            ext i; have hi := congrFun (eq_neg_of_add_eq_zero_left h) i
            exact hi.trans (zmod_two_neg _)))
        let y : TauCeti.NonzeroBitVec 3 := ⟨x.1 + v₀.1, hxv0⟩
        have hy_ne_v₀ : y ≠ v₀ := fun h ↦ x.2 (by
          ext i
          have hi := congrFun (congrArg Subtype.val h) i
          change x.1 i + v₀.1 i = v₀.1 i at hi
          calc x.1 i = x.1 i + (v₀.1 i + v₀.1 i) := by rw [zmod_two_add_self, add_zero]
            _ = (x.1 i + v₀.1 i) + v₀.1 i := by ring
            _ = v₀.1 i + v₀.1 i := by rw [hi]
            _ = 0 := zmod_two_add_self _)
        have hy_ne_w₀ : y ≠ w₀ := fun h ↦ hx_ne_wv (TauCeti.NonzeroBitVec.ext (by
          ext i
          have hi := congrFun (congrArg Subtype.val h) i
          change x.1 i + v₀.1 i = w₀.1 i at hi
          calc x.1 i = x.1 i + (v₀.1 i + v₀.1 i) := by rw [zmod_two_add_self, add_zero]
            _ = (x.1 i + v₀.1 i) + v₀.1 i := by ring
            _ = w₀.1 i + v₀.1 i := by rw [hi]))
        have hy_ne_x : y ≠ x := fun h ↦ v₀.2 (by
          ext i
          have hi := congrFun (congrArg Subtype.val h) i
          change x.1 i + v₀.1 i = x.1 i at hi
          calc v₀.1 i = (x.1 i + x.1 i) + v₀.1 i := by rw [zmod_two_add_self, zero_add]
            _ = x.1 i + (x.1 i + v₀.1 i) := by ring
            _ = x.1 i + x.1 i := by rw [hi]
            _ = 0 := zmod_two_add_self _)
        have hyU : y ∈ U := by
          by_contra hy_notin
          have hy_notin_DU : y ∉ D ∪ U := fun hy ↦ (Finset.mem_union.mp hy).elim
            (fun hyD ↦ hy_ne_v₀ (by simpa [hv₀] using hyD)) hy_notin
          exact hy_ne_w₀ (by
            simpa [hw₀] using Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notin_DU⟩)
        let T₀ : Finset (TauCeti.NonzeroBitVec 3) := {v₀, x, y}
        have hT₀_mem : T₀ ∈ (D ∪ U).powersetCard 3 := Finset.mem_powersetCard.mpr ⟨fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_union_left _ (by rw [hv₀]; simp)
          · rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact Finset.mem_union_right _ hxU
            · rw [Finset.mem_singleton.mp hv'']; exact Finset.mem_union_right _ hyU,
          by rw [Finset.card_insert_of_notMem (by simp [hx_ne_v₀.symm, hy_ne_v₀.symm]),
            Finset.card_pair hy_ne_x.symm]⟩
        have hT₀_sum : ∑ v ∈ T₀, v.1 = 0 := by
          rw [Finset.sum_insert (by simp [hx_ne_v₀.symm, hy_ne_v₀.symm]),
            Finset.sum_pair hy_ne_x.symm]
          ext i; simp only [Pi.add_apply, Pi.zero_apply, y]
          have : v₀.1 i + (x.1 i + (x.1 i + v₀.1 i)) = (v₀.1 i + v₀.1 i) + (x.1 i + x.1 i) := by
            ring
          rw [this, zmod_two_add_self, zmod_two_add_self, add_zero]
        have hT₀_prod : ∏ v ∈ T₀, m v = 2 := by
          rw [Finset.prod_insert (by simp [hx_ne_v₀.symm, hy_ne_v₀.symm]),
            Finset.prod_pair hy_ne_x.symm]
          rw [(Finset.mem_filter.mp (by rw [hv₀]; simp : v₀ ∈ D)).2,
            (Finset.mem_filter.mp hxU).2, (Finset.mem_filter.mp hyU).2]
          norm_num
        have htotal30 : ∑ T ∈ (D ∪ U).powersetCard 3, ∏ v ∈ T, m v ≤ 30 :=
          (sum_powersetCard_three_du_le D U hdisj m
            (fun v hv ↦ (Finset.mem_filter.mp hv).2)
            (fun v hv ↦ (Finset.mem_filter.mp hv).2)).trans_eq (by rw [hD1, hU5]; decide)
        have hsplit := Finset.add_sum_erase ((D ∪ U).powersetCard 3)
          (fun T ↦ if ∑ v ∈ T, v.1 ≠ 0 then ∏ v ∈ T, m v else 0) hT₀_mem
        have hsplit2 := Finset.add_sum_erase ((D ∪ U).powersetCard 3)
          (fun T ↦ ∏ v ∈ T, m v) hT₀_mem
        have hterm0 : (if ∑ v ∈ T₀, v.1 ≠ 0 then ∏ v ∈ T₀, m v else 0) = 0 := by simp [hT₀_sum]
        have hle_er : ∑ T ∈ ((D ∪ U).powersetCard 3).erase T₀,
              (if ∑ v ∈ T, v.1 ≠ 0 then ∏ v ∈ T, m v else 0) ≤
            ∑ T ∈ ((D ∪ U).powersetCard 3).erase T₀, ∏ v ∈ T, m v :=
          Finset.sum_le_sum fun T _ ↦ by split_ifs <;> simp
        omega
      · have hU3 : U.card = 3 := by omega
        exact (Finset.sum_le_sum fun T _ ↦ by split_ifs <;> simp).trans
          ((sum_powersetCard_three_du_le D U hdisj m (fun v hv ↦ (Finset.mem_filter.mp hv).2)
            (fun v hv ↦ (Finset.mem_filter.mp hv).2)).trans (by rw [hD2, hU3]; decide))
      · have hU1 : U.card = 1 := by omega
        exact (Finset.sum_le_sum fun T _ ↦ by split_ifs <;> simp).trans
          ((sum_powersetCard_three_du_le D U hdisj m (fun v hv ↦ (Finset.mem_filter.mp hv).2)
            (fun v hv ↦ (Finset.mem_filter.mp hv).2)).trans (by rw [hD3, hU1]; decide))

/-- Exact evaluation `B(7) = 28`. -/
theorem maxNonsingular_seven : maxNonsingular 7 = 28 := by
  refine le_antisymm ?_ ?_
  · rw [maxNonsingular_def, Finset.sup_le_iff]; intro k hk; rw [Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [maxNonsingularSubmatrices_one]; omega
    · obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq 2 7
      have ⟨hsum, hcnt⟩ := nonsingularSubmatrixCount_two_eq 7 A
      exact (hA ▸ hcnt ▸ sym2_le_sixteen hsum).trans (by omega)
    · exact maxNonsingularSubmatrices_three_seven_le
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      exact maxNonsingularSubmatrices_three_seven_le
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq 2 7
      have ⟨hsum, hcnt⟩ := nonsingularSubmatrixCount_two_eq 7 A
      exact (hA ▸ hcnt ▸ sym2_le_sixteen hsum).trans (by omega)
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
      simp [maxNonsingularSubmatrices_one]
    · exact (maxNonsingularSubmatrices_le_choose 7 7).trans (by decide)
  · let cols : Fin 7 → Fin 3 → ZMod 2 := fun j ↦ match j with
      | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![0, 1, 1]
      | 4 => ![1, 0, 1] | 5 => ![1, 1, 0] | 6 => ![1, 1, 1]
    let A : Matrix (Fin 3) (Fin 7) (ZMod 2) := Matrix.of fun i j ↦ cols j i
    have hne0 : ∀ j : Fin 7, A.col j ≠ 0 := fun j ↦ by fin_cases j <;> decide
    have hinj : ∀ j₁ j₂ : Fin 7, j₁ ≠ j₂ → A.col j₁ ≠ A.col j₂ := fun j₁ j₂ hne ↦ by
      fin_cases j₁ <;> fin_cases j₂
      all_goals first | exact absurd rfl hne | decide
    have hcount : nonsingularSubmatrixCount A =
        (((Finset.univ : Finset (Fin 7)).powersetCard 3).filter
          (fun I ↦ ∑ i ∈ I, A.col i ≠ 0)).card := by
      classical
      rw [nonsingularSubmatrixCount_eq_filter]
      exact congrArg Finset.card (Finset.filter_congr fun I hI ↦
        linearIndependent_col_three_iff A (Finset.mem_powersetCard.mp hI).2
          (fun i _ ↦ hne0 i) (fun i _ j _ ↦ hinj i j))
    have h28 : (((Finset.univ : Finset (Fin 7)).powersetCard 3).filter
        (fun I ↦ ∑ i ∈ I, A.col i ≠ 0)).card = 28 := by decide
    exact (h28 ▸ hcount ▸ nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A).trans
      (maxNonsingularSubmatrices_le_maxNonsingular (by omega) (by omega))

private lemma choose_le_choose_of_le_half {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ d / 2) :
    d.choose a ≤ d.choose b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : d.choose a ≤ d.choose (a + m) := ih (by omega) (by omega)
    exact h1.trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_div_four_le_pow_mul_choose_half {d : ℕ} (hd : 32 ≤ d) :
    (d.choose (d / 4) : ℝ) / (d.choose (d / 2) : ℝ) ≤ (4 / 5 : ℝ) ^ (d / 8 - 1) := by
  have hstep : ∀ m : ℕ, d / 4 + m ≤ 3 * d / 8 →
      5 ^ m * d.choose (d / 4) ≤ 4 ^ m * d.choose (d / 4 + m) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have ihm := ih (by omega)
      have hmul : 5 * ((d / 4 + m) + 1) ≤ 4 * (d - (d / 4 + m)) := by omega
      have hch := Nat.choose_succ_right_eq d (d / 4 + m)
      have hsingle : 5 * d.choose (d / 4 + m) ≤ 4 * d.choose ((d / 4 + m) + 1) :=
        Nat.le_of_mul_le_mul_right (by
          calc 5 * d.choose (d / 4 + m) * ((d / 4 + m) + 1)
              = d.choose (d / 4 + m) * (5 * ((d / 4 + m) + 1)) := by ring
            _ ≤ d.choose (d / 4 + m) * (4 * (d - (d / 4 + m))) := Nat.mul_le_mul_left _ hmul
            _ = 4 * (d.choose (d / 4 + m) * (d - (d / 4 + m))) := by ring
            _ = 4 * d.choose ((d / 4 + m) + 1) * ((d / 4 + m) + 1) := by
                rw [← hch]; ring) (Nat.succ_pos _)
      calc 5 ^ (m + 1) * d.choose (d / 4)
          = 5 * (5 ^ m * d.choose (d / 4)) := by rw [pow_succ']; ring
        _ ≤ 5 * (4 ^ m * d.choose (d / 4 + m)) := Nat.mul_le_mul_left 5 ihm
        _ ≤ 4 ^ m * (4 * d.choose ((d / 4 + m) + 1)) := by
            rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hsingle
        _ = 4 ^ (m + 1) * d.choose (d / 4 + (m + 1)) := by rw [pow_succ', Nat.add_assoc]; ring
  let m : ℕ := 3 * d / 8 - d / 4
  have hnat : 5 ^ m * d.choose (d / 4) ≤ 4 ^ m * d.choose (d / 2) :=
    (hstep m (by omega)).trans (Nat.mul_le_mul_left _ (by
      rw [show d / 4 + m = 3 * d / 8 by omega]
      exact choose_le_choose_of_le_half (by omega) le_rfl))
  have hch_pos : (0 : ℝ) < (d.choose (d / 2) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  have hreal : (d.choose (d / 4) : ℝ) / (d.choose (d / 2) : ℝ) ≤ (4 / 5 : ℝ) ^ m := by
    have hnat_r : (5 : ℝ) ^ m * (d.choose (d / 4) : ℝ) ≤ (4 : ℝ) ^ m * (d.choose (d / 2) : ℝ) := by
      exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ hch_pos (by positivity)]; linarith
  exact hreal.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

private lemma tendsto_nat_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun _ hn ↦ Nat.le_sqrt.mpr hn⟩

/-- **Asymptotic behavior of `B(d)`**: as `d → ∞`, `B(d) / choose(d, ⌊d / 2⌋)` converges to
`basisProbLim`. -/
theorem tendsto_maxNonsingular_div_choose :
    Tendsto (fun d : ℕ ↦ (maxNonsingular d : ℝ) / (d.choose (d / 2) : ℝ))
      atTop (nhds basisProbLim) := by
  let lb : ℕ → ℝ := fun d ↦ basisProb (d / 2)
  let ub : ℕ → ℝ := fun d ↦ max ((4 / 5 : ℝ) ^ (d / 8 - 1))
    (basisProb (Nat.sqrt (Nat.sqrt d)) * (1 + (Nat.sqrt d : ℝ) / ((d / 4 : ℕ) : ℝ)))
  have h_lb_tend : Tendsto lb atTop (nhds basisProbLim) :=
    tendsto_basisProb_basisProbLim.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun _ hn ↦ by omega⟩)
  have h_pow_tend : Tendsto (fun d : ℕ ↦ (4 / 5 : ℝ) ^ (d / 8 - 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨8 * (b + 1), fun _ hn ↦ by omega⟩)
  have h_err_tend : Tendsto (fun d : ℕ ↦ (Nat.sqrt d : ℝ) / ((d / 4 : ℕ) : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ ↦ (0 : ℝ)) (h := fun d ↦ (8 : ℝ) / (Nat.sqrt d : ℝ))
      tendsto_const_nhds (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp tendsto_nat_sqrt))
      (by filter_upwards [eventually_ge_atTop 16] with d _; positivity) ?_
    filter_upwards [eventually_ge_atTop 16] with d hd
    have hs_pos : (0 : ℝ) < (Nat.sqrt d : ℝ) := by
      have : 4 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by omega)
      exact_mod_cast (by omega : 0 < Nat.sqrt d)
    have hsq : (Nat.sqrt d : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast Nat.sqrt_le' d
    have hd4 : (d : ℝ) / 8 ≤ ((d / 4 : ℕ) : ℝ) := by
      have hnat_r : (d : ℝ) ≤ 8 * ((d / 4 : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : d ≤ 8 * (d / 4))
      linarith
    calc (Nat.sqrt d : ℝ) / ((d / 4 : ℕ) : ℝ) ≤ (Nat.sqrt d : ℝ) / ((d : ℝ) / 8) :=
          div_le_div_of_nonneg_left hs_pos.le (by positivity) hd4
      _ = 8 * (Nat.sqrt d : ℝ) / (d : ℝ) := by ring
      _ ≤ 8 * (Nat.sqrt d : ℝ) / ((Nat.sqrt d : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 8 / (Nat.sqrt d : ℝ) := by field_simp [hs_pos.ne']
  have h_ub_tend : Tendsto ub atTop (nhds basisProbLim) := by
    have h2 : Tendsto (fun d : ℕ ↦ basisProb (Nat.sqrt (Nat.sqrt d)) *
        (1 + (Nat.sqrt d : ℝ) / ((d / 4 : ℕ) : ℝ))) atTop (nhds (basisProbLim * (1 + 0))) :=
      (tendsto_basisProb_basisProbLim.comp (tendsto_nat_sqrt.comp tendsto_nat_sqrt)).mul
        (tendsto_const_nhds.add h_err_tend)
    have hmax_eq : max (0 : ℝ) (basisProbLim * (1 + 0)) = basisProbLim := by
      have hc : (0 : ℝ) ≤ basisProbLim :=
        (lt_trans (by norm_num : (0 : ℝ) < (0.28 : ℝ)) pointTwoEight_lt_basisProbLim).le
      simpa using max_eq_right hc
    change Tendsto ub atTop (nhds basisProbLim)
    rw [← hmax_eq]
    exact h_pow_tend.max h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb_tend h_ub_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hbp := basisProb_le_maxNonsingularSubmatrices_div_choose (by omega) (Nat.div_le_self d 2)
    have hch : (0 : ℝ) < (d.choose (d / 2) : ℝ) :=
      by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
    have hmax : (maxNonsingularSubmatrices (d / 2) d : ℝ) ≤ (maxNonsingular d : ℝ) := by
      exact_mod_cast maxNonsingularSubmatrices_le_maxNonsingular (by omega) (Nat.div_le_self d 2)
    exact hbp.trans (div_le_div_of_nonneg_right hmax hch.le)
  · filter_upwards [eventually_ge_atTop 64] with d hd
    have hch_half_pos : (0 : ℝ) < (d.choose (d / 2) : ℝ) :=
      by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
    rw [div_le_iff₀ hch_half_pos, maxNonsingular_def]
    have hub_nn : 0 ≤ ub d := le_max_of_le_left (by positivity)
    have hhalf_case : ∀ k : ℕ, 1 ≤ k → k ≤ d / 2 →
        (maxNonsingularSubmatrices k d : ℝ) ≤ ub d * (d.choose (d / 2) : ℝ) := by
      intro k hk1 hk2
      by_cases hk4 : k ≤ d / 4
      · have hB : (maxNonsingularSubmatrices k d : ℝ) ≤ (d.choose (d / 4) : ℝ) := by
          exact_mod_cast (maxNonsingularSubmatrices_le_choose k d).trans
            (choose_le_choose_of_le_half hk4 (by omega))
        calc (maxNonsingularSubmatrices k d : ℝ) ≤ (d.choose (d / 4) : ℝ) := hB
          _ ≤ (4 / 5 : ℝ) ^ (d / 8 - 1) * (d.choose (d / 2) : ℝ) :=
              (div_le_iff₀ hch_half_pos).mp (choose_div_four_le_pow_mul_choose_half (by omega))
          _ ≤ ub d * (d.choose (d / 2) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hch_half_pos.le
      · have hkd4 : d / 4 < k := Nat.lt_of_not_ge hk4
        let l : ℕ := Nat.sqrt (Nat.sqrt d)
        have hl1 : 1 ≤ l := by
          have hs := Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ d)
          exact Nat.le_sqrt.mpr (by omega)
        have hl2 : l ^ 2 ≤ Nat.sqrt d := Nat.sqrt_le' (Nat.sqrt d)
        have hl_le : l ≤ l ^ 2 := Nat.le_self_pow (by omega) l
        have hs4 : 4 * Nat.sqrt d ≤ d := Nat.mul_le_mul_right (Nat.sqrt d)
          (Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ d)) |>.trans (Nat.sqrt_le d)
        have hl2_d4 : l ^ 2 ≤ d / 4 := by omega
        have hl_lt_k : l < k := by omega
        have hp1 := maxNonsingularSubmatrices_div_choose_antitone
          (k := k) (d' := k + l) (d := d) (by omega) (by omega)
        have hp2 := maxNonsingularSubmatrices_sub_right (k := k) (d := k + l) hk1 (by omega)
        rw [Nat.add_sub_cancel_left] at hp2
        have hp3 := (maxNonsingularSubmatrices_div_choose_le (k := l) (d := k + l)
          hl1 (by omega) (by omega))
        have hrat_le : (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ) ≤
            basisProb l * (1 + (l : ℝ) ^ 2 / (k : ℝ)) := by
          calc _ ≤ (maxNonsingularSubmatrices k (k + l) : ℝ) / ((k + l).choose k : ℝ) := hp1
            _ = (maxNonsingularSubmatrices l (k + l) : ℝ) / ((k + l).choose l : ℝ) := by
                rw [hp2, Nat.choose_symm_add]
            _ ≤ basisProb l * (1 + (l : ℝ) ^ 2 / (((k + l : ℕ) : ℝ) - (l : ℝ))) :=
                hp3.2.1.trans hp3.2.2
            _ = basisProb l * (1 + (l : ℝ) ^ 2 / (k : ℝ)) := by congr 2; push_cast; ring
        have herr_le : (l : ℝ) ^ 2 / (k : ℝ) ≤ (Nat.sqrt d : ℝ) / ((d / 4 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hl2)
            (by exact_mod_cast (by omega : 0 < d / 4)) (by exact_mod_cast hkd4.le)
        have hub_r : basisProb l * (1 + (l : ℝ) ^ 2 / (k : ℝ)) ≤ ub d :=
          (mul_le_mul_of_nonneg_left (by linarith) (basisProb_pos hl1).le).trans (le_max_right _ _)
        have hchk_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        have hchk_le : (d.choose k : ℝ) ≤ (d.choose (d / 2) : ℝ) :=
          by exact_mod_cast choose_le_choose_of_le_half hk2 le_rfl
        exact ((div_le_iff₀ hchk_pos).mp (hrat_le.trans hub_r)).trans
          (mul_le_mul_of_nonneg_left hchk_le hub_nn)
    obtain ⟨k0, hk0, hmax_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 d)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun k ↦ maxNonsingularSubmatrices k d)
    rw [hmax_eq]
    rw [Finset.mem_Icc] at hk0
    by_cases hkd : k0 = d
    · subst hkd
      have h1r : (maxNonsingularSubmatrices k0 k0 : ℝ) ≤
          (maxNonsingularSubmatrices 1 k0 : ℝ) := by
        exact_mod_cast (maxNonsingularSubmatrices_le_choose k0 k0).trans
          (by rw [maxNonsingularSubmatrices_one]; simp [hk0.1])
      exact h1r.trans (hhalf_case 1 le_rfl (by omega))
    · by_cases hk_half : k0 ≤ d / 2
      · exact hhalf_case k0 hk0.1 hk_half
      · rw [maxNonsingularSubmatrices_sub_right hk0.1 (lt_of_le_of_ne hk0.2 hkd)]
        exact hhalf_case (d - k0) (by omega) (by omega)

/-- Asymptotic form `B(d) = (c + o(1)) * choose(d, ⌊d / 2⌋)`. -/
theorem maxNonsingular_sub_mul_choose_isLittleO :
    (fun d : ℕ ↦ (maxNonsingular d : ℝ) - basisProbLim * (d.choose (d / 2) : ℝ)) =o[atTop]
      (fun d : ℕ ↦ (d.choose (d / 2) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto (fun d : ℕ ↦ (maxNonsingular d : ℝ) / (d.choose (d / 2) : ℝ) -
        basisProbLim) atTop (nhds 0) := by
      simpa using tendsto_maxNonsingular_div_choose.sub (tendsto_const_nhds (x := basisProbLim))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d _
    have hch : (d.choose (d / 2) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (Nat.div_le_self d 2)).ne'
    field_simp [hch]
  · filter_upwards [eventually_ge_atTop 1] with d _ h0
    have hch : (d.choose (d / 2) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (Nat.div_le_self d 2)).ne'
    exact absurd h0 hch

end MaxNonsingular

end Papers.arxiv_2403_16319

