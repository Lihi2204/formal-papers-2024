module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Logic.Relation

/-!
# Matrix Irreducibility and Irreducible Diagonal Dominance

This module formalizes the irreducibility and diagonal-dominance theorems from Section 2 of
`arXiv:2406.06922v1`:

1. **Permutation-irreducible matrices and strong connectivity**: `IsPermIrreducible`, equivalence
   with non-similarity via a permutation to a block upper triangular matrix with two nonempty
   blocks, strong connectivity of `Matrix.OffDiagAdj`, irreducibility of connected graph
   adjacency matrices, and Horn–Johnson's criterion $(I + |S|)^{n - 1} > 0$ entrywise.
2. **Irreducibly diagonally dominant Hermitian matrices**: `IsIrreduciblyDiagDominant` and
   Horn–Johnson's positive-definiteness theorem.

## Main declarations

- `IsPermIrreducible`, `isPermIrreducible_def`, `isPermIrreducible_iff`,
  `isPermIrreducible_iff_not_exists_perm_blockUpperTriangular`,
  `isPermIrreducible_offDiagAdj_stronglyConnected`,
  `isPermIrreducible_iff_offDiagAdj_stronglyConnected`,
  `isPermIrreducible_iff_one_add_abs_pow_pos`,
  `connected_isPermIrreducible_adjMatrix`.
- `IsIrreduciblyDiagDominant`, `isIrreduciblyDiagDominant_def`,
  `isIrreduciblyDiagDominant_iff`,
  `isStrictlyRowDiagDominant_isIrreduciblyDiagDominant`,
  `posDef_of_isIrreduciblyDiagDominant`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Section 2:
- `\label{th2.4}`: `IsPermIrreducible`,
  `isPermIrreducible_iff_not_exists_perm_blockUpperTriangular`,
  `isPermIrreducible_iff_one_add_abs_pow_pos`,
  `connected_isPermIrreducible_adjMatrix`.
- `\label{th2.5}`: `IsIrreduciblyDiagDominant`,
  `posDef_of_isIrreduciblyDiagDominant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Matrix

/-! ### 1. Permutation-Irreducible Matrices and Strong Connectivity -/

section PermIrreducible

universe u v

variable {n R : Type*}

/-- A square matrix `S : Matrix n n R` is **permutation-irreducible** (reducible-cut-free) if there
is no nonempty proper subset `I ⊆ n` such that `S i j = 0` for all `i ∈ I` and `j ∉ I`. For finite
matrices, this is equivalent to not being permutation-similar to a block upper triangular matrix
with two nonempty diagonal blocks. -/
def IsPermIrreducible [Zero R] (S : Matrix n n R) : Prop :=
  ¬ ∃ I : Set n, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∀ i ∈ I, ∀ j ∉ I, S i j = 0

/-- Definitional unfolding of `IsPermIrreducible`. -/
theorem isPermIrreducible_def [Zero R] (S : Matrix n n R) :
    IsPermIrreducible S ↔
      ¬ ∃ I : Set n, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∀ i ∈ I, ∀ j ∉ I, S i j = 0 := by
  exact Iff.rfl

/-- Characterization of `IsPermIrreducible` as the absence of a zero-outgoing cut. -/
@[grind =]
theorem isPermIrreducible_iff [Zero R] {S : Matrix n n R} :
    IsPermIrreducible S ↔
      ¬ ∃ I : Set n, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∀ i ∈ I, ∀ j ∉ I, S i j = 0 := by
  exact Iff.rfl

/-- `IsPermIrreducible S` holds if and only if `S` is not permutation-reindexed (i.e. not similar
via a permutation) to a `2 × 2` block upper triangular matrix `fromBlocks A B 0 D` with two
nonempty blocks. -/
theorem isPermIrreducible_iff_not_exists_perm_blockUpperTriangular {n : Type u} {R : Type v}
    [Zero R] {S : Matrix n n R} :
    IsPermIrreducible S ↔
      ¬ ∃ (p q : Type u) (_ : Nonempty p) (_ : Nonempty q) (e : p ⊕ q ≃ n)
          (A : Matrix p p R) (B : Matrix p q R) (D : Matrix q q R),
          S.submatrix e e = fromBlocks A B 0 D := by
  rw [isPermIrreducible_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨I, hI, hIc, hzero⟩
    classical
    let p : Type u := {x : n // x ∈ Iᶜ}
    let q : Type u := {x : n // x ∈ I}
    have hp : Nonempty p := by obtain ⟨x, hx⟩ := hIc; exact ⟨⟨x, hx⟩⟩
    have hq : Nonempty q := by obtain ⟨x, hx⟩ := hI; exact ⟨⟨x, hx⟩⟩
    let e : p ⊕ q ≃ n :=
      (Equiv.sumComm p q).trans (Equiv.Set.sumCompl I)
    refine ⟨p, q, hp, hq, e,
      S.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
      S.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
      S.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr), ?_⟩
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => rfl
      | inr j => rfl
    | inr i =>
      cases y with
      | inl j =>
        simp only [submatrix_apply, fromBlocks_apply₂₁]
        exact hzero i.1 i.2 j.1 j.2
      | inr j => rfl
  · rintro ⟨p, q, ⟨p₀⟩, ⟨q₀⟩, e, A, B, D, hblk⟩
    refine ⟨Set.range (e ∘ Sum.inr), ⟨e (Sum.inr q₀), q₀, rfl⟩,
      ⟨e (Sum.inl p₀), ?_⟩, ?_⟩
    · rintro ⟨q₁, hq₁⟩
      exact Sum.inr_ne_inl (e.injective hq₁)
    · rintro _ ⟨q₁, rfl⟩ j hj
      have hj_inl : ∃ p₁ : p, e (Sum.inl p₁) = j := by
        cases h : e.symm j with
        | inl p₁ => exact ⟨p₁, by simpa [h] using e.apply_symm_apply j⟩
        | inr q₂ =>
          exfalso
          exact hj ⟨q₂, by simpa [h] using e.apply_symm_apply j⟩
      obtain ⟨p₁, rfl⟩ := hj_inl
      have h21 := congrFun (congrFun hblk (Sum.inr q₁)) (Sum.inl p₁)
      simpa only [submatrix_apply, Function.comp_apply, fromBlocks_apply₂₁,
        Matrix.zero_apply] using h21

/-- Permutation irreducibility is equivalent to strong connectivity of the directed off-diagonal
support relation `Matrix.OffDiagAdj`. -/
theorem isPermIrreducible_iff_offDiagAdj_stronglyConnected [Zero R] {S : Matrix n n R} :
    IsPermIrreducible S ↔ ∀ i j : n, Relation.ReflTransGen S.OffDiagAdj i j := by
  rw [Relation.forall_reflTransGen_iff, isPermIrreducible_iff]
  constructor
  · intro hirr s hs hs_ne
    have hsc : sᶜ.Nonempty := Set.nonempty_compl.mpr hs_ne
    by_contra hnone
    push Not at hnone
    refine hirr ⟨s, hs, hsc, fun i hi j hj ↦ ?_⟩
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hnot := hnone i hi j hj
    rw [offDiagAdj_iff] at hnot
    push Not at hnot
    exact hnot hij
  · rintro hconn ⟨I, hI, hIc, hzero⟩
    have hI_ne : I ≠ Set.univ := Set.nonempty_compl.mp hIc
    obtain ⟨i, hi, j, hj, hadj⟩ := hconn I hI hI_ne
    exact hadj.2 (hzero i hi j hj)

/-- Every permutation-irreducible matrix has strongly connected off-diagonal support relation
`Matrix.OffDiagAdj`. -/
theorem isPermIrreducible_offDiagAdj_stronglyConnected [Zero R] {S : Matrix n n R}
    (hS : IsPermIrreducible S) : ∀ i j : n, Relation.ReflTransGen S.OffDiagAdj i j :=
  isPermIrreducible_iff_offDiagAdj_stronglyConnected.mp hS

section RealPowerCharacterization

private lemma reflTransGen_exists_chain_length_lt_card [Fintype n] {r : n → n → Prop} {i j : n}
    (h : Relation.ReflTransGen r i j) :
    ∃ (k : ℕ) (f : Fin (k + 1) → n),
      k < Fintype.card n ∧ f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j ∧
        ∀ m : Fin k, r (f m.castSucc) (f m.succ) := by
  have hex : ∃ (k : ℕ) (f : Fin (k + 1) → n),
      f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j ∧
        ∀ m : Fin k, r (f m.castSucc) (f m.succ) := by
    induction h with
    | refl =>
      exact ⟨0, fun _ ↦ i, rfl, rfl, fun m ↦ Fin.elim0 m⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, f, hf0, hfk, hstep⟩ := ih
      refine ⟨k + 1, Fin.snoc f c, ?_, ?_, fun m ↦ ?_⟩
      · simpa [Fin.snoc] using hf0
      · exact Fin.snoc_last (α := fun _ ↦ n) c f
      · refine Fin.lastCases ?_ (fun m' ↦ ?_) m
        · have h1 : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
          have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
          simpa [Fin.last, hfk] using hbc
        · have h1 : m'.castSucc.castSucc = (m'.castSucc).castSucc := rfl
          have h2 : m'.castSucc.succ = (m'.succ).castSucc := rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep m'
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ f : Fin (k + 1) → n, f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j ∧
      ∀ m : Fin k, r (f m.castSucc) (f m.succ)
  have hP : ∃ k, P k := hex
  let k := Nat.find hP
  obtain ⟨f, hf0, hfk, hstep⟩ := Nat.find_spec hP
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let k' : ℕ := k - (b.val - a.val)
    have hk'_lt : k' < k := by omega
    let g : Fin (k' + 1) → n := fun t ↦
      if ht : t.val ≤ a.val then f ⟨t.val, by omega⟩
      else f ⟨t.val + (b.val - a.val), by omega⟩
    have hg0 : g 0 = i := by
      simp only [g, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact hf0
    have hgk' : g ⟨k', Nat.lt_succ_self k'⟩ = j := by
      by_cases hka : k' ≤ a.val
      · have hkb : b.val = k := by omega
        have hka_eq : k' = a.val := by omega
        have hgv : g ⟨k', Nat.lt_succ_self k'⟩ = f ⟨k', by omega⟩ := dite_eq_left hka
        rw [hgv]
        have ha_eq : (⟨k', by omega⟩ : Fin (k + 1)) = a := Fin.ext hka_eq
        have hb_eq : b = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hkb
        rw [ha_eq, hab, hb_eq, hfk]
      · have hgv : g ⟨k', Nat.lt_succ_self k'⟩ = f ⟨k' + (b.val - a.val), by omega⟩ :=
          dite_eq_right hka
        rw [hgv]
        have hsum : k' + (b.val - a.val) = k := by omega
        have heq : (⟨k' + (b.val - a.val), by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
          Fin.ext hsum
        rw [heq, hfk]
    have hgstep : ∀ m : Fin k', r (g m.castSucc) (g m.succ) := fun m ↦ by
      by_cases hm1 : m.val < a.val
      · have hm_le : m.val ≤ a.val := le_of_lt hm1
        have hm1_le : m.val + 1 ≤ a.val := hm1
        simp only [g, Fin.val_castSucc, Fin.val_succ, hm_le, hm1_le, ↓reduceDIte]
        exact hstep ⟨m.val, by omega⟩
      · by_cases hm2 : m.val = a.val
        · have hm_le : m.val ≤ a.val := le_of_eq hm2
          have hm1_not : ¬ m.val + 1 ≤ a.val := by omega
          simp only [g, Fin.val_castSucc, Fin.val_succ, hm_le, hm1_not, ↓reduceDIte]
          have hleft : f ⟨m.val, by omega⟩ = f (⟨b.val, by omega⟩ : Fin k).castSucc := by
            have h1 : (⟨m.val, by omega⟩ : Fin (k + 1)) = a := Fin.ext hm2
            have h2 : b = (⟨b.val, by omega⟩ : Fin k).castSucc := Fin.ext rfl
            exact (congrArg f h1).trans (hab.trans (congrArg f h2))
          have hright : f ⟨m.val + 1 + (b.val - a.val), by omega⟩ =
              f (⟨b.val, by omega⟩ : Fin k).succ := by
            congr 1
            exact Fin.ext (by dsimp; omega)
          rw [hleft, hright]
          exact hstep ⟨b.val, by omega⟩
        · have hm_not : ¬ m.val ≤ a.val := by omega
          have hm1_not : ¬ m.val + 1 ≤ a.val := by omega
          simp only [g, Fin.val_castSucc, Fin.val_succ, hm_not, hm1_not, ↓reduceDIte]
          have hstep_b := hstep ⟨m.val + (b.val - a.val), by omega⟩
          have hleft : (⟨m.val + (b.val - a.val), by omega⟩ : Fin (k + 1)) =
              (⟨m.val + (b.val - a.val), by omega⟩ : Fin k).castSucc := Fin.ext rfl
          have hright : (⟨m.val + 1 + (b.val - a.val), by omega⟩ : Fin (k + 1)) =
              (⟨m.val + (b.val - a.val), by omega⟩ : Fin k).succ := Fin.ext (by dsimp; omega)
          rw [hleft, hright]
          exact hstep_b
    exact Nat.find_min hP hk'_lt ⟨g, hg0, hgk', hgstep⟩
  have hcard : k + 1 ≤ Fintype.card n := by
    have hle := Fintype.card_le_of_injective f hinj
    rwa [Fintype.card_fin] at hle
  exact ⟨k, f, by omega, hf0, hfk, hstep⟩

private lemma one_add_abs_nonneg [DecidableEq n] (S : Matrix n n ℝ) (i j : n) :
    0 ≤ ((1 : Matrix n n ℝ) + S.map abs) i j := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.map_apply]
  split_ifs
  · linarith [abs_nonneg (S i j)]
  · linarith [abs_nonneg (S i j)]

private lemma one_add_abs_diag_pos [DecidableEq n] (S : Matrix n n ℝ) (i : n) :
    0 < ((1 : Matrix n n ℝ) + S.map abs) i i := by
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.map_apply]
  linarith [abs_nonneg (S i i)]

variable [Fintype n] [DecidableEq n]

private lemma one_add_abs_pow_nonneg (S : Matrix n n ℝ) (k : ℕ) (i j : n) :
    0 ≤ (((1 : Matrix n n ℝ) + S.map abs) ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (one_add_abs_nonneg S l j)

private lemma one_add_abs_pow_pos_of_chain (S : Matrix n n ℝ) {k : ℕ}
    {f : Fin (k + 1) → n} (hstep : ∀ m : Fin k, 0 < ((1 : Matrix n n ℝ) + S.map abs)
      (f m.castSucc) (f m.succ)) :
    0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) (f 0) (f ⟨k, Nat.lt_succ_self k⟩) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
    rw [h0, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ k ih =>
    let f' : Fin (k + 1) → n := fun t ↦ f t.castSucc
    have hprev : 0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) (f 0) (f ⟨k, by omega⟩) :=
      ih (f := f') fun m ↦ hstep m.castSucc
    have hlast : 0 < ((1 : Matrix n n ℝ) + S.map abs) (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩) := by
      simpa [Fin.castSucc, Fin.succ] using hstep ⟨k, Nat.lt_succ_self k⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun l _ ↦ mul_nonneg (one_add_abs_pow_nonneg S k (f 0) l) (one_add_abs_nonneg S l _))
      ⟨f ⟨k, by omega⟩, Finset.mem_univ _, mul_pos hprev hlast⟩

private lemma one_add_abs_pow_pos_mono (S : Matrix n n ℝ) {k m : ℕ} (hkm : k ≤ m) {i j : n}
    (hk : 0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) i j) :
    0 < (((1 : Matrix n n ℝ) + S.map abs) ^ m) i j := by
  induction hkm with
  | refl => exact hk
  | @step m _ ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun l _ ↦ mul_nonneg (one_add_abs_pow_nonneg S m i l) (one_add_abs_nonneg S l j))
      ⟨j, Finset.mem_univ j, mul_pos ih (one_add_abs_diag_pos S j)⟩

private lemma reflTransGen_offDiagAdj_of_one_add_abs_pow_pos (S : Matrix n n ℝ) {k : ℕ}
    {i j : n} (hpos : 0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) i j) :
    Relation.ReflTransGen S.OffDiagAdj i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply] at hpos
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · simp [hij] at hpos
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hpos
    have hterm : ∃ l ∈ (Finset.univ : Finset n),
        0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) i l *
          ((1 : Matrix n n ℝ) + S.map abs) l j :=
      (Finset.sum_pos_iff_of_nonneg fun l _ ↦
        mul_nonneg (one_add_abs_pow_nonneg S k i l) (one_add_abs_nonneg S l j)).mp hpos
    obtain ⟨l, -, hl_pos⟩ := hterm
    have h1_pos : 0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) i l := by
      by_contra h1
      have h10 : (((1 : Matrix n n ℝ) + S.map abs) ^ k) i l = 0 :=
        le_antisymm (not_lt.mp h1) (one_add_abs_pow_nonneg S k i l)
      rw [h10, zero_mul] at hl_pos
      exact lt_irrefl 0 hl_pos
    have h2_pos : 0 < ((1 : Matrix n n ℝ) + S.map abs) l j := by
      by_contra h2
      have h20 : ((1 : Matrix n n ℝ) + S.map abs) l j = 0 :=
        le_antisymm (not_lt.mp h2) (one_add_abs_nonneg S l j)
      rw [h20, mul_zero] at hl_pos
      exact lt_irrefl 0 hl_pos
    have hil : Relation.ReflTransGen S.OffDiagAdj i l := ih h1_pos
    by_cases hlj : l = j
    · subst hlj; exact hil
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hlj, zero_add, Matrix.map_apply] at h2_pos
      exact hil.tail ⟨hlj, abs_pos.mp h2_pos⟩

/-- **Horn–Johnson irreducibility criterion**: a finite real square matrix `S` is
permutation-irreducible if and only if every entry of `(I + |S|) ^ (n - 1)` is strictly
positive. -/
theorem isPermIrreducible_iff_one_add_abs_pow_pos (S : Matrix n n ℝ) :
    IsPermIrreducible S ↔
      ∀ i j : n, 0 < (((1 : Matrix n n ℝ) + S.map abs) ^ (Fintype.card n - 1)) i j := by
  rw [isPermIrreducible_iff_offDiagAdj_stronglyConnected]
  constructor
  · intro hconn i j
    obtain ⟨k, f, hk_lt, hf0, hfk, hstep⟩ := reflTransGen_exists_chain_length_lt_card (hconn i j)
    have hchain : 0 < (((1 : Matrix n n ℝ) + S.map abs) ^ k) (f 0) (f ⟨k, Nat.lt_succ_self k⟩) :=
      one_add_abs_pow_pos_of_chain S fun m ↦ by
        have hadj := hstep m
        simp only [Matrix.add_apply, Matrix.one_apply_ne hadj.1, zero_add, Matrix.map_apply]
        exact abs_pos.mpr hadj.2
    rw [hf0, hfk] at hchain
    exact one_add_abs_pow_pos_mono S (Nat.le_sub_one_of_lt hk_lt) hchain
  · intro hpos i j
    exact reflTransGen_offDiagAdj_of_one_add_abs_pow_pos S (hpos i j)

end RealPowerCharacterization

/-- The adjacency matrix of a connected simple graph over any nontrivial ring with `0` and `1` is
permutation-irreducible. -/
theorem connected_isPermIrreducible_adjMatrix {V R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    IsPermIrreducible (G.adjMatrix R) := by
  rw [isPermIrreducible_iff_offDiagAdj_stronglyConnected]
  intro u v
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hab _ ih =>
    refine Relation.ReflTransGen.head ?_ ih
    refine ⟨G.ne_of_adj hab, ?_⟩
    simp [adjMatrix_apply, hab, NeZero.ne]

end PermIrreducible

/-! ### 2. Irreducibly Diagonally Dominant Hermitian Matrices -/

section IrreduciblyDiagDominant

open scoped ComplexOrder

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- A square matrix `S : Matrix n n 𝕜` is **irreducibly diagonally dominant** if it is
permutation-irreducible, weakly row diagonally dominant, and (when `n` is nonempty) has at least
one strictly dominant row. -/
def IsIrreduciblyDiagDominant [Norm 𝕜] [Zero 𝕜] (S : Matrix n n 𝕜) : Prop :=
  IsPermIrreducible S ∧ S.IsRowDiagDominant ∧ (IsEmpty n ∨ ∃ k : n, S.offDiagRowSum k < ‖S k k‖)

/-- Definitional unfolding of `IsIrreduciblyDiagDominant`. -/
theorem isIrreduciblyDiagDominant_def [Norm 𝕜] [Zero 𝕜] (S : Matrix n n 𝕜) :
    IsIrreduciblyDiagDominant S ↔
      IsPermIrreducible S ∧ S.IsRowDiagDominant ∧
        (IsEmpty n ∨ ∃ k : n, S.offDiagRowSum k < ‖S k k‖) := by
  exact Iff.rfl

/-- Characterization of `IsIrreduciblyDiagDominant`. -/
@[grind =]
theorem isIrreduciblyDiagDominant_iff [Norm 𝕜] [Zero 𝕜] {S : Matrix n n 𝕜} :
    IsIrreduciblyDiagDominant S ↔
      IsPermIrreducible S ∧ S.IsRowDiagDominant ∧
        (IsEmpty n ∨ ∃ k : n, S.offDiagRowSum k < ‖S k k‖) := by
  exact Iff.rfl

/-- Every permutation-irreducible strictly row diagonally dominant matrix is irreducibly diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_isIrreduciblyDiagDominant [Norm 𝕜] [Zero 𝕜] {S : Matrix n n 𝕜}
    (hstrict : S.IsStrictlyRowDiagDominant) (hirr : IsPermIrreducible S) :
    IsIrreduciblyDiagDominant S := by
  refine ⟨hirr, hstrict.isRowDiagDominant, ?_⟩
  rcases isEmpty_or_nonempty n with hE | hne
  · exact Or.inl hE
  · obtain ⟨k⟩ := hne
    exact Or.inr ⟨k, hstrict k⟩

/-- **Horn–Johnson positive-definiteness criterion**: if `S : Matrix n n 𝕜` over `[RCLike 𝕜]` is
Hermitian, irreducibly diagonally dominant, and has strictly positive main diagonal real parts,
then `S` is positive definite. -/
theorem posDef_of_isIrreduciblyDiagDominant [RCLike 𝕜] {S : Matrix n n 𝕜}
    (hS : S.IsHermitian) (hdom : IsIrreduciblyDiagDominant S)
    (hdiag : ∀ i : n, 0 < RCLike.re (S i i)) : S.PosDef :=
  hS.posDef_of_isRowDiagDominant_of_stronglyConnected
    (fun i ↦ (hdiag i).le) hdom.2.1 (isPermIrreducible_offDiagAdj_stronglyConnected hdom.1)
    hdom.2.2

end IrreduciblyDiagDominant

end Papers.arxiv_2406_06922
