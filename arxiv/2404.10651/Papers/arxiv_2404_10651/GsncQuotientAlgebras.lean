module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Quotient-Algebra and Matrix-Subring Isomorphisms (Parts (i) and (ii))

This module defines the structured upper-triangular matrix subrings $\mathrm{T}_{n,m}(R)$,
$\mathrm{S}_{n,m}(R)$, and $\mathrm{U}_n(R)$ together with the quotient algebras
$\mathrm{A}_{n,m}(R)$ and $\mathrm{B}_{n,m}(R)$, and formalizes Lemma 4.28(i)–(ii) of Peter
Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose Non-Invertible Elements
are Strongly Nil-Clean* (`arXiv:2404.10651v1`), over an arbitrary associative unital ring $R$.

## Main declarations

- `Papers.arxiv_2404_10651.BlockToeplitzPairSubring`: the block-Toeplitz subring
  $\mathrm{T}_{n,m}(R) \subseteq \mathrm{T}_{n+m}(R)$.
- `Papers.arxiv_2404_10651.WangUpperSubring`: Wang's matrix subring
  $\mathrm{S}_{n,m}(R) \subseteq \mathrm{T}_{n+m-1}(R)$ with an $n \times n$ upper-left Toeplitz
  block and an $m \times m$ lower-right Toeplitz block.
- `Papers.arxiv_2404_10651.AlternatingUpperSubring`: the alternating-superdiagonal matrix
  subring $\mathrm{U}_n(R) \subseteq \mathrm{T}_n(R)$.
- `Papers.arxiv_2404_10651.CommNilQuotient`: $\mathrm{A}_{n,m}(R) = R[x, y \mid x^n = xy =
  y^m = 0]$, modeled via `Polynomial (Polynomial R)`.
- `Papers.arxiv_2404_10651.FreeNilQuotient`: $\mathrm{B}_{n,m}(R) = R\langle x, y \mid x^n =
  xy = y^m = 0 \rangle$, modeled via `MonoidAlgebra R (FreeMonoid (Fin 2))`.
- `Papers.arxiv_2404_10651.commNilQuotientRingEquiv`: ring isomorphism
  $\mathrm{A}_{n,m}(R) \cong \mathrm{T}_{n,m}(R)$ for $n, m \ge 1$ (`\label{lem3.27}`(i)).
- `Papers.arxiv_2404_10651.freeNilQuotientRingEquiv`: repaired ring isomorphism
  $\mathrm{B}_{n,m}(R) \cong \mathrm{S}_{m,n}(R)$ for $n, m \ge 1$ (`\label{lem3.27}`(ii)).
- `Papers.arxiv_2404_10651.lem3_27_ii_counterexample_zmod2_2_3`: counterexample showing
  $\mathrm{B}_{2,3}(\mathbb{Z}_2) \not\cong \mathrm{S}_{2,3}(\mathbb{Z}_2)$.

## Source correspondence

- Section 4, Lemma 4.28 (`\label{lem3.27}`, `main.tex:990–1045`): parts (i) and (ii).
  Part (iii), Example 4.29, and Example 4.30 are proved in
  `Papers/arxiv_2404_10651/GsncAlternatingQuotients.lean`.

## Formalization notes

- **Lemma 4.28(ii) (`\label{lem3.27}`, `main.tex:945–953, 995, 1034–1043`, `arXiv:2404.10651v1`)**:
  In `main.tex:945–953`, Wang's matrix subring $\mathrm{S}_{n,m}(R) \subseteq \mathrm{T}_{n+m-1}(R)$
  is defined with an $n \times n$ upper-left Toeplitz block and an $m \times m$ lower-right
  Toeplitz block. Lemma 4.28(ii) (`main.tex:995`) states $\mathrm{B}_{n,m}(R) \cong
  \mathrm{S}_{n,m}(R)$, whereas the proof (`main.tex:1034–1043`) maps $\mathrm{B}_{n,m}(R)$ onto
  matrices with an $m \times m$ upper-left Toeplitz block and an $n \times n$ lower-right Toeplitz
  block, i.e. $\mathrm{S}_{m,n}(R)$. The literal statement fails when $n \neq m$: for
  $R = \mathbb{Z}_2$, $n = 2$, $m = 3$, the right annihilator of the nilpotent radical has size $8$
  in $\mathrm{S}_{2,3}(\mathbb{Z}_2)$ versus $4$ in $\mathrm{S}_{3,2}(\mathbb{Z}_2)$, so
  $\mathrm{B}_{2,3}(\mathbb{Z}_2) \not\cong \mathrm{S}_{2,3}(\mathbb{Z}_2)$
  (`Papers.arxiv_2404_10651.lem3_27_ii_counterexample_zmod2_2_3`). The sharp repaired isomorphism
  $\mathrm{B}_{n,m}(R) \cong \mathrm{S}_{m,n}(R)$ for all $n, m \ge 1$ is proved in
  `Papers.arxiv_2404_10651.freeNilQuotientRingEquiv`.
-/

public section

namespace Papers.arxiv_2404_10651

universe u

section MatrixHelpers

/-- Multiplying a scalar matrix $r \cdot I_N$ on the left scales every entry of $M$ on the left
by $r$. -/
private lemma smul_one_mul_apply {N : ℕ} {R : Type u} [Ring R] (r : R)
    (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    ((r • (1 : Matrix (Fin N) (Fin N) R)) * M) i j = r * M i j := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]

/-- A sum over `Finset.Ioo a b` of a Kronecker-delta term `if d = k then f d else 0`. -/
lemma sum_Ioo_ite {α : Type*} [AddCommMonoid α] (a b k : ℕ) (f : ℕ → α) :
    (∑ d ∈ Finset.Ioo a b, if d = k then f d else 0) = if a < k ∧ k < b then f k else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun d _ hd ↦ ite_eq_right hd)
      (fun hnot ↦ False.elim (hnot (Finset.mem_Ioo.mpr hk)))]; exact ite_eq_left rfl
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have : d ≠ k := fun h ↦ hk (h ▸ Finset.mem_Ioo.mp hd); exact ite_eq_right this

/-- Superdiagonal unit block matrix supported on `[lo, hi)`. -/
private def superdiagBlock (N : ℕ) (R : Type u) [Ring R] (lo hi : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if lo ≤ i.val ∧ i.val + 1 = j.val ∧ j.val < hi then 1 else 0

@[simp]
private lemma superdiagBlock_apply {N : ℕ} {R : Type u} [Ring R] (lo hi : ℕ) (i j : Fin N) :
    superdiagBlock N R lo hi i j =
      if lo ≤ i.val ∧ i.val + 1 = j.val ∧ j.val < hi then 1 else 0 := rfl

private lemma superdiagBlock_zero_or_one {N : ℕ} {R : Type u} [Ring R] (lo hi : ℕ)
    (i j : Fin N) :
    superdiagBlock N R lo hi i j = 0 ∨ superdiagBlock N R lo hi i j = 1 := by
  rw [superdiagBlock_apply]; split_ifs <;> simp

private lemma superdiagBlock_pow {N : ℕ} {R : Type u} [Ring R] (lo hi d : ℕ) (hd : 1 ≤ d) :
    superdiagBlock N R lo hi ^ d =
      Matrix.of fun i j : Fin N ↦
        if lo ≤ i.val ∧ i.val + d = j.val ∧ j.val < hi then 1 else 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · ext i j; simp [superdiagBlock_apply]
    · ext i j; rw [pow_succ, ih hdpos, Matrix.mul_apply]
      by_cases hcond : lo ≤ i.val ∧ i.val + (d + 1) = j.val ∧ j.val < hi
      · let k₀ : Fin N := ⟨i.val + d, by have := j.isLt; omega⟩
        rw [Finset.sum_eq_single k₀]
        · simp [k₀, superdiagBlock_apply, hcond.1, hcond.2.1, hcond.2.2,
            show i.val + d < hi by omega, show lo ≤ i.val + d by omega]; omega
        · intro k _ hk; have : k.val ≠ i.val + d := fun h ↦ hk (Fin.ext h)
          simp [superdiagBlock_apply]; omega
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
      · simp only [Matrix.of_apply, hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [superdiagBlock_apply]; omega

/-- The product of two upper-triangular matrices is upper-triangular. -/
private lemma upper_mul_lower_zero {N : ℕ} {R : Type u} [Ring R] (A B : Matrix (Fin N) (Fin N) R)
    (hA : ∀ i j : Fin N, j < i → A i j = 0) (hB : ∀ i j : Fin N, j < i → B i j = 0)
    {i j : Fin N} (hij : j < i) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : k < i
  · rw [hA i k hik, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij (not_lt.mp hik)), mul_zero]

/-- The product of two upper-triangular matrices with equal diagonal entries again has equal
diagonal entries. -/
private lemma upper_mul_diag_eq {N : ℕ} {R : Type u} [Ring R] (A B : Matrix (Fin N) (Fin N) R)
    (hA : ∀ i j : Fin N, j < i → A i j = 0) (hB : ∀ i j : Fin N, j < i → B i j = 0)
    (hAd : ∀ i j : Fin N, A i i = A j j) (hBd : ∀ i j : Fin N, B i i = B j j)
    (i j : Fin N) : (A * B) i i = (A * B) j j := by
  have hd : ∀ l : Fin N, (A * B) l l = A l l * B l l := fun l ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · intro k _ hkl; rcases lt_or_gt_of_ne hkl with hlt | hgt
      · rw [hA l k hlt, zero_mul]
      · rw [hB k l hgt, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ l))
  rw [hd i, hd j, hAd i j, hBd i j]

/-- Superdiagonal Toeplitz invariance under multiplication of upper-triangular matrices. -/
private lemma upper_mul_toeplitz {N : ℕ} {R : Type u} [Ring R] (A B : Matrix (Fin N) (Fin N) R)
    (hA : ∀ i j : Fin N, j < i → A i j = 0) (hB : ∀ i j : Fin N, j < i → B i j = 0)
    {i₁ j₁ i₂ j₂ : Fin N} (h1 : i₁.val ≤ j₁.val) (h2 : i₂.val ≤ j₂.val)
    (hd : j₁.val - i₁.val = j₂.val - i₂.val)
    (hmatch : ∀ (k : Fin N) (hk1 : i₁.val ≤ k.val) (hk2 : k.val ≤ j₁.val),
      A i₁ k = A i₂ ⟨i₂.val + (k.val - i₁.val),
        by have := j₂.isLt; have := h1; have := h2; have := hd; have := hk2; omega⟩ ∧
      B k j₁ = B ⟨i₂.val + (k.val - i₁.val),
        by have := j₂.isLt; have := h1; have := h2; have := hd; have := hk2; omega⟩ j₂) :
    (A * B) i₁ j₁ = (A * B) i₂ j₂ := by
  have hN : 0 < N := by have := j₂.isLt; omega
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i₁ j₁)) (fun k _ hk ↦ by
      simp only [Finset.mem_Icc, Fin.le_def, not_and_or, not_le] at hk
      rcases hk with hik | hkj
      · rw [hA i₁ k (Fin.lt_def.mpr hik), zero_mul]
      · rw [hB k j₁ (Fin.lt_def.mpr hkj), mul_zero]),
    ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i₂ j₂)) (fun k _ hk ↦ by
      simp only [Finset.mem_Icc, Fin.le_def, not_and_or, not_le] at hk
      rcases hk with hik | hkj
      · rw [hA i₂ k (Fin.lt_def.mpr hik), zero_mul]
      · rw [hB k j₂ (Fin.lt_def.mpr hkj), mul_zero])]
  refine Finset.sum_nbij'
    (fun k : Fin N ↦ ⟨min (i₂.val + (k.val - i₁.val)) (N - 1), by omega⟩)
    (fun k : Fin N ↦ ⟨min (i₁.val + (k.val - i₂.val)) (N - 1), by omega⟩)
    (fun k hk ↦ by have hj2 := j₂.isLt; simp only [Finset.mem_Icc, Fin.le_def] at hk ⊢; omega)
    (fun k hk ↦ by have hj1 := j₁.isLt; simp only [Finset.mem_Icc, Fin.le_def] at hk ⊢; omega)
    (fun k hk ↦ by
      have hj2 := j₂.isLt; simp only [Finset.mem_Icc, Fin.le_def] at hk; ext; dsimp; omega)
    (fun k hk ↦ by
      have hj1 := j₁.isLt; simp only [Finset.mem_Icc, Fin.le_def] at hk; ext; dsimp; omega)
    (fun k hk ↦ by
      have hj2 := j₂.isLt; simp only [Finset.mem_Icc, Fin.le_def] at hk
      have hidx : (⟨min (i₂.val + (k.val - i₁.val)) (N - 1), by omega⟩ : Fin N) =
          ⟨i₂.val + (k.val - i₁.val), by omega⟩ := Fin.ext (by dsimp; omega)
      obtain ⟨hmA, hmB⟩ := hmatch k hk.1 hk.2
      rw [hidx, hmA, hmB])

lemma sum_subring_val {R : Type*} [Ring R] {K : Subring R} {ι : Type*}
    (s : Finset ι) (g : ι → K) : (∑ x ∈ s, g x).1 = ∑ x ∈ s, (g x).1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Subring.coe_add, ih]

private lemma one_entry_toeplitz {N : ℕ} {R : Type u} [Ring R] {i₁ j₁ i₂ j₂ : Fin N}
    (h1 : i₁.val ≤ j₁.val) (h2 : i₂.val ≤ j₂.val) (hd : j₁.val - i₁.val = j₂.val - i₂.val) :
    (1 : Matrix (Fin N) (Fin N) R) i₁ j₁ = (1 : Matrix (Fin N) (Fin N) R) i₂ j₂ := by
  have hiff : i₁ = j₁ ↔ i₂ = j₂ := by simp [Fin.ext_iff]; omega
  simp [Matrix.one_apply, hiff]

private lemma commute_zero_one_matrix {N : ℕ} {R : Type u} [Ring R] (r : R)
    (M : Matrix (Fin N) (Fin N) R) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    Commute (r • (1 : Matrix (Fin N) (Fin N) R)) M := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    rcases hM i j with h0 | h1
    · rw [h0, mul_zero, zero_mul]
    · rw [h1, mul_one, one_mul]
  · intro k _ hkj; simp [Matrix.one_apply_ne hkj]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  · intro k _ hki; simp [Matrix.one_apply_ne hki.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private def upperDiagMatrixSubring {N : ℕ} {R : Type u} [Ring R]
    (P : Matrix (Fin N) (Fin N) R → Prop)
    (hP_mul : ∀ A B, (∀ i j, j < i → A i j = 0) → (∀ i j, j < i → B i j = 0) →
      P A → P B → P (A * B))
    (hP_one : P 1) (hP_add : ∀ A B, P A → P B → P (A + B)) (hP_zero : P 0)
    (hP_neg : ∀ A, P A → P (-A)) : Subring (Matrix (Fin N) (Fin N) R) where
  carrier := {M | (∀ i j : Fin N, j < i → M i j = 0) ∧ (∀ i j : Fin N, M i i = M j j) ∧ P M}
  mul_mem' {A B} hA hB := ⟨fun _ _ hij ↦ upper_mul_lower_zero A B hA.1 hB.1 hij,
    upper_mul_diag_eq A B hA.1 hB.1 hA.2.1 hB.2.1, hP_mul A B hA.1 hB.1 hA.2.2 hB.2.2⟩
  one_mem' := ⟨fun i j hij ↦ by simp [ne_of_gt hij], fun _ _ ↦ by simp, hP_one⟩
  add_mem' {A B} hA hB := ⟨fun i j h ↦ by simp [hA.1 i j h, hB.1 i j h],
    fun i j ↦ by simp [hA.2.1 i j, hB.2.1 i j], hP_add A B hA.2.2 hB.2.2⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, hP_zero⟩
  neg_mem' {A} hA := ⟨fun i j h ↦ by simp [hA.1 i j h], fun i j ↦ by simp [hA.2.1 i j],
    hP_neg A hA.2.2⟩

/-- Ring homomorphism embedding $R$ as scalar matrices inside a matrix subring $S$. -/
@[expose] def scalarSubringHom {N : ℕ} {R : Type u} [Ring R]
    (S : Subring (Matrix (Fin N) (Fin N) R))
    (hscal : ∀ r : R, r • (1 : Matrix (Fin N) (Fin N) R) ∈ S) : R →+* S where
  toFun r := ⟨r • 1, hscal r⟩
  map_one' := Subtype.ext (one_smul R 1)
  map_mul' r s := Subtype.ext (by ext i j; simp [Matrix.one_apply])
  map_zero' := Subtype.ext (zero_smul R 1)
  map_add' r s := Subtype.ext (add_smul r s 1)

@[simp]
lemma scalarSubringHom_val {N : ℕ} {R : Type u} [Ring R]
    (S : Subring (Matrix (Fin N) (Fin N) R))
    (hscal : ∀ r : R, r • (1 : Matrix (Fin N) (Fin N) R) ∈ S) (r : R) :
    (scalarSubringHom S hscal r).1 = r • 1 := rfl

lemma upperDiagSubring_mul_apply {N : ℕ} {R : Type u} [Ring R]
    {S : Subring (Matrix (Fin N) (Fin N) R)} (hscal : ∀ r : R, r • 1 ∈ S)
    (r : R) (M : S) (i j : Fin N) :
    ((scalarSubringHom S hscal r * M : S).1 i j) = r * M.1 i j := by
  rw [Subring.coe_mul, scalarSubringHom_val, smul_one_mul_apply]

end MatrixHelpers

section MatrixSubrings

/-- The block-Toeplitz subring $\mathrm{T}_{n,m}(R) \subseteq \mathrm{T}_{n+m}(R)$. -/
def BlockToeplitzPairSubring (R : Type u) [Ring R] (n m : ℕ) :
    Subring (Matrix (Fin (n + m)) (Fin (n + m)) R) :=
  upperDiagMatrixSubring
    (fun M ↦
      (∀ i j : Fin (n + m), (i.val < n ↔ ¬ j.val < n) → M i j = 0) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m), i₁.val ≤ j₁.val → j₁.val < n →
        i₂.val ≤ j₂.val → j₂.val < n → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m), n ≤ i₁.val → i₁.val ≤ j₁.val →
        n ≤ i₂.val → i₂.val ≤ j₂.val → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂))
    (fun A B hAu hBu hA hB ↦
      ⟨fun i j hblk ↦ by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases h1 : i.val < n ↔ ¬ k.val < n
        · rw [hA.1 i k h1, zero_mul]
        · rw [hB.1 k j (by omega), mul_zero],
       fun i₁ j₁ i₂ j₂ h1 hj1 h2 hj2 hdiff ↦
         upper_mul_toeplitz A B hAu hBu h1 h2 hdiff fun k hk1 hk2 ↦ by
           let k' : Fin (n + m) := ⟨i₂.val + (k.val - i₁.val),
             by have := j₂.isLt; have := h2; have := hdiff; have := hk2; omega⟩
           have hk' : k'.val = i₂.val + (k.val - i₁.val) := rfl
           exact ⟨hA.2.1 i₁ k i₂ k' hk1 (by omega) (by omega) (by omega) (by omega),
            hB.2.1 k j₁ k' j₂ hk2 hj1 (by omega) hj2 (by omega)⟩,
       fun i₁ j₁ i₂ j₂ hi1 h1 hi2 h2 hdiff ↦
         upper_mul_toeplitz A B hAu hBu h1 h2 hdiff fun k hk1 hk2 ↦ by
           let k' : Fin (n + m) := ⟨i₂.val + (k.val - i₁.val),
             by have := j₂.isLt; have := h2; have := hdiff; have := hk2; omega⟩
           have hk' : k'.val = i₂.val + (k.val - i₁.val) := rfl
           exact ⟨hA.2.2 i₁ k i₂ k' hi1 hk1 hi2 (by omega) (by omega),
            hB.2.2 k j₁ k' j₂ (by omega) hk2 (by omega) (by omega) (by omega)⟩⟩)
    ⟨fun i j h ↦ by simp [show i ≠ j by omega],
     fun _ _ _ _ h1 _ h2 _ hd ↦ one_entry_toeplitz h1 h2 hd,
     fun _ _ _ _ _ h1 _ h2 hd ↦ one_entry_toeplitz h1 h2 hd⟩
    (fun _ _ hA hB ↦ ⟨fun i j h ↦ by simp [hA.1 i j h, hB.1 i j h],
     fun _ _ _ _ a b c d e ↦ by simp [hA.2.1 _ _ _ _ a b c d e, hB.2.1 _ _ _ _ a b c d e],
     fun _ _ _ _ a b c d e ↦ by simp [hA.2.2 _ _ _ _ a b c d e, hB.2.2 _ _ _ _ a b c d e]⟩)
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
    (fun _ hA ↦ ⟨fun i j h ↦ by simp [hA.1 i j h],
     fun _ _ _ _ a b c d e ↦ by simp [hA.2.1 _ _ _ _ a b c d e],
     fun _ _ _ _ a b c d e ↦ by simp [hA.2.2 _ _ _ _ a b c d e]⟩)

@[simp]
lemma mem_blockToeplitzPairSubring_iff {R : Type u} [Ring R] {n m : ℕ}
    {M : Matrix (Fin (n + m)) (Fin (n + m)) R} :
    M ∈ BlockToeplitzPairSubring R n m ↔
      (∀ i j : Fin (n + m), j < i → M i j = 0) ∧
      (∀ i j : Fin (n + m), M i i = M j j) ∧
      (∀ i j : Fin (n + m), (i.val < n ↔ ¬ j.val < n) → M i j = 0) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m), i₁.val ≤ j₁.val → j₁.val < n →
        i₂.val ≤ j₂.val → j₂.val < n → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m), n ≤ i₁.val → i₁.val ≤ j₁.val →
        n ≤ i₂.val → i₂.val ≤ j₂.val → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) :=
  Iff.rfl

/-- Wang's matrix subring $\mathrm{S}_{n,m}(R) \subseteq \mathrm{T}_{n+m-1}(R)$ with an
$n \times n$ upper-left Toeplitz block and an $m \times m$ lower-right Toeplitz block. -/
def WangUpperSubring (R : Type u) [Ring R] (n m : ℕ) :
    Subring (Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R) :=
  upperDiagMatrixSubring
    (fun M ↦
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m - 1), i₁.val ≤ j₁.val → j₁.val < n →
        i₂.val ≤ j₂.val → j₂.val < n → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m - 1), n - 1 ≤ i₁.val → i₁.val ≤ j₁.val →
        n - 1 ≤ i₂.val → i₂.val ≤ j₂.val → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂))
    (fun A B hAu hBu hA hB ↦
      ⟨fun i₁ j₁ i₂ j₂ h1 hj1 h2 hj2 hdiff ↦
         upper_mul_toeplitz A B hAu hBu h1 h2 hdiff fun k hk1 hk2 ↦ by
           let k' : Fin (n + m - 1) := ⟨i₂.val + (k.val - i₁.val),
             by have := j₂.isLt; have := h2; have := hdiff; have := hk2; omega⟩
           have hk' : k'.val = i₂.val + (k.val - i₁.val) := rfl
           exact ⟨hA.1 i₁ k i₂ k' hk1 (by omega) (by omega) (by omega) (by omega),
            hB.1 k j₁ k' j₂ hk2 hj1 (by omega) hj2 (by omega)⟩,
       fun i₁ j₁ i₂ j₂ hi1 h1 hi2 h2 hdiff ↦
         upper_mul_toeplitz A B hAu hBu h1 h2 hdiff fun k hk1 hk2 ↦ by
           let k' : Fin (n + m - 1) := ⟨i₂.val + (k.val - i₁.val),
             by have := j₂.isLt; have := h2; have := hdiff; have := hk2; omega⟩
           have hk' : k'.val = i₂.val + (k.val - i₁.val) := rfl
           exact ⟨hA.2 i₁ k i₂ k' hi1 hk1 hi2 (by omega) (by omega),
            hB.2 k j₁ k' j₂ (by omega) hk2 (by omega) (by omega) (by omega)⟩⟩)
    ⟨fun _ _ _ _ h1 _ h2 _ hd ↦ one_entry_toeplitz h1 h2 hd,
     fun _ _ _ _ _ h1 _ h2 hd ↦ one_entry_toeplitz h1 h2 hd⟩
    (fun _ _ hA hB ↦
      ⟨fun _ _ _ _ a b c d e ↦ by simp [hA.1 _ _ _ _ a b c d e, hB.1 _ _ _ _ a b c d e],
       fun _ _ _ _ a b c d e ↦ by simp [hA.2 _ _ _ _ a b c d e, hB.2 _ _ _ _ a b c d e]⟩)
    ⟨fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
    (fun _ hA ↦ ⟨fun _ _ _ _ a b c d e ↦ by simp [hA.1 _ _ _ _ a b c d e],
     fun _ _ _ _ a b c d e ↦ by simp [hA.2 _ _ _ _ a b c d e]⟩)

@[simp]
lemma mem_wangUpperSubring_iff {R : Type u} [Ring R] {n m : ℕ}
    {M : Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R} :
    M ∈ WangUpperSubring R n m ↔
      (∀ i j : Fin (n + m - 1), j < i → M i j = 0) ∧
      (∀ i j : Fin (n + m - 1), M i i = M j j) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m - 1), i₁.val ≤ j₁.val → j₁.val < n →
        i₂.val ≤ j₂.val → j₂.val < n → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n + m - 1), n - 1 ≤ i₁.val → i₁.val ≤ j₁.val →
        n - 1 ≤ i₂.val → i₂.val ≤ j₂.val → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) :=
  Iff.rfl

/-- The alternating-superdiagonal matrix subring $\mathrm{U}_n(R) \subseteq \mathrm{T}_n(R)$. -/
def AlternatingUpperSubring (R : Type u) [Ring R] (n : ℕ) :
    Subring (Matrix (Fin n) (Fin n) R) :=
  upperDiagMatrixSubring
    (fun M ↦ ∀ i₁ j₁ i₂ j₂ : Fin n, i₁.val ≤ j₁.val → i₂.val ≤ j₂.val →
      i₁.val % 2 = i₂.val % 2 → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂)
    (fun A B hAu hBu hA hB i₁ j₁ i₂ j₂ h1 h2 hpar hdiff ↦
      upper_mul_toeplitz A B hAu hBu h1 h2 hdiff fun k hk1 hk2 ↦ by
        let k' : Fin n := ⟨i₂.val + (k.val - i₁.val),
          by have := j₂.isLt; have := h2; have := hdiff; have := hk2; omega⟩
        have hk' : k'.val = i₂.val + (k.val - i₁.val) := rfl
        exact ⟨hA i₁ k i₂ k' hk1 (by omega) hpar (by omega),
         hB k j₁ k' j₂ hk2 (by omega) (by omega) (by omega)⟩)
    (fun _ _ _ _ h1 h2 _ hd ↦ one_entry_toeplitz h1 h2 hd)
    (fun _ _ hA hB _ _ _ _ a b c d ↦ by simp [hA _ _ _ _ a b c d, hB _ _ _ _ a b c d])
    (fun _ _ _ _ _ _ _ _ ↦ rfl)
    (fun _ hA _ _ _ _ a b c d ↦ by simp [hA _ _ _ _ a b c d])

@[simp]
lemma mem_alternatingUpperSubring_iff {R : Type u} [Ring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ AlternatingUpperSubring R n ↔
      (∀ i j : Fin n, j < i → M i j = 0) ∧
      (∀ i j : Fin n, M i i = M j j) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin n, i₁.val ≤ j₁.val → i₂.val ≤ j₂.val →
        i₁.val % 2 = i₂.val % 2 → j₁.val - i₁.val = j₂.val - i₂.val → M i₁ j₁ = M i₂ j₂) :=
  Iff.rfl

lemma scalar_mem_blockToeplitz {R : Type u} [Ring R] {n m : ℕ} (r : R) :
    r • (1 : Matrix (Fin (n + m)) (Fin (n + m)) R) ∈ BlockToeplitzPairSubring R n m :=
  ⟨fun i j hij ↦ by simp [ne_of_gt hij], fun _ _ ↦ by simp,
   fun i j h ↦ by simp [show i ≠ j by omega],
   fun _ _ _ _ h1 _ h2 _ hd ↦ by simp [Matrix.smul_apply, one_entry_toeplitz h1 h2 hd],
   fun _ _ _ _ _ h1 _ h2 hd ↦ by simp [Matrix.smul_apply, one_entry_toeplitz h1 h2 hd]⟩

lemma scalar_mem_wangUpper {R : Type u} [Ring R] {n m : ℕ} (r : R) :
    r • (1 : Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R) ∈ WangUpperSubring R n m :=
  ⟨fun i j hij ↦ by simp [ne_of_gt hij], fun _ _ ↦ by simp,
   fun _ _ _ _ h1 _ h2 _ hd ↦ by simp [Matrix.smul_apply, one_entry_toeplitz h1 h2 hd],
   fun _ _ _ _ _ h1 _ h2 hd ↦ by simp [Matrix.smul_apply, one_entry_toeplitz h1 h2 hd]⟩

lemma scalar_mem_alternatingUpper {R : Type u} [Ring R] {n : ℕ} (r : R) :
    r • (1 : Matrix (Fin n) (Fin n) R) ∈ AlternatingUpperSubring R n :=
  ⟨fun i j hij ↦ by simp [ne_of_gt hij], fun _ _ ↦ by simp,
   fun _ _ _ _ h1 h2 _ hd ↦ by simp [Matrix.smul_apply, one_entry_toeplitz h1 h2 hd]⟩

private lemma superdiagBlock_mem_blockToeplitz {R : Type u} [Ring R] {n m : ℕ} (lo hi : ℕ)
    (hblk : (lo = 0 ∧ hi = n) ∨ (lo = n ∧ hi = n + m)) :
    superdiagBlock (n + m) R lo hi ∈ BlockToeplitzPairSubring R n m :=
  ⟨fun _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega⟩

private lemma superdiagBlock_mem_wangUpper {R : Type u} [Ring R] {n m : ℕ} (lo hi : ℕ)
    (hblk : (lo = n - 1 ∧ hi = n + m - 1) ∨ (lo = 0 ∧ hi = n)) :
    superdiagBlock (n + m - 1) R lo hi ∈ WangUpperSubring R n m :=
  ⟨fun _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp only [superdiagBlock_apply]; split_ifs <;> first | rfl | omega⟩

end MatrixSubrings

section SharedQuotientHelpers

/-- Universal property of the quotient by a generated two-sided ideal. -/
@[expose] def liftTwoSidedIdealQuotient {A B : Type*} [Ring A] [Ring B] (S : Set A)
    (eval : A →+* B) (hS : ∀ g ∈ S, eval g = 0) :
    (A ⧸ (TwoSidedIdeal.span S).asIdeal) →+* B :=
  Ideal.Quotient.lift (TwoSidedIdeal.span S).asIdeal eval fun f hf ↦ by
    rw [TwoSidedIdeal.mem_asIdeal] at hf
    induction hf using TwoSidedIdeal.span_induction with
    | mem x hx => exact hS x hx
    | zero => exact map_zero eval
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | neg _ _ ih => rw [map_neg, ih, neg_zero]
    | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
    | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

@[simp]
lemma liftTwoSidedIdealQuotient_mk {A B : Type*} [Ring A] [Ring B] (S : Set A)
    (eval : A →+* B) (hS : ∀ g ∈ S, eval g = 0) (a : A) :
    liftTwoSidedIdealQuotient S eval hS (Ideal.Quotient.mk (TwoSidedIdeal.span S).asIdeal a) =
      eval a := rfl

private lemma twoSidedIdeal_mem_left_mul_right {A : Type*} [Ring A] (I : TwoSidedIdeal A)
    {a b c : A} (hb : b ∈ I) : a * b * c ∈ I :=
  I.mul_mem_right _ c (I.mul_mem_left a _ hb)

lemma mk_single_split {R M : Type*} [Ring R] [Monoid M]
    (I : TwoSidedIdeal (MonoidAlgebra R M)) (w : M) (r : R) :
    Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w r) =
      ((Ideal.Quotient.mk I.asIdeal).comp MonoidAlgebra.singleOneRingHom) r *
        Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w 1) := by
  have h : MonoidAlgebra.single w r = MonoidAlgebra.single (1 : M) r * MonoidAlgebra.single w 1 :=
    by rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [h, map_mul]; rfl

lemma freeMonoid_lift_commute_scalar {N : ℕ} {R : Type u} [Ring R]
    {S : Subring (Matrix (Fin N) (Fin N) R)} (hscal : ∀ r : R, r • 1 ∈ S) (EX EY : S)
    (hEX : ∀ i j, EX.1 i j = 0 ∨ EX.1 i j = 1) (hEY : ∀ i j, EY.1 i j = 0 ∨ EY.1 i j = 1)
    (r : R) (w : FreeMonoid (Fin 2)) :
    Commute (scalarSubringHom S hscal r) (FreeMonoid.lift ![EX, EY] w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [Commute.one_right]
  | of_mul a w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of]
    have ha : Commute (scalarSubringHom S hscal r) (![EX, EY] a) := by
      fin_cases a
      · exact Subtype.ext (commute_zero_one_matrix r EX.1 hEX)
      · exact Subtype.ext (commute_zero_one_matrix r EY.1 hEY)
    exact ha.mul_right ih

private lemma sum_Ioo_block_pick {R : Type u} [Ring R] {N : ℕ}
    {S : Subring (Matrix (Fin N) (Fin N) R)} (hscal : ∀ r : R, r • 1 ∈ S)
    (E : S) (lo hi : ℕ)
    (hpow : ∀ d : ℕ, 1 ≤ d → (E ^ d).1 = Matrix.of fun i j ↦
      if lo ≤ i.val ∧ i.val + d = j.val ∧ j.val < hi then (1 : R) else 0)
    (row : Fin N) (col : ℕ → Fin N) (hcol : ∀ d, d < hi - lo → (col d).val = lo + d)
    (M : S) (i j : Fin N) :
    (∑ d ∈ Finset.Ioo 0 (hi - lo), (scalarSubringHom S hscal (M.1 row (col d)) * E ^ d).1 i j) =
      if h : lo ≤ i.val ∧ i.val < j.val ∧ j.val < hi then
        M.1 row ⟨lo + (j.val - i.val), by omega⟩ else 0 := by
  have hrw : ∀ d ∈ Finset.Ioo 0 (hi - lo),
      (scalarSubringHom S hscal (M.1 row (col d)) * E ^ d).1 i j =
        if d = j.val - i.val then
          (if h : lo ≤ i.val ∧ i.val + d = j.val ∧ j.val < hi then
            M.1 row ⟨lo + d, by omega⟩ else 0)
        else 0 := fun d hd ↦ by
    have hd0 := (Finset.mem_Ioo.mp hd).1; have hdl := (Finset.mem_Ioo.mp hd).2
    rw [upperDiagSubring_mul_apply hscal, hpow d hd0, Matrix.of_apply]
    by_cases h1 : lo ≤ i.val ∧ i.val + d = j.val ∧ j.val < hi
    · rw [ite_eq_left h1, mul_one, dite_eq_left h1]
      by_cases h2 : d = j.val - i.val
      · rw [ite_eq_left h2]; exact congrArg (M.1 row) (Fin.ext (hcol d hdl))
      · omega
    · rw [ite_eq_right h1, mul_zero, dite_eq_right h1, ite_self]
  rw [Finset.sum_congr rfl hrw, sum_Ioo_ite]
  by_cases h : lo ≤ i.val ∧ i.val < j.val ∧ j.val < hi
  · rw [dite_eq_left h, ite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨h.1, by omega, h.2.2⟩]
  · rw [dite_eq_right h]; split_ifs with ha hb
    · exfalso; apply h; omega
    · rfl
    · rfl

private lemma sum_Ioo_block_eval {R : Type u} {A : Type*} [Ring R] [Ring A] {N : ℕ}
    (mkR : R →+* A) (base : ℕ → A) {S : Subring (Matrix (Fin N) (Fin N) R)}
    (hscal : ∀ r : R, r • 1 ∈ S) (E : S) (lo hi d : ℕ) (hd0 : 1 ≤ d) (hdl : d < hi - lo)
    (hpow : ∀ k : ℕ, 1 ≤ k → (E ^ k).1 = Matrix.of fun i j ↦
      if lo ≤ i.val ∧ i.val + k = j.val ∧ j.val < hi then (1 : R) else 0)
    (row : Fin N) (hrow : row.val = lo) (col : ℕ → Fin N)
    (hcol : ∀ k, k < hi - lo → (col k).val = lo + k) (r : R) :
    (∑ k ∈ Finset.Ioo 0 (hi - lo),
      mkR ((scalarSubringHom S hscal r * E ^ d).1 row (col k)) * base k) = mkR r * base d := by
  have hrw : ∀ k ∈ Finset.Ioo 0 (hi - lo),
      mkR ((scalarSubringHom S hscal r * E ^ d).1 row (col k)) * base k =
      if k = d then mkR r * base k else 0 := fun k hk ↦ by
    have hkl := (Finset.mem_Ioo.mp hk).2
    rw [upperDiagSubring_mul_apply hscal, hpow d hd0, Matrix.of_apply, hrow, hcol k hkl]
    by_cases h1 : lo ≤ lo ∧ lo + d = lo + k ∧ lo + k < hi
    · rw [ite_eq_left h1, mul_one, ite_eq_left (by omega : k = d)]
    · rw [ite_eq_right h1, mul_zero, map_zero, zero_mul, ite_eq_right (by omega : k ≠ d)]
  rw [Finset.sum_congr rfl hrw, sum_Ioo_ite, ite_eq_left ⟨hd0, hdl⟩]

end SharedQuotientHelpers

section CommNilQuotientSection

/-- The polynomial-quotient algebra $\mathrm{A}_{n,m}(R) = R[x, y \mid x^n = xy = y^m = 0]$ for
an arbitrary ring $R$, modeled via `Polynomial (Polynomial R)` with $x = \mathrm{C}(X)$ and
$y = X$ commuting with each other and with scalars in $R$. -/
abbrev CommNilQuotient (R : Type u) [Ring R] (n m : ℕ) :=
  Polynomial (Polynomial R) ⧸
    (TwoSidedIdeal.span {(Polynomial.C (Polynomial.X : Polynomial R)) ^ n,
      Polynomial.C Polynomial.X * Polynomial.X,
      (Polynomial.X : Polynomial (Polynomial R)) ^ m}).asIdeal

/-- **Lemma 4.28(i)**: $\mathrm{A}_{n,m}(R) \cong \mathrm{T}_{n,m}(R)$ for
any ring $R$ and $n, m \ge 1$. -/
noncomputable def commNilQuotientRingEquiv (R : Type u) [Ring R] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    CommNilQuotient R n m ≃+* BlockToeplitzPairSubring R n m := by
  let xPoly : Polynomial (Polynomial R) := Polynomial.C Polynomial.X
  let yPoly : Polynomial (Polynomial R) := Polynomial.X
  let I : TwoSidedIdeal (Polynomial (Polynomial R)) :=
    TwoSidedIdeal.span {xPoly ^ n, xPoly * yPoly, yPoly ^ m}
  let EX : BlockToeplitzPairSubring R n m :=
    ⟨superdiagBlock (n + m) R 0 n, superdiagBlock_mem_blockToeplitz 0 n (Or.inl ⟨rfl, rfl⟩)⟩
  let EY : BlockToeplitzPairSubring R n m :=
    ⟨superdiagBlock (n + m) R n (n + m),
     superdiagBlock_mem_blockToeplitz n (n + m) (Or.inr ⟨rfl, rfl⟩)⟩
  have hEX_pow : ∀ d : ℕ, 1 ≤ d → (EX ^ d).1 =
      Matrix.of fun i j ↦ if 0 ≤ i.val ∧ i.val + d = j.val ∧ j.val < n then (1 : R) else 0 :=
    fun d hd ↦ by rw [Subring.coe_pow]; exact superdiagBlock_pow 0 n d hd
  have hEY_pow : ∀ d : ℕ, 1 ≤ d → (EY ^ d).1 =
      Matrix.of fun i j ↦ if n ≤ i.val ∧ i.val + d = j.val ∧ j.val < n + m then (1 : R) else 0 :=
    fun d hd ↦ by rw [Subring.coe_pow]; exact superdiagBlock_pow n (n + m) d hd
  have hEXn : EX ^ n = 0 := Subtype.ext (by ext i j; rw [hEX_pow n hn]; simp; omega)
  have hEYm : EY ^ m = 0 := Subtype.ext (by ext i j; rw [hEY_pow m hm]; simp; omega)
  have hEXY : EX * EY = 0 := Subtype.ext (by
    ext i j; rw [Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [EX, EY, superdiagBlock_apply]; omega)
  have hEYX : EY * EX = 0 := Subtype.ext (by
    ext i j; rw [Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [EX, EY, superdiagBlock_apply]; omega)
  let cHom := scalarSubringHom (BlockToeplitzPairSubring R n m) scalar_mem_blockToeplitz
  have hc_EX : ∀ r : R, Commute (cHom r) EX := fun r ↦ Subtype.ext (by
    change Commute (r • (1 : Matrix (Fin (n + m)) (Fin (n + m)) R)) EX.1
    exact commute_zero_one_matrix r EX.1 (superdiagBlock_zero_or_one 0 n))
  have hc_EY : ∀ r : R, Commute (cHom r) EY := fun r ↦ Subtype.ext (by
    change Commute (r • (1 : Matrix (Fin (n + m)) (Fin (n + m)) R)) EY.1
    exact commute_zero_one_matrix r EY.1 (superdiagBlock_zero_or_one n (n + m)))
  let eval₁ := Polynomial.eval₂RingHom' cHom EX hc_EX
  have hcomm_EX_EY : Commute EX EY := hEXY.trans hEYX.symm
  have heval₁_EY : ∀ q : Polynomial R, Commute (eval₁ q) EY := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial k r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [eval₁, map_mul, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_C]
      refine (hc_EY r).mul_left ?_; rw [Polynomial.eval₂_X_pow]; exact hcomm_EX_EY.pow_left k
  let eval := Polynomial.eval₂RingHom' eval₁ EY heval₁_EY
  have heval_C_C : ∀ r : R, eval (Polynomial.C (Polynomial.C r)) = cHom r := fun r ↦ by
    simp [eval, eval₁]
  have heval_X : eval xPoly = EX := by simp [eval, eval₁, xPoly]
  have heval_Y : eval yPoly = EY := by simp [eval, yPoly]
  let φ : CommNilQuotient R n m →+* BlockToeplitzPairSubring R n m :=
    liftTwoSidedIdealQuotient {xPoly ^ n, xPoly * yPoly, yPoly ^ m} eval fun _ hx ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [heval_X, heval_Y, hEXn, hEXY, hEYm]
  let i0 : Fin (n + m) := ⟨0, by omega⟩
  let colX : ℕ → Fin (n + m) := fun d ↦ ⟨min d (n - 1), by omega⟩
  let colY : ℕ → Fin (n + m) := fun d ↦ ⟨min (n + d) (n + m - 1), by omega⟩
  let ψ : BlockToeplitzPairSubring R n m → CommNilQuotient R n m := fun M ↦
    Ideal.Quotient.mk I.asIdeal (Polynomial.C (Polynomial.C (M.1 i0 i0)) +
      (∑ d ∈ Finset.Ioo 0 n, Polynomial.C (Polynomial.C (M.1 i0 (colX d))) * xPoly ^ d) +
      (∑ d ∈ Finset.Ioo 0 m, Polynomial.C (Polynomial.C (M.1 ⟨n, by omega⟩ (colY d))) * yPoly ^ d))
  have hψ_add : ∀ A B, ψ (A + B) = ψ A + ψ B := fun A B ↦ by
    dsimp only [ψ]; rw [← map_add]; congr 1
    simp only [Subring.coe_add, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]; abel
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  let mkR : R →+* CommNilQuotient R n m :=
    (Ideal.Quotient.mk I.asIdeal).comp (Polynomial.C.comp Polynomial.C)
  have hψ_expand : ∀ M : BlockToeplitzPairSubring R n m, ψ M = mkR (M.1 i0 i0) +
      (∑ d ∈ Finset.Ioo 0 n, mkR (M.1 i0 (colX d)) * Ideal.Quotient.mk I.asIdeal (xPoly ^ d)) +
      (∑ d ∈ Finset.Ioo 0 m,
        mkR (M.1 ⟨n, by omega⟩ (colY d)) * Ideal.Quotient.mk I.asIdeal (yPoly ^ d)) := fun M ↦ by
    dsimp only [ψ, mkR]; rw [map_add, map_add, map_sum, map_sum]; rfl
  refine RingEquiv.mk ⟨φ, ψ, fun z ↦ ?_, fun M ↦ ?_⟩ φ.map_mul φ.map_add
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hψ_add, hp, hq]
    | monomial b q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [Polynomial.C_add, add_mul, map_add, map_add, hψ_add, hq₁, hq₂]
      | monomial a r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]
        change ψ (φ (Ideal.Quotient.mk I.asIdeal
          ((Polynomial.C (Polynomial.C r) * xPoly ^ a) * yPoly ^ b))) =
          Ideal.Quotient.mk I.asIdeal ((Polynomial.C (Polynomial.C r) * xPoly ^ a) * yPoly ^ b)
        by_cases han : n ≤ a
        · have hm : (Polynomial.C (Polynomial.C r) * xPoly ^ a) * yPoly ^ b ∈ I := by
            rw [← Nat.add_sub_of_le han, pow_add]
            convert twoSidedIdeal_mem_left_mul_right I (a := Polynomial.C (Polynomial.C r))
              (c := xPoly ^ (a - n) * yPoly ^ b)
              (TwoSidedIdeal.subset_span (Set.mem_insert (xPoly ^ n) _)) using 1; noncomm_ring
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hm),
            map_zero, hψ_zero]
        · by_cases hbm : m ≤ b
          · have hm : (Polynomial.C (Polynomial.C r) * xPoly ^ a) * yPoly ^ b ∈ I := by
              rw [← Nat.add_sub_of_le hbm, pow_add]
              exact I.mul_mem_left _ _ (I.mul_mem_right _ _ (TwoSidedIdeal.subset_span (by simp)))
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hm),
              map_zero, hψ_zero]
          · by_cases hboth : 1 ≤ a ∧ 1 ≤ b
            · have hm : (Polynomial.C (Polynomial.C r) * xPoly ^ a) * yPoly ^ b ∈ I := by
                rw [← Nat.add_sub_of_le hboth.1, ← Nat.add_sub_of_le hboth.2,
                  pow_add, pow_add, pow_one, pow_one]
                convert twoSidedIdeal_mem_left_mul_right I
                  (a := Polynomial.C (Polynomial.C r) * xPoly ^ (a - 1))
                  (c := yPoly ^ (b - 1))
                  (TwoSidedIdeal.subset_span (Or.inr (Or.inl rfl))) using 1
                rw [Commute.self_pow xPoly (a - 1)]; simp only [mul_assoc]
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hm),
                map_zero, hψ_zero]
            · rcases Nat.eq_zero_or_pos a with rfl | ha0
              · rcases Nat.eq_zero_or_pos b with rfl | hb0
                · simp only [pow_zero, mul_one]
                  have hφC : φ (Ideal.Quotient.mk I.asIdeal (Polynomial.C (Polynomial.C r))) =
                      cHom r := by dsimp only [φ]; rw [liftTwoSidedIdealQuotient_mk, heval_C_C]
                  rw [hφC]; dsimp only [ψ]; congr 1
                  rw [Finset.sum_eq_zero fun k hk ↦ by
                        have ⟨hk0, hkn⟩ := Finset.mem_Ioo.mp hk
                        have hne : i0 ≠ colX k := fun h ↦ by
                          have hv := congrArg Fin.val h; dsimp [i0, colX] at hv; omega
                        simp [cHom, Matrix.smul_apply, Matrix.one_apply_ne hne],
                      Finset.sum_eq_zero fun k hk ↦ by
                        have ⟨hk0, hkm⟩ := Finset.mem_Ioo.mp hk
                        have hne : (⟨n, by omega⟩ : Fin (n + m)) ≠ colY k := fun h ↦ by
                          have hv := congrArg Fin.val h; dsimp [colY] at hv; omega
                        simp [cHom, Matrix.smul_apply, Matrix.one_apply_ne hne]]
                  simp [cHom, i0]
                · simp only [pow_zero, mul_one]
                  have hφ1 : φ (Ideal.Quotient.mk I.asIdeal
                      (Polynomial.C (Polynomial.C r) * yPoly ^ b)) = cHom r * EY ^ b := by
                    dsimp only [φ]
                    rw [liftTwoSidedIdealQuotient_mk, map_mul, map_pow, heval_C_C, heval_Y]
                  rw [hφ1, hψ_expand]
                  have hdiag0 : (cHom r * EY ^ b).1 i0 i0 = 0 := by
                    rw [upperDiagSubring_mul_apply scalar_mem_blockToeplitz, hEY_pow b hb0]
                    simp [i0]; omega
                  have hsX0 : ∑ d ∈ Finset.Ioo 0 n, mkR ((cHom r * EY ^ b).1 i0 (colX d)) *
                      Ideal.Quotient.mk I.asIdeal (xPoly ^ d) = 0 :=
                    Finset.sum_eq_zero fun k _ ↦ by
                      rw [upperDiagSubring_mul_apply scalar_mem_blockToeplitz, hEY_pow b hb0]
                      simp only [Matrix.of_apply, i0, colX]
                      split_ifs with h
                      · exfalso; rcases h with ⟨h1, _, _⟩; omega
                      · simp only [mul_zero, map_zero, zero_mul]
                  have hsY : ∑ d ∈ Finset.Ioo 0 m,
                      mkR ((cHom r * EY ^ b).1 ⟨n, by omega⟩ (colY d)) *
                        Ideal.Quotient.mk I.asIdeal (yPoly ^ d) =
                      mkR r * Ideal.Quotient.mk I.asIdeal (yPoly ^ b) := by
                    simpa only [Nat.add_sub_cancel_left] using
                      sum_Ioo_block_eval mkR (fun d ↦ Ideal.Quotient.mk I.asIdeal (yPoly ^ d))
                        scalar_mem_blockToeplitz EY n (n + m) b hb0 (by omega) hEY_pow
                        ⟨n, by omega⟩ rfl colY (fun k hk ↦ by dsimp [colY]; omega) r
                  rw [hdiag0, map_zero, hsX0, add_zero, zero_add, hsY]
                  exact (map_mul (Ideal.Quotient.mk I.asIdeal)
                    (Polynomial.C (Polynomial.C r)) (yPoly ^ b)).symm
              · have hb : b = 0 := by omega
                subst hb; simp only [pow_zero, mul_one]
                have hφ0 : φ (Ideal.Quotient.mk I.asIdeal
                    (Polynomial.C (Polynomial.C r) * xPoly ^ a)) = cHom r * EX ^ a := by
                  dsimp only [φ]
                  rw [liftTwoSidedIdealQuotient_mk, map_mul, map_pow, heval_C_C, heval_X]
                rw [hφ0, hψ_expand]
                have hdiag0 : (cHom r * EX ^ a).1 i0 i0 = 0 := by
                  rw [upperDiagSubring_mul_apply scalar_mem_blockToeplitz, hEX_pow a ha0]
                  simp [i0]; omega
                have hsX : ∑ d ∈ Finset.Ioo 0 n, mkR ((cHom r * EX ^ a).1 i0 (colX d)) *
                    Ideal.Quotient.mk I.asIdeal (xPoly ^ d) =
                    mkR r * Ideal.Quotient.mk I.asIdeal (xPoly ^ a) := by
                  simpa only [Nat.sub_zero] using
                    sum_Ioo_block_eval mkR (fun d ↦ Ideal.Quotient.mk I.asIdeal (xPoly ^ d))
                      scalar_mem_blockToeplitz EX 0 n a ha0 (by omega) hEX_pow i0 rfl colX
                      (fun k hk ↦ by dsimp [colX]; omega) r
                have hsY0 : ∑ d ∈ Finset.Ioo 0 m,
                    mkR ((cHom r * EX ^ a).1 ⟨n, by omega⟩ (colY d)) *
                      Ideal.Quotient.mk I.asIdeal (yPoly ^ d) = 0 :=
                  Finset.sum_eq_zero fun k _ ↦ by
                    rw [upperDiagSubring_mul_apply scalar_mem_blockToeplitz, hEX_pow a ha0]
                    simp only [Matrix.of_apply, colY]
                    split_ifs with h
                    · exfalso; rcases h with ⟨_, h2, h3⟩; omega
                    · simp only [mul_zero, map_zero, zero_mul]
                rw [hdiag0, map_zero, zero_add, hsX, hsY0, add_zero]
                exact (map_mul (Ideal.Quotient.mk I.asIdeal)
                  (Polynomial.C (Polynomial.C r)) (xPoly ^ a)).symm
  · apply Subtype.ext; ext i j
    have hφψ : φ (ψ M) = cHom (M.1 i0 i0) +
        (∑ d ∈ Finset.Ioo 0 n, cHom (M.1 i0 (colX d)) * EX ^ d) +
        (∑ d ∈ Finset.Ioo 0 m, cHom (M.1 ⟨n, by omega⟩ (colY d)) * EY ^ d) := by
      dsimp only [φ, ψ]; rw [liftTwoSidedIdealQuotient_mk, map_add, map_add, heval_C_C]
      simp only [map_sum, map_mul, map_pow, heval_C_C, heval_X, heval_Y]
    rw [hφψ, Subring.coe_add, Subring.coe_add, Matrix.add_apply, Matrix.add_apply,
      sum_subring_val, sum_subring_val, Matrix.sum_apply i j, Matrix.sum_apply i j]
    have sX : ∑ d ∈ Finset.Ioo 0 n, (cHom (M.1 i0 (colX d)) * EX ^ d).1 i j =
        if h : 0 ≤ i.val ∧ i.val < j.val ∧ j.val < n then
          M.1 i0 ⟨0 + (j.val - i.val), by omega⟩ else 0 := by
      simpa only [Nat.sub_zero] using
        sum_Ioo_block_pick scalar_mem_blockToeplitz EX 0 n hEX_pow i0 colX
          (fun k hk ↦ by dsimp [colX]; omega) M i j
    have sY : ∑ d ∈ Finset.Ioo 0 m, (cHom (M.1 ⟨n, by omega⟩ (colY d)) * EY ^ d).1 i j =
        if h : n ≤ i.val ∧ i.val < j.val ∧ j.val < n + m then
          M.1 ⟨n, by omega⟩ ⟨n + (j.val - i.val), by omega⟩ else 0 := by
      simpa only [Nat.add_sub_cancel_left] using
        sum_Ioo_block_pick scalar_mem_blockToeplitz EY n (n + m) hEY_pow ⟨n, by omega⟩
          colY (fun k hk ↦ by dsimp [colY]; omega) M i j
    rw [sX, sY]
    by_cases hji : j < i
    · rw [M.2.1 i j hji]; simp [cHom, Matrix.one_apply_ne (ne_of_gt hji), lt_asymm hji]
    · rcases eq_or_lt_of_le (not_lt.mp hji) with rfl | hij
      · simp [cHom, M.2.2.1 i0 i]
      · have hne : i ≠ j := ne_of_lt hij; have hilt := i.isLt; have hjlt := j.isLt
        by_cases hjn : j.val < n
        · simp only [cHom, scalarSubringHom_val, Matrix.smul_apply, Matrix.one_apply_ne hne,
            smul_zero, zero_add]
          rw [dite_eq_left (by omega), dite_eq_right (by omega), add_zero]
          exact M.2.2.2.2.1 i0 ⟨j.val - i.val, by omega⟩ i j (by dsimp [i0]; omega)
            (by dsimp; omega) (by omega) hjn rfl
        · by_cases hin : n ≤ i.val
          · simp only [cHom, scalarSubringHom_val, Matrix.smul_apply, Matrix.one_apply_ne hne,
              smul_zero, zero_add]
            rw [dite_eq_right (by omega), dite_eq_left (by omega), zero_add]
            exact M.2.2.2.2.2 ⟨n, by omega⟩ ⟨n + (j.val - i.val), by omega⟩ i j
              (by dsimp; omega) (by dsimp; omega) hin (by omega) (by dsimp; omega)
          · rw [M.2.2.2.1 i j ⟨fun _ ↦ hjn, fun _ ↦ not_le.mp hin⟩]
            simp only [cHom, scalarSubringHom_val, Matrix.smul_apply, Matrix.one_apply_ne hne,
              smul_zero, zero_add]
            rw [dite_eq_right (fun h ↦ hjn h.2.2), dite_eq_right (fun h ↦ hin h.1), add_zero]

end CommNilQuotientSection

section FreeNilQuotientSection

/-- The noncommutative nilpotent-relation quotient
$\mathrm{B}_{n,m}(R) = R\langle x, y \mid x^n = xy = y^m = 0 \rangle$ over an arbitrary ring $R$. -/
abbrev FreeNilQuotient (R : Type u) [Ring R] (n m : ℕ) :=
  MonoidAlgebra R (FreeMonoid (Fin 2)) ⧸
    (TwoSidedIdeal.span
      {(MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R)) ^ n,
       MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R) *
         MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R),
       (MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R)) ^ m}).asIdeal

private def wangSupportCond (n m : ℕ) (b : Fin m) (a : Fin n)
    (i j : Fin (m + n - 1)) : Prop :=
  (1 ≤ b.1 → j.val < m + a.1) ∧
  (1 ≤ a.1 → m - 1 ≤ i.val + b.1) ∧
  (1 ≤ b.1 ∧ 1 ≤ a.1 → i.val = m - 1 - b.1) ∧
  i.val + b.1 + a.1 = j.val

private instance instDecidableWangSupportCond (n m : ℕ) (b : Fin m) (a : Fin n)
    (i j : Fin (m + n - 1)) : Decidable (wangSupportCond n m b a i j) := by
  unfold wangSupportCond; infer_instance

private lemma freeNil_hEYX {R : Type u} [Ring R] {n m : ℕ} (hm : 1 ≤ m)
    (EX EY : WangUpperSubring R m n)
    (hEX_pow : ∀ d : ℕ, 1 ≤ d → (EX ^ d).1 = Matrix.of fun i j ↦
      if m - 1 ≤ i.val ∧ i.val + d = j.val ∧ j.val < m + n - 1 then (1 : R) else 0)
    (hEY_pow : ∀ d : ℕ, 1 ≤ d → (EY ^ d).1 = Matrix.of fun i j ↦
      if 0 ≤ i.val ∧ i.val + d = j.val ∧ j.val < m then (1 : R) else 0)
    (b : Fin m) (a : Fin n) (i j : Fin (m + n - 1)) :
    (EY ^ b.1 * EX ^ a.1).1 i j = if wangSupportCond n m b a i j then 1 else 0 := by
  have hb := b.2; have ha := a.2; have hi := i.2; have hj := j.2
  rcases Nat.eq_zero_or_pos b.1 with hb0 | hb1 <;>
    rcases Nat.eq_zero_or_pos a.1 with ha0 | ha1
  · rw [hb0, ha0, pow_zero, pow_zero, mul_one, Subring.coe_one, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left ⟨fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, by omega⟩]
    · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      rw [ite_eq_right hij, ite_eq_right fun h ↦ hne (by have := h.2.2.2; omega)]
  · rw [hb0, pow_zero, one_mul, hEX_pow a.1 ha1, Matrix.of_apply]
    by_cases h1 : m - 1 ≤ i.val ∧ i.val + a.1 = j.val ∧ j.val < m + n - 1
    · rw [ite_eq_left h1, ite_eq_left ⟨fun h ↦ by omega, fun _ ↦ by omega,
        fun h ↦ by omega, by omega⟩]
    · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 ⟨by have := h.2.1 ha1; omega,
        by have := h.2.2.2; omega, hj⟩]
  · rw [ha0, pow_zero, mul_one, hEY_pow b.1 hb1, Matrix.of_apply]
    by_cases h1 : 0 ≤ i.val ∧ i.val + b.1 = j.val ∧ j.val < m
    · rw [ite_eq_left h1, ite_eq_left ⟨fun _ ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, by omega⟩]
    · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 ⟨Nat.zero_le _,
        by have := h.2.2.2; omega, by have := h.1 hb1; omega⟩]
  · rw [Subring.coe_mul, hEY_pow b.1 hb1, hEX_pow a.1 ha1, Matrix.mul_apply]
    by_cases hcond : wangSupportCond n m b a i j
    · rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin (m + n - 1))]
      · have hi_eq : i.val = m - 1 - b.1 := hcond.2.2.1 ⟨hb1, ha1⟩
        have hj_eq : j.val = m - 1 + a.1 := by have := hcond.2.2.2; omega
        rw [Matrix.of_apply, Matrix.of_apply,
          ite_eq_left ⟨Nat.zero_le _, by dsimp; omega, by dsimp; omega⟩,
          ite_eq_left ⟨by dsimp; omega, by dsimp; omega, hj⟩,
          mul_one, ite_eq_left hcond]
      · intro k _ hk; have hkv : k.val ≠ m - 1 := Fin.val_ne_of_ne hk
        simp only [Matrix.of_apply]
        split_ifs
        · exfalso; omega
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [ite_eq_right hcond]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hcond
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, by omega⟩
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

private lemma freeNil_word_form {R : Type u} [Ring R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (I : TwoSidedIdeal (MonoidAlgebra R (FreeMonoid (Fin 2))))
    (xQ yQ : MonoidAlgebra R (FreeMonoid (Fin 2)) ⧸ I.asIdeal)
    (hxQ : xQ = Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single (FreeMonoid.of 0) 1))
    (hyQ : yQ = Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single (FreeMonoid.of 1) 1))
    (hxQn : xQ ^ n = 0) (hyQm : yQ ^ m = 0) (hxQyQ : xQ * yQ = 0)
    (w : FreeMonoid (Fin 2)) :
    Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w (1 : R)) = 0 ∨
      ∃ (b : Fin m) (a : Fin n),
        Ideal.Quotient.mk I.asIdeal (MonoidAlgebra.single w (1 : R)) = yQ ^ b.1 * xQ ^ a.1 := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    refine Or.inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
    rw [pow_zero, pow_zero, mul_one]; exact map_one _
  | of_mul c w ih =>
    have hsingle : MonoidAlgebra.single (FreeMonoid.of c * w) (1 : R) =
        MonoidAlgebra.single (FreeMonoid.of c) (1 : R) * MonoidAlgebra.single w (1 : R) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hsingle, map_mul]
    rcases ih with h0 | ⟨b, a, ih⟩
    · exact Or.inl (by simp [h0])
    · rw [ih]; fin_cases c
      · dsimp only
        have hx0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hx0, ← hxQ]
        rcases Nat.eq_zero_or_pos b.1 with hb0 | hb1
        · rw [hb0, pow_zero, one_mul, ← pow_succ']
          by_cases ha1 : a.1 + 1 < n
          · exact Or.inr ⟨⟨0, by omega⟩, ⟨a.1 + 1, ha1⟩, by simp⟩
          · rw [← Nat.add_sub_of_le (by omega : n ≤ a.1 + 1), pow_add, hxQn, zero_mul]
            exact Or.inl rfl
        · obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b.1 ≠ 0)
          exact Or.inl (by rw [hb', pow_succ', ← mul_assoc xQ, ← mul_assoc xQ, hxQyQ, zero_mul,
            zero_mul])
      · dsimp only
        have hy0 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        rw [hy0, ← hyQ]
        by_cases hb1 : b.1 + 1 < m
        · exact Or.inr ⟨⟨b.1 + 1, hb1⟩, a, by rw [← mul_assoc, ← pow_succ']⟩
        · rw [← mul_assoc, ← pow_succ', ← Nat.add_sub_of_le (by omega : m ≤ b.1 + 1), pow_add,
            hyQm, zero_mul, zero_mul]
          exact Or.inl rfl

/-- **Lemma 4.28(ii) (`\label{lem3.27}`, repaired)**: $\mathrm{B}_{n,m}(R) \cong
\mathrm{S}_{m,n}(R)$ for any ring $R$ and $n, m \ge 1$. -/
noncomputable def freeNilQuotientRingEquiv (R : Type u) [Ring R] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    FreeNilQuotient R n m ≃+* WangUpperSubring R m n := by
  let xAlg : MonoidAlgebra R (FreeMonoid (Fin 2)) :=
    MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R)
  let yAlg : MonoidAlgebra R (FreeMonoid (Fin 2)) :=
    MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R)
  let I := TwoSidedIdeal.span {xAlg ^ n, xAlg * yAlg, yAlg ^ m}
  let EX : WangUpperSubring R m n :=
    ⟨superdiagBlock (m + n - 1) R (m - 1) (m + n - 1),
     superdiagBlock_mem_wangUpper (m - 1) (m + n - 1) (Or.inl ⟨rfl, rfl⟩)⟩
  let EY : WangUpperSubring R m n :=
    ⟨superdiagBlock (m + n - 1) R 0 m,
     superdiagBlock_mem_wangUpper 0 m (Or.inr ⟨rfl, rfl⟩)⟩
  have hEX_pow : ∀ d : ℕ, 1 ≤ d → (EX ^ d).1 =
      Matrix.of fun i j ↦
        if m - 1 ≤ i.val ∧ i.val + d = j.val ∧ j.val < m + n - 1 then 1 else 0 :=
    fun d hd ↦ by rw [Subring.coe_pow]; exact superdiagBlock_pow (m - 1) (m + n - 1) d hd
  have hEY_pow : ∀ d : ℕ, 1 ≤ d → (EY ^ d).1 =
      Matrix.of fun i j ↦ if 0 ≤ i.val ∧ i.val + d = j.val ∧ j.val < m then 1 else 0 :=
    fun d hd ↦ by rw [Subring.coe_pow]; exact superdiagBlock_pow 0 m d hd
  have hEXn : EX ^ n = 0 := Subtype.ext (by ext i j; rw [hEX_pow n hn]; simp; omega)
  have hEYm : EY ^ m = 0 := Subtype.ext (by ext i j; rw [hEY_pow m hm]; simp; omega)
  have hEXY : EX * EY = 0 := Subtype.ext (by
    ext i j; rw [Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [EX, EY, superdiagBlock_apply]; omega)
  let cHom := scalarSubringHom (WangUpperSubring R m n) scalar_mem_wangUpper
  have hc_comm := freeMonoid_lift_commute_scalar scalar_mem_wangUpper EX EY
    (superdiagBlock_zero_or_one (m - 1) (m + n - 1)) (superdiagBlock_zero_or_one 0 m)
  let eval := MonoidAlgebra.liftNCRingHom cHom (FreeMonoid.lift ![EX, EY]) hc_comm
  have heval_x : eval xAlg = EX := by simp [eval, xAlg]
  have heval_y : eval yAlg = EY := by simp [eval, yAlg]
  let φ : FreeNilQuotient R n m →+* WangUpperSubring R m n :=
    liftTwoSidedIdealQuotient {xAlg ^ n, xAlg * yAlg, yAlg ^ m} eval fun _ hx ↦ by
      rcases hx with rfl | rfl | rfl <;>
        simp only [map_pow, map_mul, heval_x, heval_y, hEXn, hEXY, hEYm]
  let xQ : FreeNilQuotient R n m := Ideal.Quotient.mk I.asIdeal xAlg
  let yQ : FreeNilQuotient R n m := Ideal.Quotient.mk I.asIdeal yAlg
  let mkR : R →+* FreeNilQuotient R n m :=
    (Ideal.Quotient.mk I.asIdeal).comp MonoidAlgebra.singleOneRingHom
  let entryBA : Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R → Fin m → Fin n → R :=
    fun M b a ↦ M ⟨m - 1 - b.1, by omega⟩ ⟨m - 1 + a.1, by omega⟩
  let ψ : WangUpperSubring R m n → FreeNilQuotient R n m := fun M ↦
    ∑ b : Fin m, ∑ a : Fin n, mkR (entryBA M.1 b a) * (yQ ^ b.1 * xQ ^ a.1)
  have hψ_add : ∀ A B, ψ (A + B) = ψ A + ψ B := fun A B ↦ by
    dsimp only [ψ, entryBA]; simp only [Subring.coe_add, Matrix.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]
  have hψ_zero : ψ 0 = 0 := by simp [ψ, entryBA]
  have hψ_smul : ∀ (r : R) A, ψ (cHom r * A) = mkR r * ψ A := fun r A ↦ by
    dsimp only [ψ, entryBA]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [upperDiagSubring_mul_apply scalar_mem_wangUpper, map_mul, mul_assoc]
  have hEYX := freeNil_hEYX hm EX EY hEX_pow hEY_pow
  have hentryBA : ∀ (b b' : Fin m) (a a' : Fin n),
      entryBA (EY ^ b'.1 * EX ^ a'.1).1 b a = if b = b' ∧ a = a' then 1 else 0 := by
    intro b b' a a'; dsimp only [entryBA]; rw [hEYX]
    have hb := b.2; have hb' := b'.2; have ha := a.2; have ha' := a'.2
    by_cases hba : b = b' ∧ a = a'
    · rcases hba with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨fun _ ↦ by dsimp [Fin.val]; omega, fun _ ↦ by dsimp [Fin.val]; omega,
        fun _ ↦ rfl, by dsimp [Fin.val]; omega⟩, ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right hba, ite_eq_right]
      rintro ⟨h1, h2, h3, h4⟩; dsimp only at h1 h2 h3 h4
      apply hba; constructor <;> ext <;> omega
  have hφ_mkR : ∀ r : R, φ (mkR r) = cHom r := fun r ↦ by
    dsimp only [φ, mkR, eval]
    rw [RingHom.comp_apply, MonoidAlgebra.singleOneRingHom_apply, liftTwoSidedIdealQuotient_mk]
    change MonoidAlgebra.liftNCRingHom cHom (FreeMonoid.lift ![EX, EY]) hc_comm
      (MonoidAlgebra.single 1 r) = cHom r
    rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
  have hφ_ba : ∀ (b : Fin m) (a : Fin n), φ (yQ ^ b.1 * xQ ^ a.1) = EY ^ b.1 * EX ^ a.1 :=
    fun b a ↦ by
      change φ (Ideal.Quotient.mk I.asIdeal yAlg ^ b.1 *
        Ideal.Quotient.mk I.asIdeal xAlg ^ a.1) = EY ^ b.1 * EX ^ a.1
      rw [map_mul, map_pow, map_pow]
      have hφx : φ (Ideal.Quotient.mk I.asIdeal xAlg) = EX := by
        dsimp only [φ]; rw [liftTwoSidedIdealQuotient_mk]; exact heval_x
      have hφy : φ (Ideal.Quotient.mk I.asIdeal yAlg) = EY := by
        dsimp only [φ]; rw [liftTwoSidedIdealQuotient_mk]; exact heval_y
      rw [hφx, hφy]
  refine RingEquiv.mk ⟨φ, ψ, fun z ↦ ?_, fun M ↦ ?_⟩ φ.map_mul φ.map_add
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hword_form := freeNil_word_form hn hm I xQ yQ rfl rfl
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (by simp [xAlg]))))
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (by simp [yAlg]))))
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (by simp [xAlg, yAlg]))))
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp [hψ_zero]
    | add f g ihf ihg => rw [map_add, map_add, hψ_add, ihf, ihg]
    | single w r =>
      rw [mk_single_split I w r, map_mul]
      rcases hword_form w with h0 | ⟨b', a', hw⟩
      · exact (by simp [h0, hψ_zero])
      · rw [hw]; change ψ (φ (mkR r) * φ (yQ ^ b'.1 * xQ ^ a'.1)) = mkR r * (yQ ^ b'.1 * xQ ^ a'.1)
        rw [hφ_mkR, hφ_ba, hψ_smul]; congr 1; dsimp only [ψ]
        rw [Finset.sum_eq_single b', Finset.sum_eq_single a']
        · rw [hentryBA]; simp
        · intro a _ ha; rw [hentryBA, ite_eq_right (fun h ↦ ha h.2), map_zero, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · intro b _ hb; refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [hentryBA, ite_eq_right (fun h ↦ hb h.1), map_zero, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · apply Subtype.ext; ext i j
    have hφψ : φ (ψ M) = ∑ b : Fin m, ∑ a : Fin n,
        cHom (entryBA M.1 b a) * (EY ^ b.1 * EX ^ a.1) := by
      simp only [ψ, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, hφ_mkR, hφ_ba]
    rw [hφψ, sum_subring_val _ _]
    simp_rw [sum_subring_val _ _, Matrix.sum_apply i j]
    have hterm : ∀ (b : Fin m) (a : Fin n),
        (cHom (entryBA M.1 b a) * (EY ^ b.1 * EX ^ a.1)).1 i j =
        entryBA M.1 b a * (if wangSupportCond n m b a i j then 1 else 0) :=
      fun b a ↦ by rw [upperDiagSubring_mul_apply scalar_mem_wangUpper, hEYX]
    simp_rw [hterm]
    by_cases hji : j < i
    · rw [M.2.1 i j hji]; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      rw [ite_eq_right (fun h ↦ by have := h.2.2.2; have := Fin.lt_def.mp hji; omega), mul_zero]
    · have hij : i.val ≤ j.val := not_lt.mp hji; have hi := i.2; have hj := j.2
      have hpick : ∀ (b₀ : Fin m) (a₀ : Fin n), wangSupportCond n m b₀ a₀ i j →
          (∑ b : Fin m, ∑ a : Fin n,
            entryBA M.1 b a * (if wangSupportCond n m b a i j then (1 : R) else 0)) =
          entryBA M.1 b₀ a₀ := by
        intro b₀ a₀ hc0
        rw [Finset.sum_eq_single b₀, Finset.sum_eq_single a₀]
        · rw [ite_eq_left hc0, mul_one]
        · intro a _ ha; have : a.1 ≠ a₀.1 := Fin.val_ne_of_ne ha
          rw [ite_eq_right (fun h ↦ this (by have := h.2.2.2; have := hc0.2.2.2; omega)),
            mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · intro b _ hb; refine Finset.sum_eq_zero fun a _ ↦ ?_
          have : b.1 ≠ b₀.1 := Fin.val_ne_of_ne hb
          rw [ite_eq_right fun h ↦ ?_, mul_zero]
          obtain ⟨h1, h2, h3, h4⟩ := h
          obtain ⟨h01, h02, h03, h04⟩ := hc0
          rcases Nat.eq_zero_or_pos b.1 with hb0 | hb1 <;>
            rcases Nat.eq_zero_or_pos b₀.1 with hb0' | hb1'
          · exact this (hb0.trans hb0'.symm)
          · have ha0 : a.1 = 0 := by
              by_contra ha1
              have := h2 (by omega); have := h01 hb1'; omega
            have := h01 hb1'; omega
          · have ha0' : a₀.1 = 0 := by
              by_contra ha1'
              have := h02 (by omega); have := h1 hb1; omega
            have := h1 hb1; omega
          · have ha1 : 1 ≤ a.1 := by
              by_contra ha0; have := h1 hb1; have := h02 (by omega); omega
            have ha1' : 1 ≤ a₀.1 := by
              by_contra ha0'; have := h01 hb1'; have := h2 (by omega); omega
            have := h3 ⟨hb1, ha1⟩; have := h03 ⟨hb1', ha1'⟩; omega
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      by_cases hjm : j.val < m
      · rw [hpick ⟨j.val - i.val, by omega⟩ ⟨0, by omega⟩
          ⟨fun _ ↦ by dsimp only; omega, fun h ↦ by dsimp only at h; omega,
           fun h ↦ by dsimp only at h; omega, by dsimp only; omega⟩]
        exact M.2.2.2.1 ⟨m - 1 - (j.val - i.val), by omega⟩ ⟨m - 1, by omega⟩ i j
          (by dsimp only; omega) (by dsimp only; omega) hij hjm (by dsimp only; omega)
      · by_cases him : m - 1 ≤ i.val
        · rw [hpick ⟨0, by omega⟩ ⟨j.val - i.val, by omega⟩
            ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ by dsimp only; omega,
             fun h ↦ by dsimp only at h; omega, by dsimp only; omega⟩]
          exact M.2.2.2.2 ⟨m - 1, by omega⟩ ⟨m - 1 + (j.val - i.val), by omega⟩ i j
            (by dsimp only; omega) (by dsimp only; omega) him hij (by dsimp only; omega)
        · rw [hpick ⟨m - 1 - i.val, by omega⟩ ⟨j.val - (m - 1), by omega⟩
            ⟨fun _ ↦ by dsimp only; omega, fun _ ↦ by dsimp only; omega,
             fun _ ↦ by dsimp only; omega, by dsimp only; omega⟩]
          dsimp only [entryBA]
          exact congrArg₂ M.1 (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma upper_pow_zero_zero {N : ℕ} {R : Type u} [Ring R] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) R) (hA : ∀ i j : Fin N, j < i → A i j = 0) (k : ℕ) :
    (A ^ k) ⟨0, hN⟩ ⟨0, hN⟩ = (A ⟨0, hN⟩ ⟨0, hN⟩) ^ k := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hN⟩]
    · rw [ih]
    · intro j _ hj
      have h0j : (⟨0, hN⟩ : Fin N) < j :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
      rw [hA j ⟨0, hN⟩ h0j, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma wangUpper_zmod2_diag_zero_of_isNilpotent {n m : ℕ} (hnm : 1 ≤ n + m - 1)
    (A : WangUpperSubring (ZMod 2) n m) (hA : IsNilpotent A) (i : Fin (n + m - 1)) :
    A.1 i i = 0 := by
  obtain ⟨k, hk⟩ := hA
  have h00 : (A.1 ^ k) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    rw [← Subring.coe_pow, hk]; rfl
  rw [upper_pow_zero_zero (by omega) A.1 A.2.1 k] at h00
  have ha0 : A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    generalize A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = a at h00
    fin_cases a
    · rfl
    · change (1 : ZMod 2) ^ k = 0 at h00
      rw [one_pow] at h00
      exact absurd h00 (by decide)
  exact (A.2.2.1 i ⟨0, by omega⟩).trans ha0

private def wang23Row0Mat (t : ZMod 2 × ZMod 2 × ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => t.1
    | 0, 2 => t.2.1
    | 0, 3 => t.2.2
    | _, _ => 0

private lemma wang23Row0Mat_of_pos (t : ZMod 2 × ZMod 2 × ZMod 2) {i j : Fin 4}
    (hi : 1 ≤ i.val) : wang23Row0Mat t i j = 0 := by
  fin_cases i
  · exact absurd hi (by decide)
  · rfl
  · rfl
  · rfl

private lemma wang23Row0Mat_diag (t : ZMod 2 × ZMod 2 × ZMod 2) (i : Fin 4) :
    wang23Row0Mat t i i = 0 := by
  fin_cases i <;> rfl

private lemma wang23Row0Mat_mem (t : ZMod 2 × ZMod 2 × ZMod 2) :
    wang23Row0Mat t ∈ WangUpperSubring (ZMod 2) 2 3 := by
  rw [mem_wangUpperSubring_iff]
  refine ⟨fun i j hij ↦ wang23Row0Mat_of_pos t (by have := Fin.lt_def.mp hij; omega),
    fun i j ↦ (wang23Row0Mat_diag t i).trans (wang23Row0Mat_diag t j).symm,
    fun i₁ j₁ i₂ j₂ h1 hj1 h2 hj2 hd ↦ ?_,
    fun i₁ j₁ i₂ j₂ hi1 _ hi2 _ _ ↦
      (wang23Row0Mat_of_pos t hi1).trans (wang23Row0Mat_of_pos t hi2).symm⟩
  by_cases h0 : j₁.val - i₁.val = 0
  · have h1' : i₁ = j₁ := Fin.ext (by omega)
    have h2' : i₂ = j₂ := Fin.ext (by omega)
    subst h1'; subst h2'
    exact (wang23Row0Mat_diag t i₁).trans (wang23Row0Mat_diag t i₂).symm
  · have hi : i₁ = i₂ := Fin.ext (by omega)
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hi; subst hj; rfl

/-- Counterexample showing that the literal statement $\mathrm{B}_{n,m}(R) \cong
\mathrm{S}_{n,m}(R)$ of Lemma 4.28(ii) fails for $R = \mathbb{Z}_2$,
$n = 2$, $m = 3$: the right annihilator of the nilpotent radical has $8$ elements in
$\mathrm{S}_{2,3}(\mathbb{Z}_2)$ but at most $4$ elements in $\mathrm{S}_{3,2}(\mathbb{Z}_2)
\cong \mathrm{B}_{2,3}(\mathbb{Z}_2)$. -/
theorem lem3_27_ii_counterexample_zmod2_2_3 :
    IsEmpty (FreeNilQuotient (ZMod 2) 2 3 ≃+* WangUpperSubring (ZMod 2) 2 3) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : WangUpperSubring (ZMod 2) 2 3 ≃+* WangUpperSubring (ZMod 2) 3 2 :=
    e.symm.trans (freeNilQuotientRingEquiv (ZMod 2) (by omega) (by omega))
  let φ : ZMod 2 × ZMod 2 × ZMod 2 → WangUpperSubring (ZMod 2) 2 3 :=
    fun t ↦ ⟨wang23Row0Mat t, wang23Row0Mat_mem t⟩
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have hM := congrArg Subtype.val h
    have h1 := congrFun (congrFun hM 0) 1
    have h2 := congrFun (congrFun hM 0) 2
    have h3 := congrFun (congrFun hM 0) 3
    rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hφ_nil : ∀ t, IsNilpotent (φ t) := fun t ↦
    ⟨2, Subtype.ext (by
      ext i j
      rw [pow_two, Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
      · have hk : k = 0 := Fin.ext hk0
        subst hk
        have hcol : wang23Row0Mat t i 0 = 0 := by fin_cases i <;> rfl
        simp [φ, hcol]
      · simp [φ, wang23Row0Mat_of_pos t hk1])⟩
  have hφ_ann : ∀ (t : ZMod 2 × ZMod 2 × ZMod 2) (y : WangUpperSubring (ZMod 2) 2 3),
      IsNilpotent y → y * φ t = 0 := by
    intro t y hy
    have hy0 : y.1 0 0 = 0 := wangUpper_zmod2_diag_zero_of_isNilpotent (by omega) y hy 0
    have hycol0 : ∀ i : Fin 4, y.1 i 0 = 0 := fun i ↦ by
      fin_cases i
      · exact hy0
      · exact y.2.1 1 0 (by decide)
      · exact y.2.1 2 0 (by decide)
      · exact y.2.1 3 0 (by decide)
    apply Subtype.ext; ext i j
    rw [Subring.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
    · have hk : k = 0 := Fin.ext hk0; subst hk; simp [hycol0 i]
    · simp [φ, wang23Row0Mat_of_pos t hk1]
  let y₁ : WangUpperSubring (ZMod 2) 3 2 :=
    ⟨superdiagBlock 4 (ZMod 2) 0 3, superdiagBlock_mem_wangUpper 0 3 (Or.inr ⟨rfl, rfl⟩)⟩
  have hy₁_nil : IsNilpotent y₁ :=
    ⟨3, Subtype.ext (by
      ext i j
      rw [Subring.coe_pow, superdiagBlock_pow 0 3 3 (by omega)]
      simp; omega)⟩
  have hkill : ∀ t : ZMod 2 × ZMod 2 × ZMod 2,
      let z := e' (φ t)
      (∀ i : Fin 4, z.1 i i = 0) ∧
      z.1 0 1 = 0 ∧ z.1 1 2 = 0 ∧ z.1 1 3 = 0 ∧ z.1 2 3 = 0 := by
    intro t
    set z := e' (φ t)
    have hz_nil : IsNilpotent z := by
      obtain ⟨k, hk⟩ := hφ_nil t
      exact ⟨k, by rw [← map_pow, hk, map_zero]⟩
    have hz_diag : ∀ i : Fin 4, z.1 i i = 0 :=
      wangUpper_zmod2_diag_zero_of_isNilpotent (by omega) z hz_nil
    have hy₁_pre : IsNilpotent (e'.symm y₁) := by
      obtain ⟨k, hk⟩ := hy₁_nil
      exact ⟨k, by rw [← map_pow, hk, map_zero]⟩
    have hy₁z : y₁ * z = 0 := by
      have h0 : e'.symm y₁ * φ t = 0 := hφ_ann t (e'.symm y₁) hy₁_pre
      have := congrArg e' h0
      simpa [z] using this
    have hz12 : z.1 1 2 = 0 := by
      have h := congrFun (congrFun (congrArg Subtype.val hy₁z) 0) 2
      simpa [y₁, Matrix.mul_apply, Fin.sum_univ_four, superdiagBlock_apply] using h
    have hz13 : z.1 1 3 = 0 := by
      have h := congrFun (congrFun (congrArg Subtype.val hy₁z) 0) 3
      simpa [y₁, Matrix.mul_apply, Fin.sum_univ_four, superdiagBlock_apply] using h
    have hz23 : z.1 2 3 = 0 := by
      have h := congrFun (congrFun (congrArg Subtype.val hy₁z) 1) 3
      simpa [y₁, Matrix.mul_apply, Fin.sum_univ_four, superdiagBlock_apply] using h
    have hz01 : z.1 0 1 = 0 := by
      have htoep := z.2.2.2.1 0 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      exact htoep.trans hz12
    exact ⟨hz_diag, hz01, hz12, hz13, hz23⟩
  let g : ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 :=
    fun t ↦ ((e' (φ t)).1 0 2, (e' (φ t)).1 0 3)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    have h02 : (e' (φ t₁)).1 0 2 = (e' (φ t₂)).1 0 2 := congrArg Prod.fst h
    have h03 : (e' (φ t₁)).1 0 3 = (e' (φ t₂)).1 0 3 := congrArg Prod.snd h
    obtain ⟨hd₁, h01₁, h12₁, h13₁, h23₁⟩ := hkill t₁
    obtain ⟨hd₂, h01₂, h12₂, h13₂, h23₂⟩ := hkill t₂
    have heq : e' (φ t₁) = e' (φ t₂) := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j
      · exact (hd₁ 0).trans (hd₂ 0).symm
      · exact h01₁.trans h01₂.symm
      · exact h02
      · exact h03
      · exact ((e' (φ t₁)).2.1 1 0 (by decide)).trans ((e' (φ t₂)).2.1 1 0 (by decide)).symm
      · exact (hd₁ 1).trans (hd₂ 1).symm
      · exact h12₁.trans h12₂.symm
      · exact h13₁.trans h13₂.symm
      · exact ((e' (φ t₁)).2.1 2 0 (by decide)).trans ((e' (φ t₂)).2.1 2 0 (by decide)).symm
      · exact ((e' (φ t₁)).2.1 2 1 (by decide)).trans ((e' (φ t₂)).2.1 2 1 (by decide)).symm
      · exact (hd₁ 2).trans (hd₂ 2).symm
      · exact h23₁.trans h23₂.symm
      · exact ((e' (φ t₁)).2.1 3 0 (by decide)).trans ((e' (φ t₂)).2.1 3 0 (by decide)).symm
      · exact ((e' (φ t₁)).2.1 3 1 (by decide)).trans ((e' (φ t₂)).2.1 3 1 (by decide)).symm
      · exact ((e' (φ t₁)).2.1 3 2 (by decide)).trans ((e' (φ t₂)).2.1 3 2 (by decide)).symm
      · exact (hd₁ 3).trans (hd₂ 3).symm
    exact hφ_inj (e'.injective heq)
  have hcard := Fintype.card_le_of_injective g hg_inj
  simp [Fintype.card_prod, ZMod.card] at hcard

end FreeNilQuotientSection

end Papers.arxiv_2404_10651
