module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Ziling Heng, Chengju Li,
   Cunsheng Ding, "More MDS codes of non-Reed-Solomon type", arXiv:2401.03391 (v1),
   https://arxiv.org/abs/2401.03391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03391.GeneralizedVandermonde
public import Papers.arxiv_2401_03391.RothLempel
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-!
# MDS Characterization of the Extended Code $\mathcal{C}_2$

This module formalizes Section IV of Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding,
*"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`), in Lean with standard Lean
axioms:
* The bundled four-part necessary and sufficient MDS condition (`IsC2MDSCondition`,
  `isC2MDSCondition_def`, `isC2MDSCondition_iff`) together with decidability instances
  (`instDecidableIsSumAvoidingSet`, `instDecidableIsC2MDSCondition`).
* Explicit determinant formulas for the $k \times k$ generator submatrices $B_1, B_2, B_3, B_4$
  (`c2SubmatrixB1`..`c2SubmatrixB4`, `det_c2SubmatrixB1`..`det_c2SubmatrixB4`).
* Theorem 7: the full necessary and sufficient characterization of when the
  extended code $\mathcal{C}_2(\boldsymbol{\alpha}, \delta, \tau, \pi, k)$ is Maximum Distance
  Separable (`isMDS_c2Code_iff`, `isMDS_c2Code_iff_isC2MDSCondition`) and an MDS code of
  non-Reed–Solomon type (`isMDS_and_not_isEquivalentReedSolomon_c2Code_iff`).

## Source correspondence

* `main.tex`: Section IV (lines 394–547), Theorem 7.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_03391

open Finset Function Matrix Polynomial TauCeti
open scoped Matrix

/-! ### 1. Section IV: MDS characterization conditions -/

section MDSConditions

/-- The bundled four-part necessary and sufficient condition for $\mathcal{C}_2(\boldsymbol{\alpha},
\delta, \tau, \pi, k)$ to be Maximum Distance Separable. -/
def IsC2MDSCondition {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : Prop :=
  IsSumAvoidingSet α (k - 1) δ ∧ IsSumAvoidingSet α (k - 2) τ ∧
    (∀ I : Finset (Fin n), I.card = k - 1 → subsetPairProdSum α I + π ≠ τ * subsetSum α I) ∧
    (∀ I : Finset (Fin n), I.card = k - 2 →
      π + δ * subsetSum α I ≠ τ * δ + subsetSqSum α I + subsetPairProdSum α I)

/-- Defining expansion of `IsC2MDSCondition`. -/
theorem isC2MDSCondition_def {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : IsC2MDSCondition α δ τ π k ↔
      IsSumAvoidingSet α (k - 1) δ ∧ IsSumAvoidingSet α (k - 2) τ ∧
        (∀ I : Finset (Fin n), I.card = k - 1 → subsetPairProdSum α I + π ≠ τ * subsetSum α I) ∧
        (∀ I : Finset (Fin n), I.card = k - 2 →
          π + δ * subsetSum α I ≠ τ * δ + subsetSqSum α I + subsetPairProdSum α I) := by rfl

/-- Characterization of `IsC2MDSCondition α δ τ π k` by its four subset-sum conditions. -/
@[simp, grind =] theorem isC2MDSCondition_iff {F : Type*} [CommSemiring F] {n : ℕ}
    {α : Fin n → F} {δ τ π : F} {k : ℕ} : IsC2MDSCondition α δ τ π k ↔
      IsSumAvoidingSet α (k - 1) δ ∧ IsSumAvoidingSet α (k - 2) τ ∧
        (∀ I : Finset (Fin n), I.card = k - 1 → subsetPairProdSum α I + π ≠ τ * subsetSum α I) ∧
        (∀ I : Finset (Fin n), I.card = k - 2 →
          π + δ * subsetSum α I ≠ τ * δ + subsetSqSum α I + subsetPairProdSum α I) := by rfl

/-- Decidability of `IsSumAvoidingSet α m δ` over a type with decidable equality. -/
instance instDecidableIsSumAvoidingSet {F : Type*} [AddCommMonoid F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (m : ℕ) (δ : F) : Decidable (IsSumAvoidingSet α m δ) :=
  decidable_of_iff' _ (isSumAvoidingSet_def α m δ)

/-- Decidability of `IsC2MDSCondition α δ τ π k` over a commutative semiring with decidable
equality. -/
instance instDecidableIsC2MDSCondition {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : Decidable (IsC2MDSCondition α δ τ π k) :=
  decidable_of_iff' _ (isC2MDSCondition_def α δ τ π k)

end MDSConditions

/-! ### 2. Explicit determinant formulas for the submatrices $B_1, B_2, B_3, B_4$ -/

section SubmatrixDeterminants

/-- The $(m + 1) \times (m + 1)$ submatrix $B_1$ from Case (3) of the MDS proof ($k = m + 1$). -/
def c2SubmatrixB1 {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (δ : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun r : Fin (m + 1) ↦
    Fin.lastCases (if (r : ℕ) = m - 1 then 1 else if (r : ℕ) = m then δ else 0)
      (fun c : Fin m ↦ x c ^ (r : ℕ))

/-- The $(m + 1) \times (m + 1)$ submatrix $B_2$ from Case (4) of the MDS proof ($k = m + 1$). -/
def c2SubmatrixB2 {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (τ π : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun r : Fin (m + 1) ↦ Fin.lastCases
    (if (r : ℕ) = m - 2 then 1 else if (r : ℕ) = m - 1 then τ else if (r : ℕ) = m then π else 0)
    (fun c : Fin m ↦ x c ^ (r : ℕ))

/-- The $(m + 2) \times (m + 2)$ submatrix $B_3$ from Case (6) of the MDS proof ($k = m + 2$). -/
def c2SubmatrixB3 {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (τ π : R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun r : Fin (m + 2) ↦ Fin.lastCases (if (r : ℕ) = m + 1 then 1 else 0)
    (Fin.lastCases (if (r : ℕ) = m - 1 then 1 else if (r : ℕ) = m then τ
      else if (r : ℕ) = m + 1 then π else 0) (fun c : Fin m ↦ x c ^ (r : ℕ)))

/-- The $(m + 2) \times (m + 2)$ submatrix $B_4$ from Case (7) of the MDS proof ($k = m + 2$). -/
def c2SubmatrixB4 {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (δ τ π : R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun r : Fin (m + 2) ↦ Fin.lastCases
    (if (r : ℕ) = m - 1 then 1 else if (r : ℕ) = m then τ else if (r : ℕ) = m + 1 then π else 0)
    (Fin.lastCases (if (r : ℕ) = m then 1 else if (r : ℕ) = m + 1 then δ else 0)
      (fun c : Fin m ↦ x c ^ (r : ℕ)))

private def vandermondeWithLastCol {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (v : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun r : Fin (m + 1) ↦ Fin.lastCases (v r) (fun c : Fin m ↦ x c ^ (r : ℕ))

private def vandermondeRowMinor {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (r : Fin (m + 1)) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i c ↦ x c ^ (r.succAbove i : ℕ)

private lemma det_vandermondeWithLastCol {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (v : Fin (m + 1) → R) : (vandermondeWithLastCol x v).det =
      ∑ r : Fin (m + 1), (-1 : R) ^ ((r : ℕ) + m) * v r * (vandermondeRowMinor x r).det := by
  rw [Matrix.det_succ_column _ (Fin.last m)]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsub : (vandermondeWithLastCol x v).submatrix r.succAbove (Fin.last m).succAbove =
      vandermondeRowMinor x r := by
    ext i c; simp [vandermondeWithLastCol, vandermondeRowMinor, Fin.succAbove_last]
  rw [hsub]; simp [vandermondeWithLastCol]

private lemma det_paperVandermonde_snoc_X {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) :
    (paperVandermonde (Fin.snoc (fun i : Fin m ↦ C (x i)) (X : R[X]))).det =
      C (paperVandermonde x).det * ∏ i : Fin m, (X - C (x i)) := by
  let xX : Fin (m + 1) → R[X] := Fin.snoc (fun i : Fin m ↦ C (x i)) X
  rw [det_paperVandermonde xX, Fin.prod_univ_castSucc,
    Finset.prod_eq_one fun j hj ↦ False.elim ((Fin.le_last j).not_gt (Finset.mem_Ioi.mp hj)),
    mul_one]
  have hinner : ∀ i : Fin m, ∏ j ∈ Finset.Ioi i.castSucc, (xX j - xX i.castSucc) =
      (∏ j ∈ Finset.Ioi i, C (x j - x i)) * (X - C (x i)) := fun i ↦ by
    have hflt1 : Finset.Ioi i.castSucc =
        Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j) := by ext j; simp
    have hflt2 : Finset.Ioi i = Finset.univ.filter (fun j : Fin m ↦ i < j) := by ext j; simp
    rw [hflt1, hflt2, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp [xX, Fin.castSucc_lt_last, map_sub]
  simp_rw [hinner]; rw [Finset.prod_mul_distrib, det_paperVandermonde, map_prod]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ (map_prod C _ _).symm

private lemma sign_mul_det_vandermondeRowMinor {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (r : Fin (m + 1)) : (-1 : R) ^ ((r : ℕ) + m) * (vandermondeRowMinor x r).det =
      (∏ i : Fin m, (X - C (x i))).coeff (r : ℕ) * (paperVandermonde x).det := by
  let xX : Fin (m + 1) → R[X] := Fin.snoc (fun i : Fin m ↦ C (x i)) X
  have heq : paperVandermonde xX =
      vandermondeWithLastCol (fun i : Fin m ↦ C (x i)) (fun i : Fin (m + 1) ↦ X ^ (i : ℕ)) := by
    ext i j; induction j using Fin.lastCases <;> simp [xX, vandermondeWithLastCol]
  have hdet := det_paperVandermonde_snoc_X x; rw [heq, det_vandermondeWithLastCol] at hdet
  have hminor : ∀ i : Fin (m + 1),
      (vandermondeRowMinor (fun c : Fin m ↦ (C (x c) : R[X])) i).det =
        C (vandermondeRowMinor x i).det := fun i ↦ by
    refine Eq.trans ?_ (RingHom.map_det C (vandermondeRowMinor x i)).symm
    congr 1; ext a b; simp [vandermondeRowMinor, RingHom.mapMatrix_apply]
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (r : ℕ)) hdet
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single r] at hcoeff
  · rw [hminor r] at hcoeff
    have hrw : (-1 : R[X]) ^ ((r : ℕ) + m) * X ^ (r : ℕ) * C (vandermondeRowMinor x r).det =
        C ((-1 : R) ^ ((r : ℕ) + m) * (vandermondeRowMinor x r).det) * X ^ (r : ℕ) := by
      rw [map_mul, map_pow, map_neg, map_one]; ring
    rw [hrw, Polynomial.coeff_C_mul_X_pow] at hcoeff
    simp only [↓reduceIte, mul_comm (paperVandermonde x).det] at hcoeff; exact hcoeff
  · intro i _ hir; rw [hminor i]
    have hrw : (-1 : R[X]) ^ ((i : ℕ) + m) * X ^ (i : ℕ) * C (vandermondeRowMinor x i).det =
        C ((-1 : R) ^ ((i : ℕ) + m) * (vandermondeRowMinor x i).det) * X ^ (i : ℕ) := by
      rw [map_mul, map_pow, map_neg, map_one]; ring
    rw [hrw, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hir (Fin.ext h').symm))]
  · simp

private lemma det_vandermondeWithLastCol_eq_sum_coeff {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (v : Fin (m + 1) → R) : (vandermondeWithLastCol x v).det =
      (∑ r : Fin (m + 1), v r * (∏ i : Fin m, (X - C (x i))).coeff (r : ℕ)) *
        (paperVandermonde x).det := by
  rw [det_vandermondeWithLastCol, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_right_comm _ (v r), sign_mul_det_vandermondeRowMinor]; ring

/-- **Determinant of $B_1$ (Case 3 of the proof of Theorem 7)**. -/
theorem det_c2SubmatrixB1 {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → R) (δ : R) :
    (c2SubmatrixB1 x δ).det = (δ - ∑ i : Fin m, x i) * (paperVandermonde x).det := by
  change (vandermondeWithLastCol x
    (fun r : Fin (m + 1) ↦ if (r : ℕ) = m - 1 then 1 else if (r : ℕ) = m then δ else 0)).det = _
  rw [det_vandermondeWithLastCol_eq_sum_coeff]; congr 1
  let r₁ : Fin (m + 1) := ⟨m - 1, by omega⟩; let r₂ : Fin (m + 1) := ⟨m, by omega⟩
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin (m + 1))))]
  · rw [Finset.sum_pair hr₁₂]
    have hc₂ : (∏ i : Fin m, (X - C (x i))).coeff m = 1 := by
      simpa [Fintype.card_fin] using coeff_prod_X_sub_C_self x Finset.univ
    have hc₁ : (∏ i : Fin m, (X - C (x i))).coeff (m - 1) = - ∑ i : Fin m, x i := by
      simpa [Fintype.card_fin, subsetSum_def] using
        coeff_prod_X_sub_C_sub_one x Finset.univ (by simp [hm])
    simp only [r₁, r₂, ↓reduceIte, show m ≠ m - 1 by omega, one_mul, hc₁, hc₂, mul_one]; ring
  · intro r _ hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [show (r : ℕ) ≠ m - 1 from fun h ↦ hr.1 (Fin.ext h),
      show (r : ℕ) ≠ m from fun h ↦ hr.2 (Fin.ext h)]

/-- **Determinant of $B_2$ (Case 4 of the proof of Theorem 7)**. -/
theorem det_c2SubmatrixB2 {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (x : Fin m → R) (τ π : R) : (c2SubmatrixB2 x τ π).det =
      (π - τ * (∑ i : Fin m, x i) + subsetPairProdSum x Finset.univ) *
        (paperVandermonde x).det := by
  change (vandermondeWithLastCol x
    (fun r : Fin (m + 1) ↦ if (r : ℕ) = m - 2 then 1 else if (r : ℕ) = m - 1 then τ
      else if (r : ℕ) = m then π else 0)).det = _
  rw [det_vandermondeWithLastCol_eq_sum_coeff]; congr 1
  let r₀ : Fin (m + 1) := ⟨m - 2, by omega⟩
  let r₁ : Fin (m + 1) := ⟨m - 1, by omega⟩; let r₂ : Fin (m + 1) := ⟨m, by omega⟩
  have hr₀₁ : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
  have hr₀₂ : r₀ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₂] at this; omega
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({r₀, r₁, r₂} : Finset (Fin (m + 1))))]
  · rw [Finset.sum_insert (by simp [hr₀₁, hr₀₂]), Finset.sum_pair hr₁₂]
    have hc₂ : (∏ i : Fin m, (X - C (x i))).coeff m = 1 := by
      simpa [Fintype.card_fin] using coeff_prod_X_sub_C_self x Finset.univ
    have hc₁ : (∏ i : Fin m, (X - C (x i))).coeff (m - 1) = - ∑ i : Fin m, x i := by
      simpa [Fintype.card_fin, subsetSum_def] using
        coeff_prod_X_sub_C_sub_one x Finset.univ (by simp; omega)
    have hc₀ : (∏ i : Fin m, (X - C (x i))).coeff (m - 2) = subsetPairProdSum x Finset.univ := by
      simpa [Fintype.card_fin] using
        coeff_prod_X_sub_C_sub_two x Finset.univ (by simp [hm])
    simp only [r₀, r₁, r₂, ↓reduceIte, show m - 1 ≠ m - 2 by omega, show m ≠ m - 2 by omega,
      show m ≠ m - 1 by omega, one_mul, hc₀, hc₁, hc₂, mul_one]; ring
  · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [show (r : ℕ) ≠ m - 2 from fun h ↦ hr.1 (Fin.ext h),
      show (r : ℕ) ≠ m - 1 from fun h ↦ hr.2.1 (Fin.ext h),
      show (r : ℕ) ≠ m from fun h ↦ hr.2.2 (Fin.ext h)]

/-- **Determinant of $B_3$ (Case 6 of the proof of Theorem 7)**. -/
theorem det_c2SubmatrixB3 {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → R) (τ π : R) :
    (c2SubmatrixB3 x τ π).det = (τ - ∑ i : Fin m, x i) * (paperVandermonde x).det := by
  rw [Matrix.det_succ_column _ (Fin.last (m + 1)), Finset.sum_eq_single (Fin.last (m + 1))]
  · have hsign : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
      change (-1 : R) ^ ((m + 1) + (m + 1)) = 1; rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsub : (c2SubmatrixB3 x τ π).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last (m + 1)).succAbove = c2SubmatrixB1 x τ := by
      ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      induction j using Fin.lastCases <;> simp [c2SubmatrixB3, c2SubmatrixB1, ne_of_lt i.2]
    rw [hsign, show c2SubmatrixB3 x τ π (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 by
      simp [c2SubmatrixB3], hsub, one_mul, one_mul, det_c2SubmatrixB1 hm]
  · intro r _ hr
    rw [show c2SubmatrixB3 x τ π r (Fin.last (m + 1)) = 0 by
      simp [c2SubmatrixB3, show (r : ℕ) ≠ m + 1 from fun h ↦ hr (Fin.ext h)], mul_zero, zero_mul]
  · simp

private lemma det_vandermonde_skip_two_rows {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → R) : (Matrix.of fun (i c : Fin m) ↦
      x c ^ (if (i : ℕ) = m - 1 then m + 1 else (i : ℕ))).det =
      (subsetSqSum x Finset.univ + subsetPairProdSum x Finset.univ) *
        (paperVandermonde x).det := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩; by_cases hl : 1 ≤ l
  · have heq : (Matrix.of fun (i c : Fin (l + 1)) ↦
        x c ^ (if (i : ℕ) = l then l + 2 else (i : ℕ))) =
        genVandermonde (fun j : Fin l ↦ if (j : ℕ) + 1 = l then l + 2 else (j : ℕ) + 1) x := by
      ext i c; refine Fin.cases ?_ (fun j ↦ by simp) i; simp [show (0 : ℕ) ≠ l by omega]
    rw [Nat.add_sub_cancel, heq, det_genVandermonde_skip_two hl x,
      ← subsetSqSum_def, ← subsetPairProdSum_def]
  · obtain rfl : l = 0 := by omega
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl, subsetSqSum_singleton,
      subsetPairProdSum_singleton, add_zero, Matrix.det_fin_one, Matrix.det_fin_one]; simp

/-- **Determinant of $B_4$ (Case 7 of the proof of Theorem 7)**:
$\det(B_4) = (\pi - \tau \delta + \delta \sum_{i=1}^m x_i -
(\sum_{i=1}^m x_i^2 + \sum_{1 \le i < j \le m} x_i x_j)) \det V(x_1, \dots, x_m)$ for $1 \le m$. -/
theorem det_c2SubmatrixB4 {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → R) (δ τ π : R) : (c2SubmatrixB4 x δ τ π).det =
      (π - τ * δ + δ * (∑ i : Fin m, x i) -
        (subsetSqSum x Finset.univ + subsetPairProdSum x Finset.univ)) *
        (paperVandermonde x).det := by
  let j₂ : Fin (m + 2) := (Fin.last m).castSucc
  let r₁ : Fin (m + 2) := (Fin.last m).castSucc; let r₂ : Fin (m + 2) := Fin.last (m + 1)
  have hr₁₂ : r₁ ≠ r₂ := Fin.castSucc_ne_last (Fin.last m)
  rw [Matrix.det_succ_column _ j₂,
    ← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin (m + 2))))]
  · rw [Finset.sum_pair hr₁₂]
    have hsign₁ : (-1 : R) ^ ((r₁ : ℕ) + (j₂ : ℕ)) = 1 := by
      change (-1 : R) ^ (m + m) = 1; rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsign₂ : (-1 : R) ^ ((r₂ : ℕ) + (j₂ : ℕ)) = -1 := by
      change (-1 : R) ^ (m + 1 + m) = -1
      rw [show m + 1 + m = 2 * m + 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one]
    have hj_last : j₂.succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last]
    have hj_cast : ∀ c : Fin m, j₂.succAbove c.castSucc = c.castSucc.castSucc := fun c ↦
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr c.2)
    have hsub₂ : (c2SubmatrixB4 x δ τ π).submatrix r₂.succAbove j₂.succAbove =
        c2SubmatrixB1 x τ := by
      ext i j; simp only [Matrix.submatrix_apply, r₂, Fin.succAbove_last]
      induction j using Fin.lastCases with
      | last => rw [hj_last]; simp [c2SubmatrixB4, c2SubmatrixB1, ne_of_lt i.2]
      | cast c => rw [hj_cast c]; simp [c2SubmatrixB4, c2SubmatrixB1]
    have hsub₁_det : ((c2SubmatrixB4 x δ τ π).submatrix r₁.succAbove j₂.succAbove).det =
        (π - (subsetSqSum x Finset.univ + subsetPairProdSum x Finset.univ)) *
          (paperVandermonde x).det := by
      let M₁ := (c2SubmatrixB4 x δ τ π).submatrix r₁.succAbove j₂.succAbove; change M₁.det = _
      let i₁ : Fin (m + 1) := ⟨m - 1, by omega⟩; let i₂ : Fin (m + 1) := Fin.last m
      have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
      rw [Matrix.det_succ_column M₁ (Fin.last m),
        ← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin (m + 1))))]
      · rw [Finset.sum_pair hi₁₂]
        have hs₁ : (-1 : R) ^ ((i₁ : ℕ) + (Fin.last m : ℕ)) = -1 := by
          change (-1 : R) ^ (m - 1 + m) = -1
          rw [show m - 1 + m = 2 * (m - 1) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
            one_mul, pow_one]
        have hr₁_i₁ : r₁.succAbove i₁ = ⟨m - 1, by omega⟩ := by
          ext; rw [Fin.succAbove_of_castSucc_lt]; · rfl
          · rw [Fin.lt_def]; change m - 1 < m; omega
        have he₁ : M₁ i₁ (Fin.last m) = 1 := by
          dsimp [M₁]; rw [hr₁_i₁, hj_last]; simp [c2SubmatrixB4]
        have he₂ : M₁ i₂ (Fin.last m) = π := by
          dsimp [M₁, i₂]; rw [hj_last]; simp [c2SubmatrixB4, show m + 1 ≠ m - 1 by omega]
        have hmin₂ : M₁.submatrix i₂.succAbove (Fin.last m).succAbove = paperVandermonde x := by
          ext a c; dsimp [M₁, i₂]; rw [Fin.succAbove_last, hj_cast c, hj_cast a]
          simp [c2SubmatrixB4]
        have hmin₁ : M₁.submatrix i₁.succAbove (Fin.last m).succAbove =
            Matrix.of fun (a c : Fin m) ↦ x c ^ (if (a : ℕ) = m - 1 then m + 1 else (a : ℕ)) := by
          ext a c; by_cases ha : (a : ℕ) = m - 1
          · have hle : i₁ ≤ a.castSucc := by
              rw [Fin.le_iff_val_le_val]; change m - 1 ≤ (a : ℕ); omega
            have ha' : i₁.succAbove a = i₂ := by
              ext; rw [Fin.succAbove_of_le_castSucc _ _ hle]; change (a : ℕ) + 1 = m; omega
            dsimp [M₁]; rw [Fin.succAbove_last, hj_cast c, ha',
              show r₁.succAbove i₂ = Fin.last (m + 1) from hj_last]; simp [c2SubmatrixB4, ha]
          · have hlt : a.castSucc < i₁ := by rw [Fin.lt_def]; change (a : ℕ) < m - 1; omega
            dsimp [M₁]; rw [Fin.succAbove_last, hj_cast c, Fin.succAbove_of_castSucc_lt _ _ hlt,
              hj_cast a]; simp [c2SubmatrixB4, ha]
        have hs₂ : (-1 : R) ^ ((i₂ : ℕ) + (Fin.last m : ℕ)) = 1 := hsign₁
        rw [hs₁, hs₂, he₁, he₂, hmin₁, hmin₂, det_vandermonde_skip_two_rows hm]; ring
      · intro i _ hi; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hlt : i.castSucc < r₁ := by
          have : (i : ℕ) ≠ m := fun h ↦ hi.2 (Fin.ext h)
          rw [Fin.lt_def]; change (i : ℕ) < m; omega
        rw [show M₁ i (Fin.last m) = 0 by
          dsimp [M₁]; rw [Fin.succAbove_of_castSucc_lt _ _ hlt, hj_last]
          simp [c2SubmatrixB4, show (i : ℕ) ≠ m - 1 from fun h ↦ hi.1 (Fin.ext h),
            show (i : ℕ) ≠ m from fun h ↦ hi.2 (Fin.ext h), show (i : ℕ) ≠ m + 1 by omega],
          mul_zero, zero_mul]
    rw [hsign₁, hsign₂, show c2SubmatrixB4 x δ τ π r₁ j₂ = 1 by simp [c2SubmatrixB4, r₁, j₂],
      show c2SubmatrixB4 x δ τ π r₂ j₂ = δ by simp [c2SubmatrixB4, r₂, j₂],
      hsub₂, hsub₁_det, det_c2SubmatrixB1 hm]; ring
  · intro r _ hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [show c2SubmatrixB4 x δ τ π r j₂ = 0 by
      simp [c2SubmatrixB4, j₂, show (r : ℕ) ≠ m from fun h ↦ hr.1 (Fin.ext h),
        show (r : ℕ) ≠ m + 1 from fun h ↦ hr.2 (Fin.ext h)], mul_zero, zero_mul]

end SubmatrixDeterminants

/-! ### 3. Section IV: Theorem 7 — MDS characterization for $\mathcal{C}_2$ -/

section Theorem7

/-- First `n` coordinates of `a ᵥ* c2Matrix α δ τ π k`. -/
theorem vecMul_c2Matrix_castSucc_castSucc_castSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) (a : Fin k → F) (i : Fin n) :
    (a ᵥ* c2Matrix α δ τ π k) i.castSucc.castSucc.castSucc =
      ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) := by
  have hcol : (c2Matrix α δ τ π k).col i.castSucc.castSucc.castSucc =
      (rothLempelMatrix α δ k).col i.castSucc.castSucc := by ext r; simp
  rw [Matrix.vecMul_apply, hcol, ← Matrix.vecMul_apply, vecMul_rothLempelMatrix_castSucc_castSucc]

/-- Coordinate of `a ᵥ* c2Matrix α δ τ π k` at `(Fin.last n).castSucc.castSucc` when `1 ≤ k`. -/
theorem vecMul_c2Matrix_castSucc_castSucc_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) {k : ℕ} (hk1 : 1 ≤ k) (a : Fin k → F) :
    (a ᵥ* c2Matrix α δ τ π k) (Fin.last n).castSucc.castSucc = a ⟨k - 1, by omega⟩ := by
  have hcol : (c2Matrix α δ τ π k).col (Fin.last n).castSucc.castSucc =
      (rothLempelMatrix α δ k).col (Fin.last n).castSucc := by ext r; simp
  rw [Matrix.vecMul_apply, hcol, ← Matrix.vecMul_apply,
    vecMul_rothLempelMatrix_castSucc_last α δ hk1 a]

/-- Coordinate of `a ᵥ* c2Matrix α δ τ π k` at `(Fin.last (n + 1)).castSucc` when `2 ≤ k`. -/
theorem vecMul_c2Matrix_castSucc_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) {k : ℕ} (hk2 : 2 ≤ k) (a : Fin k → F) :
    (a ᵥ* c2Matrix α δ τ π k) (Fin.last (n + 1)).castSucc =
      a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ := by
  have hcol : (c2Matrix α δ τ π k).col (Fin.last (n + 1)).castSucc =
      (rothLempelMatrix α δ k).col (Fin.last (n + 1)) := by ext r; simp
  rw [Matrix.vecMul_apply, hcol, ← Matrix.vecMul_apply, vecMul_rothLempelMatrix_last α δ hk2 a]

private def c2Case7Poly {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) : F[X] :=
  (X + C (subsetSum α I - δ)) * ∏ i ∈ I, (X - C (α i))

private lemma c2Case7Poly_eval_eq_zero {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) {i : Fin n} (hi : i ∈ I) :
    (c2Case7Poly α δ I).eval (α i) = 0 := by
  have h0 : (∏ j ∈ I, (X - C (α j))).eval (α i) = 0 := Lagrange.eval_nodal_at_node (v := α) hi
  rw [c2Case7Poly, Polynomial.eval_mul, h0, mul_zero]

private lemma c2Case7Poly_eq {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) : c2Case7Poly α δ I =
      (∏ i ∈ I, (X - C (α i))) * X + C (subsetSum α I - δ) * ∏ i ∈ I, (X - C (α i)) := by
  simp [c2Case7Poly]; ring

private lemma c2Case7Poly_coeff_of_gt {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) {m : ℕ} (hm : I.card + 1 < m) :
    (c2Case7Poly α δ I).coeff m = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [c2Case7Poly_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
    coeff_prod_X_sub_C_eq_zero_of_lt α I (by omega),
    coeff_prod_X_sub_C_eq_zero_of_lt α I (by omega), mul_zero, add_zero]

private lemma c2Case7Poly_coeff_succ {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) :
    (c2Case7Poly α δ I).coeff (I.card + 1) = 1 := by
  rw [c2Case7Poly_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
    coeff_prod_X_sub_C_self α I, coeff_prod_X_sub_C_eq_zero_of_lt α I (Nat.lt_succ_self I.card),
    mul_zero, add_zero]

private lemma c2Case7Poly_coeff_self {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) : (c2Case7Poly α δ I).coeff I.card = -δ := by
  rw [c2Case7Poly_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    coeff_prod_X_sub_C_mul_X_self α I, coeff_prod_X_sub_C_self α I]; ring

private lemma c2Case7Poly_coeff_sub_one {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ : F) (I : Finset (Fin n)) (hI : 1 ≤ I.card) :
    (c2Case7Poly α δ I).coeff (I.card - 1) =
      δ * subsetSum α I - subsetSqSum α I - subsetPairProdSum α I := by
  have hrw : c2Case7Poly α δ I * X = (∏ i ∈ I, (X - C (α i))) * X * X +
      C (subsetSum α I - δ) * ((∏ i ∈ I, (X - C (α i))) * X) := by rw [c2Case7Poly_eq]; ring
  rw [← Polynomial.coeff_mul_X, Nat.sub_add_cancel hI, hrw, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, coeff_prod_X_sub_C_mul_X_mul_X_self α I,
    coeff_prod_X_sub_C_mul_X_self α I]; linear_combination -subsetSum_sq α I

private lemma ncard_support_le_of_vanish_on_c2 {F : Type*} [Field F] {n k : ℕ}
    {x : Fin (n + 3) → F} (I : Finset (Fin n)) (T : Finset (Fin (n + 3)))
    (hI : ∀ i ∈ I, x i.castSucc.castSucc.castSucc = 0) (hT : ∀ j ∈ T, x j = 0)
    (hdisj : ∀ i ∈ I, i.castSucc.castSucc.castSucc ∉ T) (hcard : I.card + T.card = k) :
    (Function.support x).ncard ≤ n + 3 - k := by
  classical
  let ι : Fin n ↪ Fin (n + 3) := ⟨fun i : Fin n ↦ i.castSucc.castSucc.castSucc,
    ((Fin.castSucc_injective (n + 2)).comp (Fin.castSucc_injective (n + 1))).comp
      (Fin.castSucc_injective n)⟩
  let Z₀ : Finset (Fin (n + 3)) := I.map ι ∪ T
  have hdisj' : Disjoint (I.map ι) T := Finset.disjoint_left.mpr fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj; exact hdisj i hi
  have hZ₀_card : Z₀.card = k := by
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_map, hcard]
  have hsupp_sub : (Finset.univ.filter fun j : Fin (n + 3) ↦ x j ≠ 0) ⊆ Finset.univ \ Z₀ := by
    intro j hj; rw [Finset.mem_filter] at hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjZ ↦ hj.2 ?_⟩
    rcases Finset.mem_union.mp hjZ with hjI | hjT
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hjI; exact hI i hi
    · exact hT j hjT
  rw [← hammingNorm_eq_ncard_support]; have hle := Finset.card_le_card hsupp_sub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z₀), Finset.card_univ, Fintype.card_fin,
    hZ₀_card] at hle; exact hle

/-- **Necessary and sufficient conditions for $\mathcal{C}_2$ to be MDS**:
for $3 \le k \le n$ and injective evaluation locus $\boldsymbol{\alpha}$, the code
`c2Code α δ τ π k` is Maximum Distance Separable if and only if `IsC2MDSCondition α δ τ π k`. -/
theorem isMDS_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsMDS (c2Code α δ τ π k) ↔
      IsSumAvoidingSet α (k - 1) δ ∧ IsSumAvoidingSet α (k - 2) τ ∧
        (∀ I : Finset (Fin n), I.card = k - 1 →
          subsetPairProdSum α I + π ≠ τ * subsetSum α I) ∧
        (∀ I : Finset (Fin n), I.card = k - 2 →
          π + δ * subsetSum α I ≠ τ * δ + subsetSqSum α I + subsetPairProdSum α I) := by
  classical
  have hkn3 : k - 3 ≤ n := by omega
  have hbot : c2Code α δ τ π k ≠ ⊥ := c2Code_ne_bot hα δ τ π (by omega) hkn3
  rw [isMDS_iff_forall_ncard_support_gt hbot, finrank_c2Code hα δ τ π hkn3, Fintype.card_fin,
    isSumAvoidingSet_iff, isSumAvoidingSet_iff]
  let u₁ : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let u₂ : Fin (n + 3) := (Fin.last (n + 1)).castSucc; let u₃ : Fin (n + 3) := Fin.last (n + 2)
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦
    Fin.castSucc_ne_last (Fin.last n) (Fin.castSucc_injective (n + 2) h)
  have hu₁₃ : u₁ ≠ u₃ := Fin.castSucc_ne_last _; have hu₂₃ : u₂ ≠ u₃ := Fin.castSucc_ne_last _
  have hι_ne_u₁ : ∀ i : Fin n, i.castSucc.castSucc.castSucc ≠ u₁ := fun i h ↦
    Fin.castSucc_ne_last i (Fin.castSucc_injective (n + 1) (Fin.castSucc_injective (n + 2) h))
  have hι_ne_u₂ : ∀ i : Fin n, i.castSucc.castSucc.castSucc ≠ u₂ := fun i h ↦
    Fin.castSucc_ne_last i.castSucc (Fin.castSucc_injective (n + 2) h)
  have hι_ne_u₃ : ∀ i : Fin n, i.castSucc.castSucc.castSucc ≠ u₃ := fun _ ↦ Fin.castSucc_ne_last _
  have hkill : ∀ (P : F[X]) (hP : P ∈ Polynomial.degreeLT F k) (I : Finset (Fin n))
      (T : Finset (Fin (n + 3))), (∀ i ∈ I, P.eval (α i) = 0) →
      (P.coeff (k - 1) = 1 ∨ P.coeff (k - 2) + P.coeff (k - 1) * δ = 1) →
      (u₁ ∈ T → P.coeff (k - 1) = 0) → (u₂ ∈ T → P.coeff (k - 2) + P.coeff (k - 1) * δ = 0) →
      (u₃ ∈ T → P.coeff (k - 3) + P.coeff (k - 2) * τ + P.coeff (k - 1) * π = 0) →
      T ⊆ {u₁, u₂, u₃} → I.card + T.card = k →
      ¬ ∀ x ∈ c2Code α δ τ π k, x ≠ 0 → n + 3 - k < (Function.support x).ncard := by
    intro P hP I T hI hnz hu₁T hu₂T hu₃T hTsub hcard hmds
    let a : Fin k → F := Polynomial.degreeLTEquiv F k ⟨P, hP⟩
    have ha : ∀ r : Fin k, a r = P.coeff (r : ℕ) := fun _ ↦ rfl
    let x : Fin (n + 3) → F := a ᵥ* c2Matrix α δ τ π k
    have hx_mem : x ∈ c2Code α δ τ π k :=
      (c2Code_def α δ τ π k).symm ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hx_u₁ : x u₁ = P.coeff (k - 1) := by
      dsimp [x, u₁]; rw [vecMul_c2Matrix_castSucc_castSucc_last α δ τ π (by omega) a, ha]
    have hx_u₂ : x u₂ = P.coeff (k - 2) + P.coeff (k - 1) * δ := by
      dsimp [x, u₂]; rw [vecMul_c2Matrix_castSucc_last α δ τ π (by omega) a, ha, ha]
    have hx_u₃ : x u₃ = P.coeff (k - 3) + P.coeff (k - 2) * τ + P.coeff (k - 1) * π := by
      dsimp [x, u₃]; rw [vecMul_c2Matrix_last α δ τ π hk3 a, ha, ha, ha]
    have hx0 : x ≠ 0 := fun h ↦ by
      rcases hnz with h1 | h2
      · exact zero_ne_one' F (by simpa [h, h1] using hx_u₁.symm)
      · exact zero_ne_one' F (by simpa [h, h2] using hx_u₂.symm)
    have hx_I : ∀ i ∈ I, x i.castSucc.castSucc.castSucc = 0 := fun i hi ↦ by
      dsimp [x]; rw [vecMul_c2Matrix_castSucc_castSucc_castSucc α δ τ π k a i,
        LinearEquiv.symm_apply_apply, hI i hi]
    have hx_T : ∀ j ∈ T, x j = 0 := fun j hj ↦ by
      have hj' := hTsub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
      rcases hj' with rfl | rfl | rfl; · rw [hx_u₁, hu₁T hj]
      · rw [hx_u₂, hu₂T hj]
      · rw [hx_u₃, hu₃T hj]
    have hdisj : ∀ i ∈ I, i.castSucc.castSucc.castSucc ∉ T := fun i _ hiT ↦ by
      have hi' := hTsub hiT; simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with h | h | h; · exact hι_ne_u₁ i h
      · exact hι_ne_u₂ i h
      · exact hι_ne_u₃ i h
    have hwt := ncard_support_le_of_vanish_on_c2 I T hx_I hx_T hdisj hcard
    have hgt := hmds x hx_mem hx0; omega
  let P (I : Finset (Fin n)) : F[X] := ∏ i ∈ I, (X - C (α i))
  have hP_deg : ∀ I : Finset (Fin n), I.card < k → P I ∈ Polynomial.degreeLT F k := fun I hI ↦ by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    exact fun m hm ↦ coeff_prod_X_sub_C_eq_zero_of_lt α I (by omega)
  constructor
  · intro hmds; refine ⟨fun I hIcard hIsum ↦ ?_, fun I hIcard hIsum ↦ ?_,
      fun I hIcard hIeq ↦ ?_, fun I hIcard hIeq ↦ ?_⟩
    · have hc1 : (P I).coeff (k - 1) = 1 := by
        simpa [P, hIcard] using coeff_prod_X_sub_C_self α I
      have hc2 : (P I).coeff (k - 2) = -δ := by
        have := coeff_prod_X_sub_C_sub_one α I (by omega)
        rwa [show I.card - 1 = k - 2 by omega, hIsum] at this
      exact hkill (P I) (hP_deg I (by omega)) I {u₂}
        (fun _ hi ↦ Lagrange.eval_nodal_at_node (v := α) hi) (Or.inl hc1) (by simp [hu₁₂])
        (fun _ ↦ by rw [hc1, hc2]; ring) (by simp [hu₂₃.symm]) (by intro j; simp; tauto)
        (by rw [Finset.card_singleton, hIcard]; omega) hmds
    · have hc1 : (P I).coeff (k - 1) = 0 := coeff_prod_X_sub_C_eq_zero_of_lt α I (by omega)
      have hc2 : (P I).coeff (k - 2) = 1 := by
        simpa [P, hIcard] using coeff_prod_X_sub_C_self α I
      have hc3 : (P I).coeff (k - 3) = -τ := by
        have := coeff_prod_X_sub_C_sub_one α I (by omega)
        rwa [show I.card - 1 = k - 3 by omega, hIsum] at this
      exact hkill (P I) (hP_deg I (by omega)) I {u₁, u₃}
        (fun _ hi ↦ Lagrange.eval_nodal_at_node (v := α) hi) (Or.inr (by rw [hc1, hc2]; ring))
        (fun _ ↦ hc1) (by simp [hu₁₂.symm, hu₂₃]) (fun _ ↦ by rw [hc3, hc2, hc1]; ring)
        (by intro j; simp; tauto) (by rw [Finset.card_pair hu₁₃, hIcard]; omega) hmds
    · have hc1 : (P I).coeff (k - 1) = 1 := by
        simpa [P, hIcard] using coeff_prod_X_sub_C_self α I
      have hc2 : (P I).coeff (k - 2) = - subsetSum α I := by
        have := coeff_prod_X_sub_C_sub_one α I (by omega)
        rwa [show I.card - 1 = k - 2 by omega] at this
      have hc3 : (P I).coeff (k - 3) = subsetPairProdSum α I := by
        have := coeff_prod_X_sub_C_sub_two α I (by omega)
        rwa [show I.card - 2 = k - 3 by omega] at this
      exact hkill (P I) (hP_deg I (by omega)) I {u₃}
        (fun _ hi ↦ Lagrange.eval_nodal_at_node (v := α) hi) (Or.inl hc1)
        (by simp [hu₁₃]) (by simp [hu₂₃]) (fun _ ↦ by rw [hc3, hc2, hc1]; linear_combination hIeq)
        (by intro j; simp; tauto) (by rw [Finset.card_singleton, hIcard]; omega) hmds
    · let Q : F[X] := c2Case7Poly α δ I
      have hQ : Q ∈ Polynomial.degreeLT F k := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        exact fun m hm ↦ c2Case7Poly_coeff_of_gt α δ I (by omega)
      have hc1 : Q.coeff (k - 1) = 1 := by
        rw [show k - 1 = I.card + 1 by omega]; exact c2Case7Poly_coeff_succ α δ I
      have hc2 : Q.coeff (k - 2) = -δ := by rw [← hIcard]; exact c2Case7Poly_coeff_self α δ I
      have hc3 : Q.coeff (k - 3) =
          δ * subsetSum α I - subsetSqSum α I - subsetPairProdSum α I := by
        rw [show k - 3 = I.card - 1 by omega]; exact c2Case7Poly_coeff_sub_one α δ I (by omega)
      exact hkill Q hQ I {u₂, u₃} (fun _ hi ↦ c2Case7Poly_eval_eq_zero α δ I hi)
        (Or.inl hc1) (by simp [hu₁₂, hu₁₃]) (fun _ ↦ by rw [hc1, hc2]; ring)
        (fun _ ↦ by rw [hc3, hc2, hc1]; linear_combination hIeq)
        (by intro j; simp; tauto) (by rw [Finset.card_pair hu₂₃, hIcard]; omega) hmds
  · rintro ⟨h1, h2, h3, h4⟩ x hx hx0
    rw [c2Code_def] at hx; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    let f := (Polynomial.degreeLTEquiv F k).symm a
    have hf_coeff : ∀ r : Fin k, f.1.coeff (r : ℕ) = a r := fun r ↦ by
      change Polynomial.degreeLTEquiv F k f r = a r; rw [LinearEquiv.apply_symm_apply]
    have hf0 : f.1 ≠ 0 := fun h0 ↦ hx0 <| by
      rw [(Polynomial.degreeLTEquiv F k).symm.map_eq_zero_iff.mp (Subtype.ext h0),
        Matrix.zero_vecMul]
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f.1.eval (α i) = 0
    have hZ_le_deg : Z.card ≤ f.1.natDegree := by
      have himg : Finset.image α Z ⊆ f.1.roots.toFinset := fun b hb ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb; rw [Finset.mem_filter] at hi
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]; exact hi.2
      calc Z.card = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
        _ ≤ f.1.roots.toFinset.card := Finset.card_le_card himg
        _ ≤ Multiset.card f.1.roots := Multiset.toFinset_card_le _
        _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
    have hdeg_le : f.1.natDegree ≤ k - 1 :=
      Nat.le_sub_one_of_lt ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr
        (Polynomial.mem_degreeLT.mp f.2))
    have hwt_split : (Function.support (a ᵥ* c2Matrix α δ τ π k)).ncard =
        (n - Z.card) + (if a ⟨k - 1, by omega⟩ = 0 then 0 else 1) +
          (if a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ = 0 then 0 else 1) +
          (if a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0
            then 0 else 1) := by
      rw [← hammingNorm_eq_ncard_support, hammingNorm, Finset.card_filter,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hfirst : (∑ i : Fin n,
          if (a ᵥ* c2Matrix α δ τ π k) i.castSucc.castSucc.castSucc ≠ 0 then 1 else 0) =
          n - Z.card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ f.1.eval (α i) = 0)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hsum_eq : (∑ i : Fin n,
            if (a ᵥ* c2Matrix α δ τ π k) i.castSucc.castSucc.castSucc ≠ 0 then 1 else 0) =
            (Finset.univ.filter fun i : Fin n ↦ ¬ f.1.eval (α i) = 0).card := by
          rw [Finset.card_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [vecMul_c2Matrix_castSucc_castSucc_castSucc]
        rw [hsum_eq]
        change Z.card + (Finset.univ.filter fun i : Fin n ↦ ¬ f.1.eval (α i) = 0).card = n at hpart
        omega
      rw [hfirst, vecMul_c2Matrix_castSucc_castSucc_last α δ τ π (by omega) a,
        vecMul_c2Matrix_castSucc_last α δ τ π (by omega) a,
        vecMul_c2Matrix_last α δ τ π hk3 a]; simp [ite_not]
    rw [hwt_split]
    have hvieta_Z : ∀ (hZ_deg : f.1 ∈ Polynomial.degreeLT F (Z.card + 1)) (_ : 1 ≤ Z.card),
        f.1.coeff (Z.card - 1) = f.1.coeff Z.card * (-subsetSum α Z) ∧
          (2 ≤ Z.card → f.1.coeff (Z.card - 2) = f.1.coeff Z.card * subsetPairProdSum α Z) := by
      intro hZ_deg hZ1
      have hfac := eq_C_mul_prod_of_degreeLT_of_eval_eq_zero hα Z hZ_deg
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      refine ⟨?_, fun hZ2 ↦ ?_⟩
      · rw [congrArg (fun p : F[X] ↦ p.coeff (Z.card - 1)) hfac, Polynomial.coeff_C_mul,
          coeff_prod_X_sub_C_sub_one α Z hZ1]
      · rw [congrArg (fun p : F[X] ↦ p.coeff (Z.card - 2)) hfac, Polynomial.coeff_C_mul,
          coeff_prod_X_sub_C_sub_two α Z hZ2]
    have hdeg_of_zero : ∀ d, (∀ m, d < m → (hm : m < k) → a ⟨m, hm⟩ = 0) →
        f.1.natDegree ≤ d := fun d hd ↦ by
      rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
      intro m hm; by_cases hmk : m < k
      · rw [hf_coeff ⟨m, hmk⟩]; exact hd m (WithBot.coe_lt_coe.mp hm) hmk
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr (by omega)))
    by_cases ha1 : a ⟨k - 1, by omega⟩ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha1 h]
      have hdeg2 : f.1.natDegree ≤ k - 2 := hdeg_of_zero (k - 2) fun _ _ _ ↦ by convert ha1; omega
      by_cases ha2 : a ⟨k - 2, by omega⟩ = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [ha1, ha2]) h]
        have hdeg3 : f.1.natDegree ≤ k - 3 := hdeg_of_zero (k - 3) fun m _ _ ↦ by
          by_cases hm2 : m = k - 2; · convert ha2
          · convert ha1; omega
        by_cases ha3 : a ⟨k - 3, by omega⟩ = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [ha1, ha2, ha3]) h]
          have hk4 : 4 ≤ k := by
            by_contra hlt4; have hdeg0 : f.1.natDegree = 0 := by omega
            have hf_c0 : f.1.coeff 0 = 0 := by
              rw [show 0 = k - 3 by omega, hf_coeff ⟨k - 3, by omega⟩, ha3]
            exact hf0 (Polynomial.eq_C_of_natDegree_eq_zero hdeg0 ▸ by simp [hf_c0])
          have hdeg4 : f.1.natDegree ≤ k - 4 := hdeg_of_zero (k - 4) fun m _ _ ↦ by
            by_cases hm3 : m = k - 3; · convert ha3
            · by_cases hm2 : m = k - 2; · convert ha2
              · convert ha1; omega
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [ha1, ha2] using ha3)]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [ha1] using ha2)]
        by_cases hu₃ : a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₃ h]; by_contra hnot
          have hZ_eq : Z.card = k - 2 := by omega
          have ⟨hv1, _⟩ := hvieta_Z (by
            rw [Polynomial.mem_degreeLT, hZ_eq]
            exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))) (by omega)
          rw [hZ_eq, show k - 2 - 1 = k - 3 by omega, hf_coeff ⟨k - 3, by omega⟩,
            hf_coeff ⟨k - 2, by omega⟩] at hv1; rw [ha1] at hu₃
          have hsum_eq : a ⟨k - 2, by omega⟩ * (subsetSum α Z - τ) = 0 := by
            linear_combination hv1 - hu₃
          exact h2 Z hZ_eq (sub_eq_zero.mp ((mul_eq_zero.mp hsum_eq).resolve_left ha2))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu₃]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha1]
      have hZ_ne_k1_of_u₂ :
          a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ = 0 → Z.card ≠ k - 1 := fun hu₂ hZ_eq ↦ by
        have ⟨hv1, _⟩ := hvieta_Z (by rw [hZ_eq, Nat.sub_add_cancel (by omega)]; exact f.2)
          (by omega)
        rw [hZ_eq, show k - 1 - 1 = k - 2 by omega, hf_coeff ⟨k - 2, by omega⟩,
          hf_coeff ⟨k - 1, by omega⟩] at hv1
        have hsum_eq : a ⟨k - 1, by omega⟩ * (subsetSum α Z - δ) = 0 := by
          linear_combination hv1 - hu₂
        exact h1 Z hZ_eq (sub_eq_zero.mp ((mul_eq_zero.mp hsum_eq).resolve_left ha1))
      by_cases hu₂ : a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₂ h]
        have hZ_ne : Z.card ≠ k - 1 := hZ_ne_k1_of_u₂ hu₂
        by_cases hu₃ : a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₃ h]; by_contra hnot
          have hZ_eq : Z.card = k - 2 := by omega
          let Q : F[X] := c2Case7Poly α δ Z; let g : F[X] := f.1 - C (a ⟨k - 1, by omega⟩) * Q
          have hQ_c1 : Q.coeff (k - 1) = 1 := by
            rw [show k - 1 = Z.card + 1 by omega]; exact c2Case7Poly_coeff_succ α δ Z
          have hQ_c2 : Q.coeff (k - 2) = -δ := by rw [← hZ_eq]; exact c2Case7Poly_coeff_self α δ Z
          have hQ_c3 : Q.coeff (k - 3) =
              δ * subsetSum α Z - subsetSqSum α Z - subsetPairProdSum α Z := by
            rw [show k - 3 = Z.card - 1 by omega]; exact c2Case7Poly_coeff_sub_one α δ Z (by omega)
          have hg_deg : g.degree < ↑Z.card := by
            rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            by_cases hmk2 : m = k - 2
            · subst hmk2; rw [hf_coeff ⟨k - 2, by omega⟩, hQ_c2]; linear_combination hu₂
            · by_cases hmk1 : m = k - 1
              · subst hmk1; rw [hf_coeff ⟨k - 1, by omega⟩, hQ_c1, mul_one, sub_self]
              · rw [Polynomial.coeff_eq_zero_of_degree_lt
                    ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr (by omega))),
                  c2Case7Poly_coeff_of_gt α δ Z (by omega), mul_zero, sub_self]
          have hg0 : g = 0 :=
            Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Z hα.injOn hg_deg fun i hi ↦ by
              have hfi : f.1.eval (α i) = 0 := (Finset.mem_filter.mp hi).2
              have hQi : Q.eval (α i) = 0 := c2Case7Poly_eval_eq_zero α δ Z hi; simp [g, hfi, hQi]
          have hc3_eq := congrArg (fun p : F[X] ↦ p.coeff (k - 3)) (sub_eq_zero.mp hg0)
          rw [hf_coeff ⟨k - 3, by omega⟩, Polynomial.coeff_C_mul, hQ_c3] at hc3_eq
          have hrel : a ⟨k - 1, by omega⟩ * ((π + δ * subsetSum α Z) -
              (τ * δ + subsetSqSum α Z + subsetPairProdSum α Z)) = 0 := by
            linear_combination hu₃ - τ * hu₂ - hc3_eq
          exact h4 Z hZ_eq (sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left ha1))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu₃]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu₂]
        by_cases hu₃ : a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₃ h]; by_contra hnot
          have hZ_eq : Z.card = k - 1 := by omega
          have ⟨hv1, hv2⟩ := hvieta_Z (by rw [hZ_eq, Nat.sub_add_cancel (by omega)]; exact f.2)
            (by omega)
          have hv2' := hv2 (by omega)
          rw [hZ_eq, show k - 1 - 1 = k - 2 by omega, hf_coeff ⟨k - 2, by omega⟩,
            hf_coeff ⟨k - 1, by omega⟩] at hv1
          rw [hZ_eq, show k - 1 - 2 = k - 3 by omega, hf_coeff ⟨k - 3, by omega⟩,
            hf_coeff ⟨k - 1, by omega⟩] at hv2'
          have hrel : a ⟨k - 1, by omega⟩ *
              ((subsetPairProdSum α Z + π) - τ * subsetSum α Z) = 0 := by
            linear_combination hu₃ - hv2' - τ * hv1
          exact h3 Z hZ_eq (sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left ha1))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu₃]; omega

/-- Bundled reformulation of `isMDS_c2Code_iff` using `IsC2MDSCondition`. -/
theorem isMDS_c2Code_iff_isC2MDSCondition {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsMDS (c2Code α δ τ π k) ↔ IsC2MDSCondition α δ τ π k :=
  isMDS_c2Code_iff hα δ τ π hk3 hkn

/-- **Full statement of Theorem 7**: for $3 \le k$ and $k + 1 \le n$ with
injective $\boldsymbol{\alpha}$, the extended code $\mathcal{C}_2$ is an MDS code of
non-Reed–Solomon type if and only if the four conditions hold. -/
theorem isMDS_and_not_isEquivalentReedSolomon_c2Code_iff
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) :
    (IsMDS (c2Code α δ τ π k) ∧ ¬ CodingTheory.IsEquivalentReedSolomon (c2Code α δ τ π k)) ↔
      IsSumAvoidingSet α (k - 1) δ ∧ IsSumAvoidingSet α (k - 2) τ ∧
        (∀ I : Finset (Fin n), I.card = k - 1 →
          subsetPairProdSum α I + π ≠ τ * subsetSum α I) ∧
        (∀ I : Finset (Fin n), I.card = k - 2 →
          π + δ * subsetSum α I ≠ τ * δ + subsetSqSum α I + subsetPairProdSum α I) := by
  rw [and_iff_left (not_isEquivalentReedSolomon_c2Code hα δ τ π hk3 hkn)]
  exact isMDS_c2Code_iff hα δ τ π hk3 (by omega)

end Theorem7

end Papers.arxiv_2401_03391
