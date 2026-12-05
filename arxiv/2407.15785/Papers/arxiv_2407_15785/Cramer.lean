module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Corollary of Cramer's Theorem for Rectangular Linear Systems

This file formalizes the corollary of Cramer's theorem for a linear system `M *ᵥ x = b` with a
distinguished nonsingular square submatrix (placed without loss of generality in the top-left
`k' × k'` block), together with the characterization of all solutions over a field once the
submatrix is maximal nonsingular, and the existence of row and column permutations bringing any
matrix over a field into maximal top-left nonsingular form.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_15785

open scoped Matrix

section Definitions

/-- The top-left `k' × k'` submatrix of an `l × k` matrix `M` over `R`. -/
def topLeftSubmatrix {R : Type*} {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    Matrix (Fin k') (Fin k') R :=
  Matrix.of fun i j ↦ M (Fin.castLE hk'l i) (Fin.castLE hk'k j)

theorem topLeftSubmatrix_def {R : Type*} {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    topLeftSubmatrix M hk'l hk'k =
      fun i j ↦ M (Fin.castLE hk'l i) (Fin.castLE hk'k j) :=
  (rfl)

@[simp]
theorem topLeftSubmatrix_apply {R : Type*} {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (hk'l : k' ≤ l) (hk'k : k' ≤ k) (i j : Fin k') :
    topLeftSubmatrix M hk'l hk'k i j = M (Fin.castLE hk'l i) (Fin.castLE hk'k j) :=
  (rfl)

/-- The truncated right-hand side vector obtained by moving the tail variables (`j ≥ k'`) in the
first `k'` equations of `M *ᵥ x = b` to the right-hand side. -/
def cramerRhs {R : Type*} [CommRing R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) : Fin k' → R :=
  fun i ↦ b (Fin.castLE hk'l i) -
    ∑ j : Fin k, if k' ≤ j.1 then M (Fin.castLE hk'l i) j * x j else 0

theorem cramerRhs_def {R : Type*} [CommRing R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) :
    cramerRhs M b x hk'l = fun i ↦ b (Fin.castLE hk'l i) -
      ∑ j : Fin k, if k' ≤ j.1 then M (Fin.castLE hk'l i) j * x j else 0 :=
  (rfl)

@[simp]
theorem cramerRhs_apply {R : Type*} [CommRing R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) (i : Fin k') :
    cramerRhs M b x hk'l i = b (Fin.castLE hk'l i) -
      ∑ j : Fin k, if k' ≤ j.1 then M (Fin.castLE hk'l i) j * x j else 0 :=
  (rfl)

/-- The `k' × k'` matrix obtained by replacing column `j` of the top-left `k' × k'` submatrix
of `M` with `cramerRhs M b x hk'l`. -/
def cramerMat {R : Type*} [CommRing R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) (hk'k : k' ≤ k) (j : Fin k') :
    Matrix (Fin k') (Fin k') R :=
  (topLeftSubmatrix M hk'l hk'k).updateCol j (cramerRhs M b x hk'l)

theorem cramerMat_def {R : Type*} [CommRing R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) (hk'k : k' ≤ k) (j : Fin k') :
    cramerMat M b x hk'l hk'k j =
      (topLeftSubmatrix M hk'l hk'k).updateCol j (cramerRhs M b x hk'l) :=
  (rfl)

@[simp]
theorem cramerMat_apply {R : Type*} [CommRing R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) (hk'k : k' ≤ k) (j r c : Fin k') :
    cramerMat M b x hk'l hk'k j r c =
      (topLeftSubmatrix M hk'l hk'k).updateCol j (cramerRhs M b x hk'l) r c :=
  (rfl)

end Definitions

section CommRing

private lemma sum_fin_castLE_add_ge {R : Type*} [CommRing R] {k k' : ℕ}
    (hk'k : k' ≤ k) (f : Fin k → R) :
    (∑ j : Fin k', f (Fin.castLE hk'k j)) +
      (∑ j : Fin k, if k' ≤ j.1 then f j else 0) = ∑ j : Fin k, f j := by
  have hlt : ∑ j : Fin k', f (Fin.castLE hk'k j) =
      ∑ j : Fin k, if j.1 < k' then f j else 0 := by
    rw [← Finset.sum_filter (p := fun j : Fin k ↦ j.1 < k')]
    exact Finset.sum_bij (fun j _ ↦ Fin.castLE hk'k j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hk'k h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hlt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> first | omega | simp

/-- For any solution `x` of `M *ᵥ x = b` over a commutative ring, multiplying the top-left
`k' × k'` submatrix by the prefix of `x` yields `cramerRhs M b x hk'l`. -/
theorem topLeftSubmatrix_mulVec_eq_cramerRhs {R : Type*} [CommRing R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {x : Fin k → R}
    (hx : M *ᵥ x = b) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    (topLeftSubmatrix M hk'l hk'k) *ᵥ (fun j ↦ x (Fin.castLE hk'k j)) =
      cramerRhs M b x hk'l := by
  ext i
  rw [Matrix.mulVec, cramerRhs_apply, eq_sub_iff_add_eq]
  have hi := congrFun hx (Fin.castLE hk'l i)
  simpa [Matrix.mulVec, dotProduct, topLeftSubmatrix_apply] using
    (sum_fin_castLE_add_ge hk'k (fun j ↦ M (Fin.castLE hk'l i) j * x j)).trans hi

/-- Adjugate form of Cramer's relation on the top-left `k' × k'` submatrix. -/
theorem adjugate_mulVec_cramerRhs_eq {R : Type*} [CommRing R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {x : Fin k → R}
    (hx : M *ᵥ x = b) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    (topLeftSubmatrix M hk'l hk'k).adjugate *ᵥ cramerRhs M b x hk'l =
      (topLeftSubmatrix M hk'l hk'k).det • fun j ↦ x (Fin.castLE hk'k j) := by
  rw [← topLeftSubmatrix_mulVec_eq_cramerRhs hx hk'l hk'k, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Determinant form of Cramer's relation for any solution of `M *ᵥ x = b` over a commutative
ring, without assuming invertibility of the submatrix determinant. -/
theorem mul_cramer_eq_of_mulVec_eq {R : Type*} [CommRing R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {x : Fin k → R}
    (hx : M *ᵥ x = b) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    ∀ j : Fin k',
      (topLeftSubmatrix M hk'l hk'k).det * x (Fin.castLE hk'k j) =
        (cramerMat M b x hk'l hk'k j).det := by
  intro j
  have h := congrFun (adjugate_mulVec_cramerRhs_eq hx hk'l hk'k) j
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h, cramerMat_def]

/-- Matrix-inverse form of Cramer's rule for the first `k'` coordinates of a solution `x` of
`M *ᵥ x = b` over a commutative ring when the top-left `k' × k'` submatrix has unit
determinant. -/
theorem inv_mulVec_cramerRhs_eq_of_mulVec_eq {R : Type*} [CommRing R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {x : Fin k → R}
    {hk'l : k' ≤ l} {hk'k : k' ≤ k}
    (hx : M *ᵥ x = b) (hdet : IsUnit (topLeftSubmatrix M hk'l hk'k).det) :
    (fun j : Fin k' ↦ x (Fin.castLE hk'k j)) =
      (topLeftSubmatrix M hk'l hk'k)⁻¹ *ᵥ cramerRhs M b x hk'l := by
  rw [← topLeftSubmatrix_mulVec_eq_cramerRhs hx hk'l hk'k, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Ratio form of Cramer's rule over a commutative ring: when `u : Rˣ` equals the determinant
of the top-left `k' × k'` submatrix, every prefix coordinate `x j` equals
`u⁻¹ * (cramerMat M b x hk'l hk'k j).det`. -/
theorem cramer_eq_of_mulVec_eq {R : Type*} [CommRing R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {x : Fin k → R}
    {hk'l : k' ≤ l} {hk'k : k' ≤ k}
    (hx : M *ᵥ x = b) {u : Rˣ} (hu : (u : R) = (topLeftSubmatrix M hk'l hk'k).det) :
    ∀ j : Fin k',
      x (Fin.castLE hk'k j) = (↑u⁻¹ : R) * (cramerMat M b x hk'l hk'k j).det := by
  intro j
  have h := mul_cramer_eq_of_mulVec_eq hx hk'l hk'k j
  rw [← hu] at h
  rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Field specialization of Cramer's rule: when the top-left `k' × k'` submatrix has nonzero
determinant over a field, every prefix coordinate `x j` equals
`det⁻¹ * (cramerMat M b x hk'l hk'k j).det`. -/
theorem cramer_eq_of_mulVec_eq_field {R : Type*} [Field R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {x : Fin k → R}
    {hk'l : k' ≤ l} {hk'k : k' ≤ k}
    (hx : M *ᵥ x = b) (hdet : (topLeftSubmatrix M hk'l hk'k).det ≠ 0) :
    ∀ j : Fin k',
      x (Fin.castLE hk'k j) =
        (topLeftSubmatrix M hk'l hk'k).det⁻¹ * (cramerMat M b x hk'l hk'k j).det :=
  fun j ↦ by simpa using cramer_eq_of_mulVec_eq hx (u := Units.mk0 _ hdet) rfl j

end CommRing

section FieldMaximal

/-- Predicate asserting that the top-left `k' × k'` submatrix of `M` over a field `R` is a
maximal square nonsingular submatrix: its determinant is nonzero, and every `(k' + 1) × (k' + 1)`
submatrix of `M` has zero determinant. -/
def IsMaximalNonsingularSubmatrix {R : Type*} [Field R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (hk'l : k' ≤ l) (hk'k : k' ≤ k) : Prop :=
  (topLeftSubmatrix M hk'l hk'k).det ≠ 0 ∧
    ∀ (rows : Fin (k' + 1) ↪ Fin l) (cols : Fin (k' + 1) ↪ Fin k),
      (M.submatrix rows cols).det = 0

theorem isMaximalNonsingularSubmatrix_def {R : Type*} [Field R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    IsMaximalNonsingularSubmatrix M hk'l hk'k =
      ((topLeftSubmatrix M hk'l hk'k).det ≠ 0 ∧
        ∀ (rows : Fin (k' + 1) ↪ Fin l) (cols : Fin (k' + 1) ↪ Fin k),
          (M.submatrix rows cols).det = 0) :=
  (rfl)

@[simp]
theorem isMaximalNonsingularSubmatrix_iff {R : Type*} [Field R] {l k k' : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (hk'l : k' ≤ l) (hk'k : k' ≤ k) :
    IsMaximalNonsingularSubmatrix M hk'l hk'k ↔
      (topLeftSubmatrix M hk'l hk'k).det ≠ 0 ∧
        ∀ (rows : Fin (k' + 1) ↪ Fin l) (cols : Fin (k' + 1) ↪ Fin k),
          (M.submatrix rows cols).det = 0 :=
  Iff.rfl

private lemma snoc_castLE_injective {n m : ℕ} (hnm : n ≤ m) {i : Fin m} (hi : n ≤ i.1) :
    Function.Injective (Fin.snoc (Fin.castLE hnm) i) := by
  intro a b hab
  cases a using Fin.lastCases <;> cases b using Fin.lastCases
  · rfl
  · rename_i s
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    have := s.isLt
    have hval := congrArg Fin.val hab; simp at hval; omega
  · rename_i t
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
    have := t.isLt
    have hval := congrArg Fin.val hab; simp at hval; omega
  · rename_i s t
    simp only [Fin.snoc_castSucc] at hab
    exact congrArg Fin.castSucc (Fin.castLE_injective hnm hab)

private lemma row_mem_span_topLeft_of_maximal {R : Type*} [Field R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {hk'l : k' ≤ l} {hk'k : k' ≤ k}
    (hmax : IsMaximalNonsingularSubmatrix M hk'l hk'k)
    {i : Fin l} (hi : k' ≤ i.1) :
    ∃ w : Fin k' → R, ∀ j : Fin k, M i j = ∑ t : Fin k', w t * M (Fin.castLE hk'l t) j := by
  let M' : Matrix (Fin k') (Fin k') R := topLeftSubmatrix M hk'l hk'k
  let v : Fin k' → R := fun s ↦ M i (Fin.castLE hk'k s)
  let w : Fin k' → R := v ᵥ* M'⁻¹
  have hw : w ᵥ* M' = v := by
    dsimp [w]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M' hmax.1.isUnit, Matrix.vecMul_one]
  refine ⟨w, fun j ↦ ?_⟩
  by_cases hj : j.1 < k'
  · have hjs : Fin.castLE hk'k ⟨j.1, hj⟩ = j := Fin.ext rfl
    simpa [Matrix.vecMul, dotProduct, M', v, hjs, topLeftSubmatrix_apply] using
      (congrFun hw ⟨j.1, hj⟩).symm
  · have hjge : k' ≤ j.1 := Nat.le_of_not_lt hj
    let rows : Fin (k' + 1) ↪ Fin l :=
      ⟨Fin.snoc (Fin.castLE hk'l) i, snoc_castLE_injective hk'l hi⟩
    let cols : Fin (k' + 1) ↪ Fin k :=
      ⟨Fin.snoc (Fin.castLE hk'k) j, snoc_castLE_injective hk'k hjge⟩
    let B : Matrix (Fin (k' + 1)) (Fin (k' + 1)) R := M.submatrix rows cols
    let u : Fin (k' + 1) → R := B (Fin.last k') - ∑ t : Fin k', w t • B t.castSucc
    let c : Fin (k' + 1) → R := Fin.snoc (fun t ↦ -w t) 0
    have hsum : ∑ r ∈ Finset.univ.erase (Fin.last k'), c r • B r =
        -∑ t : Fin k', w t • B t.castSucc := by
      have htot := Fin.sum_univ_castSucc (fun r : Fin (k' + 1) ↦ c r • B r)
      have hc0 : c (Fin.last k') = 0 := Fin.snoc_last _ _
      have herase := Finset.add_sum_erase Finset.univ
        (fun r : Fin (k' + 1) ↦ c r • B r) (Finset.mem_univ (Fin.last k'))
      rw [hc0, zero_smul, zero_add] at herase
      rw [hc0, zero_smul, add_zero] at htot
      rw [herase, htot, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [c, neg_smul]
    let C : Matrix (Fin (k' + 1)) (Fin (k' + 1)) R := B.updateRow (Fin.last k') u
    have hCdet : C.det = 0 := by
      have hu_eq : u = (1 : R) • B (Fin.last k') +
          ∑ r ∈ Finset.univ.erase (Fin.last k'), c r • B r := by
        dsimp only [u]; rw [one_smul, hsum, sub_eq_add_neg]
      dsimp only [C]
      rw [hu_eq, Matrix.det_updateRow_sum_aux B _ (Finset.univ.notMem_erase _),
        one_smul, hmax.2 rows cols]
    have hu_castSucc : ∀ s : Fin k', u s.castSucc = 0 := by
      intro s
      dsimp [u]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, Matrix.submatrix_apply,
        rows, cols, Function.Embedding.coeFn_mk, Fin.snoc_last, Fin.snoc_castSucc]
      have hws := congrFun hw s
      simp only [Matrix.vecMul, dotProduct, M', topLeftSubmatrix_apply, v] at hws
      rw [hws, sub_self]
    have hCadj : C.adjugate (Fin.last k') (Fin.last k') = M'.det := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      have hsign : (-1 : R) ^ ((Fin.last k' : ℕ) + (Fin.last k' : ℕ)) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul]; norm_num
      have hsub : C.submatrix (Fin.last k').succAbove (Fin.last k').succAbove = M' := by
        ext t s
        simp only [C, Matrix.submatrix_apply, Fin.succAbove_last,
          Matrix.updateRow_ne (Fin.castSucc_lt_last t).ne]
        simp [B, rows, cols, M', topLeftSubmatrix_apply]
      rw [hsign, one_mul, hsub]
    have hCexp : C.det = u (Fin.last k') * M'.det := by
      rw [Matrix.det_eq_sum_mul_adjugate_row C (Fin.last k'),
        Finset.sum_eq_single (Fin.last k'), hCadj]
      · simp [C, Matrix.updateRow_self]
      · intro q _ hq
        cases q using Fin.lastCases with
        | last => exact False.elim (hq rfl)
        | cast s => simp [C, Matrix.updateRow_self, hu_castSucc s]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hu_last : u (Fin.last k') = 0 :=
      (mul_eq_zero.mp (hCexp.symm.trans hCdet)).resolve_right hmax.1
    dsimp [u] at hu_last
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, Matrix.submatrix_apply,
      rows, cols, Function.Embedding.coeFn_mk, Fin.snoc_last, Fin.snoc_castSucc] at hu_last
    exact sub_eq_zero.mp hu_last

/-- Second part of the corollary of Cramer's theorem: over a field `R`, if `M *ᵥ x = b` admits at
least one solution and the top-left `k' × k'` submatrix is maximal nonsingular, then any vector
`x` is a solution if and only if its first `k'` coordinates satisfy Cramer's formula. -/
theorem mulVec_eq_iff_cramer_of_maximal {R : Type*} [Field R] {l k k' : ℕ}
    {M : Matrix (Fin l) (Fin k) R} {b : Fin l → R} {hk'l : k' ≤ l} {hk'k : k' ≤ k}
    (hex : ∃ x₀ : Fin k → R, M *ᵥ x₀ = b)
    (hmax : IsMaximalNonsingularSubmatrix M hk'l hk'k) (x : Fin k → R) :
    M *ᵥ x = b ↔
      ∀ j : Fin k',
        x (Fin.castLE hk'k j) =
          (topLeftSubmatrix M hk'l hk'k).det⁻¹ * (cramerMat M b x hk'l hk'k j).det := by
  refine ⟨fun hx ↦ cramer_eq_of_mulVec_eq_field hx hmax.1, fun hcramer ↦ ?_⟩
  let M' : Matrix (Fin k') (Fin k') R := topLeftSubmatrix M hk'l hk'k
  have hM'x : M' *ᵥ (fun j ↦ x (Fin.castLE hk'k j)) = cramerRhs M b x hk'l := by
    have hx' : (fun j : Fin k' ↦ x (Fin.castLE hk'k j)) =
        M'.det⁻¹ • M'.cramer (cramerRhs M b x hk'l) := by
      ext j
      rw [hcramer j, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, cramerMat_def]
    rw [hx', Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
      inv_mul_cancel₀ hmax.1, one_smul]
  have htop : ∀ t : Fin k', (M *ᵥ x) (Fin.castLE hk'l t) = b (Fin.castLE hk'l t) := by
    intro t
    have ht := congrFun hM'x t
    rw [Matrix.mulVec, cramerRhs_apply, eq_sub_iff_add_eq] at ht
    simpa [Matrix.mulVec, dotProduct, M', topLeftSubmatrix_apply] using
      (sum_fin_castLE_add_ge hk'k (fun j ↦ M (Fin.castLE hk'l t) j * x j)).symm.trans ht
  obtain ⟨x₀, hx₀⟩ := hex
  ext i
  by_cases hi : i.1 < k'
  · exact htop ⟨i.1, hi⟩
  · obtain ⟨w, hw⟩ := row_mem_span_topLeft_of_maximal hmax (Nat.le_of_not_lt hi)
    have hmul_row (y : Fin k → R) :
        (M *ᵥ y) i = ∑ t : Fin k', w t * (M *ᵥ y) (Fin.castLE hk'l t) := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ j : Fin k, M i j * y j =
            ∑ j : Fin k, ∑ t : Fin k', w t * (M (Fin.castLE hk'l t) j * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hw j, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦ mul_assoc _ _ _
        _ = ∑ t : Fin k', w t * ∑ j : Fin k, M (Fin.castLE hk'l t) j * y j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hmul_row x]
    have hsum_eq : ∑ t : Fin k', w t * (M *ᵥ x) (Fin.castLE hk'l t) =
        ∑ t : Fin k', w t * (M *ᵥ x₀) (Fin.castLE hk'l t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [htop t, hx₀]
    rw [hsum_eq, ← hmul_row x₀, hx₀]

/-- Every matrix `M` over a field `R` admits row and column permutations bringing a maximal
nonsingular square submatrix into the top-left `k' × k'` block. -/
theorem exists_perm_isMaximalNonsingularSubmatrix {R : Type*} [Field R] {l k : ℕ}
    (M : Matrix (Fin l) (Fin k) R) :
    ∃ (k' : ℕ) (hk'l : k' ≤ l) (hk'k : k' ≤ k)
      (σ : Equiv.Perm (Fin l)) (τ : Equiv.Perm (Fin k)),
      IsMaximalNonsingularSubmatrix (M.reindex σ τ) hk'l hk'k := by
  classical
  let P : ℕ → Prop := fun r ↦
    ∃ (hrl : r ≤ l) (hrk : r ≤ k) (rows : Fin r ↪ Fin l) (cols : Fin r ↪ Fin k),
      (M.submatrix rows cols).det ≠ 0
  let S : Finset ℕ := (Finset.range (min l k + 1)).filter P
  have h0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Nat.zero_le l,
      Nat.zero_le k, ⟨Fin.elim0, fun a ↦ a.elim0⟩, ⟨Fin.elim0, fun a ↦ a.elim0⟩, ?_⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  let k' : ℕ := S.max' ⟨0, h0⟩
  obtain ⟨hk'l, hk'k, rows, cols, hdet⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
  obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hk'l) rows (Fin.castLE_injective hk'l) rows.injective
  obtain ⟨τ₀, hτ₀⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hk'k) cols (Fin.castLE_injective hk'k) cols.injective
  refine ⟨k', hk'l, hk'k, σ₀.symm, τ₀.symm, ?_, ?_⟩
  · have hsub : topLeftSubmatrix (M.reindex σ₀.symm τ₀.symm) hk'l hk'k =
        M.submatrix rows cols := by
      ext i j; simp [topLeftSubmatrix_apply, Matrix.reindex_apply, hσ₀ i, hτ₀ j]
    rwa [hsub]
  · intro rows' cols'
    by_contra hnz
    let rows'' : Fin (k' + 1) ↪ Fin l := ⟨σ₀ ∘ rows', σ₀.injective.comp rows'.injective⟩
    let cols'' : Fin (k' + 1) ↪ Fin k := ⟨τ₀ ∘ cols', τ₀.injective.comp cols'.injective⟩
    have hsub : (M.reindex σ₀.symm τ₀.symm).submatrix rows' cols' =
        M.submatrix rows'' cols'' := by
      ext i j; simp [Matrix.reindex_apply, rows'', cols'']
    rw [hsub] at hnz
    have hrl : k' + 1 ≤ l := by simpa using Fintype.card_le_of_injective _ rows''.injective
    have hrk : k' + 1 ≤ k := by simpa using Fintype.card_le_of_injective _ cols''.injective
    have hle := Finset.le_max' S (k' + 1) <| Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hrl hrk)), hrl, hrk, rows'', cols'', hnz⟩
    omega

/-- Permuting rows and columns via `M.reindex σ τ` transforms solutions of `M *ᵥ x = b` into
solutions `(M.reindex σ τ) *ᵥ (x ∘ τ.symm) = (M *ᵥ x) ∘ σ.symm`. -/
theorem reindex_mulVec_comp_symm {R : Type*} [CommRing R] {l k : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (σ : Equiv.Perm (Fin l)) (τ : Equiv.Perm (Fin k))
    (x : Fin k → R) :
    (M.reindex σ τ) *ᵥ (x ∘ τ.symm) = (M *ᵥ x) ∘ σ.symm := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact Equiv.sum_comp τ.symm (fun j ↦ M (σ.symm i) j * x j)

/-- Equivalence between `M *ᵥ x = b` and the reindexed linear system
`(M.reindex σ τ) *ᵥ (x ∘ τ.symm) = b ∘ σ.symm`. -/
theorem reindex_mulVec_eq_iff {R : Type*} [CommRing R] {l k : ℕ}
    (M : Matrix (Fin l) (Fin k) R) (σ : Equiv.Perm (Fin l)) (τ : Equiv.Perm (Fin k))
    (b : Fin l → R) (x : Fin k → R) :
    (M.reindex σ τ) *ᵥ (x ∘ τ.symm) = b ∘ σ.symm ↔ M *ᵥ x = b := by
  rw [reindex_mulVec_comp_symm]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ i), fun h ↦ by rw [h]⟩

end FieldMaximal

end Papers.arxiv_2407_15785
