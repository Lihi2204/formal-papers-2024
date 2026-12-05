module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Papers.arxiv_2404_13492.Biorthogonal
public import Papers.arxiv_2404_13492.Quasideterminant

/-!
# Adjacent `θ`-Deformed Biorthogonal Polynomials, Quasi-Determinants, and Recurrences

This module formalizes the bordered quasi-determinant representations of adjacent monic
`θ`-deformed matrix biorthogonal polynomials `{P_n^(α)}`, `{Q_n^(α)}` and normalization factors
`{H_n^(α)}` (`α ∈ ℤ`), existence and uniqueness under the moment invertibility condition, and the
block-banded recurrence relations for `{P_n^(α)}` and `{Q_n^(α)}`.

## Main declarations

- `borderedPolyMatrixP`, `borderedPolyMatrixQTranspose`, `quasiDetPolyP`,
  `quasiDetPolyQTranspose`, `quasiDetPolyQ`, `quasiDetNormH`: bordered `(n + 1) × (n + 1)`
  moment-monomial matrices and their `(Fin.last n, Fin.last n)` quasi-determinants.
- `isUnit_quasiDetNormH`, `isThetaBiorthogonal_adjacent_quasiDet`, `isThetaBiorthogonal_quasiDet`,
  `isUnit_deformedMomentMatrix_of_isThetaBiorthogonal`,
  `eq_adjacent_quasiDet_of_isThetaBiorthogonal`, `eq_quasiDet_of_isThetaBiorthogonal`:
  existence, moment-matrix invertibility, and quasi-determinant uniqueness of monic `θ`-deformed
  biorthogonal polynomials and their adjacent families.
- `recurrenceKappa`, `recurrenceEll`, `recurrence_P`, `recurrence_Q`: block-banded recurrence
  relations for `{P_n^(α)}` and `{Q_n^(α)}`.

## Source correspondence

- Zheng Wang, Shi-Hao Li, Kang-Ya Lu, and Jian-Qing Sun, *Discrete non-commutative hungry Toda
  lattice and its application in matrix computation* (`arXiv:2404.13492v1`), Section 2.2 &
  Section 3.1 (lines 190–315):
  - Proposition 2.3 (`\label{pq}`) & Section 3.1 eqs. `\eqref{21}`–`\eqref{biorthogonality}`:
    `borderedPolyMatrixP`, `borderedPolyMatrixQTranspose`, `quasiDetPolyP`,
    `quasiDetPolyQTranspose`, `quasiDetPolyQ`, `quasiDetNormH`,
    `isThetaBiorthogonal_adjacent_quasiDet`, `isThetaBiorthogonal_quasiDet`,
    `eq_adjacent_quasiDet_of_isThetaBiorthogonal`, `eq_quasiDet_of_isThetaBiorthogonal`.
  - Proposition 3.1 (`\label{recurrencep}`, `\label{recurrenceq}`):
    `recurrenceKappa`, `recurrenceEll`, `recurrence_P`, `recurrence_Q`.

## Formalization notes

- In Proposition 3.1, eq. (3.8) and its accompanying coefficient display in `arXiv:2404.13492v1`,
  the recurrence coefficients for `{Q_n^(α)}` are printed with reversed non-commutative factor
  order `(ℓ_{n,j}^(α))ᵀ = ⟨P_j^(α)(x), x Q_n^(α)(x)⟩_θ^α (H_j^(α))⁻¹`. By the right
  transpose-bimodule law `⟨P_j^(α), C ℓ · Q_j^(α)⟩_θ^(α) = H_j^(α) ℓᵀ`, the exact formula is
  `(ℓ_{n,j}^(α))ᵀ = (H_j^(α))⁻¹ ⟨P_j^(α), x Q_n^(α)⟩_θ^(α)` (`recurrence_Q`).
-/

@[expose] public section

namespace Papers.arxiv_2404_13492

open Matrix Polynomial MeasureTheory
open scoped Matrix

/-! ### Bordered quasi-determinant definitions for `P_n^(α)`, `Q_n^(α)`, and `H_n^(α)` -/

section QuasiDetDefs

variable {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]

/-- The `(n + 1) × (n + 1)` bordered moment-monomial matrix over `(Matrix (Fin p) (Fin p) 𝕜)[X]`
whose `(Fin.last n, Fin.last n)` quasi-determinant defines `P_n^(α)(x)`. -/
noncomputable def borderedPolyMatrixP (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ((Matrix (Fin p) (Fin p) 𝕜)[X]) :=
  borderLastCol ((deformedMomentMatrix m θ α (n + 1)).submatrix id Fin.castSucc |>.map C)
    (fun i ↦ monomial i.val 1)

/-- Definitional expansion of `borderedPolyMatrixP`. -/
theorem borderedPolyMatrixP_def (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    borderedPolyMatrixP m θ α n =
      borderLastCol ((deformedMomentMatrix m θ α (n + 1)).submatrix id Fin.castSucc |>.map C)
        (fun i ↦ monomial i.val 1) := rfl

/-- Entrywise evaluation of `borderedPolyMatrixP` in columns `j.castSucc`. -/
@[simp, grind =]
theorem borderedPolyMatrixP_apply_castSucc (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    borderedPolyMatrixP m θ α n i j.castSucc =
      C (m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ))) := by
  simp [borderedPolyMatrixP_def]

/-- Entrywise evaluation of `borderedPolyMatrixP` in the last column `Fin.last n`. -/
@[simp, grind =]
theorem borderedPolyMatrixP_apply_last (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) (i : Fin (n + 1)) :
    borderedPolyMatrixP m θ α n i (Fin.last n) = monomial i.val 1 := by
  simp [borderedPolyMatrixP_def]

/-- The `(n + 1) × (n + 1)` bordered moment-monomial matrix over `(Matrix (Fin p) (Fin p) 𝕜)[X]`
whose `(Fin.last n, Fin.last n)` quasi-determinant defines `(Q_n^(α)(x))ᵀ`. -/
noncomputable def borderedPolyMatrixQTranspose (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ((Matrix (Fin p) (Fin p) 𝕜)[X]) :=
  Matrix.of fun i j ↦
    if i.val < n then C (m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ)))
    else monomial j.val 1

/-- Definitional expansion of `borderedPolyMatrixQTranspose`. -/
theorem borderedPolyMatrixQTranspose_def (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) :
    borderedPolyMatrixQTranspose m θ α n =
      Matrix.of fun i j ↦
        if i.val < n then C (m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ)))
        else monomial j.val 1 := rfl

/-- Entrywise evaluation of `borderedPolyMatrixQTranspose` in rows `i.castSucc`. -/
@[simp, grind =]
theorem borderedPolyMatrixQTranspose_apply_castSucc (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    borderedPolyMatrixQTranspose m θ α n i.castSucc j =
      C (m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ))) := by
  simp [borderedPolyMatrixQTranspose_def]

/-- Entrywise evaluation of `borderedPolyMatrixQTranspose` in the last row `Fin.last n`. -/
@[simp, grind =]
theorem borderedPolyMatrixQTranspose_apply_last (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) (j : Fin (n + 1)) :
    borderedPolyMatrixQTranspose m θ α n (Fin.last n) j = monomial j.val 1 := by
  simp [borderedPolyMatrixQTranspose_def]

/-- Bordered `(Fin.last n, Fin.last n)` quasi-determinant polynomial `P_n^(α)(x)` associated to the
moment sequence `m`. -/
noncomputable def quasiDetPolyP (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    (Matrix (Fin p) (Fin p) 𝕜)[X] :=
  quasiDet (borderedPolyMatrixP m θ α n) (Fin.last n) (Fin.last n)

/-- Definitional expansion of `quasiDetPolyP`. -/
theorem quasiDetPolyP_def (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    quasiDetPolyP m θ α n =
      quasiDet (borderedPolyMatrixP m θ α n) (Fin.last n) (Fin.last n) := rfl

/-- Bordered `(Fin.last n, Fin.last n)` quasi-determinant polynomial `(Q_n^(α)(x))ᵀ` associated to
the moment sequence `m`. -/
noncomputable def quasiDetPolyQTranspose (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) : (Matrix (Fin p) (Fin p) 𝕜)[X] :=
  quasiDet (borderedPolyMatrixQTranspose m θ α n) (Fin.last n) (Fin.last n)

/-- Definitional expansion of `quasiDetPolyQTranspose`. -/
theorem quasiDetPolyQTranspose_def (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) :
    quasiDetPolyQTranspose m θ α n =
      quasiDet (borderedPolyMatrixQTranspose m θ α n) (Fin.last n) (Fin.last n) := rfl

/-- Quasi-determinant candidate `Q_n^(α)(x)` obtained by coefficient-wise matrix transpose of
`quasiDetPolyQTranspose`. -/
noncomputable def quasiDetPolyQ (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    (Matrix (Fin p) (Fin p) 𝕜)[X] :=
  polyTranspose (quasiDetPolyQTranspose m θ α n)

/-- Definitional expansion of `quasiDetPolyQ`. -/
theorem quasiDetPolyQ_def (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    quasiDetPolyQ m θ α n = polyTranspose (quasiDetPolyQTranspose m θ α n) := rfl

/-- Applying `polyTranspose` to `quasiDetPolyQ` recovers `quasiDetPolyQTranspose`. -/
@[simp, grind =]
theorem polyTranspose_quasiDetPolyQ (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) :
    polyTranspose (quasiDetPolyQ m θ α n) = quasiDetPolyQTranspose m θ α n :=
  polyTranspose_polyTranspose _

/-- Deformed Hankel quasi-determinant normalization factor `H_n^(α)` at
`(Fin.last n, Fin.last n)`. -/
noncomputable def quasiDetNormH (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    Matrix (Fin p) (Fin p) 𝕜 :=
  quasiDet (deformedMomentMatrix m θ α (n + 1)) (Fin.last n) (Fin.last n)

/-- Definitional expansion of `quasiDetNormH`. -/
theorem quasiDetNormH_def (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ) :
    quasiDetNormH m θ α n =
      quasiDet (deformedMomentMatrix m θ α (n + 1)) (Fin.last n) (Fin.last n) := rfl

private lemma borderedPolyMatrixP_submatrix_castSucc (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) :
    (borderedPolyMatrixP m θ α n).submatrix Fin.castSucc Fin.castSucc =
      (deformedMomentMatrix m θ α n).map C := by
  ext i j; simp

private lemma borderedPolyMatrixQTranspose_submatrix_castSucc (m : ℤ → Matrix (Fin p) (Fin p) 𝕜)
    (θ : ℕ) (α : ℤ) (n : ℕ) :
    (borderedPolyMatrixQTranspose m θ α n).submatrix Fin.castSucc Fin.castSucc =
      (deformedMomentMatrix m θ α n).map C := by
  ext i j; simp

private lemma isUnit_map_C {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : IsUnit M) : IsUnit (M.map (C : R →+* R[X])) := by
  rcases hM with ⟨u, rfl⟩
  refine ⟨⟨u.val.map C, u.inv.map C, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.map_mul, u.val_inv, Matrix.map_one C (map_zero C) (map_one C)]
  · rw [← Matrix.map_mul, u.inv_val, Matrix.map_one C (map_zero C) (map_one C)]

private lemma ringInverse_map_C {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : IsUnit M) :
    Ring.inverse (M.map (C : R →+* R[X])) = (Ring.inverse M).map (C : R →+* R[X]) := by
  rcases hM with ⟨u, rfl⟩
  let uC : (Matrix (Fin n) (Fin n) R[X])ˣ :=
    ⟨u.val.map C, u.inv.map C,
      by rw [← Matrix.map_mul, u.val_inv, Matrix.map_one C (map_zero C) (map_one C)],
      by rw [← Matrix.map_mul, u.inv_val, Matrix.map_one C (map_zero C) (map_one C)]⟩
  change Ring.inverse uC.val = (Ring.inverse u.val).map C
  rw [Ring.inverse_unit uC, Ring.inverse_unit u]; rfl

private lemma finset_sum_coeff_mat {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Explicit monomial expansion of `quasiDetPolyP` when `deformedMomentMatrix m θ α n` is a
unit. -/
theorem quasiDetPolyP_eq_monomial_sub_sum (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    quasiDetPolyP m θ α n =
      monomial n 1 -
        ∑ i : Fin n,
          C (∑ j : Fin n,
            m (α + (n : ℤ) + (j.val : ℤ) * (θ : ℤ)) *
              Ring.inverse (deformedMomentMatrix m θ α n) j i) *
            monomial i.val 1 := by
  rw [quasiDetPolyP_def, quasiDet_fin_last, borderedPolyMatrixP_apply_last,
    borderedPolyMatrixP_submatrix_castSucc, ringInverse_map_C _ hM]
  simp only [Fin.val_last, Fin.val_castSucc, borderedPolyMatrixP_apply_castSucc,
    borderedPolyMatrixP_apply_last, Matrix.mul_apply, of_apply, map_apply, map_sum, map_mul,
    Finset.sum_mul]

/-- Explicit monomial expansion of `quasiDetPolyQTranspose` when `deformedMomentMatrix m θ α n` is
a unit. -/
theorem quasiDetPolyQTranspose_eq_monomial_sub_sum (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    quasiDetPolyQTranspose m θ α n =
      monomial n 1 -
        ∑ j : Fin n,
          monomial j.val 1 *
            C (∑ i : Fin n,
              Ring.inverse (deformedMomentMatrix m θ α n) j i *
                m (α + (i.val : ℤ) + (n : ℤ) * (θ : ℤ))) := by
  rw [quasiDetPolyQTranspose_def, quasiDet_fin_last, borderedPolyMatrixQTranspose_apply_last,
    borderedPolyMatrixQTranspose_submatrix_castSucc, ringInverse_map_C _ hM]
  simp only [Fin.val_last, Fin.val_castSucc, borderedPolyMatrixQTranspose_apply_castSucc,
    borderedPolyMatrixQTranspose_apply_last, Matrix.mul_apply, of_apply, map_apply, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

private lemma polyTranspose_sum {ι : Type*} (s : Finset ι)
    (f : ι → (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, polyTranspose (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, polyTranspose_add, ih]

/-- Explicit monomial expansion of `quasiDetPolyQ` when `deformedMomentMatrix m θ α n` is a
unit. -/
theorem quasiDetPolyQ_eq_monomial_sub_sum (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ)
    (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    quasiDetPolyQ m θ α n =
      monomial n 1 -
        ∑ j : Fin n,
          C ((∑ i : Fin n,
            Ring.inverse (deformedMomentMatrix m θ α n) j i *
              m (α + (i.val : ℤ) + (n : ℤ) * (θ : ℤ)))ᵀ) *
            monomial j.val 1 := by
  rw [quasiDetPolyQ_def, quasiDetPolyQTranspose_eq_monomial_sub_sum m θ α n hM, polyTranspose_sub,
    polyTranspose_monomial, transpose_one, polyTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyTranspose_mul, polyTranspose_monomial, transpose_one, polyTranspose_C]

/-- `quasiDetPolyP m θ α n` is monic when `deformedMomentMatrix m θ α n` is invertible
(`[NeZero p]`, `[Nontrivial 𝕜]`). -/
theorem monic_quasiDetPolyP [NeZero p] [Nontrivial 𝕜] (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    (quasiDetPolyP m θ α n).Monic := by
  rw [quasiDetPolyP_eq_monomial_sub_sum m θ α n hM]
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
  · refine le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_monomial_le (1 : Matrix (Fin p) (Fin p) 𝕜)) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · simp only [coeff_sub, coeff_monomial_same, finset_sum_coeff_mat]
    suffices h0 : ∑ i : Fin n, (C (∑ j : Fin n,
        m (α + ↑n + ↑j.val * ↑θ) * Ring.inverse (deformedMomentMatrix m θ α n) j i) *
        monomial i.val (1 : Matrix (Fin p) (Fin p) 𝕜)).coeff n = 0 by rw [h0, sub_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero]

/-- `quasiDetPolyQ m θ α n` is monic when `deformedMomentMatrix m θ α n` is invertible
(`[NeZero p]`, `[Nontrivial 𝕜]`). -/
theorem monic_quasiDetPolyQ [NeZero p] [Nontrivial 𝕜] (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ)
    (α : ℤ) (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    (quasiDetPolyQ m θ α n).Monic := by
  rw [quasiDetPolyQ_eq_monomial_sub_sum m θ α n hM]
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
  · refine le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_monomial_le (1 : Matrix (Fin p) (Fin p) 𝕜)) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · simp only [coeff_sub, coeff_monomial_same, finset_sum_coeff_mat]
    suffices h0 : ∑ j : Fin n, (C ((∑ i : Fin n,
        Ring.inverse (deformedMomentMatrix m θ α n) j i * m (α + ↑i.val + ↑n * ↑θ))ᵀ) *
        monomial j.val (1 : Matrix (Fin p) (Fin p) 𝕜)).coeff n = 0 by rw [h0, sub_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero]

/-- `natDegree` of `quasiDetPolyP m θ α n` equals `n` (`[NeZero p]`, `[Nontrivial 𝕜]`). -/
@[simp, grind =]
theorem natDegree_quasiDetPolyP [NeZero p] [Nontrivial 𝕜] (m : ℤ → Matrix (Fin p) (Fin p) 𝕜)
    (θ : ℕ) (α : ℤ) (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    (quasiDetPolyP m θ α n).natDegree = n := by
  have h1 : (monomial n (1 : Matrix (Fin p) (Fin p) 𝕜)).natDegree = n :=
    Polynomial.natDegree_monomial_eq n (one_ne_zero : (1 : Matrix (Fin p) (Fin p) 𝕜) ≠ 0)
  have hle : (quasiDetPolyP m θ α n).natDegree ≤ n := by
    rw [quasiDetPolyP_eq_monomial_sub_sum m θ α n hM]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq h1) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hlead : (quasiDetPolyP m θ α n).coeff n = 1 := by
    rw [quasiDetPolyP_eq_monomial_sub_sum m θ α n hM]
    simp only [coeff_sub, coeff_monomial_same, finset_sum_coeff_mat]
    suffices h0 : ∑ i : Fin n, (C (∑ j : Fin n,
        m (α + ↑n + ↑j.val * ↑θ) * Ring.inverse (deformedMomentMatrix m θ α n) j i) *
        monomial i.val (1 : Matrix (Fin p) (Fin p) 𝕜)).coeff n = 0 by rw [h0, sub_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero]
  exact le_antisymm hle
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [hlead]; exact (one_ne_zero : (1 : Matrix (Fin p) (Fin p) 𝕜) ≠ 0)))

/-- `natDegree` of `quasiDetPolyQ m θ α n` equals `n` (`[NeZero p]`, `[Nontrivial 𝕜]`). -/
@[simp, grind =]
theorem natDegree_quasiDetPolyQ [NeZero p] [Nontrivial 𝕜] (m : ℤ → Matrix (Fin p) (Fin p) 𝕜)
    (θ : ℕ) (α : ℤ) (n : ℕ) (hM : IsUnit (deformedMomentMatrix m θ α n)) :
    (quasiDetPolyQ m θ α n).natDegree = n := by
  rw [quasiDetPolyQ_def, natDegree_polyTranspose]
  have h1 : (monomial n (1 : Matrix (Fin p) (Fin p) 𝕜)).natDegree = n :=
    Polynomial.natDegree_monomial_eq n (one_ne_zero : (1 : Matrix (Fin p) (Fin p) 𝕜) ≠ 0)
  have hle : (quasiDetPolyQTranspose m θ α n).natDegree ≤ n := by
    rw [quasiDetPolyQTranspose_eq_monomial_sub_sum m θ α n hM]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq h1) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, X_pow_mul_C, ← mul_assoc, ← map_mul]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hlead : (quasiDetPolyQTranspose m θ α n).coeff n = 1 := by
    rw [quasiDetPolyQTranspose_eq_monomial_sub_sum m θ α n hM]
    simp only [coeff_sub, coeff_monomial_same, finset_sum_coeff_mat]
    suffices h0 : ∑ j : Fin n, (monomial j.val (1 : Matrix (Fin p) (Fin p) 𝕜) *
        C (∑ i : Fin n, Ring.inverse (deformedMomentMatrix m θ α n) j i *
          m (α + ↑i.val + ↑n * ↑θ))).coeff n = 0 by rw [h0, sub_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, X_pow_mul_C, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_X_pow, ite_eq_right (by omega), mul_zero]
  exact le_antisymm hle
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [hlead]; exact (one_ne_zero : (1 : Matrix (Fin p) (Fin p) 𝕜) ≠ 0)))

private lemma isUnit_schur_of_isUnit_fromBlocks {k R : Type*} [Fintype k] [DecidableEq k] [Ring R]
    (A : Matrix k k R) (B : Matrix k Unit R) (C : Matrix Unit k R) (D : Matrix Unit Unit R)
    (hA : IsUnit A) (hBlock : IsUnit (fromBlocks A B C D)) :
    IsUnit ((D - C * Ring.inverse A * B) () ()) := by
  let L : Matrix (k ⊕ Unit) (k ⊕ Unit) R := fromBlocks 1 0 (C * Ring.inverse A) 1
  let LInv : Matrix (k ⊕ Unit) (k ⊕ Unit) R := fromBlocks 1 0 (-(C * Ring.inverse A)) 1
  let U : Matrix (k ⊕ Unit) (k ⊕ Unit) R := fromBlocks 1 (Ring.inverse A * B) 0 1
  let UInv : Matrix (k ⊕ Unit) (k ⊕ Unit) R := fromBlocks 1 (-(Ring.inverse A * B)) 0 1
  have hLL : LInv * L = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [L, LInv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]
  have hLL' : L * LInv = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [L, LInv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]
  have hUU : UInv * U = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [U, UInv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]
  have hUU' : U * UInv = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [U, UInv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]
  have hAB : A * (Ring.inverse A * B) = B := by
    rw [← Matrix.mul_assoc, Ring.mul_inverse_cancel A hA, Matrix.one_mul]
  have hCA : C * Ring.inverse A * A = C := by
    rw [Matrix.mul_assoc, Ring.inverse_mul_cancel A hA, Matrix.mul_one]
  have hFac : L * fromBlocks A 0 0 (D - C * Ring.inverse A * B) * U = fromBlocks A B C D := by
    have h1 := fromBlocks_multiply (1 : Matrix k k R) (0 : Matrix k Unit R)
      (C * Ring.inverse A) (1 : Matrix Unit Unit R) A (0 : Matrix k Unit R)
      (0 : Matrix Unit k R) (D - C * Ring.inverse A * B)
    simp only [L, U]
    rw [h1, fromBlocks_multiply]
    congr 1 <;> ext <;> simp [hAB, hCA, ← Matrix.mul_assoc]
  have hEq : fromBlocks A 0 0 (D - C * Ring.inverse A * B) =
      LInv * fromBlocks A B C D * UInv := by
    calc
      fromBlocks A 0 0 (D - C * Ring.inverse A * B)
          = (LInv * L) * fromBlocks A 0 0 (D - C * Ring.inverse A * B) * (U * UInv) := by
              rw [hLL, one_mul, hUU', mul_one]
      _ = LInv * (L * fromBlocks A 0 0 (D - C * Ring.inverse A * B) * U) * UInv := by
              simp only [Matrix.mul_assoc]
      _ = LInv * fromBlocks A B C D * UInv := by rw [hFac]
  rcases hBlock with ⟨uB, huB⟩
  let V : Matrix (k ⊕ Unit) (k ⊕ Unit) R := U * uB.inv * L
  have hVR : fromBlocks A 0 0 (D - C * Ring.inverse A * B) * V = 1 := by
    calc
      fromBlocks A 0 0 (D - C * Ring.inverse A * B) * V
          = LInv * (uB.val * (UInv * U) * uB.inv) * L := by
              rw [hEq, ← huB]; simp only [V, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, mul_one, uB.val_inv, mul_one, hLL]
  have hVL : V * fromBlocks A 0 0 (D - C * Ring.inverse A * B) = 1 := by
    calc
      V * fromBlocks A 0 0 (D - C * Ring.inverse A * B)
          = U * (uB.inv * (L * LInv) * uB.val) * UInv := by
              rw [hEq, ← huB]; simp only [V, Matrix.mul_assoc]
      _ = 1 := by rw [hLL', mul_one, uB.inv_val, mul_one, hUU']
  refine ⟨⟨(D - C * Ring.inverse A * B) () (), V (Sum.inr ()) (Sum.inr ()), ?_, ?_⟩, rfl⟩
  · have h1 := congrFun (congrFun hVR (Sum.inr ())) (Sum.inr ())
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks] using h1
  · have h2 := congrFun (congrFun hVL (Sum.inr ())) (Sum.inr ())
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks] using h2

private def finSnocUnitEquiv (n : ℕ) : (Fin n ⊕ Unit) ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv
    | Sum.inl i => by simp
    | Sum.inr () => by simp
  right_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- When both `deformedMomentMatrix m θ α n` and `deformedMomentMatrix m θ α (n + 1)` are units,
the Hankel quasi-determinant `quasiDetNormH m θ α n` is a unit. -/
theorem isUnit_quasiDetNormH (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ)
    (hMn : IsUnit (deformedMomentMatrix m θ α n))
    (hMn1 : IsUnit (deformedMomentMatrix m θ α (n + 1))) :
    IsUnit (quasiDetNormH m θ α n) := by
  let M := deformedMomentMatrix m θ α (n + 1)
  let e := finSnocUnitEquiv n
  let A : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜) := deformedMomentMatrix m θ α n
  let B : Matrix (Fin n) Unit (Matrix (Fin p) (Fin p) 𝕜) :=
    Matrix.of fun i _ ↦ M i.castSucc (Fin.last n)
  let C : Matrix Unit (Fin n) (Matrix (Fin p) (Fin p) 𝕜) :=
    Matrix.of fun _ j ↦ M (Fin.last n) j.castSucc
  let D : Matrix Unit Unit (Matrix (Fin p) (Fin p) 𝕜) :=
    Matrix.of fun _ _ ↦ M (Fin.last n) (Fin.last n)
  have hSub : M.submatrix e e = fromBlocks A B C D := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> rfl
  have hBlock : IsUnit (fromBlocks A B C D) := by
    rw [← hSub]
    rcases hMn1 with ⟨u, hu⟩
    refine ⟨⟨M.submatrix e e, u.inv.submatrix e e, ?_, ?_⟩, rfl⟩
    · refine Matrix.ext fun x y ↦ ?_
      rw [Matrix.mul_apply]
      simp only [submatrix_apply]
      rw [e.sum_comp (fun j ↦ M (e x) j * u.inv j (e y))]
      have h := congrFun (congrFun u.val_inv (e x)) (e y)
      rw [hu, Matrix.mul_apply] at h
      simpa [M, Matrix.one_apply, e.injective.eq_iff] using h
    · refine Matrix.ext fun x y ↦ ?_
      rw [Matrix.mul_apply]
      simp only [submatrix_apply]
      rw [e.sum_comp (fun j ↦ u.inv (e x) j * M j (e y))]
      have h := congrFun (congrFun u.inv_val (e x)) (e y)
      rw [hu, Matrix.mul_apply] at h
      simpa [M, Matrix.one_apply, e.injective.eq_iff] using h
  have hSchur := isUnit_schur_of_isUnit_fromBlocks A B C D hMn hBlock
  have hEq : (D - C * Ring.inverse A * B) () () = quasiDetNormH m θ α n := by
    rw [quasiDetNormH_def, quasiDet_fin_last]; rfl
  rwa [hEq] at hSchur

end QuasiDetDefs

/-! ### Existence and quasi-determinant uniqueness of `θ`-biorthogonal polynomials -/

section ExistenceAndUniqueness

variable {p : ℕ}

private lemma adjBilin_monomial {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ) (a b : ℕ) :
    adjacentThetaBilinearForm W θ α (monomial a 1) (monomial b 1) =
      matrixMoment W (α + (a : ℤ) + (b : ℤ) * (θ : ℤ)) := by
  by_cases hp : p = 0
  · subst hp; exact Subsingleton.elim _ _
  have : NeZero p := ⟨hp⟩
  rw [adjacentThetaBilinearForm_eq_sum_matrixMoment hW]
  have ha : (monomial a (1 : Matrix (Fin p) (Fin p) ℝ)).natDegree = a :=
    Polynomial.natDegree_monomial_eq a (one_ne_zero : (1 : Matrix (Fin p) (Fin p) ℝ) ≠ 0)
  have hb : (monomial b (1 : Matrix (Fin p) (Fin p) ℝ)).natDegree = b :=
    Polynomial.natDegree_monomial_eq b (one_ne_zero : (1 : Matrix (Fin p) (Fin p) ℝ) ≠ 0)
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hjb; rw [Polynomial.coeff_monomial_of_ne _ hjb]; simp
  · intro hb'; exact (hb' (Finset.mem_range.mpr (by omega))).elim
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_monomial_of_ne _ hia]; simp
  · intro ha'; exact (ha' (Finset.mem_range.mpr (by omega))).elim

private lemma adjBilin_sum_left {ι : Type*} (s : Finset ι) {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    (f : ι → (Matrix (Fin p) (Fin p) ℝ)[X]) (g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (∑ i ∈ s, f i) g =
      ∑ i ∈ s, adjacentThetaBilinearForm W θ α (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, adjacentThetaBilinearForm_def, thetaBilinearForm_left_add hW]
      simp only [← adjacentThetaBilinearForm_def, ih, Finset.sum_insert ha]

private lemma adjBilin_sum_right {ι : Type*} (s : Finset ι) {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    (f : (Matrix (Fin p) (Fin p) ℝ)[X]) (g : ι → (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f (∑ j ∈ s, g j) =
      ∑ j ∈ s, adjacentThetaBilinearForm W θ α f (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, adjacentThetaBilinearForm_def, thetaBilinearForm_right_add hW]
      simp only [← adjacentThetaBilinearForm_def, ih, Finset.sum_insert ha]

private lemma adjBilin_sub_left {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    (f₁ f₂ g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (f₁ - f₂) g =
      adjacentThetaBilinearForm W θ α f₁ g - adjacentThetaBilinearForm W θ α f₂ g := by
  have h := thetaBilinearForm_left_bimodule hW θ 1 (-1) f₁ f₂ g
  simpa [adjacentThetaBilinearForm_def, sub_eq_add_neg, neg_one_mul] using h

private lemma adjBilin_sub_right {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    (f g₁ g₂ : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f (g₁ - g₂) =
      adjacentThetaBilinearForm W θ α f g₁ - adjacentThetaBilinearForm W θ α f g₂ := by
  have h := thetaBilinearForm_right_bimodule hW θ 1 (-1) f g₁ g₂
  simpa [adjacentThetaBilinearForm_def, sub_eq_add_neg, neg_one_mul] using h

private lemma adjBilin_C_mul_left {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ) (L : Matrix (Fin p) (Fin p) ℝ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (C L * f) g = L * adjacentThetaBilinearForm W θ α f g :=
  thetaBilinearForm_C_mul_left hW θ L f g

private lemma adjBilin_C_mul_right {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ) (R : Matrix (Fin p) (Fin p) ℝ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f (C R * g) = adjacentThetaBilinearForm W θ α f g * Rᵀ :=
  thetaBilinearForm_C_mul_right hW θ R f g

/-- Monomial orthogonality of `quasiDetPolyP` for `k ≤ n`. -/
theorem adjacentThetaBilinearForm_quasiDetPolyP_monomial {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ) (n k : ℕ) (hkn : k ≤ n)
    (hMn : IsUnit (deformedMomentMatrix (matrixMoment W) θ α n)) :
    adjacentThetaBilinearForm W θ α
        (quasiDetPolyP (matrixMoment W) θ α n) (monomial k 1) =
      if k = n then quasiDetNormH (matrixMoment W) θ α n else 0 := by
  let m := matrixMoment W
  let Mn := deformedMomentMatrix m θ α n
  rw [quasiDetPolyP_eq_monomial_sub_sum m θ α n hMn, adjBilin_sub_left hW, adjBilin_monomial hW,
    adjBilin_sum_left _ hW]
  simp_rw [adjBilin_C_mul_left hW, adjBilin_monomial hW]
  by_cases hkeq : k = n
  · subst hkeq
    rw [ite_eq_left rfl, quasiDetNormH_def, quasiDet_fin_last,
      deformedMomentMatrix_submatrix_castSucc]
    dsimp only [Mn, m]
    simp only [deformedMomentMatrix_apply, Fin.val_last, Fin.val_castSucc, Matrix.mul_apply,
      of_apply, Finset.sum_mul]
  · rw [ite_eq_right hkeq, sub_eq_zero]
    let k' : Fin n := ⟨k, by omega⟩
    have hInner : ∀ j : Fin n,
        ∑ i : Fin n, Ring.inverse Mn j i * m (α + (i.val : ℤ) + (k : ℤ) * (θ : ℤ)) =
          if j = k' then 1 else 0 := by
      intro j
      have hInv := congrFun (congrFun (Ring.inverse_mul_cancel Mn hMn) j) k'
      rw [Matrix.mul_apply, Matrix.one_apply] at hInv
      exact hInv
    calc
      m (α + (n : ℤ) + (k : ℤ) * (θ : ℤ))
          = ∑ j : Fin n,
              m (α + (n : ℤ) + (j.val : ℤ) * (θ : ℤ)) * (if j = k' then 1 else 0) := by
              rw [Finset.sum_eq_single k']
              · simp [k']
              · intro j _ hjk; simp [hjk]
              · simp
      _ = ∑ j : Fin n, m (α + (n : ℤ) + (j.val : ℤ) * (θ : ℤ)) *
            ∑ i : Fin n, Ring.inverse Mn j i * m (α + (i.val : ℤ) + (k : ℤ) * (θ : ℤ)) := by
            simp_rw [hInner]
      _ = ∑ i : Fin n, (∑ j : Fin n,
            m (α + (n : ℤ) + (j.val : ℤ) * (θ : ℤ)) * Ring.inverse Mn j i) *
              m (α + (i.val : ℤ) + (k : ℤ) * (θ : ℤ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_mul, Matrix.mul_assoc]

/-- Monomial orthogonality of `quasiDetPolyQ` for `k < n`. -/
theorem adjacentThetaBilinearForm_monomial_quasiDetPolyQ {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ) (n k : ℕ) (hkn : k < n)
    (hMn : IsUnit (deformedMomentMatrix (matrixMoment W) θ α n)) :
    adjacentThetaBilinearForm W θ α
        (monomial k 1) (quasiDetPolyQ (matrixMoment W) θ α n) = 0 := by
  let m := matrixMoment W
  let Mn := deformedMomentMatrix m θ α n
  rw [quasiDetPolyQ_eq_monomial_sub_sum m θ α n hMn, adjBilin_sub_right hW, adjBilin_monomial hW,
    adjBilin_sum_right _ hW]
  simp_rw [adjBilin_C_mul_right hW, transpose_transpose, adjBilin_monomial hW]
  rw [sub_eq_zero]
  let k' : Fin n := ⟨k, hkn⟩
  have hInner : ∀ i : Fin n,
      ∑ j : Fin n, m (α + (k : ℤ) + (j.val : ℤ) * (θ : ℤ)) * Ring.inverse Mn j i =
        if k' = i then 1 else 0 := by
    intro i
    have hInv := congrFun (congrFun (Ring.mul_inverse_cancel Mn hMn) k') i
    rw [Matrix.mul_apply, Matrix.one_apply] at hInv
    exact hInv
  calc
    m (α + (k : ℤ) + (n : ℤ) * (θ : ℤ))
        = ∑ i : Fin n,
            (if k' = i then 1 else 0) * m (α + (i.val : ℤ) + (n : ℤ) * (θ : ℤ)) := by
            rw [Finset.sum_eq_single k']
            · simp [k']
            · intro i _ hki; simp [hki.symm]
            · simp
    _ = ∑ i : Fin n,
          (∑ j : Fin n, m (α + (k : ℤ) + (j.val : ℤ) * (θ : ℤ)) * Ring.inverse Mn j i) *
            m (α + (i.val : ℤ) + (n : ℤ) * (θ : ℤ)) := by
          simp_rw [hInner]
    _ = ∑ j : Fin n, m (α + (k : ℤ) + (j.val : ℤ) * (θ : ℤ)) *
          ∑ i : Fin n, Ring.inverse Mn j i * m (α + (i.val : ℤ) + (n : ℤ) * (θ : ℤ)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.mul_sum, Matrix.mul_assoc]

/-- Existence of adjacent monic `θ`-biorthogonal polynomials via bordered quasi-determinants
whenever `adjacentWeight W α` has integrable nonnegative moments and invertible `θ`-deformed
moment matrices. -/
theorem isThetaBiorthogonal_adjacent_quasiDet [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    (hM : ∀ n, IsUnit (deformedMomentMatrix (matrixMoment W) θ α n)) :
    IsThetaBiorthogonal (adjacentWeight W α) θ
      (quasiDetPolyP (matrixMoment W) θ α) (quasiDetPolyQ (matrixMoment W) θ α)
      (quasiDetNormH (matrixMoment W) θ α) := by
  rw [isThetaBiorthogonal_iff_monomial hW θ
    (fun n ↦ monic_quasiDetPolyP _ θ α n (hM n))
    (fun n ↦ natDegree_quasiDetPolyP _ θ α n (hM n))
    (fun n ↦ monic_quasiDetPolyQ _ θ α n (hM n))
    (fun n ↦ natDegree_quasiDetPolyQ _ θ α n (hM n))]
  refine ⟨fun n ↦ isUnit_quasiDetNormH _ θ α n (hM n) (hM (n + 1)), fun n i hin ↦ ?_,
    fun n ↦ ?_, fun n i hin ↦ ?_⟩
  · have h := adjacentThetaBilinearForm_quasiDetPolyP_monomial hW θ n i (by omega) (hM n)
    rw [ite_eq_right (by omega)] at h
    simpa [adjacentThetaBilinearForm_def, ← C_mul_X_pow_eq_monomial] using h
  · have h := adjacentThetaBilinearForm_quasiDetPolyP_monomial hW θ n n (le_refl n) (hM n)
    rw [ite_eq_left rfl] at h
    simpa [adjacentThetaBilinearForm_def, ← C_mul_X_pow_eq_monomial] using h
  · have h := adjacentThetaBilinearForm_monomial_quasiDetPolyQ hW θ n i hin (hM n)
    simpa [adjacentThetaBilinearForm_def, ← C_mul_X_pow_eq_monomial] using h

/-- Existence of monic `θ`-biorthogonal polynomials at `α = 0` via bordered quasi-determinants
under `HasIntegrableMoments W`. -/
theorem isThetaBiorthogonal_quasiDet [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ)
    (hM : ∀ n, IsUnit (deformedMomentMatrix (matrixMoment W) θ 0 n)) :
    IsThetaBiorthogonal W θ
      (quasiDetPolyP (matrixMoment W) θ 0) (quasiDetPolyQ (matrixMoment W) θ 0)
      (quasiDetNormH (matrixMoment W) θ 0) := by
  have hW0 : HasIntegrableMoments (adjacentWeight W 0) := by rwa [adjacentWeight_zero]
  simpa only [adjacentWeight_zero] using isThetaBiorthogonal_adjacent_quasiDet hW0 θ hM

private lemma pow_apply_eq_zero_of_strictLower_ring {n : ℕ} {R : Type*} [Ring R]
    {N : Matrix (Fin n) (Fin n) R} (hN : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0) :
    ∀ (r : ℕ) (i j : Fin n), i.val < j.val + r → (N ^ r) i j = 0
  | 0, i, j, hij => by
      have hne : i ≠ j := fun h ↦ by rw [h] at hij; omega
      simp [hne]
  | r + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k.val ≤ j.val
      · rw [hN k j hkj, mul_zero]
      · rw [pow_apply_eq_zero_of_strictLower_ring hN r i k (by omega), zero_mul]

private lemma isUnit_of_unitLowerTriangular {n : ℕ} {R : Type*} [Ring R]
    (L : Matrix (Fin n) (Fin n) R) (hdiag : ∀ i : Fin n, L i i = 1)
    (hupper : ∀ i j : Fin n, i.val < j.val → L i j = 0) :
    IsUnit L := by
  let N : Matrix (Fin n) (Fin n) R := L - 1
  have hN : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; simp [N, hdiag]
    · simp [N, heq, hupper i j (by omega)]
  have hNil : N ^ n = 0 :=
    Matrix.ext fun i j ↦ pow_apply_eq_zero_of_strictLower_ring hN n i j (by omega)
  let LInv : Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, (-N) ^ k
  have h1 : L * LInv = 1 := by
    have hL : L = 1 - (-N) := by simp [N]
    rw [hL]
    have hgeom : ∀ m : ℕ, (1 - (-N)) * (∑ k ∈ Finset.range m, (-N) ^ k) = 1 - (-N) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ', sub_add_sub_cancel]
    rw [hgeom n, neg_pow, hNil, mul_zero, sub_zero]
  have h2 : LInv * L = 1 := by
    have hL : L = 1 - (-N) := by simp [N]
    rw [hL]
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (-N) ^ k) * (1 - (-N)) = 1 - (-N) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ, sub_add_sub_cancel]
    rw [hgeom n, neg_pow, hNil, mul_zero, sub_zero]
  exact ⟨⟨L, LInv, h1, h2⟩, rfl⟩

/-- Any monic `θ`-biorthogonal polynomial family for `adjacentWeight W α` forces every finite
`θ`-deformed moment matrix `deformedMomentMatrix (matrixMoment W) θ α n` to be invertible. -/
theorem isUnit_deformedMomentMatrix_of_isThetaBiorthogonal {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    {P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal (adjacentWeight W α) θ P Q H)
    (hPmon : ∀ n, (P n).Monic) (hQmon : ∀ n, (Q n).Monic) (n : ℕ) :
    IsUnit (deformedMomentMatrix (matrixMoment W) θ α n) := by
  let LP : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.of fun i j ↦ (P i.val).coeff j.val
  let LQ : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.of fun i j ↦ (Q i.val).coeff j.val
  have hPdeg : ∀ k, (P k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).1
  have hQdeg : ∀ k, (Q k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).2
  have hLP : IsUnit LP := isUnit_of_unitLowerTriangular LP
    (fun i ↦ by
      have := (hPmon i.val).leadingCoeff
      rwa [Polynomial.leadingCoeff, hPdeg i.val] at this)
    (fun i j hij ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg i.val]; exact hij))
  have hLQ : IsUnit LQ := isUnit_of_unitLowerTriangular LQ
    (fun i ↦ by
      have := (hQmon i.val).leadingCoeff
      rwa [Polynomial.leadingCoeff, hQdeg i.val] at this)
    (fun i j hij ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg i.val]; exact hij))
  have hLQT : IsUnit (blockTranspose LQ) := (isUnit_blockTranspose_iff LQ).mpr hLQ
  have hFact : LP * deformedMomentMatrix (matrixMoment W) θ α n * blockTranspose LQ =
      Matrix.diagonal (fun i : Fin n ↦ H i.val) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    have hBilin := adjacentThetaBilinearForm_eq_sum_matrixMoment hW θ (P i.val) (Q j.val)
    rw [adjacentThetaBilinearForm_def, hPQ.2.2 i.val j.val, hPdeg i.val, hQdeg j.val] at hBilin
    have hLHS : (∑ x : Fin n, (∑ u : Fin n, LP i u *
          deformedMomentMatrix (matrixMoment W) θ α n u x) * (blockTranspose LQ) x j) =
        ∑ u ∈ Finset.range (i.val + 1), ∑ v ∈ Finset.range (j.val + 1),
          (P i.val).coeff u * matrixMoment W (α + (u : ℤ) + (v : ℤ) * (θ : ℤ)) *
            ((Q j.val).coeff v)ᵀ := by
      have h1 : ∀ u : Fin n,
          (∑ x : Fin n, LP i u * deformedMomentMatrix (matrixMoment W) θ α n u x *
            (blockTranspose LQ) x j) =
          if u.val ≤ i.val then
            ∑ v ∈ Finset.range (j.val + 1),
              (P i.val).coeff u.val * matrixMoment W (α + (u.val : ℤ) + (v : ℤ) * (θ : ℤ)) *
                ((Q j.val).coeff v)ᵀ
          else 0 := by
        intro u
        by_cases hui : u.val ≤ i.val
        · rw [ite_eq_left hui]
          have h2 : ∀ x : Fin n,
              LP i u * deformedMomentMatrix (matrixMoment W) θ α n u x * (blockTranspose LQ) x j =
              if x.val ≤ j.val then
                (P i.val).coeff u.val * matrixMoment W (α + (u.val : ℤ) + (x.val : ℤ) * (θ : ℤ)) *
                  ((Q j.val).coeff x.val)ᵀ
              else 0 := by
            intro x
            by_cases hxj : x.val ≤ j.val
            · rw [ite_eq_left hxj]; rfl
            · rw [ite_eq_right hxj]
              have h0 : (Q j.val).coeff x.val = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg j.val]; omega)
              simp [blockTranspose_apply, LQ, h0]
          simp_rw [h2]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (x : Fin n) _ ↦ x.val) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_range.mpr (by omega)
          · intro x₁ _ x₂ _ h; exact Fin.ext h
          · intro v hv
            rw [Finset.mem_range] at hv
            refine ⟨⟨v, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro x _; rfl
        · rw [ite_eq_right hui]
          have h0 : (P i.val).coeff u.val = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg i.val]; omega)
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          simp [LP, h0]
      calc
        (∑ x : Fin n, (∑ u : Fin n, LP i u *
              deformedMomentMatrix (matrixMoment W) θ α n u x) * (blockTranspose LQ) x j)
            = ∑ u : Fin n, ∑ x : Fin n,
                LP i u * deformedMomentMatrix (matrixMoment W) θ α n u x *
                  (blockTranspose LQ) x j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_mul]
        _ = ∑ u : Fin n, if u.val ≤ i.val then
              ∑ v ∈ Finset.range (j.val + 1),
                (P i.val).coeff u.val * matrixMoment W (α + (u.val : ℤ) + (v : ℤ) * (θ : ℤ)) *
                  ((Q j.val).coeff v)ᵀ
            else 0 := Finset.sum_congr rfl fun u _ ↦ h1 u
        _ = ∑ u ∈ Finset.range (i.val + 1), ∑ v ∈ Finset.range (j.val + 1),
              (P i.val).coeff u * matrixMoment W (α + (u : ℤ) + (v : ℤ) * (θ : ℤ)) *
                ((Q j.val).coeff v)ᵀ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun (u : Fin n) _ ↦ u.val) ?_ ?_ ?_ ?_
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact Finset.mem_range.mpr (by omega)
            · intro u₁ _ u₂ _ h; exact Fin.ext h
            · intro u hu
              rw [Finset.mem_range] at hu
              refine ⟨⟨u, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro u _; rfl
    rw [hLHS, ← hBilin]
    by_cases hij : i = j
    · subst hij; simp
    · have hv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [hij, hv]
  have hDiag : IsUnit (Matrix.diagonal (fun i : Fin n ↦ H i.val)) := by
    choose u hu using fun i : Fin n ↦ hPQ.2.1 i.val
    refine ⟨⟨Matrix.diagonal (fun i : Fin n ↦ H i.val),
      Matrix.diagonal (fun i : Fin n ↦ (u i).inv), ?_, ?_⟩, rfl⟩
    · refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [← hu]
      · simp [hij]
    · refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [← hu]
      · simp [hij]
  rcases hLP with ⟨uP, huP⟩
  rcases hLQT with ⟨uQ, huQ⟩
  rcases hDiag with ⟨uD, huD⟩
  have hM : deformedMomentMatrix (matrixMoment W) θ α n = uP.inv * uD.val * uQ.inv := by
    calc
      deformedMomentMatrix (matrixMoment W) θ α n
          = (uP.inv * uP.val) * deformedMomentMatrix (matrixMoment W) θ α n *
              (uQ.val * uQ.inv) := by
                rw [uP.inv_val, one_mul, uQ.val_inv, mul_one]
      _ = uP.inv * (LP * deformedMomentMatrix (matrixMoment W) θ α n *
            blockTranspose LQ) * uQ.inv := by
              rw [huP, huQ]; simp only [Matrix.mul_assoc]
      _ = uP.inv * uD.val * uQ.inv := by
              rw [hFact, ← huD]
  refine ⟨⟨deformedMomentMatrix (matrixMoment W) θ α n, uQ.val * uD.inv * uP.val, ?_, ?_⟩, rfl⟩
  · calc
      deformedMomentMatrix (matrixMoment W) θ α n * (uQ.val * uD.inv * uP.val)
          = uP.inv * (uD.val * (uQ.inv * uQ.val) * uD.inv) * uP.val := by
              rw [hM]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [uQ.inv_val, mul_one, uD.val_inv, mul_one, uP.inv_val]
  · calc
      (uQ.val * uD.inv * uP.val) * deformedMomentMatrix (matrixMoment W) θ α n
          = uQ.val * (uD.inv * (uP.val * uP.inv) * uD.val) * uQ.inv := by
              rw [hM]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [uP.val_inv, mul_one, uD.inv_val, mul_one, uQ.val_inv]

/-- Uniqueness of adjacent monic `θ`-biorthogonal polynomial families: any monic `P`, `Q`, `H`
satisfying `IsThetaBiorthogonal (adjacentWeight W α) θ P Q H` under
`HasIntegrableMoments (adjacentWeight W α)` coincide identically with `quasiDetPolyP`,
`quasiDetPolyQ`, and `quasiDetNormH`. -/
theorem eq_adjacent_quasiDet_of_isThetaBiorthogonal [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    {P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal (adjacentWeight W α) θ P Q H)
    (hPmon : ∀ n, (P n).Monic) (hQmon : ∀ n, (Q n).Monic) :
    (∀ n, P n = quasiDetPolyP (matrixMoment W) θ α n) ∧
      (∀ n, Q n = quasiDetPolyQ (matrixMoment W) θ α n) ∧
      (∀ n, H n = quasiDetNormH (matrixMoment W) θ α n) := by
  have hM := fun n ↦ isUnit_deformedMomentMatrix_of_isThetaBiorthogonal hW θ hPQ hPmon hQmon n
  have hQDet := isThetaBiorthogonal_adjacent_quasiDet hW θ hM
  have hPdeg : ∀ k, (P k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).1
  have hQdeg : ∀ k, (Q k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).2
  have hP_eq : ∀ n, P n = quasiDetPolyP (matrixMoment W) θ α n := by
    intro n
    cases n with
    | zero =>
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero (hPdeg 0)
        have hc1 : (P 0).coeff 0 = 1 := by
          have := (hPmon 0).leadingCoeff; rwa [Polynomial.leadingCoeff, hPdeg 0] at this
        have h2 := Polynomial.eq_C_of_natDegree_eq_zero (natDegree_quasiDetPolyP _ θ α 0 (hM 0))
        have hc2 : (quasiDetPolyP (matrixMoment W) θ α 0).coeff 0 = 1 := by
          have := (monic_quasiDetPolyP _ θ α 0 (hM 0)).leadingCoeff
          rwa [Polynomial.leadingCoeff, natDegree_quasiDetPolyP _ θ α 0 (hM 0)] at this
        rw [h1, hc1, h2, hc2]
    | succ m =>
        let D := P (m + 1) - quasiDetPolyP (matrixMoment W) θ α (m + 1)
        have hDdeg : D.natDegree ≤ m := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          by_cases hkm : k = m + 1
          · subst hkm
            have hc1 : (P (m + 1)).coeff (m + 1) = 1 := by
              have := (hPmon (m + 1)).leadingCoeff
              rwa [Polynomial.leadingCoeff, hPdeg (m + 1)] at this
            have hc2 : (quasiDetPolyP (matrixMoment W) θ α (m + 1)).coeff (m + 1) = 1 := by
              have := (monic_quasiDetPolyP _ θ α (m + 1) (hM (m + 1))).leadingCoeff
              rwa [Polynomial.leadingCoeff,
                natDegree_quasiDetPolyP _ θ α (m + 1) (hM (m + 1))] at this
            simp [D, hc1, hc2]
          · have h1 : (P (m + 1)).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg (m + 1)]; omega)
            have h2 : (quasiDetPolyP (matrixMoment W) θ α (m + 1)).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (by rw [natDegree_quasiDetPolyP _ θ α (m + 1) (hM (m + 1))]; omega)
            simp [D, h1, h2]
        obtain ⟨c, hc⟩ := exists_monic_seq_coeff hPmon hPdeg m D hDdeg
        have hc0 : ∀ j ≤ m, c j = 0 := by
          intro j hjm
          have hpair : adjacentThetaBilinearForm W θ α D (Q j) = 0 := by
            rw [adjBilin_sub_left hW, adjacentThetaBilinearForm_def,
              hPQ.2.2 (m + 1) j, ite_eq_right (by omega), zero_sub, neg_eq_zero]
            have hmono := (isThetaBiorthogonal_iff_monomial hW θ
              (fun k ↦ monic_quasiDetPolyP _ θ α k (hM k))
              (fun k ↦ natDegree_quasiDetPolyP _ θ α k (hM k))
              (fun k ↦ monic_quasiDetPolyQ _ θ α k (hM k))
              (fun k ↦ natDegree_quasiDetPolyQ _ θ α k (hM k))
              (quasiDetNormH (matrixMoment W) θ α)).mp hQDet
            rw [Polynomial.as_sum_range' (Q j) (n := j + 1) (by rw [hQdeg j]; omega),
              adjBilin_sum_right _ hW]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [← C_mul_X_pow_eq_monomial, adjBilin_C_mul_right hW, adjacentThetaBilinearForm_def,
              hmono.2.1 (m + 1) i (by omega), zero_mul]
          rw [hc, adjBilin_sum_left _ hW] at hpair
          have hsum : ∑ i ∈ Finset.range (m + 1),
              adjacentThetaBilinearForm W θ α (C (c i) * P i) (Q j) = c j * H j := by
            rw [Finset.sum_eq_single j]
            · rw [adjBilin_C_mul_left hW, adjacentThetaBilinearForm_def,
                hPQ.2.2 j j, ite_eq_left rfl]
            · intro i _ hij
              rw [adjBilin_C_mul_left hW, adjacentThetaBilinearForm_def,
                hPQ.2.2 i j, ite_eq_right hij, mul_zero]
            · intro hj; exact (hj (Finset.mem_range.mpr (by omega))).elim
          rw [hsum] at hpair
          exact (hPQ.2.1 j).mul_left_eq_zero.mp hpair
        have hD0 : D = 0 := by
          rw [hc]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [hc0 j (by omega), map_zero, zero_mul]
        exact sub_eq_zero.mp hD0
  have hQ_eq : ∀ n, Q n = quasiDetPolyQ (matrixMoment W) θ α n := by
    intro n
    cases n with
    | zero =>
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero (hQdeg 0)
        have hc1 : (Q 0).coeff 0 = 1 := by
          have := (hQmon 0).leadingCoeff; rwa [Polynomial.leadingCoeff, hQdeg 0] at this
        have h2 := Polynomial.eq_C_of_natDegree_eq_zero (natDegree_quasiDetPolyQ _ θ α 0 (hM 0))
        have hc2 : (quasiDetPolyQ (matrixMoment W) θ α 0).coeff 0 = 1 := by
          have := (monic_quasiDetPolyQ _ θ α 0 (hM 0)).leadingCoeff
          rwa [Polynomial.leadingCoeff, natDegree_quasiDetPolyQ _ θ α 0 (hM 0)] at this
        rw [h1, hc1, h2, hc2]
    | succ m =>
        let D := Q (m + 1) - quasiDetPolyQ (matrixMoment W) θ α (m + 1)
        have hDdeg : D.natDegree ≤ m := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          by_cases hkm : k = m + 1
          · subst hkm
            have hc1 : (Q (m + 1)).coeff (m + 1) = 1 := by
              have := (hQmon (m + 1)).leadingCoeff
              rwa [Polynomial.leadingCoeff, hQdeg (m + 1)] at this
            have hc2 : (quasiDetPolyQ (matrixMoment W) θ α (m + 1)).coeff (m + 1) = 1 := by
              have := (monic_quasiDetPolyQ _ θ α (m + 1) (hM (m + 1))).leadingCoeff
              rwa [Polynomial.leadingCoeff,
                natDegree_quasiDetPolyQ _ θ α (m + 1) (hM (m + 1))] at this
            simp [D, hc1, hc2]
          · have h1 : (Q (m + 1)).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg (m + 1)]; omega)
            have h2 : (quasiDetPolyQ (matrixMoment W) θ α (m + 1)).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (by rw [natDegree_quasiDetPolyQ _ θ α (m + 1) (hM (m + 1))]; omega)
            simp [D, h1, h2]
        obtain ⟨c, hc⟩ := exists_monic_seq_coeff hQmon hQdeg m D hDdeg
        have hc0 : ∀ j ≤ m, c j = 0 := by
          intro j hjm
          have hpair : adjacentThetaBilinearForm W θ α (P j) D = 0 := by
            rw [adjBilin_sub_right hW, adjacentThetaBilinearForm_def,
              hPQ.2.2 j (m + 1), ite_eq_right (by omega), zero_sub,
              neg_eq_zero, hP_eq j, adjacentThetaBilinearForm_def,
              hQDet.2.2 j (m + 1), ite_eq_right (by omega)]
          rw [hc, adjBilin_sum_right _ hW] at hpair
          have hsum : ∑ i ∈ Finset.range (m + 1),
              adjacentThetaBilinearForm W θ α (P j) (C (c i) * Q i) = H j * (c j)ᵀ := by
            rw [Finset.sum_eq_single j]
            · rw [adjBilin_C_mul_right hW, adjacentThetaBilinearForm_def,
                hPQ.2.2 j j, ite_eq_left rfl]
            · intro i _ hij
              rw [adjBilin_C_mul_right hW, adjacentThetaBilinearForm_def,
                hPQ.2.2 j i, ite_eq_right hij.symm, zero_mul]
            · intro hj; exact (hj (Finset.mem_range.mpr (by omega))).elim
          rw [hsum] at hpair
          have hct : (c j)ᵀ = 0 := (hPQ.2.1 j).mul_right_eq_zero.mp hpair
          simpa using congrArg Matrix.transpose hct
        have hD0 : D = 0 := by
          rw [hc]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [hc0 j (by omega), map_zero, zero_mul]
        exact sub_eq_zero.mp hD0
  refine ⟨hP_eq, hQ_eq, fun n ↦ ?_⟩
  have h1 := hPQ.2.2 n n
  rw [ite_eq_left rfl, hP_eq n, hQ_eq n, hQDet.2.2 n n, ite_eq_left rfl] at h1
  exact h1.symm

/-- Uniqueness of monic `θ`-biorthogonal polynomial families under `HasIntegrableMoments W`: any
monic sequences `{P_n}` and `{Q_n}` with normalization factors `{H_n}` satisfying
`IsThetaBiorthogonal W θ P Q H` coincide with the bordered quasi-determinants `quasiDetPolyP`,
`quasiDetPolyQ`, and `quasiDetNormH` at `α = 0`. -/
theorem eq_quasiDet_of_isThetaBiorthogonal [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ)
    {P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal W θ P Q H)
    (hPmon : ∀ n, (P n).Monic) (hQmon : ∀ n, (Q n).Monic) :
    (∀ n, P n = quasiDetPolyP (matrixMoment W) θ 0 n) ∧
      (∀ n, Q n = quasiDetPolyQ (matrixMoment W) θ 0 n) ∧
      (∀ n, H n = quasiDetNormH (matrixMoment W) θ 0 n) := by
  have hW0 : HasIntegrableMoments (adjacentWeight W 0) := by rwa [adjacentWeight_zero]
  exact eq_adjacent_quasiDet_of_isThetaBiorthogonal hW0 θ
    (by simpa only [adjacentWeight_zero] using hPQ) hPmon hQmon

end ExistenceAndUniqueness

/-! ### Block-banded recurrence relations -/

section RecurrenceRelations

variable {p : ℕ}

/-- Banded recurrence coefficient `κ_{n,j}^(α) = ⟨P_n^(α), x Q_j^(α)⟩_θ^(α) (H_j^(α))⁻¹` for the
`{P_n^(α)}` polynomial family. -/
noncomputable def recurrenceKappa (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ)
    (α : ℤ) (n j : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  adjacentThetaBilinearForm W θ α (P α n) (X * Q α j) * Ring.inverse (H α j)

/-- Definitional expansion of `recurrenceKappa`. -/
theorem recurrenceKappa_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ)
    (α : ℤ) (n j : ℕ) :
    recurrenceKappa W θ P Q H α n j =
      adjacentThetaBilinearForm W θ α (P α n) (X * Q α j) * Ring.inverse (H α j) := rfl

/-- Banded recurrence coefficient `ℓ_{n,j}^(α)` for the `{Q_n^(α)}` polynomial family, defined by
`(ℓ_{n,j}^(α))ᵀ = (H_j^(α))⁻¹ ⟨P_j^(α), x Q_n^(α)⟩_θ^(α)`. -/
noncomputable def recurrenceEll (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ)
    (α : ℤ) (n j : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (Ring.inverse (H α j) * adjacentThetaBilinearForm W θ α (P α j) (X * Q α n))ᵀ

/-- Definitional expansion of `recurrenceEll`. -/
theorem recurrenceEll_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ)
    (α : ℤ) (n j : ℕ) :
    recurrenceEll W θ P Q H α n j =
      (Ring.inverse (H α j) * adjacentThetaBilinearForm W θ α (P α j) (X * Q α n))ᵀ := rfl

/-- Transpose identity `(ℓ_{n,j}^(α))ᵀ = (H_j^(α))⁻¹ ⟨P_j^(α), x Q_n^(α)⟩_θ^(α)`. -/
@[simp, grind =]
theorem transpose_recurrenceEll (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ)
    (α : ℤ) (n j : ℕ) :
    (recurrenceEll W θ P Q H α n j)ᵀ =
      Ring.inverse (H α j) * adjacentThetaBilinearForm W θ α (P α j) (X * Q α n) :=
  transpose_transpose _

/-- Block-banded `(θ + 2)`-term recurrence relation for `{P_n^(α)}`: for `1 ≤ θ` and every `n : ℕ`,
`x^θ P_n^(α)(x) = P_{n+θ}^(α)(x) + ∑_{j = n - 1}^{n + θ - 1} κ_{n,j}^(α) P_j^(α)(x)`. -/
theorem recurrence_P [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) {θ : ℕ} (hθ : 1 ≤ θ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ n, (P α n).Monic) (hQmon : ∀ n, (Q α n).Monic) (n : ℕ) :
    X ^ θ * P α n =
      P α (n + θ) +
        ∑ j ∈ Finset.Icc (n - 1) (n + θ - 1), C (recurrenceKappa W θ P Q H α n j) * P α j := by
  have hPdeg : ∀ k, (P α k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).1
  have hQdeg : ∀ k, (Q α k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).2
  have hMono := (isThetaBiorthogonal_iff_monomial hW θ hPmon hPdeg hQmon hQdeg (H α)).mp hPQ
  let D := X ^ θ * P α n - P α (n + θ)
  have hDdeg : D.natDegree ≤ n + θ - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    by_cases hkn : k = n + θ
    · subst hkn
      have h1 : (X ^ θ * P α n).coeff (n + θ) = 1 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
        have := (hPmon n).leadingCoeff; rwa [Polynomial.leadingCoeff, hPdeg n] at this
      have h2 : (P α (n + θ)).coeff (n + θ) = 1 := by
        have := (hPmon (n + θ)).leadingCoeff; rwa [Polynomial.leadingCoeff, hPdeg (n + θ)] at this
      simp [D, h1, h2]
    · have hgt : n + θ < k := by omega
      have h1 : (X ^ θ * P α n).coeff k = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg n]; omega)
        · rfl
      have h2 : (P α (n + θ)).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg (n + θ)]; omega)
      simp [D, h1, h2]
  obtain ⟨c, hc⟩ := exists_monic_seq_coeff hPmon hPdeg (n + θ - 1) D hDdeg
  have hc_eq : ∀ k < n + θ, c k = recurrenceKappa W θ P Q H α n k := by
    intro k hk
    have hpair := congrArg (fun f ↦ adjacentThetaBilinearForm W θ α f (Q α k)) hc
    rw [adjBilin_sub_left hW, adjacentThetaBilinearForm_def,
      adjacentThetaBilinearForm_def, hPQ.2.2 (n + θ) k, ite_eq_right (by omega), sub_zero,
      thetaBilinearForm_quasi_symm, ← adjacentThetaBilinearForm_def,
      adjBilin_sum_left _ hW] at hpair
    have hsum : ∑ j ∈ Finset.range (n + θ - 1 + 1),
        adjacentThetaBilinearForm W θ α (C (c j) * P α j) (Q α k) = c k * H α k := by
      rw [Finset.sum_eq_single k]
      · rw [adjBilin_C_mul_left hW, adjacentThetaBilinearForm_def,
          hPQ.2.2 k k, ite_eq_left rfl]
      · intro j _ hjk
        rw [adjBilin_C_mul_left hW, adjacentThetaBilinearForm_def,
          hPQ.2.2 j k, ite_eq_right hjk, mul_zero]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at hpair
    calc
      c k = c k * (H α k * Ring.inverse (H α k)) := by
            rw [Ring.mul_inverse_cancel _ (hPQ.2.1 k), mul_one]
      _ = (c k * H α k) * Ring.inverse (H α k) := by rw [Matrix.mul_assoc]
      _ = recurrenceKappa W θ P Q H α n k := by rw [← hpair, recurrenceKappa_def]
  have hc_zero : ∀ k < n - 1, recurrenceKappa W θ P Q H α n k = 0 := by
    intro k hk
    rw [recurrenceKappa_def]
    suffices h0 : adjacentThetaBilinearForm W θ α (P α n) (X * Q α k) = 0 by simp [h0]
    have hdegXQ : (X * Q α k).natDegree ≤ k + 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp [hQdeg k]; omega)
    rw [Polynomial.as_sum_range' (X * Q α k) (n := k + 2) (by omega), adjBilin_sum_right _ hW]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← C_mul_X_pow_eq_monomial, adjBilin_C_mul_right hW, adjacentThetaBilinearForm_def,
      hMono.2.1 n i (by omega), zero_mul]
  have hD_eq : D = ∑ j ∈ Finset.Icc (n - 1) (n + θ - 1),
      C (recurrenceKappa W θ P Q H α n j) * P α j := by
    rw [hc]
    have hsub : Finset.Icc (n - 1) (n + θ - 1) ⊆ Finset.range (n + θ - 1 + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [hc_eq j (by omega)]
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hjlt : j < n - 1 := by omega
      rw [hc_eq j (by omega), hc_zero j hjlt, map_zero, zero_mul]
  exact (eq_add_of_sub_eq hD_eq).trans (add_comm _ _)

/-- Block-banded `(θ + 2)`-term recurrence relation for `{Q_n^(α)}`: for all `n, θ : ℕ`,
`x Q_n^(α)(x) = Q_{n+1}^(α)(x) + ∑_{j = n - θ}^n ℓ_{n,j}^(α) Q_j^(α)(x)` where
`(ℓ_{n,j}^(α))ᵀ = (H_j^(α))⁻¹ ⟨P_j^(α), x Q_n^(α)⟩_θ^(α)`. -/
theorem recurrence_Q [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ n, (P α n).Monic) (hQmon : ∀ n, (Q α n).Monic) (n : ℕ) :
    X * Q α n =
      Q α (n + 1) +
        ∑ j ∈ Finset.Icc (n - θ) n, C (recurrenceEll W θ P Q H α n j) * Q α j := by
  have hPdeg : ∀ k, (P α k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).1
  have hQdeg : ∀ k, (Q α k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some (hPQ.1 k).2
  have hMono := (isThetaBiorthogonal_iff_monomial hW θ hPmon hPdeg hQmon hQdeg (H α)).mp hPQ
  let D := X * Q α n - Q α (n + 1)
  have hDdeg : D.natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    by_cases hkn : k = n + 1
    · subst hkn
      have h1 : (X * Q α n).coeff (n + 1) = 1 := by
        rw [Polynomial.coeff_X_mul]
        have := (hQmon n).leadingCoeff; rwa [Polynomial.leadingCoeff, hQdeg n] at this
      have h2 : (Q α (n + 1)).coeff (n + 1) = 1 := by
        have := (hQmon (n + 1)).leadingCoeff; rwa [Polynomial.leadingCoeff, hQdeg (n + 1)] at this
      simp [D, h1, h2]
    · have hgt : n + 1 < k := by omega
      have h1 : (X * Q α n).coeff k = 0 := by
        cases k with
        | zero => omega
        | succ k' =>
            rw [Polynomial.coeff_X_mul]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg n]; omega)
      have h2 : (Q α (n + 1)).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdeg (n + 1)]; omega)
      simp [D, h1, h2]
  obtain ⟨d, hd⟩ := exists_monic_seq_coeff hQmon hQdeg n D hDdeg
  have hd_eq : ∀ k ≤ n, d k = recurrenceEll W θ P Q H α n k := by
    intro k hk
    have hpair := congrArg (fun g ↦ adjacentThetaBilinearForm W θ α (P α k) g) hd
    rw [adjBilin_sub_right hW, adjacentThetaBilinearForm_def,
      adjacentThetaBilinearForm_def, hPQ.2.2 k (n + 1), ite_eq_right (by omega), sub_zero,
      adjBilin_sum_right _ hW] at hpair
    have hsum : ∑ j ∈ Finset.range (n + 1),
        adjacentThetaBilinearForm W θ α (P α k) (C (d j) * Q α j) = H α k * (d k)ᵀ := by
      rw [Finset.sum_eq_single k]
      · rw [adjBilin_C_mul_right hW, adjacentThetaBilinearForm_def,
          hPQ.2.2 k k, ite_eq_left rfl]
      · intro j _ hjk
        rw [adjBilin_C_mul_right hW, adjacentThetaBilinearForm_def,
          hPQ.2.2 k j, ite_eq_right hjk.symm, zero_mul]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at hpair
    have hdt : (d k)ᵀ = Ring.inverse (H α k) *
        adjacentThetaBilinearForm W θ α (P α k) (X * Q α n) := by
      calc
        (d k)ᵀ = (Ring.inverse (H α k) * H α k) * (d k)ᵀ := by
              rw [Ring.inverse_mul_cancel _ (hPQ.2.1 k), one_mul]
        _ = Ring.inverse (H α k) * (H α k * (d k)ᵀ) := by rw [Matrix.mul_assoc]
        _ = Ring.inverse (H α k) * adjacentThetaBilinearForm W θ α (P α k) (X * Q α n) := by
              rw [← hpair, ← adjacentThetaBilinearForm_def]
    simpa [recurrenceEll_def] using congrArg Matrix.transpose hdt
  have hd_zero : ∀ k < n - θ, recurrenceEll W θ P Q H α n k = 0 := by
    intro k hk
    rw [recurrenceEll_def]
    suffices h0 : adjacentThetaBilinearForm W θ α (P α k) (X * Q α n) = 0 by simp [h0]
    rw [adjacentThetaBilinearForm_def, ← thetaBilinearForm_quasi_symm]
    have hdegXP : (X ^ θ * P α k).natDegree ≤ k + θ :=
      le_trans Polynomial.natDegree_mul_le (by simp [hPdeg k]; omega)
    rw [Polynomial.as_sum_range' (X ^ θ * P α k) (n := k + θ + 1) (by omega),
      ← adjacentThetaBilinearForm_def, adjBilin_sum_left _ hW]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← C_mul_X_pow_eq_monomial, adjBilin_C_mul_left hW, adjacentThetaBilinearForm_def,
      hMono.2.2.2 n i (by omega), mul_zero]
  have hD_eq : D = ∑ j ∈ Finset.Icc (n - θ) n,
      C (recurrenceEll W θ P Q H α n j) * Q α j := by
    rw [hd]
    have hsub : Finset.Icc (n - θ) n ⊆ Finset.range (n + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [hd_eq j hj.2]
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hjlt : j < n - θ := by omega
      rw [hd_eq j (by omega), hd_zero j hjlt, map_zero, zero_mul]
  exact (eq_add_of_sub_eq hD_eq).trans (add_comm _ _)

end RecurrenceRelations

end Papers.arxiv_2404_13492
