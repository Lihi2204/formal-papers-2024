module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Note on the
   Spectra of Steiner Distance Hypermatrices", arXiv:2403.02287,
   https://arxiv.org/abs/2403.02287, DOI: https://doi.org/10.37236/12850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02287.Defs
public import PaperLib.LinearAlgebra.Determinant.Wendt

import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 2, Proof 1 for `arXiv:2403.02287`: `K_2` Hyperdeterminant via Sylvester Matrix

Formalizes Section 2 Proof 1 (`main.tex:69-163`) of Cooper and Du's *Note on the Spectra of
Steiner Distance Hypermatrices* (`arXiv:2403.02287`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Entry specialization for `K_2` (`k2Entry`)**: expresses entries of
   `(SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k` (both directly and composed with
   `(Fintype.equivFin (Fin 2)).symm`) as `k2Entry k t`, equal to `1` for `0 < t < k` and `0`
   otherwise.
2. **Upper/lower binomial blocks and circulant reduction (`blockA`, `blockB`)**: identifies the
   `(k - 1) × (k - 1)` blocks of `qiBinarySylvester k (k2Entry k)` and shows
   `blockA r + blockB r + 1` equals `Matrix.rowCirculant fun j ↦ (Nat.choose r j : ℤ)`, whose
   determinant is `Matrix.wendtDet r`.
3. **Unimodular block similarity and `K_2` hyperdeterminant**: triangularizes the block matrix
   via `unimodularU` / `unimodularUinv` to prove
   `(completeGraph (Fin 2)).steinerHyperdet k = ((-1 : ℤ) ^ (k - 1) * Matrix.wendtDet (k - 1))`,
   derives the root-of-unity product formula and Lehmer vanishing criterion
   `(completeGraph (Fin 2)).steinerHyperdet k = 0 ↔ k % 6 = 1`, and records concrete witnesses
   at `k = 2` (`-1 ≠ 0`) and `k = 7` (`= 0`).

## Main declarations

* `Papers.arxiv_2403_02287.k2Entry`,
  `Papers.arxiv_2403_02287.steinerHypermatrix_completeGraph_fin_two_apply_eq_k2Entry`,
  `Papers.arxiv_2403_02287.steinerHypermatrix_completeGraph_fin_two_eq_k2Entry`.
* `Papers.arxiv_2403_02287.blockA`, `Papers.arxiv_2403_02287.blockB`,
  `Papers.arxiv_2403_02287.blockA_add_blockB_add_one`,
  `Papers.arxiv_2403_02287.det_blockA_add_blockB_add_one`,
  `Papers.arxiv_2403_02287.cast_det_blockA_add_blockB_add_one_eq_prod`.
* `Papers.arxiv_2403_02287.qiBinarySylvester_k2Entry_reindex`,
  `Papers.arxiv_2403_02287.unimodularU`, `Papers.arxiv_2403_02287.unimodularUinv`,
  `Papers.arxiv_2403_02287.det_qiBinarySylvester_k2Entry`.
* `Papers.arxiv_2403_02287.steinerHyperdet_completeGraph_fin_two_eq_wendtDet`,
  `Papers.arxiv_2403_02287.steinerHyperdet_completeGraph_fin_two_eq_prod_exp`,
  `Papers.arxiv_2403_02287.steinerHyperdet_completeGraph_fin_two_eq_zero_iff`,
  `Papers.arxiv_2403_02287.steinerHyperdet_completeGraph_fin_two_order_two`,
  `Papers.arxiv_2403_02287.steinerHyperdet_completeGraph_fin_two_order_seven`.

## Source correspondence

* Entry formula for `D_k(K_2)` (`main.tex:69-86`): `k2Entry`,
  `steinerHypermatrix_completeGraph_fin_two_eq_k2Entry`, `qiBinarySylvester_k2Entry_reindex`.
* Matrices `A` and `B` (`main.tex:88-110`): `blockA`, `blockB`, `blockB_apply_lt`.
* Circulant sum and Wendt eigenvalues (`main.tex:113-116`): `blockA_add_blockB_add_one`,
  `det_blockA_add_blockB_add_one`, `cast_det_blockA_add_blockB_add_one_eq_prod`.
* Block structure and unimodular similarity (`main.tex:117-154`): `unimodularU`,
  `unimodularUinv`, `unimodularUinv_mul_k2Blocks_mul_unimodularU`,
  `det_qiBinarySylvester_k2Entry`.
* Hyperdeterminant product and Lehmer vanishing (`main.tex:155-163`):
  `steinerHyperdet_completeGraph_fin_two_eq_wendtDet`,
  `steinerHyperdet_completeGraph_fin_two_eq_prod_exp`,
  `steinerHyperdet_completeGraph_fin_two_eq_zero_iff`,
  `steinerHyperdet_completeGraph_fin_two_order_two`,
  `steinerHyperdet_completeGraph_fin_two_order_seven`.

## Formalization Notes

None for Section 2 Proof 1 (see `README.md#formalization-notes` for `\ref{thm:mainthm}`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2403_02287

/-! ### Entry Specialization for `K_2 = completeGraph (Fin 2)` -/

section K2Entries

/-- Entry sequence `a_t` (`0 ≤ t ≤ k`) for the order-`k` Steiner distance hypermatrix of
`K_2`: `a_0 = a_k = 0` and `a_t = 1` for `0 < t < k`. -/
def k2Entry (k t : ℕ) : ℤ :=
  if 0 < t ∧ t < k then 1 else 0

/-- Definitional unfolding of `k2Entry`. -/
theorem k2Entry_def (k : ℕ) :
    k2Entry k = fun t ↦ if 0 < t ∧ t < k then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `k2Entry`. -/
@[simp]
theorem k2Entry_apply (k t : ℕ) :
    k2Entry k t = if 0 < t ∧ t < k then 1 else 0 := by
  rfl

/-- For any bijection `e : Fin 2 ≃ Fin 2` and `1 ≤ k`, the `(e ∘ m)`-entry of
`(SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k` equals `k2Entry k t`, where `t` is the
number of coordinates of `m` equal to `1`. -/
theorem steinerHypermatrix_completeGraph_fin_two_comp_equiv_eq_k2Entry {R : Type*} [Ring R]
    {k : ℕ} (hk : 1 ≤ k) (e : Fin 2 ≃ Fin 2) (m : Fin k → Fin 2) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) R)
        (e ∘ m) =
      (k2Entry k (Finset.univ.filter fun j ↦ m j = 1).card : R) := by
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ m j = 1
  have hS_le : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k
  have hiff :
      ((∀ j : Fin k, (e ∘ m) j = 0) ∨ (∀ j : Fin k, (e ∘ m) j = 1)) ↔
        ¬ (0 < S.card ∧ S.card < k) := by
    constructor
    · rintro (h0 | h1) ⟨hpos, hlt⟩
      · have hconst : ∀ j : Fin k, m j = e.symm 0 := fun j ↦ by
          simpa using congrArg e.symm (h0 j)
        by_cases hc : e.symm 0 = 1
        · have hS_eq : S = Finset.univ := by
            ext j
            simp [S, hconst j, hc]
          have hcard : S.card = k := by rw [hS_eq, Finset.card_univ, Fintype.card_fin]
          omega
        · have hS_eq : S = ∅ := by
            ext j
            simp [S, hconst j, hc]
          have hcard : S.card = 0 := by rw [hS_eq, Finset.card_empty]
          omega
      · have hconst : ∀ j : Fin k, m j = e.symm 1 := fun j ↦ by
          simpa using congrArg e.symm (h1 j)
        by_cases hc : e.symm 1 = 1
        · have hS_eq : S = Finset.univ := by
            ext j
            simp [S, hconst j, hc]
          have hcard : S.card = k := by rw [hS_eq, Finset.card_univ, Fintype.card_fin]
          omega
        · have hS_eq : S = ∅ := by
            ext j
            simp [S, hconst j, hc]
          have hcard : S.card = 0 := by rw [hS_eq, Finset.card_empty]
          omega
    · intro hnot
      have h0k : S.card = 0 ∨ S.card = k := by omega
      rcases h0k with h0 | hk_eq
      · have hS_empty : S = ∅ := Finset.card_eq_zero.mp h0
        have hm0 : ∀ j : Fin k, m j = 0 := fun j ↦ by
          have hj : j ∉ S := by rw [hS_empty]; exact Finset.notMem_empty j
          have hne1 : m j ≠ 1 := by simpa [S] using hj
          omega
        have he0 : ∀ j : Fin k, (e ∘ m) j = e 0 := fun j ↦ congrArg e (hm0 j)
        have hfin : e 0 = 0 ∨ e 0 = 1 := by omega
        rcases hfin with he | he
        · exact Or.inl fun j ↦ (he0 j).trans he
        · exact Or.inr fun j ↦ (he0 j).trans he
      · have hS_univ : S = Finset.univ :=
          Finset.eq_univ_of_card S (hk_eq.trans (Fintype.card_fin k).symm)
        have hm1 : ∀ j : Fin k, m j = 1 := fun j ↦ by
          have hj : j ∈ S := by rw [hS_univ]; exact Finset.mem_univ j
          simpa [S] using hj
        have he1 : ∀ j : Fin k, (e ∘ m) j = e 1 := fun j ↦ congrArg e (hm1 j)
        have hfin : e 1 = 0 ∨ e 1 = 1 := by omega
        rcases hfin with he | he
        · exact Or.inl fun j ↦ (he1 j).trans he
        · exact Or.inr fun j ↦ (he1 j).trans he
  rw [SimpleGraph.steinerHypermatrix_completeGraph_fin_two hk (e ∘ m), k2Entry_apply]
  change (if (∀ j : Fin k, (e ∘ m) j = 0) ∨ (∀ j : Fin k, (e ∘ m) j = 1) then (0 : R) else 1) = _
  by_cases hcond : 0 < S.card ∧ S.card < k
  · have hn : ¬ ((∀ j : Fin k, (e ∘ m) j = 0) ∨ (∀ j : Fin k, (e ∘ m) j = 1)) := fun hp ↦
      hiff.mp hp hcond
    rw [ite_eq_right_iff.mpr fun hp ↦ (hn hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    norm_num
  · have hp : (∀ j : Fin k, (e ∘ m) j = 0) ∨ (∀ j : Fin k, (e ∘ m) j = 1) := hiff.mpr hcond
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hp).elim, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
    norm_num

/-- Direct entry formula for `(SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k` in terms
of `k2Entry k` and the count of coordinates equal to `1`. -/
theorem steinerHypermatrix_completeGraph_fin_two_apply_eq_k2Entry {R : Type*} [Ring R]
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → Fin 2) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) R) m =
      (k2Entry k (Finset.univ.filter fun j ↦ m j = 1).card : R) := by
  simpa using steinerHypermatrix_completeGraph_fin_two_comp_equiv_eq_k2Entry (R := R) hk
    (Equiv.refl (Fin 2)) m

/-- Reindexed entry formula connecting `SimpleGraph.steinerHyperdet_def` on
`SimpleGraph.completeGraph (Fin 2)` with `k2Entry k` without assuming `Fintype.equivFin (Fin 2)`
is the identity. -/
theorem steinerHypermatrix_completeGraph_fin_two_eq_k2Entry {k : ℕ} (hk : 1 ≤ k)
    (m : Fin k → Fin 2) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ)
        ((Fintype.equivFin (Fin 2)).symm ∘ m) =
      (k2Entry k (Finset.univ.filter fun j ↦ m j = 1).card : ℝ) :=
  steinerHypermatrix_completeGraph_fin_two_comp_equiv_eq_k2Entry (R := ℝ) hk
    (Fintype.equivFin (Fin 2)).symm m

end K2Entries

/-! ### Block Matrices `A`, `B`, and Wendt Circulant Reduction (`main.tex:88-116`) -/

section BlockCirculant

/-- Upper-triangular `r × r` binomial block `A` from `main.tex:90-98` (with `r = k - 1`):
`A i j = Nat.choose r (j - i)` for `i < j` and `0` otherwise. -/
def blockA (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun (i j : Fin r) ↦
    if (i : ℕ) < (j : ℕ) then (Nat.choose r ((j : ℕ) - (i : ℕ)) : ℤ) else 0

/-- Definitional unfolding of `blockA`. -/
theorem blockA_def (r : ℕ) :
    blockA r = Matrix.of fun (i j : Fin r) ↦
      if (i : ℕ) < (j : ℕ) then (Nat.choose r ((j : ℕ) - (i : ℕ)) : ℤ) else 0 := by
  rfl

/-- Entrywise evaluation of `blockA`. -/
@[simp]
theorem blockA_apply (r : ℕ) (i j : Fin r) :
    blockA r i j =
      if (i : ℕ) < (j : ℕ) then (Nat.choose r ((j : ℕ) - (i : ℕ)) : ℤ) else 0 := by
  rfl

/-- Lower-triangular `r × r` binomial block `B` from `main.tex:101-109` (with `r = k - 1`):
`B i j = Nat.choose r (r + j - i)` for `j < i` and `0` otherwise. -/
def blockB (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun (i j : Fin r) ↦
    if (j : ℕ) < (i : ℕ) then (Nat.choose r (r + (j : ℕ) - (i : ℕ)) : ℤ) else 0

/-- Definitional unfolding of `blockB`. -/
theorem blockB_def (r : ℕ) :
    blockB r = Matrix.of fun (i j : Fin r) ↦
      if (j : ℕ) < (i : ℕ) then (Nat.choose r (r + (j : ℕ) - (i : ℕ)) : ℤ) else 0 := by
  rfl

/-- Entrywise evaluation of `blockB`. -/
@[simp]
theorem blockB_apply (r : ℕ) (i j : Fin r) :
    blockB r i j =
      if (j : ℕ) < (i : ℕ) then (Nat.choose r (r + (j : ℕ) - (i : ℕ)) : ℤ) else 0 := by
  rfl

/-- For `j < i`, `blockB r i j` equals `Nat.choose r (i - j)` by symmetry of binomial
coefficients (`main.tex:101-109`). -/
theorem blockB_apply_lt {r : ℕ} {i j : Fin r} (h : (j : ℕ) < (i : ℕ)) :
    blockB r i j = (Nat.choose r ((i : ℕ) - (j : ℕ)) : ℤ) := by
  rw [blockB_apply, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  have hi : (i : ℕ) < r := i.isLt
  have hle : (i : ℕ) - (j : ℕ) ≤ r := by omega
  have hsub : r - ((i : ℕ) - (j : ℕ)) = r + (j : ℕ) - (i : ℕ) := by omega
  rw [← hsub, Nat.choose_symm hle]

/-- `blockA r + blockB r + 1` is the `r × r` row-circulant matrix generated by
`j ↦ Nat.choose r j` (`main.tex:113`). -/
theorem blockA_add_blockB_add_one (r : ℕ) :
    blockA r + blockB r + 1 =
      Matrix.rowCirculant fun j : Fin r ↦ (Nat.choose r (j : ℕ) : ℤ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.one_apply, blockA_apply, blockB_apply,
    Matrix.rowCirculant_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    have hnot : ¬ (j : ℕ) < (i : ℕ) := by omega
    have hsub : ((j - i : Fin r) : ℕ) = (j : ℕ) - (i : ℕ) :=
      Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (le_of_lt hij))
    simp [hij, hnot, hne, hsub]
  · have heq : i = j := Fin.ext hij
    subst heq
    have hsub : ((i - i : Fin r) : ℕ) = 0 := by
      rw [Fin.coe_sub_iff_le.mpr le_rfl, Nat.sub_self]
    simp [hsub]
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    have hnot : ¬ (i : ℕ) < (j : ℕ) := by omega
    have hlt_fin : j < i := Fin.lt_def.mpr hij
    have hsub : ((j - i : Fin r) : ℕ) = r + (j : ℕ) - (i : ℕ) := by
      have h := Fin.coe_sub_iff_lt.mpr hlt_fin
      omega
    simp [hnot, hij, hne, hsub]

/-- The determinant of `blockA r + blockB r + 1` equals Wendt's determinant `Matrix.wendtDet r`
(`main.tex:113-116`, `160-163`). -/
theorem det_blockA_add_blockB_add_one (r : ℕ) :
    (blockA r + blockB r + 1).det = Matrix.wendtDet r := by
  rw [blockA_add_blockB_add_one, Matrix.wendtDet_def]

/-- Complex spectral product formula for `(blockA (k - 1) + blockB (k - 1) + 1).det` at
`(k - 1)`-th roots of unity (`main.tex:113-116`). -/
theorem cast_det_blockA_add_blockB_add_one_eq_prod {k : ℕ} (hk : 2 ≤ k) :
    (((blockA (k - 1) + blockB (k - 1) + 1).det : ℤ) : ℂ) =
      ∏ j : Fin (k - 1),
        ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
          (k - 1) - 1) := by
  rw [det_blockA_add_blockB_add_one, Matrix.wendtDet_eq_prod_exp (by omega)]

end BlockCirculant

/-! ### Block Decomposition and Unimodular Similarity (`main.tex:117-154`) -/

section UnimodularSimilarity

/-- Reindexing Qi's `2(k - 1) × 2(k - 1)` Sylvester matrix at `k2Entry k` along
`finSumFinEquiv.symm` yields the `2 × 2` block matrix
`Matrix.fromBlocks (blockA (k - 1)) (blockB (k - 1) + 1) (blockA (k - 1) + 1) (blockB (k - 1))`
(`main.tex:117-125`). -/
theorem qiBinarySylvester_k2Entry_reindex {k : ℕ} (hk : 2 ≤ k) :
    (qiBinarySylvester k (k2Entry k)).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks (blockA (k - 1)) (blockB (k - 1) + 1)
        (blockA (k - 1) + 1) (blockB (k - 1)) := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases a with i₁ | i₁ <;> rcases b with j₁ | j₁ <;>
    have hi := i₁.isLt <;> have hj := j₁.isLt
  · simp only [Equiv.symm_symm, finSumFinEquiv_apply_left, qiBinarySylvester_apply_castAdd,
      Matrix.fromBlocks_apply₁₁, blockA_apply, Fin.val_castAdd, k2Entry_apply, Set.mem_Icc]
    split_ifs <;> omega
  · simp only [Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      qiBinarySylvester_apply_castAdd, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
      blockB_apply, Matrix.one_apply, Fin.val_natAdd, k2Entry_apply, Set.mem_Icc, Fin.ext_iff]
    rcases lt_trichotomy (j₁ : ℕ) (i₁ : ℕ) with hji | hji | hji
    · split_ifs <;> omega
    · split_ifs <;> first
        | omega
        | (simp only [mul_one, zero_add]
           rw [show (k - 1) + (j₁ : ℕ) - (i₁ : ℕ) = k - 1 by omega,
             Nat.choose_self, Nat.cast_one])
    · split_ifs <;> omega
  · simp only [Equiv.symm_symm, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      qiBinarySylvester_apply_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
      blockA_apply, Matrix.one_apply, Fin.val_castAdd, k2Entry_apply, Set.mem_Icc, Fin.ext_iff]
    rcases lt_trichotomy (i₁ : ℕ) (j₁ : ℕ) with hij | hij | hij
    · split_ifs <;> omega
    · split_ifs <;> first
        | omega
        | (simp only [mul_one, zero_add]
           rw [show (j₁ : ℕ) - (i₁ : ℕ) = 0 by omega, Nat.choose_zero_right, Nat.cast_one])
    · split_ifs <;> omega
  · simp only [Equiv.symm_symm, finSumFinEquiv_apply_right, qiBinarySylvester_apply_natAdd,
      Matrix.fromBlocks_apply₂₂, blockB_apply, Fin.val_natAdd, k2Entry_apply, Set.mem_Icc]
    split_ifs <;> omega

/-- Lower-unitriangular `2r × 2r` block similarity matrix `U = [I_r, 0; I_r, I_r]` from
`main.tex:141-145`. -/
def unimodularU (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ :=
  Matrix.fromBlocks 1 0 1 1

/-- Definitional unfolding of `unimodularU`. -/
theorem unimodularU_def (r : ℕ) :
    unimodularU r = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 1 1 := by
  rfl

/-- Inverse `2r × 2r` block similarity matrix `U⁻¹ = [I_r, 0; -I_r, I_r]` from
`main.tex:129-133`. -/
def unimodularUinv (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ :=
  Matrix.fromBlocks 1 0 (-1) 1

/-- Definitional unfolding of `unimodularUinv`. -/
theorem unimodularUinv_def (r : ℕ) :
    unimodularUinv r = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 (-1) 1 := by
  rfl

/-- Left-inverse identity `unimodularUinv r * unimodularU r = 1`. -/
theorem unimodularUinv_mul_unimodularU (r : ℕ) :
    unimodularUinv r * unimodularU r = 1 := by
  rw [unimodularUinv_def, unimodularU_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Right-inverse identity `unimodularU r * unimodularUinv r = 1`. -/
theorem unimodularU_mul_unimodularUinv (r : ℕ) :
    unimodularU r * unimodularUinv r = 1 := by
  rw [unimodularU_def, unimodularUinv_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Determinant of `unimodularU r` equals `1`. -/
theorem det_unimodularU (r : ℕ) : (unimodularU r).det = 1 := by
  rw [unimodularU_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Determinant of `unimodularUinv r` equals `1`. -/
theorem det_unimodularUinv (r : ℕ) : (unimodularUinv r).det = 1 := by
  rw [unimodularUinv_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Block upper-triangularization from `main.tex:127-154`:
`U⁻¹ * [[A, B + I], [A + I, B]] * U = [[A + B + I, B + I], [0, -I]]`. -/
theorem unimodularUinv_mul_k2Blocks_mul_unimodularU (r : ℕ) :
    unimodularUinv r *
        Matrix.fromBlocks (blockA r) (blockB r + 1) (blockA r + 1) (blockB r) *
        unimodularU r =
      Matrix.fromBlocks (blockA r + blockB r + 1) (blockB r + 1) 0 (-1) := by
  rw [unimodularUinv_def, unimodularU_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp only [one_mul, zero_mul, add_zero, mul_one]; abel
  · simp only [one_mul, zero_mul, add_zero, mul_zero, zero_add, mul_one]
  · simp only [one_mul, neg_mul, mul_one]; abel
  · simp only [one_mul, neg_mul, mul_zero, zero_add, mul_one]; abel

/-- Sylvester determinant of `K_2` (`main.tex:155-162`): for `2 ≤ k`,
`(qiBinarySylvester k (k2Entry k)).det = (-1 : ℤ) ^ (k - 1) * Matrix.wendtDet (k - 1)`. -/
theorem det_qiBinarySylvester_k2Entry {k : ℕ} (hk : 2 ≤ k) :
    (qiBinarySylvester k (k2Entry k)).det = (-1 : ℤ) ^ (k - 1) * Matrix.wendtDet (k - 1) := by
  let M : Matrix (Fin (k - 1) ⊕ Fin (k - 1)) (Fin (k - 1) ⊕ Fin (k - 1)) ℤ :=
    Matrix.fromBlocks (blockA (k - 1)) (blockB (k - 1) + 1)
      (blockA (k - 1) + 1) (blockB (k - 1))
  have hreidx : (qiBinarySylvester k (k2Entry k)).det = M.det := by
    have hdet :
        (qiBinarySylvester k (k2Entry k)).det =
          ((qiBinarySylvester k (k2Entry k)).reindex
            finSumFinEquiv.symm finSumFinEquiv.symm).det :=
      (Matrix.det_reindex_self finSumFinEquiv.symm (qiBinarySylvester k (k2Entry k))).symm
    rw [hdet, qiBinarySylvester_k2Entry_reindex hk]
  have hsim :
      (unimodularUinv (k - 1) * M * unimodularU (k - 1)).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_unimodularUinv, det_unimodularU, one_mul, mul_one]
  rw [hreidx, ← hsim]
  dsimp only [M]
  rw [unimodularUinv_mul_k2Blocks_mul_unimodularU, Matrix.det_fromBlocks_zero₂₁,
    det_blockA_add_blockB_add_one, Matrix.det_neg, Matrix.det_one, Fintype.card_fin,
    mul_one, mul_comm]

end UnimodularSimilarity

/-! ### Main Theorems of Section 2, Proof 1 (`main.tex:155-163`) -/

section MainResults

/-- **Main formula of Proof 1** (`main.tex:155-163`): for `2 ≤ k`, the Steiner hyperdeterminant
of `K_2 = SimpleGraph.completeGraph (Fin 2)` equals `(-1) ^ (k - 1) * Matrix.wendtDet (k - 1)`.
-/
theorem steinerHyperdet_completeGraph_fin_two_eq_wendtDet {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet k =
      ((-1 : ℤ) ^ (k - 1) * Matrix.wendtDet (k - 1) : ℝ) := by
  rw [SimpleGraph.steinerHyperdet_def]
  have hgen :
      ∀ (n : ℕ) (_hn : n = 2) (e : Fin 2 ≃ Fin n),
        (Hypermatrix.hyperdet fun m : Fin k → Fin n ↦
            ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ)
              (e.symm ∘ m)) =
          ((-1 : ℤ) ^ (k - 1) * Matrix.wendtDet (k - 1) : ℝ) := by
    rintro _ rfl e
    let Aℤ : Hypermatrix k (Fin 2) ℤ :=
      fun m ↦ k2Entry k (Finset.univ.filter fun j ↦ m j = 1).card
    have hfun :
        (fun m : Fin k → Fin 2 ↦
            ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ)
              (e.symm ∘ m)) =
          fun m : Fin k → Fin 2 ↦ (Int.castRingHom ℝ) (Aℤ m) := by
      funext m
      simpa [Aℤ] using
        steinerHypermatrix_completeGraph_fin_two_comp_equiv_eq_k2Entry (R := ℝ)
          (by omega : 1 ≤ k) e.symm m
    rw [hfun, ← Hypermatrix.map_hyperdet (Int.castRingHom ℝ) Aℤ,
      hyperdet_eq_det_qiBinarySylvester hk (k2Entry k) Aℤ (fun _ ↦ rfl),
      det_qiBinarySylvester_k2Entry hk]
    simp
  exact hgen (Fintype.card (Fin 2)) (Fintype.card_fin 2) (Fintype.equivFin (Fin 2))

/-- Root-of-unity product formula for the Steiner hyperdeterminant of `K_2`
(`main.tex:157`). -/
theorem steinerHyperdet_completeGraph_fin_two_eq_prod_exp {k : ℕ} (hk : 2 ≤ k) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHyperdet k : ℂ) =
      (-1 : ℂ) ^ (k - 1) *
        ∏ j : Fin (k - 1),
          ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
            (k - 1) - 1) := by
  rw [steinerHyperdet_completeGraph_fin_two_eq_wendtDet hk]
  push_cast
  rw [Matrix.wendtDet_eq_prod_exp (by omega)]

/-- **Vanishing criterion for `K_2`** (`main.tex:163`, via Lehmer's theorem): for `2 ≤ k`,
`(SimpleGraph.completeGraph (Fin 2)).steinerHyperdet k = 0 ↔ k % 6 = 1`. -/
theorem steinerHyperdet_completeGraph_fin_two_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet k = 0 ↔ k % 6 = 1 := by
  rw [steinerHyperdet_completeGraph_fin_two_eq_wendtDet hk, mul_eq_zero,
    or_iff_right (pow_ne_zero (k - 1) (by norm_num)), Int.cast_eq_zero,
    Matrix.wendtDet_eq_zero_iff_six_dvd (by omega), Nat.dvd_iff_mod_eq_zero]
  omega

/-- Non-vanishing witness at order `k = 2`: `(completeGraph (Fin 2)).steinerHyperdet 2 = -1 ≠ 0`.
-/
theorem steinerHyperdet_completeGraph_fin_two_order_two :
    (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 2 = -1 ∧
      (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 2 ≠ 0 := by
  have hval : (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 2 = -1 := by
    rw [steinerHyperdet_completeGraph_fin_two_eq_wendtDet (by decide : 2 ≤ 2),
      show (2 - 1 : ℕ) = 1 from rfl, Matrix.wendtDet_one]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Vanishing witness at order `k = 7`: `(completeGraph (Fin 2)).steinerHyperdet 7 = 0`. -/
theorem steinerHyperdet_completeGraph_fin_two_order_seven :
    (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 7 = 0 :=
  (steinerHyperdet_completeGraph_fin_two_eq_zero_iff (by decide : 2 ≤ 7)).mpr (by decide)

end MainResults

end Papers.arxiv_2403_02287
