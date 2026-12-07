module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v1, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2406_00963.Defs

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Multigrading of Matrix Coordinate Polynomials and Monomial-to-Permutation Bijection

Multigraded `ℤ`-submodules `𝒜_{M, O}` of `ℤ[x_{1,1}, …, x_{n,n}]` indexed by pairs `(M, O)` of
`r`-element multisets of `Fin n`, explicit reconstruction of a permutation `w(C) ∈ S_r` from any
exponent matrix `C` with marginals `(M, O)`, the monomial `ℤ`-basis and `ℤ`-rank of each
`𝒜_{M, O}`, the internal direct-sum decomposition `ℤ[x] = ⨁_{r, M, O} 𝒜_{M, O}`, and worked
`n = 3, r = 4` examples for `arXiv:2406.00963` (`arXiv:2406.00963v1`).

## Main declarations

* Multigraded components: `multigradedComponent`, `multigradedComponent_def`,
  `permMonomial_eq_one_left`, `permMonomial_mem_multigradedComponent`,
  `permanent_indeterminateMatrix_submatrix_mem_multigradedComponent`
* Exponent-matrix to permutation reconstruction: `HasMarginals.row_sum`, `HasMarginals.col_sum`,
  `sum_Iio_le_val`, `sub_sum_Iio_lt_multisetMultiplicity`, `colSeqOfExpMatrix`,
  `colSeqOfExpMatrix_mono_on_rowBlock`, `card_filter_row_colSeqOfExpMatrix`,
  `card_filter_colSeqOfExpMatrix`, `prod_X_colSeqOfExpMatrix`, `permOfExpMatrix`,
  `O_permOfExpMatrix_apply`, `expMatrixOfPerm_permOfExpMatrix`,
  `permMonomial_permOfExpMatrix`, `permOfExpMatrix_strictMono_on_rowBlock`,
  `permOfExpMatrix_symm_strictMono_on_colBlock`
* Monomial `ℤ`-basis and internal multigrading: `ExpMatrixWithMarginals`,
  `expMonomial_mem_multigradedComponent_iff`, `multigradedComponent_eq_span_expMonomial`,
  `basisMultigradedComponent`, `finrank_multigradedComponent`, `MultigradedIndex`,
  `multigradedIndexOfMatrix`, `isInternal_multigradedComponent`
* Degree-`4`, `3 × 3` examples: `exampleRow1123`, `exampleCol1222`, `examplePerm4312`,
  `permMonomial_exampleRow1123_exampleCol1222_4312`,
  `finrank_multigradedComponent_exampleRow1123_exampleCol1222`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v1`):
  - `\label{eq:multisetex}`, `\label{eq:gensubmatrixex}` -> `exampleRow1123`, `exampleCol1222`,
    `examplePerm4312`, `permMonomial_exampleRow1123_exampleCol1222_4312`
  - `\label{eq:multigrading}`, `\label{eq:permmon}` -> `multigradedComponent`, `MultigradedIndex`,
    `isInternal_multigradedComponent`
  - `\label{eq:multimon}`, `\label{eq:CtoMO}` -> `ExpMatrixWithMarginals`,
    `expMonomial_mem_multigradedComponent_iff`, `multigradedComponent_eq_span_expMonomial`,
    `basisMultigradedComponent`, `finrank_multigradedComponent`
  - `\label{a:mattoperm}` -> `colSeqOfExpMatrix`, `permOfExpMatrix`,
    `O_permOfExpMatrix_apply`, `expMatrixOfPerm_permOfExpMatrix`,
    `permMonomial_permOfExpMatrix`, `permOfExpMatrix_strictMono_on_rowBlock`,
    `permOfExpMatrix_symm_strictMono_on_colBlock`
  - `\label{eq:3x3matrices}`, `\label{eq:3moremonomials}` ->
    `finrank_multigradedComponent_exampleRow1123_exampleCol1222`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators DirectSum

/-! ### 1. Multigraded components `𝒜_{M, O}` -/

/-- Reindexing a permutation monomial `(x_{M, O})^{v, w}` by `v⁻¹` rewrites it with left
permutation `1` and right permutation `w * v⁻¹`. -/
theorem permMonomial_eq_one_left (R : Type*) [CommSemiring R] {n r : ℕ}
    (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    permMonomial R M O v w = permMonomial R M O 1 (w * v⁻¹) := by
  rw [permMonomial_def, permMonomial_def, ← Equiv.prod_comp v⁻¹]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [Equiv.Perm.mul_apply]

/-- The `(M, O)`-multigraded `ℤ`-submodule `𝒜_{M, O}` of `ℤ[x]`, spanned over `ℤ` by all
generalized-submatrix permutation monomials `(x_{M, O})^{1, w}` for `w ∈ S_r`. -/
noncomputable def multigradedComponent {n r : ℕ} (M O : Fin r →o Fin n) :
    Submodule ℤ (MvPolynomial (Fin n × Fin n) ℤ) :=
  Submodule.span ℤ (Set.range fun w : Equiv.Perm (Fin r) ↦ permMonomial ℤ M O 1 w)

theorem multigradedComponent_def {n r : ℕ} (M O : Fin r →o Fin n) :
    multigradedComponent M O =
      Submodule.span ℤ (Set.range fun w : Equiv.Perm (Fin r) ↦ permMonomial ℤ M O 1 w) := by rfl

/-- Every permutation monomial `(x_{M, O})^{v, w}` lies in `multigradedComponent M O`. -/
@[simp] theorem permMonomial_mem_multigradedComponent {n r : ℕ} (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) :
    permMonomial ℤ M O v w ∈ multigradedComponent M O := by
  rw [permMonomial_eq_one_left]; exact Submodule.subset_span ⟨w * v⁻¹, rfl⟩

/-- The generalized submatrix permanent `per(x_{M, O})` over `ℤ` belongs to
`multigradedComponent M O`. -/
theorem permanent_indeterminateMatrix_submatrix_mem_multigradedComponent {n r : ℕ}
    (M O : Fin r →o Fin n) :
    ((indeterminateMatrix ℤ n).submatrix M O).permanent ∈ multigradedComponent M O := by
  rw [permanent_indeterminateMatrix_submatrix]
  exact Submodule.sum_mem _ fun σ _ ↦ permMonomial_mem_multigradedComponent M O σ 1

/-! ### 2. Reconstructing a permutation `w(C)` from an exponent matrix `C` -/

/-- Row-sum marginal identity extracted from `HasMarginals M O C`. -/
theorem HasMarginals.row_sum {n r : ℕ} {M O : Fin r →o Fin n} {C : Matrix (Fin n) (Fin n) ℕ}
    (hC : HasMarginals M O C) (i : Fin n) : ∑ j : Fin n, C i j = multisetMultiplicity M i :=
  ((hasMarginals_iff M O C).mp hC).1 i

/-- Column-sum marginal identity extracted from `HasMarginals M O C`. -/
theorem HasMarginals.col_sum {n r : ℕ} {M O : Fin r →o Fin n} {C : Matrix (Fin n) (Fin n) ℕ}
    (hC : HasMarginals M O C) (j : Fin n) : ∑ i : Fin n, C i j = multisetMultiplicity O j :=
  ((hasMarginals_iff M O C).mp hC).2 j

private lemma sum_Iic_eq_sum_Iio_add {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    ∑ i' ∈ Finset.Iic i, f i' = (∑ i' ∈ Finset.Iio i, f i') + f i := by
  have hins : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact ⟨fun h ↦ h.eq_or_lt, fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) le_of_lt⟩
  rw [hins, Finset.sum_insert (by simp), add_comm]

private lemma card_filter_lt_eq_sum_Iio {n r : ℕ} (M : Fin r →o Fin n) (i : Fin n) :
    (Finset.univ.filter fun k : Fin r ↦ M k < i).card =
      ∑ i' ∈ Finset.Iio i, multisetMultiplicity M i' := by
  have hunion : (Finset.univ.filter fun k : Fin r ↦ M k < i) =
      (Finset.Iio i).biUnion fun i' ↦ Finset.univ.filter fun k : Fin r ↦ M k = i' := by
    ext k; simp
  rw [hunion, Finset.card_biUnion (fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2))]
  exact Finset.sum_congr rfl fun i' _ ↦ (multisetMultiplicity_def M i').symm

private lemma M_lt_iff_lt_sum_Iio {n r : ℕ} (M : Fin r →o Fin n) (k : Fin r) (i : Fin n) :
    M k < i ↔ k.val < ∑ i' ∈ Finset.Iio i, multisetMultiplicity M i' := by
  rw [← card_filter_lt_eq_sum_Iio]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hcard := Finset.card_le_card (s := Finset.Iic k)
      (t := Finset.univ.filter fun k' : Fin r ↦ M k' < i) fun k' hk' ↦ by
        simp only [Finset.mem_Iic] at hk'; simp [(M.monotone hk').trans_lt hlt]
    rw [Fin.card_Iic] at hcard; omega
  · by_contra hnot; have hge : i ≤ M k := le_of_not_gt hnot
    have hcard := Finset.card_le_card
      (s := Finset.univ.filter fun k' : Fin r ↦ M k' < i) (t := Finset.Iio k) fun k' hk' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        rw [Finset.mem_Iio]; by_contra hkge
        exact not_lt_of_ge (hge.trans (M.monotone (le_of_not_gt hkge))) hk'
    rw [Fin.card_Iio] at hcard; omega

private lemma M_eq_iff_val_bounds {n r : ℕ} (M : Fin r →o Fin n) (k : Fin r) (i : Fin n) :
    M k = i ↔
      (∑ i' ∈ Finset.Iio i, multisetMultiplicity M i') ≤ k.val ∧
        k.val < (∑ i' ∈ Finset.Iio i, multisetMultiplicity M i') + multisetMultiplicity M i := by
  rw [le_antisymm_iff, M_le_iff_lt_sum_Iic, sum_Iic_eq_sum_Iio_add, ← not_lt,
    M_lt_iff_lt_sum_Iio, not_lt, and_comm]

/-- For an ordered multiset `M : Fin r →o Fin n`, the cumulative multiplicity strictly before
`M p` is at most `p.val`. -/
theorem sum_Iio_le_val {n r : ℕ} (M : Fin r →o Fin n) (p : Fin r) :
    (∑ i' ∈ Finset.Iio (M p), multisetMultiplicity M i') ≤ p.val :=
  ((M_eq_iff_val_bounds M p (M p)).mp rfl).1

/-- Within the block of positions where `M` takes value `M p`, the relative index
`p.val - ∑ i' ∈ Finset.Iio (M p), multisetMultiplicity M i'` is strictly less than
`multisetMultiplicity M (M p)`. -/
theorem sub_sum_Iio_lt_multisetMultiplicity {n r : ℕ} (M : Fin r →o Fin n) (p : Fin r) :
    p.val - ∑ i' ∈ Finset.Iio (M p), multisetMultiplicity M i' <
      multisetMultiplicity M (M p) := by
  have h := (M_eq_iff_val_bounds M p (M p)).mp rfl; omega

section Algorithm

variable {n r : ℕ} (M O : Fin r →o Fin n) (C : Matrix (Fin n) (Fin n) ℕ)
  (hC : HasMarginals M O C)

/-- Column index sequence `u : Fin r → Fin n` associated to an exponent matrix `C` with marginals
`(M, O)`, listing `C i j` copies of `j` in nondecreasing order within each row block `M p = i`. -/
def colSeqOfExpMatrix (p : Fin r) : Fin n :=
  multisetOfCounts (C (M p)) (hC.row_sum (M p))
    ⟨p.val - ∑ i' ∈ Finset.Iio (M p), multisetMultiplicity M i',
      sub_sum_Iio_lt_multisetMultiplicity M p⟩

theorem colSeqOfExpMatrix_def (p : Fin r) :
    colSeqOfExpMatrix M O C hC p =
      multisetOfCounts (C (M p)) (hC.row_sum (M p))
        ⟨p.val - ∑ i' ∈ Finset.Iio (M p), multisetMultiplicity M i',
          sub_sum_Iio_lt_multisetMultiplicity M p⟩ := by rfl

private lemma colSeqOfExpMatrix_le_iff (p : Fin r) (j : Fin n) :
    colSeqOfExpMatrix M O C hC p ≤ j ↔
      p.val - ∑ i' ∈ Finset.Iio (M p), multisetMultiplicity M i' <
        ∑ j' ∈ Finset.Iic j, C (M p) j' :=
  multisetOfCounts_le_iff (C (M p)) (hC.row_sum (M p)) _ j

/-- Within each constant-row block `M p₁ = M p₂`, `colSeqOfExpMatrix M O C hC` is monotone. -/
theorem colSeqOfExpMatrix_mono_on_rowBlock {p₁ p₂ : Fin r} (hp : p₁ ≤ p₂) (hM : M p₁ = M p₂) :
    colSeqOfExpMatrix M O C hC p₁ ≤ colSeqOfExpMatrix M O C hC p₂ := by
  have hle : colSeqOfExpMatrix M O C hC p₂ ≤ colSeqOfExpMatrix M O C hC p₂ := le_rfl
  rw [colSeqOfExpMatrix_le_iff] at hle ⊢
  rw [← hM] at hle; have hpv : p₁.val ≤ p₂.val := hp; omega

/-- The number of positions `p` in row block `i` where `colSeqOfExpMatrix M O C hC p = j` equals
the matrix entry `C i j`. -/
theorem card_filter_row_colSeqOfExpMatrix (i j : Fin n) :
    (Finset.univ.filter fun p : Fin r ↦ M p = i ∧ colSeqOfExpMatrix M O C hC p = j).card =
      C i j := by
  let off : ℕ := ∑ i' ∈ Finset.Iio i, multisetMultiplicity M i'
  have hoff : off + multisetMultiplicity M i ≤ r := by
    rw [← sum_Iic_eq_sum_Iio_add]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
      (sum_multisetMultiplicity M)
  let emb : Fin (multisetMultiplicity M i) ↪ Fin r :=
    ⟨fun k ↦ ⟨off + k.val, by omega⟩, fun _ _ hk ↦ by ext; simpa [Fin.ext_iff] using hk⟩
  have hemb_val (k : Fin (multisetMultiplicity M i)) : (emb k).val = off + k.val := rfl
  have hemb_M (k : Fin (multisetMultiplicity M i)) : M (emb k) = i :=
    (M_eq_iff_val_bounds M (emb k) i).mpr ⟨by rw [hemb_val]; omega, by rw [hemb_val]; omega⟩
  have hemb_col (k : Fin (multisetMultiplicity M i)) :
      colSeqOfExpMatrix M O C hC (emb k) = multisetOfCounts (C i) (hC.row_sum i) k := by
    refine le_antisymm ?_ ?_
    · rw [colSeqOfExpMatrix_le_iff, hemb_M k, hemb_val]
      have hk := (multisetOfCounts_le_iff (C i) (hC.row_sum i) k _).mp le_rfl
      omega
    · rw [multisetOfCounts_le_iff]
      have hk := (colSeqOfExpMatrix_le_iff M O C hC (emb k) _).mp le_rfl
      rw [hemb_M k, hemb_val] at hk; omega
  have hmap :
      (Finset.univ.filter fun k : Fin (multisetMultiplicity M i) ↦
        multisetOfCounts (C i) (hC.row_sum i) k = j).map emb =
        Finset.univ.filter fun p : Fin r ↦ M p = i ∧ colSeqOfExpMatrix M O C hC p = j := by
    ext p; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hkj, hkp⟩ ↦ hkp ▸ ⟨hemb_M k, (hemb_col k).trans hkj⟩, fun ⟨hpM, hpj⟩ ↦ ?_⟩
    have hbounds := (M_eq_iff_val_bounds M p i).mp hpM
    let k : Fin (multisetMultiplicity M i) := ⟨p.val - off, by omega⟩
    have hkp : emb k = p := by ext; rw [hemb_val]; dsimp only [k]; omega
    exact ⟨k, (hemb_col k).symm.trans (hkp.symm ▸ hpj), hkp⟩
  rw [← hmap, Finset.card_map, ← multisetMultiplicity_def, multisetMultiplicity_multisetOfCounts]

/-- The sequence `colSeqOfExpMatrix M O C hC` is a rearrangement of `O`: each value `j : Fin n`
occurs `multisetMultiplicity O j` times. -/
theorem card_filter_colSeqOfExpMatrix (j : Fin n) :
    (Finset.univ.filter fun p : Fin r ↦ colSeqOfExpMatrix M O C hC p = j).card =
      multisetMultiplicity O j := by
  have hunion : (Finset.univ.filter fun p : Fin r ↦ colSeqOfExpMatrix M O C hC p = j) =
      Finset.univ.biUnion fun i : Fin n ↦
        Finset.univ.filter fun p : Fin r ↦ M p = i ∧ colSeqOfExpMatrix M O C hC p = j := by
    ext p; simp
  rw [hunion, Finset.card_biUnion (fun i₁ _ i₂ _ hi ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hi (h1.1.symm.trans h2.1))]
  simp [card_filter_row_colSeqOfExpMatrix, hC.col_sum j]

/-- Multiplying `X (M p, colSeqOfExpMatrix M O C hC p)` over `p : Fin r` recovers
`expMonomial ℤ C`. -/
theorem prod_X_colSeqOfExpMatrix :
    (∏ p : Fin r, MvPolynomial.X (M p, colSeqOfExpMatrix M O C hC p) :
      MvPolynomial (Fin n × Fin n) ℤ) = expMonomial ℤ C := by
  rw [expMonomial_eq_prod, ← Fintype.prod_prod_type
    (fun q : Fin n × Fin n ↦ (MvPolynomial.X q : MvPolynomial (Fin n × Fin n) ℤ) ^ C q.1 q.2),
    ← Finset.prod_fiberwise_of_maps_to
      (g := fun p : Fin r ↦ (M p, colSeqOfExpMatrix M O C hC p))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hconst : ∀ p ∈ Finset.univ.filter
      (fun p : Fin r ↦ (M p, colSeqOfExpMatrix M O C hC p) = q),
      (MvPolynomial.X (M p, colSeqOfExpMatrix M O C hC p) : MvPolynomial (Fin n × Fin n) ℤ) =
        MvPolynomial.X q := fun p hp ↦ by simp only [Finset.mem_filter] at hp; rw [hp.2]
  have hfilter : (Finset.univ.filter fun p : Fin r ↦ (M p, colSeqOfExpMatrix M O C hC p) = q) =
      Finset.univ.filter fun p : Fin r ↦ M p = q.1 ∧ colSeqOfExpMatrix M O C hC p = q.2 := by
    ext p; simp [Prod.ext_iff]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfilter, card_filter_row_colSeqOfExpMatrix]

private lemma card_lt_col_lt_multiplicity (p : Fin r) :
    (Finset.univ.filter fun p' : Fin r ↦
      p' < p ∧ colSeqOfExpMatrix M O C hC p' = colSeqOfExpMatrix M O C hC p).card <
        multisetMultiplicity O (colSeqOfExpMatrix M O C hC p) := by
  rw [← card_filter_colSeqOfExpMatrix M O C hC (colSeqOfExpMatrix M O C hC p)]
  refine Finset.card_lt_card ⟨fun p' hp' ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢; exact hp'.2
  · simpa using hsub (show p ∈ _ by simp)

private lemma permOfExpMatrix_val_lt (p : Fin r) :
    (∑ j' ∈ Finset.Iio (colSeqOfExpMatrix M O C hC p), multisetMultiplicity O j') +
      (Finset.univ.filter fun p' : Fin r ↦
        p' < p ∧ colSeqOfExpMatrix M O C hC p' = colSeqOfExpMatrix M O C hC p).card < r := by
  have hlt := card_lt_col_lt_multiplicity M O C hC p
  have hsum : (∑ j' ∈ Finset.Iio (colSeqOfExpMatrix M O C hC p), multisetMultiplicity O j') +
      multisetMultiplicity O (colSeqOfExpMatrix M O C hC p) ≤ r := by
    rw [← sum_Iic_eq_sum_Iio_add]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
      (sum_multisetMultiplicity O)
  omega

private def permOfExpMatrixToFun (p : Fin r) : Fin r :=
  ⟨(∑ j' ∈ Finset.Iio (colSeqOfExpMatrix M O C hC p), multisetMultiplicity O j') +
    (Finset.univ.filter fun p' : Fin r ↦
      p' < p ∧ colSeqOfExpMatrix M O C hC p' = colSeqOfExpMatrix M O C hC p).card,
    permOfExpMatrix_val_lt M O C hC p⟩

private lemma O_permOfExpMatrixToFun (p : Fin r) :
    O (permOfExpMatrixToFun M O C hC p) = colSeqOfExpMatrix M O C hC p :=
  (M_eq_iff_val_bounds O _ _).mpr
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (card_lt_col_lt_multiplicity M O C hC p) _⟩

private lemma card_lt_col_strictMono {p₁ p₂ : Fin r} {j : Fin n} (hp : p₁ < p₂)
    (hj : colSeqOfExpMatrix M O C hC p₁ = j) :
    (Finset.univ.filter fun p' : Fin r ↦ p' < p₁ ∧ colSeqOfExpMatrix M O C hC p' = j).card <
      (Finset.univ.filter fun p' : Fin r ↦ p' < p₂ ∧ colSeqOfExpMatrix M O C hC p' = j).card := by
  refine Finset.card_lt_card ⟨fun p' hp' ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
    exact ⟨hp'.1.trans hp, hp'.2⟩
  · simpa using hsub (show p₁ ∈ _ by simp [hp, hj])

private lemma permOfExpMatrixToFun_injective :
    Function.Injective (permOfExpMatrixToFun M O C hC) := by
  intro p₁ p₂ h
  have hu : colSeqOfExpMatrix M O C hC p₁ = colSeqOfExpMatrix M O C hC p₂ := by
    rw [← O_permOfExpMatrixToFun M O C hC p₁, h, O_permOfExpMatrixToFun]
  have hval := congrArg Fin.val h
  dsimp only [permOfExpMatrixToFun] at hval; rw [hu] at hval
  have hcard := Nat.add_left_cancel hval
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd hcard (card_lt_col_strictMono M O C hC hlt hu).ne
  · rfl
  · exact absurd hcard.symm (card_lt_col_strictMono M O C hC hgt rfl).ne

private lemma card_filter_lt_orderEmbOfFin {m : ℕ} (s : Finset (Fin r)) (hs : s.card = m)
    (k : Fin m) : (s.filter fun x : Fin r ↦ x < s.orderEmbOfFin hs k).card = k.val := by
  have hmap : (Finset.Iio k).map (s.orderEmbOfFin hs).toEmbedding =
      s.filter fun x : Fin r ↦ x < s.orderEmbOfFin hs k := by
    ext x; simp only [Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding,
      Finset.mem_filter]
    refine ⟨fun ⟨k', hk', hkx⟩ ↦ hkx ▸ ⟨Finset.orderEmbOfFin_mem s hs k',
      (s.orderEmbOfFin hs).strictMono hk'⟩, fun ⟨hxs, hxlt⟩ ↦ ?_⟩
    obtain ⟨k', rfl⟩ : x ∈ Set.range (s.orderEmbOfFin hs) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    exact ⟨k', (s.orderEmbOfFin hs).lt_iff_lt.mp hxlt, rfl⟩
  rw [← hmap, Finset.card_map, Fin.card_Iio]

private def permOfExpMatrixInvFun (q : Fin r) : Fin r :=
  (Finset.univ.filter fun p : Fin r ↦ colSeqOfExpMatrix M O C hC p = O q).orderEmbOfFin
    (card_filter_colSeqOfExpMatrix M O C hC (O q))
    ⟨q.val - ∑ j' ∈ Finset.Iio (O q), multisetMultiplicity O j',
      sub_sum_Iio_lt_multisetMultiplicity O q⟩

private lemma permOfExpMatrix_right_inv (q : Fin r) :
    permOfExpMatrixToFun M O C hC (permOfExpMatrixInvFun M O C hC q) = q := by
  let s := Finset.univ.filter fun p : Fin r ↦ colSeqOfExpMatrix M O C hC p = O q
  let k : Fin (multisetMultiplicity O (O q)) :=
    ⟨q.val - ∑ j' ∈ Finset.Iio (O q), multisetMultiplicity O j',
      sub_sum_Iio_lt_multisetMultiplicity O q⟩
  have hinv : permOfExpMatrixInvFun M O C hC q =
      s.orderEmbOfFin (card_filter_colSeqOfExpMatrix M O C hC (O q)) k := rfl
  have hmem : permOfExpMatrixInvFun M O C hC q ∈ s := by
    rw [hinv]; exact Finset.orderEmbOfFin_mem s _ k
  have hu : colSeqOfExpMatrix M O C hC (permOfExpMatrixInvFun M O C hC q) = O q :=
    (Finset.mem_filter.mp hmem).2
  ext; dsimp only [permOfExpMatrixToFun]; rw [hu]
  have hfilt : (Finset.univ.filter fun p' : Fin r ↦
      p' < permOfExpMatrixInvFun M O C hC q ∧ colSeqOfExpMatrix M O C hC p' = O q) =
      s.filter fun p' : Fin r ↦
        p' < s.orderEmbOfFin (card_filter_colSeqOfExpMatrix M O C hC (O q)) k := by
    ext p'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, hinv, and_comm]
  rw [hfilt, card_filter_lt_orderEmbOfFin]
  dsimp only [k]; have := sum_Iio_le_val O q; omega

private lemma permOfExpMatrix_left_inv (p : Fin r) :
    permOfExpMatrixInvFun M O C hC (permOfExpMatrixToFun M O C hC p) = p :=
  permOfExpMatrixToFun_injective M O C hC
    (permOfExpMatrix_right_inv M O C hC (permOfExpMatrixToFun M O C hC p))

/-- Canonical permutation `w(C) ∈ S_r` associated to an exponent matrix `C` with marginals
`(M, O)`, satisfying `O ∘ w(C) = colSeqOfExpMatrix M O C hC` and preserving relative order
within equal-value fibers. -/
def permOfExpMatrix : Equiv.Perm (Fin r) where
  toFun := permOfExpMatrixToFun M O C hC
  invFun := permOfExpMatrixInvFun M O C hC
  left_inv := permOfExpMatrix_left_inv M O C hC
  right_inv := permOfExpMatrix_right_inv M O C hC

/-- Explicit value formula for `(permOfExpMatrix M O C hC p).val`. -/
theorem permOfExpMatrix_apply_val (p : Fin r) :
    (permOfExpMatrix M O C hC p).val =
      (∑ j' ∈ Finset.Iio (colSeqOfExpMatrix M O C hC p), multisetMultiplicity O j') +
        (Finset.univ.filter fun p' : Fin r ↦
          p' < p ∧ colSeqOfExpMatrix M O C hC p' = colSeqOfExpMatrix M O C hC p).card := by rfl

/-- Explicit inverse formula for `(permOfExpMatrix M O C hC).symm q` via `orderEmbOfFin` on the
`O q`-fiber of `colSeqOfExpMatrix M O C hC`. -/
theorem permOfExpMatrix_symm_apply (q : Fin r) :
    (permOfExpMatrix M O C hC).symm q =
      (Finset.univ.filter fun p : Fin r ↦ colSeqOfExpMatrix M O C hC p = O q).orderEmbOfFin
        (card_filter_colSeqOfExpMatrix M O C hC (O q))
        ⟨q.val - ∑ j' ∈ Finset.Iio (O q), multisetMultiplicity O j',
          sub_sum_Iio_lt_multisetMultiplicity O q⟩ := by rfl

@[simp, grind =] theorem O_permOfExpMatrix_apply (p : Fin r) :
    O (permOfExpMatrix M O C hC p) = colSeqOfExpMatrix M O C hC p :=
  O_permOfExpMatrixToFun M O C hC p

@[simp, grind =] theorem expMatrixOfPerm_permOfExpMatrix :
    expMatrixOfPerm M O 1 (permOfExpMatrix M O C hC) = C := by
  ext i j; rw [expMatrixOfPerm_apply]
  simp only [Equiv.Perm.one_apply, O_permOfExpMatrix_apply]
  exact card_filter_row_colSeqOfExpMatrix M O C hC i j

/-- Within each constant-row block `M p₁ = M p₂`, `permOfExpMatrix M O C hC` is strictly
increasing. -/
theorem permOfExpMatrix_strictMono_on_rowBlock {p₁ p₂ : Fin r} (hp : p₁ < p₂)
    (hM : M p₁ = M p₂) :
    permOfExpMatrix M O C hC p₁ < permOfExpMatrix M O C hC p₂ := by
  rcases (colSeqOfExpMatrix_mono_on_rowBlock M O C hC hp.le hM).lt_or_eq with hult | hueq
  · by_contra hnot
    have hO : colSeqOfExpMatrix M O C hC p₂ ≤ colSeqOfExpMatrix M O C hC p₁ := by
      rw [← O_permOfExpMatrix_apply M O C hC p₂, ← O_permOfExpMatrix_apply M O C hC p₁]
      exact O.monotone (le_of_not_gt hnot)
    exact not_lt_of_ge hO hult
  · rw [Fin.lt_def, permOfExpMatrix_apply_val, permOfExpMatrix_apply_val, hueq]
    exact Nat.add_lt_add_left (card_lt_col_strictMono M O C hC hp hueq) _

/-- Within each constant-column block `O q₁ = O q₂`, `(permOfExpMatrix M O C hC).symm` is
strictly increasing. -/
theorem permOfExpMatrix_symm_strictMono_on_colBlock {q₁ q₂ : Fin r} (hq : q₁ < q₂)
    (hO : O q₁ = O q₂) :
    (permOfExpMatrix M O C hC).symm q₁ < (permOfExpMatrix M O C hC).symm q₂ := by
  let p₁ := (permOfExpMatrix M O C hC).symm q₁
  let p₂ := (permOfExpMatrix M O C hC).symm q₂
  have hw₁ : permOfExpMatrix M O C hC p₁ = q₁ := Equiv.apply_symm_apply _ q₁
  have hw₂ : permOfExpMatrix M O C hC p₂ = q₂ := Equiv.apply_symm_apply _ q₂
  have hu : colSeqOfExpMatrix M O C hC p₁ = colSeqOfExpMatrix M O C hC p₂ := by
    rw [← O_permOfExpMatrix_apply M O C hC p₁, ← O_permOfExpMatrix_apply M O C hC p₂, hw₁, hw₂, hO]
  by_contra hnot; have hp : p₂ ≤ p₁ := le_of_not_gt hnot
  have hcard : (Finset.univ.filter fun p' : Fin r ↦
      p' < p₂ ∧ colSeqOfExpMatrix M O C hC p' = colSeqOfExpMatrix M O C hC p₁).card ≤
      (Finset.univ.filter fun p' : Fin r ↦
        p' < p₁ ∧ colSeqOfExpMatrix M O C hC p' = colSeqOfExpMatrix M O C hC p₁).card :=
    Finset.card_le_card fun p' hp' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      exact ⟨hp'.1.trans_le hp, hp'.2⟩
  have hqle : q₂.val ≤ q₁.val := by
    rw [← hw₁, ← hw₂, permOfExpMatrix_apply_val, permOfExpMatrix_apply_val, ← hu]
    exact Nat.add_le_add_left hcard _
  exact not_lt_of_ge hqle hq

end Algorithm

@[simp, grind =] theorem permMonomial_permOfExpMatrix (R : Type*) [CommSemiring R] {n r : ℕ}
    (M O : Fin r →o Fin n) (C : Matrix (Fin n) (Fin n) ℕ) (hC : HasMarginals M O C) :
    permMonomial R M O 1 (permOfExpMatrix M O C hC) = expMonomial R C := by
  rw [permMonomial_eq_expMonomial, expMatrixOfPerm_permOfExpMatrix]

/-! ### 3. Monomial `ℤ`-basis of `𝒜_{M, O}` and internal multigrading of `ℤ[x]` -/

/-- The subtype of `n × n` natural-number exponent matrices with row and column marginals
`(M, O)`. -/
@[expose] def ExpMatrixWithMarginals {n r : ℕ} (M O : Fin r →o Fin n) : Type :=
  {C : Matrix (Fin n) (Fin n) ℕ // HasMarginals M O C}

theorem expMatrixWithMarginals_def {n r : ℕ} (M O : Fin r →o Fin n) :
    ExpMatrixWithMarginals M O = {C : Matrix (Fin n) (Fin n) ℕ // HasMarginals M O C} := by rfl

/-- Decidable equality on `ExpMatrixWithMarginals M O`. -/
instance instDecidableEqExpMatrixWithMarginals {n r : ℕ} (M O : Fin r →o Fin n) :
    DecidableEq (ExpMatrixWithMarginals M O) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

private lemma entry_le_of_hasMarginals {n r : ℕ} {M O : Fin r →o Fin n}
    {C : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (i j : Fin n) : C i j ≤ r := by
  have hj : C i j ≤ ∑ j' : Fin n, C i j' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hi : ∑ j' : Fin n, C i j' ≤ ∑ i' : Fin n, ∑ j' : Fin n, C i' j' :=
    Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j' : Fin n, C i' j')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hj.trans (hi.trans (sum_entries_of_hasMarginals hC).le)

/-- Finite enumeration of `ExpMatrixWithMarginals M O` via entrywise bound `C i j ≤ r`. -/
instance instFintypeExpMatrixWithMarginals {n r : ℕ} (M O : Fin r →o Fin n) :
    Fintype (ExpMatrixWithMarginals M O) :=
  show Fintype {C : Matrix (Fin n) (Fin n) ℕ // HasMarginals M O C} from
    let emb : Matrix (Fin n) (Fin n) (Fin (r + 1)) ↪ Matrix (Fin n) (Fin n) ℕ :=
      ⟨fun B ↦ Matrix.of fun i j ↦ (B i j).val, fun _ _ h ↦ by
        ext i j; exact congrFun (congrFun h i) j⟩
    let _ : DecidablePred (HasMarginals M O) :=
      fun C ↦ decidable_of_iff _ (hasMarginals_iff M O C).symm
    { elems := (Finset.univ.map emb).subtype (HasMarginals M O)
      complete := fun C ↦ by
        rw [Finset.mem_subtype, Finset.mem_map]
        exact ⟨Matrix.of fun i j ↦ ⟨C.1 i j, Nat.lt_succ_of_le (entry_le_of_hasMarginals C.2 i j)⟩,
          Finset.mem_univ _, by ext i j; rfl⟩ }

private noncomputable def matrixFinsuppEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℕ ≃ ((Fin n × Fin n) →₀ ℕ) where
  toFun C := Finsupp.equivFunOnFinite.symm fun p : Fin n × Fin n ↦ C p.1 p.2
  invFun s := Matrix.of fun i j ↦ s (i, j)
  left_inv C := by ext i j; simp
  right_inv s := by ext p; simp

private noncomputable def basisExpMonomials (n : ℕ) :
    Module.Basis (Matrix (Fin n) (Fin n) ℕ) ℤ (MvPolynomial (Fin n × Fin n) ℤ) :=
  (MvPolynomial.basisMonomials (Fin n × Fin n) ℤ).reindex (matrixFinsuppEquiv n).symm

private lemma basisExpMonomials_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    basisExpMonomials n C = expMonomial ℤ C := by
  simp [basisExpMonomials, matrixFinsuppEquiv, expMonomial_def]

private lemma coe_basisExpMonomials (n : ℕ) :
    ⇑(basisExpMonomials n) = expMonomial ℤ (n := n) :=
  funext basisExpMonomials_apply

/-- Each `(M, O)`-multigraded component `𝒜_{M, O}` equals the `ℤ`-span of `expMonomial ℤ C` over
all exponent matrices `C` with marginals `(M, O)`. -/
theorem multigradedComponent_eq_span_expMonomial {n r : ℕ} (M O : Fin r →o Fin n) :
    multigradedComponent M O =
      Submodule.span ℤ (Set.range fun C : ExpMatrixWithMarginals M O ↦ expMonomial ℤ C.1) := by
  rw [multigradedComponent_def]; congr 1; ext p; simp only [Set.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rw [← hw, permMonomial_eq_expMonomial]
    exact ⟨⟨expMatrixOfPerm M O 1 w, hasMarginals_expMatrixOfPerm M O 1 w⟩, rfl⟩
  · exact ⟨permOfExpMatrix M O C.1 C.2, (permMonomial_permOfExpMatrix ℤ M O C.1 C.2).trans hC⟩

private lemma multigradedComponent_eq_span_image {n r : ℕ} (M O : Fin r →o Fin n) :
    multigradedComponent M O =
      Submodule.span ℤ (basisExpMonomials n '' {C : Matrix (Fin n) (Fin n) ℕ |
        HasMarginals M O C}) := by
  rw [multigradedComponent_eq_span_expMonomial]; congr 1; ext p
  simp [coe_basisExpMonomials, ExpMatrixWithMarginals]

/-- A monomial `expMonomial ℤ C` lies in `multigradedComponent M O` iff `C` has marginals
`(M, O)`. -/
@[simp, grind =] theorem expMonomial_mem_multigradedComponent_iff {n r : ℕ}
    (M O : Fin r →o Fin n) {C : Matrix (Fin n) (Fin n) ℕ} :
    expMonomial ℤ C ∈ multigradedComponent M O ↔ HasMarginals M O C := by
  rw [multigradedComponent_eq_span_image, ← basisExpMonomials_apply,
    (basisExpMonomials n).self_mem_span_image]
  rfl

/-- Canonical `ℤ`-basis of `multigradedComponent M O` indexed by `ExpMatrixWithMarginals M O`. -/
noncomputable def basisMultigradedComponent {n r : ℕ} (M O : Fin r →o Fin n) :
    Module.Basis (ExpMatrixWithMarginals M O) ℤ (multigradedComponent M O) :=
  (Module.Basis.span
    (((basisExpMonomials n).linearIndependent.comp
      (fun C : ExpMatrixWithMarginals M O ↦ C.1) Subtype.val_injective))).map
    (LinearEquiv.ofEq _ _
      (by rw [coe_basisExpMonomials]; exact (multigradedComponent_eq_span_expMonomial M O).symm))

@[simp, grind =] theorem coe_basisMultigradedComponent_apply {n r : ℕ} (M O : Fin r →o Fin n)
    (C : ExpMatrixWithMarginals M O) :
    (basisMultigradedComponent M O C : MvPolynomial (Fin n × Fin n) ℤ) = expMonomial ℤ C.1 := by
  rw [basisMultigradedComponent, Module.Basis.map_apply]
  exact (Module.Basis.coe_span_apply _ C).trans (basisExpMonomials_apply C.1)

/-- The `ℤ`-rank (`Module.finrank`) of `multigradedComponent M O` equals the number of natural
exponent matrices with marginals `(M, O)`. -/
theorem finrank_multigradedComponent {n r : ℕ} (M O : Fin r →o Fin n) :
    Module.finrank ℤ (multigradedComponent M O) = Fintype.card (ExpMatrixWithMarginals M O) :=
  Module.finrank_eq_card_basis (basisMultigradedComponent M O)

/-- Multigrading index `(r, M, O)` consisting of a degree `r : ℕ` and a pair of `r`-element
multisets `M, O : Fin r →o Fin n`. -/
@[expose] def MultigradedIndex (n : ℕ) : Type :=
  Σ r : ℕ, (Fin r →o Fin n) × (Fin r →o Fin n)

theorem multigradedIndex_def (n : ℕ) :
    MultigradedIndex n = Σ r : ℕ, (Fin r →o Fin n) × (Fin r →o Fin n) := by rfl

/-- Decidable equality on `MultigradedIndex n`. -/
instance instDecidableEqMultigradedIndex (n : ℕ) : DecidableEq (MultigradedIndex n) :=
  let decOrderHom (r : ℕ) : DecidableEq (Fin r →o Fin n) :=
    fun f g ↦ decidable_of_iff (⇑f = ⇑g) DFunLike.coe_fn_eq
  let _ (r : ℕ) : DecidableEq ((Fin r →o Fin n) × (Fin r →o Fin n)) :=
    have := decOrderHom r; inferInstance
  inferInstanceAs (DecidableEq (Σ r : ℕ, (Fin r →o Fin n) × (Fin r →o Fin n)))

/-- The unique multigrading index `(r, M, O)` determined by the entry sum, row sums, and column
sums of an exponent matrix `C : Matrix (Fin n) (Fin n) ℕ`. -/
def multigradedIndexOfMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) : MultigradedIndex n :=
  ⟨∑ i : Fin n, ∑ j : Fin n, C i j,
    (multisetOfCounts (fun i ↦ ∑ j : Fin n, C i j) rfl,
      multisetOfCounts (fun j ↦ ∑ i : Fin n, C i j) Finset.sum_comm)⟩

theorem multigradedIndexOfMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    multigradedIndexOfMatrix C =
      ⟨∑ i : Fin n, ∑ j : Fin n, C i j,
        (multisetOfCounts (fun i ↦ ∑ j : Fin n, C i j) rfl,
          multisetOfCounts (fun j ↦ ∑ i : Fin n, C i j) Finset.sum_comm)⟩ := by rfl

/-- Every exponent matrix `C` has marginals given by `multigradedIndexOfMatrix C`. -/
theorem hasMarginals_multigradedIndexOfMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    HasMarginals (multigradedIndexOfMatrix C).2.1 (multigradedIndexOfMatrix C).2.2 C := by
  rw [hasMarginals_iff]
  dsimp only [multigradedIndexOfMatrix]
  exact ⟨fun i ↦ (multisetMultiplicity_multisetOfCounts (fun i' ↦ ∑ j : Fin n, C i' j) rfl i).symm,
    fun j ↦ (multisetMultiplicity_multisetOfCounts
      (fun j' ↦ ∑ i : Fin n, C i j') Finset.sum_comm j).symm⟩

/-- `C` has marginals `idx.2` iff `multigradedIndexOfMatrix C = idx`. -/
theorem hasMarginals_iff_multigradedIndexOfMatrix_eq {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) (idx : MultigradedIndex n) :
    HasMarginals idx.2.1 idx.2.2 C ↔ multigradedIndexOfMatrix C = idx := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hasMarginals_multigradedIndexOfMatrix C⟩
  rcases idx with ⟨r, M, O⟩
  have hC' := hasMarginals_multigradedIndexOfMatrix C
  dsimp only [multigradedIndexOfMatrix] at hC' h ⊢
  have hr : (∑ i : Fin n, ∑ j : Fin n, C i j) = r := eq_size_of_hasMarginals hC' h
  subst hr
  obtain ⟨rfl, rfl⟩ := eq_of_hasMarginals hC' h
  rfl

/-- `ℤ[x]` decomposes as the internal direct sum of `multigradedComponent M O` over all degrees
`r : ℕ` and `r`-element multisets `M, O : Fin r →o Fin n`. -/
theorem isInternal_multigradedComponent (n : ℕ) :
    DirectSum.IsInternal
      (fun idx : MultigradedIndex n ↦ multigradedComponent idx.2.1 idx.2.2) := by
  let A : MultigradedIndex n → Submodule ℤ (MvPolynomial (Fin n × Fin n) ℤ) :=
    fun idx ↦ multigradedComponent idx.2.1 idx.2.2
  have hA (idx : MultigradedIndex n) : A idx = Submodule.span ℤ
      (basisExpMonomials n '' {C : Matrix (Fin n) (Fin n) ℕ |
        multigradedIndexOfMatrix C = idx}) := by
    dsimp only [A]; rw [multigradedComponent_eq_span_image]
    simp only [hasMarginals_iff_multigradedIndexOfMatrix_eq]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]; intro idx; rw [disjoint_iff_inf_le]; rintro p ⟨hp₁, hp₂⟩
    have hle : (⨆ idx' ≠ idx, A idx') ≤ Submodule.span ℤ
        (basisExpMonomials n '' {C : Matrix (Fin n) (Fin n) ℕ |
          multigradedIndexOfMatrix C ≠ idx}) :=
      iSup₂_le fun idx' hne ↦ (hA idx').trans_le
        (Submodule.span_mono (Set.image_mono fun C hC ↦ by
          simp only [Set.mem_ofPred_eq] at hC ⊢; exact hC ▸ hne))
    have hp₁' : p ∈ A idx := hp₁
    rw [hA idx] at hp₁'
    have hs₁ := (basisExpMonomials n).repr_support_subset_of_mem_span _ hp₁'
    have hs₂ := (basisExpMonomials n).repr_support_subset_of_mem_span _ (hle hp₂)
    rw [Submodule.mem_bot]; refine (basisExpMonomials n).repr.map_eq_zero_iff.mp ?_
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun C hC ↦ hs₂ hC (hs₁ hC)
  · rw [Submodule.eq_top_iff_forall_basis_mem (basisExpMonomials n)]
    intro C; refine Submodule.mem_iSup_of_mem (multigradedIndexOfMatrix C) ?_
    rw [basisExpMonomials_apply]
    exact (expMonomial_mem_multigradedComponent_iff _ _).mpr
      (hasMarginals_multigradedIndexOfMatrix C)

/-! ### 4. Worked `n = 3, r = 4` generalized submatrix and multigrading examples -/

/-- The `4`-element multiset `1123 = 1² 2¹ 3¹` of `{0, 1, 2}` (`!(0, 0, 1, 2)`). -/
def exampleRow1123 : Fin 4 →o Fin 3 where
  toFun := ![0, 0, 1, 2]
  monotone' a b hab := by revert a b hab; decide

theorem exampleRow1123_def : (exampleRow1123 : Fin 4 → Fin 3) = ![0, 0, 1, 2] := by rfl

@[simp, grind =] theorem exampleRow1123_apply (k : Fin 4) :
    exampleRow1123 k = (![0, 0, 1, 2] : Fin 4 → Fin 3) k := by rfl

/-- The `4`-element multiset `1222 = 1¹ 2³ 3⁰` of `{0, 1, 2}` (`!(0, 1, 1, 1)`). -/
def exampleCol1222 : Fin 4 →o Fin 3 where
  toFun := ![0, 1, 1, 1]
  monotone' a b hab := by revert a b hab; decide

theorem exampleCol1222_def : (exampleCol1222 : Fin 4 → Fin 3) = ![0, 1, 1, 1] := by rfl

@[simp, grind =] theorem exampleCol1222_apply (k : Fin 4) :
    exampleCol1222 k = (![0, 1, 1, 1] : Fin 4 → Fin 3) k := by rfl

/-- The permutation `4312 ∈ S_4` in `0`-indexed `Fin 4` notation (`![3, 2, 0, 1]`). -/
def examplePerm4312 : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 0, 1]
  invFun := ![2, 3, 1, 0]
  left_inv k := by revert k; decide
  right_inv k := by revert k; decide

theorem examplePerm4312_def : (examplePerm4312 : Fin 4 → Fin 4) = ![3, 2, 0, 1] := by rfl

@[simp, grind =] theorem examplePerm4312_apply (k : Fin 4) :
    examplePerm4312 k = (![3, 2, 0, 1] : Fin 4 → Fin 4) k := by rfl

/-- Concrete generalized-submatrix monomial identity `(x_{1123, 1222})^{1234, 4312} =
x_{1, 2}² x_{2, 1} x_{3, 2}` in `0`-indexed `Fin 3` coordinates. -/
theorem permMonomial_exampleRow1123_exampleCol1222_4312 (R : Type*) [CommSemiring R] :
    permMonomial R exampleRow1123 exampleCol1222 1 examplePerm4312 =
      MvPolynomial.X ((0 : Fin 3), (1 : Fin 3)) ^ 2 *
        MvPolynomial.X ((1 : Fin 3), (0 : Fin 3)) *
        MvPolynomial.X ((2 : Fin 3), (1 : Fin 3)) := by
  rw [permMonomial_def, Fin.prod_univ_four]
  simp only [Equiv.Perm.one_apply, exampleRow1123_apply, exampleCol1222_apply,
    examplePerm4312_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hasMarginals_example_iff (C : Matrix (Fin 3) (Fin 3) ℕ) :
    HasMarginals exampleRow1123 exampleCol1222 C ↔
      C 0 0 + C 0 1 + C 0 2 = 2 ∧ C 1 0 + C 1 1 + C 1 2 = 1 ∧ C 2 0 + C 2 1 + C 2 2 = 1 ∧
        C 0 0 + C 1 0 + C 2 0 = 1 ∧ C 0 1 + C 1 1 + C 2 1 = 3 ∧ C 0 2 + C 1 2 + C 2 2 = 0 := by
  rw [hasMarginals_iff]
  have hr0 : multisetMultiplicity exampleRow1123 0 = 2 := by rw [multisetMultiplicity_def]; decide
  have hr1 : multisetMultiplicity exampleRow1123 1 = 1 := by rw [multisetMultiplicity_def]; decide
  have hr2 : multisetMultiplicity exampleRow1123 2 = 1 := by rw [multisetMultiplicity_def]; decide
  have hc0 : multisetMultiplicity exampleCol1222 0 = 1 := by rw [multisetMultiplicity_def]; decide
  have hc1 : multisetMultiplicity exampleCol1222 1 = 3 := by rw [multisetMultiplicity_def]; decide
  have hc2 : multisetMultiplicity exampleCol1222 2 = 0 := by rw [multisetMultiplicity_def]; decide
  refine ⟨fun ⟨hr, hc⟩ ↦ ?_, fun ⟨h0, h1, h2, g0, g1, g2⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Fin.sum_univ_three, hr0] using hr 0
    · simpa [Fin.sum_univ_three, hr1] using hr 1
    · simpa [Fin.sum_univ_three, hr2] using hr 2
    · simpa [Fin.sum_univ_three, hc0] using hc 0
    · simpa [Fin.sum_univ_three, hc1] using hc 1
    · simpa [Fin.sum_univ_three, hc2] using hc 2
  · fin_cases i <;> simp [Fin.sum_univ_three, hr0, hr1, hr2, h0, h1, h2]
  · fin_cases j <;> simp [Fin.sum_univ_three, hc0, hc1, hc2, g0, g1, g2]

/-- The `(1123, 1222)`-multigraded component of `ℤ[x_{1,1}, …, x_{3,3}]` has `ℤ`-rank `3`,
spanned by the three exponent matrices with row sums `(2, 1, 1)` and column sums `(1, 3, 0)`. -/
theorem finrank_multigradedComponent_exampleRow1123_exampleCol1222 :
    Module.finrank ℤ (multigradedComponent exampleRow1123 exampleCol1222) = 3 := by
  rw [finrank_multigradedComponent]
  let m₁ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 1, 0]]
  let m₂ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![0, 2, 0], ![1, 0, 0], ![0, 1, 0]]
  let m₃ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![0, 2, 0], ![0, 1, 0], ![1, 0, 0]]
  let c₁ : ExpMatrixWithMarginals exampleRow1123 exampleCol1222 :=
    ⟨m₁, (hasMarginals_example_iff m₁).mpr (by simp [m₁])⟩
  let c₂ : ExpMatrixWithMarginals exampleRow1123 exampleCol1222 :=
    ⟨m₂, (hasMarginals_example_iff m₂).mpr (by simp [m₂])⟩
  let c₃ : ExpMatrixWithMarginals exampleRow1123 exampleCol1222 :=
    ⟨m₃, (hasMarginals_example_iff m₃).mpr (by simp [m₃])⟩
  have huniv : (Finset.univ : Finset (ExpMatrixWithMarginals exampleRow1123 exampleCol1222)) =
      {c₁, c₂, c₃} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨hr0, hr1, hr2, hc0, _, hc2⟩ := (hasMarginals_example_iff C.1).mp C.2
    rcases (show C.1 0 0 = 1 ∨ C.1 1 0 = 1 ∨ C.1 2 0 = 1 by omega) with h0 | h1 | h2
    · left; refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;> simp [c₁, m₁] <;> omega
    · right; left; refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;> simp [c₂, m₂] <;> omega
    · right; right; refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;> simp [c₃, m₃] <;> omega
  have h12 : c₁ ≠ c₂ := fun h ↦ by
    simpa [c₁, c₂, m₁, m₂] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have h13 : c₁ ≠ c₃ := fun h ↦ by
    simpa [c₁, c₃, m₁, m₃] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have h23 : c₂ ≠ c₃ := fun h ↦ by
    simpa [c₂, c₃, m₂, m₃] using congrFun (congrFun (congrArg Subtype.val h) 1) 0
  rw [Fintype.card, huniv, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

end Papers.arxiv_2406_00963
