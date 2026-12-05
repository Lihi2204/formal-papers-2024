module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Papers.arxiv_2406_11032.MomentsAndSeries

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Hankel Minors, Pascal Matrix Factorizations, and Binomial Hankel Determinants

This module formalizes the Hankel determinant equivalence (`Lemma.Hankel.minors.equivalency`),
higher minor vanishing, Pascal matrix factorizations (`Remark:Pascal`), and exact binomial Hankel
determinant evaluations (`T_m` in `Theorem.Hankel.minors.exact`) from
`DyachFonsTyagl_SchwarzMatrices.tex` (`arXiv:2406.11032`).

## Main declarations

* `schwarzHankelMatrix`, `schwarzHankelMatrix_eq_hankelMatrix`, `schwarzHankelDet`,
  `alphaHankelMatrix`, `det_schwarzHankelMatrix_eq_det_alphaHankelMatrix`,
  `det_schwarzHankelMatrix_eq_zero_of_gt`: Hankel determinants $D_m(R)$, equivalence with
  the $\alpha$-Hankel determinant, and vanishing for $m > n$.
* `binomHankelMatrix`, `pascal`, `pascalInv`, `revExchangeMatrix`, `subdiagShiftMatrix`,
  `pascal_mul_pascalInv`, `pascalInv_mul_pascal`, `binomHankelMatrix_mul_pascal`,
  `binomHankelMatrix_mul_pascal_eq_diagonal_mul`,
  `binomHankelMatrix_eq_diagonal_mul_invFactorialHankel_mul_diagonal_mul_pascalInv`,
  `invFactorialHankel_one_eq_inv_diagonal_mul_binomHankelMatrix_mul_pascal_mul_inv_diagonal`,
  `revExchangeMatrix_mul_one_add_subdiagShiftMatrix_pow`, `det_binomHankelMatrix_self`,
  `det_binomHankelMatrix`: Pascal matrix factorizations and exact determinant of
  $T_m = [\binom{n}{i+j+1}]_{i,j=0}^{m-1}$.

## Source correspondence

* `\label{Lemma.Hankel.minors.equivalency}` (`\eqref{Hankel.determinants.1}`,
  `\eqref{Hankel.determinants.2}`): `schwarzHankelMatrix`, `schwarzHankelDet`,
  `alphaHankelMatrix`, `det_schwarzHankelMatrix_eq_det_alphaHankelMatrix`,
  `det_schwarzHankelMatrix_eq_zero_of_gt`.
* `\label{Remark:Pascal}`: `binomHankelMatrix`, `pascal`, `pascalInv`, `revExchangeMatrix`,
  `subdiagShiftMatrix`, `pascal_mul_pascalInv`,
  `binomHankelMatrix_eq_diagonal_mul_invFactorialHankel_mul_diagonal_mul_pascalInv`,
  `invFactorialHankel_one_eq_inv_diagonal_mul_binomHankelMatrix_mul_pascal_mul_inv_diagonal`,
  `revExchangeMatrix_mul_one_add_subdiagShiftMatrix_pow`.
* `\label{Theorem.Hankel.minors.exact}` (`\eqref{Theorem.Hankel.minors.exact.proof.2}`,
  `\eqref{Theorem.Hankel.minors.exact.proof.9}`, `\eqref{Theorem.Hankel.minors.exact.proof.10}`):
  `det_binomHankelMatrix_self`, `det_binomHankelMatrix`.

## Formalization Notes

* In `Remark:Pascal` (lines 768 and 791), `\diag[(n)_j]` and `\diag[1/(m)_j]` should be
  `\diag[(n+1)_j]` and `\diag[1/(m+1)_j]`.
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

noncomputable section

open Finset Matrix PaperLib
open scoped Nat

/-! ### 1. Hankel determinants $D_m(R)$ and equivalence with $\alpha$-Hankel determinants -/

section HankelEquivalence

/-- The `m × m` Hankel moment matrix `[momentS n a (i + j)]_{i,j=0}^{m-1}`
(`\eqref{Hankel.determinants.1}`). -/
def schwarzHankelMatrix {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ momentS n a (i.1 + j.1)

/-- Definitional unfolding of `schwarzHankelMatrix`. -/
theorem schwarzHankelMatrix_def {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    schwarzHankelMatrix n a m = Matrix.of fun i j : Fin m ↦ momentS n a (i.1 + j.1) :=
  rfl

@[simp, grind =]
theorem schwarzHankelMatrix_apply {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) (i j : Fin m) :
    schwarzHankelMatrix n a m i j = momentS n a (i.1 + j.1) := rfl

@[simp]
theorem schwarzHankelMatrix_transpose {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    (schwarzHankelMatrix n a m)ᵀ = schwarzHankelMatrix n a m := by
  ext i j
  simp [add_comm]

/-- Identification of `schwarzHankelMatrix` with `Polynomial.hankelMatrix` of the moment
functional `Polynomial.momentFunctional (momentS n a)`. -/
theorem schwarzHankelMatrix_eq_hankelMatrix {R : Type*} [CommRing R]
    (n : ℕ) (a : R) (m : ℕ) :
    schwarzHankelMatrix n a m =
      Polynomial.hankelMatrix (Polynomial.momentFunctional (momentS n a)) m := by
  ext i j
  simp [Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow]

/-- The `m × m` Hankel determinant `D_m(R) = det (schwarzHankelMatrix n a m)`. -/
def schwarzHankelDet {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) : R :=
  (schwarzHankelMatrix n a m).det

/-- Definitional unfolding of `schwarzHankelDet`. -/
theorem schwarzHankelDet_def {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    schwarzHankelDet n a m = (schwarzHankelMatrix n a m).det := rfl

@[simp, grind =]
theorem schwarzHankelDet_zero {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    schwarzHankelDet n a 0 = 1 := by
  simp [schwarzHankelDet_def]

/-- The `m × m` Hankel matrix `[alphaCoeff n a (i + j + 1)]_{i,j=0}^{m-1}`
(`\eqref{Hankel.determinants.2}`). -/
def alphaHankelMatrix {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ alphaCoeff n a (i.1 + j.1 + 1)

/-- Definitional unfolding of `alphaHankelMatrix`. -/
theorem alphaHankelMatrix_def {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    alphaHankelMatrix n a m =
      Matrix.of fun i j : Fin m ↦ alphaCoeff n a (i.1 + j.1 + 1) := rfl

@[simp, grind =]
theorem alphaHankelMatrix_apply {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) (i j : Fin m) :
    alphaHankelMatrix n a m i j = alphaCoeff n a (i.1 + j.1 + 1) := rfl

@[simp]
theorem alphaHankelMatrix_transpose {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    (alphaHankelMatrix n a m)ᵀ = alphaHankelMatrix n a m := by
  ext i j
  simp [add_comm]

/-- **Lemma `Lemma.Hankel.minors.equivalency`**: for all `m : ℕ`,
`schwarzHankelDet n a m = (alphaHankelMatrix n a m).det`. -/
theorem det_schwarzHankelMatrix_eq_det_alphaHankelMatrix {R : Type*} [CommRing R]
    (n : ℕ) (a : R) (m : ℕ) :
    schwarzHankelDet n a m = (alphaHankelMatrix n a m).det := by
  let L : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i p ↦ if p.1 ≤ i.1 then a ^ (i.1 - p.1) * (i.1.choose p.1 : R) else 0
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    have hji : ¬ j ≤ i := not_le.mpr (OrderDual.ofDual_lt_ofDual.mpr hij)
    simp [L, hji]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L]
  have hmul : L * alphaHankelMatrix n a m * Lᵀ = schwarzHankelMatrix n a m := by
    ext i j
    have hi_lt : i.1 < m := i.isLt
    have hj_lt : j.1 < m := j.isLt
    rw [Matrix.mul_apply, schwarzHankelMatrix_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hsum_ij :
        ∑ q : Fin m, (∑ p : Fin m, L i p * alphaHankelMatrix n a m p q) * L j q =
          ∑ p ∈ range (i.1 + 1), ∑ q ∈ range (j.1 + 1),
            a ^ (i.1 - p) * (i.1.choose p : R) * (a ^ (j.1 - q) * (j.1.choose q : R)) *
              alphaCoeff n a (p + q + 1) := by
      have hq_univ : ∀ f : Fin m → R,
          (∑ q : Fin m, f q * L j q) =
            ∑ q ∈ range (j.1 + 1),
              if hqm : q < m then f ⟨q, hqm⟩ * (a ^ (j.1 - q) * (j.1.choose q : R)) else 0 := by
        intro f
        have hf : ∑ q : Fin m, f q * L j q =
            ∑ q : Fin m, if hqm : q.1 < m then
              f ⟨q.1, hqm⟩ * (if q.1 ≤ j.1 then a ^ (j.1 - q.1) * (j.1.choose q.1 : R) else 0)
            else 0 := by
          refine sum_congr rfl fun q _ ↦ ?_
          simp [L, q.isLt]
        rw [hf, Fin.sum_univ_eq_sum_range (fun q : ℕ ↦
          if hqm : q < m then
            f ⟨q, hqm⟩ * (if q ≤ j.1 then a ^ (j.1 - q) * (j.1.choose q : R) else 0)
          else 0) m]
        have hsub : range (j.1 + 1) ⊆ range m := range_mono (by omega)
        rw [← sum_subset hsub]
        · refine sum_congr rfl fun q hq ↦ ?_
          have hqj : q ≤ j.1 := Nat.lt_succ_iff.mp (mem_range.mp hq)
          have hqm : q < m := by omega
          simp [hqj, hqm]
        · intro q hqm hqnot
          have hqj : ¬ q ≤ j.1 := by simpa [mem_range] using hqnot
          have hqm' : q < m := mem_range.mp hqm
          simp [hqj, hqm']
      rw [hq_univ]
      have hq_simpl :
          ∑ q ∈ range (j.1 + 1),
              (if hqm : q < m then
                (∑ p : Fin m, L i p * alphaHankelMatrix n a m p ⟨q, hqm⟩) *
                  (a ^ (j.1 - q) * (j.1.choose q : R)) else 0) =
            ∑ p ∈ range (i.1 + 1), ∑ q ∈ range (j.1 + 1),
              a ^ (i.1 - p) * (i.1.choose p : R) * (a ^ (j.1 - q) * (j.1.choose q : R)) *
                alphaCoeff n a (p + q + 1) := by
        have hp_univ : ∀ q ∈ range (j.1 + 1),
            (if hqm : q < m then
              (∑ p : Fin m, L i p * alphaHankelMatrix n a m p ⟨q, hqm⟩) *
                (a ^ (j.1 - q) * (j.1.choose q : R)) else 0) =
              ∑ p ∈ range (i.1 + 1),
                a ^ (i.1 - p) * (i.1.choose p : R) * (a ^ (j.1 - q) * (j.1.choose q : R)) *
                  alphaCoeff n a (p + q + 1) := by
          intro q hq
          have hq_range : q < j.1 + 1 := mem_range.mp hq
          have hqm : q < m := by omega
          simp only [hqm, ↓reduceDIte]
          dsimp only [L]
          simp_rw [Matrix.of_apply, alphaHankelMatrix_apply]
          rw [Fin.sum_univ_eq_sum_range (fun p : ℕ ↦
            (if p ≤ i.1 then a ^ (i.1 - p) * (i.1.choose p : R) else 0) *
              alphaCoeff n a (p + q + 1)) m, sum_mul]
          have hsub : range (i.1 + 1) ⊆ range m := range_mono (by omega)
          rw [← sum_subset hsub]
          · refine sum_congr rfl fun p hp ↦ ?_
            have hpi : p ≤ i.1 := Nat.lt_succ_iff.mp (mem_range.mp hp)
            simp only [hpi, ↓reduceIte]
            ring
          · intro p _ hpnot
            have hpi : ¬ p ≤ i.1 := by simpa [mem_range] using hpnot
            simp [hpi]
        rw [sum_congr rfl hp_univ, sum_comm]
      exact hq_simpl
    rw [hsum_ij, momentS_eq_sum_alphaCoeff]
    have hsub_s : Icc 1 (min n (i.1 + j.1 + 1)) ⊆ Icc 1 (i.1 + j.1 + 1) :=
      Icc_subset_Icc_right (min_le_right _ _)
    have hsum_s :
        ∑ k ∈ Icc 1 (min n (i.1 + j.1 + 1)),
            a ^ (i.1 + j.1 + 1 - k) * ((i.1 + j.1).choose (k - 1) : R) *
              alphaCoeff n a k =
          ∑ k ∈ Icc 1 (i.1 + j.1 + 1),
            a ^ (i.1 + j.1 + 1 - k) * ((i.1 + j.1).choose (k - 1) : R) *
              alphaCoeff n a k := by
      refine sum_subset hsub_s fun k hk hnot ↦ ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hk_le : k ≤ i.1 + j.1 + 1 := (mem_Icc.mp hk).2
      have hk_gt : n < k := by
        rw [mem_Icc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact absurd hk1 h1
        · omega
      rw [alphaCoeff_eq_zero_of_lt a hk_gt, mul_zero]
    rw [hsum_s]
    have hrange_s :
        ∑ k ∈ Icc 1 (i.1 + j.1 + 1),
            a ^ (i.1 + j.1 + 1 - k) * ((i.1 + j.1).choose (k - 1) : R) *
              alphaCoeff n a k =
          ∑ r ∈ range (i.1 + j.1 + 1),
            ∑ pq ∈ antidiagonal r,
              a ^ (i.1 + j.1 - r) * (i.1.choose pq.1 : R) * (j.1.choose pq.2 : R) *
                alphaCoeff n a (r + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range,
        show (1 : ℕ) = 0 + 1 by rfl,
        ← sum_Ico_add' (fun k : ℕ ↦
          a ^ (i.1 + j.1 + 1 - k) * ((i.1 + j.1).choose (k - 1) : R) *
            alphaCoeff n a k) 0 (i.1 + j.1 + 1) 1]
      refine sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < i.1 + j.1 + 1 := by
        rw [mem_Ico] at hr
        omega
      simp only [Nat.add_sub_cancel, zero_add]
      rw [show i.1 + j.1 + 1 - (r + 1) = i.1 + j.1 - r by omega,
        Nat.add_choose_eq, Nat.cast_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun pq _ ↦ ?_
      rw [Nat.cast_mul]
      ring
    rw [hrange_s, ← sum_product']
    have hsigma :
        ∑ r ∈ range (i.1 + j.1 + 1),
            ∑ pq ∈ antidiagonal r,
              a ^ (i.1 + j.1 - r) * (i.1.choose pq.1 : R) * (j.1.choose pq.2 : R) *
                alphaCoeff n a (r + 1) =
          ∑ x ∈ (range (i.1 + j.1 + 1)).sigma antidiagonal,
            a ^ (i.1 + j.1 - x.1) * (i.1.choose x.2.1 : R) * (j.1.choose x.2.2 : R) *
              alphaCoeff n a (x.1 + 1) := by
      rw [sum_sigma']
    have hfilter :
        ∑ x ∈ (range (i.1 + j.1 + 1)).sigma antidiagonal,
            a ^ (i.1 + j.1 - x.1) * (i.1.choose x.2.1 : R) * (j.1.choose x.2.2 : R) *
              alphaCoeff n a (x.1 + 1) =
          ∑ x ∈ ((range (i.1 + j.1 + 1)).sigma antidiagonal).filter
              (fun x ↦ x.2.1 ≤ i.1 ∧ x.2.2 ≤ j.1),
            a ^ (i.1 + j.1 - x.1) * (i.1.choose x.2.1 : R) * (j.1.choose x.2.2 : R) *
              alphaCoeff n a (x.1 + 1) := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs with hpq
      · rfl
      · rw [not_and_or] at hpq
        rcases hpq with hi | hj
        · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
          simp
        · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
          simp
    rw [hsigma, hfilter]
    refine sum_bij (fun pq _ ↦ ⟨pq.1 + pq.2, pq⟩) ?_ ?_ ?_ ?_
    · intro pq hpq
      rw [mem_product, mem_range, mem_range] at hpq
      rw [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
      dsimp only
      exact ⟨⟨by omega, rfl⟩, by omega, by omega⟩
    · intro pq₁ _ pq₂ _ h
      injection h
    · intro x hx
      rw [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
      exact ⟨x.2, mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
        Sigma.ext hx.1.2 (by simp)⟩
    · intro pq hpq
      rw [mem_product, mem_range, mem_range] at hpq
      have hpow : a ^ (i.1 - pq.1) * a ^ (j.1 - pq.2) = a ^ (i.1 + j.1 - (pq.1 + pq.2)) := by
        rw [← pow_add]
        congr 1
        omega
      calc a ^ (i.1 - pq.1) * (i.1.choose pq.1 : R) * (a ^ (j.1 - pq.2) * (j.1.choose pq.2 : R)) *
            alphaCoeff n a (pq.1 + pq.2 + 1)
          = (a ^ (i.1 - pq.1) * a ^ (j.1 - pq.2)) * (i.1.choose pq.1 : R) *
              (j.1.choose pq.2 : R) * alphaCoeff n a (pq.1 + pq.2 + 1) := by ring
        _ = a ^ (i.1 + j.1 - (pq.1 + pq.2)) * (i.1.choose pq.1 : R) *
              (j.1.choose pq.2 : R) * alphaCoeff n a (pq.1 + pq.2 + 1) := by rw [hpow]
  rw [schwarzHankelDet_def, ← hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hL_det, one_mul, mul_one]

/-- Vanishing of higher Hankel minors: if `n < m`, then `schwarzHankelDet n a m = 0`. -/
theorem det_schwarzHankelMatrix_eq_zero_of_gt {R : Type*} [CommRing R]
    {n m : ℕ} (hnm : n < m) (a : R) :
    schwarzHankelDet n a m = 0 := by
  rw [det_schwarzHankelMatrix_eq_det_alphaHankelMatrix]
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hnm
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
  rw [alphaHankelMatrix_apply]
  refine alphaCoeff_eq_zero_of_lt a ?_
  change n < (m - 1) + j.1 + 1
  omega

end HankelEquivalence

/-! ### 2. Pascal matrix factorizations and binomial Hankel determinants -/

section PascalAndBinomialHankel

/-- The `m × m` binomial Hankel matrix `[\binom{n}{i + j + 1}]_{i,j=0}^{m-1}`
(`T_m` in `Theorem.Hankel.minors.exact`). -/
def binomHankelMatrix (K : Type*) [Semiring K] (n m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (n.choose (i.1 + j.1 + 1) : K)

/-- Definitional unfolding of `binomHankelMatrix`. -/
theorem binomHankelMatrix_def (K : Type*) [Semiring K] (n m : ℕ) :
    binomHankelMatrix K n m = Matrix.of fun i j : Fin m ↦ (n.choose (i.1 + j.1 + 1) : K) := rfl

@[simp, grind =]
theorem binomHankelMatrix_apply (K : Type*) [Semiring K] (n m : ℕ) (i j : Fin m) :
    binomHankelMatrix K n m i j = (n.choose (i.1 + j.1 + 1) : K) := rfl

@[simp]
theorem binomHankelMatrix_transpose (K : Type*) [CommSemiring K] (n m : ℕ) :
    (binomHankelMatrix K n m)ᵀ = binomHankelMatrix K n m := by
  ext i j
  simp [add_comm]

/-- The `m × m` upper-triangular Pascal matrix `[\binom{j}{i}]_{i,j=0}^{m-1}` (`Remark:Pascal`). -/
def pascal (K : Type*) [Semiring K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (j.1.choose i.1 : K)

/-- Definitional unfolding of `pascal`. -/
theorem pascal_def (K : Type*) [Semiring K] (m : ℕ) :
    pascal K m = Matrix.of fun i j : Fin m ↦ (j.1.choose i.1 : K) := rfl

@[simp, grind =]
theorem pascal_apply (K : Type*) [Semiring K] (m : ℕ) (i j : Fin m) :
    pascal K m i j = (j.1.choose i.1 : K) := rfl

/-- The `m × m` inverse upper-triangular Pascal matrix
`[(-1)^{i + j} \binom{j}{i}]_{i,j=0}^{m-1}` (`Remark:Pascal`). -/
def pascalInv (K : Type*) [CommRing K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (-1 : K) ^ (i.1 + j.1) * (j.1.choose i.1 : K)

/-- Definitional unfolding of `pascalInv`. -/
theorem pascalInv_def (K : Type*) [CommRing K] (m : ℕ) :
    pascalInv K m = Matrix.of fun i j : Fin m ↦ (-1 : K) ^ (i.1 + j.1) * (j.1.choose i.1 : K) :=
  rfl

@[simp, grind =]
theorem pascalInv_apply (K : Type*) [CommRing K] (m : ℕ) (i j : Fin m) :
    pascalInv K m i j = (-1 : K) ^ (i.1 + j.1) * (j.1.choose i.1 : K) := rfl

theorem isUpperTriangular_pascal (K : Type*) [Semiring K] (m : ℕ) :
    (pascal K m).IsUpperTriangular := fun i j hij ↦ by
  simp [pascal_apply, Nat.choose_eq_zero_of_lt (show j.1 < i.1 from hij)]

theorem isUpperTriangular_pascalInv (K : Type*) [CommRing K] (m : ℕ) :
    (pascalInv K m).IsUpperTriangular := fun i j hij ↦ by
  simp [pascalInv_apply, Nat.choose_eq_zero_of_lt (show j.1 < i.1 from hij)]

@[simp]
theorem det_pascal (K : Type*) [CommRing K] (m : ℕ) : (pascal K m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_pascal K m)]
  simp

@[simp]
theorem det_pascalInv (K : Type*) [CommRing K] (m : ℕ) : (pascalInv K m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_pascalInv K m)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [← two_mul, pow_mul]

/-- Right inverse identity `pascal K m * pascalInv K m = 1` (`Remark:Pascal`). -/
theorem pascal_mul_pascalInv (K : Type*) [CommRing K] (m : ℕ) :
    pascal K m * pascalInv K m = 1 := by
  ext i j
  have hi_lt : i.1 < m := i.isLt
  have hj_lt : j.1 < m := j.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [pascal_apply, pascalInv_apply]
  by_cases hij : i.1 ≤ j.1
  · have hsub : Icc i.1 j.1 ⊆ range m := fun k hk ↦ by
      rw [mem_Icc] at hk
      exact mem_range.mpr (by omega)
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ (k.choose i.1 : K) * ((-1 : K) ^ (k + j.1) * (j.1.choose k : K))) m,
      ← sum_subset hsub]
    · have hterm : ∀ k ∈ Icc i.1 j.1,
          (k.choose i.1 : K) * ((-1 : K) ^ (k + j.1) * (j.1.choose k : K)) =
            (j.1.choose i.1 : K) *
              ((-1 : K) ^ (k + j.1) * ((j.1 - i.1).choose (k - i.1) : K)) := by
        intro k hk
        rw [mem_Icc] at hk
        have hch : j.1.choose k * k.choose i.1 =
            j.1.choose i.1 * (j.1 - i.1).choose (k - i.1) :=
          Nat.choose_mul hk.1
        have hchK : (j.1.choose k : K) * (k.choose i.1 : K) =
            (j.1.choose i.1 : K) * ((j.1 - i.1).choose (k - i.1) : K) := by
          have hz := congrArg (Nat.cast : ℕ → K) hch
          rw [Nat.cast_mul, Nat.cast_mul] at hz
          exact hz
        linear_combination (-1 : K) ^ (k + j.1) * hchK
      rw [sum_congr rfl hterm, ← mul_sum, ← Finset.Ico_add_one_right_eq_Icc]
      have hsum_shift :
          ∑ t ∈ Ico i.1 (j.1 + 1), (-1 : K) ^ (t + j.1) * ((j.1 - i.1).choose (t - i.1) : K) =
            (-1 : K) ^ (i.1 + j.1) *
              ∑ t ∈ range ((j.1 - i.1) + 1), (-1 : K) ^ t * ((j.1 - i.1).choose t : K) := by
        symm
        have hi_sub : i.1 + (j.1 - i.1 + 1) = j.1 + 1 := by omega
        have hcongr :
            ∑ t ∈ Ico 0 (j.1 - i.1 + 1),
                (-1 : K) ^ (i.1 + j.1) * ((-1 : K) ^ t * ((j.1 - i.1).choose t : K)) =
              ∑ t ∈ Ico 0 (j.1 - i.1 + 1),
                (-1 : K) ^ ((t + i.1) + j.1) * ((j.1 - i.1).choose ((t + i.1) - i.1) : K) := by
          refine sum_congr rfl fun t _ ↦ ?_
          rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add,
            show i.1 + j.1 + t = t + i.1 + j.1 by omega]
        rw [← Nat.Ico_zero_eq_range, mul_sum, hcongr,
          sum_Ico_add' (fun s : ℕ ↦ (-1 : K) ^ (s + j.1) * ((j.1 - i.1).choose (s - i.1) : K))
            0 (j.1 - i.1 + 1) i.1,
          zero_add, add_comm (j.1 - i.1 + 1), hi_sub]
      have hbin : ∑ t ∈ range ((j.1 - i.1) + 1), (-1 : K) ^ t * ((j.1 - i.1).choose t : K) =
          if j.1 - i.1 = 0 then 1 else 0 := by
        have h := add_pow (-1 : K) 1 (j.1 - i.1)
        simp only [one_pow, mul_one, neg_add_cancel] at h
        rw [← h]
        cases hdiff : j.1 - i.1 with
        | zero => simp
        | succ d => simp [zero_pow (Nat.succ_ne_zero d)]
      rw [hsum_shift, hbin]
      by_cases heq : i = j
      · subst heq
        simp [← two_mul, pow_mul]
      · have hne : j.1 - i.1 ≠ 0 := fun h0 ↦ heq (Fin.ext (by omega))
        simp [hne, heq]
    · intro k hkm hknot
      have hlt : ¬ (i.1 ≤ k ∧ k ≤ j.1) := by simpa [mem_Icc] using hknot
      rw [not_and_or] at hlt
      rcases hlt with hki | hjk
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hki), Nat.cast_zero, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjk), Nat.cast_zero, mul_zero, mul_zero]
  · have hji : j.1 < i.1 := Nat.lt_of_not_ge hij
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hji
    simp only [hne, ↓reduceIte]
    refine sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 ≤ k.1
    · rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < k.1), Nat.cast_zero, mul_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hik), Nat.cast_zero, zero_mul]

/-- Left inverse identity `pascalInv K m * pascal K m = 1` (`Remark:Pascal`). -/
theorem pascalInv_mul_pascal (K : Type*) [CommRing K] (m : ℕ) :
    pascalInv K m * pascal K m = 1 :=
  _root_.mul_eq_one_comm.mp (pascal_mul_pascalInv K m)

private lemma ascPochhammer_eval_sub_eq_descFactorial {K : Type*} [CommRing K] (n j : ℕ) :
    (ascPochhammer K (j + 1)).eval ((n : K) - (j : K)) =
      (n.descFactorial (j + 1) : K) := by
  have h1 := descPochhammer_eval_eq_ascPochhammer K (n : K) (j + 1)
  rw [descPochhammer_eval_eq_descFactorial] at h1
  have harg : (n : K) - ((j + 1 : ℕ) : K) + 1 = (n : K) - (j : K) := by
    push_cast
    ring
  rw [harg] at h1
  exact h1.symm

private lemma ascPochhammer_eval_add_one_eq_descFactorial {K : Type*} [CommRing K] (n j : ℕ) :
    (ascPochhammer K j).eval ((n : K) + 1) =
      ((n + j).descFactorial j : K) := by
  have h1 := descPochhammer_eval_eq_ascPochhammer K ((n + j : ℕ) : K) j
  rw [descPochhammer_eval_eq_descFactorial] at h1
  have harg : ((n + j : ℕ) : K) - (j : K) + 1 = (n : K) + 1 := by
    push_cast
    ring
  rw [harg] at h1
  exact h1.symm

private lemma descFactorial_mul_descFactorial_eq_factorial_mul_choose (n r c : ℕ) :
    n.descFactorial (r + 1) * (n + c).descFactorial c =
      (r + c + 1).factorial * (n + c).choose (r + c + 1) := by
  by_cases hrn : r + 1 ≤ n
  · have h1 : n.descFactorial (r + 1) * (n - (r + 1)).factorial = n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (r + 1).factorial,
        Nat.choose_mul_factorial_mul_factorial hrn]
    have h2 : (n + c).descFactorial c * n.factorial = (n + c).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm c.factorial]
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left c n)
    have h3 : (n + c).choose (r + c + 1) * (r + c + 1).factorial * (n - (r + 1)).factorial =
        (n + c).factorial := by
      rw [show n - (r + 1) = (n + c) - (r + c + 1) by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hpos : 0 < (n - (r + 1)).factorial := Nat.factorial_pos _
    apply Nat.mul_right_cancel hpos
    calc n.descFactorial (r + 1) * (n + c).descFactorial c * (n - (r + 1)).factorial
        = (n.descFactorial (r + 1) * (n - (r + 1)).factorial) * (n + c).descFactorial c := by
          ring
      _ = n.factorial * (n + c).descFactorial c := by rw [h1]
      _ = (n + c).descFactorial c * n.factorial := by ring
      _ = (n + c).factorial := h2
      _ = (n + c).choose (r + c + 1) * (r + c + 1).factorial * (n - (r + 1)).factorial := h3.symm
      _ = (r + c + 1).factorial * (n + c).choose (r + c + 1) * (n - (r + 1)).factorial := by
          ring
  · have hnr : n < r + 1 := Nat.lt_of_not_ge hrn
    have h1 : n.descFactorial (r + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hnr
    have h2 : (n + c).choose (r + c + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2, zero_mul, mul_zero]

/-- Binomial-Pascal convolution identity (`Remark:Pascal`): `binomHankelMatrix K n m * pascal K m`
` = Matrix.of fun i j ↦ ((n + j.1).choose (i.1 + j.1 + 1) : K)`. -/
theorem binomHankelMatrix_mul_pascal (K : Type*) [Semiring K] (n m : ℕ) :
    binomHankelMatrix K n m * pascal K m =
      Matrix.of fun i j : Fin m ↦ ((n + j.1).choose (i.1 + j.1 + 1) : K) := by
  ext i j
  have hj_lt : j.1 < m := j.isLt
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp_rw [binomHankelMatrix_apply, pascal_apply]
  have hsub : range (j.1 + 1) ⊆ range m := range_mono (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (n.choose (i.1 + k + 1) : K) * (j.1.choose k : K)) m,
    ← sum_subset hsub]
  · have hterm : ∀ k ∈ range (j.1 + 1),
        (n.choose (i.1 + k + 1) : K) * (j.1.choose k : K) =
          ((n.choose (i.1 + 1 + k) * j.1.choose (j.1 - k) : ℕ) : K) := by
      intro k hk
      have hkj : k ≤ j.1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.choose_symm hkj, show i.1 + 1 + k = i.1 + k + 1 by omega, Nat.cast_mul]
    have hext :
        ∑ k ∈ range (j.1 + 1), ((n.choose (i.1 + 1 + k) * j.1.choose (j.1 - k) : ℕ) : K) =
          ∑ k ∈ range (i.1 + j.1 + 2),
            ((n.choose k * j.1.choose (i.1 + j.1 + 1 - k) : ℕ) : K) := by
      rw [← Nat.Ico_zero_eq_range]
      have hshift :
          ∑ k ∈ Ico 0 (j.1 + 1), ((n.choose (i.1 + 1 + k) * j.1.choose (j.1 - k) : ℕ) : K) =
            ∑ k ∈ Ico 0 (j.1 + 1),
              ((n.choose (k + (i.1 + 1)) * j.1.choose (i.1 + j.1 + 1 - (k + (i.1 + 1))) : ℕ) :
                K) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [show i.1 + 1 + k = k + (i.1 + 1) by omega,
          show i.1 + j.1 + 1 - (k + (i.1 + 1)) = j.1 - k by omega]
      rw [hshift, sum_Ico_add'
        (fun t : ℕ ↦ ((n.choose t * j.1.choose (i.1 + j.1 + 1 - t) : ℕ) : K))
        0 (j.1 + 1) (i.1 + 1)]
      have hsub2 : Ico (i.1 + 1) (i.1 + j.1 + 2) ⊆ range (i.1 + j.1 + 2) :=
        fun t ht ↦ mem_range.mpr (mem_Ico.mp ht).2
      rw [show 0 + (i.1 + 1) = i.1 + 1 by omega,
        show j.1 + 1 + (i.1 + 1) = i.1 + j.1 + 2 by omega]
      rw [← sum_subset hsub2]
      · intro t ht hnot
        have hlt : t < i.1 + 1 := by
          rw [mem_range] at ht
          rw [mem_Ico, not_and_or] at hnot
          omega
        rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < i.1 + j.1 + 1 - t), mul_zero,
          Nat.cast_zero]
    rw [sum_congr rfl hterm, hext, ← Nat.cast_sum,
      ← _root_.Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ n.choose a * j.1.choose b)
        (i.1 + j.1 + 1), ← Nat.add_choose_eq]
  · intro k _ hknot
    have hjk : j.1 < k := by
      rw [mem_range, not_lt] at hknot
      omega
    rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero]

/-- Diagonal factorization of `binomHankelMatrix K n m * pascal K m` (`Remark:Pascal` repaired). -/
theorem binomHankelMatrix_mul_pascal_eq_diagonal_mul {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) :
    binomHankelMatrix K n m * pascal K m =
      Matrix.diagonal (fun j : Fin m ↦
          (ascPochhammer K (j.1 + 1)).eval ((n : K) - (j.1 : K))) *
        invFactorialHankel K 1 m *
        Matrix.diagonal (fun j : Fin m ↦
          (ascPochhammer K j.1).eval ((n : K) + 1)) := by
  rw [binomHankelMatrix_mul_pascal]
  ext i j
  rw [Matrix.of_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
    invFactorialHankel_apply, ascPochhammer_eval_sub_eq_descFactorial,
    ascPochhammer_eval_add_one_eq_descFactorial]
  have hfac : (((1 + i.1 + j.1).factorial : K)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat :
      (n.descFactorial (i.1 + 1) : K) * ((n + j.1).descFactorial j.1 : K) =
        ((1 + i.1 + j.1).factorial : K) * ((n + j.1).choose (i.1 + j.1 + 1) : K) := by
    rw [show 1 + i.1 + j.1 = i.1 + j.1 + 1 by omega]
    exact_mod_cast descFactorial_mul_descFactorial_eq_factorial_mul_choose n i.1 j.1
  calc ((n + j.1).choose (i.1 + j.1 + 1) : K)
      = (((1 + i.1 + j.1).factorial : K))⁻¹ *
          (((1 + i.1 + j.1).factorial : K) * ((n + j.1).choose (i.1 + j.1 + 1) : K)) := by
        field_simp [hfac]
    _ = (((1 + i.1 + j.1).factorial : K))⁻¹ *
          ((n.descFactorial (i.1 + 1) : K) * ((n + j.1).descFactorial j.1 : K)) := by
        rw [← hnat]
    _ = (n.descFactorial (i.1 + 1) : K) *
          ((((1 + i.1 + j.1).factorial : K))⁻¹ * ((n + j.1).descFactorial j.1 : K)) := by
        ring

/-- **Repaired Pascal factorization (`Remark:Pascal`, line 765)**:
`binomHankelMatrix K n m =`
`diag[(n - j)_{j+1}] * invFactorialHankel K 1 m * diag[(n + 1)_j] * pascalInv K m`. -/
theorem binomHankelMatrix_eq_diagonal_mul_invFactorialHankel_mul_diagonal_mul_pascalInv
    {K : Type*} [Field K] [CharZero K] (n m : ℕ) :
    binomHankelMatrix K n m =
      Matrix.diagonal (fun j : Fin m ↦
          (ascPochhammer K (j.1 + 1)).eval ((n : K) - (j.1 : K))) *
        invFactorialHankel K 1 m *
        Matrix.diagonal (fun j : Fin m ↦
          (ascPochhammer K j.1).eval ((n : K) + 1)) *
        pascalInv K m := by
  have h := congrArg (fun M ↦ M * pascalInv K m)
    (binomHankelMatrix_mul_pascal_eq_diagonal_mul (K := K) n m)
  simpa only [Matrix.mul_assoc, pascal_mul_pascalInv, Matrix.mul_one] using h

/-- **Repaired reversed identity at `n = m` (`Remark:Pascal`, line 786)**:
`invFactorialHankel K 1 m =`
`D₁⁻¹ * binomHankelMatrix K m m * pascal K m * D₂⁻¹`, where `D₁ = diag[(m - j)_{j+1}]` and
`D₂ = diag[(m + 1)_j]`. -/
theorem invFactorialHankel_one_eq_inv_diagonal_mul_binomHankelMatrix_mul_pascal_mul_inv_diagonal
    {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    invFactorialHankel K 1 m =
      (Matrix.diagonal (fun j : Fin m ↦
          (ascPochhammer K (j.1 + 1)).eval ((m : K) - (j.1 : K))))⁻¹ *
        binomHankelMatrix K m m *
        pascal K m *
        (Matrix.diagonal (fun j : Fin m ↦
          (ascPochhammer K j.1).eval ((m : K) + 1)))⁻¹ := by
  let d₁ : Fin m → K := fun j ↦ (ascPochhammer K (j.1 + 1)).eval ((m : K) - (j.1 : K))
  let d₂ : Fin m → K := fun j ↦ (ascPochhammer K j.1).eval ((m : K) + 1)
  have hd₁ : ∀ j : Fin m, d₁ j ≠ 0 := fun j ↦ by
    have hj_lt : j.1 < m := j.isLt
    dsimp [d₁]
    rw [ascPochhammer_eval_sub_eq_descFactorial]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hd₂ : ∀ j : Fin m, d₂ j ≠ 0 := fun j ↦ by
    dsimp [d₂]
    rw [ascPochhammer_eval_add_one_eq_descFactorial]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hinv₁ : (Matrix.diagonal d₁)⁻¹ * Matrix.diagonal d₁ = 1 := by
    have hdet : IsUnit (Matrix.diagonal d₁).det := by
      rw [Matrix.det_diagonal]
      exact (prod_ne_zero_iff.mpr fun j _ ↦ hd₁ j).isUnit
    exact Matrix.nonsing_inv_mul _ hdet
  have hinv₂ : Matrix.diagonal d₂ * (Matrix.diagonal d₂)⁻¹ = 1 := by
    have hdet : IsUnit (Matrix.diagonal d₂).det := by
      rw [Matrix.det_diagonal]
      exact (prod_ne_zero_iff.mpr fun j _ ↦ hd₂ j).isUnit
    exact Matrix.mul_nonsing_inv _ hdet
  have hmul := binomHankelMatrix_mul_pascal_eq_diagonal_mul (K := K) m m
  change binomHankelMatrix K m m * pascal K m =
    Matrix.diagonal d₁ * invFactorialHankel K 1 m * Matrix.diagonal d₂ at hmul
  calc invFactorialHankel K 1 m
      = ((Matrix.diagonal d₁)⁻¹ * Matrix.diagonal d₁) * invFactorialHankel K 1 m *
          (Matrix.diagonal d₂ * (Matrix.diagonal d₂)⁻¹) := by
        rw [hinv₁, hinv₂, Matrix.one_mul, Matrix.mul_one]
    _ = (Matrix.diagonal d₁)⁻¹ *
          (Matrix.diagonal d₁ * invFactorialHankel K 1 m * Matrix.diagonal d₂) *
          (Matrix.diagonal d₂)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal d₁)⁻¹ * (binomHankelMatrix K m m * pascal K m) *
          (Matrix.diagonal d₂)⁻¹ := by rw [← hmul]
    _ = (Matrix.diagonal d₁)⁻¹ * binomHankelMatrix K m m * pascal K m *
          (Matrix.diagonal d₂)⁻¹ := by
        simp only [Matrix.mul_assoc]

/-- The `m × m` anti-diagonal reversal (exchange) matrix `J_{\mathrm{rev}}` (`Remark:Pascal`). -/
def revExchangeMatrix (K : Type*) [Semiring K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0

/-- Definitional unfolding of `revExchangeMatrix`. -/
theorem revExchangeMatrix_def (K : Type*) [Semiring K] (m : ℕ) :
    revExchangeMatrix K m = Matrix.of fun i j : Fin m ↦ if i.1 + j.1 + 1 = m then 1 else 0 := rfl

@[simp, grind =]
theorem revExchangeMatrix_apply (K : Type*) [Semiring K] (m : ℕ) (i j : Fin m) :
    revExchangeMatrix K m i j = if i.1 + j.1 + 1 = m then 1 else 0 := rfl

/-- The `m × m` nilpotent subdiagonal shift matrix `N` (`Remark:Pascal`), with `1` at
`(j + 1, j)` and `0` elsewhere. -/
def subdiagShiftMatrix (K : Type*) [Semiring K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0

/-- Definitional unfolding of `subdiagShiftMatrix`. -/
theorem subdiagShiftMatrix_def (K : Type*) [Semiring K] (m : ℕ) :
    subdiagShiftMatrix K m = Matrix.of fun i j : Fin m ↦ if i.1 = j.1 + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem subdiagShiftMatrix_apply (K : Type*) [Semiring K] (m : ℕ) (i j : Fin m) :
    subdiagShiftMatrix K m i j = if i.1 = j.1 + 1 then 1 else 0 := rfl

private lemma one_add_subdiagShiftMatrix_pow_apply (K : Type*) [CommSemiring K] (m k : ℕ)
    (i j : Fin m) :
    ((1 + subdiagShiftMatrix K m) ^ k) i j =
      if j.1 ≤ i.1 then (k.choose (i.1 - j.1) : K) else 0 := by
  induction k generalizing i j with
  | zero =>
    have hi_lt : i.1 < m := i.isLt
    have hj_lt : j.1 < m := j.isLt
    simp only [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      simp only [hij, ite_false]
      split_ifs with hle
      · have hpos : 0 < i.1 - j.1 := by omega
        simp [Nat.choose_eq_zero_of_lt hpos]
      · rfl
  | succ k ih =>
    have hi_lt : i.1 < m := i.isLt
    have hj_lt : j.1 < m := j.isLt
    rw [pow_succ, Matrix.mul_apply]
    have hsum :
        ∑ t : Fin m, ((1 + subdiagShiftMatrix K m) ^ k) i t *
            (1 + subdiagShiftMatrix K m) t j =
          ((1 + subdiagShiftMatrix K m) ^ k) i j +
            ∑ t : Fin m, ((1 + subdiagShiftMatrix K m) ^ k) i t *
              subdiagShiftMatrix K m t j := by
      simp_rw [Matrix.add_apply, mul_add, sum_add_distrib, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [hsum, ih i j]
    by_cases hj1 : j.1 + 1 < m
    · let j' : Fin m := ⟨j.1 + 1, hj1⟩
      have hsingle :
          ∑ t : Fin m, ((1 + subdiagShiftMatrix K m) ^ k) i t * subdiagShiftMatrix K m t j =
            ((1 + subdiagShiftMatrix K m) ^ k) i j' := by
        rw [sum_eq_single j']
        · simp [j', subdiagShiftMatrix_apply]
        · intro t _ htj
          have hne : t.1 ≠ j.1 + 1 := fun h ↦ htj (Fin.ext h)
          simp [subdiagShiftMatrix_apply, hne]
        · simp
      rw [hsingle, ih i j']
      dsimp [j']
      by_cases hji : j.1 ≤ i.1
      · by_cases hj1i : j.1 + 1 ≤ i.1
        · simp only [hji, hj1i, ite_true]
          rw [show i.1 - j.1 = (i.1 - (j.1 + 1)) + 1 by omega, Nat.choose_succ_succ,
            Nat.cast_add, add_comm]
        · have heq : i.1 = j.1 := by omega
          simp [heq]
      · have h1 : ¬ j.1 + 1 ≤ i.1 := by omega
        simp [hji, h1]
    · have hzero :
          ∑ t : Fin m, ((1 + subdiagShiftMatrix K m) ^ k) i t * subdiagShiftMatrix K m t j = 0 := by
        refine sum_eq_zero fun t _ ↦ ?_
        have hne : t.1 ≠ j.1 + 1 := by omega
        simp [subdiagShiftMatrix_apply, hne]
      rw [hzero, add_zero]
      split_ifs with hji
      · have heq : i.1 = j.1 := by omega
        simp [heq]
      · rfl

/-- **Pascal bidiagonal power factorization (`Remark:Pascal`, line 799)**:
`revExchangeMatrix K m * (1 + subdiagShiftMatrix K m) ^ m = binomHankelMatrix K m m`. -/
theorem revExchangeMatrix_mul_one_add_subdiagShiftMatrix_pow (K : Type*) [CommSemiring K]
    (m : ℕ) :
    revExchangeMatrix K m * (1 + subdiagShiftMatrix K m) ^ m = binomHankelMatrix K m m := by
  ext i j
  have hi_lt : i.1 < m := i.isLt
  have hj_lt : j.1 < m := j.isLt
  rw [Matrix.mul_apply, binomHankelMatrix_apply]
  let i' : Fin m := ⟨m - 1 - i.1, by omega⟩
  rw [sum_eq_single i']
  · simp only [revExchangeMatrix_apply, one_add_subdiagShiftMatrix_pow_apply, i']
    have heq : i.1 + (m - 1 - i.1) + 1 = m := by omega
    simp only [heq, ite_true, one_mul]
    by_cases hij : j.1 ≤ m - 1 - i.1
    · simp only [hij, ite_true]
      rw [show m - 1 - i.1 - j.1 = m - (i.1 + j.1 + 1) by omega,
        Nat.choose_symm (by omega : i.1 + j.1 + 1 ≤ m)]
    · simp only [hij, ite_false]
      rw [Nat.choose_eq_zero_of_lt (by omega : m < i.1 + j.1 + 1), Nat.cast_zero]
  · intro t _ hti
    have hne : i.1 + t.1 + 1 ≠ m := fun h ↦ hti (Fin.ext (by dsimp [i']; omega))
    simp [revExchangeMatrix_apply, hne]
  · simp

/-- Determinant of `binomHankelMatrix K m m` (`T_m = (-1)^{m(m-1)/2}` at `n = m`, line 724). -/
theorem det_binomHankelMatrix_self (K : Type*) [CommRing K] (m : ℕ) :
    (binomHankelMatrix K m m).det = (-1 : K) ^ (m * (m - 1) / 2) := by
  rw [← revExchangeMatrix_mul_one_add_subdiagShiftMatrix_pow, Matrix.det_mul, Matrix.det_pow]
  have htri : (1 + subdiagShiftMatrix K m).IsLowerTriangular := fun i j hij ↦ by
    have hlt : i.1 < j.1 := OrderDual.ofDual_lt_ofDual.mpr hij
    have h1 : i ≠ j := Fin.ne_of_lt hlt
    have h2 : i.1 ≠ j.1 + 1 := by omega
    simp [Matrix.add_apply, subdiagShiftMatrix_apply, h1, h2]
  have h1N : (1 + subdiagShiftMatrix K m).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [Matrix.add_apply, subdiagShiftMatrix_apply]
  have hrev_sub :
      revExchangeMatrix K m = (1 : Matrix (Fin m) (Fin m) K).submatrix id Fin.revPerm := by
    ext i j
    have hi_lt : i.1 < m := i.isLt
    have hj_lt : j.1 < m := j.isLt
    simp only [revExchangeMatrix_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  have hrev_det : (revExchangeMatrix K m).det = (-1 : K) ^ (m * (m - 1) / 2) := by
    rw [hrev_sub]
    have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin m))
      (1 : Matrix (Fin m) (Fin m) K)
    rw [Fin.sign_revPerm, Nat.choose_two_right, Matrix.det_one, mul_one] at hperm
    simpa [Units.val_pow_eq_pow_val] using hperm
  rw [hrev_det, h1N, one_pow, mul_one]

private lemma choose_mul_factorial_pair {n k : ℕ} (hkn : k ≤ n) :
    k.factorial * n.choose k * (k.factorial * (n + k).choose k) =
      (2 * k).factorial * (n + k).choose (n - k) := by
  have h1 : k.factorial * n.choose k * (n - k).factorial = n.factorial := by
    rw [mul_comm k.factorial, Nat.choose_mul_factorial_mul_factorial hkn]
  have h2 : k.factorial * (n + k).choose k * n.factorial = (n + k).factorial := by
    rw [mul_comm k.factorial]
    simpa [Nat.add_sub_cancel] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
  have h3 : (n + k).choose (n - k) * (n - k).factorial * (2 * k).factorial = (n + k).factorial := by
    rw [show (2 * k) = (n + k) - (n - k) by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hpos : 0 < (n - k).factorial * n.factorial := by positivity
  apply Nat.mul_right_cancel hpos
  calc k.factorial * n.choose k * (k.factorial * (n + k).choose k) *
          ((n - k).factorial * n.factorial)
      = (k.factorial * n.choose k * (n - k).factorial) *
          (k.factorial * (n + k).choose k * n.factorial) := by ring
    _ = n.factorial * (n + k).factorial := by rw [h1, h2]
    _ = (2 * k).factorial * (n + k).choose (n - k) * ((n - k).factorial * n.factorial) := by
        linear_combination (n.factorial : ℕ) * h3.symm

private lemma prod_diag_binom_eq {K : Type*} [CommRing K] {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∏ j : Fin m, (n.descFactorial (j.1 + 1) : K)) *
        (∏ j : Fin m, ((n + j.1).descFactorial j.1 : K)) =
      (m.factorial : K) * (n.choose m : K) *
        ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((n + k).choose (n - k) : K) := by
  have hp1 : (∏ j : Fin m, (n.descFactorial (j.1 + 1) : K)) =
      (m.factorial : K) * (n.choose m : K) *
        ∏ k ∈ Ico 1 m, (k.factorial : K) * (n.choose k : K) := by
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (n.descFactorial (j + 1) : K)) m,
      ← Nat.Ico_zero_eq_range,
      prod_Ico_add' (fun k : ℕ ↦ (n.descFactorial k : K)) 0 m 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc]
    rw [show Icc 1 m = insert m (Ico 1 m) by ext x; simp only [mem_insert, mem_Ico, mem_Icc]; omega,
      prod_insert (by simp)]
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hp2 : (∏ j : Fin m, ((n + j.1).descFactorial j.1 : K)) =
      ∏ k ∈ Ico 1 m, (k.factorial : K) * ((n + k).choose k : K) := by
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((n + j).descFactorial j : K)) m,
      prod_range_eq_mul_Ico _ hm]
    have h0 : ((n + 0).descFactorial 0 : K) = 1 := by simp
    rw [h0, one_mul]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [hp1, hp2, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := le_trans (le_of_lt (mem_Ico.mp hk).2) hmn
  have hz := congrArg (Nat.cast : ℕ → K) (choose_mul_factorial_pair hkn)
  simpa only [Nat.cast_mul] using hz

private lemma prod_factorial_div_eq_inv {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    (∏ i : Fin m, (i.1.factorial : K) / ((1 + (m - 1) + i.1).factorial : K)) =
      ((m.factorial : K) *
        ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((m + k).choose (m - k) : K))⁻¹ := by
  have hprod_ne : (∏ i : Fin m, ((m + i.1).factorial : K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hshift : ∀ i : Fin m, 1 + (m - 1) + i.1 = m + i.1 := fun i ↦ by omega
  simp_rw [hshift, prod_div_distrib]
  apply eq_inv_of_mul_eq_one_left
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hprod_ne]
  have hdiag := prod_diag_binom_eq (K := K) (n := m) hm (le_refl m)
  rw [Nat.choose_self, Nat.cast_one, mul_one] at hdiag
  rw [← hdiag]
  have h1 : (∏ j : Fin m, (m.descFactorial (j.1 + 1) : K)) *
      (∏ i : Fin m, (i.1.factorial : K)) = ((m.factorial : K)) ^ m := by
    have hrev : ∏ i : Fin m, (i.1.factorial : K) =
        ∏ j : Fin m, ((m - (j.1 + 1)).factorial : K) := by
      refine (Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_).symm
      simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [hrev, ← prod_mul_distrib]
    calc ∏ x : Fin m, (m.descFactorial (x.1 + 1) : K) * ((m - (x.1 + 1)).factorial : K)
        = ∏ _x : Fin m, (m.factorial : K) := by
          refine prod_congr rfl fun x _ ↦ ?_
          have hx_lt : x.1 < m := x.isLt
          have hnat : m.descFactorial (x.1 + 1) * (m - (x.1 + 1)).factorial = m.factorial := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (x.1 + 1).factorial,
              Nat.choose_mul_factorial_mul_factorial (by omega)]
          exact_mod_cast hnat
      _ = ((m.factorial : K)) ^ m := by simp
  have h2 : (∏ j : Fin m, ((m + j.1).descFactorial j.1 : K)) * ((m.factorial : K)) ^ m =
      ∏ i : Fin m, ((m + i.1).factorial : K) := by
    calc (∏ j : Fin m, ((m + j.1).descFactorial j.1 : K)) * ((m.factorial : K)) ^ m
        = (∏ j : Fin m, ((m + j.1).descFactorial j.1 : K)) * ∏ _j : Fin m, (m.factorial : K) := by
          simp
      _ = ∏ j : Fin m, ((m + j.1).descFactorial j.1 : K) * (m.factorial : K) := by
          rw [← prod_mul_distrib]
      _ = ∏ i : Fin m, ((m + i.1).factorial : K) := by
          refine prod_congr rfl fun j _ ↦ ?_
          have hnat : (m + j.1).descFactorial j.1 * m.factorial = (m + j.1).factorial := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.1.factorial]
            simpa [Nat.add_sub_cancel] using
              Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j.1 m)
          exact_mod_cast hnat
  linear_combination (∏ j : Fin m, ((m + j.1).descFactorial j.1 : K)) * h1 + h2

/-- **Exact binomial Hankel determinant (`T_m` in `Theorem.Hankel.minors.exact`)**:
for `1 ≤ m ≤ n`, `(binomHankelMatrix K n m).det = (-1) ^ (m * (m - 1) / 2) * (n.choose m : K) *`
`∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)`. -/
theorem det_binomHankelMatrix {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (binomHankelMatrix K n m).det =
      (-1 : K) ^ (m * (m - 1) / 2) * (n.choose m : K) *
        ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K) := by
  rw [binomHankelMatrix_eq_diagonal_mul_invFactorialHankel_mul_diagonal_mul_pascalInv,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_pascalInv, mul_one,
    Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_invFactorialHankel 1 m]
  simp_rw [ascPochhammer_eval_sub_eq_descFactorial, ascPochhammer_eval_add_one_eq_descFactorial]
  rw [prod_factorial_div_eq_inv hm]
  have hdiag := prod_diag_binom_eq (K := K) hm hmn
  have hfac_m_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_Ico :
      (∏ k ∈ Ico 1 m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)) =
        ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K) := by
    rw [prod_range_eq_mul_Ico _ hm]
    simp
  rw [← hprod_Ico, prod_div_distrib]
  have hIco_den :
      ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((m + k).choose (m - k) : K) =
        (∏ k ∈ Ico 1 m, ((2 * k).factorial : K)) *
          ∏ k ∈ Ico 1 m, ((m + k).choose (m - k) : K) := prod_mul_distrib
  have hIco_num :
      ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((n + k).choose (n - k) : K) =
        (∏ k ∈ Ico 1 m, ((2 * k).factorial : K)) *
          ∏ k ∈ Ico 1 m, ((n + k).choose (n - k) : K) := prod_mul_distrib
  have h2k_ne : (∏ k ∈ Ico 1 m, ((2 * k).factorial : K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_den_ne : (∏ k ∈ Ico 1 m, ((m + k).choose (m - k) : K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk ↦
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by have := mem_Ico.mp hk; omega)))
  calc (∏ j : Fin m, (n.descFactorial (j.1 + 1) : K)) *
          ((-1 : K) ^ (m * (m - 1) / 2) *
            ((m.factorial : K) *
              ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((m + k).choose (m - k) : K))⁻¹) *
          (∏ j : Fin m, ((n + j.1).descFactorial j.1 : K))
      = (-1 : K) ^ (m * (m - 1) / 2) *
          ((∏ j : Fin m, (n.descFactorial (j.1 + 1) : K)) *
            (∏ j : Fin m, ((n + j.1).descFactorial j.1 : K))) *
          ((m.factorial : K) *
            ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((m + k).choose (m - k) : K))⁻¹ := by ring
    _ = (-1 : K) ^ (m * (m - 1) / 2) *
          ((m.factorial : K) * (n.choose m : K) *
            ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((n + k).choose (n - k) : K)) *
          ((m.factorial : K) *
            ∏ k ∈ Ico 1 m, ((2 * k).factorial : K) * ((m + k).choose (m - k) : K))⁻¹ := by
        rw [hdiag]
    _ = (-1 : K) ^ (m * (m - 1) / 2) * (n.choose m : K) *
          ((∏ k ∈ Ico 1 m, ((n + k).choose (n - k) : K)) /
            (∏ k ∈ Ico 1 m, ((m + k).choose (m - k) : K))) := by
        rw [hIco_num, hIco_den]
        field_simp [hfac_m_ne, h2k_ne, hm_den_ne]

/-- Concrete discrepancy witness (`Remark:Pascal`, line 768): at `n = 2, m = 2`, replacing
`diag[(n + 1)_j]` by `diag[(n)_j]` fails to equal `binomHankelMatrix ℚ 2 2`. -/
theorem remark_pascal_paper_discrepancy :
    binomHankelMatrix ℚ 2 2 ≠
      Matrix.diagonal (fun j : Fin 2 ↦
          (ascPochhammer ℚ (j.1 + 1)).eval ((2 : ℚ) - (j.1 : ℚ))) *
        invFactorialHankel ℚ 1 2 *
        Matrix.diagonal (fun j : Fin 2 ↦
          (ascPochhammer ℚ j.1).eval (2 : ℚ)) *
        pascalInv ℚ 2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [binomHankelMatrix_apply, Matrix.mul_apply, invFactorialHankel_apply, pascalInv_apply,
    ascPochhammer_succ_left, ascPochhammer_zero] at h01

end PascalAndBinomialHankel

end

end Papers.arxiv_2406_11032
