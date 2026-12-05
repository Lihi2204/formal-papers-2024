module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2406_16340.ReducedComplement

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Eigenvectors for Non-Degenerate Eigenvalues (Section 3, Theorem 1)

This module formalizes Section 3 of M. I. Krivoruchenko, *Eigenvectors in terms of reduced
complements of minor determinants* (`arXiv:2406.16340v1`), together with the shared characteristic
matrix, algebraic multiplicity, and reduced complement wave-function definitions used throughout
the rest of the paper.

## Main declarations

* `charMat`: the characteristic matrix $\mathbf{C}(\lambda) = \lambda \mathbf{I} - \mathbf{H}$.
* `algMult`: the algebraic multiplicity $\mu_{\mathbf{H}}(\lambda)$ of $\lambda$ as a root of
  `H.charpoly`.
* `psiTensor`: the order-$(r, s)$ reduced complement tensor
  $\psi_{i_1 \ldots i_r}^{j_1 \ldots j_r}(s, \lambda) =
  (\underset{s}{\det}\,\mathbf{C}(\lambda))_{i_1 \ldots i_r}^{j_1 \ldots j_r}$
  (Eq. `\label{define wf adj tensor}`).
* `psiMat`: the order-one reduced complement matrix $\psi_i^j(s, \lambda)$, coinciding with
  $(\mathrm{adj}\,\mathbf{C}(\lambda))_i^j$ at $s = 1$ (Eq. `\label{eigenv}`).
* `algMult_eq_card_eigenvalues`, `rank_charMat_eq_card_sub_algMult`: spectral multiplicity and
  rank bridges for Hermitian matrices via `Matrix.IsHermitian.eigenvectorUnitary`.
* `adjugate_rank_le_one_of_det_eq_zero`, `psiMat_one_rank_eq_one`: Prasolov's rank bound
  $\mathrm{rank}(\mathrm{adj}\,\mathbf{A}) \le 1$ for degenerate matrices and exact rank `1` of
  $\psi(1, \lambda_{\mathfrak{d}})$ for non-degenerate eigenvalues (Section 3, L336–342).
* `psiMat_diagonal_eigenvalues_one_apply`, `psiMat_one_eq`: diagonal-frame and initial-frame
  representations of $\psi_i^j(1, \lambda_{\mathfrak{d}})$ (Eq. `\label{eigen vec equiv}`).
* `sum_star_psiMat_one_mul_psiMat_one`: Hermitian inner product of columns of
  $\psi(1, \lambda_{\mathfrak{b}})$ and $\psi(1, \lambda_{\mathfrak{d}})$ (Section 3, L364–372).
* `theorem1_nondegenerate_eigenvectors`: Theorem 1 (Section 3, L379–388) with the sharp
  non-vanishing column condition $U_{\mathfrak{d}}^i \ne 0$.
* `theorem1_vanishing_column_counterexample`: counterexample on $\mathrm{diag}(1, 2)$ showing
  that a column with $U_{\mathfrak{d}}^i = 0$ vanishes identically.

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 1 Eq. `\label{eq}`; Section 2 Eq. `\label{eigenv}`, L280–308;
  Section 3 L313–388 (Eq. `\label{eigen vec equiv}`, Theorem 1);
  Section 4 Eq. `\label{define wf adj tensor}`.

## Formalization notes

* Section 3, L373 and Theorem 1 (L385–387) of `arXiv:2406.16340v1` state that every column
  $i \in \Sigma_n$ of $\psi_i^j(1, \lambda_{\mathfrak{d}})$ has positive norm and can be selected
  as an eigenvector and normalized to unity. From Eq. `\label{eigen vec equiv}`, column $i$
  vanishes identically whenever $U_{\mathfrak{d}}^i = 0$. Since
  $\sum_{i} |U_{\mathfrak{d}}^i|^2 = 1$, at least one non-vanishing column always exists, and
  every column with $U_{\mathfrak{d}}^i \ne 0$ is a nonzero eigenvector normalizable to unity;
  see `theorem1_nondegenerate_eigenvectors` and `theorem1_vanishing_column_counterexample`.
-/

namespace Papers.arxiv_2406_16340

open Matrix Finset Polynomial

private lemma genKronecker_fin_one {ι : Type*} [DecidableEq ι] (a b : ι) :
    genKronecker ![a] ![b] = if a = b then 1 else 0 := by
  rw [genKronecker_def, Matrix.det_fin_one]
  simp [Matrix.of_apply]

private lemma image_fin_one_singleton {ι : Type*} [DecidableEq ι] (b : ι) :
    (Finset.univ : Finset (Fin 1)).image ![b] = {b} := by
  ext x
  simp

private lemma hermitian_eigenvectors_orthogonal {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ ν : ℝ} (hμν : μ ≠ ν) {v w : ι → ℂ}
    (hv : H *ᵥ v = (μ : ℂ) • v) (hw : H *ᵥ w = (ν : ℂ) • w) :
    ∑ j : ι, star (v j) * w j = 0 := by
  have h1 : ∑ j : ι, star ((H *ᵥ v) j) * w j = (μ : ℂ) * ∑ j : ι, star (v j) * w j := by
    simp only [hv, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : ι, star (v j) * (H *ᵥ w) j = (ν : ℂ) * ∑ j : ι, star (v j) * w j := by
    simp only [hw, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
  have heq : ∑ j : ι, star ((H *ᵥ v) j) * w j = ∑ j : ι, star (v j) * (H *ᵥ w) j := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk : star (H k j) = H j k := congrFun (congrFun hH j) k
    rw [hjk]; ring
  have hsub : ((μ : ℂ) - (ν : ℂ)) * ∑ j : ι, star (v j) * w j = 0 := by
    linear_combination h1.symm.trans (heq.trans h2)
  have hne : (μ : ℂ) - (ν : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hμν)
  exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_star_mul_self]

private lemma unitary_col_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (d : ι) :
    ∑ i : ι, ‖(U : Matrix ι ι ℂ) i d‖ ^ 2 = 1 := by
  have hmul : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hdd := congrFun (congrFun hmul d) d
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hdd
  have hre : ∑ i : ι, ((‖(U : Matrix ι ι ℂ) i d‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    simpa only [complex_star_mul_self] using hdd
  exact_mod_cast hre

private lemma unitary_col_exists_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (d : ι) :
    ∃ i : ι, (U : Matrix ι ι ℂ) i d ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum := unitary_col_sum_norm_sq U d
  simp [hall] at hsum

private lemma prod_real_sub_star {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    star (∏ c ∈ s, ((x : ℂ) - (f c : ℂ))) = ∏ c ∈ s, ((x : ℂ) - (f c : ℂ)) := by
  rw [star_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp

public section

/-! ### Shared definitions: characteristic matrix, algebraic multiplicity, and $\psi$ tensors -/

/-- The characteristic matrix $\mathbf{C}(\lambda) = \lambda \mathbf{I} - \mathbf{H}$ of a square
matrix `H` at scalar `lam` (Section 1, Eq. `\label{eq}`). -/
def charMat {ι R : Type*} [DecidableEq ι] [CommRing R] (H : Matrix ι ι R) (lam : R) :
    Matrix ι ι R :=
  lam • 1 - H

/-- Definitional expansion of `charMat`. -/
theorem charMat_def {ι R : Type*} [DecidableEq ι] [CommRing R] (H : Matrix ι ι R) (lam : R) :
    charMat H lam = lam • 1 - H := by
  unfold charMat; rfl

/-- Entrywise formula for `charMat`. -/
@[simp]
theorem charMat_apply {ι R : Type*} [DecidableEq ι] [CommRing R] (H : Matrix ι ι R) (lam : R)
    (j i : ι) :
    charMat H lam j i = (if j = i then lam else 0) - H j i := by
  rw [charMat_def]
  simp [Matrix.one_apply]

/-- The characteristic matrix of a Hermitian matrix at a real scalar is Hermitian
(Section 2, L171). -/
theorem charMat_isHermitian {ι : Type*} [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (lam : ℝ) :
    (charMat H (lam : ℂ)).IsHermitian := by
  ext j i
  have hji : star (H i j) = H j i := congrFun (congrFun hH j) i
  by_cases h : j = i
  · subst h; simp [Matrix.conjTranspose_apply, hji]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h, hji]

/-- Similarity covariance of `charMat` under conjugation by an invertible matrix
`U : (Matrix ι ι R)ˣ`. -/
theorem charMat_conj_unit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) (lam : R) :
    charMat ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) lam =
      (U : Matrix ι ι R) * charMat H lam * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by
  simp only [charMat_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Units.mul_inv]

/-- The characteristic matrix of a diagonal matrix is diagonal (Section 2, L289). -/
theorem charMat_diagonal {ι R : Type*} [DecidableEq ι] [CommRing R] (d : ι → R) (lam : R) :
    charMat (Matrix.diagonal d) lam = Matrix.diagonal (fun c ↦ lam - d c) := by
  ext j i
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **Section 2, L168**: Eigenvectors of `H` at eigenvalue `lam` coincide with kernel vectors of
`charMat H lam`. -/
theorem charMat_mulVec_eq_zero_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (lam : R) (v : ι → R) :
    charMat H lam *ᵥ v = 0 ↔ H *ᵥ v = lam • v := by
  rw [charMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm]

/-- The determinant of `charMat H lam` equals `H.charpoly.eval lam`. -/
theorem charMat_det_eq_eval_charpoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (lam : R) :
    (charMat H lam).det = H.charpoly.eval lam := by
  rw [Matrix.eval_charpoly, charMat_def]
  congr 1
  ext j i
  by_cases h : j = i
  · subst h; simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, h]

/-- The algebraic multiplicity $\mu_{\mathbf{H}}(\lambda)$ of `lam` as an eigenvalue of `H`,
defined as the root multiplicity of `lam` in `H.charpoly` (Section 2, L205). -/
noncomputable def algMult {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (lam : R) : ℕ :=
  H.charpoly.rootMultiplicity lam

/-- Definitional expansion of `algMult`. -/
theorem algMult_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (lam : R) :
    algMult H lam = H.charpoly.rootMultiplicity lam := by
  unfold algMult; rfl

/-- **Section 4, Eq. `\label{define wf adj tensor}`**: The reduced complement tensor
$\psi_{i_1 \ldots i_r}^{j_1 \ldots j_r}(s, \lambda) =
(\underset{s}{\det}\,\mathbf{C}(\lambda))_{i_1 \ldots i_r}^{j_1 \ldots j_r}$ of order $(r, s)$
associated to the characteristic matrix $\mathbf{C}(\lambda) = \lambda \mathbf{I} - \mathbf{H}$. -/
def psiTensor {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (H : Matrix ι ι R) (s : ℕ) (lam : R) {r : ℕ} (j i : Fin r → ι) : R :=
  reducedComplement (charMat H lam) s j i

/-- Definitional expansion of `psiTensor`. -/
theorem psiTensor_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (H : Matrix ι ι R) (s : ℕ) (lam : R) {r : ℕ} (j i : Fin r → ι) :
    psiTensor H s lam j i = reducedComplement (charMat H lam) s j i := by
  unfold psiTensor; rfl

/-- Similarity covariance transforming `psiTensor` from the conjugated frame back to `H`. -/
theorem psiTensor_conj_unit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (U : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ Fintype.card ι)
    (lam : R) (a b : Fin r → ι) :
    ∑ j : Fin r → ι, ∑ i : Fin r → ι,
      (∏ k : Fin r, ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) (a k) (j k)) *
      psiTensor ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam j i *
      (∏ k : Fin r, (U : Matrix ι ι R) (i k) (b k)) =
    psiTensor H s lam a b := by
  simp only [psiTensor_def, charMat_conj_unit]
  exact reducedComplement_conj_unit U (charMat H lam) hrs hs a b

/-- Reciprocal similarity covariance expressing `psiTensor` of $U H U^{-1}$ in terms of `H`. -/
theorem psiTensor_conj_unit_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (U : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) {r s : ℕ} (hrs : r ≤ s)
    (hs : s ≤ Fintype.card ι) (lam : R) (j i : Fin r → ι) :
    psiTensor ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam j i =
      ∑ a : Fin r → ι, ∑ b : Fin r → ι,
        (∏ k : Fin r, (U : Matrix ι ι R) (j k) (a k)) *
        psiTensor H s lam a b *
        (∏ k : Fin r, ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) (b k) (i k)) := by
  simp only [psiTensor_def, charMat_conj_unit]
  exact reducedComplement_conj_unit_eq U (charMat H lam) hrs hs j i

/-- **Section 2, Eq. `\label{eigenv}` & Section 3**: The order-one reduced complement matrix
$\psi_i^j(s, \lambda) = (\underset{s}{\det}\,\mathbf{C}(\lambda))_i^j$. At $s = 1$ (for
nonempty `ι`), this coincides with `(charMat H lam).adjugate`. -/
def psiMat {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (H : Matrix ι ι R) (s : ℕ) (lam : R) : Matrix ι ι R :=
  fun j i ↦ reducedComplement (charMat H lam) s ![j] ![i]

/-- Definitional expansion of `psiMat`. -/
theorem psiMat_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (H : Matrix ι ι R) (s : ℕ) (lam : R) :
    psiMat H s lam = fun j i ↦ reducedComplement (charMat H lam) s ![j] ![i] := by
  unfold psiMat; rfl

/-- Entrywise evaluation of `psiMat`. -/
theorem psiMat_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (H : Matrix ι ι R) (s : ℕ) (lam : R) (j i : ι) :
    psiMat H s lam j i = reducedComplement (charMat H lam) s ![j] ![i] := by
  unfold psiMat; rfl

/-- `psiMat` is the $r = 1$ specialization of `psiTensor`. -/
theorem psiMat_eq_psiTensor {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (H : Matrix ι ι R) (s : ℕ) (lam : R) (j i : ι) :
    psiMat H s lam j i = psiTensor H s lam ![j] ![i] := by
  unfold psiMat psiTensor; rfl

/-- **Section 2, Eq. `\label{eigenv}`**: At $s = 1$, `psiMat H 1 lam` equals the adjugate of the
characteristic matrix `charMat H lam`. -/
theorem psiMat_one_eq_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (H : Matrix ι ι R) (lam : R) :
    psiMat H 1 lam = (charMat H lam).adjugate := by
  ext j i
  rw [psiMat_apply, reducedComplement_one_one_eq_adjugate]

/-- Contraction of `charMat H lam` with `psiMat H 1 lam` equals `(charMat H lam).det • 1`. -/
theorem charMat_mul_psiMat_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (H : Matrix ι ι R) (lam : R) :
    charMat H lam * psiMat H 1 lam = (charMat H lam).det • 1 := by
  rw [psiMat_one_eq_adjugate, Matrix.mul_adjugate]

/-- Similarity covariance of `psiMat` under conjugation by `U : (Matrix ι ι R)ˣ`
(Section 3, L326). -/
theorem psiMat_conj_unit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (U : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Fintype.card ι)
    (lam : R) :
    ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *
        psiMat ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam *
        (U : Matrix ι ι R) =
      psiMat H s lam := by
  ext a b
  have h := psiTensor_conj_unit U H hs1 hs lam ![a] ![b]
  rw [← psiMat_eq_psiTensor] at h
  rw [← h]
  let e : ι ≃ (Fin 1 → ι) := (Equiv.funUnique (Fin 1) ι).symm
  have hconst : ∀ x : ι, e x = ![x] := fun x ↦ by
    ext k; fin_cases k; rfl
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  simp only [hconst, Fin.prod_univ_one, Matrix.cons_val_zero, psiMat_eq_psiTensor]

/-- Reciprocal similarity covariance expressing `psiMat` of $U H U^{-1}$ in terms of `psiMat H`. -/
theorem psiMat_conj_unit_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (U : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Fintype.card ι)
    (lam : R) :
    psiMat ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam =
      (U : Matrix ι ι R) * psiMat H s lam * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by
  have h := psiMat_conj_unit U H hs1 hs lam
  calc
    psiMat ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam
      = ((U : Matrix ι ι R) * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) *
          psiMat ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam *
          ((U : Matrix ι ι R) * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) := by
          simp
    _ = (U : Matrix ι ι R) *
          (((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *
            psiMat ((U : Matrix ι ι R) * H * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s lam *
            (U : Matrix ι ι R)) *
          ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι R) * psiMat H s lam * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by
          rw [h]

/-! ### Unitary diagonalization and Hermitian spectral bridges -/

/-- Characteristic matrix of a unitarily diagonalized matrix (Section 2, L287–290). -/
theorem charMat_eq_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (U : Matrix.unitaryGroup ι ℂ) (eigs : ι → ℝ)
    (hdiag : H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (eigs c : ℂ)) *
      star (U : Matrix ι ι ℂ)) (lam : ℂ) :
    charMat H lam =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ lam - (eigs c : ℂ)) *
        star (U : Matrix ι ι ℂ) := by
  rw [hdiag, ← charMat_diagonal (fun c ↦ (eigs c : ℂ)) lam]
  exact charMat_conj_unit (Unitary.toUnits U) (Matrix.diagonal (fun c ↦ (eigs c : ℂ))) lam

/-- Characteristic polynomial of a unitarily diagonalized matrix. -/
theorem charpoly_eq_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (U : Matrix.unitaryGroup ι ℂ) (eigs : ι → ℝ)
    (hdiag : H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (eigs c : ℂ)) *
      star (U : Matrix ι ι ℂ)) :
    H.charpoly = ∏ c : ι, (Polynomial.X - Polynomial.C (eigs c : ℂ)) := by
  rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.charpoly_diagonal]

/-- Algebraic multiplicity equals the cardinality of the eigenvalue fiber for any unitary
diagonalization. -/
theorem algMult_eq_card_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (U : Matrix.unitaryGroup ι ℂ) (eigs : ι → ℝ)
    (hdiag : H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (eigs c : ℂ)) *
      star (U : Matrix ι ι ℂ)) (lam : ℝ) :
    algMult H (lam : ℂ) = (Finset.univ.filter fun c : ι ↦ eigs c = lam).card := by
  rw [algMult_def, ← Polynomial.count_roots, charpoly_eq_of_unitary_diag U eigs hdiag,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun c _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  have hbind : (Finset.univ.val.bind fun c : ι ↦ {(eigs c : ℂ)}) =
      Finset.univ.val.map (fun c : ι ↦ (eigs c : ℂ)) := by
    simp [Multiset.bind_singleton]
  rw [hbind, Multiset.count_map]
  simp only [Complex.ofReal_inj]
  change (Multiset.filter (fun c : ι ↦ lam = eigs c) Finset.univ.val).card =
    (Multiset.filter (fun c : ι ↦ eigs c = lam) Finset.univ.val).card
  congr 1
  exact Multiset.filter_congr fun c _ ↦ eq_comm

/-- Non-degeneracy (`algMult = 1`) for an eigenvalue `eigs d` in a unitary diagonalization is
equivalent to uniqueness of the index `d`. -/
theorem algMult_eq_one_iff_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (U : Matrix.unitaryGroup ι ℂ) (eigs : ι → ℝ)
    (hdiag : H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (eigs c : ℂ)) *
      star (U : Matrix ι ι ℂ)) (d : ι) :
    algMult H (eigs d : ℂ) = 1 ↔ ∀ c : ι, eigs c = eigs d → c = d := by
  rw [algMult_eq_card_of_unitary_diag U eigs hdiag (eigs d)]
  have hd : d ∈ Finset.univ.filter (fun c : ι ↦ eigs c = eigs d) := by simp
  constructor
  · intro hcard c hc
    have hc_mem : c ∈ Finset.univ.filter (fun c : ι ↦ eigs c = eigs d) := by simp [hc]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    rw [hx, Finset.mem_singleton] at hd hc_mem
    exact hc_mem.trans hd.symm
  · intro hall
    have hsing : (Finset.univ.filter fun c : ι ↦ eigs c = eigs d) = {d} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hall c, fun h ↦ h ▸ rfl⟩
    rw [hsing, Finset.card_singleton]

/-- Unitary diagonalization of a Hermitian matrix via `Matrix.IsHermitian.eigenvectorUnitary`
(Section 2, L283). -/
theorem isHermitian_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hcomp : (RCLike.ofReal ∘ hH.eigenvalues : ι → ℂ) = fun c ↦ (hH.eigenvalues c : ℂ) := by
    ext c; simp
  rw [hcomp] at h
  exact h

/-- Unitary diagonalization of the characteristic matrix `charMat H lam` for a Hermitian matrix
`H` (Section 2, L287–290). -/
theorem isHermitian_charMat_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (lam : ℂ) :
    charMat H lam =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun c ↦ lam - (hH.eigenvalues c : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
  charMat_eq_of_unitary_diag hH.eigenvectorUnitary hH.eigenvalues (isHermitian_spectral_eq hH) lam

/-- For a Hermitian matrix `H`, the algebraic multiplicity of a real scalar `lam` equals the
number of eigenvalue indices `c` with `hH.eigenvalues c = lam`. -/
theorem algMult_eq_card_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (lam : ℝ) :
    algMult H (lam : ℂ) = (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c = lam).card :=
  algMult_eq_card_of_unitary_diag hH.eigenvectorUnitary hH.eigenvalues
    (isHermitian_spectral_eq hH) lam

/-- Non-degeneracy (`algMult H (hH.eigenvalues d : ℂ) = 1`) holds if and only if `d` is the unique
index attaining `hH.eigenvalues d`. -/
theorem algMult_eigenvalue_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) :
    algMult H (hH.eigenvalues d : ℂ) = 1 ↔ ∀ c : ι, hH.eigenvalues c = hH.eigenvalues d → c = d :=
  algMult_eq_one_iff_of_unitary_diag hH.eigenvectorUnitary hH.eigenvalues
    (isHermitian_spectral_eq hH) d

/-- **Section 3, L322**: For a Hermitian matrix `H` and real `lam`, the rank of `charMat H lam`
equals `Fintype.card ι - algMult H lam`. In particular, non-degenerate eigenvalues correspond to
$\mathrm{rank}(\mathbf{C}(\lambda_{\mathfrak{d}})) = n - 1$. -/
theorem rank_charMat_eq_card_sub_algMult {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    (charMat H (lam : ℂ)).rank = Fintype.card ι - algMult H (lam : ℂ) := by
  have hrank :
      (charMat H (lam : ℂ)).rank =
        (Matrix.diagonal (fun c : ι ↦ (lam : ℂ) - (hH.eigenvalues c : ℂ))).rank := by
    rw [isHermitian_charMat_eq hH (lam : ℂ)]
    have hU : IsUnit (hH.eigenvectorUnitary : Matrix ι ι ℂ) := Unitary.isUnit_coe
    have hUs : IsUnit (star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) :=
      (Unitary.toUnits hH.eigenvectorUnitary)⁻¹.isUnit
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUs),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hU)]
  rw [hrank, Matrix.rank_diagonal, algMult_eq_card_eigenvalues hH lam]
  have hcard : Fintype.card {c : ι // (lam : ℂ) - (hH.eigenvalues c : ℂ) ≠ 0} =
      (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c ≠ lam).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [sub_eq_zero, Complex.ofReal_inj, eq_comm]
  rw [hcard]
  have hpart :
      (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c = lam).card +
        (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c ≠ lam).card =
      Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      ← Finset.filter_or]
    simp [em]
  omega

/-! ### Section 3: Diagonal-frame and initial-frame representations of $\psi_i^j(1, \lambda)$ -/

/-- **Section 3, L325–332**: Exact formula for `psiMat (Matrix.diagonal eigs) 1 (eigs d)` in the
diagonal coordinate system:
$\psi_{\mathfrak{b}}^{\mathfrak{a}}(1, \lambda_{\mathfrak{d}}) =
\delta_{\mathfrak{b}}^{\mathfrak{a}} \prod_{\mathfrak{c} \ne \mathfrak{b}}
(\lambda_{\mathfrak{d}} - \lambda_{\mathfrak{c}})$. -/
theorem psiMat_diagonal_one_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (eigs : ι → R) (d a b : ι) :
    psiMat (Matrix.diagonal eigs) 1 (eigs d) a b =
      if a = b then ∏ c ∈ Finset.univ.erase b, (eigs d - eigs c) else 0 := by
  rw [psiMat_apply, charMat_diagonal, reducedComplement_diagonal_self, genKronecker_fin_one,
    image_fin_one_singleton, Finset.sdiff_singleton_eq_erase]
  split_ifs <;> simp

/-- **Section 3, L331–339**: When `d` is the unique index with eigenvalue `eigs d`, the diagonal
frame matrix `psiMat (Matrix.diagonal eigs) 1 (eigs d)` is supported exclusively at `(d, d)`. -/
theorem psiMat_diagonal_one_apply_of_unique {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (eigs : ι → R) (d : ι) (huniq : ∀ c : ι, eigs c = eigs d → c = d)
    (a b : ι) :
    psiMat (Matrix.diagonal eigs) 1 (eigs d) a b =
      if a = d ∧ b = d then ∏ c ∈ Finset.univ.erase d, (eigs d - eigs c) else 0 := by
  rw [psiMat_diagonal_one_apply]
  by_cases hbd : b = d
  · subst hbd; simp
  · have hprod : ∏ c ∈ Finset.univ.erase b, (eigs d - eigs c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hbd, Finset.mem_univ d⟩) (sub_self _)
    simp [hbd, hprod]

/-- **Section 3, L331–339**: For a non-degenerate eigenvalue `hH.eigenvalues d` of a Hermitian
matrix `H`, the diagonal-frame adjugate matrix has its sole nonzero entry at `(d, d)`. -/
theorem psiMat_diagonal_eigenvalues_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) (a b : ι) :
    psiMat (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) 1 (hH.eigenvalues d : ℂ) a b =
      if a = d ∧ b = d then
        ∏ c ∈ Finset.univ.erase d, ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
      else 0 := by
  have huniq : ∀ c : ι, (hH.eigenvalues c : ℂ) = (hH.eigenvalues d : ℂ) → c = d := fun c hc ↦
    (algMult_eigenvalue_eq_one_iff hH d).mp hmult c (Complex.ofReal_injective hc)
  exact psiMat_diagonal_one_apply_of_unique (fun c ↦ (hH.eigenvalues c : ℂ)) d huniq a b

/-- The `(d, d)` entry of the diagonal-frame adjugate matrix is nonzero for any non-degenerate
eigenvalue `hH.eigenvalues d`. -/
theorem psiMat_diagonal_eigenvalues_one_self_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) :
    psiMat (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) 1 (hH.eigenvalues d : ℂ) d d ≠ 0 := by
  rw [psiMat_diagonal_eigenvalues_one_apply hH d hmult]
  simp only [and_self, ↓reduceIte]
  refine Finset.prod_ne_zero_iff.mpr fun c hc ↦ ?_
  have hne : c ≠ d := (Finset.mem_erase.mp hc).1
  exact sub_ne_zero.mpr fun heq ↦
    hne ((algMult_eigenvalue_eq_one_iff hH d).mp hmult c (Complex.ofReal_injective heq.symm))

/-- **Section 3, L340–341** (`[Prasolov:1994]`): Over any field `K`, a degenerate square matrix
`A : Matrix ι ι K` (`A.det = 0`) satisfies `A.adjugate.rank ≤ 1`. -/
theorem adjugate_rank_le_one_of_det_eq_zero {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hdet : A.det = 0) :
    A.adjugate.rank ≤ 1 := by
  have hlt : A.rank < Fintype.card ι := Matrix.det_eq_zero_iff_rank_lt_card.mp hdet
  rw [Matrix.rank_adjugate]
  split_ifs <;> omega

/-- **Section 3, L336–342**: For a non-degenerate eigenvalue `hH.eigenvalues d`
($\mu_{\mathbf{H}}(\lambda_{\mathfrak{d}}) = 1$) of a Hermitian matrix `H`, the order-one
reduced complement matrix $\psi(1, \lambda_{\mathfrak{d}}) =
\mathrm{adj}\,\mathbf{C}(\lambda_{\mathfrak{d}})$ has rank `1`. -/
theorem psiMat_one_rank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) :
    (psiMat H 1 (hH.eigenvalues d : ℂ)).rank = 1 := by
  have : Nonempty ι := ⟨d⟩
  have hrank : (charMat H (hH.eigenvalues d : ℂ)).rank + 1 = Fintype.card ι := by
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    rw [rank_charMat_eq_card_sub_algMult hH, hmult]
    omega
  rw [psiMat_one_eq_adjugate]
  exact Matrix.rank_adjugate_eq_one_of_rank_add_one_eq_card hrank

/-- **Section 3, Eq. `\label{eigen vec equiv}` (general unitary diagonalization)**:
$\psi_i^j(1, \lambda_{\mathfrak{d}}) = U_{\mathfrak{d}}^j U_i^{\mathfrak{d}}
\prod_{\mathfrak{c} \ne \mathfrak{d}} (\lambda_{\mathfrak{d}} - \lambda_{\mathfrak{c}})$. -/
theorem psiMat_one_eq_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (U : Matrix.unitaryGroup ι ℂ) (eigs : ι → ℝ)
    (hdiag : H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (eigs c : ℂ)) *
      star (U : Matrix ι ι ℂ)) (d : ι) (hmult : algMult H (eigs d : ℂ) = 1) (j i : ι) :
    psiMat H 1 (eigs d : ℂ) j i =
      (U : Matrix ι ι ℂ) j d * star ((U : Matrix ι ι ℂ) i d) *
        ∏ c ∈ Finset.univ.erase d, ((eigs d : ℂ) - (eigs c : ℂ)) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨d⟩
  have hU1 : ((Unitary.toUnits U : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) := rfl
  have hU2 : (((Unitary.toUnits U)⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
      star (U : Matrix ι ι ℂ) := rfl
  have hconj := psiMat_conj_unit_eq (Unitary.toUnits U)
    (Matrix.diagonal (fun c ↦ (eigs c : ℂ))) le_rfl hcard (eigs d : ℂ)
  rw [hU1, hU2, ← hdiag] at hconj
  have huniq : ∀ c : ι, (eigs c : ℂ) = (eigs d : ℂ) → c = d := fun c hc ↦
    (algMult_eq_one_iff_of_unitary_diag U eigs hdiag d).mp hmult c (Complex.ofReal_injective hc)
  have hji := congrFun (congrFun hconj j) i
  rw [hji]
  simp only [Matrix.mul_apply, Matrix.star_apply,
    psiMat_diagonal_one_apply_of_unique (fun c ↦ (eigs c : ℂ)) d huniq]
  have hsum :
      ∑ x : ι, (∑ y : ι, (U : Matrix ι ι ℂ) j y *
          if y = d ∧ x = d then ∏ c ∈ Finset.univ.erase d, ((eigs d : ℂ) - (eigs c : ℂ))
          else 0) * star ((U : Matrix ι ι ℂ) i x) =
      ∑ a : ι, ∑ b : ι,
        if a = d ∧ b = d then
          (U : Matrix ι ι ℂ) j a *
            (∏ c ∈ Finset.univ.erase d, ((eigs d : ℂ) - (eigs c : ℂ))) *
            star ((U : Matrix ι ι ℂ) i b)
        else 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  have hinner : ∀ a : ι,
      ∑ b : ι, (if a = d ∧ b = d then
          (U : Matrix ι ι ℂ) j a * (∏ c ∈ Finset.univ.erase d, ((eigs d : ℂ) - (eigs c : ℂ))) *
            star ((U : Matrix ι ι ℂ) i b)
        else 0) =
      if a = d then
        (U : Matrix ι ι ℂ) j d * (∏ c ∈ Finset.univ.erase d, ((eigs d : ℂ) - (eigs c : ℂ))) *
          star ((U : Matrix ι ι ℂ) i d)
      else 0 := fun a ↦ by
    by_cases ha : a = d
    · subst ha; simp
    · simp [ha]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **Section 3, Eq. `\label{eigen vec equiv}`**: Initial-frame formula for
$\psi_i^j(1, \lambda_{\mathfrak{d}})$ in terms of `hH.eigenvectorUnitary`. -/
theorem psiMat_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) (j i : ι) :
    psiMat H 1 (hH.eigenvalues d : ℂ) j i =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) j d *
        star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i d) *
        ∏ c ∈ Finset.univ.erase d, ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) :=
  psiMat_one_eq_of_unitary_diag hH.eigenvectorUnitary hH.eigenvalues (isHermitian_spectral_eq hH)
    d hmult j i

/-- Every column `i` of `psiMat H 1 (hH.eigenvalues d : ℂ)` satisfies the eigenvalue equation
$\mathbf{H} v = \lambda_{\mathfrak{d}} v$. -/
theorem mulVec_psiMat_one_col {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d i : ι) :
    H *ᵥ (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i) =
      (hH.eigenvalues d : ℂ) • (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i) := by
  have : Nonempty ι := ⟨d⟩
  rw [← charMat_mulVec_eq_zero_iff]
  have hdet : (charMat H (hH.eigenvalues d : ℂ)).det = 0 := by
    rw [charMat_det_eq_eval_charpoly, hH.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp)
  ext j
  have hmul := congrFun (congrFun (charMat_mul_psiMat_one H (hH.eigenvalues d : ℂ)) j) i
  simp only [Matrix.mul_apply, hdet, zero_smul, Matrix.zero_apply] at hmul
  simpa [Matrix.mulVec, dotProduct] using hmul

/-- **Section 3, L355–359**: Any two columns of `psiMat H 1 (hH.eigenvalues d : ℂ)` are mutually
parallel (zero $2 \times 2$ minor / parallelogram area). -/
theorem psiMat_one_cols_parallel {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1)
    (i₁ i₂ j k : ι) :
    psiMat H 1 (hH.eigenvalues d : ℂ) j i₁ * psiMat H 1 (hH.eigenvalues d : ℂ) k i₂ -
      psiMat H 1 (hH.eigenvalues d : ℂ) k i₁ * psiMat H 1 (hH.eigenvalues d : ℂ) j i₂ = 0 := by
  simp only [psiMat_one_eq hH d hmult]
  ring

/-- **Section 3, L364–372**: Hermitian inner product between column `i` of
$\psi(1, \lambda_{\mathfrak{b}})$ and column `k` of $\psi(1, \lambda_{\mathfrak{d}})$ for two
non-degenerate eigenvalues $\lambda_{\mathfrak{b}}, \lambda_{\mathfrak{d}}$. -/
theorem sum_star_psiMat_one_mul_psiMat_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (b d : ι)
    (hb : algMult H (hH.eigenvalues b : ℂ) = 1) (hd : algMult H (hH.eigenvalues d : ℂ) = 1)
    (i k : ι) :
    ∑ j : ι, star (psiMat H 1 (hH.eigenvalues b : ℂ) j i) *
        psiMat H 1 (hH.eigenvalues d : ℂ) j k =
      (if b = d then 1 else 0) *
        ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i b *
          star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) k d)) *
        (∏ c ∈ Finset.univ.erase b,
          ((hH.eigenvalues b : ℂ) - (hH.eigenvalues c : ℂ))) ^ 2 := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set Pb : ℂ := ∏ c ∈ Finset.univ.erase b, ((hH.eigenvalues b : ℂ) - (hH.eigenvalues c : ℂ))
  set Pd : ℂ := ∏ c ∈ Finset.univ.erase d, ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
  have hPb_star : star Pb = Pb := prod_real_sub_star _ hH.eigenvalues (hH.eigenvalues b)
  have hterm : ∀ j : ι,
      star (psiMat H 1 (hH.eigenvalues b : ℂ) j i) *
        psiMat H 1 (hH.eigenvalues d : ℂ) j k =
      (star (U j b) * U j d) * (U i b * star (U k d) * (Pb * Pd)) := fun j ↦ by
    have h1 : psiMat H 1 (hH.eigenvalues b : ℂ) j i = U j b * star (U i b) * Pb :=
      psiMat_one_eq hH b hb j i
    have h2 : psiMat H 1 (hH.eigenvalues d : ℂ) j k = U j d * star (U k d) * Pd :=
      psiMat_one_eq hH d hd j k
    rw [h1, h2]
    simp only [star_mul, star_star, hPb_star]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have horth : ∑ j : ι, star (U j b) * U j d = if b = d then 1 else 0 := by
    have hmul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hbd := congrFun (congrFun hmul b) d
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hbd
  rw [horth]
  by_cases hbd : b = d
  · subst hbd; simp only [↓reduceIte, one_mul]; ring
  · simp [hbd]

/-- Exact squared Euclidean norm of column `i` of `psiMat H 1 (hH.eigenvalues d : ℂ)`. -/
theorem sum_norm_sq_psiMat_one_col {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) (i : ι) :
    ∑ j : ι, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 =
      ‖(hH.eigenvectorUnitary : Matrix ι ι ℂ) i d‖ ^ 2 *
        (∏ c ∈ Finset.univ.erase d, (hH.eigenvalues d - hH.eigenvalues c)) ^ 2 := by
  have h := sum_star_psiMat_one_mul_psiMat_one hH d d hmult hmult i i
  simp only [↓reduceIte, one_mul, complex_star_mul_self, complex_mul_star_self] at h
  have hcast :
      ((∑ j : ι, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 : ℝ) : ℂ) =
      ((‖(hH.eigenvectorUnitary : Matrix ι ι ℂ) i d‖ ^ 2 *
        (∏ c ∈ Finset.univ.erase d, (hH.eigenvalues d - hH.eigenvalues c)) ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢
    exact h
  exact Complex.ofReal_injective hcast

/-- Sharp non-vanishing characterization: column `i` of `psiMat H 1 (hH.eigenvalues d : ℂ)` is
nonzero if and only if `(hH.eigenvectorUnitary : Matrix ι ι ℂ) i d ≠ 0`. -/
theorem psiMat_one_col_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) (i : ι) :
    (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i) ≠ 0 ↔
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) i d ≠ 0 := by
  have hPne : ∏ c ∈ Finset.univ.erase d, (hH.eigenvalues d - hH.eigenvalues c) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun c hc ↦ ?_
    exact sub_ne_zero.mpr fun heq ↦
      (Finset.mem_erase.mp hc).1 ((algMult_eigenvalue_eq_one_iff hH d).mp hmult c heq.symm)
  have hsum := sum_norm_sq_psiMat_one_col hH d hmult i
  constructor
  · intro hv hU
    apply hv
    ext j
    rw [psiMat_one_eq hH d hmult j i, hU, star_zero, mul_zero, zero_mul]
    rfl
  · intro hU hv
    have h0 : ∑ j : ι, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 = 0 := by
      have hvj : ∀ j : ι, psiMat H 1 (hH.eigenvalues d : ℂ) j i = 0 := congrFun hv
      simp [hvj]
    rw [h0] at hsum
    have hpos : 0 < ‖(hH.eigenvectorUnitary : Matrix ι ι ℂ) i d‖ ^ 2 *
        (∏ c ∈ Finset.univ.erase d, (hH.eigenvalues d - hH.eigenvalues c)) ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hU)) (sq_pos_of_ne_zero hPne)
    linarith

/-- There always exists at least one non-vanishing column `i` of
`psiMat H 1 (hH.eigenvalues d : ℂ)`. -/
theorem exists_psiMat_one_col_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) :
    ∃ i : ι, (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i) ≠ 0 := by
  obtain ⟨i, hi⟩ := unitary_col_exists_ne_zero hH.eigenvectorUnitary d
  exact ⟨i, (psiMat_one_col_ne_zero_iff hH d hmult i).mpr hi⟩

/-- Any two non-vanishing columns `i₁`, `i₂` of `psiMat H 1 (hH.eigenvalues d : ℂ)` coincide up to
a nonzero complex scalar. -/
theorem psiMat_one_cols_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) {i₁ i₂ : ι}
    (hi₁ : (hH.eigenvectorUnitary : Matrix ι ι ℂ) i₁ d ≠ 0)
    (hi₂ : (hH.eigenvectorUnitary : Matrix ι ι ℂ) i₂ d ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₁) =
        c • (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₂) := by
  refine ⟨star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i₁ d) /
      star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i₂ d),
    div_ne_zero (star_ne_zero.mpr hi₁) (star_ne_zero.mpr hi₂), ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, psiMat_one_eq hH d hmult]
  have hs₂ : star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i₂ d) ≠ 0 := star_ne_zero.mpr hi₂
  field_simp [hs₂]

/-- After normalizing by their Euclidean norms, any two non-vanishing columns `i₁`, `i₂` of
`psiMat H 1 (hH.eigenvalues d : ℂ)` coincide up to a unit-modulus phase factor. -/
theorem psiMat_one_normalized_cols_eq_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) {i₁ i₂ : ι}
    (hi₁ : (hH.eigenvectorUnitary : Matrix ι ι ℂ) i₁ d ≠ 0)
    (hi₂ : (hH.eigenvectorUnitary : Matrix ι ι ℂ) i₂ d ≠ 0) :
    let v₁ : ι → ℂ := fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₁
    let v₂ : ι → ℂ := fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₂
    ∃ φ : ℂ, ‖φ‖ = 1 ∧
      ((Real.sqrt (∑ j, ‖v₁ j‖ ^ 2) : ℝ) : ℂ)⁻¹ • v₁ =
        φ • (((Real.sqrt (∑ j, ‖v₂ j‖ ^ 2) : ℝ) : ℂ)⁻¹ • v₂) := by
  intro v₁ v₂
  obtain ⟨c, hc, hsmul⟩ := psiMat_one_cols_eq_smul hH d hmult hi₁ hi₂
  change v₁ = c • v₂ at hsmul
  have hnorm_v₂_pos : 0 < ∑ j, ‖v₂ j‖ ^ 2 := by
    rw [sum_norm_sq_psiMat_one_col hH d hmult i₂]
    have hPne : ∏ c ∈ Finset.univ.erase d, (hH.eigenvalues d - hH.eigenvalues c) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
      exact sub_ne_zero.mpr fun heq ↦
        (Finset.mem_erase.mp hx).1 ((algMult_eigenvalue_eq_one_iff hH d).mp hmult x heq.symm)
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hi₂)) (sq_pos_of_ne_zero hPne)
  have hsqrt_v₂_pos : 0 < Real.sqrt (∑ j, ‖v₂ j‖ ^ 2) := Real.sqrt_pos.mpr hnorm_v₂_pos
  have hnorm_v₁ : ∑ j, ‖v₁ j‖ ^ 2 = ‖c‖ ^ 2 * ∑ j, ‖v₂ j‖ ^ 2 := by
    calc
      ∑ j, ‖v₁ j‖ ^ 2 = ∑ j, ‖c * v₂ j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [congrFun hsmul j]; rfl
      _ = ∑ j, ‖c‖ ^ 2 * ‖v₂ j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, mul_pow]
      _ = ‖c‖ ^ 2 * ∑ j, ‖v₂ j‖ ^ 2 := by rw [← Finset.mul_sum]
  have hsqrt_v₁ : Real.sqrt (∑ j, ‖v₁ j‖ ^ 2) = ‖c‖ * Real.sqrt (∑ j, ‖v₂ j‖ ^ 2) := by
    rw [hnorm_v₁, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
  have hcnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine ⟨c / (‖c‖ : ℂ), by simp [hcnorm], ?_⟩
  rw [hsqrt_v₁, hsmul, smul_smul, smul_smul]
  congr 1
  have h1 : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcnorm
  have h2 : (Real.sqrt (∑ j, ‖v₂ j‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_v₂_pos)
  push_cast
  field_simp [h1, h2]

/-- Columns corresponding to distinct eigenvalues of a Hermitian matrix are Hermitian-orthogonal
(Section 3, L361–374). -/
theorem psiMat_one_cols_orthogonal_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {b d : ι}
    (hbd : hH.eigenvalues b ≠ hH.eigenvalues d) (i k : ι) :
    ∑ j : ι, star (psiMat H 1 (hH.eigenvalues b : ℂ) j i) *
        psiMat H 1 (hH.eigenvalues d : ℂ) j k = 0 :=
  hermitian_eigenvectors_orthogonal hH hbd (mulVec_psiMat_one_col hH b i)
    (mulVec_psiMat_one_col hH d k)

/-- Every non-vanishing column of `psiMat H 1 (hH.eigenvalues d : ℂ)` can be normalized to unit
Hermitian norm by a positive real factor. -/
theorem psiMat_one_col_normalizable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) {i : ι}
    (hi : (hH.eigenvectorUnitary : Matrix ι ι ℂ) i d ≠ 0) :
    ∃ N : ℝ, 0 < N ∧
      ∑ j : ι, star ((N : ℂ) * psiMat H 1 (hH.eigenvalues d : ℂ) j i) *
          ((N : ℂ) * psiMat H 1 (hH.eigenvalues d : ℂ) j i) = 1 := by
  set S : ℝ := ∑ j : ι, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2
  have hSpos : 0 < S := by
    rw [show S = _ from sum_norm_sq_psiMat_one_col hH d hmult i]
    have hPne : ∏ c ∈ Finset.univ.erase d, (hH.eigenvalues d - hH.eigenvalues c) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
      exact sub_ne_zero.mpr fun heq ↦
        (Finset.mem_erase.mp hx).1 ((algMult_eigenvalue_eq_one_iff hH d).mp hmult x heq.symm)
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hi)) (sq_pos_of_ne_zero hPne)
  refine ⟨(Real.sqrt S)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hSpos), ?_⟩
  have hterm : ∀ j : ι,
      star ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) * psiMat H 1 (hH.eigenvalues d : ℂ) j i) *
          ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) * psiMat H 1 (hH.eigenvalues d : ℂ) j i) =
        ((((Real.sqrt S)⁻¹ ^ 2 : ℝ) : ℂ)) *
          ((‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    have hst : (starRingEnd ℂ) (psiMat H 1 (hH.eigenvalues d : ℂ) j i) *
        psiMat H 1 (hH.eigenvalues d : ℂ) j i =
        ((‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 : ℝ) : ℂ) :=
      complex_star_mul_self _
    calc
      (starRingEnd ℂ) (psiMat H 1 (hH.eigenvalues d : ℂ) j i) * (((Real.sqrt S)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) * psiMat H 1 (hH.eigenvalues d : ℂ) j i)
        = ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) ^ 2) *
            ((starRingEnd ℂ) (psiMat H 1 (hH.eigenvalues d : ℂ) j i) *
              psiMat H 1 (hH.eigenvalues d : ℂ) j i) := by ring
      _ = ((((Real.sqrt S)⁻¹ ^ 2 : ℝ) : ℂ)) *
            ((‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 : ℝ) : ℂ) := by
          rw [hst]; push_cast; rfl
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ j : ι, ((‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 : ℝ) : ℂ) = (S : ℂ) := by
    exact_mod_cast (rfl : ∑ j : ι, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i‖ ^ 2 = S)
  rw [hsum]
  have hreal : (Real.sqrt S)⁻¹ ^ 2 * S = 1 := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt hSpos), inv_mul_cancel₀ (ne_of_gt hSpos)]
  exact_mod_cast hreal

/-! ### Section 3, Theorem 1 (with sharp non-vanishing column qualification) -/

/-- **Section 3, Theorem 1 (L379–388, sharp version)**: Let `H` be an $n \times n$ Hermitian matrix
and $\lambda_{\mathfrak{d}}$ an eigenvalue of algebraic multiplicity
$\mu_{\mathbf{H}}(\lambda_{\mathfrak{d}}) = 1$. Then:
1. In the diagonal frame $\mathbf{H}' = \mathrm{diag}(\lambda_1, \ldots, \lambda_n)$,
   $\psi_{\mathfrak{b}}^{\mathfrak{a}}(1, \lambda_{\mathfrak{d}})$ has a unique non-vanishing
   component at $\mathfrak{a} = \mathfrak{b} = \mathfrak{d}$, and column $\mathfrak{d}$ is a
   nonzero eigenvector of $\mathbf{H}'$.
2. In the initial frame, every column $i$ of $\psi(1, \lambda_{\mathfrak{d}})$ satisfies
   $\mathbf{H} v = \lambda_{\mathfrak{d}} v$, and all columns are mutually parallel.
3. Column $i$ is nonzero if and only if $U_{\mathfrak{d}}^i \ne 0$, and at least one such
   non-vanishing column exists.
4. Any two non-vanishing columns coincide up to a nonzero scalar, and after normalization coincide
   up to a unit-modulus phase factor.
5. Columns corresponding to distinct eigenvalues are Hermitian-orthogonal, and every non-vanishing
   column can be normalized to unit Hermitian norm. -/
theorem theorem1_nondegenerate_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hmult : algMult H (hH.eigenvalues d : ℂ) = 1) :
    let H' : Matrix ι ι ℂ := Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    let lam : ℂ := (hH.eigenvalues d : ℂ)
    -- (1) Diagonal-frame unique nonzero component and eigenvector
    ((∀ a b : ι, psiMat H' 1 lam a b ≠ 0 ↔ a = d ∧ b = d) ∧
      H' *ᵥ (fun a ↦ psiMat H' 1 lam a d) = lam • (fun a ↦ psiMat H' 1 lam a d) ∧
      (fun a ↦ psiMat H' 1 lam a d) ≠ 0) ∧
    -- (2) Initial-frame columns are mutually parallel eigenvectors
    ((∀ i : ι, H *ᵥ (fun j ↦ psiMat H 1 lam j i) = lam • (fun j ↦ psiMat H 1 lam j i)) ∧
      (∀ i₁ i₂ j k : ι,
        psiMat H 1 lam j i₁ * psiMat H 1 lam k i₂ -
          psiMat H 1 lam k i₁ * psiMat H 1 lam j i₂ = 0)) ∧
    -- (3) Sharp non-vanishing characterization and existence
    ((∀ i : ι, (fun j ↦ psiMat H 1 lam j i) ≠ 0 ↔ U i d ≠ 0) ∧
      ∃ i : ι, (fun j ↦ psiMat H 1 lam j i) ≠ 0) ∧
    -- (4) Any two non-vanishing columns coincide up to a nonzero scalar and, normalized, a phase
    (∀ i₁ i₂ : ι, U i₁ d ≠ 0 → U i₂ d ≠ 0 →
      (∃ c : ℂ, c ≠ 0 ∧
        (fun j ↦ psiMat H 1 lam j i₁) = c • (fun j ↦ psiMat H 1 lam j i₂)) ∧
      (∃ φ : ℂ, ‖φ‖ = 1 ∧
        ((Real.sqrt (∑ j, ‖psiMat H 1 lam j i₁‖ ^ 2) : ℝ) : ℂ)⁻¹ •
            (fun j ↦ psiMat H 1 lam j i₁) =
          φ • (((Real.sqrt (∑ j, ‖psiMat H 1 lam j i₂‖ ^ 2) : ℝ) : ℂ)⁻¹ •
            (fun j ↦ psiMat H 1 lam j i₂)))) ∧
    -- (5) Orthogonality across distinct eigenvalues and normalizability of non-vanishing columns
    ((∀ b : ι, hH.eigenvalues b ≠ hH.eigenvalues d → ∀ i k : ι,
        ∑ j : ι, star (psiMat H 1 (hH.eigenvalues b : ℂ) j i) * psiMat H 1 lam j k = 0) ∧
      (∀ i : ι, U i d ≠ 0 → ∃ N : ℝ, 0 < N ∧
        ∑ j : ι, star ((N : ℂ) * psiMat H 1 lam j i) *
          ((N : ℂ) * psiMat H 1 lam j i) = 1)) := by
  intro H' U lam
  have hdiag_ne : psiMat H' 1 lam d d ≠ 0 :=
    psiMat_diagonal_eigenvalues_one_self_ne_zero hH d hmult
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun i ↦ mulVec_psiMat_one_col hH d i,
      psiMat_one_cols_parallel hH d hmult⟩,
    ⟨fun i ↦ psiMat_one_col_ne_zero_iff hH d hmult i,
      exists_psiMat_one_col_ne_zero hH d hmult⟩,
    fun i₁ i₂ h₁ h₂ ↦ ⟨psiMat_one_cols_eq_smul hH d hmult h₁ h₂,
      psiMat_one_normalized_cols_eq_phase hH d hmult h₁ h₂⟩,
    ⟨fun b hbd i k ↦ psiMat_one_cols_orthogonal_of_ne hH hbd i k,
      fun i hi ↦ psiMat_one_col_normalizable hH d hmult hi⟩⟩
  · intro a b
    have happ := psiMat_diagonal_eigenvalues_one_apply hH d hmult a b
    change psiMat H' 1 lam a b = _ at happ
    rw [happ]
    by_cases hab : a = d ∧ b = d
    · simp only [hab, and_self, ↓reduceIte, iff_true]
      have hdd := psiMat_diagonal_eigenvalues_one_apply hH d hmult d d
      change psiMat H' 1 lam d d = _ at hdd
      simp only [and_self, ↓reduceIte] at hdd
      rw [← hdd]
      exact hdiag_ne
    · simp [hab]
  · ext a
    have happ := psiMat_diagonal_eigenvalues_one_apply hH d hmult a d
    change psiMat H' 1 lam a d = _ at happ
    simp only [H', Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    change (hH.eigenvalues a : ℂ) * psiMat H' 1 lam a d = lam * psiMat H' 1 lam a d
    rw [happ]
    by_cases ha : a = d
    · subst ha; simp [lam]
    · simp [ha]
  · intro hzero
    exact hdiag_ne (congrFun hzero d)

/-! ### Formalization note 1: Counterexample for vanishing columns of $\psi(1, \lambda)$ -/

/-- **Formalization note 1 counterexample (`arXiv:2406.16340v1`, Section 3, L373 & Theorem 1
L385–387)**: On the genuinely Hermitian diagonal matrix $H = \mathrm{diag}(1, 2)$, the eigenvalue
$\lambda = 1$ has algebraic multiplicity $1$, yet column $i = 1$ of
$\psi(1, 1) = \mathrm{adj}(\mathbf{I} - H)$ is identically zero (so it cannot be selected as a
nonzero eigenvector or normalized to unit Hermitian norm), while column $i = 0$ is `![-1, 0] ≠ 0`,
a genuine eigenvector for $\lambda = 1$. -/
theorem theorem1_vanishing_column_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
    H.IsHermitian ∧
    algMult H (1 : ℂ) = 1 ∧
    (charMat H (1 : ℂ)).det = 0 ∧
    (∀ j : Fin 2, psiMat H 1 (1 : ℂ) j 1 = 0) ∧
    (∀ N : ℂ, ∑ j : Fin 2,
      star (N * psiMat H 1 (1 : ℂ) j 1) * (N * psiMat H 1 (1 : ℂ) j 1) = 0) ∧
    psiMat H 1 (1 : ℂ) 0 0 = -1 ∧
    (fun j : Fin 2 ↦ psiMat H 1 (1 : ℂ) j 0) ≠ 0 ∧
    H *ᵥ (fun j : Fin 2 ↦ psiMat H 1 (1 : ℂ) j 0) =
      (1 : ℂ) • (fun j : Fin 2 ↦ psiMat H 1 (1 : ℂ) j 0) := by
  intro H
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hdiag : H = ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun c : Fin 2 ↦ ((![(1 : ℝ), 2] c : ℝ) : ℂ)) *
      star ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hmult : algMult H (1 : ℂ) = 1 := by
    have hm := algMult_eq_card_of_unitary_diag (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      ![(1 : ℝ), 2] hdiag 1
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) from Complex.ofReal_one] at hm
    rw [hm]
    have hfilt : (Finset.univ.filter fun c : Fin 2 ↦ ![(1 : ℝ), 2] c = 1) = {0} := by
      ext c
      fin_cases c <;> norm_num
    rw [hfilt, Finset.card_singleton]
  have hdet : (charMat H (1 : ℂ)).det = 0 := by
    rw [charMat_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpsi : ∀ a b : Fin 2, psiMat H 1 (1 : ℂ) a b = if a = 0 ∧ b = 0 then -1 else 0 := by
    intro a b
    have h0 := psiMat_diagonal_one_apply ![(1 : ℂ), 2] 0 a b
    simp only [Matrix.cons_val_zero] at h0
    rw [show H = Matrix.diagonal ![(1 : ℂ), 2] from rfl, h0]
    fin_cases a <;> fin_cases b <;> simp [her0, her1]; norm_num
  refine ⟨hH, hmult, hdet, fun j ↦ by simp [hpsi], fun N ↦ by simp [hpsi],
    by simp [hpsi], fun h0 ↦ by have := congrFun h0 0; simp [hpsi] at this, ?_⟩
  ext j
  fin_cases j <;> simp [H, Matrix.mulVec, dotProduct, hpsi]

end

end Papers.arxiv_2406_16340
