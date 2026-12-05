module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Ignacio Zurrián, "The
   Pascal matrix, commuting tridiagonal operators and Fourier algebras", arXiv:2407.21680,
   https://arxiv.org/abs/2407.21680, DOI: https://doi.org/10.1016/j.laa.2025.09.023. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21680.CommutingMatrices

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace

/-!
# Spectral Symmetries of $J_N$ and $T_N$, Binomial Transform Eigenbasis, and Rational Middle Vector

This module formalizes Section 4 of Casper and Zurrián (`arXiv:2407.21680`): the reflection
symmetry of the spectrum of the finite Pascal–Jacobi matrix $J_N$ under the binomial transform
$B_N = \Psi_N \Lambda_N$, the characterization of the middle eigenvalue $(N^2 - 1)/2$ for odd $N$,
the reciprocal eigenvalue symmetry $\lambda \mapsto \lambda^{-1}$ of the finite symmetric Pascal
matrix $T_N$ with positivity over $\mathbb{R}$, the explicit eigenbasis of $B_N$ built from the
eigenvectors of $J_N$ together with the trace proof that the middle eigenvector has $B_N$-eigenvalue
$+1$ and $T_N$-eigenvalue $1$, and the exact rational three-term recurrence for the odd-$N$ middle
eigenvector lifted to every characteristic-zero field.

## Main declarations

* `binomialTransformMatrix_mulVec_mulVec`, `mulVec_pascalJacobi_binomialTransform`,
  `hasEigenvector_pascalJacobi_binomialTransform`, `hasEigenvalue_pascalJacobi_refl_iff`,
  `mem_spectrum_pascalJacobi_refl_iff`, `pascalJacobiSortedEig_rev`: involutivity of $B_N$ on
  vectors and Theorem 4.1 reflection symmetry $\lambda \mapsto N^2 - 1 - \lambda$ of eigenvectors,
  eigenvalues, spectrum, and sorted eigenvalues of $J_N$ under $B_N$.
* `sum_pascalJacobiSortedEig_eq`, `pascalJacobiSortedEig_middle`,
  `hasEigenvalue_pascalJacobi_middle_real_iff`, `hasEigenvalue_pascalJacobi_middle_iff`,
  `hasEigenvalue_pascalJacobi_middle_of_odd`: Corollary 4.2 and trace-pairing formula showing
  $(N^2 - 1)/2$ is an eigenvalue of $J_N$ over any characteristic-zero field iff $N$ is odd.
* `symmPascal_mul_binomialTransformMatrix`, `eigenvalue_symmPascal_ne_zero`,
  `eigenvalue_symmPascal_pos`, `hasEigenvector_symmPascal_binomialTransform`,
  `hasEigenvalue_symmPascal_inv_iff`, `sortedBasis_symmPascal_binomialTransform`: Corollary 4.3
  reciprocal eigenvalue symmetry of $T_N$ under $B_N$, strict positivity of real eigenvalues of
  $T_N$, and joint pairing on the sorted $J_N$-eigenbasis.
* `pascalMiddleSeq`, `pascalMiddleVec`, `pascalMiddleVec_succ_succ`, `pascalMiddleVec_recurrence`:
  the rational three-term recurrence (4.2) for the odd-$N$ middle eigenvector.
* `hasEigenvector_binomialTransformMatrix_add`, `hasEigenvector_binomialTransformMatrix_sub`,
  `binomialEigenvectorBasis`, `binomialTransformMatrix_mulVec_middle_real`,
  `symmPascal_mulVec_middle_real`, `binomialEigenvectorBasis_hasEigenvector`: Proposition 4.5
  and explicit eigenbasis of $B_N = \Psi_N \Lambda_N$ on $\mathbb{R}^N$ with trace determination
  of the odd-$N$ middle eigenvalue $c = 1$.
* `pascalMiddleVec_spec_real`, `hasEigenvector_pascalJacobi_pascalMiddleVec`,
  `hasEigenvector_pascalJacobi_map_pascalMiddleVec`, `eq_smul_pascalMiddleVec_of_mem_eigenspace`,
  `hasEigenvector_binomialTransformMatrix_of_middle`, `hasEigenvector_symmPascal_one_of_middle`,
  `hasEigenvalue_symmPascal_one_of_odd`: exact identification of every $(N^2 - 1)/2$-eigenvector of
  $J_N$ with the rational recurrence vector over any characteristic-zero field, completing
  Proposition 4.5 and Remark 4.4.
* `pascalMiddleVec_one_witness`, `pascalMiddleVec_three_witness`, `pascalMiddleVec_five_witness`,
  `binomialEigenvectorBasis_four_witness`: concrete odd and even witnesses.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (lines 338, 375–381): binomial involution acting on $J_N$-eigenvectors and forming a
  canonical $\pm 1$-eigenbasis via $\vec{v} \pm \vec{w}$.
* Section 4, Theorem 4.1 (`\label{T-reflection}`, lines 833–840): reflection symmetry of
  eigenvectors and spectrum of $J_N$ under $\Psi_N \Lambda_N$.
* Section 4, Corollary 4.2 (lines 846–857): odd-$N$ middle eigenvalue $(N^2 - 1)/2$ and trace
  pairing.
* Section 4, Corollary 4.3 (lines 862–869): reciprocal eigenvalue symmetry $\lambda \mapsto
  \lambda^{-1}$ of $T_N$ under $\Psi_N \Lambda_N$.
* Section 4, Remark 4.4 (lines 870–872): eigenvalue $1$ of $T_N$ for odd $N$ on the
  $(N^2 - 1)/2$-eigenvector of $J_N$.
* Section 4, Proposition 4.5 and Equation (4.2) (lines 874–902): $\pm 1$-eigenvectors and
  eigenbasis of $\Psi_N \Lambda_N$, trace proof for the middle eigenvalue, and rational recurrence
  for the odd-$N$ middle eigenvector.
* Section 5 (`\label{num}`, lines 953–955): joint eigenbasis pairing of $J_N$ and $T_N$.
-/

namespace Papers.arxiv_2407_21680

open scoped Matrix
open Matrix (altSignDiag altSignDiag_mul_self binomialTransformMatrix
  binomialTransformMatrix_apply binomialTransformMatrix_def binomialTransformMatrix_mul_self
  det_symmPascal dualPascal dualPascal_def dualPascal_eq_altSignDiag_mul_inv_symmPascal
  lowerPascal posDef_symmPascal symmPascal symmPascal_apply
  symmPascal_eq_lowerPascal_mul_transpose trace_binomialTransformMatrix)

/-! ### 1. Theorem 4.1: Spectral reflection of $J_N$ under the binomial transform -/

@[expose] public section

section Theorem41

/-- Involutivity of matrix-vector multiplication by `binomialTransformMatrix N R`:
$B_N (B_N v) = v$ over any ring `R`. -/
theorem binomialTransformMatrix_mulVec_mulVec (N : ℕ) (R : Type*) [Ring R]
    (v : Fin N → R) :
    binomialTransformMatrix N R *ᵥ (binomialTransformMatrix N R *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, binomialTransformMatrix_mul_self, Matrix.one_mulVec]

/-- The binomial transform `binomialTransformMatrix N R` preserves nonzeroness of vectors. -/
theorem binomialTransformMatrix_mulVec_ne_zero {N : ℕ} {R : Type*} [Ring R] {v : Fin N → R}
    (hv : v ≠ 0) :
    binomialTransformMatrix N R *ᵥ v ≠ 0 := fun hzero ↦
  hv <| by rw [← binomialTransformMatrix_mulVec_mulVec N R v, hzero, Matrix.mulVec_zero]

/-- Matrix-vector eigenvalue reflection: if $J_N v = \mu v$ over a commutative ring `R`, then
$J_N (B_N v) = (N^2 - 1 - \mu) (B_N v)$. -/
theorem mulVec_pascalJacobi_binomialTransform {N : ℕ} {R : Type*} [CommRing R] {μ : R}
    {v : Fin N → R} (hv : pascalJacobi N R *ᵥ v = μ • v) :
    pascalJacobi N R *ᵥ (binomialTransformMatrix N R *ᵥ v) =
      ((N : R) ^ 2 - 1 - μ) • (binomialTransformMatrix N R *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, pascalJacobi_mul_binomialTransformMatrix, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, ← sub_smul, Matrix.mulVec_smul]

/-- Spectral reflection under the binomial transform: if `v` is a `μ`-eigenvector of
`pascalJacobi N R` over a commutative ring `R`, then `binomialTransformMatrix N R *ᵥ v` is an
`((N : R)^2 - 1 - μ)`-eigenvector of `pascalJacobi N R`. -/
theorem hasEigenvector_pascalJacobi_binomialTransform {N : ℕ} {R : Type*} [CommRing R] {μ : R}
    {v : Fin N → R}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N R)) μ v) :
    Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N R)) ((N : R) ^ 2 - 1 - μ)
      (binomialTransformMatrix N R *ᵥ v) :=
  ⟨Module.End.mem_eigenspace_iff.mpr
    (mulVec_pascalJacobi_binomialTransform (Module.End.mem_eigenspace_iff.mp hv.1)),
    binomialTransformMatrix_mulVec_ne_zero hv.2⟩

/-- Invariance of eigenvalues of `pascalJacobi N R` under the reflection
$\mu \mapsto N^2 - 1 - \mu$. -/
theorem hasEigenvalue_pascalJacobi_refl_iff {N : ℕ} {R : Type*} [CommRing R] {μ : R} :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N R)) ((N : R) ^ 2 - 1 - μ) ↔
      Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N R)) μ := by
  have hfwd : ∀ t : R,
      Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N R)) t →
        Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N R)) ((N : R) ^ 2 - 1 - t) := by
    intro t ht
    obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_pascalJacobi_binomialTransform hv)
  refine ⟨fun h ↦ ?_, hfwd μ⟩
  have h' := hfwd ((N : R) ^ 2 - 1 - μ) h
  rwa [sub_sub_cancel] at h'

/-- Invariance of `spectrum R (pascalJacobi N R)` under the reflection
$\mu \mapsto N^2 - 1 - \mu$ over any commutative ring `R`. -/
theorem mem_spectrum_pascalJacobi_refl_iff {N : ℕ} {R : Type*} [CommRing R] {μ : R} :
    ((N : R) ^ 2 - 1 - μ) ∈ spectrum R (pascalJacobi N R) ↔
      μ ∈ spectrum R (pascalJacobi N R) := by
  let B := binomialTransformMatrix N R
  let X := algebraMap R (Matrix (Fin N) (Fin N) R) μ - pascalJacobi N R
  have hB : IsUnit B :=
    ⟨⟨B, B, binomialTransformMatrix_mul_self N R, binomialTransformMatrix_mul_self N R⟩, rfl⟩
  have hconj :
      B * X * B =
        -(algebraMap R (Matrix (Fin N) (Fin N) R) ((N : R) ^ 2 - 1 - μ) - pascalJacobi N R) := by
    simp only [B, X, Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, binomialTransformMatrix_mul_self,
      binomialTransformMatrix_conj_pascalJacobi, sub_smul]
    abel
  simp only [spectrum.mem_iff]
  refine not_congr ?_
  have hneg : ∀ A : Matrix (Fin N) (Fin N) R, IsUnit (-A) ↔ IsUnit A :=
    fun A ↦ ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsUnit.neg⟩
  rw [← hneg, ← hconj]
  refine ⟨fun h ↦ ?_, fun h ↦ (hB.mul h).mul hB⟩
  have hX : B * (B * X * B) * B = X := by
    calc
      B * (B * X * B) * B = (B * B) * X * (B * B) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [binomialTransformMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
  change IsUnit X
  rw [← hX]
  exact (hB.mul h).mul hB

private lemma eq_of_strictMono_fin_range_eq {N : ℕ} {f g : Fin N → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) :
    f = g := by
  have hle_step :
      ∀ {u v : Fin N → ℝ} (_hu : StrictMono u) (_hv : StrictMono v),
        Set.range u = Set.range v →
        ∀ k (hk : k < N), (∀ m < k, ∀ hm : m < N, u ⟨m, hm⟩ = v ⟨m, hm⟩) →
          u ⟨k, hk⟩ ≤ v ⟨k, hk⟩ := by
    intro u v hu hv huv k hk hprev
    have hmem : v ⟨k, hk⟩ ∈ Set.range u := huv ▸ Set.mem_range_self (f := v) ⟨k, hk⟩
    obtain ⟨j, hj⟩ := hmem
    have hkj : k ≤ (j : ℕ) := by
      by_contra hlt
      have hjlt : (j : ℕ) < k := Nat.lt_of_not_ge hlt
      have hjEq : j = ⟨k, hk⟩ := hv.injective ((hprev j hjlt j.isLt).symm.trans hj)
      have : (j : ℕ) = k := congrArg Fin.val hjEq
      omega
    exact (hu.monotone (show (⟨k, hk⟩ : Fin N) ≤ j from hkj)).trans_eq hj
  suffices hall : ∀ k (hk : k < N), f ⟨k, hk⟩ = g ⟨k, hk⟩ by
    ext ⟨k, hk⟩; exact hall k hk
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    exact le_antisymm (hle_step hf hg hr k hk ih)
      (hle_step hg hf hr.symm k hk fun m hm hmN ↦ (ih m hm hmN).symm)

/-- Order-reversing reflection identity for the sorted real eigenvalues of `pascalJacobi N ℝ`:
$\lambda_{N - 1 - i} = N^2 - 1 - \lambda_i$ for every `i : Fin N`. -/
theorem pascalJacobiSortedEig_rev (N : ℕ) (i : Fin N) :
    pascalJacobiSortedEig N i.rev = (N : ℝ) ^ 2 - 1 - pascalJacobiSortedEig N i := by
  let f : Fin N → ℝ := pascalJacobiSortedEig N
  let g : Fin N → ℝ := fun j ↦ (N : ℝ) ^ 2 - 1 - pascalJacobiSortedEig N j.rev
  have hg : StrictMono g := fun _ _ hab ↦
    sub_lt_sub_left (strictMono_pascalJacobiSortedEig N (Fin.rev_lt_rev.mpr hab)) _
  have hrange : Set.range f = Set.range g := by
    ext μ
    simp only [Set.mem_range, f, g, ← hasEigenvalue_pascalJacobi_iff]
    rw [← hasEigenvalue_pascalJacobi_refl_iff, hasEigenvalue_pascalJacobi_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, ?_⟩⟩
    · rw [Fin.rev_rev, hj, sub_sub_cancel]
    · linarith
  have hfg := congr_fun (eq_of_strictMono_fin_range_eq (strictMono_pascalJacobiSortedEig N) hg
    hrange) i.rev
  simpa only [f, g, Fin.rev_rev] using hfg

end Theorem41

/-! ### 2. Corollary 4.2: Middle eigenvalue $(N^2 - 1)/2$ for odd $N$ -/

section Corollary42

private lemma rev_middle_of_odd {N : ℕ} (hN : Odd N) :
    (⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩ : Fin N).rev =
      ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩ := by
  apply Fin.ext
  simp only [Fin.val_rev]
  obtain ⟨k, rfl⟩ := hN
  omega

/-- Trace-pairing identity for the sorted eigenvalues of `pascalJacobi N ℝ`: pairing `i` with
`i.rev` via `pascalJacobiSortedEig_rev` yields
$\sum_{i=0}^{N-1} \lambda_i = N (N^2 - 1) / 2$. -/
theorem sum_pascalJacobiSortedEig_eq (N : ℕ) :
    ∑ i : Fin N, pascalJacobiSortedEig N i = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 2 := by
  have hrev :
      ∑ i : Fin N, pascalJacobiSortedEig N i =
        ∑ i : Fin N, pascalJacobiSortedEig N i.rev :=
    (Equiv.sum_comp Fin.revPerm (pascalJacobiSortedEig N)).symm
  have hpair :
      (∑ i : Fin N, pascalJacobiSortedEig N i) +
        (∑ i : Fin N, pascalJacobiSortedEig N i.rev) = (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin N, (pascalJacobiSortedEig N i + pascalJacobiSortedEig N i.rev)
          = ∑ _i : Fin N, ((N : ℝ) ^ 2 - 1) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [pascalJacobiSortedEig_rev]; ring
      _ = (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by simp; ring
  linarith

/-- For odd `N`, the middle sorted eigenvalue of `pascalJacobi N ℝ` equals $(N^2 - 1) / 2$. -/
theorem pascalJacobiSortedEig_middle {N : ℕ} (hN : Odd N) :
    pascalJacobiSortedEig N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩ =
      ((N : ℝ) ^ 2 - 1) / 2 := by
  have h := pascalJacobiSortedEig_rev N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  rw [rev_middle_of_odd hN] at h
  linarith

/-- Over `ℝ`, $(N^2 - 1) / 2$ is an eigenvalue of `pascalJacobi N ℝ` if and only if `N` is odd. -/
theorem hasEigenvalue_pascalJacobi_middle_real_iff {N : ℕ} :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N ℝ)) (((N : ℝ) ^ 2 - 1) / 2) ↔
      Odd N := by
  rw [hasEigenvalue_pascalJacobi_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hN ↦
    ⟨⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩, pascalJacobiSortedEig_middle hN⟩⟩
  have hiEq : i.rev = i := injective_pascalJacobiSortedEig N (by
    rw [pascalJacobiSortedEig_rev, hi]; ring)
  have hval : N - ((i : ℕ) + 1) = (i : ℕ) := by
    simpa only [Fin.val_rev] using congrArg Fin.val hiEq
  exact ⟨(i : ℕ), by omega⟩

private lemma hasEigenvalue_pascalJacobi_algebraMap_iff {N : ℕ} {K : Type*} [Field K] [CharZero K]
    (q : ℚ) :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N K)) (algebraMap ℚ K q) ↔
      (pascalJacobi N ℚ).charpoly.IsRoot q := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    ← map_pascalJacobi N ℚ (algebraMap ℚ K), Matrix.charpoly_map, Polynomial.IsRoot.def,
    Polynomial.eval_map_apply, map_eq_zero_iff _ (algebraMap ℚ K).injective, Polynomial.IsRoot.def]

/-- Over any characteristic-zero field `K`, $(N^2 - 1) / 2$ is an eigenvalue of `pascalJacobi N K`
if and only if `N` is odd. -/
theorem hasEigenvalue_pascalJacobi_middle_iff {N : ℕ} {K : Type*} [Field K] [CharZero K] :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N K)) (((N : K) ^ 2 - 1) / 2) ↔
      Odd N := by
  have hqK : algebraMap ℚ K (((N : ℚ) ^ 2 - 1) / 2) = ((N : K) ^ 2 - 1) / 2 := by simp
  have hqR : algebraMap ℚ ℝ (((N : ℚ) ^ 2 - 1) / 2) = ((N : ℝ) ^ 2 - 1) / 2 := by simp
  rw [← hqK, hasEigenvalue_pascalJacobi_algebraMap_iff (K := K),
    ← hasEigenvalue_pascalJacobi_algebraMap_iff (K := ℝ), hqR,
    hasEigenvalue_pascalJacobi_middle_real_iff]

/-- When `N` is odd, $(N^2 - 1) / 2$ is an eigenvalue of `pascalJacobi N K` over every
characteristic-zero field `K`. -/
theorem hasEigenvalue_pascalJacobi_middle_of_odd {N : ℕ} {K : Type*} [Field K] [CharZero K]
    (hN : Odd N) :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N K)) (((N : K) ^ 2 - 1) / 2) :=
  hasEigenvalue_pascalJacobi_middle_iff.mpr hN

end Corollary42

/-! ### 3. Corollary 4.3: Reciprocal eigenvalue symmetry and positivity of $T_N$ -/

section Corollary43

/-- Matrix intertwining identity $T_N B_N = B_N T_N^{-1}$ over any commutative ring `R`, derived
from $T_N = \Psi_N \Psi_N^{\mathsf{T}}$ and $S_N = \Lambda_N T_N^{-1} \Lambda_N$. -/
theorem symmPascal_mul_binomialTransformMatrix (N : ℕ) (R : Type*) [CommRing R] :
    symmPascal N R * binomialTransformMatrix N R =
      binomialTransformMatrix N R * (symmPascal N R)⁻¹ := by
  calc
    symmPascal N R * binomialTransformMatrix N R
        = lowerPascal N R * (lowerPascal N R)ᵀ * (lowerPascal N R * altSignDiag N R) := by
            rw [symmPascal_eq_lowerPascal_mul_transpose, binomialTransformMatrix_def]
    _ = lowerPascal N R * dualPascal N R * altSignDiag N R := by
          rw [dualPascal_def]; simp only [Matrix.mul_assoc]
    _ = lowerPascal N R * (altSignDiag N R * (symmPascal N R)⁻¹ * altSignDiag N R) *
          altSignDiag N R := by
          rw [dualPascal_eq_altSignDiag_mul_inv_symmPascal]
    _ = binomialTransformMatrix N R * (symmPascal N R)⁻¹ := by
          rw [binomialTransformMatrix_def]
          simp only [Matrix.mul_assoc, altSignDiag_mul_self, Matrix.mul_one]

/-- Every eigenvalue of `symmPascal N K` over any field `K` is nonzero, since $\det T_N = 1$. -/
theorem eigenvalue_symmPascal_ne_zero {N : ℕ} {K : Type*} [Field K] {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N K)) μ) :
    μ ≠ 0 := by
  rintro rfl
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : symmPascal N K *ᵥ v = 0 := by
    simpa only [Matrix.toLin'_apply, zero_smul] using hv.apply_eq_smul
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix (Fin N) (Fin N) K) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((symmPascal N K)⁻¹ * symmPascal N K) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ (by simp [det_symmPascal])]
      _ = (symmPascal N K)⁻¹ *ᵥ (symmPascal N K *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hTv, Matrix.mulVec_zero]
  exact hv.2 hv0

/-- Every real eigenvalue of `symmPascal N ℝ` is strictly positive, since $T_N$ is positive
definite (`posDef_symmPascal`). -/
theorem eigenvalue_symmPascal_pos {N : ℕ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N ℝ)) μ) :
    0 < μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hquad : 0 < star v ⬝ᵥ (symmPascal N ℝ *ᵥ v) :=
    (posDef_symmPascal N).dotProduct_mulVec_pos hv.2
  have hTv : symmPascal N ℝ *ᵥ v = μ • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  rw [star_trivial, hTv, dotProduct_smul, smul_eq_mul] at hquad
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
  exact pos_of_mul_pos_left hquad hvv.le

/-- Reciprocal eigenvector reflection for the symmetric Pascal matrix: over any field `K`, if `v`
is a `μ`-eigenvector of `symmPascal N K`, then its binomial transform
`binomialTransformMatrix N K *ᵥ v` is a `μ⁻¹`-eigenvector of `symmPascal N K`. -/
theorem hasEigenvector_symmPascal_binomialTransform {N : ℕ} {K : Type*} [Field K] {μ : K}
    {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (symmPascal N K)) μ v) :
    Module.End.HasEigenvector (Matrix.toLin' (symmPascal N K)) μ⁻¹
      (binomialTransformMatrix N K *ᵥ v) := by
  have hμ : μ ≠ 0 := eigenvalue_symmPascal_ne_zero (Module.End.hasEigenvalue_of_hasEigenvector hv)
  have hTv : symmPascal N K *ᵥ v = μ • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hinv : (symmPascal N K)⁻¹ *ᵥ v = μ⁻¹ • v := by
    have h1 : (symmPascal N K)⁻¹ *ᵥ (symmPascal N K *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by simp [det_symmPascal]),
        Matrix.one_mulVec]
    rw [hTv, Matrix.mulVec_smul] at h1
    calc
      (symmPascal N K)⁻¹ *ᵥ v = μ⁻¹ • (μ • ((symmPascal N K)⁻¹ *ᵥ v)) := by
        rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • v := by rw [h1]
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, binomialTransformMatrix_mulVec_ne_zero hv.2⟩
  change symmPascal N K *ᵥ (binomialTransformMatrix N K *ᵥ v) =
    μ⁻¹ • (binomialTransformMatrix N K *ᵥ v)
  rw [Matrix.mulVec_mulVec, symmPascal_mul_binomialTransformMatrix, ← Matrix.mulVec_mulVec,
    hinv, Matrix.mulVec_smul]

/-- Invariance of eigenvalues of `symmPascal N K` under inversion $\mu \mapsto \mu^{-1}$ over any
field `K`. -/
theorem hasEigenvalue_symmPascal_inv_iff {N : ℕ} {K : Type*} [Field K] {μ : K} :
    Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N K)) μ⁻¹ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N K)) μ := by
  have hfwd : ∀ t : K,
      Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N K)) t →
        Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N K)) t⁻¹ := by
    intro t ht
    obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_symmPascal_binomialTransform hv)
  refine ⟨fun h ↦ ?_, hfwd μ⟩
  simpa only [inv_inv] using hfwd μ⁻¹ h

/-- Joint pairing of the sorted orthonormal $J_N$-eigenbasis with $T_N$ and $B_N$: for every
`i : Fin N`, the sorted basis vector `u_i = pascalJacobiSortedBasis N i` has a unique positive
`T_N`-eigenvalue `ν > 0`, and both `B_N *ᵥ u_i` and the reflected basis vector `u_{i.rev}` are
`ν⁻¹`-eigenvectors of `T_N`. -/
theorem sortedBasis_symmPascal_binomialTransform (N : ℕ) (i : Fin N) :
    ∃! ν : ℝ,
      0 < ν ∧
        Module.End.HasEigenvector (Matrix.toLin' (symmPascal N ℝ)) ν
          (WithLp.ofLp (pascalJacobiSortedBasis N i)) ∧
        Module.End.HasEigenvector (Matrix.toLin' (symmPascal N ℝ)) ν⁻¹
          (binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i)) ∧
        Module.End.HasEigenvector (Matrix.toLin' (symmPascal N ℝ)) ν⁻¹
          (WithLp.ofLp (pascalJacobiSortedBasis N i.rev)) := by
  obtain ⟨ν, hν, huniq⟩ :=
    sortedBasis_shared_of_commute_pascalJacobi (commute_pascalJacobi_symmPascal N ℝ) i
  have hνpos : 0 < ν := eigenvalue_symmPascal_pos (Module.End.hasEigenvalue_of_hasEigenvector hν)
  have hBν := hasEigenvector_symmPascal_binomialTransform hν
  have hJB :
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℝ)) (pascalJacobiSortedEig N i.rev)
        (binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i)) := by
    rw [pascalJacobiSortedEig_rev]
    exact hasEigenvector_pascalJacobi_binomialTransform (hasEigenvector_pascalJacobiSortedBasis N i)
  obtain ⟨c, hc⟩ := exists_smul_of_mem_eigenspace_pascalJacobi hJB
    (hasEigenvector_pascalJacobiSortedBasis N i.rev).1
  have hBν_eq :
      symmPascal N ℝ *ᵥ
          (binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i)) =
        ν⁻¹ • (binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i)) := by
    simpa only [Matrix.toLin'_apply] using hBν.apply_eq_smul
  have hrevν :
      Module.End.HasEigenvector (Matrix.toLin' (symmPascal N ℝ)) ν⁻¹
        (WithLp.ofLp (pascalJacobiSortedBasis N i.rev)) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,
      (hasEigenvector_pascalJacobiSortedBasis N i.rev).2⟩
    change symmPascal N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i.rev) =
      ν⁻¹ • WithLp.ofLp (pascalJacobiSortedBasis N i.rev)
    rw [hc, Matrix.mulVec_smul, hBν_eq, smul_comm]
  exact ⟨ν, ⟨hνpos, hν, hBν, hrevν⟩, fun ν' ⟨_, hν', _, _⟩ ↦ huniq ν' hν'⟩

/-- Over `ℝ`, for odd `N`, the middle vector of `pascalJacobiSortedBasis N` is a `1`-eigenvector of
`symmPascal N ℝ`. -/
theorem symmPascal_mulVec_middle_real {N : ℕ} (hN : Odd N) :
    symmPascal N ℝ *ᵥ
        WithLp.ofLp (pascalJacobiSortedBasis N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩) =
      WithLp.ofLp (pascalJacobiSortedBasis N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩) := by
  let m : Fin N := ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  obtain ⟨ν, ⟨hνpos, hν, _, hrevν⟩, _⟩ := sortedBasis_symmPascal_binomialTransform N m
  rw [rev_middle_of_odd hN] at hrevν
  have hνeq : ν = ν⁻¹ :=
    smul_left_injective ℝ hν.2 (hν.apply_eq_smul.symm.trans hrevν.apply_eq_smul)
  have hsq : ν ^ 2 = 1 := by
    calc
      ν ^ 2 = ν * ν := sq ν
      _ = ν * ν⁻¹ := by nth_rw 2 [hνeq]
      _ = 1 := mul_inv_cancel₀ hνpos.ne'
  have hνone : ν = 1 := by nlinarith
  simpa only [Matrix.toLin'_apply, hνone, one_smul] using hν.apply_eq_smul

end Corollary43

/-! ### 4. Equation (4.2) recurrence and Proposition 4.5 ($\lambda \neq (N^2 - 1)/2$) -/

section MiddleRecurrenceAndProp45

/-- Rational sequence `pascalMiddleSeq N : ℕ → ℚ` defined recursively by `v 0 = 1`, `v 1 = 1 / 2`,
and for `0 < m + 1 < N - 1` (i.e. `m + 2 < N`),
$$v_{m+2} = \frac{\frac{1}{2}(N^2 - 1) v_{m+1} + (m+1)(N^2 - 2(m+1)^2 - 3(m+1) - 2) v_{m+1}
  - (m+1)(N^2 - (m+1)^2) v_m}{(m+2)(N^2 - (m+2)^2)},$$
defaulting to `0` for `N ≤ m + 2`. -/
def pascalMiddleSeq (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | m + 2 =>
    if m + 2 < N then
      let k : ℚ := (m + 1 : ℕ)
      let n : ℚ := N
      let prev := pascalMiddleSeq N m
      let curr := pascalMiddleSeq N (m + 1)
      ((n ^ 2 - 1) / 2 * curr + k * (n ^ 2 - 2 * k ^ 2 - 3 * k - 2) * curr -
        k * (n ^ 2 - k ^ 2) * prev) / (((m + 2 : ℕ) : ℚ) * (n ^ 2 - ((m + 2 : ℕ) : ℚ) ^ 2))
    else 0

@[simp] theorem pascalMiddleSeq_zero (N : ℕ) : pascalMiddleSeq N 0 = 1 := rfl

@[simp] theorem pascalMiddleSeq_one (N : ℕ) : pascalMiddleSeq N 1 = 1 / 2 := rfl

/-- Exact three-term recurrence satisfied by `pascalMiddleSeq N` for `m + 2 < N`. -/
theorem pascalMiddleSeq_succ_succ {N m : ℕ} (hm : m + 2 < N) :
    pascalMiddleSeq N (m + 2) =
      (((N : ℚ) ^ 2 - 1) / 2 * pascalMiddleSeq N (m + 1) +
        ((m + 1 : ℕ) : ℚ) *
          ((N : ℚ) ^ 2 - 2 * ((m + 1 : ℕ) : ℚ) ^ 2 - 3 * ((m + 1 : ℕ) : ℚ) - 2) *
          pascalMiddleSeq N (m + 1) -
        ((m + 1 : ℕ) : ℚ) * ((N : ℚ) ^ 2 - ((m + 1 : ℕ) : ℚ) ^ 2) *
          pascalMiddleSeq N m) /
      (((m + 2 : ℕ) : ℚ) * ((N : ℚ) ^ 2 - ((m + 2 : ℕ) : ℚ) ^ 2)) := by
  simp only [pascalMiddleSeq, hm, ↓reduceIte]

/-- Length-`N` rational vector `pascalMiddleVec N : Fin N → ℚ` given by `pascalMiddleSeq N`. -/
def pascalMiddleVec (N : ℕ) : Fin N → ℚ := fun k : Fin N ↦ pascalMiddleSeq N k

theorem pascalMiddleVec_def (N : ℕ) :
    pascalMiddleVec N = fun k : Fin N ↦ pascalMiddleSeq N k := rfl

@[simp, grind =] theorem pascalMiddleVec_apply (N : ℕ) (k : Fin N) :
    pascalMiddleVec N k = pascalMiddleSeq N k := rfl

@[simp] theorem pascalMiddleVec_zero {N : ℕ} (hN : 0 < N) :
    pascalMiddleVec N ⟨0, hN⟩ = 1 := rfl

@[simp] theorem pascalMiddleVec_one {N : ℕ} (hN : 1 < N) :
    pascalMiddleVec N ⟨1, hN⟩ = 1 / 2 := rfl

/-- Exact three-term recurrence for `pascalMiddleVec N` at index `k + 2 < N`. -/
theorem pascalMiddleVec_succ_succ {N k : ℕ} (hk : k + 2 < N) :
    pascalMiddleVec N ⟨k + 2, hk⟩ =
      (((N : ℚ) ^ 2 - 1) / 2 * pascalMiddleVec N ⟨k + 1, by omega⟩ +
        ((k + 1 : ℕ) : ℚ) *
          ((N : ℚ) ^ 2 - 2 * ((k + 1 : ℕ) : ℚ) ^ 2 - 3 * ((k + 1 : ℕ) : ℚ) - 2) *
          pascalMiddleVec N ⟨k + 1, by omega⟩ -
        ((k + 1 : ℕ) : ℚ) * ((N : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2) *
          pascalMiddleVec N ⟨k, by omega⟩) /
      (((k + 2 : ℕ) : ℚ) * ((N : ℚ) ^ 2 - ((k + 2 : ℕ) : ℚ) ^ 2)) :=
  pascalMiddleSeq_succ_succ hk

/-- Three-term rational recurrence for `pascalMiddleVec N` stated directly for `0 < k < N - 1`
(`k + 1 < N`). -/
theorem pascalMiddleVec_recurrence {N k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < N) :
    pascalMiddleVec N ⟨k + 1, hk1⟩ =
      (((N : ℚ) ^ 2 - 1) / 2 * pascalMiddleVec N ⟨k, by omega⟩ +
        (k : ℚ) * ((N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 - 3 * (k : ℚ) - 2) *
          pascalMiddleVec N ⟨k, by omega⟩ -
        (k : ℚ) * ((N : ℚ) ^ 2 - (k : ℚ) ^ 2) * pascalMiddleVec N ⟨k - 1, by omega⟩) /
      (((k + 1 : ℕ) : ℚ) * ((N : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2)) := by
  cases k with
  | zero => omega
  | succ m => exact pascalMiddleVec_succ_succ hk1

private lemma ne_refl_of_ne_middle {N : ℕ} {K : Type*} [Field K] [CharZero K] {μ : K}
    (hμ : μ ≠ ((N : K) ^ 2 - 1) / 2) :
    μ ≠ (N : K) ^ 2 - 1 - μ := fun heq ↦
  hμ <| by
    rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0)]
    have h2 : μ + μ = (N : K) ^ 2 - 1 := eq_sub_iff_add_eq.mp heq
    calc
      μ * 2 = μ + μ := by ring
      _ = (N : K) ^ 2 - 1 := h2

/-- Over any characteristic-zero field `K`, if `v` is a `μ`-eigenvector of `pascalJacobi N K`
with $\mu \neq (N^2 - 1) / 2$, then $v + B_N v$ is a nonzero `+1`-eigenvector of
`binomialTransformMatrix N K`. -/
theorem hasEigenvector_binomialTransformMatrix_add {N : ℕ} {K : Type*} [Field K] [CharZero K]
    {μ : K} {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) μ v)
    (hμ : μ ≠ ((N : K) ^ 2 - 1) / 2) :
    Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix N K)) 1
      (v + binomialTransformMatrix N K *ᵥ v) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · change binomialTransformMatrix N K *ᵥ (v + binomialTransformMatrix N K *ᵥ v) =
      (1 : K) • (v + binomialTransformMatrix N K *ᵥ v)
    rw [Matrix.mulVec_add, binomialTransformMatrix_mulVec_mulVec, one_smul, add_comm]
  · intro hzero
    have hBv : binomialTransformMatrix N K *ᵥ v = -v := eq_neg_of_add_eq_zero_right hzero
    have hvEq : pascalJacobi N K *ᵥ v = μ • v := by
      simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
    have h1 := mulVec_pascalJacobi_binomialTransform hvEq
    rw [hBv, Matrix.mulVec_neg, hvEq, ← smul_neg] at h1
    exact ne_refl_of_ne_middle hμ (smul_left_injective K (neg_ne_zero.mpr hv.2) h1)

/-- Over any characteristic-zero field `K`, if `v` is a `μ`-eigenvector of `pascalJacobi N K`
with $\mu \neq (N^2 - 1) / 2$, then $v - B_N v$ is a nonzero `-1`-eigenvector of
`binomialTransformMatrix N K`. -/
theorem hasEigenvector_binomialTransformMatrix_sub {N : ℕ} {K : Type*} [Field K] [CharZero K]
    {μ : K} {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) μ v)
    (hμ : μ ≠ ((N : K) ^ 2 - 1) / 2) :
    Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix N K)) (-1)
      (v - binomialTransformMatrix N K *ᵥ v) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · change binomialTransformMatrix N K *ᵥ (v - binomialTransformMatrix N K *ᵥ v) =
      (-1 : K) • (v - binomialTransformMatrix N K *ᵥ v)
    rw [Matrix.mulVec_sub, binomialTransformMatrix_mulVec_mulVec, neg_one_smul, neg_sub]
  · intro hzero
    have hBv : binomialTransformMatrix N K *ᵥ v = v := (sub_eq_zero.mp hzero).symm
    have hvEq : pascalJacobi N K *ᵥ v = μ • v := by
      simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
    have h1 := mulVec_pascalJacobi_binomialTransform hvEq
    rw [hBv, hvEq] at h1
    exact ne_refl_of_ne_middle hμ (smul_left_injective K hv.2 h1)

end MiddleRecurrenceAndProp45

end

/-! ### 5. Explicit real eigenbasis of $B_N$ and trace proof for the middle eigenvalue -/

public section

private noncomputable def binomialEigenvectorVec (N : ℕ) (i : Fin N) : Fin N → ℝ :=
  if (i : ℕ) < (i.rev : ℕ) then
    WithLp.ofLp (pascalJacobiSortedBasis N i) +
      binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i)
  else if (i.rev : ℕ) < (i : ℕ) then
    WithLp.ofLp (pascalJacobiSortedBasis N i.rev) -
      binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i.rev)
  else
    WithLp.ofLp (pascalJacobiSortedBasis N i)

private lemma binomialEigenvectorVec_of_lt {N : ℕ} {i : Fin N} (h : (i : ℕ) < (i.rev : ℕ)) :
    binomialEigenvectorVec N i =
      WithLp.ofLp (pascalJacobiSortedBasis N i) +
        binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i) := by
  simp only [binomialEigenvectorVec, h, ↓reduceIte]

private lemma binomialEigenvectorVec_of_gt {N : ℕ} {i : Fin N} (h : (i.rev : ℕ) < (i : ℕ)) :
    binomialEigenvectorVec N i =
      WithLp.ofLp (pascalJacobiSortedBasis N i.rev) -
        binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i.rev) := by
  simp only [binomialEigenvectorVec, not_lt.mpr h.le, h, ↓reduceIte]

private lemma binomialEigenvectorVec_of_eq {N : ℕ} {i : Fin N} (h : (i : ℕ) = (i.rev : ℕ)) :
    binomialEigenvectorVec N i = WithLp.ofLp (pascalJacobiSortedBasis N i) := by
  simp only [binomialEigenvectorVec, h, lt_self_iff_false, ↓reduceIte]

private lemma top_le_span_binomialEigenvectorVec (N : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (binomialEigenvectorVec N)) := by
  let S := Submodule.span ℝ (Set.range (binomialEigenvectorVec N))
  have hmem_u : ∀ i : Fin N, WithLp.ofLp (pascalJacobiSortedBasis N i) ∈ S := by
    intro i
    rcases lt_trichotomy (i : ℕ) (i.rev : ℕ) with hlt | heq | hgt
    · have h1 : binomialEigenvectorVec N i ∈ S := Submodule.subset_span (Set.mem_range_self i)
      have h2 : binomialEigenvectorVec N i.rev ∈ S :=
        Submodule.subset_span (Set.mem_range_self i.rev)
      have hrev_gt : ((i.rev).rev : ℕ) < (i.rev : ℕ) := by simpa only [Fin.rev_rev] using hlt
      have hsum :
          WithLp.ofLp (pascalJacobiSortedBasis N i) =
            (1 / 2 : ℝ) • (binomialEigenvectorVec N i + binomialEigenvectorVec N i.rev) := by
        rw [binomialEigenvectorVec_of_lt hlt, binomialEigenvectorVec_of_gt hrev_gt, Fin.rev_rev]
        ext k; simp; ring
      rw [hsum]
      exact S.smul_mem _ (S.add_mem h1 h2)
    · rw [← binomialEigenvectorVec_of_eq heq]
      exact Submodule.subset_span (Set.mem_range_self i)
    · let j : Fin N := i.rev
      have hjlt : (j : ℕ) < (j.rev : ℕ) := by simpa only [j, Fin.rev_rev] using hgt
      have h1 : binomialEigenvectorVec N j ∈ S := Submodule.subset_span (Set.mem_range_self j)
      have h2 : binomialEigenvectorVec N i ∈ S := Submodule.subset_span (Set.mem_range_self i)
      have hBj_mem :
          binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N j) ∈ S := by
        have hdiff :
            binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N j) =
              (1 / 2 : ℝ) • (binomialEigenvectorVec N j - binomialEigenvectorVec N i) := by
          rw [binomialEigenvectorVec_of_lt hjlt, binomialEigenvectorVec_of_gt hgt]
          ext k; simp [j]; ring
        rw [hdiff]
        exact S.smul_mem _ (S.sub_mem h1 h2)
      have hJB :
          Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℝ))
            (pascalJacobiSortedEig N i)
            (binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N j)) := by
        have hrev : pascalJacobiSortedEig N i = (N : ℝ) ^ 2 - 1 - pascalJacobiSortedEig N j := by
          simpa only [j, Fin.rev_rev] using pascalJacobiSortedEig_rev N j
        rw [hrev]
        exact hasEigenvector_pascalJacobi_binomialTransform
          (hasEigenvector_pascalJacobiSortedBasis N j)
      obtain ⟨c, hc⟩ := exists_smul_of_mem_eigenspace_pascalJacobi hJB
        (hasEigenvector_pascalJacobiSortedBasis N i).1
      rw [hc]
      exact S.smul_mem c hBj_mem
  intro v _
  have hof := congrArg WithLp.ofLp ((pascalJacobiSortedBasis N).sum_repr (WithLp.toLp 2 v))
  have hv_eq :
      v = ∑ i : Fin N,
        ((pascalJacobiSortedBasis N).repr (WithLp.toLp 2 v) i) •
          WithLp.ofLp (pascalJacobiSortedBasis N i) := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using hof.symm
  rw [hv_eq]
  exact S.sum_mem fun i _ ↦ S.smul_mem _ (hmem_u i)

/-- Explicit eigenbasis of `binomialTransformMatrix N ℝ` on `Fin N → ℝ` constructed from
`pascalJacobiSortedBasis N`:
* for `i < i.rev`: `u_i + B_N *ᵥ u_i` (`+1`-eigenvector),
* for `i.rev < i`: `u_{i.rev} - B_N *ᵥ u_{i.rev}` (`-1`-eigenvector),
* for `i = i.rev` (unique middle index when `Odd N`): `u_i` (`+1`-eigenvector). -/
noncomputable def binomialEigenvectorBasis (N : ℕ) : Module.Basis (Fin N) ℝ (Fin N → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank (binomialEigenvectorVec N)
    (top_le_span_binomialEigenvectorVec N)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])

/-- Explicit formula for `binomialEigenvectorBasis N i` when `(i : ℕ) < (i.rev : ℕ)`. -/
theorem binomialEigenvectorBasis_apply_of_lt {N : ℕ} {i : Fin N} (h : (i : ℕ) < (i.rev : ℕ)) :
    binomialEigenvectorBasis N i =
      WithLp.ofLp (pascalJacobiSortedBasis N i) +
        binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i) := by
  rw [binomialEigenvectorBasis, coe_basisOfTopLeSpanOfCardEqFinrank,
    binomialEigenvectorVec_of_lt h]

/-- Explicit formula for `binomialEigenvectorBasis N i` when `(i.rev : ℕ) < (i : ℕ)`. -/
theorem binomialEigenvectorBasis_apply_of_gt {N : ℕ} {i : Fin N} (h : (i.rev : ℕ) < (i : ℕ)) :
    binomialEigenvectorBasis N i =
      WithLp.ofLp (pascalJacobiSortedBasis N i.rev) -
        binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i.rev) := by
  rw [binomialEigenvectorBasis, coe_basisOfTopLeSpanOfCardEqFinrank,
    binomialEigenvectorVec_of_gt h]

/-- Explicit formula for `binomialEigenvectorBasis N i` at the middle index `(i : ℕ) = (i.rev : ℕ)`.
-/
theorem binomialEigenvectorBasis_apply_of_eq {N : ℕ} {i : Fin N} (h : (i : ℕ) = (i.rev : ℕ)) :
    binomialEigenvectorBasis N i = WithLp.ofLp (pascalJacobiSortedBasis N i) := by
  rw [binomialEigenvectorBasis, coe_basisOfTopLeSpanOfCardEqFinrank,
    binomialEigenvectorVec_of_eq h]

private lemma eq_middle_of_val_eq_rev {N : ℕ} (hN : Odd N) {i : Fin N} (h : (i : ℕ) = (i.rev : ℕ)) :
    i = ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩ := by
  apply Fin.ext
  have hval : (i : ℕ) = N - ((i : ℕ) + 1) := by simpa only [Fin.val_rev] using h
  obtain ⟨k, rfl⟩ := hN
  change (i : ℕ) = (2 * k + 1 - 1) / 2
  omega

/-- Trace argument over `ℝ`: when `N` is odd, the middle vector of `pascalJacobiSortedBasis N`
satisfies $B_N u_{(N-1)/2} = u_{(N-1)/2}$. -/
theorem binomialTransformMatrix_mulVec_middle_real {N : ℕ} (hN : Odd N) :
    binomialTransformMatrix N ℝ *ᵥ
        WithLp.ofLp (pascalJacobiSortedBasis N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩) =
      WithLp.ofLp (pascalJacobiSortedBasis N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩) := by
  let m : Fin N := ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  have hm_rev : m.rev = m := rev_middle_of_odd hN
  have hmid :
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℝ)) (((N : ℝ) ^ 2 - 1) / 2)
        (WithLp.ofLp (pascalJacobiSortedBasis N m)) := by
    rw [← pascalJacobiSortedEig_middle hN]
    exact hasEigenvector_pascalJacobiSortedBasis N m
  have hBmid :
      binomialTransformMatrix N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N m) ∈
        Module.End.eigenspace (Matrix.toLin' (pascalJacobi N ℝ)) (((N : ℝ) ^ 2 - 1) / 2) := by
    have h1 := (hasEigenvector_pascalJacobi_binomialTransform hmid).1
    have hval : (N : ℝ) ^ 2 - 1 - ((N : ℝ) ^ 2 - 1) / 2 = ((N : ℝ) ^ 2 - 1) / 2 := by ring
    rwa [hval] at h1
  obtain ⟨c, hc⟩ := exists_smul_of_mem_eigenspace_pascalJacobi hmid hBmid
  let b := binomialEigenvectorBasis N
  let d : Fin N → ℝ := fun i ↦
    if (i : ℕ) < (i.rev : ℕ) then 1
    else if (i.rev : ℕ) < (i : ℕ) then -1
    else c
  have hdiag : ∀ i : Fin N,
      Matrix.toLin' (binomialTransformMatrix N ℝ) (b i) = d i • b i := by
    intro i
    change binomialTransformMatrix N ℝ *ᵥ binomialEigenvectorBasis N i =
      d i • binomialEigenvectorBasis N i
    rcases lt_trichotomy (i : ℕ) (i.rev : ℕ) with hlt | heq | hgt
    · have hbi := binomialEigenvectorBasis_apply_of_lt hlt
      simp only [d, hlt, ↓reduceIte, hbi, Matrix.mulVec_add,
        binomialTransformMatrix_mulVec_mulVec, one_smul, add_comm]
    · have him : i = m := eq_middle_of_val_eq_rev hN heq
      have hbi := binomialEigenvectorBasis_apply_of_eq heq
      have hdi : d i = c := by simp only [d, heq, lt_self_iff_false, ↓reduceIte]
      rw [hdi, hbi, him, hc]
    · have hbi := binomialEigenvectorBasis_apply_of_gt hgt
      simp only [d, hgt, not_lt.mpr hgt.le, ↓reduceIte, hbi, Matrix.mulVec_sub,
        binomialTransformMatrix_mulVec_mulVec, neg_one_smul, neg_sub]
  have htr_mat :
      LinearMap.trace ℝ (Fin N → ℝ) (Matrix.toLin' (binomialTransformMatrix N ℝ)) =
        ∑ i : Fin N, d i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hdiag i, map_smul, Finsupp.smul_apply,
      b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have htr_one :
      LinearMap.trace ℝ (Fin N → ℝ) (Matrix.toLin' (binomialTransformMatrix N ℝ)) = 1 := by
    rw [Matrix.trace_toLin'_eq, trace_binomialTransformMatrix]
    simp only [hN, ↓reduceIte]
  have hsum_d : ∑ i : Fin N, d i = c := by
    have hpair : ∀ i : Fin N, d i + d i.rev = if i = m then 2 * c else 0 := by
      intro i
      rcases lt_trichotomy (i : ℕ) (i.rev : ℕ) with hlt | heq | hgt
      · have hne : i ≠ m := fun h ↦ by subst h; rw [hm_rev] at hlt; exact lt_irrefl _ hlt
        have hgt' : ((i.rev).rev : ℕ) < (i.rev : ℕ) := by simpa only [Fin.rev_rev] using hlt
        have hdi : d i = 1 := by simp only [d, hlt, ↓reduceIte]
        have hdir : d i.rev = -1 := by simp only [d, not_lt.mpr hgt'.le, hgt', ↓reduceIte]
        rw [hdi, hdir]; simp only [hne, ↓reduceIte]; ring
      · have him : i = m := eq_middle_of_val_eq_rev hN heq
        subst him
        have hdm : d m = c := by simp only [d, hm_rev, lt_self_iff_false, ↓reduceIte]
        rw [hm_rev, hdm]; simp only [↓reduceIte]; ring
      · have hne : i ≠ m := fun h ↦ by subst h; rw [hm_rev] at hgt; exact lt_irrefl _ hgt
        have hlt' : (i.rev : ℕ) < ((i.rev).rev : ℕ) := by simpa only [Fin.rev_rev] using hgt
        have hdi : d i = -1 := by simp only [d, not_lt.mpr hgt.le, hgt, ↓reduceIte]
        have hdir : d i.rev = 1 := by simp only [d, hlt', ↓reduceIte]
        rw [hdi, hdir]; simp only [hne, ↓reduceIte]; ring
    have hrev : ∑ i : Fin N, d i.rev = ∑ i : Fin N, d i := Equiv.sum_comp Fin.revPerm d
    have h2 : (∑ i : Fin N, d i) + (∑ i : Fin N, d i.rev) = 2 * c := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ i : Fin N, (d i + d i.rev) = ∑ i : Fin N, (if i = m then 2 * c else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hpair i
        _ = 2 * c := by simp
    linarith
  have hc1 : c = 1 := by linarith
  simpa only [hc1, one_smul] using hc

/-- Every vector of `binomialEigenvectorBasis N` is an eigenvector of `binomialTransformMatrix N ℝ`,
with eigenvalue `+1` for `i ≤ i.rev` and `-1` for `i.rev < i`. -/
theorem binomialEigenvectorBasis_hasEigenvector (N : ℕ) (i : Fin N) :
    Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix N ℝ))
      (if (i : ℕ) ≤ (i.rev : ℕ) then 1 else -1) (binomialEigenvectorBasis N i) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (binomialEigenvectorBasis N).ne_zero i⟩
  change binomialTransformMatrix N ℝ *ᵥ binomialEigenvectorBasis N i =
    (if (i : ℕ) ≤ (i.rev : ℕ) then (1 : ℝ) else -1) • binomialEigenvectorBasis N i
  rcases lt_trichotomy (i : ℕ) (i.rev : ℕ) with hlt | heq | hgt
  · simp only [hlt.le, ↓reduceIte]
    rw [binomialEigenvectorBasis_apply_of_lt hlt, Matrix.mulVec_add,
      binomialTransformMatrix_mulVec_mulVec, one_smul, add_comm]
  · have hN : Odd N := by
      have hval : (i : ℕ) = N - ((i : ℕ) + 1) := by simpa only [Fin.val_rev] using heq
      exact ⟨(i : ℕ), by omega⟩
    have him := eq_middle_of_val_eq_rev hN heq
    simp only [heq.le, ↓reduceIte]
    rw [binomialEigenvectorBasis_apply_of_eq heq, him, one_smul]
    exact binomialTransformMatrix_mulVec_middle_real hN
  · simp only [not_le.mpr hgt, ↓reduceIte]
    rw [binomialEigenvectorBasis_apply_of_gt hgt, Matrix.mulVec_sub,
      binomialTransformMatrix_mulVec_mulVec, neg_one_smul, neg_sub]

end

/-! ### 6. Rational middle eigenvector identification, descent to $\mathbb{Q}$, and lift to `K` -/

@[expose] public section

section RationalLiftAndRemark44

private lemma map_mulVec_comp {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin N) (Fin N) R) (v : Fin N → R) :
    M.map f *ᵥ (f ∘ v) = f ∘ (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

private lemma map_binomialTransformMatrix {N : ℕ} {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (binomialTransformMatrix N R).map f = binomialTransformMatrix N S := by
  ext j k; simp [binomialTransformMatrix_apply]

private lemma map_symmPascal {N : ℕ} {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (symmPascal N R).map f = symmPascal N S := by
  ext j k; simp [symmPascal_apply]

/-- Over `ℝ`, for odd `N`, the `0`-normalized middle eigenvector of `pascalJacobi N ℝ` coincides
entrywise with `algebraMap ℚ ℝ ∘ pascalMiddleVec N`. -/
theorem pascalMiddleVec_spec_real {N : ℕ} (hN : Odd N) :
    let u := WithLp.ofLp (pascalJacobiSortedBasis N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩)
    (u ⟨0, by obtain ⟨k, rfl⟩ := hN; omega⟩)⁻¹ • u = algebraMap ℚ ℝ ∘ pascalMiddleVec N := by
  intro u
  have hNpos : 0 < N := by obtain ⟨k, rfl⟩ := hN; omega
  have hu :
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℝ)) (((N : ℝ) ^ 2 - 1) / 2) u := by
    rw [← pascalJacobiSortedEig_middle hN]
    exact hasEigenvector_pascalJacobiSortedBasis N ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  have huEq : pascalJacobi N ℝ *ᵥ u = (((N : ℝ) ^ 2 - 1) / 2) • u := by
    simpa only [Matrix.toLin'_apply] using hu.apply_eq_smul
  let w : Fin N → ℝ := (u ⟨0, hNpos⟩)⁻¹ • u
  have hw_eig : pascalJacobi N ℝ *ᵥ w = (((N : ℝ) ^ 2 - 1) / 2) • w := by
    rw [Matrix.mulVec_smul, huEq, smul_comm]
  have hw0 : w ⟨0, hNpos⟩ = 1 := inv_mul_cancel₀ (eigenvector_pascalJacobi_zero_ne_zero hNpos hu)
  suffices hall : ∀ k (hk : k < N), w ⟨k, hk⟩ = (pascalMiddleSeq N k : ℝ) by
    ext ⟨k, hk⟩; exact hall k hk
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simpa only [pascalMiddleSeq_zero, Rat.cast_one] using hw0
    | 1 =>
      have hrow := congr_fun hw_eig ⟨0, hNpos⟩
      rw [mulVec_pascalJacobi_apply, Pi.smul_apply, smul_eq_mul, hw0] at hrow
      have hne := pascalJacobi_succ_right_ne_zero (R := ℝ) hNpos hk
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add, pascalJacobi_apply_diag, Nat.cast_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero,
        hk, pascalJacobi_apply_succ_right, Nat.cast_one, one_pow, one_mul, mul_one] at hrow hne
      have hw1 : w ⟨1, hk⟩ = 1 / 2 := mul_left_cancel₀ hne (by linarith)
      simpa only [pascalMiddleSeq_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hw1
    | m + 2 =>
      have hm : m < N := by omega
      have hm1 : m + 1 < N := by omega
      have hrow := congr_fun hw_eig ⟨m + 1, hm1⟩
      rw [mulVec_pascalJacobi_apply, Pi.smul_apply, smul_eq_mul] at hrow
      have hdenom_ne := pascalJacobi_succ_right_ne_zero (R := ℝ) hm1 hk
      simp only [Nat.succ_pos m, hk, ↓reduceDIte, Nat.add_sub_cancel,
        pascalJacobi_apply_succ_left, pascalJacobi_apply_diag,
        pascalJacobi_apply_succ_right] at hrow hdenom_ne
      rw [ih m (by omega) hm, ih (m + 1) (by omega) hm1] at hrow
      have hdenom_ne' : ((m : ℝ) + 2) * ((N : ℝ) ^ 2 - ((m : ℝ) + 2) ^ 2) ≠ 0 := by
        convert hdenom_ne using 1; push_cast; ring
      rw [pascalMiddleSeq_succ_succ hk]; push_cast at hrow ⊢
      rw [eq_div_iff hdenom_ne']; linarith

private lemma mulVec_pascalMiddleVec_rat {N : ℕ} (hN : Odd N) :
    pascalJacobi N ℚ *ᵥ pascalMiddleVec N = (((N : ℚ) ^ 2 - 1) / 2) • pascalMiddleVec N ∧
      binomialTransformMatrix N ℚ *ᵥ pascalMiddleVec N = pascalMiddleVec N ∧
      symmPascal N ℚ *ᵥ pascalMiddleVec N = pascalMiddleVec N := by
  have hNpos : 0 < N := by obtain ⟨k, rfl⟩ := hN; omega
  let m : Fin N := ⟨(N - 1) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  let u : Fin N → ℝ := WithLp.ofLp (pascalJacobiSortedBasis N m)
  have hspec : (u ⟨0, hNpos⟩)⁻¹ • u = algebraMap ℚ ℝ ∘ pascalMiddleVec N :=
    pascalMiddleVec_spec_real hN
  have hdesc : ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : ℚ),
      M.map (algebraMap ℚ ℝ) *ᵥ u = (algebraMap ℚ ℝ q) • u →
        M *ᵥ pascalMiddleVec N = q • pascalMiddleVec N := by
    intro M q hMu
    ext i
    apply (algebraMap ℚ ℝ).injective
    have h1 : M.map (algebraMap ℚ ℝ) *ᵥ (algebraMap ℚ ℝ ∘ pascalMiddleVec N) =
        (algebraMap ℚ ℝ q) • (algebraMap ℚ ℝ ∘ pascalMiddleVec N) := by
      rw [← hspec, Matrix.mulVec_smul, hMu, smul_comm]
    have hi := congr_fun h1 i
    rw [map_mulVec_comp] at hi
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul] using hi
  refine ⟨hdesc (pascalJacobi N ℚ) (((N : ℚ) ^ 2 - 1) / 2) ?_, ?_, ?_⟩
  · rw [map_pascalJacobi, show algebraMap ℚ ℝ (((N : ℚ) ^ 2 - 1) / 2) = ((N : ℝ) ^ 2 - 1) / 2 by
      simp, ← pascalJacobiSortedEig_middle hN]
    exact mulVec_pascalJacobiSortedBasis N m
  · simpa only [one_smul] using hdesc (binomialTransformMatrix N ℚ) 1 (by
      rw [map_binomialTransformMatrix, map_one, one_smul]
      exact binomialTransformMatrix_mulVec_middle_real hN)
  · simpa only [one_smul] using hdesc (symmPascal N ℚ) 1 (by
      rw [map_symmPascal, map_one, one_smul]
      exact symmPascal_mulVec_middle_real hN)

/-- For odd `N`, the rational recurrence vector `pascalMiddleVec N` is an `((N^2 - 1) / 2)`-
eigenvector of `pascalJacobi N ℚ`. -/
theorem hasEigenvector_pascalJacobi_pascalMiddleVec {N : ℕ} (hN : Odd N) :
    Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℚ)) (((N : ℚ) ^ 2 - 1) / 2)
      (pascalMiddleVec N) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr (mulVec_pascalMiddleVec_rat hN).1, fun hzero ↦ ?_⟩
  have h0 := congr_fun hzero ⟨0, by obtain ⟨k, rfl⟩ := hN; omega⟩
  simp at h0

/-- For odd `N` and any characteristic-zero field `K`, `algebraMap ℚ K ∘ pascalMiddleVec N` is an
`((N^2 - 1) / 2)`-eigenvector of `pascalJacobi N K`. -/
theorem hasEigenvector_pascalJacobi_map_pascalMiddleVec {N : ℕ} {K : Type*} [Field K] [CharZero K]
    (hN : Odd N) :
    Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) (((N : K) ^ 2 - 1) / 2)
      (algebraMap ℚ K ∘ pascalMiddleVec N) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hzero ↦ ?_⟩
  · change pascalJacobi N K *ᵥ (algebraMap ℚ K ∘ pascalMiddleVec N) =
      (((N : K) ^ 2 - 1) / 2) • (algebraMap ℚ K ∘ pascalMiddleVec N)
    rw [← map_pascalJacobi N ℚ (algebraMap ℚ K), map_mulVec_comp,
      (mulVec_pascalMiddleVec_rat hN).1]
    ext i; simp
  · have h0 := congr_fun hzero ⟨0, by obtain ⟨k, rfl⟩ := hN; omega⟩
    simp at h0

/-- Uniqueness of the rational middle eigenvector: over any characteristic-zero field `K`, every
vector `v` in the `((N^2 - 1) / 2)`-eigenspace of `pascalJacobi N K` (for odd `N`) is the scalar
multiple `v 0 • (algebraMap ℚ K ∘ pascalMiddleVec N)`. -/
theorem eq_smul_pascalMiddleVec_of_mem_eigenspace {N : ℕ} {K : Type*} [Field K] [CharZero K]
    (hN : Odd N) {v : Fin N → K}
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) (((N : K) ^ 2 - 1) / 2)) :
    v = v ⟨0, by obtain ⟨k, rfl⟩ := hN; omega⟩ • (algebraMap ℚ K ∘ pascalMiddleVec N) := by
  have hsmul := eq_smul_of_mem_eigenspace_pascalJacobi (by obtain ⟨k, rfl⟩ := hN; omega)
    (hasEigenvector_pascalJacobi_map_pascalMiddleVec (K := K) hN) hv
  simpa only [Function.comp_apply, pascalMiddleVec_zero, map_one, div_one] using hsmul

/-- Over any characteristic-zero field `K`, every `((N^2 - 1) / 2)`-eigenvector `v` of
`pascalJacobi N K` is automatically a `+1`-eigenvector of `binomialTransformMatrix N K`. -/
theorem hasEigenvector_binomialTransformMatrix_of_middle {N : ℕ} {K : Type*} [Field K] [CharZero K]
    {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K))
      (((N : K) ^ 2 - 1) / 2) v) :
    Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix N K)) 1 v := by
  have hN : Odd N :=
    hasEigenvalue_pascalJacobi_middle_iff.mp (Module.End.hasEigenvalue_of_hasEigenvector hv)
  have hvEq := eq_smul_pascalMiddleVec_of_mem_eigenspace hN hv.1
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
  change binomialTransformMatrix N K *ᵥ v = (1 : K) • v
  rw [hvEq, Matrix.mulVec_smul, ← map_binomialTransformMatrix (R := ℚ) (algebraMap ℚ K),
    map_mulVec_comp, (mulVec_pascalMiddleVec_rat hN).2.1, one_smul]

/-- Over any characteristic-zero field `K`, every `((N^2 - 1) / 2)`-eigenvector `v` of
`pascalJacobi N K` is automatically a `1`-eigenvector of the symmetric Pascal matrix
`symmPascal N K`. -/
theorem hasEigenvector_symmPascal_one_of_middle {N : ℕ} {K : Type*} [Field K] [CharZero K]
    {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K))
      (((N : K) ^ 2 - 1) / 2) v) :
    Module.End.HasEigenvector (Matrix.toLin' (symmPascal N K)) 1 v := by
  have hN : Odd N :=
    hasEigenvalue_pascalJacobi_middle_iff.mp (Module.End.hasEigenvalue_of_hasEigenvector hv)
  have hvEq := eq_smul_pascalMiddleVec_of_mem_eigenspace hN hv.1
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
  change symmPascal N K *ᵥ v = (1 : K) • v
  rw [hvEq, Matrix.mulVec_smul, ← map_symmPascal (R := ℚ) (algebraMap ℚ K),
    map_mulVec_comp, (mulVec_pascalMiddleVec_rat hN).2.2, one_smul]

/-- When `N` is odd, `1` is an eigenvalue of `symmPascal N K` over every characteristic-zero
field `K`. -/
theorem hasEigenvalue_symmPascal_one_of_odd {N : ℕ} {K : Type*} [Field K] [CharZero K]
    (hN : Odd N) :
    Module.End.HasEigenvalue (Matrix.toLin' (symmPascal N K)) 1 :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (hasEigenvector_symmPascal_one_of_middle
      (hasEigenvector_pascalJacobi_map_pascalMiddleVec (K := K) hN))

end RationalLiftAndRemark44

/-! ### 7. Concrete odd and even witnesses (`N = 1, 3, 4, 5`) -/

section ConcreteWitnesses

/-- Concrete `N = 1` witness: `pascalMiddleVec 1 = ![1]` is simultaneously a `0`-eigenvector of
$J_1$, a `1`-eigenvector of $T_1$, and a `1`-eigenvector of $B_1$. -/
theorem pascalMiddleVec_one_witness :
    pascalMiddleVec 1 = ![1] ∧
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi 1 ℚ)) 0 (pascalMiddleVec 1) ∧
      Module.End.HasEigenvector (Matrix.toLin' (symmPascal 1 ℚ)) 1 (pascalMiddleVec 1) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 1 ℚ)) 1
        (pascalMiddleVec 1) := by
  have hJ0 := hasEigenvector_pascalJacobi_pascalMiddleVec (⟨0, rfl⟩ : Odd 1)
  exact ⟨by ext i; fin_cases i; rfl, (show (((1 : ℕ) : ℚ) ^ 2 - 1) / 2 = 0 by norm_num) ▸ hJ0,
    hasEigenvector_symmPascal_one_of_middle hJ0,
    hasEigenvector_binomialTransformMatrix_of_middle hJ0⟩

/-- Concrete `N = 3` witness: `pascalMiddleVec 3 = ![1, 1 / 2, -(1 / 2)]` is simultaneously a
`4`-eigenvector of $J_3$, a `1`-eigenvector of $T_3$, and a `1`-eigenvector of $B_3$. -/
theorem pascalMiddleVec_three_witness :
    pascalMiddleVec 3 = ![1, 1 / 2, -(1 / 2)] ∧
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi 3 ℚ)) 4 (pascalMiddleVec 3) ∧
      Module.End.HasEigenvector (Matrix.toLin' (symmPascal 3 ℚ)) 1 (pascalMiddleVec 3) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 3 ℚ)) 1
        (pascalMiddleVec 3) := by
  have hJ0 := hasEigenvector_pascalJacobi_pascalMiddleVec (⟨1, rfl⟩ : Odd 3)
  have hvec : pascalMiddleVec 3 = ![1, 1 / 2, -(1 / 2)] := by
    ext i; fin_cases i
    · rfl
    · rfl
    · change pascalMiddleSeq 3 2 = -(1 / 2)
      rw [pascalMiddleSeq_succ_succ (by decide : 0 + 2 < 3)]; norm_num
  exact ⟨hvec, (show (((3 : ℕ) : ℚ) ^ 2 - 1) / 2 = 4 by norm_num) ▸ hJ0,
    hasEigenvector_symmPascal_one_of_middle hJ0,
    hasEigenvector_binomialTransformMatrix_of_middle hJ0⟩

/-- Concrete `N = 5` witness: `pascalMiddleVec 5 = ![1, 1 / 2, -(3 / 14), -(4 / 7), 2 / 7]` is
simultaneously a `12`-eigenvector of $J_5$, a `1`-eigenvector of $T_5$, and a `1`-eigenvector of
$B_5$, and `pascalJacobiSortedEig 5 ⟨2, _⟩ = 12`. -/
theorem pascalMiddleVec_five_witness :
    pascalMiddleVec 5 = ![1, 1 / 2, -(3 / 14), -(4 / 7), 2 / 7] ∧
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi 5 ℚ)) 12 (pascalMiddleVec 5) ∧
      Module.End.HasEigenvector (Matrix.toLin' (symmPascal 5 ℚ)) 1 (pascalMiddleVec 5) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 5 ℚ)) 1
        (pascalMiddleVec 5) ∧
      pascalJacobiSortedEig 5 ⟨2, by decide⟩ = 12 := by
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hJ0 := hasEigenvector_pascalJacobi_pascalMiddleVec hodd
  have hv2 : pascalMiddleSeq 5 2 = -(3 / 14) := by
    rw [pascalMiddleSeq_succ_succ (by decide : 0 + 2 < 5)]; norm_num
  have hv3 : pascalMiddleSeq 5 3 = -(4 / 7) := by
    rw [pascalMiddleSeq_succ_succ (by decide : 1 + 2 < 5), hv2]; norm_num
  have hv4 : pascalMiddleSeq 5 4 = 2 / 7 := by
    rw [pascalMiddleSeq_succ_succ (by decide : 2 + 2 < 5), hv2, hv3]; norm_num
  have hvec : pascalMiddleVec 5 = ![1, 1 / 2, -(3 / 14), -(4 / 7), 2 / 7] := by
    ext i; fin_cases i <;> first | rfl | exact hv2 | exact hv3 | exact hv4
  have heig5 : pascalJacobiSortedEig 5 ⟨2, by decide⟩ = 12 := by
    simpa only [show (((5 : ℕ) : ℝ) ^ 2 - 1) / 2 = 12 by norm_num] using
      pascalJacobiSortedEig_middle hodd
  exact ⟨hvec, (show (((5 : ℕ) : ℚ) ^ 2 - 1) / 2 = 12 by norm_num) ▸ hJ0,
    hasEigenvector_symmPascal_one_of_middle hJ0,
    hasEigenvector_binomialTransformMatrix_of_middle hJ0, heig5⟩

/-- Concrete even-dimension witness (`N = 4`): `15 / 2` is not an eigenvalue of `pascalJacobi 4 ℚ`,
while `binomialEigenvectorBasis 4` provides two `+1`-eigenvectors and two `-1`-eigenvectors of
`binomialTransformMatrix 4 ℝ`. -/
theorem binomialEigenvectorBasis_four_witness :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi 4 ℚ)) (((4 : ℚ) ^ 2 - 1) / 2) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 4 ℝ)) 1
        (binomialEigenvectorBasis 4 ⟨0, by decide⟩) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 4 ℝ)) 1
        (binomialEigenvectorBasis 4 ⟨1, by decide⟩) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 4 ℝ)) (-1)
        (binomialEigenvectorBasis 4 ⟨2, by decide⟩) ∧
      Module.End.HasEigenvector (Matrix.toLin' (binomialTransformMatrix 4 ℝ)) (-1)
        (binomialEigenvectorBasis 4 ⟨3, by decide⟩) :=
  ⟨fun h ↦ by obtain ⟨k, hk⟩ := hasEigenvalue_pascalJacobi_middle_iff.mp h; omega,
    by simpa using binomialEigenvectorBasis_hasEigenvector 4 ⟨0, by decide⟩,
    by simpa using binomialEigenvectorBasis_hasEigenvector 4 ⟨1, by decide⟩,
    by simpa using binomialEigenvectorBasis_hasEigenvector 4 ⟨2, by decide⟩,
    by simpa using binomialEigenvectorBasis_hasEigenvector 4 ⟨3, by decide⟩⟩

end ConcreteWitnesses

end

end Papers.arxiv_2407_21680
