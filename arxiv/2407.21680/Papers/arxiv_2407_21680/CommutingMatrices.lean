/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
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

public import Papers.arxiv_2407_21680.Bispectrality
public import Papers.arxiv_2407_21680.JacobiMatrices

/-!
# Matrices Commuting with the Pascal Matrix and the Dual Commuting Pair

Formalization of the Fourier-algebra criterion for difference operators whose semi-infinite matrix
representations commute with the semi-infinite symmetric Pascal matrix $T$, the difference-operator
lifts $L$ and $\widetilde{L}$ of the semi-infinite Jacobi matrices $J$ and $\widetilde{J}$ and
their generalized Fourier images $b_\psi(L)$ and $b_\psi(\widetilde{L})$, the commutation of $T$
with $J$, $\widetilde{J}$, and $N^2 J - \widetilde{J}$, the commutation of the finite $N \times N$
Pascal matrix $T_N$ with the Jacobi matrix $J_N$, the truncated Fourier-image matrix $b_\psi(J_N)$,
its signed reflection and similarity identities, and its commutation with the dual Pascal matrix
$S_N = \Psi_N^{\mathsf{T}} \Psi_N$.

## Main declarations

* `semiInfMul_diffOpMatrix_symmPascalInf_comm_iff`: for $L \in \mathcal{F}_x(\psi)$,
  $\pi(L) \star T = T \star \pi(L)$ iff $L^* \in \mathcal{F}_x(\psi)$ and
  $b_\psi(L^*) = b_\psi(L)^*$.
* `pascalJacobiDiffOp`, `pascalCubicJacobiDiffOp`, `pascalJacobiPencilDiffOp`,
  `pascalFourierMap_pascalJacobiDiffOp`, `pascalFourierMap_pascalCubicJacobiDiffOp`:
  difference-operator lifts $L$, $\widetilde{L}$, and $N^2 L - \widetilde{L}$, their matrix
  representations and `star`-invariance, membership in `leftFourierSubalgebra`, and explicit
  Fourier images.
* `semiInfMul_pascalJacobiInf_symmPascalInf`, `semiInfMul_pascalCubicJacobiInf_symmPascalInf`,
  `semiInfMul_pascalJacobiPencilInf_symmPascalInf`, `commute_symmPascal_pascalJacobi`,
  `commute_pascalJacobi_symmPascal`, `symmPascal_commutes_jacobi_main`: semi-infinite and finite
  Pascal–Jacobi commutation over commutative rings and the unified real main theorem.
* `fourierPascalJacobi`, `fourierPascalJacobi_eq`, `pascalJacobi_mul_lowerPascal`,
  `invLowerPascalInf`, `diffOpMatrix_pascalFourierMap`,
  `fourierPascalJacobi_eq_conj_lowerPascal`, `inv_lowerPascal_mul_pascalJacobi_mul_lowerPascal`,
  `pascalJacobi_mul_binomialTransformMatrix`, `binomialTransformMatrix_conj_pascalJacobi`,
  `commute_fourierPascalJacobi_dualPascal`, `commuting_pascal_three_int_witness`: the semi-infinite
  Fourier similarity $\pi(b_\psi(L)) = (\Psi^{-1} \star \pi(L) \star \Psi)^\intercal$, the
  truncated Fourier-image Jacobi matrix $b_\psi(J_N)$, its signed conjugation and similarity laws,
  intertwining with $\Psi_N$ and $\Psi_N \Lambda_N$, commutation with $S_N$, and concrete $N = 3$
  integral verification.

## Source correspondence

Corresponds to W. R. Casper and I. Zurrián, *The Pascal Matrix, Commuting Tridiagonal Operators
and Fourier Algebras* (`main.tex`):
* Section 1, Main Theorem (lines 312–334): `symmPascal_commutes_jacobi_main`.
* Section 3, Theorem 3.1 (`\label{tthm:commuting}`, lines 629–646):
  `semiInfMul_diffOpMatrix_symmPascalInf_comm_iff`.
* Section 3.1, lifts $L, \widetilde{L}$, Fourier images, Theorem 3.2 (`\label{T1}`, lines 650–725),
  and Theorem 3.3 (`\label{T2}`, lines 726–747): `pascalJacobiDiffOp`, `pascalCubicJacobiDiffOp`,
  `pascalFourierMap_pascalJacobiDiffOp`, `pascalFourierMap_pascalCubicJacobiDiffOp`,
  `semiInfMul_pascalJacobiInf_symmPascalInf`, `semiInfMul_pascalCubicJacobiInf_symmPascalInf`,
  `commute_symmPascal_pascalJacobi`.
* Section 3.2, dual commuting pair, Equation (`\label{bJ}`, line 787), Proposition 3.4
  (lines 795–804), Equation (`\label{inv}`, line 808), and $S_N = \Lambda_N T_N^{-1} \Lambda_N$
  (lines 810–813): `pascalJacobiPencilDiffOp`, `fourierPascalJacobi`, `fourierPascalJacobi_eq`,
  `pascalJacobi_mul_lowerPascal`, `commute_fourierPascalJacobi_dualPascal`,
  `commuting_pascal_three_int_witness`.
* Section 4 opening similarity identities and Equation (`\label{J_N}`, lines 824–831):
  `invLowerPascalInf`, `diffOpMatrix_pascalFourierMap`, `fourierPascalJacobi_eq_conj_lowerPascal`,
  `inv_lowerPascal_mul_pascalJacobi_mul_lowerPascal`, `pascalJacobi_mul_binomialTransformMatrix`,
  `binomialTransformMatrix_conj_pascalJacobi`.
-/

namespace Papers.arxiv_2407_21680

open scoped Matrix
open Matrix (altSignDiag altSignDiagInf altSignDiag_def altSignDiag_mul_self
  altSignDiag_conj_mul_lowerPascal binomialTransformInf binomialTransformInf_eq_semiInfMul
  binomialTransformMatrix binomialTransformMatrix_def binomialTransformMatrix_mul_self
  dualPascal dualPascal_def dualPascal_eq_altSignDiag_mul_inv_symmPascal inv_lowerPascal
  isColFiniteMatrix_transpose_lowerPascalInf isRowFiniteMatrix_lowerPascalInf
  isRowFiniteMatrix_binomialTransformInf lowerPascal lowerPascalInf lowerPascalInf_apply
  semiInfMul semiInfMul_binomialTransformInf_self semiInfMul_lowerPascalInf_left_inj
  submatrix_lowerPascalInf_fin submatrix_semiInfMul_fin_left submatrix_symmPascalInf_fin
  symmPascal symmPascalInf symmPascalInf_eq_semiInfMul)

/-! ### 1. Fourier-algebra criterion for commuting with the semi-infinite Pascal matrix -/

@[expose] public section

section CommutingCriterion
variable {R : Type*} [CommRing R]

/-- For an operator `L` in the left Fourier subalgebra of `pascalKernel R`, its semi-infinite
matrix representation `diffOpMatrix L.1` commutes with `Matrix.symmPascalInf R` under
`Matrix.semiInfMul` if and only if `star L.1` also belongs to the left Fourier subalgebra and its
generalized Fourier image equals `star (pascalFourierMap L).1`. -/
theorem semiInfMul_diffOpMatrix_symmPascalInf_comm_iff
    (L : leftFourierSubalgebra (pascalKernel R)) :
    Matrix.semiInfMul (diffOpMatrix L.1) (Matrix.symmPascalInf R) =
      Matrix.semiInfMul (Matrix.symmPascalInf R) (diffOpMatrix L.1) ↔
      ∃ hstar : star L.1 ∈ leftFourierSubalgebra (pascalKernel R),
        (pascalFourierMap ⟨star L.1, hstar⟩).1 = star (pascalFourierMap L).1 := by
  let Ψ := Matrix.lowerPascalInf R
  let B := diffOpMatrix (pascalFourierMap L).1
  have hLHS : Matrix.semiInfMul (diffOpMatrix L.1) (Matrix.symmPascalInf R) =
      Matrix.semiInfMul Ψ (Matrix.semiInfMul Bᵀ Ψᵀ) := by
    calc
      Matrix.semiInfMul (diffOpMatrix L.1) (Matrix.symmPascalInf R)
          = Matrix.semiInfMul (diffOpMatrix L.1) (Matrix.semiInfMul Ψ Ψᵀ) := by
              rw [Matrix.symmPascalInf_eq_semiInfMul]
      _ = Matrix.semiInfMul (Matrix.semiInfMul (diffOpMatrix L.1) Ψ) Ψᵀ :=
            (Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_diffOpMatrix L.1)
              (Matrix.isRowFiniteMatrix_lowerPascalInf R) Ψᵀ).symm
      _ = Matrix.semiInfMul (Matrix.semiInfMul Ψ Bᵀ) Ψᵀ := by
            rw [semiInfMul_diffOpMatrix_pascalFourierMap L]
      _ = Matrix.semiInfMul Ψ (Matrix.semiInfMul Bᵀ Ψᵀ) :=
            Matrix.semiInfMul_assoc_of_rowFinite_colFinite
              (Matrix.isRowFiniteMatrix_lowerPascalInf R) Bᵀ
              (Matrix.isColFiniteMatrix_transpose_lowerPascalInf R)
  have hRHS : Matrix.semiInfMul (Matrix.symmPascalInf R) (diffOpMatrix L.1) =
      Matrix.semiInfMul Ψ (Matrix.semiInfMul Ψᵀ (diffOpMatrix L.1)) := by
    calc
      Matrix.semiInfMul (Matrix.symmPascalInf R) (diffOpMatrix L.1)
          = Matrix.semiInfMul (Matrix.semiInfMul Ψ Ψᵀ) (diffOpMatrix L.1) := by
              rw [Matrix.symmPascalInf_eq_semiInfMul]
      _ = Matrix.semiInfMul Ψ (Matrix.semiInfMul Ψᵀ (diffOpMatrix L.1)) :=
            Matrix.semiInfMul_assoc_of_colFinite_right Ψ
              (Matrix.isColFiniteMatrix_transpose_lowerPascalInf R)
              (isColFiniteMatrix_diffOpMatrix L.1)
  have hB : B = (diffOpMatrix (star (pascalFourierMap L).1))ᵀ := by
    rw [diffOpMatrix_star, Matrix.transpose_transpose]
  rw [hLHS, hRHS, Matrix.semiInfMul_lowerPascalInf_left_inj, ← Matrix.transpose_injective.eq_iff,
    Matrix.transpose_semiInfMul, Matrix.transpose_semiInfMul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, eq_comm, ← diffOpMatrix_star L.1, hB,
    ← actLeftKernel_eq_actRightKernel_iff_semiInfMul (star L.1) (star (pascalFourierMap L).1)]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, coe_pascalFourierMap_eq_iff.mpr h⟩,
    fun ⟨_, h⟩ ↦ coe_pascalFourierMap_eq_iff.mp h⟩

private lemma semiInfMul_diffOpMatrix_symmPascalInf_of_star_eq
    (L : leftFourierSubalgebra (pascalKernel R)) (hL : star L.1 = L.1)
    (hb : star (pascalFourierMap L).1 = (pascalFourierMap L).1) :
    Matrix.semiInfMul (diffOpMatrix L.1) (Matrix.symmPascalInf R) =
      Matrix.semiInfMul (Matrix.symmPascalInf R) (diffOpMatrix L.1) := by
  refine (semiInfMul_diffOpMatrix_symmPascalInf_comm_iff L).mpr ⟨hL.symm ▸ L.2, ?_⟩
  rw [show (⟨star L.1, hL.symm ▸ L.2⟩ : leftFourierSubalgebra (pascalKernel R)) = L from
    Subtype.ext hL, hb]

end CommutingCriterion

/-! ### 2. Difference-operator lifts $L$ and $\widetilde{L}$ and their Fourier images -/

section JacobiDiffOps
variable (R : Type*) [CommRing R]

/-- The second-order symmetric difference operator $L = \delta_x x - x + x \delta_x^*$ whose
semi-infinite matrix representation is the Jacobi matrix `pascalJacobiInf R`. -/
def pascalJacobiDiffOp : differenceSubalgebra R :=
  shiftDiffOp R * coordDiffOp R - coordDiffOp R + coordDiffOp R * adjShiftDiffOp R

theorem pascalJacobiDiffOp_def :
    pascalJacobiDiffOp R =
      shiftDiffOp R * coordDiffOp R - coordDiffOp R + coordDiffOp R * adjShiftDiffOp R := rfl

/-- The cubic-coefficient symmetric difference operator
$\widetilde{L} = \delta_x x^3 - (2x^3 + 3x^2 + 2x) + x^3 \delta_x^*$ whose semi-infinite matrix
representation is the cubic Jacobi matrix `pascalCubicJacobiInf R`. -/
def pascalCubicJacobiDiffOp : differenceSubalgebra R :=
  shiftDiffOp R * coordDiffOp R ^ 3 -
    (2 * coordDiffOp R ^ 3 + 3 * coordDiffOp R ^ 2 + 2 * coordDiffOp R) +
    coordDiffOp R ^ 3 * adjShiftDiffOp R

theorem pascalCubicJacobiDiffOp_def :
    pascalCubicJacobiDiffOp R =
      shiftDiffOp R * coordDiffOp R ^ 3 -
        (2 * coordDiffOp R ^ 3 + 3 * coordDiffOp R ^ 2 + 2 * coordDiffOp R) +
        coordDiffOp R ^ 3 * adjShiftDiffOp R := rfl

private lemma ofNat_mul_diffOp (n : ℕ) [n.AtLeastTwo] (L : differenceSubalgebra R) :
    (ofNat(n) : differenceSubalgebra R) * L = (ofNat(n) : R) • L := by
  rw [← map_ofNat (algebraMap R (differenceSubalgebra R)) n, Algebra.smul_def]

private lemma coordDiffOp_pow_apply (m : ℕ) (f : ℕ → R) (x : ℕ) :
    (coordDiffOp R ^ m).1 f x = (x : R) ^ m * f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, coordDiffOp_apply, ih]; ring

private lemma diffOpMatrix_coordDiffOp_pow_apply (m j k : ℕ) :
    diffOpMatrix (coordDiffOp R ^ m) j k = if j = k then (j : R) ^ m else 0 := by
  rw [diffOpMatrix_apply, coordDiffOp_pow_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma diffOpMatrix_coordDiffOp_apply (j k : ℕ) :
    diffOpMatrix (coordDiffOp R) j k = if j = k then (j : R) else 0 := by
  simpa only [pow_one] using diffOpMatrix_coordDiffOp_pow_apply R 1 j k

private lemma diffOpMatrix_shiftDiffOp_mul_coordDiffOp_pow_apply (m j k : ℕ) :
    diffOpMatrix (shiftDiffOp R * coordDiffOp R ^ m) j k =
      if j + 1 = k then ((j + 1 : ℕ) : R) ^ m else 0 := by
  rw [diffOpMatrix_apply, Subalgebra.coe_mul, mul_apply_eq_comp, shiftDiffOp_apply,
    coordDiffOp_pow_apply]
  by_cases hjk : j + 1 = k
  · subst hjk; simp
  · simp [hjk]

private lemma diffOpMatrix_coordDiffOp_pow_mul_adjShiftDiffOp_apply (m j k : ℕ) :
    diffOpMatrix (coordDiffOp R ^ m * adjShiftDiffOp R) j k =
      if k + 1 = j then ((k + 1 : ℕ) : R) ^ m else 0 := by
  rw [diffOpMatrix_apply, Subalgebra.coe_mul, mul_apply_eq_comp, coordDiffOp_pow_apply,
    adjShiftDiffOp_apply]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkj : k + 1 = j + 1
    · rw [Nat.add_right_cancel hkj]; simp
    · simp only [hkj, ↓reduceIte, Pi.single_eq_of_ne (show j ≠ k by omega), mul_zero]

/-- The semi-infinite matrix representation of `pascalJacobiDiffOp R` is `pascalJacobiInf R`.
-/
@[simp] theorem diffOpMatrix_pascalJacobiDiffOp :
    diffOpMatrix (pascalJacobiDiffOp R) = pascalJacobiInf R := by
  ext j k
  have h1 := diffOpMatrix_shiftDiffOp_mul_coordDiffOp_pow_apply R 1 j k
  have hm1 := diffOpMatrix_coordDiffOp_pow_mul_adjShiftDiffOp_apply R 1 j k
  simp only [pow_one] at h1 hm1
  rw [pascalJacobiDiffOp_def, diffOpMatrix_add, diffOpMatrix_sub, Matrix.add_apply,
    Matrix.sub_apply, h1, diffOpMatrix_coordDiffOp_apply, hm1, pascalJacobiInf_apply]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  rcases eq_or_ne (j + 1) k with rfl | hj1
  · simp [show j + 1 + 1 ≠ j by omega]
  rcases eq_or_ne (k + 1) j with rfl | hk1
  · simp [hj1]
  · simp [hjk, hj1, hk1]

/-- The semi-infinite matrix representation of `pascalCubicJacobiDiffOp R` is
`pascalCubicJacobiInf R`. -/
@[simp] theorem diffOpMatrix_pascalCubicJacobiDiffOp :
    diffOpMatrix (pascalCubicJacobiDiffOp R) = pascalCubicJacobiInf R := by
  ext j k
  rw [pascalCubicJacobiDiffOp_def]
  simp only [ofNat_mul_diffOp, diffOpMatrix_add, diffOpMatrix_sub, diffOpMatrix_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diffOpMatrix_shiftDiffOp_mul_coordDiffOp_pow_apply, diffOpMatrix_coordDiffOp_pow_apply,
    diffOpMatrix_coordDiffOp_apply, diffOpMatrix_coordDiffOp_pow_mul_adjShiftDiffOp_apply,
    pascalCubicJacobiInf_apply]
  rcases eq_or_ne j k with rfl | hjk
  · simp only [↓reduceIte, show j + 1 ≠ j by omega]; ring
  rcases eq_or_ne (j + 1) k with rfl | hj1
  · simp only [hjk, ↓reduceIte, show j + 1 + 1 ≠ j by omega]; ring
  rcases eq_or_ne (k + 1) j with rfl | hk1
  · simp only [hjk, hj1, ↓reduceIte]; ring
  · simp only [hjk, hj1, hk1, ↓reduceIte]; ring

/-- `pascalJacobiDiffOp R` is fixed by the transpose `*`-anti-involution. -/
@[simp] theorem star_pascalJacobiDiffOp :
    star (pascalJacobiDiffOp R) = pascalJacobiDiffOp R :=
  diffOpMatrix_injective <| by
    rw [diffOpMatrix_star, diffOpMatrix_pascalJacobiDiffOp, transpose_pascalJacobiInf]

/-- `pascalCubicJacobiDiffOp R` is fixed by the transpose `*`-anti-involution. -/
@[simp] theorem star_pascalCubicJacobiDiffOp :
    star (pascalCubicJacobiDiffOp R) = pascalCubicJacobiDiffOp R :=
  diffOpMatrix_injective <| by
    rw [diffOpMatrix_star, diffOpMatrix_pascalCubicJacobiDiffOp,
      transpose_pascalCubicJacobiInf]

private def fourierGenSet : Set (differenceSubalgebra R) :=
  {coordDiffOp R, shiftDiffOp R, coordDiffOp R * adjShiftDiffOp R}

private lemma gens_mem_adjoin :
    coordDiffOp R ∈ Algebra.adjoin R (fourierGenSet R) ∧
      shiftDiffOp R ∈ Algebra.adjoin R (fourierGenSet R) ∧
      coordDiffOp R * adjShiftDiffOp R ∈ Algebra.adjoin R (fourierGenSet R) :=
  ⟨Algebra.subset_adjoin (by simp [fourierGenSet]),
    Algebra.subset_adjoin (by simp [fourierGenSet]),
    Algebra.subset_adjoin (by simp [fourierGenSet])⟩

/-- `pascalJacobiDiffOp R` belongs to the left Fourier subalgebra `𝓕_x(ψ)` of `pascalKernel R`. -/
theorem pascalJacobiDiffOp_mem_leftFourierSubalgebra :
    pascalJacobiDiffOp R ∈ leftFourierSubalgebra (pascalKernel R) := by
  obtain ⟨hx, hd, hxd⟩ := gens_mem_adjoin R
  rw [pascalJacobiDiffOp_def]
  exact adjoin_le_leftFourierSubalgebra R (add_mem (sub_mem (mul_mem hd hx) hx) hxd)

/-- `pascalCubicJacobiDiffOp R` belongs to the left Fourier subalgebra `𝓕_x(ψ)` of
`pascalKernel R`. -/
theorem pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra :
    pascalCubicJacobiDiffOp R ∈ leftFourierSubalgebra (pascalKernel R) := by
  obtain ⟨hx, hd, hxd⟩ := gens_mem_adjoin R
  have hfact : coordDiffOp R ^ 3 * adjShiftDiffOp R =
      coordDiffOp R ^ 2 * (coordDiffOp R * adjShiftDiffOp R) := by rw [pow_succ, mul_assoc]
  rw [pascalCubicJacobiDiffOp_def, hfact]
  refine adjoin_le_leftFourierSubalgebra R
    (add_mem (sub_mem (mul_mem hd (pow_mem hx 3)) ?_) (mul_mem (pow_mem hx 2) hxd))
  exact add_mem (add_mem (mul_mem (Subalgebra.natCast_mem _ 2) (pow_mem hx 3))
    (mul_mem (Subalgebra.natCast_mem _ 3) (pow_mem hx 2)))
    (mul_mem (Subalgebra.natCast_mem _ 2) hx)

private def coordFourierGen : leftFourierSubalgebra (pascalKernel R) :=
  ⟨coordDiffOp R, coordDiffOp_mem_leftFourierSubalgebra R⟩

private def shiftFourierGen : leftFourierSubalgebra (pascalKernel R) :=
  ⟨shiftDiffOp R, shiftDiffOp_mem_leftFourierSubalgebra R⟩

private def adjShiftFourierGen : leftFourierSubalgebra (pascalKernel R) :=
  ⟨coordDiffOp R * adjShiftDiffOp R, coordDiffOp_mul_adjShiftDiffOp_mem_leftFourierSubalgebra R⟩

/-- Generalized Fourier image of `pascalJacobiDiffOp R`:
$b_\psi(L) = y \delta_y^* + y + 1 + \delta_y y$. -/
theorem pascalFourierMap_pascalJacobiDiffOp :
    (pascalFourierMap ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      coordDiffOp R * adjShiftDiffOp R + coordDiffOp R + 1 + shiftDiffOp R * coordDiffOp R := by
  have hsub : (⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩ :
      leftFourierSubalgebra (pascalKernel R)) =
      shiftFourierGen R * coordFourierGen R - coordFourierGen R + adjShiftFourierGen R :=
    Subtype.ext (pascalJacobiDiffOp_def R)
  rw [hsub, pascalFourierMap_add, pascalFourierMap_sub, pascalFourierMap_mul]
  simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, coordFourierGen,
    shiftFourierGen, adjShiftFourierGen, pascalFourierMap_coordDiffOp, pascalFourierMap_shiftDiffOp,
    pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp]
  apply Subtype.ext; ext f y
  simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one,
    LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
    Pi.add_apply, Pi.sub_apply, coordDiffOp_apply, shiftDiffOp_apply, adjShiftDiffOp_apply]
  cases y with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]; ring

/-- The Fourier image $b_\psi(L)$ is fixed by `star`. -/
@[simp] theorem star_pascalFourierMap_pascalJacobiDiffOp :
    star (pascalFourierMap
      ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      (pascalFourierMap
        ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 := by
  rw [pascalFourierMap_pascalJacobiDiffOp]
  simp only [star_add, star_mul, star_one, star_coordDiffOp, star_shiftDiffOp, star_adjShiftDiffOp]
  abel

/-- Generalized Fourier image of `pascalCubicJacobiDiffOp R`:
$b_\psi(\widetilde{L}) = y^3 \delta_y^* + (1 + 2y + 3y^2 + 2y^3) + \delta_y y^3$. -/
theorem pascalFourierMap_pascalCubicJacobiDiffOp :
    (pascalFourierMap
      ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      coordDiffOp R ^ 3 * adjShiftDiffOp R +
        (1 + 2 * coordDiffOp R + 3 * coordDiffOp R ^ 2 + 2 * coordDiffOp R ^ 3) +
        shiftDiffOp R * coordDiffOp R ^ 3 := by
  have hsub : (⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩ :
      leftFourierSubalgebra (pascalKernel R)) =
      shiftFourierGen R * coordFourierGen R ^ 3 -
        ((2 : R) • coordFourierGen R ^ 3 + (3 : R) • coordFourierGen R ^ 2 +
          (2 : R) • coordFourierGen R) + coordFourierGen R ^ 2 * adjShiftFourierGen R := by
    apply Subtype.ext
    change pascalCubicJacobiDiffOp R = shiftDiffOp R * coordDiffOp R ^ 3 -
      ((2 : R) • coordDiffOp R ^ 3 + (3 : R) • coordDiffOp R ^ 2 + (2 : R) • coordDiffOp R) +
      coordDiffOp R ^ 2 * (coordDiffOp R * adjShiftDiffOp R)
    rw [pascalCubicJacobiDiffOp_def, ← mul_assoc (coordDiffOp R ^ 2), ← pow_succ]
    simp only [ofNat_mul_diffOp]
  rw [hsub]
  simp only [ofNat_mul_diffOp, pascalFourierMap_add, pascalFourierMap_sub, pascalFourierMap_mul,
    pascalFourierMap_pow, pascalFourierMap_smul, Subalgebra.coe_add, Subalgebra.coe_sub,
    Subalgebra.coe_mul, SubmonoidClass.coe_pow, SetLike.val_smul, coordFourierGen, shiftFourierGen,
    adjShiftFourierGen, pascalFourierMap_coordDiffOp, pascalFourierMap_shiftDiffOp,
    pascalFourierMap_coordDiffOp_mul_adjShiftDiffOp]
  apply Subtype.ext; ext f y
  simp only [pow_succ, pow_zero, one_mul, Subalgebra.coe_add, Subalgebra.coe_sub,
    Subalgebra.coe_mul, Subalgebra.coe_one, SetLike.val_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordDiffOp_apply, shiftDiffOp_apply,
    adjShiftDiffOp_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  cases y with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add]; ring
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]; ring

/-- The Fourier image $b_\psi(\widetilde{L})$ is fixed by `star`. -/
@[simp] theorem star_pascalFourierMap_pascalCubicJacobiDiffOp :
    star (pascalFourierMap
      ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 =
      (pascalFourierMap
        ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 := by
  rw [pascalFourierMap_pascalCubicJacobiDiffOp]
  simp only [ofNat_mul_diffOp, star_add, star_mul, star_pow, star_one, star_smul_diffOp,
    star_coordDiffOp, star_shiftDiffOp, star_adjShiftDiffOp]
  abel

end JacobiDiffOps

section PencilDiffOp
variable (N : ℕ) (R : Type*) [CommRing R]

/-- The difference-operator pencil $N^2 L - \widetilde{L}$ in the left Fourier subalgebra of
`pascalKernel R`. -/
def pascalJacobiPencilDiffOp : leftFourierSubalgebra (pascalKernel R) :=
  (N : R) ^ 2 • ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩ -
    ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩

theorem pascalJacobiPencilDiffOp_def :
    pascalJacobiPencilDiffOp N R =
      (N : R) ^ 2 • ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩ -
        ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩ := rfl

theorem coe_pascalJacobiPencilDiffOp :
    (pascalJacobiPencilDiffOp N R).1 =
      (N : R) ^ 2 • pascalJacobiDiffOp R - pascalCubicJacobiDiffOp R := rfl

theorem diffOpMatrix_pascalJacobiPencilDiffOp :
    diffOpMatrix (pascalJacobiPencilDiffOp N R).1 = pascalJacobiPencilInf N R := by
  rw [coe_pascalJacobiPencilDiffOp, diffOpMatrix_sub, diffOpMatrix_smul,
    diffOpMatrix_pascalJacobiDiffOp, diffOpMatrix_pascalCubicJacobiDiffOp,
    pascalJacobiPencilInf_def]

theorem star_pascalJacobiPencilDiffOp :
    star (pascalJacobiPencilDiffOp N R).1 = (pascalJacobiPencilDiffOp N R).1 := by
  rw [coe_pascalJacobiPencilDiffOp, star_sub, star_smul_diffOp, star_pascalJacobiDiffOp,
    star_pascalCubicJacobiDiffOp]

theorem pascalFourierMap_pascalJacobiPencilDiffOp :
    (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1 =
      (N : R) ^ 2 •
        (pascalFourierMap
          ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 -
        (pascalFourierMap
          ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 := by
  rw [pascalJacobiPencilDiffOp_def, pascalFourierMap_sub, pascalFourierMap_smul,
    Subalgebra.coe_sub, SetLike.val_smul]

theorem star_pascalFourierMap_pascalJacobiPencilDiffOp :
    star (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1 =
      (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1 := by
  rw [pascalFourierMap_pascalJacobiPencilDiffOp, star_sub, star_smul_diffOp,
    star_pascalFourierMap_pascalJacobiDiffOp, star_pascalFourierMap_pascalCubicJacobiDiffOp]

end PencilDiffOp

end

/-! ### 3. Semi-infinite and finite Pascal–Jacobi commutation and the main theorem -/

@[expose] public section

section SemiInfCommuting
variable (R : Type*) [CommRing R]

/-- The semi-infinite Jacobi matrix `pascalJacobiInf R` commutes with the semi-infinite symmetric
Pascal matrix `symmPascalInf R` under `semiInfMul`. -/
theorem semiInfMul_pascalJacobiInf_symmPascalInf :
    semiInfMul (pascalJacobiInf R) (symmPascalInf R) =
      semiInfMul (symmPascalInf R) (pascalJacobiInf R) := by
  rw [← diffOpMatrix_pascalJacobiDiffOp R]
  exact semiInfMul_diffOpMatrix_symmPascalInf_of_star_eq
    ⟨pascalJacobiDiffOp R, pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩
    (star_pascalJacobiDiffOp R) (star_pascalFourierMap_pascalJacobiDiffOp R)

/-- The semi-infinite cubic Jacobi matrix `pascalCubicJacobiInf R` commutes with the semi-infinite
symmetric Pascal matrix `symmPascalInf R` under `semiInfMul`. -/
theorem semiInfMul_pascalCubicJacobiInf_symmPascalInf :
    semiInfMul (pascalCubicJacobiInf R) (symmPascalInf R) =
      semiInfMul (symmPascalInf R) (pascalCubicJacobiInf R) := by
  rw [← diffOpMatrix_pascalCubicJacobiDiffOp R]
  exact semiInfMul_diffOpMatrix_symmPascalInf_of_star_eq
    ⟨pascalCubicJacobiDiffOp R, pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩
    (star_pascalCubicJacobiDiffOp R) (star_pascalFourierMap_pascalCubicJacobiDiffOp R)

end SemiInfCommuting

section FiniteAndPencilCommuting
variable (N : ℕ) (R : Type*) [CommRing R]

/-- The semi-infinite tridiagonal pencil `pascalJacobiPencilInf N R` ($N^2 J - \widetilde{J}$)
commutes with `symmPascalInf R` under `semiInfMul`. -/
theorem semiInfMul_pascalJacobiPencilInf_symmPascalInf :
    semiInfMul (pascalJacobiPencilInf N R) (symmPascalInf R) =
      semiInfMul (symmPascalInf R) (pascalJacobiPencilInf N R) := by
  rw [← diffOpMatrix_pascalJacobiPencilDiffOp N R]
  exact semiInfMul_diffOpMatrix_symmPascalInf_of_star_eq
    (pascalJacobiPencilDiffOp N R) (star_pascalJacobiPencilDiffOp N R)
    (star_pascalFourierMap_pascalJacobiPencilDiffOp N R)

/-- The finite $N \times N$ Jacobi matrix `pascalJacobi N R` ($J_N$) commutes with the $N \times N$
symmetric Pascal matrix `symmPascal N R` ($T_N$). -/
theorem commute_pascalJacobi_symmPascal :
    Commute (pascalJacobi N R) (symmPascal N R) := by
  change pascalJacobi N R * symmPascal N R = symmPascal N R * pascalJacobi N R
  have htrunc := congr_arg
    (fun M : Matrix ℕ ℕ R ↦ M.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ))
    (semiInfMul_pascalJacobiPencilInf_symmPascalInf N R)
  simpa only [submatrix_semiInfMul_pascalJacobiPencilInf_left,
    submatrix_semiInfMul_pascalJacobiPencilInf_right, submatrix_symmPascalInf_fin] using htrunc

/-- The finite $N \times N$ symmetric Pascal matrix `symmPascal N R` ($T_N$) commutes with the
$N \times N$ Jacobi matrix `pascalJacobi N R` ($J_N$). -/
theorem commute_symmPascal_pascalJacobi :
    Commute (symmPascal N R) (pascalJacobi N R) :=
  (commute_pascalJacobi_symmPascal N R).symm

end FiniteAndPencilCommuting

/-- Over `ℝ`, the semi-infinite Pascal matrix $T$ commutes under `semiInfMul` with both
semi-infinite Jacobi matrices $J$ and $\widetilde{J}$, and for every $N \in \mathbb{N}$ the
$N \times N$ symmetric Pascal matrix $T_N$ commutes with the $N \times N$ Jacobi matrix $J_N$. -/
theorem symmPascal_commutes_jacobi_main :
    semiInfMul (pascalJacobiInf ℝ) (symmPascalInf ℝ) =
      semiInfMul (symmPascalInf ℝ) (pascalJacobiInf ℝ) ∧
    semiInfMul (pascalCubicJacobiInf ℝ) (symmPascalInf ℝ) =
      semiInfMul (symmPascalInf ℝ) (pascalCubicJacobiInf ℝ) ∧
    ∀ N : ℕ, Commute (symmPascal N ℝ) (pascalJacobi N ℝ) :=
  ⟨semiInfMul_pascalJacobiInf_symmPascalInf ℝ,
    semiInfMul_pascalCubicJacobiInf_symmPascalInf ℝ,
    fun N ↦ commute_symmPascal_pascalJacobi N ℝ⟩

/-! ### 4. Dual commuting pair, Fourier-image Jacobi matrix $b_\psi(J_N)$, and similarity laws -/

section SemiInfFourierSimilarity

/-- The semi-infinite inverse lower-triangular Pascal matrix
$\Psi^{-1} = \Lambda \Psi \Lambda \in R^{\mathbb{N} \times \mathbb{N}}$, with $(j, k)$-entry
$(-1)^{j + k} \binom{j}{k}$. -/
def invLowerPascalInf (R : Type*) [Ring R] : Matrix ℕ ℕ R :=
  Matrix.of fun j k ↦ (-1 : R) ^ (j + k) * (Nat.choose j k : R)

theorem invLowerPascalInf_def (R : Type*) [Ring R] :
    invLowerPascalInf R = Matrix.of fun j k ↦ (-1 : R) ^ (j + k) * (Nat.choose j k : R) := rfl

@[simp, grind =] theorem invLowerPascalInf_apply (R : Type*) [Ring R] (j k : ℕ) :
    invLowerPascalInf R j k = (-1 : R) ^ (j + k) * (Nat.choose j k : R) := rfl

/-- `invLowerPascalInf R` is row-finite over any ring `R`. -/
theorem isRowFiniteMatrix_invLowerPascalInf (R : Type*) [Ring R] :
    (invLowerPascalInf R).IsRowFiniteMatrix := fun j ↦
  (Finset.finite_toSet (Finset.range (j + 1))).subset fun _ hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hk (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp hge))])

/-- Factorization `invLowerPascalInf R = semiInfMul (altSignDiagInf R) (binomialTransformInf R)`. -/
theorem invLowerPascalInf_eq_semiInfMul (R : Type*) [Ring R] :
    invLowerPascalInf R =
      semiInfMul (altSignDiagInf R) (binomialTransformInf R) := by
  ext j k
  rw [Matrix.semiInfMul_apply_eq_sum_of_subset (s := {j}) fun m hm ↦ by
    rw [Finset.mem_singleton]; by_contra hne; exact hm (by simp [Ne.symm hne])]
  simp [invLowerPascalInf_apply, pow_add, mul_assoc]

/-- Right-inverse identity $\Psi \star \Psi^{-1} = I_{\mathbb{N}}$. -/
@[simp] theorem semiInfMul_lowerPascalInf_invLowerPascalInf (R : Type*) [Ring R] :
    semiInfMul (lowerPascalInf R) (invLowerPascalInf R) = 1 := by
  rw [invLowerPascalInf_eq_semiInfMul,
    ← Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_lowerPascalInf R)
      (Matrix.hasFiniteBandwidth_altSignDiagInf R).isRowFiniteMatrix,
    ← binomialTransformInf_eq_semiInfMul, semiInfMul_binomialTransformInf_self]

/-- Left-inverse identity $\Psi^{-1} \star \Psi = I_{\mathbb{N}}$. -/
@[simp] theorem semiInfMul_invLowerPascalInf_lowerPascalInf (R : Type*) [Ring R] :
    semiInfMul (invLowerPascalInf R) (lowerPascalInf R) = 1 := by
  rw [← semiInfMul_lowerPascalInf_left_inj,
    ← Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_lowerPascalInf R)
      (isRowFiniteMatrix_invLowerPascalInf R),
    semiInfMul_lowerPascalInf_invLowerPascalInf, Matrix.one_semiInfMul, Matrix.semiInfMul_one]

/-- Explicit semi-infinite similarity formula for the generalized Fourier map:
$\pi(b_\psi(L)) = (\Psi^{-1} \star \pi(L) \star \Psi)^\intercal$ for every
$L \in \mathcal{F}_x(\psi)$. -/
theorem diffOpMatrix_pascalFourierMap {R : Type*} [CommRing R]
    (L : leftFourierSubalgebra (pascalKernel R)) :
    diffOpMatrix (pascalFourierMap L).1 =
      (semiInfMul (semiInfMul (invLowerPascalInf R) (diffOpMatrix L.1))
        (lowerPascalInf R))ᵀ := by
  rw [Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_invLowerPascalInf R)
      (isRowFiniteMatrix_diffOpMatrix L.1),
    semiInfMul_diffOpMatrix_pascalFourierMap L,
    ← Matrix.semiInfMul_assoc_of_rowFinite_left (isRowFiniteMatrix_invLowerPascalInf R)
      (isRowFiniteMatrix_lowerPascalInf R),
    semiInfMul_invLowerPascalInf_lowerPascalInf, Matrix.one_semiInfMul,
    Matrix.transpose_transpose]

end SemiInfFourierSimilarity

section DualCommutingPair
variable (N : ℕ) (R : Type*) [CommRing R]

/-- The $N \times N$ upper-left principal submatrix $b_\psi(J_N)$ of the semi-infinite matrix
representing the generalized Fourier image $N^2 b_\psi(L) - b_\psi(\widetilde{L})$. -/
noncomputable def fourierPascalJacobi : Matrix (Fin N) (Fin N) R :=
  (diffOpMatrix (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1).submatrix Fin.val Fin.val

theorem fourierPascalJacobi_def :
    fourierPascalJacobi N R =
      (diffOpMatrix (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1).submatrix
        Fin.val Fin.val := rfl

private lemma transpose_diffOpMatrix_fourierPencil :
    (diffOpMatrix (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1)ᵀ =
      diffOpMatrix (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1 := by
  rw [← diffOpMatrix_star, star_pascalFourierMap_pascalJacobiPencilDiffOp N R]

@[simp] theorem transpose_fourierPascalJacobi :
    (fourierPascalJacobi N R)ᵀ = fourierPascalJacobi N R := by
  ext j k
  rw [Matrix.transpose_apply, fourierPascalJacobi_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply, ← Matrix.transpose_apply (diffOpMatrix _),
    transpose_diffOpMatrix_fourierPencil]

/-- `fourierPascalJacobi N R` is symmetric over any commutative ring `R`. -/
theorem isSymm_fourierPascalJacobi : (fourierPascalJacobi N R).IsSymm :=
  transpose_fourierPascalJacobi N R

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← sq, pow_right_comm, neg_one_sq, one_pow]

private lemma diffOpMatrix_fourierPencil_apply (j k : ℕ) :
    diffOpMatrix (pascalFourierMap (pascalJacobiPencilDiffOp N R)).1 j k =
      -((-1 : R) ^ j * pascalJacobiPencilInf N R j k * (-1 : R) ^ k) +
        if j = k then (N : R) ^ 2 - 1 else 0 := by
  have hL : diffOpMatrix (pascalFourierMap ⟨pascalJacobiDiffOp R,
      pascalJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 j k =
        (if k + 1 = j then ((k + 1 : ℕ) : R) else 0) + (if j = k then (j : R) + 1 else 0) +
          (if j + 1 = k then ((j + 1 : ℕ) : R) else 0) := by
    have hp := diffOpMatrix_shiftDiffOp_mul_coordDiffOp_pow_apply R 1 j k
    have hm := diffOpMatrix_coordDiffOp_pow_mul_adjShiftDiffOp_apply R 1 j k
    simp only [pow_one] at hp hm
    rw [pascalFourierMap_pascalJacobiDiffOp, diffOpMatrix_add, diffOpMatrix_add, diffOpMatrix_add,
      diffOpMatrix_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, hm,
      diffOpMatrix_coordDiffOp_apply, Matrix.one_apply, hp]
    by_cases hjk : j = k <;> simp [hjk]
  have hC : diffOpMatrix (pascalFourierMap ⟨pascalCubicJacobiDiffOp R,
      pascalCubicJacobiDiffOp_mem_leftFourierSubalgebra R⟩).1 j k =
        (if k + 1 = j then ((k + 1 : ℕ) : R) ^ 3 else 0) +
          (if j = k then 1 + 2 * (j : R) + 3 * (j : R) ^ 2 + 2 * (j : R) ^ 3 else 0) +
          (if j + 1 = k then ((j + 1 : ℕ) : R) ^ 3 else 0) := by
    rw [pascalFourierMap_pascalCubicJacobiDiffOp]
    simp only [ofNat_mul_diffOp, diffOpMatrix_add, diffOpMatrix_smul, diffOpMatrix_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      diffOpMatrix_coordDiffOp_pow_mul_adjShiftDiffOp_apply, diffOpMatrix_coordDiffOp_apply,
      diffOpMatrix_coordDiffOp_pow_apply, diffOpMatrix_shiftDiffOp_mul_coordDiffOp_pow_apply]
    by_cases hjk : j = k <;> simp [hjk, add_assoc]
  rw [pascalFourierMap_pascalJacobiPencilDiffOp, diffOpMatrix_sub, diffOpMatrix_smul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hL, hC]
  rcases eq_or_ne j k with rfl | hjk
  · have hpow : (-1 : R) ^ j * pascalJacobiPencilInf N R j j * (-1 : R) ^ j =
        pascalJacobiPencilInf N R j j := by
      rw [mul_right_comm, neg_one_pow_mul_self R j, one_mul]
    rw [hpow, pascalJacobiPencilInf_apply_diag]
    simp only [↓reduceIte, show j + 1 ≠ j by omega]; ring
  rcases eq_or_ne (j + 1) k with rfl | hj1
  · have hpow : (-1 : R) ^ j * pascalJacobiPencilInf N R j (j + 1) * (-1 : R) ^ (j + 1) =
        -pascalJacobiPencilInf N R j (j + 1) := by
      calc (-1 : R) ^ j * pascalJacobiPencilInf N R j (j + 1) * (-1 : R) ^ (j + 1)
          = -((-1 : R) ^ j * (-1 : R) ^ j) * pascalJacobiPencilInf N R j (j + 1) := by
              rw [pow_succ]; ring
        _ = -pascalJacobiPencilInf N R j (j + 1) := by rw [neg_one_pow_mul_self R j, neg_one_mul]
    rw [hpow, pascalJacobiPencilInf_apply_succ_right]
    simp only [hjk, ↓reduceIte, show j + 1 + 1 ≠ j by omega]; ring
  rcases eq_or_ne (k + 1) j with rfl | hk1
  · have hpow : (-1 : R) ^ (k + 1) * pascalJacobiPencilInf N R (k + 1) k * (-1 : R) ^ k =
        -pascalJacobiPencilInf N R (k + 1) k := by
      calc (-1 : R) ^ (k + 1) * pascalJacobiPencilInf N R (k + 1) k * (-1 : R) ^ k
          = -((-1 : R) ^ k * (-1 : R) ^ k) * pascalJacobiPencilInf N R (k + 1) k := by
              rw [pow_succ]; ring
        _ = -pascalJacobiPencilInf N R (k + 1) k := by rw [neg_one_pow_mul_self R k, neg_one_mul]
    rw [hpow, pascalJacobiPencilInf_apply_succ_left]
    simp only [hjk, hj1, ↓reduceIte]; ring
  · rw [pascalJacobiPencilInf_apply_of_ne N R hjk hj1 hk1]; simp [hjk, hj1, hk1]

/-- Signed conjugation and scalar-shift formula for the Fourier-image Jacobi matrix:
$b_\psi(J_N) = -\Lambda_N J_N \Lambda_N + (N^2 - 1) I_N$. -/
theorem fourierPascalJacobi_eq :
    fourierPascalJacobi N R =
      -altSignDiag N R * pascalJacobi N R * altSignDiag N R +
        ((N : R) ^ 2 - 1) • (1 : Matrix (Fin N) (Fin N) R) := by
  ext j k
  rw [fourierPascalJacobi_def, Matrix.submatrix_apply, diffOpMatrix_fourierPencil_apply,
    Matrix.add_apply, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, altSignDiag_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    pascalJacobi_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Fin.val_ne_of_ne hjk]

/-- Finite intertwining relation $J_N \Psi_N = \Psi_N b_\psi(J_N)$ between `pascalJacobi N R`,
`lowerPascal N R`, and `fourierPascalJacobi N R`. -/
theorem pascalJacobi_mul_lowerPascal :
    pascalJacobi N R * lowerPascal N R = lowerPascal N R * fourierPascalJacobi N R := by
  have hint := semiInfMul_diffOpMatrix_pascalFourierMap (pascalJacobiPencilDiffOp N R)
  rw [diffOpMatrix_pascalJacobiPencilDiffOp N R, transpose_diffOpMatrix_fourierPencil N R] at hint
  have htrunc := congr_arg
    (fun M : Matrix ℕ ℕ R ↦ M.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ)) hint
  have hlow : ∀ i < N, ∀ j, N ≤ j → lowerPascalInf R i j = 0 := fun i hi j hj ↦ by
    rw [lowerPascalInf_apply, Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hi hj), Nat.cast_zero]
  simpa only [submatrix_semiInfMul_pascalJacobiPencilInf_left, submatrix_semiInfMul_fin_left hlow,
    submatrix_lowerPascalInf_fin, fourierPascalJacobi_def] using htrunc

/-- Similarity expression $b_\psi(J_N) = \Psi_N^{-1} J_N \Psi_N$ over any commutative ring `R`. -/
theorem fourierPascalJacobi_eq_conj_lowerPascal :
    fourierPascalJacobi N R = (lowerPascal N R)⁻¹ * pascalJacobi N R * lowerPascal N R := by
  have hleft : (lowerPascal N R)⁻¹ * lowerPascal N R = 1 := by
    rw [inv_lowerPascal, altSignDiag_conj_mul_lowerPascal]
  calc
    fourierPascalJacobi N R = 1 * fourierPascalJacobi N R := (Matrix.one_mul _).symm
    _ = (lowerPascal N R)⁻¹ * (lowerPascal N R * fourierPascalJacobi N R) := by
          rw [← Matrix.mul_assoc, hleft]
    _ = (lowerPascal N R)⁻¹ * (pascalJacobi N R * lowerPascal N R) := by
          rw [pascalJacobi_mul_lowerPascal]
    _ = (lowerPascal N R)⁻¹ * pascalJacobi N R * lowerPascal N R := (Matrix.mul_assoc _ _ _).symm

/-- Conjugation of `pascalJacobi N R` by `lowerPascal N R` yields the signed reflection formula
$\Psi_N^{-1} J_N \Psi_N = -\Lambda_N J_N \Lambda_N + (N^2 - 1) I_N$. -/
theorem inv_lowerPascal_mul_pascalJacobi_mul_lowerPascal :
    (lowerPascal N R)⁻¹ * pascalJacobi N R * lowerPascal N R =
      -altSignDiag N R * pascalJacobi N R * altSignDiag N R +
        ((N : R) ^ 2 - 1) • (1 : Matrix (Fin N) (Fin N) R) :=
  (fourierPascalJacobi_eq_conj_lowerPascal N R).symm.trans (fourierPascalJacobi_eq N R)

/-- Intertwining of `pascalJacobi N R` with the finite binomial transform matrix
$B_N = \Psi_N \Lambda_N$: $J_N B_N = B_N ((N^2 - 1) I_N - J_N)$. -/
theorem pascalJacobi_mul_binomialTransformMatrix :
    pascalJacobi N R * binomialTransformMatrix N R =
      binomialTransformMatrix N R *
        (((N : R) ^ 2 - 1) • (1 : Matrix (Fin N) (Fin N) R) - pascalJacobi N R) := by
  calc
    pascalJacobi N R * binomialTransformMatrix N R
        = (pascalJacobi N R * lowerPascal N R) * altSignDiag N R := by
            rw [binomialTransformMatrix_def, Matrix.mul_assoc]
    _ = lowerPascal N R * fourierPascalJacobi N R * altSignDiag N R := by
          rw [pascalJacobi_mul_lowerPascal]
    _ = lowerPascal N R * (-altSignDiag N R * pascalJacobi N R * altSignDiag N R +
          ((N : R) ^ 2 - 1) • (1 : Matrix (Fin N) (Fin N) R)) * altSignDiag N R := by
          rw [fourierPascalJacobi_eq]
    _ = -(binomialTransformMatrix N R * pascalJacobi N R) +
          ((N : R) ^ 2 - 1) • binomialTransformMatrix N R := by
          rw [Matrix.mul_add, Matrix.add_mul, binomialTransformMatrix_def]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, altSignDiag_mul_self,
            Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = binomialTransformMatrix N R *
          (((N : R) ^ 2 - 1) • (1 : Matrix (Fin N) (Fin N) R) - pascalJacobi N R) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel

/-- Involutive conjugation of `pascalJacobi N R` by the finite binomial transform matrix
$B_N = \Psi_N \Lambda_N$: $B_N J_N B_N = (N^2 - 1) I_N - J_N$. -/
theorem binomialTransformMatrix_conj_pascalJacobi :
    binomialTransformMatrix N R * pascalJacobi N R * binomialTransformMatrix N R =
      ((N : R) ^ 2 - 1) • (1 : Matrix (Fin N) (Fin N) R) - pascalJacobi N R := by
  rw [Matrix.mul_assoc, pascalJacobi_mul_binomialTransformMatrix, ← Matrix.mul_assoc,
    binomialTransformMatrix_mul_self, Matrix.one_mul]

/-- The Fourier-image Jacobi matrix `fourierPascalJacobi N R` ($b_\psi(J_N)$) commutes with the
dual Pascal matrix `dualPascal N R` ($S_N = \Psi_N^{\mathsf{T}} \Psi_N$). -/
theorem commute_fourierPascalJacobi_dualPascal :
    Commute (fourierPascalJacobi N R) (dualPascal N R) := by
  have htr : (lowerPascal N R)ᵀ * pascalJacobi N R =
      fourierPascalJacobi N R * (lowerPascal N R)ᵀ := by
    simpa only [Matrix.transpose_mul, transpose_pascalJacobi, transpose_fourierPascalJacobi] using
      congr_arg Matrix.transpose (pascalJacobi_mul_lowerPascal N R)
  change fourierPascalJacobi N R * dualPascal N R = dualPascal N R * fourierPascalJacobi N R
  calc
    fourierPascalJacobi N R * dualPascal N R
        = (fourierPascalJacobi N R * (lowerPascal N R)ᵀ) * lowerPascal N R := by
            rw [dualPascal_def, Matrix.mul_assoc]
    _ = (lowerPascal N R)ᵀ * (pascalJacobi N R * lowerPascal N R) := by rw [← htr, Matrix.mul_assoc]
    _ = dualPascal N R * fourierPascalJacobi N R := by
          rw [pascalJacobi_mul_lowerPascal, ← Matrix.mul_assoc, ← dualPascal_def]

/-- Symmetric form of `commute_fourierPascalJacobi_dualPascal`: `dualPascal N R` commutes
with `fourierPascalJacobi N R`. -/
theorem commute_dualPascal_fourierPascalJacobi :
    Commute (dualPascal N R) (fourierPascalJacobi N R) :=
  (commute_fourierPascalJacobi_dualPascal N R).symm

end DualCommutingPair

/-! ### 5. Concrete $N = 3$ integral non-vacuity and entrywise cross-check witness -/

/-- Concrete $N = 3$ witness over `ℤ` verifying the tridiagonal entries `(8, 8, 0; 8, 10, 10; 0,
10, -6)` of `fourierPascalJacobi 3 ℤ`, commutation of `symmPascal 3 ℤ` with `pascalJacobi 3 ℤ`,
commutation of `fourierPascalJacobi 3 ℤ` with `dualPascal 3 ℤ`, involutivity
$(\Psi_3 \Lambda_3)^2 = I_3$, and the signed dual inverse relation
$S_3 = \Lambda_3 T_3^{-1} \Lambda_3$. -/
theorem commuting_pascal_three_int_witness :
    fourierPascalJacobi 3 ℤ 0 0 = 8 ∧ fourierPascalJacobi 3 ℤ 0 1 = 8 ∧
      fourierPascalJacobi 3 ℤ 0 2 = 0 ∧ fourierPascalJacobi 3 ℤ 1 0 = 8 ∧
      fourierPascalJacobi 3 ℤ 1 1 = 10 ∧ fourierPascalJacobi 3 ℤ 1 2 = 10 ∧
      fourierPascalJacobi 3 ℤ 2 0 = 0 ∧ fourierPascalJacobi 3 ℤ 2 1 = 10 ∧
      fourierPascalJacobi 3 ℤ 2 2 = -6 ∧ Commute (symmPascal 3 ℤ) (pascalJacobi 3 ℤ) ∧
      Commute (fourierPascalJacobi 3 ℤ) (dualPascal 3 ℤ) ∧
      binomialTransformMatrix 3 ℤ * binomialTransformMatrix 3 ℤ = 1 ∧
      dualPascal 3 ℤ = altSignDiag 3 ℤ * (symmPascal 3 ℤ)⁻¹ * altSignDiag 3 ℤ := by
  have hj := pascalJacobi_three_int_witness
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, commute_symmPascal_pascalJacobi 3 ℤ,
    commute_fourierPascalJacobi_dualPascal 3 ℤ, binomialTransformMatrix_mul_self 3 ℤ,
    dualPascal_eq_altSignDiag_mul_inv_symmPascal 3 ℤ⟩
  all_goals
    rw [fourierPascalJacobi_eq]
    simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, altSignDiag_def,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1,
      hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1]
    decide

end

end Papers.arxiv_2407_21680
