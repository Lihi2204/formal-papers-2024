module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import Papers.arxiv_2402_15934.Pseudospectrum
public import TauCeti.Analysis.Fredholm.SelfAdjoint
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# A Hemisphere as Clifford Spectrum: Operators, Essential Spectrum, and Tridiagonal Reduction

This module formalizes the first half of Section 7 (*A hemisphere as Clifford spectrum*,
lines 1096–1235) of `arXiv:2402.15934` (`multvariable_PS.tex`).
All results in this module are proved under standard Lean axioms:

1. **The Pauli sphere**: $\Lambda(\sigma_x, \sigma_y, \sigma_z) = S^2 \subseteq \mathbb{R}^3$.
2. **Toeplitz-type operators $H_1, H_2, H_3(b)$ on $\ell^2(\mathbb{N}, \mathbb{C})$**:
   the rank-one coordinate-$0$ projection `hemisphereZeroProj`, the self-adjoint tridiagonal
   operators $H_1 = \tfrac{1}{2}(S + S^*)$, $H_2 = \tfrac{i}{2}(S - S^*)$, and
   $H_3(b) = b P_0$, their coordinate formulas, and compactness of $H_3(b)$.
3. **Spectra of the unilateral shift and essential Clifford spectrum**:
   phase gauge unitaries $U_\theta$, $\sigma^{\mathrm{e}}(S) = S^1$,
   $\sigma(S) = \overline{\mathbb{D}}$, $\Lambda^{\mathrm{e}}(H_1, H_2) = S^1$,
   $\Lambda(H_1, H_2) = \overline{\mathbb{D}}$, and
   $\Lambda^{\mathrm{e}}(H_1, H_2, H_3(b)) = \mathbb{T} \times \{0\}$.
4. **Planar rotational symmetry, interleaved tridiagonal localizer, and Fredholm kernel reduction**:
   $SO(2) \times \{1\} \subseteq O(3)$ rotational invariance of $\Lambda(H_1, H_2, H_3(b))$,
   the basis-interleaving linear isometry $\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N}) \simeq
   \ell^2(\mathbb{N})$, explicit tridiagonal entries of $L_{(x, 0, z)}$, and reduction of
   Clifford spectrum membership away from $\mathbb{T} \times \{0\}$ to $\ell^2$ null vectors.

The transfer-matrix eigenvalue analysis, the $b = 1$ calculus proof of Appendix A, and the
complete algebraic characterization of $\Lambda(H_1, H_2, H_3(b))$ for all $b \ge 0$ live in
`Papers.«arxiv-2402.15934».HemisphereSpectrum`.

## Main declarations

- `cliffordSpectrum_pauli`: $\Lambda(\sigma_x, \sigma_y, \sigma_z) = S^2$.
- `hemisphereZeroProj`, `hemisphereH1`, `hemisphereH2`, `hemisphereH3`, `hemisphereTuple`:
  the Toeplitz-type operator triple $(H_1, H_2, H_3(b))$ on $\ell^2(\mathbb{N}, \mathbb{C})$.
- `phaseSeq`, `phaseUnitary`, `essentialSpectrum_unilateralShift`, `spectrum_unilateralShift`,
  `essentialCliffordSpectrum_hemisphereH1_hemisphereH2`,
  `cliffordSpectrum_hemisphereH1_hemisphereH2`, `essentialCliffordSpectrum_hemisphereTuple`:
  shift spectra and essential Clifford spectrum $\mathbb{T} \times \{0\}$.
- `hemisphereRotMatrix`, `mem_cliffordSpectrum_hemisphereTuple_radial_iff`, `interleaveEquiv`,
  `interleavedLocalizer`, `isUnit_iff_injective_of_isFredholm_of_isSelfAdjoint`,
  `mem_cliffordSpectrum_hemisphereTuple_xz_iff`: rotational reduction and tridiagonal Fredholm
  kernel characterization.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 7
  (lines 1096–1235):
  - Pauli sphere $\Lambda(\sigma_x, \sigma_y, \sigma_z) = S^2$ (lines 1100–1103):
    `cliffordSpectrum_pauli`.
  - Equation (7.1) (`\label{eqn:hemisphere_example}`, lines 1106–1136):
    `hemisphereZeroProj`, `hemisphereH1`, `hemisphereH2`, `hemisphereH3`, `hemisphereTuple`.
  - Lemma 7.1 (lines 1138–1156): `essentialSpectrum_unilateralShift`,
    `essentialCliffordSpectrum_hemisphereH1_hemisphereH2`,
    `essentialCliffordSpectrum_hemisphereTuple`.
  - Rotational symmetry and interleaved localizer (lines 1177–1224):
    `mem_cliffordSpectrum_hemisphereTuple_radial_iff`, `interleaveEquiv`, `interleavedLocalizer`,
    `mem_cliffordSpectrum_hemisphereTuple_xz_iff`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  NNReal lp

/-! ### The Pauli Sphere $\Lambda(\sigma_x, \sigma_y, \sigma_z) = S^2$ -/

section PauliSphere

private def pauliFlattenRingEquiv :
    CStarMatrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) ≃+* Matrix (Fin 4) (Fin 4) ℂ :=
  (CStarMatrix.ofMatrixRingEquiv.trans
    (Matrix.compRingEquiv (Fin 2) (Fin 2) ℂ)).trans
    (Matrix.reindexRingEquiv ℂ finProdFinEquiv)

private lemma norm_sq_euclidean_fin_three (lam : EuclideanSpace ℝ (Fin 3)) :
    ‖lam‖ ^ 2 = lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 + lam.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma pauliFlatten_apply
    (L : CStarMatrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)) (i₁ j₁ i₂ j₂ : Fin 2) :
    pauliFlattenRingEquiv L (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      L i₁ j₁ i₂ j₂ := by
  change Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) ℂ (CStarMatrix.ofMatrixRingEquiv L))
    (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = L i₁ j₁ i₂ j₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private lemma det_pauliFlatten_spectralLocalizer (lam : EuclideanSpace ℝ (Fin 3)) :
    (pauliFlattenRingEquiv (spectralLocalizer ![pauliX, pauliY, pauliZ] lam)).det =
      (((‖lam‖ ^ 2 - 1 : ℝ) : ℂ)) * (((‖lam‖ ^ 2 + 3 : ℝ) : ℂ)) := by
  let M := pauliFlattenRingEquiv (spectralLocalizer ![pauliX, pauliY, pauliZ] lam)
  let x : ℂ := lam.ofLp 0
  let y : ℂ := lam.ofLp 1
  let z : ℂ := lam.ofLp 2
  have hL00 : spectralLocalizer ![pauliX, pauliY, pauliZ] lam 0 0 =
      pauliZ - z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [spectralLocalizer_three_apply_zero_zero, Matrix.cons_val_two,
      Algebra.algebraMap_eq_smul_one]; rfl
  have hL01 : spectralLocalizer ![pauliX, pauliY, pauliZ] lam 0 1 =
      (pauliX - x • 1) - Complex.I • (pauliY - y • 1) := by
    rw [spectralLocalizer_three_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl
  have hL10 : spectralLocalizer ![pauliX, pauliY, pauliZ] lam 1 0 =
      (pauliX - x • 1) + Complex.I • (pauliY - y • 1) := by
    rw [spectralLocalizer_three_apply_one_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl
  have hL11 : spectralLocalizer ![pauliX, pauliY, pauliZ] lam 1 1 =
      -(pauliZ - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [spectralLocalizer_three_apply_one_one, Matrix.cons_val_two,
      Algebra.algebraMap_eq_smul_one]; rfl
  have hM (i₁ j₁ i₂ j₂ : Fin 2) :
      M (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
        spectralLocalizer ![pauliX, pauliY, pauliZ] lam i₁ j₁ i₂ j₂ :=
    pauliFlatten_apply _ i₁ j₁ i₂ j₂
  have m00 : M 0 0 = 1 - z := (hM 0 0 0 0).trans (by simp [hL00])
  have m01 : M 0 1 = 0 := (hM 0 0 0 1).trans (by simp [hL00])
  have m02 : M 0 2 = -x + Complex.I * y := (hM 0 1 0 0).trans (by simp [hL01])
  have m03 : M 0 3 = 0 := (hM 0 1 0 1).trans (by simp [hL01])
  have m10 : M 1 0 = 0 := (hM 0 0 1 0).trans (by simp [hL00])
  have m11 : M 1 1 = -1 - z := (hM 0 0 1 1).trans (by simp [hL00])
  have m12 : M 1 2 = 2 := (hM 0 1 1 0).trans (by simp [hL01]; norm_num)
  have m13 : M 1 3 = -x + Complex.I * y := (hM 0 1 1 1).trans (by simp [hL01])
  have m20 : M 2 0 = -x - Complex.I * y := (hM 1 0 0 0).trans (by simp [hL10]; ring)
  have m21 : M 2 1 = 2 := (hM 1 0 0 1).trans (by simp [hL10]; norm_num)
  have m22 : M 2 2 = -1 + z := (hM 1 1 0 0).trans (by simp [hL11]; ring)
  have m23 : M 2 3 = 0 := (hM 1 1 0 1).trans (by simp [hL11])
  have m30 : M 3 0 = 0 := (hM 1 0 1 0).trans (by simp [hL10])
  have m31 : M 3 1 = -x - Complex.I * y := (hM 1 0 1 1).trans (by simp [hL10]; ring)
  have m32 : M 3 2 = 0 := (hM 1 1 1 0).trans (by simp [hL11])
  have m33 : M 3 3 = 1 + z := (hM 1 1 1 1).trans (by simp [hL11]; ring)
  change M.det = _
  rw [Matrix.det_fin_four, m00, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30, m31,
    m32, m33, norm_sq_euclidean_fin_three]
  apply Complex.ext <;> simp [x, y, z, pow_two] <;> ring

/-- The Clifford spectrum of the three $2 \times 2$ Pauli matrices $(\sigma_x, \sigma_y, \sigma_z)$
is the unit sphere $S^2 \subseteq \mathbb{R}^3$. -/
theorem cliffordSpectrum_pauli :
    cliffordSpectrum ![pauliX, pauliY, pauliZ] =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext lam
  rw [mem_cliffordSpectrum_iff, Metric.mem_sphere, dist_zero_right]
  have hisUnit :
      IsUnit (spectralLocalizer ![pauliX, pauliY, pauliZ] lam) ↔
        IsUnit (pauliFlattenRingEquiv (spectralLocalizer ![pauliX, pauliY, pauliZ] lam)) :=
    ⟨fun h ↦ h.map pauliFlattenRingEquiv.toMonoidHom,
      fun h ↦ by simpa using h.map pauliFlattenRingEquiv.symm.toMonoidHom⟩
  rw [hisUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    det_pauliFlatten_spectralLocalizer, mul_eq_zero, Complex.ofReal_eq_zero,
    Complex.ofReal_eq_zero]
  have hpos : (‖lam‖ ^ 2 + 3 : ℝ) ≠ 0 := by positivity
  simp only [hpos, or_false, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg lam], fun h ↦ by rw [h, one_pow]⟩

end PauliSphere

/-! ### Coordinate-Zero Projection and Toeplitz-Type Operators $H_1, H_2, H_3(b)$ -/

section HemisphereOperators

open ContinuousLinearMap

/-- Orthogonal projection $P_0 \in \mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ onto the $0$-th
coordinate. -/
def hemisphereZeroProj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0}

theorem hemisphereZeroProj_def :
    hemisphereZeroProj = lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0} := by rfl

theorem hemisphereZeroProj_apply (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    hemisphereZeroProj a n = if n = 0 then a 0 else 0 := by
  rw [hemisphereZeroProj_def, lp.diagonalTruncation_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

@[simp, grind =]
theorem hemisphereZeroProj_apply_zero (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    hemisphereZeroProj a 0 = a 0 := by
  rw [hemisphereZeroProj_apply]; simp

@[simp, grind =]
theorem hemisphereZeroProj_apply_succ (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    hemisphereZeroProj a (n + 1) = 0 := by
  rw [hemisphereZeroProj_apply]; simp

/-- `hemisphereZeroProj` is self-adjoint on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem isSelfAdjoint_hemisphereZeroProj : IsSelfAdjoint hemisphereZeroProj := by
  rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hemisphereZeroProj_apply, hn],
    tsum_eq_single 0 fun n hn ↦ by simp [hemisphereZeroProj_apply, hn],
    hemisphereZeroProj_apply_zero, hemisphereZeroProj_apply_zero]

@[simp]
theorem star_hemisphereZeroProj : star hemisphereZeroProj = hemisphereZeroProj :=
  isSelfAdjoint_hemisphereZeroProj.star_eq

/-- `hemisphereZeroProj` has finite rank at most $1$ and is therefore a compact operator. -/
theorem isCompactOperator_hemisphereZeroProj : IsCompactOperator hemisphereZeroProj := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [hemisphereZeroProj_def]
  change (LinearMap.range (lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0}).toLinearMap).FG
  rw [← Module.Finite.iff_fg, ← Module.rank_lt_aleph0_iff]
  calc (lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0}).rank
      ≤ ({0} : Finset ℕ).card := lp.rank_diagonalTruncation_le (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0}
    _ < Cardinal.aleph0 := by simp

/-- Coordinate formula for the backward unilateral shift $S^*$ on $\ell^2(\mathbb{N}, \mathbb{C})$:
$(S^* a)_n = a_{n + 1}$. -/
@[simp, grind =]
theorem star_unilateralShift_apply (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (star unilateralShift) a n = a (n + 1) := by
  have h1 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), (star unilateralShift) a⟫_ℂ =
      (star unilateralShift) a n := by
    rw [lp.inner_single_left]; simp
  have h2 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), (star unilateralShift) a⟫_ℂ =
      a (n + 1) := by
    rw [star_eq_adjoint, adjoint_inner_right]
    have hS : unilateralShift (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) =
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) (1 : ℂ) := by
      ext k; rcases k with _ | k
      · simp [lp.single_apply]
      · simp only [unilateralShift_apply_succ, lp.single_apply]
        by_cases hk : k = n <;> simp [hk]
    rw [hS, lp.inner_single_left]; simp
  exact h1.symm.trans h2

/-- The unilateral shift is an isometry: $S^* S = I$. -/
@[simp]
theorem star_unilateralShift_mul_self : star unilateralShift * unilateralShift = 1 := by
  ext a n; simp

/-- Cuntz–Toeplitz defect identity $I - S S^* = P_0$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem one_sub_unilateralShift_mul_star :
    1 - unilateralShift * star unilateralShift = hemisphereZeroProj := by
  ext a n
  rcases n with _ | n <;> simp

/-- The first self-adjoint Toeplitz-type operator $H_1 = \tfrac{1}{2}(S + S^*)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def hemisphereH1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((1 / 2 : ℝ) : ℂ) • (unilateralShift + star unilateralShift)

theorem hemisphereH1_def :
    hemisphereH1 = ((1 / 2 : ℝ) : ℂ) • (unilateralShift + star unilateralShift) := by rfl

@[simp, grind =]
theorem hemisphereH1_apply_zero (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    hemisphereH1 a 0 = (a 1) / 2 := by
  rw [hemisphereH1_def]
  simp only [smul_apply, add_apply, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
    unilateralShift_apply_zero, star_unilateralShift_apply, zero_add, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

@[simp, grind =]
theorem hemisphereH1_apply_succ (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    hemisphereH1 a (n + 1) = (a n + a (n + 2)) / 2 := by
  rw [hemisphereH1_def]
  simp only [smul_apply, add_apply, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
    unilateralShift_apply_succ, star_unilateralShift_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The second self-adjoint Toeplitz-type operator $H_2 = \tfrac{i}{2}(S - S^*)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def hemisphereH2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (Complex.I / 2) • (unilateralShift - star unilateralShift)

theorem hemisphereH2_def :
    hemisphereH2 = (Complex.I / 2) • (unilateralShift - star unilateralShift) := by rfl

@[simp, grind =]
theorem hemisphereH2_apply_zero (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    hemisphereH2 a 0 = -(Complex.I / 2) * a 1 := by
  rw [hemisphereH2_def]
  simp only [smul_apply, sub_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
    unilateralShift_apply_zero, star_unilateralShift_apply, smul_eq_mul, zero_add]
  ring

@[simp, grind =]
theorem hemisphereH2_apply_succ (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    hemisphereH2 a (n + 1) = (Complex.I / 2) * (a n - a (n + 2)) := by
  rw [hemisphereH2_def]
  simp only [smul_apply, sub_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
    unilateralShift_apply_succ, star_unilateralShift_apply, smul_eq_mul]

/-- The third self-adjoint operator $H_3(b) = b P_0$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
def hemisphereH3 (b : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (b : ℂ) • hemisphereZeroProj

theorem hemisphereH3_def (b : ℝ) : hemisphereH3 b = (b : ℂ) • hemisphereZeroProj := by rfl

@[simp, grind =]
theorem hemisphereH3_apply_zero (b : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    hemisphereH3 b a 0 = (b : ℂ) * a 0 := by
  rw [hemisphereH3_def]
  simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, hemisphereZeroProj_apply_zero, smul_eq_mul]

@[simp, grind =]
theorem hemisphereH3_apply_succ (b : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    hemisphereH3 b a (n + 1) = 0 := by
  rw [hemisphereH3_def]
  simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, hemisphereZeroProj_apply_succ, smul_zero]

@[simp]
theorem hemisphereH3_zero : hemisphereH3 0 = 0 := by
  rw [hemisphereH3_def, Complex.ofReal_zero, zero_smul]

/-- The operator triple $(H_1, H_2, H_3(b))$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
def hemisphereTuple (b : ℝ) : Fin 3 → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ![hemisphereH1, hemisphereH2, hemisphereH3 b]

theorem hemisphereTuple_def (b : ℝ) :
    hemisphereTuple b = ![hemisphereH1, hemisphereH2, hemisphereH3 b] := by rfl

@[simp, grind =] theorem hemisphereTuple_apply_zero (b : ℝ) :
    hemisphereTuple b 0 = hemisphereH1 := by rfl

@[simp, grind =] theorem hemisphereTuple_apply_one (b : ℝ) :
    hemisphereTuple b 1 = hemisphereH2 := by rfl

@[simp, grind =] theorem hemisphereTuple_apply_two (b : ℝ) :
    hemisphereTuple b 2 = hemisphereH3 b := by rfl

/-- $H_1$ is self-adjoint. -/
theorem isSelfAdjoint_hemisphereH1 : IsSelfAdjoint hemisphereH1 := by
  rw [hemisphereH1_def, IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
  norm_num

/-- $H_2$ is self-adjoint. -/
theorem isSelfAdjoint_hemisphereH2 : IsSelfAdjoint hemisphereH2 := by
  rw [hemisphereH2_def, IsSelfAdjoint, star_smul, star_sub, star_star]
  have hstar : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by
    simp [div_eq_mul_inv]
  rw [hstar, neg_smul, smul_sub, smul_sub, neg_sub]

/-- $H_3(b)$ is self-adjoint for every $b \in \mathbb{R}$. -/
theorem isSelfAdjoint_hemisphereH3 (b : ℝ) : IsSelfAdjoint (hemisphereH3 b) := by
  rw [hemisphereH3_def, IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_hemisphereZeroProj]

/-- Every component of `hemisphereTuple b` is self-adjoint. -/
theorem isSelfAdjoint_hemisphereTuple (b : ℝ) (j : Fin 3) :
    IsSelfAdjoint (hemisphereTuple b j) := by
  fin_cases j
  · exact isSelfAdjoint_hemisphereH1
  · exact isSelfAdjoint_hemisphereH2
  · exact isSelfAdjoint_hemisphereH3 b

/-- $H_3(b)$ is a compact operator on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem isCompactOperator_hemisphereH3 (b : ℝ) : IsCompactOperator (hemisphereH3 b) := by
  rw [hemisphereH3_def]
  exact isCompactOperator_hemisphereZeroProj.smul (b : ℂ)

/-- Linear combination identity $H_1 - i H_2 = S$. -/
theorem hemisphereH1_sub_I_smul_hemisphereH2 :
    hemisphereH1 - Complex.I • hemisphereH2 = unilateralShift := by
  rw [hemisphereH1_def, hemisphereH2_def, smul_smul]
  have hI : Complex.I * (Complex.I / 2) = -(((1 / 2 : ℝ) : ℂ)) := by
    rw [← mul_div_assoc, Complex.I_mul_I]; norm_num
  rw [hI, neg_smul, sub_neg_eq_add, ← smul_add]
  ext a n
  simp only [smul_apply, add_apply, sub_apply, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- Linear combination identity $H_1 + i H_2 = S^*$. -/
theorem hemisphereH1_add_I_smul_hemisphereH2 :
    hemisphereH1 + Complex.I • hemisphereH2 = star unilateralShift := by
  rw [hemisphereH1_def, hemisphereH2_def, smul_smul]
  have hI : Complex.I * (Complex.I / 2) = -(((1 / 2 : ℝ) : ℂ)) := by
    rw [← mul_div_assoc, Complex.I_mul_I]; norm_num
  rw [hI, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  ext a n
  simp only [smul_apply, add_apply, sub_apply, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

end HemisphereOperators

/-! ### Phase Gauge Unitaries, Shift Spectra, and Essential Clifford Spectrum -/

section ShiftSpectraAndEssential

open ContinuousLinearMap

/-- Bounded phase sequence $(e^{i n \theta})_{n \in \mathbb{N}} \in \ell^\infty(\mathbb{N},
\mathbb{C})$. -/
def phaseSeq (θ : ℝ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)), by
    change Memℓp (fun n : ℕ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) ∞
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hre : (Complex.I * (n : ℂ) * (θ : ℂ)).re = 0 := by simp
    change ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ≤ 1
    rw [Complex.norm_exp, hre, Real.exp_zero]⟩

@[simp, grind =]
theorem phaseSeq_apply (θ : ℝ) (n : ℕ) :
    phaseSeq θ n = Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by rfl

/-- Diagonal phase unitary $(U_\theta a)_n = e^{i n \theta} a_n$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def phaseUnitary (θ : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (phaseSeq θ)

theorem phaseUnitary_def (θ : ℝ) :
    phaseUnitary θ = lp.diagonalCLM (p := 2) (phaseSeq θ) := by rfl

@[simp, grind =]
theorem phaseUnitary_apply (θ : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    phaseUnitary θ a n = Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * a n := by
  rw [phaseUnitary_def, lp.diagonalCLM_apply, phaseSeq_apply]

@[simp]
theorem phaseUnitary_zero : phaseUnitary 0 = 1 := by
  ext a n; simp

theorem phaseUnitary_mul (θ₁ θ₂ : ℝ) :
    phaseUnitary θ₁ * phaseUnitary θ₂ = phaseUnitary (θ₁ + θ₂) := by
  ext a n
  rw [mul_apply_eq_comp, phaseUnitary_apply, phaseUnitary_apply, phaseUnitary_apply,
    ← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  congr 2; ring

@[simp]
theorem star_phaseUnitary (θ : ℝ) : star (phaseUnitary θ) = phaseUnitary (-θ) := by
  rw [star_eq_adjoint, eq_comm, eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [phaseUnitary_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_natCast, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  ring_nf

/-- `phaseUnitary θ` is unitary in $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$. -/
theorem phaseUnitary_mem_unitary (θ : ℝ) :
    phaseUnitary θ ∈ unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [Unitary.mem_iff, star_phaseUnitary, phaseUnitary_mul, phaseUnitary_mul, neg_add_cancel,
    add_neg_cancel, phaseUnitary_zero]
  exact ⟨rfl, rfl⟩

/-- Gauge covariance $U_\theta S U_\theta^* = e^{i \theta} S$ of the unilateral shift. -/
theorem phaseUnitary_conj_unilateralShift (θ : ℝ) :
    phaseUnitary θ * unilateralShift * star (phaseUnitary θ) =
      Complex.exp (Complex.I * (θ : ℂ)) • unilateralShift := by
  rw [star_phaseUnitary]
  ext a n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, phaseUnitary_apply,
    smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases n with _ | n
  · simp
  · rw [unilateralShift_apply_succ, unilateralShift_apply_succ, phaseUnitary_apply,
      ← mul_assoc, ← Complex.exp_add, Nat.cast_add, Nat.cast_one, Complex.ofReal_neg]
    congr 2; ring

theorem phaseUnitary_conj_star_unilateralShift (θ : ℝ) :
    phaseUnitary θ * star unilateralShift * star (phaseUnitary θ) =
      Complex.exp (-(Complex.I * (θ : ℂ))) • star unilateralShift := by
  have h := congrArg star (phaseUnitary_conj_unilateralShift θ)
  simp only [star_mul, star_star, mul_assoc, star_smul, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at h
  exact h

/-- Action of `phaseUnitary θ` on $H_1$:
$U_\theta H_1 U_\theta^* = \cos\theta \, H_1 + \sin\theta \, H_2$. -/
theorem phaseUnitary_conj_hemisphereH1 (θ : ℝ) :
    phaseUnitary θ * hemisphereH1 * star (phaseUnitary θ) =
      (Real.cos θ : ℂ) • hemisphereH1 + (Real.sin θ : ℂ) • hemisphereH2 := by
  have h1 : phaseUnitary θ * hemisphereH1 * star (phaseUnitary θ) =
      ((1 / 2 : ℝ) : ℂ) • (phaseUnitary θ * unilateralShift * star (phaseUnitary θ) +
        phaseUnitary θ * star unilateralShift * star (phaseUnitary θ)) := by
    rw [hemisphereH1_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  have hp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hneg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, phaseUnitary_conj_unilateralShift, phaseUnitary_conj_star_unilateralShift,
    hemisphereH1_def, hemisphereH2_def, hp, hm]
  ext a n
  simp only [smul_apply, add_apply, sub_apply, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-- Action of `phaseUnitary θ` on $H_2$:
$U_\theta H_2 U_\theta^* = -\sin\theta \, H_1 + \cos\theta \, H_2$. -/
theorem phaseUnitary_conj_hemisphereH2 (θ : ℝ) :
    phaseUnitary θ * hemisphereH2 * star (phaseUnitary θ) =
      ((-Real.sin θ : ℝ) : ℂ) • hemisphereH1 + (Real.cos θ : ℂ) • hemisphereH2 := by
  have h2 : phaseUnitary θ * hemisphereH2 * star (phaseUnitary θ) =
      (Complex.I / 2) • (phaseUnitary θ * unilateralShift * star (phaseUnitary θ) -
        phaseUnitary θ * star unilateralShift * star (phaseUnitary θ)) := by
    rw [hemisphereH2_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have hp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hneg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h2, phaseUnitary_conj_unilateralShift, phaseUnitary_conj_star_unilateralShift,
    hemisphereH1_def, hemisphereH2_def, hp, hm]
  ext a n
  simp only [smul_apply, add_apply, sub_apply, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-- `phaseUnitary θ` commutes with $H_3(b)$: $U_\theta H_3(b) U_\theta^* = H_3(b)$. -/
theorem phaseUnitary_conj_hemisphereH3 (θ b : ℝ) :
    phaseUnitary θ * hemisphereH3 b * star (phaseUnitary θ) = hemisphereH3 b := by
  rw [star_phaseUnitary]
  ext a n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, phaseUnitary_apply]
  rcases n with _ | n <;> simp

private lemma not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  (nontrivial_calkinAlgebra_iff (𝕜 := ℂ) (E := lp (fun _ : ℕ ↦ ℂ) 2)).mp inferInstance

private lemma calkinMk_unilateralShift_mem_unitary :
    calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) unilateralShift ∈
      unitary (CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rw [Unitary.mem_iff, star_calkinMk]
  refine ⟨by rw [← map_mul, star_unilateralShift_mul_self, map_one], ?_⟩
  rw [calkinMk_mul_eq_one_iff]
  have hsub : unilateralShift.comp (star unilateralShift) - 1 = -hemisphereZeroProj := by
    rw [← mul_def, ← neg_sub, one_sub_unilateralShift_mul_star]
  rw [hsub]
  exact isCompactOperator_hemisphereZeroProj.neg

private lemma norm_eq_one_of_mem_spectrum_unitary {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜]
    {u : 𝒜} (hu : u ∈ unitary 𝒜) {z : ℂ} (hz : z ∈ spectrum ℂ u) : ‖z‖ = 1 := by
  let U : 𝒜ˣ := Unitary.toUnits ⟨u, hu⟩
  have hnormU : ‖(U : 𝒜)‖ = 1 := by
    change ‖u‖ = 1
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hu.1, norm_one]
    nlinarith [norm_nonneg u]
  have hnormUinv : ‖(↑U⁻¹ : 𝒜)‖ = 1 := by
    change ‖star u‖ = 1; rw [norm_star]; exact hnormU
  have hz_le : ‖z‖ ≤ 1 := hnormU ▸ spectrum.norm_le_norm_of_mem hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by subst h0; exact spectrum.zero_notMem ℂ U.isUnit hz
  have hinv_mem : z⁻¹ ∈ spectrum ℂ (↑U⁻¹ : 𝒜) := by
    rw [spectrum.mem_iff] at hz ⊢
    intro hu_inv
    have hfac : (-(algebraMap ℂ 𝒜 z)) * (U : 𝒜) * (algebraMap ℂ 𝒜 z⁻¹ - (↑U⁻¹ : 𝒜)) =
        algebraMap ℂ 𝒜 z - (U : 𝒜) := by
      calc (-(algebraMap ℂ 𝒜 z)) * (U : 𝒜) * (algebraMap ℂ 𝒜 z⁻¹ - ↑U⁻¹)
          = -(algebraMap ℂ 𝒜 z * ((U : 𝒜) * algebraMap ℂ 𝒜 z⁻¹)) +
              algebraMap ℂ 𝒜 z * ((U : 𝒜) * ↑U⁻¹) := by
            simp only [neg_mul, mul_sub, sub_neg_eq_add, mul_assoc]
        _ = -(U : 𝒜) + algebraMap ℂ 𝒜 z := by
            rw [← Algebra.commutes z⁻¹ (U : 𝒜), ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hz_ne, map_one, one_mul, U.mul_inv, mul_one]
        _ = algebraMap ℂ 𝒜 z - (U : 𝒜) := by abel
    have hunit_nz : IsUnit (-(algebraMap ℂ 𝒜 z)) :=
      ((IsUnit.mk0 z hz_ne).map (algebraMap ℂ 𝒜)).neg
    exact hz (hfac ▸ ((hunit_nz.mul U.isUnit).mul hu_inv))
  have hinv_le : ‖z‖⁻¹ ≤ 1 := by
    rw [← norm_inv]; exact hnormUinv ▸ spectrum.norm_le_norm_of_mem hinv_mem
  exact le_antisymm hz_le ((inv_le_one₀ (norm_pos_iff.mpr hz_ne)).mp hinv_le)

private lemma mem_spectrum_of_unitary_conj_smul {𝒜 : Type*} [CStarAlgebra 𝒜]
    {u v : 𝒜} (hv : v ∈ unitary 𝒜) {q w : ℂ} (hq : q ≠ 0)
    (hconj : v * u * star v = q⁻¹ • u) (hqw : q * w ∈ spectrum ℂ u) :
    w ∈ spectrum ℂ u := by
  rw [spectrum.mem_iff] at hqw ⊢
  intro huw
  let V : 𝒜ˣ := Unitary.toUnits ⟨v, hv⟩
  have hVS : V.1 * u * V⁻¹.1 = algebraMap ℂ 𝒜 q⁻¹ * u := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact hconj
  have hV1 (c : ℂ) : V.1 * algebraMap ℂ 𝒜 c * V⁻¹.1 = algebraMap ℂ 𝒜 c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, V.mul_inv]
  have hid : V.1 * (algebraMap ℂ 𝒜 q * (algebraMap ℂ 𝒜 w - u)) * V⁻¹.1 =
      algebraMap ℂ 𝒜 (q * w) - u := by
    calc V.1 * (algebraMap ℂ 𝒜 q * (algebraMap ℂ 𝒜 w - u)) * V⁻¹.1
        = V.1 * (algebraMap ℂ 𝒜 (q * w) - algebraMap ℂ 𝒜 q * u) * V⁻¹.1 := by
          rw [mul_sub, ← map_mul]
      _ = V.1 * algebraMap ℂ 𝒜 (q * w) * V⁻¹.1 -
            algebraMap ℂ 𝒜 q * (V.1 * u * V⁻¹.1) := by
          rw [mul_sub, sub_mul, ← mul_assoc V.1, ← Algebra.commutes q V.1]
          simp only [mul_assoc]
      _ = algebraMap ℂ 𝒜 (q * w) - u := by
          rw [hV1, hVS, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
  have hunit_q : IsUnit (algebraMap ℂ 𝒜 q) := (IsUnit.mk0 q hq).map (algebraMap ℂ 𝒜)
  exact hqw (hid ▸ ((V.isUnit.mul (hunit_q.mul huw)).mul V⁻¹.isUnit))

/-- The essential spectrum of the unilateral shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is the
unit circle $S^1 \subseteq \mathbb{C}$. -/
theorem essentialSpectrum_unilateralShift :
    essentialSpectrum ℂ unilateralShift = Metric.sphere (0 : ℂ) 1 := by
  have hsub : essentialSpectrum ℂ unilateralShift ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro z hz
    rw [essentialSpectrum_eq_spectrum_calkinMk] at hz
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_eq_one_of_mem_spectrum_unitary calkinMk_unilateralShift_mem_unitary hz
  refine Set.Subset.antisymm hsub fun w hw ↦ ?_
  obtain ⟨z₀, hz₀⟩ := essentialSpectrum_nonempty not_finiteDimensional_lp_nat_two unilateralShift
  have hz₀_norm : ‖z₀‖ = 1 := by simpa using hsub hz₀
  have hw_norm : ‖w‖ = 1 := by simpa using hw
  let q : ℂ := z₀ * star w
  have hq_norm : ‖q‖ = 1 := by simp [q, hw_norm, hz₀_norm]
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_norm
  let θ : ℝ := Complex.arg q
  have hexp : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = q⁻¹ := by
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
    congr 1
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.cos_arg hq_ne, Complex.sin_arg, hq_norm, div_one, div_one, Complex.re_add_im]
  have hqw : q * w = z₀ := by
    have hww : star w * w = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', hw_norm]; norm_num
    calc q * w = z₀ * (star w * w) := by simp [q, mul_assoc]
      _ = z₀ := by rw [hww, mul_one]
  rw [essentialSpectrum_eq_spectrum_calkinMk] at hz₀ ⊢
  have hv_unit : calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (phaseUnitary (-θ)) ∈
      unitary (CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [Unitary.mem_iff, star_calkinMk, ← map_mul, ← map_mul,
      (phaseUnitary_mem_unitary (-θ)).1, (phaseUnitary_mem_unitary (-θ)).2, map_one]
    exact ⟨rfl, rfl⟩
  have hconj : calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (phaseUnitary (-θ)) *
      calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) unilateralShift *
      star (calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (phaseUnitary (-θ))) =
      q⁻¹ • calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) unilateralShift := by
    rw [star_calkinMk, ← map_mul, ← map_mul, phaseUnitary_conj_unilateralShift, map_smul, hexp]
  exact mem_spectrum_of_unitary_conj_smul hv_unit hq_ne hconj (hqw.symm ▸ hz₀)

/-- The spectrum of the unilateral shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is the closed
unit disk $\overline{\mathbb{D}} \subseteq \mathbb{C}$. -/
theorem spectrum_unilateralShift :
    spectrum ℂ unilateralShift = Metric.closedBall (0 : ℂ) 1 := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hnt : Nontrivial H := ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), 0, fun h ↦ by
    have h0 := congr_arg (fun f : H ↦ (f : ℕ → ℂ) 0) h; simp at h0⟩
  have hnormS : ‖unilateralShift‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by rw [norm_unilateralShift_apply, one_mul]
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hz).trans hnormS
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · rw [spectrum.mem_iff]
      intro hu
      have hustar : IsUnit (star (algebraMap ℂ (H →L[ℂ] H) z - unilateralShift)) := hu.star
      have hgeom : Memℓp (fun n : ℕ ↦ (star z) ^ n) 2 := by
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        have hlt2 : ‖star z‖ ^ (2 : ℝ) < 1 := by
          rw [norm_star, Real.rpow_two]; nlinarith [norm_nonneg z]
        have hfun : (fun n : ℕ ↦ ‖(star z) ^ n‖ ^ (2 : ℝ≥0∞).toReal) =
            fun n : ℕ ↦ (‖star z‖ ^ (2 : ℝ)) ^ n := by
          ext n
          have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
          rw [htoReal, norm_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), mul_comm]
        rw [hfun]
        exact summable_geometric_of_lt_one (by positivity) hlt2
      let v : H := ⟨fun n ↦ (star z) ^ n, hgeom⟩
      have hv_ker : (star (algebraMap ℂ (H →L[ℂ] H) z - unilateralShift)) v = 0 := by
        ext n
        rw [star_sub, Algebra.algebraMap_eq_smul_one, star_smul, star_one, sub_apply,
          smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
          lp.coeFn_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          star_unilateralShift_apply, smul_eq_mul]
        change star z * (star z) ^ n - (star z) ^ (n + 1) = 0
        rw [pow_succ']; ring
      obtain ⟨U, hU⟩ := hustar
      have hv0 : v = 0 := by
        calc v = (U⁻¹.1 * U.1) v := by rw [Units.inv_mul, one_apply_eq_self]
          _ = U⁻¹.1 (U.1 v) := rfl
          _ = 0 := by rw [hU, hv_ker, map_zero]
      have h10 : (1 : ℂ) = 0 := by
        simpa [v] using congr_arg (fun f : H ↦ (f : ℕ → ℂ) 0) hv0
      exact one_ne_zero h10
    · have hmem_ess : z ∈ essentialSpectrum ℂ unilateralShift := by
        rw [essentialSpectrum_unilateralShift, Metric.mem_sphere, dist_zero_right]
        exact heq
      rw [essentialSpectrum_eq_spectrum_calkinMk] at hmem_ess
      rw [spectrum.mem_iff] at hmem_ess ⊢
      intro hu
      exact hmem_ess (by
        have hmap := hu.map (calkinMk ℂ H).toRingHom
        simpa [AlgHom.commutes] using hmap)

private lemma isUnit_offDiag_cstarMatrix {𝒜 : Type*} [CStarAlgebra 𝒜] (b c : 𝒜) :
    IsUnit (CStarMatrix.ofMatrix (Matrix.of ![![0, b], ![c, 0]]) : CStarMatrix (Fin 2) (Fin 2) 𝒜) ↔
      IsUnit b ∧ IsUnit c := by
  let M : CStarMatrix (Fin 2) (Fin 2) 𝒜 :=
    CStarMatrix.ofMatrix (Matrix.of ![![0, b], ![c, 0]])
  refine ⟨fun h ↦ ?_, fun ⟨⟨ub, hub⟩, ⟨uc, huc⟩⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h
    let N : CStarMatrix (Fin 2) (Fin 2) 𝒜 := u⁻¹.1
    have hMN : M * N = 1 := by
      change CStarMatrix.ofMatrix (Matrix.of ![![0, b], ![c, 0]]) * u⁻¹.1 = 1
      rw [← hu, Units.mul_inv]
    have hNM : N * M = 1 := by
      change u⁻¹.1 * CStarMatrix.ofMatrix (Matrix.of ![![0, b], ![c, 0]]) = 1
      rw [← hu, Units.inv_mul]
    have hb1 : b * N 1 0 = 1 := by
      have h00 := congr_fun (congr_fun hMN 0) 0
      simpa [M, CStarMatrix.mul_apply, Fin.sum_univ_two] using h00
    have hb2 : N 1 0 * b = 1 := by
      have h11 := congr_fun (congr_fun hNM 1) 1
      simpa [M, CStarMatrix.mul_apply, Fin.sum_univ_two] using h11
    have hc1 : c * N 0 1 = 1 := by
      have h11 := congr_fun (congr_fun hMN 1) 1
      simpa [M, CStarMatrix.mul_apply, Fin.sum_univ_two] using h11
    have hc2 : N 0 1 * c = 1 := by
      have h00 := congr_fun (congr_fun hNM 0) 0
      simpa [M, CStarMatrix.mul_apply, Fin.sum_univ_two] using h00
    exact ⟨⟨⟨b, N 1 0, hb1, hb2⟩, rfl⟩, ⟨⟨c, N 0 1, hc1, hc2⟩, rfl⟩⟩
  · subst hub huc
    let invM : CStarMatrix (Fin 2) (Fin 2) 𝒜 :=
      CStarMatrix.ofMatrix (Matrix.of ![![0, uc⁻¹.1], ![ub⁻¹.1, 0]])
    refine ⟨⟨M, invM, ?_, ?_⟩, rfl⟩ <;>
      (ext i j; rw [CStarMatrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        simp [M, invM])

private lemma isUnit_of_mul_self_isUnit {R : Type*} [Monoid R] {x : R} (h : IsUnit (x * x)) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := h
  have hr : x * (x * u⁻¹.1) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have hl : (u⁻¹.1 * x) * x = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
  have hlr : u⁻¹.1 * x = x * u⁻¹.1 := by
    calc u⁻¹.1 * x = (u⁻¹.1 * x) * (x * (x * u⁻¹.1)) := by rw [hr, mul_one]
      _ = ((u⁻¹.1 * x) * x) * (x * u⁻¹.1) := by simp only [mul_assoc]
      _ = x * u⁻¹.1 := by rw [hl, one_mul]
  exact ⟨⟨x, x * u⁻¹.1, hr, hlr ▸ hl⟩, rfl⟩

private lemma cliffordSpectrum_append_zero {𝒜 : Type*} [CStarAlgebra 𝒜]
    {a₁ a₂ : 𝒜} (ha₁ : IsSelfAdjoint a₁) (ha₂ : IsSelfAdjoint a₂) :
    cliffordSpectrum ![a₁, a₂, 0] =
      {lam : EuclideanSpace ℝ (Fin 3) |
        WithLp.toLp 2 ![lam.ofLp 0, lam.ofLp 1] ∈ cliffordSpectrum ![a₁, a₂] ∧
          lam.ofLp 2 = 0} := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  ext lam
  let lam2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam.ofLp 0, lam.ofLp 1]
  let L0 : CStarMatrix (Fin 2) (Fin 2) 𝒜 := spectralLocalizer ![a₁, a₂] lam2
  let J : CStarMatrix (Fin 2) (Fin 2) 𝒜 := cstarTensorMatrix (1 : 𝒜) pauliZ
  have hL_eq : spectralLocalizer ![a₁, a₂, 0] lam = L0 - (lam.ofLp 2 : ℂ) • J := by
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [L0, J, lam2, Algebra.algebraMap_eq_smul_one]
  change (lam ∈ cliffordSpectrum ![a₁, a₂, 0]) ↔
    (lam2 ∈ cliffordSpectrum ![a₁, a₂] ∧ lam.ofLp 2 = 0)
  rw [mem_cliffordSpectrum_iff, mem_cliffordSpectrum_iff, hL_eq]
  by_cases hz : lam.ofLp 2 = 0
  · simp [hz, L0]
  · simp only [hz, and_false, iff_false, not_not]
    have hL0_sa : IsSelfAdjoint L0 :=
      isSelfAdjoint_spectralLocalizer (by intro j; fin_cases j <;> assumption) lam2
    have hanti : L0 * J + J * L0 = 0 := by
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.add_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, CStarMatrix.zero_apply]
      fin_cases i <;> fin_cases j <;> dsimp <;> simp [L0, J]
    have hJ2 : J * J = 1 := by
      rw [cstarTensorMatrix_mul, mul_one, pauliZ_mul_self, cstarTensorMatrix_one_one]
    let c : ℂ := lam.ofLp 2
    have hsq : (L0 - c • J) * (L0 - c • J) = L0 * L0 + (c * c) • 1 := by
      calc (L0 - c • J) * (L0 - c • J)
          = L0 * L0 - c • (L0 * J) - c • (J * L0) + c • (c • (J * J)) := by
            rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc, sub_sub_eq_add_sub]
            abel
        _ = L0 * L0 - c • (L0 * J + J * L0) + (c * c) • (J * J) := by
            rw [smul_add, smul_smul]; abel
        _ = L0 * L0 + (c * c) • 1 := by rw [hanti, smul_zero, sub_zero, hJ2]
    have hfac : L0 * L0 + (c * c) • (1 : CStarMatrix (Fin 2) (Fin 2) 𝒜) =
        (algebraMap ℂ _ (Complex.I * c) - L0) *
          (algebraMap ℂ _ (-(Complex.I * c)) - L0) := by
      have hprod : (Complex.I * c) * (-(Complex.I * c)) = c * c := by
        calc (Complex.I * c) * (-(Complex.I * c))
            = -(Complex.I * Complex.I) * (c * c) := by ring
          _ = c * c := by rw [Complex.I_mul_I, neg_neg, one_mul]
      calc L0 * L0 + (c * c) • (1 : CStarMatrix (Fin 2) (Fin 2) 𝒜)
          = ((Complex.I * c) * (-(Complex.I * c))) • 1 + L0 * L0 := by rw [hprod, add_comm]
        _ = ((Complex.I * c) • 1) * ((-(Complex.I * c)) • 1) -
              ((Complex.I * c) • 1) * L0 - L0 * ((-(Complex.I * c)) • 1) + L0 * L0 := by
            rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_mul_assoc, one_mul,
              mul_smul_comm, mul_one, neg_smul, sub_neg_eq_add]
            abel
        _ = (algebraMap ℂ _ (Complex.I * c) - L0) *
              (algebraMap ℂ _ (-(Complex.I * c)) - L0) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub,
              mul_sub, sub_sub_eq_add_sub]
            abel
    have hnot_spec (w : ℂ) (hw : w.im ≠ 0) :
        IsUnit (algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) 𝒜) w - L0) := by
      by_contra hnu
      have hmem : w ∈ spectrum ℂ L0 := spectrum.mem_iff.mpr hnu
      have hre : w = (w.re : ℂ) := hL0_sa.mem_spectrum_eq_re hmem
      have him0 : w.im = 0 := by simpa using congrArg Complex.im hre
      exact hw him0
    have hu1 : IsUnit (algebraMap ℂ _ (Complex.I * c) - L0) := hnot_spec _ (by simp [c, hz])
    have hu2 : IsUnit (algebraMap ℂ _ (-(Complex.I * c)) - L0) := hnot_spec _ (by simp [c, hz])
    exact isUnit_of_mul_self_isUnit (by rw [hsq, hfac]; exact hu1.mul hu2)

private lemma spectralLocalizer_hemisphereH1_hemisphereH2_eq
    (lam : EuclideanSpace ℝ (Fin 2)) :
    spectralLocalizer ![hemisphereH1, hemisphereH2] lam =
      CStarMatrix.ofMatrix (Matrix.of
        ![![0, unilateralShift -
            algebraMap ℂ _ ((lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ))],
          ![star (unilateralShift -
            algebraMap ℂ _ ((lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ))), 0]]) := by
  refine CStarMatrix.ext fun i j ↦ ?_
  have hb01 : (hemisphereH1 - algebraMap ℝ _ (lam.ofLp 0)) -
      Complex.I • (hemisphereH2 - algebraMap ℝ _ (lam.ofLp 1)) =
      unilateralShift - algebraMap ℂ _ ((lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ)) := by
    calc (hemisphereH1 - algebraMap ℝ _ (lam.ofLp 0)) -
          Complex.I • (hemisphereH2 - algebraMap ℝ _ (lam.ofLp 1))
        = (hemisphereH1 - Complex.I • hemisphereH2) -
            (algebraMap ℝ _ (lam.ofLp 0) - Complex.I • algebraMap ℝ _ (lam.ofLp 1)) := by
          rw [smul_sub]; abel
      _ = unilateralShift -
            algebraMap ℂ _ ((lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ)) := by
          rw [hemisphereH1_sub_I_smul_hemisphereH2, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          change unilateralShift - (((lam.ofLp 0 : ℂ) • 1 -
            Complex.I • ((lam.ofLp 1 : ℂ) • 1))) = _
          rw [smul_smul, ← sub_smul]
  have hb10 : (hemisphereH1 - algebraMap ℝ _ (lam.ofLp 0)) +
      Complex.I • (hemisphereH2 - algebraMap ℝ _ (lam.ofLp 1)) =
      star (unilateralShift -
        algebraMap ℂ _ ((lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ))) := by
    rw [← hb01, star_sub, star_sub, isSelfAdjoint_hemisphereH1.star_eq,
      star_smul, Complex.star_def, Complex.conj_I, neg_smul, star_sub,
      isSelfAdjoint_hemisphereH2.star_eq]
    have hr (t : ℝ) :
        star (algebraMap ℝ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) t) =
          algebraMap ℝ _ t := by
      rw [Algebra.algebraMap_eq_smul_one]
      change star ((t : ℂ) • (1 : _ →L[ℂ] _)) = (t : ℂ) • 1
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
    rw [hr, hr, sub_neg_eq_add]
  fin_cases i <;> fin_cases j <;> dsimp
  · simp
  · rw [spectralLocalizer_two_apply_zero_one]; exact hb01
  · rw [spectralLocalizer_two_apply_one_zero]; exact hb10
  · simp

/-- The Clifford spectrum of the pair $(H_1, H_2)$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is the
closed unit disk in $\mathbb{R}^2$. -/
theorem cliffordSpectrum_hemisphereH1_hemisphereH2 :
    cliffordSpectrum ![hemisphereH1, hemisphereH2] =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext lam
  rw [mem_cliffordSpectrum_iff, spectralLocalizer_hemisphereH1_hemisphereH2_eq,
    isUnit_offDiag_cstarMatrix, isUnit_star, and_self]
  let w : ℂ := (lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ)
  have hsub : unilateralShift - algebraMap ℂ _ w =
      -(algebraMap ℂ _ w - unilateralShift) := (neg_sub _ _).symm
  rw [hsub, IsUnit.neg_iff, ← spectrum.mem_iff, spectrum_unilateralShift,
    Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right]
  have hnorm_w : ‖w‖ = ‖lam‖ := by
    have hw_re : w.re = lam.ofLp 0 := by simp [w]
    have hw_im : w.im = -lam.ofLp 1 := by simp [w]
    have hw2 : ‖w‖ ^ 2 = lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
    have hlam2 : ‖lam‖ ^ 2 = lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg w, norm_nonneg lam]
  rw [hnorm_w]

/-- The essential Clifford spectrum of the pair $(H_1, H_2)$ on $\ell^2(\mathbb{N}, \mathbb{C})$
is the unit circle $S^1 \subseteq \mathbb{R}^2$. -/
theorem essentialCliffordSpectrum_hemisphereH1_hemisphereH2 :
    essentialCliffordSpectrum ![hemisphereH1, hemisphereH2] =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk]
  ext lam
  have hmap : spectralLocalizer (fun j ↦ calkinMk ℂ H (![hemisphereH1, hemisphereH2] j)) lam =
      mapStarAlgHom (calkinStarAlgHom H)
        (spectralLocalizer ![hemisphereH1, hemisphereH2] lam) :=
    (congrArg (fun B ↦ spectralLocalizer B lam)
      (funext fun j ↦ (calkinStarAlgHom_apply _).symm)).trans
      (mapStarAlgHom_spectralLocalizer (calkinStarAlgHom H) ![hemisphereH1, hemisphereH2]
        lam).symm
  let w : ℂ := (lam.ofLp 0 : ℂ) - Complex.I * (lam.ofLp 1 : ℂ)
  have hmat : mapStarAlgHom (calkinStarAlgHom H)
      (spectralLocalizer ![hemisphereH1, hemisphereH2] lam) =
      CStarMatrix.ofMatrix (Matrix.of
        ![![0, calkinMk ℂ H unilateralShift - algebraMap ℂ _ w],
          ![star (calkinMk ℂ H unilateralShift - algebraMap ℂ _ w), 0]]) := by
    rw [spectralLocalizer_hemisphereH1_hemisphereH2_eq]
    have hcalkin_alg : calkinMk ℂ H (algebraMap ℂ (H →L[ℂ] H) w) =
        algebraMap ℂ (CalkinAlgebra ℂ H) w := (calkinMk ℂ H).commutes w
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [mapStarAlgHom_apply]
    fin_cases i <;> fin_cases j <;> dsimp
    · exact map_zero _
    · rw [calkinStarAlgHom_apply, map_sub, hcalkin_alg]
    · rw [map_star, calkinStarAlgHom_apply, map_sub, hcalkin_alg]
    · exact map_zero _
  rw [mem_cliffordSpectrum_iff, hmap, hmat, isUnit_offDiag_cstarMatrix, isUnit_star, and_self]
  have hsub : calkinMk ℂ H unilateralShift - algebraMap ℂ _ w =
      -(algebraMap ℂ _ w - calkinMk ℂ H unilateralShift) := (neg_sub _ _).symm
  rw [hsub, IsUnit.neg_iff, ← spectrum.mem_iff, ← essentialSpectrum_eq_spectrum_calkinMk,
    essentialSpectrum_unilateralShift, Metric.mem_sphere, Metric.mem_sphere,
    dist_zero_right, dist_zero_right]
  have hnorm_w : ‖w‖ = ‖lam‖ := by
    have hw_re : w.re = lam.ofLp 0 := by simp [w]
    have hw_im : w.im = -lam.ofLp 1 := by simp [w]
    have hw2 : ‖w‖ ^ 2 = lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
    have hlam2 : ‖lam‖ ^ 2 = lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg w, norm_nonneg lam]
  rw [hnorm_w]

/-- For every $b \in \mathbb{R}$, the essential Clifford spectrum of $(H_1, H_2, H_3(b))$ is the
equatorial unit circle $\mathbb{T} \times \{0\} \subseteq \mathbb{R}^3$. -/
theorem essentialCliffordSpectrum_hemisphereTuple (b : ℝ) :
    essentialCliffordSpectrum (hemisphereTuple b) =
      {lam : EuclideanSpace ℝ (Fin 3) |
        lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 = 1 ∧ lam.ofLp 2 = 0} := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hpert : hemisphereTuple b = ![hemisphereH1, hemisphereH2, 0] + ![0, 0, hemisphereH3 b] := by
    ext j; fin_cases j <;> simp
  rw [hpert, essentialCliffordSpectrum_add_of_isCompactOperator _ (fun j ↦ by
      fin_cases j
      · exact isCompactOperator_zero
      · exact isCompactOperator_zero
      · exact isCompactOperator_hemisphereH3 b),
    essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk]
  have htuple : (fun j : Fin 3 ↦ calkinMk ℂ H (![hemisphereH1, hemisphereH2, 0] j)) =
      ![calkinMk ℂ H hemisphereH1, calkinMk ℂ H hemisphereH2, 0] := by
    ext j; fin_cases j <;> simp
  have hsa1 : IsSelfAdjoint (calkinMk ℂ H hemisphereH1) := by
    rw [IsSelfAdjoint, star_calkinMk, isSelfAdjoint_hemisphereH1.star_eq]
  have hsa2 : IsSelfAdjoint (calkinMk ℂ H hemisphereH2) := by
    rw [IsSelfAdjoint, star_calkinMk, isSelfAdjoint_hemisphereH2.star_eq]
  rw [htuple, cliffordSpectrum_append_zero hsa1 hsa2]
  have hpair : cliffordSpectrum ![calkinMk ℂ H hemisphereH1, calkinMk ℂ H hemisphereH2] =
      essentialCliffordSpectrum ![hemisphereH1, hemisphereH2] := by
    rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk]
    congr 1; ext j; fin_cases j <;> rfl
  rw [hpair, essentialCliffordSpectrum_hemisphereH1_hemisphereH2]
  ext lam
  change (WithLp.toLp 2 ![lam.ofLp 0, lam.ofLp 1] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ lam.ofLp 2 = 0) ↔
    (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 = 1 ∧ lam.ofLp 2 = 0)
  rw [Metric.mem_sphere, dist_zero_right]
  refine and_congr_left fun _ ↦ ?_
  let lam2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam.ofLp 0, lam.ofLp 1]
  have hnorm2 : ‖lam2‖ ^ 2 = lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [lam2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h ↦ by rw [← hnorm2, h, one_pow],
    fun h ↦ by have h1 : ‖lam2‖ ^ 2 = 1 := hnorm2.trans h; nlinarith [norm_nonneg lam2]⟩

end ShiftSpectraAndEssential

/-! ### Planar Rotational Symmetry, Interleaved Localizer, and Fredholm Kernel Reduction -/

section InterleavedAndFredholm

open ContinuousLinearMap

/-- Planar rotation matrix in $O(3)$ rotating the $(x, y)$-plane by angle $\theta$ and fixing the
$z$-axis. -/
def hemisphereRotMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]

theorem hemisphereRotMatrix_def (θ : ℝ) :
    hemisphereRotMatrix θ =
      Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  rfl

/-- `hemisphereRotMatrix θ` belongs to the orthogonal group $O(3)$. -/
theorem hemisphereRotMatrix_mem_orthogonalGroup (θ : ℝ) :
    hemisphereRotMatrix θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hcs := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;>
    simp [hemisphereRotMatrix_def, Matrix.transpose_apply] <;> linarith

/-- Rotational invariance of $\Lambda(H_1, H_2, H_3(b))$ under `hemisphereRotMatrix θ`. -/
theorem mem_cliffordSpectrum_hemisphereTuple_rot_iff (b θ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3)) :
    lam ∈ cliffordSpectrum (hemisphereTuple b) ↔
      Matrix.toEuclideanLin (hemisphereRotMatrix θ) lam ∈
        cliffordSpectrum (hemisphereTuple b) := by
  refine mem_cliffordSpectrum_toEuclideanLin_iff (hemisphereRotMatrix_mem_orthogonalGroup θ)
    ⟨phaseUnitary (-θ), phaseUnitary_mem_unitary (-θ), fun j ↦ ?_⟩ lam
  have hinv_conj (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
      phaseUnitary (-θ) * (phaseUnitary θ * T * star (phaseUnitary θ)) *
        star (phaseUnitary (-θ)) = T := by
    rw [star_phaseUnitary, star_phaseUnitary, neg_neg]
    calc phaseUnitary (-θ) * (phaseUnitary θ * T * phaseUnitary (-θ)) * phaseUnitary θ
        = (phaseUnitary (-θ) * phaseUnitary θ) * T *
            (phaseUnitary (-θ) * phaseUnitary θ) := by simp only [mul_assoc]
      _ = T := by rw [phaseUnitary_mul, neg_add_cancel, phaseUnitary_zero, one_mul, mul_one]
  fin_cases j <;> dsimp
  · have hact : orthogonalAct (hemisphereRotMatrix θ) (hemisphereTuple b) 0 =
        phaseUnitary θ * hemisphereH1 * star (phaseUnitary θ) := by
      rw [orthogonalAct_def, Fin.sum_univ_three, phaseUnitary_conj_hemisphereH1]
      simp only [hemisphereRotMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (Real.cos θ : ℝ) • hemisphereTuple b 0 + (Real.sin θ : ℝ) • hemisphereTuple b 1 +
        (0 : ℝ) • hemisphereTuple b 2 = _
      rw [zero_smul, add_zero, hemisphereTuple_apply_zero, hemisphereTuple_apply_one]; rfl
    rw [hact, hinv_conj]; rfl
  · have hact : orthogonalAct (hemisphereRotMatrix θ) (hemisphereTuple b) 1 =
        phaseUnitary θ * hemisphereH2 * star (phaseUnitary θ) := by
      rw [orthogonalAct_def, Fin.sum_univ_three, phaseUnitary_conj_hemisphereH2]
      simp only [hemisphereRotMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (-Real.sin θ : ℝ) • hemisphereTuple b 0 + (Real.cos θ : ℝ) • hemisphereTuple b 1 +
        (0 : ℝ) • hemisphereTuple b 2 = _
      rw [zero_smul, add_zero, hemisphereTuple_apply_zero, hemisphereTuple_apply_one]; rfl
    rw [hact, hinv_conj]; rfl
  · have hact : orthogonalAct (hemisphereRotMatrix θ) (hemisphereTuple b) 2 =
        phaseUnitary θ * hemisphereH3 b * star (phaseUnitary θ) := by
      rw [orthogonalAct_def, Fin.sum_univ_three, phaseUnitary_conj_hemisphereH3]
      simp only [hemisphereRotMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (0 : ℝ) • hemisphereTuple b 0 + (0 : ℝ) • hemisphereTuple b 1 +
        (1 : ℝ) • hemisphereTuple b 2 = hemisphereH3 b
      rw [zero_smul, zero_smul, one_smul, zero_add, zero_add, hemisphereTuple_apply_two]
    rw [hact, hinv_conj]; rfl

/-- Planar rotational symmetry of $\Lambda(H_1, H_2, H_3(b))$: a point $(x_0, y_0, z_0)$ lies in
$\Lambda(H_1, H_2, H_3(b))$ if and only if $(\sqrt{x_0^2 + y_0^2}, 0, z_0)$ does. -/
theorem mem_cliffordSpectrum_hemisphereTuple_radial_iff (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3)) :
    lam ∈ cliffordSpectrum (hemisphereTuple b) ↔
      WithLp.toLp 2 ![Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2), 0, lam.ofLp 2] ∈
        cliffordSpectrum (hemisphereTuple b) := by
  let w : ℂ := ⟨lam.ofLp 0, lam.ofLp 1⟩
  have hnorm_w : ‖w‖ = Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  by_cases hw : w = 0
  · have hx0 : lam.ofLp 0 = 0 := congrArg Complex.re hw
    have hy0 : lam.ofLp 1 = 0 := congrArg Complex.im hw
    have hlam_eq : lam =
        WithLp.toLp 2 ![Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2), 0, lam.ofLp 2] := by
      ext i; fin_cases i <;> simp [hx0, hy0]
    rw [← hlam_eq]
  · let θ : ℝ := Complex.arg w
    rw [mem_cliffordSpectrum_hemisphereTuple_rot_iff b θ lam]
    suffices hrot : Matrix.toEuclideanLin (hemisphereRotMatrix θ) lam =
        WithLp.toLp 2 ![Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2), 0, lam.ofLp 2] by
      rw [hrot]
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcos : Real.cos θ = lam.ofLp 0 / ‖w‖ := Complex.cos_arg hw
    have hsin : Real.sin θ = lam.ofLp 1 / ‖w‖ := Complex.sin_arg w
    have hsq : lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 = ‖w‖ ^ 2 := by
      rw [hnorm_w, Real.sq_sqrt (by positivity)]
    have htoEuc (i : Fin 3) :
        (Matrix.toEuclideanLin (hemisphereRotMatrix θ) lam).ofLp i =
          ∑ s, hemisphereRotMatrix θ i s * lam.ofLp s := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    ext i
    rw [htoEuc i, Fin.sum_univ_three]
    fin_cases i
    · change Real.cos θ * lam.ofLp 0 + Real.sin θ * lam.ofLp 1 + 0 * lam.ofLp 2 =
        Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2)
      rw [hcos, hsin, ← hnorm_w, zero_mul, add_zero]
      field_simp [hpos.ne']; linarith [hsq]
    · change (-Real.sin θ) * lam.ofLp 0 + Real.cos θ * lam.ofLp 1 + 0 * lam.ofLp 2 = 0
      rw [hcos, hsin, zero_mul, add_zero]
      field_simp [hpos.ne']; ring
    · change 0 * lam.ofLp 0 + 0 * lam.ofLp 1 + 1 * lam.ofLp 2 = lam.ofLp 2
      ring

private def interleaveRaw (w : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (n : ℕ) : ℂ :=
  if n % 2 = 0 then w 0 (n / 2) else w 1 (n / 2)

private lemma memℓp_interleave (w : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℂ) 2)) :
    Memℓp (interleaveRaw w) 2 ∧
      HasSum (fun n : ℕ ↦ ‖interleaveRaw w n‖ ^ (2 : ℝ≥0∞).toReal) (‖w‖ ^ 2) := by
  let r : ℝ := (2 : ℝ≥0∞).toReal
  have hp : 0 < r := by norm_num [r]
  have hs0 : HasSum (fun k : ℕ ↦ ‖w 0 k‖ ^ r) (‖w 0‖ ^ r) := by
    have h := ((memℓp_gen_iff hp).mp (lp.memℓp (w 0))).hasSum
    rwa [← lp.norm_rpow_eq_tsum hp (w 0)] at h
  have hs1 : HasSum (fun k : ℕ ↦ ‖w 1 k‖ ^ r) (‖w 1‖ ^ r) := by
    have h := ((memℓp_gen_iff hp).mp (lp.memℓp (w 1))).hasSum
    rwa [← lp.norm_rpow_eq_tsum hp (w 1)] at h
  let f0 : ℕ → ℝ := fun n ↦ if n % 2 = 0 then ‖w 0 (n / 2)‖ ^ r else 0
  let f1 : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 0 else ‖w 1 (n / 2)‖ ^ r
  have hf0 : HasSum f0 (‖w 0‖ ^ r) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (by convert hs0 using 1; ext k; simp [f0])
    have hmod : n % 2 ≠ 0 := fun h0 ↦ hn ⟨n / 2, by dsimp; omega⟩
    simp [f0, hmod]
  have hf1 : HasSum f1 (‖w 1‖ ^ r) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ?_
    · have hmod : n % 2 = 0 := by by_contra hne; exact hn ⟨n / 2, by dsimp; omega⟩
      simp [f1, hmod]
    · convert hs1 using 1; ext k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      change (if (2 * k + 1) % 2 = 0 then 0 else ‖w 1 ((2 * k + 1) / 2)‖ ^ r) = ‖w 1 k‖ ^ r
      rw [hmod, hdiv]; simp
  have hadd : HasSum (fun n : ℕ ↦ ‖interleaveRaw w n‖ ^ r) (‖w 0‖ ^ r + ‖w 1‖ ^ r) := by
    convert hf0.add hf1 using 2 with n
    by_cases h : n % 2 = 0 <;> simp [interleaveRaw, f0, f1, h]
  have hnorm_w : ‖w 0‖ ^ r + ‖w 1‖ ^ r = ‖w‖ ^ 2 := by
    have hr2 : r = 2 := by norm_num [r]
    rw [hr2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.rpow_two, Real.rpow_two]
  rw [hnorm_w] at hadd
  exact ⟨(memℓp_gen_iff hp).mpr hadd.summable, hadd⟩

private lemma memℓp_even (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun k : ℕ ↦ a (2 * k)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr (((memℓp_gen_iff hp).mp (lp.memℓp a)).comp_injective
    fun x y (h : 2 * x = 2 * y) ↦ by omega)

private lemma memℓp_odd (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun k : ℕ ↦ a (2 * k + 1)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr (((memℓp_gen_iff hp).mp (lp.memℓp a)).comp_injective
    fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)

/-- Linear isometric equivalence $\ell^2(\mathbb{N}, \mathbb{C}) \oplus
\ell^2(\mathbb{N}, \mathbb{C}) \simeq_{\ell_i} \ell^2(\mathbb{N}, \mathbb{C})$ interleaving even
and odd coordinates. -/
def interleaveEquiv :
    PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun w := ⟨interleaveRaw w, (memℓp_interleave w).1⟩
  invFun a := WithLp.toLp 2
    ![⟨fun k ↦ a (2 * k), memℓp_even a⟩, ⟨fun k ↦ a (2 * k + 1), memℓp_odd a⟩]
  left_inv w := by
    ext i k; fin_cases i
    · change interleaveRaw w (2 * k) = w 0 k; simp [interleaveRaw]
    · change interleaveRaw w (2 * k + 1) = w 1 k
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [interleaveRaw, hmod, hdiv]
  right_inv a := by
    ext n
    change interleaveRaw (WithLp.toLp 2
      ![⟨fun k ↦ a (2 * k), memℓp_even a⟩, ⟨fun k ↦ a (2 * k + 1), memℓp_odd a⟩]) n = a n
    by_cases h : n % 2 = 0
    · have heq : 2 * (n / 2) = n := by omega
      simp [interleaveRaw, h, heq]
    · have heq : 2 * (n / 2) + 1 = n := by omega
      simp [interleaveRaw, h, heq]
  map_add' w₁ w₂ := by
    ext n; rw [lp.coeFn_add, Pi.add_apply]
    change interleaveRaw (w₁ + w₂) n = interleaveRaw w₁ n + interleaveRaw w₂ n
    by_cases h : n % 2 = 0 <;> simp [interleaveRaw, h]
  map_smul' c w := by
    ext n; rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    change interleaveRaw (c • w) n = c • interleaveRaw w n
    by_cases h : n % 2 = 0 <;> simp [interleaveRaw, h]
  norm_map' w := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let u : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨interleaveRaw w, (memℓp_interleave w).1⟩
    have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
      have h2 := (lp.norm_rpow_eq_tsum hp u).trans (memℓp_interleave w).2.tsum_eq
      have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rwa [htoReal, Real.rpow_two] at h2
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg w)).mp hsq

@[simp, grind =]
theorem interleaveEquiv_apply_even
    (w : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (k : ℕ) :
    interleaveEquiv w (2 * k) = w 0 k := by
  change interleaveRaw w (2 * k) = w 0 k; simp [interleaveRaw]

@[simp, grind =]
theorem interleaveEquiv_apply_odd
    (w : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (k : ℕ) :
    interleaveEquiv w (2 * k + 1) = w 1 k := by
  change interleaveRaw w (2 * k + 1) = w 1 k
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [interleaveRaw, hmod, hdiv]

@[simp, grind =]
theorem interleaveEquiv_symm_apply_zero (a : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (interleaveEquiv.symm a) 0 k = a (2 * k) := by rfl

@[simp, grind =]
theorem interleaveEquiv_symm_apply_one (a : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (interleaveEquiv.symm a) 1 k = a (2 * k + 1) := by rfl

/-- The tridiagonal operator localizer on $\ell^2(\mathbb{N}, \mathbb{C})$ obtained by conjugating
`operatorLocalizer (hemisphereTuple b) (x, 0, z)` with `interleaveEquiv`. -/
def interleavedLocalizer (b x z : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  interleaveEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z]) ∘L
      interleaveEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem interleavedLocalizer_def (b x z : ℝ) :
    interleavedLocalizer b x z =
      interleaveEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z]) ∘L
          interleaveEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- `interleavedLocalizer b x z` is self-adjoint for all $b, x, z \in \mathbb{R}$. -/
theorem isSelfAdjoint_interleavedLocalizer (b x z : ℝ) :
    IsSelfAdjoint (interleavedLocalizer b x z) := by
  have hadj : adjoint interleaveEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      interleaveEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [eq_comm, eq_adjoint_iff]
    intro v w
    change ⟪interleaveEquiv v, w⟫_ℂ = ⟪v, interleaveEquiv.symm w⟫_ℂ
    calc ⟪interleaveEquiv v, w⟫_ℂ
        = ⟪interleaveEquiv v, interleaveEquiv (interleaveEquiv.symm w)⟫_ℂ := by
          rw [interleaveEquiv.apply_symm_apply]
      _ = ⟪v, interleaveEquiv.symm w⟫_ℂ := interleaveEquiv.inner_map_map _ _
  have hL_sa : IsSelfAdjoint
      (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])) := by
    rw [operatorLocalizer_def, IsSelfAdjoint, ← map_star,
      (isSelfAdjoint_spectralLocalizer (isSelfAdjoint_hemisphereTuple b) _).star_eq]
  rw [interleavedLocalizer_def, ← hadj, IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_comp,
    adjoint_adjoint, ← star_eq_adjoint, hL_sa.star_eq, comp_assoc]

private lemma operatorLocalizer_hemisphere_even (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2)
    (k : ℕ) :
    (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])
      (interleaveEquiv.symm a)) 0 k =
      hemisphereH3 b (interleaveEquiv.symm a 0) k - (z : ℂ) * a (2 * k) +
        (unilateralShift (interleaveEquiv.symm a 1) k - (x : ℂ) * a (2 * k + 1)) := by
  let lam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, 0, z]
  have h00 : spectralLocalizer (hemisphereTuple b) lam 0 0 =
      hemisphereH3 b - (z : ℂ) • 1 := by
    rw [spectralLocalizer_three_apply_zero_zero, hemisphereTuple_apply_two,
      Algebra.algebraMap_eq_smul_one]; rfl
  have h01 : spectralLocalizer (hemisphereTuple b) lam 0 1 =
      unilateralShift - (x : ℂ) • 1 := by
    rw [spectralLocalizer_three_apply_zero_one, hemisphereTuple_apply_zero,
      hemisphereTuple_apply_one]
    change (hemisphereH1 - algebraMap ℝ _ x) -
      Complex.I • (hemisphereH2 - algebraMap ℝ _ (0 : ℝ)) = _
    rw [map_zero, sub_zero, Algebra.algebraMap_eq_smul_one]
    calc (hemisphereH1 - (x : ℂ) • 1) - Complex.I • hemisphereH2
        = (hemisphereH1 - Complex.I • hemisphereH2) - (x : ℂ) • 1 := by abel
      _ = unilateralShift - (x : ℂ) • 1 := by rw [hemisphereH1_sub_I_smul_hemisphereH2]
  have hrow : (operatorLocalizer (hemisphereTuple b) lam (interleaveEquiv.symm a)) 0 =
      (hemisphereH3 b - (z : ℂ) • 1) (interleaveEquiv.symm a 0) +
        (unilateralShift - (x : ℂ) • 1) (interleaveEquiv.symm a 1) := by
    rw [operatorLocalizer_def, piLpStarAlgEquiv_apply]
    change ∑ j : Fin 2, spectralLocalizer (hemisphereTuple b) lam 0 j
      (interleaveEquiv.symm a j) = _
    rw [Fin.sum_univ_two, h00, h01]
  change ((operatorLocalizer (hemisphereTuple b) lam (interleaveEquiv.symm a)) 0) k = _
  rw [hrow, lp.coeFn_add, Pi.add_apply]
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, interleaveEquiv_symm_apply_zero,
    interleaveEquiv_symm_apply_one]

private lemma operatorLocalizer_hemisphere_odd (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2)
    (k : ℕ) :
    (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])
      (interleaveEquiv.symm a)) 1 k =
      (a (2 * (k + 1)) - (x : ℂ) * a (2 * k)) -
        (hemisphereH3 b (interleaveEquiv.symm a 1) k - (z : ℂ) * a (2 * k + 1)) := by
  let lam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, 0, z]
  have h10 : spectralLocalizer (hemisphereTuple b) lam 1 0 =
      star unilateralShift - (x : ℂ) • 1 := by
    rw [spectralLocalizer_three_apply_one_zero, hemisphereTuple_apply_zero,
      hemisphereTuple_apply_one]
    change (hemisphereH1 - algebraMap ℝ _ x) +
      Complex.I • (hemisphereH2 - algebraMap ℝ _ (0 : ℝ)) = _
    rw [map_zero, sub_zero, Algebra.algebraMap_eq_smul_one]
    calc (hemisphereH1 - (x : ℂ) • 1) + Complex.I • hemisphereH2
        = (hemisphereH1 + Complex.I • hemisphereH2) - (x : ℂ) • 1 := by abel
      _ = star unilateralShift - (x : ℂ) • 1 := by rw [hemisphereH1_add_I_smul_hemisphereH2]
  have h11 : spectralLocalizer (hemisphereTuple b) lam 1 1 =
      -(hemisphereH3 b - (z : ℂ) • 1) := by
    rw [spectralLocalizer_three_apply_one_one, hemisphereTuple_apply_two,
      Algebra.algebraMap_eq_smul_one]; rfl
  have hrow : (operatorLocalizer (hemisphereTuple b) lam (interleaveEquiv.symm a)) 1 =
      (star unilateralShift - (x : ℂ) • 1) (interleaveEquiv.symm a 0) +
        (-(hemisphereH3 b - (z : ℂ) • 1)) (interleaveEquiv.symm a 1) := by
    rw [operatorLocalizer_def, piLpStarAlgEquiv_apply]
    change ∑ j : Fin 2, spectralLocalizer (hemisphereTuple b) lam 1 j
      (interleaveEquiv.symm a j) = _
    rw [Fin.sum_univ_two, h10, h11]
  change ((operatorLocalizer (hemisphereTuple b) lam (interleaveEquiv.symm a)) 1) k = _
  rw [hrow, lp.coeFn_add, Pi.add_apply]
  simp only [sub_apply, neg_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_neg,
    lp.coeFn_smul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    star_unilateralShift_apply, interleaveEquiv_symm_apply_zero, interleaveEquiv_symm_apply_one]
  ring_nf

/-- First row of the interleaved tridiagonal localizer:
$(L_{(x, 0, z)} a)_0 = (b - z) a_0 - x a_1$. -/
@[simp, grind =]
theorem interleavedLocalizer_apply_zero (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    interleavedLocalizer b x z a 0 = ((b - z : ℝ) : ℂ) * a 0 - (x : ℂ) * a 1 := by
  rw [interleavedLocalizer_def, comp_apply, comp_apply]
  change interleaveEquiv (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])
    (interleaveEquiv.symm a)) (2 * 0) = _
  rw [interleaveEquiv_apply_even, operatorLocalizer_hemisphere_even]
  simp only [hemisphereH3_apply_zero, interleaveEquiv_symm_apply_zero, Nat.mul_zero,
    unilateralShift_apply_zero, zero_add, Complex.ofReal_sub]
  ring

/-- Second row of the interleaved tridiagonal localizer:
$(L_{(x, 0, z)} a)_1 = -x a_0 + (z - b) a_1 + a_2$. -/
@[simp, grind =]
theorem interleavedLocalizer_apply_one (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    interleavedLocalizer b x z a 1 =
      -(x : ℂ) * a 0 + ((z - b : ℝ) : ℂ) * a 1 + a 2 := by
  rw [interleavedLocalizer_def, comp_apply, comp_apply]
  change interleaveEquiv (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])
    (interleaveEquiv.symm a)) (2 * 0 + 1) = _
  rw [interleaveEquiv_apply_odd, operatorLocalizer_hemisphere_odd]
  simp only [hemisphereH3_apply_zero, interleaveEquiv_symm_apply_one, Nat.mul_zero, zero_add,
    Nat.mul_one, Complex.ofReal_sub]
  ring

/-- Even rows $2k + 2$ ($k \ge 0$) of the interleaved tridiagonal localizer:
$(L_{(x, 0, z)} a)_{2k + 2} = a_{2k + 1} - z a_{2k + 2} - x a_{2k + 3}$. -/
@[simp, grind =]
theorem interleavedLocalizer_apply_even_add_two (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2)
    (k : ℕ) :
    interleavedLocalizer b x z a (2 * k + 2) =
      a (2 * k + 1) - (z : ℂ) * a (2 * k + 2) - (x : ℂ) * a (2 * k + 3) := by
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [interleavedLocalizer_def, comp_apply, comp_apply, h2]
  change interleaveEquiv (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])
    (interleaveEquiv.symm a)) (2 * (k + 1)) = _
  rw [interleaveEquiv_apply_even, operatorLocalizer_hemisphere_even]
  simp only [hemisphereH3_apply_succ, unilateralShift_apply_succ, interleaveEquiv_symm_apply_one]
  ring_nf

/-- Odd rows $2k + 3$ ($k \ge 0$) of the interleaved tridiagonal localizer:
$(L_{(x, 0, z)} a)_{2k + 3} = -x a_{2k + 2} + z a_{2k + 3} + a_{2k + 4}$. -/
@[simp, grind =]
theorem interleavedLocalizer_apply_odd_add_three (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2)
    (k : ℕ) :
    interleavedLocalizer b x z a (2 * k + 3) =
      -(x : ℂ) * a (2 * k + 2) + (z : ℂ) * a (2 * k + 3) + a (2 * k + 4) := by
  have h3 : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
  rw [interleavedLocalizer_def, comp_apply, comp_apply, h3]
  change interleaveEquiv (operatorLocalizer (hemisphereTuple b) (WithLp.toLp 2 ![x, 0, z])
    (interleaveEquiv.symm a)) (2 * (k + 1) + 1) = _
  rw [interleaveEquiv_apply_odd, operatorLocalizer_hemisphere_odd]
  simp only [hemisphereH3_apply_succ]
  ring_nf

/-- A self-adjoint Fredholm operator on a complex Hilbert space is invertible if and only if it is
injective. -/
theorem isUnit_iff_injective_of_isFredholm_of_isSelfAdjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hF : T.IsFredholm) (hsa : IsSelfAdjoint T) :
    IsUnit T ↔ Function.Injective T := by
  refine ⟨fun ⟨u, hu⟩ v₁ v₂ hv ↦ ?_, fun hinj ↦ ?_⟩
  · subst hu
    have h : (u⁻¹.1 * u.1) v₁ = (u⁻¹.1 * u.1) v₂ := congr_arg (fun w ↦ u⁻¹.1 w) hv
    rwa [Units.inv_mul, one_apply_eq_self, one_apply_eq_self] at h
  · have hker : LinearMap.ker (T : E →ₗ[ℂ] E) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hsub_ker : Subsingleton (LinearMap.ker (T : E →ₗ[ℂ] E)) := hker ▸ inferInstance
    have hsub_coker : Subsingleton (E ⧸ LinearMap.range (T : E →ₗ[ℂ] E)) :=
      (hF.cokerEquivKer hsa).subsingleton
    have hrange : LinearMap.range (T : E →ₗ[ℂ] E) = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
    let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective T hker hrange
    refine ⟨⟨T, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩ <;> ext y
    · exact e.apply_symm_apply y
    · exact e.symm_apply_apply y

private lemma isUnit_conj_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (T : E →L[ℂ] E) :
    IsUnit (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔ IsUnit T := by
  let φ : (E →L[ℂ] E) ≃+* (F →L[ℂ] F) :=
    { toFun := fun S ↦ e.toContinuousLinearMap ∘L S ∘L e.symm.toContinuousLinearMap
      invFun := fun R ↦ e.symm.toContinuousLinearMap ∘L R ∘L e.toContinuousLinearMap
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun R ↦ by ext y; simp
      map_mul' := fun S₁ S₂ ↦ by ext y; simp
      map_add' := fun S₁ S₂ ↦ by ext y; simp }
  refine ⟨fun h ↦ ?_, fun h ↦ h.map φ.toMonoidHom⟩
  have hm : IsUnit (φ.symm (φ T)) := h.map φ.symm.toMonoidHom
  rwa [RingEquiv.symm_apply_apply] at hm

/-- Fredholm-kernel reduction for $\Lambda(H_1, H_2, H_3(b))$ on the half-plane $x \ge 0, y = 0$:
$(x, 0, z) \in \Lambda(H_1, H_2, H_3(b))$ if and only if either $(x, z) = (1, 0)$ (the essential
Clifford spectrum) or `interleavedLocalizer b x z` has a nonzero $\ell^2$ kernel vector. -/
theorem mem_cliffordSpectrum_hemisphereTuple_xz_iff {b x z : ℝ} (hx : 0 ≤ x) :
    WithLp.toLp 2 ![x, 0, z] ∈ cliffordSpectrum (hemisphereTuple b) ↔
      (x = 1 ∧ z = 0) ∨
        ∃ a : lp (fun _ : ℕ ↦ ℂ) 2, a ≠ 0 ∧ interleavedLocalizer b x z a = 0 := by
  let lam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, 0, z]
  by_cases hess : x = 1 ∧ z = 0
  · rcases hess with ⟨rfl, rfl⟩
    simp only [and_self, true_or, iff_true]
    apply essentialCliffordSpectrum_subset_cliffordSpectrum
    rw [essentialCliffordSpectrum_hemisphereTuple]; simp
  · simp only [hess, false_or]
    have hfred : (operatorLocalizer (hemisphereTuple b) lam).IsFredholm := by
      by_contra hnf
      have hmem := mem_essentialCliffordSpectrum_iff.mpr hnf
      rw [essentialCliffordSpectrum_hemisphereTuple] at hmem
      change x ^ 2 + 0 ^ 2 = 1 ∧ z = 0 at hmem
      exact hess ⟨by nlinarith [hmem.1], hmem.2⟩
    have hisUnit_eq : IsUnit (spectralLocalizer (hemisphereTuple b) lam) ↔
        IsUnit (interleavedLocalizer b x z) := by
      let eqv := (piLpStarAlgEquiv (H := lp (fun _ : ℕ ↦ ℂ) 2) (n := Fin (2 ^ (3 / 2)))).toRingEquiv
      have h1 : IsUnit (spectralLocalizer (hemisphereTuple b) lam) ↔
          IsUnit (operatorLocalizer (hemisphereTuple b) lam) := by
        rw [operatorLocalizer_def]
        refine ⟨fun h ↦ h.map eqv.toMonoidHom, fun h ↦ ?_⟩
        change IsUnit (eqv (spectralLocalizer (hemisphereTuple b) lam)) at h
        have hm : IsUnit (eqv.symm (eqv (spectralLocalizer (hemisphereTuple b) lam))) :=
          h.map eqv.symm.toMonoidHom
        rwa [RingEquiv.symm_apply_apply] at hm
      rw [h1, interleavedLocalizer_def]
      exact (isUnit_conj_continuousLinearEquiv interleaveEquiv.toContinuousLinearEquiv
        (operatorLocalizer (hemisphereTuple b) lam)).symm
    have hfred_inter : (interleavedLocalizer b x z).IsFredholm := by
      rw [interleavedLocalizer_def]
      exact interleaveEquiv.toContinuousLinearEquiv.isFredholm.comp
        (hfred.comp interleaveEquiv.symm.toContinuousLinearEquiv.isFredholm)
    rw [mem_cliffordSpectrum_iff, hisUnit_eq,
      isUnit_iff_injective_of_isFredholm_of_isSelfAdjoint hfred_inter
        (isSelfAdjoint_interleavedLocalizer b x z),
      injective_iff_map_eq_zero, not_forall]
    push Not
    exact ⟨fun ⟨a, ha0, hne⟩ ↦ ⟨a, hne, ha0⟩, fun ⟨a, hne, ha0⟩ ↦ ⟨a, ha0, hne⟩⟩

end InterleavedAndFredholm

end Papers.arxiv_2402_15934
