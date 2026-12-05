module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Entropy-Stable Model Reduction of One-Dimensional
   Hyperbolic Systems using Rational Quadratic Manifolds", arXiv:2407.12627v1,
   https://arxiv.org/abs/2407.12627v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic

/-!
# Pole-Free Rational Quadratic Manifolds and Cholesky Snapshot Fitting

Formalization of Section 4 of Klein, Sanderse, Costa, Pecnik, and Henkes
(`arXiv:2407.12627v1`), *Entropy-Stable Model Reduction of One-Dimensional Hyperbolic Systems using
Rational Quadratic Manifolds*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_12627.tensorContract`, `Papers.arxiv_2407_12627.ratPolyMap`,
  `Papers.arxiv_2407_12627.ratPolyMap_zero_den`
* `Papers.arxiv_2407_12627.ratQuadNum`, `Papers.arxiv_2407_12627.ratQuadDen`,
  `Papers.arxiv_2407_12627.ratQuadMap`, `Papers.arxiv_2407_12627.one_le_ratQuadDen`,
  `Papers.arxiv_2407_12627.contDiff_ratQuadMap`
* `Papers.arxiv_2407_12627.ratQuadJacobian`, `Papers.arxiv_2407_12627.hasFDerivAt_ratQuadMap`,
  `Papers.arxiv_2407_12627.fderiv_ratQuadMap`
* `Papers.arxiv_2407_12627.ratQuadFitResidual`,
  `Papers.arxiv_2407_12627.ratQuadCholeskyResidual`,
  `Papers.arxiv_2407_12627.not_convexOn_ratQuadFitResidual`,
  `Papers.arxiv_2407_12627.ratQuadFit_image_eq_cholesky_image`,
  `Papers.arxiv_2407_12627.sInf_ratQuadFit_eq_sInf_cholesky`

## Source correspondence

* `sections/Rational.tex`:
  - `\label{eq:ratpolyman}` (lines 7–13): `tensorContract`, `ratPolyMap`, `ratPolyMap_zero_den`.
  - `\label{eq:quadratslice}`, `\label{eq:quadrat}` (lines 16–29): `tensorContract_one`,
    `tensorContract_two`, `ratPolyMap_two_two_eq_quadSlice`, `ratPolyMap_two_two_eq_ratQuadMap`,
    `ratQuadNum`, `ratQuadDen`, `ratQuadMap`, `isSymm_half_add_transpose`,
    `quadForm_eq_symmetrized`, `one_le_ratQuadDen`, `ratQuadDen_pos`, `ratQuadDen_ne_zero`,
    `ratQuadMap_zero_den`, `contDiff_ratQuadMap_coord`, `contDiff_ratQuadMap`.
  - Jacobian formula (lines 30–34): `ratQuadJacobian`, `ratQuadJacobian_eq_hadamard`,
    `hasFDerivAt_ratQuadMap_coord`, `hasFDerivAt_ratQuadMap`, `fderiv_ratQuadMap`.
  - `\label{eq:optrat}`, `\label{eq:optrat2}` (lines 45–61): `hadamard_quad_mulVec_one`,
    `hadamard_cholesky_mulVec_one`, `ratQuadFitResidual`, `ratQuadCholeskyResidual`,
    `ratQuadFitResidual_eq_sum_sq_ratQuadMap`, `ratQuadCholeskyResidual_eq_ratQuadFitResidual`,
    `lowerTriangularSubmodule`, `convex_posSemidef_set`, `convex_isSymm_set`,
    `not_convexOn_ratQuadFitResidual`, `not_convexOn_ratQuadFitResidual_joint`,
    `ratQuadFit_image_eq_cholesky_image`, `sInf_ratQuadFit_eq_sInf_cholesky`,
    `isLeast_ratQuadFit_of_isLeast_cholesky`, `exists_isLeast_cholesky_of_isLeast_ratQuadFit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_12627

open Matrix
open scoped Matrix ContDiff

/-! ### 1. General Rational Polynomial Manifolds -/

section RationalPolynomial

/-- Contraction of a `k`-th order tensor slice `T : (Fin k → Fin r) → ℝ` against the `k`-fold
outer product $a^{\otimes k}$ of a reduced coordinate vector `a : Fin r → ℝ`. -/
def tensorContract {r : ℕ} (k : ℕ) (T : (Fin k → Fin r) → ℝ) (a : Fin r → ℝ) : ℝ :=
  ∑ idx : Fin k → Fin r, T idx * ∏ m : Fin k, a (idx m)

theorem tensorContract_def {r : ℕ} (k : ℕ) (T : (Fin k → Fin r) → ℝ) :
    tensorContract k T = fun a ↦ ∑ idx : Fin k → Fin r, T idx * ∏ m : Fin k, a (idx m) := by rfl

@[simp, grind =]
theorem tensorContract_apply {r : ℕ} (k : ℕ) (T : (Fin k → Fin r) → ℝ) (a : Fin r → ℝ) :
    tensorContract k T a = ∑ idx : Fin k → Fin r, T idx * ∏ m : Fin k, a (idx m) := by rfl

/-- First-order tensor contraction `tensorContract 1` coincides with the Euclidean dot product. -/
theorem tensorContract_one {r : ℕ} (v a : Fin r → ℝ) :
    tensorContract 1 (fun idx ↦ v (idx 0)) a = v ⬝ᵥ a := by
  rw [tensorContract_apply, dotProduct]
  simp_rw [show ∀ idx : Fin 1 → Fin r, (∏ m : Fin 1, a (idx m)) = a (idx 0) from
    fun _ ↦ Fin.prod_univ_one _]
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin r)) (fun j ↦ v j * a j)

/-- Second-order tensor contraction `tensorContract 2` of a matrix slice `M` against $a \otimes a$
coincides with the quadratic form `a ⬝ᵥ (M *ᵥ a)`. -/
theorem tensorContract_two {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    tensorContract 2 (fun idx ↦ M (idx 0) (idx 1)) a = a ⬝ᵥ (M *ᵥ a) := by
  rw [tensorContract_apply, dotProduct]
  simp_rw [show ∀ idx : Fin 2 → Fin r, (∏ m : Fin 2, a (idx m)) = a (idx 0) * a (idx 1) from
    fun _ ↦ Fin.prod_univ_two _]
  have h1 : (∑ idx : Fin 2 → Fin r, M (idx 0) (idx 1) * (a (idx 0) * a (idx 1))) =
      ∑ p : Fin r × Fin r, M p.1 p.2 * (a p.1 * a p.2) :=
    Equiv.sum_comp (finTwoArrowEquiv (Fin r)) fun p ↦ M p.1 p.2 * (a p.1 * a p.2)
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Element-wise rational polynomial decoder mapping reduced coordinates `a : Fin r → ℝ` to `ι → ℝ`,
parameterized by degrees `pNum`, `pDen`, tensor families `H`, `G`, and reference state `uRef`. -/
noncomputable def ratPolyMap {ι : Type*} {r : ℕ} (pNum pDen : ℕ)
    (H G : ∀ k : ℕ, ι → (Fin k → Fin r) → ℝ) (uRef : ι → ℝ) (a : Fin r → ℝ) (i : ι) : ℝ :=
  ((∑ k ∈ Finset.Icc 1 pNum, tensorContract k (H k i) a) + uRef i) /
    ((∑ k ∈ Finset.Icc 1 pDen, tensorContract k (G k i) a) + 1)

theorem ratPolyMap_def {ι : Type*} {r : ℕ} (pNum pDen : ℕ)
    (H G : ∀ k : ℕ, ι → (Fin k → Fin r) → ℝ) (uRef : ι → ℝ) :
    ratPolyMap pNum pDen H G uRef = fun a i ↦
      ((∑ k ∈ Finset.Icc 1 pNum, tensorContract k (H k i) a) + uRef i) /
        ((∑ k ∈ Finset.Icc 1 pDen, tensorContract k (G k i) a) + 1) := by rfl

@[simp, grind =]
theorem ratPolyMap_apply {ι : Type*} {r : ℕ} (pNum pDen : ℕ)
    (H G : ∀ k : ℕ, ι → (Fin k → Fin r) → ℝ) (uRef : ι → ℝ) (a : Fin r → ℝ) (i : ι) :
    ratPolyMap pNum pDen H G uRef a i =
      ((∑ k ∈ Finset.Icc 1 pNum, tensorContract k (H k i) a) + uRef i) /
        ((∑ k ∈ Finset.Icc 1 pDen, tensorContract k (G k i) a) + 1) := by rfl

/-- Setting `pDen = 0` in `ratPolyMap` sets the denominator identically to `1` and recovers the
standard polynomial manifold parameterization. -/
theorem ratPolyMap_zero_den {ι : Type*} {r : ℕ} (pNum : ℕ)
    (H G : ∀ k : ℕ, ι → (Fin k → Fin r) → ℝ) (uRef : ι → ℝ) (a : Fin r → ℝ) (i : ι) :
    ratPolyMap pNum 0 H G uRef a i =
      (∑ k ∈ Finset.Icc 1 pNum, tensorContract k (H k i) a) + uRef i := by simp

end RationalPolynomial

/-! ### 2. Pole-Free Rational Quadratic Manifolds -/

section RationalQuadratic

/-- Numerator `(a ⬝ᵥ H2 i *ᵥ a) + (H1 *ᵥ a) i + uRef i` of slice `i` of a rational quadratic
manifold. -/
def ratQuadNum {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (a : Fin r → ℝ) (i : ι) : ℝ :=
  a ⬝ᵥ (H2 i *ᵥ a) + (H1 *ᵥ a) i + uRef i

theorem ratQuadNum_def {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) :
    ratQuadNum H2 H1 uRef = fun a i ↦ a ⬝ᵥ (H2 i *ᵥ a) + (H1 *ᵥ a) i + uRef i := by rfl

@[simp, grind =]
theorem ratQuadNum_apply {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (a : Fin r → ℝ) (i : ι) :
    ratQuadNum H2 H1 uRef a i = a ⬝ᵥ (H2 i *ᵥ a) + (H1 *ᵥ a) i + uRef i := by rfl

/-- Denominator `(a ⬝ᵥ G i *ᵥ a) + 1` of slice `i` of a pole-free rational quadratic manifold. -/
def ratQuadDen {ι : Type*} {r : ℕ} (G : ι → Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) (i : ι) : ℝ :=
  a ⬝ᵥ (G i *ᵥ a) + 1

theorem ratQuadDen_def {ι : Type*} {r : ℕ} (G : ι → Matrix (Fin r) (Fin r) ℝ) :
    ratQuadDen G = fun a i ↦ a ⬝ᵥ (G i *ᵥ a) + 1 := by rfl

@[simp, grind =]
theorem ratQuadDen_apply {ι : Type*} {r : ℕ} (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r → ℝ) (i : ι) : ratQuadDen G a i = a ⬝ᵥ (G i *ᵥ a) + 1 := by rfl

/-- Pole-free rational quadratic manifold decoder `ratQuadNum H2 H1 uRef a i / ratQuadDen G a i`. -/
noncomputable def ratQuadMap {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r → ℝ) (i : ι) : ℝ :=
  ratQuadNum H2 H1 uRef a i / ratQuadDen G a i

theorem ratQuadMap_def {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ) :
    ratQuadMap H2 H1 uRef G = fun a i ↦ ratQuadNum H2 H1 uRef a i / ratQuadDen G a i := by rfl

@[simp, grind =]
theorem ratQuadMap_apply {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r → ℝ) (i : ι) :
    ratQuadMap H2 H1 uRef G a i = ratQuadNum H2 H1 uRef a i / ratQuadDen G a i := by rfl

private lemma sum_Icc_one_two (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]

/-- At degrees `pNum = 2` and `pDen = 2`, `ratPolyMap` specializes coordinatewise to the rational
quadratic slice expression with quadratic matrices `H2`, `G2` and linear matrices `H1`, `G1`. -/
theorem ratPolyMap_two_two_eq_quadSlice {ι : Type*} {r : ℕ}
    (H2 G2 : ι → Matrix (Fin r) (Fin r) ℝ) (H1 G1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ)
    (H G : ∀ k : ℕ, ι → (Fin k → Fin r) → ℝ)
    (hH1 : ∀ i idx, H 1 i idx = H1 i (idx 0)) (hH2 : ∀ i idx, H 2 i idx = H2 i (idx 0) (idx 1))
    (hG1 : ∀ i idx, G 1 i idx = G1 i (idx 0)) (hG2 : ∀ i idx, G 2 i idx = G2 i (idx 0) (idx 1))
    (a : Fin r → ℝ) (i : ι) :
    ratPolyMap 2 2 H G uRef a i =
      (a ⬝ᵥ (H2 i *ᵥ a) + (H1 *ᵥ a) i + uRef i) / (a ⬝ᵥ (G2 i *ᵥ a) + (G1 *ᵥ a) i + 1) := by
  rw [ratPolyMap_apply, sum_Icc_one_two, sum_Icc_one_two, funext (hH1 i), funext (hH2 i),
    funext (hG1 i), funext (hG2 i), tensorContract_one, tensorContract_two, tensorContract_one,
    tensorContract_two]
  simp only [mulVec]; ring_nf

/-- Setting `pNum = 2`, `pDen = 2`, and zero linear denominator slice `G 1 i = 0` in `ratPolyMap`
recovers `ratQuadMap` identically. -/
theorem ratPolyMap_two_two_eq_ratQuadMap {ι : Type*} {r : ℕ}
    (H2 G2 : ι → Matrix (Fin r) (Fin r) ℝ) (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ)
    (H G : ∀ k : ℕ, ι → (Fin k → Fin r) → ℝ)
    (hH1 : ∀ i idx, H 1 i idx = H1 i (idx 0)) (hH2 : ∀ i idx, H 2 i idx = H2 i (idx 0) (idx 1))
    (hG1 : ∀ i idx, G 1 i idx = 0) (hG2 : ∀ i idx, G 2 i idx = G2 i (idx 0) (idx 1))
    (a : Fin r → ℝ) (i : ι) : ratPolyMap 2 2 H G uRef a i = ratQuadMap H2 H1 uRef G2 a i := by
  rw [ratPolyMap_two_two_eq_quadSlice H2 G2 H1 0 uRef H G hH1 hH2
    (fun i idx ↦ by simp [hG1 i idx]) hG2 a i]
  simp [ratQuadMap_apply, ratQuadNum_apply, ratQuadDen_apply]

/-- The symmetrized part `(2⁻¹ : ℝ) • (M + Mᵀ)` of any square real matrix is symmetric. -/
theorem isSymm_half_add_transpose {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    ((2⁻¹ : ℝ) • (M + Mᵀ)).IsSymm := by
  rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Any real quadratic form `a ⬝ᵥ (M *ᵥ a)` is unchanged upon replacing `M` by its symmetric part
`(2⁻¹ : ℝ) • (M + Mᵀ)`. -/
theorem quadForm_eq_symmetrized {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (((2⁻¹ : ℝ) • (M + Mᵀ)) *ᵥ a) := by
  have htr : a ⬝ᵥ (Mᵀ *ᵥ a) = a ⬝ᵥ (M *ᵥ a) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]; ring

/-- If `G i` is positive semidefinite, then `1 ≤ ratQuadDen G a i` for all `a : Fin r → ℝ`. -/
theorem one_le_ratQuadDen {ι : Type*} {r : ℕ} {G : ι → Matrix (Fin r) (Fin r) ℝ} {i : ι}
    (hGi : (G i).PosSemidef) (a : Fin r → ℝ) : 1 ≤ ratQuadDen G a i := by
  rw [ratQuadDen_apply]
  linarith [show 0 ≤ a ⬝ᵥ (G i *ᵥ a) by simpa using hGi.dotProduct_mulVec_nonneg a]

/-- If `G i` is positive semidefinite, `ratQuadDen G a i` is strictly positive on `ℝ^r`. -/
theorem ratQuadDen_pos {ι : Type*} {r : ℕ} {G : ι → Matrix (Fin r) (Fin r) ℝ} {i : ι}
    (hGi : (G i).PosSemidef) (a : Fin r → ℝ) : 0 < ratQuadDen G a i :=
  lt_of_lt_of_le zero_lt_one (one_le_ratQuadDen hGi a)

/-- If `G i` is positive semidefinite, `ratQuadDen G a i ≠ 0` for all `a : Fin r → ℝ`. -/
theorem ratQuadDen_ne_zero {ι : Type*} {r : ℕ} {G : ι → Matrix (Fin r) (Fin r) ℝ} {i : ι}
    (hGi : (G i).PosSemidef) (a : Fin r → ℝ) : ratQuadDen G a i ≠ 0 :=
  (ratQuadDen_pos hGi a).ne'

/-- Setting `G = 0` in `ratQuadMap` recovers the quadratic manifold `ratQuadNum H2 H1 uRef`. -/
theorem ratQuadMap_zero_den {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (a : Fin r → ℝ) (i : ι) :
    ratQuadMap H2 H1 uRef 0 a i = ratQuadNum H2 H1 uRef a i := by
  simp [ratQuadMap_apply, ratQuadDen_apply]

private lemma contDiff_quadForm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : Fin r → ℝ ↦ a ⬝ᵥ (M *ᵥ a)) := by
  rw [show (fun a : Fin r → ℝ ↦ a ⬝ᵥ (M *ᵥ a)) =
      fun a ↦ ∑ j : Fin r, a j * ∑ k : Fin r, M j k * a k by ext a; simp [dotProduct, mulVec]]
  exact ContDiff.sum fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).mul
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) k))

/-- Each coordinate `a ↦ ratQuadMap H2 H1 uRef G a i` with positive semidefinite `G i` is globally
$C^\infty$ smooth on `Fin r → ℝ`. -/
theorem contDiff_ratQuadMap_coord {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) {G : ι → Matrix (Fin r) (Fin r) ℝ} {i : ι}
    (hGi : (G i).PosSemidef) : ContDiff ℝ (⊤ : ℕ∞) (fun a ↦ ratQuadMap H2 H1 uRef G a i) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun a : Fin r → ℝ ↦ (H1 *ᵥ a) i) := by
    simpa [mulVec, dotProduct] using ContDiff.sum fun k (_ : k ∈ Finset.univ) ↦
      (contDiff_const (c := H1 i k)).mul (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) k)
  exact (((contDiff_quadForm (H2 i)).add hlin).add contDiff_const).div
    ((contDiff_quadForm (G i)).add contDiff_const) (ratQuadDen_ne_zero hGi)

/-- When all denominator slices `G i` are positive semidefinite over a finite index type `ι`, the
rational quadratic decoder `ratQuadMap H2 H1 uRef G` is globally $C^\infty$ smooth on `Fin r → ℝ`.
-/
theorem contDiff_ratQuadMap {ι : Type*} [Fintype ι] {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) {G : ι → Matrix (Fin r) (Fin r) ℝ}
    (hG : ∀ i, (G i).PosSemidef) : ContDiff ℝ (⊤ : ℕ∞) (ratQuadMap H2 H1 uRef G) :=
  contDiff_pi.mpr fun i ↦ contDiff_ratQuadMap_coord H2 H1 uRef (hG i)

end RationalQuadratic

/-! ### 3. Exact Fréchet Derivative and Jacobian Matrix -/

section Jacobian

/-- Exact Jacobian matrix `∂φ/∂a : Matrix ι (Fin r) ℝ` of the pole-free rational quadratic decoder
`ratQuadMap H2 H1 uRef G` evaluated at `a : Fin r → ℝ`. -/
noncomputable def ratQuadJacobian {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r → ℝ) : Matrix ι (Fin r) ℝ :=
  Matrix.of fun i j ↦
    (2 * (H2 i *ᵥ a) j + H1 i j) / ratQuadDen G a i -
      (ratQuadNum H2 H1 uRef a i / (ratQuadDen G a i) ^ 2) * (2 * (G i *ᵥ a) j)

theorem ratQuadJacobian_def {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    ratQuadJacobian H2 H1 uRef G a = Matrix.of fun i j ↦
      (2 * (H2 i *ᵥ a) j + H1 i j) / ratQuadDen G a i -
        (ratQuadNum H2 H1 uRef a i / (ratQuadDen G a i) ^ 2) * (2 * (G i *ᵥ a) j) := by rfl

@[simp, grind =]
theorem ratQuadJacobian_apply {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r → ℝ) (i : ι) (j : Fin r) :
    ratQuadJacobian H2 H1 uRef G a i j =
      (2 * (H2 i *ᵥ a) j + H1 i j) / ratQuadDen G a i -
        (ratQuadNum H2 H1 uRef a i / (ratQuadDen G a i) ^ 2) * (2 * (G i *ᵥ a) j) := by rfl

/-- Matrix Hadamard representation of `ratQuadJacobian`, expressing the second term via element-wise
Hadamard multiplication with slice-wise `2 * (G i *ᵥ a)`. -/
theorem ratQuadJacobian_eq_hadamard {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    ratQuadJacobian H2 H1 uRef G a =
      Matrix.of (fun i j ↦ (2 * (H2 i *ᵥ a) j + H1 i j) / ratQuadDen G a i) -
        (Matrix.of fun i (_ : Fin r) ↦ ratQuadNum H2 H1 uRef a i / (ratQuadDen G a i) ^ 2) ⊙
          Matrix.of (fun i j ↦ 2 * (G i *ᵥ a) j) := by
  ext i j; simp [ratQuadJacobian_apply]

private lemma hasFDerivAt_quadForm_of_isSymm {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsSymm) (a : Fin r → ℝ) :
    HasFDerivAt (fun x : Fin r → ℝ ↦ x ⬝ᵥ (M *ᵥ x))
      ((dotProductBilin ℝ ℝ ((2 : ℝ) • (M *ᵥ a))).toContinuousLinearMap) a := by
  rw [show (fun x : Fin r → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) =
      fun x ↦ ∑ p ∈ (Finset.univ : Finset (Fin r × Fin r)), M p.1 p.2 * (x p.1 * x p.2) by
    ext x; rw [Fintype.sum_prod_type]; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin r × Fin r)))
    (A := fun p (x : Fin r → ℝ) ↦ M p.1 p.2 * (x p.1 * x p.2))
    (A' := fun p ↦ M p.1 p.2 • (a p.1 • ContinuousLinearMap.proj (R := ℝ) p.2 +
      a p.2 • ContinuousLinearMap.proj (R := ℝ) p.1))
    fun p _ ↦ by
      have hp1 : HasFDerivAt (fun x : Fin r → ℝ ↦ x p.1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p.1) a :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p.1).hasFDerivAt
      have hp2 : HasFDerivAt (fun x : Fin r → ℝ ↦ x p.2)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p.2) a :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p.2).hasFDerivAt
      simpa using (hp1.mul hp2).const_mul (M p.1 p.2)).congr_fderiv
    ?_
  ext v
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, dotProduct, Pi.smul_apply,
    mulVec, Fintype.sum_prod_type]
  have hsum : (∑ x : Fin r, ∑ y : Fin r, M x y * (a x * v y + a y * v x)) =
      (∑ x : Fin r, ∑ y : Fin r, M x y * a x * v y) +
        ∑ x : Fin r, ∑ y : Fin r, M x y * a y * v x := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : (∑ x : Fin r, ∑ y : Fin r, M x y * a x * v y) =
      ∑ x : Fin r, ∑ y : Fin r, M x y * a y * v x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M j k = M k j by
      simpa [transpose_apply] using congr_arg (fun X : Matrix (Fin r) (Fin r) ℝ ↦ X k j) hM]
  have hrhs : (∑ x : Fin r, 2 * (∑ j : Fin r, M x j * a j) * v x) =
      2 * ∑ x : Fin r, ∑ j : Fin r, M x j * a j * v x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      (mul_assoc (2 : ℝ) _ (v x)).trans (congrArg (2 * ·) (Finset.sum_mul _ _ (v x)))
  linarith

private lemma hasFDerivAt_mulVec_coord {ι : Type*} {r : ℕ} (H1 : Matrix ι (Fin r) ℝ) (i : ι)
    (a : Fin r → ℝ) : HasFDerivAt (fun x : Fin r → ℝ ↦ (H1 *ᵥ x) i)
      ((dotProductBilin ℝ ℝ (H1.row i)).toContinuousLinearMap) a := by
  rw [show (fun x : Fin r → ℝ ↦ (H1 *ᵥ x) i) =
      fun x ↦ ∑ j ∈ (Finset.univ : Finset (Fin r)), H1 i j * x j by
    ext x; simp [mulVec, dotProduct]]
  refine (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin r)))
    (A := fun j (x : Fin r → ℝ) ↦ H1 i j * x j)
    (A' := fun j ↦ H1 i j • ContinuousLinearMap.proj (R := ℝ) j)
    fun j _ ↦ by
      have hj : HasFDerivAt (fun x : Fin r → ℝ ↦ x j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j) a :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).hasFDerivAt
      simpa using hj.const_mul (H1 i j)).congr_fderiv ?_
  ext v; simp [dotProduct]

/-- Coordinatewise Fréchet derivative of `ratQuadMap`: when `(H2 i).IsSymm` and `(G i).PosSemidef`,
slice `i` has Fréchet derivative given by dot product with row `i` of `ratQuadJacobian`. -/
theorem hasFDerivAt_ratQuadMap_coord {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ) {i : ι}
    (hH2i : (H2 i).IsSymm) (hGi : (G i).PosSemidef) (a : Fin r → ℝ) :
    HasFDerivAt (fun x ↦ ratQuadMap H2 H1 uRef G x i)
      ((dotProductBilin ℝ ℝ ((ratQuadJacobian H2 H1 uRef G a).row i)).toContinuousLinearMap) a := by
  have hnum : HasFDerivAt (fun x ↦ ratQuadNum H2 H1 uRef x i)
      ((dotProductBilin ℝ ℝ ((2 : ℝ) • (H2 i *ᵥ a))).toContinuousLinearMap +
        (dotProductBilin ℝ ℝ (H1.row i)).toContinuousLinearMap) a := by
    simpa [ratQuadNum_def] using ((hasFDerivAt_quadForm_of_isSymm hH2i a).add
      (hasFDerivAt_mulVec_coord H1 i a)).add_const (uRef i)
  have hden : HasFDerivAt (fun x ↦ ratQuadDen G x i)
      ((dotProductBilin ℝ ℝ ((2 : ℝ) • (G i *ᵥ a))).toContinuousLinearMap) a := by
    simpa [ratQuadDen_def] using
      (hasFDerivAt_quadForm_of_isSymm hGi.isHermitian.isSymm a).add_const (1 : ℝ)
  have hne : ratQuadDen G a i ≠ 0 := ratQuadDen_ne_zero hGi a
  rw [show (fun x ↦ ratQuadMap H2 H1 uRef G x i) =
      fun x ↦ ratQuadNum H2 H1 uRef x i * (ratQuadDen G x i)⁻¹ by
    ext x; simp [ratQuadMap_apply, div_eq_mul_inv]]
  refine (hnum.mul ((hasFDerivAt_inv' (𝕜 := ℝ) hne).comp a hden)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, smul_eq_mul, dotProduct, Pi.smul_apply, row_apply,
    ratQuadJacobian_apply]
  have hlhs : ratQuadNum H2 H1 uRef a i *
        -((ratQuadDen G a i)⁻¹ * (∑ x : Fin r, 2 * (G i *ᵥ a) x * v x) * (ratQuadDen G a i)⁻¹) +
      (ratQuadDen G a i)⁻¹ * ((∑ x : Fin r, 2 * (H2 i *ᵥ a) x * v x) + ∑ x : Fin r, H1 i x * v x) =
      ∑ x : Fin r, ((2 * (H2 i *ᵥ a) x + H1 i x) / ratQuadDen G a i -
        ratQuadNum H2 H1 uRef a i / ratQuadDen G a i ^ 2 * (2 * (G i *ᵥ a) x)) * v x := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    field_simp [hne]; ring
  simpa [mul_assoc] using hlhs

/-- Full vector-valued Fréchet derivative of `ratQuadMap H2 H1 uRef G` on `Fin r → ℝ` when every
slice `H2 i` is symmetric and every denominator slice `G i` is positive semidefinite. -/
theorem hasFDerivAt_ratQuadMap {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (hH2 : ∀ i, (H2 i).IsSymm) (hG : ∀ i, (G i).PosSemidef) (a : Fin r → ℝ) :
    HasFDerivAt (ratQuadMap H2 H1 uRef G)
      ((ratQuadJacobian H2 H1 uRef G a).mulVecLin.toContinuousLinearMap) a := by
  refine (hasFDerivAt_pi.mpr fun i ↦
    hasFDerivAt_ratQuadMap_coord H2 H1 uRef G (hH2 i) (hG i) a).congr_fderiv ?_
  ext v i; simp [mulVec, dotProduct]

/-- Exact Fréchet derivative `fderiv ℝ (ratQuadMap H2 H1 uRef G) a` as the continuous linear map
induced by `ratQuadJacobian H2 H1 uRef G a`. -/
theorem fderiv_ratQuadMap {ι : Type*} {r : ℕ} (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ)
    (hH2 : ∀ i, (H2 i).IsSymm) (hG : ∀ i, (G i).PosSemidef) (a : Fin r → ℝ) :
    fderiv ℝ (ratQuadMap H2 H1 uRef G) a =
      (ratQuadJacobian H2 H1 uRef G a).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_ratQuadMap H2 H1 uRef G hH2 hG a).fderiv

end Jacobian

/-! ### 4. Snapshot Fitting, Convexity, and Cholesky Reparameterization -/

section SnapshotFitting

/-- Vectorized Hadamard row-sum identity: entry `j` of `((A * M) ⊙ A) *ᵥ 1` equals the quadratic
form `(A j) ⬝ᵥ (M *ᵥ A j)` evaluated on row `j` of `A`. -/
theorem hadamard_quad_mulVec_one {ι : Type*} {r : ℕ}
    (A : Matrix ι (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) (j : ι) :
    (((A * M) ⊙ A) *ᵥ (fun _ ↦ (1 : ℝ))) j = A j ⬝ᵥ (M *ᵥ A j) := by
  have hlhs : (((A * M) ⊙ A) *ᵥ (fun _ ↦ (1 : ℝ))) j =
      ∑ k : Fin r, (∑ l : Fin r, A j l * M l k) * A j k := by
    rw [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hadamard_apply, Matrix.mul_apply, mul_one]
  rw [hlhs]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cholesky Hadamard row-sum identity: entry `j` of `((A * L) ⊙ (A * L)) *ᵥ 1` equals the
quadratic form `(A j) ⬝ᵥ ((L * Lᵀ) *ᵥ A j)`. -/
theorem hadamard_cholesky_mulVec_one {ι : Type*} {r : ℕ}
    (A : Matrix ι (Fin r) ℝ) (L : Matrix (Fin r) (Fin r) ℝ) (j : ι) :
    (((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ (1 : ℝ))) j = A j ⬝ᵥ ((L * Lᵀ) *ᵥ A j) := by
  let v : Fin r → ℝ := A.row j
  change (((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ (1 : ℝ))) j = v ⬝ᵥ ((L * Lᵀ) *ᵥ v)
  have hlhs : (((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ (1 : ℝ))) j = (Lᵀ *ᵥ v) ⬝ᵥ (Lᵀ *ᵥ v) := by
    rw [mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hadamard_apply, Matrix.mul_apply, mul_one, mulVec, dotProduct,
      show (∑ l : Fin r, A j l * L l k) = ∑ l : Fin r, Lᵀ k l * v l from
        Finset.sum_congr rfl fun l _ ↦ by simp [v, mul_comm]]
  have hvec : Lᵀ *ᵥ v = vecMul v L := by ext k; simp [mulVec, vecMul, dotProduct, mul_comm]
  calc (((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ (1 : ℝ))) j
      = (Lᵀ *ᵥ v) ⬝ᵥ (Lᵀ *ᵥ v) := hlhs
    _ = (v ᵥ* L) ⬝ᵥ (Lᵀ *ᵥ v) := by nth_rw 1 [hvec]
    _ = v ⬝ᵥ (L *ᵥ (Lᵀ *ᵥ v)) := (dotProduct_mulVec v L (Lᵀ *ᵥ v)).symm
    _ = v ⬝ᵥ ((L * Lᵀ) *ᵥ v) := by rw [mulVec_mulVec]

/-- Squared Euclidean snapshot fitting residual for a single spatial/variable slice with quadratic
denominator matrix `G`, quadratic numerator matrix `H`, linear vector `h`, and offset `u`. -/
noncomputable def ratQuadFitResidual {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ)
    (G H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin ns, (y j - ((((A * H) ⊙ A) *ᵥ (fun _ ↦ 1)) j + (A *ᵥ h) j + u) /
    ((((A * G) ⊙ A) *ᵥ (fun _ ↦ 1)) j + 1)) ^ 2

theorem ratQuadFitResidual_def {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    ratQuadFitResidual A y = fun G H h u ↦
      ∑ j : Fin ns, (y j - ((((A * H) ⊙ A) *ᵥ (fun _ ↦ 1)) j + (A *ᵥ h) j + u) /
        ((((A * G) ⊙ A) *ᵥ (fun _ ↦ 1)) j + 1)) ^ 2 := by rfl

@[simp, grind =]
theorem ratQuadFitResidual_apply {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ)
    (G H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) :
    ratQuadFitResidual A y G H h u =
      ∑ j : Fin ns, (y j - ((((A * H) ⊙ A) *ᵥ (fun _ ↦ 1)) j + (A *ᵥ h) j + u) /
        ((((A * G) ⊙ A) *ᵥ (fun _ ↦ 1)) j + 1)) ^ 2 := by rfl

/-- Cholesky-parameterized squared Euclidean snapshot fitting residual replacing `G` by `L * Lᵀ`
via the Hadamard square `(A * L) ⊙ (A * L)`. -/
noncomputable def ratQuadCholeskyResidual {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ)
    (y : Fin ns → ℝ) (L H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin ns, (y j - ((((A * H) ⊙ A) *ᵥ (fun _ ↦ 1)) j + (A *ᵥ h) j + u) /
    ((((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ 1)) j + 1)) ^ 2

theorem ratQuadCholeskyResidual_def {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    ratQuadCholeskyResidual A y = fun L H h u ↦
      ∑ j : Fin ns, (y j - ((((A * H) ⊙ A) *ᵥ (fun _ ↦ 1)) j + (A *ᵥ h) j + u) /
        ((((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ 1)) j + 1)) ^ 2 := by rfl

@[simp, grind =]
theorem ratQuadCholeskyResidual_apply {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ)
    (L H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) :
    ratQuadCholeskyResidual A y L H h u =
      ∑ j : Fin ns, (y j - ((((A * H) ⊙ A) *ᵥ (fun _ ↦ 1)) j + (A *ᵥ h) j + u) /
        ((((A * L) ⊙ (A * L)) *ᵥ (fun _ ↦ 1)) j + 1)) ^ 2 := by rfl

/-- Evaluating `ratQuadFitResidual` on slice `i` parameters `(G i, H2 i, H1.row i, uRef i)` equals
the sum over snapshots `j : Fin ns` of `(y j - ratQuadMap H2 H1 uRef G (A j) i) ^ 2`. -/
theorem ratQuadFitResidual_eq_sum_sq_ratQuadMap {ι : Type*} {ns r : ℕ}
    (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) (H2 : ι → Matrix (Fin r) (Fin r) ℝ)
    (H1 : Matrix ι (Fin r) ℝ) (uRef : ι → ℝ) (G : ι → Matrix (Fin r) (Fin r) ℝ) (i : ι) :
    ratQuadFitResidual A y (G i) (H2 i) (H1.row i) (uRef i) =
      ∑ j : Fin ns, (y j - ratQuadMap H2 H1 uRef G (A j) i) ^ 2 := by
  rw [ratQuadFitResidual_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadamard_quad_mulVec_one, hadamard_quad_mulVec_one, ratQuadMap_apply, ratQuadNum_apply,
    ratQuadDen_apply, show (A *ᵥ H1.row i) j = (H1 *ᵥ A j) i by
      simp only [mulVec, dotProduct, row_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]

/-- Exact algebraic identity between the Cholesky-parameterized residual at `L` and the original
rational fitting residual at `G = L * Lᵀ`. -/
theorem ratQuadCholeskyResidual_eq_ratQuadFitResidual {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ)
    (y : Fin ns → ℝ) (L H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) :
    ratQuadCholeskyResidual A y L H h u = ratQuadFitResidual A y (L * Lᵀ) H h u := by
  simp only [ratQuadCholeskyResidual_apply, ratQuadFitResidual_apply,
    hadamard_cholesky_mulVec_one, hadamard_quad_mulVec_one]

/-- The real vector subspace $\mathbb{L}^r \subset \mathbb{R}^{r \times r}$ of `r × r` lower
triangular matrices. -/
def lowerTriangularSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ) where
  carrier := {L : Matrix (Fin r) (Fin r) ℝ | L.IsLowerTriangular}
  add_mem' {L₁ L₂} h₁ h₂ i j hij := by simp [h₁ hij, h₂ hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {L} hL i j hij := by simp [hL hij]

theorem lowerTriangularSubmodule_def (r : ℕ) :
    (lowerTriangularSubmodule r : Set (Matrix (Fin r) (Fin r) ℝ)) =
      {L : Matrix (Fin r) (Fin r) ℝ | L.IsLowerTriangular} := by rfl

@[simp, grind =]
theorem mem_lowerTriangularSubmodule {r : ℕ} (L : Matrix (Fin r) (Fin r) ℝ) :
    L ∈ lowerTriangularSubmodule r ↔ L.IsLowerTriangular := by rfl

private lemma posSemidef_smul_real {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_smul, star_trivial, hM.isHermitian.eq]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hM.dotProduct_mulVec_nonneg x)

private lemma posSemidef_mul_transpose_self {r : ℕ} (L : Matrix (Fin r) (Fin r) ℝ) :
    (L * Lᵀ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by simp [IsHermitian]) fun x ↦ ?_
  have hvec : Lᵀ *ᵥ x = vecMul x L := by ext k; simp [mulVec, vecMul, dotProduct, mul_comm]
  have hquad : star x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← hvec]
  rw [hquad, dotProduct]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The cone $\mathbb{S}^r_+$ of `r × r` real positive semidefinite matrices is convex. -/
theorem convex_posSemidef_set (r : ℕ) : Convex ℝ {G : Matrix (Fin r) (Fin r) ℝ | G.PosSemidef} :=
  fun _ hG₁ _ hG₂ _ _ ha hb _ ↦ (posSemidef_smul_real hG₁ ha).add (posSemidef_smul_real hG₂ hb)

/-- The subspace $\mathbb{S}^r$ of `r × r` real symmetric matrices is convex. -/
theorem convex_isSymm_set (r : ℕ) : Convex ℝ {H : Matrix (Fin r) (Fin r) ℝ | H.IsSymm} := by
  intro H₁ hH₁ H₂ hH₂ a b _ _ _
  simp only [Set.mem_ofPred_eq, IsSymm, transpose_add, transpose_smul, hH₁.eq, hH₂.eq]

/-- Despite the convexity of $\mathbb{S}^r_+$ and $\mathbb{S}^r$, the rational fitting objective
`ratQuadFitResidual` is non-convex in the denominator matrix `G` on $\mathbb{S}^r_+$. -/
theorem not_convexOn_ratQuadFitResidual :
    ¬ ConvexOn ℝ {G : Matrix (Fin 1) (Fin 1) ℝ | G.PosSemidef}
      (fun G ↦ ratQuadFitResidual (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (2 : ℝ)) G 0 0 1) := by
  intro hconv
  let G₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let G₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h1_psd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    simpa using posSemidef_mul_transpose_self (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hineq := hconv.2 (Matrix.PosSemidef.zero : G₀.PosSemidef)
    (posSemidef_smul_real h1_psd (by norm_num : (0 : ℝ) ≤ 2) : G₂.PosSemidef)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hineq
  have eval_res (c : ℝ) : ratQuadFitResidual (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (2 : ℝ))
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 = (2 - (c + 1)⁻¹) ^ 2 := by
    simp [ratQuadFitResidual_apply, mulVec, dotProduct]
  have hmid : (1 / 2 : ℝ) • G₀ + (1 / 2 : ℝ) • G₂ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [G₀, G₂]
  have eval_zero : ratQuadFitResidual (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (2 : ℝ))
      0 0 0 1 = 1 := by
    simp [ratQuadFitResidual_apply, mulVec, dotProduct]; norm_num
  rw [hmid, eval_res 1, eval_zero, eval_res 2] at hineq
  norm_num [smul_eq_mul] at hineq

/-- Joint non-convexity of `ratQuadFitResidual` on the full feasible domain
$\mathbb{S}^1_+ \times \mathbb{S}^1 \times \mathbb{R}^1 \times \mathbb{R}$. -/
theorem not_convexOn_ratQuadFitResidual_joint :
    ¬ ConvexOn ℝ
      {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) × ℝ |
        p.1.PosSemidef ∧ p.2.1.IsSymm}
      (fun p ↦ ratQuadFitResidual (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ (2 : ℝ)) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  intro hjoint
  apply not_convexOn_ratQuadFitResidual
  refine ⟨convex_posSemidef_set 1, fun G₁ hG₁ G₂ hG₂ a b ha hb hab ↦ ?_⟩
  have hineq := hjoint.2 ⟨hG₁, isSymm_zero⟩ ⟨hG₂, isSymm_zero⟩ ha hb hab
    (x := (G₁, 0, 0, 1)) (y := (G₂, 0, 0, 1))
  dsimp only [Prod.smul_mk, Prod.mk_add_mk] at hineq
  rwa [show a • (0 : Matrix (Fin 1) (Fin 1) ℝ) + b • 0 = 0 by simp,
    show a • (0 : Fin 1 → ℝ) + b • 0 = 0 by simp,
    show a • (1 : ℝ) + b • (1 : ℝ) = 1 by simpa [smul_eq_mul] using hab] at hineq

/-- Every snapshot fitting residual `ratQuadFitResidual A y G H h u` is nonnegative. -/
theorem ratQuadFitResidual_nonneg {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ)
    (G H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) :
    0 ≤ ratQuadFitResidual A y G H h u := by
  rw [ratQuadFitResidual_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every Cholesky snapshot fitting residual `ratQuadCholeskyResidual A y L H h u` is nonnegative.
-/
theorem ratQuadCholeskyResidual_nonneg {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ)
    (L H : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) (u : ℝ) :
    0 ≤ ratQuadCholeskyResidual A y L H h u := by
  rw [ratQuadCholeskyResidual_eq_ratQuadFitResidual]
  exact ratQuadFitResidual_nonneg A y (L * Lᵀ) H h u

/-- The feasible objective image of the positive-semidefinite rational fitting problem is nonempty.
-/
theorem ratQuadFit_image_nonempty {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    {v : ℝ | ∃ G H : Matrix (Fin r) (Fin r) ℝ, G.PosSemidef ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadFitResidual A y G H h u}.Nonempty :=
  ⟨ratQuadFitResidual A y 0 0 0 0, 0, 0, Matrix.PosSemidef.zero, isSymm_zero, 0, 0, rfl⟩

/-- The feasible objective image of the positive-semidefinite rational fitting problem is bounded
below by `0`. -/
theorem ratQuadFit_image_bddBelow {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    BddBelow {v : ℝ | ∃ G H : Matrix (Fin r) (Fin r) ℝ, G.PosSemidef ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadFitResidual A y G H h u} :=
  ⟨0, fun _ ⟨G, H, _, _, h, u, hEq⟩ ↦ hEq ▸ ratQuadFitResidual_nonneg A y G H h u⟩

/-- Exact equality of the feasible objective value sets of the positive-semidefinite constrained
fitting problem over $\mathbb{S}^r_+$ and the unconstrained lower-triangular Cholesky
reparameterization over $\mathbb{L}^r$. -/
theorem ratQuadFit_image_eq_cholesky_image {ns r : ℕ}
    (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    {v : ℝ | ∃ G H : Matrix (Fin r) (Fin r) ℝ, G.PosSemidef ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadFitResidual A y G H h u} =
    {v : ℝ | ∃ L H : Matrix (Fin r) (Fin r) ℝ, L.IsLowerTriangular ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadCholeskyResidual A y L H h u} := by
  ext v; constructor
  · rintro ⟨G, H, hG, hH, h, u, rfl⟩
    obtain ⟨L, hL, _, rfl⟩ := hG.exists_isLowerTriangular_mul_transpose_self
    exact ⟨L, H, hL, hH, h, u, (ratQuadCholeskyResidual_eq_ratQuadFitResidual A y L H h u).symm⟩
  · rintro ⟨L, H, _, hH, h, u, rfl⟩
    exact ⟨L * Lᵀ, H, posSemidef_mul_transpose_self L, hH, h, u,
      ratQuadCholeskyResidual_eq_ratQuadFitResidual A y L H h u⟩

/-- The infimum of the positive-semidefinite rational fitting objective is nonnegative. -/
theorem zero_le_sInf_ratQuadFit {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    0 ≤ sInf {v : ℝ | ∃ G H : Matrix (Fin r) (Fin r) ℝ, G.PosSemidef ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadFitResidual A y G H h u} :=
  le_csInf (ratQuadFit_image_nonempty A y) fun _ ⟨G, H, _, _, h, u, hEq⟩ ↦
    hEq ▸ ratQuadFitResidual_nonneg A y G H h u

/-- Exact equality of the optimal objective values (`sInf`) of the positive-semidefinite rational
fitting problem and its lower-triangular Cholesky reparameterization. -/
theorem sInf_ratQuadFit_eq_sInf_cholesky {ns r : ℕ}
    (A : Matrix (Fin ns) (Fin r) ℝ) (y : Fin ns → ℝ) :
    sInf {v : ℝ | ∃ G H : Matrix (Fin r) (Fin r) ℝ, G.PosSemidef ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadFitResidual A y G H h u} =
    sInf {v : ℝ | ∃ L H : Matrix (Fin r) (Fin r) ℝ, L.IsLowerTriangular ∧ H.IsSymm ∧
      ∃ (h : Fin r → ℝ) (u : ℝ), v = ratQuadCholeskyResidual A y L H h u} :=
  congrArg sInf (ratQuadFit_image_eq_cholesky_image A y)

/-- Any global minimizer `(L, H, h, u)` of the lower-triangular Cholesky problem induces a global
minimizer `(L * Lᵀ, H, h, u)` of the positive-semidefinite rational fitting problem. -/
theorem isLeast_ratQuadFit_of_isLeast_cholesky {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ)
    (y : Fin ns → ℝ) {L H : Matrix (Fin r) (Fin r) ℝ} {h : Fin r → ℝ} {u : ℝ}
    (hMin : IsLeast
      {v : ℝ | ∃ L' H' : Matrix (Fin r) (Fin r) ℝ, L'.IsLowerTriangular ∧ H'.IsSymm ∧
        ∃ (h' : Fin r → ℝ) (u' : ℝ), v = ratQuadCholeskyResidual A y L' H' h' u'}
      (ratQuadCholeskyResidual A y L H h u)) :
    (L * Lᵀ).PosSemidef ∧ IsLeast
      {v : ℝ | ∃ G' H' : Matrix (Fin r) (Fin r) ℝ, G'.PosSemidef ∧ H'.IsSymm ∧
        ∃ (h' : Fin r → ℝ) (u' : ℝ), v = ratQuadFitResidual A y G' H' h' u'}
      (ratQuadFitResidual A y (L * Lᵀ) H h u) :=
  ⟨posSemidef_mul_transpose_self L, by
    rwa [ratQuadFit_image_eq_cholesky_image, ← ratQuadCholeskyResidual_eq_ratQuadFitResidual]⟩

/-- Any global minimizer `(G, H, h, u)` of the positive-semidefinite rational fitting problem
admits a lower-triangular Cholesky factor `L` with nonnegative diagonal such that `G = L * Lᵀ` and
`(L, H, h, u)` globally minimizes the Cholesky problem. -/
theorem exists_isLeast_cholesky_of_isLeast_ratQuadFit {ns r : ℕ} (A : Matrix (Fin ns) (Fin r) ℝ)
    (y : Fin ns → ℝ) {G H : Matrix (Fin r) (Fin r) ℝ} {h : Fin r → ℝ} {u : ℝ} (hG : G.PosSemidef)
    (hMin : IsLeast
      {v : ℝ | ∃ G' H' : Matrix (Fin r) (Fin r) ℝ, G'.PosSemidef ∧ H'.IsSymm ∧
        ∃ (h' : Fin r → ℝ) (u' : ℝ), v = ratQuadFitResidual A y G' H' h' u'}
      (ratQuadFitResidual A y G H h u)) :
    ∃ L : Matrix (Fin r) (Fin r) ℝ, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ G = L * Lᵀ ∧
      IsLeast
        {v : ℝ | ∃ L' H' : Matrix (Fin r) (Fin r) ℝ, L'.IsLowerTriangular ∧ H'.IsSymm ∧
          ∃ (h' : Fin r → ℝ) (u' : ℝ), v = ratQuadCholeskyResidual A y L' H' h' u'}
        (ratQuadCholeskyResidual A y L H h u) := by
  obtain ⟨L, hL, hdiag, rfl⟩ := hG.exists_isLowerTriangular_mul_transpose_self
  exact ⟨L, hL, hdiag, rfl, by
    rwa [← ratQuadFit_image_eq_cholesky_image, ratQuadCholeskyResidual_eq_ratQuadFitResidual]⟩

end SnapshotFitting

end Papers.arxiv_2407_12627
