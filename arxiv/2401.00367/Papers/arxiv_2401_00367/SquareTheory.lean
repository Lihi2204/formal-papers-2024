module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven W. Su, "Special Stable Matrices and
   Their Non-square Counterpart", arXiv:2401.00367, https://arxiv.org/abs/2401.00367. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2401_00367.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Matrix.Normal

/-!
# Square-Matrix Stability Theory for Real Matrices

Formalization of the square-matrix stability results underlying Steven W. Su's preprint
*Special Stable Matrices and Their Non-square Counterpart* (`arXiv:2401.00367`):

1. **Volterra–Lyapunov stability inheritance and D-stability**: invariance under principal
   submatrices and injective submatrix selections (`IsVolterraLyapunovStable.submatrix_injective`,
   `IsVolterraLyapunovStable.principalSubmatrix`), positive stability under right and left positive
   diagonal scaling (`IsVolterraLyapunovStable.isPosStable_mul_diagonal`,
   `IsVolterraLyapunovStable.isPosStable_diagonal_mul`), D-stability
   (`IsVolterraLyapunovStable.isDStable`), and corresponding principal/injective submatrix
   corollaries (`IsVolterraLyapunovStable.principalSubmatrix_mul_diagonal_isPosStable`,
   `IsVolterraLyapunovStable.principalSubmatrix_isDStable`,
   `IsVolterraLyapunovStable.submatrix_injective_mul_diagonal_isPosStable`,
   `IsVolterraLyapunovStable.submatrix_injective_isDStable`).
2. **Column diagonal balanced dominance criteria**: positive definiteness of Hermitian strictly
   column diagonally dominant matrices with positive diagonal
   (`posDef_of_isHermitian_of_isStrictlyColDiagDominant_of_diag_pos`), inheritance of strict
   column diagonal dominance from entrywise-absolute balanced dominance
   (`isStrictlyColDiagDominant_add_transpose_of_absEntrywise`), and sufficiency of positive
   diagonally balanced dominance for square and simultaneous non-square Volterra–Lyapunov stability
   (`IsPosDiagBalancedDominant.isVolterraLyapunovStable`,
   `IsSimultaneousPosDiagBalancedDominant.isSimultaneousVolterraLyapunovStable`).
3. **Normal real matrices**: positive definiteness of `A + Aᵀ` for normal positive-stable real
   matrices via unitary diagonalization (`IsPosStable.posDef_add_transpose_of_isStarNormal`),
   individual and simultaneous Volterra–Lyapunov stability with identity scaling
   (`IsPosStable.isVolterraLyapunovStable_of_isStarNormal`,
   `normal_isPosStable_iff_isVolterraLyapunovStable`, `normal_isPosStable_iff_isDStable`,
   `normal_family_isSimultaneousVolterraLyapunovStable`), and the equivalence theorems for single
   normal matrices and families (`normal_tfae`, `normal_family_tfae`). Note that for normal real
   matrices, positive stability alone suffices without an off-diagonal sign condition, strictly
   generalizing the intersection reading of the source lemmas.

## Main declarations

* `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.submatrix_injective`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.principalSubmatrix`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.isPosStable_mul_diagonal`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.isPosStable_diagonal_mul`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.isDStable`,
  `IsVolterraLyapunovStable.principalSubmatrix_mul_diagonal_isPosStable`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.principalSubmatrix_isDStable`,
  `IsVolterraLyapunovStable.submatrix_injective_mul_diagonal_isPosStable`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable.submatrix_injective_isDStable`.
* `Papers.«arxiv-2401.00367».posDef_of_isHermitian_of_isStrictlyColDiagDominant_of_diag_pos`,
  `Papers.«arxiv-2401.00367».isStrictlyColDiagDominant_add_transpose_of_absEntrywise`,
  `Papers.«arxiv-2401.00367».IsPosDiagBalancedDominant.isVolterraLyapunovStable`,
  `IsSimultaneousPosDiagBalancedDominant.isSimultaneousVolterraLyapunovStable`.
* `Papers.«arxiv-2401.00367».IsPosStable.posDef_add_transpose_of_isStarNormal`,
  `Papers.«arxiv-2401.00367».IsPosStable.isVolterraLyapunovStable_of_isStarNormal`,
  `Papers.«arxiv-2401.00367».normal_isPosStable_iff_isVolterraLyapunovStable`,
  `Papers.«arxiv-2401.00367».normal_isPosStable_iff_isDStable`,
  `Papers.«arxiv-2401.00367».normal_tfae`,
  `Papers.«arxiv-2401.00367».normal_family_isSimultaneousVolterraLyapunovStable`,
  `Papers.«arxiv-2401.00367».normal_family_tfae`.

## Source correspondence

* `VO2.tex`:
  - Lemma 1 (`\label{lemma2}`): `IsVolterraLyapunovStable.principalSubmatrix` through
    `IsVolterraLyapunovStable.submatrix_injective_isDStable`.
  - Definition 4 and Note 1:
    `posDef_of_isHermitian_of_isStrictlyColDiagDominant_of_diag_pos`,
    `isStrictlyColDiagDominant_add_transpose_of_absEntrywise`,
    `IsPosDiagBalancedDominant.isVolterraLyapunovStable`,
    `IsSimultaneousPosDiagBalancedDominant.isSimultaneousVolterraLyapunovStable`.
  - Lemmas 4 and 5 (`\label{lem2}`, `\label{lem33}`): generalized (without off-diagonal sign
    hypotheses) in `IsPosStable.posDef_add_transpose_of_isStarNormal` through `normal_family_tfae`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2401_00367

/-! ### 1. Volterra–Lyapunov Stability, Principal Submatrices, and D-Stability -/

section VolterraLyapunovSubmatrices

private lemma submatrix_mul_diagonal_add_diagonal_mul_transpose
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) (f : κ → ι) :
    A.submatrix f f * Matrix.diagonal (d ∘ f) + Matrix.diagonal (d ∘ f) * (A.submatrix f f)ᵀ =
      (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ).submatrix f f := by
  ext i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma real_posDef_complex_quadratic_re_pos
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {w : ι → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ w).re := by
  let wre : ι → ℝ := fun i ↦ (w i).re
  let wim : ι → ℝ := fun i ↦ (w i).im
  have hre_eq : (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ w).re =
      wre ⬝ᵥ M *ᵥ wre + wim ⬝ᵥ M *ᵥ wim := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Matrix.map_apply,
      Complex.coe_algebraMap, Complex.re_sum, Complex.star_def, wre, wim]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hdisj : wre ≠ 0 ∨ wim ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    ext i
    refine Complex.ext ?_ ?_
    · simpa [wre] using congr_fun h.1 i
    · simpa [wim] using congr_fun h.2 i
  have hre_nonneg : 0 ≤ wre ⬝ᵥ M *ᵥ wre := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg wre
  have him_nonneg : 0 ≤ wim ⬝ᵥ M *ᵥ wim := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg wim
  rw [hre_eq]
  rcases hdisj with hre_ne | him_ne
  · have hpos : 0 < wre ⬝ᵥ M *ᵥ wre := by simpa using hM.dotProduct_mulVec_pos hre_ne
    linarith
  · have hpos : 0 < wim ⬝ᵥ M *ᵥ wim := by simpa using hM.dotProduct_mulVec_pos him_ne
    linarith

private lemma isHermitian_mul_diagonal_add_diagonal_mul_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.transpose_apply, star_trivial]
  ring

private lemma map_diagonal_ofReal {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    (Matrix.diagonal r).map (algebraMap ℝ ℂ) = Matrix.diagonal (fun i ↦ (r i : ℂ)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Volterra–Lyapunov stability is inherited by any submatrix indexed along an injective map
`f : κ → ι`. -/
theorem IsVolterraLyapunovStable.submatrix_injective
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : IsVolterraLyapunovStable A)
    {f : κ → ι} (hf : Function.Injective f) :
    IsVolterraLyapunovStable (A.submatrix f f) := by
  obtain ⟨d, hd, hpos⟩ := hA
  refine ⟨d ∘ f, fun k ↦ hd (f k), ?_⟩
  rw [submatrix_mul_diagonal_add_diagonal_mul_transpose]
  exact hpos.submatrix hf

/-- Volterra–Lyapunov stability is inherited by every principal submatrix. -/
theorem IsVolterraLyapunovStable.principalSubmatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsVolterraLyapunovStable A) (J : Finset ι) :
    IsVolterraLyapunovStable (principalSubmatrix A J) :=
  hA.submatrix_injective Subtype.val_injective

/-- Every Volterra–Lyapunov stable real matrix `A` remains positive stable upon right
multiplication `A * diagonal d'` by any strictly positive diagonal matrix. -/
theorem IsVolterraLyapunovStable.isPosStable_mul_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsVolterraLyapunovStable A) {d' : ι → ℝ} (hd' : ∀ i, 0 < d' i) :
    IsPosStable (A * Matrix.diagonal d') := by
  obtain ⟨d, hd, hM⟩ := hA
  let M : Matrix ι ι ℝ := A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ
  let B : Matrix ι ι ℝ := A * Matrix.diagonal d'
  let r : ι → ℝ := fun i ↦ d' i / d i
  have hr_pos : ∀ i, 0 < r i := fun i ↦ div_pos (hd' i) (hd i)
  have hRMR : Matrix.diagonal r * M * Matrix.diagonal r =
      Matrix.diagonal r * B + Bᵀ * Matrix.diagonal r := by
    have hrd : ∀ i, r i * d i = d' i := fun i ↦ div_mul_cancel₀ (d' i) (hd i).ne'
    have hdr : ∀ i, d i * r i = d' i := fun i ↦ by rw [mul_comm, hrd i]
    ext i j
    simp only [M, B, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc
      r i * (A i j * d j + d i * A j i) * r j
          = r i * (A i j * (d j * r j)) + A j i * (r i * d i) * r j := by ring
      _ = r i * (A i j * d' j) + A j i * d' i * r j := by rw [hdr j, hrd i]
  rw [isPosStable_iff_forall_eigenvector]
  intro z v hv hBv
  let w : ι → ℂ := fun i ↦ (r i : ℂ) * v i
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    ext i
    have hwi : (r i : ℂ) * v i = 0 := congr_fun hw0 i
    have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos i).ne'
    exact (mul_eq_zero.mp hwi).resolve_left hri
  have hpos_re : 0 < (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ w).re :=
    real_posDef_complex_quadratic_re_pos hM hw
  let C := algebraMap ℝ ℂ
  have hw_eq : w = (Matrix.diagonal r).map C *ᵥ v := by
    ext i
    simp [w, C, Matrix.mulVec_diagonal]
  have hquad_eq : star w ⬝ᵥ (M.map C) *ᵥ w =
      star v ⬝ᵥ ((Matrix.diagonal r * B).map C) *ᵥ v +
        star v ⬝ᵥ ((Bᵀ * Matrix.diagonal r).map C) *ᵥ v := by
    have hR_herm : ((Matrix.diagonal r).map C)ᴴ = (Matrix.diagonal r).map C := by
      ext i j
      by_cases hij : i = j <;> simp [C, hij, Ne.symm]
    calc
      star w ⬝ᵥ (M.map C) *ᵥ w
          = star ((Matrix.diagonal r).map C *ᵥ v) ⬝ᵥ (M.map C) *ᵥ
              ((Matrix.diagonal r).map C *ᵥ v) := by rw [hw_eq]
      _ = star v ⬝ᵥ (((Matrix.diagonal r).map C)ᴴ * (M.map C) *
            ((Matrix.diagonal r).map C)) *ᵥ v := by
          simp [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            Matrix.mul_assoc]
      _ = star v ⬝ᵥ ((Matrix.diagonal r * M * Matrix.diagonal r).map C) *ᵥ v := by
          rw [hR_herm, ← Matrix.map_mul, ← Matrix.map_mul]
      _ = star v ⬝ᵥ ((Matrix.diagonal r * B + Bᵀ * Matrix.diagonal r).map C) *ᵥ v := by
          rw [hRMR]
      _ = star v ⬝ᵥ ((Matrix.diagonal r * B).map C) *ᵥ v +
            star v ⬝ᵥ ((Bᵀ * Matrix.diagonal r).map C) *ᵥ v := by
          rw [show (Matrix.diagonal r * B + Bᵀ * Matrix.diagonal r).map C =
              (Matrix.diagonal r * B).map C + (Bᵀ * Matrix.diagonal r).map C by ext i j; simp,
            Matrix.add_mulVec, dotProduct_add]
  let S : ℝ := ∑ i : ι, r i * Complex.normSq (v i)
  have hterm1 : star v ⬝ᵥ ((Matrix.diagonal r * B).map C) *ᵥ v = z * (S : ℂ) := by
    have hmul : (Matrix.diagonal r * B).map C = (Matrix.diagonal r).map C * B.map C := by
      rw [Matrix.map_mul]
    rw [hmul, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      show (Matrix.diagonal r).map C = Matrix.diagonal (fun i ↦ (r i : ℂ)) from
        map_diagonal_ofReal r]
    congr 1
    simp only [S, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have hterm2 : star v ⬝ᵥ ((Bᵀ * Matrix.diagonal r).map C) *ᵥ v = star z * (S : ℂ) := by
    have hconj : ((Bᵀ * Matrix.diagonal r).map C) = ((Matrix.diagonal r * B).map C)ᴴ := by
      ext i j
      simp [C, Matrix.conjTranspose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hstar : star (star v ⬝ᵥ ((Matrix.diagonal r * B).map C) *ᵥ v) =
        star v ⬝ᵥ ((Bᵀ * Matrix.diagonal r).map C) *ᵥ v := by
      rw [hconj, Matrix.star_dotProduct, Matrix.star_mulVec, star_star, Matrix.dotProduct_mulVec]
    rw [← hstar, hterm1, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hre_total : (star w ⬝ᵥ (M.map C) *ᵥ w).re = 2 * z.re * S := by
    rw [hquad_eq, hterm1, hterm2, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.star_def,
      Complex.conj_re]
    ring
  have hS_pos : 0 < S := by
    have hne : ∃ i : ι, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hr_pos i).le (Complex.normSq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hr_pos i₀) (Complex.normSq_pos.mpr hi₀)⟩
  rw [hre_total] at hpos_re
  nlinarith

/-- Every Volterra–Lyapunov stable real matrix `A` remains positive stable upon left
multiplication `diagonal d' * A` by any strictly positive diagonal matrix. -/
theorem IsVolterraLyapunovStable.isPosStable_diagonal_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsVolterraLyapunovStable A) {d' : ι → ℝ} (hd' : ∀ i, 0 < d' i) :
    IsPosStable (Matrix.diagonal d' * A) :=
  (isPosStable_mul_comm A (Matrix.diagonal d')).1 (hA.isPosStable_mul_diagonal hd')

/-- Every Volterra–Lyapunov stable real matrix is D-stable. -/
theorem IsVolterraLyapunovStable.isDStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsVolterraLyapunovStable A) : IsDStable A :=
  fun _ hd' ↦ hA.isPosStable_diagonal_mul hd'

/-- Every principal submatrix of a Volterra–Lyapunov stable real matrix becomes positive stable upon
right multiplication by any strictly positive diagonal matrix. -/
theorem IsVolterraLyapunovStable.principalSubmatrix_mul_diagonal_isPosStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsVolterraLyapunovStable A) (J : Finset ι) {d' : J → ℝ} (hd' : ∀ i, 0 < d' i) :
    IsPosStable (_root_.Papers.arxiv_2401_00367.principalSubmatrix A J * Matrix.diagonal d') :=
  (hA.principalSubmatrix J).isPosStable_mul_diagonal hd'

/-- Every principal submatrix of a Volterra–Lyapunov stable real matrix is D-stable. -/
theorem IsVolterraLyapunovStable.principalSubmatrix_isDStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsVolterraLyapunovStable A) (J : Finset ι) :
    IsDStable (_root_.Papers.arxiv_2401_00367.principalSubmatrix A J) :=
  (hA.principalSubmatrix J).isDStable

/-- Every injective submatrix selection of a Volterra–Lyapunov stable real matrix becomes positive
stable upon right multiplication by any strictly positive diagonal matrix. -/
theorem IsVolterraLyapunovStable.submatrix_injective_mul_diagonal_isPosStable
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : IsVolterraLyapunovStable A)
    {f : κ → ι} (hf : Function.Injective f) {d' : κ → ℝ} (hd' : ∀ i, 0 < d' i) :
    IsPosStable (A.submatrix f f * Matrix.diagonal d') :=
  (hA.submatrix_injective hf).isPosStable_mul_diagonal hd'

/-- Every injective submatrix selection of a Volterra–Lyapunov stable real matrix is D-stable. -/
theorem IsVolterraLyapunovStable.submatrix_injective_isDStable
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : IsVolterraLyapunovStable A)
    {f : κ → ι} (hf : Function.Injective f) :
    IsDStable (A.submatrix f f) :=
  (hA.submatrix_injective hf).isDStable

end VolterraLyapunovSubmatrices

/-! ### 2. Diagonally Balanced Dominance Criteria -/

section BalancedDominance

/-- A real Hermitian (symmetric) matrix that is strictly column diagonally dominant with strictly
positive diagonal entries is positive definite. -/
theorem posDef_of_isHermitian_of_isStrictlyColDiagDominant_of_diag_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hH : S.IsHermitian) (hdom : S.IsStrictlyColDiagDominant) (hdiag : ∀ i, 0 < S i i) :
    S.PosDef :=
  hH.posDef_of_isStrictlyRowDiagDominant (fun i ↦ (hdiag i).le)
    (hH.isStrictlyColDiagDominant_iff.mp hdom)

/-- If `absEntrywise (A * diagonal d) + absEntrywise (diagonal d * Aᵀ)` is strictly column
diagonally dominant, then `A * diagonal d + diagonal d * Aᵀ` is also strictly column diagonally
dominant. -/
theorem isStrictlyColDiagDominant_add_transpose_of_absEntrywise
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hdom : (absEntrywise (A * Matrix.diagonal d) +
      absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant) :
    (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ).IsStrictlyColDiagDominant := by
  let X : Matrix ι ι ℝ := A * Matrix.diagonal d
  let Y : Matrix ι ι ℝ := Matrix.diagonal d * Aᵀ
  let S : Matrix ι ι ℝ := X + Y
  let M : Matrix ι ι ℝ := absEntrywise X + absEntrywise Y
  intro j
  have hcol_le : S.offDiagColSum j ≤ M.offDiagColSum j := by
    rw [Matrix.offDiagColSum_def, Matrix.offDiagColSum_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hM_nonneg : 0 ≤ M i j := add_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      ‖S i j‖ = |X i j + Y i j| := rfl
      _ ≤ |X i j| + |Y i j| := abs_add_le _ _
      _ = ‖M i j‖ := (Real.norm_of_nonneg hM_nonneg).symm
  have hdiag_eq : ‖S j j‖ = ‖M j j‖ := by
    have hXY : Y j j = X j j := by simp [X, Y, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hM_nonneg : 0 ≤ M j j := add_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      ‖S j j‖ = |X j j + Y j j| := rfl
      _ = |2 * X j j| := by rw [hXY, two_mul]
      _ = 2 * |X j j| := by rw [abs_mul, abs_of_pos two_pos]
      _ = |X j j| + |Y j j| := by rw [hXY, two_mul]
      _ = ‖M j j‖ := (Real.norm_of_nonneg hM_nonneg).symm
  exact hcol_le.trans_lt (hdiag_eq ▸ hdom j)

/-- Every positive diagonally balanced dominant real square matrix is Volterra–Lyapunov stable. -/
theorem IsPosDiagBalancedDominant.isVolterraLyapunovStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsPosDiagBalancedDominant A) : IsVolterraLyapunovStable A := by
  obtain ⟨d, hd, hdom, hdiag⟩ := hA
  exact ⟨d, hd, posDef_of_isHermitian_of_isStrictlyColDiagDominant_of_diag_pos
    (isHermitian_mul_diagonal_add_diagonal_mul_transpose A d)
    (isStrictlyColDiagDominant_add_transpose_of_absEntrywise hdom) hdiag⟩

/-- Every simultaneous positive diagonally balanced dominant non-square matrix is simultaneous
Volterra–Lyapunov stable. -/
theorem IsSimultaneousPosDiagBalancedDominant.isSimultaneousVolterraLyapunovStable
    {m n : ℕ} {p : Fin m → ℕ} {hsum : ∑ i, p i = n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsSimultaneousPosDiagBalancedDominant p hsum A) :
    IsSimultaneousVolterraLyapunovStable p hsum A := by
  obtain ⟨d, hd, hζ⟩ := hA
  refine ⟨d, hd, fun ζ ↦ ?_⟩
  obtain ⟨hdom, hdiag⟩ := hζ ζ
  exact posDef_of_isHermitian_of_isStrictlyColDiagDominant_of_diag_pos
    (isHermitian_mul_diagonal_add_diagonal_mul_transpose (squaredMatrix p hsum A ζ) d)
    hdom hdiag

end BalancedDominance

/-! ### 3. Normal Real Matrices -/

section NormalMatrices

/-- For a normal positive-stable real square matrix `A`, `A + Aᵀ` is positive definite. -/
theorem IsPosStable.posDef_add_transpose_of_isStarNormal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hnorm : IsStarNormal A) (hpos : IsPosStable A) :
    (A + Aᵀ).PosDef := by
  let C := algebraMap ℝ ℂ
  let Ac : Matrix ι ι ℂ := A.map C
  have hstar_Ac : star Ac = Aᵀ.map C := by
    ext i j
    simp [Ac, C]
  have hnorm_Ac : IsStarNormal Ac := by
    refine ⟨?_⟩
    have hcomm : star A * A = A * star A := hnorm.star_comm_self
    have hstar_A : star A = Aᵀ := by
      ext i j
      simp
    change star Ac * Ac = Ac * star Ac
    rw [hstar_Ac, ← Matrix.map_mul, ← Matrix.map_mul, ← hstar_A, hcomm]
  obtain ⟨U, hU, d, hd⟩ :=
    Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal Ac
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hmul_U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hd_re : ∀ i : ι, 0 < (d i).re := by
    intro i
    let v : ι → ℂ := U *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ)
    have hv : v ≠ 0 := by
      intro hv0
      have hsingle : (Pi.single i (1 : ℂ) : ι → ℂ) = 0 := by
        calc
          (Pi.single i (1 : ℂ) : ι → ℂ) = (star U * U) *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ) := by
            rw [hmul_U, Matrix.one_mulVec]
          _ = star U *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      have h10 : (1 : ℂ) = 0 := by simpa using congr_fun hsingle i
      exact one_ne_zero h10
    have hAv : Ac *ᵥ v = d i • v := by
      have hAU : Ac * U = U * Matrix.diagonal d := by
        calc
          Ac * U = (U * star U) * (Ac * U) := by rw [hU_mul, Matrix.one_mul]
          _ = U * (star U * Ac * U) := by simp [Matrix.mul_assoc]
          _ = U * Matrix.diagonal d := by rw [hd]
      have hdiag_single :
          Matrix.diagonal d *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ) =
            d i • (Pi.single i (1 : ℂ) : ι → ℂ) := by
        ext j
        by_cases hj : j = i <;> simp [Matrix.mulVec_diagonal, hj]
      calc
        Ac *ᵥ v = (Ac * U) *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ) := by rw [Matrix.mulVec_mulVec]
        _ = (U * Matrix.diagonal d) *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ) := by rw [hAU]
        _ = U *ᵥ (Matrix.diagonal d *ᵥ (Pi.single i (1 : ℂ) : ι → ℂ)) := by
            rw [← Matrix.mulVec_mulVec]
        _ = U *ᵥ (d i • (Pi.single i (1 : ℂ) : ι → ℂ)) := by rw [hdiag_single]
        _ = d i • v := by rw [Matrix.mulVec_smul]
    exact (isPosStable_iff_forall_eigenvector A).mp hpos (d i) v hv hAv
  have hH : (A + Aᵀ).IsHermitian := by
    ext i j
    simp [add_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  let xc : ι → ℂ := fun i ↦ (x i : ℂ)
  let y : ι → ℂ := star U *ᵥ xc
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    have hxc0 : xc = 0 := by
      calc
        xc = (U * star U) *ᵥ xc := by rw [hU_mul, Matrix.one_mulVec]
        _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    ext i
    exact Complex.ofReal_eq_zero.mp (congr_fun hxc0 i)
  have hdiag_sum : star U * (Ac + star Ac) * U =
      Matrix.diagonal (fun i ↦ ((2 * (d i).re : ℝ) : ℂ)) := by
    have hstar_diag : star U * star Ac * U = star (Matrix.diagonal d) := by
      calc
        star U * star Ac * U = star (star U * Ac * U) := by
          simp [Matrix.mul_assoc]
        _ = star (Matrix.diagonal d) := by rw [hd]
    calc
      star U * (Ac + star Ac) * U
          = star U * Ac * U + star U * star Ac * U := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal d + star (Matrix.diagonal d) := by rw [hd, hstar_diag]
      _ = Matrix.diagonal (fun i ↦ ((2 * (d i).re : ℝ) : ℂ)) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [Complex.add_conj, two_mul]
          · simp [Matrix.star_apply, hij, Ne.symm hij]
  have hquad_c : ((x ⬝ᵥ (A + Aᵀ) *ᵥ x : ℝ) : ℂ) =
      ((∑ i : ι, 2 * (d i).re * Complex.normSq (y i) : ℝ) : ℂ) := by
    have hxc_star : star xc = xc := by
      ext i
      simp [xc]
    have hmap_sum : (A + Aᵀ).map C = Ac + star Ac := by
      rw [hstar_Ac]
      ext i j
      simp [Ac, C]
    have hleft : ((x ⬝ᵥ (A + Aᵀ) *ᵥ x : ℝ) : ℂ) = star xc ⬝ᵥ (Ac + star Ac) *ᵥ xc := by
      rw [← hmap_sum, hxc_star]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, xc, C,
        Complex.coe_algebraMap, Complex.ofReal_sum, Complex.ofReal_mul]
    have hxc_eq : U *ᵥ y = xc := by
      rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    have hU_herm : Uᴴ = star U := rfl
    calc
      ((x ⬝ᵥ (A + Aᵀ) *ᵥ x : ℝ) : ℂ)
          = star (U *ᵥ y) ⬝ᵥ (Ac + star Ac) *ᵥ (U *ᵥ y) := by rw [hleft, hxc_eq]
      _ = star y ⬝ᵥ (star U * (Ac + star Ac) * U) *ᵥ y := by
          simp [Matrix.star_mulVec, hU_herm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            Matrix.mul_assoc]
      _ = star y ⬝ᵥ Matrix.diagonal (fun i ↦ ((2 * (d i).re : ℝ) : ℂ)) *ᵥ y := by
          rw [hdiag_sum]
      _ = ((∑ i : ι, 2 * (d i).re * Complex.normSq (y i) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
            Complex.ofReal_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have hquad : x ⬝ᵥ (A + Aᵀ) *ᵥ x = ∑ i : ι, 2 * (d i).re * Complex.normSq (y i) :=
    Complex.ofReal_injective hquad_c
  have hstar_x : star x = x := by
    ext i
    simp
  rw [hstar_x, hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (by linarith [hd_re i]) (Complex.normSq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos (by linarith [hd_re i₀]) (Complex.normSq_pos.mpr hi₀)⟩

/-- Every normal positive-stable real square matrix is Volterra–Lyapunov stable (with identity
diagonal scaling). -/
theorem IsPosStable.isVolterraLyapunovStable_of_isStarNormal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hnorm : IsStarNormal A) (hpos : IsPosStable A) :
    IsVolterraLyapunovStable A := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  simpa [Matrix.diagonal_one, Matrix.mul_one, Matrix.one_mul] using
    hpos.posDef_add_transpose_of_isStarNormal hnorm

/-- For a normal real square matrix, positive stability is equivalent to Volterra–Lyapunov
stability. -/
theorem normal_isPosStable_iff_isVolterraLyapunovStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hnorm : IsStarNormal A) :
    IsPosStable A ↔ IsVolterraLyapunovStable A :=
  ⟨fun hpos ↦ hpos.isVolterraLyapunovStable_of_isStarNormal hnorm,
    fun hvl ↦ hvl.isDStable.isPosStable⟩

/-- For a normal real square matrix, positive stability is equivalent to D-stability. -/
theorem normal_isPosStable_iff_isDStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hnorm : IsStarNormal A) :
    IsPosStable A ↔ IsDStable A :=
  ⟨fun hpos ↦ (hpos.isVolterraLyapunovStable_of_isStarNormal hnorm).isDStable,
    fun hd ↦ hd.isPosStable⟩

/-- For a normal real square matrix, positive stability, D-stability, and Volterra–Lyapunov
stability are pairwise equivalent. -/
theorem normal_tfae
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hnorm : IsStarNormal A) :
    [IsPosStable A, IsDStable A, IsVolterraLyapunovStable A].TFAE := by
  tfae_have 1 → 3 := fun hpos ↦ hpos.isVolterraLyapunovStable_of_isStarNormal hnorm
  tfae_have 3 → 2 := fun hvl ↦ hvl.isDStable
  tfae_have 2 → 1 := fun hd ↦ hd.isPosStable
  tfae_finish

/-- Every family of normal positive-stable real square matrices admits a common positive diagonal
Lyapunov scaling (specifically the identity matrix). -/
theorem normal_family_isSimultaneousVolterraLyapunovStable
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {F : κ → Matrix ι ι ℝ}
    (hnorm : ∀ ζ, IsStarNormal (F ζ)) (hpos : ∀ ζ, IsPosStable (F ζ)) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
      ∀ ζ, (F ζ * Matrix.diagonal d + Matrix.diagonal d * (F ζ)ᵀ).PosDef := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun ζ ↦ ?_⟩
  simpa [Matrix.diagonal_one, Matrix.mul_one, Matrix.one_mul] using
    (hpos ζ).posDef_add_transpose_of_isStarNormal (hnorm ζ)

/-- For a family of normal real square matrices, uniform positive stability, uniform D-stability,
individual Volterra–Lyapunov stability, and simultaneous Volterra–Lyapunov stability are all
equivalent. -/
theorem normal_family_tfae
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {F : κ → Matrix ι ι ℝ}
    (hnorm : ∀ ζ, IsStarNormal (F ζ)) :
    [∀ ζ, IsPosStable (F ζ),
     ∀ ζ, IsDStable (F ζ),
     ∀ ζ, IsVolterraLyapunovStable (F ζ),
     ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
       ∀ ζ, (F ζ * Matrix.diagonal d + Matrix.diagonal d * (F ζ)ᵀ).PosDef].TFAE := by
  tfae_have 1 → 4 := normal_family_isSimultaneousVolterraLyapunovStable hnorm
  tfae_have 4 → 3 := fun ⟨d, hd, hpos⟩ ζ ↦ ⟨d, hd, hpos ζ⟩
  tfae_have 3 → 2 := fun hvl ζ ↦ (hvl ζ).isDStable
  tfae_have 2 → 1 := fun hd ζ ↦ (hd ζ).isPosStable
  tfae_finish

end NormalMatrices

end Papers.arxiv_2401_00367
