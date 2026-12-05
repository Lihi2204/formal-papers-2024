module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09609.NonlinearAlgebra
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tensor Cross-Interpolation, Skeleton Decomposition, and QTT Index Maps

This module formalizes the mathematical foundations of Tensor Cross-Interpolation (TCI) used in
the algorithmic comparisons of `arXiv:2407.09609v3` (Section I, Section IV, Appendix D.2
`\label{sec:D_comparison_1d_tci}`, and Appendix E `\label{sec:E_comparison_md}`):

1. **Matrix skeleton decomposition, `maxvol` optimality, and QR fiber invariance**:
   specialization of `Matrix.pinvCurApprox` to `Matrix.curApprox`, exact rank-$r$ recovery
   (`curApprox_eq_self_of_rank_le`, `curApprox_eq_self_of_linearIndependent`), intersection volume
   `intersectionVolume` ($\mathrm{vol}(\widehat{A}) := |\det \widehat{A}|$), row/column `maxvol`
   optimality equivalences, and QR fiber invariance (`curApprox_eq_of_fiber_mul_right`).
2. **Sequential tensor cross-interpolation (TCI) and nested-fiber interpolation**:
   three-way splicing `tciSpliceThree`, unfolding pivot matrices `tciPivotMat`, fiber slices
   `tciFiberSlice`, sequential TCI tensor train `tciTTDecomposition`, exact low-TT-rank recovery
   (`eval_tciTTDecomposition_eq_self`), and Dolgov--Savostyanov nested-fiber exact interpolation
   (`IsLeftNested`, `IsRightNested`, `eval_tciTTDecomposition_tciSpliceThree`).
3. **Bivariate QTT-to-grid linear index maps**:
   serial and interleaved binary weight matrices `qttSerialIndexMatrix`, `qttInterleavedIndexMatrix`
   (`vecMul_qttSerialIndexMatrix`, `vecMul_qttInterleavedIndexMatrix`).

## Main declarations

* `Papers.arxiv_2407_09609.curApprox_eq_self_of_rank_le`,
  `curApprox_eq_self_of_linearIndependent`, `intersectionVolume`,
  `forall_intersectionVolume_update_row_le_iff`, `forall_intersectionVolume_update_col_le_iff`,
  `curApprox_eq_of_fiber_mul_right`.
* `Papers.arxiv_2407_09609.tciSpliceThree`, `tciPivotMat`, `tciFiberSlice`, `tciTTDecomposition`,
  `eval_tciTTDecomposition_eq_self`, `IsLeftNested`, `IsRightNested`,
  `eval_tciTTDecomposition_tciSpliceThree`.
* `Papers.arxiv_2407_09609.qttSerialIndexMatrix`, `vecMul_qttSerialIndexMatrix`,
  `qttInterleavedIndexMatrix`, `vecMul_qttInterleavedIndexMatrix`.

## Source correspondence

Supports the TCI methodology and comparisons in `main.tex`
(`arXiv:2407.09609v3`, Sections `\label{sec:1_introduction}`, and Section
`\label{sec:2_qtt_framework_functions}` `\label{eq:f_sequential}`):
* Matrix CUR / `maxvol` / QR invariance: `pinvCurApprox_eq_curApprox_of_det_ne_zero`,
  `curApprox_eq_self_of_rank_le`, `curApprox_eq_self_of_linearIndependent`, `intersectionVolume`,
  `forall_intersectionVolume_update_row_le_iff`, `forall_intersectionVolume_update_col_le_iff`,
  `isUnit_det_submatrix_of_fiber_mul_right`, `curApprox_eq_of_fiber_mul_right`.
* Sequential TCI and Dolgov--Savostyanov nested-fiber interpolation: `tciSpliceThree`,
  `tciExtendLeft`, `tciExtendRight`, `prefixUnfolding_tciExtendLeft_apply`, `tciPivotMat`,
  `tciFiberSlice`, `tciTTDecomposition`, `eval_tciTTDecomposition_eq_self`,
  `eval_tciTTDecomposition_eq_self_of_admitsTTWithRanks`, `IsLeftNested`, `IsRightNested`,
  `eval_tciTTDecomposition_tciSpliceThree`, `eval_tciTTDecomposition_spliceIdx`,
  `exists_tci_nested_exact_and_nonexact_fin_three`.
* Bivariate QTT linear index maps: `qttSerialIndexMatrix`, `vecMul_qttSerialIndexMatrix`,
  `qttGridPoint_serial_eq_vecMul_qttSerialIndexMatrix`, `qttInterleavedIndexMatrix`,
  `vecMul_qttInterleavedIndexMatrix`,
  `qttGridPoint_interleaved_eq_vecMul_qttInterleavedIndexMatrix`.
-/

public section

namespace Papers.arxiv_2407_09609

open TensorTrain
open scoped Matrix

/-! ### 1. Matrix skeleton decomposition, `maxvol` optimality, and QR fiber invariance -/

section SkeletonDecomposition

/-- Over a star-ordered field, when `A.submatrix I J` is nonsingular, the Moore--Penrose CUR
approximation `Matrix.pinvCurApprox` specializes to the square skeleton `Matrix.curApprox`. -/
theorem pinvCurApprox_eq_curApprox_of_det_ne_zero {R m n r : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype r] [DecidableEq r]
    (A : Matrix m n R) (I : r → m) (J : r → n) (hdet : (A.submatrix I J).det ≠ 0) :
    A.pinvCurApprox I J = A.curApprox I J := by
  have hunit : IsUnit (A.submatrix I J) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  rw [Matrix.pinvCurApprox_def, Matrix.curApprox_def, Matrix.curCore_def,
    Matrix.IsUnit.pinv_eq_inv hunit]

/-- **Exact rank-$r$ skeleton recovery.** Over any field `K`, if $\mathrm{rank}(A) \le |r|$ and
`(A.submatrix I J).det ≠ 0`, then $A(\mathbb{I}, \mathcal{J}) [A(\mathcal{I}, \mathcal{J})]^{-1}
A(\mathcal{I}, \mathbb{J}) = A$. -/
theorem curApprox_eq_self_of_rank_le {K m n r : Type*} [Field K] [Fintype n] [Fintype r]
    [DecidableEq r] (A : Matrix m n K) (I : r → m) (J : r → n)
    (hrank : A.rank ≤ Fintype.card r) (hdet : (A.submatrix I J).det ≠ 0) :
    A.curApprox I J = A := by
  obtain ⟨L₀, R₀, hA⟩ := A.exists_eq_mul_of_rank_le hrank
  let e : r ≃ Fin (Fintype.card r) := Fintype.equivFin r
  have hUV : A = L₀.submatrix id e * R₀.submatrix e id := by
    rw [hA]; ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact (e.sum_comp (fun k ↦ L₀ i k * R₀ k j)).symm
  exact Matrix.curApprox_eq_of_factor hUV I J hdet.isUnit

/-- **Exact skeleton recovery from $r$ linearly independent rows and columns.** If `A` over a
field `K` has rank $|r|$ and the $r$ selected rows and $r$ selected columns of `A` are both
$K$-linearly independent, then `A.submatrix I J` is nonsingular and `A.curApprox I J = A`. -/
theorem curApprox_eq_self_of_linearIndependent {K m n r : Type*} [Field K] [Fintype n] [Fintype r]
    [DecidableEq r] (A : Matrix m n K) (I : r → m) (J : r → n) (hrank : A.rank = Fintype.card r)
    (hrows : LinearIndependent K (fun p : r ↦ A.row (I p)))
    (hcols : LinearIndependent K (fun q : r ↦ A.col (J q))) :
    (A.submatrix I J).det ≠ 0 ∧ A.curApprox I J = A := by
  obtain ⟨L₀, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  let e : r ≃ Fin A.rank := (Fintype.equivFin r).trans (finCongr hrank.symm)
  let U : Matrix m r K := L₀.submatrix id e
  let V : Matrix r n K := R₀.submatrix e id
  have hUV : A = U * V := by
    rw [hA]; ext i j; simp only [U, V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact (e.sum_comp (fun k ↦ L₀ i k * R₀ k j)).symm
  have hUI : IsUnit (U.submatrix I id) := Matrix.vecMul_injective_iff_isUnit.mp fun v₁ v₂ hv ↦ by
    apply Matrix.vecMul_injective_iff.mpr hrows
    have hfac : A.submatrix I id = U.submatrix I id * V := by ext p j; simp [hUV, Matrix.mul_apply]
    change Matrix.vecMul v₁ (A.submatrix I id) = Matrix.vecMul v₂ (A.submatrix I id)
    simpa [hfac, ← Matrix.vecMul_vecMul] using congr_arg (Matrix.vecMul · V) hv
  have hVJ : IsUnit (V.submatrix id J)ᵀ := Matrix.vecMul_injective_iff_isUnit.mp fun w₁ w₂ hw ↦ by
    apply Matrix.vecMul_injective_iff.mpr hcols
    have hfac : (A.submatrix id J)ᵀ = (V.submatrix id J)ᵀ * Uᵀ := by
      ext q i; simp [hUV, Matrix.mul_apply, mul_comm]
    change Matrix.vecMul w₁ (A.submatrix id J)ᵀ = Matrix.vecMul w₂ (A.submatrix id J)ᵀ
    simpa [hfac, ← Matrix.vecMul_vecMul] using congr_arg (Matrix.vecMul · Uᵀ) hw
  have hIJ : A.submatrix I J = U.submatrix I id * V.submatrix id J := by
    ext p q; simp [hUV, Matrix.mul_apply]
  have hdet : (A.submatrix I J).det ≠ 0 := by
    rw [hIJ, Matrix.det_mul, ← Matrix.det_transpose (V.submatrix id J)]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hUI).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp hVJ).ne_zero
  exact ⟨hdet, Matrix.curApprox_eq_of_factor hUV I J hdet.isUnit⟩

/-- Volume $\mathrm{vol}(\widehat{A}) := |\det A(\mathcal{I}, \mathcal{J})|$ of the $r \times r$
intersection submatrix selected by row indices `I` and column indices `J`. -/
def intersectionVolume {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (I : r → m) (J : r → n) : ℝ := |(A.submatrix I J).det|

theorem intersectionVolume_def {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (I : r → m) (J : r → n) :
    intersectionVolume A I J = |(A.submatrix I J).det| := by rfl

/-- The intersection volume $\mathrm{vol}(\widehat{A})$ is always non-negative. -/
theorem intersectionVolume_nonneg {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (I : r → m) (J : r → n) : 0 ≤ intersectionVolume A I J := abs_nonneg _

@[simp, grind =] theorem intersectionVolume_transpose {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (I : r → m) (J : r → n) :
    intersectionVolume Aᵀ J I = intersectionVolume A I J := by
  rw [intersectionVolume_def, intersectionVolume_def]
  change |(A.submatrix I J)ᵀ.det| = |(A.submatrix I J).det|; rw [Matrix.det_transpose]

/-- Single-row `maxvol` optimality: for nonsingular `A.submatrix I J`, no single-row pivot swap
strictly increases `intersectionVolume` iff `|maxvolCoeff (A.submatrix id J) I i' p| ≤ 1`. -/
theorem forall_intersectionVolume_update_row_le_iff {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (I : r → m) (J : r → n) (hdet : (A.submatrix I J).det ≠ 0) :
    (∀ i' p, intersectionVolume A (Function.update I p i') J ≤ intersectionVolume A I J) ↔
      ∀ i' p, |Matrix.maxvolCoeff (A.submatrix id J) I i' p| ≤ 1 :=
  Matrix.forall_abs_det_submatrix_update_le_iff (A.submatrix id J) I hdet

/-- Single-column `maxvol` optimality: for nonsingular `A.submatrix I J`, no single-column swap
strictly increases `intersectionVolume` iff `|maxvolCoeff (A.submatrix I id)ᵀ J j' q| ≤ 1`. -/
theorem forall_intersectionVolume_update_col_le_iff {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (I : r → m) (J : r → n) (hdet : (A.submatrix I J).det ≠ 0) :
    (∀ j' q, intersectionVolume A I (Function.update J q j') ≤ intersectionVolume A I J) ↔
      ∀ j' q, |Matrix.maxvolCoeff (A.submatrix I id)ᵀ J j' q| ≤ 1 := by
  have hdetT : (Aᵀ.submatrix J I).det ≠ 0 := by
    change (A.submatrix I J)ᵀ.det ≠ 0; rwa [Matrix.det_transpose]
  change _ ↔ ∀ j' q, |Matrix.maxvolCoeff (Aᵀ.submatrix id I) J j' q| ≤ 1
  simpa only [intersectionVolume_transpose] using
    forall_intersectionVolume_update_row_le_iff Aᵀ J I hdetT

/-- Unit-determinant preservation on `Q.submatrix I id` under `A.submatrix id J = Q * R_mat`. -/
theorem isUnit_det_submatrix_of_fiber_mul_right {R m n r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {A : Matrix m n R} {I : r → m} {J : r → n} {Q : Matrix m r R}
    {R_mat : Matrix r r R} (hQR : A.submatrix id J = Q * R_mat)
    (hA : IsUnit (A.submatrix I J).det) : IsUnit (Q.submatrix I id).det := by
  have hsub : A.submatrix I J = Q.submatrix I id * R_mat := by
    ext p q; simpa [Matrix.mul_apply] using congr_fun (congr_fun hQR (I p)) q
  exact isUnit_of_mul_isUnit_left (by rwa [← Matrix.det_mul, ← hsub])

/-- **QR / invertible right-factor invariance of skeleton decomposition.** Over any commutative
ring `R`, if `A.submatrix id J = Q * R_mat` where `A.submatrix I J` and `R_mat` have unit
determinants, then `Q * (Q.submatrix I id)⁻¹ * A.submatrix I id = A.curApprox I J`. -/
theorem curApprox_eq_of_fiber_mul_right {R m n r : Type*} [CommRing R] [Fintype r] [DecidableEq r]
    {A : Matrix m n R} {I : r → m} {J : r → n} {Q : Matrix m r R} {R_mat : Matrix r r R}
    (hQR : A.submatrix id J = Q * R_mat) (hA : IsUnit (A.submatrix I J).det)
    (hR : IsUnit R_mat.det) : Q * (Q.submatrix I id)⁻¹ * A.submatrix I id = A.curApprox I J := by
  have hQ : IsUnit (Q.submatrix I id).det := isUnit_det_submatrix_of_fiber_mul_right hQR hA
  have hcoeff : Q * (Q.submatrix I id)⁻¹ = A.submatrix id J * (A.submatrix I J)⁻¹ := by
    change Matrix.maxvolCoeff Q I = Matrix.maxvolCoeff (A.submatrix id J) I
    rw [hQR, Matrix.maxvolCoeff_mul_right Q I hQ hR]
  rw [hcoeff, Matrix.curApprox_def, Matrix.curCore_def]

end SkeletonDecomposition

/-! ### 2. Tensor unfoldings, sequential TCI tensor train, and nested-fiber interpolation -/

section TensorCrossInterpolation

section Splicing
variable {d : ℕ} {n : Fin d → ℕ}

/-- Three-way multi-index splicing combining `u` on `< p`, `s` at `p`, and `v` on `> p`. -/
def tciSpliceThree (p : Fin d) (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) (q : Fin d) : Fin (n q) :=
  if hlt : q.1 < p.1 then u ⟨q, hlt⟩ else if heq : q = p then heq ▸ s
  else v ⟨q, by have : q.1 ≠ p.1 := fun h ↦ heq (Fin.ext h); omega⟩

theorem tciSpliceThree_def (p : Fin d) (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1))
    (s : Fin (n p)) (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) (q : Fin d) :
    tciSpliceThree p u s v q = if hlt : q.1 < p.1 then u ⟨q, hlt⟩ else if heq : q = p then heq ▸ s
      else v ⟨q, by have : q.1 ≠ p.1 := fun h ↦ heq (Fin.ext h); omega⟩ := by rfl

@[simp, grind =] theorem tciSpliceThree_of_lt {p : Fin d}
    (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) {q : Fin d} (hq : q.1 < p.1) :
    tciSpliceThree p u s v q = u ⟨q, hq⟩ := by simp [tciSpliceThree, hq]

@[simp, grind =] theorem tciSpliceThree_self (p : Fin d)
    (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    tciSpliceThree p u s v p = s := by simp [tciSpliceThree]

@[simp, grind =] theorem tciSpliceThree_of_gt {p : Fin d}
    (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) {q : Fin d} (hq : p.1 + 1 ≤ q.1) :
    tciSpliceThree p u s v q = v ⟨q, hq⟩ := by
  have hnotlt : ¬ (q.1 < p.1) := by omega
  have hne : q ≠ p := fun h ↦ by subst h; omega
  simp [tciSpliceThree, hnotlt, hne]

/-- Appends mode value `s : Fin (n p)` to `u` on `< p` to form $(s_{<p}, s_p)$ on `< p + 1`. -/
def tciExtendLeft {p : Fin d} (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p)) :
    (q : {q : Fin d // q.1 < p.1 + 1}) → Fin (n q.1)
  | ⟨q, hq⟩ => if hlt : q.1 < p.1 then u ⟨q, hlt⟩
               else Fin.cast (congr_arg n (Fin.ext (show p.1 = q.1 by omega))) s

theorem tciExtendLeft_def {p : Fin d} (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1))
    (s : Fin (n p)) (q : Fin d) (hq : q.1 < p.1 + 1) :
    tciExtendLeft u s ⟨q, hq⟩ = if hlt : q.1 < p.1 then u ⟨q, hlt⟩
      else Fin.cast (congr_arg n (Fin.ext (show p.1 = q.1 by omega))) s := by rfl

/-- Prepends mode value `s : Fin (n p)` to `v` on `≥ p + 1` to form $(s_p, s_{>p})$ on `≥ p`. -/
def tciExtendRight {p : Fin d} (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    (q : {q : Fin d // p.1 ≤ q.1}) → Fin (n q.1)
  | ⟨q, hq⟩ => if heq : q = p then Fin.cast (congr_arg n heq.symm) s
               else v ⟨q, by have : q.1 ≠ p.1 := fun h ↦ heq (Fin.ext h); omega⟩

theorem tciExtendRight_def {p : Fin d} (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) (q : Fin d) (hq : p.1 ≤ q.1) :
    tciExtendRight s v ⟨q, hq⟩ = if heq : q = p then Fin.cast (congr_arg n heq.symm) s
      else v ⟨q, by have : q.1 ≠ p.1 := fun h ↦ heq (Fin.ext h); omega⟩ := by rfl

@[simp, grind =] theorem spliceIdx_tciExtendLeft (p : Fin d)
    (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    spliceIdx (p.1 + 1) (tciExtendLeft u s) v = tciSpliceThree p u s v := by
  ext q; by_cases hlt : q.1 < p.1
  · simp [Nat.lt_succ_of_lt hlt, tciExtendLeft, hlt]
  · by_cases heq : q = p
    · subst heq; simp [Nat.lt_succ_self q.1, tciExtendLeft]
    · have hgt : p.1 + 1 ≤ q.1 := by have : q.1 ≠ p.1 := fun h ↦ heq (Fin.ext h); omega
      rw [spliceIdx_of_ge _ _ hgt, tciSpliceThree_of_gt _ _ _ hgt]

@[simp, grind =] theorem spliceIdx_tciExtendRight (p : Fin d)
    (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    spliceIdx p.1 u (tciExtendRight s v) = tciSpliceThree p u s v := by
  ext q; by_cases hlt : q.1 < p.1
  · simp [hlt]
  · rw [spliceIdx_of_ge _ _ (Nat.le_of_not_lt hlt)]; by_cases heq : q = p
    · subst heq; simp [tciExtendRight]
    · have hgt : p.1 + 1 ≤ q.1 := by have : q.1 ≠ p.1 := fun h ↦ heq (Fin.ext h); omega
      rw [tciSpliceThree_of_gt _ _ _ hgt]; simp [tciExtendRight, heq]

/-- Unfolding identity $A(s_{<k} s_k, s_{>k}) = A(s_1, \ldots, s_n)$ relating the $(p+1)$-th prefix
matricization `prefixUnfolding X (p.1 + 1)` to `tciSpliceThree`. -/
theorem prefixUnfolding_tciExtendLeft_apply {R : Type*} (X : ((q : Fin d) → Fin (n q)) → R)
    (p : Fin d) (u : (q : {q : Fin d // q.1 < p.1}) → Fin (n q.1)) (s : Fin (n p))
    (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin (n q.1)) :
    prefixUnfolding X (p.1 + 1) (tciExtendLeft u s) v = X (tciSpliceThree p u s v) := by
  rw [prefixUnfolding_apply, spliceIdx_tciExtendLeft]

end Splicing

section TCIConstruction
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
  (X : ((q : Fin d) → Fin (n q)) → R)
  (I : (k : Fin (d + 1)) → Fin (r k) → ((q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)))
  (J : (k : Fin (d + 1)) → Fin (r k) → ((q : {q : Fin d // k.1 ≤ q.1}) → Fin (n q.1)))

/-- The $r_k \times r_k$ TCI intersection (pivot) matrix $A(\mathcal{I}_{<k+1}, \mathcal{J}_{>k})$
at virtual bond `k : Fin (d + 1)`. -/
def tciPivotMat (k : Fin (d + 1)) : Matrix (Fin (r k)) (Fin (r k)) R :=
  (prefixUnfolding X k.1).submatrix (I k) (J k)

theorem tciPivotMat_def (k : Fin (d + 1)) :
    tciPivotMat X I J k = (prefixUnfolding X k.1).submatrix (I k) (J k) := by rfl

@[simp, grind =] theorem tciPivotMat_apply (k : Fin (d + 1)) (α β : Fin (r k)) :
    tciPivotMat X I J k α β = X (spliceIdx k.1 (I k α) (J k β)) := by rfl

/-- Lateral slice $A(\mathcal{I}_{<p}, s_p, \mathcal{J}_{>p})$ of the $p$-th TCI fiber at `s`. -/
def tciFiberSlice (p : Fin d) (s : Fin (n p)) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) R :=
  Matrix.of fun α β ↦ X (tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
    (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β))

theorem tciFiberSlice_def (p : Fin d) (s : Fin (n p)) :
    tciFiberSlice X I J p s = Matrix.of fun α β ↦
      X (tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
        (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)) := by rfl

@[simp, grind =] theorem tciFiberSlice_apply (p : Fin d) (s : Fin (n p))
    (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    tciFiberSlice X I J p s α β = X (tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
      (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)) := by rfl

/-- **Sequential tensor cross-interpolation (TCI) tensor train.** Interior cores `p.1 + 1 < d`
contract `tciFiberSlice X I J p s` with `(tciPivotMat X I J ⟨p.1 + 1, _⟩)⁻¹`; the final core
`p.1 + 1 = d` equals `tciFiberSlice X I J p s` without right inversion. -/
noncomputable def tciTTDecomposition [CommRing R] : TTDecomposition d n r R where
  cores p α s β :=
    (if p.1 + 1 < d then
      tciFiberSlice X I J p s * (tciPivotMat X I J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)⁻¹
    else tciFiberSlice X I J p s) α β

@[simp, grind =] theorem cores_tciTTDecomposition [CommRing R] (p : Fin d)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (tciTTDecomposition X I J).cores p α s β =
      if p.1 + 1 < d then
        (tciFiberSlice X I J p s * (tciPivotMat X I J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)⁻¹) α β
      else tciFiberSlice X I J p s α β := by
  dsimp [tciTTDecomposition]; split_ifs <;> rfl

theorem slice_tciTTDecomposition [CommRing R] (p : Fin d) (s : Fin (n p)) :
    (tciTTDecomposition X I J).slice p s =
      if p.1 + 1 < d then
        tciFiberSlice X I J p s * (tciPivotMat X I J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)⁻¹
      else tciFiberSlice X I J p s := by
  ext α β; rw [TTDecomposition.slice_apply, cores_tciTTDecomposition]; split_ifs <;> rfl

/-- **Exact low-TT-rank recovery for TCI.** Over any commutative ring `R`, if `T` has unit boundary
ranks `r 0 = 1` and `r (Fin.last d) = 1` and every interior pivot matrix `tciPivotMat T.eval I J k`
(`0 < k < d`) has unit determinant, then `(tciTTDecomposition T.eval I J).eval = T.eval`. -/
theorem eval_tciTTDecomposition_eq_self [CommRing R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R)
    (I : (k : Fin (d + 1)) → Fin (r k) → ((q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)))
    (J : (k : Fin (d + 1)) → Fin (r k) → ((q : {q : Fin d // k.1 ≤ q.1}) → Fin (n q.1)))
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hpiv : ∀ k : Fin (d + 1), 0 < k.1 → k.1 < d → IsUnit (tciPivotMat T.eval I J k).det) :
    (tciTTDecomposition T.eval I J).eval = T.eval := by
  classical
  ext i; by_cases hd : 0 < d
  · let z0 : Fin (r ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (r 0)⟩
    let zd : Fin (r ⟨d, Nat.lt_succ_self d⟩) := ⟨0, NeZero.pos (r (Fin.last d))⟩
    let L (k : Fin (d + 1)) : Matrix (Fin (r k)) (Fin (r k)) R := Matrix.of fun α γ ↦
      T.prefixMat k.1 (Nat.le_of_lt_succ k.2) (spliceIdx k.1 (I k α) (fun q ↦ i q.1)) z0 γ
    let M (k : Fin (d + 1)) : Matrix (Fin (r k)) (Fin (r k)) R := Matrix.of fun γ β ↦
      T.suffixMat k.1 (Nat.le_of_lt_succ k.2) (spliceIdx k.1 (fun q ↦ i q.1) (J k β)) γ zd
    have hLM : ∀ k : Fin (d + 1), tciPivotMat T.eval I J k = L k * M k := fun k ↦ by
      ext α β; rw [tciPivotMat_apply, T.eval_eq_prefixMat_mul_suffixMat k.1 (Nat.le_of_lt_succ k.2),
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ congr_arg₂ (· * ·)
        (congr_fun (congr_fun (T.prefixMat_eq_of_eq_lt k.1 _ fun q hq ↦ by simp [hq]) z0) γ)
        (congr_fun (congr_fun (T.suffixMat_eq_of_eq_ge k.1 _ fun q hq ↦ by simp [hq]) γ) zd)
    have hFib : ∀ (p : Fin d) (s : Fin (n p)), tciFiberSlice T.eval I J p s =
        L ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ * T.slice p s * M ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :=
      fun p s ↦ by
        ext α β
        let j := tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
          (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)
        rw [tciFiberSlice_apply, T.eval_def, ← T.prefixMat_mul_slice_mul_suffixMat p j,
          show j p = s from tciSpliceThree_self p _ _ _,
          T.prefixMat_eq_of_eq_lt p.1 p.2.le (j := spliceIdx p.1
            (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) (fun q ↦ i q.1)) (fun q hq ↦ by simp [j, hq]),
          T.suffixMat_eq_of_eq_ge (p.1 + 1) p.2 (j := spliceIdx (p.1 + 1) (fun q ↦ i q.1)
            (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)) (fun q hq ↦ by simp [j, hq])]
        simp only [L, M, Matrix.mul_apply, Matrix.of_apply, z0, zd]
    have hL0 : L ⟨0, Nat.zero_lt_succ d⟩ = 1 := by
      have hr0' : r ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr0
      ext α γ; dsimp only [L, Matrix.of_apply]
      obtain rfl : α = z0 := Fin.ext (by have := α.2; change α.1 = 0; omega)
      obtain rfl : γ = z0 := Fin.ext (by have := γ.2; change γ.1 = 0; omega)
      rw [TTDecomposition.prefixMat_zero, Matrix.one_apply_eq]
    have hMd : M ⟨d, Nat.lt_succ_self d⟩ = 1 := by
      have hrd' : r ⟨d, Nat.lt_succ_self d⟩ = 1 := hrd
      ext γ β; dsimp only [M, Matrix.of_apply]
      obtain rfl : γ = zd := Fin.ext (by have := γ.2; change γ.1 = 0; omega)
      obtain rfl : β = zd := Fin.ext (by have := β.2; change β.1 = 0; omega)
      rw [TTDecomposition.suffixMat_last, Matrix.one_apply_eq]
    have hL_unit : ∀ k : Fin (d + 1), k.1 < d → IsUnit (L k).det := fun k hk ↦ by
      by_cases hk0 : k.1 = 0
      · rw [show k = ⟨0, Nat.zero_lt_succ d⟩ from Fin.ext hk0, hL0, Matrix.det_one]
        exact isUnit_one
      · exact isUnit_of_mul_isUnit_left
          (by rw [← Matrix.det_mul, ← hLM k]; exact hpiv k (Nat.pos_of_ne_zero hk0) hk)
    have hpref : ∀ (m : ℕ) (hm : m ≤ d),
        (tciTTDecomposition T.eval I J).prefixMat m hm i =
          if m < d then T.prefixMat m hm i * (L ⟨m, Nat.lt_succ_of_le hm⟩)⁻¹
          else T.prefixMat m hm i := by
      intro m hm; induction m with
      | zero =>
        simp only [hd, ↓reduceIte, TTDecomposition.prefixMat_zero, Matrix.one_mul, hL0]
        exact (Matrix.inv_eq_right_inv (Matrix.mul_one 1)).symm
      | succ m ih =>
        have hmlt : m < d := hm
        have hLu : IsUnit (L ⟨m, Nat.lt_succ_of_le hmlt.le⟩).det := hL_unit _ hmlt
        rw [TTDecomposition.prefixMat_succ, ih hmlt.le, slice_tciTTDecomposition]
        simp only [hmlt, ↓reduceIte]
        change (T.prefixMat m hmlt.le i * (L ⟨m, Nat.lt_succ_of_le hmlt.le⟩)⁻¹) *
          (if m + 1 < d then tciFiberSlice T.eval I J ⟨m, hm⟩ (i ⟨m, hm⟩) *
            (tciPivotMat T.eval I J ⟨m + 1, Nat.succ_lt_succ hm⟩)⁻¹
           else tciFiberSlice T.eval I J ⟨m, hm⟩ (i ⟨m, hm⟩)) = _
        by_cases hm1 : m + 1 < d
        · have hMu : IsUnit (M ⟨m + 1, Nat.succ_lt_succ hm⟩).det := isUnit_of_mul_isUnit_right
            (by rw [← Matrix.det_mul, ← hLM]; exact hpiv _ (Nat.succ_pos m) hm1)
          have hPinv : (tciPivotMat T.eval I J ⟨m + 1, Nat.succ_lt_succ hm⟩)⁻¹ =
              (M ⟨m + 1, Nat.succ_lt_succ hm⟩)⁻¹ * (L ⟨m + 1, Nat.succ_lt_succ hm⟩)⁻¹ := by
            rw [hLM]; exact Matrix.inv_eq_right_inv (by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M _) (M _)⁻¹, Matrix.mul_nonsing_inv _ hMu,
                Matrix.one_mul, Matrix.mul_nonsing_inv _ (hL_unit _ hm1)])
          simp only [hm1, ↓reduceIte, hPinv]; rw [hFib ⟨m, hm⟩ (i ⟨m, hm⟩)]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (M _) (M _)⁻¹, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mul,
            ← Matrix.mul_assoc (L ⟨m, _⟩)⁻¹ (L ⟨m, _⟩), Matrix.nonsing_inv_mul _ hLu,
            Matrix.one_mul, ← Matrix.mul_assoc, TTDecomposition.prefixMat_succ]
        · have hmd : d = m + 1 := by omega
          subst hmd; simp only [hm1, ↓reduceIte]
          rw [hFib ⟨m, hm⟩ (i ⟨m, hm⟩), hMd, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (L ⟨m, _⟩)⁻¹ (L ⟨m, _⟩), Matrix.nonsing_inv_mul _ hLu,
            Matrix.one_mul, TTDecomposition.prefixMat_succ]
    have hd_eq := hpref d le_rfl; simp only [lt_irrefl, ↓reduceIte] at hd_eq
    rw [TTDecomposition.eval_def, TTDecomposition.eval_def, hd_eq]
  · have hd0 : d = 0 := by omega
    subst hd0; simp [TTDecomposition.eval_def]

/-- Exact TCI recovery stated directly in terms of `AdmitsTTWithRanks r X`. -/
theorem eval_tciTTDecomposition_eq_self_of_admitsTTWithRanks [CommRing R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {X : ((q : Fin d) → Fin (n q)) → R}
    (hX : AdmitsTTWithRanks r X)
    (I : (k : Fin (d + 1)) → Fin (r k) → ((q : {q : Fin d // q.1 < k.1}) → Fin (n q.1)))
    (J : (k : Fin (d + 1)) → Fin (r k) → ((q : {q : Fin d // k.1 ≤ q.1}) → Fin (n q.1)))
    (hpiv : ∀ k : Fin (d + 1), 0 < k.1 → k.1 < d → IsUnit (tciPivotMat X I J k).det) :
    (tciTTDecomposition X I J).eval = X := by
  obtain ⟨hr0, hrd, T, hT⟩ := (admitsTTWithRanks_def r X).mp hX
  have hTe : T.eval = X := funext fun i ↦ (TTDecomposition.eval_def T i).trans (hT i)
  rw [← hTe] at hpiv ⊢; exact eval_tciTTDecomposition_eq_self T I J hr0 hrd hpiv

/-- Left-nestedness $\mathcal{I}_{<p+2} \subseteq \mathcal{I}_{<p+1} \times \mathbb{I}_p$: for every
`p` with `p + 1 < d`, each pivot in `I ⟨p + 1, _⟩` extends some pivot in `I ⟨p, _⟩` at site `p`. -/
def IsLeftNested : Prop :=
  ∀ (p : Fin d), p.1 + 1 < d → ∀ α : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩),
    ∃ (α₀ : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (s₀ : Fin (n p)),
      I ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ α = tciExtendLeft (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α₀) s₀

@[simp, grind =] theorem isLeftNested_iff :
    IsLeftNested I ↔ ∀ (p : Fin d), p.1 + 1 < d → ∀ α : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩),
      ∃ (α₀ : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (s₀ : Fin (n p)),
        I ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ α =
          tciExtendLeft (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α₀) s₀ := by rfl

/-- Right-nestedness $\mathcal{J}_{>p} \subseteq \mathbb{I}_p \times \mathcal{J}_{>p+1}$: for every
`p` with `0 < p`, each pivot in `J ⟨p, _⟩` prepends a mode value at `p` to one in `J ⟨p + 1, _⟩`. -/
def IsRightNested : Prop :=
  ∀ (p : Fin d), 0 < p.1 → ∀ β : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩),
    ∃ (s₀ : Fin (n p)) (β₀ : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)),
      J ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ β = tciExtendRight s₀ (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β₀)

@[simp, grind =] theorem isRightNested_iff :
    IsRightNested J ↔ ∀ (p : Fin d), 0 < p.1 → ∀ β : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩),
      ∃ (s₀ : Fin (n p)) (β₀ : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)),
        J ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ β =
          tciExtendRight s₀ (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β₀) := by rfl

private lemma sum_cores_tciTTDecomposition_mul [CommRing R] (hrd : r (Fin.last d) = 1)
    (hpiv : ∀ k : Fin (d + 1), 0 < k.1 → k.1 < d → IsUnit (tciPivotMat X I J k).det)
    (p : Fin d) (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (s : Fin (n p))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    (∑ δ : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩),
      (tciTTDecomposition X I J).cores p α s δ *
        (if p.1 + 1 < d then tciPivotMat X I J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ δ β else 1)) =
      tciFiberSlice X I J p s α β := by
  have hrd' : r ⟨d, Nat.lt_succ_self d⟩ = 1 := hrd
  simp_rw [cores_tciTTDecomposition]; by_cases hp1 : p.1 + 1 < d
  · simp only [hp1, ↓reduceIte]
    have hmul := congr_fun (congr_fun
      (show (tciFiberSlice X I J p s * (tciPivotMat X I J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)⁻¹) *
          tciPivotMat X I J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ = tciFiberSlice X I J p s by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hpiv _ (Nat.succ_pos p.1) hp1),
          Matrix.mul_one]) α) β
    rwa [Matrix.mul_apply] at hmul
  · simp only [hp1, ↓reduceIte, mul_one]
    have hpd : p.1 + 1 = d := by omega
    refine Finset.sum_eq_single β (fun δ _ hne ↦ False.elim (hne (Fin.ext ?_)))
      (fun h ↦ absurd (Finset.mem_univ β) h)
    have h1 : δ.1 < r ⟨d, Nat.lt_succ_self d⟩ := by convert δ.2 using 2; ext; exact hpd.symm
    have h2 : β.1 < r ⟨d, Nat.lt_succ_self d⟩ := by convert β.2 using 2; ext; exact hpd.symm
    omega

/-- **Dolgov--Savostyanov nested-fiber exact interpolation.** For *any* tensor `X` over a
commutative ring `R`, if `r 0 = 1`, `r (Fin.last d) = 1`, `IsLeftNested I`, `IsRightNested J`, and
every interior pivot matrix `tciPivotMat X I J k` (`0 < k < d`) has unit determinant, then
`(tciTTDecomposition X I J).eval` agrees with `X` at every entry of every sampled fiber
$A(\mathcal{I}_{<p}, s_p, \mathcal{J}_{>p})$. -/
theorem eval_tciTTDecomposition_tciSpliceThree [CommRing R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hL : IsLeftNested I) (hR : IsRightNested J)
    (hpiv : ∀ k : Fin (d + 1), 0 < k.1 → k.1 < d → IsUnit (tciPivotMat X I J k).det)
    (p : Fin d) (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (s : Fin (n p))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    (tciTTDecomposition X I J).eval
      (tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
        (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)) =
      X (tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
        (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)) := by
  classical
  let z0 : Fin (r ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (r 0)⟩
  let zd : Fin (r ⟨d, Nat.lt_succ_self d⟩) := ⟨0, NeZero.pos (r (Fin.last d))⟩
  have hr0' : r ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr0
  have hrd' : r ⟨d, Nat.lt_succ_self d⟩ = 1 := hrd
  have hleft (k : ℕ) (hk : k < d) (α_k : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩))
      (i : (q : Fin d) → Fin (n q))
      (hi : ∀ (q : Fin d) (hq : q.1 < k), i q = I ⟨k, Nat.lt_succ_of_le hk.le⟩ α_k ⟨q, hq⟩)
      (γ : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) :
      (tciTTDecomposition X I J).prefixMat k hk.le i z0 γ = if γ = α_k then 1 else 0 := by
    induction k with
    | zero =>
      obtain rfl : α_k = z0 := Fin.ext (by have h := α_k.2; change α_k.1 = 0; omega)
      obtain rfl : γ = z0 := Fin.ext (by have h := γ.2; change γ.1 = 0; omega)
      rw [TTDecomposition.prefixMat_zero, Matrix.one_apply_eq]; simp only [↓reduceIte]
    | succ k ih =>
      have hk' : k < d := Nat.lt_of_succ_lt hk
      obtain ⟨α₀, s₀, hI⟩ := hL ⟨k, hk'⟩ hk α_k
      have hi_lt : ∀ (q : Fin d) (hq : q.1 < k),
          i q = I ⟨k, Nat.lt_succ_of_le hk'.le⟩ α₀ ⟨q, hq⟩ := fun q hq ↦ by
        rw [hi q (Nat.lt_succ_of_lt hq)]
        simpa [tciExtendLeft, hq] using congr_fun hI ⟨q, Nat.lt_succ_of_lt hq⟩
      have hi_k : i ⟨k, hk.le⟩ = s₀ := by
        rw [hi ⟨k, hk.le⟩ (Nat.lt_succ_self k)]
        simpa [tciExtendLeft] using congr_fun hI ⟨⟨k, hk.le⟩, Nat.lt_succ_self k⟩
      rw [TTDecomposition.prefixMat_succ, hi_k, Matrix.mul_apply]
      simp_rw [ih hk' α₀ hi_lt, TTDecomposition.slice_apply]
      rw [Finset.sum_eq_single α₀ (fun δ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ α₀) h)]
      simp only [↓reduceIte, one_mul, cores_tciTTDecomposition,
        show (⟨k, hk.le⟩ : Fin d).1 + 1 < d from hk, Matrix.mul_apply]
      have hrow : ∀ δ : Fin (r ⟨k + 1, Nat.succ_lt_succ hk.le⟩),
          tciFiberSlice X I J ⟨k, hk.le⟩ s₀ α₀ δ =
            tciPivotMat X I J ⟨k + 1, Nat.succ_lt_succ hk.le⟩ α_k δ := fun δ ↦ by
        rw [tciFiberSlice_apply, ← spliceIdx_tciExtendLeft, ← hI, tciPivotMat_apply]
      simp_rw [hrow]
      have hmul := congr_fun (congr_fun
        (Matrix.mul_nonsing_inv (tciPivotMat X I J ⟨k + 1, Nat.succ_lt_succ hk.le⟩)
          (hpiv _ (Nat.succ_pos k) hk)) α_k) γ
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul; simpa only [eq_comm] using hmul
  have hright (k : ℕ) (hk : k ≤ d) (hk0 : 0 < k) (β_k : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩))
      (i : (q : Fin d) → Fin (n q))
      (hi : ∀ (q : Fin d) (hq : k ≤ q.1), i q = J ⟨k, Nat.lt_succ_of_le hk⟩ β_k ⟨q, hq⟩) :
      ∀ γ : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩),
        (tciTTDecomposition X I J).suffixMat k hk i γ zd =
          if k < d then tciPivotMat X I J ⟨k, Nat.lt_succ_of_le hk⟩ γ β_k else 1 := by
    generalize hm : d - k = m; induction m generalizing k with
    | zero =>
      intro γ; have hkd : k = d := by omega
      subst hkd; obtain rfl : γ = zd := Fin.ext (by have h := γ.2; change γ.1 = 0; omega)
      simp [TTDecomposition.suffixMat_last, zd]
    | succ m ih =>
      intro γ; have hlt : k < d := by omega
      obtain ⟨s₀, β₀, hJ⟩ := hR ⟨k, hlt⟩ hk0 β_k
      have hi_k : i ⟨k, hlt⟩ = s₀ := by
        rw [hi ⟨k, hlt⟩ le_rfl]; simpa [tciExtendRight] using congr_fun hJ ⟨⟨k, hlt⟩, le_rfl⟩
      have hi_gt : ∀ (q : Fin d) (hq : k + 1 ≤ q.1),
          i q = J ⟨k + 1, Nat.succ_lt_succ hlt⟩ β₀ ⟨q, hq⟩ := fun q hq ↦ by
        rw [hi q (Nat.le_of_succ_le hq)]
        have hne : q ≠ ⟨k, hlt⟩ := fun h ↦ by have hv : q.1 = k := congr_arg Fin.val h; omega
        simpa [tciExtendRight, hne] using congr_fun hJ ⟨q, Nat.le_of_succ_le hq⟩
      rw [TTDecomposition.suffixMat_eq_slice_mul _ k hlt i, hi_k, Matrix.mul_apply]
      simp only [hlt, ↓reduceIte]
      simp_rw [TTDecomposition.slice_apply, ih (k + 1) hlt (Nat.succ_pos k) β₀ hi_gt (by omega)]
      rw [sum_cores_tciTTDecomposition_mul X I J hrd hpiv ⟨k, hlt⟩ γ s₀ β₀,
        tciFiberSlice_apply, ← spliceIdx_tciExtendRight, ← hJ, tciPivotMat_apply]
  let idx := tciSpliceThree p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ α) s
    (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)
  rw [(tciTTDecomposition X I J).eval_eq_sum_prefix_slice_suffix p idx]
  simp_rw [show (⟨0, NeZero.pos (r 0)⟩ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) = z0 from rfl,
    show (⟨0, NeZero.pos (r (Fin.last d))⟩ : Fin (r ⟨d, Nat.lt_succ_self d⟩)) = zd from rfl,
    hleft p.1 p.2 α idx (fun q hq ↦ tciSpliceThree_of_lt _ _ _ hq),
    show idx p = s from tciSpliceThree_self p _ _ _,
    hright (p.1 + 1) p.2 (Nat.succ_pos p.1) β idx (fun q hq ↦ tciSpliceThree_of_gt _ _ _ hq)]
  rw [Finset.sum_eq_single α (fun γ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ α) h)]
  simp only [↓reduceIte, one_mul]
  rw [sum_cores_tciTTDecomposition_mul X I J hrd hpiv p α s β, tciFiberSlice_apply]

/-- Under the Dolgov--Savostyanov nestedness assumptions, `(tciTTDecomposition X I J).eval` also
interpolates every entry of every interior pivot submatrix `tciPivotMat X I J k`. -/
theorem eval_tciTTDecomposition_spliceIdx [CommRing R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hL : IsLeftNested I) (hR : IsRightNested J)
    (hpiv : ∀ k : Fin (d + 1), 0 < k.1 → k.1 < d → IsUnit (tciPivotMat X I J k).det)
    (k : Fin (d + 1)) (hk0 : 0 < k.1) (hkd : k.1 < d) (α β : Fin (r k)) :
    (tciTTDecomposition X I J).eval (spliceIdx k.1 (I k α) (J k β)) =
      X (spliceIdx k.1 (I k α) (J k β)) := by
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero => simp at hk0
    | succ m =>
      let p : Fin d := ⟨m, Nat.lt_of_succ_lt hkd⟩
      obtain ⟨α₀, s₀, hI⟩ := hL p hkd α
      change (tciTTDecomposition X I J).eval (spliceIdx (p.1 + 1)
        (I ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ α) (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ β)) = _
      rw [hI, spliceIdx_tciExtendLeft]
      exact eval_tciTTDecomposition_tciSpliceThree X I J hr0 hrd hL hR hpiv p α₀ s₀ β

end TCIConstruction

/-- Intended-domain joint non-vacuity and sharpness witness on $3$-qubit tensors `(Fin 3 → Fin 2) →
ℝ`: nested rank-$1$ pivots `(I, J)` and a high-rank tensor `X` satisfy all TCI hypotheses jointly
and interpolate every nested fiber while `(tciTTDecomposition X I J).eval ≠ X` off the cross. -/
theorem exists_tci_nested_exact_and_nonexact_fin_three :
    ∃ (X : (Fin 3 → Fin 2) → ℝ)
      (I : (k : Fin 4) → Fin 1 → ((q : {q : Fin 3 // q.1 < k.1}) → Fin 2))
      (J : (k : Fin 4) → Fin 1 → ((q : {q : Fin 3 // k.1 ≤ q.1}) → Fin 2)),
      IsLeftNested (n := fun _ ↦ 2) (r := fun _ ↦ 1) I ∧
      IsRightNested (n := fun _ ↦ 2) (r := fun _ ↦ 1) J ∧
      (∀ k : Fin 4, 0 < k.1 → k.1 < 3 →
        IsUnit (tciPivotMat (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J k).det) ∧
      (∀ (p : Fin 3) (s : Fin 2), (tciTTDecomposition (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J).eval
        (tciSpliceThree (n := fun _ ↦ 2) p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ 0) s
          (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ 0)) =
        X (tciSpliceThree (n := fun _ ↦ 2) p (I ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ 0) s
          (J ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ 0))) ∧
      (tciTTDecomposition (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J).eval ≠ X := by
  let X : (Fin 3 → Fin 2) → ℝ := fun i ↦ if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 2 else 1
  let I : (k : Fin 4) → Fin 1 → ((q : {q : Fin 3 // q.1 < k.1}) → Fin 2) := fun _ _ _ ↦ 0
  let J : (k : Fin 4) → Fin 1 → ((q : {q : Fin 3 // k.1 ≤ q.1}) → Fin 2) := fun _ _ _ ↦ 0
  have hL : IsLeftNested (n := fun _ ↦ 2) (r := fun _ ↦ 1) I :=
    fun _ _ _ ↦ ⟨0, 0, by ext ⟨q, hq⟩; simp [I, tciExtendLeft]⟩
  have hR : IsRightNested (n := fun _ ↦ 2) (r := fun _ ↦ 1) J :=
    fun _ _ _ ↦ ⟨0, 0, by ext ⟨q, hq⟩; simp [J, tciExtendRight]⟩
  have hpiv1 (k : Fin 4) (hk0 : 0 < k.1) :
      tciPivotMat (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J k = 1 := by
    fin_cases k; · simp at hk0
    all_goals ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [X, I, J, tciPivotMat]
  have hpiv (k : Fin 4) (hk0 : 0 < k.1) (_ : k.1 < 3) :
      IsUnit (tciPivotMat (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J k).det := by
    rw [hpiv1 k hk0, Matrix.det_one]; exact isUnit_one
  refine ⟨X, I, J, hL, hR, hpiv, fun p s ↦
    eval_tciTTDecomposition_tciSpliceThree X I J rfl rfl hL hR hpiv p 0 s 0, fun heq ↦ ?_⟩
  have hslice (p : Fin 3) (s : Fin 2) :
      (tciTTDecomposition (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J).slice p s = 1 := by
    have hfib : tciFiberSlice (n := fun _ ↦ 2) (r := fun _ ↦ 1) X I J p s = 1 := by
      fin_cases p <;>
        (ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [X, I, J, tciFiberSlice, tciSpliceThree])
    rw [slice_tciTTDecomposition, hfib, hpiv1 ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ (Nat.succ_pos p.1)]
    split_ifs; · rw [Matrix.one_mul]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    · rfl
  have h1 := congr_fun heq (fun _ ↦ 1); rw [TTDecomposition.eval_def] at h1
  simp only [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, hslice, Matrix.mul_one,
    Matrix.one_apply_eq] at h1
  have hX2 : X (fun _ ↦ 1) = 2 := by simp [X]
  linarith

end TensorCrossInterpolation

/-! ### 3. Bivariate QTT-to-grid linear index maps (Appendix C.3) -/

section QTTLinearIndexMaps

/-- Serial bivariate QTT-to-grid binary weight matrix $M^{\mathrm{serial}} \in \mathbb{N}^{(n_1 +
n_2) \times 2}$ mapping an $(n_1 + n_2)$-qubit serial multi-index to its pair of integer grid
indices. -/
def qttSerialIndexMatrix (n₁ n₂ : ℕ) : Matrix (Fin (n₁ + n₂)) (Fin 2) ℕ :=
  Matrix.of fun p j ↦ if j = 0 then (if p.1 < n₁ then 2 ^ (n₁ - 1 - p.1) else 0)
    else (if p.1 < n₁ then 0 else 2 ^ (n₂ - 1 - (p.1 - n₁)))

theorem qttSerialIndexMatrix_def (n₁ n₂ : ℕ) :
    qttSerialIndexMatrix n₁ n₂ = Matrix.of fun p j ↦
      if j = 0 then (if p.1 < n₁ then 2 ^ (n₁ - 1 - p.1) else 0)
      else (if p.1 < n₁ then 0 else 2 ^ (n₂ - 1 - (p.1 - n₁))) := by rfl

@[simp, grind =] theorem qttSerialIndexMatrix_apply (n₁ n₂ : ℕ) (p : Fin (n₁ + n₂)) (j : Fin 2) :
    qttSerialIndexMatrix n₁ n₂ p j = if j = 0 then (if p.1 < n₁ then 2 ^ (n₁ - 1 - p.1) else 0)
      else (if p.1 < n₁ then 0 else 2 ^ (n₂ - 1 - (p.1 - n₁))) := by rfl

/-- Multiplying a binary serial multi-index vector `p ↦ (i p).1` on the right by
`qttSerialIndexMatrix n₁ n₂` produces `![qttNatIndex 2 n₁ (serialIndexLeft i),
qttNatIndex 2 n₂ (serialIndexRight i)]`. -/
theorem vecMul_qttSerialIndexMatrix (n₁ n₂ : ℕ)
    (i : (p : Fin (n₁ + n₂)) → Fin (serialMode (fun _ ↦ 2) (fun _ ↦ 2) p)) :
    Matrix.vecMul (fun p ↦ (i p).1) (qttSerialIndexMatrix n₁ n₂) =
      ![qttNatIndex 2 n₁ (serialIndexLeft i), qttNatIndex 2 n₂ (serialIndexRight i)] := by
  ext j; fin_cases j
  · simp only [Matrix.vecMul, dotProduct, qttSerialIndexMatrix_apply, Fin.zero_eta, ↓reduceIte,
      Matrix.cons_val_zero, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
    have hleft : ∑ p : Fin n₁, (i (Fin.castAdd n₂ p)).1 *
        (if p.1 < n₁ then 2 ^ (n₁ - 1 - p.1) else 0) = qttNatIndex 2 n₁ (serialIndexLeft i) := by
      rw [qttNatIndex_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd p.2 h]
      exact congr_arg (· * _) (val_serialIndexLeft i p).symm
    have hright : ∑ q : Fin n₂, (i (Fin.natAdd n₁ q)).1 *
        (if n₁ + q.1 < n₁ then 2 ^ (n₁ - 1 - (n₁ + q.1)) else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by simp [Nat.not_lt.mpr (Nat.le_add_right n₁ q.1)]
    rw [hleft, hright, add_zero]
  · simp only [Matrix.vecMul, dotProduct, qttSerialIndexMatrix_apply, Fin.mk_one, one_ne_zero,
      ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_add, Fin.val_castAdd,
      Fin.val_natAdd]
    have hleft : ∑ p : Fin n₁, (i (Fin.castAdd n₂ p)).1 *
        (if p.1 < n₁ then 0 else 2 ^ (n₂ - 1 - (p.1 - n₁))) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [p.2]
    have hright : ∑ q : Fin n₂, (i (Fin.natAdd n₁ q)).1 *
        (if n₁ + q.1 < n₁ then 0 else 2 ^ (n₂ - 1 - (n₁ + q.1 - n₁))) =
        qttNatIndex 2 n₂ (serialIndexRight i) := by
      rw [qttNatIndex_def]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hnot : ¬ (n₁ + q.1 < n₁) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Nat.add_sub_cancel_left]
      exact congr_arg (· * _) (val_serialIndexRight i q).symm
    rw [hleft, hright, zero_add]

/-- Dyadic grid coordinates `(qttGridPoint 2 n₁ (serialIndexLeft i), qttGridPoint 2 n₂
(serialIndexRight i))` recovered directly from `qttSerialIndexMatrix n₁ n₂`. -/
theorem qttGridPoint_serial_eq_vecMul_qttSerialIndexMatrix (n₁ n₂ : ℕ)
    (i : (p : Fin (n₁ + n₂)) → Fin (serialMode (fun _ ↦ 2) (fun _ ↦ 2) p)) :
    (qttGridPoint 2 n₁ (serialIndexLeft i), qttGridPoint 2 n₂ (serialIndexRight i)) =
      (((Matrix.vecMul (fun p ↦ (i p).1) (qttSerialIndexMatrix n₁ n₂) 0 : ℕ) : ℝ) / 2 ^ n₁,
       ((Matrix.vecMul (fun p ↦ (i p).1) (qttSerialIndexMatrix n₁ n₂) 1 : ℕ) : ℝ) / 2 ^ n₂) := by
  rw [vecMul_qttSerialIndexMatrix, qttGridPoint_eq_qttNatIndex_div Nat.zero_lt_two,
    qttGridPoint_eq_qttNatIndex_div Nat.zero_lt_two]; simp

/-- Interleaved bivariate QTT-to-grid binary weight matrix $M^{\mathrm{intl}} \in \mathbb{N}^{2n
\times 2}$ mapping a $2n$-qubit interleaved multi-index to its pair of integer grid indices. -/
def qttInterleavedIndexMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin 2) ℕ :=
  Matrix.of fun p j ↦ if j = 0 then (if p.1 % 2 = 0 then 2 ^ (n - 1 - p.1 / 2) else 0)
    else (if p.1 % 2 = 1 then 2 ^ (n - 1 - p.1 / 2) else 0)

theorem qttInterleavedIndexMatrix_def (n : ℕ) : qttInterleavedIndexMatrix n = Matrix.of fun p j ↦
    if j = 0 then (if p.1 % 2 = 0 then 2 ^ (n - 1 - p.1 / 2) else 0)
    else (if p.1 % 2 = 1 then 2 ^ (n - 1 - p.1 / 2) else 0) := by rfl

@[simp, grind =] theorem qttInterleavedIndexMatrix_apply (n : ℕ) (p : Fin (2 * n)) (j : Fin 2) :
    qttInterleavedIndexMatrix n p j =
      if j = 0 then (if p.1 % 2 = 0 then 2 ^ (n - 1 - p.1 / 2) else 0)
      else (if p.1 % 2 = 1 then 2 ^ (n - 1 - p.1 / 2) else 0) := by rfl

/-- Right-multiplying `p ↦ (i p).1` by `qttInterleavedIndexMatrix n` yields
`![qttNatIndex 2 n (interleavedIndexLeft i), qttNatIndex 2 n (interleavedIndexRight i)]`. -/
theorem vecMul_qttInterleavedIndexMatrix (n : ℕ)
    (i : (p : Fin (2 * n)) → Fin (interleavedMode (fun _ ↦ 2) (fun _ ↦ 2) p)) :
    Matrix.vecMul (fun p ↦ (i p).1) (qttInterleavedIndexMatrix n) =
      ![qttNatIndex 2 n (interleavedIndexLeft i), qttNatIndex 2 n (interleavedIndexRight i)] := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨q, b⟩ ↦ ⟨2 * q.1 + b.1, by omega⟩
      invFun := fun p ↦ (⟨p.1 / 2, by omega⟩, ⟨p.1 % 2, by omega⟩)
      left_inv := fun ⟨q, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun p ↦ by ext; dsimp; omega }
  ext j; rw [Matrix.vecMul, dotProduct, ← e.sum_comp, Fintype.sum_prod_type]; fin_cases j
  · simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one,
      qttInterleavedIndexMatrix_apply, Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero,
      qttNatIndex_def]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp [show (2 * q.1) % 2 = 0 by omega, show (2 * q.1) / 2 = q.1 by omega,
        val_interleavedIndexLeft]
  · simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one,
      qttInterleavedIndexMatrix_apply, Fin.mk_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero, qttNatIndex_def]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp [show (2 * q.1 + 1) % 2 = 1 by omega, show (2 * q.1 + 1) / 2 = q.1 by omega,
        val_interleavedIndexRight]

/-- Dyadic grid coordinates `(qttGridPoint 2 n (interleavedIndexLeft i), qttGridPoint 2 n
(interleavedIndexRight i))` recovered directly from `qttInterleavedIndexMatrix n`. -/
theorem qttGridPoint_interleaved_eq_vecMul_qttInterleavedIndexMatrix (n : ℕ)
    (i : (p : Fin (2 * n)) → Fin (interleavedMode (fun _ ↦ 2) (fun _ ↦ 2) p)) :
    (qttGridPoint 2 n (interleavedIndexLeft i), qttGridPoint 2 n (interleavedIndexRight i)) =
      (((Matrix.vecMul (fun p ↦ (i p).1) (qttInterleavedIndexMatrix n) 0 : ℕ) : ℝ) / 2 ^ n,
       ((Matrix.vecMul (fun p ↦ (i p).1) (qttInterleavedIndexMatrix n) 1 : ℕ) : ℝ) / 2 ^ n) := by
  rw [vecMul_qttInterleavedIndexMatrix, qttGridPoint_eq_qttNatIndex_div Nat.zero_lt_two,
    qttGridPoint_eq_qttNatIndex_div Nat.zero_lt_two]; simp

end QTTLinearIndexMaps

end Papers.arxiv_2407_09609

end
