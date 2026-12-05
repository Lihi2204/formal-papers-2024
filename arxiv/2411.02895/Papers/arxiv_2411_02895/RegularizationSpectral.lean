module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2411_02895.PencilDefs

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Properties of Augmented and Projected Regularizations (Section 2)

Formalizes Section 2 (`\label{sec:prelim}`, Theorem 2.1, equations `\label{eq:augmented-simple}`
and `\label{eq:SI-AGEP-eigvec}`) of Meerbergen & Wang (`arXiv:2411.02895`), plus the explicit
block formula for the augmented shift-and-invert operator $(A_\sigma^{(A)})^{-1} B^{(A)}$ used
in Section 3.

## Main declarations

* `augLeftMul`, `augLeftMul_def`, `augRightMul`, `augRightMul_def`,
  `pencilPolyMat_augmented_reduction`, `evalPencil_augmented_reduction`: block reduction
  `\eqref{eq:augmented-simple}` relating `AGEP` and `PGEP`.
* `pencilDetPoly_augmented_eq`, `evalPencil_augmented_det_mul_eq`: exact characteristic
  polynomial and pointwise determinant identities relating `AGEP` and `PGEP`.
* `isRegularPencil_augmented_iff_projected`, `isRegularPencil_augmented_iff_projected_rclike`:
  Theorem 2.1(0) regularity equivalence (`AGEP` regular iff `PGEP` regular).
* `isFiniteRegularEigenvalue_augmented_iff_projected`,
  `isFiniteRegularEigenvalue_augmented_iff_projected_rclike`: Theorem 2.1(1) equality of finite
  regular eigenvalues.
* `rightEigenvector_augmented_to_projected`, `rightEigenvector_projected_to_augmented`,
  `rightEigenvector_augmented_proj_of_orthonormal`, `leftEigenvector_augmented_to_projected`,
  `leftEigenvector_projected_to_augmented`, `leftEigenvector_augmented_proj_of_orthonormal`,
  `rightEigenvector_correspondence_rclike`, `leftEigenvector_correspondence_rclike`,
  `eigenvector_augmented_proj_of_orthonormal_rclike`: Theorem 2.1(2) correspondence of right and
  left eigenvectors (general-basis Gram-inverse formulas and orthonormal specializations).
* `zero_tail_rightEigenvector_iff`, `zero_tail_leftEigenvector_iff`,
  `exists_zero_tail_eigenvectors_of_isFiniteRegularEigenvalue`,
  `isFiniteRegularEigenvalue_iff_zero_tail_of_transverse`,
  `isFiniteRegularEigenvalue_iff_zero_tail_of_transverse_rclike`: Theorem 2.1(3) zero-tail residual
  test, unconditional forward construction, and repaired biconditional under transversality.
* `infAlgMult_augmented_eq_two_mul_add`, `two_mul_le_infAlgMult_augmented`,
  `two_mul_le_infAlgMult_augmented_rclike`: Theorem 2.1(4) algebraic multiplicity lower bound
  `2 * (n - k) ≤ infAlgMult AGEP` and exact equality `2 * (n - k) + infAlgMult PGEP`.
* `isUnit_evalPencil_augmented_of_projected`, `shiftAndInvert_augmented_eq`: invertibility and
  explicit block formula for `shiftAndInvert (augmentedA A F G) (augmentedB B) σ`.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 2:
  Theorem 2.1 (lines 368--457), `\label{eq:augmented-simple}` (lines 399--406),
  `\label{eq:SI-AGEP-eigvec}` (lines 416--418), and Section 3 shift-and-invert reduction
  (lines 729--739).

## Formalization Notes

* Theorem 2.1(2) (lines 384--385): `F_\perp^* z` and `G_\perp^* w` are eigenvectors of `PGEP`
  when `F_\perp^* F_\perp = I` and `G_\perp^* G_\perp = I`; in general the `PGEP` eigenvectors
  are `(F_\perp^* F_\perp)^{-1} F_\perp^* z` and `(G_\perp^* G_\perp)^{-1} G_\perp^* w`.
* Theorem 2.1(3) (line 387): the converse direction requires a transversality condition excluding
  spurious eigenvalues where `ker(A - λ B) ∩ ker(F^*) ≠ 0` and `ker((A - λ B)^*) ∩ ker(G^*) ≠ 0`.
  See `README.md#formalization-notes` and `ExamplesAndErrata.lean` for refutations.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix Polynomial

section BlockTransforms

variable {n p q 𝕜 : Type*}

/-- Left block transformation $\mathrm{diag}([G^\dagger; G_\perp^*], I_p)$ used in
`\eqref{eq:augmented-simple}`. -/
def augLeftMul [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜]
    (G_dag : Matrix p n 𝕜) (G_perp : Matrix n q 𝕜) :
    Matrix ((p ⊕ q) ⊕ p) (n ⊕ p) 𝕜 :=
  fromBlocks (fromRows G_dag G_perpᴴ) 0 0 1

/-- Definitional expansion of `augLeftMul`. -/
theorem augLeftMul_def [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜]
    (G_dag : Matrix p n 𝕜) (G_perp : Matrix n q 𝕜) :
    augLeftMul G_dag G_perp = fromBlocks (fromRows G_dag G_perpᴴ) 0 0 1 :=
  rfl

/-- Right block transformation $\mathrm{diag}([F, F_\perp], I_p)$ used in
`\eqref{eq:augmented-simple}`. -/
def augRightMul [DecidableEq p] [CommRing 𝕜]
    (F : Matrix n p 𝕜) (F_perp : Matrix n q 𝕜) :
    Matrix (n ⊕ p) ((p ⊕ q) ⊕ p) 𝕜 :=
  fromBlocks (fromCols F F_perp) 0 0 1

/-- Definitional expansion of `augRightMul`. -/
theorem augRightMul_def [DecidableEq p] [CommRing 𝕜]
    (F : Matrix n p 𝕜) (F_perp : Matrix n q 𝕜) :
    augRightMul F F_perp = fromBlocks (fromCols F F_perp) 0 0 1 :=
  rfl

private lemma map_C_mul {r c s 𝕜 : Type*} [Fintype c] [CommRing 𝕜]
    (X : Matrix r c 𝕜) (Y : Matrix c s 𝕜) :
    X.map Polynomial.C * Y.map Polynomial.C = (X * Y).map Polynomial.C := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_eval_mul {r c s 𝕜 : Type*} [Fintype c] [CommRing 𝕜]
    (lam : 𝕜) (X : Matrix r c 𝕜[X]) (Y : Matrix c s 𝕜[X]) :
    X.map (Polynomial.eval lam) * Y.map (Polynomial.eval lam) =
      (X * Y).map (Polynomial.eval lam) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Polynomial.coe_evalRingHom, map_sum, map_mul]

private lemma map_C_mul_pencilPolyMat_mul {r c 𝕜 : Type*} [Fintype n] [CommRing 𝕜]
    (P : Matrix r n 𝕜) (A B : Matrix n n 𝕜) (Q : Matrix n c 𝕜) :
    P.map Polynomial.C * pencilPolyMat A B * Q.map Polynomial.C =
      (P * A * Q).map Polynomial.C -
        (Polynomial.X : 𝕜[X]) • (P * B * Q).map Polynomial.C := by
  rw [pencilPolyMat_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [map_C_mul, map_C_mul, map_C_mul, map_C_mul]

/-- Block reduction `\eqref{eq:augmented-simple}` for the polynomial augmented matrix
$\mathrm{pencilPolyMat}(\mathrm{AGEP})$. -/
theorem pencilPolyMat_augmented_reduction [Fintype n] [Fintype p]
    [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp : Matrix n q 𝕜) (G_perp : Matrix n q 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0) :
    (augLeftMul G_dag G_perp).map Polynomial.C *
        pencilPolyMat (augmentedA A F G) (augmentedB B) *
        (augRightMul F F_perp).map Polynomial.C =
      fromBlocks
        (pencilPolyMat
          (fromBlocks (G_dag * A * F) (G_dag * A * F_perp)
            (G_perpᴴ * A * F) (projectedA A F_perp G_perp))
          (fromBlocks (G_dag * B * F) (G_dag * B * F_perp)
            (G_perpᴴ * B * F) (projectedB B F_perp G_perp)))
        (fromRows (1 : Matrix p p 𝕜[X]) 0)
        (fromCols ((Fᴴ * F).map Polynomial.C) 0)
        0 := by
  have hFFp : Fᴴ * F_perp = 0 := by
    calc Fᴴ * F_perp = (F_perpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFperp]; simp
  have hL : (augLeftMul G_dag G_perp).map Polynomial.C =
      fromBlocks ((fromRows G_dag G_perpᴴ).map Polynomial.C) 0 0 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [augLeftMul_def, Matrix.one_apply]
  have hR : (augRightMul F F_perp).map Polynomial.C =
      fromBlocks ((fromCols F F_perp).map Polynomial.C) 0 0 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [augRightMul_def, Matrix.one_apply]
  have hP : pencilPolyMat (augmentedA A F G) (augmentedB B) =
      fromBlocks (pencilPolyMat A B) (G.map Polynomial.C) (Fᴴ.map Polynomial.C) 0 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [pencilPolyMat_apply, augmentedA_def, augmentedB_def]
  rw [hL, hP, hR, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add]
  have h11 : (fromRows G_dag G_perpᴴ).map Polynomial.C * pencilPolyMat A B *
      (fromCols F F_perp).map Polynomial.C =
      pencilPolyMat
        (fromBlocks (G_dag * A * F) (G_dag * A * F_perp)
          (G_perpᴴ * A * F) (projectedA A F_perp G_perp))
        (fromBlocks (G_dag * B * F) (G_dag * B * F_perp)
          (G_perpᴴ * B * F) (projectedB B F_perp G_perp)) := by
    rw [map_C_mul_pencilPolyMat_mul]
    have hmul : ∀ M : Matrix n n 𝕜,
        fromRows G_dag G_perpᴴ * M * fromCols F F_perp =
          fromBlocks (G_dag * M * F) (G_dag * M * F_perp)
            (G_perpᴴ * M * F) (G_perpᴴ * M * F_perp) := fun M ↦ by
      rw [Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_assoc]
    rw [hmul A, hmul B]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [pencilPolyMat_apply, projectedA_def, projectedB_def]
  have h12 : (fromRows G_dag G_perpᴴ).map Polynomial.C * G.map Polynomial.C =
      fromRows (1 : Matrix p p 𝕜[X]) 0 := by
    rw [map_C_mul, Matrix.fromRows_mul, hGdag, hGperp]
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply]
  have h21 : Fᴴ.map Polynomial.C * (fromCols F F_perp).map Polynomial.C =
      fromCols ((Fᴴ * F).map Polynomial.C) 0 := by
    rw [map_C_mul, Matrix.mul_fromCols, hFFp]
    ext i j; rcases j with j | j <;>
      simp only [Matrix.map_apply, fromCols_apply_inl, fromCols_apply_inr,
        Matrix.zero_apply, map_zero]
  rw [h11, h12, h21]

/-- Pointwise evaluation version of `\eqref{eq:augmented-simple}` at any scalar $\lambda \in
\mathbb{K}$. -/
theorem evalPencil_augmented_reduction [Fintype n] [Fintype p]
    [DecidableEq p] [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp : Matrix n q 𝕜) (G_perp : Matrix n q 𝕜) (lam : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0) :
    augLeftMul G_dag G_perp * evalPencil (augmentedA A F G) (augmentedB B) lam *
        augRightMul F F_perp =
      fromBlocks
        (evalPencil
          (fromBlocks (G_dag * A * F) (G_dag * A * F_perp)
            (G_perpᴴ * A * F) (projectedA A F_perp G_perp))
          (fromBlocks (G_dag * B * F) (G_dag * B * F_perp)
            (G_perpᴴ * B * F) (projectedB B F_perp G_perp)) lam)
        (fromRows 1 0)
        (fromCols (Fᴴ * F) 0)
        0 := by
  have h := congr_arg (Matrix.map · (Polynomial.eval lam))
    (pencilPolyMat_augmented_reduction A B F G G_dag F_perp G_perp hGdag hGperp hFperp)
  rw [← map_eval_mul, ← map_eval_mul] at h
  have hL : ((augLeftMul G_dag G_perp).map Polynomial.C).map (Polynomial.eval lam) =
      augLeftMul G_dag G_perp := by ext i j; simp [Polynomial.eval_C]
  have hR : ((augRightMul F F_perp).map Polynomial.C).map (Polynomial.eval lam) =
      augRightMul F F_perp := by ext i j; simp [Polynomial.eval_C]
  rw [hL, hR, map_eval_pencilPolyMat] at h; rw [h]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using congr_fun (congr_fun
      (map_eval_pencilPolyMat
        (fromBlocks (G_dag * A * F) (G_dag * A * F_perp)
          (G_perpᴴ * A * F) (projectedA A F_perp G_perp))
        (fromBlocks (G_dag * B * F) (G_dag * B * F_perp)
          (G_perpᴴ * B * F) (projectedB B F_perp G_perp)) lam) i) j
  · rcases i with i | i
    · by_cases hij : i = j <;> simp [hij]
    · simp
  · rcases j with j | j
    · rw [Matrix.map_apply, fromBlocks_apply₂₁, fromCols_apply_inl, Matrix.map_apply,
        Polynomial.eval_C, fromBlocks_apply₂₁, fromCols_apply_inl]
    · simp
  · simp

end BlockTransforms

section RCLikeAutomaticUnits

private lemma mulVec_injective_of_left_inv {n p R : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] [CommRing R]
    {F : Matrix n p R} {F_dag : Matrix p n R} (hFdag : F_dag * F = 1) :
    Function.Injective F.mulVec := by
  intro x y hxy
  have h1 := congr_arg F_dag.mulVec hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hFdag, Matrix.one_mulVec,
    Matrix.one_mulVec] at h1

private lemma rank_eq_card_of_card_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {M : Matrix n n 𝕜} (h : M.rank = Fintype.card n) : IsUnit M := by
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective M).mp h
  have hdet : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv (hinj (by simpa using hMv))
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)

private lemma isUnit_conjTranspose_mul_self_of_inj {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {M : Matrix m n 𝕜} (hM : Function.Injective M.mulVec) :
    IsUnit (Mᴴ * M) := by
  have hker : ∀ x : n → 𝕜, (Mᴴ * M) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hdot : dotProduct (star x) ((Mᴴ * M) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    have hsum : dotProduct (star x) ((Mᴴ * M) *ᵥ x) =
        ∑ k : m, star ((M *ᵥ x) k) * (M *ᵥ x) k := by
      rw [← Matrix.mulVec_mulVec (M := Mᴴ) (N := M) (v := x), Matrix.dotProduct_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hre : ((∑ k : m, ‖(M *ᵥ x) k‖ ^ 2 : ℝ) : 𝕜) =
        ∑ k : m, star ((M *ᵥ x) k) * (M *ᵥ x) k := by
      simp [RCLike.star_def, RCLike.conj_mul]
    have hr0 : ∑ k : m, ‖(M *ᵥ x) k‖ ^ 2 = 0 :=
      (RCLike.ofReal_eq_zero (K := 𝕜)).mp (hre.trans (hsum.symm.trans hdot))
    have hnorm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hr0
    have hMx : M *ᵥ x = 0 :=
      funext fun k ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm k (Finset.mem_univ k)))
    exact hM (by simpa using hMx)
  have hinj : Function.Injective (Mᴴ * M).mulVec := by
    intro x y hxy
    have hd : (Mᴴ * M) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) hd)
  exact rank_eq_card_of_card_eq ((Matrix.rank_eq_card_iff_mulVec_injective (Mᴴ * M)).mpr hinj)

private lemma mulVec_injective_fromCols_right {n p q 𝕜 : Type*} [Fintype n] [Fintype p]
    [Fintype q] [Field 𝕜] {F : Matrix n p 𝕜} {F_perp : Matrix n q 𝕜}
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hfull : (fromCols F F_perp).rank = Fintype.card n) :
    Function.Injective F_perp.mulVec := by
  have hcard : Fintype.card (p ⊕ q) = Fintype.card n := by
    simp [Fintype.card_sum, hdim]
  have hrank : (fromCols F F_perp).rank = Fintype.card (p ⊕ q) := by
    rw [hfull, hcard]
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective (fromCols F F_perp)).mp hrank
  intro x y hxy
  have hsum : (fromCols F F_perp) *ᵥ Sum.elim (0 : p → 𝕜) x =
      (fromCols F F_perp) *ᵥ Sum.elim (0 : p → 𝕜) y := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      fromCols_apply_inl, fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hxy i
  have heq := hinj hsum
  exact funext fun j ↦ congr_fun heq (Sum.inr j)

/-- Over `[RCLike 𝕜]`, Section 2's standing full-rank and left-inverse/orthogonality hypotheses
automatically imply invertibility of all Gram matrices `Fᴴ * F`, `Gᴴ * G`, `F_perpᴴ * F_perp`,
`G_perpᴴ * G_perp`, the square block completions `[F, F_perp]` and `[G, G_perp]`, and the
row-stacked transformations `[G_dag; G_perpᴴ]` and `[F_dag; F_perpᴴ]`. -/
theorem rclike_automatic_units {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq p] [DecidableEq q] [RCLike 𝕜]
    {F G : Matrix n p 𝕜} {F_dag G_dag : Matrix p n 𝕜}
    {F_perp G_perp : Matrix n q 𝕜}
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (eN : p ⊕ q ≃ n) :
    IsUnit (Fᴴ * F) ∧ IsUnit (Gᴴ * G) ∧ IsUnit (F_perpᴴ * F_perp) ∧ IsUnit (G_perpᴴ * G_perp) ∧
      IsUnit ((fromCols F F_perp).reindex (.refl n) eN) ∧
      IsUnit ((fromCols G G_perp).reindex (.refl n) eN) ∧
      IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)) ∧
      IsUnit ((fromRows F_dag F_perpᴴ).reindex eN (.refl n)) := by
  have hF_inj : Function.Injective F.mulVec := mulVec_injective_of_left_inv hFdag
  have hG_inj : Function.Injective G.mulVec := mulVec_injective_of_left_inv hGdag
  have hFp_inj : Function.Injective F_perp.mulVec :=
    mulVec_injective_fromCols_right hdim hF_full
  have hGp_inj : Function.Injective G_perp.mulVec :=
    mulVec_injective_fromCols_right hdim hG_full
  have hFF : IsUnit (Fᴴ * F) := isUnit_conjTranspose_mul_self_of_inj hF_inj
  have hGG : IsUnit (Gᴴ * G) := isUnit_conjTranspose_mul_self_of_inj hG_inj
  have hFp : IsUnit (F_perpᴴ * F_perp) := isUnit_conjTranspose_mul_self_of_inj hFp_inj
  have hGp : IsUnit (G_perpᴴ * G_perp) := isUnit_conjTranspose_mul_self_of_inj hGp_inj
  have hFr : ((fromCols F F_perp).reindex (.refl n) eN).rank = Fintype.card n := by
    rw [Matrix.rank_reindex]; exact hF_full
  have hGr : ((fromCols G G_perp).reindex (.refl n) eN).rank = Fintype.card n := by
    rw [Matrix.rank_reindex]; exact hG_full
  have hF_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN) := rank_eq_card_of_card_eq hFr
  have hG_unit : IsUnit ((fromCols G G_perp).reindex (.refl n) eN) := rank_eq_card_of_card_eq hGr
  have hrow_unit : ∀ {M : Matrix n p 𝕜} {M_dag : Matrix p n 𝕜} {M_perp : Matrix n q 𝕜},
      M_dag * M = 1 → M_perpᴴ * M = 0 → IsUnit (M_perpᴴ * M_perp) →
      IsUnit ((fromRows M_dag M_perpᴴ).reindex eN (.refl n)) := by
    intro M M_dag M_perp hMdag hMperp hMp
    have hprod : ((fromRows M_dag M_perpᴴ).reindex eN (.refl n)) *
        ((fromCols M M_perp).reindex (.refl n) eN) =
        (fromBlocks (1 : Matrix p p 𝕜) (M_dag * M_perp) 0 (M_perpᴴ * M_perp)).reindex eN eN := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm]
      change ∑ k : n, fromRows M_dag M_perpᴴ (eN.symm i) k * fromCols M M_perp k (eN.symm j) =
        fromBlocks (1 : Matrix p p 𝕜) (M_dag * M_perp) 0 (M_perpᴴ * M_perp)
          (eN.symm i) (eN.symm j)
      cases h1 : eN.symm i with
      | inl a =>
        cases h2 : eN.symm j with
        | inl b => simpa [Matrix.mul_apply, hMdag] using congr_fun (congr_fun hMdag a) b
        | inr b => simp [Matrix.mul_apply]
      | inr a =>
        cases h2 : eN.symm j with
        | inl b => simpa [Matrix.mul_apply, hMperp] using congr_fun (congr_fun hMperp a) b
        | inr b => simp [Matrix.mul_apply]
    have hblock : IsUnit (fromBlocks (1 : Matrix p p 𝕜) (M_dag * M_perp) 0 (M_perpᴴ * M_perp)) :=
      Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hMp⟩
    have hblock_det : IsUnit ((fromBlocks (1 : Matrix p p 𝕜) (M_dag * M_perp)
        0 (M_perpᴴ * M_perp)).reindex eN eN).det := by
      rw [Matrix.det_reindex_self]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hblock
    rw [← hprod, Matrix.det_mul, IsUnit.mul_iff] at hblock_det
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hblock_det.1
  exact ⟨hFF, hGG, hFp, hGp, hF_unit, hG_unit,
    hrow_unit hGdag hGperp hGp, hrow_unit hFdag hFperp hFp⟩

end RCLikeAutomaticUnits

section DeterminantAndRegularity

private def revBlockEquiv (p q : Type*) : (p ⊕ q) ⊕ p ≃ p ⊕ (q ⊕ p) where
  toFun := Sum.elim (Sum.elim (fun a ↦ Sum.inr (Sum.inr a)) (fun b ↦ Sum.inr (Sum.inl b)))
    Sum.inl
  invFun := Sum.elim Sum.inr
    (Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) (fun a ↦ Sum.inl (Sum.inl a)))
  left_inv x := by rcases x with (a | b) | c <;> rfl
  right_inv y := by rcases y with a | (b | c) <;> rfl

section CommRingDet

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq p] [DecidableEq q] [CommRing 𝕜] [StarRing 𝕜]

/-- Exact polynomial determinant relation between `AGEP` and `PGEP` (`\eqref{eq:augmented-simple}`
and Theorem 2.1(0)/(1)/(4)). -/
theorem pencilDetPoly_augmented_eq (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (eN : p ⊕ q ≃ n)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0) :
    ∃ s : 𝕜, s * s = 1 ∧
      Polynomial.C (((fromRows G_dag G_perpᴴ).reindex eN (.refl n)).det *
          ((fromCols F F_perp).reindex (.refl n) eN).det) *
          pencilDetPoly (augmentedA A F G) (augmentedB B) =
        Polynomial.C (s * (Fᴴ * F).det) *
          pencilDetPoly (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
  classical
  let eSum : (p ⊕ q) ⊕ p ≃ n ⊕ p := eN.sumCongr (.refl p)
  let eCol := Equiv.sumAssoc p q p
  let σ : Equiv.Perm (p ⊕ (q ⊕ p)) := (revBlockEquiv p q).symm.trans eCol
  let L_sq : Matrix ((p ⊕ q) ⊕ p) ((p ⊕ q) ⊕ p) 𝕜 :=
    (augLeftMul G_dag G_perp).reindex (.refl _) eSum.symm
  let R_sq : Matrix ((p ⊕ q) ⊕ p) ((p ⊕ q) ⊕ p) 𝕜 :=
    (augRightMul F F_perp).reindex eSum.symm (.refl _)
  have hred := pencilPolyMat_augmented_reduction A B F G G_dag F_perp G_perp
    hGdag hGperp hFperp
  have hprod : (L_sq.map Polynomial.C) *
      ((pencilPolyMat (augmentedA A F G) (augmentedB B)).reindex eSum.symm eSum.symm) *
      (R_sq.map Polynomial.C) =
      (augLeftMul G_dag G_perp).map Polynomial.C *
        pencilPolyMat (augmentedA A F G) (augmentedB B) *
        (augRightMul F F_perp).map Polynomial.C := by
    have hL : L_sq.map Polynomial.C =
        ((augLeftMul G_dag G_perp).map Polynomial.C).reindex (.refl _) eSum.symm := by
      apply Matrix.ext; intro i j; rfl
    have hR : R_sq.map Polynomial.C =
        ((augRightMul F F_perp).map Polynomial.C).reindex eSum.symm (.refl _) := by
      apply Matrix.ext; intro i j; rfl
    rw [hL, hR]
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.symm_symm]
    calc
      ∑ k : (p ⊕ q) ⊕ p,
          (∑ l : (p ⊕ q) ⊕ p,
            ((augLeftMul G_dag G_perp).map Polynomial.C) i (eSum l) *
              (pencilPolyMat (augmentedA A F G) (augmentedB B)) (eSum l) (eSum k)) *
            ((augRightMul F F_perp).map Polynomial.C) (eSum k) j
        = ∑ k : (p ⊕ q) ⊕ p,
            (∑ x : n ⊕ p,
              ((augLeftMul G_dag G_perp).map Polynomial.C) i x *
                (pencilPolyMat (augmentedA A F G) (augmentedB B)) x (eSum k)) *
              ((augRightMul F F_perp).map Polynomial.C) (eSum k) j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          exact Fintype.sum_equiv eSum _ _ fun _ ↦ rfl
      _ = ∑ y : n ⊕ p,
            (∑ x : n ⊕ p,
              ((augLeftMul G_dag G_perp).map Polynomial.C) i x *
                (pencilPolyMat (augmentedA A F G) (augmentedB B)) x y) *
              ((augRightMul F F_perp).map Polynomial.C) y j :=
          Fintype.sum_equiv eSum _ _ fun _ ↦ rfl
  rw [hred] at hprod
  let T := fromBlocks
    (pencilPolyMat
      (fromBlocks (G_dag * A * F) (G_dag * A * F_perp)
        (G_perpᴴ * A * F) (projectedA A F_perp G_perp))
      (fromBlocks (G_dag * B * F) (G_dag * B * F_perp)
        (G_perpᴴ * B * F) (projectedB B F_perp G_perp)))
    (fromRows (1 : Matrix p p 𝕜[X]) 0)
    (fromCols ((Fᴴ * F).map Polynomial.C) 0)
    0
  have hT_reind : (σ.permMatrix 𝕜[X]) * (T.reindex eCol eCol) =
      T.submatrix (revBlockEquiv p q).symm eCol.symm := by
    apply Matrix.ext
    intro i j
    change (σ.permMatrix 𝕜[X] *ᵥ fun k ↦ (T.reindex eCol eCol) k j) i = _
    rw [Matrix.permMatrix_mulVec]
    simp only [Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have heq : eCol.symm (σ i) = (revBlockEquiv p q).symm i := by simp [σ]
    rw [heq]
  have hT_blk : T.submatrix (revBlockEquiv p q).symm eCol.symm =
      fromBlocks ((Fᴴ * F).map Polynomial.C) 0
        (fromRows
          (Matrix.of fun (b : q) (a : p) ↦ T (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl a)))
          (Matrix.of fun (c : p) (a : p) ↦ T (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl a))))
        (fromBlocks
          (pencilPolyMat (projectedA A F_perp G_perp) (projectedB B F_perp G_perp))
          0
          (Matrix.of fun (c : p) (b : q) ↦ T (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inr b)))
          1) := by
    apply Matrix.ext
    intro i j
    rcases i with a | (b | c) <;> rcases j with a' | (b' | c') <;>
      simp [T, revBlockEquiv, eCol, Equiv.sumAssoc, pencilPolyMat_apply]
  have hdet_T_reind : (σ.permMatrix 𝕜[X] * T.reindex eCol eCol).det =
      ((Equiv.Perm.sign σ : ℤ) : 𝕜[X]) * T.det := by
    rw [Matrix.det_mul, Matrix.det_permutation, Matrix.det_reindex_self]
  have hdet_T_blk : (T.submatrix (revBlockEquiv p q).symm eCol.symm).det =
      Polynomial.C (Fᴴ * F).det *
        pencilDetPoly (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
    rw [hT_blk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det, pencilDetPoly_def]
  have hT_det : ((Equiv.Perm.sign σ : ℤ) : 𝕜[X]) * T.det =
      Polynomial.C (Fᴴ * F).det *
        pencilDetPoly (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
    rw [← hdet_T_reind, hT_reind, hdet_T_blk]
  have hL_det : L_sq.det = ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)).det := by
    have hblk : L_sq = fromBlocks ((fromRows G_dag G_perpᴴ).reindex (.refl _) eN.symm) 0 0 1 := by
      apply Matrix.ext
      intro i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [L_sq, augLeftMul_def, eSum, Matrix.one_apply]
    have hre : (((fromRows G_dag G_perpᴴ).reindex (.refl (p ⊕ q)) eN.symm).reindex eN eN) =
        (fromRows G_dag G_perpᴴ).reindex eN (.refl n) := by
      apply Matrix.ext; intro i j; simp
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, ← hre,
      Matrix.det_reindex_self]
  have hR_det : R_sq.det = ((fromCols F F_perp).reindex (.refl n) eN).det := by
    have hblk : R_sq = fromBlocks ((fromCols F F_perp).reindex eN.symm (.refl _)) 0 0 1 := by
      apply Matrix.ext
      intro i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [R_sq, augRightMul_def, eSum, Matrix.one_apply]
    have hre : (((fromCols F F_perp).reindex eN.symm (.refl (p ⊕ q))).reindex eN eN) =
        (fromCols F F_perp).reindex (.refl n) eN := by
      apply Matrix.ext; intro i j; simp
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, ← hre,
      Matrix.det_reindex_self]
  have hLHS := congr_arg Matrix.det hprod
  change (L_sq.map Polynomial.C *
      (pencilPolyMat (augmentedA A F G) (augmentedB B)).reindex eSum.symm eSum.symm *
      R_sq.map Polynomial.C).det = T.det at hLHS
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det, Matrix.det_reindex_self, hL_det, hR_det,
    ← pencilDetPoly_def] at hLHS
  let s : 𝕜 := (Equiv.Perm.sign σ : ℤ)
  have hsig : ((Equiv.Perm.sign σ : ℤ) : 𝕜[X]) = Polynomial.C s := by
    simp [s]
  have hsign_sq : s * s = 1 := by
    dsimp only [s]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine ⟨s, hsign_sq, ?_⟩
  calc
    Polynomial.C (((fromRows G_dag G_perpᴴ).reindex eN (.refl n)).det *
        ((fromCols F F_perp).reindex (.refl n) eN).det) *
        pencilDetPoly (augmentedA A F G) (augmentedB B)
      = Polynomial.C s *
          (Polynomial.C s *
            (Polynomial.C ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)).det *
              pencilDetPoly (augmentedA A F G) (augmentedB B) *
              Polynomial.C ((fromCols F F_perp).reindex (.refl n) eN).det)) := by
          rw [← mul_assoc (Polynomial.C s), ← map_mul, hsign_sq, map_one, one_mul, map_mul]
          ring
    _ = Polynomial.C s * (((Equiv.Perm.sign σ : ℤ) : 𝕜[X]) * T.det) := by
          rw [← hLHS, hsig]
    _ = Polynomial.C (s * (Fᴴ * F).det) *
          pencilDetPoly (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
          rw [hT_det, map_mul, mul_assoc]

/-- Pointwise evaluation determinant relation between `AGEP` and `PGEP` at any scalar `lam`. -/
theorem evalPencil_augmented_det_mul_eq (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0) :
    ∃ s : 𝕜, s * s = 1 ∧
      ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)).det *
          ((fromCols F F_perp).reindex (.refl n) eN).det *
          (evalPencil (augmentedA A F G) (augmentedB B) lam).det =
        s * (Fᴴ * F).det *
          (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam).det := by
  obtain ⟨s, hs, heq⟩ := pencilDetPoly_augmented_eq A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp
  refine ⟨s, hs, ?_⟩
  have h := congr_arg (Polynomial.eval lam) heq
  simpa [Polynomial.eval_mul, Polynomial.eval_C, pencilDetPoly_eval] using h

end CommRingDet

section FieldRegularity

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq p] [DecidableEq q] [Field 𝕜] [StarRing 𝕜]

omit [Fintype q] [DecidableEq q] in
private lemma aug_det_nonzero_coeffs {F : Matrix n p 𝕜} {G_dag : Matrix p n 𝕜}
    {F_perp G_perp : Matrix n q 𝕜} {eN : p ⊕ q ≃ n} {s : 𝕜} (hs_sq : s * s = 1)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F)) :
    ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)).det *
        ((fromCols F F_perp).reindex (.refl n) eN).det ≠ 0 ∧
      s * (Fᴴ * F).det ≠ 0 :=
  ⟨mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hL_unit).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp hR_unit).ne_zero,
    mul_ne_zero (fun h0 ↦ by simp [h0] at hs_sq)
      ((Matrix.isUnit_iff_isUnit_det _).mp hFF_unit).ne_zero⟩

/-- **Theorem 2.1(0)**: `AGEP` is regular iff `PGEP` is regular (field-general formulation). -/
theorem isRegularPencil_augmented_iff_projected (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (eN : p ⊕ q ≃ n)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F)) :
    IsRegularPencil (augmentedA A F G) (augmentedB B) ↔
      IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
  obtain ⟨s, hs_sq, heq⟩ := pencilDetPoly_augmented_eq A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp
  obtain ⟨hcL, hcR⟩ := aug_det_nonzero_coeffs hs_sq hL_unit hR_unit hFF_unit
  rw [isRegularPencil_iff, isRegularPencil_iff]
  constructor
  · intro haug hproj
    rw [hproj, mul_zero] at heq
    exact haug ((mul_eq_zero.mp heq).resolve_left (Polynomial.C_ne_zero.mpr hcL))
  · intro hproj haug
    rw [haug, mul_zero] at heq
    exact hproj ((mul_eq_zero.mp heq.symm).resolve_left (Polynomial.C_ne_zero.mpr hcR))

/-- **Theorem 2.1(1)**: `AGEP` and `PGEP` have identical finite regular eigenvalues. -/
theorem isFiniteRegularEigenvalue_augmented_iff_projected [Infinite 𝕜]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (eN : p ⊕ q ≃ n)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hreg : IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp))
    (lam : 𝕜) :
    IsFiniteRegularEigenvalue (augmentedA A F G) (augmentedB B) lam ↔
      IsFiniteRegularEigenvalue (projectedA A F_perp G_perp)
        (projectedB B F_perp G_perp) lam := by
  have hreg_aug : IsRegularPencil (augmentedA A F G) (augmentedB B) :=
    (isRegularPencil_augmented_iff_projected A B F G G_dag F_perp G_perp eN
      hGdag hGperp hFperp hL_unit hR_unit hFF_unit).mpr hreg
  rw [isFiniteRegularEigenvalue_iff_det_eq_zero hreg_aug,
    isFiniteRegularEigenvalue_iff_det_eq_zero hreg]
  obtain ⟨s, hs_sq, hdet⟩ := evalPencil_augmented_det_mul_eq A B F G G_dag F_perp G_perp eN
    lam hGdag hGperp hFperp
  obtain ⟨hcL, hcR⟩ := aug_det_nonzero_coeffs hs_sq hL_unit hR_unit hFF_unit
  constructor
  · intro h0
    rw [h0, mul_zero] at hdet
    exact (mul_eq_zero.mp hdet.symm).resolve_left hcR
  · intro h0
    rw [h0, mul_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left hcL

/-- **Theorem 2.1(4)**: Exact formula relating the infinite algebraic multiplicity of `AGEP`
and `PGEP`: `infAlgMult AGEP = 2 * |p| + infAlgMult PGEP`. -/
theorem infAlgMult_augmented_eq_two_mul_add
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (eN : p ⊕ q ≃ n)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hreg : IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp)) :
    infAlgMult (augmentedA A F G) (augmentedB B) =
      2 * Fintype.card p +
        infAlgMult (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
  have hreg_aug : IsRegularPencil (augmentedA A F G) (augmentedB B) :=
    (isRegularPencil_augmented_iff_projected A B F G G_dag F_perp G_perp eN
      hGdag hGperp hFperp hL_unit hR_unit hFF_unit).mpr hreg
  rw [infAlgMult_eq_card_sub_natDegree hreg_aug, infAlgMult_eq_card_sub_natDegree hreg]
  obtain ⟨s, hs_sq, heq⟩ := pencilDetPoly_augmented_eq A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp
  obtain ⟨hcL, hcR⟩ := aug_det_nonzero_coeffs hs_sq hL_unit hR_unit hFF_unit
  have hdeg : (pencilDetPoly (augmentedA A F G) (augmentedB B)).natDegree =
      (pencilDetPoly (projectedA A F_perp G_perp) (projectedB B F_perp G_perp)).natDegree := by
    have h1 := congr_arg Polynomial.natDegree heq
    rw [Polynomial.natDegree_C_mul hcL, Polynomial.natDegree_C_mul hcR] at h1
    exact h1
  have hcard_n : Fintype.card n = Fintype.card p + Fintype.card q := by
    rw [← Fintype.card_congr eN, Fintype.card_sum]
  have hcard : Fintype.card (n ⊕ p) = Fintype.card p + Fintype.card q + Fintype.card p := by
    rw [Fintype.card_sum, hcard_n]
  have hdeg_le :=
    natDegree_pencilDetPoly_le (projectedA A F_perp G_perp) (projectedB B F_perp G_perp)
  rw [hdeg, hcard]
  omega

/-- Lower bound form of **Theorem 2.1(4)**: `AGEP` has an infinite eigenvalue of algebraic
multiplicity at least `2 * (n - k) = 2 * |p|`. -/
theorem two_mul_le_infAlgMult_augmented
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (eN : p ⊕ q ≃ n)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hreg : IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp)) :
    2 * Fintype.card p ≤ infAlgMult (augmentedA A F G) (augmentedB B) := by
  rw [infAlgMult_augmented_eq_two_mul_add A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp hL_unit hR_unit hFF_unit hreg]
  exact Nat.le_add_right _ _

end FieldRegularity

section RCLikeRegularity

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq p] [DecidableEq q] [RCLike 𝕜]

/-- `[RCLike 𝕜]` version of **Theorem 2.1(0)** under the exact hypotheses of the paper
(`[F, F_perp]` and `[G, G_perp]` square and full rank, `F_dag * F = G_dag * G = 1`,
`F_perpᴴ * F = 0`, `G_perpᴴ * G = 0`). -/
theorem isRegularPencil_augmented_iff_projected_rclike [DecidableEq n]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (F_dag G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0) :
    IsRegularPencil (augmentedA A F G) (augmentedB B) ↔
      IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF, _, _, _, hF_unit, _, hGd_unit, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact isRegularPencil_augmented_iff_projected A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp hGd_unit hF_unit hFF

/-- `[RCLike 𝕜]` version of **Theorem 2.1(1)**. -/
theorem isFiniteRegularEigenvalue_augmented_iff_projected_rclike
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (F_dag G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hreg : IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp))
    (lam : 𝕜) :
    IsFiniteRegularEigenvalue (augmentedA A F G) (augmentedB B) lam ↔
      IsFiniteRegularEigenvalue (projectedA A F_perp G_perp)
        (projectedB B F_perp G_perp) lam := by
  classical
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF, _, _, _, hF_unit, _, hGd_unit, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact isFiniteRegularEigenvalue_augmented_iff_projected A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp hGd_unit hF_unit hFF hreg lam

/-- `[RCLike 𝕜]` version of **Theorem 2.1(4)**. -/
theorem two_mul_le_infAlgMult_augmented_rclike [DecidableEq n]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜)
    (F_dag G_dag : Matrix p n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hreg : IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp)) :
    2 * Fintype.card p ≤ infAlgMult (augmentedA A F G) (augmentedB B) := by
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF, _, _, _, hF_unit, _, hGd_unit, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact two_mul_le_infAlgMult_augmented A B F G G_dag F_perp G_perp eN
    hGdag hGperp hFperp hGd_unit hF_unit hFF hreg

end RCLikeRegularity

end DeterminantAndRegularity

section EigenvectorsAndZeroTail

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [Field 𝕜] [StarRing 𝕜]

private lemma mulVec_decomp_complement [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {F : Matrix n p 𝕜} {F_perp : Matrix n q 𝕜}
    (eN : p ⊕ q ≃ n) (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFperp : F_perpᴴ * F = 0) (hFF_unit : IsUnit (Fᴴ * F))
    (hFp_unit : IsUnit (F_perpᴴ * F_perp))
    {z : n → 𝕜} (hzF : Fᴴ *ᵥ z = 0) :
    z = F_perp *ᵥ ((F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z)) := by
  let Rsq := (fromCols F F_perp).reindex (.refl n) eN
  let w : n → 𝕜 := Rsq⁻¹ *ᵥ z
  have hw : Rsq *ᵥ w = z := by
    change Rsq *ᵥ (Rsq⁻¹ *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hR_unit), Matrix.one_mulVec]
  let w₁ : p → 𝕜 := fun i ↦ w (eN (Sum.inl i))
  let w₂ : q → 𝕜 := fun j ↦ w (eN (Sum.inr j))
  have hz_split : z = F *ᵥ w₁ + F_perp *ᵥ w₂ := by
    rw [← hw]
    ext i
    simp only [Rsq, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Pi.add_apply]
    rw [← Equiv.sum_comp eN, Fintype.sum_sum_type]
    simp [w₁, w₂]
  have hFFp : Fᴴ * F_perp = 0 := by
    calc
      Fᴴ * F_perp = (F_perpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFperp]; simp
  have hw₁_zero : w₁ = 0 := by
    have hmul := congr_arg Fᴴ.mulVec hz_split
    rw [hzF, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hFFp,
      Matrix.zero_mulVec, add_zero] at hmul
    have hinv := congr_arg ((Fᴴ * F)⁻¹).mulVec hmul.symm
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hFF_unit),
      Matrix.one_mulVec] at hinv
    exact hinv
  have hz_Fp : z = F_perp *ᵥ w₂ := by
    rw [hz_split, hw₁_zero, Matrix.mulVec_zero, zero_add]
  have hw₂_eq : w₂ = (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z) := by
    rw [hz_Fp, Matrix.mulVec_mulVec w₂ F_perpᴴ F_perp,
      Matrix.mulVec_mulVec w₂ _ (F_perpᴴ * F_perp),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hFp_unit),
      Matrix.one_mulVec]
  rw [← hw₂_eq]
  exact hz_Fp

omit [Fintype q] in
private lemma eq_mul_dag_of_perp_zero [DecidableEq n] [DecidableEq p]
    {G : Matrix n p 𝕜} {G_dag : Matrix p n 𝕜}
    {G_perp : Matrix n q 𝕜} (eN : p ⊕ q ≃ n)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    {y : n → 𝕜} (hy : G_perpᴴ *ᵥ y = 0) :
    G *ᵥ (G_dag *ᵥ y) = y := by
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hL_unit
  apply hinj
  ext i
  have hinl : ∀ (v : n → 𝕜) (a : p), (fromRows G_dag G_perpᴴ *ᵥ v) (Sum.inl a) = (G_dag *ᵥ v) a :=
    fun v a ↦ by simp [Matrix.mulVec, dotProduct, fromRows_apply_inl]
  have hinr : ∀ (v : n → 𝕜) (b : q), (fromRows G_dag G_perpᴴ *ᵥ v) (Sum.inr b) =
      (G_perpᴴ *ᵥ v) b :=
    fun v b ↦ by simp [Matrix.mulVec, dotProduct, fromRows_apply_inr]
  have h1 : (fromRows G_dag G_perpᴴ *ᵥ (G *ᵥ (G_dag *ᵥ y))) (eN.symm i) =
      (fromRows G_dag G_perpᴴ *ᵥ y) (eN.symm i) := by
    cases hi : eN.symm i with
    | inl a =>
      rw [hinl, hinl, Matrix.mulVec_mulVec, hGdag, Matrix.one_mulVec]
    | inr b =>
      rw [hinr, hinr, Matrix.mulVec_mulVec, hGperp, Matrix.zero_mulVec]
      simpa using (congr_fun hy b).symm
  simpa [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply] using h1

omit [Fintype q] in
private lemma fromBlocks_mulVec_augmented {A : Matrix n n 𝕜} {G F : Matrix n p 𝕜}
    (z : n → 𝕜) (u : p → 𝕜) :
    fromBlocks A G Fᴴ 0 *ᵥ Sum.elim z u =
      Sum.elim (A *ᵥ z + G *ᵥ u) (Fᴴ *ᵥ z) := by
  ext i
  rcases i with i | i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Theorem 2.1(2), right eigenvectors (forward direction)**: every right eigenvector of
`AGEP` has the form `(z, -G_dag (A - λ B) z)` with `Fᴴ z = 0`, `z = F_perp x_tilde`, and
`x_tilde = (F_perpᴴ F_perp)⁻¹ F_perpᴴ z` is a right eigenvector of `PGEP`. -/
theorem rightEigenvector_augmented_to_projected [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F)) (hFp_unit : IsUnit (F_perpᴴ * F_perp))
    {v : n ⊕ p → 𝕜} (hv : IsRightEigenvector (augmentedA A F G) (augmentedB B) lam v) :
    let z : n → 𝕜 := v ∘ Sum.inl
    let u : p → 𝕜 := v ∘ Sum.inr
    let x_tilde : q → 𝕜 := (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z)
    u = -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) ∧
      Fᴴ *ᵥ z = 0 ∧
      z = F_perp *ᵥ x_tilde ∧
      IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam x_tilde := by
  rcases hv with ⟨hv_ne, hv_eq⟩
  dsimp only
  set z : n → 𝕜 := v ∘ Sum.inl
  set u : p → 𝕜 := v ∘ Sum.inr
  set x_tilde : q → 𝕜 := (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z)
  have hv_split : v = Sum.elim z u := by ext i; rcases i with i | i <;> rfl
  rw [hv_split, evalPencil_augmented, fromBlocks_mulVec_augmented] at hv_eq
  have htop : evalPencil A B lam *ᵥ z + G *ᵥ u = 0 := funext fun i ↦ by
    simpa using congr_fun hv_eq (Sum.inl i)
  have hbot : Fᴴ *ᵥ z = 0 := funext fun i ↦ by
    simpa using congr_fun hv_eq (Sum.inr i)
  have hu : u = -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) := by
    have hmul := congr_arg G_dag.mulVec htop
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec u G_dag G, hGdag, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  have hz_fp : z = F_perp *ᵥ x_tilde :=
    mulVec_decomp_complement eN hR_unit hFperp hFF_unit hFp_unit hbot
  have hne_z : z ≠ 0 := by
    intro hz0
    apply hv_ne
    rw [hv_split, hu, hz0, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero]
    ext i
    rcases i with i | i <;> rfl
  have hne_x : x_tilde ≠ 0 := by
    intro hx0
    apply hne_z
    rw [hz_fp, hx0, Matrix.mulVec_zero]
  have hpgep : evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam *ᵥ
      x_tilde = 0 := by
    have hfp : G_perpᴴ *ᵥ (evalPencil A B lam *ᵥ z) =
        (G_perpᴴ * evalPencil A B lam * F_perp) *ᵥ x_tilde := by
      rw [hz_fp, Matrix.mulVec_mulVec x_tilde (evalPencil A B lam) F_perp,
        Matrix.mulVec_mulVec x_tilde G_perpᴴ (evalPencil A B lam * F_perp), Matrix.mul_assoc]
    rw [evalPencil_projected, ← hfp]
    have hmul := congr_arg G_perpᴴ.mulVec htop
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec u G_perpᴴ G, hGperp, Matrix.zero_mulVec,
      add_zero, Matrix.mulVec_zero] at hmul
    exact hmul
  exact ⟨hu, hbot, hz_fp, hne_x, hpgep⟩

/-- **Theorem 2.1(2), right eigenvectors (converse direction)**: every right eigenvector `x_tilde`
of `PGEP` lifts via `z = F_perp *ᵥ x_tilde` to a right eigenvector of `AGEP`. -/
theorem rightEigenvector_projected_to_augmented [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFp_unit : IsUnit (F_perpᴴ * F_perp))
    {x_tilde : q → 𝕜}
    (hx : IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
      x_tilde) :
    let z : n → 𝕜 := F_perp *ᵥ x_tilde
    IsRightEigenvector (augmentedA A F G) (augmentedB B) lam
        (Sum.elim z (-(G_dag *ᵥ (evalPencil A B lam *ᵥ z)))) ∧
      Fᴴ *ᵥ z = 0 ∧
      (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z) = x_tilde := by
  rcases hx with ⟨hx_ne, hx_eq⟩
  dsimp only
  set z : n → 𝕜 := F_perp *ᵥ x_tilde
  have hFFp : Fᴴ * F_perp = 0 := by
    calc
      Fᴴ * F_perp = (F_perpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFperp]; simp
  have hFz : Fᴴ *ᵥ z = 0 := by
    change Fᴴ *ᵥ (F_perp *ᵥ x_tilde) = 0
    rw [Matrix.mulVec_mulVec, hFFp, Matrix.zero_mulVec]
  have hGp : G_perpᴴ *ᵥ (evalPencil A B lam *ᵥ z) = 0 := by
    change G_perpᴴ *ᵥ (evalPencil A B lam *ᵥ (F_perp *ᵥ x_tilde)) = 0
    rw [Matrix.mulVec_mulVec x_tilde, Matrix.mulVec_mulVec x_tilde, ← Matrix.mul_assoc,
      ← evalPencil_projected]
    exact hx_eq
  have hGmul := eq_mul_dag_of_perp_zero eN hGdag hGperp hL_unit hGp
  have heig_eq : evalPencil (augmentedA A F G) (augmentedB B) lam *ᵥ
      Sum.elim z (-(G_dag *ᵥ (evalPencil A B lam *ᵥ z))) = 0 := by
    rw [evalPencil_augmented, fromBlocks_mulVec_augmented]
    ext i
    rcases i with i | i
    · have := congr_fun hGmul i
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_neg, Pi.zero_apply]
      rw [this, add_neg_cancel]
    · exact congr_fun hFz i
  have hx_rec : (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z) = x_tilde := by
    change (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ (F_perp *ᵥ x_tilde)) = x_tilde
    rw [Matrix.mulVec_mulVec x_tilde F_perpᴴ F_perp,
      Matrix.mulVec_mulVec x_tilde _ (F_perpᴴ * F_perp),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hFp_unit), Matrix.one_mulVec]
  have hz_ne : Sum.elim z (-(G_dag *ᵥ (evalPencil A B lam *ᵥ z))) ≠ 0 := by
    intro h0
    apply hx_ne
    have hz0 : z = 0 := funext fun i ↦ by simpa using congr_fun h0 (Sum.inl i)
    rw [← hx_rec, hz0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact ⟨⟨hz_ne, heig_eq⟩, hFz, hx_rec⟩

/-- Under orthonormal columns `F_perpᴴ * F_perp = 1`, `F_perpᴴ *ᵥ z` directly is a right
eigenvector of `PGEP` (exact form of Theorem 2.1(2)). -/
theorem rightEigenvector_augmented_proj_of_orthonormal
    [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F)) (hFp_ortho : F_perpᴴ * F_perp = 1)
    {v : n ⊕ p → 𝕜} (hv : IsRightEigenvector (augmentedA A F G) (augmentedB B) lam v) :
    IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
      (F_perpᴴ *ᵥ (v ∘ Sum.inl)) := by
  have h := rightEigenvector_augmented_to_projected A B F G G_dag F_perp G_perp eN lam
    hGdag hGperp hFperp hR_unit hFF_unit (by rw [hFp_ortho]; exact isUnit_one) hv
  simpa [hFp_ortho] using h.2.2.2

/-- **Theorem 2.1(2), left eigenvectors (forward direction)**: every left eigenvector of `AGEP`
has the form `(w, -F_dag (A - λ B)ᴴ w)` with `Gᴴ w = 0`, `w = G_perp y_tilde`, and
`y_tilde = (G_perpᴴ G_perp)⁻¹ G_perpᴴ w` is a left eigenvector of `PGEP`. -/
theorem leftEigenvector_augmented_to_projected [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hFdag : F_dag * F = 1) (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hGR_unit : IsUnit ((fromCols G G_perp).reindex (.refl n) eN))
    (hGG_unit : IsUnit (Gᴴ * G)) (hGp_unit : IsUnit (G_perpᴴ * G_perp))
    {v : n ⊕ p → 𝕜} (hv : IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam v) :
    let w : n → 𝕜 := v ∘ Sum.inl
    let u : p → 𝕜 := v ∘ Sum.inr
    let y_tilde : q → 𝕜 := (G_perpᴴ * G_perp)⁻¹ *ᵥ (G_perpᴴ *ᵥ w)
    u = -(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) ∧
      Gᴴ *ᵥ w = 0 ∧
      w = G_perp *ᵥ y_tilde ∧
      IsLeftEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam y_tilde := by
  have haug_conj : evalPencil (augmentedA Aᴴ G F) (augmentedB Bᴴ) (star lam) =
      (evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ := by
    rw [evalPencil_conjTranspose]; ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [augmentedA_def, augmentedB_def, evalPencil_apply]
  have hproj_conj : evalPencil (projectedA Aᴴ G_perp F_perp) (projectedB Bᴴ G_perp F_perp)
      (star lam) = (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam)ᴴ := by
    rw [evalPencil_projected, evalPencil_projected, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, evalPencil_conjTranspose,
      Matrix.mul_assoc]
  have hv_right : IsRightEigenvector (augmentedA Aᴴ G F) (augmentedB Bᴴ) (star lam) v :=
    ⟨hv.1, haug_conj ▸ hv.2⟩
  obtain ⟨hu, hbot, hw_gp, hy_ne, hpgep⟩ :=
    rightEigenvector_augmented_to_projected Aᴴ Bᴴ G F F_dag G_perp F_perp eN (star lam)
      hFdag hFperp hGperp hGR_unit hGG_unit hGp_unit hv_right
  rw [← evalPencil_conjTranspose] at hu
  exact ⟨hu, hbot, hw_gp, hy_ne, hproj_conj ▸ hpgep⟩

/-- **Theorem 2.1(2), left eigenvectors (converse direction)**: every left eigenvector `y_tilde`
of `PGEP` lifts via `w = G_perp *ᵥ y_tilde` to a left eigenvector of `AGEP`. -/
theorem leftEigenvector_projected_to_augmented [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hFdag : F_dag * F = 1) (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hFL_unit : IsUnit ((fromRows F_dag F_perpᴴ).reindex eN (.refl n)))
    (hGp_unit : IsUnit (G_perpᴴ * G_perp))
    {y_tilde : q → 𝕜}
    (hy : IsLeftEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
      y_tilde) :
    let w : n → 𝕜 := G_perp *ᵥ y_tilde
    IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam
        (Sum.elim w (-(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)))) ∧
      Gᴴ *ᵥ w = 0 ∧
      (G_perpᴴ * G_perp)⁻¹ *ᵥ (G_perpᴴ *ᵥ w) = y_tilde := by
  have haug_conj : evalPencil (augmentedA Aᴴ G F) (augmentedB Bᴴ) (star lam) =
      (evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ := by
    rw [evalPencil_conjTranspose]; ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [augmentedA_def, augmentedB_def, evalPencil_apply]
  have hproj_conj : evalPencil (projectedA Aᴴ G_perp F_perp) (projectedB Bᴴ G_perp F_perp)
      (star lam) = (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam)ᴴ := by
    rw [evalPencil_projected, evalPencil_projected, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, evalPencil_conjTranspose,
      Matrix.mul_assoc]
  have hy_right : IsRightEigenvector (projectedA Aᴴ G_perp F_perp) (projectedB Bᴴ G_perp F_perp)
      (star lam) y_tilde := ⟨hy.1, hproj_conj ▸ hy.2⟩
  obtain ⟨⟨hne, heq⟩, hGw, hy_rec⟩ :=
    rightEigenvector_projected_to_augmented Aᴴ Bᴴ G F F_dag G_perp F_perp eN (star lam)
      hFdag hFperp hGperp hFL_unit hGp_unit hy_right
  rw [haug_conj, ← evalPencil_conjTranspose] at heq
  rw [← evalPencil_conjTranspose] at hne
  exact ⟨⟨hne, heq⟩, hGw, hy_rec⟩

/-- Under orthonormal columns `G_perpᴴ * G_perp = 1`, `G_perpᴴ *ᵥ w` directly is a left
eigenvector of `PGEP` (exact form of Theorem 2.1(2)). -/
theorem leftEigenvector_augmented_proj_of_orthonormal
    [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hFdag : F_dag * F = 1) (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hGR_unit : IsUnit ((fromCols G G_perp).reindex (.refl n) eN))
    (hGG_unit : IsUnit (Gᴴ * G)) (hGp_ortho : G_perpᴴ * G_perp = 1)
    {v : n ⊕ p → 𝕜} (hv : IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam v) :
    IsLeftEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
      (G_perpᴴ *ᵥ (v ∘ Sum.inl)) := by
  have h := leftEigenvector_augmented_to_projected A B F G F_dag F_perp G_perp eN lam
    hFdag hFperp hGperp hGR_unit hGG_unit (by rw [hGp_ortho]; exact isUnit_one) hv
  simpa [hGp_ortho] using h.2.2.2

omit [Fintype q] in
/-- Zero-tail equivalence for right `AGEP` eigenvectors (note following Theorem 2.1,
lines 456--457): `-G_dag (A - λ B) z = 0 ↔ (A - λ B) z = 0`. -/
theorem zero_tail_rightEigenvector_iff [DecidableEq n] [DecidableEq p]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    {z : n → 𝕜} {u : p → 𝕜}
    (hv : IsRightEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim z u)) :
    -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) = 0 ↔ evalPencil A B lam *ᵥ z = 0 := by
  have hv_eq := hv.2
  rw [evalPencil_augmented, fromBlocks_mulVec_augmented] at hv_eq
  have htop : evalPencil A B lam *ᵥ z + G *ᵥ u = 0 := funext fun i ↦ by
    simpa using congr_fun hv_eq (Sum.inl i)
  have hGp : G_perpᴴ *ᵥ (evalPencil A B lam *ᵥ z) = 0 := by
    have hmul := congr_arg G_perpᴴ.mulVec htop
    rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec u G_perpᴴ G, hGperp, Matrix.zero_mulVec,
      add_zero, Matrix.mulVec_zero] at hmul
  have hGmul := eq_mul_dag_of_perp_zero eN hGdag hGperp hL_unit hGp
  exact ⟨fun hzero ↦ by rw [← hGmul, neg_eq_zero.mp hzero, Matrix.mulVec_zero],
    fun hzero ↦ by rw [hzero, Matrix.mulVec_zero, neg_zero]⟩

omit [Fintype q] in
/-- Zero-tail equivalence for left `AGEP` eigenvectors:
`-F_dag (A - λ B)ᴴ w = 0 ↔ (A - λ B)ᴴ w = 0`. -/
theorem zero_tail_leftEigenvector_iff [DecidableEq n] [DecidableEq p]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag : Matrix p n 𝕜)
    (F_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hFdag : F_dag * F = 1) (hFperp : F_perpᴴ * F = 0)
    (hFL_unit : IsUnit ((fromRows F_dag F_perpᴴ).reindex eN (.refl n)))
    {w : n → 𝕜} {u : p → 𝕜}
    (hv : IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim w u)) :
    -(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) = 0 ↔ (evalPencil A B lam)ᴴ *ᵥ w = 0 := by
  have haug_conj : evalPencil (augmentedA Aᴴ G F) (augmentedB Bᴴ) (star lam) =
      (evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ := by
    rw [evalPencil_conjTranspose]; ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [augmentedA_def, augmentedB_def, evalPencil_apply]
  have hv_right : IsRightEigenvector (augmentedA Aᴴ G F) (augmentedB Bᴴ) (star lam)
      (Sum.elim w u) := ⟨hv.1, haug_conj ▸ hv.2⟩
  simpa only [← evalPencil_conjTranspose] using
    zero_tail_rightEigenvector_iff Aᴴ Bᴴ G F F_dag F_perp eN (star lam) hFdag hFperp hFL_unit
      hv_right

omit [Fintype q] in
private lemma exists_nonzero_mem_ker_inter (M : Matrix n n 𝕜) (F : Matrix n p 𝕜)
    (hlt : M.rank < Fintype.card n - Fintype.card p) :
    ∃ z : n → 𝕜, z ≠ 0 ∧ M *ᵥ z = 0 ∧ Fᴴ *ᵥ z = 0 := by
  classical
  let K := LinearMap.ker M.mulVecLin
  have hrank : M.rank + Module.finrank 𝕜 K = Fintype.card n := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rwa [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at h
  have hKdim : Fintype.card p < Module.finrank 𝕜 K := by omega
  let φ : K →ₗ[𝕜] (p → 𝕜) := Fᴴ.mulVecLin.comp K.subtype
  have hφ := φ.finrank_range_add_finrank_ker
  have hrng : Module.finrank 𝕜 (LinearMap.range φ) ≤ Fintype.card p :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hφ; omega
  obtain ⟨⟨z, hz⟩, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  exact ⟨z, fun h ↦ hz_ne (Subtype.ext h), LinearMap.mem_ker.mp hz,
    by simpa [φ] using LinearMap.mem_ker.mp hz_mem⟩

omit [Fintype p] [Fintype q] in
private lemma fromRows_mulVec_eq_zero_of {M : Matrix n n 𝕜} {F : Matrix n p 𝕜} {z : n → 𝕜}
    (h1 : M *ᵥ z = 0) (h2 : Fᴴ *ᵥ z = 0) : fromRows M Fᴴ *ᵥ z = 0 := by
  ext i; rcases i with i | i <;>
    [simpa [fromRows_apply_inl] using congr_fun h1 i;
     simpa [fromRows_apply_inr] using congr_fun h2 i]

/-- **Theorem 2.1(3), forward direction**: whenever `lam` is a finite regular eigenvalue of
`A - λ B` (`normalRank A B = Fintype.card q` and
`Fintype.card n = Fintype.card p + Fintype.card q`), there exist zero-tail right and left
eigenvectors `(z, 0)` and `(w, 0)` of `AGEP` at `lam`. -/
theorem exists_zero_tail_eigenvectors_of_isFiniteRegularEigenvalue
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜) (lam : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hnrank : normalRank A B = Fintype.card q)
    (heig : IsFiniteRegularEigenvalue A B lam) :
    (∃ z : n → 𝕜, IsRightEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim z 0) ∧
        -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) = 0) ∧
      (∃ w : n → 𝕜, IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim w 0) ∧
        -(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) = 0) := by
  have hlt_r : (evalPencil A B lam).rank < Fintype.card n - Fintype.card p := by
    have := (isFiniteRegularEigenvalue_iff A B lam).mp heig
    omega
  have hlt_l : (evalPencil A B lam)ᴴ.rank < Fintype.card n - Fintype.card p := by
    rwa [Matrix.rank_conjTranspose_of_field]
  obtain ⟨z, hz0, hMz, hFz⟩ := exists_nonzero_mem_ker_inter (evalPencil A B lam) F hlt_r
  obtain ⟨w, hw0, hMw, hGw⟩ := exists_nonzero_mem_ker_inter (evalPencil A B lam)ᴴ G hlt_l
  have hconj : (evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ =
      fromBlocks (evalPencil A B lam)ᴴ F Gᴴ 0 := by
    rw [evalPencil_augmented]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  refine ⟨⟨z, ⟨fun h0 ↦ hz0 (funext fun i ↦ congr_fun h0 (Sum.inl i)), ?_⟩, ?_⟩,
      ⟨w, ⟨fun h0 ↦ hw0 (funext fun i ↦ congr_fun h0 (Sum.inl i)), ?_⟩, ?_⟩⟩
  · rw [evalPencil_augmented, fromBlocks_mulVec_augmented, hMz, Matrix.mulVec_zero, add_zero, hFz]
    ext i
    rcases i with i | i <;> rfl
  · rw [hMz, Matrix.mulVec_zero, neg_zero]
  · rw [hconj, fromBlocks_mulVec_augmented, hMw, Matrix.mulVec_zero, add_zero, hGw]
    ext i
    rcases i with i | i <;> rfl
  · rw [hMw, Matrix.mulVec_zero, neg_zero]

/-- **Theorem 2.1(3), repaired biconditional**: under transversality at `lam` when
`(evalPencil A B lam).rank = Fintype.card q` (excluding points where both `ker(A - λ B) ∩ ker(Fᴴ)`
and `ker((A - λ B)ᴴ) ∩ ker(Gᴴ)` are nontrivial), `lam` is a finite regular eigenvalue of `A - λ B`
iff `AGEP` has zero-tail right and left eigenvectors at `lam`. -/
theorem isFiniteRegularEigenvalue_iff_zero_tail_of_transverse [DecidableEq n] [DecidableEq p]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (lam : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hnrank : normalRank A B = Fintype.card q)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFL_unit : IsUnit ((fromRows F_dag F_perpᴴ).reindex eN (.refl n)))
    (htrans : (evalPencil A B lam).rank = Fintype.card q →
      (fromRows (evalPencil A B lam) Fᴴ).rank = Fintype.card n ∨
        (fromCols (evalPencil A B lam) G).rank = Fintype.card n) :
    IsFiniteRegularEigenvalue A B lam ↔
      (∃ z : n → 𝕜, IsRightEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim z 0) ∧
          -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) = 0) ∧
        (∃ w : n → 𝕜, IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim w 0) ∧
          -(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) = 0) := by
  constructor
  · exact fun heig ↦ exists_zero_tail_eigenvectors_of_isFiniteRegularEigenvalue
      A B F G F_dag G_dag lam hdim hnrank heig
  · rintro ⟨⟨z, hz_eig, hz_tail⟩, ⟨w, hw_eig, hw_tail⟩⟩
    have hle : (evalPencil A B lam).rank ≤ Fintype.card q :=
      hnrank ▸ rank_evalPencil_le_normalRank A B lam
    rw [isFiniteRegularEigenvalue_iff, hnrank]
    by_contra! hge
    have hrank_eq : (evalPencil A B lam).rank = Fintype.card q := le_antisymm hle hge
    have hz_ne : z ≠ 0 := fun hz0 ↦
      hz_eig.1 (by rw [hz0]; ext i; rcases i with i | i <;> rfl)
    have hw_ne : w ≠ 0 := fun hw0 ↦
      hw_eig.1 (by rw [hw0]; ext i; rcases i with i | i <;> rfl)
    have hMz : evalPencil A B lam *ᵥ z = 0 :=
      (zero_tail_rightEigenvector_iff A B F G G_dag G_perp eN lam hGdag hGperp
        hL_unit hz_eig).mp hz_tail
    have hFz : Fᴴ *ᵥ z = 0 := by
      have hv := hz_eig.2
      rw [evalPencil_augmented, fromBlocks_mulVec_augmented] at hv
      exact funext fun i ↦ by simpa using congr_fun hv (Sum.inr i)
    have hMw : (evalPencil A B lam)ᴴ *ᵥ w = 0 :=
      (zero_tail_leftEigenvector_iff A B F G F_dag F_perp eN lam hFdag hFperp
        hFL_unit hw_eig).mp hw_tail
    have hGw : Gᴴ *ᵥ w = 0 := by
      have hconj : (evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ =
          fromBlocks (evalPencil A B lam)ᴴ F Gᴴ 0 := by
        rw [evalPencil_augmented]; ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
      have hv := hw_eig.2
      rw [hconj, fromBlocks_mulVec_augmented] at hv
      exact funext fun i ↦ by simpa using congr_fun hv (Sum.inr i)
    rcases htrans hrank_eq with hcol | hrow
    · have hinj := (Matrix.rank_eq_card_iff_mulVec_injective
        (fromRows (evalPencil A B lam) Fᴴ)).mp hcol
      exact hz_ne (hinj (by rw [fromRows_mulVec_eq_zero_of hMz hFz, Matrix.mulVec_zero]))
    · have hconj_rank : (fromRows (evalPencil A B lam)ᴴ Gᴴ).rank = Fintype.card n := by
        have heq : (fromCols (evalPencil A B lam) G)ᴴ =
            fromRows (evalPencil A B lam)ᴴ Gᴴ := by ext i j; rcases i with i | i <;> simp
        rw [← heq, Matrix.rank_conjTranspose_of_field, hrow]
      have hinj := (Matrix.rank_eq_card_iff_mulVec_injective
        (fromRows (evalPencil A B lam)ᴴ Gᴴ)).mp hconj_rank
      exact hw_ne (hinj (by rw [fromRows_mulVec_eq_zero_of hMw hGw, Matrix.mulVec_zero]))

end EigenvectorsAndZeroTail

section RCLikeEigenvectorsAndZeroTail

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq p] [RCLike 𝕜]

/-- `[RCLike 𝕜]` **Theorem 2.1(2), right eigenvectors (general basis)**: under Section 2's
standing hypotheses (`[F, F_perp]` and `[G, G_perp]` square and full rank, `F_dag * F = G_dag * G
= 1`, `F_perpᴴ * F = 0`, `G_perpᴴ * G = 0`), right eigenvectors of `AGEP` and `PGEP` correspond
bijectively via `z = F_perp *ᵥ x_tilde`, `x_tilde = (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z)`, and
`u = -G_dag *ᵥ ((A - λ B) *ᵥ z)`. -/
theorem rightEigenvector_correspondence_rclike [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (lam : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0) :
    (∀ v : n ⊕ p → 𝕜, IsRightEigenvector (augmentedA A F G) (augmentedB B) lam v →
      let z := v ∘ Sum.inl
      let x_tilde := (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z)
      v ∘ Sum.inr = -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) ∧ Fᴴ *ᵥ z = 0 ∧
        z = F_perp *ᵥ x_tilde ∧
        IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
          x_tilde) ∧
    (∀ x_tilde : q → 𝕜,
      IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam x_tilde →
      let z := F_perp *ᵥ x_tilde
      IsRightEigenvector (augmentedA A F G) (augmentedB B) lam
          (Sum.elim z (-(G_dag *ᵥ (evalPencil A B lam *ᵥ z)))) ∧
        Fᴴ *ᵥ z = 0 ∧ (F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z) = x_tilde) := by
  classical
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF, _, hFp, _, hF_unit, _, hGd_unit, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact ⟨fun v hv ↦ rightEigenvector_augmented_to_projected A B F G G_dag F_perp G_perp eN lam
      hGdag hGperp hFperp hF_unit hFF hFp hv,
    fun x hx ↦ rightEigenvector_projected_to_augmented A B F G G_dag F_perp G_perp eN lam
      hGdag hGperp hFperp hGd_unit hFp hx⟩

/-- `[RCLike 𝕜]` **Theorem 2.1(2), left eigenvectors (general basis)**: under Section 2's
standing hypotheses, left eigenvectors of `AGEP` and `PGEP` correspond bijectively via
`w = G_perp *ᵥ y_tilde`, `y_tilde = (G_perpᴴ * G_perp)⁻¹ *ᵥ (G_perpᴴ *ᵥ w)`, and
`u = -F_dag *ᵥ ((A - λ B)ᴴ *ᵥ w)`. -/
theorem leftEigenvector_correspondence_rclike [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (lam : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0) :
    (∀ v : n ⊕ p → 𝕜, IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam v →
      let w := v ∘ Sum.inl
      let y_tilde := (G_perpᴴ * G_perp)⁻¹ *ᵥ (G_perpᴴ *ᵥ w)
      v ∘ Sum.inr = -(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) ∧ Gᴴ *ᵥ w = 0 ∧
        w = G_perp *ᵥ y_tilde ∧
        IsLeftEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
          y_tilde) ∧
    (∀ y_tilde : q → 𝕜,
      IsLeftEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam y_tilde →
      let w := G_perp *ᵥ y_tilde
      IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam
          (Sum.elim w (-(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)))) ∧
        Gᴴ *ᵥ w = 0 ∧ (G_perpᴴ * G_perp)⁻¹ *ᵥ (G_perpᴴ *ᵥ w) = y_tilde) := by
  classical
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨_, hGG, _, hGp, _, hG_unit, _, hFd_unit⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact ⟨fun v hv ↦ leftEigenvector_augmented_to_projected A B F G F_dag F_perp G_perp eN lam
      hFdag hFperp hGperp hG_unit hGG hGp hv,
    fun y hy ↦ leftEigenvector_projected_to_augmented A B F G F_dag F_perp G_perp eN lam
      hFdag hFperp hGperp hFd_unit hGp hy⟩

/-- `[RCLike 𝕜]` **Theorem 2.1(2), orthonormal columns** (`F_perpᴴ * F_perp = 1` and
`G_perpᴴ * G_perp = 1`): `F_perpᴴ *ᵥ z` and `G_perpᴴ *ᵥ w` are directly right and left
eigenvectors of `PGEP` under Section 2's standing hypotheses (see Erratum 1). -/
theorem eigenvector_augmented_proj_of_orthonormal_rclike [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (lam : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hFp_ortho : F_perpᴴ * F_perp = 1) (hGp_ortho : G_perpᴴ * G_perp = 1) :
    (∀ v : n ⊕ p → 𝕜, IsRightEigenvector (augmentedA A F G) (augmentedB B) lam v →
      IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
        (F_perpᴴ *ᵥ (v ∘ Sum.inl))) ∧
    (∀ v : n ⊕ p → 𝕜, IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam v →
      IsLeftEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam
        (G_perpᴴ *ᵥ (v ∘ Sum.inl))) := by
  classical
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF, hGG, _, _, hF_unit, hG_unit, _, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact ⟨fun v hv ↦ rightEigenvector_augmented_proj_of_orthonormal A B F G G_dag F_perp G_perp
      eN lam hGdag hGperp hFperp hF_unit hFF hFp_ortho hv,
    fun v hv ↦ leftEigenvector_augmented_proj_of_orthonormal A B F G F_dag F_perp G_perp
      eN lam hFdag hFperp hGperp hG_unit hGG hGp_ortho hv⟩

/-- `[RCLike 𝕜]` **Theorem 2.1(3) & zero-tail residual equivalences** under Section 2's standing
hypotheses and transversality (see Erratum 2). -/
theorem isFiniteRegularEigenvalue_iff_zero_tail_of_transverse_rclike
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (lam : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hnrank : normalRank A B = Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (htrans : (evalPencil A B lam).rank = Fintype.card q →
      (fromRows (evalPencil A B lam) Fᴴ).rank = Fintype.card n ∨
        (fromCols (evalPencil A B lam) G).rank = Fintype.card n) :
    (∀ (z : n → 𝕜) (u : p → 𝕜),
      IsRightEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim z u) →
      (-(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) = 0 ↔ evalPencil A B lam *ᵥ z = 0)) ∧
    (∀ (w : n → 𝕜) (u : p → 𝕜),
      IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim w u) →
      (-(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) = 0 ↔ (evalPencil A B lam)ᴴ *ᵥ w = 0)) ∧
    (IsFiniteRegularEigenvalue A B lam ↔
      (∃ z : n → 𝕜, IsRightEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim z 0) ∧
          -(G_dag *ᵥ (evalPencil A B lam *ᵥ z)) = 0) ∧
        (∃ w : n → 𝕜, IsLeftEigenvector (augmentedA A F G) (augmentedB B) lam (Sum.elim w 0) ∧
          -(F_dag *ᵥ ((evalPencil A B lam)ᴴ *ᵥ w)) = 0)) := by
  classical
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨_, _, _, _, _, _, hGd_unit, hFd_unit⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  exact ⟨fun z u hv ↦ zero_tail_rightEigenvector_iff A B F G G_dag G_perp eN lam hGdag hGperp
      hGd_unit hv,
    fun w u hv ↦ zero_tail_leftEigenvector_iff A B F G F_dag F_perp eN lam hFdag hFperp
      hFd_unit hv,
    isFiniteRegularEigenvalue_iff_zero_tail_of_transverse A B F G F_dag G_dag F_perp G_perp eN
      lam hdim hnrank hFdag hGdag hFperp hGperp hGd_unit hFd_unit htrans⟩

end RCLikeEigenvectorsAndZeroTail

section ShiftAndInvertAugmented

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq p] [DecidableEq q] [Field 𝕜] [StarRing 𝕜]

/-- If `evalPencil PGEP σ` is invertible (`IsUnit`), then `evalPencil AGEP σ` is invertible. -/
theorem isUnit_evalPencil_augmented_of_projected
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit
      (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)) :
    IsUnit (evalPencil (augmentedA A F G) (augmentedB B) σ) := by
  obtain ⟨s, hs_sq, hdet⟩ := evalPencil_augmented_det_mul_eq A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_sq
  have hcR : s * (Fᴴ * F).det ≠ 0 :=
    mul_ne_zero hs0 ((Matrix.isUnit_iff_isUnit_det _).mp hFF_unit).ne_zero
  have hp : (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hproj_unit).ne_zero
  have haug_det : (evalPencil (augmentedA A F G) (augmentedB B) σ).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact (mul_ne_zero hcR hp) hdet.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr haug_det)

/-- Explicit block formula for the augmented shift-and-invert operator
`S^{(A)} = (A_aug - σ B_aug)⁻¹ B_aug` (Section 3, lines 733--738). -/
theorem shiftAndInvert_augmented_eq
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit
      (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)) :
    let Ap := evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let S_tilde : Matrix q n 𝕜 := Ap⁻¹ * G_perpᴴ * B
    shiftAndInvert (augmentedA A F G) (augmentedB B) σ =
      fromBlocks (F_perp * S_tilde) 0
        (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde)) 0 := by
  dsimp only
  set Ap := evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
  set S_tilde : Matrix q n 𝕜 := Ap⁻¹ * G_perpᴴ * B
  set S_cand : Matrix (n ⊕ p) (n ⊕ p) 𝕜 :=
    fromBlocks (F_perp * S_tilde) 0
      (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde)) 0
  have haug_unit := isUnit_evalPencil_augmented_of_projected A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hFF_unit hproj_unit
  have hFFp : Fᴴ * F_perp = 0 := by
    calc
      Fᴴ * F_perp = (F_perpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFperp]; simp
  have hAp_det : IsUnit Ap.det := (Matrix.isUnit_iff_isUnit_det _).mp hproj_unit
  have h_11 : evalPencil A B σ * (F_perp * S_tilde) +
      G * (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde)) = B := by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hL_unit
    ext i j
    have heq_col : (fun r ↦ (evalPencil A B σ * (F_perp * S_tilde) +
        G * (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde))) r j) =
        (fun r ↦ B r j) := by
      apply hinj
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.coe_refl, id_eq]
      cases ha : eN.symm a with
      | inl x =>
        have hrow : ∀ M : Matrix n n 𝕜,
            (∑ k : n, fromRows G_dag G_perpᴴ (Sum.inl x) k * M k j) = (G_dag * M) x j := fun M ↦ by
          simp [Matrix.mul_apply, fromRows_apply_inl]
        rw [hrow, hrow]
        calc
          (G_dag * (evalPencil A B σ * (F_perp * S_tilde) +
              G * (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde)))) x j
            = (G_dag * evalPencil A B σ * (F_perp * S_tilde) +
                (G_dag * G) * (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde))) x j := by
              simp [Matrix.mul_add, Matrix.mul_assoc]
          _ = (G_dag * B) x j := by rw [hGdag, Matrix.one_mul]; simp
      | inr y =>
        have hrow : ∀ M : Matrix n n 𝕜,
            (∑ k : n, fromRows G_dag G_perpᴴ (Sum.inr y) k * M k j) = (G_perpᴴ * M) y j :=
          fun M ↦ by simp [Matrix.mul_apply, fromRows_apply_inr]
        rw [hrow, hrow]
        have hGp_id : G_perpᴴ * (evalPencil A B σ * (F_perp * S_tilde)) = G_perpᴴ * B := by
          calc
            G_perpᴴ * (evalPencil A B σ * (F_perp * S_tilde))
              = (G_perpᴴ * evalPencil A B σ * F_perp) * (Ap⁻¹ * (G_perpᴴ * B)) := by
                simp only [S_tilde, Matrix.mul_assoc]
            _ = Ap * (Ap⁻¹ * (G_perpᴴ * B)) := by
                rw [← evalPencil_projected]
            _ = (Ap * Ap⁻¹) * (G_perpᴴ * B) := (Matrix.mul_assoc _ _ _).symm
            _ = G_perpᴴ * B := by
                rw [Matrix.mul_nonsing_inv Ap hAp_det, Matrix.one_mul]
        calc
          (G_perpᴴ * (evalPencil A B σ * (F_perp * S_tilde) +
              G * (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde)))) y j
            = (G_perpᴴ * (evalPencil A B σ * (F_perp * S_tilde)) + (G_perpᴴ * G) *
                (G_dag * B - G_dag * evalPencil A B σ * (F_perp * S_tilde))) y j := by
              simp [Matrix.mul_add, Matrix.mul_assoc]
          _ = (G_perpᴴ * B) y j := by rw [hGperp, Matrix.zero_mul, add_zero, hGp_id]
    exact congr_fun heq_col i
  have hmul : evalPencil (augmentedA A F G) (augmentedB B) σ * S_cand = augmentedB B := by
    rw [evalPencil_augmented, augmentedB_def]
    simp only [S_cand, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    refine Matrix.fromBlocks_inj.mpr ⟨h_11, rfl, ?_, rfl⟩
    rw [← Matrix.mul_assoc, hFFp, Matrix.zero_mul]
  calc
    shiftAndInvert (augmentedA A F G) (augmentedB B) σ
      = (evalPencil (augmentedA A F G) (augmentedB B) σ)⁻¹ *
          (evalPencil (augmentedA A F G) (augmentedB B) σ * S_cand) := by
        rw [shiftAndInvert_def, hmul]
    _ = S_cand := by
        rw [← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp haug_unit),
          Matrix.one_mul]

end ShiftAndInvertAugmented

end Papers.arxiv_2411_02895
