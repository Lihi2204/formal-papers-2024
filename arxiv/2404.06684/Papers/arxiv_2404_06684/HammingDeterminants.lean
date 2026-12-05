module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Beyond trees:
   the metric geometry of subsets of weighted Hamming cubes", arXiv:2404.06684 (v2),
   https://arxiv.org/abs/2404.06684, DOI: https://doi.org/10.1007/s00010-025-01254-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06684.Defs
public import Papers.arxiv_2404_06684.Background
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Order.Hom.PowersetCard

/-!
# Hamming Determinants, Affine Independence, Strict $1$-Negative Type, and Omnibus Theorem

This module formalizes Sections 3 and 4 together with the main omnibus equivalence
(`\label{omnibus}`) of Ian Doust and Anthony Weston, *Beyond trees: the metric geometry of
subsets of weighted Hamming cubes*, `arXiv:2404.06684v2`, proved under standard Lean axioms:

1. **Distance-matrix and bordered-Gram determinant identities**: reduction of `det(D_X)` to the
   bordered weighted Gram determinant (`\label{detDX}`) and the Schur-complement bordered identity
   (`\label{det-ident}`).
2. **Cauchy–Binet formulas and weighted/unweighted Gram equivalences**: maximal-minor
   sum-of-squares formulas (`\label{CB-lem}`, `\label{CBin}`) and the five-way equivalence
   characterizing singularity of `G_W` (`\label{hatG-lem}`).
3. **Affine independence, distance-matrix invertibility, and full-dimensional determinant**:
   equivalence of affine independence and `det(D_X) ≠ 0` (`\label{AI-iff-invert}`) and the
   full-dimensional determinant formula (`\label{detDX-full-dim}`).
4. **Strict `1`-negative type and main omnibus equivalence**: the weighted Murugan theorem
   (`\label{Mur-plus}`), its unweighted corollary, and the seven-way omnibus equivalence
   (`\label{omnibus}`).

## Main declarations

* `Papers.«arxiv-2404.06684».det_distMatrix_enumerated_eq_fromBlocks`,
  `Papers.«arxiv-2404.06684».det_distMatrix_set_eq_fromBlocks`,
  `Papers.«arxiv-2404.06684».det_fromBlocks_zero_border`,
  `Papers.«arxiv-2404.06684».det_fromBlocks_zero_border_inner`.
* `Papers.«arxiv-2404.06684».det_mul_transpose_eq_sum_orderEmb`,
  `Papers.«arxiv-2404.06684».det_mul_transpose_eq_sum_setPowersetCard`,
  `Papers.«arxiv-2404.06684».det_mul_transpose_eq_sum_powersetCard`,
  `Papers.«arxiv-2404.06684».det_weightedGramMatrix_eq_sum_orderEmb`,
  `Papers.«arxiv-2404.06684».det_weightedGramMatrix_eq_sum_powersetCard`,
  `Papers.«arxiv-2404.06684».det_submatrix_rowMatrix_eq_zero_iff_unweighted`,
  `Papers.«arxiv-2404.06684».tfae_det_weightedGramMatrix_eq_zero`.
* `Papers.«arxiv-2404.06684».affineIndependent_iff_det_distMatrix_ne_zero`,
  `Papers.«arxiv-2404.06684».affineIndependent_iff_isUnit_det_distMatrix`,
  `Papers.«arxiv-2404.06684».affineIndependent_iff_det_distMatrix_enumerated_ne_zero`,
  `Papers.«arxiv-2404.06684».det_distMatrix_full_dim`,
  `Papers.«arxiv-2404.06684».det_distMatrix_full_dim_enumerated`,
  `Papers.«arxiv-2404.06684».det_distMatrix_full_dim_set`.
* `Papers.«arxiv-2404.06684».isStrictPNegativeType_one_iff_affineIndependent`,
  `Papers.«arxiv-2404.06684».isStrictPNegativeType_one_iff_affineIndependent_hammingCube`,
  `Papers.«arxiv-2404.06684».tfae_weightedHammingCube`,
  `Papers.«arxiv-2404.06684».tfae_weightedHammingCube_finset`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`):
* Section 1 (`main.tex` lines 197–209): Theorem `\label{omnibus}`.
* Section 3 (`\label{S:HammingCubes}`, `main.tex` lines 567–721): Lemmas `\label{detDX}`,
  `\label{CB-lem}`, `\label{hatG-lem}`, equations `\label{det-ident}`, `\label{CBin}`, and
  Theorems `\label{AI-iff-invert}`, `\label{detDX-full-dim}`.
* Section 4 (`\label{S:Aff-strict}`, `main.tex` lines 723–734): Theorem `\label{Mur-plus}` and the
  completion of Theorem `\label{omnibus}`.
-/

public section

namespace Papers.arxiv_2404_06684

open scoped ENNReal InnerProductSpace Matrix

private def sumFinEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun s := match s with
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun j := Fin.cases (Sum.inl ()) Sum.inr j
  left_inv s := by rcases s with ⟨⟩ | i <;> rfl
  right_inv j := by refine Fin.cases rfl (fun _ ↦ rfl) j

@[simp]
private lemma sumFinEquiv_inl (m : ℕ) : sumFinEquiv m (Sum.inl ()) = 0 := rfl

@[simp]
private lemma sumFinEquiv_inr (m : ℕ) (i : Fin m) : sumFinEquiv m (Sum.inr i) = i.succ := rfl

private lemma linearIndependent_succ_iff_affineIndependent_of_zero {n m : ℕ}
    {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx0 : x 0 = 0) :
    LinearIndependent ℝ (fun i : Fin m ↦ x i.succ) ↔ AffineIndependent ℝ x := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0]
  let e : Fin m ≃ {i : Fin (m + 1) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i hi) }
  rw [← linearIndependent_equiv e]
  have hf : (fun i : Fin m ↦ x i.succ) = (fun i : {i : Fin (m + 1) // i ≠ 0} ↦ x i -ᵥ x 0) ∘ e :=
    funext fun i ↦ by simp [e, hx0, vsub_eq_sub]
  rw [hf]

private lemma linearIndependent_row_unweightedRowMatrix_iff {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    LinearIndependent ℝ (unweightedRowMatrix w x).row ↔
      LinearIndependent ℝ (fun i : Fin m ↦ unweightVec w (x i.succ)) := by
  let e := WithLp.linearEquiv 1 ℝ (Fin n → ℝ)
  have hrow : (unweightedRowMatrix w x).row = fun i : Fin m ↦ e (unweightVec w (x i.succ)) := by
    ext i k
    rw [Matrix.row_apply, unweightedRowMatrix_apply]
    rfl
  rw [hrow]
  exact LinearMap.linearIndependent_iff e.toLinearMap e.ker

private lemma submatrix_rowMatrix_eq_unweighted_mul_diagonal {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ))
    (e : Fin m → Fin n) :
    (rowMatrix x).submatrix id e =
      (unweightedRowMatrix w x).submatrix id e * Matrix.diagonal (w ∘ e) := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq,
    rowMatrix_apply, unweightedRowMatrix_apply, Function.comp_apply, mul_comm,
    mul_unweightVec_coord hw]

private lemma submatrix_invSqrt_eq_rowMatrix_mul_diagonal {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) (e : Fin m → Fin n) :
    (rowMatrix x * Matrix.diagonal (fun k ↦ (Real.sqrt (w k))⁻¹)).submatrix id e =
      (rowMatrix x).submatrix id e * Matrix.diagonal (fun j ↦ (Real.sqrt (w (e j)))⁻¹) := by
  ext i j
  simp [Matrix.mul_diagonal]

private lemma sum_setPowersetCard_eq_sum_powersetCard {n m : ℕ}
    (f : Set.powersetCard (Fin n) m → ℝ) :
    (∑ s : Set.powersetCard (Fin n) m, f s) =
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        f ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩ := by
  let eqv : ↥((Finset.univ : Finset (Fin n)).powersetCard m) ≃ Set.powersetCard (Fin n) m :=
    { toFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      invFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  symm
  exact Finset.sum_bij (fun s _ ↦ eqv s) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ eqv.injective h)
    (fun b _ ↦ ⟨eqv.symm b, Finset.mem_attach _ _, eqv.apply_symm_apply b⟩)
    fun _ _ ↦ rfl

/-! ### 1. Distance-Matrix and Bordered-Gram Determinant Identities -/

/-- Bordered weighted Gram reduction (`\label{detDX}`): for `x 0 = 0` and
`x : Fin (m + 1) → H_W`, the distance-matrix determinant equals `(-1)^(m - 1) * 2^(m - 1)` times
the determinant of the bordered matrix `[[0, u_Xᵀ], [u_X, G_W]]`. Holds for all `m : ℕ`
(including `m = 0`, where both determinants vanish). -/
theorem det_distMatrix_enumerated_eq_fromBlocks {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx0 : x 0 = 0)
    (hx : ∀ i, x i ∈ weightedHammingCube w) :
    (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).det =
      (-1 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m - 1) *
        (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
          (Matrix.replicateCol Unit (normVec x)) (weightedGramMatrix w x)).det := by
  rcases m with _ | k
  · have hD0 : (Matrix.of fun i j : Fin (0 + 1) ↦ dist (x i) (x j)).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 1) fun j ↦ ?_
      have hj : j = 0 := Fin.eq_zero j
      simp [hj]
    have hM0 : (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
        (Matrix.replicateCol Unit (normVec x)) (weightedGramMatrix w x)).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inl ()) fun j ↦ ?_
      rcases j with u | j
      · cases u; simp
      · exact j.elim0
    rw [hD0, hM0, mul_zero]
  · let D : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℝ :=
      Matrix.of fun i j ↦ dist (x i) (x j)
    let M : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) ℝ :=
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
        (Matrix.replicateCol Unit (normVec x)) (weightedGramMatrix w x)
    let col₁ : Matrix (Fin (k + 1)) Unit ℝ := Matrix.replicateCol Unit (1 : Fin (k + 1) → ℝ)
    let row₁ : Matrix Unit (Fin (k + 1)) ℝ := Matrix.replicateRow Unit (1 : Fin (k + 1) → ℝ)
    let L : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) ℝ :=
      Matrix.fromBlocks 1 0 (-col₁) 1
    let R : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) ℝ :=
      Matrix.fromBlocks 1 (-row₁) 0 1
    let S₁ : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) ℝ :=
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 ((-2 : ℝ) • 1)
    let S₂ : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) ℝ :=
      Matrix.fromBlocks ((-2 : ℝ)⁻¹ • (1 : Matrix Unit Unit ℝ)) 0 0 1
    have hsub : D.submatrix (sumFinEquiv (k + 1)) (sumFinEquiv (k + 1)) =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
          (Matrix.replicateCol Unit (normVec x))
          (Matrix.of fun i j : Fin (k + 1) ↦ dist (x i.succ) (x j.succ)) := by
      ext a b
      rcases a with u | i <;> rcases b with v | j
      · cases u; cases v; simp [D]
      · cases u; simp [D, hx0]
      · cases v; simp [D, hx0]
      · simp [D]
    have hD1 : L * D.submatrix (sumFinEquiv (k + 1)) (sumFinEquiv (k + 1)) * R =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
          (Matrix.replicateCol Unit (normVec x)) ((-2 : ℝ) • weightedGramMatrix w x) := by
      rw [hsub]
      simp only [L, R, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add,
        neg_zero]
      congr 1
      ext i j
      have hpol := dist_eq_norm_add_norm_sub_two_mul_weightedInner hw (hx i.succ) (hx j.succ)
      have hm1 : (col₁ * Matrix.replicateRow Unit (normVec x)) i j = normVec x j := by
        simp [col₁, Matrix.mul_apply]
      have hm2 : (Matrix.replicateCol Unit (normVec x) * row₁) i j = normVec x i := by
        simp [row₁, Matrix.mul_apply]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, weightedGramMatrix_apply, hm1, hm2, normVec_apply]
      linarith
    have hS : S₁ * M * S₂ =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
          (Matrix.replicateCol Unit (normVec x)) ((-2 : ℝ) • weightedGramMatrix w x) := by
      simp only [S₁, S₂, M, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      · simp
      · rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hR_det : R.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    have hS₁_det : S₁.det = (-2 : ℝ) ^ (k + 1) := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul,
        Fintype.card_fin, Matrix.det_one, mul_one]
    have hS₂_det : S₂.det = (-2 : ℝ)⁻¹ := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_unique, pow_one,
        Matrix.det_one, mul_one, Matrix.det_one, mul_one]
    have hdet_D :
        D.det = (L * D.submatrix (sumFinEquiv (k + 1)) (sumFinEquiv (k + 1)) * R).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hL_det, hR_det, one_mul, mul_one,
        Matrix.det_submatrix_equiv_self]
    change D.det = (-1 : ℝ) ^ (k + 1 - 1) * (2 : ℝ) ^ (k + 1 - 1) * M.det
    rw [hdet_D, hD1, ← hS, Matrix.det_mul, Matrix.det_mul, hS₁_det, hS₂_det]
    have hpow : (-2 : ℝ) ^ (k + 1) * (-2 : ℝ)⁻¹ = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ (by norm_num), mul_one]
      calc
        (-2 : ℝ) ^ k = (-1 * (2 : ℝ)) ^ k := by ring_nf
        _ = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := mul_pow (-1) 2 k
    calc
      (-2 : ℝ) ^ (k + 1) * M.det * (-2 : ℝ)⁻¹
        = ((-2 : ℝ) ^ (k + 1) * (-2 : ℝ)⁻¹) * M.det := by ring
      _ = (-1 : ℝ) ^ (k + 1 - 1) * (2 : ℝ) ^ (k + 1 - 1) * M.det := by
          rw [Nat.add_sub_cancel, hpow]

/-- Subset form of `\label{detDX}` for `Metric.distMatrix X` with enumeration
`e : Fin (m + 1) ≃ X` sending `0` to the origin. -/
theorem det_distMatrix_set_eq_fromBlocks {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    (e : Fin (m + 1) ≃ X) (he0 : (e 0).1 = 0) :
    (Metric.distMatrix X).det =
      (-1 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m - 1) *
        (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ)
          (Matrix.replicateRow Unit (normVec fun i ↦ (e i).1))
          (Matrix.replicateCol Unit (normVec fun i ↦ (e i).1))
          (weightedGramMatrix w fun i ↦ (e i).1)).det := by
  have hsub : (Metric.distMatrix X).submatrix e e =
      Matrix.of fun i j : Fin (m + 1) ↦ dist (e i).1 (e j).1 := by
    ext i j
    simp [Matrix.submatrix_apply, Metric.distMatrix_apply, Subtype.dist_eq]
  rw [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hsub]
  exact det_distMatrix_enumerated_eq_fromBlocks hw he0 fun i ↦ hX (e i).2

/-- Bordered Schur-complement determinant identity (`\label{det-ident}`): for any invertible
matrix `G : Matrix κ κ ℝ` and vector `u : κ → ℝ`,
`det([[0, uᵀ], [u, G]]) = -det(G) * (u ⬝ᵥ (G⁻¹ *ᵥ u))`. -/
theorem det_fromBlocks_zero_border {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ ℝ) (u : κ → ℝ) (hG : IsUnit G.det) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit u)
      (Matrix.replicateCol Unit u) G).det = -G.det * (u ⬝ᵥ (G⁻¹ *ᵥ u)) := by
  let _ : Invertible G := G.invertibleOfIsUnitDet hG
  rw [Matrix.det_fromBlocks₂₂,
    Matrix.det_unique (0 - Matrix.replicateRow Unit u * ⅟G * Matrix.replicateCol Unit u)]
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.invOf_eq_nonsing_inv,
    Matrix.mul_assoc, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    dotProduct, Matrix.mulVec]
  ring

/-- Inner-product form of `det_fromBlocks_zero_border` on `EuclideanSpace ℝ κ`. -/
theorem det_fromBlocks_zero_border_inner {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ ℝ) (u : κ → ℝ) (hG : IsUnit G.det) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit u)
      (Matrix.replicateCol Unit u) G).det =
      -G.det * ⟪Matrix.toEuclideanLin G⁻¹ (WithLp.toLp 2 u), WithLp.toLp 2 u⟫_ℝ := by
  rw [det_fromBlocks_zero_border G u hG, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1

/-- Specialization of `det_fromBlocks_zero_border` to `weightedGramMatrix w x` and `normVec x`. -/
theorem det_fromBlocks_normVec_weightedGramMatrix {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ))
    (hG : IsUnit (weightedGramMatrix w x).det) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (normVec x))
      (Matrix.replicateCol Unit (normVec x)) (weightedGramMatrix w x)).det =
      -(weightedGramMatrix w x).det *
        (normVec x ⬝ᵥ ((weightedGramMatrix w x)⁻¹ *ᵥ normVec x)) :=
  det_fromBlocks_zero_border (weightedGramMatrix w x) (normVec x) hG

/-- Combined distance-matrix determinant formula via `G_W⁻¹`
(`\label{detDX}` + `\label{det-ident}`): for `x 0 = 0`, `x : Fin (m + 1) → H_W`, and invertible
`G_W`, `det(D_X) = (-1)^m * 2^(m - 1) * det(G_W) * (u_X ⬝ᵥ (G_W⁻¹ *ᵥ u_X))`. -/
theorem det_distMatrix_enumerated_eq_weightedGramMatrix_dotProduct {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx0 : x 0 = 0)
    (hx : ∀ i, x i ∈ weightedHammingCube w) (hG : IsUnit (weightedGramMatrix w x).det) :
    (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).det =
      (-1 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) * (weightedGramMatrix w x).det *
        (normVec x ⬝ᵥ ((weightedGramMatrix w x)⁻¹ *ᵥ normVec x)) := by
  rw [det_distMatrix_enumerated_eq_fromBlocks hw hx0 hx,
    det_fromBlocks_normVec_weightedGramMatrix w x hG]
  rcases m with _ | k
  · simp [dotProduct]
  · rw [Nat.add_sub_cancel]
    have hsign : (-1 : ℝ) ^ k * -1 = (-1 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
    calc
      (-1 : ℝ) ^ k * (2 : ℝ) ^ k *
          (-(weightedGramMatrix w x).det *
            (normVec x ⬝ᵥ ((weightedGramMatrix w x)⁻¹ *ᵥ normVec x)))
        = ((-1 : ℝ) ^ k * -1) * (2 : ℝ) ^ k * (weightedGramMatrix w x).det *
            (normVec x ⬝ᵥ ((weightedGramMatrix w x)⁻¹ *ᵥ normVec x)) := by ring
      _ = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k * (weightedGramMatrix w x).det *
            (normVec x ⬝ᵥ ((weightedGramMatrix w x)⁻¹ *ᵥ normVec x)) := by rw [hsign]

/-- Inner-product form of `det_distMatrix_enumerated_eq_weightedGramMatrix_dotProduct`. -/
theorem det_distMatrix_enumerated_eq_weightedGramMatrix_inner {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx0 : x 0 = 0)
    (hx : ∀ i, x i ∈ weightedHammingCube w) (hG : IsUnit (weightedGramMatrix w x).det) :
    (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).det =
      (-1 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) * (weightedGramMatrix w x).det *
        ⟪Matrix.toEuclideanLin (weightedGramMatrix w x)⁻¹ (WithLp.toLp 2 (normVec x)),
          WithLp.toLp 2 (normVec x)⟫_ℝ := by
  rw [det_distMatrix_enumerated_eq_weightedGramMatrix_dotProduct hw hx0 hx hG,
    EuclideanSpace.inner_eq_star_dotProduct]
  congr 1

/-! ### 2. Cauchy–Binet Formulas and Weighted/Unweighted Gram Equivalences -/

/-- Cauchy–Binet Gram formula (`\label{CB-lem}`), indexed by order embeddings `Fin m ↪o Fin n`. -/
theorem det_mul_transpose_eq_sum_orderEmb {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).det = ∑ e : Fin m ↪o Fin n, (A.submatrix id e).det ^ 2 := by
  rw [Matrix.det_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hT : (Aᵀ.submatrix e id) = (A.submatrix id e)ᵀ := rfl
  rw [hT, Matrix.det_transpose, sq]

/-- Cauchy–Binet Gram formula (`\label{CB-lem}`), indexed by `Set.powersetCard (Fin n) m`. -/
theorem det_mul_transpose_eq_sum_setPowersetCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).det =
      ∑ s : Set.powersetCard (Fin n) m, (A.submatrix id (s.1.orderEmbOfFin s.2)).det ^ 2 := by
  rw [Matrix.det_mul_transpose_eq_sum_plucker_sq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TauCeti.plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

/-- Cauchy–Binet Gram formula (`\label{CB-lem}`), summed over
`(Finset.univ : Finset (Fin n)).powersetCard m`. -/
theorem det_mul_transpose_eq_sum_powersetCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).det =
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        (A.submatrix id (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2)).det ^ 2 := by
  rw [det_mul_transpose_eq_sum_setPowersetCard, sum_setPowersetCard_eq_sum_powersetCard]

/-- Cauchy–Binet formula for `weightedGramMatrix w x` (`\label{CBin}`, square-root minor form). -/
theorem det_weightedGramMatrix_eq_sum_orderEmb_invSqrt {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (weightedGramMatrix w x).det =
      ∑ e : Fin m ↪o Fin n,
        ((rowMatrix x * Matrix.diagonal (fun k ↦ (Real.sqrt (w k))⁻¹)).submatrix
          id e).det ^ 2 := by
  rw [weightedGramMatrix_eq_rowMatrix_mul_inv_sqrt_transpose hw x,
    det_mul_transpose_eq_sum_orderEmb]

/-- Cauchy–Binet formula for `weightedGramMatrix w x` (`\label{CBin}`, weighted quotient form). -/
theorem det_weightedGramMatrix_eq_sum_orderEmb {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (weightedGramMatrix w x).det =
      ∑ e : Fin m ↪o Fin n,
        ((rowMatrix x).submatrix id e).det ^ 2 / ∏ j : Fin m, w (e j) := by
  rw [det_weightedGramMatrix_eq_sum_orderEmb_invSqrt hw x]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [submatrix_invSqrt_eq_rowMatrix_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal, mul_pow,
    ← Finset.prod_pow]
  have hprod : (∏ j : Fin m, ((Real.sqrt (w (e j)))⁻¹) ^ 2) = (∏ j : Fin m, w (e j))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hw.nonneg (e j))]
  rw [hprod, div_eq_mul_inv]

/-- Cauchy–Binet formula for `weightedGramMatrix w x` (`\label{CBin}`), `powersetCard` form. -/
theorem det_weightedGramMatrix_eq_sum_powersetCard {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (weightedGramMatrix w x).det =
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        ((rowMatrix x).submatrix id
          (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2)).det ^ 2 /
          ∏ k ∈ s.1, w k := by
  rw [det_weightedGramMatrix_eq_sum_orderEmb hw x,
    ← (Set.powersetCard.ofFinEmbEquiv (n := m) (I := Fin n)).symm.sum_comp]
  rw [sum_setPowersetCard_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let s' : Set.powersetCard (Fin n) m := ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
  have he := Set.powersetCard.ofFinEmbEquiv_symm_apply s'
  have hprod := Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s' w
  rw [he] at hprod ⊢
  rw [hprod]

/-- Cauchy–Binet formula for `weightedGramMatrix w x` in terms of `unweightedRowMatrix w x`. -/
theorem det_weightedGramMatrix_eq_sum_unweighted_mul_prod {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (weightedGramMatrix w x).det =
      ∑ e : Fin m ↪o Fin n,
        ((unweightedRowMatrix w x).submatrix id e).det ^ 2 * ∏ j : Fin m, w (e j) := by
  rw [det_weightedGramMatrix_eq_sum_orderEmb hw x]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [submatrix_rowMatrix_eq_unweighted_mul_diagonal hw x e, Matrix.det_mul, Matrix.det_diagonal,
    mul_pow]
  have hne : (∏ j : Fin m, w (e j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw.ne_zero (e j)
  simp only [Function.comp_apply]
  field_simp [hne]

/-- Cauchy–Binet formula for `unweightedGramMatrix w x` (`\label{CB-lem}`). -/
theorem det_unweightedGramMatrix_eq_sum_orderEmb {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (unweightedGramMatrix w x).det =
      ∑ e : Fin m ↪o Fin n, ((unweightedRowMatrix w x).submatrix id e).det ^ 2 := by
  rw [unweightedGramMatrix_eq_mul_transpose w x, det_mul_transpose_eq_sum_orderEmb]

/-- Cauchy–Binet formula for `unweightedGramMatrix w x`, `powersetCard` form. -/
theorem det_unweightedGramMatrix_eq_sum_powersetCard {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (unweightedGramMatrix w x).det =
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        ((unweightedRowMatrix w x).submatrix id
          (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2)).det ^ 2 := by
  rw [unweightedGramMatrix_eq_mul_transpose w x, det_mul_transpose_eq_sum_powersetCard]

/-- Part (i) of `\label{hatG-lem}`: for any column selection `e : Fin m → Fin n`,
`det(B_e) = 0 ↔ det(B̂_e) = 0`. -/
theorem det_submatrix_rowMatrix_eq_zero_iff_unweighted {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) (e : Fin m → Fin n) :
    ((rowMatrix x).submatrix id e).det = 0 ↔
      ((unweightedRowMatrix w x).submatrix id e).det = 0 := by
  rw [submatrix_rowMatrix_eq_unweighted_mul_diagonal hw x e, Matrix.det_mul, Matrix.det_diagonal,
    mul_eq_zero, or_iff_left]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw.ne_zero (e j)

/-- Equivalence between vanishing of all order-embedded maximal minors and vanishing of all
`powersetCard m` maximal minors of `rowMatrix x`. -/
theorem forall_orderEmb_det_rowMatrix_eq_zero_iff_powersetCard {n m : ℕ}
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (∀ e : Fin m ↪o Fin n, ((rowMatrix x).submatrix id e).det = 0) ↔
      ∀ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        ((rowMatrix x).submatrix id
          (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2)).det = 0 := by
  refine ⟨fun h s _ ↦ h _, fun h e ↦ ?_⟩
  let s : Set.powersetCard (Fin n) m := Set.powersetCard.ofFinEmbEquiv e
  have hs : s.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩
  have hmem := h ⟨s.1, hs⟩ (Finset.mem_attach _ _)
  have heq : s.1.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2 = e := by
    have h1 := Set.powersetCard.ofFinEmbEquiv_symm_apply s
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm
  rwa [heq] at hmem

/-- Five-way equivalence (`\label{hatG-lem}` part (ii)) for singularity of the weighted Gram
matrix `G_W`. -/
theorem tfae_det_weightedGramMatrix_eq_zero {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    List.TFAE [
      (weightedGramMatrix w x).det = 0,
      (unweightedGramMatrix w x).det = 0,
      ∀ e : Fin m ↪o Fin n, ((rowMatrix x).submatrix id e).det = 0,
      ¬ LinearIndependent ℝ (fun i : Fin m ↦ x i.succ),
      ¬ LinearIndependent ℝ (fun i : Fin m ↦ unweightVec w (x i.succ))
    ] := by
  tfae_have 1 ↔ 3 := by
    rw [det_weightedGramMatrix_eq_sum_orderEmb hw x, Finset.sum_eq_zero_iff_of_nonneg]
    · simp only [Finset.mem_univ, forall_true_left, div_eq_zero_iff]
      refine forall_congr' fun e ↦ ?_
      have hne : (∏ j : Fin m, w (e j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw.ne_zero (e j)
      simp [hne]
    · intro e _
      exact div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ hw.nonneg (e j))
  tfae_have 2 ↔ 3 := by
    rw [det_unweightedGramMatrix_eq_sum_orderEmb w x, Finset.sum_eq_zero_iff_of_nonneg]
    · simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]
      exact forall_congr' fun e ↦ (det_submatrix_rowMatrix_eq_zero_iff_unweighted hw x e).symm
    · intro e _
      exact sq_nonneg _
  tfae_have 2 ↔ 5 := by
    rw [unweightedGramMatrix_eq_mul_transpose w x,
      ← linearIndependent_row_unweightedRowMatrix_iff]
    constructor
    · intro h0 hlin
      have hlt : 0 < (unweightedRowMatrix w x * (unweightedRowMatrix w x)ᵀ).det :=
        (Matrix.det_mul_transpose_pos_iff (A := unweightedRowMatrix w x)).mpr hlin
      exact hlt.ne' h0
    · intro hnot
      have hnonneg : 0 ≤ (unweightedRowMatrix w x * (unweightedRowMatrix w x)ᵀ).det :=
        Matrix.det_mul_transpose_nonneg (unweightedRowMatrix w x)
      by_contra hne
      exact hnot ((Matrix.det_mul_transpose_pos_iff (A := unweightedRowMatrix w x)).mp
        (lt_of_le_of_ne hnonneg (Ne.symm hne)))
  tfae_have 4 ↔ 5 := by
    refine not_congr ?_
    have hcomp : (fun i : Fin m ↦ unweightVec w (x i.succ)) =
        fun i : Fin m ↦ (weightEquiv hw).symm (x i.succ) := by
      ext i k
      simp
    rw [hcomp]
    exact (LinearMap.linearIndependent_iff (weightEquiv hw).symm.toLinearMap
      (weightEquiv hw).symm.ker).symm
  tfae_finish

/-! ### 3. Distance-Matrix Invertibility and Full-Dimensional Determinant -/

/-- Direct kernel construction (`\label{AI-iff-invert}`, converse direction): if
`x : Fin (m + 1) → H_W` is affinely dependent, then `det(D_X) = 0`. -/
theorem det_distMatrix_enumerated_eq_zero_of_not_affineIndependent {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : ∀ i, x i ∈ weightedHammingCube w) (hnot : ¬ AffineIndependent ℝ x) :
    (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).det = 0 := by
  let S : Set (Fin n) := {k : Fin n | x 0 k ≠ 0}
  let y : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) := coordReflect w S ∘ x
  have hy0 : y 0 = 0 := coordReflect_support_self (hx 0)
  have hy : ∀ i, y i ∈ weightedHammingCube w := fun i ↦
    (coordReflect_mem_weightedHammingCube_iff w S).mpr (hx i)
  have hnot_y : ¬ AffineIndependent ℝ y := by
    rwa [affineIndependent_coordReflect_comp_iff]
  have hnot_lin : ¬ LinearIndependent ℝ (fun j : Fin m ↦ y j.succ) := by
    rwa [linearIndependent_succ_iff_affineIndependent_of_zero hy0]
  obtain ⟨f, hf_sum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_lin
  let c : Fin (m + 1) → ℝ := Fin.cons (-∑ j : Fin m, f j) f
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hj₀
    have h := congrFun h0 j₀.succ
    simpa [c] using h
  have hmul : (Matrix.of fun i j : Fin (m + 1) ↦ dist (y i) (y j)) *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, c]
    let b : Fin (m + 1) → Fin n → ℝ := fun r k ↦ unweightVec w (y r) k
    have h0 : dist (y i) (y 0) = ∑ k : Fin n, w k * b i k := by
      rw [hy0, dist_zero_right, norm_eq_sum_of_mem_weightedHammingCube hw (hy i)]
      exact Finset.sum_congr rfl fun k _ ↦ coord_eq_mul_unweightVec hw (y i) k
    have hij : ∀ j : Fin m, dist (y i) (y j.succ) =
        ∑ k : Fin n, w k * (b i k + b j.succ k - 2 * b i k * b j.succ k) := fun j ↦ by
      rw [dist_eq_sum_weight_mul_abs_unweightVec hw]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_unweightVec_sub_coord hw (hy i) (hy j.succ) k]
    have hdep : ∀ k : Fin n, ∑ j : Fin m, w k * b j.succ k * f j = 0 := fun k ↦ by
      have hk := congrArg (fun v : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ v k) hf_sum
      rw [PiLp.zero_apply] at hk
      have hsum_k : (∑ j : Fin m, f j • y j.succ) k = ∑ j : Fin m, f j * y j.succ k := by
        change ((WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) (∑ j : Fin m, f j • y j.succ)) k =
          ∑ j : Fin m, f j * y j.succ k
        rw [map_sum]
        simp [Finset.sum_apply]
      rw [hsum_k] at hk
      have hrew : (∑ j : Fin m, w k * b j.succ k * f j) = ∑ j : Fin m, f j * y j.succ k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show w k * b j.succ k = y j.succ k from mul_unweightVec_coord hw (y j.succ) k,
          mul_comm]
      exact hrew.trans hk
    rw [h0]
    simp_rw [hij, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsplit : ∀ k : Fin n,
        (∑ j : Fin m, w k * (b i k + b j.succ k - 2 * b i k * b j.succ k) * f j) =
          w k * b i k * ∑ j : Fin m, f j +
            (1 - 2 * b i k) * ∑ j : Fin m, w k * b j.succ k * f j := fun k ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hsplit, hdep, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by ring
  have hdet_y : (Matrix.of fun i j : Fin (m + 1) ↦ dist (y i) (y j)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hmul⟩
  have hmat : (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)) =
      Matrix.of fun i j : Fin (m + 1) ↦ dist (y i) (y j) := by
    ext i j
    exact (dist_coordReflect w S (x i) (x j)).symm
  rwa [hmat]

/-- Subset form of `\label{AI-iff-invert}`: a nontrivial subset `X ⊆ H_W` is affinely independent
if and only if `det(D_X) ≠ 0`. -/
theorem affineIndependent_iff_det_distMatrix_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [DecidableEq X] [Nontrivial X] :
    AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      (Metric.distMatrix X).det ≠ 0 := by
  refine ⟨fun haff ↦ ?_, fun hne ↦ ?_⟩
  · exact isUnit_iff_ne_zero.mp
      (isStrictPNegativeType_and_isUnit_det_of_affineIndependent_set_piLp X haff).2
  · by_contra hnot
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card X = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
    let e : Fin (m + 1) ≃ X := (Fintype.equivFinOfCardEq hm).symm
    have hnot_e : ¬ AffineIndependent ℝ (fun i : Fin (m + 1) ↦ (e i).1) := by
      rw [show (fun i : Fin (m + 1) ↦ (e i).1) = Subtype.val ∘ e from rfl,
        affineIndependent_equiv e]
      exact hnot
    have hdet0 := det_distMatrix_enumerated_eq_zero_of_not_affineIndependent hw
      (fun i ↦ hX (e i).2) hnot_e
    have hsub : (Metric.distMatrix X).submatrix e e =
        Matrix.of fun i j : Fin (m + 1) ↦ dist (e i).1 (e j).1 := by
      ext i j
      simp [Matrix.submatrix_apply, Metric.distMatrix_apply, Subtype.dist_eq]
    rw [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hsub] at hne
    exact hne hdet0

/-- Unit-determinant form of `affineIndependent_iff_det_distMatrix_ne_zero`. -/
theorem affineIndependent_iff_isUnit_det_distMatrix {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [DecidableEq X] [Nontrivial X] :
    AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      IsUnit (Metric.distMatrix X).det :=
  (affineIndependent_iff_det_distMatrix_ne_zero hw hX).trans isUnit_iff_ne_zero.symm

/-- Enumerated form of `\label{AI-iff-invert}`: for `1 ≤ m` and `x : Fin (m + 1) → H_W`,
`x` is affinely independent if and only if `det((dist (x i) (x j))_{i,j}) ≠ 0`. -/
theorem affineIndependent_iff_det_distMatrix_enumerated_ne_zero {n m : ℕ} (hm : 1 ≤ m)
    {w : Fin n → ℝ} (hw : IsPosWeight w) {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : ∀ i, x i ∈ weightedHammingCube w) :
    AffineIndependent ℝ x ↔ (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).det ≠ 0 := by
  refine ⟨fun haff ↦ ?_, fun hne ↦ ?_⟩
  · let X := Set.range x
    have hX : X ⊆ weightedHammingCube w := by
      rintro _ ⟨i, rfl⟩
      exact hx i
    let _ : Fintype X := Fintype.ofFinite X
    let _ : DecidableEq X := Classical.decEq X
    have hinj : Function.Injective x := haff.injective
    let e : Fin (m + 1) ≃ X := Equiv.ofInjective x hinj
    have _ : Nontrivial X := ⟨⟨e 0, e 1, fun h ↦ by
      have h01 : (0 : Fin (m + 1)) = 1 := e.injective h
      rcases m with _ | k
      · omega
      · exact Fin.zero_ne_one h01⟩⟩
    have haff' : AffineIndependent ℝ (Subtype.val ∘ e) := haff
    have haff_X : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
      (affineIndependent_equiv e).mp haff'
    have hne_X := (affineIndependent_iff_det_distMatrix_ne_zero hw hX).mp haff_X
    have hsub : (Metric.distMatrix X).submatrix e e =
        Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j) := by
      ext i j
      simp only [Matrix.submatrix_apply, Metric.distMatrix_apply, Subtype.dist_eq,
        Matrix.of_apply]
      rfl
    rwa [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hsub] at hne_X
  · by_contra hnot
    exact hne (det_distMatrix_enumerated_eq_zero_of_not_affineIndependent hw hx hnot)

/-- Full-dimensional determinant formula (`\label{detDX-full-dim}`): for `x 0 = 0` and an
affinely independent `(n + 1)`-tuple `x : Fin (n + 1) → H_W`,
`det(D_X) = (-1)^n * 2^(n - 1) * (∏ k, w k) * (∑ k, w k) * det(B̂)^2`. -/
theorem det_distMatrix_full_dim {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx0 : x 0 = 0)
    (hx : ∀ i, x i ∈ weightedHammingCube w) (haff : AffineIndependent ℝ x) :
    (Matrix.of fun i j : Fin (n + 1) ↦ dist (x i) (x j)).det =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) * (∏ k : Fin n, w k) * (∑ k : Fin n, w k) *
        (unweightedRowMatrix w x).det ^ 2 := by
  rcases n with _ | k
  · simp
  · have hlin : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ x i.succ) :=
      (linearIndependent_succ_iff_affineIndependent_of_zero hx0).mpr haff
    have hG_ne : (weightedGramMatrix w x).det ≠ 0 := by
      have htfae := tfae_det_weightedGramMatrix_eq_zero hw x
      exact mt (htfae.out 1 4).mp (not_not.mpr hlin)
    have hG_unit : IsUnit (weightedGramMatrix w x).det := isUnit_iff_ne_zero.mpr hG_ne
    have hG_det : (weightedGramMatrix w x).det =
        (∏ j : Fin (k + 1), w j) * (unweightedRowMatrix w x).det ^ 2 := by
      rw [weightedGramMatrix_eq_unweightedRowMatrix_mul_diagonal_mul_transpose hw x,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
      ring
    have hB_det : (rowMatrix x).det = (unweightedRowMatrix w x).det * ∏ j : Fin (k + 1), w j := by
      rw [rowMatrix_eq_unweightedRowMatrix_mul_diagonal hw x, Matrix.det_mul, Matrix.det_diagonal]
    have hBhat_ne : (unweightedRowMatrix w x).det ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hG_det
      exact hG_ne hG_det
    have hB_unit : IsUnit (rowMatrix x).det := by
      rw [isUnit_iff_ne_zero, hB_det]
      exact mul_ne_zero hBhat_ne hw.prod_ne_zero
    have hBT_unit : IsUnit (rowMatrix x)ᵀ.det := by
      rwa [Matrix.det_transpose]
    let Dinv : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.diagonal (fun j ↦ (w j)⁻¹)
    let Dw : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.diagonal w
    have hDinv_Dw : Dinv *ᵥ (Dw *ᵥ (1 : Fin (k + 1) → ℝ)) = (1 : Fin (k + 1) → ℝ) := by
      ext j
      simp [Dinv, Dw, Matrix.mulVec_diagonal, hw.ne_zero j]
    let v : Fin (k + 1) → ℝ := (rowMatrix x)ᵀ⁻¹ *ᵥ (Dw *ᵥ (1 : Fin (k + 1) → ℝ))
    have hGv : weightedGramMatrix w x *ᵥ v = normVec x := by
      rw [weightedGramMatrix_eq_rowMatrix_mul_diagonal_inv_mul_transpose w x,
        normVec_eq_rowMatrix_mulVec_one hw hx]
      change (rowMatrix x * Dinv * (rowMatrix x)ᵀ) *ᵥ ((rowMatrix x)ᵀ⁻¹ *ᵥ (Dw *ᵥ 1)) =
        rowMatrix x *ᵥ 1
      calc
        (rowMatrix x * Dinv * (rowMatrix x)ᵀ) *ᵥ ((rowMatrix x)ᵀ⁻¹ *ᵥ (Dw *ᵥ 1))
          = (rowMatrix x * Dinv) *ᵥ ((rowMatrix x)ᵀ *ᵥ ((rowMatrix x)ᵀ⁻¹ *ᵥ (Dw *ᵥ 1))) :=
              (Matrix.mulVec_mulVec _ (rowMatrix x * Dinv) (rowMatrix x)ᵀ).symm
        _ = (rowMatrix x * Dinv) *ᵥ (((rowMatrix x)ᵀ * (rowMatrix x)ᵀ⁻¹) *ᵥ (Dw *ᵥ 1)) := by
              congr 1; rw [Matrix.mulVec_mulVec]
        _ = (rowMatrix x * Dinv) *ᵥ (Dw *ᵥ 1) := by
              rw [Matrix.mul_nonsing_inv (rowMatrix x)ᵀ hBT_unit, Matrix.one_mulVec]
        _ = rowMatrix x *ᵥ (Dinv *ᵥ (Dw *ᵥ 1)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = rowMatrix x *ᵥ 1 := by rw [hDinv_Dw]
    have hinv_u : (weightedGramMatrix w x)⁻¹ *ᵥ normVec x = v := by
      rw [← hGv, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul (weightedGramMatrix w x) hG_unit, Matrix.one_mulVec]
    have hquad : normVec x ⬝ᵥ ((weightedGramMatrix w x)⁻¹ *ᵥ normVec x) =
        ∑ j : Fin (k + 1), w j := by
      rw [hinv_u, normVec_eq_rowMatrix_mulVec_one hw hx, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (rowMatrix x)ᵀ hBT_unit, Matrix.one_mulVec]
      simp [Dw, dotProduct, Matrix.mulVec_diagonal]
    rw [det_distMatrix_enumerated_eq_weightedGramMatrix_dotProduct hw hx0 hx hG_unit, hG_det,
      hquad]
    ring

/-- Coordinate-difference version of `\label{detDX-full-dim}` without requiring `x 0 = 0`. -/
theorem det_distMatrix_full_dim_enumerated {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : ∀ i, x i ∈ weightedHammingCube w)
    (haff : AffineIndependent ℝ x) :
    (Matrix.of fun i j : Fin (n + 1) ↦ dist (x i) (x j)).det =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) * (∏ k : Fin n, w k) * (∑ k : Fin n, w k) *
        (Matrix.of fun i k : Fin n ↦ (w k)⁻¹ * (x i.succ k - x 0 k)).det ^ 2 := by
  let S : Set (Fin n) := {k : Fin n | x 0 k ≠ 0}
  let y : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) := coordReflect w S ∘ x
  have hy0 : y 0 = 0 := coordReflect_support_self (hx 0)
  have hy : ∀ i, y i ∈ weightedHammingCube w := fun i ↦
    (coordReflect_mem_weightedHammingCube_iff w S).mpr (hx i)
  have haff_y : AffineIndependent ℝ y := (affineIndependent_coordReflect_comp_iff w S x).mpr haff
  have hfull := det_distMatrix_full_dim hw hy0 hy haff_y
  have hD : (Matrix.of fun i j : Fin (n + 1) ↦ dist (x i) (x j)) =
      Matrix.of fun i j : Fin (n + 1) ↦ dist (y i) (y j) := by
    ext i j
    exact (dist_coordReflect w S (x i) (x j)).symm
  let Bdiff : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k : Fin n ↦ (w k)⁻¹ * (x i.succ k - x 0 k)
  let Dsgn : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun k : Fin n ↦ if k ∈ S then (-1 : ℝ) else 1)
  have hBy : unweightedRowMatrix w y = Bdiff * Dsgn := by
    ext i k
    rw [unweightedRowMatrix_apply, unweightVec_apply, Matrix.mul_diagonal]
    by_cases hk : k ∈ S
    · have hx0k : x 0 k = w k := (mem_weightedHammingCube.mp (hx 0) k).resolve_left hk
      simp only [y, Function.comp_apply, coordReflect_apply_of_mem w (x i.succ) hk, hk,
        ↓reduceIte, Bdiff, Matrix.of_apply, hx0k]
      ring
    · have hx0k : x 0 k = 0 := not_ne_iff.mp hk
      simp only [y, Function.comp_apply, coordReflect_apply_of_notMem w (x i.succ) hk, hk,
        ↓reduceIte, Bdiff, Matrix.of_apply, hx0k, sub_zero, mul_one]
  have hsq : (unweightedRowMatrix w y).det ^ 2 = Bdiff.det ^ 2 := by
    rw [hBy, Matrix.det_mul, mul_pow, Matrix.det_diagonal, ← Finset.prod_pow]
    have h1 : (∏ k : Fin n, (if k ∈ S then (-1 : ℝ) else 1) ^ 2) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by split_ifs <;> norm_num
    rw [h1, mul_one]
  rw [hD, hfull, hsq]

/-- Subset version of `\label{detDX-full-dim}` for `Metric.distMatrix X` with enumeration
`e : Fin (n + 1) ≃ X` sending `0` to `0`. -/
theorem det_distMatrix_full_dim_set {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    (e : Fin (n + 1) ≃ X) (he0 : (e 0).1 = 0)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    (Metric.distMatrix X).det =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) * (∏ k : Fin n, w k) * (∑ k : Fin n, w k) *
        (unweightedRowMatrix w fun i ↦ (e i).1).det ^ 2 := by
  have hsub : (Metric.distMatrix X).submatrix e e =
      Matrix.of fun i j : Fin (n + 1) ↦ dist (e i).1 (e j).1 := by
    ext i j
    simp [Matrix.submatrix_apply, Metric.distMatrix_apply, Subtype.dist_eq]
  rw [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hsub]
  exact det_distMatrix_full_dim hw he0 (fun i ↦ hX (e i).2) ((affineIndependent_equiv e).mpr haff)

/-- General subset version of `\label{detDX-full-dim}` for `Metric.distMatrix X` without
requiring `(e 0).1 = 0`. -/
theorem det_distMatrix_full_dim_set_general {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    (e : Fin (n + 1) ≃ X)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    (Metric.distMatrix X).det =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) * (∏ k : Fin n, w k) * (∑ k : Fin n, w k) *
        (Matrix.of fun i k : Fin n ↦ (w k)⁻¹ * ((e i.succ).1 k - (e 0).1 k)).det ^ 2 := by
  have hsub : (Metric.distMatrix X).submatrix e e =
      Matrix.of fun i j : Fin (n + 1) ↦ dist (e i).1 (e j).1 := by
    ext i j
    simp [Matrix.submatrix_apply, Metric.distMatrix_apply, Subtype.dist_eq]
  rw [← Matrix.det_submatrix_equiv_self e (Metric.distMatrix X), hsub]
  exact det_distMatrix_full_dim_enumerated hw (fun i ↦ hX (e i).2)
    ((affineIndependent_equiv e).mpr haff)

/-! ### 4. Strict `1`-Negative Type and Main Omnibus Equivalence -/

/-- Weighted Murugan theorem (`\label{Mur-plus}`): any nontrivial subset `X ⊆ H_W` has strict
`1`-negative type if and only if it is affinely independent (using finiteness of `H_W`). -/
theorem isStrictPNegativeType_one_iff_affineIndependent {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    [Nontrivial X] :
    Metric.IsStrictPNegativeType 1 X ↔
      AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  have _ : Finite X := (finite_of_subset_weightedHammingCube hX).to_subtype
  let _ : Fintype X := Fintype.ofFinite X
  let _ : DecidableEq X := Classical.decEq X
  exact (isUnit_det_distMatrix_iff_isStrictPNegativeType_set_piLp X).symm.trans
    (affineIndependent_iff_isUnit_det_distMatrix hw hX).symm

/-- Unweighted Murugan theorem: a nontrivial subset `X ⊆ H_n` has strict `1`-negative type if and
only if it is affinely independent. -/
theorem isStrictPNegativeType_one_iff_affineIndependent_hammingCube {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCube n) [Nontrivial X] :
    Metric.IsStrictPNegativeType 1 X ↔
      AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  rw [hammingCube_def] at hX
  exact isStrictPNegativeType_one_iff_affineIndependent (isPosWeight_one n) hX

/-- Main omnibus theorem (`\label{omnibus}`): for any nontrivial subset `X` of a weighted Hamming
cube `H_W`, the seven structural and metric-hierarchy properties are all equivalent. -/
theorem tfae_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [DecidableEq X] [Nontrivial X] :
    List.TFAE [
      AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)),
      IsUnit (Metric.distMatrix X).det,
      Metric.IsStrictPNegativeType 1 X,
      (1 : ℝ≥0∞) < Metric.supremalPNegativeType X,
      (1 : ℝ≥0∞) < Metric.maximalGeneralizedRoundness X,
      0 < Metric.pNegativeTypeGap 1 X,
      ¬ Metric.HasNontrivialPolygonalEquality 1 X
    ] := by
  have hnt : Metric.IsPNegativeType 1 X := isPNegativeType_one_subset_piLp X
  tfae_have 1 ↔ 2 := affineIndependent_iff_isUnit_det_distMatrix hw hX
  tfae_have 2 ↔ 3 := isUnit_det_distMatrix_iff_isStrictPNegativeType_set_piLp X
  tfae_have 3 ↔ 4 := by
    simpa only [ENNReal.ofReal_one] using
      Metric.isStrictPNegativeType_iff_lt_supremalPNegativeType (X := X) zero_le_one
  tfae_have 4 ↔ 5 := by
    rw [Metric.maximalGeneralizedRoundness_eq_supremalPNegativeType]
  tfae_have 3 ↔ 6 := (Metric.pNegativeTypeGap_pos_iff_isStrictPNegativeType hnt).symm
  tfae_have 3 ↔ 7 := strictPNegativeType_iff_not_hasNontrivialPolygonalEquality
  tfae_finish

/-- `Finset` version of the main omnibus theorem (`\label{omnibus}`). -/
theorem tfae_weightedHammingCube_finset {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {s : Finset (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hs : (s : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) ⊆
      weightedHammingCube w) [Nontrivial s] :
    List.TFAE [
      AffineIndependent ℝ (Subtype.val : s → PiLp 1 (fun _ : Fin n ↦ ℝ)),
      IsUnit (Metric.distMatrix s).det,
      Metric.IsStrictPNegativeType 1 s,
      (1 : ℝ≥0∞) < Metric.supremalPNegativeType s,
      (1 : ℝ≥0∞) < Metric.maximalGeneralizedRoundness s,
      0 < Metric.pNegativeTypeGap 1 s,
      ¬ Metric.HasNontrivialPolygonalEquality 1 s
    ] :=
  tfae_weightedHammingCube hw hs

end Papers.arxiv_2404_06684
