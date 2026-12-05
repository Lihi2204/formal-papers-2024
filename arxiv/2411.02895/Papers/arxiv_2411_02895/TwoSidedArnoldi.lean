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
public import Papers.arxiv_2411_02895.ArnoldiEquivalence

/-!
# Two-Sided Arnoldi Equivalence for Augmented and Projected Pencils (Theorem 3.2)

Formalizes **Theorem 3.2** (Section 3, lines 848--902) of Meerbergen & Wang (`arXiv:2411.02895`):
the two-sided shift-and-invert Arnoldi projection matrices
$\widehat{A}^{(A)} = W_m^* A^{(A)} V_m$, $\widehat{B}^{(A)} = W_m^* B^{(A)} V_m$, and
Ritz triplets $(V_m \hat{x}, W_m \hat{y}, \lambda)$ agree with those of the projected pencil
$A^{(P)} - \lambda B^{(P)}$ when starting vectors are chosen as in Theorem 3.1.

## Main declarations

* `conjTranspose_mul_augmentedB_mul`, `conjTranspose_mul_augmentedA_mul`,
  `conjTranspose_mul_evalPencil_augmented_mul`: block projection identities for $A^{(A)}$,
  $B^{(A)}$, and $A^{(A)} - \lambda B^{(A)}$.
* `two_sided_arnoldi_proj_of_subspace_orth`: **Theorem 3.2(a)**, subspace-orthogonality
  form (`\eqref{eq:innerproductAGEP}` / lines 867--901).
* `ritz_triplet_augmented_to_projected`: Ritz triplet projection and Galerkin residual identity.
* `conjTranspose_augmentedA`, `conjTranspose_augmentedB`, `conjTranspose_projectedA`,
  `conjTranspose_projectedB`: adjoint pencil identities.
* `two_sided_arnoldi_augmented_eq_projected`: **Theorem 3.2(b)**, end-to-end constructive
  two-sided `augArnoldiWeight`-MGS Arnoldi equivalence.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 3,
  two-sided Arnoldi algorithm and Theorem 3.2 (lines 848--902).

## Formalization Notes

* Erratum 3 (`README.md#formalization-notes`): the constructive two-sided Arnoldi equivalence
  `two_sided_arnoldi_augmented_eq_projected` requires both $F_\perp^* F_\perp = I_q$ and
  $G_\perp^* G_\perp = I_q$ (and non-breakdown / projection assumptions).
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

private lemma matrix_eq_fromRows {n p c 𝕜 : Type*} (V : Matrix (n ⊕ p) c 𝕜) :
    V = fromRows (Matrix.of fun (i : n) (j : c) ↦ V (Sum.inl i) j)
      (Matrix.of fun (i : p) (j : c) ↦ V (Sum.inr i) j) := by
  ext i j; rcases i with i | i <;> rfl

section TwoSidedArnoldiEquivalence

section ProjectionCore

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q] [RCLike 𝕜]

omit [Fintype p] in
private lemma conjTranspose_mul_eq_zero_of_perp {M : Matrix n p 𝕜} {M_perp : Matrix n q 𝕜}
    (hperp : M_perpᴴ * M = 0) {k : Type*} (X : Matrix q k 𝕜) : Mᴴ * (M_perp * X) = 0 := by
  have hMp : Mᴴ * M_perp = 0 := by
    calc Mᴴ * M_perp = (M_perpᴴ * M)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hperp]; simp
  rw [← Matrix.mul_assoc, hMp, Matrix.zero_mul]

/-- **Theorem 3.2(a), $B$-projection**:
$W_m^* B^{(A)} V_m = W_P^* B^{(P)} V_P$. -/
theorem conjTranspose_mul_augmentedB_mul {k l : Type*}
    (B : Matrix n n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (V_P : Matrix q k 𝕜) (W_P : Matrix q l 𝕜) (V₂ : Matrix p k 𝕜) (W₂ : Matrix p l 𝕜) :
    (fromRows (G_perp * W_P) W₂)ᴴ * augmentedB B * fromRows (F_perp * V_P) V₂ =
      W_Pᴴ * projectedB B F_perp G_perp * V_P := by
  rw [augmentedB_def, projectedB_def, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, add_zero]
  rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Theorem 3.2(a), $A$-projection**: under $F_\perp^* F = 0$ and $G_\perp^* G = 0$,
$W_m^* A^{(A)} V_m = W_P^* A^{(P)} V_P$. -/
theorem conjTranspose_mul_augmentedA_mul {k l : Type*}
    (A : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (V_P : Matrix q k 𝕜) (W_P : Matrix q l 𝕜) (V₂ : Matrix p k 𝕜) (W₂ : Matrix p l 𝕜) :
    (fromRows (G_perp * W_P) W₂)ᴴ * augmentedA A F G * fromRows (F_perp * V_P) V₂ =
      W_Pᴴ * projectedA A F_perp G_perp * V_P := by
  have hFV : Fᴴ * (F_perp * V_P) = 0 := conjTranspose_mul_eq_zero_of_perp hFperp V_P
  have hWG : (G_perp * W_P)ᴴ * G = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hGperp, Matrix.mul_zero]
  rw [augmentedA_def, projectedA_def, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, add_zero]
  rw [fromCols_mul_fromRows, hFV, Matrix.mul_zero, add_zero, Matrix.mul_add,
    ← Matrix.mul_assoc _ G V₂, hWG, Matrix.zero_mul, add_zero]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Theorem 3.2(a), pencil projection**:
$W_m^* (A^{(A)} - \lambda B^{(A)}) V_m = W_P^* (A^{(P)} - \lambda B^{(P)}) V_P$. -/
theorem conjTranspose_mul_evalPencil_augmented_mul {k l : Type*}
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (V_P : Matrix q k 𝕜) (W_P : Matrix q l 𝕜) (V₂ : Matrix p k 𝕜) (W₂ : Matrix p l 𝕜) (lam : 𝕜) :
    (fromRows (G_perp * W_P) W₂)ᴴ * evalPencil (augmentedA A F G) (augmentedB B) lam *
        fromRows (F_perp * V_P) V₂ =
      W_Pᴴ * evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam * V_P := by
  rw [mul_evalPencil_mul, mul_evalPencil_mul,
    conjTranspose_mul_augmentedA_mul A F G F_perp G_perp hFperp hGperp V_P W_P V₂ W₂,
    conjTranspose_mul_augmentedB_mul B F_perp G_perp V_P W_P V₂ W₂]

/-- **Theorem 3.2(a), subspace-orthogonality form** (lines 867--901). -/
theorem two_sided_arnoldi_proj_of_subspace_orth {k l : Type*} [DecidableEq p]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (V_m : Matrix (n ⊕ p) k 𝕜) (W_m : Matrix (n ⊕ p) l 𝕜)
    (hV : fromBlocks (F_perp * F_perpᴴ) 0 0 (1 : Matrix p p 𝕜) * V_m = V_m)
    (hW : fromBlocks (G_perp * G_perpᴴ) 0 0 (1 : Matrix p p 𝕜) * W_m = W_m) :
    let V_P : Matrix q k 𝕜 := F_perpᴴ * Matrix.of fun i j ↦ V_m (Sum.inl i) j
    let W_P : Matrix q l 𝕜 := G_perpᴴ * Matrix.of fun i j ↦ W_m (Sum.inl i) j
    W_mᴴ * augmentedB B * V_m = W_Pᴴ * projectedB B F_perp G_perp * V_P ∧
      W_mᴴ * augmentedA A F G * V_m = W_Pᴴ * projectedA A F_perp G_perp * V_P := by
  dsimp only
  set V₁ : Matrix n k 𝕜 := Matrix.of fun i j ↦ V_m (Sum.inl i) j
  set V₂ : Matrix p k 𝕜 := Matrix.of fun i j ↦ V_m (Sum.inr i) j
  set W₁ : Matrix n l 𝕜 := Matrix.of fun i j ↦ W_m (Sum.inl i) j
  set W₂ : Matrix p l 𝕜 := Matrix.of fun i j ↦ W_m (Sum.inr i) j
  have hVm : V_m = fromRows (F_perp * (F_perpᴴ * V₁)) V₂ := by
    have hm := hV
    conv_lhs at hm => rw [matrix_eq_fromRows V_m, fromBlocks_mul_fromRows]
    have hV1 : (F_perp * F_perpᴴ) * V₁ = V₁ := by
      ext i j; simpa [V₁, fromRows_apply_inl, Matrix.zero_mul] using
        congr_fun (congr_fun hm (Sum.inl i)) j
    rw [← Matrix.mul_assoc, hV1]; exact matrix_eq_fromRows V_m
  have hWm : W_m = fromRows (G_perp * (G_perpᴴ * W₁)) W₂ := by
    have hm := hW
    conv_lhs at hm => rw [matrix_eq_fromRows W_m, fromBlocks_mul_fromRows]
    have hW1 : (G_perp * G_perpᴴ) * W₁ = W₁ := by
      ext i j; simpa [W₁, fromRows_apply_inl, Matrix.zero_mul] using
        congr_fun (congr_fun hm (Sum.inl i)) j
    rw [← Matrix.mul_assoc, hW1]; exact matrix_eq_fromRows W_m
  rw [hVm, hWm]
  exact ⟨conjTranspose_mul_augmentedB_mul B F_perp G_perp _ _ V₂ W₂,
    conjTranspose_mul_augmentedA_mul A F G F_perp G_perp hFperp hGperp _ _ V₂ W₂⟩

/-- Ritz triplet projection (two-sided Arnoldi step 4, line 858). -/
theorem ritz_triplet_augmented_to_projected {k l : Type*} [Fintype k] [Fintype l] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hFp_orth : F_perpᴴ * F_perp = 1) (hGp_orth : G_perpᴴ * G_perp = 1)
    (V_P : Matrix q k 𝕜) (W_P : Matrix q l 𝕜) (V₂ : Matrix p k 𝕜) (W₂ : Matrix p l 𝕜)
    {lam : 𝕜} {x_hat : k → 𝕜} {y_hat : l → 𝕜}
    (hx : IsRightEigenvector (W_Pᴴ * projectedA A F_perp G_perp * V_P)
      (W_Pᴴ * projectedB B F_perp G_perp * V_P) lam x_hat)
    (hy : IsLeftEigenvector (W_Pᴴ * projectedA A F_perp G_perp * V_P)
      (W_Pᴴ * projectedB B F_perp G_perp * V_P) lam y_hat) :
    let V_m := fromRows (F_perp * V_P) V₂
    let W_m := fromRows (G_perp * W_P) W₂
    let x_A := V_m *ᵥ x_hat
    let y_A := W_m *ᵥ y_hat
    let x_P := V_P *ᵥ x_hat
    let y_P := W_P *ᵥ y_hat
    (x_A ∘ Sum.inl = F_perp *ᵥ x_P ∧ F_perpᴴ *ᵥ (x_A ∘ Sum.inl) = x_P ∧ Fᴴ *ᵥ (x_A ∘ Sum.inl) = 0) ∧
      (y_A ∘ Sum.inl = G_perp *ᵥ y_P ∧ G_perpᴴ *ᵥ (y_A ∘ Sum.inl) = y_P ∧
        Gᴴ *ᵥ (y_A ∘ Sum.inl) = 0) ∧
      W_mᴴ *ᵥ (evalPencil (augmentedA A F G) (augmentedB B) lam *ᵥ x_A) = 0 ∧
      V_mᴴ *ᵥ ((evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ *ᵥ y_A) = 0 := by
  dsimp only
  set V_m := fromRows (F_perp * V_P) V₂
  set W_m := fromRows (G_perp * W_P) W₂
  have hx_inl : (V_m *ᵥ x_hat) ∘ Sum.inl = F_perp *ᵥ (V_P *ᵥ x_hat) := by
    ext i; simp [V_m, Matrix.fromRows_mulVec, Matrix.mulVec_mulVec]
  have hy_inl : (W_m *ᵥ y_hat) ∘ Sum.inl = G_perp *ᵥ (W_P *ᵥ y_hat) := by
    ext i; simp [W_m, Matrix.fromRows_mulVec, Matrix.mulVec_mulVec]
  have hx_proj : F_perpᴴ *ᵥ ((V_m *ᵥ x_hat) ∘ Sum.inl) = V_P *ᵥ x_hat := by
    rw [hx_inl, Matrix.mulVec_mulVec, hFp_orth, Matrix.one_mulVec]
  have hy_proj : G_perpᴴ *ᵥ ((W_m *ᵥ y_hat) ∘ Sum.inl) = W_P *ᵥ y_hat := by
    rw [hy_inl, Matrix.mulVec_mulVec, hGp_orth, Matrix.one_mulVec]
  have hFFp : Fᴴ * F_perp = 0 := by
    calc Fᴴ * F_perp = (F_perpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFperp]; simp
  have hGGp : Gᴴ * G_perp = 0 := by
    calc Gᴴ * G_perp = (G_perpᴴ * G)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hGperp]; simp
  have hFx : Fᴴ *ᵥ ((V_m *ᵥ x_hat) ∘ Sum.inl) = 0 := by
    rw [hx_inl, Matrix.mulVec_mulVec, hFFp, Matrix.zero_mulVec]
  have hGy : Gᴴ *ᵥ ((W_m *ᵥ y_hat) ∘ Sum.inl) = 0 := by
    rw [hy_inl, Matrix.mulVec_mulVec, hGGp, Matrix.zero_mulVec]
  have hproj_pencil := conjTranspose_mul_evalPencil_augmented_mul A B F G F_perp G_perp
    hFperp hGperp V_P W_P V₂ W₂ lam
  have hgal_x :
      W_mᴴ *ᵥ (evalPencil (augmentedA A F G) (augmentedB B) lam *ᵥ (V_m *ᵥ x_hat)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    dsimp only [W_m, V_m]
    rw [hproj_pencil, mul_evalPencil_mul]
    exact hx.2
  have hgal_y : V_mᴴ *ᵥ ((evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ *ᵥ
      (W_m *ᵥ y_hat)) = 0 := by
    have hconj : V_mᴴ * (evalPencil (augmentedA A F G) (augmentedB B) lam)ᴴ * W_m =
        (W_mᴴ * evalPencil (augmentedA A F G) (augmentedB B) lam * V_m)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
    dsimp only [W_m, V_m]
    rw [hproj_pencil, mul_evalPencil_mul]
    exact hy.2
  exact ⟨⟨hx_inl, hx_proj, hFx⟩, ⟨hy_inl, hy_proj, hGy⟩, hgal_x, hgal_y⟩

end ProjectionCore

section ConstructiveTwoSided

variable {n p q 𝕜 : Type*} [RCLike 𝕜]

@[simp] theorem conjTranspose_augmentedA (A : Matrix n n 𝕜) (F G : Matrix n p 𝕜) :
    (augmentedA A F G)ᴴ = augmentedA Aᴴ G F := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [augmentedA_def]

@[simp] theorem conjTranspose_augmentedB (B : Matrix n n 𝕜) :
    (augmentedB (p := p) (q := p) B)ᴴ = augmentedB Bᴴ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [augmentedB_def]

@[simp] theorem conjTranspose_projectedA [Fintype n]
    (A : Matrix n n 𝕜) (F_perp G_perp : Matrix n q 𝕜) :
    (projectedA A F_perp G_perp)ᴴ = projectedA Aᴴ G_perp F_perp := by
  rw [projectedA_def, projectedA_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

@[simp] theorem conjTranspose_projectedB [Fintype n]
    (B : Matrix n n 𝕜) (F_perp G_perp : Matrix n q 𝕜) :
    (projectedB B F_perp G_perp)ᴴ = projectedB Bᴴ G_perp F_perp := by
  rw [projectedB_def, projectedB_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma isUnit_evalPencil_projected_conjTranspose [Fintype n] [Fintype q]
    [DecidableEq q] (A B : Matrix n n 𝕜) (F_perp G_perp : Matrix n q 𝕜) (σ : 𝕜)
    (hproj : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)) :
    IsUnit
      (evalPencil (projectedA Aᴴ G_perp F_perp) (projectedB Bᴴ G_perp F_perp) (star σ)) := by
  have hconj : evalPencil (projectedA Aᴴ G_perp F_perp) (projectedB Bᴴ G_perp F_perp) (star σ) =
      (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)ᴴ := by
    rw [evalPencil_conjTranspose, conjTranspose_projectedA, conjTranspose_projectedB]
  rw [hconj, Matrix.isUnit_conjTranspose]; exact hproj

/-- **Theorem 3.2(b), end-to-end constructive two-sided Arnoldi equivalence**: under Section 2's
standing hypotheses (`[F, F_perp]` and `[G, G_perp]` square and full rank,
`F_dag * F = G_dag * G = 1`, `F_perpᴴ * F = 0`, `G_perpᴴ * G = 0`), shift invertibility of `PGEP`,
and column orthonormality `F_perpᴴ * F_perp = 1` and `G_perpᴴ * G_perp = 1` (see Erratum 3),
running `augArnoldiWeight`-MGS Arnoldi on $S^{(A)}$ for $V_m$ and on $S^{(A)*}$ for $W_m$ yields
the exact same projected pencil $\widehat{A}^{(A)} - \lambda \widehat{B}^{(A)}$ as two-sided
Euclidean Arnoldi on $S^{(P)}$. -/
theorem two_sided_arnoldi_augmented_eq_projected [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (σ : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1) (hGp_orth : G_perpᴴ * G_perp = 1)
    (v₁ w₁ : EuclideanSpace 𝕜 q) (v₂ w₂ : p → 𝕜) (m k : ℕ) :
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
    let S_A_conj := shiftAndInvert (augmentedA A F G)ᴴ (augmentedB B)ᴴ (star σ)
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let S_P_conj := shiftAndInvert
      (projectedA A F_perp G_perp)ᴴ (projectedB B F_perp G_perp)ᴴ (star σ)
    let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    let w₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (G_perp *ᵥ w₁.ofLp) w₂)
    let V_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A v₁_aug m
    let W_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A_conj w₁_aug k
    let V_P := arnoldiQ S_P v₁ m
    let W_P := arnoldiQ S_P_conj w₁ k
    W_Aᴴ * augmentedA A F G * V_A = W_Pᴴ * projectedA A F_perp G_perp * V_P ∧
      W_Aᴴ * augmentedB B * V_A = W_Pᴴ * projectedB B F_perp G_perp * V_P ∧
      ∀ lam : 𝕜, W_Aᴴ * evalPencil (augmentedA A F G) (augmentedB B) lam * V_A =
        W_Pᴴ * evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam * V_P := by
  dsimp only
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF_unit, hGG_unit, _, _, _, _, hL_unit, hFL_unit⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  set S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
  set S_A_conj := shiftAndInvert (augmentedA A F G)ᴴ (augmentedB B)ᴴ (star σ)
  set S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
  set S_P_conj := shiftAndInvert
    (projectedA A F_perp G_perp)ᴴ (projectedB B F_perp G_perp)ᴴ (star σ)
  set v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
  set w₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (G_perp *ᵥ w₁.ofLp) w₂)
  set V_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A v₁_aug m
  set W_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A_conj w₁_aug k
  set V_P := arnoldiQ S_P v₁ m
  set W_P := arnoldiQ S_P_conj w₁ k
  have hproj_conj := isUnit_evalPencil_projected_conjTranspose A B F_perp G_perp σ hproj_unit
  have hV_top := (arnoldi_augmented_projected_equiv_of_steps A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂ m).1
  have hW_top : Matrix.of (fun (i : n) (j : Fin k) ↦ W_A (Sum.inl i) j) = G_perp * W_P := by
    have h := (arnoldi_augmented_projected_equiv_of_steps Aᴴ Bᴴ G F F_dag G_perp F_perp eN
      (star σ) hFdag hFperp hGperp hFL_unit hGG_unit hproj_conj hGp_orth w₁ w₂ k).1
    rw [← conjTranspose_augmentedA, ← conjTranspose_augmentedB, ← conjTranspose_projectedA,
      ← conjTranspose_projectedB] at h
    exact h
  have hVA_split : V_A = fromRows (F_perp * V_P) (Matrix.of fun i j ↦ V_A (Sum.inr i) j) := by
    rw [← hV_top]; exact matrix_eq_fromRows V_A
  have hWA_split : W_A = fromRows (G_perp * W_P) (Matrix.of fun i j ↦ W_A (Sum.inr i) j) := by
    rw [← hW_top]; exact matrix_eq_fromRows W_A
  rw [hVA_split, hWA_split]
  exact ⟨conjTranspose_mul_augmentedA_mul A F G F_perp G_perp hFperp hGperp V_P W_P _ _,
    conjTranspose_mul_augmentedB_mul B F_perp G_perp V_P W_P _ _,
    fun lam ↦ conjTranspose_mul_evalPencil_augmented_mul A B F G F_perp G_perp hFperp hGperp
      V_P W_P _ _ lam⟩

end ConstructiveTwoSided

end TwoSidedArnoldiEquivalence

end Papers.arxiv_2411_02895
