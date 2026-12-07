module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v2), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00436.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block Matrix Inversion and Boundedness of KKT Directions (`arxiv-2406.00436`)

This module formalizes Lemmas 4.6, 4.7 (with two sign corrections in the explicit inverse of the
Schur block `H(v)`), and 4.8 of Yaguang Yang's arc-search interior-point paper under standard Lean
axioms.

## Main declarations

- `isUnit_fromBlocks_of_schur₁₁`, `isUnit_fromBlocks_of_schur₂₂`, `inv_fromBlocks_eq_of_schur₂₂`:
  invertibility and explicit inverse of a `2 × 2` block matrix via Schur complements (Lemma 4.6).
- `kktBlockDInv`, `kktBlockD_mul_kktBlockDInv`, `kktBlockDInv_mul_kktBlockD`, `isUnit_kktBlockD`,
  `kktBlockD_inv_eq`, `kktBlockDInv_entry_bound`: explicit inverse and uniform entrywise bound for
  the lower-right `3p × 3p` KKT block `D(v)`.
- `schurBlockH`, `schurBlockH_eq`, `schurBlockHInv`, `schurBlockH_mul_inv`,
  `schurBlockHInv_mul_self`, `isUnit_schurBlockH`, `schurBlockH_inv_eq`: Schur complement `H(v)`
  and its repaired explicit inverse.
- `isUnit_schurMatrixH_of_posDef`, `isUnit_schurMatrixH_zero_eq`,
  `schurMatrixH_inv_entry_bound_of_uniformPosDef`: invertibility and elementary Cauchy-Schwarz
  entrywise bound for `H̄(v)⁻¹` under uniform positive definiteness of `L̄(v)` and full column rank
  of `∇h(x)`.
- `isUnit_kktJacobian_of_schur`, `kktJacobian_inv_eq`, `kktJacobian_inv_bounded`: invertibility
  and uniform boundedness of `[k'(v)]⁻¹` (Lemma 4.7).
- `existsUnique_firstOrder`, `existsUnique_secondOrder`, `firstOrder_and_secondOrder_bounded`:
  well-posedness and uniform boundedness of first- and second-order search directions (Lemma 4.8).
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix
open Matrix

/-! ### 1. General Block Matrix Inversion (Lemma 4.6) -/

private lemma mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma inv_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_eq_one_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hMN : M * N = 1) : N * M = 1 := by
  have hdet : IsUnit M.det :=
    isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
  rw [← Matrix.inv_eq_right_inv hMN]
  exact Matrix.nonsing_inv_mul M hdet

private lemma isUnit_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hMN : M * N = 1) : IsUnit M :=
  isUnit_iff_exists.mpr ⟨N, hMN, mul_eq_one_symm hMN⟩

/-- Block matrix invertibility via the `(1, 1)` Schur complement `D - C A⁻¹ B`. -/
theorem isUnit_fromBlocks_of_schur₁₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) :
    IsUnit (Matrix.fromBlocks A B C D) := by
  let S := D - C * A⁻¹ * B
  let Rinv := Matrix.fromBlocks
    (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹)
    (-(A⁻¹ * B * S⁻¹))
    (-(S⁻¹ * C * A⁻¹))
    S⁻¹
  have hAA : A * A⁻¹ = 1 := mul_inv_of_isUnit hA
  have hSS : S * S⁻¹ = 1 := mul_inv_of_isUnit hS
  refine isUnit_of_mul_eq_one (N := Rinv) ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      A * (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) + B * -(S⁻¹ * C * A⁻¹)
          = A * A⁻¹ + (A * A⁻¹) * (B * S⁻¹ * C * A⁻¹) - B * S⁻¹ * C * A⁻¹ := by
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = 1 := by rw [hAA, Matrix.one_mul, add_sub_cancel_right]
  · calc
      A * -(A⁻¹ * B * S⁻¹) + B * S⁻¹
          = -((A * A⁻¹) * (B * S⁻¹)) + B * S⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hAA, Matrix.one_mul, neg_add_cancel]
  · calc
      C * (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) + D * -(S⁻¹ * C * A⁻¹)
          = C * A⁻¹ - (D - C * A⁻¹ * B) * S⁻¹ * C * A⁻¹ := by
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = C * A⁻¹ - (S * S⁻¹) * (C * A⁻¹) := by simp only [S, Matrix.mul_assoc]
      _ = 0 := by rw [hSS, Matrix.one_mul, sub_self]
  · calc
      C * -(A⁻¹ * B * S⁻¹) + D * S⁻¹
          = (D - C * A⁻¹ * B) * S⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 1 := hSS

private lemma fromBlocks_mul_schur₂₂_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hD : IsUnit D) (hH : IsUnit (A - B * D⁻¹ * C)) :
    let H := A - B * D⁻¹ * C
    Matrix.fromBlocks A B C D *
      Matrix.fromBlocks H⁻¹ (-(H⁻¹ * B * D⁻¹)) (-(D⁻¹ * C * H⁻¹))
        (D⁻¹ * C * H⁻¹ * B * D⁻¹ + D⁻¹) = 1 := by
  intro H
  have hDD : D * D⁻¹ = 1 := mul_inv_of_isUnit hD
  have hHH : H * H⁻¹ = 1 := mul_inv_of_isUnit hH
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      A * H⁻¹ + B * -(D⁻¹ * C * H⁻¹)
          = (A - B * D⁻¹ * C) * H⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 1 := hHH
  · calc
      A * -(H⁻¹ * B * D⁻¹) + B * (D⁻¹ * C * H⁻¹ * B * D⁻¹ + D⁻¹)
          = -((A - B * D⁻¹ * C) * H⁻¹ * B * D⁻¹) + B * D⁻¹ := by
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = -((H * H⁻¹) * (B * D⁻¹)) + B * D⁻¹ := by simp only [H, Matrix.mul_assoc]
      _ = 0 := by rw [hHH, Matrix.one_mul, neg_add_cancel]
  · calc
      C * H⁻¹ + D * -(D⁻¹ * C * H⁻¹)
          = C * H⁻¹ - (D * D⁻¹) * (C * H⁻¹) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hDD, Matrix.one_mul, sub_self]
  · calc
      C * -(H⁻¹ * B * D⁻¹) + D * (D⁻¹ * C * H⁻¹ * B * D⁻¹ + D⁻¹)
          = -(C * H⁻¹ * B * D⁻¹) + (D * D⁻¹) * (C * H⁻¹ * B * D⁻¹) + D * D⁻¹ := by
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = 1 := by rw [hDD, Matrix.one_mul, neg_add_cancel, zero_add]

/-- Block matrix invertibility via the `(2, 2)` Schur complement `A - B D⁻¹ C`. -/
theorem isUnit_fromBlocks_of_schur₂₂ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hD : IsUnit D) (hH : IsUnit (A - B * D⁻¹ * C)) :
    IsUnit (Matrix.fromBlocks A B C D) :=
  isUnit_of_mul_eq_one (fromBlocks_mul_schur₂₂_inv A B C D hD hH)

/-- Explicit block inverse formula via the `(2, 2)` Schur complement `H = A - B D⁻¹ C`. -/
theorem inv_fromBlocks_eq_of_schur₂₂ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hD : IsUnit D) (hH : IsUnit (A - B * D⁻¹ * C)) :
    let H := A - B * D⁻¹ * C
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks H⁻¹ (-(H⁻¹ * B * D⁻¹)) (-(D⁻¹ * C * H⁻¹))
        (D⁻¹ * C * H⁻¹ * B * D⁻¹ + D⁻¹) :=
  Matrix.inv_eq_right_inv (fromBlocks_mul_schur₂₂_inv A B C D hD hH)

/-! ### 2. Explicit Inverse and Bounds for the Lower-Right Block `D(v)` -/

/-- Explicit inverse `[[S⁻¹ Z, I, S⁻¹], [-I, 0, 0], [S⁻¹ Z, 0, S⁻¹]]` of `kktBlockD v`. -/
noncomputable def kktBlockDInv {n m p : ℕ} (v : State n m p) :
    Matrix (Fin p ⊕ (Fin p ⊕ Fin p)) (Fin p ⊕ (Fin p ⊕ Fin p)) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun i ↦ (v.s i)⁻¹ * v.z i))
    (Matrix.of fun i j ↦
      Sum.elim (fun k ↦ (1 : Matrix (Fin p) (Fin p) ℝ) i k)
        (fun k ↦ Matrix.diagonal (fun r ↦ (v.s r)⁻¹) i k) j)
    (Matrix.of fun i j ↦
      Sum.elim (fun r ↦ (-(1 : Matrix (Fin p) (Fin p) ℝ)) r j)
        (fun r ↦ Matrix.diagonal (fun t ↦ (v.s t)⁻¹ * v.z t) r j) i)
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun i ↦ (v.s i)⁻¹)))

theorem kktBlockDInv_def {n m p : ℕ} (v : State n m p) :
    kktBlockDInv v = Matrix.fromBlocks
      (Matrix.diagonal (fun i ↦ (v.s i)⁻¹ * v.z i))
      (Matrix.of fun i j ↦
        Sum.elim (fun k ↦ (1 : Matrix (Fin p) (Fin p) ℝ) i k)
          (fun k ↦ Matrix.diagonal (fun r ↦ (v.s r)⁻¹) i k) j)
      (Matrix.of fun i j ↦
        Sum.elim (fun r ↦ (-(1 : Matrix (Fin p) (Fin p) ℝ)) r j)
          (fun r ↦ Matrix.diagonal (fun t ↦ (v.s t)⁻¹ * v.z t) r j) i)
      (Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun i ↦ (v.s i)⁻¹))) := by rfl

private lemma kktBlockD_mulVec_apply {n m p : ℕ} (v : State n m p) (w s z : Fin p → ℝ) :
    kktBlockD v *ᵥ Sum.elim w (Sum.elim s z) =
      Sum.elim (fun i ↦ -s i)
        (Sum.elim (fun i ↦ w i - z i) (fun i ↦ v.z i * s i + v.s i * z i)) := by
  let P₀ : NLP n m p := ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  let d : State n m p := ⟨0, 0, w, s, z⟩
  have hd_zero : Sum.elim d.x.ofLp d.y = (0 : Fin n ⊕ Fin m → ℝ) := by
    ext (i | j) <;> rfl
  have hmul : ∀ r, (kktJacobian P₀ v *ᵥ stateToVec d) (Sum.inr r) =
      (kktBlockD v *ᵥ Sum.elim w (Sum.elim s z)) r := by
    intro r
    rw [kktJacobian_def, stateToVec_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, hd_zero,
      Matrix.mulVec_zero, zero_add]
    rfl
  ext (i | (i | i))
  · rw [← hmul, kktJacobian_mulVec_w]
    simp [d]
  · rw [← hmul, kktJacobian_mulVec_s]
    rfl
  · rw [← hmul, kktJacobian_mulVec_z]
    rfl

private lemma kktBlockDInv_mulVec_apply {n m p : ℕ} (v : State n m p) (a b c : Fin p → ℝ) :
    kktBlockDInv v *ᵥ Sum.elim a (Sum.elim b c) =
      Sum.elim (fun i ↦ (v.s i)⁻¹ * v.z i * a i + b i + (v.s i)⁻¹ * c i)
        (Sum.elim (fun i ↦ -a i)
          (fun i ↦ (v.s i)⁻¹ * v.z i * a i + (v.s i)⁻¹ * c i)) := by
  rw [kktBlockDInv_def, Matrix.fromBlocks_mulVec]
  ext (i | (i | i))
  · simp only [Sum.elim_inl, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inr]
    have h0 : ∑ x : Fin p, Matrix.diagonal (fun r ↦ (v.s r)⁻¹ * v.z r) i x * a x =
        (v.s i)⁻¹ * v.z i * a i := by
      simpa [Matrix.mulVec, dotProduct] using
        Matrix.mulVec_diagonal (fun r ↦ (v.s r)⁻¹ * v.z r) a i
    have h1 : ∑ x : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) i x * b x = b i := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (Matrix.one_mulVec b) i
    have h2 : ∑ x : Fin p, Matrix.diagonal (fun r ↦ (v.s r)⁻¹) i x * c x = (v.s i)⁻¹ * c i := by
      simpa [Matrix.mulVec, dotProduct] using Matrix.mulVec_diagonal (fun r ↦ (v.s r)⁻¹) c i
    rw [h0, h1, h2]
    ring
  · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Pi.zero_apply, add_zero, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    change ((-(1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ a) i = -a i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  · simp only [Sum.elim_inr, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    have h1 : ∑ x : Fin p, Matrix.diagonal (fun t ↦ (v.s t)⁻¹ * v.z t) i x * a x =
        (v.s i)⁻¹ * v.z i * a i := by
      simpa [Matrix.mulVec, dotProduct] using
        Matrix.mulVec_diagonal (fun t ↦ (v.s t)⁻¹ * v.z t) a i
    have h2 : ∑ x : Fin p, Matrix.diagonal (fun r ↦ (v.s r)⁻¹) i x * c x = (v.s i)⁻¹ * c i := by
      simpa [Matrix.mulVec, dotProduct] using Matrix.mulVec_diagonal (fun r ↦ (v.s r)⁻¹) c i
    rw [h1, h2]

private lemma sum_elim_tri {p : ℕ} (u : Fin p ⊕ (Fin p ⊕ Fin p) → ℝ) :
    u = Sum.elim (fun i ↦ u (Sum.inl i))
      (Sum.elim (fun i ↦ u (Sum.inr (Sum.inl i))) (fun i ↦ u (Sum.inr (Sum.inr i)))) := by
  ext (i | (i | i)) <;> rfl

/-- Right-inverse identity `D(v) D(v)⁻¹ = I` whenever every slack component `s_i` is nonzero. -/
theorem kktBlockD_mul_kktBlockDInv {n m p : ℕ} (v : State n m p) (hs : ∀ i, v.s i ≠ 0) :
    kktBlockD v * kktBlockDInv v = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  set u : Fin p ⊕ (Fin p ⊕ Fin p) → ℝ := Pi.single j 1
  conv_lhs => rw [sum_elim_tri u]
  rw [kktBlockDInv_mulVec_apply, kktBlockD_mulVec_apply]
  ext (i | (i | i))
  · simp
  · simp
  · simp only [Sum.elim_inr]
    have hsi : v.s i ≠ 0 := hs i
    field_simp [hsi]
    ring

/-- Left-inverse identity `D(v)⁻¹ D(v) = I` whenever every slack component `s_i` is nonzero. -/
theorem kktBlockDInv_mul_kktBlockD {n m p : ℕ} (v : State n m p) (hs : ∀ i, v.s i ≠ 0) :
    kktBlockDInv v * kktBlockD v = 1 :=
  mul_eq_one_symm (kktBlockD_mul_kktBlockDInv v hs)

/-- Invertibility of `kktBlockD v` whenever all slack components `s_i` are nonzero. -/
theorem isUnit_kktBlockD {n m p : ℕ} (v : State n m p) (hs : ∀ i, v.s i ≠ 0) :
    IsUnit (kktBlockD v) :=
  isUnit_of_mul_eq_one (kktBlockD_mul_kktBlockDInv v hs)

/-- Exact inverse formula `(kktBlockD v)⁻¹ = kktBlockDInv v` when all `s_i ≠ 0`. -/
theorem kktBlockD_inv_eq {n m p : ℕ} (v : State n m p) (hs : ∀ i, v.s i ≠ 0) :
    (kktBlockD v)⁻¹ = kktBlockDInv v :=
  Matrix.inv_eq_right_inv (kktBlockD_mul_kktBlockDInv v hs)

/-- Entrywise bound on `kktBlockDInv v` when `s_i ≥ c_s > 0` and `|z_i| ≤ M_z`. -/
theorem kktBlockDInv_entry_bound {n m p : ℕ} (v : State n m p) {c_s M_z : ℝ}
    (hcs : 0 < c_s) (hs : ∀ i, c_s ≤ v.s i) (hz : ∀ i, |v.z i| ≤ M_z) :
    ∀ a b, |kktBlockDInv v a b| ≤ max 1 (max c_s⁻¹ (c_s⁻¹ * M_z)) := by
  set M := max 1 (max c_s⁻¹ (c_s⁻¹ * M_z))
  have h1 : (1 : ℝ) ≤ M := le_max_left _ _
  have h0 : (0 : ℝ) ≤ M := le_trans zero_le_one h1
  have hcs_inv : c_s⁻¹ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcs_z : c_s⁻¹ * M_z ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hinv_le : ∀ i, |(v.s i)⁻¹| ≤ c_s⁻¹ := fun i ↦ by
    have hsi : 0 < v.s i := lt_of_lt_of_le hcs (hs i)
    rw [abs_of_pos (inv_pos.mpr hsi)]
    exact inv_anti₀ hcs (hs i)
  have hprod_le : ∀ i, |(v.s i)⁻¹ * v.z i| ≤ c_s⁻¹ * M_z := fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul (hinv_le i) (hz i) (abs_nonneg _) (inv_nonneg.mpr (le_of_lt hcs))
  intro a b
  rw [kktBlockDInv_def]
  rcases a with i | (i | i) <;> rcases b with j | (j | j)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    split_ifs with h
    · exact le_trans (hprod_le i) hcs_z
    · simpa using h0
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply]
    split_ifs
    · simpa using h1
    · simpa using h0
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inr, Matrix.diagonal_apply]
    split_ifs
    · exact le_trans (hinv_le i) hcs_inv
    · simpa using h0
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply,
      Matrix.one_apply]
    split_ifs
    · simpa using h1
    · simpa using h0
  · simp [h0]
  · simp [h0]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inr, Matrix.diagonal_apply]
    split_ifs
    · exact le_trans (hprod_le i) hcs_z
    · simpa using h0
  · simp [h0]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
    split_ifs
    · exact le_trans (hinv_le i) hcs_inv
    · simpa using h0

/-! ### 3. Schur Complement `H(v)` and Repaired Explicit Inverse `H(v)⁻¹` -/

/-- Schur complement block `H(v) = [[L̄(v), -∇h(x)], [(∇h(x))ᵀ, 0]]`. -/
noncomputable def schurBlockH {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (schurMatrixL P v) (-(eqJac P v.x)) (eqJac P v.x)ᵀ 0

theorem schurBlockH_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    schurBlockH P v =
      Matrix.fromBlocks (schurMatrixL P v) (-(eqJac P v.x)) (eqJac P v.x)ᵀ 0 := by rfl

/-- Exact Schur-complement identity `A(v) - B(v) D(v)⁻¹ C(v) = H(v)` when all `s_i ≠ 0`. -/
theorem schurBlockH_eq {n m p : ℕ} (P : NLP n m p) (v : State n m p) (hs : ∀ i, v.s i ≠ 0) :
    kktBlockA P v - kktBlockB P v * (kktBlockD v)⁻¹ * kktBlockC P v = schurBlockH P v := by
  rw [kktBlockD_inv_eq v hs, kktBlockA_def, kktBlockB_def, kktBlockC_def, kktBlockDInv_def,
    schurBlockH_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  ext (i | j) (k | l)
  · simp [schurMatrixL_def, Matrix.neg_mul, sub_neg_eq_add]
  · simp
  · simp
  · simp

/-- Repaired explicit inverse of `schurBlockH P v` (fixing the two sign errors in the paper's
equation for `(H^k)⁻¹`). -/
noncomputable def schurBlockHInv {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  let Linv := (schurMatrixL P v)⁻¹
  let Hinv := (schurMatrixH P v)⁻¹
  let J := eqJac P v.x
  Matrix.fromBlocks
    (Linv - Linv * J * Hinv * Jᵀ * Linv)
    (Linv * J * Hinv)
    (-(Hinv * Jᵀ * Linv))
    Hinv

theorem schurBlockHInv_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    schurBlockHInv P v =
      Matrix.fromBlocks
        ((schurMatrixL P v)⁻¹ -
          (schurMatrixL P v)⁻¹ * eqJac P v.x * (schurMatrixH P v)⁻¹ *
            (eqJac P v.x)ᵀ * (schurMatrixL P v)⁻¹)
        ((schurMatrixL P v)⁻¹ * eqJac P v.x * (schurMatrixH P v)⁻¹)
        (-((schurMatrixH P v)⁻¹ * (eqJac P v.x)ᵀ * (schurMatrixL P v)⁻¹))
        (schurMatrixH P v)⁻¹ := by rfl

/-- Right-inverse identity `H(v) H(v)⁻¹ = I` when `L̄(v)` and `H̄(v)` are invertible. -/
theorem schurBlockH_mul_inv {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hL : IsUnit (schurMatrixL P v)) (hH : IsUnit (schurMatrixH P v)) :
    schurBlockH P v * schurBlockHInv P v = 1 := by
  set L := schurMatrixL P v
  set J := eqJac P v.x
  set Hbar := schurMatrixH P v
  have hLL : L * L⁻¹ = 1 := mul_inv_of_isUnit hL
  have hHH : Hbar * Hbar⁻¹ = 1 := mul_inv_of_isUnit hH
  have hHbar : Jᵀ * L⁻¹ * J = Hbar := (schurMatrixH_def P v).symm
  rw [schurBlockH_def, schurBlockHInv_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      L * (L⁻¹ - L⁻¹ * J * Hbar⁻¹ * Jᵀ * L⁻¹) + -J * -(Hbar⁻¹ * Jᵀ * L⁻¹)
          = L * L⁻¹ - (L * L⁻¹) * (J * Hbar⁻¹ * Jᵀ * L⁻¹) + J * Hbar⁻¹ * Jᵀ * L⁻¹ := by
              simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hLL, Matrix.one_mul, sub_add_cancel]
  · calc
      L * (L⁻¹ * J * Hbar⁻¹) + -J * Hbar⁻¹
          = (L * L⁻¹) * (J * Hbar⁻¹) - J * Hbar⁻¹ := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hLL, Matrix.one_mul, sub_self]
  · calc
      Jᵀ * (L⁻¹ - L⁻¹ * J * Hbar⁻¹ * Jᵀ * L⁻¹) +
          (0 : Matrix (Fin m) (Fin m) ℝ) * -(Hbar⁻¹ * Jᵀ * L⁻¹)
          = Jᵀ * L⁻¹ - (Jᵀ * L⁻¹ * J) * Hbar⁻¹ * Jᵀ * L⁻¹ := by
              simp only [Matrix.mul_sub, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
      _ = Jᵀ * L⁻¹ - (Hbar * Hbar⁻¹) * (Jᵀ * L⁻¹) := by rw [hHbar]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hHH, Matrix.one_mul, sub_self]
  · calc
      Jᵀ * (L⁻¹ * J * Hbar⁻¹) + (0 : Matrix (Fin m) (Fin m) ℝ) * Hbar⁻¹
          = (Jᵀ * L⁻¹ * J) * Hbar⁻¹ := by
              simp only [Matrix.zero_mul, add_zero, Matrix.mul_assoc]
      _ = 1 := by rw [hHbar, hHH]

/-- Left-inverse identity `H(v)⁻¹ H(v) = I` when `L̄(v)` and `H̄(v)` are invertible. -/
theorem schurBlockHInv_mul_self {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hL : IsUnit (schurMatrixL P v)) (hH : IsUnit (schurMatrixH P v)) :
    schurBlockHInv P v * schurBlockH P v = 1 :=
  mul_eq_one_symm (schurBlockH_mul_inv P v hL hH)

/-- Invertibility of `schurBlockH P v` when `L̄(v)` and `H̄(v)` are invertible. -/
theorem isUnit_schurBlockH {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hL : IsUnit (schurMatrixL P v)) (hH : IsUnit (schurMatrixH P v)) :
    IsUnit (schurBlockH P v) :=
  isUnit_of_mul_eq_one (schurBlockH_mul_inv P v hL hH)

/-- Exact inverse formula `(schurBlockH P v)⁻¹ = schurBlockHInv P v`. -/
theorem schurBlockH_inv_eq {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hL : IsUnit (schurMatrixL P v)) (hH : IsUnit (schurMatrixH P v)) :
    (schurBlockH P v)⁻¹ = schurBlockHInv P v :=
  Matrix.inv_eq_right_inv (schurBlockH_mul_inv P v hL hH)

/-! ### 4. Positive-Definite Criteria and Uniform Bounds for `H̄(v)⁻¹` -/

private lemma isUnit_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hInj : Function.Injective M.mulVec) : IsUnit M := by
  have hlin : Function.Injective (Matrix.toLin' M) := hInj
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  refine isUnit_of_mul_eq_one (N := LinearMap.toMatrix' e.symm.toLinearMap) ?_
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
    LinearMap.id_apply]
  exact e.apply_symm_apply u

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma sq_le_dotProduct_self {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) :
    (u i) ^ 2 ≤ u ⬝ᵥ u := by
  simpa [sq, dotProduct] using
    Finset.single_le_sum (f := fun j ↦ u j * u j) (fun j _ ↦ mul_self_nonneg (u j))
      (Finset.mem_univ i)

/-- Invertibility of `L̄(v)` and `H̄(v)` from positive definiteness of `L̄(v)` and full column rank
of `∇h(x)`. -/
theorem isUnit_schurMatrixH_of_posDef {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hPos : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (schurMatrixL P v *ᵥ u))
    (hInj : Function.Injective (eqJac P v.x).mulVec) :
    IsUnit (schurMatrixL P v) ∧ IsUnit (schurMatrixH P v) := by
  set L := schurMatrixL P v
  have hL_inj : Function.Injective L.mulVec := by
    intro u₁ u₂ h
    by_contra hne
    have hdiff : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hPos (u₁ - u₂) hdiff
    have hzero : L *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    rw [hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hL : IsUnit L := isUnit_of_mulVec_injective hL_inj
  have hLL : L * L⁻¹ = 1 := mul_inv_of_isUnit hL
  have hLinv_pos : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (L⁻¹ *ᵥ w) := by
    intro w hw
    let u := L⁻¹ *ᵥ w
    have hLu : L *ᵥ u = w := by rw [Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
    have hu : u ≠ 0 := by
      intro hu0
      rw [hu0, Matrix.mulVec_zero] at hLu
      exact hw hLu.symm
    have hpos := hPos u hu
    rw [hLu, dotProduct_comm] at hpos
    exact hpos
  have hH_inj : Function.Injective (schurMatrixH P v).mulVec := by
    intro y₁ y₂ h
    by_contra hne
    have hdiff : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    have hw : eqJac P v.x *ᵥ (y₁ - y₂) ≠ 0 := by
      intro h0
      exact hdiff (hInj (by rw [h0, Matrix.mulVec_zero]))
    have hpos := hLinv_pos (eqJac P v.x *ᵥ (y₁ - y₂)) hw
    have hquad :
        (y₁ - y₂) ⬝ᵥ (schurMatrixH P v *ᵥ (y₁ - y₂)) =
          (eqJac P v.x *ᵥ (y₁ - y₂)) ⬝ᵥ (L⁻¹ *ᵥ (eqJac P v.x *ᵥ (y₁ - y₂))) := by
      rw [schurMatrixH_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hzero : schurMatrixH P v *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    rw [hzero, dotProduct_zero] at hquad
    linarith
  exact ⟨hL, isUnit_of_mulVec_injective hH_inj⟩

/-- When there are no equality constraints (`m = 0`), `H̄(v)` is the empty `0 × 0` matrix and hence
automatically invertible. -/
theorem isUnit_schurMatrixH_zero_eq {n p : ℕ} (P : NLP n 0 p) (v : State n 0 p) :
    IsUnit (schurMatrixH P v) := by
  have h1 : schurMatrixH P v = 1 := Subsingleton.elim _ _
  rw [h1]
  exact isUnit_one

private lemma symm_psd_cauchy_schwarz {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : L.IsSymm) (hPSD : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ (L *ᵥ u))
    (a b : Fin n → ℝ) :
    (a ⬝ᵥ (L *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (L *ᵥ a)) * (b ⬝ᵥ (L *ᵥ b)) := by
  have hba : b ⬝ᵥ (L *ᵥ a) = a ⬝ᵥ (L *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
  have hquad : ∀ t : ℝ,
      0 ≤ (b ⬝ᵥ (L *ᵥ b)) * (t * t) + (2 * (a ⬝ᵥ (L *ᵥ b))) * t + (a ⬝ᵥ (L *ᵥ a)) := by
    intro t
    have h0 := hPSD (a + t • b)
    have hexp : (a + t • b) ⬝ᵥ (L *ᵥ (a + t • b)) =
        (b ⬝ᵥ (L *ᵥ b)) * (t * t) + (2 * (a ⬝ᵥ (L *ᵥ b))) * t + (a ⬝ᵥ (L *ᵥ a)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hba]
      simp only [smul_eq_mul]
      ring
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith

/-- Uniform entrywise bound `|(H̄(v)⁻¹)_{i,j}| ≤ M_L / c_h` under uniform positive definiteness of
`L̄(v)` and uniform coercivity of `∇h(x)` (elementary Cauchy-Schwarz proof). -/
theorem schurMatrixH_inv_entry_bound_of_uniformPosDef {n m p : ℕ} (P : NLP n m p)
    (v : State n m p) {c_L M_L c_h : ℝ}
    (hcL : 0 < c_L) (hML : c_L ≤ M_L) (hch : 0 < c_h)
    (hSymm : (schurMatrixL P v).IsSymm)
    (hLow : ∀ u : Fin n → ℝ, c_L * (u ⬝ᵥ u) ≤ u ⬝ᵥ (schurMatrixL P v *ᵥ u))
    (hUp : ∀ u : Fin n → ℝ, u ⬝ᵥ (schurMatrixL P v *ᵥ u) ≤ M_L * (u ⬝ᵥ u))
    (hJac : ∀ y : Fin m → ℝ, c_h * (y ⬝ᵥ y) ≤ (eqJac P v.x *ᵥ y) ⬝ᵥ (eqJac P v.x *ᵥ y)) :
    IsUnit (schurMatrixL P v) ∧ IsUnit (schurMatrixH P v) ∧
      ∀ i j : Fin m, |((schurMatrixH P v)⁻¹) i j| ≤ M_L / c_h := by
  set L := schurMatrixL P v
  set Hbar := schurMatrixH P v
  have hML_pos : 0 < M_L := lt_of_lt_of_le hcL hML
  have hPos : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (L *ᵥ u) := fun u hu ↦
    lt_of_lt_of_le (mul_pos hcL (dotProduct_self_pos hu)) (hLow u)
  have hPSD : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ (L *ᵥ u) := fun u ↦
    le_trans (mul_nonneg (le_of_lt hcL) (dotProduct_self_nonneg u)) (hLow u)
  have hInj : Function.Injective (eqJac P v.x).mulVec := by
    intro y₁ y₂ h
    by_contra hne
    have hdiff : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : eqJac P v.x *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hj := hJac (y₁ - y₂)
    rw [h0, dotProduct_zero] at hj
    have hpos : 0 < c_h * ((y₁ - y₂) ⬝ᵥ (y₁ - y₂)) := mul_pos hch (dotProduct_self_pos hdiff)
    linarith
  have ⟨hL, hH⟩ := isUnit_schurMatrixH_of_posDef P v hPos hInj
  have hLL : L * L⁻¹ = 1 := mul_inv_of_isUnit hL
  have hHH : Hbar * Hbar⁻¹ = 1 := mul_inv_of_isUnit hH
  have hLinv_low : ∀ w : Fin n → ℝ, (1 / M_L) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (L⁻¹ *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have hww : 0 < w ⬝ᵥ w := dotProduct_self_pos hw
      have hcs := symm_psd_cauchy_schwarz hSymm hPSD (L⁻¹ *ᵥ w) w
      have hmid : (L⁻¹ *ᵥ w) ⬝ᵥ (L *ᵥ w) = w ⬝ᵥ w := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq,
          Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
      have hleft : (L⁻¹ *ᵥ w) ⬝ᵥ (L *ᵥ (L⁻¹ *ᵥ w)) = w ⬝ᵥ (L⁻¹ *ᵥ w) := by
        rw [Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec, dotProduct_comm]
      rw [hmid, hleft] at hcs
      have hright : w ⬝ᵥ (L *ᵥ w) ≤ M_L * (w ⬝ᵥ w) := hUp w
      have hLinv_nn : 0 ≤ w ⬝ᵥ (L⁻¹ *ᵥ w) := by
        have h := hPSD (L⁻¹ *ᵥ w)
        rwa [hleft] at h
      have hineq : (w ⬝ᵥ w) ^ 2 ≤ (w ⬝ᵥ (L⁻¹ *ᵥ w)) * (M_L * (w ⬝ᵥ w)) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hright hLinv_nn)
      have hstep : w ⬝ᵥ w ≤ M_L * (w ⬝ᵥ (L⁻¹ *ᵥ w)) := by nlinarith
      rw [one_div, inv_mul_le_iff₀ hML_pos]
      linarith
  have hH_low : ∀ y : Fin m → ℝ, (c_h / M_L) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Hbar *ᵥ y) := by
    intro y
    have hquad : y ⬝ᵥ (Hbar *ᵥ y) =
        (eqJac P v.x *ᵥ y) ⬝ᵥ (L⁻¹ *ᵥ (eqJac P v.x *ᵥ y)) := by
      rw [show Hbar = schurMatrixH P v from rfl, schurMatrixH_def, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    have h1 := hLinv_low (eqJac P v.x *ᵥ y)
    have h2 := hJac y
    have h3 : (1 / M_L) * (c_h * (y ⬝ᵥ y)) ≤
        (1 / M_L) * ((eqJac P v.x *ᵥ y) ⬝ᵥ (eqJac P v.x *ᵥ y)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc
      (c_h / M_L) * (y ⬝ᵥ y) = (1 / M_L) * (c_h * (y ⬝ᵥ y)) := by ring
      _ ≤ (1 / M_L) * ((eqJac P v.x *ᵥ y) ⬝ᵥ (eqJac P v.x *ᵥ y)) := h3
      _ ≤ (eqJac P v.x *ᵥ y) ⬝ᵥ (L⁻¹ *ᵥ (eqJac P v.x *ᵥ y)) := h1
  refine ⟨hL, hH, fun i j ↦ ?_⟩
  let y : Fin m → ℝ := Hbar⁻¹ *ᵥ Pi.single j 1
  have hy_entry : ∀ r, y r = Hbar⁻¹ r j := fun r ↦ by
    simp [y, Matrix.mulVec_single]
  have hHy : Hbar *ᵥ y = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
  have hdot : y ⬝ᵥ (Hbar *ᵥ y) = y j := by
    rw [hHy, dotProduct_single, mul_one]
  have hlow_y : (c_h / M_L) * (y ⬝ᵥ y) ≤ y j := by
    simpa [hdot] using hH_low y
  have hratio_pos : 0 < c_h / M_L := div_pos hch hML_pos
  have hy_sq : y ⬝ᵥ y ≤ (M_L / c_h) ^ 2 := by
    by_cases hy0 : y ⬝ᵥ y = 0
    · rw [hy0]; positivity
    · have hy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dotProduct_self_nonneg y) (Ne.symm hy0)
      have hsq1 : ((c_h / M_L) * (y ⬝ᵥ y)) ^ 2 ≤ (y j) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hratio_pos) (le_of_lt hy_pos)) hlow_y 2
      have hsq2 : (y j) ^ 2 ≤ y ⬝ᵥ y := sq_le_dotProduct_self y j
      have hsq3 : (c_h / M_L) ^ 2 * (y ⬝ᵥ y) ^ 2 ≤ y ⬝ᵥ y := by
        calc
          (c_h / M_L) ^ 2 * (y ⬝ᵥ y) ^ 2 = ((c_h / M_L) * (y ⬝ᵥ y)) ^ 2 := by ring
          _ ≤ y ⬝ᵥ y := le_trans hsq1 hsq2
      have hsq4 : (c_h / M_L) ^ 2 * (y ⬝ᵥ y) ≤ 1 := by nlinarith
      have hinv : (c_h / M_L) ^ 2 * (M_L / c_h) ^ 2 = 1 := by
        field_simp [ne_of_gt hch, ne_of_gt hML_pos]
      have hpos2 : 0 < (c_h / M_L) ^ 2 := pow_pos hratio_pos 2
      nlinarith
  have hyi_sq : (y i) ^ 2 ≤ (M_L / c_h) ^ 2 := le_trans (sq_le_dotProduct_self y i) hy_sq
  rw [← hy_entry i]
  exact abs_le_of_sq_le_sq hyi_sq (by positivity)

/-! ### 5. Invertibility and Uniform Boundedness of `[k'(v)]⁻¹` (Lemma 4.7) -/

/-- Invertibility of the full KKT Jacobian `k'(v)` from `s_i ≠ 0`, `IsUnit L̄(v)`, and
`IsUnit H̄(v)`. -/
theorem isUnit_kktJacobian_of_schur {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hs : ∀ i, v.s i ≠ 0)
    (hL : IsUnit (schurMatrixL P v)) (hH : IsUnit (schurMatrixH P v)) :
    IsUnit (kktJacobian P v) := by
  rw [kktJacobian_def]
  refine isUnit_fromBlocks_of_schur₂₂ _ _ _ _ (isUnit_kktBlockD v hs) ?_
  rw [schurBlockH_eq P v hs]
  exact isUnit_schurBlockH P v hL hH

/-- Explicit `2 × 2` block inverse formula for `[k'(v)]⁻¹`. -/
theorem kktJacobian_inv_eq {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hs : ∀ i, v.s i ≠ 0)
    (hL : IsUnit (schurMatrixL P v)) (hH : IsUnit (schurMatrixH P v)) :
    (kktJacobian P v)⁻¹ =
      Matrix.fromBlocks
        (schurBlockHInv P v)
        (-(schurBlockHInv P v * kktBlockB P v * kktBlockDInv v))
        (-(kktBlockDInv v * kktBlockC P v * schurBlockHInv P v))
        (kktBlockDInv v * kktBlockC P v * schurBlockHInv P v * kktBlockB P v *
          kktBlockDInv v + kktBlockDInv v) := by
  rw [kktJacobian_def]
  have hD : IsUnit (kktBlockD v) := isUnit_kktBlockD v hs
  have hS : IsUnit (kktBlockA P v - kktBlockB P v * (kktBlockD v)⁻¹ * kktBlockC P v) := by
    rw [schurBlockH_eq P v hs]
    exact isUnit_schurBlockH P v hL hH
  rw [inv_fromBlocks_eq_of_schur₂₂ _ _ _ _ hD hS]
  rw [schurBlockH_eq P v hs, schurBlockH_inv_eq P v hL hH, kktBlockD_inv_eq v hs]

private lemma matrix_mul_entry_bound {α β γ : Type*} [Fintype β]
    {A : Matrix α β ℝ} {B : Matrix β γ ℝ} {M_A M_B : ℝ}
    (hMA : 0 ≤ M_A)
    (hA : ∀ i k, |A i k| ≤ M_A) (hB : ∀ k j, |B k j| ≤ M_B) :
    ∀ i j, |(A * B) i j| ≤ (Fintype.card β : ℝ) * M_A * M_B := by
  intro i j
  rw [Matrix.mul_apply]
  calc
    |∑ k : β, A i k * B k j| ≤ ∑ k : β, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : β, |A i k| * |B k j| := by simp [abs_mul]
    _ ≤ ∑ _k : β, M_A * M_B :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hMA
    _ = (Fintype.card β : ℝ) * M_A * M_B := by simp [mul_assoc]

private lemma matrix_add_entry_bound {α β : Type*}
    {A B : Matrix α β ℝ} {M_A M_B : ℝ}
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ i j, |B i j| ≤ M_B) :
    ∀ i j, |(A + B) i j| ≤ M_A + M_B := fun i j ↦
  le_trans (abs_add_le _ _) (add_le_add (hA i j) (hB i j))

private lemma matrix_sub_entry_bound {α β : Type*}
    {A B : Matrix α β ℝ} {M_A M_B : ℝ}
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ i j, |B i j| ≤ M_B) :
    ∀ i j, |(A - B) i j| ≤ M_A + M_B := fun i j ↦
  le_trans (abs_sub _ _) (add_le_add (hA i j) (hB i j))

private lemma matrix_fromBlocks_entry_bound {α₁ α₂ β₁ β₂ : Type*}
    {A : Matrix α₁ β₁ ℝ} {B : Matrix α₁ β₂ ℝ} {C : Matrix α₂ β₁ ℝ} {D : Matrix α₂ β₂ ℝ}
    {M_A M_B M_C M_D : ℝ}
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ i j, |B i j| ≤ M_B)
    (hC : ∀ i j, |C i j| ≤ M_C) (hD : ∀ i j, |D i j| ≤ M_D) :
    ∀ i j, |Matrix.fromBlocks A B C D i j| ≤ max (max M_A M_B) (max M_C M_D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact le_trans (hA i j) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (hB i j) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (hC i j) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hD i j) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Uniform entrywise boundedness of `{[k'(v^k)]⁻¹}` along a sequence `v` with uniformly bounded
`s_i ≥ c_s > 0`, `|z_i|`, `∇h`, `∇g`, `L̄⁻¹`, and `H̄⁻¹`. -/
theorem kktJacobian_inv_bounded {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    {c_s M_z M_h M_g M_Linv M_Hinv : ℝ}
    (hcs : 0 < c_s)
    (hs : ∀ k i, c_s ≤ (v k).s i)
    (hz : ∀ k i, |(v k).z i| ≤ M_z)
    (hL : ∀ k, IsUnit (schurMatrixL P (v k)))
    (hH : ∀ k, IsUnit (schurMatrixH P (v k)))
    (hh : ∀ k i j, |eqJac P (v k).x i j| ≤ M_h)
    (hg : ∀ k i j, |ineqJac P (v k).x i j| ≤ M_g)
    (hLinv : ∀ k i j, |((schurMatrixL P (v k))⁻¹) i j| ≤ M_Linv)
    (hHinv : ∀ k i j, |((schurMatrixH P (v k))⁻¹) i j| ≤ M_Hinv) :
    ∃ M_inv : ℝ, 0 ≤ M_inv ∧ ∀ k a b, |((kktJacobian P (v k))⁻¹) a b| ≤ M_inv := by
  let Mz := max 0 M_z
  let Mh := max 0 M_h
  let Mg := max 0 M_g
  let ML := max 0 M_Linv
  let MH := max 0 M_Hinv
  have hMh0 : 0 ≤ Mh := le_max_left _ _
  have hMg0 : 0 ≤ Mg := le_max_left _ _
  have hML0 : 0 ≤ ML := le_max_left _ _
  have hMH0 : 0 ≤ MH := le_max_left _ _
  let M_Dinv := max 1 (max c_s⁻¹ (c_s⁻¹ * Mz))
  have hMD0 : 0 ≤ M_Dinv := le_trans zero_le_one (le_max_left _ _)
  let N_n : ℝ := Fintype.card (Fin n)
  let N_m : ℝ := Fintype.card (Fin m)
  let N_nm : ℝ := Fintype.card (Fin n ⊕ Fin m)
  let N_3p : ℝ := Fintype.card (Fin p ⊕ (Fin p ⊕ Fin p))
  let M_LJ := N_n * ML * Mh
  let M_LJH := N_m * M_LJ * MH
  let M_HJL := N_n * (N_m * MH * Mh) * ML
  let M_11 := ML + N_n * (N_m * M_LJH * Mh) * ML
  let M_Hblock := max (max M_11 M_LJH) (max M_HJL MH)
  have hMHblock0 : 0 ≤ M_Hblock :=
    le_trans hMH0 (le_trans (le_max_right _ _) (le_max_right _ _))
  let M_HB := N_nm * M_Hblock * Mg
  let M_HBD := N_3p * M_HB * M_Dinv
  let M_DC := N_3p * M_Dinv * Mg
  let M_DCH := N_nm * M_DC * M_Hblock
  let M_22 := N_3p * (N_nm * M_DCH * Mg) * M_Dinv + M_Dinv
  let M_inv := max (max M_Hblock M_HBD) (max M_DCH M_22)
  have hMinv0 : 0 ≤ M_inv :=
    le_trans hMHblock0 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨M_inv, hMinv0, fun k a b ↦ ?_⟩
  have hsk : ∀ i, (v k).s i ≠ 0 := fun i ↦ ne_of_gt (lt_of_lt_of_le hcs (hs k i))
  have hzk : ∀ i, |(v k).z i| ≤ Mz := fun i ↦ le_trans (hz k i) (le_max_right _ _)
  have hhk : ∀ i j, |eqJac P (v k).x i j| ≤ Mh := fun i j ↦ le_trans (hh k i j) (le_max_right _ _)
  have hgk : ∀ i j, |ineqJac P (v k).x i j| ≤ Mg :=
    fun i j ↦ le_trans (hg k i j) (le_max_right _ _)
  have hLk : ∀ i j, |((schurMatrixL P (v k))⁻¹) i j| ≤ ML :=
    fun i j ↦ le_trans (hLinv k i j) (le_max_right _ _)
  have hHk : ∀ i j, |((schurMatrixH P (v k))⁻¹) i j| ≤ MH :=
    fun i j ↦ le_trans (hHinv k i j) (le_max_right _ _)
  have hDk : ∀ r c, |kktBlockDInv (v k) r c| ≤ M_Dinv :=
    kktBlockDInv_entry_bound (v k) hcs (hs k) hzk
  have hBk : ∀ r c, |kktBlockB P (v k) r c| ≤ Mg := by
    rw [kktBlockB_def]
    intro r c
    rcases r with i | j <;> rcases c with l | l
    · simpa using hgk i l
    · simpa using hMg0
    · simpa using hMg0
    · simpa using hMg0
  have hCk : ∀ r c, |kktBlockC P (v k) r c| ≤ Mg := by
    rw [kktBlockC_def]
    intro r c
    rcases r with l | l <;> rcases c with i | j
    · simpa using hgk i l
    · simpa using hMg0
    · simpa using hMg0
    · simpa using hMg0
  have hHblock_k : ∀ r c, |schurBlockHInv P (v k) r c| ≤ M_Hblock := by
    rw [schurBlockHInv_def]
    have hLJ := matrix_mul_entry_bound hML0 hLk hhk
    have hLJ0 : 0 ≤ M_LJ := by positivity
    have hLJH := matrix_mul_entry_bound hLJ0 hLJ hHk
    have hLJH0 : 0 ≤ M_LJH := by positivity
    have hJtk : ∀ i j, |(eqJac P (v k).x)ᵀ i j| ≤ Mh := fun i j ↦ hhk j i
    have hLJHJt := matrix_mul_entry_bound hLJH0 hLJH hJtk
    have hLJHJt0 : 0 ≤ N_m * M_LJH * Mh := by positivity
    have hLJHJtL := matrix_mul_entry_bound hLJHJt0 hLJHJt hLk
    have h11 := matrix_sub_entry_bound hLk hLJHJtL
    have hHJt := matrix_mul_entry_bound hMH0 hHk hJtk
    have hHJt0 : 0 ≤ N_m * MH * Mh := by positivity
    have hHJtL := matrix_mul_entry_bound hHJt0 hHJt hLk
    have h21 : ∀ r c, |(-((schurMatrixH P (v k))⁻¹ * (eqJac P (v k).x)ᵀ *
        (schurMatrixL P (v k))⁻¹)) r c| ≤ M_HJL := fun r c ↦ by
      rw [Matrix.neg_apply, abs_neg]; exact hHJtL r c
    exact matrix_fromBlocks_entry_bound h11 hLJH h21 hHk
  have hHB := matrix_mul_entry_bound hMHblock0 hHblock_k hBk
  have hHB0 : 0 ≤ M_HB := by positivity
  have hHBD := matrix_mul_entry_bound hHB0 hHB hDk
  have h12 : ∀ r c, |(-(schurBlockHInv P (v k) * kktBlockB P (v k) * kktBlockDInv (v k))) r c| ≤
      M_HBD := fun r c ↦ by rw [Matrix.neg_apply, abs_neg]; exact hHBD r c
  have hDC := matrix_mul_entry_bound hMD0 hDk hCk
  have hDC0 : 0 ≤ M_DC := by positivity
  have hDCH := matrix_mul_entry_bound hDC0 hDC hHblock_k
  have h21 : ∀ r c, |(-(kktBlockDInv (v k) * kktBlockC P (v k) * schurBlockHInv P (v k))) r c| ≤
      M_DCH := fun r c ↦ by rw [Matrix.neg_apply, abs_neg]; exact hDCH r c
  have hDCH0 : 0 ≤ M_DCH := by positivity
  have hDCHB := matrix_mul_entry_bound hDCH0 hDCH hBk
  have hDCHB0 : 0 ≤ N_nm * M_DCH * Mg := by positivity
  have hDCHBD := matrix_mul_entry_bound hDCHB0 hDCHB hDk
  have h22 := matrix_add_entry_bound hDCHBD hDk
  rw [kktJacobian_inv_eq P (v k) hsk (hL k) (hH k)]
  exact matrix_fromBlocks_entry_bound hHblock_k h12 h21 h22 a b

/-! ### 6. Well-Posedness and Boundedness of First- and Second-Order Directions (Lemma 4.8) -/

/-- Explicit solution formula for the first-order system when `k'(v)` is invertible. -/
theorem firstOrder_eq_inv_mulVec {n m p : ℕ} {P : NLP n m p} {v vdot : State n m p} {σ : ℝ}
    (hJ : IsUnit (kktJacobian P v)) (h1 : FirstOrderSystem P v σ vdot) :
    stateToVec vdot = (kktJacobian P v)⁻¹ *ᵥ firstOrderRHS P v σ := by
  rw [firstOrderSystem_def] at h1
  calc
    stateToVec vdot = (1 : Matrix (BlockIdx n m p) (BlockIdx n m p) ℝ) *ᵥ stateToVec vdot := by
      rw [Matrix.one_mulVec]
    _ = ((kktJacobian P v)⁻¹ * kktJacobian P v) *ᵥ stateToVec vdot := by
      rw [inv_mul_of_isUnit hJ]
    _ = (kktJacobian P v)⁻¹ *ᵥ (kktJacobian P v *ᵥ stateToVec vdot) := by
      rw [Matrix.mulVec_mulVec]
    _ = (kktJacobian P v)⁻¹ *ᵥ firstOrderRHS P v σ := by rw [h1]

/-- Existence and uniqueness of the first-order search direction `v̇`. -/
theorem existsUnique_firstOrder {n m p : ℕ} (P : NLP n m p) (v : State n m p) (σ : ℝ)
    (hJ : IsUnit (kktJacobian P v)) :
    ∃! vdot : State n m p, FirstOrderSystem P v σ vdot := by
  refine ⟨vecToState ((kktJacobian P v)⁻¹ *ᵥ firstOrderRHS P v σ), ?_, ?_⟩
  · dsimp only
    rw [firstOrderSystem_def, stateToVec_vecToState, Matrix.mulVec_mulVec,
      mul_inv_of_isUnit hJ, Matrix.one_mulVec]
  · intro vdot hvdot
    have hvec := firstOrder_eq_inv_mulVec hJ hvdot
    rw [← vecToState_stateToVec vdot, hvec]

/-- Explicit solution formula for the second-order system when `k'(v)` is invertible. -/
theorem secondOrder_eq_inv_mulVec {n m p : ℕ} {alg : AlgoVariant} {P : NLP n m p}
    {v vdot vddot : State n m p}
    (hJ : IsUnit (kktJacobian P v)) (h2 : SecondOrderSystem alg P v vdot vddot) :
    stateToVec vddot = (kktJacobian P v)⁻¹ *ᵥ secondOrderRHS alg P v vdot := by
  rw [secondOrderSystem_def] at h2
  calc
    stateToVec vddot = (1 : Matrix (BlockIdx n m p) (BlockIdx n m p) ℝ) *ᵥ stateToVec vddot := by
      rw [Matrix.one_mulVec]
    _ = ((kktJacobian P v)⁻¹ * kktJacobian P v) *ᵥ stateToVec vddot := by
      rw [inv_mul_of_isUnit hJ]
    _ = (kktJacobian P v)⁻¹ *ᵥ (kktJacobian P v *ᵥ stateToVec vddot) := by
      rw [Matrix.mulVec_mulVec]
    _ = (kktJacobian P v)⁻¹ *ᵥ secondOrderRHS alg P v vdot := by rw [h2]

/-- Existence and uniqueness of the second-order search direction `v̈` for every algorithm
variant. -/
theorem existsUnique_secondOrder {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot : State n m p) (hJ : IsUnit (kktJacobian P v)) :
    ∃! vddot : State n m p, SecondOrderSystem alg P v vdot vddot := by
  refine ⟨vecToState ((kktJacobian P v)⁻¹ *ᵥ secondOrderRHS alg P v vdot), ?_, ?_⟩
  · dsimp only
    rw [secondOrderSystem_def, stateToVec_vecToState, Matrix.mulVec_mulVec,
      mul_inv_of_isUnit hJ, Matrix.one_mulVec]
  · intro vddot hvddot
    have hvec := secondOrder_eq_inv_mulVec hJ hvddot
    rw [← vecToState_stateToVec vddot, hvec]

private lemma mulVec_entry_bound {α β : Type*} [Fintype β]
    {A : Matrix α β ℝ} {u : β → ℝ} {M_A M_u : ℝ}
    (hMA : 0 ≤ M_A) (hA : ∀ i j, |A i j| ≤ M_A) (hu : ∀ j, |u j| ≤ M_u) :
    ∀ i, |(A *ᵥ u) i| ≤ (Fintype.card β : ℝ) * M_A * M_u := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  calc
    |∑ j : β, A i j * u j| ≤ ∑ j : β, |A i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : β, |A i j| * |u j| := by simp [abs_mul]
    _ ≤ ∑ _j : β, M_A * M_u :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul (hA i j) (hu j) (abs_nonneg _) hMA
    _ = (Fintype.card β : ℝ) * M_A * M_u := by simp [mul_assoc]

private lemma centeringVec_abs_le_one {n m p : ℕ} (a : BlockIdx n m p) :
    |centeringVec n m p a| ≤ 1 := by
  rcases a with (i | j) | (i | (i | i)) <;> simp

/-- Uniform boundedness of `{v̇^k}` and `{v̈^k}` along any sequence with uniformly bounded
`[k'(v^k)]⁻¹`, `k(v^k)`, `σ_k`, `μ_k`, and second-order right-hand side. -/
theorem firstOrder_and_secondOrder_bounded {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot vddot : ℕ → State n m p) (σ : ℕ → ℝ)
    {M_inv M_k M_σ M_μ M_rhs2 : ℝ}
    (hJ : ∀ k, IsUnit (kktJacobian P (v k)))
    (hJinv : ∀ k a b, |((kktJacobian P (v k))⁻¹) a b| ≤ M_inv)
    (h1 : ∀ k, FirstOrderSystem P (v k) (σ k) (vdot k))
    (h2 : ∀ k, SecondOrderSystem alg P (v k) (vdot k) (vddot k))
    (hk : ∀ k a, |kktMap P (v k) a| ≤ M_k)
    (hσ : ∀ k, |σ k| ≤ M_σ)
    (hμ : ∀ k, |dualMeasure (v k)| ≤ M_μ)
    (hrhs2 : ∀ k a, |secondOrderRHS alg P (v k) (vdot k) a| ≤ M_rhs2) :
    (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ k a, |stateToVec (vdot k) a| ≤ M₁) ∧
      (∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ k a, |stateToVec (vddot k) a| ≤ M₂) := by
  set Minv := max 0 M_inv
  set Mk := max 0 M_k
  set Mσ := max 0 M_σ
  set Mμ := max 0 M_μ
  set Mrhs2 := max 0 M_rhs2
  have hMinv0 : 0 ≤ Minv := le_max_left _ _
  have hMσ0 : 0 ≤ Mσ := le_max_left _ _
  have hMμ0 : 0 ≤ Mμ := le_max_left _ _
  set M_rhs1 := Mk + Mσ * Mμ
  have hMrhs1_0 : 0 ≤ M_rhs1 := by positivity
  let N : ℝ := Fintype.card (BlockIdx n m p)
  refine ⟨⟨N * Minv * M_rhs1, by positivity, fun k a ↦ ?_⟩,
    ⟨N * Minv * Mrhs2, by positivity, fun k a ↦ ?_⟩⟩
  · rw [firstOrder_eq_inv_mulVec (hJ k) (h1 k)]
    have hA : ∀ r c, |((kktJacobian P (v k))⁻¹) r c| ≤ Minv :=
      fun r c ↦ le_trans (hJinv k r c) (le_max_right _ _)
    have hrhs1 : ∀ b, |firstOrderRHS P (v k) (σ k) b| ≤ M_rhs1 := fun b ↦ by
      rw [firstOrderRHS_def]
      calc
        |kktMap P (v k) b - σ k * dualMeasure (v k) * centeringVec n m p b|
            ≤ |kktMap P (v k) b| + |σ k * dualMeasure (v k) * centeringVec n m p b| :=
              abs_sub _ _
        _ = |kktMap P (v k) b| + |σ k| * |dualMeasure (v k)| * |centeringVec n m p b| := by
              simp [abs_mul]
        _ ≤ Mk + Mσ * Mμ * 1 := by
              refine add_le_add (le_trans (hk k b) (le_max_right _ _)) ?_
              have hprod : |σ k| * |dualMeasure (v k)| ≤ Mσ * Mμ :=
                mul_le_mul (le_trans (hσ k) (le_max_right _ _))
                  (le_trans (hμ k) (le_max_right _ _)) (abs_nonneg _) hMσ0
              exact mul_le_mul hprod (centeringVec_abs_le_one b) (abs_nonneg _)
                (mul_nonneg hMσ0 hMμ0)
        _ = M_rhs1 := by ring
    exact mulVec_entry_bound hMinv0 hA hrhs1 a
  · rw [secondOrder_eq_inv_mulVec (hJ k) (h2 k)]
    have hA : ∀ r c, |((kktJacobian P (v k))⁻¹) r c| ≤ Minv :=
      fun r c ↦ le_trans (hJinv k r c) (le_max_right _ _)
    have hrhs2k : ∀ b, |secondOrderRHS alg P (v k) (vdot k) b| ≤ Mrhs2 :=
      fun b ↦ le_trans (hrhs2 k b) (le_max_right _ _)
    exact mulVec_entry_bound hMinv0 hA hrhs2k a

end Papers.arxiv_2406_00436
