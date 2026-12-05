module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20541.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Circulant Algebra and Right T-Inverses for Third-Order Tensors

This module proves the algebraic homomorphism properties of `bcirc` and the existence criterion
for block-circulant right T-inverses:

1. **T-product and block circulant algebra**: `tProd_eq_fold_bcirc_mul_unfold`, `unfold_tProd`,
   `bcirc_tProd`, `tProd_assoc`, `tProd_tEye`, `tEye_tProd`, `tProd_add`, `add_tProd`,
   `smul_tProd`, `tProd_smul`, `bcirc_tEye`, `bcirc_tTranspose`, and `bcirc_injective`.
2. **T-inverse and T-orthogonality characterizations**: `isLeftTInverse_iff_bcirc_mul`,
   `isRightTInverse_iff_bcirc_mul`, `isTInverse_iff_bcirc_mul`, and
   `isOrthogonalTensor_iff_bcirc`.
3. **Existence of right T-inverses**: `exists_isRightTInverse_of_rank_bcirc_eq` and
   `not_exists_isRightTInverse_of_rank_bcirc_lt`.

## Main declarations

- `Papers.arxiv_2410_20541.tProd_eq_fold_bcirc_mul_unfold`,
  `Papers.arxiv_2410_20541.unfold_tProd`, `Papers.arxiv_2410_20541.bcirc_tProd`,
  `Papers.arxiv_2410_20541.tProd_assoc`, `Papers.arxiv_2410_20541.tProd_tEye`,
  `Papers.arxiv_2410_20541.tEye_tProd`, `Papers.arxiv_2410_20541.bcirc_tEye`,
  `Papers.arxiv_2410_20541.bcirc_tTranspose`, `Papers.arxiv_2410_20541.bcirc_injective`,
  `Papers.arxiv_2410_20541.isLeftTInverse_iff_bcirc_mul`,
  `Papers.arxiv_2410_20541.isRightTInverse_iff_bcirc_mul`,
  `Papers.arxiv_2410_20541.isTInverse_iff_bcirc_mul`,
  `Papers.arxiv_2410_20541.isOrthogonalTensor_iff_bcirc`,
  `Papers.arxiv_2410_20541.exists_isRightTInverse_of_rank_bcirc_eq`,
  `Papers.arxiv_2410_20541.not_exists_isRightTInverse_of_rank_bcirc_lt`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- `\label{sec:prelim}` (lines 96–132): T-product Definition 1, `bcirc`, `unfold`, `fold`,
  T-identity, T-transpose, T-inverse, and T-orthogonal.

## Formalization Notes

None in this algebraic module.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_20541

open TubalTensor

/-! ### 1. T-Product and Block Circulant Homomorphism Laws -/

section BcircAlgebra

variable {R : Type*} {n m h l r : ℕ}

/-- Entrywise characterization of modular index subtraction `(t - s : Fin r).val`. -/
private lemma sub_fin_val {r : ℕ} (t s : Fin r) :
    ((t - s : Fin r) : ℕ) = ((t : ℕ) + r - (s : ℕ)) % r := by
  have ht := t.isLt
  have hs := s.isLt
  rw [Fin.val_sub]
  have hmod : (r - (s : ℕ) + (t : ℕ)) = ((t : ℕ) + r - (s : ℕ)) := by omega
  rw [hmod]

/-- **Definition 1 (`T-product`)**: `T ⋆ S = fold(bcirc(T) * unfold(S))`. -/
theorem tProd_eq_fold_bcirc_mul_unfold [Semiring R] [NeZero r]
    (T : Tensor3 R n m r) (S : Tensor3 R m h r) :
    tProd T S = fold (bcirc T * unfold S) := by
  ext i k t
  simp only [fold_apply, Matrix.mul_apply, Fintype.sum_prod_type, bcirc_apply, unfold_apply]
  change ∑ j : Fin m, ∑ s : Fin r,
      T i j ⟨((t : ℕ) + r - (s : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩ * S j k s = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (t - s : Fin r) =
      ⟨((t : ℕ) + r - (s : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩ :=
    Fin.ext (sub_fin_val t s)
  rw [hidx]

/-- Unfolding a T-product gives `unfold(T ⋆ S) = bcirc(T) * unfold(S)`. -/
theorem unfold_tProd [Semiring R] [NeZero r]
    (T : Tensor3 R n m r) (S : Tensor3 R m h r) :
    unfold (tProd T S) = bcirc T * unfold S := by
  rw [tProd_eq_fold_bcirc_mul_unfold, unfold_fold]

/-- Block circulant matricization turns the T-product into matrix multiplication:
`bcirc(T ⋆ S) = bcirc(T) * bcirc(S)`. -/
theorem bcirc_tProd [Semiring R] [NeZero r]
    (T : Tensor3 R n m r) (S : Tensor3 R m h r) :
    bcirc (tProd T S) = bcirc T * bcirc S := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  congr 1; ext d i k
  simp only [frontalSlice_apply, Matrix.sum_apply, Matrix.mul_apply]
  change ∑ j : Fin m, ∑ s : Fin r,
      T i j ⟨((d : ℕ) + r - (s : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩ * S j k s = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (d - s : Fin r) =
      ⟨((d : ℕ) + r - (s : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩ :=
    Fin.ext (sub_fin_val d s)
  rw [hidx]

@[simp]
theorem bcirc_zero [Zero R] : bcirc (0 : Tensor3 R n m r) = 0 := by
  ext ⟨t, i⟩ ⟨u, j⟩; rfl

theorem bcirc_add [Add R] (T S : Tensor3 R n m r) :
    bcirc (T + S) = bcirc T + bcirc S := rfl

theorem bcirc_sub [Sub R] (T S : Tensor3 R n m r) :
    bcirc (T - S) = bcirc T - bcirc S := rfl

theorem bcirc_neg [Neg R] (T : Tensor3 R n m r) :
    bcirc (-T) = -bcirc T := rfl

theorem bcirc_smul {S : Type*} [SMul S R] (c : S) (T : Tensor3 R n m r) :
    bcirc (c • T) = c • bcirc T := rfl

theorem bcirc_map {S : Type*} (T : Tensor3 R n m r) (f : R → S) :
    (bcirc T).map f = bcirc (fun i j t ↦ f (T i j t)) := rfl

/-- `bcirc` is injective whenever `0 < r`. -/
theorem bcirc_injective [NeZero r] :
    Function.Injective (bcirc : Tensor3 R n m r → _) := by
  intro T₁ T₂ h
  have := congrArg foldBcirc h
  simpa using this

@[simp]
theorem bcirc_inj [NeZero r] {T₁ T₂ : Tensor3 R n m r} :
    bcirc T₁ = bcirc T₂ ↔ T₁ = T₂ :=
  bcirc_injective.eq_iff

/-- `bcirc(I_n) = 1`. -/
@[simp]
theorem bcirc_tEye [NeZero r] [Zero R] [One R] :
    bcirc (tEye R n : Tensor3 R n n r) = 1 := by
  ext ⟨t, i⟩ ⟨u, j⟩
  simp only [bcirc_apply, tEye, Matrix.one_apply, Prod.mk.injEq]
  by_cases htu : t = u <;> by_cases hij : i = j <;> simp [htu, hij, sub_eq_zero]

/-- `bcirc(Tᴴ) = (bcirc(T))ᴴ`. -/
@[simp]
theorem bcirc_tTranspose [Star R] [NeZero r] (T : Tensor3 R n m r) :
    bcirc (tTranspose T) = (bcirc T)ᴴ := by
  ext ⟨t, j⟩ ⟨u, i⟩
  change star (T i j ⟨(r - ((t - u : Fin r) : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩) =
    star (T i j (u - t))
  congr 2
  ext
  change (r - ((t - u : Fin r) : ℕ)) % r = ((u - t : Fin r) : ℕ)
  have h1 := sub_fin_val u t
  have h2 := sub_fin_val t u
  rw [h1, h2]
  have ht := t.isLt
  have hu := u.isLt
  by_cases hle : (u : ℕ) ≤ (t : ℕ)
  · have hmod2 : ((t : ℕ) + r - (u : ℕ)) % r = (t : ℕ) - (u : ℕ) := by
      have : (t : ℕ) + r - (u : ℕ) = ((t : ℕ) - (u : ℕ)) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2]
    by_cases heq : (t : ℕ) = (u : ℕ)
    · simp [heq]
    · have hmod1 : ((u : ℕ) + r - (t : ℕ)) % r = r - ((t : ℕ) - (u : ℕ)) := by
        have : (u : ℕ) + r - (t : ℕ) = r - ((t : ℕ) - (u : ℕ)) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hmod3 : (r - ((t : ℕ) - (u : ℕ))) % r = r - ((t : ℕ) - (u : ℕ)) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod3]
  · have hmod1 : ((u : ℕ) + r - (t : ℕ)) % r = (u : ℕ) - (t : ℕ) := by
      have : (u : ℕ) + r - (t : ℕ) = ((u : ℕ) - (t : ℕ)) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : ((t : ℕ) + r - (u : ℕ)) % r = (t : ℕ) + r - (u : ℕ) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]
    have hsub : r - ((t : ℕ) + r - (u : ℕ)) = (u : ℕ) - (t : ℕ) := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega)]

/-- Associativity of the T-product. -/
theorem tProd_assoc [Semiring R] [NeZero r]
    (A : Tensor3 R n m r) (B : Tensor3 R m h r) (C : Tensor3 R h l r) :
    tProd (tProd A B) C = tProd A (tProd B C) := by
  apply bcirc_injective
  simp only [bcirc_tProd, Matrix.mul_assoc]

/-- Right identity `T ⋆ I_m = T`. -/
@[simp]
theorem tProd_tEye [Semiring R] [NeZero r] (T : Tensor3 R n m r) :
    tProd T (tEye R m) = T := by
  apply bcirc_injective
  simp only [bcirc_tProd, bcirc_tEye, Matrix.mul_one]

/-- Left identity `I_n ⋆ T = T`. -/
@[simp]
theorem tEye_tProd [Semiring R] [NeZero r] (T : Tensor3 R n m r) :
    tProd (tEye R n) T = T := by
  apply bcirc_injective
  simp only [bcirc_tProd, bcirc_tEye, Matrix.one_mul]

/-- Right distributivity `A ⋆ (B + C) = A ⋆ B + A ⋆ C`. -/
theorem tProd_add [Semiring R] [NeZero r]
    (A : Tensor3 R n m r) (B C : Tensor3 R m h r) :
    tProd A (B + C) = tProd A B + tProd A C := by
  apply bcirc_injective
  simp only [bcirc_tProd, bcirc_add, Matrix.mul_add]

/-- Left distributivity `(A + B) ⋆ C = A ⋆ C + B ⋆ C`. -/
theorem add_tProd [Semiring R] [NeZero r]
    (A B : Tensor3 R n m r) (C : Tensor3 R m h r) :
    tProd (A + B) C = tProd A C + tProd B C := by
  apply bcirc_injective
  simp only [bcirc_tProd, bcirc_add, Matrix.add_mul]

/-- Left scalar compatibility `(c • A) ⋆ B = c • (A ⋆ B)`. -/
theorem smul_tProd [CommSemiring R] [NeZero r]
    (c : R) (A : Tensor3 R n m r) (B : Tensor3 R m h r) :
    tProd (c • A) B = c • tProd A B := by
  apply bcirc_injective
  simp only [bcirc_tProd, bcirc_smul, Matrix.smul_mul]

/-- Right scalar compatibility `A ⋆ (c • B) = c • (A ⋆ B)`. -/
theorem tProd_smul [CommSemiring R] [NeZero r]
    (A : Tensor3 R n m r) (c : R) (B : Tensor3 R m h r) :
    tProd A (c • B) = c • tProd A B := by
  apply bcirc_injective
  simp only [bcirc_tProd, bcirc_smul, Matrix.mul_smul]

/-- Left T-inverse characterization via `bcirc`. -/
theorem isLeftTInverse_iff_bcirc_mul [Semiring R] [NeZero r]
    {T : Tensor3 R n m r} {T_left : Tensor3 R m n r} :
    IsLeftTInverse T T_left ↔ bcirc T_left * bcirc T = 1 := by
  rw [isLeftTInverse_iff, ← bcirc_inj, bcirc_tProd, bcirc_tEye]

/-- Right T-inverse characterization via `bcirc`. -/
theorem isRightTInverse_iff_bcirc_mul [Semiring R] [NeZero r]
    {T : Tensor3 R n m r} {T_right : Tensor3 R m n r} :
    IsRightTInverse T T_right ↔ bcirc T * bcirc T_right = 1 := by
  rw [isRightTInverse_iff, ← bcirc_inj, bcirc_tProd, bcirc_tEye]

/-- Two-sided T-inverse characterization via `bcirc`. -/
theorem isTInverse_iff_bcirc_mul [Semiring R] [NeZero r]
    {T T_inv : Tensor3 R n n r} :
    IsTInverse T T_inv ↔ bcirc T * bcirc T_inv = 1 ∧ bcirc T_inv * bcirc T = 1 := by
  rw [isTInverse_iff, ← bcirc_inj, ← bcirc_inj, bcirc_tProd, bcirc_tProd, bcirc_tEye]

/-- T-orthogonality characterization via `bcirc`. -/
theorem isOrthogonalTensor_iff_bcirc [NeZero r] (Q : Tensor3 ℝ n n r) :
    IsOrthogonalTensor Q ↔ (bcirc Q)ᵀ * bcirc Q = 1 ∧ bcirc Q * (bcirc Q)ᵀ = 1 := by
  change (tProd (tTranspose Q) Q = tEye ℝ n ∧ tProd Q (tTranspose Q) = tEye ℝ n) ↔ _
  rw [← bcirc_inj, ← bcirc_inj, bcirc_tProd, bcirc_tProd, bcirc_tTranspose, bcirc_tEye]
  rfl

end BcircAlgebra

/-! ### 2. Block-Circulant Right Inverses and Full Row Rank -/

section RightTInverseExistence

variable {n lh r : ℕ} [NeZero r]

/-- Block cyclic shift matrix shifting the `Fin r` index by `+1`. -/
private def blockShiftMatrix (n : ℕ) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 - q.1 = 1 ∧ p.2 = q.2 then 1 else 0

private lemma blockShiftMatrix_mul_bcirc (A : Tensor3 ℝ n lh r) :
    blockShiftMatrix n * bcirc A = bcirc A * blockShiftMatrix lh := by
  ext ⟨t, i⟩ ⟨u, j⟩
  simp only [blockShiftMatrix, Matrix.mul_apply, Fintype.sum_prod_type, bcirc_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have hlhs : (∑ s : Fin r, ∑ k : Fin n, if t - s = 1 ∧ i = k then A k j (s - u) else 0) =
      A i j ((t - 1) - u) := by
    rw [Finset.sum_eq_single (t - 1)
      (fun s _ hs ↦ Finset.sum_eq_zero fun k _ ↦ by
        have hne : t - s ≠ 1 := fun h1 ↦ hs (by rw [← h1]; abel)
        simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have hrhs : (∑ s : Fin r, ∑ k : Fin lh, if s - u = 1 ∧ k = j then A i k (t - s) else 0) =
      A i j (t - (u + 1)) := by
    rw [Finset.sum_eq_single (u + 1)
      (fun s _ hs ↦ Finset.sum_eq_zero fun k _ ↦ by
        have hne : s - u ≠ 1 := fun h1 ↦ hs (by rw [← h1]; abel)
        simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [add_sub_cancel_left]
  rw [hlhs, hrhs]
  congr 1; abel

private lemma finOfNat_add (a b : ℕ) :
    Fin.ofNat r (a + b) = Fin.ofNat r a + Fin.ofNat r b := by
  ext
  simp [Fin.val_add, Nat.add_mod]

private lemma bcirc_foldBcirc_of_comm_shift {M : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ}
    (hcomm : blockShiftMatrix n * M = M * blockShiftMatrix n) :
    bcirc (foldBcirc M) = M := by
  have hdiag_eq : ∀ (k : ℕ) (i j : Fin n),
      M (Fin.ofNat r k, i) (Fin.ofNat r k, j) = M (0, i) (0, j) := by
    intro k
    induction k with
    | zero =>
      intro i j
      have h0 : Fin.ofNat r 0 = 0 := Fin.ext (Nat.zero_mod r)
      rw [h0]
    | succ k ih =>
      intro i j
      have hk1 : Fin.ofNat r (k + 1) = Fin.ofNat r k + 1 := by
        rw [finOfNat_add]; congr 1
      have h1 := congrFun (congrFun hcomm (Fin.ofNat r k + 1, i)) (Fin.ofNat r k, j)
      simp only [blockShiftMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
      have hl : (∑ s : Fin r, ∑ a : Fin n,
          if (Fin.ofNat r k + 1) - s = 1 ∧ i = a then M (s, a) (Fin.ofNat r k, j) else 0) =
          M (Fin.ofNat r k, i) (Fin.ofNat r k, j) := by
        rw [Finset.sum_eq_single (a := Fin.ofNat r k)
          (fun s _ hs ↦ Finset.sum_eq_zero fun a _ ↦ by
            have hne : (Fin.ofNat r k + 1) - s ≠ 1 := fun h ↦ hs (by
              have h' : Fin.ofNat r k + 1 = 1 + s := sub_eq_iff_eq_add.mp h
              rw [add_comm] at h'
              exact (add_left_cancel h').symm)
            simp only [hne, false_and, ↓reduceIte])
          (fun hm ↦ absurd (Finset.mem_univ _) hm),
          Finset.sum_eq_single (a := i)
            (fun a _ ha ↦ by simp only [Ne.symm ha, and_false, ↓reduceIte])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [add_sub_cancel_left, and_self, ↓reduceIte]
      have hr : (∑ s : Fin r, ∑ a : Fin n,
          if s - Fin.ofNat r k = 1 ∧ a = j then
            M (Fin.ofNat r k + 1, i) (s, a) else 0) =
          M (Fin.ofNat r k + 1, i) (Fin.ofNat r k + 1, j) := by
        rw [Finset.sum_eq_single (a := Fin.ofNat r k + 1)
          (fun s _ hs ↦ Finset.sum_eq_zero fun a _ ↦ by
            have hne : s - Fin.ofNat r k ≠ 1 := fun h ↦ hs (by rw [← h]; abel)
            simp only [hne, false_and, ↓reduceIte])
          (fun hm ↦ absurd (Finset.mem_univ _) hm),
          Finset.sum_eq_single (a := j) (fun a _ ha ↦ by simp only [ha, and_false, ↓reduceIte])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [add_sub_cancel_left, and_self, ↓reduceIte]
      rw [hl, hr] at h1
      rw [hk1, ← h1, ih i j]
  have hstep : ∀ (d : ℕ) (u : Fin r) (i j : Fin n),
      M (u + Fin.ofNat r d, i) (u, j) = M (Fin.ofNat r d, i) (0, j) := by
    intro d
    induction d with
    | zero =>
      intro u i j
      have h0 : Fin.ofNat r 0 = 0 := Fin.ext (Nat.zero_mod r)
      have hu : Fin.ofNat r u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      rw [h0, add_zero, ← hu]
      exact hdiag_eq u.val i j
    | succ d ih =>
      have hshift_one : ∀ (v : Fin r) (i j : Fin n),
          M (v + Fin.ofNat r d, i) (v - 1, j) = M (v + Fin.ofNat r (d + 1), i) (v, j) := by
        intro v i j
        have hd1 : Fin.ofNat r (d + 1) = Fin.ofNat r d + 1 := by
          rw [finOfNat_add]; congr 1
        have h1 := congrFun (congrFun hcomm (v + Fin.ofNat r (d + 1), i)) (v - 1, j)
        simp only [blockShiftMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
        have hl : (∑ s : Fin r, ∑ k : Fin n,
            if (v + Fin.ofNat r (d + 1)) - s = 1 ∧ i = k then M (s, k) (v - 1, j) else 0) =
            M (v + Fin.ofNat r d, i) (v - 1, j) := by
          rw [Finset.sum_eq_single (a := v + Fin.ofNat r d)
            (fun s _ hs ↦ Finset.sum_eq_zero fun k _ ↦ by
              have hne : (v + Fin.ofNat r (d + 1)) - s ≠ 1 := fun h ↦ hs (by
                have h' : 1 + (v + Fin.ofNat r d) = 1 + s := by
                  have h1' : v + Fin.ofNat r (d + 1) = 1 + s := sub_eq_iff_eq_add.mp h
                  rw [hd1, ← add_assoc, add_comm (v + Fin.ofNat r d) 1] at h1'
                  exact h1'
                exact (add_left_cancel h').symm)
              simp only [hne, false_and, ↓reduceIte])
            (fun hm ↦ absurd (Finset.mem_univ _) hm),
            Finset.sum_eq_single (a := i)
              (fun k _ hk ↦ by simp only [Ne.symm hk, and_false, ↓reduceIte])
              (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          have hsub : (v + Fin.ofNat r (d + 1)) - (v + Fin.ofNat r d) = 1 := by
            rw [hd1]; abel
          simp only [hsub, and_self, ↓reduceIte]
        have hr : (∑ s : Fin r, ∑ k : Fin n,
            if s - (v - 1) = 1 ∧ k = j then M (v + Fin.ofNat r (d + 1), i) (s, k) else 0) =
            M (v + Fin.ofNat r (d + 1), i) (v, j) := by
          rw [Finset.sum_eq_single (a := v)
            (fun s _ hs ↦ Finset.sum_eq_zero fun k _ ↦ by
              have hne : s - (v - 1) ≠ 1 := fun h ↦ hs (by
                have h' : s = 1 + (v - 1) := sub_eq_iff_eq_add.mp h
                rw [h']; abel)
              simp only [hne, false_and, ↓reduceIte])
            (fun hm ↦ absurd (Finset.mem_univ _) hm),
            Finset.sum_eq_single (a := j) (fun k _ hk ↦ by simp only [hk, and_false, ↓reduceIte])
              (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp only [sub_sub_self, and_self, ↓reduceIte]
        rw [hl, hr] at h1
        exact h1
      have hstep_nat : ∀ (k : ℕ) (i j : Fin n),
          M (Fin.ofNat r k + Fin.ofNat r (d + 1), i) (Fin.ofNat r k, j) =
            M (Fin.ofNat r (d + 1), i) (0, j) := by
        intro k
        induction k with
        | zero =>
          intro i j
          have h0 : Fin.ofNat r 0 = (0 : Fin r) := rfl
          rw [h0, zero_add]
        | succ k ihk =>
          intro i j
          have hk1 : Fin.ofNat r (k + 1) - 1 = Fin.ofNat r k := by
            rw [finOfNat_add]; exact add_sub_cancel_right _ _
          have hshift := hshift_one (Fin.ofNat r (k + 1)) i j
          rw [hk1] at hshift
          have hassoc : Fin.ofNat r (k + 1) + Fin.ofNat r d =
              Fin.ofNat r k + Fin.ofNat r (d + 1) := by
            rw [finOfNat_add, finOfNat_add]; abel
          rw [hassoc] at hshift
          exact hshift.symm.trans (ihk i j)
      intro u i j
      have hu : Fin.ofNat r (u : ℕ) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have h := hstep_nat (u : ℕ) i j
      rw [hu] at h
      exact h
  ext ⟨t, i⟩ ⟨u, j⟩
  simp only [bcirc_apply, foldBcirc_apply]
  have h := hstep ((t - u : Fin r) : ℕ) u i j
  have hcast : Fin.ofNat r ((t - u : Fin r) : ℕ) = t - u :=
    Fin.ext (Nat.mod_eq_of_lt (t - u).isLt)
  rw [hcast, add_sub_cancel] at h
  exact h.symm

/-- If `bcirc X₀` has full row rank `n * r`, then `X₀` admits a right T-inverse `X₀_dag`
(`X₀ ⋆ X₀_dag = I_n`). -/
theorem exists_isRightTInverse_of_rank_bcirc_eq {X₀ : Tensor3 ℝ n lh r}
    (hrank : (bcirc X₀).rank = n * r) :
    ∃ X₀_dag : Tensor3 ℝ lh n r, IsRightTInverse X₀ X₀_dag := by
  let B : Matrix (Fin r × Fin n) (Fin r × Fin lh) ℝ := bcirc X₀
  let G : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ := B * Bᵀ
  have hBT_inj : Function.Injective Bᵀ.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hrank,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hG_inj : Function.Injective G.mulVec := by
    intro y₁ y₂ hy
    have hy0 : G *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
    have hdot : (y₁ - y₂) ⬝ᵥ (G *ᵥ (y₁ - y₂)) = 0 := by rw [hy0, dotProduct_zero]
    have hnorm : (Bᵀ *ᵥ (y₁ - y₂)) ⬝ᵥ (Bᵀ *ᵥ (y₁ - y₂)) = 0 := by
      dsimp only [G] at hdot
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose,
        ← Matrix.dotProduct_mulVec] at hdot
      exact hdot
    have hBT0 : Bᵀ *ᵥ (y₁ - y₂) = Bᵀ *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; exact dotProduct_self_eq_zero.mp hnorm
    exact sub_eq_zero.mp (hBT_inj hBT0)
  have hGdet : G.det ≠ 0 := by
    intro hdet0
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hy1 : G *ᵥ y = G *ᵥ 0 := by rw [hy0, Matrix.mulVec_zero]
    exact hy_ne (hG_inj hy1)
  have hGunit : IsUnit G.det := Ne.isUnit hGdet
  have hG_eq : G = bcirc (tProd X₀ (tTranspose X₀)) := by
    dsimp only [G, B]
    rw [bcirc_tProd, bcirc_tTranspose]
    rfl
  have hGcomm : blockShiftMatrix n * G = G * blockShiftMatrix n := by
    rw [hG_eq]; exact blockShiftMatrix_mul_bcirc _
  have hGinv_comm : blockShiftMatrix n * G⁻¹ = G⁻¹ * blockShiftMatrix n := by
    calc blockShiftMatrix n * G⁻¹
        = G⁻¹ * (G * blockShiftMatrix n) * G⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hGunit, Matrix.one_mul]
      _ = G⁻¹ * (blockShiftMatrix n * G) * G⁻¹ := by rw [← hGcomm]
      _ = G⁻¹ * blockShiftMatrix n := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hGunit,
            Matrix.mul_one]
  refine ⟨tProd (tTranspose X₀) (foldBcirc G⁻¹), ?_⟩
  rw [isRightTInverse_iff_bcirc_mul, bcirc_tProd, bcirc_foldBcirc_of_comm_shift hGinv_comm]
  have hB_prod : bcirc X₀ * (bcirc (tTranspose X₀) * G⁻¹) = B * (Bᵀ * G⁻¹) := by
    dsimp only [B]; rw [bcirc_tTranspose]; rfl
  rw [hB_prod, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv G hGunit

/-- If `(bcirc X₀).rank < n * r`, no right T-inverse of `X₀` can exist. -/
theorem not_exists_isRightTInverse_of_rank_bcirc_lt {X₀ : Tensor3 ℝ n lh r}
    (hrank : (bcirc X₀).rank < n * r) :
    ¬ ∃ X₀_dag : Tensor3 ℝ lh n r, IsRightTInverse X₀ X₀_dag := by
  rintro ⟨X₀_dag, hdag⟩
  rw [isRightTInverse_iff_bcirc_mul] at hdag
  have hle : (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ).rank ≤ (bcirc X₀).rank := by
    rw [← hdag]
    exact Matrix.rank_mul_le_left (bcirc X₀) (bcirc X₀_dag)
  rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  have h1 : r * n = n * r := mul_comm r n
  omega

end RightTInverseExistence

end Papers.arxiv_2410_20541
