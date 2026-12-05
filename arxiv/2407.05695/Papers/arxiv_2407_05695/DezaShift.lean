module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Circulant Shift, Back-Identity, and Kronecker Matrices for the Deza Graph Construction

This module formalizes the Kronecker-product helpers, the all-ones matrix `J`, the circulant shift
matrix `U`, the back-identity matrix `R`, Lemma 1 (`R U^a R = U^{-a}` and symmetry of `U^a R`),
and the `m`-fold Kronecker shift and back-identity matrices from Appendix A of Dean Crnković,
Keita Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob, *Constructions of self-orthogonal and
LCD subspace codes* (`arXiv:2407.05695`), under standard Lean axioms.

## Main Definitions

- `allOnes`: the integer all-ones square matrix `J`.
- `shiftMat`, `shiftMat_zmodPow`, `backIdMat`: the circulant shift matrix `U`, its `ZMod n`-indexed
  powers `U^a`, and the back-identity matrix `R`.
- `kronShift`, `kronBackId`: the `m`-fold Kronecker products `⊗_{i=1}^m U^{γ_i}` and
  `⊗_{i=1}^m R` associated to a `ZMod p`-linear equivalence `F ≃ₗ[ZMod p] (Fin m → ZMod p)`.

## Main Results

- `lemma_UR_conj`, `lemma_UR_symm`: Lemma 1 (`R U^a R = U^{-a}` and symmetry of `U^a R`).
- `kronShift_mul`, `kronShift_transpose`, `sum_kronShift`,
  `kronBackId_mul_kronShift_mul_kronBackId`, `kronShift_mul_kronBackId_mul`,
  `kronShift_mul_kronBackId_symm`, `sum_kronShift_mul_kronBackId`.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix Kronecker

public section

/-! ### Kronecker Sum, Transpose, and Indicator Helpers -/

/-- Transpose distributes over the Kronecker product `⊗ₖ`. -/
lemma kronecker_transpose {l m n p α : Type*} [Mul α] (A : Matrix l m α) (B : Matrix n p α) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (Matrix.kroneckerMap_transpose (· * ·) A B).symm

/-- Finite sums distribute on the left of `⊗ₖ`. -/
lemma sum_kronecker {ι l m n p α : Type*} [NonUnitalNonAssocSemiring α] (s : Finset ι)
    (f : ι → Matrix l m α) (B : Matrix n p α) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- Finite sums distribute on the right of `⊗ₖ`. -/
lemma kronecker_sum {ι l m n p α : Type*} [NonUnitalNonAssocSemiring α] (s : Finset ι)
    (A : Matrix l m α) (g : ι → Matrix n p α) :
    A ⊗ₖ (∑ i ∈ s, g i) = ∑ i ∈ s, A ⊗ₖ g i := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Product of `0`/`1` indicators of pointwise equality `f i = g i` equals the `0`/`1` indicator of
function equality `f = g`. -/
lemma prod_ite_eq_ite_forall {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    (∏ i : ι, if f i = g i then (1 : ℤ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    have hne : ∃ i : ι, f i ≠ g i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun hp ↦ absurd hp hi)

/-! ### All-Ones Matrix -/

/-- The integer all-ones square matrix indexed by `α`. -/
def allOnes (α : Type*) : Matrix α α ℤ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnes`. -/
lemma allOnes_def (α : Type*) : allOnes α = Matrix.of fun _ _ ↦ (1 : ℤ) := by
  rfl

/-- Every entry of `allOnes α` equals `1`. -/
@[simp]
lemma allOnes_apply (α : Type*) (i j : α) : allOnes α i j = 1 := by
  rfl

/-- `allOnes α` is symmetric. -/
@[simp]
lemma allOnes_transpose (α : Type*) : (allOnes α)ᵀ = allOnes α := by
  ext i j
  simp

/-- The square of `allOnes α` is `(Fintype.card α : ℤ) • allOnes α`. -/
lemma allOnes_mul_allOnes (α : Type*) [Fintype α] :
    allOnes α * allOnes α = (Fintype.card α : ℤ) • allOnes α := by
  ext i j
  simp [Matrix.mul_apply]

/-- The Kronecker product of two all-ones matrices is the all-ones matrix on the product. -/
lemma allOnes_kronecker_allOnes (α β : Type*) :
    allOnes α ⊗ₖ allOnes β = allOnes (α × β) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-! ### Circulant Shift and Back-Identity Matrices (Lemma 1) -/

/-- The circulant shift matrix `U` of order `n` with first row `(0, 1, 0, ..., 0)`. -/
def shiftMat (n : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Definitional unfolding of `shiftMat`. -/
lemma shiftMat_def (n : ℕ) :
    shiftMat n = Matrix.of fun i j ↦ if j = i + 1 then (1 : ℤ) else 0 := by
  rfl

/-- Entry formula for `shiftMat`. -/
@[simp]
lemma shiftMat_apply (n : ℕ) (i j : ZMod n) :
    shiftMat n i j = if j = i + 1 then 1 else 0 := by
  rfl

/-- Entry formula for natural powers of `shiftMat n`. -/
lemma shiftMat_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i j : ZMod n) :
    ((shiftMat n) ^ k) i j = if j = i + (k : ZMod n) then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, add_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum :
        ∑ l : ZMod n, ((shiftMat n) ^ k) i l * shiftMat n l j =
          ∑ l : ZMod n, if l = i + (k : ZMod n) then shiftMat n l j else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ih l]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ (i + (k : ZMod n))]
    simp [Nat.cast_add, add_assoc]

/-- The `a`-th power of the circulant shift matrix `shiftMat n`, indexed by `a : ZMod n`. -/
def shiftMat_zmodPow (n : ℕ) [NeZero n] (a : ZMod n) : Matrix (ZMod n) (ZMod n) ℤ :=
  (shiftMat n) ^ a.val

/-- Definitional unfolding of `shiftMat_zmodPow`. -/
lemma shiftMat_zmodPow_def (n : ℕ) [NeZero n] (a : ZMod n) :
    shiftMat_zmodPow n a = (shiftMat n) ^ a.val := by
  rfl

/-- Entry formula for `shiftMat_zmodPow`. -/
@[simp]
lemma shiftMat_zmodPow_apply {n : ℕ} [NeZero n] (a i j : ZMod n) :
    shiftMat_zmodPow n a i j = if j = i + a then 1 else 0 := by
  rw [shiftMat_zmodPow_def, shiftMat_pow_apply, ZMod.natCast_zmod_val]

/-- Multiplication law for `shiftMat_zmodPow`. -/
lemma shiftMat_zmodPow_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    shiftMat_zmodPow n a * shiftMat_zmodPow n b = shiftMat_zmodPow n (a + b) := by
  ext i j
  rw [Matrix.mul_apply, shiftMat_zmodPow_apply]
  have hsum :
      ∑ l : ZMod n, shiftMat_zmodPow n a i l * shiftMat_zmodPow n b l j =
        ∑ l : ZMod n, if l = i + a then shiftMat_zmodPow n b l j else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [shiftMat_zmodPow_apply]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ (i + a)]
  simp [add_assoc]

/-- The zeroth power `shiftMat_zmodPow n 0` is the identity matrix. -/
@[simp]
lemma shiftMat_zmodPow_zero {n : ℕ} [NeZero n] :
    shiftMat_zmodPow n 0 = 1 := by
  ext i j
  simp only [shiftMat_zmodPow_apply, add_zero, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Transpose law for `shiftMat_zmodPow`. -/
@[simp]
lemma shiftMat_zmodPow_transpose {n : ℕ} [NeZero n] (a : ZMod n) :
    (shiftMat_zmodPow n a)ᵀ = shiftMat_zmodPow n (-a) := by
  ext i j
  simp only [Matrix.transpose_apply, shiftMat_zmodPow_apply]
  have hiff : i = j + a ↔ j = i + -a := by
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> abel
  simp [hiff]

/-- The sum of all shifts `shiftMat_zmodPow n a` over `a : ZMod n` is the all-ones matrix. -/
lemma sum_shiftMat_zmodPow {n : ℕ} [NeZero n] :
    ∑ a : ZMod n, shiftMat_zmodPow n a = allOnes (ZMod n) := by
  ext i j
  rw [Matrix.sum_apply, allOnes_apply]
  have hsum :
      ∑ a : ZMod n, shiftMat_zmodPow n a i j =
        ∑ a : ZMod n, if a = j - i then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [shiftMat_zmodPow_apply]
    have hiff : j = i + a ↔ a = j - i := by
      constructor <;> intro h <;> [rw [h]; rw [h]] <;> abel
    simp [hiff]
  rw [hsum]
  simp

/-- The back-identity matrix `R` of order `n` indexed by `ZMod n`. -/
def backIdMat (n : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j ↦ if i + j = -1 then 1 else 0

/-- Definitional unfolding of `backIdMat`. -/
lemma backIdMat_def (n : ℕ) :
    backIdMat n = Matrix.of fun i j ↦ if i + j = -1 then (1 : ℤ) else 0 := by
  rfl

/-- Entry formula for `backIdMat`. -/
@[simp]
lemma backIdMat_apply (n : ℕ) (i j : ZMod n) :
    backIdMat n i j = if i + j = -1 then 1 else 0 := by
  rfl

/-- `backIdMat n` is symmetric. -/
@[simp]
lemma backIdMat_transpose (n : ℕ) : (backIdMat n)ᵀ = backIdMat n := by
  ext i j
  simp [add_comm]

/-- `backIdMat n` is an involution: `R * R = 1`. -/
lemma backIdMat_mul_self {n : ℕ} [NeZero n] :
    backIdMat n * backIdMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ l : ZMod n, backIdMat n i l * backIdMat n l j =
        ∑ l : ZMod n, if l = -1 - i then backIdMat n l j else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hiff : i + l = -1 ↔ l = -1 - i := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    rw [backIdMat_apply]
    by_cases hl : l = -1 - i <;> simp [hiff, hl]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (-1 - i)]
  simp only [Finset.mem_univ, ↓reduceIte, backIdMat_apply]
  have hiff : -1 - i + j = -1 ↔ i = j := by
    constructor
    · intro h
      calc
        i = i + (-1 - i + j) + 1 := by rw [h]; abel
        _ = j := by abel
    · intro h
      subst h
      abel
  simp [hiff]

/-- Entry formula for `(shiftMat p) ^ a.val * backIdMat p`. -/
lemma shiftMat_pow_mul_backIdMat_apply {p : ℕ} [NeZero p] (a i j : ZMod p) :
    ((shiftMat p) ^ a.val * backIdMat p) i j = if i + a + j = -1 then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ l : ZMod p, ((shiftMat p) ^ a.val) i l * backIdMat p l j =
        ∑ l : ZMod p, if l = i + a then backIdMat p l j else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [shiftMat_pow_apply, ZMod.natCast_zmod_val]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ (i + a)]
  simp

/-- Part 1 of Lemma 1 (`R U^a R = U^{-a}`), holding for all `p ≥ 1`. -/
theorem lemma_UR_conj {p : ℕ} [NeZero p] (a : ZMod p) :
    backIdMat p * (shiftMat p) ^ a.val * backIdMat p = (shiftMat p) ^ (-a).val := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, shiftMat_pow_apply, ZMod.natCast_zmod_val]
  have hsum :
      ∑ l : ZMod p, backIdMat p i l * ((shiftMat p) ^ a.val * backIdMat p) l j =
        ∑ l : ZMod p, if l = -1 - i then ((shiftMat p) ^ a.val * backIdMat p) l j else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hiff : i + l = -1 ↔ l = -1 - i := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    rw [backIdMat_apply]
    by_cases hl : l = -1 - i <;> simp [hiff, hl]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (-1 - i)]
  simp only [Finset.mem_univ, ↓reduceIte, shiftMat_pow_mul_backIdMat_apply]
  have hiff : -1 - i + a + j = -1 ↔ j = i + -a := by
    constructor
    · intro h
      calc
        j = (-1 - i + a + j) + (1 + i - a) := by abel
        _ = i + -a := by rw [h]; abel
    · intro h
      rw [h]
      abel
  simp [hiff]

/-- Part 2 of Lemma 1 (`U^a R` is symmetric), holding for all `p ≥ 1`. -/
theorem lemma_UR_symm {p : ℕ} [NeZero p] (a : ZMod p) :
    ((shiftMat p) ^ a.val * backIdMat p).IsSymm := by
  rw [Matrix.IsSymm]
  calc
    ((shiftMat p) ^ a.val * backIdMat p)ᵀ
        = (backIdMat p)ᵀ * (shiftMat_zmodPow p a)ᵀ := by
            rw [Matrix.transpose_mul, shiftMat_zmodPow_def]
    _ = backIdMat p * (shiftMat p) ^ (-a).val := by
            rw [backIdMat_transpose, shiftMat_zmodPow_transpose, shiftMat_zmodPow_def]
    _ = backIdMat p * (backIdMat p * (shiftMat p) ^ a.val * backIdMat p) := by
            rw [lemma_UR_conj]
    _ = (backIdMat p * backIdMat p) * (shiftMat p) ^ a.val * backIdMat p := by
            simp [Matrix.mul_assoc]
    _ = (shiftMat p) ^ a.val * backIdMat p := by
            rw [backIdMat_mul_self, one_mul]

/-! ### Finite-Field Kronecker Matrices `kronShift` and `kronBackId` -/

/-- The `m`-fold Kronecker product `⊗_{i=1}^m U^{γ_i}` associated to a `ZMod p`-linear equivalence
`e : F ≃ₗ[ZMod p] (Fin m → ZMod p)`. -/
def kronShift {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    Matrix (Fin m → ZMod p) (Fin m → ZMod p) ℤ :=
  Matrix.of fun x y ↦ ∏ i : Fin m, ((shiftMat p) ^ (e γ i).val) (x i) (y i)

/-- Definitional unfolding of `kronShift`. -/
lemma kronShift_def {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    kronShift e γ =
      Matrix.of fun x y ↦ ∏ i : Fin m, ((shiftMat p) ^ (e γ i).val) (x i) (y i) := by
  rfl

/-- Product entry formula for `kronShift`. -/
lemma kronShift_apply {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) (x y : Fin m → ZMod p) :
    kronShift e γ x y = ∏ i : Fin m, ((shiftMat p) ^ (e γ i).val) (x i) (y i) := by
  rfl

/-- Indicator entry formula for `kronShift`: `kronShift e γ x y = 1` iff `y = x + e γ`. -/
@[simp]
lemma kronShift_apply_eq_ite {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) (x y : Fin m → ZMod p) :
    kronShift e γ x y = if y = x + e γ then 1 else 0 := by
  rw [kronShift_apply]
  have hprod :
      ∏ i : Fin m, ((shiftMat p) ^ (e γ i).val) (x i) (y i) =
        ∏ i : Fin m, if y i = x i + e γ i then (1 : ℤ) else 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [shiftMat_pow_apply, ZMod.natCast_zmod_val]
  rw [hprod]
  exact prod_ite_eq_ite_forall y (x + e γ)

/-- `kronShift e 0` is the identity matrix. -/
@[simp]
lemma kronShift_zero {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) :
    kronShift e 0 = 1 := by
  ext x y
  simp only [kronShift_apply_eq_ite, map_zero, add_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Multiplication law for `kronShift`. -/
lemma kronShift_mul {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ δ : F) :
    kronShift e γ * kronShift e δ = kronShift e (γ + δ) := by
  ext x y
  rw [Matrix.mul_apply, kronShift_apply_eq_ite]
  have hsum :
      ∑ z : Fin m → ZMod p, kronShift e γ x z * kronShift e δ z y =
        ∑ z : Fin m → ZMod p, if z = x + e γ then kronShift e δ z y else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [kronShift_apply_eq_ite]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ (x + e γ)]
  simp [map_add, add_assoc]

/-- Transpose law for `kronShift`. -/
@[simp]
lemma kronShift_transpose {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    (kronShift e γ)ᵀ = kronShift e (-γ) := by
  ext x y
  simp only [Matrix.transpose_apply, kronShift_apply_eq_ite, map_neg]
  have hiff : x = y + e γ ↔ y = x + -e γ := by
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> abel
  simp [hiff]

/-- The sum of `kronShift e γ` over all `γ : F` is the all-ones matrix. -/
lemma sum_kronShift {F : Type*} [AddCommGroup F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) :
    ∑ γ : F, kronShift e γ = allOnes (Fin m → ZMod p) := by
  classical
  ext x y
  rw [Matrix.sum_apply, allOnes_apply]
  have hsum :
      ∑ γ : F, kronShift e γ x y =
        ∑ γ : F, if γ = e.symm (y - x) then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [kronShift_apply_eq_ite]
    have hiff : y = x + e γ ↔ γ = e.symm (y - x) := by
      constructor
      · intro h
        apply e.injective
        simp [h]
      · intro h
        rw [h, LinearEquiv.apply_symm_apply]
        abel
    simp [hiff]
  rw [hsum]
  simp

/-- Right multiplication of `kronShift e γ` by the all-ones matrix yields the all-ones matrix. -/
lemma kronShift_mul_allOnes {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    kronShift e γ * allOnes (Fin m → ZMod p) = allOnes (Fin m → ZMod p) := by
  ext x y
  rw [Matrix.mul_apply, allOnes_apply]
  have hsum :
      ∑ z : Fin m → ZMod p, kronShift e γ x z * allOnes (Fin m → ZMod p) z y =
        ∑ z : Fin m → ZMod p, if z = x + e γ then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [kronShift_apply_eq_ite]
  rw [hsum]
  simp

/-- Left multiplication of `kronShift e γ` by the all-ones matrix yields the all-ones matrix. -/
lemma allOnes_mul_kronShift {F : Type*} [AddCommGroup F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    allOnes (Fin m → ZMod p) * kronShift e γ = allOnes (Fin m → ZMod p) := by
  ext x y
  rw [Matrix.mul_apply, allOnes_apply]
  have hsum :
      ∑ z : Fin m → ZMod p, allOnes (Fin m → ZMod p) x z * kronShift e γ z y =
        ∑ z : Fin m → ZMod p, if z = y - e γ then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [allOnes_apply, one_mul, kronShift_apply_eq_ite]
    have hiff : y = z + e γ ↔ z = y - e γ := by
      constructor <;> intro h <;> [rw [h]; rw [h]] <;> abel
    simp [hiff]
  rw [hsum]
  simp

/-- The `m`-fold Kronecker product `⊗_{i=1}^m R` of the order-`p` back-identity matrix. -/
def kronBackId (p m : ℕ) : Matrix (Fin m → ZMod p) (Fin m → ZMod p) ℤ :=
  Matrix.of fun x y ↦ ∏ i : Fin m, backIdMat p (x i) (y i)

/-- Definitional unfolding of `kronBackId`. -/
lemma kronBackId_def (p m : ℕ) :
    kronBackId p m = Matrix.of fun x y ↦ ∏ i : Fin m, backIdMat p (x i) (y i) := by
  rfl

/-- Product entry formula for `kronBackId`. -/
lemma kronBackId_apply (p m : ℕ) (x y : Fin m → ZMod p) :
    kronBackId p m x y = ∏ i : Fin m, backIdMat p (x i) (y i) := by
  rfl

/-- Indicator entry formula for `kronBackId`: entry `(x, y)` is `1` iff `x + y = fun _ ↦ -1`. -/
@[simp]
lemma kronBackId_apply_eq_ite (p m : ℕ) (x y : Fin m → ZMod p) :
    kronBackId p m x y = if x + y = (fun _ ↦ -1) then 1 else 0 := by
  rw [kronBackId_apply]
  have hprod :
      ∏ i : Fin m, backIdMat p (x i) (y i) =
        ∏ i : Fin m, if x i + y i = -1 then (1 : ℤ) else 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ backIdMat_apply p (x i) (y i)
  rw [hprod]
  exact prod_ite_eq_ite_forall (x + y) (fun _ ↦ -1)

/-- `kronBackId p m` is symmetric. -/
@[simp]
lemma kronBackId_transpose (p m : ℕ) : (kronBackId p m)ᵀ = kronBackId p m := by
  ext x y
  simp [add_comm]

/-- `kronBackId p m` is an involution. -/
lemma kronBackId_mul_self {p m : ℕ} [NeZero p] :
    kronBackId p m * kronBackId p m = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ z : Fin m → ZMod p, kronBackId p m x z * kronBackId p m z y =
        ∑ z : Fin m → ZMod p, if z = (fun _ ↦ -1) - x then kronBackId p m z y else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hiff : x + z = (fun _ ↦ -1) ↔ z = (fun _ ↦ -1) - x := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    rw [kronBackId_apply_eq_ite]
    by_cases hz : z = (fun _ ↦ -1) - x <;> simp [hiff, hz]
  rw [hsum, Finset.sum_ite_eq' Finset.univ ((fun _ ↦ -1) - x)]
  simp only [Finset.mem_univ, ↓reduceIte, kronBackId_apply_eq_ite]
  have hiff : (fun _ : Fin m ↦ (-1 : ZMod p)) - x + y = (fun _ ↦ -1) ↔ x = y := by
    constructor
    · intro h
      funext i
      have hi : (-1 : ZMod p) - x i + y i = -1 := congrFun h i
      calc
        x i = x i + (-1 - x i + y i) + 1 := by rw [hi]; abel
        _ = y i := by abel
    · intro h
      subst h
      abel
  simp [hiff]

/-- Indicator entry formula for `kronShift e γ * kronBackId p m`. -/
lemma kronShift_mul_kronBackId_apply_eq_ite {F : Type*} [AddCommGroup F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F)
    (x y : Fin m → ZMod p) :
    (kronShift e γ * kronBackId p m) x y = if x + e γ + y = (fun _ ↦ -1) then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ z : Fin m → ZMod p, kronShift e γ x z * kronBackId p m z y =
        ∑ z : Fin m → ZMod p, if z = x + e γ then kronBackId p m z y else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [kronShift_apply_eq_ite]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ (x + e γ)]
  simp

/-- Product entry formula confirming that `kronShift e γ * kronBackId p m` equals the literal
Kronecker product `⊗_{i=1}^m (U^{γ_i} R)`. -/
lemma kronShift_mul_kronBackId_apply_prod {F : Type*} [AddCommGroup F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F)
    (x y : Fin m → ZMod p) :
    (kronShift e γ * kronBackId p m) x y =
      ∏ i : Fin m, ((shiftMat p) ^ (e γ i).val * backIdMat p) (x i) (y i) := by
  rw [kronShift_mul_kronBackId_apply_eq_ite]
  have hprod :
      ∏ i : Fin m, ((shiftMat p) ^ (e γ i).val * backIdMat p) (x i) (y i) =
        ∏ i : Fin m, if x i + e γ i + y i = -1 then (1 : ℤ) else 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact shiftMat_pow_mul_backIdMat_apply (e γ i) (x i) (y i)
  rw [hprod]
  exact (prod_ite_eq_ite_forall (x + e γ + y) (fun _ ↦ -1)).symm

/-- Conjugation law for `kronBackId` and `kronShift`. -/
lemma kronBackId_mul_kronShift_mul_kronBackId {F : Type*} [AddCommGroup F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    kronBackId p m * kronShift e γ * kronBackId p m = kronShift e (-γ) := by
  ext x y
  rw [Matrix.mul_assoc, Matrix.mul_apply, kronShift_apply_eq_ite, map_neg]
  have hsum :
      ∑ z : Fin m → ZMod p, kronBackId p m x z * (kronShift e γ * kronBackId p m) z y =
        ∑ z : Fin m → ZMod p,
          if z = (fun _ ↦ -1) - x then (kronShift e γ * kronBackId p m) z y else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hiff : x + z = (fun _ ↦ -1) ↔ z = (fun _ ↦ -1) - x := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    rw [kronBackId_apply_eq_ite]
    by_cases hz : z = (fun _ ↦ -1) - x <;> simp [hiff, hz]
  rw [hsum, Finset.sum_ite_eq' Finset.univ ((fun _ ↦ -1) - x)]
  simp only [Finset.mem_univ, ↓reduceIte, kronShift_mul_kronBackId_apply_eq_ite]
  have hiff : (fun _ : Fin m ↦ (-1 : ZMod p)) - x + e γ + y = (fun _ ↦ -1) ↔ y = x + -e γ := by
    constructor
    · intro h
      funext i
      have hi : (-1 : ZMod p) - x i + e γ i + y i = -1 := congrFun h i
      calc
        y i = (-1 - x i + e γ i + y i) + (1 + x i - e γ i) := by abel
        _ = x i + -e γ i := by rw [hi]; abel
    · intro h
      rw [h]
      abel
  simp [hiff]

/-- Product of two `kronShift e _ * kronBackId p m` matrices simplifies to a single `kronShift`. -/
lemma kronShift_mul_kronBackId_mul {F : Type*} [AddCommGroup F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ δ : F) :
    (kronShift e γ * kronBackId p m) * (kronShift e δ * kronBackId p m) =
      kronShift e (γ - δ) := by
  calc
    (kronShift e γ * kronBackId p m) * (kronShift e δ * kronBackId p m)
        = kronShift e γ * (kronBackId p m * kronShift e δ * kronBackId p m) := by
            simp [Matrix.mul_assoc]
    _ = kronShift e γ * kronShift e (-δ) := by
            rw [kronBackId_mul_kronShift_mul_kronBackId]
    _ = kronShift e (γ - δ) := by
            rw [kronShift_mul, sub_eq_add_neg]

/-- `kronShift e γ * kronBackId p m` is symmetric. -/
lemma kronShift_mul_kronBackId_symm {F : Type*} [AddCommGroup F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (γ : F) :
    (kronShift e γ * kronBackId p m).IsSymm := by
  rw [Matrix.IsSymm]
  calc
    (kronShift e γ * kronBackId p m)ᵀ
        = (kronBackId p m)ᵀ * (kronShift e γ)ᵀ := Matrix.transpose_mul _ _
    _ = kronBackId p m * kronShift e (-γ) := by rw [kronBackId_transpose, kronShift_transpose]
    _ = kronBackId p m * (kronBackId p m * kronShift e γ * kronBackId p m) := by
            rw [kronBackId_mul_kronShift_mul_kronBackId]
    _ = (kronBackId p m * kronBackId p m) * kronShift e γ * kronBackId p m := by
            simp [Matrix.mul_assoc]
    _ = kronShift e γ * kronBackId p m := by rw [kronBackId_mul_self, one_mul]

/-- Right multiplication of `kronBackId p m` by `allOnes` yields `allOnes`. -/
lemma kronBackId_mul_allOnes {p m : ℕ} [NeZero p] :
    kronBackId p m * allOnes (Fin m → ZMod p) = allOnes (Fin m → ZMod p) := by
  ext x y
  rw [Matrix.mul_apply, allOnes_apply]
  have hsum :
      ∑ z : Fin m → ZMod p, kronBackId p m x z * allOnes (Fin m → ZMod p) z y =
        ∑ z : Fin m → ZMod p, if z = (fun _ ↦ -1) - x then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [allOnes_apply, mul_one, kronBackId_apply_eq_ite]
    have hiff : x + z = (fun _ ↦ -1) ↔ z = (fun _ ↦ -1) - x := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    simp [hiff]
  rw [hsum]
  simp

/-- Left multiplication of `kronBackId p m` by `allOnes` yields `allOnes`. -/
lemma allOnes_mul_kronBackId {p m : ℕ} [NeZero p] :
    allOnes (Fin m → ZMod p) * kronBackId p m = allOnes (Fin m → ZMod p) := by
  ext x y
  rw [Matrix.mul_apply, allOnes_apply]
  have hsum :
      ∑ z : Fin m → ZMod p, allOnes (Fin m → ZMod p) x z * kronBackId p m z y =
        ∑ z : Fin m → ZMod p, if z = (fun _ ↦ -1) - y then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [allOnes_apply, one_mul, kronBackId_apply_eq_ite]
    have hiff : z + y = (fun _ ↦ -1) ↔ z = (fun _ ↦ -1) - y := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    simp [hiff]
  rw [hsum]
  simp

/-- The sum of `kronShift e γ * kronBackId p m` over all `γ : F` is the all-ones matrix. -/
lemma sum_kronShift_mul_kronBackId {F : Type*} [AddCommGroup F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) :
    ∑ γ : F, kronShift e γ * kronBackId p m = allOnes (Fin m → ZMod p) := by
  rw [← Finset.sum_mul, sum_kronShift, allOnes_mul_kronBackId]

end

end Papers.arxiv_2407_05695
