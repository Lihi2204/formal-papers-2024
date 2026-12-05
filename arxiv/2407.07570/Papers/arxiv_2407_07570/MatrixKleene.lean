module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07570.FormalPowerSeries

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite Matrix Kleene `S`-Algebras

This module constructs the canonical `KleeneAlgebra` and `KleeneSAlgebra` structures on finite
square matrices `KMatrix ι ι K` over any Kleene (`S`-)algebra `K`, following Conway (1971) and
Kozen (1994), and proves the block-star, reindexing, homomorphism-preservation, and rectangular
bisimulation laws needed for the unconditional proof of Ésik and Kuich's completeness theorem.

## Main definitions

* `KMatrix m n K`: rectangular `m × n` matrices with entries in `K`.
* `KMatrix.fromBlocks`, `toBlock₁₁`, `toBlock₁₂`, `toBlock₂₁`, `toBlock₂₂`: block decomposition.
* `KMatrix.instKleeneAlgebra`, `KMatrix.instKleeneSAlgebra`: canonical Kleene (`S`-)algebra
  structure on finite square matrices `KMatrix ι ι K`.
* `copoKleeneAlgebraOfIdem`: Kleene algebra structure on a finite additively idempotent
  copo-semiring `S` with `s∗ = copoStar s`.

## Main results

* `KMatrix.kstar_fromBlocks_eq`, `KMatrix.kstar_fromBlocks_diag`,
  `KMatrix.kstar_fromBlocks_upper`: block formulas for `M∗`.
* `KMatrix.kstar_mul_eq_mul_kstar_of_mul_eq`: rectangular bisimulation transfer
  `P * X = X * Q → P∗ * X = X * Q∗`.
* `KMatrix.kstar_reindex`, `KMatrix.kstar_map`: compatibility of `M∗` with reindexing and Kleene
  algebra homomorphisms.
* `KMatrix.kstar_fps_entry_coeff`: explicit power-supremum characterization of `M∗` over
  `FPS α S`.
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-- Rectangular `m × n` matrix with entries in `K`. -/
@[ext]
structure KMatrix (m n K : Type*) where
  /-- Matrix entry at row `i` and column `j`. -/
  entry : m → n → K

namespace KMatrix

section Basic

variable {m n p q K L : Type*}

/-- Zero `m × n` matrix. -/
@[expose] def zero [Zero K] : KMatrix m n K := ⟨fun _ _ ↦ 0⟩

/-- Identity `n × n` matrix. -/
@[expose] def one [DecidableEq n] [Zero K] [One K] : KMatrix n n K :=
  ⟨fun i j ↦ if i = j then 1 else 0⟩

/-- Pointwise matrix addition. -/
@[expose] def add [Add K] (A B : KMatrix m n K) : KMatrix m n K :=
  ⟨fun i j ↦ A.entry i j + B.entry i j⟩

/-- Rectangular matrix multiplication. -/
@[expose] def mul [Fintype p] [AddCommMonoid K] [Mul K]
    (A : KMatrix m p K) (B : KMatrix p n K) : KMatrix m n K :=
  ⟨fun i j ↦ ∑ k : p, A.entry i k * B.entry k j⟩

/-- Entrywise map along `f : K → L`. -/
@[expose] def map (f : K → L) (A : KMatrix m n K) : KMatrix m n L :=
  ⟨fun i j ↦ f (A.entry i j)⟩

/-- Reindexing rows and columns along equivalences. -/
@[expose] def reindex (e₁ : m ≃ p) (e₂ : n ≃ q) (A : KMatrix m n K) : KMatrix p q K :=
  ⟨fun i j ↦ A.entry (e₁.symm i) (e₂.symm j)⟩

/-- Pointwise matrix order. -/
@[expose] def le [LE K] (A B : KMatrix m n K) : Prop :=
  ∀ i j, A.entry i j ≤ B.entry i j

/-- Pointwise right scalar weighting on matrices. -/
@[expose] def sact {S : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S K]
    (A : KMatrix m n K) (s : S) : KMatrix m n K :=
  ⟨fun i j ↦ A.entry i j ⊙ s⟩

/-- `2 × 2` block matrix constructor. -/
@[expose] def fromBlocks {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K)
    (C : KMatrix β γ K) (D : KMatrix β δ K) : KMatrix (α ⊕ β) (γ ⊕ δ) K :=
  ⟨fun i j ↦
    match i, j with
    | .inl a, .inl c => A.entry a c
    | .inl a, .inr d => B.entry a d
    | .inr b, .inl c => C.entry b c
    | .inr b, .inr d => D.entry b d⟩

/-- Entry projection of `KMatrix.zero`. -/
@[simp] theorem entry_zero [Zero K] (i : m) (j : n) :
    (zero : KMatrix m n K).entry i j = 0 := rfl

/-- Entry projection of `KMatrix.one`. -/
@[simp] theorem entry_one [DecidableEq n] [Zero K] [One K] (i j : n) :
    (one : KMatrix n n K).entry i j = if i = j then 1 else 0 := rfl

/-- Entry projection of `KMatrix.add`. -/
@[simp] theorem entry_add [Add K] (A B : KMatrix m n K) (i : m) (j : n) :
    (add A B).entry i j = A.entry i j + B.entry i j := rfl

/-- Entry projection of `KMatrix.mul`. -/
@[simp] theorem entry_mul [Fintype p] [AddCommMonoid K] [Mul K]
    (A : KMatrix m p K) (B : KMatrix p n K) (i : m) (j : n) :
    (mul A B).entry i j = ∑ k : p, A.entry i k * B.entry k j := rfl

/-- Entry projection of `KMatrix.map`. -/
@[simp] theorem entry_map (f : K → L) (A : KMatrix m n K) (i : m) (j : n) :
    (map f A).entry i j = f (A.entry i j) := rfl

/-- Entry projection of `KMatrix.sact`. -/
@[simp] theorem entry_sact {S : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S K]
    (A : KMatrix m n K) (s : S) (i : m) (j : n) :
    (sact A s).entry i j = A.entry i j ⊙ s := rfl

/-- Top-left entry projection of `KMatrix.fromBlocks`. -/
@[simp] theorem entry_fromBlocks_inl_inl {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K)
    (a : α) (c : γ) : (fromBlocks A B C D).entry (.inl a) (.inl c) = A.entry a c := rfl

/-- Top-right entry projection of `KMatrix.fromBlocks`. -/
@[simp] theorem entry_fromBlocks_inl_inr {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K)
    (a : α) (d : δ) : (fromBlocks A B C D).entry (.inl a) (.inr d) = B.entry a d := rfl

/-- Bottom-left entry projection of `KMatrix.fromBlocks`. -/
@[simp] theorem entry_fromBlocks_inr_inl {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K)
    (b : β) (c : γ) : (fromBlocks A B C D).entry (.inr b) (.inl c) = C.entry b c := rfl

/-- Bottom-right entry projection of `KMatrix.fromBlocks`. -/
@[simp] theorem entry_fromBlocks_inr_inr {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K)
    (b : β) (d : δ) : (fromBlocks A B C D).entry (.inr b) (.inr d) = D.entry b d := rfl

/-- `map` preserves `zero` whenever `f 0 = 0`. -/
theorem map_zero [Zero K] [Zero L] {f : K → L} (hf : f 0 = 0) :
    (zero : KMatrix m n K).map f = zero := by
  ext i j; exact hf

/-- `map` distributes over `fromBlocks`. -/
theorem map_fromBlocks {α β γ δ : Type*} (f : K → L)
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K) :
    (fromBlocks A B C D).map f =
      fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext i j; cases i <;> cases j <;> rfl

/-- Top-left block extraction. -/
@[expose] def toBlock₁₁ {α β γ δ : Type*} (M : KMatrix (α ⊕ β) (γ ⊕ δ) K) : KMatrix α γ K :=
  ⟨fun a c ↦ M.entry (.inl a) (.inl c)⟩

/-- Top-right block extraction. -/
@[expose] def toBlock₁₂ {α β γ δ : Type*} (M : KMatrix (α ⊕ β) (γ ⊕ δ) K) : KMatrix α δ K :=
  ⟨fun a d ↦ M.entry (.inl a) (.inr d)⟩

/-- Bottom-left block extraction. -/
@[expose] def toBlock₂₁ {α β γ δ : Type*} (M : KMatrix (α ⊕ β) (γ ⊕ δ) K) : KMatrix β γ K :=
  ⟨fun b c ↦ M.entry (.inr b) (.inl c)⟩

/-- Bottom-right block extraction. -/
@[expose] def toBlock₂₂ {α β γ δ : Type*} (M : KMatrix (α ⊕ β) (γ ⊕ δ) K) : KMatrix β δ K :=
  ⟨fun b d ↦ M.entry (.inr b) (.inr d)⟩

@[simp] theorem toBlock₁₁_fromBlocks {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K) :
    (fromBlocks A B C D).toBlock₁₁ = A := rfl
@[simp] theorem toBlock₁₂_fromBlocks {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K) :
    (fromBlocks A B C D).toBlock₁₂ = B := rfl
@[simp] theorem toBlock₂₁_fromBlocks {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K) :
    (fromBlocks A B C D).toBlock₂₁ = C := rfl
@[simp] theorem toBlock₂₂_fromBlocks {α β γ δ : Type*}
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K) :
    (fromBlocks A B C D).toBlock₂₂ = D := rfl

/-- Every block matrix equals `fromBlocks` of its four extracted blocks. -/
theorem fromBlocks_toBlocks {α β γ δ : Type*} (M : KMatrix (α ⊕ β) (γ ⊕ δ) K) :
    fromBlocks M.toBlock₁₁ M.toBlock₁₂ M.toBlock₂₁ M.toBlock₂₂ = M := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Pointwise order on `fromBlocks` splits into four block inequalities. -/
theorem fromBlocks_le_iff [LE K] {α β γ δ : Type*}
    {A₁ A₂ : KMatrix α γ K} {B₁ B₂ : KMatrix α δ K}
    {C₁ C₂ : KMatrix β γ K} {D₁ D₂ : KMatrix β δ K} :
    le (fromBlocks A₁ B₁ C₁ D₁) (fromBlocks A₂ B₂ C₂ D₂) ↔
      le A₁ A₂ ∧ le B₁ B₂ ∧ le C₁ C₂ ∧ le D₁ D₂ := by
  constructor
  · intro h
    exact ⟨fun i j ↦ h (.inl i) (.inl j), fun i j ↦ h (.inl i) (.inr j),
      fun i j ↦ h (.inr i) (.inl j), fun i j ↦ h (.inr i) (.inr j)⟩
  · rintro ⟨hA, hB, hC, hD⟩ i j
    cases i <;> cases j
    · exact hA _ _
    · exact hB _ _
    · exact hC _ _
    · exact hD _ _

/-- `fromBlocks` preserves addition. -/
theorem fromBlocks_add [Add K] {α β γ δ : Type*}
    (A₁ A₂ : KMatrix α γ K) (B₁ B₂ : KMatrix α δ K)
    (C₁ C₂ : KMatrix β γ K) (D₁ D₂ : KMatrix β δ K) :
    add (fromBlocks A₁ B₁ C₁ D₁) (fromBlocks A₂ B₂ C₂ D₂) =
      fromBlocks (add A₁ A₂) (add B₁ B₂) (add C₁ C₂) (add D₁ D₂) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- `fromBlocks` preserves zero. -/
theorem fromBlocks_zero [Zero K] {α β γ δ : Type*} :
    (fromBlocks (zero : KMatrix α γ K) (zero : KMatrix α δ K)
      (zero : KMatrix β γ K) (zero : KMatrix β δ K)) = zero := by
  ext i j
  cases i <;> cases j <;> rfl

/-- `fromBlocks` preserves identity matrices. -/
theorem fromBlocks_one {α β : Type*} [DecidableEq α] [DecidableEq β] [Zero K] [One K] :
    (fromBlocks (one : KMatrix α α K) (zero : KMatrix α β K)
      (zero : KMatrix β α K) (one : KMatrix β β K)) = one := by
  ext i j
  cases i <;> cases j <;> simp only [fromBlocks, one, zero, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, ↓reduceIte]

/-- Block matrix multiplication formula. -/
theorem fromBlocks_mul [Semiring K] {α β γ δ ε ζ : Type*} [Fintype γ] [Fintype δ]
    (A : KMatrix α γ K) (B : KMatrix α δ K) (C : KMatrix β γ K) (D : KMatrix β δ K)
    (E : KMatrix γ ε K) (F : KMatrix γ ζ K) (G : KMatrix δ ε K) (H : KMatrix δ ζ K) :
    mul (fromBlocks A B C D) (fromBlocks E F G H) =
      fromBlocks (add (mul A E) (mul B G)) (add (mul A F) (mul B H))
        (add (mul C E) (mul D G)) (add (mul C F) (mul D H)) := by
  ext i j
  cases i <;> cases j <;> simp only [mul, fromBlocks, add, Fintype.sum_sum_type]

/-- Rectangular matrix multiplication is associative. -/
theorem mul_assoc_rect [Semiring K] {r : Type*} [Fintype n] [Fintype p]
    (A : KMatrix m n K) (B : KMatrix n p K) (C : KMatrix p r K) :
    mul (mul A B) C = mul A (mul B C) := by
  ext i j
  simp only [mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

/-- Rectangular left distributivity. -/
theorem mul_add_rect [Semiring K] [Fintype p]
    (A : KMatrix m p K) (B C : KMatrix p n K) :
    mul A (add B C) = add (mul A B) (mul A C) := by
  ext i j
  simp only [mul, add, mul_add, Finset.sum_add_distrib]

/-- Rectangular right distributivity. -/
theorem add_mul_rect [Semiring K] [Fintype p]
    (A B : KMatrix m p K) (C : KMatrix p n K) :
    mul (add A B) C = add (mul A C) (mul B C) := by
  ext i j
  simp only [mul, add, add_mul, Finset.sum_add_distrib]

/-- Rectangular left zero. -/
theorem zero_mul_rect [Semiring K] [Fintype p] (A : KMatrix p n K) :
    mul (zero : KMatrix m p K) A = zero := by
  ext i j
  simp only [mul, zero, zero_mul, Finset.sum_const_zero]

/-- Rectangular right zero. -/
theorem mul_zero_rect [Semiring K] [Fintype p] (A : KMatrix m p K) :
    mul A (zero : KMatrix p n K) = zero := by
  ext i j
  simp only [mul, zero, mul_zero, Finset.sum_const_zero]

/-- Rectangular left identity. -/
theorem one_mul_rect [Semiring K] [Fintype m] [DecidableEq m] (A : KMatrix m n K) :
    mul (one : KMatrix m m K) A = A := by
  ext i j
  simp only [mul, one]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
  · intro k _ hne; simp only [Ne.symm hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Rectangular right identity. -/
theorem mul_one_rect [Semiring K] [Fintype n] [DecidableEq n] (A : KMatrix m n K) :
    mul A (one : KMatrix n n K) = A := by
  ext i j
  simp only [mul, one]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
  · intro k _ hne; simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Rectangular multiplication is monotone over an idempotent semiring. -/
theorem mul_mono_rect [IdemSemiring K] [Fintype p]
    {A₁ A₂ : KMatrix m p K} {B₁ B₂ : KMatrix p n K}
    (hA : le A₁ A₂) (hB : le B₁ B₂) : le (mul A₁ B₁) (mul A₂ B₂) :=
  fun i j ↦ idem_sum_le_sum fun k _ ↦ mul_le_mul' (hA i k) (hB k j)

/-- Rectangular addition is monotone and idempotent over an idempotent semiring. -/
theorem add_le_rect [IdemSemiring K] {A B C : KMatrix m n K}
    (hA : le A C) (hB : le B C) : le (add A B) C :=
  fun i j ↦ add_le (hA i j) (hB i j)

/-- Rectangular `le_add_left`. -/
theorem le_add_left_rect [IdemSemiring K] (A B : KMatrix m n K) : le B (add A B) :=
  fun _ _ ↦ le_add_self

/-- Rectangular `le_add_right`. -/
theorem le_add_right_rect [IdemSemiring K] (A B : KMatrix m n K) : le A (add A B) :=
  fun _ _ ↦ le_self_add

/-- Rectangular `zero_le`. -/
theorem zero_le_rect [IdemSemiring K] (A : KMatrix m n K) : le zero A :=
  fun _ _ ↦ zero_le

/-- Rectangular `le_refl`. -/
theorem le_refl_rect [Preorder K] (A : KMatrix m n K) : le A A :=
  fun _ _ ↦ le_rfl

/-- Rectangular `le_trans`. -/
theorem le_trans_rect [Preorder K] {A B C : KMatrix m n K}
    (h₁ : le A B) (h₂ : le B C) : le A C :=
  fun i j ↦ (h₁ i j).trans (h₂ i j)

/-- Rectangular `le_antisymm`. -/
theorem le_antisymm_rect [PartialOrder K] {A B : KMatrix m n K}
    (h₁ : le A B) (h₂ : le B A) : A = B := by
  ext i j; exact le_antisymm (h₁ i j) (h₂ i j)

/-- `IdemSemiring` structure on square matrices `KMatrix n n K`. -/
instance instIdemSemiring [Fintype n] [DecidableEq n] [IdemSemiring K] :
    IdemSemiring (KMatrix n n K) where
  zero := zero
  one := one
  add := add
  mul := mul
  le := le
  sup := add
  bot := zero
  add_assoc a b c := by ext i j; exact add_assoc _ _ _
  zero_add a := by ext i j; exact zero_add _
  add_zero a := by ext i j; exact add_zero _
  add_comm a b := by ext i j; exact add_comm _ _
  left_distrib := mul_add_rect
  right_distrib := add_mul_rect
  zero_mul := zero_mul_rect
  mul_zero := mul_zero_rect
  mul_assoc := mul_assoc_rect
  one_mul := one_mul_rect
  mul_one := mul_one_rect
  nsmul k a := ⟨fun i j ↦ k • a.entry i j⟩
  nsmul_zero a := by ext i j; exact zero_nsmul _
  nsmul_succ k a := by ext i j; exact succ_nsmul _ _
  npow k a := Nat.rec one (fun _ acc ↦ mul acc a) k
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le_refl := le_refl_rect
  le_trans _ _ _ := le_trans_rect
  le_antisymm _ _ := le_antisymm_rect
  le_sup_left := le_add_right_rect
  le_sup_right := le_add_left_rect
  sup_le _ _ _ := add_le_rect
  bot_le := zero_le_rect
  add_eq_sup _ _ := rfl

@[simp] theorem zero_entry [Fintype n] [DecidableEq n] [IdemSemiring K] (i j : n) :
    (0 : KMatrix n n K).entry i j = 0 := by rfl
@[simp] theorem one_entry [Fintype n] [DecidableEq n] [IdemSemiring K] (i j : n) :
    (1 : KMatrix n n K).entry i j = if i = j then 1 else 0 := by rfl
@[simp] theorem add_entry [Fintype n] [DecidableEq n] [IdemSemiring K]
    (A B : KMatrix n n K) (i j : n) :
    (A + B).entry i j = A.entry i j + B.entry i j := by rfl
@[simp] theorem mul_entry [Fintype n] [DecidableEq n] [IdemSemiring K]
    (A B : KMatrix n n K) (i j : n) :
    (A * B).entry i j = ∑ k : n, A.entry i k * B.entry k j := by rfl

/-- Finite sum of matrices acts entrywise. -/
theorem sum_entry {ι : Type*} [Fintype n] [DecidableEq n] [IdemSemiring K]
    (t : Finset ι) (f : ι → KMatrix n n K) (i j : n) :
    (∑ a ∈ t, f a).entry i j = ∑ a ∈ t, (f a).entry i j := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, zero_entry]
  | insert a t ha ih => simp only [Finset.sum_insert ha, add_entry, ih]

end Basic

/-! ### Diamond-Free Matrix Kleene Star Construction (`Conway 1971`, `Kozen 1994`) -/

section MatrixStarConstruction

/-- A Kleene star operator on the canonical `IdemSemiring (KMatrix n n K)` (avoids `IdemSemiring`
diamonds during inductive block construction). -/
private structure MatrixStar (n K : Type*) [Fintype n] [DecidableEq n] [IdemSemiring K] where
  star : KMatrix n n K → KMatrix n n K
  one_le_star : ∀ A : KMatrix n n K, le one (star A)
  mul_star_le_star : ∀ A : KMatrix n n K, le (mul A (star A)) (star A)
  star_mul_le_star : ∀ A : KMatrix n n K, le (mul (star A) A) (star A)
  mul_star_le_self : ∀ (A B : KMatrix n n K), le (mul B A) B → le (mul B (star A)) B
  star_mul_le_self : ∀ (A B : KMatrix n n K), le (mul A B) B → le (mul (star A) B) B

private lemma MatrixStar.star_mul_le_rect {m n K : Type*} [Fintype m] [DecidableEq m]
    [IdemSemiring K] (S : MatrixStar m K) (A : KMatrix m m K) (X : KMatrix m n K)
    (hAX : le (mul A X) X) : le (mul (S.star A) X) X := by
  intro i j
  let col : KMatrix m m K := ⟨fun r _ ↦ X.entry r j⟩
  have hcol : le (mul A col) col := fun r _ ↦ hAX r j
  exact S.star_mul_le_self A col hcol i i

private lemma MatrixStar.mul_star_le_rect {m n K : Type*} [Fintype n] [DecidableEq n]
    [IdemSemiring K] (S : MatrixStar n K) (A : KMatrix n n K) (X : KMatrix m n K)
    (hXA : le (mul X A) X) : le (mul X (S.star A)) X := by
  intro i j
  let row : KMatrix n n K := ⟨fun _ c ↦ X.entry i c⟩
  have hrow : le (mul row A) row := fun _ c ↦ hXA i c
  exact S.mul_star_le_self A row hrow j j

private def blockStarOp {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [IdemSemiring K] (Sα : MatrixStar α K) (Sβ : MatrixStar β K)
    (M : KMatrix (α ⊕ β) (α ⊕ β) K) : KMatrix (α ⊕ β) (α ⊕ β) K :=
  let A := M.toBlock₁₁
  let B := M.toBlock₁₂
  let C := M.toBlock₂₁
  let D := M.toBlock₂₂
  let Ds := Sβ.star D
  let F := Sα.star (add A (mul B (mul Ds C)))
  fromBlocks F (mul F (mul B Ds)) (mul Ds (mul C F))
    (add Ds (mul Ds (mul C (mul F (mul B Ds)))))

private lemma sumMatrixStar_mul_left {α β γ K : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [IdemSemiring K]
    (Sα : MatrixStar α K) (Sβ : MatrixStar β K)
    (A : KMatrix α α K) (B : KMatrix α β K) (C : KMatrix β α K) (D : KMatrix β β K)
    (P : KMatrix γ α K) (Q : KMatrix γ β K)
    (hP : le (add (mul P A) (mul Q C)) P) (hQ : le (add (mul P B) (mul Q D)) Q) :
    let Ds := Sβ.star D
    let F := Sα.star (add A (mul B (mul Ds C)))
    le (add (mul P F) (mul Q (mul Ds (mul C F)))) P ∧
    le (add (mul P (mul F (mul B Ds)))
      (mul Q (add Ds (mul Ds (mul C (mul F (mul B Ds))))))) Q := by
  intro Ds F
  have hPA : le (mul P A) P := le_trans_rect (le_add_right_rect _ _) hP
  have hQC : le (mul Q C) P := le_trans_rect (le_add_left_rect _ _) hP
  have hPB : le (mul P B) Q := le_trans_rect (le_add_right_rect _ _) hQ
  have hQD : le (mul Q D) Q := le_trans_rect (le_add_left_rect _ _) hQ
  have hQDs : le (mul Q Ds) Q := Sβ.mul_star_le_rect D Q hQD
  have hPBDs : le (mul (mul P B) Ds) Q :=
    le_trans_rect (mul_mono_rect hPB (le_refl_rect Ds)) hQDs
  have hPE : le (mul P (add A (mul B (mul Ds C)))) P := by
    rw [mul_add_rect]
    refine add_le_rect hPA ?_
    rw [← mul_assoc_rect P B, ← mul_assoc_rect (mul P B) Ds]
    exact le_trans_rect (mul_mono_rect hPBDs (le_refl_rect C)) hQC
  have hPF : le (mul P F) P := Sα.mul_star_le_rect _ P hPE
  have hQDC : le (mul (mul Q Ds) C) P :=
    le_trans_rect (mul_mono_rect hQDs (le_refl_rect C)) hQC
  have hQDCF : le (mul Q (mul Ds (mul C F))) P := by
    rw [← mul_assoc_rect Q Ds, ← mul_assoc_rect (mul Q Ds) C]
    exact le_trans_rect (mul_mono_rect hQDC (le_refl_rect F)) hPF
  refine ⟨add_le_rect hPF hQDCF, ?_⟩
  rw [mul_add_rect]
  refine add_le_rect ?_ (add_le_rect hQDs ?_)
  · rw [← mul_assoc_rect P F (mul B Ds), ← mul_assoc_rect (mul P F) B Ds]
    exact le_trans_rect (mul_mono_rect (mul_mono_rect hPF (le_refl_rect B)) (le_refl_rect Ds))
      hPBDs
  · rw [← mul_assoc_rect Q Ds, ← mul_assoc_rect (mul Q Ds) C,
      ← mul_assoc_rect _ F (mul B Ds), ← mul_assoc_rect _ B Ds]
    have h1 : le (mul (mul (mul Q Ds) C) F) P :=
      le_trans_rect (mul_mono_rect hQDC (le_refl_rect F)) hPF
    exact le_trans_rect (mul_mono_rect (mul_mono_rect h1 (le_refl_rect B)) (le_refl_rect Ds))
      hPBDs

private lemma sumMatrixStar_mul_right {α β γ K : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [IdemSemiring K]
    (Sα : MatrixStar α K) (Sβ : MatrixStar β K)
    (A : KMatrix α α K) (B : KMatrix α β K) (C : KMatrix β α K) (D : KMatrix β β K)
    (P : KMatrix α γ K) (Q : KMatrix β γ K)
    (hP : le (add (mul A P) (mul B Q)) P) (hQ : le (add (mul C P) (mul D Q)) Q) :
    let Ds := Sβ.star D
    let F := Sα.star (add A (mul B (mul Ds C)))
    le (add (mul F P) (mul (mul F (mul B Ds)) Q)) P ∧
    le (add (mul (mul Ds (mul C F)) P)
      (mul (add Ds (mul Ds (mul C (mul F (mul B Ds))))) Q)) Q := by
  intro Ds F
  have hAP : le (mul A P) P := le_trans_rect (le_add_right_rect _ _) hP
  have hBQ : le (mul B Q) P := le_trans_rect (le_add_left_rect _ _) hP
  have hCP : le (mul C P) Q := le_trans_rect (le_add_right_rect _ _) hQ
  have hDQ : le (mul D Q) Q := le_trans_rect (le_add_left_rect _ _) hQ
  have hDsQ : le (mul Ds Q) Q := Sβ.star_mul_le_rect D Q hDQ
  have hDsCP : le (mul Ds (mul C P)) Q :=
    le_trans_rect (mul_mono_rect (le_refl_rect Ds) hCP) hDsQ
  have hEP : le (mul (add A (mul B (mul Ds C))) P) P := by
    rw [add_mul_rect]
    refine add_le_rect hAP ?_
    rw [mul_assoc_rect B (mul Ds C), mul_assoc_rect Ds C]
    exact le_trans_rect (mul_mono_rect (le_refl_rect B) hDsCP) hBQ
  have hFP : le (mul F P) P := Sα.star_mul_le_rect _ P hEP
  have hBDsQ : le (mul B (mul Ds Q)) P :=
    le_trans_rect (mul_mono_rect (le_refl_rect B) hDsQ) hBQ
  have hFBDsQ : le (mul (mul F (mul B Ds)) Q) P := by
    rw [mul_assoc_rect F (mul B Ds), mul_assoc_rect B Ds]
    exact le_trans_rect (mul_mono_rect (le_refl_rect F) hBDsQ) hFP
  refine ⟨add_le_rect hFP hFBDsQ, ?_⟩
  rw [add_mul_rect]
  refine add_le_rect ?_ (add_le_rect hDsQ ?_)
  · rw [mul_assoc_rect Ds (mul C F), mul_assoc_rect C F P]
    exact le_trans_rect (mul_mono_rect (le_refl_rect Ds)
      (mul_mono_rect (le_refl_rect C) hFP)) hDsCP
  · rw [mul_assoc_rect Ds (mul C _), mul_assoc_rect C _ Q]
    exact le_trans_rect (mul_mono_rect (le_refl_rect Ds)
      (mul_mono_rect (le_refl_rect C) hFBDsQ)) hDsCP

private def sumMatrixStar {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [IdemSemiring K] (Sα : MatrixStar α K) (Sβ : MatrixStar β K) :
    MatrixStar (α ⊕ β) K where
  star := blockStarOp Sα Sβ
  one_le_star M := by
    rw [← fromBlocks_one]
    unfold blockStarOp
    rw [fromBlocks_le_iff]
    exact ⟨Sα.one_le_star _, zero_le_rect _, zero_le_rect _,
      le_trans_rect (Sβ.one_le_star _) (le_add_right_rect _ _)⟩
  mul_star_le_star M := by
    let A := M.toBlock₁₁; let B := M.toBlock₁₂
    let C := M.toBlock₂₁; let D := M.toBlock₂₂
    let Ds := Sβ.star D
    let E := add A (mul B (mul Ds C))
    let F := Sα.star E
    rw [← fromBlocks_toBlocks M]
    unfold blockStarOp
    dsimp only [toBlock₁₁_fromBlocks, toBlock₁₂_fromBlocks, toBlock₂₁_fromBlocks,
      toBlock₂₂_fromBlocks]
    rw [fromBlocks_mul, fromBlocks_le_iff]
    have hEF : le (mul E F) F := Sα.mul_star_le_star E
    have hDD : le (mul D Ds) Ds := Sβ.mul_star_le_star D
    have h1F : le one F := Sα.one_le_star E
    have h1D : le one Ds := Sβ.one_le_star D
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hE : add (mul A F) (mul B (mul Ds (mul C F))) = mul E F := by
        rw [add_mul_rect, mul_assoc_rect, mul_assoc_rect]
      exact hE.symm ▸ hEF
    · rw [mul_add_rect]
      refine add_le_rect ?_ (add_le_rect ?_ ?_)
      · rw [← mul_assoc_rect]
        exact le_trans_rect
          (mul_mono_rect (mul_mono_rect (le_add_right_rect _ _) (le_refl_rect F)) (le_refl_rect _))
          (mul_mono_rect hEF (le_refl_rect _))
      · simpa only [one_mul_rect] using mul_mono_rect h1F (le_refl_rect (mul B Ds))
      · rw [← mul_assoc_rect B Ds, ← mul_assoc_rect (mul B Ds) C,
          ← mul_assoc_rect (mul (mul B Ds) C) F]
        refine mul_mono_rect (le_trans_rect (mul_mono_rect ?_ (le_refl_rect F)) hEF)
          (le_refl_rect _)
        rw [mul_assoc_rect]
        exact le_add_left_rect _ _
    · refine add_le_rect ?_ ?_
      · simpa only [one_mul_rect] using mul_mono_rect h1D (le_refl_rect (mul C F))
      · rw [← mul_assoc_rect D Ds]
        exact mul_mono_rect hDD (le_refl_rect _)
    · rw [mul_add_rect]
      refine add_le_rect ?_ (add_le_rect ?_ ?_)
      · exact le_trans_rect
          (by simpa only [one_mul_rect] using mul_mono_rect h1D (le_refl_rect _))
          (le_add_left_rect _ _)
      · exact le_trans_rect hDD (le_add_right_rect _ _)
      · rw [← mul_assoc_rect D Ds]
        exact le_trans_rect (mul_mono_rect hDD (le_refl_rect _)) (le_add_left_rect _ _)
  star_mul_le_star M := by
    let A := M.toBlock₁₁; let B := M.toBlock₁₂
    let C := M.toBlock₂₁; let D := M.toBlock₂₂
    let Ds := Sβ.star D
    let E := add A (mul B (mul Ds C))
    let F := Sα.star E
    rw [← fromBlocks_toBlocks M]
    unfold blockStarOp
    dsimp only [toBlock₁₁_fromBlocks, toBlock₁₂_fromBlocks, toBlock₂₁_fromBlocks,
      toBlock₂₂_fromBlocks]
    rw [fromBlocks_mul, fromBlocks_le_iff]
    have hFE : le (mul F E) F := Sα.star_mul_le_star E
    have hDD : le (mul Ds D) Ds := Sβ.star_mul_le_star D
    have h1F : le one F := Sα.one_le_star E
    have h1D : le one Ds := Sβ.one_le_star D
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine add_le_rect ?_ ?_
      · exact le_trans_rect (mul_mono_rect (le_refl_rect F) (le_add_right_rect _ _)) hFE
      · rw [mul_assoc_rect F (mul B Ds) C, mul_assoc_rect B Ds C]
        exact le_trans_rect (mul_mono_rect (le_refl_rect F) (le_add_left_rect _ _)) hFE
    · refine add_le_rect ?_ ?_
      · simpa only [mul_one_rect] using
          mul_mono_rect (le_refl_rect F) (mul_mono_rect (le_refl_rect B) h1D)
      · rw [mul_assoc_rect F (mul B Ds), mul_assoc_rect B Ds D]
        exact mul_mono_rect (le_refl_rect F) (mul_mono_rect (le_refl_rect B) hDD)
    · rw [add_mul_rect]
      refine add_le_rect ?_ (add_le_rect ?_ ?_)
      · rw [mul_assoc_rect Ds (mul C F) A, mul_assoc_rect C F A]
        exact mul_mono_rect (le_refl_rect Ds) (mul_mono_rect (le_refl_rect C)
          (le_trans_rect (mul_mono_rect (le_refl_rect F) (le_add_right_rect _ _)) hFE))
      · simpa only [mul_one_rect] using
          mul_mono_rect (le_refl_rect Ds) (mul_mono_rect (le_refl_rect C) h1F)
      · rw [mul_assoc_rect Ds _ C, mul_assoc_rect C _ C, mul_assoc_rect F (mul B Ds) C,
          mul_assoc_rect B Ds C]
        exact mul_mono_rect (le_refl_rect Ds) (mul_mono_rect (le_refl_rect C)
          (le_trans_rect (mul_mono_rect (le_refl_rect F) (le_add_left_rect _ _)) hFE))
    · rw [add_mul_rect]
      refine add_le_rect ?_ (add_le_rect ?_ ?_)
      · rw [mul_assoc_rect Ds (mul C F) B, mul_assoc_rect C F B]
        refine le_trans_rect ?_ (le_add_left_rect _ _)
        refine mul_mono_rect (le_refl_rect Ds) (mul_mono_rect (le_refl_rect C)
          (mul_mono_rect (le_refl_rect F) ?_))
        simpa only [mul_one_rect] using mul_mono_rect (le_refl_rect B) h1D
      · exact le_trans_rect hDD (le_add_right_rect _ _)
      · rw [mul_assoc_rect Ds _ D, mul_assoc_rect C _ D, mul_assoc_rect F (mul B Ds) D,
          mul_assoc_rect B Ds D]
        exact le_trans_rect (mul_mono_rect (le_refl_rect Ds)
          (mul_mono_rect (le_refl_rect C) (mul_mono_rect (le_refl_rect F)
            (mul_mono_rect (le_refl_rect B) hDD)))) (le_add_left_rect _ _)
  mul_star_le_self M X hX := by
    rw [← fromBlocks_toBlocks X, ← fromBlocks_toBlocks M] at hX ⊢
    unfold blockStarOp
    dsimp only [toBlock₁₁_fromBlocks, toBlock₁₂_fromBlocks, toBlock₂₁_fromBlocks,
      toBlock₂₂_fromBlocks] at hX ⊢
    rw [fromBlocks_mul, fromBlocks_le_iff] at hX ⊢
    have hr1 := sumMatrixStar_mul_left Sα Sβ M.toBlock₁₁ M.toBlock₁₂ M.toBlock₂₁ M.toBlock₂₂
      X.toBlock₁₁ X.toBlock₁₂ hX.1 hX.2.1
    have hr2 := sumMatrixStar_mul_left Sα Sβ M.toBlock₁₁ M.toBlock₁₂ M.toBlock₂₁ M.toBlock₂₂
      X.toBlock₂₁ X.toBlock₂₂ hX.2.2.1 hX.2.2.2
    exact ⟨hr1.1, hr1.2, hr2.1, hr2.2⟩
  star_mul_le_self M X hX := by
    rw [← fromBlocks_toBlocks X, ← fromBlocks_toBlocks M] at hX ⊢
    unfold blockStarOp
    dsimp only [toBlock₁₁_fromBlocks, toBlock₁₂_fromBlocks, toBlock₂₁_fromBlocks,
      toBlock₂₂_fromBlocks] at hX ⊢
    rw [fromBlocks_mul, fromBlocks_le_iff] at hX ⊢
    have hc1 := sumMatrixStar_mul_right Sα Sβ M.toBlock₁₁ M.toBlock₁₂ M.toBlock₂₁ M.toBlock₂₂
      X.toBlock₁₁ X.toBlock₂₁ hX.1 hX.2.2.1
    have hc2 := sumMatrixStar_mul_right Sα Sβ M.toBlock₁₁ M.toBlock₁₂ M.toBlock₂₁ M.toBlock₂₂
      X.toBlock₁₂ X.toBlock₂₂ hX.2.1 hX.2.2.2
    exact ⟨hc1.1, hc2.1, hc1.2, hc2.2⟩

private def reindexMatrixStar {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [IdemSemiring K] (e : m ≃ n) (Sm : MatrixStar m K) :
    MatrixStar n K := by
  have hre_mul : ∀ A B : KMatrix m m K,
      reindex e e (mul A B) = mul (reindex e e A) (reindex e e B) := by
    intro A B; ext i j
    simp only [reindex, mul]
    exact (Equiv.sum_comp e.symm fun k ↦ A.entry (e.symm i) k * B.entry k (e.symm j)).symm
  have hre_inv : ∀ A : KMatrix n n K, reindex e e (reindex e.symm e.symm A) = A := by
    intro A; ext i j; simp only [reindex, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hre_le : ∀ A B : KMatrix m m K, le (reindex e e A) (reindex e e B) ↔ le A B := by
    intro A B
    exact ⟨fun h i j ↦ by simpa only [reindex, Equiv.symm_apply_apply] using h (e i) (e j),
      fun h i j ↦ h (e.symm i) (e.symm j)⟩
  refine
    { star := fun M ↦ reindex e e (Sm.star (reindex e.symm e.symm M))
      one_le_star := fun M ↦ ?_
      mul_star_le_star := fun M ↦ ?_
      star_mul_le_star := fun M ↦ ?_
      mul_star_le_self := fun M X hX ↦ ?_
      star_mul_le_self := fun M X hX ↦ ?_ }
  · have h1 : (one : KMatrix n n K) = reindex e e one := by
      ext i j; simp only [one, reindex, EmbeddingLike.apply_eq_iff_eq]
    rw [h1, hre_le]
    exact Sm.one_le_star _
  · rw [← hre_inv M, ← hre_mul, hre_le]
    simpa only [hre_inv] using Sm.mul_star_le_star (reindex e.symm e.symm M)
  · rw [← hre_inv M, ← hre_mul, hre_le]
    simpa only [hre_inv] using Sm.star_mul_le_star (reindex e.symm e.symm M)
  · rw [← hre_inv X, ← hre_inv M, ← hre_mul, hre_le] at hX ⊢
    rw [hre_inv]
    exact Sm.mul_star_le_self _ _ hX
  · rw [← hre_inv X, ← hre_inv M, ← hre_mul, hre_le] at hX ⊢
    rw [hre_inv]
    exact Sm.star_mul_le_self _ _ hX

private def unitMatrixStar {K : Type*} [KleeneAlgebra K] : MatrixStar Unit K where
  star M := ⟨fun _ _ ↦ (M.entry () ())∗⟩
  one_le_star M i j := by
    cases i; cases j
    simpa only [one, ↓reduceIte] using one_le_kstar (a := M.entry () ())
  mul_star_le_star M i j := by
    cases i; cases j
    simpa only [mul, Finset.univ_unique, Finset.sum_singleton] using
      mul_kstar_le_kstar (a := M.entry () ())
  star_mul_le_star M i j := by
    cases i; cases j
    simpa only [mul, Finset.univ_unique, Finset.sum_singleton] using
      kstar_mul_le_kstar (a := M.entry () ())
  mul_star_le_self M X hX i j := by
    cases i; cases j
    have h : X.entry () () * M.entry () () ≤ X.entry () () := by
      simpa only [mul, Finset.univ_unique, Finset.sum_singleton] using hX () ()
    simpa only [mul, Finset.univ_unique, Finset.sum_singleton] using mul_kstar_le_self h
  star_mul_le_self M X hX i j := by
    cases i; cases j
    have h : M.entry () () * X.entry () () ≤ X.entry () () := by
      simpa only [mul, Finset.univ_unique, Finset.sum_singleton] using hX () ()
    simpa only [mul, Finset.univ_unique, Finset.sum_singleton] using kstar_mul_le_self h

private def finZeroMatrixStar {K : Type*} [IdemSemiring K] : MatrixStar (Fin 0) K where
  star _ := zero
  one_le_star _ i := Fin.elim0 i
  mul_star_le_star _ i := Fin.elim0 i
  star_mul_le_star _ i := Fin.elim0 i
  mul_star_le_self _ _ _ i := Fin.elim0 i
  star_mul_le_self _ _ _ i := Fin.elim0 i

private def finMatrixStar {K : Type*} [KleeneAlgebra K] : (n : ℕ) → MatrixStar (Fin n) K
  | 0 => finZeroMatrixStar
  | n + 1 =>
    let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv
    reindexMatrixStar e (sumMatrixStar (finMatrixStar n) unitMatrixStar)

/-- Canonical Kleene star operation on finite square matrices `KMatrix ι ι K`. -/
noncomputable def kstarOp {ι K : Type*} [Fintype ι] [DecidableEq ι] [KleeneAlgebra K]
    (M : KMatrix ι ι K) : KMatrix ι ι K :=
  (reindexMatrixStar (Fintype.equivFin ι).symm (finMatrixStar (Fintype.card ι))).star M

theorem one_le_kstarOp {ι K : Type*} [Fintype ι] [DecidableEq ι] [KleeneAlgebra K]
    (A : KMatrix ι ι K) : le one (kstarOp A) :=
  (reindexMatrixStar (Fintype.equivFin ι).symm (finMatrixStar (Fintype.card ι))).one_le_star A

theorem mul_kstarOp_le_kstarOp {ι K : Type*} [Fintype ι] [DecidableEq ι] [KleeneAlgebra K]
    (A : KMatrix ι ι K) : le (mul A (kstarOp A)) (kstarOp A) :=
  (reindexMatrixStar (Fintype.equivFin ι).symm (finMatrixStar (Fintype.card ι))).mul_star_le_star A

theorem kstarOp_mul_le_kstarOp {ι K : Type*} [Fintype ι] [DecidableEq ι] [KleeneAlgebra K]
    (A : KMatrix ι ι K) : le (mul (kstarOp A) A) (kstarOp A) :=
  (reindexMatrixStar (Fintype.equivFin ι).symm (finMatrixStar (Fintype.card ι))).star_mul_le_star A

theorem mul_kstarOp_le_self {ι K : Type*} [Fintype ι] [DecidableEq ι] [KleeneAlgebra K]
    (A B : KMatrix ι ι K) (h : le (mul B A) B) : le (mul B (kstarOp A)) B :=
  (reindexMatrixStar (Fintype.equivFin ι).symm (finMatrixStar (Fintype.card ι))).mul_star_le_self
    A B h

theorem kstarOp_mul_le_self {ι K : Type*} [Fintype ι] [DecidableEq ι] [KleeneAlgebra K]
    (A B : KMatrix ι ι K) (h : le (mul A B) B) : le (mul (kstarOp A) B) B :=
  (reindexMatrixStar (Fintype.equivFin ι).symm (finMatrixStar (Fintype.card ι))).star_mul_le_self
    A B h

/-- Canonical `KleeneAlgebra` instance on finite square matrices `KMatrix ι ι K`. -/
noncomputable instance instKleeneAlgebra {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [KleeneAlgebra K] : KleeneAlgebra (KMatrix ι ι K) where
  toIdemSemiring := instIdemSemiring
  kstar := kstarOp
  one_le_kstar := one_le_kstarOp
  mul_kstar_le_kstar := mul_kstarOp_le_kstarOp
  kstar_mul_le_kstar := kstarOp_mul_le_kstarOp
  mul_kstar_le_self := mul_kstarOp_le_self
  kstar_mul_le_self := kstarOp_mul_le_self

/-- Canonical `KleeneSAlgebra` instance on finite square matrices `KMatrix ι ι K`. -/
noncomputable instance instKleeneSAlgebra {S ι K : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S K] [Fintype ι] [DecidableEq ι] :
    KleeneSAlgebra S (KMatrix ι ι K) where
  toKleeneAlgebra := instKleeneAlgebra
  sact := sact
  sact_add_left A B s := by ext i j; exact KleeneSAlgebra.sact_add_left _ _ s
  sact_zero_left s := by ext i j; exact KleeneSAlgebra.sact_zero_left s
  sact_add_right A s t := by ext i j; exact KleeneSAlgebra.sact_add_right _ s t
  sact_zero_right A := by ext i j; exact KleeneSAlgebra.sact_zero_right _
  sact_one A := by ext i j; exact KleeneSAlgebra.sact_one _
  sact_mul A s t := by ext i j; exact KleeneSAlgebra.sact_mul _ s t
  mul_sact_eq_mul_right A B s := by
    ext i j
    simp only [sact, mul_entry, sum_sact]
    exact Finset.sum_congr rfl fun k _ ↦ KleeneSAlgebra.mul_sact_eq_mul_right _ _ s
  mul_sact_eq_mul_left A B s := by
    ext i j
    simp only [sact, mul_entry, sum_sact]
    exact Finset.sum_congr rfl fun k _ ↦ KleeneSAlgebra.mul_sact_eq_mul_left _ _ s
  one_sact_star_le s := by
    intro i j
    change ((if i = j then (1 : K) else 0) ⊙ copoStar s) ≤ ((sact 1 s)∗).entry i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h1 : (1 : K) ≤ ((sact 1 s)∗).entry i i := by
        simpa only [one_entry, ↓reduceIte] using one_le_kstar (a := sact (1 : KMatrix ι ι K) s) i i
      have hmul : ((1 : K) ⊙ s) * ((sact 1 s)∗).entry i i ≤ ((sact 1 s)∗).entry i i := by
        have hstep := mul_kstar_le_kstar (a := sact (1 : KMatrix ι ι K) s) i i
        rw [mul_entry] at hstep
        have hdiag : (sact (1 : KMatrix ι ι K) s).entry i i * ((sact 1 s)∗).entry i i ≤
            ∑ k : ι, (sact (1 : KMatrix ι ι K) s).entry i k * ((sact 1 s)∗).entry k i :=
          idem_single_le_sum
            (f := fun k : ι ↦ (sact (1 : KMatrix ι ι K) s).entry i k * ((sact 1 s)∗).entry k i)
            (Finset.mem_univ i)
        have hself : (sact (1 : KMatrix ι ι K) s).entry i i = (1 : K) ⊙ s := by
          simp only [sact, one_entry, ↓reduceIte]
        rw [← hself]
        exact hdiag.trans hstep
      exact (KleeneSAlgebra.one_sact_star_le (X := K) s).trans (kstar_le_of_mul_le_right h1 hmul)
    · simp only [hij, ↓reduceIte, KleeneSAlgebra.sact_zero_left]
      exact zero_le

end MatrixStarConstruction

/-! ### Block, Reindexing, Bisimulation, and Homomorphism Laws for Matrix Star -/

section MatrixKStarLaws

variable {K : Type*} [KleeneAlgebra K]

private noncomputable def instToMatrixStar {n : Type*} [Fintype n] [DecidableEq n] :
    MatrixStar n K where
  star := KStar.kstar
  one_le_star A := one_le_kstar (a := A)
  mul_star_le_star A := mul_kstar_le_kstar (a := A)
  star_mul_le_star A := kstar_mul_le_kstar (a := A)
  mul_star_le_self A B h := mul_kstar_le_self (a := A) (b := B) h
  star_mul_le_self A B h := kstar_mul_le_self (a := A) (b := B) h

/-- Every `2 × 2` block matrix satisfies the Conway-Kozen block-star formula under the canonical
`KleeneAlgebra` instance on `KMatrix (α ⊕ β) (α ⊕ β) K`. -/
theorem kstar_fromBlocks_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : KMatrix α α K) (B : KMatrix α β K) (C : KMatrix β α K) (D : KMatrix β β K) :
    (fromBlocks A B C D)∗ =
      let F := (A + mul B (mul (D∗) C))∗
      fromBlocks F (mul F (mul B (D∗))) (mul (D∗) (mul C F))
        (D∗ + mul (D∗) (mul C (mul F (mul B (D∗))))) := by
  let Ssum := sumMatrixStar (instToMatrixStar (n := α) (K := K))
    (instToMatrixStar (n := β) (K := K))
  have huniq : Ssum.star (fromBlocks A B C D) = (fromBlocks A B C D)∗ :=
    kstar_unique (Ssum.one_le_star _) (Ssum.mul_star_le_star _) fun Z h1 hmul ↦ by
      have h1' : le one Z := h1
      have h0 : le (Ssum.star (fromBlocks A B C D)) (mul (Ssum.star (fromBlocks A B C D)) Z) := by
        simpa only [mul_one_rect] using
          mul_mono_rect (le_refl_rect (Ssum.star (fromBlocks A B C D))) h1'
      exact le_trans_rect h0 (Ssum.star_mul_le_self (fromBlocks A B C D) Z hmul)
  rw [← huniq]
  dsimp only [Ssum, sumMatrixStar, blockStarOp, toBlock₁₁_fromBlocks, toBlock₁₂_fromBlocks,
    toBlock₂₁_fromBlocks, toBlock₂₂_fromBlocks, instToMatrixStar]
  rfl

/-- Star of a block-diagonal matrix is block-diagonal of the stars. -/
theorem kstar_fromBlocks_diag {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : KMatrix α α K) (D : KMatrix β β K) :
    (fromBlocks A zero zero D)∗ = fromBlocks (A∗) zero zero (D∗) := by
  rw [kstar_fromBlocks_eq]
  simp only [mul_zero_rect, zero_mul_rect, show A + zero = A from add_zero A,
    show D∗ + zero = D∗ from add_zero (D∗)]

/-- Star of an upper-triangular `2 × 2` block matrix. -/
theorem kstar_fromBlocks_upper {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : KMatrix α α K) (B : KMatrix α β K) (D : KMatrix β β K) :
    (fromBlocks A B zero D)∗ = fromBlocks (A∗) (mul (A∗) (mul B (D∗))) zero (D∗) := by
  rw [kstar_fromBlocks_eq]
  simp only [mul_zero_rect, zero_mul_rect, show A + zero = A from add_zero A,
    show D∗ + zero = D∗ from add_zero (D∗)]

/-- Rectangular bisimulation transfer: `P * X = X * Q → P∗ * X = X * Q∗`. -/
theorem kstar_mul_eq_mul_kstar_of_mul_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : KMatrix m m K) (Q : KMatrix n n K) (X : KMatrix m n K)
    (h : mul P X = mul X Q) : mul (P∗) X = mul X (Q∗) := by
  let L : KMatrix (m ⊕ n) (m ⊕ n) K := fromBlocks P zero zero zero
  let R : KMatrix (m ⊕ n) (m ⊕ n) K := fromBlocks zero zero zero Q
  let Z : KMatrix (m ⊕ n) (m ⊕ n) K := fromBlocks zero X zero zero
  have hcomm : L * Z = Z * R := by
    change mul L Z = mul Z R
    simp only [L, R, Z, fromBlocks_mul, mul_zero_rect, zero_mul_rect]
    have hz₁ : add (zero : KMatrix m m K) zero = zero := add_zero _
    have hz₂ : add (zero : KMatrix n m K) zero = zero := by ext i j; exact add_zero _
    have hz₃ : add (zero : KMatrix n n K) zero = zero := add_zero _
    have hx₁ : add (mul P X) zero = mul P X := by ext i j; exact add_zero _
    have hx₂ : add zero (mul X Q) = mul X Q := by ext i j; exact zero_add _
    rw [hz₁, hz₂, hz₃, hx₁, hx₂, h]
  have hstar := kstar_comm_of_mul_eq hcomm
  have hL : L∗ = fromBlocks (P∗) zero zero one := by
    change (fromBlocks P zero zero (0 : KMatrix n n K))∗ = _
    rw [kstar_fromBlocks_diag, kstar_zero]
    rfl
  have hR : R∗ = fromBlocks one zero zero (Q∗) := by
    change (fromBlocks (0 : KMatrix m m K) zero zero Q)∗ = _
    rw [kstar_fromBlocks_diag, kstar_zero]
    rfl
  rw [hL, hR] at hstar
  have h12 := congrArg toBlock₁₂ hstar
  change (mul (fromBlocks (P∗) zero zero one) (fromBlocks zero X zero zero)).toBlock₁₂ =
    (mul (fromBlocks zero X zero zero) (fromBlocks one zero zero (Q∗))).toBlock₁₂ at h12
  simp only [fromBlocks_mul, toBlock₁₂_fromBlocks, mul_zero_rect, zero_mul_rect] at h12
  have hl : add (mul (P∗) X) zero = mul (P∗) X := by ext i j; exact add_zero _
  have hr : add zero (mul X (Q∗)) = mul X (Q∗) := by ext i j; exact zero_add _
  rw [hl, hr] at h12
  exact h12

/-- Reindexing commutes with matrix Kleene star. -/
theorem kstar_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M : KMatrix m m K) : (M.reindex e e)∗ = (M∗).reindex e e := by
  let Sr := reindexMatrixStar e (instToMatrixStar (n := m) (K := K))
  have hre : reindex e.symm e.symm (M.reindex e e) = M := by
    ext i j; simp only [reindex, Equiv.symm_symm, Equiv.symm_apply_apply]
  have huniq : Sr.star (M.reindex e e) = (M.reindex e e)∗ :=
    kstar_unique (Sr.one_le_star _) (Sr.mul_star_le_star _) fun Z h1 hmul ↦ by
      have h1' : le one Z := h1
      have h0 : le (Sr.star (M.reindex e e)) (mul (Sr.star (M.reindex e e)) Z) := by
        simpa only [mul_one_rect] using mul_mono_rect (le_refl_rect (Sr.star (M.reindex e e))) h1'
      exact le_trans_rect h0 (Sr.star_mul_le_self (M.reindex e e) Z hmul)
  rw [← huniq]
  dsimp only [Sr, reindexMatrixStar, instToMatrixStar]
  rw [hre]

/-- Entrywise application of a Kleene-algebra homomorphism preserves `∗`. -/
theorem kstar_map {L : Type*} [KleeneAlgebra L] (φ : K → L)
    (h0 : φ 0 = 0)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hstar : ∀ x, φ (x∗) = (φ x)∗)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : KMatrix ι ι K) :
    (M.map φ)∗ = (M∗).map φ := by
  have hsum : ∀ {γ : Type} (t : Finset γ) (f : γ → K), φ (∑ i ∈ t, f i) = ∑ i ∈ t, φ (f i) := by
    intro γ t f
    classical
    induction t using Finset.induction with
    | empty => simp only [Finset.sum_empty, h0]
    | insert a t ha ih => simp only [Finset.sum_insert ha, hadd, ih]
  have hmap_add : ∀ {m n : Type} (A B : KMatrix m n K),
      (add A B).map φ = add (A.map φ) (B.map φ) := fun A B ↦ by ext i j; exact hadd _ _
  have hmap_mul : ∀ {m p n : Type} [Fintype p] (A : KMatrix m p K) (B : KMatrix p n K),
      (mul A B).map φ = mul (A.map φ) (B.map φ) := by
    intro m p n _ A B; ext i j
    simp only [map, mul]
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦ hmul _ _
  have hmap_fromBlocks : ∀ {α β γ δ : Type} (A : KMatrix α γ K) (B : KMatrix α δ K)
      (C : KMatrix β γ K) (D : KMatrix β δ K),
      (fromBlocks A B C D).map φ = fromBlocks (A.map φ) (B.map φ) (C.map φ) (D.map φ) := by
    intro α β γ δ A B C D; ext i j; cases i <;> cases j <;> rfl
  have hunit : ∀ U : KMatrix Unit Unit K, (U.map φ)∗ = (U∗).map φ := by
    intro U
    have hU1 : (unitMatrixStar (K := K)).star U = U∗ :=
      kstar_unique (unitMatrixStar.one_le_star U) (unitMatrixStar.mul_star_le_star U)
        fun Z hZ1 hZmul ↦ by
          have hZ1' : le one Z := hZ1
          have hZ0 : le ((unitMatrixStar (K := K)).star U)
              (mul ((unitMatrixStar (K := K)).star U) Z) := by
            simpa only [mul_one_rect] using
              mul_mono_rect (le_refl_rect ((unitMatrixStar (K := K)).star U)) hZ1'
          exact le_trans_rect hZ0 (unitMatrixStar.star_mul_le_self U Z hZmul)
    have hU2 : (unitMatrixStar (K := L)).star (U.map φ) = (U.map φ)∗ :=
      kstar_unique (unitMatrixStar.one_le_star (U.map φ))
        (unitMatrixStar.mul_star_le_star (U.map φ))
        fun Z hZ1 hZmul ↦ by
          have hZ1' : le one Z := hZ1
          have hZ0 : le ((unitMatrixStar (K := L)).star (U.map φ))
              (mul ((unitMatrixStar (K := L)).star (U.map φ)) Z) := by
            simpa only [mul_one_rect] using
              mul_mono_rect (le_refl_rect ((unitMatrixStar (K := L)).star (U.map φ))) hZ1'
          exact le_trans_rect hZ0 (unitMatrixStar.star_mul_le_self (U.map φ) Z hZmul)
    rw [← hU1, ← hU2]
    ext i j
    cases i; cases j
    exact (hstar (U.entry () ())).symm
  have hfin : ∀ n : ℕ, ∀ A : KMatrix (Fin n) (Fin n) K, (A.map φ)∗ = (A∗).map φ := by
    intro n
    induction n with
    | zero => intro A; ext i; exact Fin.elim0 i
    | succ n ih =>
      intro A
      let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
        (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv
      let B := A.reindex e.symm e.symm
      have hA : A = B.reindex e e := by
        ext i j; simp only [B, reindex, Equiv.symm_symm, Equiv.apply_symm_apply]
      have hre₁ : (B.reindex e e).map φ = (B.map φ).reindex e e := rfl
      have hre₂ : ((B∗).reindex e e).map φ = ((B∗).map φ).reindex e e := rfl
      rw [hA, hre₁, kstar_reindex, kstar_reindex, hre₂]
      congr 1
      rw [← fromBlocks_toBlocks B, hmap_fromBlocks, kstar_fromBlocks_eq, kstar_fromBlocks_eq,
        hmap_fromBlocks]
      have hD := hunit B.toBlock₂₂
      have hE : (B.toBlock₁₁.map φ +
          mul (B.toBlock₁₂.map φ) (mul (B.toBlock₂₂.map φ)∗ (B.toBlock₂₁.map φ))) =
          (B.toBlock₁₁ + mul B.toBlock₁₂ (mul B.toBlock₂₂∗ B.toBlock₂₁)).map φ := by
        rw [hD]
        change add _ _ = _
        rw [← hmap_mul, ← hmap_mul, ← hmap_add]
        rfl
      have hF : (B.toBlock₁₁.map φ +
          mul (B.toBlock₁₂.map φ) (mul (B.toBlock₂₂.map φ)∗ (B.toBlock₂₁.map φ)))∗ =
          ((B.toBlock₁₁ + mul B.toBlock₁₂ (mul B.toBlock₂₂∗ B.toBlock₂₁))∗).map φ := by
        rw [hE, ih]
      dsimp only
      rw [hF, hD]
      congr 1
      · rw [← hmap_mul, ← hmap_mul]
      · rw [← hmap_mul, ← hmap_mul]
      · change add _ _ = (add _ _).map φ
        rw [hmap_add, hmap_mul, hmap_mul, hmap_mul, hmap_mul]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let B := M.reindex e.symm e.symm
  have hM : M = B.reindex e e := by
    ext i j; simp only [B, reindex, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hre₁ : (B.reindex e e).map φ = (B.map φ).reindex e e := rfl
  have hre₂ : ((B∗).reindex e e).map φ = ((B∗).map φ).reindex e e := rfl
  rw [hM, hre₁, kstar_reindex, kstar_reindex, hre₂, hfin]

end MatrixKStarLaws

/-! ### Kleene Algebra on Finite Idempotent Copo-Semirings and Power-Supremum Formula -/

section ConcreteStars

/-- A finite additively idempotent copo-semiring `S` is a Kleene algebra with `s∗ = copoStar s`. -/
@[expose, instance_reducible]
def copoKleeneAlgebraOfIdem {S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) : KleeneAlgebra S where
  toIdemSemiring := (copoToIdemCommSemiring hidem).toIdemSemiring
  kstar := copoStar
  one_le_kstar := one_le_copoStar
  mul_kstar_le_kstar s := by
    have h := (copoStar_eq_one_add_mul s).symm
    exact (copo_le_add_left 1 (s * copoStar s)).trans_eq h
  kstar_mul_le_kstar s := by
    have h := (copoStar_eq_one_add_mul_right s).symm
    exact (copo_le_add_left 1 (copoStar s * s)).trans_eq h
  mul_kstar_le_self a b h := by
    have hpow : ∀ n : ℕ, b * a ^ n ≤ b := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih =>
        calc b * a ^ (n + 1) = (b * a ^ n) * a := by rw [pow_succ, mul_assoc]
          _ ≤ b * a := copo_mul_le_mul ih le_rfl
          _ ≤ b := h
    change b * copoStar a ≤ b
    rw [← finSup_pow_eq_copoStar hidem a, mul_finSup hidem]
    exact finSup_le hidem hpow
  kstar_mul_le_self a b h := by
    have hpow : ∀ n : ℕ, a ^ n * b ≤ b := by
      intro n
      induction n with
      | zero => rw [pow_zero, one_mul]
      | succ n ih =>
        calc a ^ (n + 1) * b = a * (a ^ n * b) := by rw [pow_succ', mul_assoc]
          _ ≤ a * b := copo_mul_le_mul le_rfl ih
          _ ≤ b := h
    change copoStar a * b ≤ b
    rw [← finSup_pow_eq_copoStar hidem a, finSup_mul hidem]
    exact finSup_le hidem hpow

/-- In `KMatrix ι ι (FPS α S)`, the `(i, j)`-entry of `M∗` at word `w` equals the `finSup` of
`((M ^ k).entry i j).coeff w` over `k : ℕ`. -/
theorem kstar_fps_entry_coeff {α S ι : Type*} [CopoSemiring S] [Fintype S]
    [Fintype ι] [DecidableEq ι] (hidem : ∀ a : S, a + a = a)
    (M : KMatrix ι ι (FPS α S)) (i j : ι) (w : List α) :
    let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
    ((M∗).entry i j).coeff w = finSup (fun k : ℕ ↦ ((M ^ k).entry i j).coeff w) := by
  let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  let Msup : KMatrix ι ι (FPS α S) :=
    ⟨fun r c ↦ ⟨fun u ↦ finSup (fun k : ℕ ↦ ((M ^ k).entry r c).coeff u)⟩⟩
  have huniq : Msup = M∗ := by
    refine kstar_unique ?_ ?_ ?_
    · intro r c u
      have h0 : ((1 : KMatrix ι ι (FPS α S)).entry r c).coeff u = ((M ^ 0).entry r c).coeff u := by
        rw [pow_zero]
      rw [h0]
      exact le_finSup (fun k : ℕ ↦ ((M ^ k).entry r c).coeff u) 0
    · intro r c u
      rw [mul_entry, FPS.finset_sum_coeff]
      refine copo_sum_le_of_idem hidem fun l _ ↦ ?_
      rw [FPS.mul_coeff]
      refine copo_sum_le_of_idem hidem fun t ht ↦ ?_
      change (M.entry r l).coeff (u.take t) *
          finSup (fun k ↦ ((M ^ k).entry l c).coeff (u.drop t)) ≤
        finSup (fun k ↦ ((M ^ k).entry r c).coeff u)
      rw [mul_finSup hidem]
      refine finSup_le hidem fun k ↦ ?_
      have h1 : (M.entry r l).coeff (u.take t) * ((M ^ k).entry l c).coeff (u.drop t) ≤
          (M.entry r l * (M ^ k).entry l c).coeff u := by
        rw [FPS.mul_coeff]
        exact copo_single_le_sum (f := fun m ↦ (M.entry r l).coeff (u.take m) *
          ((M ^ k).entry l c).coeff (u.drop m)) ht
      have h2 : (M.entry r l * (M ^ k).entry l c).coeff u ≤ ((M * M ^ k).entry r c).coeff u := by
        rw [mul_entry, FPS.finset_sum_coeff]
        exact copo_single_le_sum (f := fun l' ↦ (M.entry r l' * (M ^ k).entry l' c).coeff u)
          (Finset.mem_univ l)
      have h3 : M * M ^ k = M ^ (k + 1) := (pow_succ' M k).symm
      rw [h3] at h2
      exact (h1.trans h2).trans (le_finSup (fun m ↦ ((M ^ m).entry r c).coeff u) (k + 1))
    · intro Z hZ1 hZmul r c u
      have hpow : ∀ k : ℕ, M ^ k ≤ Z := by
        intro k
        induction k with
        | zero => rw [pow_zero]; exact hZ1
        | succ k ih =>
          rw [pow_succ']
          exact (mul_right_mono ih).trans hZmul
      exact finSup_le hidem fun k ↦ hpow k r c u
  exact congrArg (fun N : KMatrix ι ι (FPS α S) ↦ (N.entry i j).coeff w) huniq.symm

end ConcreteStars

end KMatrix

end Papers.arxiv_2407_07570
