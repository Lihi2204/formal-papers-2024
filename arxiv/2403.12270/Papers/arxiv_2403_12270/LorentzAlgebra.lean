module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Restricted Lorentz Group `SO⁺(1, n)` and Bi-Invariant Geometry of `𝔰𝔬(1, n)`

This module formalizes the Lie-algebraic and semi-Riemannian structures on the restricted Lorentz
group `SO⁺(1, n)` and its Lie algebra `𝔰𝔬(1, n)` from Section 2.1 of Basquens, Lasanta, Mompó,
Varo, and Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and geometric diffusion*):

1. **Minkowski metric matrix `η` and restricted Lorentz group `SO⁺(1, n)`**:
   Signature weights `minkowskiSign n`, diagonal matrix
   `minkowskiMetricMatrix n = diag(-1, 1, …, 1)`, Lorentz group `LorentzGroup n` (`O(1, n)`),
   and restricted (proper orthochronous) Lorentz group `RestrictedLorentzGroup n` (`SO⁺(1, n)`).
2. **Trace bilinear form `B`, standard generators `X_{IJ}`, and bi-invariant connection `D`**:
   The Lie algebra `lorentzLieSubalgebra n` (`𝔰𝔬(1, n)`), ad-invariant trace form
   `B(X, Y) = -(1/2) tr(X Y)`, standard boost and rotation generators `X_{IJ}` (`0 ≤ I < J ≤ n`)
   satisfying `B(X_{I₁J₁}, X_{I₂J₂}) = η_{I₁I₂} η_{J₁J₂}`, and the bi-invariant Levi-Civita
   connection `D_X Y = (1/2)[X, Y]`.

## Main declarations

* `Papers.«arxiv-2403.12270».minkowskiSign`,
  `Papers.«arxiv-2403.12270».minkowskiMetricMatrix`,
  `Papers.«arxiv-2403.12270».LorentzGroup`,
  `Papers.«arxiv-2403.12270».RestrictedLorentzGroup`
* `Papers.«arxiv-2403.12270».lorentzLieSubalgebra`,
  `Papers.«arxiv-2403.12270».lorentzTraceForm`,
  `Papers.«arxiv-2403.12270».lorentzGeneratorMatrix`,
  `Papers.«arxiv-2403.12270».lorentzGenerator`,
  `Papers.«arxiv-2403.12270».lorentzTraceForm_generator_eq`,
  `Papers.«arxiv-2403.12270».biInvariantConnection`,
  `Papers.«arxiv-2403.12270».biInvariantConnection_torsion_free`,
  `Papers.«arxiv-2403.12270».biInvariantConnection_metric_compatible`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.1):
  - Minkowski metric `η_{IJ}` and `SO⁺(1, n)`: `minkowskiSign`, `minkowskiMetricMatrix`,
    `LorentzGroup`, `RestrictedLorentzGroup`.
  - Trace form `B(X, Y) = -(1/2) tr(XY)`, generators `X_{IJ}`, `B`-orthonormality, and
    bi-invariant connection `D_X Y = (1/2)[X, Y]`: `lorentzLieSubalgebra`, `lorentzTraceForm`,
    `lorentzGenerator`, `lorentzTraceForm_generator_eq`, `biInvariantConnection`.

-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2403_12270

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma sum_fin_one_add {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin (1 + n) → α) :
    ∑ i : Fin (1 + n), f i = f 0 + ∑ j : Fin n, f (Fin.natAdd 1 j) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_one]
  rfl

private lemma prod_fin_one_add {α : Type*} [CommMonoid α] (n : ℕ) (f : Fin (1 + n) → α) :
    ∏ i : Fin (1 + n), f i = f 0 * ∏ j : Fin n, f (Fin.natAdd 1 j) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_one]
  rfl

/-- Minkowski signature diagonal weights `(-1, 1, ..., 1)` on `Fin (1 + n)`. -/
@[expose] def minkowskiSign (n : ℕ) (i : Fin (1 + n)) : ℝ :=
  if i = 0 then -1 else 1

theorem minkowskiSign_def (n : ℕ) (i : Fin (1 + n)) :
    minkowskiSign n i = if i = 0 then -1 else 1 :=
  rfl

@[simp]
theorem minkowskiSign_zero (n : ℕ) : minkowskiSign n 0 = -1 := by
  simp [minkowskiSign]

@[simp]
theorem minkowskiSign_natAdd (n : ℕ) (k : Fin n) : minkowskiSign n (Fin.natAdd 1 k) = 1 := by
  have hne : Fin.natAdd 1 k ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp [minkowskiSign, hne]

@[simp]
theorem minkowskiSign_sq (n : ℕ) (i : Fin (1 + n)) : minkowskiSign n i ^ 2 = 1 := by
  unfold minkowskiSign
  split_ifs <;> norm_num

@[simp]
theorem minkowskiSign_mul_self (n : ℕ) (i : Fin (1 + n)) :
    minkowskiSign n i * minkowskiSign n i = 1 := by
  simpa only [sq] using minkowskiSign_sq n i

theorem prod_minkowskiSign (n : ℕ) : (∏ i : Fin (1 + n), minkowskiSign n i) = -1 := by
  rw [prod_fin_one_add, minkowskiSign_zero]
  simp

/-- The Minkowski metric matrix `η = diag(-1, 1, ..., 1)` on `Fin (1 + n)`. -/
@[expose] def minkowskiMetricMatrix (n : ℕ) : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
  Matrix.diagonal (minkowskiSign n)

theorem minkowskiMetricMatrix_def (n : ℕ) :
    minkowskiMetricMatrix n = Matrix.diagonal (minkowskiSign n) :=
  rfl

@[simp]
theorem minkowskiMetricMatrix_transpose (n : ℕ) :
    (minkowskiMetricMatrix n)ᵀ = minkowskiMetricMatrix n := by
  simp [minkowskiMetricMatrix]

@[simp]
theorem minkowskiMetricMatrix_mul_self (n : ℕ) :
    minkowskiMetricMatrix n * minkowskiMetricMatrix n = 1 := by
  ext i j
  simp only [minkowskiMetricMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem det_minkowskiMetricMatrix (n : ℕ) : (minkowskiMetricMatrix n).det = -1 := by
  rw [minkowskiMetricMatrix_def, Matrix.det_diagonal, prod_minkowskiSign]

private lemma lorentz_inv_val_eq {n : ℕ}
    {A : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ}
    (hA : A.valᵀ * minkowskiMetricMatrix n * A.val = minkowskiMetricMatrix n) :
    A⁻¹.val = minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n := by
  have h1 : (minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n) * A.val = 1 := by
    calc (minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n) * A.val
        = minkowskiMetricMatrix n * (A.valᵀ * minkowskiMetricMatrix n * A.val) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMetricMatrix n * minkowskiMetricMatrix n := by rw [hA]
      _ = 1 := minkowskiMetricMatrix_mul_self n
  calc A⁻¹.val
      = 1 * A⁻¹.val := (Matrix.one_mul _).symm
    _ = ((minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n) * A.val) * A⁻¹.val := by
        rw [h1]
    _ = (minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n) * (A.val * A⁻¹.val) := by
        simp only [Matrix.mul_assoc]
    _ = minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n := by
        rw [Units.mul_inv, Matrix.mul_one]

private lemma lorentz_mul_eta_mul_transpose {n : ℕ}
    {A : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ}
    (hA : A.valᵀ * minkowskiMetricMatrix n * A.val = minkowskiMetricMatrix n) :
    A.val * minkowskiMetricMatrix n * A.valᵀ = minkowskiMetricMatrix n := by
  have hinv := lorentz_inv_val_eq hA
  have h2 : A.val * A⁻¹.val = 1 := Units.mul_inv A
  rw [hinv] at h2
  calc A.val * minkowskiMetricMatrix n * A.valᵀ
      = (A.val * minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n) *
          minkowskiMetricMatrix n := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          minkowskiMetricMatrix_mul_self, Matrix.mul_one]
    _ = (A.val * (minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n)) *
          minkowskiMetricMatrix n := by
        simp only [Matrix.mul_assoc]
    _ = 1 * minkowskiMetricMatrix n := by rw [h2]
    _ = minkowskiMetricMatrix n := Matrix.one_mul _

private lemma lorentz_col_zero_sq {n : ℕ} (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)
    (hM : Mᵀ * minkowskiMetricMatrix n * M = minkowskiMetricMatrix n) :
    M 0 0 ^ 2 = 1 + ∑ j : Fin n, M (Fin.natAdd 1 j) 0 ^ 2 := by
  have h00 := congrFun (congrFun hM 0) 0
  rw [Matrix.mul_apply, sum_fin_one_add] at h00
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetricMatrix,
    Matrix.diagonal_apply, ↓reduceIte, minkowskiSign_zero] at h00
  have h0 : (∑ j : Fin (1 + n), M j 0 * if j = 0 then minkowskiSign n j else 0) = -M 0 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [minkowskiSign_zero]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hsucc : ∑ j : Fin n,
      (∑ j_1 : Fin (1 + n), M j_1 0 *
        if j_1 = Fin.natAdd 1 j then minkowskiSign n j_1 else 0) *
        M (Fin.natAdd 1 j) 0 = ∑ j : Fin n, M (Fin.natAdd 1 j) 0 ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (Fin.natAdd 1 j)]
    · simp [minkowskiSign_natAdd, sq]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, hsucc] at h00
  linarith [show -M 0 0 * M 0 0 = -(M 0 0 ^ 2) by ring]

private lemma lorentz_row_zero_sq {n : ℕ} (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)
    (hM : M * minkowskiMetricMatrix n * Mᵀ = minkowskiMetricMatrix n) :
    M 0 0 ^ 2 = 1 + ∑ j : Fin n, M 0 (Fin.natAdd 1 j) ^ 2 := by
  have h := lorentz_col_zero_sq Mᵀ (by simpa [Matrix.mul_assoc] using hM)
  simpa using h

/-- The Lorentz group `O(1, n)` of invertible `(1 + n) × (1 + n)` real matrices satisfying
`Λᵀ η Λ = η`. -/
def LorentzGroup (n : ℕ) : Subgroup (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ where
  carrier := {Λ | Λ.valᵀ * minkowskiMetricMatrix n * Λ.val = minkowskiMetricMatrix n}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.transpose_mul] at hA hB ⊢
    calc B.valᵀ * A.valᵀ * minkowskiMetricMatrix n * (A.val * B.val)
        = B.valᵀ * (A.valᵀ * minkowskiMetricMatrix n * A.val) * B.val := by
          simp only [Matrix.mul_assoc]
      _ = B.valᵀ * minkowskiMetricMatrix n * B.val := by rw [hA]
      _ = minkowskiMetricMatrix n := hB
  one_mem' := by simp
  inv_mem' {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [lorentz_inv_val_eq hA, Matrix.transpose_mul, Matrix.transpose_mul,
      minkowskiMetricMatrix_transpose, Matrix.transpose_transpose]
    have hmul : A.val * minkowskiMetricMatrix n * A.valᵀ = minkowskiMetricMatrix n :=
      lorentz_mul_eta_mul_transpose hA
    calc minkowskiMetricMatrix n * (A.val * minkowskiMetricMatrix n) * minkowskiMetricMatrix n *
          (minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n)
        = minkowskiMetricMatrix n * A.val *
          (minkowskiMetricMatrix n * minkowskiMetricMatrix n) *
          minkowskiMetricMatrix n * A.valᵀ * minkowskiMetricMatrix n := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMetricMatrix n * (A.val * minkowskiMetricMatrix n * A.valᵀ) *
          minkowskiMetricMatrix n := by
          rw [minkowskiMetricMatrix_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = minkowskiMetricMatrix n * minkowskiMetricMatrix n * minkowskiMetricMatrix n := by
          rw [hmul]
      _ = minkowskiMetricMatrix n := by
          rw [minkowskiMetricMatrix_mul_self, Matrix.one_mul]

theorem mem_lorentzGroup_iff (n : ℕ) (Λ : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ) :
    Λ ∈ LorentzGroup n ↔
      Λ.valᵀ * minkowskiMetricMatrix n * Λ.val = minkowskiMetricMatrix n :=
  Iff.rfl

theorem LorentzGroup.val_inv_eq {n : ℕ} {Λ : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ}
    (hΛ : Λ ∈ LorentzGroup n) :
    Λ⁻¹.val = minkowskiMetricMatrix n * Λ.valᵀ * minkowskiMetricMatrix n :=
  lorentz_inv_val_eq ((mem_lorentzGroup_iff n Λ).mp hΛ)

theorem LorentzGroup.mul_minkowski_mul_transpose {n : ℕ}
    {Λ : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ} (hΛ : Λ ∈ LorentzGroup n) :
    Λ.val * minkowskiMetricMatrix n * Λ.valᵀ = minkowskiMetricMatrix n :=
  lorentz_mul_eta_mul_transpose ((mem_lorentzGroup_iff n Λ).mp hΛ)

/-- The restricted (proper, orthochronous) Lorentz group `SO⁺(1, n)`: Lorentz transformations
with `det Λ = 1` and `Λ₀₀ > 0`. -/
def RestrictedLorentzGroup (n : ℕ) : Subgroup (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ where
  carrier := {Λ | Λ ∈ LorentzGroup n ∧ Λ.val.det = 1 ∧ 0 < Λ.val 0 0}
  mul_mem' {A B} hA hB := by
    refine ⟨(LorentzGroup n).mul_mem hA.1 hB.1, ?_, ?_⟩
    · simp only [Units.val_mul, Matrix.det_mul, hA.2.1, hB.2.1, mul_one]
    · have hrow := lorentz_row_zero_sq A.val (LorentzGroup.mul_minkowski_mul_transpose hA.1)
      have hcol := lorentz_col_zero_sq B.val ((mem_lorentzGroup_iff n B).mp hB.1)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j ↦ A.val 0 (Fin.natAdd 1 j)) (fun j ↦ B.val (Fin.natAdd 1 j) 0)
      have hsumA : ∑ j : Fin n, A.val 0 (Fin.natAdd 1 j) ^ 2 = A.val 0 0 ^ 2 - 1 := by linarith
      have hsumB : ∑ j : Fin n, B.val (Fin.natAdd 1 j) 0 ^ 2 = B.val 0 0 ^ 2 - 1 := by linarith
      have hnnA : 0 ≤ A.val 0 0 ^ 2 - 1 := by
        rw [← hsumA]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnnB : 0 ≤ B.val 0 0 ^ 2 - 1 := by
        rw [← hsumB]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hsumA, hsumB] at hcs
      have hlt : (A.val 0 0 ^ 2 - 1) * (B.val 0 0 ^ 2 - 1) < (A.val 0 0 * B.val 0 0) ^ 2 := by
        nlinarith [sq_pos_of_pos hA.2.2, sq_pos_of_pos hB.2.2]
      have hsq : (∑ j : Fin n, A.val 0 (Fin.natAdd 1 j) * B.val (Fin.natAdd 1 j) 0) ^ 2 <
          (A.val 0 0 * B.val 0 0) ^ 2 := lt_of_le_of_lt hcs hlt
      have hab : 0 < A.val 0 0 * B.val 0 0 := mul_pos hA.2.2 hB.2.2
      rw [Units.val_mul, Matrix.mul_apply, sum_fin_one_add]
      nlinarith
  one_mem' := ⟨(LorentzGroup n).one_mem, by simp, by simp⟩
  inv_mem' {A} hA := by
    refine ⟨(LorentzGroup n).inv_mem hA.1, ?_, ?_⟩
    · have hmul : A.val.det * A⁻¹.val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      rw [hA.2.1, one_mul] at hmul
      exact hmul
    · rw [LorentzGroup.val_inv_eq hA.1]
      simp only [minkowskiMetricMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [minkowskiSign_zero, hA.2.2]
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ 0) h

theorem mem_restrictedLorentzGroup_iff (n : ℕ) (Λ : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ) :
    Λ ∈ RestrictedLorentzGroup n ↔
      Λ ∈ LorentzGroup n ∧ Λ.val.det = 1 ∧ 0 < Λ.val 0 0 :=
  Iff.rfl

/-- The Lorentz Lie algebra `𝔰𝔬(1, n)` of `(1 + n) × (1 + n)` real matrices `X` satisfying
`Xᵀ η + η X = 0`. -/
def lorentzLieSubalgebra (n : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) where
  carrier := {X | Xᵀ * minkowskiMetricMatrix n + minkowskiMetricMatrix n * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add] at hX hY ⊢
    calc (Xᵀ * minkowskiMetricMatrix n + Yᵀ * minkowskiMetricMatrix n) +
          (minkowskiMetricMatrix n * X + minkowskiMetricMatrix n * Y)
        = (Xᵀ * minkowskiMetricMatrix n + minkowskiMetricMatrix n * X) +
          (Yᵀ * minkowskiMetricMatrix n + minkowskiMetricMatrix n * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm] at hX ⊢
    rw [← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub] at hX hY ⊢
    have hX' : Xᵀ * minkowskiMetricMatrix n = -(minkowskiMetricMatrix n * X) :=
      eq_neg_of_add_eq_zero_left hX
    have hY' : Yᵀ * minkowskiMetricMatrix n = -(minkowskiMetricMatrix n * Y) :=
      eq_neg_of_add_eq_zero_left hY
    have h1 : Yᵀ * Xᵀ * minkowskiMetricMatrix n = minkowskiMetricMatrix n * (Y * X) := by
      rw [Matrix.mul_assoc, hX', Matrix.mul_neg, ← Matrix.mul_assoc, hY',
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have h2 : Xᵀ * Yᵀ * minkowskiMetricMatrix n = minkowskiMetricMatrix n * (X * Y) := by
      rw [Matrix.mul_assoc, hY', Matrix.mul_neg, ← Matrix.mul_assoc, hX',
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    rw [h1, h2]
    abel

theorem mem_lorentzLieSubalgebra_iff (n : ℕ) (X : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) :
    X ∈ lorentzLieSubalgebra n ↔
      Xᵀ * minkowskiMetricMatrix n + minkowskiMetricMatrix n * X = 0 :=
  Iff.rfl

theorem lorentzLieSubalgebra.ad_mem {n : ℕ}
    {Λ : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ} (hΛ : Λ ∈ LorentzGroup n)
    {X : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ} (hX : X ∈ lorentzLieSubalgebra n) :
    Λ.val * X * Λ⁻¹.val ∈ lorentzLieSubalgebra n := by
  rw [mem_lorentzLieSubalgebra_iff, LorentzGroup.val_inv_eq hΛ]
  have hX' : Xᵀ * minkowskiMetricMatrix n + minkowskiMetricMatrix n * X = 0 := hX
  simp only [Matrix.transpose_mul, minkowskiMetricMatrix_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  have h1 : minkowskiMetricMatrix n * ((Xᵀ * minkowskiMetricMatrix n +
      minkowskiMetricMatrix n * X) * (minkowskiMetricMatrix n * (Λ.valᵀ *
      minkowskiMetricMatrix n))) = 0 := by
    rw [hX', Matrix.zero_mul, Matrix.mul_zero]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at h1
  have ht1 : minkowskiMetricMatrix n * (Xᵀ * (minkowskiMetricMatrix n *
      (minkowskiMetricMatrix n * (Λ.valᵀ * minkowskiMetricMatrix n)))) =
      minkowskiMetricMatrix n * (Xᵀ * (Λ.valᵀ * minkowskiMetricMatrix n)) := by
    rw [← Matrix.mul_assoc (minkowskiMetricMatrix n) (minkowskiMetricMatrix n),
      minkowskiMetricMatrix_mul_self, Matrix.one_mul]
  have ht2 : minkowskiMetricMatrix n * (minkowskiMetricMatrix n * (X *
      (minkowskiMetricMatrix n * (Λ.valᵀ * minkowskiMetricMatrix n)))) =
      X * (minkowskiMetricMatrix n * (Λ.valᵀ * minkowskiMetricMatrix n)) := by
    rw [← Matrix.mul_assoc (minkowskiMetricMatrix n) (minkowskiMetricMatrix n),
      minkowskiMetricMatrix_mul_self, Matrix.one_mul]
  rw [ht1, ht2] at h1
  calc minkowskiMetricMatrix n * (Λ.val * (minkowskiMetricMatrix n *
          (Xᵀ * (Λ.valᵀ * minkowskiMetricMatrix n)))) +
        minkowskiMetricMatrix n * (Λ.val * (X *
          (minkowskiMetricMatrix n * (Λ.valᵀ * minkowskiMetricMatrix n))))
      = minkowskiMetricMatrix n * (Λ.val *
          (minkowskiMetricMatrix n * (Xᵀ * (Λ.valᵀ * minkowskiMetricMatrix n)) +
            X * (minkowskiMetricMatrix n * (Λ.valᵀ * minkowskiMetricMatrix n)))) := by
        rw [← Matrix.mul_add, ← Matrix.mul_add]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.mul_zero]

/-- The trace bilinear form `B(X, Y) = -(1/2) tr(X Y)` on the Lorentz Lie algebra `𝔰𝔬(1, n)`. -/
@[expose] def lorentzTraceForm (n : ℕ) (X Y : lorentzLieSubalgebra n) : ℝ :=
  -(1 / 2 : ℝ) * ((X : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *
    (Y : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)).trace

theorem lorentzTraceForm_def (n : ℕ) (X Y : lorentzLieSubalgebra n) :
    lorentzTraceForm n X Y =
      -(1 / 2 : ℝ) * ((X : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *
        (Y : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)).trace :=
  rfl

/-- `lorentzTraceForm` is symmetric. -/
theorem lorentzTraceForm_symm (n : ℕ) (X Y : lorentzLieSubalgebra n) :
    lorentzTraceForm n X Y = lorentzTraceForm n Y X := by
  simp only [lorentzTraceForm_def]
  rw [Matrix.trace_mul_comm]

/-- `lorentzTraceForm` is `Ad`-invariant under conjugation by `Λ ∈ O(1, n)`. -/
theorem lorentzTraceForm_conj {n : ℕ}
    {Λ : (Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)ˣ} (hΛ : Λ ∈ LorentzGroup n)
    (X Y : lorentzLieSubalgebra n) :
    lorentzTraceForm n
        ⟨Λ.val * X.1 * Λ⁻¹.val, lorentzLieSubalgebra.ad_mem hΛ X.2⟩
        ⟨Λ.val * Y.1 * Λ⁻¹.val, lorentzLieSubalgebra.ad_mem hΛ Y.2⟩ =
      lorentzTraceForm n X Y := by
  simp only [lorentzTraceForm_def]
  congr 1
  have hmul : (Λ.val * X.1 * Λ⁻¹.val) * (Λ.val * Y.1 * Λ⁻¹.val) =
      Λ.val * (X.1 * Y.1) * Λ⁻¹.val := by
    calc (Λ.val * X.1 * Λ⁻¹.val) * (Λ.val * Y.1 * Λ⁻¹.val)
        = Λ.val * X.1 * (Λ⁻¹.val * Λ.val) * Y.1 * Λ⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = Λ.val * (X.1 * Y.1) * Λ⁻¹.val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- The matrix `(X_{IJ})^K_L = δ^K_I η_{JL} - δ^K_J η_{IL}` for `I, J : Fin (1 + n)`. -/
@[expose] def lorentzGeneratorMatrix (n : ℕ) (I J : Fin (1 + n)) :
    Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ :=
  Matrix.of fun K L ↦
    (if K = I then 1 else 0) * minkowskiSign n J * (if J = L then 1 else 0) -
      (if K = J then 1 else 0) * minkowskiSign n I * (if I = L then 1 else 0)

theorem lorentzGeneratorMatrix_apply (n : ℕ) (I J K L : Fin (1 + n)) :
    lorentzGeneratorMatrix n I J K L =
      (if K = I then 1 else 0) * minkowskiSign n J * (if J = L then 1 else 0) -
        (if K = J then 1 else 0) * minkowskiSign n I * (if I = L then 1 else 0) :=
  rfl

private lemma ite_eq_comm {α : Type*} [DecidableEq α] (a b : α) :
    (if a = b then (1 : ℝ) else 0) = (if b = a then 1 else 0) := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun h2 ↦ h h2.symm
    simp only [h, h', ite_false]

/-- Every generator matrix `X_{IJ}` lies in `𝔰𝔬(1, n)`. -/
theorem lorentzGeneratorMatrix_mem (n : ℕ) (I J : Fin (1 + n)) :
    lorentzGeneratorMatrix n I J ∈ lorentzLieSubalgebra n := by
  rw [mem_lorentzLieSubalgebra_iff]
  ext K L
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    minkowskiMetricMatrix_def, Matrix.diagonal_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single L, Finset.sum_eq_single K]
  · simp only [lorentzGeneratorMatrix_apply, ↓reduceIte]
    rw [ite_eq_comm J L, ite_eq_comm I L, ite_eq_comm J K, ite_eq_comm I K]
    by_cases hKI : K = I <;> by_cases hKJ : K = J <;>
      by_cases hLI : L = I <;> by_cases hLJ : L = J <;>
      simp only [hKI, hKJ, hLI, hLJ, ite_true, ite_false] <;>
      (try subst hKI) <;> (try subst hKJ) <;> (try subst hLI) <;> (try subst hLJ) <;>
      simp_all
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ K) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ L) h

/-- The standard generator `X_{IJ} ∈ 𝔰𝔬(1, n)` for `I, J : Fin (1 + n)`. -/
@[expose] def lorentzGenerator (n : ℕ) (I J : Fin (1 + n)) : lorentzLieSubalgebra n :=
  ⟨lorentzGeneratorMatrix n I J, lorentzGeneratorMatrix_mem n I J⟩

@[simp]
theorem lorentzGenerator_coe (n : ℕ) (I J : Fin (1 + n)) :
    (lorentzGenerator n I J : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) =
      lorentzGeneratorMatrix n I J :=
  rfl

private lemma ite_prod4 {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : α) (c : ℝ) :
    (if a₁ = b₁ then (1 : ℝ) else 0) * (if a₂ = b₂ then 1 else 0) *
      (if a₃ = b₃ then 1 else 0) * (if a₄ = b₄ then 1 else 0) * c =
    if a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ then c else 0 := by
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;>
    by_cases h3 : a₃ = b₃ <;> by_cases h4 : a₄ = b₄ <;>
    simp [h1, h2, h3, h4]

private lemma lorentzTraceForm_summand_eq_zero {n : ℕ} {I₁ J₁ I₂ J₂ K L : Fin (1 + n)}
    (h₁ : I₁ < J₁) (h₂ : I₂ < J₂) (hne : ¬(I₁ = I₂ ∧ J₁ = J₂)) :
    (if K = I₁ ∧ L = J₁ ∧ J₁ = I₂ ∧ J₂ = I₁ then
        minkowskiSign n J₁ * minkowskiSign n J₂ else 0) -
      (if K = I₁ ∧ L = J₁ ∧ J₁ = J₂ ∧ I₂ = I₁ then
        minkowskiSign n J₁ * minkowskiSign n I₂ else 0) -
      (if K = J₁ ∧ L = I₁ ∧ I₁ = I₂ ∧ J₂ = J₁ then
        minkowskiSign n I₁ * minkowskiSign n J₂ else 0) +
      (if K = J₁ ∧ L = I₁ ∧ I₁ = J₂ ∧ I₂ = J₁ then
        minkowskiSign n I₁ * minkowskiSign n I₂ else 0) = 0 := by
  by_cases c1 : K = I₁ ∧ L = J₁ ∧ J₁ = I₂ ∧ J₂ = I₁
  · exfalso; exact lt_irrefl I₁ (h₁.trans (c1.2.2.1 ▸ c1.2.2.2 ▸ h₂))
  by_cases c2 : K = I₁ ∧ L = J₁ ∧ J₁ = J₂ ∧ I₂ = I₁
  · exfalso; exact hne ⟨c2.2.2.2.symm, c2.2.2.1⟩
  by_cases c3 : K = J₁ ∧ L = I₁ ∧ I₁ = I₂ ∧ J₂ = J₁
  · exfalso; exact hne ⟨c3.2.2.1, c3.2.2.2.symm⟩
  by_cases c4 : K = J₁ ∧ L = I₁ ∧ I₁ = J₂ ∧ I₂ = J₁
  · exfalso; exact lt_irrefl I₁ ((c4.2.2.1 ▸ h₂).trans' (c4.2.2.2 ▸ h₁))
  simp only [c1, c2, c3, c4, ite_false]
  ring

/-- **Orthonormality of `X_{IJ}` (`I < J`) with respect to the trace form `B`**:
`B(X_{I₁ J₁}, X_{I₂ J₂}) = η_{I₁ I₂} η_{J₁ J₂}` for `I₁ < J₁` and `I₂ < J₂`. -/
theorem lorentzTraceForm_generator_eq (n : ℕ)
    {I₁ J₁ I₂ J₂ : Fin (1 + n)} (h₁ : I₁ < J₁) (h₂ : I₂ < J₂) :
    lorentzTraceForm n (lorentzGenerator n I₁ J₁) (lorentzGenerator n I₂ J₂) =
      (if I₁ = I₂ then minkowskiSign n I₁ else 0) *
        (if J₁ = J₂ then minkowskiSign n J₁ else 0) := by
  simp only [lorentzTraceForm_def, lorentzGenerator_coe, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, lorentzGeneratorMatrix_apply]
  have h1 : I₁ ≠ J₁ := h₁.ne
  have hsum : ∀ K L : Fin (1 + n),
      ((if K = I₁ then (1 : ℝ) else 0) * minkowskiSign n J₁ * (if J₁ = L then 1 else 0) -
        (if K = J₁ then 1 else 0) * minkowskiSign n I₁ * (if I₁ = L then 1 else 0)) *
      ((if L = I₂ then 1 else 0) * minkowskiSign n J₂ * (if J₂ = K then 1 else 0) -
        (if L = J₂ then 1 else 0) * minkowskiSign n I₂ * (if I₂ = K then 1 else 0)) =
      (if K = I₁ ∧ L = J₁ ∧ J₁ = I₂ ∧ J₂ = I₁ then
          minkowskiSign n J₁ * minkowskiSign n J₂ else 0) -
      (if K = I₁ ∧ L = J₁ ∧ J₁ = J₂ ∧ I₂ = I₁ then
          minkowskiSign n J₁ * minkowskiSign n I₂ else 0) -
      (if K = J₁ ∧ L = I₁ ∧ I₁ = I₂ ∧ J₂ = J₁ then
          minkowskiSign n I₁ * minkowskiSign n J₂ else 0) +
      (if K = J₁ ∧ L = I₁ ∧ I₁ = J₂ ∧ I₂ = J₁ then
          minkowskiSign n I₁ * minkowskiSign n I₂ else 0) := by
    intro K L
    have e1 :
        ((if K = I₁ then (1 : ℝ) else 0) * minkowskiSign n J₁ * (if J₁ = L then 1 else 0) -
          (if K = J₁ then 1 else 0) * minkowskiSign n I₁ * (if I₁ = L then 1 else 0)) *
        ((if L = I₂ then 1 else 0) * minkowskiSign n J₂ * (if J₂ = K then 1 else 0) -
          (if L = J₂ then 1 else 0) * minkowskiSign n I₂ * (if I₂ = K then 1 else 0)) =
        (if K = I₁ then (1 : ℝ) else 0) * (if J₁ = L then 1 else 0) *
          (if L = I₂ then 1 else 0) * (if J₂ = K then 1 else 0) *
          (minkowskiSign n J₁ * minkowskiSign n J₂) -
        (if K = I₁ then (1 : ℝ) else 0) * (if J₁ = L then 1 else 0) *
          (if L = J₂ then 1 else 0) * (if I₂ = K then 1 else 0) *
          (minkowskiSign n J₁ * minkowskiSign n I₂) -
        (if K = J₁ then (1 : ℝ) else 0) * (if I₁ = L then 1 else 0) *
          (if L = I₂ then 1 else 0) * (if J₂ = K then 1 else 0) *
          (minkowskiSign n I₁ * minkowskiSign n J₂) +
        (if K = J₁ then (1 : ℝ) else 0) * (if I₁ = L then 1 else 0) *
          (if L = J₂ then 1 else 0) * (if I₂ = K then 1 else 0) *
          (minkowskiSign n I₁ * minkowskiSign n I₂) := by ring
    rw [e1, ite_prod4, ite_prod4, ite_prod4, ite_prod4]
    by_cases hKI : K = I₁ <;> by_cases hKJ : K = J₁ <;>
      by_cases hJL : J₁ = L <;> by_cases hIL : I₁ = L <;>
      simp_all <;> split_ifs <;> simp_all
  simp_rw [hsum]
  have hcalc : (∑ x : Fin (1 + n), ∑ x_1 : Fin (1 + n),
      ((if x = I₁ ∧ x_1 = J₁ ∧ J₁ = I₂ ∧ J₂ = I₁ then
          minkowskiSign n J₁ * minkowskiSign n J₂ else 0) -
        (if x = I₁ ∧ x_1 = J₁ ∧ J₁ = J₂ ∧ I₂ = I₁ then
          minkowskiSign n J₁ * minkowskiSign n I₂ else 0) -
        (if x = J₁ ∧ x_1 = I₁ ∧ I₁ = I₂ ∧ J₂ = J₁ then
          minkowskiSign n I₁ * minkowskiSign n J₂ else 0) +
        (if x = J₁ ∧ x_1 = I₁ ∧ I₁ = J₂ ∧ I₂ = J₁ then
          minkowskiSign n I₁ * minkowskiSign n I₂ else 0))) =
      -2 * ((if I₁ = I₂ then minkowskiSign n I₁ else 0) *
        (if J₁ = J₂ then minkowskiSign n J₁ else 0)) := by
    by_cases hI : I₁ = I₂ <;> by_cases hJ : J₁ = J₂
    · subst hI; subst hJ
      rw [Finset.sum_eq_add I₁ J₁ h1]
      · simp [h1, h1.symm]
        ring
      · intro K _ hK
        rcases hK with ⟨hKI, hKJ⟩
        refine Finset.sum_eq_zero fun L _ ↦ ?_
        simp [hKI, hKJ]
      · intro h; exact absurd (Finset.mem_univ I₁) h
      · intro h; exact absurd (Finset.mem_univ J₁) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hJ), mul_zero]
      norm_num
      exact Finset.sum_eq_zero fun K _ ↦ Finset.sum_eq_zero fun L _ ↦
        lorentzTraceForm_summand_eq_zero h₁ h₂ (fun ⟨_, b⟩ ↦ hJ b)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hI), zero_mul]
      norm_num
      exact Finset.sum_eq_zero fun K _ ↦ Finset.sum_eq_zero fun L _ ↦
        lorentzTraceForm_summand_eq_zero h₁ h₂ (fun ⟨a, _⟩ ↦ hI a)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hI), zero_mul]
      norm_num
      exact Finset.sum_eq_zero fun K _ ↦ Finset.sum_eq_zero fun L _ ↦
        lorentzTraceForm_summand_eq_zero h₁ h₂ (fun ⟨a, _⟩ ↦ hI a)
  rw [hcalc]
  ring

/-- The Levi-Civita connection `D_X Y = (1/2)[X, Y]` of the bi-invariant metric on `𝔰𝔬(1, n)`. -/
@[expose] def biInvariantConnection (n : ℕ) (X Y : lorentzLieSubalgebra n) :
    lorentzLieSubalgebra n :=
  (1 / 2 : ℝ) • ⁅X, Y⁆

theorem biInvariantConnection_def (n : ℕ) (X Y : lorentzLieSubalgebra n) :
    biInvariantConnection n X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ :=
  rfl

/-- `D_X Y = (1/2)[X, Y]` is torsion-free (`D_X Y - D_Y X = [X, Y]`). -/
theorem biInvariantConnection_torsion_free (n : ℕ) (X Y : lorentzLieSubalgebra n) :
    biInvariantConnection n X Y - biInvariantConnection n Y X = ⁅X, Y⁆ := by
  simp only [biInvariantConnection_def, ← lie_skew Y X, smul_neg]
  module

/-- `D_X Y = (1/2)[X, Y]` is metric-compatible with `lorentzTraceForm`. -/
theorem biInvariantConnection_metric_compatible (n : ℕ) (X Y Z : lorentzLieSubalgebra n) :
    lorentzTraceForm n (biInvariantConnection n X Y) Z +
      lorentzTraceForm n Y (biInvariantConnection n X Z) = 0 := by
  simp only [biInvariantConnection_def, lorentzTraceForm_def, SetLike.val_smul,
    LieSubalgebra.coe_bracket, Ring.lie_def, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  have h1 : (Y.1 * (X.1 * Z.1)).trace = (X.1 * Z.1 * Y.1).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have h2 : (Y.1 * (Z.1 * X.1)).trace = (X.1 * Y.1 * Z.1).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have h3 : (Y.1 * X.1 * Z.1).trace = (X.1 * Z.1 * Y.1).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [h1, h2, h3]
  ring

end Papers.arxiv_2403_12270
