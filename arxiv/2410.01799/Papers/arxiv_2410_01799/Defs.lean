module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex W. Neal Riasanovsky, Sarah El Kazdadi,
   "Efficient $1$-bit tensor approximations", arXiv:2410.01799,
   https://arxiv.org/abs/2410.01799. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Probability.MatrixSampling.CutNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Efficient 1-Bit Tensor Approximations

This module defines the foundational carriers, norms, and decomposition structures for the
formalization of Alex W. Neal Riasanovsky and Sarah El Kazdadi,
*Efficient $1$-bit tensor approximations* (`arXiv:2410.01799`), covering Sections 2, 3, and 5.

## Main definitions

- `SignBitset`, `signBitToReal`, `signVecToReal`, `IsSignVec`, `signBitOfReal`,
  `signBitsetOfVec`: `{-1, 1}`-valued sign vectors and their 1-bit bitset encoding
  (`true` encodes `-1`, `false` encodes `1`).
- `l1Norm`, `frobeniusInner`, `toMatrixEuclidean`, `matrixInftyToOneOp`: vector `ℓ¹` norm,
  matrix Frobenius inner product and `EuclideanSpace` isometry, and the `ℓ∞ → ℓ¹` operator.
- `rectIndicator`, `unsignedCutNorm`, `FriezeKannanDecomp`: Section 2.1 unsigned cut norm and
  Frieze–Kannan decompositions.
- `signedCutNorm`, `SignedCutDecomp`: Section 2.2 signed cut norm and width-`w` signed cut
  decompositions `A - R_w = S_w C_w T_wᵀ = ∑ j, c_j s_j t_jᵀ`.
- `TensorIndex`, `Tensor`, `SignTensorFactors`, `rankOneSignTensor`, `tensorSignedCutNorm`,
  `modeContract`, `modeContractExcept`, `TensorSignedCutDecomp`: Section 5 arbitrary-order
  tensor carriers, rank-1 sign tensor frame `σ(n)`, mode-`i` contraction, and tensor signed cut
  decompositions.
-/

public section

namespace Papers.arxiv_2410_01799

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Sign Vectors and 1-Bit Bitset Representation -/

/-- A bitset representation of a `{-1, 1}`-valued vector in `ℝ^n`, where `true` (a 1-bit)
encodes `-1` and `false` (a 0-bit) encodes `+1` (Sections 3.1 and 3.4). -/
public abbrev SignBitset (n : ℕ) := Fin n → Bool

/-- Decode a single sign bit to `{-1, 1} ⊂ ℝ`: `true ↦ -1`, `false ↦ 1`. -/
def signBitToReal (b : Bool) : ℝ := if b then -1 else 1

/-- `false` decodes to `1`. -/
@[simp]
theorem signBitToReal_false : signBitToReal false = 1 := by rfl

/-- `true` decodes to `-1`. -/
@[simp]
theorem signBitToReal_true : signBitToReal true = -1 := by rfl

/-- Flipping a sign bit negates its real value. -/
@[simp]
theorem signBitToReal_not (b : Bool) : signBitToReal (!b) = -signBitToReal b := by
  cases b <;> norm_num [signBitToReal]

/-- The square of any decoded sign bit is `1`. -/
@[simp]
theorem signBitToReal_sq (b : Bool) : (signBitToReal b) ^ 2 = 1 := by
  cases b <;> norm_num [signBitToReal]

/-- Multiplying a decoded sign bit by itself gives `1`. -/
@[simp]
theorem signBitToReal_mul_self (b : Bool) : signBitToReal b * signBitToReal b = 1 := by
  cases b <;> norm_num [signBitToReal]

/-- The absolute value of any decoded sign bit is `1`. -/
@[simp]
theorem abs_signBitToReal (b : Bool) : |signBitToReal b| = 1 := by
  cases b <;> norm_num [signBitToReal]

/-- Every decoded sign bit equals `-1` or `1`. -/
theorem signBitToReal_eq_neg_one_or_one (b : Bool) :
    signBitToReal b = -1 ∨ signBitToReal b = 1 := by
  cases b <;> simp [signBitToReal]

/-- Every decoded sign bit lies in `[-1, 1]`. -/
theorem signBitToReal_mem_Icc (b : Bool) : signBitToReal b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [signBitToReal]

/-- Multiplying by a sign bit is a pure sign flip without arithmetic multiplication
(Section 3.4). -/
theorem signBitToReal_mul_eq_ite (b : Bool) (x : ℝ) :
    signBitToReal b * x = if b then -x else x := by
  cases b <;> simp [signBitToReal]

/-- Decoding a sign bit is injective. -/
theorem signBitToReal_injective : Function.Injective signBitToReal := by
  intro a b h
  cases a <;> cases b
  · rfl
  · norm_num [signBitToReal] at h
  · norm_num [signBitToReal] at h
  · rfl

/-- The sum of `signBitToReal` over `Bool` is `0`. -/
theorem sum_bool_signBitToReal : ∑ b : Bool, signBitToReal b = 0 := by
  simp [signBitToReal]

/-- The sum of squares of `signBitToReal` over `Bool` is `2`. -/
theorem sum_bool_signBitToReal_sq : ∑ b : Bool, (signBitToReal b) ^ 2 = 2 := by
  simp [signBitToReal]

/-- Decode a `SignBitset n` to a `{-1, 1}`-valued real vector in `ℝ^n`. -/
def signVecToReal {n : ℕ} (s : SignBitset n) : Fin n → ℝ :=
  fun i ↦ signBitToReal (s i)

/-- Entrywise evaluation of `signVecToReal`. -/
@[simp]
theorem signVecToReal_apply {n : ℕ} (s : SignBitset n) (i : Fin n) :
    signVecToReal s i = signBitToReal (s i) := by rfl

/-- Bitwise negation of a sign bitset negates the corresponding real vector. -/
@[simp]
theorem signVecToReal_not {n : ℕ} (s : SignBitset n) :
    signVecToReal (fun i ↦ !(s i)) = -signVecToReal s := by
  ext i
  simp [signVecToReal]

/-- Decoding a `SignBitset n` to `ℝ^n` is injective. -/
theorem signVecToReal_injective {n : ℕ} : Function.Injective (@signVecToReal n) := by
  intro s t h
  ext i
  exact signBitToReal_injective (congrFun h i)

/-- Self dot product of a sign vector equals its dimension `n`. -/
@[simp]
theorem dotProduct_signVecToReal_self {n : ℕ} (s : SignBitset n) :
    signVecToReal s ⬝ᵥ signVecToReal s = (n : ℝ) := by
  simp [dotProduct, signVecToReal]

/-- Cardinality of `SignBitset n` is `2 ^ n`. -/
theorem card_signBitset (n : ℕ) : Fintype.card (SignBitset n) = 2 ^ n := by
  simp [SignBitset]

/-- Every decoded `SignBitset` has all entries in `[-1, 1]`. -/
theorem signVecToReal_mem_Icc {n : ℕ} (s : SignBitset n) (i : Fin n) :
    signVecToReal s i ∈ Set.Icc (-1 : ℝ) 1 :=
  signBitToReal_mem_Icc (s i)

/-- Predicate characterizing `{-1, 1}`-valued vectors `σ(n) ⊆ ℝ^n` (Section 3). -/
def IsSignVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, v i = -1 ∨ v i = 1

/-- Every decoded `SignBitset` satisfies `IsSignVec`. -/
theorem isSignVec_signVecToReal {n : ℕ} (s : SignBitset n) : IsSignVec (signVecToReal s) :=
  fun i ↦ signBitToReal_eq_neg_one_or_one (s i)

/-- A vector satisfies `IsSignVec` if and only if it is decoded from a `SignBitset`. -/
theorem isSignVec_iff_exists_signBitset {n : ℕ} {v : Fin n → ℝ} :
    IsSignVec v ↔ ∃ s : SignBitset n, signVecToReal s = v := by
  constructor
  · intro hv
    classical
    refine ⟨fun i ↦ decide (v i = -1), ?_⟩
    ext i
    rcases hv i with hi | hi <;> norm_num [signVecToReal, signBitToReal, hi]
  · rintro ⟨s, rfl⟩
    exact isSignVec_signVecToReal s

/-- Negation preserves `IsSignVec`. -/
theorem isSignVec_neg {n : ℕ} {v : Fin n → ℝ} (hv : IsSignVec v) : IsSignVec (-v) := by
  intro i
  rcases hv i with hi | hi
  · right; simp [hi]
  · left; simp [hi]

/-- Every entry of a sign vector lies in `[-1, 1]`. -/
theorem isSignVec_mem_Icc {n : ℕ} {v : Fin n → ℝ} (hv : IsSignVec v) (i : Fin n) :
    v i ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hv i with hi | hi <;> simp [hi]

/-- The difference of two `{-1, 1}`-valued vectors has entries in `{-2, 0, 2}`
(Section 3.1, sparse update step). -/
theorem isSignVec_sub_mem {n : ℕ} {u v : Fin n → ℝ} (hu : IsSignVec u) (hv : IsSignVec v)
    (i : Fin n) : u i - v i = -2 ∨ u i - v i = 0 ∨ u i - v i = 2 := by
  rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> norm_num [h1, h2]

/-- Entrywise `{-1, 1}`-valued sign function `sgn : ℝ → Bool` mapping `x < 0` to `true` (`-1`)
and `0 ≤ x` to `false` (`+1`). -/
noncomputable def signBitOfReal (x : ℝ) : Bool := by
  classical exact if x < 0 then true else false

/-- `signBitOfReal x = true` whenever `x < 0`. -/
theorem signBitOfReal_of_neg {x : ℝ} (hx : x < 0) : signBitOfReal x = true := by
  classical
  simp [signBitOfReal, hx]

/-- `signBitOfReal x = false` whenever `0 ≤ x`. -/
theorem signBitOfReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signBitOfReal x = false := by
  classical
  simp [signBitOfReal, not_lt.mpr hx]

/-- `signBitToReal (signBitOfReal x) * x = |x|`. -/
@[simp]
theorem signBitToReal_signBitOfReal_mul (x : ℝ) :
    signBitToReal (signBitOfReal x) * x = |x| := by
  classical
  unfold signBitOfReal
  split_ifs with h
  · simp [signBitToReal, abs_of_neg h]
  · simp [signBitToReal, abs_of_nonneg (not_lt.mp h)]

/-- `x * signBitToReal (signBitOfReal x) = |x|`. -/
@[simp]
theorem mul_signBitToReal_signBitOfReal (x : ℝ) :
    x * signBitToReal (signBitOfReal x) = |x| := by
  rw [mul_comm, signBitToReal_signBitOfReal_mul]

/-- For any sign bit `b` and real `x`, `signBitToReal b * x ≤ |x|`. -/
theorem signBitToReal_mul_le_abs (b : Bool) (x : ℝ) : signBitToReal b * x ≤ |x| := by
  cases b
  · simpa [signBitToReal] using le_abs_self x
  · simpa [signBitToReal] using neg_le_abs x

/-- Vectorwise `{-1, 1}`-valued sign function `sgn : ℝ^n → SignBitset n`. -/
noncomputable def signBitsetOfVec {n : ℕ} (v : Fin n → ℝ) : SignBitset n :=
  fun i ↦ signBitOfReal (v i)

/-- Entrywise evaluation of `signBitsetOfVec`. -/
@[simp]
theorem signBitsetOfVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    signBitsetOfVec v i = signBitOfReal (v i) := by rfl

/-! ### `ℓ¹` Norm, Frobenius Inner Product, and `ℓ∞ → ℓ¹` Operator -/

/-- The `ℓ¹` norm `‖v‖₁ = ∑ i, |v i|` on `ℝ^n`. -/
def l1Norm {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, |v i|

/-- Explicit sum formula for `l1Norm`. -/
theorem l1Norm_eq_sum {n : ℕ} (v : Fin n → ℝ) : l1Norm v = ∑ i : Fin n, |v i| := by rfl

/-- `l1Norm` agrees with the canonical Mathlib `PiLp 1` norm. -/
theorem l1Norm_eq_piLp_one {n : ℕ} (v : Fin n → ℝ) :
    l1Norm v = ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_of_L1]
  rfl

/-- `l1Norm` is always nonnegative. -/
theorem l1Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm 0 = 0`. -/
@[simp]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by
  simp [l1Norm]

/-- `l1Norm (-v) = l1Norm v`. -/
@[simp]
theorem l1Norm_neg {n : ℕ} (v : Fin n → ℝ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

/-- `l1Norm (c • v) = |c| * l1Norm v`. -/
theorem l1Norm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    l1Norm (c • v) = |c| * l1Norm v := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

/-- `⟨sgn(v), v⟩ = ‖v‖₁`. -/
@[simp]
theorem dotProduct_signBitsetOfVec {n : ℕ} (v : Fin n → ℝ) :
    signVecToReal (signBitsetOfVec v) ⬝ᵥ v = l1Norm v := by
  simp [dotProduct, signVecToReal, signBitsetOfVec, l1Norm]

/-- `⟨v, sgn(v)⟩ = ‖v‖₁`. -/
@[simp]
theorem dotProduct_signBitsetOfVec_right {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ signVecToReal (signBitsetOfVec v) = l1Norm v := by
  rw [dotProduct_comm, dotProduct_signBitsetOfVec]

/-- For any sign bitset `s`, `⟨s, v⟩ ≤ ‖v‖₁`. -/
theorem dotProduct_signVecToReal_le_l1Norm {n : ℕ} (s : SignBitset n) (v : Fin n → ℝ) :
    signVecToReal s ⬝ᵥ v ≤ l1Norm v :=
  Finset.sum_le_sum fun i _ ↦ signBitToReal_mul_le_abs (s i) (v i)

/-- For any `x ∈ [-1, 1]^n`, `⟨x, v⟩ ≤ ‖v‖₁`. -/
theorem dotProduct_le_l1Norm_of_mem_Icc {n : ℕ} {x v : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) : x ⬝ᵥ v ≤ l1Norm v := by
  apply Finset.sum_le_sum
  intro i _
  have habs : |x i| ≤ 1 := abs_le.mpr (hx i)
  calc
    x i * v i ≤ |x i * v i| := le_abs_self _
    _ = |x i| * |v i| := abs_mul _ _
    _ ≤ 1 * |v i| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ = |v i| := one_mul _

/-- The Frobenius inner product `⟨A, B⟩_F = ∑ i, ∑ j, A i j * B i j` on `ℝ^{m × n}`. -/
def frobeniusInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

/-- Explicit double-sum formula for `frobeniusInner`. -/
theorem frobeniusInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

/-- Linear equivalence identifying `Matrix (Fin m) (Fin n) ℝ` with
`EuclideanSpace ℝ (Fin m × Fin n)`. -/
def toMatrixEuclidean {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Entrywise evaluation of `toMatrixEuclidean`. -/
@[simp]
theorem toMatrixEuclidean_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m × Fin n) : (toMatrixEuclidean A).ofLp p = A p.1 p.2 := by rfl

/-- Entrywise evaluation of `toMatrixEuclidean.symm`. -/
@[simp]
theorem toMatrixEuclidean_symm_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin n))
    (i : Fin m) (j : Fin n) : toMatrixEuclidean.symm x i j = x.ofLp (i, j) := by rfl

/-- `frobeniusInner` agrees with the `EuclideanSpace` inner product via `toMatrixEuclidean`. -/
theorem frobeniusInner_eq_inner_euclidean {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ⟪toMatrixEuclidean A, toMatrixEuclidean B⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toMatrixEuclidean_apply, mul_comm]

/-- `frobeniusInner A B = tr(Aᵀ B)`. -/
theorem frobeniusInner_eq_trace {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = Matrix.trace (Aᵀ * B) := by
  rw [Matrix.trace, frobeniusInner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply]

/-- `frobeniusInner` is symmetric. -/
theorem frobeniusInner_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner, mul_comm]

/-- Left additivity of `frobeniusInner`. -/
theorem frobeniusInner_add_left {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (A + B) C = frobeniusInner A C + frobeniusInner B C := by
  simp [frobeniusInner, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `frobeniusInner`. -/
theorem frobeniusInner_add_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A (B + C) = frobeniusInner A B + frobeniusInner A C := by
  simp [frobeniusInner, mul_add, Finset.sum_add_distrib]

/-- Left subtraction in `frobeniusInner`. -/
theorem frobeniusInner_sub_left {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (A - B) C = frobeniusInner A C - frobeniusInner B C := by
  simp [frobeniusInner, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction in `frobeniusInner`. -/
theorem frobeniusInner_sub_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A (B - C) = frobeniusInner A B - frobeniusInner A C := by
  simp [frobeniusInner, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar multiplication in `frobeniusInner`. -/
theorem frobeniusInner_smul_left {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp [frobeniusInner, mul_assoc, Finset.mul_sum]

/-- Right scalar multiplication in `frobeniusInner`. -/
theorem frobeniusInner_smul_right {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

/-- Left finite sum in `frobeniusInner`. -/
theorem frobeniusInner_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (∑ k ∈ s, f k) B = ∑ k ∈ s, frobeniusInner (f k) B := by
  classical
  induction s using Finset.induction with
  | empty => simp [frobeniusInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobeniusInner_add_left, ih, Finset.sum_insert ha]

/-- Right finite sum in `frobeniusInner`. -/
theorem frobeniusInner_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A (∑ k ∈ s, f k) = ∑ k ∈ s, frobeniusInner A (f k) := by
  rw [frobeniusInner_comm, frobeniusInner_sum_left]
  refine Finset.sum_congr rfl fun _ _ ↦ frobeniusInner_comm _ _

/-- The Frobenius norm of `A` equals the `EuclideanSpace` norm of `toMatrixEuclidean A`. -/
theorem frobeniusNorm_eq_euclideanNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = ‖toMatrixEuclidean A‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow,
    Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, toMatrixEuclidean_apply]

/-- The squared Frobenius norm of `A` equals `frobeniusInner A A`. -/
theorem frobeniusNorm_sq_eq_frobeniusInner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = frobeniusInner A A := by
  rw [frobeniusNorm_eq_euclideanNorm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    frobeniusInner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [toMatrixEuclidean_apply, sq]

/-- `⟨u vᵀ, A⟩_F = ⟨u, A v⟩`. -/
theorem frobeniusInner_vecMulVec_left {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (Matrix.vecMulVec u v) A = u ⬝ᵥ (A *ᵥ v) := by
  simp only [frobeniusInner, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `⟨A, u vᵀ⟩_F = ⟨u, A v⟩`. -/
theorem frobeniusInner_vecMulVec_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobeniusInner A (Matrix.vecMulVec u v) = u ⬝ᵥ (A *ᵥ v) := by
  rw [frobeniusInner_comm, frobeniusInner_vecMulVec_left]

/-- `⟨u₁ v₁ᵀ, u₂ v₂ᵀ⟩_F = ⟨u₁, u₂⟩ ⟨v₁, v₂⟩`. -/
theorem frobeniusInner_vecMulVec_vecMulVec {m n : ℕ}
    (u₁ u₂ : Fin m → ℝ) (v₁ v₂ : Fin n → ℝ) :
    frobeniusInner (Matrix.vecMulVec u₁ v₁) (Matrix.vecMulVec u₂ v₂) =
      (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [frobeniusInner, Matrix.vecMulVec_apply, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every rank-1 sign matrix `s tᵀ` has squared Frobenius norm `m * n`. -/
@[simp]
theorem frobeniusNorm_sq_vecMulVec_sign {m n : ℕ} (s : SignBitset m) (t : SignBitset n) :
    ‖Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ ^ 2 = (m : ℝ) * (n : ℝ) := by
  rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_vecMulVec_vecMulVec,
    dotProduct_signVecToReal_self, dotProduct_signVecToReal_self]

/-- The continuous linear map `A : (ℝ^n, ‖·‖_∞) → (ℝ^m, ‖·‖₁)` representing left
multiplication by `A`, whose operator norm is `‖A‖_{∞ → 1}` (Section 2.2). -/
noncomputable def matrixInftyToOneOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    WithLp ⊤ (Fin n → ℝ) →L[ℝ] WithLp 1 (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 1 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext i
        change (A *ᵥ (x.ofLp + y.ofLp)) i = (A *ᵥ x.ofLp) i + (A *ᵥ y.ofLp) i
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext i
        change (A *ᵥ (c • x.ofLp)) i = c * (A *ᵥ x.ofLp) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

/-- Evaluation of `matrixInftyToOneOp`. -/
@[simp]
theorem matrixInftyToOneOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : WithLp ⊤ (Fin n → ℝ)) :
    (matrixInftyToOneOp A x).ofLp = A *ᵥ x.ofLp := by rfl

/-- The `ℓ¹` norm of `matrixInftyToOneOp A x` equals `l1Norm (A *ᵥ x.ofLp)`. -/
theorem matrixInftyToOneOp_norm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : WithLp ⊤ (Fin n → ℝ)) :
    ‖matrixInftyToOneOp A x‖ = l1Norm (A *ᵥ x.ofLp) := by
  rw [l1Norm_eq_piLp_one]
  congr 1

/-! ### Unsigned Cut Norm, Frieze–Kannan Decompositions, and Signed Cut Decompositions -/

/-- The `{0, 1}`-valued indicator matrix `1_{S × T}` of a combinatorial rectangle `S × T`
(Section 2.1). -/
def rectIndicator {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ by classical exact if i ∈ S ∧ j ∈ T then 1 else 0

/-- Entrywise evaluation of `rectIndicator`. -/
theorem rectIndicator_apply {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n))
    (i : Fin m) (j : Fin n) :
    rectIndicator S T i j = by classical exact if i ∈ S ∧ j ∈ T then 1 else 0 := by rfl

/-- `⟨1_{S × T}, A⟩_F = ∑ i ∈ S, ∑ j ∈ T, A i j` (Section 2.1). -/
theorem frobeniusInner_rectIndicator {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (rectIndicator S T) A = ∑ i ∈ S, ∑ j ∈ T, A i j := by
  classical
  simp only [frobeniusInner, rectIndicator_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [hi, hj]
    · intro j _ hj
      simp [hi, hj]
  · intro i _ hi
    simp [hi]

/-- Inner product of two rectangle indicators equals `|S₁ ∩ S₂| · |T₁ ∩ T₂|` (Section 2.1). -/
theorem frobeniusInner_rectIndicator_rectIndicator {m n : ℕ}
    (S₁ S₂ : Finset (Fin m)) (T₁ T₂ : Finset (Fin n)) :
    frobeniusInner (rectIndicator S₁ T₁) (rectIndicator S₂ T₂) =
      ((S₁ ∩ S₂).card : ℝ) * ((T₁ ∩ T₂).card : ℝ) := by
  classical
  rw [frobeniusInner_rectIndicator]
  have hrow : ∀ i ∈ S₁,
      ∑ j ∈ T₁, rectIndicator S₂ T₂ i j = if i ∈ S₂ then ((T₁ ∩ T₂).card : ℝ) else 0 := by
    intro i _
    by_cases hi2 : i ∈ S₂
    · simp only [hi2, ↓reduceIte, rectIndicator_apply, true_and]
      rw [← Finset.sum_filter]
      have hfilt : T₁.filter (fun j ↦ j ∈ T₂) = T₁ ∩ T₂ := by
        ext j; simp
      simp [hfilt]
    · simp [rectIndicator_apply, hi2]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
  have hfiltS : S₁.filter (fun i ↦ i ∈ S₂) = S₁ ∩ S₂ := by
    ext i; simp
  simp [hfiltS]

/-- Squared Frobenius norm of `1_{S × T}` equals `|S| · |T|`. -/
@[simp]
theorem frobeniusNorm_sq_rectIndicator {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ‖rectIndicator S T‖ ^ 2 = (S.card : ℝ) * (T.card : ℝ) := by
  rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_rectIndicator_rectIndicator,
    Finset.inter_self, Finset.inter_self]

/-- The unsigned cut norm `‖A‖_□ = max_{S, T} |∑_{i ∈ S, j ∈ T} A_{i j}|` (Section 2.1),
reusing `Matrix.cutNorm` from `PaperLib.Probability.MatrixSampling.CutNorm`. -/
public abbrev unsignedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.cutNorm A

/-- Every rectangle submatrix sum is bounded in absolute value by `unsignedCutNorm A`. -/
theorem abs_sum_le_unsignedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ unsignedCutNorm A :=
  Matrix.abs_sum_submatrix_le_cutNorm A S T

/-- There exists a rectangle `(S, T)` attaining `unsignedCutNorm A`. -/
theorem exists_eq_unsignedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
      |∑ i ∈ S, ∑ j ∈ T, A i j| = unsignedCutNorm A := by
  rw [unsignedCutNorm, Matrix.cutNorm_def]
  obtain ⟨⟨S, T⟩, _, hST⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Finset (Fin m) × Finset (Fin n) ↦ |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|)
  exact ⟨S, T, hST.symm⟩

/-- `unsignedCutNorm A` is nonnegative. -/
theorem unsignedCutNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ unsignedCutNorm A :=
  Matrix.cutNorm_nonneg A

/-- Convert a sign bit (`true` for `-1`, `false` for `1`) to `ℤˣ`. -/
def signBitToUnit (b : Bool) : ℤˣ := if b then -1 else 1

/-- Real coercion of `signBitToUnit` equals `signBitToReal`. -/
@[simp]
theorem signBitToUnit_coe (b : Bool) : (signBitToUnit b : ℝ) = signBitToReal b := by
  cases b <;> simp [signBitToUnit, signBitToReal]

/-- Equivalence between `SignBitset n` (`Fin n → Bool`) and `Fin n → ℤˣ`. -/
def signBitsetEquivUnits (n : ℕ) : SignBitset n ≃ (Fin n → ℤˣ) where
  toFun s i := signBitToUnit (s i)
  invFun u i := decide (u i = -1)
  left_inv s := by
    ext i
    cases h : s i <;> simp [h, signBitToUnit]
  right_inv u := by
    ext i
    rcases Int.units_eq_one_or (u i) with h | h <;> simp [h, signBitToUnit]

/-- Entrywise real coercion of `signBitsetEquivUnits` equals `signVecToReal`. -/
@[simp]
theorem signBitsetEquivUnits_apply_coe {n : ℕ} (s : SignBitset n) (i : Fin n) :
    ((signBitsetEquivUnits n s i : ℤ) : ℝ) = signVecToReal s i := by
  simp [signBitsetEquivUnits, signBitToUnit_coe, signVecToReal_apply]

/-- The signed cut norm `‖A‖_■ = max_{s ∈ σ(m), t ∈ σ(n)} ⟨s, A t⟩` (Section 2.2),
reusing `Matrix.linfToL1Norm` from `PaperLib.Probability.MatrixSampling.CutNorm`. -/
public abbrev signedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.linfToL1Norm A

/-- Characterization of `signedCutNorm A` as a supremum over `SignBitset m × SignBitset n`. -/
theorem signedCutNorm_eq_sup' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun p : SignBitset m × SignBitset n ↦
        signVecToReal p.1 ⬝ᵥ (A *ᵥ signVecToReal p.2) := by
  rw [signedCutNorm, Matrix.linfToL1Norm_def]
  let e : SignBitset m × SignBitset n ≃ (Fin m → ℤˣ) × (Fin n → ℤˣ) :=
    Equiv.prodCongr (signBitsetEquivUnits m) (signBitsetEquivUnits n)
  have hval : ∀ p : SignBitset m × SignBitset n,
      ∑ i : Fin m, ∑ j : Fin n, ((e p).1 i : ℝ) * A i j * ((e p).2 j : ℝ) =
        signVecToReal p.1 ⬝ᵥ (A *ᵥ signVecToReal p.2) := by
    intro p
    simp only [e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      signBitsetEquivUnits_apply_coe, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_
    have hq := Finset.le_sup' (f := fun p : SignBitset m × SignBitset n ↦
      signVecToReal p.1 ⬝ᵥ (A *ᵥ signVecToReal p.2)) (Finset.mem_univ (e.symm q))
    have hrew := hval (e.symm q)
    rw [e.apply_symm_apply] at hrew
    linarith
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    have hp := Finset.le_sup' (f := fun q : (Fin m → ℤˣ) × (Fin n → ℤˣ) ↦
      ∑ i : Fin m, ∑ j : Fin n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ)) (Finset.mem_univ (e p))
    linarith [hval p]

/-- For all sign bitsets `s, t`, `⟨s, A t⟩ ≤ ‖A‖_■`. -/
theorem dotProduct_mulVec_le_signedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : SignBitset m) (t : SignBitset n) :
    signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) ≤ signedCutNorm A := by
  rw [signedCutNorm_eq_sup']
  exact Finset.le_sup' (f := fun p : SignBitset m × SignBitset n ↦
    signVecToReal p.1 ⬝ᵥ (A *ᵥ signVecToReal p.2)) (Finset.mem_univ (s, t))

/-- There exist sign bitsets `(s, t)` attaining `signedCutNorm A`. -/
theorem exists_eq_signedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (s : SignBitset m) (t : SignBitset n),
      signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) = signedCutNorm A := by
  rw [signedCutNorm_eq_sup']
  obtain ⟨⟨s, t⟩, _, hst⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : SignBitset m × SignBitset n ↦ signVecToReal p.1 ⬝ᵥ (A *ᵥ signVecToReal p.2))
  exact ⟨s, t, hst.symm⟩

/-- For all sign bitsets `s, t`, `|⟨s, A t⟩| ≤ ‖A‖_■`. -/
theorem abs_dotProduct_mulVec_le_signedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : SignBitset m) (t : SignBitset n) :
    |signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)| ≤ signedCutNorm A := by
  rw [abs_le]
  constructor
  · have h := dotProduct_mulVec_le_signedCutNorm A (fun i ↦ !(s i)) t
    rw [signVecToReal_not, neg_dotProduct] at h
    linarith
  · exact dotProduct_mulVec_le_signedCutNorm A s t

/-- `signedCutNorm A ≤ C` if `⟨s, A t⟩ ≤ C` for all sign bitsets `s, t`. -/
theorem signedCutNorm_le_of_forall {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ}
    (h : ∀ (s : SignBitset m) (t : SignBitset n),
      signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) ≤ C) :
    signedCutNorm A ≤ C := by
  rw [signedCutNorm_eq_sup']
  exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ h p.1 p.2

/-- `signedCutNorm A` is always nonnegative. -/
theorem signedCutNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ signedCutNorm A :=
  Matrix.linfToL1Norm_nonneg A

/-- A width-`w` Frieze–Kannan decomposition `∑ j, d_j · 1_{S_j × T_j}` (Section 2.1). -/
@[ext]
structure FriezeKannanDecomp (m n w : ℕ) where
  /-- Real coefficients `d₁, ..., d_w`. -/
  coeffs : Fin w → ℝ
  /-- Row index subsets `S₁, ..., S_w ⊆ {1, ..., m}`. -/
  rows : Fin w → Finset (Fin m)
  /-- Column index subsets `T₁, ..., T_w ⊆ {1, ..., n}`. -/
  cols : Fin w → Finset (Fin n)

/-- The approximating matrix `∑ j, d_j · 1_{S_j × T_j}` of a Frieze–Kannan decomposition. -/
def FriezeKannanDecomp.approxMatrix {m n w : ℕ} (D : FriezeKannanDecomp m n w) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ j : Fin w, D.coeffs j • rectIndicator (D.rows j) (D.cols j)

/-- The remainder matrix `R_w = A - ∑ j, d_j · 1_{S_j × T_j}` of a Frieze–Kannan
decomposition. -/
def FriezeKannanDecomp.residual {m n w : ℕ} (D : FriezeKannanDecomp m n w)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A - D.approxMatrix

/-- A width-`w` signed cut decomposition `S_w C_w T_wᵀ = ∑ j, c_j · s_j t_jᵀ` (Section 2.2). -/
@[ext]
structure SignedCutDecomp (m n w : ℕ) where
  /-- Real scalar coefficients `c₁, ..., c_w`. -/
  coeffs : Fin w → ℝ
  /-- Left sign vectors `s₁, ..., s_w ∈ σ(m)` encoded as bitsets. -/
  leftSigns : Fin w → SignBitset m
  /-- Right sign vectors `t₁, ..., t_w ∈ σ(n)` encoded as bitsets. -/
  rightSigns : Fin w → SignBitset n

/-- The `m × w` matrix `S_w` whose `j`-th column is `s_j`. -/
def SignedCutDecomp.leftMatrix {m n w : ℕ} (D : SignedCutDecomp m n w) :
    Matrix (Fin m) (Fin w) ℝ :=
  Matrix.of fun i j ↦ signVecToReal (D.leftSigns j) i

/-- The `n × w` matrix `T_w` whose `j`-th column is `t_j`. -/
def SignedCutDecomp.rightMatrix {m n w : ℕ} (D : SignedCutDecomp m n w) :
    Matrix (Fin n) (Fin w) ℝ :=
  Matrix.of fun i j ↦ signVecToReal (D.rightSigns j) i

/-- The `w × w` diagonal matrix `C_w = diag(c_w)`. -/
def SignedCutDecomp.diagMatrix {m n w : ℕ} (D : SignedCutDecomp m n w) :
    Matrix (Fin w) (Fin w) ℝ :=
  Matrix.diagonal D.coeffs

/-- The approximating matrix `∑ j, c_j · s_j t_jᵀ` of a signed cut decomposition. -/
def SignedCutDecomp.approxMatrix {m n w : ℕ} (D : SignedCutDecomp m n w) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ j : Fin w, D.coeffs j •
    Matrix.vecMulVec (signVecToReal (D.leftSigns j)) (signVecToReal (D.rightSigns j))

/-- Explicit sum formula for `SignedCutDecomp.approxMatrix`. -/
theorem SignedCutDecomp.approxMatrix_eq_sum {m n w : ℕ} (D : SignedCutDecomp m n w) :
    D.approxMatrix = ∑ j : Fin w, D.coeffs j •
      Matrix.vecMulVec (signVecToReal (D.leftSigns j)) (signVecToReal (D.rightSigns j)) := by rfl

/-- The remainder matrix `R_w = A - ∑ j, c_j · s_j t_jᵀ`. -/
def SignedCutDecomp.residual {m n w : ℕ} (D : SignedCutDecomp m n w)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A - D.approxMatrix

/-- Explicit subtraction formula for `SignedCutDecomp.residual`. -/
theorem SignedCutDecomp.residual_eq_sub {m n w : ℕ} (D : SignedCutDecomp m n w)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    D.residual A = A - D.approxMatrix := by rfl

/-- Equivalence of matrix factorization form `S_w C_w T_wᵀ` and rank-1 sum form
`∑ j, c_j · s_j t_jᵀ` (Abstract and Section 2.2). -/
theorem SignedCutDecomp.matrixForm_eq_approxMatrix {m n w : ℕ} (D : SignedCutDecomp m n w) :
    D.leftMatrix * D.diagMatrix * D.rightMatrixᵀ = D.approxMatrix := by
  rw [D.approxMatrix_eq_sum]
  ext i k
  simp only [SignedCutDecomp.leftMatrix, SignedCutDecomp.diagMatrix,
    SignedCutDecomp.rightMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every entry of `S_w` is `-1` or `1`. -/
theorem SignedCutDecomp.leftMatrix_entries {m n w : ℕ} (D : SignedCutDecomp m n w)
    (i : Fin m) (j : Fin w) : D.leftMatrix i j = -1 ∨ D.leftMatrix i j = 1 :=
  signBitToReal_eq_neg_one_or_one (D.leftSigns j i)

/-- Every entry of `T_w` is `-1` or `1`. -/
theorem SignedCutDecomp.rightMatrix_entries {m n w : ℕ} (D : SignedCutDecomp m n w)
    (i : Fin n) (j : Fin w) : D.rightMatrix i j = -1 ∨ D.rightMatrix i j = 1 :=
  signBitToReal_eq_neg_one_or_one (D.rightSigns j i)

/-- Decomposition identity `A - R_w = S_w C_w T_wᵀ`. -/
theorem SignedCutDecomp.sub_residual_eq_matrixForm {m n w : ℕ} (D : SignedCutDecomp m n w)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A - D.residual A = D.leftMatrix * D.diagMatrix * D.rightMatrixᵀ := by
  rw [SignedCutDecomp.residual, sub_sub_cancel, D.matrixForm_eq_approxMatrix]

/-! ### Higher-Order Tensor Carriers (Section 5) -/

/-- Multi-index type `∏ i, Fin (n i)` for an order-`k` tensor of shape `n : Fin k → ℕ`. -/
public abbrev TensorIndex {k : ℕ} (n : Fin k → ℕ) :=
  (i : Fin k) → Fin (n i)

/-- An order-`k` real tensor of shape `n : Fin k → ℕ`, modeled as the canonical Mathlib
Hilbert space `EuclideanSpace ℝ (TensorIndex n)` with the `L²` inner product and norm. -/
public abbrev Tensor {k : ℕ} (n : Fin k → ℕ) :=
  EuclideanSpace ℝ (TensorIndex n)

/-- A tuple of factor sign bitsets `(s₁, ..., s_k) ∈ ∏ i, σ(n_i)` indexing a rank-1 sign
tensor in `σ(n)` (Section 5.1). -/
public abbrev SignTensorFactors {k : ℕ} (n : Fin k → ℕ) :=
  (i : Fin k) → SignBitset (n i)

/-- The rank-1 sign tensor `⨂_{i=1}^k s_i ∈ ℝ^{⊗ n}` (Section 5.1). -/
def rankOneSignTensor {k : ℕ} {n : Fin k → ℕ} (s : SignTensorFactors n) : Tensor n :=
  WithLp.toLp 2 fun α : TensorIndex n ↦ ∏ i : Fin k, signBitToReal (s i (α i))

/-- Entrywise evaluation of `rankOneSignTensor`. -/
@[simp]
theorem rankOneSignTensor_apply {k : ℕ} {n : Fin k → ℕ} (s : SignTensorFactors n)
    (α : TensorIndex n) :
    (rankOneSignTensor s).ofLp α = ∏ i : Fin k, signBitToReal (s i (α i)) := by rfl

/-- Cardinality of the sign-tensor factor index set `∏ i, σ(n_i)` is `2 ^ (∑ i, n_i)`
(Section 5.1). -/
theorem card_signTensorFactors {k : ℕ} (n : Fin k → ℕ) :
    Fintype.card (SignTensorFactors n) = 2 ^ (∑ i : Fin k, n i) := by
  simp [SignTensorFactors, SignBitset, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

/-- Inner product of two rank-1 sign tensors factors across modes:
`⟨⨂_i s_i, ⨂_i t_i⟩ = ∏_i ⟨s_i, t_i⟩`. -/
theorem rankOneSignTensor_inner {k : ℕ} {n : Fin k → ℕ} (s t : SignTensorFactors n) :
    ⟪rankOneSignTensor s, rankOneSignTensor t⟫ =
      ∏ i : Fin k, (signVecToReal (s i) ⬝ᵥ signVecToReal (t i)) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ α : TensorIndex n,
      ⟪(rankOneSignTensor s).ofLp α, (rankOneSignTensor t).ofLp α⟫ =
        ∏ i : Fin k, (signBitToReal (s i (α i)) * signBitToReal (t i (α i))) := by
    intro α
    simp [rankOneSignTensor_apply, Finset.prod_mul_distrib, mul_comm]
  simp_rw [hterm]
  simp only [dotProduct, signVecToReal_apply]
  rw [Fintype.prod_sum]

/-- Every rank-1 sign tensor has squared `L²` norm `∏ i, n_i`. -/
@[simp]
theorem rankOneSignTensor_norm_sq {k : ℕ} {n : Fin k → ℕ} (s : SignTensorFactors n) :
    ‖rankOneSignTensor s‖ ^ 2 = ∏ i : Fin k, (n i : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, rankOneSignTensor_inner]
  simp [dotProduct_signVecToReal_self]

/-- The tensor signed cut norm `‖a‖_■ = max_{s ∈ σ(n)} ⟨s, a⟩` (Section 5.1). -/
noncomputable def tensorSignedCutNorm {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : SignTensorFactors n ↦
    ⟪rankOneSignTensor s, a⟫

/-- For every `s ∈ σ(n)`, `⟨s, a⟩ ≤ ‖a‖_■`. -/
theorem inner_rankOneSignTensor_le_tensorSignedCutNorm {k : ℕ} {n : Fin k → ℕ}
    (a : Tensor n) (s : SignTensorFactors n) :
    ⟪rankOneSignTensor s, a⟫ ≤ tensorSignedCutNorm a :=
  Finset.le_sup' (f := fun t : SignTensorFactors n ↦ ⟪rankOneSignTensor t, a⟫)
    (Finset.mem_univ s)

/-- There exists `s ∈ σ(n)` attaining `tensorSignedCutNorm a`. -/
theorem exists_eq_tensorSignedCutNorm {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) :
    ∃ s : SignTensorFactors n, ⟪rankOneSignTensor s, a⟫ = tensorSignedCutNorm a := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun t : SignTensorFactors n ↦ ⟪rankOneSignTensor t, a⟫)
  exact ⟨s, hs.symm⟩

/-- `tensorSignedCutNorm a ≤ C` if `⟨s, a⟩ ≤ C` for all `s ∈ σ(n)`. -/
theorem tensorSignedCutNorm_le_of_forall {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) {C : ℝ}
    (h : ∀ s : SignTensorFactors n, ⟪rankOneSignTensor s, a⟫ ≤ C) :
    tensorSignedCutNorm a ≤ C :=
  Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ h s

/-- Mode-`i` contraction `a ×_i s_{\neq i} ∈ ℝ^{n_i}` of a tensor `a` along all axes other
than `i`, taking a full factor tuple `s` and ignoring its `i`-th component (Section 5.1). -/
def modeContract {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) (i : Fin k)
    (s : SignTensorFactors n) : Fin (n i) → ℝ :=
  fun r ↦ ∑ α : TensorIndex n,
    if α i = r then
      a.ofLp α * ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j))
    else 0

/-- Entrywise evaluation of `modeContract`. -/
theorem modeContract_apply {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) (i : Fin k)
    (s : SignTensorFactors n) (r : Fin (n i)) :
    modeContract a i s r = ∑ α : TensorIndex n,
      if α i = r then
        a.ofLp α * ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j))
      else 0 := by rfl

/-- `modeContract a i s` depends only on the coordinates `j ≠ i` of `s`. -/
theorem modeContract_congr {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) (i : Fin k)
    {s₁ s₂ : SignTensorFactors n} (h : ∀ j, j ≠ i → s₁ j = s₂ j) :
    modeContract a i s₁ = modeContract a i s₂ := by
  ext r
  simp only [modeContract]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [h j (Finset.ne_of_mem_erase hj)]
  · rfl

/-- Fundamental contraction adjunction: `⟨⨂_j s_j, a⟩ = ⟨s_i, a ×_i s_{\neq i}⟩`
(Section 5.1). -/
theorem modeContract_dotProduct {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) (i : Fin k)
    (s : SignTensorFactors n) :
    signVecToReal (s i) ⬝ᵥ modeContract a i s = ⟪rankOneSignTensor s, a⟫ := by
  simp only [dotProduct, modeContract, Finset.mul_sum, PiLp.inner_apply, rankOneSignTensor_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hite :
      (∑ r : Fin (n i), signVecToReal (s i) r *
        if α i = r then a.ofLp α * ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j))
        else 0) =
      signVecToReal (s i) (α i) *
        (a.ofLp α * ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j))) := by
    simp [mul_ite]
  rw [hite, signVecToReal_apply]
  have hprod :
      signBitToReal (s i (α i)) * ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j)) =
        ∏ j : Fin k, signBitToReal (s j (α j)) :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ signBitToReal (s j (α j))) (Finset.mem_univ i)
  calc
    signBitToReal (s i (α i)) *
        (a.ofLp α * ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j)))
      = a.ofLp α * (signBitToReal (s i (α i)) *
          ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j))) := by ring
    _ = a.ofLp α * ∏ j : Fin k, signBitToReal (s j (α j)) := by rw [hprod]

/-- Mode-`i` contraction taking explicitly the `(k - 1)`-tuple of factor sign bitsets
`s ∈ σ((n_j)_{j ≠ i})` along all axes `j ≠ i` (Section 5.1, `AxialCut_i`). -/
def modeContractExcept {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) (i : Fin k)
    (s : (j : { j : Fin k // j ≠ i }) → SignBitset (n j.1)) : Fin (n i) → ℝ :=
  modeContract a i fun j ↦
    if h : j = i then (fun _ ↦ false) else s ⟨j, h⟩

/-- `modeContractExcept` agrees with `modeContract` on any extension of `s` to all modes. -/
theorem modeContractExcept_eq_modeContract {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) (i : Fin k)
    (s : SignTensorFactors n) :
    modeContractExcept a i (fun j ↦ s j.1) = modeContract a i s := by
  apply modeContract_congr
  intro j hj
  simp [hj]

/-- A width-`w` tensor signed cut decomposition `a - r_w = S_w · c_w = ∑ j, c_j · s_j`
(Section 5.2). -/
@[ext]
structure TensorSignedCutDecomp {k : ℕ} (n : Fin k → ℕ) (w : ℕ) where
  /-- Real scalar coefficients `c₁, ..., c_w`. -/
  coeffs : Fin w → ℝ
  /-- Rank-1 sign tensor factors `s₁, ..., s_w ∈ σ(n)`. -/
  factors : Fin w → SignTensorFactors n

/-- The linear operator `S_w : ℝ^w → ℝ^{⊗ n}` sending the `j`-th standard basis vector to
the rank-1 sign tensor `s_j` (Section 5.2). -/
def tensorDesignOp {k : ℕ} {n : Fin k → ℕ} {w : ℕ} (factors : Fin w → SignTensorFactors n) :
    EuclideanSpace ℝ (Fin w) →ₗ[ℝ] Tensor n where
  toFun c := ∑ j : Fin w, c.ofLp j • rankOneSignTensor (factors j)
  map_add' c₁ c₂ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp [Finset.smul_sum, mul_smul]

/-- Evaluation of `tensorDesignOp`. -/
@[simp]
theorem tensorDesignOp_apply {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (factors : Fin w → SignTensorFactors n) (c : EuclideanSpace ℝ (Fin w)) :
    tensorDesignOp factors c = ∑ j : Fin w, c.ofLp j • rankOneSignTensor (factors j) := by rfl

/-- The approximating tensor `∑ j, c_j · s_j` of a tensor signed cut decomposition. -/
def TensorSignedCutDecomp.approxTensor {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (D : TensorSignedCutDecomp n w) : Tensor n :=
  tensorDesignOp D.factors (WithLp.toLp 2 D.coeffs)

/-- Explicit sum formula for `TensorSignedCutDecomp.approxTensor`. -/
theorem TensorSignedCutDecomp.approxTensor_eq_sum {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (D : TensorSignedCutDecomp n w) :
    D.approxTensor = ∑ j : Fin w, D.coeffs j • rankOneSignTensor (D.factors j) := by rfl

/-- The remainder tensor `r_w = a - ∑ j, c_j · s_j`. -/
def TensorSignedCutDecomp.residual {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (D : TensorSignedCutDecomp n w) (a : Tensor n) : Tensor n :=
  a - D.approxTensor

/-- Explicit subtraction formula for `TensorSignedCutDecomp.residual`. -/
theorem TensorSignedCutDecomp.residual_eq_sub {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (D : TensorSignedCutDecomp n w) (a : Tensor n) :
    D.residual a = a - D.approxTensor := by rfl

/-- Decomposition identity `a - r_w = ∑ j, c_j · s_j`. -/
theorem TensorSignedCutDecomp.sub_residual_eq_sum {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (D : TensorSignedCutDecomp n w) (a : Tensor n) :
    a - D.residual a = ∑ j : Fin w, D.coeffs j • rankOneSignTensor (D.factors j) := by
  rw [D.residual_eq_sub, sub_sub_cancel, D.approxTensor_eq_sum]

/-- The shape `(m, n, 3)` of an `m × n × 3` RGB image tensor (Section 5). -/
public abbrev RgbShape (m n : ℕ) : Fin 3 → ℕ := ![m, n, 3]

/-- An RGB-scalars decomposition `∑ j, s_j ⊗ t_j ⊗ c_j` with `s_j ∈ σ(m)`, `t_j ∈ σ(n)`, and
`c_j ∈ ℝ³` (Section 5, variant 2). -/
@[ext]
structure RgbScalarsDecomp (m n w : ℕ) where
  /-- Spatial row sign bitsets `s₁, ..., s_w ∈ σ(m)`. -/
  leftSigns : Fin w → SignBitset m
  /-- Spatial column sign bitsets `t₁, ..., t_w ∈ σ(n)`. -/
  rightSigns : Fin w → SignBitset n
  /-- Color-channel vectors `c₁, ..., c_w ∈ ℝ³`. -/
  channelCoeffs : Fin w → (Fin 3 → ℝ)

/-- The approximating tensor `∑ j, s_j ⊗ t_j ⊗ c_j ∈ ℝ^{m × n × 3}` of an RGB-scalars
decomposition. -/
def RgbScalarsDecomp.approxTensor {m n w : ℕ} (D : RgbScalarsDecomp m n w) :
    Tensor (RgbShape m n) :=
  WithLp.toLp 2 fun α : TensorIndex (RgbShape m n) ↦
    ∑ j : Fin w,
      signBitToReal (D.leftSigns j (α 0)) *
        signBitToReal (D.rightSigns j (α 1)) *
        D.channelCoeffs j (α 2)

/-- Entrywise evaluation of `RgbScalarsDecomp.approxTensor`. -/
theorem RgbScalarsDecomp.approxTensor_apply {m n w : ℕ} (D : RgbScalarsDecomp m n w)
    (α : TensorIndex (RgbShape m n)) :
    D.approxTensor.ofLp α =
      ∑ j : Fin w,
        signBitToReal (D.leftSigns j (α 0)) *
          signBitToReal (D.rightSigns j (α 1)) *
          D.channelCoeffs j (α 2) := by rfl

end Papers.arxiv_2410_01799
