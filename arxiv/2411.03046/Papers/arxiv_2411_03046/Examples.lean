module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Chen, Chuangchuang Kang, Jiafeng Lü,
   "Universal enveloping algebras of weighted differential Poisson algebras", arXiv:2411.03046
   (v1), https://arxiv.org/abs/2411.03046. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import PaperLib.RingTheory.Poisson.Basic.Product
public import Papers.arxiv_2411_03046.Defs

/-!
# Examples and Counterexamples for Weighted and Modified Differential Poisson Algebras

This module formalizes all algebraic examples in Sections 1 and 2.1 of `arXiv:2411.03046v1`,
together with genuine-carrier counterexamples illustrating the structural hypotheses in Section
2.1, proved under standard Lean axioms:

- Standard formal differentiation `Polynomial.derivative` on `Polynomial A` as a classical
  differential algebra (`IsDiffOp`), its monomial-sum formula, and the weight-`0` characterization
  of classical differential Poisson algebras.
- The commutator bracket `commutatorBracket R A` (`x * y - y * x`) on any associative `R`-algebra
  `A`, yielding `IsNonCommLambdaDP` and `IsNonCommModLambdaDP` structures from `IsLambdaDiffOp` and
  `IsModLambdaDiffOp`, its vanishing on commutative algebras, and the `2 × 2` matrix counterexample
  over any characteristic-`0` field showing that the tensor-product bracket fails skew-symmetry and
  alternating vanishing without commutativity of the underlying algebras.
- The special linear Lie algebra `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` with standard `{h, e, f}`
  basis `sl2H`, `sl2E`, `sl2F`, weighted and modified differential Lie operators `sl2Diff1` and
  `sl2Diff2`, scaled bracket multiplication `sl2Prod k`, verification of all nine basis products
  and differential/Leibniz compatibilities, and proofs that `sl2Prod k` is neither associative nor
  commutative for `k ≠ 0` and admits no multiplicative identity for any `k : ℂ`.

## Main declarations

- `isDiffOp_polynomial_derivative`, `polynomial_derivative_sum_C_mul_X_pow`, `isLambdaDP_zero_iff`
- `commutatorBracket`, `IsLambdaDiffOp.isNonCommLambdaDP_commutator`,
  `IsModLambdaDiffOp.isNonCommModLambdaDP_commutator`, `commutatorBracket_eq_zero`,
  `IsLambdaDiffOp.isLambdaDP_commutator`, `IsModLambdaDiffOp.isModLambdaDP_commutator`
- `rawTensorBracket`, `isNonCommLambdaDP_matrix_commutator_zero`,
  `exists_rawTensorBracket_matrix_commutator_self_ne_zero`,
  `exists_rawTensorBracket_matrix_commutator_not_skew`
- `sl2H`, `sl2E`, `sl2F`, `sl2_eq_span_basis`, `sl2Diff1`, `sl2Diff2`, `sl2Prod`,
  `isLambdaDiffLie_sl2Diff1`, `isModLambdaDiffLie_sl2Diff2`, `sl2Diff1_sl2Prod`,
  `sl2Diff2_sl2Prod`, `lie_sl2Prod`, `sl2Prod_not_assoc`, `sl2Prod_not_comm`,
  `sl2Prod_no_left_id`, `sl2Prod_no_right_id`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 1.1 (`main.tex:394-397`): Polynomial differential algebra `(A[x], d)`.
- Section 1.5 (`main.tex:492`): Weight-`0` differential Poisson motivation.
- Section 2.1, Example 2.2 (`main.tex:593-618`): Commutator bracket `{x, y} := x · y - y · x` on
  any `λ`-differential or modified `λ`-differential algebra.
- Section 2.1, Example 2.3 (`main.tex:620-639`): Operators `d₁, d₂` and bilinear product `·` on
  `sl₂(ℂ)`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Polynomial differential algebra and weight-`0` motivation -/

section PolynomialDiffAlgebra

/-- For any commutative ring `A`, formal differentiation `Polynomial.derivative` on `Polynomial A`
is a classical (`λ = 0`) differential operator, proved under standard Lean axioms. -/
theorem isDiffOp_polynomial_derivative (A : Type*) [CommRing A] :
    IsDiffOp (Polynomial.derivative : Polynomial A →ₗ[A] Polynomial A) :=
  (isDiffOp_iff _).mpr fun _ _ ↦ Polynomial.derivative_mul

/-- Explicit monomial-sum formula `d(∑_{k=1}^n a_k X^k) = ∑_{k=1}^n (a_k * k) X^{k-1}` for formal
polynomial differentiation over any commutative ring `A`, proved under standard Lean axioms. -/
theorem polynomial_derivative_sum_C_mul_X_pow {A : Type*} [CommRing A] (n : ℕ) (a : ℕ → A) :
    Polynomial.derivative
        (∑ k ∈ Finset.Icc 1 n, Polynomial.C (a k) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.Icc 1 n, Polynomial.C (a k * (k : A)) * Polynomial.X ^ (k - 1) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Polynomial.derivative_C_mul_X_pow (a k) k

/-- Shifting formal polynomial differentiation by `-lam • id` yields a modified `λ`-differential
operator on `Polynomial A`, proved under standard Lean axioms. -/
theorem isModLambdaDiffOp_polynomial_derivative_sub_smul_id (A : Type*) [CommRing A] (lam : A) :
    IsModLambdaDiffOp lam
      ((Polynomial.derivative : Polynomial A →ₗ[A] Polynomial A) - lam • LinearMap.id) := by
  have hd : IsLambdaDiffOp (0 : A) (Polynomial.derivative : Polynomial A →ₗ[A] Polynomial A) := by
    rw [← isDiffOp_def]
    exact isDiffOp_polynomial_derivative A
  exact hd.sub_smul_id_isModLambdaDiffOp lam

/-- A `0`-differential Poisson structure on a commutative `R`-algebra `A` is equivalently a Poisson
bracket `B` together with a classical differential operator `d` (`IsDiffOp d`) that is also a
derivation of the bracket `B`, proved under standard Lean axioms. -/
theorem isLambdaDP_zero_iff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsLambdaDP (0 : R) B d ↔
      B.IsPoissonBracket ∧ IsDiffOp d ∧ ∀ x y : A, d (B x y) = B (d x) y + B x (d y) := by
  simp only [isLambdaDP_iff, isDiffOp_def, isLambdaDiffBracket_iff, zero_smul, add_zero]

end PolynomialDiffAlgebra

/-! ### 2. Commutator bracket on associative algebras and tensor-product counterexample -/

section CommutatorExample

/-- The `R`-bilinear commutator bracket `(x, y) ↦ x * y - y * x` on an associative `R`-algebra
`A`. -/
def commutatorBracket (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun y := x * y - y * x
      map_add' y₁ y₂ := by simp only [mul_add, add_mul]; abel
      map_smul' r y := by
        simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_sub] }
  map_add' x₁ x₂ := by
    ext y
    simp only [add_mul, mul_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    abel
  map_smul' r x := by
    ext y
    simp only [smul_mul_assoc, mul_smul_comm, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, smul_sub]

/-- Definitional unfolding of `commutatorBracket`. -/
theorem commutatorBracket_def (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (x y : A) :
    commutatorBracket R A x y = x * y - y * x := by rfl

/-- Pointwise evaluation of `commutatorBracket`. -/
@[simp, grind =]
theorem commutatorBracket_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (x y : A) :
    commutatorBracket R A x y = x * y - y * x := by rfl

private theorem commutatorBracket_self {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : A) : commutatorBracket R A x x = 0 :=
  sub_self (x * x)

private theorem commutatorBracket_jacobi {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x y z : A) :
    commutatorBracket R A x (commutatorBracket R A y z) +
      commutatorBracket R A y (commutatorBracket R A z x) +
      commutatorBracket R A z (commutatorBracket R A x y) = 0 := by
  simp only [commutatorBracket_apply]
  noncomm_ring

private theorem commutatorBracket_leibniz_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x y z : A) :
    commutatorBracket R A x (y * z) =
      commutatorBracket R A x y * z + y * commutatorBracket R A x z := by
  simp only [commutatorBracket_apply]
  noncomm_ring

/-- On any associative `R`-algebra `A`, a `λ`-differential operator `d` is compatible with
`commutatorBracket R A` and therefore makes `(A, *, commutatorBracket R A, d)` satisfy
`IsNonCommLambdaDP`, proved under standard Lean axioms. -/
theorem IsLambdaDiffOp.isNonCommLambdaDP_commutator {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {lam : R} {d : A →ₗ[R] A} (hd : IsLambdaDiffOp lam d) :
    IsNonCommLambdaDP lam (commutatorBracket R A) d := by
  rw [isNonCommLambdaDP_iff]
  refine ⟨commutatorBracket_self, commutatorBracket_jacobi, commutatorBracket_leibniz_right, hd, ?_⟩
  rw [isLambdaDiffBracket_iff]
  intro x y
  simp only [commutatorBracket_apply, map_sub, hd.map_mul, smul_sub]
  abel

/-- On any associative `R`-algebra `A`, a modified `λ`-differential operator `d` is compatible with
`commutatorBracket R A` and therefore makes `(A, *, commutatorBracket R A, d)` satisfy
`IsNonCommModLambdaDP`, proved under standard Lean axioms. -/
theorem IsModLambdaDiffOp.isNonCommModLambdaDP_commutator {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {lam : R} {d : A →ₗ[R] A} (hd : IsModLambdaDiffOp lam d) :
    IsNonCommModLambdaDP lam (commutatorBracket R A) d := by
  rw [isNonCommModLambdaDP_iff]
  refine ⟨commutatorBracket_self, commutatorBracket_jacobi, commutatorBracket_leibniz_right, hd, ?_⟩
  rw [isModLambdaDiffBracket_iff]
  intro x y
  simp only [commutatorBracket_apply, map_sub, hd.map_mul, smul_sub]
  abel

/-- Over a commutative `R`-algebra `A`, `commutatorBracket R A` vanishes identically, proved under
standard Lean axioms. -/
@[simp]
theorem commutatorBracket_eq_zero (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    commutatorBracket R A = 0 := by
  ext x y
  simp [mul_comm]

/-- Over a commutative `R`-algebra `A`, any `λ`-differential operator `d` induces a `λ`-DP
structure with `commutatorBracket R A` (the zero bracket), proved under standard Lean axioms. -/
theorem IsLambdaDiffOp.isLambdaDP_commutator {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {lam : R} {d : A →ₗ[R] A} (hd : IsLambdaDiffOp lam d) :
    IsLambdaDP lam (commutatorBracket R A) d :=
  (isNonCommLambdaDP_iff_isLambdaDP lam (commutatorBracket R A) d).mp
    hd.isNonCommLambdaDP_commutator

/-- Over a commutative `R`-algebra `A`, any modified `λ`-differential operator `d` induces a
`λ`-mDP structure with `commutatorBracket R A` (the zero bracket), proved under standard Lean
axioms. -/
theorem IsModLambdaDiffOp.isModLambdaDP_commutator {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {lam : R} {d : A →ₗ[R] A} (hd : IsModLambdaDiffOp lam d) :
    IsModLambdaDP lam (commutatorBracket R A) d :=
  (isNonCommModLambdaDP_iff_isModLambdaDP lam (commutatorBracket R A) d).mp
    hd.isNonCommModLambdaDP_commutator

/-- The raw tensor-product bilinear bracket on `A ⊗[R] B` sending
`(a₁ ⊗ₜ b₁, a₂ ⊗ₜ b₂) ↦ (a₁ * a₂) ⊗ₜ BB b₁ b₂ + BA a₁ a₂ ⊗ₜ (b₁ * b₂)` for (not necessarily
commutative) associative `R`-algebras `A` and `B`. -/
def rawTensorBracket (R A B : Type*) [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (BA : A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.map₂ (LinearMap.mul R A) BB + TensorProduct.map₂ BA (LinearMap.mul R B)

/-- Definitional unfolding of `rawTensorBracket`. -/
theorem rawTensorBracket_def (R A B : Type*) [CommRing R] [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] (BA : A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B) :
    rawTensorBracket R A B BA BB =
      TensorProduct.map₂ (LinearMap.mul R A) BB + TensorProduct.map₂ BA (LinearMap.mul R B) := by
  rfl

/-- Evaluation of `rawTensorBracket` on pure tensors. -/
@[simp, grind =]
theorem rawTensorBracket_tmul (R A B : Type*) [CommRing R] [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] (BA : A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B)
    (a₁ a₂ : A) (b₁ b₂ : B) :
    rawTensorBracket R A B BA BB (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      (a₁ * a₂) ⊗ₜ[R] BB b₁ b₂ + BA a₁ a₂ ⊗ₜ[R] (b₁ * b₂) := by rfl

/-- On commutative `R`-algebras, `rawTensorBracket` coincides with `LinearMap.tensorPoisson`,
proved under standard Lean axioms. -/
theorem rawTensorBracket_eq_tensorPoisson (R A B : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (BA : A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B) :
    rawTensorBracket R A B BA BB = LinearMap.tensorPoisson BA BB :=
  LinearMap.eq_tensorPoisson_of_tmul BA BB (rawTensorBracket R A B BA BB)
    fun _ _ _ _ ↦ by rw [rawTensorBracket_tmul, add_comm]

/-- For any commutative ring `K`, the `2 × 2` matrix algebra `Matrix (Fin 2) (Fin 2) K` with
`commutatorBracket` and `d = 0` satisfies `IsNonCommLambdaDP (0 : K)`, proved under standard Lean
axioms. -/
theorem isNonCommLambdaDP_matrix_commutator_zero (K : Type*) [CommRing K] :
    IsNonCommLambdaDP (0 : K) (commutatorBracket K (Matrix (Fin 2) (Fin 2) K)) 0 :=
  (isLambdaDiffOp_zero (0 : K)).isNonCommLambdaDP_commutator

private def matrixTensorCoord (K : Type*) [CommRing K] :
    (Matrix (Fin 2) (Fin 2) K ⊗[K] Matrix (Fin 2) (Fin 2) K) →ₗ[K] K :=
  TensorProduct.lift
    { toFun a :=
        { toFun b := a 0 1 * b 0 0
          map_add' b₁ b₂ := by simp [mul_add]
          map_smul' r b := by simp [mul_left_comm] }
      map_add' a₁ a₂ := by ext b; simp [add_mul]
      map_smul' r a := by ext b; simp [mul_assoc] }

@[simp]
private theorem matrixTensorCoord_tmul (K : Type*) [CommRing K]
    (a b : Matrix (Fin 2) (Fin 2) K) :
    matrixTensorCoord K (a ⊗ₜ[K] b) = a 0 1 * b 0 0 := by rfl

/-- Counterexample over any characteristic-`0` field `K`: on `M = Matrix (Fin 2) (Fin 2) K` with
`B = commutatorBracket K M`, the raw tensor-product bracket `T = rawTensorBracket K M M B B` on
`M ⊗[K] M` fails the alternating identity `T z z = 0` (witnessed by
`z = E₀₀ ⊗ₜ E₀₁ + E₀₁ ⊗ₜ E₁₀`), proved under standard Lean axioms. -/
theorem exists_rawTensorBracket_matrix_commutator_self_ne_zero
    (K : Type*) [Field K] [CharZero K] :
    let M := Matrix (Fin 2) (Fin 2) K
    let B := commutatorBracket K M
    let T := rawTensorBracket K M M B B
    ∃ z : M ⊗[K] M, T z z ≠ 0 := by
  intro M B T
  let e00 : M := Matrix.single 0 0 1
  let e01 : M := Matrix.single 0 1 1
  let e10 : M := Matrix.single 1 0 1
  refine ⟨e00 ⊗ₜ[K] e01 + e01 ⊗ₜ[K] e10, fun hz ↦ ?_⟩
  have hval : matrixTensorCoord K (T (e00 ⊗ₜ[K] e01 + e01 ⊗ₜ[K] e10)
      (e00 ⊗ₜ[K] e01 + e01 ⊗ₜ[K] e10)) = (2 : K) := by
    dsimp only [M, T, B, e00, e01, e10]
    simp only [map_add, LinearMap.add_apply, rawTensorBracket_tmul, commutatorBracket_apply,
      matrixTensorCoord_tmul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply]
    norm_num
  rw [hz, map_zero] at hval
  exact two_ne_zero hval.symm

/-- Counterexample over any characteristic-`0` field `K`: on `M = Matrix (Fin 2) (Fin 2) K`, the
raw tensor-product bracket `rawTensorBracket K M M (commutatorBracket K M) (commutatorBracket K M)`
fails skew-symmetry `T x y = -T y x`, proved under standard Lean axioms. -/
theorem exists_rawTensorBracket_matrix_commutator_not_skew
    (K : Type*) [Field K] [CharZero K] :
    let M := Matrix (Fin 2) (Fin 2) K
    let B := commutatorBracket K M
    let T := rawTensorBracket K M M B B
    ∃ x y : M ⊗[K] M, T x y ≠ -T y x := by
  intro M B T
  obtain ⟨z, hz⟩ := exists_rawTensorBracket_matrix_commutator_self_ne_zero K
  refine ⟨z, z, fun hskew ↦ hz ?_⟩
  have h2 : (2 : K) • T z z = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hskew
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Combined counterexample over any characteristic-`0` field `K`: `(M, *, [·, ·], 0)` satisfies
`IsNonCommLambdaDP (0 : K)` while `rawTensorBracket K M M B B` on `M ⊗[K] M` fails both `T z z = 0`
and skew-symmetry, proved under standard Lean axioms. -/
theorem matrix_commutator_rawTensorBracket_counterexample
    (K : Type*) [Field K] [CharZero K] :
    let M := Matrix (Fin 2) (Fin 2) K
    let B := commutatorBracket K M
    let T := rawTensorBracket K M M B B
    IsNonCommLambdaDP (0 : K) B 0 ∧
      (∃ z : M ⊗[K] M, T z z ≠ 0) ∧
      (∃ x y : M ⊗[K] M, T x y ≠ -T y x) :=
  ⟨isNonCommLambdaDP_matrix_commutator_zero K,
    exists_rawTensorBracket_matrix_commutator_self_ne_zero K,
    exists_rawTensorBracket_matrix_commutator_not_skew K⟩

end CommutatorExample

/-! ### 3. Weighted and modified differential operators and non-associative product on `sl₂(ℂ)` -/

section Sl2Example

/-- Diagonal basis element `h = diag(1, -1)` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2H : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieAlgebra.SpecialLinear.singleSubSingle 0 1 1

/-- Upper-triangular basis element `e = E₀₁` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2E : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieAlgebra.SpecialLinear.single 0 1 (by decide) 1

/-- Lower-triangular basis element `f = E₁₀` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2F : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieAlgebra.SpecialLinear.single 1 0 (by decide) 1

/-- Definitional unfolding of `sl2H`. -/
theorem sl2H_def :
    sl2H = LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by rfl

/-- Definitional unfolding of `sl2E`. -/
theorem sl2E_def :
    sl2E = LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℂ) := by rfl

/-- Definitional unfolding of `sl2F`. -/
theorem sl2F_def :
    sl2F = LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℂ) := by rfl

@[simp]
private theorem sl2_val_11 (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    x.1 1 1 = -x.1 0 0 := by
  have htr : Matrix.trace x.1 = 0 := x.2
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at htr
  exact eq_neg_of_add_eq_zero_right htr

private theorem sl2_ext {x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ}
    (h00 : x.1 0 0 = y.1 0 0) (h01 : x.1 0 1 = y.1 0 1) (h10 : x.1 1 0 = y.1 1 0) :
    x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · change x.1 1 1 = y.1 1 1
    rw [sl2_val_11, sl2_val_11, h00]

@[simp] private theorem sl2H_00 : sl2H.1 0 0 = 1 := by simp [sl2H]
@[simp] private theorem sl2H_01 : sl2H.1 0 1 = 0 := by simp [sl2H]
@[simp] private theorem sl2H_10 : sl2H.1 1 0 = 0 := by simp [sl2H]

@[simp] private theorem sl2E_00 : sl2E.1 0 0 = 0 := by simp [sl2E]
@[simp] private theorem sl2E_01 : sl2E.1 0 1 = 1 := by simp [sl2E]
@[simp] private theorem sl2E_10 : sl2E.1 1 0 = 0 := by simp [sl2E]

@[simp] private theorem sl2F_00 : sl2F.1 0 0 = 0 := by simp [sl2F]
@[simp] private theorem sl2F_01 : sl2F.1 0 1 = 0 := by simp [sl2F]
@[simp] private theorem sl2F_10 : sl2F.1 1 0 = 1 := by simp [sl2F]

@[simp]
private theorem matrix_fin2_bracket_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (⁅A, B⁆ : Matrix (Fin 2) (Fin 2) ℂ) i j =
      A i 0 * B 0 j + A i 1 * B 1 j - (B i 0 * A 0 j + B i 1 * A 1 j) := by
  change (A * B - B * A) i j = _
  simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every element `x` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` decomposes uniquely into its
coordinates along `sl2H`, `sl2E`, and `sl2F`, proved under standard Lean axioms. -/
theorem sl2_eq_span_basis (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    x = x.1 0 0 • sl2H + x.1 0 1 • sl2E + x.1 1 0 • sl2F := by
  apply sl2_ext <;> simp

/-- Uniqueness of the `{sl2H, sl2E, sl2F}` coordinate expansion on
`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, proved under standard Lean axioms. -/
theorem sl2_basis_coords_unique {a₁ b₁ c₁ a₂ b₂ c₂ : ℂ}
    (h : a₁ • sl2H + b₁ • sl2E + c₁ • sl2F = a₂ • sl2H + b₂ • sl2E + c₂ • sl2F) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 0 0) h
  · simpa using congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 0 1) h
  · simpa using congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 1 0) h

/-- Commutation relation `⁅sl2H, sl2E⁆ = 2 • sl2E`, proved under standard Lean axioms. -/
@[simp, grind =]
theorem lie_sl2H_sl2E : ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E := by
  apply sl2_ext
  · simp
  · simp; norm_num
  · simp

/-- Commutation relation `⁅sl2H, sl2F⁆ = -(2 • sl2F)`, proved under standard Lean axioms. -/
@[simp, grind =]
theorem lie_sl2H_sl2F : ⁅sl2H, sl2F⁆ = -((2 : ℂ) • sl2F) := by
  apply sl2_ext
  · simp
  · simp
  · simp; norm_num

/-- Commutation relation `⁅sl2E, sl2F⁆ = sl2H`, proved under standard Lean axioms. -/
@[simp, grind =]
theorem lie_sl2E_sl2F : ⁅sl2E, sl2F⁆ = sl2H := by
  apply sl2_ext <;> simp

/-- The `λ`-differential Lie operator `d₁` on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` sending
`sl2H ↦ 2 • sl2E`, `sl2E ↦ 0`, and `sl2F ↦ -sl2H - lam • sl2E`. -/
noncomputable def sl2Diff1 (lam : ℂ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ where
  toFun x := (-x.1 1 0) • sl2H + (2 * x.1 0 0 - lam * x.1 1 0) • sl2E
  map_add' x y := by
    apply sl2_ext
    · simp; ring
    · simp; ring
    · simp
  map_smul' r x := by
    apply sl2_ext
    · simp
    · simp; ring
    · simp

/-- Definitional unfolding of `sl2Diff1`. -/
theorem sl2Diff1_def (lam : ℂ) (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2Diff1 lam x = (-x.1 1 0) • sl2H + (2 * x.1 0 0 - lam * x.1 1 0) • sl2E := by rfl

/-- Evaluation of `sl2Diff1 lam` on `sl2H`. -/
@[simp, grind =]
theorem sl2Diff1_sl2H (lam : ℂ) : sl2Diff1 lam sl2H = (2 : ℂ) • sl2E := by
  apply sl2_ext <;> simp [sl2Diff1_def]

/-- Evaluation of `sl2Diff1 lam` on `sl2E`. -/
@[simp, grind =]
theorem sl2Diff1_sl2E (lam : ℂ) : sl2Diff1 lam sl2E = 0 := by
  apply sl2_ext <;> simp [sl2Diff1_def]

/-- Evaluation of `sl2Diff1 lam` on `sl2F`. -/
@[simp, grind =]
theorem sl2Diff1_sl2F (lam : ℂ) : sl2Diff1 lam sl2F = -sl2H - lam • sl2E := by
  apply sl2_ext <;> simp [sl2Diff1_def]

/-- The modified `λ`-differential Lie operator `d₂` on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`
sending `sl2H ↦ -(lam • sl2H) + 2 • sl2E + 2 • sl2F`, `sl2E ↦ -sl2H - lam • sl2E`, and
`sl2F ↦ -sl2H - lam • sl2F`. -/
noncomputable def sl2Diff2 (lam : ℂ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ where
  toFun x := ⁅sl2F - sl2E, x⁆ - lam • x
  map_add' x₁ x₂ := by simp only [lie_add, smul_add]; abel
  map_smul' r x := by simp only [lie_smul, RingHom.id_apply, smul_sub, smul_comm lam r]

/-- Definitional unfolding of `sl2Diff2`. -/
theorem sl2Diff2_def (lam : ℂ) (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2Diff2 lam x = ⁅sl2F - sl2E, x⁆ - lam • x := by rfl

/-- Evaluation of `sl2Diff2 lam` on `sl2H`. -/
@[simp, grind =]
theorem sl2Diff2_sl2H (lam : ℂ) :
    sl2Diff2 lam sl2H = -(lam • sl2H) + (2 : ℂ) • sl2E + (2 : ℂ) • sl2F := by
  apply sl2_ext
  · simp [sl2Diff2_def]
  · simp [sl2Diff2_def]; norm_num
  · simp [sl2Diff2_def]; norm_num

/-- Evaluation of `sl2Diff2 lam` on `sl2E`. -/
@[simp, grind =]
theorem sl2Diff2_sl2E (lam : ℂ) : sl2Diff2 lam sl2E = -sl2H - lam • sl2E := by
  apply sl2_ext <;> simp [sl2Diff2_def]

/-- Evaluation of `sl2Diff2 lam` on `sl2F`. -/
@[simp, grind =]
theorem sl2Diff2_sl2F (lam : ℂ) : sl2Diff2 lam sl2F = -sl2H - lam • sl2F := by
  apply sl2_ext <;> simp [sl2Diff2_def]

/-- The `ℂ`-bilinear multiplication `(x, y) ↦ (k / 2) • ⁅x, y⁆` on
`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2Prod (k : ℂ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        LieAlgebra.SpecialLinear.sl (Fin 2) ℂ where
  toFun x :=
    { toFun y := (k / 2) • ⁅x, y⁆
      map_add' y₁ y₂ := by simp only [lie_add, smul_add]
      map_smul' r y := by simp only [lie_smul, RingHom.id_apply, smul_comm (k / 2) r] }
  map_add' x₁ x₂ := by ext y; simp [add_lie, smul_add]
  map_smul' r x := by ext y; simp [smul_lie, smul_comm (k / 2) r]

/-- Definitional unfolding of `sl2Prod`. -/
theorem sl2Prod_def (k : ℂ) (x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2Prod k x y = (k / 2) • ⁅x, y⁆ := by rfl

/-- Pointwise evaluation of `sl2Prod`. -/
@[simp, grind =]
theorem sl2Prod_apply (k : ℂ) (x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2Prod k x y = (k / 2) • ⁅x, y⁆ := by rfl

/-- Basis product `sl2H · sl2H = 0`, proved under standard Lean axioms. -/
theorem sl2Prod_H_H (k : ℂ) : sl2Prod k sl2H sl2H = 0 := by simp

/-- Basis product `sl2H · sl2E = k • sl2E`, proved under standard Lean axioms. -/
theorem sl2Prod_H_E (k : ℂ) : sl2Prod k sl2H sl2E = k • sl2E := by
  rw [sl2Prod_apply, lie_sl2H_sl2E, smul_smul]
  congr 1
  ring

/-- Basis product `sl2H · sl2F = -(k • sl2F)`, proved under standard Lean axioms. -/
theorem sl2Prod_H_F (k : ℂ) : sl2Prod k sl2H sl2F = -(k • sl2F) := by
  rw [sl2Prod_apply, lie_sl2H_sl2F, smul_neg, smul_smul]
  congr 2
  ring

/-- Basis product `sl2E · sl2H = -(k • sl2E)`, proved under standard Lean axioms. -/
theorem sl2Prod_E_H (k : ℂ) : sl2Prod k sl2E sl2H = -(k • sl2E) := by
  rw [sl2Prod_apply, ← lie_skew sl2E sl2H, lie_sl2H_sl2E, smul_neg, smul_smul]
  congr 2
  ring

/-- Basis product `sl2E · sl2E = 0`, proved under standard Lean axioms. -/
theorem sl2Prod_E_E (k : ℂ) : sl2Prod k sl2E sl2E = 0 := by simp

/-- Basis product `sl2E · sl2F = (k / 2) • sl2H`, proved under standard Lean axioms. -/
theorem sl2Prod_E_F (k : ℂ) : sl2Prod k sl2E sl2F = (k / 2) • sl2H := by simp

/-- Basis product `sl2F · sl2H = k • sl2F`, proved under standard Lean axioms. -/
theorem sl2Prod_F_H (k : ℂ) : sl2Prod k sl2F sl2H = k • sl2F := by
  rw [sl2Prod_apply, ← lie_skew sl2F sl2H, lie_sl2H_sl2F, neg_neg, smul_smul]
  congr 1
  ring

/-- Basis product `sl2F · sl2E = -((k / 2) • sl2H)`, proved under standard Lean axioms. -/
theorem sl2Prod_F_E (k : ℂ) : sl2Prod k sl2F sl2E = -((k / 2) • sl2H) := by
  rw [sl2Prod_apply, ← lie_skew sl2F sl2E, lie_sl2E_sl2F, smul_neg]

/-- Basis product `sl2F · sl2F = 0`, proved under standard Lean axioms. -/
theorem sl2Prod_F_F (k : ℂ) : sl2Prod k sl2F sl2F = 0 := by simp

/-- For every `lam : ℂ`, `sl2Diff1 lam` is a `λ`-differential Lie operator on
`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, proved under standard Lean axioms. -/
theorem isLambdaDiffLie_sl2Diff1 (lam : ℂ) : IsLambdaDiffLie lam (sl2Diff1 lam) := by
  rw [isLambdaDiffLie_iff]
  intro x y
  apply sl2_ext <;> (simp [sl2Diff1_def]; ring)

/-- For every `lam : ℂ`, `sl2Diff2 lam` is a modified `λ`-differential Lie operator on
`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, proved under standard Lean axioms. -/
theorem isModLambdaDiffLie_sl2Diff2 (lam : ℂ) : IsModLambdaDiffLie lam (sl2Diff2 lam) := by
  rw [isModLambdaDiffLie_iff]
  intro x y
  simp only [sl2Diff2_def, lie_sub, sub_lie, lie_smul, smul_lie]
  rw [leibniz_lie sl2F x y, leibniz_lie sl2E x y]
  abel

/-- For all `lam k : ℂ`, `sl2Diff1 lam` satisfies the weighted Leibniz rule with respect to the
bilinear product `sl2Prod k`, proved under standard Lean axioms. -/
theorem sl2Diff1_sl2Prod (lam k : ℂ) (x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2Diff1 lam (sl2Prod k x y) =
      sl2Prod k (sl2Diff1 lam x) y + sl2Prod k x (sl2Diff1 lam y) +
        lam • sl2Prod k (sl2Diff1 lam x) (sl2Diff1 lam y) := by
  have hlie := (isLambdaDiffLie_iff lam (sl2Diff1 lam)).mp (isLambdaDiffLie_sl2Diff1 lam) x y
  rw [sl2Prod_apply, map_smul, hlie, smul_add, smul_add, smul_comm (k / 2) lam,
    ← sl2Prod_apply, ← sl2Prod_apply, ← sl2Prod_apply]

/-- For all `lam k : ℂ`, `sl2Diff2 lam` satisfies the modified `λ`-Leibniz rule with respect to
the bilinear product `sl2Prod k`, proved under standard Lean axioms. -/
theorem sl2Diff2_sl2Prod (lam k : ℂ) (x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2Diff2 lam (sl2Prod k x y) =
      sl2Prod k (sl2Diff2 lam x) y + sl2Prod k x (sl2Diff2 lam y) +
        lam • sl2Prod k x y := by
  have hlie := (isModLambdaDiffLie_iff lam (sl2Diff2 lam)).mp (isModLambdaDiffLie_sl2Diff2 lam) x y
  rw [sl2Prod_apply, map_smul, hlie, smul_add, smul_add, smul_comm (k / 2) lam,
    ← sl2Prod_apply, ← sl2Prod_apply, ← sl2Prod_apply]

/-- For all `k : ℂ`, the Lie bracket on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` acts as a
derivation of the bilinear product `sl2Prod k`, proved under standard Lean axioms. -/
theorem lie_sl2Prod (k : ℂ) (x y z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    ⁅x, sl2Prod k y z⁆ = sl2Prod k ⁅x, y⁆ z + sl2Prod k y ⁅x, z⁆ := by
  rw [sl2Prod_apply, lie_smul, leibniz_lie x y z, smul_add, ← sl2Prod_apply, ← sl2Prod_apply]

/-- Whenever `k ≠ 0`, `sl2Prod k` is not associative on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`,
proved under standard Lean axioms. -/
theorem sl2Prod_not_assoc {k : ℂ} (hk : k ≠ 0) :
    sl2Prod k (sl2Prod k sl2H sl2H) sl2E ≠ sl2Prod k sl2H (sl2Prod k sl2H sl2E) := by
  rw [sl2Prod_H_H, map_zero, LinearMap.zero_apply, sl2Prod_H_E, map_smul, sl2Prod_H_E, smul_smul]
  intro h
  have h01 := congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 0 1) h
  simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, SetLike.val_smul, Matrix.smul_apply,
    sl2E_01, smul_eq_mul, mul_one] at h01
  exact mul_ne_zero hk hk h01.symm

/-- Whenever `k ≠ 0`, `sl2Prod k` is not commutative on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`,
proved under standard Lean axioms. -/
theorem sl2Prod_not_comm {k : ℂ} (hk : k ≠ 0) :
    sl2Prod k sl2H sl2E ≠ sl2Prod k sl2E sl2H := by
  rw [sl2Prod_H_E, sl2Prod_E_H]
  intro h
  have h01 := congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 0 1) h
  simp only [NegMemClass.coe_neg, SetLike.val_smul, Matrix.neg_apply, Matrix.smul_apply, sl2E_01,
    smul_eq_mul, mul_one] at h01
  have h2k : (2 : ℂ) * k = 0 := by linear_combination h01
  exact mul_ne_zero two_ne_zero hk h2k

/-- For every `k : ℂ`, `sl2Prod k` has no left multiplicative identity on
`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, proved under standard Lean axioms. -/
theorem sl2Prod_no_left_id (k : ℂ) :
    ¬ ∃ u : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, ∀ x, sl2Prod k u x = x := by
  rintro ⟨u, hu⟩
  have hu0 : u = 0 := by
    have huu := hu u
    rw [sl2Prod_apply, lie_self, smul_zero] at huu
    exact huu.symm
  have he := hu sl2E
  rw [hu0, map_zero, LinearMap.zero_apply] at he
  have h01 := congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 0 1) he
  simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, sl2E_01, zero_ne_one] at h01

/-- For every `k : ℂ`, `sl2Prod k` has no right multiplicative identity on
`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, proved under standard Lean axioms. -/
theorem sl2Prod_no_right_id (k : ℂ) :
    ¬ ∃ u : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, ∀ x, sl2Prod k x u = x := by
  rintro ⟨u, hu⟩
  have hu0 : u = 0 := by
    have huu := hu u
    rw [sl2Prod_apply, lie_self, smul_zero] at huu
    exact huu.symm
  have he := hu sl2E
  rw [hu0, map_zero] at he
  have h01 := congrArg (fun z : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ z.1 0 1) he
  simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, sl2E_01, zero_ne_one] at h01

end Sl2Example

end Papers.arxiv_2411_03046
