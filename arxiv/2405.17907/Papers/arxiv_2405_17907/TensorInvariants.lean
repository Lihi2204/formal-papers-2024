module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Biunits of ternary algebra
   of hypermatrices", arXiv:2405.17907v1, https://arxiv.org/abs/2405.17907v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Third-Order Hypermatrices, Ternary Pauli Principle, and $\mathrm{SO}(3)$ Invariants

Formalizes the algebraic and representation-theoretic foundations for complex third-order
hypermatrices on $\mathbb{C}^3$:

* **Primitive third roots of unity**: `qRoot` ($q = \exp(2\pi i/3)$) and `qConj`, with cyclotomic
  and conjugation identities.
* **Hypermatrix carrier and indexing**: `T3` ($3 \times 3 \times 3$ complex hypermatrices),
  `triIdx`, `entry`, and `finrank_T3`.
* **Ternary Pauli principle**: `IsTernaryPauli`, trilinear evaluation `evalTriple`, equivalence with
  vanishing on diagonal triples and three-state superpositions, `IsTotallySkewSymm`, `IsTraceless`,
  `IsCyclicSumZero`, `IsQCyclic`, `IsQConjCyclic`, and separating witnesses on $\mathbb{C}^3$.
* **Slice matrices and $\mathrm{SO}(3)$ action**: slices `sliceI`, `sliceJ`, `sliceK`, the column
  transpose relation `sliceK_eq_transpose_colMatrices`, the tensor representation `so3TensorRep`,
  and subspace invariance.
* **Invariants and Hermitian metric**: Levi-Civita tensor `leviCivita`, linear invariant `linInv`,
  invariant Hermitian inner product `hermMetric`, and all 22 quadratic $\mathrm{SO}(3)$-invariants
  `invI₁` through `invI₁₁Star` with invariance proofs.

## Source correspondence

* `Abramov_hypermatrices.tex`:
  - Introduction (ternary Pauli principle, skew-symmetric vs. $q$-cyclic solutions)
  - Ternary algebra of hypermatrices (tensor action of $\mathrm{SO}(3)$, cube slices)
  - Invariants and irreducible representations (linear invariant, quadratic invariants, Hermitian
    metric)

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_17907

open scoped BigOperators Matrix

/-! ### 1. Primitive Third Root of Unity -/

section RootsOfUnity

/-- Primitive third root of unity $q = \exp(2\pi i / 3)$. -/
noncomputable def qRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Complex conjugate $\bar q$ of `qRoot`. -/
noncomputable def qConj : ℂ := starRingEnd ℂ qRoot

theorem qRoot_def : qRoot = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl
theorem qConj_def : qConj = starRingEnd ℂ qRoot := rfl

/-- Rectangular form $q = -\tfrac{1}{2} + \tfrac{\sqrt{3}}{2} i$. -/
theorem qRoot_eq : qRoot = (-1 / 2 : ℝ) + (Real.sqrt 3 / 2) * Complex.I := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [qRoot_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]; push_cast; ring

/-- Rectangular form $\bar q = -\tfrac{1}{2} - \tfrac{\sqrt{3}}{2} i$. -/
theorem qConj_eq : qConj = (-1 / 2 : ℝ) - (Real.sqrt 3 / 2) * Complex.I := by
  rw [qConj_def, qRoot_eq]
  simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

@[simp] theorem star_qRoot : starRingEnd ℂ qRoot = qConj := rfl
@[simp] theorem star_qConj : starRingEnd ℂ qConj = qRoot := by
  rw [qConj_def]; exact starRingEnd_self_apply qRoot

/-- Cube identity $q^3 = 1$. -/
@[simp] theorem qRoot_cubed : qRoot ^ 3 = 1 := by
  rw [qRoot_def, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- Cube identity $\bar q^3 = 1$. -/
@[simp] theorem qConj_cubed : qConj ^ 3 = 1 := by
  rw [qConj_def, ← map_pow, qRoot_cubed, map_one]

/-- Non-triviality $q \neq 1$. -/
theorem qRoot_ne_one : qRoot ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; rw [qRoot_eq] at hre; simp at hre; linarith

/-- Non-triviality $\bar q \neq 1$. -/
theorem qConj_ne_one : qConj ≠ 1 := by
  intro h; apply qRoot_ne_one; simpa using congrArg (starRingEnd ℂ) h

/-- Distinctness $q \neq \bar q$. -/
theorem qRoot_ne_qConj : qRoot ≠ qConj := by
  intro h; have him := congrArg Complex.im h; rw [qRoot_eq, qConj_eq] at him; simp at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Cyclotomic sum $1 + q + \bar q = 0$. -/
@[simp] theorem one_add_qRoot_add_qConj : 1 + qRoot + qConj = 0 := by
  rw [qRoot_eq, qConj_eq]; push_cast; ring

/-- Square identity $q^2 = \bar q$. -/
@[simp] theorem qRoot_sq_eq_qConj : qRoot ^ 2 = qConj := by
  rw [qRoot_eq, qConj_eq]; apply Complex.ext
  · simp [pow_two]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [pow_two]; ring

/-- Square identity $\bar q^2 = q$. -/
@[simp] theorem qConj_sq_eq_qRoot : qConj ^ 2 = qRoot := by
  have h := congrArg (starRingEnd ℂ) qRoot_sq_eq_qConj
  rw [map_pow, star_qRoot, star_qConj] at h; exact h

/-- Product identity $q \bar q = 1$. -/
@[simp] theorem qRoot_mul_qConj : qRoot * qConj = 1 := by
  rw [← qRoot_sq_eq_qConj, show qRoot * qRoot ^ 2 = qRoot ^ 3 by ring, qRoot_cubed]

/-- Product identity $\bar q q = 1$. -/
@[simp] theorem qConj_mul_qRoot : qConj * qRoot = 1 := by rw [mul_comm, qRoot_mul_qConj]

end RootsOfUnity

/-! ### 2. Third-Order Hypermatrix Carrier and Indexing -/

section Carrier

/-- The 27-dimensional complex vector space $\mathfrak{T}^3$ of $3 \times 3 \times 3$ complex
hypermatrices. -/
abbrev T3 : Type := Hypermatrix 3 (Fin 3) ℂ

/-- Construct a length-3 multi-index `(i, j, k) : Fin 3 → α`. -/
def triIdx {α : Type*} (i j k : α) : Fin 3 → α
  | 0 => i
  | 1 => j
  | 2 => k

theorem triIdx_def {α : Type*} (i j k : α) :
    triIdx i j k = fun t : Fin 3 ↦ match t with | 0 => i | 1 => j | 2 => k := by
  funext t; fin_cases t <;> rfl

@[simp, grind =] theorem triIdx_zero {α : Type*} (i j k : α) : triIdx i j k 0 = i := rfl
@[simp, grind =] theorem triIdx_one {α : Type*} (i j k : α) : triIdx i j k 1 = j := rfl
@[simp, grind =] theorem triIdx_two {α : Type*} (i j k : α) : triIdx i j k 2 = k := rfl

@[simp] theorem triIdx_self {α : Type*} (m : Fin 3 → α) : triIdx (m 0) (m 1) (m 2) = m := by
  funext t; fin_cases t <;> rfl

/-- Function extensionality on `(Fin 3 → α) → β` tested on `triIdx i j k`. -/
theorem funext_triIdx {α β : Type*} {f g : (Fin 3 → α) → β}
    (h : ∀ i j k, f (triIdx i j k) = g (triIdx i j k)) : f = g :=
  funext fun m ↦ by rw [← triIdx_self m]; exact h (m 0) (m 1) (m 2)

/-- Equivalence `(α × α × α) ≃ (Fin 3 → α)` induced by `triIdx`. -/
def triIdxEquiv {α : Type*} : (α × α × α) ≃ (Fin 3 → α) where
  toFun p := triIdx p.1 p.2.1 p.2.2
  invFun m := (m 0, m 1, m 2)
  left_inv p := by rcases p with ⟨i, j, k⟩; rfl
  right_inv m := triIdx_self m

/-- Reindexing a sum over `Fin 3 → α` to a triple sum over `α`. -/
theorem sum_triIdx {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 3 → α) → M) :
    (∑ m : Fin 3 → α, f m) = ∑ i : α, ∑ j : α, ∑ k : α, f (triIdx i j k) := by
  rw [← Equiv.sum_comp triIdxEquiv]
  simp only [triIdxEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]

/-- Entry $T_{ijk}$ of an order-3 hypermatrix $T \in \mathrm{Hypermatrix}\,3\,(\mathrm{Fin}\,n)\,R$.
-/
def entry {n : ℕ} {R : Type*} (T : Hypermatrix 3 (Fin n) R) (i j k : Fin n) : R :=
  T (triIdx i j k)

theorem entry_def {n : ℕ} {R : Type*} (T : Hypermatrix 3 (Fin n) R) (i j k : Fin n) :
    entry T i j k = T (triIdx i j k) := rfl

@[simp, grind =] theorem entry_zero {n : ℕ} {R : Type*} [Zero R] (i j k : Fin n) :
    entry (0 : Hypermatrix 3 (Fin n) R) i j k = 0 := rfl
@[simp, grind =] theorem entry_add {n : ℕ} {R : Type*} [Add R]
    (T U : Hypermatrix 3 (Fin n) R) (i j k : Fin n) :
    entry (T + U) i j k = entry T i j k + entry U i j k := rfl
@[simp, grind =] theorem entry_neg {n : ℕ} {R : Type*} [Neg R]
    (T : Hypermatrix 3 (Fin n) R) (i j k : Fin n) :
    entry (-T) i j k = -entry T i j k := rfl
@[simp, grind =] theorem entry_sub {n : ℕ} {R : Type*} [Sub R]
    (T U : Hypermatrix 3 (Fin n) R) (i j k : Fin n) :
    entry (T - U) i j k = entry T i j k - entry U i j k := rfl
@[simp, grind =] theorem entry_smul {n : ℕ} {S R : Type*} [SMul S R]
    (c : S) (T : Hypermatrix 3 (Fin n) R) (i j k : Fin n) :
    entry (c • T) i j k = c • entry T i j k := rfl

theorem hypermatrix3_ext {n : ℕ} {R : Type*} {T U : Hypermatrix 3 (Fin n) R}
    (h : ∀ i j k, entry T i j k = entry U i j k) : T = U := funext_triIdx h

/-- The complex vector space `T3` has complex dimension 27. -/
theorem finrank_T3 : Module.finrank ℂ T3 = 27 := by
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]; norm_num

end Carrier

/-! ### 3. Ternary Pauli Principle and Subspaces -/

section TernaryPauli

/-- Ternary Pauli principle: the sum over all six index permutations vanishes at every triple
`(i, j, k)`. -/
def IsTernaryPauli {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) : Prop :=
  ∀ i j k, entry Ψ i j k + entry Ψ j k i + entry Ψ k i j +
    entry Ψ k j i + entry Ψ j i k + entry Ψ i k j = 0

theorem isTernaryPauli_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTernaryPauli Ψ =
      ∀ i j k, entry Ψ i j k + entry Ψ j k i + entry Ψ k i j +
        entry Ψ k j i + entry Ψ j i k + entry Ψ i k j = 0 := rfl

@[simp, grind =] theorem isTernaryPauli_iff {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTernaryPauli Ψ ↔
      ∀ i j k, entry Ψ i j k + entry Ψ j k i + entry Ψ k i j +
        entry Ψ k j i + entry Ψ j i k + entry Ψ i k j = 0 := Iff.rfl

theorem isTernaryPauli_zero {N : ℕ} : IsTernaryPauli (0 : Hypermatrix 3 (Fin N) ℂ) := by
  intro i j k; simp

theorem IsTernaryPauli.add {N : ℕ} {Ψ Φ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsTernaryPauli Ψ) (hΦ : IsTernaryPauli Φ) : IsTernaryPauli (Ψ + Φ) := by
  intro i j k; have h1 := hΨ i j k; have h2 := hΦ i j k
  simp only [entry_add]; linear_combination h1 + h2

theorem IsTernaryPauli.smul {N : ℕ} (c : ℂ) {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsTernaryPauli Ψ) : IsTernaryPauli (c • Ψ) := by
  intro i j k; have h := hΨ i j k
  simp only [entry_smul, smul_eq_mul]; linear_combination c * h

/-- Trilinear evaluation of a hypermatrix `Ψ` on three state vectors `x, y, z : Fin N → ℂ`. -/
def evalTriple {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x y z : Fin N → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * entry Ψ i j k

theorem evalTriple_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x y z : Fin N → ℂ) :
    evalTriple Ψ x y z = ∑ i, ∑ j, ∑ k, x i * y j * z k * entry Ψ i j k := rfl

@[simp] theorem evalTriple_zero_left {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (y z : Fin N → ℂ) :
    evalTriple Ψ 0 y z = 0 := by simp [evalTriple_def]
@[simp] theorem evalTriple_zero_mid {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x z : Fin N → ℂ) :
    evalTriple Ψ x 0 z = 0 := by simp [evalTriple_def]
@[simp] theorem evalTriple_zero_right {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x y : Fin N → ℂ) :
    evalTriple Ψ x y 0 = 0 := by simp [evalTriple_def]

theorem evalTriple_add_left {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x₁ x₂ y z : Fin N → ℂ) :
    evalTriple Ψ (x₁ + x₂) y z = evalTriple Ψ x₁ y z + evalTriple Ψ x₂ y z := by
  simp only [evalTriple_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem evalTriple_add_mid {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x y₁ y₂ z : Fin N → ℂ) :
    evalTriple Ψ x (y₁ + y₂) z = evalTriple Ψ x y₁ z + evalTriple Ψ x y₂ z := by
  simp only [evalTriple_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem evalTriple_add_right {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (x y z₁ z₂ : Fin N → ℂ) :
    evalTriple Ψ x y (z₁ + z₂) = evalTriple Ψ x y z₁ + evalTriple Ψ x y z₂ := by
  simp only [evalTriple_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem evalTriple_smul_left {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (c : ℂ) (x y z : Fin N → ℂ) :
    evalTriple Ψ (c • x) y z = c * evalTriple Ψ x y z := by
  simp only [evalTriple_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
theorem evalTriple_smul_mid {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (c : ℂ) (x y z : Fin N → ℂ) :
    evalTriple Ψ x (c • y) z = c * evalTriple Ψ x y z := by
  simp only [evalTriple_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
theorem evalTriple_smul_right {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (c : ℂ) (x y z : Fin N → ℂ) :
    evalTriple Ψ x y (c • z) = c * evalTriple Ψ x y z := by
  simp only [evalTriple_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating `evalTriple Ψ` on coordinate basis vectors recovers `entry Ψ i j k`. -/
@[simp] theorem evalTriple_single {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (i j k : Fin N) :
    evalTriple Ψ (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = entry Ψ i j k := by
  rw [evalTriple_def, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro c _ hc; simp [hc]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro b _ hb; simp [hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha; simp [ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Seven-term trilinear polarization identity expressing the permutation symmetrization of
`evalTriple Ψ` in terms of diagonal evaluations. -/
theorem evalTriple_polarization {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (u v w : Fin N → ℂ) :
    evalTriple Ψ u v w + evalTriple Ψ v w u + evalTriple Ψ w u v +
        evalTriple Ψ w v u + evalTriple Ψ v u w + evalTriple Ψ u w v =
      evalTriple Ψ (u + v + w) (u + v + w) (u + v + w) -
        evalTriple Ψ (u + v) (u + v) (u + v) - evalTriple Ψ (u + w) (u + w) (u + w) -
        evalTriple Ψ (v + w) (v + w) (v + w) +
        evalTriple Ψ u u u + evalTriple Ψ v v v + evalTriple Ψ w w w := by
  simp only [evalTriple_add_left, evalTriple_add_mid, evalTriple_add_right]; ring

private lemma sum3_rot_right {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ j : α, ∑ k : α, ∑ i : α, f i j k := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum3_rot_left {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ k : α, ∑ i : α, ∑ j : α, f i j k := by
  rw [sum3_rot_right f, sum3_rot_right (fun j k i ↦ f i j k)]
private lemma sum3_swap12 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ j : α, ∑ i : α, ∑ k : α, f i j k :=
  Finset.sum_comm
private lemma sum3_swap23 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ i : α, ∑ k : α, ∑ j : α, f i j k :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum3_swap13 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ k : α, ∑ j : α, ∑ i : α, f i j k := by
  rw [sum3_swap12 f, sum3_swap23 (fun j i k ↦ f i j k), sum3_swap12 (fun j k i ↦ f i j k)]

private lemma six_mul_evalTriple_diag {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) (v : Fin N → ℂ) :
    6 * evalTriple Ψ v v v =
      ∑ i, ∑ j, ∑ k, v i * v j * v k *
        (entry Ψ i j k + entry Ψ j k i + entry Ψ k i j +
          entry Ψ k j i + entry Ψ j i k + entry Ψ i k j) := by
  have h1 : evalTriple Ψ v v v = ∑ i, ∑ j, ∑ k, v i * v j * v k * entry Ψ i j k := rfl
  have h2 : evalTriple Ψ v v v = ∑ i, ∑ j, ∑ k, v i * v j * v k * entry Ψ j k i := by
    rw [evalTriple_def, sum3_rot_left]
    simp_rw [mul_assoc, mul_left_comm (v _) (v _)]
  have h3 : evalTriple Ψ v v v = ∑ i, ∑ j, ∑ k, v i * v j * v k * entry Ψ k i j := by
    rw [evalTriple_def, sum3_rot_right]
    simp_rw [mul_assoc, mul_left_comm (v _) (v _)]
  have h4 : evalTriple Ψ v v v = ∑ i, ∑ j, ∑ k, v i * v j * v k * entry Ψ k j i := by
    rw [evalTriple_def, sum3_swap13]
    simp_rw [mul_assoc, mul_left_comm (v _) (v _)]
  have h5 : evalTriple Ψ v v v = ∑ i, ∑ j, ∑ k, v i * v j * v k * entry Ψ j i k := by
    rw [evalTriple_def, sum3_swap12]
    simp_rw [mul_assoc, mul_left_comm (v _) (v _)]
  have h6 : evalTriple Ψ v v v = ∑ i, ∑ j, ∑ k, v i * v j * v k * entry Ψ i k j := by
    rw [evalTriple_def, sum3_swap23]
    simp_rw [mul_assoc, mul_left_comm (v _) (v _)]
  calc 6 * evalTriple Ψ v v v
      = evalTriple Ψ v v v + evalTriple Ψ v v v + evalTriple Ψ v v v +
          evalTriple Ψ v v v + evalTriple Ψ v v v + evalTriple Ψ v v v := by ring
    _ = _ := by
        nth_rw 1 [h1]; nth_rw 1 [h2]; nth_rw 1 [h3]
        nth_rw 1 [h4]; nth_rw 1 [h5]; nth_rw 1 [h6]
        simp only [← Finset.sum_add_distrib, mul_add]

/-- A hypermatrix satisfies the ternary Pauli principle if and only if its trilinear form vanishes
on all three-state superpositions $\xi |i\rangle + \zeta |j\rangle + \eta |k\rangle$. -/
theorem isTernaryPauli_iff_evalTriple_superposition {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTernaryPauli Ψ ↔
      ∀ (ξ ζ η : ℂ) (i j k : Fin N),
        let ϱ : Fin N → ℂ := ξ • Pi.single i 1 + ζ • Pi.single j 1 + η • Pi.single k 1
        evalTriple Ψ ϱ ϱ ϱ = 0 := by
  constructor
  · intro hΨ ξ ζ η i j k
    have h6 : (6 : ℂ) * evalTriple Ψ
        (ξ • Pi.single i 1 + ζ • Pi.single j 1 + η • Pi.single k 1)
        (ξ • Pi.single i 1 + ζ • Pi.single j 1 + η • Pi.single k 1)
        (ξ • Pi.single i 1 + ζ • Pi.single j 1 + η • Pi.single k 1) = 0 := by
      rw [six_mul_evalTriple_diag]; simp [(isTernaryPauli_iff Ψ).mp hΨ]
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  · intro hsup i j k
    let u : Fin N → ℂ := Pi.single i 1
    let v : Fin N → ℂ := Pi.single j 1
    let w : Fin N → ℂ := Pi.single k 1
    have h_uv : evalTriple Ψ u v w + evalTriple Ψ v w u + evalTriple Ψ w u v +
        evalTriple Ψ w v u + evalTriple Ψ v u w + evalTriple Ψ u w v =
        entry Ψ i j k + entry Ψ j k i + entry Ψ k i j +
          entry Ψ k j i + entry Ψ j i k + entry Ψ i k j := by simp [u, v, w]
    rw [← h_uv, evalTriple_polarization]
    have h111 : evalTriple Ψ (u + v + w) (u + v + w) (u + v + w) = 0 := by
      simpa [u, v, w] using hsup 1 1 1 i j k
    have h110 : evalTriple Ψ (u + v) (u + v) (u + v) = 0 := by
      simpa [u, v, w] using hsup 1 1 0 i j k
    have h101 : evalTriple Ψ (u + w) (u + w) (u + w) = 0 := by
      simpa [u, v, w] using hsup 1 0 1 i j k
    have h011 : evalTriple Ψ (v + w) (v + w) (v + w) = 0 := by
      simpa [u, v, w] using hsup 0 1 1 i j k
    have h100 : evalTriple Ψ u u u = 0 := by simpa [u, v, w] using hsup 1 0 0 i j k
    have h010 : evalTriple Ψ v v v = 0 := by simpa [u, v, w] using hsup 0 1 0 i j k
    have h001 : evalTriple Ψ w w w = 0 := by simpa [u, v, w] using hsup 0 0 1 i j k
    rw [h111, h110, h101, h011, h100, h010, h001]; ring

/-- A hypermatrix satisfies the ternary Pauli principle if and only if its diagonal cubic form
vanishes identically. -/
theorem isTernaryPauli_iff_evalTriple_diag_zero {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTernaryPauli Ψ ↔ ∀ v : Fin N → ℂ, evalTriple Ψ v v v = 0 := by
  constructor
  · intro hΨ v
    have h6 : (6 : ℂ) * evalTriple Ψ v v v = 0 := by
      rw [six_mul_evalTriple_diag]; simp [(isTernaryPauli_iff Ψ).mp hΨ]
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  · intro hv; rw [isTernaryPauli_iff_evalTriple_superposition]; intro _ _ _ _ _ _; exact hv _

/-- Total skew-symmetry of a third-order hypermatrix under adjacent index transpositions. -/
def IsTotallySkewSymm {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) : Prop :=
  ∀ i j k, entry Ψ i j k = -entry Ψ j i k ∧ entry Ψ i j k = -entry Ψ i k j

theorem isTotallySkewSymm_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTotallySkewSymm Ψ =
      ∀ i j k, entry Ψ i j k = -entry Ψ j i k ∧ entry Ψ i j k = -entry Ψ i k j := rfl

@[simp, grind =] theorem isTotallySkewSymm_iff {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTotallySkewSymm Ψ ↔
      ∀ i j k, entry Ψ i j k = -entry Ψ j i k ∧ entry Ψ i j k = -entry Ψ i k j := Iff.rfl

theorem IsTotallySkewSymm.swap_left {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i j k : Fin N) : entry Ψ i j k = -entry Ψ j i k := (h i j k).1
theorem IsTotallySkewSymm.swap_right {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i j k : Fin N) : entry Ψ i j k = -entry Ψ i k j := (h i j k).2
theorem IsTotallySkewSymm.swap_outer {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i j k : Fin N) : entry Ψ i j k = -entry Ψ k j i := by
  rw [h.swap_left i j k, h.swap_right j i k, h.swap_left j k i]; ring
theorem IsTotallySkewSymm.cyclic {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i j k : Fin N) : entry Ψ j k i = entry Ψ i j k := by
  rw [h.swap_left j k i, h.swap_outer k j i]; ring

private lemma eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num)

theorem IsTotallySkewSymm.eq_zero_of_eq_left {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i k : Fin N) : entry Ψ i i k = 0 :=
  eq_zero_of_eq_neg (h.swap_left i i k)
theorem IsTotallySkewSymm.eq_zero_of_eq_right {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i j : Fin N) : entry Ψ i j j = 0 :=
  eq_zero_of_eq_neg (h.swap_right i j j)
theorem IsTotallySkewSymm.eq_zero_of_eq_outer {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) (i j : Fin N) : entry Ψ i j i = 0 :=
  eq_zero_of_eq_neg (h.swap_outer i j i)

/-- Every totally skew-symmetric hypermatrix satisfies the ternary Pauli principle. -/
theorem IsTotallySkewSymm.isTernaryPauli {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) : IsTernaryPauli Ψ := by
  intro i j k; rw [h.swap_left j i k, h.swap_left k j i, h.swap_left i k j]; ring

theorem isTotallySkewSymm_zero {N : ℕ} :
    IsTotallySkewSymm (0 : Hypermatrix 3 (Fin N) ℂ) := fun _ _ _ ↦ by simp
theorem IsTotallySkewSymm.add {N : ℕ} {Ψ Φ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsTotallySkewSymm Ψ) (hΦ : IsTotallySkewSymm Φ) : IsTotallySkewSymm (Ψ + Φ) :=
  fun i j k ↦ ⟨by simp only [entry_add]; rw [hΨ.swap_left, hΦ.swap_left]; ring,
    by simp only [entry_add]; rw [hΨ.swap_right, hΦ.swap_right]; ring⟩
theorem IsTotallySkewSymm.smul {N : ℕ} (c : ℂ) {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsTotallySkewSymm Ψ) : IsTotallySkewSymm (c • Ψ) := fun i j k ↦
  ⟨by simp only [entry_smul, smul_eq_mul]; rw [hΨ.swap_left]; ring,
   by simp only [entry_smul, smul_eq_mul]; rw [hΨ.swap_right]; ring⟩

/-- A third-order hypermatrix is traceless if all three contractions over pairs of indices
vanish. -/
def IsTraceless {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) : Prop :=
  (∀ k, ∑ i, entry Ψ i i k = 0) ∧
    (∀ j, ∑ i, entry Ψ i j i = 0) ∧
    (∀ i, ∑ j, entry Ψ i j j = 0)

theorem isTraceless_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTraceless Ψ = ((∀ k, ∑ i, entry Ψ i i k = 0) ∧
      (∀ j, ∑ i, entry Ψ i j i = 0) ∧ (∀ i, ∑ j, entry Ψ i j j = 0)) := rfl

@[simp, grind =] theorem isTraceless_iff {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsTraceless Ψ ↔ (∀ k, ∑ i, entry Ψ i i k = 0) ∧
      (∀ j, ∑ i, entry Ψ i j i = 0) ∧ (∀ i, ∑ j, entry Ψ i j j = 0) := Iff.rfl

theorem isTraceless_zero {N : ℕ} : IsTraceless (0 : Hypermatrix 3 (Fin N) ℂ) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
theorem IsTraceless.add {N : ℕ} {Ψ Φ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsTraceless Ψ) (hΦ : IsTraceless Φ) : IsTraceless (Ψ + Φ) := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
    simp [Finset.sum_add_distrib, hΨ.1, hΨ.2.1, hΨ.2.2, hΦ.1, hΦ.2.1, hΦ.2.2]
theorem IsTraceless.smul {N : ℕ} (c : ℂ) {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsTraceless Ψ) : IsTraceless (c • Ψ) := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
    simp [← Finset.mul_sum, hΨ.1, hΨ.2.1, hΨ.2.2]

/-- Every totally skew-symmetric hypermatrix is traceless over every pair of indices. -/
theorem IsTotallySkewSymm.isTraceless {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsTotallySkewSymm Ψ) : IsTraceless Ψ :=
  ⟨fun k ↦ by simp [h.eq_zero_of_eq_left], fun j ↦ by simp [h.eq_zero_of_eq_outer],
    fun i ↦ by simp [h.eq_zero_of_eq_right]⟩

/-- A hypermatrix has vanishing cyclic sum when $Ψ_{ijk} + Ψ_{jki} + Ψ_{kij} = 0$ identically. -/
def IsCyclicSumZero {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) : Prop :=
  ∀ i j k, entry Ψ i j k + entry Ψ j k i + entry Ψ k i j = 0

theorem isCyclicSumZero_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsCyclicSumZero Ψ = ∀ i j k, entry Ψ i j k + entry Ψ j k i + entry Ψ k i j = 0 := rfl
@[simp, grind =] theorem isCyclicSumZero_iff {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsCyclicSumZero Ψ ↔ ∀ i j k, entry Ψ i j k + entry Ψ j k i + entry Ψ k i j = 0 := Iff.rfl

theorem isCyclicSumZero_zero {N : ℕ} :
    IsCyclicSumZero (0 : Hypermatrix 3 (Fin N) ℂ) := fun _ _ _ ↦ by simp
theorem IsCyclicSumZero.add {N : ℕ} {Ψ Φ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsCyclicSumZero Ψ) (hΦ : IsCyclicSumZero Φ) : IsCyclicSumZero (Ψ + Φ) :=
  fun i j k ↦ by have h1 := hΨ i j k; have h2 := hΦ i j k; simp; linear_combination h1 + h2
theorem IsCyclicSumZero.smul {N : ℕ} (c : ℂ) {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsCyclicSumZero Ψ) : IsCyclicSumZero (c • Ψ) :=
  fun i j k ↦ by have h := hΨ i j k; simp; linear_combination c * h

/-- Every cyclic-sum-zero hypermatrix satisfies the ternary Pauli principle. -/
theorem IsCyclicSumZero.isTernaryPauli {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsCyclicSumZero Ψ) : IsTernaryPauli Ψ := by
  intro i j k; have h1 := h i j k; have h2 := h j i k; linear_combination h1 + h2

/-- A hypermatrix is $q$-cyclic when $Ψ_{ijk} = q\, Ψ_{jki}$ for all indices. -/
def IsQCyclic {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) : Prop :=
  ∀ i j k, entry Ψ i j k = qRoot * entry Ψ j k i

theorem isQCyclic_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsQCyclic Ψ = ∀ i j k, entry Ψ i j k = qRoot * entry Ψ j k i := rfl
@[simp, grind =] theorem isQCyclic_iff {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsQCyclic Ψ ↔ ∀ i j k, entry Ψ i j k = qRoot * entry Ψ j k i := Iff.rfl

theorem isQCyclic_zero {N : ℕ} : IsQCyclic (0 : Hypermatrix 3 (Fin N) ℂ) := fun _ _ _ ↦ by simp
theorem IsQCyclic.add {N : ℕ} {Ψ Φ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsQCyclic Ψ) (hΦ : IsQCyclic Φ) : IsQCyclic (Ψ + Φ) :=
  fun i j k ↦ by simp only [entry_add]; rw [hΨ i j k, hΦ i j k]; ring
theorem IsQCyclic.smul {N : ℕ} (c : ℂ) {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsQCyclic Ψ) : IsQCyclic (c • Ψ) :=
  fun i j k ↦ by simp only [entry_smul, smul_eq_mul]; rw [hΨ i j k]; ring

/-- A hypermatrix is $\bar q$-cyclic when $Ψ_{ijk} = \bar q\, Ψ_{jki}$ for all indices. -/
def IsQConjCyclic {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) : Prop :=
  ∀ i j k, entry Ψ i j k = qConj * entry Ψ j k i

theorem isQConjCyclic_def {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsQConjCyclic Ψ = ∀ i j k, entry Ψ i j k = qConj * entry Ψ j k i := rfl
@[simp, grind =] theorem isQConjCyclic_iff {N : ℕ} (Ψ : Hypermatrix 3 (Fin N) ℂ) :
    IsQConjCyclic Ψ ↔ ∀ i j k, entry Ψ i j k = qConj * entry Ψ j k i := Iff.rfl

theorem isQConjCyclic_zero {N : ℕ} :
    IsQConjCyclic (0 : Hypermatrix 3 (Fin N) ℂ) := fun _ _ _ ↦ by simp
theorem IsQConjCyclic.add {N : ℕ} {Ψ Φ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsQConjCyclic Ψ) (hΦ : IsQConjCyclic Φ) : IsQConjCyclic (Ψ + Φ) :=
  fun i j k ↦ by simp only [entry_add]; rw [hΨ i j k, hΦ i j k]; ring
theorem IsQConjCyclic.smul {N : ℕ} (c : ℂ) {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (hΨ : IsQConjCyclic Ψ) : IsQConjCyclic (c • Ψ) :=
  fun i j k ↦ by simp only [entry_smul, smul_eq_mul]; rw [hΨ i j k]; ring

/-- Every $q$-cyclic hypermatrix satisfies the cyclic-sum-zero condition. -/
theorem IsQCyclic.isCyclicSumZero {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsQCyclic Ψ) : IsCyclicSumZero Ψ := by
  intro i j k; rw [h i j k, h j k i]
  have hsq : qRoot * (qRoot * entry Ψ k i j) + qRoot * entry Ψ k i j + entry Ψ k i j =
      (1 + qRoot + qConj) * entry Ψ k i j := by rw [← qRoot_sq_eq_qConj]; ring
  rw [hsq, one_add_qRoot_add_qConj, zero_mul]

/-- Every $\bar q$-cyclic hypermatrix satisfies the cyclic-sum-zero condition. -/
theorem IsQConjCyclic.isCyclicSumZero {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsQConjCyclic Ψ) : IsCyclicSumZero Ψ := by
  intro i j k; rw [h i j k, h j k i]
  have hsq : qConj * (qConj * entry Ψ k i j) + qConj * entry Ψ k i j + entry Ψ k i j =
      (1 + qRoot + qConj) * entry Ψ k i j := by rw [← qConj_sq_eq_qRoot]; ring
  rw [hsq, one_add_qRoot_add_qConj, zero_mul]

/-- Every $q$-cyclic hypermatrix satisfies the ternary Pauli principle. -/
theorem IsQCyclic.isTernaryPauli {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsQCyclic Ψ) : IsTernaryPauli Ψ := h.isCyclicSumZero.isTernaryPauli

/-- Every $\bar q$-cyclic hypermatrix satisfies the ternary Pauli principle. -/
theorem IsQConjCyclic.isTernaryPauli {N : ℕ} {Ψ : Hypermatrix 3 (Fin N) ℂ}
    (h : IsQConjCyclic Ψ) : IsTernaryPauli Ψ := h.isCyclicSumZero.isTernaryPauli

/-- Explicit $q$-cyclic witness on $\mathbb{C}^3$ supported on the cyclic orbit of `(0, 0, 1)`. -/
noncomputable def qCyclicWitness : T3 := fun m ↦
  match (m 0).val, (m 1).val, (m 2).val with
  | 0, 0, 1 => 1
  | 0, 1, 0 => qConj
  | 1, 0, 0 => qRoot
  | _, _, _ => 0

theorem qCyclicWitness_isQCyclic : IsQCyclic qCyclicWitness := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [entry_def, qCyclicWitness, ← pow_two]

theorem qCyclicWitness_entry_001 : entry qCyclicWitness 0 0 1 = 1 := rfl

theorem qCyclicWitness_not_isTraceless : ¬ IsTraceless qCyclicWitness := by
  intro h; have hsum := h.1 1; simp [Fin.sum_univ_three, entry_def, qCyclicWitness] at hsum

/-- A $q$-cyclic hypermatrix can be nonzero with two equal indices and need not be traceless. -/
theorem exists_isQCyclic_nonTraceless :
    ∃ Ψ : T3, IsQCyclic Ψ ∧ entry Ψ 0 0 1 ≠ 0 ∧ ¬ IsTraceless Ψ :=
  ⟨qCyclicWitness, qCyclicWitness_isQCyclic, by simp [qCyclicWitness_entry_001],
    qCyclicWitness_not_isTraceless⟩

end TernaryPauli

/-! ### 4. Slice Matrices and $\mathrm{SO}(3)$ Tensor Representation -/

section SlicesAndRep

/-- First-direction matrix slice $T^{(1)}_i = (T_{ijk})_{j,k}$ of a hypermatrix `T : T3`. -/
def sliceI (T : T3) (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j k ↦ entry T i j k
/-- Second-direction matrix slice $T^{(2)}_j = (T_{ijk})_{i,k}$ of a hypermatrix `T : T3`. -/
def sliceJ (T : T3) (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k ↦ entry T i j k
/-- Third-direction matrix slice $T^{(3)}_k = (T_{ijk})_{i,j}$ of a hypermatrix `T : T3`. -/
def sliceK (T : T3) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ entry T i j k

theorem sliceI_def (T : T3) (i : Fin 3) : sliceI T i = Matrix.of fun j k ↦ entry T i j k := rfl
theorem sliceJ_def (T : T3) (j : Fin 3) : sliceJ T j = Matrix.of fun i k ↦ entry T i j k := rfl
theorem sliceK_def (T : T3) (k : Fin 3) : sliceK T k = Matrix.of fun i j ↦ entry T i j k := rfl

@[simp, grind =] theorem sliceI_apply (T : T3) (i j k : Fin 3) :
    (sliceI T i) j k = entry T i j k := rfl
@[simp, grind =] theorem sliceJ_apply (T : T3) (j i k : Fin 3) :
    (sliceJ T j) i k = entry T i j k := rfl
@[simp, grind =] theorem sliceK_apply (T : T3) (k i j : Fin 3) :
    (sliceK T k) i j = entry T i j k := rfl

/-- Column-composition transpose relation between `sliceK` and `sliceI`. -/
theorem sliceK_eq_transpose_colMatrices (T : T3) (k r s : Fin 3) :
    (sliceK T k) r s = (sliceI T r) s k := rfl

/-- Matrix form of `sliceK_eq_transpose_colMatrices`. -/
theorem sliceK_eq_transpose_of_colMatrices (T : T3) (k : Fin 3) :
    sliceK T k = (Matrix.of fun s r ↦ (sliceI T r) s k)ᵀ := by ext r s; rfl

private lemma sum_mul_sum {α R : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (a b : α → R) : (∑ i, a i) * (∑ j, b j) = ∑ i, ∑ j, a i * b j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..

private lemma prod3_sum {α R : Type*} [Fintype α] [Semiring R] (f₀ f₁ f₂ : α → R) :
    (∑ a, f₀ a) * (∑ b, f₁ b) * (∑ c, f₂ c) = ∑ a, ∑ b, ∑ c, f₀ a * f₁ b * f₂ c := by
  rw [sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..

private lemma sum3_swap_outer {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → α → α → α → α → α → M) :
    (∑ p, ∑ r, ∑ s, ∑ i, ∑ j, ∑ k, f p r s i j k) =
      ∑ i, ∑ j, ∑ k, ∑ p, ∑ r, ∑ s, f p r s i j k := by
  have hL : (∑ p, ∑ r, ∑ s, ∑ i, ∑ j, ∑ k, f p r s i j k) =
      ∑ a : Fin 3 → α, ∑ b : Fin 3 → α, f (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
    rw [sum_triIdx]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_triIdx]; rfl
  have hR : (∑ i, ∑ j, ∑ k, ∑ p, ∑ r, ∑ s, f p r s i j k) =
      ∑ b : Fin 3 → α, ∑ a : Fin 3 → α, f (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
    rw [sum_triIdx]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_triIdx]; rfl
  rw [hL, hR, Finset.sum_comm]

/-- The covariant third-order tensor representation of $\mathrm{SO}(3)$ on `T3`. -/
noncomputable def so3TensorRep : Representation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ) T3 where
  toFun g :=
    { toFun := fun T m ↦
        ∑ i, ∑ j, ∑ k, ((g : Matrix (Fin 3) (Fin 3) ℝ) (m 0) i : ℂ) *
          ((g : Matrix (Fin 3) (Fin 3) ℝ) (m 1) j : ℂ) *
          ((g : Matrix (Fin 3) (Fin 3) ℝ) (m 2) k : ℂ) * entry T i j k
      map_add' := fun T U ↦ by
        funext m; simp only [Pi.add_apply, entry_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by
        funext m; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, entry_smul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_one' := by
    apply LinearMap.ext; intro T; funext m
    simp only [LinearMap.coe_mk, AddHom.coe_mk, OneMemClass.coe_one, Matrix.one_apply]
    rw [Finset.sum_eq_single (m 0)]
    · rw [Finset.sum_eq_single (m 1)]
      · rw [Finset.sum_eq_single (m 2)]
        · simp [entry_def]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h2; exact absurd (Finset.mem_univ (m 2)) h2
      · intro j _ hj; simp [Ne.symm hj]
      · intro h1; exact absurd (Finset.mem_univ (m 1)) h1
    · intro i _ hi; simp [Ne.symm hi]
    · intro h0; exact absurd (Finset.mem_univ (m 0)) h0
  map_mul' := fun g₁ g₂ ↦ by
    apply LinearMap.ext; intro T; funext m
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    let M₁ : Fin 3 → Fin 3 → ℝ := g₁.1
    let M₂ : Fin 3 → Fin 3 → ℝ := g₂.1
    have hmul : ∀ a b, (((g₁ * g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) a b : ℂ) = ∑ l, (M₁ a l : ℂ) * (M₂ l b : ℂ) := fun a b ↦ by
      change (((g₁.1 * g₂.1) a b : ℝ) : ℂ) = _; simp [Matrix.mul_apply, M₁, M₂]
    simp_rw [hmul, entry_def]
    change ∑ i, ∑ j, ∑ k,
        (∑ l₀, (M₁ (m 0) l₀ : ℂ) * (M₂ l₀ i : ℂ)) *
          (∑ l₁, (M₁ (m 1) l₁ : ℂ) * (M₂ l₁ j : ℂ)) *
          (∑ l₂, (M₁ (m 2) l₂ : ℂ) * (M₂ l₂ k : ℂ)) * T (triIdx i j k) =
      ∑ l₀, ∑ l₁, ∑ l₂, (M₁ (m 0) l₀ : ℂ) * (M₁ (m 1) l₁ : ℂ) * (M₁ (m 2) l₂ : ℂ) *
        (∑ i, ∑ j, ∑ k, (M₂ l₀ i : ℂ) * (M₂ l₁ j : ℂ) * (M₂ l₂ k : ℂ) * T (triIdx i j k))
    simp_rw [prod3_sum, Finset.sum_mul]; rw [sum3_swap_outer]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem so3TensorRep_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3)
    (p r s : Fin 3) :
    (so3TensorRep g T) (triIdx p r s) =
      ∑ i, ∑ j, ∑ k, ((g : Matrix (Fin 3) (Fin 3) ℝ) p i : ℂ) *
        ((g : Matrix (Fin 3) (Fin 3) ℝ) r j : ℂ) *
        ((g : Matrix (Fin 3) (Fin 3) ℝ) s k : ℂ) * entry T i j k := rfl

@[simp] theorem so3TensorRep_entry (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3)
    (p r s : Fin 3) :
    entry (so3TensorRep g T) p r s =
      ∑ i, ∑ j, ∑ k, ((g : Matrix (Fin 3) (Fin 3) ℝ) p i : ℂ) *
        ((g : Matrix (Fin 3) (Fin 3) ℝ) r j : ℂ) *
        ((g : Matrix (Fin 3) (Fin 3) ℝ) s k : ℂ) * entry T i j k := rfl

theorem so3TensorRep_one (T : T3) :
    so3TensorRep (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) T = T := by simp
theorem so3TensorRep_mul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    so3TensorRep (g₁ * g₂) T = so3TensorRep g₁ (so3TensorRep g₂ T) := by simp [map_mul]
theorem so3TensorRep_inv (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    so3TensorRep g⁻¹ (so3TensorRep g T) = T := Representation.inv_self_apply so3TensorRep g T

end SlicesAndRep

/-! ### 5. Invariants and Hermitian Metric -/

section Invariants

/-- Three-dimensional Levi-Civita symbol $\varepsilon \in \mathfrak{T}^3$ with
$\varepsilon_{012} = 1$. -/
def leviCivita : T3 := fun m ↦
  match (m 0).val, (m 1).val, (m 2).val with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

theorem leviCivita_def (m : Fin 3 → Fin 3) :
    leviCivita m = match (m 0).val, (m 1).val, (m 2).val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 := rfl

@[simp] theorem leviCivita_012 : entry leviCivita 0 1 2 = 1 := rfl
@[simp] theorem leviCivita_120 : entry leviCivita 1 2 0 = 1 := rfl
@[simp] theorem leviCivita_201 : entry leviCivita 2 0 1 = 1 := rfl
@[simp] theorem leviCivita_021 : entry leviCivita 0 2 1 = -1 := rfl
@[simp] theorem leviCivita_210 : entry leviCivita 2 1 0 = -1 := rfl
@[simp] theorem leviCivita_102 : entry leviCivita 1 0 2 = -1 := rfl

theorem leviCivita_isTotallySkewSymm : IsTotallySkewSymm leviCivita := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [entry_def, leviCivita]

theorem leviCivita_cyclic (i j k : Fin 3) :
    entry leviCivita j k i = entry leviCivita i j k :=
  leviCivita_isTotallySkewSymm.cyclic i j k

/-- The Levi-Civita symbol is totally skew-symmetric, while its cyclic sum at `(0, 1, 2)` is
nonzero. -/
theorem exists_isTotallySkewSymm_cyclic_sum_ne_zero :
    ∃ Ψ : T3, IsTotallySkewSymm Ψ ∧
      entry Ψ 0 1 2 + entry Ψ 1 2 0 + entry Ψ 2 0 1 ≠ 0 :=
  ⟨leviCivita, leviCivita_isTotallySkewSymm, by norm_num⟩

private lemma sum_leviCivita_mul_fun (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    ∑ p, ∑ r, ∑ s, entry leviCivita p r s * f p r s =
      f 0 1 2 + f 1 2 0 + f 2 0 1 - f 0 2 1 - f 2 1 0 - f 1 0 2 := by
  simp [Fin.sum_univ_three, entry_def, leviCivita]; ring

private lemma sum_leviCivita_mul_matrix (M : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :
    ∑ p, ∑ r, ∑ s, entry leviCivita p r s * (M p i : ℂ) * (M r j : ℂ) * (M s k : ℂ) =
      entry leviCivita i j k * (M.det : ℂ) := by
  have hrew :
      ∑ p, ∑ r, ∑ s, entry leviCivita p r s * (M p i : ℂ) * (M r j : ℂ) * (M s k : ℂ) =
        ∑ p, ∑ r, ∑ s, entry leviCivita p r s * ((M p i : ℂ) * (M r j : ℂ) * (M s k : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_leviCivita_mul_fun]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.det_fin_three, entry_def, leviCivita] <;> ring

/-- Linear $\mathrm{SO}(3)$-invariant $I(T) = \varepsilon_{ijk} T_{ijk}$. -/
def linInv (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry leviCivita i j k * entry T i j k

theorem linInv_def (T : T3) :
    linInv T = ∑ i, ∑ j, ∑ k, entry leviCivita i j k * entry T i j k := rfl

theorem linInv_add (T U : T3) : linInv (T + U) = linInv T + linInv U := by
  simp only [linInv_def, entry_add, mul_add, Finset.sum_add_distrib]

theorem linInv_smul (c : ℂ) (T : T3) : linInv (c • T) = c * linInv T := by
  simp only [linInv_def, entry_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linInv_leviCivita : linInv leviCivita = 6 := by
  rw [linInv_def, sum_leviCivita_mul_fun]; norm_num

/-- Invariance of `linInv` under the $\mathrm{SO}(3)$ tensor representation `so3TensorRep`. -/
theorem linInv_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    linInv (so3TensorRep g T) = linInv T := by
  have hdet : (g.1.det : ℂ) = 1 := by
    exact_mod_cast (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
  rw [linInv_def]; simp_rw [so3TensorRep_entry, Finset.mul_sum]; rw [sum3_swap_outer]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : ∑ p, ∑ r, ∑ s, entry leviCivita p r s * ((g.1 p i : ℂ) * (g.1 r j : ℂ) *
        (g.1 s k : ℂ) * entry T i j k) =
      (∑ p, ∑ r, ∑ s, entry leviCivita p r s * (g.1 p i : ℂ) * (g.1 r j : ℂ) *
        (g.1 s k : ℂ)) * entry T i j k := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ p, ∑ r, ∑ s, entry leviCivita p r s * ((g.1 p i : ℂ) * (g.1 r j : ℂ) *
    (g.1 s k : ℂ) * entry T i j k)) = entry leviCivita i j k * entry T i j k
  rw [hcol, sum_leviCivita_mul_matrix, hdet, mul_one]

/-! #### Orthogonal Contraction Infrastructure & Subspace Equivariance -/

private lemma sum_so3_col_orth (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    ∑ p, (g.1 p i : ℂ) * (g.1 p j : ℂ) = if i = j then 1 else 0 := by
  have horth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) horth
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
  simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using
    congrArg (Complex.ofReal : ℝ → ℂ) hij

private lemma sum_so3_contract (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (f : Fin 3 → Fin 3 → ℂ) :
    ∑ p, ∑ i, ∑ j, (g.1 p i : ℂ) * (g.1 p j : ℂ) * f i j = ∑ i, f i i := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have hinner : ∀ j, (∑ p, (g.1 p i : ℂ) * (g.1 p j : ℂ) * f i j) =
      (if i = j then (1 : ℂ) else 0) * f i j := fun j ↦ by
    rw [← Finset.sum_mul, sum_so3_col_orth]
  simp_rw [hinner]; simp

private def fullPair (T U : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * entry U i j k
private def permTensor (σ : Equiv.Perm (Fin 3)) (T : T3) : T3 := fun m ↦ T (m ∘ σ)
private def conjTensor (T : T3) : T3 := fun m ↦ starRingEnd ℂ (T m)

@[simp] private lemma conjTensor_entry (T : T3) (i j k : Fin 3) :
    entry (conjTensor T) i j k = starRingEnd ℂ (entry T i j k) := rfl

@[simp] private lemma permTensor_entry (σ : Equiv.Perm (Fin 3)) (T : T3) (i j k : Fin 3) :
    entry (permTensor σ T) i j k =
      entry T (triIdx i j k (σ 0)) (triIdx i j k (σ 1)) (triIdx i j k (σ 2)) := by
  simp only [entry_def, permTensor]; congr 1; funext t; fin_cases t <;> rfl

private lemma so3TensorRep_conjTensor (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    so3TensorRep g (conjTensor T) = conjTensor (so3TensorRep g T) := by
  apply hypermatrix3_ext; intro p r s; simp [so3TensorRep_entry, conjTensor_entry]

private def permFunEquiv (σ : Equiv.Perm (Fin 3)) : (Fin 3 → Fin 3) ≃ (Fin 3 → Fin 3) where
  toFun m := m ∘ σ
  invFun m := m ∘ σ.symm
  left_inv m := funext fun _ ↦ by simp
  right_inv m := funext fun _ ↦ by simp

private lemma sum_prod3_entry (M : Fin 3 → Fin 3 → ℝ) (i₀ i₁ i₂ : Fin 3) (T : T3) :
    ∑ i, ∑ j, ∑ k, (M i₀ i : ℂ) * (M i₁ j : ℂ) * (M i₂ k : ℂ) * entry T i j k =
      ∑ m : Fin 3 → Fin 3, (∏ t : Fin 3, (M (triIdx i₀ i₁ i₂ t) (m t) : ℂ)) * T m := by
  rw [sum_triIdx]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  simp [Fin.prod_univ_three, entry_def]

private lemma so3TensorRep_permTensor (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) (T : T3) :
    so3TensorRep g (permTensor σ T) = permTensor σ (so3TensorRep g T) := by
  apply hypermatrix3_ext; intro p r s
  rw [so3TensorRep_entry, permTensor_entry, so3TensorRep_entry]
  let idx := triIdx p r s
  have h1 := sum_prod3_entry g.1 p r s (permTensor σ T)
  have h2 := sum_prod3_entry g.1 (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) T
  have hidx1 : (fun t ↦ triIdx p r s t) = idx := rfl
  have hidx2 : (fun t ↦ triIdx (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) t) = fun t ↦ idx (σ t) := by
    funext t; fin_cases t <;> rfl
  change ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
      entry (permTensor σ T) i j k =
    ∑ i, ∑ j, ∑ k, (g.1 (idx (σ 0)) i : ℂ) * (g.1 (idx (σ 1)) j : ℂ) *
      (g.1 (idx (σ 2)) k : ℂ) * entry T i j k
  rw [h1, h2]
  simp_rw [hidx1, hidx2]
  conv_rhs => rw [← Equiv.sum_comp (permFunEquiv σ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpe : (∏ t : Fin 3, (g.1 (idx t) (m t) : ℂ)) =
      ∏ t : Fin 3, (g.1 (idx (σ t)) (m (σ t)) : ℂ) :=
    (Fintype.prod_equiv σ (fun t ↦ (g.1 (idx (σ t)) (m (σ t)) : ℂ))
      (fun t ↦ (g.1 (idx t) (m t) : ℂ)) (fun _ ↦ rfl)).symm
  simp only [permFunEquiv, Equiv.coe_fn_mk, permTensor]; rw [hpe]; rfl

private lemma fullPair_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T U : T3) :
    fullPair (so3TensorRep g T) (so3TensorRep g U) = fullPair T U := by
  rw [fullPair]; simp_rw [so3TensorRep_entry, Finset.sum_mul, Finset.mul_sum]
  have hp : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 3,
      ∑ p, ∑ r, ∑ s, (g.1 p i₁ : ℂ) * (g.1 r j₁ : ℂ) * (g.1 s k₁ : ℂ) * entry T i₁ j₁ k₁ *
        ((g.1 p i₂ : ℂ) * (g.1 r j₂ : ℂ) * (g.1 s k₂ : ℂ) * entry U i₂ j₂ k₂) =
      ((if i₁ = i₂ then (1 : ℂ) else 0) * (if j₁ = j₂ then (1 : ℂ) else 0) *
        (if k₁ = k₂ then (1 : ℂ) else 0)) * (entry T i₁ j₁ k₁ * entry U i₂ j₂ k₂) := by
    intro i₁ j₁ k₁ i₂ j₂ k₂
    calc ∑ p, ∑ r, ∑ s, (g.1 p i₁ : ℂ) * (g.1 r j₁ : ℂ) * (g.1 s k₁ : ℂ) * entry T i₁ j₁ k₁ *
          ((g.1 p i₂ : ℂ) * (g.1 r j₂ : ℂ) * (g.1 s k₂ : ℂ) * entry U i₂ j₂ k₂)
        = (∑ p, (g.1 p i₁ : ℂ) * (g.1 p i₂ : ℂ)) * ((∑ r, (g.1 r j₁ : ℂ) * (g.1 r j₂ : ℂ)) *
            ((∑ s, (g.1 s k₁ : ℂ) * (g.1 s k₂ : ℂ)) * (entry T i₁ j₁ k₁ * entry U i₂ j₂ k₂))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [sum_so3_col_orth g i₁ i₂, sum_so3_col_orth g j₁ j₂, sum_so3_col_orth g k₁ k₂]; ring
  change (∑ p, ∑ r, ∑ s, ∑ i₁, ∑ j₁, ∑ k₁, ∑ i₂, ∑ j₂, ∑ k₂,
      (g.1 p i₁ : ℂ) * (g.1 r j₁ : ℂ) * (g.1 s k₁ : ℂ) * entry T i₁ j₁ k₁ *
        ((g.1 p i₂ : ℂ) * (g.1 r j₂ : ℂ) * (g.1 s k₂ : ℂ) * entry U i₂ j₂ k₂)) = fullPair T U
  rw [sum3_swap_outer]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [sum3_swap_outer]; simp_rw [hp i₁ j₁ k₁]; simp

private def traceVec01 (T : T3) (k : Fin 3) : ℂ := ∑ i, entry T i i k
private def traceVec02 (T : T3) (j : Fin 3) : ℂ := ∑ i, entry T i j i
private def traceVec12 (T : T3) (i : Fin 3) : ℂ := ∑ j, entry T i j j

private lemma traceVec01_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : T3) (p : Fin 3) :
    traceVec01 (so3TensorRep g T) p = ∑ k, (g.1 p k : ℂ) * traceVec01 T k := by
  rw [traceVec01]; simp_rw [so3TensorRep_entry]
  have hrew : ∑ r, ∑ i, ∑ j, ∑ k,
      (g.1 r i : ℂ) * (g.1 r j : ℂ) * (g.1 p k : ℂ) * entry T i j k =
      ∑ r, ∑ i, ∑ j, (g.1 r i : ℂ) * (g.1 r j : ℂ) *
        (∑ k, (g.1 p k : ℂ) * entry T i j k) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ r, ∑ i, ∑ j, ∑ k, (g.1 r i : ℂ) * (g.1 r j : ℂ) * (g.1 p k : ℂ) *
    entry T i j k) = _
  rw [hrew, sum_so3_contract g (fun i j ↦ ∑ k, (g.1 p k : ℂ) * entry T i j k), Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [traceVec01, Finset.mul_sum]

private lemma traceVec02_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : T3) (p : Fin 3) :
    traceVec02 (so3TensorRep g T) p = ∑ j, (g.1 p j : ℂ) * traceVec02 T j := by
  rw [traceVec02]; simp_rw [so3TensorRep_entry]
  have hrew : ∑ r, ∑ i, ∑ j, ∑ k,
      (g.1 r i : ℂ) * (g.1 p j : ℂ) * (g.1 r k : ℂ) * entry T i j k =
      ∑ r, ∑ i, ∑ k, (g.1 r i : ℂ) * (g.1 r k : ℂ) *
        (∑ j, (g.1 p j : ℂ) * entry T i j k) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ r, ∑ i, ∑ j, ∑ k, (g.1 r i : ℂ) * (g.1 p j : ℂ) * (g.1 r k : ℂ) *
    entry T i j k) = _
  rw [hrew, sum_so3_contract g (fun i k ↦ ∑ j, (g.1 p j : ℂ) * entry T i j k), Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [traceVec02, Finset.mul_sum]

private lemma traceVec12_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : T3) (p : Fin 3) :
    traceVec12 (so3TensorRep g T) p = ∑ i, (g.1 p i : ℂ) * traceVec12 T i := by
  rw [traceVec12]; simp_rw [so3TensorRep_entry]
  have hrew : ∑ r, ∑ i, ∑ j, ∑ k,
      (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 r k : ℂ) * entry T i j k =
      ∑ r, ∑ j, ∑ k, (g.1 r j : ℂ) * (g.1 r k : ℂ) *
        (∑ i, (g.1 p i : ℂ) * entry T i j k) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ r, ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 r k : ℂ) *
    entry T i j k) = _
  rw [hrew, sum_so3_contract g (fun j k ↦ ∑ i, (g.1 p i : ℂ) * entry T i j k), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [traceVec12, Finset.mul_sum]

private def vecDot (u v : Fin 3 → ℂ) : ℂ := ∑ k, u k * v k
private def conjVec (u : Fin 3 → ℂ) : Fin 3 → ℂ := fun k ↦ starRingEnd ℂ (u k)

private lemma vecDot_so3_invariant (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {u u' v v' : Fin 3 → ℂ}
    (hu : ∀ p, u' p = ∑ i, (g.1 p i : ℂ) * u i)
    (hv : ∀ p, v' p = ∑ j, (g.1 p j : ℂ) * v j) : vecDot u' v' = vecDot u v := by
  simp only [vecDot, hu, hv]
  have hrew : ∑ p, (∑ i, (g.1 p i : ℂ) * u i) * (∑ j, (g.1 p j : ℂ) * v j) =
      ∑ p, ∑ i, ∑ j, (g.1 p i : ℂ) * (g.1 p j : ℂ) * (u i * v j) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_so3_contract g (fun i j ↦ u i * v j)]

private lemma conjVec_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {u u' : Fin 3 → ℂ} (hu : ∀ p, u' p = ∑ i, (g.1 p i : ℂ) * u i) (p : Fin 3) :
    conjVec u' p = ∑ i, (g.1 p i : ℂ) * conjVec u i := by simp [conjVec, hu p]

private def cycLeft : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
private def cycRight : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2

private lemma cycLeft_apply : cycLeft 0 = 1 ∧ cycLeft 1 = 2 ∧ cycLeft 2 = 0 := by decide
private lemma cycRight_apply : cycRight 0 = 2 ∧ cycRight 1 = 0 ∧ cycRight 2 = 1 := by decide
private lemma swap01_apply : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
    Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
private lemma swap12_apply : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
    Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
private lemma swap02_apply : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
    Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide

theorem IsTotallySkewSymm.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsTotallySkewSymm T) : IsTotallySkewSymm (so3TensorRep g T) := by
  have h1 : T = -permTensor (Equiv.swap 0 1) T := hypermatrix3_ext fun i j k ↦ by
    rw [entry_neg, permTensor_entry, swap01_apply.1, swap01_apply.2.1, swap01_apply.2.2]
    exact hT.swap_left i j k
  have h2 : T = -permTensor (Equiv.swap 1 2) T := hypermatrix3_ext fun i j k ↦ by
    rw [entry_neg, permTensor_entry, swap12_apply.1, swap12_apply.2.1, swap12_apply.2.2]
    exact hT.swap_right i j k
  have hg1 : so3TensorRep g T = -permTensor (Equiv.swap 0 1) (so3TensorRep g T) := by
    conv_lhs => rw [h1, map_neg, so3TensorRep_permTensor]
  have hg2 : so3TensorRep g T = -permTensor (Equiv.swap 1 2) (so3TensorRep g T) := by
    conv_lhs => rw [h2, map_neg, so3TensorRep_permTensor]
  intro i j k; constructor
  · simpa [permTensor_entry, swap01_apply.1, swap01_apply.2.1, swap01_apply.2.2] using
      congrArg (fun X : T3 ↦ entry X i j k) hg1
  · simpa [permTensor_entry, swap12_apply.1, swap12_apply.2.1, swap12_apply.2.2] using
      congrArg (fun X : T3 ↦ entry X i j k) hg2

theorem IsTraceless.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsTraceless T) : IsTraceless (so3TensorRep g T) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · change traceVec01 (so3TensorRep g T) p = 0
    rw [traceVec01_so3TensorRep]; simp [traceVec01, hT.1]
  · change traceVec02 (so3TensorRep g T) p = 0
    rw [traceVec02_so3TensorRep]; simp [traceVec02, hT.2.1]
  · change traceVec12 (so3TensorRep g T) p = 0
    rw [traceVec12_so3TensorRep]; simp [traceVec12, hT.2.2]

theorem IsQCyclic.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsQCyclic T) : IsQCyclic (so3TensorRep g T) := by
  have h : T = qRoot • permTensor cycLeft T := hypermatrix3_ext fun i j k ↦ by
    simp [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2, hT i j k]
  have hg : so3TensorRep g T = qRoot • permTensor cycLeft (so3TensorRep g T) := by
    conv_lhs => rw [h, map_smul, so3TensorRep_permTensor]
  intro i j k
  simpa [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2] using
    congrArg (fun X : T3 ↦ entry X i j k) hg

theorem IsQConjCyclic.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsQConjCyclic T) : IsQConjCyclic (so3TensorRep g T) := by
  have h : T = qConj • permTensor cycLeft T := hypermatrix3_ext fun i j k ↦ by
    simp [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2, hT i j k]
  have hg : so3TensorRep g T = qConj • permTensor cycLeft (so3TensorRep g T) := by
    conv_lhs => rw [h, map_smul, so3TensorRep_permTensor]
  intro i j k
  simpa [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2] using
    congrArg (fun X : T3 ↦ entry X i j k) hg

theorem IsCyclicSumZero.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsCyclicSumZero T) : IsCyclicSumZero (so3TensorRep g T) := by
  have h : T + permTensor cycLeft T + permTensor cycRight T = 0 := hypermatrix3_ext fun i j k ↦ by
    simp [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2,
      cycRight_apply.1, cycRight_apply.2.1, cycRight_apply.2.2, hT i j k]
  have hg : so3TensorRep g T + permTensor cycLeft (so3TensorRep g T) +
      permTensor cycRight (so3TensorRep g T) = 0 := by
    rw [← so3TensorRep_permTensor, ← so3TensorRep_permTensor, ← map_add, ← map_add, h, map_zero]
  intro i j k
  simpa [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2,
    cycRight_apply.1, cycRight_apply.2.1, cycRight_apply.2.2] using
    congrArg (fun X : T3 ↦ entry X i j k) hg

theorem IsTernaryPauli.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsTernaryPauli T) : IsTernaryPauli (so3TensorRep g T) := by
  have h : T + permTensor cycLeft T + permTensor cycRight T +
      permTensor (Equiv.swap 0 2) T + permTensor (Equiv.swap 0 1) T +
      permTensor (Equiv.swap 1 2) T = 0 := hypermatrix3_ext fun i j k ↦ by
    simp [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2,
      cycRight_apply.1, cycRight_apply.2.1, cycRight_apply.2.2, swap02_apply.1, swap02_apply.2.1,
      swap02_apply.2.2, swap01_apply.1, swap01_apply.2.1, swap01_apply.2.2, swap12_apply.1,
      swap12_apply.2.1, swap12_apply.2.2, hT i j k]
  have hg : so3TensorRep g T + permTensor cycLeft (so3TensorRep g T) +
      permTensor cycRight (so3TensorRep g T) + permTensor (Equiv.swap 0 2) (so3TensorRep g T) +
      permTensor (Equiv.swap 0 1) (so3TensorRep g T) +
      permTensor (Equiv.swap 1 2) (so3TensorRep g T) = 0 := by
    rw [← so3TensorRep_permTensor, ← so3TensorRep_permTensor, ← so3TensorRep_permTensor,
      ← so3TensorRep_permTensor, ← so3TensorRep_permTensor, ← map_add, ← map_add, ← map_add,
      ← map_add, ← map_add, h, map_zero]
  intro i j k
  simpa [permTensor_entry, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2,
    cycRight_apply.1, cycRight_apply.2.1, cycRight_apply.2.2, swap02_apply.1, swap02_apply.2.1,
    swap02_apply.2.2, swap01_apply.1, swap01_apply.2.1, swap01_apply.2.2, swap12_apply.1,
    swap12_apply.2.1, swap12_apply.2.2] using congrArg (fun X : T3 ↦ entry X i j k) hg

/-! #### Hermitian Metric -/

/-- The $\mathrm{SO}(3)$-invariant Hermitian inner product $h(T, U) = T_{ijk} \overline{U}_{ijk}$
on `T3`. -/
def hermMetric (T U : T3) : ℂ :=
  ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry U i j k)

theorem hermMetric_def (T U : T3) :
    hermMetric T U = ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry U i j k) := rfl

@[simp] theorem hermMetric_zero_left (U : T3) : hermMetric 0 U = 0 := by simp [hermMetric_def]
@[simp] theorem hermMetric_zero_right (T : T3) : hermMetric T 0 = 0 := by simp [hermMetric_def]

theorem hermMetric_add_left (T₁ T₂ U : T3) :
    hermMetric (T₁ + T₂) U = hermMetric T₁ U + hermMetric T₂ U := by
  simp only [hermMetric_def, entry_add, add_mul, Finset.sum_add_distrib]
theorem hermMetric_add_right (T U₁ U₂ : T3) :
    hermMetric T (U₁ + U₂) = hermMetric T U₁ + hermMetric T U₂ := by
  simp only [hermMetric_def, entry_add, map_add, mul_add, Finset.sum_add_distrib]

theorem hermMetric_smul_left (c : ℂ) (T U : T3) :
    hermMetric (c • T) U = c * hermMetric T U := by
  simp only [hermMetric_def, entry_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
theorem hermMetric_smul_right (c : ℂ) (T U : T3) :
    hermMetric T (c • U) = starRingEnd ℂ c * hermMetric T U := by
  simp only [hermMetric_def, entry_smul, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hermMetric_conj_symm (T U : T3) : starRingEnd ℂ (hermMetric U T) = hermMetric T U := by
  simp only [hermMetric_def, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem hermMetric_self_eq_sum_normSq (T : T3) :
    hermMetric T T = ∑ i, ∑ j, ∑ k, (Complex.normSq (entry T i j k) : ℂ) := by
  simp only [hermMetric_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Complex.mul_conj _

theorem hermMetric_self_im (T : T3) : (hermMetric T T).im = 0 := by
  rw [hermMetric_self_eq_sum_normSq]; simp

theorem hermMetric_self_re_nonneg (T : T3) : 0 ≤ (hermMetric T T).re := by
  rw [hermMetric_self_eq_sum_normSq]; simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem hermMetric_self_eq_zero_iff (T : T3) : hermMetric T T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hre : ∑ i, ∑ j, ∑ k, Complex.normSq (entry T i j k) = 0 := by
      have := congrArg Complex.re h; rw [hermMetric_self_eq_sum_normSq] at this; simpa using this
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _] at hre
    apply hypermatrix3_ext; intro i j k
    have hi := hre i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _] at hi
    have hj := hi j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _] at hj
    exact Complex.normSq_eq_zero.mp (hj k (Finset.mem_univ k))
  · rintro rfl; simp

theorem hermMetric_neg_left (T U : T3) : hermMetric (-T) U = -hermMetric T U := by
  simpa using hermMetric_smul_left (-1) T U
theorem hermMetric_neg_right (T U : T3) : hermMetric T (-U) = -hermMetric T U := by
  simpa using hermMetric_smul_right (-1) T U
theorem hermMetric_sub_left (T₁ T₂ U : T3) :
    hermMetric (T₁ - T₂) U = hermMetric T₁ U - hermMetric T₂ U := by
  rw [sub_eq_add_neg, hermMetric_add_left, hermMetric_neg_left, sub_eq_add_neg]
theorem hermMetric_sub_right (T U₁ U₂ : T3) :
    hermMetric T (U₁ - U₂) = hermMetric T U₁ - hermMetric T U₂ := by
  rw [sub_eq_add_neg, hermMetric_add_right, hermMetric_neg_right, sub_eq_add_neg]

theorem hermMetric_self_pos_iff (T : T3) : 0 < (hermMetric T T).re ↔ T ≠ 0 := by
  constructor
  · intro h h0; rw [h0, hermMetric_zero_left] at h; simp at h
  · intro h
    refine lt_of_le_of_ne (hermMetric_self_re_nonneg T) fun heq ↦ h ?_
    rw [← hermMetric_self_eq_zero_iff]
    exact Complex.ext heq.symm (hermMetric_self_im T)

/-- Invariance of the Hermitian metric `hermMetric` under `so3TensorRep`. -/
theorem hermMetric_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T U : T3) :
    hermMetric (so3TensorRep g T) (so3TensorRep g U) = hermMetric T U := by
  have h1 : hermMetric T U = fullPair T (conjTensor U) := rfl
  have h2 : hermMetric (so3TensorRep g T) (so3TensorRep g U) =
      fullPair (so3TensorRep g T) (conjTensor (so3TensorRep g U)) := rfl
  rw [h2, ← so3TensorRep_conjTensor, fullPair_so3TensorRep, ← h1]

/-! #### Complete List of 22 Quadratic $\mathrm{SO}(3)$-Invariants -/

/-- Quadratic invariant $I_1(T) = T_{ijk} T_{ijk}$. -/
def invI₁ (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * entry T i j k
/-- Quadratic invariant $I_1^\ast(T) = T_{ijk} \overline{T}_{ijk}$. -/
def invI₁Star (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T i j k)
/-- Quadratic invariant $I_2(T) = T_{ijk} T_{ikj}$. -/
def invI₂ (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * entry T i k j
/-- Quadratic invariant $I_2^\ast(T) = T_{ijk} \overline{T}_{ikj}$. -/
def invI₂Star (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T i k j)
/-- Quadratic invariant $I_3(T) = T_{ijk} T_{jik}$. -/
def invI₃ (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * entry T j i k
/-- Quadratic invariant $I_3^\ast(T) = T_{ijk} \overline{T}_{jik}$. -/
def invI₃Star (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T j i k)
/-- Quadratic invariant $I_4(T) = T_{ijk} T_{kji}$. -/
def invI₄ (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * entry T k j i
/-- Quadratic invariant $I_4^\ast(T) = T_{ijk} \overline{T}_{kji}$. -/
def invI₄Star (T : T3) : ℂ := ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T k j i)
/-- Quadratic invariant $I_5(T) = T_{ijk} T_{kij} + T_{ijk} T_{jki}$. -/
def invI₅ (T : T3) : ℂ :=
  ∑ i, ∑ j, ∑ k, entry T i j k * entry T k i j + ∑ i, ∑ j, ∑ k, entry T i j k * entry T j k i
/-- Quadratic invariant $I_5^\ast(T) = T_{ijk} \overline{T}_{kij} + T_{ijk} \overline{T}_{jki}$. -/
def invI₅Star (T : T3) : ℂ :=
  ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T k i j) +
    ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T j k i)
/-- Quadratic invariant $I_6(T) = T_{iik} T_{ppk}$. -/
def invI₆ (T : T3) : ℂ := ∑ i, ∑ p, ∑ k, entry T i i k * entry T p p k
/-- Quadratic invariant $I_6^\ast(T) = T_{iik} \overline{T}_{ppk}$. -/
def invI₆Star (T : T3) : ℂ := ∑ i, ∑ p, ∑ k, entry T i i k * starRingEnd ℂ (entry T p p k)
/-- Quadratic invariant $I_7(T) = T_{iji} T_{pjp}$. -/
def invI₇ (T : T3) : ℂ := ∑ i, ∑ p, ∑ j, entry T i j i * entry T p j p
/-- Quadratic invariant $I_7^\ast(T) = T_{iji} \overline{T}_{pjp}$. -/
def invI₇Star (T : T3) : ℂ := ∑ i, ∑ p, ∑ j, entry T i j i * starRingEnd ℂ (entry T p j p)
/-- Quadratic invariant $I_8(T) = T_{ijj} T_{iqq}$. -/
def invI₈ (T : T3) : ℂ := ∑ i, ∑ j, ∑ q, entry T i j j * entry T i q q
/-- Quadratic invariant $I_8^\ast(T) = T_{ijj} \overline{T}_{iqq}$. -/
def invI₈Star (T : T3) : ℂ := ∑ i, ∑ j, ∑ q, entry T i j j * starRingEnd ℂ (entry T i q q)
/-- Quadratic invariant $I_9(T) = T_{iik} T_{kqq}$. -/
def invI₉ (T : T3) : ℂ := ∑ i, ∑ k, ∑ q, entry T i i k * entry T k q q
/-- Quadratic invariant $I_9^\ast(T) = T_{iik} \overline{T}_{kqq}$. -/
def invI₉Star (T : T3) : ℂ := ∑ i, ∑ k, ∑ q, entry T i i k * starRingEnd ℂ (entry T k q q)
/-- Quadratic invariant $I_{10}(T) = \tfrac{1}{2}(T_{iik} T_{pkp} + T_{iji} T_{ppj})$. -/
noncomputable def invI₁₀ (T : T3) : ℂ :=
  (1 / 2 : ℂ) * (∑ i, ∑ k, ∑ p, entry T i i k * entry T p k p +
    ∑ i, ∑ j, ∑ p, entry T i j i * entry T p p j)
/-- Quadratic invariant
$I_{10}^\ast(T) = \tfrac{1}{2}(T_{iik} \overline{T}_{pkp} + T_{iji} \overline{T}_{ppj})$. -/
noncomputable def invI₁₀Star (T : T3) : ℂ :=
  (1 / 2 : ℂ) * (∑ i, ∑ k, ∑ p, entry T i i k * starRingEnd ℂ (entry T p k p) +
    ∑ i, ∑ j, ∑ p, entry T i j i * starRingEnd ℂ (entry T p p j))
/-- Quadratic invariant $I_{11}(T) = \tfrac{1}{2}(T_{iji} T_{jqq} + T_{ijj} T_{pip})$. -/
noncomputable def invI₁₁ (T : T3) : ℂ :=
  (1 / 2 : ℂ) * (∑ i, ∑ j, ∑ q, entry T i j i * entry T j q q +
    ∑ i, ∑ j, ∑ p, entry T i j j * entry T p i p)
/-- Quadratic invariant
$I_{11}^\ast(T) = \tfrac{1}{2}(T_{iji} \overline{T}_{jqq} + T_{ijj} \overline{T}_{pip})$. -/
noncomputable def invI₁₁Star (T : T3) : ℂ :=
  (1 / 2 : ℂ) * (∑ i, ∑ j, ∑ q, entry T i j i * starRingEnd ℂ (entry T j q q) +
    ∑ i, ∑ j, ∑ p, entry T i j j * starRingEnd ℂ (entry T p i p))

theorem invI₁_def (T : T3) : invI₁ T = ∑ i, ∑ j, ∑ k, entry T i j k * entry T i j k := rfl
theorem invI₁Star_def (T : T3) :
    invI₁Star T = ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T i j k) := rfl
theorem invI₂_def (T : T3) : invI₂ T = ∑ i, ∑ j, ∑ k, entry T i j k * entry T i k j := rfl
theorem invI₂Star_def (T : T3) :
    invI₂Star T = ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T i k j) := rfl
theorem invI₃_def (T : T3) : invI₃ T = ∑ i, ∑ j, ∑ k, entry T i j k * entry T j i k := rfl
theorem invI₃Star_def (T : T3) :
    invI₃Star T = ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T j i k) := rfl
theorem invI₄_def (T : T3) : invI₄ T = ∑ i, ∑ j, ∑ k, entry T i j k * entry T k j i := rfl
theorem invI₄Star_def (T : T3) :
    invI₄Star T = ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T k j i) := rfl
theorem invI₅_def (T : T3) :
    invI₅ T = ∑ i, ∑ j, ∑ k, entry T i j k * entry T k i j +
      ∑ i, ∑ j, ∑ k, entry T i j k * entry T j k i := rfl
theorem invI₅Star_def (T : T3) :
    invI₅Star T = ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T k i j) +
      ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry T j k i) := rfl
theorem invI₆_def (T : T3) : invI₆ T = ∑ i, ∑ p, ∑ k, entry T i i k * entry T p p k := rfl
theorem invI₆Star_def (T : T3) :
    invI₆Star T = ∑ i, ∑ p, ∑ k, entry T i i k * starRingEnd ℂ (entry T p p k) := rfl
theorem invI₇_def (T : T3) : invI₇ T = ∑ i, ∑ p, ∑ j, entry T i j i * entry T p j p := rfl
theorem invI₇Star_def (T : T3) :
    invI₇Star T = ∑ i, ∑ p, ∑ j, entry T i j i * starRingEnd ℂ (entry T p j p) := rfl
theorem invI₈_def (T : T3) : invI₈ T = ∑ i, ∑ j, ∑ q, entry T i j j * entry T i q q := rfl
theorem invI₈Star_def (T : T3) :
    invI₈Star T = ∑ i, ∑ j, ∑ q, entry T i j j * starRingEnd ℂ (entry T i q q) := rfl
theorem invI₉_def (T : T3) : invI₉ T = ∑ i, ∑ k, ∑ q, entry T i i k * entry T k q q := rfl
theorem invI₉Star_def (T : T3) :
    invI₉Star T = ∑ i, ∑ k, ∑ q, entry T i i k * starRingEnd ℂ (entry T k q q) := rfl
theorem invI₁₀_def (T : T3) :
    invI₁₀ T = (1 / 2 : ℂ) * (∑ i, ∑ k, ∑ p, entry T i i k * entry T p k p +
      ∑ i, ∑ j, ∑ p, entry T i j i * entry T p p j) := rfl
theorem invI₁₀Star_def (T : T3) :
    invI₁₀Star T = (1 / 2 : ℂ) * (∑ i, ∑ k, ∑ p, entry T i i k * starRingEnd ℂ (entry T p k p) +
      ∑ i, ∑ j, ∑ p, entry T i j i * starRingEnd ℂ (entry T p p j)) := rfl
theorem invI₁₁_def (T : T3) :
    invI₁₁ T = (1 / 2 : ℂ) * (∑ i, ∑ j, ∑ q, entry T i j i * entry T j q q +
      ∑ i, ∑ j, ∑ p, entry T i j j * entry T p i p) := rfl
theorem invI₁₁Star_def (T : T3) :
    invI₁₁Star T = (1 / 2 : ℂ) * (∑ i, ∑ j, ∑ q, entry T i j i * starRingEnd ℂ (entry T j q q) +
      ∑ i, ∑ j, ∑ p, entry T i j j * starRingEnd ℂ (entry T p i p)) := rfl

private lemma invI₂_eq (T : T3) : invI₂ T = fullPair T (permTensor (Equiv.swap 1 2) T) := by
  simp [invI₂, fullPair, permTensor_entry, swap12_apply.1, swap12_apply.2.1, swap12_apply.2.2]
private lemma invI₂Star_eq (T : T3) :
    invI₂Star T = fullPair T (permTensor (Equiv.swap 1 2) (conjTensor T)) := by
  simp [invI₂Star, fullPair, permTensor_entry, conjTensor_entry, swap12_apply.1,
    swap12_apply.2.1, swap12_apply.2.2]
private lemma invI₃_eq (T : T3) : invI₃ T = fullPair T (permTensor (Equiv.swap 0 1) T) := by
  simp [invI₃, fullPair, permTensor_entry, swap01_apply.1, swap01_apply.2.1, swap01_apply.2.2]
private lemma invI₃Star_eq (T : T3) :
    invI₃Star T = fullPair T (permTensor (Equiv.swap 0 1) (conjTensor T)) := by
  simp [invI₃Star, fullPair, permTensor_entry, conjTensor_entry, swap01_apply.1,
    swap01_apply.2.1, swap01_apply.2.2]
private lemma invI₄_eq (T : T3) : invI₄ T = fullPair T (permTensor (Equiv.swap 0 2) T) := by
  simp [invI₄, fullPair, permTensor_entry, swap02_apply.1, swap02_apply.2.1, swap02_apply.2.2]
private lemma invI₄Star_eq (T : T3) :
    invI₄Star T = fullPair T (permTensor (Equiv.swap 0 2) (conjTensor T)) := by
  simp [invI₄Star, fullPair, permTensor_entry, conjTensor_entry, swap02_apply.1,
    swap02_apply.2.1, swap02_apply.2.2]
private lemma invI₅_eq (T : T3) :
    invI₅ T = fullPair T (permTensor cycRight T) + fullPair T (permTensor cycLeft T) := by
  simp [invI₅, fullPair, permTensor_entry, cycRight_apply.1, cycRight_apply.2.1,
    cycRight_apply.2.2, cycLeft_apply.1, cycLeft_apply.2.1, cycLeft_apply.2.2]
private lemma invI₅Star_eq (T : T3) :
    invI₅Star T = fullPair T (permTensor cycRight (conjTensor T)) +
      fullPair T (permTensor cycLeft (conjTensor T)) := by
  simp [invI₅Star, fullPair, permTensor_entry, conjTensor_entry, cycRight_apply.1,
    cycRight_apply.2.1, cycRight_apply.2.2, cycLeft_apply.1, cycLeft_apply.2.1,
    cycLeft_apply.2.2]

private lemma invI₆_eq (T : T3) : invI₆ T = vecDot (traceVec01 T) (traceVec01 T) := by
  simp only [invI₆, vecDot, traceVec01, sum_mul_sum]; rw [sum3_rot_left]
private lemma invI₆Star_eq (T : T3) :
    invI₆Star T = vecDot (traceVec01 T) (conjVec (traceVec01 T)) := by
  simp only [invI₆Star, vecDot, conjVec, traceVec01, map_sum, sum_mul_sum]; rw [sum3_rot_left]
private lemma invI₇_eq (T : T3) : invI₇ T = vecDot (traceVec02 T) (traceVec02 T) := by
  simp only [invI₇, vecDot, traceVec02, sum_mul_sum]; rw [sum3_rot_left]
private lemma invI₇Star_eq (T : T3) :
    invI₇Star T = vecDot (traceVec02 T) (conjVec (traceVec02 T)) := by
  simp only [invI₇Star, vecDot, conjVec, traceVec02, map_sum, sum_mul_sum]; rw [sum3_rot_left]
private lemma invI₈_eq (T : T3) : invI₈ T = vecDot (traceVec12 T) (traceVec12 T) := by
  simp only [invI₈, vecDot, traceVec12, sum_mul_sum]
private lemma invI₈Star_eq (T : T3) :
    invI₈Star T = vecDot (traceVec12 T) (conjVec (traceVec12 T)) := by
  simp only [invI₈Star, vecDot, conjVec, traceVec12, map_sum, sum_mul_sum]
private lemma invI₉_eq (T : T3) : invI₉ T = vecDot (traceVec01 T) (traceVec12 T) := by
  simp only [invI₉, vecDot, traceVec01, traceVec12, sum_mul_sum]; rw [sum3_swap12]
private lemma invI₉Star_eq (T : T3) :
    invI₉Star T = vecDot (traceVec01 T) (conjVec (traceVec12 T)) := by
  simp only [invI₉Star, vecDot, conjVec, traceVec01, traceVec12, map_sum, sum_mul_sum]
  rw [sum3_swap12]
private lemma invI₁₀_eq (T : T3) :
    invI₁₀ T = (1 / 2 : ℂ) * (vecDot (traceVec01 T) (traceVec02 T) +
      vecDot (traceVec02 T) (traceVec01 T)) := by
  simp only [invI₁₀, vecDot, traceVec01, traceVec02, sum_mul_sum]
  congr 1; congr 1 <;> rw [sum3_swap12]
private lemma invI₁₀Star_eq (T : T3) :
    invI₁₀Star T = (1 / 2 : ℂ) * (vecDot (traceVec01 T) (conjVec (traceVec02 T)) +
      vecDot (traceVec02 T) (conjVec (traceVec01 T))) := by
  simp only [invI₁₀Star, vecDot, conjVec, traceVec01, traceVec02, map_sum, sum_mul_sum]
  congr 1; congr 1 <;> rw [sum3_swap12]
private lemma invI₁₁_eq (T : T3) :
    invI₁₁ T = (1 / 2 : ℂ) * (vecDot (traceVec02 T) (traceVec12 T) +
      vecDot (traceVec12 T) (traceVec02 T)) := by
  simp only [invI₁₁, vecDot, traceVec02, traceVec12, sum_mul_sum]
  congr 1; congr 1; rw [sum3_swap12]
private lemma invI₁₁Star_eq (T : T3) :
    invI₁₁Star T = (1 / 2 : ℂ) * (vecDot (traceVec02 T) (conjVec (traceVec12 T)) +
      vecDot (traceVec12 T) (conjVec (traceVec02 T))) := by
  simp only [invI₁₁Star, vecDot, conjVec, traceVec02, traceVec12, map_sum, sum_mul_sum]
  congr 1; congr 1; rw [sum3_swap12]

theorem invI₁_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₁ (so3TensorRep g T) = invI₁ T := fullPair_so3TensorRep g T T
theorem invI₁Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₁Star (so3TensorRep g T) = invI₁Star T := hermMetric_so3TensorRep g T T
theorem invI₂_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₂ (so3TensorRep g T) = invI₂ T := by
  rw [invI₂_eq, invI₂_eq, ← so3TensorRep_permTensor, fullPair_so3TensorRep]
theorem invI₂Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₂Star (so3TensorRep g T) = invI₂Star T := by
  rw [invI₂Star_eq, invI₂Star_eq, ← so3TensorRep_conjTensor, ← so3TensorRep_permTensor,
    fullPair_so3TensorRep]
theorem invI₃_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₃ (so3TensorRep g T) = invI₃ T := by
  rw [invI₃_eq, invI₃_eq, ← so3TensorRep_permTensor, fullPair_so3TensorRep]
theorem invI₃Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₃Star (so3TensorRep g T) = invI₃Star T := by
  rw [invI₃Star_eq, invI₃Star_eq, ← so3TensorRep_conjTensor, ← so3TensorRep_permTensor,
    fullPair_so3TensorRep]
theorem invI₄_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₄ (so3TensorRep g T) = invI₄ T := by
  rw [invI₄_eq, invI₄_eq, ← so3TensorRep_permTensor, fullPair_so3TensorRep]
theorem invI₄Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₄Star (so3TensorRep g T) = invI₄Star T := by
  rw [invI₄Star_eq, invI₄Star_eq, ← so3TensorRep_conjTensor, ← so3TensorRep_permTensor,
    fullPair_so3TensorRep]
theorem invI₅_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₅ (so3TensorRep g T) = invI₅ T := by
  rw [invI₅_eq, invI₅_eq, ← so3TensorRep_permTensor, ← so3TensorRep_permTensor,
    fullPair_so3TensorRep, fullPair_so3TensorRep]
theorem invI₅Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₅Star (so3TensorRep g T) = invI₅Star T := by
  rw [invI₅Star_eq, invI₅Star_eq, ← so3TensorRep_conjTensor, ← so3TensorRep_permTensor,
    ← so3TensorRep_permTensor, fullPair_so3TensorRep, fullPair_so3TensorRep]
theorem invI₆_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₆ (so3TensorRep g T) = invI₆ T := by
  rw [invI₆_eq, invI₆_eq]
  exact vecDot_so3_invariant g (traceVec01_so3TensorRep g T) (traceVec01_so3TensorRep g T)
theorem invI₆Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₆Star (so3TensorRep g T) = invI₆Star T := by
  rw [invI₆Star_eq, invI₆Star_eq]
  exact vecDot_so3_invariant g (traceVec01_so3TensorRep g T)
    (conjVec_so3TensorRep g (traceVec01_so3TensorRep g T))
theorem invI₇_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₇ (so3TensorRep g T) = invI₇ T := by
  rw [invI₇_eq, invI₇_eq]
  exact vecDot_so3_invariant g (traceVec02_so3TensorRep g T) (traceVec02_so3TensorRep g T)
theorem invI₇Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₇Star (so3TensorRep g T) = invI₇Star T := by
  rw [invI₇Star_eq, invI₇Star_eq]
  exact vecDot_so3_invariant g (traceVec02_so3TensorRep g T)
    (conjVec_so3TensorRep g (traceVec02_so3TensorRep g T))
theorem invI₈_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₈ (so3TensorRep g T) = invI₈ T := by
  rw [invI₈_eq, invI₈_eq]
  exact vecDot_so3_invariant g (traceVec12_so3TensorRep g T) (traceVec12_so3TensorRep g T)
theorem invI₈Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₈Star (so3TensorRep g T) = invI₈Star T := by
  rw [invI₈Star_eq, invI₈Star_eq]
  exact vecDot_so3_invariant g (traceVec12_so3TensorRep g T)
    (conjVec_so3TensorRep g (traceVec12_so3TensorRep g T))
theorem invI₉_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₉ (so3TensorRep g T) = invI₉ T := by
  rw [invI₉_eq, invI₉_eq]
  exact vecDot_so3_invariant g (traceVec01_so3TensorRep g T) (traceVec12_so3TensorRep g T)
theorem invI₉Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₉Star (so3TensorRep g T) = invI₉Star T := by
  rw [invI₉Star_eq, invI₉Star_eq]
  exact vecDot_so3_invariant g (traceVec01_so3TensorRep g T)
    (conjVec_so3TensorRep g (traceVec12_so3TensorRep g T))
theorem invI₁₀_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₁₀ (so3TensorRep g T) = invI₁₀ T := by
  rw [invI₁₀_eq, invI₁₀_eq,
    vecDot_so3_invariant g (traceVec01_so3TensorRep g T) (traceVec02_so3TensorRep g T),
    vecDot_so3_invariant g (traceVec02_so3TensorRep g T) (traceVec01_so3TensorRep g T)]
theorem invI₁₀Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₁₀Star (so3TensorRep g T) = invI₁₀Star T := by
  rw [invI₁₀Star_eq, invI₁₀Star_eq,
    vecDot_so3_invariant g (traceVec01_so3TensorRep g T)
      (conjVec_so3TensorRep g (traceVec02_so3TensorRep g T)),
    vecDot_so3_invariant g (traceVec02_so3TensorRep g T)
      (conjVec_so3TensorRep g (traceVec01_so3TensorRep g T))]
theorem invI₁₁_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₁₁ (so3TensorRep g T) = invI₁₁ T := by
  rw [invI₁₁_eq, invI₁₁_eq,
    vecDot_so3_invariant g (traceVec02_so3TensorRep g T) (traceVec12_so3TensorRep g T),
    vecDot_so3_invariant g (traceVec12_so3TensorRep g T) (traceVec02_so3TensorRep g T)]
theorem invI₁₁Star_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    invI₁₁Star (so3TensorRep g T) = invI₁₁Star T := by
  rw [invI₁₁Star_eq, invI₁₁Star_eq,
    vecDot_so3_invariant g (traceVec02_so3TensorRep g T)
      (conjVec_so3TensorRep g (traceVec12_so3TensorRep g T)),
    vecDot_so3_invariant g (traceVec12_so3TensorRep g T)
      (conjVec_so3TensorRep g (traceVec02_so3TensorRep g T))]

/-! #### Benchmark Evaluations on Canonical Witnesses -/

theorem invI₁_leviCivita : invI₁ leviCivita = 6 := by
  simp [invI₁, Fin.sum_univ_three, entry_def, leviCivita]; norm_num
theorem invI₁Star_leviCivita : invI₁Star leviCivita = 6 := by
  simp [invI₁Star, Fin.sum_univ_three, entry_def, leviCivita]; norm_num
theorem invI₂_leviCivita : invI₂ leviCivita = -6 := by
  simp [invI₂, Fin.sum_univ_three, entry_def, leviCivita]; norm_num
theorem invI₆_leviCivita : invI₆ leviCivita = 0 := by
  rw [invI₆_eq]
  have hz : traceVec01 leviCivita = 0 := funext fun k ↦ by
    simpa [traceVec01] using leviCivita_isTotallySkewSymm.isTraceless.1 k
  simp [vecDot, hz]
theorem invI₁_qCyclicWitness : invI₁ qCyclicWitness = 0 := by
  simp [invI₁, Fin.sum_univ_three, entry_def, qCyclicWitness, ← pow_two]
theorem invI₁Star_qCyclicWitness : invI₁Star qCyclicWitness = 3 := by
  simp [invI₁Star, Fin.sum_univ_three, entry_def, qCyclicWitness]; norm_num
theorem invI₂_qCyclicWitness : invI₂ qCyclicWitness = 3 * qConj := by
  simp [invI₂, Fin.sum_univ_three, entry_def, qCyclicWitness, ← pow_two]; ring
theorem invI₆_qCyclicWitness : invI₆ qCyclicWitness = 1 := by
  simp [invI₆, Fin.sum_univ_three, entry_def, qCyclicWitness]

end Invariants

end Papers.arxiv_2405_17907
