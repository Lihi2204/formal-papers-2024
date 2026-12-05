module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inner Products, Coordinate Bases, Polynomials, and Basic Relative Invariants

This module builds on `Papers.arxiv_2405_09089.Defs` using standard Lean axioms only:

1. The canonical block inner product `blockInner` and ambient inner product `ambientInner` on an
   Ishi system `S`, with polarization, positive definiteness, and block-multiplication identities.
2. Orthonormal coordinate bases (`offBasis`, `coordBasis`), polynomial evaluation `evalPoly`,
   linear entry polynomials `entryPoly`, and upper-left block principal minors
   `blockPrincipalMinorPoly`.
3. The basic relative invariant interface `IsBasicRelativeInvariants` and invariance of
   polynomial evaluation, irreducibility, homogeneity, and total degree under change of basis.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

namespace IshiSystem

variable {r : ℕ} (S : IshiSystem r)

/-! ### Section 1: Block and Ambient Inner Products -/

/-- The canonical inner product on `S.space k j hjk` defined by
`(1/2)(X Yᵀ + Y Xᵀ) = blockInner X Y · I_{n_k}`. -/
noncomputable def blockInner {k j : Fin r} (hjk : j < k) (X Y : S.space k j hjk) : ℝ :=
  (1 / 2 : ℝ) * (X.1 * Y.1ᵀ + Y.1 * X.1ᵀ) ⟨0, S.hn k⟩ ⟨0, S.hn k⟩

/-- Unfolding lemma for `blockInner`. -/
theorem blockInner_def {k j : Fin r} (hjk : j < k) (X Y : S.space k j hjk) :
    S.blockInner hjk X Y =
      (1 / 2 : ℝ) * (X.1 * Y.1ᵀ + Y.1 * X.1ᵀ) ⟨0, S.hn k⟩ ⟨0, S.hn k⟩ := by
  rfl

/-- Defining matrix identity for `S.blockInner`. -/
theorem blockInner_spec {k j : Fin r} (hjk : j < k) (X Y : S.space k j hjk) :
    (1 / 2 : ℝ) • (X.1 * Y.1ᵀ + Y.1 * X.1ᵀ) =
      S.blockInner hjk X Y • (1 : Matrix (Fin (S.n k)) (Fin (S.n k)) ℝ) := by
  obtain ⟨c₁, hc₁⟩ := S.v3 hjk (X + Y).2
  obtain ⟨c₂, hc₂⟩ := S.v3 hjk X.2
  obtain ⟨c₃, hc₃⟩ := S.v3 hjk Y.2
  have hsum : X.1 * Y.1ᵀ + Y.1 * X.1ᵀ =
      (c₁ - c₂ - c₃) • (1 : Matrix (Fin (S.n k)) (Fin (S.n k)) ℝ) := by
    have hexp : (X.1 + Y.1) * (X.1 + Y.1)ᵀ =
        X.1 * X.1ᵀ + X.1 * Y.1ᵀ + Y.1 * X.1ᵀ + Y.1 * Y.1ᵀ := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    have h1 : X.1 * Y.1ᵀ + Y.1 * X.1ᵀ =
        (X.1 + Y.1) * (X.1 + Y.1)ᵀ - X.1 * X.1ᵀ - Y.1 * Y.1ᵀ := by
      rw [hexp]; abel
    rw [Submodule.coe_add] at hc₁
    rw [h1, hc₁, hc₂, hc₃, sub_smul, sub_smul]
  have hval : S.blockInner hjk X Y = (1 / 2 : ℝ) * (c₁ - c₂ - c₃) := by
    rw [blockInner, hsum]
    simp
  rw [hsum, hval, smul_smul]

/-- For `X ∈ S.space k j hjk`, `X * Xᵀ = blockInner X X • 1`. -/
theorem mul_transpose_self_eq {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    X.1 * X.1ᵀ = S.blockInner hjk X X • (1 : Matrix (Fin (S.n k)) (Fin (S.n k)) ℝ) := by
  have h := S.blockInner_spec hjk X X
  rw [← two_smul ℝ (X.1 * X.1ᵀ), smul_smul] at h
  norm_num at h
  exact h

/-- Symmetry of `blockInner`. -/
theorem blockInner_comm {k j : Fin r} (hjk : j < k) (X Y : S.space k j hjk) :
    S.blockInner hjk X Y = S.blockInner hjk Y X := by
  simp [blockInner, add_comm]

@[simp]
theorem blockInner_zero_left {k j : Fin r} (hjk : j < k) (Y : S.space k j hjk) :
    S.blockInner hjk 0 Y = 0 := by
  simp [blockInner]

@[simp]
theorem blockInner_zero_right {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    S.blockInner hjk X 0 = 0 := by
  simp [blockInner]

theorem blockInner_add_left {k j : Fin r} (hjk : j < k) (X₁ X₂ Y : S.space k j hjk) :
    S.blockInner hjk (X₁ + X₂) Y = S.blockInner hjk X₁ Y + S.blockInner hjk X₂ Y := by
  simp only [blockInner, Submodule.coe_add, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add,
    Matrix.add_apply]
  ring

theorem blockInner_add_right {k j : Fin r} (hjk : j < k) (X Y₁ Y₂ : S.space k j hjk) :
    S.blockInner hjk X (Y₁ + Y₂) = S.blockInner hjk X Y₁ + S.blockInner hjk X Y₂ := by
  rw [blockInner_comm, blockInner_add_left, blockInner_comm, blockInner_comm S hjk Y₂ X]

theorem blockInner_smul_left {k j : Fin r} (hjk : j < k) (c : ℝ) (X Y : S.space k j hjk) :
    S.blockInner hjk (c • X) Y = c * S.blockInner hjk X Y := by
  simp only [blockInner, SetLike.val_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem blockInner_smul_right {k j : Fin r} (hjk : j < k) (c : ℝ) (X Y : S.space k j hjk) :
    S.blockInner hjk X (c • Y) = c * S.blockInner hjk X Y := by
  rw [blockInner_comm, blockInner_smul_left, blockInner_comm]

/-- `S.blockInner hjk X X` equals the normalized Frobenius norm squared
`(∑ a b, X_{ab}^2) / n_k`. -/
theorem blockInner_self_eq_sum_sq {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    S.blockInner hjk X X =
      (∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (X.1 a b) ^ 2) / (S.n k : ℝ) := by
  have hmul : (S.n k : ℝ) * S.blockInner hjk X X =
      ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (X.1 a b) ^ 2 := by
    have hdiag : ∀ a : Fin (S.n k),
        S.blockInner hjk X X = ∑ b : Fin (S.n j), (X.1 a b) ^ 2 := by
      intro a
      have h := congrFun (congrFun (S.mul_transpose_self_eq hjk X) a) a
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => (sq (X.1 a b)).symm
    calc
      (S.n k : ℝ) * S.blockInner hjk X X = ∑ _a : Fin (S.n k), S.blockInner hjk X X := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (X.1 a b) ^ 2 :=
        Finset.sum_congr rfl fun a _ => hdiag a
  have hnpos : (S.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (S.hn k))
  rw [eq_div_iff hnpos, mul_comm]
  exact hmul

/-- Positive semidefiniteness of `blockInner`. -/
theorem blockInner_self_nonneg {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    0 ≤ S.blockInner hjk X X := by
  rw [S.blockInner_self_eq_sum_sq hjk X]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Positive definiteness of `blockInner`. -/
theorem blockInner_self_eq_zero_iff {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    S.blockInner hjk X X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    rw [S.blockInner_self_eq_sum_sq hjk X] at h0
    have hnpos : (S.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (S.hn k))
    have hsum : ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (X.1 a b) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hnpos
    apply Subtype.ext
    ext a b
    have ha : ∑ b' : Fin (S.n j), (X.1 a b') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum a (Finset.mem_univ a)
    have hab : (X.1 a b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp hab
  · rintro rfl; exact S.blockInner_zero_left hjk 0

/-- Adjointness of right multiplication by `B ∈ V_{ji}` with respect to `blockInner`. -/
theorem blockInner_mul_left {i j k : Fin r} (hij : i < j) (hjk : j < k)
    (A : S.space k j hjk) (B : S.space j i hij) (C : S.space k i (hij.trans hjk)) :
    S.blockInner (hij.trans hjk) ⟨A.1 * B.1, S.v1 hij hjk A.2 B.2⟩ C =
      S.blockInner hjk A ⟨C.1 * B.1ᵀ, S.v2 hij hjk C.2 B.2⟩ := by
  simp only [blockInner, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Multiplicativity of the `blockInner` squared norm under block multiplication. -/
theorem blockInner_mul_self {i j k : Fin r} (hij : i < j) (hjk : j < k)
    (A : S.space k j hjk) (B : S.space j i hij) :
    S.blockInner (hij.trans hjk)
        ⟨A.1 * B.1, S.v1 hij hjk A.2 B.2⟩ ⟨A.1 * B.1, S.v1 hij hjk A.2 B.2⟩ =
      S.blockInner hjk A A * S.blockInner hij B B := by
  have hprod : (A.1 * B.1) * (A.1 * B.1)ᵀ =
      (S.blockInner hjk A A * S.blockInner hij B B) •
        (1 : Matrix (Fin (S.n k)) (Fin (S.n k)) ℝ) := by
    calc
      (A.1 * B.1) * (A.1 * B.1)ᵀ = A.1 * (B.1 * B.1ᵀ) * A.1ᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A.1 *
            (S.blockInner hij B B • (1 : Matrix (Fin (S.n j)) (Fin (S.n j)) ℝ)) * A.1ᵀ := by
        rw [S.mul_transpose_self_eq hij B]
      _ = S.blockInner hij B B • (A.1 * A.1ᵀ) := by
        simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = (S.blockInner hjk A A * S.blockInner hij B B) •
            (1 : Matrix (Fin (S.n k)) (Fin (S.n k)) ℝ) := by
        rw [S.mul_transpose_self_eq hjk A, smul_smul, mul_comm]
  have h2 := S.mul_transpose_self_eq (hij.trans hjk) ⟨A.1 * B.1, S.v1 hij hjk A.2 B.2⟩
  have hpt := congrFun (congrFun (h2.symm.trans hprod) ⟨0, S.hn k⟩) ⟨0, S.hn k⟩
  simpa using hpt

/-- The canonical inner product on `S.ambientSpace`:
`⟨x, y⟩_V = ∑ i, x_i y_i + 2 ∑_{j < k} ⟨X_{kj}, Y_{kj}⟩_{kj}`. -/
noncomputable def ambientInner : S.ambientSpace →ₗ[ℝ] S.ambientSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y =>
      ∑ i : Fin r, S.diagVal x i * S.diagVal y i +
        2 * ∑ p : OffDiagIdx r, S.blockInner p.2 (S.offBlock x p.2) (S.offBlock y p.2))
    (fun x₁ x₂ y => by
      simp only [diagVal_add, offBlock_add, add_mul, S.blockInner_add_left, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [diagVal_smul, offBlock_smul, mul_assoc, S.blockInner_smul_left, ← Finset.mul_sum]
      ring)
    (fun x y₁ y₂ => by
      simp only [diagVal_add, offBlock_add, mul_add, S.blockInner_add_right, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [diagVal_smul, offBlock_smul, S.blockInner_smul_right, mul_left_comm,
        ← Finset.mul_sum]
      ring)

/-- Evaluation formula for `S.ambientInner`. -/
@[simp]
theorem ambientInner_apply (x y : S.ambientSpace) :
    S.ambientInner x y =
      ∑ i : Fin r, S.diagVal x i * S.diagVal y i +
        2 * ∑ p : OffDiagIdx r, S.blockInner p.2 (S.offBlock x p.2) (S.offBlock y p.2) := by
  rfl

/-- `S.ambientInner` is a symmetric positive definite bilinear form on `S.ambientSpace`. -/
theorem isInnerProductBilin_ambientInner : IsInnerProductBilin S.ambientInner := by
  rw [isInnerProductBilin_iff]
  refine ⟨fun x y => ?_, fun x => ?_, fun x hx => ?_⟩
  · simp only [ambientInner_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun p _ => S.blockInner_comm p.2 _ _
  · simp only [ambientInner_apply]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => S.blockInner_self_nonneg p.2 _))
  · simp only [ambientInner_apply] at hx
    have h1 : 0 ≤ ∑ i : Fin r, S.diagVal x i * S.diagVal x i :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : 0 ≤ 2 * ∑ p : OffDiagIdx r,
        S.blockInner p.2 (S.offBlock x p.2) (S.offBlock x p.2) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => S.blockInner_self_nonneg p.2 _)
    have hd0 : ∑ i : Fin r, S.diagVal x i * S.diagVal x i = 0 := by linarith
    have ho0 : ∑ p : OffDiagIdx r,
        S.blockInner p.2 (S.offBlock x p.2) (S.offBlock x p.2) = 0 := by linarith
    apply S.ambientSpace_ext
    · intro i
      have hi : S.diagVal x i * S.diagVal x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hd0 i
          (Finset.mem_univ i)
      simpa using mul_self_eq_zero.mp hi
    · intro k j hjk
      have hp : S.blockInner hjk (S.offBlock x hjk) (S.offBlock x hjk) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => S.blockInner_self_nonneg p.2 _)).mp ho0
          ⟨(k, j), hjk⟩ (Finset.mem_univ _)
      rw [S.offBlock_zero hjk]
      exact (S.blockInner_self_eq_zero_iff hjk _).mp hp

/-! ### Section 2: Coordinate Basis, Polynomials, and Basic Relative Invariants -/

/-- Coordinate index type for `S.ambientSpace`: diagonal coordinates and orthonormal block
coordinates. -/
abbrev CoordIdx : Type :=
  Fin r ⊕ (Σ p : OffDiagIdx r, Fin (S.dim p.1.1 p.1.2 p.2))

/-- Polarization formula: `S.blockInner hjk X Y = (∑ a b, X_{ab} Y_{ab}) / n_k`. -/
theorem blockInner_eq_sum_mul {k j : Fin r} (hjk : j < k) (X Y : S.space k j hjk) :
    S.blockInner hjk X Y =
      (∑ a : Fin (S.n k), ∑ b : Fin (S.n j), X.1 a b * Y.1 a b) / (S.n k : ℝ) := by
  have h1 := S.blockInner_self_eq_sum_sq hjk (X + Y)
  have h2 := S.blockInner_self_eq_sum_sq hjk X
  have h3 := S.blockInner_self_eq_sum_sq hjk Y
  have hpol : 2 * S.blockInner hjk X Y =
      S.blockInner hjk (X + Y) (X + Y) - S.blockInner hjk X X - S.blockInner hjk Y Y := by
    rw [S.blockInner_add_left, S.blockInner_add_right, S.blockInner_add_right,
      S.blockInner_comm hjk Y X]
    ring
  have hsum : ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (X.1 a b + Y.1 a b) ^ 2 -
      ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (X.1 a b) ^ 2 -
      ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), (Y.1 a b) ^ 2 =
      2 * ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), X.1 a b * Y.1 a b := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2eq : 2 * S.blockInner hjk X Y =
      (2 * ∑ a : Fin (S.n k), ∑ b : Fin (S.n j), X.1 a b * Y.1 a b) / (S.n k : ℝ) := by
    rw [hpol, h1, h2, h3, ← sub_div, ← sub_div]
    simpa [Submodule.coe_add, Matrix.add_apply] using congrArg (· / (S.n k : ℝ)) hsum
  linarith [mul_div_assoc (2 : ℝ)
    (∑ a : Fin (S.n k), ∑ b : Fin (S.n j), X.1 a b * Y.1 a b) (S.n k : ℝ)]

section OffBasisPrivate

private noncomputable def blockEmbed {r : ℕ} (S : IshiSystem r) {k j : Fin r} (hjk : j < k) :
    S.space k j hjk →ₗ[ℝ] EuclideanSpace ℝ (Fin (S.n k) × Fin (S.n j)) where
  toFun X := (1 / Real.sqrt (S.n k)) •
    (WithLp.toLp 2 (fun p : Fin (S.n k) × Fin (S.n j) => X.1 p.1 p.2))
  map_add' X Y := by
    ext p
    simp [mul_add]
  map_smul' c X := by
    ext p
    simp [mul_left_comm]

private theorem blockEmbed_inner {r : ℕ} (S : IshiSystem r) {k j : Fin r} (hjk : j < k)
    (X Y : S.space k j hjk) :
    @inner ℝ _ _ (blockEmbed S hjk X) (blockEmbed S hjk Y) = S.blockInner hjk X Y := by
  have hsqrt : Real.sqrt (S.n k) * Real.sqrt (S.n k) = (S.n k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [blockInner_eq_sum_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [blockEmbed, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, star_trivial,
    PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  calc
    ∑ a : Fin (S.n k), ∑ b : Fin (S.n j),
        (1 / Real.sqrt (S.n k) * Y.1 a b) * (1 / Real.sqrt (S.n k) * X.1 a b)
      = ∑ a : Fin (S.n k), ∑ b : Fin (S.n j),
          (X.1 a b * Y.1 a b) * (1 / (Real.sqrt (S.n k) * Real.sqrt (S.n k))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = (∑ a : Fin (S.n k), ∑ b : Fin (S.n j), X.1 a b * Y.1 a b) / (S.n k : ℝ) := by
        rw [hsqrt]
        simp_rw [← Finset.sum_mul]
        rw [one_div, div_eq_mul_inv]

private theorem blockEmbed_injective {r : ℕ} (S : IshiSystem r) {k j : Fin r} (hjk : j < k) :
    Function.Injective (blockEmbed S hjk) := by
  intro X Y hXY
  have h0 : blockEmbed S hjk (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
  have hinner : S.blockInner hjk (X - Y) (X - Y) = 0 := by
    rw [← blockEmbed_inner, h0, inner_zero_left]
  exact sub_eq_zero.mp ((S.blockInner_self_eq_zero_iff hjk (X - Y)).mp hinner)

private noncomputable def blockEmbedEquiv {r : ℕ} (S : IshiSystem r) {k j : Fin r}
    (hjk : j < k) :
    S.space k j hjk ≃ₗ[ℝ] LinearMap.range (blockEmbed S hjk) :=
  LinearEquiv.ofInjective (blockEmbed S hjk) (blockEmbed_injective S hjk)

/-- An orthonormal basis of `S.space k j hjk` with respect to `S.blockInner hjk`. -/
noncomputable def offBasis {k j : Fin r} (hjk : j < k) :
    Module.Basis (Fin (S.dim k j hjk)) ℝ (S.space k j hjk) :=
  let hdim : Module.finrank ℝ (LinearMap.range (blockEmbed S hjk)) = S.dim k j hjk := by
    rw [S.dim_def]
    exact (blockEmbedEquiv S hjk).symm.finrank_eq
  ((stdOrthonormalBasis ℝ (LinearMap.range (blockEmbed S hjk))).toBasis.reindex
    (finCongr hdim)).map (blockEmbedEquiv S hjk).symm

/-- Orthonormality of `S.offBasis hjk` with respect to `S.blockInner hjk`. -/
theorem offBasis_orthonormal {k j : Fin r} (hjk : j < k) (ν μ : Fin (S.dim k j hjk)) :
    S.blockInner hjk (S.offBasis hjk ν) (S.offBasis hjk μ) = if ν = μ then 1 else 0 := by
  let hdim : Module.finrank ℝ (LinearMap.range (blockEmbed S hjk)) = S.dim k j hjk := by
    rw [S.dim_def]
    exact (blockEmbedEquiv S hjk).symm.finrank_eq
  let b := stdOrthonormalBasis ℝ (LinearMap.range (blockEmbed S hjk))
  have hortho := orthonormal_iff_ite.mp b.orthonormal ((finCongr hdim).symm ν)
    ((finCongr hdim).symm μ)
  have hval : ∀ i, blockEmbed S hjk (S.offBasis hjk i) = (b ((finCongr hdim).symm i)).1 := by
    intro i
    have h1 : S.offBasis hjk i = (blockEmbedEquiv S hjk).symm (b ((finCongr hdim).symm i)) := by
      simp [offBasis, b]
    rw [h1]
    have h2 : blockEmbed S hjk ((blockEmbedEquiv S hjk).symm (b ((finCongr hdim).symm i))) =
        (blockEmbedEquiv S hjk ((blockEmbedEquiv S hjk).symm (b ((finCongr hdim).symm i)))).1 :=
      rfl
    rw [h2, LinearEquiv.apply_symm_apply]
  rw [← blockEmbed_inner, hval ν, hval μ]
  have hsub : @inner ℝ (LinearMap.range (blockEmbed S hjk)) _
      (b ((finCongr hdim).symm ν)) (b ((finCongr hdim).symm μ)) =
      @inner ℝ (EuclideanSpace ℝ (Fin (S.n k) × Fin (S.n j))) _
        (b ((finCongr hdim).symm ν)).1 (b ((finCongr hdim).symm μ)).1 := rfl
  rw [← hsub, hortho]
  simp

end OffBasisPrivate

/-- Expansion of `S.blockInner` in the orthonormal basis `S.offBasis`. -/
theorem blockInner_eq_sum_repr {k j : Fin r} (hjk : j < k) (X Y : S.space k j hjk) :
    S.blockInner hjk X Y =
      ∑ ν : Fin (S.dim k j hjk), (S.offBasis hjk).repr X ν * (S.offBasis hjk).repr Y ν := by
  have hX := ((S.offBasis hjk).sum_repr X).symm
  have hY := ((S.offBasis hjk).sum_repr Y).symm
  conv_lhs => rw [hX, hY]
  have hlinL : ∀ (s : Finset (Fin (S.dim k j hjk))) (f : Fin (S.dim k j hjk) → S.space k j hjk)
      (Z : S.space k j hjk),
      S.blockInner hjk (∑ ν ∈ s, f ν) Z = ∑ ν ∈ s, S.blockInner hjk (f ν) Z := by
    intro s f Z
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, S.blockInner_add_left, ih]
  have hlinR : ∀ (s : Finset (Fin (S.dim k j hjk))) (Z : S.space k j hjk)
      (f : Fin (S.dim k j hjk) → S.space k j hjk),
      S.blockInner hjk Z (∑ μ ∈ s, f μ) = ∑ μ ∈ s, S.blockInner hjk Z (f μ) := by
    intro s Z f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, S.blockInner_add_right, ih]
  rw [hlinL]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hlinR]
  simp only [S.blockInner_smul_left, S.blockInner_smul_right, S.offBasis_orthonormal]
  simp

/-- Coordinate squared norm identity for `S.blockInner`. -/
theorem blockInner_self_eq_sum_repr_sq {k j : Fin r} (hjk : j < k) (X : S.space k j hjk) :
    S.blockInner hjk X X = ∑ ν : Fin (S.dim k j hjk), ((S.offBasis hjk).repr X ν) ^ 2 := by
  rw [S.blockInner_eq_sum_repr hjk X X]
  exact Finset.sum_congr rfl fun ν _ => (sq _).symm

/-- Canonical coordinate basis of `S.ambientSpace` indexed by `S.CoordIdx`. -/
noncomputable def coordBasis : Module.Basis S.CoordIdx ℝ S.ambientSpace :=
  let eFun : S.ambientSpace ≃ₗ[ℝ] (S.CoordIdx → ℝ) :=
    { toFun := fun x c => match c with
        | Sum.inl i => S.diagVal x i
        | Sum.inr ⟨p, ν⟩ => (S.offBasis p.2).repr (S.offBlock x p.2) ν
      invFun := fun f => S.mkAmbient (fun i => f (Sum.inl i)) (fun {k j} hjk =>
        (S.offBasis hjk).repr.symm
          (Finsupp.equivFunOnFinite.symm (fun ν => f (Sum.inr ⟨⟨(k, j), hjk⟩, ν⟩))))
      left_inv := fun x => by
        apply S.ambientSpace_ext
        · intro i; simp
        · intro k j hjk
          simp only [offBlock_mkAmbient]
          apply (S.offBasis hjk).repr.injective
          ext ν
          simp
      right_inv := fun f => by
        ext c
        rcases c with i | ⟨⟨⟨k, j⟩, hjk⟩, ν⟩
        · simp
        · simp
      map_add' := fun x y => by
        ext c
        rcases c with i | ⟨p, ν⟩
        · simp
        · simp [map_add]
      map_smul' := fun c x => by
        ext idx
        rcases idx with i | ⟨p, ν⟩
        · simp
        · simp [map_smul] }
  Module.Basis.ofRepr (eFun.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ S.CoordIdx).symm)

@[simp]
theorem coordBasis_repr_inl (x : S.ambientSpace) (i : Fin r) :
    S.coordBasis.repr x (Sum.inl i) = S.diagVal x i := by
  rfl

@[simp]
theorem coordBasis_repr_inr (x : S.ambientSpace) (p : OffDiagIdx r)
    (ν : Fin (S.dim p.1.1 p.1.2 p.2)) :
    S.coordBasis.repr x (Sum.inr ⟨p, ν⟩) = (S.offBasis p.2).repr (S.offBlock x p.2) ν := by
  rfl

/-- Sum of squares of the off-diagonal coordinates of `x` in block `p` equals `S.blockInner`. -/
theorem sum_coordBasis_repr_inr_sq (x : S.ambientSpace) (p : OffDiagIdx r) :
    ∑ ν : Fin (S.dim p.1.1 p.1.2 p.2), (S.coordBasis.repr x (Sum.inr ⟨p, ν⟩)) ^ 2 =
      S.blockInner p.2 (S.offBlock x p.2) (S.offBlock x p.2) := by
  rw [S.blockInner_self_eq_sum_repr_sq p.2 (S.offBlock x p.2)]
  rfl

/-- Evaluate a multivariate polynomial on `S.ambientSpace` via the canonical coordinate basis. -/
noncomputable def evalPoly (p : MvPolynomial S.CoordIdx ℝ) (x : S.ambientSpace) : ℝ :=
  MvPolynomial.eval (S.coordBasis.repr x) p

/-- Unfolding lemma for `evalPoly`. -/
theorem evalPoly_def (p : MvPolynomial S.CoordIdx ℝ) (x : S.ambientSpace) :
    S.evalPoly p x = MvPolynomial.eval (S.coordBasis.repr x) p := by
  rfl

@[simp]
theorem evalPoly_C (c : ℝ) (x : S.ambientSpace) : S.evalPoly (MvPolynomial.C c) x = c := by
  simp [evalPoly]

@[simp]
theorem evalPoly_X_inl (i : Fin r) (x : S.ambientSpace) :
    S.evalPoly (MvPolynomial.X (Sum.inl i)) x = S.diagVal x i := by
  simp [evalPoly]

@[simp]
theorem evalPoly_X_inr (p : OffDiagIdx r) (ν : Fin (S.dim p.1.1 p.1.2 p.2))
    (x : S.ambientSpace) :
    S.evalPoly (MvPolynomial.X (Sum.inr ⟨p, ν⟩)) x =
      (S.offBasis p.2).repr (S.offBlock x p.2) ν := by
  simp [evalPoly]

@[simp]
theorem evalPoly_zero (x : S.ambientSpace) : S.evalPoly 0 x = 0 := by simp [evalPoly]

@[simp]
theorem evalPoly_one (x : S.ambientSpace) : S.evalPoly 1 x = 1 := by simp [evalPoly]

@[simp]
theorem evalPoly_add (p q : MvPolynomial S.CoordIdx ℝ) (x : S.ambientSpace) :
    S.evalPoly (p + q) x = S.evalPoly p x + S.evalPoly q x := by simp [evalPoly]

@[simp]
theorem evalPoly_sub (p q : MvPolynomial S.CoordIdx ℝ) (x : S.ambientSpace) :
    S.evalPoly (p - q) x = S.evalPoly p x - S.evalPoly q x := by simp [evalPoly]

@[simp]
theorem evalPoly_neg (p : MvPolynomial S.CoordIdx ℝ) (x : S.ambientSpace) :
    S.evalPoly (-p) x = -S.evalPoly p x := by simp [evalPoly]

@[simp]
theorem evalPoly_mul (p q : MvPolynomial S.CoordIdx ℝ) (x : S.ambientSpace) :
    S.evalPoly (p * q) x = S.evalPoly p x * S.evalPoly q x := by simp [evalPoly]

@[simp]
theorem evalPoly_pow (p : MvPolynomial S.CoordIdx ℝ) (m : ℕ) (x : S.ambientSpace) :
    S.evalPoly (p ^ m) x = (S.evalPoly p x) ^ m := by simp [evalPoly]

/-- Linear coordinate polynomial representing the `(idx₁, idx₂)` matrix entry of `x ∈ V`. -/
noncomputable def entryPoly (idx₁ idx₂ : S.BlockIdx) : MvPolynomial S.CoordIdx ℝ :=
  ∑ c : S.CoordIdx, MvPolynomial.C ((S.coordBasis c).1 idx₁ idx₂) * MvPolynomial.X c

/-- Evaluating `S.entryPoly idx₁ idx₂` at `x` recovers the matrix entry `x.1 idx₁ idx₂`. -/
@[simp]
theorem evalPoly_entryPoly (idx₁ idx₂ : S.BlockIdx) (x : S.ambientSpace) :
    S.evalPoly (S.entryPoly idx₁ idx₂) x = x.1 idx₁ idx₂ := by
  rw [evalPoly, entryPoly, map_sum]
  have hrepr : (∑ c : S.CoordIdx, (S.coordBasis.repr x c) • (S.coordBasis c).1) idx₁ idx₂ =
      x.1 idx₁ idx₂ := by
    have h := congrArg Subtype.val (S.coordBasis.sum_repr x)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h
    exact congrFun (congrFun h idx₁) idx₂
  rw [← hrepr, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The upper-left block principal minor polynomial at block `j : Fin r`, i.e., the determinant
of the leading submatrix on blocks `0, ..., j`. -/
noncomputable def blockPrincipalMinorPoly (j : Fin r) : MvPolynomial S.CoordIdx ℝ :=
  Matrix.det (Matrix.of fun a b : {idx : S.BlockIdx // idx.1 ≤ j} => S.entryPoly a.1 b.1)

/-- Evaluating `S.blockPrincipalMinorPoly j` at `x` gives the determinant of the upper-left
block submatrix of `x` on blocks `≤ j`. -/
@[simp]
theorem evalPoly_blockPrincipalMinorPoly (j : Fin r) (x : S.ambientSpace) :
    S.evalPoly (S.blockPrincipalMinorPoly j) x =
      Matrix.det (x.1.submatrix (Subtype.val : {idx : S.BlockIdx // idx.1 ≤ j} → S.BlockIdx)
        Subtype.val) := by
  rw [evalPoly, blockPrincipalMinorPoly, RingHom.map_det]
  congr 1
  ext a b
  exact S.evalPoly_entryPoly a.1 b.1 x

/-- Specification of the basic relative invariants `Δ_1, ..., Δ_r` and degree matrix `σ` of
an Ishi system `S` (Nakashima, Section 2). -/
def IsBasicRelativeInvariants
    (Δ : Fin r → MvPolynomial S.CoordIdx ℝ) (σ : Matrix (Fin r) (Fin r) ℕ) : Prop :=
  (∀ j, Irreducible (Δ j)) ∧
  (∀ j, ∃ χ : (h : Matrix S.BlockIdx S.BlockIdx ℝ) → S.IsLowerMat h → ℝ,
    (∀ h hh, χ h hh ≠ 0) ∧
    ∀ h hh (x : S.ambientSpace) (hx : h * x.1 * hᵀ ∈ S.ambientSpace),
      S.evalPoly (Δ j) ⟨h * x.1 * hᵀ, hx⟩ = χ h hh * S.evalPoly (Δ j) x) ∧
  (∀ x : S.ambientSpace, x ∈ S.cone ↔ ∀ j, 0 < S.evalPoly (Δ j) x) ∧
  (∀ j (d : Fin r → ℝ), S.evalPoly (Δ j) (S.diagElem d) = ∏ k : Fin r, d k ^ σ j k) ∧
  (∀ j, (Δ j).IsHomogeneous (∑ k : Fin r, σ j k)) ∧
  (∀ j, σ j j = 1) ∧
  (∀ j k : Fin r, j < k → σ j k = 0) ∧
  (∀ hr : 0 < r, Δ ⟨0, hr⟩ = MvPolynomial.X (Sum.inl ⟨0, hr⟩)) ∧
  (∀ j, Δ j ∣ S.blockPrincipalMinorPoly j)

/-- Unfolding lemma for `IsBasicRelativeInvariants`. -/
theorem isBasicRelativeInvariants_iff
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ} :
    S.IsBasicRelativeInvariants Δ σ ↔
      (∀ j, Irreducible (Δ j)) ∧
      (∀ j, ∃ χ : (h : Matrix S.BlockIdx S.BlockIdx ℝ) → S.IsLowerMat h → ℝ,
        (∀ h hh, χ h hh ≠ 0) ∧
        ∀ h hh (x : S.ambientSpace) (hx : h * x.1 * hᵀ ∈ S.ambientSpace),
          S.evalPoly (Δ j) ⟨h * x.1 * hᵀ, hx⟩ = χ h hh * S.evalPoly (Δ j) x) ∧
      (∀ x : S.ambientSpace, x ∈ S.cone ↔ ∀ j, 0 < S.evalPoly (Δ j) x) ∧
      (∀ j (d : Fin r → ℝ), S.evalPoly (Δ j) (S.diagElem d) = ∏ k : Fin r, d k ^ σ j k) ∧
      (∀ j, (Δ j).IsHomogeneous (∑ k : Fin r, σ j k)) ∧
      (∀ j, σ j j = 1) ∧
      (∀ j k : Fin r, j < k → σ j k = 0) ∧
      (∀ hr : 0 < r, Δ ⟨0, hr⟩ = MvPolynomial.X (Sum.inl ⟨0, hr⟩)) ∧
      (∀ j, Δ j ∣ S.blockPrincipalMinorPoly j) := by
  rfl

/-- Equation `(deg Δ_1, ..., deg Δ_r)ᵀ = σ (1, ..., 1)ᵀ` for basic relative invariants. -/
theorem IsBasicRelativeInvariants.totalDegree_eq
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ}
    (hΔ : S.IsBasicRelativeInvariants Δ σ) (j : Fin r) :
    (Δ j).totalDegree = ∑ k : Fin r, σ j k := by
  exact (hΔ.2.2.2.2.1 j).totalDegree (hΔ.1 j).ne_zero

end IshiSystem

/-! ### Section 3: Basis-Invariance of Polynomial Properties -/

section BasisChange

variable {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def basisChangeAlgHom [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    MvPolynomial ι₁ ℝ →ₐ[ℝ] MvPolynomial ι₂ ℝ :=
  MvPolynomial.aeval fun i => ∑ j : ι₂, MvPolynomial.C (b₁.repr (b₂ j) i) * MvPolynomial.X j

private theorem basisChangeAlgHom_C [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) (c : ℝ) :
    basisChangeAlgHom b₁ b₂ (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [basisChangeAlgHom, MvPolynomial.algebraMap_eq]

private theorem basisChangeAlgHom_comp [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    (basisChangeAlgHom b₂ b₁).comp (basisChangeAlgHom b₁ b₂) =
      AlgHom.id ℝ (MvPolynomial ι₁ ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, basisChangeAlgHom, MvPolynomial.aeval_X,
    map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  calc
    ∑ j : ι₂, MvPolynomial.C (b₁.repr (b₂ j) i) *
        ∑ k : ι₁, MvPolynomial.C (b₂.repr (b₁ k) j) * MvPolynomial.X k
      = ∑ k : ι₁, (∑ j : ι₂, MvPolynomial.C (b₁.repr (b₂ j) i * b₂.repr (b₁ k) j)) *
          MvPolynomial.X k := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul]
    _ = ∑ k : ι₁, MvPolynomial.C (b₁.repr (b₁ k) i) * MvPolynomial.X k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [← map_sum]
        congr 1
        have h := congrArg (b₁.coord i) (b₂.sum_repr (b₁ k))
        simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul] at h
        rw [← h]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = MvPolynomial.X i := by
        classical
        simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Polynomial change-of-basis algebra equivalence between coordinate rings of two finite
bases of `V`. -/
noncomputable def basisChangeAlgEquiv [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    MvPolynomial ι₁ ℝ ≃ₐ[ℝ] MvPolynomial ι₂ ℝ :=
  AlgEquiv.ofAlgHom (basisChangeAlgHom b₁ b₂) (basisChangeAlgHom b₂ b₁)
    (basisChangeAlgHom_comp b₂ b₁) (basisChangeAlgHom_comp b₁ b₂)

/-- Formula for `basisChangeAlgEquiv` on coordinate variables. -/
@[simp]
theorem basisChangeAlgEquiv_X [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) (i : ι₁) :
    basisChangeAlgEquiv b₁ b₂ (MvPolynomial.X i) =
      ∑ j : ι₂, MvPolynomial.C (b₁.repr (b₂ j) i) * MvPolynomial.X j := by
  simp [basisChangeAlgEquiv, basisChangeAlgHom]

/-- Symmetry of `basisChangeAlgEquiv`. -/
@[simp]
theorem basisChangeAlgEquiv_symm [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    (basisChangeAlgEquiv b₁ b₂).symm = basisChangeAlgEquiv b₂ b₁ := by
  rfl

/-- Change of basis preserves polynomial evaluation at every vector `x : V`. -/
theorem eval_basisChangeAlgEquiv [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V)
    (p : MvPolynomial ι₁ ℝ) (x : V) :
    MvPolynomial.eval (b₂.repr x) (basisChangeAlgEquiv b₁ b₂ p) =
      MvPolynomial.eval (b₁.repr x) p := by
  let f₁ : MvPolynomial ι₁ ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval (b₂.repr x)).comp (basisChangeAlgEquiv b₁ b₂).toAlgHom
  let f₂ : MvPolynomial ι₁ ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval (b₁.repr x)
  have heq : f₁ = f₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [f₁, f₂, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      basisChangeAlgEquiv_X, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    have h := congrArg (b₁.coord i) (b₂.sum_repr x)
    simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact AlgHom.congr_fun heq p

/-- Change of basis preserves irreducibility of polynomials. -/
theorem irreducible_basisChangeAlgEquiv_iff [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) (p : MvPolynomial ι₁ ℝ) :
    Irreducible (basisChangeAlgEquiv b₁ b₂ p) ↔ Irreducible p := by
  exact MulEquiv.irreducible_iff (basisChangeAlgEquiv b₁ b₂)

private theorem isHomogeneous_basisChangeAlgHom [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) {p : MvPolynomial ι₁ ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (basisChangeAlgHom b₁ b₂ p).IsHomogeneous d := by
  have hX : ∀ i : ι₁, (basisChangeAlgHom b₁ b₂ (MvPolynomial.X i)).IsHomogeneous 1 := fun i => by
    simp only [basisChangeAlgHom, MvPolynomial.aeval_X]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (MvPolynomial.isHomogeneous_X ℝ j).C_mul _
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, basisChangeAlgHom_C]
  simp only [map_pow]
  have hprod : (m.prod fun i k => (basisChangeAlgHom b₁ b₂ (MvPolynomial.X i)) ^ k).IsHomogeneous
      (∑ i ∈ m.support, m i) := by
    classical
    change (∏ i ∈ m.support, (basisChangeAlgHom b₁ b₂ (MvPolynomial.X i)) ^ m i).IsHomogeneous
      (∑ i ∈ m.support, m i)
    induction m.support using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one ι₂ ℝ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (by simpa using (hX a).pow (m a) :
        ((basisChangeAlgHom b₁ b₂ (MvPolynomial.X a)) ^ m a).IsHomogeneous (m a)).mul ih
  rw [hdeg] at hprod
  exact hprod.C_mul _

/-- Change of basis preserves homogeneity of degree `d`. -/
theorem isHomogeneous_basisChangeAlgEquiv_iff [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) (p : MvPolynomial ι₁ ℝ) (d : ℕ) :
    (basisChangeAlgEquiv b₁ b₂ p).IsHomogeneous d ↔ p.IsHomogeneous d := by
  constructor
  · intro hp
    have h := isHomogeneous_basisChangeAlgHom b₂ b₁ hp
    have hcomp : basisChangeAlgHom b₂ b₁ (basisChangeAlgEquiv b₁ b₂ p) = p :=
      AlgHom.congr_fun (basisChangeAlgHom_comp b₁ b₂) p
    rwa [hcomp] at h
  · exact isHomogeneous_basisChangeAlgHom b₁ b₂

private theorem totalDegree_finset_sum_le {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℝ) :
    (∑ a ∈ s, f a).totalDegree ≤ s.sup (fun a => (f a).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (sup_le_sup_left ih _)

private theorem totalDegree_finset_prod_le {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℝ) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_basisChangeAlgHom_le [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) (p : MvPolynomial ι₁ ℝ) :
    (basisChangeAlgHom b₁ b₂ p).totalDegree ≤ p.totalDegree := by
  have hX : ∀ i : ι₁, (basisChangeAlgHom b₁ b₂ (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (isHomogeneous_basisChangeAlgHom b₁ b₂ (MvPolynomial.isHomogeneous_X ℝ i)).totalDegree_le
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  have hle : ∑ i ∈ m.support, m i ≤ p.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, basisChangeAlgHom_C]
  simp only [map_pow]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hle)
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hX i))

/-- Change of basis preserves the total degree of polynomials. -/
theorem totalDegree_basisChangeAlgEquiv [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) (p : MvPolynomial ι₁ ℝ) :
    (basisChangeAlgEquiv b₁ b₂ p).totalDegree = p.totalDegree := by
  apply le_antisymm
  · exact totalDegree_basisChangeAlgHom_le b₁ b₂ p
  · have h := totalDegree_basisChangeAlgHom_le b₂ b₁ (basisChangeAlgEquiv b₁ b₂ p)
    have hcomp : basisChangeAlgHom b₂ b₁ (basisChangeAlgEquiv b₁ b₂ p) = p :=
      AlgHom.congr_fun (basisChangeAlgHom_comp b₁ b₂) p
    rwa [hcomp] at h

end BasisChange

end Papers.arxiv_2405_09089
