module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "K-biframes in Hilbert spaces", arXiv:2402.08997, https://arxiv.org/abs/2402.08997. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2402_08997.Defs
public import Papers.arxiv_2402_08997.Preliminaries

import PaperLib.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Operators on `$K$`-Biframes in Hilbert Spaces

This module formalizes Section 4 of Abdelilah Karara and Mohamed Rossafi, *$K$-biframes in
Hilbert spaces* (`arXiv:2402.08997`):

* A finite-dimensional example on `EuclideanSpace ℂ (Fin 4)` where `(X, Y)` is a Parseval
  `$K$`-biframe whose biframe operator has diagonal matrix `diag(2, 1, 1, 0)` (hence singular,
  with determinant `0` and `¬ IsUnit (biframeCLM X Y)`).
* Closed-range `$K$`-biframe lower bounds on `K.range`: for closed-range `K`, the restriction
  `(biframeCLM X Y).domRestrict K.range` is bounded below, injective with closed range, and
  continuously linearly equivalent onto its range `S(R(K))`, and its compression onto `K.range`
  is invertible (`IsUnit`).
* Operator-theoretic preservation and invertibility results: closed-range operators `T` preserving
  the `$K$`-biframe property via `(T ∘ X, T ∘ Y)` are surjective when `K` has dense range;
  closed-range operators commuting with `K` restrict to a `$K$`-biframe on `T.range`; simultaneous
  `$K$`-biframe preservation by `T` and `T†` yields invertibility (`IsUnit T`); and co-isometries
  commuting with `K` preserve `$K$`-biframes with the same bounds `(A, B)`.

## Main declarations (`Papers.arxiv_2402_08997`)

* `ex41K`, `ex41X`, `ex41Y`, `isParsevalKBiframe_ex41`, `isKBiframeWith_ex41`, `isKBiframe_ex41`,
  `biframeCLM_ex41_apply`, `toMatrix_biframeCLM_ex41`, `det_toMatrix_biframeCLM_ex41`,
  `not_isUnit_biframeCLM_ex41`: finite-dimensional singular biframe operator example.
* `biframeCLM_range_bounds_of_ne_zero`, `biframeCLM_domRestrict_boundedBelow`,
  `biframeCLM_domRestrict_injective_and_isClosed_range`, `biframeCLM_domRestrict_equiv_range`,
  `biframeCLM_compression_isUnit`: boundedness below, equivalence onto the image, and
  compression invertibility on `K.range`.
* `surjective_of_isKBiframe_comp`: surjectivity of closed-range `T` when `(T ∘ X, T ∘ Y)` is a
  `$K$`-biframe for dense-range `K`.
* `mapsTo_range_of_commute`, `isKBiframeWith_restrict_range_of_ne_zero`,
  `isKBiframe_restrict_range`, `forall_mem_range_biframe_bounds`,
  `forall_mem_range_biframe_bounds_of_commute_adjoint`: restriction of `(T ∘ X, T ∘ Y)` as a
  `$K$`-biframe on `T.range` when `T ∘L K = K ∘L T`.
* `isUnit_of_isKBiframe_comp_of_adjoint`: invertibility of closed-range `T` when both
  `(T ∘ X, T ∘ Y)` and `(T† ∘ X, T† ∘ Y)` are `$K$`-biframes for dense-range `K`.
* `isKBiframeWith_comp_of_isometry_adjoint`, `isKBiframe_comp_of_isometry_adjoint`,
  `isKBiframe_comp_of_comp_adjoint_eq_one`: preservation under co-isometries commuting with `K`.

## Source correspondence (`arXiv:2402.08997`)

* Section 4, Example 4.1: `ex41K`, `ex41X`, `ex41Y`, `isParsevalKBiframe_ex41`,
  `isKBiframeWith_ex41`, `isKBiframe_ex41`, `biframeCLM_ex41_apply`,
  `toMatrix_biframeCLM_ex41`, `det_toMatrix_biframeCLM_ex41`, `not_isUnit_biframeCLM_ex41`.
* Section 4, Theorem 4.2: `biframeCLM_range_bounds_of_ne_zero`,
  `biframeCLM_domRestrict_boundedBelow`, `biframeCLM_domRestrict_injective_and_isClosed_range`,
  `biframeCLM_domRestrict_equiv_range`, `biframeCLM_compression_isUnit`.
* Section 4, Theorem 4.3: `surjective_of_isKBiframe_comp`.
* Section 4, Theorem 4.4: `mapsTo_range_of_commute`,
  `isKBiframeWith_restrict_range_of_ne_zero`, `isKBiframe_restrict_range`,
  `forall_mem_range_biframe_bounds`, `forall_mem_range_biframe_bounds_of_commute_adjoint`.
* Section 4, Theorem 4.5: `isUnit_of_isKBiframe_comp_of_adjoint`.
* Section 4, Theorem 4.6: `isKBiframeWith_comp_of_isometry_adjoint`,
  `isKBiframe_comp_of_isometry_adjoint`, `isKBiframe_comp_of_comp_adjoint_eq_one`.

## Formalization Notes and generalizations

* In Theorem 4.2, the source paper states that `S|_{R(K)} : R(K) → R(S)` is invertible on
  `R(K)`. In general `R(K)` need not be `S`-invariant and `S(R(K))` can be a proper subspace of
  `R(S)`; the true unconditional conclusions are that `S|_{R(K)} : R(K) → S(R(K))` is a
  continuous linear equivalence onto its image `S(R(K))` and the compression `P_{R(K)} ∘ S|_{R(K)}`
  is invertible (`IsUnit`) on `R(K)`.
* In the proof of Theorem 4.4, the identity `K* x = (T+)* T* K* x` for `x ∈ R(T)` only holds
  after orthogonal projection onto `R(T)` (`P_{R(T)}(K* x) = (T+)* T* K* x`), unless `K*` maps
  `R(T)` into itself. Since `(K|_{R(T)})* x = P_{R(T)}(K* x)`, the theorem statement itself
  (`(T ∘ X, T ∘ Y)` is a `K|_{R(T)}`-biframe on `R(T)`) holds unconditionally.
* Theorems 4.3, 4.5, and 4.6 strictly generalize the source statements by omitting unused
  hypotheses (`IsKBiframe K X Y` in Theorems 4.3 and 4.5, and `Dense (K.range : Set H)` in
  Theorem 4.6).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08997

section ExampleSection

private def c4BasisVec (i : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  EuclideanSpace.basisFun (Fin 4) ℂ i

private lemma c4BasisVec_apply (i j : Fin 4) :
    c4BasisVec i j = if i = j then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [c4BasisVec, EuclideanSpace.basisFun_apply]

private lemma inner_c4BasisVec_left (i : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) :
    ⟪c4BasisVec i, x⟫_ℂ = x i :=
  EuclideanSpace.basisFun_inner (Fin 4) ℂ x i

private lemma inner_c4BasisVec_right (i : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) :
    ⟪x, c4BasisVec i⟫_ℂ = star (x i) := by
  rw [← inner_conj_symm, inner_c4BasisVec_left]
  rfl

/-- The operator `K : ℂ⁴ →L[ℂ] ℂ⁴` sending `e₀ ↦ e₀`, `e₁ ↦ e₀`, `e₂ ↦ e₁`, `e₃ ↦ e₂`. -/
@[expose] def ex41K : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 2, x 3, 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [add_add_add_comm]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [mul_add] }

@[simp]
theorem ex41K_apply (x : EuclideanSpace ℂ (Fin 4)) :
    ex41K x = WithLp.toLp 2 ![x 0 + x 1, x 2, x 3, 0] := by
  rfl

/-- Action of `ex41K` on the first standard basis vector `e₀`. -/
theorem ex41K_basis_zero :
    ex41K (EuclideanSpace.basisFun (Fin 4) ℂ 0) = EuclideanSpace.basisFun (Fin 4) ℂ 0 := by
  ext i
  fin_cases i <;> simp [ex41K_apply, EuclideanSpace.basisFun_apply]

/-- Action of `ex41K` on the second standard basis vector `e₁`. -/
theorem ex41K_basis_one :
    ex41K (EuclideanSpace.basisFun (Fin 4) ℂ 1) = EuclideanSpace.basisFun (Fin 4) ℂ 0 := by
  ext i
  fin_cases i <;> simp [ex41K_apply, EuclideanSpace.basisFun_apply]

/-- Action of `ex41K` on the third standard basis vector `e₂`. -/
theorem ex41K_basis_two :
    ex41K (EuclideanSpace.basisFun (Fin 4) ℂ 2) = EuclideanSpace.basisFun (Fin 4) ℂ 1 := by
  ext i
  fin_cases i <;> simp [ex41K_apply, EuclideanSpace.basisFun_apply]

/-- Action of `ex41K` on the fourth standard basis vector `e₃`. -/
theorem ex41K_basis_three :
    ex41K (EuclideanSpace.basisFun (Fin 4) ℂ 3) = EuclideanSpace.basisFun (Fin 4) ℂ 2 := by
  ext i
  fin_cases i <;> simp [ex41K_apply, EuclideanSpace.basisFun_apply]

/-- First family `X = (e₀, e₀, 2 e₁, 3 e₂)` on `EuclideanSpace ℂ (Fin 4)`. -/
@[expose] def ex41X : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | 0 => EuclideanSpace.basisFun (Fin 4) ℂ 0
  | 1 => EuclideanSpace.basisFun (Fin 4) ℂ 0
  | 2 => (2 : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 1
  | 3 => (3 : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 2

/-- Second family `Y = (e₀, e₀, (1 / 2) e₁, (1 / 3) e₂)` on `EuclideanSpace ℂ (Fin 4)`. -/
@[expose] def ex41Y : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | 0 => EuclideanSpace.basisFun (Fin 4) ℂ 0
  | 1 => EuclideanSpace.basisFun (Fin 4) ℂ 0
  | 2 => (1 / 2 : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 1
  | 3 => (1 / 3 : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 2

/-- Coordinate action of the adjoint `ex41K.adjoint`. -/
theorem ex41_adjoint_apply (x : EuclideanSpace ℂ (Fin 4)) (j : Fin 4) :
    (ex41K.adjoint x) j = ![x 0, x 0, x 1, x 2] j := by
  have hcoord : (ex41K.adjoint x) j = ⟪ex41K (EuclideanSpace.basisFun (Fin 4) ℂ j), x⟫_ℂ := by
    rw [← EuclideanSpace.basisFun_inner (Fin 4) ℂ (ex41K.adjoint x) j, adjoint_inner_right]
  rw [hcoord]
  fin_cases j
  · dsimp; rw [ex41K_basis_zero, EuclideanSpace.basisFun_inner]
  · dsimp; rw [ex41K_basis_one, EuclideanSpace.basisFun_inner]
  · dsimp; rw [ex41K_basis_two, EuclideanSpace.basisFun_inner]
  · dsimp; rw [ex41K_basis_three, EuclideanSpace.basisFun_inner]

/-- Explicit norm-squared formula `‖ex41K† x‖² = 2 ‖x 0‖² + ‖x 1‖² + ‖x 2‖²`. -/
theorem ex41_norm_adjoint_sq (x : EuclideanSpace ℂ (Fin 4)) :
    ‖ex41K.adjoint x‖ ^ 2 = 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [ex41_adjoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma mul_conj_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Explicit biframe quadratic-form evaluation for `(ex41X, ex41Y)`. -/
theorem ex41_tsum_eq (x : EuclideanSpace ℂ (Fin 4)) :
    (∑' i : Fin 4, ⟪ex41X i, x⟫_ℂ * ⟪x, ex41Y i⟫_ℂ) =
      (((2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 : ℝ) : ℂ)) := by
  rw [tsum_fintype, Fin.sum_univ_four]
  have h0 : ⟪ex41X 0, x⟫_ℂ * ⟪x, ex41Y 0⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪c4BasisVec 0, x⟫_ℂ * ⟪x, c4BasisVec 0⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ)
    rw [inner_c4BasisVec_left, inner_c4BasisVec_right, mul_conj_eq_norm_sq]
  have h1 : ⟪ex41X 1, x⟫_ℂ * ⟪x, ex41Y 1⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪c4BasisVec 0, x⟫_ℂ * ⟪x, c4BasisVec 0⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ)
    rw [inner_c4BasisVec_left, inner_c4BasisVec_right, mul_conj_eq_norm_sq]
  have h2 : ⟪ex41X 2, x⟫_ℂ * ⟪x, ex41Y 2⟫_ℂ = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪(2 : ℂ) • c4BasisVec 1, x⟫_ℂ * ⟪x, (1 / 2 : ℂ) • c4BasisVec 1⟫_ℂ =
      ((‖x 1‖ ^ 2 : ℝ) : ℂ)
    rw [inner_smul_left, inner_smul_right, inner_c4BasisVec_left, inner_c4BasisVec_right]
    have hcoeff : (starRingEnd ℂ) (2 : ℂ) * (1 / 2 : ℂ) = 1 := by
      simp only [map_ofNat]
      norm_num
    calc ((starRingEnd ℂ) (2 : ℂ) * x 1) * ((1 / 2 : ℂ) * star (x 1))
        = ((starRingEnd ℂ) (2 : ℂ) * (1 / 2 : ℂ)) * (x 1 * star (x 1)) := by ring
      _ = 1 * ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by rw [hcoeff, mul_conj_eq_norm_sq]
      _ = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := one_mul _
  have h3 : ⟪ex41X 3, x⟫_ℂ * ⟪x, ex41Y 3⟫_ℂ = ((‖x 2‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪(3 : ℂ) • c4BasisVec 2, x⟫_ℂ * ⟪x, (1 / 3 : ℂ) • c4BasisVec 2⟫_ℂ =
      ((‖x 2‖ ^ 2 : ℝ) : ℂ)
    rw [inner_smul_left, inner_smul_right, inner_c4BasisVec_left, inner_c4BasisVec_right]
    have hcoeff : (starRingEnd ℂ) (3 : ℂ) * (1 / 3 : ℂ) = 1 := by
      simp only [map_ofNat]
      norm_num
    calc ((starRingEnd ℂ) (3 : ℂ) * x 2) * ((1 / 3 : ℂ) * star (x 2))
        = ((starRingEnd ℂ) (3 : ℂ) * (1 / 3 : ℂ)) * (x 2 * star (x 2)) := by ring
      _ = 1 * ((‖x 2‖ ^ 2 : ℝ) : ℂ) := by rw [hcoeff, mul_conj_eq_norm_sq]
      _ = ((‖x 2‖ ^ 2 : ℝ) : ℂ) := one_mul _
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- The concrete pair `(ex41X, ex41Y)` is a Parseval `ex41K`-biframe on `ℂ⁴`. -/
theorem isParsevalKBiframe_ex41 : IsParsevalKBiframe ex41K ex41X ex41Y := by
  rw [isParsevalKBiframe_iff, isTightKBiframe_iff]
  refine ⟨zero_lt_one, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [ex41_tsum_eq, one_mul, ex41_norm_adjoint_sq]

/-- The pair `(ex41X, ex41Y)` is an `ex41K`-biframe on `ℂ⁴` with bounds `(1, 2)`. -/
theorem isKBiframeWith_ex41 : IsKBiframeWith ex41K ex41X ex41Y 1 2 := by
  rw [isKBiframeWith_iff]
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
  · rw [ex41_tsum_eq, one_mul, ex41_norm_adjoint_sq]
  · rw [ex41_tsum_eq]
    have hnorm : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hle : 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
      rw [hnorm]
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖]
    exact_mod_cast hle

/-- The pair `(ex41X, ex41Y)` is an `ex41K`-biframe on `ℂ⁴`. -/
theorem isKBiframe_ex41 : IsKBiframe ex41K ex41X ex41Y :=
  isKBiframeWith_ex41.isKBiframe

/-- Coordinate action of the biframe operator `biframeCLM ex41X ex41Y` on `ℂ⁴`. -/
theorem biframeCLM_ex41_apply (x : EuclideanSpace ℂ (Fin 4)) :
    biframeCLM ex41X ex41Y x = WithLp.toLp 2 ![2 * x 0, x 1, x 2, 0] := by
  rw [biframeCLM_apply_eq_tsum isKBiframeWith_ex41.isUpperBiframeWith x, tsum_fintype,
    Fin.sum_univ_four]
  change (⟪c4BasisVec 0, x⟫_ℂ • c4BasisVec 0 + ⟪c4BasisVec 0, x⟫_ℂ • c4BasisVec 0 +
      ⟪(2 : ℂ) • c4BasisVec 1, x⟫_ℂ • ((1 / 2 : ℂ) • c4BasisVec 1) +
      ⟪(3 : ℂ) • c4BasisVec 2, x⟫_ℂ • ((1 / 3 : ℂ) • c4BasisVec 2)) =
    WithLp.toLp 2 ![2 * x 0, x 1, x 2, 0]
  ext i
  fin_cases i <;>
    simp [inner_smul_left, map_ofNat, inner_c4BasisVec_left, c4BasisVec_apply] <;> ring

/-- In the standard orthonormal basis of `ℂ⁴`, `biframeCLM ex41X ex41Y` has matrix
`diag(2, 1, 1, 0)`. -/
theorem toMatrix_biframeCLM_ex41 :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
        (biframeCLM ex41X ex41Y : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) =
      Matrix.diagonal ![(2 : ℂ), 1, 1, 0] := by
  ext i j
  rw [LinearMap.toMatrix_apply, coe_coe, OrthonormalBasis.coe_toBasis]
  change (EuclideanSpace.basisFun (Fin 4) ℂ).repr
      (biframeCLM ex41X ex41Y (c4BasisVec j)) i =
    Matrix.diagonal ![(2 : ℂ), 1, 1, 0] i j
  rw [EuclideanSpace.basisFun_repr, biframeCLM_ex41_apply]
  fin_cases i <;> fin_cases j <;> simp [c4BasisVec_apply]

/-- The determinant of the matrix of `biframeCLM ex41X ex41Y` is `0`. -/
theorem det_toMatrix_biframeCLM_ex41 :
    Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
      (biframeCLM ex41X ex41Y : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4))) = 0 := by
  rw [toMatrix_biframeCLM_ex41, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-- The biframe operator `biframeCLM ex41X ex41Y` is not invertible. -/
theorem not_isUnit_biframeCLM_ex41 : ¬ IsUnit (biframeCLM ex41X ex41Y) := by
  intro hu
  have hinj : Function.Injective (biframeCLM ex41X ex41Y) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  have hzero : biframeCLM ex41X ex41Y (c4BasisVec 3) = biframeCLM ex41X ex41Y 0 := by
    rw [map_zero, biframeCLM_ex41_apply]
    ext i
    fin_cases i <;> simp [c4BasisVec_apply]
  have heq : c4BasisVec 3 = 0 := hinj hzero
  have h3 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 3) heq
  simp [c4BasisVec_apply] at h3

end ExampleSection

section Section4Theorems

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_le_norm_moorePenrose_mul_norm_adjoint {K : H →L[ℂ] H}
    (hK : IsClosed (K.range : Set H)) {x : H} (hx : x ∈ K.range) :
    ‖x‖ ≤ ‖K.moorePenrose hK‖ * ‖K.adjoint x‖ := by
  have : CompleteSpace K.range := hK.completeSpace_coe
  have hadj : (K.moorePenrose hK).adjoint ∘L K.adjoint = K.range.starProjection := by
    rw [← adjoint_comp, K.comp_moorePenrose_eq_starProjection_range hK,
      (isSelfAdjoint_starProjection K.range).adjoint_eq]
  have hx_eq : (K.moorePenrose hK).adjoint (K.adjoint x) = x := by
    rw [← comp_apply, hadj, K.range.starProjection_eq_self_iff.mpr hx]
  calc ‖x‖ = ‖(K.moorePenrose hK).adjoint (K.adjoint x)‖ := by rw [hx_eq]
    _ ≤ ‖(K.moorePenrose hK).adjoint‖ * ‖K.adjoint x‖ :=
        (K.moorePenrose hK).adjoint.le_opNorm _
    _ = ‖K.moorePenrose hK‖ * ‖K.adjoint x‖ := by
        rw [LinearIsometryEquiv.norm_map]

private lemma norm_moorePenrose_pos_of_ne_zero {K : H →L[ℂ] H}
    (hK : IsClosed (K.range : Set H)) (hKne : K ≠ 0) :
    0 < ‖K.moorePenrose hK‖ := by
  have hnot : ∃ u : H, K u ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hKne (ContinuousLinearMap.ext h0)
  obtain ⟨u, hu⟩ := hnot
  have hle := norm_le_norm_moorePenrose_mul_norm_adjoint hK (LinearMap.mem_range_self _ u)
  have hne : ‖K.moorePenrose hK‖ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hle
    exact hu (norm_le_zero_iff.mp hle)
  exact lt_of_le_of_ne (norm_nonneg _) hne.symm

private lemma exists_pos_sq_le_norm_adjoint_sq_on_range {K : H →L[ℂ] H}
    (hK : IsClosed (K.range : Set H)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K.range, c * ‖x‖ ^ 2 ≤ ‖K.adjoint x‖ ^ 2 := by
  by_cases hK0 : K = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp [hK0]
  · have hpos : 0 < ‖K.moorePenrose hK‖ := norm_moorePenrose_pos_of_ne_zero hK hK0
    refine ⟨‖K.moorePenrose hK‖⁻¹ ^ 2, by positivity, fun x hx ↦ ?_⟩
    have hle := norm_le_norm_moorePenrose_mul_norm_adjoint hK hx
    have hdiv : ‖K.moorePenrose hK‖⁻¹ * ‖x‖ ≤ ‖K.adjoint x‖ := by
      rw [inv_mul_eq_div, div_le_iff₀ hpos]
      simpa only [mul_comm] using hle
    have hsq : (‖K.moorePenrose hK‖⁻¹ * ‖x‖) ^ 2 ≤ ‖K.adjoint x‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _))
        (norm_nonneg _)).mpr hdiv
    simpa only [mul_pow] using hsq

/-- Explicit quadratic-form and norm bounds for `biframeCLM X Y` on `K.range` when `K ≠ 0` has
closed range and `(X, Y)` is an `(A, B)`-`K`-biframe. -/
theorem biframeCLM_range_bounds_of_ne_zero {K : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ}
    (hKne : K ≠ 0) (hK : IsClosed (K.range : Set H)) (hXY : IsKBiframeWith K X Y A B) :
    0 < ‖K.moorePenrose hK‖ ∧ ∀ x ∈ K.range,
      A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ (⟪x, biframeCLM X Y x⟫_ℂ).re ∧
      (⟪x, biframeCLM X Y x⟫_ℂ).re ≤ B * ‖x‖ ^ 2 ∧
      A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖ ≤ ‖biframeCLM X Y x‖ ∧
      ‖biframeCLM X Y x‖ ≤ B * ‖x‖ := by
  have hpos : 0 < ‖K.moorePenrose hK‖ := norm_moorePenrose_pos_of_ne_zero hK hKne
  have hupper := hXY.isUpperBiframeWith
  have hop := opNorm_biframeCLM_le hupper
  refine ⟨hpos, fun x hx ↦ ?_⟩
  have hle := norm_le_norm_moorePenrose_mul_norm_adjoint hK hx
  have hdiv : ‖K.moorePenrose hK‖⁻¹ * ‖x‖ ≤ ‖K.adjoint x‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    simpa only [mul_comm] using hle
  have hsq : ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ ‖K.adjoint x‖ ^ 2 := by
    have := (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _))
      (norm_nonneg _)).mpr hdiv
    simpa only [mul_pow] using this
  have hkb := (isKBiframeWith_iff.mp hXY).2.2 x
  have hre_low : A * ‖K.adjoint x‖ ^ 2 ≤ (⟪x, biframeCLM X Y x⟫_ℂ).re := by
    rw [inner_biframeCLM_right hupper x]
    exact (Complex.le_def.mp hkb.2.1).1
  have hre_high : (⟪x, biframeCLM X Y x⟫_ℂ).re ≤ B * ‖x‖ ^ 2 := by
    rw [inner_biframeCLM_right hupper x]
    exact (Complex.le_def.mp hkb.2.2).1
  have hlow : A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ (⟪x, biframeCLM X Y x⟫_ℂ).re := by
    have hApos : 0 < A := (isKBiframeWith_iff.mp hXY).1
    nlinarith [hsq, hre_low]
  have hnorm_low : A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖ ≤ ‖biframeCLM X Y x‖ := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hcs : (⟪x, biframeCLM X Y x⟫_ℂ).re ≤ ‖x‖ * ‖biframeCLM X Y x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm x _)
      have hmul : ‖x‖ * (A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖) ≤
          ‖x‖ * ‖biframeCLM X Y x‖ := by
        calc ‖x‖ * (A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖)
            = A * ‖K.moorePenrose hK‖⁻¹ ^ 2 * ‖x‖ ^ 2 := by ring
          _ ≤ (⟪x, biframeCLM X Y x⟫_ℂ).re := hlow
          _ ≤ ‖x‖ * ‖biframeCLM X Y x‖ := hcs
      exact le_of_mul_le_mul_left hmul hxpos
  have hnorm_high : ‖biframeCLM X Y x‖ ≤ B * ‖x‖ :=
    ((biframeCLM X Y).le_opNorm x).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
  exact ⟨hlow, hre_high, hnorm_low, hnorm_high⟩

/-- For closed-range `K` and a `K`-biframe `(X, Y)`, the restriction of `biframeCLM X Y` to
`K.range` is coercive and bounded below by a positive constant. -/
theorem biframeCLM_domRestrict_boundedBelow {K : H →L[ℂ] H} {X Y : ι → H}
    (hK : IsClosed (K.range : Set H)) (hXY : IsKBiframe K X Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K.range,
      c * ‖x‖ ^ 2 ≤ (⟪(x : H), biframeCLM X Y x⟫_ℂ).re ∧
      c * ‖x‖ ≤ ‖(biframeCLM X Y).domRestrict K.range x‖ := by
  obtain ⟨A, B, hAB⟩ := isKBiframe_iff.mp hXY
  obtain ⟨cK, hcKpos, hcK⟩ := exists_pos_sq_le_norm_adjoint_sq_on_range hK
  have hApos : 0 < A := (isKBiframeWith_iff.mp hAB).1
  have hupper := hAB.isUpperBiframeWith
  refine ⟨A * cK, mul_pos hApos hcKpos, fun x ↦ ?_⟩
  have hkb := (isKBiframeWith_iff.mp hAB).2.2 (x : H)
  have hre : A * ‖K.adjoint (x : H)‖ ^ 2 ≤ (⟪(x : H), biframeCLM X Y x⟫_ℂ).re := by
    rw [inner_biframeCLM_right hupper (x : H)]
    exact (Complex.le_def.mp hkb.2.1).1
  have hquad : (A * cK) * ‖x‖ ^ 2 ≤ (⟪(x : H), biframeCLM X Y x⟫_ℂ).re := by
    have hsub := hcK (x : H) x.2
    change (A * cK) * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), biframeCLM X Y x⟫_ℂ).re
    nlinarith [hsub, hre]
  refine ⟨hquad, ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hcs :
        (⟪(x : H), biframeCLM X Y x⟫_ℂ).re ≤ ‖x‖ * ‖(biframeCLM X Y).domRestrict K.range x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm (x : H) _)
    have hmul : ‖x‖ * ((A * cK) * ‖x‖) ≤ ‖x‖ * ‖(biframeCLM X Y).domRestrict K.range x‖ := by
      calc ‖x‖ * ((A * cK) * ‖x‖)
          = (A * cK) * ‖x‖ ^ 2 := by ring
        _ ≤ (⟪(x : H), biframeCLM X Y x⟫_ℂ).re := hquad
        _ ≤ ‖x‖ * ‖(biframeCLM X Y).domRestrict K.range x‖ := hcs
    exact le_of_mul_le_mul_left hmul hxpos

/-- For closed-range `K` and a `K`-biframe `(X, Y)`, the restricted operator
`(biframeCLM X Y).domRestrict K.range : K.range →L[ℂ] H` is injective with closed range. -/
theorem biframeCLM_domRestrict_injective_and_isClosed_range {K : H →L[ℂ] H} {X Y : ι → H}
    (hK : IsClosed (K.range : Set H)) (hXY : IsKBiframe K X Y) :
    Function.Injective ((biframeCLM X Y).domRestrict K.range) ∧
      IsClosed (((biframeCLM X Y).domRestrict K.range).range : Set H) := by
  have : CompleteSpace K.range := hK.completeSpace_coe
  obtain ⟨c, hcpos, hbounds⟩ := biframeCLM_domRestrict_boundedBelow hK hXY
  let L : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hcpos.le⟩
  have hanti : AntilipschitzWith L ((biframeCLM X Y).domRestrict K.range) :=
    ((biframeCLM X Y).domRestrict K.range).antilipschitz_of_bound fun x ↦ by
      rw [show (L : ℝ) = c⁻¹ from rfl, inv_mul_eq_div, le_div_iff₀ hcpos, mul_comm]
      exact (hbounds x).2
  refine ⟨hanti.injective, ?_⟩
  simpa only [LinearMap.coe_range, coe_coe] using
    hanti.isClosed_range ((biframeCLM X Y).domRestrict K.range).uniformContinuous

/-- For closed-range `K` and a `K`-biframe `(X, Y)`, the restriction of `biframeCLM X Y` to
`K.range` is a continuous linear equivalence from `K.range` onto its image
`((biframeCLM X Y).domRestrict K.range).range`. -/
theorem biframeCLM_domRestrict_equiv_range {K : H →L[ℂ] H} {X Y : ι → H}
    (hK : IsClosed (K.range : Set H)) (hXY : IsKBiframe K X Y) :
    ∃ e : K.range ≃L[ℂ] ((biframeCLM X Y).domRestrict K.range).range,
      ∀ x : K.range, (e x : H) = biframeCLM X Y x := by
  have : CompleteSpace K.range := hK.completeSpace_coe
  obtain ⟨hinj, hclosed⟩ := biframeCLM_domRestrict_injective_and_isClosed_range hK hXY
  have hcr : IsClosed (Set.range ((biframeCLM X Y).domRestrict K.range)) := by
    simpa only [LinearMap.coe_range, coe_coe] using hclosed
  let e := ((biframeCLM X Y).domRestrict K.range).equivRange hinj hcr
  refine ⟨e, fun x ↦ ?_⟩
  rfl

/-- For closed-range `K` and a `K`-biframe `(X, Y)`, the orthogonal compression of
`biframeCLM X Y` to `K.range` is invertible (`IsUnit`) on `K.range`. -/
theorem biframeCLM_compression_isUnit {K : H →L[ℂ] H} {X Y : ι → H}
    (hK : IsClosed (K.range : Set H)) (hXY : IsKBiframe K X Y) :
    let _inst : CompleteSpace ↥K.range := hK.completeSpace_coe
    IsUnit (K.range.orthogonalProjectionOnto.comp ((biframeCLM X Y).comp K.range.subtypeL)) := by
  intro _inst
  obtain ⟨c, hcpos, hbounds⟩ := biframeCLM_domRestrict_boundedBelow hK hXY
  let compOp : K.range →L[ℂ] K.range :=
    K.range.orthogonalProjectionOnto.comp ((biframeCLM X Y).comp K.range.subtypeL)
  let cNN : ℝ≥0 := ⟨c, hcpos.le⟩
  have hcNN : 0 < cNN := hcpos
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map compOp hcNN fun x ↦ ?_
  have hinner : ⟪compOp x, x⟫_ℂ = ⟪biframeCLM X Y x, (x : H)⟫_ℂ := by
    change ⟪K.range.orthogonalProjectionOnto (biframeCLM X Y (x : H)), x⟫_ℂ =
      ⟪biframeCLM X Y (x : H), (x : H)⟫_ℂ
    exact K.range.inner_orthogonalProjectionOnto_eq_of_mem_right x (biframeCLM X Y (x : H))
  have hquad := (hbounds x).1
  have hre : (⟪(x : H), biframeCLM X Y x⟫_ℂ).re = (⟪biframeCLM X Y x, (x : H)⟫_ℂ).re := by
    rw [← inner_conj_symm (biframeCLM X Y x) (x : H), Complex.conj_re]
  rw [hinner, mul_comm (‖x‖ ^ 2) (cNN : ℝ)]
  calc (cNN : ℝ) * ‖x‖ ^ 2
      ≤ (⟪(x : H), biframeCLM X Y x⟫_ℂ).re := hquad
    _ = (⟪biframeCLM X Y x, (x : H)⟫_ℂ).re := hre
    _ ≤ ‖⟪biframeCLM X Y x, (x : H)⟫_ℂ‖ := Complex.re_le_norm _

private lemma ker_adjoint_eq_bot_of_dense_range {K : H →L[ℂ] H}
    (hK : Dense (K.range : Set H)) : K.adjoint.ker = ⊥ := by
  have htop : K.range.topologicalClosure = ⊤ :=
    SetLike.coe_injective (by simpa [Submodule.topologicalClosure_coe] using hK.closure_eq)
  rw [← K.orthogonal_range, ← K.range.topologicalClosure_eq_top_iff]
  exact htop

/-- If `K` has dense range, `T` has closed range, and `(T ∘ X, T ∘ Y)` is a `K`-biframe, then
`T` is surjective. -/
theorem surjective_of_isKBiframe_comp {K T : H →L[ℂ] H} {X Y : ι → H}
    (hK : Dense (K.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hTXY : IsKBiframe K (T ∘ X) (T ∘ Y)) :
    Function.Surjective T := by
  obtain ⟨A, B, hAB⟩ := isKBiframe_iff.mp hTXY
  have hApos : 0 < A := (isKBiframeWith_iff.mp hAB).1
  have hKinj : Function.Injective K.adjoint :=
    LinearMap.ker_eq_bot.mp (ker_adjoint_eq_bot_of_dense_range hK)
  have hTadj_ker : T.adjoint.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, coe_coe] at hx
    have hzero_term : ∀ i : ι, ⟪(T ∘ X) i, x⟫_ℂ * ⟪x, (T ∘ Y) i⟫_ℂ = 0 := fun i ↦ by
      simp only [Function.comp_apply, ← T.adjoint_inner_right, hx, inner_zero_right, zero_mul]
    have hsum0 : (∑' i : ι, ⟪(T ∘ X) i, x⟫_ℂ * ⟪x, (T ∘ Y) i⟫_ℂ) = 0 := by
      simp only [hzero_term, tsum_zero]
    have hlow := (isKBiframeWith_iff.mp hAB).2.2 x |>.2.1
    rw [hsum0] at hlow
    have hle : A * ‖K.adjoint x‖ ^ 2 ≤ 0 := (Complex.le_def.mp hlow).1
    have hnorm0 : ‖K.adjoint x‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hApos) (sq_nonneg _))
    exact hKinj (by rw [norm_eq_zero.mp hnorm0, map_zero])
  have hrange : T.range = ⊤ := by
    calc T.range = T.range.topologicalClosure := hT.submodule_topologicalClosure_eq.symm
      _ = T.rangeᗮᗮ := T.range.orthogonal_orthogonal_eq_closure.symm
      _ = T.adjoint.kerᗮ := by rw [T.orthogonal_range]
      _ = ⊤ := by rw [hTadj_ker, Submodule.bot_orthogonal_eq_top]
  exact LinearMap.range_eq_top.mp hrange

omit [CompleteSpace H] in
/-- If `T ∘L K = K ∘L T`, then `K` maps `T.range` into itself. -/
theorem mapsTo_range_of_commute {K T : H →L[ℂ] H} (hcomm : T ∘L K = K ∘L T) :
    ∀ x ∈ T.range, K x ∈ T.range := by
  rintro _ ⟨u, rfl⟩
  exact ⟨K u, DFunLike.congr_fun hcomm u⟩

private lemma coe_adjoint_restrict_range_eq {K T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hcomm : T ∘L K = K ∘L T) (x : T.range) :
    let : CompleteSpace T.range := hT.completeSpace_coe
    ((K.restrict (mapsTo_range_of_commute hcomm)).adjoint x : H) =
      (T.moorePenrose hT).adjoint (K.adjoint (T.adjoint x)) := by
  let : CompleteSpace T.range := hT.completeSpace_coe
  let K_R := K.restrict (mapsTo_range_of_commute hcomm)
  have hproj : K_R.adjoint x = T.range.orthogonalProjectionOnto (K.adjoint (x : H)) := by
    refine ext_inner_left ℂ fun y ↦ ?_
    calc ⟪y, K_R.adjoint x⟫_ℂ = ⟪K_R y, x⟫_ℂ := K_R.adjoint_inner_right y x
      _ = ⟪K (y : H), (x : H)⟫_ℂ := rfl
      _ = ⟪(y : H), K.adjoint (x : H)⟫_ℂ := (K.adjoint_inner_right (y : H) (x : H)).symm
      _ = ⟪y, T.range.orthogonalProjectionOnto (K.adjoint (x : H))⟫_ℂ :=
          (T.range.inner_orthogonalProjectionOnto_eq_of_mem_left y (K.adjoint (x : H))).symm
  have hcoe : (K_R.adjoint x : H) = T.range.starProjection (K.adjoint (x : H)) := by
    rw [hproj, Submodule.coe_orthogonalProjectionOnto_apply]
  have hadj : T.range.starProjection = (T.moorePenrose hT).adjoint ∘L T.adjoint := by
    have hself : IsSelfAdjoint T.range.starProjection := isSelfAdjoint_starProjection T.range
    calc T.range.starProjection
        = T.range.starProjection.adjoint := hself.adjoint_eq.symm
      _ = (T ∘L T.moorePenrose hT).adjoint := by
          rw [T.comp_moorePenrose_eq_starProjection_range hT]
      _ = (T.moorePenrose hT).adjoint ∘L T.adjoint := adjoint_comp _ _
  have hcomm_adj : T.adjoint ∘L K.adjoint = K.adjoint ∘L T.adjoint := by
    rw [← adjoint_comp, ← adjoint_comp, hcomm]
  change (K_R.adjoint x : H) = (T.moorePenrose hT).adjoint (K.adjoint (T.adjoint x))
  rw [hcoe, hadj, comp_apply, ← comp_apply T.adjoint K.adjoint, hcomm_adj, comp_apply]

/-- Explicit `(A', B')`-bounds for the restriction of `(T ∘ X, T ∘ Y)` as a `K`-biframe on the
Hilbert space `T.range` when `T ≠ 0` has closed range and commutes with `K`. -/
theorem isKBiframeWith_restrict_range_of_ne_zero {K T : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ}
    (hT0 : T ≠ 0) (hT : IsClosed (T.range : Set H)) (hcomm : T ∘L K = K ∘L T)
    (hXY : IsKBiframeWith K X Y A B) :
    let : CompleteSpace T.range := hT.completeSpace_coe
    0 < ‖T.moorePenrose hT‖ ∧
      IsKBiframeWith (K.restrict (mapsTo_range_of_commute hcomm))
        (fun i ↦ T.rangeRestrict (X i)) (fun i ↦ T.rangeRestrict (Y i))
        (A * ‖T.moorePenrose hT‖⁻¹ ^ 2) (B * ‖T‖ ^ 2) := by
  let : CompleteSpace T.range := hT.completeSpace_coe
  have hmp_pos : 0 < ‖T.moorePenrose hT‖ := norm_moorePenrose_pos_of_ne_zero hT hT0
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hABA : T ∘L T.moorePenrose hT ∘L T = T :=
    coe_injective (T.isMoorePenroseInverse_moorePenrose hT).comp_comp_self
  have hT_le : ‖T‖ ≤ ‖T‖ * ‖T.moorePenrose hT‖ * ‖T‖ := by
    calc ‖T‖ = ‖T ∘L T.moorePenrose hT ∘L T‖ := by rw [hABA]
      _ ≤ ‖T‖ * ‖T.moorePenrose hT ∘L T‖ := opNorm_comp_le _ _
      _ ≤ ‖T‖ * (‖T.moorePenrose hT‖ * ‖T‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) hT_pos.le
      _ = ‖T‖ * ‖T.moorePenrose hT‖ * ‖T‖ := by ring
  have hprod : 1 ≤ ‖T‖ * ‖T.moorePenrose hT‖ := by nlinarith [hT_pos]
  have hinv_le : ‖T.moorePenrose hT‖⁻¹ ≤ ‖T‖ := by
    rw [inv_le_iff_one_le_mul₀ hmp_pos]
    exact hprod
  have hApos : 0 < A := (isKBiframeWith_iff.mp hXY).1
  have hAB : A ≤ B := (isKBiframeWith_iff.mp hXY).2.1
  have hinv_sq_le : ‖T.moorePenrose hT‖⁻¹ ^ 2 ≤ ‖T‖ ^ 2 :=
    (sq_le_sq₀ (inv_nonneg.mpr hmp_pos.le) hT_pos.le).mpr hinv_le
  have hAB' : A * ‖T.moorePenrose hT‖⁻¹ ^ 2 ≤ B * ‖T‖ ^ 2 := by
    nlinarith [hApos, hAB, hinv_sq_le]
  refine ⟨hmp_pos, ?_⟩
  rw [isKBiframeWith_iff]
  refine ⟨by positivity, hAB', fun x ↦ ?_⟩
  have hterm : (fun i ↦ ⟪T.rangeRestrict (X i), x⟫_ℂ * ⟪x, T.rangeRestrict (Y i)⟫_ℂ) =
      fun i ↦ ⟪X i, T.adjoint (x : H)⟫_ℂ * ⟪T.adjoint (x : H), Y i⟫_ℂ := by
    ext i
    rw [Submodule.coe_inner, Submodule.coe_inner]
    change ⟪T (X i), (x : H)⟫_ℂ * ⟪(x : H), T (Y i)⟫_ℂ =
      ⟪X i, T.adjoint (x : H)⟫_ℂ * ⟪T.adjoint (x : H), Y i⟫_ℂ
    rw [T.adjoint_inner_left, T.adjoint_inner_right]
  have hkb := (isKBiframeWith_iff.mp hXY).2.2 (T.adjoint (x : H))
  rw [hterm]
  refine ⟨hkb.1, ?_, ?_⟩
  · have hKadj : ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint x‖ ≤
        ‖T.moorePenrose hT‖ * ‖K.adjoint (T.adjoint (x : H))‖ := by
      calc ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint x‖
          = ‖((K.restrict (mapsTo_range_of_commute hcomm)).adjoint x : H)‖ := rfl
        _ = ‖(T.moorePenrose hT).adjoint (K.adjoint (T.adjoint (x : H)))‖ := by
            rw [coe_adjoint_restrict_range_eq hT hcomm x]
        _ ≤ ‖(T.moorePenrose hT).adjoint‖ * ‖K.adjoint (T.adjoint (x : H))‖ :=
            (T.moorePenrose hT).adjoint.le_opNorm _
        _ = ‖T.moorePenrose hT‖ * ‖K.adjoint (T.adjoint (x : H))‖ := by
            rw [LinearIsometryEquiv.norm_map]
    have hdiv : ‖T.moorePenrose hT‖⁻¹ *
        ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint x‖ ≤
        ‖K.adjoint (T.adjoint (x : H))‖ := by
      rw [inv_mul_eq_div, div_le_iff₀ hmp_pos]
      simpa only [mul_comm] using hKadj
    have hsq : ‖T.moorePenrose hT‖⁻¹ ^ 2 *
        ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint x‖ ^ 2 ≤
        ‖K.adjoint (T.adjoint (x : H))‖ ^ 2 := by
      have := (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hmp_pos.le) (norm_nonneg _))
        (norm_nonneg _)).mpr hdiv
      simpa only [mul_pow] using this
    have hscale : ((A * ‖T.moorePenrose hT‖⁻¹ ^ 2 *
        ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint x‖ ^ 2 : ℝ) : ℂ) ≤
        ((A * ‖K.adjoint (T.adjoint (x : H))‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by nlinarith [hApos, hsq] :
        A * ‖T.moorePenrose hT‖⁻¹ ^ 2 *
          ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint x‖ ^ 2 ≤
          A * ‖K.adjoint (T.adjoint (x : H))‖ ^ 2)
    exact hscale.trans hkb.2.1
  · have hTadj_norm : ‖T.adjoint (x : H)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
      have hn : ‖T.adjoint (x : H)‖ ≤ ‖T‖ * ‖x‖ := by
        calc ‖T.adjoint (x : H)‖ ≤ ‖T.adjoint‖ * ‖(x : H)‖ := T.adjoint.le_opNorm _
          _ = ‖T‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]; rfl
      have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT_pos.le (norm_nonneg _))).mpr hn
      simpa only [mul_pow] using hsq
    have hBnonneg : 0 ≤ B := (hApos.trans_le hAB).le
    have hscale : ((B * ‖T.adjoint (x : H)‖ ^ 2 : ℝ) : ℂ) ≤
        ((B * ‖T‖ ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by nlinarith [hBnonneg, hTadj_norm] :
        B * ‖T.adjoint (x : H)‖ ^ 2 ≤ B * ‖T‖ ^ 2 * ‖x‖ ^ 2)
    exact hkb.2.2.trans hscale

/-- If `(X, Y)` is a `K`-biframe for `H` and `T` has closed range with `T ∘L K = K ∘L T`, then
`(T ∘ X, T ∘ Y)` restricts to a `K`-biframe on the Hilbert space `T.range`. -/
theorem isKBiframe_restrict_range {K T : H →L[ℂ] H} {X Y : ι → H}
    (hT : IsClosed (T.range : Set H)) (hcomm : T ∘L K = K ∘L T)
    (hXY : IsKBiframe K X Y) :
    let : CompleteSpace T.range := hT.completeSpace_coe
    IsKBiframe (K.restrict (mapsTo_range_of_commute hcomm))
      (fun i ↦ T.rangeRestrict (X i)) (fun i ↦ T.rangeRestrict (Y i)) := by
  let : CompleteSpace T.range := hT.completeSpace_coe
  by_cases hT0 : T = 0
  · refine (isKBiframe_iff).mpr ⟨1, 1, isKBiframeWith_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
    have hx0 : (x : H) = 0 := by
      obtain ⟨u, hu⟩ := x.2
      rw [← hu, hT0]
      simp
    have hx_sub : x = 0 := Subtype.ext hx0
    have hzero : (fun i : ι ↦ ⟪T.rangeRestrict (X i), x⟫_ℂ * ⟪x, T.rangeRestrict (Y i)⟫_ℂ) =
        fun _ ↦ 0 := funext fun i ↦ by
      rw [hx_sub, inner_zero_right, zero_mul]
    rw [hzero]
    simp [hx_sub]
  · obtain ⟨A, B, hAB⟩ := isKBiframe_iff.mp hXY
    exact (isKBiframeWith_restrict_range_of_ne_zero hT0 hT hcomm hAB).2.isKBiframe

/-- Subspace quadratic-form bounds for `(T ∘ X, T ∘ Y)` on `T.range` when `T` has closed range
and commutes with `K`. -/
theorem forall_mem_range_biframe_bounds {K T : H →L[ℂ] H} {X Y : ι → H}
    (hT : IsClosed (T.range : Set H)) (hcomm : T ∘L K = K ∘L T)
    (hXY : IsKBiframe K X Y) :
    let : CompleteSpace T.range := hT.completeSpace_coe
    ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧ ∀ x ∈ T.range,
      Summable (fun i ↦ ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) ∧
      ((A' * ‖T.range.starProjection (K.adjoint x)‖ ^ 2 : ℝ) : ℂ) ≤
        (∑' i, ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) ∧
      (∑' i, ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) ≤ ((B' * ‖x‖ ^ 2 : ℝ) : ℂ) := by
  let : CompleteSpace T.range := hT.completeSpace_coe
  obtain ⟨A', B', hAB'⟩ := isKBiframe_iff.mp (isKBiframe_restrict_range hT hcomm hXY)
  obtain ⟨hA', hABle, hforall⟩ := isKBiframeWith_iff.mp hAB'
  refine ⟨A', B', hA', hABle, fun x hx ↦ ?_⟩
  have hsub := hforall ⟨x, hx⟩
  have hterm : (fun i ↦ ⟪T.rangeRestrict (X i), (⟨x, hx⟩ : T.range)⟫_ℂ *
      ⟪(⟨x, hx⟩ : T.range), T.rangeRestrict (Y i)⟫_ℂ) =
      fun i ↦ ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ := by
    ext i
    rfl
  have hproj : (K.restrict (mapsTo_range_of_commute hcomm)).adjoint ⟨x, hx⟩ =
      T.range.orthogonalProjectionOnto (K.adjoint x) := by
    refine ext_inner_left ℂ fun y ↦ ?_
    calc ⟪y, (K.restrict (mapsTo_range_of_commute hcomm)).adjoint ⟨x, hx⟩⟫_ℂ
        = ⟪K (y : H), x⟫_ℂ := (K.restrict (mapsTo_range_of_commute hcomm)).adjoint_inner_right y _
      _ = ⟪(y : H), K.adjoint x⟫_ℂ := (K.adjoint_inner_right (y : H) x).symm
      _ = ⟪y, T.range.orthogonalProjectionOnto (K.adjoint x)⟫_ℂ :=
          (T.range.inner_orthogonalProjectionOnto_eq_of_mem_left y (K.adjoint x)).symm
  have hnorm : ‖(K.restrict (mapsTo_range_of_commute hcomm)).adjoint ⟨x, hx⟩‖ =
      ‖T.range.starProjection (K.adjoint x)‖ := by
    rw [hproj, ← Submodule.coe_orthogonalProjectionOnto_apply]
    rfl
  rw [hterm, hnorm] at hsub
  exact hsub

/-- When `T.adjoint` also commutes with `K` (e.g. `T` is self-adjoint), `K.adjoint` preserves
`T.range`, yielding the full-norm lower bound `A' * ‖K† x‖ ^ 2` for `x ∈ T.range`. -/
theorem forall_mem_range_biframe_bounds_of_commute_adjoint {K T : H →L[ℂ] H} {X Y : ι → H}
    (hT : IsClosed (T.range : Set H)) (hcomm : T ∘L K = K ∘L T)
    (hcommAdj : T.adjoint ∘L K = K ∘L T.adjoint) (hXY : IsKBiframe K X Y) :
    ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧ ∀ x ∈ T.range,
      Summable (fun i ↦ ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) ∧
      ((A' * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤
        (∑' i, ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) ∧
      (∑' i, ⟪T (X i), x⟫_ℂ * ⟪x, T (Y i)⟫_ℂ) ≤ ((B' * ‖x‖ ^ 2 : ℝ) : ℂ) := by
  let : CompleteSpace T.range := hT.completeSpace_coe
  obtain ⟨A', B', hA', hAB', hbounds⟩ := forall_mem_range_biframe_bounds hT hcomm hXY
  have hKadj_comm : K.adjoint ∘L T = T ∘L K.adjoint := by
    calc K.adjoint ∘L T = K.adjoint ∘L T.adjoint.adjoint := by rw [adjoint_adjoint]
      _ = (T.adjoint ∘L K).adjoint := (adjoint_comp _ _).symm
      _ = (K ∘L T.adjoint).adjoint := by rw [hcommAdj]
      _ = T.adjoint.adjoint ∘L K.adjoint := adjoint_comp _ _
      _ = T ∘L K.adjoint := by rw [adjoint_adjoint]
  refine ⟨A', B', hA', hAB', fun x hx ↦ ?_⟩
  have hKadj_mem : K.adjoint x ∈ T.range := by
    rcases hx with ⟨u, rfl⟩
    exact ⟨K.adjoint u, (DFunLike.congr_fun hKadj_comm u).symm⟩
  have hsub := hbounds x hx
  rw [T.range.starProjection_eq_self_iff.mpr hKadj_mem] at hsub
  exact hsub

/-- If `K` has dense range, `T` has closed range, and both `(T ∘ X, T ∘ Y)` and
`(T† ∘ X, T† ∘ Y)` are `K`-biframes, then `T` is invertible (`IsUnit T`). -/
theorem isUnit_of_isKBiframe_comp_of_adjoint {K T : H →L[ℂ] H} {X Y : ι → H}
    (hK : Dense (K.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hTXY : IsKBiframe K (T ∘ X) (T ∘ Y))
    (hTadjXY : IsKBiframe K (T.adjoint ∘ X) (T.adjoint ∘ Y)) :
    IsUnit T := by
  have hsurj : Function.Surjective T := surjective_of_isKBiframe_comp hK hT hTXY
  obtain ⟨A₂, B₂, hAB₂⟩ := isKBiframe_iff.mp hTadjXY
  have hA₂pos : 0 < A₂ := (isKBiframeWith_iff.mp hAB₂).1
  have hKinj : Function.Injective K.adjoint :=
    LinearMap.ker_eq_bot.mp (ker_adjoint_eq_bot_of_dense_range hK)
  have hker : ∀ x : H, T x = 0 → x = 0 := by
    intro x hx
    have hzero_term : ∀ i : ι, ⟪(T.adjoint ∘ X) i, x⟫_ℂ * ⟪x, (T.adjoint ∘ Y) i⟫_ℂ = 0 :=
      fun i ↦ by
        simp only [Function.comp_apply, T.adjoint_inner_left, hx, inner_zero_right, zero_mul]
    have hsum0 : (∑' i : ι, ⟪(T.adjoint ∘ X) i, x⟫_ℂ * ⟪x, (T.adjoint ∘ Y) i⟫_ℂ) = 0 := by
      simp only [hzero_term, tsum_zero]
    have hlow := (isKBiframeWith_iff.mp hAB₂).2.2 x |>.2.1
    rw [hsum0] at hlow
    have hle : A₂ * ‖K.adjoint x‖ ^ 2 ≤ 0 := (Complex.le_def.mp hlow).1
    have hnorm0 : ‖K.adjoint x‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hA₂pos) (sq_nonneg _))
    exact hKinj (by rw [norm_eq_zero.mp hnorm0, map_zero])
  have hinj : Function.Injective T := fun a b hab ↦
    sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

/-- If `(X, Y)` is an `(A, B)`-`K`-biframe and `T` is a co-isometry (`Isometry T.adjoint`)
commuting with `K`, then `(T ∘ X, T ∘ Y)` is an `(A, B)`-`K`-biframe. -/
theorem isKBiframeWith_comp_of_isometry_adjoint {K T : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ}
    (hXY : IsKBiframeWith K X Y A B) (hT : Isometry T.adjoint) (hcomm : T ∘L K = K ∘L T) :
    IsKBiframeWith K (T ∘ X) (T ∘ Y) A B := by
  rw [isKBiframeWith_iff]
  obtain ⟨hA, hAB, hforall⟩ := isKBiframeWith_iff.mp hXY
  refine ⟨hA, hAB, fun x ↦ ?_⟩
  have hterm : (fun i ↦ ⟪(T ∘ X) i, x⟫_ℂ * ⟪x, (T ∘ Y) i⟫_ℂ) =
      fun i ↦ ⟪X i, T.adjoint x⟫_ℂ * ⟪T.adjoint x, Y i⟫_ℂ := by
    ext i
    simp only [Function.comp_apply, T.adjoint_inner_left, T.adjoint_inner_right]
  have hcomm_adj : K.adjoint ∘L T.adjoint = T.adjoint ∘L K.adjoint := by
    rw [← adjoint_comp, ← adjoint_comp, hcomm]
  have hKnorm : ‖K.adjoint (T.adjoint x)‖ = ‖K.adjoint x‖ := by
    rw [← comp_apply, hcomm_adj, comp_apply]
    simpa [dist_zero_right] using hT.dist_eq (K.adjoint x) 0
  have hTnorm : ‖T.adjoint x‖ = ‖x‖ := by
    simpa [dist_zero_right] using hT.dist_eq x 0
  have hsub := hforall (T.adjoint x)
  rw [hKnorm, hTnorm, ← hterm] at hsub
  exact hsub

/-- If `(X, Y)` is a `K`-biframe and `T` is a co-isometry (`Isometry T.adjoint`) commuting with
`K`, then `(T ∘ X, T ∘ Y)` is a `K`-biframe. -/
theorem isKBiframe_comp_of_isometry_adjoint {K T : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsKBiframe K X Y) (hT : Isometry T.adjoint) (hcomm : T ∘L K = K ∘L T) :
    IsKBiframe K (T ∘ X) (T ∘ Y) := by
  obtain ⟨A, B, hAB⟩ := isKBiframe_iff.mp hXY
  exact (isKBiframeWith_comp_of_isometry_adjoint hAB hT hcomm).isKBiframe

/-- If `(X, Y)` is a `K`-biframe and `T` satisfies `T ∘L T† = 1` and `T ∘L K = K ∘L T`, then
`(T ∘ X, T ∘ Y)` is a `K`-biframe. -/
theorem isKBiframe_comp_of_comp_adjoint_eq_one {K T : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsKBiframe K X Y) (hT : T ∘L T.adjoint = 1) (hcomm : T ∘L K = K ∘L T) :
    IsKBiframe K (T ∘ X) (T ∘ Y) := by
  have hisom : Isometry T.adjoint := by
    rw [T.adjoint.isometry_iff_adjoint_comp_self, adjoint_adjoint]
    exact hT
  exact isKBiframe_comp_of_isometry_adjoint hXY hisom hcomm

end Section4Theorems

end Papers.arxiv_2402_08997

end
