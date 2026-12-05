module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Monomial
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Core Definitions, Strict Convexity, and Matrix Bridges for `ℓ_p`-Norm Parallel Preservers

Foundational definitions and structural lemmas for linear maps preserving norm-parallel pairs and
triangle equality attaining (TEA) pairs over `ℝ` or `ℂ` (`RCLike 𝕜`), strict convexity of `PiLp`
and `lp` spaces for `1 < p < ∞`, and matrix/linear-map bridges for `PiLp p (fun _ : Fin n ↦ 𝕜)`.

## Main declarations

- Nonnegative-real scalars (`RCLike`): `RCLike.IsNonnegReal`, `RCLike.isNonnegReal_def`,
  `RCLike.isNonnegReal_iff`, `RCLike.isNonnegReal_iff_re_im`, `RCLike.isNonnegReal_zero`,
  `RCLike.isNonnegReal_ofReal_iff`, `RCLike.IsNonnegReal.add`, `RCLike.IsNonnegReal.mul`,
  `RCLike.isNonnegReal_conj_mul_self`, `RCLike.norm_add_eq_iff_isNonnegReal_conj_mul`,
  `RCLike.exists_unimodular_mul_eq_norm`.
- TEA pairs, norm parallelism, and preservers (`NormedSpace`): `NormedSpace.IsTEAPair`,
  `NormedSpace.IsNormParallel`, `NormedSpace.PreservesTEAPairs`,
  `NormedSpace.PreservesNormParallel`, `NormedSpace.PreservesTEAPairsBothWays`,
  `NormedSpace.PreservesNormParallelBothWays`, and their complete `_def`/`_iff`/closure APIs.
- Strict convexity for `1 < p < ∞` (`NormedSpace`, `PiLp`, `lp`):
  `NormedSpace.IsTEAPair.exists_pos_smul_eq`, `NormedSpace.IsNormParallel.exists_smul_eq`,
  `NormedSpace.preservesTEAPairs_of_strictConvexSpace`,
  `NormedSpace.preservesNormParallel_of_strictConvexSpace`,
  `PiLp.strictConvexSpace_of_one_lt_lt_top`, `lp.strictConvexSpace_of_one_lt_lt_top`,
  `PiLp.preservesTEAPairs_of_one_lt_lt_top`, `PiLp.preservesNormParallel_of_one_lt_lt_top`,
  `lp.preservesTEAPairs_of_one_lt_lt_top`, `lp.preservesNormParallel_of_one_lt_lt_top`.
- Monomial matrices and `PiLp` matrix-linear-map bridges (`Matrix`, `PiLp`):
  `Matrix.AtMostOneNonzeroPerRow`, `Matrix.IsMonomial`,
  `Matrix.isMonomial_iff_exists_monomialEquiv`, `Matrix.IsMonomial.isUnit`,
  `Matrix.IsGeneralizedPermutation.isMonomial`,
  `Matrix.isMonomial_iff_atMostOneNonzeroPerRow_and_isUnit`, `PiLp.matrixToLin`,
  `PiLp.linToMatrix`, and their evaluation/functoriality/bijectivity API.

## Source correspondence

- Section 1 (`\label{s:Intro}`, `arXiv:2407.19276v1`):
  - `\label{parallel}`: `NormedSpace.IsNormParallel`.
  - `\label{TEA}`: `NormedSpace.IsTEAPair`.
  - `\label{g-pp-pre}`: `NormedSpace.PreservesNormParallel`.
  - `\label{g-te-pre}`: `NormedSpace.PreservesTEAPairs`.
  - Strict convexity discussion (Section 1 & Section 3 `\label{s:inf-dim}`):
    `NormedSpace.preservesTEAPairs_of_strictConvexSpace`,
    `NormedSpace.preservesNormParallel_of_strictConvexSpace`,
    `PiLp.strictConvexSpace_of_one_lt_lt_top`, `lp.strictConvexSpace_of_one_lt_lt_top`,
    `PiLp.preservesTEAPairs_of_one_lt_lt_top`, `PiLp.preservesNormParallel_of_one_lt_lt_top`,
    `lp.preservesTEAPairs_of_one_lt_lt_top`, `lp.preservesNormParallel_of_one_lt_lt_top`.
  - Matrix conventions and monomial matrices (Section 1):
    `Matrix.AtMostOneNonzeroPerRow`, `Matrix.IsMonomial`, `PiLp.matrixToLin`,
    `PiLp.linToMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2407_19276

/-! ### Nonnegative Real Scalars in `RCLike` -/

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A scalar `z : 𝕜` in an `RCLike` field is a *nonnegative real number* if `z = (r : 𝕜)` for
some `r : ℝ` with `0 ≤ r`. -/
def IsNonnegReal (z : 𝕜) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ z = (r : 𝕜)

/-- Definitional equality for `RCLike.IsNonnegReal`. -/
theorem isNonnegReal_def (z : 𝕜) :
    IsNonnegReal z = (∃ r : ℝ, 0 ≤ r ∧ z = (r : 𝕜)) := rfl

/-- Characterization of `RCLike.IsNonnegReal`. -/
@[simp, grind =]
theorem isNonnegReal_iff {z : 𝕜} :
    IsNonnegReal z ↔ ∃ r : ℝ, 0 ≤ r ∧ z = (r : 𝕜) := Iff.rfl

/-- A scalar `z : 𝕜` is a nonnegative real iff its real part is nonnegative and its imaginary
part vanishes. -/
theorem isNonnegReal_iff_re_im {z : 𝕜} :
    IsNonnegReal z ↔ 0 ≤ RCLike.re z ∧ RCLike.im z = 0 := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simpa using hr, RCLike.ofReal_im r⟩
  · rintro ⟨hre, him⟩
    refine ⟨RCLike.re z, hre, ?_⟩
    rw [RCLike.ext_iff]
    exact ⟨(RCLike.ofReal_re (RCLike.re z)).symm, him.trans (RCLike.ofReal_im _).symm⟩

/-- Zero is a nonnegative real scalar. -/
theorem isNonnegReal_zero : IsNonnegReal (0 : 𝕜) :=
  ⟨0, le_rfl, RCLike.ofReal_zero.symm⟩

/-- A real cast `(r : 𝕜)` is a nonnegative real iff `0 ≤ r`. -/
@[grind =]
theorem isNonnegReal_ofReal_iff {r : ℝ} : IsNonnegReal (r : 𝕜) ↔ 0 ≤ r := by
  simp

/-- The sum of two nonnegative real scalars is nonnegative real. -/
theorem IsNonnegReal.add {a b : 𝕜} (ha : IsNonnegReal a) (hb : IsNonnegReal b) :
    IsNonnegReal (a + b) := by
  rcases ha with ⟨r, hr, rfl⟩
  rcases hb with ⟨s, hs, rfl⟩
  exact ⟨r + s, add_nonneg hr hs, (RCLike.ofReal_add r s).symm⟩

/-- The product of two nonnegative real scalars is nonnegative real. -/
theorem IsNonnegReal.mul {a b : 𝕜} (ha : IsNonnegReal a) (hb : IsNonnegReal b) :
    IsNonnegReal (a * b) := by
  rcases ha with ⟨r, hr, rfl⟩
  rcases hb with ⟨s, hs, rfl⟩
  exact ⟨r * s, mul_nonneg hr hs, (RCLike.ofReal_mul r s).symm⟩

/-- For any scalar `a : 𝕜`, `star a * a` is a nonnegative real scalar. -/
theorem isNonnegReal_conj_mul_self (a : 𝕜) : IsNonnegReal (star a * a) := by
  refine ⟨‖a‖ ^ 2, sq_nonneg ‖a‖, ?_⟩
  rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

/-- Two scalars `a, b : 𝕜` attain equality in the triangle inequality iff `star a * b` is a
nonnegative real number. -/
theorem norm_add_eq_iff_isNonnegReal_conj_mul {a b : 𝕜} :
    ‖a + b‖ = ‖a‖ + ‖b‖ ↔ IsNonnegReal (star a * b) := by
  have hsq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (star a * b) + ‖b‖ ^ 2 := by
    have h1 : ((‖a + b‖ ^ 2 : ℝ) : 𝕜) =
        ((‖a‖ ^ 2 + 2 * RCLike.re (star a * b) + ‖b‖ ^ 2 : ℝ) : 𝕜) := by
      calc
        ((‖a + b‖ ^ 2 : ℝ) : 𝕜) = star (a + b) * (a + b) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        _ = star a * a + (star a * b + star b * a) + star b * b := by
          rw [star_add]; ring
        _ = ((‖a‖ ^ 2 : ℝ) : 𝕜) + ((2 * RCLike.re (star a * b) : ℝ) : 𝕜) +
              ((‖b‖ ^ 2 : ℝ) : 𝕜) := by
          have hconj : star b * a = (starRingEnd 𝕜) (star a * b) := by
            rw [map_mul, RCLike.star_def, starRingEnd_self_apply, mul_comm]
          rw [hconj, RCLike.add_conj, RCLike.star_def, RCLike.conj_mul, RCLike.conj_mul,
            RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
        _ = ((‖a‖ ^ 2 + 2 * RCLike.re (star a * b) + ‖b‖ ^ 2 : ℝ) : 𝕜) := by
          push_cast; ring
    exact RCLike.ofReal_injective h1
  have hnorm_prod : ‖star a * b‖ = ‖a‖ * ‖b‖ := by rw [norm_mul, norm_star]
  constructor
  · intro h
    have hsq_eq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [h]
    have hre : RCLike.re (star a * b) = ‖a‖ * ‖b‖ := by nlinarith
    have hre_nonneg : 0 ≤ RCLike.re (star a * b) := hre ▸ mul_nonneg (norm_nonneg a) (norm_nonneg b)
    have hdef : ‖star a * b‖ ^ 2 =
        RCLike.re (star a * b) * RCLike.re (star a * b) +
          RCLike.im (star a * b) * RCLike.im (star a * b) := RCLike.norm_sq_eq_def
    have him_sq : RCLike.im (star a * b) ^ 2 = 0 := by
      rw [hnorm_prod, hre] at hdef
      nlinarith
    exact isNonnegReal_iff_re_im.mpr ⟨hre_nonneg, sq_eq_zero_iff.mp him_sq⟩
  · intro h
    obtain ⟨hre, him⟩ := isNonnegReal_iff_re_im.mp h
    have hdef : ‖star a * b‖ ^ 2 =
        RCLike.re (star a * b) * RCLike.re (star a * b) +
          RCLike.im (star a * b) * RCLike.im (star a * b) := RCLike.norm_sq_eq_def
    rw [him, mul_zero, add_zero, hnorm_prod] at hdef
    have hre_eq : RCLike.re (star a * b) = ‖a‖ * ‖b‖ := by
      have hab_nonneg : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
      nlinarith
    have hsq_eq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by nlinarith
    have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
    have h1 : 0 ≤ ‖a‖ + ‖b‖ := add_nonneg (norm_nonneg a) (norm_nonneg b)
    nlinarith

/-- For every scalar `z : 𝕜`, there exists a unimodular scalar `μ : 𝕜` (`‖μ‖ = 1`) such that
`μ * z = (‖z‖ : 𝕜)`. -/
theorem exists_unimodular_mul_eq_norm (z : 𝕜) :
    ∃ μ : 𝕜, ‖μ‖ = 1 ∧ μ * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · refine ⟨1, norm_one, ?_⟩
    simp [hz]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨star z / (‖z‖ : 𝕜), ?_, ?_⟩
    · rw [norm_div, norm_star, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z), div_self hnz]
    · rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq,
        mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.mpr hnz)]

end RCLike

/-! ### TEA Pairs, Norm Parallelism, and Preservers -/

namespace NormedSpace

section TEAPairs

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Two vectors `x, y : V` form a *triangle equality attaining (TEA) pair* if
`‖x + y‖ = ‖x‖ + ‖y‖`. -/
def IsTEAPair (x y : V) : Prop :=
  ‖x + y‖ = ‖x‖ + ‖y‖

/-- Definitional equality for `NormedSpace.IsTEAPair`. -/
theorem isTEAPair_def (x y : V) : IsTEAPair x y = (‖x + y‖ = ‖x‖ + ‖y‖) := rfl

/-- Characterization of `NormedSpace.IsTEAPair`. -/
@[simp, grind =]
theorem isTEAPair_iff {x y : V} : IsTEAPair x y ↔ ‖x + y‖ = ‖x‖ + ‖y‖ := Iff.rfl

/-- Symmetry of `NormedSpace.IsTEAPair`. -/
theorem IsTEAPair.symm {x y : V} (h : IsTEAPair x y) : IsTEAPair y x := by
  simpa [IsTEAPair, add_comm] using h

/-- `(0, y)` is always a TEA pair. -/
theorem isTEAPair_zero_left (y : V) : IsTEAPair (0 : V) y := by
  simp [IsTEAPair]

/-- `(x, 0)` is always a TEA pair. -/
theorem isTEAPair_zero_right (x : V) : IsTEAPair x (0 : V) := by
  simp [IsTEAPair]

/-- `(x, x)` is always a TEA pair in a real seminormed space. -/
theorem isTEAPair_self [NormedSpace ℝ V] (x : V) : IsTEAPair x x := by
  rw [isTEAPair_iff, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by positivity), two_mul]

/-- Scaling the left vector of a TEA pair by a nonnegative real preserves the TEA property. -/
theorem IsTEAPair.smul_left_nonneg [NormedSpace ℝ V] {x y : V} (h : IsTEAPair x y)
    {t : ℝ} (ht : 0 ≤ t) : IsTEAPair (t • x) y := by
  rw [isTEAPair_iff] at h ⊢
  rcases le_total t 1 with ht1 | ht1
  · have h1 : ‖x + y‖ ≤ ‖(1 - t) • x‖ + ‖t • x + y‖ := by
      have hsplit : x + y = (1 - t) • x + (t • x + y) := by
        rw [sub_smul, one_smul, ← add_assoc, sub_add_cancel]
      rw [hsplit]
      exact norm_add_le _ _
    have hle : ‖t • x + y‖ ≤ ‖t • x‖ + ‖y‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at h1
    rw [norm_smul, Real.norm_of_nonneg ht] at hle ⊢
    linarith
  · have h1 : ‖t • x + y‖ ≤ ‖t • x‖ + ‖y‖ := norm_add_le _ _
    have h2 : ‖t • (x + y)‖ ≤ ‖t • x + y‖ + ‖(t - 1) • y‖ := by
      have hsplit : t • (x + y) = (t • x + y) + (t - 1) • y := by
        rw [smul_add, sub_smul, one_smul, add_assoc, add_sub_cancel]
      rw [hsplit]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht, h] at h2
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at h2
    rw [norm_smul, Real.norm_of_nonneg ht] at h1 ⊢
    linarith

/-- Scaling the right vector of a TEA pair by a nonnegative real preserves the TEA property. -/
theorem IsTEAPair.smul_right_nonneg [NormedSpace ℝ V] {x y : V} (h : IsTEAPair x y)
    {t : ℝ} (ht : 0 ≤ t) : IsTEAPair x (t • y) :=
  (h.symm.smul_left_nonneg ht).symm

/-- Scaling both vectors of a TEA pair by the same scalar `c : 𝕜` preserves the TEA property. -/
theorem IsTEAPair.smul_both {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    {x y : V} (h : IsTEAPair x y) (c : 𝕜) : IsTEAPair (c • x) (c • y) := by
  rw [isTEAPair_iff] at h ⊢
  rw [← smul_add, norm_smul, norm_smul, norm_smul, h, mul_add]

/-- Vectors on the same real ray form a TEA pair. -/
theorem isTEAPair_of_sameRay [NormedSpace ℝ V] {x y : V} (h : SameRay ℝ x y) :
    IsTEAPair x y :=
  h.norm_add

/-- A linear isometry preserves and reflects TEA pairs. -/
theorem isTEAPair_iff_of_linearIsometry {𝕜 W : Type*} [Semiring 𝕜] [Module 𝕜 V]
    [SeminormedAddCommGroup W] [Module 𝕜 W] (f : V →ₗᵢ[𝕜] W) (x y : V) :
    IsTEAPair (f x) (f y) ↔ IsTEAPair x y := by
  simp only [isTEAPair_iff, ← map_add, LinearIsometry.norm_map]

end TEAPairs

/-- Two vectors `x, y : V` in a normed space over `𝕜` (`ℝ` or `ℂ`) are *norm-parallel* if there
exists a unimodular scalar `μ : 𝕜` (`‖μ‖ = 1`) such that `‖x + μ • y‖ = ‖x‖ + ‖y‖`. -/
def IsNormParallel (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] (x y : V) : Prop :=
  ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖

section NormParallel

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Definitional equality for `NormedSpace.IsNormParallel`. -/
theorem isNormParallel_def (x y : V) :
    IsNormParallel 𝕜 x y = (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖) := rfl

/-- Characterization of `NormedSpace.IsNormParallel`. -/
@[simp, grind =]
theorem isNormParallel_iff {x y : V} :
    IsNormParallel 𝕜 x y ↔ ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖ := Iff.rfl

/-- `x` and `y` are norm-parallel iff `(x, μ • y)` is a TEA pair for some unimodular `μ : 𝕜`. -/
theorem isNormParallel_iff_exists_isTEAPair {x y : V} :
    IsNormParallel 𝕜 x y ↔ ∃ μ : 𝕜, ‖μ‖ = 1 ∧ IsTEAPair x (μ • y) := by
  constructor
  · rintro ⟨μ, hμ, h⟩
    refine ⟨μ, hμ, ?_⟩
    rw [isTEAPair_iff, norm_smul, hμ, one_mul, h]
  · rintro ⟨μ, hμ, h⟩
    refine ⟨μ, hμ, ?_⟩
    rw [isTEAPair_iff, norm_smul, hμ, one_mul] at h
    exact h

/-- Symmetry of `NormedSpace.IsNormParallel`. -/
theorem IsNormParallel.symm {x y : V} (h : IsNormParallel 𝕜 x y) :
    IsNormParallel 𝕜 y x := by
  rcases h with ⟨μ, hμ, hnorm⟩
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
  refine ⟨μ⁻¹, by rw [norm_inv, hμ, inv_one], ?_⟩
  have h1 : ‖y + μ⁻¹ • x‖ = ‖μ⁻¹ • (x + μ • y)‖ := by
    rw [smul_add, inv_smul_smul₀ hμ_ne, add_comm]
  rw [h1, norm_smul, norm_inv, hμ, inv_one, one_mul, hnorm, add_comm]

/-- `0` is norm-parallel to every vector `y`. -/
theorem isNormParallel_zero_left (y : V) : IsNormParallel 𝕜 (0 : V) y :=
  ⟨1, norm_one, by simp⟩

/-- Every vector `x` is norm-parallel to `0`. -/
theorem isNormParallel_zero_right (x : V) : IsNormParallel 𝕜 x (0 : V) :=
  ⟨1, norm_one, by simp⟩

/-- Every vector is norm-parallel to itself. -/
theorem isNormParallel_self (x : V) : IsNormParallel 𝕜 x x := by
  refine ⟨1, norm_one, ?_⟩
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  simpa using isTEAPair_self x

/-- Every TEA pair is norm-parallel. -/
theorem IsTEAPair.isNormParallel {x y : V} (h : IsTEAPair x y) : IsNormParallel 𝕜 x y :=
  ⟨1, norm_one, by simpa [IsTEAPair] using h⟩

/-- Scaling the right vector preserves norm-parallelism. -/
theorem IsNormParallel.smul_right {x y : V} (h : IsNormParallel 𝕜 x y) (c : 𝕜) :
    IsNormParallel 𝕜 x (c • y) := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let _ : IsScalarTower ℝ 𝕜 V := RestrictScalars.isScalarTower ℝ 𝕜 V
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact isNormParallel_zero_right x
  · obtain ⟨μ, hμ, htea⟩ := isNormParallel_iff_exists_isTEAPair.mp h
    obtain ⟨ν, hν, hνc⟩ := RCLike.exists_unimodular_mul_eq_norm c
    have hnorm_c : (0 : ℝ) ≤ ‖c‖ := norm_nonneg c
    have htea' : IsTEAPair x (‖c‖ • (μ • y)) := htea.smul_right_nonneg hnorm_c
    refine isNormParallel_iff_exists_isTEAPair.mpr ⟨μ * ν, by rw [norm_mul, hμ, hν, mul_one], ?_⟩
    have hsmul : (μ * ν) • (c • y) = ‖c‖ • (μ • y) := by
      rw [smul_smul, mul_assoc, hνc, mul_comm, ← smul_smul,
        RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rwa [hsmul]

/-- Scaling the left vector preserves norm-parallelism. -/
theorem IsNormParallel.smul_left {x y : V} (h : IsNormParallel 𝕜 x y) (c : 𝕜) :
    IsNormParallel 𝕜 (c • x) y :=
  (h.symm.smul_right c).symm

/-- Linearly dependent pairs of vectors (`x = c • y` or `y = c • x`) are norm-parallel. -/
theorem isNormParallel_of_linearDependent {x y : V}
    (h : (∃ c : 𝕜, x = c • y) ∨ (∃ c : 𝕜, y = c • x)) : IsNormParallel 𝕜 x y := by
  rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact (isNormParallel_self y).smul_left c
  · exact (isNormParallel_self x).smul_right c

/-- A linear isometry preserves and reflects norm-parallelism. -/
theorem isNormParallel_iff_of_linearIsometry {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace 𝕜 W] (f : V →ₗᵢ[𝕜] W) (x y : V) :
    IsNormParallel 𝕜 (f x) (f y) ↔ IsNormParallel 𝕜 x y := by
  simp only [isNormParallel_iff, ← map_smul, ← map_add, LinearIsometry.norm_map]

end NormParallel

section Preservers

variable {𝕜 V W U : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup U] [NormedSpace 𝕜 U]

/-- A `𝕜`-linear map `T : V →ₗ[𝕜] W` *preserves TEA pairs* if `(T x, T y)` is a TEA pair whenever
`(x, y)` is a TEA pair. -/
def PreservesTEAPairs (T : V →ₗ[𝕜] W) : Prop :=
  ∀ x y : V, IsTEAPair x y → IsTEAPair (T x) (T y)

/-- Definitional equality for `NormedSpace.PreservesTEAPairs`. -/
theorem preservesTEAPairs_def (T : V →ₗ[𝕜] W) :
    PreservesTEAPairs T = (∀ x y : V, IsTEAPair x y → IsTEAPair (T x) (T y)) := rfl

/-- Characterization of `NormedSpace.PreservesTEAPairs`. -/
@[simp, grind =]
theorem preservesTEAPairs_iff {T : V →ₗ[𝕜] W} :
    PreservesTEAPairs T ↔ ∀ x y : V, IsTEAPair x y → IsTEAPair (T x) (T y) := Iff.rfl

/-- A `𝕜`-linear map `T : V →ₗ[𝕜] W` *preserves norm-parallel pairs* if `(T x, T y)` is
norm-parallel whenever `(x, y)` is norm-parallel. -/
def PreservesNormParallel (T : V →ₗ[𝕜] W) : Prop :=
  ∀ x y : V, IsNormParallel 𝕜 x y → IsNormParallel 𝕜 (T x) (T y)

/-- Definitional equality for `NormedSpace.PreservesNormParallel`. -/
theorem preservesNormParallel_def (T : V →ₗ[𝕜] W) :
    PreservesNormParallel T =
      (∀ x y : V, IsNormParallel 𝕜 x y → IsNormParallel 𝕜 (T x) (T y)) := rfl

/-- Characterization of `NormedSpace.PreservesNormParallel`. -/
@[simp, grind =]
theorem preservesNormParallel_iff {T : V →ₗ[𝕜] W} :
    PreservesNormParallel T ↔
      ∀ x y : V, IsNormParallel 𝕜 x y → IsNormParallel 𝕜 (T x) (T y) := Iff.rfl

/-- A `𝕜`-linear map `T : V →ₗ[𝕜] W` *preserves TEA pairs in both directions* if `(T x, T y)` is
a TEA pair iff `(x, y)` is a TEA pair. -/
def PreservesTEAPairsBothWays (T : V →ₗ[𝕜] W) : Prop :=
  ∀ x y : V, IsTEAPair (T x) (T y) ↔ IsTEAPair x y

/-- Definitional equality for `NormedSpace.PreservesTEAPairsBothWays`. -/
theorem preservesTEAPairsBothWays_def (T : V →ₗ[𝕜] W) :
    PreservesTEAPairsBothWays T = (∀ x y : V, IsTEAPair (T x) (T y) ↔ IsTEAPair x y) := rfl

/-- Characterization of `NormedSpace.PreservesTEAPairsBothWays`. -/
@[simp, grind =]
theorem preservesTEAPairsBothWays_iff {T : V →ₗ[𝕜] W} :
    PreservesTEAPairsBothWays T ↔ ∀ x y : V, IsTEAPair (T x) (T y) ↔ IsTEAPair x y := Iff.rfl

/-- A `𝕜`-linear map `T : V →ₗ[𝕜] W` *preserves norm-parallel pairs in both directions* if
`(T x, T y)` is norm-parallel iff `(x, y)` is norm-parallel. -/
def PreservesNormParallelBothWays (T : V →ₗ[𝕜] W) : Prop :=
  ∀ x y : V, IsNormParallel 𝕜 (T x) (T y) ↔ IsNormParallel 𝕜 x y

/-- Definitional equality for `NormedSpace.PreservesNormParallelBothWays`. -/
theorem preservesNormParallelBothWays_def (T : V →ₗ[𝕜] W) :
    PreservesNormParallelBothWays T =
      (∀ x y : V, IsNormParallel 𝕜 (T x) (T y) ↔ IsNormParallel 𝕜 x y) := rfl

/-- Characterization of `NormedSpace.PreservesNormParallelBothWays`. -/
@[simp, grind =]
theorem preservesNormParallelBothWays_iff {T : V →ₗ[𝕜] W} :
    PreservesNormParallelBothWays T ↔
      ∀ x y : V, IsNormParallel 𝕜 (T x) (T y) ↔ IsNormParallel 𝕜 x y := Iff.rfl

/-- Composition of TEA-pair preservers preserves TEA pairs. -/
theorem PreservesTEAPairs.comp {S : W →ₗ[𝕜] U} {T : V →ₗ[𝕜] W}
    (hS : PreservesTEAPairs S) (hT : PreservesTEAPairs T) :
    PreservesTEAPairs (S.comp T) :=
  fun x y hxy ↦ hS (T x) (T y) (hT x y hxy)

/-- Composition of norm-parallel preservers preserves norm-parallel pairs. -/
theorem PreservesNormParallel.comp {S : W →ₗ[𝕜] U} {T : V →ₗ[𝕜] W}
    (hS : PreservesNormParallel S) (hT : PreservesNormParallel T) :
    PreservesNormParallel (S.comp T) :=
  fun x y hxy ↦ hS (T x) (T y) (hT x y hxy)

/-- Composition of two-way TEA-pair preservers preserves TEA pairs in both directions. -/
theorem PreservesTEAPairsBothWays.comp {S : W →ₗ[𝕜] U} {T : V →ₗ[𝕜] W}
    (hS : PreservesTEAPairsBothWays S) (hT : PreservesTEAPairsBothWays T) :
    PreservesTEAPairsBothWays (S.comp T) :=
  fun x y ↦ (hS (T x) (T y)).trans (hT x y)

/-- Composition of two-way norm-parallel preservers preserves norm-parallel pairs in both
directions. -/
theorem PreservesNormParallelBothWays.comp {S : W →ₗ[𝕜] U} {T : V →ₗ[𝕜] W}
    (hS : PreservesNormParallelBothWays S) (hT : PreservesNormParallelBothWays T) :
    PreservesNormParallelBothWays (S.comp T) :=
  fun x y ↦ (hS (T x) (T y)).trans (hT x y)

/-- Every linear map preserving TEA pairs also preserves norm-parallel pairs. -/
theorem PreservesTEAPairs.preservesNormParallel {T : V →ₗ[𝕜] W}
    (hT : PreservesTEAPairs T) : PreservesNormParallel T := by
  intro x y hxy
  obtain ⟨μ, hμ, htea⟩ := isNormParallel_iff_exists_isTEAPair.mp hxy
  refine isNormParallel_iff_exists_isTEAPair.mpr ⟨μ, hμ, ?_⟩
  simpa only [map_smul] using hT x (μ • y) htea

/-- Every linear map preserving TEA pairs in both directions also preserves norm-parallel pairs in
both directions. -/
theorem PreservesTEAPairsBothWays.preservesNormParallelBothWays {T : V →ₗ[𝕜] W}
    (hT : PreservesTEAPairsBothWays T) : PreservesNormParallelBothWays T := by
  intro x y
  simp only [isNormParallel_iff_exists_isTEAPair]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  simpa only [map_smul] using hT x (μ • y)

/-- A real scalar multiple of a linear isometry preserves TEA pairs. -/
theorem preservesTEAPairs_of_smul_isometry {γ : ℝ} {T : V →ₗ[𝕜] W}
    (hT : ∀ x, ‖T x‖ = γ * ‖x‖) : PreservesTEAPairs T := by
  intro x y hxy
  rw [isTEAPair_iff] at hxy ⊢
  rw [← map_add, hT, hT, hT, hxy, mul_add]

/-- A strictly positive real multiple of a linear isometry preserves TEA pairs in both
directions. -/
theorem preservesTEAPairsBothWays_of_smul_isometry {γ : ℝ} (hγ : 0 < γ) {T : V →ₗ[𝕜] W}
    (hT : ∀ x, ‖T x‖ = γ * ‖x‖) : PreservesTEAPairsBothWays T := by
  intro x y
  rw [isTEAPair_iff, isTEAPair_iff, ← map_add, hT, hT, hT, ← mul_add]
  exact mul_right_inj' hγ.ne'

/-- Any linear map whose range has finite dimension at most `1` preserves norm-parallel pairs. -/
theorem preservesNormParallel_of_finrank_range_le_one {T : V →ₗ[𝕜] W}
    [Module.Finite 𝕜 (LinearMap.range T)]
    (h : Module.finrank 𝕜 (LinearMap.range T) ≤ 1) :
    PreservesNormParallel T := by
  intro x y _
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := 𝕜) (V := LinearMap.range T)).mp h
  obtain ⟨a, ha⟩ := hv ⟨T x, LinearMap.mem_range_self T x⟩
  obtain ⟨b, hb⟩ := hv ⟨T y, LinearMap.mem_range_self T y⟩
  have hax : a • (v : W) = T x := congrArg Subtype.val ha
  have hby : b • (v : W) = T y := congrArg Subtype.val hb
  by_cases ha0 : a = 0
  · rw [← hax, ha0, zero_smul]
    exact isNormParallel_zero_left _
  · refine isNormParallel_of_linearDependent (Or.inr ⟨b * a⁻¹, ?_⟩)
    rw [← hax, ← hby, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]

/-- The zero linear map preserves TEA pairs. -/
theorem preservesTEAPairs_zero : PreservesTEAPairs (0 : V →ₗ[𝕜] W) := by
  intro x y _
  simp

/-- The zero linear map preserves norm-parallel pairs. -/
theorem preservesNormParallel_zero : PreservesNormParallel (0 : V →ₗ[𝕜] W) := by
  intro x y _
  simp only [LinearMap.zero_apply]
  exact isNormParallel_zero_left 0

end Preservers

/-! ### Strict Convexity and Preservers -/

section StrictConvex

/-- In a strictly convex real normed space, nonzero vectors forming a TEA pair are positive real
multiples of one another. -/
theorem IsTEAPair.exists_pos_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {x y : E} (h : IsTEAPair x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x = t • y := by
  have hray : SameRay ℝ x y := sameRay_iff_norm_add.mpr h
  obtain ⟨r, hr, hrx⟩ := hray.symm.exists_pos_left hy hx
  exact ⟨r, hr, hrx.symm⟩

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [StrictConvexSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- In a strictly convex normed space over `𝕜`, nonzero norm-parallel vectors are `𝕜`-scalar
multiples of one another. -/
theorem IsNormParallel.exists_smul_eq {x y : V} (h : IsNormParallel 𝕜 x y)
    (hx : x ≠ 0) (hy : y ≠ 0) : ∃ c : 𝕜, x = c • y := by
  obtain ⟨μ, hμ, htea⟩ := isNormParallel_iff_exists_isTEAPair.mp h
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
  have hμy : μ • y ≠ 0 := smul_ne_zero hμ_ne hy
  obtain ⟨t, -, htx⟩ := htea.exists_pos_smul_eq hx hμy
  refine ⟨(t : 𝕜) * μ, ?_⟩
  rw [htx, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]

/-- Every `𝕜`-linear map out of a strictly convex normed space preserves TEA pairs. -/
theorem preservesTEAPairs_of_strictConvexSpace (T : V →ₗ[𝕜] W) :
    PreservesTEAPairs T := by
  intro x y hxy
  have hray : SameRay ℝ x y := sameRay_iff_norm_add.mpr hxy
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  let _ : IsScalarTower ℝ 𝕜 W := RestrictScalars.isScalarTower ℝ 𝕜 W
  exact isTEAPair_of_sameRay (hray.map (T.restrictScalars ℝ))

/-- Every `𝕜`-linear map out of a strictly convex normed space preserves norm-parallel pairs. -/
theorem preservesNormParallel_of_strictConvexSpace (T : V →ₗ[𝕜] W) :
    PreservesNormParallel T :=
  (preservesTEAPairs_of_strictConvexSpace T).preservesNormParallel

end StrictConvex

end NormedSpace

/-! ### Strict Convexity of `PiLp` and `lp` for `1 < p < ∞` -/

private lemma rclike_strictConvexSpace {𝕜 : Type*} [RCLike 𝕜] :
    StrictConvexSpace ℝ 𝕜 := by
  let _ : InnerProductSpace ℝ 𝕜 := RCLike.toInnerProductSpaceReal
  let _ : UniformConvexSpace 𝕜 := InnerProductSpace.toUniformConvexSpace (F := 𝕜)
  exact UniformConvexSpace.toStrictConvexSpace

namespace PiLp

variable {ι 𝕜 W : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- For `1 < p < ∞`, the finite `ℓ_p` space `PiLp p (fun _ : ι ↦ 𝕜)` is strictly convex. -/
theorem strictConvexSpace_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (PiLp p (fun _ : ι ↦ 𝕜)) := by
  let _ : StrictConvexSpace ℝ 𝕜 := rclike_strictConvexSpace
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hsp (u : PiLp p (fun _ : ι ↦ 𝕜)) : ∑ i : ι, ‖u i‖ ^ p.toReal = ‖u‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hq0, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) hq0.ne']
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := 𝕜) hq
  have hle_pt (i : ι) :
      ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ p.toReal ≤ 2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal := by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.convexOn.2 (Set.mem_univ (f i)) (Set.mem_univ (g i))
        (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).1 <| by
    rw [hsp, hmid, Real.one_rpow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsp, hsp, hf, hg, Real.one_rpow]
    norm_num
  ext i
  by_contra hne
  have hlt := hconv.2 (Set.mem_univ (f i)) (Set.mem_univ (g i)) hne
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt
  linarith

/-- For `1 < p < ∞`, every `𝕜`-linear map out of `PiLp p (fun _ : ι ↦ 𝕜)` preserves TEA pairs. -/
theorem preservesTEAPairs_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (T : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] W) :
    NormedSpace.PreservesTEAPairs T :=
  let _ : StrictConvexSpace ℝ (PiLp p (fun _ : ι ↦ 𝕜)) :=
    strictConvexSpace_of_one_lt_lt_top hp hp_top
  NormedSpace.preservesTEAPairs_of_strictConvexSpace T

/-- For `1 < p < ∞`, every `𝕜`-linear map out of `PiLp p (fun _ : ι ↦ 𝕜)` preserves norm-parallel
pairs. -/
theorem preservesNormParallel_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (T : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] W) :
    NormedSpace.PreservesNormParallel T :=
  (preservesTEAPairs_of_one_lt_lt_top hp hp_top T).preservesNormParallel

end PiLp

namespace lp

variable {ι 𝕜 W : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- For `1 < p < ∞`, the sequence space `lp (fun _ : ι ↦ 𝕜) p` is strictly convex. -/
theorem strictConvexSpace_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (lp (fun _ : ι ↦ 𝕜) p) := by
  let _ : StrictConvexSpace ℝ 𝕜 := rclike_strictConvexSpace
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := 𝕜) hq
  let a : ι → ℝ := fun i ↦ ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ p.toReal
  let b : ι → ℝ := fun i ↦ 2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal
  have ha_sum : HasSum a 1 := by
    have h := lp.hasSum_norm hq0 ((2⁻¹ : ℝ) • (f + g))
    rw [hmid, Real.one_rpow] at h
    exact h
  have hb_sum : HasSum b 1 := by
    have hf_sum : HasSum (fun i ↦ ‖f i‖ ^ p.toReal) 1 := by
      have h := lp.hasSum_norm hq0 f
      rwa [hf, Real.one_rpow] at h
    have hg_sum : HasSum (fun i ↦ ‖g i‖ ^ p.toReal) 1 := by
      have h := lp.hasSum_norm hq0 g
      rwa [hg, Real.one_rpow] at h
    have hsum := (hf_sum.mul_left (2⁻¹ : ℝ)).add (hg_sum.mul_left (2⁻¹ : ℝ))
    have h1 : (2⁻¹ : ℝ) * 1 + (2⁻¹ : ℝ) * 1 = 1 := by norm_num
    rwa [h1] at hsum
  have hle : ∀ i, a i ≤ b i := fun i ↦ by
    simpa only [a, b, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_add,
      smul_eq_mul] using
      hconv.convexOn.2 (Set.mem_univ (f i)) (Set.mem_univ (g i))
        (by norm_num) (by norm_num) (by norm_num)
  have hdiff_sum : HasSum (fun i ↦ b i - a i) 0 := by
    simpa using hb_sum.sub ha_sum
  have hdiff_zero : (fun i ↦ b i - a i) = 0 :=
    (hasSum_zero_iff_of_nonneg fun i ↦ sub_nonneg.mpr (hle i)).mp hdiff_sum
  ext i
  by_contra hne
  have hlt := hconv.2 (Set.mem_univ (f i)) (Set.mem_univ (g i)) hne
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt : b i - a i = 0 := congrFun hdiff_zero i
  simp only [a, b, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_add,
    smul_eq_mul] at hpt hlt
  linarith

/-- For `1 < p < ∞`, every `𝕜`-linear map out of `lp (fun _ : ι ↦ 𝕜) p` preserves TEA pairs. -/
theorem preservesTEAPairs_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (T : lp (fun _ : ι ↦ 𝕜) p →ₗ[𝕜] W) :
    NormedSpace.PreservesTEAPairs T :=
  let _ : StrictConvexSpace ℝ (lp (fun _ : ι ↦ 𝕜) p) :=
    strictConvexSpace_of_one_lt_lt_top hp hp_top
  NormedSpace.preservesTEAPairs_of_strictConvexSpace T

/-- For `1 < p < ∞`, every `𝕜`-linear map out of `lp (fun _ : ι ↦ 𝕜) p` preserves norm-parallel
pairs. -/
theorem preservesNormParallel_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (T : lp (fun _ : ι ↦ 𝕜) p →ₗ[𝕜] W) :
    NormedSpace.PreservesNormParallel T :=
  (preservesTEAPairs_of_one_lt_lt_top hp hp_top T).preservesNormParallel

end lp

/-! ### Monomial Matrices and Row-Sparsity Predicates -/

namespace Matrix

section RowSparseAndMonomial

variable {d R : Type*} [Zero R]

/-- A square matrix `A : Matrix d d R` has *at most one nonzero entry per row* if whenever
`A i j₁ ≠ 0` and `A i j₂ ≠ 0`, we have `j₁ = j₂`. -/
def AtMostOneNonzeroPerRow (A : Matrix d d R) : Prop :=
  ∀ i j₁ j₂, A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂

/-- Definitional equality for `Matrix.AtMostOneNonzeroPerRow`. -/
theorem atMostOneNonzeroPerRow_def (A : Matrix d d R) :
    AtMostOneNonzeroPerRow A = (∀ i j₁ j₂, A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂) := rfl

/-- Characterization of `Matrix.AtMostOneNonzeroPerRow`. -/
@[simp, grind =]
theorem atMostOneNonzeroPerRow_iff {A : Matrix d d R} :
    AtMostOneNonzeroPerRow A ↔ ∀ i j₁ j₂, A i j₁ ≠ 0 → A i j₂ ≠ 0 → j₁ = j₂ := Iff.rfl

/-- A square matrix `A : Matrix d d R` is a *monomial matrix* if every row and every column
contains a unique nonzero entry. -/
def IsMonomial (A : Matrix d d R) : Prop :=
  (∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0)

/-- Definitional equality for `Matrix.IsMonomial`. -/
theorem isMonomial_def (A : Matrix d d R) :
    IsMonomial A = ((∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0)) := rfl

/-- Characterization of `Matrix.IsMonomial`. -/
@[simp, grind =]
theorem isMonomial_iff {A : Matrix d d R} :
    IsMonomial A ↔ (∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0) := Iff.rfl

/-- Every monomial matrix has at most one nonzero entry per row. -/
theorem IsMonomial.atMostOneNonzeroPerRow {A : Matrix d d R} (hA : IsMonomial A) :
    AtMostOneNonzeroPerRow A := by
  intro i j₁ j₂ h₁ h₂
  obtain ⟨j, -, hj⟩ := hA.1 i
  exact (hj j₁ h₁).trans (hj j₂ h₂).symm

end RowSparseAndMonomial

section MonomialAlgebra

/-- The identity matrix over a nontrivial semiring is monomial. -/
theorem IsMonomial.one {d R : Type*} [DecidableEq d] [Semiring R] [Nontrivial R] :
    IsMonomial (1 : Matrix d d R) := by
  refine ⟨fun i ↦ ⟨i, ?_, fun j hj ↦ ?_⟩, fun j ↦ ⟨j, ?_, fun i hi ↦ ?_⟩⟩
  · simp
  · by_contra hji
    exact hj (Matrix.one_apply_ne (Ne.symm hji))
  · simp
  · by_contra hij
    exact hi (Matrix.one_apply_ne hij)

/-- The product of two monomial matrices over a domain (in particular a field) is monomial. -/
theorem IsMonomial.mul {d R : Type*} [Fintype d] [Semiring R] [NoZeroDivisors R]
    {A B : Matrix d d R} (hA : IsMonomial A) (hB : IsMonomial B) :
    IsMonomial (A * B) := by
  classical
  have hrow_mul (i k j : d) (hk : ∀ l, A i l ≠ 0 → l = k) : (A * B) i j = A i k * B k j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · intro l _ hlk; simp [Classical.not_not.mp fun h ↦ hlk (hk l h)]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hcol_mul (k i j : d) (hk : ∀ l, B l j ≠ 0 → l = k) : (A * B) i j = A i k * B k j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · intro l _ hlk; simp [Classical.not_not.mp fun h ↦ hlk (hk l h)]
    · intro h; exact (h (Finset.mem_univ k)).elim
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨k, hk, hk_u⟩ := hA.1 i
    obtain ⟨j, hj, hj_u⟩ := hB.1 k
    exact ⟨j, by dsimp only; rw [hrow_mul i k j hk_u]; exact mul_ne_zero hk hj,
      fun j' hj' ↦ by
        dsimp only at hj'; rw [hrow_mul i k j' hk_u] at hj'
        exact hj_u j' (right_ne_zero_of_mul hj')⟩
  · obtain ⟨k, hk, hk_u⟩ := hB.2 j
    obtain ⟨i, hi, hi_u⟩ := hA.2 k
    exact ⟨i, by dsimp only; rw [hcol_mul k i j hk_u]; exact mul_ne_zero hi hk,
      fun i' hi' ↦ by
        dsimp only at hi'; rw [hcol_mul k i' j hk_u] at hi'
        exact hi_u i' (left_ne_zero_of_mul hi')⟩

private lemma isMonomial_of_perm_entries {d R : Type*} [DecidableEq d] [Zero R]
    {A : Matrix d d R} (σ : Equiv.Perm d) (c : d → R) (hc : ∀ j, c j ≠ 0)
    (hA : ∀ i j, A i j = if σ j = i then c j else 0) : IsMonomial A := by
  refine ⟨fun i ↦ ⟨σ.symm i, ?_, fun j hj ↦ ?_⟩, fun j ↦ ⟨σ j, ?_, fun i hi ↦ ?_⟩⟩
  · dsimp only; rw [hA]; simp [hc]
  · dsimp only at hj; rw [hA] at hj
    by_cases h : σ j = i
    · rw [← h, σ.symm_apply_apply]
    · simp [h] at hj
  · dsimp only; rw [hA]; simp [hc]
  · dsimp only at hi; rw [hA] at hi
    by_cases h : σ j = i
    · exact h.symm
    · simp [h] at hi

/-- **TauCeti Bridge**: over a field `𝕜` with finite decidable index type `d`, `A : Matrix d d 𝕜`
is a monomial matrix iff `Matrix.toLin' A` is the underlying linear map of some
`TauCeti.monomialEquiv u σ` (equivalently, lies in `TauCeti.monomialGroup 𝕜 d`). -/
theorem isMonomial_iff_exists_monomialEquiv {𝕜 d : Type*} [Field 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} :
    IsMonomial A ↔
      ∃ (u : d → 𝕜ˣ) (σ : Equiv.Perm d),
        Matrix.toLin' A = (TauCeti.monomialEquiv u σ).toLinearMap := by
  constructor
  · intro hA
    choose colIdx hcol_ne hcol_uniq using hA.2
    choose rowIdx hrow_ne hrow_uniq using hA.1
    let σ : Equiv.Perm d := ⟨colIdx, rowIdx,
      fun j ↦ (hrow_uniq (colIdx j) j (hcol_ne j)).symm,
      fun i ↦ (hcol_uniq (rowIdx i) i (hrow_ne i)).symm⟩
    let u : d → 𝕜ˣ := fun j ↦ Units.mk0 (A (colIdx j) j) (hcol_ne j)
    refine ⟨u, σ, ?_⟩
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_toLin']
    ext i j
    rw [TauCeti.toMatrix'_monomialEquiv]
    change A i j = if colIdx j = i then A (colIdx j) j else 0
    by_cases h : colIdx j = i
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), h]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
      by_contra hne
      exact h (hcol_uniq j i hne).symm
  · rintro ⟨u, σ, hlin⟩
    have hmat : A = LinearMap.toMatrix' (TauCeti.monomialEquiv u σ : (d → 𝕜) →ₗ[𝕜] d → 𝕜) := by
      rw [← LinearMap.toMatrix'_toLin' A, hlin]
    rw [hmat]
    exact isMonomial_of_perm_entries σ (fun j ↦ (u j : 𝕜)) (fun j ↦ (u j).ne_zero)
      (TauCeti.toMatrix'_monomialEquiv u σ)

/-- **TauCeti Bridge**: over a field `𝕜` with finite decidable index type `d`, `A : Matrix d d 𝕜`
is monomial iff `Matrix.toLin' A` is the underlying linear map of some element of
`TauCeti.monomialGroup 𝕜 d`. -/
theorem isMonomial_iff_exists_mem_monomialGroup {𝕜 d : Type*} [Field 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} :
    IsMonomial A ↔ ∃ f ∈ TauCeti.monomialGroup 𝕜 d, Matrix.toLin' A = f.toLinearMap := by
  rw [isMonomial_iff_exists_monomialEquiv]
  exact ⟨fun ⟨u, σ, h⟩ ↦ ⟨_, TauCeti.monomialEquiv_mem_monomialGroup u σ, h⟩,
    fun ⟨f, hf, h⟩ ↦ let ⟨u, σ, h'⟩ := TauCeti.mem_monomialGroup.mp hf; ⟨u, σ, h' ▸ h⟩⟩

/-- Every monomial matrix over a field is invertible (`IsUnit`). -/
theorem IsMonomial.isUnit {𝕜 d : Type*} [Field 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : IsMonomial A) : IsUnit A := by
  obtain ⟨u, σ, hlin⟩ := isMonomial_iff_exists_monomialEquiv.mp hA
  rw [← Matrix.isUnit_toLin'_iff, hlin]
  exact (Module.End.isUnit_iff _).mpr (TauCeti.monomialEquiv u σ).bijective

/-- Every generalized permutation matrix is a monomial matrix. -/
theorem IsGeneralizedPermutation.isMonomial {𝕜 d : Type*} [RCLike 𝕜] [DecidableEq d]
    {U : Matrix d d 𝕜} (hU : _root_.Matrix.IsGeneralizedPermutation U) : IsMonomial U := by
  rcases hU with ⟨σ, w, hw, hU⟩
  refine isMonomial_of_perm_entries σ (fun j ↦ w (σ j))
    (fun j ↦ norm_ne_zero_iff.mp (by rw [hw (σ j)]; exact one_ne_zero)) fun i j ↦ ?_
  rw [hU i j]
  by_cases h : σ j = i
  · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), h]
  · simp [h]

/-- Over a field, a square matrix is monomial iff it has at most one nonzero entry per row and is
invertible (`IsUnit`). -/
theorem isMonomial_iff_atMostOneNonzeroPerRow_and_isUnit {𝕜 d : Type*} [Field 𝕜] [Fintype d]
    [DecidableEq d] {A : Matrix d d 𝕜} :
    IsMonomial A ↔ AtMostOneNonzeroPerRow A ∧ IsUnit A := by
  refine ⟨fun hA ↦ ⟨hA.atMostOneNonzeroPerRow, hA.isUnit⟩, ?_⟩
  rintro ⟨hrow_sparse, hunit⟩
  have hrow_exists : ∀ i : d, ∃ j : d, A i j ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective A.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr hunit
    obtain ⟨x, hx⟩ := hsurj (Pi.single i 1)
    have hi : (A *ᵥ x) i = 1 := by
      have := congrFun hx i
      simpa using this
    have hzero : (A *ᵥ x) i = 0 := by
      simp [Matrix.mulVec, dotProduct, hall]
    exact one_ne_zero (hi.symm.trans hzero)
  choose f hf_ne using hrow_exists
  have hf_uniq : ∀ i j, A i j ≠ 0 → j = f i := fun i j hij ↦ hrow_sparse i j (f i) hij (hf_ne i)
  have hf_surj : Function.Surjective f := by
    intro j
    by_contra hnot
    push Not at hnot
    have hcol_zero : ∀ i : d, A i j = 0 := fun i ↦ by
      by_contra hne
      exact hnot i (hf_uniq i j hne).symm
    have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have heq : A *ᵥ (Pi.single j (1 : 𝕜)) = A *ᵥ 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hcol_zero]
    have hsingle : Pi.single j (1 : 𝕜) = 0 := hinj heq
    exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa using congrFun hsingle j)
  have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
  refine ⟨fun i ↦ ⟨f i, hf_ne i, fun j hj ↦ hf_uniq i j hj⟩, fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := hf_surj j
  refine ⟨i, hi ▸ hf_ne i, fun i' hi' ↦ ?_⟩
  exact hf_inj ((hf_uniq i' j hi').symm.trans hi.symm)

end MonomialAlgebra

end Matrix

/-! ### Matrix–Linear-Map Bridges for `PiLp` -/

namespace PiLp

variable {n : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- The `𝕜`-linear endomorphism of `PiLp p (fun _ : Fin n ↦ 𝕜)` induced by a matrix
`A : Matrix (Fin n) (Fin n) 𝕜`. -/
def matrixToLin (p : ℝ≥0∞) (A : Matrix (Fin n) (Fin n) 𝕜) :
    PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜) :=
  LinearMap.withLpMap p (Matrix.toLin' A)

/-- The matrix in `Matrix (Fin n) (Fin n) 𝕜` representing a `𝕜`-linear endomorphism of
`PiLp p (fun _ : Fin n ↦ 𝕜)` with respect to the standard coordinate basis. -/
def linToMatrix (p : ℝ≥0∞)
    (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  LinearMap.toMatrix'
    ((WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).toLinearMap.comp
      (T.comp (WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).symm.toLinearMap))

/-- Definitional equality for `PiLp.matrixToLin`. -/
theorem matrixToLin_def (p : ℝ≥0∞) (A : Matrix (Fin n) (Fin n) 𝕜) :
    matrixToLin p A = LinearMap.withLpMap p (Matrix.toLin' A) := rfl

/-- Definitional equality for `PiLp.linToMatrix`. -/
theorem linToMatrix_def (p : ℝ≥0∞)
    (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    linToMatrix p T =
      LinearMap.toMatrix'
        ((WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).toLinearMap.comp
          (T.comp (WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).symm.toLinearMap)) := rfl

/-- Coordinate evaluation of `PiLp.matrixToLin p A x`. -/
@[simp, grind =]
theorem matrixToLin_apply (p : ℝ≥0∞) (A : Matrix (Fin n) (Fin n) 𝕜)
    (x : PiLp p (fun _ : Fin n ↦ 𝕜)) (i : Fin n) :
    matrixToLin p A x i = (A *ᵥ WithLp.ofLp x) i := rfl

/-- Entrywise formula for `PiLp.linToMatrix p T`. -/
@[simp, grind =]
theorem linToMatrix_apply (p : ℝ≥0∞)
    (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) (i j : Fin n) :
    linToMatrix p T i j = T (PiLp.single p j 1) i := by
  rw [linToMatrix, LinearMap.toMatrix'_apply]
  rfl

/-- `linToMatrix p` is a left inverse to `matrixToLin p`. -/
@[simp, grind =]
theorem linToMatrix_matrixToLin (p : ℝ≥0∞) (A : Matrix (Fin n) (Fin n) 𝕜) :
    linToMatrix p (matrixToLin p A) = A := by
  ext i j
  rw [linToMatrix_apply, matrixToLin_apply, PiLp.ofLp_single, Matrix.mulVec_single_one]
  rfl

/-- `matrixToLin p` is a left inverse to `linToMatrix p`. -/
@[simp, grind =]
theorem matrixToLin_linToMatrix (p : ℝ≥0∞)
    (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    matrixToLin p (linToMatrix p T) = T := by
  ext x i
  have hcomp :
      Matrix.toLin' (linToMatrix p T) =
        (WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).toLinearMap.comp
          (T.comp (WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).symm.toLinearMap) := by
    rw [linToMatrix, Matrix.toLin'_toMatrix']
  have happ := congrFun (LinearMap.congr_fun hcomp (WithLp.ofLp x)) i
  simpa [matrixToLin_apply, Matrix.toLin'_apply] using happ

/-- `PiLp.matrixToLin p` sends matrix multiplication to composition of linear maps. -/
@[simp, grind =]
theorem matrixToLin_mul (p : ℝ≥0∞) (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matrixToLin p (A * B) = (matrixToLin p A).comp (matrixToLin p B) := by
  ext x i
  change ((A * B) *ᵥ WithLp.ofLp x) i = (A *ᵥ (B *ᵥ WithLp.ofLp x)) i
  rw [Matrix.mulVec_mulVec]

/-- `PiLp.matrixToLin p` sends the identity matrix to the identity linear map. -/
@[simp, grind =]
theorem matrixToLin_one (p : ℝ≥0∞) :
    matrixToLin p (1 : Matrix (Fin n) (Fin n) 𝕜) = LinearMap.id := by
  ext x i
  simp

/-- `PiLp.matrixToLin p` is `𝕜`-linear in scalar multiplication. -/
@[simp, grind =]
theorem matrixToLin_smul (p : ℝ≥0∞) (c : 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    matrixToLin p (c • A) = c • matrixToLin p A := by
  ext x i
  simp [Matrix.smul_mulVec]

/-- `PiLp.linToMatrix p` sends composition of linear maps to matrix multiplication. -/
@[simp, grind =]
theorem linToMatrix_comp (p : ℝ≥0∞)
    (S T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    linToMatrix p (S.comp T) = linToMatrix p S * linToMatrix p T := by
  have h : matrixToLin p (linToMatrix p S * linToMatrix p T) = S.comp T := by
    rw [matrixToLin_mul, matrixToLin_linToMatrix, matrixToLin_linToMatrix]
  rw [← h, linToMatrix_matrixToLin]

/-- `PiLp.linToMatrix p` sends the identity linear map to the identity matrix. -/
@[simp, grind =]
theorem linToMatrix_id (p : ℝ≥0∞) :
    linToMatrix p (LinearMap.id : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) =
      1 := by
  rw [← matrixToLin_one p, linToMatrix_matrixToLin]

/-- `PiLp.matrixToLin p A` is bijective iff `A` is invertible (`IsUnit A`). -/
theorem bijective_matrixToLin_iff_isUnit (p : ℝ≥0∞) (A : Matrix (Fin n) (Fin n) 𝕜) :
    Function.Bijective (matrixToLin p A) ↔ IsUnit A := by
  have hbij : Function.Bijective (matrixToLin p A) ↔ Function.Bijective (Matrix.toLin' A) := by
    have hcomp : ⇑(matrixToLin p A) =
        WithLp.toLp p ∘ ⇑(Matrix.toLin' A) ∘ WithLp.ofLp := rfl
    rw [hcomp, (WithLp.toLp_bijective p).of_comp_iff', (WithLp.ofLp_bijective p).of_comp_iff]
  rw [hbij, ← Module.End.isUnit_iff, Matrix.isUnit_toLin'_iff]

end PiLp

end Papers.arxiv_2407_19276
