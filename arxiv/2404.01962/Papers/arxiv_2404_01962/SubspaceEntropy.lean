module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Li, Yannan Liu, Jian Lu,
   "Existence of solutions to the generalized dual Minkowski problem", arXiv:2404.01962,
   https://arxiv.org/abs/2404.01962. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Papers.arxiv_2404_01962.Basic

import PaperLib.Geometry.Convex.OrthogonalGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Canonical Ellipsoids, John-Ellipsoid Bridge, and Entropy Lower Bound (`arXiv:2404.01962`)

This module develops the canonical origin-centered ellipsoid representation, the spectral
John-ellipsoid bridge for origin-symmetric convex bodies, and the entropy-type integral lower
bound for sequences of ellipsoids under the $q$-th subspace mass inequality from Section 4.1 of
`arXiv:2404.01962`: *Existence of solutions to the generalized dual
Minkowski problem* by Mingyang Li, Yannan Liu, and Jian Lu.

## Main declarations

- `Papers.arxiv_2404_01962.ellipsoidSet`
- `Papers.arxiv_2404_01962.isCenteredSymmetricConvexBody_ellipsoidSet`
- `Papers.arxiv_2404_01962.isStarBody_ellipsoidSet`
- `Papers.arxiv_2404_01962.ellipsoidBody`
- `Papers.arxiv_2404_01962.innerSupportFun_ellipsoidBody_eq`
- `Papers.arxiv_2404_01962.innerSupportFun_ellipsoidBody_ge_coord`
- `Papers.arxiv_2404_01962.innerSupportFun_ellipsoidBody_le_max_axes`
- `Papers.arxiv_2404_01962.innerSupportFun_ellipsoidBody_ge_min_axes`
- `Papers.arxiv_2404_01962.innerSupportFun_ellipsoidBody_axis`
- `Papers.arxiv_2404_01962.radialFun_ellipsoidSet`
- `Papers.arxiv_2404_01962.exists_ellipsoidSet_eq_image_closedBall`
- `Papers.arxiv_2404_01962.exists_john_ellipsoid_canonical`
- `Papers.arxiv_2404_01962.exists_john_ellipsoid_convexBody`
- `Papers.arxiv_2404_01962.lemEnt_ellipsoid_entropy_lower_bound`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section 4.1
  (An entropy-type integral estimate), Lemma `\label{lemEnt}` and equations `\eqref{eq:1}`,
  `\eqref{eq:8}`, `\eqref{eq:2}`, `\eqref{eq:5}`, `\eqref{eq:6}`, `\eqref{eq:72}`–`\eqref{eq:81}`,
  together with the canonical ellipsoid representation and John ellipsoid inclusion `\eqref{eq:3}`
  used in Lemmas `\label{lem314}` and `\label{lem300}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped Convex ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Canonical origin-centered ellipsoids -/

section EllipsoidCarrier

variable {n : ℕ}

/-- The origin-centered ellipsoid in `ℝⁿ` with orthogonal orientation `P` and semi-axis lengths
`b : Fin n → ℝ`, defined by `‖(P y)_i / b_i‖₂ ≤ 1`. -/
def ellipsoidSet (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y : EuclideanSpace ℝ (Fin n) | ‖WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)‖ ≤ 1}

/-- Definitional unfolding of `ellipsoidSet`. -/
theorem ellipsoidSet_def (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) :
    ellipsoidSet P b =
      {y : EuclideanSpace ℝ (Fin n) | ‖WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)‖ ≤ 1} := by
  rfl

@[simp]
theorem mem_ellipsoidSet_iff {P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : Fin n → ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ ellipsoidSet P b ↔ ‖WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)‖ ≤ 1 :=
  Iff.rfl

private noncomputable def ellipsoidEquiv
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z ↦ P.symm (WithLp.toLp 2 (fun i ↦ b i * z i))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ (P y) i / b i)
      left_inv := fun z ↦ by
        ext i
        simp [mul_div_cancel_left₀ _ (hb i).ne']
      right_inv := fun y ↦ by
        apply P.injective
        ext i
        simp [mul_div_cancel₀ _ (hb i).ne']
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        ext i
        simp [mul_add]
      map_smul' := fun c x ↦ by
        rw [← map_smul]
        congr 1
        ext i
        simp [mul_left_comm] }
  e.toContinuousLinearEquiv

private lemma ellipsoidSet_eq_image_ellipsoidEquiv
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    ellipsoidSet P b = (ellipsoidEquiv P b hb) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext y
  simp only [mem_ellipsoidSet_iff, mem_image, mem_closedBall_zero_iff]
  constructor
  · intro hy
    refine ⟨(ellipsoidEquiv P b hb).symm y, hy, (ellipsoidEquiv P b hb).apply_symm_apply y⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [ellipsoidEquiv, mul_div_cancel_left₀ _ (hb _).ne'] using hz

/-- Every origin-centered ellipsoid with strictly positive semi-axes is a centered symmetric
convex body. -/
theorem isCenteredSymmetricConvexBody_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    Convex.IsCenteredSymmetricConvexBody (ellipsoidSet P b) := by
  rw [ellipsoidSet_eq_image_ellipsoidEquiv P b hb]
  exact (Convex.isCenteredSymmetricConvexBody_closedBall zero_lt_one).image_continuousLinearEquiv
    (ellipsoidEquiv P b hb)

/-- Every origin-centered ellipsoid with strictly positive semi-axes is compact. -/
theorem isCompact_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    IsCompact (ellipsoidSet P b) := by
  rw [ellipsoidSet_eq_image_ellipsoidEquiv P b hb]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image
    (ellipsoidEquiv P b hb).continuous

/-- Every origin-centered ellipsoid with strictly positive semi-axes is convex. -/
theorem convex_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    Convex ℝ (ellipsoidSet P b) :=
  (isCenteredSymmetricConvexBody_ellipsoidSet P b hb).convex

/-- The origin lies in the interior of every origin-centered ellipsoid with positive semi-axes. -/
theorem zero_mem_interior_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (ellipsoidSet P b) :=
  (isCenteredSymmetricConvexBody_ellipsoidSet P b hb).zero_mem_interior

/-- Every origin-centered ellipsoid with strictly positive semi-axes is origin-symmetric. -/
theorem isOriginSymmetricSet_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    IsOriginSymmetricSet (ellipsoidSet P b) :=
  isOriginSymmetricSet_iff.mpr fun _ hx ↦
    (isCenteredSymmetricConvexBody_ellipsoidSet P b hb).neg_mem hx

/-- Every origin-centered ellipsoid with strictly positive semi-axes is a star body. -/
theorem isStarBody_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    Convex.IsStarBody (ellipsoidSet P b) :=
  Convex.isStarBody_of_isCompact_convex (isCompact_ellipsoidSet P b hb)
    (convex_ellipsoidSet P b hb) (zero_mem_interior_ellipsoidSet P b hb)

/-- Positive scaling of an origin-centered ellipsoid scales its semi-axes by the same factor. -/
theorem smul_ellipsoidSet_pos
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    c • ellipsoidSet P b = ellipsoidSet P (fun i ↦ c * b i) := by
  ext y
  simp only [mem_smul_set, mem_ellipsoidSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have heq : WithLp.toLp 2 (fun i : Fin n ↦ (P (c • z)) i / (c * b i)) =
        WithLp.toLp 2 (fun i : Fin n ↦ (P z) i / b i) := by
      ext i
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ hc.ne']
    rwa [heq]
  · intro hy
    refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    have heq : WithLp.toLp 2 (fun i : Fin n ↦ (P (c⁻¹ • y)) i / b i) =
        WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / (c * b i)) := by
      ext i
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      field_simp [hc.ne']
    rwa [heq]

/-- The bundled `ConvexBody` associated to an origin-centered ellipsoid with positive semi-axes. -/
def ellipsoidBody (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := ellipsoidSet P b
  convex' := convex_ellipsoidSet P b hb
  isCompact' := isCompact_ellipsoidSet P b hb
  nonempty' := ⟨0, interior_subset (zero_mem_interior_ellipsoidSet P b hb)⟩

/-- Definitional unfolding of `ellipsoidBody`. -/
theorem ellipsoidBody_def (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (ellipsoidBody P b hb : Set (EuclideanSpace ℝ (Fin n))) = ellipsoidSet P b := by
  rfl

@[simp]
theorem coe_ellipsoidBody (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (ellipsoidBody P b hb : Set (EuclideanSpace ℝ (Fin n))) = ellipsoidSet P b := by
  rfl

@[simp]
theorem mem_ellipsoidBody_iff {P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : Fin n → ℝ} {hb : ∀ i, 0 < b i} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ ellipsoidBody P b hb ↔ ‖WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)‖ ≤ 1 :=
  Iff.rfl

/-- The origin lies in the interior of `ellipsoidBody P b hb`. -/
theorem zero_mem_interior_ellipsoidBody
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (ellipsoidBody P b hb : Set (EuclideanSpace ℝ (Fin n))) :=
  zero_mem_interior_ellipsoidSet P b hb

/-- `ellipsoidBody P b hb` is origin-symmetric. -/
theorem isOriginSymmetric_ellipsoidBody
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (ellipsoidBody P b hb).IsOriginSymmetric := by
  rw [ConvexBody.isOriginSymmetric_iff]
  exact fun _ hx ↦ (isOriginSymmetricSet_ellipsoidSet P b hb).neg_mem hx

/-- Exact support function formula for an origin-centered ellipsoid:
`h_E(x) = ‖(b_i * (P x)_i)_i‖₂`. -/
theorem innerSupportFun_ellipsoidBody_eq
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidBody P b hb).innerSupportFun x =
      ‖WithLp.toLp 2 (fun i : Fin n ↦ b i * (P x) i)‖ := by
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ b i * (P x) i)
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro y hy
    set z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)
    have hz_norm : ‖z‖ ≤ 1 := hy
    have hinner : ⟪y, x⟫ = ⟪z, w⟫ := by
      rw [← P.inner_map_map y x, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, z, w]
      have hbi : b i ≠ 0 := (hb i).ne'
      field_simp [hbi]
    calc ⟪y, x⟫ = ⟪z, w⟫ := hinner
      _ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hz_norm (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  · by_cases hw : w = 0
    · rw [hw, norm_zero]
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ellipsoidBody P b hb :=
        interior_subset (zero_mem_interior_ellipsoidBody P b hb)
      simpa using (ellipsoidBody P b hb).inner_le_innerSupportFun x h0
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set z : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
      set y : EuclideanSpace ℝ (Fin n) := P.symm (WithLp.toLp 2 (fun i : Fin n ↦ b i * z i))
      have hy_mem : y ∈ ellipsoidBody P b hb := by
        rw [mem_ellipsoidBody_iff]
        have heq : WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i) = z := by
          ext i
          simp [y, mul_div_cancel_left₀ _ (hb i).ne']
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
          inv_mul_cancel₀ hwn.ne']
      have hinner : ⟪y, x⟫ = ‖w‖ := by
        rw [← P.inner_map_map y x, PiLp.inner_apply]
        have hsum : ∑ i : Fin n, ⟪(P y) i, (P x) i⟫ = ⟪z, w⟫ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [y, LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply, conj_trivial, w]
          ring
        rw [hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hwn.ne']
      calc ‖w‖ = ⟪y, x⟫ := hinner.symm
        _ ≤ (ellipsoidBody P b hb).innerSupportFun x :=
          (ellipsoidBody P b hb).inner_le_innerSupportFun x hy_mem

/-- Coordinatewise lower bound on the support function of an origin-centered ellipsoid:
`b_i * |(P x)_i| ≤ h_E(x)`. -/
theorem innerSupportFun_ellipsoidBody_ge_coord
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    b i * |(P x) i| ≤ (ellipsoidBody P b hb).innerSupportFun x := by
  rw [innerSupportFun_ellipsoidBody_eq]
  have hle := PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin n ↦ b j * (P x) j)) i
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (hb i)] using hle

/-- Evaluation of the support function of an origin-centered ellipsoid along its `i`-th
principal axis. -/
theorem innerSupportFun_ellipsoidBody_axis
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (i : Fin n) :
    (ellipsoidBody P b hb).innerSupportFun (P.symm (EuclideanSpace.single i 1)) = b i := by
  rw [innerSupportFun_ellipsoidBody_eq]
  have heq : WithLp.toLp 2 (fun j : Fin n ↦ b j * (P (P.symm (EuclideanSpace.single i 1))) j) =
      EuclideanSpace.single i (b i) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [heq, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (hb i)]

/-- Upper bound on the support function of an origin-centered ellipsoid with nondecreasing
semi-axes on the unit sphere: `h_E(u) ≤ b_{n-1}`. -/
theorem innerSupportFun_ellipsoidBody_le_max_axes [NeZero n]
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (hb_mono : Monotone b)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (ellipsoidBody P b hb).innerSupportFun u.1 ≤
      b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  set bmax := b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hbmax_nonneg : 0 ≤ bmax := (hb _).le
  rw [innerSupportFun_ellipsoidBody_eq]
  have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ b i * (P u.1) i)‖ ^ 2 ≤ bmax ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ i : Fin n, ‖b i * (P u.1) i‖ ^ 2 ≤ ∑ i : Fin n, bmax ^ 2 * ‖(P u.1) i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hbi_le : b i ≤ bmax := hb_mono (Nat.le_sub_one_of_lt i.2)
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [hb i]) hbi_le) (sq_nonneg _)
    calc ∑ i : Fin n, ‖b i * (P u.1) i‖ ^ 2
      _ ≤ ∑ i : Fin n, bmax ^ 2 * ‖(P u.1) i‖ ^ 2 := hle
      _ = bmax ^ 2 * ∑ i : Fin n, ‖(P u.1) i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = bmax ^ 2 * ‖P u.1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ = bmax ^ 2 := by rw [P.norm_map, norm_eq_of_mem_sphere u, one_pow, mul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦ b i * (P u.1) i))]

/-- Lower bound on the support function of an origin-centered ellipsoid with nondecreasing
semi-axes on the unit sphere: `b_0 ≤ h_E(u)`. -/
theorem innerSupportFun_ellipsoidBody_ge_min_axes [NeZero n]
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (hb_mono : Monotone b)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    b 0 ≤ (ellipsoidBody P b hb).innerSupportFun u.1 := by
  have hb0_nonneg : 0 ≤ b 0 := (hb 0).le
  rw [innerSupportFun_ellipsoidBody_eq]
  have hsq : b 0 ^ 2 ≤ ‖WithLp.toLp 2 (fun i : Fin n ↦ b i * (P u.1) i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ i : Fin n, b 0 ^ 2 * ‖(P u.1) i‖ ^ 2 ≤ ∑ i : Fin n, ‖b i * (P u.1) i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_eq_abs, sq_abs]
      have h0_le : b 0 ≤ b i := hb_mono (Fin.zero_le i)
      exact sq_le_sq' (by linarith [hb 0]) h0_le
    calc b 0 ^ 2
      _ = b 0 ^ 2 * ‖P u.1‖ ^ 2 := by rw [P.norm_map, norm_eq_of_mem_sphere u, one_pow, mul_one]
      _ = b 0 ^ 2 * ∑ i : Fin n, ‖(P u.1) i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ = ∑ i : Fin n, b 0 ^ 2 * ‖(P u.1) i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ‖b i * (P u.1) i‖ ^ 2 := hle
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦ b i * (P u.1) i))]

/-- Exact radial function formula for an origin-centered ellipsoid on nonzero vectors. -/
theorem radialFun_ellipsoidSet_of_ne_zero
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    Convex.radialFun (ellipsoidSet P b) u =
      (‖WithLp.toLp 2 (fun i : Fin n ↦ (P u) i / b i)‖)⁻¹ := by
  set a : ℝ := ‖WithLp.toLp 2 (fun i : Fin n ↦ (P u) i / b i)‖
  have ha_pos : 0 < a := by
    rw [norm_pos_iff]
    intro h0
    apply hu
    apply P.injective
    rw [map_zero]
    ext i
    have hi : (P u) i / b i = 0 := by
      have := congr_fun (congr_arg WithLp.ofLp h0) i
      simpa using this
    exact (div_eq_zero_iff.mp hi).resolve_right (hb i).ne'
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ ellipsoidSet P b} = Icc 0 a⁻¹ := by
    ext c
    simp only [mem_ofPred_eq, mem_ellipsoidSet_iff, mem_Icc]
    refine and_congr_right fun hc ↦ ?_
    have hsmul : WithLp.toLp 2 (fun i : Fin n ↦ (P (c • u)) i / b i) =
        c • WithLp.toLp 2 (fun i : Fin n ↦ (P u) i / b i) := by
      ext i
      simp [map_smul, mul_div_assoc]
    rw [hsmul, norm_smul, Real.norm_of_nonneg hc]
    exact ⟨fun h ↦ by
        have h1 : c ≤ 1 / a := (le_div_iff₀ ha_pos).mpr h
        simpa [one_div] using h1,
      fun h ↦ by
        have h1 : c ≤ 1 / a := by simpa [one_div] using h
        exact (le_div_iff₀ ha_pos).mp h1⟩
  rw [Convex.radialFun_def, hset, csSup_Icc (inv_nonneg.mpr ha_pos.le)]

/-- Exact radial function formula for an origin-centered ellipsoid on the unit sphere `S^{n-1}`. -/
theorem radialFun_ellipsoidSet
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Convex.radialFun (ellipsoidSet P b) u.1 =
      (‖WithLp.toLp 2 (fun i : Fin n ↦ (P u.1) i / b i)‖)⁻¹ := by
  refine radialFun_ellipsoidSet_of_ne_zero P b hb ?_
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

end EllipsoidCarrier

/-! ### Section 2: Spectral decomposition and John-ellipsoid bridge -/

section JohnEllipsoidBridge

variable {n : ℕ}

/-- Every linear image `T (closedBall 0 1)` of the Euclidean unit ball by a continuous linear
equivalence `T : ℝⁿ ≃L ℝⁿ` is an `ellipsoidSet P b` with `0 < b 0 ≤ ... ≤ b (n - 1)`. -/
theorem exists_ellipsoidSet_eq_image_closedBall
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Fin n → ℝ),
      (∀ i, 0 < b i) ∧ Monotone b ∧
        ellipsoidSet P b = T '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := T.symm.toLinearMap
  let S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.adjoint A ∘ₗ A
  have hS_symm : S.IsSymmetric := by
    intro x y
    simp only [S, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
  have hS_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < RCLike.re ⟪x, S x⟫ := by
    intro x hx
    simp only [S, LinearMap.comp_apply, LinearMap.adjoint_inner_right, RCLike.re_to_real,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun hAx ↦ hx (T.symm.injective (by simpa [A] using hAx)))
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hS_symm.eigenvectorBasis hn
  let lam : Fin n → ℝ := hS_symm.eigenvalues hn
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦
    eigenvalue_pos_of_pos (hS_symm.hasEigenvalue_eigenvalues hn i) hS_pos
  have hlam_anti : Antitone lam := hS_symm.eigenvalues_antitone hn
  let P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := B.repr
  let b : Fin n → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹
  have hb_pos : ∀ i : Fin n, 0 < b i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hlam_pos i))
  have hb_mono : Monotone b := by
    intro i j hij
    exact inv_anti₀ (Real.sqrt_pos.mpr (hlam_pos j)) (Real.sqrt_le_sqrt (hlam_anti hij))
  refine ⟨P, b, hb_pos, hb_mono, ?_⟩
  ext y
  have hnorm_sq : ‖T.symm y‖ ^ 2 =
      ‖WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)‖ ^ 2 := by
    have h1 : ‖T.symm y‖ ^ 2 = ⟪y, S y⟫ := by
      simp [S, A, LinearMap.adjoint_inner_right]
    rw [h1, ← P.inner_map_map y (S y), PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : (P (S y)) i = lam i * (P y) i :=
      hS_symm.eigenvectorBasis_apply_self_apply hn y i
    simp only [RCLike.inner_apply, conj_trivial, heig, Real.norm_eq_abs, sq_abs, b, div_inv_eq_mul]
    rw [mul_pow, Real.sq_sqrt (hlam_pos i).le]
    ring
  have hnorm_eq : ‖T.symm y‖ = ‖WithLp.toLp 2 (fun i : Fin n ↦ (P y) i / b i)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  simp only [mem_ellipsoidSet_iff, mem_image, mem_closedBall_zero_iff]
  constructor
  · intro hy
    exact ⟨T.symm y, hnorm_eq.le.trans hy, T.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hnorm_eq, T.symm_apply_apply]
    exact hx

/-- Centered symmetric John ellipsoid theorem in canonical axis-ordered coordinates:
for every centered symmetric convex body `B ⊆ ℝⁿ`, there exist an orthogonal transformation `P`
and semi-axis lengths `0 < b 0 ≤ ... ≤ b (n - 1)` such that
`ellipsoidSet P b ⊆ B ⊆ √n • ellipsoidSet P b`. -/
theorem exists_john_ellipsoid_canonical
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : Convex.IsCenteredSymmetricConvexBody B) :
    ∃ (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Fin n → ℝ),
      (∀ i, 0 < b i) ∧ Monotone b ∧
        ellipsoidSet P b ⊆ B ∧ B ⊆ Real.sqrt (n : ℝ) • ellipsoidSet P b := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (Convex.MinkowskiNormedSpace B hB) := by
    rw [Convex.MinkowskiNormedSpace.finrank_eq]
  obtain ⟨T₀, hT₀⟩ := TauCeti.exists_isMaxVolumeEllipsoid hdim
  let e := Convex.MinkowskiNormedSpace.continuousLinearEquiv B hB
  let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := T₀.trans e
  have hsub_left : T '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    have hnorm : ‖T₀ x‖ ≤ 1 :=
      ((T₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] Convex.MinkowskiNormedSpace B hB).le_of_opNorm_le
        hT₀.norm_le_one x).trans (by simpa using hx)
    rw [Convex.MinkowskiNormedSpace.norm_eq_gauge] at hnorm
    exact hB.mem_iff_gauge_le_one.mpr hnorm
  have hsub_right : B ⊆ Real.sqrt (n : ℝ) • (T '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro y hy
    let x : EuclideanSpace ℝ (Fin n) := T.symm y
    have hTx : T x = y := T.apply_symm_apply y
    have hT₀x : ‖T₀ x‖ ≤ 1 := by
      have hof : (T₀ x).ofMinkowski = y := hTx
      rw [Convex.MinkowskiNormedSpace.norm_eq_gauge, hof]
      exact hB.mem_iff_gauge_le_one.mp hy
    have hx_norm : ‖x‖ ≤ Real.sqrt (n : ℝ) := by
      have hle := hT₀.norm_le_sqrt_finrank_mul_norm_apply x
      rw [finrank_euclideanSpace_fin] at hle
      exact hle.trans (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hx0 : x = 0 := by
        rw [Nat.cast_zero, Real.sqrt_zero] at hx_norm
        exact norm_le_zero_iff.mp hx_norm
      refine ⟨0, ⟨0, by simp, map_zero T⟩, ?_⟩
      simp [← hTx, hx0]
    · have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      refine ⟨T ((Real.sqrt (n : ℝ))⁻¹ • x), ⟨(Real.sqrt (n : ℝ))⁻¹ • x, ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
        exact (inv_mul_le_iff₀ hsq_pos).mpr (by simpa using hx_norm)
      · dsimp only
        rw [map_smul, smul_inv_smul₀ hsq_pos.ne', hTx]
  obtain ⟨P, b, hb_pos, hb_mono, hE_eq⟩ := exists_ellipsoidSet_eq_image_closedBall T
  refine ⟨P, b, hb_pos, hb_mono, ?_, ?_⟩
  · rwa [hE_eq]
  · rwa [hE_eq]

/-- John ellipsoid bridge directly on an origin-symmetric `ConvexBody` containing `0` in its
interior, giving both set inclusions and support-function comparisons. -/
theorem exists_john_ellipsoid_convexBody
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hsym : K.IsOriginSymmetric) :
    ∃ (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Fin n → ℝ)
      (hb : ∀ i, 0 < b i),
      Monotone b ∧
        ellipsoidSet P b ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
        (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ Real.sqrt (n : ℝ) • ellipsoidSet P b ∧
        (∀ u : EuclideanSpace ℝ (Fin n),
          (ellipsoidBody P b hb).innerSupportFun u ≤ K.innerSupportFun u ∧
          K.innerSupportFun u ≤ Real.sqrt (n : ℝ) * (ellipsoidBody P b hb).innerSupportFun u) := by
  have hB : Convex.IsCenteredSymmetricConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨K.convex, K.isCompact.isClosed, K.isCompact.isBounded, h0, fun _ hx ↦ hsym.neg_mem hx⟩
  obtain ⟨P, b, hb_pos, hb_mono, hsub_l, hsub_r⟩ := exists_john_ellipsoid_canonical hB
  refine ⟨P, b, hb_pos, hb_mono, hsub_l, hsub_r, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [ConvexBody.innerSupportFun_le_iff]
    exact fun x hx ↦ K.inner_le_innerSupportFun u (hsub_l hx)
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hsub_r hx
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      ((ellipsoidBody P b hb_pos).inner_le_innerSupportFun u hy) (Real.sqrt_nonneg _)

end JohnEllipsoidBridge

/-! ### Section 3: Spherical partition and entropy-type integral estimate -/

section EntropyLowerBound

variable {n : ℕ}

private def sphPartition (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (i : Fin n) : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {u | (∀ j : Fin n, i < j → |(P u.1) j| ≤ δ) ∧ δ < |(P u.1) i|}

private lemma measurableSet_sphPartition
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    MeasurableSet (sphPartition P δ i) := by
  have hcont : ∀ j : Fin n, Continuous
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ |(P u.1) j|) := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
      (P.continuous.comp continuous_subtype_val)).abs
  have heq : sphPartition P δ i =
      (⋂ (j : Fin n) (_ : i < j), {u | |(P u.1) j| ≤ δ}) ∩ {u | δ < |(P u.1) i|} := by
    ext u
    simp [sphPartition]
  rw [heq]
  refine (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_).inter ?_
  · exact (isClosed_le (hcont j) continuous_const).measurableSet
  · exact (isOpen_lt continuous_const (hcont i)).measurableSet

private lemma pairwise_disjoint_sphPartition
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Pairwise fun i j ↦ Disjoint (sphPartition P δ i) (sphPartition P δ j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hui huj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hui.1 j hlt, huj.2]
  · linarith [huj.1 i hgt, hui.2]

private lemma iUnion_sphPartition_eq_univ [NeZero n]
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ0 : 0 < δ) (hδn : δ < 1 / Real.sqrt (n : ℝ)) :
    (⋃ i : Fin n, sphPartition P δ i) = univ := by
  classical
  ext u
  simp only [mem_iUnion, mem_univ, iff_true]
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ δ < |(P u.1) j|)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hle : ∀ j : Fin n, |(P u.1) j| ≤ δ := by
      intro j
      by_contra hlt
      push Not at hlt
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hne] at hj
      exact Finset.notMem_empty j hj
    have hsum : (1 : ℝ) ≤ (n : ℝ) * δ ^ 2 := by
      calc (1 : ℝ) = ‖P u.1‖ ^ 2 := by rw [P.norm_map, norm_eq_of_mem_sphere u, one_pow]
        _ = ∑ j : Fin n, ‖(P u.1) j‖ ^ 2 := EuclideanSpace.norm_sq_eq (P u.1)
        _ ≤ ∑ _j : Fin n, δ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg ((P u.1) j)]) (hle j)
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hsq_lt : δ ^ 2 < 1 / (n : ℝ) := by
      have h1 : δ ^ 2 < (1 / Real.sqrt (n : ℝ)) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hn_pos]) hδn
      rwa [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at h1
    have hmul_lt : (n : ℝ) * δ ^ 2 < 1 := by
      have := mul_lt_mul_of_pos_left hsq_lt hn_pos
      rwa [mul_one_div_cancel hn_pos.ne'] at this
    linarith
  let i := S.max' hS
  refine ⟨i, fun j hij ↦ ?_, (Finset.mem_filter.mp (S.max'_mem hS)).2⟩
  by_contra hgt
  push Not at hgt
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
  exact absurd (S.le_max' j hj_mem) (not_le_of_gt hij)

private lemma biUnion_ge_sphPartition
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) (k : Fin n) :
    (⋃ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), sphPartition P δ j) =
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ∃ j : Fin n, k ≤ j ∧ δ < |(P u.1) j|} := by
  classical
  ext u
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hkj, hj⟩
    exact ⟨j, hkj, hj.2⟩
  · rintro ⟨j, hkj, hj_gt⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ δ < |(P u.1) r|)
    have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt⟩⟩
    let m := S.max' hS
    refine ⟨m, hkj.trans (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt⟩)), ?_,
      (Finset.mem_filter.mp (S.max'_mem hS)).2⟩
    intro r hmr
    by_contra hgt
    push Not at hgt
    exact absurd (S.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩))
      (not_le_of_gt hmr)

private noncomputable def coordSubspace
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (fun i : {j : Fin n // j.1 < k} ↦
    P.symm (EuclideanSpace.single i.1 1)))

private lemma mem_coordSubspace_iff
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ coordSubspace P k ↔ ∀ j : Fin n, k ≤ j.1 → (P x) j = 0 := by
  classical
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ j : Fin n, k ≤ j.1 → (P y) j = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, hi⟩, rfl⟩ j hj
      simp only [LinearIsometryEquiv.apply_symm_apply, PiLp.single_apply]
      have hne : j ≠ i := fun h ↦ by omega
      simp [hne]
    · intro j _; simp
    · intro y z _ _ hy hz j hj
      simp [map_add, hy j hj, hz j hj]
    · intro a y _ hy j hj
      simp [map_smul, hy j hj]
  · intro hx
    have hdecomp : x = ∑ i : Fin n, (P x) i • P.symm (EuclideanSpace.single i 1) := by
      apply P.injective
      ext j
      simp [map_sum, map_smul, Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.1 < k
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hx i (Nat.le_of_not_lt hi), zero_smul]
      exact Submodule.zero_mem _

private lemma finrank_coordSubspace
    (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (coordSubspace P k) = k := by
  have horth : Orthonormal ℝ (fun i : {j : Fin n // j.1 < k} ↦
      P.symm (EuclideanSpace.single i.1 1)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [P.symm.inner_map_map, EuclideanSpace.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]
  rw [coordSubspace, finrank_span_eq_card horth.linearIndependent]
  have heq : {j : Fin n // j.1 < k} ≃ Fin k :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩
      invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

private lemma sum_range_sub_succ_mul (F x' : ℕ → ℝ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (F i - F (i + 1)) * x' i =
      F 0 * x' 0 - F (m + 1) * x' m +
        ∑ k ∈ Finset.range m, F (k + 1) * (x' (k + 1) - x' k)
  | 0 => by simp; ring
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub_succ_mul F x' m, Finset.sum_range_succ]
    ring

private lemma abel_weighted_log_lower_bound [NeZero n] {q ε₀ : ℝ}
    (hq0 : 0 < q) (hqn : q < (n : ℝ)) {m x : Fin n → ℝ}
    (hm_sum : ∑ i : Fin n, m i = 1) (hx_mono : Monotone x)
    (htail : ∀ k : Fin n, 0 < k.1 →
      ε₀ + max ((q - (k.1 : ℝ)) / q) 0 ≤ ∑ j : Fin n, if k ≤ j then m j else 0) :
    ε₀ * x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ + (-ε₀) * x 0 +
        ((q - (Nat.ceil q : ℝ)) / q) *
          x ⟨Nat.ceil q - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.ceil_pos.mpr hq0) Nat.one_pos)
            (Nat.ceil_le.mpr hqn.le)⟩ +
        ∑ i : Fin n, (if i.1 < Nat.ceil q then (1 / q) * x i else 0) ≤
      ∑ i : Fin n, m i * x i := by
  let x' : ℕ → ℝ := fun k ↦ if h : k < n then x ⟨k, h⟩ else 0
  let M : ℕ → ℝ := fun k ↦ ∑ j : Fin n, if k ≤ j.1 then m j else 0
  let τ : ℕ → ℝ := fun k ↦ max ((q - (k : ℝ)) / q) 0
  let G : ℕ → ℝ := fun k ↦ if 1 ≤ k ∧ k < n then ε₀ else 0
  have hM0 : M 0 = 1 := by simp [M, hm_sum]
  have hMn : M n = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [not_le_of_gt j.2]
  have hτ0 : τ 0 = 1 := by
    simp only [τ, Nat.cast_zero, sub_zero, div_self hq0.ne', max_eq_left zero_le_one]
  have hτn : τ n = 0 := by
    simp only [τ, max_eq_right_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
  have hG0 : G 0 = 0 := by simp [G]
  have hGn : G n = 0 := by simp [G]
  have hn_pos : 0 < n := NeZero.pos n
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
  have hM_diff : ∀ i : Fin n, M i.1 - M (i.1 + 1) = m i := by
    intro i
    simp only [M, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      by_cases hij : i.1 ≤ j.1
      · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h ↦ hji (Fin.ext h).symm)
        simp [hij, Nat.succ_le_of_lt hlt]
      · have hnot : ¬ (i.1 + 1 ≤ j.1) := by omega
        simp [hij, hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_eq : ∀ F : ℕ → ℝ, F n = 0 →
      ∑ i : Fin n, (F i.1 - F (i.1 + 1)) * x i =
        F 0 * x 0 + ∑ k ∈ Finset.range (n - 1), F (k + 1) * (x' (k + 1) - x' k) := by
    intro F hFn
    have h1 : ∑ i : Fin n, (F i.1 - F (i.1 + 1)) * x i =
        ∑ i ∈ Finset.range ((n - 1) + 1), (F i - F (i + 1)) * x' i := by
      rw [hn_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ (F k - F (k + 1)) * x' k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [x', i.2]
    rw [h1, sum_range_sub_succ_mul F x' (n - 1), hn_eq, hFn, zero_mul, sub_zero]
    simp [x', hn_pos]
  have hLHS : ∑ i : Fin n, m i * x i =
      x 0 + ∑ k ∈ Finset.range (n - 1), M (k + 1) * (x' (k + 1) - x' k) := by
    have := hsum_eq M hMn
    simp_rw [hM_diff] at this
    rw [this, hM0, one_mul]
  have hτ_sum : ∑ i : Fin n, (τ i.1 - τ (i.1 + 1)) * x i =
      x 0 + ∑ k ∈ Finset.range (n - 1), τ (k + 1) * (x' (k + 1) - x' k) := by
    rw [hsum_eq τ hτn, hτ0, one_mul]
  have hG_sum : ∑ k ∈ Finset.range (n - 1), G (k + 1) * (x' (k + 1) - x' k) =
      ε₀ * x ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ + (-ε₀) * x 0 := by
    have hcongr : ∑ k ∈ Finset.range (n - 1), G (k + 1) * (x' (k + 1) - x' k) =
        ε₀ * ∑ k ∈ Finset.range (n - 1), (x' (k + 1) - x' k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n - 1 := Finset.mem_range.mp hk
      have hk1 : 1 ≤ k + 1 ∧ k + 1 < n := by omega
      simp [G, hk1]
    rw [hcongr, Finset.sum_range_sub]
    have hlast : x' (n - 1) = x ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ := by
      simp [x', Nat.sub_lt hn_pos Nat.one_pos]
    have hzero : x' 0 = x 0 := by simp [x', hn_pos]
    rw [hlast, hzero]
    ring
  have hstep : ∑ k ∈ Finset.range (n - 1), (G (k + 1) + τ (k + 1)) * (x' (k + 1) - x' k) ≤
      ∑ k ∈ Finset.range (n - 1), M (k + 1) * (x' (k + 1) - x' k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < n - 1 := Finset.mem_range.mp hk
    have hk1_lt : k + 1 < n := by omega
    have hk_lt_n : k < n := by omega
    have hdiff_nonneg : 0 ≤ x' (k + 1) - x' k := by
      simp only [x', hk1_lt, hk_lt_n, ↓reduceDIte, sub_nonneg]
      exact hx_mono (show (⟨k, hk_lt_n⟩ : Fin n) ≤ ⟨k + 1, hk1_lt⟩ from Nat.le_succ k)
    have hM_ge : G (k + 1) + τ (k + 1) ≤ M (k + 1) := by
      have hk1 : 1 ≤ k + 1 ∧ k + 1 < n := by omega
      have htail' := htail ⟨k + 1, hk1_lt⟩ (Nat.succ_pos k)
      have hMeq : M (k + 1) = ∑ j : Fin n, if (⟨k + 1, hk1_lt⟩ : Fin n) ≤ j then m j else 0 := by
        simp [M, Fin.le_def]
      simpa [G, hk1, τ, hMeq] using htail'
    exact mul_le_mul_of_nonneg_right hM_ge hdiff_nonneg
  set c : ℕ := Nat.ceil q
  have hc_pos : 0 < c := Nat.ceil_pos.mpr hq0
  have hc_le : c ≤ n := Nat.ceil_le.mpr hqn.le
  have hq_le_c : q ≤ (c : ℝ) := Nat.le_ceil q
  have hc_sub_lt_q : ((c - 1 : ℕ) : ℝ) < q := by
    by_contra hle
    push Not at hle
    have := Nat.ceil_le.mpr hle
    omega
  have hτ_eval : ∀ j : ℕ, τ j = if j < c then (q - (j : ℝ)) / q else 0 := by
    intro j
    by_cases hj : j < c
    · have hj_le : j ≤ c - 1 := Nat.le_sub_one_of_lt hj
      have hj_real : (j : ℝ) < q := lt_of_le_of_lt (Nat.cast_le.mpr hj_le) hc_sub_lt_q
      have hpos : 0 ≤ (q - (j : ℝ)) / q := div_nonneg (by linarith) hq0.le
      simp [τ, hj, max_eq_left hpos]
    · have hj_ge : c ≤ j := Nat.le_of_not_lt hj
      have hcj : (c : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_ge
      have hnonpos : (q - (j : ℝ)) / q ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
      simp [τ, hj, max_eq_right hnonpos]
  have hτ_diff : ∀ i : Fin n,
      τ i.1 - τ (i.1 + 1) =
        (if i.1 = c - 1 then (q - (c : ℝ)) / q else 0) +
          (if i.1 < c then 1 / q else 0) := by
    intro i
    rw [hτ_eval i.1, hτ_eval (i.1 + 1)]
    by_cases h1 : i.1 + 1 < c
    · have hlt : i.1 < c := by omega
      have hne : i.1 ≠ c - 1 := by omega
      simp only [h1, hlt, hne, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one]
      field_simp [hq0.ne']
      ring
    · by_cases h2 : i.1 = c - 1
      · have hlt : i.1 < c := by omega
        have hc_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [Nat.cast_sub hc_pos, Nat.cast_one]
        simp only [h1, hlt, ↓reduceIte, sub_zero]
        rw [h2]
        simp only [↓reduceIte, hc_cast]
        field_simp [hq0.ne']
        ring
      · have hnot : ¬ (i.1 < c) := by omega
        simp [h1, h2, hnot]
  have hτ_final : ∑ i : Fin n, (τ i.1 - τ (i.1 + 1)) * x i =
      ((q - (c : ℝ)) / q) *
        x ⟨c - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hc_pos Nat.one_pos) hc_le⟩ +
      ∑ i : Fin n, (if i.1 < c then (1 / q) * x i else 0) := by
    have h1 : ∑ i : Fin n, (τ i.1 - τ (i.1 + 1)) * x i =
        (∑ i : Fin n, (if i.1 = c - 1 then ((q - (c : ℝ)) / q) * x i else 0)) +
          ∑ i : Fin n, (if i.1 < c then (1 / q) * x i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hτ_diff i, add_mul]
      split_ifs <;> ring
    rw [h1]
    congr 1
    let ic : Fin n := ⟨c - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hc_pos Nat.one_pos) hc_le⟩
    rw [Finset.sum_eq_single ic]
    · simp [ic]
    · intro i _ hi
      have hne : i.1 ≠ c - 1 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ ic) hi
  have hcomb : ∑ k ∈ Finset.range (n - 1), (G (k + 1) + τ (k + 1)) * (x' (k + 1) - x' k) =
      (∑ k ∈ Finset.range (n - 1), G (k + 1) * (x' (k + 1) - x' k)) +
        ∑ k ∈ Finset.range (n - 1), τ (k + 1) * (x' (k + 1) - x' k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ add_mul _ _ _
  linarith [hLHS, hτ_sum, hG_sum, hstep, hτ_final, hcomb]

/-- Entropy-type integral lower bound for any sequence of origin-centered ellipsoids under
the `q`-th subspace mass inequality (`0 < q < n`). -/
theorem lemEnt_ellipsoid_entropy_lower_bound [NeZero n] {q : ℝ}
    (hq0 : 0 < q) (hqn : q < (n : ℝ))
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hmass : SatisfiesSubspaceMass q μ)
    (P_k : ℕ → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b_k : ℕ → Fin n → ℝ) (hb_pos : ∀ k i, 0 < b_k k i) (hb_mono : ∀ k, Monotone (b_k k)) :
    ∃ (φ : ℕ → ℕ) (ε₀ δ₀ : ℝ) (k₀ : ℕ),
      StrictMono φ ∧ 0 < ε₀ ∧ δ₀ ∈ Ioo 0 (1 / Real.sqrt (n : ℝ)) ∧
      ∀ k ≥ k₀,
        Real.log
          ((δ₀ / 2) *
            (b_k (φ k) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) ^ ε₀ *
            (b_k (φ k) 0) ^ (-ε₀) *
            (b_k (φ k) ⟨Nat.ceil q - 1, Nat.lt_of_lt_of_le
              (Nat.sub_lt (Nat.ceil_pos.mpr hq0) Nat.one_pos)
              (Nat.ceil_le.mpr hqn.le)⟩) ^ ((q - (Nat.ceil q : ℝ)) / q) *
            ∏ i : Fin n, if i.1 < Nat.ceil q then (b_k (φ k) i) ^ (1 / q) else 1) ≤
          (μ.real univ)⁻¹ *
            ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              Real.log ((ellipsoidBody (P_k (φ k)) (b_k (φ k)) (hb_pos (φ k))).innerSupportFun u.1)
                ∂μ := by
  classical
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_real_pos
  have hmass' := (satisfiesSubspaceMass_def q μ).mp hmass
  have hμ_pos : 0 < μ.real univ := hmass'.1
  -- Step 1: Compactness of O(n) yields a convergent subsequence P_k ∘ φ → P.
  obtain ⟨P, -, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := P_k) (fun _ ↦ mem_univ _)
  -- Step 2: Monotone exhaustion of tail partition unions as δ_m ↓ 0.
  let δseq : ℕ → ℝ := fun m ↦ (1 / (2 * Real.sqrt (n : ℝ))) / ((m : ℝ) + 1)
  have hδseq_pos : ∀ m : ℕ, 0 < δseq m := fun m ↦ by positivity
  have hδseq_lt : ∀ m : ℕ, δseq m < 1 / Real.sqrt (n : ℝ) := fun m ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : δseq m ≤ 1 / (2 * Real.sqrt (n : ℝ)) :=
      div_le_self (by positivity) hm1
    have h2 : 1 / (2 * Real.sqrt (n : ℝ)) < 1 / Real.sqrt (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hsqn_pos]
      linarith
    exact h1.trans_lt h2
  have hδseq_anti : Antitone δseq := by
    intro m₁ m₂ hm
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact add_le_add (Nat.cast_le.mpr hm) le_rfl
  have hδseq_tendsto : Tendsto δseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δseq, div_eq_mul_inv] using h1.const_mul (1 / (2 * Real.sqrt (n : ℝ)))
  let U : Fin n → ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun k m ↦ {u | ∃ j : Fin n, k ≤ j ∧ δseq m < |(P u.1) j|}
  have hU_mono : ∀ k : Fin n, Monotone (U k) := by
    intro k m₁ m₂ hm u ⟨j, hkj, hlt⟩
    exact ⟨j, hkj, (hδseq_anti hm).trans_lt hlt⟩
  have hU_iUnion : ∀ k : Fin n,
      (⋃ m : ℕ, U k m) =
        {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ coordSubspace P k.1} := by
    intro k
    ext u
    simp only [mem_iUnion, mem_ofPred_eq, mem_coordSubspace_iff, not_forall, U]
    constructor
    · rintro ⟨m, j, hkj, hlt⟩
      refine ⟨j, hkj, ?_⟩
      intro h0
      rw [h0, abs_zero] at hlt
      linarith [hδseq_pos m]
    · rintro ⟨j, hkj, hne⟩
      have hpos : 0 < |(P u.1) j| := abs_pos.mpr hne
      obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hδseq_tendsto |(P u.1) j| hpos)
      refine ⟨m, j, hkj, ?_⟩
      have hdist := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδseq_pos m)] at hdist
      exact hdist
  have hU_tendsto : ∀ k : Fin n,
      Tendsto (fun m : ℕ ↦ μ.real (U k m) / μ.real univ) atTop
        (𝓝 (1 - μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          u.1 ∈ coordSubspace P k.1} / μ.real univ)) := by
    intro k
    have ht_enn : Tendsto (fun m ↦ μ (U k m)) atTop
        (𝓝 (μ {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ coordSubspace P k.1})) := by
      rw [← hU_iUnion k]
      exact MeasureTheory.tendsto_measure_iUnion_atTop (hU_mono k)
    have ht_real : Tendsto (fun m ↦ μ.real (U k m)) atTop
        (𝓝 (μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ coordSubspace P k.1})) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht_enn
    have hW_meas : MeasurableSet
        {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ coordSubspace P k.1} :=
      ((Submodule.isClosed_of_finiteDimensional (coordSubspace P k.1)).preimage
        continuous_subtype_val).measurableSet
    have hcompl_real : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        u.1 ∉ coordSubspace P k.1} =
        μ.real univ - μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          u.1 ∈ coordSubspace P k.1} := by
      have hadd := measureReal_add_measureReal_compl (μ := μ) hW_meas
      have hce : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ coordSubspace P k.1}ᶜ =
          {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ coordSubspace P k.1} := rfl
      rw [hce] at hadd
      linarith
    have hlim_eq : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        u.1 ∉ coordSubspace P k.1} / μ.real univ =
        1 - μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          u.1 ∈ coordSubspace P k.1} / μ.real univ := by
      rw [hcompl_real, sub_div, div_self hμ_pos.ne']
    rw [← hlim_eq]
    exact ht_real.div_const (μ.real univ)
  -- Step 3: Extract uniform ε₀ > 0 and δ₀ ∈ (0, 1/√n) from the subspace mass inequality.
  have hlimit_gt : ∀ k : Fin n, 0 < k.1 →
      max ((q - (k.1 : ℝ)) / q) 0 <
        1 - μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          u.1 ∈ coordSubspace P k.1} / μ.real univ := by
    intro k hk
    have hrank : Module.finrank ℝ (coordSubspace P k.1) = k.1 :=
      finrank_coordSubspace P k.2.le
    have hne_bot : coordSubspace P k.1 ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrank
      omega
    have hne_top : coordSubspace P k.1 ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hrank
      exact absurd hrank k.2.ne'
    have hlt := hmass'.2 (coordSubspace P k.1) hne_bot hne_top
    rw [hrank] at hlt
    have hmax_eq : 1 - min ((k.1 : ℝ) / q) 1 = max ((q - (k.1 : ℝ)) / q) 0 := by
      by_cases hle : (k.1 : ℝ) / q ≤ 1
      · have hnn : 0 ≤ (q - (k.1 : ℝ)) / q := by
          rw [div_le_one hq0] at hle
          exact div_nonneg (by linarith) hq0.le
        rw [min_eq_left hle, max_eq_left hnn]
        field_simp [hq0.ne']
      · push Not at hle
        have hnp : (q - (k.1 : ℝ)) / q ≤ 0 := by
          rw [one_lt_div hq0] at hle
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
        rw [min_eq_right hle.le, max_eq_right hnp, sub_self]
    linarith
  let S_pos : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ 0 < k.1)
  have hex_eps_m : ∃ (ε₀ : ℝ) (m₀ : ℕ), 0 < ε₀ ∧
      ∀ k : Fin n, 0 < k.1 →
        ε₀ + max ((q - (k.1 : ℝ)) / q) 0 < μ.real (U k m₀) / μ.real univ := by
    by_cases hS : S_pos.Nonempty
    · let gap : Fin n → ℝ := fun k ↦
        (1 - μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          u.1 ∈ coordSubspace P k.1} / μ.real univ) - max ((q - (k.1 : ℝ)) / q) 0
      let ε₀ : ℝ := (S_pos.inf' hS gap) / 2
      have hε₀_pos : 0 < ε₀ := by
        have hinf_pos : 0 < S_pos.inf' hS gap := by
          rw [Finset.lt_inf'_iff]
          intro k hk
          exact sub_pos.mpr (hlimit_gt k (Finset.mem_filter.mp hk).2)
        exact half_pos hinf_pos
      have hev : ∀ k ∈ S_pos, ∀ᶠ m in atTop,
          ε₀ + max ((q - (k.1 : ℝ)) / q) 0 < μ.real (U k m) / μ.real univ := by
        intro k hk
        have hlt_lim : ε₀ + max ((q - (k.1 : ℝ)) / q) 0 <
            1 - μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              u.1 ∈ coordSubspace P k.1} / μ.real univ := by
          have hle_gap : S_pos.inf' hS gap ≤ gap k := Finset.inf'_le gap hk
          have hgap_pos : 0 < gap k := sub_pos.mpr (hlimit_gt k (Finset.mem_filter.mp hk).2)
          dsimp only [ε₀, gap] at hle_gap hgap_pos ⊢
          linarith
        exact (hU_tendsto k).eventually (Ioi_mem_nhds hlt_lim)
      obtain ⟨m₀, hm₀⟩ := (Filter.eventually_all_finset S_pos |>.mpr hev).exists
      refine ⟨ε₀, m₀, hε₀_pos, fun k hk ↦ hm₀ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
    · refine ⟨1, 0, one_pos, fun k hk ↦ ?_⟩
      exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hS
  obtain ⟨ε₀, m₀, hε₀_pos, hm₀_gt⟩ := hex_eps_m
  let δ₀ : ℝ := δseq m₀
  have hδ₀_pos : 0 < δ₀ := hδseq_pos m₀
  have hδ₀_lt : δ₀ < 1 / Real.sqrt (n : ℝ) := hδseq_lt m₀
  -- Step 4: Extract k₀ so ‖P_{φ k} - P‖ < δ₀ / 2 for all k ≥ k₀.
  have hcont_coe : Continuous
      (fun g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) ↦
        (g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
    continuous_induced_dom
  have ht_clm : Tendsto
      (fun k ↦ ((P_k (φ k) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
    (hcont_coe.tendsto P).comp hφ_tendsto
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp ht_clm (δ₀ / 2) (half_pos hδ₀_pos)
  refine ⟨φ, ε₀, δ₀, k₀, hφ_mono, hε₀_pos, ⟨hδ₀_pos, hδ₀_lt⟩, ?_⟩
  -- Step 5: Compute partition weights m_i and prove the integral lower bound for k ≥ k₀.
  let m : Fin n → ℝ := fun i ↦ μ.real (sphPartition P δ₀ i) / μ.real univ
  have hm_sum : ∑ i : Fin n, m i = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (sphPartition P δ₀) :=
      fun i _ j _ hij ↦ pairwise_disjoint_sphPartition P δ₀ hij
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), sphPartition P δ₀ i) = univ := by
      simpa using iUnion_sphPartition_eq_univ P hδ₀_pos hδ₀_lt
    have hmeas : ∑ i : Fin n, μ.real (sphPartition P δ₀ i) = μ.real univ := by
      rw [← measureReal_biUnion_finset hdisj (fun i _ ↦ measurableSet_sphPartition P δ₀ i),
        hunion]
    simp only [m, ← Finset.sum_div, hmeas, div_self hμ_pos.ne']
  have hm_tail : ∀ k : Fin n, 0 < k.1 →
      ε₀ + max ((q - (k.1 : ℝ)) / q) 0 ≤ ∑ j : Fin n, if k ≤ j then m j else 0 := by
    intro k hk
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j : Fin n ↦ k ≤ j)))
        (sphPartition P δ₀) :=
      fun i _ j _ hij ↦ pairwise_disjoint_sphPartition P δ₀ hij
    have hsum_eq : ∑ j : Fin n, (if k ≤ j then m j else 0) = μ.real (U k m₀) / μ.real univ := by
      have h1 : ∑ j : Fin n, (if k ≤ j then m j else 0) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j),
            μ.real (sphPartition P δ₀ j)) / μ.real univ := by
        rw [Finset.sum_filter, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [m]
      rw [h1, ← measureReal_biUnion_finset hdisj (fun i _ ↦ measurableSet_sphPartition P δ₀ i),
        biUnion_ge_sphPartition]
    rw [hsum_eq]
    exact (hm₀_gt k hk).le
  intro k hk
  let E := ellipsoidBody (P_k (φ k)) (b_k (φ k)) (hb_pos (φ k))
  have hnorm_lt :
      ‖((P_k (φ k) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
        (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ < δ₀ / 2 := by
    simpa [dist_eq_norm] using hk₀ k hk
  have hsupp_pos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < E.innerSupportFun u.1 :=
    fun u ↦ (hb_pos (φ k) 0).trans_le
      (innerSupportFun_ellipsoidBody_ge_min_axes _ _ (hb_pos (φ k)) (hb_mono (φ k)) u)
  have hcont_log : Continuous
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log (E.innerSupportFun u.1)) :=
    (Convex.continuous_innerSupportFun_sphere E).log (fun u ↦ (hsupp_pos u).ne')
  have hint_log : Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log (E.innerSupportFun u.1)) μ := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact integrableOn_univ.mp (hcont_log.continuousOn.integrableOn_compact isCompact_univ)
  have hpart_lower : ∀ i : Fin n, ∀ u ∈ sphPartition P δ₀ i,
      Real.log ((δ₀ / 2) * b_k (φ k) i) ≤ Real.log (E.innerSupportFun u.1) := by
    intro i u hu
    have hdiff : |(P_k (φ k) u.1) i - (P u.1) i| < δ₀ / 2 := by
      have h1 : |(P_k (φ k) u.1) i - (P u.1) i| ≤ ‖P_k (φ k) u.1 - P u.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P_k (φ k) u.1 - P u.1) i
      have h2 : ‖P_k (φ k) u.1 - P u.1‖ ≤
          ‖((P_k (φ k) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
            (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖u.1‖ := by
        have hsub :
            (((P_k (φ k) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
              (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) u.1) =
              P_k (φ k) u.1 - P u.1 := rfl
        rw [← hsub]
        exact ContinuousLinearMap.le_opNorm _ u.1
      rw [norm_eq_of_mem_sphere u, mul_one] at h2
      exact (h1.trans h2).trans_lt hnorm_lt
    have hcoord_gt : δ₀ / 2 < |(P_k (φ k) u.1) i| := by
      have htri : |(P u.1) i| - |(P_k (φ k) u.1) i| ≤ |(P u.1) i - (P_k (φ k) u.1) i| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at htri
      linarith [hu.2]
    have hsupp_ge : (δ₀ / 2) * b_k (φ k) i ≤ E.innerSupportFun u.1 := by
      have hge := innerSupportFun_ellipsoidBody_ge_coord (P_k (φ k)) (b_k (φ k)) (hb_pos (φ k)) i
        u.1
      have hmul : (δ₀ / 2) * b_k (φ k) i ≤ b_k (φ k) i * |(P_k (φ k) u.1) i| := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hcoord_gt.le (hb_pos (φ k) i).le
      exact hmul.trans hge
    exact Real.log_le_log (mul_pos (half_pos hδ₀_pos) (hb_pos (φ k) i)) hsupp_ge
  have hint_split :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Real.log (E.innerSupportFun u.1) ∂μ =
        ∑ i : Fin n, ∫ u in sphPartition P δ₀ i, Real.log (E.innerSupportFun u.1) ∂μ := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (sphPartition P δ₀) :=
      fun i _ j _ hij ↦ pairwise_disjoint_sphPartition P δ₀ hij
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), sphPartition P δ₀ i) = univ := by
      simpa using iUnion_sphPartition_eq_univ P hδ₀_pos hδ₀_lt
    rw [← setIntegral_univ, ← hunion,
      integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_sphPartition P δ₀ i) hdisj
        (fun i _ ↦ hint_log.integrableOn)]
  have hint_ge_sum :
      Real.log (δ₀ / 2) + ∑ i : Fin n, m i * Real.log (b_k (φ k) i) ≤
        (μ.real univ)⁻¹ *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Real.log (E.innerSupportFun u.1) ∂μ := by
    have hsum_le :
        ∑ i : Fin n, μ.real (sphPartition P δ₀ i) * Real.log ((δ₀ / 2) * b_k (φ k) i) ≤
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Real.log (E.innerSupportFun u.1) ∂μ := by
      rw [hint_split]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hconst :
          μ.real (sphPartition P δ₀ i) * Real.log ((δ₀ / 2) * b_k (φ k) i) =
            ∫ _ in sphPartition P δ₀ i, Real.log ((δ₀ / 2) * b_k (φ k) i) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint_log.integrableOn
        (measurableSet_sphPartition P δ₀ i) (hpart_lower i)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hμ_pos.le)
    have hrew : (μ.real univ)⁻¹ *
        ∑ i : Fin n, μ.real (sphPartition P δ₀ i) * Real.log ((δ₀ / 2) * b_k (φ k) i) =
        Real.log (δ₀ / 2) + ∑ i : Fin n, m i * Real.log (b_k (φ k) i) := by
      rw [Finset.mul_sum]
      have h1 : ∑ i : Fin n, (μ.real univ)⁻¹ *
          (μ.real (sphPartition P δ₀ i) * Real.log ((δ₀ / 2) * b_k (φ k) i)) =
          (∑ i : Fin n, m i) * Real.log (δ₀ / 2) + ∑ i : Fin n, m i * Real.log (b_k (φ k) i) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.log_mul (half_pos hδ₀_pos).ne' (hb_pos (φ k) i).ne']
        dsimp only [m]
        ring
      rw [h1, hm_sum, one_mul]
    rwa [hrew] at hmul
  have hx_mono : Monotone (fun i : Fin n ↦ Real.log (b_k (φ k) i)) := fun i j hij ↦
    Real.log_le_log (hb_pos (φ k) i) (hb_mono (φ k) hij)
  have habel := abel_weighted_log_lower_bound hq0 hqn hm_sum hx_mono hm_tail
  have hlog_eq :
      Real.log
          ((δ₀ / 2) *
            (b_k (φ k) ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) ^ ε₀ *
            (b_k (φ k) 0) ^ (-ε₀) *
            (b_k (φ k) ⟨Nat.ceil q - 1, Nat.lt_of_lt_of_le
              (Nat.sub_lt (Nat.ceil_pos.mpr hq0) Nat.one_pos)
              (Nat.ceil_le.mpr hqn.le)⟩) ^ ((q - (Nat.ceil q : ℝ)) / q) *
            ∏ i : Fin n, if i.1 < Nat.ceil q then (b_k (φ k) i) ^ (1 / q) else 1) =
        Real.log (δ₀ / 2) +
          (ε₀ * Real.log (b_k (φ k) ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) +
            (-ε₀) * Real.log (b_k (φ k) 0) +
            ((q - (Nat.ceil q : ℝ)) / q) *
              Real.log (b_k (φ k) ⟨Nat.ceil q - 1, Nat.lt_of_lt_of_le
                (Nat.sub_lt (Nat.ceil_pos.mpr hq0) Nat.one_pos)
                (Nat.ceil_le.mpr hqn.le)⟩) +
            ∑ i : Fin n, if i.1 < Nat.ceil q then (1 / q) * Real.log (b_k (φ k) i) else 0) := by
    have hprod_pos : ∀ i : Fin n,
        (if i.1 < Nat.ceil q then (b_k (φ k) i) ^ (1 / q) else 1) ≠ 0 := by
      intro i
      split_ifs
      · exact (rpow_pos_of_pos (hb_pos (φ k) i) _).ne'
      · exact one_ne_zero
    have hprod_ne : (∏ i : Fin n,
        if i.1 < Nat.ceil q then (b_k (φ k) i) ^ (1 / q) else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hprod_pos i
    have h1_pos : (δ₀ / 2) ≠ 0 := (half_pos hδ₀_pos).ne'
    have h2_pos : (b_k (φ k) ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) ^ ε₀ ≠ 0 :=
      (rpow_pos_of_pos (hb_pos (φ k) _) _).ne'
    have h3_pos : (b_k (φ k) 0) ^ (-ε₀) ≠ 0 := (rpow_pos_of_pos (hb_pos (φ k) 0) _).ne'
    have h4_pos : (b_k (φ k) ⟨Nat.ceil q - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.ceil_pos.mpr hq0) Nat.one_pos)
        (Nat.ceil_le.mpr hqn.le)⟩) ^ ((q - (Nat.ceil q : ℝ)) / q) ≠ 0 :=
      (rpow_pos_of_pos (hb_pos (φ k) _) _).ne'
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1_pos h2_pos) h3_pos) h4_pos) hprod_ne,
      Real.log_mul (mul_ne_zero (mul_ne_zero h1_pos h2_pos) h3_pos) h4_pos,
      Real.log_mul (mul_ne_zero h1_pos h2_pos) h3_pos,
      Real.log_mul h1_pos h2_pos,
      Real.log_rpow (hb_pos (φ k) _), Real.log_rpow (hb_pos (φ k) 0),
      Real.log_rpow (hb_pos (φ k) _),
      Real.log_prod (fun i _ ↦ hprod_pos i)]
    have hsum_log :
        ∑ i : Fin n, Real.log (if i.1 < Nat.ceil q then (b_k (φ k) i) ^ (1 / q) else 1) =
          ∑ i : Fin n, if i.1 < Nat.ceil q then (1 / q) * Real.log (b_k (φ k) i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [Real.log_rpow (hb_pos (φ k) i)]
      · exact Real.log_one
    rw [hsum_log]
    ring
  linarith

end EntropyLowerBound

end Papers.arxiv_2404_01962
