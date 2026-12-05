module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polygonal Billiards on the Regular Pentagon, Davis–Lelièvre Conjecture, and D₅ Folding

Planar Euclidean rotations and orthogonal reflections, vertex-avoiding closed polygonal billiard
trajectories on `Polygon (EuclideanSpace ℝ (Fin 2)) n`, five-fold rotational symmetry, similarity
invariance of symmetric and asymmetric combinatorial period sets, the Davis–Lelièvre Conjecture,
and the exact invertible linear map `shearedToEuclidean` from the sheared right pentagon `P_R` to
the unit-side regular pentagon `pentP` together with the dihedral `D₅` reflection-composition and
four excursion folding laws.

## Main declarations

* `E2`, `rot2D`, `reflectAcrossVec`, `reflectAcrossVecLin`, `rot2D_reflectAcrossVec`:
  planar rotations, orthogonal reflections across wall vectors, and equivariance.
* `ClosedBilliardTrajectory`, `ClosedBilliardTrajectory.geometricPeriod`,
  `ClosedBilliardTrajectory.IsSymmetric`, `ClosedBilliardTrajectory.IsAsymmetric`,
  `ClosedBilliardTrajectory.IsSymmetric.five_dvd_period`,
  `ClosedBilliardTrajectory.isSymmetric_iff_exists_nonzero_rot`:
  vertex-avoiding closed polygonal billiard trajectories and five-fold rotational symmetry.
* `AsymmetricPeriodSet`, `SymmetricPeriodSet`, `DavisLelievreConjecture`,
  `StrongDavisLelievreConjecture`, `asymmetricPeriodSet_congr`, `symmetricPeriodSet_congr`:
  combinatorial period sets, similarity invariance, and the Davis–Lelièvre Conjecture.
* `cos_pi_div_five_eq_goldenRatio`, `sin_pi_div_five_pos`, `uVec`, `vVec`, `shearedToEuclidean`,
  `shearedVert`, `shearedEdgePoint`, `pentCenter`, `pentRadius`, `pentTheta0`, `pentP`,
  `polygon_shearedVert_eq_pentP`, `shearedToEuclidean_shearedEdgePoint`, `pentP_edgeVec`,
  `pentP_openEdge_inj`:
  pentagon golden-ratio trigonometry and the linear map from the sheared right pentagon `P_R` to
  `Polygon.regular 5`.
* `shiftEdge`, `rotZ5`, `centRot`, `wallReflectLin`, `wallReflect`,
  `wallReflectLin_comp_wallReflectLin`, `wallReflectLin_comp_eq_rotZ5`, `wallReflect_edgePath`,
  `wallReflect_four_pointReflect`, `wallReflect_folding_EF`, `wallReflect_folding_DG`,
  `wallReflect_folding_EG`, `wallReflect_folding_AF`, `folding_segment_sub`,
  `folding_next_reflection`:
  `D₅` wall reflection calculus and the four affine excursion folding identities.

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`):
* Section 1 (`Submit.tex:58, 74–79`): polygonal billiard trajectories, combinatorial and geometric
  period lengths, five-fold symmetric vs. asymmetric trajectories, and Conjecture `conj:DL`
  (`DavisLelievreConjecture`, `StrongDavisLelievreConjecture`).
* Section `sec:billiards`, Figure `fig2` (`labelled-gl-to-dp_smaller.pdf`), and the unfolding
  geometry behind Theorem `0606` (`Submit.tex:172–202`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

open scoped Real InnerProductSpace

/-- The Euclidean plane `ℝ²` with its standard `ℓ²` inner product structure. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma e2_norm_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma e2_inner (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma regular_apply_zero (n : ℕ) (c : E2) (r θ₀ : ℝ) (k : Fin n) :
    Polygon.regular n c r θ₀ k 0 = c 0 + r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
  simp [Polygon.regular_apply]

private lemma regular_apply_one (n : ℕ) (c : E2) (r θ₀ : ℝ) (k : Fin n) :
    Polygon.regular n c r θ₀ k 1 = c 1 + r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
  simp [Polygon.regular_apply]

/-! ### Section 1: Planar Euclidean Rotations and Orthogonal Reflections -/

/-- Counterclockwise rotation of `E2` by angle `θ` as a linear isometry equivalence. -/
noncomputable def rot2D (θ : ℝ) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
    Real.sin θ * v 0 + Real.cos θ * v 1]
  invFun v := WithLp.toLp 2 ![Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1,
    Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1]
  map_add' u v := by
    apply e2_ext <;> simp only [PiLp.add_apply, vec2_zero, vec2_one] <;> ring
  map_smul' c v := by
    apply e2_ext <;>
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, vec2_zero, vec2_one] <;> ring
  left_inv v := by
    apply e2_ext <;> simp only [vec2_zero, vec2_one, Real.cos_neg, Real.sin_neg]
    · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  right_inv v := by
    apply e2_ext <;> simp only [vec2_zero, vec2_one, Real.cos_neg, Real.sin_neg]
    · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
      Real.sin θ * v 0 + Real.cos θ * v 1] : E2)‖ = ‖v‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [e2_norm_sq, e2_norm_sq]
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- First coordinate of `rot2D θ v`. -/
@[simp] theorem rot2D_apply_zero (θ : ℝ) (v : E2) :
    rot2D θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl

/-- Second coordinate of `rot2D θ v`. -/
@[simp] theorem rot2D_apply_one (θ : ℝ) (v : E2) :
    rot2D θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl

/-- Rotation by `0` is the identity equivalence. -/
@[simp] theorem rot2D_zero : rot2D 0 = LinearIsometryEquiv.refl ℝ E2 := by
  ext v i; fin_cases i <;> simp

/-- Rotation by `0` fixes every vector. -/
theorem rot2D_zero_apply (v : E2) : rot2D 0 v = v := by
  simp

/-- Composition law for planar rotations: `rot2D (θ₁ + θ₂) v = rot2D θ₁ (rot2D θ₂ v)`. -/
theorem rot2D_add (θ₁ θ₂ : ℝ) (v : E2) : rot2D (θ₁ + θ₂) v = rot2D θ₁ (rot2D θ₂ v) := by
  apply e2_ext <;> simp only [rot2D_apply_zero, rot2D_apply_one, Real.cos_add, Real.sin_add] <;>
    ring

/-- The inverse of `rot2D θ` is `rot2D (-θ)`. -/
theorem rot2D_symm (θ : ℝ) : (rot2D θ).symm = rot2D (-θ) := by
  ext v i; fin_cases i <;> rfl

/-- Rotation by `2π` is the identity on every vector. -/
@[simp] theorem rot2D_two_pi (v : E2) : rot2D (2 * Real.pi) v = v := by
  apply e2_ext <;> simp [Real.cos_two_pi, Real.sin_two_pi]

/-- Adding an integer multiple of `2π` leaves `rot2D` unchanged. -/
theorem rot2D_add_two_pi_mul_int (θ : ℝ) (m : ℤ) (v : E2) :
    rot2D (θ + 2 * Real.pi * m) v = rot2D θ v := by
  have h : θ + 2 * Real.pi * m = θ + m * (2 * Real.pi) := by ring
  apply e2_ext <;> simp only [rot2D_apply_zero, rot2D_apply_one, h,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Five fifth-turns compose to the identity linear isometry. -/
theorem rot2D_five_mul :
    rot2D (5 * (2 * Real.pi / 5)) = LinearIsometryEquiv.refl ℝ E2 := by
  ext v i
  rw [show 5 * (2 * Real.pi / 5) = 2 * Real.pi by ring, rot2D_two_pi]
  rfl

/-- A non-trivial rotation (`cos θ ≠ 1`) fixes only the zero vector. -/
theorem rot2D_fixed_eq_zero {θ : ℝ} {v : E2} (hcos : Real.cos θ ≠ 1) (h : rot2D θ v = v) :
    v = 0 := by
  have h0 : (Real.cos θ - 1) * v 0 - Real.sin θ * v 1 = 0 := by
    linarith [congrArg (fun x : E2 ↦ x 0) h, rot2D_apply_zero θ v]
  have h1 : Real.sin θ * v 0 + (Real.cos θ - 1) * v 1 = 0 := by
    linarith [congrArg (fun x : E2 ↦ x 1) h, rot2D_apply_one θ v]
  have hsq : (1 - Real.cos θ) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination -v 0 * h0 - v 1 * h1
  have hnorm : v 0 ^ 2 + v 1 ^ 2 = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hcos.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [e2_norm_sq, hnorm]))

/-- Rotating the radial vector of vertex `k` of `Polygon.regular n c r θ₀` by `θ` shifts the
initial angle to `θ₀ + θ`. -/
theorem rot2D_regular_sub_center (n : ℕ) (c : E2) (r θ₀ θ : ℝ) (k : Fin n) :
    rot2D θ (Polygon.regular n c r θ₀ k - c) = Polygon.regular n c r (θ₀ + θ) k - c := by
  have hang : θ₀ + θ + 2 * Real.pi * (k : ℕ) / n = θ + (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by ring
  apply e2_ext
  · simp only [rot2D_apply_zero, PiLp.sub_apply, regular_apply_zero, regular_apply_one,
      add_sub_cancel_left, hang, Real.cos_add]
    ring
  · simp only [rot2D_apply_one, PiLp.sub_apply, regular_apply_zero, regular_apply_one,
      add_sub_cancel_left, hang, Real.sin_add]
    ring

/-- Rotating `Polygon.regular n c r θ₀` around `c` by `2π / n` advances each vertex by
`finRotate n`. -/
theorem rot2D_regular_step (n : ℕ) (c : E2) (r θ₀ : ℝ) (k : Fin n) :
    c + rot2D (2 * Real.pi / n) (Polygon.regular n c r θ₀ k - c) =
      Polygon.regular n c r θ₀ (finRotate n k) := by
  rw [rot2D_regular_sub_center, add_sub_cancel]
  apply e2_ext
  · rw [regular_apply_zero, regular_apply_zero, Fin.coe_finRotate_eq_ite]
    split_ifs with hk
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkn : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk.symm
      rw [show θ₀ + 2 * Real.pi / (n : ℝ) + 2 * Real.pi * (k : ℝ) / n = θ₀ + 2 * Real.pi by
        rw [hkn]; field_simp [hn0]; ring, Nat.cast_zero, mul_zero, zero_div, add_zero,
        Real.cos_add_two_pi]
    · rw [show θ₀ + 2 * Real.pi / (n : ℝ) + 2 * Real.pi * (k : ℝ) / n =
        θ₀ + 2 * Real.pi * (((k : ℕ) + 1 : ℕ) : ℝ) / n by push_cast; ring]
  · rw [regular_apply_one, regular_apply_one, Fin.coe_finRotate_eq_ite]
    split_ifs with hk
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkn : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk.symm
      rw [show θ₀ + 2 * Real.pi / (n : ℝ) + 2 * Real.pi * (k : ℝ) / n = θ₀ + 2 * Real.pi by
        rw [hkn]; field_simp [hn0]; ring, Nat.cast_zero, mul_zero, zero_div, add_zero,
        Real.sin_add_two_pi]
    · rw [show θ₀ + 2 * Real.pi / (n : ℝ) + 2 * Real.pi * (k : ℝ) / n =
        θ₀ + 2 * Real.pi * (((k : ℕ) + 1 : ℕ) : ℝ) / n by push_cast; ring]

/-- Rotating `Polygon.regular 5 0 r θ₀` by `2π / 5` cyclically permutes its vertices. -/
theorem rot2D_regular_five (r θ₀ : ℝ) (i : Fin 5) :
    rot2D (2 * Real.pi / 5) (Polygon.regular 5 0 r θ₀ i) =
      Polygon.regular 5 0 r θ₀ (finRotate 5 i) := by
  simpa using rot2D_regular_step 5 0 r θ₀ i

/-- Orthogonal reflection of a vector `v : E2` across the line spanned by `τ : E2`. -/
noncomputable def reflectAcrossVec (τ v : E2) : E2 :=
  (2 * (⟪v, τ⟫_ℝ / ‖τ‖ ^ 2)) • τ - v

/-- Reflection across `τ` fixes `τ` itself whenever `τ ≠ 0`. -/
theorem reflectAcrossVec_self {τ : E2} (hτ : τ ≠ 0) : reflectAcrossVec τ τ = τ := by
  have hnorm : ‖τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hτ)
  rw [reflectAcrossVec, real_inner_self_eq_norm_sq, div_self hnorm, mul_one, two_smul,
    add_sub_cancel_right]

/-- `reflectAcrossVec τ` is an involution on `E2`. -/
theorem reflectAcrossVec_involutive (τ v : E2) :
    reflectAcrossVec τ (reflectAcrossVec τ v) = v := by
  by_cases hτ : τ = 0
  · simp [reflectAcrossVec, hτ]
  · have hnorm : ‖τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hτ)
    unfold reflectAcrossVec
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show 2 * ((2 * (⟪v, τ⟫_ℝ / ‖τ‖ ^ 2) * ‖τ‖ ^ 2 - ⟪v, τ⟫_ℝ) / ‖τ‖ ^ 2) =
        2 * (⟪v, τ⟫_ℝ / ‖τ‖ ^ 2) by field_simp [hnorm]; ring]
    abel

/-- `reflectAcrossVec τ` preserves Euclidean norm. -/
theorem norm_reflectAcrossVec (τ v : E2) : ‖reflectAcrossVec τ v‖ = ‖v‖ := by
  by_cases hτ : τ = 0
  · simp [reflectAcrossVec, hτ]
  · have hnorm : ‖τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hτ)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [reflectAcrossVec, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_comm τ v]
    field_simp [hnorm]; ring

/-- Scaling the mirror vector `τ` by any nonzero scalar does not change `reflectAcrossVec`. -/
theorem reflectAcrossVec_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (τ v : E2) :
    reflectAcrossVec (c • τ) v = reflectAcrossVec τ v := by
  by_cases hτ : τ = 0
  · simp [reflectAcrossVec, hτ]
  · have hnorm : ‖τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hτ)
    unfold reflectAcrossVec
    rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul]
    congr 2; field_simp [hc, hnorm]

/-- Scaling the mirror vector `τ` by a positive scalar does not change `reflectAcrossVec`. -/
theorem reflectAcrossVec_smul_pos {c : ℝ} (hc : 0 < c) (τ v : E2) :
    reflectAcrossVec (c • τ) v = reflectAcrossVec τ v :=
  reflectAcrossVec_smul_ne_zero hc.ne' τ v

/-- Additivity of `reflectAcrossVec τ` in its reflected vector argument. -/
theorem reflectAcrossVec_map_add (τ u v : E2) :
    reflectAcrossVec τ (u + v) = reflectAcrossVec τ u + reflectAcrossVec τ v := by
  unfold reflectAcrossVec
  rw [inner_add_left, add_div, mul_add, add_smul]
  abel

/-- Homogeneity of `reflectAcrossVec τ` in its reflected vector argument. -/
theorem reflectAcrossVec_map_smul (τ : E2) (c : ℝ) (v : E2) :
    reflectAcrossVec τ (c • v) = c • reflectAcrossVec τ v := by
  unfold reflectAcrossVec
  rw [real_inner_smul_left, smul_sub, smul_smul]
  congr 2; ring

/-- `reflectAcrossVec τ` packaged as a linear isometry equivalence of `E2`. -/
noncomputable def reflectAcrossVecLin (τ : E2) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun := reflectAcrossVec τ
  invFun := reflectAcrossVec τ
  map_add' := reflectAcrossVec_map_add τ
  map_smul' := reflectAcrossVec_map_smul τ
  left_inv := reflectAcrossVec_involutive τ
  right_inv := reflectAcrossVec_involutive τ
  norm_map' := norm_reflectAcrossVec τ

/-- Evaluation of `reflectAcrossVecLin`. -/
@[simp] theorem reflectAcrossVecLin_apply (τ v : E2) :
    reflectAcrossVecLin τ v = reflectAcrossVec τ v := rfl

/-- Planar rotations are equivariant with respect to orthogonal reflections. -/
theorem rot2D_reflectAcrossVec (θ : ℝ) (τ v : E2) :
    rot2D θ (reflectAcrossVec τ v) = reflectAcrossVec (rot2D θ τ) (rot2D θ v) := by
  unfold reflectAcrossVec
  rw [map_sub, map_smul, (rot2D θ).inner_map_map, (rot2D θ).norm_map]

/-- Unit vector in `E2` at polar angle `θ`. -/
noncomputable def unitVec (θ : ℝ) : E2 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_unitVec_sq (θ : ℝ) : ‖unitVec θ‖ ^ 2 = 1 := by
  rw [e2_norm_sq, unitVec]
  exact Real.cos_sq_add_sin_sq θ

private lemma unitVec_add_int_mul_two_pi (θ : ℝ) (m : ℤ) :
    unitVec (θ + m * (2 * Real.pi)) = unitVec θ := by
  apply e2_ext <;> simp only [unitVec, vec2_zero, vec2_one,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma reflectAcrossVec_unitVec_coords (α : ℝ) (v : E2) :
    reflectAcrossVec (unitVec α) v =
      WithLp.toLp 2 ![Real.cos (2 * α) * v 0 + Real.sin (2 * α) * v 1,
        Real.sin (2 * α) * v 0 - Real.cos (2 * α) * v 1] := by
  rw [reflectAcrossVec, norm_unitVec_sq, div_one]
  apply e2_ext
  · simp only [e2_inner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitVec,
      vec2_zero, vec2_one, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq α]
  · simp only [e2_inner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitVec,
      vec2_zero, vec2_one, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 2 * v 1 * Real.sin_sq_add_cos_sq α

/-- Composing reflections across unit vectors at angles `β` then `α` yields rotation by
`2 * (α - β)`. -/
theorem reflectAcrossVec_unitVec_comp (α β : ℝ) (v : E2) :
    reflectAcrossVec (unitVec α) (reflectAcrossVec (unitVec β) v) = rot2D (2 * (α - β)) v := by
  rw [reflectAcrossVec_unitVec_coords, reflectAcrossVec_unitVec_coords,
    show 2 * (α - β) = 2 * α - 2 * β by ring]
  apply e2_ext <;> simp only [vec2_zero, vec2_one, rot2D_apply_zero, rot2D_apply_one,
    Real.cos_sub, Real.sin_sub] <;> ring

/-- Reflecting `unitVec β` across `unitVec α` produces `unitVec (2 * α - β)`. -/
theorem reflectAcrossVec_unitVec_self_angle (α β : ℝ) :
    reflectAcrossVec (unitVec α) (unitVec β) = unitVec (2 * α - β) := by
  rw [reflectAcrossVec_unitVec_coords]
  apply e2_ext <;> simp only [unitVec, vec2_zero, vec2_one, Real.cos_sub, Real.sin_sub]

/-! ### Section 2: Closed Billiard Trajectories, Symmetry, and the Davis–Lelièvre Conjecture -/

/-- A vertex-avoiding closed polygonal billiard trajectory on `P : Polygon E2 n` returning to its
initial position and outgoing unit velocity after `period` wall reflections. -/
structure ClosedBilliardTrajectory {n : ℕ} (P : Polygon E2 n) where
  /-- Combinatorial period length (number of wall hits before first return). -/
  period : ℕ
  /-- Positivity of the combinatorial period length. -/
  period_pos : 0 < period
  /-- Sequence of wall indices hit at steps `k : ZMod period`. -/
  wall : ZMod period → Fin n
  /-- Sequence of impact points on the walls. -/
  impact : ZMod period → E2
  /-- Strict vertex avoidance: each impact point lies strictly inside the open wall `wall k`. -/
  impact_mem_openEdge : ∀ k : ZMod period,
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ impact k = P.edgePath ℝ (wall k) s
  /-- Consecutive impacts occur on distinct walls (for a convex polygon, the open segment lies in
  the strict interior). -/
  wall_succ_ne : ∀ k : ZMod period, wall (k + 1) ≠ wall k
  /-- Consecutive impact points are distinct (strictly positive flight time). -/
  impact_succ_ne : ∀ k : ZMod period, impact (k + 1) ≠ impact k
  /-- Specular reflection law: outgoing unit direction equals reflection of incoming unit
  direction across the wall's tangent vector `P.edgeVec (wall (k + 1))`. -/
  reflection_law : ∀ k : ZMod period,
    let v_in := (‖impact (k + 1) - impact k‖)⁻¹ • (impact (k + 1) - impact k)
    let v_out := (‖impact (k + 2) - impact (k + 1)‖)⁻¹ • (impact (k + 2) - impact (k + 1))
    v_out = reflectAcrossVec (P.edgeVec (wall (k + 1))) v_in
  /-- First return (minimality of combinatorial period in the tangent bundle): no smaller
  positive shift repeats both impact point and outgoing unit direction. -/
  minimal_period : ∀ d : ℕ, 0 < d → d < period →
    ∃ k : ZMod period, impact (k + (d : ZMod period)) ≠ impact k ∨
      (‖impact (k + (d : ZMod period) + 1) - impact (k + (d : ZMod period))‖)⁻¹ •
        (impact (k + (d : ZMod period) + 1) - impact (k + (d : ZMod period))) ≠
      (‖impact (k + 1) - impact k‖)⁻¹ • (impact (k + 1) - impact k)

/-- Geometric period length (total Euclidean distance travelled until first return). -/
noncomputable def ClosedBilliardTrajectory.geometricPeriod {n : ℕ} {P : Polygon E2 n}
    (τ : ClosedBilliardTrajectory P) : ℝ :=
  have : NeZero τ.period := ⟨τ.period_pos.ne'⟩
  ∑ k : ZMod τ.period, ‖τ.impact (k + 1) - τ.impact k‖

/-- Every closed billiard trajectory has strictly positive geometric period length. -/
theorem ClosedBilliardTrajectory.geometricPeriod_pos {n : ℕ} {P : Polygon E2 n}
    (τ : ClosedBilliardTrajectory P) : 0 < τ.geometricPeriod := by
  have : NeZero τ.period := ⟨τ.period_pos.ne'⟩
  unfold geometricPeriod
  exact Finset.sum_pos (fun k _ ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (τ.impact_succ_ne k)))
    Finset.univ_nonempty

/-- Five-fold rotational symmetry of a closed billiard trajectory on `Polygon.regular 5 c r θ₀`. -/
def ClosedBilliardTrajectory.IsSymmetric {c : E2} {r θ₀ : ℝ}
    (τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)) : Prop :=
  ∃ s : ZMod τ.period, ∀ k : ZMod τ.period,
    c + rot2D (2 * Real.pi / 5) (τ.impact k - c) = τ.impact (k + s)

/-- Asymmetry of a closed billiard trajectory on `Polygon.regular 5 c r θ₀`. -/
def ClosedBilliardTrajectory.IsAsymmetric {c : E2} {r θ₀ : ℝ}
    (τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)) : Prop :=
  ¬ τ.IsSymmetric

/-- Characterization of `ClosedBilliardTrajectory.IsSymmetric`. -/
theorem ClosedBilliardTrajectory.isSymmetric_iff {c : E2} {r θ₀ : ℝ}
    (τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)) :
    τ.IsSymmetric ↔ ∃ s : ZMod τ.period, ∀ k : ZMod τ.period,
      c + rot2D (2 * Real.pi / 5) (τ.impact k - c) = τ.impact (k + s) :=
  Iff.rfl

/-- Characterization of `ClosedBilliardTrajectory.IsAsymmetric`. -/
theorem ClosedBilliardTrajectory.isAsymmetric_iff {c : E2} {r θ₀ : ℝ}
    (τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)) :
    τ.IsAsymmetric ↔ ¬ τ.IsSymmetric :=
  Iff.rfl

/-- Exact cosine of `π / 5` in terms of `Real.goldenRatio`. -/
theorem cos_pi_div_five_eq_goldenRatio :
    Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

/-- Strict positivity of `Real.sin (π / 5)`. -/
theorem sin_pi_div_five_pos : 0 < Real.sin (Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- Exact square of `Real.sin (π / 5)` in terms of `Real.goldenRatio`. -/
theorem sin_pi_div_five_sq :
    Real.sin (Real.pi / 5) ^ 2 = (3 - Real.goldenRatio) / 4 := by
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 5), cos_pi_div_five_eq_goldenRatio,
    Real.goldenRatio_sq]

/-- Exact cosine of `2π / 5` in terms of `Real.goldenRatio`. -/
theorem cos_two_pi_div_five_eq_goldenRatio :
    Real.cos (2 * Real.pi / 5) = (Real.goldenRatio - 1) / 2 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    cos_pi_div_five_eq_goldenRatio]
  nlinarith [Real.goldenRatio_sq]

/-- Exact double-angle relation `sin (2π / 5) = φ * sin (π / 5)`. -/
theorem sin_two_pi_div_five_eq :
    Real.sin (2 * Real.pi / 5) = Real.goldenRatio * Real.sin (Real.pi / 5) := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul,
    cos_pi_div_five_eq_goldenRatio]
  ring

private lemma cos_two_pi_div_five_ne_one : Real.cos (2 * Real.pi / 5) ≠ 1 := by
  rw [cos_two_pi_div_five_eq_goldenRatio]
  have hlt : Real.goldenRatio < 2 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  linarith

private lemma rot2D_iter_impact {c : E2} {r θ₀ : ℝ}
    {τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)} {θ : ℝ} {s : ZMod τ.period}
    (h : ∀ k : ZMod τ.period, c + rot2D θ (τ.impact k - c) = τ.impact (k + s)) :
    ∀ m : ℕ, ∀ k : ZMod τ.period,
      c + rot2D (m * θ) (τ.impact k - c) = τ.impact (k + (m : ZMod τ.period) * s) := by
  intro m
  induction m with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    have hstep := h (k + (m : ZMod τ.period) * s)
    rw [← ih k, add_sub_cancel_left, ← rot2D_add] at hstep
    rw [show ((m + 1 : ℕ) : ℝ) * θ = θ + (m : ℝ) * θ by push_cast; ring,
      show k + ((m + 1 : ℕ) : ZMod τ.period) * s = k + (m : ZMod τ.period) * s + s by
        push_cast; ring]
    exact hstep

/-- Every five-fold symmetric closed billiard trajectory on `Polygon.regular 5 c r θ₀` has
combinatorial period divisible by `5`. -/
theorem ClosedBilliardTrajectory.IsSymmetric.five_dvd_period {c : E2} {r θ₀ : ℝ}
    {τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)} (hsym : τ.IsSymmetric) :
    5 ∣ τ.period := by
  have : NeZero τ.period := ⟨τ.period_pos.ne'⟩
  rcases hsym with ⟨s, hs⟩
  have h5 : ∀ k : ZMod τ.period, τ.impact (k + 5 * s) = τ.impact k := fun k ↦ by
    have h := rot2D_iter_impact hs 5 k
    simp only [Nat.cast_ofNat] at h
    rw [rot2D_five_mul] at h
    simpa only [LinearIsometryEquiv.coe_refl, id_eq, add_sub_cancel] using h.symm
  have h5s : (5 : ZMod τ.period) * s = 0 := by
    by_contra hne
    set d : ℕ := ((5 : ZMod τ.period) * s).val
    obtain ⟨k, hk⟩ := τ.minimal_period d
      (Nat.pos_of_ne_zero (fun hd0 ↦ hne ((ZMod.val_eq_zero _).mp hd0))) (ZMod.val_lt _)
    rw [ZMod.natCast_zmod_val] at hk
    rcases hk with hpt | hdir
    · exact hpt (h5 k)
    · exact hdir (by rw [show k + 5 * s + 1 = (k + 1) + 5 * s by ring, h5 k, h5 (k + 1)])
  have hs_ne : s ≠ 0 := by
    intro hs0
    have h0 : c + rot2D (2 * Real.pi / 5) (τ.impact 0 - c) = τ.impact 0 := by
      simpa [hs0] using hs 0
    have h1 : c + rot2D (2 * Real.pi / 5) (τ.impact (0 + 1) - c) = τ.impact (0 + 1) := by
      simpa [hs0] using hs (0 + 1)
    have hdiff : rot2D (2 * Real.pi / 5) (τ.impact (0 + 1) - τ.impact 0) =
        τ.impact (0 + 1) - τ.impact 0 := by
      calc rot2D (2 * Real.pi / 5) (τ.impact (0 + 1) - τ.impact 0)
          = rot2D (2 * Real.pi / 5) ((τ.impact (0 + 1) - c) - (τ.impact 0 - c)) := by
              congr 1; abel
        _ = (c + rot2D (2 * Real.pi / 5) (τ.impact (0 + 1) - c)) -
              (c + rot2D (2 * Real.pi / 5) (τ.impact 0 - c)) := by rw [map_sub]; abel
        _ = τ.impact (0 + 1) - τ.impact 0 := by rw [h1, h0]
    exact τ.impact_succ_ne 0 (sub_eq_zero.mp (rot2D_fixed_eq_zero cos_two_pi_div_five_ne_one hdiff))
  have hdvd : τ.period ∣ 5 * s.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h5s
  by_contra hndvd
  have hcop : Nat.Coprime τ.period 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd).symm
  exact Nat.not_lt.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fun h0 ↦ hs_ne ((ZMod.val_eq_zero _).mp h0)))
    (hcop.dvd_of_dvd_mul_left hdvd)) (ZMod.val_lt s)

/-- Five-fold symmetry is equivalent to invariance under some non-identity fifth-turn
`rot2D (2π j / 5)` (`j ≠ 0` in `ZMod 5`) up to a step shift. -/
theorem ClosedBilliardTrajectory.isSymmetric_iff_exists_nonzero_rot {c : E2} {r θ₀ : ℝ}
    (τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀)) :
    τ.IsSymmetric ↔ ∃ (j : ZMod 5) (s : ZMod τ.period), j ≠ 0 ∧
      ∀ k : ZMod τ.period,
        c + rot2D (2 * Real.pi * (j.val : ℝ) / 5) (τ.impact k - c) = τ.impact (k + s) := by
  constructor
  · rintro ⟨s, hs⟩
    have hval1 : (1 : ZMod 5).val = 1 := by decide
    refine ⟨1, s, by decide, fun k ↦ ?_⟩
    rw [hval1, Nat.cast_one, mul_one]
    exact hs k
  · rintro ⟨j, s, hj, hs⟩
    have hm : ∃ m : ℕ, (m * j.val) % 5 = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
    rcases hm with ⟨m, hm⟩
    refine ⟨(m : ZMod τ.period) * s, fun k ↦ ?_⟩
    have hiter := rot2D_iter_impact hs m k
    set q : ℕ := (m * j.val) / 5
    have hcast : (m : ℝ) * (j.val : ℝ) = 1 + 5 * (q : ℝ) := by
      exact_mod_cast (show m * j.val = 1 + 5 * q by dsimp [q]; omega)
    have hang : (m : ℝ) * (2 * Real.pi * (j.val : ℝ) / 5) =
        2 * Real.pi / 5 + 2 * Real.pi * (q : ℤ) := by
      calc (m : ℝ) * (2 * Real.pi * (j.val : ℝ) / 5)
          = 2 * Real.pi * ((m : ℝ) * (j.val : ℝ)) / 5 := by ring
        _ = 2 * Real.pi * (1 + 5 * (q : ℝ)) / 5 := by rw [hcast]
        _ = 2 * Real.pi / 5 + 2 * Real.pi * (q : ℤ) := by push_cast; ring
    rwa [hang, rot2D_add_two_pi_mul_int] at hiter

/-- The set of combinatorial period lengths of asymmetric closed billiard trajectories on
`Polygon.regular 5 c r θ₀`. -/
def AsymmetricPeriodSet (c : E2) (r θ₀ : ℝ) : Set ℕ :=
  {L : ℕ | ∃ τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀),
    τ.IsAsymmetric ∧ τ.period = L}

/-- The set of combinatorial period lengths of five-fold symmetric closed billiard trajectories on
`Polygon.regular 5 c r θ₀`. -/
def SymmetricPeriodSet (c : E2) (r θ₀ : ℝ) : Set ℕ :=
  {L : ℕ | ∃ τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀),
    τ.IsSymmetric ∧ τ.period = L}

/-- Membership characterization for `AsymmetricPeriodSet`. -/
theorem mem_asymmetricPeriodSet_iff {c : E2} {r θ₀ : ℝ} {L : ℕ} :
    L ∈ AsymmetricPeriodSet c r θ₀ ↔
      ∃ τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀),
        τ.IsAsymmetric ∧ τ.period = L :=
  Iff.rfl

/-- Membership characterization for `SymmetricPeriodSet`. -/
theorem mem_symmetricPeriodSet_iff {c : E2} {r θ₀ : ℝ} {L : ℕ} :
    L ∈ SymmetricPeriodSet c r θ₀ ↔
      ∃ τ : ClosedBilliardTrajectory (Polygon.regular 5 c r θ₀),
        τ.IsSymmetric ∧ τ.period = L :=
  Iff.rfl

/-- The Davis–Lelièvre Conjecture (`conj:DL`): every sufficiently large even natural number arises
as the combinatorial period length of an asymmetric closed billiard trajectory on the regular
pentagon. -/
def DavisLelievreConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → n ∈ AsymmetricPeriodSet 0 1 0

/-- The strong form of the Davis–Lelièvre Conjecture (`conj:DL`): every positive even integer
except `2`, `12`, `14`, and `18` arises as an asymmetric combinatorial period length on the regular
pentagon. -/
def StrongDavisLelievreConjecture : Prop :=
  ∀ n : ℕ, 0 < n → Even n → n ∉ ({2, 12, 14, 18} : Set ℕ) → n ∈ AsymmetricPeriodSet 0 1 0

/-- The strong Davis–Lelièvre Conjecture implies its asymptotic form. -/
theorem strongDavisLelievreConjecture_imp :
    StrongDavisLelievreConjecture → DavisLelievreConjecture := by
  intro h
  refine ⟨20, fun n hn heven ↦ h n (by omega) heven ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Orientation-preserving Euclidean similarity sending `Polygon.regular n c₁ r₁ θ₁` to
`Polygon.regular n c₂ r₂ θ₂`. -/
noncomputable def regularSimilarity (c₁ c₂ : E2) (r₁ r₂ θ₁ θ₂ : ℝ) (x : E2) : E2 :=
  c₂ + (r₂ / r₁) • rot2D (θ₂ - θ₁) (x - c₁)

private lemma regularSimilarity_sub (c₁ c₂ : E2) (r₁ r₂ θ₁ θ₂ : ℝ) (x y : E2) :
    regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ x - regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ y =
      (r₂ / r₁) • rot2D (θ₂ - θ₁) (x - y) := by
  unfold regularSimilarity
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right]

private lemma regularSimilarity_unit_sub (c₁ c₂ : E2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (θ₁ θ₂ : ℝ) (x y : E2) :
    (‖regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ x - regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ y‖)⁻¹ •
      (regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ x - regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ y) =
    rot2D (θ₂ - θ₁) ((‖x - y‖)⁻¹ • (x - y)) := by
  have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  rw [regularSimilarity_sub, norm_smul, Real.norm_of_nonneg hpos.le, (rot2D (θ₂ - θ₁)).norm_map,
    mul_inv, smul_smul, map_smul]
  congr 1; field_simp [hpos.ne']

private lemma regularSimilarity_regular {n : ℕ} (c₁ c₂ : E2) {r₁ : ℝ} (hr₁ : r₁ ≠ 0)
    (r₂ θ₁ θ₂ : ℝ) (k : Fin n) :
    regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ (Polygon.regular n c₁ r₁ θ₁ k) =
      Polygon.regular n c₂ r₂ θ₂ k := by
  unfold regularSimilarity
  rw [rot2D_regular_sub_center, show θ₁ + (θ₂ - θ₁) = θ₂ by ring]
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, regular_apply_zero,
      add_sub_cancel_left]; field_simp [hr₁]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, regular_apply_one,
      add_sub_cancel_left]; field_simp [hr₁]

private lemma regularSimilarity_edgePath {n : ℕ} (c₁ c₂ : E2) {r₁ : ℝ} (hr₁ : r₁ ≠ 0)
    (r₂ θ₁ θ₂ : ℝ) (k : Fin n) (s : ℝ) :
    regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ ((Polygon.regular n c₁ r₁ θ₁).edgePath ℝ k s) =
      (Polygon.regular n c₂ r₂ θ₂).edgePath ℝ k s := by
  simp only [Polygon.edgePath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have hdiff : regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂
        (s • (Polygon.regular n c₁ r₁ θ₁ (finRotate n k) - Polygon.regular n c₁ r₁ θ₁ k) +
          Polygon.regular n c₁ r₁ θ₁ k) -
      regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ (Polygon.regular n c₁ r₁ θ₁ k) =
      s • (Polygon.regular n c₂ r₂ θ₂ (finRotate n k) - Polygon.regular n c₂ r₂ θ₂ k) := by
    rw [regularSimilarity_sub, add_sub_cancel_right, map_smul, smul_comm, ← regularSimilarity_sub,
      regularSimilarity_regular c₁ c₂ hr₁, regularSimilarity_regular c₁ c₂ hr₁]
  have := congrArg (· + regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ (Polygon.regular n c₁ r₁ θ₁ k)) hdiff
  simpa only [sub_add_cancel, regularSimilarity_regular c₁ c₂ hr₁] using this

private lemma regularSimilarity_edgeVec {n : ℕ} (c₁ c₂ : E2) {r₁ : ℝ} (hr₁ : r₁ ≠ 0)
    (r₂ θ₁ θ₂ : ℝ) (k : Fin n) :
    (Polygon.regular n c₂ r₂ θ₂).edgeVec k =
      (r₂ / r₁) • rot2D (θ₂ - θ₁) ((Polygon.regular n c₁ r₁ θ₁).edgeVec k) := by
  rw [Polygon.edgeVec_def, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    ← regularSimilarity_regular c₁ c₂ hr₁, ← regularSimilarity_regular c₁ c₂ hr₁,
    regularSimilarity_sub]

/-- Transport of a closed billiard trajectory between any two nondegenerate regular `n`-gons via
`regularSimilarity`. -/
noncomputable def ClosedBilliardTrajectory.transportRegular {n : ℕ} {c₁ c₂ : E2}
    {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (τ : ClosedBilliardTrajectory (Polygon.regular n c₁ r₁ θ₁)) :
    ClosedBilliardTrajectory (Polygon.regular n c₂ r₂ θ₂) where
  period := τ.period
  period_pos := τ.period_pos
  wall := τ.wall
  impact k := regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ (τ.impact k)
  impact_mem_openEdge k := by
    obtain ⟨s, hs0, hs1, hpt⟩ := τ.impact_mem_openEdge k
    exact ⟨s, hs0, hs1, by rw [hpt, regularSimilarity_edgePath c₁ c₂ hr₁.ne']⟩
  wall_succ_ne := τ.wall_succ_ne
  impact_succ_ne k heq := by
    have hsub := sub_eq_zero.mpr heq
    rw [regularSimilarity_sub, smul_eq_zero] at hsub
    rcases hsub with hdiv | hrot
    · exact (div_pos hr₂ hr₁).ne' hdiv
    · exact τ.impact_succ_ne k
        (sub_eq_zero.mp ((rot2D (θ₂ - θ₁)).injective (hrot.trans (map_zero _).symm)))
  reflection_law k := by
    dsimp only
    have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
    rw [regularSimilarity_unit_sub c₁ c₂ hr₁ hr₂, regularSimilarity_unit_sub c₁ c₂ hr₁ hr₂,
      τ.reflection_law k, regularSimilarity_edgeVec c₁ c₂ hr₁.ne',
      reflectAcrossVec_smul_pos hpos, rot2D_reflectAcrossVec]
  minimal_period d hd0 hdl := by
    obtain ⟨k, hk⟩ := τ.minimal_period d hd0 hdl
    refine ⟨k, ?_⟩
    rcases hk with hpt | hdir
    · left; intro heq
      have hsub := sub_eq_zero.mpr heq
      rw [regularSimilarity_sub, smul_eq_zero] at hsub
      rcases hsub with hdiv | hrot
      · exact (div_pos hr₂ hr₁).ne' hdiv
      · exact hpt (sub_eq_zero.mp ((rot2D (θ₂ - θ₁)).injective (hrot.trans (map_zero _).symm)))
    · right
      rw [regularSimilarity_unit_sub c₁ c₂ hr₁ hr₂, regularSimilarity_unit_sub c₁ c₂ hr₁ hr₂]
      exact fun heq ↦ hdir ((rot2D (θ₂ - θ₁)).injective heq)

/-- Similarity transport preserves and reflects five-fold rotational symmetry. -/
theorem ClosedBilliardTrajectory.transportRegular_isSymmetric_iff {c₁ c₂ : E2} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (τ : ClosedBilliardTrajectory (Polygon.regular 5 c₁ r₁ θ₁)) :
    (τ.transportRegular hr₁ hr₂ (c₂ := c₂) (θ₂ := θ₂)).IsSymmetric ↔ τ.IsSymmetric := by
  have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  change (∃ s : ZMod τ.period, ∀ k : ZMod τ.period,
    c₂ + rot2D (2 * Real.pi / 5) (regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ (τ.impact k) - c₂) =
      regularSimilarity c₁ c₂ r₁ r₂ θ₁ θ₂ (τ.impact (k + s))) ↔ τ.IsSymmetric
  constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, fun k ↦ ?_⟩
  · have hk := hs k
    simp only [regularSimilarity, add_sub_cancel_left, map_smul, ← rot2D_add] at hk
    rw [add_comm (2 * Real.pi / 5) (θ₂ - θ₁), rot2D_add] at hk
    have hsmul : (r₂ / r₁) • rot2D (θ₂ - θ₁)
        (rot2D (2 * Real.pi / 5) (τ.impact k - c₁) - (τ.impact (k + s) - c₁)) = 0 := by
      rw [map_sub, smul_sub]
      exact sub_eq_zero.mpr (add_left_cancel hk)
    have h0 := (smul_eq_zero.mp hsmul).resolve_left hpos.ne'
    have h1 := sub_eq_zero.mp ((rot2D (θ₂ - θ₁)).injective (h0.trans (map_zero _).symm))
    rw [h1, add_sub_cancel]
  · simp only [regularSimilarity, add_sub_cancel_left, map_smul, ← rot2D_add]
    rw [add_comm (2 * Real.pi / 5) (θ₂ - θ₁), rot2D_add, ← hs k, add_sub_cancel_left]

/-- Similarity invariance of `AsymmetricPeriodSet`: any two nondegenerate regular pentagons have
the exact same set of asymmetric combinatorial period lengths. -/
theorem asymmetricPeriodSet_congr {c₁ c₂ : E2} {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    AsymmetricPeriodSet c₁ r₁ θ₁ = AsymmetricPeriodSet c₂ r₂ θ₂ := by
  ext L
  constructor <;> rintro ⟨τ, hasym, rfl⟩
  · exact ⟨τ.transportRegular hr₁ hr₂ (c₂ := c₂) (θ₂ := θ₂), by
      rwa [ClosedBilliardTrajectory.IsAsymmetric,
        ClosedBilliardTrajectory.transportRegular_isSymmetric_iff], rfl⟩
  · exact ⟨τ.transportRegular hr₂ hr₁ (c₂ := c₁) (θ₂ := θ₁), by
      rwa [ClosedBilliardTrajectory.IsAsymmetric,
        ClosedBilliardTrajectory.transportRegular_isSymmetric_iff], rfl⟩

/-- Similarity invariance of `SymmetricPeriodSet`: any two nondegenerate regular pentagons have the
exact same set of symmetric combinatorial period lengths. -/
theorem symmetricPeriodSet_congr {c₁ c₂ : E2} {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    SymmetricPeriodSet c₁ r₁ θ₁ = SymmetricPeriodSet c₂ r₂ θ₂ := by
  ext L
  constructor <;> rintro ⟨τ, hsym, rfl⟩
  · exact ⟨τ.transportRegular hr₁ hr₂ (c₂ := c₂) (θ₂ := θ₂),
      (ClosedBilliardTrajectory.transportRegular_isSymmetric_iff hr₁ hr₂ τ).mpr hsym, rfl⟩
  · exact ⟨τ.transportRegular hr₂ hr₁ (c₂ := c₁) (θ₂ := θ₁),
      (ClosedBilliardTrajectory.transportRegular_isSymmetric_iff hr₂ hr₁ τ).mpr hsym, rfl⟩

/-! ### Section 3: Exact Linear Map from the Sheared Right Pentagon to `Polygon.regular 5` -/

/-- First sheared-to-Euclidean basis vector `u = (φ, 0)`. -/
noncomputable def uVec : E2 :=
  WithLp.toLp 2 ![Real.goldenRatio, 0]

/-- Second sheared-to-Euclidean basis vector `v = (φ cos(π/5), φ sin(π/5))`. -/
noncomputable def vVec : E2 :=
  WithLp.toLp 2 ![Real.goldenRatio * Real.cos (Real.pi / 5),
    Real.goldenRatio * Real.sin (Real.pi / 5)]

/-- Invertible `ℝ`-linear map `T : ℝ × ℝ →ₗ[ℝ] E2` sending `(x, y) ↦ x • uVec + y • vVec`,
mapping the sheared right pentagon `P_R` onto the unit-side regular pentagon `pentP`. -/
noncomputable def shearedToEuclidean : (ℝ × ℝ) →ₗ[ℝ] E2 where
  toFun p := p.1 • uVec + p.2 • vVec
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- First Euclidean coordinate of `shearedToEuclidean p`. -/
@[simp] theorem shearedToEuclidean_apply_zero (p : ℝ × ℝ) :
    shearedToEuclidean p 0 =
      p.1 * Real.goldenRatio + p.2 * (Real.goldenRatio * Real.cos (Real.pi / 5)) := by
  simp [shearedToEuclidean, uVec, vVec]

/-- Second Euclidean coordinate of `shearedToEuclidean p`. -/
@[simp] theorem shearedToEuclidean_apply_one (p : ℝ × ℝ) :
    shearedToEuclidean p 1 = p.2 * (Real.goldenRatio * Real.sin (Real.pi / 5)) := by
  simp [shearedToEuclidean, uVec, vVec]

/-- `shearedToEuclidean` is injective. -/
theorem shearedToEuclidean_injective : Function.Injective shearedToEuclidean := by
  intro p q h
  have hφ : 0 < Real.goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio
  have h1 : p.2 * (Real.goldenRatio * Real.sin (Real.pi / 5)) =
      q.2 * (Real.goldenRatio * Real.sin (Real.pi / 5)) := by
    simpa only [shearedToEuclidean_apply_one] using congrArg (fun x : E2 ↦ x 1) h
  have hp2 : p.2 = q.2 := mul_right_cancel₀ (mul_pos hφ sin_pi_div_five_pos).ne' h1
  have h0 : p.1 * Real.goldenRatio + p.2 * (Real.goldenRatio * Real.cos (Real.pi / 5)) =
      q.1 * Real.goldenRatio + q.2 * (Real.goldenRatio * Real.cos (Real.pi / 5)) := by
    simpa only [shearedToEuclidean_apply_zero] using congrArg (fun x : E2 ↦ x 0) h
  rw [hp2] at h0
  exact Prod.ext (mul_right_cancel₀ hφ.ne' (add_right_cancel h0)) hp2

/-- The five vertices of the sheared right pentagon `P_R` in counterclockwise cyclic order:
`0 ↦ C = (1, 0)`, `1 ↦ D = (φ, 0)`, `2 ↦ E = (1, 1)`, `3 ↦ A = (0, φ)`, `4 ↦ B = (0, 1)`. -/
noncomputable def shearedVert : Fin 5 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (Real.goldenRatio, 0)
  | 2 => (1, 1)
  | 3 => (0, Real.goldenRatio)
  | 4 => (0, 1)

/-- Affine parameterization along edge `e` of the sheared right pentagon `P_R`. -/
noncomputable def shearedEdgePoint (e : Fin 5) (s : ℝ) : ℝ × ℝ :=
  ((1 - s) * (shearedVert e).1 + s * (shearedVert (finRotate 5 e)).1,
   (1 - s) * (shearedVert e).2 + s * (shearedVert (finRotate 5 e)).2)

private lemma finRotate_five_zero : finRotate 5 0 = 1 := by decide
private lemma finRotate_five_one : finRotate 5 1 = 2 := by decide
private lemma finRotate_five_two : finRotate 5 2 = 3 := by decide
private lemma finRotate_five_three : finRotate 5 3 = 4 := by decide
private lemma finRotate_five_four : finRotate 5 4 = 0 := by decide

/-- Explicit coordinate parameterization of each of the five edges of the sheared right pentagon
`P_R`. -/
theorem shearedEdgePoint_eq (e : Fin 5) (s : ℝ) :
    shearedEdgePoint e s =
      match e with
      | 0 => (1 + s * (Real.goldenRatio - 1), 0)
      | 1 => (Real.goldenRatio - s * (Real.goldenRatio - 1), s)
      | 2 => (1 - s, 1 + s * (Real.goldenRatio - 1))
      | 3 => (0, Real.goldenRatio - s * (Real.goldenRatio - 1))
      | 4 => (s, 1 - s) := by
  fin_cases e <;> ext <;> simp [shearedEdgePoint, shearedVert] <;> ring

/-- Circumcenter of the unit-side regular pentagon `pentP = T(P_R)`. -/
noncomputable def pentCenter : E2 :=
  WithLp.toLp 2 ![(2 * Real.goldenRatio + 1) / 2,
    Real.goldenRatio / (4 * Real.sin (Real.pi / 5))]

/-- Circumradius `1 / (2 sin(π/5))` of the unit-side regular pentagon `pentP`. -/
noncomputable def pentRadius : ℝ :=
  1 / (2 * Real.sin (Real.pi / 5))

/-- Initial vertex angle `-7π / 10` of `pentP`. -/
noncomputable def pentTheta0 : ℝ :=
  -7 * Real.pi / 10

/-- The canonical unit-side regular pentagon `Polygon.regular 5 pentCenter pentRadius pentTheta0`,
equal to the image of the sheared right pentagon `P_R` under `shearedToEuclidean`. -/
noncomputable def pentP : Polygon E2 5 :=
  Polygon.regular 5 pentCenter pentRadius pentTheta0

/-- Positivity of `pentRadius`. -/
theorem pentRadius_pos : 0 < pentRadius := by
  unfold pentRadius; have := sin_pi_div_five_pos; positivity

/-- Each sheared vertex `shearedVert i` maps under `shearedToEuclidean` to vertex `i` of `pentP`. -/
theorem shearedToEuclidean_shearedVert (i : Fin 5) :
    shearedToEuclidean (shearedVert i) = pentP i := by
  have hsin_ne : Real.sin (Real.pi / 5) ≠ 0 := sin_pi_div_five_pos.ne'
  have hdiv4 : 4 * Real.sin (Real.pi / 5) ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
  have hmul2 : ∀ b : ℝ,
      1 / (2 * Real.sin (Real.pi / 5)) * b * (4 * Real.sin (Real.pi / 5)) = 2 * b := fun b ↦ by
    field_simp [hsin_ne]; ring
  have hrsin : 1 / (2 * Real.sin (Real.pi / 5)) * Real.sin (Real.pi / 5) = 1 / 2 := by
    field_simp [hsin_ne]
  have hcos1 := cos_pi_div_five_eq_goldenRatio
  have hsin1sq := sin_pi_div_five_sq
  have hcos2 := cos_two_pi_div_five_eq_goldenRatio
  have hsin2 := sin_two_pi_div_five_eq
  have hphi2 := Real.goldenRatio_sq
  fin_cases i
  · apply e2_ext
    · rw [shearedToEuclidean_apply_zero, pentP, regular_apply_zero, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_zero, shearedVert, Nat.cast_zero, mul_zero, zero_div, add_zero]
      rw [show -7 * Real.pi / 10 = -(Real.pi / 5 + Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_add_pi_div_two, mul_neg, hrsin]
      ring
    · rw [shearedToEuclidean_apply_one, pentP, regular_apply_one, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_one, shearedVert, Nat.cast_zero, mul_zero, zero_div, add_zero]
      rw [show -7 * Real.pi / 10 = -(Real.pi / 5 + Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_add_pi_div_two, hcos1]
      apply mul_right_cancel₀ hdiv4
      rw [add_mul, div_mul_cancel₀ _ hdiv4, hmul2]; ring
  · apply e2_ext
    · rw [shearedToEuclidean_apply_zero, pentP, regular_apply_zero, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_zero, shearedVert, Nat.cast_one, mul_one, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi / 5 = Real.pi / 5 - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two, hrsin]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, pentP, regular_apply_one, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_one, shearedVert, Nat.cast_one, mul_one, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi / 5 = Real.pi / 5 - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two, hcos1]
      apply mul_right_cancel₀ hdiv4
      rw [add_mul, div_mul_cancel₀ _ hdiv4, hmul2]; ring
  · apply e2_ext
    · rw [shearedToEuclidean_apply_zero, pentP, regular_apply_zero, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_zero, shearedVert, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi * 2 / 5 = Real.pi / 2 - 2 * Real.pi / 5 by ring,
        Real.cos_pi_div_two_sub, hsin2, hcos1,
        show 1 / (2 * Real.sin (Real.pi / 5)) * (Real.goldenRatio * Real.sin (Real.pi / 5)) =
          Real.goldenRatio * (1 / (2 * Real.sin (Real.pi / 5)) * Real.sin (Real.pi / 5)) by ring,
        hrsin]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, pentP, regular_apply_one, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_one, shearedVert, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi * 2 / 5 = Real.pi / 2 - 2 * Real.pi / 5 by ring,
        Real.sin_pi_div_two_sub, hcos2]
      apply mul_right_cancel₀ hdiv4
      rw [add_mul, div_mul_cancel₀ _ hdiv4, hmul2]
      linear_combination 4 * Real.goldenRatio * hsin1sq - hphi2
  · apply e2_ext
    · rw [shearedToEuclidean_apply_zero, pentP, regular_apply_zero, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_zero, shearedVert, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi * 3 / 5 = Real.pi / 2 by ring,
        Real.cos_pi_div_two, hcos1]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, pentP, regular_apply_one, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_one, shearedVert, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi * 3 / 5 = Real.pi / 2 by ring,
        Real.sin_pi_div_two]
      apply mul_right_cancel₀ hdiv4
      rw [add_mul, div_mul_cancel₀ _ hdiv4, hmul2]
      linear_combination 4 * Real.goldenRatio ^ 2 * hsin1sq - (Real.goldenRatio - 2) * hphi2
  · apply e2_ext
    · rw [shearedToEuclidean_apply_zero, pentP, regular_apply_zero, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_zero, shearedVert, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi * 4 / 5 = 2 * Real.pi / 5 + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, hsin2, hcos1,
        show 1 / (2 * Real.sin (Real.pi / 5)) * -(Real.goldenRatio * Real.sin (Real.pi / 5)) =
          -Real.goldenRatio * (1 / (2 * Real.sin (Real.pi / 5)) * Real.sin (Real.pi / 5)) by ring,
        hrsin]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, pentP, regular_apply_one, pentCenter, pentRadius,
        pentTheta0]
      simp only [vec2_one, shearedVert, Nat.cast_ofNat]
      rw [show -7 * Real.pi / 10 + 2 * Real.pi * 4 / 5 = 2 * Real.pi / 5 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, hcos2]
      apply mul_right_cancel₀ hdiv4
      rw [add_mul, div_mul_cancel₀ _ hdiv4, hmul2]
      linear_combination 4 * Real.goldenRatio * hsin1sq - hphi2

/-- The image of the sheared right pentagon `P_R` under `shearedToEuclidean` equals `pentP`. -/
theorem polygon_shearedVert_eq_pentP :
    Polygon.mk (fun i ↦ shearedToEuclidean (shearedVert i)) = pentP :=
  Polygon.ext shearedToEuclidean_shearedVert

/-- `shearedToEuclidean` carries `shearedEdgePoint e s` to `pentP.edgePath ℝ e s`. -/
theorem shearedToEuclidean_shearedEdgePoint (e : Fin 5) (s : ℝ) :
    shearedToEuclidean (shearedEdgePoint e s) = pentP.edgePath ℝ e s := by
  have hlin : shearedEdgePoint e s =
      (1 - s) • shearedVert e + s • shearedVert (finRotate 5 e) := by
    ext <;> simp [shearedEdgePoint]
  rw [hlin, map_add, map_smul, map_smul, shearedToEuclidean_shearedVert,
    shearedToEuclidean_shearedVert, Polygon.edgePath, AffineMap.lineMap_apply_module]

/-- Edge `e` of `pentP` has exact unit tangent vector `(cos(2π e / 5), sin(2π e / 5))`. -/
theorem pentP_edgeVec (e : Fin 5) :
    pentP.edgeVec e = unitVec (2 * Real.pi * (e : ℕ) / 5) := by
  have hcos1 := cos_pi_div_five_eq_goldenRatio
  have hcos2 := cos_two_pi_div_five_eq_goldenRatio
  have hsin2 := sin_two_pi_div_five_eq
  have hphi2 := Real.goldenRatio_sq
  rw [Polygon.edgeVec_def, vsub_eq_sub, ← shearedToEuclidean_shearedVert,
    ← shearedToEuclidean_shearedVert, ← map_sub]
  match e with
  | 0 =>
    rw [finRotate_five_zero]
    apply e2_ext <;> simp [shearedVert, unitVec]; nlinarith [hphi2]
  | 1 =>
    rw [finRotate_five_one]
    apply e2_ext
    · rw [shearedToEuclidean_apply_zero, unitVec]
      simp only [vec2_zero, shearedVert, Prod.fst_sub, Prod.snd_sub, Fin.val_one, Nat.cast_one,
        mul_one, hcos1, hcos2]
      nlinarith [hphi2]
    · simp [shearedVert, unitVec, hsin2]
  | 2 =>
    rw [finRotate_five_two]
    apply e2_ext
    · rw [shearedToEuclidean_apply_zero, unitVec]
      simp only [vec2_zero, shearedVert, Prod.fst_sub, Prod.snd_sub, Fin.val_two, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, hcos1]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, unitVec]
      simp only [vec2_one, shearedVert, Prod.snd_sub, Fin.val_two, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
      linear_combination Real.sin (Real.pi / 5) * hphi2
  | 3 =>
    rw [finRotate_five_three]
    apply e2_ext
    · rw [shearedToEuclidean_apply_zero, unitVec]
      simp only [vec2_zero, shearedVert, Prod.fst_sub, Prod.snd_sub]
      rw [show 2 * Real.pi * ((3 : Fin 5) : ℕ) / 5 = Real.pi / 5 + Real.pi by simp; ring,
        Real.cos_add_pi, hcos1]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, unitVec]
      simp only [vec2_one, shearedVert, Prod.snd_sub]
      rw [show 2 * Real.pi * ((3 : Fin 5) : ℕ) / 5 = Real.pi / 5 + Real.pi by simp; ring,
        Real.sin_add_pi]
      linear_combination -Real.sin (Real.pi / 5) * hphi2
  | 4 =>
    rw [finRotate_five_four]
    apply e2_ext
    · rw [shearedToEuclidean_apply_zero, unitVec]
      simp only [vec2_zero, shearedVert, Prod.fst_sub, Prod.snd_sub]
      rw [show 2 * Real.pi * ((4 : Fin 5) : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 by simp; ring,
        Real.cos_two_pi_sub, hcos1, hcos2]
      nlinarith [hphi2]
    · rw [shearedToEuclidean_apply_one, unitVec]
      simp only [vec2_one, shearedVert, Prod.snd_sub]
      rw [show 2 * Real.pi * ((4 : Fin 5) : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 by simp; ring,
        Real.sin_two_pi_sub, hsin2]
      ring

/-- Every edge of `pentP` has unit Euclidean length. -/
theorem norm_pentP_edgeVec (e : Fin 5) : ‖pentP.edgeVec e‖ = 1 := by
  rw [pentP_edgeVec]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_unitVec_sq, one_pow])

/-- The five open edges of `pentP` are pairwise disjoint and each `pentP.edgePath ℝ e` is injective
on `(0, 1)`. -/
theorem pentP_openEdge_inj {e₁ e₂ : Fin 5} {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1)
    (h : pentP.edgePath ℝ e₁ s₁ = pentP.edgePath ℝ e₂ s₂) :
    e₁ = e₂ ∧ s₁ = s₂ := by
  rw [← shearedToEuclidean_shearedEdgePoint, ← shearedToEuclidean_shearedEdgePoint] at h
  have hsh := shearedToEuclidean_injective h
  rw [shearedEdgePoint_eq, shearedEdgePoint_eq] at hsh
  have hφ : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  fin_cases e₁ <;> fin_cases e₂ <;> simp only [Prod.mk.injEq] at hsh <;>
    first
    | exact ⟨rfl, by nlinarith⟩
    | exact absurd (by nlinarith : False) id

/-! ### Section 4: Dihedral `D₅` Wall Reflections, Central Rotations, and Excursion Folding Laws -/

/-- Cyclically shift a pentagon edge/vertex index `e : Fin 5` by `k : ZMod 5`. -/
def shiftEdge (e : Fin 5) (k : ZMod 5) : Fin 5 :=
  ⟨(e.val + k.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Shifting by `k` is injective on `Fin 5`. -/
theorem shiftEdge_injective (k : ZMod 5) : Function.Injective (fun e ↦ shiftEdge e k) := by
  intro e₁ e₂ h
  have hv : (e₁.val + k.val) % 5 = (e₂.val + k.val) % 5 := congrArg Fin.val h
  have hm : e₁.val ≡ e₂.val [MOD 5] := Nat.ModEq.add_right_cancel' k.val hv
  rw [Nat.ModEq, Nat.mod_eq_of_lt e₁.isLt, Nat.mod_eq_of_lt e₂.isLt] at hm
  exact Fin.ext hm

/-- Shifting by `0` leaves an edge index unchanged. -/
@[simp] theorem shiftEdge_zero (e : Fin 5) : shiftEdge e 0 = e := by
  fin_cases e <;> decide

/-- Shifting twice adds the `ZMod 5` shifts. -/
theorem shiftEdge_add (e : Fin 5) (k₁ k₂ : ZMod 5) :
    shiftEdge (shiftEdge e k₁) k₂ = shiftEdge e (k₁ + k₂) := by
  fin_cases e <;> fin_cases k₁ <;> fin_cases k₂ <;> decide

/-- Shifting by `1` agrees with `finRotate 5`. -/
theorem shiftEdge_one (e : Fin 5) : shiftEdge e 1 = finRotate 5 e := by
  fin_cases e <;> decide

/-- Counterclockwise rotation by `2π k / 5` indexed by `k : ZMod 5`. -/
noncomputable def rotZ5 (k : ZMod 5) : E2 ≃ₗᵢ[ℝ] E2 :=
  rot2D (2 * Real.pi * (k.val : ℝ) / 5)

/-- Explicit evaluation formula for `rotZ5 k`. -/
theorem rotZ5_apply (k : ZMod 5) (v : E2) :
    rotZ5 k v = rot2D (2 * Real.pi * (k.val : ℝ) / 5) v := rfl

/-- `rotZ5 0` is the identity on `E2`. -/
@[simp] theorem rotZ5_zero (v : E2) : rotZ5 0 v = v := by
  simp [rotZ5]

/-- `rotZ5` evaluated at an integer cast `(m : ZMod 5)` equals `rot2D (2π m / 5)`. -/
theorem rotZ5_intCast (m : ℤ) (v : E2) :
    rotZ5 (m : ZMod 5) v = rot2D (2 * Real.pi * (m : ℝ) / 5) v := by
  unfold rotZ5
  have hdiv : m = ((m : ZMod 5).val : ℤ) + 5 * (m / 5) := by rw [ZMod.val_intCast]; omega
  have hcast : (m : ℝ) = ((m : ZMod 5).val : ℝ) + 5 * ((m / 5 : ℤ) : ℝ) := by exact_mod_cast hdiv
  rw [show 2 * Real.pi * (m : ℝ) / 5 =
      2 * Real.pi * ((m : ZMod 5).val : ℝ) / 5 + 2 * Real.pi * (m / 5 : ℤ) by rw [hcast]; ring,
    rot2D_add_two_pi_mul_int]

/-- `rotZ5` respects addition in `ZMod 5`. -/
theorem rotZ5_add (k₁ k₂ : ZMod 5) (v : E2) :
    rotZ5 (k₁ + k₂) v = rotZ5 k₁ (rotZ5 k₂ v) := by
  have hcast : k₁ + k₂ = ((((k₁.val + k₂.val : ℕ) : ℤ)) : ZMod 5) := by simp
  rw [hcast, rotZ5_intCast, show 2 * Real.pi * (((k₁.val + k₂.val : ℕ) : ℤ) : ℝ) / 5 =
      2 * Real.pi * (k₁.val : ℝ) / 5 + 2 * Real.pi * (k₂.val : ℝ) / 5 by push_cast; ring,
    rot2D_add]
  rfl

/-- `rotZ5 k` shifts the directed edge vector `pentP.edgeVec e` to
`pentP.edgeVec (shiftEdge e k)`. -/
theorem rotZ5_edgeVec (k : ZMod 5) (e : Fin 5) :
    rotZ5 k (pentP.edgeVec e) = pentP.edgeVec (shiftEdge e k) := by
  rw [pentP_edgeVec, pentP_edgeVec]
  have hrot : ∀ α β : ℝ, rot2D α (unitVec β) = unitVec (α + β) := fun α β ↦ by
    apply e2_ext <;> simp only [rot2D_apply_zero, rot2D_apply_one, unitVec, vec2_zero, vec2_one,
      Real.cos_add, Real.sin_add]
  rw [rotZ5, hrot]
  set q : ℕ := (e.val + k.val) / 5
  have hdiv : (e.val + k.val : ℕ) = (shiftEdge e k).val + 5 * q := by
    dsimp [shiftEdge, q]; exact (Nat.mod_add_div _ 5).symm
  have hcast : (e.val : ℝ) + (k.val : ℝ) = ((shiftEdge e k).val : ℝ) + 5 * (q : ℝ) := by
    exact_mod_cast hdiv
  rw [show 2 * Real.pi * (k.val : ℝ) / 5 + 2 * Real.pi * (e.val : ℝ) / 5 =
      2 * Real.pi * ((shiftEdge e k).val : ℝ) / 5 + (q : ℤ) * (2 * Real.pi) by
      calc 2 * Real.pi * (k.val : ℝ) / 5 + 2 * Real.pi * (e.val : ℝ) / 5
          = 2 * Real.pi * ((e.val : ℝ) + (k.val : ℝ)) / 5 := by ring
        _ = 2 * Real.pi * (((shiftEdge e k).val : ℝ) + 5 * (q : ℝ)) / 5 := by rw [hcast]
        _ = 2 * Real.pi * ((shiftEdge e k).val : ℝ) / 5 + (q : ℤ) * (2 * Real.pi) := by
              push_cast; ring,
    unitVec_add_int_mul_two_pi]

/-- Central counterclockwise rotation of `pentP` around `pentCenter` by `2π k / 5`. -/
noncomputable def centRot (k : ZMod 5) (x : E2) : E2 :=
  pentCenter + rotZ5 k (x - pentCenter)

/-- `centRot 0` is the identity map. -/
@[simp] theorem centRot_zero (x : E2) : centRot 0 x = x := by
  simp [centRot]

/-- Central rotation by `1` in `ZMod 5` equals rotation by `2π / 5` around `pentCenter`. -/
theorem centRot_one (x : E2) :
    centRot 1 x = pentCenter + rot2D (2 * Real.pi / 5) (x - pentCenter) := by
  rw [centRot, rotZ5_apply, show (1 : ZMod 5).val = 1 by decide, Nat.cast_one, mul_one]

/-- Composition law for `centRot`. -/
theorem centRot_add (k₁ k₂ : ZMod 5) (x : E2) :
    centRot (k₁ + k₂) x = centRot k₁ (centRot k₂ x) := by
  simp only [centRot, add_sub_cancel_left, rotZ5_add]

/-- `centRot k` transforms difference vectors linearly via `rotZ5 k`. -/
theorem centRot_sub (k : ZMod 5) (x y : E2) :
    centRot k x - centRot k y = rotZ5 k (x - y) := by
  simp only [centRot, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

/-- `centRot k` maps vertex `e` of `pentP` to vertex `shiftEdge e k`. -/
theorem centRot_pentP (k : ZMod 5) (e : Fin 5) :
    centRot k (pentP e) = pentP (shiftEdge e k) := by
  have hval1 : (1 : ZMod 5).val = 1 := by decide
  have h1 : ∀ j : Fin 5, centRot 1 (pentP j) = pentP (shiftEdge j 1) := fun j ↦ by
    rw [shiftEdge_one]
    have hstep := rot2D_regular_step 5 pentCenter pentRadius pentTheta0 j
    simp only [Nat.cast_ofNat] at hstep
    simpa only [centRot, rotZ5, pentP, hval1, Nat.cast_one, mul_one] using hstep
  have hnat : ∀ m : ℕ, centRot (m : ZMod 5) (pentP e) = pentP (shiftEdge e (m : ZMod 5)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_comm (m : ZMod 5) 1, centRot_add, ih, h1, shiftEdge_add,
        add_comm (m : ZMod 5) 1]
  simpa only [ZMod.natCast_zmod_val] using hnat k.val

/-- `centRot k` maps the `e`-th edge path of `pentP` to the `shiftEdge e k`-th edge path with the
same parameter `s`. -/
theorem centRot_edgePath (k : ZMod 5) (e : Fin 5) (s : ℝ) :
    centRot k (pentP.edgePath ℝ e s) = pentP.edgePath ℝ (shiftEdge e k) s := by
  simp only [Polygon.edgePath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have hfin : finRotate 5 (shiftEdge e k) = shiftEdge (finRotate 5 e) k := by
    fin_cases e <;> fin_cases k <;> decide
  have hdiff : centRot k (s • (pentP (finRotate 5 e) - pentP e) + pentP e) -
      centRot k (pentP e) =
      s • (pentP (finRotate 5 (shiftEdge e k)) - pentP (shiftEdge e k)) := by
    rw [centRot_sub, add_sub_cancel_right, map_smul, ← centRot_sub, centRot_pentP, centRot_pentP,
      hfin]
  have := congrArg (· + centRot k (pentP e)) hdiff
  simpa only [sub_add_cancel, centRot_pentP] using this

/-- Linear reflection across the tangent direction of edge `e` of `pentP`. -/
noncomputable def wallReflectLin (e : Fin 5) : E2 ≃ₗᵢ[ℝ] E2 :=
  reflectAcrossVecLin (pentP.edgeVec e)

/-- Evaluation of `wallReflectLin e` as `reflectAcrossVec (pentP.edgeVec e)`. -/
@[simp] theorem wallReflectLin_apply (e : Fin 5) (v : E2) :
    wallReflectLin e v = reflectAcrossVec (pentP.edgeVec e) v := rfl

/-- `wallReflectLin e` is an involution. -/
theorem wallReflectLin_involutive (e : Fin 5) (v : E2) :
    wallReflectLin e (wallReflectLin e v) = v :=
  reflectAcrossVec_involutive (pentP.edgeVec e) v

/-- Dihedral `D₅` composition law: reflecting across wall `e₂` then wall `e₁` is counterclockwise
rotation by `4π (e₁ - e₂) / 5`. -/
theorem wallReflectLin_comp_wallReflectLin (e₁ e₂ : Fin 5) (v : E2) :
    wallReflectLin e₁ (wallReflectLin e₂ v) =
      rot2D (4 * Real.pi * ((e₁.val : ℤ) - (e₂.val : ℤ)) / 5) v := by
  simp only [wallReflectLin_apply, pentP_edgeVec, reflectAcrossVec_unitVec_comp]
  rw [show 2 * (2 * Real.pi * (e₁.val : ℝ) / 5 - 2 * Real.pi * (e₂.val : ℝ) / 5) =
    4 * Real.pi * ((e₁.val : ℤ) - (e₂.val : ℤ)) / 5 by push_cast; ring]

/-- `ZMod 5` form of the dihedral composition law:
`wallReflectLin e₁ (wallReflectLin e₂ v) = rotZ5 (2 * (e₁ - e₂)) v`. -/
theorem wallReflectLin_comp_eq_rotZ5 (e₁ e₂ : Fin 5) (v : E2) :
    wallReflectLin e₁ (wallReflectLin e₂ v) =
      rotZ5 (2 * ((e₁.val : ZMod 5) - (e₂.val : ZMod 5))) v := by
  rw [wallReflectLin_comp_wallReflectLin,
    show 2 * ((e₁.val : ZMod 5) - (e₂.val : ZMod 5)) =
      ((2 * ((e₁.val : ℤ) - (e₂.val : ℤ)) : ℤ) : ZMod 5) by push_cast; ring,
    rotZ5_intCast,
    show 4 * Real.pi * ((e₁.val : ℤ) - (e₂.val : ℤ)) / 5 =
      2 * Real.pi * ((2 * ((e₁.val : ℤ) - (e₂.val : ℤ)) : ℤ) : ℝ) / 5 by push_cast; ring]

/-- `rotZ5 k` conjugates `wallReflectLin e` to `wallReflectLin (shiftEdge e k)`. -/
theorem rotZ5_wallReflectLin (k : ZMod 5) (e : Fin 5) (v : E2) :
    rotZ5 k (wallReflectLin e v) = wallReflectLin (shiftEdge e k) (rotZ5 k v) := by
  simp only [wallReflectLin_apply, rotZ5, rot2D_reflectAcrossVec]
  congr 1; exact rotZ5_edgeVec k e

/-- Linear reflection across horizontal wall `0` simply negates the vertical coordinate. -/
theorem wallReflectLin_zero_apply (v : E2) :
    wallReflectLin 0 v = WithLp.toLp 2 ![v 0, -v 1] := by
  rw [wallReflectLin_apply, pentP_edgeVec 0, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    reflectAcrossVec_unitVec_coords, mul_zero, Real.cos_zero, Real.sin_zero]
  apply e2_ext <;> simp

/-- Reflecting a rotated vector across wall `e` converts `rotZ5 r` to `rotZ5 (2 * e - r)` acting
on `wallReflectLin 0 v`. -/
theorem wallReflectLin_rotZ5 (e : Fin 5) (r : ZMod 5) (v : E2) :
    wallReflectLin e (rotZ5 r v) = rotZ5 (2 * (e.val : ZMod 5) - r) (wallReflectLin 0 v) := by
  have hzero : wallReflectLin 0 (rotZ5 r v) = rotZ5 (-r) (wallReflectLin 0 v) := by
    have hr : (-r : ZMod 5) = ((-(r.val : ℤ) : ℤ) : ZMod 5) := by simp
    rw [hr, rotZ5_intCast, rotZ5_apply, wallReflectLin_zero_apply, wallReflectLin_zero_apply,
      show 2 * Real.pi * ((-(r.val : ℤ) : ℤ) : ℝ) / 5 = -(2 * Real.pi * (r.val : ℝ) / 5) by
        push_cast; ring]
    apply e2_ext <;>
      simp only [rot2D_apply_zero, rot2D_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg] <;> ring
  calc wallReflectLin e (rotZ5 r v)
      = wallReflectLin e (wallReflectLin 0 (wallReflectLin 0 (rotZ5 r v))) := by
          rw [wallReflectLin_involutive]
    _ = rotZ5 (2 * ((e.val : ZMod 5) - ((0 : Fin 5).val : ZMod 5)))
          (wallReflectLin 0 (rotZ5 r v)) :=
          wallReflectLin_comp_eq_rotZ5 e 0 _
    _ = rotZ5 (2 * (e.val : ZMod 5)) (rotZ5 (-r) (wallReflectLin 0 v)) := by
          simp [hzero]
    _ = rotZ5 (2 * (e.val : ZMod 5) - r) (wallReflectLin 0 v) := by
          rw [← rotZ5_add, ← sub_eq_add_neg]

/-- Reflecting edge direction `e₂` across edge `e₁` yields edge direction `2 * e₁ - e₂`. -/
theorem wallReflectLin_edgeVec (e₁ e₂ : Fin 5) :
    wallReflectLin e₁ (pentP.edgeVec e₂) = pentP.edgeVec (2 * e₁ - e₂) := by
  rw [wallReflectLin_apply, pentP_edgeVec, pentP_edgeVec, pentP_edgeVec,
    reflectAcrossVec_unitVec_self_angle]
  set m : ℤ := 2 * (e₁.val : ℤ) - (e₂.val : ℤ)
  have hmval : ((2 * e₁ - e₂).val : ℤ) = m % 5 := by
    fin_cases e₁ <;> fin_cases e₂ <;> decide
  have hdiv : m = ((2 * e₁ - e₂).val : ℤ) + 5 * (m / 5) := by rw [hmval]; omega
  have hmcast : (m : ℝ) = ((2 * e₁ - e₂).val : ℝ) + 5 * ((m / 5 : ℤ) : ℝ) := by
    exact_mod_cast hdiv
  have hm_eq : (m : ℝ) = 2 * (e₁.val : ℝ) - (e₂.val : ℝ) := by dsimp [m]; push_cast; ring
  rw [show 2 * (2 * Real.pi * (e₁.val : ℝ) / 5) - 2 * Real.pi * (e₂.val : ℝ) / 5 =
      2 * Real.pi * ((2 * e₁ - e₂).val : ℝ) / 5 + ((m / 5 : ℤ) : ℝ) * (2 * Real.pi) by
      calc 2 * (2 * Real.pi * (e₁.val : ℝ) / 5) - 2 * Real.pi * (e₂.val : ℝ) / 5
          = 2 * Real.pi * (m : ℝ) / 5 := by rw [hm_eq]; ring
        _ = 2 * Real.pi * (((2 * e₁ - e₂).val : ℝ) + 5 * ((m / 5 : ℤ) : ℝ)) / 5 := by rw [hmcast]
        _ = 2 * Real.pi * ((2 * e₁ - e₂).val : ℝ) / 5 + ((m / 5 : ℤ) : ℝ) * (2 * Real.pi) := by
              ring,
    unitVec_add_int_mul_two_pi]

/-- Affine reflection across the line containing edge `e` of `pentP`. -/
noncomputable def wallReflect (e : Fin 5) (x : E2) : E2 :=
  pentP e + wallReflectLin e (x - pentP e)

/-- `wallReflect e` is an involution on `E2`. -/
theorem wallReflect_involutive (e : Fin 5) (x : E2) : wallReflect e (wallReflect e x) = x := by
  rw [wallReflect, wallReflect, add_sub_cancel_left, wallReflectLin_involutive, add_sub_cancel]

/-- Difference of two points reflected across wall `e`. -/
theorem wallReflect_sub (e : Fin 5) (x y : E2) :
    wallReflect e x - wallReflect e y = wallReflectLin e (x - y) := by
  simp only [wallReflect, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

/-- Action of `wallReflect e` on a translated point `x + v`. -/
theorem wallReflect_add_vec (e : Fin 5) (x v : E2) :
    wallReflect e (x + v) = wallReflect e x + wallReflectLin e v := by
  rw [wallReflect, wallReflect, show x + v - pentP e = (x - pentP e) + v by abel, map_add]
  abel

/-- `wallReflect e` fixes vertex `e` of `pentP`. -/
@[simp] theorem wallReflect_pentP (e : Fin 5) : wallReflect e (pentP e) = pentP e := by
  rw [wallReflect, sub_self, map_zero, add_zero]

/-- `wallReflect e` fixes every point on the affine line of edge `e` of `pentP`. -/
theorem wallReflect_edgePath (e : Fin 5) (s : ℝ) :
    wallReflect e (pentP.edgePath ℝ e s) = pentP.edgePath ℝ e s := by
  have hedge : pentP (finRotate 5 e) - pentP e = pentP.edgeVec e := rfl
  have hne : pentP.edgeVec e ≠ 0 := fun h0 ↦ by
    have h1 := norm_pentP_edgeVec e
    rw [h0, norm_zero] at h1
    exact (zero_ne_one : (0 : ℝ) ≠ 1) h1
  simp only [wallReflect, Polygon.edgePath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_right, map_smul, wallReflectLin_apply, hedge, reflectAcrossVec_self hne]
  abel

/-- `wallReflect e` fixes the next vertex `finRotate 5 e` of `pentP`. -/
theorem wallReflect_pentP_next (e : Fin 5) :
    wallReflect e (pentP (finRotate 5 e)) = pentP (finRotate 5 e) := by
  have h := wallReflect_edgePath e 1
  simpa only [Polygon.edgePath, AffineMap.lineMap_apply_one] using h

/-- Reflection of the sheared left pentagon `P_L = (1, 1) - P_R` across wall `4` (`BC`) equals
coordinate swap on `P_R`: `wallReflect 4 (T (1 - x, 1 - y)) = T (y, x)`. -/
theorem wallReflect_four_pointReflect (p : ℝ × ℝ) :
    wallReflect 4 (shearedToEuclidean (1 - p.1, 1 - p.2)) = shearedToEuclidean (p.2, p.1) := by
  have hcos1 := cos_pi_div_five_eq_goldenRatio
  have hsin1sq := sin_pi_div_five_sq
  have hphi2 := Real.goldenRatio_sq
  have hc8 : Real.cos (2 * (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5)) = -Real.goldenRatio / 2 := by
    rw [show 2 * (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5) = (Real.pi / 5 + Real.pi) + 2 * Real.pi by
        simp; ring, Real.cos_add_two_pi, Real.cos_add_pi, hcos1]; ring
  have hs8 : Real.sin (2 * (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5)) = -Real.sin (Real.pi / 5) := by
    rw [show 2 * (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5) = (Real.pi / 5 + Real.pi) + 2 * Real.pi by
        simp; ring, Real.sin_add_two_pi, Real.sin_add_pi]
  rw [wallReflect, wallReflectLin_apply, pentP_edgeVec 4, reflectAcrossVec_unitVec_coords,
    ← shearedToEuclidean_shearedVert 4]
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.sub_apply, vec2_zero, shearedToEuclidean_apply_zero,
      shearedToEuclidean_apply_one, shearedVert, hc8, hs8, hcos1]
    linear_combination p.2 * Real.goldenRatio * hsin1sq + p.2 * Real.goldenRatio / 4 * hphi2
  · simp only [PiLp.add_apply, PiLp.sub_apply, vec2_one, shearedToEuclidean_apply_zero,
      shearedToEuclidean_apply_one, shearedVert, hc8, hs8, hcos1]
    nlinarith [hphi2, hsin1sq]

private lemma wallReflect_two_F :
    wallReflect 2 (shearedToEuclidean (1, Real.goldenRatio)) = pentP 1 := by
  have hcos1 := cos_pi_div_five_eq_goldenRatio
  have hcos2 := cos_two_pi_div_five_eq_goldenRatio
  have hsin1sq := sin_pi_div_five_sq
  have hsin2 := sin_two_pi_div_five_eq
  have hphi2 := Real.goldenRatio_sq
  have hc : Real.cos (2 * (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5)) = (Real.goldenRatio - 1) / 2 := by
    rw [show 2 * (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5) = 2 * Real.pi - 2 * Real.pi / 5 by
        simp; ring, Real.cos_two_pi_sub, hcos2]
  have hs : Real.sin (2 * (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5)) =
      -Real.goldenRatio * Real.sin (Real.pi / 5) := by
    rw [show 2 * (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5) = 2 * Real.pi - 2 * Real.pi / 5 by
        simp; ring, Real.sin_two_pi_sub, hsin2]; ring
  rw [wallReflect, wallReflectLin_apply, pentP_edgeVec 2, reflectAcrossVec_unitVec_coords,
    ← shearedToEuclidean_shearedVert 2, ← shearedToEuclidean_shearedVert 1]
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.sub_apply, vec2_zero, shearedToEuclidean_apply_zero,
      shearedToEuclidean_apply_one, shearedVert, hc, hs, hcos1]
    linear_combination (Real.goldenRatio ^ 2 - Real.goldenRatio ^ 3) * hsin1sq +
      (Real.goldenRatio ^ 2 / 2 - Real.goldenRatio) * hphi2
  · simp only [PiLp.add_apply, PiLp.sub_apply, vec2_one, shearedToEuclidean_apply_zero,
      shearedToEuclidean_apply_one, shearedVert, hc, hs, hcos1]
    linear_combination
      -Real.sin (Real.pi / 5) * (Real.goldenRatio ^ 2 + Real.goldenRatio) / 2 * hphi2

private lemma wallReflect_one_G :
    wallReflect 1 (shearedToEuclidean (Real.goldenRatio, 1)) = pentP 3 := by
  have hcos1 := cos_pi_div_five_eq_goldenRatio
  have hsin1sq := sin_pi_div_five_sq
  have hphi2 := Real.goldenRatio_sq
  have hc : Real.cos (2 * (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5)) = -Real.goldenRatio / 2 := by
    rw [show 2 * (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5) = Real.pi - Real.pi / 5 by simp; ring,
      Real.cos_pi_sub, hcos1]; ring
  have hs : Real.sin (2 * (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5)) = Real.sin (Real.pi / 5) := by
    rw [show 2 * (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5) = Real.pi - Real.pi / 5 by simp; ring,
      Real.sin_pi_sub]
  rw [wallReflect, wallReflectLin_apply, pentP_edgeVec 1, reflectAcrossVec_unitVec_coords,
    ← shearedToEuclidean_shearedVert 1, ← shearedToEuclidean_shearedVert 3]
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.sub_apply, vec2_zero, shearedToEuclidean_apply_zero,
      shearedToEuclidean_apply_one, shearedVert, hc, hs, hcos1]
    nlinarith [hphi2, hsin1sq]
  · simp only [PiLp.add_apply, PiLp.sub_apply, vec2_one, shearedToEuclidean_apply_zero,
      shearedToEuclidean_apply_one, shearedVert, hc, hs, hcos1]
    nlinarith [hphi2, hsin1sq]

private lemma folding_of_endpoint (e₁ e₂ : Fin 5) (sh : ℝ × ℝ) (k : ZMod 5)
    (hk : shiftEdge e₂ k = 2 * e₁ - e₂)
    (h0 : wallReflect e₁ (shearedToEuclidean (shearedVert e₂ + sh)) = pentP (shiftEdge e₂ k))
    (s : ℝ) :
    wallReflect e₁ (shearedToEuclidean (shearedEdgePoint e₂ s + sh)) =
      centRot k (pentP.edgePath ℝ e₂ s) := by
  have hpt : shearedEdgePoint e₂ s + sh =
      (shearedVert e₂ + sh) + s • (shearedVert (finRotate 5 e₂) - shearedVert e₂) := by
    ext <;> simp [shearedEdgePoint] <;> ring
  have hedge : pentP (finRotate 5 e₂) - pentP e₂ = pentP.edgeVec e₂ := rfl
  rw [hpt, map_add, map_smul, map_sub, shearedToEuclidean_shearedVert,
    shearedToEuclidean_shearedVert, hedge, wallReflect_add_vec, map_smul, h0,
    wallReflectLin_edgeVec, ← hk, centRot_edgePath, Polygon.edgePath, AffineMap.lineMap_apply,
    ← Polygon.edgeVec_def, vadd_eq_add, add_comm]

/-- Folding identity for excursion type `a` (`EF`, `EA = 2 → AB = 3`, shift `(1, 0)`,
rotation `k = -2 ≡ 3 mod 5`). -/
theorem wallReflect_folding_EF (s : ℝ) :
    wallReflect 2 (shearedToEuclidean (shearedEdgePoint 3 s + (1, 0))) =
      centRot (-2) (pentP.edgePath ℝ 3 s) := by
  refine folding_of_endpoint 2 3 (1, 0) (-2) (by decide) ?_ s
  rw [show shearedVert 3 + (1, 0) = (1, Real.goldenRatio) by ext <;> simp [shearedVert],
    show shiftEdge 3 (-2) = 1 by decide]
  exact wallReflect_two_F

/-- Folding identity for excursion type `b` (`DG`, `DE = 1 → BC = 4`, shift `(φ, 0)`,
rotation `k = -1 ≡ 4 mod 5`). -/
theorem wallReflect_folding_DG (s : ℝ) :
    wallReflect 1 (shearedToEuclidean (shearedEdgePoint 4 s + (Real.goldenRatio, 0))) =
      centRot (-1) (pentP.edgePath ℝ 4 s) := by
  refine folding_of_endpoint 1 4 (Real.goldenRatio, 0) (-1) (by decide) ?_ s
  rw [show shearedVert 4 + (Real.goldenRatio, 0) = (Real.goldenRatio, 1) by
      ext <;> simp [shearedVert], show shiftEdge 4 (-1) = 3 by decide]
  exact wallReflect_one_G

/-- Folding identity for excursion type `c` (`EG`, `DE = 1 → CD = 0`, shift `(0, 1)`,
rotation `k = 2 mod 5`). -/
theorem wallReflect_folding_EG (s : ℝ) :
    wallReflect 1 (shearedToEuclidean (shearedEdgePoint 0 s + (0, 1))) =
      centRot 2 (pentP.edgePath ℝ 0 s) := by
  refine folding_of_endpoint 1 0 (0, 1) 2 (by decide) ?_ s
  rw [show shearedVert 0 + (0, 1) = shearedVert 2 by ext <;> simp [shearedVert],
    shearedToEuclidean_shearedVert 2, show shiftEdge 0 2 = 2 by decide]
  exact wallReflect_pentP_next 1

/-- Folding identity for excursion type `d` (`AF`, `EA = 2 → BC = 4`, shift `(0, φ)`,
rotation `k = 1 mod 5`). -/
theorem wallReflect_folding_AF (s : ℝ) :
    wallReflect 2 (shearedToEuclidean (shearedEdgePoint 4 s + (0, Real.goldenRatio))) =
      centRot 1 (pentP.edgePath ℝ 4 s) := by
  have hpt : shearedEdgePoint 4 s + (0, Real.goldenRatio) =
      (1, Real.goldenRatio) + (s - 1) • (shearedVert (finRotate 5 4) - shearedVert 4) := by
    rw [shearedEdgePoint, finRotate_five_four]
    ext <;> simp [shearedVert]; ring
  have hedge : pentP (finRotate 5 4) - pentP 4 = pentP.edgeVec 4 := rfl
  rw [hpt, map_add, map_smul, map_sub, shearedToEuclidean_shearedVert,
    shearedToEuclidean_shearedVert, hedge, wallReflect_add_vec, map_smul, wallReflect_two_F,
    wallReflectLin_edgeVec, show (2 * (2 : Fin 5) - 4) = 0 by decide, centRot_edgePath,
    show shiftEdge 4 1 = 0 by decide, Polygon.edgePath, AffineMap.lineMap_apply,
    ← Polygon.edgeVec_def, vadd_eq_add]
  have hv : pentP 1 = pentP 0 + pentP.edgeVec 0 := by
    rw [Polygon.edgeVec_def, vsub_eq_sub, finRotate_five_zero]; abel
  rw [hv, sub_smul, one_smul]; abel

/-- Displacement of a folded `P_L` excursion segment rotated by `r : ZMod 5`: whenever
`shearedEdgePoint e₂ s₂ + sh = shearedEdgePoint e₁ s₁ + t • v` and the folding identity holds with
rotation `k`, the folded segment connects `centRot r (pentP.edgePath ℝ e₁ s₁)` to
`centRot (r + k) (pentP.edgePath ℝ e₂ s₂)` with exact displacement
`t • wallReflectLin (shiftEdge e₁ r) (rotZ5 r (shearedToEuclidean v))`. -/
theorem folding_segment_sub {e₁ e₂ : Fin 5} {sh v : ℝ × ℝ} {k r : ZMod 5} {s₁ s₂ t : ℝ}
    (hfold : wallReflect e₁ (shearedToEuclidean (shearedEdgePoint e₂ s₂ + sh)) =
      centRot k (pentP.edgePath ℝ e₂ s₂))
    (hline : shearedEdgePoint e₂ s₂ + sh = shearedEdgePoint e₁ s₁ + t • v) :
    centRot (r + k) (pentP.edgePath ℝ e₂ s₂) - centRot r (pentP.edgePath ℝ e₁ s₁) =
      t • wallReflectLin (shiftEdge e₁ r) (rotZ5 r (shearedToEuclidean v)) := by
  rw [centRot_add, centRot_sub, ← hfold, ← wallReflect_edgePath e₁ s₁,
    ← shearedToEuclidean_shearedEdgePoint e₁ s₁, wallReflect_sub, ← map_sub, hline,
    add_sub_cancel_left, map_smul, map_smul, map_smul, rotZ5_wallReflectLin]

/-- Second reflection law at the re-entry wall `shiftEdge e₂ (r + k)`: reflecting the `P_L`
excursion direction across wall `shiftEdge e₂ (r + k)` restores the `P_R` direction rotated by
`r + k`, provided `k = 2 * (e₁ - e₂)` in `ZMod 5`. -/
theorem folding_next_reflection {e₁ e₂ : Fin 5} {k r : ZMod 5}
    (hk : k = 2 * ((e₁.val : ZMod 5) - (e₂.val : ZMod 5))) (w : E2) :
    wallReflectLin (shiftEdge e₂ (r + k)) (wallReflectLin (shiftEdge e₁ r) (rotZ5 r w)) =
      rotZ5 (r + k) w := by
  rw [wallReflectLin_comp_eq_rotZ5, ← rotZ5_add]
  congr 1
  have hstep : 2 * (((shiftEdge e₂ (r + k)).val : ZMod 5) - ((shiftEdge e₁ r).val : ZMod 5)) =
      k := by
    rw [hk]
    fin_cases e₁ <;> fin_cases e₂ <;> fin_cases r <;> decide
  rw [hstep, add_comm]

end Papers.arxiv_2409_10682
