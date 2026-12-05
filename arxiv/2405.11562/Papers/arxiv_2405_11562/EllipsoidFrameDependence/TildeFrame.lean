module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.BochnerDecomposition.DivFree
public import Papers.arxiv_2405_11562.EllipsoidFrames

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# First Frame `E` Operator and Second Adapted Frame on the Biaxial Ellipsoid

Formalization (in Lean under standard Lean axioms) of the operator `E` in the first adapted frame
`ellipsoidAdaptedFrame` (`laplace.tex`, lines 971–975) together with the construction, spherical
coordinate pushforward, surface agreement `{\tilde b}^j|_M = b^j|_M`, smoothness, and adapted
frame bundle `ellipsoidTildeAdaptedFrame` for the second adapted frame (`laplace.tex`, lines
978–990) of Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"*
(`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.ellipsoidAdaptedFrame_gamma2_eq_zero`,
  `Papers.arxiv_2405_11562.ellipsoidAdaptedFrame_mvfderiv_gamma2_eq_zero`,
  `Papers.arxiv_2405_11562.ellipsoidAdaptedFrame_inner_X₃_w_eq_zero`,
  `Papers.arxiv_2405_11562.ellipsoidAdaptedFrame_E_op_eq`,
  `Papers.arxiv_2405_11562.ellipsoidAdaptedFrame_E_op_entries`: `E` in `ellipsoidAdaptedFrame`.
- `Papers.arxiv_2405_11562.ellipsoidMu0`, `Papers.arxiv_2405_11562.ellipsoidMu1`,
  `Papers.arxiv_2405_11562.ellipsoidTildeCoordFrame`,
  `Papers.arxiv_2405_11562.ellipsoidTildeRotCart`,
  `Papers.arxiv_2405_11562.ellipsoidTildeRotSph`,
  `Papers.arxiv_2405_11562.ellipsoidTildeFrameB`,
  `Papers.arxiv_2405_11562.ellipsoidTildeAdaptedFrame`: second adapted orthonormal frame
  `\tilde b^j` on `ellipsoidOpenU₀`, agreeing with `ellipsoidFrameB` along `Ellipsoid`.

## Source correspondence

- `laplace.tex`, Section 5 (lines 970–990).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. First Adapted Frame `E` Formula (`laplace.tex`, lines 971–975) -/

section FirstFrameE

/-- On `ellipsoidOpenU₀`, `γ₃` vanishes identically for `ellipsoidAdaptedFrame ha`. -/
theorem ellipsoidAdaptedFrame_gamma2_eq_zero {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) : (ellipsoidAdaptedFrame ha).gamma 2 x = 0 := by
  rw [AdaptedOrthonormalFrameOn.gamma_def, ellipsoid_omega_zero_one ha hx,
    ContinuousAlternatingMap.smul_apply, (ellipsoidAdaptedFrame ha).theta_apply_b hx 0 2]; simp

/-- Along `b^3`, the normal derivative `b^3(γ₃)` vanishes on `ellipsoidOpenU₀`. -/
theorem ellipsoidAdaptedFrame_mvfderiv_gamma2_eq_zero {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    mvfderiv 𝓘(ℝ, EllipsoidAmbient) ((ellipsoidAdaptedFrame ha).gamma 2) x
        ((ellipsoidAdaptedFrame ha).b 2 x) = 0 := by
  have hev : (ellipsoidAdaptedFrame ha).gamma 2 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_ellipsoidOpenU₀.mem_nhds hx] with y hy
    exact ellipsoidAdaptedFrame_gamma2_eq_zero ha hy
  rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]

/-- For `ellipsoidAdaptedFrame ha`, `⟪X₃_tan, w⟫ = 0` along `M`. -/
theorem ellipsoidAdaptedFrame_inner_X₃_w_eq_zero {a : ℝ} (ha : 0 < a)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    inner ℝ (F.X₃_tan p) (F.w_vec p) = 0 := by
  intro F p; have hp := ellipsoidSphericalChart_mem_openU ha hz
  obtain ⟨_, _, _, _, _, _, _, hγ₁, _, hα₀, _⟩ := ellipsoid_frameCoeffs_sphericalChart ha hz
  have hb (i j : Fin 2) : inner ℝ (F.bz i p) (F.bz j p) = if i = j then 1 else 0 := by
    simpa using F.bz_inner hp i j
  rw [AdaptedOrthonormalFrameOn.X₃_tan_def, AdaptedOrthonormalFrameOn.w_vec_def, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hb 0 0, hb 0 1, hb 1 0, hb 1 1, hα₀, hγ₁]
  simp only [↓reduceIte, Fin.reduceEq]; ring

/-- Explicit formula for `E` in the first frame (`laplace.tex`, line 974):
`E = ((1 - a^2)^2 sin^2(2 z₂) / (4 λ^6)) θ_z^2 ⊗ θ_z^2`. -/
theorem ellipsoidAdaptedFrame_E_op_eq {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) (v : TangentSpace (𝓡 2) (ellipsoidSphericalChart ha z)) :
    let F := ellipsoidAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    F.E_op p v = (((1 - a ^ 2) ^ 2 * Real.sin (2 * z 1) ^ 2) /
      (4 * ellipsoidLambda a (z 1) ^ 6)) • (F.thetaz 1 p ![v] • F.bz 1 p) := by
  intro F p; have hx := (mem_ellipsoidOpenU_iff ha p).mp (ellipsoidSphericalChart_mem_openU ha hz)
  obtain ⟨_, _, _, _, _, _, _, _, hγ₂, hα₀, hα₁⟩ := ellipsoid_frameCoeffs_sphericalChart ha hz
  have hX₃ : F.X₃_tan p =
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * ellipsoidLambda a (z 1) ^ 3)) • F.bz 1 p := by
    rw [AdaptedOrthonormalFrameOn.X₃_tan_def, show F.alpha 0 (ellipsoidCoe p) = 0 from hα₀,
      show F.alpha 1 (ellipsoidCoe p) =
        (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * ellipsoidLambda a (z 1) ^ 3) from hα₁,
      zero_smul, zero_add]
  rw [F.E_op_explicit_eq p v, ellipsoidAdaptedFrame_mvfderiv_gamma2_eq_zero ha hx,
    show F.gamma 2 (ellipsoidCoe p) = 0 from hγ₂,
    ellipsoidAdaptedFrame_inner_X₃_w_eq_zero ha hz, hX₃]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
    mul_zero, add_zero, F.thetaz_apply, Matrix.cons_val_zero, real_inner_smul_left, smul_smul]
  refine congrArg (· • F.bz 1 p) ?_; ring

/-- Matrix entries of `E` in the first frame basis `{b_z^1, b_z^2}`. -/
theorem ellipsoidAdaptedFrame_E_op_entries {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidAdaptedFrame ha; let p := ellipsoidSphericalChart ha z
    inner ℝ (F.bz 0 p) (F.E_op p (F.bz 0 p)) = 0 ∧
      inner ℝ (F.bz 0 p) (F.E_op p (F.bz 1 p)) = 0 ∧
      inner ℝ (F.bz 1 p) (F.E_op p (F.bz 0 p)) = 0 ∧
      inner ℝ (F.bz 1 p) (F.E_op p (F.bz 1 p)) =
        ((1 - a ^ 2) ^ 2 * Real.sin (2 * z 1) ^ 2) / (4 * ellipsoidLambda a (z 1) ^ 6) := by
  intro F p; dsimp only [F, p]; have hp := ellipsoidSphericalChart_mem_openU ha hz
  have hb (i j : Fin 2) : inner ℝ ((ellipsoidAdaptedFrame ha).bz i (ellipsoidSphericalChart ha z))
      ((ellipsoidAdaptedFrame ha).bz j (ellipsoidSphericalChart ha z)) =
      if i = j then 1 else 0 := by simpa using (ellipsoidAdaptedFrame ha).bz_inner hp i j
  rw [ellipsoidAdaptedFrame_E_op_eq ha hz ((ellipsoidAdaptedFrame ha).bz 0 _),
    ellipsoidAdaptedFrame_E_op_eq ha hz ((ellipsoidAdaptedFrame ha).bz 1 _)]
  simp only [AdaptedOrthonormalFrameOn.thetaz_apply, Matrix.cons_val_zero, hb 0 1, hb 1 0, hb 1 1,
    ↓reduceIte, Fin.reduceEq, zero_smul, smul_zero, one_smul, inner_zero_right,
    real_inner_smul_right, mul_zero, mul_one, true_and]

end FirstFrameE

/-! ### 2. Second Adapted Orthonormal Frame `\tilde b^1, \tilde b^2, \tilde b^3` -/

section SecondFrame

private abbrev pProj (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

private lemma ellipsoidRN_pos {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    0 < (x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2 ∧
      0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := by
  rw [mem_ellipsoidOpenU₀_iff] at hx; refine ⟨?_, add_pos_of_pos_of_nonneg hx (by positivity)⟩
  nlinarith [div_pos hx (sq_pos_of_pos ha), sq_nonneg (x 2),
    show (x 0 / a) ^ 2 + (x 1 / a) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / a ^ 2 by ring]

/-- Spherical coefficient `μ₀(y) = (y₃ - 1)² \hat λ(y₂)² + a² y₃² sin²(y₂)` (`laplace.tex`). -/
def ellipsoidMu0 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (y 2 - 1) ^ 2 * ellipsoidHatLambda a (y 1) ^ 2 + a ^ 2 * y 2 ^ 2 * Real.sin (y 1) ^ 2

/-- Spherical coefficient `μ₁(y) = (y₃ - 1)² + y₃² λ(y₂)² sin²(y₂)` (`laplace.tex`). -/
def ellipsoidMu1 (a : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (y 2 - 1) ^ 2 + y 2 ^ 2 * ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) ^ 2

theorem ellipsoidMu0_def (a : ℝ) (y : Fin 3 → ℝ) : ellipsoidMu0 a y =
    (y 2 - 1) ^ 2 * ellipsoidHatLambda a (y 1) ^ 2 + a ^ 2 * y 2 ^ 2 * Real.sin (y 1) ^ 2 := (rfl)

theorem ellipsoidMu1_def (a : ℝ) (y : Fin 3 → ℝ) : ellipsoidMu1 a y =
    (y 2 - 1) ^ 2 + y 2 ^ 2 * ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) ^ 2 := (rfl)

theorem ellipsoidMu0_pos {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ} (hy₃ : 0 < y 2)
    (hy₂ : 0 < Real.sin (y 1)) : 0 < ellipsoidMu0 a y :=
  add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem ellipsoidMu1_pos {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ} (hy₃ : 0 < y 2)
    (hy₂ : 0 < Real.sin (y 1)) : 0 < ellipsoidMu1 a y := by
  have := ellipsoidLambda_pos ha (y 1); rw [ellipsoidMu1_def]; positivity

/-- Coordinate vectors of `\tilde b^1, \tilde b^2, \tilde b^3` in `y`-space (`laplace.tex`). -/
def ellipsoidTildeCoordFrame (a : ℝ) (y : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) :=
  let s0 := Real.sqrt (ellipsoidMu0 a y); let s1 := Real.sqrt (ellipsoidMu1 a y); let t := y 2 - 1
  ![(1 / s0) • Pi.single 0 1 + (t / s0) • Pi.single 2 1,
    ((1 - a ^ 2) * t * Real.sin (2 * y 1) / (2 * a * s0 * s1)) • Pi.single 0 1 +
      (s0 / (a * y 2 * s1)) • Pi.single 1 1 +
      ((1 - a ^ 2) * t ^ 2 * Real.sin (2 * y 1) / (2 * a * s0 * s1)) • Pi.single 2 1,
    (-t / (a * y 2 * Real.sin (y 1) * s1)) • Pi.single 0 1 +
      ((1 - a ^ 2) * Real.sin (2 * y 1) * Real.sin (y 1) / (2 * a * s1)) • Pi.single 1 1 +
      (y 2 * ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) / (a * s1)) • Pi.single 2 1]

theorem ellipsoidTildeCoordFrame_def (a : ℝ) (y : Fin 3 → ℝ) : ellipsoidTildeCoordFrame a y =
    let s0 := Real.sqrt (ellipsoidMu0 a y); let s1 := Real.sqrt (ellipsoidMu1 a y); let t := y 2 - 1
    ![(1 / s0) • Pi.single 0 1 + (t / s0) • Pi.single 2 1,
      ((1 - a ^ 2) * t * Real.sin (2 * y 1) / (2 * a * s0 * s1)) • Pi.single 0 1 +
        (s0 / (a * y 2 * s1)) • Pi.single 1 1 +
        ((1 - a ^ 2) * t ^ 2 * Real.sin (2 * y 1) / (2 * a * s0 * s1)) • Pi.single 2 1,
      (-t / (a * y 2 * Real.sin (y 1) * s1)) • Pi.single 0 1 +
        ((1 - a ^ 2) * Real.sin (2 * y 1) * Real.sin (y 1) / (2 * a * s1)) • Pi.single 1 1 +
        (y 2 * ellipsoidLambda a (y 1) ^ 2 * Real.sin (y 1) / (a * s1)) • Pi.single 2 1] := (rfl)

/-- Cartesian counterpart of `μ₀` on `ellipsoidOpenU₀`. -/
def ellipsoidMu0Cart (a : ℝ) (x : EllipsoidAmbient) : ℝ :=
  let r2 := x 0 ^ 2 + x 1 ^ 2; let R := Real.sqrt ((x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2)
  (R - 1) ^ 2 * (r2 + x 2 ^ 2) / R ^ 2 + r2

/-- Cartesian counterpart of `μ₁` on `ellipsoidOpenU₀`. -/
def ellipsoidMu1Cart (a : ℝ) (x : EllipsoidAmbient) : ℝ :=
  let r2 := x 0 ^ 2 + x 1 ^ 2; let R2 := (x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2
  (Real.sqrt R2 - 1) ^ 2 + (r2 + a ^ 4 * x 2 ^ 2) * r2 / (a ^ 4 * R2)

theorem ellipsoidMu0Cart_pos {x : EllipsoidAmbient} (a : ℝ) (hx : x ∈ ellipsoidOpenU₀) :
    0 < ellipsoidMu0Cart a x := by
  rw [mem_ellipsoidOpenU₀_iff] at hx; exact add_pos_of_nonneg_of_pos (by positivity) hx

theorem ellipsoidMu1Cart_pos {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) : 0 < ellipsoidMu1Cart a x := by
  obtain ⟨hR2, hN2⟩ := ellipsoidRN_pos ha hx; rw [mem_ellipsoidOpenU₀_iff] at hx
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (div_pos (mul_pos hN2 hx) (mul_pos (pow_pos ha 4) hR2))

private def tildeRotMat (a x2 r R N s0 s1 : ℝ) (i k : Fin 3) : ℝ :=
  let t := R - 1
  match i, k with
  | 0, 0 => r / s0 | 0, 1 => -(1 - a ^ 2) * t * r * x2 / (R * N * s0)
  | 0, 2 => a ^ 2 * R * t / (N * s0)
  | 1, 0 => (1 - a ^ 2) * t * r ^ 2 * x2 / (a ^ 2 * R ^ 2 * (s0 * s1))
  | 1, 1 => a ^ 2 * R * s1 / (N * s0)
  | 1, 2 => (1 - a ^ 2) * t ^ 2 * r * x2 / (R * N * (s0 * s1))
  | 2, 0 => -t / s1 | 2, 1 => 0 | 2, 2 => N * r / (a ^ 2 * R * s1)

private lemma tildeRotMat_orthonormal {a x2 r R N s0 s1 : ℝ}
    (ha : a ≠ 0) (hR : R ≠ 0) (hN : N ≠ 0) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0)
    (hrel : a ^ 2 * R ^ 2 = r ^ 2 + a ^ 2 * x2 ^ 2) (hN2 : N ^ 2 = r ^ 2 + a ^ 4 * x2 ^ 2)
    (hs0_2 : s0 ^ 2 = ((R - 1) ^ 2 * (r ^ 2 + x2 ^ 2) + R ^ 2 * r ^ 2) / R ^ 2)
    (hs1_2 : s1 ^ 2 = (a ^ 4 * R ^ 2 * (R - 1) ^ 2 + N ^ 2 * r ^ 2) / (a ^ 4 * R ^ 2))
    (i j : Fin 3) :
    (∑ k : Fin 3, tildeRotMat a x2 r R N s0 s1 i k * tildeRotMat a x2 r R N s0 s1 j k) =
      if i = j then 1 else 0 := by
  have hid : (1 - a ^ 2) ^ 2 * r ^ 2 * x2 ^ 2 + a ^ 4 * R ^ 4 = N ^ 2 * (r ^ 2 + x2 ^ 2) := by
    rw [show a ^ 4 * R ^ 4 = (a ^ 2 * R ^ 2) ^ 2 by ring, hrel, hN2]; ring
  have hs1_4 : s1 ^ 4 = (s1 ^ 2) ^ 2 := by ring
  rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
    dsimp only [tildeRotMat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [↓reduceIte, Fin.reduceEq]
  · field_simp [hR, hN, hs0]; rw [hs0_2]; field_simp [hR]; linear_combination (R - 1) ^ 2 * hid
  · field_simp [ha, hR, hN, hs0, hs1]; rw [hs1_2]; field_simp [ha, hR]; ring
  · field_simp [ha, hR, hN, hs0, hs1]; ring
  · field_simp [ha, hR, hN, hs0, hs1]; rw [hs1_2]; field_simp [ha, hR]; ring
  · field_simp [ha, hR, hN, hs0, hs1]; rw [hs1_4, hs0_2, hs1_2]; field_simp [ha, hR]
    linear_combination (R - 1) ^ 2 * (a ^ 4 * R ^ 2 * (R - 1) ^ 2 + N ^ 2 * r ^ 2) * hid
  · field_simp [ha, hR, hN, hs0, hs1]; ring
  · field_simp [ha, hR, hN, hs0, hs1]; ring
  · field_simp [ha, hR, hs0, hs1]; ring
  · field_simp [ha, hR, hs1]; rw [hs1_2]; field_simp [ha, hR]; ring

/-- Cartesian gauge rotation matrix relating `\tilde b^i` to `ellipsoidFrameB`. -/
def ellipsoidTildeRotCart (a : ℝ) (x : EllipsoidAmbient) (i k : Fin 3) : ℝ :=
  tildeRotMat a (x 2) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
    (Real.sqrt ((x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2))
    (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2))
    (Real.sqrt (ellipsoidMu0Cart a x)) (Real.sqrt (ellipsoidMu1Cart a x)) i k

/-- Second adapted orthonormal frame `{\tilde b^1, \tilde b^2, \tilde b^3}` on
`ellipsoidOpenU₀`. -/
def ellipsoidTildeFrameB (a : ℝ) (x : EllipsoidAmbient) (i : Fin 3) : EllipsoidAmbient :=
  ∑ k : Fin 3, ellipsoidTildeRotCart a x i k • ellipsoidFrameB a x k

theorem ellipsoidTildeFrameB_def (a : ℝ) (x : EllipsoidAmbient) (i : Fin 3) :
    ellipsoidTildeFrameB a x i =
      ∑ k : Fin 3, ellipsoidTildeRotCart a x i k • ellipsoidFrameB a x k := (rfl)

private lemma ellipsoidTildeRotCart_orthonormal {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) (i j : Fin 3) :
    (∑ k : Fin 3, ellipsoidTildeRotCart a x i k * ellipsoidTildeRotCart a x j k) =
      if i = j then 1 else 0 := by
  obtain ⟨hR2, hN2⟩ := ellipsoidRN_pos ha hx; have hx0 := hx; rw [mem_ellipsoidOpenU₀_iff] at hx
  have hmu0 := ellipsoidMu0Cart_pos a hx0; have hmu1 := ellipsoidMu1Cart_pos ha hx0
  set r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  set R := Real.sqrt ((x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2)
  set N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
  set s0 := Real.sqrt (ellipsoidMu0Cart a x); set s1 := Real.sqrt (ellipsoidMu1Cart a x)
  have hR_ne' : R ≠ 0 := (Real.sqrt_pos_of_pos hR2).ne'
  have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hx.le
  have hR_sq : R ^ 2 = (x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2 := Real.sq_sqrt hR2.le
  have hN_sq : N ^ 2 = r ^ 2 + a ^ 4 * x 2 ^ 2 := by rw [Real.sq_sqrt hN2.le, hr_sq]
  have hrel : a ^ 2 * R ^ 2 = r ^ 2 + a ^ 2 * x 2 ^ 2 := by rw [hR_sq, hr_sq]; field_simp [ha.ne']
  have hR_def : Real.sqrt ((x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2) = R := rfl
  have hs0_2 : s0 ^ 2 = ((R - 1) ^ 2 * (r ^ 2 + x 2 ^ 2) + R ^ 2 * r ^ 2) / R ^ 2 := by
    rw [Real.sq_sqrt hmu0.le, ellipsoidMu0Cart]; dsimp only; rw [hR_def, ← hr_sq]
    symm; rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR_ne')]
  have hs1_2 : s1 ^ 2 = (a ^ 4 * R ^ 2 * (R - 1) ^ 2 + N ^ 2 * r ^ 2) / (a ^ 4 * R ^ 2) := by
    rw [Real.sq_sqrt hmu1.le, ellipsoidMu1Cart]; dsimp only; rw [hR_def, ← hr_sq, ← hR_sq, ← hN_sq]
    symm; rw [add_div, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 4 ha.ne')
      (pow_ne_zero 2 hR_ne'))]
  exact tildeRotMat_orthonormal ha.ne' hR_ne' (Real.sqrt_pos_of_pos hN2).ne'
    (Real.sqrt_pos_of_pos hmu0).ne' (Real.sqrt_pos_of_pos hmu1).ne' hrel hN_sq hs0_2 hs1_2 i j

/-- Orthonormality of `ellipsoidTildeFrameB a x` at every `x ∈ ellipsoidOpenU₀`. -/
theorem orthonormal_ellipsoidTildeFrameB {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) : Orthonormal ℝ (ellipsoidTildeFrameB a x) := by
  have hb := orthonormal_iff_ite.mp (orthonormal_ellipsoidFrameB a hx)
  rw [orthonormal_iff_ite]; intro i j
  simp only [ellipsoidTildeFrameB_def, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  simpa only [mul_comm] using ellipsoidTildeRotCart_orthonormal ha hx i j

/-- Spherical expression of `ellipsoidTildeRotCart a (ψ y)` on `{y | 0 < y 2 ∧ 0 < sin (y 1)}`. -/
def ellipsoidTildeRotSph (a : ℝ) (y : Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  let s := Real.sin (y 1); let c := Real.cos (y 1); let lam := ellipsoidLambda a (y 1)
  let s0 := Real.sqrt (ellipsoidMu0 a y); let s1 := Real.sqrt (ellipsoidMu1 a y); let t := y 2 - 1
  match i, k with
  | 0, 0 => a * y 2 * s / s0 | 0, 1 => -(1 - a ^ 2) * t * s * c / (lam * s0)
  | 0, 2 => a * t / (lam * s0) | 1, 0 => (1 - a ^ 2) * y 2 * t * s ^ 2 * c / (s0 * s1)
  | 1, 1 => a * s1 / (lam * s0) | 1, 2 => (1 - a ^ 2) * t ^ 2 * s * c / (lam * (s0 * s1))
  | 2, 0 => -t / s1 | 2, 1 => 0 | 2, 2 => y 2 * lam * s / s1

theorem ellipsoidTildeRotSph_def (a : ℝ) (y : Fin 3 → ℝ) (i k : Fin 3) :
    ellipsoidTildeRotSph a y i k =
      let s := Real.sin (y 1); let c := Real.cos (y 1); let lam := ellipsoidLambda a (y 1)
      let s0 := Real.sqrt (ellipsoidMu0 a y); let s1 := Real.sqrt (ellipsoidMu1 a y)
      let t := y 2 - 1
      match i, k with
      | 0, 0 => a * y 2 * s / s0 | 0, 1 => -(1 - a ^ 2) * t * s * c / (lam * s0)
      | 0, 2 => a * t / (lam * s0) | 1, 0 => (1 - a ^ 2) * y 2 * t * s ^ 2 * c / (s0 * s1)
      | 1, 1 => a * s1 / (lam * s0) | 1, 2 => (1 - a ^ 2) * t ^ 2 * s * c / (lam * (s0 * s1))
      | 2, 0 => -t / s1 | 2, 1 => 0 | 2, 2 => y 2 * lam * s / s1 := (rfl)

theorem ellipsoidTildeRotCart_sphericalMap {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) (i k : Fin 3) :
    ellipsoidTildeRotCart a (ellipsoidSphericalMap a y) i k = ellipsoidTildeRotSph a y i k := by
  have ha_ne := ha.ne'; have hy₃_ne := hy₃.ne'; have hlam_pos := ellipsoidLambda_pos ha (y 1)
  have hs0_ne := (Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hy₃ hy₂)).ne'
  have hs1_ne := (Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy₃ hy₂)).ne'
  have hr2 : ellipsoidSphericalMap a y 0 ^ 2 + ellipsoidSphericalMap a y 1 ^ 2 =
      (a * y 2 * Real.sin (y 1)) ^ 2 := by
    simp only [ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one]
    linear_combination (a * y 2 * Real.sin (y 1)) ^ 2 * Real.cos_sq_add_sin_sq (y 0)
  have hR2 : (ellipsoidSphericalMap a y 0 / a) ^ 2 + (ellipsoidSphericalMap a y 1 / a) ^ 2 +
      ellipsoidSphericalMap a y 2 ^ 2 = y 2 ^ 2 := by
    have h1 : (ellipsoidSphericalMap a y 0 / a) ^ 2 + (ellipsoidSphericalMap a y 1 / a) ^ 2 +
        ellipsoidSphericalMap a y 2 ^ 2 = y 2 ^ 2 * Real.sin (y 1) ^ 2 *
          (Real.cos (y 0) ^ 2 + Real.sin (y 0) ^ 2) + y 2 ^ 2 * Real.cos (y 1) ^ 2 := by
      simp only [ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one,
        ellipsoidSphericalMap_apply_two]; field_simp [ha_ne]
    rw [h1, Real.cos_sq_add_sin_sq, mul_one, ← mul_add, add_comm (Real.sin _ ^ 2),
      Real.cos_sq_add_sin_sq, mul_one]
  have hr_eq : Real.sqrt (ellipsoidSphericalMap a y 0 ^ 2 + ellipsoidSphericalMap a y 1 ^ 2) =
      a * y 2 * Real.sin (y 1) := by rw [hr2, Real.sqrt_sq (by positivity)]
  have hR_eq : Real.sqrt ((ellipsoidSphericalMap a y 0 / a) ^ 2 +
      (ellipsoidSphericalMap a y 1 / a) ^ 2 + ellipsoidSphericalMap a y 2 ^ 2) = y 2 := by
    rw [hR2, Real.sqrt_sq hy₃.le]
  have hN2 : ellipsoidSphericalMap a y 0 ^ 2 + ellipsoidSphericalMap a y 1 ^ 2 +
      a ^ 4 * ellipsoidSphericalMap a y 2 ^ 2 = (a * y 2 * ellipsoidLambda a (y 1)) ^ 2 := by
    rw [hr2, ellipsoidSphericalMap_apply_two]
    linear_combination -(a * y 2) ^ 2 * ellipsoidLambda_sq a (y 1)
  have hN_eq : Real.sqrt (ellipsoidSphericalMap a y 0 ^ 2 + ellipsoidSphericalMap a y 1 ^ 2 +
      a ^ 4 * ellipsoidSphericalMap a y 2 ^ 2) = a * y 2 * ellipsoidLambda a (y 1) := by
    rw [hN2, Real.sqrt_sq (mul_nonneg (mul_nonneg ha.le hy₃.le) hlam_pos.le)]
  have hmu0 : ellipsoidMu0Cart a (ellipsoidSphericalMap a y) = ellipsoidMu0 a y := by
    dsimp only [ellipsoidMu0Cart]; rw [hR_eq, hr2, ellipsoidMu0_def, ellipsoidHatLambda_sq]
    simp only [ellipsoidSphericalMap_apply_two]; field_simp [hy₃_ne]
  have hmu1 : ellipsoidMu1Cart a (ellipsoidSphericalMap a y) = ellipsoidMu1 a y := by
    dsimp only [ellipsoidMu1Cart]; rw [hR_eq, hR2, hN2, hr2, ellipsoidMu1_def]
    field_simp [ha_ne, hy₃_ne]
  fin_cases i <;> fin_cases k <;>
    simp only [ellipsoidTildeRotCart, tildeRotMat, ellipsoidTildeRotSph_def, hmu0, hmu1, hr_eq,
      hR_eq, hN_eq] <;> change _ = _ <;> (try simp only [ellipsoidSphericalMap_apply_two]) <;>
    field_simp [ha_ne, hy₃_ne, hlam_pos.ne', hs0_ne, hs1_ne]

private lemma fderiv_ellipsoidSphericalMap_single {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    fderiv ℝ (ellipsoidSphericalMap a) y (Pi.single 0 1) =
        (a * y 2 * Real.sin (y 1)) • ellipsoidFrameB a (ellipsoidSphericalMap a y) 0 ∧
      fderiv ℝ (ellipsoidSphericalMap a) y (Pi.single 1 1) =
        (y 2 * ellipsoidLambda a (y 1)) • ellipsoidFrameB a (ellipsoidSphericalMap a y) 1 ∧
      fderiv ℝ (ellipsoidSphericalMap a) y (Pi.single 2 1) =
        -((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * ellipsoidLambda a (y 1))) •
          ellipsoidFrameB a (ellipsoidSphericalMap a y) 1 +
        (a / ellipsoidLambda a (y 1)) • ellipsoidFrameB a (ellipsoidSphericalMap a y) 2 := by
  have hc0 := (Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y (pProj 0).hasFDerivAt
  have hs0 := (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y (pProj 0).hasFDerivAt
  have hc1 := (Real.hasDerivAt_cos (y 1)).comp_hasFDerivAt y (pProj 1).hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y (pProj 1).hasFDerivAt
  let d0 := (-a * y 2 * Real.sin (y 0) * Real.sin (y 1)) • pProj 0 +
    (a * y 2 * Real.cos (y 0) * Real.cos (y 1)) • pProj 1 +
    (a * Real.cos (y 0) * Real.sin (y 1)) • pProj 2
  let d1 := (a * y 2 * Real.cos (y 0) * Real.sin (y 1)) • pProj 0 +
    (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) • pProj 1 +
    (a * Real.sin (y 0) * Real.sin (y 1)) • pProj 2
  let d2 := (-y 2 * Real.sin (y 1)) • pProj 1 + Real.cos (y 1) • pProj 2
  have h0 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ ellipsoidSphericalMap a z 0) d0 y := by
    rw [show (fun z ↦ ellipsoidSphericalMap a z 0) =
      fun z ↦ a * z 2 * Real.cos (z 0) * Real.sin (z 1) from
        funext (ellipsoidSphericalMap_apply_zero a)]
    exact ((((pProj 2).hasFDerivAt.const_mul a).mul hc0).mul hs1).congr_fderiv
      (by ext v; simp [d0, pProj]; ring)
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ ellipsoidSphericalMap a z 1) d1 y := by
    rw [show (fun z ↦ ellipsoidSphericalMap a z 1) =
      fun z ↦ a * z 2 * Real.sin (z 0) * Real.sin (z 1) from
        funext (ellipsoidSphericalMap_apply_one a)]
    exact ((((pProj 2).hasFDerivAt.const_mul a).mul hs0).mul hs1).congr_fderiv
      (by ext v; simp [d1, pProj]; ring)
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ ellipsoidSphericalMap a z 2) d2 y := by
    rw [show (fun z ↦ ellipsoidSphericalMap a z 2) = fun z ↦ z 2 * Real.cos (z 1) from
      funext (ellipsoidSphericalMap_apply_two a)]
    exact ((pProj 2).hasFDerivAt.mul hc1).congr_fderiv (by ext v; simp [d2, pProj]; ring)
  have hpi : HasFDerivAt (fun z : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ ellipsoidSphericalMap a z k)
      (ContinuousLinearMap.pi ![d0, d1, d2]) y :=
    hasFDerivAt_pi.mpr fun k ↦ by fin_cases k; exacts [h0, h1, h2]
  have hfd := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp y hpi).fderiv
  change fderiv ℝ (ellipsoidSphericalMap a) y = _ at hfd
  obtain ⟨hb0, hb1, hb2⟩ := ellipsoidFrameB_sphericalMap ha hy₃ hy₂
  have hlam_ne := (ellipsoidLambda_pos ha (y 1)).ne'; have htrig := Real.cos_sq_add_sin_sq (y 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfd, hb0]; ext k; fin_cases k <;> simp [d0, d1, d2, pProj] <;> ring
  · rw [hfd, hb1]; ext k; fin_cases k <;> simp [d0, d1, d2, pProj] <;> field_simp [hlam_ne]
  · rw [hfd, hb1, hb2]; ext k; fin_cases k <;> simp [d0, d1, d2, pProj, Real.sin_two_mul] <;>
      field_simp [hlam_ne] <;> rw [ellipsoidLambda_sq]
    · linear_combination Real.cos (y 0) * htrig
    · linear_combination Real.sin (y 0) * htrig
    · linear_combination Real.cos (y 1) * a ^ 2 * htrig

/-- **Pushforward of the second adapted frame (`laplace.tex`, lines 978–989)**: `dψ(y)` maps
`ellipsoidTildeCoordFrame a y i` to `ellipsoidTildeFrameB a (ψ y) i`. -/
theorem ellipsoidTildeFrameB_sphericalMap {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) (i : Fin 3) :
    fderiv ℝ (ellipsoidSphericalMap a) y (ellipsoidTildeCoordFrame a y i) =
      ellipsoidTildeFrameB a (ellipsoidSphericalMap a y) i := by
  have ha_ne := ha.ne'; have hy₃_ne := hy₃.ne'; have hy₂_ne := hy₂.ne'
  have hlam_ne := (ellipsoidLambda_pos ha (y 1)).ne'
  have hs0_ne := (Real.sqrt_pos_of_pos (ellipsoidMu0_pos ha hy₃ hy₂)).ne'
  have hs1_ne := (Real.sqrt_pos_of_pos (ellipsoidMu1_pos ha hy₃ hy₂)).ne'
  obtain ⟨hf0, hf1, hf2⟩ := fderiv_ellipsoidSphericalMap_single ha hy₃ hy₂
  rw [ellipsoidTildeFrameB_def, Fin.sum_univ_three]
  simp only [ellipsoidTildeRotCart_sphericalMap ha hy₃ hy₂]
  have hmu0_sq := Real.sq_sqrt (ellipsoidMu0_pos ha hy₃ hy₂).le
  have hmu1_sq := Real.sq_sqrt (ellipsoidMu1_pos ha hy₃ hy₂).le
  have htrig_id : 4 * ellipsoidLambda a (y 1) ^ 2 * ellipsoidHatLambda a (y 1) ^ 2 -
      (1 - a ^ 2) ^ 2 * (2 * Real.sin (y 1) * Real.cos (y 1)) ^ 2 = 4 * a ^ 2 := by
    have hs := Real.cos_sq_add_sin_sq (y 1); rw [ellipsoidLambda_sq, ellipsoidHatLambda_sq]
    linear_combination 4 * a ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2 + 1) * hs
  set B0 := ellipsoidFrameB a (ellipsoidSphericalMap a y) 0
  set B1 := ellipsoidFrameB a (ellipsoidSphericalMap a y) 1
  set B2 := ellipsoidFrameB a (ellipsoidSphericalMap a y) 2
  have hcomb : ∀ x0 x1 x2 x3 : ℝ,
      x0 • B0 + x1 • B1 + (x2 • B1 + x3 • B2) = x0 • B0 + (x1 + x2) • B1 + x3 • B2 := by
    intros; module
  fin_cases i <;> simp only [ellipsoidTildeCoordFrame_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, map_add, map_smul, hf0, hf1, hf2, ellipsoidTildeRotSph_def,
      Real.sin_two_mul, smul_smul, smul_add]
  · rw [add_assoc]; refine congrArg₂ (· + ·) (congrArg (· • B0) ?_)
      (congrArg₂ (· + ·) (congrArg (· • B1) ?_) (congrArg (· • B2) ?_)) <;>
      field_simp [hlam_ne, hs0_ne]
  · have hnum : 4 * ellipsoidLambda a (y 1) ^ 2 * ellipsoidMu0 a y -
        (1 - a ^ 2) ^ 2 * (y 2 - 1) ^ 2 * (2 * Real.sin (y 1) * Real.cos (y 1)) ^ 2 =
        4 * a ^ 2 * ellipsoidMu1 a y := by
      rw [ellipsoidMu0_def, ellipsoidMu1_def]; linear_combination (y 2 - 1) ^ 2 * htrig_id
    rw [hcomb]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg (· • B0) ?_) (congrArg (· • B1) ?_)) (congrArg (· • B2) ?_)
    · field_simp [ha_ne, hs0_ne, hs1_ne]
    · field_simp [ha_ne, hy₃_ne, hlam_ne, hs0_ne, hs1_ne]; rw [hmu0_sq, hmu1_sq]
      linear_combination (1 / 4 : ℝ) * hnum
    · field_simp [ha_ne, hlam_ne, hs0_ne, hs1_ne]
  · rw [hcomb]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg (· • B0) ?_) (congrArg (· • B1) ?_)) (congrArg (· • B2) ?_)
    · field_simp [ha_ne, hy₃_ne, hy₂_ne, hs1_ne]
    · field_simp [ha_ne, hlam_ne, hs1_ne]; ring
    · field_simp [ha_ne, hlam_ne, hs1_ne]

/-- On the ellipsoid (`ellipsoidQuad a a 1 x = 1`), `ellipsoidTildeFrameB` coincides with
`ellipsoidFrameB` (`\tilde b^j|_M = b^j|_M`, `laplace.tex`, line 990). -/
theorem ellipsoidTildeFrameB_eq_on_ellipsoid {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) (hxE : x ∈ EllipsoidSet a a 1) :
    ellipsoidTildeFrameB a x = ellipsoidFrameB a x := by
  ext i; rw [mem_ellipsoidSet_iff, ellipsoidQuad_def, div_one] at hxE
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hR : Real.sqrt ((x 0 / a) ^ 2 + (x 1 / a) ^ 2 + x 2 ^ 2) = 1 := by rw [hxE, Real.sqrt_one]
  have hr_pos := Real.sqrt_pos_of_pos hx
  have hN_pos := Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg hx (by positivity))
  have hs0 : Real.sqrt (ellipsoidMu0Cart a x) = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    dsimp only [ellipsoidMu0Cart]
    rw [hR, sub_self, zero_pow two_ne_zero, zero_mul, zero_div, zero_add]
  have hs1 : Real.sqrt (ellipsoidMu1Cart a x) =
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / a ^ 2 := by
    have hsq : (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / (a ^ 4 * 1) =
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) /
          a ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (add_pos_of_pos_of_nonneg hx (by positivity)).le,
        Real.sq_sqrt hx.le]; ring
    dsimp only [ellipsoidMu1Cart]; rw [hxE, Real.sqrt_one, sub_self, zero_pow two_ne_zero, zero_add,
      hsq, Real.sqrt_sq (by positivity)]
  have hrot (j k : Fin 3) : ellipsoidTildeRotCart a x j k = if j = k then 1 else 0 := by
    fin_cases j <;> fin_cases k <;>
      simp only [ellipsoidTildeRotCart, tildeRotMat, hR, sub_self, hs0, hs1, mul_zero, zero_mul,
        zero_div, neg_zero, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq] <;>
      (try simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_div]) <;>
      field_simp [ha.ne', hr_pos.ne', hN_pos.ne']
  simp only [ellipsoidTildeFrameB_def, hrot, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Smoothness of `ellipsoidTildeFrameB a` on `ellipsoidOpenU₀`. -/
theorem contDiffOn_ellipsoidTildeFrameB {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x : EllipsoidAmbient ↦ ellipsoidTildeFrameB a x i) ellipsoidOpenU₀ := by
  intro x hx; obtain ⟨hR2_pos, hN2_pos⟩ := ellipsoidRN_pos ha hx
  have hx0 := hx; rw [mem_ellipsoidOpenU₀_iff] at hx
  have hp (j : Fin 3) : ContDiffAt ℝ ∞ (fun z : EllipsoidAmbient ↦ z j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hr2 := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hR2 := (((hp 0).div_const a).pow 2).add (((hp 1).div_const a).pow 2) |>.add ((hp 2).pow 2)
  have hN2 := hr2.add ((contDiffAt_const (c := a ^ 4)).mul ((hp 2).pow 2))
  have hr := (Real.contDiffAt_sqrt hx.ne').comp x hr2
  have hR := (Real.contDiffAt_sqrt hR2_pos.ne').comp x hR2
  have hN := (Real.contDiffAt_sqrt hN2_pos.ne').comp x hN2
  have hR_pos := Real.sqrt_pos_of_pos hR2_pos; have hN_pos := Real.sqrt_pos_of_pos hN2_pos
  have hmu0_cd : ContDiffAt ℝ ∞ (ellipsoidMu0Cart a) x :=
    ((((hR.sub contDiffAt_const).pow 2).mul (hr2.add ((hp 2).pow 2))).div (hR.pow 2)
      (pow_ne_zero 2 hR_pos.ne')).add hr2
  have hmu1_cd : ContDiffAt ℝ ∞ (ellipsoidMu1Cart a) x :=
    ((hR.sub contDiffAt_const).pow 2).add ((hN2.mul hr2).div
      ((contDiffAt_const (c := a ^ 4)).mul hR2) (mul_ne_zero (pow_ne_zero 4 ha.ne') hR2_pos.ne'))
  have hs0_pos := Real.sqrt_pos_of_pos (ellipsoidMu0Cart_pos a hx0)
  have hs1_pos := Real.sqrt_pos_of_pos (ellipsoidMu1Cart_pos ha hx0)
  have hs0 := (Real.contDiffAt_sqrt (ellipsoidMu0Cart_pos a hx0).ne').comp x hmu0_cd
  have hs1 := (Real.contDiffAt_sqrt (ellipsoidMu1Cart_pos ha hx0).ne').comp x hmu1_cd
  have hrot (k : Fin 3) : ContDiffAt ℝ ∞ (fun z ↦ ellipsoidTildeRotCart a z i k) x := by
    fin_cases i <;> fin_cases k <;>
      dsimp only [ellipsoidTildeRotCart, tildeRotMat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hr.div hs0 hs0_pos.ne'
    · exact ((((contDiffAt_const.mul (hR.sub contDiffAt_const)).mul hr).mul (hp 2)).div
        ((hR.mul hN).mul hs0) (by positivity))
    · exact ((contDiffAt_const.mul hR).mul (hR.sub contDiffAt_const)).div (hN.mul hs0)
        (by positivity)
    · exact ((((contDiffAt_const.mul (hR.sub contDiffAt_const)).mul (hr.pow 2)).mul (hp 2)).div
        ((contDiffAt_const.mul (hR.pow 2)).mul (hs0.mul hs1)) (by positivity))
    · exact ((contDiffAt_const.mul hR).mul hs1).div (hN.mul hs0) (by positivity)
    · exact ((((contDiffAt_const.mul ((hR.sub contDiffAt_const).pow 2)).mul hr).mul (hp 2)).div
        ((hR.mul hN).mul (hs0.mul hs1)) (by positivity))
    · exact (hR.sub contDiffAt_const).neg.div hs1 hs1_pos.ne'
    · exact contDiffAt_const
    · exact (hN.mul hr).div ((contDiffAt_const.mul hR).mul hs1) (by positivity)
  have hsum : ContDiffAt ℝ ∞
      (fun z ↦ ∑ k : Fin 3, ellipsoidTildeRotCart a z i k • ellipsoidFrameB a z k) x :=
    ContDiffAt.sum fun k _ ↦ (hrot k).smul
      ((contDiffOn_ellipsoidFrameB a k).contDiffAt (isOpen_ellipsoidOpenU₀.mem_nhds hx0))
  simpa only [ellipsoidTildeFrameB_def] using hsum.contDiffWithinAt

/-- Second adapted orthonormal moving frame `{\tilde b^1, \tilde b^2, \tilde b^3}` on
`ellipsoidOpenU ha` and `ellipsoidOpenU₀`, sharing `b_z^1, b_z^2` with `ellipsoidAdaptedFrame`. -/
def ellipsoidTildeAdaptedFrame {a : ℝ} (ha : 0 < a) :
    AdaptedOrthonormalFrameOn (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos))
      (ellipsoidOpenU ha) ellipsoidOpenU₀ :=
  have hb_orth : ∀ y ∈ ellipsoidOpenU₀, Orthonormal ℝ
      (fun i ↦ ((tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) y).symm
        (ellipsoidTildeFrameB a y i) : TangentSpace 𝓘(ℝ, EllipsoidAmbient) y)) := fun y hy ↦ by
    rw [orthonormal_iff_ite]; intro i j; rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    exact (orthonormal_iff_ite.mp (orthonormal_ellipsoidTildeFrameB ha hy)) i j
  { dim_eq := by simp, dim₀_eq := by simp
    isOpen_dom := isOpen_ellipsoidOpenU ha, isOpen_cod := isOpen_ellipsoidOpenU₀
    mapsTo := fun p hp ↦ (mem_ellipsoidOpenU_iff ha p).mp hp
    b := fun i x ↦
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (ellipsoidTildeFrameB a x i)
    isLocalFrameOn_b :=
      { linearIndependent := fun {y} hy ↦ (hb_orth y hy).linearIndependent
        generating := fun {y} hy ↦ by
          have hspan := (basisOfOrthonormalOfCardEqFinrank (hb_orth y hy) (by simp)).span_eq
          rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan; exact hspan.ge
        contMDiffOn := fun i ↦ by
          have hpair : ContMDiffOn 𝓘(ℝ, EllipsoidAmbient)
              (𝓘(ℝ, EllipsoidAmbient).prod 𝓘(ℝ, EllipsoidAmbient)) ∞
              (fun x : EllipsoidAmbient ↦ (x, ellipsoidTildeFrameB a x i)) ellipsoidOpenU₀ :=
            contMDiffOn_id.prodMk (contDiffOn_ellipsoidTildeFrameB ha i).contMDiffOn
          rw [chartedSpaceSelf_prod] at hpair
          exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn hpair).congr
            fun _ _ ↦ by
              simp only [tangentBundleModelSpaceHomeomorph_coe_symm, TotalSpace.toProd]; rfl }
    orthonormal_b := hb_orth, bz := (ellipsoidAdaptedFrame ha).bz
    isLocalFrameOn_bz := (ellipsoidAdaptedFrame ha).isLocalFrameOn_bz
    orthonormal_bz := (ellipsoidAdaptedFrame ha).orthonormal_bz
    tangent_adapted := fun p hp i ↦ by
      rw [(ellipsoidAdaptedFrame ha).tangent_adapted p hp i]
      apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)).injective
      rw [ellipsoidAdaptedFrame_b_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact (congrFun (ellipsoidTildeFrameB_eq_on_ellipsoid ha
        ((mem_ellipsoidOpenU_iff ha p).mp hp) (ellipsoidCoe_mem_ellipsoidSet p)) i.castSucc).symm }

@[simp] theorem ellipsoidTildeAdaptedFrame_b_apply {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (x : EllipsoidAmbient) :
    tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x ((ellipsoidTildeAdaptedFrame ha).b i x) =
      ellipsoidTildeFrameB a x i :=
  (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).apply_symm_apply _

@[simp] theorem ellipsoidTildeAdaptedFrame_b_fromTangentSpace {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (x : EllipsoidAmbient) :
    NormedSpace.fromTangentSpace x ((ellipsoidTildeAdaptedFrame ha).b i x) =
      ellipsoidTildeFrameB a x i :=
  (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).apply_symm_apply _

@[simp] theorem ellipsoidTildeAdaptedFrame_bz {a : ℝ} (ha : 0 < a) :
    (ellipsoidTildeAdaptedFrame ha).bz = (ellipsoidAdaptedFrame ha).bz := by
  dsimp only [ellipsoidTildeAdaptedFrame]

theorem leviCivitaConnection_ellipsoidTildeAdaptedFrame_b {a : ℝ} (ha : 0 < a)
    {x : EllipsoidAmbient} (hx : x ∈ ellipsoidOpenU₀) (j : Fin 3)
    (v : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :
    NormedSpace.fromTangentSpace x (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient
        ((ellipsoidTildeAdaptedFrame ha).b j) x v) =
      fderiv ℝ (fun z ↦ ellipsoidTildeFrameB a z j) x (NormedSpace.fromTangentSpace x v) := by
  have hdiff : DifferentiableAt ℝ ((ellipsoidTildeAdaptedFrame ha).b j) x :=
    ((contDiffOn_ellipsoidTildeFrameB ha j).contDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds hx)).differentiableAt (by simp)
  have hcov := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hdiff
    (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcov; exact hcov

end SecondFrame

end Papers.arxiv_2405_11562
