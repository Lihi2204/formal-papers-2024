module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hard-Sphere Binary Collision Law and Free-Flight First-Impact Time

This module formalizes the instantaneous binary collision law, orthogonal tangential projection,
Zhou–Kadanoff parameter, and free-flight first-impact time for unit-diameter inelastic hard spheres
in $\mathbb{R}^{\mathrm{dim}}$ from Sections 2.1 and 2.2 of Théophile Dolmaire and Juan J. L.
Velázquez, *Properties of some dynamical systems for three collapsing inelastic particles*
(`arXiv:2403.16905v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16905.postCollisionVelLeft`,
  `Papers.arxiv_2403_16905.postCollisionVelRight`: instantaneous binary post-collision velocities
  for restitution coefficient `r`, satisfying momentum conservation
  (`postCollisionVelLeft_add_right`), normal restitution (`inner_postCollisionVel_sub_self`),
  tangential preservation (`inner_postCollisionVel_sub_of_ortho`), and kinetic-energy dissipation
  (`norm_sq_postCollisionVel_add`, `norm_sq_postCollisionVel_add_le`).
* `Papers.arxiv_2403_16905.tangentialPart`: transverse velocity component `W - ⟪W, ω⟫ • ω`
  orthogonal to a unit contact direction `ω`, with Pythagorean norm splitting.
* `Papers.arxiv_2403_16905.zkParam`: the Zhou–Kadanoff parameter
  `ζ = d (2 + d) ‖W₂‖² / ((1 + d)² ⟪W₂, ω₂⟫²)`.
* `Papers.arxiv_2403_16905.collisionTime`: the free-flight time `τ` until first contact between
  particles `0` and `2`, together with its radical form (`collisionTime_eq_sub_sqrt`), sharp
  future-collision criterion (`exists_pos_time_collision_iff`), first-impact property
  (`norm_freeFlight_collisionTime`, `one_lt_norm_freeFlight_of_lt`), and two-sided asymptotic
  bounds (`collisionTime_le_two_mul_d_div`, `d_le_two_mul_neg_inner_mul_collisionTime`).

## Source correspondence

* Section 2.1 (`Article_formel.tex:176-188`), Eq. (2.1): `postCollisionVelLeft`,
  `postCollisionVelRight`, and their conservation and dissipation laws.
* Section 2.2 (`Article_formel.tex:227-235`), Definition 1 (Eq. (2.8)): `zkParam`.
* Section 2.2 (`Article_formel.tex:210-225, 297-301`), Eqs. (2.5), (2.6), (2.7), and (2.14):
  `collisionTime`, `collisionTime_eq_sub_sqrt`, `exists_pos_time_collision_iff`,
  `collisionTime_pos`, `norm_freeFlight_collisionTime`, and `one_lt_norm_freeFlight_of_lt`.

## Formalization notes

* In Section 2.2 of `arXiv:2403.16905v1` (`Article_formel.tex:215-220`), Eq. (2.6) prints the
  second condition for a future collision between particles `0` and `2` as
  `d (2 + d) |W₂|² / ((1 + d)² η₂²) ≥ 0`, which holds automatically whenever `d > 0` and `η₂ < 0`.
  As shown on a planar three-sphere configuration in `erratum_zeta_nonneg_insufficient`, positivity
  of `d` together with `η₂ < 0` and `ζ ≥ 0` does not ensure future contact when `ζ > 1`. Consistent
  with the radicand `1 - ζ` in Eq. (2.7) and the condition `ζ < 1` in Definition 2, the sharp
  necessary and sufficient condition (jointly with `η₂ < 0`) for contact at some future time
  `t > 0` is `ζ ≤ 1`, proved in `exists_pos_time_collision_iff`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_16905

/-! ### Binary collision law -/

section BinaryCollisionLaw

variable {dim : ℕ}

/-- Post-collision velocity of the first colliding unit-diameter sphere under restitution
coefficient `r`, given pre-collision velocities `vi`, `vj` and relative contact vector `ω`
pointing from the second sphere toward the first (`(x_i - x_j) / ‖x_i - x_j‖`). -/
noncomputable def postCollisionVelLeft (r : ℝ)
    (vi vj ω : EuclideanSpace ℝ (Fin dim)) : EuclideanSpace ℝ (Fin dim) :=
  vi - ((1 + r) / 2 * inner ℝ (vi - vj) ω) • ω

theorem postCollisionVelLeft_def (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r vi vj ω = vi - ((1 + r) / 2 * inner ℝ (vi - vj) ω) • ω := by
  rfl

/-- Post-collision velocity of the second colliding unit-diameter sphere under restitution
coefficient `r`, given pre-collision velocities `vi`, `vj` and relative contact vector `ω`
pointing from the second sphere toward the first (`(x_i - x_j) / ‖x_i - x_j‖`). -/
noncomputable def postCollisionVelRight (r : ℝ)
    (vi vj ω : EuclideanSpace ℝ (Fin dim)) : EuclideanSpace ℝ (Fin dim) :=
  vj + ((1 + r) / 2 * inner ℝ (vi - vj) ω) • ω

theorem postCollisionVelRight_def (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelRight r vi vj ω = vj + ((1 + r) / 2 * inner ℝ (vi - vj) ω) • ω := by
  rfl

@[simp, grind =]
theorem postCollisionVelLeft_same (r : ℝ) (v ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r v v ω = v := by
  simp [postCollisionVelLeft]

@[simp, grind =]
theorem postCollisionVelRight_same (r : ℝ) (v ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelRight r v v ω = v := by
  simp [postCollisionVelRight]

@[simp, grind =]
theorem postCollisionVelLeft_zero_dir (r : ℝ) (vi vj : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r vi vj 0 = vi := by
  simp [postCollisionVelLeft]

@[simp, grind =]
theorem postCollisionVelRight_zero_dir (r : ℝ) (vi vj : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelRight r vi vj 0 = vj := by
  simp [postCollisionVelRight]

/-- Conservation of total linear momentum in a binary hard-sphere collision. -/
@[simp, grind =]
theorem postCollisionVelLeft_add_right (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r vi vj ω + postCollisionVelRight r vi vj ω = vi + vj := by
  rw [postCollisionVelLeft_def, postCollisionVelRight_def]
  abel

/-- Swapping the two colliding particles while reversing the contact normal exchanges the left and
right post-collision velocities (first projection). -/
theorem postCollisionVelLeft_swap_neg (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r vj vi (-ω) = postCollisionVelRight r vi vj ω := by
  rw [postCollisionVelLeft_def, postCollisionVelRight_def, inner_neg_right, ← neg_sub vi vj,
    inner_neg_left, smul_neg, sub_eq_add_neg, neg_neg]
  have hmul : (1 + r) / 2 * - -inner ℝ (vi - vj) ω = (1 + r) / 2 * inner ℝ (vi - vj) ω := by ring
  rw [hmul]

/-- Swapping the two colliding particles while reversing the contact normal exchanges the left and
right post-collision velocities (second projection). -/
theorem postCollisionVelRight_swap_neg (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelRight r vj vi (-ω) = postCollisionVelLeft r vi vj ω := by
  have h := postCollisionVelLeft_swap_neg r vj vi (-ω)
  simpa only [neg_neg] using h.symm

/-- Particle-relabelling symmetry of the binary collision law under simultaneous exchange of
velocities `(vi, vj) ↦ (vj, vi)` and reversal of the contact vector `ω ↦ -ω`. -/
theorem postCollisionVel_swap_neg (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r vj vi (-ω) = postCollisionVelRight r vi vj ω ∧
      postCollisionVelRight r vj vi (-ω) = postCollisionVelLeft r vi vj ω :=
  ⟨postCollisionVelLeft_swap_neg r vi vj ω, postCollisionVelRight_swap_neg r vi vj ω⟩

/-- Post-collision relative velocity expressed as a rank-one update along the contact vector `ω`. -/
theorem postCollisionVelLeft_sub_right (r : ℝ) (vi vj ω : EuclideanSpace ℝ (Fin dim)) :
    postCollisionVelLeft r vi vj ω - postCollisionVelRight r vi vj ω =
      (vi - vj) - ((1 + r) * inner ℝ (vi - vj) ω) • ω := by
  rw [postCollisionVelLeft_def, postCollisionVelRight_def]
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Normal restitution law: along a unit contact vector `ω`, the normal component of the relative
velocity is multiplied by `-r`. -/
theorem inner_postCollisionVel_sub_self (r : ℝ) (vi vj : EuclideanSpace ℝ (Fin dim))
    {ω : EuclideanSpace ℝ (Fin dim)} (hω : ‖ω‖ = 1) :
    inner ℝ (postCollisionVelLeft r vi vj ω - postCollisionVelRight r vi vj ω) ω =
      -r * inner ℝ (vi - vj) ω := by
  rw [postCollisionVelLeft_sub_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    hω]
  simp only [conj_trivial, one_pow, mul_one]
  ring

/-- Tangential preservation law: every component of the relative velocity orthogonal to the
contact vector `ω` is unchanged by the collision. -/
theorem inner_postCollisionVel_sub_of_ortho (r : ℝ) (vi vj : EuclideanSpace ℝ (Fin dim))
    {u ω : EuclideanSpace ℝ (Fin dim)} (hu : inner ℝ u ω = 0) :
    inner ℝ (postCollisionVelLeft r vi vj ω - postCollisionVelRight r vi vj ω) u =
      inner ℝ (vi - vj) u := by
  rw [postCollisionVelLeft_sub_right, inner_sub_left, inner_smul_left, real_inner_comm u ω, hu]
  simp

/-- Exact kinetic-energy balance for a binary collision along a unit contact vector `ω`. -/
theorem norm_sq_postCollisionVel_add (r : ℝ) (vi vj : EuclideanSpace ℝ (Fin dim))
    {ω : EuclideanSpace ℝ (Fin dim)} (hω : ‖ω‖ = 1) :
    ‖postCollisionVelLeft r vi vj ω‖ ^ 2 + ‖postCollisionVelRight r vi vj ω‖ ^ 2 =
      ‖vi‖ ^ 2 + ‖vj‖ ^ 2 - (1 - r ^ 2) / 2 * inner ℝ (vi - vj) ω ^ 2 := by
  rw [postCollisionVelLeft_def, postCollisionVelRight_def, norm_sub_sq_real, norm_add_sq_real,
    norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs, inner_smul_right, inner_smul_right,
    inner_sub_left]
  ring

/-- Kinetic-energy dissipation inequality for a binary collision with restitution coefficient
`r ∈ [0, 1]` along a unit contact vector `ω`. -/
theorem norm_sq_postCollisionVel_add_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (vi vj : EuclideanSpace ℝ (Fin dim)) {ω : EuclideanSpace ℝ (Fin dim)} (hω : ‖ω‖ = 1) :
    ‖postCollisionVelLeft r vi vj ω‖ ^ 2 + ‖postCollisionVelRight r vi vj ω‖ ^ 2 ≤
      ‖vi‖ ^ 2 + ‖vj‖ ^ 2 := by
  rw [norm_sq_postCollisionVel_add r vi vj hω]
  have hr_sq : r ^ 2 ≤ 1 := (sq_le_one_iff₀ hr₀).mpr hr₁
  have hloss : 0 ≤ (1 - r ^ 2) / 2 * inner ℝ (vi - vj) ω ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hr_sq) zero_le_two) (sq_nonneg _)
  linarith

end BinaryCollisionLaw

/-! ### Tangential projection, Zhou–Kadanoff parameter, and free-flight collision time -/

section FreeFlightCollision

variable {dim : ℕ}

/-- Component of a relative velocity `W` transverse to a direction vector `ω`, given by
`W - ⟪W, ω⟫ • ω` (orthogonal projection onto `ω^⊥` when `‖ω‖ = 1`). -/
noncomputable def tangentialPart (W ω : EuclideanSpace ℝ (Fin dim)) :
    EuclideanSpace ℝ (Fin dim) :=
  W - inner ℝ W ω • ω

theorem tangentialPart_def (W ω : EuclideanSpace ℝ (Fin dim)) :
    tangentialPart W ω = W - inner ℝ W ω • ω := by
  rfl

@[simp, grind =]
theorem tangentialPart_zero_left (ω : EuclideanSpace ℝ (Fin dim)) :
    tangentialPart 0 ω = 0 := by
  simp [tangentialPart]

@[simp, grind =]
theorem tangentialPart_zero_right (W : EuclideanSpace ℝ (Fin dim)) :
    tangentialPart W 0 = W := by
  simp [tangentialPart]

@[simp, grind =]
theorem tangentialPart_neg_right (W ω : EuclideanSpace ℝ (Fin dim)) :
    tangentialPart W (-ω) = tangentialPart W ω := by
  simp [tangentialPart, inner_neg_right, smul_neg]

/-- Decomposition of any vector `W` into its normal multiple along `ω` plus `tangentialPart W ω`. -/
theorem eq_inner_smul_add_tangentialPart (W ω : EuclideanSpace ℝ (Fin dim)) :
    W = inner ℝ W ω • ω + tangentialPart W ω := by
  rw [tangentialPart_def]
  abel

/-- Orthogonality of `tangentialPart W ω` to a unit direction vector `ω`. -/
theorem inner_tangentialPart_self (W : EuclideanSpace ℝ (Fin dim))
    {ω : EuclideanSpace ℝ (Fin dim)} (hω : ‖ω‖ = 1) :
    inner ℝ (tangentialPart W ω) ω = 0 := by
  rw [tangentialPart_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hω]
  simp

@[simp, grind =]
theorem inner_tangentialPart_sphere_self (W : EuclideanSpace ℝ (Fin dim))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin dim)) 1) :
    inner ℝ (tangentialPart W ω.1) ω.1 = 0 :=
  inner_tangentialPart_self W (mem_sphere_zero_iff_norm.mp ω.2)

/-- Pythagorean decomposition of `‖W‖ ^ 2` into normal and tangential squared norms along a unit
vector `ω`. -/
theorem norm_sq_eq_inner_sq_add_norm_sq_tangentialPart (W : EuclideanSpace ℝ (Fin dim))
    {ω : EuclideanSpace ℝ (Fin dim)} (hω : ‖ω‖ = 1) :
    ‖W‖ ^ 2 = inner ℝ W ω ^ 2 + ‖tangentialPart W ω‖ ^ 2 := by
  rw [tangentialPart_def, norm_sub_sq_real, norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs,
    inner_smul_right]
  ring

/-- The norm of `tangentialPart W ω` along a unit vector `ω` does not exceed `‖W‖`. -/
theorem norm_tangentialPart_le (W : EuclideanSpace ℝ (Fin dim))
    {ω : EuclideanSpace ℝ (Fin dim)} (hω : ‖ω‖ = 1) :
    ‖tangentialPart W ω‖ ≤ ‖W‖ := by
  have hsq : ‖tangentialPart W ω‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [norm_sq_eq_inner_sq_add_norm_sq_tangentialPart W hω]
    linarith [sq_nonneg (inner ℝ W ω)]
  nlinarith [norm_nonneg W, norm_nonneg (tangentialPart W ω)]

/-- The Zhou–Kadanoff parameter `ζ = d (2 + d) ‖W₂‖² / ((1 + d)² ⟪W₂, ω₂⟫²)` measuring the ratio
between separation gap `d` and squared normal relative velocity `⟪W₂, ω₂⟫²`. -/
noncomputable def zkParam (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  d * (2 + d) * ‖W₂‖ ^ 2 / ((1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2)

theorem zkParam_def (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    zkParam d ω₂ W₂ = d * (2 + d) * ‖W₂‖ ^ 2 / ((1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2) := by
  rfl

@[simp, grind =]
theorem zkParam_zero_gap (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    zkParam 0 ω₂ W₂ = 0 := by
  simp [zkParam]

@[simp, grind =]
theorem zkParam_zero_vel (d : ℝ) (ω₂ : EuclideanSpace ℝ (Fin dim)) :
    zkParam d ω₂ 0 = 0 := by
  simp [zkParam]

/-- Nonnegativity of the Zhou–Kadanoff parameter for any nonnegative separation gap `d ≥ 0`. -/
theorem zkParam_nonneg {d : ℝ} (hd : 0 ≤ d) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    0 ≤ zkParam d ω₂ W₂ := by
  rw [zkParam_def]
  positivity

private lemma norm_pos_of_inner_ne_zero {W ω : EuclideanSpace ℝ (Fin dim)}
    (h : inner ℝ W ω ≠ 0) : 0 < ‖W‖ := by
  refine norm_pos_iff.mpr ?_
  intro h0
  apply h
  simp [h0]

/-- Strict positivity of the Zhou–Kadanoff parameter when `d > 0` and the normal relative velocity
`⟪W₂, ω₂⟫` is nonzero. -/
theorem zkParam_pos {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ ≠ 0) :
    0 < zkParam d ω₂ W₂ := by
  rw [zkParam_def]
  have hnorm : 0 < ‖W₂‖ := norm_pos_of_inner_ne_zero hη₂
  have hη₂_sq : 0 < inner ℝ W₂ ω₂ ^ 2 := sq_pos_of_ne_zero hη₂
  have hd2 : 0 < 2 + d := by linarith
  have hd1 : 0 < (1 + d) ^ 2 := by positivity
  positivity

private lemma one_sub_zkParam_mul_eq {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ ≠ 0) :
    (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 * (1 - zkParam d ω₂ W₂) =
      (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2 := by
  have hd1_ne : 1 + d ≠ 0 := by linarith
  rw [zkParam_def]
  field_simp [hd1_ne, hη₂]

/-- Free-flight time `τ` until first contact between central particle `0` and particle `2` starting
from relative position `(1 + d) • ω₂` with relative velocity `W₂`. -/
noncomputable def collisionTime (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  (1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 * (1 - Real.sqrt (1 - zkParam d ω₂ W₂))

theorem collisionTime_def (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    collisionTime d ω₂ W₂ =
      (1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 * (1 - Real.sqrt (1 - zkParam d ω₂ W₂)) := by
  rfl

@[simp, grind =]
theorem collisionTime_zero_gap (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    collisionTime 0 ω₂ W₂ = 0 := by
  simp [collisionTime]

@[simp, grind =]
theorem collisionTime_zero_vel (d : ℝ) (ω₂ : EuclideanSpace ℝ (Fin dim)) :
    collisionTime d ω₂ 0 = 0 := by
  simp [collisionTime]

/-- Product identity eliminating the `‖W₂‖ ^ 2` denominator of `collisionTime`. -/
theorem collisionTime_mul_norm_sq (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    collisionTime d ω₂ W₂ * ‖W₂‖ ^ 2 =
      (1 + d) * (-inner ℝ W₂ ω₂) * (1 - Real.sqrt (1 - zkParam d ω₂ W₂)) := by
  by_cases hW₂ : W₂ = 0
  · simp [hW₂]
  · have hnorm : ‖W₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW₂)
    rw [collisionTime_def]
    field_simp [hnorm]

/-- Equivalence between the normalized Zhou–Kadanoff expression of `collisionTime` and the
unfactored quadratic-formula radical expression when `d > 0` and `⟪W₂, ω₂⟫ < 0`. -/
theorem collisionTime_eq_sub_sqrt {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ < 0) :
    collisionTime d ω₂ W₂ =
      -(1 + d) * inner ℝ ω₂ W₂ / ‖W₂‖ ^ 2 -
        Real.sqrt ((1 + d) ^ 2 * inner ℝ ω₂ W₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2) / ‖W₂‖ ^ 2 := by
  have hd1 : 0 < 1 + d := by linarith
  have ha_nonneg : 0 ≤ (1 + d) * (-inner ℝ W₂ ω₂) := mul_nonneg hd1.le (neg_pos.mpr hη₂).le
  have hrad :
      (1 + d) ^ 2 * inner ℝ ω₂ W₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2 =
        ((1 + d) * (-inner ℝ W₂ ω₂)) ^ 2 * (1 - zkParam d ω₂ W₂) := by
    rw [real_inner_comm W₂ ω₂, ← one_sub_zkParam_mul_eq hd hη₂.ne]
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha_nonneg, collisionTime_def,
    real_inner_comm W₂ ω₂]
  ring

/-- Strict positivity of the free-flight collision time `collisionTime d ω₂ W₂` whenever `d > 0`,
`⟪W₂, ω₂⟫ < 0`, and `zkParam d ω₂ W₂ ≤ 1`. -/
theorem collisionTime_pos {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ ≤ 1) :
    0 < collisionTime d ω₂ W₂ := by
  rw [collisionTime_def]
  have hnorm : 0 < ‖W₂‖ := norm_pos_of_inner_ne_zero hη₂.ne
  have hd1 : 0 < 1 + d := by linarith
  have hneg : 0 < -inner ℝ W₂ ω₂ := neg_pos.mpr hη₂
  have hζ_pos : 0 < zkParam d ω₂ W₂ := zkParam_pos hd hη₂.ne
  have hsqrt_lt : Real.sqrt (1 - zkParam d ω₂ W₂) < 1 := by
    calc
      Real.sqrt (1 - zkParam d ω₂ W₂) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (sub_nonneg.mpr hζ) (by linarith)
      _ = 1 := Real.sqrt_one
  have hsub_pos : 0 < 1 - Real.sqrt (1 - zkParam d ω₂ W₂) := sub_pos.mpr hsqrt_lt
  positivity

private lemma norm_sq_freeFlight_sub_one {d : ℝ} {ω₂ : EuclideanSpace ℝ (Fin dim)} (hω₂ : ‖ω₂‖ = 1)
    (W₂ : EuclideanSpace ℝ (Fin dim)) (t : ℝ) :
    ‖(1 + d) • ω₂ + t • W₂‖ ^ 2 - 1 =
      ‖W₂‖ ^ 2 * t ^ 2 + 2 * (1 + d) * inner ℝ W₂ ω₂ * t + d * (2 + d) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hω₂, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
    mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, real_inner_comm W₂ ω₂]
  simp only [conj_trivial]
  ring

/-- At `t = collisionTime d ω₂ W₂`, the free-flight relative position `(1 + d) • ω₂ + t • W₂`
has unit Euclidean norm (particles `0` and `2` are in contact). -/
theorem norm_freeFlight_collisionTime {d : ℝ} (hd : 0 < d) {ω₂ : EuclideanSpace ℝ (Fin dim)}
    (hω₂ : ‖ω₂‖ = 1) {W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0)
    (hζ : zkParam d ω₂ W₂ ≤ 1) :
    ‖(1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂‖ = 1 := by
  have hnorm_pos : 0 < ‖W₂‖ ^ 2 := sq_pos_of_pos (norm_pos_of_inner_ne_zero hη₂.ne)
  have hsq_sqrt : Real.sqrt (1 - zkParam d ω₂ W₂) ^ 2 = 1 - zkParam d ω₂ W₂ :=
    Real.sq_sqrt (sub_nonneg.mpr hζ)
  have hmul :
      ‖W₂‖ ^ 2 * (‖(1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂‖ ^ 2 - 1) = 0 := by
    rw [norm_sq_freeFlight_sub_one hω₂ W₂ (collisionTime d ω₂ W₂)]
    have hτ := collisionTime_mul_norm_sq d ω₂ W₂
    calc
      ‖W₂‖ ^ 2 * (‖W₂‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2 +
            2 * (1 + d) * inner ℝ W₂ ω₂ * collisionTime d ω₂ W₂ + d * (2 + d))
          = (collisionTime d ω₂ W₂ * ‖W₂‖ ^ 2) ^ 2 +
              2 * (1 + d) * inner ℝ W₂ ω₂ * (collisionTime d ω₂ W₂ * ‖W₂‖ ^ 2) +
              d * (2 + d) * ‖W₂‖ ^ 2 := by ring
      _ = -((1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 * (1 - Real.sqrt (1 - zkParam d ω₂ W₂) ^ 2)) +
            d * (2 + d) * ‖W₂‖ ^ 2 := by
            rw [hτ]
            ring
      _ = 0 := by
            rw [hsq_sqrt, show 1 - (1 - zkParam d ω₂ W₂) = zkParam d ω₂ W₂ by ring]
            have hcancel := one_sub_zkParam_mul_eq hd hη₂.ne
            linarith
  have hsq_eq : ‖(1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂‖ ^ 2 = 1 := by
    have hzero := (mul_eq_zero.mp hmul).resolve_left hnorm_pos.ne'
    linarith
  nlinarith [norm_nonneg ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂)]

/-- Strictly before `collisionTime d ω₂ W₂`, the free-flight distance between particles `0` and `2`
remains strictly greater than `1`, confirming that `collisionTime` is the first impact time. -/
theorem one_lt_norm_freeFlight_of_lt {d : ℝ} (hd : 0 < d) {ω₂ : EuclideanSpace ℝ (Fin dim)}
    (hω₂ : ‖ω₂‖ = 1) {W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0)
    (hζ : zkParam d ω₂ W₂ ≤ 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 (collisionTime d ω₂ W₂)) :
    1 < ‖(1 + d) • ω₂ + t • W₂‖ := by
  have hW_pos : 0 < ‖W₂‖ := norm_pos_of_inner_ne_zero hη₂.ne
  have hnorm_pos : 0 < ‖W₂‖ ^ 2 := sq_pos_of_pos hW_pos
  have hd1_ne : 1 + d ≠ 0 := by linarith
  have hη₂_ne : inner ℝ W₂ ω₂ ≠ 0 := hη₂.ne
  have hsq_sqrt : Real.sqrt (1 - zkParam d ω₂ W₂) ^ 2 = 1 - zkParam d ω₂ W₂ :=
    Real.sq_sqrt (sub_nonneg.mpr hζ)
  let τ₂ : ℝ := (1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 * (1 + Real.sqrt (1 - zkParam d ω₂ W₂))
  have hτ_le_τ₂ : collisionTime d ω₂ W₂ ≤ τ₂ := by
    rw [collisionTime_def]
    have hcoeff : 0 ≤ (1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 := by
      have hneg : 0 ≤ -inner ℝ W₂ ω₂ := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (1 - zkParam d ω₂ W₂)]) hcoeff
  have ht_lt_τ₂ : t < τ₂ := lt_of_lt_of_le ht.2 hτ_le_τ₂
  have hfact :
      ‖(1 + d) • ω₂ + t • W₂‖ ^ 2 - 1 =
        ‖W₂‖ ^ 2 * (t - collisionTime d ω₂ W₂) * (t - τ₂) := by
    rw [norm_sq_freeFlight_sub_one hω₂ W₂ t]
    have hsum :
        ‖W₂‖ ^ 2 * (collisionTime d ω₂ W₂ + τ₂) = -2 * (1 + d) * inner ℝ W₂ ω₂ := by
      dsimp only [τ₂]
      rw [collisionTime_def]
      field_simp [hW_pos.ne']
      ring
    have hprod : ‖W₂‖ ^ 2 * collisionTime d ω₂ W₂ * τ₂ = d * (2 + d) := by
      dsimp only [τ₂]
      have hτ := collisionTime_mul_norm_sq d ω₂ W₂
      calc
        ‖W₂‖ ^ 2 * collisionTime d ω₂ W₂ *
              ((1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 * (1 + Real.sqrt (1 - zkParam d ω₂ W₂)))
            = (collisionTime d ω₂ W₂ * ‖W₂‖ ^ 2) *
                ((1 + d) * (-inner ℝ W₂ ω₂) * (1 + Real.sqrt (1 - zkParam d ω₂ W₂))) /
                ‖W₂‖ ^ 2 := by ring
        _ = (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 *
              (1 - Real.sqrt (1 - zkParam d ω₂ W₂) ^ 2) / ‖W₂‖ ^ 2 := by
              rw [hτ]
              ring
        _ = d * (2 + d) := by
              rw [hsq_sqrt, zkParam_def]
              field_simp [hd1_ne, hη₂_ne, hW_pos.ne']
              ring
    calc
      ‖W₂‖ ^ 2 * t ^ 2 + 2 * (1 + d) * inner ℝ W₂ ω₂ * t + d * (2 + d)
          = ‖W₂‖ ^ 2 * t ^ 2 - (-2 * (1 + d) * inner ℝ W₂ ω₂) * t + d * (2 + d) := by ring
      _ = ‖W₂‖ ^ 2 * t ^ 2 - ‖W₂‖ ^ 2 * (collisionTime d ω₂ W₂ + τ₂) * t +
            ‖W₂‖ ^ 2 * collisionTime d ω₂ W₂ * τ₂ := by rw [hsum, hprod]
      _ = ‖W₂‖ ^ 2 * (t - collisionTime d ω₂ W₂) * (t - τ₂) := by ring
  have hprod_pos : 0 < ‖W₂‖ ^ 2 * (t - collisionTime d ω₂ W₂) * (t - τ₂) := by
    have hmul_pos : 0 < (t - collisionTime d ω₂ W₂) * (t - τ₂) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr ht.2) (sub_neg.mpr ht_lt_τ₂)
    calc
      0 < ‖W₂‖ ^ 2 * ((t - collisionTime d ω₂ W₂) * (t - τ₂)) := mul_pos hnorm_pos hmul_pos
      _ = ‖W₂‖ ^ 2 * (t - collisionTime d ω₂ W₂) * (t - τ₂) := by ring
  have hsq_gt : 1 < ‖(1 + d) • ω₂ + t • W₂‖ ^ 2 := by linarith
  nlinarith [norm_nonneg ((1 + d) • ω₂ + t • W₂)]

/-- Sharp necessary and sufficient condition for a future collision (`t > 0`) between central
particle `0` and particle `2` starting at separation `1 + d > 1` in unit direction `ω₂` with
relative velocity `W₂`. -/
theorem exists_pos_time_collision_iff {d : ℝ} (hd : 0 < d)
    {ω₂ : EuclideanSpace ℝ (Fin dim)} (hω₂ : ‖ω₂‖ = 1) (W₂ : EuclideanSpace ℝ (Fin dim)) :
    (∃ t : ℝ, t > 0 ∧ ‖(1 + d) • ω₂ + t • W₂‖ = 1) ↔
      inner ℝ W₂ ω₂ < 0 ∧ zkParam d ω₂ W₂ ≤ 1 := by
  constructor
  · rintro ⟨t, ht, hnorm⟩
    have hquad : ‖W₂‖ ^ 2 * t ^ 2 + 2 * (1 + d) * inner ℝ W₂ ω₂ * t + d * (2 + d) = 0 := by
      have hsq : ‖(1 + d) • ω₂ + t • W₂‖ ^ 2 - 1 = 0 := by rw [hnorm, one_pow, sub_self]
      rwa [norm_sq_freeFlight_sub_one hω₂ W₂ t] at hsq
    have hd1 : 0 < 1 + d := by linarith
    have hd2 : 0 < d * (2 + d) := by nlinarith
    have hη₂ : inner ℝ W₂ ω₂ < 0 := by
      have hprod_neg : 2 * (1 + d) * t * inner ℝ W₂ ω₂ < 0 := by
        nlinarith [sq_nonneg (‖W₂‖ * t)]
      have hcoeff_pos : 0 < 2 * (1 + d) * t := by positivity
      by_contra! hge
      linarith [mul_nonneg hcoeff_pos.le hge]
    have hdisc : d * (2 + d) * ‖W₂‖ ^ 2 ≤ (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 := by
      have hcomplete :
          (‖W₂‖ ^ 2 * t + (1 + d) * inner ℝ W₂ ω₂) ^ 2 =
            (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2 := by
        calc
          (‖W₂‖ ^ 2 * t + (1 + d) * inner ℝ W₂ ω₂) ^ 2
              = ‖W₂‖ ^ 2 *
                  (‖W₂‖ ^ 2 * t ^ 2 + 2 * (1 + d) * inner ℝ W₂ ω₂ * t + d * (2 + d)) +
                ((1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2) := by ring
          _ = (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2 := by
                rw [hquad, mul_zero, zero_add]
      linarith [sq_nonneg (‖W₂‖ ^ 2 * t + (1 + d) * inner ℝ W₂ ω₂)]
    have hden_pos : 0 < (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 :=
      mul_pos (sq_pos_of_pos hd1) (sq_pos_of_ne_zero hη₂.ne)
    exact ⟨hη₂, by rw [zkParam_def, div_le_one hden_pos]; exact hdisc⟩
  · rintro ⟨hη₂, hζ⟩
    exact ⟨collisionTime d ω₂ W₂, collisionTime_pos hd hη₂ hζ,
      norm_freeFlight_collisionTime hd hω₂ hη₂ hζ⟩

private lemma zkParam_bounds_one_sub_sqrt {ζ : ℝ} (h₀ : 0 ≤ ζ) (h₁ : ζ ≤ 1) :
    ζ / 2 ≤ 1 - Real.sqrt (1 - ζ) ∧ 1 - Real.sqrt (1 - ζ) ≤ ζ := by
  let s := Real.sqrt (1 - ζ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_one : s ≤ 1 := by
    calc
      s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hs_sq : s ^ 2 = 1 - ζ := Real.sq_sqrt (sub_nonneg.mpr h₁)
  have hprod : (1 - s) * (1 + s) = ζ := by linear_combination -hs_sq
  constructor <;> nlinarith

/-- Upper bound `collisionTime d ω₂ W₂ ≤ 2 d / (-⟪W₂, ω₂⟫)` valid for every weakly admissible
pre-impact state (`d > 0`, `⟪W₂, ω₂⟫ < 0`, `zkParam d ω₂ W₂ ≤ 1`). -/
theorem collisionTime_le_two_mul_d_div {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ ≤ 1) :
    collisionTime d ω₂ W₂ ≤ 2 * d / (-inner ℝ W₂ ω₂) := by
  have hW_pos : 0 < ‖W₂‖ := norm_pos_of_inner_ne_zero hη₂.ne
  have hd1 : 0 < 1 + d := by linarith
  have hd1_ne : 1 + d ≠ 0 := hd1.ne'
  have hneg : 0 < -inner ℝ W₂ ω₂ := neg_pos.mpr hη₂
  have hη₂_ne : inner ℝ W₂ ω₂ ≠ 0 := hη₂.ne
  have hone_sub_le : 1 - Real.sqrt (1 - zkParam d ω₂ W₂) ≤ zkParam d ω₂ W₂ :=
    (zkParam_bounds_one_sub_sqrt (zkParam_nonneg hd.le ω₂ W₂) hζ).2
  have hcoeff_nonneg : 0 ≤ (1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 := by positivity
  calc
    collisionTime d ω₂ W₂
        ≤ (1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2 * zkParam d ω₂ W₂ :=
          mul_le_mul_of_nonneg_left hone_sub_le hcoeff_nonneg
    _ = d * (2 + d) / ((1 + d) * (-inner ℝ W₂ ω₂)) := by
          rw [zkParam_def]
          field_simp [hW_pos.ne', hd1_ne, hη₂_ne, hneg.ne']
    _ ≤ 2 * d / (-inner ℝ W₂ ω₂) := by
          rw [div_le_div_iff₀ (mul_pos hd1 hneg) hneg]
          have hd_sq : 0 ≤ d ^ 2 * (-inner ℝ W₂ ω₂) := by positivity
          nlinarith

/-- Lower bound `d ≤ 2 (-⟪W₂, ω₂⟫) collisionTime d ω₂ W₂` valid for every weakly admissible
pre-impact state (`d > 0`, `⟪W₂, ω₂⟫ < 0`, `zkParam d ω₂ W₂ ≤ 1`). -/
theorem d_le_two_mul_neg_inner_mul_collisionTime {d : ℝ} (hd : 0 < d)
    {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0)
    (hζ : zkParam d ω₂ W₂ ≤ 1) :
    d ≤ 2 * (-inner ℝ W₂ ω₂) * collisionTime d ω₂ W₂ := by
  have hW_pos : 0 < ‖W₂‖ := norm_pos_of_inner_ne_zero hη₂.ne
  have hd1 : 0 < 1 + d := by linarith
  have hd1_ne : 1 + d ≠ 0 := hd1.ne'
  have hneg : 0 < -inner ℝ W₂ ω₂ := neg_pos.mpr hη₂
  have hη₂_ne : inner ℝ W₂ ω₂ ≠ 0 := hη₂.ne
  have hζ_div_two_le : zkParam d ω₂ W₂ / 2 ≤ 1 - Real.sqrt (1 - zkParam d ω₂ W₂) :=
    (zkParam_bounds_one_sub_sqrt (zkParam_nonneg hd.le ω₂ W₂) hζ).1
  have hcoeff_nonneg : 0 ≤ 2 * (-inner ℝ W₂ ω₂) * ((1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2) := by
    positivity
  calc
    d ≤ d * (2 + d) / (1 + d) := by
          rw [le_div_iff₀ hd1]
          nlinarith
    _ = 2 * (-inner ℝ W₂ ω₂) * ((1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2) *
          (zkParam d ω₂ W₂ / 2) := by
          rw [zkParam_def]
          field_simp [hW_pos.ne', hd1_ne, hη₂_ne]
    _ ≤ 2 * (-inner ℝ W₂ ω₂) * ((1 + d) * (-inner ℝ W₂ ω₂) / ‖W₂‖ ^ 2) *
          (1 - Real.sqrt (1 - zkParam d ω₂ W₂)) :=
          mul_le_mul_of_nonneg_left hζ_div_two_le hcoeff_nonneg
    _ = 2 * (-inner ℝ W₂ ω₂) * collisionTime d ω₂ W₂ := by
          rw [collisionTime_def]
          ring

/-- Pre-impact normal projection of `W₂` along the contact vector
`ω₂' = (1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂` at the moment of impact. -/
theorem inner_freeFlight_dir (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂) =
      (1 + d) * inner ℝ W₂ ω₂ + collisionTime d ω₂ W₂ * ‖W₂‖ ^ 2 := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Factored Zhou–Kadanoff form of `⟪W₂, (1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂⟫`. -/
theorem inner_freeFlight_dir_eq_mul_sqrt (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂) =
      (1 + d) * inner ℝ W₂ ω₂ * Real.sqrt (1 - zkParam d ω₂ W₂) := by
  rw [inner_freeFlight_dir, collisionTime_mul_norm_sq]
  ring

/-- Radical form of the pre-impact normal component `⟪W₂, ω₂'⟫` when `d > 0` and `⟪W₂, ω₂⟫ < 0`. -/
theorem inner_freeFlight_dir_eq_neg_sqrt {d : ℝ} (hd : 0 < d)
    {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0) :
    inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂) =
      -Real.sqrt ((1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2) := by
  have hd1 : 0 < 1 + d := by linarith
  have ha_nonneg : 0 ≤ (1 + d) * (-inner ℝ W₂ ω₂) := mul_nonneg hd1.le (neg_pos.mpr hη₂).le
  have hrad :
      (1 + d) ^ 2 * inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖W₂‖ ^ 2 =
        ((1 + d) * (-inner ℝ W₂ ω₂)) ^ 2 * (1 - zkParam d ω₂ W₂) := by
    rw [← one_sub_zkParam_mul_eq hd hη₂.ne]
    ring
  rw [inner_freeFlight_dir_eq_mul_sqrt, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha_nonneg]
  ring

/-- Exact identity expressing the squared pre-impact normal component `⟪W₂, ω₂'⟫ ^ 2` in terms of
`⟪W₂, ω₂⟫ ^ 2` minus `d (2 + d) ‖tangentialPart W₂ ω₂‖ ^ 2`. -/
theorem inner_freeFlight_dir_sq {d : ℝ} (hd : 0 < d) {ω₂ : EuclideanSpace ℝ (Fin dim)}
    (hω₂ : ‖ω₂‖ = 1) {W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0)
    (hζ : zkParam d ω₂ W₂ ≤ 1) :
    inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂) ^ 2 =
      inner ℝ W₂ ω₂ ^ 2 - d * (2 + d) * ‖tangentialPart W₂ ω₂‖ ^ 2 := by
  have hsq_sqrt : Real.sqrt (1 - zkParam d ω₂ W₂) ^ 2 = 1 - zkParam d ω₂ W₂ :=
    Real.sq_sqrt (sub_nonneg.mpr hζ)
  rw [inner_freeFlight_dir_eq_mul_sqrt, mul_pow, mul_pow, hsq_sqrt,
    one_sub_zkParam_mul_eq hd hη₂.ne, norm_sq_eq_inner_sq_add_norm_sq_tangentialPart W₂ hω₂]
  ring

/-- Free flight up to contact cannot increase the magnitude of the normal component of `W₂`. -/
theorem abs_inner_freeFlight_dir_le {d : ℝ} (hd : 0 < d) {ω₂ : EuclideanSpace ℝ (Fin dim)}
    (hω₂ : ‖ω₂‖ = 1) {W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0)
    (hζ : zkParam d ω₂ W₂ ≤ 1) :
    |inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂)| ≤ |inner ℝ W₂ ω₂| := by
  rw [← sq_le_sq, inner_freeFlight_dir_sq hd hω₂ hη₂ hζ]
  have hnonneg : 0 ≤ d * (2 + d) * ‖tangentialPart W₂ ω₂‖ ^ 2 := by positivity
  linarith

/-- Nonpositivity of `⟪W₂, ω₂'⟫` at a weakly admissible impact. -/
theorem inner_freeFlight_dir_nonpos {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ < 0) :
    inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂) ≤ 0 := by
  rw [inner_freeFlight_dir_eq_mul_sqrt]
  have hd1 : 0 ≤ 1 + d := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd1 hη₂.le)
    (Real.sqrt_nonneg _)

/-- Strict negativity of `⟪W₂, ω₂'⟫` at any transverse non-grazing impact
(`zkParam d ω₂ W₂ < 1`). -/
theorem inner_freeFlight_dir_neg {d : ℝ} (hd : 0 < d) {ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ < 1) :
    inner ℝ W₂ ((1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂) < 0 := by
  rw [inner_freeFlight_dir_eq_mul_sqrt]
  have hd1 : 0 < 1 + d := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - zkParam d ω₂ W₂) := Real.sqrt_pos.mpr (sub_pos.mpr hζ)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd1 hη₂) hsqrt_pos

/-- Planar counterexample showing that nonnegativity `ζ ≥ 0` of the Zhou–Kadanoff parameter
(together with `d > 0`, contact `‖x₁ - x₀‖ = 1`, separation `‖x₂ - x₀‖ = 1 + d`, non-overlap
`1 < ‖x₂ - x₁‖`, separating `0`–`1` velocity `⟪v₁ - v₀, x₁ - x₀⟫ > 0`, and approaching `0`–`2`
normal velocity `⟪W₂, ω₂⟫ < 0`) does not imply a future collision between particles `0` and `2`:
when `ζ = 15 / 4 > 1`, the free trajectories maintain `‖(x₂ + t • v₂) - (x₀ + t • v₀)‖ > 1` for
all `t ≥ 0`. -/
theorem erratum_zeta_nonneg_insufficient :
    ∃ (x₀ x₁ x₂ v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
      0 < d ∧
      ‖x₁ - x₀‖ = 1 ∧
      ‖x₂ - x₀‖ = 1 + d ∧
      1 < ‖x₂ - x₁‖ ∧
      0 < inner ℝ (v₁ - v₀) (x₁ - x₀) ∧
      inner ℝ (v₂ - v₀) ((1 / (1 + d)) • (x₂ - x₀)) < 0 ∧
      0 ≤ zkParam d ((1 / (1 + d)) • (x₂ - x₀)) (v₂ - v₀) ∧
      ∀ t : ℝ, t ≥ 0 → 1 < ‖(x₂ + t • v₂) - (x₀ + t • v₀)‖ := by
  refine ⟨0, !₂[-1, 0], !₂[2, 0], 0, !₂[-1, 0], !₂[-1, 2], 1, zero_lt_one, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have hsq : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg ((!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) - 0)]
  · have hsq : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 = (1 + (1 : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg ((!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) - 0)]
  · have hsq : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-1, 0]‖ ^ 2 = 9 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg ((!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-1, 0])]
  · rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  · rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  · exact zkParam_nonneg zero_le_one _ _
  · intro t ht
    have hsq :
        ‖((!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) + t • !₂[-1, 2]) -
            ((0 : EuclideanSpace ℝ (Fin 2)) + t • 0)‖ ^ 2 =
          5 * t ^ 2 - 4 * t + 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
      ring
    have hgt : 1 < ‖((!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) + t • !₂[-1, 2]) -
        ((0 : EuclideanSpace ℝ (Fin 2)) + t • 0)‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (2 * t - 1), mul_nonneg ht ht]
    nlinarith [norm_nonneg (((!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) + t • !₂[-1, 2]) -
      ((0 : EuclideanSpace ℝ (Fin 2)) + t • 0))]

end FreeFlightCollision

end Papers.arxiv_2403_16905
