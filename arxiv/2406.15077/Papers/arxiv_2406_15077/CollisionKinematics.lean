module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Inelastic Collision Kinematics and Two-Particle Velocity Jacobian

Post-collisional and pre-collisional velocity maps in normal-direction (`n`) and center-of-mass
(`σ`) coordinates, kinetic energy dissipation, and two-particle Lebesgue/Bochner
change-of-variables identities formalized under standard Lean axioms for the spatially
homogeneous inelastic Boltzmann equation (`arXiv:2406.15077v2`).

## Main declarations

- **Restitution parameters & velocity maps**: `restitutionBeta`, `restitutionGamma`,
  `inelasticPostVel`, `inelasticPostVelStar`, `inelasticPostVelSigma`,
  `inelasticPostVelStarSigma`, `inelasticPreVel`, `inelasticPreVelStar`,
  `inelasticPreVelSigma`, `inelasticPreVelStarSigma`, `inelasticPreVelSigma_add_star`.
- **Inelastic collision equivalence & Jacobian**: `inelasticCollisionCLE`,
  `map_inelasticCollisionCLE`, `map_inelasticCollisionCLE_symm`,
  `lintegral_comp_inelasticCollisionCLE`, `lintegral_comp_inelasticCollisionCLE_symm`,
  `lintegral_abs_inner_comp_inelasticCollisionCLE`,
  `integral_abs_inner_comp_inelasticCollisionCLE`, `integral_abs_inner_preVel_eq`.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`): Section 1.4.1
  (restitution kinematics and energy loss, lines 344–404).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Inelastic Collision Kinematics & Two-Particle Jacobian -/

section InelasticKinematics

/-- Normal-restitution post-collisional mixing parameter `β = (1 + α) / 2`. -/
def restitutionBeta (α : ℝ) : ℝ := (1 + α) / 2
/-- Definitional expansion of `restitutionBeta`. -/
theorem restitutionBeta_def (α : ℝ) : restitutionBeta α = (1 + α) / 2 := rfl
/-- Lower bound `1 / 2 < restitutionBeta α` for `0 < α`. -/
theorem half_lt_restitutionBeta {α : ℝ} (hα : 0 < α) : (1 / 2 : ℝ) < restitutionBeta α := by
  unfold restitutionBeta; linarith
/-- Upper bound `restitutionBeta α ≤ 1` for `α ≤ 1`. -/
theorem restitutionBeta_le_one {α : ℝ} (hα : α ≤ 1) : restitutionBeta α ≤ 1 := by
  unfold restitutionBeta; linarith
/-- Elastic case `restitutionBeta 1 = 1`. -/
@[simp] theorem restitutionBeta_one : restitutionBeta 1 = 1 := by simp [restitutionBeta]

/-- Pre-collisional mixing parameter `γ = (1 + 1 / α) / 2`. -/
def restitutionGamma (α : ℝ) : ℝ := (1 + 1 / α) / 2
/-- Definitional expansion of `restitutionGamma`. -/
theorem restitutionGamma_def (α : ℝ) : restitutionGamma α = (1 + 1 / α) / 2 := rfl
/-- Relation `restitutionGamma α = restitutionBeta α / α` for `α ≠ 0`. -/
theorem restitutionGamma_eq_div {α : ℝ} (hα : α ≠ 0) :
    restitutionGamma α = restitutionBeta α / α := by
  simp only [restitutionGamma, restitutionBeta]; field_simp [hα]; ring
/-- Lower bound `1 ≤ restitutionGamma α` for `0 < α ≤ 1`. -/
theorem one_le_restitutionGamma {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    1 ≤ restitutionGamma α := by
  rw [restitutionGamma_def]; linarith [one_le_div hα_pos |>.mpr hα_le]
/-- Elastic case `restitutionGamma 1 = 1`. -/
@[simp] theorem restitutionGamma_one : restitutionGamma 1 = 1 := by simp [restitutionGamma]

section VelocityMaps
variable (α : ℝ) (v vStar n σ : EuclideanSpace ℝ (Fin 3))

/-- First post-collisional velocity `v' = v - (β * ⟪v - v_*, n⟫_ℝ) • n`. -/
def inelasticPostVel : EuclideanSpace ℝ (Fin 3) := v - (restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n
/-- Definitional expansion of `inelasticPostVel`. -/
theorem inelasticPostVel_def :
    inelasticPostVel α v vStar n = v - (restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n := rfl
/-- Evaluation formula for `inelasticPostVel`. -/
@[simp, grind =] theorem inelasticPostVel_apply :
    inelasticPostVel α v vStar n = v - (restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n := rfl

/-- Second post-collisional velocity `v_*' = v_* + (β * ⟪v - v_*, n⟫_ℝ) • n`. -/
def inelasticPostVelStar : EuclideanSpace ℝ (Fin 3) :=
  vStar + (restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n
/-- Definitional expansion of `inelasticPostVelStar`. -/
theorem inelasticPostVelStar_def :
    inelasticPostVelStar α v vStar n = vStar + (restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n := rfl
/-- Evaluation formula for `inelasticPostVelStar`. -/
@[simp, grind =] theorem inelasticPostVelStar_apply :
    inelasticPostVelStar α v vStar n = vStar + (restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n := rfl

/-- First post-collisional velocity in `σ`-coordinates. -/
def inelasticPostVelSigma : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (v + vStar) + ((1 - restitutionBeta α) / 2) • (v - vStar) +
    (restitutionBeta α / 2 * ‖v - vStar‖) • σ
/-- Definitional expansion of `inelasticPostVelSigma`. -/
theorem inelasticPostVelSigma_def : inelasticPostVelSigma α v vStar σ =
    (1 / 2 : ℝ) • (v + vStar) + ((1 - restitutionBeta α) / 2) • (v - vStar) +
      (restitutionBeta α / 2 * ‖v - vStar‖) • σ := rfl
/-- Evaluation formula for `inelasticPostVelSigma`. -/
@[simp, grind =] theorem inelasticPostVelSigma_apply : inelasticPostVelSigma α v vStar σ =
    (1 / 2 : ℝ) • (v + vStar) + ((1 - restitutionBeta α) / 2) • (v - vStar) +
      (restitutionBeta α / 2 * ‖v - vStar‖) • σ := rfl

/-- Second post-collisional velocity in `σ`-coordinates. -/
def inelasticPostVelStarSigma : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (v + vStar) - ((1 - restitutionBeta α) / 2) • (v - vStar) -
    (restitutionBeta α / 2 * ‖v - vStar‖) • σ
/-- Definitional expansion of `inelasticPostVelStarSigma`. -/
theorem inelasticPostVelStarSigma_def : inelasticPostVelStarSigma α v vStar σ =
    (1 / 2 : ℝ) • (v + vStar) - ((1 - restitutionBeta α) / 2) • (v - vStar) -
      (restitutionBeta α / 2 * ‖v - vStar‖) • σ := rfl
/-- Evaluation formula for `inelasticPostVelStarSigma`. -/
@[simp, grind =] theorem inelasticPostVelStarSigma_apply :
    inelasticPostVelStarSigma α v vStar σ =
      (1 / 2 : ℝ) • (v + vStar) - ((1 - restitutionBeta α) / 2) • (v - vStar) -
        (restitutionBeta α / 2 * ‖v - vStar‖) • σ := rfl

/-- First pre-collisional velocity `'v = v - (γ * ⟪v - v_*, n⟫_ℝ) • n`. -/
def inelasticPreVel : EuclideanSpace ℝ (Fin 3) := v - (restitutionGamma α * ⟪v - vStar, n⟫_ℝ) • n
/-- Definitional expansion of `inelasticPreVel`. -/
theorem inelasticPreVel_def :
    inelasticPreVel α v vStar n = v - (restitutionGamma α * ⟪v - vStar, n⟫_ℝ) • n := rfl
/-- Evaluation formula for `inelasticPreVel`. -/
@[simp, grind =] theorem inelasticPreVel_apply :
    inelasticPreVel α v vStar n = v - (restitutionGamma α * ⟪v - vStar, n⟫_ℝ) • n := rfl

/-- Second pre-collisional velocity `'v_* = v_* + (γ * ⟪v - v_*, n⟫_ℝ) • n`. -/
def inelasticPreVelStar : EuclideanSpace ℝ (Fin 3) :=
  vStar + (restitutionGamma α * ⟪v - vStar, n⟫_ℝ) • n
/-- Definitional expansion of `inelasticPreVelStar`. -/
theorem inelasticPreVelStar_def :
    inelasticPreVelStar α v vStar n = vStar + (restitutionGamma α * ⟪v - vStar, n⟫_ℝ) • n := rfl
/-- Evaluation formula for `inelasticPreVelStar`. -/
@[simp, grind =] theorem inelasticPreVelStar_apply :
    inelasticPreVelStar α v vStar n = vStar + (restitutionGamma α * ⟪v - vStar, n⟫_ℝ) • n := rfl

/-- First pre-collisional velocity in `σ`-coordinates. -/
def inelasticPreVelSigma : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (v + vStar) + ((1 - restitutionGamma α) / 2) • (v - vStar) +
    (restitutionGamma α / 2 * ‖v - vStar‖) • σ
/-- Definitional expansion of `inelasticPreVelSigma`. -/
theorem inelasticPreVelSigma_def : inelasticPreVelSigma α v vStar σ =
    (1 / 2 : ℝ) • (v + vStar) + ((1 - restitutionGamma α) / 2) • (v - vStar) +
      (restitutionGamma α / 2 * ‖v - vStar‖) • σ := rfl
/-- Evaluation formula for `inelasticPreVelSigma`. -/
@[simp, grind =] theorem inelasticPreVelSigma_apply : inelasticPreVelSigma α v vStar σ =
    (1 / 2 : ℝ) • (v + vStar) + ((1 - restitutionGamma α) / 2) • (v - vStar) +
      (restitutionGamma α / 2 * ‖v - vStar‖) • σ := rfl

/-- Second pre-collisional velocity in `σ`-coordinates. -/
def inelasticPreVelStarSigma : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (v + vStar) - ((1 - restitutionGamma α) / 2) • (v - vStar) -
    (restitutionGamma α / 2 * ‖v - vStar‖) • σ
/-- Definitional expansion of `inelasticPreVelStarSigma`. -/
theorem inelasticPreVelStarSigma_def : inelasticPreVelStarSigma α v vStar σ =
    (1 / 2 : ℝ) • (v + vStar) - ((1 - restitutionGamma α) / 2) • (v - vStar) -
      (restitutionGamma α / 2 * ‖v - vStar‖) • σ := rfl
/-- Evaluation formula for `inelasticPreVelStarSigma`. -/
@[simp, grind =] theorem inelasticPreVelStarSigma_apply :
    inelasticPreVelStarSigma α v vStar σ =
      (1 / 2 : ℝ) • (v + vStar) - ((1 - restitutionGamma α) / 2) • (v - vStar) -
        (restitutionGamma α / 2 * ‖v - vStar‖) • σ := rfl

/-- Momentum conservation `v' + v_*' = v + v_*` in `n`-coordinates. -/
theorem inelasticPostVel_add_star :
    inelasticPostVel α v vStar n + inelasticPostVelStar α v vStar n = v + vStar := by
  dsimp only [inelasticPostVel, inelasticPostVelStar]; abel
/-- Momentum conservation `v' + v_*' = v + v_*` in `σ`-coordinates. -/
theorem inelasticPostVelSigma_add_star :
    inelasticPostVelSigma α v vStar σ + inelasticPostVelStarSigma α v vStar σ = v + vStar := by
  dsimp only [inelasticPostVelSigma, inelasticPostVelStarSigma]; module
/-- Momentum conservation `'v + 'v_* = v + v_*` for pre-collisional velocities. -/
theorem inelasticPreVel_add_star :
    inelasticPreVel α v vStar n + inelasticPreVelStar α v vStar n = v + vStar := by
  dsimp only [inelasticPreVel, inelasticPreVelStar]; abel
/-- Momentum conservation `'v + 'v_* = v + v_*` for pre-collisional velocities in
`σ`-coordinates. -/
theorem inelasticPreVelSigma_add_star :
    inelasticPreVelSigma α v vStar σ + inelasticPreVelStarSigma α v vStar σ = v + vStar := by
  dsimp only [inelasticPreVelSigma, inelasticPreVelStarSigma]; module
/-- Antipodal invariance `inelasticPostVel α v vStar (-n) = inelasticPostVel α v vStar n`. -/
theorem inelasticPostVel_neg_dir : inelasticPostVel α v vStar (-n) = inelasticPostVel α v vStar n :=
  by simp [inelasticPostVel]
/-- Antipodal invariance of `inelasticPostVelStar` under `n ↦ -n`. -/
theorem inelasticPostVelStar_neg_dir :
    inelasticPostVelStar α v vStar (-n) = inelasticPostVelStar α v vStar n := by
  simp [inelasticPostVelStar]
/-- Antipodal invariance `inelasticPreVel α v vStar (-n) = inelasticPreVel α v vStar n`. -/
theorem inelasticPreVel_neg_dir : inelasticPreVel α v vStar (-n) = inelasticPreVel α v vStar n := by
  simp [inelasticPreVel]
/-- Antipodal invariance of `inelasticPreVelStar` under `n ↦ -n`. -/
theorem inelasticPreVelStar_neg_dir :
    inelasticPreVelStar α v vStar (-n) = inelasticPreVelStar α v vStar n := by
  simp [inelasticPreVelStar]
/-- Particle-swap symmetry `inelasticPostVel α vStar v n = inelasticPostVelStar α v vStar n`. -/
theorem inelasticPostVel_swap : inelasticPostVel α vStar v n = inelasticPostVelStar α v vStar n :=
  by dsimp only [inelasticPostVel, inelasticPostVelStar]
     rw [← neg_sub v vStar, inner_neg_left, mul_neg, neg_smul, sub_neg_eq_add]
/-- Convex interpolation between `v` and elastic `inelasticPostVel 1`. -/
theorem inelasticPostVel_eq_convex_elastic : inelasticPostVel α v vStar n =
    (1 - restitutionBeta α) • v + restitutionBeta α • inelasticPostVel 1 v vStar n := by
  dsimp only [inelasticPostVel]; simp only [restitutionBeta_one, one_mul]; module
/-- Convex interpolation between `vStar` and elastic `inelasticPostVelStar 1`. -/
theorem inelasticPostVelStar_eq_convex_elastic : inelasticPostVelStar α v vStar n =
    (1 - restitutionBeta α) • vStar + restitutionBeta α • inelasticPostVelStar 1 v vStar n := by
  dsimp only [inelasticPostVelStar]; simp only [restitutionBeta_one, one_mul]; module
end VelocityMaps

private lemma collisionPair_sub (c : ℝ) (v vStar n : EuclideanSpace ℝ (Fin 3)) :
    (v - (c * ⟪v - vStar, n⟫_ℝ) • n) - (vStar + (c * ⟪v - vStar, n⟫_ℝ) • n) =
      (v - vStar) - (2 * c * ⟪v - vStar, n⟫_ℝ) • n := by module

private lemma inner_collisionPair_sub {c : ℝ} (v vStar : EuclideanSpace ℝ (Fin 3))
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ⟪(v - (c * ⟪v - vStar, n⟫_ℝ) • n) - (vStar + (c * ⟪v - vStar, n⟫_ℝ) • n), n⟫_ℝ =
      (1 - 2 * c) * ⟪v - vStar, n⟫_ℝ := by
  rw [collisionPair_sub, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]
  simp only [conj_trivial, one_pow, mul_one]; ring

private lemma parallelogram_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) = ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

section NormalDir
variable (α : ℝ) (v vStar : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)}

/-- Normal restitution law `⟪v' - v_*', n⟫_ℝ = -α * ⟪v - v_*, n⟫_ℝ` for unit `n`. -/
theorem inner_inelasticPostVel_sub_eq (hn : ‖n‖ = 1) :
    ⟪inelasticPostVel α v vStar n - inelasticPostVelStar α v vStar n, n⟫_ℝ =
      -α * ⟪v - vStar, n⟫_ℝ := by
  dsimp only [inelasticPostVel, inelasticPostVelStar]
  rw [inner_collisionPair_sub v vStar hn, restitutionBeta]; ring

/-- Tangential preservation for post-collisional velocities and unit `n`. -/
theorem inelasticPostVel_sub_tangential (hn : ‖n‖ = 1) :
    (inelasticPostVel α v vStar n - inelasticPostVelStar α v vStar n) -
        ⟪inelasticPostVel α v vStar n - inelasticPostVelStar α v vStar n, n⟫_ℝ • n =
      (v - vStar) - ⟪v - vStar, n⟫_ℝ • n := by
  rw [inner_inelasticPostVel_sub_eq α v vStar hn]
  dsimp only [inelasticPostVel, inelasticPostVelStar]
  rw [collisionPair_sub, sub_sub, ← add_smul, show 2 * restitutionBeta α * ⟪v - vStar, n⟫_ℝ +
    (-α * ⟪v - vStar, n⟫_ℝ) = ⟪v - vStar, n⟫_ℝ by simp [restitutionBeta]; ring]

/-- Exact kinetic energy loss in `n`-coordinates for unit `n`. -/
theorem norm_sq_inelasticPostVel_add_star_sub (hn : ‖n‖ = 1) :
    ‖inelasticPostVel α v vStar n‖ ^ 2 + ‖inelasticPostVelStar α v vStar n‖ ^ 2 -
        ‖v‖ ^ 2 - ‖vStar‖ ^ 2 = -((1 - α ^ 2) / 2) * ⟪v - vStar, n⟫_ℝ ^ 2 := by
  have hdiff : ‖inelasticPostVel α v vStar n - inelasticPostVelStar α v vStar n‖ ^ 2 =
      ‖v - vStar‖ ^ 2 - (1 - α ^ 2) * ⟪v - vStar, n⟫_ℝ ^ 2 := by
    rw [show inelasticPostVel α v vStar n - inelasticPostVelStar α v vStar n =
        (v - vStar) - (2 * restitutionBeta α * ⟪v - vStar, n⟫_ℝ) • n from
        collisionPair_sub _ _ _ _,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, inner_smul_right,
      restitutionBeta]; ring
  have hp1 := parallelogram_sq (inelasticPostVel α v vStar n) (inelasticPostVelStar α v vStar n)
  have hp2 := parallelogram_sq v vStar
  rw [inelasticPostVel_add_star, hdiff] at hp1; linarith

/-- Non-increase of kinetic energy in `n`-coordinates for `0 ≤ α ≤ 1` and unit `n`. -/
theorem norm_sq_inelasticPostVel_add_star_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (v vStar : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ‖inelasticPostVel α v vStar n‖ ^ 2 + ‖inelasticPostVelStar α v vStar n‖ ^ 2 ≤
      ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
  have hid := norm_sq_inelasticPostVel_add_star_sub α v vStar hn
  have hnn : 0 ≤ ((1 - α ^ 2) / 2) * ⟪v - vStar, n⟫_ℝ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith
end NormalDir

/-- Exact kinetic energy loss in `σ`-coordinates for unit `σ`. -/
theorem norm_sq_inelasticPostVelSigma_add_star_sub (α : ℝ) (v vStar : EuclideanSpace ℝ (Fin 3))
    {σ : EuclideanSpace ℝ (Fin 3)} (hσ : ‖σ‖ = 1) :
    ‖inelasticPostVelSigma α v vStar σ‖ ^ 2 + ‖inelasticPostVelStarSigma α v vStar σ‖ ^ 2 -
        ‖v‖ ^ 2 - ‖vStar‖ ^ 2 =
      -((1 - α ^ 2) / 4) * (‖v - vStar‖ ^ 2 - ‖v - vStar‖ * ⟪v - vStar, σ⟫_ℝ) := by
  have hsub : inelasticPostVelSigma α v vStar σ - inelasticPostVelStarSigma α v vStar σ =
      (1 - restitutionBeta α) • (v - vStar) + (restitutionBeta α * ‖v - vStar‖) • σ := by
    dsimp only [inelasticPostVelSigma, inelasticPostVelStarSigma]; module
  have hdiff : ‖inelasticPostVelSigma α v vStar σ - inelasticPostVelStarSigma α v vStar σ‖ ^ 2 =
      ‖v - vStar‖ ^ 2 - ((1 - α ^ 2) / 2) * (‖v - vStar‖ ^ 2 - ‖v - vStar‖ * ⟪v - vStar, σ⟫_ℝ) := by
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hσ, mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial, restitutionBeta]; ring
  have hp1 := parallelogram_sq (inelasticPostVelSigma α v vStar σ)
    (inelasticPostVelStarSigma α v vStar σ)
  have hp2 := parallelogram_sq v vStar
  rw [inelasticPostVelSigma_add_star, hdiff] at hp1; linarith

/-- Non-increase of kinetic energy in `σ`-coordinates for `0 ≤ α ≤ 1` and unit `σ`. -/
theorem norm_sq_inelasticPostVelSigma_add_star_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (v vStar : EuclideanSpace ℝ (Fin 3)) {σ : EuclideanSpace ℝ (Fin 3)} (hσ : ‖σ‖ = 1) :
    ‖inelasticPostVelSigma α v vStar σ‖ ^ 2 + ‖inelasticPostVelStarSigma α v vStar σ‖ ^ 2 ≤
      ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
  have hid := norm_sq_inelasticPostVelSigma_add_star_sub α v vStar hσ
  have hcs : ⟪v - vStar, σ⟫_ℝ ≤ ‖v - vStar‖ := by
    have := abs_real_inner_le_norm (v - vStar) σ; rw [hσ, mul_one] at this
    exact (le_abs_self _).trans this
  have hnn : 0 ≤ ((1 - α ^ 2) / 4) * (‖v - vStar‖ ^ 2 - ‖v - vStar‖ * ⟪v - vStar, σ⟫_ℝ) :=
    mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg (v - vStar)])
  linarith

section PreInverse
variable {α : ℝ} (hα : α ≠ 0) (v vStar : EuclideanSpace ℝ (Fin 3))
  {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
include hα hn

/-- Pre-collisional normal restitution law `⟪'v - 'v_*, n⟫_ℝ = -(1 / α) * ⟪v - v_*, n⟫_ℝ`. -/
theorem inner_inelasticPreVel_sub_eq :
    ⟪inelasticPreVel α v vStar n - inelasticPreVelStar α v vStar n, n⟫_ℝ =
      -(1 / α) * ⟪v - vStar, n⟫_ℝ := by
  dsimp only [inelasticPreVel, inelasticPreVelStar]
  rw [inner_collisionPair_sub v vStar hn, restitutionGamma]; field_simp [hα]; ring
/-- Pre-collisional tangential preservation for `α ≠ 0` and unit `n`. -/
theorem inelasticPreVel_sub_tangential :
    (inelasticPreVel α v vStar n - inelasticPreVelStar α v vStar n) -
        ⟪inelasticPreVel α v vStar n - inelasticPreVelStar α v vStar n, n⟫_ℝ • n =
      (v - vStar) - ⟪v - vStar, n⟫_ℝ • n := by
  rw [inner_inelasticPreVel_sub_eq hα v vStar hn]
  dsimp only [inelasticPreVel, inelasticPreVelStar]
  rw [collisionPair_sub, sub_sub, ← add_smul, show 2 * restitutionGamma α * ⟪v - vStar, n⟫_ℝ +
    (-(1 / α) * ⟪v - vStar, n⟫_ℝ) = ⟪v - vStar, n⟫_ℝ by
      simp [restitutionGamma]; field_simp [hα]; ring]
/-- Left inverse `'v(v', v_*') = v` for `α ≠ 0` and unit `n`. -/
theorem inelasticPreVel_post :
    inelasticPreVel α (inelasticPostVel α v vStar n) (inelasticPostVelStar α v vStar n) n = v := by
  rw [inelasticPreVel_apply, inner_inelasticPostVel_sub_eq α v vStar hn, inelasticPostVel_apply,
    show restitutionGamma α * (-α * ⟪v - vStar, n⟫_ℝ) = -(restitutionBeta α * ⟪v - vStar, n⟫_ℝ)
      by rw [restitutionGamma_eq_div hα]; field_simp [hα], neg_smul, sub_neg_eq_add, sub_add_cancel]
/-- Left inverse `'v_*(v', v_*') = v_*` for `α ≠ 0` and unit `n`. -/
theorem inelasticPreVelStar_post :
    inelasticPreVelStar α (inelasticPostVel α v vStar n) (inelasticPostVelStar α v vStar n) n =
      vStar := by
  rw [inelasticPreVelStar_apply, inner_inelasticPostVel_sub_eq α v vStar hn,
    inelasticPostVelStar_apply,
    show restitutionGamma α * (-α * ⟪v - vStar, n⟫_ℝ) = -(restitutionBeta α * ⟪v - vStar, n⟫_ℝ)
      by rw [restitutionGamma_eq_div hα]; field_simp [hα], neg_smul, add_neg_cancel_right]
/-- Right inverse `v'('v, 'v_*) = v` for `α ≠ 0` and unit `n`. -/
theorem inelasticPostVel_pre :
    inelasticPostVel α (inelasticPreVel α v vStar n) (inelasticPreVelStar α v vStar n) n = v := by
  rw [inelasticPostVel_apply, inner_inelasticPreVel_sub_eq hα v vStar hn, inelasticPreVel_apply,
    show restitutionBeta α * (-(1 / α) * ⟪v - vStar, n⟫_ℝ) =
      -(restitutionGamma α * ⟪v - vStar, n⟫_ℝ) by rw [restitutionGamma_eq_div hα]; ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]
/-- Right inverse `v_*'('v, 'v_*) = v_*` for `α ≠ 0` and unit `n`. -/
theorem inelasticPostVelStar_pre :
    inelasticPostVelStar α (inelasticPreVel α v vStar n) (inelasticPreVelStar α v vStar n) n =
      vStar := by
  rw [inelasticPostVelStar_apply, inner_inelasticPreVel_sub_eq hα v vStar hn,
    inelasticPreVelStar_apply,
    show restitutionBeta α * (-(1 / α) * ⟪v - vStar, n⟫_ℝ) =
      -(restitutionGamma α * ⟪v - vStar, n⟫_ℝ) by rw [restitutionGamma_eq_div hα]; ring,
    neg_smul, add_neg_cancel_right]
end PreInverse

/-- Continuous `ℝ`-linear equivalence `(v, v_*) ↦ (v', v_*')` with inverse `('v, 'v_*)`. -/
def inelasticCollisionCLE {α : ℝ} (hα : α ≠ 0) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (inelasticPostVel α p.1 p.2 n, inelasticPostVelStar α p.1 p.2 n)
      map_add' := fun p q ↦ Prod.ext
        (by simp [add_sub_add_comm, inner_add_left, mul_add, add_smul])
        (by simp [add_sub_add_comm, inner_add_left, mul_add, add_smul]; abel)
      map_smul' := fun k p ↦ Prod.ext
        (by simp only [inelasticPostVel_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
            rw [← smul_sub, inner_smul_left, conj_trivial, ← mul_assoc, mul_comm _ k, mul_assoc,
              mul_smul, smul_sub])
        (by simp only [inelasticPostVelStar_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
            rw [← smul_sub, inner_smul_left, conj_trivial, ← mul_assoc, mul_comm _ k, mul_assoc,
              mul_smul, smul_add])
      invFun := fun p ↦ (inelasticPreVel α p.1 p.2 n, inelasticPreVelStar α p.1 p.2 n)
      left_inv := fun p ↦ Prod.ext (inelasticPreVel_post hα p.1 p.2 hn)
        (inelasticPreVelStar_post hα p.1 p.2 hn)
      right_inv := fun p ↦ Prod.ext (inelasticPostVel_pre hα p.1 p.2 hn)
        (inelasticPostVelStar_pre hα p.1 p.2 hn) }
/-- Forward evaluation of `inelasticCollisionCLE`. -/
@[simp, grind =] theorem inelasticCollisionCLE_apply {α : ℝ} (hα : α ≠ 0)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    inelasticCollisionCLE hα hn p =
      (inelasticPostVel α p.1 p.2 n, inelasticPostVelStar α p.1 p.2 n) := rfl
/-- Inverse evaluation of `inelasticCollisionCLE`. -/
@[simp, grind =] theorem inelasticCollisionCLE_symm_apply {α : ℝ} (hα : α ≠ 0)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (inelasticCollisionCLE hα hn).symm p =
      (inelasticPreVel α p.1 p.2 n, inelasticPreVelStar α p.1 p.2 n) := rfl

private lemma det_inelasticCollisionCLE {α : ℝ} (hα : α ≠ 0) {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) : LinearMap.det ((inelasticCollisionCLE hα hn).toLinearEquiv :
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) = -α := by
  let S : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun W ↦ W - ((1 + α) * ⟪W, n⟫_ℝ) • n
      map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_sub]
        rw [inner_smul_left, conj_trivial, ← mul_assoc, mul_comm _ c, mul_assoc, mul_smul] }
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ n
  let eK := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  have hS_conj : eK.symm.toLinearMap ∘ₗ S ∘ₗ eK.symm.symm.toLinearMap =
      LinearMap.prodMap ((-α) • LinearMap.id) LinearMap.id := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ eK.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      eK.apply_symm_apply, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    change S (↑x + ↑y) = ↑((-α) • x) + ↑y
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul]
    rw [← hc, inner_add_left, hy, add_zero, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]; module
  have hdet_S : LinearMap.det S = -α := by
    rw [← LinearMap.det_conj S eK.symm, hS_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_span_singleton (by
        intro h0; rw [h0, norm_zero] at hn; norm_num at hn), pow_one]
  let C : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun p ↦ ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2)
      map_add' := fun p q ↦ Prod.ext (by simp [smul_add]; abel) (by simp; abel)
      map_smul' := fun c p ↦ Prod.ext (by simp [smul_add, smul_comm c]) (by simp [smul_sub])
      invFun := fun q ↦ (q.1 + (1 / 2 : ℝ) • q.2, q.1 - (1 / 2 : ℝ) • q.2)
      left_inv := fun _ ↦ Prod.ext (by dsimp only; module) (by dsimp only; module)
      right_inv := fun _ ↦ Prod.ext (by dsimp only; module) (by dsimp only; module) }
  have hT_conj : C.toLinearMap ∘ₗ ((inelasticCollisionCLE hα hn).toLinearEquiv :
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] _) ∘ₗ C.symm.toLinearMap =
      LinearMap.prodMap LinearMap.id S := by
    refine LinearMap.ext fun ⟨U, W⟩ ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearMap.prodMap_apply, LinearMap.id_apply]
    rw [inelasticCollisionCLE_apply, show (C.symm (U, W)).1 = U + (1 / 2 : ℝ) • W from rfl,
      show (C.symm (U, W)).2 = U - (1 / 2 : ℝ) • W from rfl]
    refine Prod.ext (by
      change (1 / 2 : ℝ) • (inelasticPostVel α _ _ n + inelasticPostVelStar α _ _ n) = U
      rw [inelasticPostVel_add_star]; module) (by
      change inelasticPostVel α _ _ n - inelasticPostVelStar α _ _ n = S W
      dsimp only [inelasticPostVel, inelasticPostVelStar]; simp only [S, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [show (U + (1 / 2 : ℝ) • W) - (U - (1 / 2 : ℝ) • W) = W by module, restitutionBeta,
        show (1 + α) * ⟪W, n⟫_ℝ = (1 + α) / 2 * ⟪W, n⟫_ℝ + (1 + α) / 2 * ⟪W, n⟫_ℝ by ring,
        add_smul]; module)
  rw [← LinearMap.det_conj _ C, hT_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hdet_S]

private lemma map_cle_prod_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {d : ℝ} (hdet : LinearMap.det (e.symm : E →ₗ[ℝ] E) = d) :
    Measure.map e μ = ENNReal.ofReal |d| • μ := Measure.ext fun s hs ↦ by
  rw [Measure.map_apply e.continuous.measurable hs, smul_apply, smul_eq_mul,
    Measure.addHaar_preimage_continuousLinearEquiv μ e s, hdet]

/-- Pushforward of `volume.prod volume` under `inelasticCollisionCLE` is scaled by `1 / α`. -/
theorem map_inelasticCollisionCLE {α : ℝ} (hα : 0 < α) {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) : Measure.map (inelasticCollisionCLE hα.ne' hn) (volume.prod volume) =
      ENNReal.ofReal (1 / α) • (volume.prod volume) := by
  let f := (inelasticCollisionCLE hα.ne' hn).toLinearEquiv.toLinearMap
  let g := (inelasticCollisionCLE hα.ne' hn).symm.toLinearEquiv.toLinearMap
  have hdet_symm : LinearMap.det g = -(1 / α) := by
    have hmul : LinearMap.det f * LinearMap.det g = 1 := by
      rw [← LinearMap.det_comp, show f.comp g = LinearMap.id from LinearMap.ext fun p ↦
        (inelasticCollisionCLE hα.ne' hn).apply_symm_apply p, LinearMap.det_id]
    rw [det_inelasticCollisionCLE hα.ne' hn] at hmul; field_simp [hα.ne'] at hmul ⊢; linarith
  have : (volume.prod volume :
      Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  simpa [abs_neg, abs_inv, abs_of_pos hα] using
    map_cle_prod_volume (volume.prod volume) (inelasticCollisionCLE hα.ne' hn) (d := -(1 / α))
      hdet_symm

/-- Pushforward of `volume.prod volume` under `symm` of `inelasticCollisionCLE` is scaled by `α`. -/
theorem map_inelasticCollisionCLE_symm {α : ℝ} (hα : 0 < α) {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) : Measure.map (inelasticCollisionCLE hα.ne' hn).symm (volume.prod volume) =
      ENNReal.ofReal α • (volume.prod volume) := by
  have hdet : LinearMap.det ((inelasticCollisionCLE hα.ne' hn).symm.symm.toLinearEquiv.toLinearMap)
      = -α := by rw [ContinuousLinearEquiv.symm_symm]; exact det_inelasticCollisionCLE hα.ne' hn
  have : (volume.prod volume :
      Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  simpa [abs_neg, abs_of_pos hα] using
    map_cle_prod_volume (volume.prod volume) (inelasticCollisionCLE hα.ne' hn).symm (d := -α) hdet

section IntegralChangeOfVars
variable {α : ℝ} (hα : 0 < α) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)

/-- Exact Lebesgue `lintegral` change-of-variables under `inelasticCollisionCLE`. -/
theorem lintegral_comp_inelasticCollisionCLE
    {F : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (inelasticCollisionCLE hα.ne' hn p) ∂(volume.prod volume) =
      ENNReal.ofReal (1 / α) * ∫⁻ q, F q ∂(volume.prod volume) := by
  rw [← lintegral_map hF (inelasticCollisionCLE hα.ne' hn).continuous.measurable,
    map_inelasticCollisionCLE hα hn, lintegral_smul_measure, smul_eq_mul]

/-- Exact Lebesgue `lintegral` change-of-variables under `symm` of `inelasticCollisionCLE`. -/
theorem lintegral_comp_inelasticCollisionCLE_symm
    {F : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F ((inelasticCollisionCLE hα.ne' hn).symm q) ∂(volume.prod volume) =
      ENNReal.ofReal α * ∫⁻ p, F p ∂(volume.prod volume) := by
  rw [← lintegral_map hF (inelasticCollisionCLE hα.ne' hn).symm.continuous.measurable,
    map_inelasticCollisionCLE_symm hα hn, lintegral_smul_measure, smul_eq_mul]

private lemma abs_inner_inelasticCollisionCLE
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    |⟪(inelasticCollisionCLE hα.ne' hn p).1 - (inelasticCollisionCLE hα.ne' hn p).2, n⟫_ℝ| =
      α * |⟪p.1 - p.2, n⟫_ℝ| := by
  rw [inelasticCollisionCLE_apply, inner_inelasticPostVel_sub_eq α p.1 p.2 hn,
    abs_mul, abs_neg, abs_of_pos hα]

/-- Weighted `lintegral` pre-post identity with `1 / α ^ 2` Jacobian factor. -/
theorem lintegral_abs_inner_comp_inelasticCollisionCLE
    {F : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, ENNReal.ofReal |⟪p.1 - p.2, n⟫_ℝ| * F (inelasticCollisionCLE hα.ne' hn p)
        ∂(volume.prod volume) =
      ENNReal.ofReal (1 / α ^ 2) *
        ∫⁻ q, ENNReal.ofReal |⟪q.1 - q.2, n⟫_ℝ| * F q ∂(volume.prod volume) := by
  let G : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal |⟪q.1 - q.2, n⟫_ℝ| * F q
  have hG_meas : Measurable G := (ENNReal.continuous_ofReal.comp
    ((continuous_fst.sub continuous_snd).inner continuous_const).abs).measurable.mul hF
  have hfn : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal |⟪p.1 - p.2, n⟫_ℝ| * F (inelasticCollisionCLE hα.ne' hn p)) =
      fun p ↦ ENNReal.ofReal (1 / α) * G (inelasticCollisionCLE hα.ne' hn p) :=
    funext fun p ↦ by
      dsimp only [G]; rw [← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hα.le),
        abs_inner_inelasticCollisionCLE hα hn p]; congr 2; field_simp [hα.ne']
  have hmeas : Measurable (fun p ↦ G (inelasticCollisionCLE hα.ne' hn p)) :=
    hG_meas.comp (inelasticCollisionCLE hα.ne' hn).continuous.measurable
  rw [hfn, lintegral_const_mul _ hmeas, lintegral_comp_inelasticCollisionCLE hα hn hG_meas,
    ← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hα.le)]; congr 2; ring

/-- Weighted Bochner `integral` pre-post identity with `1 / α ^ 2` Jacobian factor. -/
theorem integral_abs_inner_comp_inelasticCollisionCLE
    (F : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ) :
    ∫ p, |⟪p.1 - p.2, n⟫_ℝ| * F (inelasticCollisionCLE hα.ne' hn p) ∂(volume.prod volume) =
      (1 / α ^ 2) * ∫ q, |⟪q.1 - q.2, n⟫_ℝ| * F q ∂(volume.prod volume) := by
  let G : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ :=
    fun q ↦ |⟪q.1 - q.2, n⟫_ℝ| * F q
  have hfn : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      |⟪p.1 - p.2, n⟫_ℝ| * F (inelasticCollisionCLE hα.ne' hn p)) =
      fun p ↦ (1 / α) * G (inelasticCollisionCLE hα.ne' hn p) := funext fun p ↦ by
    dsimp only [G]; rw [abs_inner_inelasticCollisionCLE hα hn p]; field_simp [hα.ne']
  have hmap := ((inelasticCollisionCLE hα.ne' hn).toHomeomorph.measurableEmbedding.integral_map
    (μ := volume.prod volume) G).symm
  rw [ContinuousLinearEquiv.coe_toHomeomorph, map_inelasticCollisionCLE hα hn,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr hα.le)] at hmap
  rw [hfn, integral_const_mul, hmap, ← mul_assoc]; congr 1; ring

include hα hn in
/-- Weighted Bochner `integral` change of variables into pre-collisional velocities `('v, 'v_*)`. -/
theorem integral_abs_inner_preVel_eq
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ p, |⟪p.1 - p.2, n⟫_ℝ| * F (inelasticPreVel α p.1 p.2 n) (inelasticPreVelStar α p.1 p.2 n)
        ∂(volume.prod volume) =
      α ^ 2 * ∫ p, |⟪p.1 - p.2, n⟫_ℝ| * F p.1 p.2 ∂(volume.prod volume) := by
  let G : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ :=
    fun q ↦ F (inelasticPreVel α q.1 q.2 n) (inelasticPreVelStar α q.1 q.2 n)
  have hcle := integral_abs_inner_comp_inelasticCollisionCLE hα hn G
  have hcancel : ∀ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      G (inelasticCollisionCLE hα.ne' hn p) = F p.1 p.2 := fun p ↦ by
    dsimp only [G]; rw [inelasticCollisionCLE_apply, inelasticPreVel_post hα.ne' p.1 p.2 hn,
      inelasticPreVelStar_post hα.ne' p.1 p.2 hn]
  simp_rw [hcancel] at hcle
  have hmul := congrArg (α ^ 2 * ·) hcle
  rw [← mul_assoc, show α ^ 2 * (1 / α ^ 2) = 1 by field_simp [hα.ne'], one_mul] at hmul
  exact hmul.symm

end IntegralChangeOfVars

end InelasticKinematics

end Papers.arxiv_2406_15077

end
