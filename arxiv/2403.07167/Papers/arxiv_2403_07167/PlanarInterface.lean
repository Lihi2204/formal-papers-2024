module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyue Elita Li, Feng Zhu, Jizhong Yang,
   "Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic
   arrivals", arXiv:2403.07167 (v1), https://arxiv.org/abs/2403.07167v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Planar Interface Stationary Phase Analysis (Section 2.3.2)

Formalization of Section 2.3.2 ("Planar interface in a homogeneous medium") and Figures
`fig:PlaneS` and `fig:Pl_SPZ` of Li, Zhu, and Yang, *Stationary phase analysis of ambient noise
cross-correlations: Focusing on non-ballistic arrivals*, `arXiv:2403.07167v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

- `reflectorTangent`, `reflectorNormal`, `onReflector`, `receiverHeight`: orthonormal interface
  frame and same-side / non-interception equivalence (`sameSide_iff_no_segment_intercept`).
- `mirrorReceiver1`, `mirrorReceiver2`, `specularPoint`: mirror receivers `R'₁, R'₂` and
  specular point `P` (`fig:Pl_SPZ`), with `mirror_dist_eq_path_sum` and
  `mirror_dist_le_path_sum`.
- `incidentAngle`, `reflectedWaveAngle`, `waveDir`: Snell's law and Householder reflection
  `waveDir_reflected_eq_reflect`.
- `planarPhase`, `stationaryAngle`, `planarReversePhase`: stationary angle uniqueness
  (`existsUnique_stationaryAngle`), `\label{Plane-u2-time}` and `\label{Single-PlaneS}`
  (`planarPhase_at_stationary_eq`), reverse branch `R₂ → P → R₁`, post-ballistic bound
  (`ballistic_lt_planarStationaryLag`), and zero precursory cross-talk
  (`planarReflSelfCorr_stationary_iff`).
- `normalIntercept`, `specularNormalIntercept`: unique solution of the repaired Law-of-Sines
  system (`angleSystem_lawOfSines_iff_unique`, `angleSystem_tangent_iff_unique`).

## Formalization Notes

In `agujournaltemplate.tex`:
1. Line 326 prints `y = \tan(\alpha) x + b` whereas Figure `fig:PlaneS` dips downward to the
   right (`x sin α + y cos α + H = 0`, i.e. `y = -tan(α) x - H / cos α`), matching
   `\label{inciangle}` (`β = θ + α`) and `\label{refangle}` (`θ' = π - (θ + 2α)`).
2. Lines 340–341 print `\sin(\pi/2 - \theta)` and
   `\sin(\theta' - \pi/2)` instead of `\sin(\pi/2 - \alpha)` and `\sin(\pi/2 + \alpha)`;
   repaired in `angleSystem_lawOfSines_iff_unique` and refuted in
   `angleSystem_lit_typo_counterexample`.
3. Line 365 writes "recorded by `R₂`" where `R₁` records the reverse branch `R₂ → P → R₁`
   (`fig:Pl_SPZ`, `planarReversePhase_at_stationary`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_07167

section ReflectorGeometry

/-- Point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem vec2_def : vec2 = fun x y : ℝ ↦ WithLp.toLp 2 ![x, y] := by rfl

@[simp] theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := by rfl
@[simp] theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := by rfl

private theorem vec2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private theorem inner_eq_coords (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private theorem norm_eq_sqrt_coords (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

/-- Unit tangent `(cos α, -sin α)` dipping downward to the right (`fig:PlaneS`). -/
def reflectorTangent (α : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (Real.cos α) (-Real.sin α)

theorem reflectorTangent_def :
    reflectorTangent = fun α ↦ vec2 (Real.cos α) (-Real.sin α) := by rfl

@[simp] theorem reflectorTangent_apply (α : ℝ) :
    reflectorTangent α = vec2 (Real.cos α) (-Real.sin α) := by rfl

/-- Unit normal `(sin α, cos α)` toward the upper half-plane (`fig:PlaneS`). -/
def reflectorNormal (α : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (Real.sin α) (Real.cos α)

theorem reflectorNormal_def :
    reflectorNormal = fun α ↦ vec2 (Real.sin α) (Real.cos α) := by rfl

@[simp] theorem reflectorNormal_apply (α : ℝ) :
    reflectorNormal α = vec2 (Real.sin α) (Real.cos α) := by rfl

/-- `reflectorTangent α` has unit norm. -/
theorem norm_reflectorTangent (α : ℝ) : ‖reflectorTangent α‖ = 1 := by
  rw [norm_eq_sqrt_coords, reflectorTangent_apply]
  simp only [vec2_apply_zero, vec2_apply_one, neg_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- `reflectorNormal α` has unit norm. -/
theorem norm_reflectorNormal (α : ℝ) : ‖reflectorNormal α‖ = 1 := by
  rw [norm_eq_sqrt_coords, reflectorNormal_apply]
  simp only [vec2_apply_zero, vec2_apply_one, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- `reflectorTangent α` and `reflectorNormal α` are orthogonal. -/
theorem inner_reflectorTangent_reflectorNormal (α : ℝ) :
    inner ℝ (reflectorTangent α) (reflectorNormal α) = 0 := by
  rw [inner_eq_coords, reflectorTangent_apply, reflectorNormal_apply]
  simp only [vec2_apply_zero, vec2_apply_one]; ring

private theorem inner_tn_add_left (a b α : ℝ) :
    inner ℝ (a • reflectorTangent α + b • reflectorNormal α) (reflectorTangent α) = a := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_reflectorTangent, real_inner_comm (reflectorTangent α) (reflectorNormal α),
    inner_reflectorTangent_reflectorNormal]
  ring

private theorem inner_tn_add_right (a b α : ℝ) :
    inner ℝ (a • reflectorTangent α + b • reflectorNormal α) (reflectorNormal α) = b := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_reflectorNormal, inner_reflectorTangent_reflectorNormal]
  ring

private theorem inner_tn_pair (a₁ b₁ a₂ b₂ α : ℝ) :
    inner ℝ (a₁ • reflectorTangent α + b₁ • reflectorNormal α)
      (a₂ • reflectorTangent α + b₂ • reflectorNormal α) = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_tn_add_left, inner_tn_add_right]
  ring

private theorem norm_tn_sq (u : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ‖u‖ ^ 2 = inner ℝ u (reflectorTangent α) ^ 2 + inner ℝ u (reflectorNormal α) ^ 2 := by
  rw [norm_eq_sqrt_coords, Real.sq_sqrt (by positivity), inner_eq_coords, inner_eq_coords,
    reflectorTangent_apply, reflectorNormal_apply]
  simp only [vec2_apply_zero, vec2_apply_one]
  calc
    u 0 ^ 2 + u 1 ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (Real.sin α ^ 2 + Real.cos α ^ 2) := by
      rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = (u 0 * Real.cos α + u 1 * -Real.sin α) ^ 2 +
        (u 0 * Real.sin α + u 1 * Real.cos α) ^ 2 := by ring

private theorem norm_tn_add (a b α : ℝ) :
    ‖a • reflectorTangent α + b • reflectorNormal α‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    norm_tn_sq _ α, inner_tn_add_left, inner_tn_add_right]

private theorem vec2_tn (x α : ℝ) :
    vec2 x 0 =
      (x * Real.cos α) • reflectorTangent α + (x * Real.sin α) • reflectorNormal α := by
  apply vec2_ext <;> simp only [reflectorTangent_apply, reflectorNormal_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one]
  · calc
      x = x * (Real.sin α ^ 2 + Real.cos α ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = x * Real.cos α * Real.cos α + x * Real.sin α * Real.sin α := by ring
  · ring

/-- Planar reflector locus `x sin α + y cos α + H = 0` (`fig:PlaneS`). -/
def onReflector (α H : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 * Real.sin α + p 1 * Real.cos α + H = 0

theorem onReflector_def :
    onReflector = fun α H p ↦ p 0 * Real.sin α + p 1 * Real.cos α + H = 0 := by rfl

@[simp] theorem onReflector_apply (α H : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    onReflector α H p ↔ p 0 * Real.sin α + p 1 * Real.cos α + H = 0 := by rfl

/-- Inner-product characterization of `onReflector`. -/
theorem onReflector_iff_inner (α H : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    onReflector α H p ↔ inner ℝ p (reflectorNormal α) + H = 0 := by
  rw [onReflector_apply, inner_eq_coords, reflectorNormal_apply]
  simp only [vec2_apply_zero, vec2_apply_one]

/-- Slope-intercept characterization `y = -tan(α) x - H / cos α` when `cos α ≠ 0`. -/
theorem onReflector_iff_eq_y {α : ℝ} (hα : Real.cos α ≠ 0) (H : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    onReflector α H p ↔ p 1 = -Real.tan α * p 0 - H / Real.cos α := by
  rw [onReflector_apply, Real.tan_eq_sin_div_cos]
  constructor
  · intro hp; field_simp [hα]; linarith
  · intro hp
    have hmul : p 1 * Real.cos α = -Real.sin α * p 0 - H := by
      calc p 1 * Real.cos α = (-(Real.sin α / Real.cos α) * p 0 - H / Real.cos α) * Real.cos α
            := by rw [hp]
        _ = -Real.sin α * p 0 - H := by field_simp [hα]
    linarith

/-- Signed perpendicular distance `h = x sin α + H` from receiver `(x, 0)` to the reflector. -/
def receiverHeight (x α H : ℝ) : ℝ := x * Real.sin α + H

theorem receiverHeight_def : receiverHeight = fun x α H ↦ x * Real.sin α + H := by rfl

@[simp] theorem receiverHeight_apply (x α H : ℝ) :
    receiverHeight x α H = x * Real.sin α + H := by rfl

/-- Orthogonal projection of `(x, 0)` onto the reflector lies on `onReflector α H` at Euclidean
distance `|receiverHeight x α H|`. -/
theorem receiver_proj_onReflector (x α H : ℝ) :
    let q := vec2 x 0 - receiverHeight x α H • reflectorNormal α
    onReflector α H q ∧ dist (vec2 x 0) q = |receiverHeight x α H| := by
  intro q
  refine ⟨?_, ?_⟩
  · rw [onReflector_iff_inner, inner_sub_left, vec2_tn x α, inner_tn_add_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_reflectorNormal,
      receiverHeight_apply]
    ring
  · dsimp [q]
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_reflectorNormal, Real.norm_eq_abs,
      mul_one]

/-- Both receivers lie strictly on the same side iff `[R₁, R₂]` avoids the reflector (line 324).
-/
theorem sameSide_iff_no_segment_intercept (x₁ x₂ α H : ℝ) :
    ((0 < receiverHeight x₁ α H ∧ 0 < receiverHeight x₂ α H) ∨
        (receiverHeight x₁ α H < 0 ∧ receiverHeight x₂ α H < 0)) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬onReflector α H ((1 - t) • vec2 x₁ 0 + t • vec2 x₂ 0) := by
  have hseg : ∀ t : ℝ, onReflector α H ((1 - t) • vec2 x₁ 0 + t • vec2 x₂ 0) ↔
      (1 - t) * receiverHeight x₁ α H + t * receiverHeight x₂ α H = 0 := by
    intro t; rw [onReflector_apply, receiverHeight_apply, receiverHeight_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one,
      mul_zero, add_zero]
    constructor <;> intro h <;> linarith
  have hpos : ∀ a b t : ℝ, 0 < a → 0 < b → t ∈ Set.Icc (0 : ℝ) 1 →
      0 < (1 - t) * a + t * b := by
    intro a b t ha hb ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) (mul_pos ht_pos hb)
  have hopp : ∀ a b : ℝ, a < 0 → 0 < b →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * a + t * b = 0 := by
    intro a b ha hb
    refine ⟨-a / (b - a), ⟨(div_pos (neg_pos.mpr ha) (by linarith)).le,
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    field_simp [(show b - a ≠ 0 by linarith)]; ring
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) t ht hpt
    · rw [hseg] at hpt; linarith [hpos _ _ t h₁ h₂ ht]
    · rw [hseg] at hpt; linarith [hpos _ _ t (neg_pos.mpr h₁) (neg_pos.mpr h₂) ht]
  · intro hno
    have h0 : receiverHeight x₁ α H ≠ 0 :=
      fun hz ↦ hno 0 ⟨le_rfl, zero_le_one⟩ (by rw [hseg, hz]; ring)
    have h1 : receiverHeight x₂ α H ≠ 0 :=
      fun hz ↦ hno 1 ⟨zero_le_one, le_rfl⟩ (by rw [hseg, hz]; ring)
    rcases lt_or_gt_of_ne h0 with hn1 | hp1 <;> rcases lt_or_gt_of_ne h1 with hn2 | hp2
    · exact Or.inr ⟨hn1, hn2⟩
    · obtain ⟨t, ht, h0t⟩ := hopp _ _ hn1 hp2
      exact absurd ((hseg t).mpr h0t) (hno t ht)
    · obtain ⟨t, ht, h0t⟩ := hopp _ _ hn2 hp1
      exact absurd ((hseg (1 - t)).mpr (by linarith [h0t]))
        (hno (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
    · exact Or.inl ⟨hp1, hp2⟩

end ReflectorGeometry

section MirrorAndSpecular

/-- Mirror image `R'₁ = R₁ - 2 h₁ n` of receiver `R₁ = (x₁, 0)` (`fig:Pl_SPZ`). -/
def mirrorReceiver1 (x₁ α H : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 x₁ 0 - (2 * receiverHeight x₁ α H) • reflectorNormal α

theorem mirrorReceiver1_def : mirrorReceiver1 =
    fun x₁ α H ↦ vec2 x₁ 0 - (2 * receiverHeight x₁ α H) • reflectorNormal α := by rfl

@[simp] theorem mirrorReceiver1_apply (x₁ α H : ℝ) : mirrorReceiver1 x₁ α H =
    vec2 x₁ 0 - (2 * receiverHeight x₁ α H) • reflectorNormal α := by rfl

/-- Mirror image `R'₂ = R₂ - 2 h₂ n` of receiver `R₂ = (x₂, 0)` (`fig:Pl_SPZ`). -/
def mirrorReceiver2 (x₂ α H : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 x₂ 0 - (2 * receiverHeight x₂ α H) • reflectorNormal α

theorem mirrorReceiver2_def : mirrorReceiver2 =
    fun x₂ α H ↦ vec2 x₂ 0 - (2 * receiverHeight x₂ α H) • reflectorNormal α := by rfl

@[simp] theorem mirrorReceiver2_apply (x₂ α H : ℝ) : mirrorReceiver2 x₂ α H =
    vec2 x₂ 0 - (2 * receiverHeight x₂ α H) • reflectorNormal α := by rfl

/-- Specular reflection point `P` on the reflector (`fig:PlaneS`, `fig:Pl_SPZ`). -/
def specularPoint (x₁ x₂ α H : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
  (h₂ / (h₁ + h₂)) • mirrorReceiver1 x₁ α H + (h₁ / (h₁ + h₂)) • vec2 x₂ 0

theorem specularPoint_def : specularPoint = fun x₁ x₂ α H ↦
    let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
    (h₂ / (h₁ + h₂)) • mirrorReceiver1 x₁ α H + (h₁ / (h₁ + h₂)) • vec2 x₂ 0 := by rfl

@[simp] theorem specularPoint_apply (x₁ x₂ α H : ℝ) : specularPoint x₁ x₂ α H =
    let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
    (h₂ / (h₁ + h₂)) • mirrorReceiver1 x₁ α H + (h₁ / (h₁ + h₂)) • vec2 x₂ 0 := by rfl

/-- Orthonormal `(t, n)` decomposition of `R₂ - R'₁`. -/
theorem receiver2_sub_mirrorReceiver1 (x₁ x₂ α H : ℝ) :
    vec2 x₂ 0 - mirrorReceiver1 x₁ α H = ((x₂ - x₁) * Real.cos α) • reflectorTangent α +
      (receiverHeight x₁ α H + receiverHeight x₂ α H) • reflectorNormal α := by
  rw [mirrorReceiver1_apply, vec2_tn x₂ α, vec2_tn x₁ α, receiverHeight_apply,
    receiverHeight_apply]
  module

/-- Orthonormal `(t, n)` decomposition of `R'₂ - R₁`. -/
theorem mirrorReceiver2_sub_receiver1 (x₁ x₂ α H : ℝ) :
    mirrorReceiver2 x₂ α H - vec2 x₁ 0 = ((x₂ - x₁) * Real.cos α) • reflectorTangent α +
      (-(receiverHeight x₁ α H + receiverHeight x₂ α H)) • reflectorNormal α := by
  rw [mirrorReceiver2_apply, vec2_tn x₂ α, vec2_tn x₁ α, receiverHeight_apply,
    receiverHeight_apply]
  module

/-- Orthonormal `(t, n)` decomposition of `P - R₁`. -/
theorem specularPoint_sub_receiver1 {x₁ x₂ α H : ℝ}
    (hh : receiverHeight x₁ α H + receiverHeight x₂ α H ≠ 0) :
    specularPoint x₁ x₂ α H - vec2 x₁ 0 =
      (receiverHeight x₁ α H / (receiverHeight x₁ α H + receiverHeight x₂ α H) *
          ((x₂ - x₁) * Real.cos α)) • reflectorTangent α +
        (-(receiverHeight x₁ α H)) • reflectorNormal α := by
  let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
  have hcoeff : h₂ / (h₁ + h₂) = 1 - h₁ / (h₁ + h₂) := by
    have hsum : h₂ / (h₁ + h₂) + h₁ / (h₁ + h₂) = 1 := by
      rw [← add_div, add_comm h₂ h₁, div_self hh]
    linarith
  have hdecomp : specularPoint x₁ x₂ α H - vec2 x₁ 0 =
      (h₁ / (h₁ + h₂)) • (vec2 x₂ 0 - mirrorReceiver1 x₁ α H) -
        (2 * h₁) • reflectorNormal α := by
    change (h₂ / (h₁ + h₂)) • mirrorReceiver1 x₁ α H + (h₁ / (h₁ + h₂)) • vec2 x₂ 0 -
        vec2 x₁ 0 = _
    rw [hcoeff, mirrorReceiver1_apply]
    module
  rw [hdecomp, receiver2_sub_mirrorReceiver1, smul_add, smul_smul, smul_smul, sub_eq_add_neg,
    add_assoc, ← neg_smul, ← add_smul, ← sub_eq_add_neg, div_mul_cancel₀ _ hh,
    show h₁ - 2 * h₁ = -h₁ by ring]

/-- Orthonormal `(t, n)` decomposition of `R₂ - P`. -/
theorem receiver2_sub_specularPoint {x₁ x₂ α H : ℝ}
    (hh : receiverHeight x₁ α H + receiverHeight x₂ α H ≠ 0) :
    vec2 x₂ 0 - specularPoint x₁ x₂ α H =
      (receiverHeight x₂ α H / (receiverHeight x₁ α H + receiverHeight x₂ α H) *
          ((x₂ - x₁) * Real.cos α)) • reflectorTangent α +
        receiverHeight x₂ α H • reflectorNormal α := by
  let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
  have hcoeff : 1 - h₁ / (h₁ + h₂) = h₂ / (h₁ + h₂) := by
    have hsum : h₂ / (h₁ + h₂) + h₁ / (h₁ + h₂) = 1 := by
      rw [← add_div, add_comm h₂ h₁, div_self hh]
    linarith
  have hdecomp : vec2 x₂ 0 - specularPoint x₁ x₂ α H =
      (h₂ / (h₁ + h₂)) • (vec2 x₂ 0 - mirrorReceiver1 x₁ α H) := by
    change vec2 x₂ 0 - ((h₂ / (h₁ + h₂)) • mirrorReceiver1 x₁ α H +
        (h₁ / (h₁ + h₂)) • vec2 x₂ 0) = _
    calc _ = (1 - h₁ / (h₁ + h₂)) • vec2 x₂ 0 - (h₂ / (h₁ + h₂)) • mirrorReceiver1 x₁ α H := by
            module
      _ = (h₂ / (h₁ + h₂)) • (vec2 x₂ 0 - mirrorReceiver1 x₁ α H) := by rw [hcoeff]; module
  rw [hdecomp, receiver2_sub_mirrorReceiver1, smul_add, smul_smul, smul_smul,
    div_mul_cancel₀ _ hh]

/-- `specularPoint` lies on the reflector whenever `h₁ + h₂ ≠ 0`. -/
theorem onReflector_specularPoint {x₁ x₂ α H : ℝ}
    (hh : receiverHeight x₁ α H + receiverHeight x₂ α H ≠ 0) :
    onReflector α H (specularPoint x₁ x₂ α H) := by
  rw [onReflector_iff_inner,
    show specularPoint x₁ x₂ α H = vec2 x₁ 0 + (specularPoint x₁ x₂ α H - vec2 x₁ 0) by abel,
    inner_add_left, specularPoint_sub_receiver1 hh, inner_tn_add_right]
  have hr1 : inner ℝ (vec2 x₁ 0) (reflectorNormal α) = receiverHeight x₁ α H - H := by
    rw [vec2_tn x₁ α, inner_tn_add_right, receiverHeight_apply]; ring
  linarith

/-- `specularPoint` also lies on segment `R₁R'₂` (`fig:Pl_SPZ`). -/
theorem specularPoint_eq_combo_receiver1_mirror2 (x₁ x₂ α H : ℝ) :
    specularPoint x₁ x₂ α H =
      (receiverHeight x₂ α H / (receiverHeight x₁ α H + receiverHeight x₂ α H)) • vec2 x₁ 0 +
        (receiverHeight x₁ α H / (receiverHeight x₁ α H + receiverHeight x₂ α H)) •
          mirrorReceiver2 x₂ α H := by
  let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
  change (h₂ / (h₁ + h₂)) • (vec2 x₁ 0 - (2 * h₁) • reflectorNormal α) +
      (h₁ / (h₁ + h₂)) • vec2 x₂ 0 =
    (h₂ / (h₁ + h₂)) • vec2 x₁ 0 +
      (h₁ / (h₁ + h₂)) • (vec2 x₂ 0 - (2 * h₂) • reflectorNormal α)
  rw [smul_sub, smul_sub, smul_smul, smul_smul,
    show h₂ / (h₁ + h₂) * (2 * h₁) = h₁ / (h₁ + h₂) * (2 * h₂) by ring]
  module

/-- Mirror-image distance `dist R₂ R'₁ = √(((x₂ - x₁) cos α)^2 + (h₁ + h₂)^2)`. -/
theorem dist_receiver2_mirrorReceiver1 (x₁ x₂ α H : ℝ) :
    dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) =
      Real.sqrt (((x₂ - x₁) * Real.cos α) ^ 2 +
        (receiverHeight x₁ α H + receiverHeight x₂ α H) ^ 2) := by
  rw [dist_eq_norm, receiver2_sub_mirrorReceiver1, norm_tn_add]

/-- Mirror-image distance `dist R'₂ R₁ = √(((x₂ - x₁) cos α)^2 + (h₁ + h₂)^2)`. -/
theorem dist_mirrorReceiver2_receiver1 (x₁ x₂ α H : ℝ) :
    dist (mirrorReceiver2 x₂ α H) (vec2 x₁ 0) =
      Real.sqrt (((x₂ - x₁) * Real.cos α) ^ 2 +
        (receiverHeight x₁ α H + receiverHeight x₂ α H) ^ 2) := by
  rw [dist_eq_norm, mirrorReceiver2_sub_receiver1, norm_tn_add, neg_sq]

/-- Distance `dist P R₁ = (h₁ / (h₁ + h₂)) * dist R₂ R'₁` (`0 ≤ h₁`, `0 < h₁ + h₂`). -/
theorem dist_specularPoint_receiver1 {x₁ x₂ α H : ℝ}
    (h₁ : 0 ≤ receiverHeight x₁ α H)
    (hh : 0 < receiverHeight x₁ α H + receiverHeight x₂ α H) :
    dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) =
      (receiverHeight x₁ α H / (receiverHeight x₁ α H + receiverHeight x₂ α H)) *
        Real.sqrt (((x₂ - x₁) * Real.cos α) ^ 2 +
          (receiverHeight x₁ α H + receiverHeight x₂ α H) ^ 2) := by
  rw [dist_eq_norm, specularPoint_sub_receiver1 hh.ne', norm_tn_add, neg_sq,
    ← sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg h₁ hh.le) (Real.sqrt_nonneg _)),
    Real.sq_sqrt (by positivity)]
  conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hh.ne']

/-- Distance `dist R₂ P = (h₂ / (h₁ + h₂)) * dist R₂ R'₁` (`0 ≤ h₂`, `0 < h₁ + h₂`). -/
theorem dist_receiver2_specularPoint {x₁ x₂ α H : ℝ}
    (h₂ : 0 ≤ receiverHeight x₂ α H)
    (hh : 0 < receiverHeight x₁ α H + receiverHeight x₂ α H) :
    dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H) =
      (receiverHeight x₂ α H / (receiverHeight x₁ α H + receiverHeight x₂ α H)) *
        Real.sqrt (((x₂ - x₁) * Real.cos α) ^ 2 +
          (receiverHeight x₁ α H + receiverHeight x₂ α H) ^ 2) := by
  rw [dist_eq_norm, receiver2_sub_specularPoint hh.ne', norm_tn_add,
    ← sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg h₂ hh.le) (Real.sqrt_nonneg _)),
    Real.sq_sqrt (by positivity)]
  conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hh.ne']

/-- Mirror-image path-length identity (`fig:Pl_SPZ`):
`dist R₂ R'₁ = dist R'₂ R₁ = dist P R₁ + dist R₂ P`. -/
theorem mirror_dist_eq_path_sum {x₁ x₂ α H : ℝ}
    (h₁ : 0 ≤ receiverHeight x₁ α H) (h₂ : 0 ≤ receiverHeight x₂ α H)
    (hh : 0 < receiverHeight x₁ α H + receiverHeight x₂ α H) :
    dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) =
        dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
          dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H) ∧
      dist (mirrorReceiver2 x₂ α H) (vec2 x₁ 0) =
        dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
          dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H) := by
  have hsum : dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
        dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H) =
      Real.sqrt (((x₂ - x₁) * Real.cos α) ^ 2 +
        (receiverHeight x₁ α H + receiverHeight x₂ α H) ^ 2) := by
    rw [dist_specularPoint_receiver1 h₁ hh, dist_receiver2_specularPoint h₂ hh, ← add_mul,
      ← add_div, div_self hh.ne', one_mul]
  exact ⟨by rw [dist_receiver2_mirrorReceiver1, hsum],
    by rw [dist_mirrorReceiver2_receiver1, hsum]⟩

/-- Fermat bound: any point `q` on the reflector is equidistant from `R₁` and `R'₁`. -/
theorem mirror_dist_le_path_sum {x₁ x₂ α H : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : onReflector α H q) :
    dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) ≤ dist q (vec2 x₁ 0) + dist (vec2 x₂ 0) q := by
  have hmirror : dist q (mirrorReceiver1 x₁ α H) = dist q (vec2 x₁ 0) := by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_tn_sq _ α, norm_tn_sq _ α]
    have hq_diff : q - mirrorReceiver1 x₁ α H =
        (q - vec2 x₁ 0) + (2 * receiverHeight x₁ α H) • reflectorNormal α := by
      rw [mirrorReceiver1_apply]; module
    have hqn : inner ℝ q (reflectorNormal α) = -H := by
      linarith [(onReflector_iff_inner α H q).mp hq]
    have hrn : inner ℝ (vec2 x₁ 0) (reflectorNormal α) = receiverHeight x₁ α H - H := by
      rw [vec2_tn x₁ α, inner_tn_add_right, receiverHeight_apply]; ring
    have hmt : inner ℝ (q - mirrorReceiver1 x₁ α H) (reflectorTangent α) =
        inner ℝ (q - vec2 x₁ 0) (reflectorTangent α) := by
      rw [hq_diff, inner_add_left, real_inner_smul_left,
        real_inner_comm (reflectorTangent α) (reflectorNormal α),
        inner_reflectorTangent_reflectorNormal, mul_zero, add_zero]
    have hmn : inner ℝ (q - mirrorReceiver1 x₁ α H) (reflectorNormal α) =
        -inner ℝ (q - vec2 x₁ 0) (reflectorNormal α) := by
      rw [hq_diff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_reflectorNormal, one_pow, mul_one, inner_sub_left, hqn, hrn]; ring
    rw [hmt, hmn, neg_sq]
  calc
    dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H)
      ≤ dist (vec2 x₂ 0) q + dist q (mirrorReceiver1 x₁ α H) := dist_triangle _ _ _
    _ = dist q (vec2 x₁ 0) + dist (vec2 x₂ 0) q := by rw [hmirror, add_comm]

end MirrorAndSpecular

section SnellsLaw

/-- Incidence angle `β = θ + α` relative to the reflector normal. -/
def incidentAngle (θ α : ℝ) : ℝ := θ + α

theorem incidentAngle_def : incidentAngle = fun θ α ↦ θ + α := by rfl
@[simp] theorem incidentAngle_apply (θ α : ℝ) : incidentAngle θ α = θ + α := by rfl

/-- Reflected plane-wave angle `θ' = π - (θ + 2α)`. -/
def reflectedWaveAngle (θ α : ℝ) : ℝ := Real.pi - (θ + 2 * α)

theorem reflectedWaveAngle_def :
    reflectedWaveAngle = fun θ α ↦ Real.pi - (θ + 2 * α) := by rfl

@[simp] theorem reflectedWaveAngle_apply (θ α : ℝ) :
    reflectedWaveAngle θ α = Real.pi - (θ + 2 * α) := by rfl

/-- Unit plane-wave propagation vector `(sin φ, -cos φ)` at angle `φ` from `-y`. -/
def waveDir (φ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (Real.sin φ) (-Real.cos φ)

theorem waveDir_def : waveDir = fun φ ↦ vec2 (Real.sin φ) (-Real.cos φ) := by rfl
@[simp] theorem waveDir_apply (φ : ℝ) : waveDir φ = vec2 (Real.sin φ) (-Real.cos φ) := by rfl

private theorem waveDir_eq_tn (φ α : ℝ) :
    waveDir φ =
      Real.sin (φ + α) • reflectorTangent α + (-Real.cos (φ + α)) • reflectorNormal α := by
  have hs := Real.sin_sub (φ + α) α; have hc := Real.cos_sub (φ + α) α
  rw [add_sub_cancel_right] at hs hc
  apply vec2_ext <;> simp only [waveDir_apply, reflectorTangent_apply, reflectorNormal_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one] <;> linarith

private theorem waveDir_reflected_eq_tn (θ α : ℝ) :
    waveDir (reflectedWaveAngle θ α) =
      Real.sin (incidentAngle θ α) • reflectorTangent α +
        Real.cos (incidentAngle θ α) • reflectorNormal α := by
  rw [waveDir_eq_tn (reflectedWaveAngle θ α) α, reflectedWaveAngle_apply, incidentAngle_apply,
    show Real.pi - (θ + 2 * α) + α = Real.pi - (θ + α) by ring, Real.sin_pi_sub,
    Real.cos_pi_sub, neg_neg]

/-- `waveDir φ` has unit norm. -/
theorem norm_waveDir (φ : ℝ) : ‖waveDir φ‖ = 1 := by
  rw [norm_eq_sqrt_coords, waveDir_apply]
  simp only [vec2_apply_zero, vec2_apply_one, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- Tangential component of `waveDir θ` equals `sin(θ + α)`. -/
theorem inner_waveDir_reflectorTangent (θ α : ℝ) :
    inner ℝ (waveDir θ) (reflectorTangent α) = Real.sin (incidentAngle θ α) := by
  rw [waveDir_eq_tn θ α, inner_tn_add_left, incidentAngle_apply]

/-- Normal component of `waveDir θ` equals `-cos(θ + α)`. -/
theorem inner_waveDir_reflectorNormal (θ α : ℝ) :
    inner ℝ (waveDir θ) (reflectorNormal α) = -Real.cos (incidentAngle θ α) := by
  rw [waveDir_eq_tn θ α, inner_tn_add_right, incidentAngle_apply]

/-- Tangential component of `waveDir (reflectedWaveAngle θ α)` equals `sin(θ + α)`. -/
theorem inner_reflected_waveDir_reflectorTangent (θ α : ℝ) :
    inner ℝ (waveDir (reflectedWaveAngle θ α)) (reflectorTangent α) =
      Real.sin (incidentAngle θ α) := by
  rw [waveDir_reflected_eq_tn, inner_tn_add_left]

/-- Normal component of `waveDir (reflectedWaveAngle θ α)` equals `cos(θ + α)`. -/
theorem inner_reflected_waveDir_reflectorNormal (θ α : ℝ) :
    inner ℝ (waveDir (reflectedWaveAngle θ α)) (reflectorNormal α) =
      Real.cos (incidentAngle θ α) := by
  rw [waveDir_reflected_eq_tn, inner_tn_add_right]

/-- Geometric Snell's law: Householder reflection of `waveDir θ` across reflector tangent. -/
theorem waveDir_reflected_eq_reflect (θ α : ℝ) :
    waveDir (reflectedWaveAngle θ α) =
      waveDir θ - (2 * inner ℝ (waveDir θ) (reflectorNormal α)) • reflectorNormal α := by
  rw [waveDir_reflected_eq_tn, inner_waveDir_reflectorNormal, waveDir_eq_tn θ α,
    incidentAngle_apply]
  module

end SnellsLaw

section PhaseAndStationary

/-- Primary plane-wave arrival time `t^{u₁}(q) = ⟪q, waveDir θ⟫ / v`. -/
def planarPrimTime (v θ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ q (waveDir θ) / v

theorem planarPrimTime_def :
    planarPrimTime = fun v θ q ↦ inner ℝ q (waveDir θ) / v := by rfl

@[simp] theorem planarPrimTime_apply (v θ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    planarPrimTime v θ q = inner ℝ q (waveDir θ) / v := by rfl

/-- Phase-matched reflected plane-wave arrival time `t^{u₂}(q)`. -/
def planarReflTime (v α H θ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (inner ℝ q (waveDir (reflectedWaveAngle θ α)) + 2 * H * Real.cos (incidentAngle θ α)) / v

theorem planarReflTime_def : planarReflTime = fun v α H θ q ↦
    (inner ℝ q (waveDir (reflectedWaveAngle θ α)) +
      2 * H * Real.cos (incidentAngle θ α)) / v := by rfl

@[simp] theorem planarReflTime_apply (v α H θ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    planarReflTime v α H θ q = (inner ℝ q (waveDir (reflectedWaveAngle θ α)) +
      2 * H * Real.cos (incidentAngle θ α)) / v := by rfl

/-- Boundary phase matching along the reflector: `t^{u₂}(q) = t^{u₁}(q)` on reflector. -/
theorem planarReflTime_eq_planarPrimTime_onReflector (v α H θ : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : onReflector α H q) :
    planarReflTime v α H θ q = planarPrimTime v θ q := by
  have hqn : inner ℝ q (reflectorNormal α) = -H := by
    linarith [(onReflector_iff_inner α H q).mp hq]
  have hdecomp : ∀ d : EuclideanSpace ℝ (Fin 2), inner ℝ q d =
      inner ℝ q (reflectorTangent α) * inner ℝ d (reflectorTangent α) +
        inner ℝ q (reflectorNormal α) * inner ℝ d (reflectorNormal α) := by
    intro d
    rw [inner_eq_coords, inner_eq_coords q (reflectorTangent α),
      inner_eq_coords d (reflectorTangent α), inner_eq_coords q (reflectorNormal α),
      inner_eq_coords d (reflectorNormal α), reflectorTangent_apply, reflectorNormal_apply]
    simp only [vec2_apply_zero, vec2_apply_one]
    calc q 0 * d 0 + q 1 * d 1
          = (q 0 * d 0 + q 1 * d 1) * (Real.sin α ^ 2 + Real.cos α ^ 2) := by
              rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = _ := by ring
  rw [planarReflTime_apply, planarPrimTime_apply, hdecomp (waveDir (reflectedWaveAngle θ α)),
    hdecomp (waveDir θ), inner_reflected_waveDir_reflectorTangent,
    inner_reflected_waveDir_reflectorNormal, inner_waveDir_reflectorTangent,
    inner_waveDir_reflectorNormal, hqn]
  ring

/-- Planar-reflection cross-correlation phase `t^{u₂}_{R₂}(θ) - t^{u₁}_{R₁}(θ)`. -/
def planarPhase (v x₁ x₂ α h₁ h₂ θ : ℝ) : ℝ :=
  ((x₂ - x₁) * Real.cos α * Real.sin (θ + α) + (h₁ + h₂) * Real.cos (θ + α)) / v

theorem planarPhase_def : planarPhase = fun v x₁ x₂ α h₁ h₂ θ ↦
    ((x₂ - x₁) * Real.cos α * Real.sin (θ + α) + (h₁ + h₂) * Real.cos (θ + α)) / v := by rfl

@[simp] theorem planarPhase_apply (v x₁ x₂ α h₁ h₂ θ : ℝ) : planarPhase v x₁ x₂ α h₁ h₂ θ =
    ((x₂ - x₁) * Real.cos α * Real.sin (θ + α) + (h₁ + h₂) * Real.cos (θ + α)) / v := by rfl

/-- Derivation of `planarPhase` as `t^{u₂}_{R₂}(θ) - t^{u₁}_{R₁}(θ)`. -/
theorem planarPhase_eq_sub_arrivalTimes (v x₁ x₂ α H θ : ℝ) :
    planarReflTime v α H θ (vec2 x₂ 0) - planarPrimTime v θ (vec2 x₁ 0) =
      planarPhase v x₁ x₂ α (receiverHeight x₁ α H) (receiverHeight x₂ α H) θ := by
  rw [planarReflTime_apply, planarPrimTime_apply, planarPhase_apply, vec2_tn x₂ α, vec2_tn x₁ α,
    waveDir_reflected_eq_tn, waveDir_eq_tn θ α, inner_tn_pair, inner_tn_pair,
    incidentAngle_apply, receiverHeight_apply, receiverHeight_apply]
  ring

/-- Mirror-image representation (`fig:Pl_SPZ`):
`planarPhase = ⟪R₂ - R'₁, waveDir (reflectedWaveAngle θ α)⟫ / v`. -/
theorem planarPhase_eq_inner_mirror (v x₁ x₂ α H θ : ℝ) :
    planarPhase v x₁ x₂ α (receiverHeight x₁ α H) (receiverHeight x₂ α H) θ =
      inner ℝ (vec2 x₂ 0 - mirrorReceiver1 x₁ α H) (waveDir (reflectedWaveAngle θ α)) / v := by
  rw [planarPhase_apply, receiver2_sub_mirrorReceiver1, waveDir_reflected_eq_tn, inner_tn_pair,
    incidentAngle_apply]

/-- Monochromatic reflected wavefield `u₂(q, t) = α_pl exp(-i ω (t - planarReflTime ...))`. -/
def planarReflWave (α_pl : ℂ) (ω v α H θ t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  α_pl * Complex.exp (-Complex.I * ↑ω * ↑(t - planarReflTime v α H θ q))

theorem planarReflWave_def : planarReflWave =
    fun (α_pl : ℂ) (ω v α H θ t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) ↦
      α_pl * Complex.exp (-Complex.I * ↑ω * ↑(t - planarReflTime v α H θ q)) := by rfl

@[simp] theorem planarReflWave_apply (α_pl : ℂ) (ω v α H θ t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : planarReflWave α_pl ω v α H θ t q =
      α_pl * Complex.exp (-Complex.I * ↑ω * ↑(t - planarReflTime v α H θ q)) := by rfl

/-- Cross-correlation between `u₁(R₁, t)` and `u₂(R₂, t + τ)` recovers `planarPhase`. -/
theorem planarReflCorr_eq (α_pl : ℂ) (ω v x₁ x₂ α H θ t τ : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * ↑ω * ↑(t - planarPrimTime v θ (vec2 x₁ 0)))) *
        planarReflWave α_pl ω v α H θ (t + τ) (vec2 x₂ 0) =
      α_pl * Complex.exp (-Complex.I * ↑ω *
        ↑(τ - planarPhase v x₁ x₂ α (receiverHeight x₁ α H) (receiverHeight x₂ α H) θ)) := by
  rw [planarReflWave_apply, ← planarPhase_eq_sub_arrivalTimes, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact derivative of `planarPhase` with respect to primary wavefront angle `θ`. -/
theorem hasDerivAt_planarPhase (v x₁ x₂ α h₁ h₂ θ : ℝ) :
    HasDerivAt (planarPhase v x₁ x₂ α h₁ h₂)
      (((x₂ - x₁) * Real.cos α * Real.cos (θ + α) - (h₁ + h₂) * Real.sin (θ + α)) / v) θ := by
  have harg : HasDerivAt (fun t ↦ t + α) 1 θ := (hasDerivAt_id θ).add_const α
  have h1 := ((Real.hasDerivAt_sin (θ + α)).comp θ harg).const_mul ((x₂ - x₁) * Real.cos α)
  have h2 := ((Real.hasDerivAt_cos (θ + α)).comp θ harg).const_mul (h₁ + h₂)
  dsimp only [Function.comp_def] at h1 h2
  exact ((h1.add h2).div_const v).congr_deriv (by ring)

/-- Formula for `deriv (planarPhase v x₁ x₂ α h₁ h₂) θ`. -/
theorem deriv_planarPhase (v x₁ x₂ α h₁ h₂ θ : ℝ) :
    deriv (planarPhase v x₁ x₂ α h₁ h₂) θ =
      ((x₂ - x₁) * Real.cos α * Real.cos (θ + α) - (h₁ + h₂) * Real.sin (θ + α)) / v :=
  (hasDerivAt_planarPhase v x₁ x₂ α h₁ h₂ θ).deriv

/-- Tangent characterization of stationary angles for `planarPhase`. -/
theorem planarPhase_deriv_eq_zero_iff_tan {v α h₁ h₂ θ : ℝ} (hv : v ≠ 0) (hh : h₁ + h₂ ≠ 0)
    (hcos : Real.cos (θ + α) ≠ 0) (x₁ x₂ : ℝ) :
    deriv (planarPhase v x₁ x₂ α h₁ h₂) θ = 0 ↔
      Real.tan (θ + α) = (x₂ - x₁) * Real.cos α / (h₁ + h₂) := by
  rw [deriv_planarPhase, div_eq_zero_iff, or_iff_left hv, Real.tan_eq_sin_div_cos]
  constructor
  · intro h; field_simp [hh, hcos]; linarith
  · intro h
    have hmul : Real.sin (θ + α) * (h₁ + h₂) = (x₂ - x₁) * Real.cos α * Real.cos (θ + α) := by
      calc Real.sin (θ + α) * (h₁ + h₂)
            = (Real.sin (θ + α) / Real.cos (θ + α)) * Real.cos (θ + α) * (h₁ + h₂) := by
              field_simp [hcos]
        _ = ((x₂ - x₁) * Real.cos α / (h₁ + h₂)) * Real.cos (θ + α) * (h₁ + h₂) := by rw [h]
        _ = (x₂ - x₁) * Real.cos α * Real.cos (θ + α) := by field_simp [hh]
    linarith

/-- Unique stationary angle `θ* = arctan(((x₂ - x₁) cos α)/(h₁ + h₂)) - α`. -/
def stationaryAngle (x₁ x₂ α h₁ h₂ : ℝ) : ℝ :=
  Real.arctan ((x₂ - x₁) * Real.cos α / (h₁ + h₂)) - α

theorem stationaryAngle_def : stationaryAngle =
    fun x₁ x₂ α h₁ h₂ ↦ Real.arctan ((x₂ - x₁) * Real.cos α / (h₁ + h₂)) - α := by rfl

@[simp] theorem stationaryAngle_apply (x₁ x₂ α h₁ h₂ : ℝ) :
    stationaryAngle x₁ x₂ α h₁ h₂ =
      Real.arctan ((x₂ - x₁) * Real.cos α / (h₁ + h₂)) - α := by rfl

/-- `stationaryAngle` always lies in `(-(π / 2) - α, π / 2 - α)`. -/
theorem stationaryAngle_mem_Ioo (x₁ x₂ α h₁ h₂ : ℝ) :
    stationaryAngle x₁ x₂ α h₁ h₂ ∈ Set.Ioo (-(Real.pi / 2) - α) (Real.pi / 2 - α) := by
  rw [stationaryAngle_apply, Set.mem_Ioo]
  exact ⟨sub_lt_sub_right (Real.neg_pi_div_two_lt_arctan _) α,
    sub_lt_sub_right (Real.arctan_lt_pi_div_two _) α⟩

/-- Characterization of stationary angles in `(-(π / 2) - α, π / 2 - α)`. -/
theorem planarPhase_stationary_iff_eq {v h₁ h₂ θ : ℝ} (hv : v ≠ 0) (hh : h₁ + h₂ ≠ 0)
    (x₁ x₂ α : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2) - α) (Real.pi / 2 - α)) :
    deriv (planarPhase v x₁ x₂ α h₁ h₂) θ = 0 ↔ θ = stationaryAngle x₁ x₂ α h₁ h₂ := by
  have hsum : θ + α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo] at hθ ⊢; exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos (θ + α) ≠ 0 := (Real.cos_pos_of_mem_Ioo hsum).ne'
  rw [planarPhase_deriv_eq_zero_iff_tan hv hh hcos, stationaryAngle_apply]
  constructor
  · intro htan
    have hat := congrArg Real.arctan htan
    rw [Real.arctan_tan hsum.1 hsum.2] at hat; linarith
  · intro hth
    rw [show θ + α = Real.arctan ((x₂ - x₁) * Real.cos α / (h₁ + h₂)) by linarith,
      Real.tan_arctan]

/-- Existence and uniqueness of the stationary angle in `(-(π / 2) - α, π / 2 - α)`. -/
theorem existsUnique_stationaryAngle {v h₁ h₂ : ℝ} (hv : v ≠ 0) (hh : h₁ + h₂ ≠ 0)
    (x₁ x₂ α : ℝ) :
    ∃! θ, θ ∈ Set.Ioo (-(Real.pi / 2) - α) (Real.pi / 2 - α) ∧
      deriv (planarPhase v x₁ x₂ α h₁ h₂) θ = 0 := by
  refine ⟨stationaryAngle x₁ x₂ α h₁ h₂, ⟨stationaryAngle_mem_Ioo x₁ x₂ α h₁ h₂, ?_⟩, ?_⟩
  · exact (planarPhase_stationary_iff_eq hv hh x₁ x₂ α
      (stationaryAngle_mem_Ioo x₁ x₂ α h₁ h₂)).mpr rfl
  · rintro θ ⟨hmem, hderiv⟩
    exact (planarPhase_stationary_iff_eq hv hh x₁ x₂ α hmem).mp hderiv

/-- Stationary-phase formula. -/
theorem planarPhase_eq_of_stationary {v α θ : ℝ} (hv : v ≠ 0) (hcos : Real.cos (θ + α) ≠ 0)
    (x₁ x₂ h₁ h₂ : ℝ) (hstat : deriv (planarPhase v x₁ x₂ α h₁ h₂) θ = 0) :
    planarPhase v x₁ x₂ α h₁ h₂ θ =
      (h₁ / Real.cos (θ + α)) / v + (h₂ / Real.cos (θ + α)) / v := by
  rw [deriv_planarPhase, div_eq_zero_iff, or_iff_left hv] at hstat
  have hsin : (x₂ - x₁) * Real.cos α * Real.cos (θ + α) = (h₁ + h₂) * Real.sin (θ + α) := by
    linarith
  rw [planarPhase_apply]; field_simp [hv, hcos]
  calc
    Real.cos (θ + α) * ((x₂ - x₁) * Real.cos α * Real.sin (θ + α) +
        (h₁ + h₂) * Real.cos (θ + α))
      = ((x₂ - x₁) * Real.cos α * Real.cos (θ + α)) * Real.sin (θ + α) +
        (h₁ + h₂) * Real.cos (θ + α) ^ 2 := by ring
    _ = (h₁ + h₂) * (Real.sin (θ + α) ^ 2 + Real.cos (θ + α) ^ 2) := by rw [hsin]; ring
    _ = h₁ + h₂ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Stationary identification (`\label{Plane-u2-time}`, `fig:Pl_SPZ`):
equality with `(h₁/cos β + h₂/cos β)/v`, `(dist P R₁ + dist R₂ P)/v`, `dist R₂ R'₁ / v`, and
mirror-ray alignment `R₂ - R'₁ = dist R₂ R'₁ • waveDir θ'*`. -/
theorem planarPhase_at_stationary_eq {v x₁ x₂ α H : ℝ} (hv : v ≠ 0)
    (h₁ : 0 ≤ receiverHeight x₁ α H) (h₂ : 0 ≤ receiverHeight x₂ α H)
    (hh : 0 < receiverHeight x₁ α H + receiverHeight x₂ α H) :
    let h1 := receiverHeight x₁ α H; let h2 := receiverHeight x₂ α H
    let θ := stationaryAngle x₁ x₂ α h1 h2
    planarPhase v x₁ x₂ α h1 h2 θ =
        (h1 / Real.cos (θ + α)) / v + (h2 / Real.cos (θ + α)) / v ∧
      planarPhase v x₁ x₂ α h1 h2 θ =
        (dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
          dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H)) / v ∧
      planarPhase v x₁ x₂ α h1 h2 θ = dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) / v ∧
      vec2 x₂ 0 - mirrorReceiver1 x₁ α H =
        dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) • waveDir (reflectedWaveAngle θ α) := by
  intro h1 h2 θ
  have hmem := stationaryAngle_mem_Ioo x₁ x₂ α h1 h2
  have hsum : θ + α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo] at hmem ⊢; exact ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos (θ + α) := Real.cos_pos_of_mem_Ioo hsum
  have hstat : deriv (planarPhase v x₁ x₂ α h1 h2) θ = 0 :=
    (planarPhase_stationary_iff_eq hv hh.ne' x₁ x₂ α hmem).mpr rfl
  have htan : Real.tan (θ + α) = (x₂ - x₁) * Real.cos α / (h1 + h2) :=
    (planarPhase_deriv_eq_zero_iff_tan hv hh.ne' hcos_pos.ne' x₁ x₂).mp hstat
  have hsin_val : (x₂ - x₁) * Real.cos α = (h1 + h2) * Real.tan (θ + α) := by
    rw [htan, mul_div_cancel₀ _ hh.ne']
  have hsqrt_eq : Real.sqrt (((x₂ - x₁) * Real.cos α) ^ 2 + (h1 + h2) ^ 2) =
      (h1 + h2) / Real.cos (θ + α) := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hh.le hcos_pos.le),
      Real.sq_sqrt (by positivity), hsin_val, Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos_pos.ne']
    rw [Real.sin_sq_add_cos_sq, mul_one]
  have heq1 := planarPhase_eq_of_stationary hv hcos_pos.ne' x₁ x₂ h1 h2 hstat
  have heq3 :
      planarPhase v x₁ x₂ α h1 h2 θ = dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) / v := by
    rw [heq1, dist_receiver2_mirrorReceiver1, hsqrt_eq]; ring
  have heq2 : planarPhase v x₁ x₂ α h1 h2 θ =
      (dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
        dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H)) / v := by
    rw [heq3, (mirror_dist_eq_path_sum h₁ h₂ hh).1]
  have halign : vec2 x₂ 0 - mirrorReceiver1 x₁ α H =
      dist (vec2 x₂ 0) (mirrorReceiver1 x₁ α H) • waveDir (reflectedWaveAngle θ α) := by
    have hs_sin : (h1 + h2) / Real.cos (θ + α) * Real.sin (θ + α) = (x₂ - x₁) * Real.cos α := by
      rw [hsin_val, Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
    rw [dist_receiver2_mirrorReceiver1, hsqrt_eq, waveDir_reflected_eq_tn, incidentAngle_apply,
      smul_add, smul_smul, smul_smul, hs_sin, div_mul_cancel₀ _ hcos_pos.ne',
      receiver2_sub_mirrorReceiver1]
  exact ⟨heq1, heq2, heq3, halign⟩

/-- Reverse-propagation phase `t^{u₁}_{R₂}(θ) - t^{u₂}_{R₁}(θ)` for `R₂ → P → R₁`
(`fig:Pl_SPZ`). -/
def planarReversePhase (v x₁ x₂ α h₁ h₂ θ : ℝ) : ℝ := -(planarPhase v x₂ x₁ α h₂ h₁ θ)

theorem planarReversePhase_def :
    planarReversePhase = fun v x₁ x₂ α h₁ h₂ θ ↦ -(planarPhase v x₂ x₁ α h₂ h₁ θ) := by rfl

@[simp] theorem planarReversePhase_apply (v x₁ x₂ α h₁ h₂ θ : ℝ) :
    planarReversePhase v x₁ x₂ α h₁ h₂ θ = -(planarPhase v x₂ x₁ α h₂ h₁ θ) := by rfl

/-- Derivation of `planarReversePhase` as `t^{u₁}_{R₂}(θ) - t^{u₂}_{R₁}(θ)`. -/
theorem planarReversePhase_eq_sub_arrivalTimes (v x₁ x₂ α H θ : ℝ) :
    planarPrimTime v θ (vec2 x₂ 0) - planarReflTime v α H θ (vec2 x₁ 0) =
      planarReversePhase v x₁ x₂ α (receiverHeight x₁ α H) (receiverHeight x₂ α H) θ := by
  rw [planarReversePhase_apply, ← planarPhase_eq_sub_arrivalTimes v x₂ x₁ α H θ]; ring

/-- Reverse-branch stationary lag `-(h₁ + h₂) / (v * cos β)` (`fig:Pl_SPZ`). -/
theorem planarReversePhase_at_stationary {v x₁ x₂ α H : ℝ} (hv : v ≠ 0)
    (h₁ : 0 ≤ receiverHeight x₁ α H) (h₂ : 0 ≤ receiverHeight x₂ α H)
    (hh : 0 < receiverHeight x₁ α H + receiverHeight x₂ α H) :
    let h1 := receiverHeight x₁ α H; let h2 := receiverHeight x₂ α H
    let θrev := stationaryAngle x₂ x₁ α h2 h1
    let β := incidentAngle (stationaryAngle x₁ x₂ α h1 h2) α
    deriv (planarReversePhase v x₁ x₂ α h1 h2) θrev = 0 ∧
      planarReversePhase v x₁ x₂ α h1 h2 θrev = -((h1 + h2) / (v * Real.cos β)) ∧
      planarReversePhase v x₁ x₂ α h1 h2 θrev =
        -((dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
          dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H)) / v) := by
  intro h1 h2 θrev β
  have hd_fwd : deriv (planarPhase v x₂ x₁ α h2 h1) θrev = 0 :=
    (planarPhase_stationary_iff_eq hv (by linarith) x₂ x₁ α
      (stationaryAngle_mem_Ioo x₂ x₁ α h2 h1)).mpr rfl
  have hd_rev : deriv (planarReversePhase v x₁ x₂ α h1 h2) θrev = 0 := by
    have hda : HasDerivAt (planarReversePhase v x₁ x₂ α h1 h2) (-0) θrev :=
      ((hasDerivAt_planarPhase v x₂ x₁ α h2 h1 θrev).neg).congr_deriv
        (by rw [← deriv_planarPhase, hd_fwd])
    simpa using hda.deriv
  have hswap := planarPhase_at_stationary_eq hv h₂ h₁ (by linarith)
  have hcos_eq : Real.cos (θrev + α) = Real.cos β := by
    dsimp [θrev, β]
    rw [incidentAngle_apply, stationaryAngle_apply, stationaryAngle_apply, sub_add_cancel,
      sub_add_cancel, show (x₁ - x₂) * Real.cos α / (h2 + h1) =
        -((x₂ - x₁) * Real.cos α / (h1 + h2)) by ring, Real.arctan_neg, Real.cos_neg]
  refine ⟨hd_rev, ?_, ?_⟩
  · rw [planarReversePhase_apply, hswap.1, hcos_eq]; ring
  · rw [planarReversePhase_apply, hswap.2.2.1, dist_receiver2_mirrorReceiver1,
      show ((x₁ - x₂) * Real.cos α) ^ 2 + (h2 + h1) ^ 2 =
        ((x₂ - x₁) * Real.cos α) ^ 2 + (h1 + h2) ^ 2 by ring,
      ← dist_receiver2_mirrorReceiver1 x₁ x₂ α H, (mirror_dist_eq_path_sum h₁ h₂ hh).1]

/-- Exact Pythagorean identity `((x₂ - x₁) cos α)^2 + (h₁ + h₂)^2 = (x₂ - x₁)^2 + 4 h₁ h₂`. -/
theorem planarStationary_sq_diff (x₁ x₂ α H : ℝ) :
    ((x₂ - x₁) * Real.cos α) ^ 2 + (receiverHeight x₁ α H + receiverHeight x₂ α H) ^ 2 =
      (x₂ - x₁) ^ 2 + 4 * receiverHeight x₁ α H * receiverHeight x₂ α H := by
  rw [receiverHeight_apply, receiverHeight_apply]
  calc
    ((x₂ - x₁) * Real.cos α) ^ 2 + (x₁ * Real.sin α + H + (x₂ * Real.sin α + H)) ^ 2
      = (x₂ - x₁) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) +
        4 * (x₁ * Real.sin α + H) * (x₂ * Real.sin α + H) := by ring
    _ = (x₂ - x₁) ^ 2 + 4 * (x₁ * Real.sin α + H) * (x₂ * Real.sin α + H) := by
      rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Strictly post-ballistic reflected arrival (`v > 0`, `h₁ > 0`, `h₂ > 0`). -/
theorem ballistic_lt_planarStationaryLag {v x₁ x₂ α H : ℝ} (hv : 0 < v)
    (h₁ : 0 < receiverHeight x₁ α H) (h₂ : 0 < receiverHeight x₂ α H) :
    |x₂ - x₁| / v <
      (dist (specularPoint x₁ x₂ α H) (vec2 x₁ 0) +
        dist (vec2 x₂ 0) (specularPoint x₁ x₂ α H)) / v := by
  have hh : 0 < receiverHeight x₁ α H + receiverHeight x₂ α H := add_pos h₁ h₂
  rw [(mirror_dist_eq_path_sum h₁.le h₂.le hh).1.symm, dist_receiver2_mirrorReceiver1,
    planarStationary_sq_diff, div_lt_div_iff_of_pos_right hv, ← Real.sqrt_sq_eq_abs (x₂ - x₁)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

/-- Self-interference of `u₂` between `R₁` and `R₂` yields only ballistic lags
`±|x₂ - x₁| / |v|` (line 376: zero precursory cross-talk artifact unlike point scattering). -/
theorem planarReflSelfCorr_stationary_iff {v x₁ x₂ α H θ : ℝ} (hv : v ≠ 0) (hx : x₁ ≠ x₂) :
    let ψ := fun t ↦ planarReflTime v α H t (vec2 x₂ 0) - planarReflTime v α H t (vec2 x₁ 0)
    (∀ t, ψ t = (x₂ - x₁) * Real.sin (t + 2 * α) / v) ∧
      (deriv ψ θ = 0 ↔ Real.cos (θ + 2 * α) = 0) ∧
      (Real.cos (θ + 2 * α) = 0 → |ψ θ| = |x₂ - x₁| / |v|) := by
  intro ψ
  have hψ : ∀ t, ψ t = (x₂ - x₁) * Real.sin (t + 2 * α) / v := by
    intro t; dsimp [ψ]
    rw [planarReflTime_apply, planarReflTime_apply, inner_eq_coords, inner_eq_coords,
      waveDir_apply, reflectedWaveAngle_apply, Real.sin_pi_sub]
    simp only [vec2_apply_zero, vec2_apply_one, zero_mul, add_zero]; ring
  have hd : HasDerivAt ψ ((x₂ - x₁) * Real.cos (θ + 2 * α) / v) θ := by
    rw [show ψ = fun t ↦ (x₂ - x₁) * Real.sin (t + 2 * α) / v from funext hψ]
    have harg : HasDerivAt (fun t ↦ t + 2 * α) 1 θ := (hasDerivAt_id θ).add_const (2 * α)
    have h := (((Real.hasDerivAt_sin (θ + 2 * α)).comp θ harg).const_mul (x₂ - x₁)).div_const v
    dsimp only [Function.comp_def] at h; exact h.congr_deriv (by ring)
  refine ⟨hψ, ?_, ?_⟩
  · rw [hd.deriv, div_eq_zero_iff, or_iff_left hv, mul_eq_zero,
      or_iff_right (sub_ne_zero.mpr hx.symm)]
  · intro hcos
    have hsq : Real.sin (θ + 2 * α) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (θ + 2 * α), sq_eq_zero_iff.mpr hcos]
    rw [hψ θ, abs_div, abs_mul, ← Real.sqrt_sq_eq_abs (Real.sin (θ + 2 * α)), hsq,
      Real.sqrt_one, mul_one]

end PhaseAndStationary

section LawOfSinesSystem

/-- Geometric `x`-axis intercept `x_h` where the reflector normal through `p` meets `y = 0`. -/
def normalIntercept (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 - p 1 * Real.tan α

theorem normalIntercept_def : normalIntercept = fun α p ↦ p 0 - p 1 * Real.tan α := by rfl
@[simp] theorem normalIntercept_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    normalIntercept α p = p 0 - p 1 * Real.tan α := by rfl

/-- Closed-form normal intercept `(h₂ x₁ + h₁ x₂) / (h₁ + h₂)` at the specular point. -/
def specularNormalIntercept (x₁ x₂ h₁ h₂ : ℝ) : ℝ := (h₂ * x₁ + h₁ * x₂) / (h₁ + h₂)

theorem specularNormalIntercept_def :
    specularNormalIntercept = fun x₁ x₂ h₁ h₂ ↦ (h₂ * x₁ + h₁ * x₂) / (h₁ + h₂) := by rfl

@[simp] theorem specularNormalIntercept_apply (x₁ x₂ h₁ h₂ : ℝ) :
    specularNormalIntercept x₁ x₂ h₁ h₂ = (h₂ * x₁ + h₁ * x₂) / (h₁ + h₂) := by rfl

/-- `normalIntercept α (specularPoint x₁ x₂ α H) = specularNormalIntercept x₁ x₂ h₁ h₂`. -/
theorem normalIntercept_specularPoint {x₁ x₂ α H : ℝ} (hα : Real.cos α ≠ 0)
    (hh : receiverHeight x₁ α H + receiverHeight x₂ α H ≠ 0) :
    normalIntercept α (specularPoint x₁ x₂ α H) =
      specularNormalIntercept x₁ x₂ (receiverHeight x₁ α H) (receiverHeight x₂ α H) := by
  let h₁ := receiverHeight x₁ α H; let h₂ := receiverHeight x₂ α H
  have hcos_inner : normalIntercept α (specularPoint x₁ x₂ α H) * Real.cos α =
      inner ℝ (specularPoint x₁ x₂ α H) (reflectorTangent α) := by
    rw [normalIntercept_apply, inner_eq_coords, reflectorTangent_apply, Real.tan_eq_sin_div_cos]
    simp only [vec2_apply_zero, vec2_apply_one]; field_simp [hα]; ring
  have hpt : inner ℝ (specularPoint x₁ x₂ α H) (reflectorTangent α) =
      specularNormalIntercept x₁ x₂ h₁ h₂ * Real.cos α := by
    rw [show specularPoint x₁ x₂ α H =
          vec2 x₁ 0 + (specularPoint x₁ x₂ α H - vec2 x₁ 0) by abel,
      inner_add_left, specularPoint_sub_receiver1 hh, vec2_tn x₁ α, inner_tn_add_left,
      inner_tn_add_left, specularNormalIntercept_apply]
    dsimp only [h₁, h₂]; field_simp [hh]; ring
  exact mul_right_cancel₀ hα (hcos_inner.trans hpt)

/-- Equivalence and unique solution `(x_h, θ)` for the tangent form of `\label{angle-system}`.
-/
theorem angleSystem_tangent_iff_unique {α h₁ h₂ θ : ℝ} (hα : Real.cos α ≠ 0) (hh : h₁ + h₂ ≠ 0)
    (x₁ x₂ xh : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2) - α) (Real.pi / 2 - α)) :
    ((xh - x₁) * Real.cos α = h₁ * Real.tan (θ + α) ∧
        (x₂ - xh) * Real.cos α = h₂ * Real.tan (θ + α)) ↔
      (xh = specularNormalIntercept x₁ x₂ h₁ h₂ ∧ θ = stationaryAngle x₁ x₂ α h₁ h₂) := by
  have hsum : θ + α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo] at hθ ⊢; exact ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨heq1, heq2⟩
    have htan : Real.tan (θ + α) = (x₂ - x₁) * Real.cos α / (h₁ + h₂) := by
      have hadd : (x₂ - x₁) * Real.cos α = (h₁ + h₂) * Real.tan (θ + α) := by linarith
      field_simp [hh]; linarith
    have hθ_eq : θ = stationaryAngle x₁ x₂ α h₁ h₂ := by
      rw [stationaryAngle_apply]
      have hat := congrArg Real.arctan htan
      rw [Real.arctan_tan hsum.1 hsum.2] at hat; linarith
    have hxh : xh = specularNormalIntercept x₁ x₂ h₁ h₂ := by
      rw [htan] at heq1; rw [specularNormalIntercept_apply]
      have hmul : (xh - x₁) * (h₁ + h₂) = h₁ * (x₂ - x₁) := by
        apply mul_left_cancel₀ hα
        calc Real.cos α * ((xh - x₁) * (h₁ + h₂))
              = (xh - x₁) * Real.cos α * (h₁ + h₂) := by ring
          _ = h₁ * ((x₂ - x₁) * Real.cos α / (h₁ + h₂)) * (h₁ + h₂) := by rw [heq1]
          _ = Real.cos α * (h₁ * (x₂ - x₁)) := by field_simp [hh]
      field_simp [hh]; linarith
    exact ⟨hxh, hθ_eq⟩
  · rintro ⟨rfl, rfl⟩
    rw [stationaryAngle_apply, sub_add_cancel, Real.tan_arctan, specularNormalIntercept_apply]
    constructor <;> field_simp [hh] <;> ring

/-- Unique solution `(x_h, θ)` for the repaired Law-of-Sines system `\label{angle-system}`. -/
theorem angleSystem_lawOfSines_iff_unique {α h₁ h₂ θ : ℝ} (hα : Real.cos α ≠ 0) (hh₁ : h₁ ≠ 0)
    (hh : h₁ + h₂ ≠ 0) {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (xh : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2) - α) (Real.pi / 2 - α)) :
    ((xh - x₁) / Real.sin (θ + α) =
          (h₁ / Real.cos (θ + α)) / Real.sin (Real.pi / 2 - α) ∧
        (x₂ - xh) / Real.sin (θ + α) =
          (h₂ / Real.cos (θ + α)) / Real.sin (Real.pi / 2 + α)) ↔
      (xh = specularNormalIntercept x₁ x₂ h₁ h₂ ∧ θ = stationaryAngle x₁ x₂ α h₁ h₂) := by
  have hsum : θ + α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo] at hθ ⊢; exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos (θ + α) ≠ 0 := (Real.cos_pos_of_mem_Ioo hsum).ne'
  rw [Real.sin_pi_div_two_sub, add_comm (Real.pi / 2) α, Real.sin_add_pi_div_two]
  constructor
  · rintro ⟨heq1, heq2⟩
    have hsin : Real.sin (θ + α) ≠ 0 := by
      intro h0; rw [h0, div_zero] at heq1
      rcases div_eq_zero_iff.mp heq1.symm with hnum | hca
      · rcases div_eq_zero_iff.mp hnum with hz | hcb
        · exact hh₁ hz
        · exact hcos hcb
      · exact hα hca
    have ht1 : (xh - x₁) * Real.cos α = h₁ * Real.tan (θ + α) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, hcos, hα] at heq1 ⊢; linarith
    have ht2 : (x₂ - xh) * Real.cos α = h₂ * Real.tan (θ + α) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, hcos, hα] at heq2 ⊢; linarith
    exact (angleSystem_tangent_iff_unique hα hh x₁ x₂ xh hθ).mp ⟨ht1, ht2⟩
  · rintro ⟨rfl, rfl⟩
    let β := stationaryAngle x₁ x₂ α h₁ h₂ + α
    have htan := (angleSystem_tangent_iff_unique hα hh x₁ x₂
      (specularNormalIntercept x₁ x₂ h₁ h₂) hθ).mpr ⟨rfl, rfl⟩
    have hsin : Real.sin β ≠ 0 := by
      intro h0
      have htan0 : Real.tan β = 0 := by rw [Real.tan_eq_sin_div_cos, h0, zero_div]
      rw [show Real.tan β = (x₂ - x₁) * Real.cos α / (h₁ + h₂) by
        dsimp [β]; rw [stationaryAngle_apply, sub_add_cancel, Real.tan_arctan]] at htan0
      rcases div_eq_zero_iff.mp htan0 with hnum | hden
      · rcases mul_eq_zero.mp hnum with hdiff | hca
        · exact hx (by linarith)
        · exact hα hca
      · exact hh hden
    have hclear : ∀ d h : ℝ, d * Real.cos α = h * Real.tan β →
        d * Real.cos β * Real.cos α / Real.sin β = h := by
      intro d h hd
      rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, eq_div_iff hcos] at hd
      rw [div_eq_iff hsin]
      linarith
    constructor
    · field_simp [hsin, hcos, hα]; exact hclear _ _ htan.1
    · field_simp [hsin, hcos, hα]; exact hclear _ _ htan.2

/-- Counterexample to literal denominators `\sin(\pi/2 - \theta)` and `\sin(\theta' - \pi/2)`
printed in `\label{angle-system}` (lines 340–341). -/
theorem angleSystem_lit_typo_counterexample :
    let α : ℝ := 0; let x₁ : ℝ := 0; let x₂ : ℝ := 2; let h₁ : ℝ := 1; let h₂ : ℝ := 1
    let θ : ℝ := Real.pi / 4; let β := incidentAngle θ α; let θ' := reflectedWaveAngle θ α
    let xh := specularNormalIntercept x₁ x₂ h₁ h₂
    (xh - x₁) / Real.sin β = Real.sqrt 2 ∧
      (h₁ / Real.cos β) / Real.sin (Real.pi / 2 - α) = Real.sqrt 2 ∧
      (x₂ - xh) / Real.sin β = Real.sqrt 2 ∧
      (h₂ / Real.cos β) / Real.sin (Real.pi / 2 + α) = Real.sqrt 2 ∧
      (h₁ / Real.cos β) / Real.sin (Real.pi / 2 - θ) = 2 ∧
      (h₂ / Real.cos β) / Real.sin (θ' - Real.pi / 2) = 2 ∧
      Real.sqrt 2 ≠ (2 : ℝ) := by
  intro α x₁ x₂ h₁ h₂ θ β θ' xh
  have hxh : xh = 1 := by
    dsimp [xh, x₁, x₂, h₁, h₂]; rw [specularNormalIntercept_apply]; norm_num
  have hβ : β = Real.pi / 4 := by dsimp [β, θ, α]; rw [incidentAngle_apply]; ring
  have hθ' : θ' - Real.pi / 2 = Real.pi / 4 := by
    dsimp [θ', θ, α]; rw [reflectedWaveAngle_apply]; ring
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : 1 / (Real.sqrt 2 / 2) = Real.sqrt 2 := by field_simp [hsqrt_ne]; nlinarith [hsq2]
  have htwo : (1 / (Real.sqrt 2 / 2)) / (Real.sqrt 2 / 2) = 2 := by
    rw [hinv]; field_simp [hsqrt_ne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxh, hβ, Real.sin_pi_div_four]; dsimp [x₁]; rw [sub_zero]; exact hinv
  · rw [hβ, Real.cos_pi_div_four]; dsimp [h₁, α]; rw [sub_zero, Real.sin_pi_div_two, div_one]
    exact hinv
  · rw [hxh, hβ, Real.sin_pi_div_four]; dsimp [x₂]; norm_num [hinv]
  · rw [hβ, Real.cos_pi_div_four]; dsimp [h₂, α]; rw [add_zero, Real.sin_pi_div_two, div_one]
    exact hinv
  · rw [hβ, Real.cos_pi_div_four, show Real.pi / 2 - θ = Real.pi / 4 by dsimp [θ]; ring,
      Real.sin_pi_div_four]; exact htwo
  · rw [hβ, Real.cos_pi_div_four, hθ', Real.sin_pi_div_four]; exact htwo
  · intro h; linarith [congrArg (· ^ 2) h, hsq2]

end LawOfSinesSystem

end Papers.arxiv_2403_07167

end

end
