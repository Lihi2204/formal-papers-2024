module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Accurate and Warm-Startable Linear Cutting-Plane Relaxations for ACOPF", arXiv:2403.08800,
   https://arxiv.org/abs/2403.08800. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Cut Separation for Second-Order, Rotated, and Thermal-Limit Cones

This module formalizes valid linear cuts, deepest-cut separation via metric projection onto closed
convex sets, closed-form separating cuts for Lorentz second-order cones, rotated four-dimensional
second-order cones, and Euclidean thermal-limit balls from Section III.A.2 and Appendices D–E of
Bienstock and Villagra (`arXiv:2403.08800`).

## Main declarations

- `Papers.arxiv_2403_08800.IsValidLinearCut`, `Papers.arxiv_2403_08800.IsCutRelative`,
  `Papers.arxiv_2403_08800.normalizedViolation`: valid linear inequalities, relative cuts, and
  unit-norm violation depth in arbitrary real inner product spaces.
- `Papers.arxiv_2403_08800.deepest_cut_of_nearest_point`: variational characterization proving
  that the normal vector from a nearest-point projection attains the unique maximum normalized
  violation among all nonzero valid linear cuts.
- `Papers.arxiv_2403_08800.socProjPoint`, `Papers.arxiv_2403_08800.socCutNormal`,
  `Papers.arxiv_2403_08800.prop_projection_valid`,
  `Papers.arxiv_2403_08800.prop_projection_max_violation`,
  `Papers.arxiv_2403_08800.prop_projection_euclidean`: analytical projection and deepest linear
  cut for `ProperCone.secondOrderCone E` and `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2403_08800.rotatedCone4`, `Papers.arxiv_2403_08800.rotatedToSoc`,
  `Papers.arxiv_2403_08800.cor1Norm`, `Papers.arxiv_2403_08800.cor1CutNormal`,
  `Papers.arxiv_2403_08800.socTransformedDualNorm`,
  `Papers.arxiv_2403_08800.cor_cuts_valid`,
  `Papers.arxiv_2403_08800.cor_cuts_strictly_violated`,
  `Papers.arxiv_2403_08800.cor_cuts_max_violation_transformed`: linear isomorphism between the
  four-dimensional rotated cone and the three-dimensional Lorentz cone, pullback cut validity and
  strict violation, and optimality in the induced dual norm.
- `Papers.arxiv_2403_08800.cor_cuts_not_euclidean_optimal_counterexample`: counterexample showing
  that the pullback cut does not maximize standard Euclidean-normalized violation on `ℝ⁴`.
- `Papers.arxiv_2403_08800.ball_projection_nearest`,
  `Papers.arxiv_2403_08800.prop_thermalcuts_valid`,
  `Papers.arxiv_2403_08800.prop_thermalcuts_max_violation`,
  `Papers.arxiv_2403_08800.prop_thermalcuts_fin2`: radial projection and deepest linear cut for
  `Metric.closedBall (0 : E) r` and planar thermal-limit disks.

## Source correspondence

Corresponds to `paper_cdc.tex` (`arXiv:2403.08800`):
- Section III (line 258): valid linear inequalities and linear cuts relative to a relaxation.
- Section III.A.1 (`eq:rotatedrewrite`, lines 273–286): rotated-cone rewriting into a Lorentz cone.
- Section III.A.2, Proposition 3 (`proposition:projection`, lines 310–316) and Appendix D
  (`appendix:proofprojection`, lines 1063–1075): projection and deepest cut for the second-order
  cone.
- Section III.A.2, Corollary 1 (`cor:cuts`, lines 318–328): separating cut for the four-dimensional
  rotated cone.
- Section III.A.2, Proposition 4 (`prop:thermalcuts`, lines 335–343) and Appendix E
  (`appendix:proofthermalcuts`, lines 1077–1079): radial projection and deepest cut for Euclidean
  thermal-limit balls.

## Formalization Notes

In Corollary 1 (`cor:cuts`), pulling back the second-order cone cut along the non-isometric linear
map `(x, y, w, z) ↦ (w + z, (2x, 2y, w - z))` uniquely maximizes violation normalized by the
induced dual norm `socTransformedDualNorm`, rather than the standard Euclidean norm on `ℝ⁴`. At
`(2, 0, 3, 0)`, the pullback cut `(8, 0, -2, -8)` has squared Euclidean violation `25 / 33`,
strictly smaller than `3249 / 4246` achieved by the valid cut `(42, 0, -9, -49)`
(`cor_cuts_not_euclidean_optimal_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_08800

/-! ### Valid linear cuts and deepest-cut characterization -/

section DeepestCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear inequality `⟪a, x⟫_ℝ ≤ d` is valid for a set `S` if every `x ∈ S` satisfies it. -/
def IsValidLinearCut (S : Set E) (a : E) (d : ℝ) : Prop :=
  ∀ x ∈ S, inner ℝ a x ≤ d

theorem isValidLinearCut_def (S : Set E) (a : E) (d : ℝ) :
    IsValidLinearCut S a d = ∀ x ∈ S, inner ℝ a x ≤ d := by rfl

@[simp]
theorem isValidLinearCut_iff {S : Set E} {a : E} {d : ℝ} :
    IsValidLinearCut S a d ↔ ∀ x ∈ S, inner ℝ a x ≤ d := Iff.rfl

/-- A linear inequality `⟪a, x⟫_ℝ ≤ d` is a cut for `S` relative to `R` if it is valid on `S` and
strictly violated by at least one point of `R`. -/
def IsCutRelative (S R : Set E) (a : E) (d : ℝ) : Prop :=
  IsValidLinearCut S a d ∧ ∃ x ∈ R, d < inner ℝ a x

theorem isCutRelative_def (S R : Set E) (a : E) (d : ℝ) :
    IsCutRelative S R a d = (IsValidLinearCut S a d ∧ ∃ x ∈ R, d < inner ℝ a x) := by rfl

@[simp]
theorem isCutRelative_iff {S R : Set E} {a : E} {d : ℝ} :
    IsCutRelative S R a d ↔ IsValidLinearCut S a d ∧ ∃ x ∈ R, d < inner ℝ a x := Iff.rfl

/-- Euclidean-normalized cut violation `(⟪a, x⟫_ℝ - d) / ‖a‖` of `x` with respect to `(a, d)`. -/
noncomputable def normalizedViolation (a : E) (d : ℝ) (x : E) : ℝ :=
  (inner ℝ a x - d) / ‖a‖

theorem normalizedViolation_def :
    normalizedViolation (E := E) = fun a d x ↦ (inner ℝ a x - d) / ‖a‖ := by rfl

@[simp]
theorem normalizedViolation_apply (a : E) (d : ℝ) (x : E) :
    normalizedViolation a d x = (inner ℝ a x - d) / ‖a‖ := by rfl

/-- Positive rescaling of `(a, d)` preserves validity of a linear cut. -/
theorem IsValidLinearCut.smul_of_nonneg {S : Set E} {a : E} {d c : ℝ}
    (h : IsValidLinearCut S a d) (hc : 0 ≤ c) :
    IsValidLinearCut S (c • a) (c * d) := by
  intro x hx
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (h x hx) hc

/-- Positive rescaling of `(a, d)` leaves `normalizedViolation` invariant. -/
theorem normalizedViolation_smul_of_pos {c : ℝ} (hc : 0 < c) (a : E) (d : ℝ) (x : E) :
    normalizedViolation (c • a) (c * d) x = normalizedViolation a d x := by
  rw [normalizedViolation_apply, normalizedViolation_apply, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg hc.le, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- Variational characterization of the deepest valid linear cut from a nearest-point projection:
if `p ∈ S` satisfies `⟪z - p, y - p⟫_ℝ ≤ 0` for all `y ∈ S` and `z ≠ p`, then `(z - p, ⟪z - p, p⟫)`
is valid for `S`, achieves positive normalized violation `‖z - p‖` at `z`, dominates every nonzero
valid linear cut, and uniquely determines the unit-norm maximizer. -/
theorem deepest_cut_of_nearest_point {S : Set E} {z p : E}
    (hp : p ∈ S) (hopt : ∀ y ∈ S, inner ℝ (z - p) (y - p) ≤ 0) (hzp : z ≠ p) :
    IsValidLinearCut S (z - p) (inner ℝ (z - p) p) ∧
      normalizedViolation (z - p) (inner ℝ (z - p) p) z = ‖z - p‖ ∧
      0 < normalizedViolation (z - p) (inner ℝ (z - p) p) z ∧
      (∀ a : E, a ≠ 0 → ∀ d : ℝ, IsValidLinearCut S a d →
        normalizedViolation a d z ≤ ‖z - p‖) ∧
      (∀ a : E, ∀ d : ℝ, ‖a‖ = 1 → IsValidLinearCut S a d →
        normalizedViolation a d z = ‖z - p‖ →
        a = ‖z - p‖⁻¹ • (z - p) ∧ d = inner ℝ a p) := by
  have hsub_ne : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have hnorm_pos : 0 < ‖z - p‖ := norm_pos_iff.mpr hsub_ne
  have hvalid : IsValidLinearCut S (z - p) (inner ℝ (z - p) p) := by
    intro y hy
    have hle := hopt y hy
    rw [inner_sub_right] at hle
    linarith
  have hviol : normalizedViolation (z - p) (inner ℝ (z - p) p) z = ‖z - p‖ := by
    rw [normalizedViolation_apply, ← inner_sub_right, real_inner_self_eq_norm_sq, sq,
      mul_div_cancel_right₀ _ hnorm_pos.ne']
  refine ⟨hvalid, hviol, hviol.symm ▸ hnorm_pos, ?_, ?_⟩
  · intro a ha d hd
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hap : inner ℝ a p ≤ d := hd p hp
    have hcs : inner ℝ a (z - p) ≤ ‖a‖ * ‖z - p‖ := real_inner_le_norm a (z - p)
    rw [inner_sub_right] at hcs
    rw [normalizedViolation_apply, div_le_iff₀ ha_pos]
    linarith [mul_comm ‖a‖ ‖z - p‖]
  · intro a d ha1 hd hmax
    rw [normalizedViolation_apply, ha1, div_one] at hmax
    have hap : inner ℝ a p ≤ d := hd p hp
    have hcs : inner ℝ a (z - p) ≤ ‖a‖ * ‖z - p‖ := real_inner_le_norm a (z - p)
    rw [ha1, one_mul, inner_sub_right] at hcs
    have hd_eq : d = inner ℝ a p := by linarith
    have hinner_eq : inner ℝ a (z - p) = ‖z - p‖ := by
      rw [inner_sub_right]
      linarith
    let u : E := ‖z - p‖⁻¹ • (z - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hau : inner ℝ a u = 1 := by
      rw [real_inner_smul_right, hinner_eq, inv_mul_cancel₀ hnorm_pos.ne']
    have hsq : ‖a - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ha1, hu_norm, hau]
      ring
    have ha_eq : a = u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    exact ⟨ha_eq, hd_eq⟩

end DeepestCut

/-! ### Second-order cone projection and deepest linear cut -/

section SecondOrderConeCuts

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

section SecondOrderConeNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-form boundary projection candidate onto `ProperCone.secondOrderCone E` for an exterior
point `(sBar, xBar)` in the spectral boundary regime `-‖xBar‖ < sBar < ‖xBar‖`. -/
noncomputable def socProjPoint (sBar : ℝ) (xBar : E) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 ((‖xBar‖ + sBar) / 2, (((‖xBar‖ + sBar) / 2) / ‖xBar‖) • xBar)

theorem socProjPoint_def :
    socProjPoint (E := E) = fun sBar xBar ↦
      WithLp.toLp 2 ((‖xBar‖ + sBar) / 2, (((‖xBar‖ + sBar) / 2) / ‖xBar‖) • xBar) := by rfl

@[simp]
theorem socProjPoint_fst (sBar : ℝ) (xBar : E) :
    (socProjPoint sBar xBar).fst = (‖xBar‖ + sBar) / 2 := by rfl

@[simp]
theorem socProjPoint_snd (sBar : ℝ) (xBar : E) :
    (socProjPoint sBar xBar).snd = (((‖xBar‖ + sBar) / 2) / ‖xBar‖) • xBar := by rfl

/-- When `-‖xBar‖ ≤ sBar`, `socProjPoint sBar xBar` belongs to `ProperCone.secondOrderCone E`. -/
theorem socProjPoint_mem_secondOrderCone {sBar : ℝ} {xBar : E} (hs : -‖xBar‖ ≤ sBar) :
    socProjPoint sBar xBar ∈ ProperCone.secondOrderCone E := by
  rw [ProperCone.mem_secondOrderCone_iff, socProjPoint_fst, socProjPoint_snd]
  by_cases hx : xBar = 0
  · subst hx
    simp only [norm_zero, neg_zero, zero_add, div_zero, zero_smul] at hs ⊢
    linarith
  · have hnorm : 0 < ‖xBar‖ := norm_pos_iff.mpr hx
    have hnum : 0 ≤ (‖xBar‖ + sBar) / 2 := by linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnum hnorm.le), div_mul_cancel₀ _ hnorm.ne']

/-- Residual decomposition `(sBar, xBar) - socProjPoint sBar xBar` along `(-1, ‖xBar‖⁻¹ • xBar)`. -/
theorem socProj_normal_eq {sBar : ℝ} {xBar : E} (hx : xBar ≠ 0) :
    WithLp.toLp 2 (sBar, xBar) - socProjPoint sBar xBar =
      ((‖xBar‖ - sBar) / 2) • WithLp.toLp 2 (-1, ‖xBar‖⁻¹ • xBar) := by
  have hnorm : ‖xBar‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine prodLp_ext ?_ ?_
  · simp only [WithLp.sub_fst, WithLp.toLp_fst, socProjPoint_fst, WithLp.smul_fst, smul_eq_mul]
    ring
  · simp only [WithLp.sub_snd, WithLp.toLp_snd, socProjPoint_snd, WithLp.smul_snd, smul_smul]
    calc
      xBar - (((‖xBar‖ + sBar) / 2) / ‖xBar‖) • xBar
          = ((1 : ℝ) - ((‖xBar‖ + sBar) / 2) / ‖xBar‖) • xBar := by
            rw [sub_smul, one_smul]
      _ = ((‖xBar‖ - sBar) / 2 * ‖xBar‖⁻¹) • xBar := by
            congr 1
            field_simp [hnorm]
            ring

end SecondOrderConeNormed

section SecondOrderConeNormedGroup
variable {E : Type*} [NormedAddCommGroup E]

/-- Canonical outer-normal vector `(-‖xBar‖, xBar)` generating the linear cut
`⟪xBar, x⟫_ℝ - s ‖xBar‖ ≤ 0` for `ProperCone.secondOrderCone E`. -/
noncomputable def socCutNormal (xBar : E) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (-‖xBar‖, xBar)

theorem socCutNormal_def :
    socCutNormal (E := E) = fun xBar ↦ WithLp.toLp 2 (-‖xBar‖, xBar) := by rfl

@[simp]
theorem socCutNormal_fst (xBar : E) : (socCutNormal xBar).fst = -‖xBar‖ := by rfl

@[simp]
theorem socCutNormal_snd (xBar : E) : (socCutNormal xBar).snd = xBar := by rfl

end SecondOrderConeNormedGroup

section GeneralHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Over a complete real Hilbert space `E`, `socProjPoint sBar xBar` coincides with the metric
projection `(ProperCone.secondOrderCone E).proj` whenever `(sBar, xBar)` lies outside the cone and
`-‖xBar‖ < sBar`. -/
theorem socProjPoint_eq_proj [CompleteSpace E] {sBar : ℝ} {xBar : E}
    (hnot : WithLp.toLp 2 (sBar, xBar) ∉ ProperCone.secondOrderCone E)
    (hs : -‖xBar‖ < sBar) :
    socProjPoint sBar xBar =
      (ProperCone.secondOrderCone E).proj (WithLp.toLp 2 (sBar, xBar)) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd] at hnot
  push Not at hnot
  have hs' : -‖(WithLp.toLp 2 (sBar, xBar)).snd‖ < (WithLp.toLp 2 (sBar, xBar)).fst := by
    simpa using hs
  have hnot' : (WithLp.toLp 2 (sBar, xBar)).fst < ‖(WithLp.toLp 2 (sBar, xBar)).snd‖ := by
    simpa using hnot
  rw [ProperCone.secondOrderCone_proj_of_abs_lt_norm hs' hnot', WithLp.toLp_fst, WithLp.toLp_snd]
  refine prodLp_ext ?_ ?_
  · simp only [socProjPoint_fst, WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul, mul_one]
    ring
  · simp only [socProjPoint_snd, WithLp.smul_snd, WithLp.toLp_snd, smul_smul]
    congr 1
    ring

/-- Explicit inner product formula for `socCutNormal xBar`. -/
theorem inner_socCutNormal (xBar : E) (z : WithLp 2 (ℝ × E)) :
    inner ℝ (socCutNormal xBar) z = inner ℝ xBar z.snd - z.fst * ‖xBar‖ := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (socCutNormal xBar).fst z.fst + inner ℝ (socCutNormal xBar).snd z.snd = _
  rw [socCutNormal_fst, socCutNormal_snd, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Euclidean norm of `socCutNormal xBar` in `WithLp 2 (ℝ × E)`. -/
theorem norm_socCutNormal (xBar : E) : ‖socCutNormal xBar‖ = √2 * ‖xBar‖ := by
  have hsq : ‖socCutNormal xBar‖ ^ 2 = (√2 * ‖xBar‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_socCutNormal, socCutNormal_fst, socCutNormal_snd,
      real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnonneg : 0 ≤ √2 * ‖xBar‖ := by positivity
  nlinarith [norm_nonneg (socCutNormal xBar), sq_nonneg (‖socCutNormal xBar‖ - √2 * ‖xBar‖)]

/-- For every `xBar : E`, `socCutNormal xBar` defines a valid homogeneous linear cut for
`ProperCone.secondOrderCone E` (equivalently `⟪xBar, x⟫_ℝ ≤ s ‖xBar‖` whenever `‖x‖ ≤ s`). -/
theorem prop_projection_valid (xBar : E) :
    IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
      (socCutNormal xBar) 0 := by
  intro z hz
  rw [SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff] at hz
  rw [inner_socCutNormal]
  have hcs : inner ℝ xBar z.snd ≤ ‖xBar‖ * ‖z.snd‖ := real_inner_le_norm xBar z.snd
  have hmul : ‖xBar‖ * ‖z.snd‖ ≤ ‖xBar‖ * z.fst :=
    mul_le_mul_of_nonneg_left hz (norm_nonneg xBar)
  linarith

/-- Sharp deepest-cut theorem for `ProperCone.secondOrderCone E`: for any point `(sBar, xBar)`
outside the cone with `-‖xBar‖ < sBar`, the homogeneous cut `(socCutNormal xBar, 0)` is valid,
strictly violated, achieves normalized violation `(‖xBar‖ - sBar) / √2`, and uniquely maximizes
normalized violation among all nonzero valid linear cuts. -/
theorem prop_projection_max_violation_of_neg_norm_lt {sBar : ℝ} {xBar : E}
    (hnot : WithLp.toLp 2 (sBar, xBar) ∉ ProperCone.secondOrderCone E)
    (hs : -‖xBar‖ < sBar) :
    socCutNormal xBar ≠ 0 ∧
      IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
        (socCutNormal xBar) 0 ∧
      0 < inner ℝ (socCutNormal xBar) (WithLp.toLp 2 (sBar, xBar)) ∧
      normalizedViolation (socCutNormal xBar) 0 (WithLp.toLp 2 (sBar, xBar)) =
        (‖xBar‖ - sBar) / √2 ∧
      (∀ a : WithLp 2 (ℝ × E), a ≠ 0 → ∀ d : ℝ,
        IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) a d →
          normalizedViolation a d (WithLp.toLp 2 (sBar, xBar)) ≤ (‖xBar‖ - sBar) / √2) ∧
      (∀ a : WithLp 2 (ℝ × E), ∀ d : ℝ, ‖a‖ = 1 →
        IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) a d →
          normalizedViolation a d (WithLp.toLp 2 (sBar, xBar)) = (‖xBar‖ - sBar) / √2 →
          a = (√2 * ‖xBar‖)⁻¹ • socCutNormal xBar ∧ d = 0) := by
  let z : WithLp 2 (ℝ × E) := WithLp.toLp 2 (sBar, xBar)
  let p : WithLp 2 (ℝ × E) := socProjPoint sBar xBar
  have hlt : sBar < ‖xBar‖ := by
    rw [ProperCone.mem_secondOrderCone_iff] at hnot
    push Not at hnot
    exact hnot
  have hnorm_pos : 0 < ‖xBar‖ := by linarith
  have hx_ne : xBar ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  have hc_pos : 0 < (‖xBar‖ - sBar) / (2 * ‖xBar‖) :=
    div_pos (by linarith) (by positivity)
  have hsub_eq : z - p = ((‖xBar‖ - sBar) / (2 * ‖xBar‖)) • socCutNormal xBar := by
    change WithLp.toLp 2 (sBar, xBar) - socProjPoint sBar xBar = _
    rw [socProj_normal_eq hx_ne]
    refine prodLp_ext ?_ ?_
    · simp only [WithLp.smul_fst, WithLp.toLp_fst, socCutNormal_fst, smul_eq_mul]
      field_simp [hnorm_pos.ne']
    · simp only [WithLp.smul_snd, WithLp.toLp_snd, socCutNormal_snd, smul_smul]
      congr 1
      field_simp [hnorm_pos.ne']
  have hp_mem : p ∈ (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
    socProjPoint_mem_secondOrderCone hs.le
  have hinner_p : inner ℝ (socCutNormal xBar) p = 0 := by
    rw [inner_socCutNormal, socProjPoint_fst, socProjPoint_snd, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
    ring
  have hinner_sub_p : inner ℝ (z - p) p = 0 := by
    rw [hsub_eq, real_inner_smul_left, hinner_p, mul_zero]
  have hopt : ∀ y ∈ (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))),
      inner ℝ (z - p) (y - p) ≤ 0 := by
    intro y hy
    rw [inner_sub_right, hinner_sub_p, sub_zero, hsub_eq, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (prop_projection_valid xBar y hy)
  have hnorm_sub : ‖z - p‖ = (‖xBar‖ - sBar) / √2 := by
    have hsqrt2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, norm_socCutNormal]
    calc
      (‖xBar‖ - sBar) / (2 * ‖xBar‖) * (√2 * ‖xBar‖)
          = (‖xBar‖ - sBar) * √2 / 2 := by
            field_simp [hnorm_pos.ne']
      _ = (‖xBar‖ - sBar) / √2 := by
            rw [div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hsqrt2]
            calc
              (‖xBar‖ - sBar) * √2 * √2 = (‖xBar‖ - sBar) * (√2 ^ 2) := by ring
              _ = (‖xBar‖ - sBar) * 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hzp : z ≠ p := by
    intro heq
    have h0 : ‖z - p‖ = 0 := by rw [heq, sub_self, norm_zero]
    have hpos : 0 < (‖xBar‖ - sBar) / √2 := div_pos (by linarith) (by positivity)
    linarith
  obtain ⟨_, _, _, hdom, huniq⟩ := deepest_cut_of_nearest_point hp_mem hopt hzp
  have hcut_ne : socCutNormal xBar ≠ 0 := by
    intro h0
    have h0' := congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.snd) h0
    exact hx_ne h0'
  have hinner_z : 0 < inner ℝ (socCutNormal xBar) z := by
    rw [inner_socCutNormal, WithLp.toLp_fst, WithLp.toLp_snd, real_inner_self_eq_norm_sq]
    have hprod : 0 < ‖xBar‖ * (‖xBar‖ - sBar) := mul_pos hnorm_pos (by linarith)
    nlinarith
  have hviol_cut : normalizedViolation (socCutNormal xBar) 0 z = (‖xBar‖ - sBar) / √2 := by
    rw [normalizedViolation_apply, sub_zero, norm_socCutNormal, inner_socCutNormal,
      WithLp.toLp_fst, WithLp.toLp_snd, real_inner_self_eq_norm_sq]
    have hsqrt2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hnorm_pos.ne', hsqrt2]
  refine ⟨hcut_ne, prop_projection_valid xBar, hinner_z, hviol_cut, ?_, ?_⟩
  · intro a ha d hd
    exact hnorm_sub ▸ hdom a ha d hd
  · intro a d ha1 hd hmax
    obtain ⟨ha_eq, hd_eq⟩ := huniq a d ha1 hd (hnorm_sub.symm ▸ hmax)
    have hunit : ‖z - p‖⁻¹ • (z - p) = (√2 * ‖xBar‖)⁻¹ • socCutNormal xBar := by
      have hsqrt2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hdiff : ‖xBar‖ - sBar ≠ 0 := by linarith
      rw [hnorm_sub, hsub_eq, smul_smul]
      congr 1
      rw [inv_div, div_mul_div_comm, mul_inv, mul_comm √2 (‖xBar‖ - sBar),
        mul_div_mul_left _ _ hdiff]
      calc
        √2 / (2 * ‖xBar‖) = √2 / (√2 * √2 * ‖xBar‖) := by
          rw [← sq, Real.sq_sqrt (by norm_num)]
        _ = √2 / (√2 * (√2 * ‖xBar‖)) := by ring
        _ = 1 / (√2 * ‖xBar‖) := by
          simpa using mul_div_mul_left 1 (√2 * ‖xBar‖) hsqrt2
        _ = (√2)⁻¹ * ‖xBar‖⁻¹ := by rw [one_div, mul_inv]
    rw [hunit] at ha_eq
    have hd_zero : d = 0 := by
      rw [hd_eq, ha_eq, real_inner_smul_left, hinner_p, mul_zero]
    exact ⟨ha_eq, hd_zero⟩

/-- Deepest-cut theorem for `ProperCone.secondOrderCone E` when `0 < sBar` and
`(sBar, xBar) ∉ ProperCone.secondOrderCone E`: the cut `⟪xBar, x⟫_ℝ ≤ s ‖xBar‖` is valid, strictly
violated at `(sBar, xBar)`, and uniquely maximizes normalized violation. -/
theorem prop_projection_max_violation {sBar : ℝ} {xBar : E}
    (hnot : WithLp.toLp 2 (sBar, xBar) ∉ ProperCone.secondOrderCone E)
    (hs : 0 < sBar) :
    socCutNormal xBar ≠ 0 ∧
      IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
        (socCutNormal xBar) 0 ∧
      0 < inner ℝ (socCutNormal xBar) (WithLp.toLp 2 (sBar, xBar)) ∧
      normalizedViolation (socCutNormal xBar) 0 (WithLp.toLp 2 (sBar, xBar)) =
        (‖xBar‖ - sBar) / √2 ∧
      (∀ a : WithLp 2 (ℝ × E), a ≠ 0 → ∀ d : ℝ,
        IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) a d →
          normalizedViolation a d (WithLp.toLp 2 (sBar, xBar)) ≤ (‖xBar‖ - sBar) / √2) ∧
      (∀ a : WithLp 2 (ℝ × E), ∀ d : ℝ, ‖a‖ = 1 →
        IsValidLinearCut (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) a d →
          normalizedViolation a d (WithLp.toLp 2 (sBar, xBar)) = (‖xBar‖ - sBar) / √2 →
          a = (√2 * ‖xBar‖)⁻¹ • socCutNormal xBar ∧ d = 0) :=
  prop_projection_max_violation_of_neg_norm_lt hnot (by linarith [norm_nonneg xBar])

end GeneralHilbert

/-- Finite-dimensional specialization of second-order cone cut separation on
`{(s, x) ∈ ℝ × EuclideanSpace ℝ (Fin n) | 0 ≤ s ∧ ‖x‖ ≤ s}`. -/
theorem prop_projection_euclidean {n : ℕ} {sBar : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ (0 ≤ sBar ∧ ‖xBar‖ ≤ sBar)) (hs : 0 < sBar) :
    (∀ s : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ s → ‖x‖ ≤ s →
        inner ℝ xBar x ≤ s * ‖xBar‖) ∧
      sBar * ‖xBar‖ < inner ℝ xBar xBar ∧
      normalizedViolation (socCutNormal xBar) 0 (WithLp.toLp 2 (sBar, xBar)) =
        (‖xBar‖ - sBar) / √2 ∧
      (∀ a : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), a ≠ 0 → ∀ d : ℝ,
        IsValidLinearCut
          {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ z.fst} a d →
          normalizedViolation a d (WithLp.toLp 2 (sBar, xBar)) ≤ (‖xBar‖ - sBar) / √2) := by
  have hset : {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) | 0 ≤ z.fst ∧ ‖z.snd‖ ≤ z.fst} =
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) : Set _) := by
    ext z
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans (norm_nonneg _) h, h⟩⟩
  have hnot' : WithLp.toLp 2 (sBar, xBar) ∉
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) := by
    rw [ProperCone.mem_secondOrderCone_iff]
    intro hle
    exact hnot ⟨hs.le, hle⟩
  obtain ⟨_, hval, hviol, hnorm_v, hmax, _⟩ := prop_projection_max_violation hnot' hs
  refine ⟨?_, ?_, hnorm_v, ?_⟩
  · intro s x _ hxs
    have hz : WithLp.toLp 2 (s, x) ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) : Set _) :=
      ProperCone.mem_secondOrderCone_iff.mpr hxs
    have hle := hval (WithLp.toLp 2 (s, x)) hz
    rw [inner_socCutNormal, WithLp.toLp_fst, WithLp.toLp_snd] at hle
    linarith
  · rw [inner_socCutNormal, WithLp.toLp_fst, WithLp.toLp_snd] at hviol
    linarith
  · intro a ha d hd
    rw [hset] at hd
    exact hmax a ha d hd

end SecondOrderConeCuts

/-! ### Four-dimensional rotated cone, pullback cuts, and Euclidean counterexample -/

section RotatedConeCuts

private lemma ofLp_fin3_0 (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)).ofLp 0 = x := rfl
private lemma ofLp_fin3_1 (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)).ofLp 1 = y := rfl
private lemma ofLp_fin3_2 (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)).ofLp 2 = z := rfl

private lemma ofLp_fin4_0 (x y w z : ℝ) :
    (!₂[x, y, w, z] : EuclideanSpace ℝ (Fin 4)).ofLp 0 = x := rfl
private lemma ofLp_fin4_1 (x y w z : ℝ) :
    (!₂[x, y, w, z] : EuclideanSpace ℝ (Fin 4)).ofLp 1 = y := rfl
private lemma ofLp_fin4_2 (x y w z : ℝ) :
    (!₂[x, y, w, z] : EuclideanSpace ℝ (Fin 4)).ofLp 2 = w := rfl
private lemma ofLp_fin4_3 (x y w z : ℝ) :
    (!₂[x, y, w, z] : EuclideanSpace ℝ (Fin 4)).ofLp 3 = z := rfl

/-- Four-dimensional rotated second-order cone
`{(x, y, w, z) ∈ ℝ⁴ | 0 ≤ w ∧ 0 ≤ z ∧ x² + y² ≤ w * z}` in `EuclideanSpace ℝ (Fin 4)`. -/
def rotatedCone4 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | 0 ≤ p.ofLp 2 ∧ 0 ≤ p.ofLp 3 ∧ (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ≤ p.ofLp 2 * p.ofLp 3}

theorem rotatedCone4_def :
    rotatedCone4 = {p : EuclideanSpace ℝ (Fin 4) |
      0 ≤ p.ofLp 2 ∧ 0 ≤ p.ofLp 3 ∧ (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ≤ p.ofLp 2 * p.ofLp 3} := by
  rfl

@[simp]
theorem mem_rotatedCone4_iff {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ rotatedCone4 ↔
      0 ≤ p.ofLp 2 ∧ 0 ≤ p.ofLp 3 ∧ (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ≤ p.ofLp 2 * p.ofLp 3 :=
  Iff.rfl

/-- Linear isomorphism `p ↦ (p₂ + p₃, (2 p₀, 2 p₁, p₂ - p₃))` mapping `rotatedCone4` onto
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def rotatedToSoc :
    EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun p := WithLp.toLp 2 (p.ofLp 2 + p.ofLp 3,
    !₂[2 * p.ofLp 0, 2 * p.ofLp 1, p.ofLp 2 - p.ofLp 3])
  map_add' p q := by
    refine prodLp_ext ?_ ?_
    · simp only [WithLp.toLp_fst, WithLp.add_fst, PiLp.add_apply]
      ring
    · ext i
      match i with
      | 0 =>
        change 2 * (p.ofLp 0 + q.ofLp 0) = 2 * p.ofLp 0 + 2 * q.ofLp 0
        ring
      | 1 =>
        change 2 * (p.ofLp 1 + q.ofLp 1) = 2 * p.ofLp 1 + 2 * q.ofLp 1
        ring
      | 2 =>
        change (p.ofLp 2 + q.ofLp 2) - (p.ofLp 3 + q.ofLp 3) =
          (p.ofLp 2 - p.ofLp 3) + (q.ofLp 2 - q.ofLp 3)
        ring
  map_smul' c p := by
    refine prodLp_ext ?_ ?_
    · simp only [WithLp.toLp_fst, WithLp.smul_fst, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring
    · ext i
      match i with
      | 0 =>
        change 2 * (c * p.ofLp 0) = c * (2 * p.ofLp 0)
        ring
      | 1 =>
        change 2 * (c * p.ofLp 1) = c * (2 * p.ofLp 1)
        ring
      | 2 =>
        change c * p.ofLp 2 - c * p.ofLp 3 = c * (p.ofLp 2 - p.ofLp 3)
        ring
  invFun q := !₂[q.snd.ofLp 0 / 2, q.snd.ofLp 1 / 2,
    (q.fst + q.snd.ofLp 2) / 2, (q.fst - q.snd.ofLp 2) / 2]
  left_inv p := by
    ext i
    match i with
    | 0 =>
      change (2 * p.ofLp 0) / 2 = p.ofLp 0
      ring
    | 1 =>
      change (2 * p.ofLp 1) / 2 = p.ofLp 1
      ring
    | 2 =>
      change ((p.ofLp 2 + p.ofLp 3) + (p.ofLp 2 - p.ofLp 3)) / 2 = p.ofLp 2
      ring
    | 3 =>
      change ((p.ofLp 2 + p.ofLp 3) - (p.ofLp 2 - p.ofLp 3)) / 2 = p.ofLp 3
      ring
  right_inv q := by
    refine prodLp_ext ?_ ?_
    · change (q.fst + q.snd.ofLp 2) / 2 + (q.fst - q.snd.ofLp 2) / 2 = q.fst
      ring
    · ext i
      match i with
      | 0 =>
        change 2 * (q.snd.ofLp 0 / 2) = q.snd.ofLp 0
        ring
      | 1 =>
        change 2 * (q.snd.ofLp 1 / 2) = q.snd.ofLp 1
        ring
      | 2 =>
        change (q.fst + q.snd.ofLp 2) / 2 - (q.fst - q.snd.ofLp 2) / 2 = q.snd.ofLp 2
        ring

theorem rotatedToSoc_apply (p : EuclideanSpace ℝ (Fin 4)) :
    rotatedToSoc p = WithLp.toLp 2 (p.ofLp 2 + p.ofLp 3,
      !₂[2 * p.ofLp 0, 2 * p.ofLp 1, p.ofLp 2 - p.ofLp 3]) := by rfl

theorem rotatedToSoc_symm_apply (q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :
    rotatedToSoc.symm q = !₂[q.snd.ofLp 0 / 2, q.snd.ofLp 1 / 2,
      (q.fst + q.snd.ofLp 2) / 2, (q.fst - q.snd.ofLp 2) / 2] := by rfl

@[simp]
theorem rotatedToSoc_fst (p : EuclideanSpace ℝ (Fin 4)) :
    (rotatedToSoc p).fst = p.ofLp 2 + p.ofLp 3 := by rfl

@[simp]
theorem rotatedToSoc_snd (p : EuclideanSpace ℝ (Fin 4)) :
    (rotatedToSoc p).snd = !₂[2 * p.ofLp 0, 2 * p.ofLp 1, p.ofLp 2 - p.ofLp 3] := by rfl

private lemma norm_sq_fin3 (x y z : ℝ) :
    ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma inner_fin4 (a b : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 +
      a.ofLp 2 * b.ofLp 2 + a.ofLp 3 * b.ofLp 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

private lemma inner_fin3 (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- `rotatedToSoc` maps `rotatedCone4` bijectively onto `ProperCone.secondOrderCone (ℝ³)`. -/
theorem mem_rotatedCone4_iff_rotatedToSoc_mem {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ rotatedCone4 ↔ rotatedToSoc p ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := by
  rw [mem_rotatedCone4_iff, ProperCone.mem_secondOrderCone_iff, rotatedToSoc_fst, rotatedToSoc_snd]
  constructor
  · rintro ⟨hw, hz, hxy⟩
    have hsum : 0 ≤ p.ofLp 2 + p.ofLp 3 := add_nonneg hw hz
    have hsq : ‖(!₂[2 * p.ofLp 0, 2 * p.ofLp 1, p.ofLp 2 - p.ofLp 3] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (p.ofLp 2 + p.ofLp 3) ^ 2 := by
      rw [norm_sq_fin3]
      nlinarith
    nlinarith [norm_nonneg (!₂[2 * p.ofLp 0, 2 * p.ofLp 1, p.ofLp 2 - p.ofLp 3] :
      EuclideanSpace ℝ (Fin 3))]
  · intro hle
    have hsum : 0 ≤ p.ofLp 2 + p.ofLp 3 := le_trans (norm_nonneg _) hle
    have hsq : ‖(!₂[2 * p.ofLp 0, 2 * p.ofLp 1, p.ofLp 2 - p.ofLp 3] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (p.ofLp 2 + p.ofLp 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [norm_sq_fin3] at hsq
    have hxy : (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ≤ p.ofLp 2 * p.ofLp 3 := by nlinarith
    have hdiff_sq : (p.ofLp 2 - p.ofLp 3) ^ 2 ≤ (p.ofLp 2 + p.ofLp 3) ^ 2 := by
      nlinarith [sq_nonneg (2 * p.ofLp 0), sq_nonneg (2 * p.ofLp 1)]
    have habs : |p.ofLp 2 - p.ofLp 3| ≤ p.ofLp 2 + p.ofLp 3 := by
      have habs_sq : |p.ofLp 2 - p.ofLp 3| ^ 2 ≤ (p.ofLp 2 + p.ofLp 3) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (p.ofLp 2 - p.ofLp 3)]
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith, hxy⟩

/-- Euclidean norm `‖(2 p₀, 2 p₁, p₂ - p₃)‖` appearing in the rotated-cone separating cut. -/
noncomputable def cor1Norm (pBar : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ‖(!₂[2 * pBar.ofLp 0, 2 * pBar.ofLp 1, pBar.ofLp 2 - pBar.ofLp 3] : EuclideanSpace ℝ (Fin 3))‖

theorem cor1Norm_def (pBar : EuclideanSpace ℝ (Fin 4)) :
    cor1Norm pBar =
      ‖(!₂[2 * pBar.ofLp 0, 2 * pBar.ofLp 1, pBar.ofLp 2 - pBar.ofLp 3] :
        EuclideanSpace ℝ (Fin 3))‖ := by rfl

@[simp]
theorem cor1Norm_eq_norm_rotatedToSoc_snd (pBar : EuclideanSpace ℝ (Fin 4)) :
    cor1Norm pBar = ‖(rotatedToSoc pBar).snd‖ := by rfl

theorem cor1Norm_eq_sqrt (pBar : EuclideanSpace ℝ (Fin 4)) :
    cor1Norm pBar =
      √((2 * pBar.ofLp 0) ^ 2 + (2 * pBar.ofLp 1) ^ 2 + (pBar.ofLp 2 - pBar.ofLp 3) ^ 2) := by
  rw [cor1Norm_def, ← Real.sqrt_sq (norm_nonneg _), norm_sq_fin3]

/-- Separating cut normal vector `(4 x̄, 4 ȳ, (w̄ - z̄) - n₀, -(w̄ - z̄) - n₀)`
for `rotatedCone4`. -/
noncomputable def cor1CutNormal (pBar : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[4 * pBar.ofLp 0, 4 * pBar.ofLp 1,
    (pBar.ofLp 2 - pBar.ofLp 3) - cor1Norm pBar,
    -(pBar.ofLp 2 - pBar.ofLp 3) - cor1Norm pBar]

theorem cor1CutNormal_def (pBar : EuclideanSpace ℝ (Fin 4)) :
    cor1CutNormal pBar = !₂[4 * pBar.ofLp 0, 4 * pBar.ofLp 1,
      (pBar.ofLp 2 - pBar.ofLp 3) - cor1Norm pBar,
      -(pBar.ofLp 2 - pBar.ofLp 3) - cor1Norm pBar] := by rfl

@[simp]
theorem cor1CutNormal_zero (pBar : EuclideanSpace ℝ (Fin 4)) :
    (cor1CutNormal pBar).ofLp 0 = 4 * pBar.ofLp 0 := by rfl

@[simp]
theorem cor1CutNormal_one (pBar : EuclideanSpace ℝ (Fin 4)) :
    (cor1CutNormal pBar).ofLp 1 = 4 * pBar.ofLp 1 := by rfl

@[simp]
theorem cor1CutNormal_two (pBar : EuclideanSpace ℝ (Fin 4)) :
    (cor1CutNormal pBar).ofLp 2 = (pBar.ofLp 2 - pBar.ofLp 3) - cor1Norm pBar := by rfl

@[simp]
theorem cor1CutNormal_three (pBar : EuclideanSpace ℝ (Fin 4)) :
    (cor1CutNormal pBar).ofLp 3 = -(pBar.ofLp 2 - pBar.ofLp 3) - cor1Norm pBar := by rfl

/-- Exact pullback identity relating `cor1CutNormal pBar` on `ℝ⁴` to `socCutNormal` on `ℝ × ℝ³`
along `rotatedToSoc`. -/
theorem cor1CutNormal_inner_eq (pBar p : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (cor1CutNormal pBar) p =
      inner ℝ (socCutNormal (rotatedToSoc pBar).snd) (rotatedToSoc p) := by
  rw [inner_fin4, inner_socCutNormal, inner_fin3, cor1CutNormal_zero, cor1CutNormal_one,
    cor1CutNormal_two, cor1CutNormal_three, rotatedToSoc_fst, rotatedToSoc_snd,
    cor1Norm_eq_norm_rotatedToSoc_snd, rotatedToSoc_snd]
  change 4 * pBar.ofLp 0 * p.ofLp 0 + 4 * pBar.ofLp 1 * p.ofLp 1 +
      ((pBar.ofLp 2 - pBar.ofLp 3) - ‖!₂[2 * pBar.ofLp 0, 2 * pBar.ofLp 1,
        pBar.ofLp 2 - pBar.ofLp 3]‖) * p.ofLp 2 +
      (-(pBar.ofLp 2 - pBar.ofLp 3) - ‖!₂[2 * pBar.ofLp 0, 2 * pBar.ofLp 1,
        pBar.ofLp 2 - pBar.ofLp 3]‖) * p.ofLp 3 =
    2 * pBar.ofLp 0 * (2 * p.ofLp 0) + 2 * pBar.ofLp 1 * (2 * p.ofLp 1) +
      (pBar.ofLp 2 - pBar.ofLp 3) * (p.ofLp 2 - p.ofLp 3) -
      (p.ofLp 2 + p.ofLp 3) * ‖!₂[2 * pBar.ofLp 0, 2 * pBar.ofLp 1, pBar.ofLp 2 - pBar.ofLp 3]‖
  ring

/-- Dual norm `√(a₀² / 4 + a₁² / 4 + a₂² / 2 + a₃² / 2)` on `EuclideanSpace ℝ (Fin 4)` induced by
pushing linear functionals forward along `rotatedToSoc`. -/
noncomputable def socTransformedDualNorm (a : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  √((a.ofLp 0) ^ 2 / 4 + (a.ofLp 1) ^ 2 / 4 + (a.ofLp 2) ^ 2 / 2 + (a.ofLp 3) ^ 2 / 2)

theorem socTransformedDualNorm_def (a : EuclideanSpace ℝ (Fin 4)) :
    socTransformedDualNorm a =
      √((a.ofLp 0) ^ 2 / 4 + (a.ofLp 1) ^ 2 / 4 + (a.ofLp 2) ^ 2 / 2 + (a.ofLp 3) ^ 2 / 2) := by
  rfl

@[simp]
theorem socTransformedDualNorm_apply (a : EuclideanSpace ℝ (Fin 4)) :
    socTransformedDualNorm a =
      √((a.ofLp 0) ^ 2 / 4 + (a.ofLp 1) ^ 2 / 4 + (a.ofLp 2) ^ 2 / 2 + (a.ofLp 3) ^ 2 / 2) := by
  rfl

/-- Private inverse-adjoint map sending `a : ℝ⁴` to `u : ℝ × ℝ³` such that
`⟪a, p⟫ = ⟪u, rotatedToSoc p⟫` for all `p`. -/
private noncomputable def rotatedDualToSoc (a : EuclideanSpace ℝ (Fin 4)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 ((a.ofLp 2 + a.ofLp 3) / 2,
    !₂[a.ofLp 0 / 2, a.ofLp 1 / 2, (a.ofLp 2 - a.ofLp 3) / 2])

private lemma inner_rotatedDualToSoc (a p : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (rotatedDualToSoc a) (rotatedToSoc p) = inner ℝ a p := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (rotatedDualToSoc a).fst (rotatedToSoc p).fst +
    inner ℝ (rotatedDualToSoc a).snd (rotatedToSoc p).snd = inner ℝ a p
  rw [rotatedToSoc_fst, rotatedToSoc_snd, inner_fin3, inner_fin4]
  simp only [rotatedDualToSoc, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply,
    RCLike.conj_to_real]
  change (p.ofLp 2 + p.ofLp 3) * ((a.ofLp 2 + a.ofLp 3) / 2) +
      ((a.ofLp 0 / 2) * (2 * p.ofLp 0) + (a.ofLp 1 / 2) * (2 * p.ofLp 1) +
        ((a.ofLp 2 - a.ofLp 3) / 2) * (p.ofLp 2 - p.ofLp 3)) =
    a.ofLp 0 * p.ofLp 0 + a.ofLp 1 * p.ofLp 1 + a.ofLp 2 * p.ofLp 2 + a.ofLp 3 * p.ofLp 3
  ring

private lemma norm_rotatedDualToSoc (a : EuclideanSpace ℝ (Fin 4)) :
    ‖rotatedDualToSoc a‖ = socTransformedDualNorm a := by
  have hsq : ‖rotatedDualToSoc a‖ ^ 2 =
      (a.ofLp 0) ^ 2 / 4 + (a.ofLp 1) ^ 2 / 4 + (a.ofLp 2) ^ 2 / 2 + (a.ofLp 3) ^ 2 / 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    change inner ℝ (rotatedDualToSoc a).fst (rotatedDualToSoc a).fst +
      inner ℝ (rotatedDualToSoc a).snd (rotatedDualToSoc a).snd = _
    rw [inner_fin3]
    simp only [rotatedDualToSoc, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply,
      RCLike.conj_to_real, ofLp_fin3_0, ofLp_fin3_1, ofLp_fin3_2]
    ring
  rw [socTransformedDualNorm_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma rotatedDualToSoc_eq_zero_iff {a : EuclideanSpace ℝ (Fin 4)} :
    rotatedDualToSoc a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ w.fst) h0
    have hs0 := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ w.snd.ofLp 0) h0
    have hs1 := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ w.snd.ofLp 1) h0
    have hs2 := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ w.snd.ofLp 2) h0
    simp only [rotatedDualToSoc, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.zero_fst,
      WithLp.zero_snd, PiLp.zero_apply, ofLp_fin3_0, ofLp_fin3_1, ofLp_fin3_2] at hf hs0 hs1 hs2
    ext i
    match i with
    | 0 => simp only [PiLp.zero_apply]; linarith
    | 1 => simp only [PiLp.zero_apply]; linarith
    | 2 => simp only [PiLp.zero_apply]; linarith
    | 3 => simp only [PiLp.zero_apply]; linarith
  · rintro rfl
    refine prodLp_ext ?_ ?_
    · simp [rotatedDualToSoc]
    · ext i
      match i with
      | 0 => simp [rotatedDualToSoc]
      | 1 => simp [rotatedDualToSoc]
      | 2 => simp [rotatedDualToSoc]

private lemma rotatedDualToSoc_cor1CutNormal (pBar : EuclideanSpace ℝ (Fin 4)) :
    rotatedDualToSoc (cor1CutNormal pBar) = socCutNormal (rotatedToSoc pBar).snd := by
  refine prodLp_ext ?_ ?_
  · simp only [rotatedDualToSoc, WithLp.toLp_fst, cor1CutNormal_two, cor1CutNormal_three,
      socCutNormal_fst, cor1Norm_eq_norm_rotatedToSoc_snd]
    ring
  · ext i
    match i with
    | 0 =>
      simp only [rotatedDualToSoc, WithLp.toLp_snd, cor1CutNormal_zero, socCutNormal_snd,
        rotatedToSoc_snd, ofLp_fin3_0]
      ring
    | 1 =>
      simp only [rotatedDualToSoc, WithLp.toLp_snd, cor1CutNormal_one, socCutNormal_snd,
        rotatedToSoc_snd, ofLp_fin3_1]
      ring
    | 2 =>
      simp only [rotatedDualToSoc, WithLp.toLp_snd, cor1CutNormal_two, cor1CutNormal_three,
        socCutNormal_snd, rotatedToSoc_snd, ofLp_fin3_2]
      ring

/-- For every `pBar : ℝ⁴`, `(cor1CutNormal pBar, 0)` is a valid linear cut for `rotatedCone4`. -/
theorem cor_cuts_valid (pBar : EuclideanSpace ℝ (Fin 4)) :
    IsValidLinearCut rotatedCone4 (cor1CutNormal pBar) 0 := by
  intro p hp
  rw [cor1CutNormal_inner_eq]
  exact prop_projection_valid (rotatedToSoc pBar).snd (rotatedToSoc p)
    (mem_rotatedCone4_iff_rotatedToSoc_mem.mp hp)

/-- Coordinate form of rotated-cone cut validity for `x² + y² ≤ w * z` with `0 ≤ w` and `0 ≤ z`. -/
theorem cor_cuts_valid_scalar (xb yb wb zb : ℝ) {x y w z : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hxy : x ^ 2 + y ^ 2 ≤ w * z) :
    let n0 := √((2 * xb) ^ 2 + (2 * yb) ^ 2 + (wb - zb) ^ 2)
    4 * xb * x + 4 * yb * y + ((wb - zb) - n0) * w + (-(wb - zb) - n0) * z ≤ 0 := by
  let pBar : EuclideanSpace ℝ (Fin 4) := !₂[xb, yb, wb, zb]
  let p : EuclideanSpace ℝ (Fin 4) := !₂[x, y, w, z]
  have hp : p ∈ rotatedCone4 := by
    rw [mem_rotatedCone4_iff]
    exact ⟨hw, hz, hxy⟩
  have hle := cor_cuts_valid pBar p hp
  rw [inner_fin4, cor1CutNormal_zero, cor1CutNormal_one, cor1CutNormal_two, cor1CutNormal_three,
    cor1Norm_eq_sqrt] at hle
  simpa [pBar, p, ofLp_fin4_0, ofLp_fin4_1, ofLp_fin4_2, ofLp_fin4_3] using hle

/-- Whenever `pBar ∉ rotatedCone4` and `0 < pBar₂ + pBar₃`, `cor1CutNormal pBar` is nonzero and
strictly violated at `pBar`. -/
theorem cor_cuts_strictly_violated {pBar : EuclideanSpace ℝ (Fin 4)}
    (hnot : pBar ∉ rotatedCone4) (hwz : 0 < pBar.ofLp 2 + pBar.ofLp 3) :
    cor1CutNormal pBar ≠ 0 ∧ 0 < inner ℝ (cor1CutNormal pBar) pBar := by
  have hnot_soc : rotatedToSoc pBar ∉ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) :=
    fun h ↦ hnot (mem_rotatedCone4_iff_rotatedToSoc_mem.mpr h)
  have heq_lp : WithLp.toLp 2 ((rotatedToSoc pBar).fst, (rotatedToSoc pBar).snd) =
      rotatedToSoc pBar := prodLp_ext rfl rfl
  rw [← heq_lp] at hnot_soc
  have hs : 0 < (rotatedToSoc pBar).fst := hwz
  obtain ⟨hne, _, hpos, _, _, _⟩ := prop_projection_max_violation hnot_soc hs
  rw [heq_lp] at hpos
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' := congrArg rotatedDualToSoc h0
    rw [rotatedDualToSoc_cor1CutNormal, rotatedDualToSoc_eq_zero_iff.mpr rfl] at h0'
    exact hne h0'
  · rwa [cor1CutNormal_inner_eq]

/-- Coordinate form of strict rotated-cone cut violation when `pBar ∉ rotatedCone4` and
`0 < wb + zb`. -/
theorem cor_cuts_strictly_violated_scalar {xb yb wb zb : ℝ}
    (hnot : ¬ (0 ≤ wb ∧ 0 ≤ zb ∧ xb ^ 2 + yb ^ 2 ≤ wb * zb)) (hwz : 0 < wb + zb) :
    let n0 := √((2 * xb) ^ 2 + (2 * yb) ^ 2 + (wb - zb) ^ 2)
    0 < 4 * xb * xb + 4 * yb * yb + ((wb - zb) - n0) * wb + (-(wb - zb) - n0) * zb := by
  let pBar : EuclideanSpace ℝ (Fin 4) := !₂[xb, yb, wb, zb]
  have hpBar : pBar ∉ rotatedCone4 := by
    rw [mem_rotatedCone4_iff]
    simpa [pBar, ofLp_fin4_0, ofLp_fin4_1, ofLp_fin4_2, ofLp_fin4_3] using hnot
  have hwz' : 0 < pBar.ofLp 2 + pBar.ofLp 3 := by
    simpa [pBar, ofLp_fin4_2, ofLp_fin4_3] using hwz
  have hpos := (cor_cuts_strictly_violated hpBar hwz').2
  rw [inner_fin4, cor1CutNormal_zero, cor1CutNormal_one, cor1CutNormal_two, cor1CutNormal_three,
    cor1Norm_eq_sqrt] at hpos
  simpa [pBar, ofLp_fin4_0, ofLp_fin4_1, ofLp_fin4_2, ofLp_fin4_3] using hpos

/-- Optimality and uniqueness of `cor1CutNormal pBar` for `rotatedCone4` with respect to
`socTransformedDualNorm` whenever `pBar ∉ rotatedCone4` and `0 < pBar₂ + pBar₃`. -/
theorem cor_cuts_max_violation_transformed {pBar : EuclideanSpace ℝ (Fin 4)}
    (hnot : pBar ∉ rotatedCone4) (hwz : 0 < pBar.ofLp 2 + pBar.ofLp 3) :
    socTransformedDualNorm (cor1CutNormal pBar) = √2 * cor1Norm pBar ∧
      inner ℝ (cor1CutNormal pBar) pBar / socTransformedDualNorm (cor1CutNormal pBar) =
        (cor1Norm pBar - (pBar.ofLp 2 + pBar.ofLp 3)) / √2 ∧
      (∀ a : EuclideanSpace ℝ (Fin 4), a ≠ 0 → ∀ d : ℝ,
        IsValidLinearCut rotatedCone4 a d →
          (inner ℝ a pBar - d) / socTransformedDualNorm a ≤
            (cor1Norm pBar - (pBar.ofLp 2 + pBar.ofLp 3)) / √2) ∧
      (∀ a : EuclideanSpace ℝ (Fin 4), ∀ d : ℝ,
        socTransformedDualNorm a = 1 → IsValidLinearCut rotatedCone4 a d →
          (inner ℝ a pBar - d) / socTransformedDualNorm a =
            (cor1Norm pBar - (pBar.ofLp 2 + pBar.ofLp 3)) / √2 →
          a = (√2 * cor1Norm pBar)⁻¹ • cor1CutNormal pBar ∧ d = 0) := by
  have hnot_soc : rotatedToSoc pBar ∉ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) :=
    fun h ↦ hnot (mem_rotatedCone4_iff_rotatedToSoc_mem.mpr h)
  have heq_lp : WithLp.toLp 2 ((rotatedToSoc pBar).fst, (rotatedToSoc pBar).snd) =
      rotatedToSoc pBar := prodLp_ext rfl rfl
  rw [← heq_lp] at hnot_soc
  obtain ⟨_, _, _, hviol_soc, hmax_soc, huniq_soc⟩ := prop_projection_max_violation hnot_soc hwz
  rw [heq_lp] at hviol_soc
  have hnorm_cor : socTransformedDualNorm (cor1CutNormal pBar) = √2 * cor1Norm pBar := by
    rw [← norm_rotatedDualToSoc, rotatedDualToSoc_cor1CutNormal, norm_socCutNormal,
      cor1Norm_eq_norm_rotatedToSoc_snd]
  have hval_iff : ∀ (a : EuclideanSpace ℝ (Fin 4)) (d : ℝ),
      IsValidLinearCut rotatedCone4 a d ↔
        IsValidLinearCut (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) : Set _)
          (rotatedDualToSoc a) d := by
    intro a d
    constructor
    · intro ha q hq
      have hp : rotatedToSoc.symm q ∈ rotatedCone4 :=
        mem_rotatedCone4_iff_rotatedToSoc_mem.mpr (by simpa using hq)
      have hle := ha (rotatedToSoc.symm q) hp
      rw [← inner_rotatedDualToSoc, LinearEquiv.apply_symm_apply] at hle
      exact hle
    · intro hu p hp
      rw [← inner_rotatedDualToSoc]
      exact hu (rotatedToSoc p) (mem_rotatedCone4_iff_rotatedToSoc_mem.mp hp)
  refine ⟨hnorm_cor, ?_, ?_, ?_⟩
  · rw [cor1CutNormal_inner_eq, ← norm_rotatedDualToSoc, rotatedDualToSoc_cor1CutNormal]
    simpa [normalizedViolation_apply, cor1Norm_eq_norm_rotatedToSoc_snd, rotatedToSoc_fst] using
      hviol_soc
  · intro a ha d hd
    have hu_ne : rotatedDualToSoc a ≠ 0 := mt rotatedDualToSoc_eq_zero_iff.mp ha
    have hle := hmax_soc (rotatedDualToSoc a) hu_ne d ((hval_iff a d).mp hd)
    rw [heq_lp, normalizedViolation_apply, inner_rotatedDualToSoc, norm_rotatedDualToSoc] at hle
    exact hle
  · intro a d ha1 hd hmax
    have hu1 : ‖rotatedDualToSoc a‖ = 1 := by rwa [norm_rotatedDualToSoc]
    have hmax' : normalizedViolation (rotatedDualToSoc a) d
        (WithLp.toLp 2 ((rotatedToSoc pBar).fst, (rotatedToSoc pBar).snd)) =
        (‖(rotatedToSoc pBar).snd‖ - (rotatedToSoc pBar).fst) / √2 := by
      rw [heq_lp, normalizedViolation_apply, inner_rotatedDualToSoc, norm_rotatedDualToSoc]
      exact hmax
    obtain ⟨hu_eq, hd_eq⟩ := huniq_soc (rotatedDualToSoc a) d hu1 ((hval_iff a d).mp hd) hmax'
    refine ⟨?_, hd_eq⟩
    rw [← rotatedDualToSoc_cor1CutNormal, ← cor1Norm_eq_norm_rotatedToSoc_snd] at hu_eq
    have hlin : rotatedDualToSoc ((√2 * cor1Norm pBar)⁻¹ • cor1CutNormal pBar) =
        (√2 * cor1Norm pBar)⁻¹ • rotatedDualToSoc (cor1CutNormal pBar) := by
      refine prodLp_ext ?_ ?_
      · simp only [rotatedDualToSoc, WithLp.toLp_fst, WithLp.smul_fst, PiLp.smul_apply,
          smul_eq_mul]
        ring
      · ext i
        match i with
        | 0 =>
          change ((√2 * cor1Norm pBar)⁻¹ * (cor1CutNormal pBar).ofLp 0) / 2 =
            (√2 * cor1Norm pBar)⁻¹ * ((cor1CutNormal pBar).ofLp 0 / 2)
          ring
        | 1 =>
          change ((√2 * cor1Norm pBar)⁻¹ * (cor1CutNormal pBar).ofLp 1) / 2 =
            (√2 * cor1Norm pBar)⁻¹ * ((cor1CutNormal pBar).ofLp 1 / 2)
          ring
        | 2 =>
          change ((√2 * cor1Norm pBar)⁻¹ * (cor1CutNormal pBar).ofLp 2 -
              (√2 * cor1Norm pBar)⁻¹ * (cor1CutNormal pBar).ofLp 3) / 2 =
            (√2 * cor1Norm pBar)⁻¹ *
              (((cor1CutNormal pBar).ofLp 2 - (cor1CutNormal pBar).ofLp 3) / 2)
          ring
    rw [← hlin] at hu_eq
    have hdiff_zero : rotatedDualToSoc (a - (√2 * cor1Norm pBar)⁻¹ • cor1CutNormal pBar) = 0 := by
      refine prodLp_ext ?_ ?_
      · have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ w.fst) hu_eq
        simp only [rotatedDualToSoc, WithLp.toLp_fst, WithLp.zero_fst, PiLp.sub_apply] at hf ⊢
        linarith
      · ext i
        have hs := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ↦ w.snd.ofLp i) hu_eq
        match i with
        | 0 =>
          simp only [rotatedDualToSoc, WithLp.toLp_snd, WithLp.zero_snd, PiLp.sub_apply,
            PiLp.zero_apply, ofLp_fin3_0] at hs ⊢
          linarith
        | 1 =>
          simp only [rotatedDualToSoc, WithLp.toLp_snd, WithLp.zero_snd, PiLp.sub_apply,
            PiLp.zero_apply, ofLp_fin3_1] at hs ⊢
          linarith
        | 2 =>
          simp only [rotatedDualToSoc, WithLp.toLp_snd, WithLp.zero_snd, PiLp.sub_apply,
            PiLp.zero_apply, ofLp_fin3_2] at hs ⊢
          linarith
    exact sub_eq_zero.mp (rotatedDualToSoc_eq_zero_iff.mp hdiff_zero)

private lemma norm_sq_fin4 (x y w z : ℝ) :
    ‖(!₂[x, y, w, z] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
      x ^ 2 + y ^ 2 + w ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Counterexample demonstrating that `cor1CutNormal` does not maximize standard
Euclidean-normalized violation on `EuclideanSpace ℝ (Fin 4)`: at `pBar = (2, 0, 3, 0)`, the valid
linear cut `aAlt = (42, 0, -9, -49)` achieves strictly larger `normalizedViolation` than
`cor1CutNormal pBar = (8, 0, -2, -8)`. -/
theorem cor_cuts_not_euclidean_optimal_counterexample :
    let pBar : EuclideanSpace ℝ (Fin 4) := !₂[2, 0, 3, 0]
    let aAlt : EuclideanSpace ℝ (Fin 4) := !₂[42, 0, -9, -49]
    pBar ∉ rotatedCone4 ∧
      0 < pBar.ofLp 2 + pBar.ofLp 3 ∧
      aAlt ≠ 0 ∧
      IsValidLinearCut rotatedCone4 aAlt 0 ∧
      normalizedViolation (cor1CutNormal pBar) 0 pBar < normalizedViolation aAlt 0 pBar := by
  dsimp only
  let pBar : EuclideanSpace ℝ (Fin 4) := !₂[2, 0, 3, 0]
  let aAlt : EuclideanSpace ℝ (Fin 4) := !₂[42, 0, -9, -49]
  have hpBar_not : pBar ∉ rotatedCone4 := by
    rw [mem_rotatedCone4_iff]
    dsimp only [pBar]
    norm_num
  have hwz : 0 < pBar.ofLp 2 + pBar.ofLp 3 := by
    dsimp only [pBar]
    norm_num
  have haAlt_ne : aAlt ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) h0
    dsimp only [aAlt] at h0'
    norm_num at h0'
  have haAlt_valid : IsValidLinearCut rotatedCone4 aAlt 0 := by
    intro p hp
    rw [mem_rotatedCone4_iff] at hp
    obtain ⟨hw, hz, hxy⟩ := hp
    rw [inner_fin4]
    dsimp only [aAlt]
    change 42 * p.ofLp 0 + 0 * p.ofLp 1 + (-9) * p.ofLp 2 + (-49) * p.ofLp 3 ≤ 0
    by_cases hx : p.ofLp 0 ≤ 0
    · linarith
    · push Not at hx
      have hsq : (42 * p.ofLp 0) ^ 2 ≤ (9 * p.ofLp 2 + 49 * p.ofLp 3) ^ 2 := by
        nlinarith [sq_nonneg (9 * p.ofLp 2 - 49 * p.ofLp 3), sq_nonneg (p.ofLp 1)]
      nlinarith [sq_nonneg (9 * p.ofLp 2 + 49 * p.ofLp 3 - 42 * p.ofLp 0)]
  have hn0 : cor1Norm pBar = 5 := by
    rw [cor1Norm_eq_sqrt]
    dsimp only [pBar]
    have h25 : (2 * (2 : ℝ)) ^ 2 + (2 * 0) ^ 2 + (3 - 0) ^ 2 = 5 ^ 2 := by norm_num
    change √((2 * (2 : ℝ)) ^ 2 + (2 * 0) ^ 2 + (3 - 0) ^ 2) = 5
    rw [h25, Real.sqrt_sq (by norm_num)]
  have hcor_eq : cor1CutNormal pBar = !₂[8, 0, -2, -8] := by
    ext i
    match i with
    | 0 =>
      rw [cor1CutNormal_zero]
      dsimp only [pBar]
      norm_num
    | 1 =>
      rw [cor1CutNormal_one]
      dsimp only [pBar]
      norm_num
    | 2 =>
      rw [cor1CutNormal_two, hn0]
      dsimp only [pBar]
      norm_num
    | 3 =>
      rw [cor1CutNormal_three, hn0]
      dsimp only [pBar]
      norm_num
  have hnorm_cor_sq : ‖cor1CutNormal pBar‖ ^ 2 = 132 := by
    rw [hcor_eq, norm_sq_fin4]
    norm_num
  have hnorm_alt_sq : ‖aAlt‖ ^ 2 = 4246 := by
    rw [norm_sq_fin4]
    norm_num
  have hnorm_cor_pos : 0 < ‖cor1CutNormal pBar‖ := by
    nlinarith [norm_nonneg (cor1CutNormal pBar)]
  have hnorm_alt_pos : 0 < ‖aAlt‖ := norm_pos_iff.mpr haAlt_ne
  have hinner_cor : inner ℝ (cor1CutNormal pBar) pBar = 10 := by
    rw [hcor_eq, inner_fin4]
    dsimp only [pBar]
    norm_num
  have hinner_alt : inner ℝ aAlt pBar = 57 := by
    rw [inner_fin4]
    dsimp only [aAlt, pBar]
    norm_num
  have hv_cor_pos : 0 < normalizedViolation (cor1CutNormal pBar) 0 pBar := by
    rw [normalizedViolation_apply, hinner_cor, sub_zero]
    positivity
  have hv_alt_pos : 0 < normalizedViolation aAlt 0 pBar := by
    rw [normalizedViolation_apply, hinner_alt, sub_zero]
    positivity
  have hv_sq_lt : normalizedViolation (cor1CutNormal pBar) 0 pBar ^ 2 <
      normalizedViolation aAlt 0 pBar ^ 2 := by
    rw [normalizedViolation_apply, normalizedViolation_apply, hinner_cor, hinner_alt, sub_zero,
      sub_zero, div_pow, div_pow, hnorm_cor_sq, hnorm_alt_sq]
    norm_num
  have hv_lt : normalizedViolation (cor1CutNormal pBar) 0 pBar <
      normalizedViolation aAlt 0 pBar := by
    nlinarith
  exact ⟨hpBar_not, hwz, haAlt_ne, haAlt_valid, hv_lt⟩

end RotatedConeCuts

/-! ### Thermal-limit Euclidean ball projection and deepest linear cut -/

section ThermalCuts

section GeneralBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial nearest-point projection onto `Metric.closedBall (0 : E) r` for an exterior point `zBar`
when `0 ≤ r`: `t₀ = r / ‖zBar‖` satisfies `0 ≤ t₀ < 1`, lands on the sphere of radius `r` inside
the closed ball, and satisfies the variational inequality for metric projection. -/
theorem ball_projection_nearest {r : ℝ} {zBar : E}
    (hr : 0 ≤ r) (hzBar : zBar ∉ Metric.closedBall (0 : E) r) :
    let t₀ := r / ‖zBar‖
    0 ≤ t₀ ∧ t₀ < 1 ∧ (0 < r → 0 < t₀) ∧
      ‖t₀ • zBar‖ = r ∧
      t₀ • zBar ∈ Metric.closedBall (0 : E) r ∧
      ∀ y ∈ Metric.closedBall (0 : E) r, inner ℝ (zBar - t₀ • zBar) (y - t₀ • zBar) ≤ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hzBar
  push Not at hzBar
  have hnorm_pos : 0 < ‖zBar‖ := lt_of_le_of_lt hr hzBar
  dsimp only
  have ht0_nonneg : 0 ≤ r / ‖zBar‖ := div_nonneg hr hnorm_pos.le
  have ht0_lt : r / ‖zBar‖ < 1 := (div_lt_one hnorm_pos).mpr hzBar
  have hnorm_proj : ‖(r / ‖zBar‖) • zBar‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg ht0_nonneg, div_mul_cancel₀ _ hnorm_pos.ne']
  have hmem : (r / ‖zBar‖) • zBar ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_proj]
  refine ⟨ht0_nonneg, ht0_lt, fun hr_pos ↦ div_pos hr_pos hnorm_pos, hnorm_proj, hmem, ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hsub : zBar - (r / ‖zBar‖) • zBar = (1 - r / ‖zBar‖) • zBar := by
    rw [sub_smul, one_smul]
  rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hcancel : r / ‖zBar‖ * ‖zBar‖ ^ 2 = r * ‖zBar‖ := by
    field_simp [hnorm_pos.ne']
  rw [hcancel]
  have hcs : inner ℝ zBar y ≤ r * ‖zBar‖ := by
    calc
      inner ℝ zBar y ≤ ‖zBar‖ * ‖y‖ := real_inner_le_norm zBar y
      _ ≤ ‖zBar‖ * r := mul_le_mul_of_nonneg_left hy hnorm_pos.le
      _ = r * ‖zBar‖ := mul_comm _ _
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- For every radius `r : ℝ` and point `zBar : E`, `⟪zBar, z⟫_ℝ ≤ r ‖zBar‖` is a valid linear cut
for `Metric.closedBall (0 : E) r`. -/
theorem prop_thermalcuts_valid (r : ℝ) (zBar : E) :
    IsValidLinearCut (Metric.closedBall (0 : E) r) zBar (r * ‖zBar‖) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  calc
    inner ℝ zBar y ≤ ‖zBar‖ * ‖y‖ := real_inner_le_norm zBar y
    _ ≤ ‖zBar‖ * r := mul_le_mul_of_nonneg_left hy (norm_nonneg zBar)
    _ = r * ‖zBar‖ := mul_comm _ _

/-- Deepest-cut theorem for `Metric.closedBall (0 : E) r`: when `0 ≤ r` and `zBar` lies outside
the closed ball, `(zBar, r * ‖zBar‖)` is valid, strictly violated at `zBar`, achieves normalized
violation `‖zBar‖ - r`, and uniquely maximizes normalized violation among all nonzero valid linear
cuts. -/
theorem prop_thermalcuts_max_violation {r : ℝ} {zBar : E}
    (hr : 0 ≤ r) (hzBar : zBar ∉ Metric.closedBall (0 : E) r) :
    zBar ≠ 0 ∧
      IsValidLinearCut (Metric.closedBall (0 : E) r) zBar (r * ‖zBar‖) ∧
      r * ‖zBar‖ < inner ℝ zBar zBar ∧
      normalizedViolation zBar (r * ‖zBar‖) zBar = ‖zBar‖ - r ∧
      (∀ a : E, a ≠ 0 → ∀ d : ℝ, IsValidLinearCut (Metric.closedBall (0 : E) r) a d →
        normalizedViolation a d zBar ≤ ‖zBar‖ - r) ∧
      (∀ a : E, ∀ d : ℝ, ‖a‖ = 1 → IsValidLinearCut (Metric.closedBall (0 : E) r) a d →
        normalizedViolation a d zBar = ‖zBar‖ - r →
        a = ‖zBar‖⁻¹ • zBar ∧ d = r) := by
  obtain ⟨ht0_nonneg, ht0_lt, _, _, hp_mem, hopt⟩ := ball_projection_nearest hr hzBar
  have hlt : r < ‖zBar‖ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hzBar
    push Not at hzBar
    exact hzBar
  have hnorm_pos : 0 < ‖zBar‖ := lt_of_le_of_lt hr hlt
  have hz_ne : zBar ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  let p : E := (r / ‖zBar‖) • zBar
  have hsub : zBar - p = ((‖zBar‖ - r) / ‖zBar‖) • zBar := by
    calc
      zBar - (r / ‖zBar‖) • zBar = (1 - r / ‖zBar‖) • zBar := by rw [sub_smul, one_smul]
      _ = ((‖zBar‖ - r) / ‖zBar‖) • zBar := by
            congr 1
            field_simp [hnorm_pos.ne']
  have hc_pos : 0 < (‖zBar‖ - r) / ‖zBar‖ := div_pos (by linarith) hnorm_pos
  have hnorm_sub : ‖zBar - p‖ = ‖zBar‖ - r := by
    rw [hsub, norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']
  have hzp : zBar ≠ p := by
    intro heq
    have h0 : ‖zBar - p‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith
  obtain ⟨_, _, _, hdom, huniq⟩ := deepest_cut_of_nearest_point hp_mem hopt hzp
  have hviol_strict : r * ‖zBar‖ < inner ℝ zBar zBar := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith
  have hviol_eq : normalizedViolation zBar (r * ‖zBar‖) zBar = ‖zBar‖ - r := by
    rw [normalizedViolation_apply, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  refine ⟨hz_ne, prop_thermalcuts_valid r zBar, hviol_strict, hviol_eq, ?_, ?_⟩
  · intro a ha d hd
    exact hnorm_sub ▸ hdom a ha d hd
  · intro a d ha1 hd hmax
    obtain ⟨ha_eq, hd_eq⟩ := huniq a d ha1 hd (hnorm_sub.symm ▸ hmax)
    have hdiff_ne : ‖zBar‖ - r ≠ 0 := by linarith
    have hunit : ‖zBar - p‖⁻¹ • (zBar - p) = ‖zBar‖⁻¹ • zBar := by
      rw [hnorm_sub, hsub, smul_smul]
      congr 1
      field_simp [hnorm_pos.ne', hdiff_ne]
    rw [hunit] at ha_eq
    have hd_r : d = r := by
      rw [hd_eq, ha_eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    exact ⟨ha_eq, hd_r⟩

end GeneralBall

private lemma norm_sq_fin2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma norm_fin2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2]

private lemma inner_fin2 (a b : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Planar specialization of `prop_thermalcuts_max_violation` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem prop_thermalcuts_fin2 {r : ℝ} {zBar : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 ≤ r) (hzBar : zBar ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :
    IsValidLinearCut (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) zBar (r * ‖zBar‖) ∧
      r * ‖zBar‖ < zBar.ofLp 0 * zBar.ofLp 0 + zBar.ofLp 1 * zBar.ofLp 1 ∧
      normalizedViolation zBar (r * ‖zBar‖) zBar = ‖zBar‖ - r ∧
      (∀ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 → ∀ d : ℝ,
        IsValidLinearCut (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) a d →
          normalizedViolation a d zBar ≤ ‖zBar‖ - r) := by
  obtain ⟨_, hval, hstrict, hviol, hmax, _⟩ := prop_thermalcuts_max_violation hr hzBar
  rw [inner_fin2] at hstrict
  exact ⟨hval, hstrict, hviol, hmax⟩

/-- Scalar validity of planar thermal-limit cuts: whenever `0 ≤ r` and `x² + y² ≤ r²`,
`xBar * x + yBar * y ≤ r * √(xBar² + yBar²)`. -/
theorem thermal_cut_valid_scalar {r : ℝ} (hr : 0 ≤ r) (xBar yBar : ℝ) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ r ^ 2) :
    xBar * x + yBar * y ≤ r * √(xBar ^ 2 + yBar ^ 2) := by
  let zBar : EuclideanSpace ℝ (Fin 2) := !₂[xBar, yBar]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[x, y]
  have hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin2]
    exact Real.sqrt_le_iff.mpr ⟨hr, hxy⟩
  have hle := prop_thermalcuts_valid r zBar z hz
  rw [inner_fin2, norm_fin2] at hle
  dsimp only [zBar, z] at hle
  exact hle

/-- Scalar strict violation of planar thermal-limit cuts: whenever `0 ≤ r` and
`r² < xBar² + yBar²`, `r * √(xBar² + yBar²) < xBar * xBar + yBar * yBar`. -/
theorem thermal_cut_violated_scalar {r xBar yBar : ℝ} (hr : 0 ≤ r)
    (hviol : r ^ 2 < xBar ^ 2 + yBar ^ 2) :
    r * √(xBar ^ 2 + yBar ^ 2) < xBar * xBar + yBar * yBar := by
  let zBar : EuclideanSpace ℝ (Fin 2) := !₂[xBar, yBar]
  have hzBar : zBar ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin2]
    intro hle
    have hsq := (Real.sqrt_le_iff.mp hle).2
    linarith
  have hstrict := (prop_thermalcuts_fin2 hr hzBar).2.1
  rw [norm_fin2] at hstrict
  dsimp only [zBar] at hstrict
  exact hstrict

end ThermalCuts

end Papers.arxiv_2403_08800
