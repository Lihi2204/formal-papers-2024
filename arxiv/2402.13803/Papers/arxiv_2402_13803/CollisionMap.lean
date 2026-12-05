module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.CollisionState

/-!
# Single-Collision Dynamical Map and Colliding/Spectator Evolution Laws

Formalization of the reduced single-collision mapping $\mathfrak{C}$ (`nextSep`, `collisionMap`)
from Section 2.2 (`\label{EQUATSS2.2IterationSystm1}`, `\eqref{EQUATSS2.2CosinAngleVers1}`) and
its colliding/spectator component identities from Section 4.1
(`\eqref{EQUATSS4.1SysteDynamColSp}`–`\eqref{EQUATSS4.1EvoluCosinAngle}`) of Théophile Dolmaire
and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$*
(`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.nextSep`, `one_add_nextSep_eq_norm`, `nextSep_pos`.
- `Papers.arxiv_2402_13803.collisionMap`, `norm_collisionMap_ω₁`, `norm_collisionMap_ω₂`,
  `isAdmissible_collisionMap`, `inner_vel₁_collisionMap_ω₁`, `inner_vel₂_collisionMap_ω₂`,
  `inner_vel₂_collisionMap_ω₂_eq`.
- `Papers.arxiv_2402_13803.collisionMap_eta₁`, `collisionMap_eta₁_collSpec`,
  `collisionMap_eta₂`, `collisionMap_eta₂_collSpec`, `collisionMap_tang₁`,
  `collisionMap_tang₂`, `collisionMap_inner_ω`, `neg_collisionMap_inner_ω`,
  `collisionMap_normSq_vel₁`, `collisionMap_normSq_vel₂`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 and Section 4.1:
- Single-collision map $\mathfrak{C}$ (`\eqref{EQUATSS2.2IterationSystm1}`,
  `\eqref{EQUATSS2.2CosinAngleVers1}`): `nextSep`, `collisionMap`, `collisionMap_eta₁`,
  `collisionMap_eta₂`, `collisionMap_tang₁`, `collisionMap_tang₂`, `collisionMap_inner_ω`.
- Colliding/spectator reformulation (`\eqref{EQUATSS4.1SysteDynamColSp}`–
  `\eqref{EQUATSS4.1EvoluCosinAngle}`): `collisionMap_eta₁_collSpec`,
  `collisionMap_eta₂_collSpec`, `collisionMap_normSq_vel₁`, `collisionMap_normSq_vel₂`,
  `neg_collisionMap_inner_ω`.

## Formalization Notes

- In Section 4.1 (`\eqref{EQUATSS4.1EvoluNormeVitRl}`), the third term of the post-collisional
  norm-squared formula for $W_{c,n+1}$ is written with factor $\frac{(1+r)^2}{2}$; the exact
  expansion of $|W_1 - \frac{1+r}{2}(W_2 \cdot \omega_2')\omega_2'|^2$ has factor
  $\frac{(1+r)^2}{4}$, formalized in `collisionMap_normSq_vel₁`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

section CollisionMap

variable {d : ℕ}

/-- Post-collision excess separation `d' = \sqrt{1 + 2 \eta_1 \tau + |W_1|^2 \tau^2} - 1`
between particles `0` and `1` at `collisionTime c`. -/
noncomputable def nextSep (c : CollisionState d) : ℝ :=
  Real.sqrt (1 + 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2) - 1

theorem nextSep_def (c : CollisionState d) :
    nextSep c =
      Real.sqrt (1 + 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2) - 1 :=
  rfl

/-- Exact Euclidean norm identity `1 + nextSep c = ‖c.ω₁ + collisionTime c • c.vel₁‖`. -/
theorem one_add_nextSep_eq_norm {c : CollisionState d} (hω₁ : ‖c.ω₁‖ = 1) :
    1 + nextSep c = ‖c.ω₁ + collisionTime c • c.vel₁‖ := by
  have hsq : ‖c.ω₁ + collisionTime c • c.vel₁‖ ^ 2 =
      1 + 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hω₁, one_pow, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm, ← CollisionState.eta₁_def]
    ring
  rw [nextSep_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  ring

/-- Positivity of `nextSep c` under `c.IsNextCollision02`. -/
theorem nextSep_pos {c : CollisionState d} (hc : c.IsNextCollision02) : 0 < nextSep c := by
  have h1 := one_add_nextSep_eq_norm hc.norm_ω₁
  have h2 := lt_norm_free_contact_of_pos hc.norm_ω₁ hc.eta₁_pos (collisionTime_pos hc)
  linarith

/-- Complete single-collision mapping `\mathfrak{C}` sending `(ω₁, W₁, d, ω₂, W₂)` after a
`(0, 1)` collision to `(ω₁', W₁', d', ω₂', W₂')` just after the next `(0, 2)` collision. -/
noncomputable def collisionMap (r : ℝ) (c : CollisionState d) : CollisionState d :=
  let τ := collisionTime c
  let ω₂' := (1 + c.sep) • c.ω₂ + τ • c.vel₂
  { ω₁ := (1 + nextSep c)⁻¹ • (c.ω₁ + τ • c.vel₁)
    vel₁ := c.vel₁ - ((1 + r) / 2 * ⟪c.vel₂, ω₂'⟫) • ω₂'
    sep := nextSep c
    ω₂ := ω₂'
    vel₂ := c.vel₂ - ((1 + r) * ⟪c.vel₂, ω₂'⟫) • ω₂' }

theorem collisionMap_def (r : ℝ) (c : CollisionState d) :
    collisionMap r c =
      let τ := collisionTime c
      let ω₂' := (1 + c.sep) • c.ω₂ + τ • c.vel₂
      ⟨(1 + nextSep c)⁻¹ • (c.ω₁ + τ • c.vel₁),
        c.vel₁ - ((1 + r) / 2 * ⟪c.vel₂, ω₂'⟫) • ω₂',
        nextSep c,
        ω₂',
        c.vel₂ - ((1 + r) * ⟪c.vel₂, ω₂'⟫) • ω₂'⟩ := rfl

@[simp, grind =] theorem collisionMap_ω₁ (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).ω₁ = (1 + nextSep c)⁻¹ • (c.ω₁ + collisionTime c • c.vel₁) := rfl

@[simp, grind =] theorem collisionMap_ω₂ (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).ω₂ = (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂ := rfl

@[simp, grind =] theorem collisionMap_sep (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).sep = nextSep c := rfl

@[simp, grind =] theorem collisionMap_vel₁ (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).vel₁ =
      c.vel₁ - ((1 + r) / 2 * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
        ((1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂) := rfl

@[simp, grind =] theorem collisionMap_vel₂ (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).vel₂ =
      c.vel₂ - ((1 + r) * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
        ((1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂) := rfl

/-- Unit-norm preservation of `(collisionMap r c).ω₁` under `c.IsNextCollision02`. -/
theorem norm_collisionMap_ω₁ {r : ℝ} {c : CollisionState d} (hc : c.IsNextCollision02) :
    ‖(collisionMap r c).ω₁‖ = 1 := by
  have h1 : 1 + nextSep c = ‖c.ω₁ + collisionTime c • c.vel₁‖ :=
    one_add_nextSep_eq_norm hc.norm_ω₁
  have hpos : 0 < 1 + nextSep c := by linarith [nextSep_pos hc]
  rw [collisionMap_ω₁, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← h1,
    inv_mul_cancel₀ hpos.ne']

/-- Unit-norm preservation of `(collisionMap r c).ω₂` under `c.IsNextCollision02`. -/
theorem norm_collisionMap_ω₂ {r : ℝ} {c : CollisionState d} (hc : c.IsNextCollision02) :
    ‖(collisionMap r c).ω₂‖ = 1 := by
  rw [collisionMap_ω₂]
  exact norm_free_sep_at_collisionTime hc

/-- Admissibility preservation under `collisionMap` when `c.IsNextCollision02`. -/
theorem isAdmissible_collisionMap (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    (collisionMap r c).IsAdmissible :=
  ⟨norm_collisionMap_ω₁ hc, norm_collisionMap_ω₂ hc, nextSep_pos hc⟩

/-- Inner product `⟪c.vel₁, (collisionMap r c).ω₁⟫` in terms of `c.eta₁` and `collisionTime c`. -/
theorem inner_vel₁_collisionMap_ω₁ (r : ℝ) (c : CollisionState d) :
    ⟪c.vel₁, (collisionMap r c).ω₁⟫ =
      (c.eta₁ + collisionTime c * ‖c.vel₁‖ ^ 2) / (1 + nextSep c) := by
  rw [collisionMap_ω₁, inner_smul_right, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, ← CollisionState.eta₁_def, inv_mul_eq_div]

/-- Inner product `⟪c.vel₂, (collisionMap r c).ω₂⟫ = (1 + c.sep) c.eta₂ + \tau |W_2|^2`. -/
theorem inner_vel₂_collisionMap_ω₂ (r : ℝ) (c : CollisionState d) :
    ⟪c.vel₂, (collisionMap r c).ω₂⟫ = (1 + c.sep) * c.eta₂ + collisionTime c * ‖c.vel₂‖ ^ 2 := by
  rw [collisionMap_ω₂, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, ← CollisionState.eta₂_def]

/-- Simplified inner product `⟪c.vel₂, (collisionMap r c).ω₂⟫ = (1 + d) \eta_2 \sqrt{1 - \zeta}`.
-/
theorem inner_vel₂_collisionMap_ω₂_eq (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    ⟪c.vel₂, (collisionMap r c).ω₂⟫ = (1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam) := by
  rw [collisionMap_ω₂]
  exact inner_vel₂_nextDir hc

/-- Post-collisional normal component `(collisionMap r c).eta₁` (Section 2.2 form). -/
theorem collisionMap_eta₁ (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).eta₁ =
      (c.eta₁ + collisionTime c * ‖c.vel₁‖ ^ 2) / (1 + nextSep c) -
        (1 + r) / 2 * ⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ *
          ((1 + c.sep) * c.eta₂ + collisionTime c * ‖c.vel₂‖ ^ 2) := by
  rw [CollisionState.eta₁_def, collisionMap_vel₁, ← collisionMap_ω₂ r c, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm ((collisionMap r c).ω₂)
    (collisionMap r c).ω₁, inner_vel₁_collisionMap_ω₁, inner_vel₂_collisionMap_ω₂]
  ring

/-- Colliding/spectator form of `(collisionMap r c).eta₁` (Section 4.1 form). -/
theorem collisionMap_eta₁_collSpec (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    (collisionMap r c).eta₁ =
      c.eta₁ / (1 + nextSep c) -
        (1 + r) / 2 * (1 + c.sep) * Real.sqrt (1 - c.zkParam) *
          (-⟪(collisionMap r c).ω₂, (collisionMap r c).ω₁⟫) * (-c.eta₂) +
        collisionTime c * ‖c.vel₁‖ ^ 2 / (1 + nextSep c) := by
  rw [CollisionState.eta₁_def, collisionMap_vel₁, ← collisionMap_ω₂ r c, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, inner_vel₁_collisionMap_ω₁,
    inner_vel₂_collisionMap_ω₂_eq r hc]
  ring

/-- Post-collisional normal component `(collisionMap r c).eta₂` (Section 2.2 form). -/
theorem collisionMap_eta₂ (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    (collisionMap r c).eta₂ =
      -r * (1 + c.sep) * c.eta₂ - r * collisionTime c * ‖c.vel₂‖ ^ 2 := by
  rw [CollisionState.eta₂_def, collisionMap_vel₂, ← collisionMap_ω₂ r c, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
    norm_collisionMap_ω₂ hc, one_pow, mul_one, inner_vel₂_collisionMap_ω₂]
  ring

/-- Colliding/spectator form of `(collisionMap r c).eta₂ = r(1 + d)\sqrt{1 - \zeta}(-\eta_2)`. -/
theorem collisionMap_eta₂_collSpec (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    (collisionMap r c).eta₂ = r * (1 + c.sep) * Real.sqrt (1 - c.zkParam) * (-c.eta₂) := by
  rw [CollisionState.eta₂_def, collisionMap_vel₂, ← collisionMap_ω₂ r c, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
    norm_collisionMap_ω₂ hc, one_pow, mul_one, inner_vel₂_collisionMap_ω₂_eq r hc]
  ring

/-- Post-collisional tangential component `(collisionMap r c).tang₁`. -/
theorem collisionMap_tang₁ (r : ℝ) (c : CollisionState d) :
    (collisionMap r c).tang₁ =
      c.vel₁ - ⟪c.vel₁, (collisionMap r c).ω₁⟫ • (collisionMap r c).ω₁ +
        ((1 + r) / 2 * ⟪c.vel₂, (collisionMap r c).ω₂⟫) •
          (⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ • (collisionMap r c).ω₁ -
            (collisionMap r c).ω₂) := by
  rw [CollisionState.tang₁_def, CollisionState.eta₁_def, collisionMap_vel₁,
    ← collisionMap_ω₂ r c, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_comm (collisionMap r c).ω₂ (collisionMap r c).ω₁]
  module

/-- Post-collisional tangential component `(collisionMap r c).tang₂`. -/
theorem collisionMap_tang₂ (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    (collisionMap r c).tang₂ =
      c.vel₂ - ⟪c.vel₂, (collisionMap r c).ω₂⟫ • (collisionMap r c).ω₂ := by
  rw [CollisionState.tang₂_def, collisionMap_eta₂ r hc, collisionMap_vel₂, ← collisionMap_ω₂ r c,
    inner_vel₂_collisionMap_ω₂]
  have hscal : -r * (1 + c.sep) * c.eta₂ - r * collisionTime c * ‖c.vel₂‖ ^ 2 =
      -r * ((1 + c.sep) * c.eta₂ + collisionTime c * ‖c.vel₂‖ ^ 2) := by ring
  rw [hscal]
  module

/-- Evolution of the angle cosine `⟪ω₁', ω₂'⟫` under `collisionMap`. -/
theorem collisionMap_inner_ω (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    ⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ =
      (1 + c.sep) / (1 + nextSep c) * ⟪c.ω₁, c.ω₂⟫ +
        (1 / (1 + nextSep c) * ⟪c.ω₁, c.vel₂⟫ +
          (1 + c.sep) / (1 + nextSep c) * ⟪c.ω₂, c.vel₁⟫) * collisionTime c +
        ⟪c.vel₁, c.vel₂⟫ / (1 + nextSep c) * collisionTime c ^ 2 := by
  have h1 : 1 + nextSep c ≠ 0 := by linarith [nextSep_pos hc]
  simp only [collisionMap_ω₁, collisionMap_ω₂, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial, real_inner_comm c.vel₁ c.ω₂]
  field_simp [h1]
  ring

/-- Negated cosine evolution `-⟪ω₁', ω₂'⟫` in Section 4.1 colliding/spectator form. -/
theorem neg_collisionMap_inner_ω (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    -⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ =
      (1 + c.sep) / (1 + nextSep c) * (-⟪c.ω₁, c.ω₂⟫) -
        1 / (1 + nextSep c) * collisionTime c * ⟪c.ω₁, c.vel₂⟫ -
        (1 + c.sep) / (1 + nextSep c) * collisionTime c * ⟪c.ω₂, c.vel₁⟫ -
        1 / (1 + nextSep c) * collisionTime c ^ 2 * ⟪c.vel₁, c.vel₂⟫ := by
  rw [collisionMap_inner_ω r hc]
  ring

/-- Exact squared norm of `(collisionMap r c).vel₁` (with exact factor `(1 + r)^2 / 4`). -/
theorem collisionMap_normSq_vel₁ (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    ‖(collisionMap r c).vel₁‖ ^ 2 =
      ‖c.vel₁‖ ^ 2 -
        (1 + r) * ⟪c.vel₂, (collisionMap r c).ω₂⟫ * ⟪c.vel₁, (collisionMap r c).ω₂⟫ +
        (1 + r) ^ 2 / 4 * ⟪c.vel₂, (collisionMap r c).ω₂⟫ ^ 2 := by
  rw [collisionMap_vel₁, ← collisionMap_ω₂ r c, norm_sub_sq_real, norm_smul,
    norm_collisionMap_ω₂ hc, Real.norm_eq_abs, mul_one, sq_abs, inner_smul_right]
  ring

/-- Exact squared norm of `(collisionMap r c).vel₂`. -/
theorem collisionMap_normSq_vel₂ (r : ℝ) {c : CollisionState d} (hc : c.IsNextCollision02) :
    ‖(collisionMap r c).vel₂‖ ^ 2 =
      ‖c.vel₂‖ ^ 2 + (r ^ 2 - 1) * ⟪c.vel₂, (collisionMap r c).ω₂⟫ ^ 2 := by
  rw [collisionMap_vel₂, ← collisionMap_ω₂ r c, norm_sub_sq_real, norm_smul,
    norm_collisionMap_ω₂ hc, Real.norm_eq_abs, mul_one, sq_abs, inner_smul_right]
  ring

end CollisionMap

end Papers.arxiv_2402_13803
