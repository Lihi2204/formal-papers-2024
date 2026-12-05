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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reduced Collision State Space and Collision Time Estimates

Formalization of the reduced $(4d - 1)$-dimensional single-collision state space, Zhou–Kadanoff
parameter $\zeta$, next-collision time $\tau$, and elementary collision-time bounds from
Section 2.2 (`\label{EQUATSS2.2DefinParZK_zeta}`–`\label{EQUATSS2.2TempsColliTauV3}`),
Section 3.3 (`\eqref{EQUATSS3.3AsympCompa_Tau_Zeta_}`), and Section 4.1
(`\eqref{EQUATSS4.1_Controle_Tau_n}`) of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse
of inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.CollisionState`, `CollisionState.toProd`, `CollisionState.eta₁`,
  `CollisionState.eta₂`, `CollisionState.tang₁`, `CollisionState.tang₂`, `CollisionState.swap`,
  `CollisionState.IsAdmissible`, `CollisionState.zkParam`, `CollisionState.IsNextCollision02`.
- `Papers.arxiv_2402_13803.collisionTime`, `collisionTime_pos`, `collisionTime_eq_sub_sqrt`,
  `inner_vel₂_nextDir`, `inner_vel₂_nextDir_neg`, `norm_free_sep_at_collisionTime`,
  `lt_norm_free_sep_of_mem_Ico`, `lt_norm_free_contact_of_pos`, `half_mul_le_one_sub_sqrt`,
  `one_sub_sqrt_le`, `one_sub_sqrt_le_quadratic`, `mul_two_add_div_sq_le`, `collisionTime_ge`,
  `collisionTime_le`, `collisionTime_le_mul_zkParam`, `collisionTime_le_two_mul_zkParam`,
  `collisionTime_le_two_sep_div`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2, Section 3.3, and
Section 4.1:
- Reduced state $(\omega_1, W_1, d, \omega_2, W_2)$:
  `CollisionState`, `CollisionState.IsAdmissible`.
- Zhou–Kadanoff parameter $\zeta$ (`\eqref{EQUATSS2.2DefinParZK_zeta}`) and collision time $\tau$
  (`\eqref{EQUATSS2.2TempsColliTauV2}`, `\eqref{EQUATSS2.2TempsColliTauV3}`): `zkParam`,
  `collisionTime`, `collisionTime_eq_sub_sqrt`, `norm_free_sep_at_collisionTime`.
- Collision-time bounds (`\eqref{EQUATSS3.3AsympCompa_Tau_Zeta_}`,
  `\eqref{EQUATSS4.1_Controle_Tau_n}`): `half_mul_le_one_sub_sqrt`, `one_sub_sqrt_le`,
  `one_sub_sqrt_le_quadratic`, `mul_two_add_div_sq_le`, `collisionTime_ge`, `collisionTime_le`,
  `collisionTime_le_two_mul_zkParam`, `collisionTime_le_two_sep_div`.

## Formalization Notes

- In Section 2.2 (just after `\eqref{EQUATSS2.2LoiEvDistaInit1}`), the prose prints
  $1 + d = |x_2 - x_1|$ alongside $x_2 - x_0 = (1 + d)\omega_2$; the intended separation is
  $1 + d = |x_2 - x_0|$.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Reduced single-collision state space -/

/-- Reduced relative state `(\omega_1, W_1, d, \omega_2, W_2)` in the frame of particle `0`,
where pair `(0, 1)` is in contact along `\omega_1` and pair `(0, 2)` has separation `1 + d`
along `\omega_2`. -/
@[ext]
structure CollisionState (d : ℕ) : Type where
  /-- Contact direction `(x_1 - x_0) / |x_1 - x_0|` from particle `0` to particle `1`. -/
  ω₁ : EuclideanSpace ℝ (Fin d)
  /-- Relative velocity `v_1 - v_0` of particle `1` with respect to particle `0`. -/
  vel₁ : EuclideanSpace ℝ (Fin d)
  /-- Excess separation `|x_2 - x_0| - 1` between particle `0` and particle `2`. -/
  sep : ℝ
  /-- Unit direction `(x_2 - x_0) / |x_2 - x_0|` from particle `0` to particle `2`. -/
  ω₂ : EuclideanSpace ℝ (Fin d)
  /-- Relative velocity `v_2 - v_0` of particle `2` with respect to particle `0`. -/
  vel₂ : EuclideanSpace ℝ (Fin d)

namespace CollisionState

variable {d : ℕ}

/-- Canonical equivalence between `CollisionState d` and its 5-tuple of coordinates. -/
def toProd :
    CollisionState d ≃
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) where
  toFun c := (c.ω₁, c.vel₁, c.sep, c.ω₂, c.vel₂)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toProd_def (c : CollisionState d) :
    c.toProd = (c.ω₁, c.vel₁, c.sep, c.ω₂, c.vel₂) := rfl

@[simp, grind =] theorem toProd_apply (c : CollisionState d) :
    c.toProd = (c.ω₁, c.vel₁, c.sep, c.ω₂, c.vel₂) := rfl

@[simp, grind =] theorem toProd_symm_apply
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (CollisionState.toProd (d := d)).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ := rfl

/-- Normal component `\eta_1 = ⟪W_1, \omega_1⟫` of the first relative velocity. -/
noncomputable def eta₁ (c : CollisionState d) : ℝ := ⟪c.vel₁, c.ω₁⟫

theorem eta₁_def (c : CollisionState d) : c.eta₁ = ⟪c.vel₁, c.ω₁⟫ := rfl

/-- Normal component `\eta_2 = ⟪W_2, \omega_2⟫` of the second relative velocity. -/
noncomputable def eta₂ (c : CollisionState d) : ℝ := ⟪c.vel₂, c.ω₂⟫

theorem eta₂_def (c : CollisionState d) : c.eta₂ = ⟪c.vel₂, c.ω₂⟫ := rfl

/-- Tangential component `W_1^\perp = W_1 - \eta_1 \omega_1` of the first relative velocity. -/
noncomputable def tang₁ (c : CollisionState d) : EuclideanSpace ℝ (Fin d) :=
  c.vel₁ - c.eta₁ • c.ω₁

theorem tang₁_def (c : CollisionState d) : c.tang₁ = c.vel₁ - c.eta₁ • c.ω₁ := rfl

/-- Tangential component `W_2^\perp = W_2 - \eta_2 \omega_2` of the second relative velocity. -/
noncomputable def tang₂ (c : CollisionState d) : EuclideanSpace ℝ (Fin d) :=
  c.vel₂ - c.eta₂ • c.ω₂

theorem tang₂_def (c : CollisionState d) : c.tang₂ = c.vel₂ - c.eta₂ • c.ω₂ := rfl

@[simp, grind =] theorem inner_tang₁_ω₁ {c : CollisionState d} (h : ‖c.ω₁‖ = 1) :
    ⟪c.tang₁, c.ω₁⟫ = 0 := by
  rw [tang₁_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, h, one_pow, mul_one, ← eta₁_def, sub_self]

@[simp, grind =] theorem inner_tang₂_ω₂ {c : CollisionState d} (h : ‖c.ω₂‖ = 1) :
    ⟪c.tang₂, c.ω₂⟫ = 0 := by
  rw [tang₂_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, h, one_pow, mul_one, ← eta₂_def, sub_self]

/-- Normal–tangential decomposition of `c.vel₁`. -/
theorem vel₁_eq_eta₁_add_tang₁ (c : CollisionState d) : c.vel₁ = c.eta₁ • c.ω₁ + c.tang₁ := by
  rw [tang₁_def]; abel

/-- Normal–tangential decomposition of `c.vel₂`. -/
theorem vel₂_eq_eta₂_add_tang₂ (c : CollisionState d) : c.vel₂ = c.eta₂ • c.ω₂ + c.tang₂ := by
  rw [tang₂_def]; abel

@[simp, grind =] theorem norm_sq_vel₁ {c : CollisionState d} (h : ‖c.ω₁‖ = 1) :
    ‖c.vel₁‖ ^ 2 = c.eta₁ ^ 2 + ‖c.tang₁‖ ^ 2 := by
  conv_lhs => rw [vel₁_eq_eta₁_add_tang₁ c]
  rw [norm_add_sq_real, norm_smul, h, Real.norm_eq_abs, mul_one, sq_abs,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm, inner_tang₁_ω₁ h]
  ring

@[simp, grind =] theorem norm_sq_vel₂ {c : CollisionState d} (h : ‖c.ω₂‖ = 1) :
    ‖c.vel₂‖ ^ 2 = c.eta₂ ^ 2 + ‖c.tang₂‖ ^ 2 := by
  conv_lhs => rw [vel₂_eq_eta₂_add_tang₂ c]
  rw [norm_add_sq_real, norm_smul, h, Real.norm_eq_abs, mul_one, sq_abs,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm, inner_tang₂_ω₂ h]
  ring

/-- Swaps the roles of particles `1` and `2` in a reduced state while preserving `sep`. -/
def swap (c : CollisionState d) : CollisionState d where
  ω₁ := c.ω₂
  vel₁ := c.vel₂
  sep := c.sep
  ω₂ := c.ω₁
  vel₂ := c.vel₁

theorem swap_def (c : CollisionState d) :
    c.swap = ⟨c.ω₂, c.vel₂, c.sep, c.ω₁, c.vel₁⟩ := rfl

@[simp, grind =] theorem swap_ω₁ (c : CollisionState d) : c.swap.ω₁ = c.ω₂ := rfl
@[simp, grind =] theorem swap_vel₁ (c : CollisionState d) : c.swap.vel₁ = c.vel₂ := rfl
@[simp, grind =] theorem swap_sep (c : CollisionState d) : c.swap.sep = c.sep := rfl
@[simp, grind =] theorem swap_ω₂ (c : CollisionState d) : c.swap.ω₂ = c.ω₁ := rfl
@[simp, grind =] theorem swap_vel₂ (c : CollisionState d) : c.swap.vel₂ = c.vel₁ := rfl
@[simp, grind =] theorem swap_swap (c : CollisionState d) : c.swap.swap = c := rfl
@[simp, grind =] theorem swap_eta₁ (c : CollisionState d) : c.swap.eta₁ = c.eta₂ := rfl
@[simp, grind =] theorem swap_eta₂ (c : CollisionState d) : c.swap.eta₂ = c.eta₁ := rfl
@[simp, grind =] theorem swap_tang₁ (c : CollisionState d) : c.swap.tang₁ = c.tang₂ := rfl
@[simp, grind =] theorem swap_tang₂ (c : CollisionState d) : c.swap.tang₂ = c.tang₁ := rfl

/-- Geometric admissibility of a reduced state: `‖\omega_1‖ = 1`, `‖\omega_2‖ = 1`, and `0 < d`.
-/
def IsAdmissible (c : CollisionState d) : Prop :=
  ‖c.ω₁‖ = 1 ∧ ‖c.ω₂‖ = 1 ∧ 0 < c.sep

theorem isAdmissible_def (c : CollisionState d) :
    c.IsAdmissible ↔ ‖c.ω₁‖ = 1 ∧ ‖c.ω₂‖ = 1 ∧ 0 < c.sep := Iff.rfl

@[simp, grind =] theorem isAdmissible_swap (c : CollisionState d) :
    c.swap.IsAdmissible ↔ c.IsAdmissible := by
  simp only [isAdmissible_def, swap_ω₁, swap_ω₂, swap_sep]
  tauto

/-- Zhou–Kadanoff parameter `\zeta = d(2 + d)|W_2|^2 / ((1 + d)^2 \eta_2^2)`. -/
noncomputable def zkParam (c : CollisionState d) : ℝ :=
  c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2 / ((1 + c.sep) ^ 2 * c.eta₂ ^ 2)

theorem zkParam_def (c : CollisionState d) :
    c.zkParam = c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2 / ((1 + c.sep) ^ 2 * c.eta₂ ^ 2) := rfl

/-- Nonnegativity of `zkParam` whenever `0 ≤ c.sep`. -/
theorem zkParam_nonneg {c : CollisionState d} (hsep : 0 ≤ c.sep) : 0 ≤ c.zkParam := by
  rw [zkParam_def]
  positivity

/-- Predicate expressing that `c` is admissible with `(0, 1)` post-collisional (`\eta_1 > 0`)
and `(0, 2)` approaching toward a collision (`\eta_2 < 0` and `\zeta < 1`). -/
def IsNextCollision02 (c : CollisionState d) : Prop :=
  c.IsAdmissible ∧ 0 < c.eta₁ ∧ c.eta₂ < 0 ∧ c.zkParam < 1

theorem isNextCollision02_def (c : CollisionState d) :
    c.IsNextCollision02 ↔ c.IsAdmissible ∧ 0 < c.eta₁ ∧ c.eta₂ < 0 ∧ c.zkParam < 1 := Iff.rfl

namespace IsNextCollision02

theorem isAdmissible {c : CollisionState d} (h : c.IsNextCollision02) : c.IsAdmissible := h.1
theorem norm_ω₁ {c : CollisionState d} (h : c.IsNextCollision02) : ‖c.ω₁‖ = 1 := h.1.1
theorem norm_ω₂ {c : CollisionState d} (h : c.IsNextCollision02) : ‖c.ω₂‖ = 1 := h.1.2.1
theorem sep_pos {c : CollisionState d} (h : c.IsNextCollision02) : 0 < c.sep := h.1.2.2
theorem eta₁_pos {c : CollisionState d} (h : c.IsNextCollision02) : 0 < c.eta₁ := h.2.1
theorem eta₂_neg {c : CollisionState d} (h : c.IsNextCollision02) : c.eta₂ < 0 := h.2.2.1
theorem zkParam_lt_one {c : CollisionState d} (h : c.IsNextCollision02) : c.zkParam < 1 :=
  h.2.2.2

/-- Under `IsNextCollision02`, the squared relative speed `‖c.vel₂‖ ^ 2` is positive. -/
theorem normSq_vel₂_pos {c : CollisionState d} (h : c.IsNextCollision02) : 0 < ‖c.vel₂‖ ^ 2 := by
  rw [norm_sq_vel₂ h.norm_ω₂]
  have hη : 0 < c.eta₂ ^ 2 := sq_pos_of_neg h.eta₂_neg
  linarith [sq_nonneg ‖c.tang₂‖]

/-- Under `IsNextCollision02`, the relative velocity `c.vel₂` is nonzero. -/
theorem vel₂_ne_zero {c : CollisionState d} (h : c.IsNextCollision02) : c.vel₂ ≠ 0 := by
  intro h0
  have hp := h.normSq_vel₂_pos
  rw [h0, norm_zero, zero_pow two_ne_zero] at hp
  exact lt_irrefl 0 hp

/-- Under `IsNextCollision02`, the Zhou–Kadanoff parameter `c.zkParam` is positive. -/
theorem zkParam_pos {c : CollisionState d} (h : c.IsNextCollision02) : 0 < c.zkParam := by
  rw [zkParam_def]
  have hsep : 0 < c.sep := h.sep_pos
  have htwo : 0 < 2 + c.sep := by linarith
  have hvel : 0 < ‖c.vel₂‖ ^ 2 := h.normSq_vel₂_pos
  have hden : 0 < (1 + c.sep) ^ 2 * c.eta₂ ^ 2 :=
    mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_neg h.eta₂_neg)
  exact div_pos (mul_pos (mul_pos hsep htwo) hvel) hden

/-- Under `IsNextCollision02`, `0 < 1 - c.zkParam`. -/
theorem one_sub_zkParam_pos {c : CollisionState d} (h : c.IsNextCollision02) :
    0 < 1 - c.zkParam :=
  sub_pos.mpr h.zkParam_lt_one

end IsNextCollision02

end CollisionState

/-! ### 2. Collision time and estimates -/

section CollisionTime

variable {d : ℕ}

/-- First positive time `\tau` at which pair `(0, 2)` reaches contact under free flight:
`\tau = ((1 + d)(-\eta_2) / |W_2|^2)(1 - \sqrt{1 - \zeta})`. -/
noncomputable def collisionTime (c : CollisionState d) : ℝ :=
  ((1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * (1 - Real.sqrt (1 - c.zkParam))

theorem collisionTime_def (c : CollisionState d) :
    collisionTime c =
      ((1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * (1 - Real.sqrt (1 - c.zkParam)) := rfl

/-- Positivity of `collisionTime c` under `c.IsNextCollision02`. -/
theorem collisionTime_pos {c : CollisionState d} (hc : c.IsNextCollision02) :
    0 < collisionTime c := by
  rw [collisionTime_def]
  have h1 : 0 < (1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2 :=
    div_pos (mul_pos (by linarith [hc.sep_pos]) (neg_pos.mpr hc.eta₂_neg)) hc.normSq_vel₂_pos
  have h2 : Real.sqrt (1 - c.zkParam) < 1 :=
    Real.sqrt_lt' one_pos |>.mpr (by linarith [hc.zkParam_pos])
  exact mul_pos h1 (sub_pos.mpr h2)

/-- Equivalent discriminant-root expression for `collisionTime c`:
`\tau = ((1 + d)(-\eta_2) - \sqrt{(1 + d)^2 \eta_2^2 - d(2 + d)|W_2|^2}) / |W_2|^2`. -/
theorem collisionTime_eq_sub_sqrt {c : CollisionState d} (hc : c.IsNextCollision02) :
    collisionTime c =
      ((1 + c.sep) * (-c.eta₂) -
        Real.sqrt ((1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2)) /
        ‖c.vel₂‖ ^ 2 := by
  have ha : 0 < (1 + c.sep) * (-c.eta₂) :=
    mul_pos (by linarith [hc.sep_pos]) (neg_pos.mpr hc.eta₂_neg)
  have hmul : (1 + c.sep) * (-c.eta₂) * Real.sqrt (1 - c.zkParam) =
      Real.sqrt ((1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2) := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _), CollisionState.zkParam_def]
    congr 1
    have hden : (1 + c.sep) ^ 2 * c.eta₂ ^ 2 ≠ 0 :=
      (mul_pos (sq_pos_of_pos (by linarith [hc.sep_pos])) (sq_pos_of_neg hc.eta₂_neg)).ne'
    have hsq : ((1 + c.sep) * (-c.eta₂)) ^ 2 = (1 + c.sep) ^ 2 * c.eta₂ ^ 2 := by ring
    rw [hsq, mul_sub, mul_one, mul_div_cancel₀ _ hden]
  rw [collisionTime_def, div_mul_eq_mul_div, mul_sub, mul_one, hmul]

/-- Exact value of the inner product `⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫`
at the next collision time. -/
theorem inner_vel₂_nextDir {c : CollisionState d} (hc : c.IsNextCollision02) :
    ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫ =
      (1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam) := by
  have hvel : ‖c.vel₂‖ ^ 2 ≠ 0 := hc.normSq_vel₂_pos.ne'
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    ← CollisionState.eta₂_def, collisionTime_def, mul_right_comm, div_mul_cancel₀ _ hvel]
  ring

/-- Negativity of `⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫` (pre-collisional
approach of `(0, 2)` at `collisionTime c`). -/
theorem inner_vel₂_nextDir_neg {c : CollisionState d} (hc : c.IsNextCollision02) :
    ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫ < 0 := by
  rw [inner_vel₂_nextDir hc]
  have h1 : 0 < 1 + c.sep := by linarith [hc.sep_pos]
  have h2 : 0 < Real.sqrt (1 - c.zkParam) := Real.sqrt_pos.mpr hc.one_sub_zkParam_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hc.eta₂_neg) h2

/-- Quadratic free-flight separation identity for pair `(0, 2)`. -/
theorem norm_sq_free_sep {c : CollisionState d} (hω₂ : ‖c.ω₂‖ = 1) (t : ℝ) :
    ‖(1 + c.sep) • c.ω₂ + t • c.vel₂‖ ^ 2 - 1 =
      ‖c.vel₂‖ ^ 2 * t ^ 2 + 2 * (1 + c.sep) * c.eta₂ * t + c.sep * (2 + c.sep) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hω₂, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, real_inner_comm c.vel₂ c.ω₂, ← CollisionState.eta₂_def]
  ring

/-- Pair `(0, 2)` reaches unit contact distance at `t = collisionTime c`. -/
theorem norm_free_sep_at_collisionTime {c : CollisionState d} (hc : c.IsNextCollision02) :
    ‖(1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂‖ = 1 := by
  have hvel : ‖c.vel₂‖ ^ 2 ≠ 0 := hc.normSq_vel₂_pos.ne'
  have hlin : (1 + c.sep) * c.eta₂ + collisionTime c * ‖c.vel₂‖ ^ 2 =
      (1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam) := by
    rw [collisionTime_def, mul_right_comm, div_mul_cancel₀ _ hvel]
    ring
  have hsq : ‖(1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂‖ ^ 2 = 1 := by
    have hdiff := norm_sq_free_sep hc.norm_ω₂ (collisionTime c)
    have hquad : ‖c.vel₂‖ ^ 2 *
        (‖c.vel₂‖ ^ 2 * collisionTime c ^ 2 + 2 * (1 + c.sep) * c.eta₂ * collisionTime c +
          c.sep * (2 + c.sep)) =
        (‖c.vel₂‖ ^ 2 * collisionTime c + (1 + c.sep) * c.eta₂) ^ 2 -
          ((1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2) := by
      ring
    have hsum : ‖c.vel₂‖ ^ 2 * collisionTime c + (1 + c.sep) * c.eta₂ =
        (1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam) := by
      linarith
    rw [hsum, mul_pow, Real.sq_sqrt hc.one_sub_zkParam_pos.le, CollisionState.zkParam_def] at hquad
    have hden : (1 + c.sep) ^ 2 * c.eta₂ ^ 2 ≠ 0 :=
      (mul_pos (sq_pos_of_pos (by linarith [hc.sep_pos])) (sq_pos_of_neg hc.eta₂_neg)).ne'
    have hsq_den : ((1 + c.sep) * c.eta₂) ^ 2 = (1 + c.sep) ^ 2 * c.eta₂ ^ 2 := by ring
    have hzero : ‖c.vel₂‖ ^ 2 *
        (‖c.vel₂‖ ^ 2 * collisionTime c ^ 2 + 2 * (1 + c.sep) * c.eta₂ * collisionTime c +
          c.sep * (2 + c.sep)) = 0 := by
      rw [hquad, hsq_den, mul_sub, mul_one, mul_div_cancel₀ _ hden]
      ring
    have hquad0 : ‖c.vel₂‖ ^ 2 * collisionTime c ^ 2 +
        2 * (1 + c.sep) * c.eta₂ * collisionTime c + c.sep * (2 + c.sep) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hvel
    linarith
  exact sq_eq_one_iff.mp hsq |>.resolve_right (by linarith [norm_nonneg ((1 + c.sep) • c.ω₂ +
    collisionTime c • c.vel₂)])

/-- Strictly prior to `collisionTime c`, pair `(0, 2)` remains at distance strictly greater
than `1`. -/
theorem lt_norm_free_sep_of_mem_Ico {c : CollisionState d} (hc : c.IsNextCollision02)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (collisionTime c)) :
    1 < ‖(1 + c.sep) • c.ω₂ + t • c.vel₂‖ := by
  let τ := collisionTime c
  have hτ0 : ‖(1 + c.sep) • c.ω₂ + τ • c.vel₂‖ ^ 2 - 1 = 0 := by
    rw [norm_free_sep_at_collisionTime hc, one_pow, sub_self]
  have hfτ : ‖c.vel₂‖ ^ 2 * τ ^ 2 + 2 * (1 + c.sep) * c.eta₂ * τ + c.sep * (2 + c.sep) = 0 := by
    rw [← norm_sq_free_sep hc.norm_ω₂ τ]; exact hτ0
  have hft : ‖(1 + c.sep) • c.ω₂ + t • c.vel₂‖ ^ 2 - 1 =
      (τ - t) * (-(‖c.vel₂‖ ^ 2 * (t + τ) + 2 * (1 + c.sep) * c.eta₂)) := by
    rw [norm_sq_free_sep hc.norm_ω₂ t]
    linear_combination hfτ
  have hτ_bound : ‖c.vel₂‖ ^ 2 * τ < (1 + c.sep) * (-c.eta₂) := by
    have hvel : ‖c.vel₂‖ ^ 2 ≠ 0 := hc.normSq_vel₂_pos.ne'
    have hmul : ‖c.vel₂‖ ^ 2 * τ =
        (1 + c.sep) * (-c.eta₂) * (1 - Real.sqrt (1 - c.zkParam)) := by
      simp only [τ, collisionTime_def]
      rw [mul_comm (‖c.vel₂‖ ^ 2), mul_right_comm, div_mul_cancel₀ _ hvel]
    rw [hmul]
    have ha : 0 < (1 + c.sep) * (-c.eta₂) :=
      mul_pos (by linarith [hc.sep_pos]) (neg_pos.mpr hc.eta₂_neg)
    have hsqrt : 0 < Real.sqrt (1 - c.zkParam) := Real.sqrt_pos.mpr hc.one_sub_zkParam_pos
    nlinarith
  have ht_bound : ‖c.vel₂‖ ^ 2 * t < (1 + c.sep) * (-c.eta₂) := by
    have ht_lt : ‖c.vel₂‖ ^ 2 * t < ‖c.vel₂‖ ^ 2 * τ :=
      mul_lt_mul_of_pos_left ht.2 hc.normSq_vel₂_pos
    linarith
  have hpos_factor : 0 < -(‖c.vel₂‖ ^ 2 * (t + τ) + 2 * (1 + c.sep) * c.eta₂) := by
    linarith
  have hsq_gt : 1 < ‖(1 + c.sep) • c.ω₂ + t • c.vel₂‖ ^ 2 := by
    have hprod : 0 < (τ - t) * (-(‖c.vel₂‖ ^ 2 * (t + τ) + 2 * (1 + c.sep) * c.eta₂)) :=
      mul_pos (sub_pos.mpr ht.2) hpos_factor
    linarith
  nlinarith [norm_nonneg ((1 + c.sep) • c.ω₂ + t • c.vel₂)]

/-- For every `t > 0`, a post-collisional contact pair `(0, 1)` (`‖c.ω₁‖ = 1`, `0 < c.eta₁`)
strictly separates (`1 < ‖c.ω₁ + t • c.vel₁‖`). -/
theorem lt_norm_free_contact_of_pos {c : CollisionState d} (hω₁ : ‖c.ω₁‖ = 1)
    (hη₁ : 0 < c.eta₁) {t : ℝ} (ht : 0 < t) : 1 < ‖c.ω₁ + t • c.vel₁‖ := by
  have hsq : ‖c.ω₁ + t • c.vel₁‖ ^ 2 = 1 + 2 * c.eta₁ * t + ‖c.vel₁‖ ^ 2 * t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hω₁, one_pow, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm, ← CollisionState.eta₁_def]
    ring
  have hgt : 1 < ‖c.ω₁ + t • c.vel₁‖ ^ 2 := by
    have h1 : 0 < 2 * c.eta₁ * t := mul_pos (mul_pos two_pos hη₁) ht
    have h2 : 0 ≤ ‖c.vel₁‖ ^ 2 * t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg (c.ω₁ + t • c.vel₁)]

/-- Lower linear estimate `ζ / 2 ≤ 1 - √(1 - ζ)` for `ζ ≤ 1`. -/
theorem half_mul_le_one_sub_sqrt {ζ : ℝ} (h1 : ζ ≤ 1) :
    (1 / 2 : ℝ) * ζ ≤ 1 - Real.sqrt (1 - ζ) := by
  have hsq : 1 - ζ ≤ (1 - (1 / 2 : ℝ) * ζ) ^ 2 := by nlinarith [sq_nonneg ζ]
  have hsqrt : Real.sqrt (1 - ζ) ≤ 1 - (1 / 2 : ℝ) * ζ :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  linarith

/-- Upper linear estimate `1 - √(1 - ζ) ≤ ζ` for `ζ ∈ [0, 1]`. -/
theorem one_sub_sqrt_le {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) :
    1 - Real.sqrt (1 - ζ) ≤ ζ := by
  have hsq : (1 - ζ) ^ 2 ≤ 1 - ζ := by nlinarith
  have hsqrt : 1 - ζ ≤ Real.sqrt (1 - ζ) := Real.le_sqrt_of_sq_le hsq
  linarith

/-- Quadratic upper estimate `1 - √(1 - ζ) ≤ ζ / 2 + ζ^2 / 4` on `[0, 2(√2 - 1)]`. -/
theorem one_sub_sqrt_le_quadratic {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 2 * (Real.sqrt 2 - 1)) :
    1 - Real.sqrt (1 - ζ) ≤ (1 / 2 : ℝ) * ζ + (1 / 4 : ℝ) * ζ ^ 2 := by
  have h2 : 0 ≤ ζ + 2 := by linarith
  have hle : ζ + 2 ≤ 2 * Real.sqrt 2 := by linarith
  have hsq8 : (ζ + 2) ^ 2 ≤ 8 := by
    calc (ζ + 2) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by nlinarith
      _ = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpoly : 0 ≤ 4 - 4 * ζ - ζ ^ 2 := by linarith
  have hdiff : (1 - ((1 / 2 : ℝ) * ζ + (1 / 4 : ℝ) * ζ ^ 2)) ^ 2 ≤ 1 - ζ := by
    have hid : (1 - ζ) - (1 - ((1 / 2 : ℝ) * ζ + (1 / 4 : ℝ) * ζ ^ 2)) ^ 2 =
        (1 / 16 : ℝ) * ζ ^ 2 * (4 - 4 * ζ - ζ ^ 2) := by ring
    have hnonneg : 0 ≤ (1 / 16 : ℝ) * ζ ^ 2 * (4 - 4 * ζ - ζ ^ 2) := by positivity
    linarith
  have hsqrt : 1 - ((1 / 2 : ℝ) * ζ + (1 / 4 : ℝ) * ζ ^ 2) ≤ Real.sqrt (1 - ζ) :=
    Real.le_sqrt_of_sq_le hdiff
  linarith

/-- Elementary algebraic bound `x(2 + x) / (1 + x)^2 ≤ 2x` for `0 ≤ x`. -/
theorem mul_two_add_div_sq_le {x : ℝ} (hx : 0 ≤ x) :
    x * (2 + x) / (1 + x) ^ 2 ≤ 2 * x := by
  have hden : 0 < (1 + x) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_iff₀ hden]
  have h1 : 0 ≤ x ^ 2 * (3 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
  linarith

/-- Lower bound `d(2 + d) / (2(1 + d)(-\eta_2)) ≤ \tau` on `collisionTime`. -/
theorem collisionTime_ge {c : CollisionState d} (hc : c.IsNextCollision02) :
    c.sep * (2 + c.sep) / (2 * (1 + c.sep) * (-c.eta₂)) ≤ collisionTime c := by
  have hlin : (1 / 2 : ℝ) * c.zkParam ≤ 1 - Real.sqrt (1 - c.zkParam) :=
    half_mul_le_one_sub_sqrt hc.zkParam_lt_one.le
  have hcoeff : 0 ≤ (1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2 :=
    div_nonneg (mul_nonneg (by linarith [hc.sep_pos]) (neg_nonneg.mpr hc.eta₂_neg.le))
      (sq_nonneg _)
  have hid : (1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2 * ((1 / 2 : ℝ) * c.zkParam) =
      c.sep * (2 + c.sep) / (2 * (1 + c.sep) * (-c.eta₂)) := by
    rw [CollisionState.zkParam_def]
    have h1 : 1 + c.sep ≠ 0 := by linarith [hc.sep_pos]
    have h2 : c.eta₂ ≠ 0 := hc.eta₂_neg.ne
    have h3 : ‖c.vel₂‖ ≠ 0 := norm_ne_zero_iff.mpr hc.vel₂_ne_zero
    field_simp [h1, h2, h3]
  rw [collisionTime_def, ← hid]
  exact mul_le_mul_of_nonneg_left hlin hcoeff

/-- Upper bound `\tau ≤ ((1 + d)(-\eta_2) / |W_2|^2) \zeta` on `collisionTime`. -/
theorem collisionTime_le_mul_zkParam {c : CollisionState d} (hc : c.IsNextCollision02) :
    collisionTime c ≤ ((1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * c.zkParam := by
  have hlin : 1 - Real.sqrt (1 - c.zkParam) ≤ c.zkParam :=
    one_sub_sqrt_le (CollisionState.zkParam_nonneg hc.sep_pos.le) hc.zkParam_lt_one.le
  have hcoeff : 0 ≤ (1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2 :=
    div_nonneg (mul_nonneg (by linarith [hc.sep_pos]) (neg_nonneg.mpr hc.eta₂_neg.le))
      (sq_nonneg _)
  rw [collisionTime_def]
  exact mul_le_mul_of_nonneg_left hlin hcoeff

/-- Upper bound `\tau ≤ d(2 + d) / ((1 + d)(-\eta_2))` on `collisionTime`. -/
theorem collisionTime_le {c : CollisionState d} (hc : c.IsNextCollision02) :
    collisionTime c ≤ c.sep * (2 + c.sep) / ((1 + c.sep) * (-c.eta₂)) := by
  have hid : ((1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * c.zkParam =
      c.sep * (2 + c.sep) / ((1 + c.sep) * (-c.eta₂)) := by
    rw [CollisionState.zkParam_def]
    have h1 : 1 + c.sep ≠ 0 := by linarith [hc.sep_pos]
    have h2 : c.eta₂ ≠ 0 := hc.eta₂_neg.ne
    have h3 : ‖c.vel₂‖ ≠ 0 := norm_ne_zero_iff.mpr hc.vel₂_ne_zero
    field_simp [h1, h2, h3]
  rw [← hid]
  exact collisionTime_le_mul_zkParam hc

/-- Upper bound `\tau ≤ (2 (-\eta_2) / |W_2|^2) \zeta` when `c.sep ≤ 1`. -/
theorem collisionTime_le_two_mul_zkParam {c : CollisionState d} (hc : c.IsNextCollision02)
    (hsep : c.sep ≤ 1) :
    collisionTime c ≤ (2 * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * c.zkParam := by
  have h1 : collisionTime c ≤ ((1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * c.zkParam :=
    collisionTime_le_mul_zkParam hc
  have h2 : (1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2 ≤ 2 * (-c.eta₂) / ‖c.vel₂‖ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hc.eta₂_neg]
  have h3 := mul_le_mul_of_nonneg_right h2 (CollisionState.zkParam_nonneg hc.sep_pos.le)
  exact h1.trans h3

/-- Upper bound `\tau ≤ 2 d / (-\eta_2)` on `collisionTime`. -/
theorem collisionTime_le_two_sep_div {c : CollisionState d} (hc : c.IsNextCollision02) :
    collisionTime c ≤ 2 * c.sep / (-c.eta₂) := by
  have h1 := collisionTime_le hc
  have h2 : c.sep * (2 + c.sep) / ((1 + c.sep) * (-c.eta₂)) ≤ 2 * c.sep / (-c.eta₂) := by
    have hden : 0 < (1 + c.sep) * (-c.eta₂) :=
      mul_pos (by linarith [hc.sep_pos]) (neg_pos.mpr hc.eta₂_neg)
    have hη : 0 < -c.eta₂ := neg_pos.mpr hc.eta₂_neg
    rw [div_le_div_iff₀ hden hη]
    have hdiff : 2 * c.sep * ((1 + c.sep) * (-c.eta₂)) -
        c.sep * (2 + c.sep) * (-c.eta₂) = c.sep ^ 2 * (-c.eta₂) := by ring
    have hnonneg : 0 ≤ c.sep ^ 2 * (-c.eta₂) := mul_nonneg (sq_nonneg _) hη.le
    linarith
  exact h1.trans h2

end CollisionTime

end Papers.arxiv_2402_13803
