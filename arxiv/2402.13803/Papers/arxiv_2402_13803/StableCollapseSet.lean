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

public import Papers.arxiv_2402_13803.ZKOrbit
public import Papers.arxiv_2402_13803.ZhouKadanoffThresholds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Explicit Open Set of Stable Nearly-Linear Collapse Initial Data

Formalization of Theorem 4.1 (`\label{THEORSS4.1ExistenCollapse}`, `main.tex:1175–1192`) of
Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension
$d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean axioms.

## Main declarations

- First-collision functional for pair `(0, 1)`: `firstHitDiscr01`, `firstHitDomain01`,
  `isOpen_firstHitDomain01`, `firstHitTime01`, `firstHitTime01_pos`, `continuousAt_firstHitTime01`,
  `norm_freeFlow_pos01_at_firstHitTime01`, `one_lt_norm_freeFlow_pos01_of_lt`,
  `normalVel_freeFlow_01_at_firstHitTime01_neg`, `postHitState`.
- Explicit open collapsing set: `stableZKCollapseSet`, `stableZKCollapseSet_subset_phaseInterior`,
  `isOpen_stableZKCollapseSet`, `stableZKCollapseSet_nonempty`,
  `exists_collapse_of_mem_stableZKCollapseSet`, `stableZKCollapseSet_volume_pos`.
- Main Theorem 4.1: `stable_nearly_linear_collapse_open_set`.

## Source correspondence

Corresponds to `main.tex`, Section 4.3 (lines 1170–1197):
- Explicit open nonempty set $\mathcal{ZK} \subset \overset{\circ}{\mathcal{D}}_3$ of initial
  configurations leading to nearly-linear collapse with prescribed limiting angle cosine up to
  $\delta_\theta$: `stableZKCollapseSet`, `stable_nearly_linear_collapse_open_set`.

## Formalization Notes

- `main.tex:1185` (`\eqref{EQUATSS4.1ThExiCondiTheta}`) prints the reversed angle inequality
  $0 < -\cos\theta_0 < 2r^{1/3}(1+r^{1/3})/(1+r)$; Theorem `stable_nearly_linear_collapse_open_set`
  uses the sharp stability condition `zkStabilityCurve r < -Real.cos θ₀` (justified in
  `Papers.arxiv_2402_13803.ZKRecurrence` and `Papers.arxiv_2402_13803.Errata` via
  `four_mul_sqrt_div_le_neg_inner_of_alternating_collapse`).
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. First-collision time functional for pair `(0, 1)` -/

section FirstHitTime

variable {d : ℕ}

/-- Discriminant `⟪x, v⟫^2 - ‖v‖^2 * (‖x‖^2 - 1)` governing the first collision of pair `(0, 1)`
under free flight from state `z`, where `x = z.pos 1 - z.pos 0` and `v = z.vel 1 - z.vel 0`. -/
noncomputable def firstHitDiscr01 (z : ThreeBodyState d) : ℝ :=
  ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ ^ 2 -
    ‖z.vel 1 - z.vel 0‖ ^ 2 * (‖z.pos 1 - z.pos 0‖ ^ 2 - 1)

/-- Definitional formula for `firstHitDiscr01`. -/
theorem firstHitDiscr01_def (z : ThreeBodyState d) :
    firstHitDiscr01 z =
      ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ ^ 2 -
        ‖z.vel 1 - z.vel 0‖ ^ 2 * (‖z.pos 1 - z.pos 0‖ ^ 2 - 1) := by rfl

private lemma continuous_relPos (i j : Fin 3) :
    Continuous (fun z : ThreeBodyState d ↦ z.pos j - z.pos i) :=
  ((continuous_apply j).comp ThreeBodyState.continuous_pos).sub
    ((continuous_apply i).comp ThreeBodyState.continuous_pos)

private lemma continuous_relVel (i j : Fin 3) :
    Continuous (fun z : ThreeBodyState d ↦ z.vel j - z.vel i) :=
  ((continuous_apply j).comp ThreeBodyState.continuous_vel).sub
    ((continuous_apply i).comp ThreeBodyState.continuous_vel)

/-- Global continuity of `firstHitDiscr01`. -/
theorem continuous_firstHitDiscr01 :
    Continuous (firstHitDiscr01 : ThreeBodyState d → ℝ) := by
  have heq : (firstHitDiscr01 : ThreeBodyState d → ℝ) = fun z ↦
      ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ ^ 2 -
        ‖z.vel 1 - z.vel 0‖ ^ 2 * (‖z.pos 1 - z.pos 0‖ ^ 2 - 1) :=
    funext fun z ↦ firstHitDiscr01_def z
  rw [heq]
  exact (((continuous_relPos 0 1).inner (continuous_relVel 0 1)).pow 2).sub
    (((continuous_relVel 0 1).norm.pow 2).mul
      (((continuous_relPos 0 1).norm.pow 2).sub continuous_const))

/-- Open domain of states whose pair `(0, 1)` is strictly separated, initially approaching, and
guaranteed to collide under free flight. -/
def firstHitDomain01 (d : ℕ) : Set (ThreeBodyState d) :=
  {z | 1 < ‖z.pos 1 - z.pos 0‖ ∧
    ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 ∧
    0 < firstHitDiscr01 z}

theorem firstHitDomain01_def (d : ℕ) :
    firstHitDomain01 d =
      {z | 1 < ‖z.pos 1 - z.pos 0‖ ∧
        ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 ∧
        0 < firstHitDiscr01 z} := by rfl

theorem mem_firstHitDomain01_iff {z : ThreeBodyState d} :
    z ∈ firstHitDomain01 d ↔
      1 < ‖z.pos 1 - z.pos 0‖ ∧
        ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 ∧
        0 < firstHitDiscr01 z := by rfl

/-- `firstHitDomain01 d` is open in `ThreeBodyState d`. -/
theorem isOpen_firstHitDomain01 : IsOpen (firstHitDomain01 d) := by
  rw [firstHitDomain01_def]
  have h1 : IsOpen {z : ThreeBodyState d | 1 < ‖z.pos 1 - z.pos 0‖} :=
    isOpen_lt continuous_const (continuous_relPos (d := d) 0 1).norm
  have h2 : IsOpen {z : ThreeBodyState d | ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0} :=
    isOpen_lt ((continuous_relPos (d := d) 0 1).inner (continuous_relVel (d := d) 0 1))
      continuous_const
  have h3 : IsOpen {z : ThreeBodyState d | 0 < firstHitDiscr01 z} :=
    isOpen_lt continuous_const continuous_firstHitDiscr01
  exact h1.inter (h2.inter h3)

/-- First positive time at which pair `(0, 1)` reaches contact under free flight from `z`:
`(‖x‖^2 - 1) / (-⟪x, v⟫ + √(firstHitDiscr01 z))`. -/
noncomputable def firstHitTime01 (z : ThreeBodyState d) : ℝ :=
  (‖z.pos 1 - z.pos 0‖ ^ 2 - 1) /
    (-⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ + Real.sqrt (firstHitDiscr01 z))

/-- Definitional formula for `firstHitTime01`. -/
theorem firstHitTime01_def (z : ThreeBodyState d) :
    firstHitTime01 z =
      (‖z.pos 1 - z.pos 0‖ ^ 2 - 1) /
        (-⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ + Real.sqrt (firstHitDiscr01 z)) := by rfl

private lemma firstHitDenom_pos {z : ThreeBodyState d} (hz : z ∈ firstHitDomain01 d) :
    0 < -⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ + Real.sqrt (firstHitDiscr01 z) := by
  have hz' := mem_firstHitDomain01_iff.mp hz
  linarith [neg_pos.mpr hz'.2.1, Real.sqrt_pos.mpr hz'.2.2]

/-- Positivity of `firstHitTime01 z` on `firstHitDomain01 d`. -/
theorem firstHitTime01_pos {z : ThreeBodyState d} (hz : z ∈ firstHitDomain01 d) :
    0 < firstHitTime01 z := by
  rw [firstHitTime01_def]
  have h1 : 1 < ‖z.pos 1 - z.pos 0‖ := (mem_firstHitDomain01_iff.mp hz).1
  have hnum : 0 < ‖z.pos 1 - z.pos 0‖ ^ 2 - 1 := by nlinarith [norm_nonneg (z.pos 1 - z.pos 0)]
  exact div_pos hnum (firstHitDenom_pos hz)

/-- Continuity of `firstHitTime01` at every point of `firstHitDomain01 d`. -/
theorem continuousAt_firstHitTime01 {z : ThreeBodyState d} (hz : z ∈ firstHitDomain01 d) :
    ContinuousAt firstHitTime01 z := by
  have heq : (firstHitTime01 : ThreeBodyState d → ℝ) = fun w ↦
      (‖w.pos 1 - w.pos 0‖ ^ 2 - 1) /
        (-⟪w.pos 1 - w.pos 0, w.vel 1 - w.vel 0⟫ + Real.sqrt (firstHitDiscr01 w)) :=
    funext fun w ↦ firstHitTime01_def w
  rw [heq]
  have hnum : Continuous (fun w : ThreeBodyState d ↦ ‖w.pos 1 - w.pos 0‖ ^ 2 - 1) :=
    ((continuous_relPos 0 1).norm.pow 2).sub continuous_const
  have hden : Continuous (fun w : ThreeBodyState d ↦
      -⟪w.pos 1 - w.pos 0, w.vel 1 - w.vel 0⟫ + Real.sqrt (firstHitDiscr01 w)) :=
    ((continuous_relPos 0 1).inner (continuous_relVel 0 1)).neg.add
      continuous_firstHitDiscr01.sqrt
  exact hnum.continuousAt.div hden.continuousAt (firstHitDenom_pos hz).ne'

private lemma firstHitTime01_lin_eq {z : ThreeBodyState d} (hz : z ∈ firstHitDomain01 d) :
    ‖z.vel 1 - z.vel 0‖ ^ 2 * firstHitTime01 z + ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ =
      -Real.sqrt (firstHitDiscr01 z) := by
  let x := z.pos 1 - z.pos 0; let v := z.vel 1 - z.vel 0
  let D := firstHitDiscr01 z; let den := -⟪x, v⟫ + Real.sqrt D
  have hden : 0 < den := firstHitDenom_pos hz
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (mem_firstHitDomain01_iff.mp hz).2.2.le
  have ht : firstHitTime01 z * den = ‖x‖ ^ 2 - 1 := by
    rw [firstHitTime01_def]; exact div_mul_cancel₀ _ hden.ne'
  refine mul_right_cancel₀ hden.ne' ?_
  calc (‖v‖ ^ 2 * firstHitTime01 z + ⟪x, v⟫) * den
      = ‖v‖ ^ 2 * (firstHitTime01 z * den) + ⟪x, v⟫ * den := by ring
    _ = ‖v‖ ^ 2 * (‖x‖ ^ 2 - 1) + ⟪x, v⟫ * (-⟪x, v⟫ + Real.sqrt D) := by rw [ht]
    _ = (⟪x, v⟫ ^ 2 - Real.sqrt D ^ 2) + ⟪x, v⟫ * (-⟪x, v⟫ + Real.sqrt D) := by
        rw [hsq, show D = firstHitDiscr01 z from rfl, firstHitDiscr01_def]; ring
    _ = (-Real.sqrt D) * den := by dsimp only [den]; ring

private lemma norm_sq_freeFlow_pos01_sub_one (z : ThreeBodyState d) (s : ℝ) :
    ‖(freeFlow s z).pos 1 - (freeFlow s z).pos 0‖ ^ 2 - 1 =
      ‖z.vel 1 - z.vel 0‖ ^ 2 * s ^ 2 +
        2 * ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ * s +
        (‖z.pos 1 - z.pos 0‖ ^ 2 - 1) := by
  have hsub : (freeFlow s z).pos 1 - (freeFlow s z).pos 0 =
      (z.pos 1 - z.pos 0) + s • (z.vel 1 - z.vel 0) := by simp only [freeFlow_pos]; module
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  ring

/-- Pair `(0, 1)` reaches exact unit contact distance at time `firstHitTime01 z`. -/
theorem norm_freeFlow_pos01_at_firstHitTime01 {z : ThreeBodyState d}
    (hz : z ∈ firstHitDomain01 d) :
    ‖(freeFlow (firstHitTime01 z) z).pos 1 - (freeFlow (firstHitTime01 z) z).pos 0‖ = 1 := by
  let x := z.pos 1 - z.pos 0; let v := z.vel 1 - z.vel 0
  let t₀ := firstHitTime01 z; let den := -⟪x, v⟫ + Real.sqrt (firstHitDiscr01 z)
  have hden : 0 < den := firstHitDenom_pos hz
  have ht : t₀ * den = ‖x‖ ^ 2 - 1 := by
    dsimp only [t₀, den, x, v]; rw [firstHitTime01_def]; exact div_mul_cancel₀ _ hden.ne'
  have hlin : ‖v‖ ^ 2 * t₀ + ⟪x, v⟫ = -Real.sqrt (firstHitDiscr01 z) := firstHitTime01_lin_eq hz
  have hsq : ‖(freeFlow t₀ z).pos 1 - (freeFlow t₀ z).pos 0‖ ^ 2 = 1 := by
    have h0 := norm_sq_freeFlow_pos01_sub_one z t₀
    have hmul : ‖v‖ ^ 2 * t₀ ^ 2 + 2 * ⟪x, v⟫ * t₀ + (‖x‖ ^ 2 - 1) =
        t₀ * (‖v‖ ^ 2 * t₀ + ⟪x, v⟫) + ⟪x, v⟫ * t₀ + (‖x‖ ^ 2 - 1) := by ring
    rw [hmul, hlin] at h0
    have hcancel : t₀ * (-Real.sqrt (firstHitDiscr01 z)) + ⟪x, v⟫ * t₀ + (‖x‖ ^ 2 - 1) =
        -t₀ * den + (‖x‖ ^ 2 - 1) := by dsimp only [den]; ring
    rw [hcancel, ← ht] at h0; linarith only [h0]
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith only [norm_nonneg ((freeFlow t₀ z).pos 1 - (freeFlow t₀ z).pos 0)])

/-- Prior to `firstHitTime01 z`, pair `(0, 1)` remains strictly separated under free flight. -/
theorem one_lt_norm_freeFlow_pos01_of_lt {z : ThreeBodyState d}
    (hz : z ∈ firstHitDomain01 d) {s : ℝ} (hs : s < firstHitTime01 z) :
    1 < ‖(freeFlow s z).pos 1 - (freeFlow s z).pos 0‖ := by
  let x := z.pos 1 - z.pos 0; let v := z.vel 1 - z.vel 0; let t₀ := firstHitTime01 z
  have hqt : ‖v‖ ^ 2 * t₀ ^ 2 + 2 * ⟪x, v⟫ * t₀ + (‖x‖ ^ 2 - 1) = 0 := by
    rw [← norm_sq_freeFlow_pos01_sub_one, norm_freeFlow_pos01_at_firstHitTime01 hz, one_pow,
      sub_self]
  have hfac : ‖(freeFlow s z).pos 1 - (freeFlow s z).pos 0‖ ^ 2 - 1 =
      (t₀ - s) * (-(‖v‖ ^ 2 * (s + t₀) + 2 * ⟪x, v⟫)) := by
    rw [norm_sq_freeFlow_pos01_sub_one]; linear_combination hqt
  have hlin := firstHitTime01_lin_eq hz
  have hvs : ‖v‖ ^ 2 * s ≤ ‖v‖ ^ 2 * t₀ := mul_le_mul_of_nonneg_left hs.le (sq_nonneg _)
  have hrt_pos : 0 < Real.sqrt (firstHitDiscr01 z) :=
    Real.sqrt_pos.mpr (mem_firstHitDomain01_iff.mp hz).2.2
  have hsq : 1 < ‖(freeFlow s z).pos 1 - (freeFlow s z).pos 0‖ ^ 2 := by
    have hmul := mul_pos (sub_pos.mpr hs) (by linarith only [hlin, hvs, hrt_pos] :
      0 < -(‖v‖ ^ 2 * (s + t₀) + 2 * ⟪x, v⟫))
    linarith only [hfac, hmul]
  nlinarith only [hsq, norm_nonneg ((freeFlow s z).pos 1 - (freeFlow s z).pos 0)]

/-- Exact pre-collisional normal relative velocity at `firstHitTime01 z`:
`normalVel (freeFlow (firstHitTime01 z) z) 0 1 = -Real.sqrt (firstHitDiscr01 z)`. -/
theorem normalVel_freeFlow_01_at_firstHitTime01_eq {z : ThreeBodyState d}
    (hz : z ∈ firstHitDomain01 d) :
    normalVel (freeFlow (firstHitTime01 z) z) 0 1 = -Real.sqrt (firstHitDiscr01 z) := by
  rw [normalVel_eq_inner_of_norm_eq_one (norm_freeFlow_pos01_at_firstHitTime01 hz), freeFlow_vel]
  have hsub : (freeFlow (firstHitTime01 z) z).pos 1 - (freeFlow (firstHitTime01 z) z).pos 0 =
      (z.pos 1 - z.pos 0) + firstHitTime01 z • (z.vel 1 - z.vel 0) := by
    simp only [freeFlow_pos]; module
  rw [hsub, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (z.pos 1 - z.pos 0) (z.vel 1 - z.vel 0), mul_comm (firstHitTime01 z), add_comm]
  exact firstHitTime01_lin_eq hz

/-- Pair `(0, 1)` is approaching (`normalVel < 0`) at `firstHitTime01 z`. -/
theorem normalVel_freeFlow_01_at_firstHitTime01_neg {z : ThreeBodyState d}
    (hz : z ∈ firstHitDomain01 d) :
    normalVel (freeFlow (firstHitTime01 z) z) 0 1 < 0 := by
  rw [normalVel_freeFlow_01_at_firstHitTime01_eq hz]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (mem_firstHitDomain01_iff.mp hz).2.2)

private lemma firstHitTime01_freeFlow_neg {zPre : ThreeBodyState d} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hcon : inContact zPre .p01) (hη : normalVel zPre 0 1 < 0) :
    freeFlow (-t₀) zPre ∈ firstHitDomain01 d ∧
      firstHitTime01 (freeFlow (-t₀) zPre) = t₀ ∧
      freeFlow (firstHitTime01 (freeFlow (-t₀) zPre)) (freeFlow (-t₀) zPre) = zPre := by
  let xPre := zPre.pos 1 - zPre.pos 0; let v := zPre.vel 1 - zPre.vel 0
  let ηPre := normalVel zPre 0 1; let z := freeFlow (-t₀) zPre
  have hnormPre : ‖xPre‖ = 1 := by simpa [inContact_def] using hcon
  have hinnerPre : ⟪xPre, v⟫ = ηPre := by
    have h := normalVel_eq_inner_of_norm_eq_one hnormPre; rw [real_inner_comm] at h; exact h.symm
  have hz_pos : z.pos 1 - z.pos 0 = xPre - t₀ • v := by simp only [z, freeFlow_pos, xPre, v]; module
  have hz_vel : z.vel 1 - z.vel 0 = v := by simp [z, v]
  have hnorm_sub : ‖z.pos 1 - z.pos 0‖ ^ 2 - 1 = t₀ * (-2 * ηPre + ‖v‖ ^ 2 * t₀) := by
    rw [hz_pos, norm_sub_sq_real, hnormPre, one_pow, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right, hinnerPre]; ring
  have hden_pos : 0 < -2 * ηPre + ‖v‖ ^ 2 * t₀ := by
    nlinarith only [hη, ht₀, sq_nonneg ‖v‖]
  have hnorm_gt : 1 < ‖z.pos 1 - z.pos 0‖ := by
    have hsq : 1 < ‖z.pos 1 - z.pos 0‖ ^ 2 := by
      have := mul_pos ht₀ hden_pos; linarith only [this, hnorm_sub]
    nlinarith only [hsq, norm_nonneg (z.pos 1 - z.pos 0)]
  have hxv : ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ = ηPre - t₀ * ‖v‖ ^ 2 := by
    rw [hz_pos, hz_vel, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hinnerPre]
  have hxv_neg : ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 := by
    nlinarith only [hxv, hη, ht₀, sq_nonneg ‖v‖]
  have hdiscr : firstHitDiscr01 z = ηPre ^ 2 := by
    rw [firstHitDiscr01_def, hxv, hz_vel, hnorm_sub]; ring
  have hsqrt : Real.sqrt (firstHitDiscr01 z) = -ηPre := by
    rw [hdiscr, Real.sqrt_sq_eq_abs, abs_of_neg hη]
  have ht_eq : firstHitTime01 z = t₀ := by
    rw [firstHitTime01_def, hnorm_sub, hxv, hsqrt]
    have hid : -(ηPre - t₀ * ‖v‖ ^ 2) + -ηPre = -2 * ηPre + ‖v‖ ^ 2 * t₀ := by ring
    rw [hid, mul_div_cancel_right₀ _ hden_pos.ne']
  exact ⟨⟨hnorm_gt, hxv_neg, by rw [hdiscr]; exact sq_pos_of_neg hη⟩, ht_eq,
    by rw [ht_eq, ← freeFlow_add, add_neg_cancel, freeFlow_zero]⟩

/-- Post-collisional reduced state `CollisionState.ofState (binaryCollision r 0 1
(freeFlow (firstHitTime01 z) z))` immediately after the first collision of `(0, 1)`. -/
noncomputable def postHitState (r : ℝ) (z : ThreeBodyState d) : CollisionState d :=
  CollisionState.ofState (binaryCollision r 0 1 (freeFlow (firstHitTime01 z) z))

/-- Definitional formula for `postHitState`. -/
theorem postHitState_def (r : ℝ) (z : ThreeBodyState d) :
    postHitState r z =
      CollisionState.ofState (binaryCollision r 0 1 (freeFlow (firstHitTime01 z) z)) := by rfl

private noncomputable def postCollState (r : ℝ) (z : ThreeBodyState d) : ThreeBodyState d :=
  binaryCollision r 0 1 (freeFlow (firstHitTime01 z) z)

private lemma continuousAt_postCollState (r : ℝ) {z : ThreeBodyState d}
    (hz : z ∈ firstHitDomain01 d) : ContinuousAt (postCollState r) z := by
  have hpre : ContinuousAt (fun w : ThreeBodyState d ↦ freeFlow (firstHitTime01 w) w) z :=
    continuous_freeFlow.continuousAt.comp
      ((continuousAt_firstHitTime01 hz).prodMk continuousAt_id)
  have hpos10 :
      (freeFlow (firstHitTime01 z) z).pos 1 ≠ (freeFlow (firstHitTime01 z) z).pos 0 :=
    sub_ne_zero.mp (norm_pos_iff.mp
      (by rw [norm_freeFlow_pos01_at_firstHitTime01 hz]; exact one_pos))
  exact (continuousAt_binaryCollision hpos10).comp (f := fun w ↦ freeFlow (firstHitTime01 w) w) hpre

end FirstHitTime

/-! ### 2. Explicit open collapsing set and Theorem 4.1 -/

section StableCollapseSet

variable {d : ℕ}

/-- Explicit open set `𝒵𝒦` of pre-collisional three-particle initial data leading to nearly-linear
Zhou–Kadanoff collapse with central particle `0` and limiting angle cosine near `-Real.cos θ₀`. -/
def stableZKCollapseSet (d : ℕ) (r θ₀ δθ : ℝ) : Set (ThreeBodyState d) :=
  {z | z ∈ phaseInterior d ∧ ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 ∧
    0 < firstHitDiscr01 z ∧
    1 < ‖z.pos 2 - z.pos 0‖ - firstHitTime01 z * ‖z.vel 2 - z.vel 0‖ ∧
    1 < ‖z.pos 2 - z.pos 1‖ - firstHitTime01 z * ‖z.vel 2 - z.vel 1‖ ∧
    let c := postHitState r z; let cosNeg := -Real.cos θ₀
    c.eta₂ < 0 ∧ -c.eta₂ < zkEtaBar r cosNeg δθ ∧
    |c.eta₁ / (-c.eta₂) - zkPhiMinus r cosNeg| < zkX₀Bound r cosNeg ∧
    c.sep < zkSepBar r cosNeg δθ ∧
    c.sep < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c.eta₂ ^ 2 ∧
    zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₁‖ ^ 2 ∧
    ‖c.vel₁‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
    zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₂‖ ^ 2 ∧
    ‖c.vel₂‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
    |(-⟪c.ω₁, c.ω₂⟫) - cosNeg| < zkDeltaTheta r cosNeg δθ / 4}

/-- Definitional characterization of `stableZKCollapseSet`. -/
theorem stableZKCollapseSet_def (d : ℕ) (r θ₀ δθ : ℝ) :
    stableZKCollapseSet d r θ₀ δθ =
      {z | z ∈ phaseInterior d ∧ ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 ∧
        0 < firstHitDiscr01 z ∧
        1 < ‖z.pos 2 - z.pos 0‖ - firstHitTime01 z * ‖z.vel 2 - z.vel 0‖ ∧
        1 < ‖z.pos 2 - z.pos 1‖ - firstHitTime01 z * ‖z.vel 2 - z.vel 1‖ ∧
        let c := postHitState r z; let cosNeg := -Real.cos θ₀
        c.eta₂ < 0 ∧ -c.eta₂ < zkEtaBar r cosNeg δθ ∧
        |c.eta₁ / (-c.eta₂) - zkPhiMinus r cosNeg| < zkX₀Bound r cosNeg ∧
        c.sep < zkSepBar r cosNeg δθ ∧
        c.sep < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c.eta₂ ^ 2 ∧
        zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₁‖ ^ 2 ∧
        ‖c.vel₁‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
        zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₂‖ ^ 2 ∧
        ‖c.vel₂‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
        |(-⟪c.ω₁, c.ω₂⟫) - cosNeg| < zkDeltaTheta r cosNeg δθ / 4} := by rfl

/-- Membership characterization for `stableZKCollapseSet`. -/
theorem mem_stableZKCollapseSet_iff {r θ₀ δθ : ℝ} {z : ThreeBodyState d} :
    z ∈ stableZKCollapseSet d r θ₀ δθ ↔
      z ∈ phaseInterior d ∧ ⟪z.pos 1 - z.pos 0, z.vel 1 - z.vel 0⟫ < 0 ∧
      0 < firstHitDiscr01 z ∧
      1 < ‖z.pos 2 - z.pos 0‖ - firstHitTime01 z * ‖z.vel 2 - z.vel 0‖ ∧
      1 < ‖z.pos 2 - z.pos 1‖ - firstHitTime01 z * ‖z.vel 2 - z.vel 1‖ ∧
      let c := postHitState r z; let cosNeg := -Real.cos θ₀
      c.eta₂ < 0 ∧ -c.eta₂ < zkEtaBar r cosNeg δθ ∧
      |c.eta₁ / (-c.eta₂) - zkPhiMinus r cosNeg| < zkX₀Bound r cosNeg ∧
      c.sep < zkSepBar r cosNeg δθ ∧
      c.sep < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c.eta₂ ^ 2 ∧
      zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₁‖ ^ 2 ∧
      ‖c.vel₁‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
      zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₂‖ ^ 2 ∧
      ‖c.vel₂‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
      |(-⟪c.ω₁, c.ω₂⟫) - cosNeg| < zkDeltaTheta r cosNeg δθ / 4 := by rfl

/-- Every point of `stableZKCollapseSet d r θ₀ δθ` lies in `phaseInterior d`. -/
theorem stableZKCollapseSet_subset_phaseInterior (d : ℕ) (r θ₀ δθ : ℝ) :
    stableZKCollapseSet d r θ₀ δθ ⊆ phaseInterior d :=
  fun _ hz ↦ (mem_stableZKCollapseSet_iff.mp hz).1

private lemma mem_firstHitDomain01_of_mem_stable {r θ₀ δθ : ℝ} {z : ThreeBodyState d}
    (hz : z ∈ stableZKCollapseSet d r θ₀ δθ) : z ∈ firstHitDomain01 d := by
  have hz' := mem_stableZKCollapseSet_iff.mp hz
  exact ⟨(mem_phaseInterior_iff_pair.mp hz'.1) .p01, hz'.2.1, hz'.2.2.1⟩

private lemma pair_sep_freeFlow_of_sub_gt_one {z : ThreeBodyState d} {i j : Fin 3}
    {t₀ s : ℝ} (hs0 : 0 ≤ s) (hst₀ : s ≤ t₀)
    (hbound : 1 < ‖z.pos j - z.pos i‖ - t₀ * ‖z.vel j - z.vel i‖) :
    1 < ‖(freeFlow s z).pos j - (freeFlow s z).pos i‖ := by
  have heq : z.pos j - z.pos i =
      ((freeFlow s z).pos j - (freeFlow s z).pos i) - s • (z.vel j - z.vel i) := by
    simp only [freeFlow_pos]; module
  have htri : ‖z.pos j - z.pos i‖ ≤
      ‖(freeFlow s z).pos j - (freeFlow s z).pos i‖ + s * ‖z.vel j - z.vel i‖ := by
    calc ‖z.pos j - z.pos i‖
        ≤ ‖(freeFlow s z).pos j - (freeFlow s z).pos i‖ + ‖s • (z.vel j - z.vel i)‖ :=
          heq ▸ norm_sub_le _ _
      _ = ‖(freeFlow s z).pos j - (freeFlow s z).pos i‖ + s * ‖z.vel j - z.vel i‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs0]
  have hmul : s * ‖z.vel j - z.vel i‖ ≤ t₀ * ‖z.vel j - z.vel i‖ :=
    mul_le_mul_of_nonneg_right hst₀ (norm_nonneg _)
  linarith only [htri, hmul, hbound]

/-- `stableZKCollapseSet d r θ₀ δθ` is an open subset of `ThreeBodyState d`. -/
theorem isOpen_stableZKCollapseSet (d : ℕ) (r θ₀ δθ : ℝ) :
    IsOpen (stableZKCollapseSet d r θ₀ δθ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hzDom : z ∈ firstHitDomain01 d := mem_firstHitDomain01_of_mem_stable hz
  rcases mem_stableZKCollapseSet_iff.mp hz with
    ⟨hzInt, hxv, hdisc, hsep02, hsep12, hη₂, hηBar, hx₀, hdBar, hdZeta,
      hv1Lo, hv1Hi, hv2Lo, hv2Hi, hcos⟩
  have htCont : ContinuousAt firstHitTime01 z := continuousAt_firstHitTime01 hzDom
  have hpCont : ContinuousAt (postCollState r) z := continuousAt_postCollState r hzDom
  have htPos : 0 < firstHitTime01 z := firstHitTime01_pos hzDom
  have hpos10 : (postCollState r z).pos 1 ≠ (postCollState r z).pos 0 := by
    have hn : ‖(postCollState r z).pos 1 - (postCollState r z).pos 0‖ = 1 := by
      dsimp only [postCollState]; rw [binaryCollision_pos]
      exact norm_freeFlow_pos01_at_firstHitTime01 hzDom
    exact sub_ne_zero.mp (norm_pos_iff.mp (by rw [hn]; exact one_pos))
  have hpos20 : (postCollState r z).pos 2 ≠ (postCollState r z).pos 0 := by
    have hgt : 1 < ‖(postCollState r z).pos 2 - (postCollState r z).pos 0‖ := by
      dsimp only [postCollState]; rw [binaryCollision_pos]
      exact pair_sep_freeFlow_of_sub_gt_one htPos.le le_rfl hsep02
    exact sub_ne_zero.mp (norm_pos_iff.mp (by linarith only [hgt]))
  have hω₁Cont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).ω₁) z :=
    ((continuousAt_contactDir hpos10).comp
      (ThreeBodyState.continuous_pos.continuousAt (x := postCollState r z))).comp hpCont
  have hω₂Cont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).ω₂) z :=
    ((continuousAt_contactDir hpos20).comp
      (ThreeBodyState.continuous_pos.continuousAt (x := postCollState r z))).comp hpCont
  have hv₁Cont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).vel₁) z :=
    (continuous_relVel 0 1).continuousAt.comp hpCont
  have hv₂Cont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).vel₂) z :=
    (continuous_relVel 0 2).continuousAt.comp hpCont
  have hsepCont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).sep) z :=
    ((continuous_relPos 0 2).norm.sub continuous_const).continuousAt.comp hpCont
  have hη₁Cont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).eta₁) z :=
    (continuousAt_normalVel hpos10).comp hpCont
  have hη₂Cont : ContinuousAt (fun w : ThreeBodyState d ↦ (postHitState r w).eta₂) z :=
    (continuousAt_normalVel hpos20).comp hpCont
  filter_upwards [isOpen_phaseInterior.mem_nhds hzInt,
    ((continuous_relPos 0 1).inner (continuous_relVel 0 1)).continuousAt.eventually_lt
      continuousAt_const hxv,
    continuousAt_const.eventually_lt continuous_firstHitDiscr01.continuousAt hdisc,
    continuousAt_const.eventually_lt ((continuous_relPos 0 2).norm.continuousAt.sub
      (htCont.mul (continuous_relVel 0 2).norm.continuousAt)) hsep02,
    continuousAt_const.eventually_lt ((continuous_relPos 1 2).norm.continuousAt.sub
      (htCont.mul (continuous_relVel 1 2).norm.continuousAt)) hsep12,
    hη₂Cont.eventually_lt continuousAt_const hη₂,
    hη₂Cont.neg.eventually_lt continuousAt_const hηBar,
    (((hη₁Cont.div hη₂Cont.neg (neg_pos.mpr hη₂).ne').sub continuousAt_const).abs).eventually_lt
      continuousAt_const hx₀,
    hsepCont.eventually_lt continuousAt_const hdBar,
    hsepCont.eventually_lt (continuousAt_const.mul (hη₂Cont.pow 2)) hdZeta,
    continuousAt_const.eventually_lt (hv₁Cont.norm.pow 2) hv1Lo,
    (hv₁Cont.norm.pow 2).eventually_lt continuousAt_const hv1Hi,
    continuousAt_const.eventually_lt (hv₂Cont.norm.pow 2) hv2Lo,
    (hv₂Cont.norm.pow 2).eventually_lt continuousAt_const hv2Hi,
    (((hω₁Cont.inner hω₂Cont).neg.sub continuousAt_const).abs).eventually_lt
      continuousAt_const hcos]
    with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact mem_stableZKCollapseSet_iff.mpr
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private lemma norm_sq_orthonormal_comb {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, huv]
  ring

private lemma inner_orthonormal_comb {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • u + b₁ • v, a₂ • u + b₂ • v⟫ = a₁ * a₂ + b₁ * b₂ := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hu, hv, huv, hvu]
  ring

private lemma freeFlow_neg_pair_sep_ge {zPre : ThreeBodyState d} {i j : Fin 3}
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ‖zPre.pos j - zPre.pos i‖ - t₀ * ‖zPre.vel j - zPre.vel i‖ ≤
      ‖(freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i‖ := by
  have heq : zPre.pos j - zPre.pos i =
      ((freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i) +
        t₀ • (zPre.vel j - zPre.vel i) := by
    simp only [freeFlow_pos]; module
  have htri : ‖zPre.pos j - zPre.pos i‖ ≤
      ‖(freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i‖ +
        t₀ * ‖zPre.vel j - zPre.vel i‖ := by
    calc ‖zPre.pos j - zPre.pos i‖
        = ‖((freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i) +
            t₀ • (zPre.vel j - zPre.vel i)‖ := congrArg norm heq
      _ ≤ ‖(freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i‖ +
            ‖t₀ • (zPre.vel j - zPre.vel i)‖ := norm_add_le _ _
      _ = ‖(freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i‖ +
            t₀ * ‖zPre.vel j - zPre.vel i‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht₀]
  linarith only [htri]

private lemma cos_neg_of_mem_Ioc {θ₀ : ℝ} (hθ0 : θ₀ ∈ Set.Ioc (Real.pi / 2) Real.pi) :
    Real.cos θ₀ < 0 := by
  have hpi_mem : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith only [Real.pi_pos]⟩
  have hθ_mem : θ₀ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith only [Real.pi_pos, hθ0.1], hθ0.2⟩
  simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos hpi_mem hθ_mem hθ0.1

private lemma exists_orthonormal_pair {d : ℕ} (hd : 2 ≤ d) :
    ∃ e₀ e₁ : EuclideanSpace ℝ (Fin d), ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫ = 0 := by
  have hi : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, EuclideanSpace.single ⟨1, by omega⟩ 1,
    ?_, ?_, ?_⟩
  · simp [PiLp.norm_single]
  · simp [PiLp.norm_single]
  · simp [PiLp.inner_apply, hi]

private lemma freeFlow_neg_sep_sub_gt_one {zPre : ThreeBodyState d} {i j : Fin 3}
    {t₀ vBound B : ℝ} (ht₀ : 0 ≤ t₀) (hvB : 0 < vBound) (hB : 0 < B)
    (hsep : 1 + B ≤ ‖zPre.pos j - zPre.pos i‖)
    (ht_le : t₀ ≤ B / (4 * vBound)) (hv_le : ‖zPre.vel j - zPre.vel i‖ ≤ vBound) :
    1 < ‖(freeFlow (-t₀) zPre).pos j - (freeFlow (-t₀) zPre).pos i‖ -
      t₀ * ‖(freeFlow (-t₀) zPre).vel j - (freeFlow (-t₀) zPre).vel i‖ := by
  have htri := freeFlow_neg_pair_sep_ge (zPre := zPre) (i := i) (j := j) ht₀
  have h2t : 2 * t₀ * ‖zPre.vel j - zPre.vel i‖ ≤ B / 2 := by
    calc 2 * t₀ * ‖zPre.vel j - zPre.vel i‖
        ≤ 2 * (B / (4 * vBound)) * vBound := by gcongr
      _ = B / 2 := by field_simp [hvB.ne']; ring
  have hvel : (freeFlow (-t₀) zPre).vel j - (freeFlow (-t₀) zPre).vel i =
      zPre.vel j - zPre.vel i := by simp
  rw [hvel]; linarith only [htri, h2t, hsep, hB]

private lemma exists_zkWitnessCollisionState {d : ℕ} (hd : 2 ≤ d)
    {r θ₀ δθ : ℝ} (hr0 : 0 < r) (hr1 : r < rStabi)
    (hθ : zkStabilityCurve r < -Real.cos θ₀) (hδθ : 0 < δθ) :
    ∃ c : CollisionState d, c.IsAdmissible ∧ 0 < c.eta₁ ∧ ⟪c.ω₁, c.ω₂⟫ = Real.cos θ₀ ∧
      let cosNeg := -Real.cos θ₀
      c.eta₂ < 0 ∧ -c.eta₂ < zkEtaBar r cosNeg δθ ∧
      |c.eta₁ / (-c.eta₂) - zkPhiMinus r cosNeg| < zkX₀Bound r cosNeg ∧
      c.sep < zkSepBar r cosNeg δθ ∧
      c.sep < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c.eta₂ ^ 2 ∧
      zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₁‖ ^ 2 ∧
      ‖c.vel₁‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
      zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < ‖c.vel₂‖ ^ 2 ∧
      ‖c.vel₂‖ ^ 2 < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
      |(-⟪c.ω₁, c.ω₂⟫) - cosNeg| < zkDeltaTheta r cosNeg δθ / 4 := by
  let cosNeg : ℝ := -Real.cos θ₀
  have hr1' : r < 9 - 4 * Real.sqrt 5 := rStabi_def ▸ hr1
  have hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg :=
    zkStabilityCurve_def r ▸ hθ
  have hcos1 : cosNeg ≤ 1 := by dsimp only [cosNeg]; linarith only [Real.neg_one_le_cos θ₀]
  rcases exists_orthonormal_pair hd with ⟨e₀, e₁, he₀, he₁, h01⟩
  let ω₂Star := (Real.cos θ₀) • e₀ + (Real.sin θ₀) • e₁
  let ω₂Perp := (-Real.sin θ₀) • e₀ + (Real.cos θ₀) • e₁
  have hω₂_norm : ‖ω₂Star‖ = 1 := by
    have hsq : ‖ω₂Star‖ ^ 2 = 1 := by
      dsimp only [ω₂Star]; rw [norm_sq_orthonormal_comb he₀ he₁ h01, Real.cos_sq_add_sin_sq]
    nlinarith only [hsq, norm_nonneg ω₂Star]
  have hω₂p_norm : ‖ω₂Perp‖ = 1 := by
    have hsq : ‖ω₂Perp‖ ^ 2 = 1 := by
      dsimp only [ω₂Perp]; rw [norm_sq_orthonormal_comb he₀ he₁ h01]
      linarith only [Real.cos_sq_add_sin_sq θ₀]
    nlinarith only [hsq, norm_nonneg ω₂Perp]
  have hω₂_orth : ⟪ω₂Star, ω₂Perp⟫ = 0 := by
    dsimp only [ω₂Star, ω₂Perp]; rw [inner_orthonormal_comb he₀ he₁ h01]; ring
  have hω₁₂_inner : ⟪e₀, ω₂Star⟫ = Real.cos θ₀ := by
    dsimp only [ω₂Star]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, h01]
    ring
  let Vmid : ℝ := (zkV₀ r cosNeg + zkV₁ r cosNeg) / 2
  have hv0 := zkV₀_pos hr0 hr1' hcos0
  have hv01 := zkV₀_lt_zkV₁ hr0 hr1' hcos0
  have hv1 := zkV₁_pos hr0 hr1' hcos0
  have hVmid_pos : 0 < Vmid := by dsimp only [Vmid]; linarith only [hv0, hv01]
  have hVmid_lo : zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 < Vmid := by
    dsimp only [Vmid]; linarith only [hv01]
  have hVmid_hi : Vmid < zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 := by
    dsimp only [Vmid]; linarith only [hv01]
  let s₂ : ℝ := Real.sqrt Vmid
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hVmid_pos
  have hs₂_sq : s₂ ^ 2 = Vmid := Real.sq_sqrt hVmid_pos.le
  let η₀ : ℝ := min (zkEtaBar r cosNeg δθ / 2) (s₂ / 2)
  have hηBar_pos := zkEtaBar_pos hr0 hr1' hcos0 hcos1 hδθ
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hηBar_pos) (half_pos hs₂_pos)
  have hη₀_bar : η₀ < zkEtaBar r cosNeg δθ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hηBar_pos)
  have hη₀_s₂ : η₀ < s₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs₂_pos)
  have hφ_lt1 : zkPhiMinus r cosNeg < 1 := by
    linarith only [zkPhiMinus_lt_half_zkAlpha hr0 hr1' hcos0, zkAlpha_lt_one hr0 hr1' hcos0 hcos1]
  let η₁Star : ℝ := zkPhiMinus r cosNeg * η₀
  have hη₁_pos : 0 < η₁Star := mul_pos (zkPhiMinus_pos hr0 hr1' hcos0) hη₀_pos
  have hη₁_lt_s₂ : η₁Star < s₂ :=
    (mul_lt_mul_of_pos_right hφ_lt1 hη₀_pos).trans (by linarith only [hη₀_s₂])
  have hV1_pos : 0 < Vmid - η₁Star ^ 2 := by nlinarith only [hs₂_sq, hη₁_pos, hη₁_lt_s₂]
  have hV2_pos : 0 < Vmid - η₀ ^ 2 := by nlinarith only [hs₂_sq, hη₀_pos, hη₀_s₂]
  have hsepBar_pos := zkSepBar_pos hr0 hr1' hcos0 hcos1 hδθ
  have hzetaCoeff_pos : 0 < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * η₀ ^ 2 :=
    mul_pos (div_pos (zkZetaBar_pos hr0 hr1' hcos0 hcos1) (mul_pos two_pos hv1))
      (sq_pos_of_pos hη₀_pos)
  let sepStar : ℝ :=
    min (zkSepBar r cosNeg δθ) (zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * η₀ ^ 2) / 2
  have hsepStar_pos : 0 < sepStar := half_pos (lt_min hsepBar_pos hzetaCoeff_pos)
  have hsepStar_bar : sepStar < zkSepBar r cosNeg δθ :=
    (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le).trans_lt (half_lt_self hsepBar_pos)
  have hsepStar_zeta : sepStar < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * η₀ ^ 2 :=
    (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le).trans_lt
      (half_lt_self hzetaCoeff_pos)
  let cStar : CollisionState d :=
    { ω₁ := e₀, vel₁ := η₁Star • e₀ + Real.sqrt (Vmid - η₁Star ^ 2) • e₁, sep := sepStar,
      ω₂ := ω₂Star, vel₂ := (-η₀) • ω₂Star + Real.sqrt (Vmid - η₀ ^ 2) • ω₂Perp }
  have hcStar_eta₁ : cStar.eta₁ = η₁Star := by
    rw [CollisionState.eta₁_def]; change ⟪η₁Star • e₀ + _ • e₁, e₀⟫ = η₁Star
    rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, he₀, real_inner_comm e₀ e₁, h01]; ring
  have hcStar_eta₂ : cStar.eta₂ = -η₀ := by
    rw [CollisionState.eta₂_def]; change ⟪(-η₀) • ω₂Star + _ • ω₂Perp, ω₂Star⟫ = -η₀
    rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hω₂_norm, real_inner_comm ω₂Star ω₂Perp, hω₂_orth]; ring
  have hcStar_v1_sq : ‖cStar.vel₁‖ ^ 2 = Vmid := by
    change ‖η₁Star • e₀ + Real.sqrt (Vmid - η₁Star ^ 2) • e₁‖ ^ 2 = Vmid
    rw [norm_sq_orthonormal_comb he₀ he₁ h01, Real.sq_sqrt hV1_pos.le]; ring
  have hcStar_v2_sq : ‖cStar.vel₂‖ ^ 2 = Vmid := by
    change ‖(-η₀) • ω₂Star + Real.sqrt (Vmid - η₀ ^ 2) • ω₂Perp‖ ^ 2 = Vmid
    rw [norm_sq_orthonormal_comb hω₂_norm hω₂p_norm hω₂_orth, Real.sq_sqrt hV2_pos.le]; ring
  refine ⟨cStar, ⟨he₀, hω₂_norm, hsepStar_pos⟩, hcStar_eta₁ ▸ hη₁_pos, hω₁₂_inner,
    hcStar_eta₂ ▸ neg_lt_zero.mpr hη₀_pos, ?_, ?_, hsepStar_bar, ?_,
    hcStar_v1_sq ▸ hVmid_lo, hcStar_v1_sq ▸ hVmid_hi,
    hcStar_v2_sq ▸ hVmid_lo, hcStar_v2_sq ▸ hVmid_hi, ?_⟩
  · rw [hcStar_eta₂, neg_neg]; exact hη₀_bar
  · rw [hcStar_eta₁, hcStar_eta₂, neg_neg, mul_div_cancel_right₀ _ hη₀_pos.ne', sub_self,
      abs_zero]
    exact zkX₀Bound_pos hr0 hr1' hcos0 hcos1
  · change sepStar < zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * cStar.eta₂ ^ 2
    rw [hcStar_eta₂, neg_sq]; exact hsepStar_zeta
  · change |(-⟪e₀, ω₂Star⟫) - cosNeg| < zkDeltaTheta r cosNeg δθ / 4
    rw [hω₁₂_inner]; change |cosNeg - cosNeg| < _
    rw [sub_self, abs_zero]; exact div_pos (zkDeltaTheta_pos hr0 hr1' hcos0 hcos1 hδθ) (by norm_num)

/-- Nonemptiness of `stableZKCollapseSet d r θ₀ δθ` for all `2 ≤ d` and admissible `(r, θ₀, δθ)`.
-/
theorem stableZKCollapseSet_nonempty (hd : 2 ≤ d) {r θ₀ δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < rStabi) (hθ0 : θ₀ ∈ Set.Ioc (Real.pi / 2) Real.pi)
    (hθ : zkStabilityCurve r < -Real.cos θ₀) (hδθ : 0 < δθ) :
    (stableZKCollapseSet d r θ₀ δθ).Nonempty := by
  have hcos_neg : Real.cos θ₀ < 0 := cos_neg_of_mem_Ioc hθ0
  rcases exists_zkWitnessCollisionState hd hr0 hr1 hθ hδθ with
    ⟨cStar, hcStar_adm, hcStar_η₁, hcStar_inner, hcStar_post⟩
  let zPreStar : ThreeBodyState d := binaryCollision r⁻¹ 0 1 cStar.toState
  have hof_to : CollisionState.ofState cStar.toState = cStar :=
    CollisionState.ofState_toState hcStar_adm
  have hzPre_con : inContact zPreStar .p01 := by
    rw [inContact_def, Pair.snd_p01, Pair.fst_p01]; dsimp only [zPreStar]
    rw [binaryCollision_pos, CollisionState.toState_pos_one, CollisionState.toState_pos_zero,
      sub_zero]
    exact hcStar_adm.1
  have hzPre_η : normalVel zPreStar 0 1 < 0 := by
    dsimp only [zPreStar]; rw [binaryCollision_normalVel, ← CollisionState.ofState_eta₁, hof_to]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hr0)) hcStar_η₁
  have hzPre_sep02 : ‖zPreStar.pos 2 - zPreStar.pos 0‖ = 1 + cStar.sep := by
    dsimp only [zPreStar]
    rw [binaryCollision_pos, CollisionState.toState_pos_two, CollisionState.toState_pos_zero,
      sub_zero, norm_smul, Real.norm_of_nonneg (by linarith only [hcStar_adm.2.2]),
      hcStar_adm.2.1, mul_one]
  have hzPre_sep12 : 1 < ‖zPreStar.pos 2 - zPreStar.pos 1‖ := by
    have hsq : 2 < ‖cStar.ω₂ - cStar.ω₁‖ ^ 2 := by
      rw [norm_sub_sq_real, hcStar_adm.2.1, hcStar_adm.1, real_inner_comm, hcStar_inner]
      linarith only [hcos_neg]
    have hpos : 0 < ‖cStar.ω₂ - cStar.ω₁‖ := by
      nlinarith only [hsq, norm_nonneg (cStar.ω₂ - cStar.ω₁)]
    have hdiff_norm : Real.sqrt 2 < ‖cStar.ω₂ - cStar.ω₁‖ := Real.sqrt_lt' hpos |>.mpr hsq
    have hsep_small : cStar.sep < (Real.sqrt 2 - 1) / 4 :=
      hcStar_post.2.2.2.1.trans_le zkSepBar_le_1
    have hpos_eq : zPreStar.pos 2 - zPreStar.pos 1 =
        (cStar.ω₂ - cStar.ω₁) + cStar.sep • cStar.ω₂ := by
      dsimp only [zPreStar]; rw [binaryCollision_pos, CollisionState.toState_pos_two,
        CollisionState.toState_pos_one]; module
    have htri : ‖cStar.ω₂ - cStar.ω₁‖ ≤ ‖zPreStar.pos 2 - zPreStar.pos 1‖ + cStar.sep := by
      have heq : cStar.ω₂ - cStar.ω₁ =
          (zPreStar.pos 2 - zPreStar.pos 1) - cStar.sep • cStar.ω₂ := by
        rw [hpos_eq]; abel
      calc ‖cStar.ω₂ - cStar.ω₁‖
          ≤ ‖zPreStar.pos 2 - zPreStar.pos 1‖ + ‖cStar.sep • cStar.ω₂‖ := heq ▸ norm_sub_le _ _
        _ = ‖zPreStar.pos 2 - zPreStar.pos 1‖ + cStar.sep := by
            rw [norm_smul, Real.norm_of_nonneg hcStar_adm.2.2.le, hcStar_adm.2.1, mul_one]
    have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith only [htri, hdiff_norm, hsep_small, hs2]
  let vBound : ℝ := ‖zPreStar.vel 2 - zPreStar.vel 0‖ + ‖zPreStar.vel 2 - zPreStar.vel 1‖ + 1
  have hvBound_pos : 0 < vBound := by
    dsimp only [vBound]
    linarith only [norm_nonneg (zPreStar.vel 2 - zPreStar.vel 0),
      norm_nonneg (zPreStar.vel 2 - zPreStar.vel 1)]
  let t₀Star : ℝ := min cStar.sep (‖zPreStar.pos 2 - zPreStar.pos 1‖ - 1) / (4 * vBound)
  have ht₀_pos : 0 < t₀Star :=
    div_pos (lt_min hcStar_adm.2.2 (sub_pos.mpr hzPre_sep12)) (mul_pos (by norm_num) hvBound_pos)
  let z₀Star : ThreeBodyState d := freeFlow (-t₀Star) zPreStar
  rcases firstHitTime01_freeFlow_neg ht₀_pos hzPre_con hzPre_η with ⟨hzDom, ht₀_eq, hflow_eq⟩
  have hpost_eq : postHitState r z₀Star = cStar := by
    rw [postHitState_def, hflow_eq]; dsimp only [zPreStar]
    have hinv := binaryCollision_inv (inv_ne_zero hr0.ne') 0 1 cStar.toState
    rw [inv_inv] at hinv; rw [hinv, hof_to]
  have hsep02_bound : 1 < ‖z₀Star.pos 2 - z₀Star.pos 0‖ -
      firstHitTime01 z₀Star * ‖z₀Star.vel 2 - z₀Star.vel 0‖ := by
    rw [ht₀_eq]
    exact freeFlow_neg_sep_sub_gt_one ht₀_pos.le hvBound_pos hcStar_adm.2.2 hzPre_sep02.ge
      (div_le_div_of_nonneg_right (min_le_left _ _) (mul_pos (by norm_num) hvBound_pos).le)
      (by dsimp only [vBound]; linarith only [norm_nonneg (zPreStar.vel 2 - zPreStar.vel 1)])
  have hsep12_bound : 1 < ‖z₀Star.pos 2 - z₀Star.pos 1‖ -
      firstHitTime01 z₀Star * ‖z₀Star.vel 2 - z₀Star.vel 1‖ := by
    rw [ht₀_eq]
    exact freeFlow_neg_sep_sub_gt_one ht₀_pos.le hvBound_pos (sub_pos.mpr hzPre_sep12)
      (by linarith only)
      (div_le_div_of_nonneg_right (min_le_right _ _) (mul_pos (by norm_num) hvBound_pos).le)
      (by dsimp only [vBound]; linarith only [norm_nonneg (zPreStar.vel 2 - zPreStar.vel 0)])
  have hz₀_int : z₀Star ∈ phaseInterior d := by
    rw [mem_phaseInterior_iff_pair]
    intro q; cases q with
    | p01 => exact hzDom.1
    | p02 =>
      have hnn := mul_nonneg (ht₀_eq ▸ ht₀_pos.le) (norm_nonneg (z₀Star.vel 2 - z₀Star.vel 0))
      rw [Pair.snd_p02, Pair.fst_p02]; linarith only [hsep02_bound, hnn]
    | p12 =>
      have hnn := mul_nonneg (ht₀_eq ▸ ht₀_pos.le) (norm_nonneg (z₀Star.vel 2 - z₀Star.vel 1))
      rw [Pair.snd_p12, Pair.fst_p12]; linarith only [hsep12_bound, hnn]
  refine ⟨z₀Star, mem_stableZKCollapseSet_iff.mpr
    ⟨hz₀_int, hzDom.2.1, hzDom.2.2, hsep02_bound, hsep12_bound, ?_⟩⟩
  rw [hpost_eq]; exact hcStar_post

/-- Every initial state `z₀ ∈ stableZKCollapseSet d r θ₀ δθ` launches a genuine `r`-inelastic
hard-sphere flow undergoing nearly-linear collapse with central particle `0` and limiting angle
cosine within `δθ` of `-Real.cos θ₀`. -/
theorem exists_collapse_of_mem_stableZKCollapseSet {r θ₀ δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < rStabi) (hθ : zkStabilityCurve r < -Real.cos θ₀)
    {z₀ : ThreeBodyState d} (hz₀ : z₀ ∈ stableZKCollapseSet d r θ₀ δθ) :
    ∃ (z : ℝ → ThreeBodyState d) (τStar : ℝ) (t : ℕ → ℝ) (p : ℕ → Pair),
      IsHardSphereFlowFrom r z₀ z τStar t p ∧
      p 0 = .p01 ∧
      (∀ n, p n = .p01 ∨ p n = .p02) ∧
      IsNearlyLinearCollapse r (fun s ↦ z (s + t 0)) (τStar - t 0)
        (fun n ↦ t n - t 0) p ∧
      ∃ ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d),
        ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧
        Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) ∧
        Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) ∧
        |(-⟪ω₁Bar, ω₂Bar⟫) - (-Real.cos θ₀)| ≤ δθ := by
  have hr1' : r < 9 - 4 * Real.sqrt 5 := rStabi_def ▸ hr1
  have hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < -Real.cos θ₀ :=
    zkStabilityCurve_def r ▸ hθ
  have hcos1 : -Real.cos θ₀ ≤ 1 := by linarith [Real.neg_one_le_cos θ₀]
  have hzDom : z₀ ∈ firstHitDomain01 d := mem_firstHitDomain01_of_mem_stable hz₀
  rcases mem_stableZKCollapseSet_iff.mp hz₀ with
    ⟨hzInt, _, _, hsep02, hsep12, hη₂, hηBar, hx₀, hdBar, hdZeta,
      hv1Lo, hv1Hi, hv2Lo, hv2Hi, hcos⟩
  let t₀ := firstHitTime01 z₀
  have ht₀_pos : 0 < t₀ := firstHitTime01_pos hzDom
  have hflow₀ : ∀ s ∈ Set.Ico 0 t₀, freeFlow s z₀ ∈ phaseInterior d := by
    intro s hs
    rw [mem_phaseInterior_iff_pair]
    intro q; cases q with
    | p01 => exact one_lt_norm_freeFlow_pos01_of_lt hzDom hs.2
    | p02 => exact pair_sep_freeFlow_of_sub_gt_one hs.1 hs.2.le hsep02
    | p12 => exact pair_sep_freeFlow_of_sub_gt_one hs.1 hs.2.le hsep12
  have hc₀_con : inContact (freeFlow t₀ z₀) .p01 := by
    rw [inContact_def, Pair.snd_p01, Pair.fst_p01]
    exact norm_freeFlow_pos01_at_firstHitTime01 hzDom
  have ho₀ : otherPairsInterior (freeFlow t₀ z₀) .p01 := by
    rw [otherPairsInterior_def]
    intro q hqp; cases q with
    | p01 => exact absurd rfl hqp
    | p02 => exact pair_sep_freeFlow_of_sub_gt_one ht₀_pos.le le_rfl hsep02
    | p12 => exact pair_sep_freeFlow_of_sub_gt_one ht₀_pos.le le_rfl hsep12
  have hη₀ : normalVel (freeFlow t₀ z₀) 0 1 < 0 :=
    normalVel_freeFlow_01_at_firstHitTime01_neg hzDom
  let zBase := binaryCollision r 0 1 (freeFlow t₀ z₀)
  let c₀ := CollisionState.ofState zBase
  have hc₀_adm : c₀.IsAdmissible :=
    CollisionState.isAdmissible_ofState_of_otherPairsInterior
      ((inContact_binaryCollision r 0 1 _ .p01).mpr hc₀_con)
      ((otherPairsInterior_binaryCollision r 0 1 _ .p01).mpr ho₀)
  have hc₀_η₁ : 0 < c₀.eta₁ := by
    rw [show c₀ = CollisionState.ofState zBase from rfl, CollisionState.ofState_eta₁]
    dsimp only [zBase]
    rw [binaryCollision_normalVel]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr0) hη₀
  have hinit : ZKInitCond r (-Real.cos θ₀) δθ c₀ :=
    (zkInitCond_def _ _ _ _).mpr ⟨hc₀_adm, hc₀_η₁, hη₂, hηBar.le, hx₀.le, hdBar.le, hdZeta.le,
      hv1Lo.le, hv1Hi.le, hv2Lo.le, hv2Hi.le, hcos.le⟩
  rcases exists_isHardSphereFlowFrom_of_preCollision_zkInitCond hr0 hr1' hcos0 hcos1 hzInt
      ht₀_pos hflow₀ hc₀_con ho₀ hη₀ hinit with
    ⟨z, τStar, t, p, hfrom, hp0, hnl, ω₁Bar, ω₂Bar, hω₁_norm, hω₂_norm, hω₁, hω₂, hcosLim⟩
  have ht0_eq : t 0 = t₀ := by
    rcases lt_trichotomy (t 0) t₀ with hlt | heq | hgt
    · exact False.elim (not_mem_phaseInterior_of_inContact hfrom.2.2.2.1.1
        (hflow₀ (t 0) ⟨hfrom.2.1.le, hlt⟩))
    · exact heq
    · have hmem := hfrom.2.2.1 t₀ ⟨ht₀_pos.le, hgt⟩
      exact False.elim (not_mem_phaseInterior_of_inContact hc₀_con (hmem.1 ▸ hmem.2))
  have hz_base : z (t 0) = zBase := by
    rw [hfrom.2.2.2.1.2.2.2, hp0, Pair.fst_p01, Pair.snd_p01, ht0_eq]
  have hzk := isHardSphereFlowOn_zkTraj hr0 hr1' hcos0 hcos1
    ((inContact_binaryCollision r 0 1 _ .p01).mpr hc₀_con) rfl hinit
  have hzk0 : zkTraj r c₀ zBase 0 = zBase := by
    rw [← zkTimeSeq_zero r c₀, zkTraj_at_time hr0 hr1' hcos0 hcos1 hinit 0, zkCollStateSeq_zero]
  have hp_eq : ∀ n, p n = zkPairSeq n :=
    (hfrom.toFlowOn.unique hzk (by rw [zero_add, hz_base]; exact hzk0.symm)).2.1
  have hp_mem : ∀ n, p n = .p01 ∨ p n = .p02 := fun n ↦ by
    rw [hp_eq n, zkPairSeq_def]; dsimp only; split_ifs <;> simp
  exact ⟨z, τStar, t, p, hfrom, hp0, hp_mem, hnl, ω₁Bar, ω₂Bar, hω₁_norm, hω₂_norm,
    hω₁, hω₂, hcosLim⟩

/-- Positive Lebesgue measure of `ThreeBodyState.homeomorphProd '' stableZKCollapseSet d r θ₀ δθ`.
-/
theorem stableZKCollapseSet_volume_pos {d : ℕ} (hd : 2 ≤ d)
    {r θ₀ δθ : ℝ} (hr0 : 0 < r) (hr1 : r < rStabi)
    (hθ0 : θ₀ ∈ Set.Ioc (Real.pi / 2) Real.pi)
    (hθ : zkStabilityCurve r < -Real.cos θ₀) (hδθ : 0 < δθ) :
    0 < MeasureTheory.volume
      (ThreeBodyState.homeomorphProd '' stableZKCollapseSet d r θ₀ δθ) :=
  @IsOpen.measure_pos _ _ _ MeasureTheory.volume
    MeasureTheory.Measure.instIsOpenPosMeasureProdVolumeOfSFinite _
    (ThreeBodyState.homeomorphProd.isOpen_image.mpr (isOpen_stableZKCollapseSet d r θ₀ δθ))
    ((stableZKCollapseSet_nonempty hd hr0 hr1 hθ0 hθ hδθ).image _)

/-- **Theorem 4.1**: For every dimension `2 ≤ d`, restitution
`0 < r < rStabi`, target angle `θ₀ ∈ (π / 2, π]` satisfying the stability threshold
`zkStabilityCurve r < -Real.cos θ₀`, and tolerance `0 < δθ`, there exists an explicit open
nonempty set `𝒵𝒦 ⊆ phaseInterior d` (hence with nonempty interior) such that every initial
configuration `z₀ ∈ 𝒵𝒦` produces an `r`-inelastic hard-sphere flow undergoing a nearly-linear
inelastic collapse with central particle `0` and limiting contact cosine within `δθ` of
`-Real.cos θ₀`. -/
theorem stable_nearly_linear_collapse_open_set {d : ℕ} (hd : 2 ≤ d)
    {r θ₀ δθ : ℝ} (hr0 : 0 < r) (hr1 : r < rStabi)
    (hθ0 : θ₀ ∈ Set.Ioc (Real.pi / 2) Real.pi)
    (hθ : zkStabilityCurve r < -Real.cos θ₀) (hδθ : 0 < δθ) :
    ∃ 𝒵𝒦 : Set (ThreeBodyState d),
      𝒵𝒦 ⊆ phaseInterior d ∧
      IsOpen 𝒵𝒦 ∧
      𝒵𝒦.Nonempty ∧
      (interior 𝒵𝒦).Nonempty ∧
      ∀ z₀ ∈ 𝒵𝒦,
        ∃ (z : ℝ → ThreeBodyState d) (τStar : ℝ) (t : ℕ → ℝ) (p : ℕ → Pair),
          IsHardSphereFlowFrom r z₀ z τStar t p ∧
          p 0 = .p01 ∧
          (∀ n, p n = .p01 ∨ p n = .p02) ∧
          IsNearlyLinearCollapse r (fun s ↦ z (s + t 0)) (τStar - t 0)
            (fun n ↦ t n - t 0) p ∧
          ∃ ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d),
            ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧
            Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) ∧
            Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) ∧
            |(-⟪ω₁Bar, ω₂Bar⟫) - (-Real.cos θ₀)| ≤ δθ := by
  have hopen : IsOpen (stableZKCollapseSet d r θ₀ δθ) := isOpen_stableZKCollapseSet d r θ₀ δθ
  have hne : (stableZKCollapseSet d r θ₀ δθ).Nonempty :=
    stableZKCollapseSet_nonempty hd hr0 hr1 hθ0 hθ hδθ
  refine ⟨stableZKCollapseSet d r θ₀ δθ, stableZKCollapseSet_subset_phaseInterior d r θ₀ δθ,
    hopen, hne, hopen.interior_eq.symm ▸ hne, fun z₀ hz₀ ↦
      exists_collapse_of_mem_stableZKCollapseSet hr0 hr1 hθ hz₀⟩

end StableCollapseSet

end Papers.arxiv_2402_13803
